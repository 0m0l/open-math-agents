import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHiera22a54b8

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
    (hk : reject3 216 g r0 r1 r2 r3 h c s = true) : ClosedState 216 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 216 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 216 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 216 s :=
  branch p h1 h2

lemma k (g r3 h c : Nat) {s : Nat × Nat}
    (hk : reject3 216 g 3 2 2 r3 h c s = true := by as_aux_lemma => decide +kernel) : ClosedState 216 s :=
  reject3_sound (by decide) hk


def rootR : Nat := 0x8000100000200000000000000000000
def rootB : Nat := 0x222a262220000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 123 ∨ x.val = 81 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 97 ∨ x.val = 109 ∨ x.val = 101 ∨ x.val = 89 ∨ x.val = 121 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 133
(br 95
(br 82
(br 156
(br 118
(br 65
(k 8 5 13 0x28e989446b4843590d0d686ae4a24f87b13249677611bc4967640d3214392b9e2e5740b041ea57738571f46b5c8e70926b276aea248d035c0ce7289b61aa91ea45e4a2b90d21ae71ce511121c50317067408673e8da45c1de63252a8f511e2b388b6c20af030af174d82a9b4258776ac5c3ba645785c92cda5137a747390d81893c341245781cac1b61a519d8ac8ae86c0c869dd321b436d3c286e736c34a9cae2ef103597c4ea1a6a954de2a46a84d78a24f60dab724a789aa4e9bca21eb0d0e29f112145d22a45067655869dcae85)
(k 8 5 13 0x859692daeabc7a98a9b25a3d6a69d9dc358f53193b4ad8e7889dcac35b1d47276630c57092108574cae7657ad97c0d72b969eb25054e867dd1cfe2573b4489da2e9b408892767f5bae4888af0815ca6c969b4a97087122a2048f0f1ae92d40a6d7b2b9d84568691d4c50e5b3f7a92c2dd320dac74b5039284cbc47744478a9b034a95149491d3423e46103234953abd2063542fa765a997a8771ce1e2895bd347d98c4965a40c7732878a072d95a640fe9b4e92b78af64e2541862a3d52a2f64a8f1ea3d4da3d495c9552c77099c214b97094d45ce710a2157ae10b991a4af5b1846aa48390d9e9bc54cbd91a164e9f))
(br 112
(br 150
(k 8 5 15 0x27c63aa4106811ad2215f3744cf753226314bda9c4441be43552227d02244e29889585f2da147caaa91234b2355f613e8113eb93e89112b41b559e17c5062b3b49c649529ed745062a408855ccfc6abec46df325042c55072b3588d31c41c5489a561dd1b30a458a085359ec1353d35a9a911064287ba6d742467b3f17b111aa20cb2f925626cfa31cb95345ccfd252d32b35c5488b147b5b22a3e8d5115a9a0e62159adcfc5487b42d4e6e106771313bcde4a3d49f99df62a63ea0e26424a98c6408835c85798cb913642a061f15959fc9e88528f770813e8bf130b79f6aa2261b6d27d556a6a6cac3eabe57eda2875fbe95f5569b3f8a84687748b1c9286d48a3d8b19)
(k 8 5 12 0x36c249111947af5112b64884ed2b3f848af9eb5484aaa45c934682467aaf628b92330911936a440f652855ec946489f3248f0c9494f6c7549134dc4ed1e9512a4888d3d9551ecfe15cc72e4d6a919226e4c6b61ed528da6a16a62a45c903291d3319fbd473911308e72e6aa13e6106d5ca5439cda4ae1e7f2892b15b9fb9e3244c89d3cbecdc91d5429e6b73c64a087ac8d2a8ccfc39e3253e8f2113f53eaa8c874abd032ba686119254e329122e4de565d27e4dd13a9a4a3f93fadb9d112469b931aa8aacc67ef59e8466a68b95b254ad92b433e4a1c5caf1b12a3fa4636835d546498d0ab9071488671ea42b24fe1728510a4fc842b93f3f0fe2e52535cae328f10f3f84dec249b486112b5c8614a8f6aa16587a3cada4a6b8ca057b15))
(br 116
(k 8 5 13 0x9bc546ac950929a4348694398db4205ab258b8631aa45d067d2563fc26caaf08b9fe120ff179283f9f44de9a9aa2f098aa1ae71296a848b564a4f53f13d289374d4a61a3e525456622dc11a5192a2e5769ad584c0c78922244486b6850f1429f490d35aa083478631b5aa510836a95b40d34afaaa5544c606c9b68f9536b69d8a89f13e6b1934f15f818a909a3b944fe0ee60a0743b6a0e1a35436a74b1c3436836b56ef031096a9dd5b21a9390da0cac8b89d818a7a069d435024a4949096aa750daaa4484a7e4b3b21a8d8c98a87713a9f9290326e2764a81324c6505251933124e35646929ac54d35ada6e3064626e9f92a2a8167850d9e9f16e1ad9e9bd4c9f877409fc8aa7e9bc0e52f510a1269d21a9ba14b24d4bbc9442a4b3b2064a53af5388f504d9ad6c7acdc8489d33c9502bd)
(br 115
(k 8 5 13 0xcf2765c93b1dc3fc5e264ec7719e13a36a0cd624687039284ed8e71137a6c64a699e92c0c89a333545e2a4943fa4b61226a1cdd7b091531f6269a84dcdb312a65b676266872d6abc42f64a32676494bd102494c249e133b4f9134958e53cc71e293a7c27533b09e2cf24a3c53ebd9a8c74443b9073127698881274fa48c98cecd660898cdcff15a982459e5e9111ec9c446631513bb4915a0b044c4fb06598cde4e2049bcc62a7f9fbd43ee4e224778986f4dd922c74d1aa7709d13a6522715289b5064fca9a9a26e4f371724ed7d2771541891276339b64b4f818831722451541cc6330d)
(k 7 5 10 0x9510a8305f31a7456e76fb0419fe2607736d6d1322e3ba56839d92181d3424448d36062453746c3bd76622db4329e419ae52f5127a9929a195d24f539b89512b1728e677d84c6a6951124a8d63ed03279593b45cb7d4c4a899315075d1325647dd6d179da06272d)))))
(br 120
(br 150
(k 8 5 13 0xbd20e46ea7270bd4a60e8dcec1ba425df43bb85f26ef9578cf374a9cd42f97b379389519e4ab54839023e636dd9da4446e061134d40b1e42499a86b70d6d5948ef1df1b1f2d58b820f3b359b46aa049490289266a1a0e4a44deb2ef6a9a59e831319993b839278d84ca6e7db551b2b21ad329dc1c82899578af848d51ba62b1e77434885de9a849079dccc829ce57a129dd0d07471da44c93a26a3906ed4c8ef13eed113769a5523b54109934a0d72099a8c9df25dc1b53234b3cbb89dd7626edac844a5433d126906e9ad02448e435912c51124248967840c9c2ce65a68d3314c99c6291242440d362e4ed5927709678dd2548508a6906ea06766b4ca0dab2b0a94c9512648acedea18a35d6c3186d62cc4b09274c8429126345c4ad0e772b276a1c4daac9)
(br 157
(br 149
(k 7 5 10 0x988da3da0c18b3134d3415285369514a4948e5bb071295e84dc36d6d3ac98a8cf2a33719e3266e6d86ba441842cc53a23c4c5217695c628c2485da9512148929484aedda18ed484a3cd6c228f510f6264690d26d41c869ad5)
(k 8 5 15 0x29af52a3354ccb38d5a7c6c434ca74a832724e31662237318b8e93bc544e8f56a8851ddbb2902bb5686242ed898858683fc34a198ad521a1b5aae93bd1c8aa5242474c6c9aca429a6d74c86863a43a6435b0f53a6b69d1438db766220e1a13346e628a9b4455ce1dc8da52836aa74bd0b741c34549437c90d93b76aa117998772562b311318a8dd7c898be50930cd444d0d0d2adba68721a3a448988986889cc48f6090d4de362048926a2149594c1dba21498d1c98a52425298aa748487124c859aaf49ba430d74a7c5b662908f516d8bcc47dc86861314dceedd8d8aecc45b5514293794c55d30f20a3a52112937c1d1b8a81ec949fc94a166ae95e874c84215d33120e1b489749fc17cc683cd53a08f264df3726a283212436136ba61ac9))
(br 149
(k 5 5 5 0x10d3e48990d74af4769296a9d220b2109976cc69b03)
(br 152
(k 8 5 12 0x1131718a409bc8d91574b9c828dd5b8e91dd024ccc50dab7574d2f524e998dd8d9d30301bc92d53062e41e0a24e7773d1c768cf22e67a0d5b49c76c4dce1064e9bb270efa69071ae3646c5f99883074a0e9b5b3764f637aa7c7a87387a97d32d5414da040e05aaaf40c2059ef54e8b78687ab5481b3dba911ce0359fe2a997a96505d57b553a4dc8986b248a91250cad97cc6192634e8a0c54cf0e98b93750d9e9d375eb0f)
(k 8 5 13 0x82bd4415ea6d10689927828c91d283aef2704fbb5ce244c95e9df139090d20eed8cccc93a1a3d47494164c9e2a2648daf489889c55cf4d43e33371923252650c48d35aa6e91341444d3edd5e8ef4160629aa088dadc4ad9e86910a92fa6e3bcd20f61cccd370da712364ebbd223bc4eba4534d2d50e9369ba1ac5d37686b741d5435b25eb290d53a55e4544f99f1973877d0c8cba57a2f43edab6521ae7938912dc608bd276d30f2123a6a34f041a6e87331520b7a1a0c5e9933786c6c8b8c55b9094346e9d22761355488c53a44de9b094f91b435932707a1f50a2053a0cfa7ccc3b9072717a6913a74d8d220e4e917a694dd3e64ca5eb35)))))
(br 138
(br 100
(k 8 5 11 0x13126491bd42620df0341cde1a4ed117ac6c264950d685639191fd1e11e592157a06191cf412b29aac1e224c4bd143968428db31ae93725a9dcc67a11e6d1224a9749b94396a16a2f51632f3679e8c712d3886d4798496a16bb198db849083fd6cd69393b13351466363d51948898a0ca9cdc98bd426f2998c0c6a91e214248ee9381863144329bcff3b10651d3b9b88317dadc5e373d36903083818f51066f3f9b61a4fca9d1c1bd5e0c6591250b5b15b8891981a0c819262455e42cdc7c9ce266220ee444c6853fc9c50ebe4c66e15d37cdc1cca6aa1ac1266e630da6f3f84fa0c1fcc7770c6852624c4da55488cde7a6fadced3ae9)
(br 135
(k 8 5 13 0x1ab3112d215722e57af51323e85cacb6196898cb4fe13f2929f4310229e773ecc4f5888f52ee0d63d27d7250cbb977aed1e332d040a3e5250c8f27d72bd92b848892d282a19432226b27d7248c445728ca5b472434147c95c248ca8a83257a8f51f32b484909eb119dbb4479293e841ad467a766209db2c5c409fc76b855e2749bc944dc8dea2435b1f22561f67ad590921243533d498c46ee6096494a6c1069b9fe629487f0fed55a8cfaaa1676e9)
(br 149
(k 8 5 13 0x9692d83cc45ebe45c8bd9498e2f49bca64b092761f4a94a56a4ee0a2a44ecff29aa8c517b230408ff292e57b5506d57862d74216aa4dd23655ec64b08b2c26ba2e41b5068f3f863d0c9bd3463b23478ccb64a0b4b166eaf2624254d629254c4c557898d850b2d6ab8431899a8a063857a4647ca32bd13189cb53e2c29d1219d90598c0c3865a828e18ca1506ed1da849193b5c23b460cdc4a43fad66e386aa859d8910fe6d0592bacad524e21b559dbe55e214f92a294d54a8c2494cc606e9)
(br 79
(k 8 5 12 0x495071da4948cca5c34324a233292872570af47088d99e8398b9ca09419e874b8541988a0c8e4a94bd488856d531ba891b4356e4264a49438ad45864b2d4244dd2d92cf45c8c54790695708e14444094d2dcfa4eb9c20d3573b05d248ddb271da4364a4d57a1c28117323495297a90d738e113a709dabd21a4364ae7a3c4c838b918e4d172bd9285c892ae58f3d24b094a84de12c126f1b15d5561325738fb09d73d1cb48853e8f94ed6dd33b)
(br 72
(k 8 5 11 0x1cf351cf3b1f22069a652370513a24ae18dd04918a0a75ce2bddec10f58d88b98b1b20494a0a8f7091b73a5454c8d91b9eaf5c213aef286e1b2870ba498c6dcf190f957892c265a12584a057a4644fd19a68bd92c250d7391341c44e832524a534e7102bd25a549093727ee7a688110b1b5e85d6451b96c65c239c738e7609944f5c31974d1c21aa9466364264a14394bd44a64b09778a8a332d2321ae52bd2528c9195ec1dc21cf4d274409f22de530319e70c65d355)
(k 8 5 12 0x13b6aba46abb4968d577b848da4e4253124b4f24b278882a95ce90daed9d9dc2048b9da9d37abc6a8b5748b92a46a9727f1090ef199695dc221aa93a43865b1976a148c91974a0a4c44ec6498c367e0b33124ee924e928ed9dc34eee70f98d8cf4084de23094e8989eb1b44429b3733e1325738495ce84d343d56e7cc5c7aa22cf74898b9c93aa45064f4d24e98c1496a4e2e40824940ba663177692516a810ee1da7788ae5c21fc42b3c17dea9d1de077cdcff113ea5ae11ea205278693ae99484dd531b213250ee2132d92a0ee10775c8b4c94f93690724ab943552ed1da262ed33d3a262ed3e45b8ff2936ba67755))))))
(br 150
(br 84
(k 7 5 11 0xf546c10a6f82ae426f0932b3c829138682e67693c3445d92f58d86491367c3622e7192425124ecc63d50d232869ad3244c9bc250d6788533d0f13b3589398ef58db2652dd10f7a843e6277286f592a222143ba2435b1c3ba3d1110f4d94793c6eb61b50f21ea0a568f4443d59223d2510aa0a773187c6cfee104ae4ae112595a1f3bb084aeef25286f54ed8e1b44ee1f4112782a3281cad72ed)
(br 66
(k 8 5 13 0x70c641addf2905747877b54d6590d6891c22f492b855e4345bc264f7f17a708868d3591bb2924a34c267642483becbd93a7c4351221a893d8890f7296e8274b21bcb724bd5097782cbbc6aa25c28321246dc2374374f7590bd92c26763ee4e3548cb7427d12e1086a65aa434dd3b676849ec6e93a8695e495c293d050649492b8441c34988dd6ac246e9c2424e157c652347172496123544dcd5acc242656f196e9431726111e84a24b0b55c231c838c734d6489c6492a324653a6aa0ddb2b20a7a85ca52bd8486ac244dd9e277096ad6484ca5ba2e4639728926f2919e46d11449512257216195b544edaa8984d6c448895ca5223c6ab3d067f11e63a224fd1b94c65c212b9db541a51f2507b88ab31976c3c4c5aa107311071b7a913035d6c419edeb1b708949ad190994a5ead5127a8a528cc6dbac9)
(br 129
(k 7 5 11 0x19e77ad47a9114a4cf11a745a8b94a53a3be12650d68685bd0c92c25de1aa67c24226365ebe5ba911da4244ed23b79ad0d3bc265274ebb64a132ed0acc9676f9055418c64fd9f096acac49c22483236373b8693f2774306f9d943a0c6dbac9)
(k 8 5 13 0x1a5ea3bc9bbe49bc95c29110d3867624ae71f64d61a286f96ecec7c892b1632e148d1c7781aa9170d1c70cdcbe1ea7094790c942fbbd364c45cbd476bee770f2265ea7644c1edaaadcedba2a2f54651170b242e60a4353115124d257ccedba17a9d7694750c4651e6a9732570cac849094344264ae19d909384495c33baa8f52860c6af236446529b5ab844a56a3d5da4a48dbe5bb3b2222ab37928578ef251374fcbe50e76dd6ac261e3b46e8ed4ea243864b190aacde4a20457b85ab09958dd3d48db848d93773847d6dbb3b64d74424ed32888a127699438652bd4f90d095375aa4de4b09489253ee8e4355d0f5489071b1c311109245ba4c626d56489f4944ea650d1aa4ac24495f284af42bc9b9fd1e5c93d49457c25aae12b26a94192bb65727))))
(br 132
(br 146
(k 8 5 10 0xd512987cc457b144798e6eaa4a795d545070311e3b85aa3d194fa149586d8293b9b84fb847088d87c445cbd55248d290dd8299e94a0e078d18e67a5227470abe1e1ce1a5520e9469a50b3b25639d2b9bc9d3e4ac73cdc3ba22a908d3746ea235d9493a8508918a6d2ba4cd029d6a8ef14d4493ae79b86b94c0d07552b64ac7ad466e1ea6f18a9f4ac3bb549d84b95cde4e31ce90eedd3d55219e6b276c70c582cdd2926e355d218e6b6ecae0691)
(k 8 5 11 0x8b890d760ae70f54edba2157a0577ab7652b724270842bbe6a27494bbdeb110fa195ea40c33c9dacc9c4f622f504c64ec5678855ecd66ee913b9489598449dce7f9884ea2e8511764c9d297a92133c8993b17026a350ae99ab546e97239cdd548dd4284ddd3270899b8f5375721deb794aa4778d574c0eaa0cb05246f5112889ea4ec46bd4c2a92ba4e888bd4dd5c8dd948e99bc9c3bcdd5ea153e2aa6d26e8d0eedd2dc06b8ba34dd6aa1474aa4355d26ec0d234d))
(br 144
(br 129
(k 6 5 9 0x4144ce4a6e8b774c9c275d24960b312524f61a4960a37492c1662911724ed29282bd246d574941063d360b3129a918549b60a83768910919d9ad0d355bb2b0fe4c46aced067493121b3b355bac9)
(br 147
(k 7 5 12 0x37431457a0dd239e0a13ba0cadda6e8dd92a3c0eea08db257487705ed05d32b1d29f2224add35376a741ba92cec7da4ae782ae4445da73947748e71cee99e874cec489d292b9cdb0d27643488a76e96493b2266ec3522d5)
(k 8 5 13 0xbd39c5e9aa889191aa2f64b2ba385eb746d43c738bd5cc9686e1143928ed445de494769234d122e121a5caf68f131da3b5c22455e2e44960a9173cc46491a3eca1d1e0a0b992c15c2193056e87dd65db3b1c2898e19d8ed4e888d0d310acbb5f73b87870abc70d949290f6acee562b66eced935d2824161a31e1e0da76c9443ddae93b8c543489a8227b3b276c787bb622244fb18eed143829198db74448649fe764edba415115c91189c35cea9044c4c8ca443b85136941224d226632838684d2769f09a419b60a415de1725ec94495ce2366d9dc15c222439c8b9329d6acc48681924d063648914697e1ed5ad89f5064b3b7486b1927f29e385224d92589c64898c93091b94af4adcedba256235d33b2324ee0a265aa38682132e73853b74847a873b87836d04435530595a0c39e622329d89a7dda85)))
(br 168
(k 8 5 13 0x414ef0b998bb47ac3c76cac48dda465ce4ee8e3b6575d15e9593e50486cecf57490520b4773c9c7492376c0c86870abcf50dd8dcee1e194e7252e14f8e71df35065a18dc9aa533b1ea4364b13276173257ac3c94a6a3763286caede4ec4a5ea708e174d548697220b07495c241d2533dba46c7ac1c9374a7c7c9373761b2b93874c34708dd4167622f297aa0c3be0a2e5ea3d45ec95d30f040b7652749138ca7d0ab511b3b49491b9e8eedd8289bba4a0bb61a3a4dd1d2435da831ba2e431c35db2b20ac981874ccc8d99edd2361234d8cc1444ebe264dd44d22117aacf4249b5070d7389bc349bcd41bb3b878429ad9220f050e72551ee19388db84709d22aae931e6bada0c649c29529aef8bcc4708c782876c5c574c250c82d74dae187c9427dba1df557081fcd621636dd64ca5eaa9)
(br 96
(k 8 5 11 0x12b46c7a9db0f092bb62220c74874c95db0f7a838a3c8311b82d1dcea9262435d30310573873a0c817487aa4ae948905262a0bb486ba68e4341033d9bc9657271ea3b476cae7e1cf053b4f522223305739eb3354882cc4989d276cfe0653505444535ea4de4ae914792a2210395c1682ed93dd473a761cf3f938ed24a283279ecec548a0c9dd2f519e49e0a8cb9c769ce20a3a64ae793892ba677474f88199ee928282bb6575d)
(k 8 5 14 0x35ca47743413f253bb8486ba418f2ba094186bb48d9da2331b828326631b1d32786b9c43e4a27b25748e10c646c8570a7c185c30f036b84c58db2662f513d2370f3e91324ae986847c8c5051f2776c447a9c24a46513d8bba6061c2e9939111c274c9e8e3851b1253086173846cce264a41a6373d9daa470a224c5d23a6463d4bd24a86ba67b274f886b54a91ba435d21d33199c0c495f27089bc349d85edbcd72574c9e5611f2513b9b89d1aa4ed124e8f64ae91273a67640c93a7e4af911b237438289f1d32b86d048793a3847089d748d29f0e1548e174c3dea4ae1a0616ecec87b85f33124a9383ba24cf385064944ea1b1310d89c9c70a0e8e33ce10a97ac8c6ac961f110dd678dd898b2a226170c646a9314ae064946a97724b2b81cec4fc9c924447f054a0caac66662234f87c95c24ac7caf53b6eca6bab5)))))))))
(br 112
(br 138
(br 64
(br 94
(k 8 5 12 0x18536137372e69e48c1e4bb554b4176ab3b57ce4248a10a13fd56730709529e32184fa1f46e12a791df092583084b9cc1c20895259ec4a88f2595e56671ba4a622117aaae529928466a62a77795abc0b2af428614d95c14e4d9655e12a850b230a6cae7b10a28e572842b8fa4b4d9b6730f07d3d8aa9ecb224add24a50dbb3784955256524647749891ce43dc649ca331b2524b6122569b8c89ec6458d2b8cd0c9b250da41c3bd6c4d90b193dbbc2b656e56d58492521632dd35a44116dd4a5ea58c45d76322ea2bf5357448d550b298388f14e47a2c5c89e9b6565560e6b25657d2b9bc240c2771268f1195c9ac6a24c28a3d2a12b5307157cad07aaa1672c9)
(k 8 5 15 0x933ec1c0cf4c93746d92246525d17264df65a27e9a1221929167cf52a254a13ebd4224495366b368930e7adc14fa1f421483969b57226c5f65689a1542d5093077c4507091254f5aaaf2e81855e67a0c2164b0f369092551909f378d5849ac354b2611094453e933ead44989328aa618e9f3086b1199cc3c93172613e8e929d251329f09dce52a1aca157b250aed11313242cec64a6e2aac908f64a167727a88326871313e2149564bd4184854acee5213d415324b6329125a5765223c9d9acb90d6991ea952762451e4ecd685a884c9b45ca1662c98d89690f9b94395d440fb0f3692b25b0f5ccc5aa4f54313e9ba1f310b2a4e871910a21656b90939588f9b8938c9659490f27c1fcd72b5cad64add))
(br 73
(k 8 5 11 0x10a2157a50b542d4a106d96a65aa3d142174a11c51e2d4a3931829327d0c6855c9fc9b9d3191390f307768889e414e36855e889c64852360df075c88daf5138c9f56a2e45cc4c5ccec448f26386106a795ccc420e795c9f423261ba8711e49641e4e41c214a2bd376768f4aa7c6397a23c2f622b90539898e2f9b52a2f46b2623593791c6c6391911f375eabc1c6324a85ec66460d6631137e9555ec85171075ed9ca6b942b241bb1b5e86eb1cfa13e77c6cc742892cec3ecf49ea26151359d26d92d1daa59c29917164d6851f250af43e429a857a490d61ad0ac70b2298359650a1ba25b51929ace936b56e20d629e851ba1c50a578daf63291)
(br 79
(k 8 5 12 0x1291da1e4309ba5b4aa3c46d2ab9044d1cdd47b9c5c8929931b488711f51ebd11b4a5257a825686f5256bd649252f41f57ab9768dc88911629255e8e925b2517b2b0534291b4ab2483a6e4ac444192a6ebb51e2d44abd47692abd24a44c4573272624b4950c537a147aa8e7d638954b4bd4c45e9f573130855a92a1227d35825672c7629072364dd0ac50f98d9255cad42d64add1078d86125572bda3846d8b2d08942b741ae52254b99c8858daf5920b92567a4d044d6c67a551e5c9f41e61242af6233b)
(br 76
(k 8 5 13 0x4298a9112d9284abd5931712257592143391de7f3e95351c91116c94658a5048c88550d174710ac96e9249d89b448770f6a70e736a252a1dc57b242c8dea70f61fa2bcee5d25aed878889dc4c5da7b64a250a43c4ec8596a458a28f4d4ec8793b76a24fac70fa0b237662c9095bf4dd649ac1ac464d7236498c4a9161ba53649bd0a3749186b76c3c4b5121db313f87abf48db74d6c936ae4968489dc579fcda4e49c9b5ce1fc961f448abc458d6e706d9288598a872d378a8d1ca3b9c272850af4ac48c94d66d969371f444ea69173d6e46d5)
(k 8 5 13 0x4651e91122c50dd9492d4c450a2e361aca10839adba916383f94c4642d309b572850e250898bd4628ff3b4289d8f55cbb672889171727f8da545a90a0a195d752a0952ba463646e2221438a2c6e8913744e511a795e85222958d95c4886b09dc1dba914288897c44ced194ab1d920fa1f50a10b2d48e56b50f2165239583f66e8512d42abc7d0859cc8e1ea124a2865656cba4e43e8af2ea8646916a9ec23d2a35450a3c478c5428712a2b9a39665608562859e6f473fa3c3e850c951629eef14f2cca50ad58788b0f29505f3591e1dc3b94c2c9fcaaa326b5ca15922146b4e44ac444d92a58d220e28b64c6c4e61e1647d0ee2fb146b4883ea4b0f88b54f6bd)))))
(br 66
(br 118
(k 6 5 9 0x7a895594254f6f52bd921ed3f392629695e419254f8952bc830891bb2d93a7ea68f04dc8d8a18c928fa7b4c88913995844cc49ca5ac53d97d3e2922fa0efd07b3d46b9896d57ce592c7)
(br 126
(k 8 5 14 0x9920e6e85c4bab9aaa4c679313768e17257a64bd91c3c1644951b839a5269f25a20e6e9ad8e479552472d5cb2441d3241e425362245c3d8be8ba649327c839eac9a890f2423765a930de8383ecfe35d9656c95c81ad930729c4c93e1ad927b29292896b2464d6ecb2b6392d24695891cacaf96c3c3d8953c87d4ca0daa4d13616428ba51e6a8849229f4a82472b9c95525522d55e80d6939caf5724852d13727d228f165908f6c725a9b92117d26484595bb2d0d6908dd96a4e56243075557ab9649846498e4b487c45aa05cc961e1372d25ab941d451116d5cb25323542c32d82b2491498c720ac924e11ec934cb43dc453e89)
(br 150
(k 8 5 14 0x464c508926898a4d722f4a38d2c584b5446a0a1f6d54665241512272d520b311ea8da6c6a8997aabe46134af23446b1427f293daf62229c424f591abc265ea46d7a9b236dd1ba3d536cf409054a4891aa449eb2318a4a57b110b97a8dd94a047b0f2524ddba628fb44cdd06b468f61b4dec56a8c71431b3560a247291238dc3c9b8933bc8118a316b67b9f8816792931647397a84cb1428699b2b76329106f26c691121b4d2c56a91706b7aca4678c595a3c628c53690911384a22c52cb551a224c518a224c59d9318b95cb90c52568b37b5532831ea5058a4ec8118e9327663b14f607b62c459e135ba0f71144a7c89a324658a1022a8c72fa3447a6233c6b4fe525d7a889af6223743586f6e845a62af1bb3b3dbd636c9)
(k 8 5 12 0x8b244fb11a11e8d418714f890d344f89f47888c858e8d628c5242466129111183a7d7b2521e4f9520fa9f2370f2a41f53e2aa8d325532911a4f95325a893f46c948949658eef0c564a4a1427b143113ed742e5161ec9f3c8a922cef27c9146d3672f51219d8a4a434309b3d9661e3550611f216486909f13e48a4e0f2142424d3e27d1e43c49a7e366ad74fa1ab212433b09512a6f6a9214ca0c9293f848d590a444991e51e369fa6827d33211ab090d2612428d84f91e830c790a460e27c26e871b05f54b1e4b5146c1427e4a27cc994827d8f252831b13e898290f27c26d7b195a8611722e4c9308b919249c6d1250c48a4dce27c5ca4cc99dc164213f29040a7d228f2564ac8394b5612dd))))
(br 84
(k 8 5 10 0x18e18e8d88bb443d8e55463c3d4220cfb88bf42561e4b473a3d1a44433e5a88bf47e8f2dd4fad49888b9e9f61f7214b4ee31cc9508649faa183877143078dc145a8b5444ae2449da5498b1d322e48f4f89128450a232914227c33e1294cacd28f0d60cefd50b1d1b250a6ce67a2e43d9a42458e7d4f8990de910639ad227b2220db3d3b672956483dc5c9db748b86b1bb0f13f399d97c2c8d6184be0de6b48ca436a3c44498ce4de0d61b6721ae4a6f4893b272495679d9ac2b87d3093324ab3cecd65f3db1d1af5)
(br 156
(br 98
(k 7 5 11 0xc911e354c28d1325791b3557a2644c8c723cd546bd45e91b4c91b19969e413f254a91924a9524a286328d9b888a358e17a791232466104b3c8c32d5ea35ab0924a20e9f0bd919ec236329690748e4a7a95c469eac708d929ead51e83d60e9f14d9689b2b98e17a3d06d84cb5aa7b0ae212d55ea34c291)
(br 106
(k 8 5 13 0x1552d14d1d32530a343e9113e51a9507ca851a2566f0f6f51427d4c83d8f535a34889ea9530bf49ba5aad93b27a4f5f32d1e88d17a2bc5792d2a612ca1df5596be41754212d2a7b0f54c8f54ab3e1e2642faf41f5323e57a7f07d9ec7ab3c7a3d43eaf4c2953383da543ea6506790ce5c92a1724cbf6d224c0cef57ea64b9102bd3c8f52644a4ce4a4b2bd469252e47a9132db517ea665a6d2521e5fa4a4da4b54d19e35895c8cdefd06b1beaaf90f9968944c92a0bb711acf64dc1ed432d7c8f506b3da859f3d19e29c50a4df21ed2b291e93d4242f8f9779ac7d05935825be5df550f940a54c291)
(k 8 5 12 0x31ced0ce0be675089b1c481468948f48d929aa98522bd091d74f2488499b4c77684f449985f3494447d8da5565641d7ab924a24cc24c622c77ea5431d4218e5388f3082fcf463bb67ec946830a344f88d3688d67a5408f3caf52ab91254a92514f3146b1dfa12a8f12a36a042527b5e8bd27d53077369232ca7f292b87d12964a358e0a794a3492af4aaa7e96d35023d06f2b98e3248d95c3d87b4da057a4a98522f5)))
(br 147
(k 8 5 13 0x3d4c52f45e98a2f4c530a4420e7d4fad45e8b516a712c8f50da5aba476cad064444a8e936c850908d7abf59218a3b5253c8aa8d1ba4dcdd848cf185fa950fa234a60c3254a911839116786b6ead53e254c52f43f52a1f4c29f48a3c3e64a1baf517b254889ba5492af447b761229c7c92d67a7c424a192cad6a8117a7a9059084aa0c5eb249692b4a97a9f7e9071fa07d95bf43ecb5f24adba9f5aae47ea6211b55909219d83c93d59662f918a226c30909e9e5f22d6135996898bf4bd08d2647c9e47a1f26f226cf24b4734cb4ce0e79bc94b2bf48289ec4e46226e76788d6ec842f4d624cee3786b6e850a367a948b5c8cacb3d8a3752512677067a3612c530cb522d5)
(br 174
(k 8 5 11 0x96896b56124f86ac944782ab6995c25ab2d46b1426d8a4dc7d1fa1ac94966132b6a91112524b2b6ac2502bd17a948ed63892cad1e4a5aa3146297b234444865648e4a2f52b33895a0506d58496d2f44992b4fb1cb6a568f10f8897ad57ea54445d2234888ee81aa84aaf423d368d19e44525bb925355ba818792515e49a3c2bce992ca47e89da0d2574b5656276f944c7ca261027b20e29b713dcee364f52d949bd3eb5)
(k 8 5 13 0x9f13f3f0936ea0a7a85352add13ef5948acc3d0506d46ba64b5113b4692224462839cdae96aa364a11e6aa444f8c7499f42772549891a6a360a04acecbe24ce724b3b48c15ba24cdd1252ab1dda24b1b2e4929bad55ec849186aa444a9492f5726a97c5c9559f8b5256923557b2b908912b2f50775caf44d8bd5c98e112b995d264a17c4698e932368790f5ac4474bd662fd0814687d5c9492e57a20cb923c4d895a4d7224d1e7d1369491e8d13e27c376770f3d97a33cdd54656815a88cc944dc6d8a0bd4697c6ecec2d50246a0c286ef495f25658a91106ac88d07b4891abd23df20597ca057220cc544cadab2d)))))))
(br 122
(br 100
(br 110
(k 7 5 11 0x1292350755081a653b6a899115a4cee3608563c6c4550a4fc1ed0a24ced5329839ac45459d4f818fc21553290de1b45781a66373103192946cff153686ac2423631d44da4cc550249d2919483d0441e8294c550ab91277e842a066b26acf968fd08b4c88b2657b1b1fb658a847bf61208f93c5447bf68248c3bc9c234469ad528190329e2a073154cc6e6291)
(br 118
(k 7 5 13 0x17dab5f0f617e7b2307b6a883c9c50c9f9edaa9918e41d733b9c863c1c2fcec16754c89cfcbe992633b6a98e7b42cb46390d9caa440a8215f43919390991332d83943287239cae52a25b0f2848f0be4ee0e98b1d0b15)
(k 8 5 13 0x949ec1a45d488993dcb462899ae9b420c6b94859cd64cc6c78ca6621395e92c5eabe461533f0919695d2532d4292d7884ccb6d6d5093ca65a0d73b11753cf52998c6c9d87f938a106bad977a4a2c4897a354bdbb8a0abc9142d4e46102bd0d64c9095eae67f393680d681469134dc35ca57b39679134fc91a12bd2764a97b1b26e54c53cd647a2e7226537133111322667b3942abe2ae706d13d91a0e36a36521028d6781e4be8d14f2f82fc8c2fcfe7b294284c4be8513e98a1a9125224e631a502bd7882f66a45d0b1b24e49c5ec8e3611a61868468c70748e726506946cd649d1741a3dfa115172626f236990ee36877578f128422e7f4cabc268e29126e1c51efd22a162ae9)))
(br 156
(br 94
(br 72
(k 8 5 11 0x4a4409431ae52cf08f918b72aa3b94318459a9c8c48cd626f15425033f3693522a5527e23d1681125a1925ad9ad9e1dd0d0e25094f3587b7109f2864a46e2b5b3db9c6a881b3d321e448cd6b919ef14f89b0f335067103919ad9ed5468d50fa92c1c3e8a12872535c8c5c4865c85f0f2a14253b15498359366d2064a923494d6cf408a106b9194f8aca407e8d3087910794d547a810da07b2930b541332f8f45547a286b721a6b0794bc4f6ef)
(k 7 5 11 0x7f0635086a9e28b4c92913a21c8d1a6d08ad7dde1df299f9ec1ee6e2564626b274a5e2204a89e42049b77a862a7d1237786b1de4ec8d1a2644c9f484a356e19418a8d30b544abc4f65f24a56c13b53ad97c3d87b2a777adabc769de9b9183d89b40c8c5dd5e4e97250e4aef8ac3c4a8e912a774e891a74ef468789ace9434f22648697c4788b2f9c4456c212aef889e57223d151073cbc4fa9f))
(br 118
(k 7 5 12 0x1aa951022e56e8305f2e64e9f17212a7b6a8c11ec548955cadc8d1f8a1cb61f3b1821ec3d936d53385cc8c5cc941313c8e941ea65f4ea1a25573274f98c9f925609521b49d1ac4e9f62a434b71036aa6c8687117d3a21b153d9f4ce1f4409e46a9724318a3541169d989942d33b4ec565a4fc8ad4c3595e465f0790ee856aa1a7b4184e89d91a4b630047497d97c085ad97e63534e8658689d5cc9d3e99)
(br 106
(k 8 5 14 0x3ea5412a8157878ade9e8987b23489a06468318240c2f9824c4c58da275311b45d3d6e20646910fa4a82156e6d4688d254f62343069e969ee1e1261028b5ba444991a5f1223e8f140926c118208d6297c7741830a04a7cd5227b1fcec284953d8899ecfa0f7433053b8798c5b8bba6eef1229508d9b87d4a9b6464fc48a54f7290a14a89504da75de8d03e9e28b41e0c721314e94f4c58a8d2463e92550a05d230422cbe234609f4cea110a4a5e2953d93107d9e86d96bbc1b65a3c47207da7bbe526f05f1ae524944aca4727b1063586b3687b1acb2081d549aae34f2fbbe528d2269aaaa9289548d13a69234967a4c5352629596a0522cf18a3149d0f67d418c127a9286d33e5a918184a9168311a9142894c8c4ea443e8ac41a15ce1de1b4f648b3c9b94349d9f2d15349e7a25b5925a6d4ecc5e299)
(br 103
(k 8 5 11 0x2849d3bc142956c87d0fae78690d36494ab250e6a4a5353ecb44f89a97dde794e88696e9ac9c27cbe50d222852a4e84ccbeef287034d4fb2978a643bca62b92a878819ac9e92d4792d9aa542ab65948f14b477d566a9d48886937969e34d1165093777c4427c4e94315298ef81850c5450ac6d94aca4a089d50929788f11332da4cd4fa8112517ca788b1ea442453a24503531d30d9a8c510d4da74ad94f9392713b13a993f9bb6496bbe8229e47b649b035a7db22849baaa22e9ed94e97c0bf354e8e70be4fb64811de9db88ef81a46528d)
(k 8 5 13 0x1413e8da366761363ea543e9b6528129e868da434a0b66762449b1b43e8a7d54be653a48383e9ec77a9e5f54b66528d18a0c532c6cfa214c124ca7b14be495150d61f5232907d35d34da0de6518a711de4a6463c53e5f0fac16ca644f8306773507d5b8f7294089f09f298fe36974419f68687f3d8db4d091409e2206921b4e241926182f13f9f4338b23f92560a753224444d169f8a19033f4dca44d8914590d28640ca67e639ed1ae7)))))
(br 135
(k 8 5 11 0xc12345cc144a8fa2041f4966b36a6478ba4548f14c92546e0add1027887d0f21371540a76222929d204f1415bacf24a37636293351ba74c96de46de213a17d731137426d3a6ec962abd2627487ea844b612950e940a76ba3f491a6b090af4c8a193b3b84cb50a50c74cc41d33b2b25649d9aa66631b78b544e84168725608132a1c96932d429250f6c713eb9548990999f9d226c96a66872328217a9b2837da1c962aed)
(br 79
(br 170
(k 8 5 12 0x1091533f1e2cf9a8469dae9988e98a8b72be83c149aaf63633c5262abd2dc2f5723b48aaf53a5f91854d0c2f6665f1728b85f8d85e97e663d0cfa19075b88d3a4be6994d8c46883ca5b22d46b73883bc5155e85ea2a45652e922b116785e9530720e5ec55bb3b1296c97a768fd0bd34ba4275cf116788aaa46c8b534b3d062f433d1a5e9da6509ab651a11a595e8bd4448bba5da9d2f8ed223155c8b92043b51e40894cd48d3b53b073f5bb27)
(br 184
(k 8 5 13 0x9f882b063617c2360b0916e1ba9976c544cc6e6218ced2f454a2a4b106b713d5c8bd1da8aba51b4e97e46153432863742a51a4bb3adc3667e8d885274bd7497e5246ca0dbc8da7b5f0ed82929215bb4392d8c9495125aef6788160873c26ba1da9d1823f4ed4ea642757a13ae737532918a839cca8d3155220446b9c469321ee529119e8a9db0d1dac542862cdde31316a46929253411721528d2f8f72d6c82650b29252b96e8f1374609bb3513a99235ce1e28524a78ca44b4f194846d0446ca522811b22a3374b50a265e3354459e1ec8387b8dbc4123256ec557b3b17a4c511678811329d608b90d660a049a8714e8b541d02cf6c842b3c2759e8d0714eaf44293a4088139c4e902cf46a444c8cf4296a204e711e40b3d1a2d57a69748992226c8a09c5d29d12d2229d37ae5db27)
(k 8 5 15 0x78d049ec6c16ebd3b62a0d22e5328d8cf40d344fd6f0521aed9e8b74f4204b95b88176c5683272922dcfda082e56f41236bd16f059ec8c63881678c73055223c42a764630411f4967846a75bafd083478c140ba64e39c73b04a4c8e36425331821321f502cf74c9c1a5831b78cd49d8c15b8e96791b39c74b3c2de2e93d051a49c1ad5b9aa465f22b3b276e71238d885375e2b74c899434b72132316e6ec9e0a17c6cc5c205820be993a53b2720e275d213a5f4cc55db3120a08135b7572414dd246a0a759e27445572dd236e95e96f504c71a440927478dd28315a1ae5db251272f60e1067d679356e88524e0fab5a8893cf5e2811438386b67a345464e78af47a33c93a4ad90812f4b73eb752a2824fd9ed91d21730720ecf6cc9c73aa45a91b9e82660ecf3e86b33d075ebc4d329)))
(br 72
(br 170
(k 8 5 13 0x105151549231ee524a5d28d15286842aa6520e981ca4ae4093f24683bbc2071b1070d46b660ab716e3a41a64e3a652650d97e8d9a08e994a751a20c20ba502cf0fa1d3313691a3c4f642572149988816ebc5279d909829351e24250ab7034a5ab7989b47492d0369a58b31789ee2e25a4cd2d3dbc44cd2d788814ea0c1a52d78bbc4b50942a072306b988e926d6e16b84a05bb276789d1b45b89ec0dde84c8c7b0fa9684dcb5de3bd3acf94b54455415c83f4d3352465cc569216e2f83eb549accd9e4ce0ef116e26f072074377c5652bd)
(k 8 5 13 0x9d0f1216870515282a341ede25054d8aa64504fa2051a2046cc5ca908148db2851de172efa0c5498a2ef14c929252d910260c5c78bbe0ab714d5b98239cf13d8fd2141b47793b3d15f29a4edd98bc5321ba4a50b0905bc5d3d98bc60ad51152828d4e92724e8aa65e20853c6133514d789691e2b7938ef91cc493c95aa29a4d4a6ccde31710b2302dade6248c78a474d3a66a4267b2713b151154e89d1b3058bc9502106811ac11a40a1474c9db23a62b3f11a408d9a09490d535d3c418f68ad0de31794b3c7e83bc24dd9391b12550646ef08f92a36dd8a94916e82d053d10782a1b3316e0d65bb3dab29084c5c6aca59e6ecd5e2bd))
(k 7 5 9 0x1ba7145a2222b1126c45cae444fb3b4ea044ecda1f4e96786d5cb546c8d23bc8188884c144b5296eb54354da815c84a5de769a552b7081ca5b23650241d9e20ad91d2cf10384b558a39cdd0a645caecf0426063f1b249dd20fd0399b3cb25f4e882b6482c344b5df292064b61a40e525722234b9d528d))))))
(br 92
(br 94
(br 138
(k 8 5 12 0x2c67f49846481a327d9ca4d224f8969fc4647749a443e4fa3ba7e2651c3fa4d0f08dc652691a7bbc103399587f20440c969e13223e0e127277ed24556573912a41e4e436487d0ee3ed85274fbb44a60e485471173b09694c961e2642533f1268b239c49d9ac4c8531fc8f42c1c1ad1640d4f49c6d924949284ae93252922566d92c24d6810e21c67644c83c84fa49492c8490d3c92c260646d258ca4d221e4488fa3bcf3074953edd)
(k 8 5 13 0x3e488c9c938fb88bb46cbf48481f527c2bc60e7c9074e427e7311107648f18990727e4f2d769274e427df64e60ed97ea540eedd8d9294869e090b75231b818506364ae5b07788dd25690bf4a989f246830793c14425ba22d398792d1f2ef2121e47d49a4e0fa9330b7522d51ba40c4360ed924e0f2185032d818424af030d66136b752221283ce4244796ec9d3f25077cb56e7e81ad0264c24245b25f9183c61a24f4182877a4d22d9838aab6494c14f12870906b4082a3256c92b84a04ae164711251c6766b49a443f884b542469f252bc3c10794c164284b25ba85))
(br 106
(br 110
(br 66
(k 7 5 12 0x424958b72bf498a9152cb2d84a0440d224b481c5592931094090624c90c36574d2124aca4895d249593b9fcc4af154093b40c40a443f89d9ae5645662c949881116830a7a0692c937c144b5fa26c37a0c35b262a27afd256649374b4de3247f49c56629904c9ad261329d9acae484fd0be1325f4ecd72b137a486f112358de87156498c5c6562de1e1313fc2418cfe8dc559329)
(k 8 5 11 0xc92533f12294849a4642e712b89cb44aced414244eef9408c90ba90a45273b13229c4ccb48290530932e7488811293792b4ecc66d2124c92929d49379dc4a61a9089184b9d932701fcad02045b26ca6d4ca5207d4893b324910c9a49bcda9909132692244639da04ee4c44493b3cb2441502165492273b304fa9149c542fa6112d368e505488969133b1e47d498484fa930f222b0516a3c8da20cc33b408489b532579584ae931512225663264db2d4859303))
(k 8 5 10 0x49d344fd6e45c63408931028344cb41f6524b5931103ea4d1240d07051026489b06f30cb4c948821672a724e96a06919f848c0c2667224d228544c348aa0605d4297e5a4b5157c92d879152b64567a25649c541bc81429765a22b3da7c1522ef2224548acae762dc60c0c4a895378fd4c8929bc86a6d033901b65a6f4092d4cc550612b93849cae72fd08908679a489dcae7298818d32431179692b4b5326f36c5592ed))
(br 118
(k 8 5 13 0x928778ad248ac4495cec45c82cae76b7092b9cda3e896a72f13f51506f3f9f52a1166b0ee1de2a9d1f41a539788e73ea553283095a4c4c927078a84987f1b5324adfa0eec718e931260774c9b4666f9cc553a11798a5af101fe5a6d4cc54969274143190595cb5e20da44a644ca4e2b072621be32264771173ca4d0313f54c36b1c14d267ddf662099969b6573b10336d3e2b394ab249192d4e52a3c5324b4f18283ed4430666f12aa1964b39282496f61f57bb2c56c64b4f125a54c943e88b4952312b779034d498994c498cae5b158987920ed91071e52a24e2a7d0445b2791f6839852a17d3a20d826f0d9828d98384c43894d3b6f92b764e9f)
(k 8 5 14 0x43d2d78c1489c54204a492d929de4edd1258288927f0d20a42b7421492c35056ea45322232543449e7a1f709448815ac1441482c964edd4fb9c829030de24cfa536132d09f9e86544b9cfd4a92721e8518227ecb151023c526f90da1b4938a86f03f3588aa326b228fd2ccad0f42a6420473aa515a18c122a819882a53ee7083c9d3e484a92832795b64fa253092133b2524a4bad912b46e770f13649c9b9586b0d68b3f5328342c15bab7090a4e81c144ed321fd262043f93a938390314f9ba621fd3a938d83bd25fb1525a4a6121190d63fcaeca990d61c4618cca62a29e9fc55492573b8282dd321c6531525253e9290c163625296823cff6593823e926308f37d6e7715063a4a4305838b2cb42664f497ea15bac9))))
(br 72
(br 106
(br 137
(k 8 5 11 0x2524957b3913a2bc934c89b5ec549b8c729ea6c5e7253ca3d344084eced17498a94d1933b17a22481239dd0a184309b41b67289252226734d192a9963127539ca521ec6d0ee94af44e127530a74c9b4a71586b9c96a421923bcc42261ae721abd938fd48498855bc91309429251932112b9d9920729328f254ccc62add1f609924d3af99885e9a652314a198b47147afcc64249c93ca427532265292f4f66ec867a48440b24a4a435b12624d164f57b611212932ba38fb4ad034d8a86d45c9d89918a69a6cac9da2e2744e9b5333922e1594ccc672ef07730899194da6ea065af1)
(br 132
(k 8 5 11 0x6d2144786d3b8bd9c8a8d9e2a23444a5412946b06873981c9421503468a715492b3c931257382669c8fe9a6d81a353ae90cf2631524d3a4ed3307245af44b662957d893102498938aa748a87b1689512a1ed8a6d8294713a554da810c54a9ee2e276831068167cb4628cf4781ecd76d1267d2f9474aaf656f113b42882d56065542ad84498b45aeaacf28651d4330af65a28e206927d17a9d983438a93b09d40c9c1ca924794932687159b8954149d9dc738c942c9c93bc46788518293a1c566223c3d8a48e5266795b23d4311e4d8726d5ec545ee76a18469ac368830e8839999e81aac0e4add)
(br 147
(k 8 5 16 0x22426643250892366f0d22a45c816789499f391322658b159b88198a4e8309bd6e21435c0c3eadd260937ca76193371652381ce42073d91c851a3f2468a88d35864abc91c853a434c949a644688d42846cd4b79db3cbe1931526ef911a494486aa4566f4d36d244696f3b53ba4a687d274931a692062d34db4953a6e24c99224cf1327d9e93d26a9ba644aa041ad0a40cfa5381b51240cfa5f29c729310213a818b99e0855ae7b05818c9102cf20a648b6cc5325f06d42a9c7c89d3159295969be5624c4c96e14d2715069948b796cc498a55f6f12421ad31262998a8c92661a26b2b1ce486068d11e1e35507d8192b2b3396317a292f181cacd6816790d256f9081cadf2392928a892c0df2cf41433d05556061e5ce8d3241377e8e4ee10b470da42cae5a0a99ae2b31435ce274a49acc981a64dedd)
(k 8 5 12 0x184264359ee2b0d1321ac81272937c83597c2f9f4a7a2e9b07d41b14f6f118a10d95ce5f20d6c908536a042a98a4dc409f6b67b206938aba45090d738539bb0d1de90c14fd428dd10d37532852844cb9e2a1749913a4aa041766a4c81ee2e6d5b91540a1496a2e778493bd0a3bd6ea139c8d8c53693d3ec3162f2b969a5e206974c847ccb44e8999e9ce4f525748f9102e91deb890d1def940c5cc3390833d92918493779d2851531934f86864a749e8ca275935b7484cc144ea4ddf1514d8b832a4dde45449bbc49a5220c95829df3d2e8990ef8785f1841cb16b67b24cfa24c1bcfa99096d3656f94ebc55f31))))
(br 94
(k 8 5 12 0x21a92c548683dbc60e1e47b24df2d921a4364a41482be4fb0b77888f7e92d50494d560b070ee3e66f0d19e828a3a3df3256c81648d30d550d22a4690545502505232353f0710da391e4355522acf40c95bb271368a80ab393dc55ce1dc92be47cc35b223254e8715042d45b30d6e83be866ecb43be5a86907376ea8520ec529a5041f4be3dbbe0f1578c4c778ef4960649492b9e2a08167c94d93751e14340c4c206a19cc9489a4ad9105369396785bd0d258a8a1ce53aef9486ec9c6c9ba9b1dea12a2819518ad0c6cb1442bf44994340840c552573ce66e254f9534898c54d4f977ce5e309)
(br 130
(k 7 5 11 0x1bacf2063c69a31d0392b9c64abc5b8b726ecf9293716f036c915102b724a4958e207259ba35ce22a9f3242a64ac7115495ce39d9e64cddba4b5e309137849f646c4cc94cf0fb35b0481468b711efd3ec4788f2347ca059e194815bc1c41d3e19e47bf50a62c944a441be45bc1d1b0d6c886b64929024948146886b6532e70954790346883b6502cf23681b25bb27)
(k 8 5 12 0xe492c5c9f093d35d2992064251373889b9e6a3a532cf0a1678cf8984fc9dd2f923244d9e8d8a71544594349d4e1dc83c9caa6f74b249a8d946a2641cb293b93c559208344cde464554cc548973c344661a4353222b3b090a6e8574a359e2e33b07b0f7159dcf426f3d4d62b2764b14678cf4c8af115a4c9df23e4932649b95533d1e1f7152353b496491706598a1a9909f8d9254e89b9949d46b3c4de26254c233c67a752511e9593be5b2fd0d912a4cbf426f4d07129b653b259391524e2a2d99da3444d0a1dc36527a3c961a49c49d13a3c962a9973893b646c89d24e40df26592893bc50a44c89a37358aa6449e361cf2710992c0d3a8d22a7788ad564e5549abe51523210b418ac4e0e22b3111598cdc3e41a9bd369d92a059e19f3126af91f30d09996867d453b8a8a72164f0721a9388d91e8567bf592dd))))
(br 87
(br 100
(br 118
(k 8 5 13 0x1d3213e424d3a141a1c844ebec3543183fa64de9d90ba4ab1541c8687713a22d265f7d86383c9c428a1a382153a28502638384cc849abe41e69221a45a64ab156ac4c8a811cc7afa5b153694213978a258a0b798e0e102b6cec28a0c4197e7214e18ccb3963c540a397cc7154ccd48a915409154d56189b553a15b90890a32631153ae90c7455f64641955d31a74c5adce43592363c1c4ea0c9087b4b450849d7ccb15a186383c4d0b31)
(k 8 5 11 0x4c4898a3c25137c877102216266398a7418e9acec9e93736c251b4462a4d411f099cc557a4243c67b3145403fcc4db154cc35aae71f21e2bd9a89d3e61a3141fd269d099868d51ab2112137c342146d37db53a558a842902275fa13afd314df0718a3553af918a24d3a3144d61ad512b9d8a12648125663a4a74ab15938d50993e5aa1fd470b23b85f4989595335a64c68513b36879077428856aa64be6f8aa7662e9))
(k 8 5 14 0x25a31672f113a7cc248688491e792127f4e92321b0740b64948f98685abe64e84ba49c896ce662274ef0a3c5676272f9ac89d84cddd245449df30322a1f5324dc4ec4c989137c95d021328a9f45a9472fbe49b8f217cfac14984c97ca1c548aaf498a433d22a05fa39f6434d3dcec13b098a85097484a75f222e81264535029d98cb5e2d525a4b62a455d226b2b05d78cc41f5e2b50fa22a94bbe623a56a851f24deb24548aa75d228450e727c98c7786b3e831be53af10dae99889d3a612810fa4e8a39db1574947214f90f640ba43f90214e811f53af198a65aa3b494a7295be4445de91c257b0f0850faf15a8184faf10de951d2918611b43e9393c6623c6125137a750283))
(br 77
(br 94
(k 7 5 10 0x434869f44542472950c95ce24a7b1ab237489d77c241f66aa381a4fad55b8f113aef0ae4e9843651e6a9e2698489c9f45b878ce59ed90fd38ba41f62a25b0d11a4ebf5b2102d578c4c4553a0854ebf5b2354ef74896b542743fa159f350d53a59e8178c24b32b1ba3765216eef429393a5e30f)
(br 106
(k 8 5 12 0x42512284fb2918a4a83eca43ecc5427b0ed3a53a1ec74a844eb9c7a142e91d30981a34819e2435ce56c78a8478b9e261b4891e2a114f769e2e798a64769e20de99939554e662b28f123478c14ac8dd9387b0d26d98879226536626978a665a20a305326f20ab70d67496f098188a9153e65b3113a77ba44e50a262859a86d0fb354c93713a2747b2bc4d022060608598a8467a620b709262f921298b3d3a812b242a665af12ccac435ce16e2bcac374be13359154ae7b428810b53d8ed4ca144cb9e2a45cc50f67d18b2b7888b49440e56dd096c5e2612b2d2144e8fa8195bc42151a4ad6a2149586f67a053ae98489920440c444cb9c5a92a0da891025705f4a9332d959a417cda256573484258a69468788b25718a5f3d8f11ec8b4ca166283)
(k 8 5 13 0x3b43a474c353a83125376622050615c40d2a40c7d62ce58e1f49882ba0d0b3978840a1a8b22a24a8ac35073973a641f27e98a5145d390856ec3e62364365828113173a5436444a1e3a657312bad498a1e20a4c9b32b2b873a5442c3d02dd9488d1b2c5226226d91b2dd2482350a89b64b32b0851132b4c92d4158a1b2695a84ccac215b25944cae1822662add40a0e1a2d43e662a1a541174ee62957688bbb58b3920a6e82662a829b4dd98c3de2b7089a0446cd4969d3154e98a4c44ab741cf314a8956ea0436496a15ba3658262c343744e4de7d4a98af10237390d6c886b64a608b0d0e984a63152b85709cc35b26f46a7506444929f288b14fd424494206630542b761ecf)))
(br 137
(k 8 5 11 0x1951521a789ec45b9c8b88a917329fe1ab713b8888b73923264309ed0a4ec45b9de21170926445b9e2ad51b2212a1314d96789973894c44f108ab3d424e83d9dc86a8532e76a862b647c98a435b2cf09986b9c33e222767b7891722dced541ce47c90d6c9156e8d91f28ab7441dbb2909310b4d6ec356e25286b748a9154b5e307252315e2435b3395e8f13f4409ecb704ec8c4e9e32d4c99dda1425ece445692143154cbb4216765eb744197a1127b04c8e47a9314d3491c839dbc5ab2b1f21f29d3c56a3e4f1628852529692d9cbc57a454bd3c4184cf5ac35ce2148916e204f94988abc57b0725afd6e849a230d26a12683cd64e22431a650a24c7cbf62a9d22a96bc5da9f)
(k 8 5 13 0x2549d2c6ef26edd06ea0d1a088944b540c54dd4153ee71824ac4197e6e272f97886cbe477c453e1d2365fb372728f468a7bbce941488ad4dd40b3c4a8d95a927127156eadc6e92b39cdd12d9c90f25a36ce502ef9490f08c91962a472b9aba4738ef628e78ace66e0851ec8127d9f350a3aeeef9688504fbbd0acf9ace5e2bd08d7393748c81748e927621662dd878951ec8a916e706d1166b5a9154eba5062773726e919a481c544989524eba21467a4a064d5155ebc42dd2a499294557a41449aa31581b7656d5)))))))))
(br 103
(br 137
(br 100
(br 65
(k 8 5 12 0x4b42465afd0f55b95a246de731d21eae97ec9c2bdea2bdcb390e9489622c5ba4a8fd5a874abd5b151d27a9119e93d042b146d74c555a384ad1ea2b5c21633972a065a13d2b5c2545d2697ecdc2d4dd7a8dd909110309ad3f43969113a64e2dc58b967226f390b535a7c588b7a1b746e86d74ab62b291ca2b5ba44472ce67a2563d8854f9115ab8450d5add96896c5c2d5c2537e8386723865b2b25aa192a384a69f8aa749b93a27315275ce0d28927515095cb6b739728b139c4b5628aa72e57a888c852d49c72ce43a642938e98a9a54b0d)
(k 8 5 13 0x31c448895b9cc5ea5a2dce68109d4a8a154b844f83750aa16389ba261a54d4f1d23f4e9a8c8c3a6521d329a895196cec509fa70893bf5d3410bd7487eba53a224e586ce42a52a3f5122858e0294e73b90a728986e24aa454e13766213e34cdc4550aa514add0734695344474bf50ae15697c5692d2127e8fd96ab50a0f5a8cd4fd13b15b677ecb6de07aa85caaf2b43d5cebd9c8dd2b52d1d22b4b657c8c569d2e78a93915f3b1fa1e454a3491115548a0c1e5a856e9ca6f1113d5124555ae763856ce453cbd9cbd45a95ae114a2f5ea214a58aba44555a3d413f3bafc560edd16a2d512e59487a94b3911590d7c4687bc3b94dd08988852a2473909358a82850244abca59cb9e1a6b))
(br 115
(br 65
(k 7 5 11 0x1aae914252c54143156ab9429450b55d226f510faa18ace421b259692121aa1c9485728e5052a06830d15a529d2d59cc5c9c90e4e53a0fe9d529ba545ea0a586a143f8731fa764a485390ca7f7287d4e49ca1a4ea94568e94293b3e94e2a9f1224e54a3d49cc55023d49cc2440c55aa3d494a72e5212729099cb562e26ef513d9ba94529252948a90e52cd47140ab472a347a88d0fea574a753ec1)
(k 8 5 12 0x3044b5439aaf48c90d96884a1a9f31eba21a96c5cc7428572854f8a860c949ac5488a2a9518e853844250a22f09938c78aa46e2ad12a2244953b63a6a8d0da276c74d51b516092d2521965aaf42925079a68d510335a7a76c18ab944547aa251952852a35152455a4ec4f87d72ca42448ec711a31cfa2343d9327d50b558208142c5c8b9aa284ae9109986a7d7b39139273352b9ca1d23fab44e6124346ac255abd8b850b94992a42448acecae0a1b5a771543ab58e9b))
(br 110
(k 8 5 16 0x2846b48c4690f3708ca34d626e4626e6e912469f14a1366b137314091514b2d4287e923a1a34234913990aa56c88110a9122a8750ab44f919232f9256f51eafd4093b6a8355072b09ea9a6f4949287f94c1c3d892a84de8395a0412594bd48540a7dc239491a7c9aa2a569154e8ad6abbc2864e3d4a1708d9086c95427acac869ea61233154090d22aa16aa0d0e394428e5449ac4364a3550a8352ad48695a394ad7e93109f39c364a1f32b24a49653151518a95a72cb5423544ea7c4492595d044de2a454b54f8a1c55cb297a92d136185072506339b949892595873294b2ad6cac43e8a12c92913652a9b0d1ea84894a862ad5418354fa3f91adc6a9154250e41d233e8a510a7d4f86a8a143954a509b6ac255a0d6a190e811f21375b84b5522bd)
(br 90
(k 7 5 10 0x3d49d384969253e4529073ec553a08594bd42765286c95b25441f5031524725708919154954225b15142286472541b85ab2b1f20a18aa04874e92d6a88727488cb446a6f0d6c834a0c48e4b2b0fd0c32d41a744ae464ae5ad570ab46a8ca12b2d48cd6e5)
(br 80
(br 114
(k 8 5 10 0x4fc446762144297c88a6aad37b1c1bd112f8d54189ad262a1b26f22256b54ac9434fe230d026cf70daca0672b108d4e870a2a6f63c648a88d15e9f89ac56a6b14e89ad0c8ccfc1bc564867f2b0af5888788a144da4a2f3531373f9cc558e17c23672ad11ac1067ada7e274818a841abd0ab16ac8c5461a43552384a4b546ac8c268993ecd452562ad23258a062a2b486b546ca2ab122b2315a25b0d58a06721ec43b1c9ca062337)
(k 8 5 13 0x1822c4c17a87d1826b6ac8c8a8854546ccb5ea364e14642a6829ec8e4a1c33f153370a970c8daa5904ca0460a75ea304ae9827d0c14e8813066ef5435d24342358229315246a0bd5629d9292129315060d862b371c24564b2d6aa0c588fe1b29d8c8b108d7ab666e2f460a749fb5446b6458b864614958849cd681305ea38460a2a7d6ac8cce424e1246ef3042e8ef364a99b32d40982f51c2c507d7aa6e205d30d1ea70840ba66e1828a9d35311595cdc454fb3f91b5507390ef608e162891ca4e17a87b08e875e85ea7e70ce43eba45ec544c673371c32d6aa444951184892ac5b2495117089eb14709b3252729a93574c563210ee91c2c50856c9c3250ca74b542c5d315918d5152a8a1335041a0563151394b58ae10e99ab666ead))
(k 8 5 11 0x494928b76ac2456a4ae512524a4fe72c5122fd708c52c46396285122fd72cb43a66a282c72ddfad926a5464a2b448b65fa26e7d14d56b549ab6612bd25a42894cb5ca13f090916a8d592ce57a4fc6a86b3567f395bbd43865a1d3155688aa7c9aa22e96288126ad9253111c24d622c5728d90af8aac43949aa7e222566f3955ec54e8c52dc9c93560b643e9091b33739af41ed2570837b1539729391399ab05b20e94a66a40ab4495d3395e96d1b19))))))
(br 119
(br 122
(br 156
(k 7 5 10 0x9b932223371ec1ee227d6aa84408916a846936d508737819cfa87409290f485315ab2d50850d0c2353231443d0e824f4ada632d48c8de2b70be928a1c953a1225451e544fa2dc17e464346ca5e21035f0f23d8d54084d97c454f68748cdc4c8fa50d5b43843354914dc8d42bd)
(br 120
(k 8 5 11 0xa512b3d1239aa7427a7d4cb9426c528a5a8d35062662a456472b09984ac96838bcc51552825a0d2310e9f82ad42532f05d43d0d424a48125e9489b3165a6952891cf4083a1ca450e522ecd65b5548850d332329229b434f5332d25e53c2552d3592d97a0e8650e472972adc3e8d5151c59f65225f159183ecdc4be2b234f826e922568f25e9b2344d6aaa194ccc94c241f66e4f49193741979294dd23a1c5522bd)
(k 8 5 13 0x44484a532b2de354be72a14204fa60850e52915ec548a84ae2a7d0653e9fc4ae4a4950a109409f450d543ca129f8aa1e6eb526a0834fb04e616f0942836a946aa2495ad49b8b54f895b1ccf09928aac0e53050854f86aa0ca08d541909214919ba86562dc47ac5ca0b76c8b772dbe5207d94847d041f6fb29378308932940ac4aa823e6e9140af44a506b78ab746a9679292b98817e6307584928fa83182912ba20c4ead5b355252e59994916950dcb2910e505cb119f872cdc9b88150a6492887117375ad244aa4a26c1f49d41ac440add43298ac8c5288528652143296a92935450e526aa8522282c72062854942b565636429434a84dec70a527aa1a65bb2972870aa64ac8514b159ba1d6b2d)))
(br 132
(br 155
(k 7 5 13 0x8f53cc52d49cd243f8dd56c3048aac4ba9ad3cbe13ab120ac108592ab6ad4d84e5f23a66b15a4a845a8b56eb64928dd295221ec8f0f6875693913b25628c52ab255acb425b5b5691522aad1522b41a6aa838aa1d6b1101028d4dab65a4f52d2522466a5244f62a812944da92214f14898b35979d27d95862bc48a89192a8672bd)
(k 8 5 12 0x2c4c512540e0a4d4c78c8abccd5396ab4979199ca448a8dd16a4d9111ad8b2d9f9150e163cb4dd1d29cbc6564b435a470e6f27a4f8dd27a16c6294d0ec714329569151e2c59c9191ba4852d63896a53053767a20a52b1e32ad2724158a207056087321d7a919f8315129f096a1cba1cc5aa1d02ad05d2955a43a6e675f10382903608dd4e8dd13996c5c9888aac4aaa96335fa980fa8512543c0d6208f5295b0360c14dd9482362ec508520642cceaaa520a50b0482903529032592f43ad5e283))
(br 112
(k 8 5 10 0x27e95848b75431512d919031f446a84de293233384dd1e3e9bc96a2aa148c143a6420deaccb60a2b32d2233950b14928831f26f15a548d5728d54fe4749828e503fa164b3926e10ad52329d45cdf15509190918833ea1d42083a8b55bb1512f4785250656c85ab0581ac447923a4a223548ac44961fca1ab4544285027f9bcac2826a9bdca6b22a1a5aa4546f4085294937b549683a79070ad428795091588cdc215158388513f159ba0488919818a12229f2327ca0e2a9d034a0c418a154c965614a838ab550eb5)
(k 7 5 10 0xd51e282c8c7892a3644abc5ba284856a84462a9d13988b556220505222d560a0c4550560878a341bd422466f96b556e911ba888b544488d6c888d7230dd4793f3598a5ba444ccd22d62225ef10d2b58181a62278ad5b283aa8b526437aa43c5062dd366912f3c5bad92460c182ca482982f141c0e56a5))))
(br 77
(br 149
(br 120
(k 8 5 11 0x14add21291b542128748c4a84d509bdaa52b144a8a1265ca1ec5be63236a82ccdd8aaf1155282050e836a89bc55297289d89a4e906d53954212a2524dcb67d40b944dd274c67a39440a0cfad55789505f1026941a945288ba942de8352d061ae52621026f919354166e5345bcdf2341b55eac126a82915409356c85b0fa6acd4454fa9c96f1bb156aa052216dab9ad1505f9aaa20dd22a696ad252309918f51ea3d50940b761ebd)
(br 110
(k 7 5 11 0x135a1a47310d58ac245090e20a5d294a18790991aa44244cc5444a0a85879094542061298a149891522ae57ac8e520d94b421533159886cd364e8386898cb509455aab714a3646cc9c4c5427ac55020f592cb420d2d7cc9c2b436923a1ca5424a5eb154e9310f2a11318aab5aab12122865a4247d97909212ad94a1a4550908584c8daabd)
(k 8 5 14 0xa12128315a2b662494488b198bd45f5621eab1408f552c553b0f0d58490917a2f6522f5ab39253157ac8c3da0a1649950842c14a1548ad1370f5528a598a0e2a9d091a762a1f4a982b55620a18ab541bd1922b059b820e2a7958abc4e88288cce65b3730892c8d0aad62b840d2d5419159b8a1a949aa523a52952c561e08357c6441824a81639b49d5092941563150815095a852a5c22141a56e3862b0f1025ba2a18a8348c70983379ca85eae504697e1a2b64a1029a87d5bc35061597c8589bd5b0d3946092558bd66e4c63217a2f50b090fa214b1948854ebd64610d41a141f5062f50b0907d5b88697b3792c9e0ad9)))
(br 155
(k 8 5 12 0x84a2a6a8f5275b21254e9aa6f36516b11318a9aa1eac16c829498b54de6cac5173918e102c757892c9c8a8d594bd57a2f515047af517231c3191b2f91555e8d9386333f9ca4411a3d54a7312f7aa741cd62c531897bd431a84a9638a121c5089d1cd157aac4293157a92584af5bb0f17a988bd6c9311099ab64284489432d62b8632262938e498c5484af5ba03c9ecc24351534cc42846192c247c90d4694ad9030a3430a042f9ec4094a73988969cc509aaa920a6ac5612dd63ab4142d52962a62892902a11e26ea958e31420542c70e62855f1970828502c724a4965a252819f89da062ab11155091578b05eae5)
(br 167
(k 7 5 12 0x276a5285ba1e2a56cadc6a88ac34d521a456329d739310be8b6e88b6cac48a84ec955b868c545de2384f143633391b2415097380fa6f2358af174870b14bd0e16297b398c8d5425196ea4482895374435b2838c88724e1bb318aac5ce21a4e5c31910d8aa1246440c548aa3d62e78bab4435e249486bc62e0c1348909a4c186bc4dd5288dc65c2e5)
(br 122
(k 7 5 11 0xdd162791d259292224ae2f5176f14227296a05ce6eb1c4584ecc62e5062af11234d447578b72f54213992b9c73cd41351687add1a6e88787145de2b7304de9107f5881e53ab173836a0458a75422048f24a86a52b746891ca49fa2ab16e860a944586f3054a4a52d06fb3d5d1a6b0469c446a5448e52dd5b84a9e5828178b94354de3048e0692bb5458ca6fe0af7f458454c120a5fde2b73991e2e83)
(k 8 5 11 0x3991c8b892ba472a730d0ad86b1dce43c36a0c358698ac5c234e225a60a05070d78872c35baa51ce464d93c51639cf18b85b9cee93743c4e7748f17cce5221e22229d9283cc462a214af7eba45288a98e855b91558b761e21ac7232739158b92ae91ce49446a558ed907c94a851f2295b2730a56c9fa614558edd56cc411540b954212540b9632143255486f20c8bab58a14b17020d43154ec3c8c9ce23e2ead11b08d8b9ccde284e747b9562e1)))))
(br 131
(br 112
(br 110
(k 6 5 9 0x11513e82d241ac6f8acec4155790ab43e6524a5152489f47915095a889f8aca502b51fa8a9491162144dd03159589390a814fca56af502156af594840894a048b43ad64a13794cac21e52813262aa1)
(br 90
(k 8 5 10 0x1bc4f9a4a109f4294222c931b1378a898cac8aca5ea395429d0fd338fd42872a75421bc5362a713ea0427d163d51a324ad42864a1472cec39516498d894cac648c937c55026b1277aa2a0d685456861f48cd4d292576f13e49657272621926d192fda192b464fb15408fd262949417ec9c9890e2c445976864a5193ec553a8312182894cde2a49c3793a875089552446b24214fa8aca5ea07d94a151514a254de91cace5459150e2850c2429f44547d7a84a9e43e9fa7142cdd3e8f)
(k 8 5 11 0xd2ad4942b5cb491caf51517a854b964a272e58a8e515ac5ae95d162f51524695b2591a8415b39488a115a4e906af72820d3a58a862b1914208352d4c9f398831bc90c8c9092b91d2456a84f547857c558a11a3ea14a1142286561bcd6af11e4a86fa4942a963c147a8c7107378a87324241a15fa3f418e2aa1119ae89f7e9312aaa9a844fa33438aa0d3a41442bf55211b42c840be9f428812429f9cbf55ac9)))
(br 122
(br 110
(k 7 5 10 0xb71fa13a5bbf64f3516e2d4b143858cd45b8a6cdd632b16ec993cb4638b116a4ae4f415081cd3eb12f51f251495e92b14141add3231c47cdc638912c66f4164c54588fa2d6668a852ad42764e8aac51617d4097af116351157a187d9bc56563651514abd1620e26b5288729a7d10f1511e8522ab1c9d02b54f8428bd358b139c559329)
(br 108
(k 8 5 12 0xc11ca1068545ac44c54a13e95a15279483e90d2525327a0ad45ba1a1f41077d408214abcacd28352ad441ade52f1058d0d1a13f3786a4a16215e7d95cdc94a4a839990d2822354a6705bd76827d93c142c45ba442fa7c4696a16a0d35558d4d0733988a11429d928f12922dcb5a6c9e5211a4a65621d16b79cc8c4a9023c54a20a7d18e92a8414af1a1a56835b8526b32b1ca7313e4353795c9d625054d25292a7ca4823d63274f9856b2d)
(k 8 5 12 0x94adc13a5f9c9622456efd1824885ece646a122a1f44d5239c886d0486cd656a560849d4a46a0c4e5068b5b88127d2b13712a8f95891d241f6473935ca57af124e57835ca57a43446a56b712948cd640af6722144d5626705e99e4e2de73237e8a52730d3f62ac902258ec99c8b11022050b3310226444982a5788629bd9339958f121a21a83a1b24505e218e9cc35932f8a89d2d64a10a788853c507330fd648a1608f15bce64616231d6e64a14255927319247ce43c56e0d2b72d54a18ea118e952d41cd1227d06af64d74a0a76254116b78aa0e86091225924cabe466b08322b3b6484d10673ac89520c265064aadde23248324a31d2a2bd154ad06b79ca065ae5)))
(br 82
(k 8 5 12 0x10d22ac926a4d592bd26a8ac444ade2928ad88f2d9069f08d4f89f41d54554a0cdc732b82b646c9554d4d614135af52a3c49594d4a56ad90c99086ba089f94af4b6dd22250c3ebc456b25118a84fc95b33108f4b53e72844c349c90a4ac910ad436aa6ba1c54a087320e7218f3908963cb622274b12562ae5648449444f9f46393f3756cbb9b23666f2b21a17a9f3242f5032b3666e8f18e4b4713055b2d8c71154889572d5cde6b1ca2d4a8a6ac110f27868c106b4fb249885ba46863eba62a83788729932d25b2f2365e872adc4adb2bd9685b10a9796e8394bc5bb3b)
(k 8 5 12 0x284c93f4315e23f5933b0857ea4a11ac111e48ca09f6aabd82b640d9ada3c4aa6a416466b5eb7456842cac26b277ed645e9378a84f8cb377e9459213ac92f5e2324315e2314ad649bcd632442a7413e40b255a4648cb253b150852b29f93bf5062550d0ad86a844de570513e16a71a98912b4de2f49f24a7ecc6466b13a7e895a764a3f52a444813c4958fb270d22ec9486a764349f93cb56a27c3ea043ea560a836c89a88141c544466e56c6b63cb4b51064e43986b63cb6224dc2066e868914ea0e2ac926e103594b5920d699122091a1a7506c98abc5caaf))))
(br 71
(br 155
(br 122
(k 8 5 12 0x72c442452b37b54789b282a943e87d9e90d1ab27828e51ca20cda3a61aa521a6a883394fb7b78a041b33b1ba848949c5b270dc53e2524acbc30506a522a92b86561bb2972ad49d915888fd14a9d749b21541c50a834149da0a6c9bb2f1b24349d738e11c3255a9bb714f8629550506920542e916a43492976de2522fcbcfa96b66564b4a49d253ce940c54525ba495b27372ac4205e220af16a86e9cc791829c9156ed0c374aa12c733c9f53e27a91c14950f14e686e7115a1b7522bd1d2205ca6e89aa15fa3f48acee863f65a102fd0651c65ea55a8810f23994c9dd0d7ac9)
(br 112
(k 7 5 10 0x13b1ba46a7c428e6374fd9db2482a4a2144a90b496e92c1ab5d22a2965b05418c53746e89d41a953e4147ec95cab11921067e9e41c64ae72528a87192a15114f88cc946a88d1b64a3e4d54960a8502cc964e0ba8343a8656b524e2f9093247eba4e631496b24d220a4148490eb592a1449519c1881368a934837a149ec9cb6a118a3690934a32494a11ab530c91a58b0524a58be64e55cd510af99dcb656ad)
(br 132
(k 8 5 13 0x509b2c112d215b2b507f1b2692d54a3a48ca96723049a88d0a545a7562e920a4948552b6656832722744eb0443ad64a274fd14ac110a88b15d214b0511a52b049292b93ad5b225e1f5f252ad5ba9f23234834bc4a16287d1cd82910e6374d94389cc9492b644088736b76b64545295d34c945a92d8cb64738d98cba43c8e63e56add4f91928414b2d92b6656ad1253988556c7d56892b9c1f53ee99c87d20a4094f4d4f2910a1928789f66ae924a4960a4964ed995af44ecc73f5bac9)
(k 7 5 11 0x3a4ad20a6aa72c110227a813492a415b22864a1e264d6dbabd1e2749b23c67222286b242da7dce2226cba49cc94869d28b41878ba47892582b66561922db751105bad9193050e4ccc13985ad6c6496b4f4592532430672465ba8763b9c2d64a16af16eb6662435151b2b517a9122a454dd56b1c6c90d454bd749ba4351b17ae978a7c1122f5d28125ad978cac8d886bc434c55d26eb2676a5))))
(br 149
(br 145
(k 7 5 12 0x3a4292116393eaf4be234b1162a110a78a4abd74c24818c520a9fd24a1b1892c143945855a234e305a48829f472a2a1a461968ad22b518191506b108490a34cb64a2b542c525e38a4ab543b843792a2f470ad64a59c307226aa0c950e15ac94964543584d52a6b78af4be49492ac49c8b594850a0d02e517a988c12f48150ba4418bd74bc50ef5)
(k 8 5 13 0x1e33b0c178b5484992394d5588e51caf160db4649e21e33b868c91b2c1b69c464874931789a4d952872b2481c65c21e2c17aa54708e11c2c5212b11c319508a511994b856b2524a868e124a2726f708e134840b950eb11b23661a22a29b3b81b85aab59684548aa154a7aba44b55ae1649032872d07996ac4818855a962d516a2b562e516243582d982821612d50696a882a04d57a84910284881424924b13a392130321a1b58a4262a6952b05e23c421519748d521a27606c178925395056ca94968f1749276c882b660709121829592965a2872d415922126f24b194156224b291054290581b556ae1103948a8ca5c220b299284e8e986a126abc46cc15821032949474b246cc14565ab2d58bd73683))
(k 8 5 14 0x111081a0dba27cad2a496a42c90ae81ce5cf0d1256c858c34951b29cc95ce214d918e6c84fc85cf6310d73b25bb311ce4b481ac55a2b59218e34cb448b7458a2e94a0c4458e43c8c0d2e5589295ab9e4a28472c0ca7a2e14ae74f850c5672b125a9c9032074f2063753a73ab881a0d22ad8cb84324c14a92d92872ca5ba103365027d2062159240cd940a944a4d940929708434e2c91fc72c0d4a4b0dd4fa1c52a0a45de2c11ba6491510325b95024b60a207256c8c93648b9cc92d7503cdac50610b772ce731e32914f39c94788c12566294881282e592d441cb2558cb4a089f4957b39738e512ac909c9632992a7c6e841ce4dd4fa1e46f5)))
(br 155
(br 122
(br 88
(k 8 5 12 0x2d49292b70cb474902fd0959f48d4092b32b646a8e9436561f4d54c6461b2b51d29d92d74354234be8ba788293a9f1aa8b5787ed443a5163153f3112f96c144593e544bed9b7864ba4e71c2295d2495ce9d1aa274e28baea143f5d21fb554adb23f52b3e8c94965b2719287894d0c7d74850502e51ca49dfa43d8ae99f8d93f43a66b2524b2325292d649487ecd4729950592d0c73a1e7d21e1b34392cb53e731d2274e1a19113e8e90fb2310e9f923276c94f89d45d0eba43c73c445aa1ea51d2c998925192e52863eba50315)
(k 7 5 10 0x284225e295a9452a7c384d51eca59593f2f05d05d42a254a13e52902e597b24948851274093142a7c42a4b2b7092b6cad46a898c554a49c05b4390cfb154092710e286736f9f8810a5a8c344e9d262d644c83c48e87408f1102993d9f45758a82b56561d2434d2a520a49de3351d32316a7e93a246a57498b59087cd64a3962a274829cca6454578b540bf46ca0b0d21d0d3ec1))
(br 112
(k 7 5 11 0x212c514243ac44b58a5a92d096ce62a9d58c645aa2a1f41f672c58481c53aa5588fd1faa196315748851d2a51324294a39622c522a0d33b2bd0940ad64a9f0e513d6295558a721435d2d4fb1518b2d4e89c9d24e5ca9d2b45087ca13551518aa864ab540850ce43790e4e46f52abc9d8592b65a455422132382ac4ae90a10e7d2463e502a18aad5ab2b)
(br 132
(k 7 5 10 0x13b3042758a20b6d13b5d3eabc8a856942c99c8a109d2ca7e4ae7095ab64a7e8fd4158212d95c9492a156ad901cd62fd0738c846cd5e2c5ac93513552840cd440cac3f8614090d63151fa14b192166a88b14fa43c455e2af2ba1bc2ba6d2891c3e8ca7f73ac5aae9)
(br 82
(k 7 5 10 0x88cb61a92a7c495d22d61a850e9ae9aa96860a061af119273864c34304fa86a05e23552939c20582f125222c692a89556b25d31510d1398aac449672c173888b546095d4ec94305022153e214af3553a27e596bb0f233393ec55d21d3256ccc44e49cb261a41482c95b24944e9e260c3464a463c4e7444a23ec55d327)
(k 8 5 12 0x49672c11420cac5488b54e4e522a494e9ae8853a662d55886d3546c9e2b51aa4952724f594c56a6f408e91d2850e986a5af1074d4549b7c544550d4092943494a1a0866f0f160a062a7d74828582205d315129566ba11d02f16ad4c2066a788a9c5456c359206f92ad42d53ab16cc9e564b45ab644b48586b94868e594a4ae921a1f65296bc43c4d264925738ad0c54292a3255a69162889027d74c546082049d1f62ae91254ec35cf2710d568952c4a0ad5b249488840cd55a1027d4ec54fd74cc53eaf)))))
(br 106
(br 87
(k 7 5 14 0x2a2e94c4aba86e1252728abd0c8acc410aa590aaf3b749ea4d49aa16135d27a3153a3d52a2ff53ad82a8b2a513ab170ce4aaa622958a2b2b1508258bc34ade475a835ce48ab85cb2d05097cada86286ae6f70c8c8490e53487103568799ea056a03d3494336c8d6210b2372c145a84c52b3d07ca04d67d0c2294d22c96f43d02b52394d13a11cb287122534a6a5a4734a958af1)
(k 8 5 12 0x22b0f10ae912d2d50add06b4488d3490e169949ac8760bc4429ba11a69305e23c65b311239ca5a4152d3692114a58e471505f91c15625bd67081d260b4f07cb7606348a542903105a783e9a4f9a1a14de4b16f2392d8a84b2de472434f81a1d6ae11e216f152724ec8762b84f122a789a65a07d6e8691bde2b520a4e4de74ac50a41491ac4b4887abad45abc44086b5293f3790edd81c248793948e12525096e8ac887818a4c0d3a284451bd0b2d13b095882a34f259bca9a9e2746d1c97c23a1d82f5))
(br 120
(k 7 5 9 0x24869a683896d3ae9081435ea1029d10dada944b54af59c824c3440852c343fb94be9d74b246494a4a5ea424f92069d881a069ea56ead48687d7a91a4342062a49e1aaf10da090d9a89fa6bd54a56c2562a10f4186a944c8991334186bd5cac1)
(br 134
(k 7 5 9 0x4551908cc55929d09cd665a455392075b64b944d4e55892549d6a8c94d82b649494115b57ce59215b4ea833b465d224a72843a256b032ae4a4924a56a856ea94a6862ce65a1632f15581ca4368a157ce59214b1574939415b2f5)
(k 8 5 12 0x1d25b0f5749c2af59c286ae2d81f5ea72ce55f23052c3c8c9193255b318a891ab43ec15b243c64a95ca22a2849d9f23e55a8592ad4568a6c54ae94d8ac956a8170882ac4a89ca4164ab5072d5e061f62a08740ade73237a85abd45095a70d742d5c24bd4a16af532a143e887204b17088710e10f2340ad41f502b17ac55bb291821298ac3c8ab242d5f2d9098c55628c9213943fa331564ba55e3748ab948c9ca232af8aba54a24ab5091ca64ad9162e984921424909552c481ad65edd0ad42848d5f398cb94649f2295199ccb412d1621496c654a50e4648ca15a91910ac948c62a8650e62bfce414319a1ba55f157088a94192ad48a881d04a19291524a8ac8dd2b11236cb0436583392723d90e454c12f8af17e4753050c9646505255aca5ea9d))))))))))
(br 99
(br 137
(br 79
(k 8 5 12 0xfd394f11f23e4fadd1bb231155687d4ccc17a8c11fa2e62a19512b10fd44b25ca1325b8f521592896ebec226722c4fd0f59c9299bc3592325c22b4325f62da25ba5f1721155cb25c217281152931e25b87d54bd5ba1fa13a7ea255e4a5bac97d9291c2374e140846b04ad2964a12a449393edf43255e224f32d25a609e23ee2a819ddbc72898d1de22b4a6a5286abc394dd94d5c4682255ea5a69c34717dfc90886ab6ba252c1266608fce62527ab05e23854d1833b8ad9dce6b)
(br 119
(k 8 5 13 0x4c4e11c3190ad6ab741cb67a187ab14d50f554b867e3944555a72a86321aa14ad596d9d2b13d6a9b34778890a5a2b4e5b3d0c5356e2432b709212432d6acfc92925509b3476e87ac1c509cb190c55b93114b2114b2d6abc456854ca56e20ea90a192a45c215b2d6ab770e6f1c2628a12c62a1e32d6a8a11475bb74264e15094778b5470854a8e8d1f41627d4c9c2a16ace4ce4543c58ab7152e11262a5c20c146ce652d548896b54a1acf2918a4e51558a1d5a1262b51a224e150b549089ad262a0a523a151ab172c8c4384cb15224542e67214d5cce62ae5589331ca56cb45887d9c894b94569f44ca5291378915b82a65b3f43c5451d0e14a8756c45aafb)
(br 87
(k 8 5 13 0xb108750834a147d4cbc414af15b852b142566f98a6410ea19e9744c9267d6a8a514a8b09931a6c1828aa05aa45d4a6b73a441bdce244459bc918de8121c8a86f52936e76aab44546937834a2a6f22afb22b37115b8c8d4206f183398acdd232461334348e5a24c3ea662a0d67d0d66f11622cdf4394bc5aa116894644094ac122a4988b4ed17529ac8a82e91536942894ca6dcee513229e5a568f5116891aa3d5124ed4a15babcec50b562a6b73890bece72b61ac6988929122631226f3ba9413b429ac8c86b1b65a8137c1c132a12f850a7427b474c8992053a573bc8c26557274de4dc2b869379dc4292226642a16a844a9414a6b2474745893265121ad3d252f5409b439cd62e2999ea141dca1428a5449029d9cc55cac9)
(k 8 5 13 0x39446862a6450b855323142245b2b71b272842b94d5222e1508e118256b55ba16edd1c2c51ba1fae558872bf5c2a1918388da484ca42852ce62ab17da1c488d53154e14f2d8c8a90959ca9c25b39629aa1ab154c96448c6acb5529150835cb41b4a74ca7496bd44dd0afd25a14b2d7a835a15faa9648ad3d48ca46b707cce66a7aa95b2234b922253b542b26907334cdc70c8d424846d0da6506942c55f6b113b7d89d9b840a9cac9ae5a3ed1758b25ca24296b247092d64c1c1aa612c85c9ad92b71ea298d61ac8ac1dc26a8385423bb552212d255c26b1fa4c8fd709dd92a9276454fb648a16aab5ba6f))))
(br 112
(br 100
(br 131
(k 7 5 11 0x8524c8aa3622a95215024fd0c4293b3b89dc55db311194089da749cbf66e2930591a3c10add11e88d75ea7684990b218288d1da857e89f91baf853d0ce606b4acbc35a14ada875f9d9bc9884ada43b94e7b9dcde2aa906b9ca2a127375293703b9be6f1503dd4521448d6fd06f3b9232fbb50a1ac4082f976bb390d7114844090aed12142bf412940a9eaa2575b5094113f191432f9bc553aaf)
(k 8 5 13 0xda4b4a522b316e9150dd2544552d36a94e719252296722149f8f273968738abd57213ae51271521ea5172f5578ed3d48aa46fd1269513a5288948e922149d36ae4a8abe562544acec368f54692325f154a5ba61222428930db1109342bf4e64b4fd12a428774e89493a6f36c5676b9093428891b54a1dc934eabe6e8f06f1329c90f4b455c98d6d026f95abe2a3d44548ac3c49c8e56ed0963db752a0aadd21e6e91198bd51aa7))
(br 110
(k 8 5 14 0x12f10eef12d3f4e61f62a6f087909fa48443bf4e61de6f1ea969fa87286a70a4db6424b64a1bc877ecad0a10af512b257319da662b0f1fa20e9d8aa7c29d031f4a19187ebd4a19b82f87d2850eef29c21dde206ef2f8979ed4f230fd468a114146a9ee26f2c8870d620e5f3e94e8d12627707123494da52a3cc22344292d4e04ec972546a9c2584697c84a4363a4bbca4cac4ae4a2f9159dc1cd66f4892539c49cdc498949f4d611e939bc1d3e037a153246cc48a9498dbbc29676455ea1743db54a54a5154484c8f72f11a4c9bd4f3709953850d8437a9daa246870bed24dea77ecac3591e11f5d5286148dfa5564208776bd4264e643b544286b37a965a12da3cc44f9333b8ad0c4ceb21ac89132a7a4852ccc4cd24ee13e46ccc29cfd46d2447937437a89594e8d50c961ea9)
(br 80
(k 8 5 13 0xa9037aa51af50ef4385111a6d37b1444a6e1532d828872a62ad52462a51a21d0afd043c5443a2d624dd235485f0be45436cb58a6a9fab110e1ad1aa99c99c6287a92b6acb444bf50a1f29d2647a3f43d4fda0cdc9cbbc17cde10a6f77cad623147e8814ece43144abf4e6429bd4e29c538fd959ac7ea56731ea234d57ea1d521f28527410a6f53a644287d54a1c318ef36842a3c42a9dfa11f373bd3ab18ac3c378839ad521dca9439269106f4691522a4f48544a640ee9d77a1d5e24b0725aa0a0b2320e0dafd3d65a48c37c1e4a7312b91a0f3913a41cef3682fa74839de6d9cc5562e5)
(br 115
(k 6 5 9 0x52a14a91256aabc4884f572a51622bc7344c95ca2542e4d289152a57aa3c13a81729252a425519529392762a9f15e910855c857c653a11b2558b951f37)
(br 70
(k 8 5 11 0x12f7286937a1448c0c889f256d070967690722e227b8c92f3bc4dc3c9191ce44e4f5778f52925f4ed4e20e53b1442a3dca1030b30f0e6e5a0a3ca7a186f2128387ab150e4bca541c6241cb28f1ea265090df0f9da9c7287347898c3c8f428a4c95057a97e56b103ebbc2f87d48c1c41cfa41d4f2b3791b10747cae6e0fa76cac88c1c2924b95a3c76a223b5112584150b3f2fa9e462367d111449ec10aed444be12cde6b0d620ab14286b3d54a3b4769ac69a0a3c0c26b214f613145dfa25739445eb3b2fa9e1ea9)
(br 60
(k 8 5 12 0xe508f3155e4f9cb3715e4b5caef0e5122c54bc4b58b373d85b50a4be76fd988478994295f571728494d4f5ab0310a3e96f9889b13284c958b2d91cac24e424f87ea544ad263f5627d3985885f47a7c23d62e5428931ea670359bcfa9f54c1c90a62132a72247ecc50a262b2bf55e10ab910aa9123aa98b390a9438899bb565a2c54718a88bb488b96322868518a316723e4a96acb4aa9ca2a5ab11778b13b43541aa89aca147e88923daaa9968871ee733f09d0893eaa50e23c3d9bd63317a88f047ac5aa16339628c518a992b2b14283b50a1633962cb55e1334388c8c58858bd5fa3f52a62cc64b0f)
(k 8 5 10 0x96a144b64725132911fa3d5524990f5898a25b0f3954f370e52a42a4fab19187d628da10224c9954a544c922c527648e7e4b61e2c5192e55e4ca154f2b0f5b183baa4459cab13150e24472887c54fab10a4cf4ba2548f36aa5aa26442ac47686d2932347a62a992bbc7e827d2afd2322547d90b949139895aaeaf2564ad333b8a817c2fa64f93eac45887eac51e358fae52450a1f46b06b24eaaed10a4846b3ea7c359ea19d2a27d0a17c6b3ecad5307)))))))
(br 122
(br 100
(br 71
(k 7 5 10 0x9505f4692d3695f311439b9158d8a54548abc62e0d6a527e0c6b944bed3794b9406b4ac5d4a4ccaf2633b7d8af263294ee6ee727225a829726f369399891b838930e2a945ca09495492a272fb2fa162aed2765385f1379dcc6364dc1c4934aa5f3b8a82560e7120e389cc9b835cb60ea59491b083cb50b290813792942c5572dd)
(k 8 5 12 0xa486ecc6de1733f8686b11a2e4d66f27c5a8285c9acfd16f76ce4a49fa102ed9c8b4a186edbd111db399dcc62a293150fd44cd43c5ab318b93b10aaf22b112a207b3baa67ed512a57e2a3967e40ce652fb12d4a86f4983bc556205396ac42f9729f2bcc62726f1523ed5f2fa142765495f154298c96c15da077409122a52a13ba0cb4a931c542f85450ab98a8951c412d9da7e529bcd68554ca5bb0708bcbc37a862a0ba6f5c86f1264ad026b06f48aa5ba0de6d22c58a041db31368369bdba91225aa43c9f9424449fca6ce6f4a80da374d66f2582b2775b11776cfc56e770f2faa51aa7))
(br 135
(br 88
(k 6 5 11 0x3bc21e5a7725ea712d95896bee2e1da8f2a50e1aa1da873b94f2d14f25ada2454a4a24aef849111124b57285a0a9446c8d275df311f64e9ce7789d8892b39ddb15)
(k 8 5 12 0x43c448d22e2750ea5111504a952a6c4951a21c92983056e86ea251721e8614b2d4d43c4879ab75f6225112569b415deb7096ade2a4ac1ee872d9784fa3c438196de874f847aa51b4392852c9425f3b4492b9fa1492a5e4be7715a092f1439292554b0497c56221f69f1f6a509fcb4ae8af2b7d8adbed6e2dc4794ea946cec102b94788d27e5c9028f9584eeb69f85ca95032d05c99503157d9de879cbb49da7a97843b064a25416e895488f10f4392b76122bb3578878b046e8dd398576872b78c244391a7391712a43cbde28906b4a91221495378ef5b88f1cf2d276dd22e6f5286d1dc778eec510aa143889222fb23c444be479de6b22e2f9359da9d1aa9988a715e60bbc398c114e7b57dc417c957d85f23e5653cec2a5f61527dbb51e1532d13a8896e23553310da6293ac111a2b32dad8ada35da8977a1e72d5))
(br 115
(k 7 5 11 0x46c92a7ce51621aa45582dd4394c8ba5216294b955e0609948d92a7c9886ab06e294ce50e112275721cc469634d728af172871833b9cc944c512395bb29b7d0c529720f6d557a6c11ec19884fcded5948dd2deaa054cb6df4311e8ab044de2b114f83768729305ca276276ed98c546a93f408a946ca672fb)
(br 125
(k 7 5 11 0x294deb110e6eb544383b50e37aa5aa13ad521d1e21c4ad52d52de726722a306624fd2b9c9175b8788f14ac5c0de953596f296aa449491728729409410a5a0c5d2910e2262e949cc9d95e2de9294c5562e5129358968b3c56526b9d884a865be77296e87b042aa653070af41cbe7925a29b498aa52e5588a0a9b0521d1125a11f3160c5c5368610e899888795c55da9f)
(k 8 5 12 0xef162e5084a3494b54b17792f11ad94fc144a48d252d57788d4a52f729294fb747782fb95626a90712d9592b256ef94b55e211a43bbc9592b22ab9a0bb48492995b55ba1aa2c482b565ea71e24465e3c44b53edd949da12d978535ba449da5e9f82c1c828d92e4b1948376d687062cf6ae55c84d8e5f05488871e3292c5caefc39bc1be0e15307529254f854c1ca8952ef29492a7dba224f11e22bc6b2354e4a478ce441539928a54c6526f77a45aa0bf070d92fc15635f07d8482147d37c1c92894a960f2b6c88713a5910ad90d91cc89454c64550ee5508c13c44d886b044d86d3c51e50aa50e3c43c50f391ba112a978ca4b32b0939c90e4c65218a49aa4c18286d23453942af7884c636a96ea45ab37)))))
(br 132
(br 110
(k 8 5 13 0x2b4f10ad928ad8a8a94951a2b424d3ec126c4893efb82b9c0e72b87850c14495430f7784fa547393e8d13f057dadc3c53e122d95690320611f0356c95ce3bc4fbec4a4736ccad6ea508f1962a0d6a5234358935386b7d9bd5225a6f12f37c949f88f73853cbc8aa0621dce8f92d0c23e764a54a2753611f1543cdc21d2d9f843b9c4ecfd1efb568fb4dc568ad1deba26ea521d532d08792b9e1e224224e73f25e9340e56d507ecdc488a139d0c0949ce5ad53f4df3f07396848b541be86959dc3c4ecde12b37c55732f538611cc3f4e6a122a0ef21ad89d4acedf64142e65f3b232126d524494a5ea554ccc4ed72284610d68d23293399b51ec9)
(k 8 5 13 0xfb5d4a93653cbd0f0a51e49a1947914a495689326cfaaf11e4de1efb1199b9f624705092a3d4ab19592556858bf414a8ccde0a7da7c49562ad11e2c55a0c182cdc52bed3f5d398ad026ebb2f95c1606d908d608875288729452ab443c3daa20a29b5d14d0f7f1025295aaf20a162534381f6b7154155f199b90511510ea55685691526e7b4eb555e87c95362424869ac116227c9a2bc57a7c36a1ce223c4fac423d5ec94e93b1dc9f935306b67114d348af23d83375285b891b054b4d1922bd3f114ac543b87d10ead268734a91522a872551ed57db9c9682b6872d25b05378d91b2ad46848bec1266d1530f0de914a87d26ca11426b24d1b0511222afb2f9032847d99c234e70f10346a460ac55b9111554650e24b0f628a4a4b3743e0a671f643e5240e0a4144697cf64945086d82c0c7d9431543ab562ef))
(br 152
(br 82
(br 119
(k 6 5 10 0x8f12dbda5f031b2fb1ba163212432f4b60a5908a8df4376843adc3e686d51325b9bde2469ba06b92cb4266d292c0e0a9102750add7ca0a3c55e4552d25a650a90d67b6aa36230f)
(br 110
(k 6 5 9 0x4bd0f3248da4aa9232355e35b10e7c9299989490ead43de3430f14792f085969cf4387a6c87cac428f121eb7a1896c3496bc5aafb)
(k 8 5 13 0x10f15f2d0aecde2a21d1e1bc8996bec969151732d8388f05f416472b12a9192d82c1d1a1728f097c0c4be069b91cac9d9192652a12b96a7d7307788af0aeabe72771394453e45c3bced2223446a24398ee46a4467ad97c3c53e464f15688babc5796e37ced22952aa888f110f114fae5f6ed1f241c4a9375f48dda2444a922af10e8f12a0c6c12fa344884dad9391169f5c92a6f7d883adc4785cab45c98d2383856c6419e731709556c85f61455525ab995bb5e2d922e27c358ad78c357253517121a3a736f29b1110e09176ce4db0d928af06adbe1b3b22a454536b70d9c90d5ca1c4b64b059b86c836bc572ad43d3621c3b8909852a27f3922e9f5cbb43ba6e505730d24248583050a93b889112c910d9c8af449366e4ac55f6e7)))
(br 77
(k 7 5 9 0x4545577b04628856e8ef46a44879111ba8f46b9c51dde51c415df2312d82966561ec7d97c469f6ef488ef07ea16561828d22b0507ca35426133b761eb7085828c1889154ac5ba454212263182991defb7683ea46a11529111ead6e891cb42356ea11421deb746a44479f6ad0ef7d857cb6472b788a91229babdced5)
(br 92
(k 8 5 11 0x930914a896c3c42bedbab70856cac4869ba434dd25b059b90520add7db9c8293a0ef6ea04ca3bce70c243bed6e154739473ee2a4547d829953220f15082c1cdefb39d5a08792b9c78cac7ea5a8a9152b49578c1c2bc9d2f8fd4b60a16c8f224888fd308999c9e25f4a91105f8893f2da1caf8abed3eed0f113b394144ca061232d9c883cb5e2950c62be8627e275263bce60e272102ada1abdf71576896d945391e102ad39c548a91547c6c415039081b51e4dcef3b8acbdbac9)
(k 8 5 12 0x9112a48b1482ac43e56e49562d912a2444aab5f6e712d48e0e14f430a74ca4707789ce13950c5f37a54af8ef0f65f3ea65f612f829ac2252a139524fb5f091196bf332fbed3e254a9c1d5aed09d07ca75032d09a1f28121d3a5916e9150886c941a61b377387d115328653ea4417c94ab69229a29d332396cade2d514e568d57383b88556bec22a859d9234ee0e5f048b56be4bd398c86b838f111715122d5a1a9ddac9))))
(br 82
(br 125
(k 8 5 11 0x12d0e5306560b958b965b0d043686b972c541ab355062a3543956eaf27e5af125a568ad6cc441e221b5f8ad0dca6c9431b2a1a55bb291ca11ed97699227c7283db75370f12222a6b72d356e1726b15227ae74fd9c11ae5245da5f091319ce8f6083655aed88c84485ca5c8e71aa5f1ceb960872c5417c7772c86b64b4d9252908c98ab952a10fae90fa1cb49f86bad83595a710ad8aa56872122a11e871b21b6de2824ac86c66f9f91587caddb39)
(k 8 5 11 0x2b5ce4b46e93992b9e1a8f25a738649e2e786894bc5ba1b273a3ce50ad97c3d3737076a145f8784285cc14df0f26ed905c9b339172256432f7681b45f43b566e2e46d2da850bed587bc51f2b1755492525355125aaa452b6c835d05ca25248a56d91b2e54689d21a88a2450e5e2866f14337cbe2a7725ead9ad9208f36cbc554c9af8b90d6c921b2fa0c55297892f0a996c6c5692da0c946486b4f92a192a93e49595af11cca5bb07))
(br 92
(k 8 5 13 0x272ed1da5260e4ac58c1c10ab183b64456564ad4983bb4df0520a22b050c64a4de10a6f3494728e9d0de5b9054ce5a852fac5ca1ca416826ccac9c9558a9414e42be73157288aadd232d76bec4156e11596bec97c1c4789b4ccaddaf10e5448ed394c19288689f72a2476a0ac17db9c7e9e21f70513699738fb21e49a647d85f83c156e41515095994de932b48292f8ac3ddadd20a4152a2873927250e8210da19bebf0712d9c891036d44d28f87cac17c8fa8bee2a435ce0df151229495b9c9b44fe7224d398acac2526f9c89fc3490bf5122144090a6b10206f57d5cd6224852fce62afb2829c9398d8204dea71379697c50cde50c93979de2b077292125a4164225a90bf6de7340c95883be65a948fb90a140fd3b9bc95a4d4e24c5f21a7783836cbca4c3d1e7dc55bac9)
(k 8 5 12 0x23c2524e5db5f64a9c4c9ce4784be2a57e42225cac953d6c569923254e3c4e7282c9ad839dca994dcdc4e48936447b9e860d572a84568225ca994db9e6f250939b9824dd3610f5ba8428562035a465f1564a9dca2c5b32b1626c92f11597a9c5394197bb5922526b0ed4a8c93bcbde20e6e525627d2baec142233972b2424aed252c9358850e542c14256a772b24f1979bf0e2c425e6f5089f15b3bcbd92e59bc1c12a813586f224454d2771423f5124d4b7ad86d214d25f1074eb6562254a6c344a53760c142de9a56cadb9673157391510a4e842c54d60698a9bcee41c94cdc17c9f90d6d12e56484c848933152264277056d93213bd245262a4b53208537912b122e2930590a5a997287b0fa1f6b6994883b8b744c85925f2424152215c894ca55dafb))))))))
(br 91
(br 119
(br 92
(br 110
(k 7 5 11 0x2fa4c4852d2da1c2950e4c88728723b79cc3790e35526a924241496bd646425f6851aa8a9294244b6126aa1d7a50d1522b23171a19332d7a92d1ead52648aa124b44b354c2bd2423d41ed2687052624c5ab2942c3c528899488924e0a22c529f689788930fabd2525ec4e2a0a535a0425a3f17e469339a7ca19210befb49839d55196c828723a0a6425f41455332d0a9378a991ca5eae5)
(k 8 5 11 0xd53b46a91176a1c8aa12bd212728b1909214c44a90a89262c187840cb6462631501ae872d54bd4286999e8729acfa0d743123091233196a14df050bd2462a4b5aa2a42fa1429b154a97a9f1265b4d59697a918288925a4b460ce45be862668f1598a7c9c92d8292d14196cc62a9176815f4d2fa531524c2871542a724a69a1e4bf6f72bec4294e13f4d0da839123969b2d7a9f248d0f27ae51311cb4396a560a394459cb2d528919aca19157d8933ca44918c248d3943c3d7af1))
(br 122
(br 120
(k 8 5 13 0xaed0c4f838a657a24ce55bc5e9cb43a0c5491a1210250d0643d3422682992f62b2f13244959576462161335046d362e2545b22a2362e83978859190920b3d48840c6c106c58dc5eaa48c53d331b2ba8a8c52262e4f60a2bb414544d6ba894cd0e1f3104ca3484932953582169a8d6284c62ed512245d06a5aa82b26962a34a5141a19439ea65cb2d1079693e09b6e943529adca0dd0dd1946d35aa5aa2361752fa19ad4b5513d14a3dd0cd6e54189ec6c9e8579ae86e591ca444d3111273468d560889b5450e5a50ca6979428d4394314391a865204da0d132d2a697aae49820cd65d44a14359128d112a68a798814e8723949b53203d8db4391ca57b39)
(br 106
(k 7 5 10 0x4144c5ba82cac4c5130f24a949314a450e53554189115192a528382882d764608d3750621d5d36cc61ea91362bd422a53f08b9ad53490a96ea47294194d1234486b48d5349958544a142a249f95936aa61f2d2b694839cfc17d5329252bd2865ea8646214a91b454b044891aada2446af61f39)
(k 8 5 13 0x1313743757a9c93984850af66b0f27e29a891416e942998a88d53450af6732306e9b3414c836a667216a2950e2153323a6cb44f9524b56a29f31395ba5255326a2a4b14d6630f8b844ce420cbe136349ac89398628894bcce6cce5432314a29ced22672294ed96865548ed1daa5292286728939c3c9787d4be4687a62dd4c848a5e2d61f490c126d423061f395ec6c1024ca0e8641c081489b612969be0a14396b944f9251ca42d0c0e74372c6ca1cb5076f06b29e5f7284694ce624b432872d328428fae50a595943729947337aa5ba20caa8469ced34327a5be86e50e64aa825554150c544693e41913a696f59c14293b7d5441a9a57b96872d1b23669a534549cc54cac35d0c4a83f24e86dd72cfc4890e5dcbe26d022249f86d729ac2246b9f889b79f4e627e2643690681a1cb41cd22bd50ce64729)))
(br 132
(k 8 5 12 0x912065ecb427d0add08d182a714b2d5e896a15bb0f25a43c7da1ea15e85286f48c0c27cde4bdf687a160a27d156e83786f4893e2469f052860a554d55063053edd1ba2857b0f39ca49e9f245c27b3922a7343be58a16a8712a50c9f43d0b296e89543c48a044998a50d2a5d0912d48541a1e459b42634d1234339a522161e8d8284a5074d252dd15541abd03266a184cd074d26343a3cb54a12f4a8a548bec3066a8c93d94c3d7af1)
(br 137
(k 7 5 10 0x48af43e94d7cb7448ce4749bb15048ce448a84fb5e84c6328acadbb29094a0d423a529122bd91898c542f5298aa444988788ce5f611750bb421e7f3996b542f53e484579825ece5aa2ae851f2c5034d36422875794b5448d22bd9e8a6abca513252c85311265e9292f54a9f13248d7a918a8c52442f58a4c445cca916ace65af1)
(k 8 5 14 0x14f040a862a6cb742663243d6a4b4d91b32910a94c3dbb1b12f2050f6e93d5360af11214e5152043c4b3655091548e22272f127220d0aa1069418838aad44488982a465ad506cbe4184817cad48cbb636456523144a9028789548c1450e5a4156a4f4a6c158a5d788f92841f4b216a85164d70f034d1e2a4a4949b6ba222951d2b59e8f991842a84256617cad65a27b29828852544acb43d87ca565a5d78a0c6284a9860a25a76985424b49378a45aaaf2228a9ba45c8ca443165a234850fa42925b24fa2f550dd4cc3e36286fb2ab05232dd9483ec3c4fe1f2907ca6e2e3b50f2d10e22a835aabdaa08d908836eb6411283a3c0c314d94196799844d34829129120a20705a1869554628629bcd28c9969a83a3cb5e2a5)))))
(br 137
(k 8 5 13 0x4094f6a94a21592af1aa6e95b2b739528529ad2a3c5154d81ab3952915b3891272a586a0ea61d21f62a29ed529f3b52ce44d8a50d54d95c8e910ed2d4d6094c54850b26d58b5506c957a2c51ece29a9cc34b9266fe060973477682e4cadd0f544a15623749084352c34a21cc4aae44b5156e9f5323748687b3ed5e537f1ba4561a1f4b91f86e9f53216215686dd948dd2e529c7d9d0662c5c8993e8b50ed988bd84a548aa1a5ea9421af1a395b93ae484aa69c9f45f7f0f1b88f1454bda3860a1a294bd849cc4961a1f65315076d1e9af1bfd9cd69f)
(k 8 5 11 0xd51ca436636f0e51226114b39263031cb6737cfc43672358b53746eae4c221b3f21a6ace4e527215d120fa6aa44e58a8d593abd174f1aa6485eb25ea46432663435c8489722d4829c6134337896a0a416633f054deb2d9d9175b878b90b9908f54548ac16624246ac546a91b39949be9ea70d24e6521eb3926e4e3f93b2724e64e99d3c8a94f9c8832734f93c355e4ec41a7257a76f509129c9c988dd9d93b28709b385393a0444a621ba6b121a1d9e7651c3592252ce64f0d13b96a4214d3b548e5276a59c8608fa52a0c60a8e6b14b3993ae53efb)))
(br 137
(br 138
(k 8 5 11 0x15a2c51994b249d926588a1276e92760aad52b69f3964a9c204fa102a76a8869ad7a1326b04c9adaaa17284ea044087b42b5420491508b52529d7489d2b6d5262499aa13aa128d4e72a76498c29c26e6e7f6a88c86b4dce486ab57a53c50bd4538a78ccdc5e95b290ad2f6a6adc34529da2531956ba425247145425ad4e0ab3b2b6b11bd06d564a2c4c5354b494c9440a6a326bf3b178a53b452a4a512760f2ad2747174b25069f)
(br 114
(k 7 5 9 0x6b24b230a144646c914a485aa4a4a6c86c2294419f66ac106b3191211135cb494a232364a14528a527a6932491cb5aa4a582f108524c86ac69a264811629f9193b2b645d06a50a122c4ecd4d641c8d9227ad545c24b3d6aa5361129568893ecd58339)
(k 8 5 12 0x276d51ab170f18bb043d476a1a8bc953221b3921a8bc95aa3d4294d5a68d576c9d8226c459373906d304d6795ea44768c15e8a50b948af6722d4748a5868e91e5da4356a1829529486ad6a24a45296b0d928befe1da3b53a891021fd4a3c5dac141a7c4b5aa1950d3c4ba7688b116d55a91704dca4616a88b14e81116d53dad66229c9f1e24b6222528b6aad4538849e29f35af64606584a9ced0409da6b4fc95824e5092730d21a2873996bc478b0492a0d4aad24e3d5119684e49ccd612bd3b422d3d2f672f514e242ed29d32d591842ab48891196ad4429428b86d4588bce43d916f153836a2d1741b5662116428f50d30d449ac436768ba0d4ac9)))
(br 125
(k 8 5 10 0xad748e59ca6c4c4a51da72ae67260a0c2243b642a512964c55d22528124c41a9582454a522a7114ac11cab99ca3c48884af55a4a52114a4c55a106ad94c559245484a1a15b378ab26221fc8f15a1b5ca76a0c435ca4555a719ca2ca18c11cab99d8c115b9cc8c22505b78e54b5c2224c1a8d0efe272890ad1fb244a49dc55ca2967a3955ac19b9232761833b38898a12a8d0efe24e9d9c61a1da99a46491833b5c8bcd69f)
(br 155
(k 8 5 14 0xc16a8c15e858a2ae1728e50da2c56b310d58695da992d4ece31564d6c15eb61e492b94385ca890ca5aa9497031ca43498a126d1c415b1574ced922c4929258acec74c257a8b12260a46354c10913c4b5988f51ab3148c275423544892cdb538ab244658235436a32c98ab96b653c2d4850858cb8464c24f74313192925a78868b52762ac92322c64ae5318ad16a2b42225996a762ac937d6e063943a612bd06d0e95a881568919094c62a811b5aa591115aa247ec945a9c8490d10992c8cda435123558214339142e51aa2055a4a53ae92829893194c35921023f1aa1316a84356c55d33b1e22c5198a8b191ca51621a890f52c82b4a315749154c44eca61ac91d21653d5287f56b053e831aa5e8f57284650948d5abd458ad10992c8c2ba249288958ad448af6069b)
(br 161
(k 8 5 11 0x122c9989b45e91b7ab0412b191eac9c94769098ca1d4a232f160892a94c11624954a850bd6089d1c54af11258c925989350ed6ac958339a7c5c15b096082b612bd5282c57289106a586814a91c5d3c9d8b9166636f92c0c496420992bae662272894792515abd163310b558a26069b0da272d50e558a261a2626d1ca89648ad394d5608133316484c90d48cc6726d1da2f4e58cb04c63c4e51e2bd15a1da3b4c96ace4db3104992cb5928b55453986a24212bd3548cb942249192bb672465e2c18b84955a44872c65256082a3054950d49ab4c998d3e06a7)
(k 8 5 13 0x131149968913266a324992f672072319624c8d53c418d631564d7e631b182465924e4145ab09464f545831a8445cc417a8f45c961f23009936922c96acc62a25b5f45e1a57e4b3b20648529116272ed1dab981c94a222c90845b24918a939272bec561b536a883125569ec40d5a255ea2b60a22ca68f5ae9b5ab311260816a97b39318b9414e581b06663251922b2911260cd460860ae607252c61618aa3cf10ad649add23b43b57303928c121456bc4586c7156acc4989ca1db839288926244b261a5ad5335ce62e1cab11aa2432509948ce62e2c606133251322c64b1744ae4928ad8b89c94f0d15a3b607258aaf5374f)))))))))
(br 125
(br 115
(br 87
(br 138
(br 157
(k 7 5 9 0x8363adc27e4e4854953c2259293c356f4d040ab49d4f91715a48a7ec613ab124ea5094add2257d4d41bb6aa23c36a943fbb445cfead13e9d64ba4948245dac72c53621b171455295f94936c721a59d4f949493fb266a06f3e8c935b1cb3852a2e9e57e070d06b63b04af9451da6ed56cea7ca56f39)
(k 8 5 14 0x4e52d1162dcc92b48763cd422d27292a227299123314dc5c89864d243256e1bac945d042c537179885259223e63179ac6ca291b119649499ca6b4545860d04a6a927289db99365bce44c9db4528a43c258e5151b272a289d424bd1325ed443255a8da2ce3190a4a729f7aa8ab7adc8c9190d4894f6485690d64a4c1934991d6e362369302b59247498c95f8c92b69f297485e992524c795ec657c5eb257f1b0994895a4f4ad29a56ca592e915a15456a7ae964a862e252e906ebb4816088544dfc3595b8692974add3f2715a0a323649d248c918de8b4f90529274a2c4986f4197a24ce9a8846d5a9348d173538840a2d010ca9f058e0a94d453ec115b4591b4a6a222e6ac93f89911656af53737))
(br 114
(k 8 5 11 0xa54144a6265162e7f1419ec6422f19529720c798c6470c8d6e4c42c5070d3242252164906129226a2c947c5e5e8510d5b92d28b1720a968c998c642b4f62de6216e8cd458329a1880931709294b51f172630d97c0c0c9a1c8464863a65372328a3faa22fcc9544f72914a204ca6492d1923eb74325ba65a7cd6261332f0fe324f7130f53d92f0f71316e1c4b74c8b764cedbb298694528a89cd52f25e27a4ed153227a8b70c8e3248d35172ed12376b249d8931933b5f8b5cbd1e7f0d642a46102205066d58a6c6089d2fd43135a689360d3e264d54da28a1d0460c050d9d9c48ca022e66217f45232b917f0191b862f39)
(br 156
(br 110
(k 7 5 12 0x1ad6e8510b0324e97927202b7a2c345ba52f52c4a2848a655513e27d334586bb4a284e84ea0c4891e6576d161a14d5764e59cb79189f0ff6794a161251421e460fea194c25eac912324690cece22bb090919dc364e0d70146ca29330d21b095ba948d9375742866e21517232de12e10c72c443992f5898b124e1fd3ac912748a961b35)
(k 8 5 13 0x993242650a0aac99aa246485368a9ab24f6ad0ac9b4fe46d275b91922d0e1cc8b1166b0fe80afd322443fd344787f0febf89906498b893935a69c41172745d927f2824d65a0b28b426020ca6d589410e32d19512b79da9496a1a3242661b119884989f48b244b6268d89f86a669a0e1b38bac909944a7e4630460a04993e89948d3a59c4586121d3e7f1278695f8d932b726e4eb854af5048912b78690d14a48ade3246426488a24fa9fa4827e22c1137231238b8b788823c8e3248c5bc468a65246f55c92316e44c342dcf627d821bc9b91845d3b239a954609311358cc8d9213e58a7731304fe1ecc15b9944ebd49d93b2a886adc9f16e7ba689f1ed3b11963a8a5145e622c445e32c991a143f8ad9448d891226770d5ba9506ed))
(br 100
(k 8 5 12 0x10abf10a4e86b2d49d808194c28b84c8c13b458ca024dc9bcbe12a522e49d7a23c4483fa1443a7a898bca44495d42c456a294948a5ae9742a28521eba6d2f612f505b8f648d3b29a287f2465511944d3b3516e3d87b2770345e62232559191b236919544d448ca51298ade268590bb44ecb722e2c69b275a838ab49d3d4b516b313d88ba6a4c49d8e24c490ced6f4d8195b2434d93ad5122433713e8b9cc97a770325e712133515ba2a2e97c644be122b641cbd164bc90d36772752c3440493c3449e1a91a2850922276c2087819fc9132d1493a033508397a944a56e28a989fe061fcb780a164249d234a42e50ab713a4dd4a1435138523a2cbe12dd)
(br 128
(k 8 5 11 0xad1361ad6e2dccabd22688899093cd562b5868b982a249a9439493b27488ca56240d11708b910a3dd0c27b6b81cbca489f9b8a1ca49d3dcd57b232328b8bd3986f15a5e8ad49c5e4ec11c21b337213295e8639848293213f295ea147097a41494af49942d356e1279b83ea5652bd24694a658226486ac4434de4caf65edd1215b9c24be32276c13991922e4ca334520a8688ca2e5f2108e4356e2f65f094293725e44ad427721a1b74486763f8a6ced6f0d8190d40c4ee1ab71b217b21459174e8dd45e8a56c2135b47cecb786cbe4ea5)
(br 86
(k 8 5 11 0x60af43d893d1583170dd5e92760c4c0e323708a1c8ce15e842af481894af64ee16e92909b3daf66b090ca424d952a6a117529722964ed976c643b44daf4f60bd96c642f4c30952c344f8859a83dc248526e6170826cd24dd8e7b2961a1ec4ab64c176c44528c18c8b9708c718f4d11963a948c8832e6630d28a968692951f17428b911960af428b338ca9484aa22e4fe2e5c20dec18ca4e06212a50b984b74a6894aaa6f389198bb064f05)
(br 79
(k 8 5 11 0x48494dbc436bab7cec42844e9b5d60876dc6233313b528892053b0b529aab2160c9c4366a94ade263355bc98d4636466463a46e9191bb0560d444487d14a5b4192335ade4f7f04b5eb23a190d9d90d1da224fe532764464755ae860a544cd23608a6f508352c3484b74e614a869ba6f1bb551125342d9c16d125298213a892961a1ec3dcc4a507f52b060a07d215ea891325e81752644d760ac110593b74a737)
(k 8 5 12 0x2260a425ba384414ba20a5d6e8db212223760b095c840e0a9560adc7a90a194f54e9056eac4464416430d4289dc36121fcd93d493bb582a514a4650d1122648cd0dda14edf21428a5242449824ed4b272623b5d2a2a162e2f5372631b48c91b1c5c9233857b1714a2969e5f852cbc91c6d7a182bd21b3b8bc9c82919242895289517e41a94414c2bd8ba142f4a09092de9aa58694d2f422d0d44a960a3a46f26ca6a1ab7768a52f4e16ec0eaa91))))))))
(br 91
(br 92
(br 114
(k 6 5 8 0x10ab10858c86ea163618e3e7f25e31c638fd3c48d7e4e44b98e3e9b085908535aa9f2ce3ec063e544dd4861b3b)
(br 134
(k 7 5 9 0x2042f52e7d2245e8dd2f60a4bc375072d6a9e4979219d8971ba52c86826d14a277414b926404830da41d0512a906f24d2e17e4f89f31b55129113b3f89b0deaacee8244d274bc9488997d36020636aa252285)
(br 130
(k 6 5 9 0x4ecff031364b5126098e182992f499b1e430112d448bd3042563e899098e112bf81a44909212f6ba47d524643050244afca6a671f06e94e9b219384269a536931f17e80c86769f)
(k 8 5 14 0x4240de9742c04a687d4f8a52667d14d8f8de40d4a8580984324724ecaeca4fa0a3235e81e52224592630913c83ca5d7a9fa68bf25e09f4bd0e529d96c12e913184d4fd365a09f899418f9f46085fc2646505398fd9c296265763f4580864ca4949f498a9e263392dcb622d50c98488313b84b2427263488c1888b3b26134d369095e8a51aa91129536ce23e4fa25aa27d6752ce427e760daa513eb1a6847cda4093f6794c265af523e4f8a99492913b52ce64210b571064ed3ed51ea1f44fd9daa214b39f6db2910ac90aa4faf612dd07f419114f9030fa376529f0fe8c8dd94a76835480c69f516272929e2953e0cd071160854ca45352b1940d22ed))))
(br 72
(br 134
(k 4 5 6 0x29e6f03d933135fa4c4f845c0ca54057e89)
(br 138
(k 7 5 10 0x44c9f1aa4c91b8290953e532d12e728e529257e52f58d9292948286f529858e2266d0c6499f5ab4d22649d3e51449ce246d2a2bead98e27410d5938add7d3114d07f5f31b5627358fbb45063e948bf0a3d86263d6931b1013eb54c2bd09f1f476ce65227c3e89b76c7d8e4e50131c1f48945afc3e90144a7dab3b)
(k 8 5 14 0x22e267284fbd5016a92782afc6498e23483256524a49d9c25844fa5e532d2726383d90ac994d36264049c883256121f6034d129418227035c4aaca4db094acb5aa0a4c6e8e27ca580cb431cda8c91980d360a0c64a881a6cf74d2524a60b1b26a1238096e5a3d4829344aa168a812124aa02d55e9841e4da425ea47c90c6e0a09f8da9417f278dc14418e122883828837a85f9ea9536b565a8924e1be4230499b1c4da4f1b0a94852938941152c72aa8dca52b1f8288318e9b49e3229aa284492b2164854a554545c7c4b8896aa7e26ed)))
(br 77
(k 7 5 11 0xa4b945e8bd409636ac04b59ca0d644e5aa580a76c70a5309090dd4550d9dd3d034186aac46a93207a4592ed5589e42f52a1bb0914b1540986020814b93b45c7dca6f0d5246a58191516aa6ca414b4d44c34918852d4c645440d0b4d44b5602207310b5319adcabf)
(br 82
(k 8 5 12 0x951323b672891ed8e48d3b45c7c30901639bc1c513141938379fe77010fee581846904670e1409ec2128ac4d0d21b214ccce894fafc44d8e0d5166768b1138fb1e020349f51647d8f3b728bd2d49aa8e1d298d1e2b5f4cc8a909385aa1099aa36be91c9c8aa6640447d27afc2489abf156a884ce489c558e49c8aad61b3b4f9ac1139dd3d033789db5448677673f9130a945626d508aa870d9387b89dfc7083f8996f9dd9d3e83)
(br 62
(br 137
(k 8 5 13 0x1fc4a552418a91124a5524bc7c918b56ac9c831d8ed2d4bd224f62472929a5356a5e92394b5441c6e2a1314a61ab50a2d9dba48c358895fc9c37a15aa2c47b2f61b091498da460f76394831d2938ba42f64e94d36fe2f444d351b5fc568e9f0998f899132c71624cc353e08350a044192954a3420d42e1252997a8830c248d06b111a40e5241b05ab3912a6e89c8dd99d9c4ba7290a9a358534cdfd3e2f4a6b749ca044cb1c5e86f10a6319c4566a6ba6b563f01)
(k 8 5 12 0x2fc6e97a82d3c30cec2229f4a888a55015a8975e92f6eca44544faf64e29b01112dd9dc340c295205ba0c29f2c60ac724614d9ccce3e4bc4a6031fa78bf0b098d3f1f22a47ec34d9d847cb7010891bc4a984a61ac4a86ba4c7c769f93b543f98e2a51f2246ab748688916a7b84a2b3b0f64d63e2f6464843763f09253159d85fc5484a045fc6c449bad593d8d3e2047f0a16ea2420dba54ca463a5f4f1aa86c9c8689f31c54c351541cec2153e999c93b11b94c55caf50b54f89f938dd0d627e22b53943d9cb1b4091116388c043d54339236e50bf918a7c043597e9f93c25aae1))
(k 8 5 13 0x29e3f1358f85ec5646204890b52a652409ec308a9468615edc62621444a54812fe4e2a49488d63c24a6c545aaab0d9da7c44e2286820e1b315489513b6ac8c8997a7b8492748c2271f49e8227e466318e4369a54cec4aaf62ac92764a54f0c7a6cee2ae524612b4f8881ca95459bc7f1137a9ca2267b6e97a819482556a611ba8549c2fc9f7ac4e3621472a8440d42830fe808dd4fa25aa10a948b51b622f512e17f2310b0127cd6bd097c66528db941b503378fe7282ea54bd80b54d2e1))))))
(br 95
(br 82
(br 157
(k 8 5 12 0x1212a49e92722f3130c151520a8aa441fe264c5215c952e524f0109f96a2625a89cc61a0d68d226e12064aa444a8951ee263f95b93b261213d91b849ea8a4f50db0c9ca290991a4e4245863f8149e6735808358db011924d6027f2024066b578ab541ae4e488918a9152124862b4538ba46393e2c25cb950313e2e4a6a249d72c4e421934d4b43f93eb914f969c253e6b130652364e4d666648b92347ef5848e149c1ac46a753f351c29ad344e91f5151a2e48bb84dae5808e5081a3ca24c9655f25a76aa444daaafcd62a1531724341242939274cc043fa862a47f4cc4e1b39)
(br 36
(k 8 5 13 0xf6c72a44e92a24cd5728999c59246c33ccc5e9527091b2a4df23b18dc28a729b646232e19686389ec862f4312d8b8e59eb86da1052f6668f11991a42c90fa1c87d0fa3550a4d11949bb682e55c9091fc4487f3daa4186623b4bd4c63e41613194a9cc98a82829c2455aa9b1171da96c8e864cc8b8e126e4731a691507e9f3268226c72a3719061212894fb86fb1309d256aa4548ab55924145c902ed13f8aba48b9c2d54353f2707f1adc2938708e18bd847ab1c4fa2e1179eb95c36738888ccc49c5c369633edb45b48ba74a693b217294f24f19768857a91b07349c5e1b410fe769ea655c870d3cabc5c639c3411c2aed347083fc362e7b1ea8a9158cc8c8b886c5d36396323949f70df62739)
(k 8 5 12 0x1bc2a6c69107293e7d8c9198f9091cb1991ae49ca4226b398f8bd38647010709de4631c88c6c31d93092728889b1ca919cc4f5cb398db84e20e13b6323b63f4113a2667364c4427cde1b4bd384e7235c8a92321ab239ac244b6221aa7391b860248c7f07b639aa22ee18088ba746b0d645dc2931bd3c243395c93970a6c182f5247154f827b19a2b85ca24490a32e54a89d24608f9453b1943682e55c91906ac8e6b0908bd15ca45daae1809cc3b67)))
(br 138
(k 8 5 13 0x44407128a7d02445929d07f49d3ad524ebd07b648af9d2c99389c87f3db2552f50a18988cc4d320c7ba889112632a6920d6b51ece24ac2445845c9daa205192a48ca6673134f89ccd4ed07ba4a761fd3ad53d5ca7d21244d4212703ccd4c70980a750210a40c257a3d489b5488842c9dab014ca6c8d92627493408e543474a329d64893226852822332928f4d46ca6b064e9d4c84ec044c87b266269b6a93543456e4ef51371320240d134db557a91)
(br 72
(k 8 5 14 0x32512b7889b8450a350a4c442b863223582e511a22c4a50a54c5d324b5134fdc25e8bd2268d11a2473b2b9ac2153293a6894c5c44cc2235531b2524a48dd3627393d982f50c24a5721ec58d2d4e647298988908993b84969034dae4386760ee6109f4aa266a11b3b81c4e120c1938c146d144c86b3d9295451a4e44e6931370d345e89d44cd602d504315d26136d55c8f512780b567e0c2d508b46d346ac04f6136d544c3422dc224d1224f012027b04a974f649a25aa12a711032853b1aa1aa369ae774d93a358305)
(br 114
(k 8 5 11 0x892043053913945a34f7290a994bb43d88d86b5494889a69392d49598880c8c919398b9ec8688fc152b316aa6c4e6524e4548a9949ed1a43411346ce4e66d64bd44c498a72894d8d51dac1152894f889bb50512a3e9fc7698319498ed0c610b399d9127f13a0ed40ce4db1964ae4464e65043b9ccda12a509cc3e8a6d9d2a54cf44a89542953293d9170f6850e6236c70544844a143488544c6c3691729b234a9412529542c05aa4ec89a4c4089ec6542469b43884f637195088d549ee72e1)
(br 100
(k 7 5 11 0xbd28a12b2712b3111b233683fa54f6d510a435522262f4a2a36470911b3faa4e607f9dc2445c89ce55249c988952f67f2928a255ab23849ccdaf50853084ac6cf644c3089cca4daa97ab846a90d065768a6c25eb3908526291a0612d5368ed43512b9)
(k 8 5 13 0x458caed1824353a54bd476822e469b136899edea8d08d8487a9c31108d4ec2692264c11234264e2266a9d89870d447aa6572d521206b1ce6a514aa1ac7346c25aa2a45e8934a9cc7096a10d4ecfa70ad43850abd30c4cf62769513a48c35ced1ad51aa275dab920a243174142761282cee4e54bd5822a4425aa355db1324e4aa1a2560a16c608a6c8e12636aae449e36215096ab85129f135448b5112b91521367b5ab8622608bd48d2712a275120d6691129591cd45363e21b6393ae49a863c24f624e8124e9d1ec8b9359d899198f6899f82f48d84d344a846c269a890aa4fc9584a76469b1298b89fca4f64a5124f43585ac25029e8bc21430a56134d91b85ab01))))))
(br 79
(k 8 5 13 0x1231126315226f517a841583190dea95ca0c2a49211e41aa4b17a8512944a88ca54ba2a5ba246d546b043e93352ac61225286b7491a2ea518248d4b190a530aa5727328a6e8529c441844a36a2a97a9151194e9124654ab111237446a26a2a98483d6a33914b1920a52aa5728708730860d24d614313289729ba711ba245aaa90b3d355a5489d2c4dd1cab9b7a0e4614422cfab109222ca2891122248d609acc7132420d6e52522965af52529ec36de3a4630849f4a59cab66a37435a941066b4e5ca8292150e12c14687ace47a9bc609cc608dd4d4c71f1aa6e88d608f52133f37a0d533b)
(br 71
(k 8 5 12 0x8aa3e5cab48a9225cb246e8649b448cbadd22441b0444bd51a106d52e4809ca3248ab969289589cc46a6c3748a9061933b6eb54245116aa261245426b398fb7448a25ea13b151ab0113ac90e544bd5620c9368d96ec255a46439632c95ca1c1b42aaa41b4ad80c650e2c60a10f191cac12324d90329f19438b98bce41b62e4c50e246b921e3215a874ddf492458374c2a91b221d36ad11f84a1a272a98ab2676a5)
(br 55
(k 8 5 12 0x11923241841cd4fab115a58aa48a9222449ab6552dd04eac69a949ba4a48a95b13a5158cd4b89218287b1b65223562a99b8831baad3044555ab11ba4a42b553159cb267709182117a8a0c8b9ec6eb241ecdd41a34b154bd48c8b1418832a5ba60ae44460a4166a2662644c42ae62e2622e5db399d8994e48b2424e66a2422c6273954cecee113249359d9c48d22e08572c848d20a8acd6777535a9445d4f0c2879c92321d0a276a509d8a9ea1dd4ab19a8b908784c8e324ec6b3d46a8c13548e4e473246839bc251a22e83106872524a5eac915a4349dbd5068d11a246874eceea501dddb3952b644ecee3246aa0e1214ac97aac5533f)
(k 8 5 10 0x2944894b1926c26440522a58c99c1f5621514cae4ce631322b4c14685c87752d3c82a6c394a5398b94dc8e320eea511a488852768d52ab66a57082c26321f4f5464a6145723748c9b48c93626cdd29a149a9238cc555a0a64d505b5d446a8c98a884ce5baa11db3b54a1c1f6262c4394b991a9474a1e32183132a2589cc2462644d3b609ad1a294f54047a9d2374896aa44222c9426d62b4d51baf529a1c3a4528ad30613393bced523f)))))))
(br 91
(br 119
(br 106
(br 137
(k 8 5 12 0x14f9cc5c13e48a266a2441f49144d2491aa68228e8525b239891f26c44ae45150a31647179cbf451662918892f43ed8c96aa431a8e854f83da1cb193d60c5c2dafdb187b70c8e731109321449a4547988a4a9a9f20c4884898ebe20c1d25f32a450ea19a89ed8c5c96348af44b4a49f4b94f8609f4b99cd36471511291852a0c368e11e2a53da24789368d2684da357a29f6b266b5c3c515da515e347428f10f1b4c0c8ace69a445030b4bc68a5acbd8aa449991551cf617b4551ed70f1ba53d478ace50f29)
(br 112
(k 7 5 10 0x14f27a27285a6cbc5ec3c5ec5c4983dce69a58e7a2f62f2310a29b3125e2245ca169b2d2f88540c42cb5362144d8b62150f2d8bc149a821d0661369355e8919a4419e67a4f5521b4a99c89b1365b03da261e0db4341a1e5b11)
(br 92
(k 8 5 13 0x44a03390d610b4944c5448ca0a2673110b1c7d2e27c6930899a448ad35262729512a613c9490933e8da3cc7c1e53e49b75123f418c6f82a4418e66445fb014297c91880ce52d444f24e502415014282684d9598c690a30110a3ca45129b22228f2b8a882a028b92914b2b8a97cc20da971e47ec049144a1c4a60225b29878808b34d252bd1fa4394da4cb62e048d262e10b4982cac8788710e48d262f2d10a24c42b969a1272b16b34b9476a450f298a9151db171265147ece6032f11543ca48790f43cb6234f117438b61a42f9948b91582848c5448a5d368122e4560a3f44bc1431c54be7d1fa45e2a41445ec71531a1e3e0c27d53c21e3f051022450e0b6913ec5526123b1a7c24cca2047d4fd240ca899c88b21cb26d8892d3f50f25e4a62a253334b49725b1582b941852d8292f22b057ea450b31)
(k 7 5 9 0x10e2265af12825482451243c5e5a1f63f1528e48c4498ec60c62fa7c449523b454d3e2e832282262a4bd528343c443e8a13d8444fd50ce4b245c8ba0b237286d3f4a7b947ece4124ba9c905285cb1558882a14318c18a84bc44789faa19c99c2982160a6d2222160a7baba0c7888ba0a5f428350c67d50a45129b))))
(br 112
(k 8 5 14 0x9f2032f0a6a5d6a4654a464a48d691c050a25e9f25242c666abd1392f66a21e971435495e81a0d4a1ac8ba8b5b0be1e5129f089466b69112d40d3998855528a1c5cf68342bb44a61edd2069693526b0f25e3dce62209ca169b2f80b1424cb12864658d524bc3ea4c9b819291433d9ac56e5a58ebb231622c4a176cc41ee034d42b9427c97c0e362334514b090b53e88dcbe6649a5c3e8d62930145cf646c46e029b1ae5f2d5e881a944254b2d2062465e6d828579ec3488dd34f68515e43a4dca10f27c4fa1653096ea0443c48cd22666b97c050a14a25aa588aa5da2544989f88aa425f2d80a160a08515e9f90c15ba0de692bc8c94d080c8e5a9734894c6499a46486db2d97a14484da0da5f42ac421c5050a5f919412867d4ba4dcab9)
(br 130
(br 92
(k 8 5 12 0x21453dcb1510a21d52dd1262a6028915e56e3e3b522999211614bd36564517a448511234924c1265130d342631f919271112a18d7a3f4bd309e4a68333c9091c5260b1cc4caa0c7e22892f92b0e248cb62467935d0c4a84a96c8b931919ae866157a7c48656204a69e662394dd528fd0f23f4c29f2034f424fa262e542ac45265a37458a14728e5a4ca64217aa4ccd11c5872bb444885588ddb0c866217b490a9a3a7c4b91291848934cc5edac7e9ca9489344a6612644d24c35d0bd8481c4593e97dca17a7148c0c2252280a168b2f)
(k 8 5 12 0x832446b1034194289222a68b544a944465e5348917a87818a1cac9f8ac241ac72d0e4617a429aeca24c359e480a26820953096c3e88bd0d238a9ad3eaf22a48d1540c80d94216468aa7d310a2a7c98d0e471157885454809434fc4422a8339536579112bcb622add43cc4a889f888bd8ac2503290a53da521ecf20a9999ec5289b2c9064887d2069b46984429ca52ac66228ea6ccc9e89b2868e284a97ecae12c7))
(br 118
(br 92
(k 8 5 12 0x28e9f4bc53c4a87f4d8bce4aaa27310fa48897cb4914a8937292d8984f9266125c4b82f9e53e4bd229512ee598843cb48fb954b1915228b0f4485b182670c625d26e53488fcc43eabc4b953134f94513698c6c9695229a939cc5c1232d37a631997ca48fa9a56e5e4a4a0cb5458792f0b1995fa47d2b392a53f11089d0c72949a0d3e522c627e37451ca4898223e9f88cc472913a093124513a1ca6be1f4e527247d5e1123cd8e629f2561e444a7e62b18b89f2530f1622c4f3031134faf4438fa4b460a7c98b94ca3944acac873c9a68f15)
(k 8 5 11 0x11f11543c0c99a2e50c99d0499a7e8aaf2224560611b034889728f158794322b474fc4c224c20d719429110894891972a169e22437903419ecbe1b49ca1458a724e50b1703dc451240e529cd155e27c3c879a0a44932329aa536b8990322a96a06831829f112910c625e1e4a48fc5425e530f528819638ad7c456be25d333521f2948c4c358f616c9997c4c8931f9ad3e24d22183a19ed06af32c6c4494a29e89a0848c6ed64cc91394729226322a216664451552d1e62c7))
(k 7 5 13 0x314ca851224a61ef11e23c53f1313e25e9710a43cb5fa4ac94d0478d162ab911527e3e47dfa294c501ad0a9cd3d02fd8b96509540a7e464a4b523e1068591891d1c1329541a0536fd98840a7c28e21ca6a56734540818a42c8d0f4763bf62644d1f2274728e9ccbc5eca48f862c3e8ec784896c041e53e405260f29f8aaf44065e2032f27297915a3a7d2a4e444cbc97d144c5630f42bf57311)))))
(br 99
(br 118
(br 157
(br 72
(k 7 5 10 0xa514b0f0f210521d04de1052b9bcf6951153788b36912b908e3191a9b0153053dd3dea0df150f58a91d47878c50c26f1298aa626910562d055e8317220f39356524e4989313250a4c5ead58b8d58f83269a46c3531141a6c16424a4c921c5a52d41e62690764c512a8d0452b562a5f)
(k 8 5 12 0x2248a9ba7d16237abc44a9414a8aac516b90a54286ac7c7e22a8914a852524557341579ac5c9ba2e4dd2ba6c8a8c18f8850fa99098a144295735c54d295578214d2879393edb44c943265e22667295529170b17ec7c96bc443cda1acde504ca4388b3ec5572e50f6359ba2a455e2a690b150e2a897a84c9126d0de1131534a5572c90d2a084ca15ba2c4445174a92d07d8abf6a2695c9212bb352621631583d4498ce495a2e535554ae2a908879ce4dea0952a46d94c1c8a911548a922b29536560952ec5592506734f19243929af88aa55eab93785491c6f0aa7d22a9b1522a4aa872221a434ca487a087d58ae61e0ba9531443a241172ab15127b0d64b5123c43ec5490a0e6f1fa7886129a6d8ad548ab952a03ec548e72a550a69085908858a87d8289c9f48a88bcb4da8598ac55e83))
(br 122
(k 8 5 13 0xd646ce545a793f290dd43c3c214c6988894e49ca44a99a89f2bd4f94c6c0be914389f10e6aa442c65f42b24a794f428c943b74c71f10e29e879684d98c4284b52289819398aa1e3e29e87958216570d9a8a09931f292214b65063f2b829152bd1f1398f84490e5fa78dd2934f27cf72b94dac9893190883262896084c51291262c98189550ca18a7a0d135b12b41b05524a53112216349328b12b62c69e7b419f44b53e194f6958a9152569f1522365291256234da0c2692a4f62b72d44a0c26289a29292bf318ab250b17)
(k 8 5 12 0x13305141c6c4187d4f8a5628511061b5ba531224f97d13831ba454c913990d3e376b18a3c483b291f4fc5c418a52536b11199821de2e520e5b6534864a1c3ea0d622233912a4389521e5b6b1714a4879c86b21ed6af29a958c12a65269a09414152d2824b539729b423e96bc51243a940c2af4f835c7c6927cc67da2ae42bc122b92fd5e3605f86abd1199848a1c4f99c4f9ca4897e3e26c2e53f111ba58c8713e225924897d724dc7cc64649cc44465112fa7c5269e1bc9f3dcae8e3c4468b941c4452a142f87b4a888ac5726f15b0e52c632a52fc7c1f4853c54a9f1434f943588adb05433dabe2f31)))
(br 106
(br 157
(k 8 5 13 0x438f13d460a467264842b761b29078bd6a22a4529eaa6a62f1969312167317444439e2295ca0d3096487d1ca64a1444d0e1066d989a52315106112888fa6bb39154444470b6d078cc435cb62ef50888b6a591d7cbe9f1ba3e91306989852922891852b31227150fadd238a14469f0f27229a8d848f55753d548649b4509f62a4a44d66242535aea3489a2b3d7890522aa57288721252887bc4aec243d8db3994a248992b8489544c3da94849f6722147d829adbb1f)
(k 8 5 12 0x11511a4b52af121add2c64451b1e317b98789ca48d263e9b0a793f2d7884fcb4e908aa14da2247d748870509ae9e890a51931535a8e8578ca6d625a4569b5791c4c21e8343848a542f8fa2074d46d7e46163a4c7c47e0613e8322a6b96ca5e212a12a7b9490e257454141b673293ec7dbb090a0c7e562de10edd8fcac1acde4e51b0956ec7cbf4f94894c6c415294a854a73296ec7ebe26a2352d98aa453e9a2241bcdb4d98841d3c9f96bc62ef5))
(k 8 5 11 0xfd4286d8a91515e2fa1572e511210a455131f5c8a10a2994a2a15fa2e4a8aaf132429ad162a8957b743c436cc5ea4c5154a88512a17d0a5790d5ccec4f9422e4af4086d42c545c8878a83f5725f1ea236628342ac5cb1719226290aa51a15f0325a254b136c558b110958f88ccc54a2957212b3b1ed5e09889a5f5cd6d624c4649733b276294dab18a847d2b2f9079dbd4958252714aabca19dc545c8b9648b597c52972284952ecee3e0af3b1ed5e85040a15724d8c9578a90852f936a53d87a8a4c26471f0875096446eea3d4de8346985bb05)))
(br 106
(br 72
(k 7 5 12 0x49cda8a9944a51532ae47ec04368f648dc313123416063492b3d9091d2525eb3d21a3a69a40deb291d3153e97c8a927368690f739969150bf3b0f196c5dd241442c2421626415432d70b144f94d8184a9b5163d8690954e64e256626f0de810bd2f9ee2e1f5177487aca482c247ea0a7d709849e881d34da1b47b8b83dc5dd224c1a4cf2712634a5c0fd96a0b4d2f896a031b09595a2f053da15c289)
(br 92
(k 8 5 11 0x445012464ae7244662fd20a446764ad05a68857acb424cfa0d2b5ca48898c1ae3e9f4484fc5d312624c673117e87f061a6a2453512799686484ecf2658887f4ec648c93698c9a1927949a2418cce444934f9f62aed2363f43fc063e0f2c1498969e449a0446d264163e7d4b85926c4a61a8bcee0648c4bc143fc348b8fd9190da0c0486931a8ca50a1029b0fe8510a3ea4c1f5264148142cc426d0224d1f3e91724c318821ad027f42cee2ae5)
(br 82
(k 7 5 11 0x1231012d880cacd73b1da78a223c6026312a4289f1f478a5478c4d024b430bd50113b42a1ae52cce427e2a445152fba4918852034d4b5c30903fc0d2b33860a3488a153e43c42a7e261fc8d0691ca5935a16021093e984a6a067a9fd2b2903f90996a15c213494c4c44cc696a15da13f2d2064fbb5e289)
(k 8 5 14 0x1e44699c257355e84fd269a8897c44a2a4a61f131090c645662ed091a22636084d4688998d42222ed4ace4ce29a890a69a57b1780850a3485255ca9b20629b29b5a462342ca14749f53e22d1712a899f61e1db311ec3c52a4251a3b50a5f64bd4405272029784830bf49193f090d284c050a49c8129a4ee628792b16e02851294050a9b1311ad0a4acbda6931394b67d5a849ce43f5ca8524e4a50b3110222e82b94be975082f511223393cbf40f2858d8fee512b3c92388817a6193a5d3f094a88529a950da88889c3d42fd06962cb512e1))))
(br 112
(br 92
(k 7 5 9 0x21e294fef536c8488a0a1fdeaa912344483a7d2a4ac953ebf494a4246c40a5c4b87f369a65a20425e2e4a5219d9fdea1074b9f526e5202242bd445fa325ea464a6ca5ca222fd252e51295e9199595eca1a44b60305192f5236415293e88d87f52cce5a4641a65b2936b968285)
(k 8 5 12 0x224768bd528955ad741c54a3b52a10f7298cda97044dea6d2447f528729b47a9cb411da729ed2b391434f887b94b520ebd20e88a123b6269f1ca96d068e21e4fc4488cc47a9db079d93939488a832d91a148888b22f2b8290f262c9117397a92b0a13150a9b728a51ca58e0a416227d4b496af53e15b96c148085f54b96824ad4125a89844a5485226bdafa7caf1b0919c9ca39472a9424ca8bd56a729f489cb53e1cb232948793e5a8891094f9ca4d52cb41c5363d44d3489b12d87ced17b29b48c8973484d09a613daf68a1b444d3e809ec214898fab5ae884a1480984d220eb5b290f404808e2692036596af412a91a2a5a1929507d48cd672f51ea3d52a4ec4e54b2d80b965281))
(br 118
(k 8 5 11 0x215cb3112a324da3250af509f4ece21b49f276e54a812e8531a7e26a50994553e0858ab2449d0a9f7a89588d206c1a099c3d88fa35829f5299440ca3cac818a9242699db9493a7d4a29a23673274edea22c215322254a24cfa9f22ac989c344c52a22e1e21495728a0c0c8bc3c1ee2e4a9171214a9fc2a49a45521b6a1676e512a4486123e8942a7d4af112a7288f9478aa559219cc9444f22532b0a5183299599c98b249d94d94b94a6a1a45c86cec677293164d94d214d4491f40caf39152127a6c7ed72b0451b4f14ab241a54a1274f4a895458534a234a54f223e7f1578fa4cfae5a080c6972625f4a9e48f819905318d71f52a2489a2a24e622a4e594845e625f22a8bc4ec23781869b27112b58df8b8f9f53eb9)
(k 7 5 13 0x49c2953ef118a123290bd78c5deac914a5e87aad6531103fd6cbe2534d27e2a0bf1b13d2fca6464346d21a4fc5412946cbe8535c8d72284852524a9299da9440898a0e4bcad154289708524a9481898d5d0b0d07f818276494054b57429741245d429264348a7da087d08f9f676934fae60ae5))))))
(br 107
(br 79
(br 157
(k 8 5 12 0xc63fa94c518a4992b918a58893407b38a056a49d4a62c343c879968812932b5a9231ec5c9fca0c9db27d2864be523fab483a2a2732945424f0d5ac1432865429fa9c92f48ca511a4fcbe6554863cf4fd8ac45eac90992c65a60885728fd25a2a652f189824d52a8ca49b8a6b164e18ea994bd61a314fd032a72892cb043c91a266633f48d32aa6222fc5c9fc96922244ca2e646a9054b05262a50a0f2a9216be1f456b169a1829394bc62ad5056b266e15a52cb57225c9ace45c98a4e5ab010d513a1e5aa7b5a972fd89862b54548f2b920e0f23eb552e391455a82265abf0f2b56a9ee22e1)
(br 145
(br 106
(k 8 5 15 0x78ca4548790f27d31c55090af0517e1f56a4040a2893257e1f56b159a872c05052da2d4fb15588a90fab53161223476a8b290f25489117e7d31c5440c248a91b054985fd344e69b1316b090923c8b13d8791dac94489d2733507db687d9a924a22c4b51625ac9cef1e2c5a6c5477c150b490c57885abbcc54fc2e69327106898b6a4693298a8c5848992442657211a6b5abbe0b2d17e314894687d08526a369a098a34bebf9483088d4290911a4258b3f4892d5897e0af512a3c98257476885aa97d556bb3932885182ef3d8792d53d292ed8a8304f74516a32c54a23046099460bbc328a544aa6523143165a2c496ae4b1a6e7d0b53e95b458abbe0b11)
(br 118
(k 8 5 12 0x9d2fafc548a95c887629452649cb15eb2d2c23646c95a8d638ad2fe6a1322fcfb4917296a9439bd553292531317e3c58a3646cc6cf1b388d152870f3310993eabd8e24c52b640bea56ca1c57a6562122c518e5f9493c6be6303dd2672315e2870bf3d87d57a650b191de316ba3bc6cd747798a93e4c922623652d58ae451e5a15f352368b0728e9083eb66331b2f8af4b42660e4bb94568c7728b1255b27b18a91a88bf3bc63e4c63a3628ac746c9a5f19231e3248846d622fcc2550fa5f98cf75142c144a5515792720a77d0d2d3d6362c2b92c349252af15f6328f452524a552f59cc543bdb207d5f98c995488a8ef6cae5624b48ca82d90cb152828aaa58e14d8db142fe32149a2ce58a13552c72325484cc64a95f8b6a8b390c62fd327b629250b11)
(k 7 5 11 0x224a89c52731418d4a628f4364e618b1130862a0c4dc9bc56227a9942cad4be07b40ad6a27d2a2315dead2024f4a24069210193abe2a11542b14789533d0a6ad5e24e6224a494cfd451295fd36128d1620a58a96b4338826672856282fe9b1b27254c467a4e432c442d6522d69b0946d9deac9)))
(br 151
(br 136
(k 7 5 11 0x24c3898a4a924324e21b23ca5cc1b5ce41e5aa851da235aa23cb9838d51da6aae52e1e48d608e424cbe1721265f82ac5da4e5923047927251192969723245c9e5528717260c15ab4114a50e1216a2a58b2d16218c8962983396a83f5522a50960b54458b5528870cc58a4c4caa4bec97a8448c68576994779022c485868811c329024a658b0db58c912f290b15aa06867b)
(k 8 5 12 0x3bcc518a1c5279321a2145a9b29698d4a1f5265f10262d44434e24258ac912d4ea522d42be13371ea2e60aa509d848b982b26422943d92ec51fac90fa6294a2d4429eaa5318af3d4f68b1fa2db05262fda487d16afd7a9471fa8999d4636234e50a553636c50715682d4b2a59683dc6d0a8b8cb849682fac4c17a9911836d17260a469220ab116220ab144a62851354ba0b2d162544414be5960bd6361fb2d1090659faa58a2a43cac28497d82f586b54829352b44c632415432aa155e414712a56229a3f60b1b25a069a6a15e3191520927b4155f0d628414f2d94b561434868930f2d94b5518cac572ed))
(br 136
(k 7 5 11 0x1fb130fad911a2965a7eb842667d5f9335c852aa51b63852c645292ed9263155884c61aa498c9897e7b42bb4182305599bca5aa5344b8f69920f2d20f3313363ca5da4ccc52e494c1c42a95c3670b517e851db071da0a942bb682891922a4caa5318529aab914ac949876c4cf610a8dbb62a8b)
(k 8 5 13 0x1e3130914e8b53ec547885d1e27d8aa4cb5a362869bc550d49cb4232a55f816b4d93b550112f19044c4daa504b5a163620f2b5abf69217f1b091162a58dc665a2368cb945896a1222454b1b8ca132d94b843064e354c98a884c6477c5686253071aa10a2d656d577c542c66a2c45a8c6e142c6e9220f1514a172a57085a87f49b562a3861343969190b53d91920d4b1b6cc142531322a54627355f9191276ac55620d598afc4acf683c641aa31cd52fb256218cd55fc550a31cb102fa94e2b911b1ed8e2a5622c4ee314194c63dac43dafd0b1917e4e42e50f4398c565a263391057ecac8393abf14a20d0558ae4488852464e1532b256b983c345688d9c8a554854ca5410c650512795cc6db2ed)))))
(br 73
(br 106
(k 8 5 12 0x44c254b9968b93bc3c692bf8988d15351868c92e4328c178aa4ef8aca42361a07f3cbbe2b051fa3c89f97c792fdc311182304fe3c5015f9134c4ad0793f87f2a5dab909976a5a235cabf24e16e52c1868c10879f9fc60afc1957260ca454a623867e5fcb6220caa9063a48a95c8a978a3c5683c965824a44092758bb5727f29a2047d1841e8c2a59a8b949c5ca0a85227353fafe2b3b182305e22b49baa480884cddeac11fa10e7954ae61a079548970fd428f34977ae45092e54b06232f0ed54831bb51e2942553b54a3d5a44435c245490946a3d821151e5daa90fa47b844c8589f49b831c569a852f896a1496a6442c4420a7da4c552e0ba6704524a5cf2ef5c93b05252b097ad7c728e52962a84cd480832a7ef58885654996bd60a262246925f84a341b67210ae58286d848a4cb5117ab857f23)
(br 100
(k 7 5 12 0x8892b254ad82b840f636c16422349aac41c51a828a55cc1e1a3d6220f683a1489a0ead12142ae5fa4a50515a42898ae6ee0e3773d8b92a49d0fe44d7e85a0889c344eae562ed8acec578ad828bf0f67084a98c93ce57e6d10913f88d157e8d7a88d3c4af1522bde3070af3d6528c9295162b3976c8c1c4a521a0be8d84ac5ea0e3050b1469530d10558a6a42c65db2f)
(br 112
(k 7 5 9 0x42a94429194451a20b19444e2243119d89510a4aa048cd042560a113053893f7aa364745091a45117a9cb29232255fa41c2165b11828fd2fc5490b1112a1fdca504b182c86762a44ea548384289790c1e8215aef1e562e512183c1646b9)
(k 8 5 12 0xe33b3bc2f8444fad932a94484fe125dead04cc1e6aa091522b3922a456735f09ed7d0b413f90714342d045169294a2377389391134ea151a2949d28a2c288a84a5a098ca08959a89fc46ee252a51b2a0a76c214541286a50973da668a7113a466723650a8d9188f2224ae2afd11ea91318988f2a4fd0e23c8af3490e2b650873e9159c9438884b622a9bb854c46c34111125715032cac3c9f62b513f82b50231c564eb113f8c8711a62a4ae0e3bc21ddf1513f505ded914a3caa62227ebf1116ca82ef14aa9b0915444456328891e7118c21c3cc56724e51588bbd632312d3f43caa62241454c46c20e2ad0ef888611c43ea76326520a41d3a7958cbd72ed))))
(br 67
(br 145
(k 8 5 12 0x853145cc645ccbc21686235ca8f05ca1423e42a19786d14b430855c9f4b514a2e5293e95b1588bbc4a47d4789ec444651a40d141ee2329309034e8691de9d6292f20e405620b12f9e50ae511225a8597856a14e525f2d58c1572e11724a5ea3d67208d2c5eb3f47817d0af128a5c90b051624266ea2862c25e2f597b24548215536d2e632152c71c254ae6222b4c51521b3194ad62b99793915349082d856256b241153ecb4d288ae51e1316ca2b390a5549214545a4ca45485bed0c41aa563110429531163b143489c94b196c8a50cad914a1e62ab188ae5deed)
(br 151
(k 8 5 12 0x1b490a76a5102971028c9436ca02851ea9890f40881a29110c623d372d948a525b610f67aca5623d53ae10fd44a5254884cb5570fd42cadc226f31788a98687712e4b6b26588b544461230a1a4e485708569217285f9cac41e41a6768358aa4f17684b9412c5da1357ace54a286570f212568a10833b90b4154c45aac51b2568c246431bbd0a14ab144425afd20a96c6511b58fd2c4c685708e125afd1530d25a84963116a87ecb44b5de224d554c449684b5aaa988d844665a465b23652d3091125a4b54b199cac5dab926a0ef117a9431b4a558972354b91aa5c98672134485722b53afd3146a88f2c622f52329087156bb50a3d476ac43d44a5eb0776c344454a295622530d76b55524053121e86bb5e2c9)
(k 8 5 13 0x22b072421f414b033e93f46ca44fd2f2d6cc449b8a922ab194888ad60ac9069a09e218b413f462c3452c4464c558e286713141fce245626c956854c849d2722a456d5339909310c590ce5930d22a1f4a50c59f8a5316430d064a14e220d53159c8a53152d115a4c3e22c7588f13246c8f1324d36512d88a8664d048a887cae86b15cbb4282a90a522672c514154a0cb996852a72f1083638a95cbb65218a1533f2e5db2b05cb94b51625a91e2946d0db39418595caa67f29868f10fd9fcc4988549dd3187ca6264a42e61e172fd9fcb4f58889b152b906d549921f42a61f2b29f435abc4569521dc8316da487f98ac489ab59216c1a5537727eb15cbb62ad5)))
(br 151
(k 8 5 11 0x12b26b0d11a0f52fc6d0a5707d3b92b57a044fd06778a53bd2ec50515889c9eab10be3ba64ca3be4626446962610be9d85f28a1417d62242b1728588fc999ce4e1a11641abde2ed2220f2afad8a191836a5a80ac4922bd3a4a448cf5a4a52b103f17d1a405234295c2f8af9588cac4ee9d07e2231b1eb2952a056ae112157921588af27a205fa5970886c15290714260af508b8d8ad2d5024253ae1ae8e12944a8fc7085122d599a89d31612af15e31676b19c9092742252b8d84ebb5625f1fa2742fa2dda1423ba04464aa4647a3f6569d70abd0a3147aa132b10d57bb5e2c9)
(br 119
(k 7 5 10 0x2ba4de43111322bd5a1112fddc444ef47273315891146d4562bb4405622bce64053ae10ee4e8349dd8a44482a222768e772222bf39525138ab15624045049315252194798aa0a4dd29416b3030892762a82a843591211249284ee26ea29f4a14bc4582d5)
(br 95
(k 8 5 13 0x186ae4f67e811ca445ea25cb3a2272ce54b290491ca25d439ed9cef1b2228d91b8291b2128aca5eac904cd260e133499f86cc444d9324451a41e8339948465cb39071a1a3315069b6a1446b246caca2db3f20e88a5488a24b691983862c86224d42a658eed26a4b49fa160a2943ea029b8a84dc550535810b4da494d9dcfcabc6cbc92d9fc141e56a4b48b1129a5a835a7e9708d6291285a488d889675365b0970818b3942c443eaae4ad37157696d0c5a4d7c4f58a384ef672aa70cfc4a82ba6e76c1182214c3052ce0d68d308b3a350562c25ead5)
(k 7 5 10 0x3848abb482882cdd8a3663311212445da20b2d425c2d511912ae19484150ae16aad446e062158e5b4a51215b58a112c55289b4cb1dda0ef430da5a95a712024de56085958ad3bbc4a24de0ac56485891b808b5236510855ac04af8f2524253a58d7c17e0e12d4ea6ec59ccac648b5408ad20ab1288e58091b236b596c0dc2af)))))))
(br 99
(br 106
(br 139
(k 8 5 11 0x3c41a488a34f6c110e8f1da112853d8914aafc548a91523e93446a463c65a88db4be0a996bc5114a84db94968c931552f1046b949aa08c52a427d532d78d6c3157e4fa22959da9498901a2929969014a47eac50a26c42c0458bf67274862ce42daa194d1427c87549230899ca958b2d78c4c27e5a18b2d58898a2498d2582524326535113fa4cb5522343d93e3161e112c5275624d43d89aa0d12b154cb5d25444d9834d29a54ca42958a3153e09f9da953154cb5e2f5)
(k 8 5 12 0x44c21e89a1dd3111da3b5ca20ced628ed7e91323c8fa3476878cdd138fb155a4550321e81bc4879311072930b7423e17d1ec90be44488c3caa837abb552226226a5a2afc748424d65b568849cd828d10a3d47a9126b6eaa47e9527ac146291a2355212a5691b09398a95150f114fcec1dca977888a257e2721daa92f8ed5f82fbc53f154449c9df31528b11ca3bd62851e2315232d1de315525fa6496a7257545a38e55fca4729e22a5224547e962853ea7e262a4324ee19ce63244488d489935f2c4bf1f122bf0bf46831a46be28b037893715a9d6e9bc588f1528b118aad0be7e98a9518aa515a54895204469f5d24d8f89588a7e1323))
(br 118
(br 157
(k 8 5 13 0xbf23e20f435fa9472883122a5628832642f906c97eabc82899524275b21f58a835887120c419a4478ad39482cac5795b157eac57225ac520f4313930aa446b943651a62ab54a6f02e4a93f62a6b648b9122a93154a2fc2625f4dabc568adb685695f4f2fe86a53d89b0d2b917283098bc68614f38d0cc556a96ca2fcf52720d956a568636456c4454ce6daa54690f192528995c9bc5ca6a2e45cce5ca2e46f6497c2b54a172c9a48a5172c931a3c222a92f85f3155e042b262b4f3141b33941457c55fab922a98a22f537a0d631715e20c695c81b22faa6829112150d3626db262ab54a4345cbf46c9155cab42d8e62762a4158a4544e62e1f60a4e5318abf5721530f15315102aac45ea83588589344e62e0aa9d8aa0c23552f511e13a2762b397eae59287)
(br 139
(k 8 5 13 0x1f47b2fa645b4bea1a7c2fa6ca1982a4856e465f4484497d4ac51b2394832965a0cc64a1c528832965b653494d4543f5ca1b31952a2b390a58caa32d588991c464a1c274ae52d946c896dbc95c548784c9f4bf397ea7e8ab91110e9ad9067b12d888b11ca639cae478a224440c67321d7339b282c4f631ce4bea58c8419ec4192a571caa54d8b14445891131d7c5f9512fcbe9b46cc4304f606b9f8a99ec861e18a7b1948d489214b5350a98a85f4450e21c21e7da79bcaf088d3d525f3da0d62095a2582c5095294c1388a5469cc31874b14f62354a106af44a1494c544191229444a1e1e2fcc1a892b11ab192988cfcbea94f8a1c5458cc494ba592f5)
(k 8 5 13 0x4ac6c8f64448890d9cc66673128615a6543890a458a09b3db953210e83648afa0c43b153e1b288bbc4e5fa20cd299088bf63e394c9348ef446828722a4384ec44ae91f95ce5fa9f5c8bf0b1ae8652c5de304224bee55fa945f8e5778835893217c8364abc348b957857d057ea0c8295a2bd2d46d0572ae5620bed9122244459852a2b49cc86b6365731913281891afbbd4a6f082b754a20c4cbbcfd5784dc7c649a5415c8b9172ad15ec90222659cbbd5e8358a1c6c95d222552f8e512a4b60b2b0e65be222735f8f995fa222bf10f43111173398f97e173391395cb65112fc654a41d431052727d2fa86fd57a7e6323)))
(k 8 5 15 0x8311a4654a2327aa148b89fc8d1184a350620e851522a4faa54fb6423421572fd988a52344284c4be855cbf676e515a2348545c0d24553929c7e46ad10a2b442ac49f8aabdfa1157e92a2fd1b177a8485fb3b13b277152754a13b352424fc819cbf482a264549a9de76a5588fd1fb1f10a4151f7ea1d7222b4346421e724148944d0a2153afd57c8c06b52ce49dc553a1ea9dd342e4634f5eb2915e9dc3452cd4e22bc4e8b92bd3f398c9230da5c89f08f4093f2357ce417c58ae432c4e462c47aa7d12857e8f5224528da4ea1442ce441847c854a294449fa737aac51b17728212fd9da7c388af0ad8f95f457e8579531515efda08fd2b51a05f84aa48a915a2887a18484aa84909a2a75faaf3d88d2765c87b20d5efd28a4542988527315a2bf55e894fc8dbac9)))
(br 79
(br 112
(br 157
(k 7 5 12 0x83af4728a5968851094a90b115e90142511257074690522495c1c52af51e1caa52568d16a74cb503451d21928520e8891eb520f2704690a9728aa588cb57a12154a7311273137a9cb2916a485ca5e889bd45ec465ab905297cb97a84292db0c140f6e92e65af58b92904a54a7796bd6261ec2157a1e4852dad4428f22151244c8b2d8894d26aa685266b274baf4898bdb1a9a8d09a89cb612d5)
(br 139
(k 8 5 13 0x1032910a10a7730b54428d6214c21d2b50ed4aa15260f5498a9309f44cbb4f7311457e9aa0e53ebb47a87d5aa4c3c95c96b16c224c40a342bad424f1b20329baaf493b14b22f43f692950953c95c4a9115aa04155222f4f2408f53eb566a1c493c6c185139689576a04204c2d542a5c5e8f53e839c6dca1da27b3f88ca51b908bd4468a2e4899ed4724f1b0b97ab565a226e51133dc44b588ccfce32d9ca94829aa2433f7e8e924313888a531462cd48517289c865a89)
(k 8 5 12 0x2947eb248cc146a86abf4ed4b8fd23644dab35425124a48d08dbf4c2952368984bcd64eb5498d511b2fc1c9a9266a8e5949da9720a23cd57e88f76a250b4911924e8f292d516a292977ec6e6a0a580ad46ac2652bd2724e5728d91ba6818a7187a36970769c61e50e36a5398b946c62a2c849096a909546874d93cb45244b50abd948931aa6292a391721c526bd999315ad0726a49ccc2a4fa3f484a5d2a3921252952e911a4252a25b0952af4e63b4fd2f444a2e2711)))
(br 118
(br 92
(k 8 5 12 0x49d132564466244627610d9989150956ccc473958bd182d993a266f03cd262a264a888177c5488aa6523d49fc4e5a1ac3565a5f1fa5288114a93609be4e47c49a74d50ae4b9478ac46620e281126b99bc12b2b6cd8c6094a255b3279cc5c9696f11713a18574a994c9e0e365437e931082bf6625f117130a5389132950222225cd2fd20b311fa54c4cfa17b089d24ca8c642f4f2fd10577a322f42fa55fa6118282945839fa30483bf43069a7ed55272714aa91ea28b115e8b0d147ec9ce514994cad2715099b79113287336452a4e8a0ca93939272c72915311153157ace4de4c4a9464529fa464927314154c4e3f23)
(k 8 5 13 0xf20aa63449329d0652750b1113a222c54489d2265258c3da1f1f4cb541542333339925de1a48522a9684ec8e22ef20a349394446942c64be3549ca1a535aa4344b672f124c5c6a883cb6528bd9e4e1179690f94b5454889304a92f84ed168f1189a942141951a54934e61b28ac9ece56d290fb1345864a3415f83a55b20ae990ca9a94a71272324ca8d4290754ca488b5490a8a41e7220f395150a45425aa2d265307939079aa74be4844ecd474a6a52a3444496a7ee9918c53d88d52a148892d6a815dd28d10f30532c59fa5c9095194c5418b4514b4d379512c6184ca5253a5f748790e92fa7498b05ab272229492947aa62ef5))
(br 106
(br 157
(k 7 5 11 0x256128a92d8b915293097489d2542684da492a1e6267d13212a4ec5de2f51e2888591d24d8aa261e32d1ca2fa267da283e9852aa59a98c226022250d8984c65b1725b1115f2c7359192d29a96a6b23268910f251a4c25d28d07b224c9488c925a89528fa25b110fa52c54296235506b216121ea858891710a52c547ac467a109469cca522a236127d26d6c84864c547b48d25d2c5)
(k 8 5 12 0x4c450e4f151e31321a528e589a128d1275c9cb05172273298990974c443045f4e90a0f19aa5d7a1129d06f78dae5a17c42a3427622ef04ace5e3275283796b93af4e55c896c9c6322258e729f9ec4b496a2496a731177896bc58a498989384bb167f2d0a512a612629d938e962bc5eb171155e9390ee2557b014e8a3c454a0e64525a25a6f4a83ec168abd14522c45720c55ea4496a2c2767311898454730e6fd379318fae49c89fcd6022941f496ca692ef8ac4dca0ca42a5ac514588a943594a5e8539381cd7a4e94d1a4e446944a2935514e6bd62c25d218a9118a14b27065b39ceb64d085849099392d0bd244a7094691117b096297deb23))
(k 8 5 11 0x22a4b91580c9c2929d2f89d89845692795cbf44352e0977ea5572d926a9d84bc6c3c4f61c54a3c52f210a59389746ca5eae912e23e0e2a32323e121072f9c47ea5425c91c9e0e7d5c90922ab977c14948a3c549d91a1226b4789842cd496923a2c242469d2f87907152a74e6f574825d2a28a9591923a39cc083454252a288571f52eb96cc441cd72436761fb1309352bd48a9e25ccee2e232899138f94510a46a7676a522e11afda289ca349ccf652f50fd8fae64622efd1458a91ba488dd262ec522226abd938853148d22a45652710c53c62e2162208962a762b5b9da9427a854c442a2a78a962e4a42f4e67b0e2a510a1ae521335b3f6365f91bd5d2c9))))
(br 139
(br 106
(br 61
(k 8 5 11 0x255353bc968b656dfae112a4b5d2f50ef528bd10a4c92a5b70c0477894a72852b6fd7083a50a7897dea1fae113670bbe562945e87ea14892db860259142285de4a8ef43c9c8ef9697c34895a183487f44bc66b3b528ed27701252852523be5af110d25af144ce6264048090a894a450859256033970b944e4e962896bbc778ef255129b989631329c92a27e39a2692fd17a4ec7ed8cb7017083ea24396025252d112a17ea143f5c33904dca68a3bcc596bc626293350c2a4cb52912e87ba462bc5ea91)
(br 55
(k 8 5 11 0xe11155088d28662529c2ef1323f5c2b90d2528bd17b4d5c8bd44ca6a95e2246fd7084cae4f1132e12cc04508a18986d7087f5c8853843e8694297c3e8fe40d3a1ac1ae5aef3850a495286b2621654a9d46b944c4da4543f63ee55c893c542e62ae50c60a25f4ebc54ac90816084952898c9c2751a9b29270c04b91997d214b918a17c21c9cd611c7792436a518ac1b58a51eac514a9d206509295e88aba58a9b093c054a09c9751a2347e592f9ae4691)
(k 8 5 12 0x96a344b5d24b662e1094bbc9539842a6a9d3d4bea514d5c88113ba6a95e214a5b70c04275e23849ca1496bc5122147d8a87d1c2515368513b0191870ae470c3c5c8e1918e144c050240413b392fcc440d3670a251a434225de2b88505ac55d29d182f52fc3c888b570c054a591de1e29c95c7d89901708137519dd3572276972149ca849ca531327294b8498a751a0855cd0442a2670ce4456724a60622a78a6b4d9697c4a65b0f0b20855cc5686709690e9ada02f19aced4ae51e210b3149c7ea657207f4293d10b31adc54172851399dcd62ae522a287159a8b6a1513989354c44c4fe49d0a6da6bc54ac9)))
(br 100
(k 8 5 12 0x1312f5e2e912644a1e5e8449cc2f646e11424794976c9e8a24272a1572fd26227278b154a4c4bd3f5ea31426ae990af4938891519190147d1491c6d0afd708a6ae44793a21672a5036bc50a3891b4a90d14a8ca751b5c9bc8d89cc642325942a953a4661a1ea7f15e7a9c4e13686d1ea857ea4dcb411fa435ca4451b1cb2928a4a5cb311d2868e9989b5ea1317a98b3d10a7a9cb2911b399123f64e1da854c67345708f51eae90938d842a065f21b3b9cb954a8d)
(br 112
(k 8 5 12 0x528ed3d5024c6528d042af5da2254a214b54e5021fb898d898d3c76d8e527b02668a857e8a92f48dbf4f64e4a2bf51b010a596929468e92f44c636f53d9059582d48d82c6e029c8bd20291c6c234bd80a3c4b8bd2569334ae5fa5917a114734688d314da46c4a5ea8d528948bd29637411fa46e0a4a5ea8d4992325d392042473dc4963089adbf6821ea6114a49549019cc6c284a97aca4f69112d10a4ba4e82224851263150a9712d39aa51a254485728510a46cda97101a0889a2a35fa1fa85254948a112aaf918854bd043e9454a52a7b12d9492b4b4a2972ed2b92da0a9438859528c55092d8d92d94a3672e5)
(k 7 5 11 0x5b2e454a32779394a51aa51433d89d5788aa74388977e9a572034ae5e3314844547b4d9277715294a345868650e3214324bc4f6434b6ced1b3952b942364e1327b2e5b23f4456929b1ea4685f4d9861e1b2710fd3d8a514a6f93bbc1a4de25db2b91ea77c3c3493d126fd93881282b96cc04b224c7b22b0109d46a828a9192328d498f6fd09311a97163436267b7eb6522bd))))
(br 145
(br 106
(br 55
(k 8 5 12 0x133051c2ef0bd8a9c2b922a12a2b9ccc24253a1724aa6c254821de8d28445a56be61222748514a5429d9c99c8d9155e8930c5a4d8e0a31529264ef749351352567251c9c985fb13132a485f29b2b96c1449a5656d13254c24144acad0b0970a444a60a2e442c16624f442c15c21ed430b99889d9cbf49489d2e52976c5626e506b488b4973155e92904ca4693154e8fd1229d4a5ca2829ad6c3169226b095ed8c1cc46a831342849ce41267284a169211b095ed35c301)
(k 8 5 13 0x8abb50122a2bee589a13351114054a192ed89891849095242948997c919ca12c97aa3411f82cc42469b1372bf40fda2a143ed357226217ce51452f9648ab9398a3a464e0be990a4c569a2caa4c5652e589bbc2ce7380836ce4fd898b525472cc60a849397ab842ae85959de53464c44768e52cec5ad93580c5477cc54a222a6ce4ed0a1215129c84f5fa9ad36024d460ce408aa13e923498a89ccec48a2e52e5898b3b942734da48bd9ec044f5ca126959c89fcb5fb132562d4bbb96923f44a8a6a1512e5988abcae5b0513980c45c209570c451313d8284ace62674a4444e727eb25ea11a4d99c234be91030af44ace4ce4ec6726a5e8bc4694a4ad360225412a579fa5c23549a292b3948b86127b))
(br 100
(k 8 5 12 0xb911342a6b3913a42bf47aba47a89d5cbb49e93d7284d5c2857e8b94ec4292ae176836b9490bb442bf6ca691ea2148a832a75726322a717689dc553515d5165319728ed2447a8ed908a52726d729cc7a97a4a51944dda8570850922bd1195b513a2a368509193a269d7ed0428a859c9453d5fa10342bd4fd7485f11e5150ae1769030ae4493b529cc4668a466523d439b86365f28a4a4659cc4dca8d024abd163d47aa2ae91139e8e98c88fc4c7ac6d2ae527e2a4be41c2a60f2b4fc7289f95d0a5f7090757bb6520c58acfc45676a51fa4165657cfd2271f9cb947a8af8d9092bd0224ca497ca49fb5f1111b54257212749fb2b39b842be2a89bb68a7b)
(br 112
(k 8 5 11 0x12a2c840cd495d14fd4893580af45c9073d441dcaed3154a122853157b410a9768a9226917a9ca1caef8d939272294c2672564ace63890577a447e8a19cb968a8d16a809220da42c1dca17afd3d48d91b7e822e0f297aa444849dd160e8d87d2ee6d4b883ae51b42b968217c41637011fa2848146e0a5150511622e3689ce5ea91139949299da261393f4df450a2a45df1b39b951a93232829ca39505445de05a95126212a118a34256ae9696d9da9484af6560bd84882bbcb32b20a41dea9112a3889ec6672e54088b0853b9193d672910c57784f5fb89b392dabc04272536ce85a481be02ef39936e58d8ae90196af42948954bb42555222d1348bd4127198db96527b)
(k 7 5 10 0xb91721fb2b83907166ca41d1a42526245093db6444cb96cc447e941529320c281a96620ae9b13613657a089d4a51aa59c877a9452ce45284da5673293d894b048c89d77abc4553a4a483a7671349153bd19a0ae44c5723bc455139dd0e524660e2e4948a1d05733b207459ca95caed))))
(br 163
(k 8 5 14 0x424b91415ca024ec7148b6477c448a88572b244e992748952e51372889bc53243448c4ce94693d3945c8e99384eb962715778fd080d3572ef828c988b547ea320dad51aa7e8da898d524a14888bd469136a8f60212a8525c39a345c9fb137288d10510542c063622626d54888f3947e92244dca396ee8d101416364241e5170189b543221305236fd11b5e88b7ec040af458c9fa1fa45c6e0a9111a3985966a738c87ea32692528d89b94e24250509c9b48d8cb945e91a11393cfd0742bf592e1)
(k 7 5 11 0x1111ea8a90d72b243d89d2555e47d131214a52a4c627435282bcb5130d24551fa09fd72283491270f2428f6738abd41fd61838d2b964bb480884ad2a51724354b1564880993093d4808f16490172a22a59a82948fcc45297315afb241a54a47d155cb94fe444ed10186881ca626e546b54909130ed89a0b2128a82c259220b211137aca52225b118083dc4dca4447ac4daae1)))))))))
(br 141
(br 103
(br 107
(br 88
(br 130
(k 7 5 10 0x23e5a83c8c9586d90a244554281c6444925284695a84052e919a50b490da40e568384d50b2d4448392e88a0769449019489b234268a13691ae1071b689725b2370887a56970a14bab53669a4b945a852c9e5a26e8f0e2850b69ba94fa4b483c8c4da93372851ad9)
(br 145
(k 7 5 11 0x10109c927a496d1970b14081508a49f56aef88a02d514221531878970694b897a695d97bbc2256a43d2e214ad50cc6221b456cb625e772d13b8190a8d80b944b61e25ae510246846a3d0b5d8084691f5781c9426f494295d8888187d42a3dc22043bcda13e79569a41b44fab4a6854b92d64925102429b42f9f492c0c4da5e26e6ea1bbd4315)
(k 8 5 14 0x435121df1550b9496a3243e0225a8f25c273372ea862a09796c4c25c3d936e5152b596c044bc945492e11f2d81c567610a8f2327d2321f62aa111242874a155a979ab84396021927114272a044096a7d8a8ef1cb0319240d6b01c38c916a294ad8ac648a8a11caad8989db96032d4b84bad45ac0492ba425d0196b961f2910a4490d46497bbd1e18ae540c8cbbd42455196484f98a8c9ec86a324065a8f3242f8e547a870e55d5511e9f07d4793577d341e51e3641f51e9f3bc1e477d65523f2fdf44347d6ccec2b62ac904c62a42b965a2141985f3dab5dea19b95515b37096a25aa62924448891130396cec45434a326a9ed5a4dc448dae52270396a852e4d61f11)))
(br 100
(br 118
(k 6 5 7 0x9595c42a7c27e464ac7f87890a272b508a1a7b0f0f64bc4e76ad26a0a131c3d0a2830f48cbe16c4841ed0b35a9c3e26af)
(br 120
(k 6 5 8 0x224859a9612144890744abe5ac514a1d33d10a4ecdd3f150af8aca44f4968e29521a2167aacad4d21533db1426abd224d426f3586abc86c0c069629aea6097cdd168957cb54b05)
(k 8 5 12 0x2148d08d214ae7b26e16c31a16028f2460f62455e619a8aea347317e7b11a2828d42a3e020854f87110a8f45d5c2d67a2d41a6069aa165a7b88b14232a51e64224f2d1379693752abd2209f47a075711e4b64e81cac818814b9ed6a48439a54909212ed340f70126cb490a56ad42c144e88992e25d374f9ed5a12e7b2228f5a889a7caf08b4485f569ec2be0e80827d7f3526d050afd26e4d49a93ebf488204b68f5a87f09f9d88fae9c54a2853a20623e870113ba8963a0c4c3151e4acf7374284fa062a254d350a2065734ad44acf64fafd2b15038a962a4dc9bcb5fa4d494a74a5579290854d5fb5309bcd62a0974dd0b357ea7d5ae9)))
(br 90
(br 136
(k 8 5 13 0xd93848a9159ea847e93124f413489ea84896ae3c8ca624650da09ab03119a482bcbc44b56021c49ab557e878d99ba2c1f4d2112d59e94223d16ef26e86889878891c2365139da160650491cb5de49ce12070143c87cdd16a5098c54a922a697e8691de54d5d15569231414bc4d0d15218434aa515a4cdcfa25432870ced1e1c28f549498a9e49daba4ba2a8112e3f69a12c9723277c8c5e4544cd5245469a4d866e7d218d91523f53b479167120a8c9276ca0425e32385527d9a8fd2628b1a44c49691aa43c9528ab84a0b650a9f12a2852934834ced3e14297818bf6c88089789cb4405170f062d0d2e177a1a5e6b190694b8794282fa1424a5d154fcddc27b)
(br 82
(k 7 5 10 0x594b41ad0303095b85528512d26f1512d8086b8ac8d0a4042d85b38a342b8b638d042028a9ae468581a3c868f182836c544b6023be2b235492f2bc45c0e3244c22cb72d1239aabc4b88a92d2db84b303949f424703728e54345788b9dcd5e207f22d5e17e06f182a24394fa1e24b6026b25a7d91846a14234ff370852ba5a46a249190308d2fcacb62332b9b9f60ad9)
(br 64
(k 7 5 10 0x293353f48abbc44c049291515f01202856a878c65159ac8c46606524a49f443449e6f3d34d65e305069466064044955f3127649cb61ec91d255e12495509f410ce21c48d4a88d929a5e32924a4de7a494a49ec4be930f7e9032075927b498281f67a9724a93abc2535d4f5cb038c8954dcb0c8d2915e50c662ae126a3c6521c4a0942436074508d168891c4d3590592ef43788bf4660614361939f60ad9)
(k 8 5 13 0x2bc851354f50a49cfad90f249caa21478a56d93e9743f97e216921c68625e4e22c851e3372e9371e48524e1f5e32b1e242976b2456466907f578a49f50ad507f5787ea3cd526f2b429612bc8291596a761a52e851161fd5e39a388cabc22b3754a166ae118a2067d7883ebc4d99a88536442a5a1f5b34315962c0c9612e4320640d2e44bc45f8b2214921f6b24b3486293734a84818af36503789f49a9b218af134a543f87f6ca14ba1a434d65513f4494d240cf1acaa20fa1f55e8abc66b296a89712f030f28512d9487d0c29d8c843ce2af214973504acde2a818c50f35942975c27b2063c43c677030a89c60ad9094bc6760fa82afe0639478c15b25d25a6c93d2033b49607232c92f0d30510196a0a8f092bc4d62a438892b8454904d701a0c8d0a544611528521a435458290d24f052ab666a8d))))
(br 95
(br 136
(k 7 5 10 0xe5264408fa2a50aa5354314d2408990fd98a5486935434b2c518a534cf433d8e110a9525ac51159ea05aa8b14a31418676a52c8b5a547297426ee589913869f6c21ec4c9526ca2c328c16a9324a95745dac3e872a5ca989854d0c3dc4e5aaacee6a4ec9da942d8a6132539da2c1e505708fd4c94126f2d08743629ed0a9f)
(k 8 5 12 0x9f206a51b21c438c660613f2d13b38c0d4a464d90718cc0d1ae512a528a113578a029945a064051a14b154db544098a405aa404a11424d502d91d89a90ae510a6cc05154f84642962a85abb9607231aa11aa9728891127b0faa508d729236a923629a65a26a4b83dcd58b192460d517523353dc554228296c0447a2c52a7c7e87ea7e6e0714fbf68244c15d32fd13e3dc565b3512d80c8d0ae10f11e29f246912344b89b78a5454d2978a94d20715291a598180c5ab2d12a6a9f40499e9a4125aa9b789740fad578959465ca811ca8d50901202f107097c708bcaccb4f60d65727d4a890e14a9164f8811127b34d250a102850be7884710afd157c4cd4ba24f07094c94ba714f9251f4514fe4dcf50295206839354a9161ec9a974458f68550a35b305))
(k 8 5 14 0x891224293595a841a434a444b5168982844c14448d723071488ed4496d3e1163886b22ed2894641a4fa22c91cd5125b52bc43bc70a0a445df37508829da791c276c652e1b497c654a277111c2854f84e61f0d0d30502cb85222469acddcb1946ab41f53b4b80af2142bb409f398ca134d67d88a5d3225a9ac8c43e229752aa42048a9f55e45542206e522aa120697202728a18a84792b3ea9481b944491ad52d89f285034bbc44f43fa7657cd5aa72c3e5213509d2364aa578b14508a14b8a125c4ca94b24ed0f505362866ae50a9c3de20897896457a6e02d5034bc50240c27d5ef152c5646044a7e6e4de765261e1a49907d6a925de9708acdcd57295d40d32a18889f1b491919234db030da46a844a8955282f925469a4a58182e9a426cd28d50bc4a8942529352027340c3da850746b660ac1)))))
(br 77
(br 114
(br 137
(k 6 5 10 0xb162cb496bb4234bf1d2b196858b74bf6cca46ecec5fc448ca762a4c176896ac48cba4779ee22a11128a98ee7)
(br 112
(k 8 5 12 0x398f2b11415f95a2247958cc44b93225d623b51ac510f3c890a557e25c968fd4aafdab111624944bc8537a18b12b6624558a16e79232971de1e5aabf888bf0bf54c5ca78c55f8a945c06766912b4156e25b4f12da7c5ca0a5aef3152e4682d75795c141a50f62a344c65a2243e9e52ad518a0d2953d83c8d301468a92025952d057e850bf8a8bf8cb9c5ba322fc76adc3b56e5f2a519828bf1ec972622b4b76a83eafd373dbbe2217f2b2824e6c725111a787b264769b45f92d989f682ef037b54959ed7e2729d58cde2aa1)
(br 152
(k 8 5 13 0x31cfd17e738c1509fb350ef5f9ce3044a87d50afdaa18e5fd0cef0c17798f3734c44509ce0faa160bb44a9155087912b1912a2526942bc43c8fa42a85da25225a4b50a694b9e2950919a4faa16aadc284dd3591e4dc87c458206ea165229a9788a548a90aa15b8a110b294445090a1a52a1e4a112b114ed0455d258a8a14549d88b544a916e75fa044b5195b894adde24b49daaa0b2894565abf25a9dbc5aa06918869789bab71e2c10dd40859428f1434d2bfa086b2fdcea51124b4f114392c8e8221492c5ce79a842afe522853b39c1dab79588797eb617e895064b17868890c19bcec99b642b93ba7bb5fa8d25a44826cb4ad348454409bd1737739ba2044ad5a9722234c554239c45cde73a5c96a1e39e2e7346915444878fd91a233321e91b14f2b1)
(k 6 5 10 0x2fc8acf4951821aa468d3735f94f388bf6ec34469556aa9e43c484d260bc6861e26f29eb145c043758f37))))
(br 86
(k 8 5 13 0xe91ce39c73d364ebd1057084ec95ce8f1aa4a92570925152e182d3c39c3a5423e5ba8528689c54ae3751e2144346d9ba3c3650add528570d97683c85f9dc4dd215cc33926e2b889ba4b615c53caf3b35a151a4dcdd1ce3766e415372f9e43651a4ddce2a5151f2813b5bb313db1c929c23853510af91f290a5e5a25f6b1c3370e1978e19ba8494889af5da978c88ca2b35058cc62b2f050ac4be2f52f291b24b8a6c9d7af96e876a5313054ca5ba275c26f26a44c54cc6524a5d2769c27b878879ec3e4b16ec9c54b860b2b14a6a879588a4c9c4d5f3118c9251aae9969131c223e4a24ebd7cc6492c8d1a1624b385ba08aa04b6198d545433919bc899ed42ef)
(br 128
(br 94
(k 7 5 11 0x6a886a644a9bdba3754a8b1021f4de1cd7e4ac5e41434917aaafcb622b239b94922e4b9157c91792a3c6a919a0a4b55778f92824355f2b12b82bc448eaa255f2bf13b3e52a16e8505bd06565782a35b21f55110a6cbe40fb37a4a0a1ab499492d215f28b1b225b417ccadbb2712b245f23e5b313)
(k 8 5 13 0x70afc5fa646c8a6a5cbf709271520f2b72fd0a50d5ee182a540bf95d35222229714142afe2a25c6912e7b17e9907d22a8b4acf2b196b144143cb84a6a5af95b9b210a5710af9286e157863b855211615d8e3e5b29518e7c82b902b71f28b21a3eb1e9a854c891c54828733eabd62dd17e3bcb10b18ac140f323428429b58abf7088b2760bae1358fab72464acde17d234c822e2a7d58abdba53d234dc3156e2dd179d8409f4dd57c9de2d52223095225a6aafd0a4b4445aabf77817e34c5e9b3b788bf0d62429d91c995b97e856e8c1095cbd6edd6ca9431562384a1982315c33b34886a646a94f376764793722f2362b84528b2ef29a459ba77add0a20aa50957ca0abf21a82b05b28d))
(br 72
(br 130
(k 7 5 10 0xdd232465bb150d9aa9f222c629da73c5e4a50ca1b76322fcacaf44657add17a2dcbd2a6828cbb423c7ccdd7a1255ea055e2f5e2d995c9c3e48c97e97508a11cd8a12af90e7a68af95c662a22a4f6832b31d52e1)
(br 138
(k 8 5 14 0x285f29d132949191029d7cba445d8a1134ae728cadc9d508283173db157ee12762de5a4c477a5a855f82e93b2d03e66abf70cdc25a5d1f5c2b75082764b1716eef17f2b78b549698250de22269d8efafadd42ed1320f69928552246855fb745095251ca9898988f9b99bc4e92b175fb9c7388b465ba524ed04b942f976c943b686dd0f937963478635092929269aabbc7c87cd0d554592f778a3be657199383eb9cdd0f976cac3dbbe26bd)
(k 8 5 12 0x99cc5deb70e612f2d3489750afc236622843e93b315fbc4778a1b9e4abd1de428ef2f52e7392578bb42342666b197097a46478af49a97ee105d4297e1f57af96e82864224ae79cd142864a23519a08a12a656e176c3c2a58e39cc570873b55d21cea10735fb541439aa4ad95f9255eb75f239c39d422a61e1ced9928b751d0f5bca990e3cef26210a9acb4d55098229e9389754cb58a142c55ecaddb131135e85bcb48caf52e6e870a5cdd0e14de6b0fc78dd3b45f97a6118aa94588d3844b90f608f910ae15fba62e2fc5b9ba2628d0e6f95fb64bd091ccdb24be9224ac112ebd93d55defd)))
(br 135
(br 44
(k 6 5 8 0x1310a563c4ca18f998863c944698af913a96ca626e91521f290a14a99592520a46c848c88d3c846ba50b2d628b111a116bf54a15fae1)
(br 37
(k 7 5 12 0xa944c4c92b20b0d588b1162e73eb7418ea97091315ee97e92b3e4e76e84adc289addda9518215eed40825b2b9ab75623046097e8103eb74aab13093178a74899c244c90b85123a42a65a794c8793a562c51137685fa74909a65a3b476ba6222c5cea520a6e84cb766e1ecdd22657548e962831e2638497b7656475ba143744ed74c221add428bf4dc3a687179d8748fa6f21a6e97721af92332974cae26bd)
(k 8 5 12 0xb1414589237e92317f116291152ba44e84ae6b1925f1196885928a1c84a924214a894288554cae0a31c91a872512a2fe4ae97eb84788c74c92925735708af82890b8423a6ec79787b0f6a97388ca6e54a2c2729d9aa5282cad62dd099738dd9d8929ec2b88d63d05c206ecb48eb7959291424f65b411524867b471822de5b2b89bb47390d6e8bf4dc7ea1b179d851dd2ed14774ca45ddd25153508512174cb52f4176cae26bd)))
(k 7 5 10 0x5b8de2fe5ad525a8aa26bd2521627ccb52e1aaef12d7caf43562b315fba44b4bf86b647c896c4d8a2733714710b359bb147c898cb5aabf8ab844c91a4557a6a91517e8ab54c518a6aa2abd7c91504ecb5155fb5662f12b22fe5a0fb595e8494dea517af16c8a913d8aa842850a2c5f22c4a554cb5c305))))))
(br 137
(br 95
(br 112
(k 8 5 13 0x3947e873a566a2d4b29f1fa968b52c92d1cb5f779ec394fda98fd888e527dce01cebedd8ab249f9d887bf40e6a5234b22966a1924465a7b42b95133125a12a5a9ee2227c3692d449ed0ac51227285f0a5399647e911245ca39e2b610676a888bf472a9473a44a939cd53e3952d95872a94930e549b541f3198aa044b522355caef23296cacb618b2d4442db942a5ca4458a1cb1124830a2ab5409110be28a55aa9f23296cacf67d0f94b6561ec7ca7a9ace488cb58a4e5116a862ce496c45ca2325d0812d9932d272174b2b09b41aa7296e5aef064c665aa3cae2aa1)
(k 8 5 13 0x73c54c50f981b74375f21de81a662ad522a2746f1ecdd21ad922a206b56e9b2597ccac252bd95c3c888c557c88cd47e9edf24ec454e2f90e2549edce9f11a8a89f9a88d21e43d1a7b2766ac56520ff5f354ef1aa25ca932a7c868c596834b16fa779ee22e51b224a6f21e7d1b24865aef1c442aa425a7d3da35ca2bf0309f428a910392ca632e51193e93b81850aa4a3aa71972c55ce27ca13bc5091957dde3bc77a864abd2325e92511b3551c3e8ef39c9d376cbf48a915afb542f47397a958c8e79a9253bc7ba1849606e712624ea6133534ae6ad92073b98b75f2911016e94328650ebf032024b62b3b7282452a3ed0413e734e457e63159db942053e1ca7f13e651534144854a2a4fcecfb0d738ef27677b9622a5))
(br 53
(br 115
(k 8 5 13 0x1f4529c44b44f66a52c5592ad14a1c45295e6a15d1ac112e455423e51a29452c347d0c948a866abd052a35825a872b0472ad41dac12f522a190872b0472ad42be6a2f5f27d388b517aa164d0c27d7a2948ab856a324b514a5a97a9736d1c2ef3b63929123531aa119a9ab57b39938b509164886b251a2d6a697af84a9323843e9228d5688d5ad4c3255a25cbcd753e08557ab43e65212a48d466abd038c566a708f91030f3ead6a75f10d21aa191528cd4e20aa56a563222aa28b50e2ad9a856cd672f93e8bd0faaf05d3244553ebd9a9c45797a28a9abe4fa56c6456a35222828aad5c347bf8bc296a609144b74a5648769846a93515dda910a15266a43e86a3b9582040c347b530e270b945792ac95a9031da18cfaaf143390ed3e4ae5289aa2a5750b257a47)
(br 100
(k 8 5 12 0x5e8fd5690f18c8910b1162abc8a88588a948a898c550a2868552898a144297a917cb745aa22e526a0f72142831a066f232a110a4f9214652e81b157a2249f40c24d5b1526a96a1e21e4d6beacc849acb4a1c554281a155eed27607b569419dc85da728ad7e911122730a1294349434137aa434922314b5a0a5e7a07b5bb74ad39456a9442a0695ad44f49f40c3dc067612e7b8881ee073b0693dc450ac59683c912c516a4b8b5254f69309f3dc4448952a12563b43dbf4205d35f12b299432da98c53f682859a8b51daa784baddba376bf3b2be2144bade76c512e4b50a2548554a862ae1)
(br 135
(k 7 5 10 0x29442adc57c646aba48cb943061a2bdfa31c5a922a116a4ad0a48abdbaf90c546925256815a848cd4fd0fd54b1c7e9a67622490adc90ad4909199ab165a4b495c946296a314978ccd542e109194848d4e7a182f9183290e9908a1549825f9d84ccd4a985e50a4955d54d0656b7968b727c48a146292a284c64fd755eed)
(br 110
(k 7 5 11 0xb6a11015a98f3b1191024b8a12ba457aed07b3b5424adb216b3b1aabd808b5728809bc1bd0a4a942b713b3d880a15aab57085bd0c3956a63cec4ace53e95ad915a214aebd529191aa42893b56e701095214de1fdaaad57ca45b9032033b5a8d91b2b517a214d50db0d5ac04fa1bc29a9537c0424e62ad578a3ab4256958c8a192af522f9)
(k 8 5 14 0x24f1112f2b17a80b648194240ca16ab84272b73e9ca1b270ab4e5378ad0bd76a464231462abc48af4b60f662952e50a972ca4728e5a68214d2932346727cb6524deafb856a3a4e51d2728e552c449a8a55b83cb1462a7d7aed0a1889219a862c056e5ab852f2d02b5f25b3e8694d46f4a880b64e50b64d42b4d26f4a93ee140860b945ab844885691172a4c993e8b54096c54c854219d4d0c5396a6c757c1435316a591cac79487eba4ed57df22846cd7e6a5b0e18086caf5224ac6caf4c7568b5729bd1a3e44458a5eba4e511162856c557aed1325e8ef2f5f228462a42bd76a44468f63156e09fa68d27d5ab845b8b516f2d1d2bd94848af5da88a952f19)))))
(br 119
(k 8 5 11 0x7d16c26a7d93cac76a22315395b8ed0ed62d357a455115a9150d912f215b97aed0bd768e5889f44e56e1db5357c7622ab52d8ad4eb85432d12e306a6396be304bd74890a5d5a3b476adc5ebe48885ecadf2b51822f48abb6a24e56e1155ecadf2973e8b53b5390ed9a85f1bd3aad222e51da728b1102b52d872ad45aab53ae10468f69d94945282a4abf157c872b044b98ead2f66a9150c641fd4211950522bd7686c9f4a08ed3ea841fd4219cfb391b250ab458b965217a6c93519e727d1255ea45f2dd)
(br 47
(br 80
(k 8 5 11 0x354ed1c339222e50fa46a74c91ba384c11828d729935f0c13f8c911a6158c3c46a22070c5486d65f32b49cdc469223b6a61ca7d2444285ac0e76e10d52c8e158a34de394b506a9f5828d0e55ab85265b1da07e853184288598b74b243c62a155a2743b66285648dd13b9abb42d61e6706160952ad0a926ec188b94fa0c63051ae90c63051a6c9baf906aadc4b56f03378852a61eed488b14dc2c61f5326e4d51164aa45a9254b656850d55b82cab58a13aad222e55ac0c546060dd2156ec9af93b9bc55c27b)
(br 100
(k 7 5 9 0x2745ab944296edd10322a8548bb41c3117295f10aaf76a248a9f21ba7b70890a14af76ab4215fa3f5621a43853a930f63f5c2851fa96a355ae911a768ed24e9d0ed4ecd4b51d2a544c343f5121132d889ca16c44892429ec25a853dc444484dd3e7b8886307b56a7d0b357087b12242abc3d8850f6af44cb4428a996a7c0f72d42c0ddac5)
(k 8 5 12 0x4ed0d3549a9aa3953518b2d58b845798aed2a6394ed3e869628c51cb35af8f99b839582930df033d8e52c481b14928e54c4e99492d3666aad2d929252b105b9d8c7549a42c4c71ed5a8587a348c9522327b26ea9889111128cc0d4a4d42c61b27294395038888d7c9f5b222279153958f9274f6ad1f23d85913f37499032025b43c42a7688cddaa056cd52661454969cb034e9f43d8444f7354eb15c2b513b37887b856a5b9292c74d57c3e58f3b15e49cb753568b505d3d954ed2961a43c72cb472b64969459dc04959cb1520618f0f4548aa07019db84ed1013656e274d912b87cd56216c80cec17656d9263035abe4fadd)))
(k 7 5 12 0x14315364dd1bb0f044b25fa285b26ebe418a896485fe6b5327e1eed17a6c88d11b0117a58c55ba0af87bf4d90364deb12f68a1fc49c656a43d3b9ab75f21caa1374398bd429530f769f4374a15893b12640c1a62b3140a544fa6a728f9818729bc9f9d9f43e52672a856ae1)))))
(br 112
(br 95
(br 66
(k 8 5 12 0x729a46ecc48790f3893b22a81838c9102dd989ac3565a1c62a7e84a9cc3151a73b94629ce505fa174908e26b46a464b1707b276d52f93b054c56772572823d8ae964a2c3752d8a88d129ab93153e5b1503dcdd2d6ac45caef0d247834932537e8693f4348813894c494469c4a73b0713e9316a97d164947309a324bf5b3da7c43e424dc649619acb62a32416642610714785b459531aa93358d55bc90d5c909213269296d3cf6894560b2b14d729ba354dd9ca0a4e622354dd1cab0917071ab4f9d8929b51727c7e92d959ac4f89534a2d1e0739da8a2664a8d22a236721ee6e58c5b9933ba0d34a79470af4f13e8fa6cb58b01)
(br 110
(k 6 5 9 0x40a2c4c90f9dcc4828d52662a51c52a3e0206d4a9ec7ea359211583cec2766b6a8e7431aa7d48a4c45864a2e2ae7)
(br 126
(k 5 5 8 0xb504aa7e6a61354469354a9cc458b54f86f74a032d11f11)
(br 138
(k 8 5 12 0x9516af944492b9c102a54c93b0464f69550d4c28672d514a3252a4cb9cbb3d0815a840cc54a2444c9224d628a5478910913db14b550cb4205d29d85aa04a54786f3a439a3c29b2753d6135cb414a8f8087b22cdf3b498729d3254ddce11664a54409259db946286f9d91e9106b2b97d426d262388a9778e712624ddee50a17ccacfe3e54f29ea126a4ddf32d39e3239c93222739f219c26954f68122e111a1cd53e223433d9cd2a7d)
(k 8 5 12 0x64a94398c947a540d69f49919739192852a2851a911ce284e7202a09ce6f4a82864a80892a86566f46aa449d3e49e3223d118085d4056f49c54a865608d4fa4c5064ee715287a864a40480ceca0a0253480d26572796ad45a87f1ec23632915083ea7e2246493c149d8c934c043d8fa50834c04ef39d043d90f164e649c2c9ccd21279b9f56a9f96b14b6a222344acb26d0da959086d1119a9f43c86d4092b46888cd4fb6f11a3e87d9aa5c80879406824b480d2657275a88d1432d0a19ac3c284de4b42b2c596c9e570514549c0522d512b5286ac452a204c5102a59a84b459368ef3e83ecb4d525d3c18a5980ced2e1432b11f0107b44a031154862c0483cec23e03170c58092d314296327d9aa7c96896d0d3788bbce6e5)))))
(br 119
(k 8 5 12 0x11ec5206b11631906aa44fa2948890348b94958c87685b729f65a2330358893c0c295ab111d2444b20d61f6026ad3d6f2d62a5c929398184789b9ec40cf66f3ece62a282b9cad6e4552b5895add2228a92d314dd163b992d464b32b25a465da91115b186d246325048ace46287696d438ad3e5ae55b82f8dadd1aa17d19287238aa7417e2a1be3212936b74b32b1394eb95624951907f4684e623373db155aa109aab52728456c0e3227c4d4ad50c9c1f53e4d55a8524a49cad13e9d96c5df240c5494142c9454a8648e073d1f29bcb6024bc479431929a62cb43e65a0fb4d1b63224e7d0c57ccd450cbe6e5926e50537499238193796c040fa93464be3165a9f8a91915da4cbc1372fb95424d4fad509f2f9528c880984a92034f96d5c9695250ca94fc5622b5)
(br 71
(br 90
(k 8 5 12 0x40c909ca4153f25081d0515a784fab4c993c64259270c942d062e19238a1516282469c6060e3030b23250525a152e444a0b24a4a4c2c50a3262f3b91c045259272a461498294191a15161e49a871a0a153e4547cab4e581c1c9684292e927c825aa5ca2351964873927318852f9f44ec80a33272d825a15112f9e47390122a7d22afd429c53f3720640c8b96881cb449ed71918a498a154846cf4a0c9e062c50b050429265fa68a2a4ca18c92596c56e64d4242176bb054b496850b2a1107149b1cd53e25b277ca4e6f2b)
(k 7 5 11 0x4f8692851a5f0c9348c91a66f3b09dc1d9212b82a54d21fac9469ac7384060a6ea16924b1d23f62e20b0710a39cdd3e1524b52142c1656244c913742a7c3490a8d62ab4404b640e321a480a432d15b19062c065b374b9251cb37738c510aad0f2e5508629ce4acde7d2562332552a347282f9bc1be567ebe50aad828a3c0ca2943070e681ab42951581c05bab1))
(br 53
(k 8 5 13 0x3eaa4ad15aaf1fa1ccc75489aa544d52aed1dac55783db160a792768290362a344a90322a3f61f3b54899254256f9428952468580d247e8a0a2c7b80ced6edd0955b895c155a3f50520b4f0dd3f56f41428a50f6dd1fa4150aad1221ed0ac5578ed394769cb5d18b1581843cf7354045255afd0c71bc63aa52b159db24374c57c87b3b43dab522255354945052b2b98e05f2badc9ab1ea305548a918a81c645685bd050b05728c9102ed49424e765786f4ad6edd8aa84458416a72b4290523315408a09051bb15a9cad422c69ad4c4fd7445894c0495ab4c9a98a0c052baea144a69ea913e95c9e9228323484e51931581864d443d93e87be442a4b011524f89564c5676b5)
(br 41
(k 7 5 12 0xfd9aa74c5648996ea2424cf23798a951154ca84a915e379034687d6e8e527542b111a2359251c3e4df030ce3e434a0422b032ba1496351ca7e9198a872c0c8f3110346b152a3f515096851059593e3e50a4ac7ec064e4049f8aa4c4062a465cb033e849d3749cac4082fa4ce52d8934ea2d42b5)
(k 8 5 11 0x7291b0f1cac91fa4686921f2b1033ca756a464ed13b1564a541267f1fa8513a7b5a89d64ab42bdda12afd468fd13a13f357eab592e908d34842b748d3d84ee02dd5b843c731e60a8558903115949357ca1427e6e9322b3113e1ca7b81a756a7d04fab51a485920f73522ac95a90143c4289f4ead426b5ba990545487cd53ec957845ad424ef95a9016492719315348ee76455191164ec9146c8e06c508a24d3a16a49a760610ab76390f40c2d4c91247ca761e4166f2b3d8b52a437b1c6296a5b1ca8a91522a5d5aa7516a1))))))
(br 87
(br 53
(k 8 5 12 0x374ed2aef912956a63531da3e5ba3b69f3b16a6e89f091a2b76a637493be456992ed9d97c52592142e915348c144aa06129a9c155a64bb4d23144ae83272623f52264d4c789923258f3b7c91c6483262add948dd3260a3268214193c14e91424155a64bb4d2257412af3116a254996e90518edd48d144c55a648c9414dd95d4c63a4f3b7c864ab44852a6ccb49da4e13345464f6dd0ad4a856915baed05ea45ba0fd63b750a22d0108524b756a2d4f14abe7366f032512857e98a948990f7050b5a98254df532a7475b932f907b788952ba44bf5f33b6e953574869bb3910215ac722a14459634a87b6eceddb0f0ada2864bb66232503a088295b5319281849a44ad326a6ed348f10c998bb53f23)
(k 8 5 13 0x62a625089aa149ab1592f91275085bbc45056f275a878a7725949253f6461225343ed06565653f2782b64404fa28532455622b4a1122a522ab18282c4774712b5fea735049d5d473ec04917c8b1918b14dcfd16f299d83b12232491a96aa41543411015b8a124592f910145ac64edd11651df229f411ba50be4374b616d161e4dd9cd4c54e0a6eab49f0916eb26e63249f24f5b918abcd454d0afd142c518f3b87bb44c84aa74de5088531592324a112a9aaf65228493ad427d6b2916a2f6032309f13e9593c15b2202b1112c90429bcaa116f91327c86f58c04fb3b13217a997c899132f90deb180d15ba0fe9909945cec24d12c90ca64a7dda53))
(br 82
(br 157
(k 8 5 12 0x369b20e256b9dda78c950121a2f523808bd78b74808a93c4ad27c262c9868c974c55ce0c545ba6233705bb746293f25788235ba929ac1635596b96024944f8c98aba42d68a15c5ec3de2dd948e50c548c0c4a8b748872adc86b151741129488b718a912530f2f81acde914ad4c56a1e868ad4a8ad92a341c57a4342f6ab298792956b75db0720227c468739bc35ce0693591a548a988a6f0d039348b28682ca342ca14d60732c8ec4491a37878c5d0a6b54c05ca22f0d25307111223356284ec45ca4a4e70fa78a7e2a711110a988d85351dcdc4d53f25748a92e6c920e24eb6a0e6b038d55e2838ee03291393261a91c0dbabf)
(br 147
(br 95
(k 7 5 10 0x45474c5d051298a9d220b416edcc2529f405de20341355bb2d202405de324a0c05056ec0c9b9152064fc16324e5056e8f14d4dd86b9c247412572d6eadc1a6820d696b55e274a0a1e25060a2f49d1e274d6e2e91137b9a865cc55869738aa7dcf25)
(k 8 5 13 0x1cf0513f0d404568712c606dd1ba8b20a1ba40d826f7689f0e22c5126c8aca76731773c946c8f182882ab416e2e0b705a0bc48c871788f1609bc22abd4a9033048c905a0af64a9776cac8a8232599584fad5e2d9829158881dc5439c9427c43552c98aa2dcf3726a51425523414b42557a2dc4789537af5222153ef116e42a35da48cb1101272a2c6647032024586ba0af5ba3044adc45a96e3b4bf2312a6eca451602a182d97c9bc9657056cc1c8a9158084062abd8c901202c596881b14809194a422e69809be2a9aaf5e24545ea5b015a858b648cc0dba25cc13144056a365e317929031bab11019190188ad516ef))
(k 8 5 13 0xed484c91b2182e77693978c9473a06dd2326c9da45c81b05e23b4768e55a9e36d378c91929312f034acac639638a9193a47293eb50e964a9e8b88cdc649b23a43652a0b735c848195a4e9b3192fb96462dc9503b314be60c8c92a06206915bbc5db0714d3b5b23b6325a8d94a5e22144dd3eb50b529e978bcb62a1e32913294a5c7685b9cdcb238183e84e9f5cab588bbc72a1a1f47f8a83a48ab955b4962e0e58ad4dde6b428e53bc728e53bea74f48e5a3244eb9517078bbdcb2981937206dd26e435bb511d3251ba2562b63739373a43490a4dd3eef11572adc45d3774c3e22bf)))
(br 95
(k 8 5 13 0xa9cd48cb9c4b53239d92e924a32450d7dd277895d1cb225ab1bbe6af925a455d2234e98bb14948d218b4122b172ab258089528b152b2b5c95f2454a3a2b257389d9f2954d47cc95b2bd09d459357485eaddb22741a57a46c944690150d32d924ae98b846cb417b41b1bbc1bd2a0e74128747928a0bbe6ad97cbf44c8fd4051a4944ab242f53545c55ce0da992048d08f5e9023f51a5511ea382ad15921754d40a54a3c9414177d8db283cd5f2dd1428c849dc4a6943286832b1f250d4e0e1c45baf5e23c46d2f48d1431174736c65ce39ca2a8ef9206c91b21b5ce81103232e736a35bb05105348a10d2c592844c15ce2866f455170a9d14b1cd62af92924582f683637cbf5de2844e87d25650a768b15748f910afd0bd7cc144cc55ba4ec4957a9d9ac468d2c512362cde02d5)
(br 119
(k 7 5 10 0x971da9913592ab4366321aa6f50b0496a3245c264c5a0c8e020979f5ab156e8c54d4dd45e4a45529115789bb4326e455e254dba8f7c86b19c175aa0bad51d89bc552e6322a455aa931153186b4b9f42a87c954929493e62b63359bd42bd)
(k 8 5 13 0x192c50ed7390336476b9d02c11426c9051da829c5ce3e5036e8ed1fb4924a5924a82905495da6f08ad1ce241592dd8c8dd22f6380828a713787178c143c606125acc1492a7a9cc5c58c950f28c9c60b41b99414e4a6c648cbe49c9f28cc952eed9583e4f278c1429a637cb749a89f6c9738ab9e6ebd09abf5824d58a1f2fd1f248de2bd2562046f2358250d250717ca3d7b056c8414fa49424cad42b7142c114281827eb72d9ab145686cc15823e50526a8cd6c3e476284c62b6f906938a2cde1172991a54a0943255ea3c40d5a4d46cc158212a6f49421438a5652123389beb6f124aa15e9adda24612410b0540a34de4d4a09420e26fa1bb4ae4648cbb422e863b4a12bd0492992f947af5bb07)))))))))
(br 115
(br 95
(br 112
(br 138
(br 137
(k 6 5 9 0x464f945d1c51d169db942be4b4f9417c9354edca4ed379cde41275d14ac9a09411ca6ad4c72a166a4e44b54ae51cac99dcc43e8bd4887d24dca2f592a1)
(k 8 5 13 0x13b4453927635491afa9da9506e914aa98a5b687d4a84cabac96ecc45e93b9c8a172c94918dd9c8b5136a506d52a0dd2192a5252951354ed92dd988a2af44d523b6936a507713e6b52a0c649ca324534989b30a544c86b214992559228a24ec73548b763211972d5c4d841abc256f69b91840a6e8b471ca9c9294e4e2a6cee4b672229c92d27323359393e94254c4cb54b52462466da883ecd6faa574842a64a514ae526ac917a3e54a51e4e20472a6c5292327919ac9a89f4a9274f4516ce9e9644aa3c7d529863222ea508ba3a44528f5488a172a6ca3c9e4a06b254fa9f052d0536e50855282967b173682e913274a8af4d5bac998d6c0daa528239ce427735b18f6910734ed4ae53b826e72a511e4287aa3d4ac905b9d8c90b681198f68924d8e24e4c6772d2f416ae9b18833d9f42bf2729a4c52852ba49a3ea253f37))
(k 8 5 13 0x9cc941dc851221dce73526b2d26b396e896a535f2727d25a64a723e8a9324549f66aa50914993b4dc936389d8bd94ce4fadd7a8dd24ab57cc4c3d8c90a122d1a234a13ece45a99219232446cf4c27b9ca95ea4b42d54a2245aa95d34714a184a13dce5ab1116e529191bb414295226a7714330bd5190ee50ca1c864a8cd1d220fb630adcdd52929218ca94244c2f924e42a253f051521aeb6918f5226226598ca96ba4e459cf67344e9a2922563226e867b00fe8b4eeba7b98c4e520a99da9439a4d059e8770da3253598a142a51626e7d50c44b793598c9512e5))
(br 82
(br 138
(k 8 5 14 0x3a4c906186cd4a6a0a4d49ca7b5b21b3764841a7441a4a6b0d64720a5e9c5231910d1931fa984f633050718caf53e0dac94362e1f4153352553f1f5b851e8b1912b1f08693abd4fcddf24347ca4451df29f0f927ac1adc5e4b270c9132b78884cc466e136b3adc5b89b4cc4672f50b79a85b9f6ba4942a50664cd61a32464c453226cb193693924324fe9ad4464a54a0c962f31192576623e88328e9b13244adc4e4fea986844ade6a4e49cdbc9289b868fabd7cc4c4f531b695f2835526e4a0db312aa2765a2dca99889b7cc3471262950d64dc96ce26a71096a90de9b2622a5ca40d927f9b88928e729fc26cde1fdcb3116f9c89ccd5ca7d8982a53e27477373d45bc9646514e91c495137251d22a49b308ff371122555227c9b13e4da56c71f061548712a4894fc4cf73b)
(br 137
(k 7 5 12 0xfa8310348a4c4ca4a9d09b2dc4eaf65a5364af113212d0618f394d84ca0c27d4d28932895b89954c3422519928915b90d21b252889cbd49cc357b350f52244353f4722c44a39ca4e4a694d8194116cef0d0c9152779893751e9af14485ba7c2da44c23c4a9272868717881fbc434c35129f3dcec2d426e1af14483bb74c227cf62729d07778c35320913093b0d07748c957af9)
(br 157
(k 8 5 12 0x4e53b25030cc5f2748f94e43b8e94196f11b6735a464a1f3311d32524a495f272cde47030ee7284fd0c9bd55ea1135592861122f10b4bc6ab2513e374b2224fb371ba2a58e225ca4f53f1f3dc144d83b13ea93b89d1e2892be9bd04c93f87ca34469e29f0aa2142149bb7d0e823257ab9282648649f28d48b74d6062851bc3686b44adc2069d48a3451de22875f20737a09d27f06da89373a67a44aa5061e2324fe6e9344d9e22dcd2324fe890ee4f8896489f928a9152c96e984f70d)
(br 147
(k 7 5 11 0x505bb1923e17b1f7886b1529f28681a463305041a6e918c85ecde6a27a56686838bc343d6221e244a7c9186889b1adc47d7a141b8a7c4f96d48c660a4e5056e8489849d02dd12912864ca7506234779bdc41ad32274b98b9b61af90a6c143c474a761aa39150624d0d2320d69382a730317156512275d29cc5d224d4d52be0c26b38a4d3f25)
(k 8 5 10 0x4350324a2f6332316e5061a9cd8c6388522e9d4190572a6c3a50a60841c0cdd1ba9ac3592414e91f32538886d3481c14505ba1b61ac90c29c841b245ea745ea0a7181a4632af0b70fea6cde6a2442dcc29f133309514884cd3e61aac860a2349a8c99e8c954c5c992724e4c24e47b9eade22f51ca3d62227cf63755e0f19aa249c8e51370d44c446e9ca4f478cd61a3244dce4e588d34a20d6122dd8cabc81a6d323d490ce4b1b9486a7a9a8f5a8b24869f24a8f5928893e6c68d1723a486d447b39aa4868fe1068972a6e2f31)))))
(br 122
(k 8 5 13 0xaf8619ba9c192a953c5d2307f15335308a92649eca6222a4136a9b3ca44da6646394324c29f0c2850b588aa22d4c35d21a5a848c357a45c9b4cbc4435221230d5e84dd7d333919232489ca4ca11ae521ac93f85aa7cc90e64e6768d30aa69a7b05bce5aa2733b2066a2dc54a4f1709d9ca66220950f73d2ea7c9182b041936f9c8a916f9d97b399a87b18e1ecfa830852a51ae511a5487b49b2652304a909aaa6a29182b74256264e8e56e826cfa7b13e5d8889d2774d13a9f28a26e2212d5b9f69b394c9371552de9b492aa48c2dece7b9dca42656e9f24613f3b48cb3a535f5bce57a254990735b8bd24e4f230950d6b72a6ce2666289ca42f64e2a423d7a50c9cdb1724e27cf616e8131d23152dd0e2418d67b48ced9315)
(br 137
(br 94
(k 7 5 11 0x1367d1223247d9ec34326063e9390779ab64c986b744886c93a27533271b24ece4652d61a2750d21ad92b7391398f8914ea7e4af926a5b9920de8b4ec5b9367b0f98f94325139ad89b232a136a752315)
(br 114
(k 7 5 10 0x4c43da844553a22a8b50cd442a2a27c8592a234d0854685127c44a35aa45446a259223446936d5324f73b1255c8c1488912769b09b13691a69bb5f988c1147499ab153e83f8919aa3293036a2d22c90a96ea4a8d218116c9a691a9113613e899d919234a9459f4f729)
(k 8 5 12 0x8d27c990a98689d7c8f95cad44f9922768a0fa4fb06524d4649333d1324f89b4e5225aa24061b5ce44ca725acf4f61722150348ce5134d868264fb3926220622e626da6adc4ec9da2e729b78b54488512751a0932dd122de76b96a83d922a2ce4d51365b92281953414c89d02de72899db5407b9cced2335649291221eca218e7d94a3427506495222a67d94a64a6a8a4aa6a98b263211a9d24a1f48d24d3b392b69cb240ca9d4689a93a8d9d88d27226db3254ca45f2dd13a1f4916e89d3765207b30ad42c73543412b4d288aa7d4fa75f216e9f1261f4915ba6b4d1399a96e4f845a44afa7cf73b1362856e2727d6eca5aa06ac36769b18e1ec4ea0e724f9f44d9ba0ab194ea45320e2dd0a12aa7423e4c61ab76a9194e88b1533b6ea459315)))
(br 92
(k 7 5 12 0xbd0bd7c9ca137291f2bd8c82f498a6683191261274564be5bb0313d6ac445b992355321aa91938b50998b89942b542259210a45d368132450676b76a9b66213942a64bd4c4245021ac6f5e8832dd32112b764cedba1845e93e4ca745e89924c9f4ec94b57cc346e9374a5f254cb717aa39265b877183637ca448f9aa4f5824dc890e2937ca7e4e27c5ed545b9362d5f30d1021dec631e8e2dd0672b767705)
(br 87
(k 8 5 11 0x1453a8108bbe53a22e1ad278cc54a09f210a9b868a72631913b278a94318f6382b753213a990a721a29e2add4c8dd3da6daa2730324e1847b7c893be62a40d2728e93c1423e8a93c54e3251ba1ec1bd16dd4dc341028b8a90a0e26d1bb3981840cde9d0f91f29d456b66b93c657a9122e14d7cd16322643e49aced4e27868123157cc649b84c9fcf70d5e89d09ed15318a853a661a7f6a91513a21a8c93a6f48c9c23e2a282851294e9322cebd48c56320bd1ecaa9107f8aa661b450d63d88522a216527f4ccc5bac9)
(k 8 5 13 0x47d2a4e54747cd992be4225d2d52b691917498554091f2528fc65920fa3e4b3190aa1548ae947d32264a3c95aa5049a90d192b635a4a3263ef95ec543551226a5514d92b54bd8a88d2f409d1a837cc348a91a58c9a17af99b844bc4b1be52a47c4fd3446b0450e8ef992841be61a08146b045ec563305282275924948c93ac97c93708d2f4aa5364af90bdb1cd61a10d37b2435af427682998a81ae326aa04b1a341ae8e9982b748684ea346ac8e0608ac35ba991ba74a35060f99cb744c9e45b97a4cc548fa33051ba918bd232dd1126eb5673030f94564a4553950e1b1748915354265ba0a786c55aa9121a7c93b45c14f174093b8aa65ab391156a91a4448ab548d9490d204435128d8bb96629b)))))))
(br 87
(br 137
(br 61
(k 8 5 15 0xc9afc0c18e4a7c8912c29fa08b513ea3c6481d0e522442f4891f45697a1f56a71a3a7e6b7f0a1cd5aa488245bb391229aa14293356ac5592244fa13b0d3d494b549d97a1f448c9486ad4f5b08890f25a9c66a6105aa74e3150fa3f4f86ec645e8d5232bd1bab4888dd8cb26076714a2746eca592294568a2c93882844f9f4dd14235b546f675ba0c165394d48b8782aaf48b568b501555a598ac642a856ce41fc55173564a9c07d31a446e11129b2981b556a59c1e26f81ab46a8c221ad52ba457a9b)
(br 173
(k 8 5 12 0x990465f2512668e08b8aa7c182e94faf66b7f28e889152442eb5f8a944233396ea2a2953ebd9ad9ca716e13f0d13e7f13221496ba57b192ea29442c65155ecd6fe444488d588cc452adb2d19223339a68a54549ca2a9f5ecd6ce4c4326232d1933515a64c545b9352dc98dc539b3d35065bc8a8f9b78b66f53d4c57e1e6485e864b750a5462b41076a7e4e2d4c998a72f90ed3e52a409255ecd6fe064d36622de72f918221593111f21f3154a88c8812f62ac1488dd64cd6ce4e5410a10c26f368b9092d1d3537af5ba914d8c11daf9182305329104ec56322729d05f159ab254e63)
(k 8 5 12 0x5108a8be6a7f0fa638c923adca3947166ce093473e8f913aa693728683154c94726b152723e94792be57a6f0ed488a12446a9da85648850c9a6ad44d8913e92a193331e33142bb4a3c9410a9d648a72469b357c9351f49160824ec9afd044dd8e2a63242a283254b11968c1183410e2e99a8458c95bcd42b66af98a8b7ce45b893a9452b248e1159aa2ece51a683a47d7a9ba71182589fc3248145ade521bac9294529fc1ba8ab248e1166491eae326ceb79d8c92442549115a5a9c66a126ad8cd4c2b57a0f99c8ad4ee2b3564a2d4e17aad14e51df23641f5b2bd6e98c5b8d51328517b151aa3e57b3948822cdebd56ced3627)))
(br 155
(br 77
(k 6 5 10 0x8a8b92c4da3db545c8f61bcd94c85c4c2dd24e1f5f3052723c5f23553b150da7aa2c5c8fa4e4f928a70c543da74df035ea445c8a4c0cc73d891915434de8b0fe3d892c8c91c647894ef937c0d7aad)
(k 8 5 14 0x9d1162da94206455027f5e8709844595c329827f52ab424e9ead5ea0a54eaf42d5162757a2746d09d32b74c75b8694517a4e9449aa76dd1318c840944c2c710d1bb31ad856d0a63638ec14ab14d4dd3f8e2544bd1c458b74c68b8ab24445aa14b192333115a4fc9e2a0a54585154a6ad046ac54967f1f28a8a2c563251a691522a869ee763043e9c47aac4a51826a9127b828224a17ac44478a17cc144e4f54e89d4f85889d9ed3ae96a83890336912a51422772d74a75931570a0c28a22eb2bd568dd1ea505bb156485e89dc3511649ec8290d6493b819c6861ba5ece4829055eab48a95a4546f5e849d0448d35bac912a5062a4c856992dda6cc6320f51cc3dbc44ec444c6b7156498c325ba9da2e6aa7))
(br 161
(k 8 5 14 0x78c3c4357221a9143d6e3d422f252e5da914c8d543d620b55ea2ef510f7ac46466d081cc6fe1ac9915a57206b724a8790f28af487ad6ce7b1390963da450f76a0a4161a0f6c77a8b5588c74ca244156e40d6241481af55a0af0302bc358e99127038dc672a2d9e1a0c27698c7d2326f81af5222462466abd03dbb532c787b747a889869034147f10ae121ac949815c4b3250a4350f5aa246489c8b53298e1edd588f51058c90f7ab041f5da1c5b26489a9ea7f8787958b757a31d530af6f139708711926b2b84e4e30d2722d6b32525870ce4331ad8f0f52a3c829d254464d044890f24536dd868c92332320a2f4d59c8e6c12061625ec3d058c8bd06387942b121e9926a81b261adda2821f25588914cb74ad2225052d126dd86b543188cb7532445aac11aa45cb187ad440dba2b66a244f16a8224fef15ab2662a7)
(k 7 5 9 0x22a50487a2f234dc94505361924e5bb539ac344559221a8ab269a272455934d4c88acd4819398ab240def942c3d7b1922e495363066a43cc13d8d51aa9b22e5ac3d621ab170de25add8ca453222ab53548ab7448831ad5e33525e4b5231964cc45897a17ac98a8f120c2262ac98b89921abd20c43532914d8c922464c466af5))))
(br 99
(br 137
(k 8 5 12 0x1c40ae9156a3421592b70991cab1319dc2456e2b51a244e54ca6c46821572c95b8ee3f070ae53a354f56083e94a2e4b73287aae523672862b45ba94919ac7c3d56e305d248986722b41f56e16e7d8fd262a03ec55c2d54dc27254ae4549f27d949412628aa24f970dfd069f1f24d5295682e4cab724a996e90d13a91385aa3045b9833b7a88fbd4e126c4d9c2775290d2324d9c2e91295c92956a448687738522a50b174d74c2434a0a762dcbbced13310ad48b74515354e8a2a45baf90d609b4cc3682a54286e90d3d51a3d50d6a9624b1dc52a6d530f)
(k 8 5 11 0xb114a7087e611c21f2e125854bd676434f5162e120a7a8f97092c708b91f3054544f3b4f8e10851eaa96ec14548e18aced1f3717232437552f52951e11aa9152b90daa5132454a9529dc6088d16eb916f6b1f2234b736c367214ab78a9ac2dd823e41f50b0507e2b4dd86d0d4a122a910f54a94ee7b9dc7c1f48ab94284c6915b8912b51a454911cab94c94117214aa93dcec2248a2e5ea5287715a574283b433b74aea5549872b4a917d0e1e3a41dd3a368309c33725a951e9b))
(br 143
(br 77
(k 6 5 11 0x3c5aa8917a2062a284f62548a9e2d528512912628ab945e1f4a0c3c9d8b12052ee508e204c24ba44de63052946761eabd2620c24d8aa94184da9127289c3eb68b)
(k 8 5 12 0x3e5155ea7c13e979092112eb528299868c1252b57cc3c30499878455e3136493532472c95420fc4b8f70f10a8a9132771578b2412d2ee54a89f3984fce4608996e89f3dc3c949294cb94faf50951fa2a454a09419dc3c4ab95161c48ac9c9cc4c44c7e6c9414143564b3b78a244643f9994126b274ecd578a553ea50e51f92d324e52893b1da4e69a3d622c9318e50fb4d1f282cb444926414f2ed4f8ed3544c50ae51e225d0d72944768856e91109736c35aa12e3760b3b7298c7289d97193c147292778bb52a4344a8fd4a27693a54892669887d29676e520a44692c16aa7e82097a289786b247c8fa24aed435053ca7d7ab91822f4962a49ec54afa761b553310899abc59215294932e53986490f429fc3c9e2265ca635c812cda6f0817aa2d22a7))
(k 8 5 14 0x43c9488a92d161da21a4b6ad74225aa3e4f560ce4949394a57a112a5b6bc452876da49acb52a4a4529322f5ab393ec542f417bb515b08253153ecd43f6a8952d4ed112f54545cb55921da5ea5c3d702c11724952db0bc426a51528bd2772d4d52b15b8d7c3e89ccb5c2788d52661a1f5291edda1c2a51f24c83cb55c21ecd5949f62a2a426a64a524b32bb405e6b328f6d514a25a3f869293ec56be834f8ad9f44c5e294a6c6e86f35aa64ecf50a53d47a7d0a51da899d83ecedea83262186ae6f4591e1f130c944c7a9aa1d9ca1e23cc3592b93f89b136f5978dd2f4adc34f51824d5f217af986876b04f91f30daf8f53e4d71316a5ea2e1ea7)))))
(br 107
(br 79
(br 130
(br 145
(k 7 5 13 0x5aac4768b17ab245786b5c96a305359d83ec06a3270ba50dda2e48aac4b53ec645a89512aed648c9405372bb3b1b3519387d0832e4faed8c9542e65a5688949c4b57f3b7a9514947a8f425e92ad24e1edb27d589351b31923351495da711325a9b220c64a547d0897a869928a50511a48695192891b9ec324968be89839359b995e25262a2647a9f496b24495e2ed48b1442a4a215ea445da8d)
(br 157
(k 8 5 13 0x1c2b11fc1aac59bbc4a08c92fd222c470afd0a1aa3d50ac978a242d4a6b995741872cd493a357e24e71588b509548c9c7ea5a8525a2d61a56bc5930710d44ade4464e1e4f578b042350d48848b8450dc2bf308717883ba143e324e117f6f1434181fe6e83a6883112bf83a143f907554d6f1ab893afcb910a48b267aa50f529b1f216b21fcc51eb698880aa5b32a241828d7898502052a44d61a4c224512bf0ad1843fa04d2b514ab970911295532a683c3472ab5622d45295a62b843586b4a841ad4ad3488552cf4358aad51614de5a869729164a5c3e8174d2c9629374f42e5067d41dc215ab10b941a0ee172864c7e6a18ad51629ab969315)
(br 151
(k 8 5 10 0xfd15a8b1c2939194ae2aaf3c45c96349062c55aa2b43855b710b117915324bf633d8b90b944d342c63244573153044688f58a94c73718a14a2c69a8517315708f118a58a240e28564a94c17a8121b9d354a85163158c8f140486a94c10c18cd042c6331593a0ca98c9448ad588fd18ac96a8389cab115ac529860c647e98263119446c64f480d35497ab16fa232add246494b1f29a30521ad8b53045abc41ed92c5b1bd6a297)
(k 8 5 14 0x4488918a52912f1579b25be874d222c116ab1a5a889631122fb855f150e15a8955c8a4d462a2bcd95286515f15459151b23ba942255e8b1989ac1c8acdc3c5128ad24485dad914a294c1578ca222e18ad0c9641c1858b370c5579b3433da0c4298a11ae56a92d4449aa928570afc5887b4087b2b4348c2b52c50a0964694992b865a88a5c5fe862ae94dfe0e1823c4ff291622e4f5a6864a154b2d20e6098fa28c15c68327b983d58aa541c254f6731ea2965b271494660e2227b44a142648d31582223273c470a9a8544b541cc62c9dea7e852cb42955134b15e24f5070e13da250ac95f8ad44429a1a95cb42c66a2c6321f4913558b1f0912c66a53495c1d0a21b35888955253529b3d8f9491c25ac845a90ac9090db4936f202a48a4b16b31f96df483935b7935488c94365a204c98fd452f53))))
(br 112
(br 140
(k 7 5 10 0x2bcbf2224b458c9c4b496854192d1d3115fa949a95a41d0a5365a16ae988a5c4195d12f77968b3a7438a95631073757c543150a4b45c87b5ac46623b60e4b4e525b270b15aa154a4c485222e520e2945a94d429ee22c55f8e516a1edcb111ca2458a122c5069534fab5249732d4bd4c7292d396222e74d07b41d5e2a0d6a51725356b150851ad4a1df578aa0d172f)
(br 150
(br 75
(k 7 5 11 0x48415b139abf452c043155a18a5a924f63549e88d35ad5d3110ad1063bad4892c6869291508d5aca60347101a49153266e4542957301a8cbc1ad7e064a16a31510a7d629375a95a07b4566f31495aa29480d040d27d41c55733b)
(k 8 5 14 0x832b47e98a2029d0f6adcdd0a5ca24888f59dcc48089d8f6857aa9414ab99d93b0f638a9444b143d9729d9b8c5152a514d9d93ba18c75ca750715113325119d9112021f62220daa853d82d90a938853253754c04184f7115293d10a2c53b3b13a3ecdc1c54a0fb3d97824a9a05a7b10ece7915174992850e2a50b13c8d526a7b30a748887b5291122729b39139a9f676838aad49e98a069218e6c518a5acc4f603d992857ecd43d957729aa0d53da1442cc58b1144830c0418444a14f711528749ab115341dc6121602a54568e0449ee2313404898858091140512192324b640512853dd3435442b148d88cc46a89ad0c49ebb730d7675289a9936f085326a24de9b732f8c9192214a6b56876f3dc5676bf))
(k 8 5 13 0xfea50977e93542d244541e62a9d0f21c53afd41abc13afd989130a972c049ec554b3b083ad62a629154047ea2b3b2021129d7e9434f44eb162a83578ed404a885266aa6a0c9afd1063155e4c6771542b2420e851fa448fd42d1e9244c2151b0113d3ec5676bf1155789eba42fc56223f4535fa3d62a1eafd0fa1fac97ac556b519790126afd3d46ac442be022a622a51512744ead5fa214c9809570c5b78c54b9ee234d1ca034b16dee58887b275fb310f2528f51d27b3e8749ec578af2861a6f64ba889d07b2f9f54a2e5035d1517e834d44fa1a434a227d54cd56a2945a94a8309a8fe835abf4214be9d64c567737)))
(br 118
(k 8 5 13 0x3c43262b2925e4bd8a25eaf28e1f552b97892f649271fc54b1ca998e0be9d22b2d64ae6522e4838853d8429ee23193c5328307f1c69a3c55a0922fa143f4faa909ca825f96a32728299c5526325611341994a3a5e7b588910cab18ca658a1cb194a47e94d266332f49452c443f62244488d34f214b194ce8e1fb1f2335197cb5729712d64892ae4e225cc954864b141eb354b50a2e32d4bac464abc4a9b22a52796ae4c62e422592af12e7b18a6b4c854ae43152f4d054b152e630f6468a92e52e9988863992a915e465e26308ca0d723d51964ca62b23)
(br 106
(k 8 5 13 0x2e4b51932712e5ca7629a9eb040fa42ce69ac5788c512f2764c04a691f5c8a94dc93b0447d72975a88964bf44b8f1448b532457a4ef1a683258a4dd52f19dc542d52d7482bdde832fde2324398a514b1f4bd049794a4f64ef1808295359d8910fe8357bc44d6261d33ba1cb62b2925a12e5cad65e1522a53727b310ad27a7d9bc55d2b512a4c456c54833f8a54684f506a97ab240e55166e25c7f6911235cc51a2158abf9d8a91927aafc778efb48ef8acb6531110a2d55e13a997a8bf13b2917e5a85aced0b3d9389913339133251594282cbc4fb4d6281073b5fa151a07ad264e0a574cf5538f0b5938c1778f5106ef54ca6222a5010b54283cbc55e96bbc41927808a9928a4aa493c06e60c653152839b8c55fcec0912dd9dde13a9192ca62b23)
(k 7 5 12 0x24e9dcb45358b0114d5293b1512d1c62ae92522245aca51a10b4d0b5a4ca44498a9901cd3294cd6ae5f4ee5a4f42a676a18c53dcb6022152d1633b10aa913ba1ca42c44a562719389ca1448891429358a54d362af52629489dad61a0fea52532d2b62a153294bc9785d2728d5fcec548536d2b529afd14d628794f4fd31e93159dcdc272c5429435a89dc5441aa67a28a8546c8deb11)))))
(br 151
(br 100
(k 7 5 11 0x2aa5c47c8225462a14a2c14bead18a316764660ab12462150622b197e92362abc8296a3b535468514ec22d5e23e4d488919165f2568fabcd30562bc41072d2c66a2649192e48d2b21a8b78c158a12e997ebd41f9354ac45c5491a564588324a14be14208d0a1fa854e97d5a3d51114a112a52c89ba7aa52d48ca766a6115b52a622266e31e462330527491b1d068518e95c555ee1)
(k 8 5 12 0x97097a4cac2350a252b54bbd4d9105468992361e444af4190514d57c64f10829e4284cb1958832a9cef1dd329725a27aef4b91982c8d8aed0f2214ef10a779127921e8d58880c142fc644060a28632af03cc560a2731145543370589dd06236a21594b50b3925b1550c8c80880c8dde97628fd26ea50a4975ea8289b5284dc451b5d02bcdd5e2227929a492f8b12054920a96c66ba850809b5621f48340a5c9489b232772332b58c556ae1))
(br 119
(k 7 5 11 0x970c1808fc588853047f3704e47e444d76760911456872904bb06ce2c66e0c146c0457c3eee31440de2524a68779ed6d378093d1e2594d5eac11fa64419775883f09d1fabc24942972d64450a1fcdd8ae12868a92d287112428898490a5a50e2285878384994bce58aed)
(br 95
(k 8 5 13 0xb39ac968af9498431d8a990b21858e8d0c76288531d1a2712242a6e23315255379e86159e5a2ce854c89c90196942b3a1462b1d1a5710a63896a22c54c9371894dd119c8722028544846a14c35b15d11a72ce449b39ac7f6b13d468708e182d4d0a27aa512d42a34c2025b6713b850b53628c7b5b24a8ace44415d0af5309370aa085969dcc3677090129b154dc8084cd9caef5629250ae8b570cf622216036709eb8623370991ea80ceece9b95ed6d5)
(k 8 5 13 0x14331c25dea7883a50ab525a88b1d1ad51114692558bb478a0216a4c8e257a1842bc4f59ab2420b07a989d98498a4aa49499da1562354a49361f8be26cee1dca10fd2e20d4912ac942d756ae10a198e5a6c80c72d5295a7113b416064b483a14c6c50859a885091368fc50c158af56491520a4d53a1a53515a5948818c49a6c050ac5202a18ee18e6e9b28620ca14d90129240e6f0562bd5aa26c58a0c4550a20d438cb24648be92a224b452bc60ac57684eb5411241a15da26daa7922a448818fc52c65061154295c4891142b5542c51062269a1cca120e5a2848376863a254a2244881fa850a490be449154652250e6e576290356901106ed08363c553ac922a0fe0626a818778aa750226c772848313626ca2419150924d2ed342bab46aa9210341925932d42ad5c2af)))))
(br 95
(br 112
(br 79
(br 157
(br 138
(k 7 5 10 0xa50be2054a6b16ae92642696a3a53119297428929ac494d627235a96623db8cb4989ea2e60e55d41898f50b91e60e930e63e5267b4a9f42aec9a09ea141afa562609589b167a273432732d2be948f2859295132449572649f29aa549a9113dd9c12a7b64b166ebd)
(k 8 5 13 0xb516a1aca972a422026b3a6d2a51122266249454925448f53e4b22e52535d0c448891ccc54a226a50c942cc58a122809ac64b140d6a58088994141a947a873226a5649ee860c2692958b4d26cb42158a24aa98383cad4404f2e518a2a56a4c507315ca6911e4058a85a0852a0a5914a24b3983b144f5014954a0d3257c9293950518b25839ad220b54b623310b596be50774a344c61e223313e58a4f5aa25c62913311ca044cc4d2e596c441aab59abe6260d21ca93298911522250b0f112e59ac160e12c592731320e4b94c2c90725ca6214d2c5063d745492305a49ac1a4a9828548a9639312cd7498cb61e1ed2d9c985ea7d0f23161e808b53a44ce7b015284b6271125a2732d42c069a514a29375ac949ba4a496032d7c9294d44793962c960ebd))
(br 94
(k 8 5 12 0x3ead48ca7a1f2710ef672c9193ea441652e26f2d7c83ea5e7a7925224b074b8fd20291232a50a52cbe4e63f5010fa48a944b65280be426a5aca6a707939ac25c4b626738c9278bb144892989a6e44449e8ef996894bd474cdc24b277c8405f29152cb4de1fa730774891144cfa524a4cdd2a97222a541e6a612021dc3dc4d8a25a2725988ca447c043f5012c8fa610ee07388c4cf6c5a68c524b2925237c9e0e85085254e214c1ecf938d0cb22147924f074781ecb31908b8994cfa1f32d1359c9c49c8a685254488733d89ecb43d9f271a196489a6e7d308910b956e87414642968a24b41466c6730fa83935afc9cd6254968a09c592166323262e911112ca320a2710f67364a158b15)
(br 98
(k 8 5 12 0x3942d4e53ecd41a4fa0d2b58288d49e2ef513929a47ad445512e53e8733a51b110f61dc8d4b84ba3489729273d53946444e6a0fb0593a244060a2b3059387d89a5c8c92e5ac90a335389854dea349cc2965680c9e0b690fa0d27324a1a6572782d35220e99a91364a440e99adb5222030516b1126f359396d89d6d198acb49692d6491916e7b11225d2b1aa7ba69270c9466a7138acb66a2727b0ee44cae4c4d20fa6ac4c733dcb44ba362285)
(br 62
(k 8 5 13 0xb78cc142425f82a2414d9587383c860a1130772a4c126b57c8f91121acee0975acdd27357e8112a97ecd5ca232f957c428e50c295499cc4286b5449ba2ef949d8e0b4920a414a69374bad5f23f446526e53982d656fd1179ec164e1847ea2472ca6272d16a22e26355d20a94c66a359ce1e1ee721ec898a538a4c2a6268972c443d8296327b3087b4dd2624ca52627c8858c95f5ac9c20e524d6bf139692788c5482825c14f64c41ed5248cd496883d4e6a52496cc62f51878898a59acb44d65ab79c93526b0517c2466a7327327358a54dc34c1526f5)
(k 8 5 13 0x3d44a97e2ab5117999057a9151026b22ae988a944485498489a241dc898bcc42b93d6a8ef44c7ac55024989ec5512591223942ca44e6224a92464e6b528892a6399ec122399ee9a45cd51ea8cd0e2a590d58aba4428830d574a15138aad4466be418733d839502135adccd227310248c9cd64cc4a6275f2264668e4a51516f13af96410753ad82710747939ae86a526cb42a47cc9d1109a49972693c845dea8887c984a3c1d268f4a8b52542c9d234883a3d224a9848982f92283d1f166aa250afd0e642913215ca1a4c72274d9689144d2d7a8f524e87a3c3d64f438284b64ee9888d511f0523283844a3e0a06937ad5f244c73aba4c7c849be5d2214e6324a48829c6869393cb425ad574c468e06b2fcc4f904b25d264a5334c438a52977ad8c7a8f97e86b1f32b23cb48d5449f2e91eb3196c9e2e8d)))))
(br 73
(br 114
(br 138
(k 7 5 10 0x899b482a844e49a8988f3f92d8ca944f6721b4733ca54256864f5439181e4e7438b8648fea51921ccf2959d92b2724acf4464fb070fe25a734ee2e6da99ec9687d07757b192d122509b49695e9e0792ba6250c9450eaf079dd042d8ba1123fa94ae164dad5)
(k 8 5 15 0x14310196cacb08be3e93d509132267d529ec40646d505f4ee0e8991394a0295a340b39be872377a564e62e4b47d11e6d20e05944a94509fc82a54f76109dc1c5752cd6a61b488a9495c14445de90c8daa5350720e2843ca567afd4049184a9ec379b6936320283cee82244a1469cc5281c46259468f541cfa44c529c4829019690520a80d4cf641529406836136a5c89a82828953bc77d2488c66463249dc15192428ca0a9da34b1a7741838ef14d4a9ec98c4e522e425a8c9654a6b24a8f80864c8c95c147e90158e464049dc1e0a1df31226324f7712da489a65b5305b9690182b551285))
(br 72
(br 138
(k 8 5 14 0x12b1aa8b1ba22f5324a8bd44f624b396a9257c84ecf6c9bc9ac7c9376aa849b93b6e92d3747b959234ec6e93b3d4dd2bd4cf929ad50dd1239c9edeb793586d3f5d22717a0fabda08497c89d9ac31d934142880d34495f363285aa17b3d44c4ed1350d041264af92269b92544d379db56e2530be1679d9ac829c44acd6c96e905256dd1377e9056eb250a20a592a620b5336cf54a4ed171de1c5bb530d6d526ef913b6e9376a9f3670ef2dcdaa15ed141ad92a08a1d5e4655c7ccb463aaf235283bd434128a1c537a3be477a262c7236e83d9df6742d4d7b19)
(k 8 5 13 0x12d1f507232232a596c049b91938891ce496c064af925654d19908f9939190e6a146c149093b0fa80c8e72227390809aed22732db8a94a18854e6032320a528fa404575ec1ea631c9ca0a80d349cc1c92850ca68a4e54590a0a2726b80c8c80c5d1af517a2352e50c416a70728650ea72313526ae92dea76f4288d24abd06d135928539bf413b38a96a61f5023f4f94654503e68b013bcece6076465433bc96d9cd7232033b4293b1927b1faf9095d0dfb712c61ac89c94ae96c66de0c73ecec5e6462f3238cc1c918a2d9c7ac8cd70107128b0150d4af99cb741bb3b9c9297c8dd2147d2927ca860a26e770226933589d1c309ba163a4d364f2b7e9370a73929e09dd1672ddb39ae02d5))
(br 100
(k 8 5 13 0x11512b0510590863d9d138acec428a10e7434a8a1b1d4b2306e8dd829b64225480cb4a6a260f72396bd483a468c90196af4968bd5ba4650e0a17c89a033b1ea80c8c39c14f6dd428bd0dd3a4d641d7a348578be6b3da15fa41483942bd17a2028f36a9440513528732d8bd25b0112357b74d6850e64c448deb3929b5136888adc733ca5408e6b2857a0be6b42831d7935c05135281a96c730e6850fe6d4a9ee2b532424065a25280a15ba4042693791cd5fa10723d2a7913b6397a4a83591ec745d4a6d23246537478c744c39a546391719a18dd98a162b411216e8e922674cb5ea404dd1ba9e9238bbd5fa8d)
(k 8 5 13 0x2d449d6af90b57cbf45a9fa172d5828d559dba135b7bf493ad5f36b20a415aa26efd2430583893ad482839db65afd7c92125a7116afd105469296ad7482a15ba414d53e62b47096ad430c15f23e47c9c4a2c162b170710e27acb50a0a6775a879224959ec529375abe4919474ee6ed58a846bd48c84c965ba17a713d65a8510a2157a232855288523242af496a32a53d836a95f2375ab152321ab239e89ea9294b55ba28a7b12d2ca35eab51236a8996e9fa10a45c91bd53b36a6491a962a0ae812e43c88aa04796e92c53e764a5ea595ade4d63744a9e430bf43e4f230ad47e91525a5062a855e88c9b46ea32855288d256852828ca0f27119a086d175f3155a9651f01))))
(br 91
(br 98
(br 66
(k 7 5 11 0x809238a82fcd6325d202888b53963210193c8c95cc65a6919241c72a57193486d0da6b1155e8ed2b2bd0444e2a88877a4b154064622d118c8bd4d51103b39c8c398bd076739a8bd88c6420e321e4a7b25198a92b17a34b2626276bd80cb6a62765d2ae3b4ac32626449de959ce827b0f503cc06467b9c9419092b0bd3cce62a0b52b1a65ad5)
(k 8 5 13 0x2322329996a5c0f29996c9c98923b0c544d6322e9cc9096196a461332d09a1d9fc898887a97495cb4488f2bd9a95c5e8bd53e2a958bd1425d39d04a087aa465a448a12eb5450d2b4057af91ca3949a2949c93d64a45ea1745a91724682a443f9ccdb3d508c91de496be95a0248c30cd59315141808958719c9e4254719ab262a1e45948e32915e897123202979c96488a776112b899014469e572025092322b3548912732028a90128aef4ace7411128a87aa442d8fe799cb565a7b1f2465113e448b566a2248c8929b491a032db7a44e64048090196a4495ad64e69))
(br 68
(k 7 5 12 0x7b4441f6821c445203419688aa574182880c5622a512b45c80a631121e44e22226c909a97476575092b2273596d4c404d64c4a11d889a843254283d1e5615414543491a4e74142bf44ee2a2766b2b8c925622d9343a09254148aca480d040e70f40553490a2c0652a0cb46492d80cecf6dd25a3f487916223f52d0dd529ac591296ec043ea5a82a450a0f3351fa591137ec3c4b5153da8a34a4542d5)
(br 48
(k 8 5 13 0x2021f54b1108ba932b0b3015a89da0a5952a14429022c8326bf15a19153eaf49c9fa8c87ea54968917aa94388fd4a887c4502b513977a5632477c4444d9315a1af66a21e24592f50ae9b5ea4064644e33152620bac95cbf44094d48cd2459011eb154ecf6256b50f687bd49c8a58cc56864ae632d4285ac553103f95d2af522a22e0222d15a1af420e4e16c1f626294be7b948c915c419ec2e94564c544b6cf019da15bb53095a454a455015a8ef0fa9b3487926c488919596425a919489525a918ad0c2d65a44e2a7d5ebe41650a2941b5728b24644666958a51ecb285359150f59686b379312ea140b234ca50ab5419052720d2ef17a7ac4e1f351ea988fd3d61e82a143fa764557a0bd89ce5eadd3e88b20a910d434a6a205ba7d085878f96ecc52ad5)
(br 63
(k 8 5 14 0x2b6f512b10b01a69aa7ccb44b56a5ec643d9aa2f66a7cb744ad0a4084550af52224d57b190be4052e1027b529193d49d9ee2b2d0f6dda98bd7c8f50f58090145b75aa0fda9c1c3d88180b748a88580cec8cc44295aa1031543c3d8819ab76a6f5bc9ac7a84b39872ae4d21a473a0825e5a8aaf5f222c9cbd5aa7d1aa2a440a5d6a172e51caa93e840a544ab543693b969156ed4dea324958f5368d53e90f6eca46a92d9591917240cb5ca4b4dd64c550b310f98792d7a8f912d42c56323f662394255924c61ef58b8c94147ecc4f9135969537cc5656a1)
(br 66
(k 8 5 12 0x14d0dd948ef2c8ef285ca206029b29a5f0bd8bcec3d8649de7b88a321ec4d531b1bf6a21ba50cacbd2565e9a42b8a19d93b2f9ee52375194ac8ca46409ec53632536464ed23246692767b96d9e02174a78dd9895b2eb2477a4e80c8c72a025c94f9c8736492b2723759331b8cb448d924a65b198ad4c29ae58284d693077e883c3c32542fda8872c6652414dd1fb498093122f3b4042635b96b944c65a51676c98ad041ba5cbd4375fb2b268e53d5312630f9487913196a56e58a81656afd0f2dd13916b4991d9e02d5)
(k 7 5 11 0x1b4445aa1a5ca7d04bbf5ba9904bbf5aa20417e7a7d72a8494a561edea1116aa04368fa7aa5dcaa50e20d2a13d8a1354fa40450cae4eb50f23e8792ba56a087d284f626ae510621ef524ad4d2a906ec6464a7731a9881152b5132204b50a540b565a3ebbe222d4a9324102574cd4dea354a9cac77a0e26cdae532543151de399021016aa042e5028087d7cc5516324691f4649e52ebd))))))
(br 139
(br 61
(k 8 5 14 0x52cb44952da7ca40bdad95d3626363a7984a0a7ae518a252f52f6c64a69f0117a4ae5a2832550c46cad017e83ebe4a50fd6aa252222250a25ca1aa7e9254d4a530c3c48dfb01062a34f2e54b92110325202959430520a112fd11262a464b410a5308d5449ca3a45b95cb45064a0c2f51fa4d6427ad0c7e8e920cc22bd132587892a25ca496032342e04405fa405ea20b3d10f7acb4969213bd054a2c6404e59d891395426f15180a1442898c3deac70a13f90a7346aa44852546a7a9691140430c8c1864a2527196be57a50c91c05ca1114ac8cf962ce44b43ecd5224b5015a92d0fae50fa24b5b2ea45421c50516a828a92be833d0e21eb317288595cb54a1eafd25a355df3908596cac505fb014c8282f992859e8a711639192b259ca5691272a0c057b15)
(k 7 5 11 0x32415e2abd15e549319697a25b2522a944054a40464a8464cc62a7f0919390a1b442922bd30a6211191cf52d52850af42e496a95ca096a54192245096a44c25b8ab5456d39748e9254da1a46d4d9392cea927ad535a620a991ced110809ad22f552a342572d309253f4184e32d938a4d8c08d3886bb1ca57b251aa294e32d9c83e92a99047c965aa502868aa0c95222548f80af62af9))
(br 55
(k 8 5 11 0x3544c9649db945287ecf47ac55ba3e57314a7c853672f56ad9e029117a2f5f22830110a8124a24428d2602bd6a8dd1d24d8f54064ed546a2c6a93db19014543f48a862a417af92c6d58aa46be22a9112d4f6cf0193bbc216020dd579646b4881c65a91096b746b48abc4a896c9492c547348af5f218e1aec6910ef7a8955e9372f62339049cd68177c051a1de929ac4a91a2cf253a5234714a5e8bda28bd2562339046a4672122af20e7a22c830dd48879428834694715f4dbcce46935c05aa61)
(k 8 5 12 0x2f5151368515bb787721e2a901429a6ced515e5489b1aa7742a241de7657984b784e54980b56ce395014d95ec526e1cc62942afad8af4ec9da04d6192850c942a6464abca49439d95e610ef5793b2776f9ea0a15f5b80b15161ad370892b74918b39779cc4c5924c54a628c550877b150635abf1e3f049552c79b86aa531103f57c547a91520e91529114557a6104651a4ca16222767d15e496768b2770748b167211262a2c50cb2748fd45512c72c657d4d9215349455071ab250e6164449ce2215d4292592c572d7c2468a3989119245522c501ec050a1ea3d489ad5e1d353063abd9272d7c50d5c63c1c57cdc7a8729eb019e9fa6387313d9c9191bb3935abea6404956ad9e6657))))))
(br 106
(br 139
(br 122
(k 7 5 11 0x379823d9e43793d6094ab906b4c8999884c61e27b2380a64f625ab952a1494a1e40536203290d6b95b88d4fa5c28b558084cbf46b28a5f13a3f43c9829da498b554b53f270bea349d12946a44adaa23fc3c4b89762a7e4243d3121e4fa5e5ae924a1934996a6a2529aaf6d249496ccd350994eda54a495822872507ba4cb45b90664a0329a6a62f1)
(br 152
(k 8 5 11 0x969849d4e42569d96c9c4b93a0de9ca849192f2d48a6c4f95725a858789b2d89b27d3b1122a2151a4549dc867a44490a6e5a454ef15e1a5368309d96a2a91099294fe222a546b24de2352d1158888d42a953ee913a9a8c927ae94290d4a52e0fe894467212d77a062a45421a999ad290ff155ba157229c891124ec448685ca165b154db942152d4f92d5b9355345368642cec139a9d44df2d528611fcc5061314fb35272649bd5e276591cb2d1029d09d9689d9a440abd062249d48be536f1)
(k 8 5 14 0x3fce416e44ce6db0116e0369acc5a6d3d362720d369316029b92bc48a8f1348e53f93e4d64ae90c57ca2a22a92d0de21421f26148ce491c54486222960285a2abc4b896984be43d013592d2233920296c54de26c53964809013497c4447ea161e809ac2f488a04b29f2424fa024467258d418a9be8a4541b5024a4d32d115969bc92a0745121349154e45286941c050a4fcedcab912d7c89d2465c94b5580848cd7491f24e53530af4a49fa0a49adf2bd2864696a75225245293614315326932b0a58a94926d3b251495553b01788a51255289592ba3cb5f22932525b2b8aa447c93d2747ca9d2252b25d218b4d22b015b8fd1237caf4306aa5ea5a9d06ba4aaa5b9393258af125a4683ed258ae91257888aba6223146293992bc65aa5010cde6ba4ae53f27)))
(br 145
(br 122
(k 7 5 13 0xfd4e44a87b7e840a16730122221f117e849a7672bd0488db314292517c2fa74938189ea14214be9f87865093927246726f0de4e69a85b39ac428f6c580a641bd3a9e8b7419259c84ec849e93b39889272552180ca4326061330f988b990921809010ee81cec81b2449e0224a9125a49d3606999c890c0652dd09b9099227c2650ac587864a1441892937299c9be06e9)
(k 8 5 12 0x9bc0c7b1f264bf41866e149afcdd119ca1e3f53749bbc2dc4dcddba25245472ca4fa27cafa1d7c4fa9a1bc935ecdddeb906b10aa516e9b8090110a22ac74d9ec45addba1a434a073d26b371372574cec25a9915e5bb75f27489d4e4e521e728af26d3b2909da2a7a13ae54dba6222bc1cab996d348789f96a6424d7243d32dd7ecc47e9378084ec445e8997ea449e8a494a9d3585caa2bdaac04de0fb4910a96a64256022025909d359bdf2bd12659cd6b922262a953e04293a997e9635062a82a4494894a74d641452ca6ab010a580addba22a91115489bc6283168b1152a7dd327))
(br 91
(k 8 5 12 0x96c541eac5aa896ae4f59cd7c202405159cced4ae513e45498a0d36375720dd3ec4c9687d6eae4819469a22b2b374405bb27115959250fb15b1915374f1a6c4d7af91f2788a147c8fc0d220939e9748140c1f5261350140a5caf91f9dc548a90a5254117aa4d1e56dd5c848a9a25e7ac9375eb050aebe6d650ebe4cd11a7860d351189887c46622d30113626cfa8acc48189ee26d2a6a6225a6d1f62ab9728a9cc51517b4d0955e898cf59251d31a6c9c818c18095f142534d289898e52273b98a6cb1a2a44d03a68ef29b1396a95e249c45a765ec541f5129b12630449c54fa08b37c550ab91e2404b6059e77390d7212cc050aa56e8a6a141b49381a4425e0640e9b2d095244695e8da5283697a9122640cdaa5a6a62f10309f50664a0a12a52890a94b28580b75eb29)
(k 8 5 13 0x3d5271314543d692e9afb245297282b9440d4a1847cc0d22294429eac90e654d458997a82a45ba4b4448b24b50194a95ca8d0b26e84ca9486ae5922e452c4d0572831e76a5017b3948be5bb134691326412b8aa455f05172e57ed1c7a9019390f8987d24f0110152bd51a325272e472c4c4492a3d53a0c993a1ea5262f546ca48aaf6223d527828949e31325a3e57a44488b15d327a38224fa2243e8d7295289bbd41ac7aa574a348f9ea09d8fa95f216447d4b1174b16769f))))
(br 124
(br 82
(k 8 5 11 0x12634a344f8ff379d84453e8313f3793c344693b5e881ad51245d8a40d3b27281c8c930e28fa7d3b25252222a1c5c8fa7c195328ba4e4e0ee1b6aa38d0c4d90daac94378c94983253ac54fcde771504ea2eaf9291710193c44a284ed162eaf8a8a1c8d1709f4ead65a2574318b4126e48e872d2872509fa094392c4c4e8e227622315299287d1ac9d13ac5119a9cac8c8671ae4a918ad157aef0e64c4184e33b9c89b5a85725b01272969844dad49a87726e4cc0c1547196a444a9d37877a45312324e55e0b3290fe8caf6274712228a15e0691a1892a0b450e681863a07439ca751b3b4992d0b6bd12da99275ebc56edd)
(br 79
(k 7 5 11 0xd9133051323bd258b8d905d4d4be558684c9234b62eef8aa748b8a4c5c448ab056ca54868e247c550de8fbf52a5048086f38a4e0a47e4a3f47ed141ad331509548e871777af4252bdafc4c45e4e45d6a11645cfab512737a22950939aceebd7e849e2f4d0b212b553b86124e6b3eaf62ab9)
(k 8 5 14 0x364779234509d4a849db2af2e602137b1c547ea8a14335a75418ac9c82a0224b394b4c2dd1254eb65226f136244efa2896a2aef28aaf2aa3eae449db30112548e4e4549c8f14a9018a96b92c9dde9137c5c4356a8a886c9c81d149d0f67d4555e22aaac5d72254b9809130e67787393b6477b741ce4e14338d15bb0515e13a6f9396724e6f8bc5522930a4927154e8bd0555264e62c5d5e0c29113a275724ecfd071a2c1522936eb243c56a1ecbd2575717aabdac5ed7e264b44bcc4499153eaf5725344ccd441883264970511f82a4a3eaf448e0620a99282c551e563150d18a7ec8e629b07d6297a2f4488bd39c9dfa28f0d78c4db212e87af45e96ad91321f4404a2b56c90121a80c9d7a9b0613e87d4992578ae5bab7)))
(br 100
(br 110
(k 7 5 10 0x7a98f3b095abe8a455019dd4c41c45d0cfd7aa624dd3b4c6822033b206a2903729faf54693122b4109935a622b83b17a7346bd56e286117438cd15311194c482ced8ea505f0be1255e27a985f0caaf45bd4f723)
(br 114
(k 8 5 13 0x25d1a12e16f5f2fa365211a4fb151508d1f9ec4553e979d9030f69f4d48187b4fa6a2b29f9bcec388da40d1a17d2a103b3d24d729918254bab712242b144a98a6d0853589549c8c4ee5a9e8932bc5423c912629da158a4aa7c26b114b84bc44488f2818794bcc58a12e730a9a797e528d8bbd47e9193f52640c9ea15235b92121a5bcc48c9fa5bc8c3f5124a8df05349190d6b71264356f17a083cadc9d4fae4486761ee223d5130ba089348fd1a54cec27b1f2a677054f8a691194cc454a6a40c9a97e52f509d1ee6f3b9184a9bc4ad0413f157a894bd53b9e9c4a0cd41ea9f35aa4ada1e4449aca5ea9da362ea5)
(k 7 5 12 0xfd0c58a9fa9f18a3f412650c553a6f2289ab153e246fd46c5c4553a10a3f4c548c5462cc62eaf011b6993a7c3149f968316064bdf51b3106b228fd4998a122c54fc562e45cfd2f481a5a7ea340ca996292d3f51a5e9ec1229962887cb44f4c2fd4697a9f91bd48a88d4e88d11562a753e45438a7c7a8718a8f513d8ac9d3f5b8b8889ea22ef50c54fcee2b3d13a42af646a5)))
(br 94
(k 8 5 12 0x4fadde33b1e2af1594f89f13b37a456f2710749ea60e693ae53f23202286245eb533d87ac042668a40c7b10336676573891a914994111b0f14193cad6edd0d611b013787ebd4f60b57ac3c4e4a9c8deb015b85c87d274b21ecf2f512d5c8794b8c552873294529fa6b91c9c57d6f134f8f512e24e429c54a9f7483148d809054f8f7236cc444885949896bf495c544062b4122225d154fd15723f4455fa9111a14a69236ab010fd48901246823f51a932824b89703f2475135c557250480bc54a9f938b511b550f13dccc3c4e6136973c4f70f2022528d9aa440d23b52925456c61e4528a51f9ac9a9e3514964e9f7a8fd404788f162a447e89f9292515ec580c8db22945284bcf49b7ac3c2d4c527b274b89d3bc7152a7dd317)
(k 8 5 13 0x1ac8990f27d72fd09f2542a6aa9ac5c43d3532a65fa3144565353054a94e69f1824cce45498a315330f3e8a50a52c95f54ca41a52e1cd5317135153318bc3c399372346bd42653626cb942880a6d6a133392829b62b6486a524348d8b895153170c53eced2921a8118a4ec2cce454c5e4618a94ce49d94d94aa4f645c5491791cec549ed2e8d7a886cec1a43d47ea99dc04a981297d52262ef3dca4989392a4fb1522a45486c062e5347b949fd4ae5202214819fd5222c8522a41d153ea4c2e91520e8aa4cfa4523e13b8f9f5269f5c90731462a7c1cc3292c2ed34716092b83a349592b1fac1a0a6c4f6022143db145494981943b1a444d8c58bc051a48d5b1027b10a41d1a910f61ed02206aa7d4fbd425a7d83854c1d3eb96c86cc64265b3412e421e4da35ea53d275ca2dbb05))))))
(br 99
(br 112
(br 84
(br 110
(k 7 5 12 0xef0ee286891de1e11581985de0d64d844a6e1e4de767d0834689b3bcd731979ec1de404be7b4488abbd130efb1d243247ea0b0f83cecd60f6378c27d044e1e471de6aa5e6f35a141ac779ee1e890ef9788920e6f096ef29e778959897cf6837a8ef20c3561e3d5de979ad42b70d6a795f4ad23778851b425a351e93)
(br 100
(k 6 5 10 0x2528acee9e6b21e8ac4c41dea0fd8397d0aa106d3b41a4d6855b8fd3b482a5425c5c1b435a160f5f22a98cbcde09dc1dea8d4fa0c10b15294de1ea8d4f85f294c210a6926e4acec4292d268f)
(k 8 5 14 0x889bc74bf50723c13d88b5672ef246276b10d6899a89793ba0add2a41c1f60f35247257687b02fa7d319a9f44f96e2a28553d3b98cb5ea3d49d95148c8926844c4444bd4db2d2464bd234ee62fd6a93713b5893b16e4f8f51335222951079aa4aed26e4b646d511758874a0c8f2764d60e17c6b449f53ef53c88906b4454aed1136abf4768ed47c944b4919d88f9784b23e2ef546c3c25e8aa0e5610a83838a4cdc2dd1541cac26af52dd232f84de6b0f9dc1c2f91a0f6835b82f8f54ad067b20e6b37830cdc9dc1d3f8b3e846962359bc8a93b83a7c164da27e0e9347c14378ef20c348851f49acadea112f5112fd87907829ad6e1ac46a4526a1)))
(br 138
(br 100
(k 7 5 11 0x25e274851b51e6f10a41e8241c4a9a51e9306b4485f4ed2a05b35a253a9f085358a0d3c4a93e4c42850a512fd7e0e4ec7b0d74129f2f2760d73ba1d7c255014ac4b67713a797c9f41adc27c6b9d86f1ec54d2f2821aea7075b8e93d93e851233d86127a6b4fa75060b634a4d1eaf)
(k 8 5 13 0x277071628f047a75625784e50a97ac4f61f5131da16d3a275732d12a76896a8f434eabd3e122428589f458a165aed042cb53e13e174852566d34a5434a455ec55b8af2e44c84f985724052b589f44fa3c9b93780813e48d355f1995b160a831064c84ece4e506f47c5c368fa935883ece426cda2732d428933eb9424d2377897bd477c8d36912a63be268292b18b1914377c8c48c97c667a45bc87d1df190fa1f50a3e4db394acb64e5297aa0d6ea1050e467b4c82d9649523d2624d7207d4c9424bdea254c339112246854cc047a84ecd6852bd120d685205720fa854c92f4a44a6568950a0d6edd))
(br 129
(k 6 5 10 0x95adc4ad1e314f541a342332d5b93925af96a88bcc5377aa842560e25339044adca69ec8d41cb5eac90933266e4bc47a9657051064c441a63233d83d8d6892468f498853e572dd)
(br 156
(br 66
(k 8 5 15 0x2dc8087d7cb54f51de2c64a48c4fc660eed1f23e53e2c47c8f658a747ccd4446632d6a92d7a81ee4ab116212a515bc1dda202b72263693e48c4cc44f6c504fa47075784c8b7779ee22ed8ca0c13b76ba50620ce547a344c8e51f317588f51ca7a9f47c9313e4b67acb56ea122694a32535295b888cbcb92262534d83addea107070245ea9583adddac91418389b16498cbcf6101a0a3d2624d724a5011df2f0ed35890dd5136486b4b6034110f3d65229b0197cac7a93624c794a9ed6edd)
(k 8 5 16 0x7d4942c646d51193e56ec50b94fbd43ea4a25ab11231355e9d6a85c8b94ea7c48addea3e49f6292512a4b572e5111978404f6af91b16328310649a3441dea25b430be35cad72c910249862a4483b956ea120e1369d2632f3d92624d720a13565a795bb747a9da12aed1de58b54f54e8256af4eb547c89b9d258a7444df3356a9073a5da2445ca7deb691da2c46a9ea9f4e9e44fa220489ed5eb727d8b194191a3d5920d54e94a7b11e9325eb90934aaddba61))
(br 66
(br 174
(k 8 5 14 0x6e94a57a74878d580ac46ea86294b2274c5808836486498b371072b978ef0fa62a0c808809cb4977c8d627b29e40491b255e395de0f96ec0458b943486ed0572c947a4c6a9f2378f607a8912b073e4d61ed23226f94d87d06f3ec1e0a1ac4d9ea226890d69b7ec3c8c89b918c583b95423bd2f0359654a4a52f9586b2428926c953dc3c17d33016e8ed21e76c6483c1444972dd26283a0a4c5ba21e892c4f625f0f28f05958b121f31a0bf43be461e4b13d8a7c1462c64bee525217512225323d5424150f1eb135890f2631962cb506253531fb2f15e484f612b0f1435fa0c1d92b707d8793b192b714e0e274348698cb1417cfa0bf1962adc7692f26f3b988c57c9373e60a3b490b1632b14183cc3c7cc151e9f)
(k 8 5 14 0x2dc5b88bba5da7b1faac85bbf492bb683071623565af907b2dcf9969452b2a0c9474cb507769e47ca341dab79a9f252c647c92d06a9ae1efd0899ac1c7ebe56ea104ad32b13e88f2354a3f4930a192ac5f226a8323cb70a17e858cd5cb3b83c145788ca02af2827492d80c3d360e94bcde47ac4488fd80abe6e2b258b943f602af20a28257a0c49682a17e882abddb0f8390f4042c61eed16248892ac682e577c8c4bcf62867ba6a4629491a4d1e484419359d8419ee46fd8394d1272b505724bc1eb5b7ea24505fb1324276850cd5417ec1d6ec9141838a1964f64ecef1f28f498379f2935c850543251f23bd2620cc93d487be512465da3e6032d28a325da0d61ad728315ec90d64ecf70f44c856edd))
(k 7 5 12 0xd2af25e2dc47a4e0b2b0f60ba4aabd115bc3c3b4d58784ac1e0a9f3244be563b53e1063b4f5589ec888af768b925e2e47a797aa7e1e295924646a8d5106b13d8768f96aa0c3cbd5114fc3c23d4a498935cb746e94ac9a2a7444c9f0fa98c3eda37497d26561f49893e41e0a955c87d2343cbd562fd))))))
(br 100
(br 122
(k 8 5 12 0x41c8994347c441c55e3b62b294145c89ca2aa70fd53d3cde29452c54769fab94789ba0c7ec54b94fcec6e91a1ba8acedfb2f0e944876a62892951e81876a3cfd8ac5c9c83f10587abd1308d4e5db07428a120e9510a15e896ed7e2a41c4ed0583d3c4485ae566b42c7c8a8fd455ba2344b52a854160f5f2f91705f8bc544552d4169e09f94c543795f94a0a8583bb48a9134565282b7506b711e318a718e7620eb7151a7a3f3b2f82347b9dc1c1ed064ec7b4ac5453c8fa5442a7e0e53c41d7e2a5f948829bc47a941ac7b9d88f8288f52cbc3d88d3b69e8faddbaa9)
(k 8 5 13 0x3a4f91134f88324e768b88b93b45e2afd4e917568a76a8ad41c8f01ad6f3b83a0c4353a8ca0623e9d3f44351f4e90747dfb3b13a8ccc62aa77688f9157ed153108aa9e86137a1a9e8a206a798c8c3693a133199888ca9d229304a505a2915989ac8910537a0d42b76eabc4e8959c898ade0650c49cac16f5f9cc7c868954982fa256f4f0af9489397907206835bcc423e863f437ade0e2be938fcee2a26291c6483adc2269f20a4ea4e321066b0d66d5bc54378938c85f4648bcadfa47c82c1d6e857283c83791340c649d8de8abf4ca11f7c9ac978fd7c91982a3d0a93121328729967209944bb43b68220e5e658a90513196be50ab76eae40deb92bc9d88582a3d260af2a4e28f9193511a8f0de24d238cae5caa5))
(br 130
(br 122
(k 7 5 9 0x48494a1412997ade57030f64987d4f8b12532b1559dc1cde21e9521e36a3c5ba7707468468fa7b18253e0eb705f95a7d06a903ea0d62838b711e8d528932dc4bd6f2b818959bc2de9e83037a7e762933b5bc1c4890a4ac9dc1cdea554b6443d5220e90a4423f5154b55262e49488fcad5f6ca148784a97c8d83846ced2b41aa56edd)
(k 8 5 12 0x1ca5b854d5c6cc94d70720e40e522549154854a7d076c9074ddca8d206047e527b3ea156e47c42a3e11f2ba16430f54b745b8a74ca3e3f523839b229452856b566f2311948a4c6a9422858212651284f92650a284998aaddba40c60c3460c7c3c8b794c1cd90a5354f64990726c3087b83a0d6edd9dabc838a508697d63075b8b711f5bcee2a20e85294419fa81ac5b230424d530713b839074ae2a41d526f1195886b20e7d5b895c553e83768a509176a4c2a69e5789d9ae3e4ac57c7e5e7caddbab9))
(br 106
(k 8 5 16 0x4e622ef1dea516e2bc5bc5e62098bbd6e9b16eaf8a877abdf2276f5276919b8ef034ca506af91a842de520c54f8ef91a755e2253b7a89d528b716e910b729dda27531226b777abca516e97853bb676f516e2dd221f2ed2be2b4f2988488a2245311fd7c50ca56eef5794a2dd2f1db3b7a9867222294bbc4be6e4de76f90a15b91774cc47c894be56f1322e08d8bba662f52950a11177a948996e9783dbb6764c4223314688d3da9e2ef554c3c4dc7e9373e89b0992ca9e867b02b5373757cec2b6ef57829d32af7ecc6461dd1322a46a449da2644c379ac86a267752aa453891c05fa454a777abd2611f609f28aca412b879ac3e4c24a4de83508fd2470112380ce451603294aabc778d63bc514488554a9444a761de639784acde4ed07391070194bd4608f222452c050a0cea18aa6d6edd)
(br 118
(br 110
(k 7 5 11 0x21eaf04cbbcde87a9457883a1eafa1857d0e763be6215f07262ef2764c5de23e866f52c8c40d2b25f235c83bd2b378998ad4481be4778ef578af98c8c5491a2a48b53caf8395f8fced229309b097c7d727ac56be28aaf4ec4edea4a43dced5f071124a5727abbc1724aabc9dbd6721ed434ac1ee9e5742a6e1e1331506f6cae42e8329757222a454aabc0bf3944972548b90f646aa415cbb1594bd506b7)
(k 8 5 12 0x3bc0519c97e0e395de9da949485b0b12469aaf8a89d05156a14838c7390995ba6c6c9394bcb915e9ca2a0f662a6d0ab72885cc45328398c642289b3bd3a2743e858b156e41d3f3930892c8d17162b727c2760e4d87b53a650a18b1727c1dec5308f922eb142add062dc5b9944f8c15b984a9054d056e16e88ce62e795c84da1437a72b12dc6283089c9150b075ba0c4356247c4a4fa2c61b075bae43e5364360e41d2aa59d90725e8d01f60e835bcecac94a0f72113ec111e589e49094a8d54c5deb0f))
(k 8 5 13 0x2948ca3e1eca587a6c4d98a44c3150691a6d1ad915e2650a72862abcf515229f31429ca7987834a0c979ca9b11242bd54243ce51caa53d51aef062a0c4198b312e6462154a15e1625ca2615f5f98a161efd15e2bc57b0421662fd87b156e106af25231676489130837e98b0f57a7dd2294578c55ba85b2276d92bc9d95e2bd3115e47d6d4337c8c5149157a4c4d8935c89943c87880d060eaf0996cc4c4a46187cc50a2bc2bc7d89a628507d6c91342a8498a264c437c4db2a59caddbaf9))))))
(br 112
(br 110
(k 7 5 10 0x2a5426f26a98a0c3d653071192332f41c548394f129a7a5e2c72f918f528b231622c66b43afc54ce1525528a30a14284f6f50854c8c27325a1693dca5eb1312f25ea91414bc8a99968a10f7230fa4c9432f7ac550739143968850c238cb45265a1527b988619cbd6462544c97b2d0f9ae8bd4bad66a0b6908a4cb5f24b5aa850d650aa6530f)
(br 90
(k 8 5 12 0x22b312026b4da2c8788ccae9a5e87c8f98bcac7c8c262c3c4dc065a8512f7a919222e5232729769a25ef51f3011539585d80c54524d2c51014c6327c952619687113e819e434aa67a8320224e061a4831ea6b5486f21e4b472cbdea69a485d16c2f4d2294c27126a25f1595d36321578aa1450e2a4d44b507159596c3797a95d35f27d0f21e480a14d6215422a480c8d110979e8a9cae2b2d29ab10f242985062027929249be4a0a7a2429372c8c3e66b0f3eb5418c5b3e857cd42be5a9196d062542d9f52626b2d0d2bd17a850af969f2203538cc54d681)
(br 80
(k 8 5 11 0x495151ea454f53e84dc9422a7362a457b39036ce4918a89acaddb190d518af5ae8ed4e522112f525292bb5530f07c975aa22abd1f212ba9a0e2ad53588acac3c935444f7396291521e8510295af422a4d42b548a915768916aa4c889159590307b42c4672c52d91710a3b48954c3c456524552518b5b91a5f397acb457449c54fa444428e71976854e6a7d12e991366d0da93099122264fa932dbb48a9392f8348f75f26af539b165ae5)
(br 75
(k 8 5 14 0x11135848b55ea1ed8b3912626d62628c524e7ae51ea2e491122f5091398f6c59c8a6b5454bd4378e620d37158085c9325b1222fa4c4cb15ca7d122404d61ad36bd2227a91131431623350a530bd4fa445da2143c9f43eb157b0f11110293728e57688a9ad7b191ca52901172e5428855e84fa94a9926e50f94daf4b214a6107ad450a6b132528c2831aa89a18d50896ac3c52926e509f428e552bb66211580834c3d01203152d9014989f09b42c04d6bd09ad4e322666287bb45490f348894a53e454a4c065ef51524d5321a4855c834a6526e53e8991e54929216c769ad32e52930112f35845202819ea40cf53e8ed389ec7a9153b4e29f4891510a9f1ea1e506214d72f0b63b4d6734cce58b2d)
(k 7 5 12 0x42cb4b1085528a539bb4254a51ee2215342a965ae51116a854c45ea314294f9aba23352469abd4fa232853d47a9414650a4648ca7d4139a95da3e5231124855250430912d52be467cd0c7a8c22a435646f544cc488a82224992be462654ac5969112227d4b43ea5a58b94a2a0eed1f220eed578449cd3996b14428f962af4f30f)))))
(br 122
(br 136
(k 7 5 11 0x139172418fb550fa34876650993e97a6a9cca488508197984b1aaa6c4b86d0ca8a9f6924f5121ad52b52721f4bda1a845293922ea91ec5282a5cb3113339ad994be1cb172f44062e5eb5536264e68d182908a72f45ead44da36463f444a92aed7c5485aa24a99ec5c53dfa5091a99988971822f5174ba647e89b25d82899a8951943ea840e6834f87346a6450af6730f)
(k 8 5 13 0x50c953522a11a5acf60245653231322870194a6af11259c9fa4e48908535abe1e4e44fbf43c67a11ac59c853cf44b8f14091b39b7c069a04abc4d656673011499a840967a6c06723d5e88528440891349129704da465b0313d78c0412f39102f180af65e4949ec8454a7b3113d11256e7b3187857a933d80c8c1acc5a494f0e653d533187cb498a6a4be02f18b8a6a86970c257e722873980c8c4192625c42a54830971ed429323e50a26724e6262874d2544a9233daf602f10a7aa62f9bc839cb7652d52624565222b29419179589cd3d1722a123039ccbd2e13997c54235132724e4ba3dc56524c42eb538ace532836e858a2460a644889b44ce49e93da7842a2458a7aa9a1c5e1eed))
(br 152
(br 118
(k 7 5 12 0x3e4793643562f2b22ee52223968216c52879395734d0b6222b9a6a266314a2da66a62e459e669b8ba5c4294a2949b398254c25062a3650a94a44e55084da548512242a94a688aa6e72272b97294488ca43e97252a652e0afa99624ad4a852227289b9c8578ca952426ca969a510e588ca4a98a588a6507191729c896c5506dd)
(br 136
(k 8 5 12 0x3f49486d58b546a9fa22aa145ec621430a06b5a6abc8b8c5a6a945791713626d072d6ace45ca26354a518a8d91857a142bcb99ea563245c8aabc91830d75153186298e9a8b86316230d36aa7d5aa7c4b9433098a29e852e41329b2beb7237e93d4b425ae47e8c54a458ce50a3f5421856aaf6ac3c5a92d48cd648d624a52a45446ac446b642a436cb4d67d2292323296ac65255f9198c43d23368b55388d58c5d36e5)
(k 8 5 14 0x13d1422e5296ec54292b96e82155e3969b2d91bf448a2e2529b72a262528fa944a5baaf87bc4a694dae89f1370f21f5d42887a6d2e1631715e9f928892d42da342bde34d1720a120c8a6157848a9c9ca25372d14d4e5e3132523e95d10a284b5308daafa28229cc5a89c914c2af96c3daa43c6ca9422e83788a12d4da0a2b53eabd8a2844c9236ca344c942c51722324da844dad4c623f19a69846c891abd3e464b3a6cb38449635f28abd0626c30b5499488b125a9923e5c8a12835d57d7e1e852a68f91952418daa4ae9b2d5c8b153536977e93915e545555ca5e25e9b073afabd06fd1362c55e948852942665a9b1491eebeaf91c3dbaf9)))
(br 137
(k 8 5 15 0x14f14359246724f61ef11262f5298f8c595841a85ba20e8aa84bd0bd8acd42f52e41935b182f62b353ea7c529573e91550cae324648cd4c48890a851228452c650a4b8fd41cb6d7447d4aa90de4963e970d23ea328528d7c4292ebd23e3750725c7e9824b6424b63251af9214c9195ecd457e424f552484a291f42d76fb2987bb49c82f52294d5c8a9bb2b37939122376731f4b8ed4e44287ed2667351e238ca61e3b476a851512b06b525fb0f4ccd46ea1f29062cd61e17a6c9f5bb39a985098492bc45064a4666a4945066719b8a7c516525b45e4897ed242288d429820f779ae8ed1fa7b1da914bc7e6b0fafbe45266a8c86b25a9a8b319b88d54667311)
(br 92
(k 8 5 11 0x7ec3c96bc4a18e5293177e90148529879154a5bad52824a48a923190f21c472d9c87cccd64a44c9bcfb2d4b9295050f6ebb406b6ace5823544ac642f4fd96c0418339769fa1e65b0f4bc446a9da08935b54ed16d889db398b8fd41d7a21ea6bf44444acc6857ebe4ae9179ea862be3e4db118788bbf48788535be450e1f1196b5494894c7e221226d29429b298f9f65aed0f9949153f49b918fd0fa26d0af9968852222c88ca44b67d498791177ecac5dd3f230857cc64d6bd4b891a57152be87bb44bdfa2528587be5bb45)
(k 7 5 12 0xb126ac51221852a111919397ca54d6d50c1226be26e2eed2f4445fa112a5769f2035be50a63e723f8b852bb652095d35faf98ca0c7c8952153521f117e94121e30be47ccb47ca2a315152dbf5aa20683106908f942935486bb0f76a846a91522e8314b0f1154fa1f23888bd4d4356825ea144d6be17a9f91c55f2b522a4544b6530f7685aa4c5894a8306b3192b252af9ac18d0aa523c3df2dd)))))))))))
(br 129
(br 115
(br 77
(br 95
(br 114
(k 6 5 8 0x1232e48ba46456268924605ac3676a798adc6aa9a6e8ed24b2937482a1a4ed5194a26628d22691a6210d2de2331828534d65365ad522625b0d8a9018bce676a5)
(br 128
(k 8 5 12 0x1f2b510d6ea644489d13a6b0f936a3e4a215ba44c6ea461a8d21a48c91b7423e469dc56725bc9393945677554364abd16e49c4951f0911a4864e6b919174ec49eb33f13f84a4e05ec953a13946c269b5b35c8cda13a90cec4785ec2484cecd7236e84ecd68d2762762e81123849028f222948b79dc3512d508d86925040ce493c9682bd24a24e47c96b7172591122e4951e4e52535c26460da516721b64a8f27253e4b0d22a29e8f4367229f0d92a04a69271ab159c86d0dabbd564a273210db25a79ae76a5)
(k 8 5 11 0x44c5c27f314aadc4e88974a348aa9a4c440a62578b8f12434322a5bc4486c960aa51ba5b8514af17529ab23091a74ae354955b8748d584a751a3a44c5d221b37929311da4ec94de7f2127490940937989231da4ec96fa21b253a62a5752cec578939bca2a2a81258dd3e5159d84ecd6af9185e909828bd7c8f96ec951a29a46c1420a6d30af56e1d323212dd225aa9105154b19142a1c4e82454d58888d1aa5b88aa0d4b4d22a1ad318ca643581031984c5522bd918428576ea642b8e94353a8d246468815c932d50711bcfe102ed0b29d2ce919cc2c913a293186c54aea501be1a8aa65ba28add2fb0d1bb2516e2862686c557a2e4286812ba744550d35b74896aa467739)))
(br 87
(br 114
(k 5 5 7 0x22418cba91a641bb4148d62830fa1fcdd0e234a2562b529ab7)
(br 86
(k 6 5 9 0x48c4a4a682cc266f252533b0d67d5a9ec115409ac1b9eca224a2446d24b198aa04228aa9b4fed50d5919057cbc4debd)
(k 8 5 13 0x39a14b9172828e9aaa544ee0a13b259cac4748929033b9ca46274aac8cda6e8f6d51722e5ba224255399094389bb56e4ec86d0c3091e6d1f4868c21bb0d9783761b2f14f358f928b29309454653b25aa8dd22b1329f252864569e43491c94a19866f5b9c9bd7a374509ec408bd22b133d92112176c943d876d35219dc4dba6b22a3d9154957a9d6aa44869ba3844b50d22a6e9c65e4a6224354392ac56a1849909da39f29188f6e944919ba950919665eb513b109584a2859c93b2a34f97c544a9232468126e938b94ad55432887cd6491c256b255e87d06f5ea742de764df17152b651e7624e9d919b424b3b86892a6e264a2bd0fa3ca769a919ec9d8359ec1e4f7599083cac4991be5e0fab191b75ab01)))
(k 6 5 9 0x2e60256a1c3a4968d24624a80dec15b25adc5c8acec16d5a1c53b3725a94869671ee8607b80a9e5eb7)))
(br 157
(br 137
(k 8 5 12 0xe11b256b7424a8d35a94749167f1016e892b75320dedd648891bd4a244990dea511294b24394a54a592831015e94d4a592a73d841a95513f8d50d564d7c7b5babc39486c844e54b2558857608ad1cac13d8d521a3ed9c3560341544fe21a57109609ed1a3949889da394b150e6528591153ed1cfed51aa27592ad708e528a86ce426441a961a76c844b8929cb392d345b3ca4729aa3e8e552890a5b672b57a7f17a4e496d34fa31cd519236509609954a4246a93992b044b68a4a64a6aaf5228d042b556ae135b3c2e43ea35ba13a8d2ddaa1153ea1b4f16d4a234d51524351b4f17a5296ca8a2d220a9a7ce4d58087f3543761a37516434fa8d1159c939988b6a5728d50cf3765a8125a5b2847294a25a895b8a52248b46c34538c74351a5bcc592bf)
(br 95
(br 82
(k 8 5 12 0x90ce40da83a688122aa78b7b3a0e7249d211534d127456b64869f3947c0449c90d9d01a6848c9c1fd93216a81b5531524246d3c90d0e730d21a8a9157c90d455224848acc50d1318aa46724544dd3a90a2a6f64ba43a4789c5da43498bc5124362a21ab916537ba43a6861764f094e9153a52106f3c5d286a767216e6f0dd424e642484a74df4322a3a50d448e91652ac253a8308346883908e339489094dc5bc360325045d1f5b324258ee834e90921244ba4c92287496480cdc7489192d0ce21068526248602615b96c80901849094e6861832524b01085425450df392464b43388648e922b39324a8c049709086b252522893a4b01409bcfe484909096aba41d29d84909a29215167218484a74748713e58f3948c949ca424e5216e9390614ea464b0d22e4850da789d93c051a6b)
(br 72
(k 8 5 11 0x774eb544ea1a9910d9caf474844b761ac90bd928993266e10592af474b26867111586932a90535aa5ec94c253582041b54bd929b420b091cdaa89258929846aa2516b709d929ba419053746e86d86a74de4dd16274829d286d0cd64343287192b74495bb050e29b838c94a2b7686731828286a965ba2746ab761a8309d1b24e92d063a480b553729a2c4a64a4942764b456e94d828a68dd1ba37686574ec94a8c05aa50c2b8c94c47e6d869ae128d)
(k 7 5 11 0x712dc869d21ab4d0e96aa74d68d06aa75023a47cb744ec351b391272dd7a53dab0120228a2762b0d9c94f435aac90d58688123486b56727d24e272929259bc9d7a21b274c898c548acdc44886a24dd35d0c90a024ddba13244b761b2764abc4356e3546aa041ae4a0fe6b86a6672264918f92de4abd2424de4e48d215bb56024dc86addca24e90b746e9ca224dd6ac3592b9)))
(k 8 5 13 0x13913992c043752d808829227192c241c4bd6e87f272849c54b0d56c0e325122404e2dd5e885225390e297c24708fc2241b4a27122ee18095d4a6b08d9288d86ab6c70bd0e20e339768c178a964a0c192ce45e85ad143fb554b019087897d90c043897b3916aa986849642bd17a7885e9c602183390fe928a2d656a3558301908b517b3986a944056ae135b3c5e8e11fd5a4bc434dd5887f5e94e02052c960327458c9294649ec4868248474c55927f192534c152c9c8a896a75d2e14190d22ac92a34f3844b48ab55c2af01dc255a29452962a90a548b84968f63cdc3250d4c408180af4c93d9c6864851515b3722e53d398ac047c96a13ac98aba5c222b3f07b97d0d6ea7)))
(br 69
(k 8 5 12 0x8124a869194169e24e7c92782a461248c80921928dda7c9d5ebf14f3546ae4ca757848c3486b74648faf95fc4c80884c0493ac57a0fc3545d14a513fd350626e37491a12ad1099190964af6324445e9032370abd4e24add4146a8d51aa8d2f67217a2928d6ac9c4964ef911a6ac1523091418a8c917a6ac8c769ab11938990d64891564af632af5f82f4e24e59249c64d350653abc648994887ca2ac95088d2f4e53eafe275b)
(br 61
(k 8 5 14 0xe2465bb4325e17aaf15e811196ea7686e111a23522868508fa8d25ae16a86e95c44501222e52f6867f0e2648bd4e8bd78c655e3b819222a555ec647eaf53c4c70843a7421d927122a1d29d39592e1578bd08d5ea4446c345ea4ad502beb5b3c465a39488ab64a21440942d51caa52f4fe1c456b245ebc4285929d8cabc2750d24a425aac167843b2422a9d64c64b757a0c778988b94d64828b11968bd929c6860919550abd1ba48e2a13add247153291172b26324542b6223262ae91238a9ca5ec6448d7a2f5d28170abd4f5b)
(k 8 5 14 0xc127245ea21c64abd384a68e260a442d46095c809824b5294145d7aaf0d524af921296b247298e49daac11016a83fa94ca32682b50d54e69e5065a1aa9192af59e1322457a2f5e21ca995cc645e852ba55a2646f48c9c446ce193111bce24463245ea21328514a4c9fe6233d4f93d4c3793225a953e515408d52745ca642067233cdebd488ed354997288a9ca4b4a142c65926357c4c608c17286f5e88cc5c3f89131cc5331158cc8d92a70b98c8b93192d0b912345a1cc4356124249d2e633232624c525528a8cc51a20a9113a6f11184a367f4f259332224c43968b258bd0c729ba19248d3add4c8dd44517115a69394e83f2129d369032352880c95332029cc8d7b195788d096c46a63a6a228a789164aa5046c5d3aa4a444664688ce4678a51964a3e5ba22e9d6a835673235ec064ebf)))))
(br 103
(br 107
(br 145
(br 149
(k 8 5 11 0x212b38e55f9195aca42065216b2924ac59f95c928f1215ca1c2b57ad044956a25255e4ab57890506cd156af14287ac1c7ace4546532584a344a5ea3947ad5e92394324e277c567205b38a3c96d1482d842d48d2328194d9c0e28d31961438ce464c52dd5e4ab11c292a422a2ef11a5f05fac88d10246ad50a6b141778be31505454d761a3842aa450b842c6921eab162857565c3059f8c524aa4c54314fa31485468deae25c588815ab8458aa4a89454e416cfb492684ead4be92a3612d5)
(k 8 5 12 0x514418f14c8f192a4430462c95e26924259e62838e1132c59cd4c7883c50aa59692d444fb4120a40892ad5e23d4c51e32d0b578c9505428f1272f554496a725f25b2584a34408b5429112c2c1121a0ad67a25a9915784a34586433d7a8c50c146db43848da6a45412433d808a90b53147ace6128d92b549888d928a93145ad0416d6a8d788909279ec0462903256a864bc42d6526498af5182708815ad0418af590b56c225a92bc4628f15295c16a78c1dea2d5c23c5534116a282b578a346284698abf1c2b580b550a2b46290770ad494a1c394f5354486cf41455c23d5450dad562a0c3d5291c22252ed580911988c59296d633b))
(br 130
(k 8 5 12 0x50bbcf594a4b432fe3047cc66864365a304b52b484b550d1ce4a9723296887928d54b4869aa46885a1c957e8b282434b1324f621ad992d6ca690d3e42d4bfb5c94ba54d4a2624c64abf13d60a45021ab6d2c34114392895495eabf11a494469ab6d5ad6d172710215a876088107d77a1daa23446b54d611b3d2623be7eacd343bc1f49a8d2e887524ef40b54b60a525a3c8690d78b0493893d6486cb56a214a5588a562c9449446d1c42a12815a8ef5894762b552e224a09f2812128d0b54085064e81295e32510246b557f2b)
(br 136
(k 7 5 12 0x1df3fa0902b5062d167ebf324729821fd6a4b43255a5aca52e4668e064ac492ad68b4316c3963228b199289596a5e7e324162ad4b93f868588e15acfdab2dad9ec4391994a5a23325999419390d102e55f8d52421df41142870b67b96ad4c914d49d02bfada2c6a89524e816c886b941f5b2b5a09924a4554b19484ba1daaa907b4bb1410ab56ab865b3b)
(br 124
(k 4 5 6 0x11522a4645fc95e2c5013b27a6c95e2d5)
(k 8 5 14 0x5ac840a189b565a03da0d0a9d64c5446a7e4353f21b276a88116b3f21a4052584a342364a2661ad55f8649598cd0c5b1414b62a4961a2d492ac632971ca324b58a8e51cb154b90935472a5e8f133d81c2d52fad48695a4fcfec914123478b568e6b162425823c5aa15ac93bd19bb96c869922d521788b52c63212558c667e39478a32c11e2d5a3a5c8c9135b61a2d4d5849094541ca6745d0d19bbafe5610645afcc92268d113968bf8aaa456913405aa3d51564b8438493a056a354811ca41dea715f8f564821ad596ad45053a72952bf1eac916d8483915435aa3541c25f4192f1321a89a0682485e214a235070d4541c54a22a81152a52b8e53d51b390d644d1ad55f88687115a7b8ac1d92590e1419252d90d2872540915648972b43f92ee112f011ea20f0d469212724bc4dc28396ac67729)))))
(br 149
(br 145
(br 87
(k 6 5 9 0x162c509d7a8c76eb8462892ca462bc4d2315626e89d18e80cbc4eac5c21bc37b142c4b52c98a2436725f6f4588135b85aa83)
(k 8 5 15 0x5156a4e91ee10a92de9a3c67229478a345b93ad584863ce45b94d4867ad570d9c28a5ea35ba2a454b75aa374629bad53e872c1c5bc94c1cd6bf1da6aade20ec75697c3b51e1cab524af111ec71e25ab54be394ed24a39582f116ad535aa41ab1572adc406124188d1524cc85dac55288313a76842c04836ab15ea16216462ab51a234b155d073918e3d6522dc5ad7682514a2bd5630715a5096d5248ac056a16147ad45b91558413d5d6a5f41b55c33b02da34fa418a9478414f1b697c833b4588e53b60e4165eef106dd988a911a5aa0e122c529121a28bd2141f692b12baf19782d4d3652c494c167eef7a90111a50ac4848e24269280ad4768e558ce49f8b19c8b52746e8ad1169d58d1429896286d6c797bbcab838d14a2dcc38d5e5e15a58d5e728316e394abbd562424e51312c6aef55ac1dc287))
(br 95
(k 8 5 11 0x1ab414a44fdda8c9316ebe4a091994919232dd7c96c789aa235068288d41482bbcd594c240e3456c83564f09263131e24ea27196e91917a6ac2652354788616adad1924a49d216a82f67f7794c260a91242788d54486dac88d18ad59c8f122b2d728479b441a1490921a19e20d73b42a245461a96ce49091386aa68224af121a1cb0da6a343b5e22dd4398d060a3bd131ca8a89fbbe1289ddc2625bea341555da4551372cee52a5)
(br 65
(br 157
(k 7 5 9 0x242212a562bc4dd2864fdca13b15435921ab21545e3291b2514589c458a35baf91920db0d6090d18e2728d86d045098f2d5bbb46a847d0e421da273434ec547aa43416488aad44e62a486829d07b8ab1c848b19c9398a82c4f235da642d56e856c8431d6f4d0c58491563ce49ca124e54d8a94d90b565ae1)
(br 61
(k 7 5 13 0x1ead5304708ed13a5a95a2d682e1648579c4ef7882be86e5283258c9191db674bca4ac959ab94f578d529325043bbe7f29848a6abc0fa952fb1cac9575356e8ab55c3050ed1ded5a08dd8c90521c7cc1c78b561211982b755f4716e275c20efaa8571e259bdaaf212af0d0dd1f60b092aa82932e14385f578c9162ef3b463b869f2f)
(k 8 5 13 0x83994465bb091625b8b516a8d2bbd419d5a6aa32e10f18383560a355c2b10d57091e8f330c178a8f271f278a8e8b192609190d56ec4c465baaf24e356268cd05f20c592b1c16b4192bc4565ea31612d5828af0c93c60ef50494bab51b2b17a9c472889bb5921f4ed82adc928f5a19e2ef262a691392c6652434788c1a0bb44356243452b04bb90a24437a95826911e3766270ac687052864b56a2060a6c9da20e9d6e91978be4628dd898b784890d04dd1f2564a2ab34d90c15c2d5a38828f190ddc6e8869bb6982d3c1630d72925545ba43458b7662af22a2046ea1d6a21d5e324dd2430558878aab21454af458dd4367e374375aaa53b51516262c369ef5058d754f3e86ad3de23bdbb0909d428b72c4c90879ec24a3be60a2d44cac5ba16f4e9dac916f638ad2f687087534dab76ac146382bdedaadd90b865e4b)))
(br 75
(k 7 5 10 0x60d046c8e58cca46e939284122a1a0a2ad57692f16a4be12f118a2c4589a5ead5828aa962f51eb433c47a8b1426d62f5e2871ea2131543a333f94bbc1e2ed20b195e882cbcd508cb64ef5ea46124242f5e32929a4250230448b669f0517aed7a884bc43165aed0e2212f192c142a4857890d21b2582c9c3165a4252917a9178ced4a8f)
(br 185
(br 45
(k 7 5 12 0x8cb746e88ab5496ab56ae11195e83591921d6add8984e9aab5708284c12dece9124a60c4c5bc35db410e1ab8e11c33f439411595aa4ad593848a3484a8a6aa1c789ab27292464f5a68c7a0ddddf051de70ace464e11c28c87ac15df3f4386cc662653470c1c82916414a19fbbeef291150526ea8728aa4a847d82c25de21ca53246eac5c32f)
(br 55
(k 8 5 11 0x1f5ba2bb4194d9c6a86eb55f246653770dd6ad1c708e194870a559205aa74faf96e8dd19293ddc949c26ed1cbf070fa9490950c6aa5431e9a6a9f470943354fb491aac582bbc3863212ae17c86a8ad588d5a3a1c769aa1f238d1d8b2782a3c5a9de16a768f582c9d1e8b0dd7ca52324f94a60e21b071c2829a44b54d5a9da6ebe423d6a6e913a6b568e3747cabc76b04464e50b546a0652315ab77318e11cb1916a2d65229add6abe4414e193a3ed66b)
(k 8 5 12 0x7f434408813fbbc38448a064e8f1da1fcb512f3fa85de292790ad5a9195e9b51e8711a059a0a8e8d93876a3c589da64ccd0e3328e838a111a2447d5ec9c17a4ea845e962792c8248c13ca852287778810727c9dabd0fab509d2d492874798c2f4be385f217a5f2ddde3d47797a810f55ea3c354f9424c217cf95ea1c4360a769197c9e5e21deb10ef92a04a09f23860e0f1354fb0577a1c3890e175297a88490a870f942a05c28f5a8769c20bf0d2b50f076492ca387ca4e70a056a4a50d648ed15ef108557b24c63552d253191c2a38e19cb26266b)))
(k 7 5 12 0x18edd24b290dd9c82a5bb15838848b58ac1d3a324f121a78c9c64b85130c98a907969e34717a484bd6e9e2435ca20f1364d05da0aca754284c948c945505ab137c870ad472c64869da0ed4a8eda0b25c307131ab9094c484d1de2ef9497c2f5da385f23e4729ea7c9c3415a86ac242d5eb2117a2f4349530d1b32552bb449612f9788e13e6328f))))))
(br 157
(br 95
(k 8 5 14 0xd513a812346c88d6e9f442893a750213b0713ad546bd44264a1e2890d61b5e26f7690d213236ea946e8dd8494110d4cca4204958a881a0bb44a90231532d5129b88d9356da1232c97e828d7a884c94358b79698a45440d046b3790aed0d591b754b3912d8b8b716f0992816d83a3652f56c90911b2524ad53e5ba16f2514d13a44d1b297ab643d68241d1a13a92a35aa12784c9498c4df2dd9ca44629215e9210b2b79489112346bd5b21ea49c4f6cf2146b54f96ec04204de095229be2a44c359292de831522b394288491a9d43446a262353a86ce5bac91aa2d896ca52245c2366291b24254693f89550d6e2559244d1b297a939226ed44486b552306ed061a78cc486952069a1d7e2729072166722830d9496c4062e868853f90d3c4dd0d588cb529a1888c3529549ad4ae5)
(br 137
(k 8 5 13 0x1092521aa53e2a830d556a7441bd5433916a272f594c05c24344a4c5384708c588a8506b111a708c5868529c254c45aa2a438443aa6222250d6a9ee52b572cb4868434d2434f651446c855a83a182dca8a468298c542a48d94cb60e28b2921a1430d54894ce51b2d7288ac842d5ea1ee2b29252768c72762b4104ecc5420853da755a204c7358638f6b713a17c813dab5072d70b24568834c496c1d924e42bead92a35f22d422b39588509ec969bd5a9d0d6c710158841a02b52fb55c2dd)
(br 131
(k 8 5 13 0x13192a448893986b947a9c2494e1808a5495ca2965ab5092a45da2dce17a9ca39562202a50693ea02f512d7ab9472901a0b856a2dd390b7aa923451694056ae114a6290a252ad63bb492b951b232028684051b23202b57a892c341c46b37b044956eaf11a5488d628969b2b706b37aa44c56f3992a45da3149898a29435aa6824c4b5262a546c8dcaf10f10a127551142b741c5462c8d5e0a14c506262c74ac548aaf5ea21a83096a250620cc54e82c4fe8352c442bca0a165b237291118e31c469eb29a0c8c4e8aa95e83638639414ea0e6216a204d6274f60d67b37a542bdda285412d53a8394c55c2c91922a456c9e4a2a62a25ac917a244b193c95f21ea78d0480ac431d4a58aa41e2a5928c9122a2af6128d9195514584c8c9c8af64c55c2dd)
(k 6 5 8 0x3847a8d5455c3010bd4889ca948a9eb0170cb4608bd1aa5ec5e022144197a37c054a0dec522e7aaf522f129a2b49caf5da3d5c23b61a139588b14bb862add))))
(br 69
(k 8 5 12 0x20a3e5ba2c49170c9c62878cbc97b956a3748cc047ab956241458ca48296a4056327378b5080ad4b17a9428720227b2f3556a58c9e46ef202202d51ab05778d5414f96e88d3545e86cca51a49df223462bc494c05aa91849271cb252664144eca482b7464bb64e8d13221b2948cfa49c4f5df291339084f5df219492712e475548884c9c4f64f2380b55eabf1c22f522294b1419251c2928f117a76b750193be42961a588e53854238470b956b11838b716e72c142c54225b015ac45de0c98cb746ac14648d58293988c24908212d548c84c982bd57e3b4394d2f117a5888d445db27043af5bb0916a5888d408e51cab14eb84849273868a272bd2dcc5788e517a8d2c53af502ca749c92180b549c9aaed93afc2d5c21e24f5ab011aa13d0b33926642d55fa464e2d472ac4395629d43bbe475b)
(br 61
(k 8 5 13 0x88b249c823329a8ab66618ae1326be5b2a63768e6f19212948894992b523d0c72d1c51d5a385935f378e51da6095c2232d3ec352e6b09720b3f358c718f1515b211622873915ab190b7472a6719709152c450d3d2f652f1183057a892ab4e51cb1137626ef2724468a192ed8682464add2732d6a92d0faed4b838622a11ca112e588ad476b24568e18c896c056a3b5926f2f8dd39476cb47a8b123311729ba76d143051a374e58c87a9cab11f239622b57088cc442225f56b858a9d0c572864d05db0d072c5c5b8b770c44445cab5968e16eb55062224952d37a74466a7330ed96a4a6b25a9291911989b94e188889adc5bc95da838384e683210d55694d8cc14396321ca7d25c508d52b58ae115b0996c45df5b)
(br 145
(k 8 5 11 0xed4897b3914a76852af6122d5c28f272628bd848608315227aa357b3993bc42355a384929caa524e8d5a88f2b45095a690a193a357b450e524a42b7496992494859c88d3558af508d122d59cc24e60997a9da6920e1eabd9c8ed14339a2a342f44ca467227b2180b564ebf091989113845e92e4e4d513234a5c922fbd4e62f44458a5e85ece42f6725f4693d6ac04a28813c43d4f19c8a1a2c1d1a27a1333d5f83ccf583216aa464eef)
(k 8 5 11 0xf50e188cfc7ac5c3962e195414345e96ad588c4c7094725a64c46263d464c4c8885ab85ab3d8bc848b8ed378c54152e3b48f3e49644d05608f99c87785ac4e9a3859345434409926388cc43c6423761a8b8ed0bf2024920250ddcca69889533842fafc1a51e911ba70ab60a44ca9878ce6bf071ba0f15ece60e5b1da5a8ed60838a0496830dd41522bf7c901202972720b6f96ec4c415222d9114bbbc889115e8a4c5cef4891744602bf6ac9c3b4a1b753923288b96261173551af511180905272f948c9d7e3c44154aad11776838be5ba82a444446ac5d4a2830d89a5c5a9194c8f116a555da690d21c5834118a8bb554a8317a22e997a8ed117a0bc48bb554a39462b546ac142f4e2f948afc9617e7cb647ab9441d1a254479c5f245d134ba44c725)))))))
(br 91
(br 95
(br 157
(br 106
(k 8 5 13 0x454969931110d4b886a5dea2e5932912a20291398e53e8c1202b92c85e982f18494c348e9449ca9b0f1316021221b672a50da1a5394da12c592896cfcaa8c972ca490939494da5cbb61a8322272896c5d217a8f14e40daa59cba48b88ba6dd2913964a3c45eb16035b121768ed5c8a525a4a54a8374894a0c1069794ce44ab25ea14a7ace48b9299ca44e592d0c968a6c5d01325e3130829f62a17e1a26d2110690c25297493f044d361a29643412432d0692ab295290d5ca5ddb2b)
(k 8 5 14 0x24b0121a5558a3150d2e60311086c9c5ec968643486a35062e45ed04868a1ca6128d95c1421a62a6c94a1aa588878a46f564ba40fef198a4648d722830d21a94a96224a45c93fa094d0d9a6c351b2b82b9412b417a9723147898b2d5292943438a9494a1af5468f5112378b45296c2e8a937d042e52a1368918a715295c1732529a1732db3cc62e2942a54b292e62224aa5869a4435ea4a50d4da36aa27f41105263419490520b4186a6c3490a414b3925b7d061a554bba274194a94968571c6ca1f486a6e82b9958f111aa10a0c34ae691299888d29a69868436576d3fa941e4ae92917b0886a9536b97289521aa9252850d226317b0ae592ed))
(k 8 5 13 0x2e4414f95cc7c7a8444d2272c98fae5da48cb920a916ac9c768d9444455315cbb6a7131f235476bd45ca32c99f844a447c8949f29164ba41398fae592ed938ef3b46c9daf989dac84913a082e64e89d05da24489bb4a0b65f23e4d5282434b96cc9c07d7c82f9c51b296cc260a1ab0921220a8598ae47c9051ab1f1cb315c8d9849ce472b24a93884be45163e9985e90d46b6497054892921b271aa7cc7c7a886a36223c5f24b0f58f9f2466235b9c876ca452c14f5729570891aae948889808a772d6e2e1d2a520a5ea44316223a5f3391b282cac82b947a8a52f5d2122bd3d5b272a044e5013962222ae97c86c9bc571f27a9052ba450120ae5bd8d90e5abc1657292220d2bd6c9cab90a6c25d220c5ece52b62b56469b))
(br 119
(br 130
(br 149
(k 8 5 12 0x8344d34212bd0e29b9784ab84af15e8aa2498c669a8114313f8acbe6248c25ea5a1c85ea2342965e1b44b9ed7a1cd1a8184ca417c9ba3850c264a55c4b6634711a11a61242b13e899629640b157cc4428c536b868e83a68308a5315153e9bc294b250852b8446c268e870a14184aa0cce9b97b1ca0a5e2c6461f41da1c394853e95d1db314ccbd2eb902f9f6462671f266429f52e22a8329b23578a6b143155f3d45420cfa48d26564b929b553081ed06795658b217081b5122252f4125e60c8416262d25291128b9f94dadc8dead5)
(k 7 5 10 0x3d923286924a4c79889507d4a92ca7aaa6c0874b8ee86354a10f2c5ad86aabc3dc54a522a909236ad6d164248acbc23646a74d91515e891bc48dab5b037d6e620df6b849ec988831aaa144a6e8e9111191a32354a526d724bc2868b97c55190f658c8dc248cf12468b0b958a6e62e5))
(k 8 5 14 0x15ee544c808972bdcb45091b956a5ca2c809094057a5a81b34d163474a6473172a6c26729155949732f2253625f15137115087305ccbdea253015e91258a6c315ca20463cbc9cd6e2a41c2f68a24e72817aa8646404831134acf64554ebd1422554ee58c8a725f2b5ab8495a2294848cbd2b5c888a8e9b4ad2950bb4899157092922711256ada24949134adc31509b39622b52428889b7092b25e94a4497a57217aa5e5a3d41bed61227ba3c4c45cbde24449ca42f11cab92721f49fab6a19589b106b59e8c5272a4a7b798889b06141ad642e10c55e848ce65a2f4a6a344bcb4a6a8b299583c542632c53603ba29844e58a309ec50abc9b90bd646d5))
(k 7 5 10 0x1bc1bd923d4e14ac384c9afcecbf070e15784bdea24aaf098a162ac976c1e7620a919059e88ad865a416fee10f68289dc1c83abdc32f95a0c4e4893b4ad8f562d235f18a23484cae0a4e480bc5ab238f844bb4f941478c8c35646276631c32348a84898c53e4d574919097c14c246497c1497c8d8b2b7087b76a0d5e9b)))
(br 107
(br 145
(br 61
(br 106
(k 8 5 12 0x1c2b51822d64a2f9092925acb4a686156ce6b6252c927ac1a884265ab55452b4d8ad27a56c149e92d58bd58b1f18225b5b4945169a92db56a1395366f2b13626e0b1f1072507d2f8d609a5f1ad0a28536a6841cf490cde0af56289b20c13656a12c22866e26f5d80ad5c2af06178878a349d56883588f12b25162aa6945888a4ab67a53442a22a1145a4ab65a534889c2a11c2ad0774bac6735b0857894227f774bcad8a0a27d28425ca19c863ce6d694c449ba7b051258093d5752988a4220c611519e9ac90d6e0b59035c95324f60a4dc285333990bd582ef)
(k 7 5 9 0x4558aef15b4d9de4b55f25092c1462cc63e578af58be4232b574858bd51913978b163e12d9c8a6a772d06396ce5e2c557b243253b6284ae129d5a90524229cc788b15de28425b2b8a9377ab247298a2056a206b618a5acf440ab66f110815a86d16a9d7ac1d5ee1))
(k 7 5 10 0x5de022a64b3f0d517d1abf097708ad11abf648c91733f05946afdaa3848f2d94c2fd1a25dc21c2af09d3d51abf6a8f51eabf2bd926b0ae1d2214b192c65f2414f56488ab24b59d2ef14164abdc24a509142849571725f8faa42c34757b8420a792da73a3882a5d72ef6acac24b052a67e3bc415258cbe4749191e2a98fb243d592292b57484ead446ce5dee195892a3c6096247be40c21853ab577b853687))
(k 8 5 14 0x486b70d25286c94b91256ca3c96a0a3c50552be42956a4b5115485a97256cb5050f125882a228d2d88ad4511a7cdc5a9528347844c14928a554cdd3f09bada261b64a26c9ba95d2225258283e89a294da2ea6e535f16a82ae4fed51295a9524142e490d460b4f22337044cddaa1524dd630d94856ba64215a8510d9b9494de52b13d62b5f3fb2432460c4c97948d510d44a2ac94587cba45494d234a170850c55ded510520ad59fa5e560febf27a3f93d54a94c11922357e2fd8313046afcc99fc342bf37648bf2c953150c150811a8552ba57e294d50ad15aa4b54ff1564c447896217f116a83fb2429686bf8abe488a424fcbe5081ed4a2bd3b1564b845797e32457ac46491e3257f43388284b242972d51aa869eac90af92d72b13f88f12ed54549ba2b11708c12c4709631146c167693))
(br 95
(br 139
(k 8 5 14 0x5053ad505cd15aae512d7a87a973517293105451b2d4c5eae92f88cae44c91a10ae96abd45451a3c54a3a62331a786aa644e9aa812155ec90f12a454955da4244254af56a84254a4252746b5522282d58083d5aa74cb43b43e53ac511af51e2a574cc5926f22a0f1928f148cd6a5262a29e23c4fe3a53a3a474a747cbc4d755172236264b54ae57682e64b015e8889eae51151e21f29d62cc55e4554a08da88a562cc496c55eae964893a04848851ea9418b4d808990b69ad4b2d7a92d3d5da294f574b24a894a202a546b95ab3b17a2748a9d25718a74ce434b95da2264269e4b2132314f80a3c205d24249688191bd506506035b6a842a9492a0440a743491a0894ad343e9129d2348a85f8992d3a45454f35c0676a56ab94c69b)
(br 145
(br 73
(k 7 5 10 0x4717c25481648ed3894c7ca026b2224c4729d35f8387290917d92f51921d3376aa44a61da72ca480939425ead51b276872dde8b0735a345c9b236602769011cb191ea74c7d921ea406128d15e4064e1bdeaef6a83d592e90829924ddaa9184909324ed7aa36768b1da3b4769d3219d8a293964b74193559d9d2d5848ed0bed52bd3177874be4a286d989ca74b26332b)
(k 8 5 14 0x3144ea3440a6c4d99c40cac9c9822744e53ac5929372ab3d8a88ca646b2332513b3089dc9c9b4ece5ba3bc748f99ca6c4a4ae3a53a204a95142a6533b358c52753641c2360f29129549ac368e994a6e7213662d14576da5bea3292523bd3b3195a0c4a49b9889d9db95daa50f94d8dd2bc0c33724ad97cc26561844eb646c8d984aab054889b3649686b9c9b2f980af449dba628a4c15de4143d67ac541849d1add1eaef13262a0e721332713d93bbe022524a60b551bb0124e4044ea35bb091378098aaf1322658a0be9977949316121ba62890c15de9120eaa4249906d4cbbe02f54585e98b099583e932dd394828245de3bdd3219c8dd80c9c5e92182905418913144c97a2f66e26448af6b7219c84c97b2180bd41f4a224b2b5e8812026312b5e85ed5e026b6ec2536d5))
(k 8 5 12 0x1256ea443650548af44b4838452062a2d5c9154ac89ca54aed0b9414f98a8e9888e9958811da14ae9889ac5cd0652c90f90dac91f2d52c85c8d26ab94348d58a9f2c945850915290be5797290b25050e98abe48a92125b56a27f20a245f22f4a524af9748a7485da4149b886dbc74dde865de56c94044a8a574a1a809fdab27131495ba1eb0110982a457a10aa576852b742764a4ae0a3e5d29140486a26e56a8e513189be442bb42551372c45928d)))
(br 100
(k 8 5 14 0x11553822a9d2b55ee9989bca1a460d6dd1056ebd63e3b44c67241dc2afad9ec2e476a341321ea83829be9e544f543aa45390e3b6a22624b14e21c41abea27b8ab865e10f1f12620c538a52c9edc2af91cac528ed588dd5786f0dd2fa94871ea76ac51a1da8720e1ad056e9bc538869ec1072b82b74df2f5489590712aa535a2eaf9bc29c4560e259ac1ba552228d538fcf72f25eb90de4987712d9ba46a71ace93d81de6f0752a0a12f8ac1dda20a7b1374c65f2112608395ce497c1cf7156eabdc33b)
(br 112
(k 8 5 12 0x43d55de7b2432b12f95ac49d8610c3397788f42656d50ef2132b4189b2443dcad4ec50fa539d2272b12344688d28f2dadc5d8b191221228d10691cb4de3bcf96a829d13177a848cec4c90e9b13726f3b4984eac443cbc49b56472b8aa847793b08d30a1c4a9213bd527baa8a50f6ef0184f72377b55222bc1b4f2419428704cb14f22bced41898bb4a5107159d9ec0be4bd07098a87b24c7791eb11263d83db1506af91b5657051421378aabc358a757a467609b9b88395abc516325045dd527b8abbc578af15e6f958ef14aaf3dc1c478186aa7b7788aa865611e931067b57b56462023d853aa5de9b145828a184cac1bd4a0fb2b1ea8905d20e56b94389b04da14af3d8892e42da6c5ca0d0f2ba88a694b2b9dc84578a72bcf62468087d418835ca6c1c5722e5363bd072b43c565edd)
(br 106
(k 8 5 11 0x44c44cd66f7890982cac1ac82c2552375de424306128304b41825a0e12a90dd30642ef438830dd4e912c11bb094dcbc25b13378f612263414478ad2d8af41857a0eb6f14dc5c97895cbd5a21ebe24c26c25a3d5287096498af3da442c50ead9b892abc448a14e95a23cad469113b458a3d528741cec17dde418950fa419ecc59584ad8a4e9ed364ac6e8c595abe7615f3b47c4992f41cac7891a3c48d1baaf3da6e1323)
(k 8 5 12 0xad14a2128756887508a548e4b2b07a9ec8ca9656d90c5579056c8f14142bcf62b48d9d89796d36dd52be4238ef378ef2c50610e37a955a0a59298a0c537c843164325a7cec15aef2d87b3046286b77a94de152f50a958a1d072f9588d22e57a6d471732b06f48a4c10ead2d83155b3b05495b3b92c1c2833b16f92cbd1f2b37a95e22bc1079d9acdea50ad20d3626c4d8ef41a665620c2b51f4305f41cae76872560d6152959ae766f48a4dba4153920a930dd52a6c4198a47d36af057c7d8a2729177905252629072432f77a96562bc419054ae422e50eef1ba0d28d6088756a95373115e2b4772be0e1532508d9288358a1c9395cee46ed)))))))))
(br 115
(br 77
(br 103
(k 8 5 12 0x91a84ae1aaa9125869aa285cb395890f4b48692349496c350b6d21a272a148cd57a4347ad042b9250579ca7484b5522bdb39090fa2bc547a8a1a6b2126b155f5ab011292b8a18a89b9ee2235450c5562e5bd98c508d580886c9443512225ab3b091aca14a97287b1214968644542d51030d0f626309405aa2e74186cee723947292549d5a9d0fa5093196b54a186d6a8a509d9b672d556ba42961a80d05624850927650a32565f33908d2828586853cd62427f9ccedab010814690d96876a04d548853e1a9dce493b5612ad5ec5c4ddea4d5ca1cc574a8728d5396b6634e943286e51d21ba51a195c07d2dc55cb3b4c84d44b50d3b40874cec9110274a151a1ab231c474a0506570e93686d42850dac9ad3c9b8d534cee2a87568510a2a52020d24ecdad556a1d52c7)
(br 95
(br 114
(k 7 5 11 0x29c9ca74e113125b177884e4ed48c9ccd4c6a18aa24143358f878a5444a86f62248509d942ed98bc4868fb398b9ec2262e16b2ba24284912bb1e763649d42889374355173da86728d13b708f10811c8a69fea204e5725a7f12d434fe7b9dce62ea5)
(k 8 5 12 0x454df3b04eb5446c34aec70892b931112a18b894c3499073103152bb544553113a49d15a6c364a13b156aa2e8e911165162229ab722f3b6a845d1c5a849e8af952c4451d358493b90845aaf3b8ab561b011f22845393a8b16f151e27b7a80e4ae86a34809ea7c842a2c405133b86a65ba384812645089986a2ca6c5c78935808991314c95c849029d6393113aa145d6c16d122353a3f84895c368f522b3540a758e4c52329a7b8bcedaa4d49aa2a2426d7aa2c9ac5c214996e9f22662b0d11f3688c9b486a8a611c4de9b84ec8cf98ba457a132468fa67081868731fcb9c345361b019dc5d4b39))
(br 99
(k 7 5 11 0x15a5110e81028c052ab71aa72a64488f956a340f186946022461ae02569462aa50dd548dd2524ecdd70a556e086c55bab74c9291e2991229490ead4693515b2315a3d6733b08cb84a292c54868e19292515b22b3b13b25a2c34a341528a926a6e8e133adc56a34448a950454a4b15708454ee37515a2ce676a50fc3c0daad28842a2a9d318f50a1a3b74d55b845602dd069ab9298ab94728dd4ab6532af)
(br 91
(k 7 5 12 0x1e5aa3b4d5365221e415e6a891ea3e57a8690d88dee02061488d5454399f4969f28aa549780c7cde2f4d917250de22e68eed354a0a5a9383ea1adda786a87d1e48586b771f015790d112f151e1e6304a91e7640490944ae4546aa348c90d8a90178a3ea51da911aa4561a4667291c84879151414ede2a58fbd4de8b)
(k 8 5 12 0x394394c73b0a78bc8c21b012724e65ae58b89cb94c6b11390d6e5408464ba91428814c4f91462e9922e13b949f5ca45c8bcee02252d5203170e56a86f1ab013e98d62b51163a474c95f222dba494435171506d45b76760faad0fa4087d299b43c55a48be48690d878e94355a22add21e495f30d48a2cde085204af5b1e28a9f2590aa2153521a8bad835cd543143a69b43e90add0d3156ac04175020c26f0d53ec54da3c5257c83e90b0d08586c94809218ab55ba91318164ae788d51aa81809015a98c3c55a242d5808d548c92be49a842bc55a519cc5cf6bd)))))
(br 157
(br 156
(br 112
(k 8 5 13 0x11654ee2471aa22d7aa70a55cd0635496a94d61ea7d458df4f172152f53b87aa0dba5c62a0f41f62aa12e42b8428adade2add11a8abd4de831156a9ea2a47a77878b922a376fa2a4ddb3a0d3ec715a0178fe73b3a7c0fa72cc47ac70c7456625bdd25b58b3c6e95b6a8817a8818a92945d536788b3f8dd1f36f07192c5c5296f20d9e9f05eb74489694b502a53096c4844fbd5aa7ba18f90a3b55321f54b15989151293dbd542bf)
(br 82
(k 8 5 14 0x3c4c924ac11254092186b3c21489244ae19eaf4f88524448d14dec7192608814359e0e4b4a5b152458f351510e2365f36d0e2916391f24a9f12274b3d828d011e5b679a8656084566a3d50d25b355ed9d9e7f15b44a2a1f43ebd516109b2a2a7d078bd47a896384546fa7d4ca6a2a3ea2e02044d347f671824266648c6adcd6778c7d3eb721a3c496c3686608fe54c86884d4e6b670435ea8b23c3c1ea3d486a63c490abc90d9c9095f0d45d3d6e434ad0249c53e324dd28a74a34b6b11d2a09353f8913a51ac167a0c5694337952770f1448fa11538a448d1f582286cfa288113a7d1434086546d14de5cc72a1b6f1525bc54354c1bb90d4c62b531f22a662274fa5161b17418b990d28230a247dbec5cfe50c92a5a4b66a812d8d52ae089729fde2484449fdaa5361b170fa8a878a1b7144a7cf6bf)
(br 91
(br 122
(k 7 5 11 0x41a848913e9914218f0f18f1f44b546e8fe649150badd5090f4ca144c89740af443c7f4490627d7e8d0c94284fa0c87a3ec94487f182811321fd896aa24a791fb3843e5ac963a14d6b9020cba896a91a5e8539b436a251613ebf3da44368fe6093223499808994f83091c8a932608c34f41846917531fd7e7d)
(k 8 5 12 0xbf4245f8973fc044286cd152f0d1234295e27d225350d1164f9acfb3521a90c9453942578a14884cc349f2ae86afcfb150a15e8a11ad9211564a140ab0d64a243d9628357860cd4588634cd141ad7b0917a2c4b3c7e8a162a99ac3447cd654c369c53222d63153e81ad0abd1925e842d0427e3ebd35c3572dd14f4188d17e8317f35a68a72fd920dd3c90a1151f8b4dab11156e87b05d8a8f70d41a855e374329ba8520229eb3a0c31a9e1a890c94283753142c3442d3486b27126b5c817f31539cc2625d8698e8314e29cda1d220e1ac944a2c53512419ed221fca793e36a0c449ec4f88fa630d5c884b1d826b0fe0833066b151730d359145887f869d21fd7e47c45c0498a2b0d08350ba4d7210f6a784fc250d5f85cd9c60d3c2e53f1f35d34fad5))
(br 154
(br 95
(k 7 5 9 0x43460a1ad528e526eea7af4a790d526def51422849d40886a859229a6ec357aaf1ba375922752d5e8dd54863a0c8fa1af930463a1a435f28b1aa202d54362e7b46a4420d3e454609edaa224c11f2328fe8b1aa869167b4691533c9124248653475e8bd182f50e2cf1ca890718aa75027d)
(k 8 5 12 0x9f1d227d0e0c23fa7c5b3eac44e9023f83eb543eb951ac104896940d4c48a7d8222a911f43d68a2443ea7c7f6ad257a6b1ca0969119e309f55a1f4e9609153944889125b153eab433cfac138886c3c2b5d29f548a6a3439509389f4374d5488914fb04d620454b244563eb13bb1c7c8569c5020fa4fb5456a05821ec4ec34dd040c550d569c5924050d29a7f0869c55a4f8dd1e5227d5e94713f670c15693a81059729bab11ba4550d56b24569627f4183d88aa04204d6f90371562a868427b4e894a2b0d56b24b38206ce55426462047960829f090b2554e98c8b8aaf54eaf))
(k 8 5 13 0x3e45c867afd3264bd49699e246b94c857cb5622bc8519f0d64b943d982678cf10f0d7c87d33d6264ab40deb910aad64848ae53221ac91324354f64b1c2455a1ca9f58b3d0628ec90917ca657edd037b750a3a64a3054e13e45e8b2367892be440bd57ebd131868c16a8c10ad409aa0e27d202f55e9ac5e91d9e2f47b5f9fc15d820572b522354f53eaf4bbb04d615a9f1220cf92a4448a7d826b63864af45e9f48b9291bb457c8dd3e61a911baf51ca6aa1a7b5fa3419ebd86827cab2d21ab97282fc5fb7572c90cf94af5ea1722e53233d62e519ead23e3a65a143098a8cf7aaf4fe123433744897a2457f0d29e1ed9e53b9433d2d5fbd51b5121a2fdca31dea1ea3d61abf22d323956233c20cad8a9eac71ea394f5b6c359233daaa9)))))
(br 138
(br 91
(k 8 5 12 0x374496ce86a94a994d31ece8fa5437662748431ec374e35fb3a0c2557a988a54c452c3512bf0a9494435ba7107d5fd3516534a686ad369eaf638c714d3e83f639ac6aa1abf4f81f55e8b21a53516bf48d1ca99412a617d5c20d5229d6a1174fb5c85aa122ed1c2b52522a4a114e9190b546a9214c506a512a4f8d51db45524aba9f291e84598e47419f5d30f28a524a790890b56ae59c3555f4f4341aece21aafa79f428aa5868609f5456ac7e9b0118e2255e2d61a2a45fa463e252b3cb4ed0694a8af44ad5d20d69f0ba3680c75735a1542af1421ecbf418adafd1218c2057e8b53a45aac9)
(k 7 5 11 0x989648fd342c5da4365ae90893989d6784ec8cd631d371fe3e19f013e8c10fabf0fa1f6ba1f4d6af1674f94e4859e4b51fa69fdaa2946aab41ad3e26e294e29f6786363d1c4a8655a94a14f6a94eaf31b25d33513e29463c7c1ee8e7da68cf7489f33daaa91ca27c98afd8e1f4a525a9d0fa29a834e952c77483ea4a9f13eb5034b3c3ea7d0627d52c7116728a528e99988e550afdaae1))
(br 146
(br 114
(k 7 5 10 0x244d6b928ea4ac52919eed2525f9724845397e7b579fc6396a5f86793e4bb0494afd2227c948e6bfafa3442846afc3659e8518258b1c5f82fd1b6facb5643350cf2fd0a2265a2c458b1c2650a4b8b198ae642e1)
(k 8 5 15 0x46ca448852ae61b2d0f91d3291ea971f261a2b048695f16f1f5e91f21d1a11a5e9845eac43d6be2feaf5d398f547cb3b3d2e3a486adc7721abf42c24428a51ccd6294cf3f874a0c3e5098f8912961abf46839abb099aa742fc0f51f46bd56ef11da968c7849099a827d7a8533cfe2447cb042f53f090cf489090f942a44d6c7469c223e8d78ab42fde23a42c50615a1068946b566a23458984c77096791d7557848bfa28bf212788c73c5d33313e5f878d7d0d5bd14e2045c261abf17e2fc638bf4fa36bb4313e5289f18d5e212d507b57922a199cd53a21a4357e8b0afa1a6a375c2c721a7883db74869d2162cf309e2d5418ee1bb310a546c357e9f0bd27c7095952b1cd63b8e10ee679cc5bbc5aa09d46c344356ef15fa464347))
(br 106
(br 84
(k 5 5 7 0x18245c3c328aa1170f3f83dd9d3e8310e182614fb1ccf)
(br 120
(k 6 5 9 0x9498c7b08b9edcabf1823061e8d10927ac15792d3a54a484f55090f21e7f202649cc98a5aa5448c913e730894fa94458f64b512915f8a3a9476a5b67090d1e62bf1214b55f4f2ba7a88d90c3d06b7)
(br 66
(k 8 5 14 0x16a4c542af080992613d880c2512bf102528a73d8406431720d9e45d7e14e7b1012f4d6cf0a572afe6a7f16a63852861489ed7e8d1127493e48496ba480ad59e08996c254717294b95015fb84536629a9791166b13e7ac365a27c8b18e2fd168329c8091647ca5639ae424b428f4d13176b24f60b9649841da5c8ed649c247878b98f9adbb210596af0f989319a82c6430f3265a4c44fd1c55e470106b3db269b09c0845c84426ce1ec25612895fa7c4a6121ec585bb2914aed1622b93e63a0c45a9e425045cc84225bb097ac3c46894a55ba5a84597f2310647cd6dd90c06bab7)
(br 57
(br 174
(k 7 5 12 0x33e12304cf90b1c8686ea635f2bf1f848a533c708ee19e3d9f57f0907f14a8d90c368e9f1ba19eb17a8cf1dc3b8b913eb111a3bdadba17a95679e6423a467af53a18eb5cd418e8344adc96ac2e117a8d84c3c5b99e9a841b3cda1f458a049aa1c33d62891ba950bf5ea36122fd3a08390b3c27d1a0bf46c26fb3507d4483ec851ab760c044d45fb845fa36022361ae5)
(k 8 5 12 0x813da9c64881a288196afc0c74d427e6b0135c859e0799aa7d7a0c29f09f4897b350bd90d1486a632d1ed7e8d074c3e5a31d4717229c7b5fb9642e116ea388d2dd9217a70b3dd209f5f9ec588e12757ecf729230c1374cfa2cd43e8bf3d8b715ec96e8834d59f218082456e1a4e91bac946c84468b76e88d67cb61a0fe9d07d13e64a36eab719ee111a37464cc6af0d17a17e868bf5edacaa5c4c9ba87b17e1ae9b334ecd42de622543757a4692a6119eb10c79a8b943a261e12a7b64cb61381))
(k 8 5 14 0x44922a2a42c943c2a8d61ae8b01182202c10bd0fe6a6b6789889fa1a0c245ba0f2a2b766a8b1167b5fa344d45ed1e425c65ae121a33d4d3848d8490d0892957e33c773588d86961948a514a8d15a7b988b70bd5bd7e3f094f860a6e3853b2908b1ed5e18e8d1ed7e31d9e33cb714a8d11b0d19ee919ee14fc868e262678bd31d1b430cf7a863d0e133518e61c45b756b14aed3a64207d41c25eab7033dd32d8487489d0cf376f295a1c85eae1878cf47c90a340fa8d4197e4a44a9024a56a6357cd4304895c8811ba95578a6ccca69291dabc60902833eadc6797e949295ab86035d)))))
(br 116
(k 8 5 12 0xf15e88d9a8a8b3e52f509d4187f31c77429e30d129769093c445d9e7f86ab40ef214f877768cf16a13eaf5288367c861b4713a33d7a16ebd0fa0fabd1e23ea968231dc3211022a58e0ff5d67cb5ea2dc1dcc14ec844696f297685a94b515142a6832d0b594be431c8ecf86c3c2256a3d47ab1d1a2d45abd5c25143857b2115e33d7b2d067d15da2de1b81398cf15a57bb45abd44c55e15a833859e33c578ef2187cb50a25aaf23425296a25ea41adde2c9)
(br 96
(k 8 5 12 0x4688d6c84ab66ba15d2f210b557c24a28af5e873132af80b74488a987921528af3c490c3e8aed1ba2f5350c754c861e484bd4d4a7a0c9bb3e02f5262909da073a2c04528cf19ec727d1a4bc866a07b46cd497544374e227d1a4d52e2bde34594b94514f55b9013951753880bd4ed2524c52978b957e4a47aa027315ef1234b63d4988b794d74809013f901202f54f9cc08d63b96523b662f135d5c9b9ba23ebd7a86ec255a37490bb68e5449d1525e899a28bd2652add0f15e93552bd60208d9ac04528c6131639ad1a4bc85cb4d)
(br 91
(k 8 5 12 0x399129f07344b241cd0f98a9c5f829ebb878790f1d8b10b948529afbd4b3c353e830bf64ace184253717a852c3512bf4f9ec295ba638dd808dd31e421c25c98f0f293617a88925a6c846c8501a2b7448e8a27c36c3d4a17b097ad74e623edd2d4374c915f96d857b09132425721218fa7e52f50fa8091a3d532514f52d5922d45ec254b0d4b8c725a6e8a5282f563c3c264c643dc30118e2e45cc24edc0b250a15ec923e98c3498bb4264da4692dad91f91bd431e1e4352d80a95e26b086cc57e434bb8bd35c263e11648bb42f4c76ec2408bb9afea21177353e430da3812ab95e855d72856ec2431e3e31cbf96bd459e5a0d65e9eb2da79214c57ef128a3c4b590c3592121ab8a52663edd12e29457a14d647c2fe9f2d7aae45285fcb5eaf128ea78895743e94b458fc36034d)
(k 7 5 10 0x5e9eca514a14a9f8083c95d0a1ec0d6c996a95e27113e43d1a1f237a94ee0856eb24429e2a508526296bc54a0dd3e50a5723f4d48a34d6c70f94353e4359221b2d3d90d24643545949c43850d96b24d6cf))))))))
(br 69
(br 95
(k 8 5 11 0x12280c3499891246a1435cb2521a1f512404c9152e5918b51f5f3112223b64272870a462a0c920dbaaf29a5364e8aa461a3843fc54fad50f13d89a98e72c944e89d4c97b39488b5264c911a4ca448a98e455aae19886f09aaf52272bd48a891386723949d88b254222a19cf62053ad509da29ab111c225a891aae188b943553a1fdc21dcd91e29f5ece4fb5b0819189389d7aa649289d1de72bd48872b2464836a457a4e440b25c3231929cbe542444212dd90b54425aa91222242d570b941f8a1708814d4f9364919f29f5ece4fa13a7287b2db2715339a68f95e9f44c8a919347a68184aa9ace4536df257ca461b6b)
(br 87
(k 8 5 12 0x1eadd1aa35602951320a2f11e2214f191c069aa50e5354ad07d54d6ea5a694f54e52c721e5690f319150e2ad3969a0e29f246811ab0139652b5032bb50a4a4434d34d5a8ed29a94ab63218e5110b290d542a8494840a1b1538ab66ac9115a7939a39270fa1e5bb356a9333e46a922273353ed6cc60fe9f1d2ad14f56dec9388aab4c996874a1a4563335079489274f9f6735ba989f14a488813e91c0f5adce5021eb397889f2723c92128cd5ab6791af46e8b12dc4666ec9a68c935449d0da7d36b61eb3716f252ced518e324b1388639093c5ab67023a95e2454649a5ab7f5bd364683087c566a24474ad422a8786ab49c840c555b196490d0da1546586ab443486a46819cb2486c3d7aa7)
(k 8 5 13 0x4a99243d6a89102255aae11323b5e2214e17a83fce4429e301a68f10997ac3c4b47a9f9191f3d478c052aa521a708a699c17b53869fe0238413540bd47e3d87832c54354c2bd0a38f41e9f3498aad53e7d14a22a3b29ed514752a9ef10e915d8ac354a51a6939454f5708e10e19cd9c0f1a6a9488a9b0d37d3ea622a7d14af12650f91829aa586d4c7f123b3a7ef68308d80876a5522404e13fa9c3248a8d30f1ba6f4a8951159cd344f880c7e9b535290d3750f1329f4183554f25b84275c23552922ae13ea7c23353879471c2a50d570845646e1adc3cde77588949f4870e9a98e9ada1e4a46b4fc641866a4893d3e848c7c6eca6a64a49141a355ac7)))
(br 61
(br 173
(br 95
(k 7 5 11 0x246f9223350fa5ed749290188a14988a192c54142bd9a83eb3d3f3925a404182895b9094cdc29fae84b612e115da28f53265ab70c988a850a2bc5b9f453dc277131495c220c88a256e9f9c8911127d0fa1f49150cd49a8b7122a191b862ad528698838c9492d35f20f9a393f3109caf54a2f5231f1f6823b476cc4d50ed72c962ef1)
(k 8 5 13 0x4442750d4fce48bbc41853e20285b3899d0517a89fc5e8bd18315388ad64842542c94e899246bd78c644551740842c5d4a51d0128ea6c54856a81431548b55821125122a2750a1229d1ea48a16e263648c9091869c427271249f57b3508bbc4e213e9d10e7164a0c5a89d8c82aa066a728d510ae58ba9c649353d4fa244af203174289ab944953ead24abd9c816a71a188917b390c6859aabc3887ccd62211b2d5e9f61a514a2cd44489f60cc456cb472a624b62e8512d9a92511b3560ce5aa2747109d4353ead0f5849113d47cbb66a49421cfb351eb394e9176ab0506cf0708e12bd04384fe57c044555ec9318305123067238470a262ad50975ac3452824a952af14f83e854ce42154b2d12d88ccdc29f4194eb7))
(k 8 5 13 0x46a441c4bd3066a7d12d25abd3ec341225a939a1c5d1a1a54f70b5405ea7491bc45e710e24e9127f4f87f1aa1f34535429b1938d3e72bd8babc1151f34d5a9f404952bc52abd27299b853eb71aaa18d52c89e942c1728871e23f56a9c6a935868a89454a8c150d0ca19aa8514524b4340bc486aa450840a42a13e881528a170ce5ca0c28d11ad90fa8111992bc4a18c24b489238a146b543e9530d488e53e45b88138d1425642225c2d50dd7c8409c68a0c144addaa5917a7884c9e28138878a25531f1da708396226ab86fa0966128a18642d55b8f109a9856f451bb397c9f444861112ed54c353ebf0612855225b110e58c9233e5c3390bd0c27d2a8e345408a3d34a1869232474327325285aa77))
(br 91
(br 156
(k 7 5 11 0xd56eb249687aa15ba2152d10a44d05aab901b61aa51bb238788aabc7d0fa5cb74c61f460b753e9913249c4688d6ab04fa214c9434202992468fb250af52025050ad55c83c50d57d4c7a8de608894362a9f2322a689a0b1d4b4d24631c91c3d0a2e5ba54cc71239688563c554a1431518e22a96d4e1e856ab84a989723f235c886c7c4650aaf648790d58a9f53ebd)
(br 138
(k 7 5 12 0x1c257b1c3ea8e24696b56a622449682e163c3c6a863cb431e5a91abc524f9283893e89952c7e9b010bd9183d502638c7b3a54768996ea255e31c44b55c22f470a048c98283141248c215fa0bc4a2895290123ec72464d531a3ba45a97ad53ea7c31e5a536461129acb46acc4429ab23578a6b1dc2c9)
(k 8 5 12 0x12d80af46ab845c9113e582a385e9aac180d344d602385115abd448c4b496af63f538085ecd46a9315cb04869d2b50d52e45ec05825ac7d3f2706498e826e8c95e8dd09f88bb40c725769eb41609b2192bd1925290f53480af4fab5222d986a5c3e492b84355120e144b56a63858e264e191cb61e1aae110d3e97238b6463919388e17a831abe2225c57c8c70bd452b1e9b2d808d516a3562218c50d72e10de639aa5512e697a847e02b95ecb5928524a112959691f918891da9887acb5134124e21b4792be42d4d525abd4fc8d5e23ec9494608da23f2d64bd440415f4d96b25ea8512a3c86f23f234050abd5c90f11f808ecc725a0928328299a243552d919469a4352d5ea7d4af1)))
(br 99
(k 7 5 11 0x12d1ba1eab96498c15b254553e3a53964837a14678a0a04a2a99c54b1919e324a50a53ea5b15037a154b17091a290a204a51022454b199cb3ce220422ac940a840facf40b04c73524a6e93d7c850ce5091222465b6b24a4950af9678d91f24954a8524a3e47cc954af18b89f3a41cacf8cce4f960a3412d87a9672e1)
(br 103
(k 8 5 11 0x96b247aa4ec12627a88549e6a214bd96ba4609ca29442cd426b6791bd57b39122305254688ccc418d5f35ae901938e917a2f464a855e6320264c5d0a2b4a1a123e66ac124a496cebd9cd144d6724b55a2948894a93a6a6514a64896c050b415a92d14d27e4e3265ae90a556c949694a0859acb4fb395ec342028da28bd96860cc45acb4e104fa361274884abd7b35ae9091459ac0480af50a25a9f125a6d3e4e444f5143270a13e89146cd44894226a42943233eaf672d5)
(k 8 5 12 0x17a810c9528f95e95c26b2353e021fc4ca15ca0ae8526a0e9968bdb3a14ae7164c5c2f4f14a8d52a8288bc288de553e8a4a6a4524a222f9939252f492b566a5109cb566a4e667673f8afd44a8dfc30a2e2728a9fe624541aa7d5ece66b67a98c905e9d49c5c8a62e4f122b251275ca643c4a22e4fabd179c6469f1823049d938e51cac19a87cae47c85d308e93e8f1354ed3ca541aac13ca443e5721da6aae5223e4c111992bc460c552b674f92510add039632856e9943e9e2729443564e1f476b55bac14c89d2540ecc14a9e44e5f27d22a3d5ba45440b04f2910de3e456672859189cc8d02212d50d27d9ac057a4d417a72ce63245429d3a5ece66a811ba2cedd396322753550a159263))))))))
(br 103
(br 157
(br 106
(br 95
(br 138
(k 6 5 9 0x9935c52b14264a57089116ee13da14215ae528c548994969326289929f393c876a64bd3d88543442cc67e9b1ae0f69b7293909a4e4aeb5cba7b70a842f4709ed3e3849b2932ba685b394a9b76727d)
(k 8 5 12 0x1f4b6e109f7084fb84b6831222f98a4b42347d2fad5c27b1ea4c56e708e14f84056ae12d825b843e96c315c28395921142f511a2356ae11117087e608c1849f4f75d13e1b490a649f2624acfa93708729fc96c5c4c4b24b5ca0da4cc3506405214b40d2a5448af5d2dcad362629b39490a822665aed24231612e1109262e596c5c1841e97c8170a7cf6851c220d4dae90139484a02f5202bd1c27289d21ef5ae8879cb3125a76b144ea022750d72d748e3b9f92d1c28088d4b5cb818b8c5085628e53e83cc852ae14f9cc1429b26b2b10d5292936cb5ca2567b26248c86cd67e9b27e4ae52b76e8591ae6d10a3ca64214da3d51a4443d93ef596b149895d48c889eb2d62a6c3d435e474d368f54689f4c5ba950f688884a94992d9297a9f43e862cb41ed233f7aa85c339))
(br 110
(br 65
(k 7 5 9 0x8711aad21a4fce64e436ca62a16d1527f417e91514c184509e656570797aa7dc2b11093e9f24ac42a7dc2b521221d5e3d54215f01398a093f80a2495c2442512a1ca50a1e44968ab5252a18a88718479035d052b42a944487b809015786b0d6897aa541ed0a29f153ca8672b7)
(k 8 5 14 0x2129c8e18a9f48a86d54a1c8690e3c88a984fd2f4b716e873e92c2457a1f427d627370839ac45a9627d7e96c4066e3f61e12ae112aa91daa2c3e562b42d5c254c3d3e7b0f23985f24af95e93721b3f8082dcc416cf2a156a6c256935a9215e95e43c205ea8091c2d5123d85a8fd3e9b526404ad2f51a5f04ac0526afae89521ead2dc9695f848b3c8602bd3987ec0487adc489c24b451e461c32187d756f2b12987852c3d5ec74292128a70c24284fa28b2b50d0b292662a3f446ab44350a9a97313f2346af44ae465dc449421ed2b4a91e1eb79c84f96f2307bbc8c74a89150c3d526b))
(br 90
(k 7 5 10 0x892227f29434a228704697c7f9483da355221417e1e1fdaf155090f12349cd47cd3499a6e850fe43c94b5ebe51d4321f411af4d36c54fa1144681edaf2d4f96c69202a09018b92d536561ec790f6614fa145b9024f894a7dae27ca13f92b24aa134c5506e1)
(br 80
(k 8 5 13 0xbd3041eddac504868e839b8b787846c8c5bc3dda3a5af5d102628811ed6220c35c3c4a5eae15ba140be3d4d8e535885132794d4c5162e12d8438f7110af21e6a2456ee93d42de227ab8506286e91eae18782f4bef51ca888bd7a9e45e8be242e95862e3d4e5b39ae473924648d6243c3ec8d6e1f4811a4524d2577289b0911d24587addda0b6ce4f2830d23da441e4ba1e53a1e4b6ce4fab170c541ad6e122c5438c5af83ca4c5b8933cc86461e4489ac394be7b8788726c629ee6ea9)
(k 8 5 13 0x4dc9ca0c6b97a2128318e314e9424c72f9cc6b848ba47d18a792fce55a5b06939810ae9182e5b39ccae0c53c8d2ad15abd2fa6c4e62e07990ab57a1cc349e4c12b9394ad6e304bd4f9ac57e2a5889f869569317cba421642a1bb58a13e34cb43486d22a69289393d68213f435865ab1708bba562ee4b74890d852b768c717e5d6e31c98a2ac113170adc13f430fa3487f4fcc5c2b17e8b71da31c908f6955b863a56e15891c3147f1f46970cdc153237492b7686392b0d3153eac5c25f1da7e8c107d70ac67e3147b95b5c39495bb5824d470a058e15240470c852a475b9acf22a49ca0c5e909212730e76b1c3395696c6097a7b18a27cc7304b621b6b18a8504aba56e304be69909397a9ad1b0f)))))
(br 110
(br 156
(br 112
(k 7 5 9 0x3d51a4294c419422155227d7e9508a94c5fa56a610ac92553e730794188acc4529ad0a254989414d8a535a14849538aa848a1f4a122a52a6c45446a861e2543ed0494a34de6b54b1c4f8a11425f3d9150f20de838aa85629d)
(br 124
(k 6 5 8 0xc92fc48a86bd1fa31d5a435435ea1450e5250cfd4ea545889f24541a1c949598e8696d4ac91508d909d4f9ec136a11f53b2b1924aa46d335)
(k 8 5 13 0x1f4bf22a528c945682192fd2a4834f854bf4649230946b1c5f94a192fd2fe8222a99192fd4f898a6d1a4ac394b651682fd455629d0e54d89b5488512a71256f55b89b5f8ad2a421686215529f21a359ea2de8a4a9ed92154418a71524a50d2b72d646c84d9b54345588553d41b2714c89b50d149515a50a1c4f82bcad6e22b0d4da157a15abd0ad15aa117b0d95909212ad63a6c429422f45e94e1a87095a784ac0439b26ce0af095e89f5fbd51a2245ba0c17e714f8c74dd0c5e8afa0c345e90da08d91ca54a24a08bdb2880aa4af1e845a2a14ae394a94f8f518e86cac6c95341469ad4a26c8aaa4b713abf0d6548bf2a53ea5036d4c9f39af42fc6caf4e6364a963a342961a13b458aac4fb29)))
(br 126
(k 7 5 10 0xd927c5056e8d0fa5053621e7d26d5221ec75ba641ad3e2b44f95a5b1aecec91312d83ea7d3f2a6822be2ab10850f6b71093dad50210f45532b122ab54e83e91598a1487a544f9412631542aa58ee110a5696227c8513e7b10b0f5a8b118ead10a57891b9d1e4af9)
(k 8 5 13 0x4ac84b1c2a61aed192a398f230256034f0e1c0929a28a0a2a7325a4b47301b39aea643c908c98a8c9949ad8e1c2a111510af963a6c129a2b245ea7ebe4548a9299684bcb6e291a7c8a9f2c7b39ad5b43056a36463e66a968e110e570a156a3450a02959490918f2d21296884a027d59e535d398b718f2d0f5a8a5a256a51ec57e12c9a34e1aeca50a1ed090aea7e5a848c92b5db29548264c726ea1a8b84548991c22ba855494115369c4d9cd62a64ada42b6d38d2a347a190f2a42a6a2e1508b3a7c5b870d9edb2b08526459a9942bcc3cfb298ac1c8a8bd106b78489f08d95adc4f9699accc50d36425695bc5457cad508e5a1d16521b33f4adda4ad430bf48843af6128d256287454890910aa156a6df2424aec544b54195b1dc2454486564fb850d15a48d3e0854f94ced8a89f99ca55325)))
(br 100
(br 118
(k 7 5 13 0xa9c843168a1ec3850646ab6422f65ae906bcd55afd0b7469f24342dd06e99f8b71cb610f66f18a534d69896196cd6a60f915aa6d4cbee913557953314befdb79cc868817ea5c568d61ac35c86a650e2e3f45fcb4969537ed15023842365b174e83855a83cae52852a67483ba19310854aca5c2254216a6734356e274b7246ad7ec541ae8650e1aa9)
(br 112
(k 7 5 10 0x12d5f95a9f0955689f5f9ec2dcada98851ca8d0e256a553f2913d4a8969eca11293d83dce62ae55f894bd515096bd4c2534fd0d2718aa0d6a10674bf47e9bd5a81036a8434a0e5a7e887c552a3f552c72222562a0aa4acbe7b08520cc210ac539a7d5a9d)
(k 8 5 13 0x1237e86bab443af66a2f5ea0ad4f91141d142b457a0e5a9d628436424d4f596a34a2a422c49d1131196b147c8ad0be9aac646fd12a628b786923315fb81398ad26ebd3d47a89f444b2a229d62cb49f857d04639ae2e246c71121cc39a0d636f9a94115b2390bf50a4b44eb1425a8d2f652f51ea3d44ea96869ac3420cc58b85890a9d31e46fd9c8b715a10ac54f8569ae8758c8c2758af98aba42745153a4ad8e8d9c9ea18f398a8275125f1628309cba5623a58e5b1adfa1622bd0ae90e9398c52961b391fa1fa5f6387ece68b238b818b355f9523f44d68ac521a1c58b392d8549d32d35a7c4385f4484e90afd0854fb15062247e862a248596a1c31e5b392dac49092d2fc2fd3f3739844bf49f9321cd2e9cb14a986857cc53a7b8889cc344290d0f6bf9ca348690d88aa652e5)))
(br 95
(k 8 5 12 0x445ae4e5435e92527353223378683da8291ce5ead905a9ec285eb39968f513e28657150b596c466e4b49695c96a7c969434962ab50a125a9f9cbd652e11394e93e4b62e4552513e96ce65226e7b07b3e83da149b937969a58a0d27b54a7e224a48893995a2a4ad1528da494952b51124acd259536214889a5532d5283e8f550ce4988a98a862cb623372229e81a53f4396ca5c249492aa44365b3926e22e732532548886c944ea5296ce6569b1014ddc224b2b949ed1ae511a31483a34869b20c592d3d0b410fa4ecb6561f52b50e1e24c4092d3fc941fe4a50496aef259f92c628a52064a25b259596c3651524a85a0a5a7b6b8969072dd4cb288396ea66920e143454a65a7b0f68392d92a35caed)
(br 90
(k 7 5 11 0x45cbe48d06252f5252869529ac96561237a91196a047ca5b0d8090d054c367f116bb64888469ee521fa9f10e113116bac4ca4d458912fd1238892544652d74084fc44349123eca4496522c49b9ee230d54b9442901185064a61e1a4968e4611fad79b94d49492a5a859587b27c7cbf441e5687d4c5e71292a5b298a86f10f7e97cd71ea88d74a68f97ec553ae1)
(br 80
(k 8 5 15 0xa2c344dc544ebd43e4b14d8589029b24a60a361a25240ce44e4fb153043e93a4293f87ac5ea83091ca5ea91139163230ff379a9350b19ace47cc3c428854695337868f910220536b11020773726d63358aab4919f21633526a139469366f58ab40fa58ab5d33786894c8cc124a494b2b10fa4a4c191ce5ead913526e40ac62a62b5c24a4465b3926e9d62894a140b32d63a5225ac748ce44293ab17a8b125a1a562830839693925b0f639534ae522147d58bd40df297487b4c491db6729d8ab84489ae0aec113b6512535e7f41918e135c5b9536150c2dc1c609c22a52d83cac5e9af3f87bb43d497139628974dc4425d3615a9b88a05624d458a1458c4437b858e30418f1583b861e2233911a3843c8da4e62a9b12195d15629d1020df21468872ce1b53959cbe5b58b1e4650c909438aac41531583b8463c466ee5)
(br 135
(k 8 5 14 0x1619cbd4fda082165af5454fd0fd63a356217c4f92146a757a1628d0df0d18b157c89f0fa5b994a9cb45889b568852833952c344a89b10aa586a3652e909f28674ac4e641c83a867eac53a50c9abf5156389f26c588b142a3652e511a9c88aba431d066b9154ece5622873726efd1219ba0e31dfae51622dd2a4b44b5d2c762c54d24544187d25a743944ebf48a8b6a541a7c949fab7074a0d3e4eb14969ca18a692de2a283310fa14122cc506b109b9baa5fac7428349411f52ac70a517d3e2348a8851f6ba836389b03d3c9f42365ae94eac5eae121a5b8f5608c141f0e3f50720ec12d8b0ba446ac207f3ec548d83ca4585d26bcb4764352d35c5bd84b093a6bbf67e2a52d08d09b235830d2c33fa88b770ba656ed)
(br 145
(k 8 5 12 0x58b94529629f12b3b4e53ea0460b5c9587e98a444fd2db953f37072a83671ca769ea59daf259589a86bc5562e54fca4a1862ab5da1a483b0462ac5ca4e4a1bf47a9437ea4458b9492bb4d7408315ca3956f74a7c3a4f584854c1c54ba4a696ccb2b9b88724a7a89cba5fa5b1d23a5ea4ace972a6c3f5b2c11364f87ea45b2bd4e87a9da485d25164a1d2bd1ca5e97c4944eb94f5acd9e732b135728855ea7e521fae112524a2c5099ccb58a26aad26a42820eb73556ce44a982272d956a6dfae90be162e92155d10e3ece4439675744a6cf395697cb61214e5d2570711d2732b8c50f294ba4bead4db958e8d)
(k 7 5 12 0x2528d2944190d3f494a6d5ab12220695291aad9087d405294daf4888444d2434daa50da8bbf41b622c510d9f8889eb0d8ba529b58b943d652234ad0ad1b687295891162b8472bb4868316f29f22a27e232915a528a9112548dac588c3562d7)))))))))
(br 77
(br 145
(br 106
(k 8 5 12 0x395090d2c50f54250a406229cdf4889da24663250e61ca493793f0f248ce51522347256ed62839cb42462e95a16637316222a912632b428489f441adc48602b17a90113141ac43ea5648a655e22a9110922aef48de448d0c3796e15f3915f09489f57add1016296e275252dc3a4e64c4e92f8144f234ba58aad969174944064e1b4919c9393150ab77a8b72124e96e05948ce4e90e709929bc488c5428911a4809b4808b7d6e725937848b76e65f5ea341e642a383cc443cc855a484264f28316e911322057ee5429522522048392ba5112ce608af4883e8df2b41bd6720b72e8588b257348ad1554137a0c1ad32851390de9d419ca1ac9c8e9939bd5a810990c6910d2a0a0c8e244bf0d337379f62aa1)
(br 70
(k 8 5 13 0x374c121218f2d62901132bd256a16e88ccadca257291429fafc6eaf5eb3903ed15b228ab7429ea8089fa6345275223657afd1de395314082f5eb390ed50c6446656a0a6262d153a09d36a858e59c274bd272f5b3cae53250f5494c1508d924aa12158e4b53931c1eb399595c72a5a9994ba4408bd3a53a2127ace42158ee92b8c73d45eb74768c14897afd0856392d94ba61e4d46ec2428345ad89d5ebd43d672639353d652e9508588e95ece41b542c70e522eed988ed62d142f5625153917e8595ca64b8f08cb95259581e5199ccd5d24dc3c92d74b1d8a364c520213b2195b944ea1efd18a2850239652284e51ca594ec947a8f5272e594ba5623a4749cb3909ace5ca39542d9609672ced93a43ea1e62d6c2c9b243dd23a43a6127ebd4de810fd2c9b274a757a5b)
(br 88
(k 7 5 11 0x8912ee5111369124acd941a947490ead18a22e62a5cdd44880b74fa43d17ad9cc7e8a521e5297a43ca156d15d2294bd6c892b6480bf450e53156e9390ad968ad508ad94ba49c8f594c55ca8122a256d91b2e99292b1ca798785792b3c9033122a7d6e8dd2862b68ae915b271099a856a046ea0e4a256889e49aa05cb39083396723964a1f56574852657399ac55429d)
(k 8 5 13 0x52b1474adc3656e972524adda132916cafc13339989438a8bf07320d8e9948b741ba1eae59ccd4569cb1515ae9408c5374e54c89d76a844885ea45de1cb17b58a124448afc3595a1d235c6496bd40888afc5eb666e3d472afc454bf8c942bd9485693288c64889e4629caa1639a49b937b385e9323b6629143eb61b2fd3d4912bc6c90f244e612273454debf0e97a90f7e857c3ddac140870bf417d2a3858a832845095edd638444de6095e810dd5fa946c942bd4e825cbf42cb44a57ef51ea4ea84948c1418c150ba45f90a27ebf4e93252860a5c997eb645f8638c736a652250e02dd0bf10367878bf95bb4ae20c6c9da910fd419b220dd2574a3cadda8112217e85b28bf7a9c337127202bf7a88314ac1768bf1da5f92d012ce735eca43a58a22a3850a837eb1cd341))))
(br 106
(k 8 5 12 0x1eb170b78b95b9ca4458b94ad92b4295239442c5d5e7b10a8a949504549bc948b770ce5221e4959bc88b855a2b48aac5cb6b1112c67254841ac62a0c13dc45cb370f5446728a9119883d8de91509014e48aa847aa424c5fa8aa15c24adda18c6291550cac508509ee22e59b8ef5ac21515709db2b121446622249ca148a92c88a524952822a6340949262573da1542e596afc245424041f57f397a8509e495afdda2dc2856eaf2124950927b4548af5f20f506d42d04f72b2124ac8942c045e8d650ab652dd)
(br 136
(k 7 5 10 0x21aad4042b46d58b943a47b398a538602315ca3146cc04e51d2304b14ed6c0bf174e9ed0719272204769d29d1c32d4dc3bc77ce65a9b9ed5a2c458a32e9099242b186a322649d0c64bac66e7b72a843b68a9c842b660228a2a55b9f8a19b9edcabf)
(br 148
(br 149
(k 8 5 14 0x384396723b50da0afc749da3a57a1c2e9a48508af728bd1821fd7a304b62053a2748aaf55a2f48aa7522a176c945e892af51a0b792af45e96eed244769c2ad50ba6d70f0e18a9da2f42b52ed90bd438ed1db154ea864a494a3c544d55b6509d29b478aabcbd1da1c52ed974c642f45291ac7058c553556a84639ca7d1735e9b30d17a638c73e9153d543779c846ab4b7081acaf4a90b12bd0628b0f13a7b56a8459d7a728d9162e5a3c364add)
(k 8 5 13 0x1bb0117ac11198bd0c8a9ca364971ec4bb9632e917a3b4e51821a47d6ca1e36492bb522bd8c90f27276890c5d0f74af4748e97295ab19686c8e91d3255e9251cae92dc645b82d90ae9969335ec3d1a1eb3950c6c93372c357e15e1f57b6725a8ab1c5e88599c942f50a436720f99c9534163c04929de5895e2c62ae50c7a1ab5ba2421f53a3742a64aed1da74a16664566e631026eb1c590b71395fa35ea5e84bc3c5ea75da910e95e8817c86f4691522b25115409b56210ec70ff37232779bc3653d3726eaf3dab5436b))
(br 124
(k 8 5 12 0x4e656d917a76898bf450c95b34543457a1a8a92b3f48aa85c24addb0f24a2fd358a8e9578938ef8aa457a13a83284bd1222757aefa288aa858f1913945542122fd262950917ecd4a16ccdc123277e9310c695cd4959c8ad2464a1233902c55e9d9ccd40f69d569232550848bf45085fa1a8da3ce44e95a2b49150ca094195ce4ab351224c6729521a3d881488c756c95b23654524b0d5e82055a912023bcf61b250c3656b726e2730186af50add)
(k 8 5 12 0x58bf42154214295c3c50aa682c70f63d4465159ca85629d1ea708f52b45ea747a93ae1165569627a8f52441630d9aab542e90bf18f21436ca21ac521abf46890a5c3d5654fcacd3d2f0d58b965a4e4568bd40bf44e66ae5142234b641b1c2f5fa2bca12f5d2708a172a7633171ba729478790f45cf63949ac3d17b58f51ba4d61e1bad9a0af48a872cc64abf4084adb2bf17a7b25660a3428492a670f318e90e993c965625685456c3414e85464a4f642634d44ad06dd2562420f457d0e4a6318a3a57b2b87d061aed))))))
(br 149
(br 106
(br 145
(k 8 5 15 0x4fc9f9db2103e963297a88317ac574d143b462ba68a1d3599fcb43e9c2768a5386125152537477a85eb5d01bd1a41b146bac61230474adc5bb749b87d2f8debf4982556edd578dd2bc234dd849f57a38470a0c495de4fc6b5ba343e84ad9d6edd7a835c9192ba417d7a6093f2f4c11d8bd3045b9c36735bd5433915a16d42314bd3582cb494893970a85261aead1356b93970a850216a6918aaf0e59a9222d34770a85063bcb718a16edd35abc51ce11de5fd965217f459ca84778ef5faf45f89fbbd424fd6f493ec54378c5418dd5e8ef2124b46f41b856a35c830fa37a846eaf47783e9425f70ad4b61de5248acb496947a49bdc2b51de62af4a29c24262e22aa12720e19cc052addb384569b5da3adcd68511a1e4a4a25260b56bc2462a541656e629ad0a22a489ad42a9)
(br 95
(k 7 5 11 0x6f434384b67d262434f9454fb6922a2728a9f5c3371ae9c876df44c8fa9c9ed0b411c24a66e3b485a089ca2ae11d8612523866a7b0796b90d42d04455c337b2a843b5ae304ed50921428849393e9354293950b866f4927213930887d16527d6eaf49386bc24ed9a90915337c9c4ace62f2d)
(br 110
(k 8 5 12 0x514a2af4ed17a2447d8a8bd469153e66f350951da7b37adc3d4fa215422b44e62a7ca86e2242b74ab842dd261da3b6ca7b50aa412a7697d4217a7ace5153e9292526f2523b6824cc76a1b9bbc9c8b5506ca768f516a54d065205fa9be41b56ae1076d064ea3898d14b29db4112a0f29542adc2dd2ae110a76aa6ce6fb99390b53e850d149557ca42d8b757939968b77acd61e6b1ea4549acb450962f51f257d1cf626b2d0b70995094e5276c554d26a142e15889ad9d4f5bce6a683)
(k 8 5 12 0x6f0549bd22b74d42d8f50f5a996cd611a4297c4e4852a4be7b1ca70891214b67a9acde4e4748e94290d9c9ed07170b18a8a9020cfab18ab8652385f33704ec262e29a7d10a5092d48506e1a08454fa508a6c55f22b4a16bb866eb512d44848a85524349c9c28527a9c8ed629c3537c88a9dab722ae1948a90e19c9523d6bb411da386723b552272f53b6ba3948abb68b6b1290e18abe4bcce5425e9093b65a3b5397ad4e6b0f))))
(br 145
(br 146
(k 8 5 12 0x2b65e885a0a1c8cabc5897a2f632294bd5bba4a3b5c6c91a385626b872a349ab04b710a50af5d2143515744395174dbc0e319a296fa88d9aea068e574528e351074d96a3352a3411ea5e8ed464596a3352d8a09a49f2a22f6ba2d4b7428f59ca34d6810d72d8d95b95ecf2912620c8d2d8b17486f01be5ae14295e83628e11ba1cb5b51cbe8750b1c3b4e93085ad94b617ae94f8949eaa128ed75888557450ce5099a8289b283106e92ced72820e95ece51a19cd91b25158a86323945eba58a9d)
(br 116
(k 8 5 11 0x6ca722144b9628184af456897a6852ab4102ad9ccd632e518a0bd90a76ca11ad99a81422857aefb7ca68aed0469069d62890a73295b96f17b390815ec266af509721e6a1f4b3a8ab77a8bc8a984b158e10ae11925eb153b2d18e142ed608b3bd56e3254a2cf2d0ed50aa4232c94394aad2b92d1dac125a14a50bbc64b14caad348778a92bab4294fab7b287ab0452b1442b253e12d42ab44b55ac91ea3bd355692d4e83d0ecfaa112e1c28550c256315)
(br 156
(k 8 5 13 0x3eb6428446542b170c54214d66c84cc554229470c54579b216ece7d2ce84cc4099b295e2aa16385f935106a5579356cc64508af58458a66a7154eb7460937638ad14abf0c98cabc6b8ad296020a54eafc57b263254d94ae1b31927424d3a4647d6397c4e9922fc3eb1c9d9aa42a1468d92bd3112ed722aa158b9410ea12df2d4183e8a14395e83728a1455de3842bc8a326ca46b953ac50a6d9d6e21e5b8e52dce11c246ca6ce6b0efa08d92f51a7d0e14fc3b5b97aa1408c114246b153af5)
(k 7 5 12 0x13f27ee117a9fb746e901428e18a87ab84548a92bb76526b0af7283eaf5da205eac125a515ea060a368b29768a13645b9da52d947a8ef316ca690f55aa7c629ba3849ab7602305da8dae83d562e517aed0f53ebbc3d562e109d438b537b1446850a056a1f476b157a5b16e2dd1a28a7aadcae2bb0126b092a24d61329135849eb45409ad0a1da96a4c76a5ad91b2769ad5307))))
(br 118
(k 8 5 15 0x998ad274508d685a287d143478ac1c5165227456ca5422f4a586c948a8a94f44696f45092a5d828a9255489d454a9c88870fabf22a92add0b491159287d0fabf5baf65215d4e8a92f4f9c8d4c1caa1a4aa3259ac3c0d6bd9285eba42f5d23d4db0d90817f5194c95b25dc6294b530fabf608bf3045e9074957e9d182988c12fd3b53938c521a7d1923d4fa4961ab70a51b2d7929251aed93dafd0a0a55fc1c366a32507d50c35534117a494bd0a911ad792d24296ba2ea54cce4ad9948932f44552235d7f254ec64a99255f849522a10d792afd3b2d)
(br 124
(k 8 5 12 0xbd2d42f62a106454f69d10251d3a8735e4b190bd928bd26a87b049d868c507f9a8c58793515f4d8c85564ab4878419f49314558a863254c516329364a762ae9092ad5021359ca849c96b154eb845e90d9bb645e95e1f48342821653451375f9425789ba864f358388526a6b384a2a843657a9a84385e9268ab742c3457849afd2a2c446afc49962efa290f1b2bf9aa76721c3290e1949ac1275a90a8740843c9c3d92757ac53aa126a93893dcd0943c364add)
(br 148
(br 122
(k 7 5 9 0x70ce46c92eb51422f6724d49526a364a8c55625ea85d33727226e7b2496e4245bce47f0429be0e12c9d9c9f41f52e10a572dc838959c9f4de6bb391528a850de8a92e454a8dcc972c9072526a1f4830ec975b87b21c4690e595ece542dd)
(k 8 5 14 0x119212b513516f0f14a1629d50858922ad0b150a76cb190af24d3a2855ac97493713ac909f3eafcb287494f9cac53aa170c545096e0a59bc549db287d4e5b30d0c9579396c8e922a9aabe1e0c9b2abc6ca5c569493d91b258cb94435b23642866e878d70d1b24661f2574af4578bd4b952514b2c350a234848af2168b010589655e5ec541b283212709351ed5e6b15284858abcbd8a9f4df670849ec3da14a393541d862aa18387f17a8d21e852246ca0c5e9b251612708429136b579ac20ea220d0e2a251eba549fd4b0d0aa28f518687b10a54a36124548aac55e266570ae85455c2a1929091fc891b28317a2dd5e16eaf3658e6b0b7579b215f154e9f40b72b9fe4aa2838592325629d07fa88bd9a87b10a6b579537095e2aa122a1ac8adcd7a6c9152d335a9c3672dd))
(k 8 5 13 0x37442ad4ad1ea56ce43762a1cb398ca5abf07b509d33707a8d692dac5484294a549ae735387862ba66ec710f849ea1ba54d0956c3e729d1398086cc95ea8682f53a31dc2192e586ce44e8e11b263d05422cad986c945e8d627242a04b62825f0ad15a9d2f9ec4884296d5a6b3785bc3442bd42151a5b9ed060b17ac352e2c458b1c9a858a35eb0d64ba65a3a4b53942f5b215b3972d1420caf25ae16288d1935372b1c74925938e913570b15252a6e59ca763317))))))
(br 61
(br 173
(br 106
(k 7 5 10 0x1f4a1242a28917e921ae835d2b1117b259c87eccc245117ecc4709397a8d7889db2142afc4845fce5ea2fdda0c2b50b741abc9c883578bf5ec95f2dd0af9093f1534315325a089d09fa3abdf30f1ae1dead3785aa7d0635cc5212892857e2dc6bafc5b89fb5d7e8521ea916e142d75fcd5da3a4a939472ad46288572afe2e2a441b942167ed70e1379073927e72ad4314a17093f6bafe232d)
(br 134
(k 6 5 10 0x4452d25a3b61eaf10f16a76b766239425c8b11969f47293e4b4de14792bb61e5f0e56489f18a2c4c5729665a13edd09f6ec95f216edd16f0f768469d225dcb2d8ba0c445923b45056a64c467ed7)
(k 8 5 13 0xed1b24d4b63b61e2f4a3c44e51d296a624fbb5925f1628784b90f42bb592d72027297a12a5e9bad97c92d1926ca344b49f6288964a15da19295109448d727cc942b146292d768ed5e9f622bf27e9c9411ca9ca847691972abe6228450afcad0fab515a749ca1d2e57ac5c428c95e97eed9683597e9140456bbc7ea32e5042c3cc97e848b65baf917a3656a15a72a0c2c5fa729f6320bf39b965b111b22fcc11fb25a089fd061e21487af4394fabf96bb68a8104e45ecb442c5c8aa12d4c92222b632142bd25aad8b9bc989c22154776c3cbe3e47cc3dae4b4e12e21fb718cc5c8c89ab8593111ea768c52a71918aa17c8a3c66235d142589257c94588ce4309624b58a8ba15069d)))
(br 155
(k 8 5 12 0x2b42b62b1915a2b52a4b632c92ca2b65a7aa34515158c8c915a15b159aa86ca22b29a4be418b2108562cb593112ca12a9f2b44ad94f56a80c27d8cd95f2dd0f5589116a86a9d23d48d3e98a1747a8b2d550ac41a4a16aad6ba0d55a862a75929f56b847a88ca7cfa24484a32bd7c91943c5089f3ec45ca27c2553e7d09f88b147287d28622810be1427f3193ed570afc3a5423f4142b14e93556c55f2394b11cb398891516aaf15d8aa8418c9ab24e58ad243867311948d51492fa7c6a992354a1a1d942852e4d464a5cc617e5ab845f8b54b9253f2916a588e5508434be9f56c465ad7)
(br 95
(k 8 5 12 0xc5053dfb2d7694f1cb11c798c3962276a7c728e54b4fb1717a9c88c9db43968bd3952d1256ebe4509ae2f4f5142e53ec44968a1b5e4aeda2a046c91136443e66ed242728d92fa85ea6b8728e588cb4fb0d091286d95e8c92844b52ad712d306de43d527d76896b84514959c9f5ba3748789643cfae1111a1b5d6a4652d24a9112d4fa8ed71c277939a8a1e7d728c9444488714f943250fa709de4cce5eb2916a9287d2457a245391f5297a9291439aa53531ea9f8794f3bc87a9e254912bb29a98608f29517a3ea453e7310f3853e488ef0fb5d94a168254c4cbd43990a54cb6891ca3153e27e875d13e3d61a50a065ad5)
(k 8 5 14 0x3b55f0f1ea16e3d10aed87cb46e85ece4e51cb2d37896bb61f4525a17a7a84588cb4fb0d0c93189c96b530e554c64de38417a7d329390af198bd9c2454216ebd0bd56c662f4f0ad394fa15a729f61a934ba1f29072d4cde59c4c848a8682af15f4787b5431856939273538cc5cb654c163394e9252524ed1db24e5c31937929048c9652e9182244511f57a1f492bf55eed1f22d6526a8ba2a5da15ad513a7a97a3556a7d0fa2f5db0d4fcce1e5f1421da3062aad394fa2442de72395422f4e54b9f50209156848c962a54c5e9be72a14e828b398a9ca2847d6c8e57aac45689140848be43ec55aabd6ebbc3642b4b18c8b196c445aa4a811822c55113f151432d3255a25b1122a815aca52e2bc7695e354ed96d4e1e048c5511648ed0b3cd623451ca396223b458d15b3298ca5e8ed7))))
(br 106
(k 8 5 14 0x1ae54c8470870c46724d5ca35ce55acb4969ea7685a9f491272928992464eaf2be23446a464abd7cb744f6422a454c944296f2da09477cc3c4489f8496e4b474af45ed742f7030946890a0284af5ba17a8d212dd15e27cafa18ef1bcdda281d2f5a2d8d019adbc408a1405114488d18a652f6135d308c12f4212e95e97cb72124856edd0bd4690144ad40bd46c8522a19387790f40682b7088a027d5b9111c35da0ad46e90980af50a1bc5aa1444c44a1222314b7429112454373548578992de5b5327c5b95e305ea79159848c5428e97a8fd16eb7ba57a8d05295f67a084f9f457875252dd7add0e515e5ebd6a63d4608bd4898ece1f4e505eb15ea9177a867323)
(br 99
(k 6 5 9 0xc9428a154d045b0e9a9a0c708ad7495211b253f42b506730ad46aa63211afd394578ad2d8c20fd57cb50ae964c5c364326825061e850856e8dd316a6af18a46496ad988a11b22bc9150b764af9)
(br 134
(k 7 5 11 0xf91ca2dca127e232d16a76b7452896a5ea616a971f33944b2464a2e43cc934862bb496c453e21f31495f23e46c9f2dd1ca27e232d26a444a998b26da651f22365a2232126a2b6232d64ba44689f27292be5ba25cc94465abd0bd43c4b62229512c9749256e86e82be1f4342c84888a192aa5db41)
(br 64
(k 8 5 14 0x406a33d12a0e97eaceb7305ea7285096ef55ece47ea9a0b75e94217ab77ec8e73270fd5a8ddb28a172cc44892776927af85ed7420ebd80c9c2bdfa2ddd23f5221f4b75ece647351c28094d6e90145c406ce8bd0450a1ee97a880d056a3a43755a80d357a2b4bd2dc7e8991da48d9e462f62e2bd1737a145e88974dbc489ca2ddc33964cb4878e9a692343dea43c6cbe5ba42436613190f59cc3d822147e9d2ad1bab7648429a477a4e9f3e480d056a3b484b743bc7ac5d1a911da22eb791b257b45)
(k 7 5 10 0x13e4cb946cc24769f25bc3c778a55b82f4b57a11162a9496a46bd848a509f91b0496adc3bca2244aebd9aa5c6c90a36923528ad3e44953f235eb742154a4c8dd0f29f568769ba995b923247352144892342bb49c9f2b3b757ac92123244b61e850c95bb75da364bd7c842bf46ea7c87be44bc5ed64b4c93046c8ef6eadc489256e89177af6468d)))))))))
(br 91
(br 95
(br 106
(br 157
(k 8 5 13 0x534a6c84848b97acb4486464869a43e5a096d357b0921f2139e043d65a50c80a5b4d84896cac4a94a295eb0f90d7491a42121aed04244f6a17a83eda480d069a14a508294da9162bd65b3921ead83ca12425128562896a166243c98a725c9395ed6c2161e7f3e89150c5415d62cb6564b515182305153cc848aca61e21449c5592ed12a215062141e5c29510ab925205a966535d1333cce4afc553e7d49839907531ec4a8835ca2c3d92b1f05ca0d0b3107aa2c1eb5d17b154591e1e536565345ea4315252f59c9f4c22027322a9c9ec8a88090130d7539a6992931c243c5c8bef24244e54b01a68ad98d928544b74a38a54e44494b5d8f8f5508c998890c3cc9768369ec3481f9b522830f642895212a5419344893141850a625f3d984536027f0c9349da4e4c996a262ef1)
(br 149
(k 7 5 10 0x12d0c59caf4a6862d36731712626d415ea9a2f45ec3e2af9262434989865225298ae47c921949f5264a4f9454611730d5eb743092622a50ca61e49c94a843269a11264d35fa85a0893d055314a98d3450a9a98c5e5aed22a4d523247215e9494482cc8d261124b62a8522a4a56a93988792829122a29a5ec8cf2a0a14349238acb58a1239e94944bf491c5426af98a91542e1)
(br 77
(k 6 5 9 0xae851125e8fd28285247157085ec5de21faa11fa3f50a214a18ab868e911c26e88b91862bd4949dea118a48c40bc62e285de91b5ce48f9150915ec8ca6bc58b01)
(br 69
(k 8 5 10 0x1baf50f16294d91c0448e9a3d494a147ea2aed5c898ca522c91e23c57a3c5ea222b929af510a5ab84b24445ca166221491085a081b672917aa42e1628339ec4d5c217b15a681f87b62ce5eb231217085ec861e2f43193e3d4bd3f9411e58ae19cd4cfb5b0b91e291a6929649354a5ea3b449bd54912948bc6a6214ed86923244429212152a21512e1628850cedd1ea25255e464742c3c91923a692908e33c8dea0cf233e47a97adda9ce4fb6b)
(k 8 5 14 0x1170e134a2547182325124b5c281112224c1808ed318934f8891265ea7c62c045e93d8f9432930d749688f9934110264cb69a485ba4f49121270c3c39b2462c064623f611c3010a58f88986a7e5285048c95f217a1234d90ccd2d8b852c7ca10a1a493d77a4652f1142a38a1ca49ec7df2534818b84692af514d8f94794a94428aa7d6e8fd2532109545dfa7d15794bd5de122950794ab14878814a9f4919eaa170ce488864c450a1ea254915e890a72e122e9142d047a9175ebc49f9923d5119ccb58a3246938470a2e9150850a23310c3211f3150f95e8c570ce4fa19232667411115ed1c4fc8c24682243414b50a214f50bd4b4be9178c5eae4e480a24f9115529313269a8bbb4245f24b5318bbc63f5b)))))
(br 118
(k 8 5 14 0x1723c58b5b11622db228a909bc7b22de33b10a2144b57ac524b1f788850973e8894b4c132ca44988923e5ea5333a0c345e88986a3ef1b585eae48a9e23747b1723eaf6d74745a7c47de223e42a944f87d42a1a78af4e114a1c64b29b59472429ad0c78be43d51f17a7d5cd6d162e44a4fd999de1e26745dad361619689712e712865307090e1eba12dc3d74f63c496ae517439dc3c9aa1e2f65a4ecbdc594125aa5989354ec4f9259dd04a68712f34db593f9dcb58a3e52119d4210aa90bd2a633151b28a994a09414d5b28acc4a19488aa5a7e8a4c652da692c2f61e22e9f96de449e5a255261f5b3315c84ee4b210c149845a7d0b4d22a2f64b0f242a6d061b2b17a4a898d443d9cd0a4550d1162767b4bca5ea4c4255e26922a86cac7e896a55e219424d2af98aa2d72c9)
(br 112
(k 8 5 14 0x8cad442c54a122221632285ea4443ecd44d51191a62376335d5a90107d9cbd433a7c50a165a4ec912468cb24474c47a912499f45e8673ea862a7b0917a8711f57a4ad01215155aa2c1f4a18a87f14f43428bd0894c4f6856e8610c62147d4fcec50a6dea244893e5192627f52880cb450a4a216462165b3925a690da4288596b742142850b2d27e72f527645892c665629e4eb50c9bd8934c4a195891192851fe76285f22632b0dd4aced3f15409011ba50ce450a026328e9892c98af69b22a455432b2bca47a89f044d4cdadd8a8215ea594583d6832121f2d06b154d88892d42bf44593649b76620936ec54528938acac42830af443d7af98aa2cfab9)
(k 8 5 12 0x3c47ed6ca6ce491a6c2e5fb2b1725a8811e29b1e24550939314398ec53716246b650d15949e27b078a84c29b5ebe42e51618b5ba385e8fd314bda29735b9cc44908fd48e561f4868f138a44f6434868b926d0afd27686b144c97a2f50d62ce45c8e3018882564539d14afa1a78b14868fab52524a682808a0c9522bd7cb6413e989ece609332a2d721e2b91325a8b541d3e7d136184a53e92a12ba69f43cc356a4a48fa7de2bd0bd112b54d899256b53eb65f2dd))))
(br 119
(br 106
(br 120
(k 7 5 10 0x5a67ab5c3c5784aabd3e5128e2bcc19cd342465abd1222f64653457a2c9ca6e4a26c631368709b5ad3662f908d90a5a3d4de4944392548ce4988bd18b2d4fd6cf6225394dc5c48d3e2f495225222bca7c844554e44a1e1e09cbd5122bcf54adad1648d3729)
(br 145
(k 8 5 13 0x468a7242709ae1e2247b48d6c1130fad8c127e5ebf656222bd43c7a95ea39ec2bcf587a2c5e9217acacc35d1c2889294d498d8cf54468a27e87bd65a50419662b926a21e6b17a9bb1be5fa27cf513d6eae4bdabb2990a14448e18792924cf643d1645c24e5ae911a50bd656a925a485452435b384bd3c88927c24dd22f45ed24fb2b14a57921384526574d3ea2c41a6d6a0bd35d8d21243296e8579ec5ecac2f65620c914dd8cad8dd94c854315292908e12c3297a91529af50a12fabea617af517a58d43170f73f9582c67f2b4d891314af29a4a5eb5326c579653e85ea35ea45c385eb691638babd424b45e9b5d21436d3e4e927e44bd58b2ba09111d288c84f51ea12af56eb847a9363d4a3abdbb4d458f513eaf06d7e9ea8d087bd5ba18a5918a9150b8414e7b878dd0c135a353e0f6c548af6b739)
(k 8 5 11 0x41a7c54cac4d8ed263179583f553175acb40a158dac26d421f494a84b32b1162a4d61026b20a7cde26c252af0a943a84f63e5394a4454f970a52a12af31a9cad06dd15395939272857a92507b43a6b2103da45122bc96d4cf206750dad0e1cca515242c8442c548bafd05da2731f1fa10e7ba3cc44e45066a9c9ee3f6b2822153517b3d13d5e8c52f4628faa143ce6a72b7c8af15e4544aa14fa468449da7d23476842a462aa14388fb746e8852462aa1909ec4555e468e90b13e885375425ec550e17a8d1da1da918a86eabe42a1b5cae530f)))
(br 120
(k 6 5 11 0x4b44cc21532a6cc5ba48e2a43c928a1c561ea517a91098a95ba48e2b5b3d8a694b150895a92a438855c94721d4add10e2be9ac54590f1236ece536f9)
(br 148
(k 8 5 11 0x4b457be4878f9328142f9919845cc3d36267192a6f92467ca3445522a195af413f6b29a6ca2b2b8c82f4e32b0673d87b43885469450fb490fa8f9ed2e5cdae1eed27244470ce44e5c32b91bd41b2839588f9961e30487a5c85083959cd1a0e30f1528b2632b4f83eaa4852127aa632b1eab1087d4e561ea850854ac55027b7084ab845091a4ac9b5ed142f64a17b455292a17a27c43c3cf621e57452550b092720bda2ce52b38b65f2dd)
(br 92
(k 6 5 10 0x8aa8eed05ec643c8f59ccb53e3b61e4b4a6a628c931a0bb48c9193b52629a7d5ebe656272f54b46b4c43e5223b61f1f4da5c8a821673157a96236498c543053f41768af13195a149893195c25f2dd)
(br 99
(k 6 5 10 0x11918a7aa5b0f142dd0a125a8b628a16ec8c14a853861e18b394648a8795794110efd4550b0f11252b751628221e891071542bf452883a0b7536f913711)
(k 8 5 12 0x9b7e8dd0fdafa8f0f76848d1a9f8889b29cdd0bd1fa8da38c5286732314e21d15af842a9c9b5ec3df35b0fd918a69f52e25c7ac8d4230ea7a5c4bd4c4557b0f262dd7698721c212613eaf4215fa1952528f155ec643651a528876293927e4fec7255ec8c5e93f91b75f32b1ea4894217aa113e20cc2b50c24fb75c2142b52145366b39087926b53e943151c255e9add7c8f527237a7c3d65a3f49ec55f30f14a10a995343eb7452a9b157c8f52a296a143d52d41a1f151425ece5c32b35896d3470830cd61e48af4a689acb5c2dd25a386563850af5095a68e11199ac3c915e850b85eb3927aa68bd14b2d3746e9195ec3cf91232370c54f63d491a847a92a48d369109592b3ed362a0d65362aaf0a18ba9a8d12a50a15fa43c4b90b4d21e28656876ebe456e8e1fa21cf52f6475b9cc468a81))))))
(br 110
(k 8 5 14 0x9fa8457a2c15e8b4193615e8b26e9a29f2b15e43c50abc509ea899590f10eaf21e39a26768301424252b3b2eabd0612a95abcde2a72b2b28fcee1e6b0874195e9b94b5426c4dced063548537850c8c1933b359be7e10a1f9ac20c7a9318ad6c2a4a18a9ea959d8f513535d0ca1a995c14353958102f54a8be764ac50ca445495bd45f3b35b561e2a49dc3c3e90a834fb848791211f42ae69a43dc22bc990af879ac1455e6ca0d161aaa108357d0536f9)
(br 112
(k 8 5 12 0x96a154f09dc55194187ac54de276f51363150f231be7ea12522773f1bc284d6839688313f379ac48e56a17e9154ab24508712862a7a89ca149db5428837944d21ad4315142f53e8528449361b4faa11391f62a839dbd4454f550843c55232ee4fa9f3b41b54456d627ea8a2ae914a142631bcdb390852728337d3e760de34a2ca0a6e46c5968448839da844ed31276a9418449ad42d50a7a833b7a93b50a547a923958f59d896cc4449e4a14d850a242254264cecf935a15fb0f)
(k 8 5 12 0x4f93194a0c53e5243c34ca6768b15e294de47c4f95e839d837a9452a2df212b6b11527c429314aabd061936d87cee526b14213962d362e08750ced064a496c5d3b1454f6c7238f8f94ec83242a6a632357a6c6287aa353e24d350af8c843abe1ec57c84b5e288bd48ba559220d154ac2243c92936ce51596b2447d1a3688344898a3437a3e6d94bc44588acec4a9153e9ae530f0a12f869458a11e29cc7d37236aba404ed365f9fa0d1a11a2bdfa9b08362bc5f2d9)))))
(br 95
(br 79
(br 157
(br 112
(k 8 5 12 0x1a46ea12951aa4847db7a44469311a65ae50715291a1cc6b9ecfa971090fad54a94348892a468223425a626b95e5b391166b898b752a2f41647e7b3ea143887b0796e92d2a2945a92add989250851c54b2d6b87b26f5f2827a9319bc1cfb151159b864cd4389ec949657a22cd524ad746884c552b44441b5422a7cb55ae7b1376a86a94a8520ebd8a852b55157ac3cfa14af54445ecdc528d79cca45a97a2047d52ae44187b5287b1a8b9988a514a4a66f156bb565a6124a0c742cb48d2227d7287d6e87d21287a626bcb41f6124265a8512d4c44c9f6b62947d6bc55aa89131469210d32d888f51447aa3445662486233722a1a50b412729a9111a6622454a4451544cb58e2f4429132d11a1852a731323d5419c885848bd8a9f5aac5)
(k 7 5 11 0x1ba7288aa624247aa663edd20e5263e62b967211b21434b98b84351a10a4ba358a47c54c354ae588b24494f6434d22729d2f4929234967293093a288f8fb394e8448993ece4b531cd4255260f2934ba35baf904a9cc5aa948a912456562248f9169d9c9f5ba07b30512d713a455127d7280ae932588b0e72942b74182933987914516e54685acf62d67b3e87b0fabd7cbc58ad5))
(br 149
(br 94
(k 7 5 10 0x3e4dd22ee122ef11297c92376c1c3c8631f2efa2b547c8f93d917708e1252ed8389bb841eddef16a9841f28d6e94176c3454c8d3784892c76d4c7c9db23398709da4d1c2d51f24e62ef13d88d48ca5328f13e4ed384e21f2f11c245de339123848f18a9157cb54fac5)
(k 8 5 12 0xdd0fa1e32977b543791598a2ee11231e23089d459f65221e7d242c56a90d0f18ca46d792bb40ef3162ef16a892b145366ed526e51cfa43e628bbf5c2314318f13d890d0519a989ad347b91b5c548a9274c6504f13f44cb54f67d76d246e919045e92fd3ebbca69311c5e22733191b75f21e23f4ef91d345a95711a275f27d77ca5aa13531d3477a321e2d7141839f6932920e466ae2348c98dae2ae6329283ca4fb2311a868fb1776846b54235f225682fd1da12b357ed4ca488d2d51622ad53f68e8bcc43e4d5a48b5458d50bf071da505fa3f56b49a9a2e7d70a4c7e9196b8d56289ab5c1ed0ac5262fd7683f69ad51516b98a3541aa54b16ae63a687d1a532ed918224c578b5498892bc47d62bb49c9aa98b862f2d))
(br 69
(br 145
(k 7 5 11 0x2e44ea4cdd1262747aa663e24cf513a275331f7e89d2244e8823510a4eb15cac92527a87a9944996572126b99891110ae52921faef429eb4d12620d3a2368b293e91124410b5b4cbd58ad50f91953aa6832daca99486547c4cb147d7a86924c37a623f63e9d1caa68e52a515949f572ed1222e63e354fa2744e88abf63e3eae5dabd)
(k 8 5 12 0xb91f4428b944dac1f5ba8d10a21531628890bd3e9135d293316a8b52448c889adc550226ad51126edae52e1035d32819aa523c6620fa8a96b9398c1e4fa3169a21496b5d33350fab58dd46ca5aa2643ea744493ab5d05faed07d325ca13144d6c5cd35291529918a1c4b996dc454b95da062c056a72c646a85aa04f63547d1aac544cb5c31117a6a88c9f5da38478bb43959311448769f4215c2931c2bd6e8b50d53ed246e96a6abc4464fa49ddb110e21961a628354c3291e23098b273eaf5f21323164a505199883868278b5c6a9f692ed1ca3b6821da9d2e633111da1f2f13e8e11daf162af6b747))
(br 173
(k 7 5 10 0xed0bd77a4422a60bb5de2949aa5ab570a042d4bd7c93176bc425a9110a65123311e27c9f5de13988a2f2d70b546b91522af977915708f90faed788d71327d0f196a2248885444faef12d8bb85aa891da3b4913082f68e23f258bbb48fbe5e222a2f5220aa3f2228942d0425499268915e8bd3b48aa137d42c8c215da3bd314962ef10be0bdaedae465acf18bcb5aac5)
(k 8 5 11 0xf9354769aa7c86aa94b2354ed12af93ebbc394dd94894b75f2294f13044b9e317768731def15e9c44a8d70d27d4283e8bf4da483ea5c7ca062ee1078af5de294529ea7d16a3d4fa81708f52f48f90d549e2a50fa1e3294654a8576842904429de650ca5e96a3e5e27d6a9847ea22374613c5f2214a93c47eb5c429527e9f5da0faed184488ed3ebbc88a5a878c130bf5aa12d45d0ad570a243942a27372c8d922142a5130d14792bc5da7084297b47273171db2311291923aecb44de22242858b8ed918855765a49113256a8ed1e31f0958493978af5f2c5)))))
(br 139
(br 61
(k 8 5 12 0x1e27c9fa3c4495432b0fd969e261315223e442bf42655f012467c885435fa47c8fbe50d92a45b2bd050a5ae59c92524a4951aa92469692d72ce652e10854d8c5214a946431490d0e76f152878d14968a586c94fd95854ca42b95e4283ea852e0fec178a4c2a6520fa8fca5e225c86aa622a572bb4a287d44a022224453f2b95f96a25ca3f4b587695d332126b090557ed04425c276a9a445cb2d1da48c90b8522809112232d72e050a3e45ea76e124227721708c172c8c72886d4c385036b1c33b2dcb672263212774d1ca4e476c96864b49687d578892050b4d12972bb6629b14a308e514b311127da694d5e8449033196bbc968f9085a393952d342264a90bb44d8a59ccb50629b47808a525b310699892557e8f4d48b15e2d5)
(br 77
(k 8 5 10 0x895088128aa17c81f6628178b543e5aa1aa997eb84409c30111a1124e6528d7088d214428a52ae814e8a55365b390fa4a53106998cb51224a96a24a1ce502f16ab942a4f121aa5395da50446ce45290298ae5c23e4e11c246bf5010c270a457a2742f4be91404729f36b1f22629d489db270bd489ca3968a968e114b2d1ca94aae18abd4ac8e57391423b4286569ca750223e8152881102e502ca75024b4d24b98bc5aa6f)
(k 8 5 14 0x32424dca64bb4bd0729da8da2a5c63aa47c935708c972ce4648dad52724953970d04629aa1c2324e14b95311355ca394628e2e12a6d59ccb46494506549b94c97697a315aaf10d5062d4d926ab965a38414ac7709ab2d9c8c9394324a537b15e25b1da234c5494fd7087090d52850c651ae50e146bf5921db0d1c2fd3643c58a1e2f986af414286a44c910d4889d3ea6492a05f218a953e5255296cde38478bb4515faf90bd9c8e128af97e92c648bd488c70e59cb25c23047685aa75faf92da848c9c23c583311ca1fddb0d4984365a890fa4ed2d325128509d728e5648968d2123bc96b867221286cb64e2eb4d2844b4b2ef78a043b69a315e23144e682315e2f95e8913f49cb844094b2d142103311f5de2147c9f58af12d9bdab2b)))
(br 73
(br 157
(br 112
(k 8 5 12 0x8515cdd1099aa02b512d64885485da7a96b112423d542485af250a1928495026d14257968852545712a7cb1cb96e8910369de527b0ae0fcfa4b7ace4889250be8b24aaea727b24a4858e8d9192907344943531132511a2344b9c54a404db3996b94389ba9b8a1a98e54c448a8450a6e1e682d72d8295ae711ba9512d9c93998d4c528916e98f41259310a13fce41035795cdc246564ad396492572876a05af293d9410d7a0c95f31521235c6ed1e429690107b90a5ae5398e51eb2d25629a952632d29a96a15ca14a616bc86de40490b5c96b96ba242e50ae9e642d712224aa6d3c7f4129a7acb41ea913ea62dd9c890d1c6e9ca1225d50dc4729fc1124d52848a841ed43372e850937a0dd43c8a194a835f3e92d36b5e2ad5)
(k 8 5 13 0x4b5ca222e534b248387299307b2bb4514b5272c96e8c976be48aa729890d808812569d455923e5317684c93144a15ae45457abf231125b54b2d72b542728ab9472c459215d52c5422e4a64b75f25bd5f1418a8a29f32578a041a6be1ecaed90d93e972528456528178b94c9768a3922f90a3a95ca3e5bac91923252d6bbb66a7113745492b65f22948aa14bb88bafd0d352a69494d3041b51622cf74378b95da22c7b045d1e522952996b9496cd5aa7f03e922dd04e496614e87348a95f2145252f528a4889d1854af99cb744a5ea1ec9712f2910d3da9622e564829473808a29cc36a625f6486d145309f522dd0e63244aa1b299689d4040e665488fb2191b95aa20f2b0f69725644a943892d4e92e1b29d42b5c4b4f525b816ab25da8d))
(br 145
(br 149
(k 8 5 11 0x12524a4c672dd08abbe720ba9150af44a5cac92ae1f6526482667e466af256bbb43b5325ea6e2f5374682f68a8aa72f917a2f6722f62a9114794b95de28eaf4c4509652d315284fa992f5fad51da4266a485ca107409bb350ef204f62f5f315096a1476192a14a4f64048caa2c74a51ae59c84aa844e5ca3965ac7262b97e82e94222a95a68a4ca476d84e2d79287ecdc9ec84909213e9435d0a10f32172a54425022166eab85fb5b5daae1)
(k 8 5 11 0x5f25c2fb841babd7c836b95da3947e9eaa1708fc768c9222ed9495c94872ce5c20be30b84816a89c394ed4086e9cac91b2bd1ca55daeed388d57e8b52447296a491ea5a98435cda35cc240b55c2771aa28729272e1272d572bbc1722e5dafd2622e44c9428110b3176b55920f6d51b49283d8db316ad7c57c173293ebb5ab15729010faed12239572e11721ca811c2a19cb24bb921396bed51aa808708fd019383eb648f9cac91caa1b8417cfad59c92ed68b))
(k 8 5 12 0xe194b5492921193296ab749aa32a88e11ab01ae838b864e4dc649c2519c8bd25525355e2f91ba395de39477bc69217ad5116c9888dd4d4295e25088d8688b6bc943767a233255e88d3bdab297c9eca4915142274a126bc5de1130d24add092bc4ddabca48390d92a647e8dda6b244364a365fabd0bd6e86f0fa9d1325e9152f4fa4ea9a5978b55f2102dd3949ba53150a5505af250a1838a095d8e27b151ba5aae5f2fd262a08f92846f9bb55c32b)))
(br 61
(br 106
(br 98
(k 7 5 12 0x89404c91c29128e325da4b5c261112142e16b895808e1112831c2d7404c35d07a8bdac9e4405ea35dda9916398b26423241eb214cbbdfa29afd222d7262c996896b86128502bd5e5653602285ae2924d2934777c542bcf51227aa643e8f548af5de404a129b3b4452d096d74b24892d1eb5d1ed5c509013c90948a544ed6b4293750b5dc339)
(k 8 5 13 0x25494a8494cac9dcfc508a52569b4cc549aa5211b29648193d4d71ae8d26c98bf5328510a7e8999581553315648fd2853f43c15e99988af50ce5de132fd2d48090f4c4b222a5950a15c2a70d73b8155ae52b94ae458e53246b8c150a56570a2c45cb5f212a73989b384488fa1f43ea45428b8a901132ed23e264aa53a6c96888b96be3b47d4cbf42969a26e5226d321caeda4896b9472a732988bbc8084cd04d78a879376127e93135c6ed365ae142a240fa896e842ca4c17681f612534bd9c8bd3d51f15f849f68a60b746b9f264864da55d94bb51a51c48b2445d34ed7e857cac46a44444f53eb043b496914f594a847e87d4285091494a1522bd778968a52cce45acc44183d244ee7d1223e9a44b4ee428855ab5dc261))
(br 94
(k 7 5 10 0x8d10a7783ea34ed3bcc26cca48890125c769116cd14ae8eda29358a0c537a34284e137a447e92295a5cc257c18a55709de6ca5477a154e731da36464bb42133545592164b550b854e2443b87770b248392d64a22591b24a4c976c7c9c9da889f4c281)
(k 8 5 14 0x115444246723bc9124a7730b743e83eb062a3bc83429254ac4dabcd73d4ae23e5095e60c54779366ba1502454892334d1828aa6488862a2b3b7c842a6d334522a125ca106994291f60887c7d521ca852a51223f0f22ad730ca54aed1ca7a8a1222466bae53d58a12af50e5a6a7b11528929ca89125768892a5ca2a4a17a95c406224482a5db3b0ee6f2ba96521caa11da72a14f52a2286ba4c4d752c942d5ae4a48972c4421446bd4c33940b840d2af728a508da2985ba08ad353d629157a9fae116b62b9498b741fa62cd5ca769316ed14e6374e54b4509cb39408f5272dd14a22d2d88b9496bb652c9)))
(k 8 5 12 0x9b6e8c50fa275229b24a287398fb744f51a80892a7522d95ebe44d98a2a44ca94275fa62a0e564ac9b72bb411ac55e93f0915ebe429d02958a71cc92cae5225a729a58e8d9d872a347ecac7a9ca7ca045e92b4694e284ae4b4309cb5d454369f33940ca49fa62b94d863a347c911143391ca8546b1516e11c26281f4911f29570b157a13a3160222a817298c4c415a853aef09957848b157a514e5252629da730fa48c55432b4d8708775ea445e8b3471de7091b3117aa10e54c42c9caa14d8774a4bd17b473953117aa148a74a6890cac30a45c2085adbd47ed1c7ac04f91c3154c82492a4868e5f12b015eb1516d5)))))
(br 107
(br 145
(br 61
(br 106
(k 8 5 12 0xed1211949da850aaf21247de28d13526a50c3d1a1398a9f44484a53aa17c94522b4778d245362a13f39b5c7c3993994c45dec11154495f42844aa6f11e2a710a25a852a6f1af97d1a03ba762a20ca712d849dd0b0f70ad4122e19c884877b86726107cbbcb28553921648a2be431c5499242486baed22a2b49c9154ea9ddee150846a9cb4c948aa4a2d3159ea5b6b12d329445e6be2743e8ad2ca455e5ac490b2a742d341f4a49311aef6851692c84e6da5942cad5e13a8510b4d0ad2d90b6b4fcede2c5)
(k 7 5 10 0x49bc478a94498f14e91f276832c23be3ef152c542953a6c89d13ac110aad24a12f158fa95e2c509d13ab52b62a4542155a12d4fce63e2733d2032d13e224b21a50b4d57b15e2c91614e89da29355792923e8d252789c55a47c486875d24a18ca55781950b4d2b53ef162bb426a9d90877a758a24a8a9154ec3d6ae1))
(br 149
(k 8 5 13 0xd5192af1da6a8a1708f915ed5a3bbc648e15a8c522a74b245c89d24ab92d9154942d66a2d64b4918a4553a455732d4289d3145698a5b50b84a28e12a55a49492bc58a38572ed8785cad45c98a2756a46cb48a9157485ad064aa10b98a98af9172ed77a1c8a82be5b396288cc55d21def10fa253193bd5a3bcc94ec542148d21c3ecede2c57c85696a778ad54ba4358af2169a30485548aed25def16a84a526ad0ef2c4c63265225cef96ae4788f96a89712ea996b15da9f)
(k 8 5 11 0x12531462a344952e3c58aed28abc878cf440a5a5a91b45288b52345796a2d460c7d1a51a688d4cb544b56a0eed55489ca228d2258a4545aba66ac922a628f10fa78b1415da1c7de3155282b66b150e98a874c563ef164854ae45c8b9588ef4543c4e9733f76854b541aac1468ed2b4bf1f07164abd260e31522a4e58af10ad8a88aa4ac578be42b4c14688d2d42e552793183caa46288d15d52850234ca8554cfd062d4c5041b04ca3c4892b4f28d2d8b50c94b5e2183399aa34c511a498ae324ee1dce94d6be4e63ea935b553f3b)))
(br 157
(br 79
(k 8 5 11 0x2348506125a3eac5d208996a35922340a59b9fe2a54ad42d88354bc652d50e246841a144eab5fa0c152c348693d5455a8d1aa1a4a592ae624a8d1ec9ca152e47c8f8a59cdbc7da8834c551f0fa8fa62d59bb15e2f903ea962a2348522a1350a46a0c308718a92eb910626a5b8aa744fd0a49496c041f5aa24a7194c554b41222102fd4452e2232da689aba51113afd98897131409a45487f3e902858acdd6a1849d3142755a1074eab50a2049d5abf42e65a1215cad5fa1fb3512a4198eb94ec5592e1)
(k 8 5 13 0x2348502cbc535468773c5524c45aa8a122c19ca34a98f8b522a69284fe2a427e7f5acb427e8d1fd6a1fc610feb14293f27eb154ba622d51fa2c62a3547ea048aa961e2748ac340559ca75faad649b218b394949287f125aec7e8715050e3ec556b241fe2a40847e2ac51fd5ad578be4588d522a54d4496d0c6abf61e43c496871f0fe997883c9524fcfe29429553413e61ed51438f8a521ead6abc58a2b446c3421562568a120d52d52624fce9b981de421dd5a85034ab5fb1508d56bc4b64bc7c3555210a8aba440b55621aafd5c945153211ab29172a29522a2fd32c544e92e274a89c62a355533556c3d92ed1fa708e1af8c1508af0b6c12728a88ac7e861831f6abe457883d7c8fa5cfeed788d50e24bab4e110a1da97468ad7e88acc42a5aaed11a788eead2fc7c434ad3884ec549ba1422e2aed7eabd9293))
(k 8 5 12 0x324354c957cdc4b8f16a9927b1de2bc57b241153c69ac957cdc9fa5df24ddc32b1f219349446521e2f91924e623293d82b5e3491e2ed19276c452e38462b24939daf112788a5eb6192355e2f91f232526e10f1a49da979581167123e8d5ac342b5e216a7f3d8af958b516a8b888872528b41b549c95d5a8b516a4995840ad43f5922945f5ac440c2d5173119689d315935b418568fd409ed2ee11122e5c21c321132f1ad9112232d1e24652d589ec464f1a48b93a65b2b4bbb6a69f)))
(br 112
(br 79
(k 7 5 12 0x2a43e952dd1525f135879ac458c9192f522a3746b54cd6568305f43c834584b95d1c2f92b8cc5c235ea1ea3d4d27d0f53eaa47a9128d2f8fd0c598cb43d4a3c553a4e65b5b0f53e898a15fa6907ea54d2275eab9137428736a915225eaa94188ad9c4ea0c42aa5922828ad9c7aa0c418b399222492a36e2f535aa5bb3b)
(k 8 5 16 0x43c7298a8d1fa6a8a9469492cf413bc74cfd0b2d20229e9222a5f11aa79681642ca9dfab15096c8383f5413a662b12f9153154e4a8e525ae92c238bf4d222ae91354c942fd282589dc7e8954c8c546a9cb625492a9c348953b8a118a8d5396e7f3b11a3b83f4e9506628518a690e53550aef418772329d508dd11587cec7294a595ca2c2147ea8434936a92f88a93142cb4989faa110a3f5424daa43e94a1a5621a53677878a125add0a158b9450b15de87152648c952a7e08d35b243f592394a70b148dcaa10fda0b26773f37c5c3248ca94d68b89bc540da952162a46b24dd9d92b091395422d2916e8b4b74215726964cee7e49435656dd1ba4888aac5ca494dd1ca8a952a195c8dde93))
(br 100
(br 157
(k 8 5 13 0x25448d2645cde20d3ee513e47df2dd26e2141426b42cb49c9238aa75ca21c43a85ba2843ba744e50ae95889503783d74ac435a965ae51f2dd38cd47a83a62e5f1068514520d0f39728e91459c9f2dd56a341069f45cd621c41a7ca68938ac8dbaa91ea20c8510aaf4481a53e43d0f1f7c8552348510a368853489f4eab64644435a2449897231679191b812224389341c90c8d5e48d72851128891f1aa10ea1b6abcb991ce5ca15241a1c8f94541a7c50a828fbe5bafd)
(k 8 5 11 0x2321527497d064b47cba4df1711a2628508342b96220c6f94444a47737a4e8e15ae90af6a846ab4770ef5b9cb743b8775289f5c89f1bb354655ee513e8a9ca47c930ca3689f42b955e10ae522a50915215d2ad0558a861155421948572842ab5d27743bf6468b0ad1ac50a6b47548448b92bd06dd1196ecc4e915e53a4c05f7eb954239441a5afd10f4b5faad74a1e4613e6b06b3d4de46448e72fd57b941eafd4f88553d5a13a41bf53157ba62f2b))
(br 106
(k 8 5 14 0x10f10635aa446a2d111fa2528b42a222a454bc53749d1c3b8dd1e31f2f8a924458b947eabc3c5cb1f9b8a922a78d1c96cd5111bb3f1ba3c58aaf4196b2730d3c44692d0ee2a673156ecd41d2c5568fd3b8814d44b41be61e3f46eabd263f4f103eb766a0faf14d4fd7cc3c7e82bdbb353e42da531f879ac9a8c57c8850d6a915ef96e88510aa978a0d3f3b0a93951209162a9454c7c4e4534fa44a958a5b15e2a53e830a95294798a5a2942354ac5959bde3171ca2a53608178a6d5e2649fd349f8c52965a8500aa7d4cabdfa142b17788d5396c948628a1bbe52ad5284cbf4c557a2cde0a978a9c72a8e1492868f2925a1f5ba50a6656ef49874cec3e890a9a7d9d952f11fa54b740e6f16288554a3443cb63e8c518a8b57a0d3f23)
(k 7 5 11 0x10e5383e86726aad43a862a2b49c9fa8d1f5d23f5b32315a27443bf443ab64604697cb6fd22a3f4a1a2a1e1e2b43f55b236ccec629356c92309b91c94d9789371193b8873e972569372301c672915784da1d5b3b6ea9445815b3b42bf4918fd246c59da0e1e3f443e76c1469390a5319263f4ad42a2c3f55e24de2294ad42c8c1c5125689a87d949e26f09157c3cd615e8541cedba9f)))))))))))))

end OMA.CellHiera22a54b8

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H3_R9_H1_R9.H2 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 lit13 noRed noBlue
  have hn : ¬ OMA.CellHiera22a54b8.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHiera22a54b8.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHiera22a54b8.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHiera22a54b8.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit7
    · dsimp only at hq2
      subst hq2
      exact lit13
  · intro x hx hbx
    rcases OMA.CellHiera22a54b8.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHiera22a54b8.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9 | hq10
    · dsimp only at hq0
      subst hq0
      exact lit0
    · dsimp only at hq1
      subst hq1
      exact lit1
    · dsimp only at hq2
      subst hq2
      exact lit3
    · dsimp only at hq3
      subst hq3
      exact lit4
    · dsimp only at hq4
      subst hq4
      exact lit5
    · dsimp only at hq5
      subst hq5
      exact lit6
    · dsimp only at hq6
      subst hq6
      exact lit8
    · dsimp only at hq7
      subst hq7
      exact lit9
    · dsimp only at hq8
      subst hq8
      exact lit10
    · dsimp only at hq9
      subst hq9
      exact lit11
    · dsimp only at hq10
      subst hq10
      exact lit12
