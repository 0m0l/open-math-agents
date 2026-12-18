import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier473285ee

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


def rootR : Nat := 0x2100008000000000000000000000
def rootB : Nat := 0x208228248200000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 87 ∨ x.val = 109 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 123 ∨ x.val = 99 ∨ x.val = 129 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 126
(br 135
(br 103
(br 89
(br 78
(k 8 5 13 0x11b2a68d8dd2051d39dfc24b539793191d9c195094286732ce64c4ed1e25332e4658c424ca14cf3530b5a98dd3ec565e2b55b0863ccbc56d2339ce4918cb374fb150adcc64611546d32409f676f1ab9dc9d92dad8fb496ce28a65374389e43c8b51d27939ce47691d74c548e91b9dbc4ef17125b387887cdc4f11ba89d14e63e4475e325a9d9cce0dd1f34599cc48e8bd8aa67252820b5a4cbdf31323c9c44d0a226855ea3a0e21ee268503da5e8189c55f25a83e53538c343e6933109976a628ec95e2d70245db1d1db453d8752044ec3e50b45519bc8e8757c91b769cc8e1f2a31025a8fc2149a9f5e216b152623e4faf11b9ec496a611da9bc4474f90757c9f4e69d94eae3c6363e485217150b63ebc4f66f6b8cb0a2be5ba205453ca143a93b979113b43cbe4fb150cbad92576bc4ef37)
(br 76
(br 66
(k 8 5 12 0xff3c4245027897c979e2374814bc6e94926cb497a82adc5e8afb0ea1d478ab225af9a2936b66ec34869da5552346de3012367f91b112ff24e7f923c0bc4aa4bc50646f124648dda48c44ba59255a2c944bc97d4d027f8f954c7b438810f67c9e5ae09fa989b3761b2f93c4c1dc89a29272a43e91222f3b2fd15e228af9236f11f23a9cdba1461ee36124a65f0d72f9d4f20f9a2a8c8584da0c6c3aaa43d826bc67a134fa553792f1f44fbb496a4a4d5e24d4eda4892d94b2bc6824d0f13d8de23a24cb37)
(k 7 5 10 0x364b29272ad149392f8ab242687d8a89acc4eaf928a92892c2eba224379e64e17c3d934859313dcd4808a29366f152324de6a04986d968a2b6d998995e2bd08727c4d53f15328247019a88ccde2a4648ccdcca7d78bb478a5e1b493952405e212f989e5118a9f48a26a98aa45169227d1198c542769f98959b2bc4ca5247327298c348d8733ebe4eadd))
(k 8 5 13 0x3c840d16ce25a790fa3cbe66ead0813e9191f5e2b52ca079a2cde0a7685148728b2737a04863242061af95a9530b280d6ca990d7a8526e3250e409f2890f63a81cc9a7b0ff6e89791cf20e66f3e9d4368a2a15921469388a91e5ef93ca055a224939271fd0af11311ae7f408368e6d7449bd7a9b0e63c83b9e43a8f24543b4767332cdc1d4f30d438dd2271b514514e6194b2431453c9d50a0fa4568ac921a8ca62595d2794092f21a0eb190fa8512f1ccea819bbe438849cfe7d42927091a8ecf5f40bc56a9f0e222acb4f86328d0e44c8bb24650f6a98d88a9f47516a8711742ba5fe46cfb23646cceb5192429190d72ecc46ecdd6a7b10a1f67f4656a872022326723279439454c47f3daf5e209cc55f27920a164f2bd1173591327a8998cee09fa4c54ca5eb24525198a89bc543addc1f4ea0ee2b137cad50291)))
(br 137
(br 118
(k 8 5 12 0x12e2ea547b1221e4a925e916b8d73d83ca1432a644c8792152a2838144a5cd71b1361f55226ee94ec4de2af94c9cc4886b0a66f4148e9d51226f151378acd532474488a98ea252aab1224c84d9e5022464c9f556136810890892ba6cfaab93826cfaab548809ac2aef21943dbee6e77236ad2824d89b2821969335448ab919f52ec10d73d8891dcb625c7b26c3b9123ec6b9ed3225cfb4d9ce8a26c8acbc449ec428774b8973d994449361353cdac1e6d7414a89b2dc4d9ed2e739b93726e25a853c88913baecdd2ed78daf41232da081e4896bd169249c4d9323da5eb29d)
(br 124
(br 66
(k 8 5 13 0x35c648956bd144b9fe25c991923ca7435cf295a28773fd22670735a882dc4f27d0a0c5464d14a0895a2a04a987da292209daccdc1a5924089d338a28dec93ed868365b590d1223cb5d6f270f65a8b12b89b1dc7126e7915ac92d5021021dc530fa9b0fb493db253b2f0ee28b0d0950f6533ecd42c616a492249dbc9f66b49a38a29f4448ae3192a18c649ce8a133471324e9eca735039a643ca7e8a51547acc366f1b)
(br 74
(k 8 5 12 0x13e79266b387d9b9330553bcdd3eab081274c64d55625eab35ad435c339dc66204659bd3635cb5318ff031827e9335bc9268f1b35a5c51e925154928941514d64d89b4e8791ac35ad4298b133a7d57270812190e1e46e8f297d146ea3a3fcfeb5988815451d0e299aac28893d14de7974837aadaf3926e8c9356e8dd25e361d277127559ba9e9acce1dd1b2366b0d24399d6a20419d62b50ea7904b9f66a0798a99e6610258cc41e4eb354fcd76716d586a28acdd9673)
(k 8 5 13 0x1f46d2444c881102911d21a61a9f0e6998a89b205278289f264873a9e486902055939f536c9091388b7196393e898a1a392d33d2a8791f41e5931d0d26b9fe132671f61a558a8d70fb1b82808d971b1394f5471f49ed65930d136358cb8c9376b9ccea9704666e730752dce67b4d88907f9dcce754b83ccc44fa1d5a1ec3e9d5324d425cd63e9d41d5971b48b743587b1cc939acfa3b8869ed0e1561a4a89bc739b9f41f41da626f55a241ccfa5d434d463610246e8e7b849dc4387728ea8b24873e89790eb719d126b4b8ff0ab448554e43a98cef310ce49cbe32c7fc54f61dc3bcdd27319f4939568d9ad22b522a748753a65e1f4f612f3da5c28c9ca3a1a28c559219c27d653d9411eca08713d9566a0f6c93a8318813dcbd6a9703cd1dd225e9f33814cb2b53ec54ee12e3b99c224ce7326a224aa22b35979edae9d)))
(br 116
(k 8 5 13 0xee674a86b10a1653a774dd2eb10f24daf44d95a4dd2e9c90a0774ba74327473b9321dd3626c774ba164ac91364543b8ce9524a969360ce774a83389d319dc339ad0a975889d13a112853d9e44292a5450d2b44ea14ee25a2770a9c9dcf64da5d7a00e4f6973bac45e8a60ee9d9289d8aa6c13a536b889112912f89d174533b82e9dc5620440a64973581f4ee9d4da15932f22a293156488911b19512975e89717a650d721d2e4e425cef474fc940ee4dd4c26d234964c553a10e3789144a5cb0c544e8b7378974daf45594128e774bac52b1d0f6448894d87d10e6b1dcb2a441ce2a9b1369f5689f21c810d2455036128a4faa6204fe9b2a64b49fa6f41a89bd2a51c54cfc9fcb444a2b2712a439924550225dfe224978dccc3d8cb8acdd0b05)
(k 6 5 9 0x4e44ead4596724e66ec926e153318a83ca6c97a5c97cdc98a74f625c978f7370cab74c92f4dd9335))))
(br 107
(br 81
(k 7 5 9 0x7319248ab48687b9b839a6e4a9d2324d49dcc51270ad43f84099d563c8409323cbc5821cc7910222c4334bc56a95112254f24141a66e38b856a25a7b0f644d144e47b5690544cf43195156c943dc059285)
(br 153
(k 8 5 13 0x868955b8b725d56fb0ee5ba6c4c8bd1928510aa94587909d649fd36531da56c769fc64a3677488531e4ab4d832502bd24ab509ac121442a6c429da2931b194eaad0b54094921af93a9c52e2dc42c6c9b87f5a91b0ea714ba041e5354d95b5aaad2a6316e2f45eb241e4eaad0815a9c52e13592a1464af428b154297a530f2b74d828b24428534d9d42d4fe5cc8592cce5ce36814e8890fa432829b05122245a2994224ca2f9d4325121e4be85494868bd92cd53219c4550a81069328f24747974af52a73)
(k 8 5 14 0x1310f254cb417c224769344e8565737a6cf73742c858959a90b12a3c5334135a6f1b2924aa6a3b5511933d1324a84c8ea6b4b864bc61b35bf82565b3d464a884d5933d0cf5113697ab881b28ed20a38505a889576d5f164b44e6cb1dadc967e274ed0e19ad949c9579ad9c8ed6c56e8a2138b9ac343e6cb199393926b0d0b516a7b4b9572ae7b4ec751917a494e14e84c92ee11f22750a2d4b740c9c4284d274f72d569414d45a89b2d464fa412322748ea2432ab45f17a448792749756946b2134fa75056cd4a61327d2256ea901dc14553789ab84aca5abd1fa566f53)))
(br 125
(br 57
(k 8 5 12 0x15abe84710e792a68b2d13243cc4438ad21496a62992628e95a953b91d4b42c66a9565cec6492d474ee19276a6c873d84ac4454cb41dd3a1dc54c552b1d65cdc27b3b04e55ab570cde5a55c8a8954e55a1f49516a4a92e50458a5e2a7112e769591db794aab6ae2748725cf7378ed4c3d8a2c440967755a8b1d14970cd5961c4892547699c7b438e15144c8dd1c26cd24374f75396cd42b495a2817a9d388674ad4eab1db3945065438a94a8e31d09b8e9ec386224554563c4b92b5d8eb2e6f33)
(k 8 5 13 0x9b4dc16a813bd9c244f626c409dc9b93acb09b4093a7b2887713a4451d9bb2cfa222292999ad144c53b1d33c548e88e83489ba2d25db7f2a677bb884840a752a6e85563b53434e32f09a9c4dd4d9ec70a8a3866a3a4ab8eb2ece09cd9e8a19767acc4428a9d3d8b7a9c766e9713a4bc43d1432c329dcf69d0bd84c3456623379687d22274877374654c8650ce7764d162a85045592854e89aa3b15559494350e22a991163baad6e085548b0d162b110754a87d1d29cd4e2a22cab10e9d54c766e53))
(br 101
(br 145
(k 6 5 8 0xab1562a6cf252722ad522055a275bb3113a1354ea15630d09d2564a12e4f44d4fb3b4eb261a12a28e893ac74a3c1662f1)
(br 153
(k 8 5 11 0x4dc4ba6f1b236a2856a6c9512216d373aa5e63190ea0e6974c55a102454fa975a8a312ead12e84ad50b0d1513988b9ceaa12b595144ed2b1b04d9e4ea9d9882a66e4fcb355081568ab4acc64a1d438a1464ab44d84bab74512d32ceca8aab3584a761ae11378e94124b1d6493723a971258eb24f61f43eb256249497408364e681102792fe4554625b1d1374523b7f163373985891dbfdc4533baad2a27415c674ea0427502972364168a5164a49c3ea0b459bb250ae9)
(k 7 5 10 0x192573740b18ab749886f86ab6769b1023ba8e115989de7628b37b5a74339377c93b0ef37589414749b956e192826e779daac4b5027974a543c64e13f9893f8eba66e51c42a6a9e84acb53db189e9e28112a1e52d1f68a8523cde3621a2c5d32721a74c5c7095d545159886522c9692d7ca161a22458a1496a55d22148c919b2a042c4fa4f52a4f474cb50a6f23cde76a3)))
(k 7 5 12 0x9892d869dc968476ea62b711d5b8f1379152ddba1575492ee11354bd545ec64b209976c549512d12b197cb74fa19296b84455f24b5c2b786d4c1bb0d1ba13ac986cf42388cc561a3c48ab7663739d849e2a42c344092f17b199dbc43cb844d64e256337922a2c4c9868b73eb76a6a304b9f62a245154a91554d398693128a4b885969ec916e92515755768c912f5512f3110a2985398b74a08f996c35c333))))))
(br 88
(br 75
(br 137
(k 8 5 14 0x4bd3b4947fc54559324cc4cbb64a4c49887721b652668b338a8714081e5156498c3b954f69d0b211512274204b2773daf44ec3599d12156770ceef408e918c0fdf73b28e0ecd6ab38ad48d9372adf674835a24815b89d2be4098c74aacce9504dcf72f808892621ba6b339241e47ba2a74ab03da76622deb723153456ae4f96f1d7790d13a1c4b53d9443d886b747113a99a3afca39199e9333b89ab7446dbab53587727c4e8ab5a9ae1a677c9d4388e97f90217cc92b836afc15486773d91b1f3370ea9d0c92f8c93bba43b8ac9ddf30d31844c6c3aa763e636b5077404ea2462ad151b31b24d685)
(br 153
(br 125
(k 5 5 6 0x6ed4c6ec344487540adc70902204809d53a7b1372d49b9d5365dd1e73)
(k 8 5 13 0x1455e8f626f196a86b28b014e892af48b8895ead4358f6454c685748732369883cd54dd86de44c4ee1ee9e5b1fe4e4ea809c4348593888e99cc6086773dcddc2bf1d23fe5e4c49b89bd4dc25ea242561c2358a98d3a404aab74ea793392b095455c3375b89d06d4eaf44e89d8b874a757a550e2b5038c348e8d33726e77709d4f69b05b95cb25053b24e4ab543da74d6264bd1ee6245c9b0853589b40adc475aa4762e1dd7a7b2189b2b7270812c91d98dac4dcee7b27a4ac6b285aab70b39ae7a1d3173bc6cc6ef155264739b8791123cbbc8a1cc289ac3595c619643198615492c74b2714e8730e6670ce711371114766ebd31986814a93b2771522c95b0c326764deb23e428a74889158bcdc7492345dde3a4d2c9a2888be4bd3a612634288cd152b0c395944988778b8bd2dd3713bb08ef1731bbcea8f))
(k 8 5 12 0xb714f2bafc0eabf8c88ea8a0e25468b738aafe4a17b1922b1d24a5b91ee19bd1c17e47af42557b1d7492724a450bf92a749d847a56b22563b377689684aba63b3725b0d0e22dc4a9daa19bc95c35b101a79de0f64316e47a9ef99589508db860228aed92afc3c967478215928f458c9404a2d7e361ecc90f69d2ac86ef358bd2dc809ec29e8d86b3bb86025cc3b9c44753aed92afe8e11d4eafd0111e3882548580a3d7ee11363596e4c4215928b47bbeb72315304acd4eb2b5f81d5ba8f08f6ed4df64046ed4c9ec6c4792d8d91b1dd3c91dce8ec3)))
(br 66
(br 71
(k 7 5 11 0xba50b84bd0e25094564c5c2f55785a5646cbf80901768c917aa0d15de5126ea28714ddc245d921f415ddf4514638b843a68a3a4731d5c2bf28ac928c54515de3857e284e615c2ba848bb254689119277374ad464649593a1c2731d66e5126e1399bcac972d5092d3bd194ac9dcdd92f9)
(br 53
(k 7 5 10 0x1d48ab0c15d121dd321ed3a7908ba2495be636b510b1fe6a87b918ff6199d323a53abf0ae1ec7795e2e28e86be4c61967b21a63708f90f91971b96b8496077c24d53a9ed3a32c38597254ac2dea6fb85a840a298cee7b13d48c9dcbcef3bbe53a0f9a2cf46a9d49e9de48e4a7712377c5d42c9)
(br 59
(k 8 5 10 0x3eca1142e13fd0d21a1c232676e9968ff193458c8465427b0818cba5de272afd1c50a3232516ff0ce4ec9dccd1964ba44e89cd1542324a1af9327b89be44c8553d89d09da2bbcc618c9d16a3253acb19632e4efb398b51379db2c4ca76fb28ac95184fa54275d3451190e6794c828ad45a9ed3e7d89c54285011430d708a309d86b85964e45a93d145427b0b53ec5420499274f616a7d8ad6c50bb62626479192274f6a10790f6c96a87b4e9f5df23)
(k 8 5 13 0x27c74b243a592a11124f4e6671da4ec50b25f3371da142c97c895324ce1453ebe52f3183ec547122ac928e64cbd17270c9224e65190d13739a544e916399f62a43456ce63d844b8547372fbec116573e82b92a8b0faa35a815c7b4f83d98d3a7d648571fc649172e87f2f9ec8d84e9f66e464649f68a324479198d42ef13e4e86f12386834b866e471c2918794ddf25751822cae79028a7c9d91b249d8a38ba2ae90579d946f93e9130ff8a89b98df2b54a88bba47db8474d1428df24ecc974c6c4a8e989bfd123848bd14ff1c226ee15b86f17e2f3f1256489293b459c925435c3231fe3866a1d59242d6e22651a7b3b2364e65ae19bbe542cb0d5274fa1156a88ab54c7274587125426ee14491b91a8491a7a0eb159391c38895b852a673987d826c343bdaa7d33a641d592266e19b91942c9fcdc42dc2758ba84f6bf))))
(br 138
(br 71
(k 7 5 11 0x10d474255012ab842aa3a2a49da294513ae99998c45d2a3e53ac3075448672a47ca74a27303eaa46c9455ecccc62f546ab1c22751d7788ccdc4ec944ebe45e851196754eb84e60e60ae3dbbe8e3be2e9d618d50e12b82d95e727ca7451477ce62e4e4ef9b897c64778ef9bce495a6f3b28af546790e94753ac909d918b2cce2e989331325489988cc5f64c44967323272868a90e67191afc518a3a9cddc2dd)
(br 74
(k 8 5 12 0x672fcc316b1316e18d6a8116a1313eca218dba7f548388fab574a744bc4d99c3e4facb25e1dcce63998670e192b2c80945959f6460ae0e25715d5c4c9d32f0999ddf2cb16a359da2d48116a777499e26ab16a0af3749e262ac5ea27377d8b50e23b97eab1bb4512b0af134d953227371d5f60f57e3fab84ac9b9ddf22a72b748e922672b51527c87d76afcce267170ea88a2e5a88ba24670ce77559ac3e4ea3e47cccd5624e9ca4a2a46e9de6f334adc24e4c38bd5445c5e1196ec9c8e3b87d1dc3b8ae710571d4fb139bced9673)
(br 62
(k 8 5 14 0x3fc3bd6a4ac6abbe46152751c4389ec8b8981c56b131d2fb39a7c7f9ba48c808e30d319451fe74ccc3be8b238b8a2adc3761acb16a719da6c6ea1a7f9233b5aa991962d50226ab58688c932ef6aa8c338ef6a99628c28dde9f0ce4acef518bc749c56aab0ce3d87b7d848d4679778730774c89b388eb2f07cc4c18e46ef3c9116e99d7e3bc2c8f677d4444ecae95a848e8aef1dea93a5969d0ff27465aac7c933813644e8ab4d8b74c98e6627c54a2ca2a833309d4c84c9dd564f44c90d361aa993d8ab3e4a945d1e261444f9113c87b1dea2595d2b5222dd2265bbb4e60e69db74a29479d956cb1517c8ab9aad54737)
(k 8 5 12 0x11556b516a7511914654c9ce221ad53ba2c3fdba1fc756a8e1388bd1312e9e4375aa398e26d3ba64465451331127295a1a4bd3b98b847f85bb84e6756e8398ff4cafc40aad7a4653944c8b9179c9cc398735fa2c51873459e56a9b07fc4451955452d24ad37436a2e109bda5c2756e8672657a13ba8ba4aac7474cc49d8fb8e8ab3a662a35aa2432c4c586671d23a5138e9c40822c8e257398f91646719698c9e260f2e13bc3cc9c9287977c5d469b0ea1d4aa405c244e3a0eadd1135fa64e90ef519132fdba79989dcfe28c0aaab8999c3e56a3ed924316a649ec1d33b1ed1d64a6d029d))))
(br 84
(k 7 5 11 0x202890ef928731da0d6c33c8670e69b98c94da45cc907d649d4f69d0ef1de9d47b544e89b30c709cc8e87fccc7370cc439a243b4e64792785c8d7e22699cc4890ed3e91f230da2263995d12cb55a544d859478734ccfa1fe9b07b91a764a262450e7352024acc623c9a8cf3339b852a0f698c8daadd)
(br 147
(br 110
(k 6 5 9 0x1132be9dab35b0c39a9fe8b1fe3fd457ca245153a6a9fe7f1f62d4d522673359451459cc5c604fa0e7819ccd5119589da6c1ad32bf7fccc9d84ccc4c303aa2c4ca75f313ab9ff47)
(k 8 5 13 0x950ea17f594a8f4928b59d8a3ad53b5e8958e8aaa55c249495769cc4e50d97c4c256ab21ae95aa8c778e13991322c9928a77a6d7a3bd112aee1099709d52a6a86aa5f1317a6aa23331324d8999e47d5a8996aa8cbe216e10aba097a0cebd17ae139ccc9ac4ca344cc43c8ef9a89ebbc3886795c4c51895c4cef3393d256ef44caa7d28a1469b2fe6e2fc2899e26734e92b435372564ad31448672f89b0ef0b9b9cc26a86d7e8f1309b9b94777a8d6a12b4dd6b3317ec30a9cae6a16ea155e8b131365f9132feae17c449acbf339cd2af917e6584aadc256724c44ed168f570ab35682ed8989b156157596ab2c354bda2a662b6ab9ea8ddf23))
(br 156
(br 57
(k 8 5 12 0x1450ab919371364da2af41c46ec5c7c9ba773f8fb4086e9c51e9d12544864a04408ce37596770a26ea3d3a112224f3255e9142ae6e21af9a3a163743ba2ce232c1161a77408b745c8b9175191445ca17f95421b479d97b5b19632c749dd1751aad12b513ad522e274cb17e2859623cdc4f93a11247d6dba677c89926eb72fc4e9ba8f0bf5089d3751e4b26efb709d4478478cee9989374fc709179fb2cda22eab12545eb2b544885cac5ac4c28626770b528627471961c3539589f89cddf24dd01070d5cee9bd6c2b2ff4466e8bccdba95)
(k 8 5 14 0x10b0a177a040e2554c85508a895587728c959de3bc8922a3cf2bd0a30cb3bd462ae46326263ee168b3c92321a85be5022f4a12ac55c8c45e1a1df4755a8d12b50ab0eef9898ab9192306716b4791a6d7a44c6497a26464a3eb7236a95313247b5498bfc479c30125e3545a993594c4f6263137fd1dba750a12ae3be8e32d42ab0ee1d516d50dd3a8712d8712aa3e460aadd092751428161867514748249d4ae33aac6eb56269508f095a3e47355e8ab38448d568f0c37f9594dd1e28eff23e6add3a826cbf459d445d428116e4dc679893b6e8b719e269183acdd4222e7122e6751a256a132bf0754dc3a8f333508811d4649e51eef6a8dd2fcc313d658673588b1175374c4c1ad9648e2e45aac4de3a2265b3fb542ae262d5de16e7f0c6b51134cd96ab7ca047c9ba17ef93758610985cac45ce2ef91a3d2a3d))
(br 174
(k 7 5 10 0x1254485bcccfadd13626471aaaf47d8b71fe3853badcddba750a189b543ec3b8e99ba85161f2750bd3ad443b96e790ee7f1f24c5d21c6a2276dd3c9f536077898778e90b98be43ba765eba512b517a1c3313766619e4627c7696a6e99eae2fc6597e5aa248e8adc95c323a383396ae908e276cb989b4769690678eba47a4c56a892769ab766e95)
(k 8 5 12 0x895ec947c889afe8a22c92a2454e664ae8a7d6e8994c57a5502a7339ab85ba753542ae263ec3b8e99ba85163a47c9173f9d47493b1fc28aadf27d4d8257659ea62e91562ae22f910b7c9d2a113174898ba4434cf099987745c6ea573ba8a8d12b51014ae229e91311f5b0e9385962bf553393f330fb9d93113f3b89867add5cee4946596b3106723d7e44d4219d0170c8c284a9ad626f9a386716a74ccc1ddc3232027db762e11d65ba48ecc4959c2dd2b62d44ca845aba68e1c2b599be66e95))))))))
(br 78
(br 138
(br 152
(k 8 5 13 0x3eeaa1e4a9525de52431ba5031d0f227ccb13e27c895aa8c1033f49d0ec377c448888f54b540eb353c859224448890ee792cc4425c7b3c91344cd5debd0ee35d2a13ea36582892b47b2d861dc32e669b1364453333b767232c817488f19d330a21e5334fb2d1219c449364fcccc354b8405324e7f6ecd5117d8731ed1177886a8afb568445bafb28e88bbd1e07b9ba26770899abbd7a10b379ab5b3a49aa22dd59877b0c88b746e98625f6389cd57e99)
(br 112
(k 7 5 10 0xf7411572323cb8a2e2ae47551452f666d70add04a0af66656c9dba49387b9189ac04add06667965c344751e23ea623c4fb2c8ed1c749f25061b5b21a47d4c4ac2d462830d0ab74a1acb1024d945b9b5e673717a20425f4564c366e2f485b262e1114f9e44f9930d26e9da2ee9658a2c5ca8cd5330571ed362056aa36b83fdcccb22ec3139149176595180b251f2b)
(br 142
(k 8 5 12 0xb54d4adc9c3d91e2aca4af5460a3a297b39998b320455d142ccf22a73327d93392c685d25d3370a9a082ed04e99d941998a08a3adc9c23cb30dea3ad88fa9cee925848bd0485d4c649393a9565eccc3a9171ed025eacc2f6aa3bc88a92952835bb194917aefa2a8e6efb0814dc59cd6c2136ab0ceb52ae3a8b0d5d6ab307155b5cab8bdb39f61aabd6bbbc319961af5b2b64d99d92e99c95b0950ca9acef5b9181deb72376d5c0a976c8d39abd86820bd3996b3925e9d8d70ea9daccf2306b32af795abe44d8fb4397ec9a88e94dc9bd5c5e9ecadbec74a6e1f4cb9d9de9313)
(br 162
(k 8 5 15 0x9f30c1fd0e939279988f8bb2430e4e2f555998a0ccc99ace6e17f230619e57f531662257e54eaf415264a494928ab2f6f2890c621cb3228571acc3ab887428873d95a92aa499a774989bb419c28e7992a92c3768438f21e4d73b83cb0d1f396a8409125128e2ab230ee51c5cb235d0a44e6a790f20ea799ad257a0a3adc9d2388bbc5f45599e262672f13297afddae91de12a7910ea4bbd1e132a486187d0de4d4c8ea671ae7b899419b9e5665850d0733387f6a87d23c3387d2991e454384dc4cea14926cd532790ce0f267b18672644496d2e1124acd73c99c43a3ce6515f86b97f2b1351ab3b5188f136ab99cdc10e4d4aa6710e7b27685448873a41d4ab9a99c9a9ec2a87533a7a853b9470f70d2fc2c8915599c526ce514dc4d92f9)
(br 72
(k 8 5 12 0x3fb0c49d863dbbcf116a4e64649c3d9e66a1674978af49393913b32ace6e54626ed15127e0207789bbe72d50bda49270d6598df13203894c9391673717b1376d0414c4ad1ec310219c89b0c8a3aaccf216c519ab3b17e6189f1bc97dd5719e9134bc5fd5e1b410d626e2623c6f0b6b3156bf95d25e2354ad25ea49fe67077899ec89840a923acdc299de76430a63d881218fa6accd6af909b8689bd0430de226c4dbe5d349938874dc9ba5e3c5871715b95b5676204408f6a36b83da8e0ce3dcd4aa892660ea7ba386732c379ecaa14cc6772727497e18cab33a6e26c9)
(br 62
(k 8 5 12 0x2933777c441af3312b277d843c9cb39b83cd4493a774950626ed13577b544ded2a3a8230c95ace7a26af11e4e90f228d56efa48439e4810f2717f8939bc59cdc4a96a25d672b9d806f95bc502b36b9371372d70b3b2b60b67993d04206a22fc811aead893b0cfe5978cf45a6773516a16b2f3b8a3c9e9208a21d716abc67b6d89be421b2fad86e90d319de2e2b7574b87719497a5e6e0453cc35fe13d9aa82f115b2b757788a4cacf2f9938d53e478bb47ccbe264ad374f54125642e6f4921aff0c67697f298f94aca0c8eae26af910a3c4b3411f276acb5197c4d7e27a4ee6a7ccac10c7f9a94993bec9ea92ef24693927a3886d065e55c9aa1d273fc4d8699)
(k 8 5 11 0x4edd33912b3f8811ba651d6e3492a21de72d51f652626132655989bd24a4c4d7eed0fb4ae76264c99e877c9cff21737a4c44a49ae35e2e6189ca1c55a24a4a26995f8f1257511bb396a81de6b3fd7e3bd2b44d246a9ff398891326e9dcac9184c99e562058651d7f3d28e205de54cbf95d244792b23cd70ce9b5f945f21d3130e93ee2645daf3f12f89851cbdaf371f64bca36bcec11313226d7136175130d7c8f91473b9368174ce47d91328dae20485bec85b5e4e2a6e999d259255)))))))
(br 75
(br 153
(br 61
(k 7 5 11 0x3e53704fd14d69b97aef076cddc20da815ea6c0e2a96a9356487fb25d24bc779373ed14c37ccf42f66e10170b2498af53628b014c597111352b71d708812b697b856a2148f5ebec5144b68ae140870a056a204751de991969bb859216c6313443592552657a77)
(br 49
(k 8 5 13 0x2f52b0993750abf2563bcbd919513bce112bb3d166a48c8995b74886955f34513674cc4e1a08b33a476d4459d6c546b6366622ce6f558e8c307cbb66e26c429de8a376aa591de1f2774ccc6d66727a1f3451d288bb5661ad3d779130e2848bd74c74408a2a6566f93bc6c3e480c6ece515250593c88516532e95f85eab6e9099b38815abe6272f0dd7c86a9f29d8f984bbd925142b67598b74989ad323a5111dd7a8f)
(br 58
(k 8 5 11 0x1cc4fa5e991396a9652f44067298b564624745192438bd2bd4c9f9a90926f5312b230439cccb5b1b232c8f7d89f3bcc63aef1392a888aa43297b491253bcf2264512ace68a4443297b5b1328992f92aceb24447d86592ce63aed12a978c90bd8e9cdae25e7fb2433af5363ec1e6220b6951c4649dc736d1866565b846b871598599cd1e26cb309b4dcef137f82acfb491af3d1565adaf3512b31067938efa9d1656f9)
(k 8 5 13 0x27ac90e29b0a9404254e67970b2c4d8e21f5aa3ec9a9e596512261973d77889be4ef9d8773b5561314487161b2dc29f02f4ed0457699454a54e6bf1277696a1659254d23219ac49d135f88b90ddf6b33a1c398599c41de6bc24e2730b3389de360d5599c42cce2779782f63a8dbbc708fb5e9dc7c8f9afb5c4bd7a2d4fa3ed133baacc31123a62e4952f28aed5eaccce27c4e62ed522f1d23ae9085b684ac75d2e165a043b88f618f91f27d102448fc355024287cc34fa56ca29256b8f993d4e5e43027ce25544848e4a591b46a9c5020e2f93b4fa5b0f9228408717fcbc861f28f4bc23cca39259dd6644d0113986b74ab0ef2cb5d250388f94499ca0a3e725517a618c34e43e9ae3f219941e4fa1df534f51ed5398748cc45dde74b24928f9af901495672a47c9390f99c99d0a559789e8fb45354ed4faccd699))))
(k 8 5 14 0x1871126a898598d8d54d6462f4558ee64b56da4ec11ed5adc8c0c6bd97891cd59256c5fcbc918bf97cf533592a8c9246167234cb544ad2f6185791cd4faf11961f49511f5b6abbc1d6764edf62b655a6acb91b842f4ea08f61be465a0447af52a32d562ac951662af06750e25fa64d60955e90d61d4c4d997230677c97a30c3daf65e204bd11d65aace713a39230c64c567252a71110d424ce4947898e820b348cce439791326cf6bd1de27254e9248eaaef3a8a9af418c7540bc64b1dadb640e1514ca4a86793a4b5b14592d1d7a494ef23a80afe4613f25033c752f9b84e5ab3b516022051d23b2f48e4b5b59891a0347618978754f9acac8329ce8a17f451dca2c8c2acbe4a2fe3b5b1862a45fc9cac97e77928bf13261be44c987699ad1e26ed))
(br 84
(k 8 5 16 0x266ab2123beaa42c6f50a14768c90d667778d923a19e8289bb57e8717e3bcbf4ca3c5153208f76afc9c9373bd01a29aac939876aac9921e262643aa12379fc1f4929acce8761899266cb1dec39892b1134057eed1aa23c3aa1cb24dbbe466d11d19ce63b55613195a02e113170a7d96890fb3e9174797e1de359f4225c2cb4f897a6ac925e23c479966a65b8602dd2264cdaa1c2cb22e3fbec222a176bbc658531addf231323be67316183e9d428b3323dc33723a4d89926cd626ef10eaef3e99c77a4610b350fa7580a1d927b0f24ae2e216237250fa8dc4cfeed618ed08e49ccf330dd9992585d64768fb376674506f6b830e02319146f26685994ce7d1253562e3a4d59986785a3c8892335a1625f0b9b90b3ec3b68b2d8b9ed32b3)
(br 120
(br 152
(k 6 5 8 0xee7b26e778794abe448e4a3bc7f4f5479aa644d5664bca39df353daf448d2a17a950675ed24cb938a3a386aace6f0b)
(br 142
(k 6 5 10 0xb31ae59a47250957c92facc4c2f6b674a2619659a2e97a04288b31d4749664540ce4919562ccc345d034192b644a9371025eacdf70b)
(k 8 5 14 0xc925e2ce462467b64b54978c93e67b0d123768dd03dace172b0b3408f7236a86eb0c32e16b305eb66aa15f59c2dab2b15b80a4e56e27232a91335c89a1a55216b3374899137c9bb2f09db5602364b389c8eb21f24a8d580c4c508a13552b7c9bac31325aacc324d51db2712a5ad9cd635543232267692f808ff186356272f9e9010957c9db272022af0189c8f0630c95c8e165b1da2f52a1def9375aaa348ce449db248d9244c91b0c4e64626e63a0acc3d905db2511e3e61a48e021f259c9c32e1a1ab2380e0cd622eb31de76d4c389df1b2a66e966413fa1653cc90cb3b059a65bb2b1aa2bc8c5992380bb449df626523093d5f2af995c2cfa3bc9b9de2930b95be40599cb0d32dd09f438ae9392b85c8c4f901768ed4042d4c70b5e9011950b4cacd2335)))
(br 66
(br 147
(k 7 5 11 0x32451cbc77c8c5eacc3eeca6aa2215395a6f392575513722f2b9cd15c2dd0813b8670fa993592f508a2a65ba28428d42ef2cd860fa1ff3d84d946b90995cd46e843892793ed1592f90a9a64a348d123fc42502bd598d707d33acce97cc2c136bd44843c4df2ed)
(br 156
(k 7 5 10 0x11291bbc6ea46e10892b986117a2acdf6145928997dacd235fbb46b85eacdd2494f908964ba6b21e4439aef9848a33e455e572370c2c1dd7a3bd321027907525f5b5fbb566384d54944f68aef9186bc2423e56c325e35e1212b77a268761a84898ef2571384913256749af3da2b25f25151722ed5222fb1aa2cb47848919ed2ba2be4958a19b9377db85bb33)
(k 8 5 15 0x84b5c4fe5aaa897a25f6e11171fe5eace4ae9051a2464c8dde22495a6a15d9679117449baa3256205972370c04514a2c065e202132d789accf90c609f35e26b348cca2ccbf09f599fcfa405c2491f2259367996949292ef0f3012462f4ee1de8f139a8a128a4cc8c5fa24ad8755face4aed03d9dd324386ea6427cca3b4bd449bb491bac9102112bf5e88764ba4958778983d9ddbaf9a288908165a8491b24a29f230e92dd708ef1c2a3166374f928a634c89f044d1602c9708b35e889be444dfedda39dc599de32cae2fd2b888b31c4ef1707dbbcf6077a2bbd137ca1c42cbd5990d7cb5cf22f45ebbc6ea8c325023a92314580b25c22cc9b5e87f84098cf6c92f68e77077658bd748dd77c5c325429184adde89b25f2871f227af93ab5e1333)))
(br 147
(br 57
(k 8 5 14 0x70ccc99c445e99650c2c44532444ed518c928ae1117444cebd0f2ed2b89b16a7d1c2cb859451b23b55643945a4bbc4e66e27333a2bec76c963a3849a87f99d7b0b98a245b62616b3d4446ccc5df2313345e4a514794c88b91d33ccc54ccf0b5eacc3b5de1aa875f8c96b815b3364a6cbf13364b5ed64e49b9df3517e95186ed12a6c933988ed0ea5acce6e264ab3b4d989daca61de55cd49513744d7eed15b35e570b0b5156bf958c90d99c8c9a2d6e276b3384dd929b2664ad421d24d656875abbca4b5caf9354c9374f93785acd46f91963f86a9fd921dc70a8c3a867708d538a553e28a794949aa72650fe7527298b5532dd)
(k 8 5 13 0x15664c4cad886be68e648ef2fe4663246375f63746303b35a1d7ec317eb32b6599ae3e45ebb6272f095618816cb2c2f56648dc21c4d710ed517e957c8b307f0ff2559af4204bd91bbc1dc714c956508c34abe5b21ab230950999a9356a9f57ef97690c225f6166bd17b497481c5672b7c9233ecbd76a8c769c288870bfd11a98991925aa065e2ab3717b258e8bd3845e9c2ff4442fd112e8675ea26621aa35662ef91892a6566354ef146a10fa1f5aa50acc2926789867778d7285aac913620451a1cc628c77cecee44c3e913ac94c89cbcd6b57c9111df3b051cd5f659495a1b3565b84a987d959fe9283bd3e3ee5f353283fce5316aa65bb33))
(br 110
(k 5 5 6 0x12b61b84195322a6f94466e4dc771aa3bbbe2f33)
(k 8 5 15 0x1d33328474b244c6661f3531e6b6bf044a8ca298e46ef15b91923246e18082f68b1d2233103c92b1d4c5df230e977864bbd1ef9998e110170913226677ccccef672463e62644c4057e89c8cce4ac809dca0a3a80c4c768d580c8eb64041928f3a6121868f70cacff1c2cb85d5c102958585266685af47dbb5663b45f93b28b3d77cce47171f2659311670124aed0b376c76b644447bfc3b5571d17a2fddab323a88cc4284ea21a3ad1592256e10a2ab5abe666264771124fa5459bb6173717a768bd2ac76a8e3a3a4bf276ef9f89daf41de66ef3866243484a76ef09574c75f24042aca32863aa293b809459e87717ad998bbe461315eb642f5b2e90ce6cbe627470b3928e1167251571dad91380935b38389463e4a28923aa991d4c43b62eb312a6abe546324f90f2b333a04989667ca6666d7))))))))
(br 118
(br 89
(br 155
(k 7 5 9 0x10f1d0f95063b3b13b6a91d4ed032f04da0487a088891e878e9052a44394189c543daf48a8773d91b4fa15121f34511e5fce44e63b531395f91d3e5170f9b98a988c6d2f593accc4083dafd32509222a5014488124a2a512871494e4a97d9d63b0b)
(br 106
(k 6 5 9 0x218999f48535a641fd0a4cceaa91324b842a8423e76973ad6c10abf56c8dd153b12e9c9334ee32754cc04232811023ab5c4292daba1d4226a7d1421af3d37d6c0ded79e9d53313)
(br 58
(k 7 5 11 0x2674922e5f2662771dabc4d012b68b8890f6a98ec9489a464e64a3e448c7489c8c91d5cce1f27f0f94b9433397842cbc8984dccc8cc565e7d272216993791d4bc8c8a4d151d92ccd2e67a9a043f899a657e4743e63228ac38085ecbc5eb0c56c764b334ba3c9283db5c6bc4c8cc95424bc9282cd5602555258cccd2f1b)
(k 8 5 12 0x4d626990ca3c50e91073438f11ed3207b21caaf122665488a114127323a2a3af1245026b0789ee264e49b0ca3c5392adb50210278a5d221e25526a913f89112f1b0a0a5e4a1ee6648d1512bd22a3c47f2f91525e859159988aa04f126a244f90e7fa483f97ca9c56320d72f4b447885a252378cd6021f227cd69907725e2a4543287b5098289a2a0413e974f49d957a2d6e46f1122415354c8d713e4d532979989f3fc6e267d0808a94962685bc50e20292bc485afd3228a991bc8b9251f28745e8aa1408871e245d4648af425e591f34540a84fe1f220323117a2c95e226713217258da641af1326725a28978daf51285))))
(br 137
(br 68
(k 8 5 13 0xf10aea93a9ec8a92f25f3d495e2992ac3c63a3c48ed24247570ae9b5592743d062a49d1b23626ca6439472e932ab9a8a2c94494d3610799ac042b325476c222aab9ad24eac112e299336b8a13d90514287266548f947543373993d20a25df37912e35e6e8b085829ec5e52e3e5324fcf9509ce365854920b3d4951d12251e6e8523a4551d7d9414f51d05e8b6ba55e21531d27f051f2264d7a489b0d737aa683151474f477d2450953371e8a122aa96b83f9743f9bd23350771bdae1367494c6f48a5492a6e4d52524af1229250cb598e9d556b72b68093526ad7a488526a42855bed6e972f230485a2a6c80a4682bd)
(br 75
(k 8 5 12 0x2031b244ea2acfa6b0f64f63655ccc237052ac1d6361e48dc153e952362f1225089948cfac13585ed151d28b230e63c57a2dd2355916b60b2f11224cc8c5e9568dcd42f4ee4f53557c5b89b54c1460aacfa0f282a7c9aaa43eb04d645a3de41ad5a2a456d5275508609f5022dc5ba55564944fca15692324f153eb043a979a78ad1f5820733aa857f4778a1c3981ce2aa9998264fb47218730bf3e9190735fbe5424328e3663b333a8439d22933550dad7309b559155ed4cb9cf43a68a2ae4ea3cccaf37)
(br 80
(k 7 5 11 0x354fe990d56b9ec7887d1aa7f93b043c485085a08919ab55f21aa7d6093d35c9fc14f6b70329fd821edae4cc61cd5239396c5683aafc9eb545fbc478c8cf60fa9a922d503c9d57e7323af1048b54d615a6b5ba15f23543a9aaa90549d64a1de3af160a1c16e7dd066615c132f1a3afdf2141b495c8ebc499c9d8337)
(br 74
(k 6 5 11 0xc31cc6189921d7e850bf459024d51d5588b1224d90d2f475e221c791aebd398f130d3f150d50f2c33ec8c09935975ae3c49f3c95627d861244c99c4cb5d7ef9)
(k 8 5 13 0x1d3052b88742860d646b8737dc74eaad1863c424e874bde315608bf3d9f41ed521943b9279996c0b66b7886b3ce0c2dcfa1832774c143e5e21943b9e5828756a7c3e8751e2795692328f15102ad6088512f938c19ba057a9b0f12142dcea2f1f7374d82cc549b9022062a2fc69789d42fe6e853b83c9cc8abe4455f6bd5683c9cc4de2a9aaac097c8ea2f18ab043e64e4565e1fd56bf3e9350f1608de1338ad266a750514bc9f8a85b1f5826b3293d1273ecd4233153f92f1fdaebf6aa645588b368f60d66f61879282fb0fe1f2ab9ac9d821ac4090e6510e46e6a79093af4ae359bd5a1f6bd1e27917a0f99a9f43e5413ec5582ab4d86f1e49f07d354f2f9246bd09b1ab353c86a93e798ab04ee91)))))
(br 155
(br 153
(k 8 5 12 0x9b11529ba41f51e3e54210c9b4aaac9f8958ab849384d3eb641cd1e524a4a3c48b5e7e444939af498a9d43d86b9d5562843d994445f62a5013e9112231d3aaaca62ac0f259478ab6baa4329113a90aa139a24399c21ec3eaac3a50e7323d121ec95264aca335d0f64f4e920aab39aa67e2546aa644752a225328f8aafc5062222e8895c51622753994124f11448e12335d9f8a0c9ce1085a4892a3ca0b5ca0d5673458aaf426c91b28bf10eab09b3c8755594d12264a4a244d8f79f0992398d2e3a63a11c9f2244493e75222448eb1d11e4d8ea635488294c28b417daac5b875298c65908ad052555a6e4ec1)
(k 7 5 12 0x23c1e51e23c7d11f155bceeb609ea3dd33ba38432766b9153855a1c2855095c2ad273ea24509158c8554a1adc75de2b73f6b91e751520753ca54cebf22a2b34724b0b3a8e12541e55a4aa8e972b89cba456eb2565c32544af6a673))
(br 125
(k 8 5 11 0xf6970ea438cb4524e4752ec112e6082292a6b0898ab5d6eab0bd8a91d22a2a513454387724e2247d112bd23a958aa1d56530ce5092a45d27067558752868a93ccd0e0952bcb4a4aa70b07b2d92d6b8675589b49c1de9315a2ccd7a7324e215e23c4999e2958a842d149994956e4e10b49a2c557a3c43f95a2de660a2a24fb4993c5582a324e24e50a929cd1502404608549832785d25e20bb1521c96cfc304fe85cbd1ec3)
(br 107
(k 7 5 10 0x20292c2c928a92292585d4c2ac7924aa11de1de7689ad83ca547ca84fea3112355f23bcd58a9158583996c77a242551e465aaf9508549f240525add8d57330496b6aba990b12ed50a98a91523ec6ab99afc8d93f10b92d6ea6119b1cfc8c925a2c5666bd)
(br 119
(k 8 5 14 0x11f2524aadadcada5c558aca240f2735e8bd2a55645928112735656eab8e89aa84451252548a5faf587470675e8d512a50a05861827d28455a2547270a125c0eaa18ea24a295ba9af4e6244950916a9f46085743a3c9388f8ca85873b1255086193f5bd8c4768e19ca393927509274ba06a60d2249d44d9e48a8adb0936a92927ca84508a122aad5b93f5eba42f50a4d83d9f4448f6bd4b8f950a04a49520d6b726abd2d8f94d42ba1459e2e4764aa143a3e8a2544292ab722f0104890d1d2a6aa1f58297043cfd2a46532bf087086979f842d05f2a16accc02baad0e45c55a1eb68f9d8254a961c7423cab549559cd164a23d5b081a29aa7d2b454a4eab095265aa0f6a9a2afe7b230b19ccd63e66611f2313331a5d825544bc64429334bd157b1b)
(k 8 5 13 0x28666b71638c8b716e50c2e4a4944baf503530a992a02406f34524624b5bb1a16f10731565fa288f42828e894dba44d9d2a91493aa840973aa8586f10c145666264505531d91833d8c284ca2864687adaac4e4a389ba29cd1230c4bcd48a9fd2a089a2af45157a18c6b4399d0a384f11c2788e75b0855e92a450959c84799a1c50aa70b3aa3e4a14f4b93225d2ad50a3aa495618f90cf275588f2157a2ad33538c8264956a8ab12ad5aa825d325486aa64a9aad151f331521529511eab70c8e02bf)))))))
(br 108
(br 94
(br 120
(k 8 5 16 0x264959f68f1f7130e207d9ce92a0a6d024d5554c92b26afb1028997d2a2829b21aaaa643ece695349131875523c4a91e5d26b0d488818ec545692b44d2a4789b92b531152cc4e8e3a41d66f1d12a4885f13ada5c569354892b4d93586c8c115a0a5c6f3c886c5491cd5224541fddf354c8992165f2831326b234acc425c9b11d4090e2a4c49b2b68d905293353ca444c5324890e160ba4d84dcae0a0c749277019aa44feb3)
(k 8 5 12 0x2ac7325a10e6213798a264e9921a988bf0af377f82ce6f538ea5c4d826acc4ccee08fa9c7566654b88687355a6c4beaa2893344c11f538eaccca9744873097acd41938de654cc944c87fa6e4e44c89d1c268e64c89b44ccd2f0526e4dc9b60939272a090b989cd124bc15ea7091fe3fe6644c47d6ea6694ba542de763ee269194705f5b08f8e8b723cbf4dcce6e2ae3612e9b22a8dcd44b9d246e6b1309b40927aac8c4a84a8953ad56464d4abc9c47c762a2fc3d87b2dc875b0f64dd6e2dd1f334b9cea6ef))
(br 74
(k 8 5 11 0x44c78a6cc130c9995623d27609e3350ba40887a9832d03410cb55d6e471107395887286262271512b4fa17236592d4542829799915506268122a12ec14093ecb74c14558735f953849110e73504f5427d39cee6e10279186bf93853de261b2c61a3c6b01d4e2c3478732ad3765ccd2e49c11f3340a5c9b8f13a84dd424bced0212f2355b2c7887715d5654c6743afdde32d3b24e790ba65bc43c67a4ad2710221ccb78cf60a0e6bf20a970e640a6c659be2a7d27a3c4439fc48ab6375fa849392e1dc1ce13571233ba0596284ff619ae26f9)
(k 8 5 11 0x25c8710f5b08f8a89bc542a6b79ba5ddf1d09f4394221c4b582712293b21c970f1958f15b92744d0e518abe425e6e1dca189893ced9648c9fa2a142f111f53a389dbc4a9cdeb6b77784bcd42dce647d6e224c51b2770d12f3312ec110d4bacc89850850cdca70d59a1df27503abc43e4e624af191d3d3609af9958889d5de3c51513986be48d83cc34ce77cd62613909186c9caa23d0d8a889a62791f4eaf92464965685844e471526325ad9417cbc56699)))
(br 128
(br 112
(br 68
(k 7 5 11 0xfb9dcd48595b3bc944dd3216e996e855a6d7a0cefb4acac9787dadd2a4357a2462a4350a17ac90fb6eaa45e91b64a14a615164a641ed32dd2222dd2ebd23619d0e5ea54e7330998a81dd92994292aa326a2dd0a1962f51f258d8bd55864cd48512e4d51548834d1c9742af61b23)
(k 8 5 15 0x2468f548734353315123478731868f26a8d84b9de8abf4c821c919dd7e99489944ace621b359185484acca9939d15ba0dacb073a2bec32e1a92c8d2ead2562662a10f2b6e93f16f4128f0b1330d1522657f1b91886a5d450c0b268b1500f6775fa661b3599a148d92b25d5608f55cae461ba8aa3d869517e8d8855e8959474510abd36899152c921abd08f30c4cafe8a958a847a1a17f0d46d0a9926a45d1b99aa48b91e44636956e9fc9292b494f61324ad15110f2a889964cd45b9963251f3b8a8a4cac958953fcd5ba1453dc5d2f0954b821d5ac91f67b27ce64ec970d7a2c46360a9a2c466f3f17e26d92325022fd2a2f61a1eca2c466f1503c993354ca362eb119bb76664bc2c28f4ac54023d2e919aa661a8db758626aad186216c35fa546584b9fc6c9d84c9374f0bd97d1e4a2446588525cef339ac364675))
(br 120
(br 68
(k 5 5 6 0x2ca8510a1aeb33e8b39ccd448cfaa2aca514b696682c9)
(k 8 5 13 0x9794592848d962a277234a8bf12326889c8e2ab3428771f69599491a549192b1ae7b42d66859aa6426d2fb2a4a2ccc34be8a11e4510f6526a1ecd2a928a514aa1562a9942b2412e8f25622e55ada14247353487b246b3428a29af2f123a7cd4fa7725e506461bcaa2475b6087d2fc8d8734e65625e46b342cf5320fac3488919a421cfac14ab540214ef1397c548a8956085648afb61cd5322cd920a32ce77350306ce6b13e7d89cbdaa23cc1122b31154c843acd22c3151304ef135e9fc9a9ae1aa23e772b1f61ee57358a8d56e8bf06bcf532c11658ca9259672bd04cd440ee99a3d162a5153d28b0d4bb26264e464848d15396acad0b12e374d62f5f62649137489a5d7e2f4dd47cbc29e7f7d9399597b356189912a1ec4bb0d333d1134ace424672bd0ee3481a4f7650fad59ea4ac911e4f8ae85cd64675))
(k 8 5 12 0x8918625c7922ac3869ac8a91e1cc244eb0d619fc30cd228c759bc444f88bd151e2b28f3a88bd1407732a2e3f9e68b1528a854c9172668f0874bd17a29fd52c91128a91b226464de6a1e52307f518a0961adade461e48a9fd869511248cae12f233597e858893b1359da3723246a91453993347a5c3a91228b35998752251b91a159228d2322a9995b5653344cdc998a0ccd12214ff1b5e8c313b4b993334449c8c99e95932465ce6772323627317999fc22b2b61915132649172b73b4bcf6662540ce59a3a644c90a10a79182973884ba3d933b919adaaef)))
(br 133
(br 68
(k 8 5 13 0x28c3f9053bacc4ddf2b70ea45d053e91126f257093913382cf428de22469b28cae2cdaf2b078c9e2afb48b2493ab2708e11a42fb5ce635e364ac9cd6c9a9353e8a33486982cdde22fc3a64a7325e3bacdfe991fe918750ea875983a90b371e3231373c4f61ed02b30439ed663e48d9e2b76588ec5df66b9cd42256f10b378c5d360d2733249c996f91d23ee92204fa4e63a26a871970598bc546b51162d502262bf7f8cb1e32b918829942630565bc41d2cb26de219c9b3c5f681518d745c19df6871054256a37b2ce6951fe5052b46e461e48aa4a9b398ff0ce19cff4dacc988b52725abfd3626c504d2854a9cdd2bd)
(br 58
(k 8 5 13 0x11b0bf9ca3c9b9531324aa3e73151fe1558accc54cd71ae958a9ce6e22ac322e7347cac9b8c39cbec3fe8e9b93793947264c38a90523ccb0ad6584d9ed6b5906f568795e89b5a99ce6264c332c65ab553311273556654c4aa9ed51673711e2ab332ce6e3d11e32448acdaf150bf338c313dab9f427d535999d022cdab271664d5fe4d51e0814c9e440ad4ce424659711bca19ea45aa851960f6d7649375a89bad53e0be794c89acdccb16a7d1ae2f996d550833ab43eb249a9aaa14789bb2d2a7395be4609f29c9377f85e935a999619df27329230596c39388f196122cb61c9e624745e8bd93cc5530bd24ecb8a8bd60b0df6f1)
(k 8 5 12 0xf916a7cccc46dae46d7e4cd276591b0d73db256a17a46d6b331e2204b565a8e62e91827f82f5af5d1fea9c55c32516e8a9f20f9a8a2a814a843ce46b85b9cd1ef9a98cb23dfe25e4899623ce6c322e3244c62abd22e8113e64902cb93a8de32b22e8aaa607d8a89ea83154094f8e8992de62a317ec378bec415e27fa3635c78c5e567d843c1493a56c95489ebe46b9fec910e96a2e197271f2d782a05423243bbfc3fe56f91059389ea049cc75f60917c8476491540c9e5610e455032798bc56a6a88ba0449d03311318aa4498a364dba57ab3)))
(br 68
(br 94
(k 7 5 9 0x2468547d449b93b48cf24cc4ce6f471234792342a5e830d06495673a8cac254f299cc44d88ebed45218534792708fa4c748ea622628f999494c68f3710a3392a4b913254f345398b748cbf0735b91d11f353c94556ef)
(br 90
(k 8 5 13 0x914c4eb05226f9434989119d9630e71d8b9131ce0b370ce1a4e61f291a1a4312a1ad51349cc60acd2e1f3550a63aa1a6b0677cacd22262ef1666751a1c48ce98b93d2274922f514b85de763ba1d461176bbc4414ce48d2f8bd46da0ee973ee3a26a870d63a8531e2b3af9498299c9188759c5d22c91376583cb2435be62626cb720b3324f238b937116d70ef2dd16753e88b1f62ddf2f122232e6a7d4c489889d5dde1fc779f644de29765c74a23ec6583bb25f73b0ee45b5c4dcd2415ae7d07d82cc40fa6b945de1e2a8b5cc97dc7546ab133218b72267d4588ebbc6922282b5c475ae712dce64753359882cc477c752a4ac8eb2416566f907f8e89892cce2c91d2936323b3928bbd4681)
(br 110
(k 5 5 8 0x13d5bda4a4b050510e26691a48ea8bb24a4851cde767fc449592511e39cdc4d4bf39caea2e1)
(br 66
(k 7 5 11 0x277053841fcfa70aa4b31ae7082462705789413c51112b4dce6e154adc228fb12f470ef32cce6e385231e2459371dcf7135f855444f9145928971f6266b1d33359a64789399b8f11ec28e5f1795941283177d8971e25260a6720abf8994717e329ac12f2b44cd605d929ad667d95451d05a283da265522e73a8ba4958e99bb8532c9)
(k 8 5 13 0x99414811f622dae4acfb29aac3c4444ceef22245e3a1fe6afb32835e6a7755a8c1ae572311d1fc9712e6f7888290554cdd1656c2aa05360aa6b0557c86bbe66a5120aa955c4c8882aa2e1ae0af14c81bc4bd863ae940b0441516899312771d3e482c8de2384a3c149dbec7ca764ed2327634983a08697492349c7735c4e0af11053bbfd3e0e98bc1470a22266e128a7c77931889c3411330eea37483ba8d337d9374d49a9de271d077899134edd2f955b2c474ae6ba5e4cc9a9dd961cc6743891d5489bed32bf)))))
(br 74
(k 8 5 14 0xbd12b7087543932a913e21d6a30d96ff1f2549321ccbd09b5493226465aa64e099a2c9ea613b2d9447916e994fc149d93b3b88754c74289324381ccaa9923a71246f20e69f0e6993e9aef98992b1f23e4bd3c898bbca0bed324503be4f05264fa8e9c546f10fb8b86e8c733232959f6c35b8795e8f116ef93bc99aa661bec978ef22efb61b75328f22e2151e1e2551e3311f34547423cc654c82d8546671459c9d3177793313374c742e888cad6ef96b87920ae90b76bbe421ce92dd3e3e47c98d6a5116a2d50a1aeb53199e261371113610f4574c75f681)
(br 76
(k 7 5 12 0xf13e546326662f4cf2726651c5c8f12b61842956e199afc215022829ad4de24f5aa3c4d598bbc1dd02868c94d5e211e23d861cceb35445bafb17a21b2721b471c57e1cc5fa145faf44357e4e50d5eb54ee2fc5b8e6dd1276e9353c8796093526af926b0d5fb54fb13)
(br 72
(k 8 5 17 0xb57c89cb75925e9fe1bac92f51e32c5489cb74b59ebbdaa354355961f665aacff3567e1ad472763bc5c76355aeb51179583bb2ce186885748dd7d90d355aec921a355debd218f90c9708c97cb5c4785acf5aaef31ccc6a86e9d4ca354a93e87db7445cb2bd0fb6eb251ec31d26e8a4c744086778843cc4ab74c1443481319362ac773397e2acfaf95a855ce4504f29a8559f437c343bce56af96a8d72fcd517ea4bc57b1311e3288b9172fa049591f533fc10efb93845eb6a9d2656f164893be4ff0774f86543bc4829498b82c99df2815a83a88f8bb25ba10ebf257171499a96d7ab3)
(k 8 5 13 0x5986abbcb33251e23c4bcef19059599c26f0a0c35e2c94d859b242327b2c87f8e32564a6d0abd10d6a9313550e0cab3408693850a0fb55a2c3c9e27d8793e566873e9332628ebec3e4730e64340c4c1f28ea1c77899117d8a312b51913474e2f109ac4df2d5779f44086a8f9abc4e3a21c773eacd3e0bd868bd15151b25e26938444e6622ec98685d559e41d2511cce21d5663a4730ea2e8399dca313559f536b5039c95c21f69b1ed3e4794922ec92a69587fcce62e16e88b2cc8f08bcccab47bbdaaa9))))))))))))
(br 147
(br 125
(br 133
(br 78
(k 8 5 11 0x6b89191a243facc536724e6aa5554d9886bc4c3b93eb3a48386b73186cbc648b3384215c27f40859b853e43b2c255c2225921b5621923d683170e956992e1146598ad325c27735d024dc26e7365848b2d468943a8412b3535899324a4992518a83e9cc389fd6626c7a92a6d139103497087186ace5e30c5fa64c90a4c7552648c94dc26d0a7117e95919447699226e6e4a9b409e7170accce1e26b1da61a1c1fd52648a93253123a64d24a31510e384b19f93912a9ecfe123b54d989b48e8910e67f70acd9675)
(br 120
(br 58
(k 8 5 14 0xa4c54a4af422c9ba489b44b248a9225e915305650a15bbd5334d10e304ed2f4d617ab745895196289ac4f5928b1169b1989ea542b5325e9964a90e6b15b6497a2a56e8b09ad5d929b21c8c4f55a4f5929c94d4d4899324ac544ca2456a3ac1ab84c93e5f17a951362f49a2f4be2f52b231da2149b64c4cce21c9aa5596730875f8c93b93129b134c8a226582c30ad7697a29315648bf0fa569444f54923b058693)
(k 8 5 12 0x44a545a8b5455262553944a0421d522a53e32d22117155682fa453922aad428ad0895bc5c2a523288b744a1d2aed146455264487f225164548aa4c42a262ec90932f9662259227dda1225f19245966930a32f9fc1f5925b9232dcce1f459a7cb70e6672a92b35a250a16f15568b717e8517e5b8b74f9742b4a35bbb45b93f354aa649885f488ad0b34089b146aa9dd225f6c8c10f5194954088aa450a5f15b51a2d26bd))
(k 8 5 12 0x28444d6e8b0ee5e859a1d42d90875983ea643d52ab721d462546bc4c89adc1829923a8d16890e15247d64851a157a2545f45a4c21d12273130289dc86b74585a96c8accc6b90eab8c98999d2656d667509333837ac56e0b799a6c32eb6b316a589b2a3508893045f16235cb6f52d29ca92ed458535ea2cc93ad865bd52a76ce46594d7acc4286623262a608ed898c123b150be8992a6749967493aa046b99217a8924c7912344b24ce2545e9924ac8d463053315a648c99cc8d163049587d648c9192a33b9136b90e8913e56b64b15089c97c608d78989aa549b9184ac8cb315d5c8e9495e949136bd7a93112b237099c76992438b1273134ab2cea731324d4ea28c6b2b650cd51213e992d458d694ccd45a69ebd9894d4c42646d3aab43a95b44a15c30d)))
(br 118
(br 120
(k 8 5 11 0x24c972865ec848eaaa1471d14755ad97c60daf4914397a3a9509f27a959184a956cb0ea4288549b0d2f19048d2a6b27e2325791dc53e06549cbc25d2741045a144acc512b76b9452464f89d978cb262bda0a5cc156c4c4c66a2e2ad152d74c68a35c9fa329ba7e9a514d715654a442b88b49cdc45d0c27ec69fcc68250517282474939d941b394145ec6a327f432b6366769fb0eaa254930a34aadc5b8cb21d35b1a7e9315)
(br 155
(k 7 5 11 0x135065aacae9f2ca595319195f126bda0ab44ce624cd5626a5693f116b744d057ad725a4fe820b7acab449b5c96a7e6227e4648c39a7c4c8a649865d8c3accc9339ab450e7ed790c1448eb60b19dd0eba227359885bde45b8d72447d55aa49da864ee465713a2dd565fdb333a0865a86898a1c74876f1522ddaf33a48085a2a249ba0b5cad0ea4ee8250543aa94103ca24eb498eb052715)
(k 8 5 13 0x11913e2dcdf0513e27cb1af88ed2435c9fa4d05531511210244d05aebd13e2de3a2861b25faa851a24a96bc54b127c4cd6f1d22a542985f379962ab49293218e9d490939273236589f0eb2116331898a08d7a4cec9889f47692758aa742653e35d231a62e22ccb1320eacb56cc46bd262a19628297282cb43ab410b415eb5e2653ca494232d5b7914232d5a878e88eaa448af43a931227416ba734d1135b91d5097a875584557aef22ecb1963a9316ba734d13b8a8ad508ad5e91d2b59687408cb1464bd246b88e93e1e4eb497789f504a094155ceca49d597150a4cd596454510d965cc55a157412925050abd6bc4d3b45)))
(br 108
(k 8 5 13 0x2624bdea8a84ab0e2e25448dea912b40bef54895a12b459cc5c1993e2acf14a95b15a08f130c56de230c619c537868c31d49189a7444e6ead9aa6445d3a2544ac8d3e555372624266a9d08ab2e62f53aac48b9865340d6f191d062a50430c8695f0630eb6f19a897c6461a5f0daa8a329315113650a3186f18a909436673595845e8a730f3651e32f0d21a5458c887182951e393a0924255462328abc50d4392307143a8ce73b04a93649cbde27556af44553e32d025066e4dd7b05)
(br 138
(br 142
(k 8 5 11 0x4d9274328a1f4a29468634aa45693ae90bdaa864ad4648c95aa4cca192b50c95a9fc9b8b6d36762f464d3686937883ad0cbd2a4c9558e94d41c537aa9d53b210cb156694a84dd2a2f99cb75e8ad32c3f89d65d5424e8b376481c526ad1a4a18932c6aa56bbd53412865194308151e0e6e1cca1946ab2f5de09aa8d6aab3f87925455cea3245a97a8104d9e50275a1a773714622e8617aa377aad261475b08164cec4a89b778ef5dc599c4cb549d53b49)
(br 88
(k 5 5 8 0x1527598cd42aeaaa68ab2de8228e3224cc0d850d9aa7c8c89d09d55cde82c9)
(br 100
(k 7 5 10 0xde48e869b0ceaea0a3c4a3b29a4526423c50a9f09945e8a5248b95de2103235e8870770ae5fb7aac48d15bb411e2123354f8c32a481048cee8228c1d596c39abc50a1873521b2128b416e9fc908559a8a4cd499ced3e1351d642ad61933204378a33f86f4cdbb3ba0a7461844cee824ecad8285253f3709f488b361bc66a93)
(k 8 5 12 0xa48f143523489210599d6429d4f8812ac0aa95609ac376769d09356c5e8210d61a74518730dd3abc50d61caca28c335878adcfe9f10d61886b0d3aad9aa641eb49b28572dc91d5426c5f77b5e823bc518a3a2d24a2cd499a766bd043592ac34e8ef1af491dec3277411e235e822cc952b5873549af4989ae35c9da7cfe13ee94988917b1915f1273b4fba50235c409a4aaa62a09412053f330d7a0a622449da7dd25717a4c5d2939b889075958d7b29a4549af410fe9f04f659221829f2464248432d524c923413fb755705))))
(k 8 5 13 0x1bb65464376ca2d50dac87f70c5c30d134ea1b2f1ba86884cd461c5ceb2b25e32cb74bc285962df0697a6a3916eb8d06268c92114f9ac24e186a7c978a1ad42d55713435122748cb2cf59189aa2c3fc5dbac90ad6e97a1929f13341a2949192374a7d368b39978c90c991864b766a9f192376aa2b6b3192dd9ccbe1a12f3519323191a4967436aa918979aa7c13eb3b297a648c927a9ab8425e6abd86cbe122cea115b225deb52ce389de59c7191d54778409c2715a8bd4a92316675aadbe3a12f2f48c1de46cb273134644a9ea51c74102cbaa8752152e988755e86ece6269d1962f53b614dc498449d44269a6e9f48c902c99186edb46eb25399784fa244fa5d399ac356333)))))
(br 133
(br 155
(br 89
(k 8 5 13 0x1bc6a8b54094d0b540b862a9317ad91c2126b57ca245f89327d6a27cbd709d40ea774fb2c2d5024299e1e2bd6c87744a8c3399615c50b2c1bd023e43ab253267399251f25a85750a0450a5664a64354b51aa8ea85023250a6f5186732c1121d592674c83a95d42731aa4886f4287cb565a0ad64cb59e2f4f9285b21dc8144a8c7b5b087102675a9b227c933a87c9226717ad917a890bf2d4ce75958508895eba63ac10e6105498b54ec9419293b0893089399d4dee11414caa6354f25f89324592f9338a127e36d7)
(br 107
(k 7 5 11 0x17ab512b4487ccacea5f136274755ab3c6084d96a3f67d5c262512043ea6512214609f4ea1d4cf5aadc192304b7509ce5633c5ad9e7319c5fbb4b786764be537331027c9da264214754c9bcb50449353ea75f2c920a608891d56e4d4c907ca15124c4eab72fa84e6224b745c4c075569aa6f608ed2155b2b7312757e08689c54ab867a9be59293)
(br 80
(k 8 5 12 0x4ca0aab860a7c2c53e56a656e9b2621535b1da593251247582cb14e0e6408ed8295d360d276a6d6e262609cd973309d569116489516f5b16e9b7ac8c10ecb9f957136b77c8d9608275aa4fa56722649d1354168257662ed5686a9a593130409b2b7256b11aac1192991b3054d8d91b24495c34ac422582876588504eb25f2d553a8c768b71dc5b8ef334d876c4c32cae3e6669b2268d9dcc612b9ab0476adc3489f5a876944769f56e9b1822dd523b626524e199b2ce675)
(br 100
(k 7 5 11 0xa990c28c9cd76a628eb30d1590cf33318cb4ad46e9019ceacba98889f465c36461e22246786a6c929d2aaa9c48e1a77519112d22459619e9b0b59ea9c895bd470d033a9d46e91ed6c0e675495c244c4d95a55e56f93e849ade751365ab3c9a97a33eb2f13861a1cc1dca789a2c5395965a8c8a93d227597ca4dd269)
(k 8 5 12 0x990a391af47489b48889a4c499455a23a9b60a2c4da56f915a2b51625473658952b44a8ad869e536b702b4deb71da2b3558eb2c93a9931436461aacb2b234c349ccc626750f1958f911226df32b3e8bd2dc9aab47727ea707328d128e9134fb2dd232c1d69f811361e5975598c144e8b19c8930954e9633929b2b1551577cab4c64748ecb546cf0670959cc4d264747ccad46895387310574c94318e67565893069399d4c120a8916216439a257af51822253182852473339a4eaf94dad43b90e26c56443932f94ace62622e460ea8b10e29a959c955928772147c9327d3a99c91b2cc64c4f11823c4b68746d26bf)))))
(br 95
(br 58
(k 8 5 13 0x24c49a143184b59859b551b49bd4116c34887f18d3af92622665e22dda2552f262ed4e9310b312f59cf67226662d50b34f6724d6629d7a8a714f1b0674dc4c70b2c2151b539313d626385974726a385219eb261b231f24ac33cf5316ac1424cb3ad8932ce56214cb10a678688ac9417d32d5768ada64509314c939a7864a16b6d5085325aa24c5e9ab3136a9c4ce921369d13a63919c49991b2755b91b2deb550cb0a221c872b61898cbc2dcad264bcf51974908933c844c9264d89925e93417173d0f95367217c61cbc34b2e7aa11323267a325121225a99df30d14d95819cb72b379494f4edb489916a6704326e56cb82cc626f1)
(br 73
(k 6 5 10 0x494649536bbe448898c4d122d5821f44acadf2f121a17cb51154cb554e1157ac347a87d89bc42cdead56484ccc4166994e8795e8f542c34435479685f4c4edaab55af2f061a9d221f292acd931b)
(k 8 5 13 0x8b0950da6965b0c3d59235d32b3162448539622cd0a4c46cbe52b2ba0819e633330c979c2b3aabfc245963e40c69b33ac56a166891662264a670b122a7f7aa657a2f44453258bd4489324495991b850b0d0992f41314abe532671f221532454d95ea4444b262644cf9618f91331b59bc4455222544cc544390d61a45f22cc59cf5ea1333117a4ca62f51b44c4874896a4a91536be54e07f6bcc5da425313b562d50d7368a0b5c48af56621c632cdd235dda32436ac42259687508b322a2f4ed9890d26566670b34cb5c8ab264a0cf2b2441fcc6c91921445344b52b31b798cceb10aa1153e8632a9fe560fec32cd2212d98acdae99123318a0cc47d61a1df29d)))
(br 145
(br 137
(br 100
(k 6 5 8 0x26b0d1429e8a11429153b5433a5e9d04ec54b59e85aa256620a8925e659d4faf12a6a09419a93d5043569f351f83e94f7114f395068e4f4398594ead550ce4448bda9d0502f5)
(k 8 5 13 0x12d4c44c522d50b7a9a1a2b2b2d3d410d5b6ce4a0aa650623317cad4b083abd56e26d964d49e8919a9f4f58689ccbccb2449793576ab53a4847ccc4b692a9792f136b77ace49c85bd1d397ca45aaa104aa1df225442b0cb34c88710eb5131829b2b71b2bd16a5e9323e50e32c449943ca64d62dd174710a5e8b310a9933899275ab39488b709522a1d052624f53143bb450482cc5f29ca042544aa1db2bd0b3379572a53699568cb27a98ab4950677c952570ed6589b22d0a3d5314aa241dd6a59a753e0b0a8673652f290a5e2f4a19c86aaa4305aa9998d34289825a85b3046aad4ce284989430513950b556e3b50d07d549db7165cf4eaf1))
(k 8 5 11 0x2d45987d13675b8b245acc40eaa12f996354f153859897996b3166a764b542cd923266af19ed6c142c96a9354c442522c90b65aadd964d446cea192d553a85674f09ab25f24beda485360f95aab428d36c9192244b526ac97cb554e264b70bd568abcd592f12b23e4205425f5687333c38a247ccd592b31aa214b53387cb0c6aa84ac896d1df2b5488bd1317cad55a384aacb426c8b978a130d473d1867ccd592a7ad8acad46ca841024e8ea919eb244f5925a8e1508e151d6d970d))
(br 175
(br 100
(k 8 5 13 0x1120f122a8123a4e5e22a44a4cce10aa4a442164ab10c69d122588e94ec5439a24ef130c37c87cb0ca3ad837b0caba1a9324a3fa8e563c4a48d357090cf4e949e2e26a70e644c8e2454f13a4767839c4c1ce273f44b2c14ed57c87ca4499029e7a6f13d89a85f2d5318cf4ad5b15b6786f2927528512f503ab5542256055428fe27572b6674ebe4e60ad869ab1549b5c073678ea591253fa7d0228c752f51204d4097c338e186a3725236568997a9d5264f44ca2492a4c75132284fe0e699448ea551321429f3f91246cd5272a13a86a8ea8146d26f54280fa7524a893999ca0c6c1fd0a10acf1427fc0a8cdeb3)
(br 120
(k 8 5 13 0x518ad6195b30e9e224488d2c30f95aa8e56a70ea488b616d4e53c7696d5a4c5420ea9d22aad0854c9dca22b4750ea7725629d0a8925e0ee7da48428ee7da0843867a692fa49be62f95a8770ad988852b65e5f5e92d09f27a989d48e17a47126672fd85831309f60873448910ed51a7cbe27c76b0482a254220b3d1ab392566a8ed2ccc4eacb040be49f21a24e56ad1687ad3d131aa2053a225320816aa8498be5472b2c84fb2c53912a31f22867a13e9d24c4f7109319e561553e7f428990bebd1ea32ca3428f933ce4662624c55b1b15a2869e0816a95aa10bef995a8cdeb3)
(k 7 5 12 0x6acad131aa2c4dacb11376b047c87ca04fe3e5b208e3e55a814e89d35daab30a16b837cad13162cb17ad72aa1bd124969244d2b7ca06a62cc2c5972b7f82b64b4f8d86b92b0b35346d66e1021aa74ece56628c43966a795be65ab50cba0856b2e264247cd0656166a3212cb988b332e36262b50a19ea629102fa867a989662cc48a84b553cac8986f9e93159b5dab05)))
(br 55
(k 8 5 12 0x930f18690d33e4aa310d61886992cf5184959ea3a7a9c4983fb042069a0be4ba9be54630c21b4d7ca8d4f2b08133cc9a98a9a8464b3e5a122d58294121a4168225ea19cbe4246724156a204429054d9f5928978c4c41482917530cfa9d062611556882be5aac949b5c5fcad9c2a9decce12540ad4929e2ad040cf702c91e2434214fec950a4b4f0862b5b21c53a27aa78f9a6a04ae17d25a9cad46b31ae14ea39590d89851cacd71af1b3fc3e61a14ea395a272d5a88687ca8e569b25633c6a867ce61b5b1472baaa9c19eb63e526d70cf96c4d922b456d945b82553eb744d3c319396a99229e9f2b67cab56e7714612b3f99ea3a794f19c44adca683ad3512112b7a79ce269b29e959468983e69a64a4d1267a9de39b)
(k 6 5 10 0x44c95be43e65610ecb44c7ca06a632dfe3e65ab522615acf65835e9b2b6ac148689328e5633d4112b6aa4dae4543560af90d597a2c415f2778987094148c540fe9da7b3c5a9fe4ea2596c9))))))
(br 137
(br 118
(br 107
(k 8 5 12 0xa108939cd4679e2075216667350cdc3a8264e75b568a0c544c8fef94a86b2649e9327527a45a5512045a252b411e29ba7e0a1fc2b8893e4fe73509bc0aa95358991328911295678950a09f5224aaa4990b29bd9e8282ea841bc8aa4a5682899aaaca288cc566e045a2849d5e6f4123250e6353378888abcde63530f208b53cdc8da250b4108da9d0a2b4e719119266ca39cb52e25482898d66828955af407f3727407e939b8734eaf50a26a9d0f24ea4daa05545a2437916226caf113b2f049cdcde4d5562ad3af9126155474d5f222c36a4d3598b5532bf)
(br 86
(k 8 5 13 0x49d7d1126f1b04ca1e6215e6e10ed94ec8c26345918a71d474a6a571d25ba7e6e21d1b0cb3e9d3374b88121c9186b43dfca099e4bc6c7484db3d6f370e646ec75337c141d4b64963611b4bcfc40cc60a5042b88143d146c94561a764632caea0a7cccc46596233234c60a579ba843643ca7d9625f4916554a2a1b2b2db64b4106f43d144568a2ca3668a54c96825922a32e8a456827db3882cf5450de6594132ca3151419bb0686215051d43ed2451c5b92d154219482a847ca04366820fb41b4ab250525c69645a68227c93af84cc16b248c2fadec66f12fad905ac91522a82cdc9ea0b23b1a6e62f1)
(br 79
(br 163
(k 7 5 10 0x22d35263451214490a1d45491c4ea14f2f11f22546a9f4be23653232d51ab213b88cc6c428faf126217e32d523a841327dbc84c966620e7310e632d1642bc4f209b6ab041ad1208e7d0f23ab54becb50c8c548a13e92a3b8a10fa5f458989f4536331b0ea1d5962a4b2f107948cea9d35a5c50898d247f3c9496082259741828770792fa843cb05360f3410793e97d62ab)
(k 8 5 12 0xcb19e9ac6c658b7205373726e6f0a94489b6082c9376f65bc443882a466b3a89bccc919ac4de0a436581aa7f359366f039cc667375ba8409150c6c9b60821cd73565aac0fed5136f17c94151467a146f0c149bc4262d599a86be1053a99c45b2c50842ba502132811428596d144a888c64506af2dbc9112a44a96fb3cb44c52da9c669b1b0d62a491508a1428754a835b2cfaf11861e59632de29d4b85066662c9b6785897c46284b18cb2c5252d1d66ac1559310bf4528a58e7af12c478a7429982263196595d8311965b3e4771))
(k 8 5 12 0x1ab212d214542284a72f5361429b6acc429a978d8a95589891699152ab27a4c549a6a85ab190990794a91663051236a84e996bf0924ea5e620a1a2dc49e850b2e8b692629ea8b592b2496638d2c9450895fd0c3e50ea142bc4506364d91b236b73789b1365f06f4dadc21d4e21e46cb788d51aacb1964146f4dadd4207c9f59eb71ac5b9054dea6133236a8464fab77c815b043e5826713333cfab7a0a6c4b4fa22636595054b4a10c66f20a9b8d550a6d6e07fac9f4d565cd55608932bc43b8429fd6ea110e618bd26cf21dc42a1d432320aa9865c663610aa11966b78a5c174d91ab3da086aa4323067284bf412a7194daae8e91))))
(br 88
(br 100
(k 8 5 13 0x147454869424593912444a1a674b9d4919f22acef32c7ca4cf20ce25e475b21a65aad1222c38a5c9f28248ddf43077605f30d40ad43bc973c8cb408cb50874a2a1d2677ca04ee9d109a3941409416e86e8a3a2e4743102a177b54a093513a3568723779357c855ad433d6c4d5dedd16aa2a6af9999211ab190a18bd047c8b55143e4e73523d7c4e93e0c7414d82ba040da57a68ead545945282f539c8c6a84594e4627b419a9417aaae8e15639a7c74a6d9e7d14d1ab23a092328b111ab417a8894ac679274113a27646ef28a9e93713a4795be4fa2d7412aef9236458730d58bd064627f410e645d025146ac5e832321d1c4bdea57eb657d377cccd424943ed1445cbd1719e2493739cd5d285)
(br 79
(k 7 5 11 0x25421290bd6462652142417d0af99e8a292b3799a84549aa255f2dd1521526b4e9413746ea833548d5674b2c749374544ed1df21f35f464998953a52f3909e926366a9233e53a51a688ac8c3e90d4d8a142be4ea48c91c244e44b8fb419aa461ddaaef137a688cd362af955ad42249a9fe4251d2d84855dc499ae22e2abbc97c25c4eaad3325a093114d1b09e99c4c66f3951edadd28f197c9d2cf)
(k 8 5 12 0x14ea1b2c845a94e2d4d526662ef1313c9425abe4988f92636924323ab9218ab7419e460f2817cc64266ae91854e9ab5409676a82159f2d137a6919a3ad5d212a254b598c8c6e8dd4a90a0abdae634d5acddf23745ec442d6caa397a3554f230aa558b528a508956cd5ca7918cf17f570b533a9e6ef93ace44369a6c8a2a322d4e9b493d3a442a669a970b73ea1add8b8e92fcab0735a9253c89d42a5c4ca224c5dedd9a886afc53a6a53666b5131afa7a13a4bc368edd13710b45b2c65f2127193e4b399649418ebef93383ea74734cb744486ad04e99a83ea7426c9d28d35f2b516a4e8f94085ba2eb544a84358f92dd175a97a1ea2fe8a9d2f4f22f4a0a3229df2b540a5cb2444539335abe48887d515117cc64889217a93559435a629bd3498cf45f8954652f477cb74eb2b)))
(br 108
(k 8 5 12 0x24df23e5029d1664496e5f9e2bd1114d49ac944f56618c9aa657e55be53a2fd1110260a4b055042ad7ef94a9110f5919573526b250bf5985face8251d3178be43e498a657e959c99c88945829379a9454d4f112e9b9860e6274fb530e64c66b5f5fa55f22461c5e2bd0a1868a19884c64a9d24ac378be4285f305a387cda47ca8414345255f337464b2925142957cbc6727517e3793a2ce6a143392824cd14167375fa8250cd42ae462ae82508ab78a55f2142f930c205f2619ae0a26b2d25b23504456ca8289b0d621b159797d322b69b5bbc57a9103ccd49ba557a2f49d77845582b32648aaddf226a0af359bbe54208ab727ea094528b65263419181bcb8c54b7450974dd965ebd2b65062a2ca795bbe5e2ad)
(br 103
(br 124
(k 8 5 12 0xa78ac6c3aa543986b9d44da052a2b56e282ad37835d6f37b2c1435c9bce52aab12a4c51b56843ab44ea444ea6f3959b7446cde9b92a262a74e91b040d0556674f931263052374116f374884fa1a5f29c4e8bcc6d3e472f28690d13a275026321a6b53a5e8e274a9d0498931299655bcde72b51564d96624c86a9c21d021029f246beb313e1569f2f9f56a24c1d5ae9725f0d11549c6c2f8d746e6e4f936815683999c9aa242a926ad0ce14c84966dea726e3e9d297a6d3a08e6b8565ae9f29cdc4f92659c6c498936b8afa7c91598e94bd36810539b8ad07d379543e91c1bcfa936ba750ac9)
(k 8 5 12 0xbd13b2d11215b15a9865a5c32d2f154fc1412335428525025f0afa4692858a98120a21702bd4484dcbd3ac917a6e92316a59e82811562ac4eacdba9925e19d4355888aae6e27497a65ba759c89686ea5b2f9c855cbe6a136b7a0a642056abd4889ca64a0a6e29b379c83c941409669d2d6cb114f8792444890a9b1d24be1a89111918a4a7e6e4f6827d28a4367257d15a09543e85ad7e1a224339f4292993e87d1cd124755d1c4883aa44fa26aab4492f5387d2f5369727a13ea1ce49e8cb2fd0646246b30ce538851c4be93059c8cbe9b97a0592f5))
(br 138
(br 124
(br 78
(k 8 5 14 0x2b43f932f114e0feb32823c886a9cde9101bc5b3fd3491d06fe7792b27c4f8b27f239f5e2c327a488f20e2f1499492926ba5ca2c8ca3947a484bb5c9ba469af1b78d50e27507349b5ca2bf02ccac29a7daa0b29f524951e4ce4dd4925f415692b26c167358dcdc59828f5f2ed24d74148ad4504f22245e512736b89b1493c99dd2144318d543835409dc4bd029b1ae19e92892a886c6c891dc6bcd474a6d22c9)
(br 72
(k 8 5 10 0x64c8c13f454f5ab0508525486afe8a2169af1037d7d3e0b34096f53cdc1f52e64d16cb19037b554e0b340ad46aaa68db266e15fa98b70df1ba6a063225c4b90ad709b5a8b5358b343d4c24c49b5d0a1264d1264acfe7d26e8d88733acd6b4d78d24619666a8b7448b31ae6f3f8d710eb51ae6f0815aa5d2625435c78acebe7f07d6b93d82a4d3e0de2cf535aa045a8993ea7a25c2e89733d7e92f103ed7d6a1be7ad535d043ea1a2824f9f4fe09a11b298672dd26567d09b3385313667959ad6a35d2aab)
(k 8 5 14 0x10d5f8592cc5fc342fcdaa79587d4f814e4484994e6782accde2250d4bcac788fe9f42a642fd120f1609f4ea15f78912550575bd9c619f44d434d160ae94f9350de0de45a25e24d556b728a5052f78956bf6ba54144d23c4b61cc34b24504853ebc4de3c41ccd21ccfac14b90d1d225c9334b254ead049da449a0495a68599934d16e9ba49614fc4bc5bd86a615b53b2cd46493e24cad35d048c95f2dd3e569d349348428ab4dcac26e561aa471e2829666f0ceab4f9fc4dca25344d50ec10e64bd1cea11b2fcdc974f85b204144e69756a4cfab5)))
(br 130
(k 8 5 13 0x156891129f12e112d75597c569ae25cabab854b56868b15627ece2fcab0a6933e8856bc64338996a8c115795d4d2e2f54313e58cd722e835755cc42168e0c9a9d1461a8ab8cf5610994fcde2fe8e5a4b489fbcd16a7313a89932464aca530fb1b04cafc4c95a97b2d0d160be4c498d1cea48842a6c7d4faa42fcc117e56993f8658952168e4c55aa90ea5a840d155ac928e51e46995384c68e753242cd0a9f1925154d4f85ab5cc919961147b4a8b3113165a7cea1af415bd5c5a68a246825056b6544bc4204ae48945648c945891325261928b6184dadc4bb2cb0a6a8528e1458d9035f63d169305b94d5a9bc85af9fd3ee9)
(k 8 5 12 0x9ea7d190ab4f8ad28e4e9473fa7de34113d536324c42d6ce9f152d7b4b544c5792b426e9b1978af4a68b385fd4d26852caada2a322ad3f59c29ece50de2f5a0b24215e20faf1618329364ebc522215212429d4f9472743c6c64e95aa7a094114356c657a3c4912820b34c9de9fb4a75aa2144b90a77282244ea9b29a536424f6828915a5e821cb76f0aa2d4d3212c8ad0d5a69d40eb4d2bcbd36a716a5394729e82f564c8c4c8792cebd12e5f86aa7d5699a084ec86460a7a4b25d335)))
(br 83
(br 158
(k 8 5 12 0x9d2464eb2482a828920a2762e9712d5053208559a85aa4344365e8114220566d564bd461826d96a198675282b564850b2cb36a8af926b510a25d2235672215869924615a9905aa4c8937834c353675b7b265e197311aa2632b65a546b834da5121bc59b5592b50c92b86495d2ead16644826a453235cd28582bc42633921aad1234e90d5696de24e50d4b882cac4aeaed5508a110d978de4bc97b554285037a65e20ead550a75662844a8755089521a509d522d507550895cc43a87531a86de9d5f81bcd73adbc9a8f122c37a05aead10d1ae9326c979365f13630d05379752206f2ea44d74eb5592f9)
(k 7 5 11 0x424d525ee915fa29aa98d04b29ab19067779ab050c950a0b371498ca0a5151910b054b819ceab5085a2a0404bcd54531dbd929d16651d2b21d6a22d92d5af89d081a6ad4a695ac91050d2d56482c90a695ad5e6ef9))
(k 7 5 11 0x27e6b8127b57398ab0a6633bbe4889096a875156303316ad341fc8ec30fea291197acc318634c83314d86d5c913a9ddf2dd0b3cd4d54c9457482ad6b3126a29ab5988b2ad5353ed7c09198b741f4f361af8c955b54288b34c89a9f4439baafa159226a7d55d15f3410990a66b8d7429aa19c3189b33a5e8ac91aa19d2a29ad5f337)))))))
(br 119
(br 145
(br 88
(k 8 5 11 0x9908b9ad0b6717a4c8858ba740bf1927b175aa04287218a8792ca6729a8ab2c19cf28109565aae321961aaa7a1c5c6a84c8f2d5338d52ac4593d97199c9d4549b232c22ab5116a16595e6e4e54712ed915625db23b636790aba09b315a18a10cb28ea6b513b99933566aa50b54458816594612acb3aaae331d06b28cee4568e4cc6a9e485113415082ac29cee336d1339d91951d57412325594351c556a9f2720ea50b54851034f8c84ed97199989d15697102591367d0ce51597190a78cc6e7ac9)
(br 108
(k 8 5 11 0xf123aa11e246d429f03c8d69f7693127d3a27c9b1434fbb42453b1d3aaac489413c48c95b88a5d2a464a0c754281033a54e6053d563b114e8348878e89d389d43e50e915588aa72750f94ea4532bf10244413ea18dcc4ea102911021ccea4d5429f4a850cdc50a7d5ac10ab15baaa2a87b383397f1146cea45455d54ac8cc556873ba0833a541467726c6b7888d9ad5691286ad348acd54a289b51c648a855c56f2aad0e3abd)
(br 118
(k 8 5 12 0x1310ad65c645393e26e634509f65cdc4c8f9438d58c8f9274242998cb548cb2c6182fa2e996ace4ea27454865cdd3a878eafc2b731a28c16a8bd17a6b8d93313a9f1391ab193a919075aa93b394090d9697050d12cb4a86ad0c208d545d3acb1392296d1969b6ad1c4e519275971d3a8891e43c84944a744c890a25353ab053e232cb26c25c51e2a4d95d827d0993e58225d966b48aac4fa3a908aba08892824ea42adb488b504bf46c8e8adb4b2e6e2ac82a44658829f5129f988a314655a6e2acd590b2e32a1)
(k 7 5 11 0x13517b1d13e0abbcad63a7d1f20f555d353ea3cf4b48f10533a8b54593eab088aad2aa98ed0c356ce56e422f4a695b6909fa6c448898627e972fc2657f210fa3567af1549d4a9a8a9ebe62a9d0bd988a15193a232670a140a8daa32450d9281055a1946d519240ab4518f156c641d464be5aa16ac9788f156c144c840a2d931b9e83aa64f5236504adb391baac645e945506d230d52242754cd0e2aa7))))
(br 138
(br 85
(k 8 5 13 0xa69308e6ba4a244d77ca8c3e66a448a6d55193f99627b4d1bb351af411329a8d7a0c5cd613f2b5188ca2f2b05ad55174d6569149c6c6aa4a3a9412329f232aacae363e42d68e2544c66e89304ae2550e7516a9f2991b16a530873a8b57ca4526086494fe9f2454753162a695503ab55e34d8b9377696554c9302ad54ea9f17ad788844b5c6b8b54fa2c2d493262a9266f275828794850516af122265aa42f66ed91523065707d1c50e0f244ad516939bd263a1da6bc9454851a256a2241f4ae534f86095c6aafd226ba2e8343)
(br 75
(k 8 5 13 0x22492ad4348e98e845e92697888e9ae831b1ae2d63a45c2fe431daaa32137aaa32989d498d9c60be60a3545f1b20c6915abe682584504d582a7d973320a439054f882a25361d492ab49bc749b8573e60b2b1d24083595a575e8ac1d49916a9f35c6c476c2cb3988913147512b51da4445acc60a059568e933ad5f24ae4b571f2446aa2d6331b49d4c596aaa09176e890a8289828c12c440d945e8b174ad4c64151d2243a90544af4246920eaa70f1496568524aad34ad52743)
(br 95
(k 8 5 13 0x11920b3120b550d58285e9b2ff0dda48b190a76ab332ea524b1594edaaa0b4324a275f213af9438b12649303ead438a75261e29d4c89d43be4b20879bc44789524cc1431ac4265e21333533b0c2d632485174cb54438952d46721cfaf93acac4a8e94dc6cd043e53a63588c30a9b0d0d050fa1f2953bcdc22ec31cd52364bd4d83c68ea9459114ad54ea112b507d45aa432a54549377ca750e5545ad0d37095274e27549c748c88b274d5438d52834323a265aa1d46aa2e8687298992ca1e50ef92863e60a4151daa8ff8c9d5863646ca326d2245a8996aa2c5f16a43be52691)
(k 8 5 12 0x29c934d47f8d76a8b4b56860677ccccc63544e9d23feab331d2aa8cf531aa3560b4349ad41416ad0cc650caaaa6a19d586dd2a61d5332b8872f5124988726a35e82c10e61ccae2553a4745f49af5e22869f4adba23a205ae4d9ccb09ae3e47cc750ea31aa35d7a928d73a87d21c3a93e136255467d8ed35f29d09f1f333a691d3189f51ac44f95a928693a91d4943490a754493120ae90204ce95239747497a464ce8da44be46ca69472b02ae53a6965e2164b7792925353ae97ca4d6b37))))
(br 118
(k 8 5 13 0xa1a622b59650d3360cdc448f96185723a43a241cd3e4cd0e27c54ce67546eaac19ba848d86746c2b6ad2baf40ea592bb2c10a5756a4ea64dc26d830509f8288720b318cb2e66971676a953889052671922e54e6e098e0532d58cce4ea137a99cc54d2e50e5a21e6e9d08bccd2ed58eafc65926304cb28c938d85e83acc53732c2ba4d3627d63111ae968d74b64b1b1962452628c862f4cb4d89f58c66a632c82941147054487d1ad8228c82c5c87771124fac686ab)
(br 108
(k 8 5 11 0x8923a46444c75433710e4889f3c5124acb112b50622894aaac2750206badc7455902464eb1115a275033339a5c8c88c9d427e228ca052e0aaa1c7550e229756b048b96225e3a0eb11039926973ac7424e3a0c6794b91d222979bac48d8929c51b4993726a19e5b1125b1ba9be53a18c18e229921c9109cc466e0e735162306a711aa8b18c9d52abf06723646e7e6d0938e92bb491b12a73a0a257e28c609d41d67e609469155856d4c3983595c8ca4a93a990922f199999c5062e15b3b1d41d56263888aa9e275494ad8ed0d2ebd)
(br 88
(k 7 5 12 0xf90ee8cb7445e82376aa49131376aa9d22e46526d512114709aa917a095328e32ab03a87f9aac9a0d0d2e2542fcab3fd0dba45cab1924bbfe1209f35aac13b53ad52e630e912e675a8974f94d0e944cd59293156a38d861cee333d0aa908ee0fe90b757e4744d4a9d36120f2dd2662e674b86a9431433fb55bb17a08bd9b8f925c282dd8bb563333)
(k 8 5 12 0x8b9092545e9433ad6e3a2a63562f351fe4f87d8ba3a6bd35929706ab2435672998bb7414339a68a129ac97ccdc20add6a8f9439053e4dd7f90528a98a0a8922e324a0a65fe2728c89cc5cfe992724860a45e32756ab757e0b52da4c1d4bd8c8d582919374359d62e4746a8c984a3a75504b2884d35313ac15fe674b864be437632d520a2d656ff1fe45d3a2747fa6482899a091b0ab176ad0c4389d4287fa664a2ab17464eac36e878a3625682934489d7cafc4893245c84ad502099232813199e6646c3ab541d6366ab240ce81a095b50c8cbc450d931b348851d5aab549a5e7aa7))))))
(br 127
(br 155
(br 153
(k 8 5 12 0x292bd27ca1943a0b241b35716b31a6c34448b12261a4f89b2fc98b745fa1ac93a8c92569d0a6a750c44a0921aa9431d04e56264afc49acea6ac828697b2926a7064c44d225562bf07721c446b2571ba9f29accea2cc34a9c98c3542e114d868c916255ea7590ad648bd5fa2c29cb340962a18eba43a54d10e14ccec91624c90b6b538a69458e94d6ea636b4d853a1c6791542850c45321ba9d4fdac60d5d66f9)
(k 8 5 13 0x13b58c3791965acc658b546526b121a498abb2439b2d662cc2b51d10a3a9eac9398952cd0ecb1398c869ab9660b14d48e9b23a9d2cd9765a994d0b1b1d64a6c6458c44539577493932deb1d2927aa3a8693f928c129c5ab2d16466764350b65a1b3c436762fccb17e93b1886ad63c596cf0958c8bd8e888a24cf65d6c93a994d44414f45749eb1d0a4c75eb65a1b64648a74987d16c4f89f70b2d6647464a6cb323a15d922aac9678cf59dac47456a1a27459aa4aec9398ad13a54b24b367b2ea6364cf23a505c2a7149b29c2b31c25057e504e153a4c25d2512270acd261493ad551d5396c2b8cb4f8ab2a63a26ca094d9215c2450ecb141a4a9c6499e0d2873254e5323a4b9655254e9378a2e8715))
(br 95
(br 73
(k 6 5 10 0x504e2f516b1910a354e1538d529e36365f32b08953919134a745941465f2910a797870d564a8c94925c44b8448a4a2552524b175262a23a47632716cbc68620a4ab64e112e6cc6e5675)
(k 8 5 13 0x193250e648856e432564b8459a1af90ea3264a17a91141a4c75ea193257c8a11176ed5425c9ab76ab5b04764b555e932e999a74574aed95ba22c325ba87318c92648e99263192aa925a0b862a374f90dd6a92a7711b6ea1412f49a1c558621b2f263055044768250692e90e9495924847092164c543550f091eb1daad6c31cae66a70bd2aa9d8e8225329d13256d12bd23295a544e8895e9648293261a46ce26542039c6e573507333a55f223a9708aa557b192aa43535229558ebd41ce36f93ab649c864d04e18a87d053da5c29c9928b6e88d9b32b192255b24c4f91f24b1f2d9958c925c5e8896599eb75339842a5c4f53243445b26be264958cbe5861d2c90e72b11d2c9176487328657412563d4ea4c884a3aabba51229ce18aa623249ca56e16ed5666b1))
(br 101
(k 6 5 9 0x9f8aacc6ccac32502325aa61821b65a9d9d9e4ac78d4c82b0db21936736495d8cc358d7c3665638448d94648fe22a956c8489936767d0422b417ac7686ab)
(br 89
(k 7 5 12 0xf91f2996e90946cb32b2562565baf87c9d4b51f2133433ba152e910ea2a45d6a8d51eb1b22484a456ac910222e1d52faaa5d5f6e810a43b5443dae575f11d25cbc5a91da0a0a25f55505c34353cccad967afb3c4665e24b2fa99530f953c6ebe132c915a64d7c97a5eb64646e8aab7471709d45694950450532a764c968715)
(br 83
(k 8 5 13 0x25e455ea3547499c354c699648672c486b0c494ce61b26bf331b20ea46c3a99d133d5a8931f21adba2d453af96c554bd318408f949ad4ce97998dd1b3391ba8d90d364de10a8cc348edad1b4bbe5872b0c9448e16e886a248cb76ca2246b0e15aa4d9e46464b862a0adb2c642764ac923a47593391198e8714bd154092b5e92b64ad4596324651d9c92f11db28b719023c54b6695aa4c51632274bd22a792328a9d6aa17ad99cb0c23b395e8852c4589b2bd8c8bd5a88eb3c0f3494ec94a0ad592224d982ba43c8b1034d94c6c9aa8b29a60a414a3a7b2524b15a0b852f43)
(k 7 5 11 0x576e9d62a67af61d4f149858b746ed0444c1432666205b25ed9e4cc3c57ad93b98d2e222b10589d4e2455116ed54112b15a86eb3c8aad593410674993922ac92823663292c7486f15587caac55b2464957551ba19d2e213439e9112846ed5666b104bc152a12f050e6f15eb66569b))))))
(br 149
(k 8 5 13 0x3542fe92a6d5465a9a53543411416a9c2dd17e3546ad34426aa32e82977a941040a5d6632682d50dd2ccde5fb867aa723a889c205f64c6c32e0b61748a2a9c5fb0c53b545398612a5597c29d52758e8756a97b611465383aafd865a43e9d4488a334a9dab4978c542b5422752e20a8110540a5d961324992ebd5f8196b34b957417a8af849a052ebd12630c3aa652e30e2abf132048cd586994e95a091a4cd40ad2f4523a4766b5b23b155eacde2d928274874b26b63a4c98a8a0ccc50666a716a2750a50c99a0536e94b9332861f667410ce266734489d9cb85bab1)
(br 107
(k 7 5 10 0xa324c499bc21b153b546ab1da456825196359c6c2ad1511597afeaa09b55864a044daae2af5a08ed8c93d09ad25564bd7f55adccca0919a28f56a882d8482a4ced192788933c63acf0769fca712a46e82cf31e6cde0d53a9255e90549c5424de26abb57e2d4594b2d05028a91d76c9432497d5492d062a06f226828167bd55743)
(br 161
(br 83
(k 7 5 11 0x8ab248abc4b294d8a9396e8648c675aac346a9ba4344886940bc59f191da475251d26d8a81e31b9294d2375586a4d1228f55282f16eafc1225f84eb0c88cbd935586941064c959e15a699e9258ac6c2d5622f586216330d7488113ac90ea5a8bd42a4c8293935b643264a29b0d3a91d504958dc55e2971654e44bab5e22f461b248a8ad9eb861b23)
(k 8 5 13 0x33c9320a192cf0c967ce502a31da3b192434ee3b50d192f551c8c1d35b6494fa38f52ce636786ad0486ba666971924663ab28cf8a9412831d26640b25ea1e3257688aa66633baac514d53f8292915a89164c5482b64ee2826a94156c54de3743a63a20b333bc5482892ce45691938c75e2d94b81d61a7119edd91acc21c869de6619e58c34a396a33c51ac592f59194110e325113ac54829ead90d6cf4b9550eb4723acf232ed55b2c2f5b22adda10ea110e22a877aa748a9eb1b2c8dd554504e98ec548e88a9fd7a464f5284d6d94895511b428dd0ee977aac486897588e94e8fe2374192c5592242b1243230a93764245693551622c61ae11aaed23a266ca928dd8690523292c74a3a72996c897a3b2576bc4eabf))
(k 8 5 13 0x30c8691b53c8c6e86ab752210e649cc7e28a74a1b151dac129ccc4f53b6189e93d70c36462448ab246a86a8aba0d55922826ad5692f50dda28c927b094e6ab0d99b2c5f945356aa23ad98d8992aa2b5871b10291a363552312f53c6d92f59e851bc465a5c29e7b1b9282f5b2f18cacc519862c460a4cc34f57e0d92c5d2c3658a297f3d59856b6458b845399617a167454c8996cd0490b552232d3d64bd46c8d576c66474f146196c322ab34b956049cbcb332cab86b241ab2125e25c9d6ad25ea1564bb261b550d576c66661aa910a158b24132d5a3cf4539960b36cd64709b309488a13c55a1aa709e228b113c536a72cc598e13c44469a355425753a8c205622b44895a4eb0dc2cb64c346c8a71aacb76c66475b)))))))))
(br 139
(br 153
(br 75
(br 59
(br 58
(k 8 5 13 0x3d496b31a44348f31ac412c637ab0c84956534ca5342f66b61648a2bbc30d92f59e89a8cbadb24192cb9a84d592cbb3830d92cbadb861b23047ce56252459a74a3c35c243490858b2501a6c4c5a966558f50c958a74abb0877a27792cdff3dafb743251d77c145157e1622cdba64a75c23249154432c9d919bb098688a9868eacc4753acb21a2750d598bf3d88ea75975b1963847130cb164d0dea5149b1627f86b4746e9ed3a4309db2a3a4744799d626377d54136e180886996e1b286ed242cce41667219626bd1ea216e6226eda3982993d864d149088980992f509931a0240672e1588b54045596689364255451434d77ce63b370cb408b123a6c962634791d2addb19)
(br 88
(k 7 5 10 0x102b51414657a385190e970cdd139c824d0489cb5190d6b58ed9c8990d227359cd44112b5226dd9a8792d43ca74748b5aa85a98e6f1b8e8225ea9c86d1553baaa32bd10231a76025913a11e634286727447a166ac9)
(br 61
(k 7 5 12 0x1b470bfc4ca3c5a9b2810bd7a8bd2d45eb65036716a1c2654c8993a4391d33928a89bb5220d940af4b58e8dd0ca3850abf3041ea91358f5205361adc2bd809244c8634286b23c6cc349920286a144061a1554e3b49a815e8e123d5a204cf5ad44768ad6ca84408818e8aab845ebd4dd808c60ed80a5a3856a81199429d)
(k 8 5 12 0x4d8890cb44c74e625464a74c6ab0ad829c227446d3a853181f5127315a4298c86956a188947bd4515668db848a1948c98c86ba438bd45986b4b4bf8db865e1650d1b4bd2147ab6586991322f60229d92325d23248891e9b7a865c0442b2425602539b2ef2285aa9c8ca2739233010ab898b559b265e24480a548c91980af44a9ead9619191969516632d2b451da305010b56592ce6425562d566890655eb642ca2659877b24b3a28b3388506035b2cd969d8ea044c97a43682384dd365864645e8993590c5a932631d26eb0eaa0d62264d39af55a1194a96a8106721867c651339af63a2642193739af426f5544bb450e1a9b8cb4489935b860217a8108165b3c3391e891964f54f3510256c059269))))
(br 103
(k 8 5 11 0x13a869ec1ccfa25a731ba7b4e8b13b482c266b130c97a8b13aa863d4b11ea9ccf4f63756e21ab71ec9737064bd5022d4ad868dd152571ea2b42bb242c8dd7a9d66a734d8e115b411023ace43e87d3ac74474ca0a9aa8651c9d43b53b1d219ecb28e19c886b855a1ea348f540d0592232ad0ea8912ae91d27d8e9ce6ecb0ea554428ea692c8b12b45693ac986819d7ac97a83d5932d4645e85ec74c94e8ad0319e66ac986d9c4895a274498c67964d45d2a7)
(br 136
(k 8 5 13 0xa712b390cb09d3ca9c658979e54f3564c342fcf69785f9cd2f6495b9189b2fc2dd365f9ee6f012329c94544cb31aa70c8c1635b6a8cb89c6602ed07d6e94d2f8b144855a4628273a4a64504dda4a2492157411574d14e65858d34be1634d3ad644a9569bd24f229b2354865a9aa4cdcad8ab4c8a195b6591e491567944d06562144ca24a094e215621633d504589e51367024cb26d1f4a92160211e855892458a8429e8a478a76a8bf112a72b723085a2885a6cdc399128f589d592f5)
(br 106
(k 6 5 10 0x910e6c90e68f0696482ace4eb6d0376938d555920d22b69d3eb241cd1e65c66033b232466722728513a7d1dd14466024e501a2bb4245499582ad04599ce0225b2b5486b29c3e856cd6b142c0592f5)
(br 58
(k 7 5 10 0x4145a8994ed945157e102b71ecb22cf231452aa74aabfcd64e4dd13b358a2c8cc6c947ac42841ce02dd4c839afcdd4ad62284a92aa46ce286cbc2466b42ac592f525e3be8a4be26ed0a96597e46c35a75920e36146dba11b6ec047fb25ea1014cc8c84b261a0e27b46c50921ad92616a593da9c404f6435015ba6cb2a72cb2ce6ee1)
(k 8 5 11 0x215fe2373b272ff77830e832b0736e96d18735b3c05ea990895386cadc5b90974a4656132a756c144992a0a7284f6dd9c8951c438a9d5a3d47a8b744b7422444b753b3580b844a89320a8c9ec46676a2d555a5149526f19809459cbb4919ba2748ca15323747a87ad36a2b51d2b70814e87aba56a59958154812ca744096e3d481478ce9511e359094657e33a1602b1132539128a8c3828492a4fa29c348fa935687ad9c1c50540a9c7a8f533902b15a877d349dc54708fb354e8ff20223c4988f319ad62f527628a8f112236f5516466b1129358bbd0ac9))))))
(br 110
(br 112
(k 8 5 11 0x21ac328e244214ea9d80a1acb2564344c858656a97fa9c48a1a77b996c46d920aa9dc3bd6d9615b3ca65669d8088510b672822652232d935b86c8c8092b7fa1a224952d65b6ae3243daa473b3c6c489121cd393abfe7a2149522a91095292998dc04488a2a8367122a2a15330d3bafc50a1a5b94913942d94ea19e895884e8a0a72cb67a1426e1a2dc88b2d42893996533c598b38d97ca4949b29d5264e434d24539664881c89d54ab6aa2aaad0f459d1672cf14e2642c93275598a75545ace5433d3d8a1274950a2c05325059315044ade8233cad20a56d545bc04f6851421e8b70aa7b09956d968a4ace4ef37)
(k 8 5 12 0x1529d2bf451624e87549937ac861a755a1fe499ec489095157e7f07b6aa154e42458ce421682c9449645a9091d57e42484d0e563fc514ce3a8897fac457dfe2bf65a2b56721aa911675f9fc8516289649ac4e83aac4a2b56722dcb6354a906b918756aa744e8eab164a3ca494e1555fa36a727532275924dd1913b452821d51f15589dc256920674ea1495aa454aadaa167490fa2e83ba4715a0a449a94d889599e9123549d13a95b0ce7014c826e3b92a2ae2fe7b35b3d64e654c0562165a4c446a87917e994ae228503cd3562254b12667a16749959ccea2ac7f3543aa56c326ecf0a09f435a3ece0d71123ceab111e88a8430d49888a2a642ea4683152a43f8771fc399ab678089bd059e354cf223153a8cf0e67549a1592f5))
(br 85
(k 8 5 13 0x12b1024cb5c51832d46b54eb2486a56899559bce4a90eec1196205372264dc89ac63a6b9cc488b18eaa52acf09d6480e2895ab25ae4ec9ccdc1635521ca6ce66e958ec544dd134885323c44af5ae12b01588994e41cd8313247196a9010952a59f2d182255558a84e92ae967cdc1529567c663aed0752223a6b3375886ba8c58992cba08a31d2cb1af410b558b27022c48e8a34447758cdc58d04588cba0874942b11969b9bdbe9a20221d92bf918531929b03ba6d922549b9f63acb1022d592d7678751558090188c8d52274994f42257a3a5218e85a97c54c0447921aa9d563370a6c056323222a49495ab243f8c9192a36b8914d8b132444a6d9632cbd162954788f13a630fe3590d610cb6484a9e4a69bbe8bd15c478bd6b8b165a24d917e992fd062af5)
(br 95
(br 136
(k 6 5 10 0x9bc550d14542a4610a7b9bc043854580849a87371128f355aeed091a662a1622c89d3a9e446e46994294d4dd522642a4ea1d54142acc1627531b6742c55922a4851373a89549c55aef5)
(br 158
(k 8 5 13 0x9d14d7fa64d516a84ba4e110d46562435321ea86a64b23b52a11f67282994e84e6ab4506b4cbd5ab011451eb0d14eff429154e82a6131b152ff3be0a21c3a62ab57084cc5491ce440532f56aa441dd6626c6b448514fe8f14535a75521aab39c8ed454769c26d1c27313a6b49b5c2c5521671b22ad73fc3fd4544bbc4c8733f8a158926f54291514591bbd3a03fa1566f56ab24305aa5345c673157f92313aa919273ac88cb548cac460d6464a268a1529cd142251e6ab5dda12154d5424c7323c2cd0ad580b25ea485391fea91155a895659cdc275)
(k 8 5 12 0x2d45e9ae225929d1ae952424664611275264a6c2d221322c5de48dc35528b19808b3236996b8b127480acc748a2bbe6a8964865a33231450b2a2bd6828cc0450dea4e9fe48ce124747a2b24218993194144b5f26850d612a8739877d54285de76cdcf62751919670cde4632480b845166e5553aed59ce43d848992f520286b85322f44e89d64ac4525417a8c94e49170a66ce1ec6ba54910ca19522992f864cdc1c3554c8656c8e164c04b28264f7439b8e180a1b390c3515de3245e993377ad24eb15)))
(br 100
(br 145
(k 7 5 10 0x9d0991964dced3b15021d975b9e834af6aa2648908765a766b010accf6ce282aca6c2c4cfb0ab25322229d43459b9150cba0cdc53962d51aa2446aa6d967514ea1adbd426c9d658892149d08942ac51e5644e6b36d0b0d56761629dac9b4428f5a0a24b08aa9b676a2ab67aef)
(k 8 5 13 0x756b83ab5c1d5af3f44899598cb132770ead7678f51af55132b309d658cb264ee24c29a75aecfc086b9d43a8d744e7e890754cacebe2d4a2bbc70acc74b3e720eaf50479f5eab333d521556ba869d1354e93ba0c345aa172b23a35e76e90b1af94928a32cff5ad046624c913abd62a5b0ea0ea730736bb8552204750eb4d1de1c44d8cdae0eab51965e877d153a33ade04a08f52849358911a6839888bd51e75162a6a86de8528a74ce51235ca70753987554b85663d47a81ba14d28ea4c599454e9362d51b216751124e546336b9cca290a2742750b43298408eb391623d4ea85659dd9e5550d2b61275b42bd4475123d53613acb28a18cd2a74391d162f547853a0489196731ea39a6c136857a826e8aa32835533dc277058a15ea8f19d9c4068a858b17a9d62b37))
(br 90
(k 8 5 13 0x112d728ea6882a4512854e4779d3152329589524d5a28c950ea51a75ae4644996e3a877a75472b0b34e851a759ed7c094d1c2ad0a34eb5ebe1df4d33c67c66723d4224f5a4bbc74c162a5b1ea09d56cf4f577c8c475123b895102d74e8d73859e384e9588708b1ad85e962e9a6cac77a331d081146894e8a33859ed7c0874b5c58bd43a8e958b844092667889af888a24b3958e13a85ea24708694ab3daf814288906baf6cef51620f69116f2170ba62a35d2323a4a8896bc54a6962e90816b85954e5ba8e2a35d1574b867337)
(k 8 5 15 0xff112ef183190ef13099254ea28b35568293457794595cd62a4ac49b3d525b0a777c8c1d51e3a62a23d5228251692ef0e64ae22a94d82cd527511e226e96794e23ceaad42cdc305ae4644169b4708948e050a464c1233550e6d71af1154a722b4d72329ecfc6c91d76b046bd3444c4668aef3855a2ddaf5f2321d4a3958816b88cb5ebf810ea4654d2b6aa35474c16563b5ae232ed4acd788aa5392d89d16f4d1b20f73d768754eacc525da254ed8eb041d69ab1099708b73d460a5435d4d889d6c2222751029d2c8659d5625b08ed6c3aacd3a4ae042c56e2929135e9a1aeed598e12c444a934d20ab3c0a1470a9a516aa10a736b8572752b112d788aa42c68a354958e91d3b8957482768ae159ce66e4dc4dddf3910d275c2465da4e5aa911de6c91976ab646a1)))))))
(br 141
(br 75
(br 73
(k 8 5 10 0x759eb0c5a9d2b9cdc7f85ac759e214679a5d343048ad50d7acac3860245682968c9c04ed8889bb24dd4b495a9ec31c3419eacc10a7164851707478a8c11625ea14589c459b860225701888c922a910c958a5e3994310ab14bce2f524a30cea5ab867abf28a5689d15a7a88942b24bd809017688acac515124acb58ad0e2250480ac42b54ea089d14544a1562c90c68a88920515a08890a7204ce8558ad67aef)
(br 89
(k 7 5 10 0x4bc978f5448a4b84eb01202ed25e32512354408913ab86023a5db3d141978d51c264cbe026b10d4c9515151164861bd6563a63a12296cac488b540912c910264ba67a112c948c42bc60228b01475daa7)
(k 8 5 12 0x2c48f064ac56a6b0475930110ab147d1ccf08f0e27964874b261a3a4545153a47e6910940a556aa71ea768ed425aa4841ce6e494735fb85623b4cf19e4254e63488ed1da9919e53d055a205453d4a1925709eb1514ecf0a74562228a3593a5398ddeb1648b72fc192d5658a0b857e6b10acf1de0957ad1d7e2f5410d534afcd6730c93586487a8b1a3b26865715f1eaef649ad1e162354d2c95398e032317a4ae121972b6e86eafc4a92b2584ab867a8f2b84ad1c4bde32b102cb057374eabf28e4c864b854711d78cad1f154e880b844b4e99589d2466e9d4f68f0dd3d8850a92b9d4e91cd7e25a12b1574a3e57475892f2f4dd21b1521a1533d19281659011528088164cf69e404cb1114c9930d95bd4b4a7a8aba54ec3)))
(br 73
(br 95
(k 7 5 10 0x22447ac48a859c566ee10a09b62a22a895e8b11ba59c044dec71542b244d5ea132f53890b1869ba6b15709d4326164ad25809451013266ef519254545958952c66ee18a8d49b895e4d0a4dcc94ac8092f3ad5e2b1109d256023d592324f52a255444d0ddf4d0c33ab74968ea51e56506022cc893759393429251d555099122c97a8b6d45c37328a51d4170d5e2b3d)
(br 155
(k 7 5 10 0x3dbc47aaac2028ea8de23c46eab4225e31d2bb0421562789013c4ab9f842953016e9631baab8ab242c99240442b247ba18ab23ab58a9156e842ac4b51ecceef11521a67bc57a375450dd444af430cf78a2a6f6487acf48ebc4588e97aa3b155aa9c7691d3b4274505ba5059291a2b862a2b476a14c9282dd5488eb3de2b3)
(k 8 5 14 0x3c46eab43767a78a2ac902a31d51c55e2455932b1926e8a4ad4be3244550122a8089d3fd05c2dd548cf78acc6e9924acdd32474ad62a28c2d5472b78a9c6496a4d45923a50e82b58a81eab164cf5baef1925a9c2324569ba64aa69e15a48ba43a62ab50b57ab248094f9eb754e6f0c9968ed2a5661d34f7792f4b4c3958c351ca3ab47a9bb010f5496028ab26864948acac8a95ab51498a8e180b744950b54a2a2028aaccdec91a83d686f122ac90f57894950e2aa716aef518778e195c54ed1c24bd930188d7c7a8c95485e92aa3788f130444a8a2c5eb159582d5e34323a23b43a0c548ab75deab)))
(br 89
(br 76
(k 7 5 11 0x2571522a435ba772565097e2a464c5692555bb3d1b23644ede3013b8569ae6a9bd239edbc958f5649236e85d364ed1db111926ecf5523b437a84dd4287aa8c7a8c3489dde2a7146284f13b850cf4284b2e19b8d707517cf73d2026b9dd7e53c2a55a2fe02e120a29f3d2a93d53ce60fa5fcf552d737c2c4de168a839cdd0a7092353ced10a4b4de1cc429be82d7788910ad0eb013db85bacf)
(k 8 5 13 0x1daad0713788ab25015e9fc808d75aa9c355ae3244094e494a71d5ead7858e976a841daad3d870c5429cad8ab243f9235395a29d0af140832616ad3aa3c1c3230f16b8ed42b3c48c91aa4ce215096bb54f645486a02f117e2fe2a4747a8a795a0259788d7429bd7a4dcb512380afc5253d6a879455c2dd3a92b2b523217371aa1da1676a147a9498aad4378f523b159586f436023a43cb55ae76bc5029d09d7896a3a8b50778e9376ba845ac54958d77686f0de6b96b418ebc5022168aad46ba2a4556aa75e87aad43d4def11e2a309ba1616a164a2422ae12023c42a5c2dd2d66ecf2924284978af4f62d4c90cf64a14a49b2404853f941405ae76bc50217abf2d4325c335192dd10b649da85091bd42ba84414febf9eaa4ea91))
(br 145
(k 8 5 14 0x10116229b24478a6202c97abbc4087a8f58aa3d92374479ba3269f3d1c34180b2c408f6224856589112a27592735f84eb241d4f564c045f88a8a380bd592b147e0c405412c5926590123c6aa4458b84375f93b504bf101a18b59ea445493d4ee02c9778c94042ae7a6493d6abd42d67a1cc64cf676efb79ac58d01a08a1325620bd70d0464ac4a62f46492578925193154eb0c648c98a952b1a181d57a64b0c132859eb542844866e8f254ae1324a8495525747c067a264429d4eeb109930e020ee1dcd6399d562e15f8951ead90c970a8c13b015889d64a3c4a8b14490130c6488935ac51e404b1162ed51a14808a6bd45587d64cf562a965d1c64962cf1ea848f5788b52644cd0451532d530d223bcd91bb4516a78d04c3568f526e2667add090d0d86f18089ba3c4dd1f110b147aa4354897abc592a7)
(br 81
(k 8 5 12 0x1dad732c225aecf57c679bc7aa0226b3f6b9de95aac1962ad3a8918280a54ae3261632470b5d9f3719e50480b049b9aecf558d71da7aa246c9dac150835d12cf64e0464a023247b9f8c90c665b859e1eaa710d4ed9ecb3784ca122c512a107f58b2417974b2d92cfc0a145e9d24768e4759ea084a98623a9565ba60a29cf51416bb84a09ea892da26e898e8a7225eb49162e95a8749626f24426f732b8ce8909aaad12d72762d6922d5eaa7058cde762b49da48bd275c205d58a15ea8f64c54778ed6b886af4b553877886a3caed90c96b91e16a773da742ad1e50dde6b9fc4ddea1ab6d47464bd56aa78a8478b26b9fd823bc950ab16c8ebbe2ab50d73ea3ac113a1ae9d1c91d10af510b01a6b25124954324b372024053b50d562643e8e45316a7b9bb5d9ef1)
(br 97
(k 6 5 9 0x3fb74859013f8c13bbc46e8a185b2c3b93f4554e5b27a80a5a2f495c05e20ba298e6a913da19ee7e10b3d256265e3016e8751451c28f64c941c2993f8e62641f4ea913dcae2abf)
(br 161
(k 8 5 14 0x3c423d0555d562c4568efa4a743a5227b5a89d0b14287f4ea3c5694e26e85479b593151d2558e92556a3b552404ed12a809da7778b041fc58891555928f8a89ba3e02384324a947ac68e3c54edd10a539412ac55cd435c788daa7378e93bcdd221525ac94929aeab1ae3a46eaa4f1538e13a4853c4ef374ab3c2c57e1dec9448ed9f9016e821592a3a02dd30430429e76dd1aee99e9da5d0b16eb8489548dd1ae23e027b1da5d434769928917a4487f3b5827778886bc42551e0f547a268eab22248855d468e41477a8add3fb046b8958e9458691d70afc132bf3f8af9ac2be6b70d0480c7442ac51e13ae953b262a3c46e91d789926f0f13d88955b5d9e53)
(k 7 5 10 0x4ea22d711ebf10d3be6a3c423d930195a24779ae4366a9d9512c2ef0f588d243bd7f45958bf2223b858ad4be950992c46b9ec77479bc546b9475f86c97a9551e6e202405ae7f1d90144656c117e516562932b3f92b1fe02dd0b9cb69e2566ecf))))))))
(br 177
(br 138
(br 125
(br 155
(k 8 5 13 0x13b1ae751944d4eb3f479cc19345204ce59848840d05363da24b15b8b52ac4756a7b11d5a8a2c75929d15140956b15189928a1926fa0a8c8e8e95ba0428cd99acfc398d72042d5131d2c546efad90c2b4ea368325363e9d53a4a89dd24524fb455981968a2726d8ea04c9478c92b45e9923a67681105558a4cec2d4b24dd9d02890ad2f68ad91eab15188110a2c536ad97c789ae325ea759f8737795c26c3c93ad721a525458eaccf61e240a6d6ecf)
(br 71
(k 7 5 12 0x17a518d77acfc37692558a0d0c43d25e33b0f560c6baa8c92744c8ed2b8a9186c9b7ceeb723095618c33fa161cc30e92f5888e912b49828a34ec77d141a4ba27546515661eb0b39d257a50d3913a42d243fd35932b0c94fca36b81a4e63745f619ac30dde5713f6e875779fe8b35146152efa2873192a2a6c4ed869215c5465626e936f9d8e9525439a89b50e731d256505398692b7a92b1d29cd863ab1)
(br 81
(k 8 5 12 0xa0d253f10235cf6378671ae7b449632b0be3b8c31573f9086c8d932a44c91133b17a48992112f10faaba097e4623ab548c17d573f9ad6ca8889434bf0b0b12f9450892fd265617a58a8b2b56c205ae414bd48d2676324569b250c2252349909493c63b3b29a3a6a2a1855a445aa2444b5e932b15676ce71e2ad350955597e7e572026b956404d79a89d957111af051362acbe991de80ac6562c4b512b452564ecb29d8e826e3a9d145a4bd5927f)
(k 8 5 12 0x4348696e9b0f75b1363c467a649b3b9553c56e05bd6d3219d93417a8bf1415fa14672dc415ba7ba290ca28dd48440d16828e891923a2d04526df1d338adc8c6eacb2b141918a2d2656f5089408754ec74f6b315b256d91353b9d5e22567b0dd9ad0e1a4e46c95b91bc4648d9808751fcc96ec35222fc6b1de3bc7da18b3339fc4d4ea549ed3a4e456a869d4ab0c409921dc7528ac94288690259388750ee870ee958b38ea055a0ad6e8ae11daaceceecf4d87a8aaced418ebc456d152a514ad2c4ef28a2b55556e76774c8a29dc77d448ed9c779d45149ad44182953ab5c8597e576b3386ecac1fe576726a2f656d726417d011eb499f87ac2c6ba8b6f95a6cf673))))
(br 155
(br 73
(k 8 5 13 0xef3c8dabd2fc8ec1480922dd102c90c980a420ed70d967235c6c8b564bd45a99ee1a0c945f96a3d4876485fb5c5aab4c90f94535c6495b2f16aef51864964b3156165926d67d442d4d238469b2840b5e5e47426c6f2f16a279ec539bd9e1925a9a45a957651eb2f889d41e2d7979452fcc94787d5145454558992f516ae11a9391ea77d14778c96bd24325c23868b250bd558ef3856a2c59351518e10757ad26232b0b37f8ff8899e3a478966399782fb245696aa75186e9932f0bd789562ad9250549baa5ea31ba55c451f3b)
(br 81
(k 8 5 14 0xa2acd221b3459aa6467859b6459b3d2225ea0d9e8a13233d23417aaf4978816b92353b5433ce6505b2205131d0b33a5b267c1421847af4cf7a90512a4ec74b174aac2ccd72b89ca04b274943070a05aeb36786b8d7043accae92ce5c279292693a54e16470ce4e9588408e916eef34b5c54562f51de2ce571d44ad423d5a21c6d2b4b5408f5355324889b0cb45244598b391a159e4ecaaa3b2f35c439361814ee830d3b88747b8455ba53a28a5aa9c53cbc34a6c35c559032f4e8d73a51d3d56b81448812149cba562c9)
(br 89
(k 7 5 11 0x3796a505926cd0c338993b877b7cbc1b259789920f287548ed05f9b57a5aa25363c4708aabd1da3856a814e82257abf081a08bda2bc474ad447b24365024ee1a32501709d2774895c2a5aa0f2855e9491e43caf502101b2d1532282e1155ba38444897ce5c2815a8871c248d12375226707940a3d92a713648837b5e820ea918e8e1244b54ec64a6e5e24af11251bb7448ad4f6cf)
(k 8 5 13 0xd91bb111b2bf15a74ad447b245a8752d464aa26cd043d91eb1b48c911d60b644a8f69d0ea3bd6a10d92b13bd1c4aa3a514d510edd1b5922c4d506956a1c815aa9c3792a1b54e374c91b536cf081435c2555457a8d9444516221329ba0bd56e56ca70dda3a6c305113b49d0aab129d3229d5222257222516bea76498d1f231ae35c3d6469b3d87d1121ba99679ae9b5b85e9dc91c148eb241dd7a6e91d2f4b13657e1053c97f23a38bd1e73))))
(br 145
(k 8 5 13 0x70afcef09d598ab2cd46132ab5b8b7275c29a81028947bc6775b17a19f7d4c99270a763bcb23bc5595ba29aeaa37478b243d682ef2ce2cf393a992bf47854b8415b42b26829dbc4a09934559c942b4518a31c28f31b26821b33515a4ec9da3d9341b7899276d9276a0b246a889264c9a0e3d66282b9b857f0d0c96186191e23d2a9d9c835536a329a1ac9d146c3a8a3c47a1ae19d83bd7a4e840b254e8f0c9928b14a8f1778f11e38fad816cc947e3d4f691362cc4e8ab58a3cae2ccbd2722c71ec953a8e8b2b)
(br 149
(k 8 5 14 0x14917a70d84a2cd4b503d9cc56a4c7aaf46aaced20d7a4cd417e3a23abd479056ba4c44a9d462f424e0a29daad7afbc4498499c449a8d123c46ad2566112f11262c5ea275c35f5389d102f52be590a348cd44eac51ec9126274d5598708d53856b69b9b74869456e87121b7321b5f0e6275661669d53b7505708498d559893355af691495387b4bcd56bd7de26f0e61aaad8d55b9cc1932f6b858af51e4147a91ec91aa4ed2224a4bd6223a45b9f4244fa5f13544926d717a2f60a26abd64a3d46ab1c2384e2384d59789b1e21ad86913d870af478a751e324648c96abc44ca924d9df4506ecd61a2a365a2b86d2bf)
(br 161
(br 85
(k 7 5 11 0x4d8eafc324649dd7e992441dd7e33e721ead75aa543b94733a6c779252ea1a1dac11ae908dd92d043bc746eac68e8f038b257e0d2716b8dd4bc694787d1a43245ed05ea34c952f1a99e102f50d71d66aef88a4c5a8fa3b84d4ee9d0774e912b56b8449f43d6028e8d948af47ab251ea3)
(br 95
(k 6 5 10 0x484b0b743be6b050f63d6a22764b4110d9c8f5495ae0dd86cd486cbca2a832564da43a66a1eb4197885244ef09931a9c7aa56fa1d32fa88649c30d242f53a8b1384d70ff428854eb264a77)
(k 8 5 12 0x1df351823b64a1132149444a4aa33cbc41a41d51e53a641e893778e1539e42a5c24caced235622dd2d2386724e50d3a8a0ac4e192ad47785d05d4794ea32162254e772d2226429a8538a79a9dcea3d4ed92d7de23d49326a85b5c5195a474d6ef0d57788911d519a5e2a75a87a9fc930d5274fe3c526d724aaf901275c20bb257aa3c708f192889748e126a9cc344496325afa9d920fe90acc97a225157377a4c9d9c224ae1caa9dba5b192788c92c4633b8dd3c4f507abc6832520a5a897b25ea203350136b564bd68325789dd661fe8086053b4186b242a86943b74434869566a52464bfebef1538f5414499aac91026a8813b93526a3967bc5ae6f)))
(k 6 5 9 0x10d24a86b2443464c951e4965e496b6bf10d5fa5ed712f25f2556c355926e91e4d52521a6f51dcd6624c28de23c451926c94d61b73077ad85eb242f61b7349aadaf3b))))))
(br 103
(br 155
(k 8 5 11 0x1bdae931519083aa9c3aacc1bd4e938e8e424c82a729b23a35e82b3379391e23c68ab33b85c2b8ab2ccbe102f106342c4c9caccee26c194815393c214ca6c88096a85408c92a4399d97d272f11d11d4ace5f66b8dd35ce6063428e99cc4cee2720d74caacdd399b43744a922ab0817dbc68220563234dadc408a2a05666b8c9102b335f023a46bad43d4b3918f51d379c0b250a2c4c93a67247492d144e8fa5454e2d4a2c7566390a2a05654d848d15672378a8c2b552245d22456a6e876acc3aa72b50ea194b2ce5661bd4edd28a8e951598b529d511cbc686514809af811456ece44eaa44d89d09d2724d36a6dae73040bb6922b4487178906f76ce6ca273451da3c68a57b5acdf67b)
(br 125
(k 8 5 11 0x89365459ad0c4da744366a1d2ad4fe5a8512a16295558a1aaca1d95bb3906f0c92bd3d3612a4cbc4324ae9b136433b8559dcce4e49ca6c3492a4dbc42189b408d2ab5bc8c408274eb393b93f338f11e42a68aad1e31d21a2b5522f4ed475e33503a96a7fa88f128b4976ce4788388b6910b53b5e257a7cfcf6b304a8e31da7966102ad0e29d16a4da540eab34e9450b5789ad2b672b88505980a644cab45e95a384a295add4c8ad4a924568adb24adaa8851e29506542a8a1a5e29980cecee3843d4e11453240945349dc6bcfcce2b475135808ad15a6c2765a2d66ad715a26e9e26a78a643a9369d6bcfcf673)
(k 8 5 12 0x35c54c4c28c24ca386b5e763746ec353f0a94ecbe27732721af250853ccb5ea4d429dff25434599ae4d8b13fd0af564925828b30f653892a9dff4320227682324e6f56e890d3c0eb553d64343125b39ae1469b1dc3d89d07e82d7a1e1de26f0773185bd053f25a245d2a91365453f103414ace6262240b592d0de269152192e996851b24495929ad0de32f1134a92504da064ae94e81a52b253d56b416baac2156e1011e30d648c9192f1518f15bd3d361ac3c64a3c478d6e1aa3538f10f140d3c2469ea31020569dce619a6492901193257aa045610af51eab51322f5b23d525091a7d1502f151d056723)))
(br 108
(br 120
(k 8 5 12 0x9140532f5274bd097d0d7e2fe560e2c30915ecadf67502d85b5397f4344ed22f448b0d357dcfcad8929d4f64ad5b39895499135ba2495840a9d3a5b8b70a3a0a5451aca146fb1ae829128a51091359351234527224683133b84ae6a55539ed7b2325a8e880891a0a65ea1dc9ac044064a0ee1ddeb011ea5f94132a466b5b204306a8c764aed4e91d1432524a0aa6f06fa2c968299568218359ecde990fb0f677bba444792b10c3d9bd324ac9bc75026523a1ed2b48c1449861cad014c856e020f75b7d8ee5548cd57ab3)
(k 8 5 12 0x2544ac8c58cdc2dd422dcd6ab23b052829b8f595bec82895adcc1558a114276b04b39b84cab451cae461332308f77cadf7450b34e9422f448ea29d14560a54ce2ac0f551acd3aa18e84a932fb56cb42ae6a2fe3a24c60a56324760a11e3acac1f5ea8ca0b1d508919f73b2467dcd460d06af81162778a1a273f48c2248f5eadd561378eaf491bbc91a3aed5f93510d1da919a8599068a21b35166958c3b7d14e69d2b4a2986957dce43a92323b197688f8281d55aa12021ec9abd4eabf25e8096eabb48ab8887ad84478ed3dd144eb0c10d329b83da653a0fe7b47acdf6a9))
(br 118
(br 145
(k 7 5 12 0x4948cb5417cfa9ba6a09b7d8d559a8cb08add9459b55e21f5568f9d96108f9aafdc301142609194088ca1454b04d24dc4ecd454b842684c89d54c46263c64b453dab43c521808b38c88f30480a6e56e8a284c1c49edf64d4991e290c0459c6546910d5599250fb1571147cde8a1373d8b147afdc339)
(br 89
(k 7 5 10 0x892a4548a9898856b9ec2448189a0a476320449ed0ea99ba849c86bc94978f62760313b4afc224a2a046b86bc94516cb37899ec1ee429a9218089d9cb56d212540a9cb9ced46f117a2055a21c96a05e22b6724b53526e4dd5a26b45789459c95c509027f3d82bab43a9e29ca063afb)
(k 8 5 11 0x4d92313146fb226245357daf4808a11e2fb6b93540539a2afc1ae4de22a1898d723c89bc43590b47bed7a28458ce447aa44b0997887f47bed7e27242a3c6b8ab1571189adc558e6386722583dcb5397dafcdb3f1564dd253ede22a4ab10b6bc1442ed242c6942bc4e62ac4abc5464e44e9363033539bec489133eedf055e84ddae5167235de23989bcd5010f62a66ad789da44287b9a8d70a93c4f64051f3528b3939bed7e8920a2b66e2b52d08f3ac75f63ec82cd52dc081d66ea1202ab0eabf0bf3992c4155b1104c9d4e6fb548a31471d44c10e31a857e5a51e26ca356c945666e96bede2c1)))
(br 128
(br 120
(br 68
(k 6 5 10 0x1231547d26ea79eb219a96d166f5a086e8ab459ca651d0a342c51d050a5546ba47350874c8d7339549791e51c753ac9)
(br 89
(k 6 5 10 0x204205922157a771ea48c733e839a467d3c83ddbd0a9910217ebd10a993ba444c82aa641dd327942a9c3250a930593b9aa0aa114813cc346a89a9e6a22671f23ad8378f6772049cb55ae9d)
(k 8 5 13 0xfb122434fb42afc4caa4979f69d0f55653244c429ea51a665e2568547489a4632bd0bdb4859642bd7dcfc17a734a8734c926c1035cbe2630c11ead9ad87357d89506b4a93b692724e8d69d9ddaadd1222dd2a4e430e6b5b2724d5f6431aa9529a9c830d335b9aa44ee1ec3bb24b74d890b549ab0c4deb7470c16a99257478c91929b1322657a4945764a3d3a3542144a9a68226b417da646a81e66afb4cb0c26c955b8ab47939272810d27a9364e66a8f28891282d53d44e84c9551e653daf49a9353385ececf524a9a9451ec9358f51eb411393293ad506b21aa34ccd4215461951e1948f137ac91e693daf417b3547b254f23)))
(br 110
(k 7 5 10 0x4d458c8413758c84ef6f1416a94d9fa4285242a90a99a8858682dd53359f87710b0da294312ba29cc3c8d60ef3525e7559a744de46a1a3e72e10b13d87b0f64a9cd862cc3d92a731354c92ac328ac09522fad92112b4289b23ce6552ae95847a8b3559495dbe72c33f82a557230ce0bf35549454285be76a29cd1ec90ce2436f4789a9fc256654cd142668a959cb0cd6fb)
(k 8 5 12 0x1ad3ac322461932c10c39c8a32f5120ea2f4d2736099439a7e0c39cd5435ab735918756044ece44eaa423cea7959b841ec8f448894e860a3d2a1222466e14747c8d2ae19c93723c589329d5488f2f448e72e109bc8cd57a89cc8dc21f0734489b90d709ec384d68f91899599dc26b0d21a21d1e7370bed0abf16e2c5521cc4752b41a6810c2a52a6ba08916aade4635545608a9504a3c8deaab0fb9f8b39b9451325ebd5464ac3492b3abed371ea1ab3b26ae13d4d72347835855c6d6a9ae469926e3d57a8926a4ecd51573591a770247447bd4338ad1b51f2315a1ad3247acd523844e86b0be4ed0428deab14784cbd5ab2326a49923779231bd3a1473511e4453651aab6f9b95f28295bec9589b899476fa2a241ce826aacd0ac9)))
(k 8 5 11 0x4d642f5053cdd1ec90c99a8e1242c9549370cf451239bb86723526e23d922248f919230d68928b19035a3cf591b250a44c2856e1d46b2251e11f3770c8c1e626509234787fa3d3770b7672770ef918ab8e842a2592a3058ad61a162b54e92b2575b17b2f1aa3a947ad8bd2d49c9d47b1d789411352f4eaf11e22c5d35116a58cb5ea3d51309cbc626bf0bd4d5e21fc89cd48f4ebec2fdd24b5ea0ea4e65a9d7d9b67e4ac92b845191364848c8440ce5f61ae732fc40b26c29d0d75aa4a324fb9a84ca844adf757428bf9cc34b2a9a8292125f3f64864cbc093ad9f593357a92b1a426ac94e895d456b5b16e43a563af1448bf3ed0d02052b1d449353abc5830b))))))
(br 159
(br 125
(br 107
(k 7 5 11 0x3b43850a8a9924543dc06c29d2ac4c98215b9ab3d1564bc4768ed325358a85aa152dc9a8c1ec7f679151fd461da8aab45155220444c04ed78cbc888ad9ad9527430f66492f099789ec0e65542af5db13)
(br 128
(k 7 5 11 0x4853509558aaca1cdc4c90e5583292aab2f82c4e65f1629d2cb373ab745e8bd17f394292af11628a92a4553a273550cf91856d1f572466addb08b316591d5c49cbc596468f78cec08940bb44b93a555671197876b2c56886a083dd6e26b313b0be6b5494378b266b4514625ca350e8a2721ec9cac4ea67d564624cad166972824ec91d3cd624d2e9d1414b8c9518649d6874511154cde6ae1)
(k 8 5 12 0x5cd230f12dacc789461b5870b1323d4cf91c545cca9709514be76ed28a41626143a286570a2a9d9a8d914539b3ca2945768ed1c25e68a9d54cd69e3751e10ae11c30b232ed1e232e8a4bc97a65c3511654e8cb76a2b3b0e625ca9768ed8c9351e2dd0a73719622a696e9cec21239b923769a50b30ef675aaab4a09624bcb1769552c497962ed2a899132c30d9788cf409daad0ab679e22ab2f2c676132f1619d6b2135859156ea64ed4890b15a58bb4544ad428b14a8951c4ea52676276753b476cb49ad869e9d162678b1594a8d66873770ce4aca2648d377a8b106739d6ca1bc416735544cba089b58d3c50cde39cdd9e30d130e14e844c4de3211e28993714344bc5eb35858a0878a3d8749282f5286554a0cdccf91d162ac9)))
(br 137
(k 8 5 13 0x1391e24d4a13a93a485394d512c920ad91ea5353b255ab010c92029d4b880c855224a9ab25d2b107d1a4a28d55fa84e62fc4488554bc45492b19809214d54526b654bd5a1122fd0af125e1ccab5baa5aeed2462fcd50d559b76022d491a6e853fc1267d28562730991328580b55922ccd70214f6a16ba03450cb21542167014ba042563248c911373d8b739b5d42d50cb1224aaa5aa58aaddb3d26abc8d5538c91665f86b64a14a925e3752325e919d53a9ba5e02073af943accdc9ec8c1652f4b82bd1542ad050a5ebf428ad54b5ddb1126e504b51629bb250a1924eb2ca1cdca74b9370d74992365096a6ecb3ea5c4dcd78eaadda0dea71533715a4148ea754e0d31d0ad3da9e6e97044a5d4e1ce6e4953ac923a35d3a1ae734aaadd2cf)
(br 161
(br 81
(k 6 5 8 0x23c6f23280880a9d1f2319219255c85d21d2b51d2ab26e4ddd24ddeac9a886baacbeb264b151ae4d501b08acc746b9255a942e19b9ab39)
(br 45
(k 8 5 12 0xd559c04d912a7f42c928754e60228450acddaa71aa5890b1422adaeed1ea8c8ed92c0552364c9156d70d7908c992c05e21d485a02e19c82ccd776a16324e180aa4599356c8fe166ed08959c054e85bc4565b21aeb380870c0478bb54e85ce497690979aef58a9da2acd5232811aa548f54e5ba29c53cdd2e559d603110c912a4ec8dc216ac929dd22fcd72462c5ba48d928f7a9010c9918bf49bd413ac970c54385923d5ba29e461577192aa68a1c213ac364c95fe272d712154bd5ab3d)
(k 8 5 13 0xcf1d31908f70a3a6bc141fc8a9ad860d54392c6b598f51eb6149b24679498a8b10fed52ea91a3e0216653a748088910e691c4918b17f9d67a8f70b7425e97539aef105320a935f93d478936baac14eff92876d6e3212ea735de21aabf0b1648e180a9e4643058a74d55f99e3844bd14f1212405c27b19284864c04b17090d4e404d72fc809ac58a026788f3586bb3d562ac6bafc86a90d55f870afd4e2ad9f391ae4e5b2354bd80837cdc80a3aa735d9ef12993951474a9c3c672d96186bafc9289d5fa5c649ea3fd4e324ab478cf2adaea924a808d71aebf76ce44766e23b192322f4b58e9654e6bbc5277b)))
(k 8 5 11 0xf11fe4bcc34ba9c192ab51b2c3fee62d86c8737692d2eb3156d709535d562cc5eb65e233c244d755a8c478976aacddb1914e23cf11e2ab6b86baad4615ac925edd08f4b8816bbc5670116a25af5788c93c428deaa73787892d9eacc10ecb7ab0d7e3547aacc21c8f61afe9e4741d63b0106493950c75d214295455eaa39bc2c358811ec7ab554e14ee14649ebd51e1ead51eb2508f355eb3d5f85059ef519e769e23c632ad1e28c867bd67ac91465389b13653d853a0e6f56a89b78c069e324519516782867aa733e722b2b12be446ab156e8a30bf3dc4451acc6484ba2a7b88a3e02e1047a560228c88a2b4564bd66f23))))
(br 145
(br 128
(br 106
(k 6 5 10 0x29c6b5e8505ea6b58a5c358b3399da9d272950505eab14b87d11e733b53a4e52a350b2d0ea23c6423d6821673b14fadbd4286ad9252f0906b4c8997ab266a254156ceed9c9dc64a7311)
(br 120
(k 7 5 11 0x3242b6c39dd342b699132bdb2c841613ab0d93250f62f52561ce43d6262266b15aa7618f51cd66123157d842acca7bd59e1eb251eb4d6482646529897244d26b29cad923153d57b41192324ee0994d95b1b242af5f669b28a78650b6915e9dd86286adaccad8793eb0cbd17130d32c90bd29e99a0b3deb35)
(k 8 5 13 0x1eb110799aa4a16cdd5388544b845f89738512ed0a7121ad9cc538e67b14ec314e44d052e2835b257475faf428e506d21d4857db84a1bd52e2144d9d40f4c639a557e51c9522238512756eac4506aa56cf59285e88970dbc54ab6fb9ab2429b159d870c545892a84d567232cdd07965ac66a0c99ab844d52ef54ee821db390fb5ecd49ae24709154d5f688b0c2f5ea17a21d927726afb70d049a8b23ed41375523d4e10973bcd4f24d592b1b0a7430442963592822749939b267649492d0c2b5933524a1ba7dd666a7b04e9e66ab126a14e5f95464cee2a4943266a9d13a2dc6919512bd4b85307b5a512bd42d05c30d)))
(k 8 5 13 0x90a5af5050a4b416494324a25e1a75709dc13ab1b784e89d48b261a4ac6aa4b690ee92b24959512b74164a25e2324ad993410c93b94353bc68a2fc599929d4445395b64c94245322f429d7a890bd9da75925dd41b4c35c22232b16e374a74c8a2c9593417ac54594a2cd55a1652c6aacb9c82b4ef47898ad1621e3431c2a2a9cef3992bb444e8a28b25a38a2c967230c89a4aa7acc61a9c9d9398992ba7bec5062649413237a457b139c8929ed4107b5e96745099a09cd5a77788b10c39a93584cadead9081568ed51476c967215b0d494d23847086ed15934f2c213a44a668a0dd4ca75c355145248a2a6440c567656c345159215b0d70c942ac5ba66aa22a56de29925a491132564bd6821cc70c94584e17dce4448970fa9b7ab2562cf))
(br 125
(br 57
(k 8 5 12 0x1e34d0b5b9b3c808c93f84f4eab53b6732128a32d9e474d956cb451464a3a7f0ed8ed6c64a1b735995b2b697078d6e16b3090d6e02dd61cd447880c847494580c762625c9c9b29d24c8a83aacd3a7f6192128a305db1d121a0887204206029b8eacc5f3b00eb618abbe92708b88dda295c4050214281b29494063a7f0674051f0b59856acc5ea3ac12931503ad2501598ef8a89cc041aecf3d6e880b848a992ddb0a74376021828f1358ac75261c4c107f599828f85bc429a75778779d57e1ba991bae109356b242055a476ea264dd4adf60226af56cd15872b)
(br 45
(k 8 5 13 0x3fa3c2d6726091d768bd37464982325ba3063b45256022c2dd2a43da5c4052f0d58c4c8a80fe3ab76720773ab75221dd2f0111d3aa77157885717e7f17e971359c9de674eb0c1719584e9d5ba57b78568ed48d3c3768a776782a438a453a29e9d619ec22ac32a53a7508aa456a1643a42ca463af14ea04feb31da2d4a9598974344c83a9c53a4a9da0c91d6571d8abc57e40495c546e9520faed17f454b85ecac3e8bf2f4eb1d8aa7425c89a682d6872b257458abc5de2b4599ba6525480982405baa911d4e876cecca3752af1135958c925444a722ed463a9dc551e93)
(br 33
(br 100
(k 6 5 10 0x2147a93add1670b089a25e244c9db743bc7744d12f1282374b397d150b012022763a2056612240acceecf0d2225560e31d4993b4344492b869544ad458ea05661dd8715)
(br 156
(k 8 5 14 0x45458aac30d32122a2a662a650b3455321ba5349b2fc338deb380a65e2851c258ad4a08289c562132650774c9da850c3439543753345126186289fd631d2c9111663b94376d14a1986e1226a1c74ce2cc59986e117e2ccee9948a746e8e14888ed0c4cc4cce9519e4eca0c762a19c42d861dd672f11159cad0a2174d24c70acd6a3c461a444999d2a811262d5660ed33de3590ee4045ad3c4bd669938b86d22ca2d616f128ab30d92029778b0e9a0ca95d142549d204b5a1c762a15458c342ad3a990f14c965678ab58d643c586911869793533e764cb85ba75)
(k 8 5 14 0x9d935a1a4c21676bc66ab322ac30d609742adc9ba789b5f86b0f1609dcce12e9d3c5861523750b45598bd09332a2b3b16253d3276a76423753b12ee1186288a9186996e9b34510a565bb0d0bf4996612e9126586f19ac0476a2a16680a243b4cee92771517e3289321cb22df673386f22a652ab210710f95b97d24eaa94e8679413a62b35558b5126cf0956793b8aba44989380a2645459a26ed3e9152769a9d53a44c934aaa4283012032f898815989716aef49a25e31d08a96aef1b2594a49d31d8aafd260e19eb751529e7086b40d149a835cd69ef16194f0fe5ed149a87fa7bc47887113a75a49ba1fc384febf80e4d672b)))
(k 8 5 12 0x17b6511e3d61ab14ac15c2bd6d1267c7411e898e87767aac3586b6e8f615297a9b1d0959ca02dd29c4c4e9015352e08f9c9393dc762a32415c7f9ac049dc55bac3076cd45492d2933576c74f6227394741959f452b656ccf6e90142c365e1fc3c4dd4e9451ba754895c21cfe5395acc405ba4d6b613735095559dd9e16a2832f449214bc768b186a5e9a0274ea7797c05ba6b12e9b89880a3cc11ad8611ee11de11f3580d14809de4051f1d0a933901408ef3750a2fc6c9c4449b2ef08932c04937d12e388ad276023be0a2fc858c9386028933d0b5125e3c63a26cbf3783250a8f339d5277b))))
(br 149
(br 136
(k 6 5 8 0x9ec24d513d848b155a4c609b31322ac3064a755221add808bf16664a762ae106aa9c899ea2a30ca1aac1ce9210ac99eb55baf5)
(br 158
(k 7 5 11 0x25ecab312ea29ab0505fa4e86385666ab743249d598338d564acd4e25eb327251596c318696992a720a89bbd2e20aef5591320b4515161a26d5162e93857e431924ec82d14a2b54829bae1538b53744bcec82d1460a76e911e4357e6eb852653458bbe261eb350f586b243251e374b553b8480952d55996c132dd3d9aa36586324325ea974785aa4c64aac89a5dde354c9554e90b32568a86b857e73)
(k 8 5 12 0x58a5c5317e4b8a74307584965a1a4c6e870c057eb305953864bc50d898d91ac53de26359832673133783fa02f10fe38672b30d521a6978c4d7e0c980a5c86afc2fdc27aa16354dd1aac980d0c29d923c52e1c3015facf26430b11d62623d823742cd926abc6021ea1d4a8c35c34312f4edc21edeab38a96c23dc2364c909580b5474ac6260a28f0bd7893980a1270afd861ea9dc545e95a2f4ad78b642b49daf49cb55e2384976ec05667320226ac37891326a16661bc62b3b3e85e9643666aef8484ebc5011d2bd2c4478a911f0b3a88723d4e21a6f448d558b25ea4548aa02bf14e1cd6632450e2add2da748a9356e9015fc35c235)))
(br 137
(k 8 5 13 0x4e478a72272d510a9797c044bddaad093272898592f80b243b55a3c486cbe020ea44c2c97c05921bab19c8d460a762ae5a0dd92d1d0a4b42763a47566d9125a38952fcb33063aed06e96e5f01789250c1a39052b7414bc6588139cb63ad90f1a394925460966f18ebb48e8b31930d97c052e32451dd2b11b22174324b6978acc3c616486034d097ace59b5602dd9c9dc569da324dd80c442b5421ce4225edd808a1b767212f43044b764ab106ed064a166d597bd5933d)
(br 161
(br 45
(k 7 5 10 0x12677b24869aa3552aa724a1dd2178c043559215ae12a48ea42496d2f1808b487792bc5dab320a126ad78878a3e161de02c102e9fd520eab2c967226a1d53aa29aaef5393d1e26ac8602dd1c228aef6e8f1808435c35f648f52033b908e128a70b74b28e16e9d50128aad0859defa1fee13d682c99283c912588c9808f174a9e3b15)
(br 189
(k 7 5 11 0x9113580a7ac90d97a8d97f8b1908589c26c9de4b411b2f124a548ab1c28ea4e8278a24659de2560a809054055228f0178b044d54527235b567add14e4e53a434b1649413c4788b16490d1e3455398d2e4e49c9221dd929b558ab28a54b24748c9808c93a54ef1054aadd33b09578ce63a282ab1ea25e0253bc642cf)
(k 8 5 12 0x21a33deaf1292dd19e435bb392c2a089714cee5059e1d2b333e72911c23a60a30dbaad0975999e2b2a71261ea6b59a5dbb011aa85a2a15b4bc06220de359536127625e1a6ada67a56d0129c21562531014c8a7404923aaccee0c658a5cab67b2430de2525ba16270b76721dc1de6a97809050ed3bbc45167a67b755a5f53b1694bc053d1564eee2cf42c5167ac303ba74a62761a5c68ab164c94205663d62a4545320292acde2244b367c74828ef788ef162dd9c8bf33d050bf7ad0442de267ce5222ccf516667bc60242442cf4a2c54679052b9bc434225e2f5a089d5893d197016aa5c375155f9deab648ff3c478ce467a830119e2d5e2859622244baf47a912b512e9d1475f9e285a0b264a22abf089494e1ada5c2cc59b652e1dab2af3475fbc455a0a59b3e3a43)))
(k 6 5 10 0x4453d77a5c09d80b2d2ec306496ece17a0df41648f176a6c8a9e30d0eeb3c052eb30b3ad8931921e232d9273599be9f0b))))))))))
(br 127
(br 155
(br 153
(br 138
(br 124
(k 6 5 10 0x474ef15bc09361dddf5505353aae56e730d07d4083ea04e6585551ab5b2aac13a89129c92d6c49b04f60ea91474a6b321a5553647aac07b539366709153b561a2b485355661229d14ed54951ec9)
(k 8 5 12 0x365250bf5e93e4fd551315a9ec2c5568f8ea2c2c57a2a44e9b25129aa4af46cac44c673112723750b88a657e7527e0ee892ca559d69219e850a75fa2c23855d94eb4929aa994d54ceb39aa85f8eb398687b24a264ab6e94cb11baa72a60dd29a46ca54c48aa7659ca227547b2427e622f6729288f17e828bd4dd249c89cad63a5ae0b313a83ad549cad67a2c4bd4946c9628b10519431a657e415ba0532cce56a753bbbc5f93e2fd529c94127e21539aab743294e5ec3592093aad4c2d5669f17a429432cca79cb264a2f427dba5fa6451d7ea90bfb29660a64d99e1a51622c92624c53624cbd126dd598889ec1e526648b34c57e5390ce4eae1))
(br 142
(k 8 5 13 0x534cf4fc3c9122b64ece54e1b5561cc33a5c7b5fcc46c8750ee67aace63640ce754daad2f550b12ac6cd357e04da2d7a892c5928f1394a8a9a6956a129a1434d9c85492e9b17b5b12e12eb55eac42aa754d942d9988b509d16a755ecc44b8a19c8bd6cd34eeef14e4e459449622aeb14a858af45faacc94e8c925464ab45696455992b14589ca044eaac53d84b150ba41d4e2608e913b25648951454e92a511f5422ac95156b1166cf0b3678b339d74ae957b0ab650967390a7349820d255cc43bd54ce3da5d6af9)
(k 8 5 12 0x1390ad3ba2c2756612f5f04fe16734d2735d5abe43e45153b4d58e7214559be67a3847c8b549a9c49837526855394c428855082ae724baf5ea1aac92adf28f8694d097649d42a592a120a8688293eb33a83dafc29cf6a950b8416a49d9702f988cac9c8cf588cf2cdc210aa726cac982b37c8f5304598548d2e1989d57e262e1165c0be54214ee92aeb3166a91d2549f26964874a62e128a2a75d98be61b2517a64a2244464966851c242911adce4a61dc3ba5d3f27d562cc2843db86235b0bd869524350a2d4bd0bd5aa15d269538e10e934a9cb30c92b967570b5708b55690d3a59253042966e15a90d3a5927b678508bfac94c27eb254aacef1365fb856321)))
(br 177
(br 138
(k 8 5 16 0x9915abd102304ea7712a1bb6997a7447864d050d9287530af58e85ec74558995f90db35b09d648958eb3ca0a6a283253b8a0c959e4344cc948770a9ca89052197e27c8b09912f4ca74ee26443afc82b2d16430a1a15925a899589454e90565882a4442a641f47a9dd32b15f9ee8e02d4fa918e9ec2563a255f2cb6783db244ca82f10993d941b4d0c2832f7ac354f1319e778a2ab61631d4a99c7b5f85891c8e8712a4fa951252b6aa9d6589d8c986d1d1e7302256b11a184487d829c291169a1a1d7e0919792f5aa770d11d6793970d0d4e0f55eaa69e8bf9c9d46eab4828ab286f53ac751e930d529e3227ca2b264a29e3a2ba548c95e95b5ac944e89d4c89d2b9354f54f2f708b52b69d33c325aaa724a54d6a568573d8b597a4df2b3)
(k 8 5 11 0x21a9dad4508d58695d2a676b31353d941598b325f3909150a15f3130ee8e89c9194ab2c7097e9315f3a933137c833c6454c4dba29cbf1f223e424e6223e632731426e88514750ce5f3139eac4509524445ec748889d0e6bd8ed6d124648ca3ae9256ad9df5d60878c4c28672888a2ce61b2b0f19a83ea84bf3a9571d7cb64a8a722755a4e59216a539667b10a2ad3a56922cb909392727b02d4f6f1a1a9c9c89ca75d22443aa55ea514b52aca91435aa7254d962622ce6cb0c989824592e9adace3acf))
(br 159
(k 8 5 16 0x4648ca4c64943130b38889c8cb54a8626a70f5458dd1eb1d1621ba89ad94e4e4a749a2e222ce262629b1e24eacc2725345d0c59a3c1d5664c42550e5ec745991ec9044662b59ca3a23d929d19647ac4e75b08b5a92559898bbe3a4e48cacc8ba1856b751e93a9c548c95b4463a2f447596a789826e3a8c9e2bd49b644748aa3b31554e61f51d4649d0ea8ca3a9508acc55a4753a87659154743a99719598c90f53a9319a8e9b2c740f18ea9ca68ba18bd3e47cab47a9d474a42c9152152c90b39cad59652539a187507db3be62b1d89b3cac82a2f59cad62a142708b3226a154c4656287391663691626d7ac90cf5391e365795545e4a33919f593abc41ccc17886ab0454a569a3047891e730eab343a863b0b)
(br 103
(k 7 5 10 0x3063a73414dd21a1eb1da1b242b51d98a1a4951da1a5c56a86771395690d2a5921ea3ba6c9d1d3218e864c9474939b28c92d5171da1b2c10f255a870a1b256e95b28a1dc43a64a2aa4e7256484ebc464ba63ab3)
(k 8 5 16 0x48437672932431304d98331263133984dc74c91df4305f8b0bc46a958e90d64c4c863e464af5662229d8f94f62745098c4ce62049f23aa93e486954e939286b50899cceabf102c913626c7139a5d621923b8a0ce4c958d0eb64ec4c91e7311ef91363e566a1d5488a261f29104face4a4c52ae1a9ce42385aaa6b37c9490b5272470d2973a8b57cd4ddf1d49c54174b14d454e73118a88aa2739978f109d43afca18731ea9b89a5c74a86898ad8aa4c24d2e10cef5b8eb64204c9192509ec9b1f2b389856a5470a6c273592b6ac9f2e13aacc318f90f93ab8566a10f93988ab84a192fac9c28959b264a56d55324a6a8459992e929a534aa97af53abc63b0b)))))
(br 153
(br 110
(br 83
(k 7 5 11 0x7a898935504ad9ea4ddf1b2861c3430eebf428ad9d450ca13ab850d9c8f95690d21a8495a0ce750ea44c6d0d4ea5c27612a964c943548b4c4adbc82d9d4a3afc88bd6922829ab854327aa09355893549532ef9c84c93b0d09ed543aaceb6f564c54428792d489112a913282a16361129712670a161a1662d52ebbc6e7a14d2cebef9126166f94b8755fa16232b)
(br 75
(k 8 5 15 0x2aeb30b59c8709d522bf26a5abbca488b526aa2667209c9d50d21a4592891de568932ae564545aa232b27daa13eb37083ebe47cab41ae5e9f0e61cd3e47b0c11e3b98e7230d2b2cafd321c3090d63e51e4b0e1455134c9f284cf42cd3e2fe8e772b27c83bc4cbfa3835966f9958f9434a19de2ac544adf3259cd7c17f358da1a425aa4e5c3553a8acc9486cace10634292589a36ef64a7446df2558b53d4f6115bfd0d36cf192454ea4451e222750719cb857e0999cc55de097dcceef94e42acee9f1361d51250ce22861d4ce898db26261aa6d0d6ab2623e636868bf889d656b1)
(k 8 5 12 0x4c4e11aa153358d8e11d62a92a743e9399aac450c7ccc6263253526b555063650d3146d6226a758acf4af936156c9478751624e89d224eac95fc44cf0c91931121a58b857e32458c6c1d6be17f414c93117e45d260b157788b414c90ab7c8bf4c915435929d19210d55a7cc939ac626770b129a8f24c8290d95d4d7e3d44988e3257e2a5569d0f21d4fa46c9c9393ac551eb111e08f157792ccf33915131044a657f498abbc4e8cfbc95f8691598c4cef47)))
(br 130
(k 7 5 10 0x4bcac22e3abd1522252e59825c85193253bd1e26cf262282506931b0bd2b52f1da184096a971923264acf89a9c90a2a19267c96862b444a1656e111227ec99e84ae434d4291323b4d16b974b9551233d484ab95255c226aebf4dcc49a94e2a57e122bf45d262aef)
(br 160
(br 95
(k 7 5 9 0x354e91ab4d13d3d91da38a3d45d20a744a15c32b2623569a7a9c22ac535df391984e5334d2725344bbd63b5ba899c4383bc4c8b4c8d50fa98a368aa65de46d0d21a1ad0d45c55c29114e588a710a974e8f511342a2e2ac9)
(br 85
(k 6 5 11 0x256fa49aba6a254a174c751523c60836bd51127b51222f94b89547cac27592183572ae1f4919aa5d363a48a9f3391f29f13a45562c91162c4a4b259e13ac974d1cef13)
(k 8 5 12 0x13d13a4096277102455c267d1c958f98aa9c56828a04b1a38932c5de0ff21067384fe22c7ca04c715538ef10e1667ca154f2b1d229e5677ab48f5f01f3733bc4c499167c93945562efab8cf23b770ef9c9137cc554e5b0e1588f913e1c5029d59840acc1f2814e99e3a563133b82299c2c8e133ac49c9d23a6863a4f989a567b067449394adf281538f927243a2418d02a71269dac5de971c2227153b8409324dc4d9e534e14f419c77d756a428f98a9deae3547ac554e4543d4a953cacef1622c467a647ca750a548f58ac4ebe1662d49d2c62677d5c679626a87ac4e2a27ed554a9cb60b57a86b16a7b19cd586a9c475d2454679675b7ad0c588b50f6515aaf953cac4454e29d662642853aad2143bad5d20cf42a65eb130c64c91b58bbd2ec9)))
(br 170
(k 8 5 13 0x3d4454afc950a8e88eb3cb2c543ba3e8f4308f58a8f2b03b96cf624a6746ca2c752e4743e50b4727e90a3a9758bbca191b2c31d2128ab8484921868b2c8492c75d25251d7ad6c2764a8d8bd8ebbd2b4ba9c8da2a4564a4e48eb66622c442a8ac924a98858992974ec75d214d33a5d1b27315272710871e47598a9dea4c4a6a63212722428564c55c21df15092a75d31d0959885eb64a4c55df47a99210f55c5453ac543be9a4d477d36362434d8ad5c21270d3642242b89d62a5343552f211c3152428ab272ea79e8991ecc31328523a474c97a8c970c5442a624748e91d77af5b245442ab72f1355e92564c753a1eb1d273154c5635726292892af63a4c464c55c2474c145686324a6c74a49331577d1ceebf)
(k 8 5 11 0x4e5251258aafc5fc4c298495f28f58bbc1ce8a67d1c2ce2644cb333e4a223431f3138a867c4c8989967c94909395fa8715a39dc6a82b7099cc95f213313679113e46a8f98997e858aa1c349f24acef24a7787b236ef318a2be6266b4e99e1eb2b038ce50ac317e358bf0e66b8dc4d62971ea3d4a2c345ec264a3e4811ac5a9ec1adaab327a4eb0c5a9866a91b08f95c46ee1f27524a7cc345464a27642b52c8d53be12634b83db0ce113988bd5523d5113e4869457c9647aac62aa7)))))
(br 141
(br 83
(br 75
(k 7 5 10 0x44d928ed0c30d526a94340892d0eee09989acc93449132cc8e9928cd0d6b1525e37497b25ea0ea2047a9d5872b06722cea0c69d40b26ee25eb30672c4dd95a4d1220464d443ac45131aa4855a445054265693109958914bcd564acd6b3d27a5a98622444d24a4ba6860bd74a4c3d8f531ad62747)
(k 8 5 12 0xf111d324d71319e455024798c18e563e4ea23ccf1ab3d64acc679053c889256811e46788995a156a932624d4896c8c96788924acf5483a9274724b0b428f94d4618935aab4a29eac98ad7c2f5b250e16354991264ca441653a33c893ab267a274a1c2c3a942355ba1e2b3959131aa3aacd933d548f9264a1a4ca199644a0a3e56b1d0b39f9139788f9db262a3e498c2c92b245ecac95892b2616a91e224d6a514f564c56be5b125858ad132f59e89ec142cd316ebd55249448c644be262764ac912f64bd62a27ab344ca08c9a89b23267b2f1963a66b4317a4d49aa667b2b16689898a4b15a189abe48995d7de26f1476e8b516b15214993d88e9ec64cbc1f2534587ca84f7478983e4ea9127a850dd428cb489dc3d4c94c9ed862e33d4752f085244ae2644496a753dd1d26bf))
(br 75
(k 7 5 13 0xbf23c215124ad13399ac5fa4c233256e91e0957c9cc39a3e563e47789d1c399ba30d1e226735f864ac4225663d935399d4318735fbbede30c39bbeee17aa1bbc3244fbbce61f2750f544d0d663c5051f2ad060a25e282c7428b25bfb262757358f90a0be626b323abf1318e87d1c6aa1f55a2d516ef15a2b57b774988ca4c70a3c6096a2828ea24f5a1c4e8f15192325f21bb7926a44ba4eecf)
(br 163
(k 8 5 12 0x44c30d1ecb08f8a9139f8960ea4eb2d9e470c1929431b26eb0d962c42759e375632520a455bb350f9928f99a91e267719e1029d0a69112233cdd4e9f444ce6956589285067b258ad0d1e0958a9251d292c74c7431624e86ebc4ea4d4b14fc4ceeab1ba748648c96eac64a142ab0756ca2c5a94515d127b8992513a6e8758a92c8a875588f90958ab642562ab1259dc1224cc55b258a2c6e9b21f26c9d4ba7b619250b1448754e92b1f25566a754a95c226892b9ece644d2b0bd386a69ea4526bf)
(k 8 5 14 0x789492259245557250c98ab7425eafa262b1310a2c52a3c4c97c836502f11b30511592b25123d5251ea1f2f198b642547f9882d5633128325b988f55c546a1416eb848a829a25e22256a6e86e95923d132564dcca09355056223cfeab9e8ab67b2c266825266a6c8a6ad4c99e8b526ad9afbbc4cafc4d459a4459a7c898a1a75666f12a3e522bf22609944bc44cb756650c5f9ec265125f8996eacede6b0c670a0a13275495e26e913af8a1a271d559fe2a4153d17f3117e82c545f8d60e6591de22687353fbc5b22cd252861333574bc616122f11e222aab4a86ea555a37522cb67837566658414a7130dd4eaccde166915f9053c478ab470912910dd598cb20a3753ab3379560dd59a457f6f35827d6755474e157c9d878c4e3aab3fc548c9059a8f58a8bd17aad0739a97e89262f978b66ce77))))
(br 159
(br 83
(k 8 5 12 0x8a90992b751942cef105889112233d12f2dcc56b2b0de4c49e97b6325e56c3119a0840c962a4846f858858d51aadd8891182cf656b30499d4d9082aa67ae1959054e497b264a1922aae16ecbe2a24467af49eb545367ae98c91133e3b43043ce61688898be59e1233d19e4f50a33e2ab525633e3a3a6724f49ec456a978c9251312c87b3ab547a892ce498942cb7c8b1c84348b35a91c5b16697a9a2ce7213165be5226f6acf5e223b4324a4c8e95a82d67af13a874ad55a7b829392430b1531123290835a044bd0ca992b3c2860a0f137acd961a5479286932e4235448a86f197cf59313)
(k 8 5 12 0x4f422526ef17a3660a1cd923c4c997c4c8590544426d924c50513149ad44e56b3d8a9b2ef89839c4c958931ce264ac4f92639c4ee6470b11b25059f6789aae8e671de85885414dd0a14286acc5e2cb06950cd632d9ec989a5627cc911d85b2c8f286364324dd24596cf89d9cb609d64c4c67aae1cc6c8733749167c4d9633d6767379671f3130a0c753d89b65568716650c375832f27c67121b4871116859e92f50e2a67b243265e3388545a6c27cc99eace2650c619b32b4789594364c4c47539aba7b15232475195e91949b65de97))
(br 171
(br 137
(br 88
(k 7 5 10 0x51e76f94843393b64855d1ca3c7662125b4aad1d3248e96a55bbe2a22a6b24c7a93b428935ada44fa652f4128664a72283439e85152ef909f5589f4cd068e193410991433d4bbe65e27b390ea2a5162ad5f2bef94ed1e62dd)
(k 8 5 16 0x7cb2c5867224daa24c51ca3a247f3bcbdf2b5048cbdf23e5121f29149afc97a869893112f4c57e430bf1f2449de5f6348947186a3a7492a8e7f16797d3416e5ed51660feb597be53e16697be44c9f2485de93569412627c82d6f2f93bcbe3af1116978ad0bf3bce64a17e54d1d3913227ed32f6ab7451c2b52e5fa92931798e9475aa24a3bbe63051713b84d8ef2fb39514768621a7710a6a8514755a6b7c93927365292f9055df5ea1acbea64ce5fd051d48425cbfa095309933d9de32f44b249794d409d2495f212544a6413a2762a7792d7d92064a248f2103a9f4ef2f78c2c132915f8f92f45e9f339788f91ea8ad0451456df4ef2f8e91d23abf28e27221d96957ca3a4755f5ebc662d9))
(k 7 5 10 0x21b210f964c94868c192d7cb88b319f739a85ecd4c9749151675f10a33c70c54a9a08cf30cb3afb264b43064c962a444b9c55ba2e6e142d672f09719650d930d272568b313a4bd0d922cce1166c984b3e4a3bc043a75930d65b3e4225c6e8f127238682c992a3c485923844f9f2f1282505c238552c99289f35427c934bb85bab324a24ac91934355b2e2b3b))
(br 83
(k 8 5 13 0xc9192f90755fa4c0e93d99d6a4f464b3c67aa424d6a6499c8e0794398c214ae7b0f9a0c357f130cf19e2d526e1928bf17f351193a8505e315afc96274314732d9e3742d4f959b262a1aac99087ccf51508559c86333b1122d566166789d343193131a844ad461966c99e84c8f98cc4c2cd926e9137891316a465ba91070a648ca456689b262b732d826592b31e2464649e2d53bc4c6ad0c44de2544c364c2c78b646e8dd3a96624cad227395a83da1a991bac31aa44acd933d37864d047884ccf5229323a47512465ba464e18ad0c1f275142999e88a87b42bc42da9ece542f9a3c4d7f2f0875a97e0eab5499124d4619261e293bbce5f21f2bf2322f63af16c81c293449f2bf1f2598a6b0cb3af8f52cd52c91122843d442b2ebeb389bc419f02afb767b2b)
(br 163
(br 95
(k 8 5 12 0xa0a6af519286c84a19f20f96199c3862a2653ac9a0c943250e1826316244a14ee2c41d562559dc1928990a4a224d97ca1d961f44362a8936424275364b150890cf5225710a3c4ea6c8855881f50d219d5323c49a8c98aa24d9489dcf64d42c49922a853bc94a687b242753e66a7d09d92c34cf1322a464ea12578c54dd61831a643183d9d50af103ea1a993d84e899429d4c643898284ea58a1463122932b89d2d28a9d44644e90d4cc962a455bac30dd214ea5585061a21512993dc4ccf2f)
(k 8 5 11 0x49424af161c548cbbc70921788589ce76cb075274408ea7365809d5ac5485319de5f130b192858c65de232679cd9618c60a42cb85823275324a19ec84374358e6c9238a19e833850be50a63216508674eb2440905142f91bab13a8ccef2589d7c2c63a232bd27a938a86e9628f0b139b2e764f4324e6cb1358e96249592192dd2c65e23a9d1cd96771622559e4bccfb383992acf24b67658589ba9904cd059e6e8749cd62950589d341678c90d739495ba9d3b99e26ab))
(k 7 5 12 0x33d3522a6786796315929154166aab0bf2821e3451e34db9867324589ba7f55c4c5a87ab753ab985ea4a9d5face2a18645519adafc8c9e3136ccbc67839b2c92acc1cd96ab8acec0da6b365560b32ae2b259da5687))))))))
(br 119
(br 141
(br 145
(br 83
(k 7 5 9 0x2b4569d48ec544751e9896a276a08b3014baf49d8f11252ca5cc61455698e7ac90c93a885324da3543246495ceab14589923ac93d83daf5461024b6221ea810d47a97056cf52e4762ab502764a59808ad9e93d78b24c767)
(br 153
(k 7 5 11 0x162a99dd5498b2c0ea4c97a59274aaac663531315c458cecae4ec9d9ac64a2a734fcf4535ea224cb09d2256a67518cb27c4fbb480ac4162958e8cb4fd342fca64fa64bd3bcdc18c8f28c2850a77589b21dc5896d9607b58d3d011621b2bd8e86a96a9f9ed9cd6b7)
(k 8 5 14 0x24458891274d945476a02859b9dc4d464d366e8f0be9723a55901c59cc26b4311f554c43988aa54ee47c744792a9888f0a958a563b4d2033b9b94c4d411e8663b38b1364734fd6e28ac92c6445ea28a047d855653448b1162ab54c463b151e2588973c8ab64895398d5122bf089888a97ab24a7010f11e253458951824f94ce6d99be0c40511262404c75f0b28a915286a7c04c76f0959d8bd2c89ebd62a0579dc047cc7415e02c9319150c98083db2562632768aa7edf674b8730896cc741652e254ab0f297318f11634d1415e9aa7327ef5c1c056e6b)))
(br 75
(br 73
(k 7 5 12 0xc928add54c2d4428753556a695390910a215928927d633d03ad5c9f98856af68b1525a0fb4d13f415162af90b5215374493b0eaa79121d56b775392b10a6a94d4de8a4ddea354f55ed0e0216b5517c9f26ea1bd45fd162b110d598a022f62a2f44556a9dd5c64a7c1c5928addeaa4b49a8ab526822d6ef15a9957193771123d5934317e54c56231d2022455aed)
(k 8 5 12 0x2ac3267a475db4f1564756eb51e26b99223b155a8b10d25126a8e9d4216766b096d5d3e7711976cf6663325632dda3b6261569d0895a93f1113f4513eaa8bda0c744f9ae35c8ee0e5a8cbb46e92b7ca3a25b1d35ddb13358f935c2f6831d28232677012760e998cb6a6204ee354648f6570d764a7e6a1332d1ddf29d06b9524e9446a93a991aebd968aaadc45682bd8cbb666730b1ab8a11cede11d4ae2ab5358bd27b4f2d54e0e98aad4588b15adbc4260232495a3b155a9ac88a7a205155e92d222c94f69e2042c4ea206225722674c556aa7a187cd7c3266a16b418e8d48c873a08c90ddaad9c6eade6b3d0812c4809f32d1f337af9de6663))
(br 138
(k 8 5 12 0x1254dc9ba4423c895eb5c5ba7e0b73ecae9a1f6824ac49cdc4dd5395afe8af91566b86baacbf16e0ea795ab76620b5a682adae13ef5b7d34a74328a5f84fbd56a939bc44569ba24c49cac9b93f411261ce56bf12258b768a54c4996f4116e5385ed0512112bd5ad7c49cdc5b8bd1b2752dc524eaa7afcac9b8932ac49cdd6a26e5ba65e29f988bd1162f4e7373c47491308b29d0c44e826b44aadaf351570a94a926b12b9490bdabafc5885bd253f9aaae8254c49cfc3a941558bd2ccc46c953958d9a1cd5e20b588e0c5f877558c617e5ad84368f645c445a98f07430a6be56b330f913e790be675a8bf1493487519cf2b588a4e6f1d)
(br 155
(k 7 5 10 0x5dc1023ab2c9597db383202b78156a988c04224d93b5563b4f76f29d0c27ca6d146ca9a777c87316abd0d95b96aa38eccc5e9f2809da1eb359e92b192286c9809da851569eaa6221ccb50bd21602c923827ea9889119eb2458ad4ce93)
(k 8 5 13 0xed27a49b246493d53b74bb84c9d4575b9013b5ae7316e153a6b263aa916a16f3f2245bbe5b22f54322449cfe02f11016482033faeb24326023d4d99abc5121b335608850ee9d0b778b640eeb79994eed7c91c112959a8f95a9921926ecd4768c95fe66f91a8b5326220bd9abc4ed4042c56a2c5bb333b8bd3b5011524c4a96c931162f98c96a6eccd6e224dd1921e2c9449ba3b43251301bbd046eb5464be44cd921ed523e5e25b53d7c202730894c9ec47666404573d9deae1354ca3a7b1223d8dd406be530dd3c8bd448d53a8488ea7acf5e21228908980c450a9353afc113357883b582734f8730915eb650111376a026b5b851cfc398952644aa24d626a895ebb5aeab)))))
(br 145
(br 153
(br 138
(k 7 5 10 0x276ab010a3aa851d56c28285191f395e844af49cad49ca746c8f49c95295a6cdc4e8276c2514b8b540921365625044eafd320ea225024753a23a9d3594d2551f395ebd4928b121e324645fa3aa68dd2f47ca751f37bc91d17ad92334717a9c89cabe977ccdeaa2dca688ea257a9ccddf745)
(k 8 5 14 0x64b543ed7b3726e1f695044d1cce9d5f88926e9d649cc16e9bd55f6a91963d4773ec366aa0b1aaaa5f7674e89d6a85ebee6e970b60eb3117b1d5884b96c5eb644b9475eac5022c4a31628f1b22f5625acc66e0569952e254814daf4325ba2f4c940a9c3250a324c62de765e87532464cec9baf51eb1a284d90a5b89b4bd5425eb33d1925b8bea3b555052e132979e9ac9b9375f88e93b4ab2d2eed17a16abd98955a2965102a30bd57d4737276b7278b706b64d150a4ec9db255217a8f1ec5e90d2eb117a285462142733d6ea3c4090aa3b1a9dab191524c5378c8325bb194c442a044c4ea2a45f9933d22b554f05))
(br 159
(br 83
(k 8 5 12 0xd94383f21d3a6b1e2514d6355165702f4869b2c840cf440a56205e31d1113a903453599c3c4b6324a28c93758610f118ea7461a3af13588e8ad64bc42a62ad545d0c508d94e88b6aa8c518ed508a13693d233156e8893c434a5d7a15a812225155a7512e2a5456e9ac4667a2329125b0d928f097548b2bc480b56b225c325623253ad53c63a3c4bf3268a10abd1929d040af5e23253a43358c91695e856cf686f110a4c88aa65e226592d52c919097889125b30c888d57a882cf68a61b251e354ed11d61aa43a9e5427b)
(br 163
(k 8 5 12 0x13d23a7a8f92cbc4b38f595a7a7d1f28e9ea8f1215488f9c8bf23ab57ca7412daa7a89523c2dc8f39bc43c50e4a85e9651e4b13aa31aa51a6e3b0128a4284cb545151d43a757e2fc32e3a89d042a5824795d562bb1923a22cbf899ec8ca268750bb44551d23a8b55887116f12c8f13e851c744d85f90cf71350b6422ad5459150eaa10758cb251e1eb3d09b2fe7a753d85a8516a9525922a47942266a6354b59e9d56e22a7d0fa9d09d13a75649ec5e89d6ea8c1d62a2326b64a3cceb1)
(br 183
(k 8 5 13 0x658ed0a13aac48c8bd4dc74f6971014a83ead5124e8a1202ab075298c333a757e87078a260228450a0562b70aba191e1f43e986f113b60a3c808bf76a7a0ca8eafcb588a74a60ce3d90c2553a274f6734b86ca32888d58ea0a7b0ed3d8768ab21d0ca60f6c347a1eee23a514f65323e6e0b54d8f516b1d299f42aca69e856a6c26d2aab88847a6c47bc4ab44c045a94223d8623cb529ac44db656e571ea1355a94d138e8f54753a464a0bd4649561564a92e6b1d808ab4f5b22a34323a95d14f516a32d7e9d23a2757e64c0455b66ee4745eb64325963d8ab2745057a5593b014390c0d301479cd2e23a29cac3a85a90d02b1156d90bd23a954f5e244426c89256231d55c056e6b)
(k 7 5 11 0x4544566b1d11d8a8254971d80bc4649411f248952bf3762b77091558f611e73af85583d8e715bbd142591d8a90142bc50e970d91f33da2a02b708b1ec5328aab88834956b50ab8ec44a68b1a08aacdca195b453d622a92ce17e4b4463a156b10ce9da2be62a15ab715612e83150874e8ad16f374b84e9d557116c8951931117ef50ab8ebc45589b3c4ea09d39c45693c83aa5c9d64b560257))))
(br 83
(k 6 5 8 0x888f58ad355f186988671154ea1dba1154097a595a86ac6542a304b27a88919222798a9adba5e8448d58ccf4b095244c05928f)
(br 163
(k 8 5 12 0x23a4e5417a8f9133414f4fa0894c86aa152a6b12a476f20e69b3eaae022b531122ab0f94755aa16c87d116454c6b50a14a9152553e22a28d353b4d83acf44e5154dad516d558adc4e9522144a8a142bb4d92622ae82b18c88c9960a1eb3727280939282b17ad9e2acb0ad2748911558ad63a2c4828b18cd14659195a919558f141439aaef31d3e86aac505508a2b650598a8c3558626d562a6448d6690a96095e0a3c459cea59cd73b1461d6f22a49b55889275931d8093917b254645e93b9d2824f586224c35ebd4147399bc762a1aa1d4a2a10858cb240e455d04b719c1dca99d9449db76320eadd8a9ad628f)
(br 155
(k 8 5 11 0xab1394e91d4047ca746097ad951a1c8e891475113e8661549b30419a26024c4ab285b24ec8ab5562b709d4391116b1d1560ee42bed1301142d91019dac56e20a454ee9f22a2750ea32ba194b58e826e3afb11d7da260226c40ced62b7b790c8c9396c882a1455ce5da13a5909d2c4abc49f62a32539464d92722731927edeed1164fa0a55c548612b4503aad536199f44e5f62a422c8695558fb1f67523a3eaad13011168a90110a639dac42238356b656e1564e8ab768a1589191eb016498d1e57)
(k 8 5 12 0x10138901658cb19632e3b0145478864c051e3c69e6b2264ecc3659131359dc0465b64d76f2b29c8a37c9391928f28e3a3748991d8acd45491d4d62b7d55d6ece87048bc53dad93927c8baf84e4ead50854e5aab511e475aa27c8f13ed5afc55620a0a657a1e50a3545ea76a7c752a59c4ccd53910f3d3a91d44bc4448d622444cd63a0d5adce67635535afaae0207ca85e2ad1364492207748cc4405326b78af5b2b7))))))
(br 137
(br 153
(k 8 5 10 0xc9182bf0897dd9c3253ed709f609926727a7b1421dcdd0d93ba86be36498bb42b60b3d4badc5b8ed3b8b70f63656e775081dd0ab1648c91db050c13260b3d07b6493e774b95f474d912e1ed7aed7da043d92113e670ee7b4b93d1454bc95f20f61329f4b9de5a12ec907b50ce4398574b93d10a7728a97afbe5ba0bd112d71927b27e8b3506ba4ce22731555ca6534753394d262bd3dc75f69d23222cc150887232d72d8b13e55d20aa9af9392729313a731198aa1c9899c324e64c4cf575f8f92dca091929e0ab50f95389ca9e8629daec90415327b53afe7ad5)
(br 159
(br 163
(k 7 5 11 0xed0ed39826569abcc4ce3dafc3f8d95b8b70b79abb4e6ab242225ae24c8b1cc4e8811d4c9458d749dcc8e131498e6570733a9579894c4d8e60eab136662670c916331192a1b49ed7e3b46cb048a8533a9923b5af57022683357688b6cadd56351123546acd56a4c4354a782ad49a8d54146753b248e3b5351da828f16ccc57e2dc4c5ab052628cbb5573d)
(k 8 5 11 0x1aa4d662bf14364a5c44531a2842c15e21213ad0c5f854b549d649eedf5f2229592125615735a1a5c6aa9d92b10b15f8dd3c52e415359e9350970e76195a63051ae35e6afbaf892a3a5b2624c63b572725063a47562b7a9c5455925136952dde22540ce974acacad8883ecb71a57a9103dcb6729d9a85e926972dc2fd3a55c441ed7a2acbdab81ad0e972ad6f538eb644397a5b89d2425b9cd5a49425d0b2d50c286931edf65595c1ed422248acd556b76b81756eab0aba9cb45b897a9c663aed))
(br 171
(k 8 5 12 0x32498895be5929d256a68759886bcac4ecc5f2f1054cc60a35c2757f317cb5455a624c485205f24e4af84ca5d566ac8498cac4c5baf99eac409d4bab65a958ad4c44c64a4a96ef17c8bcd15312632d0934e96e4c57af18eb649893117ad72624867a9155855c84b4a8b317d827d56c11ae2ad3e4bcc60a29a7b0992ad3ec11ae12ab78ea5e5aed06baac5f8b735c9f55cc6822d4bf1ae16a9710a16c39a5e7a7da994535c3052e6b89d1a9f69b2b7c8e915a12a4bde6a7454c4bebec2dd7a2dd562a654d57439cd063a17a5056a8908ba090cdd1ba16e6eaacbfb1d1c3766257c4f912d70b62a57e2b8b54bd4e924f45a89325d5a5152b612924ba15f20e6ab5bcae0b15)
(k 7 5 12 0x11514f67055d062a24ebed70b116ad5988d53b64232492a3a931158ebc445b557e093a0b5c4c8254e25749a2448b043ab75574722a29ece3b449d7dae1714e35d67a18d91e239a247c8936aad44c5f2a2ae647075988788f198a74c62643b5628ea7686bfa399c36556354829aaed2be408f978b669e414f122a4c46ca84e63e4d9788b16ad7c489ba829055063a245b222a48c641f5124f5234176aae8eb7))))
(br 149
(br 138
(br 142
(k 8 5 12 0x2af432ac98d4c1cc5e5f2c30a6a24d93a9f353ab87330c399364b9fbc43a57e262e90e64dd2439943219364b0b617a4355a8e7e3c5492dc7884996d1ef9262112b52b692584a4ad4ad7cd4eaf0517a156b5a48b50ce952a415cd73c9555e87324d6b493a874d4cc35bbec3a42f4f621bee6611e26d6e23f07630f999aaf53398ab1635510e430b521cfc2ddf63e56b33518fb0e651cfc5adf4222d90f3495e8b1aaf495a9d42b94955c43a8c88aae58c873c44a9e547555abe52737)
(k 8 5 13 0x1f6690ab78b5417a3abc4a4beeae13a0d273126895e8e958d8e6f45039aad6e1d4896b8a49d54e2f46eadc3c8bd349625c478b64ea58d6f5fabcc4538735b8a188f498934b85fa4d4e5bd7e7e16b6109739b75551bab7ab87d1624fd542dcfab50a49f66e50c9955b75ea2f45193eab05bad4ab3484351927376bc442fc99c868e2ad6e2dd3316b88cfc132bf99d1c788f21fc9f4c865a6d52585790ab206a6b544d5cea2d416ea35ad24526875724211349abcc41a4e63f927636b94d17ad7081748d254a4c304d24083cd257a892622047b3987dccd46b72621e6921e4c117f4754e3230d370915fa1415d565fa6d5275a2c145896916c49cdca8a6e4d4b6f129aa9a5c338733eafc518a39a905a9aad2a4e8ab305aef9))
(br 153
(k 7 5 10 0x51d9254ebe57caf9ccb625aababf534b8afa5ca292eb18cbe4a3947518a90549d663216ac14a68ad479aa324fb26e2b542d91925f9f63ee029d3987316ca6a635313afb5485ec6421c141cf1e4b13a3a69afb105ab89d27cf63e4465373a931102b75eb64e6414b52b4233372b93e7b49d4d2f1d)
(k 8 5 12 0x8293ba2a430907b28cb64b9575245acc464a3ec22fcc92729512ea9262b56ac4455861cfd9230c42956a38c8f914e375399b8ab262bf1f235672dd10a7ab24849ba2ad12b5ab961354ab4de7f119eac43046089714e4bb26ae304a1a5dab3b0754ba6e55bd62225c7d8c328a4abeeaf4d11e25c4bc648ca6f11498f1a187351cfe3b0109596a322ac4bc6439bc49b963a192cabd4c3e66e2ae7ea38e9310e653afc4a8571359d8ea7309539cb6a6584759fa5c1ceae2256eab1521f654d8eae4d42755654d2f558ecde22d9)))
(br 153
(k 8 5 13 0x414988d75e93f16e5b9d89782c642dd0e4f94105ad24eb530a9a6e6e9f8288f0b798af4a4cd5ae57cc185ea06ced908747aa45253a5257b35112225824655a28ca491940a7d2305a2c5416e6532602202735e8499c4424ae9d2a68710110155ce6816596f3b0f62129d3986731e7b49af52e0811cd2e950934b91e2566eb104aa041e4ea7b398750ea1d43a9c5962aa1e68a753dd3c2df5551613014ba769a2c505988bd0573aa74a0d4c3a502272754ed9c3993909db0a1cca162226a74d5b9395a85116f415ecde2b1d)
(k 7 5 12 0x24c404f64f93917aa99ccae54d26ed145808bd1833b5693ed9085768cb50c9382c84828ab4145193e73b18b7a253913e08f44af49fa0aa6731ae35e6a35c6bcd46bc1486a30a096dae2a7395aa4e631508f20298a2a57a188a992d70bd12b4d8088b8a95d2611e51c05311054a9452f44ea1eb623c4783aaad975b39c56c71d))))))
(br 125
(br 107
(br 153
(k 8 5 12 0x4bc9ac351d0734a88e9cd7a5245ecde630b0b5272718684bad5560994b93539af64217a9c85ea2592718eb3c5e8c92a68a12a7327289081b3c744487985af44288b4989b14627ce28b44854c44eac99bc54988bd26f31135869459fa5b010ee4090d3a90d2985acf65acf8885a8389cd0b374243255b0d0e30b1921c43acbe120eb2f85a7642404499469d2aaa2895678a908138a5c4bc053b2f12a25d3a498c912e9d408ea204952621cce25baf513378eb8425c8ea5f394e8792029aa3d5644447c2c299134ecbd32595150a3391314742fc566e8f09515e224e43aaa63a23c22c86958aaad6e385310f296a824c45bd066e10a9d97c4c3c88f1ceea4b52fa2c44a28d2214f31527ea488f55c657aed)
(br 159
(k 7 5 11 0x1572f15aa18a1dbe0a50e5f214651307b24cb2b26261472f70c0446526274ab09d97a644c9ee26132a1dbc2649550ede54e5f114642655713a274567b3992f4b8399ac274e65311625eca26519399544e92fae91d0b135ebb4828ed56c4047d3db3ca31ea82a6a093448954fc453598d0e6e12a24d3544849d047b5fbb62715)
(k 8 5 14 0x11f2b1822225be2731768ab1d476a0b414ec888e75b1462561d6ca7320a3985bd2663414eede578a88a8fa10b21449ec56a0a98888a6e5a7367cdc6489d2ac4c8a932a2d9e090d044d89e7b678bd3045460a0df0b8eb3ea7373992b076d4d2b889053c4988ad88bb501908ed0c12dc047684abc45ea5c64d0e026f1921eeb61d48ba1aa6cf8e8649a4b588ba0cc46493b2d9171d0bd2dd0e2b372022763a44488af5db2f49864a4c25527011124e8c113a27512c9358951928549cbc4551642d7a4c411331a289715224de2894a9bc4b881888449ec6b112a2d26028597bb62757)))
(br 151
(br 153
(k 8 5 13 0x2d455a5455891aad3aa90899d53a29b0186a1459a1a55895b383aa742cd3a4061b57429dc3a849a02bd14580a648093924e2644ca98e9d53a4e45554d112bd80b861a9708ea75664345aa763a8990cd56212dd868264a6ab1bb0d1e85aaac2b4952887b2461281b3ce444e8a1ed3a86aaa27219d929d0b5426730daba14ee0eb0d13e3aa741a4fa4341c53a2f61a0e29d1bb0da79ed3616b3911d0d9a19d4f69d03b9cc34ee4323a44884a042b61b772da4d2ecf0ed1624ed12a90dd80d14a6464b122289a03454089097a5f1125689b1ac891e4bc889aad350b0112e1124328a8580851533019cb761a04d4a89b488993ace45352b1d1233ca9a535120be895e86525490a5c3f912a96ec0556b7)
(k 8 5 14 0x3aa744453227519444ea1e32b5eb6427622ed113a285ec4de3012323d509b390113a1369d21d9e26086464d61f4f1212812d91d26cf21a89886a232b16286a23396c895475da1128e87524c25e2699a2a742cca6a161ae123a25d8610a7b15c4d89d254b66789bc6022267512b1323ace44de724d256957a82c4ea09b33a253339898c161c2c88a26ed09ba6c869175b708952f5e20ff0d13642cd6f113626ef667898a6a3c2648f3a8479d55af161c056e4dc2030d4b897a78404af372990d53c326a28b4d899099245ba4350a3310c0f1434ea97202556a2c921a6c4050a2661a8b0854c840495199d45161a98a65e240956673bc8c2a48123a7b338910dd4c8751e44453216ceadd1332d4e8794250339075206f613a7520486853bacd9f57))
(br 103
(br 155
(br 142
(br 171
(k 8 5 11 0xb122a25d52ed0931269744859c8d22bd07d0d2772cd224ed26b510e5987b4b89da1d26202404929da5c9339ab41ed5a126adbe8c942c921c464858cc5d3159da742ddc209d37a6c9c9521de66434889ca1c9b24c2a66a4997a7356a54498cb2d62a292cb4b89312695548950535489588bb55616a10e4bd4ca21c527390cb4baa53a2b49d1564d4f2952a65689ad4d969715a4a96612b5965a1ce6564a916e9b1524e8794a94c4e8794a895439534b9cc4da4de275)
(k 8 5 12 0x8b16e871169f24c4a8ad64c543d8569ec8649a5c498973d92aa922a175521f44994d6a0be8b0969b0a98a91525d3eb14aaac458bd449394a87d16295238a92550e21c4ba6cf616a21d5a970a958a55967308911273658893d87b0f6adb3953043658433d89554d9c929d0e65bc488f21b556970c1659ceb25144e95a5b9e4b2ad672254858cb4a9cc85a74568f2ed549d44599221d5289876a1c488ee15d164310e22448a1c439d891274eab30a2a1c754e8491533b0d2ad10e2a469239d52a7365859a74a28da9b122569454e864a74da7709d218ed1cd9612c769d566873d88b0774883ba2d2a6515a4e445aa52a2f478a544aa6c672309b55c4d6f63))
(br 145
(br 100
(k 7 5 10 0x34a6e0229834a8a332ae86067330f129a7491659dc4e89994d66870a6157153b8cbb189fc5445682dda289b1dd452ac658913b8cc43996266ae537aa2c1f48e2a5c21d4dda28530a0a143ad155a1d4534e95c34a1eae73)
(k 8 5 13 0x5b9f44556ea916e3b5523645baa62b41143132a1b6476aa682828e185d54a2a6222a77414ed659113d67e2cec69f0754b8660754e9dc4553e56666872983a8d9b1881244a2a66ae771da48832a64a6875995950c6eadc548a62dec66f4d854ab2872234538420aaa9d662095889d68b3304d95d66564ee2545ea5c7e1b29d254771594a941435154c8a9aaa1ca75739ab43ea862aca1cfdba155c4a65111da1595ec84d20e6298534aabb150c49a5330da083b9cd63579d93d0ea4452a1cd0b552af3570c04516ae28a7ad056e42c65a7c56a823d5314fb7622515da16aad8734ac2dc203ba7d2a550754acc439b856339))
(br 138
(k 8 5 12 0x48a7f350d2b694148992808771daad15acb2cec73b09f55bd45990d2cc1dd665b09b21c7495ea67356a723b50520a9a8d9374eaad223399f89f0ed4e9564d8ed3dcd41369fa4c14658549f4f6132659f5dab313e2a44d90e7b0694ab2d5a73b1cc41db41a28a4bb454c166232c7b1671116a6c95305b1898b6498c2ca095f27e624855328741b1c15224843b8a95bd046c9ba416a6194815bcc42feed1dab7a0825db36788d155a282950b512a757ac44afa82a4a62ed9c90509b88bd488d159333)
(k 8 5 12 0x5bc859d551059438b7a0ccc9a84d8ed438ed25596ad3982448782ccd5363223391220a965d4d3e13e6c95aa99a89abb6029c8992f4549ba7d1264e5028514325a54b58739c9433da66166cb0ed4e8771c9eec69f069b490110a32a7425eb673548859c83da64399a5baad88cb415916ea956d050a15aa909fae931548a948aac54cfe6a24c32ec685868730ed4289d2d4aa08e7316a553ace4428b52ca8570b243b8abb296244d334fa5c13254d6dc2768b51db135b9359d9551556ed6432429ad6662a5661c52625c4fa1c34b74e6e13aab62255456a4c0ea970ea69569cca916a16aab4883aaa55a2a442889136750eb51399a4ab64b860b21))))
(k 8 5 11 0xe14b455a121c4ea0e6754c62ab3ccc5143a8e29d0ddb0d9ce72312a8c8cba791915a4ac56ce4cc65cee261934f9187a92b15099a562b771962b495399132a323428a1ccd238ad15021c25e94c3d91315b152ce9ea273929856c54b3ce4e6cb4e8325eb6746491a630b78a1c2cf416592619c734f8556cf15464769315153b88a755a1cc7689d9cd4e263b4405da810714d9012acd6222811da15767a09a596430f1348f1358712b4a299c56a029bab9ce4697))
(k 0 0 0 0x0))))
(br 133
(br 107
(br 155
(br 141
(k 7 5 10 0xcf07564a3c3a83aa846490b113d848b24e167d0c3259e73091428a72260a0734499e854c864a445a8509ed0aa70a139a74825489926241531aea85da17a274918a9ec1d4564ea991429d40905449cdc2b3)
(br 153
(k 7 5 12 0x3a98c8b23c354c64788f45a645982fd350a3544c672574468622abd18c3c9118acc51e9324a495d222275139526eebd3a4aea4a3ab862a23c8a8fc454d511e45522753189d39d7df21599287d8683aa147ccb525159599594343abd53757398fd9ec90d5899c22cd4e24ab34e8e13d43d62285448c12234d24af911e11e51398b754cc4eaa113a1cd1222c73222856784e916bd7489b102214ea679cdc2b5)
(k 8 5 13 0x256891154a88e88139a55d2c10bda9873679e48e8ea4b43a9ee2607d494e6756086f0c61aa4f3ddec89a3a4953a44470c75253a9cd66a10898e833acea645482be62618c495f2930a924a851f842a5f6d474ce0e14990cde24a8135437b84f6b3bd87524a9a902cf0858a9f2931f313459132a689be444cfa1edf22f63a89115289ea14247ab5f2454ac942f9929d48a9f28e83abe4fa9d092a644c9ecde23a6fa9b3ce6c912a2f450c748eb3ce617a9d1056487334a25d2102b322a454ea27495679cdc2b5)))
(k 8 5 13 0x1cc4ed0d1b1313e6565348092598a3e664963613149a3c4ed0c4c9531ba0afc5980c73955df363958a714ecf24af91aa47d7e665cc2a54e92925a0ace36c924a4950a287579584cc9637051aa0756a9ccc1508c110539a256a4ac6ac55921253a9cc39a2a1cd6b0d12b399261ce66d50d5508d55a8cebe32449b544052549a2645476c4daa7b24221460c9486c55268f1aa434d549aa612abd1dc4e62a306a69347ccd1b5fd1c708d55393a4545384d99d7a10a6774c34748851c26f59c6c46dc32d5a853c6c46d6675236e126a74880d5c4cb544fc6c384aca9e455c33d8d9bd664547aaf44c8996acf527730498df4122a37ce61a127110919e966f96ad7d9213998a4c3d57a4962a2f50a89c3444df242a2ad514daa8599d4ee554499255ec5424ae95e8929eab34ca161a1328abb5ab331d28081d5ea853dc6d7f2f))
(br 103
(br 155
(k 8 5 12 0x4c42553e2671356860922ad8eba40c639aa454b863a44c59b848aa36244958eba55a6f0cb2ce369c92f28617b439cc8dea0b6bd274ab89b5e88754a5429e861394ed6ca1ab2957a9d63af112a255f24744ceaa386861171d3d913385155698c709258ea8d4e09589ab4519224c6b64c4914ace4589e31d658e124b5b22670cbd66b52725a6a626445522f5ab848ad4f1ac93955e223c55254c26a916590d4d94345c8c7a95156667253a92324673053a2c7391bd413a3ea6c4e9dce63a5171d045a6c54916a78ecfeb613622b0d45c8d1b9788a8e6e924a5a854c9454cb223a6d0ae125e27c9174c4cd2c9)
(k 7 5 10 0x6f53c6d1313a44ca7c8c4750e5994e9d7aad43a636ad97f658e91d31b53b2410f1d57d962544d94f4314f2dd9653bd64648c91c7437a1c378bd2147aa759bc453d6609d56a5a7ac354e14f86acc1c3438a95b29f139ca36a76485bc8c9c81ae9f237aa9de32f))
(br 95
(br 155
(k 8 5 13 0x1e2958d59ca1c9b0a91bd3943a2c9c8754e5118e92b1171d3e91d23a95c15421db534e6627b0873b489decf621d17231da38470cb444e7331bdacc4ae0a246625391e0959cbc443bd6869322a2c43da8693a688ace57a075a4a7288c54548b59c922284bec545353988aa4eb314a85ec74989a4c1749012a60bd4dc942649d4d9d673310a943c75da3b4951da4ac54a9033a24863193f0f71549a145350a24a8534c35c3331ea3845e9733acbc9117a3a8e1349dcf616ae1305660f2d53e50512abd16a4ab843a6e61d31da1a9d271b)
(k 8 5 14 0x3d89cc8dea70b243c448be69a931aa31848bd52626293b4af4202333a89d23cc64cc91b55361094c57b230630e2754eb0c3c54db1c4ed20c64d8f72326a488991c53a47b0c9630c61bc47ca021d5aa25410a99899ede36346e7a670f9319130a0a86b19288b89c5408ad0533137a90170a161a27323226f96a89522ac322a1d46aa65f22651522a5ec350b13788631397a83a89980a15c30d9987aa64c38d9dc7a8b57c8b10ea9d08970af47a97a998a8244750f6774cbd461b850a139242e1a6a1489c5666123232124ca141f90a6d085808899d67eed24689a2a22a4cc4e7ef96a8f513248899325eb151920ce49a153289142f91f22434d3a8c34c87b5e92117a90cd68f3112b618989da3b50a1ed333d89cfde24f54f26210af536b0e36a7))
(k 7 5 9 0x35444e6e9f08f11b4fbd64628e6e990d5428b61aa854d84dc4e6e751331d4d54d8b1354751d2bd89ad4137239b8752f43a97a3a5167705e8f54cc8d0a1aa750ad215323b379ac112992f6c62625e9d4428eaa121a6e26f1))))
(br 107
(br 118
(br 155
(k 8 5 13 0x116284571524339a37471164492a11d3a93f3e50a7350ccc1e4e6459121e4448798aa1425cf29d4989312a1e2f91f25d3a9212ad133d090a5ccb114cafc4b897506620eaa3a245365f6fac93f4be224fc4c51225c56a3d76a6bd17a142d54450a414a0a7af1408630c63e49d3395f99a049792f408b61324337a252e4bc414ae6f4f89f1f44293e2649f32c641b4cb0513a1aa634cafc2745698c9d99502354fa233510df3b3e50af14988ea049f0a14095c204991f93e5f854932751f28550ccce6b316e2dd499a92d0aea39f49da689313af128e51de275a98991122657ebd17a9788878a9c4fc90a250a1d5aabf049bc566ad042b54ea5b86ad35472b88553a867a7b12a448aed06364552d46c29a5a853c89512b631cd5618c952244a8790aa2f569cd2ecf)
(k 8 5 13 0x4b43d84fb5473af88909ed7e66471ed6ea105b27c9da8685af8891fc13285254d6475bbc411240d06ae1cd1b4f873414398f6cf5ea5c44905509415e88913215289509cc2a74144af66aab01ab1199888d04d50da5349d5c1fc93b2d0ebe03ea74a67313a4f686931427b0cea18f7532bafc6a889112597883e4e685237050f94283997cea10a694c5123e42164298a26e6f1238894140ba7d5482eaa43ba551282cd55611b8ca5ca0851513419aaad7a4d44eaf47c8d5276ca2ad1299090a154213d42a62894c9ed7f4707ba696627c5986b1f5260ee994fa752e35414e856a8a7afacc21435a7e36978c89909742a4c4c53a2cd32d55f8318d68510b5f099a6963ad9bc2143ca752624c9d4cafde32f))
(br 124
(k 8 5 12 0x1cc24d0a25cab9cc42d0439cde7a2ac428759ad7ceec91421321026720a6f0f6a1428a10de3aa5d3b379e8ad075488f11168156878a043a9ed3b3d64a9c0de5d5383c4899ea4d0a13d49afd8222c4e4c60693ab24e68684eeae3acf5e293568932043fbc43787f7893555adc0e23f9b93d4bde20ee7155afd2a122934753b051428938e8489d4811ed4e10a48cf5123546a9d49aaac3ad1ceec911206f9795d56075a39f41d66eb49c526bf4ec542b66e26f395584e848a7219c7bc0a766a28a3dcdd0b2f648ab135a0a8e25c4b927159b81de6b2f0e75f0e7374e92f13a39d7c244734987529cdd0ac999842cdc39a5cab137568930939799c4bcfa4bd127b4eb267ecf)
(br 120
(k 8 5 13 0x4c8b4c34893ab24204f68d92564895d366e122c916a690d22448959a167f0509d3b840d049da445386748ad4a08499d68aad3789ea44a0a74348692467a9342864a2c3e8869d09d55c5fa167a936a941179a0cf4a091264a9c5a9aa0a764a446489544a7e7b2b1414489ba76e916e293574fe82103415aa248637cc60a1025ba549d01bd125b4eb244b96e648952a2b8a765e778ec544a844afd0a03d922bf42d34ee1670d4778a9155067a8564864a74c16a8355929d2543249db54754e8894a9de3b01)
(k 8 5 12 0x28b4109db268a5166f1d0972ce5e7723a2d49981468a8556a4c49abe9d0ab13ba2d465f6910a4e9dd9212a59a6b610e65acc45b9221cc8526b1b4f9fc9a931aba4c324b54fda44893e4d45596b31449de0b1511d5e89a89d9f9510773da765ebd9686f558732049aa24a887d9a91d2062aad22a1bc1bcf3154963a9d13349915276be1ec8146d2e62d654566e11c9f84d4bc6c9f8918acde6a85648ab49427cab9ac6c5444ac56624d42455b5112aa483e9229f9ac5637370894b8910e697568972ac734a8950e7370f69742cfe0acf))))
(br 103
(br 155
(br 100
(k 8 5 12 0x1332327310228c541d68a302938a94d5166611c568695154e9713a14f694b8a2d8d27158dc342448e9227b5a840a7c9356acc24c23ad66627c478d89f27477b784d9ec56b2c39c6c3b90d4ddbd2e7d07b978a287324c9d2984895c39b2f171b3e88dd141dd032f59a1425f354c92f0cb4520a6d4493557c1ce8b5126a4081966a990c63ba5cf3155687d0ee6f0f26512f5391d1f3333bc553a4151526a5462b2f1f24b515348498af350ef1597de49689fcb6de59672276650bead0f9999de2b4542ba4488dd4d8814988ece41cd3648b2d5621b23a28869154353d3ba6c4548574a4c9c836d9c5a99449a730d8a9ee5e24c7b247459f8b3c7666f5)
(br 124
(k 8 5 12 0x236738aab42393646d1d39a542143989f74c54318cb3983a9ce36196738ea5c8e9bd2a2548513e254e64656627c733ec548a8b38d84ad8ce66f0ee32c733ea5d5b0522a2566225672132752742a9152f9193985365a553e32ce90b716e9b32d1d8a9f522ab2364ea72275394fc348956591197d8d3e4d40af519acc48ca5eb3568ab0ea32c858dacd22dd1264e89d25cfa0723b9f49510a22a69868e629d02930fa4a89cd451526b0d97a755a0d27d25eb310a0d2545834112e7b2a9dd3e4758f0874b87724cf656cc48c88197acc30547398932762a23acb126531e9f43b893429352a3155683eaa315a3856906730d3a88917c8d9dcb314e21d669308e9bc474de971c9f522b5)
(k 8 5 14 0x9107b65a7c298ca564c612a7326e622449b3eab4989361671b09b3c965ac88dacd5363569bc3d89b4b6661ec9b0e646e8e4b51b29299d9e3acb3e87302ca1e82cb26c8aa0b4726a1cc4dadd2b1d98a5c4fa6647448c559612a1bd9691073b1a7c4553a244b74ac766227c8e95c8d96e1cd1d65a5c27cf24cc543a91b1cd6ea93eaac2442da22811e84e9dc4e4eeb5978b723b3312f4cc5422a79588428a2adce7014cb74889224463ab523a47666971222c5116587b2831597e2cfa1498ea5c889658ece48e84898d962c46f6e8775ad8c0a6758ecce861629ca66ab0991cc65a741eceeb5b1a7e1af502a62b4776895196658e80b27b538a69b4ef1d968971cc8aa3a22a7758a7425c8e9cd629524556156952140f2454e3354a8a942a7c2462a2449f9a89f428a9c545451d8ddfcde1cca74bab60ae9)))
(br 163
(br 85
(k 7 5 11 0x9cc7490ac4454a9ce532dd065809153e9021e44c8e69f2d625e993662a6758d04488993e88122a9b0fa993bb24273356e8454ee530c98ed848a8c9b09f45889d9ac36833308ecce820819cac48e8971cd629f23a2e68e99d631913e9ac152a0c9589392c63b414eba4474a2829152a48aa76820ce35a2a60833a549d196913190128d066a12228d048c89fa0ccd36ed)
(br 75
(k 8 5 12 0x3387d13e653daa6430670ca7b21a747313121e0a17a1dd0ae9648f921c0ce75659da2b5d3051ea0f6bd0eead74b24e60cef90fa4944768b4174b245883e9ec3da6df2dd4e9090a2cd4a73d996f905699c893d47d9a8f95ad04266820fa3aa6c4c8b53e8991d92f4e9dcf6dd86ccca491d113811124291d4ad266a1bb192de506c3351921cd964145a69335a0de4fa4d4569cc39cee1a224a90fb19768bd32c4f88538c14a4905225495387365b25d31b)
(k 7 5 12 0x769d410a9599a0427e1a4e858c75eab504e89d39b2c3e5272fb18429ea10539a148ea75d34522b0d99b24255f24f84e93ef95a84c91b2750af96e8455d33506b4f899a1419e66734ebe5920ce953b4428cb17d7cd266b1b0358f6254e67d13f0d0918aa75f2b504cc34264918d93a857cb74675f2422067226dba21b4122b45103396488726c59cb535a04649ce7e4c5db23)))
(br 151
(k 8 5 13 0x9d22a9cc8ca8848bd453503238a9231234da750ac9115246854eb744d8f56e951192f5a08957494d1921f66a13e64ac5eb41192dd8aaac58885848238476ea153a10add0818ab261a2d4dd0dda2829a7cc9a0c5557332464561a205d224c2062ae95688a9ec4dba53a47427289a0c341ee829d049b261af55aa9c8691b236915a80ea899cb74454e94ce722028aa6299ce5ba950ea9b0994b5093e8790fa634da4556b72ce1ed360f6c90b53da754e0b2d3dd229c9bb3b243a63a6e8af932e96492d16a319dede1d31d374086553b936c909f96dbece9d0ea132c907a9ba9964d9d7d12d8e98ceeab2824b55a126b52ce4db76720ea3929c968ee4dd3c7cade9c9563e539538594dd9d930d9988696a7b1356491d5aa4c8eade3697)
(k 8 5 14 0xcb6ea021ad935f13e3e592812be14e469d0c93d9361d464ba4649da7b0c974a6d3a26c0cb1d3a85b5590116ac940b2c8e2ac9180fb1d0fac939d14f69b25a2a592404c94089c86b4e56b4112292b744e51da0ba4474813e91d4abb5561db2d0889db2d3d8891c4b69f03d9f4ad769934113e3252da2c753acbb3a5c8287b08e91c55921eb390f71d137231f2b508ea2b4574b253a26341404b523b0504ec55d2c98da9c2f52e3b4dd8084bba55a15b051d2262f95ad4d0253c82a9e6b8d8174694a9f4232a93ec048e9d49ca3a20248d0523b1880923413e51da6d9d56b7))))
(br 151
(br 91
(k 8 5 13 0x46cad1d27aa6e3d53386a6c7a8f5968a3bb44fa548e9eb2d8d9ac25d2a0862fa7d0a6a8a89d49bab5b2354a389151dab4d2373776a84748de1f281449474cc968969ad2f1b137a69ea8135562b515227a88c6d328a8a9444d5588b507931a5df2dd06f4a81ae9b4712a48be44c4eb1d448991fc892c6b48225ea9508f1b3b83cb54bd0794a88546d3277bc9ac5690a9b8acd34ad9e94d2153d8d81acde775ec360225c3cbe49b9374da6448aa6454913b9374daf5b223a2448b8d9dc56a6c5e8a920345a68a69329f0c13bc051dbc9ac4884ca7d5a4491d1aa475135b379634dcc44ca6e1aa42d1e9aa176bc45491d7893d4881f4756ea64913f8916c88aa6489112a90889ad527d088b75131b112136794a8898d8bd86bc602ab)
(br 58
(k 8 5 14 0x22aa721a971b2356021b339a3c8c88a72284b14069a193518acdc9e92e25c4f52ec988a72dd21a137a3c3562285b2123aba7a6cc343b99224ce2375329d4b93712a4e94425d3ab5157190996a849a5d3ab314e4d87d4c848b253a1e5395ac362af90998a859942856a91d10a4c62b6320218c9ba3c8d3aed17a3d87b4986acad1d1694c9f33d1baaf939b4cc4be87d3f899244897c9930d2922729922ac9b4864da6b6434bd2b8114f99e96c6349a5c8090a18c364f643b19deae0f6c921a09180c369a26e62bd0f94b9393b84bc057ba690c1327cc34b625664cf636939b8768ed5093a772369726280b7402d8093a772f61a50a168e14776b0c4eb248a9f218d013b4de1ec8b429dc4d87b298f52493a137316a84fd0b477693f4359227448a626f2629b7ccf54ef1)
(br 100
(k 6 5 9 0x3c8652a6bd4893942c543e87b24c509ab4d42ac422abd86a9c6a89d4b8931569d8abe444853cfe2a0774cc5455a4a9d868faf1)
(k 8 5 13 0x132d5159428855ec342c5aa3e478b553a126d50b57cac69a4dc4ebc57a1aaa703ea4daa0f2932653b1516a2c4498c6994ea5c429f26a89d0f949b54bd29a4484b9f5f2998a8bd6cbc6560774ca5c429aaed29a4e89d214ee22a855ec3602590599252888553a758621b570dd4ebe4274c680d7c405ea4c451d6a1ddbb0d7cd35621627d1e2868f1a384762af93ea749889ca74f21f2b13ea55564dd470fe3ecf418d3a97262255b23e4a6cc50d9ebc4224862748586c04448d5ada662147a975115f43f9aaf9868953544a9b2f198ce5326710d5581b30d4b9173d0f6364a7379dd324048689d4cc557a14e4f5260ff4755b548a85f10a9722e7a3646c9f49d0fe853ba648a92e25c1e52f15a99152742af3137b64eebd78855d27150f1167154e81267986c55aa990fe127159baadf291))))
(br 118
(k 7 5 10 0x27b4905e21b2c2f4ae2853da49ec3bccc4e92a0fa9d222957c8a10d55087d7ca74a92c88aa547d559571dcb5c442eb5943893a9843a5ca4aa623831522a523a189d22a959887cd74a950aaceb1d1aa4484cd450a246d5474eb01)
(k 8 5 11 0x12b2444c4549332b3a9412a498a652215149acd93151413e92b9f8b35eb649897a29c934589512aa93aa02166bd6cc74918d9488936482468525d92b1365422b31d374292751393aa4e3b15088aa63a1574164ac44e6462ae3ad9a189712f1105ec54a3aaec72386bd44e5224e89d1e2690d565a45420fa750ea974e4a28a15590d339459c9454bcac57ce61dc4aa5e374758850aac55cd41d43aa5cf22cca21d43ace5334518b8282466a755083c50e910eb3998a55b232c13a553bc6c3187b07bb4cf4b32b07b3b8ab2ba44a6878a744ac7446556912b88726a55ea659474474ab2ba4527792a224ea616acb1177f918a709da0b244e953498934494553caeae13a4cda41d68e778dc343071dab89d2b8a989d8ed5d1b49ace2af9))))))))))))
(br 120
(br 133
(br 106
(br 89
(br 135
(k 7 5 12 0x439fe990879b88f808874663aed17a2f51f938ed27a3d5091f14b014383bc7c52c04768a9829015ed1c5e8a556e3280c5d1e7f065c5559938389ec818e8b8af52923a2064e4feb671084a04cecb8f93d0434ca1224f3dad9c48486793b2e564ac9588dd65324ae6aff22e95c260206f93c543cc741468da66b24066a0df278a87b2f45551ee98e8f480bb66e1f48aa648e8bf74a0450881659fe629d)
(br 147
(k 7 5 11 0x17aa3146870a395a140aacae1213195d35f2815a84c9f43d51d3c91d0af91e56635093d14f2b7ca05469d0ad9489baf66a29d2b27256d265a324379f67a909134dc47502a70ad8fc6c1ac693e50a3e45ea9d134099d6a9316a30d3a10a37d6c4993a2d453a74df1faf92d26c3c82c98df29d5f854a9ef52b654c7c47ccebf8e93d1529b0ce19c33d263e82a4d927f)
(br 171
(k 8 5 13 0x1012d6e71d0d227b5f898a68cd1b80856c4d43214dc1015196a7b1134b6e281318795e89ac04f52031d08195ad6a229ac9cb4809364cc8c296272127e40612264a7898f5a8ca4922d52110f1d14694ab542e709d8e8c94b5ea25a39e729d89884ce602256b511da18819587d2b69e6f0c97a939808cea22028722699202265ea1be267719256d3c9244c53cac95a26ad50c5c568a1574274f2bd17b297a86f0bd5384e9be02f59a84909da4ab424b24274de1524e9bc275473933838a959309151bb8c989852933393254ef59683e4de4e5ea671daad1322431334842aa4fec99e86f16a227394ec5c54856903555a87991d442744ece44ec5d02439291daa356a863b1f)
(k 8 5 12 0x11d11d23af526f014e894c04508814ec754e4a56a4750190b9c518ee4f4e2808378612756b319b890cc437c243d53b0112196b2428cb5a3c754f1f0fe8c87f478c926b0184894c0496929809fdea29f354e4528a50f29d3b95b53c53a3d46273195ad4414f195a91f29d46a18ec5c5288f768569bcc9152794991d152ed4e89d0ed43c744eab54221c8488ea570940a7447cce16464a1423b4b8f99e7a2f45ea04872a23930a4d6a1432114e6f1424057e0a13d8b52860a23d7abfa38274766f53c7c80880a94a130c5cff3f10a5f9430d6274ff5f0b5a19bd4e13296d7c6493980afc53c9926250e735f37a9e3e42428eab1d13331286274fef5287018b8bd2149d056985268ead66f1b))))
(br 81
(br 83
(k 7 5 11 0x214811028b10a3bd0223ebd0373189523a0485248809a45e96a56cca8145c8c37ab6428cb8d891a1456b242b5234a8fe42af64e5f10945824a64853292b3d49d2d8991d29d1320cd231853b1f64931164959198e8e726d1b98c5c47612a584dcdd1b98c7d6a7b23651d576184ecdd098f82cada43cb4b51025aa843f83fcf5022753d568ad5ac7e4ef9)
(k 8 5 14 0x12a9d064a94ed91d0c2d44cb24f9a5a1e7692d1924126e87cc418d92a512af94ed6c528a58e9438d9372f89945c80917262bd879dc3b91d73d0cfe286c3262a112b51c48ccf371e8fe3a4f95a9f49526ea18f22b70f4756a774ebbc43e6243e3e294939b87392228ebd2761f3121e166471d25252e2e21e91c05922ae87b05235ec7c1013bb254a49cdeb62af2322c22f0164a94849170933ca563ac1a195717d37142425f248ec62026312b0910f1f87a76568f182047c75823be2b1708fc75821df1d8ad5c23ac13e63f273f877aa31512b8b894d6d318f85ec7e02778792866e7b08193be53a9b262938f91bc4c9f21313ea662b0f3f95711f0f02cc3c774cc553acb))
(br 73
(br 147
(k 7 5 10 0x5293910aa574a9c98833a94bf7485fa9587370e23e4c11f8c1182b524252a9ccf2b14e0de9b14aa73385fa94c18dc7c3265e16a16af92d99e3e17ca57489e82b4be759089bbe56a17c950fe2d4ea9bbf99c238c15a8edb4cbe6313)
(br 158
(k 8 5 12 0x9f9579bbbc17c9b919539eddebd2ae4747d4781ae3b578fb04035a563b1f609bc3a95fa383ec85ce39c47ce482c742d8318fc4c52ca78f87d0a9909d5cf313d91323a899ce2a4c40913acfe271f7cb241d47ca554e52c4e656a5d7c1c4c1a1cfdce11f010fa759b8950bebd1828708e9d68e50e7e50d478db9cfe10a1f476cc4ea99276422f53721c538bd4dcf60ba597cce522bf03ab9d37122bf3e83ab9c3acdd361293ab9c1d5ce6b23e165ce0ea8ed2e6e9b20a3a8854da9cf60879fc4c8e91f3e9ac9ba6d82b5)
(br 48
(k 8 5 12 0x2faf45ea9c4e6ae2f4875f82db0490afd1e21c23a595a9ed4eff119ada263d43aa9c44d6b4d2945f9294651ec1a18609d4968f59cd7c296723a88f0a553ad63b5708e9ed4f3f958951dac117e1ed4eb598b9c17b1dab8f99ca363a48f0f98987514a2d5f24795d5e8e21c1d6b6e70b68f9f8a3afc474ad538c9739ec6488e922a794a96860f6590ea2f54e2f43f17a7ba3afc4a8a55ab9e62ef14a17b393591e2fc609313057f050989ae0a4744ac1460af48e67a38670d623ceac10ce47be50e05b5691d5a9ec0e2c92b51d9490ea5262f953c7c7a8479f4f580a562b4539d495be48e8a54754e49ab838afc7c8ca2b43a95a392fce5222af15294a8ab44acfabf0593da9d6b37)
(k 8 5 13 0x5e90ebf29c8a94eef06b0ea8f22a714e93176b9c4557b2f08f948c98a898ca480c66961315eafe373711f5f8489ac3d96c568ad3dbfc7c8c94c642488f917b1b5ac7d4e226a524260d0c51d7e4b45f77c6dce0f6911363dd5e6e12aa3cac44cff52ce43beae0e2c9528716085b212569ea77c6cd617e870ff5a9ec9ca56c12cd0c7fa6e274ad5288b325098aba416aad53860af68e0f6a70bd53afdde22a90cb49cbb45aab5ce3248cce43d97e0b53a99d374b9bcc48288dafd224b65614b2d64890b24b556c7c1353))))
(br 137
(br 147
(k 8 5 13 0x103310b57ca744e93d14952a632d0529fe5aa723e9d9c99c2de422756a2429914d989579ea8432cfe953984cc84b54585aa74990b54867aa12424f47cd356b319580fe9d98d34608f5509215a6633d9c9d44c498ad536485154c92d5391527af94eb242662a50877325f20faf914ea524891a6c5ba2c548a5ac932ed9092f26c4bd4e8b22a4c52fa6be56aad17e32d3217e9b26e771365f97494b2e6226ccb7481567a752845688b25a9ece4fe17b4d1524c92903f5fbacf4ea265db311963f8bd2b4648ed4f6d25d32e6232dd3152f856cc5153b40fa56ca54258d3907d3fad6634d23e1dc50a6d0a768a135cf5f214277115535d21dc428ff2f5098c969da3a56e8b2464e4b60ef2f5094d5a9ad4a91)
(br 159
(br 158
(k 7 5 11 0x17c7f1375f89bbe596870de5b85ba422a4ce751fc869b16a6591f1df5fab881246a15b9cc9187fa9e5e2629b5ba2c5b8bf23a7f2649d8f8ef4c4244bf1f569372dd3603d2bc7c8f97e9926e9b122ed04d9d5927ca74fa06f8e934a397f31132a3c7c4c885248999089b5a9643785b22cb21be622657b8f88d4e3b40752cad54eff16e4c82ca9d7e28ebf136732bc7d427b)
(k 8 5 14 0x9b22c5a8c9b2921136b58a9ec25abf9c8a3afe3a7f11f339f20b67b50a745f88e0f6a723a872d891d5cc14863e29b1d29b2150822e8ebf10e9ca3b37989d49084a8514dce44a9de5b1524cc842f447cf71d4c6ba5344c9f45ba6f318aa44ea0e65b9366f116bf3f8cb3bc39d1c4d89b5fcdd3a1027b0e28b02da64f607e7b458cc2f51548845afc5b8e9fc254a21bc379ed4e47d317c88750a744e45093a609799cc76ae4e4286731d2ba829398ecc52223e5fa764275a98264eb4d052c869a9d26246602edb48d42f9173f8a704a9d4917cb2d0e28465a7448c6f8e9da953986716a3b4b21d50aa10b521d962d45b1c54e9d1370fa43c7d9620a5ea2e332f85e8c93e9d57e913d8bf4bc256022fd23372dc52a5e10b213d89695ac9242bd19a9d1661))
(br 171
(k 8 5 12 0x52a0b432864ac304ea97de45bba69a1ce3bca43e8e71227d3acae931522a28f1553439a92e795c844acad50864d0c488779ad52b729aa1a9850a749bc742493aad22a24b24ef2d19614e8f9ed7a528379ce2451f5ec8c47d2a4db063a03da9dce16ea49de3f2311f33b065a16e7b3048ea943ba12e913a2d4c18e91714b1d275222452f568f54851d3aa869b3908e9fd4239c73a8642286196993e9d454ade2a2544e52a11d3ace5426b12b50a6d821320facb48cbc0d75d8fce5f33d)
(k 8 5 11 0x39c95931739fe4c68e0a745d1cb797ad4a1949739fe07b73cc68e13145d1c4dade5e9122e4bc42ca4989d497a745392f94cf4458e745cde4dc756a294bd0ffad8e94c65f4d2520eea14e9311367b3ac747c92f5b87b09977c8e8f3d48ce473a2e4f65f2d28e2d496a968653d6e5343d82857e7b9ed1dfe17a7b27a8a89ea6c2cd1e627517a29a7d07ba6a84b72f4eb19262a789b5bbb5ce1f476a445f94da1cc42468e1cf4da1a962f21))))
(br 97
(br 83
(k 6 5 9 0x871f22154a6b0ad7c96c9795a2f8e2438770be6f22e529ad0b210bd4c88d97e2a4c49d7c84ed6c4793ac90e276c041c53b1d529fc768ef3582d98efa0ed35a15420b729263230633786735cadf291)
(k 8 5 13 0x21e6088b529220be4f4fa17cee9908e5b9213b8c143a843e87706b2dcf5f2913a852c5c0f27d8799c7ca1d3a294a599c1354f6af0f358a591c6096e867d3fbbc15b1e9fd321fc7d262990e90ecba918a843c3c0fe7d3aa643fa744c56b77a45f23b48a86b236774c89156d010929fd0c9c8749c4971b8ba4e7f52afc4dd0e02f91522b2f3e96cee750ee1ad0a9688aa367749cfa7f4c835947099a39fc870e72b3ec553a1d47d1d27704396e7a2632d2527d3fa56f948b2c232ef5696e1e44aceaa12f89d2b54a2dc4e9d43aa2c3c9165f2563497ea51b8ad274ed14b1ac7577be5222875f1175fcfc3e57e22f433060204b19eb74745ddf4b3f8a51db0113a474998cb2c8c9239e9198e84c97b47142284b2a59d48ba7662ef22e4f46bab8a8c5c7c8bd34d5ce72b23a768c62745e93a4ba587545cde1e8f))
(br 145
(br 83
(k 7 5 12 0x49c2894f7a8295222a96e3e51c8fb18bd939aca5a6ca18a59489fd0d6a49d7a8b1ea56e5212450e423d6ae555e96a27f217785ed2c4c96c42ad63e7b07a88f309eeae2622f51f631234ba796346c48bd4a591d1163dcf6374f778478f62d4ee5b52e3e13a912864e63)
(br 78
(k 7 5 10 0x3bc77a449387cbbd222ae7d23e7723a80a3e1f5b1332f09b0ea1397398e1e8f288770f35b3daf48e8849c68e39dde134849c450eb6ef3b8713bc19238c7cf67d4dad44c8751328f288476af1f1de3b931adc3cf6cb)
(k 8 5 13 0x3ca450f39c90a1eb708f4bd7a4be9a32c0ee95264923daf5ea17a8f47e3b571328095749d96ed050ce4f62556e1231d0f594d4eae131aea643486b5ea544f4ed7c9012f4848a14c6bb1d3b4f6913b84c873a64fa4acf44cd3456cf6f50aeaf52a1ec5b9529c90d231d7785f1271e9f47aa1432a54359da1ac3319257532633ea4416c5aadc879dd2243d327b659050fb4d12aa6c744746a272f54763e7b17a0b7b1b9e6293c8432cbe1cf4b3d8324f6e747c663bc93cf45ba84869125e738ef1cce7a594d84a4e1441463e7b8ead53639c4cbbc5ec745b865a84aa82a124e53f272ef8ec3c5093d6484e6ba3e6ae9f8f951e971f192e719a451e75)))
(br 57
(k 8 5 11 0x4043a919275173dc843aad48d94a43c74ad44c61e4c56aa511b98be53a4645acf47cce423c5bd2eb6358b72d537313abbc3788e96f3f13b3516e09974a762a7ccf45868e9389949d3b3187b2c60843d2a670ef2550e13d98c3e4ecb22e4045ec843dad5ce9b17a0c9b0cc61e8f3a86591747c3c438a16586f4d91f711964787397a8f24ecb87833996815a8f4954ecac9382d45a9d4df271312d62ae7959492be8799c33a1c43d42b713213ab57c88ead54a7705a9bcce262755ba6e3e0a5ab90f1d0989f532c90f6475316483e97a1fa04875aa7426d6a8a85bca5ea26d158e851d3a2dd36b5989d5de23b8712a205214e8ee0e99ed5d0eff12babc7c8ac9d9753)
(k 7 5 11 0x242bd4ac65a4429dce3b67214ee795cc42565625602c113a3b60226e7d64a94779fe14e754265614f174dd931508dddd4e46dde53c95ad5ce23646ddea72569c91b7794f3be4226d6ae7988ef11d7787f2d4917fa9e2a2562ae8f8eb9d833d1964a445e3b195a8911225ad2c26ebe5fd8e62474c923a1a5935111d779d62a14994b24b516aa6df4908486531d5aa854a77))))))))
(br 86
(br 138
(br 152
(k 7 5 12 0x20b270d929e8e1b337a5a7e2d4d90d9a5a9410eb54a94f05939554ad3714a5ad44b78bba48e8d910eb5a582d5722d54e751469b0a33b9bc325f73f8bd0c29c6f8b90d2aad9474aed066e49d971b22e32e5214f17b99434ac3662727af9552bb419b876a1b37a5cbc4ca0a26419532b311e5191d5992a9d748cb28e5f0f)
(br 137
(k 7 5 10 0x50c91d1c8692b74b9ca1bfc3a56f2f14e4766e3a474a9dde3bce95bcfc65929525d2292e90fb5bbb6420ce214cb3ab04a8992e913fa8a7b2f5a8b73a4506c32f6cc9c738a9071498e497afe99b087d10ac911d94992815a8938b69332c614ee4f61b2f7c84dc352110d17a9b488a94cb656e1dc26e774cb2c908b8d466e4767afb05b6593d97c349492977d0ceb57)
(k 8 5 13 0x1213245a851d4494c3d67370d928cbe1461473d7c8a53e47ccb6472f5384f52d91a64c96593d0a72cd234d05cbe4a5518755ad466f0d01f459cde9af95a8ea2950f132829465f19282a6dd23241f4eb0565cac4dd8624c288ea94ad49b8b5498933ad5d824a422cb79bd35d22dcc916e87a64a68993e9d596fb0b59782469a994a5964fc43d872f9b85eb64b52525a9d6863652106128630cee7d2868b32ca5de075a6a533710e27a75938949ce6ecb253437dbfc23d2a11e950952daa67a22d230752a48695a1845a4c48a94256aa102b337ca448a433d16f437481dacb93d04918e91932193cf45e9fe28c4aad62f4312a2e45bd05da2d52624c61c3c3056b293acddf628cd91822554e55c39c5c7dc9d463256b510cb4a96160a420b6b95a9436c9d6571d)))
(br 130
(k 8 5 13 0x4fe574114343e464fc60c6c7c983578fcf521242a5875219374ac958a39ba162e1673727aef13d3acae1e32c505832b157949211f28753bbc60c5e9ec325a244b59f85acfc5ac7e462456612b152a78fc8cb54a82a6a31f11e4dd2b8b8a8d5c4aad63e9323e2e50f478b932d6a7560c74a6817371a4c8c16d26c1ab80b996c8e3e6b08160a6c25b1f358e95396c2b31d4f68674a445468214f4314ec99ead67f130ed898c327b4f09335c7e36255d21721d56a24c6f0deb543e3e6b11f518b549a6d822d49ec345c90f2d4eac16582456ae913748c6d672721e2d5d2146a5a185c9d2b5116611d2810b95a9d58250c99296b923e938f5db31)
(br 142
(br 82
(k 8 5 11 0x23d1350460ba449893a4eae8bb2443ce93243a9ddf625649ba43265a4ad0dde1427724c50a1d6617cfb122e912749b26c2432ae5187528d260ee9124e93272284938bc641562eed599392ae4888b93a2e93143948c3186559c9d5f61c48b9293ad5c9153d2c44c609222b72993a4c48b65d22bac9246d9091b651629d232dcfc304b61dd224dd1723c8bacdb23649bc5d474ba188f1da6b0ed5b9ccae992931da3a5825b0edae9670f11e2cd42d90678796e2d9429108f24a1e23cd996a8e731f)
(k 8 5 15 0x3a474c64ed2524e89bba51b9890f116939f9ec126bdad8a1b66320cb43b65dab311e43c4e53f6c8bd87d6e624e453d2c8993f1df23a1b6447996126d9126a9ae8934e9420e68f3cd6c7f9438b88bd0e9687c64f614240c8c938b923bec2850ecb23c7d99647c3d8246c87b2c46ccb1175c88765d8ce60a22da74bd499eeaa752364b44085c9250ecb0ea0eb1f3c972bd16e1d57a8d97e4624e23e814781f68fba4b681aba4c0c6cb1f627e5b8f9ac31a3eae0792a63e5bae9d5829508b96d8223ec1948c12cca78c94323f570ceb345d922af394f440d6c8b9177da5614e8b0671854e0e6594da4eb627e4fe2f4327e26ca7a589312624ec6338e69b8bd36327b12609fd5e3f132ae459272af1f49ae4d665b04eab5))
(br 118
(k 8 5 10 0x4fe32465f2752327ca542463214b191398cacc29642fb87b0c1972f366320999ecfc7dc5e431302dcde91428c1091aaa96722f47da3e24db223f39226b74ca9643271391228dacca58d67dae452d46a711b49ce63ed2675aa8a322f2122644dce29a4e71afb9390c25f277d8c353d2c1662da4672272d928ca7aa8b729c51d5453c6c9b8933667f39aec7d4a27e8b91716f5d97a365f1b25ba9448a3646d965bbe52b31)
(k 8 5 12 0xb322f212442e4c22f982950c94285bc84308b68fb667e3242dd4449885538a71950e490d6b7aba946c851a371f29c594ca8cb654a45c6ccfc5c91b6cd052b311f659946294a36485f3ecb625608e638fa943ca46a3538b325e9523e44cfa4bcbe44ea247d6ea56cc9c024cbed95e99327598749f43d9e42ce4e4889d0915964f4d2848af94285921455ca793831a5f4d4ea044e63e1f3399391f1f327ad87d49ee28bb256a0a797c8412691cbe4f31196365715e9214c5927b236898b93643ba5e5cad64ef93a87516e29ca5c64b6509471729652c759b94b53cc49091725ae71f2c105bc065b2fabc4c4be5aa881f65ac93092f1422665f213a81d53222d9244cb72f53c9d4b0d)))))
(br 118
(br 101
(k 8 5 12 0x30d0ed910a29c1ee273f3a87f4048a9d44c9220918ac4ceb4d5bcbc608c1193a4c8c4c94942c0450c862612a5998287043c8d2a09d35c8ceb398e82da5442942b312a599cc574958e85d63a95898b712b13399d45b89ec84aba032d898954e662999f82ccb74deab318dc7c4e92a30491982246959ca1e3a455230be32a8c1acca990c39aa0a4da849d1321547dadd12951234d88a91d46854f89916e2550e891024c8a14297d2223a89132c127a8683499e2a9c93923a891134fc56ae5b065608a9afcabbee2a7f0a12644e94646132554489f25439a62998ab6453499919124dc4ccd40ee439b96c10d33318aa44eb27)
(br 96
(k 8 5 13 0x44c528b92963e59a7c47cd61f46330d1e47e270124e478b091e755cc7447e0a5283acf6021d44ca96720ea9303ecb5ce13d829d44b6031314a4e4eb1d8f9ac24d152963a8fab96c1f698d24759c8872e53e093beceab98e861d3c50cea52c7602029693014763f2d25a4065e40480cb50a3ec8ed0e3f3f17e1ac9b4fc9e267f2022631723b1f52823e8f2654b013ea8c518b36189bc54528eb1d7d83ecd482c9c5c94a2e48f3ac763f0f)
(br 91
(k 8 5 12 0x98c5c9cc04a684c4eb4d9b8449d63f531312f672476862948917b5b8788fa1498915a18f92250f8fa55360bf170859c9392fc9d5d0f2117134ca9109945cbe8952848d0c8bce52b317da8c7ca9a1ac50d12a13a8449573a828a264f4d5287cc3c2f9d44061e43d0aa547b0c96848512754067e4c4a7b9ec626d0112a256021ed22bd07f4f896d5e024587ca2a914da665e4dc4c5123f8a13d8429172735b9c2264e8a890d650a24289112a152a7c2a50a4492d27f2152c048a92d50a7e4b46f49cee214754da469b13)
(k 8 5 12 0x29c8b94e93a02931156ca031324617c5b4887dc8e4e45c96d5c16cee9189af4244f614e9149d264c47dc9c98a4e639184fa544f9231589ae452a3a29531a188cad298d0e9e53c475671923afb8793129652e32b3262194955cbec8ea63438b8ada9c26c4fa5572fb938a54c424c98a652ab910f9394b24662bd8f8a721efb23e0952f9e523311277d94ec309f45d3a4b4ca48c96c9d314a9438aae65ea317213598ae5ce2ab3923a07b7398e8622f4349ae4c39b9432622448eb9e86930f645646195469d1559893993af4c3538990a728e733112626a51c9df2099499475598ae63e4dc9b9bc4dcbe50a45011378cc3c82827d32285233798c7d671b))))
(br 94
(br 91
(k 8 5 13 0x47c9b08b3b8812d536d912a294958e92f46c4d91f3f11f32a3603d28a04552151f57809ac2d90121f1f4591f22c979de5b489010d71f4c9433ec47cd6995c87525efb0d24bcef2d91d5a9ad2a286a0a048511d131a49de3d87ceab54d90c4e51b8f848e026b26ea688e9a4ca75478d920a7791f0f06b9187f7ac05323d440b6484902752d5367321e2331d2b7311234b2624e63b236c83ca441e5231d1318aae5de7d8812d536a309b254b1d0c438c1484d94c8871fd2a6580893a2ca1a9a5aa6c3fa54ea58c86c5c8b10d45cf69b1fc3d9e52313)
(br 96
(k 8 5 15 0x8f3bc23d4a2550d98d4412b31167273f884a543fa95465f0b5095828779f4959ad5e1216afb938479ce9fcc426e7d4c9154d52a2cd4609359d1d6b27a88939fc7d89912a7993a8cbe1274dad484a9b152129389b6795716d3749cd4b32b11e8489b24e0a0932da3d4a24c464b27d1092ca6d6a1e49b27a8f1414f4ff45d2749bec24d465f1238c823a4d193cd445a89b0e751a3cfe4b4ac744a94344cfe33c43a54a308b52851a6b094a9fcca0d6692ae991fe1ac3599d4a7d0c222cfe23c3ee3a4d51d8ba4c55cd6872489a9f532952dc042649a93598a549592b8aa3c3ea6d462568f6188f0d23ea6d6626d9f0f08ead4d61138e9ad0e11d5abec93889c9cd64949929424426ae6b0fb18d2935c740d71f4663a794a9291de95c243cc7439943a58f2739fc3196961c3d1e75)
(br 116
(br 135
(k 7 5 9 0xcf19e4dc4acfea359c9c77830da65604d11e5f2aa0479598a32929b10e9567cc42b6b3519b217e634e87d0fe1667f38a1c3f87f38a7459917948b31de776c91f4ea3d4a11ea527414b33bece651b3d2b1d)
(br 142
(k 7 5 10 0x4fc4d88e7db3c17f5b19ce21f45f9c50e0fb438b7294a9610a38fce4147178fca4d947a94a591f9483ea8db227228c67949c5260ca9327a8f13619526d94084c52633cd21fc679e496a34a97c29cf629c29e866952830937a1a8d2a4f494a95928b)
(k 8 5 12 0x17103bca48fc9d4a19f190f34384cd4948f225271126a7408a1ca4cf4a8870779499e7119e951e6a2204a34dc9bca4a5c7cbef505b39c59cfdea4d4cf848a326c59a4c7d99e959382d652f516a4f535abc26fa0bf93c246784dc8f3552c3423ccf389413cbd6a20734cb0c73d8c265662cc5b4981e8e6990f29ca5547272f93f0817aacc42936cf10a9f8519c59e264710f2f559d44265ea4fca34297cb32b05a9c54a0be2aa056628c3d0fa8b0fe99678408a73ca8d2f0f24089b1664d0815997eb609a81539fe62256f50b59ec9c117397ab3c44e829ca961a11f3f88516a1fd0ab393cf41667f9f93f26e8b14e4dc9d9f2909b102a75191f13d59cfc2cd4f273fcc60a1c49487f9f916991160f532485513c84c9fc5aa4cfb311464d8a55392b136b33f8ad871a8a94428bf4acfeb349c9e6ac9)))
(br 141
(br 89
(k 7 5 11 0xc94046493980c5c80894c5ca3bfcd9479321e48b8b58487793d2c24f3da490945e02bf48893053ca59223ef580a3c7f9094643fbd69280a46fa490f5af90a49c6ccdd7e1277aa8cf217e8f8e90945d378090110184a4c8aa64424f528d4e51ca714eff2522ea03173fa3d935126e8f90982a3b0f)
(k 8 5 12 0x52a566eef0713d87b498cf4aa9c849014c452d45de0653d91f45a043fa7422e464759e9553d0c49d0d24ecfaf92929e39b3cee1ec3586b38a941c54ac35f8b5139a194352c252d0b535c55de2d41ec38a9526750a549c054e8509d5299e24e67a635f3582e62e3707f2029352b0d7e0fef50c9988c952d450f778771867f0c35294616e0228c82c7d3116d935153a643a9de286204859e916a721e9d0e690a1e75918ef0f58693598b9c7307f7a89d0b6a7649171df518e89d3aa4c26b431e4ea43c1eb4348b9d2f4e8ef53c8cf614b8b94f4f17e4984b12a5b5185fd1dfe1b213a71a8a8dcf431b24761e07348e3a752128ec3cca18c359cc499fd92ef07528e53b26d243d4628d271f21a4349cd345761e2472f64cd6622644c8c99acbdea364958ecdd4a8f))
(br 151
(br 76
(k 8 5 14 0x2a8cf9ece44e59e29d3d91c049f8cfb1ca49abfc2961a325f7271921fd4a0fea70913d672773dc4c8992348aba2474b263278693130c86923a5a7f01202d99a8fb24624ed99fc4e5a2fc3bc4c4dd4686a26c927f2b8a8c317e4562e91095c562ea30619fc8ab657e1fd1f539394fe2f311b245e7f131465f8d9325f62462727c997c7f8918a564c4e5a226c98ad441fcee17e7a94a774883fc9c3f99e7764a2c67a5626ea549c7d8fbb298691cc66b0f)
(k 7 5 10 0x19c408faa522e4c64e49db25f1924e464cb61242547366469895143c86a02d97d9dc389238a8879158b9fc3e92b8aa4cbe0cc80a5a4b5023d1b2499098796ca387f98b254a8f0fe9b8e203bd2cfe817a9152028aa050a36495a6f150fa38a6e7b5aa6c4d6124c6c61ec40b3c25b238fc242069a86cc43d85b48e124c6c72b3393710a40b3c4d54332c8e022744c56a8a8cf7aa0592a7))
(k 8 5 12 0x3d44d91d8bc34848f516a9b8f84763e9b1de8f28877a3f1d6c8ef26a3be3b4305f4a86717dea0be8f8ec7d4f2328e1231d6c89549d0d0bef5af86c88e9c4ff4323a8690995c5c8e8be408426974764c7c9589d8ec3d1ea52127a885085869e41e4712563f5d0677aa054ecf0b54d9ce23b43a5a1e1e42451ea52d63207740ad47916a5391e29496c7cee29cc932a2c32922132f53c97c5293726c8f33c3eb613754ccf270f24c9232d077288f31d4acc41437adc42d4918f4989e6a35b738f5263372128ed1e3e21a294b58cc74808a58cc262e1b33523e5292b9ac242065252d518fbd47a87991c76ae19d1f39c439024ae2e214428f5a4a05923d484a14f351079489234297e4e55d2712b4e9198bd3c5288f274ce47d5b14acf8cc761eb3))))))
(br 82
(br 142
(br 91
(k 8 5 13 0x9ca2c749cc4dc2dd2e86a3071878405121952b571574ac16466b0876c94d30cea28d2a45d4d0a3878c39bba46c98621d47431461ce7f1f448459744269a895a94d0d9a69ec3bb0c3a92121f174483ad350e7350bbc439163bc4dceb27a6877ca40b71705b8baae753ba443f87750a258621cb5272a690e3bd6a8951bec39e8e244b58b8ef0ee9f1ce439174a9aeae22c8bc84748a18bd5ec213ea122f390f691cfe3f131124d4404eb233984b43c7da9e87d849b94f2026b7dcd48b83b92d356c9191de913aa85868f)
(br 96
(k 7 5 13 0x161ab9397390f226185014a42550143b3c8a0ce5b49d5d278f9acab8ea49d161573acdd174a8cf1d51750bec0755ac4d0e1f68d9d4b549afc73849a541ce7f289f44260a35ab8c38783acdc6195749c5df650c3891b8096d468f)
(br 116
(k 8 5 15 0x1f409f3e91cfec30e61ccd243d133facc44917599dc39c52df667924fe244254d6a143937458c31434b0fe4e916c93bd0c49937598bf77c6c48893649372729bace1e0936484b44d74ab85f9352393a187aa134f0fe49d0c4acde367115794844a9d9e12745df63eddec312243afc7d94e24c3eca5924a453a24875fdf49224e9316677a4477c8459b64be1cc232717d8449ceb621e6eb38799c49844aa5098790f22e3d5089f9de4de1f0564856e421c61e296fb3facc935f9ec09182b9c9bc3d664dd861de9bb0c274e2b33b93723f291668713a274a597d6652cab89bd2c77d5d1335618a5974c949c5df68f0892f8fb9384dd1248c55de2d88fcdd17252087d6c7a7f8b8e28f26e30e2e47e867764853e629b89d38c3c6c8d94897d66a3)
(k 6 5 8 0x30c9190d2566f050ff53ca44058640537599dc202c98b9de1c48bd0c8bcdd6645cb522e56d928f10fad88cc3ce21b2912facc49e524dd0e2625f4dc958bbee72a3))))
(br 134
(br 147
(k 8 5 11 0xbf2fcd41fc3596e6b510992397ec114e5f853ad63625e73c4d6e7519e4dc67ace361663ac6d2f7c84dd671b0aa30d42b74494b25f210ee2254b0d33759cd5d29f112284bf4dc16cbfb091335748accdc5fa5b1f12d8f9fe3630cbf24656d86a725a45485a6c4e5e9111224d321265f845955f64b626999785851245cd5d2c90851cd6633d6e39c224be16ea2670b38fc6c29a5f7395725a8b30df6b73f8c317e9685aa4448afd0b13978bf17eb5608f94dc5f09d245f67716a21c3310efb3facd4739)
(br 171
(k 7 5 13 0x4ad6653ba419d6a4c8d6b71222256e4ad6a0d6e9648c90ee4f992a33888bacd4e7f13214e3da6592272b74dd472f12d24939043a249f566731f2b227e828514d95a2eb307d24b25d22726b60853522b50d2751cc97847e5e8927c759c855809ad6f13)
(k 8 5 12 0x2571374b9c23d0160935202c19cc5c4c921808cf039488859099e99539134552d22a1dce9489155aafe2f2f0b708f48a862e2dc4e947370554c942fb26ebf048a866ea797829d0123280ce66b170a74c96e0ee5ba441dd22a18bcbe9e11253a3ee91223aadc193434b62e059d1eb3398f9fc4e4ea133414e52214e48a64a3c8d932f7a81cd6ee70914c94e22445586755bcbe634b1267385fb9c50d4f2626948c5eda45e0222f3116697c7c919171173fb2566264989eb1761d3d4e0c3979d49f404648937aad448d1e32566a324629c770ed8625a42d65313494d565158ca466f1b)))
(br 150
(k 8 5 12 0x5f0a32fd34f911b1f647adc4796c4c636bf2e91b226b72269596e46910ef8d8f9608650fbaaca56e9f25ec9053b264e44c4a9df470ef015b847a8c28f09bc9f35711f35a3650a7d0160c147383b9312face4e1fc3ba6ec98f844d22bf1279491f0ba912f87f45b2423d92a397862d873747c950a9b25de146e7a18ef29cbf14eb38f9fe362643f8fb51a544e54607f7dce4b61dccf11f3b87767ce47a0f65f23cba911f63ee3e1f6772e877a85b29f1222d8994a89116c950e647e468f1ec056ef5)
(br 78
(k 7 5 10 0xcf16a634044791f167273189f23e5e4e5351274fca6360fe711672b1669f74d4448d4e1fca70fe49afe36751ea89913a6838a3d4652c8bd0c94bbe362272f4a467a26c906b93a522d53e1133b91e5d22e93a268964d4431a5293c3dd315)
(br 62
(k 8 5 12 0x22e9bc0484927a68c32f89336493ca444e4ec34f8891de6b262772fe1e49c23cd244d122256b3119e49cff2957592e90895a884ad53e1de9f22f018d8852fc4253eb59790913e24d9289ba49b9922fc59a7c16ce2c99ac6ebaf5089112475a8bf23cb628c5199e45d3f0e651c9e9ae925258e9b2f2f85b7c8ab9579a83fa669ac117e4de366083fafc9bc6c2652b93b069b473a828ddf1b0ef518939a48b5aba53e3bcfb07f415461539bca64ee90a398cbe1f15)
(k 8 5 12 0x2272f46c77d54908ca77a3c9b91b17f098c845c9c61addf62dc6b16e1cf2774d1e269107da8c93a6ee928874c4c1ae4efb5b9553a4187275bbec7d9d3133b82fc9d1b59a7c306ae308891fd513064f2b24649c1ed132b749153bc49d66a19de4c627471139f91393cacfe132751324fc31c9e56bf60c1412244cddd218737112364eaef5b8890e2b51161ed12244891eba43ee4e489139c8a4a4e891b27788535ca47ab7ad85bc9c5f22e13ea32456e16e5f50bec19cc3132a39c8b5899dc364ea30d6e8f0e25aafe5e0b35f97c5b9de9f1434fe5e3bcb30eabf9a92798d1c338be067518a359c9df63a5291671b5f90989ce442a722167e1f6b393cacfef5))))))
(br 90
(br 142
(br 96
(k 7 5 10 0x13d43895cf612185724acacc7ca295224458fe14689adc93226868b51228c65a1c0bf5cd462e933e9a44f89f2564ae12952e81beaf2b12a43d6662596a34489faae2248b9f4b71323e5f9177d8fb2127dd5e569549a040695ca252610ecb50889a249387b22ea3d0d1b5f88b18cd64a53f89a4cfa75)
(k 8 5 16 0xa6bec3d85a7712316a9c364bab30e248dde5340f512777d96c538a74088119e45d027144b2422c8924dde5e493bd5671b019eae9134891d44828fa9b26e19d3767a447da3e5468623f5b112cf9ca745441ce269b4495b092cf489bd92256d926ebece43b89526e9ea76732304a99e7243c28c7d461798fa57572732759a6213a670913391b53ace7f290a73892b050d644895c9c7b2aa0de7f53a25434d408810fb678cf22546112a308916a549619e63489245989fd0cba48a850e14e8906b284e68714e1dd224dc860d63b91b55d37a1a44c65647d39b3ceacb12a22f433889f21291a6853542cb13e20542d9196435133b844e2f3909bc4e2f4d509d4f63eccb0e21dd96910a334a559e28c4ade48b8a3679a426cce4f469a1845a4486a6e2622e9b399d512b7))
(br 134
(k 7 5 11 0x3a522089c9d82e90a36786ca7b2759c6d3e214cb224d94088928eb928e44adc6c936cb3ac1427d8233c2de9611240a8e732f9882de9b2f03050f1fabce62653c126919cc7c978b31dc33a9e72a308127e9a1723ed466a9cb0439851ce66e09143ce626b793be40cf44a2ce214e4ea048fa2e899c8899171522e1ec922731744acdd21273ea6c939273aa4596c9)
(br 130
(k 8 5 12 0x10ea12624c5ea9f16e262939fdd291091268911adf232cea305432b05990e8926c60a369587891126c10b34883da4526e9348911ea1467f98835a1e7b48ba447d36144ae1dcde12759c6d268564831b3c50833c4d22b70774d90950b2c8997e1ad26c13a9130774099c89afc28d921ed23432968d91b878c91230f93accab8770d2953385ba4448b2686cf0b96781fe27095b91f2859628582751094a88508135d5d3e2e4ea24ec1122bf24eb38d877a7c4da45d2932ecf427d6624424d669f093a4566c94285989f289473d7a88124e535f22061e6707fa69367515dabb259624c30a7c49895c2445c4d3e6911b43d3e511262269b24d9289192136c91e895a271512731349edd27d)
(k 8 5 11 0x26a4444d827d0fe9d2124ad314e8599c43aa1ec13ea0427e1216e9b08765acd223ed3a26c215df1b25628c7543b2c44d7e1de9587840a549328e4d89b28e4f4d95b04faf91721d522091678913ab2d1b4289126b277494323628c9b65a1493ba4ba26c67848d54eacb09189887a4437a2662e94eb24518b34885ba26772cd3e32e560713f9ec4894624596cf2ce7a2562c98c4fd8d26f2ba8b2d3a22d2b067ab8249dd22cb3e8e90cf3b8ce18d26911ce67aa28509b288633d9295456619c59a8d9e5d1d219649d9e5d9e9f592f5))))
(br 78
(br 138
(br 116
(k 6 5 8 0x2fc5fc749f8b39b85fcde4e2ce3b0f09f9389f94897cdd2787a649e8abd0e5233c53c5c678d6628991322e224fe45c53ab67951cc6a2099659cc6588f9b9378ba8e1ec9)
(k 8 5 13 0x12653993313e4f51175ca1e7acac4c4c99390dab89f12b5cd5cfe17e324ee430bf86be52313172265ea26ec923c8b8c93e6aea795a8c11317a18b928e3a1318bd0c325461f299489ea4c65f37868f9264bf77c6c87889d5c67d444dc3cf63ec3fa1e7b42927227571927f26a256b92567d93a8c9887f2af2b9389b9de7d3bc3d3212b2f4dc4392b271321f65e10e5115238ca52b5728e2531316b4a4fa4a4a2c3938325fe731863b88ecd5fe30e5e5b0c393beeae7f09b937979dcb626c424fa63678bf1923244c9f4a3899a6c4cef27129338a1c25290d6993b9290713ba64ca4a46764d5c869113d939de9591db091d9191d13d4a5327d2524a63a5161c3ceacb))
(k 8 5 12 0x32c59ba50104fcf61c59e5b658b316d47512848b96627217652336593f166a174c74478f613d938771c4653dca42048749db258d3f3d9273644ddf73967c75967502d9dd3f65853c9d9e991666594d2e467893cac7da69fc4c416d3f276583ec9c47d3e7f8dcd532166e95085c848ae5332f19e245323fc6c4bd325514f8d8b951a15f22fc4314e649eccf0ee3c9316488fa6f357c8a767c6c4dc7326e8ec6ca989bb66472767b2ceb0d))
(br 74
(br 122
(k 8 5 11 0x4e432c4fc541bd96cf9681d46f4499ecb24633d46b79ea040fa32cb7ab9464632c65a151225b013a428c3acae4ecb67c1419f575b83fc4c674f8ea404455278d115339153ad5c33e02a326867adc6c8a367c0433ca35b87f3653e5d969150cf3ab2cfa99143499d2071273233a8fe5124e093574086f0e293bec94a44ea8924e17489123393ab3d960eacf26c5b05d4593691075458ae8de4da26ae22e810899c9d67f135b8b9224194b744a05471d)
(br 142
(k 8 5 12 0x4544d8b623c5d0813ca6d232311233cef2ea8c4797f1b054aba7521eaea264649c2dddf5728c4dd574fc3e2a48ca31470f24e07f3a98ca3abcad9ecb21e1471f93a3626d1b1634d91ea3a191732c739ac9387589a8424c813c84b6c245658752b24ae024b6c24513e3983ac4d6e790672da4cd71f1261e4ea8fabb0424e8788799eaf1f358811266f4d91e58c33c9226ea34fd5c9bc9c30498a6e9f51c3d9655c30cfc224ee4da8d6ee9)
(k 8 5 13 0xa324ca10938f86749e5627c289425c9d6266b058e8f31878890b93aafe4e14647c40a8e570906751c9c8fc4eaecb089848e72567f25612640cad825cd5cea23cef48d0ca08a393849b061233d231b2ae8085b48877a8c4ad1f7788119c49d1f499d4d757608939fc938cf0c6399d6af2b1475b95948d324ac1ea8eaf0f658c1146306130f19e91406364d19e809d20633fa642d8cf4099c6c91faba261fc3f9bd469f07107321a662a2565b2131533eba75659f467a02212a3024cd647c25f22125ba6ca1077c26562e449c263e899ad3e80d5d8209335a7e363e43f8926ca04959090de7d51a262575744c9b82dc7d5193a8ec28da7d972d)))
(br 62
(k 8 5 12 0x1de44c8c2facc918599fc5d9ea1467a2622526e924659889c9c7e3184b492774dd27679131df090ff1b1dc3ba1b273ab2c4dc654f87f23c2ccfe1ec9ba6ceacb64aa4205d251a844a4abcb49a875abc9cee30d132843aa7e19f570c65f073239d64ecb0934887797c2fca62a32c94c05131b3f8c91e4649bc64a1a53653131233b9579e91361c047d8d9618c35193721a505f7279181dd86c9226499135fa44a089f61b64a3c997ca1127253579e88dcc6ba0de2d91ed924f298a9d65e99)
(br 134
(k 6 5 9 0x17c5ba24de19f593a867ba47f50c14224ba0e63c9d437a466a1d45f83a9be468aa44488a72867a8a89f44a8e5e29c4fa24a123625f4d8aafcfe99)
(k 8 5 12 0x7520a28c7594a845199e28e2a0d66f0eabf3fa6418d3225e996489309364aa48fa4e2fd158d90112661b26f6324b70de75aba64fe28624e367511b2b847e6b573b8cc46e9a4fd968a9270ee93c6d66bf4889926e938b373b2546142326b7430ce1e8b31ec8a9d57e415421265f087319acde9106759846e0ac95c86f30ccf0cb95941abc55327f06f4888db9d9249a8cbb3d05c9745c8f427ca22e9fe0a2fc0c6cb48cd433d463ed352fd232f0a6afccf9c87d97c6f659fc1232967848946cf9785197ccf3f9753248c73acc25e774cb3c456360ee9bb2d9e9107b2648bacd9ea30e64d67211c4cd1d2765849d1759c6c67831afe8e93b2c7a11b4cc549584765b3c65972b32e9fd932d)))))))))))
(br 135
(br 118
(br 137
(br 106
(k 8 5 12 0xa0a044e88b4c9544bd0255d3d12a529571f1f2a1a39fc9289e9ad42c313e2af6d4388fa649ba867a2cf295062a92b044848e859126527ca1d4247421cd32908794a94f94a83c8f69125242a847ca55ae0d2a50f61ed1d43a844a5ba7ca547c894a8450be69e458f6913badc4fdae61811d2743b744283aa1c8535b04948fe51d3d359ed4227a8eb752a0b235cd6852529da8252a1c50433ca437c550a7f59aa428e9fc76b207f10b4759c6c598b3548a3a154221437954bf4c9ee7b19)
(br 146
(br 84
(k 8 5 13 0x94d149e93da3c6c2e9aeb70b710ea509d586a630572759f849e3e5747459b0ca20d65994544d4cb4cf65223a5b652871294490ec11ba23a878f9aeb709b254d24a6da2fd4a8506d5c2cc2b712b99f8b925e4655cd716747949292e49fb5e5f1516627c59a1ca56081ae0a9f1824b966875693f11252c8452b5d6f4117e21d6e1d41150e171ad9d63b2908a1e9a5421326f0895fd1c1fd42284b9bd8ad8f8b9a3a1d667b)
(k 8 5 12 0x12eb729227e528516e2cd36ad0d75ba5426d5a9d060ae64e224b95b8c108559a6c4aadeda2de325112a25e995c8a527566097d162a9930c1127f43843875449aec6c19389f0d74cae427d5a10f3f528214ab474cace321724bd334514a5cd04529321cd0f1f02ae82a511fada6642771630fea54ab5d6e26442b049084eae6830d13b1f11223f3d4cacd36671424d8a121e4e10e4d850d1e327b21a6bcbd32bf))
(br 151
(k 8 5 11 0x25d0ac1276b722a10ac194aa461a4e30d524a51560919305325b0995ca749e8d750652264bf2829b5e8c113d5e98c45582a913b359ae122bd2766b10d5e90ceeb722821a52994ed6c28a8960895568a518cad464b3a8a27e7aa92dd0a12e3eab4594ee45c9c48add7a4f48ad442dc873712794a7533470a99e8a10a52546ea84c6775b83aa84376529f608a539c3ba7c73a2aa913f8aa524050d17a86d4c0ee2b61a289faf4488f6752567a992d89f8fa94a653a7f)
(k 8 5 13 0xab0ab438fa37442d0482cf4ce6b0a2a662a2fc33a1c774298c3d8948a58ea8449d29a2894c04ea49d0a8935831a1450932493badc10e6b47e0a2cc5998ca39124a4ae7b11da2915a0915938894541ed4285949aec611d5064627d15949ac4f87b4c93d27b5f43c7cb6a914a41482d7e3e20b3d28e13f418a89f142458290e4e27c3dafcb307745532454599953e13e455090c408fa6e945375525b949fc568573e8526475bb18ad0ae7d03e95eb7638a899102ad8292313d338674fca45ec8adac873742a6c264859488e880a96433b29e53d3b30ca49d9419b9374851d9fb5c4aa42486823051d1ba739d8a1142919b9dd6e1662cd0b290b3908ad15a1f94d745b94b1d54852d1e3207748891bca52b7277190428a13bb049bcfd6e2ccad26f1f1379f93759a15530510a16e9f4767e06b5bca51d6ea567b1b))))
(br 89
(br 146
(k 7 5 11 0x10aa12641ee3a9d0f68d8a10c28114b538e84b91f1dad88ea959f191321649f47ca12a66786ba88bf8aa668a10a810aa9904ca7e8b1f5688ea053a9b10a5c832a5319528b94e85b68a85608872324d4caa1275aa27ca3252d5119528d54e84da14a5a299c4e832a05426ab5ea645c23d4a45d3a9ac74d78d9fc11ea53488e8678fa951214ad707b0f91e224509ace62247fa58d7a9d150aa9)
(k 8 5 12 0x4a48fa028e91f949234a494c747da6f3b8a92323f2925234ced0a9b11f3e88fca50a3ed1f8aaa4374b98693b28a9dca523808592926747433937238fcd4809234c832a4422a74855188511242cd444880ca50ac13f83da0448ab456886a3e4898e762f4809f28112299a2a1536122851171cf3b3087b35a943f91d2768e8f54a08ea514a7f42a8e333924626443cee3e14a4e9419dc04fe13d21dba9b8d710b37b0c7d522649d8554c93b42a9632d505ea167213ad78080773eb767667cdc356771f13a4ee3e7f9a8215af010a56bc7d521fc4cae45e87d1ae35d726b4c9390f635a64cb3506b4b81ecab754cb5451e964ee024edba4ee6ea526a2944898e3e202771019db5cfe3e437a02d735a16331b))
(br 143
(k 8 5 13 0xdd1bb3b0cf27572d709b4c8992fc93251421dc928a54ad1d7ed5092a75361ba871124ea3ca288f474b64748ed5c6ea764f63a8f43b05532307cce4c13b9ae24a8da74c12728daf491a36632429b9a94727c6ed4cfb0ae9b3542649b5cc945c8d59dce64e2149da951b236b98c8d70bd488990a2996029152899202910c2a5429dc245aa354a49bb592450aa110542a6c20321429010513bb743ba1d4a890a7c6c93d4cee4e48a875272364767319bca556ea3)
(k 8 5 15 0x2374705326b190bd9a852c64a71ba3b0c91ac64348b90dada8e722528b9178689d3fa8ca0d4c8b93b23928cf08586823a754bade4a21486c959f539ba6c49cadc65aa254a10f6adc66a60fa26f194792726b011bb254e8a3c6542d561afc466a6146ab25e928cf8c935494a33fa657209b67c944cc6c7c925ad9251528567d4c26416e029111b80a254a5741e59f1b22a3f8f3254a83ca73250fe8d8a14d8a0d6d9f2142a8d6ed728a15b3b293418a93726f41619370ad9d94aa38e84788f608a514a93b7494982479ff06c30c108a4a51d18317b99025151d61d2c61cec3e52a23b5749dbb833f83ba94950c4a264285ada8e720f6b724e14a8f5b9fc908a527c4fde44a5bb211ba265729d3fa8e5efb))))
(br 103
(br 89
(br 146
(k 7 5 10 0x8ba8440889648c91a45d9e81e87b38a263aa305490b294cb74829179390911242a8c21caa999a8990853493f296e819eb72723254a1c49cce11739867a9d9cfe174374ce7143a8e3aa523a504a9748a0c9c4489f3896c338ba174e2a33f90a3fc1bd0b271313daa5324549b1fe4d91793d05029d)
(k 8 5 13 0x4044284da29ec26f172f50a17a8522431a04a0a6a715a92b51d1752c342756a0b24cca449ca2f9428851fc124912749a9fd3e7152b742741ece2895a88913a7152c744350249d424ad190774ddf68cc75221ec4e522f91193ba4e996e87b1dc814eb2c8b8a5275ae20505659294f5051f245e570d42852a3add415524363227ca3a2e6b87b119339ae6348865cac5a82ec351d529c512a30144c67b27e7a47d7a27c5297b0914ad786a141c54a1ed7a27b196ea666b1b127a89195062e1c5372629121c224a2a1e6f2710e24547198e84dd044d95393c54338713f93793c753a4e4a8d0426f275187b256854dc142b7274ec757ae9))
(br 81
(k 8 5 12 0x5a92a22a9f4753a6706f474e223a712b8414f29512bb39fc4ea3a71076389568dd1ccf350714a88116a479bc642556a112b564897b743750d3f9f532435020fa8694195a049ba6a9183395934cf6569582c9c6e90213b4b12a92d4e3e2f46ebe6560f940a74dd0c621672bd9b89511706f4090b1564a7420ae9a993910a408df17958810f64d5932f0925150b399baf4ae0f20f2dd98a5440a72254856eaf43791d91899244184e2955ec7d6e9b11b19c1fcbb1d5b87f15b32adc3f87f44c742644cd061a8e9f54a224853241a52a5d1024dc5bd6e2f0d045e1a71448891a52b1d1020893d91d52cd5198d92923337252409c65e7d5a90d07c9ce2a2621dc54f69b1254bc73408869c5354e5253fad53ad7)
(br 145
(k 8 5 13 0x1bd7ac115298829452d5cd71d01f50e958eaa49b6091d1ba8091d38c9456509528735e898a65ba12ab98ed5c5ca122e4892b2958e854d4b09099a0d144492a07aa5255531d9282249552b7456438d054b1d9c9ac5e8bd38a6d6f1f21a9e95218c4952e4ac744da04474549f48e98d2ea5608a120a4c49ca4a718ea542263aa55b82156e770e29d4cb5c0e31f3eaca2a2a90e31f8e8489dc3b92e7112f271418f845c7e3a2861ab75a898d5d2708faa51644adc3ba4e49d422731f4a9d4929274f89cc9c4d9313bcbe6a996e864aa44f61b2713d8688123a6c26a71133152da5c1d61a214fa26525097649330d9a9dd3acb)
(k 7 5 12 0x11d6e1531d7d85bcf482ba44e90d35c6dae1f47da1a49cfa175274aad49382e50ac90f6998a9250fa9986a744c5251ee5226f350b7abca5f2dd07d99c939f56a2244b9ec3e9d53a3ec54c94348479b9f62a64a754ac759647c47d72d721241438a65af1b21a1d5324757a264425ba6b4963e6badc495361193bc756e23b19276fb1052563e9b5eba6a673))))
(br 78
(br 106
(br 143
(k 8 5 11 0x11f1d0afa04ee1c4389e57ab322a948928e309324599e63b53113929313767a3755a325f2454988cb4cce435e63259183daf43254a21cbd3dc4c52a8c4fd920ee8f18c8e3aef06b3d8ef47898a3b3d27b23658990df2914152a635f132d759aa4a396528c6ba72b39e94732444e62b303fb7566a3091a09134ec919ec55f22a464a8c29a2a2455b1f546a50e24f97a2765b40ace3b27252255561fd0e0fa21c7b6ebe56a4557a07d65cc49b93798cec2d53b3bc6c5e8cb23e2a374d7a982f4ef3135e367f10e6ba4e27b318d8ab2f6a6ef5192524e5e9fc94932d70dd27c65a164e6bcac4a49998c6c28e9927d1513731af4ee1f4996bced6632cbd12b3117a496622ad31ab9dc1f4f65a952264b538b5e4735)
(br 138
(br 63
(k 7 5 14 0x7d253310fa1561ba4d486594c9f6628eb2c3e87764b5c77893ca53d658ef32d1747b0c809279288198acc3b9663255b808b3166cb98cec2fcb392d4c94863598e92627d0f6731f33f778dd2625e9cd4125e4bd522441ce827d7ccf64f13)
(br 53
(k 7 5 11 0x4041e5bb2b0b323cd7959c41967d4c8bf0eecb4884cb2c6590cc6133412da2fc7c932b39acac40c94488b37c9d33d38c9c6b91e18d9635d6635d1330c3dacc5592ecb1b88f14ab30979db2ce621c91a3cb6a91274c656a992544c94cc68e3e48ec4c8ed4c4896992c8e7aef)
(k 8 5 11 0x8f5491348ddf3f131949270fb319a854cf447c964635c9aa3c54cc451ba6775124e77891b2c1de4f1355d5c2cd0232ce926e32e7a993e8cb48844e62771135f899659f491873a8d025c4cb2caa321accc60e939cec32d67370b37ccf4e24a51d12935d1d51cdc91a3b3d23a17b4b44e5331778e91313dab41ecf2b308e9e5661ecae8f54d6c929254c5236584ba6531598871021327d429cc3a4b3428b34092277899010b3928749dc3e67a7389c9ce21ec44dd2712468f262529133dacd5227ae91d24a66f1d1d24f4fb130bd30e522527789cc5df47)))
(br 128
(k 7 5 10 0x13d27b2f0715287959c94919236b897276b387b6bc8e7aef07d1c586848a390a8f031985867d6493b9f80f2cb3fb0c658d72b0f2358244a6c338cedba22eabced47084af4b2424f2164799d9fd660f66bdcc5469e9ccec3792a6bd5c3baae14cab6595e4735)
(k 8 5 12 0x1ba4aa3c6eafc55b2c4787b65d8c2af239283d90e5609591c946e92b2bb19ac35835cae761533987b59db42cc95ae7102a8e35b59854d572733d6ed6e6e0b35a67b5b1bb2398855d86f915743a62dd2ce27270f64951e6184fb748f1421c51e28f13359ed961c4389ec35a1566a913b29e15295abcf6260f73d0ee5469f25918479d45199c558bd519dc7c88f0a27d529cc1d8a67ba391d1ae28d1e147573e8d71ba51d5cee35c8f085649f4f73dad85913b52b2442c4c47a761ed97231bac3358f925c7cd1c24727add2ca3b755aef01ad86f906b61b75de0bad726acb07d65a3610f3b77b0c50ace62254479d64a1533eb0cdd1ec54acc1666f54c744a8509eed32589892b0c51b2c528f993c4e5e7f))))
(br 146
(br 142
(k 7 5 9 0x4247147a943fc7b3aa6c4254aef1661427b2cea62cd4aa90cb23d2e3bc9b1868f1522e4a2cb3d849cea4e61acb408a913559a3d4ad919626d463bca90a33fa1cf63bca9146ab918b30c6ef24e2555a5b408ef23c47b2c3c89f289527b3a8bf0c991a3c18c8f30845408ef388c949cef28a8d4b1f)
(br 82
(k 8 5 12 0x9ac347787f3bcee262ef6183fe824352997c4c3292912b35c54fec35f8dd06533d6c95a8ec339c408e2770d738833995527b59a648b9174491724e77a2e8964929253535f92708a38ca566e91862ac849af292b7172022250135cfec93b8d72126323f2722a45d099a84545c0cf530ccd6527f59a8c2e88b9fec316630d7e28c2dace2e5d448b33892342459b9d1f1fe8fb766a08b9fd2b31b0dde06b64d6d232caa0acd528f)
(k 8 5 12 0xbf12e978774fb2c1fc3fa3c96c311e26d965ac2459931519318a84bc5cbf07598ab53630cad77a048995a07b59a4eada0891c066a47d15227272266e88735d231ba4b54865b0cdd77ca4a38cb3d8656ecd66249c48e3e1fdbb355ca642e51e4d61a2149723cb2b5c0f6979d537311124c444b2e6a48c3da250907b3acc536b5949531aea92a691a269b15232e534722e35d5261cdc6591e9387f9ed364124e1d536b90a961877979410dea9127a089fd6e5e9b89cc62a099224ee54547312a7351de15a5195c4c4ce6b9ed361ed0954c8e3ec9)))
(br 154
(k 8 5 13 0x49cfea50c6374ff2b1ba08f61b754a10959a95495ec04439ae23ab52f5dea3c7c4557a202a5479f6a38dd131375f63745ccc48091598c5e567f262a986ccc66f474ccbc0e2a50e28baccfe0f67f7792b4e46182fd87313fa65ba0fe77af4388a3acd7b0d1de2cd3786a65b20b34f8a326e917ccec3d9320f6bd51cc63f1b26207f07d3f96586716e88ab0cb0a1a2e63f238e89192f0d1f60b2755cc55924ac95c04a0828d572728e4fceed33d0ee28d560eea33fcc44ba6e9596b23f2b48e4f612572f0e65984fa5e7d2ce4e13b4c5471526e38acd233b8b312f38d1d2f0d0fb93a5e25e7724f0d2533723693a44b9cc68e1641f69597f949f587273f9278fb7532cb)
(br 142
(k 8 5 13 0xef093d6cada941ecff2f7d91b77a8c28cb39389b89b2c2ceb6978659d55212f89d6d3632ddead16677847af52a28eef2b74b52ba43a94a22621dde4c44d9de7b5c9d55a44c59c9c91bbc1de671dcf630c5449b86c8c3bc4d2e75658b30f6ef13749d66a574b642a62626d27157892b44d8511c4ad2c8515c9130fe7b22638a5d5275658338c61fd674b1134fd3140a6c103559b8819ec9c4a6a665bbdd31507b7782c251a3a76ef91927599230a5478954d99c528f956a772716a17a5311f5b91bbd460f7510ab33c8c48d123d87f8ab2489b123ece2568338ea778b393ad444a56728165898c541c448b25de2f4a08b6a393a95d31f)
(br 138
(k 8 5 12 0x44d9212f134caa44c546899fc4c592226c9549130c35fa260fb132d9ac618b939c77899fd320fa2f6629b51d4486838a62a36b8ada63290fe43531a385fbe448dc67a9989c9c4c46ec9c93c8d3e2b5862b456cc52715293b0e5e23e44e5f7d2e48f94b48c48c8448dc67b271463bcee4c43f96da3c4e4e0ff3116789c9e5f294c8949ec9894794a46a9113949679187f5c92998d4461a52436472727644e620ff0d93cbd92cb0fe4c62e1fc22a8e4e24f534bd7e44c89bbc5f9313789f56c9d3225f313bd271275fa154a45c3ba9498a2e9d92f4ed9639c9799e269b26e26e924be7a1ce26ea76d94c9d92e9)
(k 8 5 12 0x4bc8d91ba9893b2c1f67f18ce2390cb938fb9783ee4ecb3f9658624e7112738ce454a721867f2572f38c6d4a1c461c6c939275fcbc618d62fe362a5279788d863979454a852a63ed313bc659577fc9d86754cca42472765849d9709428ad8b33924f2f12f93cc55a09799e62754c8c30591450aa34bdf33d0a59582574152c6c59b662e2262d6826cc6df2166e90b556be4244ce4ed471f938a34bc32d6ac925e23f1374af5370d))))))
(br 108
(br 94
(k 7 5 12 0x8c9364791952c747785289198d650d898244a58ec7e46b70739c6269392122a514d81de2643537274c8775b854e6abf0ad4bc4e8e0e2203355fb0c4c61b132dcff2f08691382923257639aa4447e6a23cfe993d847add1d09947cee30d1f355285c8869ece21c60a52a3c4c63e9959c6c9d96a24e49e8e97256a9a2694a9421c9b3face0a1de9709b59c1444d2e2cc779dd1e1cd1311eb340a963ae9)
(br 86
(k 8 5 11 0x1130ef0f6a9489271de5d3eb2c89a94988974f8773d9313a85564e4dd135ba65d213132d32196994dc4e5f291de5b83ea7b1397be449cba5a843c9c3bb2ceb0d2462a5275987710c8ba4e559880f4ee35add4a16e2de3ea523e3a84cb2d374bd6e26e754dcc653250b78992f21d6a24a9b22aef22ab91de4b93946e77230ef4656a273234664a87047d532945cf61974726e4de272f113a98cb1ace647d6d2eb73a94b12250848a1ea69dc7c47d222729124a8f8cacd4b1d)
(k 8 5 11 0x23c44c6c899137c9272a64613341099b0be49acb1f2749153e48a83aa65f31322a49c9946e7b23659f427d661f5364f450acc9e9669f93844e3a89093c8cae4152a4e4ef0ef414e27d06f414e30d4ba05960a12ec140e35982834a2410f139ca05f30d077c8cee3bd0520a9b45d12204752631750c756eb514b7489924ee982892c7c8fbbc8ba8445e4a24b398f833a4b1f899dc277537782aea71f8991f44d175082ae3f531938fc4cee4dd192320e727ad8770a7273fd2d66e90d66188cba430818cff171ea372559a3e3aa5)))
(br 128
(br 106
(k 8 5 13 0x2b43e91f4713d1dcfa2f4a2a7a7da3c4c47825cf64be2b3d4c88f56b0cad8998a8c161861ab4bd1ceb38c956daf3d91bbc23c8f91e956e88f9227711f91a3d7a2546183c956468f56adc28a490de551de2ccaa854c82db052a22b3b1199d8ef94d1418d4a48cd448dde2cd239a9dc8f877132a7859c7cef239ad7495a2a3264626460b0c64c6dde1af2f8ccf4fa097379238fca448c97378acc8e3e7912b9d8b337a3f1956897cec2cf29a39659cd149792f09959c6e8f3d12a25d9648e3eb716747e5647c7d08f11e39308459a4aaa523e950cb4ad86919dcd5ba6b0cb6e8873e8c96b8bd10e7d9d8dd2f4c92545e90e7db987d0dd1ba91294a6bf32c65c6c245961f58252ced861296ed14609af3d091294ee2f435b752ab78989daf452e6a0d34528b356ea95667f)
(br 94
(k 7 5 11 0x25efb18691a3c61d5448c165b3d46265bd1e5f1527222a56e732f25f235bc3491851d1ec360cd445c86c16565548f8c347c16522573b11ec32ce6a085b2ca461d548b895a96830d1826e890a3d8610aa359cd6723bca0c4c21a60cad1ec312b8ba324148292b86a951e48ace364348f26a8a8dd27a995fb0c5962a156b786c4e5e7f)
(br 110
(k 7 5 12 0xaaa146089f44d6e95072ad0ea428ff0d626d663ea145b98675aa843adc4a9365b8c326e72979ac1cc8a4a9fe8a28d1f0cb27e464ad47619234a8c30eecb4bcfa6b0a325efb6192a7f09eb2d1f919174ac4a67b470fb389fd86759aa642656e4647d90d89ade5e48489cbc2ce362931f18697bed6f5594844bec224c21ea8c3ec31a65860fe9951cbe6aa5)
(k 8 5 14 0x3bc928b78db5c7d2462a6364942ce833915ba0cac1236ba64212b35fa164a0959fcaa8aa46990fea39792f157959fc3fce41fe570960cd4214ea4c89105b4890a991f7092691e414a0a72912369caad12b786a949da5e15191a64b385ba65972fa09153248a94ab7868552e4a509b5153252ca4a28859e945435234db264a102455324bb2c52a52256471f0c1aba6c1e88dcf4faa28b311b3ecf532a9828adcbc48cef47a3e47c61d1653250979ed930d1154f89d9ad8655ca8c551b8992a494c32a582226a925225e56cba2c14eaad))))
(br 138
(br 63
(br 94
(k 7 5 10 0x1de7726c8f2628fa563744c62eef44cb3791de2ce5689ca41c5462cd363fd1e23cea23c953cd2424493c4e5207798bbc0ee73a9c7c3b86e9dce7134c82d8f24c8a2c653151bbc98a3e8fb5b542658630ca293b8b94513586c5d1ea3958d503ec3476990991ec86435167112a6a90d4c96e272f)
(br 106
(k 8 5 12 0x9921465c7442932dd14a8f1ae2332121dde374d70875abbd8213dc787990a65967d24a1176ea3c7d7784ca3c7d65b0c6e87d1059e9ba8512540894d5cfa9f5a95210f1f0e27d52accae8b3ad9960c952a8e3e17e2cdaf190d732d471f3e81023ead5ae0fa9965a8c1d35727d6a54ace7b3b24a24e6b09fa2a7a7d778a923aa5264a2a3a265ba3e443b04faa38f86ea1d192532559d4c2d4a94f8a948893927aba649a252a508b1d2913badc59aa63a16a54a7c54a444a4ee1dd0a996e83b9cc93a5e8b059559272ad169109f3a50e12f3490d16a514725e5b6d7576594739a64fb13)
(br 110
(k 6 5 8 0x1134fad49513e2cd96153135b8c125460ae4eb1d0ea1c5961c65e30c51cac4fc4c61a5649e26cb10e227313ac9461aa645d459594724e5b89cbe5299)
(k 8 5 14 0x42add61659d23a4868892527733adc862fd16042adce677073ab9f53e0ee731829f4dc4c1edd21ed3617482ba53eb324a74860d5c1eca295a76e98287d9c63a494e93e61a4d52f24a97d1d054350a23a5d4bc86c95024bc3a4a23bcfb45aac7c9d2873ea8c43894adc878e91d409532fc8997e89262a93e45062644cb63a9348f847ea25b89c744c527a589dc74114f27dab81c4f27d4c8938939f4e3471f28e82e96d3e27cf92ba7c9f5335789b2c8fa764ac993e93b4fc1753e5b9dc1453e27d967d89ba60a9523e4eca97d83ba7e262de5e1923d2764ee4eb32762dcef137492b1f68993595be45aca47ca26d712a5ac7428e56266272f0850ef055a93b4ad2923ac151ba4fa1465048f96e26f92263262f253a445d465f8b70e28589cbe1aa5))))
(k 8 5 13 0xb724689c7c989aca092e51931263130aec4e3e4d65d5c26e2628e899ac8995191c7c7784c56f133591348e3f57658408ef2ad96a313651d6e253474fddf1374c7423ecb3a60a868a9c7e3a43464cbca0a5e8eb2e6a4948eb2ce90e648d2e415d225d82ab4d88718221dd27d0e31d77898a93573a47cc346083ece3291e8a38bc756eb511345d6e2271d042c4ca39389945d6f0d9793726f31145948f6bf2a50d14b598fb1f6a320aa922eab5b9450a9adcdd1f9390510f1f2a51722eab2a6bf77c75d2a508bb040fb5bad4e260ca4898b70b3d4626716589ba2729609d63a2dd2f25e8681d88b2b35a3ec118244c9b32d2f3e8951f63ee26b7a2ca532dd))
(br 110
(k 7 5 10 0x27aef12a27cceb712543855d6f1394893b0491b2c9b832c4d2ab73ac74147356590e12b3d4d4388958eca44aa1d6ef925219d4644d7e27c4f99446ea64e53e2a727abcd49a8514a64aa9242929f21ec738e8871f692a37295185112a879199d6ea524e28d458695516ea503eb050e21d6f459489ac6c5fce5f299)
(k 8 5 13 0x2dcb2aa46095207b5798d049124b2328c5b80ceb77cc4cc1aba4a264b78d9340a9abd4454c8d820cf512a323658546d667172a90e254c8d6e0a23d0ba6590248d6e6751c7489952325d22a43bd93230e211e3899d9249c3892724f296499e72a31414fc3387d3dd14a9c9d92e90a37d9131cc9187389aad52b78e88dc4c4960ab30e3350ce44dd24149cacd47272de1aa509b849921bcab1d2870715c8e9988e9439ec504a2b7828850a333b2c3be7e28e7ae93e91b48c2aec128c22ba60a3266b53146f90a582936146b9183459a9ec82843ce5f21d444e827cc14ceb7869612462469b6499c559023ab04528f628f279490e10e40b04faa326e2a727948718286b43ade3ab5))))))))
(br 141
(br 128
(br 119
(k 8 5 14 0x49d0490bfc3fd231fe9f5289294affa0c543e87fd3491b26ee0a551ca49493d324fb234fbd49689bc549c8479fe9b291eb233d93ba0af425e42484d62b4a70a5908feab182304cb183397f890d3433949dc52a2a910c94e9821fd4a1dc60ca48e12ac19c94e862727f0fe5298329518a74ec4e97aff4989112e64a743253a48e0c4c93a2f522294d74f45ea450a6b2425ea9e46d51962429735897197152949b8d91fd4a212a5238c94494e8614ad914ac9193831221ae9d16ebd2c9ac488bd9f8d92434f31a9e461438baac45445687235ea9d4611c528a544a9c2b572454a1aad471715a9729a3267a15ad92248e17aa3089a1a3ec212e9d1b2bd354692ccdd271d)
(br 139
(br 84
(k 6 5 11 0xb30b6504b947c14f50c9b48b335d2b224fe30dea9d1922e64a12648b0d4182ab412285599295054add0953492510a90a3d2f9d859c952f6bbb41ad1e6188f1cc3e92aab0ad8a8b34ea4d723059f1d)
(br 91
(k 6 5 8 0x374375863b17a2f6123754130ed2484366824863a633594111d52aacc33fd0c4a88aa5546112a3868a512acf132731121fd2a42a8ddad7)
(br 63
(k 8 5 14 0x8e9646099255a8c17a4354abf95b0c2053a3b452b567224c6aa757e0794eb56ce2744762a23deabd0615fa9656b309daf4ed908a8bb64a0a7a590aed1da3b5729d08ac254e22b092e51ebd0a54e892a72d776884a9c849728f5eddcf6224c112552852ce57a7710d528c928d3a29c9ca52655ed2d862950529a64855ced4b0d20a4169e9daf6824a464ae452926ab12a3b89292aa73788f55a8c3a97a10955a3d4a24c5b126714ab063a59ca71da1a57a4e529a5891294b6505568f33dba2546f12a37a9c5189128c519bd4f4f1092da922945994a9d92ce5ab43)
(k 8 5 13 0x12313ad7192374c16187b6b84ea5d674708fa09ac2953a30d7a091a0acd0a30d5aa717a21b592f4c9bb847cee8230460b0cc29313a25d662549711584c8c61d3d4ed518630c790f337182ab17a6be0cae2245297a692554e772b220a4567691a08dd3da3acf1413244ee82898a8ad11e12659cee82a5868937a8851267d14ead8286518291c14678ab24d1f3b126f55e88f14e2559f4f156538a74999f0d0962ad2242455a053a4aa263aa3))))
(br 127
(br 84
(k 7 5 10 0xea529cc6e9ec6c98623c61b2c6624c61b2e9623c6eb2d561bb1330d7e1ec42ae467c7c33cea34b2c50e8250e968f23ebfab99c56957608ad265662cd7e2cc35d0d1e970997a897568916e892a744a9a4569d63aa7)
(br 140
(k 7 5 9 0x2942e69a39af42955b250993fa522443084c8f43d932853f89948a969add0934b8930e2dd5289fa644c92653acc1f459af50a97085a6a96420991baa5a6c4cb31961ba99254eea5d1c4a8c34c8a1b74b35ea9cfed5)
(k 8 5 13 0x599269717aa70ee2659612b1d12a9d07594a76dd44833a4c2b5829712e44a5493571ea294c3448dd2ad9691095828cf5e8898eb64274c11aa4cb746e91e11252d34dd53cad8609d6599c4e90a4153227255af58226460aad4a2f4a514a996e9dc47d3a1329d4494aa7898355021a54a4f53bb99dc3754a16c6f102634e85c8b26f23d7aa7598929396185ca3c662728f1224eb2d564a4898c347a2418d3acbab99c2063a12b1d7a89910ab34e93d4a5395e84e532c117ab36a8ab186890d54ece54a7712a52892c541ac264ee5b1be4a57e72d54e8528854a566474e57a354bd2524a69aa509496ee73d6ea9e867f)))
(k 8 5 12 0xa90d90bd559fc558aba39ac6e8b90f691a6835d5c1fc913baf62a2ac3ba454b0d5bcbc5e8a514ebd968266832d8295f20a528bd5762a0a555d1dbb411153bb545652917fae8b3b4d04a08eed5829c6864840579bace0b410c93762a41460bb6bb6925a4b5dab954848c14488df2915a9493f4b52976a7c294a8b765a5462b2f0b9828ad0d9244eebd8a83fa65ba43457d370f97c488d9244c67752d0412329aea722b44a4fe95244eed55bc7c16e9f4c854a2454acd0a3b5154e84c9823068613f2d0ff1d5bc1426eb79fbb52a1daa90ab48adc548fe1fd6e1721a3b9294358212263122ab5bc7c1ec974892d3fa154a23b371fc529214cc642ad4a23ac14aaddaad7))))
(br 118
(br 134
(k 8 5 12 0x4d47c951276c38c94c1224ee32536195c30e329314a1ec9acc6d213a7f2de4a24c1ad222c9e44e8ea895cd0c3d923122acb0e3247492cc48ea242158621632a5a1a9c518751232307d51935919ec1fcfa895cb5c6b88ea4439d22d713a4bd3247982132d71271d59cd4c637439d3ab90f63191d51a9cd709ca4437b5eee35c60d2e3ab33f86ca6e5cc744490ad75bc5c4f90a265ae282ab0892950ae7a18c110aa5182970a512e3bbe55a5b13224d5ad917230df245662186979ea4451e4a4be62183059e95405f42b9c73a7aaba39ae7f93834a943e55a1e521a3a5c9094345839ceb4714ad73fa644b8a5a18970a14ca9452b5e4207b4fa84fe850ee1b277a18850f6674f8a58e873295ae8912e2b4896b8852b42254aab1ecbe51c8b0798f8f7370893e63e6f3ba456f13)
(k 8 5 14 0x4651d29c8e88ecbece98848ab492ae632535250a6a64b614ac122a304992c90a559dcfe9f052a7cee2850a5ca4498897928a79d4790a5a09dcb66c8a722ab94896d263252aab64e4c41e4774ac742655ad9085a68958e9fc3f9158f86a9642c9fc9b8ab8ac7cbe12a6329a9ba846f3ba456f1305ba6a96b5cf62b4a70a5a1972d773a3e1832912f271721fd0ae708517e4e26f1f26e4b87b225ce85a3a445b8a3adcd61ac9907f658911fd4285938cb26ec113760aa42466eb726e548529fe4f478fa7c5c8a747cb630c5d488a50f61ecbe915b8970978a9ce1d45c8f29f8f96c4287b47cba9154ab4133275c8a0a24252893da9444845379fc3c94a22d121bc5ccdcf6915bb5e2705))
(br 103
(k 8 5 12 0x14114f1d0b354cdc9689bd844a967518ec94498a1518454d32726e5e8a51429151c75672b142455661f48951a4a4b444a5b414754a5041ce832d0710e2ab4dd471d4ab5c4bdae0e28e8714e89ca744e9c54ea30a917b353d844cd63ab395c241bc3bd0c2254a4dd464cb25662cc408814e89d5198c4b92fa79379a8a348c42a4e16a898e9a68671538408a09c5374ed12a31124dc85265661c47f51a945a91d13b5293335388fe9d6bc343241ee8655d1c6e8735ec9c1567114b3904e9c50a63a19de3e1bc5e98c5e90a2f4912d6862d42db74bd8fa4d4e27a64882a044e89d8ab26820fe179aba54eeab0de53845ad64a6e9d63a631321522a48a754a88123e4752a754e925b19cd9632c4987d4cb7426535a9af4748e9b9c742154a4cb2455c52aa47f9aa3241515047d0a6598cee33afa4566ff)
(br 108
(br 86
(k 7 5 10 0xb52942271d498479cd7a4bc45b2d3216a753d94b1512611eb73d91516f2f4c889927a6c557b0d07d4985053249c556626f150a08a0c9e6f153ea4c1e52a4cb2dde47d0d09923e918ac4c2531d2831589cbd6ef9)
(br 94
(k 7 5 10 0x2565fa2ab916a2d52324a9c619720f2b9a197e11e45c754ee722b130479a4e24ac8edccfe08f4562f3b48acc4c82da649ca3c7505b47a4447c541dd1f1d52bfc2ce4e0e6a52cd5314ac3b3874a9c8f11e678e873a2c47adc44cb6a52262c3179dacd2305)
(k 8 5 16 0x11328c4faa46184dd2b8ad34ea2532f0de7b488cb3bd3e991122fc32e26f917e28c4fb2c48935133d1729192b7ccb60a9503bd3f497c8a32569f8287c9057aa0409326e95a7d46ef7c9ea1972b829f69a3fc448954991f2cc28e4e7d4fc167a1123d8b31023aa26564fc14538b789be61a22c9783d3fa84ab105a18ab1c4938b88977a8c45889a2e810e67528d12b78ead495a267c91d172539de14ec3989ec4fe3b137a82d54e91852e2e7f598e73ac7492871123539ec49d86b39aa641873547830cc71d5394789be61a9d12d9482d9324f91f4ad254ee5b157c88f44c9aa9c53a27152d5fe09993d8474a7c16747928b39582ce8f2b3ed345992b51d1348c5088f2ccfe5d4893f2d828929268f26eb30e73fe8693a9c29652e2ea77fcd63aa5)))
(br 143
(br 127
(k 8 5 13 0xee254fa9f27a4f49ab76568913e3e440ab44fceca211533b54a515a5fbe4ea375320eaa55ea745a8d51ee8e648b516a7b1563556add1562d4f6a54e84cb74a09253bd4ab520a928712928f8ab25122249ead49113a4c97add0bf2b8b5324ad3da954e3545cab429d6a7b17a5a91516aef0e95ac953a24e1fd6a5b53a94a39412ac14aaba0c9d3a2826f2f6505225b53b74c743272192890d65f85aab4ee7bab891091a0b7455a74354ee4a52227c265ba5299d567f1561cd7e1ecaea9a38ad4e45e87b2a57f4753c4c3c8bd9c87b06e912b947d1cce07c96a755fe4e4e1aab516b150651d5320ead55a8991aaf548b749093d415215aab41d642bd53a4c6489d48a4e2049f13e2d67a8913e27c52ca4e23197a2b4bd09ace52263b88bd3fa74ee122dd1229d0996e8816a8bd649bd4eb3)
(br 137
(br 130
(k 8 5 12 0x4f49e8b35aa445245c64f3d2e8b3157473ea7c0b9a0ad5222e52a5cd3ed70b58a8f9868a1a8eb5265922d4379fd2d14b0d6b95f254990e24aad55a4f4ad15ab51667cc3522a71522acbf07cc357e7f07d3fa6eb514186a6e9f0b33f859c345c97f273895291a38f917a2948e8684c92d5296c4fa464e712a592166d51419bbe44dca727a4ac9cb6489c4304b314eb92d8b348aa55a9313e265ae1d3475486b853ac2c938d0ca916e1327f0fe22922b76bd042cc993e83fc545ba452a9f9e84f992a52a73d0b33f8ab5b8b716ed75ad061a89)
(k 7 5 12 0x2f45ebd46aa7a455eaa9091a3855a9512b727215635672dd0f6575aa9d9284993d548488915fa94d53facc5a67a16f7116f2525b519cb75eb290a524e723bc93568c951c08e9f2642d99263af8c927d574115a5abbd3a3bc778efaea742653e4fea614f41778ef1de7d5a8cb1279ba774948ab62a28f392732728e1fcab44ade1af9))
(k 5 5 7 0x54c49a7c9d2a6ad0852dcbd7a8732dd536e84ec544984e54e93aab75f309)))
(br 138
(br 63
(br 107
(k 7 5 11 0x1aa2960a7b12a2556a778953798c1aa4a90d5283dd0c6717a588ea0a52a5486a3c779124354a53086cd62e4a48690d20cd6ae9ddcdcea30714e99210aa310d42a444ae3a4c5aa86a75024ac9ac354ab30fa1ed3a5061a2dc5fa942dd224f89f29a916a93d27d2b0907b49c55d6e95739bc2cd122e4891222252a5d9e8b31ce5fa94fa3a4b996a160b13)
(br 89
(k 7 5 9 0x1f53e244c6f925a4b53e215230520a2a70548afc5e8f5b982050a7714e6596d224153e49c659748527b2564bfc414749ea59a191d11228ca78e9bc23a9d4085cd457a599585eb7474c144ed4a8925674ad49d93ba0c35221eab52e52d1ea96a4a5d07195af49293ba0c359317)
(br 137
(k 8 5 12 0x952943b96e0de959390514b4db39d25d16749d969d0a6c9d3a1dd4b0d02aea35749d967d0f9778ef5389d0de27d820fa854ed349ec164e20b3d17a17a488bd7aa64b22d4a8bd50d20b3d42d35cf2b292245f2275d28683abe44eba50d2388b13a22d6a77245fe43486c9c4665ea19416ebfd562d4954343d8829f25e1f652911221f449ad47514121b4d5aa44be2454e8516a4e810a935ada4fa2d44caf54e5973848a4c94bd41aa93126992cbe47aa0b4317a504594ca5e126997cc357f4725e5b943b387324c7faac7bab8bf1aa5fa9c54b9c35adcde2745ab04a0b544e9d2f52a24ebe4b22dc24c77122abab93fa3bfdbb1d)
(br 119
(k 7 5 10 0x2f4a987b4e83aa754a4c54939d3f3519611ebd1cc6594f53958c14fca474a7e17a74a4cab8bd7384fd5d56a39e929147530533a9dc2f6eea726a3a929a8c5c8baee49d1632ceb55a1c741aa7d49893252197293187d49a46aa15747a4c127615c8cb9488f24d57438ebfc23abf298b5958a4c9ca6cad1d518558428aba59f64f2b476a6f9)
(k 8 5 12 0x30cab193251325284cb75868902e53b251922e63af544855d1c52b261b1728e8e992244c624a896186e8e92db0ca31227495f51ad428e754c6bf0d8ba9c6485cc752a434c95e830a4cb62e4184b986a4c4354a4357aa355886b240c2a52fb0dce10d5c9ec3d96a6321a2d4dea31ba3261ac305293a890c9af8c98bc3586e753cac254854c65621592474a52635323a3250d9adcc534997c84c9f4e982a624163b2b49853cc44c89952be493c15861dc7b13ba0c3424493b9c305731d958b9212426d21ed1d5ccac849925051d5cd46e62442e61b411731da1a4c6ea0a415123d49daaa9114ac9868a717c2faaf050996e8a71924c97ebf0d95b0e2ebf127648a0d1c7ac746a9eac9a18649578ed2d86cb)))))
(br 83
(br 90
(k 7 5 13 0xbd09356bfc11d6aa94ee0dd48d24cb12f49ab4ea49454513849f248cf9a4b547ca92ad4089113a22d22d50a586ba66a534f91225cd5aff8c98c848f52445c9eaa08e948c343dab5921a411759b5daa86c2494bd5022326b0a8cd62ee912974a754a28ca1c14f506fabc4e3a214951923263a8b5e9c43548cab5fe2f45ecd45e88b40c76122929128d1d0593a85940ab5f2ef)
(k 8 5 12 0x10d14a7aa3c3d5327b14a1cf0d13b134ca242253a275f2c9166112a51ed3ad7061528b9a6a8244cc0c9e0a3bc3aa93277cab44757a52847af486a4cf212a9311ea5448bd29447895499e42b4a5869ec6488690d1f9c54a89a883d8ee91c241ed5a49d3249d4b0d92853532648a556c9c56912ef7c895126d50f94a864c3526ad11382893ab5f2052cbe9a7cc9c64cd61a993ad5c599863750a324778e24ea95d23d5193be464a4a19d47ca6425e5f2708f3a89d649353e532ff658429574ccd5191922b53224c7cacd4a7107524ef94e8f95687cc9c5693274c5d4a6386a445e90d35cc62f6323d4495326495b0d13a3d646264c924ebd869c62e3e4992f5dea3))
(br 73
(br 119
(k 7 5 11 0x2f4d527c5c97b091aa2544aab572f917a17b0906a9f53af92c93e56da4264ab7c91d5ea8c8b84f1ec1c8f91e97dce1d57a4f87cae5129107d27cd5232ad7f8bd09d95cd4254ba50eaf1d8491d1125908ecdc1cd3ee7a69f42449b964fad509f3ea1442937214fa4dd1d1373ed04c62334d137a6ae44dca71d3aab5f2b5)
(k 8 5 14 0x4a90db1cac7fd0c5e8e7568bd1f2e717b4364da42e442b248e82ec265623a8943686718ba8c2c96a4dc7ccac8e9d45297ac91f284993691ba39d3208b55c15d239e323a5129138afc4f8ad15a851aa0fa7cc655a635a8572329748937434204ad5ac748e86993864d06d2489c42b489b482dc149ba2522a98bacc7f8bf2cc7c98e4e12e3063aff1feb3548ff1aa1ab4d41656648b92cd5a274ad1f4c72702c9f5f22553e17231c9d5b191663fd3a6e8e756aa6d217ca69f32b08559b245983e6dae72fab47c9fe51ca3bfc12751e9ad513e853ebe48f195a84ddf2b307cd361a0852b56ae71e97c5994d0fa0ce5d56be56b190897f8326134d29a59e132916644864d353d84c145fa6e2fdce13e7d2ce92f91160fa27d0b497cd064e0b25739c9f8c9c43fd664f89e9ba8544aa52313))
(br 78
(br 53
(k 8 5 12 0x1354c9f474895cd5328919625e2659859cae6a2acd505355c768648cb34d5ae710d532493ca459c5e1232c4bc4cb37faa40758ed4ce6474b989bbc26a993e84ae6a99448b332c5987cc9e1aad1ce1ab098b8d5167350ada4be64f2b14a525aa4366ad738864bfd52424f935c44a7ddf6909f5990d918ad354994ec529d495a1af9b49270296269f9387ba194c6bacce2173171230ee3251f0d8b9cf351231f31332cef2731863063375fe32e12751139f8ab42692f977a4439daa0a677081869f261939274742e6830d1961ec9125e816ac24e21970912b9abe5deb5)
(k 8 5 13 0x74afc255fecb23c9395249d56197093e52a4a4649cdaf6918617a8f31838c2464a3cea49cef7ca441aad72566ba1b35398849f2770cb8492b102ad7c9cdde32c848ad7cbbcc6b524e109295ae5ec5ce2a3196324cb318cb618448ad31c9ca9598c3112b306ac25667108f6498c325fea90c67cbbed235c44bfca19660e30d31cd46b92359c9c23cf27cbbd22040c35aeb30753e4eeef0f6252591def93b98d6a324f90e95297a7c9c5476f0b33b87b0753b8f6532cce21ba7c8a5329dc196869966a8f31825556771ec658bd4a892a05ae4366a73117408a586acc3a64e4d56632596635a92716647c24e707b6b94123b098b9c54747))
(br 163
(k 7 5 12 0x10d619662b8d68514ae91562acd7a18d7157130d764d0ca6195667108ebd4ea44c74c754aa911661852b5c2ad4b0d89adc6b89bc74958b96ea3286505922049128e3a504c91cea08e752cd61a1d5ba0e63ab5c489ae434d739c4d6eb5)
(k 8 5 12 0x192399c46187fb2cea4faa43246e9cce22946b9f4dd54da4428a611f372fcdd61a442fc42bbe5623aef6589137452bbca6b504ad0ce74dc35e8264c362e5ba8c5f8bf9585faa58611774a95662fcd7152c31271af3b52aced21436b94c5f9bac305323cf952acd2250c3a51652bbc86acd6a4ac9bc342770d6bb9cb751dbc4c9050cb389ea27ca1b04bb1d4a8609d4996e859c244a92b1670d38cd54a26477a54548fa03b389561aa5376d22044d54b0d0eadd1f2408e952bbc262737789799e2644d0d6badd6a21486ba4a18658d719e272724f432988e8d786a9566710f53a8b352aa41971d4a4ea44c7d7cbbd226b))))))
(br 148
(br 83
(br 110
(k 6 5 8 0x30c98d0cfe3555212a42af5df090c37a8993e656196631321665652686c317ab33f8852b493bd56aff)
(k 8 5 13 0x12324e77889a655224f2f2fd2af5059b5d2782b546b931245921d51949ad42440de7f2a52285a69f239c59b5e0b2d0fe25ccb3a89fc1542212974886349c49afd2a093a1a4eff24a778efabc254a44c7ca8c9f8ff146e7a68ff39d3f38d0c51c9d6b1d12724e7524e6fb494139c14a63a59cf1d054c840eb359e9fd8659bd5fe07a64c94518efbe83fb0ceaf50efaaa3aa51865994a0d738ad4f630ca597b56122d41fc913bd2589b55f29d20a2263d51e356627f0814e90aef8492f20a952643a84a90b0924d5d21232498e931ad52e12b61bd474c7461c143d49242c2442c4d4a09d7ac5c5a88f64bfd66bd0b52a5ce2d527a59199293f16aff0489bd6ad705aa5e27270a7cae7e91aa60a3fc1226f41627273bdf2ad))
(br 73
(k 8 5 13 0x2ac304fe1829584c5c569827c856b060ae71572f4ce27244b0c4e55ac1738c30c14a9bb098bd0c2d4ea2552523a3e5230512a6ec5cfe1831d24492c246e9eb171ba528f5214dd13a591ea914bbfce2bf0e2488711bb1916a8ccf4244ada1d5d2e4f5191eb499382f4c31d1ea911ba2a64aad17a7a8a96ec262eb32324646716a123195f859aa6ae977f884b043e8548fe85a6bd41394cafcf62724fc2582d50f62fad460a322a4bead739475a45f89121692f94f52d17a2cd0a0b53ea7c7c8b52fab485a08912b44595b69a1860967599ec141f592a384bafe5a13a2874d3ea944ea5ed25a46a93e7f59bd64f130f93546ac753a49c8ebfc6abe4ea3543d94a25e72f54889104f9227d7ac25921baff097428a38e82ecd423cff173dc257aef)
(br 137
(k 7 5 11 0x1de911de3fd2a39cf7571ae48c9c3b96635612354ad6e8a53546abd6d20e755bd6421d484bbc7aa5b2748dbca691d245fe42448af5de0997f9af3d1fe6bc85522ccd72b413ef565da42b5ba9e89f7aad47c8b37aa464e6b292535ce6b84fbd4f90b37aa464e35d53471de3fcef9e8ffa39431ba3e6bf472ccee1427b3e5ce1d43ab553d0489495fd1daaf903ace5ba3549f59bd64e1edae7f)
(k 8 5 11 0x6b959962d45a9eca0a3aa50a5a0b74528a56e8a58e8b53d94e860e33512537473cf4ff4325e21552bf1021272c9fc996eb2d86244dd26a2fd23471221dce22d427dea919394c23af54091d5e865cd522125abdcd3e7f59bfc6b8d507b6ab5cdd1ae11e971ae7ba1b9dea51c618716aa62555bb17958549acb50aba38a52ccee7f0c35f8a31467f6bb9e4a17a659fc8e8bd3d8ab14a9114a3d9fc559223f914c74307b5ea8ddf09))))
(br 130
(k 7 5 10 0x3a992568b315a97488b52828914216ac959dacde2ccd5a3c9c6a86f3fb5c172852cd693f895488a1c4c9325c50a7e7a9ec1bd1248acd6aff17a15a715a854ab4112869ecfe85126b5a68891529315a3fb0e7ee7)
(k 8 5 14 0x37a7f1d1ae16a890b5b4a5e5e28c4ca240eab53494d132893fd0c5ec6427592324ea3248510a975ecd5cf0d23a0dd2d4eb1d12223c5a9ed3ac9a69272d416b2f408ea9d0e747a543393a4ae6a855ec248e9ea4484d586f598845af48e8de63042c651da5b0dba1aa5edccc9598d511d77bd46189993a3259b2c23cea894889a89c9fe4ad51195050a464245261fc913d587353a891214929318c9d5aadd2b4428978c898c6672bdb48536323d50ad51de47477b54fe9d053662d58cab444e32bd90848ab46ab740f73510367169a1881b3caee6b310a474f622415a71a19ed921669d1261fd66510cb4e95a6340d34192590453fd3444b9cf61ce8b23250dce7b898465aa97034d0d2e11da1b55ce7b3191d232d508977b9d26750b3409d224cb342af56aff)))))))))
(br 137
(br 147
(br 118
(br 86
(k 8 5 12 0x1455045bc848b97122b29618487066b11554a4e834306190a3b9089f30eb62dc8aa449f4dd342469a8c8b76bcbc2dd310fa4d8974856e9f08b2456ee74c84f96cc15c83ad4ce70b72f09b9797c21cae4c65e92a5db226239e9a2154597a5ca5acc345b8b7988c339c9e8eebda1899182b927b29252264cb4badc9187d4baa6ae2844c4ee492e43b879539bc52c7c8a91561aa4b608b73d1c3296e30c73add4b4348c1412ec1398c112e4509760a1cd612a7712a4c4f2429ad6e2548511f928a7b1897a3a1c5c94e3bcdcc613a5914e6314d8a8538873b98e4ab92d821e4a796c8a6c54143374f4c6c3023e6f6aca48aa3225e8f4d2badd22f9)
(br 107
(k 7 5 9 0x9137ae4979f21dc73a4e9a908fe28b4d2547f5cc945293d4a84ac7c4e92f103414aa4cb62744c96429d1c4caa66f3fb547c8fb2ad4a245720ba6aa4455a94558853fbe5421dc5585d45a443e4549aa6b229fd2a504b2c1448516ab045ab9172f0998689f82854a2d220e73f994739ad4a29451e428b0927342d3512b7)
(br 79
(k 8 5 11 0x5526d2f1bac104dc86decb20a37a42262e73eeb6b714a1d68a56d2239cfb3f83a90a7f14a1cce72acff5760860b0a4922a7f123a2c341ad2222afb3fd359622a7f06f94adc2dd42c36a82848aa168a2649d5c89b13a4296455c7e82f923e2d83ab04a53fc164b711313c887a0873182265aa6b12eb7ab8d5116b74883e9aa8b0b2e73f852b045c8ca10e979f532cb25e19cab608ab659fc4283fa15321d442a4a5f73921116894bade1a2ac85097218fecb03b916b732d0b4d0b93fc960b47)
(k 7 5 11 0x14d09722d7f250998f899284fec10aa284c311639afcfed51962143fb048a215cf0526255921459571fd7239cd99789913a4c92ed909d264ab8a8a1265ba7f65943294a108a73aac738d92f91750a5d6f0d1363e5726a829a9b7cd6d6e29a0bea797c35961dcb921a0ea1ce853fa869a22ceeb701dd332f05f4c956465583e9acb74bb2c22d6e91b568e91))))
(br 108
(k 7 5 11 0x974a8cb4ebd44bdea4aa64102b586be44c8f9928b796a94275668694116a2565b0574840ad440a55963e4b32b09596eb524af9868975e9d4a093a435861475c62b0d5e85c89b82af56e04dacdeb2912a52c15d212d3ebd40ea9b7aca59691091d0e82978949d62a5942cc9b73c8c1c5372f86897c344a8e72550e2547549c95f2ad)
(br 138
(br 86
(k 8 5 12 0xe90b65ad0c245322e57a26d930d08164932a194528ac91922ed0c31ba4c22868b1d5521ae5286f2f97522204b306f4da7c5448b74b9d6b0507d6a863978979f6ae2044a9254bceab91ce4d9aa26e5e7d5a843ad42ce39d374d5acbd22f9186a08b5648b3d0d21244b5948b92444b9362d65ec9869532e44f4fad51732f095438d730cfa2472f5cd5c97a442c88748a4a25c9b97ad5f29d0c3918811d28b5a8c948c43b2c2f871459313ab54294eac32d890b24c302e4c65b4c8991c4b5648995ecbe1a5ad2f0ee438f35718691081488b992886d35471929b97ad5f2a7)
(br 106
(k 8 5 13 0x4b4bd25b7130224a59f269db489fe04bfaa7695ad340b32db5d02534ea116b514d4ea454f23131262d7a18b75c68f29026b25325487d0fa8b0ba5e8bd3e97d221229b0c940acc22ca6599f56a0c948cb4bd538a9534558bf17a2d4fb0945a444fd3d2e8e9264fa9f03ea443e8459f5d29f5ab5cff050992467a2644f95751c87a6ad45aa444c8b5488471bcab4f82da95ae7f3e8a5123a48a5a0a5e8121c398b36b9f44383aa9ad74089e9cc3bd26d73eda42cd3e28ebf6b83eafc59a7c2057ed7ab9fc97838a7e9a213490714fd3447d3f3daba449483fd5e922447d0feb3a6ad53af9)
(br 151
(k 7 5 12 0x2744bb245289d64ba46e82adc47cda53a29d45053954df0d64a647c82aed2998690d5a51605baf957714f9fc4e89d64895055a261aa55b92913a3d45bc254b4d7493d29a7d2dc5596e6e85d1f69b670bf4f4fa6ed14528e95a69b0d21a52be5321ac5d48c98c3455add7a9116e7483e536934f8bd1d25ecfcb4c3486be68e2dc2dd130d6b824d374d12953b2d92b5)
(k 8 5 14 0x4f96ca688fa753e43428ea586cac2e53a9f3fbe4435f22f69aa1814b477cafc3e97ae721a6e8fb3a9ae1d4dd07d3aa94a673ab92929b0512ef929a1734d3a8a3c342e4810a67d49d35f32b07e459055052a47d4ad7181374a24593d435269f5ab042752d4f85b2d496b244c8b564b9c1fd6a3e87f9684bd5d514ea7dea153738399fd3eb54b484848cdc7d7383fa444581cca27f4f9f56b4d82ba429d2229c1d5229da685354eb51092d6a225cb5244ea9d6487f0fa6e93a3fbd41fd0a4ea44a396a4253a51dba7516a10b094eb26521d49f17e7f14d9593d64ad60acb2526e90d529294150d21ad75a84588755a94b89f33d1f30d488434399dccaa52541dce622d221225f738770be9155d1c4593e287052bf2d4a90d1134d18c82a1a5365a8b52b5cfeb7))))
(br 143
(k 8 5 12 0x28a13eb752b742dcdd3565b0909f27a4e99d661fdba295d22822ae8e4853edd5bbd43e85b5696a15ab53390d17ae91922d8714fab54a28a5ab5416e4b4359833a6e9f21a2550d15796a1abf3fb5cad608ad15ab515a2b56a6719256b2c2d42167ad76a996b310d7485b56a954e10ab732c4890a5d0b52ddaf4107f1965b2452a3ea7c27cb7a296660c35130516e2b531262a7049ace525b2ae51c51d3a276f75f989fc16e9fa08b794a45aa28e48895216ae1ae7f53b5424416d22b56a840ad54ead829398685fa4c539fc5b3550d27216e9fa0b7426d6a12a712d926ad15a1ba5513e5c9c682144374ceb90d751ca227c6359b54fe51d41040d06bead5aa764af9)
(br 148
(br 78
(k 8 5 12 0x85262a52cc750ab438fa21c7d5a8b494738c247d3f93726ebf48be4359573f8989d42ad0e21d6a51cfef96a89921275658993e55add0b532cea262754c815683311666b9f4388d798859a7c2feaed73e9fc29d420b7571866f26d7e916acf45292207f599ba374b361b56132d1aa598d532cfe3a56a296a235421dbacb1ba7f24632dba3f87fa3cf4ea1aa84a9465acd222cc5483a2cd22374fea89390fedd1574b9bb3d3ab2d3ef5)
(k 8 5 13 0x97488489928511345a6bd404cace5a2d57b5b1225297a1926f0fa9b5ad35ea0b56497b3182ba43e496a7cabb5e0ac12d62f5360fb4d8485fa144c59296c254a26c134bd3f94d5ac25820b5b189f1ae7d2dd9d66145215320ded74a898a54912ecf4a694518251d6b4d0b3b4cf6ae7d7cb54978911de9e9665b07d48ad5f226c4d96655df2d528e1aa6f1ce9b98ba46082dda5662cc73a6d6b4382ab414d91966f5659232ccf510a4a8599fd42f96a8cb132528a53f8e9059d3466992952264bd432cbe35c855986b122854254ad59693125e4bd214cb257a0ee43897287233796cab9312f8c94bad498a0a245055abe55aa7))
(k 7 5 10 0x1050852f61a2849197a64c35eb2f0b5648a6d05ea0eaf510d5356ac9978851863acacc982b2c618c90b6990de5710a1c5921d532979786496c2652f4130e0a1732525f0d7cab45992b09513164a2d5a2fc8c5a8a1265ae64ace0a2cd45147a28489bd5a2449ca8e7f4e8599bd0b6b1663265f491424a90a1223fa83314e82898d3756d5df2d5))))))
(br 159
(br 91
(br 118
(k 7 5 9 0x5144bcd74326f1f23e1bcf6b92820d742cbe7a0a542b5c8ed0e428926e3555621c970de7f35a543c92a19d3228e8ea1c4ccde3e1cc24b454dd0a7924a8faadaef925a284be1ed378f92524b471fc45c7c2291f9ba15af05)
(k 8 5 13 0x6b8b5a3c1452821e4a677cb749eabaa28fe3a5221fc3aa2c489bdea3e5ba20a65116ab0ea7cd4c53eae3f939489854a4e4f94ed6b1d23a414d71f31d5a87ccf44588b829952209584b5c6e92a2f4f947e3a6f20a3e63aab3fc546e8ad5c83f93d35cbc9eb744bcd6ada683fb740fe6ba69854a28296d9455a44505eb172ce488374de559acff2f5e896b5c4b6871f828ad28a950dd4a84ac7d5a611af3d12a7f6a8950d62452a79123192242b452a463226c1ad1f3cab425eae34a56b2611af3d18223e7b568489ed7ab98ec044e48b8eaa10ea9b8e8414f61d5164e56a5581ed231d50c7d4a0998aa6c4d923055e85e93743115a089bd0e3b1f11f8a93d92be55ad9))
(br 118
(k 7 5 9 0x474cb1af2523a809018bcbc355ae35d174be03430d58090124aad3562e1fc569962fdab016e91749445e8691052b55ae4706ac062e17ed56b9fd0b1922e47d2d609199787b0ea21566ad035c74498bf3dcbe8a23a7d52b060205b358a159c7c8b8ad4044f55b438fb045689f0d6ad8fc960aa9)
(br 108
(k 7 5 10 0x1054acf4750757a8f55f88b936915ecbc22a8fa950533896c15222ccbd8eba41f5ea7c89d0fe9d91947d0e136ff55ad63acb1969294a4bc8bd8d012461c65f155e82f4a5a1c7c4857a464bd37bfe3a1253abbc8ab2df2ad)
(br 128
(k 8 5 12 0x29ab93f9229d27a4f6be4f4b9a1bd445d224f5173faf48b97edd0ab9fd3d979090fa7f52826eaf2f5e89f828752f4565262a443d0c464fedd3a97a9528654a963ac10b997a8248592172758e8a092f6486f8ebfdea1fe870a93e8eb1d6eb2c2465e326421972b05735cbdba8292f2a4b350e3a122bd232a514b45414378a559c762e4748ed148e91d65aa482864a0a9bc8d17b28326b3372a248c6f2466b4dae63b438fab46b87b4ead22b31d484c29e8d725f691af3d3f9434d915514a28992969a35e3a7f0fe07f97ced4a2cd5a4752a611432cdfe6bcf632d5)
(br 143
(k 8 5 11 0x274f515a60a949e8912d59656b2453af45593654d522441eddea77ab54928f6496a2354f5a1c5c0ad5ab2e2a3542d5ab150ad6484ed1cad0879199d6b2577be41ae959e8b525a9f2867794396b5d82282894b4a18f6bd74855d933d0935a8ab488969c5ae1f496a9d92ef2c229e7a07faccf5176bd0daa16c54b5427aa92dc949b97f2d4df4316a1ed251259196dde05b3aa4ac95492d16a2dcf686a756c1416aa79e85cad64a4f45ca7aa90ad54c949e93dacd0d8250c792b2c90a1d667aa96a85ea2a4c4c2a71434aa25d22473908748b249b87facd0c3a9579eaa42f686e97a9533040875ab2cff390b592bbdf31d)
(br 138
(k 8 5 14 0x8e8c909164a6dab050354ae4cd3536f91196a8a1b5522136d5648c9286997a947232977ccbc4892f64a3a13e478c8b89acc91aa1aa936ec745989f5691d44d145987b6a88965c8459912915491916a25eb50576aa453ac91922457250ca1a4e6e3052f1d4d82ce4b570c15c957354a1b2d0f1d0cb5584fb04b307539956cb23d1cfe242c903db253a1364ed363acb26250d2213aa90914ea6d9226c1d67aa98eb549083a964265226f6594323a9b5aab54eff242495316087d14e82cc5aa098b54eb0514d093abb54faf99587d524ff3e45aba5223a63a12590bfc488875abe44b9f216c973e9f6931f24768674a9d5aef0ef065399feae2a47c90a7f52827cba8e9fd6a1de4c4ff0509f2d60a6174824ddf053e4246ef829f2855689f0fa912129d0f977856d16324b4f9474fe611924647f7ccf5aad7)
(k 7 5 10 0x64bfc4ac14285eb2f0855989b09b7fc756acb19226d438e895495f2085778856bd0e0aad05b1326f9891d2a54223a7b325662cdea1ed3107f6b9934307b50dfe6f0b598a6c286563bdae858292f09d55e62ef1ae56c65f2d5)))))))
(br 177
(br 91
(k 8 5 14 0x2ae3aa53746b86529a0d729979ce678ead439d2f52898c167a0a574b9e3a911437a860ca52f1f6ad2b71da28cb3ecd74885293673d0cd7908156d782a54559367d8fb52c7425f454c94390b751206aa86dd052a5eaf1d94d14529f60a58ea268614ad59cc8496b5c7a8571eb5196967a2cbcd70125e2b92f35cd656c4c43da868e5f08b2168ed706bcc6ca2b4fb4b525a7c5c7ccbc4bc874c92f06b4290f290871e60b31568474d7170799893e215af055084f9d5292524a63b171332f449268a29e2963a53c25d5b5ba6c5ca183cab4994d89eb5c4c94aa2d0d1301908a78fb1f74f8b91597d6c55890a84f625d9607390cca3ca2c508b9739edaf4748bb47389c8754d9171d5431d5a85d1eae923b25122202909de5b615280e32f358a545687015e92f23a8ad0c52a4a8abe55ad9)
(br 151
(br 77
(k 8 5 12 0x968e71d2a7a68936eca453853a453216ae973c542662ad91425385724ca11aa173454ccc66e0b58aab5cef9042a6496a2a2d67aad0994885cbb53d4b42ac555a63539251d4d94f46ecb421491538c92d4769923255a7573c5526142855bc98b645393173cf46ccb429d322659315a1c346a860984fa29b4514d53c5e8609929aada28c917a998aa9c5343255b453aa4c182ad132850104f6ada69d68a8ad0e1b01)
(k 8 5 11 0x6050d21a30367b4a44748289ae7b448d617b5d4354eb52c2d913a868cb809156ccb4355426c8a6a44d580852d34d9968951322b4dd5ca4ca6a02539314f54db4a444a55a80b6456891498d55395d0a7b3d35f2b58ac646ca4a3753d94822c8f4728e294529d4fabf19213e67b39ac27b435689ed0daaa78a93d1bb291921ac6ecf652295b32d2a294992749294cc55ea07b1ad33150cb6e856b262b6915a608d2305dab90996c8dd4748ab268a95cf602a9))
(br 101
(k 7 5 11 0x4552a8ed0c8ec3498951262474b5a19d62b051da4c6c21b30d9ca32f92721bb1d29a29e8224485a4c56520bf1673d94a43471b21169f8a8d92a2365160ae3dd0ceb15a3cdc429aa15b45a68bf2529ed0c2b4916493d0ea7b4ccde2aa75488eb74d53641f25a9d5aa2cca6ad63a26f1556a9e32ff)
(br 61
(br 77
(k 7 5 11 0xb51010f949a44ae4c54ed523a948854165a2d5010755aa021d5b30d9c9054a46496b2b20b4f748ed1224e890acdda3b46b6913264942262c93a9433d6423243ac0498a9c925acf5aae70a73b8b57d8dd4a52128a86ce4a2b043589d13ab337b5602253012629282acc52586ab49297a751f7211426aa45db17)
(k 8 5 14 0xa71a4c124a496924a672ff1b2948869265a35642e724a24d821aa929a643170c18a84eb56024b60ad71fe286ff949f24a4f9928d9117929be3a0bf48c554a15aa73e49b8f9305ff150ea366721be2e60c756a0fabf45c5289960c05ba1436c91d8b983015e915495da26f210ad1673929a2b642b59ea9c24e6e5a8a7a2be4528939c849ab442a948a8853b8919543aa167a999082da943ba6416d4a4f53255a2c05ab191da80860856c564b570c15fd1c598a549cdc3655a44a9dfe1274529c415da085a2bb442c167ac1059c162ae91da24c9d599150b39ebd54ed573856a85252fc989822b64a3b5ab451d22aeed22582fb29e3b54e60ae62ea9))
(br 51
(br 106
(k 7 5 9 0x37be57f3745c4c43cacdce29e2f5f25a6b9fe4967a1d459a6c489da351ae7fcf6bea91459b85aa9dfe294a6ce44f51759c84b3873ace2e45d399b96513339a3d16031902fe63397c8f91f2b50850d6815aa9c829ce17cf995a4e2aef)
(k 8 5 13 0x14798992ef1724e686ff13a6c973171459b84cc062e4046cc763223ad977882c5c455aeef3fe4a11582853bfe52c922eb324a969259ca1a1fec94156b410de2cc4b9aca724f3e25ca710e4b9ac2d54e937f89377c741af293a9016494a5fc7688529602611aea8cf566e7a1ab44b6ae26d43294739fead3768a3fc9b5a87fb743bd0eb523a3fd524149b50c7f8ff8c96e8a39d6a938a8a512da1c141ad5a50d2a0eaad28695498a952894d0c52c668b1d8090103e9ce8a2248582b9cab8bf1722e9b76b04429364adde2544dab4c253531448ef8e84e94e773ec7a9fe73a1453c643085aaae938284cbd62e9b948812b456a3aa520ae72c282ad5b2e9))
(br 161
(br 11
(k 7 5 10 0x775293a6bd045a8b52cc52992853887ac5d3611d52a45b24151d8aba4809da24e820936e9d435926a5115768775296112673bb4eb450ff8aad63ac127224c6b8d760c16523bc8e89d92bfe2a768c10c94e94a311174dce602d5)
(k 8 5 14 0xd70775293a6bd041eb4d388e71f75b428fb39d362f44154a916c8215af054762ae91b245cef28a77b252e45c5162e205433759871192855286cc9477cb486c847f8a777882cdcff24aef434af15a08d91b319283150fbb3a6e325534505ac56c26ebbc7d92928b21808b9769b3178e882da435ca7378c9389290938ece4eb3d09ea652e0ca6326294a7a969f4829c5263649ea4d0eb30711926149a95cead12d1da47442ca4ed49b9e8a39d3d1ae3fe3b155ab045152180835a145fb74388c942acc389865224a2ce0a5d0b3a9e4a82ad62a1669d11913b257fc5459982909ae2ce6e0b6b330673013b9052724064221d4240582e720ad7157166a792bfe7ad5))
(k 7 5 9 0x1171d477877a949da0b2477b5c506020bd4b9bdce17a7cb65de09359bfc475da9b14249992ef92ab424ce68b8b523abd14a9121a2963aad6c8415269b35c98bbe2ae90b31cc6f739018b8e714f17af8ff4c4d7125498a77aacd522bf310d792a6217ef995c55ded5)))))))
(br 91
(br 57
(k 8 5 12 0x1f29f39c42b5c4c4cb4b87715a86c7d0e4147ca9b294288535e5a0a112ead3cd6447e8e6b8ea999083ac744c8de73a7c50932d73fbb432d42294869d6721d48aa6c1df5b1ad6a5ea5c3b8758fa963a1ec9714a4b86b4cbe55ad907f3b9020f30d0eb1f0f66c95a814d8a910ead4b8bd304970429de3edd0e78a8ad4bc845eb645c9219e9d439e2a1dd176e9fd323646c8d918e3e7752c041cf055a91f8688bc35da2643ba1aa514ad913d949d6721024dad4a68ca6e8439963ea50a28d3175a964359de3d5528b860c1460c548bce63e758e899242265ba750ed8684f5bb4121ae74ca144369aa580842bb5ae89)
(br 33
(br 118
(k 8 5 11 0xad32a8453cd6750ee509fc0d675508fb3b8ad3ee3e87202404ee1acd706535cd6fb3fa54a38a91f2a12291f4390d26f1f20247d0f2913e1edaf2d248d7099359aefb0d6e73f8a3a646bbec9489f264ee3742ca5d370190a1429477142873d87525e1d67afb25e97358a39d5b22148f824a963a6bbecfe21c9f29ad7097474ead98a89953435e036d2b61edae1ce7529a42aa44c93ba6a96037b90a245a63e29aa54b4868f91a54a534eb457d87b26d21738f9224154f65e865a24ea4dd2a531173eeb626e7b8f9dcde09ec36b69b4b8405153a9bc254ba7f1965c9373b98cca91)
(br 108
(k 7 5 10 0x1f339117408893a86b1253a8b52e089869d5371d06711f4cc04ee061739ac0ea7b77a849b9dc2850e494ee9bc7e3aa508ac04974d94a1dd321bd22bd12f3584de83150df1d8f8a9a5c4c9224bd2ebd8684b9c49111f48848a649738c55f2ad)
(k 8 5 13 0x3d5050a54168a20a9b9bc3414524a647d8fb3da94285373d9d6721f27b21b234fb742e50e8291721df60a1c16c3239b8f916a164d6871234885c994ce75283179cc74434ea6b8a58e89704a4d23b262e72526533c7450cf64ab5d6a16acb16a9b12a1f30d4756a1bccb9348843bec35b9cff150974389ea644ab550a455022b49915a8112d608fb24623a1dba4ba542f4ad4b8992b5ba85248bd2946ba14528a5428ee421324db9c4abec45e5251e5e9717a194f6195822529512a25442a65eb396e84295a9b45c6593635cbd2e4906b1ba9b4289b17a48e1a35e9a6ea16f72117a1dd0d32886a6d2e913a84ab740d24e62e996e86b12a6552bec60b9cfe0348ec9b8ea543ecfe2461aa512a252953a847ceef5095379fd3206ba6cbc8ea9b2152b751301)))
(br 189
(k 8 5 14 0x21b1713654c744ba3e4d95b16b1f9c89125c3dbe55ad929a39c9bc7e3aed276a08dd9c90926dce0bd7ac8c1fd32dd8fc041ac35c04264d6c37395924701080d05ba7caa64e444a6e46538fdfca98a514aed3188fa843f8638fa44f6d71de27cd70f64290e4bd3e39e3a214896bd148e9af210972e69f011315e94a2427921d5ad9358cb12f4fa026b35cfe1727b1aac10fb4ab744294a90835936fb21f260eb373dbb4919f22454ad912a21dba3b41fe7a7d89f3d4679320a6e90e6cc8cd61db314d850b74378ae8522ea53da263e13)
(k 8 5 12 0x9914c1b22d54a631daab3b8b52650914c5f47080bb69a365de15677091a3d365e5723a6b92f29e6b8ec3b9295689721e3a225ae35e5a49768dd27a971363d90d3b51257cb3cbdba15d3d27a634b9260214ae914b01076264975e92d52ce48bab5b26b29e1568915629b74ee7386b1f218d0a2adba7797842d1dae7f1aa6e84c92a792d6a223a9b7d8652d4a10dd0ca646306b7d9fc6b86ac5c37af5227b2292310124512531238e8ad808ad7cb650e4b4d90995ea3b150752be99808f6dd23a0f89b29a25eb1f))))
(br 119
(k 8 5 14 0xf50976b9f2ad20a263397cb54595ba17b1d74921142f9568850fe5fb7448be5aa3a41d4a17a848a154a2549d7cb547cab54e0bd82ba4529ba25d7a829f2ad07d2545fce5f2d549ca414ad59089cb54c114a27512c99284e57b651ea4e4f5968dd2b64b41272325ead58b889086a52626eaf4424eac19482f5d22f5aa22557313060a2e6375563067b397c8a50ab528bd6eb547c88bce49d7dab63b1f0bd748bd25aa53e55ad926216d8619495ad5d212a730b6255cf2b1f252b5c0eb3d5a8a0cb52a157296ea7c1d6521cea092e5acf60a89608928989cceb474746b93e35c4d8993e8b549a7c665240fab5a4cac54cc48eca4eb052524f63e35c9e90a35d267d95be5aa1b25d2d45aa5a2d4e91f32b7389d4b90c2d5ae4863e4f5f63e52e7311f7c9292d45abe54e3a43a8e9b083acf63f051ae4f63ef94996d5b15)
(br 84
(br 106
(k 8 5 13 0x3b451cc94e8876e891568ad82c5460843a9c93598736b8a72cd050b37383facd0eff8a9da0829ed4e23a4eb2459ab50f2510e98a8428b1548d5a35d82758f8c10a743acc39b5c29cb38487f0fe9b0f66b07356acdff153b41669313e6b9fc2d923539ec6494e59a1e4a48d315092323a919ec48d5ac91da6bb04eb1f04d4c1d55a3fd232437f4e9090829d4b6a7073a39ae7f20a16d377f9af438a9da350a1136c1293158f8b347dea1672129a51c42b267626d433ac55ff3d)
(br 118
(k 6 5 9 0x1014948ba5e3746ecbca2c8602454c382ab44bc52c5e3a14aa2a6f1f112514d74704996cd6ad828349718fc744be932907d5289f4ec7f42cb602c1)
(k 8 5 13 0x25c3d9fc558ff434a442b247da52121a3bfe622032f4a42a72f7fd34fa991d212e8926596404738e73a9743a84f4eb152e89b49c758305115a188ec548ab265e1514a62a7512f42b25fe225d24acfb14e8a92b3d101978405b32d456ce25d1525217f4d8acbcea7d1669d4cbd48088fafe2a192ff1931f35c6c8d64a23a7d4548e91d8aacdd20fb8fc748e89f1aefb3fc54829458ec0582a50fe1567f6594a51c95ca42ea8e94c5432df6097d1677299ec0532dd093a29292764a23f0119692bfd291257fd362a3ec539e52514e35d259091f3ecb715649291013e897dc4551ff3164a531506b608e74de8626f458fa7a485437f890c0447f13157dc74ea2147b0f29727a9923e2e3153068a751827489745c3dc7cd69326274a2e5141d51d1ecb7231920996596ceb158fa9e0aad)))
(br 77
(br 106
(k 7 5 12 0xa70eeb31530b3648e780cf4277b2023247f4c44c5272b73a2e1dc989498aa0aad4063e730af8acee7f8809019cda5ce304dd10173cf40eb1f24e6e3b50148dcf7fbdd0c5089dc5459a2a3dca48aab4ed14e24d667682fc87058ad4c989015984cc162b3d7384051d3fc55fe424a73b49dc062f6d)
(br 86
(k 8 5 12 0x2024a90d92a6440445e3eb5869211670d92b240f70d3794e23ec91ba8ba4c4ba9d0a40447e032d4aaf4379221cc714a94329d2512b3d94e23e7d49ad5921829540c74144910de992628fcdcaa1e50a47480c7e42ed24a0ce468e881365fe2bf0d3a5ce16b5112e9b91da1bfc808b5a8b9c8613f3b1275f1daa8c7ce71514d7388e94f23126c18f873bb473853c8e3f3722e48e3ec9a2833a4ce70b5a8c7e2b0511d828792d49891f5acdc1e66229d6ac93d93725229b0d80b252e4045a92f0d22e47d29928bd6e86eca51f126d98ed0e723fc8bd0e420f7051b31d07b47686ff21ae710d47d6a23affa190c32c578f9ce2a75)
(k 8 5 11 0x364a713ac9047326f72f049364ae1566e9dcfeff1928e9da112c98286493e43919010ea5cc744156ac920b438ac7c2563a2f4a7535ea8285ec745a8b55eb9db213a4356ac920b318f864c151d16a21ab52769d64b9e2ae91053385ece45a87349c763e20a9520b2b0bf3f8951677fca56a0ff94ad4e71d8a84fc144bd2abd8091d10b0123a4149da16027f76b04868e727b2b538c91663acae2a1dc75808cb20229b01bdcbc80d0cfa1972320294c5473a5239e2a80c152a1cf153d49122e0927b53b24a89ea919518a983015e86593797c05da3b494a571509b9dd2f7f87f272778bc05ba99)))
(br 63
(br 161
(k 8 5 14 0x5ca533935c0e77aa1aa52f6726b8a52cc6bc563ae9166156637fb2c1edae4067245cbd25aa53b8dd2731f166d79eb542e63a1731f8b9ae1821830d2bc743aa4a43673470d5a3b5c30673175f8d74b44a99674c75f62243b5aa7b1299294186da460ae5ce430dd4c873a95d2252a522edd6a88fbfc6e9b3171822fdbb293a8dd3ec6a94e60b9e3a45c8bbec60b9e022cc8e982e76bdec1ba21b41529ab178f8166f54eda42fceadd948dd12b05156ff23e8aba482a2e45d564f5ced507d24d4a4551f4a8b522a619f4a12c8ed454eac18e8375324553aff24247e2a73b543563e8b9177d88773b06020c1948d50f62eb060b5f0a56a84a94b0160b9dae5b)
(k 8 5 12 0x509ec869ba0eadd94821d42b50ea20443e1df29522a9d8e850c741d4818e93e9582c7c3754227c7ca0451c5cc762a754a80ae596e9d4c39153ac753aff0fa4a89535d125e81c4ef391058fabe73a7c18e0ad752ba41756a404bf428bd3885ac7442c045aa2a7535cfa0eadd0199cc0b6772ea062ab54f84f9293eceaed50847e3af90ea4091f4f41d31f4fcb4bb050f294b7480af52a2541f2878e93eed0774acb623ef91dcea18425b1f2d9dd3f1517f011011f28521a1ee8f1f269473eb5d4ac10cb3e91f8697a0b34d27d0135dda0778fa4b0d9c842ae45ecc44057a76b049c91f6b897c04d73ba965a5c465c34730e630ccb23e77b8a7c182f973cac96a3e658bf0ee4ad725b97c062a4c50107780a52295f31f1418a8aba3829683259c89e8ef2f80bfdba99))
(br 45
(k 8 5 13 0x2544a4eac18ebfcd7091a08f61330d649ae1827545c6ea46ab0c13ac563b1f0ff8e9ae3a474aac6b0cb6edf4ad1ff1d35e522ac7b504ad0b34a5aad7246454eb1d8fa748e9ce355ae2545292a44b04ae182a512a6f35860b5c4893b690c13a9de3f011254c8912246ac0447e468ac74d2354ad2e5ae202992028aaf52aa70d51aa56c94474a52b64a4e4eac18f84962f0d41494a42d5b48992b456c74b3a132912a609ab016e82b42b6a73d3a85c9d63b1f0953563aff15a96a521f6ad182898eb5e2a93)
(k 8 5 13 0x4e4d915b151059e87ad9486d06731f10d5386aa748ba0aa75a9b3251724060a7391f20aa76bcb4308577f86f6b855c962e40693291154891f22ae9448cb2cf151ce354ea914e83da445aa5c4ec7db31d1ea5265224494b24cb24a4363ead12d3edd24f529659a43759635cff4355a7bb284ac7c4c91f868a52462a890f69d1178690592a9e823d47aca44e9b3254b5ce13b2524a494d791925a4c546bcb5aa252910cb4a8e9488cb1d2918aa24569678a86a9d5229d10248cf62fd223a52ed98e90c0bdb28ff17a91a0c7c86b6425d5a22edd848cb196b6a45eb299c884893adca42952222f5b4990d44c7d921418688fcb5059193d6eab482b0490b560256c53ca41ab1790c04658b3244972cb646e8dd9ba460a7488a74a9265b1f1823ecd530cbe9d6b61aa916ea4e3a113051216ac05af7b))))))))))
(br 139
(br 81
(br 118
(k 8 5 13 0x1f47b1324e95b153042150e085269ed3210b398cacc39e861ce55a4f4306f59d2e3a24a3cd2dae7f1122e522224856badc408ad13a569e62a2b47942a6c8f85ca6d5a16e26e4e8fd0c529325b8955cc95af05042ce56623c4788559c166a254895b840ce4891e416681a19bc9cc8d3616f1d056b0456accde0fec12cdcf45165598b31129b73cec9d93b4dc8eae246a71aa2463a56ca733e6ab31825387b6b8829f5667f0fe2ce4a13a950c14369e8f9ccde0fac13ca6e970109512a50a04ae4bc4ace63e2cc3063a1944c966a525672670f6d73f86b9fc1fdae454a58e8fc4a88925672292890fe956b87b23a3dd6c4aa24256731f48cc56efb)
(br 128
(br 171
(br 86
(k 5 5 8 0x1251157d8a5599273b23e53a424ea2b1d10223f156492321a7b53a6c7d9258a9823654aef)
(k 8 5 12 0xa509960a0a7a84cbbc73cedab4d1aa50c3f96677b9c2256e64bec61860d0ce25b96d4a14ac123e1a5f6b74ac7482840c54e25b8649fc3f89960cd41fdf6b732c345987f60859b5439923498489b35477d9cb70b79a8609be564a4b99873526aefa5896ea24c4d8b33fb54a79297a9293bca7cd6cf750a532847b0e766aa1b391e897a0464a4c3bcb6951b27a8a73f87377d9c59a8650c2c993514d84996dde3313248d2a2dadc0b6931ce7f478a0d0cb7b3cee2a194328de11f3564c245982ba3d261cf432ccff3b42af48a90d0f54ca244ca1b152966a07147a944dc8c9dacc4492b5989796d4b0d9c82ca9c4a63ab30513f8ef0b3357aa640ce654788f96d66a50c31dd4a4543ba94fe23a814db264a29c9cacc53b0c8f915a19092726f599fc378793d891b24379395463eb340a6c8a85b61bbdaa9d))
(br 177
(k 8 5 13 0x7d067d0e0a455de951de23a9b5988aa46a72cc30e46710a761bbd3211540a6d929d091c95152cd022cc8a94e9b64ab424cd947864c35ae0facf598c32cc3051e59c76324848eacc8a8c143cec55c9424e1a1ae651aeaba384ea726561cd5193896e3041b2655b927431b249c95dea51de328998a8fb5b89319ec10cfa7c846cc568623cb726a90a2a39978a52464d9de9d1de8510e4dc3672bd04796443778c90b34088ea0592574d8bd454b315a4adde4dc8d4ed5)
(br 106
(k 6 5 9 0x2cc23d86ef1021dd924e52310939c563e9b13a35e725b5091365693a7b91884c8e2a59a9c1657a4d89a945778f6738a86b89d47b254a14a454fb4d608379cc212794ece5667f)
(k 8 5 13 0x1f48a9829522a4258242464c9424d1e59c646b8c93b9661aec13e9c43ed3b328c36491909a945123d92895aad827f8e897a7247e8651c85499c425f156093930460c543264b43329fe1aa50998a86493ba6c5430d0252c76a226429c8f61d466a0c39ad348111e47d66a59c877853c8cb39abd43c96681136276b98ab2439cfe07f328e28f6185b59a964a9d17249853c95152cd0222b1d14e9b648476329352ab44369e2949b4563a0ca7f0b39aa2b0915a4252b1d1321c44c9f54a0ff3532d35821a486c5447832b0e6a8a8e48493b4d45330486c551e23a4361315539fc64833d9351a1a6e5e14a654ec23d4a12aa79187f59a74164a584936a392377a14564ca9d8a699455a94fe4dc3672bd))))
(br 138
(br 125
(k 7 5 11 0x3649393b434e2931294092a4754b15b274984a63ab523a4a5aea53fb0427526275125a84ea64b2488a5568c36487f274778953f8813253a7311f24e5f3bc77a454a26ec94e92a898eba430d4a102d78680ed023bcb53d994295d31f8e8890bab505d40a5410a81a6b5cfeb7)
(br 134
(k 7 5 10 0x122244fa2e5350b39d8e2914ea642251e30e6a3a49313a712dd225687b16f2f112409619aba5aea513661840a6c4d94b2f885264b33597893b649b2dd223644994f2726d5abd0a761a6a4d450e4f2f14b09023eaf3ba1d04e2186a51ce29d874d055cae5f3524e295864ed4ba0d0cfe2443f99e812d4379410df2f40a7453ab536c9)
(k 8 5 13 0x96a46ef06b9f4b7748a89de5b9492de768eba6973713b2a31d1aa7da5c7c4c91249c939df631de4a8fa8915ab5749aa2ae3a5873549e772b06bbbd4a4ad7a1b2a525423f372ad6e4aa244096d26ce23bc77d35124aad63a55c3bd6a9356877cc45682dad5af510d7498e99388fabcecfb4323a19294d0dea474d50a76acb43251d40cbe3e50ca1c7426d4ed509b136a76a861d6e5f5123a16a4daf65e5f9589aba4a1a5a40b5c275d32b77894d0c538ab479d226daa4d45e94340c7453b56cf2b1d24be3e4745393660af42054ed50b947cee565914a33d7a10237a6c66137311d3439d91f33d6e9113a0e2a726d6a23e9b1fc4e89d5aa9daac9ab8ef1aad74c4448fe4754e3d5232adae1aef5978ab77d0c618a5274898e8932ad8226c4090aa76acae4f09)))
(br 103
(k 8 5 11 0x7107144b243d4de1029d64a6c4da46a716664859b6453d0ce23d4496463d4de814dd8c2871d7aa46475660e23eaad236b88548d4f2710d528595e8bd2963a112b52145ed26722f44be5664bd53648c44894a05eb4b6b864a74a58c99cad442af54f0925a17b351932da784756ee99b8968d747536b78f89b04d9a5aea192892b5e461255a8e95e94b496833528f279592516a7b14e64c34246821929b24af41fc91598915e83f8ab38a256a505592d49bd152b1d1f68705)
(br 108
(k 7 5 12 0x94cac12b3595cb426496a4e2c9fe56f51254c51214b5aa9c4e8a5a9d6a27453ad6b68903fc953a4dc14ba69c6a3255aacd022441233553892cd4929c5669d4c8b72762ccfe2dd3335053cbe5629d3113b38ace3ab55ec344aa4e92859ad447a94538b30b553ddd1fa199e3a2cc4a9c452add2305)
(br 148
(k 7 5 11 0xb52dc295ea464b5182958e85eb0c3055ba18a5256331d38856af46b8b54a9fc5691d779ae4486bc75822f9c64e9325a2442964f2f7a8c912a25536778cc5a966a18ea745996a193433d452982bd35cef4992b1eb27256968d77a8b323a64d45ab5b3bd3a3544a96b1d0857a992545aa9d06542af54f09)
(k 8 5 12 0x2742965af51667a84667297af49193ad596c24a18ad5e8c116e8c8894091956a965e1eb431af2509a0bd409354e10aa510243ad5121ed3a71a0c3435c50dae716087ac95432a2a184dd3e4b23538a1a4b4144c144dd425964a2f63213992a3243505a89c450d7216a814aa25824648c8a5275d22cd4250c286b2a8cbe1223df681032c65514993a7dab6b71d0ef2765a1724d6569d7a8b713aef17a64bd4136675e8c925a9b4eb56121269114ac90c94794ebd0b93d93149ab60a42492a94568b510238af566a724a2f438a65664954a9d1091055a8b752d14ce2dc5cc15222d4f514a4dd15928986820a95388649fc5e925649c54a8f14aef09cd0d0d59a9c9c8bd1f649495c268681598c952a743256a2ad4a2ab4329ca8d6d021367787796cceb50b748a96121de5b14a911f60a16e2dd2a8114aef7da263b57)))))))
(br 161
(br 118
(br 128
(k 8 5 10 0x24c6e99e49966910916a99e498cf22567211ce3ec91a14e70c64d85b59b567639c9ab5453c895bc7643571222b4c13183d9fcb32423fb55ae11959ab418d264d852954fec18ed2c0fe991aab311e44addae254c107f4eae63b3f022537371f5322a4915693504db3df71d1371ae4344cfcad89b678cfab98d6e1dc9b2769ac1447936ad60821536e72242a50a568a9218d50a992a1449ab6966f1aa4967e14a895487f0ff573b96d6745)
(k 8 5 13 0x77ab85b52e3e26f63988a52623b972992dcea49cb919c1d5728f73ce4529b22757226c49d453aa844491ea55b8a560c7429d722942aae6aa1b28ecdc5cd5c8f0f644a6d6e910a14d89b23e771398fc7696103392cc3dade4a2444d87b1224ea6e971f0a29d6b2795c92726cb953ab456437ae5224fc3d8b30a759da642992ea5c90a52addae2a440a6cb31223c9520df3116e3ca45727b09b9889b92b9d5b051396085d35c296721124ab3e3a9382a9fe96b70f64de3ac10ae25493adc8a88ccfd1eb935ab4a630456d5c488ad23b719bd2c1731d609fc8ca2a10aad60aa526fb))
(br 86
(br 108
(k 7 5 10 0x166a528a988a51f67f9ec52cbe9a2627b16aff948b70ef7daf47d9224ee46a5a0c543896e25c49e9b151665bd157b0d22a2f51f14a598b338d2cee29449a5c528b93d838a9d274b7f88f11e7725c25cb3a2af61b1d)
(br 138
(k 8 5 10 0x4743a3564e24c3bd5e76910a72896624dde14e6f2cc9393ad407badbec1ae6f82a4cba2ccc9169a693ba0a461a43464a5286a9c4a502b323a5393743536415de935ad8c54a42244408e93dad53a21b450b58ea763e404910c94d82560a5110e7b31ad54e434475f72123a9114e0b9829ec3e9293a875abc7536b549d2c132778f89124b454753f23a9fc7cd635c868e20ba4abed526b23b1f4e8c30a9a2a4f23192b524701064a964f0d539314050d192415de612763263a778abc746097552fb0a94b89510230ceaef7d83254aa786c9d265b)
(k 8 5 12 0x1bdba5151d499249123a4893a5d136598dd1036553893a9c8ea6d26b51864c5ba16b650b56094b4b28a2d51d51696dd49bec2cc9337a8a28a8cb7460826d26b55cc769648c64a947fa8a594c216ac15ca4e0a14e5cc7453d14608b914aa7a28a72e63b4b86c7c494c15c9293753f8e8931274b4ec9283bc967612a778ed5cb61aa2954e23b0d49d2c53e9a8e96f3f4889db549dc1414a97d3e9b25192416b229ad5a7c76422549b0974dc3416d829f852b24c3436b6571aa868c931c7c3b94a5c8244eea537586a724a868b930d4e4950d09961b76ae2ce7e6b172464b914d9290542b26f6132dd9c8c986a4e8b01)))
(br 106
(br 128
(k 8 5 11 0x91182a79fc4a83fb069f1d0918f91d539393faf4486462959224b2159a74538b752a8a608359f429cb34ec84622449d9cd8c2d92253d293f82da94255834f8e8215673909b278d629c6b26c8629cb7235e8591364314aa793b26e46c90b60f27f9cacd3b5714aa7929a3894a96da414a6c84246f54a96c2ad1e56d3609b91d5cd6911664d92aa7a727f5e93b12984d943fb043fa949fa5430cfe4d852b0d4f4f252a2ce5ba22a4fe9b2329e1eab39184fe4729849259c9641dd4a0c2a5242c3a7829e9b2191b253b69)
(k 7 5 11 0x2cd4b12e35d2b3886b922f5ad85a9d5ba0b5adc763f091276b89ad5e560e30917a20ab38ed2e3ea706bd464e4c4a59de9247448c9dde0e31d5384891d1254eb24fe5d1360fd4e26ca759ad5fe27e8f0e26ea445351d74d2c3249a19351b691f91835d0349256dd0ee5b4b6c74c647495b5d66715aa746b85ecae464ac318e25b07f1c4b75752c14b1d3491d38d441ecc6755aa9e1315))
(br 142
(br 91
(k 7 5 11 0x11ea9172949159083fb3d427505b6ca2abd0fe6c846587014784d6c7010b647e0ad905bab91f103016ca1c33e72913b83dbed4b1b27d8d6a11f647e96ab03fc55f650b0d12a50776c89167ad4424ee4796a26d312d48a97254951b89759e33e0252c3791f4d8a5a3cfb3fc54374d61bd129fc043fb3ca695)
(br 96
(k 7 5 10 0x49c7c5e8fb0c6754ab3c5e89318d2b011ba12a77808958f847aa423d53014996c4997a2a4cf0fa935286311226d02934ad1424e2a454a13a97a1ae2fcc338a4c67c94438c3186bd47c054a0bf35c74a062a9c98c5e85b308dd134ea1d4d7bda7233c74becba934a9fc2052a35d9e10289598fb2242e62a591124564eb306e99d124aa6d26b5)
(k 8 5 15 0xab575996c47c948a67fa5c04a585d5460ad92546c87f7f8529fc52b66969d12a32428b653ab905364849d2ca19b853d2c59b6494ac2426771515ba585fa4c55e6b3b8abec498fa126fb3f93759b3c3f86195729a267611f2d814e97253fa24ba23e47cef2e88ab0ca67f1e91f0a72922a6782dc54a73b4890524f256c9dd4a23e93282d912621c19ce293248939da957a2f45997af524e19f3986c948f8937da122971f19e8fbfe4aa51120fe77975022af3142677154e8cf0aa2dce44989b679fd2ae9)))
(br 110
(k 8 5 11 0x1292525c9d412a7f7d97e155808932adf67f4789b0ea949297da4c4d92f4ac057ac10fb6792722a94a4f0921267ce4ea2128f2541ea849ac4796c7f4aaf42da7e2428958df616c2dcdc61bed1ea580adc1fe8e4adf62dd4528a939fe1a05cd0673250b7a289da5c363e28b3933c3aa4ec11263f88fa283d4fea2d2e56fb948ff4a5271693aa532b14e4daaa26cea918a8931249fa4426d2612f47adcd74516e0ce2ca3c9ad5d867f12223e6b28a9b5bb3e0299)
(br 134
(br 147
(k 6 5 8 0x1692d3552d2c913a5b8b4c94a73fb0c5a4b748d9464842ae57a3f9235992f3a54ecf0b34157a5b892a749c95b48af532d9)
(k 8 5 14 0x9c992a5097428a0ced313653a9924a539153f92b2b29ca448ab24e2e90e7598e7648e74e92529c3d62a7f135848c94e59e25cee717491f0b94e5313f8e2671322cd2f01608809dc6f07b25e02fb5b90c25ce79c93914e225731f488a29d31f648b92123ec9752adc848fb25d4ac180dec29e562774164874a9e3e28a51566a50691093bc7d4ab7047a4d4ac18096c80a4a40582304d90b5a0b3c9a871a085eb6587479c85ca44b519274a9416ac92468211f2f7a9c45c8bd276e9488c95aa6e2b631452aabd14ac997a8214552cbd3925ec93b8c124a7a8b35e92f64954a0c15722d32f17274d8c5a65e195863a66b2b109978539fd86a0b262a14f3f8529fceec31934507f5154b252121c49ca127f52b060239cfb25e24d6a167354e8dc5bae5b34b))
(br 94
(k 7 5 11 0x2dcc959495b646496f2912e2958652e5607161ca4cf60bfc5bc24539494245b061ce4ee7f609094fc84a829fc8d6f0112b4e8914859e8094907f67b25d213f4a9414fe47015bbd43656a5459233c1feb301608d9242a0c056f050c34243fa461269b2cd6b2b1263fc05823bc2d9099fc04a384796ca6a133f8094d6f15)
(k 8 5 15 0x26d9eb707da662a2659e7f1ae3a5225989fcbd9e2ddb251ccf8292f5dc558e97de344bcfb7496e9136430dd249461ba5265b1f648592415af3f07aa3d6e3d6561253fb0d922dd056bd2c35d263ee42276e911eb7488ab6cd8e2aa512212748ba5666c894adc9167929136c149ad4678b50b582b5e2a3645158235dd3152127d835e0b1574ad41b327ad8679fe021125ac9c48b642975b3fb3c489125ac55d2f5a69f43034b2e422573017a85d3ec3ee52990fb94a943da13157486191f152561570b6c344b262a7f0ee64ad41c5661128a9fd722e44db2459986a51af230b33b8ea1fc28acd4af547c064a9d))))))))
(br 145
(br 106
(k 8 5 11 0x55e8b2b1922d55a5ec7c4acc9ab89512a5b186911e92b5e88fce44acac61a45ba2d44d9499ad5c28f5798915313354e657291393b9531f4ec244a8950b29d7783da9c4ee9a4254f194786b5b91f1da8f9dc4252a56adc4a89917a953b9095b8a8d3c56c7d3649ab84ebbc2f50ab74d49ace46b877ab73b1374f4793b2dd4b4d29f579093b1ac8f89d4d51e1ac6f47cee9b141a5a72ef0ee4ed3977b0c8fadd2301)
(k 8 5 11 0x1f69114b0d1ba5693f25285b2c04d90ef528bd14ad7678cf868d70bd9d9eb1580d04489b211e4cb748aab602c313f809416782a49b56bb435e82cfa289b0a16bb3d6a3750516a4d4dd8f99f2b1522dab49487726c6eced099a94d1bb2923eb711f478ed2f567352dc06aec104ec7ccf6e8a526cc116528b574d9edda33c8fade12282b712213b7dadd4a16ec39ab744d5ce6bbb603391b22b4768ea56d14b54d8ad1b34b5b8cf15a64c7c6495a448a97699e5b0b95699eb5256d9828ed276ad04aaa5da1de8156852b253a8f11f56adc4ec9daa5da1929b568ed1921c5329d0c94e95a67aa4b72dd5c4e8a556b660325))
(br 97
(br 125
(k 8 5 11 0x8c9834b0529fdd2f50c12563063b2f38af460b743289c966718e9baad1ba3d4dd1baad97a742941134d52adc4797a464a91534b52b063a13a609fcb7868a7d5ca7aca56eae7f13ba28891ae7211e0ff3944a94a283fce66a99abaddbb012564ac4c66a9d869ea4b42966abd74b6440448a254a568892dc7f0ef2d8990b6a53fd5d821527d09acecfe2256e3e823eb72126e77a4477a4c9d89a97e967f8ea9477ab5d315)
(br 149
(k 8 5 11 0xad80c648ea2a73bbc9c84d5ab39808ef8aa442d2bd9a9352764ad90f5a68929fc2b5df458a8bd13b256c8c11aa1fc7532a44608a76ad14d930880c642b54eef1aa3a68e3554e9114a5e89d92b644057a1eb157490d1ea9d929fed34b28a2f5196c89926a2a62a910fa5684ca9ca99ad160208ec953a4057a454b4c05ce7f126274bd4248ac34febf119b4a122651986a9e972f07f5f860c7512304e6274a91deb4b06520fe6a9d492b660a30448b5454ab44ed25778d44e52223c5fa45de23a8f2258252c7d569860357)
(br 157
(k 7 5 13 0x73d5d0d0dd9aa5eadafc5ba0b37093cbd7a3a474a4b1d82b643bdaa0d6599373bd1ed55e8a52ddba2dc5e89728a8f6a89bd1e9719090a95aa92bbc6a08735afcb3166c1126ad4bc48adc6e86a9f45bb754a3bc914e919232e756a3cc2224349de9107f3988a9fd7a1ac7128b192ddba99182978ef0374d7195f92f4966f630c64dcef29d2d1e1bb375ba9414d1e35ab4ef01)
(k 8 5 12 0x3045f8f52331d53ba50913586a4a494929252b5923a52709d649fd4f0dad8b70e953ab5257794d4bc3cbbc97ad2a9122b79bc54295378e84ddd292c760a1d2bd11d92a761ad914a4e82f6734f488a5608a7272ef56877a748c886a9e5e5164aad1055983eab4529fd1ec101d6332114a7f478a7cbc3e8b2ef4e922d5b48d90ca7f14a29c3ebbd22d53045f9b215597b754e0eadd8c8488f3751ba6a8f43ac64e21f5de2727525e60a2a2fd1ebd0294ea535fc342f66a0f54f6a9f4fe99165ad89923dde53ab4ef01))))
(br 89
(br 106
(k 7 5 11 0xc91925b20b4b1925a45296d1e2a45ac560a4d484ce43250e42ad656a71029591f4ec2052938aae9c87d2056b2b84a74ed17a5694a2055705bab9ac529fe76132abcec26eae6b13b3b894cd6429d11e1e8b62feae10ea50812ca76967f3988508f9d9dc18435a154a1855a1332114a4ad5b452ac642751e4ecee9b14a13b35848a5a28a50812c8f29d9d9fe7301)
(br 146
(k 8 5 12 0x1b3051af0115a7f8a5274ad808ff9394ca09152d4ad8689b136ad13a52cd6035712e47c7f2d8b926c8684ca748ea960335ab84cc0449a1490a6cad9ff3520319b1a3c8e8de434f54752e476d64a5151ba5290d4055b452528aad44e95a264a950b64f64a51514a4dd5b4510d4e90d56b651e414a8ab6a3a0a67938c91454c9924d5b2e70d9a8c741fd1d528994e86156c06af2b05b4c856d359235d51a08c915b8ed463e4745ca6c7f7688f2b5b2284893b48e88ed463e76847aa5516ca9447582b51daad8289d8e72a68aed0aa54a1a4d51947a94145b23d46cd04a94ca745291f1276d2a519a289b136778eab6034b)
(br 116
(k 8 5 15 0xad8174fef52331da58911eb2d15b93c753afb2828689bc347d85b4882cf5b3fcd52724ca5849cd5f691abc754a4748504ae0b4b2f9fc55d921a50a9b25690a657a4244da4ef515b3fc349394b1d4eb3c94a5a29a40cadea2d42657b358692723a911233b149a5a4f2b82b645a848ca53a20b315689ac248290d9acec86905294f69db5c8285aa4d36adb293725a0aaa59ac349aa6e4c52782cac6ca12436ae21a4155a64dbd1f3b73895c9c136937dab42769bbecb64ae4e296fb9aa963b15)
(k 8 5 12 0x11d8cd2c8f91d4ebfc8f88ea6c6ec7d26435b210a9b76bec2f476a050a0aea505752d1452bb63301084af47dab50a0898ebecad5a82f4fe85102b5095af4ad428a89649b5ad5c5ca6a55e1a898f856c348908107d5ea6d26b51024d92b5e9fc738498b944902b512b848b549af63a4a494a055b578a8992b426eae4e46f3faf6022a45493580853e1b359cd14475521729b8691f544a8a14b395b9dcd603570857da3a1f47da7685809fddac1))))
(br 73
(br 177
(br 149
(k 7 5 11 0x12517e7b23a4e5b28f08aab4a513a16d5b61478bd11e5b608dd494c144941182bd1828cb7673010b51275ab9c77c74a2856ba56ac18a8ad26ac180c142b54e3a456a9eae45452b04455729915b19978a530519478a74bc3d57a1f2021a4569254f571d280a44568b922aa75eb64e215ac90f6b92629a9d291192b515a2b4569bc924889d2b573010ababb3d370d)
(k 8 5 11 0xb51925aa4a46493ab44892756b665f0d0b98088ccbe1a11997c35d220a23345609845489ac862a1e5b2b947856d1456a450523a9291997c3537371d2476323d842b0460a4a8f809195cc6ca328f1821ed229b86afc6082dc953a2e5da122e949460a6e0a182ad1123da442e5227186b5c6495b7484bc05de454d71b3191ae4dea28cc065e3bc76c04254a59a87fa9632748ad0edb2a3b3523b196091d4bc4dc5592610ad608a976935113019089aa6f256cae51f3b))
(br 193
(k 8 5 12 0x2d4808b57db74958a57dc9c8692917335808758f8a940456a6223ea293c75f621b512028f90d6bceca8a4f2b012b1d5a9da7fa88ed93bee72c117e4b43267715272456771d7d89735c8edac96a828ebecabcee4e1eb292a46ca823663b352924a50a5487da3ca79ae4c6b90d22ac921ad73488fa5454cde3b3b20a3262a3d482b3c64c54fe2b5b219c849ed6b51a5ba456c2db5e0209b80afd1e9392726b6712eefab87fd45471ff5b5ae5623a8f23a679c48a99e2b4929b0d215a6f7682dbb59ea914e4747aa3a9b8f88eb0447582b9478528ad6094daf0523a5a4c99a93b514abc75364741fd7e304df3528a55e3a9b5c95793c369725)
(br 165
(k 8 5 12 0xb903fc7572a905cc7673190f62e55243cdc5a44e5a486a024364a879aafc23c8091f1d9287fd047b19f1d74a9c609d229e3217274afcfe29d522fce91591015fb066b1dab874a442fdd2d90fb5a8e984c665e464929eb291eb150924d63b57232608bd29af5948e92a2f507560c762a7f1ea09d92ae63ad947cac374fe4d59223b1926a4acff155c8bd4750539c4790186cdc3d85ac76331f1561570d809250718ec663eb94d823eb5272b98eab4478b58ec946496a2f59ee9539153a416b2b325d2f513a26d7a2d42e56b196088f26d5b1d7d99c768ed2961a3d6422a42a642c95686111267b25d241440429afc8092a5b529fd82d7)
(k 7 5 10 0x30460860c551e7f26c73c1426d8251e0a3be5b1d20a5299e11f351d583090e95442548aad47539a6c3062aa99883be3f392724e59e8aba450539a8b063afb1054789ab04193258292f30602b95f8c1415ae1af31262555ea5b2626b86ea6e72ad1317685aab5368c89ccc4ce6bb05f73f))))
(k 8 5 14 0x16b2b09b74bec26e1a1f64a95777936b5608649ac64c84528c986ad5d24dd6e06ada51e6b24a136c97dc84868ef325d26aad53b151ea0d6996e82dd2f1d1ba6b568d726c5b92b6e9adaa56c5f86ad6d2eef1de2fd732b3eeae2566b2d856c948eadc1df5b4793614b5b4e8b70d6232bfada3e76d590c043da1a4345bb5e8e23a6a919ada3d379d84b552c17dbb43be8e21aad0d612a3aafd728f9289d03bd132b52ad49a88f4144793335528e215b2d2728ebfddebd7491d15a5ebbd6ed90b79b85bc06422429b183016b8952a426d9214f3892b578eba5f6cf)))))))
(br 127
(br 143
(br 147
(br 161
(k 8 5 11 0xd52b222c59d660a2ceca24515a08b36acf43260a28b055291560875454b36aaf42f58222a694c843a9c34909ac9d48aa45aadd1ba2d62a18253c145e94a1d5ba2945ac55268b9b86ea2ad5a5ab45ed0e5ec8b5a89d8a96b6e8a15982759222d7acf116256c9256673189149a95d217a9d05b4ecdc15361a9c54564bd53b743250ea56a8891521acea9314a449254dd274517a35a96559fc558954960a598b326d26b5608c922a930c65989d14a75498dd2944554e9345cdc29d4a95d2d5b1d)
(k 8 5 14 0x494d50b58eb0423a6a9d46abe46aa1e9757074c148eab6a3e4e562f49b9f31d23ae911d6094ed5a599c4744cab5360d98ea1d7e2f46ea7c678dd6a89f09f4a9ba874dd831d1f26cab6ae14a6a88912b45112b560c746a89d1b31d74af423b257c9b2ad338dd0d911e6e305020dd44a2b551baa11aa67a750f1d16a265b2ad6587cad4183055684dad57a2f3458eba452c942fd7a16ac11223e56b155685fa9452b545f94b2fce21d4819bb04a589b9bab63b5749d4c1326acdea63749d112499bac113227292a1d26ad15a126b54e87316e5621c9ba744c89964a9ed6d5298275f67f13e35494c753a810fea713b23a897da1d96b3))
(br 165
(k 8 5 13 0x47456a3b3115a050ad67a752b60a5463a4f482ab51dabb2c27cad8282959f198eba427cee2d45a8ff4723a4747ca5663574eb54304e23d8bd0f6ad538d526ea7172439fea211e56875354294757d96c8710f518eb0552484988b58ecdc8e91d5ca9c529378eba43e6ba8e899242bd2fe8e4f4a2c75d3538ca4c08749b055a7a8cb2b5ba1827708724b3e3a08794a82dd07780b541835b2e4ff1d9c9411aaa0d767a1ab191658acbc5e9ea555bb290ad6eab219f455485cb76d62f4c11d2cf5ac67a2b7f19e608a95aec28c85ab06b275aec766f43)
(br 161
(k 8 5 12 0x5e94c4e99c28aad225261aaa2a4dba472121731d9c84eb249cc764a1922763b25b8882a442850e5ec766abf099448cf3184955b152fd266f26a8aa121726c8d548d1caea4ac917ab8c249e9923552305282928e94d67a305722546c8ea5e9c4ef1d5f90c4955a9b894cde72192bd2b60a1bb291925cdaa5cdbb25848b90e224c9cb3cb32724a6aadd439bc1d59e496021d44a982cf15a770cf2252b859ccdc6790eab8edeca983562b019a835593159e8b3354649ab09065cd6023542ae832564c553a355391354a4e2296d3016e8c935494acc4a93a59849c149b9d5ab1514a6583591e876ab744a880a94fe5986b4dc1d4e2611252d60a1aceab949b063a5b)
(k 8 5 14 0xef17b3513d8e9823a48eb04b612b1d43dcc21d960fe7760acc3053d7783ec157e2744eb54c14f84d54abd09b5a8cf092679ba754a9154eb2c548424ff154eb543a9124c6a2282e912b159ab063a4842f4878eb655a26ed54140ae915fd1c26e62137319083564a67182a928a92bbe2aad0679257a0f69b1babd0bd9aafdaa137250d6750ea6e86b8acd49292f3886f2fd0f51608a2bbd5b1d4984ca7c5a9aa5eb2454ab46a9529ec244dc9bc950e284fb2a4cf182bda8945654cf182bd9ac756753))))
(br 138
(br 161
(br 86
(k 7 5 10 0x8c86b3c8e43ab2410a3aaa52658cc95391c4bd3252c6494d4ccdd4ecb0335985ebecde4ed3a13a53d342654e1acf229cded565a4412e63648c921c59cfe520d58ca1cc923294919a59194a65e0c94a4a3679398d4e24f834c428c140a72c9d5372909b97a7e1f43d966816ac6526b507d22c289e57a29acb4c8938a527f0197d3455c864d8f697ca480c74ead9)
(k 8 5 12 0x33a44c9202404fe405b2891418089fa94ab8632da759207f61b244e89d80893b2493b0cfe894cc944788ca4cef5a8693744bcfebd808415129325275094a54dd5489baa4b7450a5939fc22c759b849a6d277dad63ac125e37448a75864060a2ac535ead90651ecfa1ecc34ed3a21c8b14e21d57a3cd5ba9109d1baa797c053224e43a4497cf44889131859a44bab526eb194993a02244a5889939fd869d648950634883d8cd3ac9116488915a843b3d2a122dd599a41fe4e4dc9b9a59e374a6a7586758eb2caf898af54d4256a1273f87b1d596a98e8bd29426ca7a2a5e9f84ec96ae472962d853cbd32cb808b4a8b3d0a793aae26d6a49cfe9d23a2ae16d4b659fd3b01649471373723a2fe4eef192b502da65ba2647b137438a74764edd31b2d22d5))
(br 151
(k 8 5 11 0x15a4c88cc857a2b48c83aa3b214d9656a076590ad356634b06c8d956c66963646cc65514eec68f0f91b2489715ac641d56a2d4f753a5a6e6e1bb370b9809231920298dcc8c82452f1980cec554d9388d58e8d548d4d7e93232374892628cb557e5553515a26aa8b7533310916e89156c65961696ea633511e6c856a3d2624456cc54f199b8892a2b1cdc465aabf26e3fa4e8c88c8faa91aa3e927aa9fe9a24aa924248c6429cb6466967f4cb2ea6c3)
(br 157
(k 8 5 10 0x4fad45e95a2f4fe15a24d3e535ac644d89493e939b9317da03570c92ce4e80891132ad8c8548a964bed011322a59353056b2443a42997d84499e9919e64aa66eb3abb2c55596505194782b592cb2fea60b523d5c466c68f14180afd2629480a7c5496ac904fc860215293d5d6349ab5672504db2414b1947c043fa622d55a2fec6cb3989ad5c4082d8cb92c9d3e1374cc86029d0b61533d6487916e027f5991926c26c2dace4b270ae2130159891137015fd5c2d85b6e8c114a4ec04ad30a3d26d5)
(br 155
(k 8 5 13 0x4ec842a4eaa08811193aae41d536c95aab46ea3a19f271f32511d5c9f3575ab043e947598b3192b5538b30b53e8d24757e494a9599375749b54266b609993d6eaa093a6d6ac92b89d2a44a93512a4c91cfa7516ac967848bbcad8a79faaf31045a7c9d2b9f5860cfabcd467933275446a8c954c9467c6566cb054c74274a912a254fa439d4c967d4ce61de4c66a755844c95a4ed34548d95569b47056d146ea44eaa7618592025ca3ccf136678aba6d26b560851d1e51dde0796588e7d1de8f4e85351f195454ec30911227d38931538ab9ce7d23b314d86e9747c8ad8c9851e936ad2c568b3ab8939522766ac326a990b58e8714cd84618b338d36b6474a96791d11d5488eaa4b74519e23b5349ad582fb)
(k 8 5 11 0x14977d5c58e32b50ada083abbcc9988a38ad53dae32d514a55cef1de7f13e4c569b6b553a0534fb55ba14577966b556c9421c929162746cd6ceac35fb2c988a38536b757619fdde15b1914928e7f779f43257e30ddf316a8364fb5b23acf1316787f77d4cad894a7519aa85b3243e9128b15a6a856ca53a7598b0d974b14b498a2c74fe132ad12a275924cd6c43932b30994e8991221334d3fa74ad3ab0d96fb)))))
(br 142
(br 161
(br 108
(k 6 5 8 0x2fc9d13553a945283b94ea5b3916bd0b59789d0a14387545ad59e27e3aa7586cb10e13947ae5ce26d2e22c479374d9d57a24432d2d4aad)
(br 103
(k 7 5 10 0xa513a0fa3f8913890c53d2d4ac90fa24e674a89bab89b4acfebd1361459bbed4a0753ca5494d5c4d9fd7a26efb5ab045386488753d9e961d4376cb451193a8c91d6cb4b07b508ea2448737d5e6e1eb051d46e8a12560a3acdcab9386f10e508b5122ddb1cdd66cb)
(br 128
(k 7 5 11 0x52b0424eee304dd24ab48932c4f5532f166529ba44a0b372b75711e658a5225ce2b4a5224b38875ddbacb538d51974d2f44485ca4d1e2b54ee7978931ba4709152848af5baad0a24485699d450751c5f65b49b066f4b1ba245aa4649156aae24c598ad5e52621d5c65a45733f)
(k 8 5 11 0x1ab4b0dda58cb48c9c4e52e374cb4a8b327e9ca557a19297122dd56d148ca722769625c649718ce064e116388c94e90c4e5ba919f94b10edd0719fa4eb3658389d44086e8f6593a93fa6d8c2728c9d5bb4b56ad42567a2cc950ef488a287148bee96a57496312a5ac9c2d64efb24e0fe5ac9df6756093f1749ca444b925608fb1ba734524e7d87b1ba754dad55a2ae739fc9f8a54894b2f493accfee90f6598c33a8772cd6acb0b352c0c67b64a6d6aad4e96314b24a4eacd6a186756eb2c13ab35e893d2d4ae914d24cea6e927528811dc6e295222560aae79f96449a5c18526dd5aab54f29))))
(br 149
(k 8 5 13 0x1631924fd63166c95ab54908935aab42427b122ad0fe2268a756193f49c425029d59b2c2968a26d6a7d83ee32b52b65e0b1b052b453bdd22d45295a5aacc5acf42cca9a2d8e4a0939fc94166b565d4490bbd3a58ca5a425aab46e9ea4669609d54d8d66cb53ca4778976a8b39ad823047373859a9d960eaef9086b3bd211aa60a7a48572931aa658d5296a22964ab39f853b545346ea9d86cb03db545cb052639c246334d61a3c60bee970109b498671295292a4e97429566897483d9359b87b232879fa4eb365b3c5c8a7a584eb0c49d633989d61d35962f4ad2945e83ebbd4a0f2ef14a73569242750252a85d2d9)
(br 155
(k 8 5 11 0x1211255993590cfc26a5ed5d666089d1354ead5210a15a93a21d22b365b3c4e9355292722d7a4e4873e413b393ab3c4eb0d9621c528ef3aaf4cb0e2779369356b64ad9263a4cb2a6c6306022a432e429ed4c304cb54d8d9efb101196772020a547ba443b2db34715226d822a49d3241f495239d44e9536365b3ce649c8c9530111e65b6414d8ca3e02294cb6cd1c4d4a948837b2d1229535478d5295421ed274d448c64eaa76186cc641b25aa9e332f101a296a4057e4a4294b701202677db04555ba46602d509aafeae17e94cbd16e90b9354e99a8b95487ccf4d98ca3d274b)
(k 7 5 12 0x15b304cb0a14b81de67a2af4a574996d90d908ecf6589d196cf7486a8a574afc1b2c3adb2e334b0b37495b30cb3658515825699c3386774d2d26fb05288b5e89d65b649888cd1c4d519a3a9c364ee4643ab753153dfd96119aa9b27708f808bd6cafc9a95224632a7add2c2b64e1529ad5e02fb6185ea4e9716a7486aad4c32e6634b0bd6c92720373a5afc0fec1938a895b5780bed272f))))
(br 140
(br 106
(k 8 5 12 0x1214fd430b56ed2c2f5864c6a649c93cc4eb3926e25e4224c591c4815aab45282654edd0931374996d1e65cec528a69bd5a1accb6e81ad0ab316635ab4599f4872ba2945075479674d11e5288532d673b908a6a9492c846e89314eb3a6d146592616c5297a7f59cec5e9ba1fcbd2b42185e92ef64732e9a2f67b439f9470a69f48f9b860d168e3f9551376ea3d4ec32b63f8a50fe4de8add53d0c2949ba182db0456a9c254b6bf3083fa8add9ea4e9701)
(k 8 5 12 0x1164852f010cf0f252a96d995ba4678e71874b80b046789fca67a0a5599432cca59fd147c8b1d1652a7129618b3296422cca19662cd4a14ab390d367f0156c94a1967958608b5569867e18543056ad66f2fa58bd02cd9691429391539884898e86cb3aa64a196a0a3a668659b2e561ec42b0c98931a1ad55b29538f91f3270957c891286754cb2d9e21442a643f9d49d90a30ceacb12b619455289f256c34cce44d57a30d3218652d155a2b433d4e9965d0c529430a1a9e9b4b3f84fcd6bd0c352850ceacb9aa7a9948cbe02dd))
(k 7 5 12 0x1b2404facb09d9dd322cd7ad5061a3c59a6cbc8a959d1602ad20a4159603eeaac36eb2e521bacb12b82ba59e3e49f0b365a7465b3c4b87f59c0480cbc6784152995ad67a2728f061ca4d595a9c7cb3dba1d450cfecb0b350cfed504d9ed966aad53b3f20a4d6564ac538c965d4cb367c9e4b09)))))
(br 125
(br 147
(br 138
(br 86
(k 8 5 13 0x286b89ac9110a10e3a95e86c909f486b6748b5192a31934112251b0e8729064a8d2b3a50230cb9484a1972b53ac74f9043ae4996589b10e1dd22b7a687713a1dd226b06ba08a3948c3186a990c744584eb0cb60eeb72f45cd6c5eb748ca95221729b5195e86ed09b0c243ca68614b43a093b1d425676e94f9f2d90f93881f5374d4744dca56a14a953bc9db0c948a34584dc86771d74854b0d4128a305021c5922154a2968261ca41d6420c2a5519292e951514182b923a8c2068a4a546efb289b5ac768693)
(br 91
(k 8 5 11 0x244dd14a1ad6a2a435ad4a590c7494854c75ba43432c754a2c66723ad75a8ab2df1d12a9748c8c6eb0c0c2a5a68618c32ae1aa5488a51f33d081529f30d6b8349864a48b409963aa30215135ba6a6214a48d345292212355a69dd8656d55028ede89a0b5c948d690c7686ed0d7a08b51ac1755252c863a204408b90e281a6a7c0ae45448854a9299891d23b4303d5291d1756b4d40b5d46374528996e9dd867f)
(k 8 5 12 0x12925276d34529ae37438a943a87538a563b5704daae3a2ccfe05c9026795d35290e612a813fc7526b5081a687f1daa54f81fe9ab514d94926a56b82969a7f14ac326e24c556132b3892b2767cd5d2a818ea8c265da1fcdd10e9d3b682274ed1da439d586075ad851d6dbb3507f4e87f0913583eb0cfe9d4c852d867f76d353e262b510e1dd22549431314ed12c33fa75924a45ca867f1433f9211353fb0d3ac9055aa5ba0ab6e9c410eef519fd6a252713b52a690895aa86274a2a9a9f918dd1529d619d63acb03881c4ff4932a7c1c49330d3e7d52852d4a2565a2942d5b3633e8b50b39da6277a8d3a9f948950cea187714d8621d661de9151843acc4a47aa306495d12296c91f88b28d0f433f8b30cec110e0fc45a1cba9149a943f9de1ac3883fa572d32546819da763ae9)))
(br 134
(k 8 5 11 0xdd48c50d865cab4a18a52648e9ceae194fec115a4ec8eb74ea1a4b7c752f52850a1c9ca141fd4a276a53ba4414a7f3289dd6d228961adc475392aa86284c10779c89dc86b69712e9161897a862644c957b8d16de5591860b0cfecb13a14244adc5090e7f32825f4b9897c3fb754a26c9ca7cd72b50aa326a5e8972f6b618659cd4f90817cad42453e2e4f92d6732f518f51673513e1354fc8cea4bbb5963b4bd2cc5abe55ad9)
(k 8 5 12 0x50d2f1dec356ca4528a2a95d21d4a50954dad5820caa30a5329663bef7452d55a29456acc2ef4552ba63f1d15a14aad97b6430d2e0c365a5cea2471d50c4b8d991ce52a2f44e4ee5ea8c4b92f4aab40b6955187f61add4a0999cd94528c348e7287061a5d222f6ca146b715abd52d350aed09ca94c11d29c846672b52724e53aa540a8c4e96a24d8221d96b38e877a8c30d4a5a87a9c65e0a5518955ac7582930fe48cea1fdba102715a8f53242963a56c9f7a9de14add61ce47c926294ff2f51a765309)))
(br 143
(k 8 5 14 0x14123ae923a4248ccee72a31de3e51d212ef0a38ec66728723a7492f80cdc07b4f8854bdf2dd16b1d4551226339455dab7232101779099cc8c2d66a9cacd967489acc4e94066f3f16e3266a2b456aa456b2cb79183a59335989ea1ec584e24e895276a2ab0f92b52a2749baa646751f22d4256a67fa8a1c598ab3f8eec114a3bc66e926a4889112a48aa59e2f52351ade3a3046e8ab16ebd51cbc3e58210add3e67245593230bd4e44ea4654d02cba885eba474cf539778cb30433d4b3908744a8d6f1d848af96f450dd16ebd51cbc4fd2d84c8c5197a16e28cb7b9bb4296724cb768b350a50e2bd2b646275462dcdd0ea9d10ead658930eb51146b760c760357)
(br 151
(k 8 5 11 0x9eb049a85eadd4d90c8c0a5a694d909d56ec31362f56ea306767840a8daf4b1ba30454982202a526abd5bd5d9e2dc619ae1d4a5246bd5b8e9152608971dd6f2367d5e3b090ea33e465193d12d4c843adc8c49a8e6a13633a2452ab6d710924299428adaf66a2132d484849127b52c0415d4a3f83fc85daa35b826d26d70bf4d88950c2668a7f5ba3aed366970d10113b80cb57a15a54a4cc37684d572ed6b8a32435b23a48546619fccf02e9eca37699e474ad0a32a572ed49b5e9719)
(br 155
(k 8 5 14 0x7b08e5159243089ad99e48c3d9475b0533a8714a8f6cf0a561d36aeb72520ea93549434b450cea52d159ec1051add4a2ddda50c9089d8e85e90a9b60835d214dc8d6f5767c34a697a27cbd9a8a69f5f20cb3ab0c74a7d299887550ce914a7c96e2dd7a15c4eb2c2a586b73ad5e3a1652b952c93b4289da27e4764a4c91852c1d4a55a8b551dbe3a8902a4575697448a26deeda1adc8e80eb438ead51223b5715294d0d26c16b87cc75432422444bc75baa914a55c76d0c8e91d76aa68a0f7294756ac11922563a2551d9a84a8e23ec7552e911d0a98e9375791add9f15)
(k 7 5 10 0x45412f1549b04426524645342d536a1ca583159fb5c09ab65d2bd8c8a6d3ce98e86bca46b8a1b5e52c114a94a3ae98abbc7a8975486eaa6128c90916a406ae976091908ea9452b06024344ac742961a254738eb059f570a58acfdae04854b4d8ec0427ab70a52d5af67a6c5465cfddf23)))))
(br 119
(br 145
(br 128
(k 8 5 13 0x2b41d63a9d1ae4ec474ea9d89956a3cd790b546c8528d74e8205af3da3a8c8e8993eb662a354a3a3c2ddaad790d34a08a36b8d996c945e8a36ace42963e2962a0a6d1d969924b1f7a89112a51cfa89043922acb0d5aa78282e5474f3043d63f395e87911ead1155ea444547aa8e3e9d1023d91e4e921648950f6409eaa35ea9dab4b23e242a58a891122a527650cf6ad8286c83d94d393649ab7282cb7a853c147a91f9ca4411f9aade76d95e93d2b31f13acb0913d8144a67b21820a8baca463ead1962b6434d11f56830ab597258e8274f6a70a1add5a5393b4ec8447d36528b713a793d85914e0fa753d8a745d0d3921a45ab3f)
(k 8 5 13 0xad15a2d53ad509d6bc942d67a4783e87d2de3ab5a68b2d1ca3b5c65c76864c4a1d14989ea5d1f44756e2d64b3f8f8c311f8ea2c5a43da167b4f13da29ae116b951848cf5590a53ad15874b04bd94ae2a43a881649533d8e87529587271862157a2b5f227b2b146bd4c8992445a83a984b556cf59221423d5a8e9ec2655abd17ab511f8ea5aa485aa43591031d11e459034556b268628c52d02b513315a6b542043e63aad5a8a315ab5a5c954f05))
(br 143
(br 130
(br 161
(k 8 5 14 0x3faf456a4c5d0d232ca254ca75a97a54c2a6b57495f6a9f448af43d95fa9ab68a2f4cb15a126ad3a9464e4fc2a56e5e8549025b56d945d12a2564ecb1565b8ab07d49ab572b58ec54539462b456b25262f451d4c3a67f1d13f458fe539460613eab4c949dec8e13b56a4cba5046496ebd16f1d5aa94424ea4f484975ae4ec56d145ea8e02c10a2a82b57484ca7e304d72da543aaa2516a6a0875608ab24e7eb50c135c5b8cb8aaad2a5d0694fdd27d9e8659375b855b2e4f151d227a495bcfe3a89)
(k 8 5 11 0x13116b151225abe493ba4355561f2d59f8d547cec22d474f84b68b478084896b155389bba42d455ba5ae19d3f3d448608b793284608ad292b51125b3394ef9157270f918301a394e3a44f9f33d44d2e56a30ea0874a9d5964744ca7daa35c9510235dd27d0670ceb565c751213e55b2c4ca3ad50876aa9c1aeb574819d3e55a542adaeb59e92532c658cb1f25b9bc9e3a895182f53fb089f2f4f7310f25ac545689dab56af90c95a89bcc54a244489f4ad8a92d4564ee927e4c5324287f5291d16d5a0f951c74ad5ac952753))
(k 8 5 13 0x56a1c5ad1e96a30c14965a21cc113a1b2a343d2d5b53055d5ea71d16e2dcc15e839b04a1946b76e89693b5309f92ad45b8a515351ad64add7c84e56af92867496ea51d22d56f3f0b75a8ea948e92de7e5b04ed5dd20feb5658e9498e932cb7a18930289656a52a244a8895a94a7113e6ba74454a5498529bb4344892aaa4ad3e7f4ec9d46ab8ec243046096d460c96ad143254af52f6863546a8d54e97a5cd0e7e15d9fb546aaf42da5a448d50d5a2ab4bd0c6b75281ecfebd355834305baf54a2f48960a8e522942da8c4dd4a2f62b430914edaa2ac4589155adc6a95a2b57a9308eb9a1cfe3b01))
(br 147
(k 8 5 14 0x4f8ab95cb4055a8e567da6ad42e353569af2513e2455a049ab56aa302ca4d5a1fe97673e9aed5296475d2534e9256bd1ae2567d0ababa9582f90a6d0d4a54c51d0c3fa1c61a869d65c762a2f4a98ea11da19d62acb2a6a194322546c194c243e6767492115a85426863a474d2c215aa25d5b430bd52dd23a46a8711d55a970ea2d55a51cae3b3d53851d8c6aa443552648cb449af47482450a7d17e14d3ea7ca6ab56ae949cdc6586596aa39e8e9244ab9af2d2f432cba3a474dc5553e85aa7dae32d873d3f8bd16a61cf54f4b146156a33f82b54d33946b50855a8bdb587d51b552654cd71ae53b55f20d7a69fc548a6a64b0be6aed50fa30cfecb3acac16ad532e3a354c16b89732c449475956ad7a884aba4518c1b2b5c6aa45164f4b2b54264c33fb2cea0a21d5860ea432d96b3716a9712e25eca3a56aa756d0e2b05)
(k 8 5 13 0x4dcfc3567e27653ab453856a9dab3f90ca42d44a93a8f928529ba2967e28d4e30ccb10228e7fa5996a34ec96530914a0a34cb54fa4ec1e452cf64bb269a0e6d59fd155a1869d4d61224c52d399aaf4146bd47860d14618c3309474d3eb563214a44b9c9705eaad273f03ad5d2e32464a943c835a4d2e3254b5715911e7349cfdab792c651a9a2242b67a44a4e7f438ec04525aa097ab89d479d4d52ae2c8ad28ecb3ad0e3a55ce910ebd01034b51a758635c9f225822a69d65ca40b64b96a75ab9d31d848c30c374996890d751a7e7f27a6ba6e535370a99ecfdaa9312a0bf989fcba09fab9fc4bad59628a2a6633d0cb54c744c9f5aa049d85722e6425ac7427d1d5c9432e4549729321a8f45569d60a29a21ca56082988751ad5aa7d18613a8f9287f2d5970907fab83ea1d6a56c7460b5df315))))
(br 128
(br 106
(k 7 5 11 0x10aa58c881294aeb313217ab74891d4644aaddae133210865ba45367505b5983dacc28d1e59d6e6a27ed70a36bb24408a36481d5934321dbc42440b242cd02790793d99c6f51d6d369d2b2928d72121cd3f3b292bd9a84ab5d6e4ec525364968709b486f4842f4de2cc4eca4bd3d8b323cc7350ad47adcc26b10213a71529194c8ad0814da759212a8cc744aa32147434dc257aa7)
(k 8 5 12 0x2742f54e12a59af5b2a31093e84a9ad7ac11923b5722cc23d7b5b0b34e92aa7518598d6bd6098c1da14e8f5ec865e10a295aeed9c83054ad71722e55aa79fc64479154f53214a2cddb5760aa44dd0a568c914ebd232255158eab48c9ae7aa665e2548eab44cb64538c9a789908ea053a2cd5ac9aba8e4a9b14a10a9b5e85e8a352c75821733b1b25cc755a1730d10226d920ea9d7a94b09928d715a4c8ad64a6c848758ea3c3d57a0b267649ae430852665e2e4a525f5914b1d56861bb44a90abd9a8a510c6494b0929b1d92a9e9614a264d6c10c92a4b30d93aa6c365362e54f258eab67f43139ad8455235b0d65c8a5102bd2b4b743ab899286950b94c88ab6448a063aad10da78298875709786b66b62df4321a399353d6875735af53626496a3a9505b3d82161b2135a95aeb7))
(k 8 5 13 0x8c9274ccbc2d67e35d6e8cc942f6b623cb36a8c9166146b56b9c435eae1ed6a9b928d54954e0b516a102d764a7537254662b0924e9288f0a53ab5d6e35c3ac9c64c953a2cc4de8ab913726d7a0d68f06ba2a65732f0d7099ada8d3725768712969ac945e932534224718ead56e0718aaf426f278aa642645ac769a2f88b9b972755689914f19ea31d92a6db21934d192bd05ea6e4319133251da1253db655a264ed23a76c946c8d93894aada5d0d4f0d))))))))))
(br 108
(br 122
(br 141
(br 130
(k 8 5 14 0xbf17eff1864059624d7e4063f0b05fbe474a252a52cd480946474c38badc4f5fe4b62e1f29518645cfe7527e6a53d3726f1f858cb23c9bc7d6e45c4f90b2171f4c9f422e7592a6e32d56a50a53e66a95c09cc4b6022ccb7488a714e42d1ea5054485cdceea58e93547547959d42cc4fd1e2ad13433f844d0cb385c04478955c966918b861849d0e3a8f26a23e7f529dc61a6aa77fd2c359321971d528a3bb47f8bf85901619b52a226b703dd1d32bf0f63a4999e9bcfaa907d4a96e17ef94c8a2be6561331314624d7e2e5670b17e598a2a6626f9488aaca45996e14aab65d463a28c44b2c378cb91acc55bfd3f27)
(br 90
(k 7 5 11 0x3fc5bc2c4be527f844d348fca616a51de498814a828d3512f91f24bc5b9def99b8b11665bca41134d519135bbe4b32b14624727599fe42c4dcfa1dd56f912324648e8b4d40addde9f0b329d3742e2e26f4d112ab14b0b7783fe7245d664dd4b9f90b91a0424f3752d024dd4a8914a8b658ef1de8b15645c77a8d025453922e7d2174b52a256f1d)
(k 8 5 13 0x14f0d0958f95352ca377c2c48c4c39939478994f88ec2e2e434272750551ccea8f619470b0917c8f939c4d6f3714e42ddf2304c9b4f94a88ec044bd3250c4c264953b9133e502cb5289d093978a6ade3b0111d8ac4c224899b489c7d6ef99b84a96e2dcd6112b722e4c8895b9ae02ef91aac4c9231429110b479d44953f47849d2d2340c74da40494ba48591342e6a99598599dc26aef96ce44d531167473c8b32169196c9c264752cc934de168f7c8714842a5fe2a4998ad345889d285f30d0cb478812163bcca999489324e44e3e997ca44508754e8b32852f40874a747c87338a3d623a493ac5271d3e81f62a7540485875033c2e724b6034d4c9b44dc9ba4e161df2d216559b59625b390779de5b014cbe52abf)))
(br 91
(br 90
(k 7 5 11 0x56e4f3707186a6c92894cb5393b89ba25964ac58c35372309b32e4e1f4a5c9c4d923ad9c4a08d694c963e32d2b0cb26e4e3d9b9cc8a99612ecb95c5c9ca4a3e88127e3e23e8905d2069a7d9582a68196cad1784891a7c8725a9c8890a59ce9a7d1ecde16ef1230e73744840a24409f52e0e3292253620444a944f54a1f493ac53608158d044e61af906babca52f2b1395292914b3996c74b313)
(k 8 5 14 0x48a3b1322644e4ea110b93c144249ba572d8b891a572925a94a564b51f2510221d5b49ce73724a48e5247461cb66f170812527b023c7b1d26f2ba69ce164ae12ef0da9692123b2d09196ce41fc5748c9e52102272913b98c3a9ce6f135092d29624af99594353429b55809de471512295c244065e50451921a1c163b170e647e42848734e5424542062a2cc742c8339ce3f393b93d204678a191859a0c84808594589150cb6c6122ed11225b613f82b9d4d6a10c619e727793c4d56a52029089bc2d13939172272754824648cb6171f1464d89126e5a4862f3712f919279b876cb42e8e94dc9d231312d89a124269aef508c310261c8c1d4e68f22a8b94d91bbc1d536202491c4868e6999193f0d64a4ea48c9e0a4349495c8ea026b0ae1ac74d46c6474e6cf96c4d2e7d))
(br 147
(br 101
(br 58
(k 7 5 11 0x3bc9c87997c4c19d437f85292f2989858c5c35886ca68e9cc4e46ab0b12c7298a8991b5178693907721c8e2626226d224c673232662444c9227721e47558589d25c7f873a6d563abf0194ee43d561609122666530fe29acd3e4bc2766253d5532c2c4b92f09f59ca44bcd53b0d9cbec3e93e27d521ff1d25d4a4d61213eed216a52cc8ea5e5305)
(k 8 5 13 0x17f0b09192abf8584a85ad953b1312a2d53b0b94a0412aab31840ca4871374a6b6b585a9442d091fe204952d8a59bac56a2a70912ea5828b113a7f12a255628155842d253f87d4d8a09133fa7556b1166449564ba94b32b21622741558b32fc67aac77a5c36941559134bbb5021fc3b8cc216775f8715052e7d4c877a5c40912ab52a443fd56157235044bca491a6a94c250d12e59d444c92e5297df619f0b48ca51324b9f60a9f05158922217234e90d3bd2e19eff08950dfea55582975186c5c3e9234dd122254a21b394953a4dc2c4e89d296a626ca5a1bfd6b1d))
(br 81
(k 7 5 11 0x167250fa1f566a127214a33ce6b64d894a940472ecb502b912b10267a9c9566b5105598b508186ace3a16b0d494a795c5c14d2ad3e84be56aef252528b120a0b2a594a7d6a2e50d132558b9a082ce167f14a811c56a1725f2430daaa7e5e21c4ca7476ae410243cddf226ef91f2a594ad426566102f95ac3672fb)
(k 8 5 12 0x51d2d2624c4b34ec2c415672b2160935fc2e6e2fd21829d42ce169f13e2670b25a3e53a86c4c5250b919153feaa226979c9d42470b0f3137c8812165f1c47c937133ea457e27c3a8ce122929dd3abf25b1725a5f9393a8968ca1dd3abf48c4c3ba1a25a1bd3b0b4f83b87796a741dc890ee911d53b1325a4b6270d9cbed672f09f5089cca494a3b1702ea0652fb1139481b543297da95660b385a0459a44102ff4b90b59c74275324091525e3a7d5f9291130b12a4487fd341fe7f4499d4a43517262514ff3fd05632b10ba68498e6fb42e52252fb1270b528a50bab382a7d6ae9)))
(br 139
(br 101
(k 8 5 11 0x2a41ecfa40afc77aac9884b9c61a42e0a0772ad62a5cdd238a9d44d4e20e33d82a2a2542c52ab5152ab0a961a5e5a2244491eab0ef40a5c9790d2cd2e9121275a58951d4549de2549ea8aa982a5c3bd4a16c77a5d02255621cc890e2972cad482915589052c552ab99cac1ac479b556243053e807961a666b235053b0112e82a2a44c85ca65a1438a92d54afc85ad67e4bcadcdc2462a2e552bf22a23d52ab26e4dd524366a97998bf4144bad4968e33517252a5a12e7582aa6971d)
(k 7 5 12 0x11d4dcb53ec86a568ea034b14a17d1d5ac54217155fa562fe029920a8a859cb65617e9d0efa0c560213b21203155184ec0485cb4a58a580c551f2512a2a4954b9561670b5aa120befb8a85a92f514d65a1f67d0b34ea044dcfb858fb54a94b23ec9d08f4c9022cd3abf488a11430b162a9252252a19ba8290a5a9d216558a982a963ae9))
(br 119
(k 7 5 10 0x1124ac3fc7d0209d43a2444850cb502204874ebe616b526242d3a2a5131561eccb15143393aa0247d0910e256959bc2d6b25137264e64248ea6f15558ab4256a087264fa0ef435591d5ac55fe51c8a98c408529ccaba6e63958529374d21e3ab585843941273559baac1dd564963b0104aae448a768e4ce6e274a504a93a779ca04875ac2e46cb)
(br 127
(k 7 5 11 0xfb10d4b931909390ee3a9f62abf01dd6b0b529350b15ad1c5a8b558d4444d2e2d45a8fab1a89665642d1f4888b20ac31524a4e2102974eafe3a27c5096aa590ba44797e7d858ad53621c61aaf372fc8ead61621b2912958932282434aafc3ca8252aac2963ab5a183eccf4e88aca4fab125e45a64112ab54a9642cb)
(br 133
(k 8 5 14 0x3ec65c7474c7c7d8fb246455f6b3bf8b548c91b2c8a9239cbed0e1665a8997d9de5e404aaa022964a2e44aa848e89493e957c92552ad672a3089ce4917d839a5542991014a525519d3098fd5c808b13a8aac5448d970d25a2c596b9a690d21b150751da4b1f23ac362a774c90520ae9202435332d8fd1c4e48e9cd9626d4618c50ce52a32c4793165a544e51d988cb91bb57e2847cafcab99e4057e2fccf97a644c850ce44fad5f225eb55299ea31329f9f24ac7313e48d742556b3967b2e5a27c4ab2c4a89551ad42550e1367521e6624c91748750ea9512b4b1d33f4788f12f7ca4447848994ee754cafe2b37)
(k 8 5 14 0xab4fc3e47ca757f1f1214fd398f9d425d562ac289013c943a0afe2a25c67cd494aa64d8cf17e779ace4115949f57e9196cbc25e5a808538fe810973ea65223a8910999491d9fa4616248a2c9c8ed949d62b430990eb394dc366e50c55844aac972ca47212822d4a710140a5e5b2f0599692d4e61a21b2d9a84a92208e9d62aab4d98e873720a256810812ca5e4765a1d48ea1a739baac92a6f054dccc3791d3891d12a7f5acfd9ecb16a0ce8eccc475560b18e8819fa6d2f2d23a2966b3707f529230567ba425e520ea9955c4dc36724e51327212f94a4486139898ce9d9a8abcbcfecb12d28652ce62625c3ecde2ae96784d92d89cbc8a8a59584d54b139cba63efb))))))))
(br 118
(br 135
(br 137
(k 8 5 12 0x25e52738972a4f7050a5948a50914ecd414503157ccbc7c9531b1592748aa6c4656526b0d4d92954bee5e51ca98dab428e4b69224489a0d5dde244ad1023c9f5364dc9ba945286b21c7ca0a0a9b04d916a686c94528a14d93522cbe4e4343aa5f352422262a92bbc3d95a5253549444923055ea6d2ec10ef15219ebb211631915626e529526e26f5394c55f60775ec9c3d932505124a8fa9b2a60ae911b21a0fb0d97c543be52264895592950a95f20f45868243a945090d4b84b915ce435867506f4490d488cf434fa1ecea9b0a514b2708715a09153d9de0ab7)
(br 89
(k 7 5 10 0x11b4644b93b94bec1d54225c915e89b4cc342748f549f24350b8ed6c858977d88cd4e7222f3b4665e10efb475d34913a8d84e6b30b6091b1474ba6d1915739a3e82aa6761822855b350e947852ba51b50c2e3b372327d91e1157d9d582b90754d9521fca96188f1424786093947b9d734f2a62248f9b9374391b11f378bc761725)
(br 97
(k 6 5 8 0x9292921b2593b0410ea192adc54afc42c9bc9d82fb09742e4a2549cc2c8c87385a1c2864ab78f91b14ab722a28492a956f0513f9ca2b0b9b89bc2c10e739b8978cc45f68f)
(br 145
(k 6 5 9 0x2161530b3dc9430460c764abf02a64a88c2cf69d810e7b5cc2e3b1f0e746c4d673276087388756c7616ef)
(k 8 5 14 0x2b67c9259b97e26ab916ef97785895b3b252485379dba5f60fb528fb26f118a83bd0efb087a096311adcec22ab985c751e25c46c4563e3bc9b92c9d7a9909b3bc494674d9df275e95b163155fba41e4ea678ef11588bed7aad056e229739e762963a8f03ec548ea3e6e4944ca963e4dc476231f7c89cc7450956f977adea67309b6089126d6e398bf434a0c7c8fbe423d527484dcbd2efb11b7cbbe762729b08acdd6f1f1255f8aea84304c6bf26e6f0b1398a91b7cbbe3a1df2505e8fac1265373721a5c90d21a63608ef26c4d98c85ab44d9de47e6e86a664a494a094182c7e2226c8f9de734a50d1f68689994dfdd267132494cf5c8fb1564f87d4dcdc0a58faae6e4961a223374362a876094c1829b099306aa2e5370d7dcbc2850e4444453f053b8f942d1f08992a23374dade4f33)))))
(br 125
(br 156
(br 147
(k 6 5 8 0x2553748450d354be53170a5162956592325e43d6c9186d15a75a6dbc6595b655cc647c95a3a8ca32c4b9966a25c60ab42b4cb4b9d6ab0d)
(k 8 5 12 0x3bc1d6da86848cee332f0674a92f4ee3225d1f23ea91730d051a1e7719999410ad5cc7c608a99d55a14b418fd162b67098aa633d73112430d9790b7784d4ca1d5860deada0d144a8b9549df110b9acc2e3f570779968a85a1a11599c2c59c654a2228c9ec77c555a28b2304e9fca2bbcca8cc842b53177a22077c56c25ccc616172ad8cccceae7102569452b4ca2a433cb52a554b695290d14ea8689f1ce24ea67512a3bea69b0ce5c8991ce7556848ab45c8e7889d5520a2c117191b2c39ceaad77d162a53c96888cb6aa182750e64ccce2936f47b9e2b3185cdc4dc85b2c9ba325f5286f42c85c552a2a43bcca9da2842d96a5216952164ac55220cb4525f3b0ca9dc555a51439dde654641fcca2a49ba62ef7393f85c54eb17))
(br 86
(br 147
(k 7 5 10 0x9728632d322a50e22aa1c36c66b0fa254993b87d0de77172873587d12e7526536431360a2875c8770a1a086552a1d96530955e8a527c6f3e89f29424d54ee2948a94acb13b8aae50ea31170eb1503ac550d5ed5d2e45495264528a585a1c529150faa5a091585d359650494a76a51174552ec1749cc50c8e4d97226d8293)
(k 8 5 12 0x4d425d3625ca1b9e6b2942c2a59e136cfb281d572790b93aaa68b1125e5cc342a4ef47d0e21d0d3bd2e2f4a1ca44d4f6b973c6477865854d16271f0ea3cbbeae2a465cbc8991965bbd2e0793ad142b99f13222a99b843cdc294e6a291327d82ef11ea588f7785093a7b54c5ec7210f2129779f4792b84fc7ca08b988ccc8bca4660a2b92a4e70912e50e21cf25041950eb928bbd160e72e62337172a909fc8c99ca6aa3cbbcea1324fcdd19182e709bae5434d917859d6622167917b412524a516e9216cb0871dc759b92977d0e2632d1f39c0af57378afc44e68f9ce9b093479415caa67715))
(br 79
(k 8 5 13 0x88cdc465971f111296620b954c468b3f25e47e324c6162a4446630b263199fd5412aef88a162a66f6304bbbce7918cb434265053e8b33ac466f210ef23f11438255461d4f71173885cdc3ab0426f6d4ac466247d0d0993a95311a2ccc3e543778a93bc3dae6220f2ef65897528ef0734c8795cc443be6ee93e899c7c99b9c608891f5de1de7d216e92f8cb29516216cb0ab4c973110ab889e4eb3798c5486a524c882a2a8921aa1a642462a4b90d4e90520a8697c82a84973e816d02a15285b1154a8fe35b0c4cd56533ad3596284a18a1c8cf217315859210d614e9743829d58225c4bb2c2fc5459e2a1869794a5432e0a45454c166e4648ca8652a5275d327)
(k 8 5 11 0x47c98c2d0d197190cb748cb85cb44ec3ec7d3677885cc5d22771947cbb9d255ca398bbd971507f6590d25e21a7785b2d321dc94a54529298aa16cb7494d0ee4d9732314332e521729bcec3e8ff4d50e83150aba194d4be530d60c9c7790b1de979691711e8bc2c9b12da091798941a1bbe2a1fc9b0bd4da8c57cd64d9411bd475709b3389b30cff4393894c4d19054b3c59b9e262ce2f2d0f66192a1df331de5291734cc5131510219d87277484ce3221e2aef10b1febe4b852a8c869d2c343c9d9763))))
(br 130
(k 8 5 12 0x998a9a844d9970d47e4f0b24a26e4e45452d0e36e726aab982182458d84b97e99097609164e4d51524b27858b312e8aadc49d422cca194b05cf13166479170a773c6cba4dd191832714e93893d36331b868c329c4a8b3b1a4f1724f0b748a794193c2e3e2cc1ecfa4dadc7389b4b86b21a4ba6e4ec10891f56e35899b9d660fb2d0c194a1b274dba44553228277055d062a26e4f436093515729137331ce434814dc9dd203bc9d83410c19ab9e374789a442a66e8695718337399474869e2470d2dc92cdc4dd2a4d90d4dd42cb1821accb6183eb2d471f938b92cdce9f)
(br 133
(br 95
(k 8 5 12 0x494133929953213799c953a13347d1c11f1599cdd2b310869553232c65cd4ad8654dd0f254e881102cb4ac9c2a43d95333263151372710d9395244c58d1f318acbd324949b9279293123e2a996092526254e4b27047b0d2a266774cc55963049b95927596c313a11f3726f599984dcdeaa11c9b11e952c6aa83d32a662b3106d929253288925e3b996aa24d8227486a6f6d65c9e72750c144447ba44399e2a4944393392ba44967210e8948e4ecb4e88aae49b88a93b3388a3c9384793c91c9d3a49d42cb26e44cf250b04eb1d)
(br 115
(k 8 5 15 0x45926398751261ace69f1261acb732a46360eb3904ad54eb115ccc4284e613956cd4a19315b854d5636755cc745a6728c8908638a8adc56734713990d0c0acc5e4b39a19390759ca86939bc6c3a95a24c9c8635e8ec172a9ce4d6ef0c649673432c963339881427592b0424e6f1503e8eb376086b398751179bb052659055609378a93a26ec12aa99ae4eb358ea3c1d4bd989254765a4e41d56f374762a051a266b0d16e499472515a5b85696e1ce735392cde4e9b2222723d9d64a1d5152e496a87372c22644399422287398e54301b672512ca3e6e0eb255cccc3a496499733f9881d62292ae50d09d339114555a1d5820ea7324a1d5172cccd1f378eacc9989b173255b8992858226ec124e4d62ae94884cd3ae922ab708a9d566c11254d666b98e8b92a424ab9434d61e5234dc9c938755993186c555b13)
(k 7 5 11 0x4345b84c5971786ccc4c432d234d5bc6c13b4777c8c988c118213a878fa2f3144d222963b2d23251e4a1d63a465314762e07586a4b590ea568992cc32ab4e63bc4cace97314763649427cc4659132e982914765b37065a7448c6e3e898438753eb2c8698226b0d97c4e4604348ec96b6c344d6e770fa494494e6755ba6c1831d39861c94448eb1d43b2e6f27)))
(k 8 5 11 0x46d278a85fc9c5b94f1b86892a947d14a294609f66e295571b0ad9c8ab8dc7412ea512ead15a1ce6e5f89b2af494b9f583270752b48eafe4e127370cb3a9374aaae36262951029707d3a89756b049893a3a89d8eafe4711778ef18327236265373724e5987d13739a8582e71823045b8a19accc5b89d286fb1b738c11829b142b79bc745b9ce2ace7123659e5322af271363e90d4d66ea124e4daac9a96649cfae760a442964e093c6e6b375089d46c598b7a98b78d88dade1b150875093709b8a9f56f2773ab626f9)))))
(br 124
(br 86
(br 147
(k 8 5 14 0x24c3eb9c348fa970fb948295f69739cb40fb4b9cd3e4dd1347d0e7907fa863f1d14224e3725043a465a10ea12a89710e798a8a192c342761e26ee712221c753c82169ca1caa3b508fb2844bab28dcde5b3586856e5f0d126fb1f624e1ae70ea978a825b0d43a843c8931428786b9e4ab303cc341e61b154953614a92a66a18f91b4941cc6b4b84b95c4b9acf2495430d89adc77886c4d6e27c43626b74b88f9a433ce6794a8a69130eb11349cc7d8638fbfc9b9f61ac1acb785d342ce17398fcb49ba6a28ca715787d263f1d0b3858ef0d70b0a273c4d3b2513e7d842e22690a6755981acd30b9287506935a5c29a76261a54f0d43835a4a690d244e5242cfb236ef968ff2361666eef8e937869f449442c92b3a587786d7392459b0492a3626ce6699b826e270d7d9d526b5)
(br 138
(k 8 5 13 0x2233711e4dd3939c3c2d61a496ca23ceb5f05719655caa739b9378f8958b32a62ceaf119b9cc2d6af0d10e59a3e1e23c1d51e2d61b3946dcf35088d4cb79b84d6372b7388f0d2970e6479e41a4e6cb1260af113c849d5cd224e36b577c744b89124c979a835cd4f224d6a25cef07d4badc25e6a25d6e510b7145de8dd047396151e6a8d9e4ae2af37136504f2fb26a51d5713695878b777a5c24c95678ee859de4d86925d6eb539c4c85936136798993742c0528ea73aaccdde9709f9b89bc2c3da7e66797d83cc4c4a5398988f0e2a69ed5399bbdce2164d4f2fb6590d12b1f1130eb3549a6c6581f66f337d941272868fb3789c2c9b87d1f6759989cccc254c66732d0e2366949bbd6aff)
(br 150
(k 7 5 10 0xe712573c3486c3c8d886a6eb587adc9b850d1c4a89137cdc12277508f67205ad4e3eb721f474dce70b10d7d8b587888bec197398788746dcf0d9a891c449593a4de1e1f4938dad5df3b14a28dce46c4b812f2b4d9f56aef889392222d6724bbbe1f1d)
(k 8 5 12 0x5bb9c7f81ccd232d59389ee1e970f610f3da44baa112223dce047c6e1e733c83c9372dcee264e63b509544b87d5084ecd450ce61e286361f68d84bcd61e792161cd0b3ea8596750673a8499d4d24a4fa42c44e16ff9891312ecf26e9b04b9a59612e6989ade1e073c4cea85a4e36b50ef48d4212ecf3fc7fbbd6a3bc47adc7f8b788a5dce44d231fe4ddde24cb7126ef39ad45b85bc4c5abbe72e78d844d471d94a3aa8426d16b50873489b3a894adc7796f5b5085ba2c3be22875a9cc11eb79b85bad44cd9e75658ff2b29bcbc3c9c43aa6c948b534ade26445de9787c7442c85c8d42098a559f0b226ef5a91112b444b34ec4dce23c24cea4a859c2e96b509389b9e3725))))
(br 90
(br 91
(k 8 5 11 0x94c2c49e168784e64f0b2730f9bc340fa5861298cce1ecb26643d124352921a21a3ecdce70b03ecde5a114cb4de1b0f4dcac6588728c1466f93a6cce213234f852aad152730d11b1f65a1dd242bb27998aac4537371568590d2848ecde66cb87c7c99a5653427e9b2ba2840a574d928872844f90e7914550a048791f22b2ba69374ac9ba7e221154fa2e367d969114e495d151b1335165622492d16374d22233902871164d89bcad0f2464dd2bb6dbd12ab8ebbc55894c561e2533712e4a4e70f1378792f053e8890894cc229339ba5ccf2b12f13797a5c920f33512f516083ba045648a899cc3e1a33c86a5c4486b4b8894d99c2c93733c8760897889f63b13)
(br 101
(k 8 5 10 0x3bc52c6c3bcfa4b885c3537152168a88d9b65a25e1a42d151364dd1b5fc34eb390c18a90b414a2c569a4dc559092229740bbe5a52c889f49786cac117379a89ccdcab4d85087545913352969b7f84bcad1b14a21cfa4e5032d1028d8ab8ac8c8d9fe0b27526c9ca2421e9a2c6227d8acdddf1d256137298a81367db0c4c4a44dbfcfb15ae8508ff3526e12e8955a6c8d83ec449ccce6eef8e895263630b38fca459c6c5591d88a7337968972c226e759c87955a6e1b0f)
(br 81
(k 8 5 11 0x2cc9b093cdd6646d4f0d059cde1a494958f892c7c44adb379884ace49ba1293d6c4364e4244350f2708f9fd3a5992acd3e01fd3a590679ba264f2524a9b95c2c8fa162044a4ba9521b2f938952761027da687d0cf5796840d361b279581024a53e9593c2c96c541374d17e4f0d9cbec4c65a4c5254e89d2124d848cc68153cb410327a691b969f4225262250222a8149498d7cc667958fb2625d2ac848959888747d3a47d1b21688a765a770424ba40c569a26e5150493caca28a229a5139c56227d4f927029d035513e409f69a47e73151364091f448810b68729a9f3ec463aef)
(k 8 5 14 0xab6727c4953a4dcd4436270b08abed2a23f4784887d04509271026726f0b9c89310b93cae9b253690b47cef25297c3c24e16779375150b12eef14749c6ce642c8dc9c24e1677a069b2b3e84094b0b1378587f42c3c8b33fc9df649e3e2675712b1b7790b149a5c9d372131f13b3993b8dbbcba9f21625d6649e3e2555746ddf0f2121663ec2c498673ed5e6e25c24d0933a554505998e4e15fb1c9eaf374083ee4e6755824cb34fc9e372b9691323e899cc598935549cc94b222c3b508b33fcd47fa3e92c9c26eab898aacddfe509133ea6e3a13625e6715189c7526791261664d4f8971278ea4cfa6909f3987700e4be5559a7c17d663ea4e4e1f49f85a061ac1))))
(br 82
(k 8 5 12 0x304929663ed47272dc96896b064e2562567393cb489894cace67d2529587da2b2dde43c77a261ad327d5ba5c929133bd9644d2530477b2c8791e44c92bbd966d9e8495df2b1973b1832796aac5b8ff21eb712392bbd2e1833d0b72c9dc878775b884bbe4a3d5592721c879de970fe9b8ef369393baae5a10e8f226c11d4609fc1833725339878911f626b726e8d889d664aef23e1567fc7d832750c745b8b711589c3cee11f0f2dd2e24efb1f64a65b1f0778f90b7dcdc93836c9d563ac4d422dc96c2c4cd6eab2161ce6e4b88f132b75585d0991767a284fab72bb0bb0c3d9623ab70fb1325a475ce8994f8f91f44c96b049993a8489895d8d3760865cad1f96aae3625b0b2ac44d6ee708989f5bd652d5089f474ab8f896caca359c9e4b05)
(k 8 5 13 0x23f351139491f2b337408518d68148c9c47885a3e5642ca28a348c9df61032710f9bd6494a17098fcb49b8b8cde4e01bcac9ce56fb9bc9e1654493cdc2464e84c2e3f4d2262131f85850cac85a7e4f2521628e99c4d9e4ac55851cb6169f8f9154ac4da560f6968acf46188f1cd2d42e5689d5e1ecb24e2fe5617f4707d93cac93a022447d091619b63f0ba691f28a8fcd443e6f0b061a7e3e95c9e5b1b088cb5364e47da042373796a664e1e4077b485f9de367948a647d94ea3132174e21328d9019ca44618ab4c9c65a28d42559a9271321ce4bacce3351ce4c843d1b59c051e79284ea11e25b312368f5fc2c898a18d896954a393b9e4a9d))))
(br 119
(br 138
(br 94
(br 71
(k 7 5 14 0x1110736089307b176a673889d44951d39c3c1125b1e48785b2a9ec58d5f959090e25151d40ce4a263998ff0711ea5498a4a0bb1b0fe3e8eac128aa0c954a19cff4c944182754a9e4e64048da036726284c9546e712a16cd61545b3487fa24da2565d3c88dcdcea46c8fc24ff3191d2027f5189bc7422e358881b602338d901929647fa367549aac958ff0757fce6664ac989018483c8b2757f9398eccce697)
(br 81
(k 6 5 8 0xf621ce6ad0f65c97c93901849398e84dc750139b9c12a6942e561cf098e88496f2b12d84c7502b50ee4a8917d834a543bc7602ab)
(k 8 5 14 0x2469b2364ac3ac6e2e930753ed267911d40a5c1d68643d6a3e8a99f4408897f9e4a0aad222026b2267f0fa809cc21325409319ca1eb506740831a04fe2048891145e6275399e52a21e7d073338fa691638990f21e91abaad3605b1dd5610c770ee631fe6b15d0c87a721d439e66637f87f9dd024ac849fe3eecf3349c9885f666ff809550d76149657573999c9c8e61f5027b4bb040c68da46261f7314049b9293f93188c3ce67fa64132737d87b46c4dbfdce11c1a4750f7117d9cc4d88cc9d5739bfd2ead0e62449b2624c5324c536737391d46c495127307598a6d6a1360814dd351b91891a1aaca189b9ba5e022ac24a7373a248989591d8fa0556296731f56a9b0fa4d89b55a448ea2618c968b67395a5e12b7)))
(br 86
(k 8 5 14 0x2224cd2b47b9c498878fa521ec949cc536462469794a2c4dd17398a1a528b32b2d4a22e32b2c2b96a12ab991821d8ce60a6734f89f45d271112b8c933aaca4eafb0e60e994cce1e32c994d415c9f29b3365849d5687293ac9c5c8c19483a6aee72e61713087399ce5a94a16a9312673a94660f33739c2d686499f44de520f6266472b9f52e1ec6144dce50d96a5265161268f90b3065355058e6e73889e48988f399274a6329715524f299988789b9c0531f6a6734f94306d93853a6cdd26b53abfc222699b89b0aa9d529459948f7394532d2e21c9327e4aeaa750a343921499a422c939b8d213e2f3432867d49a424fe73373abfd6b1d)
(br 90
(k 8 5 12 0x116539123065a1f4ff43e8239c39cfa65bfc32dff0b0ea39e8a85cac408b73a4fa9fa6a941fd2aa08a50954fc269a1fecb21e5bd0484d34da4247fb2d1b1c4e9027e12b740d34fab11311264264a26d6f2b2630f12e4256e7536827c206c33d95c244b4f22c52b1570f0c143a7d2b312e884adca69d493c3c3989692ea1c256e2365f1372e83ba069a510b190d028751a7cfb11089558ab4b83aa2c3fd163fc873e9134d5294d043a6a7c3aa6c2ae5b095b84fa7eab0a69f4b9d2636e708da5755237439188945cada1c26cd28b9bc2d471d)
(k 8 5 14 0x44a027d14193cb48ba1ea088f21f2996b0446e822651e3e8ff1373a932735045183f8eaa09f4e68f289452034129a44e828921e5042ecd4e68f1134c91d809956ee72324de8248c87ca424e9f43e521ce6e3d0c64a481a1a541ace68f96913202406872307b3a873a6eff0a345809ccfa4248ea1273113849f56e12115cf72912532c8ca0893cb66a43e523a63a7365a5c0f6024b61e4794d1129125b1d2128ec056e424510bb192469692336d9425b2984d4c7fa1e516034125a2268290941424ba74c7596ab))))
(br 142
(br 82
(k 7 5 10 0xab12dabb2caaa1f1b1ce43c96a86ab6585bb9e365d15649d2e25cab5b854e4ecb8c8a355428451d5636b773d34509274b851c9d5609747d4e1e5142856e93c6dcf2524a4956e23c22682b7152cb1552824dd1ea98dc955625aad26e494e6267198b8ad91adc2ae7323317a2b2d2f010978c927b3839c9c8daad962373711b5eb9e16127a994521e66972ac999338c96ee784810eb739d4c4a4cb50c2e1ee9)
(k 8 5 14 0x891ece69d0a74d9264c427e539ed029b0e69f93992a744d8939b893a0a25d2bf26a9294d9685bd348da3228e7f25848a310f3da74a0ab29b8659aa25d2e709347a624dd0f21f5b1d243e1279505124451b91aac9190fa9a8a21f0925a39c451e145276b64644cd3b557f995d2244496673728653667095ba5c2367573849936e72845084399446d2675266b713680af5ce7b9f9252364e572e725b01919191d411e9b9992d0c68bd14d24b5964d52d5ec052ead1550fa35a1d3a8f8bd4d8569cc5b97a9b24cda136cb10ea34487526c58ce6a0a2426d2628626cfa754bab5fe1275187387a24a994d9988ba04a6896c9ea67365a5e12b5))
(br 94
(br 146
(k 7 5 11 0x12d094cce1e48e233108f8c8be9cc4cce68f24f43739114a488cb413aab25d3626b1933ba425333129999cd2e8f9588dcc52926a23cbf0b79887747a5e53330c14d844936b7156c18f873445d239c4ea1659d2e7347d4e1f0922291a6616f412fe3647c2fe176146e1301)
(k 8 5 13 0xf69742c4a94a2b6171b1622fe162c64e16f0b54e1f112324667647dfe48c3493973cee1f01182253430ab19dce5ab04ea1ec3a962b5085d5e22fb2968dc66563044ac660203ca3ce71b4461f092962568a568b513639b04568959ccce47a5c56a962574328a674b9142ba5687d042f88f24d5a879ec2f96e9585bc8e1e2b6270b888ab136c12ca9a9539d9354ee86156a587b4bd941a52b357485aa6a2f99e222941f54a970e64dad56f2b22654e4e183537483d91f5b88c3e12088a766a7b07b888958dc8c5b887b066b091ce39e724e61e91a2214b418dcee032d))
(k 8 5 13 0x7345d1e2668f7391722ee7a2c041a47d0fa812ac534fa5350255adc1f656cb5289d13b0f0adc8d0b5cab465aac17e5656a4c10d46236a321c796090b91a7c2f87d5b8ab0fab7878951727d4f839a1c4ba4d0b569a425d962e49712f610a9b04a9a5e570933821ae5090fa97217234fa06222743f91289a944c65a43e6f110295d3274f81cca6c6d4b4b858256a58dcf429656112a551a766a27425ac1a9cad0f88c264ab5))))
(br 115
(br 130
(br 82
(k 8 5 12 0x4cadd092844a87db490f1229393ba421e7d7490142d6e474848ff46e6a956090b1331b10f3ea3ae98a9ac1cd2a2334549cbe1b5221373ec9d3e24e99c650b13793a174b2ab0909e9cd3e0fe6d4f656a160bec8d91b0fe9174a9c4388713e21693c7513373983d9a484a2b19067516262866f274094b4645ec9c0db278592728e333792acc4ace6476164d499d0e324dd0f5b85f4d5152122562a26684c64da912164650b84c742169595c3dd22a515126455872b0960c25f90860a56752171d9b9ce3652d2d2868ec2ca691d3a91d23b2b39c6c2127359c3e4a8f)
(br 94
(k 8 5 15 0x49c8ca4f3f46c49c8bd152ac128a08159dfe4e5f12e25c9b3044d84bc34449367334a664f252dc23c26ea385927bf89b4ee86e9047936b385c944551f1b408c126f251fe2de6626e4ee90619fd4f1b4492525c44846e4b4384a3c434ff44a6ccf1d16e25d828a89fcad254d9158989b25d7f24e4b8892645c85c9ecd30b4d87126d1f2559c3c9f8fb2962669a9951225a654aa3c29f21478fb25c44d6f33449134ad0d822648ec2c30c9ba7c3e4b0110b0974ac4cd63ec29cad1e2272d1661fd1f4b25c388fb44cd72711e89ade862a693b04bf12b8aa3e3691)
(br 90
(k 8 5 12 0xa12cd1312e22b134dadc86a868a84de4ee907140c956626f1526f2d2860f74388ccc3aa860a350ca27d74c9c858f65981fd2ac12cd47637da7c455822de1a12985ccd1b1424d89ba8d672792c7426649c9760c9486ba56615715093a052a2acb31ad2ec189c3c7fa26434899a81d666ffa192525434a24a292ea1aac42ce622b274990f0389f4e7154d87959a7dd225444aac1ac71598714b8b903f2d4aa043f895093a05672517cce5849fc843fa3b253aa4d820889d4d69728a2264f9f65242d4322b133aa6d6f2b)
(k 8 5 11 0x46c175d2c31d29292714e7da8e7a244b922f091464ae2274c9c29e8e95c6e9a890714947547a5c7da5623c47cae362565d7488f257115fc54a3893958732e5331337f90b465335ccadf61d54b0733a923271473ac2442cfba587324636222accac919394784d34da1b487a043f8a18792714340db4b9959767a2644c849cae86bf252a189f50c2e8df2b3f92b50e16fb2ae74843a2a2e4ba6b87a022e44acd68148c4e5ac1))))
(br 128
(br 94
(k 8 5 13 0xb723224660c86aa7500e7338ca3d8252d5aa506525f0faac348792321e50e473bb2a3a1a421e8f3fa7487aac4e6262cd1385cdd4a21ca592f2f1139bb052b2d12d91823cff170f6434e323a587b48c9191e6516691166a59c831a46b93fc7fa1a48e5f0f0b39b89ca461a1ed732d5682868999d6c48890d545cc64ea9b099a96168f5b89e9acb32424752b2580eb437f92c9ba8e160fea3267198b8ff87a3d833523214f433f90d26c097ada3e12b38794d4749984d6975b59a870985840c2c438a34098c8e8a325e9dac9c4bf09526f193190d4e4e2a71724361e50ca384a6e47251251ad662b6260fb5186911348c355b2d273419a8fb425130c189cdc899f64e55aff8c84d51d9bc8c4be6e86c4d6f15)
(k 8 5 12 0x222444ea1d4929e485c45329d1660b74bc4e8a21d2d10f5d5164a3ecff8a84fbfc4b98259d1485a77250b39b8c1a2cb44796623d6f158e8a2c94599337d9ff152861e56626b0b04730ae51e1fe479e62b1d3a94522e456768f22a96c34455138691547add32ad145478ad1464aeee2acb39fd34a92726089ba3cb356cd425eab9566b89ade2a50c59286ad29c92899c6582305fe1cc96cdcb785a3c42c85a3e4a25b0b56ace3aa5))
(br 125
(br 138
(k 8 5 11 0x1024e58226c217373ea7dd24dc254849c4bb350399f5161c4eb0b88ad49e93759937479390fa24e931fe320faff2128f85d358227c49e3249e174d1124a847cae7b3574a948589495691c669a11327aa93b46493c2e56bd28a49d7a2cc88a549b3a9452769912a516727503aacd0e14aa326a5345851622750eab549cdcca216998686b1ec9394c2d673130750d30b8884a91c7160a4dfe15c3ca2c24d367507560a551ead)
(k 7 5 12 0x529d309172206720be1ad0b40ae495a544a825c930938a741c4f64b87b859f53e21c8b1170b0fa6956c4412d39a563225c25d2b2d56a12bd242276a2ce64e28a9ace54607b5c9e42ce2e4c89fb3cb62227c8984fdbe8644d39859d442d0221d3f2d12759844502b34fa8d6a4d451c9d2b5e84bd9c5d216992964b91997af4173434385565eb325d261d54509c9c4ea4dcbd3226c975ec9d5b0d))
(k 7 5 12 0xc12869595ae914a24c9b59c1f47b499367518313286126479d6562164d9d49aa1e26ad8893523c2fc8ca3cca25c4ba266abd21e153374788c9873d53a95d31d0bd2fd8224d5a122bd11d3e9395e87d2557ec110e5052621cca233679c9195e822e37192d54e2f536ad89c542e4ea4d5122641d4e28f4b9275151526a4bba57a095913adaf51229d2ee95a825e6b1316a4bc9c899135ec555b0d))))
(br 130
(br 82
(k 8 5 13 0x11f4dc7fa12bd0b746cff44ad42328f34aac0e717478692328aaa489adcfa9710b5ea6e1fe3fcb67d9619ba256a1962a4e632d867d4bc9c3d9561748caa48c87789adc25e334d368ff0ef270d2ab117a7a5e7a910fe1fdfe1dcb70feb52e87f8fb39c7c8fa17150e647d6b1b073152ff4b8974dccb0fe54beee3273ea7c4ce1623c4651e913fc479670ba588dc5c7fa369f398a71fe9f236a28b33fd3e29d234b09f7fcde4e0ee6722a998a9266876588cccca347847e6f3313d99c648ad0cef171528ac4d5626e8f29c3b92b7f8cb2b34b16f159bc5d134bc7411d9d94b549474ee4e4a616cb24e85cac3b895ad61654d4ce652c42e132b1528d9592a5279bc7c4755249e524548f42c8faa414cee454e7279bb2e6654c2dcee0ca7733d04152971e9f4938973baf49b9158f9531d8990b09f65c9c0a0c2d7a8939ad5670f)
(br 94
(k 8 5 13 0x24c42df6951364cdfe85d744262e3fcab4b41f70b4ac2582732328b86326dfe971599a860cd416df7454a840912b31473f9b9592130b92c9c3fd36479272b24b66f175984d8f6a3216b39f899a168f08f51cfc2fe4e24f591ce2eb33392714e7f11eb7053a6f4345bfd0b0fe5b8539372714393c25fe137418599d131d08f0e23ba6ccf0770eeab0ab5b99f5d4d9844c8bf4dc9c5f96e4345ba3b634da5e662fc93cac4db3ce61132712e25d9e7724e252b712e7bb191d19e7749ce29b898438df2707f9284499ce62264e9b0a3a26894da5d670f)
(k 8 5 12 0x4b449d9e4b5174ba0415393cb502c10a9cb50223c6f07dc5c8acae5a6961a4430e4e1571f2328f91f44bfe1223f1524e4b92746e2acb3e9272864de4f2b96a7c44d379382ba5c50627274080de3d27d9e217370df298a9f4408679f6824fcb5970f0953c8972256e21a929fe9b0ba950da894983f92e7b0d23e92a6704b9f6522eadc1130d4d8baab8782dce63489b26e1fe1eb3868772ccba79047e13152ea54518938a87109393c54ba24f15216252fb93a1e7322b1b09739bfc7d89316e859ce2b37289f53eb5)))
(br 125
(k 8 5 11 0x10f13e7d22e4dab44aa1e2555a4f97425c3d9cc59879090f70f12f274fac49b9198b91307922e679a632955692925c678675a92913a954ba6c4be5327879372129b84aa6d2e5264e670aaa292923f458c895034a5d2b1996897137a5a64134aa799093b93ab66abd13e42e1e1569543c8fa7cba4b496a7c8b89b0a639a7e4e1cc87c2e6e7d58855a174d1564649f11e9bcae7b351370b533c3c3392327534da4dd170498e6b593a7ca589b9cc39c9e1644cff0f3eca54a2773521613f3b9aa648584d9a52b1126e2cd1913289a6e1e8b94b0e69f93ca55b15)
(k 8 5 12 0xcf4ac649b91b8c879222892ccac3cab4196a2a6443d9eb13295a23c4b86925c8995aac4bafc4797f0f5e8a72244de5629eb621e8986f43cfa9b6084d9f41de6e5399d2ebd14eb15ac3410f67ac4ca5689b33c9b845a5e322328f137127271174344a62bfaa99408b38a257e8ccd57a286a749c548a989c3c67b0230e7e29c48b2e4e49d13878ad8cbb2c641de969cc2c399354394e5dcef279ba845088921d9632d1e1969bcd444e1f193baad4b1d))))))))
(br 132
(br 106
(br 115
(br 128
(br 137
(k 8 5 11 0xa2d0c374a535adc09baeade421234d2dc3ca6e732322a5c84a9ac5ca6d6f2f0a6a1a9b12fa6a1b934295b4eeba274609fc9cc2c48837b752ab730897a1a2debb6913642b25732910a376529c8c112add4668a1fd479ac3ca2a162f4be93a5ecbe6a22aa52446ea556e1ba8516e2867fb7d14a7a86254b32dce62872107f358cca78539d6861ad6e6142d34a48a52456f15b480d67db4893215661928510a7d3dd357333)
(br 161
(k 8 5 16 0x14d0934795153d2c29e973313510b4d53c644d838da5669f93999c942ce4a9f8928a69617aa5c942f6ae9fca6ca23c5e8d74a69a8514e529834b09d214f64fd363051ea3a78add749ac644ea7f299cc2c9497229c5e94a85518a721c2449ba686537535b28b92cc6dc48fc2f4b31586b9661fcfb4d0d73d9369aaf44db742cc9b8589b3754e29b98dd11f3335a149f87126ed29718858ca4adcd45381c54e97948979ad2e1a214aaa750d37673170a30f90b10a25cb67159935538b90e2173550dac931dec53a165b10a1952985a8d1e17b0d5243687942ae429d0aa34d87112e85acc489724e8a342cde9b038a144da04de1c491a4a9e7e244097b4af4b927453ede634d90c598378713d962534eb6917a3d8ae9ecea854d85ed3d1f0b071b49021025a4e29da4a9e9723)
(br 145
(k 8 5 13 0xbd27c328e229ab92f616912662f66a4d4855ba544a89745cf216ea329e1aeae631469cc5c4baf50ab108f99899a5e322e48506f1e8f2912556e7512a38a743746d388529c5222329a90b36a55620d63898c734eafc4b85ea5cea11e7b13e3d9c417a811edae28c4d4e28fadc2d3ab30f6214914743da74e20f626a4e6937fabb5c9fa9642d3e1612add08131af422c8e22c7b12b1d38cfe32a712f5193914f2fbf97f25442ae4911394bcdab11224bed217b2f45d469dad8691472514f2fa781b573551461b49d2c88b3ed3c4e86d5380a2734e8da5751b5e7e2bb6d17aa495ba8cbca8cec4285713b4097a205935b4e83e9029d1b562a32b64a83cc350a12a97d3c4790b5b36ae6ae9b)
(k 8 5 12 0xbf04ed566a4655b9fcec1c4bfadccc2e49d4d93526a712b69b9d8a707b205ae7f1929c8799a87913ac9a8a6c1fd4e22b5b4dced462aabf0fe60b5c9a85cd546e92a4d53b675f83fa7460a5414ac3676b9cc5fa321726b17373182d73fce667170929cc5eb042f66a9799899a745294b5553a711ba4bc97ceceb1959c3c1559fa6d5b5189cd5448926d70c6534f61727b2fc39926d7b988cb048ca4a536df6935d3e66243472733310a07d5cd5d261ecbfce43da734711d40927334eb5c949352533f26a85b28a3c95299cd6d670b))))
(br 130
(k 8 5 12 0x125a19520e2dd3a9272cc59d74389435495d3ab768e287276bc4c489ae24e9b1ba5e8bd3ea4449d369f098a9b2748b5e26153191822cc93ad459aa68e49daf1349c5412b316b83296b312624b4a3aa73148b5e2626c60a3c5f91e60a442548531b5e861ea53c5cd0d3617e5acc62691096a14938a3a8725aba558246494c9496cc572d7498b923ac127e9893f23b4ba1a6c12a919893112ac1092d2d8293a1b5c496862d45ca4f4d988b925298a44a1a62956bc4c215721f51d5a88e94b3dad53623a9354acceb0b26626695928974fc30a542e89543aa6861bab92d4998b992c74ea454429674b22b17097a18429ed471b25250eaf136b89706eccd7ef522a4ce2e1b617310da25ab58ac4d22a7)
(br 127
(k 7 5 10 0x9f94d97a4c2733592ccc8c92232464cc41ad3a9a8c938d6e66bf1199c992938a79d843e3211f5749e4a4fc93c96f75b858c903da766a29c93a74e21baa998d6e66b314a4994d14e474e2536a2e90aac9d3a23cfe2fc2d54e9738c966613a4dc742f672b4c6424d4e2ccc9ab83aa4d3311f579cc961743)
(br 133
(k 8 5 11 0x59a929d0be1669d5fd6c4d88752894acd3b130795497a2520db5b3cacd3a226a1836d6d6679286136bd0f29d59c9436cc68e750e248d721e5361b54e0ff4309b4ec8c935f8287233c94396ce6269114e2fc8da9e624c4fa163312a7132e22465292d0e5ac90a9a551b1695eccc489ec54896a9d222dd2a6d9883c90a3eac45492d4a9224e8b7a9ca42a4e62635d649d43a8f613b35288953289523d393caf6461526d0da93125409234a4f64b4a70793ac94da12539a049399a7566d7)
(k 8 5 12 0x24c6bd0c4e87fa6c4c5c921514ae5b6fa1d43ed169a1457b230ba24aa55f83eb26262f4a917a4289f2564e54c8c1e57a976b86b9931710a6485d48cd43a875649130f7239687b6eaa54e1fc4789c9fd221cd236bafc5e87554acd3b330e22ce8e9c81eecedd548a9938a9152dd16d48afe362a426c4aa3c6b9686116cfa1ae9513e852a4bf2313625b2347a5d6207f2f917a89b43f8499b552d7117998854d952750d723d924d86f44e5a44d2386a454e14791d0c4988f918876eafc1ae4e24d360ea7b54acd3b29)))))
(br 124
(br 133
(br 78
(k 7 5 10 0x1669acac9392d98859cb4fe49e5625b2921d222965105ba5a4dae10f2b2632d87afc1de26296750eb1312640cad6643c18cb291296a69d449cb694b3ad1e4a4ad0f96976621e4a588128e7325077409252c9232d8fad4093ce54f3196839b5c35e669b1361ad86399fc8f9287744c4c4ee09398dc5372714f93851a47394b63ea7319130fe14b939ae734d8d71fcee2967f47c94eac9)
(k 8 5 12 0x18c126a731c7c35d2731cc592912aa4c592a5048cc4de126297474d9d56a35cc31ae935fd346b9318785b64f31648d72535512748ad4c9127489296bc15261af152bac922a55e4e2630589889d1e9ab53a9f4928255af31059b264e6bc96b60f33926c65842b25723254a35c879e52b5716a10ea55989b519ec1ac7132d86918f82fcb55985aace572716616ab39394916ac92460a1225f9c50f1f12a6494712a48d2ca491fb9d5e0ad74993f2aed70633691f24e63127319b52249d4ac904a88748ce63e4be4ebf0a51672b938812453f15594a1492a53278fad54f2d))
(k 8 5 12 0xb50fa910b7133a6c9cfa9f0379f522d70a3ca43ea7f5d1618ad364e6ea4c5292a489475a82fcb5a6c9e0a09ba3c9d31043c9d4b3524f230da5a84dc54b5098d7cc66d48d3592a713526698d364e47c97a3e4ce63274d88fa6c9a96a2a7352af498ac9e4605ad7cf5a39478f8ab28e262c94dd7e67276ea7424ac91254db765621b2b24e07b64a6e56dd5384cd369d17e4cc29e9b2764c362a1dc0b993a4e9a5353a9b0914994b4dafc30ea209ba6ccc92b0ebe30c0da91a6ccd5553899d349995330b33a6a9c4ccc63b893ccd37250c3a6d2d3ac90ee98931a9857ceaa799848a66632a64c66628e1dd927f92a754b93b763eff1ba2fe562765acd62635c1c66b2b06bce5279ac4e6610f474c63f0f))
(br 122
(br 133
(k 8 5 13 0x1274ac4ab5c959af2d0b74a87d3a85d1363fadd226b9bc9993329a24aa59865aa50f2bd3f84964e790b33c879929fc5987faaccd3a254aead223ea791933296aa6d23e20517598a74a4a5c5eaa4bc5ed1e469d80893a0a9304a6d27b49ac42f5263689b91a544b5261b44d6669b9181f652932fa91aaa8159a75ae08735a947b17a8283dccd3617a9d21c8c2053650d1647cf71317a49c8294e50d0f47292d72e86524e43d549890f2d9ca4d22bf08f98551af814f1f91a44ea544082a732d22759889189165cc4fa1843cac41ee529107b24c9a24e5212751c8d628522e5f8ee50d964ce264a45d48894934e2a5146478631cd2644c939af29459b65ac9)
(br 139
(br 78
(k 7 5 10 0x14e9b1c40b6711975594cacaa88f1dd362ae779ac040e73599cb49587108fd5d377d0eebe877659d646ab1361fd4a51c86247550f20f6ab33938732469b0f335808492869b049998e6919b4514406367f40acdaebf145b392f4d88749c80b2d2250c6f1556596593825d967b4d9265608fa58c34bb2c7f25659c9c9888f9493359a6ceadd)
(k 8 5 13 0x9190a9b25a4b5920f7236eaa41d64e18cda21c4391e710b3a59fd4a166919b55211b91a457e2cc9b192a96e8869c4a9152b32560eaa92d8a98dc8d2f290eaa392d9587f26c8d8a6c9d4b555f82a6cf4710a26ceb2b6e87f1b46e8319d52e9112f388a898497c9cfea50eaa964ccc2f511918970bf235588f0f29b17a973a808f31c8d2a1ed36bf6b88f83a9c4a917d1e1747d29a5f2a5372306b4cca747a942165256e9a9987524f3386a5d92b114b649230973aa6e522444d8615ba5c4d95752b24fa4d436a6c4b86d4dc8d7a12f6712a75048a3e967f08725e524ac9712f454a8970d69542adc4a895428b325f133ba6dbb01))
(k 7 5 12 0x139058a6e4747246a701ad2a856eadc94a6628e739192d4142190138c8c18638b765282a1c4a4e24163747a18a3c145154e2c4bda9e5ac90aba393add548ab0855284a6be919852add5bc7c4d4439624a52549d354a16f29968c924a3a8a99494eb382855c84a38cb539474eca64613988ccc3f92365a36a3ca5bb27)))
(k 8 5 10 0x25629c53a4e3e24c9f5889723e7714d4eb2c4b90a21a18d3aa548a9e96b502764f55998bd24a9d13a5995825eb6b110b4ceaa9d8e89d29a3091d4e9c522bf0bd4b897989255f8b32a65611eb305aa94ab83ca057ab392a76160715fccd630f26608f87ccd664767e2d44aaf44ab5c3ea46620e29b0fa3ca7c2e8213ea445263a36aa62a2cca3ad4d71ae1ec54c4e622d62b1f2564c63e14b98c7d2224e98af5af0b4986112e9527e4fe161b62a0f66d4baa425d7a4b56ad70da2fcc225ab58aa454f05))))
(br 78
(br 116
(br 142
(k 8 5 11 0x93a944d8770c72710243c2d4b552b66581e64abd216a559c3ca1899c949e8938595593a957e29485af566e72664cc730fe3ba4485892cccee454a7cce4e655287b25c31a542057f1596833a049388724c4f66673aaa9428e6628cf296af5ce2fca397f7317e7923f2d044a9265a2d6c49d469989727ebfaaa961eef2b6998890f60e50f4bccdde21e974a8cf3bc67c2c1cca648a164ed0b65887aa5564cc99c2d9f55528cf12d93cee2afb)
(k 8 5 14 0x112d714a2249b5e9ec4b87b6583f9edaeb116245d4a0893db5d7b0b1962872f5396229d7aff2366b84f8c6b1262a58589592e9f888318feb12944fc464aef0a57f8ff35d620b53694a632cc49a72910b35eb5e1622a911deff4449392524b5952c2c42cc60c70b999176bac6aabf22e12e206571513e55895a2f1522e975ab844392b4b9333daf5df2d166434ef10b27deb595286d27c1b62ed71de057b3c55ae7d115999aebf58896d0c96d6c998a9d6cb385c9492bbc073999fe2e0f6b38592d77b5d7ae70975893347dc24ed7a2f449d7b0b12a1c59e33d3f117a90b216b10b52063e2544acee57118abec3d87b0f69758959528b123e4cd2ee19689712e25d6a9b0ca25cb54dafc4d8778589996a9b49eb2b314a1ec4f67f5388bbc889c24cddf2d5e85eacc4d83f8b54dc957a70cce1b0f))
(br 81
(br 119
(br 110
(k 6 5 9 0x19c429fc87a946189524f154fc44a392b9984fa164e27e3e0ee9f47d6a1267a839cacce4fc7e222ac24e669599c21cb228a7e4a14d8fad636f9)
(br 135
(k 6 5 11 0x4b4659cc55a4b270cb99939a98a59287091f7cce499a22156439133f23ef99cc74113114082ccd48ea572752c94e6b52228e88f92843c46b63d91111e4da4f251353c9ee622148f16a47c954abd)
(k 8 5 14 0xf92221363e98d6247c9ac45257c88dc2c2062ab11259894d2c4878fbe6726711b0ff3558b5c47c957c91b28f0b0fa2734d8fbe48592b12a51988811274a9463e0ca430f993944fb118aa7c16616124738e83ea4c8ea049f11f8e8a9c9d3f6709f88c962a4752552898cad254e44ae4a59256a2a7df224a43ad54217a8fca492a7c35ca5249431d09f8fbe5572d2164e5f25e880cd52903fc9d3eb1055a52d758833887b3ad5f339043d9d2b339674fc462a1af771678a8650f94f90eb59cccc8a94f528f99c859ccaa54e653278ebec7ca2a286bd16b1d17b1511d4491d9fc444f8a514b435ec961617a1c4b0877338ace62e4a4890a15abe48ac446ba665549f35ea725938f91333983e8b224e931d27ca4962d78aad45391e14f4314a8f8eaf636e7)))
(br 125
(k 8 5 13 0x1394541baf928672872ae9b05c97af5abc2c9aa3e8591f42ce63844d9c339145255c226cbd42cbc4a895979114e48090d42cbdc2811368590b7092d42c8fcc49d9c2813986eb250b573b8854d50b23a1ddbae11c25c9bb1143c3c1fd022c49b9191d1924fe52818584aa044d84aa06172312a59cce221031d4d42951e0cac9429fc808c942a6e5ee724609ba2b9e2a205560fec9574286715aa065224681708810815a9c42056ae197b5c14b1d1eb0bb08711c238cce1a43c95065474e2a50bd4aa62b52626bbd43853e5288564b765226a196529f252186854bd92dd1296e84cc40cbd22a52161ae1658b10ab7a9ba4f4438e2a58ed843e53199c34648ca4a94a1761a1f36d13d599f252c741c56a52c34658cb968b313f835a942f540838c34384c9428f94a94add61ca67327)
(br 124
(k 7 5 10 0x98ce4a10a9ad454ebec993c948aa5a16653d4c53a849285a9fd4ec993cac489392732d24e32444acc9b0ec956b1f10e8692903db5e533592a36e708fa56722545292b2712b118e89b49c93a94939372b11193c7dba2941bab3529846b8d73da56851668fc6c16727528a538ce61b0f)
(k 8 5 12 0x2cd4b1d0a79a94b0d0589e61a8526a2051315052d34409e61a35e2b3905eace6a2f42cd7a854dc3c598c9538528b129d8743388bd1021ed7a85151adc545ece42059258828a14955ec953723019653352524d836d6ca547967255ec2c1fc9b8892f294b13892f2c87108146ce2b16b83b87738b2c33d1b58b5d5614f2b13658b5d4229c52b2c4a6b7271668dc7c1653f91cac43891c9491c9d669f122a18586ea52918a585ce45e94b011625ea6c2f602a713e45d2f9494a13626e4a0f22785ce57ab31270b229cba7f5a89b58b5dcef5))))
(br 101
(br 119
(k 8 5 13 0x99a1c3baac1b4e69710b46e8625c94c9c4394c1450219525439ce66bf11fa988ba5e6647e4e49c99cee9b2d2768f8c39394312d49e776124e25ceb4d99bec11f32d6e670f21623f275283ee3a0fb408eb57859cea629a25d0ec90879ce2ea9a16a50c9a993985c9410eadbed12494a7aa7275288115b9e9f67515b8b94d204a6c5d4a3a867439cd2f1d99ad430c948409174d52952cce0248d557e25c85855925439a90b25cab94a965af526a1d62245d3904318cfe75588a527280ac443838c743ba1499a1c43a454a24f2526c319dc45e670158d557e23f532024fccc4cdc249d4b6712727e23259685594314394ccecea524eb12ae30e3e30e4e51443953aad342c383b3dccab93fa9cd42bc2c398734ba4f29999d5f715)
(br 122
(k 8 5 12 0x20489c0488a6a1579a9fdf60e6872224a443a9672b5858a70754da5c0eb393fbec9c9f70b97b3c4e622097a9673299683a9c4ab2445a95394ce6460b186cd4244599fc9195f99a87554f8911224b9d45a8b33fa0673297d8529232312952894a9522bf10e166b52c6a22aa9c9ac9a9e4eafb85c9c6ea2a2fe164444d47b30ce35714b2d0cfa7aac58923294b13887b2c622b50f61ee6626e5212e8552b76560a961ca4ab87152cd43baac42959a8824a3d6226d02bf1864d89792f94cf4a952b760317)
(k 8 5 13 0x11f28624f43a6a1f0d25647c42a73273a829e7f2b23695dcd6621d592ac8ddcc5391eb3a1b7427e8750cfe27c854fc2cac39f9fe4e88830e3e112ff94c9c1fe9f93aa54a49c1ccee47d2fab93330e4e7f6484ba464e4979792f7f8918734fc9ca7f2344586878f87325a4b65e1ece69712ec3878c32869187525a6561ca432891aa93d277554bcce4edd23a4b92f7f84ed2f4bcce1e25e3292e56cadc75663264610e4bb0e87292a2a18854d49d8b7acd3e8ed54773393c35c2fb)))
(br 136
(br 71
(k 8 5 11 0x1ce37586ef0c36ebec7a8dd77d9c3747398d263bc779e485afd0ef91ea0b3abc55f6166f5738319fc871dc739f2b36e9d4778438eaef7d8a9885d5d157dbbd7a45c43bedeb2b12a3edde3bcbf1337f8f91d5defb26677b9e2b1d04d6727b0ea94a5c46e7a8f87725e6a1cc9792d4dde266e721695a3ef910efb8a9332f6a9b84f90757391539d361871f70bec46e86928165263ad55259483ad2d3d2a630cff42d54afc963eef6eb2430df625c4390b3cb0dde1d52523ee11921ed1f61bbdbb0f)
(br 61
(k 8 5 13 0x324538770de6b8fb746490b4cd660c9a1ccd4ee71ba52dfe0b367b761e455ce136898e73fe4ab59a8a114333035c956b5785be414b8ba6d0b5a9ba0aa8f4f985ad4dd12959b9e7225c59891c5d36dd04f18cd659b9cea0d70b3743f966e74fbd4958b91c44ba7cc99996789881070ad672989dc4753626b3989a5e5e21c3b9c4978971c27799b75fe26c7ac2ce122644e16204dd709dc44dea708f554a1e3e2873916a4fbd464d2d151668988113ef5a7c2c13e3aad44f8b9649fcd73373838b849892f2d0eebd19e25e6618699cb5c2dd87bec4965630c8eaf5f64a515475ce16c44b0dba1948739c9cb749aa3abd3a8e722a1cf1339b753e0ec8f8e78d8eb5513647e97251139ea3e0ee650fb46eaf3d2af0b9a95f2529712e53cfc95a3f4b92af59226c858929e63ebd0f22251f6eb0e1eef)
(k 8 5 11 0x3fd1f136fb13eef1ce10b92b24e77c86499c64b9df73318695827b1f2cbe59218739193257392b21cc925621ccaef0c999b9df67f23e09799cd5f612d61afc7d897929153fcacc912f0f77af425267becba7c835bec790777d9ce39e7a1dcfeb33a894a5d210b9438b967bee5610e1c59efb39d3ef50fe26696c9cef958878784fc94a227c8fc3c12f5587a3efb7089b06b8fb844dbe4359422aa77708e74dbec28495924fe27ac38792114330e423baa89b9290f0cef930c9f24a3fa4e3eef648ef50c498de7f4cc4da4a1ac499c4df2b2a692c3c1fd1f14c6b508970f26b1337c9df251f250dce634d9173bb2445dea3ece74984d93ef5a189f93acceadd)))
(br 141
(br 71
(k 8 5 12 0x4541ec63a197359b74246bd35d7e1530128448c5ec05624054abf0c33ab762ef523e42c8aa16c923e70b75fe3742573599a3f0d87be407b999cc31a5d7a6e80e64bca6a635ca58590b2466a14a3cc963abd0e61ccea4985392f2506324e4b1f7c84a68639a5cf6dd64bbc474e225c49a949c94a0c73964b7686435f21cc910a59a923948bd17a0fedd949d6722952343073919231fd7ad77a88aaf464a9429add0f652c95920f3150fe7b21e64a957b3314d2cf256495f43d675e8dd0913ace686631ba8e8194758b9394f430c9652dd64a4ddee7)
(k 7 5 12 0x45459894a9cd7509011aeb112980a957ef51268584bca46bcd61e2fd92ef070d142cd5795cd61e64be4325f21ed4e1ccc95f9ae2fc4cc44b5ce625cc6bd0d6318bf3fc55dee71de5982ccfef5618ef14349e7a166c38b9df29528284ea1ac930c62a539499454953d39ccdce14c7307d172a19adcf293dbbd92164a50de75324959394acc93fc9c4e49281ee26e7a2ccd92ef7c8773bdc2dd))
(k 8 5 13 0x11f8088aa4daebf097999ba1aebf0d7aba66c985be450c51e6a52ace7602ccc6bd9ad6c598a53749ece4fe14add38d0e660978690129c5b94d5c202bd94ccc1622dca6ae1aef59985296294c0686710a189ad2eb701ab92d56cda9b918b335c6b89b53d5b80c8c48c91d74b743036a6d432cd7a16701246d71236bd1deb4b1fe64901a7831af459ca686455af33859335645983d9629b918a398c42e46d703da6eb6b35ec061ee70b9c55ce2a65ccfe2967f8f9d5ba0ce4f4eadd878a98574bc3ca993d2d3439988accc19c80964d7999ce164b439a961ee75e90f1fc318e62664f3a8e713f9c8e7533c885d7ce70e70f0e74b21618cba2a70f399454a1cc9c87939ccd2ebd27e214732a4196ca399ec3f86750dce75998498932a6675f2522bce63e0b33d10a39d4c3a952194751ccf73387b7592ef))))))
(br 110
(br 128
(br 112
(k 7 5 10 0x3bcbc2155247c43d0a0e685a2ca5231224ccd64bcbd4acb2462961a12a52d166612b338f88f0a34291f2f28a54899a8d0b2987adc4897a3a94a12e7ba1838a4c47d0d0a2443a90e46d3f4bd22a50a51222454aa7a589114ea559d0d96ff)
(k 8 5 14 0x12b4b9d63ac1192a191f4bc64a871dab9fc02552f8ebfd7ac1aba6c3298225d4a64aa46191d55a5215242a944291e13f4f4ccaeb0ceb398795710a4a52a7514d25289a5d2a4cc4ccd64cc594d2494d9470d23d0abd12e25d5629ac3478ab5486b0714bc348f42a965eb7064d7e5e1922a54b2f6582a485948ab3fa940d6953f92f94af56e25253cea38a3c5988f64aa40fa4d9bd921d4949212533312999decbea952b2c4a491a868f08f97aa4855291b5eade2ef5123429235287f3243ecfe466720fe38a3d0aa597847a14429fc1332aeea3f96612e8947d0ceb1d117479130489d566ff8caf5821840c223e86bd91a6c919235289ca8661c8d1e152a54544a8bd4488ba7c7429a3c2f52a214eb2999bec5752a4a43d65290a1e99a5c43e1a4a536850f543d3394a557a21e4bc3454a42ab52c4d6ee7))
(br 103
(k 8 5 12 0x2cc1dd4259ad419247cf6a199854cef1f8da144ad220f691043a959273a9b2c9f89ca7e4e25d3f12e296722567d55c9d964bc5aa5b394ac5ccfd6e0855c9929b089245564db2c4be56b78bbd4708a15b82e64e2e56e9b958730e670a5c50adc5aa8d9610aa32369126c16b0d51c9d66087ace4e3845392759cae36850959c29159b2dfe32c075869229765a6c244978dc9c0e60b26935a256a5153d0abac96542b789be443e524bd0a4b875246852564ce520d64bca50ab57087facc7316650d5c5589fc8c9750848e728722497a448690d9184e6af5339a154ae11230de52c75222ac52c4c2961e734baa5964ec4b8857c8a538cbc8e89cc75165c83ba6e5f232a62942f4a589a5e5e25d3910a528434bcbe1a22c1d5124bcbd5620a4150a9b5cccd6efb)
(br 83
(k 8 5 12 0x256215729b25647b2c126c954c6c549f23262e20a8508f3a8758cd0e36e71292662566761d7e364cd3630c21e57699388926c59922850ac8aace68725999292f491474494ea30d4a8c952c98da3dce24c52acc25d6a52d1e16a8742c44142254a5a292f48d2e8629452a3ca18a19d54a9159b2dc2ff07f5e9152c87530d4250c499d44394355d260cebf61cac9597a1223a875a6ce44b92990cad271b4284757a2d8a12a5933323a52894d2c43ce51d5e94b284a964c7c16c3daa661d2e3e324324c6325874b8bc4439d1d5e8a54e494aa59229abd0e73a8651d4f2c9a18bd1225ece464848b2673433183daf42557b1d08e9b552c949c6d1e3e454cb71d2442157a2a71d2f573270855e8226225b5ccac10ab97c92b12b1d5ec6d46ef)
(br 73
(br 143
(k 7 5 13 0x70be455bbc2addf3f1057a9f255c6c254e11c2757d842c6c8db85f23e44e45a91c0ea715cbed0b1111b4a4b9afa8c7c882be47dce55f648fb1113c972ff8ea3dde11e385f2ff23a4e546efa399c54dc216c5eaadde2e4670f95c9d4338eb390ef3e572c90ff709210ab5e9b5de8f8889c8b92963a172f9338f948bbd4660a1c8281fd0ab97a8c916a2f4f6757798317)
(br 138
(k 7 5 9 0x46c1574760c4c19313738892f4c908f3a8ab32537118bbd4998915f9110bd3aa3dc2ff23a4b8429c49b88882ccdcefb17a24b2b5185c9d44b8b9abcae2205ece62ee10b93a9458b91739e73292862d4ea45c4b8b93d9d657111ce19c33ae51e2d52bbe848ae4b5aac7636ef)
(k 8 5 14 0x3e418497215822a227f3123a42b04eb433f905548f91367503f9d5831d09b1c50a54b265e3243ace49b0ea516721529f82b062621410ab93a89caa592f5085a1943286759c8a964c4c648c938afe36e7166112b50751727126df65552b70a16220ea54acc254ea389524bbed8239c97bec9289b7c9f71d1f64389b0da9c87f07d91ce2c142d0dce7547bfc8881ce85479d41ce8f64aa423c429c4ea52cc94dc45eb1717a4ac4a8953689cc4c649553ac5c4bcad0b57888890ea4757a22ea506d13ba1994e2a964a3c5e81d572e73f8971eb179583d8653893d54b9d92858d807323984cf2b08573c6d46ef)))
(br 138
(br 68
(k 8 5 13 0x1969127c5ea0a0ce9f4f4246cf1b89b9c2157227c39d6e2ad7275888a19368f256a188722e735a4eab75ebd45c60a2e4ab88939a8854c7c25e8612f4388ccdfe4e423d6f33545ce0c134a5705287290a394828e87295259628651ca41474394943959c5831d93bec46d25b8a8e2ac5bcae2e46c4ad6f17709331572b0a1cad56266959a68ac1828157435b9b423e661ecc3a1850d2b3311b2e51e45d335b9b4eb3907b30ca1897999d5820732b943a99866d5b8e151cac519674ac28e8f4310a11d161f7332af432d9d5829f9481b48abd236a31337da3611651aac99bee86b78e84dcac95c741d4a9ce51d4a83fb053f430949fc7fa553ec32363ee3a2ac872de5655c55c7c2ae57274fa8e22ef)
(k 8 5 13 0x1927723c54b2c23d5232d22b308da46661c49f89b9c23d6e2dce25c9131222455647dc5170a34aca57a24450d1f176482ad3664c5e22f5152129253170919cc751ebd8d8850e647a54a190ea38558b691156959a62e07523a5652bd1224f8ab23d3f3a84fa2c4f8c34a947479d687056089f070d1e563053f290bd8dc75461571d13e27d2ac310a2ae3a0fa9b254ea2971f14628e56a4c9d3f5305ece4ab5191d22c754a8b91827f8755cd2cab4fd0e22ef03be4e95d0c4f8cb2dd2b39152c994812a752de562dd2724f2ba1b049391f287274fb2e0a23e255ce146559c455d5e4ec1055ce63e50ca35264ecb0754e63e2ac51ca64eb78e89f30c4fa8c2e696b715677cac325fe738a3146e75bcce22fb))
(br 91
(k 8 5 13 0x15d4e49c97b2711d358ea82875918428eb57272a561a3c534754f833c1546b90a51d493af63a28e56ab0c34283aae53e1730523692ca44967e254b52e67b11878ab0559c6cb29157490e65c9298d87328d573d1862ad0f459587b27c87b0c4aaf450ceb119c89c94d0eab999bec4cd521d4bd9cc3c398a3958a51a475abaae3aef12f46d4a5e8bd2365589caace6a50e611d466795890cbcaa97a254726d3a88b28ca92e53ef527a4f91b2aca50a533ad67214aab3bc1a5de48c953bd0d9c99c2567a2d48a23695294e22e444e1b3943c3c147234350a9fab8a513e2861e8527221ea32890eb53d8850349cd0a55a945563655a542e52751a961463991c4f4e6ab77bd4146ef2e6222ad0d9ca1e56f9)
(k 8 5 14 0xc352855d5c6193ecb828c31862acc38e8ff07555d5e0ac108293961996524e5fecb38c9c609294154aa90914790551967889050a54291f431465ac9ce254bd44f8aac6d4a46e0a27d5632d0e27ca6b0c46d867122230df6a393be455a96998e61a487a95862f495ca45cbe6362ac3da1c4393f1313e2d4a7430855083ba7d2ac3888c315743e7b65071ab86787c942bf574f9533985d6189f13e27cea951cc441cc874a8ab11355a1d22bd08f55a265142d9573d95887127acb0e1e55c670a19d47f943949c4a64f54d133879d4cf272a4328619c5fe854fc15822ac5c9569f0b97aa1c4f8c33690a27a4f53eb913e5caae4e254b928c142d5562e53e2e4b543be415643c756aa551bbc1ccc3779fe1ccc30ef5e986858d887a1442bec1dd3e9512abd889292466712a9189561a1c8d894d2d0ef910ea1bfd96e1)))))))
(br 94
(br 119
(br 81
(k 7 5 11 0x4d572adc3c3ba36b50a58e8b92d536272c123aa547b9c2b68f7383e87da5ad41f4d2ab9588dad482aac4788f8db9e3b152165c8609398ba528f3292d0fa8755c044a88088fc9cbf1d5591b4748fa4eab8c9152af0b23c5b0b71d2460a4d44799ca2c7433a3b117da4c1b4b53384d8ca6d2d5020678aa3cf223d0ab123a095d2cce52d1d2c91d23b5ba2c541eb2ba5c6d6a1ec1b51f150853d9158bc05cea7)
(br 96
(k 8 5 12 0x25424a574a96c164e62449b34d2c489295348da5a1ce26d74a91b273330919996d1ee70fa23cea0fa6348aac48843cba63266329cd2a0cb7350c73478911fe2e3151950287a549b5a8489250e7194a8a3865999cd1ee7122b53ac2c4d52e4d48abfc1ce5a7fa549c895294529fc7d9d4e68f738528ff4ac94fb276254fb25e521fc9155cb68629a0fe99d34ca48894a1c9688f8a9fc8ba66734ab9d870126685885878959a8ab0ff2668f50e02e70ab8ba162ad0b87cd4ca43c399361367346e6b0b26642c4ad4ce62172b7d91b10313117339ae4a9cdcf155a8a2a6cab1222269155a1c50d5630cb7959436bc548a8e64d94343c9110e659486547c2e0a89)
(br 91
(k 7 5 10 0x2d47d89b73c4c5a8b54d9cc7389716e5a244479448c87323273a14d69799c048f8fbbd85ac7e961f6b510235a5c5a8b93c94e6643c42c147d83c9edcf0b26646c3dccdce35e0b15899332a71f1370b2664cd3935e262d44756aa585b9c12f1d99c1415d36808b51e50e2d4a585c3ce689)
(br 116
(k 8 5 11 0x52c8eb9d1b27a3c9868f0a58e8a9ad4988a58ebecce2adae46cfb2364c60a7d99cd785a4c42a5a2157e1e485c6d6a25442a3c7390b82a05ae4143ca54499ce4ba963aa70ce1f56a204933688ea36bf3d88523a255022069b334bac442e4a5a97d42dce42c7d8871331f67347c2e0a67958559a45590b8db9c8fa17056b8859e42544ac2cf2fb1452668fd667f058e83cc7433a1c5a94a4950b0b06d8282961673478859ce3635c872c68b3308782c4e1e89)
(br 71
(k 8 5 12 0x534a3330a539c2d0f2661fd331ce1619c2396526c90b199a5c51ca5998a1a04999ce16216a58788fd0c6b85b9fa4d5629c1ac40a9cc7334b9b44565641449b263e1cc8ad5e16224c38796108a9ec895392f5303db0e963fe2a7f999e47d885648c9257152d8439ae8910b3a91582a1e7908585b249739892c5425e524962a85894c967e6d1f77b1621632b216c931d2e862c4871f6879e587111335352e42e1e0e68ba944b8974288b92e7399c0431a9c858f68ca4d92295151295393931d0c448732254a1cc6d17d32652f5988a724a851499c8e679a693551492d353d167a9ce51d8accdcf1b)
(k 7 5 12 0x12b1af051929b0ca3e88ab5e0a26c4db5df664a4c3e89c9b54e3ed0f58a5c47d6a0b585cf65a25c8b9fc5f882afe5285d5c4a92e42c9fcf5feb59590525c85885ae656fb6b88587b25d0b94a4d921129b30e1e203290e65f9cf1512a528b5254e649c2c27a35ad62a8f8bf80818dce950739acc6976bd3425cd61221f54b0b9ab263685))))))
(br 115
(br 128
(k 8 5 11 0x42c28757858a3c2c8987acc2530f4b8631ccff33192326a24a4b999894c2c4a61644a6e1f2328650e661fc3fcce1e05156d729b91899d0c32ca439a42b9859b44d90a42c4350a8f3f90b123928a1996526d2549f9198ba2a0f70b434b28553a8c50d2327b33358fb2668f1f624566ff2267f9ae3211235a4496a545199459bfc1ce8e50c52c94ca448fb18d43052bece6214c73335a3e161390caff31a14968732255713117a181ce5a9594b5cfec10496474324648d2ad73eed220429b13529f42e6ae2ac81998fe959688b12f132240c32d4aca47d8448eafb9182dc8c9ccce868f60923435152268a9395c9153fc64a1a272d48891a1725267151451928617e2608f91a2690891a3e669735cb50ab7)
(k 8 5 14 0x246524a4949a6ccdf64e47aa44aba6646e0ad789adc416366b89123646c8da55af05899fc25474ccdae1729112a1b5254798c42957928f547a8e8645450e52c10be4a5829189835ca210226d72437dadc05f4892b1d7db042ae18e6725a185b89592b5c192b9368952ccf3437a88eb05f68f3a8b70bf92bfd1b17e116d7898339d2fb03a99d82205d2d739a541ad1b226b51fd8217289b5c8b5ba445c8899cd6a0b350e4aff74a6cab8b953dea3a40d2674dc945cccd6624a9b39a3d130b04292e7ad0d1e26c10b3ca3325a1885c94ea8f9ca1e2167da3c3e9314489730ba5aeb11ae1ae35cda35e0b0b1924e68631bfc618c625d393263282915246630c7056bc6d1e46c8d9842267a4f51eff0959a9338b91746e160c71b1670b82b5dd24fd1525485891d6426e5f1740b2546a7))
(br 116
(k 8 5 13 0x47afc45d4e8f91f5f85fb0c126b5858975885aa949753d0e32ff1ea4b4fb678fb85860a547d97c5f92f1f634c152a891667db3c8694912ab524b197fac424f35093bfe6a957d84a9e4448abbece68f82c2ccf2b0893c84a8cf3cd144b9b6322ac53c6c4a853d0ca59662ae669b44bfc4a97f0b1568d8c10938fb3c1e4b6a77f867a9749112bf8599e0a22ca2b8458a4e33ccf4916e33c4d96f3397a4e5f16e8596229443a2426dfe938ff44c2cce957dc745889527a895a8932d6162ac53c6c24c9767c4c3693154d1e2cc958dc2e0ad70e1a994524e878283b13d47acc1e566ff0a38ce9b7f92b46c3ca4a4f49ea160b533985956a19d372559a261649ca508982a6c8e9ae35c9b9985b9370589a5d9e0674dcac224ce47849512e15f9cc1c35396bed630f)
(br 122
(k 8 5 13 0xbf4d497216415122d4d7499fc0fb0520a97112b59599216b0b1f73f6ba6c6ba0222ab964a0a35cc98889735d3635df614a5c88192afc9e823a46815391f5ca22c920a64a443a9172f892a4c5cc5c496963262ebf22e44c14fe22b390a748d662e526c93ee5e126fb0e7230e71b2227f6b9e6168f166408b249e0a8083ca3d92162b506f40b253611b8fa4629c29e472995ad423ea73c8934892323e1b51e19e47af9fc1b51e185361dc8f26ebe1164da9c5cd96472f40b261649cb17da8c979134b88fa4f2323e24f236b945f62549135cab1133db3d0b8284a8d785d2c24689a052235c91123133eb3c35ce629afb0954089b39c2e464e49189a256ab7)
(k 7 5 11 0x1931f16239893c2d26bf216878c98f8894d6571112650c59a5c598932ccaba39474bc6e32214a72ae399438cc959287a3c10a890d7499354497c28e3a958882250f4b8949338fd34c228c25b0d99a1e9742c056efb)))))
(br 90
(br 119
(br 142
(k 8 5 12 0xfb12a25693c15131512b3eeaf0b08b162952462b4321e25439a941426539a1df64e6161f6892724887d8d34539a1e2a46d63330528a587d4ce620b151f239e2a455168dccc8790f8d91fa99cd124555314d9998d1b58adc0ce9549854e1eab448499cc8f8fb58be443855d6cca2b70b7394523ef9535f6899c8b910f415728929c43d125388caad635346e4e1ce4e52b4cdf63ec27cfa7f1f688a4ce7452563e6661fd024988720499a4e3392743a24aba4e937dae454e7a1fe5a8b87f16e71958d70e288cae7e50c93151a19fc49a0b5393aac49ae6224a524e2e24d5627f73a4c6e2aa3)
(br 150
(k 7 5 11 0x828db3d09127d43608876584161e810e69f51ae44cc7350d823e44f9dd46368f914654cfa9f20572226a19115194312788a8cfa9f28650dd265a4557150b927e2a0918aaadd22e4398f95c99ca29453e8f9223155ca7d46931260da85915515f32b5189e8818ac4572a7)
(br 158
(br 88
(k 7 5 10 0x12511f8a9f427c42b5e169d9110db2532ceb530d73b9272e8a6a961629e7652c25eaaa5c4424d92225af177a8e7444a198c446724fa4c9f82db5e2e24c3e912a388a062b1b093889961d33315f9c89b4fa4e4aff0d73e9436586b9b4112d78a9f546ab)
(k 8 5 13 0xf5071a99eb1114635c5b8fa91b295735c0a5399a47b4b1fe85a9c148884f8a52ad2305749111274fc15469329a3060a1b50a325259c875224a3a58891171af57296a1d4d83055c855f02a57f8aca94e153473a9652849b262ef58dc2c9a90524c49976222451b74882ae439d0536a0546a71277391b0eaff4f8b7244ff0519fcfb07fa5d4d572b9a88f8d29f0ea5597442d12b709f45d56e901f4d2ab7488917205d39d4d56cb3a8895bcac2e6ae40839d13575b8b92ae861a42ea0546d782871156912dc5283b975025588127d260cf2b53a8dc2126225468112612e49c6ea6750a315740a4ea629c9309b39927533acac85844b9d46d7085288ea35c6ba549fa18609253ba04ab1aea75189f27295946814997408b28a8c938f8b716e9f13e25e86499d65618cab0fea36b9f62315))
(k 8 5 13 0x146b909aba46b9ff0b5884ac873fb05f232c3fe86851472871755ba60b151d2294c9738a37c8e919246d4ae7146f92e825e37331920c6e735c978d893aae8f25588b7196c9039946811d2aba9b5c74a7c448893e636162d727d464e4b15bbd42c5ae32499d7c2c5572707cc6c88aad634b2ec963e35c4f8ea65ae48f972262d70a77cce636f513313eff1af1b429311af1ba5c961644c7c9631f11f5889728d024651128d271b04db05fe22e3e54e58a5453a4e365d09724cb18d858ccd96205115b8aaa229316e9b2e87d26650d56b7a39d4226361f4a711b4ac2d02226e7559170fa51aac44d2a4b8e70813ea25471b58b5c47d2788a0a08fccd433fb05fe1831328c3064f43558ab0a6a1d2c3f8d633851498b1a1a563629244d436bc6c7d91b899052964bc46872714605f40ac56f333ea7e2b4d))))
(br 116
(k 8 5 13 0x55bd44adff3523244c9abec48c7d56465ff4d093c55ce5662e1274712e39d4d25d22a77fc34928fa9684f94e49cf427c4aa4d57152ec4413ed7898878d3514663e44c4fa4cb0897aca561130b878a3216b34f88a8ba1f6b2914ad273d8d865a9438a4492a4c10e499a67aa77f89524434a241533ec4c4fc7e8e05f34c5e566bc5557051222cdfe038acd231b2ae2a10b48c5c1224ac163efb24a2467aff498911ec52c5d48cf54ee11659ea5a226e74f8ab0519133d8d8226674d86c5c9ec2dae25c4bc3df63845b1c255ce40733894f4725c5588914e9727ce335adc35feb1)
(br 124
(br 134
(k 8 5 11 0x2e5fec128c8990f658cb51ac489895b2c2152f1387b3c7f946a70b17392d33d822cca751c9c2ce1e11315738454d27d608a7262ff2ae99c3d96224851ce25295a161e7d51833d670f0a79cb9ca394e166b929e36a312948a5652e3e2ce1ecba885862ae703ea4e5214d26a7c9acae2ac1044cad6605940ae5f653a8e4e7f1139794b10a4b4a5c565f2749818cda3eac54643c9729d969b22628c34a7c913e8fb272215231309cc3e271f4484fc4c7da272724a43d960fa9f1eaa699e27290770fa9b338cb8798d6211d99bec43811512439ad2e2669765c3d9eb7)
(br 142
(k 7 5 10 0xcb136971114d9974b2521369714ee77fc944d9151664a527276092f26d0f0fe94c9d464bc39ccc33e728ad5c4ccd73565893c549389167aacaa92b5552a25547295bbec9c92f4d89c8e733039a55f75326d9629b611057da4c5584899d269b172172b3ab84aa05f6a3939c249ca992a8722a949270fe205231555bed6f1f)
(br 150
(k 7 5 12 0xbf1254da9c8a8b74444bcbc5ba23554f8e122aab070a063e5b67e56c59d3e4f299c91f1732795bec24eb92691f94899cac958a2cacce4445f7912b1f53651596c958c3c6594e167278a81dcfecf5881664999e4e2dc2aec135922394a94e4fd3965c7e521dc7d0ee27c934a888a7c933ea8c92855d2a9f24e918f855cd68aa1e56c121e43b2c325298f99e2232b5392b9aa15730b)
(k 8 5 13 0x42c49d9e4a6571b1227d85ba04cb16f1b95c541d44b9ce2642d472172f1f69ac9e56c10cb2372f29f278584fc2c5f996ff1366d929291929c89f5ba0b2710b2dc73d266693c55f62dd1516e2dcab8ab9c8d87f24e50b048dadd9e2dc58c9c9a9825b85bac48aa6a304b7b4ca64e7318253ae5cf4711b939274db262651d332968287346d05658abcbd054554620acb4dd444291b27d469293182c2c456968291b0914aa0a3960859a7c9cbed472720ae115644dea44c92ca53e44d051021f47f2ae271548ade3f4d))))
(br 122
(br 91
(k 8 5 11 0x5352928c32cf639d4a730ba1f644e5a5d4a89f07d9c53e18d227752a231507d6b87d14628e1a254a39599c3892ad74087d92b3992f8d94b214fb3d1f62531589c354a8929652e5e1fc48a56123236b92365ca6161391132f38aac8aa05f64ac55a441f4529ad033f89b3c4d94645e5a4b50d91844ce642e4e2271b28d34534fa1f6774283dc4c9f97d021f74311548e27472472b3885107a711ce9185f25e7742889a944097e4e5d14ca53e2241374b13689a699f0b0ae24f297d886a3646e934b8ba8c8b8c614727010e9a5d40c565239c638dd0c8a84f92b154288bc6c4aca50246c3892a81252a49ccfa4a65a13e8509ba384dd1e9a7186c8daeb1)
(br 101
(k 7 5 10 0x2530b216436522a72913d94c2d4b2721641496c2e4e4f47b42c4f5121f52a247314dac62e1131725c4b912a52ccac12789b3cfe29c24b3e160cf1ee52712364b48125b2f94c2d4a9103b896ca54e91858899629b12219e489bd0b0b8b848c2c4be2629f2924616cf06d21a7152885a5f3d0472e87b2940a9c8d81c652fb45886cc47d4dac64ec9)
(br 81
(k 8 5 11 0xfb35c7d844ca48ac6daeb120a0ba8112942cbdf635c58cac52dae14eb195c5459a572f8b91f1024be3e3ec8bb5d62850c91dca5b5e2f15a19fc3785d4354e21b150ba929cd629b23629c9b1662c5372f648811120ef4b40cbc4d87126e520fe898dac5ae2cc4490d20562d773824d032913d4a5632f7dc9c939925989cb254e4144986d4097d4165ac95c85991f5387723ea72ea044e5273b92559a7c3890a1dca714e6d40829e731f1cf4396b2429d3910a50cfe7b2b9489f29c4f8a764ace370b)
(k 8 5 11 0x39c6482562b236bac42954e07d94c4c86c8c4b916324d743589c40b1a6c4c588915f94f297387b4ac53a941cdaeb13262e0f6a71ce8fa4e0a7f0408a752a4459a7c1fc126465098d62d7a686f1dcbf29c1234b528918292564a5eb30c6648631224494eb382b5e7b0b1921af15408c913eb13e88b52c369133ea6c2e8a76b8d745c2c1b57222c35ce63ea7e1622ac927c97a19c4f624c5893f958812e5258a88aa4d36494892c4e34316627dce6b8e752c538e2324d73f948935c8509af551934b8dc2ca9a2644c6da286d5c844ae44d94226cba7f0b14f9c6861924f89f67d5c64955324baa706b1f53e1f592e72a629e36d7859ee7b11))))
(br 115
(br 125
(k 8 5 10 0x1234142562b3d09327e722c5af2d1555c9134d83fcd62a0fa1cd3671136ff1121acea4a65ab9859ec9c82f99e4e156a4c7499a264744aa4d49ab9fe2a12b110fb290754f5af052ae4a5160bf94ce5272d2720e275a1a7a24e75a4c7616c12a227f4394855871889f44465240a562a14f94c74869298e9272adaf154488e9f48ea544f9294ac54448a8a3a9594c2d261ae7106ba04e32906baace30d58a8c25cd79486bd5c4b94327ca61a27a8e8a7ce64f298581af2344e9b0d23a4755f9c94948e22810a39385f1133ea3a8999aae2ab7)
(k 7 5 10 0x43ca196f0b14d474d75391d26252e869b2fc5383d5c90f94acc4b48160a8610a9f59b5e17250915387d8a96723623715a9cf5821f44f47d3aa250b5ba1e49c93b04948952041c4ea89a3c6c1d572255025bc2c42a9daf1310b42943147a189b49a154e09360c757e47413e49c2e3ac159a1aff))
(k 6 5 10 0x4fcb4678931262e8d74beb73d4084bc3cd7949ec4986bca562a312a4be5a2042050a770ab08197db4ef2367adcaf99e5f8c90a764974928a12ecf622ff))))))
(br 82
(br 134
(br 115
(k 7 5 9 0xc99ac6c3eeb63254e142b7898ff0a37c913a68fc25d4e23743479135b9d68eb108f1d219546b3389173ec92afc74c4cfe1472344d6f152865990a3fcda50cfe2cc8b8c324e97430c97d9fd4623d1307547a456f01)
(k 8 5 12 0x286c943c22d922a6b9b25661b428696a72ce86cb14e1644bd4e9170825cdab110a30d424ba9c508428fea712ecf1dc9e3232cb3266b187ba44d46d939350b11c6529ac9c678cf4b92f24556b796825d932715647c58c9d42b79185bc8c25eb796a5c978cb48aac89afc518b108f25e5e67865589c596c98bbd4588c19399252cc97f85ba84898cb5f8cb0cb9c96d4244d2764ac61ef9101aba7232515065389622c6735b93843c42c9d62679c4878979789713b4bd2f0f3590f1b4850a142c9d622530f12f2f21e2669797d5d9ee16589360895a1489a5c476aecf10b010c344d0a13999ac4cf4bc3c9592e256ab8ac9d6efb))
(br 142
(br 119
(k 8 5 13 0x43ce70859a6ba2e85897552c91621cc8aa4e914987d8da73152286b6ff9989aa769392750bec449222af2b2328288933cce8abf1458ab9d86e922e2770f22e1ce56bf276fbab844a6afb0b19dca64e1f7571f77b22c2ae2a9398e8611f7db0cab8fb449cea655c49d430f1151b4e627b53ab88aac64efb0898a87da2444a4652bf0969c65208fa29b4e69799b2c8586324a7b07585a6631a3cc21b41ee1e893987da321cc8f35ccc4090f31ac52e1228a92d80d0d56b712e58849aac39a5d1e196910fe7324d7e0bfaa9933d193431220e71764a4dce0c9a99ccb187c6c9389f24e872c59622b452ddce43c82c7c8fadd56a3)
(br 115
(k 7 5 12 0x2cc514ff9a8952ba28e925baae4efb13353c92d0d1e08f14526bf08f2328774acdfe4cd5716649d0e2842869a7560bfdf70b050c8e5365eff1437faad8222aab5b8731226b15642df6935f96642c30d3485893254b61d522c11025b8ff2502dc8c91d0d6e1451925c48cffa3d0d827d0e24650b06ba29557fd0d8227aff42e4a6d47c044ec5d2cc3891b2ce7a6d92836c2c30e36464877fcf5d2a7)
(k 8 5 14 0x19260c9c9489155adc4f5259aa4eff055b24e220a7119294a8e4e24f05095ac5432912b24493c5512ab5bbec42efa5093549cb124243c2eaa2ac678ab8fd14918c90b32c67ace1e025d9e24c9153cf64e224a4cec5092e48a9e871b0cb67865aa51255cb78aaac4b89399ea9448cb5845fa4c65b3c4b922a79ebfc1cd52153332cc112a955c7d9f0f1121233d368123558ba4f1b5fc2e0a03bd1666cf19e55e162a49526a4d52e7199bfc5150e27250d5e1621d520a2c15528a946ab5bc7c5b9622448710e196734bc64b7678a9266cf85c3c22d264493d8284496333182933ec9df6e9)))
(br 138
(br 100
(k 7 5 10 0x3992573a4c4f5257a925739ac7cacc399190f59ece54e50d3d27ae1808e70e79ea46a72e82fc3fb85fe0febf739764a8f050e3e91139679b69a2a71f4941b51e47d22719e85492985cbc3688f85858d36871725a22c918d957277a87fc2df2cb0b38d865c9c3b90b47c5cf939c94becba1fd292530b3e4e70e79cbecdaa3)
(br 115
(k 8 5 13 0x919ad22bf14d488fb4f4a6a457ee908146e7a96898cf52d89880d5c19dff4d7d84abbc9a8fe558ff7793348df7013e89120249d220ab48bec7d899fc9a8ab2ab2748a4d7ec125a1f66613e7d1ee36224405127f5588912d409fc3a9b49727280aacd64c53342c99aab1b778753e43ed14939012be5f99aadf6b70da2dcfa202b749d5627c8911281122449456099444a02ab77a8c9e8fba2946b316612699c2dde0f99e8f9adafc17e9a91bec3ec539f33d369d6724642ddf639117539b42e8ef6194f2d489232669188c9df45519b491828e9b3326691bed82979f6028f)
(br 85
(k 7 5 11 0x32c1232d9789115797cb56e25b2f8bbd42460a123058bba441626f92322a6f914dafc8c112914e5f3335b9fe08748a6ae99f860cae4efb1122dc389a49a8cb3060b3d11e5bd1cea25a698084991941482d4cbb3d4b522ef)
(k 8 5 12 0x3fc7487d2026d23e7f92d77a459687292609968f9fe534608cca6933659d44d6027777d5c969460ea42d0e5d48896a7d82244a6b05ff2726a4d63244c29d028dcae0a3bcff1177496e3e4ef65c14575eb230cf6596efb3684d5f6ef09abec4fc4dd2cf232933e8fb3bc49c93adcef898ef123277dca48b8a777a3e5a971fe3fdf61feb39dcfb368ff384f99e929968a2a5af913574bec1d287a38cb948738dbbc555c27ca5a599586b0c2930ff43b2c70a3c6093538632197170ff65bbc47b84db3d4b6021fe9314335bbc9688930d1e1f2c37fb2c7787f47ba43e4e2385264bd194049787f194baf5a6885d55354148590b8292f42e32e19ec6d22bf))))
(br 122
(br 150
(k 7 5 11 0xa11665bb9c1df1f22e494ff0b6493925e29cef8f8cb8bb267a42c91dc450e462fe174d808495cf0b16f1f11f1cf0b4380feef64c960b3d0e764ac6a68f24e4059244d0b12f85b3cef0a32447788585925931710b3e92e3256232485a454f27659131fc67a443ec80c4d6267a5d6f2914632c48add9e39e02ab)
(br 158
(k 8 5 14 0x89adc59a26e7133325ce97a42244fb24abf051c2e4ac98f85fd1c73c041472f65b262e3ec52cfe14642c963ec90fe90b9ea68f0c324f135b89324f134b8a1bbc38847ac485b3d0a4bcb648b2c618b332e4e4be2ea364829d928091348b2d7e32cb716e226b720523277dca49c9171df298092945c808ef948918b9feaa17f290c35fc5c538a777a2e1df2945d7e7f0ab946b18b9290e6ef1de5194f47c5cff4b648b70753e9fc1ad4729cfec90a764848a4e8ebf0b32fe172712a256951662fcf6619fd4f178291327c779463bd1747b249292a22ec97797f0b192a773c6c16e3da9865b265e4144bd93015492b28c979cf0107d20b13658fb5bb3cdaab)
(br 166
(k 8 5 11 0x738feb70e78d8e29f1cf011de5d596c92027491f54c5bc9eaa13f0b8290108f9986180b2d92a90ef25ce73263625cfb40444e5e3bcfe0e32f65b265285092a3dce9c8a14f88b28c3e94f1b071928ef53a3d921f6898b78faacaa9923250b9cc6c65913648b70d7277dca49c8bf16efb8f91312f9cc7d56287472731f8dd752232442e468fd4c44eae53889cbd422457e64c6c5b9f62457e4cc7f49c3dd2c8ba4e3f87493b3d9329429749c9421471f1233262f3314280c94496163263f53478a32aa48e2692b3c92c05564149c9de4be3ea728e17e1d54ea19cc2c48e4b018d842e02508c30ce7faaafc4b9de80b24a1a1642d4e29dde1df0192a3c555f611ec33ed92a309167844d43397dade526d)
(k 6 5 10 0x25cab058c856e959d447d230be85b9e369f21642e3698b248d9de49492a72f91932f498a11465bb9c4bdf257e721d64a8f12229d2f4c59239c478cb97b24ea82c6e163ec938fb97aad9e6d))))
(br 158
(k 8 5 12 0x12746cab0bf539f2126bf2addf4f14e266ff30438c6d7e33d53559748d9f2738cb126ef2a4fa9f0b77784bb05f214352d1e8dc2dce226f91825fbbc8f8b37f91fa991b0938dafe16e9489432cc5bc4c8db9c67a5d3f47102749fe24ef93a8cb24ef9122e92d8c1525f64a4749f249d3385a2465a9c42dd23a636915f8ef196a7196cf4b8ef07d38891749a432e3ef955cac42947a582967fab94e5d779fe51854eae8f28a7ca9c7fb3d968db2432dde1567127d537484a52babb2c31a8e6597eef15377b9c598bf28e50ace362cc92a8f1b0d35344ba6162661527155c7c85a4eb32ae998ffafb2d9f0f)
(k 8 5 11 0x47bbc245d23bd257cc7c779d23bd1b94a9c948e99f95134b3c74877ca67e39c495de73a3c73c6e870b08532c50d96ef152e91d2938f88943c38a7d9e12977b2c73c6c27e6ae9859f444e3617e9124a857f83fb9c74bbcda24a7db244b9f69f678c91927b27c4f91227d6efb089226a14fba4224a14f8cb64bbe3e46c91039addce7527e496374785d3423d92608cb5399e32c87996928a143c92b24e7b0a3e1642c4bbbc67a7c77b26f219651cc9a1bbe532d))))))
(br 122
(br 74
(br 130
(k 7 5 11 0x13ea305d2153ec327a46cd7a6889c9cf955adc958854f9ae1f261cac3ca8e9f35e3e9311730e566ba9c32cca08d9747d37add222dd2739d0a1ce8f2fc1d542b7a392706f4fe7b291964292596ae65646c35addaf0b)
(k 8 5 15 0x1428111b6bac449be420444d6e9f23649c4562729216a15b9d68e1f2b106d85a4c49456e67118aa1451addae28cb780b9c2562153e6b974659135b9d6221276b9434d19650cf5f224ecb15622a61adceb2b16ed75889588116e750b795ac5433d16e122b750d3652fb06b8d716f1f16f0b3a8a13ec4450ac6ba156b90da28e6d1e8405161b572e72ac73a5d36b732c2acba2ddaf110854f85fc6dae1ae55944fab111f0da6b5b8c35389f11b31b5d62a1a6c8c5387dade2a4b8e72a6a6bec256b951a4c6b847c95dea702de52a332cde2dd4232d7f0b7c8ab22a65a8e39ccb2885d51ccb948cb42a7c1732312989a5d6f011230c68f5bb5d632d))
(br 62
(br 88
(k 8 5 11 0x50cac938e90e6b75085173a7c13651739423a4435d29307a8f5fb5c24c4996c50dde8f8890b3bc3fc9c3bc6e3bcfe9b65b24808714555609377b26222023e4558e6cf64a6c1921935155c9e269f65855a7c55b3d46791ce558c917e324e61df271df1755b2c3dba5361ec74b9c3c992732ad16224808bdc462f2314d193119198c649ed1ea9113039ade27230b71fbec39b9d3e146022471139c5fa3c1e5f6adc3418dce2857f1b6b8932a43dbbc3be3632d9e9684fb2c7ca3c7c8d73187b77a7b1b1bccc398c618e560e69f679fd9285)
(k 7 5 10 0x4f4633bc7393d24ddf0b24e46c46e4f5d3a8631134b8de49cc6811174b84bc4e4eab67b2c19285147271470b678753f893b251b067b26227b3a43f88dbe5223a92933e56b78994d15c6489692d6bca56e28cd78dc2ddea10449dee7246ab2221ce16a129a1ce17055b865202ab24efb0654fc1596166659bc4d89b659d411e4bcf62e097a6984a6a5242e973d8dc0592a9))
(br 100
(k 8 5 12 0x2443f88bb3d232914b48ae439e1633c3bac65239c59c5c97c7d72a307b4987b25d2225c6ba8e96126b973c6c6591b286a3077948286527b99bbc3da2e4f9fd6226c509371314697c5d9e3e4a106637a36910de7c893c2c0c66b3dc6d227f063998949dd3e1ed1751ac48994644ca394917226915cb3e7a5d1462a60204bb2e272767871073a2b1147aa5263bc5192715404cf2361742851e32e36759cc2eba1ce47c2c284e61de9347aa4b910b6783b8be5d284fea310b8b8ef11e67c5e5625c54c5cfb97a4ecb1ae2a6020baa3284fe1ce8f1de9149c6e7a6d1153f873c2ca9498b12e8253398f8b995c9c4781b51f4385b9c2e63ea7c5d46129409672709f5884dcfc48c9d9f1307f85bbc4d8de1528f58c5d972d)
(br 88
(k 7 5 11 0x11b53b9c738817da7c48d2747d6e286e72fe36d71f64ac89a84508a14f818ca3a6c6daee72fcbb3d065c2c9712991a26e780850b3c509cf4508997c7d9dd6e65ca53e39c0c6a15ba3daf2d093c4d6e12789add2e29c6707147d0dce0cf91a5cfb9585ba5c24ea15bc8ce70a332e4efb4f8fb12ebf2ddaf0d)
(k 8 5 12 0x51adc651271472d0a3939965247c329b623391f2196225bcac14e48c2c32d2225b339797c24cca7b44502bf11b7c85bcb442d4f230cab3444f940885a9c24526538f4889e4eae703797e2fe7b1b488cb091122893583a9fd673d95c144a4da4f8888a72dc498a728c45ce14e399be0a6d3aaa430e52253137d8619d45d82828df26197444e520598b32fcf502d7369fc488d74ac8db0c918ef20497b0c6b9ce9ab7369d61610b82b5c3f8e748cef619d54e085c147536a043ac3428b2340851a064a25a6b25297a6c26ceb3f89add9ea1)))))
(br 133
(k 8 5 12 0x7c9bc879ae44cfb96b9c4add24f5f210b577792b4c64ecb131a694b2fe7a12c910c6399d45b86d659e5de1831d0933ecc5d24c4a323b437389ebe51d2aeef0a3408d749b06a68f13f25ac15097e4b46f10f10aa1abb2ca5c95f21576b88951adc4f6264cd4b928b7296d724a9fc7686c173ca44487522a42a25964b443d02bf608244a3a6adc53dae093a9b5e9ac113e87b2c24d1e65afdf22dc9390a890c629a54d5d2623c94d5ce64f50a27ca1a047da26a197492925aba4e5ac173ae45f8bf286d7608c12fe3247df21438eb0c2b3258eb05d31b)
(br 83
(k 6 5 8 0x2447c91b3fe3acb22a47ce98d8439365623f2528699996ff0e79291574c6c738f948cc21e62a244634ba3e3ac3)
(br 73
(k 7 5 11 0x5f236f924a495471d1f224ef97d8ab8949c64efb73b0439e4a3c8e71cf1b61889838aaea683f9be4efb8eb9d82750de7d915236a3238ef5c87d947270e28c838d0e4e55c4f6371589b9d829f22a4550a73889be64a11573c457e253272af133a438957898fb2af138ab9d82d7)
(br 138
(k 8 5 12 0x3042ae562058230499bbcd7a69742e9437089f388ab5498250c8b4ec77d14a1996204cf3374c7447d8644cef60873c6c7cae43be3e535f63bce72eaad6e2371d74a4411d8dba5862866b3a49393377bec378e1438778e25721d571f10e7c88709721ceaab77cad961c435dcf1b2267c8e13e69a39e22ab5b9b42dd5624e49c34a2e3e1de2eab7784749124e9f77ccc2e4cf1f7d91b0ab9ebbcfb73a8c608c128d0250ccb444754f89f1d5114389f21c4f90eef7485c8eab70b7618b9115469f09f1f71d5ba04f20811af138f8c345e36e90736188fadccb89be4de11d65a2244502ef19632d86f95f88db5c4f98626235b06a64f54d3a666ef12928e4e5345ba229f2ae5367b1d99bec20455d021cd3e4d608815b8b71029f04097e8ed78dc4dce7f)
(k 7 5 12 0x1e4ab0d2e9089adc51b2dde0b79594b3687142b2df33d1f21fee11568dbe5222222adde1f6ff2ac89be455bbc7a3fd0a5d4f893c4c1b556ef0ab21626f96bd347798228b4d051c9d56ef3e596246f91e4918a37786d7caad6e21c37a044968610f33127a5d0e9aff14645e6652ca96593310f459faadd31d))))))))))))
(br 96
(br 138
(br 124
(br 90
(br 73
(k 8 5 13 0x13759bfc46c8dbfc2b47d67cbe820bfb9cbc42c6e6e255cf1311d14d568ad92acdfe26a1da448696ba6a0b2b2822cdce135b1d4439e563b9bab627272568f81f63e8723f0539e262568ea548eb9df62cc3ea0a0c27d73c4e6a254164fa41626bf10589acc4a92d21a819581d6ba7d8ebee4e7f0c6488568fb2f24b1b598ff2661474d95c9df6244308b99a8cf0c639d34b225d220cf9ac6c9acbc4bac659e7e93d36567d05916d0216cfa5cab6271926e10e489f492a32122ad0fa3dcce6eb303391e6efb7f8a592b15a752367d9bacc4a84099c5991d5a0954099e56fb236bf93c2c8f9332fc86a3e677f8546271f1539784663f5b17197a3f0d33a7e0912b9ee66ff9b83ec742e82eb54f21a50a9f12f348e6ad26e4de164cdf6570b92ae3e1aa86cde161aa39a7cab898a68e70b7d99e4e9b)
(k 8 5 14 0x1661732735ab47d90e1ed227d12b879ce1de7da7d532ce4e21c51cac73bec3ecef4faa626c955189b27c9159c9c7d84dbec3ec9ab306b4aa05234d04abfe3e24f2932c939fe5b8a340a55f62dc39d7e7389c74ba10226cc2851462ad3626d224524e5589f428855289b2cc5b98c4daad224d86895294ab12a1730f32cef51a1c39dde3ee3a24eef4d96421f132adaa9110e489d4fa7f0869fd192a6ff12b0b658ff23ab78f8409dd0b4645b94c858fe737d83b91c3b9fc5b63a0ee3598d5a3ea443b8870d6b73ea5c1ad22172635687f2de3a204873ea5626cf))
(br 86
(k 8 5 11 0xb351cac48d22d7085d5d7240c3c879feab8679269b9b90f6b859c3c1c526a393bec434ff998ff8788cbfd8624e6b1029b887151899ae1b0f769533ec8e9f7330859ac957f8c30d65999c7fc051f0f3a8d711f8d923132164cccb273137f851a7c3e95180a6e1b0f13626c914ce2639bed9e790fb998b312319358ff2326b4791309f3c9f72707da04f20f2912828189bbdda46cff1138d9fe63122102fb51c9c49cfa35d46205231949b9c3fcef227199988f87811e52cee1b0f0918cbfcd626c54caeef21e438a4a364ce6e57a0c9dda069869f63edfe434ff31ccc730d232d0e1f7050fa46ceb199987d3fc24e5734c361f136787f905899052271b3fcc61f50593897a3671236239f6333327249d1986a452697)
(br 74
(k 8 5 12 0x4644751e7f9ac61889c666a7f26a8ca4c23e324652d35a5c24b3d8c8478758d9ccfe23644d1b3fd5c46e334549afc7d8bf205221228123e35c89c7d3313e91a68cb2166f266319268121625635e3ebf0d795a3e6f3f9ceae4d9e84acfee725674c3c4ad1f4f85f974cf4884fbeca3c7d2b5189499f5787c9c2e69a1268f2e6aed7968fb44cb091f1f1374fe2687889d36a29b27e99891a3ea220437974fe2e45d67adc958b98f8b94a4a2945ab8949c546937dc9e3b05)
(br 82
(k 8 5 11 0xb71263fe5e8dc649da3a4ddda24c7f3ea3c46e322328f9ea3a16f1d1de3893496c343551b8c9f4d621efb1f68f0fa4b5f727137a087543c7d9387d89bbdda46c21e273306b8b319999c5269710d4391d21c3aa3e319167f093c743be5b0f408eaed3b876b9c465aa1c65b0f101879db45126ff16e2dddb1d4793b07f958ed87c9c8792b938690c2ed5b91328dde3d13d38927103459590d8791b2472f3091b25e8d89722647e6b1b4be56932cc64faab0711de474e29191839c651d21e82c2cea24f452461f6265064e85c3dda20a710ea46cfa49d1331d143da3655d39174e2914983ad4c49df649e161d636931058f8d78e85d1d4913b899237193ec4cfebf)
(br 106
(k 8 5 10 0x6f0f282882b5cff0794dc4d26bf25a122d70b33fc3e7a4b44348f76c3cf243477bb4934ba143b8995f90f4b89312e850fe2e54591a660a244ba21e77a3dda7513320288c8dde4aca291942dae5b132465ae7f11349824f4189a4cf2915f92b0f2910ae95c9c8f849e3293958939e497c8d2313558a38ff351324bcff3d26a244d6264ab3fd044b8ab25e5f190339dd321dd221745fc3449e831f06ba0c4dda4348f91f283138699c8f91f2e9134be1a913f9e61e7d)
(k 8 5 13 0x5b9defb1ce938fe26e3ecee79a2a7c2261dc77cb66e4d4ba444d89b5144de8a4b84ce8b373b92d5993502276ab9359ba5ca292f4dd36798690d29218e6f3b47c3c32d0b3bd1e122efaa9d47789396efb8e8ef0cb7d9df3747c5c88f1bdce11e77cdd134bd049396e2dc89bbd2e555ce1ce9398cb7226ef558f4918fb8691e1345506b2a98c91923899de19677d568245559e52223c5968224f57968b926c5cadeaa2ac264f253216b3122c39bbec30cb249c7a4bd5b267373cc343c8b99a9359d8559e4c30be43572a393c7c918972e4266ae4a68281246ab93bbca28ab09135a5c4d92733d2f2fa08872641fd1f266aeab3cc4e1e7d))))))
(br 118
(br 125
(br 147
(k 8 5 13 0x8e91d55933450ad91a3b37056933519b861a2f0fa2de4bc97215aa38bcc42f556186bd0cf378783fd149b87d87aad5221e43c89d8c37927374eece7d13b2b89149ab5734122e2ac85cde8251425cceab152a526e758ed248e949486761054588b40d7c2458649cee6e22442a7c89a6ead10b2d17e49849cdd5b5594ba4949d24a61a30c9497341aa89721a852aa0a69912948a243fae4ce2e526754f9214dc28c9f32ae44ceab2956d349890d9089995337a089f52c15d0add2766f948989372114144a8c94a8221b579088b51ab41d2c39da9a25a6f948bcaba9bae456ca68291b18a52667528251ab443437b0e5222d5da0a46aa1d4ad15544b7428cbf949295266e81126409295687f244eab904a52337089a4abb21b7aae3b43)
(br 135
(k 7 5 11 0x5e9532119e55cb7af8ab77ce41dd6630e6e4fc9faac59cde424dd5f2a4218fab799c44329471712e1df4b88877d2ce93769329129272b9a5a3e25c6e90ba9ade6622c8f1669b25261adc1e5493ac2e6f1d1498b859a5d3757c51d453618697548272753594c194eea32ae122654486b47b0d6f3b1865263a4dc9b91d0d02e9528b5587d5ea26822924494aab089a9cec9d88596ca5d313)
(br 155
(br 72
(k 7 5 11 0x894a4949d41573ad55399994c4a4eac328661a2e4e4c3a094308f73ce64745126458c337a96272e7998e91962623c9cc5e3b0b2825151da58770e7948b9a089cd068a4a417516ab8e94e662e45163b330fb63898770ef4b11f6361adc4492d9c87d558ad264f22c72324cde9b)
(k 8 5 12 0x12e5b9d433d528fa62ad11e8f99e8588f5bc746189f918590de8b0b32b8a1a7d9f634d8499d47d0ea3eaac49a3d5215c4e6469723e9f1122cc894b8cf3e88b0ea935c852a4d1ea9186b72dd140ca892b99e19ea919e0f2cf4d87577d8d5a22e4ca145ba943c932528b732a7cad0ef328e73c9d42b499b1cc67224ccf0e73eaac49a3c67a6c2b94a374eab78ec84a0949296e223e9b2522e682a9568a6d0455c44779520e6a9889d2ad0f2246b93a88107967a15365c43ad7dde2945c9d42055a39ceaef14a1dceab72dce68a1d50b0a1ca444972b7089b8c2cea50cb752a7c9c936ad988ab0f28f33d4302ad527d67a6c0e771a5c2c5c875558a92248f73ade3b33))
(k 8 5 12 0x44d2ea903ed7c428fb4513b3eaac4ec56d7e668f54898956484898be913e8474eadd47ccd6e07dadcfca0c4c98a3e16e70e79f89cc8c9cd054d998b72721228f272b95b953506af3398874aac5bae42dc99a4767b1a7c5066655e4225ce794ab626ef28a44ca9bbcea27c4fc4c489334e4eaef3b89144c9c93190ccc4e5228e9868f1324fa664ed133a91d3eae56f1f29227323aa963596864a42429354873d5652ad286146ef2c6b2d0cf673ce68a13265a94a19723bdce1733f859d47382da8c4daceaa3745cc2e7e2e43da244dacec69111e1027937536ad9894915aa290b4084895b395cd2c556a285d5c2da9642c7f294ad51949216b911edd1034b49d0e3b17))))
(br 133
(k 7 5 11 0x23d873702e68741898a5bbc23e6ee99889bcc4df051531531d966664ccad8e89292227c992466e28cdf315981fd3339272911224ccea890a3489f5de55c3a5227d0a6a92e99993359cdca4966d589b9c23e4229313197313f896a9424cf2759c85ccdc4793752ba63a2949bc9e1ebf)
(br 130
(br 137
(k 8 5 13 0x1667f08994b9c2ad234d874b9c359d32744858662755c889136ab087358ee5999498931504cab912e52ba68e9104d8fe8574952122851660b649d5e62754484dcdca9966e714128731448ab9433acc572ef0d64d8e71416eaacfe287292873199c9ec62e4e92cc5c6ae055d8662755c89b1fca57499c3f8e93c929112dd55d0c50e5229682a9a3a7ca09ce246919392910212e8794ba5de1315c9e4918e6974d88524e59ca45cd0552ad10a3baa69dace08993d9e822a4c097b798f8b3a7c2af4794a5b6112e55d45d30f)
(k 8 5 14 0x1338b8e915aa0ae422c7556813e75aaca443d0572dd2fc1ac99145909d53e58d22ab93bbc5692228b218b8aac461e48c88a668f2ab430819493312999d5687277791b22e87a533b0772252218e1f2774cdc528a526e1ad57433a52226e99891266772a8912fd135728f433a82acba748755ca445c8e94dab62f312424868a16f339884cd5a2b622b90dd2ad3e1d57956aa4e912227c815568a13f115c8910f248d566e12228e235314a444eb4355c9c5292219cea244528c33aa7e9627e67317794b29721247113a4618a2c466626e5cde49bc4521a9c9c54ebe74cee1f1f))
(k 0 0 0 0x0))))
(br 119
(br 68
(k 8 5 12 0x1724c943173414085fcc4bb3d122286ab3a8fab521e16f312230f1439b8a1cde625047ba2b5ef2254910e655c816ba1e9721eab94a02bd0b94f923157415e94528a95d0e5288861a8e6911f4fd0529051ae63f111290fe69121559aeda0674ca7c4a666755c9234312227d72283679489124e99922b92af29a1c4c244f630c45d0495ca4d24ae8745828c3524b517a4c9332e4b53ace414c3ab0c73987395ea442534b9b891a382dd5ca19f7272ae48cdd8624a50e53578982d89745cd458e8705097aba9249c3aa8a8b1ae861459c94df72999a7dfedd)
(br 63
(br 110
(k 8 5 12 0x1134c44c532751315ca4428f29898751729198d8449d1f4f893a7ea64a44c93e98ae6571112298898a7d52117411223acc5724f4a5cc493933898b944c4ad163e1d49598a7ef21d50f0772553e1324aa7cd71304a9d6632b94d5c26428f2998a54ea488910a6752553f4311e2462e2549104fae64e30e2f438290f0e67539c50d73178884ab0c45c8f4c99c4a9272ac5b4c9d4b389593a7e52fb13626daa2557a495322529526430cd523d32252fb15388cc52b393a9430ab9883aae65357099b995618731a5c7c2649561895a1c9c153318287722d254c839a6493a541452b79099132b9ab96c7194ccd3e464174d28caf42d8739a418dce791174cec65ba4b540ea534fa649a80eb1f3b8778bd2ce76a85b39c16d86775ece522ff)
(k 8 5 15 0x202a5504d51d23a49f408996a89112b35afd720c6b50e6a555c14808d504aa7ef21169f43e2623e9f6ba021029598ae4e91ae1ae99a869f89ca60b2d1367f89e893ca5f6a574913244a6c643290f558a0d0c89ca57ea50bf98a3235c12341aba8713949193ec4d5cea57fa5435ca1c4e522a67ad5829740cb2935c534ff739351439abfd57015290f1195589ec844cccdcf016a9f45a95645cff286ab8087f91ee71af1912b516a64a89155ca60abd))
(k 7 5 10 0x528d5172d70d55f8b95acc67a2aeb90b9b1c8c94d0c55e531356c145e8d52b456b0e420d2bd4882e69b050fb739f49caf6662e4245aa7d1aa48e0a18cd53e84cd2e39c657b636b835d73052324666a465aa7d14d8c943888c328ea9099d0d3eb982ab68a0854bb546bc1446d4b2d073ccdfe2666a4ccff26688c3ce71221e52f236a9f42451b6a88da443edcf337faf4d701)))
(br 116
(br 130
(k 8 5 12 0x13e7310acb17e27ce632c49ced5624c48aae9a5d1021f6899fcee479132ab4b38c74245561c45123e246c21dc89398cb22f43559a44f8b348891558e74dd265d9e8ab21455a449489f3993122691559745589b4f89b07f26ca5229396ad44cc1bd9e919b844cfb949743789f4a51340b3ca99172272b43ec3319692d0a31ce8193a172b12633d6e23c65a8e17370d728917227672dd03430a38591e23c9b08fa5aa70b22f4340cc4a392b3ec49cde9616c388e6cf4b87f21ecb1265d0fe730d73fa04df298ea54898abcde166b90b0ba870fb5aa164e1cf1347e3618444d368513669398952151e27b0b09f8cd1445a325b4090b095c3cfb9490b8d88597c4d93185c3d029508798d0b6b8a8aa5f73709b1cc4da1e9f3c8734bc4d9ead)
(k 7 5 9 0x2329391c8ba6ecf1021cd9f1d2162ae2e49c2d61e7d9485595712b17be9463a4dd171192330f3e91956ca4388e626e8b0b238d55571d67893c5c93c2ca19438b94314727aac7442e2e2d44f95a7393ca526a5))
(br 115
(br 128
(k 8 5 14 0x11d23a464548993fc4cfaa50d24cb74224ea5e844d529516e46627331528903ea94f6932d8fb12a89518fb1f64d626dd1f6ad0fb26b136ea24cb371323ed13448911215ba24ea444fa122fb2272f0d63f87f39890d367a465f67d5291914d8c90544c4d7aab2320a587cd5193091d23a19e66a90539dc65f629454899a28994891199b757e26488a143490f8c9d45490f3aab44b8758caf566ff23a1219d834cdef3052671116e0ff573a9531d6e8549a48c9d55a276b70fe1cd523ed238c8a90a31910f8ccf48ca8e6a7d09bcd472ad22e54c754a4e490a1e998ab4ccb31920a1f7330a7235ba244d6462be8cbee666b266586567f5ea3c3c8dd122799c93211e5105924c4be1e7528d664f51e99246a50a52887f9cc998d7234c9f632d5)
(br 130
(k 8 5 13 0x4c4ab8e6fb35c265aa35eaf131aab321e2463a8f04884fb76af2913f193591955c8c88e91dfe949744ca22dd7d92b16c6f6b8811f68989a910ba25455a46371911b4a91b6eaa42e9ba4aa657e1294652b2b22e245177db751e7f1f6898b306f3aa564e4ad310e71385899a17313ec1af5785cac938ad49e362166b12a27d5ad7abc4e520ff3395afb1fe174474ba756aacc6e88556a3d5235c3ab7451851a54ba4dc2ea4495a3d5b4d05b27cad26649d22bf358ad47c6e329326e4f52a5e91d262498936ba549b9ae8daf6562f48e86bde57b3717a55e3a48a55f61222a62e445fe8f23a35cac8ea42bca22fb6e88ebecd75e42f487310bd093b3b74d6254bd6bca49a92627ef22f4bf6bc6c48d362689)
(k 7 5 10 0x952d8a9448914cc48c64a9a241aa9127ea67f8985a9d49b9c448c644dc9bc9cea4ca257e4cc899c456aa43568b1959b749c93989899aac518ab23edf378e9525042acb7d06931d9392b475264e43aca424e9223c694e4eb1d13e8e8ab95c44fefb)))
(br 147
(k 7 5 10 0x11d11d94a7ca9256618b98e8919a6922f43497b1da0d5c28c14d6a698e8972e423b375593b13eb934c164228c5cc145ea448b9722f5571da08b29d5452aa2e4eb2128c156bd2662ad2e75908ab5a9471d94d0c228c3b1a2e13661923172bf212862e52341828c30d659a629f0c34144a9d6ab43949291561ad6a691435c895949d63a7f)
(k 8 5 12 0x1411399baa71d27e25d6b292760f6533a94b13b90a3d271713b1c6668789bc7419e6e0e28ba1ccc99c3ca1c5d122731d13b2f45ea971d5a9414749995d233726224345a581c63b67a1c5d269b1337fa3a448ad19d1d2662d84ceaf0508f8e96cce4bbfc9089b10a9da3e871749aa4444518d7292661e4763e0ab82d4488c3c9893350e224168226638aac4a9d63aff13287aa277ab898d5ca59327b50439a0aa927e0fa619a44aa651eb38989311231d9ca3ceb438b9fc514fe2e4ea55c2e48f3a9fe3a2242544c9f663292a698a6e0fe9961a3c21946b9888a2af49894580c144585e8eb49478755cc742ae3b390754491e558a35c834a3cab28c51cc6bf118f94b1fc3a89ba2c8c2247f328991327f2522263a7547b0e2eb7)))))))
(br 135
(br 118
(br 137
(br 84
(k 7 5 12 0x1bb29035c74eaab29425cbf2ae5a1bb290f24a53f1b2529f8b9224f72fa2a6b010a2a25676e8dd5c9561d4a3ab4ab508a9cf4a2c045285c9ad5b418f8b926aa0853d5fa0a1e3e5987b2a6a0d5ea329929d21d44f827cf2574592ead085ac88512e75a2a2427d16515122849f10b415b84fab4dd4b9ac4bace3705)
(br 147
(k 8 5 13 0x1574504bdd450d150af9050cf44dd43457cc344f6d24f4a3aff5111656d15ba16e8b14263142b3843b9d2e6b4289727d36112329028528aa114220536284864dc532b5171fa0c148694a1124fca44f942f91430da29791428b0aa8688710e86a8453c8194a826bc9a142252e5161a2b55325d029b82ba4868bf528b99a92d25aa4a6d0d0918683bade6af922cbc5a4b921ae982c9447c5592f50c34358ab264fa5090e8fcd5f2d5)
(br 75
(k 7 5 11 0x39c09142be4a0e061b2f0869e6822b421a851da85f31b08713e33df31b43446e6a4d485a790123822d3c17a4233869f4214dda2897d15358082aeeb592774582a24d6b703e8853dd3dd256eae07b2168afb328671ed020d644add5613f358dbbc0d2855b8471ec349f57a2f44dd9e7b094d5cd23e87d5e8c0be4e93d95e1a4d43baf55624a167293a60abd0928b243679370f64dcc74f2ba15029b)
(k 8 5 11 0x8728ef9132bf142284d6e71f21f2a14886a9dc6aa1d326326a35848be54908913ee90eed550ca48a143291429abe50eef1353d8a121c435423550e633b821cca991aa3e4d5145a0c348a3550ea135adc0ee9f508791dcb716e5f95e1a2fd029b1423e61a4092509f74c15de2f4a097b5717e814d86b13e449f245202d51f23e46a9e6822450f0d5b88916e3cbe419f6327cf2448b195df31b079808914345090e797cb566b81))))
(br 89
(k 7 5 12 0x2fc47ba4f9142244a142d2c5f8916ece42160249451667013a9251ab0110a48ce497a3697358a122448ce45f8f950a14ff3506f11c44ce66e2662e1bd2e22499479724148bafc3e50a44a5d029b0d5438d54e66e273250a192a1c7d81eceae79284c9173ac9672b9a78a11aa284ea3d1026a8eb398ec2c1f52e1ed320fa44a1d1e1f57212543a85aaa9)
(br 125
(k 8 5 13 0x12e559377f09b1dc3bccb399b842a04ef4b9ec4d84dd54376ab0d93a172f17a0894bd14ca12724f3927337329dd4a12f111221ac9ba5d1228a653bce4ea26f2921a1ee8a6542adc4b42e4eb1d5b90d3a64e16e4b553112724d8a52727554c744dab674c9e6e53079204899385bca4c24e44be5a9ca1b2716e568dd2b64e2dd6330d14ca1844ca173914547e524a61b2707793aad4aa3035add0a10b2710a2dcea899c84fa5f110973ecb4224f612e5253744d549c8972dd156e1133993ca4ca10a6b27327202194fa7f868ef0913da173725c4bc44a8c8e25e9f35c9d020d6b713b5be049711212e854090b25d4a2528eadc80957aca3b7b3ace51ec3)
(br 119
(br 147
(k 7 5 10 0xb29214fc7c0d73b94b0ca2a829bd4c2849b994aa881a9a8e3f112664dc51d06a7252664dcca19c3398ca9a52a340ba44ccae0d6c3ab81f477ad98c4b8a0d2646619ac4ca6cce14991afc4c9e452646ab298a514b43c7c55cf43e92d528d55098546f9)
(br 162
(k 7 5 11 0x9da965b24652d2db3c4451a5ae9267372c23a49999d0a246792acc354c7c1aece8d88f0915c91e2e6ab39738a50f28511e23c7daaa5daa2b44a5564a71628e878f8ad9c985461f448a3c2467613ead4b4c2549e587010f228d234dd429c888c8c478ee252693584a5d2433e929252a13accd2e24626c7d26ee999a5c3e8814d87d43896cce6e791d24791b9ba850af9)
(k 8 5 13 0x9cccc2aa9ac04faa325224542152873e84e6520c6a16aa1c7f1464cce73d97ee6042a850f0b26f331d821ca950ca450b54d649426e3d44ca448894a1d42d51aaa9122949254a5122a63086e954eaad1338f9559b899c04ca9147ce6b2c306ace494d249ea2e5b2028d91b2250a54d8c94847d5494be67211f9cc05aa8799843b9c2b697808d545e2216d6a85b43a6615489242751995b51cc7019ca3c057aac5e031b9189c8b76a9ac13d3eca5ce7f1224a4d550a1c889121e4328f3019ca3d873b)))
(br 143
(k 8 5 12 0x13726c415370b27a998a57ca164145cc2d366117a61a664d49aa6f3309a9e51ec35b8ad4d8479d49b14ab77c88ea8c568753570235b0c52afe1739045142bf2dd0e4050b9188d90e20a43a3eb30b0a7c2c94d24dd258a28f921a66a135add868526a0f28f9d89aaad232473b828a135586a915626d6e4441e6cb392823a68b052985f9ac282ab35adc1566e282a2cde0a5343929217251454ee52dd6185ca1cb8925909599d8b999889486a70515a43542434b982a6d4727)
(k 8 5 13 0x1f22cab9d1d6ec3096c6d86474a4c066685ce4184dd404828dd216723746ece4c26399aa41ed6e858508814b9ee464742b9ec93add0b1578091d22e2b9ed0b92c8cc612756c942dcf30122e2e56e173252a68bc364f0551880845e8b0d42882b76224341e482a855a429ec42e4ebd92cce6e9b04de4e49dbb1124e49c86115371369b99d0ae90853d8850ea25a33a1d0a639a8854d92f12f5568a7b54c044dc6aa6e63509532e73774c2e6626c4cb744d84d8a5548ca8f090aa46ad46b7579dc0482842d1ca185c9646bf))))))
(br 128
(br 110
(k 7 5 10 0x2a4b710a7f0ca556b339117450959e91342a420aac31873d1336d9c9d44c8852647514625587295bc4425f1312f89a5d6ebd06a9f49a899112aba5c9ace652047a2a7a856a9ae2612e48cd44cb544e5224789db5451dff358c9d566e7)
(br 115
(k 7 5 11 0x5290b3aa3c4b88c94588bfceab328a5c94747892a3d4a23c5c92e6b14f47a965a2a44cdde85a3c4b8ff38a166b56c1477939898610d7928ef44a5c1fd1e5d66a9786b9fe4b4b135ac92d48ce6524943fb0c048ce4968f9a90b44acdfebd079a2a224b8495396b8a3cd6267f5e8d72cc429673910a4a8953aaf444cfe3bc2f632b348d2e07aef2f628dae7fa59f67ad5)
(k 8 5 12 0x1e4678f3350fe2144badc559fe5aa526a4a95a11e8dcb4869135ba94a8aae4dab52e1579aab486896c2d72599bc27a6b32c9b2b8712dd1e9742c142ae6a167454b89512a7f4e48ca5c4652e8507b1ae1c5666b4b9f67a214429e44b89742adc429393c9fe1ad512e4ccd7125559b4548b9122973589712e6523cab1567f52cb421491a5d1ead828889e49710a4cd2f351235f84ca1497358956b92311191a5cfb3d6a88fa72ab1aa0634790ad599a5d7aef)))
(br 103
(k 8 5 12 0x9b09b5e91332d4b0d19614b192a6271d1134b84aaf43b8a9559194b8ab2329789a963afb0928409e52a156718fa6c22c7752b2e6632cd717a26d5a6124a2250d958569e5ae204a565c9d462945e95a9b0873584fa44a52b6c24a4bd2b5372714a21d5a2b536a90ad308bd448970ce9689b4fc9e522a44b854c6e7e57a8a1627050b79687923a25a8193a8e3e1475724e28eae8dcb65625c8dc7626227350ff50c9c4ddfe35cc626c46cab3589a5c1353cc4d0a44d1b4b837a0428daf5793c143886f21c43cd64e1f44b4d3054b8811732942c355a16e16e8b0919b9ec23ab79c94df626f1942c4294d97330ce21a819ca8c939352ac50a3212a3e9ad6e978e84292f93a7c204ce204fa9786c4d6af9)
(k 8 5 11 0x2ac519570d25426e33ade969384dc9e26bd0f24dca330dbafb2b214b559590d29b9368ab507b219864467619e4e5150abd152909271525a64f59045bcd142158721ab828e4f5988b760aef1255982d67aa330c2d525919d5de1464c6522cdfe1fe9b2cd12bd0599e57a528bd146a57dc75d20a38fca44d91f59ae42f31f968d74e496c9c1af2d26893cdc938c38fce4eaa19eb55f21315ea2426e626114218dae85096ca450b5586a9054cc5de6b92b24e4a50a0f6a32f5132559b9c93953959511966b943579e8b0a1493ca437927a8865942c3abcf4eaf910a24e42af45ad465235e362d44d966bd44ba60b0b))))
(br 118
(br 119
(k 7 5 10 0x48c355571f13e03ad35429f05d2bab5cf1316e4dd3e272910ea9f73c2c1adaa24a52923370fe4dd321fc6b48b56762dc27e3f37a28359cc23c5292d429acc6264a539be41ccfad50a59685290af999d152f01)
(br 133
(k 6 5 8 0x15c93048cdd868f26e8b851a7cad93b2c59a9e8ba4e6f0b30b396c7e4a13d91c9d17658911967524e4d6baad125acd1c96c766ea10194c71722f1d9c81b64b3914a92c766ee7)
(k 8 5 12 0x25c28454a2626e70e792a3f210a9558ab0ff35938a2d7e220fea15284dd6f33065af9fd0a1520eaa999a845b94a6b73a7c9ba2e0bb13738e90dd89d14a39384789f3c88fc4ceb4515139e2647a428554ab47487f599377387751c5cb9c1963e285ce7f25244831a6f473badc4993d4b54239d5a47c1552f633594725c3a6e3373bc9e269109f12e428ea2464e27c33cf69113e33d22775b91d49c8e91d0fa91122a13acd557370ea4944fa16b249d5a15a1432748cd43ad14fa24b270a55bd849295a8507da389f56cd4d6e789be41478fc14dd3b88f8fa598dd2acaf3725d5225c891dc359572d0c32ae3f051320d69797b756e4cc29aa45581565754d151d6ed0ccb0916e84cb749754ace2f01)))
(br 128
(k 7 5 10 0x25a2fcb78ea94ad119558931cc85d7485c357ed510d67a3e57432cde5fd3e17050f99986b13991cb42476944a5aab5e8a50d645e76990faa2a44266fa1ac0fe992c8d74d36afc4cd0a2661343335e7b2335a5daaef)
(br 124
(k 8 5 12 0x12abf02cd5b1992bfc93882a5c1d2ad82b9d0a49c1f56a3a47d10a3e9c55ae79ac4c2466e2aca6a4a27e264793c7c8f859c9e5a2cc59c9e1a2dc2ce3f27488b353c2b5672724e3fc9bc9d66b524ebf49830e6f1926e0d6b5a386d23c2cd3e2cd26b556c942b4bf9b851e9a56c7e4f053ac2c658972851d898494eecb1970b09f246ba27c8e4652e25c9c8ee915b84a90d4f91c3eaac86a5e4e47c4b9264fc345bc766f135a92b49c65c6465c2c4a9229391f2844a9221dd6b519b831c14284eb3720b2724b194bc4d5acf)
(k 8 5 14 0x2224788f1fc3697e1b47347c64eadd02e6f26313e488b9568854084aa7d1d9688523add15b67a89c4d64751926a38a3b270b624e85389ac915f8bf224ad478aed0c8eafc4a90a12b5d2d4ea09935a6f1939b5e17050e7568bd9285fc9c5fc2ccf8e8c34dc9f21a5eb5c568bf12f139388ea549108189ab5ce12a6b0e291152ad8fa4c5684dd1e918b859ad452c345461a4dc5f89e7a91166ad938bd196958e842a54b99cc5eacc2f566896bc2c2959607f89a8442e3a954f83fc4c476267723e25c6389a552242c7724e26e85a8a3a54c4d5a4949acb4529373c86337d444deba0de9539c2c5467e122509ec739b8854b52f136bb3e0ae917a4adba2544b54226a4b67ae74ab5c0a1b9d2abd92ba616ef))))))
(br 124
(br 138
(br 106
(k 7 5 12 0x12b1357796617e59cee5a10e21e4ea30ea9f2fc48b2e1a28c13588a8dde122a0cccd68725a20aa35cacc9c8a8d6ebb3b8f88b079598ee2dcaba1c43aae97accfa9f0d65747a2dc868b71be53633ea46267f096c9e3e2fcb30fa4d23f350a32ce4f0b9b83a4fb2b0c6222874cd4621cb69f656544a54cc544faa38fc9dde21c359dc438ee7f133b0899abf5da087d252913fc9c26a77a28ab9cbbe269d)
(br 86
(k 7 5 10 0xb32329b14995c9c4ba4e1669149e164744ad1340a544be269712f898b3949397fa44c6226810c639a5c8992931a456ecf25612b3b8f8914be264ac97c4d1d25e91939111f6122b395c9e164d87511d88a0414cc61dc474f25351a1dde9d)
(br 116
(k 8 5 13 0x13626c913e8e196ccc2565aa30895f8e1254b19692d0b126e9f30ca412eb728e9ba7d5194c4c58a6f451574fa6f3b3e9cc526669592b4cd0e4bcef2c66e4bc979fc29329999339b93797d762626c28cff6d9d83e93758cee5aab11618d0a227270f665a6c3185751517373e8850ab3ca6c9108b244be4e626a53f85595b2686789a94228339bc7b89a6c9b9379386b89add130d0b395858a553621c43ccdde2941dd467d1223e8914aa6e7625c9b2c43bd224513e18d0e5d0592257e0a67328cfa19d22a5938591ec18ca618c5d4388793a4451c58c9d3621dde0b2895287f3bc55a6d226706108659a88f61122cd454a7d8995728a969dc3c9372b15396c7dc29d)
(br 136
(k 7 5 10 0x999ac4ba6eafa6d0b0ab8eadc9a92d93caca993316f53358aecd676274166a38ea044eaa628d735d93c7c12eab91855a256e23e26b5316f373eaac2c73754cfa875192d10e54c9aa932b3f89f0b92249d3ea1e3ea393849e9236a1c03fa8cf27da4937aac740fe793ea768aef)
(k 8 5 12 0x25ab323b1f09ba288126e3afb0b14d95b9dc34aa8fba287dd163aef13b86894c9c9acdc5cc65660cf33ace572f21a436564351d1dc9baae2647c9b11313733a55f71d089999339b84d0895284890277226da6789c3672b70399367d2465226c917f9132cd0b2466d2569acb44ecd628cfe44d6f0d0b9898b9969354b61b2f429511135b96229566670b73be6e6d0b112ecf9a96f0d0b312b373e859a667d8759b9ce3a12a4dc4dfe5db080fe4d99e26245f659db49ba5494a6e9dcb44592210b45156913f89aab6c94d8792c2246af135bc3672cb)))))
(br 133
(k 7 5 9 0x9d8f9fcae93b2909bc9dd232c4f9d55a1d327aec144de365ad3f6a86aa6f110d55ba6f5d3983be8e2ccfed50ee33d664acde722744ac3fa75dea31f69bcbc8f9de2166f1b7092912926d2aa3354948a355d662ce5efb1465f8ad0fb4aa8e6e4dd53889376acae4f2d)
(br 103
(br 89
(k 7 5 11 0x28c125964bc4b4924e9dcf691145518dd88a1c8992959eae1224e9d4ee4347f973114392b27c204eecb15b8689cd5e56a3a89fc8fa5a3743ad2d2228c8ed2e5e1460faa330a1e23190815084e9233925a075284912ad6e73570d72f568dd4dd452a6adcbc2153e2241848922c350e4dd0d40ce54727)
(k 8 5 13 0x4e89bb8470c6c4766b110854a9221ec95272919bade6635c7c464f625c214a613a7797b855a081244f677055a5672535b83da331139bec25e1a524fe46c434d697c9c4aa324a49d23b519783b84ed665697d9c4e8ea1ad0f4713a4be1b279c98d5a10a2b456c76929705e50d7486842cdcad10a91ae9dc244ee0ee6723b512284350a779bcbc988e621d598e8b10d69786ce56f1308b21a8551842a72950ee9189889d1c489dc95d44fe0e6ad133a58adaecdcaa90d2b5924366e26ead89a5e320fb3725a081509ed2e224e6254770ee2465a450733ea5b37a284ba84918eccc4890d20442cdd2e06f4486bb0a5c25e1a85a2886a040fa81b18ad9ba5c8da46ba2cb4709786a3b379cc4d6ecb))
(br 88
(br 150
(k 7 5 11 0x11f12b3dc4488a3e2229b959117d831953ab9dc88a6e6eb70bf3ed3709749d7f47232516765153b9389d26e8570d4ce62929b28a5b9c227464a6eba7312a9728a284fe285c28599ba474a6e5b9423a49c87d74ca41ee722a72774c7cee1ba3c93a7f1d27d4da8c868649f5d24ec26d57110324fae94dd74e621a9b4de724648dcdc9bb24318c9c9d150acb)
(k 8 5 11 0x2265e1dccb4a99c9b8954be96939742265e13b1f88d7451ce47f93b8d8ff12f1b9892f0e76125e5226f314a511ae865ca47094f94cde73552564ce620fa65d1c224d735b0851b8495ca49d28f379cd149b935253572524ec8cca4ef4726a9988fcd6ba9ccdd9646d371124deaa3eca4e10957084ac4d372a27d94d5d6e2a71f1de9ccdc399298f83ea73297d9eca89ba7d844cd59613eab51ddf5751c740927789850914fe26c338a5277458ccdc308633b8a50ce63938892527d2527b4dc4dd226c8ecdc3a55123b399bca56e13baeba493a77390f656672fb2564a52b9c8a3d646774a6d462dc44d6e39cdc3b8fa1197498e8aa316e2dcfa508851f5468b1d228ee93e83eba4e64dc399927f9ca6d970d))
(br 78
(br 143
(k 8 5 11 0x3a51d1aa4768e779110fa9111d888751e5aa74bbc435d29b3085d354e926c2b63aef15a1ecad262dd888611e5ab3539d748e851c351d3987521b5f4d812b1d39ab41221fdba7789b546ea568ea8e6a55c1ddaa912472d15b1d7791d0813bc8ce970ce44384fd66663753988852a1d2d7484f9fca8a1c734b5aa2044391d4350273273110efb08ad3988196b543c887112a586ba4ce0793fb7455bbc98cb454dba54cad8ec442a6870c29f96ba4375aa529294ae5a4ec59a961a8ece54727)
(k 8 5 12 0x1ba2e6573526a778fb97895cd495c9e2211212a1ddc2794fb7452a6f0d9ca8c4a89ccdc21ca67f9cc97a5e3a2729b2364bcfb3b869110fb97a5e5aad1275284d9e42ad36611de70a5e5ae902b6c33593889cd43a66244e6b27598e948c93893a1e57350978dcb5ded51f61367db84c2434fb9392b8d8a510e86cac12b276ecde7225c2cd03271c31b12a4dd138e93796840a461b39568b6a444dc2cc4e4ea504ba4f497da6f2d74843cad371454394f3bc4c6e843b766e5149189c9c6e87327735899fdab29))
(k 7 5 10 0x584dd21b1b2760a343c9e52e91664d50a1365b9f44d66f1db08ab2cc5ba1b611927796e858d877a1c21d5551d5c5b9ec43b76224dc9b90e36ca419d224dd4a21c4dcee830d74d74518ab4dd2a28caacddba27610f2789ba49d93b4ae4ea306b43ade1b39))))))
(br 119
(br 133
(k 8 5 13 0x2749689b1369d162a38eb850510e38505428b107d8e842cb5c23560a7f51821d4682b844ea0a46ca370c74e62748e91b92b8505918d5162a31d23564620426e3ab151ce44d91b354c646cd59184a9dc872366a9fd466112d5c93a8285ea75d22229d6a9ce626d0a392865cde0a0eea30fe4e98c9b9196aa146a9254e9cdd2a51469b89293faecdcb982a24272a33a5c2384708e10734ecc5d33311174a3a0ee9d70a8e6e23a27d3a28e22e15c8914dc4cd3a1d29c90d22d70874e83ea74a5a466622c21c439ddd29d51cc5ab15)
(k 8 5 12 0x28c8e8dd1baa38887491d51c45131f1ba4dccb1baa38eac4568a358844972a309d2e5473188810f37b284fac5462ac73087519fe8b1174c542f646297594456e257236584c4ce5290f4514a89aadd2111558ab369a493885a886715688d4e8b3d24b1d5194517a2acfaa332c13e144d2a33e9964441e53189d5c9883a90cfa911ae27c878f86921c8198a8daab90fa24428cfa89a7daa32c95a8d1355ba42acd611f52a8eae1732b54c9ea3f23090aac87204faa3888144979ea1c27b53a2a941a4faab74a262b05))
(br 125
(br 116
(k 7 5 10 0xe115b4b89799c441c53d4fe522631988ac442c909fcfa217274e85295a0fe4d99d3b2913185c5d922ac36a7a28cfeb7043a766f0b888cb1518b9ec858b794ccc888cb4de2e4dc8ba7652a325a45d1939838ca445cdd473b030a66cb12da8a8e53270a4c9c4e1b49dafc4d6315)
(k 8 5 13 0x93ca44dd2794ac42c45ec9e532f27228c968fea54741ee2624e5751cbe5214b290d6970ea3da673967adc589511335288b58ce59e1335ba949792f3aa74388710eb3945ac652cb0894a56e525293a96114729588569175bc748b9518eac67315051ac4fe9987f99c8ece42c3372baff3eca4399164e946b903da5e669b0b3439312ce2e275964a487519fe6a4b458a8c38a621312bac547295bc4428c568b151cbe5a42ccf10e274f61ccdd4c4cf3312e25d3b2f07167a72b70fe4dcb126f0b9c9296ea8e3a3751f42c3d92d8589525296a96671ed9f6326e9684a84b92a73a599c5266aaeb745649bab4c226e7b94cb59e1924c4dd9c99d2d1354b85cc744bb74ce374b9969ed3b330aacb44aa5a4ccf73126e4dc30a1e52dd4ea8e22e1))
(br 127
(k 8 5 11 0x1131121026f0819cb54869aa1ab25889ed3ab309d2162749b9eca199c45364c5152c57ee12563b8648874a54b3d0bf17eb35292b073add1d36bd448659ccb30658ee7b85c442243f8deb35e89789f94c9d4b0d12f44d361dc5285eaccb3271921fc775ea6e6626c26d7f310bf318cb39a94528773face17254e84b916bf12b92a6c658ad9973d8c845cf69b2b626c529dccebf27a55b2e4a25c939975b869cc1dc5e93a9b9289786c4d62e9)
(k 7 5 11 0x4d85b9f5132b037a4626d50d50d22e47b1ea25662e4d5958989cc42acdaf0b26226ccb519513993d4fcb38d850acc48cc5aa2fc7d10b958969a427cfa6139ca46589f8aec9cfb134f8bf0fb1348b5495933658529de26ab8a9252dc1c4e7272a33f019ce6bd93cc49b89b3e8bf07b529f41ed961aeb79bcf4e64cc4d8b7529f5571513d51a3647c9e87d8acdc509378ab5c95a6f3139c2d12e9))))))))))

end OMA.CellHier473285ee

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H3_R9.H4 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 noRed noBlue
  have hn : ¬ OMA.CellHier473285ee.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier473285ee.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier473285ee.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier473285ee.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit10
    · dsimp only at hq2
      subst hq2
      exact lit11
  · intro x hx hbx
    rcases OMA.CellHier473285ee.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier473285ee.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8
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
      exact lit7
    · dsimp only at hq7
      subst hq7
      exact lit8
    · dsimp only at hq8
      subst hq8
      exact lit9
