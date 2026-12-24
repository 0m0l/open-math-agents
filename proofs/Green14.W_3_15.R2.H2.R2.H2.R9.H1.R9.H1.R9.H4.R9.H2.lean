import OMAReductions.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9

/-! Lane-parallel branching certificate for a deep `Green14.W(3,15)` cell-cube leaf.
The checker framework is adapted from the merged `Green14` lane-parallel certificate by
Michael Siebert; the branching certificate and bridge for this reduction leaf are generated
from a complete finite propagation tree. -/

namespace OMA.CellHier97ab3b6d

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


def rootR : Nat := 0x200000900000000000000000000000000
def rootB : Nat := 0x82282c8208000000000000000000000

lemma r_bits : ∀ x : Fin 216, Bit rootR x.val → x.val = 104 ∨ x.val = 129 ∨ x.val = 107 := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 216, Bit rootB x.val → x.val = 102 ∨ x.val = 113 ∨ x.val = 117 ∨ x.val = 105 ∨ x.val = 93 ∨ x.val = 111 ∨ x.val = 123 ∨ x.val = 99 ∨ x.val = 87 ∨ x.val = 103 := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closedCell : ClosedState 216 (rootR, rootB) :=
(br 81
(br 88
(br 114
(br 130
(br 91
(k 8 5 13 0x59ae43ca531d0e20fe79204f6b50e94387f418b520d02a526223f37848879cd4e1e4ee15d0620c265666523e43d1f5c9365a3645c9b33b4c61a850e6419111c49fa3f1b0e21c49a810d92694743d367310e23ed94d9070d1d21fdb2653d8748fe8329271528257233995c1966e7f0f6398734461e164ff29132a4a12194329093f9ce86426371f59a34988d5a4898a0dd226f4d8485b6572329c8d87dc6c74c34e253915256b311110a71a48a174dbe6e7f0e92150226daaefa3891ba44c923749cca4a122843fa0dd337091a0dd30d1099fc6e7a27aa8a84afa7a3563b4923a4de9a4de7b090e9a68a5d366f318f88ea643bad439a1a8d1de3fa0c3291b9e84998a125114e408748e28d0ee572a2a7878b326ea716a2961a711d2833fcee526d)
(k 8 5 14 0x35486d4496a224451aa8c3c4a54a4ac59ca4968a594c4e220db0d0574f31186cb49bb5536296a27f21e4562243cd51154dc465a50c8110d2630f4dc465251d11276a514ae114a50a3ca0a533f8db9c4391a424da425120d99dd0d0250cd988911222d911ee9528a5087ced0220d4b435cc5c47836c351a1fe362949bc544786d23652ef88b0c45c86c7d3b46873ca622117529244bcec32843a249221e76d55ca4c1ad3d51c922b495d1e121070d356a21b45a9c42cd513db563e4ed514461e21c3cb0d1e28496a5223e235f098cb63e4790f59d451a43c49a3ca48c347c6dc24a442a5293186e912961c45df23))
(br 115
(br 148
(k 8 5 11 0x9325a1943862b2d2ea24434814b90925b4344ad41df232cc49a5d0e3f902ad0b3a3c8dbbe46385669d09612c96a25c25b8b726292a6e1e45440d444956a9b21a2de2afb2622de2a565112dc8ab867f1b09fce4b52e8652d5025bcecfe45480d353d1325111b5686b09345a68811027da37392b6a3c8efa65779b4598aecc61e43c1ad66385124f16e6580859ade1215f9fced1108329d31424da43d66b7868ef06b779234c93121b132c9b429d3620493af95f5aa5c426969d95187ace4a8d)
(k 8 5 12 0xe11c2a56acf4479de1c28f43e7b2322605b9dd0e1f2d266989261019f9fc8dc1e8a0a19f9fc4da36899e9014dd4528a19501bfa3e470906a90787cee5a17db69b33f0fe4fe8f418d8d546c6b2362de03471063ee0e20efe8f035b8470d5dab0f91c344fe9e16e215c31b9890107f52cdd1b8b8a14e48dadc4b89d70a3c386030f1c2139a6db56eef918b70b7226a96ac3caf8a78d8405aa86896c34e217498b666e855b9fe7715099918ad45c21ea54551e21c9977c8c4ca2a264b7accb53645c8bcdc8bcc48ba3ca1cfc1962aef8dc4423cefa688f24c6cd3487a088d8b94123448e9aef3582e88522b419fadc91bbe3611ab5246b322e2b2818889fc05237784b564adcfc992222748161c5cfe6d4d85ca14a189713f9c92ed54095fac88ac34388858a944536626d5b9fe7725))
(br 145
(br 112
(k 7 5 11 0x7721c5a9ab3310a5a87b6a88922a852363626c7111542a8451d0e8d9c95c4a51a23480ca6726b03ba5eb65b8b9958aea0c2dcf24ed060243497ab8234b3d06670d4760f0f01667b1d2569ec545ba2b4d6a843d1d310f25ccf42157227543159c83badc25ece6b8dbbc83838a35863ec7dc1c2247146b0e8e21e8d11ac335861c6c3ed0f070711e53a2e8c546ce4ae4f4a12565292b83a35268f)
(k 8 5 11 0x22e7b08786942038a6cb39495d1b8909b3168a25a4b51b3b94c3c214ee4746d4043d9968e1ed26ef09b57e3a3be223bc7788f3beb2657d88f1731f13ba3c6c1e58b2515224c87a658b114b894d241b537332a26b27257e4a22f51279d31f2524a6024cc8b9ae4b0f28e16f5b949022763aef1de43892bbc92d7c3edde4ce4a9321e3a40444b14629f6938ba3d1ac311e1a5170d35116b1f3d88f548fb09496cee9704cc743bce52e9377842a84475431f10d4ad3d111406775942c3c4993d428a210a7710a51a688394bbd6ed5))
(br 139
(k 8 5 13 0x11a1b368f614d9f9b4469ecfeb71159c83dcdcd51373d9fd6f2d25a2369d9b41951b36cb4fe053d2c9b9ca1c44e7213b0746e82202528f71b9b9fc1254a8f70892cec4dadce114a4955226d6f1f09daf94a44d251765a20c9b0ba9ca12285c27b9b9fc52a3daab51aa61880d1d0e4dc8e91522b1d5c93f949019bce4ad8775bc6c4067aa3a9e9f82e6a31d8393f08d9734783c7672e113b418ad12936a1d724dd29809132729d8eb54fe23b4114a284c6d508da8b0d1efb15a2e63a7492d25ab91022e62a5054b1d1439ec05aa1e5452632d888b708d314d630d366d09da188d6182343cad6b67f5b9ee4b0f)
(br 136
(k 7 5 12 0x7f23a1067f8687f3dadc1fc1fe1aa50959fc8d9df47b79319d9b56e0993f947779390ff3327277d1d1ab750cdca1892ad45acdc92a5c931d24dc9bd7e72234a50874ee6e46d066d5aadc9da7ec33f862b0d1f2d1292529b24b2b12d94929295375320e476621a441a6c7752846a5b293dced6e4a422652224f29b26e2628d94cac2248eaea9762ced870f)
(k 8 5 13 0x2e5130ca5cc7c8aa8f1b15157e9231652252a4d46630f1de087be9948d2b656c49ae69f3b9c94d1734f23e36fb1475aaa22a52d17252becfe2a61e10e21ddefb4988fa5a10992c7c1fd0f3f3d8779dc77a0d4ab510e10e285272b14aa3ccddefb05994a4d43c3d6e43c8795136a940ca7f7da4c21a13641c356a6d52ade52d525613ab97d9133ec1fc47a9b477dc6d860da9ccfc8d8933d87b20e6d3fbec1fcf63bc419fcdab52664ce970f5b846bec36889bed1b46b0c7786d87887a956ab7948fb16ab71134e4830d549a5e5a2e49fca46aa1b130b92e85c9aa69499075bc75f6106286368aade6e7f0991154c52d3ca1410aa5ae886c1e62835bc3e76e1))))))
(br 90
(br 119
(k 8 5 13 0x74a742067f050fb2121e4b69bc15020c6a73863621e874444e6b71d09ba0c8c8894d8edd48e89b09b8ea1e3f3f0ee8fc6daab71234860221c43cf6220da8720491b5509141109478b73ed36921c32336c6c47887d6ce943a762a424d511b9ed04236364fc9d46e9a26d0f239290911e1aa6d938d590d1c524a4a067e54c7d24a8f84cf60ae720a21e3a6a8873684851f05444889ab3d0b6919236ac75125154724a524a4b560b1f13d0d68f8289ecae4b1102e95b1f9ad1e0b65d6ac767e5344688d475128f07f958d628a5b0926b4492e818483f1362da1c46536484a59fcd6a50650da9b23e5b43c8d3a444a6a7a284fed50979e8a726f2191bd446909a6901202970c6a791c9425cd629e6353880a2497a0c7636f3)
(br 115
(br 71
(k 8 5 13 0x424e922284cdc4b84d9c32307991a767b0115f14f0f25cd5889671374c6ce8925c4a4e3078492314152a470f24626f3b90bcc3e92e3cd4b110d70780cb45294e424a59b87111a97236a57d81e61e8d98c1446e7655e465ec2ea848dcee8e2367104ecece27f2b93b3a6be2953127b1b09b2893dabc249da520c7478493b27683db6367d54838904a520f090e31b2364a6769b9074e6029d13b9ba0246e0e7d70c541fcae50491a1c5165a4914a236574dcec14a7f2b85783db5524a4949152248aa965b3b084a232dad92d529291d33b8acdebe24652cec829392be74d6e766c909949c4425aa88a470193c349193b838812021c50d749298d91129a38cb6128d4b857e1b3902ba2e7722b0d9c86522e71749b29d09d1ddd2415b28ac6d4b25)
(br 135
(k 8 5 11 0x82835a364b5d10f3d20a928d59ea1a3111320a21daa6dae9050d68120248cd6d59e84dcf48aa4b5f2469ec9e1a790384d6a512393cf602246296829b24645d4ae99292924727868e911752c944ed238093b89b862a9d04e652e99389d24694ce4d57083a53a7f0a544d43439014a4d53fa243a4714064e2029d13ae9355c26b9d894c9cada1a7d6d8e94040b2a5808e18aa7493c34ad88a9f61a888a70e30d74ca5372d)
(br 63
(br 159
(k 8 5 11 0xb727b11136253119ec0445e1257c6d1f63314eb788cb49494e2531ba1a6e46c50c45f645c9ec4663052621a51213b2d25b491f737af85bc149c91ba4a633b1319d86dd7d6e175312dcd954ca6da26c4d9cc80b545b87d4dce31b1013894a4ecba9d70c541c6be2952720afb198988f3416da468ed6e1536d2832d0a59c9b3271053e93b2913996a9c94a4f019dc344e90d4252750c468e9a186d25d16365342ed0c4253aa16d82953b2735852a746d94a5d22222edb0f311968572e9b53725)
(k 8 5 12 0x10528f0d1aa4c61a8921b0707d444a48aea5828a0cdc6cd6d0724e6ccc61a4ecb72936d282e12da709131c4fb292da4ddc3318a88d4351592c6c90893ba61a3a4d9929258391b252e18aa74384ba104fa4e82156e7d838a916e7d094c6d536d0a3cde52e10b73ec1c209254d8a38cb4353cc4da0f386a6c3561a22a9b92b2415cee4690143676a9528872231710d3888098df6b7039369aa45498c348a93186a6c0630d2590d4dd6caf3b44cb482a1a83890a0f0d242384a3154e889d349ea5244d2f052269b85bc4c4dcde53150b794c36122dc8a9124dcdc9b87d27456e530983893d6c4ba0f2925225e829bc561a7113a0e9ac8d5c6cecd713968748694b8a514b154dcb40fc578b929868a58aa7418c46a5c27667296d8974dc264b5f))
(k 6 5 10 0x14584a52db192849dc6d8db949058b894a9cdb92d0c3989d909434e2fb3b88287186ced2535c9c514438ee359b4978489d9dc3ec25aa4dd17828a72524ecec429ae2ae1))))
(br 121
(br 71
(k 8 5 12 0x10170abe1844294263a38bc3ca9c4a4b616cf25711a24a4b189ac919239b842c368e10b0d08586cb6be202309fc9996d024449fc740d709868428e33b969019fd1c4465a1647486384cde4a38d7d1a9711a314791096296e1a5383d43ccecb68d0858488d3cc34e226e11a5791c9c9e9237a94b243238ea5b4980a2416ce21c4496464966f2d1c211d6cd7cb73f061a48c7471782a9253092c0536dad83b958978d98cfe28e70a0a18e4621b3b8cc6c232836c880b8492c647e9d12b57d0a3193d1530d21b192422da97011f8632664fc41cf652f51530d24919139afdf54992cb4d6a5097968429f451d0b2d38880a2452e9e1f44468f2daf9fe7623296947a58c27f2461d27f05538a4657afcac7620ca5852c36764664b8521a4264a5128f0118a48d5f9284368f5f9dcb451c4b6774f9195cd707)
(br 143
(k 7 5 12 0x1010e25086da0e52cb49d92d7c1eca54d83da054337050c9d1221646a706d0f23f44896a6e8939896b6d373fadc1255265aa52d8a991852cb44dd233da8632870929ac1cc7e24ad54650e9b0d506d6a8c5368c9ee5a28411a9b928fe3697)
(br 63
(br 159
(k 8 5 12 0x4f47a9375bc049d96e071949b47d95c141ed4236ca194a03170e21b5061f4174da835b8a6a52f512b4a4db050b79ba532d50c242373727a3ecae0a2dc3da4f29036a86573796c446a8d5a584a692693893d2534915b1b34194c1d062a496ade031d06925c3552e25e8240696a9296c51928e86938d7e7626e11b2baf9f4294329b636835bc344354b3592b16e88cdc9d508528da1b4f3370da14a6d6aa5d3613a39909748e9349092e9b449c9e24e4f2ea950725)
(k 8 5 12 0x2e9258392541e5b4b0d6194791472595b2bc6d1251cb752a0c1e4e19686527b1b1e488a5a1ea4b8dd351227425c6c274e29b11b3549d25a0d4b3714251c86b6c6a8f550a242e93a1ac6a86d278d52edb42e9965aa54188ea76448928652ec6c404d98ca7506a514a4ed0e2824ec962f07a592d25b2b222969050e640c2462c4542892321ee3638420d69a3c665a4e64aa59bd3c20d1228f0d8392b12b83adc0a3051f66ea10a94b8d983c96122dc20d1b25125ad825a5e5653438d6cf618a7b32cdc9b9379289bc668e2eb544192b19539528b719215e4215c6938cee8e3a4388772b24a15e569b1ee6e4446489595c6938d1e0f0d9689091923ad923a326435b9d8e91c41d2831f9ac74cf440b664aa5050cb4d941c1d3b5f))
(k 6 5 9 0x12d22420c8936b55273848691dad8364e27b2242d9474ee466d2b91d14a51e46491aa7d70a1c16d1a1f50a0ae851f446a6cda12d88a1225a571a6469b4490eb7))))
(br 116
(br 109
(k 7 5 11 0x8911216f3345ccb372742256ed50a741947448fb292be3550d2bf2d3193d11b2d044d3612d52762e1c48da26531f11ab08709ed3a1c483234429067711a3848d99a5e5b0f01c673154e892cfc8d94e8921b4d03bc96be8798e224556107da6c2441cb49ea5a4f4a9a5c6c3561220c879de2a92a762e455610d5189f45769620cfb1b20ea686d3ecb4328719ca76527f)
(br 91
(k 8 5 13 0x125253050fe7d07d6a91f828499492970d743f89b3b91126e5ae8b05398890f67d6acf4444225ab693f882b86ba20a44692d53e836a1c8911245868c429d0e21a9b5a51a0e638a6c2b9ed123544c4da830fa70a664690544cac1c4fa4690d10e1c62a18ca4da1cc6d10d18a9c349c5129b1121c22f189ee1e4a48b87b44b5426cfa4691221d693687d3dc163e354389aa8926e4161a20daa6d10e435122843ec360a70cac3688d2a9ecff2d26628f05266a3c8e8a868896a90508d449ecfe15736a3291d144ac9b3e93744b563f09)
(k 8 5 11 0xda30c548acb49688386864986333f06a9fd9214f0d8c87707fa39b45168e09a896ab265b112864dc8ad7cfe0319b9fe8e0da7f6488307f3690d4965a4348f46d7c22a2b199fc144252e8c89d13ae18790913641b5451e7606a95e7f058c9c2772788d43420cda32925aca748790d275372d21e16d1e4b50d2921f509ada3d3647c479f63305256275364147d13aa54788aa748a93342cb61ee143c8c355360e2224b264c3c0d6896a83e8d68947cec6a87d2251e9b9689383920a3ea95c28f8d88ca3c1b65a4793b20c418fe6d6a88a9aa6d4ea6d0e16c1ad3a26f2d88c3c233112b92d87a3e13aa51ab113b93c285aa5291b25ad5889fcf717)))
(br 122
(k 8 5 12 0x10711d6ca530523e25a9b46cc625b258290f7089b0e68d25a23d370515270c1d0f231924793724607b2735847cdcff1b52896c144fe53074393746c3fa36e13dc5c3dae69b870d6482c9646246735385268705384a721a474e10899ec14ae53cb61e1c47dc5c87886a1e7e7b0e62949bcfe36e10e23654a164852527144c14fe1dc8da2426e124b63a7b14d398e28d894cb51b5292926f0946c2365a1662e7f3dc163eb71293d857838a2cec53c5c1ed36a1ca64a22b1b24a4967e4b48dcfe9a46cc615296c6dc31d08d3d902136a2c953a4f45a4ba8487b9ed2e371723650c50a0e0e4b41768625e5a5047b4ec1c4ec96be4b44e9744b49d839158dd843e8bb4d040d7cbb259fca4fe18c11b0992c8c9288d4f5022de6e4253b170fa4b54a1c5251fd3a4351d21a712361c60f4d44ca63edb)
(k 6 5 10 0x12336c91a1c41c4ecf65d12d6aa962e0e339094c1e3a9d6d88511952b556e7f1aa8b86a9ee523549d8ec3c9692d528a523a83c8d0e8f))))))
(br 108
(k 8 5 13 0x11911a8f10a7f8391959b9c77a324664a4444ee33070710ca7f4bc95ce07f25e4af32320e30d35b9d66ad0b93e5ce16eef2668f8b946ddf238e8e712e7783eccb3773cfc7d93b0fa0fa419fcef4291f4d73c6e2aa507d09b8f9252167eb77c853adc4e96e2a52e2dd1b1f0ceef91894a3c294ff1b7dbd420d6e1ad1f3d94920d660feb3106b74288d9f51f12e41a3e0fef38e8831067f3ed3c4189b8fc8d4a13311222970f5539098fc8c898f54dd1ea51f21c4ae2950d4383895cf61cc20e36a51ecfe1094d895bce52f92924da943f913435d27b8fadd1b05)
(br 106
(k 7 5 12 0xb314a8f13749492c763e97137a6a4a17490a9455d066d24b1f86b245290d3691e4f435cb61e3cd2ee90499948f9d894995b69185bcec1ad4b1716f2387818d2e792568564bd44351d44a121b68b9fc87ade5a23a96a24295067f70bec899124240973786a25061dc329f62366d86a0d92052a5e770d25b1307f8693d6da0e1e47b9c3c9f6798872428fa14738889dc43c75f6890fb99a0d6eef)
(k 8 5 12 0xef0fae923d291d2112419dee770c6c25e3e4788d9866577c7496887c8c4bc45d246c4b23c5991e1448f41a468d09b3fa5c3692ba286d0da494ae5a06dbed1e36515258fb25e6283151158ca6c48cae46474c9cff3f0ca1c487838a3d648aa7643d067221e232d11a515159f91f1b73c345290d21aa54792d43414e849b65a0baa51b61a7f6488ebecf377b148da460fe7108f31c7438c8db60c38a9943b8630fec338cb54a474418794294ae18783861a2947d23e5307044995871b7d818ce297106434fe46c8dcb496c34e2a507f8da15921b66523c448e71f0b22ccca2ce3ec911e2366564874cb51b43dc33b10f9289996c7446c32a94fb3f8599ce1e47c5c1651f3eec216e9996ca492870cb61a4791b77c8d1af5)))))
(br 106
(br 73
(br 95
(br 126
(k 6 5 8 0x953e43c52e7ca641b5cb051127c92b24e889f35d319373960ab723a224489397cc7cd61ac4166e869512263ac50895169a12a4492ea18ec7e56f3)
(br 114
(k 7 5 10 0x4663b3b13b8893f2dc8ca7f3b91c04229ce2e60a143332724260b3f5b80fb5731c8c50a7b058cc5411a8b898466268b2326bab82e53b8abec0da694a8328fa5b48adc8493a8d0ee2cc667f29036ade5249494a75193590520b19142426a22e633230f21f4e60798ea0a9536ade571f)
(k 8 5 12 0x9083cce63a424368a13cce45089d368f36d036c04d69191b1441522256028fadc2ea4e4688d359192327d8a9194c9090772e8fa554dab722222e128d0adc96128c880c264e6b94836d0c46cfc3b88d84d6c9ba331582b9c8f91f2da9bc36a221a55e3b3b2728683cc76026b2123e5054acad8a26f3b202a588d276826b2121731f4b8bf2b8cbcc45844a2c6b998a50d6e72764ed3d82b14224b713ac18ec0440461c4d1613b137c94d39c6198989d7e1329938465e7011199d93b3191979891226891fc909f60ac50952458a12d6292d9dc4d123a49d22cfe1167f2420be8b20b3b89b15193eca66e09ea0ac595bce3ef1)))
(br 143
(br 145
(k 8 5 13 0x84b05192a41828d728c11d3190b9328f536aa47e9705c99e0a03cb043c4826dada5418295469f47eb7097618a16082fb0cacb06a20e9bbd44968e98aaa219d51252e52fc156e1e27720a5f629552e45ca5dde7b21254882a34324bea96184bbbc779e6a95c84b9f49d0f2a9079d352a4ba35826b0ad436a25498a234ce3d450b956e0dac308d265d264aa4285d223aa172adcbe284234f1609f472942b70ad318ce5b8798a133b04285cab71793415246b958607d50b956e5fa48a54243c6a2a91861d27ab0d525f10a609097490905f50c75cab74a8a916e252a94bb95724fca12e494a0ab720a508f6525726705b548e55ca5ddf2b)
(br 75
(k 7 5 9 0xa9368adcad8a1a45f0c27b07d426f26b60bc41ac1f4d65f8e92d1528cca42332b2fc1572e5282304f60fa5f1ee56749191fa1ed2b8cc740be8cbf5730572b0c484a99689fc14792a5720205fa4d8ccac3ba947ca3582f3)
(br 155
(k 7 5 11 0x16e113789fe8e2641fc96adde329022522675baa62342e65a849fe8f050c95c8a1234908a16291a5f60bceb67b0c146952304a63045095a3d652a94388d19278aa46291a3148d7988d0fb4178b04bedb)
(k 8 5 13 0x94a0a43d6c20afd5c850c644a9730560860c750ef30f5648f50a950cccbedb14a12b54d358a5c8f514319256a0bc5823d456bccac8c18ccac4ac2dd2a7b1473da842a454a55e65b60bc4368f20f72d5b8a578b263a3245bbc472d34729e23c592a50add645bc7456eb2db18b5d2342a5b65b78b06524b4969cab912b28a84b94f656d345b93d338329eca172c54848c5448b71b444b146296e95113448b75c951282b94a8bcf2565252529512a27af50c4ba5f50834d65091cb4d46b060b5f01954aa9648b772843b05e20954954ac93a4e50d615aa91834707fa3adeb6f1948e504aaddcb4d0b77285bb967e6d0f15ba24142b772c544a94244d1a494899ec3b91d5bd6de2142b77ab060a21c96c1509142f53f44698a2347ea2643d1d82213292525b5bbc5f34b))))
(br 119
(br 98
(k 6 5 8 0xc6fb143110ca4851d3c9212cc14224f31e7375081fe6f117daa45b9374ae4211a6d0ce5ba24b20f2449660af112e2853a3c8979583492e93d84798281952e2849795888ca5f72d142789e55323)
(k 8 5 13 0x2952311b0106d888fb7287728f6f24648cb721788222895091d7daa6c2246ad0da56854a7e475ca497d99413aa5728394be8954a3422cf611a8954a84b3290da52937548f223c4ec8410e5d1374597d525950c542671d7d923728971199ea5b1127e9187b739234bb96522830503fe3dcb291ca20ae59f88eb95868710e22c3f9ee0a790f2115ca2b6c22735f42a5e2ab91119691629afb1128b788e727f1d728fb222891117d9b436b96c22b64ddf66711a23432a236f448fb36aa448d72e52c891bec78878ca478d0cf63c4857da56024b4a91115c9e44593f3bb9c3c8653b85d73921504545fa55c878ebed724753f50d847383f4f296c44224f3055ca162ab7))
(br 71
(k 7 5 9 0x2340b28d94bc41cb01232464b32946a941955a3cc849097986d4b456c2646f154b142a51208b153cae4206322048c9f6462a5ce4544a8e4a909582b14f21843e4c29d5090d2528c86982d2c18c92c142fa4b29788949a55773c251ac1)
(br 63
(k 8 5 11 0x15a6488d89b0c3957212573b9473ade7f01090892a43053ce6ef13d827e9754bd444d2182bc4809199bab6f332b14165424243498b1356889bc54a39484b6d2e39d371ea51de279a945b8c389be6de1dc6d9949721a1b4a162bcc4bb9c888e71cf41868f519612fb0b72e4f61f4849351910eb97db967f29025e5b1174882b85fa28461a769715214a294fb1d2264267f296193b4fc3c89fa5c8e875cbedca1299b9b454addcf15)
(k 7 5 12 0x548fa2e50ae50fa428ec1fa8cb94fa1f5824b1ea8c8a4cb5198acac8484758af5adb6c8c85bbf5c212e3049d2cc75ea305ca256c179a844244ee1a2750595a32e59489dc8d05034a56524ae9ae55b882b949588986bcd8221af362a3456e3a4ecafa6f5b4ac3ba5e52202f53cdfac9082a14e11c2fd5c8a51b644519629f4888f562a8472a35824251521207732c35862346d2e5c22345c9953972ca552fb))))))
(br 98
(br 91
(br 120
(k 8 5 13 0x12d1472976136aca891fa47c84a267b96b044d82365a89046cb5127b3fd3445a3e8484190afd11a214c73d11a17f4b9bd36322344f66e6311b4d23f1792be441847e5b094a8f93d44dd2d8fc251a488f506da49494ec8d7aa132d44c141750622c2e9a54a564969a43487f0a2349ee5a6d4a88fa6ef90671a6964f61e2734b0b71f3d8ef2974d39b04212f92c8830fe4f349b51a047e366d9ca95221a427b376097453487a45f65152d8f877a3447cca46bd47713796a9a319a6de43cc19d9b513290279ee8e9986d0839eb061e10a529dc5965a1835dab9ecad84a5835daba6e3f23)
(k 7 5 10 0x36884c151a57049e7a57b6c3c2852a42484c151b1f083284524879b6469114220e1e892b89ca449688b97e6ea18fbd44e51a285ea5747dd36524942b2fba3cb4509125988831cb41ee8e9ea242443b889244f62fa3850913598fca60aef1455088311f649f643d0689042a24ff177a83da246312a1f6791f6a11f74d44c740f64ac7cf20ee2ed1c3d85d50c7c1de8f1144c15defd))
(br 61
(k 8 5 13 0x1360cb1726df64b9fc9b84944a46ef044e8f2912f23778c91047cc24a53f909122a528af31098294528c8e3ead0f308d799ea571f62b2a114af510d82bccae5f9f95b28e9f964133390f59c8f596d2c7735a5c41646f3779391fa027a34bf0996d1c16e5aa514af50f912af11de25b5b2f833dcc964147ca54baa1ac8acbc54af314223b2982846c6446c15097cb6c56cb6414951e27abbd42184651f4424b72d09182bbc7c932f54bc8e3ec1)
(br 109
(k 6 5 12 0x84aa42f850a642fa363ec112312e990c90be653f865069329fd06a554bd425c275292ba0c990832b9331119b95cbe4142133320a5792c8c9bc651e0fb3d8793d0fb1923216e0a678fa3582f9)
(br 121
(k 8 5 12 0x2fc1174996b24959e2f92244e5927c95247c8f97c106f58da568fafc82a3220c97471de1f44dcae831dc968838c933809ad7f2360a649686b47cbe12b3ca3c3c97df23bc9d2028fa325cc962132d4653a22e6f47266405195b480a74e615d06425192028cd34d72360a344783fcb41b52d3fc359205f8ca348ea324dcb623a476028691b8c8fcd62da8cbe4fa4051f3bafd822753928a2469609f4b4189ccb44e93cff250bf94a5a14f41afc5494b279fe4b1b016d1745be91706d349fc45869468a941d1e9a07a6907f9b9952b96c64ae87f122779687792c7de2a5)
(k 8 5 15 0x3ec8ce10792f8649fdf2195828d03fb245fb05ea17e770c1278895fa6d1f78a9422cd225d1d12ec911226c8ea2d9223632ca52ea50d6448ef1371f3b8994bc8dea0968fa5c88bbdfa11764a2442aa4968730f28c9acbe8d0f90ce893e87dcb48b46cee25a1acef23125338ee47832d6cff1703bcfa891128d28a9294469a684b1a6ba1a4899de651de9196ca6964650107d90cdcf925b2311219c894788093cff174da95e2c3)))))
(br 78
(br 95
(br 121
(k 7 5 10 0x4d0fa1063f92cda3d52510a44aa30135a6c4190a2147c9f5363fc6430c1ae2e4b529f23e441956321134147c8ba3e46e7ec97ea640ae77808b31ae4a4248d9398b91d45e66294f98f8f2f14d826e4b7b48c4db042ccf93f92526eb34dc044d91b9bc7e32810c20b3398092522e55e475f8484e602a50be17eaf238c89cd44a6933192daf92329492d99c258245d193d4449011131fa2b25fa8d)
(k 8 5 13 0x1172027c81cc9badc74f94086b0d71921440912405251019cc5e66226529b52bc491919212429fe2e2248cced1d0d7174a41ac898ba527f528368fc35cec464d6afccc36abf1f2722b6929ae3e1376d3f491c245b54b1999c5c449195289191ca51ae52663b8226029b359150668ac749187d7893f48c2a93f3fc9c9b8086b26cc98aceca23ec9b4cc599366b101449518a9fe2e0d61dc6b9dc0519112465ca19c4ed12409ac5bd0219d121b4b25780a6c4489b8a8ae2151512744c04a27f52919080a94fef14c8294b3191f68bc24a8a324c848c6d1e4ac965cb199d8fb24a4f52591a9a6b13635a462f0106b9d8464d73b1f87307e6d183492599226c999cc20e7626c83929b455e765451945e4a6b91ca51ae7))
(br 97
(k 7 5 10 0x3bc7f136424fe87091bbc7f3dca4206463ed1911f3dc8cf2e51fa48dde3bc7eb6c1e719246ef948f53bcdb1de465fa5f8f9ed4205f94d641b46b91c242f88f13647c0646ef1e2848b697c33a6e32f346b0440413ca29b648592469487f78a24af8f19481134180ce43fca62e1e2858ca3d1aa5)
(br 96
(k 8 5 14 0x10f14a284529dc9e3f47ec4cbf1f1e22863ef514224a5099c50d45362b29bcf6322961e47dea23451136406b329101468f12349b269ac24a8d286b31f035bc6524c9dddf2309b266a3c651e8791d102fd7a82e9ec47c7b8c933204fafd2128d1029b1494091f28536f58ba1c7e94a4251a4748d8781650ea11324b62e8d8f84195c4550e46a3c46a030f087508a146c7df2db0fd5a88d4dc939fa80ad4be204f92b2fd07ea1cbeb526e7e86dcdd0ea1033cde4e8d8f8fd090a1d6b0111a21c91d1d061373dd1c8da684387b5091a4cd07477ec65def321226440c3c7988f849563246494c948f1e6448832261e0aa8947c04a3894c951f0946803d9047359a5ca4a694d8c959949191128d15b35a6444879d3cd63ccee7b91c05dee7)
(br 90
(br 61
(k 8 5 12 0x1b479bf420dd31906d0dae98c9fa7709b4487e985063ec44a125526cee57109af91d79909167191e6fd1f691b84ae5f05f4687d1dc3bc8dc2202fd10191b848091d7e87745480c8dc3612b870a947890170c8c7735c3c3c836a4a794d8f30ab1d448a50e98bb841d925368a170b9e2a28484a02424aa57cd62fa26527f159a191d7894b0ff5b24aa51424d8be2e8891f5020be8952b94849096d91552ba62e1668d1d250c66461fc3fba417eb247603190559c93f404b69bbf5e71f)
(br 67
(k 8 5 11 0x11d46436e2e4ad258ec241cb178c8819289b212f31cf3b2764d93e3b01064ba62e3a5e71f08d096e130ca47788ed0c73d060245c80a82526571d7e95511f36a6c6d8be7f8487ea13170be3ee2677c7450c6dd7cff290e9848817ec7e9a50cef02dc7de6fd1e67789b728799371f1df017ec7451cdaa190259db7099fa241dd124644ce32831dd020f38c9df010f38cb84c2a50fe1b5361126d06d96a6e2e0ad369fdce3a48494a44d1740b9dc21136126ddf15)
(k 8 5 12 0x106104bab322480892976124251249492c04156762bc64494e6494d6404b70991a3c70a520c2832249d9378d8fe8e23e80a25922bf6d3c44fd399ec048fa664ccf28bc64958834ae7f099197c8484b53492a0224a22557809ae1e2532584c8d1ee710944b6c3bd09405123862a285b60d6b3202897981fe2e891c31536cee8109cc9c4e64f17808573685b3e89b1373b384779c3153b8649b4405129b3f84a4da7f0893bba5b61332d9b43a4ef202891f9ac4091914ba7c0440c9444a32748819292cd67f27e224fe1067d2463beae6b1f97de6a5)))
(k 7 5 12 0x8e91d929ec43be447df27f10f7a90f08d0b76b8f97c2f9099b82e9e602286527f7885f11a508be5743c46c7c27b3b3592d2527acf63e47e32284774dbc64620c9b89ba05431f04195c3dca4fe0be7f4ac3f541ad846d0452c96be5b12d4053d4dc8c7e8acd0637378fbc5e61ec44b848d232203193bc3dceb3)))))
(br 128
(br 63
(br 90
(k 8 5 13 0x1e536e503dace1252c8a89b3f4f73709b3c82e4bf3f7da1dc20794d89cbf5127b1364f4a55c8fd44a1dcb1708ec6d4a295ca454879dc84a0dc2b71ca2351e26e224252e22444a6ce5528e126c4cd378bc262a4a4469c24750e8b1121b50e9b23a47511448369e5367b2b24951d0ee475376d49d933b9fb9c2091908d965065d4dc9bd2e8e46592136c90ca0bb41599e477a250e0b31b276792964fc35d2c8ccdcf20be5942acc7ea24f612e8f23645a243d9123590ab34086d0828d26f3f20486b242f85f8d90d45a254af3)
(k 8 5 14 0x7a9f6891e6bf276296798ba4e2769710f3f7d9deb90e14b8f35fa644dc4de8299296b379b24938ca27277a88a8c74f315d1622494bed370ee4dde61a4974dd3e3625c475922169a4ba641adce5b41b69ac38da957e1174a52a8923a2250aa55b90929a849044756e1ec3dc6e2e1ec3bd444e69a476f31b10e8b79a9566f121245d0242439e9a795b89739c3dca44668e276e70899ec5d0245d6e4a42253d8b9e494a5c10994a2f5b9fb9cf737087ced06b303ecf62e4a48b9e5f64ed2e0f6449747da05ce875c8971cf3f0512152e874c8949a4b3036d362ebf0898893373820cd2b711b9bafe2e8522629abf8bc7d4ae5))
(br 68
(br 91
(k 7 5 10 0x384e71c273ccc2d6462343bad511738e13d4be571f626e4689e7622d6a28a2eca51702bca6b61948bc4c1e5665d99c75e2bf1299b88d535379189ea9b232471da39231e23ed0f1d99bbc709e236e461b6c127af19490d3ece11eb3b13d7ac8c789c23c593292b8f10f2871927090d948f11e2c99da2c70bec78860a52f143b6e670f091a3448d36b5778c97a8fd22e94c747e8bf8ed15e31f)
(br 90
(k 7 5 12 0x294c98e8c17e85f3d847a348fbf44e5fb3772c5c9d81651e63458fb22e125288f1ed367791743c9489c9b61a3067b3b46b9c2957e4791b21252c744783597d4a46d1b3d9382fcf51d7787d27247d1d9f9ec8e9392aa05faf303c8da8f9d93347420612f1a184e62ee50a7cce3a8fbcdfa4748ebcdde87)
(k 8 5 12 0x46d1477c749109999c869551ae503ecf4492885d21cf239c1e6ba2167b2377843887878fb72c5cf37eae414a512768d738f37e87ebc5230accddfaf38f821dca8d0f18bbf61eb3045ec23cb263a45c8eb24a54d8a6c8d1724648e2e11a6b246630c3536462362f5152a6dca394648c94cbcdfabf1de1952e48c4d9df29788368ef3ebc46d8a6bbd86654c88fd4447de287bf48f88321ef1948830ba7927af11de46ef3d9113bc94b9c7788f9b48ebf5b63bc8ebf4baf14384ee4617f23b6a1a17f1b0fb5123eefa6ce436e2e43c87a3ca6d2c87bc487bbe460b71b24f1705b2ac8de73d10e3bcb630c87b9eb23bc47ceca6a7a3bdf65fa38f113b9bc9c87bbe47290bf4dc451ac1)))
(br 70
(k 7 5 9 0x1e68b0b28f9290ef2cc8e9ae5123545cabf1de4248497ca5798792b89b64ad4a5917213272469db95ce282abbce3e2767b87acc94887c8d3b738ef79848d3b277275fb9c8fbcd663bd1f079212398c8f111f9cc654af322642632e710978909739191098cb9d7e3ce3e1e7392672577c8e9ac1)
(k 8 5 12 0x175f6912469512a45c708e12dc8c64966fd5c8479dee707096d1f231e6b35aa042d52916b4b19221633232522a31b79a5e3e1673d3f43c9235ab861e0a29706d9c9e5211e6106f39187389591bce722541ea4652c1779ec428c18e85fa3ef116a4792e3057ef3318f317ef510a2d5e655938c10b23cd0ab50f34b9925ac7c0c6e521a699d81b62e4346d9db9502bf4d89728ea5ca44194799b9c24733a6897242e79ebcc1e7234b92990ae44a5e2c311d0b92167b2179ad5de16cb322a2ce7ab570a943bcda648c95c81e6332325c7e91973c3d663ec47e3a792769e96678bcc3bd4ae714d8c90d8789cbd47a9b4ada9e0f23f7acf43c431994fa1f47b14a7736d35df2360836c642c8459664ee710a0aeb3368ac921a7c764e10b4d23a6d8cbc48b8c979bf57e99))))
(br 68
(br 143
(br 91
(k 8 5 15 0x3f4ba4b5231fa8d9b7372f99222e91aa51af527e15c3c8bcf64b5232f93f0573f93f2f9ee6e21f5f899092132354ba42d69a11b4d7a8a194857d0f7ea84b58e8176b236b041eb2d25a5d236821ea5d236ea10a6323a48a85fa7b0e6247593393725a6e0aef28a24739212a2ca4da17546d148b917a2cdc514414be6774c8c5850533ade51ca3ca523779473e4ff4b113123052265260a5f338ff6b12250505268318fc94d74a0c152a4dd0548dde9b28e3d55282c6e5a5e452523053e45162f397e9291eac1122f92a27aa83239e8a11e45f08b99cca950f21e52a77a6c608ce4b4f219c793f852ab654e962f89867324649e52a16a416b75f15b82c8cbe48c28305ad99c9c92a79779ee3af1)
(br 109
(k 6 5 8 0x48cf52e44dd2911b51829092533d1531d78b0446a5211a5fa282fce61a24f0d272549059397c548a949cbf377488d20b1b425e2b5)
(br 145
(k 7 5 12 0x2ba6d29a17f7ba48e516640bc472afd424d07b25d823957e7ca5430c974143da8482bcc3c93d7992d47582f126861afc4163a78b052b512ae3d8bf43c9a1830f4a8849e6272959edcab52f860bc42ccf60b69717d86e5a8a342cc72b0d0f1f83d656c32f85a9dc6197d4aa9096bd582103055a80bb2d7ad641f5427720ab93d88d12946aa40fa7b509dd86ef)
(k 8 5 13 0xe908d52b9496bd428452aa5ea03bcb6a2bf43dcb1d2a24f446a9b59778ef72c14f90ee44cf556d0e152234a9adb0cd6166a112d78d44789745983eb95822956a8d292599722d42932d60bc68e3d49cbc502fd3d8fd17ee518227bd42957e325ea2945fb25e23c5424d1823c57e2fdf2954dc5c1de5d25e5a4dc8d8691d24f29017542efac825eb6ef94cb43686d4de8e235035182874d447aa855228a14d3fcb4f63bd49409930508117ebf0d5a8b321c234d260d1c5fb249b89b5fa9446d662526960cf429536548be102c14ac75e22d45ca645c89cd656a7b0f9132b33060a5f8a4a5c7cae68e4b2925c88751d422ccb97c9745097223af16082ad256a8109a3e6b2869452642d9f3599cb25faf3))))
(br 119
(k 8 5 14 0x79292358833bb048ea361dd4d5291d438a0a0b3d1293e8d61a4509f4ee7b22299a1d82e7081368a98e86d4770a30499a8e2a622873c887c741f622c150b0c2bf4916b2d828a4ddd1b06326c7baf8db2d8881b5ce650fa2ea8652272b9152652929c90eb50ee5aa576126e3a1dc3bb06464a5431b420c9b9fa1c458f6439491b54527cdc39e5222c3045d239ed2d2534b23afb95a461ec8717c286923693e6e2fa3845983290c14dc8c7d85aa7b4d4593d4dc7666b7)
(k 8 5 12 0x1724a54a2847f3d8a912e50a6c54b04b945d0e4b4a503598d4a9b10f43aa586e516652884a3717106db27636a6c368fa968319f5161fc3d90d9fd1e12b75a9090a12ac3c8688d9dd0d5aa94968da18684cb6228754ba421d4245cfe086c3d067b21d720da42a5c2eaa58625b0f1064ac45c48be67f3750845ccd0d2a32b87bf56ee105b9fd524745fa767f7d85aa9494a76b738412d0a4fc2965b3b4256a7f86821e124256e7f11d267095b8e552afe922dc3fbec5f8b754c350616699adc2949b5aa3c4088b3056ebf10a848855297e22c94ba42dca98dcec3d8691ed6f095a8b7419fe6e0872d54aa90aed050aa5864a2e66b72ae99afc45a365f91b2728da141eebf0910e1854aa95a9fe26e7)))
(br 109
(k 6 5 9 0x2122ddd2a90fa4e43c8793b9093ed249a09b9ccec84ca61a27eae94a9b928294d32511b529dc2426952a0c5288b1cf09439f5d2b5)
(br 115
(k 7 5 11 0x4dcde72a50f61066952adc0ecda22c7d8a13ee8e1dc832b69bcfe36855baa43d80ecd2a54d9250ba36836c94f69b0f63246d24aa54da2e7e26c348695ba1447992348368d33b4da941a54a8b0458da9da6d0e26e1b64a9b3d9e65a2941a46d4daa40a554d053942adc1f66e89b84445c25054d52bbe362dc1450e3d9295bcdc4396e3261a45c8b28e42adc569ee6e4d1379683eade531315a94c9612b5)
(k 8 5 12 0x28432536b50ad25e4a2e94a21572e5042c249d93626e5a26e4b84a1c9ea956a14a21e5a136872967ab5708fb2947b0813ca1c5c81e9728552afdcb1721e4b82050e79778811470ef82c466e25b0520482c450e790874b8e11f68705fcf62f3740ae48ca2621572445294ba95ca0ad88a2c21cf22228777bec3a4da222e552a5cc954b0c43c832a445906b5236a1434508a98da15fa1ec0ef2d3ca2c45aa5d242422c84becf2870fb32a041b57e45d068517245c8b9a506a511646d0642441a15f6a903dc75f68f896b840fb6d8b9c3391c2a942a85cab7))))))))
(br 82
(br 78
(br 121
(br 95
(k 8 5 12 0x1134d1262728926295a665a47df31d0f529b0d0cf1f9c87cc76a28d074a364a30dea0d689324234ce61ccc80a4b1f07ea8ca61a1e3290febece445d1f9cd7c4491f7a92980cb63a12b9691f78c75f29b11a1f486ca486ce63a04f8ea35f247c4c47f8bb0c6188dd35130d1861859211f4ac4f9c9c5f32578b1480a5a276f91862464af16284de9a23f4d4693361d7ce78697707e24eaf2314f78c5c24eee2664f8b96c4ce468fa6c0b2ddde333a785460307040ddde25452d80d3eda1cf3324eaf3b1257898a8fcae3b19)
(k 8 5 12 0xb93145363a8d08ba4e7f809665cb9c77848c34435368726e7787b20d0e20cbf194690173b044a63e0dac92248085fafce4449c5862447c9c64a30c4db246494da8c044191229a929127f64b140fe6485b919eeb31f868498650e738a35868f22e2564ad256cd7c6649492ccc9997f9dc05ce1074f1ed667f24a11a5f496720711c96d8223292ce5731f8ebc4474e19191920248e671d7787d26c8ebbe3e036a6c8b2783887f1d234e12d8bc4688d6c901059809c5ce08bba51a5911a4f5de891f9ad1e43444874a247e1299c964da23ce28d2ae0fd3347e4e07e6b1171f8c846e470177c747084065a4ae3b198f9ecbe12744993010819495f3dbd43d9ce2351faf8818cc348c8817a86517c47e7280cb51217c5d6cc743d47b39ce240c94feb5))
(br 115
(k 8 5 12 0x7f6491348dd3250712be7f929252ae597cc745997e13b5fd06722fd3927261c5cb23ed192363ae50b2205e2276619fdca0b95464a7c9fc2d51a2351e77964619de30e4a9b8eb6448dc21c2a9ce68228b3b0b317eb6d06324fc26e82bf91ce5ca2ab275344dd061a2e54311a5a96446887051479c4b2c18e87f07f8bd0c23cef6c9645f8c36ca6c4c8b9428bf4dc34778c94d85fd1f271b29b1367f9d89b1592364e6b1367f8bad64b010fe4663638470ce5660868b3419ca6c1643f9dc657e23664ce492c0438a4a64ba45065a3264a1c48bc95d35f1d2ef0ee26dd22043f90f47d2c80a6e72e15a87721c713bd8315)
(br 124
(k 7 5 9 0x11510f2ba0c43a340d647c8e325fba46284dc3c4b66687418715fbd4183177db6426e2db0c41e973b04f16d871738894c64c2c7c8b9334d87d8fd0c186d93f9314d8711266b8fce49c9b2273174d88bce52722f438fc963af1)
(br 112
(k 6 5 11 0x919ecb3087984e94d9390c274a6e2e06b2f8e9878713f8812e6020be3bba62b1709b1d2184be6b9f9011d31587c8cf6052e52713fbd41fe720fe7b74c55b6b5)
(br 109
(k 7 5 9 0x30a6c4491a8b87194c7c388810e289949fc4548d8789b1361ece2771060ef410f717389fd6ae913613725878f58b8b943c5a887c95929b8e9250c94dc8c32492ae4fe325371d808619fc6195f43d6a9b9491d2fa86a3a28698a6e4ab510f45c3bc963a2651738ae63ef1)
(k 8 5 11 0x1ea0e28f0e29b2331f46dca8d11f468718c91989a36bf0e22247e5f91a1fc87d7c47d1e324e42475f38c949cca49ca2492b6536f107da368d6c84dd01a0a6c80a664ceda44e3b191555b66655499a6f6d8ca3a8d11a406731b728948bf215eb070c51129b2b85f0a6fb1ea6285f94afcff1b1471c912505294c44495f94d35ca4648ca6e3b390bf3890a365290d9a6929adc7494b169647447707194dc95e317125aca2e23e92ad47483d9864a61a6cc507f6191f186c592c5c4ad724491ba1889469172363e18423f23309ecbf07f80a4ac34dc75e2c9))))))
(br 98
(br 120
(br 121
(k 8 5 12 0x12324693c7c12b49ab63f31129348c22a44d8f6a79a426c38d3cd28da89291272ea9f4d0d223cb7072d71f458bf49c5fc5ca6a522fd054a4da7f2531f8dc944ac34a2d1b4791951495d7c469191b5868fa58989a441b043fc6d7e8292b47c988bf9cc6d922626907b9b8a7d6e62246731b1398f8c9041a5747a69a6ba8bacc34234234a21534d34845c6e6e652ee12a6d11a962245663265af8cc348389956e2b2691969e833f9252344ae6e4a60a224691ae9622c40471a3a2f4b06945cdccac34791b1ac3e8714787f19d1227245ce28f21a8931b0c82a521f495a4d825c4a8a930592848d3c4669e7d0fe6da69a57e2b215b0545a44828a4c14a4a2cd32b2524141a4b759609ee3f2d)
(k 8 5 13 0x252acc7d1b20e4c42fd374d29b298d8469fc2fe9b0709154a9223c9b122a9ac8bb8e28994c6c44ab226cafd2e53399688dafc8d0baa36964e63729929334c430c9e1368dbac942445fca69a20c7f92c6c49493d4c49912c35f846c946193cfe8fcb5931707f3488fc95261c4f63bc86c7ca691b4b6464b513770e21c54d449b28d5b84dd25513641a4d9a784d9a6a226c4d8e21ec4d9a6a2c99688690f4b5366945c942fd360db3722f4f12e1b57e17e699286d9ba6cff1b61c1447e4652cbec7c56cc6860691c56e8d20a234d28b1368f87b5689b16ebf15b1f36b064af9))
(k 8 5 14 0x43523237172462fc95c7e520fa86c767217e5704dafc653fc5d238db0c47e524dc4794b3f87f8fca67223e45d1f3fb2636db252ef0869a6ae4349147822e1a7725a3292b1b4388cac3869fd9203f36cb42ec7420c7e23e3a650ce4893b9b81ae5b170ca9c8a59965b1d4793907f8b880d3d1f1fcb43fb0c1fd1796c7636f50653491e449253f83f2331d41c357ef32528d82733f9488d8db0df608f3fa34baa9a1fd06b7829de46d1915d9495d9bc149ba364641acbef511b3fcde0a8f0b60ca7f23e320ca7f82a0de6d913f8d8f625a65096a365305778931262bb3932cdc8ca0a2348c91992ced051398a9966e49491cf51d12e9b47e52db7c85f0d6bf08cd2d1a24494a357e29b1b7a9114648f97e1dc8fafe472905fa388b1ee3f37829942dc6547cd20f65f4184a4ca6924c16d6e0fcd6835fc35e6c1))
(br 108
(br 130
(br 70
(k 7 5 10 0x5251120441a6e479472fc6c40a2ca4a3a47516e70ca2d4be2563e23ae747b044dde62fa3a137799127f789371373fcec79a2446e765d47b0c43819e469ba6c4197cae20c2f88179a24fe1d349061a4a6c8d91340a263eb7)
(k 8 5 12 0x394830895ad04c30fe1368320443ae4f661bcc2cd062d56e24e89172b53fb9c5c91e23cb63cc2b8b745a156a4fcb31cef327e5986b79c9c3dadc738b323de67f418b51e247966116f15a9fc4487f4193f106e50fee72b841c95e2b7a69742f87fa989b3d828247c6de27f7381a4f979c7c3e5e67f5988b49c46d0ae75c84599446e4e44488b952e22cf50e745cdcca7f11e48d1b78a6d8639c3e506174b927f1b739fc2f881a0c7d6e7d1ce9394d112575b92946d3649cb72f94f1871b0c3458c38dbd42e64ae71ce2d64a9b12e1ea893288917525112835b92511283598831756af33f8f30fe8d86544b0c1fde6b50e740b051e4942fb945cbcc5aa523cd72971365c85b5b8b745bc63f1d))
(br 115
(k 8 5 12 0x459a41df112ecf421cca10ec1479de215113fab49f8ef9191b11e1acff3916660d744785b5cab48d89dcc51b42cf6323bc8ba344d9168f0efa695b1b88b940ef999f56a1d27d9f8b71113e860a1ccaef09b4ee325a8ef60a3c408ca2156e5a9fe6e07f9d9de3bd5b410c3288b530c5aced1e15c52d6e1756a20eee7f9f847ad47f77d36371516e1dd6a26cfe116b57789b23492ce43bdcab5478b70f6ef11e2627b77bcc3f8b772d2d721fc7b2469b24a22692d7e7614479ad51e77a2de205732adc5ba628d05d1056a8a8b54d9e63cc92e3c92d367e7f0b950cba8389b92a3c799722af313ccb935bbe371d)
(k 8 5 11 0x4544688d2b8833fb948e845a056a23a8d08b40ad68eef07f23dca0cee506740bd6460fe47b94206f22e6467ac752e57c46d1af57d8651298da340bb25a78196a27f8d88da4b4f4dc75e2c3044459459a4ba09159bc55a23e8d11e1238dc967a1769a4fd4b11b9397652b57a81fd6e5d0bb010a9222ef182b55c88d8dc8c959823bd722e45aa2d1e19c4b9dc1458245ae45c96a8f80c648d8838b8c31318dc5d1e495312b49292b1671ba585d2cd067fa785496e1f53611b392edd457cba8b8fbc63af313610af5468c17d892a564d89b08d226724dade3e16f1f45c75e2f9)))
(br 73
(br 96
(k 7 5 11 0x45d0106d2f93110ef354c7c928ce2d8718ab9c46672798713ce1a3d45cc14439293ebe44ae32f307779aa63e971ea3e8959f5e61dd170b98a9648bc7c4751e82b9c3c65682bcce2bf0f123a1ca3e961530d79814735861259c51e3c5f34b17ef394836dd279c348e951828951c48686982a025f6d8a8833d2e2e94c7448e4b057cbc63e8d)
(k 8 5 14 0xf324b3911a247051179ca462470530c76a2143a59276d9247b0fe49eb72b96c7c4b62e1f67f2262a095c7e721398e9dc9ba3e47e0f2d32bd6521ce74d2c25deb1f1f673a261a11f2a52e0da8f97d1b0d2321b43696488c051a8f728496be496724648ba351f4b232929df0178b0c3841dc95c663af34b85b1e688c75ce16cef20a21c5b272f38e8db22e7c85b6d84b9dde71d1e70da88f94150d0f3af8c92a6971d4584e63a8b9fc8ba4ea19c48392792be43e4389ecb2a03419284c6971d9cb6e5b1f7883883d9c63e16c710b27b70a5c9687f9cb9dcab92324166e809418f9073cd2b23f4323f27188166a2809392735f86a3446a3a252717492988c6408d35d462e8ab9dcabf))
(br 128
(br 63
(br 114
(k 6 5 8 0x236832fc4e51fa691a45c9da5e22c307b5a88326e87add0ae10bf9688720cbf0f64b440c555929b3d9dadd0ae7)
(k 8 5 11 0xb712932bbc8e9175f8bf9491e23646e2ec3192db32bd45f91e12e1a696c306335afc6486b5f974caf317223e2a2644465a8517e88a6c8ea42f386b9c237176484ed1613d9bc5e36f516f2d709254344d9549ca4a3849290f0d4da2c9d88f708ef5045c8b99cb84359c241d933b4293938492a230d4dcb5ce17c4da3c651928e8b786954368e7478833286526a2c3d4724451255e96464973d94b8ec6c648f6325ce3d51d39c8e91d73db51e153110d6e71eccb2d79ad42a34727615e4a9b6186b2722a34b92b0c234add445fa6c5fa6ef561c6e2e24b172dd0d11b20e4a22e4bc95865bc75b647492a6c2664a475255a82896b254da2ca0a728ecb5ce46c4c8a3a3632aa5920c3a388942c6e9b0d24ea88bf36d77998b71751653e3617f1f17f4f96c75e6f1))
(br 68
(k 7 5 11 0x571b6598ef618f587a34439862ddc2fb0ee1948bd263abf0ef22c9dcb48f8a91d08f4fe9a445c25786b9c8d8817790d454436728b20e9c8ef43cb5ce4e447cf42fa670d474476da2fc8e97ccb2d79ad446c41d8623e371708d4796edb7a847c6ce705f97e9af386833afd1f0b74d8bf1b093a3c91c7cbef38ebc4b682dbc44788f78a367223c22b3b4dafe2221eb97092d0f1a6ce486c45cee5)
(k 8 5 12 0x9b78b2425d721cb0f2369ecfd6ae107aad4c98d83d51ab572843c2367e5f5ab84f71711a23c4e4cb297a88f11e8d10243d1e23c815fc45ca23c46ce44ee3a5462f250bf9c8bf48d1706d478ae4a9b78b0c0dac34588d1329b1365cce61a0858cafc99a5a5997f1113345cb947951267170814d90d46ced7f3972864c949692d92c9c72c5c43d115c8e517288cb51ee15a877d2c939deb91def160b9c349396188ba351e60825d7247c644857323151419721751ebf23290b048f840afe9e3053b1672d91847aa49d8bf47e5b19277272ebc63a324c107e9f8bf47aa4265e24686947553513861a20e9fa3c45cb44b8f12f8f5478c928f573188f11d3d51f1b3047e8d0ef4b88b47b9c8f91f2f9ed6af3)))
(br 68
(br 138
(k 8 5 11 0xe21d31145adcdb08db0deafb08dc4586bf0ef3282b906e18d89094419c835bb842ce1e2dce22cd064e498c6e6e43e274186b9c1ed7245c4a60ae92524a51b8e8214af1b88aa48d92a0fb11222679ba6d861dcef16c9cacc888a682c95e76a98da1abf73b947781c513a0c35ce1d30513f9490f74b6c8294d2629ba274186b9d1623e1034b3fb6c0fa7f2a5b6e93bc1c51e3a5052b9413a5522143bafd6e77b9e36b5)
(k 7 5 12 0x272c3968aef51e70d1d2bf29a94a3a4844b6bf498284591d5ca42f37790d29b2929a415924a5e72d0be8b0be4166ea9c6dea4a51b08d2bc148291b6d879c6ea70d74ad410d74d457ee51ca2365cb6c599455ba360a3943d8189ecbfa485fd06360fe3891b492a2bf0ca46adde705968c91721168dad450636b72fc149c846c168af38687c96f3916e5fbcce51276d88b5a846b6d6e2dcb57997e3af1))
(k 8 5 12 0x4e44dc6d86194186858db262e186fb2728db25b6f508db0e22e9192a0b844de72106857092110b3710b3111b42c4c59cc99c9164fe373b86b9c4196623682a142ba36888b982a0d6e46c1b5029b1728da0a07db6cde22852722e60a1a4a988a5d864344dca98bafc8787d9d8694b8348ec549dc4e55d4f676504a94fe36835b97727a82c64bbaa57e8573b9438494b6dea7789b0c9276a9a0c35ce1c28fadc034a6e7f297a834ca5d2db06d03b929a61ae7458a0b847aadc8b9178e8a99487b74b6c47877ba4c906d478db2baa50a1b41847125a3c308d2186ba574db9e36b5)))))))
(br 100
(br 78
(br 126
(k 8 5 12 0x14d0b93f8935f846d2e3f0710a05544a1d6a4963e8aba43d8db5a8bf1f6b5a6c7445ec2449552d60e4fc850f6b58088705f42a4c2aa40683174393b3dad4485014ee964287b3584093643e767b53b0e2ae118a4cd1f928454b2872fdd223b251fc8e93787ab5b6f903d9219dad4fe5052b22e8d5f84b6a3598f88116a8d07f47d8a5a9ee9a0db0d21b331253d9255c94124c46cda8d5fc04968b59b8a6ce446a257f1f9f81ecaa5fc6431525acc7df2f3)
(br 90
(br 61
(k 8 5 12 0x43d0911f629360c29b23ec592c8c534fb6d8a1a251a10f4494447e46614dc7421e614d88fcb48fc640d72930886a4a614561e8fa6e46e90fe21edb94a024fc4da7629c3ca6e471574b8420e968a78ab845385148e4a4962a4a6029b8790d12535d7c7886b44a6c86916929251ad030914392c04144d6424ba40436cddc3153fb9c26e9188994b14be4fc94b9cfe4dc20633418f9093843161a5f27e38501739fc465d236c8cba68b1f968185014d9012b70962cfc9f929739fcac87fafc7e4af3)
(k 7 5 11 0x1ce79a3a39cf32a9b4538e70e70fe7620d0796bccb21018eb9c2abcd127f10644896c244b61286ca42e83f20e4b019fa3e5f0fe0da3b9fde220e4e62ae1115708e13bc3c869124250143525839398a9fdce2327f0fe48e3f2579a042e662928897490112d36a4b0973878a1a8914e1e31d44d0d1a02dc55ce79225361368d23e4ee0ef38c8b91dd3125680c8ca79338789b73c741dc9b73c55c287))
(k 7 5 10 0x4c420526205f214448e3e7b4da548f90e1ce8485d22ca4f621c4763ef921e288f305133c8c858f9ed37251072348fa6e4b0d24a43e4621a6d23e5f799091f31f09120f258b873425f2bf498799fc919e71f0959fd1f7991f91a9cf6c5)))
(br 98
(br 120
(br 61
(k 7 5 9 0x4482ea25ea434434f35798856c96124ddf24248b1099bc949885bcdb4d9bc6c2084acde4a0db4d52e5633799fc122fd828fd1f298c156e2d45a9222b6630579896ce4146534b0912b65b0509b1b8f320a12f0596a554e569e6471f)
(k 8 5 13 0x1071311950b1748c25a6b92a2e1dcda9121a5348ba165a89246136a9cb52a22c45c7c5f4884c69b0511646d232d23e187311c60a4b44dd4e470d11f414ae7cbf512212f32549ca5226c87a2c8690b7523e86c6e62892e90d2760ff3b96c1c41e4a8fcc43f898c1e4a30c1b69a8996c5c92be425a9b8fc8cd2b722e4248b5690d1875f95892c1c9b86d45c1484c5c96a5490a1a1fb0545844dfa3f64f051231796a257e4142b62ef91e63ccda1fb05449253cc98c15f28b2463f5f32b8fa4c18e1e0ad4b4e3298f8b747df220e496be449312570d20f25a59fd1f798224ff2907fa6cc447df2131879ac20f39a599c98c6cbf2509b8f95941c98ce4539b4893fcb62e8d))
(br 121
(k 8 5 13 0x2fc5f8fe30e1b0711b96a1a25b511a5266d11f3686d4a4ba4b41128b3f9378f95ea64944491f8dcb444c34d22466d2241fcbe1acda3889fcb5132909b848b7224fe224849294b5ea52e033f2f9cc47c0e6833fcfcda106a5cb51241d1f252a589f3f2fc351a12321a4935844ca44dd014690186c6cb2d6cae5f29e08e7e464ca436be4a486a534d9b88910d2532ba3d2c667f12d15396ca5ea4647aca60a57d3786c7cf6b50889cc96c34d221a91111869a52647c86834a2e3e42ad451622069459e4855acfcf645d111429f9cc292389a6231b16f2774d4fd395bc351227e2565f943391431932cddf2fd)
(k 8 5 13 0x24c6556cdc2467b8d883ca422f073fc6e3ae11390be8e9cd1b6d89697c4192939c8d1710156d1f9191f2362e851055365a45d1523b3f8d94d9892d2371d9c89cc7c3886d39a3652895b846db67f1399191d08d919238ec6dc246e0a20e48cae5909b9ca26533f13994a0a415296d90712d94ce6471f3d84b50a91c6c839230fe42b0e368681fd871b0cb398ea6422a8f9fcda424252c3a6c7e46434454a5a2cca5f8e9534751f12e7f23b0d83a4d5230cb727e52e025ba644ccec2642162b018dc5dfaf5)))
(br 90
(br 128
(k 8 5 12 0x2e4fefd08fc264b2323e23e8dadeb646e471d1253f67e1534b3f883a7f294ed6e43c4da0e8705b3da3646d12b79180fe81439379fd040bb3f5b894cfd0f1d0fd52e7e41d4584818cfea78da362ef507b2043dcddfa234879119f9ecd60fb43c5c7e87d95cbe204953dadcfee105bcb421e7efd4487ed9459974fe09b8fa242f974429121e53f45a1c3f4ba812b90d2428c91b2374b0baa5a15c32d276a792d8f91f08115cfe5d9fbf4f621a7e96b35cfc83907a786b0837e86d1cd527f9fd2d1af321a22a89b69119384750244488c751a6b708949e24fe8b2512946c343da764853626d112e5120b93db84d72d87892c1c8aa2c8e9724362a2e60f2d21a4551622d27173434ee5b0f22a26c84d9c4d925a59cc384f6b9969118689da5307445258ecfcfee7)
(br 83
(br 143
(k 7 5 9 0x286db20a11b1db291d23b2794c242de0b1b08791a2e4352d46d6e1299bb6e4e45dfaf5096d15193d85746478a32871e23c6cab78292d3c62e11b1991ba4938897e8465b737458fd2425363246683370be1f8f6978d86d4647e9199b92f1b12e25c89a0c365af3)
(br 138
(k 7 5 11 0x6dcdc8b1379d92946c26d0ea991887a6d098b8fd21e92c8c549fb3b0e1919ec09e8b4267e4761eb7a591b26e4b64a7091b7ecfdb6f51fa4351b34856c8d0d20a91c6c2ca2cf6e901449cd2d028b5b90d12586cb45bc6c849253a41a6770db6840cc5c33f3f88b089b8517291234d89b5bc361ee7)
(k 8 5 11 0x25c36d177ebd44389dadc1129b43c8e1ae908b5bb9c47512276b317218d1689ba88716e731ceb9968a591d4b52edb12d88bce9e4dcb70f54bb6c8e92584b9e7e7f1123f4e945c78c8d0e23a890f244a6d6e2631d12d44a2dcf0f1254366e3c51a4749886d9bc34e173898bc4e916ef524ae78d85b8553d9ccb99682fa7270a1c9d9c27b29a3686d1ecfe2348711d4396c7b2fadc26d4344889112590e67f3d8610e23095d1ae9116475c24742ec94424db0d3fb9e7e0f72d137448c4f11257489fd8454cec469129b8691d70b9e1f29)))
(k 8 5 12 0x4ad372831b1024ec8dc756e03f9fc748487b2067f296d836a0494cb50909b8ec6e2ef516e22d0d21ab734870c6d0d0d28b3dba48ea1a3d93707b4dc34709368b9f870ca422c365a2dc23b3114d36cdd2ae18d92545c4d88b36886a6cadcb4f737087949297d894db662534af96f290b736d2e6e1373715b299294d86cfe12e712d27f1b5b90f2de463f49fd0db616f2d16f1b8b8fd1168d9a47ea1a36d167b7489c8e30d27e9493126e1ab77389ccb44dd16db45c3d94d0f70596871415168dadc4768621b058dbc48690d10d3dade0a1372d25ab79193f4b62ee920a15345d7e1a17d270714d93745ade5af31e23c60a16cb78b896c1416d0f5979bf63e89)))
(br 126
(br 86
(k 7 5 10 0x2141cd0e4ec4ed0f3734c1445c8b7492d1034523a23af922e0a3e62ef109fae49bd160af38fa4c1e7254b93f495f21f211d7cbc60b4708ec15f317049c152ef38f821ce63e41a60b3b2371740ba62aa7)
(k 8 5 11 0xdb16e812230d1e22261a3e64a22497799fc5b90d9d859bd62f0f057c9959adde2495f22cc7a87aacde217e6b49d44a28b77aa262e4341c68a8979c7c45d662dc448898b889a0afca593749e828bacde62dc236bf4488dafe7ef3328b306b59c5c9d85fa5c2830d2aace8af392852d3b8dbcc1ac53e967f8d8bf0feb394139ace2f250fe24ea79fc5bc7de227636e5a30e967f2fc564bb3f8dc75eb010917891706196be422df222cf6f35c8488f6b712d5bbe43e5e25cc5c5f88dcdcca245e2165909b572f34483d8ae4dca8ae61e45deab71f25c88bae6a2186f516e1eab79bb86367f1725f82cae516938a84495c2f912650b335d04504b992c6c9d8bfa087f59a2af5444419322671507b3c90f0ba7b9dcb572e1035a5c4588bb2a257225c788f51f9413facd1a4b48d8b936a24ae0fe8123e4967e4fcbab93dbce0285))
(br 120
(k 8 5 13 0x1326d9692d4764623ab712d3dc8d262dc3cd7e1235b1229b292a1be47b5bcb4ad9361ee5b1d44898a4c36884cb4f644d318eade530520a20ab7449250a0c7e5b238081c65241cda931073f9318e891c76024145062e2246791cb452e6215f91ce65a4c5171d8fadd2a30d172468bc3c29e2f2911d24a4de37171134f3f859c5e1f010a743a2e4b449896a26971d1329189b8be056f1f46bd44c507b2892d144bc744ad2e83c26be3e44c6ca94bcc96c5c2f88d54c8c91c346d943143849c4f6263517cc1436ea2a284b6a28bbe68628a651272f84b24e3b944da959cc763e21a8725c92a2f0f131b288b87ca48ba523d9258e83da1c9b49e0a11a3dbcd2e2731d10e792262044b63b4382d45f225b2507b0f74b928f91ee0b5191c7d4ead)
(k 8 5 12 0x434426528a84ed0f158690d4b9fdce4a494a3f0d79ab446d6e46cd24e407f94a4ce309080a52993fc6d86035ca64614f4d36d4c79880a2b4d3691f22e7f8d8359153f9b652c39684b4da7f24e4b4da99116388732966736a4c264fe29f2d8083fade2b1b8e8c34dc0d3153fc6c80830e2a7f8dcb50a125989094a9cc424da509fc368c39486d0db294ac7c8686d46d0d8f865139438653fcfca5a4f1f94a9c2465f539231fcbf948db24c41d8612f25799ace64a42dce69d94d9197c94a3a6d32c051af5))))))
(br 112
(br 90
(br 91
(k 7 5 12 0x4b50926e26e73aa50a4c5379fc6c429b60e72634126e73cfd52858d889b9e12730f645898b9c4acdc4aa6e4e5cf3f8da12810fd45a3622c9bc6e2a1e4813dc043d87b8785b25a8505d84a5b1517c808853f9ece61390b25d3f4fe7b40a9c41909212424da71116879a52a454fb0f7371233d87b428ff3f3be361b41f61e9b21e2e8f60ae6d0ff2d34a14e6c5)
(br 67
(br 78
(k 8 5 13 0x4dd4f4a4212db11b018b8f32e4e9394249d2f5949094e44ae5217602f38e879d7417e2e45d5980872ce4e73ce525d11d3d652db3dcfc9991d9483ee731d08eb96721b66174a6e2f3122e3f68e51d1d808491cf0925639e7ef31e6f594c1c424f63a68e4083e88b9ca05ce3d5371fc2b69bc5dd30f6dc549b8f52034729e7e56dde4553306d45697018783c92d455012bcfe1217c99c3c405cb098384dc048cbbc9992b2bcfde60f28d252424be90cb40f218536453dc55d323)
(k 7 5 11 0x4c5375b1cc810ada86124dc5c1f6525cb6c26d523982e9e48523a459f57240c046d8a79ce8b5982eae447488a3ae79fc045c9391cb112228eb9c50b6e7e394a5b9e1f293d9330bb1d1d32d4249484d98cb32527b1164a63b392eb9c2047ed2e7edb8a91d4f44dc045154f278429ec9b87cb42dc24778ef11e26cbb011ce36cbb150f629b418abd49ec767236c9b74cfe46a7))
(br 70
(br 78
(k 7 5 11 0x8ccfc7f05f3c8aacfe125d14e2da0440480b14948fcd68790f21ee953c8c2ce5a7e87f20296c241fe32b3109232b3969fb472e83da9d022021843a536573691d256b3c24a28f25a12996ba4c2464e91b4ef27a2833980a673f3c97e46f324648c8b8487b08f91917099684f672798eb9c20cfedb)
(k 8 5 13 0x3d5b6550f6779161667e8490911d9db9c1eb2335bcd1f3d1233d83dc45238787b11173cfc72c3d0210297123425e65f47ca41e67e48c7da467b2530f2b92e3d4968b64e4797a8919faa59c4f59dbcc9692d87b9d1e1ea1642ca05667b0812c9379f9111372ca056610747974478b31eb3f9d91681a5bcce73f87b2470f14b4741e5e6f52225b91a3c599161650f3da054f0108d8792e97de62124ccf25f43c349fdb64246d9e40e27b2fcdc48c84c44f61e4833fc6c1fc7b8b88326e91cfde7292b90914b8484260e1b4af2b3cbcd1ec5))
(k 4 5 7 0xf50f6454711e47dc24fe9d08aa2ef5464fea7))))
(br 98
(k 7 5 10 0x1ec11b478cb0c9488f8ca4c46847a358610a97498a11299fc6445cff373dc441cc6921a974987b2323fa4c3dc8c4265242487c45862370921297919cc22e46e463f9268534a3d1aad0fe254ae1c4919ce1e3ecef0888fe6936c3d060f7370850f6a99b66f4d088cfcf62673f9bc8c26c74475f69b84469a6d4767e77c6d42b7)
(br 114
(br 91
(k 7 5 13 0x25441d7246d2a7921e59a0c418369071b50894a6e4de0a9503dcae6ea1848952620989b476e709a7b0faa99ba845c94d0fa82d06368342c5428450bec254a241df656e7ee73f85cc8d1529a48df72977a4c3d85085727b1d3c9ed0225b0120a2a43dae65a86c550aa7)
(k 8 5 13 0x8525a7b202971012e9f63ed06252a709ec5e7f01203077388e87b2028a88697498c3e0e7942a7646871070f7017d8779014a47f3dce423e030773877a0f151de7dca446652ad1078aa152e9311a2028d358a14383da643586b5393a8d73accad9264fd0f5389d13ab936843d5311448ad23a569ec455528b047c04fa548a7568949299f9ed150857796747c8d3b3907f2053b1b288879111130f809cc7e877c8e0246e2ab92624460a202fd8788904acde23154293d0ae23cbb15262fd4ea9cf220444a744ad522a6724e91d0892a9531153ca4499122527b53c051a11b2cae4428819c86954c544ee9e1033b8aa228903ecb222b3f2fce4855ca4c96a5245443e232922240c752a42a9d2ec3))
(k 8 5 13 0x6d7388539cb953ab43f891a5e023ed0f126a106d5095d2a28450c550a246a7202734692359896a030f06d1f652214474fe7d8aa856ef516621c49bed7210ac30c342ae46187cb0d3a0f942ade6ea112b15c972561e5360f28142be58622ef92556f0f11e5995a11361a743d96737508c314b4789b5ba545cab60b3d53861bd49da1423a9511221cd245cf6855c8855bbec21e2e14f2d41d86255071414492a795bc3e022151b13c1f6361531b429fcb304091e9512a88ae4438f9409729d0b93c94e970ba428814ea858629c44ae41a63a475029510a0ff1d266814aa0c4291d40a856f0f11b28af95b9211319f95c9720d720933ca3c26f3f49ae420d123a49bbe50243c930ae409fc3fa0d72b74ac162afd))))
(br 109
(br 98
(k 8 5 12 0x1faa120e8f83fc267eb52be13c7f0fea19fc444a91247c426533f8ec147e85b46456e63378891d233370adcdcbe4dcf2c182a4c91a6e5084fe62650be23e5f9bb060a99123277198691b11b3fc36224448fa220f3199b9cc476330d82898c148da0282a3e4f20a4166e4744c633058f97d828d06147d3f5a9313ed261e54912e4fd1f2dce51a4c51b48c3287f4bca532045c7cf67d21a5a50947e368d82bd44c83ca4d1e1c452e7e93828b7878511948f09d4c8a147a9c99899c64ca54e1eb79b9270f7194541e682a34ae4f14d508468e6be28482a36b31f1fa8a99443c369ec87a0d420e6a126e39c7d264cca42863e4f48d87a74196be4dc7226f2527a4163a8cd1c5e21f3926e9f89fc7603232b81ccdb09464466973749a3d82f9)
(br 90
(br 78
(k 7 5 10 0x1741b6967dbd43d88936bc447de23c4209fe2e710fe3c443eb67f9990f8fc9c3ed122733f8abf48f92510e21df63ee12f5125af90ef13f8fb0fe56e3ef14348f8fb3fbd64f290fe1e4712123fa9e6649443bd487c9e3e1d27e8fe1c4e987ccc225e212d79ce5ea1cc7174c7e828d)
(br 83
(k 8 5 12 0x2ea0c4a63650e0a46dd21310c6695bcee1ae712e212f108998d2c46a5e3a2e54b2765348778a34a588bcc418d2f4d8d892c14a5bccf584a067b4f25a9491d5342dd432eca64a2125c9694750994d0c40972021d03433f976532582826d0e25a26d0e5734ca5d220a8ac6ca288ad05053fa04829094082f9748ba064f297acfc4c5e22332379891bcc84bc56e3c49190d74c647890d3ccf1a0894bd4bab782893a25232330d11998a36434466468784bc484a4ef5408a4a33452330d20a4661ae923640882cde4ef520a0b72324a9ec16128dbc51b1f)
(k 8 5 11 0x2128dc44948e7050fa849720fb292e6224a4b982a1c4a9391094aca5ea810e646c7d7391d0e99fc250e39d091099e9fa424424ff1b8eadcd221a4f1447d01b65343213173fbd5021e61c5e2b704dce6799f6823cc8690d9bba4608f1a19a50f0503ed056e1c61a183052548685bc263a71788b725422e1a16cda717aa0457cafcde1a15c36a1c299fc74c3c16e4e2b6a4bcc60bc6be5f8290d3d417e12f18ea363e89)))
(br 96
(k 7 5 11 0x1e227b599b898cdd47262f3a6c143a61e23415198d351ae92122367a2363af18f887c05fa951e27387cbc63e3cc8f1431f828e78a87cc7c448e91d30d113692fc151a284468a122b4b7e91582a3c7ca5216e3a1e48482dbc4be8d82c7d2a931ce4951f7884dc9473a1f159488f16cfd1ce4791d23aa18f9fb251ce21e43d025741c55f221efd4c8f311fa0c34749f2264e986c951a9d)
(k 8 5 14 0x2644c848e6e18e9e53d335149e0a8d10a4249992824b1746d45ea9d12524af94e83c88d3e6328f53ab424a8abe53a45c7ca2e8f1e2828f1446e65ccf621482a54254c68f4bd3c4b8f94e91b8c89746c2ec560b3f53bf4788f15384063af17e81fde294a6448d4e0ff01044c5cfef18ea35eaa91fa3d5520f6fd4a91b222a98a87a8a19094f452e871d4ac1422e3a27b054288ddbd1af58fbc41f220d030f1374c4ca26d03054a91d45c8e8d2fb4fd0f80bf5120ec5313d7aa2b17082bc48946a0c82b9c809295086720c5088ca2af932cdd1b7ecfc47542036a84be0da48aca17e464d0be2d85f9b8810da8e9e45f9198d2b0506d4c899828698e90a1133123a15136ba50982a365f46bd5e31f53adc12a24f1f92ab405d8eadca18b63fa4c50d26ad8fc15e2b9))))
(br 91
(br 130
(br 98
(br 120
(k 8 5 12 0x1121fcda7b065425121129b1367ebe41e66207f36cb6127b4a9444ec7e9f24c43cd6dde7b1de835083893d3dc24608abd56121e9faf94a8a48e5291293e67b091f219d095090f1172fb0eab3144974b28448e4ab9c4389779b9ec4589b97cf626e7ba3bbe1226e4a492cdcb589b1eef73d8fc25f21c4ef1ec92a6e4626c495228b24a28f09225de7b1127f12279988a3cb53d3e41c92d424f27ccc7021133757c9887b91bbe9a8d)
(k 8 5 13 0xbf11a2fd1222cfe1093695e4b3f17f1f17e07d49cfc3e84ab04ba1f52346c7cb60b524cfb3f4949193f6088d4756b1f38ca48f96d4c67e2663a1e446d125f0b6831c51a2528d5ac34364c122d1236417e5d44db4aa20d3b9885f4891f619091b420cda3f5124ad314c9cc265820fb197e995f25b46509eb512929b1960a448f9115fcc44fe3624c546be49afc4fe567f39c251b3711208b8f9ec36906a10be17d064c4ca47d3710d194fe836ca24ba2363ea241f652f921a29a3b90d3e4ca5741841974e6c14c81c53f338bf27e7b0e2898d8f4388279067b2246111f3d9c4ae1844a65a849098f9c4e6b546bd44ad1a2245d112499e41c6128d3d93111247c98a251a7ed64ca2549e9749687b44a3652ef))
(br 108
(br 70
(br 143
(k 7 5 10 0x2eca494c249bcfc1cc7129d361fd169926e17d423cc79cdd3626c86c74e2c121a2923c6827f1663617e799cc339645f9e6814da248e94da282fca44093d78d26be1c4226971329652c8dd243c5433d2288dd3433a84b25f238a4a84710ca3c67a2c97cb67b1823e4fa524e239472d24e64fc204c133cacb63c472878a922666e3fab9cc6094514f0d228b2674d8813c4a286794d6c9e90da697cf723)
(k 8 5 10 0x44c3d9c41c53311102448657ca9c2849109648d3671338f51ea3d4e29b3d95c3d8e53290d4988312b3961a48ce2534acc6dea7b2b97c1cd423c439cac3d6567b1ce9b8fa4469a222e705da6bd67f1b4484fe964266f2b0e645a65f27f11b44e560e58d84da0e1a670e58da5673a6889c749d89599c8da576f9f95c84a4ce224e91916f97a8adb94498578d97c9fa129d89b21a84c6dce890398e29b2b8e749b0448c8b7abe66ebf))
(k 8 5 11 0xbc21cba5fc7c48d7e930c38a8ba7f16639e6e8d88340a843fa6446cba1fc2775f2e97e6e4188913620e1a24ccb3f1871b4cbd430e7e0f71b7889587f9dacd2323e47cb6817284ae12224a6a7e7b8d974738849cc818d8b69071b3eb948d93f4ddca515024fc8fc6cf12ebf5420899fc6c9bc7cf12568f89ba3e5791b9432832a263620d16f54ca144a41ece6e7848573942a8890ff3f3db9e1a1cca0a7e21dca7b11b8a8f6e73e87acac3eca41f51647cf339d0b1b12342916f12e923116c10fa890712b8e58f889125434e2e73f9ed02b5))
(br 83
(br 70
(k 7 5 10 0xef4aa041ea5f43cae08979d249fc2502b523a6189b22c52cf3238788b1170f28f2377bc43cc26de737408a6cde363d4799d244c347ac6d6a4746d4341b50286d45ca26e26e47512473d116265fb451095a8a1a88749674b26f239e96c8da62e578c7c8d92377848d2c9b22e1e1ed3112396c3d6a3a632204424beb507b32911869b486cc48dacdcb29)
(k 8 5 12 0x30d1f1cf290933989b9cd02a118626e3a26ca10fe4db9e7a136e794a644c8830f99bc7c51d72ef1de87a3ef17e9310fd3d9e284a845245f2cc813c91b0da8150cf440891426360ff09369731572a1439e2a394a18f89fc3c2ea86523cce51f31527e224998fc6c2465a175cb29328e726e3bdce7b0633ca6d0220492a4648e5223b23778631ec5b8fa6c8d87ba591b1124243c9133d289ee3e5f78a541fd2a0f2574587f1ce7310f73c35124350e0bf2d14215cbe7327a0aa5744c34212429ccfee7022cae7910e399b67a17e52e521a4267af13d8a0c7c3d88350ca4798fe1fdce3d47f8da52732e86d4248522a1563f1b23a13f9bb9caa8b042512733f9ed02b5))
(br 73
(br 138
(k 5 5 7 0x1d24c4811024fd72ef7ea544c4609031d23b094a8428fa3063a2da7d28d0d72e5)
(br 148
(k 7 5 11 0xf69d9b4b288ed6d4b7c8e90bfad9c5121fc2e9d2493d81e96c249ecbe950da1e26d5085f0fb2b9c57e0da9111d799c6321f678840cade6bf0f62be51eb65e55fb59ecbe4ade64c5d31f4ab0439d7e195321ec26587233e83da041ec7d2887d4096c14996c8e8a8487b102c18e9c52a10295212515099184ac2bc7d2b1d609c51ae5)
(k 8 5 12 0x8b08b4488b7c83e4baf13dae5fa8503cae65630d1dae83f51d3cae5823045067af91031d28e1d32d0ba3d51341112f917f1dada2c3c8476834ba18812d70925a28ae43d09240c749a0512499c289e5127b78a5450919172956084aba49fc24534f64645ca55831d27a8e8952e6d731a589512ac15f8abc745169a145862934d8ecac4c551ad9ee46e50e952e6e7285f27a2445e729ede21b43697c30a048483c9ee9644844d6c17d2df21127b2fbc52a0be7315cf31130d0f6224e21c6963987112d38a6e7b2fbc5828d)))
(k 8 5 13 0x102103092e9311f420e37090da81508619f48ea0572e508b2b8389cc8173ad42645f848cb5e227e513c4f6194b917248bc5f2fd4285c9443b93f475fabf09a18d32194912e92d8d891122574d87a92d8e92da2bbc96c8c4f4fd289e4f6f14a85fa6f310714d89ba12573dba44dbbc98a96869317989b77d3426ca4bbe8a8dbf44a8c19492d7a8c129743849413bc950cef512a0f2953d8a3094d8fd3063f4793da6c7ea868af14687e83e98e82212571b48746a6c248792b9028b0e20bf4d4684dcbe7357c39a7a7ea1a18486d351a577490927a8ed0c426627f1092897de27b5a8b905fc6c8dca5ce3a484a9a8347502106811724194440ba5fa9504251b071849fdcf49398fd1ec94a6e98b9cae22c424fae740ad62a89)))))
(br 124
(br 98
(k 8 5 14 0x1192fc9f94b0fb1923e4763247d2b5fcf583292da8491f1064c96d4251ac13991f9288fafc41898c467ea112b5f93150995fb3708f9cd1a1967e08d94cfe460ca990e645a357e19441a8582f50c1a69092285b01ee3f09609452a115120518fc250a49c3dc7c8307922e621373fca44de532726f1f84a2451e3e157144db099488fbce629510f989314582dc7e12852e829b2989a335f159253099b884a63292dc7c4e6530f4691f254114f6419364292a6d2624584de135d2964a6bb318fa364a20c329cc3d9065d2149c87b2293130479a2cba9514d98a25faf1)
(k 7 5 11 0x23e6ccdc798f16cd1429e3e2048ba9e7b2523e14b98cdd4222f0f131564266634b96844ae5171f78a14878a6c563e11f44a2b0f4082e57f1f7988bd447b23a4d8f689117878a3cdc4dd39ac96e3ea778a5453840916bf126959b88305f8f9093fcdc399424cafc2563ecde128507f1ec2794e5b66e650832aa067e28b2329a2e83f9cd0b3784848e5632cfc8b4ca35b2f5))
(br 136
(br 70
(br 98
(k 8 5 12 0x20c869196cd7c1ccfe46c84cacae5084c6573d9687d2365f11b8ecf6473f12bb995b21a898d839a1b4d21a46cc23e884cf53146ce73760afc6c89339bbc2531907f9bd667e0fe695f826e6ebf071959233d87b1b5373f07f48d7e4ed37464404f7239fc6c1c4849fe6e212710daa707f36cac26e462f8fe7b9f93187ca4ae48caa818c065aa6ca44ae7e0f723ac84f22d7f371326cd849187792c3f94d53904da5908ccfca6a332329b0d1190fe7b9f82ba0e4737ac84184f2f9a662853280f6579fc6c4ceb28d86517f4d94cac4c8716cd841b337ac87117e3fc6c9593191b669a4ad328526626f2394c244ce461339b9a57e87a6ce6e5)
(k 8 5 14 0x7992d26cef0873987d5161a5263af34488d83da1a1ee87299fa1ee704dcfe1ae9116ef5380e2579fa6c5393626d121fcf6e708717dde2367f79c75b2b523a6c8d928a98cf4fe1cc5066e8ec6d7e3cc2067e8d91b232939bc0460b65defd1020f6e725a1fc3dd0dce21aa926e333f27e8c8f6ef07b2b8715ac3c5f8a9b08b22fc575df239585fc8e7693948b3264aca142b2b54ee7e46d0f59a9c21b239d9de1c460a2d7e9380873087a3c64609310e28dca4f6e712bbd88dd3495a62b52f89b60afc43559808932af7b5f95f23b4724ddf23083a68bf2b89f95c56d0620c1fd06bf9dcc4be1f43ca8e998814fcae9b60cddb2e5))
(br 98
(k 7 5 11 0x830449432b258b545d7c3f66e2f93722cfe46c4ddfa7f50cfc4489eca51b84826e7e0ae9b46e6e897e8a110da682ba6e6e8960afc23610b1b2fafd2a1fc17c459b4ae955a8831fc43d0646cff3750b944b48ecfe46286521caa149bbc1fd4212b9b91b32a24868571f66ec15f89bbf453a0c8da85de43c2bc8c229fa2471b8ea85ca99)
(k 8 5 12 0x11b28446cd2bf0a143d4e45526ef0a6a257e22487c047d926b91f6538fb44a05de9503f57e5754886acc868b380a2a85284fe2a407d2fafd2b2949829c53cde2aa11013d8c13f54e39c60afd26954086d03fc6cda49ca43f87f4189b73c043f91b3eb6532e518225a22e6ee92b9294fc84ba4fe26c73a244483b2f8851d2895f95c3ea1222c0f70d8da15ce1f5ca475e67f6c81ee1ae910ae708a9b48ccb6522261a5f48d92d94d0dcf3f092a7a4665b2974c3c48e2a1b431957799ce7aef5387b2131527a22c26e7d45c25de22c45bbcf380a24798799b5ce434368f6e59f880a52e587841c6c1ce638da2ddea72521fcf6435160fe8b7288b1fde61127d77b6502b5)))
(br 142
(br 121
(k 8 5 13 0x12948cbf06cc6c2034144966464d94cd14ca47c539b42fe02b3929010a79497e91aa454a7ed97aa3420f2d9491229c816085f89fafd13010a77889fcad7f1f7ea54458549cc3895c810ae15cd21a5171f448e704267b4d48d12ef1fa22d8291c7d4e3043c97c234be47d82691822d877c6cf13481df4584839bbe368907f849e220d238d97cc146dec466521e28da34be116572531f60975b2b508692b7ea257e0935fc2407f9fafe92fd50889256fd42484c3452e122247d4265b295a830477c8deaa1112236f560afd3210d9da365f0be279094b4ae8923215b77c6e46d90b63885b4ad4b398247019f95e3620c99ad484c8d1986b051ac5)
(k 8 5 13 0x2842fd261f67f36b94305ea07f49becc172a5424cca3bc77a4d421b43ecca2529350bd52a0be22542d93bd8a3ec7d94e6d043e7aa736582364c5919e5ca990817e901032cb4a79492380853cb50d8faa447e0e27f1b91b65ea164adc5c4095247d83292621ec3dcc61ea70e63c8731e4f6c513123ec18c88ca933f1525fc7e46d972880c944c54ee513146d124e5de87bd5e28d0a108aa543ec92d6ebec1081a5cfe52932765c9294a83f9366d4c8265e26d13243d66143779c4f72946a9c3193b508b9304d21fd32232107318db051ad9728951f64da241ccc16ca3445425a24fe4044490d3d97ed921ea716cec0849b67af10893fc354e0fa8b0ef8aa25b243c80bec93a668b1821fe2b5f053c3ce33b4098c3f87d26db224b0f109449fd4e11229e1e7116d021c4898bf38b6443cf6a746ca56ae7))
(br 148
(br 115
(k 7 5 10 0x12624c6d5c8498519f98291cf52a07336a9c931fd3220cc10c15f95c38883368ef3da9c19df63057e932123d9fd1ae5101424f6424da14e29d2b3d7286c9f62a1fc1fcdaa727e89868879ec7d8f67f0731fc9b1c61ad921a21a7f9f86987a9d1ab5)
(k 8 5 12 0x84a4b3743c4a8ca364fa0ca95368a1255020e63dd2c91c6c8d8a74943fc6cfb32aa431512f146bd436895a68fb4c84dd5429e9725237092364955b15b92a4e47450bf32936a2cb41ed8a17f5b3ed265391b3ecff4d46b940c36ca8495073499124ed4b96844bbe462cd7e0ef0af3f9197db28d7a85fc34d9013f8dd14bf237a85f87796e5b0923e049db4e72b5fc358252d3712d9b9379ec7de28d629071b44488fa9cdaf5053df6830d2368393d2471926f278f84ae1a891578d90784884c3656c55f83895c3d6929b0bed90711166d2b836c6c46e13452127acace6c52364ac8dbd57e21b2b9b884cae967f9fa356af3))
(k 8 5 12 0x53bc4ad87b5388fc8e024dc46cbe73305b2e51b21d2e54abd447d4e038a24e701968893bc2b8a2c6d13011e28b8c18cb65fa224a7202145398fb0147d12b5869010a72f89e90139cb512b513f988735ab65eaf30857889348dca174bf23f2d0d960bf46c8e6405e28d7a87788dafc8710ab380898c6c42bc5b2fd03067a1fa7d0fd98a35b337509015fbd5e616641cb3809b2e573842bc4c51f65391b1b4808e68d3fa3ef51e27db943bc4060e7f72b9e9a99))))))
(br 97
(br 130
(br 98
(k 7 5 9 0x2233f12288a3c284d2ef0ca44846a9e4626ef979b640a6cf636892763e67a2847998ab4ba25a6b2120d34f96a9c0d2a747c6e4605d368ef0dabf34a8445cd257e128d21248dde9113d4ee4e25b138bbf526f1)
(br 73
(k 8 5 12 0x47c3eb64ad15a26434ab6a27f1ce0fa56ba494c45cb1915a2b65248c792531172bbc11ee93c6964b81192fae67f2b0d2496969508ba785fa2e4a93a15b212a98a3c9f8116795ccaebeef8a874a84990854b845cf632117539895f77ae63efd06b3bde20a34d48cfd123a4a541c5374751ec16c88943472cc4969cb2310d285cf1113756c943ecb0937739c51ec19480beada8b94369cac11fa6514e12ee960c363e8d)
(k 8 5 12 0x11e795685c9e5fb11246132950e9286461d27792f230be21cda534a697ddf5932a35823bc30474bbe4630622e58aa243bce6235fa46c478fd429e5ca232872542fa36fd276e5b58872545cbf43f61ee50b97ed663e1cf1b8a877a5477bf40e6ef4c95a054d0f3f87bbdcb291fa5dc94dac21e1f2b77c56223bc77a6477ab477887569691de23e9ee946d1a3bd0f10e43d1aad94bc646a71322b2fd5c878bf44443c975fab924e25dfa3f57e99428fd05f7e9251727d172fd0fb23af9a44dde67a8fa3042fe37117ea64798c11e71b4c85fa3ee57e9752a194789e68921ac11ca115d23a52e44c898be6b47d823f472b04bb5927e1e7274cc444dd7e0cabf3585467a2661ae98f9513d4f153c8d1ad9)))
(br 70
(br 136
(k 7 5 11 0x779824345f53ab44b860c64bf808c16c88f24f0177bf4436563689b4493f24c87a6c738959133f879231b526ef9485f8ef2fd2653ddc2fc9d92e65549643594e5fa6e0223cc122d230e610a73a6845cce6e0e6890e644ccd2abf0ca21a5f97d0a23d83196cb942362362ca16465f0ef919ed1307f2533f8c88f87a9c3890a534e60ff3706b428e7232f8214ca594b88b9179bc2438a3c7344afdcac5)
(br 142
(br 108
(k 7 5 12 0x182813145489d2a428e595384da9ea7319c94714738c7d82e510d2f8894e89711713464e225dfa5063645c4da5c25e3f077aafc4c429e622cd3deaf103dcee368387b08f53a2698d2c5fa6c54c6c98b05cae717e78898c341c5369885f8fce4a3c6dca27229c8dce47ec50f19cd7deb23)
(k 8 5 13 0x3d4918715f92320582e502fc65fa112a9182811530d7290d7a849672e70c192bc50d11222e5f388954955223c8cc7d82e50da2732d24b1754bd65293065102f33bdfa24c991e21def191aa5eb0111b7a8f3246f58692309ec8d532510f9e9262248daa6961b536f5788f310f35a3d1b10f7a9474b8a93d602f17e843553311ce8911986c7c27325272ef4a89354ca5caa71de3f43fb9dca21e7b3cc26d1f87bd426e62739398c87b263198fb94ba4c43d9def122e45e630f04f9fb9d024249c932f59188fc1c8f8989b66699262f312598889ce5121b491d7c98a32fd1ce8b931b0a27399995f0e28795f919b489a263ee55f826e670f2128f39d829d0939c9318ca1e48c38a5c44d3a48c4b38a24adc6c47d2e1ad3347e462a24aebf2338c957ec5))
(br 148
(k 8 5 13 0x39c2a4919188f11f4b0b2244c1a5c5d26f114e41d3a5b481798e792c34838893f8a5c8e4a098a6e3947bc5e6c52024045a15bafa7e56d3f84853cfe770d09377c4e7229cae966363049d08ccdd4e4ea048c9194ec8c479234fc86d7eb693929012462fe2648e02405f73907fb7abe8cba448e0298c6c8c860c4d5b4985fd36b22be9d2ceada4c3db1647258bb943eca59ec5f9f7070f68126e78883cb49b5f850d355f4969652c36afe3641df7590bf5492507d97e7ebfaf91b62c8e2ef5)
(k 8 5 13 0x48c1b522728bf91c342fdea7287f788e53c47fa387d99453c6c72a743fbc4395e3472e8359018fb943c4d61ce3e3c54ef591c5c25b0708f83a15250956cba5fa3649d93292c64928878bfb6aa6022fc998c8f1466625f23226f3f3c50f539ec465b2c17287dbf4142d9399250b3074e97ca8878d45d27ea9dea274d91b2c10f586a248c9b24363e0fe60bf43dbd62e811018d8c18c901102a72329d86d1de741))))
(br 124
(k 8 5 11 0x22b19738474f39db9d4e39d26136275291e4ff2578ab42fd3a1424c9f428494c957e9d0d61e52a4eb0536f5040a4af153a2a1ecd912ee90b6879b2f14291f17ef34a88f0a9cf4bb1f464bf05b5c840d7c45d26bf92bc53afd13a9b888cfc995f89327f2311d499459184e91f23f1d32a6672bf7a9291ec1ee32f32628ca2e22cd224ebf17f192262fe331749bf422e935f847a4d5a144850e3092127b4ec95e2c5)
(br 136
(k 8 5 12 0x6c897404bf4a90f3ec43e2a8577bf47d9ce032c55dea124a2a62ae74988790f368ef60b9d4ead10222e9bb29124ec4abbe2a4cc40a6c91cee022b444a1ea90ad3d8932b583190899b84dc8c4b51337808849022d8ad1b445a269932d6e52ef738fd21e4ab04a909321632365fa994b84b83f89fc351b2b97d0ad9112348975484bb65fa955fb94478fd1fa995f84caa422cd223dfaa177886a243e81fcca85236952f832d34b2cb48981f99496d966f0d449a429c7b9f92b87a5dcac5)
(br 76
(br 142
(k 8 5 11 0x7f0bf6c8f154d7c12ef16c8a7bc602fd3bc1e424c949b65a65548bf23687a9c5fc05fa9515b24f2578925365ce07b878f35fc94929f63c54e22cf35f995fa23f0f1944ce621c4f1194dabf1e2ef7aa748d89d8c92529b61778e73ec7391f44d348c87b77cfc6ca3f233283690f1e26d9ea9cd910f9fa74f21fc306324ac305732d7e9131f0be8fb6453a3e1732d7e9b52ee502fc8df6071959cc47d26650f22529332bd52e0ef48cf6a111b91894a329372a5d4e27e22d261e49c9966224e465f21a8da5c448a9acbcd7ec5)
(k 8 5 10 0x236788973645fa55e6fd077cdd425f8838f160bf62ef50d97d92526f192bf2d11b60bf4f24648da4b3d2032d2030d73b949290a182652fdea3ed2372860bf47eafde6246e573a741b2857898a4043fbc5ca07d3fbc47e98aa118a18b550cb013c87f8dafdea464224febf06924cfe77b95cf4d1277385fbcd8a21efb1190fa973f886a47258792524b19182a683ece48932c4ddee7728ef2040fb499955207f8d86583afca162c5deb29))
(k 8 5 13 0xbf738518aa740a777c55ce14f0f14eef1fc3f9de1df2353995e2ad0974a836afd3af523223c7f7883ea5455525a8a329d5f8ad0d92729dbec94568459284e8fb1ed5b393fd44276362b537191122266d27a1b5f6454fe53ab44387d2473d28a76720ad5391548d3b4b92bbdcee514207dbbcfd23247b052647ce716d9fa3f3923efd6c847e72891fa3bdcea736ae5ca1e47da4a0bf9cca443d4e794d92577b941eb17538ef405f6fd4a83edde1fcef10936995e2931ce46c798f691995e2a756892cc489cccef24e3052726e1e11d193f891bc5de4554b3bc5693677a1cb6e711f13987c55de789251363d69731246ef08e3cddee726278a7210f311397ac55fb0f539e448dde4e62a0f3339b40a24719dde7b53a84929ea0f29b0e3197289b2728978afd3b1d))))))
(br 115
(br 70
(br 90
(br 148
(k 7 5 10 0x5716c4797e7122422672a921a4b61e1fd17272de92d0c4fe1a918c19b88eafc60a3ce20951138ec1ebe7f07f40afd16d9246515ca0b26d48e1a0febf2023050747d1e3a1fcbf4583a62686d6412d749acb32721a435d29b878b306d479452cc8c4257e434e90f709acd7c3f85940d0e4a9d09ca1b3b2271b5489d1318ea3c0b27b23c204f73f2ec9686a7)
(k 8 5 12 0x12511e3bd12f11de1c4b32468f92c242249d091a764b090d627516f18e845c6c479741ee868121a49443e729d15277a2de224a8f10e45bbca3d343bcba3dcfe131d1028d91b205df119ea9c8da8a5766257e1a46d0d458c111b3067b2722e0a1c4a72663c5de6b2469b1de29cb628f3938c6c8d8bf8985f9c51309d1c68f0d9c85d1e34398cec5486b2267faf9de8b8eb6422dde1b33b12736692813889d8f659d84ba27743838bf2c28f60943514a1a8a3bd277987f1de7943c264a23cac90a7124660cdc2a65a23dde8728a1375992c5c7793f0f745928ef45bce2301))
(k 8 5 13 0x8cca435a74253193593b011114493a4351120a445ca7b53c3c52e4a6c848c051d1433e8d66c92729039949294792949845c442849a24c7147c75b22d728fb1f7370fb948c195e6e1f30911b39ca49491da5ceca58f984cdd1ed982b044491b4ee0e247251f6732962375b9ca76918afcec1fe771344982d92364d8c14589b0c131a2e03111360a4d7c5ac16c9254649fd4c35ab69fcec4492c25884c34899fa040db09929258cc8d3a304adc9460a2d272972892cfc8b12288bec24e9a46e6e237375091b9d9f24a44fe52574748d89f9c65222e6f0960b660abf))
(k 8 5 12 0x1542a9ac2244d8ba575fb641c61e495724649f841ac907409fd7e9d04e9ee32277192248ca7488a9e1e10ea72524654f0f07d6c888c05121cd1b122a690e6d53bbd821ac3ee7e1750e7f0ba3bd199e919869191fc164f6ef0fe21dde3f8e87b4f50542a9c4663623afb2367146443912ef2e88ea36ef91a7572e50e241ca9a590d1298eb946cc15f64350523a4bb9423a1a652ad415b24150113b29729ecfe12a7b13d3ec1ec749483da763a999cb9494c15de1157d952ad1521192828c96e3a7140b9411d259c52a56c158214394b044464e8b032c1cfe4a62a9d032b643064b29408d927e47583297d8509b50722cfe2531d414274634a6668b8cb957e93))
(br 98
(k 8 5 11 0x3e48f9de3bd432323e2a31f91c1426ea123f053d89d07b9bc7df2fd2a43d4ae4451a23688cdc24dea2371124e6f051057a89daf896c149346e6f1f2f896a6f1123e4b48fcde530577b04968888d3376092d25ac10969fb1195cdcca1fa3fc5c7a8bcb060a3f4718891a224c10a99fc8e3a578d92513960bd424660c46be17c89236c12bcde1a13798c3446523869571de031d1ea11a8c9ad2b8ebe49fa7230492a3f312593149931256937cbf53abf)
(k 8 5 11 0x10520afd1fa20b23468874bc7c3d42bbf5b225c7e87b42a9c0ba857eb644953d4ddfa4652346a763e5f07ebd52e2360a26efd25c4a89b92ed982a363e1faf5032c05fb2d0fd235b3051fa4748ebc52a3f5ea3f44a9128d82c7cbe27453a54242d93ebd4468a153c15dec10933be0a2369709d3e4978fbc41268b1f48da5e3f057eae408d60d7e0a172f9565fa3d44492d1129510a21513412e83599446d129511246cbe8588bf6024642823cc050a1131d95bf5264c42ac648d3d48d92595886a033fa09f227f4124a7cc7c9628317283250ca8f92ca0c6eb24acc13e453c92c7e3b3149bf53abf)))))))))))
(br 90
(br 91
(br 69
(br 83
(br 142
(br 159
(k 7 5 11 0x3fd0e82dac87ceca58ca1b436d4d925cd2746c9494b9ebfd2a153292044f6d86cd260af50e21b46d9d45290cb60ca87415b224a8704f6dca44381b67adb94df4d2f127a202810957aa3cf6e10bd3f9de16c969b4a5468db888709a46d17a709e436e124d87b2c9d48896b1d879ac88954d367ae7)
(k 8 5 13 0x23678a0c2cc9c394ca394c9408e5998adcf452c94729021dcc6360a5a6c3499a2331a3b9c20d7a3c64e5ac16e62b5c6c368baad8a52ccec9dae7477390d4043c8a52ccf43850b435ce3d43ca16e75ed1c78c9efe8f2169e88d6c80f32dadb9c1a65a829b62a46cf1364789a51244d050d9369493a8f134b9d4aef1b29e952396661eb0b2623fccca2a0b4341834953670893f8e55493db7ccdce1947b0b62f29a39662225520891a5ea3c4e554e631bb78dc4ce9a4ccf59886ca9a7b2945b468a90b2349036f9e9fe96ff0e5294829b6f12d8bd0829752d7a9317887fbd43f662f12d9fe971f10e89888c84d2484b242c44ce2e7608a90d2ef2a69ea5af527a88b9d125555742c22511a090b9eccc7f9e3431212a5ce2427a9b4655e852a3473cf4d34b1ea2a61a94cee623d4a1c85110a9738ff7acf62b0f))
(br 130
(br 70
(k 5 5 7 0x15c94d24db1028329215cf22148141cc41cb4340850e6e797f871439ec0577f964daa5)
(br 115
(k 8 5 12 0x1254ec496367f2624c41e4a3679d92995bfc2058a4b52b8abbc6c86d1c65277cfc3f8486cf319d82e9033b0ba40d1dde4a44a531b3cedfe21a7921a1c47f92b64424e3299f87c526565265a2832b6c896b0652e51022961a23c7b22a8156862d3436936ad2530d3ac443fe2a24a8f3fe361e4ef9590f858f1296ff24a3fe376fa69250a5acc6d1522a46e9b090552964b6d0821b54a7f24aa294da5bfe6e14a3a9643a9e4a2a5214b2bac959b6cdc0fe1de73a5c247fa964a21b5995d367f3d)
(k 8 5 13 0x1023650a732124fdd27503a61f3b9b91f7f9e4c38fd88c542a90217a4d204e61e34d4dcfd3aa249f8792d93f0c66e12a3ce0e1e6d07322a714382aa248a9c4778bd4561e7331879af4d940838902454e7290e223f4b23ee5ba8a541bfcba2f442a2a2f481449cc1754a748f31e30f3a512750778ea4d4885521a754485d3f487bbe2a792bd042066e26252a8f374785926e810a52d9ea1e4f13d5479e8e988a3e7e1649ba063e1ca2d15c0eca516cff372ee47dd24fc94a1de247c8fc6dca5351b0f2e93d42b6525be82f19ed2dfe2523f4365d26d8887ab64f19ed6c9ed2c52e524a5b36b14a4392d7a86cba622256d972cee1e7b0da262bd409250b239ba4e524e305cb29879df0b)))
(br 148
(br 115
(k 7 5 10 0x328773111291115435b63c5d2692962e8914a83acec88cddd2122951220aa3b9bba6fe8f266091aeba4e50a989c54ba26c38623311e24d93384c944de23154abfc86885d2c99c44a5ba6620e992a5a6960860d2c74c462b0f0e23d84f348249c4279a4461d46927aa294492a2a2361b6d22ae17484462b314948a93db73f)
(k 8 5 12 0x8a9e2436da0c224a541c9c4a9d20ba1a51aa579cdca0a1622af52e8bd296e14a83dc44ae95d98c2ca0a172774a3c494812824f6d925083369fde2069249c4869d48a93b88a3c4451e789fdd33f12d6d9e20b70b9b82dc2ce910b74c66971f2663a5ea708751d333a08e98c8a19a48908d1d3193693f50d4a5d418e53a452bcc74c2c268f12d8bd2352a3a41a6b2f521214a5b85b94ba7f0f521ae94acf73f9b83a616371ea3c45ea16f543da41a5d2384a97acf44a8951bb943d6169f8330e2873d8871742e96d4a8da5bfc4f44da55e215331222d922260a55ca2223fe4b31223150752c92242d1143488c54d385262869116c8f13f8624eca2e245693693c44e1b79447f9ca364e1a995d3961759119a991570cb5d30f))
(br 136
(k 8 5 14 0x42e36ef0e9479de2835b4ed332b22d1c2857f8ef23ee65b1fe2f502304e9112225d2ff09a74bbcae394e93bc728849d5d2ff858812951a830a5478d91fdfe216ff255ca0da7f10d3a8bd294da425153d85697b0985a3c435b24fd199ea16ff74cdc6d99211a31bbe9a30436a95e60e2ad7094d1d2ad3946d98a89c9480890bfe170d10d4484d94489749155493728f1584cf4eae71c20ff98935ca2f4e14a88593140cec3ab9e7a39c8ab86421c45ea243853d96a2b611ce495fe9b74c3c898e7928e91fa3cd027f43e6e424f313b9e92d217153c93b39d2aef8d8739d33314a4fca6b9e133d0e139c863bcdb15089418c17987b70bf5fe276e91ce799fc748e909b134dae73cbfe1a69)
(br 112
(k 6 5 8 0x2428fbd480a3ee52761ce577fcf41d6424088fbd5fea50e7a282968273c4dfe4ec13f99d35ce1fb87a0bfe7b15)
(br 127
(k 8 5 13 0xe91e2a6bf42f48e3bc728e5989d4bd1b8fd3c446bd4ff4b14a2274d788e784913243091de5e91ae93a8a572843c84e517a2b69a294ada0ba61a225fb3308cba54a102c106974a42a501a5eb315e8494d2e952936ca21ae7043c3682e51823bd4a14b332443dbf662e93a8951d30d1d2fd44c2c7a9213954a112e95eb642b9ea788e9102f51313c8957aa257a08c9a5d353098dbdeb6511b4366243642436334d1ca495ea0ef2e9d486a24495ce6974d054b3d0ba4f69a52c5ec84a6925a0cf5ea4844864ac92425362769109a691352cf5cf15)
(k 8 5 13 0x3a492c049ec347288f0e947cf62a2433d8686521a2636f74a3c86cfeda485df4d242748485d223d0f3c95cdb86899c85258092511b0d13390c06dabd06343d158691580b2480a2a20496a1a6910d90886cf5d2755293d44c1e5b2e91b61fd0f9ec3492c040f2d992a1a80db57b410757490d020c966f093d49b95384ba57a435370655296e3e10246a1c52b941d6b25e8e6e9092ba42064af5add4e1e112c9295df0b07547a3e434ef26f1f649823a565242e71d28f47cbb9de8f878a1b217391f23f3723f0d21a4f85d6436e5a0b325748d97888d23290cf474a3d1f86d354af3)))))))
(br 82
(br 68
(k 7 5 12 0x13b73c3c7990daca143c69a47622ef1aa4545ec75fe455de2031d78c4c5e8bd4b4de5248fb6477c2c3d84d4b4de49a68f307795c9a6f889134dc87a428ed24378e7131888ffa695d1d77c54868a49be6e1bddf0b27c14869ea43c87c344dc7f9fbd62a4dcf323af18fb6c909e68283567b0f27a910434c61f371aa7f8ff5e8ff86a0c82bbe163bc9887742e0b638f847e267d4362ae9)
(br 108
(br 130
(k 7 5 9 0x7f9b4949dc49472c2cda8f1064dc85a3c37a0cda49042cf4da2166d9b879cfe4a1d5133e872c750b1bd068113d0daf53a65223a4a6168f27a6f418e98992939c8d252468b66e2828f1b43786d3dcf4739de4a59)
(k 8 5 15 0x814848c8bd928bd22a7d24a3e81764a8ad34ea5ea3e6e0ba831ca1b47d2ca3c2f64a0ee7d8ac3c7a87792c7e52e91130da3aa434d26e1fc7789d062a164564da0a26d2cba43c4da9b05da694d859de4ae7047ba51f2374b94a425654d036cddd30b26c1fcd20de54cdc4fde26974a0e4af311f2828707d9b9064de3e0db0b43ca44f5061f683217a8e706d7794d20e4239e26770e7a6885063429f4214ee41976833d8abfc1346d575d21dc5e99474a3c369e6077369a5d363928574571b642ef27a1f552e98ac442c9013d454bc42c8c6ef07fa59e2f32e94b1fe5d26c789dd0e2b7110eef10fe3bb9e271d))
(k 8 5 12 0x1b6d21f63ef3292ef23e73c3426e489744dd06c18c8c1106a4976520ff2d9f47f9dd0ee50de8a9592f47d19449dca908cb1f94898c94415060b28387ca4828c1b49ca1b47d8acdd1e1442e9642ca1e7726c9985d2a6d283395fe164419292adfc94a82ff47e1ae917a8a83c5dea98e88f11d799ce592789b1031921a3eaa50e38487b9e27011e61e7198282ea45d221a3a5fee70da3549b0f0ea829057a8a1c3c6ad25d34b20a7290d27329525d31f3b8a4c7c32bcc86a6e3d636a93e90525282bd4e510d3aa6210d26d642b8de194bb294888c97779d745e925526ee5526e2f5ff3134ba50644c2e952832271f08f1bd52e7043bfc41b6e4a1a4baf510d4893d9888f82ba62a23c8105d7088f799031911b908e10dee789aa6027f)))
(br 84
(k 8 5 13 0x11311e5d1e688a343cce71cf418e9d4948758e8f52431d7991d23a95a76e521c46899cee1ae988b6420dc22fdce1e4bf3a44195a245aa2af3d8ebbc1d2ad1de749de624f6125185843b5425592084cddab117485d11e630ca3b95a757383aa0c1a4ca0693ca0daa4d09547975c243075174ee1752a3851e3d4db02ed347e88f2ed05c2410e7899a636504d523c4a8779e88f0ee47b84ba1aa7986b9c70bd68e513f87d21a1f69abf0ff09f92d7ee73ac748e851779d3116cc54868ef06dc24fb3d1b685bf41e5fe42d7f0d8890b39c1c42c8df0b73afc788f173b6e3a46d1d11d3abbc8eb6ce911d869de6d90d74c2daa89)
(br 86
(k 8 5 13 0xff3a4879d24248786d379e5df150798483dc147eba66223a14c6d849e443d093cb9c8490977ba62a8f11e0b737849052970920a917388f16494a45d2254408da4369b0505d82ba6620ea7907782a44489bc255133188f089a45ab2d4c60a20444daa40a4653091054782eb5522e98a9fc3243c89140c15ce44c8d38490a3e0e1bc3ac2c3bce73ca3cda36c424949648178c149f9b69d87f82b8417502414f28f3db144443cc743fe3a739d3151ce23af11118ebbe423bc88c35d28f3a91ad9)
(br 68
(k 8 5 14 0x4d1de7d28ead8570f21b9f62ae70fa3bd0d7384f414958eb2420a7d36c957a8837490f12afb8e90112a5fabf1573af46d9b212a577391b4344a8713f6932d85842d1f118f592414db23ef33a4405152bb9d7a6f1de1d30f47db603ecadb3050e21e6030d0da1b51e1b4dba3887b6caf15738ff2fc848bf1c61a82d34ae9019e90186c442463ef320aef2627f8e2778ef48ba61627aef0adc3602e7063389e2bf21e858e2db8e9d47783a45f0f6d85e9e30f0c9a6a3a78bbc8e8a2212858abfd2a10625515748fd445b657378ff1e70b1e64a4bf858d94a5157faf436de63a652455fe1c61b111ea868953ccef7f9e31d279a48886f1c61a534837492d3a505778bf0da144e28f10b389bc1fa639e8269bc3790a4f82bbc1f53d77ba62a1f4379348eb9c42e3a46d1d78afe02d5)
(k 8 5 13 0x1294147fc2482bbc94a0ae90790bb5747a1e4dd7e1e4bf43c87b6ca208f299e4da43dd24451d0919ea3ad52228d8a5a6e7d6aa6651109289b5de44477b844767a32642e71c2485ce5180c545f8e73c8db1dcd21c21bcd32b9887908f73974948739c29ecc61e8f9a47081bdcee1349b62a23b291e40def33ca3436cf38e9331f4db889a582c50bf21e523cc8724ae98883cb9c8f8ae8d8283aafc8710e21cea798e9110e53a4ea43a34928e7868e74acff1de438e9e66242c3fcdaf31d27920a74af47990d1f4f324aef8882b9f63a690d213de6444349febf1e7052689490d34ba4ae8d608570fae90debd0fa1c63a086bf2228e91147616797390d1f5d2750fa9e91b8e8877a86f73815e1f29749a62ad9))))))
(br 77
(br 57
(br 68
(br 130
(k 8 5 13 0x3fd7e71058d15fe58cf15fcdc0a33727bbc2797e2124d589112fc4449f49949313a4ef8acfc1449e6a83661a717490f21e43cf64f7a891b55de1ff1b3a4f31e6748f5b4cf45fa362525941b149190f4fdd3152bd6c535ea3d443479cae46719f830a867147937354279490fb116aa3b2328a4266e6377d1c22ae91e3170c6e7878b17f8ff25a48d493c4a33d77a9c3d537389298795721246d3423b2d0de4f48a79a4b55df0b1aa628bf608a6ab23f6621de6fb19e47888d5fb046a97a42c74ac67a17f310db4d46c26ae079ad879539bc78afe4e1fa45131565fabf1233cbbe7e18230682f33c478d243a4fd37a9c0c63f919151e3495f9c47888d3cbbed22926f282bf0e229e9af53c6371f)
(br 142
(k 6 5 9 0x3cb650d16286bd4f10f2ef2160eb0b0d991cf5de48c2ca42f558838cfcf15fc6c1690d2aeef1661627a755397e6db9c5e8c90adbbe173d3c8234e2f5588fd0c6469c57f01)
(br 136
(k 7 5 12 0x2fc3c97efd09e8dcb4ac91b5f847ac4bf96c042b74796a361e67e21679ac87917ec17fc3427f236a87d8a9310fb019688d95f969161a1f45667ad53c89695c10d9bdbc84a633f2b9157e435b6e722a266bf43e5a3552d95a1a0de6d10b98a1b69419090bd87cb413e7f0d53ba442e5a48e9a3f44c5fa4690b6acf4f24b46ac5496cc4969064b4d51acf5d2ef)
(br 148
(k 7 5 11 0xbd14b3565a526021fe6d8481fa3c96c250d7984251a7110b268a4cfc6338d35eab12628d898c25012b880c6de613d8fb55e2bf21a0eb0d799e247c1c6134d212bd7ab6c17a3d2348aafce24fc87cb49686d8a9c5cee9)
(k 8 5 14 0xfd1ea38c3486c6c5fc043f47fc36162fe024f29a57d158095f2be3ad042494e38d361a2472d09bce68e5151ba0c0423e3f56447c268e23ebf23e370d79895bcca2c54a6a5a12379d1e130d748b290d1e72d469c41161a25a8d3885941ba428e8fc8e1208fa3c25e62122cc7e174d7aac43ce5a4350b202e70ff7ebbcf20639ca9b0d0ff86bcc38bd5620536473f86a5b3321b0b21b1574b247f8ff7991747c4c5fe7ea1ac11064cc73d1c7fa0e1b0921a8fcb5d21c447e36f3038c55012bb9d7e3d486b0485c25b6bd1155061a27a2bc8e022170d0db15117969418686d8a9c5d21c48bc05e220c85c041b50b8aba5ded5)))))
(br 88
(br 54
(k 7 5 11 0x7543cbf21242dca6f0718d93f51d0b07f95c6f4566f0d7382733d5f91b7f886ce41cc242132d1c9c67e57798830ae710b4cf42b9c60a5507216ce241c25d27d11742c85b9cf3848e51c49fc34388aeff748e70868ece2e93b90920c28cc4918bf8e9c5b28d)
(k 8 5 12 0x1425d0eb0d25a4b61286909749eb0b2564ae5a0e2f38296d4b48fc24717491b0e21c6c28dcb44de1215e361c51b6cd35ea0ef47109a6b645fc6e1a4f51b27b33809f43fcd923c8a3649e2172510b92a5b0125251e126cc35ce28e8590b92c242fd1b38b65ea2d2f5273252d32d1257f92586c25d28d0f2524ea749ea364f514736612e9085b9e73370ae711cf013e887ba4f50f2212e721ae93aa3c87151d23a4ff84871888414af0929a15e227fa1ee521ed9468536125d3a42e8c227a34de1173a6b69fa84366b680c3c1e9b248d1743dd2284ff2030f7ac2d1e7b))
(br 108
(k 8 5 10 0x84bbc60af41ecea2b426cf456a1a758891d1ce305e73d469e47283e95a1e61a75888c15e8754a4f50e30d46ba4728729d63a5e88eb046089e1ca3893caf234689195dce3a474c541e427ca51ac188afc43cf643616504e71fe789ed0a1e42ba52e90e985c8c3fc9e7b3e8e945479a157a10b3e885368f7230f21f5d3153a8279e4395d23fc8fafc5f8f6e546ce21d2513cc8c474f20e24f0e2bf7288374b051b05)
(br 83
(k 6 5 8 0xef0ae7384f3489e9a4c64a47ac85829121e384ba0eae73bc7793c1765a1edfae13c8609c277c641b4ea3bcff49cbb091e6739de3d84f2e9e60a85)
(k 8 5 15 0x1e66ee721a8483cc15de3bc77a3ca6a1a20ed27920a4ce4b097490f474a68a1749b5cb232427f8929e61a43e0a415de17a8f1257f9e49393350dff0974cc42924d3c96f3fe1224b0943dd23551d46c1f69a3a6230977c5439d191de638a8f646d1d1ce3ce1a8e9e473c56422b2909ce8a9457f011e24346d5f90939db61e7090f3849b4435e6c14688da122144266e8da358204f34a35ca4fc1a50a4373afc60a7e04560afe6673b6e2208ac3e0209e7b78c85921e4738e76d842cf2e792a027b0d24a42fe36f346b063a4552347441cf43089e0b2f50f2e79b8ff1e50721109369234748ecb5eadb708424a30b20c39e16419d42788f308ea9122a42ca4b9c73b84da09f113d9f48f8c179887c2dce7912d3c582106c18c91f28ef309e60a4612304e73ca360ac5)))))
(br 45
(br 88
(br 54
(k 7 5 11 0x3950ebf17f3f10b7488779c7c1cf3712974c7cef3195c53a1623ee93b9151e65391b232b67795b276ef53cfc9194a27ea74a676e5438ef21a830ef1b24a86905494a29319cc3676e504a9dc77a1c861de2b2e991a1d4f3f168aeff1fe18dce4fcaec7c71748630ee18e37154fdde22a3bbfc1d616ef418694a447e0ae10eae913b9fbbd0ed5)
(br 82
(k 7 5 12 0x5709db96663d4ae4391b3eafc2b92d85a02105013b885c6cfa0b21e71922f29b7c6c3a51a52e1ae51ce2191521b29ad91720a79a2f498585545ce599cb4e28f0ee1ca22cec3aa1d7e0ae7d0749748621a4322ee53ce667147cfc4365a3ce361ca753550e1e73915d1b1f2523564655c86a1c45cee8d9d95b0ef6f11f578d9191ea8c9333ba34478d21ca833a8ef0d1259994f233ce7eff)
(k 8 5 12 0x4143d51e4152923642d1f84bd4fb4d0e23fcee21329252e92168dd360a4247520a799e4848ea2668f3ccde4a8d23e2351e1f5aa0b28f3546ac04f21f5373fe3623447cfa3b87792bd43ba3e53c148dc067f3d10b9392707d749bebe12574a3e7e56cd58fcb44b51e3cc4a51b097f8d98f92946c3bb667f0d01a9dc739c34d3c8ef3fd2a0e28f9687586879095b5612e90e9849432674d1e4e2d91fe708d947cc71b2927490b9c90b3d67a0773cb5491a171ba6bbcfa10e751e4708e1439293852aff10b48d4d418fb4049fa72d58ebbc1c25d3ca3c8715)))
(br 108
(k 8 5 13 0x1f43eafc79872bfe1687072c34833c8bf10eff4350a13d7f9845f9617495cfa15a869443c8ff439b4eb111fe0e57fc2d0e47cff39c23f0b949067d74a942730b7f9e60e3150718a9f5ce23c60c35d2bd07f88f88b94c23d460bfcf134888a3cf21552962329222ff23e42e6284bd4538831ce566233f3688360c35d28d0ef848ef434418ea46bfc60a3cf23c43eabe1e279dbe6629e86ff14a3cd831f08629d399186d246e58891f79cfd0e20ce7062bd5827d2f417b25369d57f1d11e1cabf21642d7e4f9b93b12115d9ec8d3743d6c46838d34ae4f7f88d56c7287747a964e0fb41235278f8e724a8ecec368e213c469c447c94ee5711a2367623a7943a9c79c7e7f05)
(br 83
(k 7 5 10 0x1a46d0da7486978c8c1a5e28587931821dea435d30b1d278c8cdf1f0fd4767a4a846a54ae0c927b059fc8de2ef1d2242b9d649e8e538573acda43a4a367438169e43ca1c1e460a327aa1c3f3bb788aa5305252e92821b48c9ea6994a2a8727a3bcba3c89e91a2ba95d25043c67a184749e25194a351d43c8e7eff)
(k 8 5 11 0x3a48d8269e5aaef10912584bfdd2415de1f4e92367495784bbe2a510d5495d23946a9292aba5fe1aa37778e926e0f2d5aebbe2a2fc535feef0797fba6626d0f38d8ff72a9486a4221c6a9e67a39c354f290bbc73909485de518a88711b5f93d474c3191654b010ff4295f3fcfa1f42ca128d828f14fc78c7c424fa325093bbfd2a40470a3cf23247fa3ae127e428693e882c2cf20d28517e479e486e78a89288384a344fc394e734bfd2b110425fe953487fa547973b843087390eb61e68d8f8790b2bf3cc46a9af585c14da0f220cbb0510d428fa1067d8e9a4848f223e6f212f182a3582c5))))
(br 68
(k 8 5 14 0x12d414c6f3095c3d2a2fc46cace2e90c64161e1b47b9f8631fa48c4165a7174c3d3f2bc3436851db30517a4360a58896c3c470b0c691bcc968f342ca5d6e1ae938894a3a58c2c23a715f8630c6710a67991bce0226e21337318b191c543689698e46f30e25887d0a2469c4af110da1b4a70b1238a871808574b501a2c75de8f109888bf2563a0f21e4c75b828c17e8718688e9b47b23c454f65706106d98c2d7ac17a84adfb0b20a2461a11b0d3c9c5d210936642109319462b370a6144c14fd0e22ac131c8ddeff0de1bd92528a5202c93d8c934838a3c94a2e6d4693f0d26d8ebc4468da9588a9ff231be1a0debf78852617054049ea164f65a4153d0df0142e471120a9584b4df0510537a5b0b09182c8e9248d2d0ff319e66610c7136c543489198c6f3cc75ded5)
(br 108
(k 8 5 14 0x1c43d87b18885a0aa572888a32ff06911dcb292031d609f41f54a48cf60de3ec4447931475237f9edca1053a4f6ff07fa172972a3a82a3d828d21e0a2711dc3bd152b98dfe09a692c61a16248dd282cfc7290f1630d21f6d388e54fdde1de72ac50b9bbfc1ed4af1438a121e0e543c2e6ea50f63eaf51e4449ba3a534c11687799bfcf107b30a3c1c4f6378f10f661c194d1a6d17a8892324af582890bfca0c1488888c85feef0a0d6e0af36090b222ef20a47bce128516274843a3a6909a50cdab11ca4c4f326858c54a6c75de2d7f87b0f6b107b3a4f3178474c2c11df3185a351e79)
(k 8 5 12 0x82846ba6461d2691d2829b67f0d0614f4d2428849a43ce7a949b44054a6f46bc4488c9428513e8ff0fa79a3c869be161f4479e63a1b4255fe7d1e2213337f8fa850fa6f0e13052212370bfcf14a9dcd20f2770ee299b43c88f8b8919490d79894c15e2c14681e305385432308645e6e10e473f2164fc7ac2c8e3250b1ca4a472c96b76991bfcf6c511a154fa3947a9ca42cf68d0622c8189edd27d47874ccc1dd2a5bcef8e90c4391a9c838c7418a34f6e57f87710f3e98c27f253b93f7990f235cb0d10b77838ba49fbbcfad52122170974869235ca52c72c2c7490cee43d4b297094fc4a9a4748693a52a4343bfcda1b4f309a3bcda3bce51c2729dc709ec5aff0e13b87d1748eb862a0ba3123ae13da3c9f85d4789bcccda4dc91a7f4713f43ccdc21f42e90b18cfb150ee4ceea6d77b54f2b1)))))
(br 109
(br 63
(br 82
(k 7 5 11 0x87ca505141488f3869ab2d14f1b0e74b6160c25b11ae7539050f1988f53c63a43e533f10573c6d127b06948850e5af535479a5b0d0f34b61a6acf56220a22f31329314b61af58586acb485c6c8da262a3d46acb4748ae858651769a3549eba45da586379a4417a718d8e91eaa99fa265283)
(br 83
(k 7 5 10 0x21281939bc17b094086d7889da261ae7078a34da1a42a8d26544a0c1112acc5ce3a498bc62e7b1ea8d9e22247aa06e61298d9941be12813a44151d46662f13dc7c3d6a63d494bc4b6115251949294d1d63a94bc5ce1a43a86d1d60a0da6994bc5073f)
(k 8 5 10 0x73aa7090aa39e131b09283ea0e7e10c6d9695dd228efb4b47b23a8184ca421ee18a9092621f63f1b58832bd41f5eb1b0da131a0c6e2ae1418949418db848a912d54887aa16891ea3d636226168346aa47a9ce588693f4849d2b12363a4f184c7d1239cb1123311ce1d52242563070d529836a04be425051fa5060ae920a8ebc6268939834a44448e936ac44a494bd5130b418bd1d23a57b051e31d0ea39c79408f527ee78db147a8e936ac412af58d8e96ac2c829e212af58f87896c5eabe474b6f59f8e93d65a1b473af439e3a96c1c739625b5134d162789cf3f84ca4f6a1)))
(k 8 5 12 0x871aa5289eba4a544846ba56239c7a98aa116f44a9431542579f9ec2448374898a530538423e82a53377aa84836287aa848e9d2204de951174a5ea835887891a1e2951e33db99ec25491378a1bc44a8e93867e5f3dc7d4e5b0a3a168d1063544249a3f4f585a35128754821e3ee90f55ea3a23af11eb5f17cf626ee910974c7e168909b8bf3f7386f2125f7a9114746f43d06c524a47cde425d20db2d1d26f41ac54273))
(br 65
(br 125
(k 6 5 10 0x2e85d092654a9ec9491724e57708574cdcaa5162808ae23b3b48e66ef03850aa580a2a047ce432ca63b0720a2536f0393e9965aa5017652e1839294154a19512f50a1368711a48ea0b5752b95627f)
(br 133
(k 7 5 11 0x4dc9ec6c4692912a829632d9b832cdd7e11a32ac482a52e911b0d0489966ebfa69fc1e63644496c6d425fb04329373a8938938e4ca0728ba4e6596ac51e252435059bd2c5661a4dc9ea52f58bafc368d258a8e154229746d4789c9ea8088988a2ebf112b132cb4fea5)
(k 8 5 12 0x475b294cfc58a946c85d05d8eb654a8f0e223d4a4060e414acc067ebf07f52894c758a11ae905d3c63aa11257488d82982a56c8ff08120aff92a1b3f11e087298290d4a50596a95624a47f9831d1410daff8e8e95483fc699ec7492a0a7f3054ad907fa567e1d32923a3fe52b7cf48690d9283b0c6527f27a32cb54ab1a596c5888d2c5124747ac141e63a3fe0ad911eb150844bfca58f2ef5388eb1424b2932ac45708f6291d0ba8f6c82e92d4950d32a3d622bd6cb61a454b643fe0a86ac4589373fc34ac4ca2c4651625fc369a28458aa42c5427325a242e84491b056c85b0ba8f195621a51d2fc968ba08d7ad2c5369270cdcb6b18ba94ff1b)))
(k 0 0 0 0x0)))))
(br 77
(br 106
(br 88
(br 61
(br 63
(k 7 5 10 0x25a9fbcc3492d0d4dae90c97983c8593ac35cb372162c88bcb5d225c3d3a836bcc72c34949c2fb9d9c4165ca25de606d1c52ef30b28d82cca67ae59dc048489ed7e7e0d24f06a6d4b888c2496d353f12d6dd2c849174e8a52e888c5e5a6f23e0db2d6d86d7fa5dd21d45d1548ba172d09d0aa59af83cc246936cddcb25)
(k 8 5 13 0x247251f61e749348de4d0f31c2798717dc751e5d09d9e76f1e68cd1c749258b9de7e4963e09a26f479c924ae8e53bcec8f872cee17257f9b44192539424b84de1f68f14292c7e9a47c92a3f0123e4a64b090a3a774b729c31d12528f3b74c667e5743686f2327738ba62a1fe831c2419bc217258e92194a3e469d125749497283a4bb490b3010bd2cd6c7289fb963a48ce17d90c508b2394e11cb1d91c2d1e730511ce9e729b6144799c51e1d2710e28f56e7e1c26925672d1dfe2527113b490e26d04f70b94729c2ff1fe8d86b1c31b0e23a8fea6494a11fe759ebce3e97))
(br 75
(br 56
(k 7 5 10 0x1de4d12513b4994a3c445ca870fe1d43f8ee6f4e86f1b44d0db259693b4fd1b063afa3e1ae7125868495cb0d22a72c74de1ce72c348ed0d0eff13a16d1e0e6830f4d23a909212969ac278db6943899a3f2d2670931bcc8690d749254443686d96ba68628e1fe5b09435e6db)
(k 8 5 11 0x77bcc3cd1f2685517aef3598c14773c249a6f0f34190d2224d44a4a2233b1d27389fbfde6871fe778439da8e83298ff23b111fe77a0c92690ff998ffa388f98c838d8db04b99a0c25b0d5291f7fa1de622a74b9c3fe4a6f0d27f8ef31a0c778de18e7689299b424b3b05192ba42085b41b85fe2743fa4e417390d49493a524cd3f9292527686e96d8db0c92d869209fc8e909929194368e1a48ea43339ebfc64c7de64a4ff11f7fb849d92744b9c949fe23eff7092749484d1dcf431de3bdce20d1f7fc6ca0a3a4f426d1e0a3260223683ae87fc6ed284bcc92092ba6126f28e738f31f8de5504a4d723729331ac898498d1e75))
(br 63
(br 82
(k 7 5 11 0x3a4a1a1c74c5c869d32911f3e8d2a10ba3bdd23ece70ee13d130135854c7490a74485ce15cb62429d279f4729218d91b3ec34e21d31547414dd27d2370d368e746c86bcc1f4e28d95c4187a3ed191d31b3e8f31e71b868fcd33b1414853a3bc2dbcca91de739dcba39ca5ba4d253437d2c9b90eef23646e1634b9c9fa6e3a5ce43bccdb25)
(k 8 5 12 0x17a7f92510692ba5b6530e23a525949fe51c92ced172bc6c2e90143676424ff92bcc7292d435d24151d77886a5a8d9c48ebfcdb9f8ef508bd1fe8091b389b439486cfe524365a3ccef8ea1c8ea36389a676890e246d0646cea4e4da8f896c44c927717252a393a4e6121f49d43c2dd20b652e364b10e26e6f4e86f8dc2dde4fc4967f5725a4952d4794b9f8889b492bfca48b6d244dc867538d1e364b26e434e24f51b7788d9a4a69298dc264b0b26e43494bece2809257f83ad142e9a5933b7389fc94434e24fe4b57099892b9e7e3fab845eda3f125a6c240fe969d2532da1ba5b715))
(br 57
(k 7 5 10 0xe2571dc4763639d1b49ca66f0fa3a50125b2537a3c2fdb6106bf3e848dce2862e634788d8eae91d2714041bdd20d723147858fb91d5dce8f28c540e90ff8db96166f419b436de627f1b0aaf32b8799238d95ce23fd5b1b61cb337f9d47e202406226347911094d1e130110d84ba48490621a80c6c8f91b94de89)
(br 39
(k 8 5 12 0x909237786d4186d3bd126f23e3950e225b62164edc2790de3a50e9d0e20e33b7f9b6a521609a79248db23a74a1e76891fd5c2948fc55fe47c6f1298aa767127e1b64a38a1c9f89fa754a20b2536a0c3682d9b4e289748748daa52227f92d1b4de8972d0c729093e8711f5121de5904264a85c8c465c3157f9c53a1c31502dc75de42ce18aa1cf28f0f24ecfa0e938cec83117b4a1cda25b0b24642c6b9d9f404b4e96ce28f0e225b6936a1d4a4fc436470906d849233c8a59687f9e46d43924968aa23a873cced12f3)
(k 8 5 11 0x11180a24294c61fea5418ff236e71fef34495c7f9153fcef3e9dc4e8e9508778eae73fc7f875388aba749cc6ddf0b8a88f8e99394e461c5010daff0d61361648e3ee52825eba48d9238fa16ef449bc7f8ff9f93b0df0b1fe2b0e77f883448226163a666ff9d8feae19210d476673f7fa244fcfa36a95e68706b25b0b3792543484a749d9f6520fa8b98c3895c39cf23ec4415dc23be4aff09d778630fb4e8fb2991892c244e5df3f7f9462a1cb1d4349693a86cec2e93a4b5ce4b49d79c941c49f8e2e99d9f54a21a710faef2845e9230c6ef3eced128f))))))
(br 128
(br 67
(k 8 5 10 0x23b3b3bc436528eb9c22e7622a7f738fd13b1f799df211e64f4ef248f31571df3d3e924d6c117e50e2a1e66f4b8c1213331df3b27679a2cd61e70d116496d2495ce466764ecef28645b9e96c93f9c45f86d9f93b8a89dc54b64953b13bac9b473a77154e856676711e6277593d9b451c5d9e9477087b2233b72acc24ae73da77153f9e44f62227e8e86b8fbcc55e1627b597996cea45452864b9cabb961a2fe232922227ec939e96295119ec767689)
(br 95
(k 7 5 10 0x215664b88ec6d3b44d6412e449ac96214910de9ca267b2302ce4e6faca46e70e68f844a36738b837acc4fcae73738c1035c249109e799282c93b44db44ba467b2379a341e71d1ca79879bc63b193887988f2d9c44791b429acb21492d89dbd9c43cc9e9e872b9ef66b448274397991b072f3949c64aa5)
(br 144
(k 7 5 11 0x1d46492e51447cd6973d90d23271529fc0d67ba38359654a1e41ee7a9d28e1ee7a12d274b9d6468f2121fc97648a517a48da51649c9128a3254b17929bc47c9dac89d9f44ea5d924754a1ec8ea962e09ea7cf646f1042bcd2e01ccf4d6236839dc2c8e8359667af352bbc42515478c93789ea2a8f1926f4e864c54fe5142c83fced929d22a4ed921654a8b358599bc918de3f9ecf2e7)
(k 8 5 12 0x48d1e8d0ea48dc223b257389f93f92b9cfe7b12577939709393962e07f8bc95ce1cb1723ae10afa764b39919bc22479a451e10a1171d44a3cc61698cc6c44b9c4553b170fa4a4c14891323378488e4278f322d665911e1e2ef8d9111ce948e73ce4688a3e7689468739163cc31a2d0a590fe39cf345a254a0e148ce457d2325044a764653e4a2452e8f09194859929fcf63049d2720fb2344969225ce8f0ba3cd82449bc9f91d92879c752527835c94de164af9158ecec2a85d2ca3b253f9ecf33d))))
(br 78
(br 61
(br 143
(k 7 5 11 0xde2ea84244244baa178923728971b6a0a85d2246e50fd789caa126d246d8e19e87ecf4877292e484709e47097542324973acdc6d9d23a5ca3b92e25cea7106d92e750c9424fe27a6b4bd7de248c8ecf5ca52c6d92e752470b0e5388d62386b4bd7dd325)
(k 8 5 11 0x1e26d1e2db09d9c632e90db4b9bc8c9170973aa85d24866e13b8cba4e221c09f638bba64a8f03aa45d22249a0eadb13b12e421be3272ba4e20a2871e25091748ba478871212519fb6e4a7f0389b4fe48c91b6e4a4f4b7c65c203fd7e4ae70afa7ae73fcec2e8710e32d0e25d3f847cb49f1712e53c9d8838cd1c9f2374c541e656928495ce38492944f357478e912574cac4944f45ec969ee991a3c928878493b1c491c95d21c44ae435d70bfc9e53c9ea535f06f949c41c3373c8e3190f21e4da485e64ec9db9c239235f0a536e96246bf3d748794dc5d0ea9172c94ff0b))
(br 67
(k 7 5 11 0x1090799ec843ecf377c742942951f3b9f86d60c6426f093bd821df1d44c2c1d4c150909192f126efb2888bbc47d8fb24c2513290f112ee9a49533c66e3947488985d24909b63061737ab8509e20de890ea977ecdc286322243a89e977e84bc65d2ef79c7c284ea3c4da3cc941de523fc749ff0b70849632e91d21fe1fc2dc33d3eeae42c44a94929deff06d859d27793d1f15)
(br 55
(k 8 5 13 0x4257ef31ca5fc8c0e7233c57f191ca39ca50e527c8d7e425b72514248c1d4ff174183ac5c52c8490cac1252d45dc319389232731792ba425b2b8483856671071599d6320f21dd66e90791e72d599830992992384458e21263224213e92710e27792ba54b0b1c26491d919b63a49cbf5e647489324b6246ef0e2e94b891c749114a5b23a97be87ea25421b4728fd7987f38acc1c4d6973a86d94a29592f117ee50f348d2e4e42d8fe48e927152ba64b1f0f27e8858ef25738a57784962f290ea42d179291741b25d315)
(k 8 5 13 0x6b0977992170c65091253f835c24da4bba44961225dd2db0db11f0fceee91462a07e35b6d2ec91124b813ce2977491f079928979684bc952984c8d7e0b392c244496c225d25fca5ce1193c89774a3cbf12e5fb9c2790903b9b5d3250279e5c31985bfc9616448c9e8f1093884f21671598710e28947ba43692308338bfdd247c6d0e249492ca6132379836bfc36894c249f2339afcae1f63c45fbcc4bbfe4b0942c748ee0f32bc94e71f6da34449c220d3b4648c8ae8f84b94bc57e4a4c9232e19092511da183f9c64b290c93fc7db611e6d13b7784f0968f0fe4a772249d82b96c2ba0c11f33a2a9b3b8c816d1952c2da32574ce9b3b909191de2a23439d272d8774191f2668f96d1a3f10b418ee3cd1e20cf324e4fe2ae73f92c1fe8639d270b68d22a8f9dc7e57929c5d2a5))))
(br 68
(k 8 5 13 0x6fabd2448e7a23d7f11157a48c94e5fa09e8751e12f30d62135953c1b6b24a4e28f8287b1c45b43b9494821cf7119688b0de22db643d6e724b436e6f113883d9e41fcf68714a889c43c95743a0dca20caccb44590e5f8872fd073979c3445c91949394a44e68f0d11b3d41ba43a51e21cabc163a3a495a369b8bd9692d60a473d88bbc3686f0f687246db17f2b0de0a55fc6cb61a45f95c299b4ff3715f3f8bf95d249a5249694a4d2523791d88cac3684ecff296dc34e21b4258da83749231827fa830513d74a94859fe42c9e8777c541df234b8713bc77a5cde0e92d9bd4a39416934f6212ff0fd3c66f3d252e50fd9ebbd0e3f421e5a4e5fa41539729053f5e24d1d25290eef509091faac8f194cf4504f27e88710f290bf91d25ca2473d789343a46f7f91d4345579874a34b6712361ca6b27a793785b43bbceb1f)
(br 63
(br 138
(k 8 5 12 0x11b41847cfe6e1ee3eff111928b625b115f8a5296426bf250da236bf9d843afe66712be4cce22950747858a512d252a58d9bc82a1c88a4a24a38cb44965b11379ee2ee911b259051374b53d70a948785bbc3d94d94947968c951ca3cb53b38896a95de2372d4a4748e9968b0cb6da71868afc852d25a4e61a4d0694b54a4767e29636ef9e882db53b21252abe7b0afd1e0a71242484484ea6d3d8ff25357438a55fc34a3921b2bbe6e22e1d2c99dcb45f92914b3b74c6c4f4f63a5de14b394a6db3f2524a4bf9b87fdb67f0992b9ca6a5a0f7294b4e24e53b8693b2bb3f2964a1058485b4fb3f1fd5c96836c949693324a96c26d2714388bcfd4b430753886d0d2a5929edd2db)
(k 8 5 12 0xe539d370d3290f25e472d7cd24d2f28e8e7394e91c92d4f6b20e18ca426d7fcec36ebe4f5292530d73821cf48ca126d1197fa1e6e751ca1b4db08e9d4f2ff7383d2423abfd2296c94465099b89e9bc9e9d5fa27b370da55ca39a67a1253ccf4f66f0e28c879929743aa4ec9798969e437c7c3a9491d48fa3a92d7cf33d0ba11cd21fe695ccf687728649546d0da424ea28692174f3250bd0df0d3aa527174acc484e5116f3868870f6f39681a6321b64a8b232e51ca5b47b26cb6ca0e91ad5285236485e615d2d42879934f6699e896c348ca964583ecf636e910e74b9652a5))
(k 7 5 11 0xb31668d1fe39cef0e73d9e43db949593339e4b0991888c262a8f10e3a40ecba07749389214345d26bcc3966e9e871749ff1b3782aba57e3fc2fe364251ee717e4786f3269ee93be2a8b0de0e788afcab9371533d73bfc43bbe2a5b))))))
(br 121
(br 88
(br 75
(k 8 5 13 0x6d17e77d9ca1046c7e361846d4e95f4fd3310e275931f96c948e87798c7fa0e363fc8dc7e1a07f671061924a8fd1b253983a84f4684693dc23f4e9c492888d1c958480730936cdd3a03a4a72d3686cd4ce20b2751b6809114065b25399fe7e46c50a46730d624a49501918fe5313cda1463a9d8f91b28e30a749e8597aa1a42484c150d26edb28253c7442436a74fe8fd7efa709448e9194753a84d0dfe7b0f618c2226b9285123a59809ed1a1119d9ac56488893013598d1216c4ccb68d0ff8e86cc74b27b08d28f099998ce2424ef05ea686338959223019ec741ccb231880ca4d9b0c940969d4744ecce4684c34ea8f)
(br 63
(k 8 5 11 0x2743095c5f83936e5a2fe763650e7112584a3a474472b9743a886cac1562337398969b5090848eceb0d12a0e4da9b9ce9a7b0f640455388551ed1e1ec849de8f50a249292588a3a8d87b13739ce21ce9b9c47e3dc6c4ae223d87b92cb61a2bae706113e0b3f24a152713ecb49b811cdc929dee78d8388712edb525968fc7b4782e8f66d1d23a486c8632710e9869d490855a992126f27278649b35f083193a873ba4d936c953aa5)
(k 8 5 14 0x27e7b0aa9f835c257e6d1250af054743666e6d2464fe8f0924648e3e092cfcdb5d2471d389e50eff0f6494bf528528e918db67e10e71069a3c24da42c8594e713cc34107233d891b64da216a507acec9183f52a34e26b5fa741e69a1c47d0f638a754a448359c4895f87111d233493d8fa310e221d4a3da7451cf60c287119e6468f09613a7113a3fe767d5287f9098895d123bc274eaa52250e1c4828fa630ef7488d4cc4e9ff293895c439ac446760930121c46c44d642c7fa2280a34f20798e83f9da348898ce28904543843a033b3e92d25b0b0d6998fc1f6be8d98ce2a54796c3889e0e2574691e0e2174714685d31afcda088c757e7110d474e29f85ec04ea1434d09bc26b7110a1a390999c8cc68f4485e842692a115f3fe3b5b91a3cf673)))
(br 82
(br 78
(br 146
(k 7 5 12 0x1b21d6663fa3c8e8bf8088d8f9c4246e98f8db23e4f309ec232909330df0b749c51e46435a873f438f1165161bc859c437b244a47b42e3248dea4cd1f119949c5e35d11974a42ef278f11b63c5218c84f2167392c73c9dd2713f97480885c35019ca332d)
(k 8 5 12 0xd921670ce41fe4bc8e772121645c6cc2c8f8831fc89909ee6e4ecd906b9086b708714b9ee47292423890b36c10e8b85d644797e23e87276bf8590b25c9fcecf7297a92913f94afd210c190a2e032d139738f6272e96488c9c4c90fe1070b279ee9a3a438b9c3f84f44838a5cc27b29a5bc7522c8c9064fa388b96c2eb23047f2464ad7e8d06f448c2468e93fd2e54cfe7b25b1926e1171f96c2e530d2024050e1eb3913d80c657e272f56d8ef3c4908f16c8f547e721de618ca1c919239cb6ef630494a72f59682ccb50123ef11437ace49d8bf9993d80c64bb1d))
(br 63
(k 7 5 12 0x11b10a3db641d68e29dce0fa29e326142837c6c4a60a43cb42a64301388e93dc343a5b22731d2a9161cee92fe36092b66368521a495b2e709fc06371d0fbc44350549e5a4947173a8e20a8694292cb6b62242f5ce4dc92cb6b7210f538929929293aafe02414bd0d6e70d673c75b224a476372124a46e3ad91f8389acd925a2eb9cf68f)
(k 8 5 13 0x2fe1b3b02ea168753c9417f3b808919848f6ccfc20d1f0878ebc54e0c26f6cb04378a727a5fc2c924844769ebf0bf476768947cb48d813e5b0b09d9c65a8f44887035b9e1a21cbf8ebc446e1646c2a69e2257a6f072873592d11a43d8e4a8f8092523a46b049f8c147dfe8724a3a41f9ae364767e8f6c96c7487b0f6e910546a1a8ebc63e23442b05fe1cf0d1831d07b216421ce859e9119282cc84bf3aa3e023fce908d82a3ac16ca5c47cff6c8ff474468279a46dc7492635388ec7c42e3f0d11d6cbfd0e2167520a1a4d6c137880c74368869bd124341be7a86964ea1b418dde891de1bc1798cb275a6c2d1e8b)))
(br 100
(k 8 5 12 0x2b93a2746927a1c7ea1a1d4309373a9bc94927829d2573f85707e9f4ae42c8602b3009cc67521a46c25fe2365220a75035c6cea1d516691e28d8f8734860218473ab53a971437f8758f87f3fc4bd0d0642c82c7dde0ea57388459a47542a2424b1f6291224285cec92925949258fd353a11a25a5164b2330a750e18a4a64a6f3989546d1f2430109e1acea2330d21b3f27f011e31f30a752e3144a862c34f26f39c10135a24485c27925a744866e36d2e1e35f1299f91fa6cdc97828970c59b8c57393a790e71da1cdb869d46d90b3487925262d34de3153f7389129a489d44a9bca6b9cae40462d346da033f3989092f534ec94fe7b)
(br 94
(br 108
(k 7 5 10 0x4651f459bc4a9fc282449bc9228e8f9bd16730ae23e4f4689ba2c8ccee42246a72564ba4648c8d9fa167aff27e4fce28f09d9191113b23148a7247019087fb048c9c60b1d11e2cd238d8474e26f0f7234e9090693da56c325)
(br 128
(k 8 5 12 0x8b0c12d924778e69723a39c8c48cde85c343f87f2e844d7c46676c125a9c9135b379194e6469d266a393b49c7ad1ed29f873ce646097af9ed223d43ac2450509968f591d8d128f08da2e122374123a9dc8d114491d4948e8858d82bc6e7689aca5421b5948891a3c15d661227b92d6632109ada3c458f612d2a475cf5923a27a9d9ad1f2344c844e925424e606f4e846a3e6f39c8cda2746f10a5b222379fd661fc489d43acfc35a22854b90907148a3b3b11e27b1d8d9d512bf)
(k 8 5 13 0x125464db06b918fd464e2bf0e2247199d91692ba4425233683f4b9d404ac6ce64ed34f6465254750d12a12475449cc9b89d449fe9e2142569a8c857749eb1b0ba465824651d91a75de0d27f48c42a5dfe2464949748d3aef05718d2a25db60c69791bfe66a702ec663622d820926f10a235d23052aff4b90d3043da1b2d918a0a3a7f2348e8973d924a991a22c97a09259190d494ac9c32d15996a5d233dba425cea2fcae56470a1b5f1c26d17f1d3792112338ba4f7194e8ef4345088baccb46d91a3f6ca48e3b390db7a8a107137a2e0a116db1167186d04134de25c389bcd21fa4b60b375085395d1b3ac85131f26e7787513c73a251e4dc751ea1d6124b21215cd2890bab33f87f0bf0fb0d3faccc126e5f8779ac84a54bf96a26230b)))
(k 8 5 13 0x13c14f9d93d1247e46a7050c96124246107f92d0e529d1475985b2848b8f8759f9237f83ac051e1eb3739c279ec3a87fa3e7b30a5c4ba021b72d474c212d3da3a4f073ba4c2979ec8d3ae112e5f8365de978e874a3c5393fa491b8488f94c168e20274a3c46e7e4246d35afc5f893c6c8d8bf2bcfe7b1d9182cc59974de571128f11e28e6f368790f26f3d8c54fc1e4de75449cc358809ad1e9712e2ccde8b888ff0f6c527613a4f13b3f3689d598c512e735689d47c2c8733c8799d9bc7e88c9e58a53bfcf6237231231d6025910b404f60eb01919e51f3d08b4e94329c4590653cb5eae9708e911222e3e0f6977fa9c9f9095361a4582ec144fe126095c4deb61824d24a698f9bce6c5125398714b90d07b92c7c7ab849a748e184a75b68d)))))
(br 109
(br 61
(br 63
(k 8 5 12 0x28453cf48a9421d44ea9e7b2121e1cea73acc44548bcf53a4161b2d0de276be8a836d0d0d858f109d2eab6ff9ec94878739883b1158bdfc538750ea5d92cf67e15436d144a9454c450bd43a8bb25bf92c538a192cf53a4fc27a579fc3ca196ca4325fe455c247442c9aa108ecfe2b0fbc84762a43e1642d7b31216869e3253abf40a11c30f39e623a64b3fad9092132516249612e9a1a1a1cf5b1cf251cf090ffa18e13ec62b9c8c831a48e79294e7f29434ae0e7628e11d3253fe2a464e11cf5794cfce711)
(k 8 5 13 0x83749fb3f1e2c1049106e97f9e4124e278a123fcf26f0425ff1170b144fc3113f92bfc9492384c35d2b121a3855a13fc9b845ea8485c3dfa23ea3ca447e47451217f845d0d94bfc922f53d17a70d161e8317a3b88faf61e71748e912d2534374d164a9d26e879e224b3f1d2b11190ad28c947ea3a22b194a484c74ea5342d3164b439fa9dfe19270b148481864aff06b435632374cf43f4e94967e26f5b87870b2428a9dff1507508ebc64a61649824fc35c3dd3294ea5c3e874ac61e43c385292690f2ea7448dd2b10c5a784a9c27ea761e5716244542928e713ae9878f50a262c96af0b1821c29d21e9574c7cde73))
(br 161
(k 8 5 13 0x6f8fa2d2d22a1b5158c8589b65a495cf3f17ac112e7084fe731527e892144c53f8ab85fa14e3167ee1568b105292f3d53c6482c7c9c90bba8b19fca45287f25d4e4fd63257490560bfc4489746982192e156890a527114a2956246d2c8f88990a634122e0df411830b90bf44a4e71be423063f2d12e528973091758a668f8c11317fa96160fe4bce54594c945f8c9968122389d4ff29858972521291f9fe2f4b2532d58c55d29d046bf62e14ac1192ad8e8e911d56b249291d60a965245d2512e56c744760a4651d46cf4828e756ca54e11a4f48d82a242757ea52b4528a58e88d44b063ef1)
(br 171
(k 8 5 14 0x3f8c542dfe42c7fa361ae70bd448e18a89d1e24e91d85a2417f395e90d27ea0bfd9270c54e2fd0f1539291fae14e89d1cc3987d4ea5c4c517156487325d1aad21a10e53468f12227f24e49cf11ce9d3f9119fcf54e5148790991c344e93b7f8ff0ff0d99c95624949e8aca964a9d10692923378a53fc3413b3d24e3ac35123f8582c68b2348445cc453672a0829d2d2353c3452843a761606f859ce472524a3c54e2547144c163e2469fac4588732768b21f6364c34648c92961643cbf13b1f9d491a766f58a762a10b44821e174d4561a0535ea24e68b0bf8a8bf5289714f1f14a2c52e3f3a88912e61438b12242785d398ac49562454bd4494cde9d09e2743e93c739fd0e2c4ad0e64e91f38d648f8839e9f47f3f94ba41c50b5e8834686d1bc85a948d4e88d04f46a75e2c1)
(k 5 5 9 0x39c70bfc4593a0a77fa2c9d5e8bd090af48d7a9c512fd11a234dead11ac1))))
(br 115
(br 116
(br 138
(k 8 5 13 0x8f11e55c9791a742470927b0d0de2ea76ae4b4274de48d293a86f9d8bf399f4398ef1c4da892768890d2743867b6fa39fe36149adaae12985d24e612d4ed252f230a69d4ba21349224fb1127625ebe1c43a9fd2d07584a747796f3aa761dc3a9cca27da4d1d1eb10ad948af9ee1a1c23865a7b4e84b9ec4590d96852e524b9ed3b0f3791b2164b692731c23d8ee9d10d21b2d274f638636573fb244967614e29e168b8680ea599e96f0e3395887170a3c1d8ee449ed3a1c33f27e3bd3f4bc8c1b662416933b27e1c3393fd1e36a5)
(br 146
(k 8 5 12 0xff27f112464b91b274f615af48da948d93a48ce61394ea94fe1439fbfc91c6ca643c2468d9ad1a274ea9705b1d53aa547ac42f4da295161fc52a3c9cc2422c75469e5fe1e61a1d40e68dacac458a7a7faaf232424156222d213a88d24eaccf692a58d85ece45eacc5e9923f9ec27246cee713f8166ba8f2471b2d88d29a8d9fc479398dac692a54ec2c889234e89d14cda46c9d09d8790c4ed0946efa6f03da74db235e93b13fa6bc482c6c23c9f892698daf41d4b29d52b6459895a1ca647858bfc2557a42cf146cc4468adce5624e617238d88f2b6a288dabdb416c0b63fab9751ab30ea4692311b5947a5c4794b878913f8bd17b451552e7b4e95711aa2d6cabd7c8d8a2a1eb60a66d3f8d9192a2a74f74328a19345afd267f29)
(k 8 5 11 0x2871b11e8d88f77cf49e88f8883d91ba3a5686d942c8da862369514538d0db285a7b2712727a49e128f58a173115d888953c41c5fe978d89eb6498a368d4587b0f695097388f68d06d88949514e2b11598787544686a79fca44845057a48523709ed3a3bc8d8d92343c8da9c11f238488f88838a3e3747588b12469f93f70a9c4ee424fc225624988d0e532d246ab93f8d8accec93d1db22941de4341127a7ce6165058b12d919579fd9e521bc4798ca0a5a3a9274b6767f2462949111f2746e730b091ac68a24f5f12eb19cb649fa8e5b4218ab4724672234469628f96ca6b646c4fe36485b24fc878f68d94db47fc2d4f0d)))
(br 86
(k 7 5 11 0x7b11d4e9117fc2c88a5a4c63b292921ee121ec4a909415e214d1c5fe9594a5d4e0f33d1294bc158a48c9521a870c59ec441ecf21ec2da5d0f1d6ca343d850de24ea5c7b9491d8a93111d4961246c92d0459ce61b0b07b7886f1ee1250c7d91d78a1a9d43ca4262753f892d7d0e47486a4b5f84c5696c9)
(br 136
(k 8 5 12 0x4543151590b245f85d27aef2fcae4946cc1482a4b5d045a1db33d7f93f0bf85c6e1aa505fb145fb66564354e2fc4ba16a705fcae0ad9315fe8d1121c30b3c86f14e791121bc969354e956484a9bc05146a9d2aff4b85095c969093991d4b4a6c243cc3642c921a2e8a11da94fe7b05faa486a2a43c8b80a249e86d3590ed9528404f275202405126b11243cf30b0d9778793164a5b080a2438c14d6974680929ce9b4984974525de3a92d879f482a02202530aa631de5b468712030f9690186a243660a4062e3a8869c5252da941c4809d61a25a4b6026b46a5d628f)
(br 141
(k 8 5 14 0x1d4316466b1de24a4969a98c74f282c2c24a25c2cf21e505368829c43ca0b3b4496c77a0a970bf8490d20b291de13a5d2fe4b0921a82a2616246ef2fd058a838d64435128aafc38a2b056caf494a1a28e4c6767f0fac5082db56fa3d24416da1747115c284c673b78ef24a5fd5e464c525262929fdfe518a9090e7472132322aef10543612714488abbc82a2a20a8ad1eda869c44147f8eb099e8ff94a2b254bac45260a868a4c150da38e54145896f4957f0d8593127292afc9cb84a4c162a164490b32522ab126e292ac9b64b056ca948287b242ff8493924b09859314e49283fcde8e2fe47098a87f12a47d652326282bfdb20f182bfc828ff1fe7584c2cc517e22c7b82b651a42c1fd2b15648779f453c3423e1b210861fd258aafc858bf484f14485ec953d27e6b6cc154a85)
(k 7 5 12 0x3cd5c10b43d5e466d105131414f679859cc253014250535a5c6ca620d7019190d24215936a7647010ded91b21fcf64050b91c26fa4052936442c7f7fa47098aaf43c90f9692d869578492d25280a744a5fe1ce47098a884a743b8de4a491c24d68d292435ca48e12754bac42762a78896ac4274bd484d625a5b58c04b206da9c2c369ac78a75b2a5)))))
(br 127
(br 88
(br 116
(k 8 5 12 0x750eb3d094a8295aec444ed3a4eca79e89fcf48fd049ec8db21ed230f691c7e8a28a7b0573d8578da9c44a1e1a4891ee768398bd42334795a3e3641c6568da0919276bd47e622867d16d3d883a19b44a88a552864ed7a2f44fe876d6c8bfaec6c46b965227743087369ec9d91927f2347bbc3d9238da0e7b0513f94a461cb29107230c28738929267232b2a2a82222a594a475b4793f48c566522b329888a59cd6c2b8adcfc84c7d2336a9c276b69f92e91a0cf70d25223c8d8488d15e364f448d1b1b0833788793c9c9de869d5289d1dc41ca484c7d2e20b0f11b6d0ff5f11a1753a4ba0cf642c98974ab857398a2ca4e282c6c4187f8294cad88fa5eb2394859de1e4f509829ecda43ca1a3e7b117a0a325043dca636a51ca8d91b516528f898d5c4694a8f99c8c5725)
(k 7 5 10 0x1291cc979293125325aea3421725afc748290b0d228f5f3ccdeb30d16d8aa56425ca20b292532b7a848e62f52324f6831527ea0c75de14b0d01eaa61a710de13b3ea24b61d46f4bbbe2250485a342770b98d64a911b468afc8e8a133ab9572ca762b290973f92142666296162a485c262aef2b68584c6530f09e3161723c481d4ff294bb964a8f))
(br 112
(k 8 5 11 0x2562a7f11ac52ae8a9150f30b38a3c2f6629093182827b153ac2cc547c441a58a12e4258b054688d0ff0b4450543ab41c50e1c4ea1e53a255211929d4b8951398fb2442cea29e861fc45c7ce22751e878abf4256627e8ea1fa5e9094694b435388711f90a9421c7998c2c418e22445292e71a1a341c52efd4eba43a53a1e4756290f29d9231462c7c8792aa74b845e420f33185a3ee92621d3312b89722b3141bf412b3f0c28d88b149e26e74915879b436a74729fa275d25713aba89d14113b377e9d4ae254a6c458ac911b3a4da46c8d9433d8ba94fe7b)
(br 82
(br 116
(k 8 5 13 0x47c29efaa6d0c6c9124acfa25694d569b111b246e161fc8d96d4e47ca71161643b9c53b4190891a16d90b2891552b83b96e171b0da2e9fc8d88d448a19219d8937d4e9c49fa8246c9c9fe16a794bd40b22888da1ca4506d33d538368d33b14421e53430f646646836cc14224753061611a3dca53a1b48d28f0b09d859ed061fd4f0d0da8d92111eef1419ec6cea42c36887c84bb3d046e428b2e9d41b67a2bb392eca43a85d9e86d10f9c976522b538418833785b8b96450c7b3b84f22e5b4688d09e7b8f9410b6bf859c4a095f2fca2c8c9191b38a341069193ce27b9481c57e57998ad3b25)
(k 7 5 11 0x42c4844cd0b38afc12e715fca5ea4a5e29d0f55f88fbc60a3d46cc142b8f592a2a85afd1f1b10e22b2147915828a6b64bf72c4457c9b88e9c4fabf7a8ef11d94afde22530511f4a68687538e50c21b6628ebd455e82888aba1deb21046d0529a19417ac15b2c1))
(br 100
(k 8 5 11 0x62d348d0a78a86f1ed122347b4ee7229c8ec5450e2b4143bf44aa3e0f72113a90ccc8288b4289d3dc7dfa21c37a744aa343e87f13e424843e89553c165224b218f9ed5af12362741bd3a18e371f4b89cc7c4e5fa85a1512ef11b778fd12a57458872363788d9d4949bd1a9711f7e87aaf4fd8d8570ae469fb1b29a24788ad11b1923246cfe527b5383c9bc7b07f3da9c3b8f65e8b31ee1a237257e9d4458bd98883117397e86f22e1a8985846bf437a5c9c9060fa83868751843c8ef43929ed3ae9)
(k 8 5 13 0x5123e2891b22e428906d06f2372991a42714e88744a3c9c943564a5ab29506d29d0e4acc4c483ed5d1b348a725450c7eb32144b04364444fa8927847e4a6f0fe4ecde366471b4a8225831f22260c560aef14e23c6d4488325441a24de1128f9b31b08f9b482b658244a2c1847110a21d3a6cb0447e0a4ae1e89a189d1ea77a251f652b93d254459c418c8c8899ed4e362252910f319855310e4b9133da1a9c20ea62545393f48d0b3d82b64d20ea23e92d65de4191f1239cbd4e29d23e0e2c12ba7a23c479168720e1ad910e318714491b4fe4614c714586f2152ea7468aac6c1fe3648d2a14d0731296226721d4a5d3662fd0834392347c344c53a3044e8eb3187909276464e50f09d87acc8493b232ec9616e9)))))
(br 133
(br 112
(k 8 5 11 0xf6951caad06f598e51cb493dbf41a52a5691574ca41ed0e28e871593d9e4c97e89ccc40c33154cf6fd12b4c4de574a1cac41cc4f61fc4c5393d887abc3e531574a742d94a1cc57778c911a2995a6d20a234e2a5166588ad779cc4554a2853a192b3388c956a2cde2cc14cdab114a2b44f62ae93aa7458858cdcea1923f66e754e9eca78692627564905105a7ba54a294959b95cff1b0b11ea7ed6462c466e2530f0fe1d43ca75fb37105748751d2bd22287779b6623bc3e8e6e91de8707174a363f66f4724243c462a3bc3a87572c441626f3989bbd6af1b17a20b4925709588712729e8873ec553ae991858d5c58a2ef50b61d4de8b26e3d9fc9e9528a9cb111de415171d4a59fe362631508b9de2a714eba54a8f)
(br 100
(k 7 5 11 0x8295c448f6fd0958d95aef0f60fe7b2b82b94d160a5929066f0fe20cf27b86852bbc22c9890da09d4ae7f0752b90d1a4226b34f5988d057a3c354a4a53b1499d8ad9cd3e2a2c4913d4ad989be362943a8e649cfe5322a1250d0a715529bc0fe1e0fc77278bd1d47ea4b0f3f9ed3ae9)
(br 94
(k 8 5 11 0x47c458f62750e87b043d836a1d3a5889bcf42fe36a527a1b6372380860d04a1ca448d7f39388a09742c91b38ca41b53a87c8e4a8f0874e89503fcf5374a95e3613d9189193e9a87414a0a0a6c89d2c480c66472524658c6c46c8744884a25631147bbc226620bb317a8908f693c954a1ec8ba9843d5c1c4fe2fe3f432763987d2963e2949d3f9ee521238fa1c918fe7b86852bbc1131752afc88824f4141a9447e524c68288afcae7f8d889257293f4f529691844a4323a3c34ef038d744ec5d7e0a33d21c98c5e1e43e2217e879185fc6c3d8b29d13187c44af95f3d92943c8c9881fd7f1b0b62ca754a4245fa76477d2ec951ee9)
(br 116
(k 8 5 11 0xfe7b11256487d24f6e50729be462247b3886f11743cba7b92811aa5aed241c54a3d439c951ae594a3c4f422ea546c940fa0954a6f2dd251e14991a3c7b0f5416464e62a4a5413d4928abc969f23454ba6f39c6c1d6de0ee3609275299171fc1f4ea5b529230fa16ceaa52460fa5b52a3d0e22f0f1bc8a88ca82a529645e1f59928368de47c3d1f9493c3a94b22b0f3887507545e4b1907194c3cda7f3da74129a5a9437c8ca647c51d4a6f4e847e8e1067f389be3652c8a91b52c951e09e13cde294fe6d20cf70d)
(k 7 5 11 0x4a44dd5baf87529337399fc4de530f22e4c42e89d24d266e48e0229b4322a11b372fe9a51e47493893743c37d351513199a1f232521178d96d1a0b3293653aa5928630df5720a31a941bede3f9ec23b4962a0250452924a08892966e7586c446292987917a6c95ca2ae6f29a46c48e36898e91b4262b112369c949297092762a2747f52c95de8f)))))
(br 139
(br 100
(k 5 5 7 0x13a225e2fd1e2ad07f9f89fa9de223f254553ae90f122ae902b9c5d2569fcdf1b)
(br 112
(k 8 5 11 0x3147f07f96ba41bdfa748bd889cc1e5fa4b53b13d3f9d43792d4ec9e23f5f3fdfdd29d1d21013da9c588a73d9bce60f67909e16d0e43cdee92b53b431d22943a53b3b12a12b15b39623a54a7b3fc6c3d5d262807546cf60a43deae95888d0f2b118a18a7b58b94fd162314314f6b1729fa299b8235eae914a246f59487ac8c7aca5d2b1162949d3153893b1d43d9e43d9239f8a53f93f1fe76b127b1122221d3d8abf6028f)
(k 8 5 11 0x4de121fd3fa49099ea4a445ca8f2225268e4fd2db092d45416d2547cf636e9087ac8af9bc21e86566129d46d822c4c14a47e91522b4343e4209343949c42250e1633b8d8877ec04b7923588fe0f72313b5f35c951e2732524a1d46d2ea744e4b192a3c4967a8f9213065248c20e461fd4f3d03fa757f298d8730e644ac51e6f2624c5ea2a7199689d20c1bc44a74e6a79e848e4a7524b5f8f86128411f1b9cc94b6a3e286332d949edd2bd)))
(br 145
(br 112
(k 7 5 10 0x12129c1ec3da850e9d18a06f6294e7b3981e53b0f2759ec051f112b61648eac6022b8572034f0ae56bbcdf1b0f62927b4b6522127b0433d887a3e7b96ca42891a253493d87d456124a494d1c959c65a8f2921cc9ea8f4f27aef37c6d6257d0f47c4b8391c4fb1510f47d094691b0e29758cb443e6290a2a22aef47a1c38a1e5163e4fc87ca44b94f1f9693f46c36a5c94ac220d632d14a46d627d8a9ed3ae9)
(k 8 5 13 0x86cb4a39479b846ca4e20f72d7290d25b4704496cfaef889293be4a8f093cb4bf8d87d3951b298e504696c46db52796d6ca48e74747894b941f4a22535b2da3d0e1ca8d1ca8f0a5d6dcb0d109a78a4a3e7eaf944b6a1a478a1399f4389490e26fa793b9f90dafcb4f6e924a11f39a9d8223dde3bc0a68939a9c849192fe36d91254788f848bf23e36b124a4191e8713f588b129e324188490d96ac6be7b7484ac6c1f5621129711daca1e028f2824351a1bd5f3d92d237412347b5388f11e23e120b66d25e366f29e23e7e56c479aebe7b58ba622bd09d788b114ef10c23ea75d2087ca51f56bc49d84ea0e3221a92a7456d3b5f12d94a1a4b53b158789d14f198fba4f6c9))
(k 7 5 10 0xef0893e87f72c4443c9e0f66d3f92946494b943f9ee1a0fa5b47ba4609de43c495b28f07f294430d748294c18c91d44c043064ad90fea1859925afd5e1a03696e7ed947ba622bd07f163577493a07b9fca49fc05e2c9)))))))))
(br 89
(br 133
(br 63
(br 106
(k 8 5 14 0xa5ce41f53a1033950c7c8489dc845c86f41cf632ff10e17494a1d1a20d252327e9212043d9be0b1b11d328f72d508bf27b1913d8c9d47d0ba0fd02414e857e4a0d6899ec041ee7a2257e10e7b4596d0da872be7b96c354af306bab86f529255084e89d359ec3786f5091f07b8fa254a879e8692326f82b94569193844de4a49519a6c251a39411721349ec3950ead1fe1ee36bd509210eb250b273232414e86913a232e145e373927a3968e28470d66373724286c9c45e3649d3b251424489d388909a4712eca4274e2237175f86d2745322e70c6e6e13a710d2274e31b1298d8e1a394cde5709cca5ca87069509394a51222425231909ca9d389ed4ae9)
(br 121
(k 7 5 11 0x20a749493a0829d3ccf4e910255e3e4b66e871020f2814685d29636a04d21027b5087e9748110248527464ba914eaf42260a20a812331b08b3688b38c369e235215488d2a522c90f6272459be36444710da872221aebe7b9687b0da8723e7aa3b290553dc343891d2e89bba4893dc6c708895f8894388921cf72d328358e20ab053dc6d0217474a4e712be74889468810d6899e9ed3aa5)
(k 8 5 11 0x3940eb1b2e8e59b90e42931237414a48d8f64537ba44443fe1287109438f6a1142212751ece69d04ecf4853d87153c2231b38a0caea574af44287b0592230d194f614c3d9bcae8b0731126f08d37bfd4e2350d1fe329ec9ba224348d3795d4b1b74b245291a10ea18485ca1c9d2967f85cd266e1feb94e87fa1d427b7e88d20a649ec9e9fa948fd7fa1d5a06d8ac241ed167abfc8aca41eca9152298f6a5458a5a952220c549cc505525746c6c46484cde36294de3d452cf48b8f28d3da75d2e1)))
(br 69
(k 8 5 12 0xf3252e110f4b0877e83a90ef39b93c1d3571edce1436aba4e73b8538e994af423b57564ead543c3c4ec7b1fa6a8d54eb8642294425c29d11b418c9152a546e4a75748e12f49d8f63f5c32108d2941a51a3711b092b8850a542c3cf6e953874a948494a70877abaa450e1ea743bfc13c43a85d20ea9d6a8a973afc649476a8e952874b55121ca70b553a25b053a4a53646a9c229456b5438b85d29d3d83aba43fe7a829054a5d2d5152235d2c911d1cca49fea53a9210e2e94eb86363a4d91aa214909d5921d51aa908e99486a14ea23aa96c912a51d2272466be556a874a34e152a75e66f)
(br 57
(k 7 5 9 0x39d3ad5072b553a2747493ae787a341ba3e3d90f24592a71d23d484ba4305ea3fdd2a15e8ad1d25694eff70872c3cff1fe394b987a248f8e9ad98247c9e9edca3a51f44a85aa8710f4e8569d42b4ea8d7087b235921d28310689074d6d0e1cb4920d12a1095b9ce13c8891128374a75aa6f)
(k 8 5 13 0xf3868e73cd728d20c0763a5930d469bc2f61e26e2e5fae18fa1c3f47f9fae93a8ff3d47fba47fa0c7b5e83047b2ba1c7487b72a0c304f641437a3e41a1dca3947b0aa8374a25aaa117e435aa224449ec44a1cbf798445293aba40a647cf68744b55caa50749c51a1d23a54a8d3780aa710ff388ff1f95dd2bd1d2e108d07e75a182c9d4ded51aa2733b2332517a174809c46f52cdd7ef34183f5c21fe7114d4ae911214380b9ce1015a0e321d64ae946b54ee1213eb54909216a81cb376a9c5d2a51e63a5aa2941ab4926ba51b2b1216a8d50e2e93a9dcf69d))))
(br 121
(br 63
(br 106
(k 6 5 9 0xa520a7e9ec4688c8ffacbf6361fa78cf4f6112e917c174be7b1c2938e944a96529d17e0e2929bcd617e234d6591f42087b3c974104209e67a27b195fa053a46cbf22c4650ec910e49cd645a254b01)
(k 8 5 13 0x81429a4348d63f13a27486c76327b1375084660a6d21a9692f1d5390d122bf05d7ad044352244c844f4f6475fb194ec7c205162052e4251d1553ad90815387117e8108ccf6825d4ec043d82ea3a47652873294b23a21245c74f73d4088117c8e9378c87b2451990c7c026bfcbe464ba799e8f53fc209e5d28d4e86f1ea811194e8204f29d3dcf425d028780b842e82ea34de1d28d3d8449ec45a368d7f83d9843d913210f193c163e1ec9708d5489740d2c3dc8602c911646c891f91111248ca44667a9693d326028513a5d469010d696a1c4865293a749d8a99f88b6c887329274e9763a1b32523a86d2c439941fee994892a060a4061a3648ed7cff0ca5b9f9545394b1025b032d2c6f1dc65b2206028b1b2809c31b0f5a19b23d5121c329749072251a3a4811d235a267a9d2be1132111243ca4ca0d6894ecb4f6a5))
(k 8 5 13 0xa121c1c48d82905648d6970a51c4de8b0f57094712d46a6e1edc25f7483a4f608946ba4dea57f8a54643592e8d5f84091d11ae16a9e4226424f0de1126f1c2a590a2c23444c84de978fa741751a37835c657e1226b1126f3d88f9ed0e075909bc708e13aa1d160469ad4137a2d521e42b9fabf2767e82fa345fa967e4f11f23e6f3c86b47c9e7b11d2e82cc64de0bd389be428b4e847d16870fd47daabf1aa2748c912d547d7a27ad5214c93a93f47d0e13a225aa46c859fcf46aafd1a6b4bc048293d8e91d9388ea2c8ea1d5217c9091d38a74975eb641e28d3588ccdc9726e4bcf5fe03cc151a386466b22c10abd35a5e3ea7))
(br 115
(k 8 5 13 0x2fc8094e6f13a4049712937a9cb73b0974e8a7949b32b2526c98256844a2c1be42971d215a75aa324a536425e869d38c9c434a764883a2441e023a5b28b52aa437835a5daa14a9121c949fe8b5386f2b40df0745913454792270940b540de7145845c554ae94eb8435425d431fba64a44e3a2ae839ac83a2e121d23f15974a563a677431e2435d25f86f21ae92fe570794886886cecff14d29379293587fa52e145ba54e4fc21f074e8874b86f2dcec4b85ca96976088727437a5daa4ecbf0dee1839ac14ad509e5fc44a649437c744a61f13152bf83a2e028d03795d4a13c528b66f4e83796d4e1ac878791170f4ec04379257488721e3ca76021725d13a94ba54f434684f09f211ac7fba4379091cc8b6a88b74c540b93ccf51a2573f4584fd3b2d4a51574a9c27452c443553a4f9fc05c27b)
(br 127
(k 8 5 13 0x978d91b14b1945b5422daa0b0cf4aed5509ec3250af51e2608a91433915247542f16a87b272f1116c92f5fa324a50c97ea0e2a8908ec148710e7b8f9ea10e8b11b4683d9229ca368729748e503d8e2e52222726f2da36521bc8791b82a367ae901bde28d07f4691b2350b3d74c654a11609ec64ae8bb282ba531b069428ae8b46ba57a21d1508d20e0b3d12247d1a4585ccf405b3ccf51a4395c833dbf4378a194d1626e22c45a353b2b9073d3dba5c2a70a1cdd1928615e660f59c9645768e6f94a35d216c8c8b28b2860e27f0a738a348b949bc1127f08d9ca7137d0e527b529132948d07b9ca2f1f1254251a11a5b1fa899ee3ee50a59284eebb5924b0946ba5aa23447e7a7b2b48f9370f29bc549bc6626185091061fcf67990b54236661293dc5c0c32937c8dea11b096aba5c29d)
(br 139
(k 8 5 14 0x93a9c9d2860ff27236360a53fa75b21c41fc71a0942830e2890e253a3652e90e9388f153884bc48dba51ac90d62260246c50e9648637414e91b112224fea5236274e254c55d2d50ba294a746823483ce4f2fd1291cd1a1e4529c4fee94eb841c2a9046bf5097893f3c5d27f03c55a331ea5fcecff0735a1c4fe362843fa77378c84f4fe9d6c9434e42349fa969d8ccb65221ce91d253a348dbf5ea1397ea8423a893fc04398359128d3f87f90a74224e6224fe4fc449fd4a0de9d13a4f49d529fe2ae96a87487497e7e9d04fdd29d46a9c0fd3c85774cfd3a21d4e7314a0b227afd40a9d1a29501488812b33d05d46a44b913d3cbd4469378a8a5122792867ae94e9fdc27b)
(k 8 5 13 0x29f0d50d4e29c5654f0d82ba43f8fd7a8a512d88a9dd2c914a2327d27f1d0864fe3aa52224654ae580b54234418e246c15d22a48315f17e9d8f894d2e028d12e2a5054488d4853af10154d62d84bd7e3246e4f294eba5aa12ed529c568796a88d0714bd7dd29d70829e32e910114ea97891974b2480b850e40474a744e9cc4f53a2429d7884fd4f591479fb55d31910e4fc6ac7c6acf494a3ef506b9fba53a27ee953b84f723))))))
(br 83
(br 109
(br 61
(br 63
(k 8 5 12 0x4952110b92c250d21a0d3059ebc452889a688182bd44669a0e17a8d4812874b238693792ef312e28452962859e9c249482cf494a7af1a18970d24286d3c5433dbc8428aa8d12949686e712127f292aa5cea0f58f8899e96c42e12e7112a5112554eba44c440cf4ba468a7c648cc5de60ea977484f4d29fb149f83ac24aa3492d24b0b3289e87192c242e9a5021128d5cd0dcf1122e42c760e998c2c98888cc5033d8d81567b170aa6fb784552f4323a3862b3921646c763a687310598d89cc4502112554ecf5fe32440a7288c54495e28892d70cf67efd)
(k 8 5 12 0x50c46e962268627a950b99ea34948749e66e236df431bbfc2961678919568e10574a8ff468ddd31f0ad09d70896ca562e9a18fd2e470c448c9057e895708951728d17cf421295a18957094d10e70cf5d3297f8c512ae123a5ccf429ca4468e1249e296a26472fcfc12974cb4749e6e11d21d288ca4b996cfcbe4c4a98ad3a696ad83a63f4b70944b79152528ecf67e20b292228acfe6f437fa2c0932d50c70902699e894c6c254929288dc84ea551fb59111949ea4a494cf469709443858a1e71d1d2a68818288ccfdc331282a69055367f259e8fd8a8f33a4569154ecdc8e97338622495d33f94d0dfe97))
(br 121
(k 7 5 9 0x8d13a4365b3d0a23865a2524eb84d71f0fe47c6f424e221a2353a7f4189b9025f45a2409d709ae3e1067092947686ff0638c86346c7d161437f9748690d968851129d9e83485d9ebfe52833fa9443421b6923ca4868499ea150623450e125051d949c4c697)
(br 116
(br 69
(k 7 5 11 0x2ea3e9d1254a473ccd4b7f95307f7fd2e3e2333d23ef122a9d1c221e5b299f81b47521eb29dab94c348692b887252f13f852bc41d54b290874e9fe3e52c2b8bd4490b27f371372bc154a537fd0c234be09d39cea1fa4934cf52942dfe2529717cc62324fd1a5f17a948e7988e72868352bfcaf1b)
(k 8 5 11 0x224489130d10e4892e0da87224933d1fc44a42434226869093d0e3fc7c3f88d112714bbfc868f20fea54e84f14a7f9f8948f2234a54ec7c4e846a749e274ff3f299092b4919238f924848fd9fbc442e8239ede5052311a3a9c6b29dab8588f29521617d4a910de8d07aa14de9712e252a51419ea35e24e9fe366b13a275128a846cf446bc41d632504e32911a23329789fe7e14a371314496f5291b24a1751b4324a588fe7f3d2624667e0dc246333f8dca42e88d4ea7e23446a751242c31a34b78759f90a0eb4b4ecf54a7f092d0e524941267a6942a5dfe83))
(k 8 5 12 0x272a0b2452e371d08b2994b8d97c5a6264fe6ee111d458bd20445d2c1fdfe859bdea890929d4922751b13f70d0d0246a5c9f889bfd164853d1131722a48e134d27245e16a527a1fd0985c15ea11b05037897a1c151b3d789150d285884c2d16e788827e692260af1133898979bb85fa85143458ff11a977e923122634f4ff2467fc2c4088b7f88b50e7f05738459d44a47e93fa1c750ec90fd4e94345a044593d8d837c6e460c6ff10a6f4ba35e2ad))))
(br 69
(br 115
(k 8 5 12 0x4f42b5035725a2531174c549484ae7f298891315dfe7b0f60f6438d696384ef1ff5389886a9e77d35e62528ab848690f8ac2dd2454ef1d22b64a48444c2e1a751213f909858ff1fead709ee22c90e921a405035722a80d3d1e54e1e3a48ab0411f258490d74945fe4744ea529eba5c2bd0204c6ad12970ba4a623aff3163641478a3646e16e90a73f368814b8ff2044089d8eb843ca1c1692d4460a103112030f2229ebfdc25f3da344f5b2888f1608691d5d222275205e6214e923a2168af34390510560cec92890b65821b47574964414ba405059da14ae4051b11f0d21c1ad1e2234f3fe1b2111b524d23cd130511b0b2ff237052e9370daff1df1b08736c34a23bc4793a48c96b2e9858c9222f309d8aba5c2a5)
(br 121
(k 8 5 13 0x17d4b23e3a5fe9723e3a5fe0ff8ea3c8582566f0ba39fe11f0b08fcb642fd2ba240578ccf44bd1d1e27b37a785f8f9ee9a07b2fc7c47d117e89cc7632ff60af446905348692f9de266e97f8ff3d87788d1a63e754a4939de17a6938a243f8a594b43bfe521a42f92f2b8f9ee9ac911b7792d20b4f4751e50dfe1437fb047fa3d2e3042ea343a51f0b9b8ef21737438a3a3c2ef1da1bfc34cdc8f94374a5cf6a5)
(br 127
(k 8 5 14 0x42a96ef1de3dc4c0dac123a8f778c11b2411113d91ae50c6efa1c1439616778e588a1c4363e1051d5071b21c7bb787521c6377852c6e5d0c652e3611f7acc54b299461647d3d0439ec448587b4bd3427e9d27f319b92f29222e510f52e7a52e524c529bec1686e910544882a5d5a47d050ea1d4898290efd7888aa1dea4947e8b4c96865320a07b9cd65fa4dc469b6324650507b4bc96871f11252e763f456c351f3ac2c2961615b43889431650d3d51b2974b244e5820a5dad1b8fd65fa3048d91e550ea43d432ec2c4c6d2fd0da2c33142a348f8a54fc1d54f42c3e868721e47c46c66b225d0fa198dd2bd1317e8e952898c544b85f0be8742bf44bab443c42a950e25e86e929887c2c43e2a414e95295d1e44c9e8fd0b28d98c7c7aca498a530f105252e922afd8795cf6e1)
(k 7 5 10 0x8688550e22e90ad778692536174b240f26d3d87b1412eb060a1478dc249c88147e12c12889c9099eb060223c2bc6c8fa872928642894c3c9086d50df63ea514a84c45d23bc3beee3991f43cf63bc411de2e9a43bca63dc7caee9648e910a0852ba3c8fa2b2974a9420662a994b4787ec747ed2e3e3a44ea533117315879edc30b))))
(br 61
(k 8 5 15 0x3fc2f91f3717ae702f4f25f4483fe46c528ebd478dc8e9fa535924745091d7e91d709be3f570de3d447cb4fda48c97885f2c4ff23e9d9bc86b9e3a4e4a4c84a5c948c98a3487ec7dea315c24454523c73c34ff8edd423a95112695e8952359258c6c3161a05f40af63a3151d70a7453e7a8b94753e164a525a18589c33d0812e9c2386b7290b1524754969f0b9bc242f6b24244253a8da383a51a9d648e714346e522c58b6f2861a58b4f88cb69a1bc73c342363273c6ca985f1e2e94485f40a74a7a4a4648ea24ca53ce7478894ecb54a7f0a1c145e9d2525632d8c8e125a50cf54b692b19b8b11449586d8c9fa1d29d4f64a2c63b437f85053a1934596ba41be5b0506f3fe0b2b0a1969054b65719096c1592fd1fa8eb863e97)
(k 7 5 13 0x1d2c92c4c10b18c91d1225d378c6a51821a434c6418c6946ba423cc6b1528ec49e3a0c72d1d29d1cdde0ea5ea3d2e13aef60838a348ea5a3192d4ba3c5a49d4b4b4d3c232b196919a7b843a6ff279d8bbd3c4e9178dc9e4a7f25a2348cc753a11a9d08d4ecb696092d1563010df3d8dbbd4a6b1924152d1631b7791b60823d0e4148cc35834f3bc329174788f96905379fd4b0b))))
(br 109
(br 75
(k 7 5 9 0xd51d5fa3f0bd475fa494d6f30f51e27a9f43f8d6a538ca44e9024289687f8896194d0c38a46a574c542151ac50831f93d23709429190ca359190838c9a67a850c6a18d64b5090fe31d0d19949c5e62323f08d359234b4c6852864462a2752d949c5d2b1)
(k 8 5 14 0x434609aaf114a414e2e90ea0d5969fd4b151d2294ea172295ab433fc2c2991d23b257e9252e4269725d3f8c108d3a5823a62afd39a7422436909429fde61d40934d7aac414dd2226168d5492d1e6f51173f8d59fba474ca4549624f4948d58bc6cfe1292b9fdeb150fe4f4c114c448899b9411c4ee0eb173fc6dd30b52830858c9e530724a10c929fdaaf11094689ca358a3d43a9fc86b1652f304f798a60a66d3f8589fcfd8a8751625b236431632716211752b54b18d8911e25d988a52c64e7f9494b14c096a52364a3f438c5494c84eb431621542b9c54a2c45888b9dd2738a964a236a5262551270fb159b9c4ea5b1552965d8da1e14e4e7f85ba53a830814498a0eb0b235523d446bf48590b4681f65b8ea05e2c108ad0e1641c8911f379c57a41c60d051ae912993a1644d0921d297892922493c1d1574b553a8b))
(br 69
(k 7 5 10 0x10a80c1c10b84c6d822128eb047183a740e2fd7f831a3e162746c9422751aff11250c2dd222a8f2243646f47844c9d0b74a75cebd0d67f81bc8173c54738e985a25420e950d64396331d21242440ccc3891b469035993b9c3f50e8abfc4de368091574c2d3ad5)
(br 82
(k 8 5 12 0xb909dd3e3b190c13c47f8c9ac354389fcb622e6b46c489fe33290aecb62257c8690d96c64d646d2d4344fd112dd0c4b6d3199489d45c13b5f3fa3486a5a1fe37199eac4434328e31d11a1c63b1b02d9ac7f2451e4951113fa59c4cb2d5488e973330e27f0f18e94f23b072e64a2671d60925969ac27a5d358fe475821fc6b23a94a765b3b0fe1fe9f1b8cc044461a21b391725753927b063a2726f8d8549bc56e729d9284f18299c74ac894c6e7b2509c9ac94ab31b92ba41fc8dcb64af58b8632745c87560a5a0eac106524a32226d288cb6de87086ca5190e956e4b390ea6f4e88d10a8298c4e501388aa37a74899693c9288f1aa47c965a1b48c977749c4894e9110a9adc94c64b49d1d42e8e96a8712253b5b379fe6f0b)
(k 7 5 12 0x810c2858890edfa1d4359b48593c224fe1bd0b279351a4644f6325b0a2cec9cc8e3301182224b70b40a743a891206322333d11a2e871409ac1c4e607137a25fa2828ea046a93346c8e330142d3abd13a214408818c86b46a164389fd7d593fa743191d237092ea54da0d295448164ea299fc2231d54888aa5199984b3f96c18511388878c9ad2eb1))))))))
(br 96
(br 73
(br 95
(br 82
(br 75
(k 7 5 11 0x43430b550a0b699c74eb191e23cd1506291ca5aa22adb129454926b1f23947cc54db7f964fa3d4db232f92323bb553a53c6d9fe404f33fe325b1fe8f8ff7a92b465e7331fe79c863a7111d319290fb3d2d8d5286ff7a83ebfde2c51aa2761a465b6748f30716a9dc3b9ad228d)
(k 8 5 12 0x3cc79c7c173417f86f7cc54378e93e62a94c14a0a3a23a7520a72a44ba39d1d23c8abfc274d6d52c8fb1ca8e8f3354d70147d29368ff40441883868f3809b4c7191eaab8f19b8809b5f28b821d31a1dbc23b498f86994892d751910f1d78847dca6974d5dfe414358dad5119434da88c749e9118e88ea74fa6f79a6c1d4739f28f1c93d23e561f5fe4a4f91ce7c8f9ab92138a0c3e4b20e2f9359f53a3546abd47548b14418f53a50a0da831f49b9d2f343905296c52f9372141f3696a973433cc4287cb55e63a4f39487511f96bccd621a48d0486cb6621e70d1e6b90f9a7a3e0b9f1b91d22ae903fcc26d43be511282a791f0d0da1bde647c2671979d3e1a6b1417a91574cc44797226ef386c16df0b))
(br 91
(k 8 5 12 0xae21687949aa252877c86ac744750247cf16a91cf23947fbe436c141b60a455050db2972b55224348ab950b0d21a61a25ad51319fc35cb1106d2e886b963221af56cc150a9b03ccd97cb14953c8d93e882dec8ebc4ea1f4751158e91d789e5056aa843141fefd4abc43b83e4da85bfd2af54ca2c0e305728f341489628969a4364d2e51b21128a9b257a0c150a3fc8a86d91d350520a1b652910da4150af11fe15c4263f0548bd5aa057488dac50579b8f98f85d1b6520574265271b4c14435291b2949c60ae923e2e82e89126d348c91d7f9c6524462e1192ba3a7182b951a0d31d1293658af924ad51ca23a989a45d62836c141b69a9bb1482b951a49492c15aa9b26e9282fcdc2f9b60a4a40c72923b9d8a4148883ab663a82bfdca12290c148aa0ae56acad4273)
(br 80
(k 8 5 13 0x24ee523405a939bca2c54781249d20b3737b15e620b2120e07d1ed92584ab9482a34488de83b15f612b46b947893255c0d98e9753b0794b14abc1516e723a2632585896c451d04ecc63afd08f0adc9537379ceae4bbe58a12eff23c4fd1e4fd37799cc1ce3e4dac5ab88ebe5fa9504666eff1e691098cdde71f39a360adb1221645d7982d1e65d3c939174fa1eb230f52ec742ec548704ccbb1d6285d1fa6da563ef31364688d308f318b072eca4e618b1d18430a7448a345263a10e7910e4e5ea73998f322b3706994a3ac50f59bc2cb65d1483aa265d017dfa5d234ee12a4686955c912ed0cde8b24e24a579f88ccfea22447ca32fd9e94311a2b8fd4abce3e232e78a843bcc21de65b09b2ea4479c8652738283a8c23ccbe474c71922a1e72b8fbf43c83f49a631eb073ab152ed5)
(k 7 5 12 0x9d35bf441d3ae711f2028f8def33690a4a4f92764846f79a6c202f34dc6441899bfcd6fd4e87a9d48385f78ca41d63a3d61642dfa9945880a149d0858ca3a47dfe224ff729692d25b799c43c6661125b959372571f79bf479a352ed508d217156d9ceb9))))
(br 130
(br 143
(br 75
(k 6 5 9 0x5697aa710a172d55995a11d8cb0d4a7108ebcdaa4dc9ba9c98ba57a56bf4748f10b9225fa48bcd668d1e2c5)
(br 45
(k 8 5 13 0x953951a4387337ab474891048a52ff74a34dea50ff4a47ca5421a53254da6f0f978a141b64a23a505f2f14aa1d4a9b0ff172fd7286d1f28506d469bc7e8fd33a85aab304c4db0b3f52a5690b7a8ff2d6ab9bdca23a4d98aff13662c347fa8448d3662bc54aa71aa628e542829a8ecc5fee55393147436ad3231d2a74a84c5ca27ad53e53685091cf4a21e4ea2049ea82d5282f92831d4da55e22628c9f256d37948712551923279729311faad8e24a9e48ebe47f93d5a57523a71abc25e21b4a0a32710da78a529574a6d1a1eb3704523a5d3cb14258d548cf2950f11767a1d2917e8799cb578e9d4788f38585d17df211d3abc4a68798ebfd2a729b41faff7486d7889190978ba4ea0da5f39a3542b7)
(br 51
(k 8 5 13 0x969524a1c49512ae90d5255faf1a58711e2d505136a564604ad65faf19ba6c789216a8d592acc26d6e5e88e8e53dadc7eaf5fea70da749f23a57a1b45d2549092a87528951d494a563e536bd07b62936a5538d53948b1c44357a4243d52536a65aa9b599bc2ddd22b70b26de614a9112a4dc9539bce523148ebf43d4e53dadc728f39b8e992a6dfe11dadadc269250f73736a6c4756efd788fd394f52323d642b30f52e8bd2a29bbf49bc849a9b6aa847887cc75fa0aee942d2213105378cdf064c5377fadc12d2938a9436d5a0e2ff26e4c5ca4f5d3835ba441c49595bf5368d)
(k 8 5 13 0x471fa72a34464fd3da847a86d9287fa6ef3268a126e4a856de67c9347cc94956d9bd5a9b1e69083c5377e90b7997d423147ca6c7f89b9b9eb2118a61a447890b0f6bd9bbf4dea71360912ea6c7e12938a6e5d24a9bbf4ff4687ea432b0ffa585d3a4e51ca313d8314991dcde165f50adc254b32964757aa77f95729c1230b748b379ca4f114e23abd30dfaff5087715ae50f32faccb74688c919948469fa7356886ba54a7b12b2f4f679accde8b))))
(br 127
(br 148
(k 8 5 11 0xb714a395365b16f13143142f36294ad94844dd1d122e93943cce262a5d4b0d09bd5d86bd0712848e9cd3690867284175cf194544db9522ad14e4a861c8d4a11216ea19752aa72865988ed955a51738670f14dc8c619ccbd17a909131d50873b14448a5ab836d5b5739878cdc8ead34333a6cde6d0e95b94a1e3370e33f0e95b9cd3650cf31669b1365ca96d2212449c437acc26cd2a51d21dce614c51338f339d1d2f5420de0e4ce9b52d5cda4251d2945b8f39f871254ce2dce69b6c82eab45ba86e5151868a526eb3aeba44650d5bbcd228d)
(k 8 5 13 0x1211335133a947891d26e677989128692a228c9b4446572173a9c3f48ea474b98a4239ed21b42f99c4aa6d121e4e74c84d9121e67923aa13ad641e6794da0473a644dc92bc5368da8adc7e8e79f8415b89b0a28d528a711aa51fa9908d5bc4e8221248d36b713753af44d9134dd1aa50712e51a2368225e4626d411368d9bbcc0daa74fe56e78c88c89b594da5ebcc16e6d95b9e421e64dc8c729fa1374179872a9c52ae6872b8eb64476620abab6333711956cc5cf15))
(br 71
(k 8 5 14 0x84c2cf510b38837ca4d946a941bdd2285fa46ab478878c34295d20a536bc65323929212528d38a6c8ba6ea7890c8cd6a70da4686f1d3152625ca355a0a2949b43e44fdf3256dab5361297884530a343ca646c9174ddfa4a462c941ce5162cdc104ea48ce718b3728c2cda39c74cdc612167e8fd2897d1aa15b878c8ce718a185fa1fa1641b33d20944daa15b8e51b2254dae7a19ec51ce73c9ac12193a844ab9cda4c537395fa095b9cde15793945426d29672bf69f0b539cc1d2a15e88ba16e9078c9646f95288ba1737216748f1abc8c2261622e4369f0b9e844d3deabd027ac5a5cdede257190adb0c2c294711a4da3cb16aee753878a14748e9868393a4e63a474ca47cb64e28d0f11e33f918366b2849ea5111478c8c789eb0d42a9cab84f5ea729441c9d2394a2394be8d39a856e5b)
(k 8 5 13 0xd91b2fd2122b5ca2b5ce2e5b28d1e6232711e654479c34b636a36d23f62a39c711cafd6cacc7a8bda38729cd42314fd7888525495b65cea71fa2e5b2254f11e2489fb373d88d0758aa52a107a9ca911cafd509ece610a5c8f9215e2a72562346d0da46904e6a12dadc8a8f123273252bd5688d21a42cf17999d4a048ba652ad094ba61a78a948a8713d4f1528f14555b37618e5067365d23666e3d57a79c34f126e4dce545a2a24af194b556611942de608daba2ae961ab442cce3f4f518ae73d8a112b2b7117e9ec9b2330b79a9c2df518c861a14214ce79acc799572a29174ab47484dcce9b79a961607b5294ef36288510aa72f5b30d07b06b958f68b1fb1559b569e6f))))
(br 127
(br 75
(k 7 5 12 0xa924445bf41faa923286872b163a232fd5ea9cf34b06cce4c52532518a6c88d31453b663ae52962ceae3dc55ce4a4a531414a7d94b9450e667281c51f2dce54b1d3f5e31313252a3a1ed197e87ecadaa1fa62da43cd3a8a98b237a8a5354c573c847ea5255ca9469ce24b232aa42a4b195e9292a40b74d4a61a8d10d8ca9d4ae90a52a6522a62adb)
(br 115
(k 8 5 14 0x167092ae29c991668da68548ae844d350b3314ed94acac598a1ca4c5a6c4e22e52225688d4e8b7234899b6ad94899c84b712ae51b6ad8584796c3ca173111378d74ad0f23e6ba5091ab762c9414a5ba18750ea45a556e44c8d286b34e85499c46a7e9c9675716e141989d552254a192aa92884aaa51a2cca588d89aa6aee5948872dc568db8cc242ceb74a822d3253a564ae5858508b753b9446a95b22a48891352c8f365ca731ca4c846c4ce62649586cd2c6398b94f2b762c746d8b34e899d2c628c552b64a0942ad988abaa46aade2642c56b6e3315)
(br 120
(k 8 5 14 0x89c645285b98816d375d1d2b78f80ad2a69b4b46b0e26e50e9998a54e8a58fbd436ce636c4c5b66f3685bcc5ca0db4d9b436daa05b52a6d3a4a51b5d0529b5b6ad8f8f916f5716f13628a50a54a4d5afc4c5c91a15a6713133cdd36db99c942dc6e50ca18dcb608938843cc4288a14e90f3936a6c929252b52a5b9cc2856e282a910eb77294a5b04a91b4b10e6f368c33989b2268d29692b94b729ab8f53541adaa4c56e950a716eb92d8a90549f2a52da6c458812d8ad96daa98add2a2ca555aab7075262b772a9cf34b14a30c6a9e4ab8e56a94a5b5486169652eaec34696f13092a2667548870874acc536db99c74928f924a8d092a35525c96e3a12b1d2e54e2543a64a131a5c752ab71362de9695821e97378cb563e4945bb558afd)
(k 8 5 12 0x98c3455cb7435caa916e294b772a542a48f8abafa9b94adc3393359af64a2525bccc948da1ad1e12594b956e2dce75717a394a594852cce826786ba452833b6de60f936a6caeca484a824a44a4b69b52c342ddb2fd74c647e88f216c3928889412829535642fd7982a2949b51b257485e92a5342dd7b598fcc41ecb74a8b705b9d4dae961c94296f930c548f96e266820a94eb0dab217a92527ec314e468db628c50fd43ab46294ed98e9aaf312992ba6321bc4ce7ef50b7315ea12a43c74a572cc43d4e5a68f58e8a721c79a567ed9232748c518a8fcac8acfdea2ddca7309b7489b243151d30b04aadc5bd2e3e256173110b52a3a4eb65ea35447662b77299e46a1))))
(br 71
(br 45
(k 7 5 11 0x11d78a1c8bba4508a174af43c8877885a5e2879fb541b54221d17789172148590b74a857a2a43cb142b28523a9562be41f2c518af136a95cea70da5086d789110a143b5445d8a27b23474876abc440b9cf21f450af4869ca8d7486a9b49f90b9b8f5988f57d8f945c53c75e3390a18b8f126294b9eae55c6aaa6be284f51aaf19fc8d2ab7)
(k 8 5 13 0xd90755eba44046f529c45685f50bf4568ad738f22031706b99b9db61292fab4252718ca4a1b52986a95d28d074a95420a578c8cd6a70f215afd101439b46a9e5e2354348f2294bd749331e45eba64725508791018b8637cb6c1b70d38ba51a9b1b62a4f2474d50a99bb6c628db0ea6dc74f916ed5998950fa4ac7453be5fa797883a55afd01b646e53aadc1d55a62b6c4243aa55d24ac45dfa4dccc4262e7cc541d2fd1b66f0b7aaf46d92a48e421a45f255fad550818a513f5b6ad10925542394435d3373f55ac30a2395521fa7512385b95d2b74683d8a9959d2b706bb782f8d66d02f9252b1d62a9dce73))
(br 143
(br 120
(k 7 5 12 0x9eca486a949e89b5289b0de5bbf53d4ac741721427ba5a54495fa247590954de13299eb156e10e89c74c50a78e88d24a29e3a5b4aa6d4af909213d2d8df233588d1e65b0b6875287e81acde5b234fd9ebcc9ec8d664a4598fc1599e8b38eca5427b0b611d2dd050e9b5bb543588d569375286f2521be3a42ab4e6db)
(k 8 5 13 0xb70a53686737a9e2e63af921a4a843552736194f6ab944950d528ad4347761894a1b2525286b94a95bba43156e14ad52e4d630cd572852be5b610a52cddd31906187da0bd5321fa30e4ae915b5b9362b698d05e64f45f85bd57a2f51517a42d4e751fa61a542654e4d82e9b56ef504dcf5e66db15f218a1254d9cdb6f924ae9948f912a26c8b217237a9d2bd1d2495f2db4e84896651dfaf32161d495919192468ee50ea19e6e49433cdd0e3f4b74a94790bd5aaa115286854e32fd72843b0c54c8c232fd8e83ac74f22a4fd9eb95aa29cc50f55e85ec64fd61ba5f21fb3d15b35c85370bd3a4f62e50d35a9de697))
(br 55
(k 8 5 12 0x254788e946885d74d933a943c55a0a188b14f139b6c8692a22f29748a17aaf47e90d7a88e9ad0d1298bba4f55eacc8a97a2944590d72a361625c6c8fb54c1c7dc3443a1ae51525288794bc63ac310e21c78c96ba1ea78d74b61b6fb0d6f14955249442deb371cb47508aca3a39652a50953d6161b44e8da359b75712ae594aa58625c8ac1c25e567a836ca5e2871e23ccf1b68f32d8acbcc85c9dfb3d2320e297809eb2159b545488aba55a0445b6a162bcd363d43d87b7aaf4e7216505fa42d8a5e9cef3538db2643d586a50f58b852a6de6bd2021f56609550854bf5f6c37a8bd294b379c747997a3a4d9529193d4db618e73a566f94e88723af5282e9222bd36c1d2a52cd1af3868a55748c8a1aebcc3cd52730fd295ca42deac32462a521738909ec4f52106b95a1dce24236a1e328b85acdab4f)
(k 7 5 12 0x952520fa1d63b194bb0c3f52e20c5092e25e56878c9f6d51f27d8a93542a53a6aa5542f510e49484d5cfd8e852a4a14e757eb0c1294a9ed8ab77c8b70b780c74466b225613296abc4788d5438a10a133a556ef314e0ea6cab51a628f108ed54ac248ce3546a9251622aad394a72daa50e36484c1c8aaa436696a71aa3d84c553652dadd2ae7084bc5523f62adb)))))))
(br 83
(br 115
(br 69
(k 8 5 12 0x11e7a510ae879fe5d25a912267c87c9752a40440c1522c523a0a94451db29d52a3642e93d98904a58f2950da3be5a9182b9412b01414814788187846ca2e97f89490940c941fe389b50305085c250210a5d9688590e6d82d4c368ea2373f43cba4fd1d21e23cc76f10b5940cf63210442a3b3d04a95cb76908934b64448650ea8539834cec226764e47c9e44ac56af37bfa3c349020e934d2e530f1f2256121094aa26618a8798e9290d9399860aff5baf4a7a3221f1972847cde0221f05748749d4829943a57a9ca3c92a72409e30f23220a859b4751d882c84ca465392661a5b2496df4d28bfd6e404a7c148297c3e60a40475416968f27a3a92d82c3d8a0f6ff3c48a9157f9e2311e60ca370659d95cf74f22a53488b95057f86cc54578d975dea5)
(br 97
(k 8 5 12 0x4241c50a0f70152c642531ba98639e94b4f4a5ca42750e4ac0440c25de3fc1bc88a14b73d14a84bbd5b2500b33d2da748492aa9569130b6b752c749489fc6e7a1225b5b884af5110999869674ca5de1bc2025b8ea75531525a22f01a6835bbc89c654a1b416d6e4fd2b77a5477c4e22039d2dde6d06d9e93956a04a39721e2ef369d6522641e4b6951321cc4a87a2e8ff8996ceaa906f13237d5ceb198eb944787f8de952d8910919fcace6236732569bbfc8bd3c13d2ea15b2488489cd6f3f8c92b27eff10e12b37bc4da2e4b73d0494a25b4a9324b522445124949f8a32b39ca5df05)
(k 7 5 10 0x3153b3d23a82c2c4f4f61ec36c2e0a4ad7a7312a13a99af65a42c1ce1729172369ee0aef0731e2464da41c1442c7520e0a9121e244b91226c9ccba21e83065489cc87c74ea1ac4a61f0b0f63fe167336a65ca42c3791d3088acee336f05b9e8890b67b9fcdc9ea164156e20b1924a1ec449ce0ab79fca444840c16325b8e985bfd7ab3)))
(br 94
(br 121
(k 8 5 12 0x4ea667ebbc8591f1de9d3d8fd20c485fa651124187b91bd442e6e484fd3da54e60a59bc7c8cbfd16a10e90e94ce432d4d93343486c76321ec0f699a3c85fa10237a6c7ea5a7b77808599c851d4dc8c8ec65fe971de12a6b0c27b2363f4565fb1b9ba2c7f8613d86d3fd16a110a4d8ce2363da6440a6e326f099a388b1ee6e22c7b07b3c8a1349cc3da6642978f89b9e4449bc8f8f947e6e732a61ec2fa2cf23bd06819e88ccec4588b8c845cdd2f1f08ea5d360d33723a9745bfdb305)
(br 119
(k 6 5 9 0x276892d833c8c438b73b36ca433bfc2d89d74a22123529124cca60a830838290520a697fa5c11e339571b4e70b0ce5b2527b5091548c87d4c8abfc43aae2244393b4496c4388921e766d37ca60ac3)
(br 122
(k 7 5 10 0x3fc53d1f528677fc2c55ce624a3ca3ccec30877f93311e4a946169384ed12ff49d2f2321a1bdfe45cacbfc4387fd2cf30b618b7125b28798f881a9c2c2de96ff45843a74810e97fa5d370f12e938ff5b9171868f90d87a6c478749561e23d1b17cdab79e88f08b8f833c8c8b479b4a0852be6a223e9290e8ba9c3e1705)
(k 8 5 13 0x11e0f69d1334e92594a6e1e8324a11f193f586a1045c7c9daba2de6694c649996e27537239288fa469d2541371913697aca165af92428c84da5e1a25226e66971198d91961a864aff125458215292064b0f4188d884a3c8761c95430b11b7e86d286ff25d361faff4589f8c393d54a88b7a191b9b826c8f37d66772511e23293b0c8da6c9396649cd2792b89bd4c8bc9d07416c8791368516e8f1122dcf2276b716e4d9bdb22dc9b8795c47845adc86a6e1e8309b8b88f9d88f7c845a1ea62cc6b26d866d9e84389b5bcfc5b86f4d84d9bd866d11e23cde4b88fa6d2a0cf2352b641b48b5b844dd5370f9480ce6d91b0c4c63e262811035387a2c8791f398919b48b47a84129bca048f87a0e1705))))
(br 82
(br 121
(k 7 5 10 0x21447d0b3e5029b1299b90d8593636440be4f66721a1ec8b828414874d8f66d37bc43290a1946d2143fd8a222ff77a54f63fc33bbc8f9ff3745a846c8415b29b369053c5f24750d10a7c91b49d230585878a6ef9338f503dc8e530577a0c86a423660a22c959059b99e3220b1da18909ec484f67107ca563a4cd211e2e986a0a9b8f89d4b43dc15de97)
(k 8 5 12 0x20a10e0db5782cdd420852bc3c47a85d30b111779132527cba61e216ef1d21eb6b87c360a3a447672f978adc779ea8284ce9a8eadcb618c3be0a3bdea5d0f585c754210533c84484f61d2d90eb218c98d2eff0871de813684360a21b057a9292830d74c3c45a2248e0aef4188ec8de225c82c944b9194e882c3e52e90b62571d22e4fe47254a810f2320c6f36c960af17c84a86d18b219299c2561e21c1b50b232dbc4408e937905297290f5748f582b6488c84f6977fa6c0770b47886c2d0a1d30b252ef0ff23274c6cba4a49ea52e98695c7786716cea6d4889ea2ae9216778637a8f98ea3c3fcb68510a33867748858c929779ed42214869422d9ec45cb611ee594ba426e389b51f057888e89986c148ebc44ce1ae90e92034f31c9c789d24a8e91e305428f911b7ac74e940a6d2ec3))
(br 97
(br 130
(br 74
(k 7 5 12 0x13d3aa444dc6c264d68f23e10b92ba4f51fa3aa6f1f3787b02245675369be5221c6d3286f29ea5a6e47c6f729d436a3a517f96c749de888e51d25b3bc6ca65fe1faff0ff7ea643a5fe9391f859de5d5086ccac90c2cfd10b1fb1b2ecb4de731fa1fa3f51e6f1e67ebfe3a97)
(k 8 5 12 0xff1592b33b9e93d989bc19cde8913d364f2990673c92e1bc379b43789ea62677796d1211f414549b91b2d8398b6b7a5cf42d8d615c5b39c7c9702d8712795cba24e226773d369bd227529a25c7cadea2535de12eff12536937504deb76c8379b496c6c96833cb4c3370db0d8590f0793c6469b06d378790da449bde2ef039c6c1053f2f91e6d5085d1b28f224deb79e843e5a2dc2b96c96c3cba7909988a5c3661a2828c97522246b24f52d0f2b7989bdca851234a5e23c50a1de3bdfe2b6858f6ef919e4348690d30b339bd1e2a216cba6f08f34847df35111e39cf421cd329379b522ad))
(k 8 5 12 0x1fb111fa26423d0b96d66222047fa642da5444844bfcb6758eb944de16969fa4dc479373d7c8991fe479d47f91e958ebd41331b43c7ca75fa4f496c2cfd06dc49de13736cf6167ed343985b27a6d4a87f96c7312a23e7a8507539887ccd0e9d85be4123549d50e2642661654c8c3fcb70f4ac75eaa10f3358fd3ca7a3f533226ffa68424de91cf41d67a4953afd7c849e7a9913240840a1dea9d1029eab41ea8f35a0210ea90d7270f535ccc8c8f70f9e901101466464f5434b266892d9d63a0de16d0f650ea8986d0759e96d0f2508940837a7a6d08937c74eae594bc41ec7f913138e9113d50a3cc3dc4d3a3947ec441bcf37a92d7ebe424675206762369b9e847c3dca79c752a97))
(br 91
(k 8 5 13 0x3140da48ca5de42e22e522274885a6c85a5b110ea598874cc75ca2227ab1412213436a46cb3d9489921e3a88b95070f18a3fc43a2210f9ec2c874cb9566a10e5949fa0eb1f05b36a1c2d916958e88e91695315e60c31d226495fa0954d895459b67ac57cbc443cf91f243e16351f243e17270de879f23c4893dcf446483368ff3a420dfa733a88310b8785742ce6754883f4ea8ec6c1be4e244ce2e52987c2d32e559841841cecb70b0de991ea4dcff10241bd532c50ae7884d87844bc4ce43c631f231bc4265e2673c8789e4b69507b10f3d90f85b94f23bd06854d8951d43a90a5b02ea15ca24485478e522478a15de8311947c47e330b23e2d919859d5223bd8a3c48ebfc894a81070bab8989750d8792b0419b95db2e5429e51705)
(k 7 5 11 0x2141de27a0cea27b1147445e828ebc52afd1de47e5a3bcf63bc36c2c1b4fd9ea5542f50f94e9191ff1d1b2475fa9550b14378ff778ef8580aa88bf4de1bddf5704466efd37836ca5de2bb117f99c3fcce364c61e47e8fd96be4de9b4a91f3fc418888d3593391125b4708398d64e73703dc7e7a3d63ad90de216ef41a458b05))))))
(br 91
(br 98
(br 77
(br 130
(k 8 5 11 0x27f2536b5487ca4285fa43d3337216123298f82d8df298688fca49da46ff9882dcfc458b71f23f1b13f98a3eff4a8bf418489126f1226ca64369197ebe40a26f3c833a457f0b0e642d1b2d82dced222b6ff0818c9e5b28d9bbcc4c9aa0e6814b57e2247c9ec19d125d11227845975326f122265160daf94c502bf9b8264e6879bc4c8d548898a4616bf41bd49392713b2d9fb3f9295f3f66e2532517ef91fe7b0ff43e52106f5107314495eb64b5310892367a4c4f28dcdc184399451a2057e3cc943d8f21eebe4583ca34ff2da563ef1)
(br 120
(k 7 5 10 0x24a8c944b6cf4ac840c94a25b4832db259ebe421a815287ecdd2527e27c5c36942083349b513296a86d295f2bf02da352d24aff9490925a9dc8c84c5c27b1faba664cd16494db296a88fa1f293f47e8236465b40c95f295)
(k 8 5 14 0x1599bc6420e522daa14666e47ef73d0478d2bf9ba7e47c42943373d93747ef72529a1b51e8accc4dd7e26632fd1324751e286530f11f919fe2331724623e1e41a64ff8e820617291e4fb21e2662248dfe8d4a84a9e4d9157a6d24408671cd1b2921a969424650256c2034d0670fa73c1cdcaed90ce11669a6ccd1b115fb94475aa10b3114223e5b0b2621f49cab26d85a94339ff1d11d1232da4885a2e858490b4f4a10da48cb5099cb5428942f95fbd4252f94367a23f0d6d8f923edb5091f086a463edb8c90d2951d3e44a6d28e9557a88889194cde1a810a68a30b9b92926f5b3193c84884a465a4fc4694d4b499cc622262832265337868948993d6631f2b68fcdc8892986aab337f99c0b64f25afd25a919f8852047c9b440a447cbf66e1a48d03f9b8d3292031d99901256f911aa4a031d8f9cd7ef3)))
(br 76
(br 69
(k 8 5 13 0x4b44648f80847a43014649293704d48cb5eabf85d34575ce484a6a429196a1a72ca436e1e1fb657d890a572d7392d5f85fb6498c3d1b11088cddfa9e94a7abe442c3cc85ce7d9210f30b878909743d217190e685a3473a4211f1911f0f859e6ae2545fa3e571d032a367e48496ca48d7782464e2466ee71f273c3c7993d05d98d6c9dc942457f377391d43df36f218869dc134ee7910f3ba3429652434fd90846c3cfd989948793f1f626cddde1fb313d426a62791b28d1c8779dccb830ca3bc9a1e64d738ef26ef346a44ae244791eaf91eb1d1e64a5de8d8f90d11a7511e1748d39cac47a441eb5b4190f21e8d9b94d7799424b198d93d4b653631f28f93787937779e61705)
(k 6 5 9 0x12d416167c9cc488f5879337792d4dc7cc3c26f0573dbdb6244ef13782894995f2db10d6d89eb6eaf11858ef09185c144a52292896c8446a460a1bde67cb6ce683))
(k 8 5 13 0x4288c92590c14e621492a16737c92127e23d3f39c14479299f865253698f81cc8234cdc2170592a3cda24b377ebe4f6db0b63787ea548595794c15de35457094c14ba99bbc4a5059b8f98792d0d5414bb291ab337799df621f0b0f97e922378abc14f9479cdb68308d1058f905479b44151ee73d8bf43c39e1e47dbc2fde73311f0b046cde02829ea21634afde6911276d8db8784ad4cf317edbb784ac3cef20a7c8f987b6cae1defb9990512982be421a99ca6da4f50141440c652220b2977bce16674188326ef323a4a5022030b445de7a888bbd1b0f0818791177bec242ef23c4a9be0226f013a9e6e70921de8389bc44683786777a0e528d929788831072986c1516a5)))
(br 108
(br 82
(k 7 5 11 0x19c738f5415fe1bc949057fa85223947fa3f054681b5ce39dd33947b0c26eff7a8a10fa42cff4751a614387d23446bfc7a9fe8c892ca47abfe466d748f53fc8d84f11a858e92bca51b36d64418e946846cddfe6782a6c216ef2e81ca5d77c2dd212974b951a3e40dabd74c2c8ea361e1f48ebfc4ddff390ff8a9743fd37a0a3a13b3ea3aff9cc4c0db3947a2ae97391f10f1313737a0e0a8b)
(br 77
(k 8 5 12 0x2044464a50a648589b95c873e54219c86c2c26c740e31f8aa3af95f881265ca7d10e4c54106750a830b5f90f3fc57053666431f42ba057f1172a1474af44348cc2c9d8e31d222388466724f47a1c8c848c6652e92521cc45ca4578e82b88a4385739dee22bf72a3437887c2c9a0de914c81229fcdd1f2bafc3c90620cae992424fc8f9290621b0b5fbd50a1231f112e90949548974a0d7a2fc7fcac33c34949fe8fbcc42d1b8ca1a831e6488570b7231ce5250d1b1fe8dbce3a712364a4c2246730de388911c4e64f2b93f0aeff1231f79cdd1b05)
(k 8 5 12 0x2244688d8281ce36e573a3c7297e43c5f8f544c2d0eb30bd948855f9e63bc77c2ce6831ea222434838e9e5ca2032522220e3ae573850616f55f88327ae7394418899dc3ce528346886a3c8372a443c88f3691321683469cb1d26e226165f93743506f582a2c39a1618447cf4da475ce133370de837988cbcc505fe20de7057e8ff2fc7fc142b861c16373d1f24dc0e675acaa32503db0e3647cf60a6d10621c2ba0d32107377c9f5ea12b42ce70513d08e9cceb4182c6dcaa1)))
(br 68
(br 130
(k 8 5 13 0x129122ef6a8878ba833bd7aa10574a8988a19b95d7a2f65a4a4916a9d29b1420fd78a84f6057788ff282f15f8798de574ca5474a1a3fd42bd1fa55ca17a8accf44b77b543f52a354ff1dea136a35361136da1c504b36a8655e91a7b079b6d0e9908d3c88d3c4469c446cdd7e9b39836e6ebd11d5ea642fcba15c8eafc3d4ae6f4ca55171f094ba443acc355373d8bd35506670be2345f9b898b6c6dcdd1e252831066d779cd4218625a7e90a3bd7b313d506671723d51e21c90a0dde7310f7a88520dde17b293d4969fab9b1a2d322f45ea0caea1e9508b19e6e0ce953790d4dd7ef308b4a94247a1ef510f4686717b1594894d5c999b8b4a4441a2b576abbd370b)
(k 8 5 11 0x2021e2731116da640e71b80d54ea23a85a0c78a228b0db42d0642c78c7485ae51699115a0a3a19c80bbe229b4abf439e02508ea4346da6d0a11d80a0c8b074c3c81418e93fd1a9b4a821d0b419429b142e78aaf426c8750a024dca185843a847891b3c506958e89bc2cfb1fe21ce646c47536ff8a94d5053d212e985a857af507a9e2870ef85a0c1b6f10db73c2d1a731097393d3d48ea12e785a2d521d4bf186ef1de7ac2c44e3a7a8f52366dbc4e71f50841a844aa220fd33a1d420fd889e5157dbbc56c739491d7e91727b1d9991d27b2923a4251d43cccfd23a6d92d5fa52738fbc536d5))
(br 133
(k 8 5 13 0x12ad51cd1a1d3054a43d66e235de731ead550b0c214474763a68298bfc0ee6e3d5aa671317f9cd42b30d5123050fd82ba5420e54694a3d543230e5468d51fae90daf5509cd868f105354e64161e23d4a0e64a9fb0510550a95d23d43d6621eb3139bfc7a9aa354cf0f599ec474e98784ac1481152d521274bfc3567a294faef738a9095195ea995f89912a395de2a5d223c9517ae93cc3c3e9323fc2f5d28f5291511ee53547fc75094ab9c21f370e52ba6e9523cb94cc142660a748a911e997aafeca39c5c91f0507d73aa4e68b26e2fd0fb2a463bd1a1d3290749b50f3704f50f3774c3d4a20aef50882ba482bf49908d11a9982bbce63a4a0a32829fa99095729aa1e499137175d2a58c9572960aef06f0fd7ac9ecabf1324a47ea64ae262a91ea205ca3d63a4ddfa9927a7a894cf5de36d02a5b2c3d1683)
(k 7 5 10 0xe717f1d4191b2aa7314d78c741cd7ee546877a362fdcb111e23c5eb1d45aa472873aa4f52367a929729769a4948ac65295e8b92525c974618f641c8e7a39c47c8c8fa671910e23e66f18ea942ca8b17ef3888e724620c8b9ba55ca3cdea1e47d93f78bf42fde220df639cf545d5e3a99)))))
(br 77
(br 82
(br 108
(k 7 5 12 0x25d032312b0b0ce20436a761ee904bc452a21e35c75ea1b48d74b0c4a8a143be44444ea36f513b1d9188091f43c7632f31ea1ed438a861141475eb5750d0e3d5d2444f50919ddeb1d9091d11d7ac847aba5424a51d46bfc859e625d1e3ce6e3cc3a6168f8d879cac8fa569511979cddfe3cc79ca4ff06fbe837cdc37c6cb621c79ca47c9e7374b88d0f68d9b4af591d21424391b377f99e4705)
(br 98
(k 8 5 12 0x4a48591fbdcf48accc47a2a5b44ec751587847a84db392324694220a19cc7370c723252bf09493d1e7fa8427a0cdb250508a147c8e4212736a670b293175f91d41442d7f397c88e9f50511d3e8993d90548e37217fbd41bcda1ee5a7ca0a2fd3303dce64af98b83e54d92d3c949f446a54468673da47057fbc44191613c632d836e668d07e415fe5b20cce1e2951062bb0d458205298592a8b2d845d1c9b92b1f0834a61b0b36c14de2235711daba04404d64a4de20c3498c2c91f34d447890b8c841da652491064a49bcf50227b1fbdbe4da4f1292be11a391fccd060f53e63e3d63a3e6335d2666b3e99d7ef3)
(br 78
(k 8 5 14 0x90c8c15790cf5aa46c2c8c93b0b73d08710ebf0b65fcf632596a92311f4cd0f1908cd3e76bf8e92908d94c8c4ce6e4cc8390c648591a4e63a1399d9752d94afe1af306f1adf6164908878a924e7190c74de3d9ac8e91d7f9aa874b821e77392aaa0bfc4b63a4b672f35fbd48e9574cc16cdaa96a9010dad579899c5c4766694bfca9a6611f36a67196abcd7e23e6d10f7dc74368419b48fa4b0f8eaa5b6f1216233172721c6830b8792e17e8fbfc789ec5fc2dea3cc79a5c6d90b4cc91ca5e68d1b678c941ede685a0e1a06725e1e7b8aba46d9393cd7e4648ea4af108792a363e1021b7254ac6da46ff8ea34831b61ac7490179a1e3e3a4f17fa5e6647c8f92d8ab6c42d3796bd447d2e2be4ba1e5a47de3430838aba61ef9)
(k 7 5 11 0x4697f2946c7a8f54a5f23e48d1f22157a971eb1b12e72ca64686a3c438de2d83ebcc999c52e1dc999f26716c47de63bcc60851e9a6422da5e4623c91bbcdb7d86d0da8d21a16e7a4c8f349e768523a908da36e3e3e62a875fb5430c2fe771d48daa4cd1f43454a7e21d4d10f5799c75b64642fe671d0875fc35e6f1))))
(br 106
(k 8 5 13 0x3d4db1f28d137829390de837a8fd45511091456825640d4ba9194c15de8904d3c90a122414e6f3468e51faf31fa48c7c19de27e8f31cd1a4d4490b24aff1fa0b71fab9bc2a88cbcdfa8d4eafc468acbccf1267238f842a64919e68d5f84bcf496a1c7f93b43afc94c143f60a434fd5f8bf1c50525afd8f823646bf80bcc47e0a80bd48b8fd1331d283057f90520a9ed464627f3d80bc512103251e242dfa6f12e25deb2122e42499d247c86b9da2f257a93d25de63f51abf4eacc4f4b64a8da0ce4f4b7572163be520bb2179a2d3a3ed320fd77a844f5b6f103792b96bd5422123bbce320de6d11d495fe9eccc0df373bd421b64b1f78a750ea9)
(br 94
(k 8 5 11 0x47516f30819ba648d86779845c7e6e1166cbcce28909d74a34274de1057f9bcd62250e365d21b3050d982cdc3786f90c05e697043bfce911d7fbcd2e2629546ab48d91b19c39b6e6e1ccff778f3246ef85882a9aff14182bbc47a463a5ff0b7a8ff20c1863782bbe2a10930bbc3bdfe6d8ef3d909378871de4530ba5150f61e741112c32b27b20cba1bc918c325749371fe19e164f0de592b27ca1e1ecacd5e466143bd53aa1)
(k 8 5 13 0x8d9bc14474fd7fb142360a2fc5097e857aacc5f810b118683ebf5febf62aa4788e54690d0faf1548970f223af18089942bd44b9e2468ff1119690b33cdc2b9c60ae51caa944837c144c91b7a9f443d02856c83c4dead04093343c94508def356be48d4eb0c0e68d828f94e91d26f052324dd0592a1ef91fe9962888bf4275fac307fbf58a9954892bc48e90a25e2a0ce6f1e250a1c3692a40a471d92be47986947813cd27e88f87be4de1346f11e7f8ff23e1ef946b155adb))))
(br 89
(br 106
(br 78
(k 8 5 11 0x8339c923cd0b7e9bc3c64b1f0f61ee462166f216339edea4643da349191a48d594ec673dc05cf0f12d8f8204cf0f21e7b618494fd3dc7dfe2344697441a04ff73c4c8b8a9878a99187ea8446e3e3fc4f632548e26f35a5de6246acc3c49cde25b0b50ca19dcf70973c843fc45b9c79923419563207737bcc3ba66ff7e87aa2e1647d331cf271fe11733739e7190f38c8f545c2d0204ba58de6d085904db0912942e12505fa4bbcd1abf)
(br 68
(k 8 5 11 0x9b92da4bf45c90e3c4e68d0fd788b921c4a491cf5e21edce7346c0440433c3d0e1cf0f8290109ea5a677ebcd7f0b03a9be1e2e487c4c788e7859cd1aa91ce07fc4de28d10ea907b789e623b497fbf63e2fc4c9e66f20a7b10572c7c7982bb94879fa673d8bf0d26f45cdc87a0e16a1035aa61e7388b08d919ad3f0f24a50f0f12379afe0243c82b9478aa443dcac30fd1faf15fa0aff0873591d4049ed2452637597ebce3e97)
(k 8 5 11 0x39c61c3c7390f1bd168d0ff3c906414e73988793d919e4ce20a7324287a0a1e4e68b378f50939bdea8b5fa6473a664187b20a832223d99e1e2641f32bb6a92444f39ba1c837ea847983cc2e1e5f8e539e8e1e4418cebf918731233d57f1b0e68b378f108d27afc3d6170f51c2166787873a34aba0d7f2303dc8e1e43e7203dc8e7b0f428bd0e4858d28d459bcd62326f2327e9ce2468788513954de9917a7ea1c46e7a43852e0f0f738fd79a345e88ec644ec6f79bf53230c37c8c4260ee71faf3469d52f01)))
(br 94
(k 8 5 12 0x1251869724a46c8793d6c9ee2e24b0f85a7413b23809177e88927443d3aa185bd42863e4042048b9bc7cbe23446c0447d377eb643f66ea127a3d5423a51a9d3790108d4b602869ac80cfc406369bc7d2ef304cb64be364de12580882995b21d48cb64bf3f132858e924a44c15030f9486cba446652495d25f0ce0818599d062043aa352e1d30b3d81eeb2e9b7c3c95892cf6324262a49cac925155d36f879bd3ae70e92427350889a1c3d50e990a1c15157ea5d1239c43c84d65d28d1e6749bc233213a5fa266e946a5d3aff)
(k 8 5 12 0x948f14b81cd1215329a5a1e16e51291227321e8950c142e92943cde17294cf4a393737c145ca2407346c2d0e122793a93d246b913b8ca4f3f35c0420a6f20b2985b65ca2146c90111d5fa742429d9bd94eafd13a548a9968ff5088d9dc3f53b0111d45d070b5fbd48588322c2e52e8946c15e699036478c0532fd14212f014caa454a15ea1131111d739d4414d9348439f47ec1444c74ea972323c83cc04ea42d122ba8dc2c8dbf5b299728a15687c9bc3644591e32e7093a5e3a0673e8fd3aa5d332107b2064a4947b10a949531573c4d3a25c8e887a5e0ae521e0fd37ba437bcc72a250f0b1e21221beb289ca51172c04798f37e8fd3787fc94e789a751ac3)))
(br 97
(br 75
(k 8 5 12 0x1151338ebc499a3c729218ec9ca7a3e948f115778d3d1f8eaa44f4918797f9e23c5cb1d11123b1f72a344390f21e951ca7a90e5b8fb5552890e923b392567dc9c3fe928ea0a8d52b643ea264a8a56d890a94e24548fbcc8a89cb9e6713172878c839e26b9468991c47991f0ea5b9186abd55f51c4f63b1f37a1c42490942f58e8284ea23b2d8fbd5aa951292962a21e99b55e2db548f90fa8082887337a55ea24a89bc5fe23e9579aa44c8f37cae5fa9d)
(br 71
(k 8 5 12 0x19c36e1e33d3c1b66d9b9cc398736a93724ae91d2ef33c8c43a0a4ac7fcdc82ba44ac961e4e9414e6ef85a244f6ae5090f8c894c546d8c629f3d368db7ec15d211550c2419e122426791c15dead26e06324af936cde9e21f4f147acc8c3be0a4544566f4f13325c8dd26750890d2c455b6651bc4f4a5cccce0da719c90b1f6953290d378ef24a8ea52b919d1a6b808bd474748fb9c98c73a4239dd31901d3379cbd51d50c2c82905428e91730533a35b2a514a928a5388849ad211c6322f452c55de4944a90b6dbe4a5328e71e3292327ea16f9294de1fb1d0fd42e7a42db6f91158c843d0ef5858f97e8424e69577af5423f473a947e9235ca1c5c873998a543c474cf3373b6d1a9d)
(br 67
(k 8 5 12 0x1e639a343a4fd254b91b6d5468991257e90d445ca8d0f578846d5e527580827e73728e53c5aa8d44aa4798e92f4ce20af3244e61de6715c3a482bce3e779ce524f4a91fa6f36daa1e27ab54247373a61624688c2c4462a7b77af5126ca8443d334267a5c8206530977825613155486f0f53a9f4494ca44c92c64929faf99e8778549ac7e0558c9ae7b2594ab41faf90b61463236e4b1d99ae5e23d48cbf52910f7ab541f34b7a885ce509779fabd1333d5aa17a4cdaa8b8c91f1b70f23e6f7e887ca5df531233c4b63c65210f94bc5aa5ac7b2664a5aaf13ce322662466787bd4f3858f50db3abe5fb3d50909096976661b71d7e9333bcfd5ea84429e67eae51a9d)
(k 8 5 14 0xad0f95287cc3c3991b52c155a6f1e212a0df1132bf433b951a42c37ca4254df1d3a8e506f72c3ce71b6f10de4cd1d789d54b01074bfc82905749e65f858e51ea7887ac2c4aca61ed51ca475ce2af3d20f1d879d552892163fc7390f39e271d0ca2548cae69f05468e9236185fe4847fba6721cc2c1b44763eff82a3542d90f37e9de0992064a6a94b13788ad24a7114aef14aa97383fe4a6ac4d1a3f47ebfc25325879fadb23a11d5697275079c7572a59989ed2c209b7339496c4043ac555222b2913d8c9d41c4a24247cc947fc74eb3356b9c5ea26a103bdff1323adb5ca34ce1e6ad1ea3d5aa285cf2124a42515405ce1acfd78b6c7a97a2a46b73a54de9d))))
(br 109
(br 82
(k 8 5 12 0x670f18ea5c4bb14434839c53a0eb0b22a8ebe60243515075415d30b046cec27c8dcf014288511a235729d0ba858ca1e68546c048e84951f2af0178c755229e4f5d3338596d0e1e2a91d28d1d21d6528a9c4218b2c510a165f247443cfde7014b9ac4b5f23e5aa54848be44f5cea98a8f92431d0b655d238e8f946a749ea3a3c5520f39ea2b191e69fd96de6b808484ce99236176df190ce55c864ed2335c0447602b792311d80cfcd6f30439290f2526d13f92a4e52e524566e67adbe58a133310da48c644789ba7b19429d413d1d2151f010878689d4f44790b053aba4bb9152446253c4e862da68647cdcb64048ad2c9295962cdd2733be61683)
(k 7 5 10 0x10b235150733f485b55121aa85bf43a5fa3f51e1f325355168d4e89712182885bf5f28b0f9369333990526e4161ef945a358aa10f3202405e240480bc52b5344485892d053a992161338ec05e68d7e92d3f58aa9))
(k 8 5 13 0x1fa9909d202316226b091c753a974caa42a50e1248527933267514849da66f1216f529e8c8974ce3a4a4674688d2148ca1648d234f9eb5496a664691d8588d9fc34859524ed33789ea75808a95bc94894b56331b1f22af1d5486acee3210d48cec86cfe526b03f07f578e9aa4748e9c4ab972a91d254a34d73310d4b486ae4435736f439191eb171bc46a449e9d321278868d54a6673726686a3b4f33c2d3a1ce234d61d6166d1798581fcf4d691057cc76d99837c65221111fcccd6670d69980e49f0b258a91e3314a882a1a694896d8aa511b4f447c758a222c50d982c2d1a235520fd2353a2358a22423523051f21bd8af585a85aa8b))))))))
(br 108
(br 91
(br 69
(br 130
(br 82
(k 8 5 12 0x1251948f9dc92a3c7489132a344f52587a0c296f5a386f8fc6c9d9254ed438794344e8e1de3ef12864791314f2b7388f9f48ea3e504caa7468468b627b1d7aca52141bfc37887a3c7fb9c839e95f11e6f20dca1653d23615e523e9851b370e91951a3a4651d2a3a3cde23ce70dee50fa4949296c929bd1e619b846a444951d1bd1e61788a69dc1469ae70b23cc799f4c28d20dff9107f4fc538ff1b111a6bfe569089091d8ab9cca23aff12157cba7f4191323e47e372b1115ecdc8f8a68f9af9342ea3c7cc7e6e3cc61a3ef58dcf4de89)
(k 8 5 12 0x5fc9473c3473a051507541a245f83c9cdf28d1371fe738a90b4489f9b40de6136a441857e859288311f489bc3793de61068110b36acc8fa25d2bd1ca4558a47c9ba3ef921e9f8b341912e926e495661c62a3a5154487fc540e68f9b90992dbc47a0d0ae75e874af4439fc789eaa69ec95a3e2ebe51aa711d24a4de7ae75e9371dc7f2264d95d1a4fd1f3c443616f51261bcae8589ba3e6f7992b4949ba4a21e6f41cf5cebd0ae21688ca51d8785166e6f8fb956604d106f35ed148d9e63cd7b1d055418c321b0b42bd51227af50bb1d23a4748ec95e6bd13720dea8509b95a3a1e31da6a35f299))
(br 95
(k 8 5 12 0x2168ab9c3c9e2891ce4ddf28d10d0479dc54224758a86d0db1533cde1621a75495d2bd086b9dca01ce83150e686a1e4cdceb33ab963a13341cfa398e74ec86c1c5063b153ab962239d1146aa4468ca10c659284791d3290b258082a9fc44c2e1a0ca95d1444498c2cca2630b36c95d24351f1319291b0b11343e62f17e91d4450d21a890e24741963b299f88f24e564466ef9628710da8d21e23c659b8a0c7d670b11a4a66eff041d2cca4748ebfc7f46be5ea99)
(br 115
(br 82
(k 7 5 10 0x809963a0d31927665076518a9f4289fe80af44ee9a9b84eddf1d7894117a9d919a6bfe2a5d2222367fc64f90bd9c9378dd062a3c4888ff3291b78c863a11d87bc478c864b130651d51e2429ca3c2ecdcda465452336f42c9b9d43e9121f4893ac462ae9)
(k 8 5 12 0x43c24e3b071127c87c827ca6268d53838c744463b1310d3292b3cc8486a248e91d9e89ec3e26f94cb14a09092630d8e9f2234fa0f192a644788f8abe4a24948ea34494a29911d4c91d45447c95f25d11153c367a0deb329c4de324dc9ba3e23157491513288a3a19428a4d1d8a8296517fc55257c9c4276495e33387acc455ff3789ab48a828a7b253a51e44c2258a4acb3a2821a0c8942c345048d898f93cc7490a021bc86c3d664753d44df223c478d2e936c95321127508136c95362830f22aff21e4f10a8aa242361aa98859288546c42d65ff1324ae913b8686d225fe45489478711fe8510f23c940f64742820d0b3d8cc54a247525424a28833fd0b0dac9e54ebd))
(br 120
(k 8 5 12 0x4c9b43794b234879be26a509ec7caa629417e81b64a4967aad086194fea50b39ec7e3af3087a5a363c8a5d151a2ca753681b672b926621e972121e46c4fe8687a591a52d07135291b1129910e4c8a71b51b1d7e9210998f81ee971f0db1d43a348fa3a47dd247642a57abfc252a7898328ff42a6426456a1d0a29d8b1f7e899ab41fd335694a87153568ad504f31f1233d2a654e7e1bc1fd5a990ad37a96bf139282642d88744ccb3f92ab447e9689a963af9)
(k 8 5 12 0x1131d288b94c51664d89b74af4888a6a168ebbce52e8899f47f8ff85ce4454e522a72a3ca69caef859fe5d74a947e8c51fea59e9115342ea9421c7fab4f6fd7790b7290d04dd34e641c6d869d43bd0788b94aea220b3294e502a574a3429532295de898990573aaf43e9caa52ca14a7d72852d4d7b111321ea137298a9f54a264ae88136a944cbf57b0b748ad10b4f55b1108f888a5bfc06d98c95330b5eba47f82b64a9988883a663ae53e4f20e6750f70d21a94b94a0bd47a840ba443bd54b0b0877e9317288120e471367374c442962226483853cc533aca1dca0da52bfdeb1d27a8ebe51b0f)))))
(br 77
(br 72
(k 8 5 13 0x21642e4a3c4e786a642664a495faf9132265e60f192ab5f33d21a789ce234f122aad0534ff2bc8c7b46b9652e90f52164c446d1b0b7a9b532494494af3f4543abc486a362cc1d2673a9b616f508d2327536b965219c85a4642e330923244c3421337277258c82771b3aca481506d210d5530c557a14210b13cae9946bd48aaf5f2bf0e529a749f4a097e0b3a09cdcafd3a81e28533afc2a90af911e0574299d7e216e5379b5321e246cf385893739b41bc9e7b0f34369a7e8f10c309386b9d7f3f0f2739ee4a752658a11223d1f7c9bc7c886a0d0a16c339bce24fe4a1cc494af3b08193c2d7ee75e829d333d07fcf4f227bcc4263e19c4f7f9093957eb493d4cd343d67a1cce55fc6c3c83a95d7e3c4570ae7727cfc788f53fd0f1ea7fa1e4d1c49e7b25216e3e13e460e2bf14d5fc247939be51b05)
(br 130
(k 7 5 12 0x4849191e48e7f2524642e4abf057289067d07b10b9b9b502e5282a290228bf42791f9f91f7c8f939828bfcbf15b7f97f1b91a347287fc6dea3d52517e4d3191f09a1b51af5046c8dea11b237f8b3868ec3e9f209a4f448f11e3659195cce1e415cfa7ac3c15e46ff39a644186711e7f9cc85844c2e362ce4abf73af43e86d2347a85746c6c46bc4339061e2a1618438a26746bfe46a5)
(k 8 5 12 0x3fc505fe3d532a11fa1e643ce772acd3221eb314e1ed1a90ab62243c3fe3e40a8478a1e3e90946b1429e62424fd468ff10cd2ad22a9291f2632578d2df27911e7c8e54c8f53cc72a82ff0455cb4d7fc8c7fa647abe54206d8c8f591bfc3d9eb0d4691f4848fbf447dfaf32b22b4a592be5e28708fbc4107318d848dfea099e16f54c91522b2b1128ac6c22a5733cfce588846ede2729b99e170d033d6c84d3490a62752891b1cd024c498cf68315115a0a464544de1a6785c957abf)))
(br 73
(br 130
(k 7 5 13 0x7325617f2b8eb9426eff434962e4f67ca34958f96287d4687c8fa04b36be51b0914545656e539a845f8509cee53d6563d44a63a284ce12cf32b7ca641d2e529a1e2bf929ca6d1e249ce539bf4ea2e816cbb3f1133ce7e17e7384be42e9194f5fe5fc8d1a11a5b01e4da8d2dbfd4e17f0b4ca443fcf60b395b94ba1ed1a5e884be47c93d91bcc3d9271ff2346a1af527a5ca1ae558825cac5fc2d3285)
(br 95
(k 6 5 9 0xe518a7c96c9903fe2a368ff4461a5b07da69fe85bd562850fa24a85588749e488b967623a5926488ba40e26d9488da091d50b96561b44cbf484bd6167f)
(k 8 5 12 0xf315af944c11b135683d4e594ba61639472a8444d427b15a50c2ce61f274a34468f57ca84b6ff0ce44d1a42c73c4c465cae9949195ebbc3a4ce1deb17a8ef1e33f11a2468d748949d5ce3a4928a18abbe1667568e70ff508a1749d4838ff91877c8d628d72aa42d8e53d4ef5891311377af4b107b3c9628d8c87926415aff3dbe5e23cc1e616990ea45484a3c329fe6758ab44c8ff11e3bd330b22a2e5de445ff2b58b95ce851f21e5fa628a0bf5d20fa46c2474ce5ea2c4c51628d162858c53f696831625e87546ba444485a0dd2e58c8e90f956cfc791fe0ad2da1e7e314f33b0797c91a252f9569ede20ba184a1174ea7b20e0cb118aba4838a120e369964a4ac638aac415a7b33859264ba264f2c5132096454a21a4db2b58b95ce7f)))
(br 89
(br 63
(k 7 5 11 0x3c50507b82af4729e23a446cf63d474c2d070523a0ba37c74f6f144a940ca5d5290b1f279878e55f87ebcc79c6de205d41a960a91162529394a5ea0454929469a6d58cddca2b4f5102fd7984a4faf510e1f6c6a504578ab5f249ce51e26d2367d03f4ca514288dcf47d52a2442c419f5ea2172707b849231f12b3ad141f43e92728bf61737729ce0aa1)
(br 72
(k 8 5 11 0x11b1ec1d4455cea57496c7e8295d27b7393c44d4a4ddf2094cf4f67ebe5e31f1d23d852ba44a5d27b73842bf4f57c850b94729e44a5cb590e594ba6170f041ca420e16f97a9ca5eafc538869dca72d85b21c125738e549646a12b9ec9e1e25b03c9ede2a10ee430729ccb6a7074ca6a24a45ccadcb0b87872c6c872360f585a14ce995f91b10f0b052bc5427b0570cd4a394f11e2a53d96c174bf1427d7a85fa8499729ce3f05)
(k 8 5 12 0x3daf47886f278f143a940f586c1562958f3106186738fc148b819563057aafe365044dcce8710610ccb0f05648332c6deabf85a647887d5890b728f1216871ce394f585a647984fe37237a839c2dcab1a68ad3cc9595946e16e51faf5a088a9317ecdc5294d7ebc5f221c3d87b2da043ba3e24b3f24b2716229d1f3dcf5ea4fd2372c6c174a8bd64a7e8f90a791bd67af128a20c3dbc40f61754f4d8fc6dea4ac8fc2c10b1ee9b098fc6dca7382a844180a1995eabf859dc5f849deabf85a0c8f82c5cb0b879cd323d441a95121ea252a139c2d0ea9)))
(br 97
(br 82
(k 8 5 11 0x3c410c92c3c8db9c96395219ca3c226ff3a8777291b236ff234f17a9253fc789cf1b1728fa344fe363d4f146c8c37a260a7b2a439d153d8949cf157491b1e25b05d2b615e3ee91e325b18e5073d0692ff3c69a7b23632a3e0a9111b44820a5d8d91b4792c224ca7b16dce1ed3f242495371378dd6c6d82d3439c7ad2cf62365d378b71d7883bb94f5037bc63b131cae92220cb1b2783da3c912e4ba3d50b44c151a7f)
(br 70
(k 8 5 12 0x4366e67105369123d61e7323e9f8fa5c90f0f14297d425b20a3d4e68f1521e43c97c7a8e53d67e416b66d13b369e26f2da9c2e4961725b11d7888714b8eafdea3a439afdcaa9089a6ef1258e6990997a85faa4e62e4966d98899236549cc154f10e6f38289fd351b0da5d27ee97a9524b449fc415e21eb0511d739e58a0ca87b94f558843c441ff237aac4869ea3c57305428fd162f50a77a8f19182ec6e3f0518a11b95bfd1f82a45427b)
(k 8 5 12 0x24482b145c9f20ed62394e72c60a850bf48aa446de28797e4143e4fe42afdea11b3fafc1fc44bfc1d9ce36e76288792ce748dca9926213f929edf21499fc960a3e47cc15e610e1dc4dd1f4d1f56223d4d1f43d90ba68fa877c87b282770f63c67e257378483dbc6373d26e7d2464dc7891e544ef4d9285b23c7f9ec9587bad8899fa471b9e9b60a857a8fd1317e8849767a89be48987391f250f6fd82a458aa1)))
(k 8 5 11 0x79098c2dce9917a3fd32262f95089143bf48e94e3e5322f4991324b1f25b9eb14778b610a5d234859b442e8289216f907fac6372350bd43d5620f59bcc6163a4236398589108ebc67e6d21a3c8e93321bfcb61e28cc6c4fd1e42deae91eab13fa947c91a528572644694e6d224a58d8a5858528e68f08d52852c849ec8deaff16293a4615e4b3f42817616f921642c4c8992ec6dea891622261608d7fa7e5d0ee89a5a94ff05))))))
(br 97
(br 126
(br 130
(k 7 5 10 0x379fe46849cfd3d12e8578a849391f7286f07337a8417d162157e998d8430494ca6b2e845afd2699788959e2935cacc52d1e23c3dc5d2a10e6b29a7b4688ab141cd1e2366f2ea5443de28d4890f24c28656ff126495272d8e5878bd1e269379cc21cd6292e55c94b0a1a6cadfe1cc3d892d66966f12a245424edca5b8d9750a1732b24c47cf6396566f07ba78a28e5a7a7e6795bfd2ea7)
(br 95
(k 8 5 13 0x2a44cacc5e9329308dacd414c853e62991328daf5d30b2364b81e34d42a2c8d9e2a0a848f90d2274195a5d325ebfc27e99d64999c55217c49a3d4207fa5aa69d0a7d2e631b0be4bbfd322368b02fa1e8b7f86f33aa51a1c4a093f7a88b3286f1c8e221c9b23d4249cb311622d674b4ca75e21bca8a32711318c92b4cd0f0de73a091938aa44ba35cb1d116282934c94b8b88b45ca59d4458eac550be4536664388d1c52e21d6711)
(k 8 5 14 0x29d312be7fa5ca7acc59a1c7f84bae6233d039aa45ca0454a363a2a622e515229cbd7fba4444274ba7b5391d23a7b2a51a03d9e4ff2a51b1d08d4a9531198821e9e98c7453c452e2625cc75115984684f44aaaa8d98a65fea704ccc44c532ff53847a9d0754d0f1d7ac3c45dea1e7315491304e97d660f74b49c9459859c962ef32262268d08d3c8ac9e63689cc54eff4c8992a42f899bf94e5c9252e50e2ae1727f4986715b9cdfca74093137c96269d01fd32f55389fd3c37cc50e27f4589a363a27a22d1daf9bc22f2789a7a7f256899139883fc4c3fc5e4a8513108737c953a21d1708721e999cc4d0aa77cbc493a22fb)))
(br 130
(br 82
(br 71
(k 8 5 10 0x3ec3d869184968d127316221941d5366792a5c3cd8a912165c8f510b2bcde3610b9bc6dd20cabd18a1dcc51fc826d92a2c629223ec18496971e63ce228d3f84aa4ac503095cda4dd1d37c2d163113749e7a14272c9cc612cf50764ae933d14e8593d1a4f49298c3d8de46e2b192370b488e51ca6b2c672e448d9226506b4451b4283dcede68d3f92515c65222256571a64a6f0e59b89bba62b1911b9bc2d165d0c64da16488770bd3ccc66514b39d3779a34fe236c542cb90ca42ce95e91b4450b2ecdd1689)
(br 141
(k 7 5 11 0xbd24e1a43fe465b246164b67b46a9c14eff91a6c47cee46419e9a2da354e910855c89bbccca23b512161d3519b9bc915984aa25367f0f38f91f8593d3fc1733d475fe3d4328f68d3fd2c46cdc4a91a4de1603face762366f0b2e9be9e1f4f512a9b1ea3281f66f3f47cbec51159bc2d128b)
(k 8 5 12 0x8b4a454429cfe8593836a8536f11199f932242ff256994b83b9fc8d232ff4288cbfd163fdcb110a4c8d1a48d260b71f11b234d88d78837a9c630ce4a51919cf153a35220ce3d8f12573d91a345387b4ac5463e4a94f237fa6d2e2244a5fe6f19ca785d3c465469ed1627f2708b44af48ca352907b44d1995a520ce8b9bbfc49cfa2252946836c962ef13fba49e84dcceff4d8256ff3799d4e0ca7729d2224a90bc49b9224dd5153994fe3fd2e3fc5c862cfe4a7711a859bc4dc32cadfe789fc628b98f895d34bd909492e63a8912b17c909fde24741be562866f197f97516f3)))
(br 76
(k 7 5 11 0xe991a6c7c86d46d2a8b18a9711a889262229321aff17a23d1a7b23af93f8f30774991d46d445091e7dc9d2eb1091c95d27292310b2543c79a2ebe10a4999c9711b25c4bc4c9ee593821a855fba494bcc15d1691c6e16b312a4b936048cfe1b2923ef329b1b035cf43fcce4b8edd323468e73cd113e4912229762847ba4f118a26d0a572768dc5e4ea7)
(br 71
(k 7 5 9 0x12a314853a91a235d2127399266d18a2168b7c9764aa10bd3c895468bd2562a7c874c2c92be50a212e94449390c74a227f4bac474a361bc318ec495f26b9387390abd8c81a64a8d9e6950de91629270c63594d3d9fc628e918b113da5d1aa7)
(k 8 5 13 0x46966a111a42d669b0ce4f5fe396322766f3c64e17aff4d8ff1fe3c8ba7b050cf5e32346a9c46d2a4fc8d6286d04bac64e954288d0849b54193ac5cb110718687f4b90d0fe974489b0da7f08fa4694d44da8d0792b9190db273991906d91cf5377fa144fe4a2f436a36a2236399b64e955387d24c3da341b48d3da547f94991927216874a8bd2fc5161ab3032d461a4de2a7f2128d49a144a4e23fc84a34a614c33a323b958468673abfd364ac848e528c7c3f8af8ee1b3f12a254920ff3f2128d3abfcf697588a0a149b11b5392e85a544985b538f614e5d10e8f8acd44f153c8d0a45a3542e903c9feb14d84da52b3508a88e68925432a342365d9398a46a449389b8e67f8888d167191661c5f32737850d35fe85538589fc3fa233f2428c91d9f87f142a795bfc3997214e733789b1368b0fb190fb517fc7d2ef3))))
(br 82
(br 116
(k 7 5 10 0x9b17f36a528b08f1172985c540d66f45939121a0c6c16d4e17c6547cdcfe5348daa44aa369b8ab9c1f4a99085b093a6aa62ef1246395fe3c44dc8c94c547fb94da1fc2553654c8446622e50a988c54fa23c16e7e7f1ce2328b40a6d7a97053ccc53a6e8f8c94d42c2162ef10fe3c52336ca5ea8d)
(k 8 5 13 0x1412c426dce8cb9429d62f524239cf53284dd16f550a644651a255173edea475e2232e50a73f92b1573a3c3151e23e361532109d2a6426f8e84ea1f1d1268eaa44790f8e92a8d7ac1c2a6460da8b1629b5088b2364eb141371b8aa149e9669b8654e84aa04146429d80a6446e2a0a162a2c3fac66e4ec2334145c56421b445e9b21162f94ea3dce1bc54c745362f2178c942567e2424552a7b7f87f119458a74964251478479fc54c562e12f3d2423fd371d4c83f9bc47a343da5c25e824a487a3d1a2829724eb6a3656b111a25e331372c442c49708f1bd2a8b7a897163118c84648d45c449090229d3a2566e7c921236954d88122c9d11b3f8a145a558b2511e23d162de46a248c974f94e899d551190c75ce4cd5b28aa6cac278b954cc5e2f3))
(br 94
(k 8 5 14 0x1e5271661ec4dace1a8105127a7962c8c0514e91d454f2c51214ba2b195382a7097cc9c8ac645f52e3e53a9b58a3c5884bac65621e3a6287dac451d724ec389ac47a4347868b94264a9d8cc1c839151153fa6d620a27f1157f89511762974f60ff39d353a8f03da636f4fd238689ec662a8553c6c7f8793d91118b3141e3a444b10b19b933afc952e084ac51e3e4fe073479167114e7f2021f2792ce4f592e895425020fea7a9cdf25116314449bc62a053a9088cacca7902a73cc75cef312308d91a4d0a23c9b4b822d3337136e71190fe8588a5d6609991884937234b92112346d451973a154e23cb3232a71162526d3fa6c26c1fd266536884a1422c4dd173185a6446d021d5164351b42a6d66bf12b739412ce4e29d338c91f15f84c8c1b623634da5e4ae9)
(br 70
(k 8 5 11 0x23e3a48d622e45cafc4a4e211e755cac60ee7012a7f8dc44f10798e87fca48cc451d98bcd4ec50870d622e66bf888974c85fcdc4cdff4d464536230d7490d45c86c8c47c6c254fe43c4cced2e3dc45621630d2271d464e911223625d2ac52f8e923ac58c88ccfc7f8ff3d92b47cc61f1153b9442895479297488747495839172163992f2310b98bfc2470b4cca42468720ebf4cc755224c4350ea946c9193d749e67b1231331eca61a79a5c4264621f233d87da3a43ce29d478fb474674989193221e7b38c752f075882663af111d62c8ca8a1a5447f948f11e2a98bba48dbcd4ef5)
(br 78
(k 8 5 14 0x9b1ce2fcf11e3318eae4144de4dc530ea9b7a84dcdec553be4379ea1bdce26d1722ef53d88bc2c85cddf2b11238e862c8d2e10a22ccabf1660fe7911648d373c96fa092d7f0b7a8792c44986b59c9c1e4d61442fa46793db15ce05d662a9a5c742634b8ebd5e2991237a89b0f139e3ab91f6b14783cbc4588729e47fa467353b9c478b345afd331b0289bdf28e9521522a4b98e854a1c4cafe52023ceb4d4a4e31958b9e1a08794845afe3aa97ac1c3c53105f4f31d739e2f9538753e44dac5eaf3)
(br 98
(k 7 5 11 0x789ea46cea0860868b36c95f24963a8f2268e845975377aa64869e62fc3bb9cf38e93739cf311773a4c4351608b5f92a85739e6698883ed0726ca2e706521b074592341deabf23a3e97e974caa486a3a255f214d2e851868268ba7f8eb9d3210d73a6407f2e9ca9973c76364748ecc4474f24dd4239d2af97991d4f49512aa92422429986919226519ea141ec9572a5e22a7)
(k 8 5 12 0x86846d0abf8581029b4ba554e24abf10a11b36a647d125a6a157f0b5084552a7d25c8688490d4c884a3e4a26636bf11b3ea861685588f310738c74194fa236fb42ac47d89b1d27f22c42c8c42916ff5f84b5ed2e9954bd44644bc754e42c7b08143e3a975885391d42c7b58a3e3613626e7a0da9b07f49c5d7eb1749271ce39cda1b50b4286d07936c9d2eb112e24f4d10f0d127a69332668b86afd0aa98893d2471d23b113ec0cb0d48d6221f275989b1372746d52e71d24351d588a71f6b1938e91d27d54a5d32e5))))))))
(br 89
(br 115
(br 82
(k 7 5 12 0x3a53b0f0de4ad422f52227b1d4e88ea748294174cfc14174ce67e5f09d799bd1620ae906f79cec779386f2e48ea7616551051233587b48cee43c95e242c4ade6f108174a74de9b23288a2a22678a663aa9)
(br 94
(k 7 5 12 0x3cc339e6992d6799221ec8341d1d4e879a04910143429ee773d74a748f19081459320e7272b5220df2741c8c92179c745f9724ee4f254e9c448c93c1493a472908722d7f0d4c81025522d7f0d0e9879270968b5fc953b0b10b918e94b90d438812522f68121a4ec8e4ae95f8ad43c495e68b03d9b64a0dae979a74de9b)
(k 8 5 12 0x17e750913aa0f29109277458c91983ac41bc5523b253580de7783a2d522448e83cafd232585a6443822c6f38afe0e0d6972769d1521052fd270d88a15621134ec7421f1d45aa48788ea826b9385f0de7521e872c6164346f4dc9426cfa564a19b66e13fac9b47d948939372c6174f04f93cfe1b114cb942a67a3a48ea749e93d8ec34de22c9d25689bc449dd215339117110de55a2849d37a2ba488c4ceb0d27224f3f94a22e50f61bd3d93837a2d360df0d85c953224c2da5c4383288c9be8a4a612714bc349490b1e437c661a25d0f00fd374d848aa6f92a7562ad)))
(br 121
(br 130
(k 8 5 12 0x5f4192e992364443d97ca29bc17d23250de1eeb31f7e891c6d628503d97d321171f1127f5382b8fd2fcfc499fd06126fd1267f0998e91f5891f1127f9ba047eae52e12e4b22c47eb64acadc7c88cde8281045bf53226e8923e8b4dc6cdebd06f938835e8f9285361bc2f90637c2c1be169b4587b49c2fc2d222443dbc40daa11966e23a6f27a475111ea8ecf4de7b8d87b0f71d78d3c7c821649a49bc24a0e36475e23e50b9ba243790b448a39279bd74ca1ecf91253bc74499f32778974fea5)
(k 7 5 11 0xb11ec4593a5d3f422c90a7a9d37849994748912951d9ea74febd1528e9250b14eaa5ea21474a057a27427b1d92a6e274febd0fd5ec7e329724a26dea4f5417e8f5065929ea7f58858cdcf51171d52a844f5f226c5f1be8212f5b15226e7b258e8851166f093a091d989dc24e3a47d0a872833d7e87f4849da5650c95c9cfe26c4fe867f0dea943c754af1))
(k 8 5 14 0x82ca44d8459fe2626c44d16ad8ea0af111b0499fe6ead8a8bf8689d11d4ec944c93a7923a23b0f92a3645410a215074d84c948a8e6879ba85ca15d3c87919c935fa745089d4c89d132bf91c6c8684c54192c3c13d3126233d04debf4eba5ea10d85886c2cf68523610a930f69487b3aa6e1b1102667a3f87f3da1636f50a124cda46c9bd3d4a137234b846cfe26cf41267f7ac350ae982891a7443cff077cac4214758c8f61ec3c88b43afc4b94a25d37239289bc645281fc38d6d3a7b878992629d5fc962e21b2514a26c6f45ca41fa6f4c89d90ea7087529fe6f1714a49d4e4d89b4bc8c25c7922c0835186d3cde4249722d7e26e8bc24a53fa4e0a13b0f14a4450d14b05499290fe40a949d87a0c4087f24a814e90d2224451699439292744ebf49ba0b0903fd0e6e8b49afe16bd)))
(br 95
(k 8 5 14 0x748e521b0754a2c429d29b09b20e8b8889b20e8b8690b2368d1379288146e0ac5116246f962a6d429904ace31d10a8d838424732a272a6cda4e9fc0967f4ac1c0658ea2d8a9920ae950a4cbd07ac2cff097235cb1117a42ce71ce859bd3b2506d1f2bd3f91b7aa64738e5988e58a8830da4188d38a1d2e3941b48d8285e91a394da877fa5c86919928874ba7646e94d8e51cae717a10b9d90b8b90b3293b0ba839bbd53af921a21485a75ea991f22149772c441f68f1f69d24a4ee3a2348ba75317da46657c90d08abedca4ae1a8521a8a888b9446c36567f73c1c3e9050ff32a5d7a20a8d20ebd0ff46a5c416e28584923038ca51a9711a424db05728919950d21ae510d46a32971cf074eba526b1)
(br 77
(br 94
(br 115
(k 8 5 13 0x8d29c4f4718a84bbfe1a8701b4de7f8aac412eff8ed0c11952cf47ca43458e8a522d3f14b1982bcc52a2a215de14a4595942d344350a9d5387fa9e420de0ae4e5fe5147c5562252a0877d050b154a88914a29632ff11222458c34ff3f82c6c25d0648c9087fa0e46855381ad2a9707f9fa9c25c8393a960ae90514e895274b113a58914435161226d8487124424482589b636276973e53b7d3790921e86d6c4a60b3f11f15408672369f88787a9c91109748751b4f3588b156a5c3d880cf63228884c64f358a76461d3451d279a2c3486f2b4a290ea221e1b486e9121a99ad168f0c227ee99ca471b2321b46f438750ce50ceb417483a8f6e940a754b25)
(k 8 5 12 0x8d9fb1923646c2c58846cf50a27f2327aff4bc44419260a577a0e1614a83106262691d5fa977f8204339029d529fb0b0a7234754b84bc65faff8783da9c7fa0c8c87b46a7429d0a970e60cf0f4e8751b48493f8c9ed2f2591847d2a23433a56469727e4984bca5fe1ec10f599ea343786f2da5e46a71fe46d123fd1648d061fe3dc8d2ea582ba48883aac63a484ad3fc8f8b19b93f408953a48f8f6b14ec952e1fec53a4b1091840a754aef7483fc95628324a27676908b1bbdd211e4e9032558a5e323fc8b1237fa0c9d9f26f12a4088508a677fa5c7c87f9f24ae8f432467c8ff4a99d2eb11517f9121f2894591d205064ba960af3))
(k 7 5 10 0x95378ad27c8c7cc141d6224c8851111e50a8d087a36798686f2221e61a4d3e4fe99538990a24c926a710d8e88ebe67a14485c7492be4728f99bcf5327956b9c22dce246f31fe1fe364eb9d4e3c44cb9e4227a991e20fee79ebcd2a2644dea241916f348e0aa5))
(br 94
(br 69
(k 8 5 15 0x10d42c642350f051fa2624ba14a58c852a0c27f538ca526912e8d82bfc1a54a1fe52cf274cc51a51c52a571f0798ebfd2e106a513792a3ef982bcc10243478e21ec69204763ce0211b74bfc79a051a47434969a5c14b7ab43f91526282a1b6f47c6c28b4f8ebcd8a14b3b0e21c50a52c14828634b87f4154b5313111f254285d14b6f2a34f79899ba4c528a99bced626e94842884cdd0315294204a27bb7a3c58d4d8abfc11d0a2147b28cfe373d074cfd023a51b7fa3632e7)
(k 8 5 12 0x494ff1713a47a433b08ea762e0409bd3aa514a42a5e7719121a8a4f0513a23a9d7786725dff231d2428ef0ef92c25ce4f4173254ec8c92a96320e79ba943fe461cf3752a160b1b14b4752e0812967a4b84ebe4f31d0ef1b92e50cff257382e9e41bd4d3fa343fa427491d106810c53ccc5239ea744ec406775777a3e978c83e657472428f2324aca89c4ff4f0de2e437c850a1bcb9173214bc7e0a7b21a1fe22e8f3fdd25b256212e92da3632294399197fc8c3fe463d8fd0ff919097c9e4e6f38284ae971910d8288d11a6b7fba49f9113c9252224448315589d24ac3ccec1cc7ba2bcc89a76ff8cbbd2e93))
(k 8 5 13 0x11122682916f906d1ee364150f1a6224651b2b48886152cba3dc154a3bc86a5c8f11a4291611594bbe26ad10a4152e25c46a55ca08d2b652ef45c4526e711d3c888bbd1620a3d9fc3da9e1edde8b468f908d4a84c51d3c839c753b3d7cb9c475de508779ac9f232a291c153210645c648d91b4593ae711b739223e48d45a543d696194ba4ec31c6d0648c9ba9b1b24d2226e8f47c2e92639cf74f45c154af30f11e287a184198e3688878d0d1149888a46ef5884b88552c44389221cb414450a0f7294bab5ce11f4bac44591f4ba944991f495621ec242ff3d99c19d1e234973da7421e328b52c74fd03da5c4bb9d1a0ce8d25c4dd1a8b52c15e6b9)))))))
(br 84
(br 106
(br 89
(br 63
(br 121
(k 7 5 10 0x7a93746e1ac926e4de1a1ad2e1850719036a5b0d0a0cb4e2975889d10e9725a15c1fa5cee51c92a4f41bda6c3b89758c6e431f24a9688484269b3774a345893726f0dab90d0a2a574a0e324e52d25b2500fd273986ac47e9571073b86c85930b1099ba829f90bac8a121ac91e21ad1b4b9431f9084ea5c2e8930ea970da7786b256329)
(br 133
(k 7 5 11 0x5666e8710d468870d6839ec644de4a275624ecac94a3b8bb57233299ec3c3fd0ee1096c944999c86ac5920de790798ea5a1b52d92a1e1ef511570852e128d11b0a5c8d1c42a125f46cdc2344cd1a7309ba369aff8488d2151752a0e3206f35bd443a961ee9)
(k 8 5 12 0x23e6f3a44d4dc58b242275f8c94b7a82276b52cbb2978a2c2b5263d6521e246d1c72a8f15458588f194dae36b7093a95e24b84db94326b6f58f887b962a3a4e188889a3464bd44391b113379ad3af194b0c0d713236225332354a14a8d37a75e20de9d106b17a84eac4275c22961f1574c5c3c487a1eae3c4879c315459373c43ab0c649251271f788fc3a55a47c43ab5e3434d9193c636ff07e3a5c229519619fe10e51c9b09b5696cbaf110ee52261ad869d9480b33d4ea1ee908787b9487861648c916f2d41bd5620ea3fd3658a5c8e8ad43a8442a2621d630f05bc4d42e108b21e1e444e150ba62b3b)))
(br 88
(k 8 5 11 0x13a274b6ff3cc0ee9321e1a2671d0b6216572d7ab242930b1f82acf52b0be8fe9a2563f869219ec2cce434275073d26c43488d267f2b106224aa5b7fb9c859073c9134c85b448b70de6b03d47e6f4e84eb9492ba4f533c2d061ac3688352c2c369cd0f0f25628f2b7390728f1b9186b126225d206b3ad2496c95eb23af8f5075a29257ac8c9692d8690d928649d52b46c7ef38f888b944a4f58fc8c5661a99b9e1e11238cac8c926325190ef3b4d88ad0474c6473a333d1eb1da18fc1ae421dc36c36323d425c3425a331d8fbcc8c9191332337c6dfe97)
(br 73
(k 8 5 13 0x9712e6d2573d14212ee745c54276e18ac4c3586d4384860e8ba39219189d21dea21dca25a55c26ee14ed1646e9123508b6e58a874c8470992192f39086b7ea2e16395114dc4b5d34715a83b9c33c8c7e8908e28b33c2e9e6f1434b85bb9c485d31985891b845bb9e2aff10e64891bc55a27b233583c6425d0f50a6e1379e43aa7a8c8be3cd923cde26b2d843887242f37fcac0cf3d91895c85e62432b7f9ad2f1f)
(br 78
(k 8 5 11 0xa121e97097619e60da8f97e8e21e8326639e1e30e3e9791815d1985a0c35a2c90a7a1e64b8fa5dfe99044c7cee0ff35ccd1622c459073b96dce242570ef0f019dd2e74297d06a51fa07e45c2e1e3fc44dfe5b8f8358fc739dc21ee98591b13343dd30b419cc43c732e91b35a2cbe0f325c7c799ac7fba52e8d0798f1a492d2e1c24864a38a5d3621ea526cba1e6a526c7993d91a5cd643c47d2ee11d2116e13a5cea58a88b22e8d24e4b8f13cd23ab841bc64248c909239ebc61e6b948399e48c9c24adcf2108d10667369191271ff3d73a6642119485328b10624291cf5327387ba6166f)
(k 8 5 12 0x1325f3c899cf49ec8ca1c642367b0f74a0c72929738e93961e39c3d4e55b8e9a1c3d42871424d86d4448e9faa14399c6494da78c939e423d5fa093190ad5bb9dfe12546a1c3ccf495b9cf50772333b9e9eae987a2c7285b515d248d2e394a29234b8e2e924626cdae7a78b708b73c4dfe227290b62948799b9c22d6ea294ae98789e9faa114d9ea1a11ae7369fb4f086a364610d41ba4a4a1c8b73bfc9e833a1dca10e790f24b50e837a91122a8374c3e162dc215ea2dde21d4f1a49179b8f1389bc7887fa5e6e25c4bb95733d10f728ff2dde3131fa3f4de9b8b74dc339bde230c72c2e1e3cc3c67aff4ba1e3e89)))))
(br 91
(br 73
(k 8 5 15 0x11f290f1418ef1de2965d78ca4b73b0ef648b173cac858fb0f53bcea282ef1c44cd21779d6521ea77cad3d8f96d2a2345688d8490d425cb0b748b14241097895a8f256ef948f12363e5b03946877b9cea3d47abbe530b21258becdb23096bee8e1c29512a12ae7458554a1d7e129512a4b4cab17d9fc7890e39e560cab17da3e5248c8eab432472ab4b72b8fc1c3bdce1d277c8c77b9e1647c36b9c3d58648d1147443a232d77c2c1b6228ebecce0494aa163cbbd16891de48d1111f95895c7d86e107f3a82164d39a1d5ae5091c8616ef5099226e175167f1c28f11d23b3d3a8852842584b39a24338f2479b6564fc74a7a3a49248a2516ef1161b5232127574ab5ce163290c68f0438e947588ad2128ea7a7f47b949986d5891d10e489238c923224f2759ebbdf715)
(k 8 5 13 0x1d2a120c1e5ce1228eb9dde2e61e8b48c4344acedce0953bb9e363a44ac3d863d4e91d2db418479e43ed22c311d1bcf21d431ab43b921388431de265d7387709a5d43dc21133c922e730dd28b1474189121220c399092e9468e8f73b6e2a7f08777877a1f0b1ea789f67f61878c7c9fa1ec314a74a16831ea13d47b9e2a23af18f9cc8781ce3af18f85063a9eb9e2a7f6d8ef2668e8c3899d23a470a7b1d779e40eb113cbec778fe1c61e27aef74899a831d6d9414a53d2824248da829196a3a710ef1bc924b5224251b3fcdcbae7084a565a25b119e92b8e879869111d3151ce7acb49d9eb1d3f61f0b45a2429523478a523a8abbe6614a44ca411584ca65a14a8f8690d475c2424434cb2d7ad1c8e83692d131b3f8425ce9523a25a213477d9fc74c3d2a830a5174c62465d1eaa52d80ff494f5ce5d39a3db6b1))
(br 97
(br 75
(k 8 5 13 0x28450cfc9f9b44491d7ab6c2d91243c6dc8c6da42ff33a0e0a5af99c41e76abc8c9284c9463a48e42ff7a843e3a55e46f57089b26e4d96c9290990bfde625429a6cdb2b6486563952a3c5b66f1421d52a26c324ea951367ab6cff3f12a99c3e529d21e5250927b219192d15f33bf42fce44acff918a79ff23a4c863a4fc388de4b67f1d0df23242ff6d89d2569e875a6c841d69a9ec8de2c502253a1be1f3d11287887c767a877292b05b499bc3865b1174c54798e51d8e53ce363f47a9e7251a418a4d378fd319d53626c8ea53511369487fa475f4a4ea9d23a16e468db940de8ea6e46e112d1c5ea7e8711d642f34a91d12ae5089b596c648c979a6d0e46410f512a21b6b2f596bcc9582996c1c4de9b44c8dd31f)
(br 67
(k 7 5 13 0x5b2762dca47d92a3ed369d13a4f6224a4234b6f51df119689b9117799c8890db5cfdf636c0db0cf3d899bebe2571d7793d05f2db6e7f297888eb6c6dc7e1e8921e16c3ee566f1e27d87dcacde3c61e9d948e94647ac3c7a8e96d96e3f0704eb955a36d1209b8e9fc930fe8794f43e3a6f23a28e95c74a5ca6d6ef7d8fb4448994b77b841851137848975161df11464e6e95099315)
(br 73
(br 131
(k 6 5 8 0xdb0f54a9b65b1b6fb1ea256e9918c936cb71f0f14ae461ea256e98fc8cea212e93edc21121166b90bc43292195bd495c7e526f)
(k 8 5 13 0x2471f4dc36c72c2d2348c9c3edc21e33f6d97c3c4991f678b6d4a1cafb8a9fc8f836a24a59391f10a3acfcbe1297dc54a53fdac05b52bc5361b6f13943a542164da2842271d1c652f1449d43a646e13788ebc478a3a39652a51931511f3ece14a9d2384e529affb4c8c788f11e2e59e88fb94c93ed2a49519233093c5d25f07da54da3ed121e30924664c2c93becee29ae9464c92464a656f113f9ebecbe7308ebee2a1742e9bc7d9dd4a7f1fd5c8e9116293994890bc47a9e31d2663d6162167732a64788fb3581fe72c93c5b7295288e9d50b05f46889a7ef16dca512075909d2226ef1d33770a844dcdb94bee2a1e27abfc44848bbc78bfd1a384998fb8aa24f33d07fd9dde53cff1fe8abbd36252f1abc84425121dcea17cef709420ea4f4bae18aba64667))
(k 8 5 12 0x770df0f08d7a84abcceec9274949e67a8f3175e2c510f7a837ca5e226694c3c43e526f4ec1c8388790f7ac744b617115084752989883c4cd63cc83c3cde9d78a24378569126f858ad3fa0e1a451e264eb8488ba54264c549194a125999ac449e58a10aa5455922148aa2542143231922e8513c94a9d0a18a94a8977874c8c8ab24798f112b3f7fb14ee13b151e26d0953c516a51de1763e6d9d20ef939adf6315e2893793f23a1e5df1514a294db948529358af12223cc62bc6420d27dbd5b68ab24fe9b))))
(k 8 5 11 0x770de3a8871d6129707f524ea4ad3b439b715106474ee77891cb421ddf1107f0ba6996c354a0fe754b43ab9c77c4448e561cc7fd7c91a572d8ebd41692d348999a4e70f399c24eb0d4b87d8751766e9d0ba253093ac362ab10fb448db22e6f25ac952896c8419e7f1d192ff4b88f1bc7f9ac3791eb11217f91e24ca1379cc13d8dc85fe1ac58c7cde979185461a6dbfca116222d0d52b25e60790f2fd90895c84de97016dfe6b9186b44a4c8b92395845e4a9687fa69b642a57889ec843cc648e84487f36cb5621458a9fd196d89325a8e9fc8ea5b2b4ac441e5621d4b11153f86d379e4458ea2366d1d5622db151266d3c8ee6e2527f19c2ba7f1b097ab86790915474fe7941c35cec5))))
(br 91
(br 69
(br 82
(k 8 5 11 0x4344752a41bbc9ea1b0f07890f458e873d343ecf190c74ba484b321e1a6f1b6868ff4761e0efa6c547fc74444e97fd9474c35cf0b0db39d8636c8ebc63e23a830e7a08f5329e29537878c6c4fde2db798e91d2e513174a0c23c4c90f1d7a85d72c3c728e986b9e162163a492869bc74c649ca22fb0e91d26da0c9a2e85d46c8d8e986a0cdee78a9fc8690d1df414762a47529859151b71d7d823a6f80c341f5c221b0f3bcea1d2ef4194d46c9eba474c34a24849eba496c6c90889d061f0d37c55ce4349092137c747fc7de289)
(k 8 5 15 0x1210baf107f485e273bfc7991d78c7c4861a7387574c2c898e98588f99453c7421a750eb0f85ba4f3468a729a80a16f342bf429e3e06f3ac3e161d41fee72623fcbb0f3ac747fb867a1fc730859d63a42e2242c7fa175946c3c495fef143846c441551187c2dd211b3ac457ee510b7f8a70a794d2d9214e8d7890b748144ca21cfa3fd0d3ac2d7ef51e24747a870bec89b9d5b293f8e10db94a3a70bd48c9c211abf88b96030710b38487a1642e22474fb70a55fa3ec4ac747db85ea8905fb969a17ee58684261ae756873554e51332363bcf24372b9c226362e5b6fb1ea2e53d728f544c3c73887b9566698e8731d26d90b3a4e53c895225f63957e0fabf2b5ce7588861a5486a9c475fa36c7ea55068903aa9c3ecf41fe561fe8d9767a9572b9dc212a29c7fa1f1386ab44192ae117e4abd59315))
(br 73
(br 114
(k 8 5 12 0x23eff1317f891c35ceb1115a090d2631573b847891523eb361873a3c78c7c1d43aa1cbeff98c741067578873588751437fb9c91bc52b2905f9891122b070f14a9624445c9e2952fcfc44488d6646ef129469e2ff2dcec8887fc7c3aca6460f32322a8f44446a3aff508a6a472907f94c747087519c7f15a5194c543850d8a9e4599298a87f14e59a361ab173cac3f87fa8484895a565243494a54eae78a874c9c2b65357058a34ceef23a949431f29a569421230d1671d0b6495632946bfe470b2be263279483cc8d077084a4cf2309990e3b1577821e1b07094b9d6211e5d12a5f8ec54fefb)
(br 122
(k 7 5 12 0xc907f7dac4588f1648c91c33d1f678c743c5de588f164cb49e878c75fa23cc9202f19dcfc862c478b26123ecf10455872964ce4475927db84fe3c47f9623c478bfe3b311fe4a63b2b1238e9152532364c2c8abecce9523a1b5232d894bcd0b083ca6727f8487da242466d85bbc32885bf63a2172394cc4ce748399665b21a7d9fd628d)
(k 8 5 13 0x46ca459c2de602f90f238fb242352b294ede23c41e223ef3349d592871f67892973c4c234e1a8870d45093aba61a28496994386567dc4c5089fcf4539b41e25ba2a84ea8707f7d8ef067a2a12e70712dbc4be0cae71f63bb24324ca324b6f136a563a0c98688f4ab9c73ba62aad064b862a47c7f91d386964566ea107925b217091539b26561e2325c279101778f1648ef8ea1c1df1147456b854264cac7f91f3cd920ad1d63ef18e88eab486b25c34b2d9314dcc93a61607988c55f6fd)))
(br 109
(k 8 5 15 0xfb23ce127e1f47f47ba419d722e496a327f4188f7382e9fc439121c447d344a92546d94890bf3ecc65d3fc05e31d07392911b1d7896d4ead0894393f24a29b2324932bf4184757e26e9585a0cb290b47ac470847c8e3a475e2a72d8e12c4509f4e638446d4a195624c49ca9458873195874d948a18e92913239d348a9f439c76aa13b8da948d88fb0e524cce4589ce5abf13996883cb4589398ec551efb10152896a96521b4225068fa963af13f87f09f9fe3a1127f80bc45389180a162161b54e8f2d91d16245e1731080ce57f1b08980bc4fe830fe08f859b478901969fe3a11f23225627346bd4284e611a7312a432370b4191d38449deb0b0bf1e51e2fe37153f88d9fc21ee13fc0446d1a4548d91b85a34ce83087b850a51478c751b21f0b469cd1246444bc4419152da3c789111128d41cfd4efd)
(br 89
(br 63
(k 8 5 13 0x3e90a1e32d1ea79afc70ba522296f13947fa22e90ca749250e70924b0f0e686cb5ea0773b72ac51a5b0e17290a3d49485d78a95120ca649747a852c05e6bf488b10fd1dafc7f93d3cbc439873a58798ec4fde639c057ef511158b951b1b15a08d98afc2ec6dfa137a5a342c51ac908d236094da6973115a966ebf86888ab418693a330da8a95d22121ce5ac943c49e72125a899493ce65286afdea11ae947c444ff438425399ba35d2a10ba1622350f593982347e2350e737f8a55c83988e9cd628d94c3dcb0b)
(k 8 5 12 0x5cc7c47de6162bf418e51e6a71dc6c39444bf50639c4389149d7ef5106e5948f51fa49deabf8d8751123a50ea51d27ac9c7a89164c7e1b0b0c911ae5588a73842648d58bd43fd4e58b94234e5588b1538ee3608d56ba448cff43d1a7490f58bd45891d508b11233aa8458b9dfe1fe990de0fc8891d7ed050e445d27523a20c7726f2d2531d46ac61ee5859cc436524683ce5a8dc347fa1e246ff2b8949951b2628dd6e3ef512324b0fada663fe3ee511f8dc044edca4edfe8358891162850ff748e511d48deab11ca4a5e30f37a354e5b))
(br 97
(br 63
(k 8 5 14 0xbf12c9b93f4a5ce1eac90b99c93786a34b63f48e91a11b375fbd616162772fc3cab43c67a17e7729dea8d1ce7d82b9d2324497ac2c969536cc43c443a9a74a35ea89070b94ad225221fae111b58a2210e3a4a4b17aafc848ba1747527a12e565172b9c2624912ce111d46c95d34966d7ab24649175f9723947e8b18ebd47a8be5b32bed2b151d23d4e92d9721121299b8ac5b32c3449c4ccdc11a659bbcc8fa233f86ba49685366f154a8998e88f8a6a5b398da54920adcee5a5b10d4a65a8d32bd456e2a5c83e95e224e494a372d2363ae55f88d21ae51ca2429186c041dc889fe952d8a68de952762269b0d8dc55ce4b48dc544e4cb010bf2c6364e6524a53932bd44a91d58972e57d84cc748ec4c46e821e70d4885d29b0d44afde2a5)
(k 7 5 10 0x5f10cfb1ca0b68d8683d652a139c2c4688d7281b4e63ea361ab10879ccfb7aa248587e9b47628491087bf542851121e5112c50b1b1ea3255a72c2ce6384911c21926d489294a84a5e26d469bc3687ea3572034cfcbe27ef536a361a2472978a1cb6a7))
(k 8 5 13 0x2fc2468f5896c8d889909fc90844a5636f107f46d7e4fc4de632d27ee91ce4652d9883fd2d99cc6965b28f1b5892d11b513a43a4fe8f0e911a44a46a22247f11a44a465abf85c344c44347f5296c648a549e5a234bf29e471b0c98dd1d62484246b12727f5f9131b8084abbc1d66ebf03a91b514b66224636236236627f4b62ea51d28985bd48582344dd1abf8dc0414146cdd7f0b44bf4738e51ca10ae54ab9cfe1ca3f47790ceb152360ca6f4a86516c873aa94474789de87528874688ea548d222a53fa2602094c34739954a8f096a95c2778afb951147ccc41d1b86896c35c22342147d8db85ea2343a875234a24ed4b0d14ae1729fd62fb))))))
(br 97
(br 126
(br 75
(k 8 5 14 0x46c298649e4be9d07d7a8f529c1b4898f2654ea4dc21c2b929c4cdeb0146899b147894e6f0a143a4c93a664561e3148aa1e7edb3a8c50fb41dea3edb636e360516da75e275388e52024057ef121e43819602e11cb534e94728f018dd2c7090e4ad3b1f4cc74264bf4e85b12a6f2fe023245fa663ef317e4a91b265ca62c44888b914d3cd1a1422fcca2fc7464c84ea9d9990f3262a0f290890ccd9275628c51a44958a2429d3148cc7e3a753884f6366da9c116f5116f3998f31ca8cc6c5fa2e3e9d23e64a1e72b1532ff)
(br 138
(k 6 5 9 0x131262fb27e99afc2569d7dbbc5ca1f11292476721371b116ff1ff3942b240fa6f44c4db6d3a1369d29d0a0872988722e269d508a08ff334e421c9b4e89b8da1592e1)
(br 131
(k 5 5 8 0x40419c3edc24ce829d43864b151f49c5c2fd8a47c8d126994e89dc05c31d)
(br 89
(k 8 5 11 0x5fb94808852028779901126857ab241943ca4d3a21cad64b844e9fe3fdea0ff43d3b33405e247ca7405921fe7aa757e9907fa2285358e122e88a14b657cff0e92d8ff384bf4e8fe6610f4ec7429d32f51928bb84f38f88dafcb90f35fa744390f2f9e6276368b0e587872c3d3a738594b0f33591f274e69980a3447de63963a1134ec74f5878852367aa2e79a641fd3a52d3f1bd1b7a91911692ccdcb1d5f9012930b11ba091b90b8447e42216672027f5f90127f1f86bcd9221f1d1ca21ee5998e585d047ab25fe75)
(k 8 5 14 0x26e3b5922f4905b9689b87b843f8c921f570995fbcd0e296c949c7c78992444f11de45e3ec92d91723f1d4461ea7067489394989b1f69388b148d93a12b0b5f8951e28fa16750fe216675f867879f606b7f92636d0e21cf38599d1a21c87a9cbf4ca763a21ec58883d5269d3ec2553a4cd0b43c3dc22273342c5389ea9de25f93d24a9da087fafe1699078bfd264395a52c4ed3472a1c7fc2cad46845bfcfb1febf1f6ef08d4ebc5331d116315cb1111312643a371f4e9f622ca71165cc7c3c845d2c96d653b0b87b84bf31)))))
(br 121
(br 134
(k 8 5 13 0x3a43a4879f887315122c416d629d2028b529fc4c89bc04e95284898aa537bc4539074e8910b69b1fe13a80974de8b24a8082ea6d3a7f52833838871274b6a53fa6d622b416c6b3a92583a750ec9112166c92026fa7a7e3fc9ba027f13a3263e8729d6210eb107f52c2c33a9dd28d16280847ca68d2521ad1a9d0a5859292dcdc9bc04fe132ac9923e899b24b9839129d4387a98b291122247528ccc52c2c42d6222485528c58896c7a98a26694db437cad4a7f10e4450a2143150a489d4ce3b07f949534e896c2c4e89d949fd4b2513a53c8952c0536bf1322266e538fa47c3f8874dac44cafd3a47c7f23f013a44ccce1b427536713fac54a97)
(br 122
(k 8 5 12 0x10e89a6a52e110e51dde235213789d294329bc8ecfc529d2af8a7265c31f4bcb429d2a4a50e09b5888b1624ae975138ca4fa0e62ce163fd4f4b14a4b82dacd0ab146853d6429e7f5884a9b44a9fd4f1b0c52c65610e6d539ce5ac90ff12e1ccfe20325b6b251a26f31046cde631f0733fd1b250970fea53689c8e67f46c6e9a3a4749cc3f847e36a54b9965a484ff8e85726e7d25c8712e8d1361b4ff26d2e7112d85a6652094cde4a389d44ba64988739487f469bc09b94cdd2eff0ce429330965b2352e12c42a34a7cb5212a61ad1b393fa953abf)
(k 7 5 11 0x27459c2c32697291924fe52f10de5381bde28707f85ace96262f19081626596a5c5c92ae70674d92e53c46d5c653fafc989252e57e1314962e44afe5252d5b25c6f2769485d44afe02f152c745f858afd12808a50949b494cad4b2578896a84f1538838c984a5516c5)))
(br 116
(k 8 5 13 0x3c54e8592323609ccf6367f5fc2d4a23421d0a3e89722e9b9fd1abf236166a6afe2f2d58846a43230894ee6e12eb18dcb5c2f50a72d9e217eb18d88d11b090975894d131a0c7d1b257f83b8be439672523719858970e67f92d26e8d5fccc8d91b91c2e22e504bafd62708970a09d57eb112f117284fe46e7568ff0b344cfe1fe671fe2fe46e599ac4535fe4ce763c4298ff33c8cd644636a714e5f8b31334990ee591c2d1a266bf08d99b94504ce26c973abfc1b4a0e34fe4ec389fe7211b3fd1e8ae747c598939188d9fc8da6d7f0b52c344b8448ef4999c9626e6713f22ca2e78692d13ba8c343944992e659b93713691b9e1b4d5883e87524c9b84bcdcea7d50bd5c215a25c9f916a50fead32cdc9687f5693d52c6e2315)
(br 86
(k 8 5 14 0xa71074ea1c83a545387fa4c8b6296627e5b4a50f0d1263a8326736b43bbc254876493d4864622695c1c08b83a5483a1e529d25a27f3d91a9dce21e49c1df610f2920efb86b8427e91bfc57d3f4f4ea872971327e1ccdadb92812643c8d921fe932264597c4c86d3a9fc98a46878ec9444cdb0b341e1e8b2267f0fe369239ea1e4b294e86dd547f8db1ce5252d3d4a47fa3a94a64da534db2ae6dca43ca1e4a4ce4a51d3a8790ff339ad333d91c954e1172512392883a4c8b8988dc5d2341e42c962bc43fc93949c24a4315cf13888494f270a1cab88d11b25a59259ea4e461e23c67a0fe39ccf2989a4c4590f339c29d59b944588b4aa2641d29226c94e888cf4957f824c8da2e26c98691d29b11779cb15)
(br 76
(br 114
(k 7 5 10 0x4e91b0f1e287c7489a1eff087296b3b589b1013c90f9ebc48d33c8c8787f0fef14991f2c50f91858a9c8b7fa5c2c5662949b14a8b738b1087ac4e6b34683fc4c9dac52f111162ccca4887fa3e12e2658a5cff1b)
(k 8 5 13 0x222ef2522757e0fe0ba9b5fc0636f1087a5c8b29e5a21e4cd7e488bf8ea2e0e09d92a95dec50fe116bf4844d9167f6295b8382425d62897589fc918c522e7abf8d8b341dc24741fe3b1b0875391b7387f0bf59a63332431b8ea75e30d097242797f9e28e88bbc65a0f2f121655cfebf1b6973688b09733917292520fe771b71f8089721eb3589cc1ae4659835c8cdb53bc43f8b11633f1f8b110f35a9cceff468791e2670e63c4ff3ca5c469e211b23296f18ea9c3f8db4b8ff2cd16bf4e85887d4ea1c28b297da4c23b0f43836cca5f499cc8e9474a5f648c5fca5b69710f2fe3a70a2e0e0956483eb6d2e2734d4051f117295fd144d94da2a1647d3a25cdb2554e6d1f647c91bfd2e47c25d8aff5fc845f92a3fd37538bf0951cd92a73690b36cabafd4a4a42c68f1d1e2ff4b9fe36f5))
(k 8 5 14 0x12a28f2d6d86f4983ac7516c510e43d630d06f25c48d2ec917e1bc45afe5b2962bc46296251c3ed13296d8449bc7512d8d9dc5fa8efb8e8324e69543858bec96b6c8ecad2621f1d45bd42fdca3d41fd49728751fc7fa2dce27abf0fee5a0c541393fab2bf7ac2d4a1173fafc5fb947287f9cc8682e9cdca7f73a9d6226c7f123a68bf96bc42fcce315162c48592a9b3fbd59212a7f23e39d12324e78aa2dc2246c508724d920fb58a1c324be938bbd48a85fa9443ce2b186b9c454fb8692308d91a748b0fb4aa4deae1838c509317e9b17e8b629c30d04ceb2a72c65a29b15089a6834d352a24d62c51fe3fd1733738ff21b0b026a1c87ced66b14693b21c21a6945b14439361f6da535fe16c8b9fe37155fb962285))))))
(br 89
(br 121
(br 88
(k 8 5 12 0x2369b570d625c7d3f9371263e1f4419b44b97e25e3f211367f0e21dd413e90108d3b92f1f25d14ea19c4dd1a499fd0a106bf1264863e9712e9b9284b126439011129b12d1b4928712185a0d7e672362d88d16d06144969257e11a8d9266d237212222766d38d142d86d2486d95cb5927f52c349f87f4854a1f47fa159225290a5c94a3e13b2924b1f33afe461925b1254ad3a9727621446c9446a5c4ca1683329d2bf14a1f485649fe5af5)
(k 8 5 12 0x9b8ba47c9639ceae117e3a5c28d1d22524b9088ec85fe0967723e975fa649f8c921aff90a3e04364ac9909bc21b21649fe16ad1323251a09792afe3a0653f91b90b241dd3a11b469fd92bf8589d085649fc64c844450a4b88da3592bf80bf42431d21cce1014399e460cb1d1291014a51a47e3a6f4bc8c9ca16276021230b94afd321fc34a9687236244429fe16bf64bd4649010fe29e7f8d87f4ec2d7e1931f05d64c04418febf17ee70f13f837c044e9757e74a34106e9253210da2b339749299099cde3a40a33774a0c22cbac93f91f53c21d233711a4dc6d1319bcb50e7f5fc2e1a2e41ade27f0939fc95ca5e321222224ee4043a8834e85b449dcce4044053a8d1e2873fafe3aa5))
(br 115
(k 8 5 11 0x20207e753388745c3422c750db0186a6442d62256b132895a6250d0b46d35fe2fc5b8690b14f2907fa4d171310f25a869a6164dac532e509307799926a510d98a14b62022353a6f266bf45c1c19c428732157e6f43d621268322c3b84599c45a267732819d069eac6329d5288aa76534eab124224e2a1169333b84458aac861699256a38931265b0ca909173b8a82995437a826785a961ae906d868ff43d162530d07141e1a6f286ff4991d0de39626e10938590f41ce945a653aad)
(br 112
(k 7 5 10 0x873249e90e64c2c0ca9d9d8378ff8dbd44386f58b9446dea08780a45ca9791844ceafd0a71ccde29d0143bd59299037ac64642d425282987f8dcb42371796bf44cc37bd437a96470d46ba448e1a48dfe11ae5948ff1ca47e3a934e886ba43261a0ceaab25fa750ff50b9616ad)
(k 8 5 11 0xe53c472d045fc447291b78a647891a2af0da090f143879fe16e90fe43d3213a50ce64a6230f7284e9fc233255053b0f0e58789ba9472c3cfe8d2364253a275ea4cc7aa2a439fe1abf7485b090a7495a5e1e15e369911a879238d91b2164ad2e5151d88c3d32e51238485d131a0a74888879ce168d9292b237231ca4e8994691b91c95ea4cd1911a2fc85a350e43d191fd5e1ae97fac446e3a45cfe475074992312589c7444e4b295688bc7c282858bc05fa0eb0b039c5c86c2cde0fb1d0e653a350e1e24a4eb015fa6446e0209346e47014687fc6d621cd2d0e6fd1faff85a15eac9))))
(br 95
(br 109
(br 126
(k 7 5 12 0x10108cd0c80cfcce033a5e670142ea61e24eccdf67512f110858a83c4d70110a216028aa750e4952109d4bccc7a91134c051542ceac91257fa82459111a44bd06023cc696291b3a616990f34b94923b254391622e79d048b8aac95e71d398c91719f89747c744e62e8e91b2ab1d4488ea748f11dad91e7323231cdd2ef3808a7c74e9226168d)
(br 122
(br 142
(k 7 5 9 0x25c8b27e31496a9673290e62468352a749f8aa8d287272a5a993913a7f2727fccd1a14b2109d839554b54b5338bcc53cfb04b266f338a72c55289d454839439099448e76929e41e67fa78fb4bcb5624b499c9485ce51a8f)
(br 70
(k 6 5 9 0x11f4b51713a458c911747842c5e36a53fc2c214e625a7f8d8429cc3392e27299488990ae853fc6c586468b8fe8fa6c04266f3918e64187f933919cc994b841d6592a3c96a64418e652a14feb1)
(k 8 5 12 0x13af3046d3178cf491cb6a625b23859233147f06d9cc2e9a9920e26cfa237531330b96b242372d9188f236836291b23f293f89cbfc648ea4cc92ca53b231fc2669d74d94ae4a53d27a07f8dd4e5ac53492d25a9d25a53c96a6d3a214d68f047a634d339394eba44282627f8bd649cca41fe961fd321d44895d0b4d41c6e16a513224323428478cb290f3151d33d3e891c241ce4a8fc842ae4555790a0e4639ca44552922a418ff25b28730e63fa5c948fe858739b90728a4991a0efa652121fe4ab6839c841d52f25b29e53a14332ca44ec549b1299093627f2324a5b47829a6579d3cfea50ca46e9a4542668b5b1e64954d47cce4645448d1e2949998ce220d326594a5e5ab1)))
(k 7 5 11 0x28a8fc94329c4862e8711965af309b9291f0e2a2cfc3f87f47d3c16c7543843d4d193f9744ce4a8f9330fe71a786b23c9893392a867f2ea7413f4ee525d808718fa25e6f106108358c260e5293b091d14974d276a6cb44ed3a2168f11f484ca9da6a95d3150b18a88ee248b838528a54edb4136b13686b0ce8311b329fd4b2d0329fc3f87fa9a3d4b1d0839131d0db2d58c25e6c5)))
(br 121
(br 77
(k 8 5 12 0x9d13a9710d4043f50d989fcda990da3f94148c3f974f21066d25cea42496a1a8925a8089bcc49bbfc3f9761a6d6284e9cc8e8e93fd234ea5deab10f13690b4e92511b3fc052b96846e734d13985a74a992358cb5ea4b521272242392ae9d80892a662eb4f80df5e3534463a1d442d7b4390b250d2486166f22285a0c80a1620c35a530139c9292574c2ed2096ac50f338896c2232d9992d1f63e972fa23e97af93726f317390b0730121642d2992cc4974382666ef5379fe1aa5)
(br 82
(k 8 5 12 0xff25b11033bfdea11a88cb61a6b0f15c833a1cb90fe8d35a747f86b8ba424b6460ca3bd449ccb61a0ff38c643fe67252244b4ee4b5624951a24b4b48efaf5266235fe4b6329dc353b2911ba987f3691a06735a345463694cb4ca4e53a24b4b277210a88e34fa5ccc4cc90ced3a0ee990ee7178d5c3582e6466b4b88f29f1b3f88f594319c496c44b6658e89da7e6b111474b73306f35a367f29e4e49bc969652ea21bc7f8ddf61b0103f4de368e8652a634ca4349b4444cb1d47832cb4e706fa5a471d4e91922e73c6c338b8a9b2d34c95e24c435cb412e971d0ce25b693587f25c6dea07f1b2363fa6436852cdb5124b2db787799df61ac526e14f3fcec44cce3a11a4cd3b510de2366f397a83799c39c5b47df61a4b44692945e5af511ba791a314379fefb0d488276cb171399bc9449446eb3399bc35d30b)
(k 7 5 10 0x7f037a760e07aca4969d4ba6412a6d10a8d7a86725dfa43616234550fe9906b03ad1683014bbf53a10b379b58ac90ce28932428991d47fa14f212d849b4896286b0d66709d249930712332891cb63a10e35bfc4de423fa024b4ea5deab1)))
(k 8 5 14 0x4e89090bb4c8e362747aa3b1b7891521511728464ae436829d12586c2dd223c92c544961a495154e899c8deae91419490d88825cf29d928919c448ce2474f325265ea24aa508690675a0b9428bd5d2ff5890b0c54b54a991fe4e6164bbf446e2e3f47ea75fef1648858fe86c54c524644b940fe788a66e22f1538a9407fa093d2773913d3ad061b1552a1410b48d8b3786a64112b12658a4b5ca43423cfe20e1b6711b868e52030d429d54b1110b52836c8c4ea1a14f338fe9a46e22a58aba5ce9b075265fe3fc315320eafd8ac2dea237151371fd8a1112aa1ac583a644cd0183a35ce8b)))
(br 83
(k 8 5 15 0xf31e63ce3a2148f36c4350a4c51d44dca17d165d88b9c4b8958591b4d9e639c73a5db69921e232937f8996d88f1a4db12b86c6445cda36c8f4bcb486c6dce1fe6d07f86b9de6b10750eb1d3952622c3fc9745a347e82fb9c9756a4dc202d97c459262365f46c75e2ad6dae411a977a8971eb1742c4767e4ddfedb04eddf134993946c8ebfdb67125a46e1a778931fadb7aa6452de20af4d7a8b1868ba12aef91bcd8a02da54de971de24297799151153f886a5cdf4b739e44462a8708dc55ce1fe475ce97468f139c88c550e8b078c94fd3a83bc11a5b8fd2e46f11237792350de31d4a822d1778c7c1ce8b4bbbe26097799e31f11d91bbe4244d0d8aa4c3f5c225227f294b80cf458f97e472510e47d2647e4e25d1b1d78b6d5ac9)
(k 8 5 11 0x12177a4c92895498708f31d43a74256a6739252547ea3b1f3786dbf4e73aa5c12e7f4e91b86c544ad2e528fa0754ba7448d0e2d9334b939515fe1f446e8a969c4274b65d3fa961ab11e62263a212a1888f315b1d1b63fcf34ac45ce4dcf31e6f54c8f10f19da226db9c0df0d73a644b5e26dbcd4a0de4bbf43fc858ab6c7e8fd34bc48a83fa023cc35323c4db56b9c25af11fe1a4fedb52bcd9246c25dca43414b2d2490187c45ce8f0a5868997f80eb0d21aff33a959206d1d436e0cff0d73bcd62c5)))))))
(br 114
(br 91
(br 69
(br 130
(k 8 5 13 0x21e952924a4b987a64a48ef23d061bc2da499ba0d1f86a942063e5984a9065723c47c354a081378651c48f0493a52223e12952eab43786f20d222e5c2a58a9fc24ee70b24262b5f04a5cf2b8abbc4394559a2aff05d3a4f612aa4d3417692b346c7d5a47d329325a1de79959090bc9368a798f88d2128507f8f9e44084d3c94d739b662149a1cc4a5847d96ae1437f873b6cc61e7b074cde1f0b0510f26d409091ff1b2eb9e2a42447dc2791fe47dc239c73a123fd1f3cd94db312361fee13cc552a15a791c2fd10f42acc4b50a0b65156a3621507155c91906d0b65794a342b8e916419dfe4d48a0c8c8b94f506e11d27388fba42da23294688f11194bfd0f41c354aa7)
(k 8 5 15 0x21e9924c4c89970b142e63a11587ae5c2a70e15c95a21e8321f0124d333d0993f8e12b54e126ad29452c7429602e17d880b54598a514b1d53bfde21327f10f7f8ff1fe5952a9d1a870a580851d4a62c6c62c75c241cd5264289aa29e124c84cbbc83b5447656446628abfc8f6510720f1d4c91d84884a9c8d8fb4986d8ecc41449126ceb159497441e121333c96c4ad0738d9e220f27b8e88f4245391d98ca62ae173829e365051b83b9c5965252bfc2354e52c75e241c8a883cec78a2275354f24cd9442d6918b074c94b454d5949741e54e4a4a7acb861e9508abbd26053d2e522732952c7c2942ba0c2e8a586a36530f7f8468ad20c86a3666a714f158888f91f3fa944348aa3c3abbd4a830aa569111aaad8a83b9fc1d66611a9194a0c455299e929469754b0f85ba40818ab1536bf))
(br 130
(br 73
(k 8 5 13 0x256ff20c4adfe7796c4193d77c2c7490956856cc5fe2b573151639593d28b5b5083a5aaa18a8468ce7b0f28c9725b598469b4468ad93446a84f68597c8a8b93d88d2e50b1999c3569227e737888d3543fe934129b5550859bc5725ba59092844cba43a4e15084dd267e524a2a635b33d344c542535ff5791836d241ce929b5fc7c1fc5d10215538c7c9dbbcbaf10e742d02166e73c4ba650fe1c5fe102192e85d48ca494998ba4be47c2d9fd668d568fb2167320d3329)
(k 8 5 11 0x294268994290f3bc369ccf613d74bbc74c3e2a9b0ce93874932734a4b987acc5691a284528f250d24509730f05d2154a835988c9ce5d0ca3a52a3edaa1d25d52b0c3a8fa3848d9065d528878ffaf9755ab38a9fc3fcba466361bc1e636630de730e61bd2a5b368859574dc766f096c7cde5b528c311b290e2ef1ce16c739752b310e75682055b2936c553611a3283cb0ce6234ff41c6ca19297492911b098fc2c10fa0a0cba276793a83c8da751762a08d2ea96520ba469e27f8f96d66a7))
(k 8 5 14 0x5990d2fe3eff0acacd0f0b1261ff1f10d59c2cea21e29c937face7a3fc2e47324d670b43847c9dc2e1a753c47dcf47fa168709b7fa1a78ba69a9903a61a8abfc7f8ff74c2d6611e534a6c5cfebf22e8a91985ba586a5022ae950c2d364543ee2a22ae952b0cfe1f643491bc5d2ad21648ce942e4a3a448dd2ad8aa8526d523e2cd4e29c9921b091f71962859a6446d32fb2a68a909a69fa455aaa19e83fcd5509865b2027b14afb4387913638c54204a73c943094ab840f6ad7887b15985acd1a1263dbc43fbee9a1e293295aa294538f6e712d0eaf1368968d5789b4de9b0ba49536834a830cea5b0d52da4c0a58cc2d4e354296330b3fa0c43d6643cfe1cc5b4c4269de3f9ec7facd262944d89b87bfc59a1f0b53a35d20a685b13e4a21b254689bd3473a4686c94ea6d62a6c6a843586d580a957f29)))
(br 97
(br 75
(br 88
(k 8 5 12 0xc50fe4b0c59189fa9c62c8dfe7b1238e94121b291ee1e13a9b09b87c743d8754dbfcfe8f14e4963a25b47246ff6293d23aa515914b2d8ed1c52b9caca0aff3f9411b484c14ac9fec51238a86f0967fa3a3ee142848d8a1eeb33f47c91bfc8f91f709b43d8967f9fd331b10d4d886a475152424ccb5f2d88f94e9b07ba89942991f3d91b939ccda1ec931266521a8f3f83f929253051fcf621a55e53052d87f2524a60a3f9ec3f882da63e5bafa340b6bf0ea6dfee922a9d92949494c3c4ccee4e22446c6e3dca48d90a990bf918bf1124c9965a87ced8b11)
(br 82
(k 7 5 10 0x2026920253905429054cc9c27a86a9e0b1911f20271499157f849c7e3a23e7111f2991f2332338a4c26ebe7f948b94ab54478bf349328a8349fe8eafd2609994c9c89c654f112228285461aff26286c1448ca46a9fc55e563d895d14414958eea2ff232d58f9c5264444548d91f3da791949c24cdb1f1232986c154ee9)
(k 8 5 14 0x233398e9c2fd03a9bd361fce110a7524e7a2471f07391ca4919238c8853c9d44ecb612938ceca6935fb543fd26808abcac7fc6e3e991323847921daa3f882a02fd1163f4859687f3c87f0ff2947e0ad549832c6449bf43f9fe4651f8ec4c9191f4c90f7eb853ab91094a83167b1d212953d8c51ce9523246c144b4f2416327b0ff82a1636276274ea275362344e97247cf27b8992d4ac749da5ae11723fcb98fc15fa0e6145297f83da3c28a52ff36c15d21027b3fc328fd8d88142884cad1e1cc709033b20294c3cf6958888cb9c62c7488ba47fc147e9ce3163a4447f8a0bfe7afd82cac8ca5a4b5fa3fcfd8782167afd4460a20488a3c62bfc7ea030f07e829ff1f3c85165224e3f051113fc6447e0afd749ed32a7)))
(br 78
(br 95
(k 8 5 11 0x8b1c40f29b8aac4459173f9291c48aac414880a332938880d15192b8e71124a50193c5cfea547c6c0a2464ea0fd1919e66b38ebf426c8fa4c3983f99a369a24b493a84d9e426c8b2ec64959251fe3e6f27244e321d4f20eb1f38a4e3a2353b0853a99c93919232468d24e1ac8fa6eae04593dacfe6f22a1fed61fc3faba4e522531909e1be3209f2921f1938a3c8a88f9c63a2328e93e764048f8b93b2348c919919c43c4b68994a6c47e320667115f449465246c8f8b9fd4ad5)
(br 106
(k 7 5 10 0x12308749ca427b2326e89c565248de26f2767890921f1522a91c651e4650b439e416d361bcfe4a4ff10f949ec43c8dc9e526f1257f90f0b643c9e6f0f67f94a3626384a0c047ea271905f13217e466799bc48591919c8ec7c7f3dc3cf2b307f949190459463a0ef44bc6526f093ace528ca3626a5)
(br 126
(k 6 5 10 0x89acd1711f2e63a7085f23d1f2e45cb86623fc4cc75662671d3fc7f8da8fcfc42c7b8e87b89acd1b0f172fb)
(k 8 5 13 0x77a1d132267b0da3fa329904dc8e7a2333d44e12e1113438f2598b38683cc262ab11150fe8f58a520ff158b837c8d1970bec0ef43a265b849292e532f122e7383bcce1024996d0e212794d9090f26d3fb9d621fef139c398957fca43cae40ce5da5a340963884dc549ec769211a4dc8eb2798781fc9b84c55ceb1478a5c74a595b2923a95c3c5888d49c8ebbcd6e716208da8bfe1e31452cb98ecf5ce29c9f889bfd5ae7a69ec2f829d1aff87893252ff7883991d4592719045bfcbe8d73acc4f5ce39c42e8279232504f33d5688f93342cce795990b39c43c7b47a3563234cc940f6a2b85722168d599192168ca644ad8a78c754e29c8c91d232e75396699172e19e87fbc43fde207f3dbfdcea70ff788ff295ce8b8988147456b843855afb4a89b23c8b88e9150f3172e94a7f47bec379153f89b04ab862a7f47b9d631b))))
(br 72
(br 82
(k 7 5 11 0x4a424e524a5e26f086ca5268d117358fe2ae7f49afc829178082d8df055385686f0de7553c163211256a9c298751d9168f236171b22e0fead9482b4ff150fe4352938a4c2d9378d87795e76a7071252a7868bbd648b8d8a71d43a8ec44a2d1f0b15af13788ca4c25223e5b2b9360a09b3d8b9fd7e4648c8a786d443b9663552307f99e670d498f12670d53ca51ae9)
(k 8 5 12 0x594e91f6d54147485d3fe0a3bc22e0a6f6a9ee2a24a3ccf44365270c4d8a3a4d5045b54df050ef4384caae8710e39c94c15fe6732894bece111685a2a246d594c14de6d10510537c7cba3bc22e0a6f11694a35d27b49ab4569c24ed1b828e7236628750b66b7f89923c3ac6dce3a51b290f246886cecde1ff3d089bfcf28fcc5fa1bc468b623e2a758dc14da08f3ac142eba512a70fd828ff10546c2c1fc7e9960a1d23a6527f46a4d5a47c3aa348792307591c3e020e786865399754e4f12653bfd32b3))
(k 8 5 13 0xea46e0b1f1e29b9ceff0ea445130f4cacc414de35423c6740b9c3c8379848d91e792ec162a0598ac14378fe7fb9c39cff0e7414e1aface5208744502e78a99c39c385ce6d4a8ef20a4ab9e2a0e67f839ba4df058f9ed2625270cf439e2207b88b9dc24cc4d8aad09374846cff150590927f8dc2cba26f0b8691514526e7f2bcf43dc3426eef8ac449391f11f5785c6d120dee93bd017887f0525de899bc448cc6c44d3301738d51058586f1ec2c8829655a6794a4c2c8af8953da23136ac051aa5))))
(br 89
(br 88
(br 78
(k 8 5 12 0x1fe831d0bf49833a4d372305711a19c6aa5d271f12b6a84bd1e0e2374755e9e35486c1c425aa0e76383d14285aa52d5e3e6f91b844d87923a4764a712d8385ab150a29dc944689b6aafe6e25c94ba409399c35d35122a236524ccd512e713aa6c5663612f156ab86461362348aa3a7125d0c24a8d3589ba86e924ad53f9ee1eff0de708794da862fd0f079ab8794a5c315070937233cc25aa21a70c8c37a2b2b8393b2134312e4ad0739a348487956a6e4ae70de1b49e09eff127369bc3862a056c9cda6f0289ccde7f84cdd4213c5283cb54ad369bdce1bc7f0ca468e64751523a8a9ccde2b4a523a8a9ccff4314a22ae92946ac74de671296a83fc55d23d41e5331d08d7488da484cd74f359929ee1f0b)
(k 8 5 10 0x21ed50e21c30753cdb4710770836a24a2aae9b6ac7c41dc24a488b56768704b36929147a8ba61a5c91f21aad708369ac9d96c41e4628a2dc8e3ee11fdaa931079d8a392c839acda11a3b2d883a8e53c349294736b54de0d6a19c49b0e694a361ee70b608d4296e56354356769bab86ab849289bca6228d15946cac468749aa6f36a6ca622a6d2344f5aa5b24a10a8d252712dcac1b5aa568a39bc2d13d92b56769ba193b48e36ff))
(br 106
(br 78
(br 133
(k 7 5 11 0x3fd330f70f0ff999234a61e1fc378f70f8ca0c4661e384af9f426cea6d3f4aca6f0f3788085f28e6f8cb847fcccfd07b8c9fc3d8fe566330f9e9e48a933266732864625224b5520cda6f09399a6e2094a7f8c8418f60ea830e68d92d641326f8ca961ee9)
(k 8 5 14 0x74a5c998e9164fef122644cfe0fe7903dd7cff138cc7410a56c4ce90e916652f13f88ccfc1fa9f1d5fcec8a89b9282da671943e7a4543ac657e04f2357e6b22cacc944f441cd6bf8c95992c040ee0e26b418fe3243cf7159d8369e4498dae11322fd27338e82641acf68d87c4c1cc7e50d26bf94b9c84849afc9cc4e3a0ea9b1fc9910fac849afd5984a364a3c4475e31307149909468a2474eabf8f94121e7f1ce1d5255fa6c4de26e18abfc3844b89770a4e3e878e121f011361d6322aea0c05c31f378429129b11f8c88399b8499837a02754d849ccdc2799e833a4c49a761bd371506752883a2a7e2347b87ca5d22528308937a6c3b88f9bd366706b948778fa1e26e6626c839337f91f379b50f3992e8d0792986b38a4d7f23))
(k 8 5 12 0x3fc226e770a944d9050384f66f89a85fe7f0a58797e8886f13b1133387a95cf010de20ae75688ca0a7f07d20e8714e8e82b854207993d1cbf808a51e21b60a7b08d14a6fa39fcbf94a4c0adb6c643aa0a6d10550bf43a9d24ae0a414a493d8c9d6374f3780992b6af339eb9dfe1bc1a54a8d02acdcaba7b194391124a87137a7c65d2a108d5692726f1950c14fe21c43d3c3fa6e890379b5121bcea7fa64378284ff574384a5066f225d2a587c2c1ad321fa9bc145ccf5fe2e44d9119d9fe2a4ed470d614b379adce10a6b43a66022b43a64682c6482b84416126d17e7f27e1fd73010d2308849c434a1e7e10f3f4c87f5cca40de6b0d63b918829732b7fc7d2697))
(br 112
(k 8 5 12 0x46c4c88d568ad286760758da64ad85c64569159d87b0dead172fd8591506f5681febe7b4c5fb1f7fc1441cde2264cc53caca64a4f7117fb9c3f447e0e9338845bfc3fcda1a50f295684988720ee79fc0421b079190d2367ec15ff1f4ca5c468919ee0221ae721b238388d9430b04cc7e0aff7e88d21c8f812f4382c7dfe94a4d5a911320974cc6e32465ce1bcfd06f389fa8d1262026f0df1b9190173842e331b9ea64f223a56c647fb9e269d)
(k 8 5 12 0x3c4bf0bf05ba0c8e1a136bf2361bc893f87b4dbc450e661ed0b87837d5c59237432d8fe8d94ba411b053f85b20a28683949fc8682d966528d087a36530b7487f1d22260a832fd0b8da4485a2a444a1a2223652e98788d46c237432366f2349b94ba5e227a56d0c07a89379ec44a6c50d0d94a360a8b11a4294f13685bfc2c9ed4a2fc4753aa517e4348b06b5fa754b1911922c216329d80a360e3fc379ff0b10b7f9052352e20aff48ca49d5691921a3fe220df0d27aff07fc767a7592c2c444505e30787c04414ff3686b5390f13ba292341d11879ae029703c4d70f8381fe93ac8eb0b05da0ab30121642c53a36b224e272992a4413fab873a7c664a4951d21a4ce4a8ea3417c17e92505227592c2c1bcf61ac3dc74ad85cf4f226683c3c7fa3a50c1be3325949c40fdfe4ed430ff359ee524760e8d89a7532e7))))
(br 95
(br 88
(k 7 5 11 0xda6a88d14c14582c7cdad50d68f11a3693b1b5aa877fa6c7482527146ba5fe06d7f96c16ce2afc9c42834d7c7a12cda7f6aa4c12ee90da4ba348a836a347f83b9c9d84bcec8e91da1ca6824a421e3b3b3fb55263d41e6821d52f251238a891c264ae721e8d8751b67651509388a111a23cea19d0e9792ba49d836bfd2e15b8b85d9dc754a4a438a4aff45c8e94b3b8a867081529243aa766d91b55369d)
(k 8 5 14 0x10715b22d8a23526a108709d3f89ca767f43c548e88702152eff11dabc8c9a898f83187d9ba244493f3fa2e225fe9da1e2a9b1238389712f238f9074144587f4b94c4cc25e733b3fc74739054da462a9350b543fc05b2bcee5216c91a8643234e247ca295e3627719739150b623a8943a524a44cdd26b0d6892062f511398f8418a63a28717253238c9249f91b3f9fe2026b43cedaa9d4d826341429fd112521c5364a43585394a352e45622ff13b8c88ecec898bb29388fe4ec89ca4949fd220e231c8c3fe868cc5446901466471f119a58af94e47294bb5526a5))
(k 7 5 12 0x1333d38421a3b5687925247ab5ce137889374a64a8f11a4a4a1cee6ead7fac4232938988b08b87a56221c24aa5c5692e0da2c8813cbbcf68b264778ad264794b8ad48a4dce0f2235fead1ce9358a9c416363f5c21fe708e758a5c0e2e105b82ac52e0f69773d0c1fe9773c948e88fa3a9782bf526b9)))))
(br 78
(br 106
(br 89
(br 148
(k 8 5 13 0xc323e8d1369186b618c31e71f469bc8f9ec4d87b05f4f4c2424b26f4691f3a493afce29323e24b2311a79cfdd2186a50c34d9bc2e936935f9b451c2cd651a112a523217c7d93a4d7f331168b8735fa3e24d1f22e4f57e8fd7d360ce5fa4c8ba3e45c4599cdf5b4ee4f210de30e761ec37b0c2ea9632035c8dd2a50f655c8f9eeb33d46c3c225d2468e924249cdea57981464e23493afd12a524e45a424f4b5c9d7e2b7271e747359bd8644c1bce23a5134d14d899428d0a1d1d133d3d89b28e379472e8e979c9c2f9e6a109b2e8abb0d7e1f44d97461afe824f4f574965267f)
(br 143
(k 7 5 11 0x6f0cc4f4b60794e4b73d2f93d3f9ec26cde43e7b2308d48492a32469b49e9374f43dce4be17e3afd7f81cebe4f6327991a64a083dc764a1379cbf4564933fd04406ae1dc937ec757e2b7392b29ed1c495264cd0642f3151a093724341a58bf48536404f5125468a4cb4a5ce5fb131422964a4960e1fa99adc84f717)
(k 8 5 13 0x1fc4ca772728e24f214c890a66769304cc9d7e9f92724f0fa084da0ebf43e76e70de237391267d3f9194fc8dbf49c9120bb1b4e42e87bafc64f27f9e93d0accf5419bc6c226af1d2761e4ff255f8339ec24eaebf03d944f27f90bcc4e4de2fe1e2046f0bf9ca244e50226cde793f8879bc7f23a4dd397ec4c0ff473c8734cc84f7170da27a7b90a7e27a4943dcf51a6b87c8c19e1e0b2529335f8e8449028bafd36484bf4b93915c93a948494af912752c5cfe49c8e9239e89748e4e8112745a94ab83f4ba35ce04dc95d23f6277f0963f4572987f26c7f3d13630a94484536433d7ea648989cc4e4a4951784a35fe3a47492e8d23a4951d7f8e991a04748d65f9645f9fe839134947fafd3f25c9e9fc7f3b04b9213cbf5fe47489bf42c9cf275fa652733)))
(br 95
(br 82
(k 8 5 13 0x8d8898ec044cde72547d2710a214359c49e0a271063013f929252c51023eccc24e5baf9fd2ec32660e244a524b1bc94d0cfe23b571dc2eca5338c8359298dc9499c658a24a99224b78ae0e32522f433fca5b6831273cd1e1e68f2e8fb0bb271d8f34051f2329088399a3f654b83cd1e47d2e2525b7c9c58a4e437a142f9d217e726d244af8de2e9771139285799a3e314c84b9dde6713fa4c3e92547c0e53f9dccc9da320baf3929258fba4338fe278a1cb4e91258ba3c6212d532ae79883278573fcecbb290799fe3ef93886f0b62b8f3379fc93ccd121b47cc943683f44c048e9393e64b1f23a4e6323cce992ccd029b)
(k 7 5 9 0x4bbf43f8ff41e668b07f99d2e1ff1f7ca6c939074587f84b7996c8911f92be5368121e464de1d444d22245f2839be521fe7511979a0444d028922e495030799b0c4ede60bac50e6c3948fd2268fa45f201c9fcfa5f1852e93))
(k 8 5 13 0x8d1be527107f9c9f49487f3e85123a5d44a2c8b88946864a2e7f4d847c5c89cb4224fe56e96113014dc744dc9666225250abc4cff2707d944fe4ba6e52db13621f294b88b18a458c27d0ef1bcfa9b648494db93a5d332108712377c84a21257c9d27f1ff218f83e896a4b4b84be43c83e944ea979987b0fa511f224a913d8f935cf42761469aff48cf648d27216289294437a3c3e53b49c4c3c87d6494da3c848c9e64ec43d1e519187d7ccf4358ef1d5364989922690a4cbe36d1e27e9b10f9fbbd0e116512447111348a1e25be449e43070d66dc8cde21c3da42c90e216451cb28744df26f3fca44b62624a8f0f287a1cdb24e0f327a6c4c93cf5f20d6671269b2124c88e9d5428f9194f21f1383ccd86ad)))
(br 97
(br 126
(k 8 5 12 0xff1ea45e667922679899ace2e21492ce4b2a72aa44d170f58bc056653c9711b17089a37319ebfd4e2148bbfca5842cf5fea7a6a6424e268392d41e663cc4ba0f335c9171e67b27295a4a79a5d4ec915a0538b949cc69699131568509cc4c9b46da5d4e75aa88d2cc5993b98ce44694e997a8b91555397214e9b9fa5c2b5022a74b29d321274b5ccc44e5029d8546bf4b4cace4a4954d132126bf92ace031d0b942a4a05d10e970ba5b8cae444e3a4654e7511d3c94e0e6a7a1d72476964f4db1b68f27a871fe40acc7f90eb9afc966624c98887a04799e86722e26ad0f398a9d8af9)
(br 146
(br 148
(k 7 5 11 0x9911ec52cc1d6be2058a27e87c744ca4632ad1321acaba6cb3923193bc3cc939f89fc65f291cf55a8721e1bd8a27b3b13d3dd2c629df3956c4c5386486f48ceaad4db6c1d51e59838a5c9b12645de67f0259c51e45c25a3c993f8c41b51e117479c58a1449ba2ef30da993fce54abf)
(k 8 5 14 0x14d0db3a8811370f9f90f91c7416b3f9be4e27e7f26e32f923af5043d1edb9193721e4dc8d4e4dc5fa65662643fc75ea5344651e464e2474474a6711ac46e2e2e519a5a3cf33f8c94dafc46932db52c04488910f6a722644c7fc86b6ad649172960f69322c9cc1cda24c98c5cff1311e2927152afc0fef384cf5f2c506dc8cff4c8ad093c84fe10a9b5f893c84bfa6bcc4bbfc5390e21e9b6dc8d9229c4b0e6294fe6b0e6294d75712b5f8bf2bef5b092353c46d7c91c66966706b4f50e3bc599fd264c4931b68710e4f527498feae14fa5cc477c8c24d32b31193aa6ccead1315689b52bcc48d5a8c83fa4d723fca68cf231b6b94683cab42326b91d2cbf4c83fcd61fde64dafd4a8f8e8db12b272ff9e87f9d61224448d72872462e6765c63b3d27f138c87944c8f93ab4899094994e52b15f333))
(k 8 5 11 0x8521e44d0d64840ca5f2c50b6486522245fa4e9908f5fa73295293f474a691d3ab6c9092712147c8d4b018691d0bf52ca41d4539fe3a14abf94d45ea1134d0ad96b24112bf5288156ca58b1b121648bf17e919bd4a15ac513b52b9e1a2948d7ac1c4fd191373113345e33653a845a2495c9c98aa64ad014d8949fd338cafd4a26e7f23b1923a4d8991129b26f2152c042368e64899326aa23aa6d7c1acfe113014dafd4b338687b04a519bfa3c409121134d47c354abf17e4651a29c1fd4f197ccf58af3)))
(br 89
(k 7 5 11 0x12113d48a43251228cc343fe8224b1d8f8a0c748ba7e5fa1602fd17e2344d9731223fc5d1b297487b4663a7c837c7ce9234155323f92b9492509b44c0423e5b484e23f9dd7f1d79a94245f20d693a52914c85fa97330895fbcc8988789399c9532ad8e88d24e2948ea7a8d79c061ae7)
(br 95
(k 8 5 13 0x11923c4963a7eb6c798f336d324759212f253e4932024588b4386521526c97eae47390222ef347c963a50e938f91f34b1d2a59fc8b8b92664b0109926725113011329993392d0cfe4042e4b62e5319dcce322671d26689177a5c661a1c41fe32325ce1c5f3250ce08f3fcedcf0d62bcd0615c4bbfc405334788fae43ba5de71d1e62642bba5ea0e32b0e74c6968f045db6713bbce3a7f1f222ef9479190fef979b152647430bfc73c6462be43d51d7f94d73c6ca99024851f205b686ba44488f19c409127f628817c91949444c048cccc3e6fb538ebcd36a5)
(k 8 5 12 0x43e5210f2516192c7e3a0db92ca44a89547cdf1d4b8929bc7e8499447fd0e3a52c1ff654ac764b330fd7f91d24b17a18474cf2543db71f7c89da472123a474fe0ea0ef5b6dc961f2921a43d2192892bfdfa0db87a563b1f3db2450d0e48c3a85b91b9c43be53623a25c8b7fbf42046f928f93aa6db60c3253f44cc743f90f308e736c30a6e3b293d8fd2941acff2427e90e7b4c90d24afd6488b23b2152bcc93847ce2f32b63a24b1d0998dd5c91ccc22eb71f23a7f2472786b6d7246c9ebcc79a943da42459177e87e89897cfe7b0de1b4f69579b258aa7)))))
(br 98
(k 8 5 12 0xff41c9a1023c934a6931214a5fe0d57fccd020ca5349b0c26e366488d03ca360a7b046bfe0a42c6c90851cf7137c87906f26cce2266764a460afd61a9c3fc7fc4c2c9230549839d213a8e727e91c146b36a4d924b4794144cc3cc14358ad9b60a1e6427b9190909dc65059bcf5217fb541fa7b7f83c8a29e4eaff0ea216364951f3ca467b90b2536ad0c3379050939b586bf4d848c6191b257f9ce9b8d824e26c38387b1ac7fc843d9230522c3fc968ff8dc8e0a9b56836933266ff4a5872112196826cda1f67329618932327d7fafdaaa5)
(br 83
(k 8 5 11 0x12129a8b39c7ebcc74a4c1f81d69b2511b1d7fb6c8292123b054d83dc164623486a2c7b7991d48491ba43d87b3a88b36c15271f0a239c9243cff898ff26db61ce47d27131ff210f6db8e8499eca50733d9d422e3a48d1b2cb431d88b1de93399b60b2907fbf5320ff7aba407fbcdfa6f35a651ab31fe105a1bcc82a642147ebfcd62648507b64c7e0a93568fd0fd3dbfc49b9c7f9cf130ff3d8b305b42a4dcf054688521a49e3af31fe4cc4c798779ed0a0f69324ef330c154ab913236c465b6f9282798db26df246e0b3d7e9292640b667898855067a505e61ecdb8ebf47f8fd958f33d91b1edb61fefd5c87b49e53054692110a3fcce47b6c26e1ae93cc4da2623db7012a24b474a360a3cc36e4b398eca54ac3)
(k 8 5 14 0xfd475fed52e43688d475fa1fa85235925ac4dcf44687ec153d8dbcc2663a544fd13271828999ebfdaab307fba6ee35433916e9378053969fc752686d8f39f9fcfad511d9692d24b1d1891d23b3f2272d9ca957e11af51050a679afce223a3e9fd4246b55664843f88d35a272507f368c92388d91c1425b233784ae47059fb555a292d512d23aff95a941ae0a475fa1fa8524229294cae0aad235921fefd2344688d35882a36461e471235ff2b6aace3e930475aa1aa9b23647c75b614d34885535370d09b9f89926e1b1d79afc938fe8791d89886bcc1929ba7c757e4643f9aa9b6db0d4a30c6489946bcc3f483a3592f513b94847592bf17e1b516930e723ef3ad88510f0f9da366b4cb556701))))))))))

end OMA.CellHier97ab3b6d

theorem OMA.solution : OMA.R_Green14_W_3_15_R2_H2_R2_H2_R9_H1_R9_H1_R9_H4_R9.H2 := by
  intro c lit0 lit1 lit2 lit3 lit4 lit5 lit6 lit7 lit8 lit9 lit10 lit11 lit12 noRed noBlue
  have hn : ¬ OMA.CellHier97ab3b6d.Goal 216 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      exact noRed a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
    | false =>
      exact noBlue a d hd hbd (fun t ht => hap ⟨t, by omega⟩ ht)
  apply OMA.CellHier97ab3b6d.closedCell c hn
  · intro x hx hbx
    rcases OMA.CellHier97ab3b6d.r_bits ⟨x, hx⟩ (by simpa [OMA.CellHier97ab3b6d.AtBit] using hbx) with hq0 | hq1 | hq2
    · dsimp only at hq0
      subst hq0
      exact lit2
    · dsimp only at hq1
      subst hq1
      exact lit9
    · dsimp only at hq2
      subst hq2
      exact lit12
  · intro x hx hbx
    rcases OMA.CellHier97ab3b6d.b_bits ⟨x, hx⟩ (by simpa [OMA.CellHier97ab3b6d.AtBit] using hbx) with hq0 | hq1 | hq2 | hq3 | hq4 | hq5 | hq6 | hq7 | hq8 | hq9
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
      exact lit10
    · dsimp only at hq9
      subst hq9
      exact lit11
