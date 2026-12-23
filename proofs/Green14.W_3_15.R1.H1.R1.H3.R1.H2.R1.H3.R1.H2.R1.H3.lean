import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

/- The bit-parallel progression checker is adapted from Michael Siebert’s merged Green14 certificate; the search tree and unit-propagation witnesses below are specific to this node. -/
namespace OMA.GreenFiniteCertificate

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
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
def rejectOnly (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 512 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
lemma rejectOnly_sound {N : Nat} (hN : N ≤ 218) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : rejectOnly N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold rejectOnly at hchk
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
  let clashes := Nat.land (Nat.land s0.1 s0.2) M0
  let active0 := Nat.land (tiles g 1) (low (512 * z.size))
  have ha0 : Bit active0 (512 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (512 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (512 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 512 := by simpa using hx512
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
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

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma check (g rounds height code : Nat) {s : Nat × Nat}
    (h : rejectOnly 218 g rounds height code s = true := by decide +kernel) : ClosedState 218 s :=
  rejectOnly_sound (by decide) h

end OMA.GreenFiniteCertificate

namespace OMA.GreenFiniteCertificate
set_option maxHeartbeats 0 in
private theorem block0 : ClosedState 218 (0x2000000000000000010200006000040000040000000000000000000, 0x8000000001fff400000000000000000000000000) :=
  check 7 8 11 0x4c44e52546bfc4ac245494f8590122a28e472546c5c82cac9e8689ef432122a2cd215592e49490d6e0a2bc47aa4578918bc9e46b10a3848918ba5645e4224a81c8d62b70d11532120b2b1471722e28d7e5897eb60a38bc8e4a99

set_option maxHeartbeats 0 in
private theorem block1 : ClosedState 218 (0x2000000000000000000200006000040000040000000000000000000, 0x8010000001fff400000000000000000000000000) :=
  check 8 9 13 0x42cab25c2652e81c848594242c85a652f371339b8975496f231f631d2f21b23848559f6a91fe7da135590d944c8609337d908aac867224b332672f2434b2424866723849254c5212429913791891c9492a368f0926e48e2b39b8880cc52125f4b14790921a5b4cad8aac85321831799cdc2730190823da69f13d57c5e6723acaf42ce12132d31a634e5e9bd56422cd2b1662be43012564bd4690b0673052665993726ec713e27d82c51f733ad9339184f9559ed6c9ec8c688a34c966416b71f9092d17a9523eb31051835511a50a5a7db465e2bcc5a38d1304a10c14ccb63f5b267239c869a169917e55851afc51aad3217f0946b166335

set_option maxHeartbeats 0 in
private theorem block2 : ClosedState 218 (0x2000000000000000000200006000040010020000000000000000000, 0x8000000001fff400000040000000000000000000) :=
  check 8 11 13 0x41444ad49995d4ac5ad1e5a3160b8725649566ab16a4b666971254c69b3725648e6625b338f92b20a969ec5aa5c27b218b890dfe6723a3abc57881dfc454e2fb2123895f23448a9112b50b5868bfccda2711235a93368c052e101426de894ae6e0e32d13138bec2be8f23101b7cde2e8f16a55857cce4611e2d6925b27a6084cc2cf6739b94d41459aac44cde3e9f044ad460966c9969493260a0d180c14535a32d4b8a4d1df65252154498982544409012d4c92bdbcc1a6c5c285029f9b859a5d5b1922d55219da2598b54f95e472f

set_option maxHeartbeats 0 in
private theorem block3 : ClosedState 218 (0x2000000000000000000200006000040030000000000000000000000, 0x8000000001fff400000060000000000000000000) :=
  check 6 9 11 0x4051a7b0d6ada4a494f62032750cb45b8a34684beb68da4c142524b6928d7f8859231f33aac93a5a2930584a5c5761611243b262ea7d2c28dfe4f9471174ecd6ff5484bd1e4f23

set_option maxHeartbeats 0 in
private theorem block4 : ClosedState 218 (0x2000000000000000000200006000040010000002000000000000000, 0x8000000001fff400020060000000000000000000) :=
  check 7 7 12 0x48d3729e1f6c77f9ac292d116b0d97895bfd562d4a110a50d3d5e31c31d6a6b4fd6c344c7558a157d1c9789925d5e2b24bcbc284b54258a4ccdd3f0b24a4ed2d8aa622d5114258a0c73caac97a8c25e5e4a5fe98d45a24bd474457a2ac81156d1137888ff688a79feab25d8f51958a32be068d22294851d5e1f747a7d262a25d2d9880c75ad26028f147a48a3d2656af5e8af81855e032326e81c2d3f27

set_option maxHeartbeats 0 in
private theorem block5 : ClosedState 218 (0x2000000000000000000200006000040010000000000000000000000, 0x8000000001fff400020060002000000000000000) :=
  check 8 10 13 0x44c244bd2344888d24994553eb504462e5f68a84449231f642646896884bcbca7c55310ff448849c5031740c3892ed1a8a343883e86b47c5d6a3258211f4d2063fe5a9b8ff91ad43049a1948738bed121fe48da25aa247d9fe9ba3d2ea90c9608d10fa9f2f91f27c235fe4fc8c3fcd6fb44adc7d8fb2527dc56de16a9292925c7dc56de8f0c74ba7cd64c5038fc9c49c9389985cdd3e26488b463e3fc51da28f10e57893a3c51e4e812fc5c55d37a4a125493d93a7e4626694bfc96c7c4f90d85ab499a8e1ff333b8ff95a3d2e1c49f1022d51a2455a4b5094a4fac72630d11108146953297f8549292f9cd5e15293c8d3e1463156a6b263732965793e5f47c5c4a51a2128d25ca79115aa3ce252d2992cae2aab

set_option maxHeartbeats 0 in
private theorem block6 : ClosedState 218 (0x2000000000000000000200006000040000010100000000000000000, 0x8000000001fff400010040000000000000000000) :=
  check 6 8 9 0xa314268a7c4e4556097c689c4414aa9379caf5a21a72d0bea10e7050c986ce5821c4accdc94c0e631f22e27d1784869adda241499ce58209f69bf53317a86a5e630b

set_option maxHeartbeats 0 in
private theorem block7 : ClosedState 218 (0x2000000000000000000200006000040000080100000000000000000, 0x8000000001fff400010050000000000000000000) :=
  check 6 7 10 0x90aa46892199c04478f61ec8f47c8f86149e025d50cdc137331372f3291e4e480a3e2b230c1424d1152516984264f37508286133726f1f5e8a928c3166f0946cd485a023142f603496889bc2e1305

set_option maxHeartbeats 0 in
private theorem block8 : ClosedState 218 (0x2000000000000000000200006000040080000100000000000000000, 0x8000000001fff4000100d0000000000000000000) :=
  check 7 8 10 0x10926f015a9f6bd12b939fe4c69e2d63e2d4b340e02c91163255a23e68b4c8688b80b25466920a5a93119317a788b2ae9b57c2c23d6a0ef01399661cc39c7c2471780abd362cc7f9314de3f031017fc5d468d

set_option maxHeartbeats 0 in
private theorem block9 : ClosedState 218 (0x2000000000000000000200006000040000000100000000000000000, 0x8000000001fff4000900d0000000000000000000) :=
  check 8 8 16 0x4ac16a91b2d2448a5497828e9e7b4bd5a49d2f59cc41f747a4897c35a73916a436671f09b8b92a4f5359c8970a7a2d2ab398c2c5792f5989bc7c5195f4f81845cbc3f51a4dad4a690256e967facc1373d858b346abe2f0108b2b23f48d4092a9088b8bacc45a4245c733388d4b845cdcae9b9785491a972cdfe0f6c70f64e48ba867a40c97c5d1a9b478d31ec22f3347a341fab54165e99c8469a4682a4339578b554448e66c11664791797cc41832f5492b090c92723dad6ca2cd1a15f4f8184d8c9566972f1368d8bc062a143332bc20246c152eb32429e895b4d37998b54ce5e4c53946a6e3e12eb30975993725d363f12e40c974dc7c2d505848c1267359cabe16bd

set_option maxHeartbeats 0 in
private theorem block10 : ClosedState 218 (0x2000000000000000000200006000044000000000000000000000000, 0x8000000001fff400010040100000000000000000) :=
  check 8 8 12 0x3fd231392c8f20f25f989492131791a34a7a2a18e45cd445a5737688456530b13d9b9239a93148c91c06528d8ba842aa48e9aa4c065248d0b88aa426c9ba9ea325331469822d468a344691f4dce48b90508195d1aa368ca522b72924246522e45ccabf2668ba85825954945d099889cb44b1a9e868af8bcce464b40a6cb6b72368d244ad4260ce43067309829390a8aa66f110a6cb69248e7254b44919821472324717ad95156d230851b4e656d46c19bc266a9f028d3e28d7e50cd61228c792867234c9cc149c9399ba8622344c10be2128d9aafc14f68afeb74b4b4b2846a4440e3ea39acde6208f9aaa43fce64bd46d11364bca95198c9491b172521228fa3c0c1f446a446894757ad9391830911f1199a7e4699

set_option maxHeartbeats 0 in
private theorem block11 : ClosedState 218 (0x2000000000000000000200106000040000000000400000000000000, 0x8000000001fff404010040100000000000000000) :=
  check 8 8 11 0x11717e1531746c8c4b5662a45f9a451e062462e8d91ca446c14469518b8d145c5794954cce460b334d260a9f29291921948af27ca4cdca5933918b319d65a48ff596432954846c5c459232cd1b492a21668b96c145998e4ce4206746c8e2f2948aac3fd2e42d274a87b3fc4b9274ab1e924244595e22d474f8182cd164daa42a65e4f616950af368a359a362ec90455228da4857b048113736a3612242971364b9175512e8d5485f9533108b98c0c4692a4bd334d86d47c5c988f631c5586ba5a2e9e25efd8b891abd2f99d2592bd

set_option maxHeartbeats 0 in
private theorem block12 : ClosedState 218 (0x2000000000000000000200106000040000000000000000000000000, 0x8000000001fff404010040100400000000000000) :=
  check 8 9 12 0x11725c4dc46d46061154797e8d8ba8c1471f136bf8186d8baa463a2e22e8d7f9478facc9188fb2463a452e40c4ccee9722c3ba169b5486747c91a5437a5d66bd2460c94a9a43fd661fe5f8ba354615c469218facc5fb053612a45b045259222ea346acd52b711f4b899a5d524dcff0da93d3d8e28eff27225e431f59847aa45fc2c48dfe2f88f3fcce2fc4897d468d8baac2628f5489709737a44c19b854a4447a3527918c127b3345ca48d145eda93c8e224eca6a43392763449b48d260a9f

set_option maxHeartbeats 0 in
private theorem block13 : ClosedState 218 (0x2000000000000000000200006000040000000000000000000000000, 0x8000000101fff404010040100000000000000000) :=
  check 7 9 9 0x13315a34446d6cc14fcd49a91712eb3648af4a8ab29a60a7e6f3d23e23e951a35b9a8545234f8bca42fc8489946a7e6b1121225552252d15f95507b56cdc48856a2e96956495517f3710d9bd3e6627c7312e2aafd17e4a9b5564f04bafdfa7b2ca1564bafe9696a453331

set_option maxHeartbeats 0 in
private theorem block14 : ClosedState 218 (0x2000000000000000000200006000001000008200000000000000000, 0x8000000001fff440000000000000000000000000) :=
  check 7 7 13 0x9512d4ac5426cb55e8e61ac44ad4b36393190c044d957136a5266e70b0c97e90d3f51d8a9194dc969099bbf6164f0992756608e1a48131a954e5f1313ed3a2322f5f74b8a9052764ed33abda48e91913396a334997dfe02ff1525684765e898a88ccbc5e8fd44882a24a7378588c89932869175054ea26029f14e8591d42c4a87b53ad480bf64e1930d14a4148ca94c618cf6a712a29e430117a59c2e5eaf

set_option maxHeartbeats 0 in
private theorem block15 : ClosedState 218 (0x2000000000000000000200026000001000000200000000000000000, 0x8000000001fff440000008000000000000000000) :=
  check 7 8 12 0x1274bc93a5eaf10d829058891121b055b86894f888fd4c8a3294f34925e44482d750d45edf3709bc454a4fa9e7a0f67f14b2fa3b149e8af979325253721a4b69f3d4bd3e139a7c753a2942f6325753ccc8e8ff5391d51c2253f4f23a4d888a253e17b1d27d4e799e84e5934b43453e6317518b7262bd1395289cad56f1d0fe7e9ed2b15

set_option maxHeartbeats 0 in
private theorem block16 : ClosedState 218 (0x2000000000000000000200406000001000000200000000000000000, 0x8000000021fff440000008000000000000000000) :=
  check 8 8 11 0x889e4a79ec978939e53e8126a476df4b10924eb54f83d9fd2f16f9c92f84a7cda8ecdca394713eb9d3e7228f4f9b85466f590de996884fcec4ecbca585ecbe73554de430115e4644e69b3d979014749d89d04fad54f599cc0c2bca69bca79cc369e5bc97b1c4d55d978aedde9f3d0b7a7881ce468c253f279bc2c408813f840b453e4dc434fe4d4c87f06daec640c6694758f392642d49bce67a036cde726952836cd6229f5090b24f2f0b7c352ba5ce497886cbca3a1a7f9ccdd0110151a64f2c5

set_option maxHeartbeats 0 in
private theorem block17 : ClosedState 218 (0x2000000000000000000200006000001000100200000000000000000, 0x8000000421fff440000008000000000000000000) :=
  check 8 8 11 0x14f0f73d4bc4752f8088b9933d85cb4a790b4065f1929e4f8ff10e3f93f019089ca164b4959ed3c326024ecbee65b0878089913390c0464921808c92652a7f2765a2430125e9d8c9bc2ce9e2f62a42d3a2730b28c316df3d062ce54a42d332d21719b68a527245e5e45dff5515f3d09922ea557864c5e5f7308eabe064f62f4f808ff0ff43b244bcbe4a92f3fcf63f4c543a954f4b11714b214388753847622995187b22e8710ec722ea32564cd8e6fa790b4ac858bd4e9be5e53d01109abcf43f51953c8445cfe121529fe0245c7ec849ecad4e7907f2063f4c265528c518aad26b3d1fb2188a1d3f37

set_option maxHeartbeats 0 in
private theorem block18 : ClosedState 218 (0x2000000000000000000200006000011000000200000000000000000, 0x8000000421fff440000108000000000000000000) :=
  check 8 8 11 0x52484a033725a404952d90142e6e30d012169537d3c4e69eaf0b73f4a7a2e28dfe7fa48529a54e14f4f169ac93753e72798595d2625365aa322e57c9e034b13721aa5a0365348b36187b42c5996c526768bd2c5b8fd42e1a42d938bcdc2dd2a21695599be9e3f444a02539ec80901a5c2c3da8d5f3d12a18e255666f2bc4e52a4d9fa89858ff55d3114a989275ce5ac715e4f666bd0955995e3f4519375544c5e024055513dab85727cdd4f2f

set_option maxHeartbeats 0 in
private theorem block19 : ClosedState 218 (0x2000000000000000000200006000001000000200000000000000000, 0x8000000421fff450000108000000000000000000) :=
  check 8 9 14 0x216809014da949c899203739793b2573390c74a78acaf4a492753a965e3fc4fa752f13e26d3aa513f112d89dc04a6cbc528994492f2953b5937c6414b69808c385885a54c39e90144468cf43450d9e9735b6436f14a5ea57273f89c8a78ca94a68544d34d6291739a7311206a32de4753a2f51d07952a9e032123a4ae222723fc0424622293114cb1536214b7ce444488dbcd62150f492230904d888fe40dfa5747f859394064e7953cf53e26c2658a426af3d14aa397cdc27440616349fc25e7f9ec57c2c8ea7528689fcff2723fd4e4554681146c313a12c693f83c91d4ea50af858af80a663a2542ccd62ce33013fc49d0b4a84a92d4eaf0afa39fe09cd3e161e6a33d8a9172031d212af939fd7b4b

set_option maxHeartbeats 0 in
private theorem block20 : ClosedState 218 (0x2000000000000000002200006000001020000000000000000000000, 0x8000000001fff440000000200000000000000000) :=
  check 7 8 10 0x93a2e7f2767f8a92974997a9c9c9394bc4e5336d549575bd6c9a935a5935978a70fa2935d539fe9e1173fc0415d80d8efe4c69ea793cf45b8b725c8287b07b3aa64aeaf17a55e932f80835afc8b9112932729e9e7f58d1c4669e0f6afa393d24e4669f3b07fa794f5fade9212f53c661a14b93cf62f15

set_option maxHeartbeats 0 in
private theorem block21 : ClosedState 218 (0x2000000000000200000200006000001020000000000000000000000, 0x8002000001fff440000000200000000000000000) :=
  check 8 8 13 0x4d4456932d1514d4d64d67b471219687f9a884cf49ec044065a9ad6e8ebf0a73d8776187745ca7588770fd2d47e96a991dc3f5014caa4de6b1620ba58b0cee5b4b91922ec91931551cbc3f85b4087f0ecde28c80c24a73d89520249d4f1916a49e0a7f0f70b5e856549978574164e47553010428aa6f3dc2d32af1922fd3a0a797b24b1518c95243265e8ea9e4e17f314e42c493b266216b1d193499c9fc524f654672af8591d45c5887f5a9921330b2c477492ca476622de72950fe4e60a4ed1764a9e7b4f

set_option maxHeartbeats 0 in
private theorem block22 : ClosedState 218 (0x2000000000000000000300006000001020000000000000000000000, 0x208002000001fff440000000200000000000000000) :=
  check 7 8 9 0xb514758a16992725660617a2f6b33b09712ec33bd1e430115e4bd0b368af5e80ecdb05192c70c25e92124f2f4cabcde51c939032f10b37c7c85abd2ea729e5892b14f4fac82fd634790853a5d0b0bd84c065f49

set_option maxHeartbeats 0 in
private theorem block23 : ClosedState 218 (0x2000000000000000000200006000001020000000000000000000000, 0x208002100001fff440000000200000000000000000) :=
  check 8 8 12 0x12b2d33123f391fb3522a57a022bd4f07f3d9bd5b406e62c457a052f3d22a98843853b1cdf1780cbc9891d5b91d4e8266635b0ad98a5f495889918e850a92663a9d80afc6894945e2a2fe1610197a5d86255210fa42cd2bf5b8a94e425e730b2aa1ff2fa48bf85c753242c56e173d27a0de9da5513390b597c059227a97d2431ca79fe2e26d32bf27a3fc90cbe922932f8e8a94ca5d632d0b14c8972dc2de8f1f14f25e730b0995892f8597eb60c7092641e6431f0969474bd2f3d9cc2d2a2a33929e97881d3c57cbd033d2728f83dabc9c9fe7a0ff4f47f0e6f12f9a8b126b2f1326f9391f85a5d4e23f3b12f4749c9cb1cac85bd468e9cc860305

set_option maxHeartbeats 0 in
private theorem block24 : ClosedState 218 (0x2000000000000002000200006000001000000002000000000000000, 0x8000000001fff440020000200000000000000000) :=
  check 8 8 12 0x31c8fa8c17c971fe1a5e8ff8188a94985a942fd6225e6b8ea5d8e14c3c8a4cde2253e72292a521b118cc2c9c93990c7d3eb524e6284f97a7f808588c586afe8e15955e6e9f0bd4fcbe1617e9521a34e0a77242b1a0a4d6aa9f8f8ff10129888c361613b218fa7c7fc0d6a09cc161a81a7c8fa06a3a7a64204ff4b8ff81853e7290c149094f9e90d8ac8d3e4bc9f3244644ab262a6f2ae4350b378c5d1dfe9763a9c4052e14e813698a2035507f85ad692406722048e9e48597e2056a405113cd24628c73c8b51e6921fc9bc9a148fa5c4b69e4765f394f91f27223e9797a6c8f8fea7149859493f91f4b94f4be729f5e8a313e5189f8593c5197e31885146d34f9fc29e3e28cfd80a5d32d1

set_option maxHeartbeats 0 in
private theorem block25 : ClosedState 218 (0x2000000000000000000200006000001000100002000000000000000, 0xa000000001fff440020000200000000000000000) :=
  check 8 8 12 0x3f49d1fa4f54e6310947c8fc9c8488f9cd32fd53cac7e92b8f93952837946731463f49b959fc7ea5d32d1063398774e84e9de3e25c4bc7d364047f29627a97978fd20a7f132978fcad4ebd08e4ae4e04737a9c4ca6c4c9929aa8c828fd5e9472725e3e4d54714e977f8910eea514653a655f0326a406727d89c939909fc762150349c40d8a5b1329718a1e4da7f103484f2314892eabcca2644c9a30b0fb4de5656c999a8aeafc5f68b14848ad438fd04c8de3b2caf52a7f03f5323912a7f378b52431116b2727a909fe467da9ce69f

set_option maxHeartbeats 0 in
private theorem block26 : ClosedState 218 (0x2000000000000000000200006000001000000002000800000000000, 0xa000000001fff440020100200000000000000000) :=
  check 8 9 12 0x4dc9913a1fd32c30fba5895bee8e1bc266564dd2b2f11f4ac9ce61ff2b3ecfea70fb22a90a543089ed19783eeef4b0ff577f852932d11de3ea30fb202a70bf4155b68c2e6e12a8f89523ea3adb4c24616bf17e9912f4dcd6fb279050c75a9f7639386f2fc9b8e6a721a445324be9226f1d534a6901a4df6bab520a6986f34cbf398851e456d015f96a2230142cf34914699aeb46ae9f1114888ca44994093e2054e14a18d62910818f8de9f0b15fa66ba52c53cbdf6af

set_option maxHeartbeats 0 in
private theorem block27 : ClosedState 218 (0x2000000000000000000200006000001000000002400000000000000, 0xa000000001fff440020100200000800000000000) :=
  check 8 9 13 0x274588c71330b1a24aa749e254909a3012b48cac5fe1dcd11a2998fa5c325fe399212f72b192c747c1fa46ff4b8971321e52a26a95649f72b0fb262c97fb1cfea70d380a3e1a664c54649863254e3f09753bfd8e29ea726e4bc7e06a3132262fb639a2bf12714ec944893bed2253c97818790fa4bdf6910fa4ac3298d4e975eabc80a9e2b54f85856986b61852e1fc735389712a7909d519211a65fcd5fa654c87f13a3989552b4c48ca580a5c474d2bf6893718b5b137569154a9fc194fe39a9df69f

set_option maxHeartbeats 0 in
private theorem block28 : ClosedState 218 (0x2000000000001000000200006000001000000002000001000000000, 0xa000000001fff440020100200400800000000000) :=
  check 7 7 10 0x26a8151a7425d8eb51a24841b6b3194e8d1628af12e3c90eb553a94539013e87d81b246293a326065361a4362227642b10fa2326d0d3278b14052f2f4d889112344b14b893b1cdf2f09764a331f5388ca5c58ad41f5234f13653bed5ebd

set_option maxHeartbeats 0 in
private theorem block29 : ClosedState 218 (0x2000000000001000000200006000001000000002000000000000008, 0xa000000001fff440020100200400801000000000) :=
  check 8 7 11 0x2bc4daf426d7b2b0ca4e83f84d58afd2ec729218b395247f8bf97d76b62046b2b463afe9e9f0c7978bd27a9f0895e89cb1d3eb5112c92392f17b010a38192f63de52ea720a29dfe14ec797863a9d1f222a3a3e7f9b831d12a323e9b6992121480cbc97c752ec328e1378894f7fa8eb1146c9638bf414a7ac4a7c453e29c9d15e90a257afb13a47442cd45fa0a814f89b4d4829058fd644bc057a25cb51052153e5a92e1a696a7cb5a49a54ad1

set_option maxHeartbeats 0 in
private theorem block30 : ClosedState 218 (0x2000000000001000000200006000001000000002000000000000000, 0xa000000001fff440020100200400801000000008) :=
  check 8 9 12 0x2fcc318a58bec162a58ead42f4a514aa35a90114ac582ce4889620fe52a6c68a7c27e3e13c653fa8da613f0110552ce429e731d0ff16253cbe3a29e6b494b8d10fe4154b628faa51557dac57e69101b09378894f1f668d345a92d5897b47b484054a7f3142960a888b580a9e722c41f72b4f97b112562c4c59b9053454e812729e831cff05618855aa96b27917e52e4210e4bb1cfb202a7a38c724622086a8e3ec312781a1a27df64ba9e9a4c4539632f16251cdc579114fcac618974ad4f0309d29d4a40d63210af4baf6b31917e8587d808b54ac97d25624bd4e1627d29e9ca9e063ed7ac9

set_option maxHeartbeats 0 in
private theorem block31 : ClosedState 218 (0x2000000000000000000200006000001000000002000000000000000, 0x100a000000001fff440020100200400800000000000) :=
  check 8 8 13 0x444a70ff0d068afe62a521286ac4988c91bcbf9b92d6892d2f460e6e2665ed1a481f4bd4bd244c9fb4b908af81c040a75ec24408fa4eac63465a97978c514f03a7853612bd0a757c0e4f3d13d2332f8688ccbe5622481232a56284454f4f8ec545f83eaf55e16ab12952726249e9a2bca714e68a945396ab1a4cbd8e29eaf81c2c4653a2fd6226e7dcacfe2952b1fe61c0c4e87d52b1d0e4044c88c9f54a9d29247e1693ac52e23f2b1599193d959017f8998fa5c9193d4c4fb959fc379214c5fe0a58c95d52c6fa4ad4c997b1d4e26c47d22c51f67f25e8fa9c29e7a2033d9390197880c168e4bd01257118fd543e884cf4b19587d6385392b84d1d4f819455f93

set_option maxHeartbeats 0 in
private theorem block32 : ClosedState 218 (0x2000000000000002000200006000001000020000000000000000000, 0x8000000001fff440020000202000000000000000) :=
  check 7 8 12 0x1fc90ccc8cdbc55453ac4fe318b13b89ec841fd325724613d53a5e4215e06b142eff470b11492c56b0b5f96f2de5b09e94d4ed32229eac6919fd3f370ae1fd32265622f49912eb13b81d83b3c8954493c9b9a67f4fc7c9b97e5cc5382b1335ea24de9f698a70bd809055398c4cc99af53a589dd2f2f

set_option maxHeartbeats 0 in
private theorem block33 : ClosedState 218 (0x2000000000000000000200006000001000120000000000000000000, 0xa000000001fff440020000202000000000000000) :=
  check 7 8 11 0x27b4717a476064f899294294f29f3f91d23afd4ec8499a5e1fd7e27a9f91c5c26b218190527b1722e41606898587f10e27cfe572222e89f2fd6e1fc9f4c9cd8a414bd4e87917a52c5c4f839a650a4387ec444fa644fa94fec520a5ea747608ecf4fe9f0bd0f29f3fc5c518975f85296c734fc0e033717a11482a1d3e2f53a71

set_option maxHeartbeats 0 in
private theorem block34 : ClosedState 218 (0x2000000000000000000200006000001080020000000000000000000, 0xa000000001fff440020100202000000000000000) :=
  check 6 7 13 0xc926ebf0232a49636f85cdd7e7f86f8f96c7f9371de3ea31fe1179ba46b12153e3fcab90a9f23e6f828b164868d1c2df114fcdc6b10227e331f5f9cc91a16a38954ae3eaf

set_option maxHeartbeats 0 in
private theorem block35 : ClosedState 218 (0x2000000000001000000200006000001000020000000000000000008, 0xa000000001fff4400a0100202000000000000000) :=
  check 7 8 11 0xc398a6b57062afeaf3317e4c535628829216997e9fad8972435b95858cb4d317e9f99c7c99c5c2be565f92d2fe4242c82b245aac4318eec322a8fb4c58becbf3890320a9ca66972fe034717a64911326ee21c2bb0e3e0fe58c5d7f37

set_option maxHeartbeats 0 in
private theorem block36 : ClosedState 218 (0x2000000000001000000200006000001000020000000001000000000, 0xa000000001fff4400a0100202000000000000008) :=
  check 7 8 11 0x42c3463f21133415fe4cd0b8f8809dc1126f4bcae5e6b26608c9f5525ea9e5e17f1785b24474fe25d4e47c4457e82c2d1d8686f21c21e56975aa94518fa15a633c8d343a1a414b54e84452e51a051214aa31e43ca247d88fcac774bc843bc14fec3147998a3bee561530d23ebd9b881ab489436620af4b97f470917d95a730634ba2642b1

set_option maxHeartbeats 0 in
private theorem block37 : ClosedState 218 (0x2000000000001000000200006000001000020000000000000000000, 0xa000000001fff4400a0100202000001000000008) :=
  check 8 8 12 0x16a42c8ec90d140eaf0502f603217f8a74cca390596b0e3e4f44d6af054f92d16b2b10e4154e9f97b4c9c9354752f23b69698c91fe6196ab19692f16aaf82a5c45e1a5a99207d8b95c8bc341fe2e815884f26b574fafca398a2445ea056227c5ea744ce62b1389331057fd1ca3cbd4efb19217ab5bb88734462d0ec38f8974ad179783fc5d7e0b6d316a3c8c55f9627322e2950a445224f039902c568969566675726a5a8b51f66b14a799e888bed624d539829fd3f37

set_option maxHeartbeats 0 in
private theorem block38 : ClosedState 218 (0x2000000000000000000200006000001000020000000000000000000, 0x100a000000001fff4400a0100202000000000000000) :=
  check 8 9 12 0x1f685abc8eafc9e9f64f4ae94db7c2c5283fa9617175fcdc25b01294c32b63ee2291ac692ff20229d0b21645e2b094c501a69312b28ba1a2d49aaf4c625da3099e95d256859624ad01688b12d55e4b462b4c9f5b0d68588ca9ef64f6575705ec052e5cd85202265a35bbd8fb8bdbe932f2662564b6674d8f89ec1414ad1a48b190cb4464c76f077a6d8e5e23e27b4db7c0d2b9b8af34c6312d588972bb23978439213fcb586464b1162c3186d33b91915d4b97f57c8cc77b1218f90b47e7a4648285893d33219bc0c909fe11953a6f5d9792d26ec558cae8f93

set_option maxHeartbeats 0 in
private theorem block39 : ClosedState 218 (0x2000000000000000000200026000001000200000000000000000000, 0x8000000001fff440020020202000000000000000) :=
  check 8 7 12 0x45c4c94a84cbc45e233710d4f85361ab7a78a197ce410544cde222724e622695b92f2931158d44529112943ca669214b2f0329fc34a5a894fcde1a4744fc462e44464891a489f9badc96b144fc846283e8ecff175892f25e93814321addbcff1753cf49889692da49ae9e4764e2734d8681e4fe93cc62f151fe0a958a5e5e2722754a2a5632f1525292f58d3cee4dc2beb34f638631524ec8452a222c45893aa5978c57f97c7f95923aff589372b34f88d453f33

set_option maxHeartbeats 0 in
private theorem block40 : ClosedState 218 (0x2000000000000000000200006000001000200000020000000000000, 0x8000000021fff440020020202000000000000000) :=
  check 8 8 12 0x1370b117d2f2f12aff1391a64e60b0d3fd3c4c84bcbc698d317eb74cc7e4212f2f12f3b12ea523e5fadda21a2bf2c4938ff698ff4b98ca7a3e2641ec757eb7c79dc204d2524c51fea7c754a26ebf0575fc044d4af1f4c8a715c4b8579bc7d630312a17e25e5f016894f10190bfc2457e4652f2f9988942425dfe2549a9d65ea76484bbfc648634bcbd62c713241423f3581a6490a057e23291c44b12541a4f23fa941954ad122b092652e12e2dc398cb11868ad12f1f909fc4753a58a056a9f

set_option maxHeartbeats 0 in
private theorem block41 : ClosedState 218 (0x2000000000020000000200006000001000200000000000020000000, 0x8000000021fff440020020202020000000000000) :=
  check 7 7 10 0x7913a2652d4163e7716e2652d2b90d4148acb53e4750520b0da79fc5b8a9222c52dd3e26439b148482b93d329d3b8a916e103158bc74febf0b1a78b121d8e2432d0c9808bf62cbc4258b358bd2c5f9774f8c92783fb4c3456e9fa78bf1624f9fe2f230732f921314b13f98e13c3265e8713d23b4ba791116ea163ede7f8b86289921a9a984fed31322227f16e1fd8a73b78435115b9fe72b52fd3f37

set_option maxHeartbeats 0 in
private theorem block42 : ClosedState 218 (0x2000000000000000000200006000001000200000000000020000000, 0x20008000000021fff440020020202020000000000000) :=
  check 8 8 11 0x1421f50f1f04653e4cccc7f2fafc4d53e4cd7712113f353bc7eae47c80a5f33266c70ee27a7b4c5389f998572de871fc30ede21c954fc7c1854a58c4fdbe23332f9332425491f5ba1c52a5a82a428b9feef370b13c84fcdc4ce9f233984cd2c1cd3e55d324e45fcbd3a58ccc4a89d69c7cee14f2f18e2334d8f839ad53f3709f998a727c8d0e29e4f2fc2c4653456e43e3c195a69f0a5a694b203378e94b13e286233790ddca58b7a7c8cff8b

set_option maxHeartbeats 0 in
private theorem block43 : ClosedState 218 (0x2000000000000000000200006000001000200000000000000000000, 0x8000000021fff440020020202020000020000000) :=
  check 8 8 12 0x3fc17e2e2c52f16321102d145d3e2bdbc6885ba1e0613b373453f1f22a21e9e3463e0a5809632f3184ea94b116268c7c69d3c15cb78f8b75f8529632f4be8cee0bf2b90f4f14aa49094362b2f638828719aa745a922c522221d4a27502070a52429ac158626ad341612750d162889314738889d17f1118b059a97c488589dd02b74f89526a8905f202c9978b757a843153e2c49f57ad44e8b727ceebf8bd6c47c264f25f12e5dc202998ed2e2e7f0c9a784ba071f5891731e5e870c75392f8f94f23e45d4f2f4382ee648c7e8998fa5cbf23a828a9918a90af4c90f2303aa54be4154e979798c588a73193343a9ec71159689ea02c915e4b4feb5a5a46098a962a7f5fc5eb64b

set_option maxHeartbeats 0 in
private theorem block44 : ClosedState 218 (0x2000000000000000000200006000003000008000000000000000000, 0x8000000001fff440020220202000000000000000) :=
  check 8 9 13 0x9ad545492b2d0b196bec224a6162957da6e630891fd5b8095b15182dbe169f2022927d96d2a4b49995b8ec06424e60a4b4bd12b7d85be971d96aa44b68f1958bfc1622d696968812c55d8e83b8a94fcb6665b0de5245a9bc77a589a98c378c62791d202b13baa65a18f0b8292eb6242b17d87d91948552b10fd53a3b1595cbc1582b14ea129921052c852a80cb5192592d12a4b44a9bc972b9989f048519a3a9e562b1571527797901203211fa4e4a790c64344be4866b2da392d331f

set_option maxHeartbeats 0 in
private theorem block45 : ClosedState 218 (0x2000000000000000000200006000003000000080000000000000000, 0x8000000001fff440020228202000000000000000) :=
  check 7 7 9 0x1528f8fd3f89b9fcc72b09e3f9116388fcdd3e5323e2d53e18d8e1921b60a7307ea54e67520a9d378ec4bd4f8584e9b63e20282d3c64a0b2f105a794f2172f8bd2c8289d2862e0ff1126b054fcdeb62d4a65b

set_option maxHeartbeats 0 in
private theorem block46 : ClosedState 218 (0x2000000000000000000200006000003000080000000000000000000, 0x8000000001fff440020228282000000000000000) :=
  check 8 10 13 0x4c5391332d20218cad8da194fe7330cdc52a3a3aa5a4044285b39d5c2d9fe6e40d2b0eb690b63fcdcf33d26e177aac463e0a980bfc5466a88c7eaf211572f85fbf8794f44492186d549c9132dad93d95cbc1a25f3c8369cd4e25ec718e8096c1a7212d9e51242d012073d2164ccb40e70b3ccdd2aa112a11531a54feb505acf65e243358f844aa3352b61dcf6ae4f41fc89a8ce69e1e48513a8927a1e6731d2d897c745aa148f96c4f4f24d51d4291f27a9ad6cb75727a9cd3c8f885d3e73873793915a638909cd4e4ea14890b72d87529a567f9bc143f65e0ff4f0890fe95a7cf62afb

set_option maxHeartbeats 0 in
private theorem block47 : ClosedState 218 (0x2000000000000000000200006000003000000000000000000000000, 0x8000000001fff4400202a8282000000000000000) :=
  check 8 9 12 0x588c94c9f44153a890a4d3e7a51df63ecee26eb51318abee2e25b17115958d145c6f118ef4f47c9625a8bd3c96d1c30a8f371a67fc048b896c5ca397df71531a541f76f25627d5e5e4acfb7f93730f2b8f8414da4153a23e5f4a8c63b1094650512f9eb4c41421b4d2a4bab9213ed050d33aa549f2b1f60974b4169e105428c94152a4b97b1cde08fcaca24b1623e93211f958ac22f4fa592d2ac90a7ce53763890c7e57051378b8637fbecfea7

set_option maxHeartbeats 0 in
private theorem block48 : ClosedState 218 (0x2000000000000000000200006000001000080000200000000000000, 0x8000000001fff442020220202000000000000000) :=
  check 8 10 12 0x4bc5f2b29eb1f8b0a79e88ea757e530a79ebec8097e42ca79edac9a885cdc5496b1f23f2b2d937524bfb144a9fc2a48cad58a285331f10529295c58828953163f8ba6c2c2133d9b84266b3d0bf37bf9112224658b4d8f93d24e9197a9c77571374e53d22a978539ea9c1e67b0b8e93947c1bd233ed2b3d2172f5e840e133d14e5bce60b4f04d67b6f9b90ba7a422a485d244a98b09ab93d25f491379ea5f0d03b4c8c5a48a6cf52fb7d5d6a3144a8b6315f64f12a0eb092dd5cda42cc523e2665a4154d4460214f3d0ff68dfede5243ba67035721697488a710a38a424f13229cea9529e9c895a494f0ba2f3b96c4e47534a124c94f47c8fc849e26484932754a8ecff5b

set_option maxHeartbeats 0 in
private theorem block49 : ClosedState 218 (0x2000000000000000000200006000001000080000000000000000000, 0x8000000001fff442020220202200000000000000) :=
  check 8 11 12 0x11921217d02ad212951522452b010858ea664142f9f6815692a9d0d247d05298be8913d42482b1421440b149dae840afc4154ccc54919446671fab9dc9a888cd6b6958a18490d4acff41482a756a870fb528954384ad24b9d745260262dbc8694a2948a9e57b4f0a53cc7e7a2124498452ce453e731d82a427f0ff41495449114150e2540bd869fd2a44a4f3d4be2a22495a7a4c94a404b687091226b6404ff05628890f24c95c9386f2965efb27a49c21a54f2255153f8ed4e63

set_option maxHeartbeats 0 in
private theorem block50 : ClosedState 218 (0x2000000000000000000200006000001000000000000000000000000, 0x8000000001fff4420202a0202000000000000000) :=
  check 8 10 13 0x3ea744c9cc68942524854a8958a98c9c88eb469e34490a663e7723f2b071359194ce1614d35a634f819034c890aa488c5481c2d6e870b711252c2c9c9394a96e3f50b06db4cf52b4cc7420b1d3191d18b058694b41482b258e565052b31d959fe9e2a50506d5287527a574cc0c828b72a4950ae81c2d32738f8a4a54c704ad5e5673149bc95d9e93d278952141024930a4e3f1223a9bd8e13c93a448731a942424f3983467a6f27a3f63e4f95a665ea70995f8a714e29cea994ce3e2aea514e54a6495992c79784e9a5011018e9d48a9739784767b2f9591f81a9447e162253d97b242265e47e063b88eb4409b213eaa4ea993792f254529014caa50e1fc4ad423f11f959bc95b2440e0225f1f40d4e9939905474142bd90bfc22a639e491a049953cbcc697

set_option maxHeartbeats 0 in
private theorem block51 : ClosedState 218 (0x2000000000000000000200006000000418000000000000000000000, 0x8000000001fff441000000000000000000000000) :=
  check 7 8 10 0x90a248a83eaae8e0a6b5232bf979ec998f21d485a5491a57254788aa57192422cb7fa4c8d17119a6a2a91cbd365354729b274848891914f4ba3caca69152934d4085aa42a791cbcf70912e48c8294753d21919ee7b03

set_option maxHeartbeats 0 in
private theorem block52 : ClosedState 218 (0x2000000000000000000200106000000408000000000000000000000, 0x8000000001fff441010000000000000000000000) :=
  check 6 7 9 0x31c2048f849921a723247254c8234a6ab31d17999091d4aaa47211671797afc52d0534c9d9c8a5ce54d848fd16a7ea34750ea459c448d3645add1234d0508f84c8d3295

set_option maxHeartbeats 0 in
private theorem block53 : ClosedState 218 (0x2000000000000000000200006000000408000000000000000000000, 0x8000000101fff441010000000000000000000000) :=
  check 8 8 12 0x48c3c92a2542fe3291c953a51d27254bf48cff150b09fa5144692c5135a58bf4145fdc452c3dafcfe3ba4882c654b297270f6a58ea4f6074f928970813c935b8d2c59c152b0b111a4a4a3ee1245c86a9f39a5909059cf612a72a31f1471a74f9c83dace130b82892c2492cf4859174dccd7e52445ce49c93920b3d84d848b884d2e722ce0a3157f5197b243d88b889110fd88a431f4484a8fb3c92388c2497c8484a432553837a9c46c947da167b4ea644348ed3e7225642693510fb999fa8b9791d097a3c2c92c7c5290b3888d22aa7c2e32246a7c96133329226e332f5f9511a62ad4a919c5251194ba46a7156266d3adc7e42a9

set_option maxHeartbeats 0 in
private theorem block54 : ClosedState 218 (0x2000000000000000000200006000008400000200000000000000000, 0x8000000001fff441008000000000000000000000) :=
  check 7 7 10 0xff25521216c920a8b93990c04243379c84be72a78c84e51f0b64ddca590111b392972797d347d992212c508ba84c997c2cf24bd3315664c052b311fe9793a0a627ee72f85827cff534ba5325e13a9f449ae029713964811ea153c9e3220319324d649c93b2493bed2b15

set_option maxHeartbeats 0 in
private theorem block55 : ClosedState 218 (0x2000000000000000000200006000008400000002000000000000000, 0x8000000001fff441008000200000000000000000) :=
  check 8 7 11 0x254ab11e4aad48a8bf314f225f1525e25e6e25cfb0b478558a3a5f495ad3c4f8b52fd1f09137a68634868f2580a4449484cdd7e12e47a9c26ea798c265e26293d3c98afc2551e23436cc54f2f8a892d745ad2484cc45acbe02c922a4558a23c62cdc960b59bafc25d6a2762a808fb29b3784a3c3f87dc245a91592c651e2d44966f091224bc657e5da3810148c662a244ac915a3d26128f0c213c5a96d1e24f014bcbc496328494d2631522a1fcd709a4a42bf409010a4ad66ebf24e49e134d4c42634f7dc5622b1

set_option maxHeartbeats 0 in
private theorem block56 : ClosedState 218 (0x2000000000000000000200006000008400000000000000000000000, 0x8000000001fff441008000202000000000000000) :=
  check 8 9 12 0x4044a9127f05d4544dcbb01ad88ccbe66630a513abfa3a5e4dd2f4f8893793511152cdc84cbc2762a1534f809bcd618a45612426672f31a3c4cd012672f37882c04c6971218c90520b19a788aafe2b978fe4841b51aa11013ecea4dc859e542894f919232b121640431a9d337f89adfc809de5ea14b852d2a8287713a8a8ee5ea12063ee2a111a8cdd2f4bac51ec32021a701a5a0a14f194049aa724bc143ed5211d4e9de03210ee464a94bac5fe244488a98ea742554a775f875091224e208954a4efb1274492f373a89111948c564a6b13a2fe2a24490a2471809bd3eab

set_option maxHeartbeats 0 in
private theorem block57 : ClosedState 218 (0x2000000000000000000200206000000440000000000000000000000, 0x8000000001fff449008000000000000000000000) :=
  check 7 10 12 0x2460b7da69f4b2465bd15a7d66772511e4ccf45364a49c992b2a3a5d1524aa58bf14f68a9c1ecaeb19bd367b090a15390b48c4483d95d2558d366e1122460225d636914da7813e58dbeb34f92c567719202939477f9050d38a89bd1cc9166d185a027f1374067b27a793d8fce4a58599fe8e58efe052d96773715d9da2f3d166162a77fd1ed20b7b2cdd4722e4bcf64721

set_option maxHeartbeats 0 in
private theorem block58 : ClosedState 218 (0x2000000000000000000201006000000440000000000000000000000, 0x8000000201fff449008000000000000000000000) :=
  check 8 8 12 0x22c5267a5265ea709f93ac433854cac5399cde14ea13f8fb1f65266eb125e4449553a2c589519ea5e4bd525469717a6a2449d1e3f8a4cbd39809214953999c8c9594f0cf2f9c8a4c049f2568594b4acf67f93acc35893a3d6210b4494f2f59888ac488a7c2065eb3a889906b47a24a74584f65e4aa9ca893eb18691148c5997f472eaa4aa2545f72f909272a258cbe56970a5d3e7297853d36662234f272a8cbe5658497d35238b85faa41fd7e596969111ea888f1fc4f93d3dd3c5968f2792ac69315

set_option maxHeartbeats 0 in
private theorem block59 : ClosedState 218 (0x2000000000000000000200006000000440000000000000000000000, 0x8000001201fff449008000000000000000000000) :=
  check 7 8 10 0x891121130112b153fadc24f396884cc84264f6951e5153fa7c2722232125e3cce4e24aa263e25f1923f118acac53c8fcde2211d4bcde0247450c644942ce774980a56962949745c5262a14a7f8bccd7e116456a22cd55a4c04526a280c665e2fc2a54a9f1662a53f3b12e5feb72f26e466a24dc50a2495a5eb73328e1fc9f9b94722337adc7e42fd

set_option maxHeartbeats 0 in
private theorem block60 : ClosedState 218 (0x2000000000000000000200006000000401000000000000000000000, 0x8000000001fff449048000000000000000000000) :=
  check 8 8 13 0x4ac4d68e2b85742d3a4c43eccc47a75364452e14735c8c4e899d1e02973b8730e67d05ba785b1ce6e8f05b9989712e918ca02750494b68f8ca753ebf2664cdf69389b6489f0914d92747b144fa1626a26132f04ecda714de660ee4f2ac4d93e8906b4ba644c93386c7d3a27c4c93e9717e8f8c66b80c8422b19b09193fe6225c3fd1a7da7c809924c5f69b08fc666279979014d41dd1e26cfea52927da3229e9f9891797c543a839c04ee4fa5d7e4dc7fcc4ad93b98a744ee3206198a7e6f1f25e4f89f5583fa944fa5d7f0190bf44b88b5389f28e4d6631f9094b0d60de6b47d3c85a3f3524aa7cec2651e6188f1cd360c261da4fd23f215287f9190b132c34bcdd7e256972464ba6d6303

set_option maxHeartbeats 0 in
private theorem block61 : ClosedState 218 (0x2000000000000000000200006000000400040000000000000000000, 0x8000000001fff449049000000000000000000000) :=
  check 7 8 9 0x30c4bcdc49e2b2524a26b0bb491f4ceb224b59a884953e9920699d66422acff2672f25e2ab2f4fdbc9d91f81d6672d11322643452e7b4744c93b4487b25c89bea7e424853956468a732309723d8644c560701

set_option maxHeartbeats 0 in
private theorem block62 : ClosedState 218 (0x2000000000000000000200006000000400001000000000000000000, 0x8000000001fff449049040000000000000000000) :=
  check 7 9 11 0x272d10978cccc2256e2852e1cca785b5ba3c35a5e0612e56e5f092121ecf24260a7f047c24a24bc3dd6cfa894fc2c39909818979ad36232445199891148e12bf4fb14828ab2464c5233992e4aa0a9fa484ba46bf132b702366f095f8284db8f4e67b4d819252468ca64a389f9dc164301

set_option maxHeartbeats 0 in
private theorem block63 : ClosedState 218 (0x2000000000000000000200006000000400000000000000000000000, 0x8000000001fff449049041000000000000000000) :=
  check 8 10 11 0xc30f63886d1ecea44a844a83469f3d4788d2842549250a24ee12747c544692b1f95aac6887d0f6a144a7c4a903648a5bf499a2abf11d34840bf543211398f9ae0223d0125e4fa026d20251d0d4ae671526e2649bcceb626461c7c2acda9f80c841e5338f90b13f2f1a3212692a27c3793f2180bf5129712e0b798a242253ea5c052a2dc2b29998c044d52e775f93313798939adb444f84ca842252a9f7ec064220697296819034bab41ce9e1ad12b726e82a7c478974a8992256e2465266e954fc042262298891afd424fb161227c14b334b8954db24254c99289f12b478489f2129595a862a7f

set_option maxHeartbeats 0 in
private theorem block64 : ClosedState 218 (0x200000000000000000020000600000c002000000000000000000000, 0x8000000001fff441400000000000000000000000) :=
  check 7 8 10 0x2728d081579274fa5ab124e9c88b119a5bf54221d52a514627d0e046abd16a3256445018ba1d4252ca4cb452632464a9998af95d545191715f4946ca56315054c4468a8c5487b42ac53e3441ec9f68cdca7a5a9b8a7c550f175f9154b454a96d1162a77fcc42a622a79112bc6889f99d3c4462f755194f1fed1a5842aa440911424ee22a8d4b5fe4b485152d14f9c47f8af5a97d6289

set_option maxHeartbeats 0 in
private theorem block65 : ClosedState 218 (0x200000000000000000020000600000c000000000000000000000000, 0x8000000001fff441402000000000000000000000) :=
  check 8 8 13 0x14f4be668f12297a8c99cdc5385f20a4bd3531a9d16a110e4151621c7d8bf17e8f47666a354c4452d293da724e481afd3a0d6319c44dc898e92d97a8d52d10d125a81a447b5f943011fe528a79ac2be5b5b2d9332674f14b2f9b8af14999bfdf61a2466128d2d4689058492f5acdc9896a429092a29dd3e2a25e5aa446896a4c6128fae8b526f0986afc29e2a29e562b6a4d3d272334796a6efb3dac4a784266aa12e68f5fa0a4cca514a42444b44bb2f414c614a4dcbe26efb939ac152a5ab97e4766e08da7afcd64dd4f7dccc54a72809094e4ba112a9113099ad6d46454a50d146a8c4063228489142a59bcbc4dd0b405230545884ac41469157b4c9c83ed03194456225a9d94f7dac62ab50525a33b4de1625e42b4509adafcf69f

set_option maxHeartbeats 0 in
private theorem block66 : ClosedState 218 (0x2000000000000000000200206000004000000000000000000000000, 0x8000000001fff449400000000000000000000000) :=
  check 8 9 13 0x99132d116e30e524a532a129a5369629f4b9d87b1168ba966ec91373c884c155a4dd4f13253cd6456133d0634894f91c154e0d74f13252cdc9b8d152a6c47d369f5fb4c102a19492d648a4ca494c644ee329f5884fa9c47e52c908fa8c4693647d467b64b444b66e28cf629c4dca13da7e3247d4b2fe52b1a6840546c914e0433fac4f6811fe3fd6e3fc93a3d62d12122649ba76b180a7e46b509930d4e26435a7ca4a6a9d9230ce23c7f68a2ea59ba6d7e07f61922c92248f89ccdd233f899038b451f1d27d1f1fd7ea5518a32464dcce9b1298a87328d1e26e7f07f2ba8e76b503fc8d370fe33a9536bf58aa4918a509ea9d6323a38aca7a13ea334e73734ae9e2027f22c53d1c0a752ce6e695d3e96af

set_option maxHeartbeats 0 in
private theorem block67 : ClosedState 218 (0x2000000000000000000201006000004000000000000000000000000, 0x8000000201fff449400000000000000000000000) :=
  check 7 9 10 0xb1117619fc25f6f9aa7c4bd864453e2c458b449211aa327c26b2f7dabcea7111e202c9a5a1a11b4b4355e28c56a1ac921ab1549334bc9eab28bc453f1513514f3baada24d61a20b4910b351379aa853e27d0d296a797d56693175a8b115643562a929e4d6aa9f57c8c5fa5225e2359255b44568ad50aa44f5519aa7da731

set_option maxHeartbeats 0 in
private theorem block68 : ClosedState 218 (0x2000000000000000000200046000004000000000000000000000000, 0x8000001201fff449400000000000000000000000) :=
  check 8 8 12 0x2b64cd46992a63b3105193e855a851c451d23a9984ca8e5f5b4489ba8c4cd3254afc889114ed32d398d244bc45cdd4a6884554d48c659221454a764ec3ed53375184588b5acde7a891461f62ad169dd6552a515b266bf9bcc6230d04797f334bd924a5f62935108b152a364c06962ac97c744be3b4d25e2bd032913726546153374fc4512186a91862a66f110bfa78525531d9bc054b1723a4c65234455aa5fe2bcd33fcaa91168857c5d92a74de7a2a4a4ca45245ad463ad11a2548a9152a7ab8fb57b265f2b

set_option maxHeartbeats 0 in
private theorem block69 : ClosedState 218 (0x2000000000000000000200006000004000000000000000000000000, 0x8000001241fff449400000000000000000000000) :=
  check 8 9 13 0x9d9ec2649f49e472d12f52a03390ee07b9bafd3e2a5ff3105f1fc2d51a8f5192f25ea325a26296afc51cbd524fbd84d932a90a354aacee1235a838a9552bf2b22d60a24f3988a8d3f4927229d224c43fd56774e82feb71f51c368ff51cbc146ff9798c618619b49a77548a6a44accec4887dcbd4ea127311149416a24165a4be72d14fcd42448f18737528a716a711121c50ea31515aa3ca8afc295471f8884742a57f37a8a5b31051aacf626f1144829b3dc793d4fa8c96cbd4b39688a92626d10f3347c29d1e2a4eb4f27223c75a68a79d8ada8ca78f88727223d52a32bf1e6364c3409197a9e6215f4b2627dcbd5256c296733d4144ce6e3ee5e82c653e444978ab20a9f38a244e65e82a95a32b

set_option maxHeartbeats 0 in
private theorem block70 : ClosedState 218 (0x2000000000000000000200206000010010000000000000000000000, 0x8000000001fff445400000000000000000000000) :=
  check 7 8 11 0x14b4dc9bc9c5267655e5251e5a2972da8bfc4650e53c573fafc5265222b4f9d8b353c3f84b61afc8ac7c296a27da689da921c663158688fcac8094fa4d2ca3892acc95a7a564a5477fdd65aa92965266e4550b1473ba78a3cb5297f8a6cde3eb520249c3dd3d2ba492d0c6970b54b9ee8eaf

set_option maxHeartbeats 0 in
private theorem block71 : ClosedState 218 (0x2000000000000000000201006000010010000000000000000000000, 0x8000000201fff445400000000000000000000000) :=
  check 7 7 11 0x1251174069e11b4d978a6c9c4ba84a7d44ae8ad82c968f750255663dafe9e2fe8e9795c2fe2e8690d4bccc2567a8692e21a7ba782567a91c5c4556f0d47895cf54d2575197ad45ba2e25d5221a1f4aba39ed8eaf

set_option maxHeartbeats 0 in
private theorem block72 : ClosedState 218 (0x2000000000000000000200006000010010000000000000000000000, 0x8000001201fff445400000000000000000000000) :=
  check 8 9 12 0x16725146598c3186954bc34a68446936526f4d46d442321fc3f92e9612f95d250aa5478a8cbcff4b88725d5623424e7d46d44534a6c94fa2930b86d74f6b514b4be2e2463245c0f4f67f0ffa4a669721642eb2544a8afe2257447aa3498ca155a23293d3447cac51a16544526ab11a6c5d1a0e2a913b5ac661b1515b1ff339894712f2f8094914942974b51374794911547cbcf64b26e4b897598b50f242b44f68d85899cc453e524a60a16a4bc2e5f49a884ba3c478faa925e23c7b85a1417561c569216b3b86a34a38c84a56a7b12e25cf62bd57471562bc57a2ab53dc2e4f2d

set_option maxHeartbeats 0 in
private theorem block73 : ClosedState 218 (0x2000000000000000000200206000010000000100000000000000000, 0x8000000001fff445410000000000000000000000) :=
  check 7 7 11 0xaf2464b6034f186a78a1638c30f7015a8b7202b54a8af1fa595238ad3c2869e232b59bc7d4759202454a3a4a6e2d430e938b31614656a77f959257652544ecf6919a6a725b011391673b5ac2e9e29351404a357d2ca78739690b4b55e2168112da4b456b05

set_option maxHeartbeats 0 in
private theorem block74 : ClosedState 218 (0x2000000000000000000200006000018000000100000000000000000, 0x8000000201fff445410000000000000000000000) :=
  check 7 8 10 0x11714e8babc22d1145c53a3e2a0f6af80d3c5195e4e45a90d284c24a87b2668f51c569f5913985a0245d4629253cec56896a93517eca48bc069e4b52b1fa9d92d3f62f497fd2ca892b45dfa08b86ce6661a27b23223692b3097469435b4c616272566630d29eaaa63178a84a69efd29a28eb72d14b29b297ec5e032f

set_option maxHeartbeats 0 in
private theorem block75 : ClosedState 218 (0x2000000000000000000200006000010000000100000000000000000, 0x8000000201fff44d410000000000000000000000) :=
  check 8 9 11 0x13ba793b4be631525ad108d5a94e9a84ee7298c548a83c96b599cc7e1a6314f4be2a16b2f1599ca5b1f688369313fc547522b2f20b1f4acac2bc978a12932fa582d4b68d80a8e2e42c979ac4065eaf0b515f1512e5ea309728e230d458ab10b39885979112234d5392755845cbc39aac8fa5e9735ad48b9112233d5aa3e2348b0ab2de7b1780a8da24bc68a025752421e933b22e53a2c1bcae4042e9bc9797abc3392f45c45d5e818092f11a814ba8d66fd

set_option maxHeartbeats 0 in
private theorem block76 : ClosedState 218 (0x2000000000000000000200306000010000000000000000000000000, 0x8000000001fff445410000100000000000000000) :=
  check 7 7 10 0x98d3c9da624ecfa29f374569a0a7a7cec5354692cddfb5918651d6630c9d88d98a9c4b552689fe9e28d5f4b2624ee2a2549bb0e9a24aa57ea5a29b370e619d461cd2e076a312e73076b33f89711f1f8b32ba8cd6a92bd1abf

set_option maxHeartbeats 0 in
private theorem block77 : ClosedState 218 (0x2000000000000000000200106000010000000000000000000000000, 0x8000000201fff445410000100000000000000000) :=
  check 8 8 13 0x25ac30fd5a9ec7ea9a8b24a9e93d5aacc2d2a7c9e8e29aac9a42fe8e979981ed7e979b84dd534d24ebdd3c85a142a69f2d98b1c2d41ad1ea3c78a308d5a92f45a5dfa52c57a8c52ca7bccbd6629a2a29749cf251d0b1333acbd0b2d25e4bd4e17e7b25ac314f2fa7bf43ea5a4dcb2d2c7ea5b2f3aaa48893349d4d8a90b0b3618b3459fc3c92f549d65a9522a4155e147969eca5c569e4a52d97ad58f4908525eb39e84be9a8d29b2911a29d673d57846ccc578af2a2b5409532f14d518812d4a997d2c2fcb5a593d1518ad2e5eb31162cd464bd4f548b524aa99ba95fa115a5cbd3726e2fd372b34f98d749ba6652c54d3d862948a94ea997d358f17

set_option maxHeartbeats 0 in
private theorem block78 : ClosedState 218 (0x2000000000000000000200006000018000800000000000000000000, 0x8000000101fff445410000100000000000000000) :=
  check 7 8 11 0x54cdc8aa53471158ba8c9b825d6a7ba3c149c8458f7478291751abc4c58649e961868f519513f49dd2d059495999d3c4ba0a2d4549474d464a3a76fd14f51c5696ff21246486ce54a10d9cd251959847aa42a55b2715a9c93584a3662584ad3f4a8a12285fb2b0fda5c5e524e44e61a9721b199992b21b3922eaecc4b9856cc4479bc37b4e9e29f3186854a36571922e9c88ba34a3a8886aba9198d2e2b2f

set_option maxHeartbeats 0 in
private theorem block79 : ClosedState 218 (0x2000000000000000000200206000010000800000000000000000000, 0x8000000101fff44d410000100000000000000000) :=
  check 7 8 10 0x30c5ad3c1ed6b1f098b4e9e950b516ab34693b8a895a2c8cad5fe4e4a52a254cc4b2a544695a12a736993b4e56b15a78a7caca7ce55f4b14f3f9221ec42d5a6d13645a455e24f290815990d68c2d6b052965798b4edfe262b7d2d172724e53ba5a474f8a9352634f25c7ea7298cde3ea3

set_option maxHeartbeats 0 in
private theorem block80 : ClosedState 218 (0x2000000000000000000200006000010000800000000000000000000, 0x8000000301fff44d410000100000000000000000) :=
  check 8 9 13 0x36d3c4669f3115a22a953691f51847a470d3ee5ea91a22733d263151599cc7e1a63105a7886cf5058f91555c912a2b597cac9a846c369e4c49987536c34d197915234399224f49ecc6af2f958a7c545bcf48a88ad4423ea29797cac11b3d339512a2459668d1670b3f93d2351e4de5f175a84bd2251acc4692e11a7b59cac9e9235189ca7b6197c342cd1a28c51ace9691c5d5f09047d473b4be3225d5225da229b193447f835a5e5ea995851d2c14771a5a22a92962e49c88a944f52f8bc547f84bb465e6912f4baa43ee2aa324e2332f4babd160af9ec24ab1025a94697a5c518af24ea4a769797c645b98608d9d8675a9be9e06f5a9029797d2d66fd

set_option maxHeartbeats 0 in
private theorem block81 : ClosedState 218 (0x2000000000000000000202006000010000000000000000000000000, 0x8000000101fff445410800100000000000000000) :=
  check 8 9 11 0x1661e5362852f2f097d25664bafc47d2a19c9ba5d7f030d1558a5478ab2a52e25e06d3038a5d52123098b87b26e0625d161bc8b25ea79ed66af26e4155a2969123c3da23471253dcdd7e28ebf14759c155e4dc46897add244a9099ba933197b1cad92e56d6623c23552b3a794f57822d36b522eaf13652c7b1366f57acc45c8facd6a6b9e91526e2ce9f4b27a81ad4c718e212ad4b90329f155bb4d2a26ca5a9eb323e12e9b9b846cc69f03292ad92d2126fa38a54252524a4255b373db1c4292d53cf624ab38fabd7e28ec74a4a7845d3d5f3913611ec7a8ad447e0663a5c2043da456a53d4b29f4957ace0a7f

set_option maxHeartbeats 0 in
private theorem block82 : ClosedState 218 (0x2000000000000000000200006000010000000000000000000000000, 0x8000002101fff445410800100000000000000000) :=
  check 8 9 13 0x1294ec34d5b311473dafc9893329ea3ce5318691f0b33f6974f958fd26c40851cf53159a3459899aa57e4d8a32fb0e2f5b040ca55a52c81a051a4ec5fc24aca7b39b89472972915996ce6a24ec8f93ba7c0d1798c9457893c942fd8efb5297f5a9172964c64a0d6a5aa488a8e2eb328e45e6231e228f22e9e971a58b8d2d5a15135b1c53d6f175fe6d1a52c489a652cfda8d3c5fd1c51c9eca146fd11f3914b4b6535125231e2f3127a2cd7f1161d244468e45d116184ee6288afd1a2b2a5cc48ba5688ad56e4f4c793847ad45ad244a44a586ad08d36ade9e8fcc481a85a695

set_option maxHeartbeats 0 in
private theorem block83 : ClosedState 218 (0x2000000000000000200200006000008000000000000000000000000, 0x8000000001fff455400000000000000000000000) :=
  check 6 9 9 0x4a4bf2ba9aa57472b294d3c4a5479095b978528a54ea8c54aad7f5505fdfc5254b2f8584bac4548979795190a96032d0b1a884bac68e4a414aa951ac69efb2428e861a3ca355e9e2ad7f37

set_option maxHeartbeats 0 in
private theorem block84 : ClosedState 218 (0x2000000000000000010200006000008000000000000000000000000, 0x8200000001fff455400000000000000000000000) :=
  check 8 9 12 0x12d23b2720a5f8b685a9528996d265f0b12711a234de1251f2f25e11b2f6991d939756aa7059a357e45d2b97897ce482234a31525d569699397ddb428e2f2d369252d4b0d549dc8445eb69da9f2d29f398ea741f695415fe2164ecb44b4a3a488f95b4e5e54539146a9a7b0c275a62d60a5248bd453511a4d54f731525451b2ba58a92b74b24f0509cc74a7a5bfe9e13b4f14759a9f4b5faac389477d93b968a4cbe1625aa924a4952d54d3c42d1e4ad494b8ff55ad6a22964b6932f12da4d3e4eb1

set_option maxHeartbeats 0 in
private theorem block85 : ClosedState 218 (0x2000000000000000000200006000008000000000000000000000000, 0x8210000001fff455400000000000000000000000) :=
  check 8 8 12 0x44496d247da5b7b242968a4cb6d2a6d4455c9c9b905a48b198882d255b0ab58cc4a4a622c53123b5b9be3d3e2cc968f626a54459aa65b49528a92933555d1c2d45aa94a491dada7cf61094e9bc3a9ed57375f8b3414509053da7c12a8f166bf5490d16a4debb594d67214d4697f3116b2da4a949889f53531a4ac65f0b2224b5374452e829373fc445134f558850a9445568912fa6a6e4b51dada5d3e23a894bca3cb496896aad12475374b52ea925b27588a3cb4892a2978818bf428b544d265a4be730b12db4c9c8e91d4e6962a34d4766e4852596aa54b01

set_option maxHeartbeats 0 in
private theorem block86 : ClosedState 218 (0x2000000000000000000200006000000040000000000000000000000, 0x8000000001fff45d400000000000000000000000) :=
  check 8 9 13 0xee0aa726e948a78eadc1ae3e09397e3e47a35561215390546c7c8f90d53cbd4b2b12a0baa71469d5291111d486aea7c053d1398ea76469f05666e1fe16b7ada9a4f45393e972cc47d4628da67d8b33fc9ea3d568988bf41670b82880a248b92b829239388d4ba9d1e23482a2f0b203235b8b32462ce7aa71662ce17054f89b11e153334f9cc2054626cfe29c1cc9b9bc5c9394b8bc8d1e892967b149478fe959514fa5d63091363fd1647d463fe46065a3d65291fe0ba7f699ec8fa0a2749e94e40471968a39c9b54994a349094b29aa7948a7cb6031d29a8f91f14e3f88947d260a26e8f081a491f949fd7f0b5289725229494d34a7c8e4e8f29b1f096d266e06b4796c9b8967f528ff23e4628f494ba6c91a6e7f8a7859ed6303

set_option maxHeartbeats 0 in
private theorem block87 : ClosedState 218 (0x2000000000000000000200046000000000000000000000000000000, 0x8000000001fff45d440000000000000000000000) :=
  check 7 8 10 0x53a8c548a5a542667a6d538a7ccc3ee5e8fcd53b3113e548990959aaa53a11e8f9cd4e971462a453d338ea766228ea926e9f13e469354ca752ebf099223378f84cc7c4cd3ca985835c448e8ab4aaa4698ab8089d89f9bc463ea344adc2f8accbe0253d01a5854c053513b113498091f9aa665ab3

set_option maxHeartbeats 0 in
private theorem block88 : ClosedState 218 (0x2000000000000000000200006000200080000000000000000000000, 0x8000000041fff45d440000000000000000000000) :=
  check 7 8 10 0x9f13e9c8a7d25227f10b4889924642a704acde3e24509a789f27b0d42451a42545219bc7d4f31212246423594f2314a2029924509828a92126d13e55a4448835c2c6596881849fd2a1034f27c11aa98fc35462b6c327aff15251a7e4289

set_option maxHeartbeats 0 in
private theorem block89 : ClosedState 218 (0x2000000000000000000200006000200000000000000000000000000, 0x8000000041fff45d4c0000000000000000000000) :=
  check 8 8 12 0xda9513e4cc8411f4aa5cda254f28929e2653112e2b73944cd53e95a742542664237a752e13ea312a7544aa453c3fc7e561fd3e2064f8754ac241b51aa9a689aa6f7f121416571f090ddd7b95cbd2e22242eb627295275219bc7c948469bd524a5134f1358493d86cbe62a7051a2451ce50a146895493914b97a061fcaa9f5fe1327f13e892ec849785f4fa8d3aa50f65487b0df035293e1371d2524ca5c48d32a327e0227d0d217032072113e27c8d08f99a95524cc80cb4518974fc85331d24224b214ccd44b92381ca53abf

set_option maxHeartbeats 0 in
private theorem block90 : ClosedState 218 (0x2000000000000000000200006000000000000000000000000000000, 0x8000000041fff65d440000000000000000000000) :=
  check 6 9 9 0xa34686194d2434758c7d2f2d0ff59c8c918a6c069e0b347e9f2514f85d2662274295474f9d90b0fe4b55758d366ebf

set_option maxHeartbeats 0 in
private theorem block91 : ClosedState 218 (0x2000000000000000000201002000040008040000000000000000000, 0x8000000005fff400000000000000000000000000) :=
  check 8 9 11 0x10253d47919bcb3101918c5a7856c950d21a95a02aba39ec89a6a0c5add1c316832f2b6aa8b964cd61a0bfaa84b8bd3d86e97470bd3d8bd82b3e5757202247479296653d478185065e2ac3bafe8f1314bb28cf93c966a1028d24664902214c2578b8bf18aab16ec986a8c4b90b5f92b216bfa588593db2a6b5ba08679672582901918505370d1474dcae5e27b558bc8467892d1e463b8bf5054f958adc55238b840cad413ec51e0292c8c95a5d5627c27d0d9194f7da244fb3d4733

set_option maxHeartbeats 0 in
private theorem block92 : ClosedState 218 (0x2000000000000000000201002000040000140000000000000000000, 0x8000000005fff400008000000000000000000000) :=
  check 8 7 11 0x9b1feab05566acf95c745986f4d89b10b4dc7425556c5339351132b4b9244b837ab42ea2a46af5164749a93518a878a83bc7566bf11aa3bfd56c72061828d2069b2b88bc54ff5587fa0492b45621ec1c5026709ed3d2792c0d9ea313d4b8f65e8494ce26cee8112e7b6787b22ca30812f57e4dd9e9b2b826e7b0115ba8cad378ec848a9374864a28f2b247259a891c9492a5ea3c842aacfa389523afba7caeca2c50b5944a51d5fa6f2b4d6af33

set_option maxHeartbeats 0 in
private theorem block93 : ClosedState 218 (0x2000000000000000000201002000040000040000000000000000000, 0x8000000005fff400008100000000000000000000) :=
  check 8 8 13 0x1132664da168ed55053441a28d62cd44d84fc74995f862a65570d0995548d0aacd6b71d5f8954d59223acf82cac67a7a86a024ad0519e86cd44f4999599c922349511e2248f469ec4688985a2d8e2dc4d44c2fe9633e6f2524a2e59f3514792c16421cd151dc5ba544795655e6e12a47adc54a02777da2c8b8cfa3ade19325b287dcbd4f1dc5048d44c5c9e4aeae09e2a4eefb4588b13767cad2e9b99af42d8d60cf2da04ee4749b91dabaf53613e67a046288133a654626c26e9f250679091633ca7a6e5751e2c2e6628687b28e4a996484fc04c90f62fd364908f3db1c6294f9289f8099233c80a4a9b9ac67a3d7ea346860b14bf4dc9390b9bc960b03

set_option maxHeartbeats 0 in
private theorem block94 : ClosedState 218 (0x2000000000000000000201002000040000100100000000000000000, 0x8000000005fff400000040000000000000000000) :=
  check 8 7 13 0x504a0a0441493a06569f26a22d0a08f959029b82b3c7d9238e8cf82ac48297a34cbd1a6b19e9052a4a3cd59e22abd1155eaa51798867a5c58b1df75b06924e42a7e3a11ab3588b322c24a7c9ea3c535fe31d1e35272205fab55e91d11a579593685191ad3159919a69ba4ac40e7334d9162469b478b326c48d368f5aaf62e204852d4a3a631529616b6f29b0ba0c76064749ea7cb12147da6642ad643010459a58a5e91d28c409055ea2d9e2044dc74959664fc156217a63cd4476aa42c85a6e0ab117a8e94982840ab4518b545a666acf268a4c74a4ac45e8fd8ead603370bd454cf378b14548ad0467c15022c416abd7dd9431673051275ea6e49d6741a38af0afa3a2c4f89f5890567ace5622c9897eb328293a7c4dd3ec50b55989bacd46cf9a8a94d64313

set_option maxHeartbeats 0 in
private theorem block95 : ClosedState 218 (0x2000000000000000000201202000040000000100000000000000000, 0x8000000005fff400000140000000000000000000) :=
  check 7 8 12 0x9f33ca794f8ac044a88d16d3e1326b131a7b3d4610135a174f217374dafc4ae8e216b70de9b27eae099aa857d1ecb3d4d642d31414d68e2c66e17e2c747a7a5253e4f4119e49ec233d0b3d27b378082dcb1a5c5447535a5b3e56b50b3a389f67857d1e2b05

set_option maxHeartbeats 0 in
private theorem block96 : ClosedState 218 (0x2000000000000000000201002000040000000140000000000000000, 0x8000000205fff400000140000000000000000000) :=
  check 7 8 12 0x5c96a26c972d61a599d43c96a146bf2d4d2b720228d7e9f0b35ca170520a5c8d3474b2bf48685b9a749998b3525277ed043d845bf52e08f25d6c8ec8d36b58093d2dd4104f936b7283355fcc616bd047b44b35183454627b5b3193d299171fe29c04eed34f880a8d0b2564acda4ad0d1b66643546d34bac48590b5f8de27d0b4b85724218a7b5fc4c339a685a54a242c2e4b745a17212c56a42e0a99

set_option maxHeartbeats 0 in
private theorem block97 : ClosedState 218 (0x2000000000000000000201002000040008000100000000000000000, 0x8000000205fff400000140040000000000000000) :=
  check 8 8 12 0x2c65f5b25c678f659d2c4cafc588b19785b4f8b1163338ab4c25d729488ad24698cf4b97eb9a3c14267494f56226ca5a2d9e52e4e2d48aae49512b4d14d9ca66c70a4c759f2ba7bec16a9b14f99b4cb35e8b527d8a56c5c88197d3c4f87997a6b236791709b34cb64c9d448d3663ad44b89769ae46289b2a479a792e28315267396988ba056a7158c34166b5678fb33e5e16222edf4b0f64cafc28d6705a3c4c4a8574f91627c2565f41a687b27c5aac58e093d057ab528e4be3b2359897ad426cd3479337ed04a09fab3071a89335bc744d89f6987738ac61a3ec389fab509ead69618eb1aad1e42173a0a8c1465894f4fd34ea48d2a4ce2ad32fc4e5234d91e48d6e2e6572469b58ad62f01

set_option maxHeartbeats 0 in
private theorem block98 : ClosedState 218 (0x2000000000000000000201002000040000000100000000000000000, 0x8000000205fff400008140040000000000000000) :=
  check 8 9 13 0x5ba54468a34c93138b144fa020ffa092e62a7d62d31461328b17ea35b8939a69712e54a3454b1562fb24289871628cf11a27cf27d58c142dd5251cb74d94912f0d9189089f60cf497c35a63f47e9828d42e6a234a0a9b3322c4596221b2359a5c2b741267016988d2b7171730d91a7c25d3117e2fc9f99d268209f5fd5c5b91611a9f69ccc6988d5b9d6029b8a90122a23b37456028b081809370e7011413187ec063a8f45a5c5890b1234f51eb12692f2831d2833d12fa089ecbd676108aa365e2830d2471747ce49b91a59bf6029b1368588b6788b8688b89a656a42c5988aa2d3e42d32b9828acbf427da65b8b31a7177ed048d11a8e826eb71d7e96e26cf6b507b4f8b32d48d1a67b116b78084fccc99a35831528222e9a9089f0f2bf98c2d2abd

set_option maxHeartbeats 0 in
private theorem block99 : ClosedState 218 (0x2000000000000000000201002000040010000800000000000000000, 0x8000000005fff400000040100000000000000000) :=
  check 7 9 9 0x1022062ea117a28546ab051e464c547a5c0d46cf099206889243eede9b39903202bd57857b144cd1d8e7b16a4ae2a2d52f2664165e7712f5acad363449bc3426f2b5a99c454b54de1aa9a888acac80b1c5268e2934763a8e4e97

set_option maxHeartbeats 0 in
private theorem block100 : ClosedState 218 (0x2000000000000000000201002000040018000000000000000000000, 0x8000000005fff400000040900000000000000000) :=
  check 8 8 13 0x2ead4ab2845a9a67b18234cf6772069e87d3d8ee2ac406166789994e467d4f892c0c7db3c45e9f2350a1445d03328c116b1740c3062e52e073d152284aaa0671369832b3992b24651c0ca794792a56c73d8c10c7559ecee8d24641455c344ce47253e8fb24b2350a6440539408c1a0a0a1d52517a4f94699c55a64852521a20b4f958718bc5556266772672b095b3e9f2f7d881933102a38ba3b0129ea394f999152927997c3486833e9333a7c96469b21a4f6424cc82a426795869cad4240438c344860286cbd3697

set_option maxHeartbeats 0 in
private theorem block101 : ClosedState 218 (0x2000000000000000000201002000040010080000000000000000000, 0x8000000005fff400008040900000000000000000) :=
  check 8 9 13 0x12795d5cc710e31493c8c1ee6e55486b4646a33e93748d36b504acd139b14f61744c66e15d11919cd36a125668899548814461648c809b4809ed362027b222876383ea2f11226852263baa52751aac4141d9ed024343d905888ec9990bab94d0a4ccd1266569b48090f1516a495158584f1235ea222f21b57ad9ecfa2028110e42944455024450a319b480a2a495154c6160b5abd244f56b21ad9ed422ab0116ea58f731157ad8c529232d5666c13b87748d1116f9b8875be5e570c1888a7b04ef334db4c26e80cf54256cee4861627b01067cf603490acd5d9f2b9395297

set_option maxHeartbeats 0 in
private theorem block102 : ClosedState 218 (0x2000000000000000000201002000040010000000000000000000000, 0x8000000005fff4000080c0900000000000000000) :=
  check 8 8 12 0x770b993cad0d07724e6750acc868852849ea3566131a7d2c2974f98c8e06a320a0bd86a57337d850a1c86a5e4624686a8e9e10ea120b2b9ba6c95880af58e4344868f2b698771a70d15a688fa414ef4918e3b9133da628a99ea151844cee31d0ea114221c8546a8c9190b4390b1fa5d663147dc144c5a2216975999ea12468a8cf82882a0523cb8b568af5372f10e147490c5a4aa4ee29254ce48accd8e2cc59a8455a2e59a3497141508a1a4c545192e2cd6f3d808ab15650acc339529795855acc1a747a4d5428e8efb266a7c8e4aff

set_option maxHeartbeats 0 in
private theorem block103 : ClosedState 218 (0x2000000000000000000201002000044000010000000000000000000, 0x8000000005fff400010040100000000000000000) :=
  check 7 7 10 0x698ad9ba7c69cbc1433751afc4f69e2b7359bc444fa061354fa8c22d42b5a5817f1151a7c889428b9b8a916e8b7db3c5b8d3116a17e89b1529f1f6731f68b9989f1443e90d3dafc5fa068d13781a8546c117e4362e5485f9435707350a3d3e51c9ba22b508d9894f928bf389479ba8e0621ca391d889ed8f23

set_option maxHeartbeats 0 in
private theorem block104 : ClosedState 218 (0x2000000000000000000201002000044000000400000000000000000, 0x8000000005fff400010050100000000000000000) :=
  check 7 7 12 0x9884c66a48e226d8baac24711369169f17e2fd118a8a31166d8b843c5c438ef351163b9b58e1cc8526e1dc9b9cd7e4adfe48e0a41523889b53e22c458bf51c0d9ea122e88925103929b56e4d53e0db2910a23cf73598b44459315184ce2e4dc7d22e06a31378188526f03398829dc929b5b8ada473541432835adce6579a6415175715b5262e4749bd065655e6b330411111d9cd2a17f352030335a8d3ec1

set_option maxHeartbeats 0 in
private theorem block105 : ClosedState 218 (0x2000000000000000000201002000044000000000000000000000000, 0x8000000005fff400010050500000000000000000) :=
  check 8 8 11 0xa10ff22c8f5088f31e46ab0f633d1e0733da852a266bf42a7c60adc42d0e5045fcd52311623aa947c555656c3050b3144d23292306822163a56e6b374f83ed235593744d3ea90a4a7e82c12063ed235595b0fd4399f3707b9bc4d3ea134c449791d4d843aa56a2d56e13588aa44288586c8c888875488525582d34f8a0c442b7359ba7c9a88f254c70859ba7e3b23559d44789f608871568f055cae229f5c88f10e91aac31cda56ce625673438cf21611f2b4dd9e5d45a7d4305

set_option maxHeartbeats 0 in
private theorem block106 : ClosedState 218 (0x2000000000000000000203002000040000000000400000000000000, 0x8000000005fff404010040100000000000000000) :=
  check 6 7 8 0x1172bb292ab2105babe5253e662babd9bc749489f16a60abe2e0c1a5abcc0aab479089f19eb581cf44dca7a6f114f899b3c25d664dcbd9331

set_option maxHeartbeats 0 in
private theorem block107 : ClosedState 218 (0x20000000000000000002010020000c0000000000400000000000000, 0x8000002005fff404010040100000000000000000) :=
  check 7 7 11 0x23a1f6af47536098c8592a359844532b54153e14b5ad253181ab42d53e4dc4ba6d7a26e8b8e8971e43891eb54c82cb55a3a6f2125f314d5930d0b526d5226ea98e93d2bc518a94dc850364c0425eaf2d4289828d5482bd924696a8b4c84d6dab52564ac8d9ac153eb9

set_option maxHeartbeats 0 in
private theorem block108 : ClosedState 218 (0x2000000000000000000201002000040000000000400000000000000, 0x8000002005fff484010040100000000000000000) :=
  check 8 8 12 0x2cca7cf5372af331825aca4459a2292ff246af609668d13d2163a484254b70da8da6c5c49d2ea957aac40d725048529e4f491cbeb648c90d5e66af0b3938d39ec0e3a9f1361559e94f1664dcf4469375bb9c5c25eae12ea9b08fd97a662dcb99ec3430454acd162cd2e4dc855e26ca789ba3abe06c919216634e9b893f452667854a88525efd0ba4850ab90fd13e5d4baa47ea92988d3242fb9eb06ca34cabb2447bec609664ccb34b891a34b94f9044f864a2d522a499c5d1a5321a50517999529b8a90d1673d09740c749094186a2a25d172167ac90974daa56abd

set_option maxHeartbeats 0 in
private theorem block109 : ClosedState 218 (0x20000000000000008002010020000c0000000000000000000000000, 0x8000000005fff404010040100400000000000000) :=
  check 7 8 11 0x5ec0482a0490c44508b9a88b6c4e7b35088ab6167303ea22a95fa0a9b02a55b3588a8c2855155e6a55cbd93935475372b0a98889395c4da1d42b3182265724c6ae4f551266544c1869f4648c99aa0ab924210d3eaa56b015e8476568293d9aae62223482af417a9f4dc8499a7a4bd25a891d93caca889f9e95195cd5428b

set_option maxHeartbeats 0 in
private theorem block110 : ClosedState 218 (0x20000000000000000022010020000c0000000000000000000000000, 0x8800000005fff404010040100400000000000000) :=
  check 6 7 9 0x263212637b15f0d1579a8a7a36630315a1d881aa69e4064e9f1014684d55e2bd5255c80abd7b2fbd892a1b331314057a11b0157cbd3e9b2925263a51e4a1929b4d61a0679acbc92d8662b3

set_option maxHeartbeats 0 in
private theorem block111 : ClosedState 218 (0x20000000000000000002010220000c0000000000000000000000000, 0x8802000005fff404010040100400000000000000) :=
  check 7 8 10 0x29eaf13d4ac4866b2f4b895a9e8d57af44051a2a452656afa784ad5f4f5ce5e9b14d2aaa4dbe661219edbe9653531057d25420995bc75732b1361e44cad56f0da789ed244f4bed248089b86dcd5f4f1728089a1532157d2e5e12f2b11b3526b4b0b94965626e6aa9155a4c368e8b

set_option maxHeartbeats 0 in
private theorem block112 : ClosedState 218 (0x20000000000000000002010020000c0000000000000000000000000, 0x8802000025fff404010040100400000000000000) :=
  check 8 8 11 0x4bae451acc86a6653ee628f0126a93cad2eaf28eab95725e5626a34d1e42a10a6d3e624ae6b030a35992b26303a790d08d5493559d968ebf135938b32fe8e4bca38a8d265f35898abd244be6a4dafc55e9251c4fd5e6a55e4e9795c144967a9882de7b1d0b58ea632fa489e8fd3daf4add94b2c9c5693e0579ed46b3a3c4c2cc50a8e5e326af319a882a7ca3acc1fab597a7a4f64b8b03da8d6713908af13f6115ead11a93ae449ec22bea27125e135a3a5c94acd522cc4f905476e64ba2e4ea1125459475bc84828a3ae64e2f49f13eb313da489f2d5728b9ad5e574b

set_option maxHeartbeats 0 in
private theorem block113 : ClosedState 218 (0x2000000000000000000201002000040000000000000000000000000, 0x8000000005fff484010040100400000000000000) :=
  check 7 9 11 0x49c60a343051a17eb3166c9aba144d89b11aa35f854a04b52962ce828d4fc0c55854b4c8b4d9151a2851256891719d5654a3416a7ba3a5d7e11755a3459a5454899d251a977f8c90d14b88d8baac48d1a45d9222d029b0774b88191755a351d36aa51e2d42a52e4556a7d0919ed2e5aa54598734791560a353ebd

set_option maxHeartbeats 0 in
private theorem block114 : ClosedState 218 (0x2000000000000000001a00402000040000000000000000000000000, 0x8000001005fff400000000000000000000000000) :=
  check 8 9 12 0x14127ca6a6c9ba164bcaaac53b94885b445761a58602c91a234e03295aa4a6d13e14a9f5a8b91365e8d31464916eb94fb444d97a56d6f41448b92dd256795713f5b0a3cb537b1a769b2aeada6eb758d24678a12e53e4ed2b598c925301202a119eb9ae860d1c608a4dbe9b3ba082ad0aa52cc59cee4aaf09b1a65fa8da226c6893e2d4bf3aa8e821a26b1c4358c6b9068ae4d24f962a313a42d62ab4b8b90bf5c9422049f1d51227da2a3146269629b608ad156d114640a2492a754a99

set_option maxHeartbeats 0 in
private theorem block115 : ClosedState 218 (0x2000000000000000001200402000040000000000000000000000000, 0x8000801005fff400000000000000000000000000) :=
  check 8 9 11 0x16f5b0b74588b95a4acf2b62af495bc04a596d2ceaa57539506b62d59e5255b7d84da84a4b3e561124593ed11496899e252d185a6e032f16e2ad551375b8584bc4dac6925244a57f5dadad4529293687fac692d18086d0a52cd5e29a2aeeeaf80a745355eb10fda58fdb2962cf92867d66574725e2253e16fa4a7d6e089519fab50db250b9225fa202892e56e5255717a9f475368b6789f24acf1664fadd6337

set_option maxHeartbeats 0 in
private theorem block116 : ClosedState 218 (0x2000000000000000010200402000040000000000000000000000000, 0x8001001005fff400000000000000000000000000) :=
  check 8 8 12 0x59a342469e9b14f96aac7f88f91966b10a30a143aad8a85b1c34e5a1feb1112b73b847ac6462dd66244a3c8d8f490a55192e25cb1aba9aa8eb61014bddc112d3a490b9ad6f1e2d451e026d1fa1728d5a8fdadd242d6b735598a0d5cbb9361bd6626da74781c7c628c5ad8b318e59d6da205fd1e2ac5063a8d8a5bb443fda28894b5bace922cd272b62d56647da28d9ac4ca59031635b28e0c5a3d769f2363853cb1a4d6ca797f53ec62c503a8c8da22bcbf1fb4f276d12770319e2475158d24122b96793b3559c9452c69d668e26ccf23abfab82ad4252bf4588b1179a4d3e2ac5638628a4cbcc70bfb5d5ef35b0c162862d6c62b06f35d688b5116a7adca794fa594152d12fd4d5672b

set_option maxHeartbeats 0 in
private theorem block117 : ClosedState 218 (0x2000000000000001000200402000040000000000000000000000000, 0x8011001005fff400000000000000000000000000) :=
  check 8 7 13 0x24a48e032709f80c2c2c65a28e46c525e92833ed74f809251a627cb14d8b111b4f4bc8b44c056a163251376789b2256b0120292add6608abde9e2aca3a5ea53bb158f4918a0c5b09494b8c589abc4b8972f6fb58b3e8e1834104ba2ca36793e8908b67a6e6e5543b93e2d5375b2ab3b15e3ec9131cf25ab14adb4e5e28c519dc51a7c628b74492d5dd62a516a518895eb3c33eee19eaf858cf42c67a76c219f2d19eaf58b248099e33c9bcb56233c2d54a59ac56e156a562c4415e9b8084d93f0113ec5132b1488af20264a2c9951b069f0d24e51c4dc961619f133ee5e51d5b88828d335b18a4cc4d83352f65ae4e1725ed9f4f8a935304c77b862d3c7bb2427cc762a642e69e4d59e13f4f62ad6b72b

set_option maxHeartbeats 0 in
private theorem block118 : ClosedState 218 (0x2000000000000000000210402000040000010000000000000000000, 0x9011001005fff400000000000000000000000000) :=
  check 6 7 9 0x46b4460a7c27eb6304714dc3431cf643443546accb4a8851d06b7356085968f0d0a59bd2646c509f96853e6f499184bc3582b1

set_option maxHeartbeats 0 in
private theorem block119 : ClosedState 218 (0x2000000000000000000210402000040000000000000000000000000, 0x9011001005fff400000010000000000000000000) :=
  check 8 9 12 0x93acd0d23ef724e8689f7b9d49bab68aac486b1440451ac67649d8e26f270913eac456cadcdd3ec595d344f8ab09bde69a56e829f62cd42a33720240495b166e9fa68d121aaf15b95845a961ac5969011822ccc13aabc95b16835910d968809b66e4b537bb896cad353dc9ac3486c04f62035d16b0d58b2412ea33f42c49f4dc546896a3444fad4d625d62b30af2da2f75d57c068f239d9413450d22a4553e2b6d152b144fb3e6a1416296d58d1c5b87dadd621cc4f962590fb48ae58b4f0aba78b3a38b767d748f8c3c555b1362fd8acf4f95b33c47da34d19e156b5d3e2a7d58d5e562cc6891fabb14598c54fb3c58f0a18a58c8c4d97a5999345b3e9e17acf7dd466f49

set_option maxHeartbeats 0 in
private theorem block120 : ClosedState 218 (0x2000000000000010000200402000040000000000000000000000000, 0x9011011005fff400000000000000000000000000) :=
  check 8 9 12 0x5ac7459c7c2e6924c899a891f23f49264eaf7079558814acb70459dd6e1428f9cd469960b140f6ff1a72d5352e0f28d25c51e92a359ac47ba1618aa3062e16f2bf26b59a8832a3ea32568fd665a44d1d0b7204a7cb63f49598f747ca8ac48592b1464b6af498fade9a217354ac5990b28c28d3ec59ad445b8e28e88f91f39a8d3216f0d4aeb23dc89c7c8f28e1bc5ed663e14fa3dee5673a4cb6b6891274b851cec57c9d664deb25648ea245c9378e89da7d5eb3869151621fe97489159db4c47d664558a455a67925a1a22db475e93f2d6984fdbd3728e4f966468a31dc8b3991f2d5ba269301

set_option maxHeartbeats 0 in
private theorem block121 : ClosedState 218 (0x2000000000000000000200502000040000000000000000000000000, 0x19011011005fff400000000000000000000000000) :=
  check 8 8 15 0x4ec29b6f9dc7447c5b93f3b92d646297a3144fc2e3a49e5ac7045adcbd9b8b99d89f18ea8af4368af4e858d1e473b928698d314fbcd1eea045a6ef34752c69d3d5ec996c34688b32f444a1561a889184fc8d137504dad562c0b161a21a8b1a6d1115a794f68dec51e46624a3ace2ab59d8a14342459e59845d5f02b708591d466e0abd3d372f29e9793f5b15ba7c8c53e5e2c68e2bd6b22a8bab92f136b11629f25ec908f1ee8f8719799d362152e45a256abd1424889b5aacc5b89fb884f92f57588ab9ac55962d309f9186b116ab52b14d223a4752e4faf469adab11165b8519dd6273162474b122d6a8f44b44508919a53e51d150e28a879a69ed622448b07b47956d152b1e5b49

set_option maxHeartbeats 0 in
private theorem block122 : ClosedState 218 (0x2000000000000000000200402000040000000000000000000000000, 0x19011011105fff400000000000000000000000000) :=
  check 8 9 13 0x2cc51c4c518b18b37fd6ea28d17a2cd2e1725b51a7c4c93e39cb428c4f88d27e5a898f92b51c3ba7c12f3da7d222fc5b23c8d5181ed7e914ca94958b1c7c4fc4c8f89f89dd66a2dc4c93e47cbe5a89ad8a3cb4a3c9646c52b609f69cee4a2565353e97d6c1a6b7a6c7c1564bc7ec62dc8f2d42a27b47b1e9f4796ac45358a2c4b35663e2b35b0b5468914f92e4bca69630ee9144a7d671f9a89924648d8a9f29691ac64af7

set_option maxHeartbeats 0 in
private theorem block123 : ClosedState 218 (0x2000000000000001000204002000140000000000000000000000000, 0x8000001405fff400000000000000000000000000) :=
  check 8 8 14 0x28e9716aaaa3e5665b3d0b596c4447c4b94a895a91f29e8fa75562245e93e9729e8faaeeeb326ea3863d54c52d65e42c69956c5528c512e99a08ab28e3dcc597a966a2ac4d899a15354f90b52b4c9b9374f84ecd499b4e5e975e9370a53166e9f16a18b372ad3f4f888ab17a89156315a628cd344889036d66aab14b8b63f5b132044a8d029f26abd25a4b58aa5699117db04898c59b8c52b69e8c588d3e5b31

set_option maxHeartbeats 0 in
private theorem block124 : ClosedState 218 (0x2000000000000000000204002000140000010000000000000000000, 0x9000001405fff400000000000000000000000000) :=
  check 6 9 10 0x1bd25216295ee7b0449ac929dc918859893751e227b628851dd3aa326a26d6212351afc29e7b51c458afb16229f2513a42d16a53b94108f54b143dac6228faac7b951388f77e827cee9d2c55297

set_option maxHeartbeats 0 in
private theorem block125 : ClosedState 218 (0x2000000000000000000204002000140001000000000000000000000, 0x9000001405fff400000010000000000000000000) :=
  check 6 7 9 0x8b23c48cd29f40c4b9163151e5b8c1202974fc445985ac7c9b0ee9f449231c47523eb54b881ad4968715aa5d1eb12064965a23cda23caa9dc5fc0e3a9a818ab1969c447a2e22a5

set_option maxHeartbeats 0 in
private theorem block126 : ClosedState 218 (0x2000000000000000000204002000140000000000000000000000000, 0x9000001405fff400001010000000000000000000) :=
  check 8 9 14 0x15b146b525a28e62c514652cd4a0a6e81c7480a160ef212d4da6288b16e22c915592f0108b5592f775991f2d52d04fc2d6ab314a3f57a4b46d7b836c7d6297ad8bd14a214913aadc23d6eb11115a8b1151ada7d0a0c7a7d451e29522c59187ed548e91dae88092d47e4aab17a4fad6eeb313e4756e4052d2ff2558840cc747ac58b23047ac58a2f463ac64b313c8a526228c97b4c9796ac497869a14ba529418f8853ec5297a5063eb526d6c4846d13ec54287baf5fb370fb4d8fb28d6e2d4a325d6214b0b14a28d6a4bc7e427104dcd34d93e0e2b55995c2d4e31d5e86990a90d55755890352c0513592b27d8599413f52ebd2422c49f09da3c9f91cce8211e27d6f232ce3a75aa9310b791d542c63b419283aa3d1f10b88a7d6a2ad310a325d3e89099aa3415ea766ab9

set_option maxHeartbeats 0 in
private theorem block127 : ClosedState 218 (0x2000000000000010000204042000040000000000000000000000000, 0x8000001405fff500000000000000000000000000) :=
  check 8 8 12 0xaf1ee27c57c2d2e2bd0b0bf7b8abafd8b314cc44b28d22bc4fa5d5222b491f64f95b57931163aa96b57a4a245f8fb09b23cb6adad5125551523d2ea95ec04578af15f657b84dc04f713d579018990135a5c809212f4999ef7757a26b62fd4f2765fccc5a8af5493b99825d5f5b859d4a489716a8f57bdc5e897578ada6d03157c0abe6a10145abd3b99a262ac917a12e57a04bf1630df5b57c5d922f499057c5eb656e6ac98584aa642bd66c97b85fa44a90a35fa658ac1

set_option maxHeartbeats 0 in
private theorem block128 : ClosedState 218 (0x2000000000000000000204042000040000000000000000000000000, 0x18000001405fff500000000000000000000000000) :=
  check 8 9 13 0x2a677652ae22cacd551f5acbc45845cbc97d555f3d11f4da6652cb315e9bb3e77252925a8b525e57bed1223f2f27697d9452e7699c9457cf592a504289fa5cec2ceb337928aacdc4cd921529f5acec2defbac84bbeeca26ca7d2cfbadcbe92bd1f62249ba1644aa56a55451eaa4de6633df76525e4beb64963e3ec4957f3767d657a09eacacf9bcec33eee47ccfb2965566aaa5d1c22d5567845b3df6556672f64c842c735a38316cb33a78b50995ad4459467ad572254216cb910e622d5b858aca5eeeb54c9572cc529676564cf462858cf6b54fd2419f63b284cad6a2596b7359bc44a792f5ea6a40453d9f2f7d90112567af422c55a658b114d66f31

set_option maxHeartbeats 0 in
private theorem block129 : ClosedState 218 (0x2000000000000000000604002000040000000000000000000000000, 0x8000001445fff500000000000000000000000000) :=
  check 8 8 11 0x13d5048889b5ac2c4a8c5528529a6aa53ca7dec69c5c2dd1e307234da42b558d245792e28c9758917558bd4dcaa881276a34f858812b2b516a50463c8d1f51156776293b11757133a793b9b88babd5498967415bae42235d52e62296a2304bc933a8c94a4aa2a50c5a488b5bdf4f255ca8ced2f1215ecdeaa4ed2f17a55666576778726e23d4ab75a8f75445b95e496a2b3a0aa4998a0acc99a829b5f94117b4f099af69f511334586551addf6485511624dd9e5454b0b12a48ce62bd035193745add6a89

set_option maxHeartbeats 0 in
private theorem block130 : ClosedState 218 (0x2000000000000000000204002000040000400000000000000000000, 0x8000401445fff500000000000000000000000000) :=
  check 7 9 10 0x224b511622d5ea4831e9e97854cb68efb58d94a48589f7392a56a0c5a78b6ac68efb162b50b151df63ed5e2ef4f28e5de9f6d13eabd4666a996c44329173c96a18a44536fb06d4dad5620f25aadc458bf85abd13590ea4b86526d1e1bc3791e69458972244ba4a7b1363d89b60a2e16c9

set_option maxHeartbeats 0 in
private theorem block131 : ClosedState 218 (0x2000000000000000000214002000040000000000000000000000000, 0x8000401445fff500000400000000000000000000) :=
  check 8 9 11 0x9717254a8c4f972911934f1923c97226c96a6e9754bec13ea35488f48a2c19e9716e25da6b13c85b8fb48d1e5a1f6b724434c91a0d244b855962afa0ae6ca8509f5ba165254109128cfa29f3145adca08a7cc5170bb2a5428eb19c8cf548af060a6d524ce2e9f6994919ea95f845cdc5cd3ca785055f1747c8d56c511f4d8a94f94f0c5ac8c52a6a20f65ece5173714f4f90b6495713e8b54cb59e17ea923eab93915f41acc2d6633c62abca3cec58aa24f573591524b58a152b7a8d3e46b5

set_option maxHeartbeats 0 in
private theorem block132 : ClosedState 218 (0x2000000000000000000204002000050000000000000000000000000, 0x8000411445fff500000400000000000000000000) :=
  check 8 10 13 0x25ca78a7ad6932f25e2f32da39259dd942268f5f851a6c57a2d6617f7f28d2f4116622c26e692bd16a324b21b2892c84a9146b3588fb28c9ba7a22cb15195b15f23abe6459aa68223c1173ba3d94092abe467da053647ac451d7e254be28c8b598a308b5a9e51341bdadc28d1e578978f8af15e8fa6e06266af8bb4c448bf2ad2a206730c18b93b59abd364c44d9672f14f29e6f548bd4db3c59936af4592f0af3796ab32824ccbd9ba2d2f0b

set_option maxHeartbeats 0 in
private theorem block133 : ClosedState 218 (0x2000000000000000000204002000040010000000000000000000000, 0x8000411445fff510000400000000000000000000) :=
  check 8 10 14 0x4fc8da74911513d4fc8da615f4f23f3b0b9a788a966a9a3aae4a08f63d3c12d54a3d4623d8f4714628ea94b97b3bcbdf76518a3ecd35b94f29f31399722af3b09f25da77f12e8184391e5b2acd33ea8c4b93357bed520fb5b8d32dd6a0ee7962d24918b3112d33e94716e897d8b0a3c5b8b7ad89f91a8d6aa9968c51a662a627915e47d6a59aa434e7ab9ae8af1f631d6a8924ab316653ef61022bcfa2bdf74fbe91f29ed3276b7aac56734109f26ca093b1474f8a94f919f45bcbd4f94b57c5da618f2311f59a2b411418f859c7d3631e9f2511e31e9251c9ec8d5f1755955067d3e62979dc11e914daf44f6b613739a789b97abdf6122c54f425d1e1ed22484e29b13619f3b4785edac5ba3cb3391232dd1e4da16791465b8978585791ebd4da256b59

set_option maxHeartbeats 0 in
private theorem block134 : ClosedState 218 (0x2000000000000000000204002000040000000000000000000000000, 0x8000411445fff510010400000000000000000000) :=
  check 8 9 12 0x14708991a7c16e9592ae442890a564a2fc9131c48cc196d453126e97bec67c95524be93651155b845d5ed313739add1234c4b8af92d45722449f16a8b13a8f1f648d6a48ea20c75a95c69a7e2a8922a2c7152ea5d522e457accad8af5ce2e734107da46b52c8a0afca094148cc2b50e23ee821ed6b51448a4c8ca0a5c47d5eb91371ed364b8a7a2f5523d5e505174fa25a64549d15eb913e4789f3e84d9cd7e2bdf65aa256f59

set_option maxHeartbeats 0 in
private theorem block135 : ClosedState 218 (0x20000000000000000002000620000c0000000000000000000000000, 0x8000005405fff400000000000000000000000000) :=
  check 6 8 8 0x5b94d46cc5472225963b3704daa4a598cbc0b75cd963a2bc9b0ee8b97c8452c2f5733197898af4b1c466f35

set_option maxHeartbeats 0 in
private theorem block136 : ClosedState 218 (0x2000000000000000000200062000040000000000000000000000000, 0x8000005405fff480000000000000000000000000) :=
  check 8 9 14 0x51c5edbd4299d2456e7b350a4a82bda7cc42953651c9b8d1a3b1c52c5efe267475f898b1c88c5c31d465484d96aa95e96e23b17262c752d269e29f1126e98b1ca7a5e1531d5057a23e2317054a6e5e0c9a6cbd5f2124e8b84c57a9b346fe51d7e1832757847b24578c7649ec5195eb2b048e8c73da969e136a9182af08b60b24a597d24ea504a908197abc26d378e92fa0af49b88113656d5f59136c92965f2122a22d52283314cc40ad54212a40cbc97ccd5e50422b418ba34a7a6f1d5b89b12f4d8b54550317121a6850d1d338aa2c9bb1d9253d4711a2f63a9ea3c468f6234d68152d2513011322dd5ba4899c5460adcac91da4a96024dc5068e50533a794f57cae22c5

set_option maxHeartbeats 0 in
private theorem block137 : ClosedState 218 (0x2000000000000000900200042000040000000000000000000000000, 0x8000005425fff400000000000000000000000000) :=
  check 8 9 12 0x4cbdc17e50d0532c50f62f602142c5a78ab276a0a85eec723a17a8b8088d44933166cf2254a1a659af4a0933266bfb5c045c966cfaa8ab1324ce22205a647d560f711205429f0a117eab7bb1d8b49266aa933266cf8ec84506022837334c529274f9a74f10e599734dafe165363f031462c628d329f68810a9f5fa64a5a8217abf17e50a65a28985842a22bf29613389a4899a8840932d144a85ee2f45cc959f35

set_option maxHeartbeats 0 in
private theorem block138 : ClosedState 218 (0x2000000000000000800200142000040000000000000000000000000, 0x8100005425fff400000000000000000000000000) :=
  check 8 8 13 0x11d172bd0a12ac5652ebd8eb1c2cd6a19288ace7a1eea118ad18e88ea2c17b1d0d3b5c45a223abd45b0452a225ac4bdbe3aa0acf2619eaba2c5eb44315a229e9f998a1abc44505673da6d242967a14b3d27a17a64d664a44acf0a14b59506ee53ca7a2c62b445be9e14a5fd3e933da6c0c8e8286de9f4758a56c5ecbc51a7d661429f2b217b6fa4c74acc94a49492df33accf54a40d4914952d645a8aaad57a14b6f50c75131724a22e5bd6b2f0ab25cdb77aa92524b5bb29250895ad654a33c92aee496767b0cf22eba9283db3e77652b32f648524a95a85caad612deaabd2662cb595a8aad645fadd7285117a4a863b21

set_option maxHeartbeats 0 in
private theorem block139 : ClosedState 218 (0x2000000000000000800200042000040000000000000000000000000, 0x8100005525fff400000000000000000000000000) :=
  check 8 8 13 0x6f1464dd343797ab30f624e46af5662d68d2d6bda6bdd1d1257b822493a05431d628f764d04ad847ecab52cac10755a8b32d6cb4d1514f8d1a6868a344c8d1a6a7e3f357b92b2569f12a524a94f87b0f6a34c8a32924ca7da607395a1c7b2668b11621ce622c953da6542c113345847a2d32a56289511f5aacc4f82a4b94fc7d6b3567c4452825da32f598bd4cd3e146994944a95244572b51925aacc64a2d9f21

set_option maxHeartbeats 0 in
private theorem block140 : ClosedState 218 (0x2000000000000200000200042000040000000000000000000000000, 0x8800005425fff400000000000000000000000000) :=
  check 8 9 12 0x344598bd68bdc40d6a6488b90b3c2cd5b9a98a166bf15ba4b147ba6ac9a094790c4c8ba9e4d429f5ba499341097acc3269f15166c122543297b8adc7412a875f8b72ad732962cac156993448588d28546a08b3146c568cbc678b9ab859b3e9231cd11a2b324d3d7e2169f21628ca52069f62d3da73105eaae2e0ef5724a9ec5c45e7a94d1d7e4c498d249ec5cb9a7b274f859cf449d93252522cd3d93903a3ad59e344add0452c84518c9aa84f88b59d557a2dec10ee3251d51d6e9317978d345d0322e870c929516c718e2f45eadf152956a2630b69a7c22b1d4f8b5529172062f64a8e9f01

set_option maxHeartbeats 0 in
private theorem block141 : ClosedState 218 (0x2000000000000010000200042000040000000000000000000000000, 0x208800005425fff400000000000000000000000000) :=
  check 8 8 15 0x14f2ac2b73d9a881afe6217f4f0adaf65f3585a242be4e27aadd1e6a149888959aa7d4f0995fa4eab988a4afe4a2f4a7afcb2a9ec126a56cbf9eb2656f704eeb2d1988bf2ad2512f4c92f2dc99a7d7e55cc48a897cc47b2229f5f92524f3155b1e928b8a7a6455932d109f50a244c8994d89f69b0656c509f2cd524c54749d8e2aca7a5f4d11649d4f4f8a1324f6324979163baa493927a397e2a4914f9ad2e53425cd34791616e8d4fc544f89f13e615fcc512bd14f56e5249d4f988a7ca65ec709f5f86f2769f938bd276566b6c997ace9251c2a4c992a9a152bd98d3e061565fa54bd05fd6446c9d23490ab26d6a46942c92b64be9e474a35faa44bd4fb9864a8cb1cce922932f2534fa685084acf55e2bcbf51dceb68925e0a1b1dccbdadace2f01

set_option maxHeartbeats 0 in
private theorem block142 : ClosedState 218 (0x2000000000000000000200042000040000000000000000000000000, 0x218800005425fff400000000000000000000000000) :=
  check 8 11 12 0x4fd8c5ed644ae3ac512f68a663042e582a34c8b18accd5331f85854af44b93623e952a5469967c840b944b469a1574fd25252b62ac4ba7eae999a833d3335979252664cb049599eb9a7cc455e665244fd665e4749705cd662f152424868e1664d91739a24b9accbca78acd3e4b315ec0427c4fd66de2571d628ada649aa5e5b57e4ceb2bd13e4ba4b0b908bf2ae27e428586f56666bd26a3893585a644f90b4cb166226645d6f4f22aa4844a7eb240e762428998af602d307b40e765266629f3b9287525f739e92b1373309b9993351e4abba5ecf22e998b1d342fec73397c044bd9eacc2e42c9

set_option maxHeartbeats 0 in
private theorem block143 : ClosedState 218 (0x2000000000000000005200002000040000000000000000000000000, 0x8000005445fff400000000000000000000000000) :=
  check 7 8 11 0xa116e698a1b2ce46993351e162553e34d3a34d42b90a3a6d9ea919e26d3b137473ecc612acf2ccac850a1495b2afca3a163da6eaac919e3256651cd3166b79e9a232433d53470c9a6a2ea3d54fb1a7374dac499a165084dac47da6f599c87b22c22e669b6493b163472761b4afa3d945588b64d3552a5

set_option maxHeartbeats 0 in
private theorem block144 : ClosedState 218 (0x2000000000000000001200002000040000000000000000000000000, 0x8004005445fff400000000000000000000000000) :=
  check 8 9 12 0x1310ff9996f491f64cd4a33d6a25f55a4af42776114a3fd6b8954869d5692b110b4d88fa6cb0851cae895b91f85e1d6a25485b1c5565e8b99b24b28a4a95a21836d28ea6d56662ab615aca419efb34e96554556af51998b7cce2e17a4ea241a323a68fb2d692294b50a54098355a8aa65e2df491a22469f5ad5c2053ed39bc7463e9645c8b92ebfa38adccc99ddc5a9555fd5c99c5c89d1c5be7655e3a326a3375b8af19291ccc22d5585d1cb7a3a326a3374d9373249bd9445d298e8a127dff55129326462b6ff9cad5a73d

set_option maxHeartbeats 0 in
private theorem block145 : ClosedState 218 (0x2000000000000004200280002000040000000000000000000000000, 0x8001005445fff400000000000000000000000000) :=
  check 5 6 8 0xb6cbeb6af02b31155d0460cdd6e27caf139aac549bb05a76f

set_option maxHeartbeats 0 in
private theorem block146 : ClosedState 218 (0x2000000000000004000280002000040000200000000000000000000, 0x8201005445fff400000000000000000000000000) :=
  check 7 9 10 0x22349292ab089a488bbdb24326222fd1d326926b17e2bd9208f2bdf6102af91ac6da9b0c909fb7d24afa784fdbd1d9b8bf2be8eb70af22a4f95f49b78af10a579d6962fc9f9b9152fcafa3b4c978c948cb35785d68f2381959454a5acc60b269327

set_option maxHeartbeats 0 in
private theorem block147 : ClosedState 218 (0x2000000000000004000280002000040000000000000000000000000, 0x8201005445fff400000200000000000000000000) :=
  check 8 10 12 0x9cd3d5b51c4d84dac68f2329a2fc9cd361634e06ad927a3d544e5fe23622285661394495ca11922c4bd9ccbd36216730bd44a4a246b19ca6d5e544c915e4f88d55864abc9f4dc8c559412ad3651e4e116af25e6785acc1ac8b40956a5428af06b16d572711213744af5a22942c55f23506da9b478ae95d468af58d1c446de2aa8d2c68f150ce48d5e42c88b45575b5bad426cb7a7ad60854d9a66dac859a141a3374f85e9628947858a3cd69b149559f69badcd3b785cbfc35b4c5045acbcab378b52acb1478b135a6ca495b7f8b558adc8193797c2cce26259d742d6bb29115b98fb3696fa4d664e91

set_option maxHeartbeats 0 in
private theorem block148 : ClosedState 218 (0x2000000000000000000280002000040000000000000000000000000, 0xc001005445fff400000000000000000000000000) :=
  check 8 11 16 0xa597fb1d2414663dd68f4f29e524bd6394f57d6c58d6fa48284c951d242c723518479ac4f91e5355c469f271595794da4811e6295eaba0a922bc57d6541b9dbc6382f76355dd68347a7ce4162a0d6e9f3113952eb23269a56c46c9c58b16822c4c96055e18e53d6a8b11a9b5ecbcb1949ad85fd6c17ec5b196facd26825c49515b468acdbda6bd16e578d35070613e57b4f0a1564fdbc69abd3627cb6ac68d5fd26ab3309b919599c847ac4a88b198d342e66218f37ace057a21691d3c0d3b7c569f412ee2969e17f63c18a8a96df3781c948a94f16749a5929ad95b28c5f8a354b1e62544adbec2e6bf518a4dbca8d6d6b4b97869a845eb1c608b55254231d7b5d9b8af5bcaccde671d

set_option maxHeartbeats 0 in
private theorem block149 : ClosedState 218 (0x2000000000000000000200202000040040000000000000000000000, 0x8001085445fff400000000000000000000000000) :=
  check 8 9 12 0x14b9294f496474124e52d9e51c526db4f91cf48ea7a474a3ca53da58a7cec9bc9451e9e7b94f0b14f9ec33e5223d62a393cf6462b30b24f3b24f1d2464a6164dc4f8cf27d1b2393cf5675d26e28e962f48fb24a5887a38bc27e969bddd6623b4b2932747caa8b1a4a7b47146446e66291d44458a22b6a8d534f6783dd8ca48949935daad1c33ec22c6822bd9233cb6d1e934f91cb4a3a9e0af69d3e4a4748e8a308d54992d3a0941a4d3c8fa9f47968aba6c55eab472824b58a1a7411a6b7d664b4f9d85669ed32de7b15

set_option maxHeartbeats 0 in
private theorem block150 : ClosedState 218 (0x2000000000000000000200202000040000000000000000000000000, 0x8001085445fff400040000000000000000000000) :=
  check 8 9 13 0x5253117e2f69f1d16647c71a896f1526222459912750c94e94285ba8b323eb78a9242bcf6c7046adc54af6ca2843da362a9109bd34a3c56de4563e234d32a2abcec23d6223ed34f98e52458a85472d057962a3a4867a8caaa929b5085caf42153eb169cf69e7d2968f94119f3b93867c8ca51514898e6f19e52e64408cf91ae4162916988a936bd2bb4d5fd644ed4151b269e5040a5a5d67039f13ea329e42cc55fb1e6f2514605758a8e9e1629b6985192d88cdc4daf48f91f5192942d1d4da957ed114d6292723b4f5184da3c9f9b94f14f2252d29f4b6794b57a8d928b

set_option maxHeartbeats 0 in
private theorem block151 : ClosedState 218 (0x2000000000000100000200002000048000000000000000000000000, 0x8001085645fff400000000000000000000000000) :=
  check 7 11 10 0x12e58cb44754a2444fa1e2b4f4dc4a894b454a2ac4bd4a29512d18e88926250666611f62aa310e3fd2fad9412da5acb68e12db6d1eaa51d37282ff35acc2ad3126213eaba69ed6229eb10ee8b0ab34b4455ca54a2629f1a255cdc4dd5627c8f589ec96896d3d3735a963a29a5367213f5999d3c266ab4091d4cd4abf8ab148a8a0c54d61f668a9f2305e99375a095ea7c568f27

set_option maxHeartbeats 0 in
private theorem block152 : ClosedState 218 (0x2000000000000100000200002000040020000000000000000000000, 0x8001085645fff408000000000000000000000000) :=
  check 8 9 12 0x5967b372522de9a28e3b2d2ea23ea923e91a362a2ddfe55417a8946c545e816e2a894684690a89509f4921365bdd45e90b2d11f54835a5d1b150ab7fa2d222849689b15e4f937238aa342bcff64a2d47410bf1ac4bd7a6dab849d2e58cb50a2252d13e5f9168d12d48aad4ad105e8afaea73479184bc8d44d065a8a88922a9eb242065f1d26f1125e4b68e8ea2264888c7d569ba891f4e48fd049792f948aba0cb45092b1d548c9234af1925062a7d25248e828eb4412e6f468a0af438b24ae2831f8a8bd15e818ea249693e08d67ca565ae8892f446b2494857d1d1a491924f91a85a0cf64eb5

set_option maxHeartbeats 0 in
private theorem block153 : ClosedState 218 (0x2000000000000100000200002000140000000000000000000000000, 0x8001085645fff408020000000000000000000000) :=
  check 8 9 13 0x13f2716b4728e2dc5baf41c51ab5448315632f29e2a58a9f91d04698d33ba4629583290a55f933558892c5a62dc4f824a7d2abd25ea50f61566952b145b8a39ed8a52ac6f74d05ea2460c9d3e49d5627c46b0446a256e2532d12f29e5ba56834dba92f13658e3c0f6f73ca7cac94fb188d4bc47ac71e25d3f5b5a8304b79482dd3e5b469a4408bf0b645ad427d468d47a254b3d13714dab9af06034a352d51e14aa80f669629129f25b4f25b2f5192dabd36de2469ed5c9e83053f7d96d3c4f8bd1dc974d8a8aaf2d51cbeb71d

set_option maxHeartbeats 0 in
private theorem block154 : ClosedState 218 (0x2000000000000100000200002000040000000200000000000000000, 0x8001085645fff508020000000000000000000000) :=
  check 6 8 10 0x1569119e3047793a84508b54542859e60cf64e2ad6e13360add36c914f9691540846c55222944da9f159992f4749689cb3d1b155aaa45b89b136c9284ae1d4b50c62ba6c5aadce689

set_option maxHeartbeats 0 in
private theorem block155 : ClosedState 218 (0x2000000000000100000200002000040000000000000000000000000, 0x8001085645fff508020000200000000000000000) :=
  check 8 9 11 0x1fe970531f55e7b12e67833cb4fba791517f47c8c8f941b6cb5ee2672d14d9ed04ba975a6a5afb97a6c5788f968479a6af0b1b6a3a9b2e25c51d47cb56a24e03dad51f2da3a5e977de3c4bc46cf5f60a550beca6d049784bbee8e34c9726cb7a0cb5224b434c359126fa6aab41ab94f5045792f608a6bfca6d1d2e52cb6667722a12315468d355e5a2274d5544bc54549cc3591212f1512e893ea6e91a08a7c8c55d4f91cb444a224b69f1502d88f29a25a62a46b15e5067a894d8b122450a54fb4d14a96cde664dd152728a915ac8309ed4249c49d1f23589643a88d1334bce68f2d92d9baa56a9f

set_option maxHeartbeats 0 in
private theorem block156 : ClosedState 218 (0x2000000000000000000200002000040000000000000000000000000, 0x108001085645fff400000000000000000000000000) :=
  check 8 12 12 0x13b2b3370b1518b194cb427cbd9ba5b25272948bd23eb1969338e8b914747ac4c62232d26f1d4f8122bd0ea9f69a569a97159a38b77f89b0970c5a3a8d1eb1c79112b3570d6315ee7b2729693755e66266b9172b524e958ea5d3f2308b9692d88862a3428d1a958e82358a11ab94ac753e4e57ac125a17e9ed5ca0a16aa137232529123a2a51aa392896c7c5c92d889118ea7c8faf56ab31fe1a2b1519472c56653c9f28e7f94da7ac4a394f1235aac4f6bd9c87f92e1a5227512223d6a4b94fa6ac65224f552fd4f6489525c5092ea31fe58acc589562fe621729f13e47ac4f6c52fe5fd7f0b247278e829f235794d96ac45784793a7b96b24489239c9161930b3daf64ac7

set_option maxHeartbeats 0 in
private theorem block157 : ClosedState 218 (0x2000000000000000000201202000100000000000000000000000000, 0x8000000005fff440000000000000000000000000) :=
  check 8 8 11 0x1823069b0b11f4718a909495884bb3cb194cac95c748284694795c159e33c9b8a346b157e15560a542af2998b1458a57056994b1590bf58d34a69632782c645ee8e28f2916359b4cad6b3d05195159ce4a8cc41fca359a9669cf69e2ccd329b6393885c1453d4e17a82d3ea3231362c4b307b5e9633d5a94b5f9013173da7d366f2527a14f3da6a4629ea717b5109d928564b7b7ac67b4d9b8baad4908c59b8c59cb24a580ff6f4dd366e91ac68f0d

set_option maxHeartbeats 0 in
private theorem block158 : ClosedState 218 (0x2000000000000000000211002000100000000000000000000000000, 0x8000000205fff440000000000000000000000000) :=
  check 8 9 12 0x5ad6d490c7588cf9e89eac69217e61b3e6b471725496202fd9e9f7eccc4758b39a4d3c2b36f27b334fa6a27a9f13d4f90563db49ec856211e7f135ada5c112fd908975a850c85529f13e3f52e2b321609528b67cdc9e905a3905a78d34a45a8b512ed35fd1c12eb5adc756227abf13e71272b50acc75359baa45f91620b5b1574e66f3d4fb058a4843dafc5f9279b853a85164bc149c9399a88e8f6a127d664d51d18a9c92f3d45ad59f2b29e53c42b3ca7a6ec55f8c52ae33cc59bafe6a53ca78c134d8b559ecc41495aac49c8cf9abee8e4147ed353508b26a9755d395a93518a95d655760cf66f13

set_option maxHeartbeats 0 in
private theorem block159 : ClosedState 218 (0x2000000000008000000201002000100000100000000000000000000, 0x8000010205fff440000000000000000000000000) :=
  check 8 9 12 0x10509f91b149a9054d56acf0c782ac46089ac8d8a2d59e18f05589343173dae8aec2c908c548582cf82825d6acf1163153e33e0b0b9acdc6094d7e8acb04a3b1c9bc8425d374f69a546474982830516bd12e4f56a60c1416b3d3d84b9ed9ea39aa9c699fa304fd0339932f519291535b4a8c72bac15fb166b3111d58ab62b699c7482ca69e27a9aa535b26a5bccc1ed2ea48c50b582ac6b7475f882ac4c50de2c52f470f61a73d4f87ea5c82ca4dea79785faab1d17f3516e51eb212e7b5fc148ea0a0fe811bc9aa7e9647566314f6b567cac6094d7e85bca428cc99795d94d6c4b84b96f4958d360b13

set_option maxHeartbeats 0 in
private theorem block160 : ClosedState 218 (0x2000000020000000000201002000100000100000000000000000000, 0x8008000010205fff440000000000000000000000000) :=
  check 7 7 12 0x17a4ad9e60d64a78c18b94f45e7222d1793ca42552e12f2f608bf11611693cf56b2f6787f3041de5f198581dd7e8d1465f9feab3245f8953faf58b3525e42e9a3242fe6e2fd274bd7b0b9abf46389ed7452d1a5ecd58212f4ac8586397cd59e4ad62b50cac142829d16c125e9ae149ac8e4f0518a67ab633d16182a322c535627f4a93727b77059d2e2e0d35899f4b978acac29e99f4b9bd6e571d

set_option maxHeartbeats 0 in
private theorem block161 : ClosedState 218 (0x2000000000000100000201002000100000100000000000000000000, 0x20008008000010205fff440000000000000000000000000) :=
  check 8 8 12 0x10b0ea233275ac944652734e4b59095112bf29dfa48c8531c1cd3ec11a58a0cf4fad44a8c7186d3166b553bf5023149189185a544de264dd0b4ab0412f3d05d31b3e5e52c5fc6616b55ecd452d6a16b4f859350d21e4694485d2cceab567856e564adfe28c95d656ec1146116695ab3ca5ab72362c745b98a42cb727a91a7c2cd3e1fd2f6789f33e16850b7cbe6a27e32232cf53a5d6a25d8f0503f94f27d5b4d92892d35238e891b145664649d5b2512f056391924e9185be333d51d27a6c944f4853ac1414fb7db67a53c959c9234e52792c756ab1

set_option maxHeartbeats 0 in
private theorem block162 : ClosedState 218 (0x2000000000000000000201002000100000100000000000000000000, 0x20008108000010205fff440000000000000000000000000) :=
  check 7 8 10 0x13d0ff3fc9449c9f92c2c4d662c52b222c9bc4c9b9234ea566a14e3fcf60ac111d4d64618b1d28e91c95628592726e8c9379a9eca583fdde6e8b12e4f53e23acf20a8ed6e568bac411659cd64b0b5a82266e4767b051168ecd44d53e3fc2d838f

set_option maxHeartbeats 0 in
private theorem block163 : ClosedState 218 (0x2000000000008000000201002000100000000040000000000000000, 0x8000010205fff440000100000000000000000000) :=
  check 8 8 12 0x60d645a84ce9b5531592fd1a66284fd543153f2313eac98b2f123ac8b725c678a79ea7e9ab558c342332f5a8d361852cf64aad44ab4d3e0a39b93d95ad5751fa5ad259e29c9d0d33a93a9f858a727429e5e4bd9e56d3f0d2d32b9985f92a9f0a33d839b3d6a2fc5fa7d828d0fe28d6ac962cd427d823048b1829ea7d4e27c4bcf429b3d4fad56222c3da7c97ac6261922fe8eb12aa9e853cf4da1fc4d52e11ab927c5ba9e7a8b5ab3e5705

set_option maxHeartbeats 0 in
private theorem block164 : ClosedState 218 (0x2000000000008000000201002000100000000000000000000000000, 0x8000010205fff440000100040000000000000000) :=
  check 8 7 12 0x9abf43066a11abf8eb1485858b1e5e34e7a89c142552b5595d1132b4d84050b489313f9ec9a90b216790f67fa5a4e894f895c144fc052e4cc1864ce5ea74bc64d326a5651204bcae6ecf12ea79ec15824cc52633350cf4593520a4ab04828bf9ab3d3f3713d12f53cd6324748ec84adc144a8bf67cd66e970cf8ea9a2328b2030d2034997947958a48b32eb4795b3e6a30486d3433ca73acd43053e1f46b67a2c5fcac33d4e14e35a2e32979ed2c48e3a4f656175499ac9d6abd

set_option maxHeartbeats 0 in
private theorem block165 : ClosedState 218 (0x2000000000000100000201002000100400000000000000000000000, 0x8008000010205fff440000100000000000000000000) :=
  check 8 8 14 0x9a9d53125e559334fc8c27cea448b74945fa5f3598c2c6294d2352b0123a10a95d6d2382931266a3c8e4ab128e56e5e3f63a22f3520b2326ea7a674d26e59a469f2b2a6a031d1190b342cdd3323b013384a9a44aa0445a3d2f2f5392f2cc731279ba2c4dd479584d0d26b45a5c4653749e9a97a6a91a7d9e26e8b135349d48909bcd53ecf0fe25f190cf4bc8953a04ceb3858a8a144ba4e9cc7423d9e9188cd3523428cf48e8e93c9562b514712f2f1134d159938acc065e2052b1d5a844ad44bc6794f3714e5a64f4b10ba5a256a8b0b54b8894f835a7c95859191474bcd608bb7cbe26b5539d66ac1

set_option maxHeartbeats 0 in
private theorem block166 : ClosedState 218 (0x2000000000000100000201002000100000000000000000000000000, 0x8008000010205fff440400100000000000000000000) :=
  check 8 8 13 0x2031d0a913ed30fb54b3e6a8d2628c9236780f74f69c9562ad123929231833d0c79183ca8df72f8e860a366ac5055962d39e8d3a7844d62c797c14ad8acab41ec9ea4e9fa6ad64a13d67a7c27da61f72f0299fe7a3aa7d6afd067c9d6a16ab313ea7040c4c4fafd6a3ec7554b3dfa22c49d6a3a9458a8d9a892b3c27e9a12f2b08151eb609f40cbe9b3d5888985b4c4dcb34f859a7e16322bea574f2da2c7594d5514fa173709707545a3ca21d456d514b845a36df3d40cbd9e28c970b73ea7c9ea8f2b58ad60a85

set_option maxHeartbeats 0 in
private theorem block167 : ClosedState 218 (0x2000000000000000000201002000101000000000000000000000000, 0x8108000010205fff440000100000000000000000000) :=
  check 7 8 9 0x5a4a6a7a368a5cf4ada563a4748590b9bd348ece44b92f24e97102958ecf6e6b526644d6a1a75b9e93da590b2cc1ed2f1310b4fa5456435acd2ea73a96f19e2b36fa6dcc9ea3b4b07d67a2653a671945cd49a91d4d51244cae9354495a5acdd0b10a13e6f5ba9e7b05

set_option maxHeartbeats 0 in
private theorem block168 : ClosedState 218 (0x2000000000000000000201002000100040000000000000000000000, 0x8108000010205fff441000100000000000000000000) :=
  check 8 8 13 0xcf2cca389f9b84d99d676f0cf0ceb3b4c9c406a2404a6cf55bb48a699f3727a9ad6ede9729a4149593d80da68e24a67d84a684fb3e6b3da590116297089d2e6a4bb3c8375162163379089b14767cae4a6d117a692556449c5bcdd9f61a59514f49293d9bce4406c327a78b89661fc4d6de8f4fd2c48d3792ce4808a5c065e1d66e97adc7490a3a4369a464cf2174d9788e92b22d4ecf9a834eb614e7522e9b2f0cf21b3dac90da6cdc232a79e90b33e6f3503facc47a2d4f4b429750cf97cd51d9c84d66ea748c4753a22497a2d4e1bd0ab393847a6c4bcbf80acc4766e4d453ab64d6967526f519ecac358a6cd51e2032f67a2d2f73

set_option maxHeartbeats 0 in
private theorem block169 : ClosedState 218 (0x2000000000000000000201002000100000000000000000000000000, 0x8108000010205fff441040100000000000000000000) :=
  check 7 8 11 0x58afc9acdc58cbc4f9255893562cc44f8a3c95632312a25e86cdd8a42e6a89046a553e4850558a5c9c83fa7d0a51d4f26f25588852c44d41fe7a9aa558b5b449012724dd3926f3562d6c92d1e461378ea54a3a565453d82ac52f8f1311372f4dcf626e3152a42d22ab1629b4494d24e9bc052f73

set_option maxHeartbeats 0 in
private theorem block170 : ClosedState 218 (0x2000000000000000000a04202000100000000000000000000000000, 0x8000001005fff440000000000000000000000000) :=
  check 7 8 10 0x554b313d28f174d0b5858aecf68241541bb8a8a733d15158a8e9b7313da6d5c9b977141c2896d56ef7b4bd1c9b92d0b19ea5a97082b053625c82d456737a3d8c28ca79e9470d353d367216a1bd32b3105a8b06834f

set_option maxHeartbeats 0 in
private theorem block171 : ClosedState 218 (0x2000000000000080000204202000100000000000000000000000000, 0x8000801005fff440000000000000000000000000) :=
  check 7 8 10 0xa90b52c6336d1055665a4ec5b5632d2cd2e27a96ac45767a4b56254a3e477f09b809418292d1362ba63ac677592d262cf6474f0a3528a51fa52ad53620b0b0daa9598b50b6a745293b88ad5374d5fd1e096ced6ab118a2cd9250458d752d5abdcb1919598a52c4529633b163630deb35acf45e69a60a5a18ec1a8c169f37

set_option maxHeartbeats 0 in
private theorem block172 : ClosedState 218 (0x2000000000000000800204202000100000000000000000000000000, 0x88000801005fff440000000000000000000000000) :=
  check 8 9 11 0x146fd1599ead4518c514658ad536890a93790516b1120b4dbba944f482c2d6a29aa094185b2552b310b5a90b13a698b124458b156a9b1952c6ba3f6225a551b6dce9a58c51aa373bfa3c26d8aa58b5828a30a936acc5aa9682ddc7e42cf715d589462baf759ad4ae152b316b3d16a2a2c185c141ed4e4148c83da5b1952ad536f737898c2c6398631d326f1235883dd6a9b28d1a5747d3ca6aa23047ecf6c61017eaa23144da658226d6657b794d1633d222a0941b48fd53ca8cee9b013f83facca3098967591825a56b112b8b50a961a94de9b7b8c3057488a54e8b71dacc5b94a61a3c29452a74de102a523cb62d4a50deb33fa6e16bf

set_option maxHeartbeats 0 in
private theorem block173 : ClosedState 218 (0x2000000000000000000204202000100000000000000000000000000, 0x88800801005fff440000000000000000000000000) :=
  check 8 8 13 0x4b447d2c5067a9594d172bf98d5c3f5663f55d9d9251a664a9cb11525cafe621bc31499bca9c6987f1a6a75aac6724742eea7698a0c957e4e58b4b053cc56233ca3283255fd64a0c16a2534546465468234e73592729691d60837951a0a9e474b808b32f2505059da3c9c939ac9059d92518299a09bc3266232673730b5506ee478c311ac5a9cdf4b276a08a35c896ceca6cc42051b4192afdee264b11515fa94a0923ac9599cad47e8519acf7478bf48d9eb910511952ad4de0d6a5698c191a9e7b4f

set_option maxHeartbeats 0 in
private theorem block174 : ClosedState 218 (0x200000000000000000020400a000100000008000000000000000000, 0x8000001205fff440000000000000000000000000) :=
  check 8 8 13 0x17b2d29a88c649d84dac68e4b69652c52eb32f8c9472775925b4b2231911f3489b58837a6c8ca2d7b8b2084dcf71911f29a96d6632c914e3d9364b48fa6e56b13696d16388a7c31a6c9da2e66b52725665a243374444ca232d25ea3ded525344684cd3f4d8f8b55e88d2d69696e16a225a4b697591514c845d665b472a25c93726e959b63f4d29a56445cde8f118ca9416a6d44890af40eab5acc7e3228f370aca642d6b2919bc7c51d3226ead266b32d0895a85291a9960ceea30525a47cb7d6e72464b4ce44faa456cfa5354b8cad488a5a47d2d2f8b7d2e2641ba8bd17ec112d678714fb0c23e4faccd69114188a76aca62fd0fd51cbe9da7a47c598ff2da88a0bf512a34c95b11fb1cbc5052db6d1e6735

set_option maxHeartbeats 0 in
private theorem block175 : ClosedState 218 (0x200000000000020000020400a000100000000000000000000000000, 0x8000001205fff440000008000000000000000000) :=
  check 7 7 12 0x564a7b1c3057e4f56a9f09bcd57e2329f5aacc5a899378a541452ad53e8b23222d1224a9aafd664d4c99c8505354f935a8c158213e8b25f755aaf45a93e2fc5f98a9f30c4151a8b528b9afc4969f419887f29e1b65e8b25e4d5475f9413f8fc216855282154abf4bd1a0fea55a9352d53a7b1414d57e26b195aa7d672d1393258b63880b04b511331d8abf4f85aa7c9ccbc97cc5173b

set_option maxHeartbeats 0 in
private theorem block176 : ClosedState 218 (0x200000000000000000020400a000100800000000000000000000000, 0x208000001205fff440000008000000000000000000) :=
  check 8 9 12 0x26c4d6a24f4b6cd6ae5444e9472d306769f092cb68e183379aacc5293e0793da65661fcc5136a560852a32b326d3a16b052b292d1c4e9466084eac6633b14a4b5195ac44c35d07d30418e5d4ed8a533d8c12b24647e9d1127f0a3c458e55c98cb4b5529ec304f69f598b314a2d4fe7b133250893d93f014d881282990f6a50a3a354ac71050c3195291f4ca820fc4c9ed1ab30c5ab898d5cf69f51a142349b4e89f519cc9b82358e2825cd5d3e6b518a525a92cac2964a2028539a7d362832528280a6c9684688d34cb59e234692b9fca39478085668f2d929dd66a9

set_option maxHeartbeats 0 in
private theorem block177 : ClosedState 218 (0x200000000000000080020400a000100000000000000000000000000, 0x208000001205fff440800008000000000000000000) :=
  check 8 8 12 0x47d1111628a5ac525b351662b35b9683ca65594854623228e9980d4462d75830514a9c8c705f5985f639ec8b51845af53a23d2b22c2ccfe47916a51665665b3554b242235b47852a6ca34f89f26a8d26b1f2f56615992cb4adc7eba1368f29a1ed9e1ecf2159a8d36329f053a94dab303da7e9a4848d67a2c9593e1127f1ed6622536544cf45e4c27e0a3143e9ed622e460837d3e9b1952d750a05746acc5887f52a6c52a6a33e7633c37a950a23ccf14a9f88a2d52b5

set_option maxHeartbeats 0 in
private theorem block178 : ClosedState 218 (0x200000000000000000020400a000100000000000000000000000000, 0x208800001205fff440800008000000000000000000) :=
  check 8 8 13 0x4cc8fcec47e323060a263414eebb572764b42c65b3bae8c99cd3c5665e9d80fd4a565054f92f95cf464a0b3b182504c94e93eba294712e427b11ac84f9d53d8c844b1682b527614a8f0e28d36c150a12f2fa9422d4ab923262b26724bc3aa344e69e7f0fe59a2c2956a31c8b64860a668233c6397ca79fc428fe8b46a8c3f96a9b23dcc2f4a79a8539b54a274a9132a7139968c30bd53c653a23d52a56485663e2158ea727c27ccf42a2c1b54a8c88f54a6d6a53ca399e29c4f99e8b42ad49a89b9db042158e1c4c14ddce0a6f

set_option maxHeartbeats 0 in
private theorem block179 : ClosedState 218 (0x2000000000000002000204002000108000000000000000000000000, 0x800000120dfff440000000000000000000000000) :=
  check 7 8 11 0x10514a91a9c1ed4f370b12e6bf3d8aeae67b59854d4557bf8b5224548eea51669917259e2cc5d5c3f662aa95d5574fa197c2c64a9a29aa597ccc28c615670b1373dac459890aa2b3c9dfd7e14b5926e5455d2bb0591ac69f47

set_option maxHeartbeats 0 in
private theorem block180 : ClosedState 218 (0x2000000000000000000204002000108000000000000000000000000, 0xa00000120dfff440000000000000000000000000) :=
  check 8 9 13 0x404809b45f8b597a6b3312e16675978518b54bcbcc61194bad5213dac49790b2168b3790b1bc3fd3c808febf3da644498a1fd333195b1faa0c04ac8809d65f0b3d862ccd4620b0117397c2c4bccd169f04c617599b9052b759a390b4d4ac95954c5d3e297514cc56452eb33185a673726a58969a0937b18c554462c8eb3475f89bd2c59d5c80858ad6835b16b3313250602bf9052d3599b8974de8e406668b978ab50482a475120a24b4127248d62264a524652ac64b59ad82ae735924645a4b41a3b142d285828a5c8e83014ce9f2d2662d3412b21eca74f97e7f25a5356b5fc2c486af339b90525b591622ad59c98b51629708954aac5a8a554acceabfa39374e49ce5c5f937504ea4e517470c544cce9f11

set_option maxHeartbeats 0 in
private theorem block181 : ClosedState 218 (0x2000000000000000000a04002000101000000000000000000000000, 0x800000120dfff448000000000000000000000000) :=
  check 8 8 11 0x20a96d1d4d26e908b38ccf44be9a315474de0a1673725f265f1378293d4169a9ad4427aa78c93d88a822e4a0c16a24b48294a34d4f3d5bd3c27d32167395a8b35f846d744f89f9cad426f4d4d454d06a2bf5189acb50512d4de6a14b5182a652f1304ca74f607b4ba648cb3d465053608c9053a7b26c25d4a978b7a0a8c5760b8f3b84cc14ae8b94ca5c2660a9b10515341ae8a0c6505a893d55454d748295d9bd36e629e9ed320a1dcb7b4c7626b13b885cd7435a5e7aa34f8bf233352d4829b42757e4ba65673b

set_option maxHeartbeats 0 in
private theorem block182 : ClosedState 218 (0x2000000000000002000204002000101000000000000000000000000, 0x800080120dfff448000000000000000000000000) :=
  check 8 8 14 0x51916992a4b58d3539578596d15d82c2f1e1327f23ab534c1fe0b0b16a42c4cd460b010614585aa2e26184a951b16de9f18a3f94b20b6f131b9adf5d85afc4648117f354b936518c52d4a323a4756b2145b3c2df196787726462a957e5449babb3d2baa8c4d1a41459afe17472a2544a0829d8b41a8a16de246b9ae8808c5a88b59cc7413ea762d069650501048d4642a66f229e335110a888bcc05735d82d3c4161623499272bd809412635d16a34e67394088ca032109d5a9a739242484b980c14406429cc754b2f

set_option maxHeartbeats 0 in
private theorem block183 : ClosedState 218 (0x2000000000000000000204002000101400000000000000000000000, 0xa00080120dfff448000000000000000000000000) :=
  check 7 8 9 0x2949b94190c1451e4297842b4c9089f979ae66244aacccf225c4e85d44cdc1e4fe4ba9d336920a9e9514b8245172f243374e891d453122c9e92f99a5d4f19029d6a799e85acde262d42253ed35b89d090b3e6e4853397a5c99871448a73cad51739

set_option maxHeartbeats 0 in
private theorem block184 : ClosedState 218 (0x2000000000000000040204002000101000000000000000000000000, 0xa00080120dfff448400000000000000000000000) :=
  check 7 8 10 0xad40412efd42cd2b52264667a17f478593d80a948994f55e7ac50b6c2d1a11144873227694e56e8d0f24f51313988a8d1a44d7e9962d04ab9374589bb169613962d2c6798a274a3ce54145cbeda4be273513e14648d8a6912e3f87f8598aa54c94114a2de834f242296022961653d5d6295b0e6c54cd1ed305

set_option maxHeartbeats 0 in
private theorem block185 : ClosedState 218 (0x2000000000000000000204002000101000000000000000000000000, 0xa04080120dfff448400000000000000000000000) :=
  check 8 9 14 0x5fcf480901276435502fd36b762846ae42dd7ec54cd04679193684f9170b12faaa7b014cc14628bfa092f13b6d173414c51618abf4c6a3350fda68b7628b5137772dd162ae44edf3d42c536270111210a5adbd5789a0ac54f8b555c27c972d62682d345aa0a4d45abf67b556793d16a628528a562db6d34d203555f8bf8b8b7414264a731a5c5ba2e4594d62bec4b8fb4dd1625c5197c7d92e8b3d845a5d86cf2baa08aaa64a529a31682b7b6afe8e2645ca7c3166eb72475d0c57d8a3146a75ace4a093daec169f11

set_option maxHeartbeats 0 in
private theorem block186 : ClosedState 218 (0x2000000000000000000a04002000300000000000000000000000000, 0x800000120dfff449000000000000000000000000) :=
  check 8 8 14 0x272a72a210ab55c8c59c89718a9f9bd64518a316236a5ee61fa2956b8b16a2b8b52249b62dcd3e25e9e95d16a22269224a9b9b166e9f27a2a297415732bab89728c8895d4e54a2d4fd13997a0a8d1fa53cf4a61fa8916aa54da7c484b14b946162aeae4ee414c516fa8abb374fdce764642e6335d133aa8c52d4f64cc99a9d4b39a7d349789fb78a39c935222b50eac52a24de73710a39b9b512113215442f8c6648a39692d62ce54a4d50520b7725f7526e6d4b93907544d069f5b

set_option maxHeartbeats 0 in
private theorem block187 : ClosedState 218 (0x2000000000000000080204002000300000000000000000000000000, 0x800080120dfff449000000000000000000000000) :=
  check 7 9 10 0x13314e4bac45a9419985898c589ed8a9f13e58848ce58a4e42d35b9ccf4476b781c993309f4ce82fd267213aaf49a933a08a0d6d33a789ccd45a9634118a5a8c552842d6c2d55742a7c9758d64bf2d1394fa7a9989f4f6633b

set_option maxHeartbeats 0 in
private theorem block188 : ClosedState 218 (0x2000000000000800000204002000300000000000000000000000000, 0x808080120dfff449000000000000000000000000) :=
  check 7 7 10 0x5c6a34b0c52b723a8cf44f69a2963b3927a23a7ba593798852ad4a6931296a2c59cdcc1cd334f898bf69629b0b4cc27e9b3d29b3107711291923a8a7d8b4142d5c0e256e4ac5ac97d5664602c53f5b91827eb72392b16832d27aae83dac5599c87e9ecb924a27d4e9b9889b4ce473b

set_option maxHeartbeats 0 in
private theorem block189 : ClosedState 218 (0x2000000000000000000204002000300000000000000000000000000, 0x80808080120dfff449000000000000000000000000) :=
  check 8 8 13 0x9728c2956f3d1868e861cf58a8f29a99cac8e8bd2d67a1865ac044487f52b15462ab1116a9e97a4ec5ab16a24eebb4d11da58b716abd0c588cb6b35b5893b4044b43166351acac418a9dc654a91cf42a54a25d7b21bf84bc050b0b53fa473b13d9085aac458af6731d2ae5491148d6a1ec3dd6c3494a1a5127f51b171e11162aba314bd4eea22f422488a96b2c5b4dbc204892d8fd3dc2c536de17eaf335fa7caa94d2a57e536de16a62d644daf44e6222b31151a942f52dac93d15351b98fd27abd1599689ec4546a5b7a7c1625b9fca9b9afe6e1fc226de9f13e91cb69717

set_option maxHeartbeats 0 in
private theorem block190 : ClosedState 218 (0x2000000000000000000204002000100000200000000000000000000, 0x800000120dfff649000000000000000000000000) :=
  check 7 8 11 0x5a8894ed044c58a9aa6459941a789108b4e9ee5e25c97b3cd2c9064b15520b35399e8d428c9a588ca34478b597b24b616a813245360267cdc67d1d2f3b26e9da5e26e4bd1eb616b2f59a6a0b559b269b1f159568a705553a366a33c89172283375fc044c8bf5ccf47d97f354294111211269ac95ca6973335a95b47c2674d56e6e8fa2453519428bf4c85bcf5136f13e45aa58b11

set_option maxHeartbeats 0 in
private theorem block191 : ClosedState 218 (0x2000000000000000000204002000100000000000000000000000000, 0x800000120dfff649000200000000000000000000) :=
  check 8 9 12 0xa71f63ca7c17ebd44a6c5e83ea6c9127648c8448d2d9215d12b30415e85989f67e1c888c5a5d5d0a8b1364f8b7cf4c5ab97e445411114ddbca5d5c5e88f88a3f4d136559ac45d36bf448bf26e8b679cc3265e2ae3e6788d23e2e53e7b045b265e17b2f25631a363e2772f679048f93e9e89f97cccd644cb30fa99a7d7e9722244411ec540536bf678ab2351233c6496a33d7e9b13617e75245921f4405224de62bf1378fc4d1ab33f93b1019bd5c1a59251e23211f655a245069e1dc266ae6f97864cbe02b3458992340d6713e83cab4d2751865f91f0d2599ac4eafceb3519e4053e4ec8b46ad52ea9

set_option maxHeartbeats 0 in
private theorem block192 : ClosedState 218 (0x2000000000000000001200402000101000000000000000000000000, 0x8000005005fff440000000000000000000000000) :=
  check 8 9 13 0x7edbc80d2c5463f352522f65f4714d80827ee75d8f95d9bcec4dd3b26e9b7b89f5f880a5c1ed2ea50e64ba7c618b92b53e7517a6182e67773a6a9e3e4ac8c87b7ecdc8fcd59f5925aaa867cbdf63dd4795844a030b14685853cac29d161fc56a9d7a61cdcd273ac896cbc2dda634e5f474ee5229c9b8858094ea5045d666ecf14e6788b2154b2f14bb689126c8b9dc2e326d097a771f0bfa3cad371013fcb54a222625598fa949595509f9ba77598fbf44054b2d4a8269fcac89de55598fa9c26897538e6892760854bd544bceca78c8fb0d32153f3bacc057a9912f8094b28329958b94066f1d

set_option maxHeartbeats 0 in
private theorem block193 : ClosedState 218 (0x2000000000000000001200402000108000000000000000000000000, 0x8000005005fff441000000000000000000000000) :=
  check 7 7 10 0x146466033716a2d50a2ae822467b2d563472029589ac652bae851c8c8cc066e9f2567b935406ae4ac7b9574116a56ac68eff14215a9f2a2a508b529ad0a4ec9da64bfd454e28c9f2645392e4cab5625254d25a13e53516a50deb342c2e02166296aef7286572f

set_option maxHeartbeats 0 in
private theorem block194 : ClosedState 218 (0x2000000000000000001200402000100000000000000000000000000, 0x8000005005fff449000000000000000000000000) :=
  check 8 9 13 0x12f12a27d5b3713725d5a16e794a8b325d4e264349b45c96e9544c7c27d7e5c86189f5cbf52a26ec307d3f936b10fe9f5692324a32a945f9721e52a7d1372fcb92250afd4c89da4aa5092afd4a2849bafeda9b0ad97c643f82963eb3978a6a6f1958994ad8b1a39039b9ccdaf708b9ba324dd4792895a5c33d732f172598972af6367a7e3e19e59c7e1612e8b13e9b1164b85912e61112bd2c5366d1594f8971464bd4a858c845a1616b97b92525658d1c58d049b9374ae8e097a3b3e3e732164ad9e42d1d52ae606b520212da49ff4d08915a97a0896afe9a977a0a5eb35b0b14acee3e4ac2953f0b27627c44d6d3b4bc7e5e12ead22529544a89ec56d6f0b12f4110ba0afc25d1f58cec55a06295192ac4652ebf5882f52eb180bfe8ed3

set_option maxHeartbeats 0 in
private theorem block195 : ClosedState 218 (0x2000000000000000400200402000101000000000000000000000000, 0x8001005005fff440000000000000000000000000) :=
  check 7 7 8 0x8b33c18f597b90b3ded31908b52867a3459a16a148ca41170bac88d1431948891ca450c654a284ad4b4a588d96a248888d11aa1aec653ec525a29d6655d2d566b64bcb94a496942c5898acaf4fd14794cb47e8bcd065a2fc5fc4ca894363aed6e3e2145c90a8d2f453a225e8bf91d763299

set_option maxHeartbeats 0 in
private theorem block196 : ClosedState 218 (0x2000000000000000020200402000101000000000000000000000000, 0x8401005005fff440000000000000000000000000) :=
  check 7 8 11 0x8fa7c132a1a0bdc2f6829e87fc0e536901f68b628fb1f6c53dd1d9e34c62d069e3153718b47111a3a534f1779ea831faed6462a7a3163227d2916d46a6f4123e28f378c8a194b1425e3226f1914fadca536cfae8a0c0ca3c46d2bf137a3a7a19f4709faccf58a13e2b6735bb16832d

set_option maxHeartbeats 0 in
private theorem block197 : ClosedState 218 (0x2000000000000000000200602000101000000000000000000000000, 0x8421005005fff440000000000000000000000000) :=
  check 7 8 9 0xcf46cf430d4e30d9f2711a85a8e5b5592fe7a2b2a3b3cbfae93b15aa728f6da8ca47b885a656f53837a34c542d7f3713230c576b30b53963147774f442eb3472de0f6a530eb34d9b8acd5caea5b479487b97a911374aa8e831f

set_option maxHeartbeats 0 in
private theorem block198 : ClosedState 218 (0x2000000000000000040200402000101000000000000000000000000, 0x8421005205fff440000000000000000000000000) :=
  check 6 10 9 0x23430e026d0d2c50c5a0d64ab834c04fe47c34c058a990b71cc954c859a34b712a9923f0b3f88d16e7712a0b6a380a2c4ac759e51c8ea34b724e8fa46a516e51889a94a334a658b29

set_option maxHeartbeats 0 in
private theorem block199 : ClosedState 218 (0x2000000000000000000200402000101000000000000000000000000, 0x8461005205fff440000000000000000000000000) :=
  check 8 9 12 0xcf5044be833d4eca7a4f1128258cb1cde3228c9dace531f0abc6485893a7d8b1fa0862bec62b4e7a27c4a6f38744e762dc14ea38f98b31462a96af199bdbc8f8a5116c5aba22266522f4c5a09371f69bd3d8e1173d4a44bbdc52a651d5c9132af7f01b4f2a73ee7b4f27a42d0a33d7a55c9ddbe83371799d89f216bdd3d412df3b699630c54fa8c464c5bbd066f1f1dd649e840b14b9085a549b9728d8fa668244459c4c2352e3154656d671f9489b29aa104ca36531113218b639bc7e32bf13216e772cd1a29a59c7cbd4766e27c62847e4e48d2e8d4cca43792e266521a4a7ca5731d9d8bd29c88888ae6760bd5acdeb29f12a49c53a2ce66d2221ad724443fa152a27c4bab27f5ea667b01

set_option maxHeartbeats 0 in
private theorem block200 : ClosedState 218 (0x2000000000000000040200402000108000000000000000000000000, 0x8001005005fff441000000000000000000000000) :=
  check 7 8 9 0xa54aca793e42d9214a85156d3a4c04a49494adee13eb509f5a88528e42d454b49809fc4888d55881929469ec27cf681afd4a51d2724f0128f2591b144f91e8187b4b88090b24b51a4b245a6224950191a650a2932f2229f25e27d2e42eb7950c5a4c74f2b1

set_option maxHeartbeats 0 in
private theorem block201 : ClosedState 218 (0x2000000000000000040200402000300000000000000000000000000, 0x8001005005fff449000000000000000000000000) :=
  check 7 8 10 0x25c5f96e7709f4b88fa96167f15a4453e2d5564950364895a3ca691e9f5295b17e4fd24ada8f2591b1427d259194a51d231234fd3c519014bb248084fc06469942ac405ba469f49a696f05b9ce922fcc34bd66b60529245b94ab1a7d25f6146428ee4fd3e020fe9f27a29eb7a3ac4ad94da795ba0c7e5689

set_option maxHeartbeats 0 in
private theorem block202 : ClosedState 218 (0x2000000000000000040200402000100000000000000000000000000, 0x8001005005fff649000000000000000000000000) :=
  check 8 9 13 0x18ab10c94ca149191a2650a2c69f49292504bfa894d939511e49aca4a0d64ca2c49f39c7ca0ab228ebf566932523e47e6a23a13f1fa6b14264ee4fbdc618a3afcc992b3c6791a4f95a8f28e2263eaba4bf467a3e055d0512c59585b87b67a8c6292e4f53567a7c2352eb306299e9f3982ccff0b0b35694f4fb3d0a13e45b3d2f9318a25c9aa7cb367d2e9210a4b91625c7b59b245883dace3f294d45893e62821536a0af4b1a7d24588a4a249f2c6832b1621128d12eb14d8bd2943da5d16292794f8b6ac44bd06568f7b94f16341058d3e8249e7a23c6f2cca4b3e8f2b0f6a784bd1e5253e825048d2c425e92cf39c7e06b5

set_option maxHeartbeats 0 in
private theorem block203 : ClosedState 218 (0x2000000000001000000200402000100040000000000000000000000, 0x8041005005fff441000000000000000000000000) :=
  check 8 8 12 0xfd5347ecf459d042474f2c42cc9b34e4a6d8c9612333724f41b9af44d9374b8a54a51a34d6228c4da5e5e4bd41bd8cf26f4d18a92a7aa0d653e28212f2f36bdd671f1928ea8244e533b23e47d662f51223467ab446b16533524a476b647d23ae8a73983ea3e80a8d0a47c97c65234f89aa5f5b085519354f93727c970fa8545b3c1259e06748a050a4bc9dc7d2eb37e875091d75362772f4baf492ac49a92f55e469f09f5f84f9849da5cfa29c9f18414f4f59a143da5d228103eac53625d1648d3e8f7b923284588b150a5c404b1b6a4644e6a92a158f49

set_option maxHeartbeats 0 in
private theorem block204 : ClosedState 218 (0x2000000001000000000200402000100040000000000000000000000, 0x1008041005005fff441000000000000000000000000) :=
  check 8 7 14 0x4a426e9f2510b27e333524a978f7b794728ec728f23309473dd2f49036cf52b04fa9617358c935a093d50485cd6764f4858b6cad62bf2276f27a1622ce830b0a54f9fb3d9294795d3c85a0227c13e64a967ab113f0b69845b3c22d9eb97ecbe928514f4ed62257417e95a6153b4d4a3a77491134ad627bd354a4ad3b25741acc449a8b3a0892c6452b4e7a1ef412da92cd6ea10b1929eaca77253692b4bc97cec27e0213f2358d3cfd2324044d9849da5d222829122495916162494ba3edaf7a4af44a50b9d94f29a5398a2e57e2fc536aecf166a7cda350b17eb19e93b29aff276a0c9c53452a9b49858cf11eb121759085a951e4d89b62afc528cf58d267a2ce834f92894d5c5069ebf29e51d4f3d93da0d665703

set_option maxHeartbeats 0 in
private theorem block205 : ClosedState 218 (0x2000000000000000000200442000100040000000000000000000000, 0x1001008041005005fff441000000000000000000000000) :=
  check 8 10 15 0x972073713f3b15b30cd46790362cf49e84f88d81cf59e33c4bd4e7bdd48191f2af2b14e67c0cf6c5a6c649e888bde9a1033caceb218a55cad13411ee538971927f0f24bc9f48a9e7a25e81c7d1242c858759a89129e7b6f0a79e8911233d3aa1429e7a97b2458e3eab14e1f4f264a06b31f64bc85add0a2c71f32606890757b859dbc979131f0f64fbdd2297a692f2ac8f9354bcc247d0a52e56892567ba3e9712ba7a3e53c8eaf65eb3ad85193ebf2ae9715da7a8f250479e5111573997c4283c9d4bed5e22315034d28d3e09f12422522759ea156625cb9adb1945cdc4f89bd2ec62c6b7cdd5727c8fc2eb33512e519354f89aa15662da8545cbd9f49

set_option maxHeartbeats 0 in
private theorem block206 : ClosedState 218 (0x2000000000000000000200402000300040000000000000000000000, 0x1001008041005045fff441000000000000000000000000) :=
  check 6 8 9 0x206c523ab112f53962071a3ca45c885a9cdb3d28e8ea224ad1194d6cc2534a4a328f2322528da4a9d22a5081d3e7a4bcb12de8e4f547928ada9e4fcf453cee0323

set_option maxHeartbeats 0 in
private theorem block207 : ClosedState 218 (0x2000000000000000000200402000100040000000000000000000000, 0x1001008041005045fff641000000000000000000000000) :=
  check 8 8 15 0x27d66bd4ac27e322564d94b8c9f6ea4a447e5e444f7193685e9114fc669297053a5cda22c3ea5c1f632854787d08545a357213e58d24445494b87d2144bcc64fd8cd626c88a944da7ceb1909ec649542c2cc524e644b88f1ac47a6b5b5195911eb12321f4daa54d8aca9ca4a5c2dab69b958b9088c8e7b1912b4bd9e26c4be7b1991d253e611fe2b3494f88ca8d9e1669f04fd8e474919e27d670b428a314f230c64face4e7928e2334d1b44650ba6a2d3b0bfa3a02536174942894a9442e4eb3508a79b42c68f2b5053514f94a032788b1c42c9190baccf69e3fe5251c62a8253eb377282a3d36565349bc2c9e927a3ca459d063e23f4d162316b2526534728e5650b928469d43d96ec50f2b1a6cdca7937111c4a344591f0bc294f14fc4a344bac6473d16259d063303

set_option maxHeartbeats 0 in
private theorem block208 : ClosedState 218 (0x2000000000000000000200402000100000000000000000000000000, 0x8041005005fff441040000000000000000000000) :=
  check 8 10 12 0x11a429bc5ca7c8891aab25c222991434b1190fec95082a9d532857bacc27b1f5591f4b8bcdbc4eedf3516facd6c9d8bd2e53b9ac44fb0ab62a9f2b44b4c5ba220b7a6cdc92d3c61cbe9225e9708597acd3225c1ed322651ab308d29a9f0b94eedf2fa4a263e0e6a10e67923e9113739a9681a258a13ebf09fa4a244f8489ec9f17e9942acc4f84fcee9214735a64978b39bd2632977b89f2342458b0326e9ac44b7a8e51c978f94712f1f9a91f9784fdbc852d627ec71f9bd259ea3

set_option maxHeartbeats 0 in
private theorem block209 : ClosedState 218 (0x2000000000000000500200042000100000000000000000000000000, 0x8000005405fff440000000000000000000000000) :=
  check 8 7 11 0x30542d314b0b3ad885ab97b2f0bda8cdd7ecf15211b490b34cb1c4f88929eb6d397859a84ae94b5584fcbd429507fa583daacb34487b13a276e6c74fafe6f0b159ad8b9ab8929515ca64b5827eaea9b1d257e157978a92c7490a151a6512b317e5195214628d7f63a48a8a34bd1a634cba25d7e5317eb58b9cbd1b5717e2fd82a14ca7e6f1f0c75489793eb33053226c2a5335b2b74b22214b58d2b494f8a3152952b647c46d5ec6850c74292ea14ccdd7ef7

set_option maxHeartbeats 0 in
private theorem block210 : ClosedState 218 (0x2000000000000000400200042000180000000000000000000000000, 0x8100005405fff440000000000000000000000000) :=
  check 8 8 13 0x97a8cb1987ac963a8afc93ab32d02d53f57b58518735fa7ec73713e7f9699385aa7c2d53ea30f65ea7654569a585aa7ed6b39b85fa8c5a9248eae2b5d465b130adc7d475f8b52d264c9e972508ea2d2e56d372274754bec1f69b91faad64b95e89bcb52508551c7c2b3558f86194b4fc4e5a9726efb4c84ed64215465aa442ce3f0b137b19f72f64c844b97e25d0b1725fa7e6e2d2a3a9b37898c309f54cddf711

set_option maxHeartbeats 0 in
private theorem block211 : ClosedState 218 (0x2000000000000400400200042000100000000000000000000000000, 0x8100005405fff4c0000000000000000000000000) :=
  check 8 8 13 0x1131671f2267da662df592e4fbaaaf4548a9428a94a860a7ca93272a42c9f0a97bb24fa11a42cf499a25731113e13ea92857e172acdbe5e1465e85ca352f598bd142c11722e5528d4fdbc97ad7579b8b5c4c1469fb78932f9685f96a12a754b58234d129f1522fcfeb385847d6b2f276d313e2df1397885dacab8911cc60b4ede9f8fcdd4e12ea93245e992891834eede2aeb7ad426c733aafed65bd6b5e859dbd2f64cddef49

set_option maxHeartbeats 0 in
private theorem block212 : ClosedState 218 (0x2000000000020000400200042000100000000000000000000000000, 0x408100005405fff4c0000000000000000000000000) :=
  check 7 8 10 0x12b16b1f1136498e9582a5ff2b39a9ca092b898a8a6f1facbdc5663e2765a1d44b63e77216a14c95d0a5d656aa714e4ea921378f9d6b2975eb04648bd5263e23e55d6616284ab31e9bc2cac92da4c7cba226a912eb1b247f94189a6496a6e1323ad055258e969112fa5a5a4bd375e9514de3f597bacc88a3a7d8ff4bc28e82f7898c925b492b2aa826c9ba5d7b2f318c9172992b25665b4959dbc85aa63e89

set_option maxHeartbeats 0 in
private theorem block213 : ClosedState 218 (0x2000000000000000400200042000100000000000000000000000000, 0x20408100005405fff4c0000000000000000000000000) :=
  check 7 9 12 0x3d89f30e96f72765fa5a1129712abf051a66932d3b949146d313db1a5aaaa842aa4f66f49b7d453f1f2dea88bf2d69fa593b5ac7bd2e7a0a70a9b7bde934b9293d4bcbf163a4cb4549215649dd453213bb7dac3dd1a3dc44a8d3f63a4cde3eb319234d0a2ccc118269509274de162241bd416092e994b40d68d44860d249d4cafc4e8bf95b24619025872a4b549958a9504bf655826927a92d65ef69

set_option maxHeartbeats 0 in
private theorem block214 : ClosedState 218 (0x2000000000000000004200042000100000000000000000000000000, 0x8400005405fff440000000000000000000000000) :=
  check 8 9 12 0x17e1167b1191a53f3bacad416f51cde8e053d3d473b8189b87ba3c841228d9da8d16c926e4ed495ac7447eb22b25657d5acc5a59512d74b5fd3caccde3a52c9b8bfa7c2c28d7ef7a0cc421423f3baca456a0a985a4489a7a4f490c2d233b27a4045acf6762a4ad1364f522b585d6592156acd250328c52e4e206bf9b9592975b2a69f0b0bf9b89bad4bf8bc049388d17e999696f2df4b0a97fafc7fa973da4bde8253c4ee0341177a0a4e33cbfa7d2c5ecde3ab3

set_option maxHeartbeats 0 in
private theorem block215 : ClosedState 218 (0x2000000000000000100200042000104000000000000000000000000, 0x8404005405fff440000000000000000000000000) :=
  check 8 8 12 0x113474bd13f1912ba089f898a396d2c15313889114c97a28d6e25f412f31daea07372565490b0c750cdd57ae97a0a13989981a6cc709933d36a92924ce9e97a8e3a1427331c81a8c26d3208539a6d2b4f94f61aa622bf296978a38888112b59147114f8979115fa8450a3244a6c8889544a7d7a2220ff3baca9c4debaa3102475fe1035d4f89b254e67b20628d2a894cb4c5fa3a3fd7a5363e52c8eaa227e6e93b1c99a4e4463ea30731ff1d44aa6922f5270a9a6c7e56ab

set_option maxHeartbeats 0 in
private theorem block216 : ClosedState 218 (0x2000000000000000000200042000105000000000000000000000000, 0x8504005405fff440000000000000000000000000) :=
  check 7 8 10 0xbf14e1ed7f4909b408a32069b10332936890818eebf44a84d2b7292aa8a49ce7a22737116a9056ad503592029ec5c9ecacd29f25e9b85f88b5a9a69222cea444458a8ad502285134905d50aa53e28295d2c9bc4c969332272d051dbe23375a8690e69b5fd656f1d14650885aa57e1cda62fc9bbed1727a5fcac3b943192562de92246fb2da092d0f24ed46d30fe5b89d2233751afc9b90ba4a863a99

set_option maxHeartbeats 0 in
private theorem block217 : ClosedState 218 (0x2000000000000000000200042000104000000000000000000000000, 0x8504005405fff441000000000000000000000000) :=
  check 8 9 12 0x17e9f2ac2844f622bf4fad4488c950a8c07d5a9a53e2d448a8d925ea142454627d7a28c4faf66e2d4ff26f598ed7425b4b192855a9512ad8f2b029e6ea36497b031596987b12f89d05922a32b5263a1566393740d47811494acd36913650889d0445cdc3e8e67555aa622141475474f4bc1335917f2f96c7c5591f1332f51c4c8891d4453255c5c4f6825263a16eb52a6232bada242320fa739bc449ba5b1d5f92f12d97a2d9206945cbc30e8e4453ebf5188ca5a8b0fb9989f0459a53ea9acc4427d574ee22116fb34c756a0a36497b191467d96b1dae91d4ed3d08ed3e5b4b23a8f9119eafe06cf

set_option maxHeartbeats 0 in
private theorem block218 : ClosedState 218 (0x2000000000000000000600042000100040000000000000000000000, 0x8404005405fff444000000000000000000000000) :=
  check 7 8 11 0x1735525d3f3717b2f09bdbe224ed375b8136953fa257a4bc8897b37bbb044de224852f25f495ed6c4b4a4ab3376095d4b6b70b17245c5088f55aa51240427e433717f2b4bccc4be9611aa95265a2b311095a4af66e4bcaca92aecde2613788a7c999492f65e4bd4b9ba2df6cf

set_option maxHeartbeats 0 in
private theorem block219 : ClosedState 218 (0x2000000000000000000210042000100040000000000000000000000, 0x8404405405fff444000000000000000000000000) :=
  check 8 8 15 0xcf0a7679414495c969199d8465ef4da089529c8c95753e834d25b5b9edd42ac9f5987b5559e21653d7f553a8c914f5f9ee752563dca3504be89a6847c2c44966152895b87b678cf4f93734c649ec23e0341d095c9692dad93d15789d050ba6dd72a7d0f79691f9d8cf2de9f09f80c5c5ec0e6e27a85adc9ba16cf20849d4f59d048c9198fceeea1565559f372025acf7a683ea04f7406761f40e6751eea70e660d8d5734cde7a9f01d4f74d55e6f0b1ee9eab741a488fadd412329ba1642e9e8b45c4dc9b9f68b6791f1167dcdc2a69a7d4ba7e675907b29d2b9ba021ef1912e11a97559374fa9c8f88f27c40a5e3208b3da141ed3e9713f219bb3e7a2174d1569da3512b9

set_option maxHeartbeats 0 in
private theorem block220 : ClosedState 218 (0x2000000000000000000200042000100440000000000000000000000, 0x8404415405fff444000000000000000000000000) :=
  check 8 8 11 0x324192f795a27412022dd414488ba7c44e9b2fc2941b684ce5e89acd24b08cf226a0a26da3ed412821fccf26b252204bd55372f2762969197a243265e1172f67bec9da82a39499bc4cbb9619689984ea5e5e75aac7eb3211472164233c26e5eb30732688b33e2656602971ee3dc4e9ee9b6085fc05664ed371169f6795f163048fa825665eb32d2750b345aa23abdcb4860c9eb2a711a12faccdd1611a8b4b8914fb3e925644bb3e6719

set_option maxHeartbeats 0 in
private theorem block221 : ClosedState 218 (0x2000000000000000000200042000100040000000000000000000000, 0x8404415405fff444400000000000000000000000) :=
  check 8 9 14 0x60c0c7ba32690975488540e329117223ea710af712f28e3e2571f7ba5c25c4bcf54e28e3e81b3c159b7cbe9247e062825cc489ee5ef742ace320a789d34cf2024dd9e5bc7dd355d97a26534b329acfb191358c4d92f33ab867ae4914ce76852164659f0325e25f370979bb3c97a6755ac933151555672fa6c7e4242c89d0480a8233e9a2033d5344ad13add072a7d19e4e881b4ca4a067b8f94119f4989d6418c55d35123dd2e11af742d66117492749767a465ac9

set_option maxHeartbeats 0 in
private theorem block222 : ClosedState 218 (0x2000000000004000000200042000100000004000000000000000000, 0x8404005405fff444040000000000000000000000) :=
  check 8 8 12 0x2fc939a6156a929e27e5ed344937112bd4ec2c4e8cf0d34da7e6ea7ccc566822fc5fb06233d103a0a224f45097a9d99cac5e94912e51d16bd28e08b4bc866f1126ea4a22a967bec0b94e92b4484bd658331172206d3182b7acc857a26c9b8c19e9370bad5e634909960cad12bf88c7c1824f91727e6e97d64a4ae32d5e959a089db3c5053d5266efb1525253e8faac4f5722d337acafe2205ec5d7e2f65e891375192fac89dae4b7156c7156a94485ecbd2f4d0889727b0974faf5f60774ca7cacd3da64b511264abadd7ec104bcbc5192f375f85ecbc5e953377db3e3b01

set_option maxHeartbeats 0 in
private theorem block223 : ClosedState 218 (0x2000000000004000000200042000100000000040000000000000000, 0x8404005405fff444040004000000000000000000) :=
  check 8 8 11 0x17a9f13e26d922e4508a14fafe2213653d652bada242fd325e8bd0f6bf4fa5c1130b0b9468b94ca757e13abd17b0b978b7099444f25354f5ba9c29e22b99ecc42fe6e2665e2749f07b08964cbd669980b1c1c6425984fc84d22cd3317ecf98864c844cacd3a12f90b25110c944497d04bab3808fb16e4fafd12a927a4ea0213d98a9cadc0532097c85131f0a990b3c44855c0899ac92f0da7b5cc059253c3d8a49327b27d131f27a9b92e17d7ecf14127e9a468cf458b929f3d9dc0622a3

set_option maxHeartbeats 0 in
private theorem block224 : ClosedState 218 (0x2000000000004000000200042000100000000000400000000000000, 0x8404005405fff444040004040000000000000000) :=
  check 8 9 10 0x44a5c8fa844b94213ec144b4c638b3609473255213e59b067a4646092f54cc42ae923fe5f1d3c84bca998c2c4c51d54b3c5493da7899166c126697aa63b015fa344b89745897678a930445a5c98c2c4b89f1cd52cf35888a7c8c8b39baa4548a998c2c31cd315669a7c549824b9ccd25ea9cf2ad1315f89e97b018b85f97b332631f9584052f1920633d5954c7430498c7606992822074d3e8bd2f71facb26429d

set_option maxHeartbeats 0 in
private theorem block225 : ClosedState 218 (0x2000000000004000000200042000100000000000000000000000000, 0x8404005405fff444040004040400000000000000) :=
  check 7 9 11 0x9f0814bc04818e225d7209981cc61612e4fc86028926226f012623ec80a8e8baca26421170114209e8b4ad2e8997b048088eb3c88c7e6223f51203172632b9785cc4425ec72a6630b23a81b3c117add44a98ec057e8d22217b21ac88dbc8474d25ea9c47546cfa8ab499881ae497aa63a56481d053233ca694d81943216488f2067b0b998a249091f5c8acc8602972564c5410835990b057a9d

set_option maxHeartbeats 0 in
private theorem block226 : ClosedState 218 (0x2000000000000000000200042000100000000000000000000000000, 0x4008404005405fff444040000000000000000000000) :=
  check 8 8 14 0x405315e85ecc413ad385a031da58958cf9894d80c742744bc045a6568969af489947808f7156894058e2350154c465a23a1fe222f5114b899c44a3a66bda6c0451e22cf7d8acc042576d5fbdc8890b223013c87ba03491ee80aa52e2af1d245134d09d99840da74f4be1630c4c8a927454c46aebf7bcc68214d24448a269214985b4c9d98af425f4996a6e34caecde1626ea7cc6664ccbed245be929dd2c0b760a357b37034aa6c222c60a9f6b242b7a4cb6031d22680a7a2931d0cf5f95650d345669a8b84fc76930113e5e854a6c5f136b716e3d8e57e56cb7a2f4d1b55689172a7ab62370227ec616ebf285833d9b93d22c96d1c3289f22d2f372a41fc8929347998b1d649ec5e6f017dc470a95

set_option maxHeartbeats 0 in
private theorem block227 : ClosedState 218 (0x2000000000000000004200002000100000000000000000000000000, 0x8000005445fff440000000000000000000000000) :=
  check 8 9 13 0x14a29b2d5fb148f93d1596495958ced1da785fcdc4d96d5670f4f91835a2c949623da3aa310b9b937aa9392b291a3e9e9b529270a55fcdc9ba831f59ad429632a09414e87facc7f93f235e8a694d90c64519594f8295374d81b157e07958d6529277210a5276b1ac94b948b3a0c0d6af70913265a51e421932d40d8a4b58725a14f4f81ad4b4a06c39371625ad3ccebd91b4c53e820f659a74528a5a6b166e1634114aa0b165ac7

set_option maxHeartbeats 0 in
private theorem block228 : ClosedState 218 (0x2000000000000000000600002000100000000000000000000000000, 0x8004005445fff440000000000000000000000000) :=
  check 8 9 11 0x2753e7312d0994e9535d6285ea549ea3ca49529f5ac8c2652717e9f4ea5c48eae16b3d8b92d14a17ea596aa4a5a461796794aa95265ab5a7c0c13b510a32ad3240d3a54cb6460bf54d5481c8440d294e83fa65532d5292315293a9429f23aec44a794b035ab1c25d124b46987f46a652a40ca796da4cb42a65e4cef620651a342751abfa894f0bf3fd265b555290309f6994b4dd7f3b0f246a6653cd3297239dd44ae8678994fc8d6b44c2faa391cbe932d6283d9445b94b29159276b9aec444b59e52d2da7c0c4bc45a744e92d93a5c566429544af56ac1

set_option maxHeartbeats 0 in
private theorem block229 : ClosedState 218 (0x2000000000000000040200002000104000000000000000000000000, 0x8004405445fff440000000000000000000000000) :=
  check 7 8 9 0x18658828e96c146ca4a3aff411922a469b27022dcd32f5234d02a54ac714a898a597b065231c63cbc48bdd630b742852a2d5313a6849dee28e5e5bc8e834929ea59372d61536d9dd3cbad1e2247ca5d1e5247c3de6f3b1464888b52d3e9b03

set_option maxHeartbeats 0 in
private theorem block230 : ClosedState 218 (0x2000000000000000040200002000100000000000000000000000000, 0x8004405445fff444000000000000000000000000) :=
  check 8 9 12 0xcfab94f3db24558f74f8cf29e3dd13add0592183291039cd051a2921ee06cf58e54609ee3069251e0651cf740e822dcc728f032b6bad05636d2663069222c972de062fcf740e829108548d3b3d9030a963cbefa4f460c2c4598349296a394b08b8593b3dd54da51d27a4c0e5222c4f6aaa79ee22a50bf52c26d6347b88b117ea58888fce4c9a092712e9513645a944bd4a11e9709759c9d92234b8d4413eb3a0c9e92117118cad5ee2741129f5f8974ed6285081a3cbf2669f91ad49194d29723a48b4c8e4e0ab48a256e264a7cce7695698d313a6b2426529244e22b52422329b4ea94448a54ca5582bd

set_option maxHeartbeats 0 in
private theorem block231 : ClosedState 218 (0x2000000000000000000200002000100000000000000000000000000, 0x8044405445fff440000000000000000000000000) :=
  check 0 4 0 0x0

set_option maxHeartbeats 0 in
private theorem block232 : ClosedState 218 (0x2000000000000000000280042000005000000000000000000000000, 0x8000000005fff540000000000000000000000000) :=
  check 7 8 10 0x25440a6c2bd6a8b0fb40ca50b12a103594d92d1f6af45c7497a7a1fe9e17e97d2422e974f958af1223f936bf26e4da860288a945657e50826ca33f8a345c063a26e08b81cde035914e999331774d8fb51cdedf3d88a7c284fe254874f8ad8febf2230d10e4461a4b05727cfe0eca931bed461dc7fa8c7d8776993c5484fbb9fd3652c5ce6ea128e1e4a13fbed1699

set_option maxHeartbeats 0 in
private theorem block233 : ClosedState 218 (0x2000000000000000000280042000004000000000000000000000000, 0x8000000005fff541000000000000000000000000) :=
  check 8 8 11 0x15b2fd0d1422ad5e4bcaf4597c2b228d9373938b9324ac9595fd245fab34199864afe5f011564ac57bed0228349283254ad93291465595917f5b999f60a93f93ebf95c444594b4b495d469e15ba4cbc116bd2865f4b081d664a2863b378089ba8c51cf43f886a8c45aa65ac3057cf5429f88a948687dd262a2bd020ab22d5e715e88110297a84b90af5ccae524f428d9250a947d9a6990a7afc64cf69a17e952ac2fcab4a952a3add043ed270a6a8e7b37b794d4ac5096fa6cde669f888a1146991415794186aae1289

set_option maxHeartbeats 0 in
private theorem block234 : ClosedState 218 (0x2000000000000000800200242000004000000000000000000000000, 0x8000080005fff540000000000000000000000000) :=
  check 7 9 10 0x28d3f512cb4714e4ec51d664b012b3112a247e8e51d598085460b4f88ddc27e3229ea505ae16b29f8285bca7d967a0818cad6b29f07da78aba7c952174facafe22c1152153114054a2a5920fe5190585d3d161ec50a7c8c8a382d74325471f1924660a28488a967b4f53812240d65829f3242fd12159a4840dbe32c14f993115ad3426d3e27e9650826e16995357f31

set_option maxHeartbeats 0 in
private theorem block235 : ClosedState 218 (0x2000000000000000000200242000004000000000000000000000000, 0x8800080005fff540000000000000000000000000) :=
  check 8 9 13 0x4ee52888ff4454216f470f73b64a8c53e764ed4f92851e529b8f88fad4478f74795c1464882a622867b4f4594f172146cf9495753e233d5adcc1724c89f2e54a92cc69e27e7625301a394f16a53a5a13226ca7529d6574724b3b828a726288a8429f253d88f1293ca8586a529e4d8c153a64888994aa7e7ad304d89b61cc444435a653e2631161cf6ae535014ac88cf423aa310b4da33594c97b15580d352b61cc69ebf142968a330d49c58518f72929e62958a7a3835cec0a3649ae77010a72569f69835b057e27c30616bfaccc69f4b

set_option maxHeartbeats 0 in
private theorem block236 : ClosedState 218 (0x2000000000000000120200042000004000000000000000000000000, 0x8000080205fff540000000000000000000000000) :=
  check 7 6 10 0x44c53d172d2263fd4e534add065b4b0a74258e113a0909a5bfd1f54aac22255a658e47c424a52652a9b16bab88710e4dd6cce53cfec35486393e990a52652a9b60afc252a5a593d4a63e3045e91f0cea750a965ed3

set_option maxHeartbeats 0 in
private theorem block237 : ClosedState 218 (0x2000000000000000020200042000005000000000000000000000000, 0x8100080205fff540000000000000000000000000) :=
  check 7 8 10 0x509f63ed7f4d0d3454a9a6cbc82a4e2fd531110e2bd16284bf1058aa974f4a857a2d532927a3ed2a4b5051f6af45adc969ee29cb7a5a5e7fa3e1529b12a639ed7e9914e7da822263ed729bd3541828b723b338493744c9baae8acf6229f

set_option maxHeartbeats 0 in
private theorem block238 : ClosedState 218 (0x2000000000000000020200042000004000000000000000000000000, 0x8100080205fff541000000000000000000000000) :=
  check 8 9 13 0x12717b1928ea5aa22ae5215e9ea142d5569bc9e22b911629c3ed0a44e4eaf5eb24a896e1531313e5496e296bd488bda8ae6321a655a145ac9c9392789a841567d5faa62252c44d5e4bcbf7daf5920faaf28244612d3089af41fd6a958889512a991a6545415faf6128517a286522f47faae134b21226f412971d0a1a5ca484a3a89c4556a9ada2450951978bd29c4169f492e751a68b73245ad572dd51a78bf3265ea19487d9ec34e3e3ee9f4915209f82a674da784a952c3a3afc69cf6231517289a963ded2828b2d465e4dc47d42b912231d4b50a9c2bc97c562751a6853845a8572c71922454bb0aa6522fc57c7c2bdf631d7f4f15f27033a6cea524c389aa622a5

set_option maxHeartbeats 0 in
private theorem block239 : ClosedState 218 (0x200000000000000000020404200000c000000000000000000000000, 0x8020080205fff540000000000000000000000000) :=
  check 6 7 8 0x8f69ae44c572890f61568ccc4a3851afceec1a0a64524a99ba5a2e453d3662116c127629e9b318ca945c8b92666226ebf2ad5311

set_option maxHeartbeats 0 in
private theorem block240 : ClosedState 218 (0x200000000004000000020004200000c000000000000000000000000, 0x8020084205fff540000000000000000000000000) :=
  check 7 8 9 0x4ec2055ec12843066e4bd37848bf286631d11d8a9294c542ab0818c82865f198a8b91a67fab34f98af45f8ab2fd3e28c7f1469f1feab1febf3d9311a628d7e7717e2fe8ea160a642864a34c4c916a10a71955969ae6621528125e14e8b57b04a8cc44793751d1626e8b978bf4fa8632a5

set_option maxHeartbeats 0 in
private theorem block241 : ClosedState 218 (0x200000000000000000020004200000c000000000000000000000000, 0x40008020084205fff540000000000000000000000000) :=
  check 8 8 12 0x50c042e662ff1a653e028122b050bf9885fa24a99b889ad64f11109478952253e0a73cae4f62bc4488f0ba9f8aa8516bd2124dd190a3979fe10ea327ca41dcf2a926e53df7276093713e2247710a7b51afc4f8ff518772228942b4e62990fb6093229c57c9cf2129a3bed250f699089359e54627d2f25e531dc97a548590b8aa1c9792f3ec579ee4e794592525298d3c7d8a7224264a1a7b066221ca78cd2da6a50266032d28329a383da65099b93114254854c466337159bfc9d3e25a22b4194d1c85aae44e8f2757929213312523dd1dfeab

set_option maxHeartbeats 0 in
private theorem block242 : ClosedState 218 (0x2000000000000000000204042000004000000200000000000000000, 0x8020080205fff548000000000000000000000000) :=
  check 7 9 11 0x294a7a8cbd1015754626c654443291ea55484265e52aa57b37067dfe8e2a4aea8d731419da5b4ba796c324852c6232a3d648954c466e2031519ea90a322553112dad49e94d4f4a0895052d1eb2a988cb69e2f45a8cf2669f54c466e2f4608c13c9924f14d8090199abe5efb0a9a3888d5d3e4b489d1d5eab

set_option maxHeartbeats 0 in
private theorem block243 : ClosedState 218 (0x2000000000000000000204042000004000080000000000000000000, 0x8020080205fff548000000200000000000000000) :=
  check 7 8 11 0x8088539901225f622556a92e4b717e55c57546bf07f1cd6e1eebf3bb06829914d8094d11fa6a8d7e465a6a50a34c88114f7da9420512504a5a49a58229ab1cdc53d5c2e66e1599bad49bae59e1f612afb12abfa7cf5836f3985fcc451a650a2d44d8b5244e6bf16a1cd7e3ecb551899cc556754ed5311

set_option maxHeartbeats 0 in
private theorem block244 : ClosedState 218 (0x2000000000000000000204042000004000000000000000000000000, 0x8020080205fff548000080200000000000000000) :=
  check 8 8 14 0xa35cc216a690ba0d3c88a8228eff47479250ae3068f4115248a9ec33992511f2834751a54f6bf15e2b77fa384b68f198faac26e5a152609cd7e30533a7864a8c60a6c51a1e5efb2662634d12d64d069e262a515e4daf65ed30cf51ae623c4391ea911e2dd2a28c8954c456a4b457cf496a768714e51c7c578c152cbda626c4dd3c6094a26d7b2f7d861cb44b55221c51d532d88ad451826622409ed2f5acdc26c2a6227f968519fe9e26c3254d07bb78a9adc44fea39b89b14aa397beca7a5e4bd5e51b4f1e63042abcf630c30d52a50f69951856eff472331f558bd53da6136cf19e56d4754a674f0a94d8a5518a557cbdf607f51c045cc649d8af15ebf9785fc045fcbecabd1a6262a98c9017dd3469952146a9152ab4c9477dc471e77

set_option maxHeartbeats 0 in
private theorem block245 : ClosedState 218 (0x2000000000000000000200042000004000000000000000000000000, 0x8020084205fff548000000000000000000000000) :=
  check 8 9 12 0x38a14e650a7c28450bee5e26239c9448a2223cff1312333367c44e69f5fa6c44d12232692029b123152959244c3c94b2f7da2c224f74d87bc951e11ebf11ea50fb38a24ee0e31523c894f844a7d16ab11e424bf1372f4289531826e9f31098c2556893b83ba643ee321ce224251198a4448c1484a553ed312764a124cca7c9c4cd162668b64cbdf624a7b085489dd7e454998c997bed096983b8fb44d132708b6494180cb48f97e7bccd56af

set_option maxHeartbeats 0 in
private theorem block246 : ClosedState 218 (0x2000000000000000000280102000004000000000000000000000000, 0x8000000045fff540000000000000000000000000) :=
  check 8 8 15 0x15b2a34f15e6388d2f69f7317e2f5425bd2458d49b089d2e6bda7c9c918b128361a58fb2946982858f4d7dac42f6e6534bd698b11434d7dd645897aa0d2e9f3922211741a4850b4c34d434117fa4c8d365fcbad04ac96f55283632835b5fccc52458d3d922fc5ed3eb217b750bad3d7ac7a0cc4236825e83254f45a84bda584dabd7f2f0a32369a2970916e5351b15a08a7c8cc13b845aac13e7f8ab4d7a14151aa42969f392de5466ed317ec188855d1c14b59a78bd11eb1304a5a5ce4ad8bfa0ccc2949b5f9f72f57c342967248c9197ea7dec4f956a79412657ec75e85357e546474f0d3a7ce44e551ac85ad653629b515fcde0725053ee74b4c5330a32d6972f8a881a6697d5427d174b0b74d84f9529b50cdd82266bf14f978a3a5d454b1d

set_option maxHeartbeats 0 in
private theorem block247 : ClosedState 218 (0x2000000000000000000200302000004000020000000000000000000, 0x8000080045fff540000000000000000000000000) :=
  check 7 8 13 0x14e8fa775729a534c92226086da6aaabf0c1ac8a7a6b4c2a5625193a1523f11a9f53c8e6211650c64d3163599c8326d30b05ac957e0cea7698324c6af1a69f91d6452bde774f0b1142a5479694eca7cb5a62932d0b5c385ad8e5b4f91d1c4f8b12d6b27b8b2b05232ba58d8684cc4a7d357e222c1165988a92754af796864a747b858d64db3103f16a58a7d4e7bc8c4e8bf54a964b37

set_option maxHeartbeats 0 in
private theorem block248 : ClosedState 218 (0x2000000000000000000200302000004000000000020000000000000, 0x8000080045fff540000020000000000000000000) :=
  check 8 8 13 0x324a398c698fc34cc6274f6653f8a9116b567a9c11a2648eaa4aeb527696b248484296d6a4c50d649944c8648c99695d1625a6d29f4d46c659e13a22c9d32b241f93a2c4cab53fa8c5192d4749923ab1246476964e454cb43dd85624c9945899e8aa5b195a89969a3c45546454556232d018fa7c8ec34b9dc74ca2b3254b4a7c46324644c9158c9115aa8d1a9f0999b898d5c4456a475234c8c911a2353eb52468ca667611e9f536634f4dd46bf

set_option maxHeartbeats 0 in
private theorem block249 : ClosedState 218 (0x2000000000000000000200302000004000000000000000000000000, 0x8000080045fff540000020000020000000000000) :=
  check 7 9 12 0x1594ec456b34715928e331f2333708f48e6ebf24e2de8f032a8cfe96afe6f8b14e14f9cc54a7abcf612a990da1d52a29b4f133314dd7e7f19e5a96c2345f5a94b12a4c9934f2394f4b54d9b9ed460c69f18e24e246b54e69eb1578992d44296aa10d33ba553e7b1924754d0a79189929d933103eb3cb629e9b39a792da591f29ea6cb66ea32ae4b64e29c4e69aaf27e9e16a9f9ba2c1773

set_option maxHeartbeats 0 in
private theorem block250 : ClosedState 218 (0x200000000000000000020410200000c000000000000000000000000, 0x8000080245fff540000000000000000000000000) :=
  check 8 8 11 0x266b51324c4f6bf0a52d429552ab5784256247c8c529325069215323296c72d05321c6b55ccd7f471595a8a0aa6fe23c7f10e6b28c2150eab0992d6961e50a7b5fcdca08b110a651328b5a8854242156a7514a1dd32a35fcbc4791623c5fa44f62444aa1c4a93915f15479ec3d8fb4291ea35888b0f248c429e57e07fa5c8d1e7b4c885153111a65d0d39ca236b0d62d4b68f4f869264969d4968969ecf35d14e9f20a1ecf2af558af0acce51545bec4f9153dafc4393257aad4b4f

set_option maxHeartbeats 0 in
private theorem block251 : ClosedState 218 (0x200000000000010000020010200000c000000000000000000000000, 0x8000084245fff540000000000000000000000000) :=
  check 8 8 12 0x26f5d16a9ba5e1434da7ce482941416ba53d3124f411162c450d069e4cd7e715e94f17e0fbac95958a869f330a1a7ce69b152ea5064e306da2c45e858d3e0b151c9274bc4f90e133473d89f55d3c414506b74ba78a1979dc455f626546214a3b19414a6da98afe461055894d12305a7d1c3a9334f88aaa5567d25e3dc852a64698a65fe48ca794f3bce4a3c542469e51c45d3e2a54d3454a4e0f67f17ea925f27a7ca54b2d10baba5e16b55c542adee5b25a1ef2d8a92f54d369e3fca5c9d2f060abc29556ff2d8c10ab96aa69b4f3b8b52642d65a98a9b4f09951cbc60a5a304429ed6a84cdd7f1d

set_option maxHeartbeats 0 in
private theorem block252 : ClosedState 218 (0x200000000000000000020010200000c000000000000000000000000, 0x108000084245fff540000000000000000000000000) :=
  check 8 8 13 0x2fcac84fcdd6a27d7f1d17e23d4617ec14c851cee4550ebf558c11834f099d5e9f1d10246448ce60a6d4fa84ad8853f94f8a83c90a6d5188f1055a9393689cd1e16913d8829b447517151ed5653c4cd163da053eaf22a094ad6dabf17e4a6db4f5881ed46bf4c95b5cca3aac93a7c56ca0a536da3afc4a48eaa5562629287da6a3aa929729588a30ee429054a68e7b4cd3e463050523aab07b4a8774a55610aab4653e4cd471824890a7d51ac499905a38a7aac99a8e4652d4f50662997fcb4ab9592af33a789d0c69f2129b93e82a3c42aac98a2cda1629f1220ca7f24a5d4f9250b69547b4c246854faac8aa122128f4889f4cafcf6bd

set_option maxHeartbeats 0 in
private theorem block253 : ClosedState 218 (0x2000000000000000000204102000004000000200000000000000000, 0x8000080245fff548000000000000000000000000) :=
  check 7 7 10 0x14a9109dce54a9d08f1533114e5a25ea6d3e2ac90659b8b93262ab529ea393e22a89d1d5eab13233eae2f492b24cf57c249b911a383b94d57a965e4456a26f4d14a14a6925e774ccb451e5e25e9b4466e5342965f2d15e4fa973b2d711a7ce60ac1

set_option maxHeartbeats 0 in
private theorem block254 : ClosedState 218 (0x2000000000000000000204102000004000000000800000000000000, 0x8000080245fff548000000200000000000000000) :=
  check 7 8 9 0x29452a4452a745193a264c354afc132a3274f62744465aa952aac1628f3d897bed9f090a0c26960f24252d98ac4da216af3d9398fb4c2a57e8e94a476124bc7f1479689fa592f1474b9cc1423a9d51afd325354b07f4d93909996afd47471460f6a557cbdf6c1

set_option maxHeartbeats 0 in
private theorem block255 : ClosedState 218 (0x2000000000000000000204102000004000000000000000000000000, 0x8000080245fff548000000200800000000000000) :=
  check 8 8 14 0xa32e628cd38f854c8cfb978d307b48abc97a3ca761023a8ee60fea37d88f69d3c47897c8d5e2bc3992357cbd8223c5adcdee9b11e1a68f5783f8d347aa4608fbacce45794773329152a4d3065254fea3146b708aad5ee69a3c91923519a6afa78b5122438b547a8c8490991abd378f1364ed37277155a9330a94dcdd560b5a4a445189d98a64298a5204d64dd1523ce6a95f94b1325a846cbc2960a5793988d3df6652fc9793229f115a897bec995f9ec4de0a9784bdf6735f93906342a656a23a25f337d9a431a651a9b60853e824be3ab508aadd6b572f44ce5eaf848a92765d17a55e764c42dced036b14e4094b54a3c2129cac43991f4ba7888ac536444222c14ddac2a5368f5fcdc8a95227311c0c7da69f

set_option maxHeartbeats 0 in
private theorem block256 : ClosedState 218 (0x2000000000000000000200102000004000000000000000000000000, 0x8000084245fff548000000000000000000000000) :=
  check 7 8 10 0x1934d0a12ad1f2325a50c745089b2ad3e2ad1715048a6cc99182a5567d3b899aad3e296c906d8aaad1650458c7612af15e4e496cc45485fd054b9694f82c8cee4544ee2aff2ab2313b8a899c56222a646bf0fe22b331367f91a553ed3

set_option maxHeartbeats 0 in
private theorem block257 : ClosedState 218 (0x2000000000000000000200002000004000000000000000000000000, 0x8000000145fff540000000000000000000000000) :=
  check 8 10 12 0x28c8483aa8d4e9114f538b51225aabcf607b57a453681053e925b6794b57a2c4ee4e19f0b27351a7a6f250a18aa8e2d66e02be5ab53db3e531f0a714e8b8c8a71228b47c4467a92c241ed228f8459369192c0d5e13a4dabc929fc4898c8f83da464a123254dc0da6bd2c251e22116399a615eb0d3e0691968c313a29cacd35228b096d6ec297b4c9b93b15e58d1d59a7c0e730d029d16cf8183fd4e4dcff03889092735b2b6c325ab10a5454a73fc7c5ecbda6157392d5ee4e4224e6455363dc0c27492a449b12f9ca96c242622bd05a922716793928f091f65ce0511bb884d5ca4d3c15739a7ddc42557473d90997a2d5f2b

set_option maxHeartbeats 0 in
private theorem block258 : ClosedState 218 (0x2000000000000000080200402000010000010000000000000000000, 0x8000000005fff544000000000000000000000000) :=
  check 8 7 13 0x3044d90a9507b94c9726cf6bd22642c7e8d6f75288692b0b21b0160a2c0a1aea9e32574b90f6a71820e373ae9862bd170d8594b14ec1147230bd9ca4260c35ee524a4d3e02c71826386093e6e5f90d8090d4f428e6f1926f4f7b89712ea1172465ee856189518265378972150107ea150ef7358a516a909fab94483f4deaf09ac9d42952122127e9bd5ebd53acc2cc7ea847e9a73d5382ce335d0d3aed3e3e4f4aec64297297ed3def2b

set_option maxHeartbeats 0 in
private theorem block259 : ClosedState 218 (0x2000000000000000000202402000010000010000000000000000000, 0x8080000005fff544000000000000000000000000) :=
  check 7 7 11 0x2327b21a81a2cc718e47e072912e45869dfd8e4e457633378188b31d5747103a794f28f2186da453d1f6982ae6ebf63d6c08b52d74bd31c5298e15e7b5ea9e322fca3c860226c2fa6a5853d206639be767b09cd3d2a8b13a9186b048f94f1039bc7cf60bf371220beaf31d0abf16aaba388b5b886a3e608c1329d4369fa5a9828918247cfd57a9cdeb3

set_option maxHeartbeats 0 in
private theorem block260 : ClosedState 218 (0x2000000000000000000200402000012000010000000000000000000, 0x8080002005fff544000000000000000000000000) :=
  check 6 6 10 0xb3182a12aea78c10ff60a5542256ff819254ad3b2916631cfe242c150c049394f22c5f8a75269eb38c94f17f3586bdc4dd8212169a949ea6ec14a8b50755aa5d671f

set_option maxHeartbeats 0 in
private theorem block261 : ClosedState 218 (0x2000000000000000000200402000010000010000000000000000000, 0x8080002005fff546000000000000000000000000) :=
  check 8 8 13 0x95b04fd23249e5a31da656583011669b89ec6527bf8915a91917ec1a7bdc09753a758234eb71f21a4f6fe2432b31cd3ad85aa24484fd57a9d661fa652544a9549109550c25826f10d6090d40cc7a78c74797e2545face3e870af808639c5ee40d5b8f8c1243012baadc7c28569aebdd7a05fb1e6f010bf9ba72f727aadc7f0615ec12c6adc7c4a93db495747eb6f79a90147c7b8b38f8a7bdd1f2333dc2b047bda6763042ccc742c04a791ef71ee2cc9560c7d0e18e24b011671f90a073b7fe248088fd1c63cdc9ba6e424dc8fc960640c8189d60a7aa715e9ba430118e9594f9ca7af7053a5e569e852b066f1f8c863825d4f5d958abaa91f92d1c51955147190978cd1e073723e57cf5fa15e53e5b01057d1e028fc842e52d8fc0da777

set_option maxHeartbeats 0 in
private theorem block262 : ClosedState 218 (0x2000000000000000080200402000010008000000000000000000000, 0x8000000005fff544000010000000000000000000) :=
  check 8 7 12 0x12114f69a744e84ec24f64251f1197ea9d36bd2ba9ca2633c5ca757b2b12b4042ba8f8c89d84c2c244e2a4a5652e9ef70fa47a9cf60f6a751b1c2a2fd508fd489494d89726c4d9bc3de467b146cf1722e69e895a81c4f64db3e1219c19cf66f2449753acc53e021bc80a6c4369e89858b91722e4c35d14b4886f5c90d80d3dee4243f50929a5c3a86d528b57d90d4ad2e4b5392b285492930124216b5d4845754a53af6320fb5d2f53595d2c8494795a5c5250da7bed9e8b

set_option maxHeartbeats 0 in
private theorem block263 : ClosedState 218 (0x2000000000000000000200402000010018000000000000000000000, 0x8080000005fff544000010000000000000000000) :=
  check 6 8 12 0x1227d1a72b0699ecfa9d0913e9234e852a9c4ed4f0d07d14f39a256b4936c0c9d83fe3e4e29e9e18c8ca3c5f92d298bfc589197f5d4ec96c044b693254369e49527959ee8ec7

set_option maxHeartbeats 0 in
private theorem block264 : ClosedState 218 (0x2000000000000000000202402000010008000000000000000000000, 0x8080000005fff544010010000000000000000000) :=
  check 7 6 9 0x1250e617e3b3daf453c93a9f733d94717f4f28e4ee9e814dc0c47892c9c5f8bfc5d1cf649d56c7081a1b4f4da2c9289714ec18fa961fc849ec84a964b9be8e17292ce45fa3e27a48ad6321ec6f5cd242b34b9cc369eb3

set_option maxHeartbeats 0 in
private theorem block265 : ClosedState 218 (0x2000000000000000000200402000010008000002000000000000000, 0x8080002005fff544010010000000000000000000) :=
  check 8 8 12 0x13bbf8958b559a269e4ad0113d93d34fe27660af40fe855093d4dace3e22c2f63f5d53dee6f127a5886cf6ae2032d21a435673da7b3c959252ba17632b55992711e4355b192028aaac8687eae59e9745849c3aafcd3c5d3c4052596dfd8e4e48f8b7c669f3b27a848895583ea9d2e8b19e29e47255ed1c18e93c04818bd4493d3c93da7a9c3057a224a759c7c5a8bd31d4ea7bdcde47d2513593d2c84aa25cc93cad175725a544f24352b3ef374f67e2486a5627b57ae92b8f92534c609a73d232559a739a7884ae4bf93da7c8c4598e4da56ab27ab188b2569cc0ef240caacae12972024457f8c92d9092947e075124a4f49d256a74bbf4173038fb4e8f77

set_option maxHeartbeats 0 in
private theorem block266 : ClosedState 218 (0x2000000000000000000200402000010008000000000000000000000, 0x8080002005fff544010010002000000000000000) :=
  check 7 10 11 0x28c449cc2762a3ed461bd56c719e19e7d0fd39a24888fab95aa2c48488c9d72194609bd5ab320251c53c9e7227b572729ec9c968c19ed3c4ae4e14ecf8c88f24e7eae52e22557474594b21233d03a7c8c194fe53ace4a1fc4ba9c47d034d89b4591f1fca7599be76bd13633e9669890b4ca7c657292863c047ec965a21a92d1c52cd38ca1a27547454d35ca4b4f9c9394ae7b77

set_option maxHeartbeats 0 in
private theorem block267 : ClosedState 218 (0x2000000000000100000200402000018000000000000000000000000, 0x8000000005fff544008010000000000000000000) :=
  check 7 8 12 0x4b486a333b4dc588b312342ac64abf2564667225492ab4f64e4ad4b5621a689cb6aeff2020a18ccae2a23c48c5480b4c23cfa232a75e87d56d4451837a3d4efd1fa8c92d80e24f60eaf710152915569fc488fd508957fa9d8624aab2724965a870b6539fc11ead8a9159cc6450891ad4fa9692d56d45634f0a78ca763f47ec4c5aceef25453928e53b4ca8bf69f2f

set_option maxHeartbeats 0 in
private theorem block268 : ClosedState 218 (0x2000000000000100000200402000010000000000000000000000000, 0x8000000005fff54c008010000000000000000000) :=
  check 8 8 13 0x21cc32cc455728b186950fb9799e2e4ad14a569eca7b0e064dca71ee53cbd66fd11e12290d94c314659d8c599164bc55acea34f8c8b7a3d2f2a2c39a8246a34f08ad3e328b8587da2444d8d2f067a46320cf48d9512bd27a0df4f1224dd471f5c867cdd4fc487f6189d93b4bc7e162e65eb37e9372aea3885cd525b1b3c9590ba394d9b8c326eb326ec71f21a7e93947c4088b489be334f81ad4485572734f61829539a7c35624049ac7c2174f9c9011f72f24b1f90a547d8973189722a9b3faf6f6574abb0c9c896ac62a4557b4f9582e4b7a3c7c8fa4aff089246910fa33ce54e454814dd3e06d3

set_option maxHeartbeats 0 in
private theorem block269 : ClosedState 218 (0x2000000000000000000204402000010000000000040000000000000, 0x108000000005fff544008010000000000000000000) :=
  check 7 7 10 0x464304d3aec843061653def39182ad96e69852a2ca3b1cd38093d16a8925ea3cd4b79ccb42d49d1665b8912ce32c107d4e92ad3ae85769b19186d34bc7c5893d4e56a24445a95821ee8fb0e6a23e58a556e69c4442e8e9da6e29e90a6a9da9c14685962a5aecde3233d4f8885883052ab3116a785d3e7303

set_option maxHeartbeats 0 in
private theorem block270 : ClosedState 218 (0x2000000000000000000200502000010000000000040000000000000, 0x108000004005fff544008010000000000000000000) :=
  check 5 8 6 0x50ac449e9f2d17e2d51e42d2796cdc5a8aecde324649dc2c42a958225a9da55a721

set_option maxHeartbeats 0 in
private theorem block271 : ClosedState 218 (0x2000000000000000000300402000010000000000040000000000000, 0x108000004105fff544008010000000000000000000) :=
  check 8 9 14 0x50ac450cbc2d6770327735052b054212e9d8891f622b5598a3891a794f47c444793942d2f458a7aad3aa1639351165a92f2b273270b10b5b08cf5970b2ba39559dbfc0d6d309d3589d3da5e8f1f1a69d89d13a42d6a7d9cd3e0642cb725e2d4e68916a4ed8e8f27a2ce5e31d422ce76971f64b93b4bdfe4ed1e8b5ea9c4e5478494d5a8b0cbe6b1319e0a767a6a8b0246cac145845b3def2b5e885a2c45a12305099aa8c97a9e0be7d53871678909a4ea12ebd2ad12b5598b313a51b2614a2ccfb5d5ac7c51afe064bcbf17e23ec657453a234da7bdc9a98511f77aec2d8f37

set_option maxHeartbeats 0 in
private theorem block272 : ClosedState 218 (0x2000000000000000000200402000010000000000040000000000000, 0x108000104105fff544008010000000000000000000) :=
  check 7 7 11 0x25a94cac1671f618c350847a24b7a1e233528e9b94b28f09959377dc8445529958c123f11217099a9371fb0926e5ebee421871f093c552995b1c45a5226a8b898952cc81a8c51b0e3ec150d5460942888fd18694c7d662b48f91f93ad460a72050a9d83099a96e69af48885fb06124264e186c15b90969a56573d

set_option maxHeartbeats 0 in
private theorem block273 : ClosedState 218 (0x2000000040000000000200402000010000000000000000000000000, 0x108000000005fff544008010000040000000000000) :=
  check 8 8 14 0x10d4ac4852e2f4a15391980a2c809257e92721b4721b4f888a728f21819734441f64a4ec7bc45726921692a0285458959ef0d24f015ead480a5ed315b2332ba5889ceeae20256b4c53a2692bf68e24a9a9257e842c9617475f88b2229cdc44053a488b55988ca02851664446f52a2cb35d2330da7845af4a126b1301bd428b7ba261bd4f191214e90b48c3486c065ec7202539015e9190aab917b0145890a0240622464a3c950d34a2c90a029d88cbdca7b0e22b321a42e4abd0ad5ca1a21739216b78c82969f0b92c0d6a11953c0c4961680af5a613569d1c51e0292814e5c9ee8f2b495fa52d3b8cbfc22afd24b0ba3afc89a0242484a2d7a26b1302cdfaa7a5c6542576772f25a465ee09ca9d3b198a847a4f2d80d3d8e41

set_option maxHeartbeats 0 in
private theorem block274 : ClosedState 218 (0x2000000000000000000200402000018000000000000000000000000, 0x40000108000000005fff544008010000040000000000000) :=
  check 6 9 9 0x27525143392232d02c4f6162b935a76331512e4ea4e97a2211f4f49e5b0110d9a84e8b350a1c8f09d5e8295726150a2e32f71424d4abc265e07ba3dfc8ccd51f0b

set_option maxHeartbeats 0 in
private theorem block275 : ClosedState 218 (0x2000000000000000000200402000010000000000000000000000000, 0x40000108000000005fff54c008010000040000000000000) :=
  check 8 9 12 0x5ea9cc31866785ebf52e8b2024bc849442c6230d48880a1b0b9087304eb3e12971212ae97c252e2dc244df4f1432f39a6d7a21c53bdc86880a9dee792321d50924a5d661214d59e19e7b2026f97af41ed3a1fa7b5385e9ed9ea10e648542212a110153a6d3a1fe67a8453a029b529a516c108f3990347d0b4b8819033ea5c47a5e730de40c634b8ce954d8618d28707bd1e324ecbd97a5c9792f9099d663dc4f5619a86b37af47f8c1445198a84664297222717b838a5c5ea072726e92a06fd679a516b50978f835a3eb112f0b819290c34bc843fd3a23e3ea749229c8fa6d6a6910ba7a3f034a92d09d8f92e7b12e47c2d7ad3

set_option maxHeartbeats 0 in
private theorem block276 : ClosedState 218 (0x20000000000000000002000420000100a0000000000000000000000, 0x8000000405fff544000000000000000000000000) :=
  check 7 7 13 0x5246d26440642bd0235427f8f82aaf603550a1a583fa451b1510e42d16212194d67f048afd0d1acfe4590d494b74b44d1a2422464b0b06548c543ec050aa912940445d130d02073727916a732a4486c251aa3

set_option maxHeartbeats 0 in
private theorem block277 : ClosedState 218 (0x2000000000000000000a00042000010020000000000000000000000, 0x8000000405fff544080000000000000000000000) :=
  check 8 8 12 0x135277132ae16a9753cf42ac5790b9da5e7ab9149ac8acd265f01163566b65767a9593597c841eebfa78aed645cd8c60d3c5ee9f499789712e6797d2112e25d5e90a9cb18c4b0ed62bcbfa7d267a0df4f2de15f6fa7cf52f14627a8d4bc34a4c86771913542e925267a5654d4f405fac9bcae55d256a0be9712f0115b4395b4bbdc4f54956a027f6193d9285aca69f2d0cf2c7652b267c865e0a33dc86769a91927b110b9446ca85d2454ab735b588ca448c8a91533548a8c4baf4a55392f56497c84a6c0c2a335889038c8910f7ae9467b19f2f90a64a696516590d7676ab885d653bb584ef0b65b1d256a1465f8add953b90a664b37

set_option maxHeartbeats 0 in
private theorem block278 : ClosedState 218 (0x2000000000000000000200042000010020000000000008000000000, 0x8000800405fff544080000000000000000000000) :=
  check 7 8 11 0x12f21a9b22c86851d04529c491929fc1bd5e10e6fa7897232bd9782be9e25e5f19496520c637abe7aa71094964e2125b97846a166e25f1925f091bd5e15e7d17e22e328d13790cbd52cf048c54bda089dd066e1522be5f41a793d1533715f4f92c2c0a91530d489728d26e4dd52a5888995e89911a22533191160e2758caa50a10b4f085a794f2ba642ba2c31a5d5ef7

set_option maxHeartbeats 0 in
private theorem block279 : ClosedState 218 (0x2000000000000000000200042000010020000000000000004000000, 0x8000800405fff544080000000000008000000000) :=
  check 8 8 12 0x9731c9da2e2a69eaf18e1ed5f2522e42517519098c90922c6f0f2436129757843a957e4950910e46c5c5e8bd2b349a08bd8bcbcd70110d48a2625f175c91715e4369341b792b25f1726a15f1786d06b64bc1e55e434a32929bd6eb3411462be822bca5116a197c5e024bc56693410af45c5c1ed5e25c579be7612eaf45c36168912e7fb0e2fd2f618bd26aa11535910a28d425f23256e5625c3ea2a85a4bfc46a2a55d2bbaafc5f8634babe821534d3fcaf17e22d5f0d122578574593743cae9ef70ce2573d0a1958ab92d05fe1bca50de22d821bd094baf65e174299e41e4f68924e0de5397a5d5ea7093cdc3799d4e52c8ca1a909044dd2f5cd254a16c4bd0e6710119d0a11a572da2d520f6b52772521218c5fa4a14939512973ba7c0d462a45469f494d4939bd5ecf

set_option maxHeartbeats 0 in
private theorem block280 : ClosedState 218 (0x2000000000000000000200042000010020000000000000000000000, 0x8000800405fff544080000000000008004000000) :=
  check 8 7 13 0xa344d17080cf59e22b4122b137fd5c0bf3d7b88babc9751c9c084a8d6a5722d5e1ecbe036a34f6a70af2935785a2c578526af0b458454baaf53e6cde21442b1c424f6a35f87516af70ea15980d05025f1012d8a7abb0c4f5273e919216b22d5722024053285359bd2f2f24218e8525c29285acc2c2bbdd7e5255d2035522eb7897225178584b8fdee859784f48d529fc17d0a8b07b42a8d9f3709da83152070ba592145495885a0bddfe5045066f01042d666ea7c2c53d373d83f4bbdd7e2428b0f610b0126f2111aa5459bc3388545880a2d1aa929e9ba524a50146a8d9e4dc9ba8c9b94637d3c90a2a4ac25e33417bbfca78f73f91337845d95133dca39bb3c679ee1299687f95d2494915a0c969e2836f26a63c2c2bbdccf9bafc3787

set_option maxHeartbeats 0 in
private theorem block281 : ClosedState 218 (0x2000000000000000000200042000090000000200000000000000000, 0x8000000405fff544020000000000000000000000) :=
  check 8 7 14 0x112173658cbdc15580dcc3a8a52969144973658ccbc9ea6e978af2f64b35137548fb2ca0d36554cdd7a5789b85a953379daf44babe0226ebd1479284eecabd9baa44289b83f97552bd1f62a66e8532c05360e610a6b4bad44b9f6af5c90b12f190b54bccc9bbed1321096d568e2972da781466b44cb4a58a3b5a9e28c51a34d73b8c9270a39dd3e4b032e61bc96a76121aca940b8b943ddca614e304d73d468bd242af1215cc67169727afba3896d64f7277731ee4067a6f3ee9e14b4913654c045490157bec5c977aa880d653bbf90921301b9a5e5e405571522a56b112422bac12e6b54b8b2d25533b0b2c6480a3c80965556429b07bc04d2715483a96a894baf66f0d

set_option maxHeartbeats 0 in
private theorem block282 : ClosedState 218 (0x2000000000000000000240042000010000000200000000000000000, 0x8000000405fff5c4020000000000000000000000) :=
  check 8 8 11 0xfba4c5d47271473b1362b8de2849ac4df6152379a4c34bd1c4d6c61beae26ca71be8e4f44f5477bc671eaf04ad1ec77b863a1af7b989b2e686cf4638d62a656f73793325299d648690da4cf5f6244869f74114e52c042e4d64adee224b95b9866f22e9e91724a48d268224ac72830d9da3e974f2aea78a381a262266f2ae4aff1122be9e10359538a39530d89a5229c29e8214e8d2e57a1726f0a754a5d5f0d22653d732b8c9412825069ebd2e62b3474babca58af0d66fb9c5e032f

set_option maxHeartbeats 0 in
private theorem block283 : ClosedState 218 (0x2000000000000000000200042000011000000200000000000000000, 0x8000040405fff5c4020000000000000000000000) :=
  check 7 7 9 0x25e97292fb0af5a92f52c647d8ff4bd2f3325e4bd4225e9757cf49087f508a1948974de669d1739e93b4865e4bca5cf69f0b1279e8bd29e9652cbd434f61874b1128bcf4de51c42c7d5a8a7529e481a8d5e0d689152266bd4ba6c0a7529a61a2962e5f14e1bc539a4f251abe5f01

set_option maxHeartbeats 0 in
private theorem block284 : ClosedState 218 (0x2000000000000400000200042000010000000200000000000000000, 0x8000040405fff5c5020000000000000000000000) :=
  check 7 8 12 0x4be427da6f331727d851abc57c0e3229497a5e6625c4ba433b2844babe7aa7097a393314661d653da7857952bd1522a454af4548b9c35214babceb552e68b9639087dc86ca8522e484bd2bd0a1370d4b87d11e9d1ad52a597c042af3d2af498985ca7b4b14a52557479593d277372972b292ae9655767773978a549c2958e6f0bd979465758f37a786f0a53e8bbaae8549d12ab11227b412574797a5d5ef7

set_option maxHeartbeats 0 in
private theorem block285 : ClosedState 218 (0x2000000000000000000200042000010000000200000000000000000, 0x408000040405fff5c5020000000000000000000000) :=
  check 8 9 11 0x2748530c44eae44c4dc045aa0285a24a7a3abc8090d2273520216aaf9ed6682436ba4342be1b0184cbc2e5ee53828f215abde26ff15e4ddee4bd25858a1142fb14325948f752453def0d888359a4619bc29e8e618f68f11eaf12d9ba924367b8115e9e88f4da5e0251d3726e57c3451d5f2512ea595f3d11e12eaf12157cf54e121285732f09790a564f627477bc64968891f6a79994f9b8fb1ee851fe57a5e7b11057bee7a2bd038c88940c7ba85722bd0392ca6eea5

set_option maxHeartbeats 0 in
private theorem block286 : ClosedState 218 (0x2000000000000000000240042000018000000000000000000000000, 0x8000000405fff544020000200000000000000000) :=
  check 7 7 11 0x2934715a40d3b4f07dd24af11f4f51c9c93947a78aca9f478c8acd1e4b2917e3dc5f9ee2e34b52d269f2b1277da262af5986cd453cf73d886dfd4f21a34d4f2551cec4ec9dabe1a5542bd4f4115117365a7cac28d722bca0946a153d763211f4f146af0af51c5e032f

set_option maxHeartbeats 0 in
private theorem block287 : ClosedState 218 (0x2000000000000000000200042000018000000000000000000000000, 0x8000040405fff544020000200000000000000000) :=
  check 8 8 13 0x12714f14944d04a7a94295465f8a714a5fa8e9f65348a352c2949925d7a1475d29f4942afcf73729a24aa0afe8e44e4e29452afd4ba7cb44794e5252e4b4971732114e5f88f2bca7a7aa3493d92713257a940ea7b4ca15472f07b1497fc84a7cbe562963292852e9f2b20614f0352c65254e85392f4b8af07b3e9d512b50a3a78bbd1d4f3d9492bca197a96032914790889978852945265e5766e7b5f8bf52d35121504f72f12f4b897c854b5914197cee1a28f2112da3ab2bf92c2c2ac46a9e961f50a4054125b2b52486cd4a09feab26a2aca3a6a1512404538a7a5ad44dc97d2e924ee1b35609211293dcac2666e30d5d90c349693790c0495853d2e5e444a39b857aac538c39787ba7d2eee40511111539b44494eafa6c654af7

set_option maxHeartbeats 0 in
private theorem block288 : ClosedState 218 (0x2000000000000000000200042000010003000000000000000000000, 0x8000000405fff54c020000200000000000000000) :=
  check 6 7 7 0x52c94244ea71129928af496024049b216488a0c96b2bf8ac5ca0937283278c94215e49d2e7d2853b2b

set_option maxHeartbeats 0 in
private theorem block289 : ClosedState 218 (0x2000000000000000000200042000010001200000000000000000000, 0x8000000405fff54c022000200000000000000000) :=
  check 7 7 11 0x2345fc6484ab48fa9c52884a6cb7679f647c8f11f53ab429c9dc3501a38b58fa6d2e2b5010c34da5c53cfefb21a929ee808cf3dd1b37c798c1ae32929258a88580867856a9d1a75c089722a9b1418aa16b22fca12152229ec329e3fcd7250ca1a4653fa6d4b0306511132a96022850d2832512552c062b17

set_option maxHeartbeats 0 in
private theorem block290 : ClosedState 218 (0x2000000000000000000200042000010001000000000000000000000, 0x8000000405fff54c022200200000000000000000) :=
  check 8 9 12 0x1f448afc1ee3f9bd3a2b26f2067d9fc8d2462aa7103378532b4809f4b63ec8d2068ca22acab442a862a8710d3f901468a5389033e88c9645f9c42da0625e8f92e567d3a82ea2b2b50a5c40e3230460cdcae3044663e976184bc56824dc52c35010765066e33e3225c32a9602750fe4662a455034ba84465226792929f0152c957e0fa9d405352ca137399a4c6cf05d268539a55a4dd3a2b509aaa6a3fd6a9713a1fc3fcde1a42c859d4a3a764a1f434995252173b80a96424552114f1921a29e933b0a16094952c5c86a6e2bc84ad29753cae5e9b

set_option maxHeartbeats 0 in
private theorem block291 : ClosedState 218 (0x2000000000000000000200242000010000000010000000000000000, 0x8000000405fff54c021000200000000000000000) :=
  check 6 7 9 0x1250c1a7d044d63ea7b0c50535ab9494d45acae8e5fe763066f2112b0b6875b92b12ba79ac959827b53895bfd2f4b0cfa78894942d65292bfc2868f1f2d8a129c46a2442a769b4b8970b5a6c7e6ea3

set_option maxHeartbeats 0 in
private theorem block292 : ClosedState 218 (0x2000000000000000000200042000010000000010000000000000000, 0x8000000605fff54c021000200000000000000000) :=
  check 8 8 12 0x26c5065ed311e6794ea325ea7aaec08cf1d6ba227354babca394913b4da92a711a11b3d9dd56331f0a325d1e33c751a67316a9757823677010a39dc663e25c8ca34928b5ae84387b4bad6331f232afc798c12f90a33571134ba745ce82f73e92f8fcac3792e224538e2f75591521aa493553a4b214d8ff2671f04b9b5124ecbda64654119e25e3e7b08ca9d2f131194bbdc448da28447abc9b24b773d91346e3cc64bc50a75151364bc5cc7c48bdcf65195af456a021372f5e85ca1c5ca8d42234a3d0414232a34daa314248cbd5e1fcb50fe45546a11369085ab02fb2532727a2de1a546031551abd122429b22a455f60fefb51abd8317

set_option maxHeartbeats 0 in
private theorem block293 : ClosedState 218 (0x2000000000000000000200042000010400000000000000000000000, 0x8000000405fff54c021000210000000000000000) :=
  check 8 9 14 0x405132123c1cd124545062a7397abc9592b4254123f0b9092b97a5c678753882950da7a651234c7bafd1e46456d052e2448f34ca7052c051e509015c84ddee8f2849da9e3233c7344d5a973192528e1726b4b91f0c18fcdd4f218192f1f64bd1f3dca212ef796abc4ca3e4962abf959ec48a164acf64b895d5d1245c4054a651322649ead2844ba4456a14202975784d4c697679015f8bf33e6e0af25d4e232655ad746999f258f9ec5a94216a7516b19122a126875294506775916a2d4d252c654e1826310b99c5e02899084e89753c3429ccf9dd24115489d61a2bc3990a504bf8aa76031714f8fcae5e9b2168f8add1c494aacceb71f9089994f0d28253c65ee484f71eeff24f1f050512713fdee8fcb44255ebf95857c842bca144d044491e5fc2e2eab

set_option maxHeartbeats 0 in
private theorem block294 : ClosedState 218 (0x2000000000000000000200042000010000000000000000000000000, 0x8000000405fff54c421000210000000000000000) :=
  check 6 9 9 0x173011fe0d6a7a7861d3eb2870b9528a3c7dff21095ca44ad863dc854e2741a4dea71374eab43da950ec112ba3a2e5fabc8b8a58994b9ae8e52501a7856a5c4ba66761fcbf0ad53c7e6ea3

set_option maxHeartbeats 0 in
private theorem block295 : ClosedState 218 (0x2000000000000000004200002000010000000000000000000000000, 0x8000000445fff544000000000000000000000000) :=
  check 7 8 12 0x59c84a597a86abc5e80bd5aa56b34f86a2ed323e4ee4e1662754a9b0b558d371f242bf9b852aa4275625e858a6cf62c4bf5785fa96a5549fca695e4ea1aa312314b37232b4abb3bac8baa9c6185ea96338ba5ad69f03147579274dca08a31ad4f4f8194f23291ad42a69e21b4f4ecc493a9e869473fe42a596885a943fd4b1913a09d479ec1fd3b27a7a54a085794a853dafd7ac7

set_option maxHeartbeats 0 in
private theorem block296 : ClosedState 218 (0x2000000000000000040204002000010000000000000000000000000, 0x8004000445fff544000000000000000000000000) :=
  check 7 9 12 0x14108f679673b12f51c9d9826f2652a47afc4ed4a2965e51e069b0bf23d465593b14d16ba8a597d3c5a8955e913275318a93b81adc4b96a12f3d0f29512e2992a51d574da95162aa4dd1c5fcde06141b4cbd3163c2c31d1e8f8b729741262a5cee9ed3

set_option maxHeartbeats 0 in
private theorem block297 : ClosedState 218 (0x2000000000000000040200002000010000000000000000000000000, 0x8004004445fff544000000000000000000000000) :=
  check 8 8 13 0x127a38bf29f19a6b1d0311949f02988bf31c12b4fa08a0d3e8ec322e069d1277b94f49c7bd758e2829da9ef7818d33fc26cf7239092349c7b84a9ed410f6a0c9d674915212f193d885b3e9703059cf5fe34cff48f2b21d4842e9689835a2e5ec70a3ace3251d5210a7d6087faa58f21112a789b225154ec0d4ab5216a587d7b8b1cf4abbdd2329e3dd1b4d0c752852a9a8b99cbc30952166b5226a93e8a7aa66341a48aac2c304554d6639197ba1426cc2b53e8d328e85d552b5d18e858534de8b97cce424dd4f28e9d83eabe9ef7296a3a7626e2d63e9baec841529b4cafe06bd

set_option maxHeartbeats 0 in
private theorem block298 : ClosedState 218 (0x2000000000000000000204002000010000000000000000000000000, 0x8044000445fff544000000000000000000000000) :=
  check 8 10 13 0x25f4f2233129a97a8240e637d17e424a7d242be13419789797ec711552d3d09999574bc4dd3e627528ea78f75795753e62174f714aaf97a2c8985fc864653c7bcc445d76833b098c452a2f43495e90a2ce62473b4c62a454534d64ab049e8b199abe1251c5ab02212bfaacde06254af2761fd1f4a8a49239ead4e610999d545fc8e2ac128f03bdadc549592b35d2433b5a9332932f26698d7497c858e4bca7aba4bd4b312bb3d16a4bc52e16fa276a7a7aa5b2d2d830b2062133d31d1e136bd4cc99abe2e07f8b855d2c2ae9299c552abd089539360f69b2353a29cdf0327a28c9b53858d353d99abe9e254b529b2140e3ed3

set_option maxHeartbeats 0 in
private theorem block299 : ClosedState 218 (0x2000000000000000000200002000010000000000000000000000000, 0x8044004445fff544000000000000000000000000) :=
  check 8 9 11 0x55cff047ac633272822a2bf5ecc48c957a7ccc4f4a55a8a7d358e2973b24efb2267bb023051198a34698f722d1e4ee6365226184a7aa5ee17e47cbf42e26b231c53d8ea998d057b4917e15ebd2334da7947146a68a3a58b915f595ad3e762751f13b4e97aa881fd3b754eda74f98c0c2bca7c0d3a23c5798ebf5e94b2934f04ad3cfe2f55ec19e9735244e97b4f0b128d5e16251abda617aa4d3c44962af60cf64e27a3055b141baabb034e869ab3771a7415ed3e6256c57ab6b72aa9e89b2255e5545ed24b7cf6fed39984ea7b272bc579730b55995e6f459514daf65f17

set_option maxHeartbeats 0 in
private theorem block300 : ClosedState 218 (0x2000000000000000000300002000000000400400000000000000000, 0x8000000005fff554000000000000000000000000) :=
  check 6 9 8 0xc320a8b434525058192b21b11285ee610ee2d45c8ee8b8192b2d4638b65f7b8a5d3e026b21a0a9a6c06069d

set_option maxHeartbeats 0 in
private theorem block301 : ClosedState 218 (0x2000000000000000000300002000000000400000000000000000000, 0x8000000005fff554000000400000000000000000) :=
  check 8 9 13 0x4050d3b8f763a8c8090d3094e9b06b9085cc842a515a6c359e13c097214babc25a854e8b12b5493343494a034996886a749b121266974e886a5d9e8b3b89b1524053a202635395a8b5e9142f936142974589b113116b94bb3cee0f2a707d53a84284ea24297679dd32136458770ee7d21a611d52ecf13647c9797a5d4352ea7a48c5cbc3b8df4f09d4da2d2b99b0c3ee4214f43b1c1be9f03358809dc25d36bd0b2cde1a610c34b9d5ee26c7fa3e9711f4b880a64409014ca5cdebd031a5d7a3fd16a11f61943eccb2122c3ea052eaf538972f4699f66d0de4b8495ea653a7b1a65ea024f4a14592f40490cf5f61f6204771d52d12f2f61835ae516cf0d3ac8d32e6225e88727b1150a9e921f651916755794f524616935929290854c86b33b0a7097a8bde1a95c46669f

set_option maxHeartbeats 0 in
private theorem block302 : ClosedState 218 (0x2000000000000000100200002000000000400000000000000000000, 0x8000100005fff554000000000000000000000000) :=
  check 7 9 11 0x28481a8c2f53a40c81cf4949432f539150a153cbc85881ae53a2075953d3e96d320626e6647ca7a3e9912f336984ca5c2425380a9c3dd7f3550cdc5657a4f62252e92293012934d293119b89ed364e129a5a84284329428b80af65efb0995fa4e8f8a6afe9e47c5ea3ea7aa52723e93c2cfe195514f59e4754d2653a42c17f2154ccc4461a1a6c32b30b4aa672b2d

set_option maxHeartbeats 0 in
private theorem block303 : ClosedState 218 (0x2000000000000000000200102000000000400000000000000000000, 0x8100100005fff554000000000000000000000000) :=
  check 8 8 12 0x1490bd4369a22e932f242a4ccc2b36f8ba424e8a3a5d27b4cf4a7a7a27c3fa2d4225c3fa657a12150cf451a9ea4cbdf6244a7c0c6389f509ed7f4b06f52c3ea5d324455228ea7cf606534bcd2c4ce9b1f2b69ed1e4214f29e89c9c4a9af0ac7a4cb44f6062fd22276972a454d344fc8454c5c8f89f35c0cca13f110bd4ca5c4f84b97e6963d245f88ebed2f2109fa7c0cf64352f0bd538fa2544a9fdf74f27a40c25e7b112c2b5d370a27c53c34b08bd3eeb321b29945384f51788ae443a853e4342e52f216794d160febf12e535522b28b2a6422a62e132b529e066514d54a753737

set_option maxHeartbeats 0 in
private theorem block304 : ClosedState 218 (0x2000000000000000000200002000000000400000000000000000000, 0x8100100105fff554000000000000000000000000) :=
  check 8 9 14 0x40d2b12e2fd720972fd333530c341595fa9f337d933474b296b590b567c4e6f491579aa564d52b3eee626a9f13f1707da669f19e8b86a56970aca2e9f53c0e6e40d0b96cf425c8726e8b5387f0caa78686392da3de4389599bccc2e4c3bcdbc4153753c0c67d2c4ae964d66e1734d868e6a21333ed2f59063a5c8fa6eadb2d24ea29aa913747c9bc0d6a4ed1d82ae53a11623ea73d9654f96581cdc67cb47d88bae6974d13e1424fcde27359ec844b95216b3d15e2d68f2d8184bcbc9d27a12b4f29e53d6aa7a4d2ca78954756d5c8f79ec165618f4f142b905095e8b538a74acf4468c752d4222d9e2d4af07b57890a2e5ea153d25f729

set_option maxHeartbeats 0 in
private theorem block305 : ClosedState 218 (0x2000000000000000000200402000000080000000000000000000000, 0x8000000005fff554000400000000000000000000) :=
  check 6 8 9 0x40a35274dc538aed5d3e4682fa654d2366e55d4794c7c4f457c662a1873d4663e51c3689b4aa3abf94cac224449374ca75724ecc333e3321

set_option maxHeartbeats 0 in
private theorem block306 : ClosedState 218 (0x2000000000000000000240002000000080000000000000000000000, 0x8000000405fff554000400000000000000000000) :=
  check 7 9 10 0xbd4ed314f453e56989334c63abf0a7afe6289d048197e1bc40e82bf4697b19133aca7a4345fcae8e29e954ae4e4a41fca994afc88cf62efb0bf989034ac4ae0640d2b14e45d46a90a31fd1ab350d265212b2b0256e349a7aaf318e8ff159a493150c657b4b

set_option maxHeartbeats 0 in
private theorem block307 : ClosedState 218 (0x20000000000000000002000020000000c0000000000000000000000, 0x8000040405fff554000400000000000000000000) :=
  check 8 8 12 0x26c0febd8087d223599ec5c4da562233d42c236224453e5ec062f5d1174497a29c53a429b11a90afd3e4ac4ae421f495a7e7ad32329e880942bd10150c7643372668eafeba7310b4f92b17a4a656733f90b06f5e86f39a2c94caeaf4b073a5aae55ee6535478f9472af1f9582fce64389f47d4628c4f9cd376f2025261647cacd269b579bc0c3f83e8fb538d73d15f130de40d9e3ed5e954591f0a794c5d4727

set_option maxHeartbeats 0 in
private theorem block308 : ClosedState 218 (0x2000000000000000000200002000000080000000000000000000000, 0x8000040405fff554040400000000000000000000) :=
  check 8 8 12 0x47d4b1133d4ac448899b93d80c0c17f2b17f218ca74538891f701166a190af47d81ac7344c445363e47ccf81cc51a1f634c8fa866e4c4449474cd660321117135e8909942a5431d22e51d172271d33eba40c3eacd4b44d5244498a2701296cfa4a3453846c4e020a96786580becd34481cd132144d42bd3ad543e9464e85e9fca39b88711a7f1338e89922e8d3fa8c1333781a6d7e4f4a3b3c9685262f295188d45d2c29f2995aa415ebd8088d30e53277d8a71425ed2c4494f03699491f4a7c749d2024463e51cdc276661113f92757dbc5ed3e022664351a8b67bec27880c5cfe5351d07f88c7d6623f034dafc81931998bd17f03808bd8fb4eaa95

set_option maxHeartbeats 0 in
private theorem block309 : ClosedState 218 (0x2000000000000000000200002000000000014000000000000000000, 0x8000000005fff554080400000000000000000000) :=
  check 8 9 13 0x2d43dafc598f6c713e29cded313e1545fc0ca12b8bf3ba8c698bf3b8a3509fc1fe6e2d4b33786f25a2c19e22e6a41a490b217030ef09448484ee2848b37c747d8874f8775fc4602010af9e8a4c844597b3721b476789b0ee7b1661fc773d97c518773d9d57e1314fcf49dc2da64f1214592f27aa732857a6cb32965f5f8bd69834e57295086534c95a848e8ca13751c457ecfaa8bd1842f59e4ae5a735adb412e625087b888ac8a3c0e6b2169859a84206a194afc948ea4d4399fd42d396850a7a2fc5757ea198cd4438a95fc466f1f1122fcac8bf9bc86aa252acc7c2feba2feae29e2284cac17f635663e88c0e7b05

set_option maxHeartbeats 0 in
private theorem block310 : ClosedState 218 (0x2000000000000000000200002000000040010000000000000000000, 0x8000000005fff554080404000000000000000000) :=
  check 8 9 12 0x2a3135ebdc9b1221bd3a21c849ed7e4d87ba6a7b1ee9b2cc340f6914f94b1599bc44a5a233d08b379656627c3faf40fb4f9ad7a7323f034dc04408870e606588a1cf69f0d28b6783dc849a86f59c7c3990e4847b1ccbf034e825e22599ec8b06f3d8e60f6971ce221bd11459a425d0e203370878fa5cbf2f867a5e762029f04d4bb3d170335ae4939211fd2e1be3e1ec518c7938cf18d2e8b3483dcdf2720a59a5d5e1bc8ec0412e45934de4112118d2e16697899210deb3809ad7a119acc7c8f91f2fa3b490632fd2e1a50e45cbeb92ca4463a26c3da8c8cabcbdacc06068904da7cb34391d3d857884c44ff4f9ecea4a5091366387326d3e550794f9d4fe2f437d2422dff2106f80c24518bfaac7512a1

set_option maxHeartbeats 0 in
private theorem block311 : ClosedState 218 (0x2000000000000000000200002000000000010000000000000000000, 0x8000000005fff5540c0404000000000000000000) :=
  check 8 11 11 0x1126d257192963694b54c044488917e37accc72685facc8cd1c54967113ed240bf549f6069d21a45d3180a8240d334e84f2426904ce5f218cd64ad9115663e999112435980cc57a33c45c2fe274988c044648cc84fa9d3ad54224b90695187d5997c1ec3dc4d127523e4de0644d669d5f8a714f3103fe63034e91f9dae5a64c45993e0febf98c2c1ee964c66ef70fe4c4cabd50cd41024eeb2a7282544899bbde3242484aaaa1112b905ccadef194690342423f299a94790ae48f82e52f1f908244de4ba9cb981c653b05

set_option maxHeartbeats 0 in
private theorem block312 : ClosedState 218 (0x2000000000000000000300002000000400000000000000000000000, 0x8000000005fff554080410000000000000000000) :=
  check 8 10 15 0x48d244ce124584ed6429e67094b8af2cc3ba85232109752ca0ddeb27f812f4bacc06e622d419b8b322c8094e7328222c40491509cc9a5d3fe9295cbc29cf6468a148bdc4084ce5e8bac933988a71423894446c042851a22c6f25c9dac90499cc4eb5510211644d3497d06124cccf09767a232d0afa391388c0522102970811e4ca38a2c4b89125dee22c88a4602b320612e88c049d48a6c29e96117334b88b07952d1639a9c9b24e8fa5e9233c539e60689acad45565e3dc86cbe821ef492563de9286d345087bd26df4148a62205032ae44e7699d26b31512b898a8ab2979b87bacc4e88933e6e9b1224e884cdeb29f2064bd1f1d88b4eeb2a736889a2422e822426f9d94797a9d5f05

set_option maxHeartbeats 0 in
private theorem block313 : ClosedState 218 (0x2000000000000000000201002000000400000000000000000000000, 0x8000100005fff554080410000000000000000000) :=
  check 6 9 9 0x82ab4113359bc34254d39ac2c869f69b8b5050912b5a4bee5e4d4a393afb2b3374accc4b85da481172fa5c8414b979bcd62ed256a131a5937ace152b01

set_option maxHeartbeats 0 in
private theorem block314 : ClosedState 218 (0x2000000000000000000200002000000400000000000000000000000, 0x8000101005fff554080410000000000000000000) :=
  check 8 8 14 0x1554344aa173125628f2d8691d888484ea691ee88c76022223ed2b0198a240f3652667da249799e25e3f559089123a1a62d63a958b827e6e2975597bec594ae8ea5e9da66b590a26024cc8a92f90bec8a9339db4e635911f899338093112e751124c517375088928e4c6024be668b1219985d808808699bc86ca7514789c55f6a9256176ca44cf79a92b4a89994301202508aca25014ad5535968958c73312aa12424aa6c225153c84d9bc8092275122894aa7da619e49caccbe028902ecbe036519e1169b4489b22245a270a9526253e664c69615f2789c55f6226911f6951222fb57aca24958a13491752cac95996a5d13210ba4752a277594891519e532429992c89889cee3a476b31144c056b49

set_option maxHeartbeats 0 in
private theorem block315 : ClosedState 218 (0x2000000000000000000200002000000000080400000000000000000, 0x8000000005fff554480410000000000000000000) :=
  check 8 8 13 0x16b0b24f150a148bdc5493185886c64958a9154c5ee16b0b15315122f7b59bc4656a15f198aa0422b497b92b99bfc4ee06456922970326697c5cde404ff2668590380a545f8a140d5252d57a4c566233d0b12fa4c06131d27a224329b63223f197fc14548a9137859ef495f90b15ecf84cd49a8952ae45c8bbee7a82a262a5351f53c9694f4266f3d859314742e46118685c0e9e2e62f3d122123370b95ad5e1b13809351424bb0c56a02489375cad5ef11

set_option maxHeartbeats 0 in
private theorem block316 : ClosedState 218 (0x2000000000000000000200402000000000080000000000000000000, 0x8000000005fff554480410400000000000000000) :=
  check 6 9 9 0x1591377dc8429e6a85c24848a5c85038ca74448899090b84a5495a131d1721d6321b47ba3f2109dc852f11141379157da0422689a0a133556895bec95a3f214252aaf

set_option maxHeartbeats 0 in
private theorem block317 : ClosedState 218 (0x2000000000000000000600002000000000080000000000000000000, 0x8000000405fff554480410400000000000000000) :=
  check 7 8 12 0x53ccc45ab27f94988d947b89bbde26546633517e17f033c9422fd2b256fb88c542fe0601ce42ad549d65a9d1ee13a69226af446b24544b92fa8a2b13a489d8489da744ad3a8b111359034454e815c8538fe6917e755084597e7580ad45c8fb8a8fb0eebf448638ff279e4518ae890de7dabc8a8fb42d018488192ba4c542fcfb8a93cf2733a9154ac958eed322229f1199bed0295

set_option maxHeartbeats 0 in
private theorem block318 : ClosedState 218 (0x2000000000000000000200002000000000080000000000000000000, 0x8000400405fff554480410400000000000000000) :=
  check 8 11 13 0x8f9339eae50905391556d266284b4c5c9423ee2a12e5fa2484a866a147354548abed0234c90b3d1f14e29df629c9bbecab650d234e122fe63352664ada67dc54ea07589d641ac9b242174269d4f2a1a492b09b49256a49d4818ca444b87540893a9d4309039a9cf20f749050d9693193ed224dc939157da2c7da84d22327dccc3d93d2f94e5540ae56a17e9101ce7a99ad66e405f6b90b51f6a153c24146775f9151ec3d97df68904bc7e6e8a8a4cdc9ba9c67912a7ccc8bc55f68114e1cdf63eca7488fb849d52b11

set_option maxHeartbeats 0 in
private theorem block319 : ClosedState 218 (0x2000000000000000000200402000002000000000000000000000000, 0x8000000005fff554480490000000000000000000) :=
  check 6 8 8 0x1212ab352564266b3d0958f94f9eb4c97bec1ec8b7f94f81a5b4b242898978a7a7ca6571d2529a93547eaa47c8fcac2af1f94c0e7a6d

set_option maxHeartbeats 0 in
private theorem block320 : ClosedState 218 (0x2000000000000000000200002000002000000000000000000000000, 0x8000000405fff554480490000000000000000000) :=
  check 8 8 13 0x25ccf1fc509a633d1f4ba1c5a92d4b8cf0ff4f7da541227f698489fdf625c4ba2d6a6914910ea91f695509212562a50e45ab6ca2b42563ed39a895a84971464ad5a8b0de1e692b35a83ed2a45ab434c4b552974a9dca7a6295c0c1532f958949ff2b1fe1ff4994901aad3d2aa18e9d412a7f1294ec0c293598193323e99a5e231923295d2d6a16a26d5a7f1173f92223e8ec0d2aa71197f9198fa75a60cfa384a9fe9f117da04a590d283498c90d2970367854acc59c7c4d43697d7251c0c21e2a18ed39aa853a25b0107916d66518fb22d527d0922d6922f85b3ee26ad1013ba56899477d95a16d663dcb51664923e7b9e4be45516953f88cc55411f68c9495a91342533a092c5a96fa0a5e3ed8e276561e45069f4b819bc95a2698894d2632ff23e44e1298cd4ea8d

set_option maxHeartbeats 0 in
private theorem block321 : ClosedState 218 (0x2000000000000000000200002000000000000000000000000000000, 0x8000000005fff556480490000000000000000000) :=
  check 7 10 10 0xbf26a29cea4d53a3ec5a89b7d8975798c525f6774a8af1474b2320d26b44a5c5a88996a745aa0a4bdf69545c8422cbf25d2a1464b92a7b09bc852e8b5a911117374b66b0d082a9f7357957297734b8bf1054ba9c468236333b40ad54610e254dea5ad4b991b050a711a1a64eb535a5d1703

set_option maxHeartbeats 0 in
private theorem closed : ClosedState 218 (0x2000000000000000000200002000000000000000000000000000000, 0x8000000001fff400000000000000000000000000) :=
 (br 122 (br 102 (br 78 (br 148 block0 block1) (br 88 (br 77 block2 (br 89 block3 (br 61 block4 block5))) (br 68 (br 76 block6 (br 79 block7 (br 91 block8 block9))) (br 98 block10 (br 128 (br 58 block11 block12) block13))))) (br 96 (br 69 (br 75 block14 (br 125 block15 (br 130 block16 (br 80 block17 (br 100 block18 block19))))) (br 89 (br 145 block20 (br 165 block21 (br 140 block22 block23))) (br 61 (br 157 block24 (br 80 block25 (br 47 block26 (br 58 block27 (br 168 (br 36 block28 (br 3 block29 block30)) block31))))) (br 77 (br 157 block32 (br 80 block33 (br 91 block34 (br 168 (br 3 block35 (br 36 block36 block37)) block38)))) (br 81 (br 125 block39 (br 53 block40 (br 29 (br 173 block41 block42) block43))) (br 97 (br 75 block44 (br 67 block45 (br 79 block46 block47))) (br 79 (br 57 block48 block49) block50))))))) (br 94 (br 87 (br 88 block51 (br 128 block52 block53)) (br 99 (br 69 block54 (br 61 block55 block56)) (br 90 (br 129 block57 (br 132 block58 block59)) (br 84 block60 (br 78 block61 (br 72 block62 block63)))))) (br 98 (br 99 (br 85 block64 block65) (br 129 block66 (br 132 block67 (br 126 block68 block69)))) (br 100 (br 88 (br 129 block70 (br 132 block71 block72)) (br 68 (br 129 block73 (br 99 block74 block75)) (br 128 (br 129 block76 block77) (br 83 (br 99 block78 (br 129 block79 block80)) (br 133 block81 block82))))) (br 99 (br 153 block83 (br 148 block84 block85)) (br 90 block86 (br 126 block87 (br 105 (br 91 block88 block89) block90))))))))) (br 102 (br 132 (br 78 (br 87 block91 (br 80 block92 block93)) (br 68 (br 80 block94 (br 129 block95 (br 66 block96 (br 87 block97 block98)))) (br 88 (br 71 block99 (br 87 block100 (br 79 block101 block102))) (br 98 (br 76 block103 (br 70 block104 block105)) (br 58 (br 133 block106 (br 103 block107 block108)) (br 103 (br 155 block109 (br 145 block110 (br 125 block111 block112))) block113)))))) (br 130 (br 144 (br 143 block114 block115) (br 148 block116 (br 156 block117 (br 136 (br 76 block118 block119) (br 160 block120 (br 128 block121 block122)))))) (br 134 (br 104 (br 156 block123 (br 76 block124 (br 84 block125 block126))) (br 126 (br 160 block127 block128) (br 142 block129 (br 82 block130 (br 136 block131 (br 100 block132 (br 88 block133 block134))))))) (br 126 (br 125 (br 103 block135 block136) (br 155 (br 152 block137 (br 128 block138 block139)) (br 165 block140 (br 160 block141 block142)))) (br 144 (br 146 block143 block144) (br 139 (br 158 (br 153 block145 (br 81 block146 block147)) block148) (br 129 (br 90 block149 block150) (br 164 (br 99 block151 (br 89 block152 (br 104 block153 (br 69 block154 block155)))) block156)))))))) (br 104 (br 132 (br 129 block157 (br 136 block158 (br 80 (br 171 block159 (br 185 block160 (br 164 block161 block162))) (br 171 (br 66 block163 block164) (br 164 (br 94 block165 block166) (br 96 block167 (br 90 block168 block169))))))) (br 134 (br 129 (br 143 block170 (br 163 block171 (br 155 block172 block173))) (br 123 (br 75 block174 (br 165 block175 (br 95 block176 (br 155 block177 block178)))) (br 99 (br 157 block179 block180) (br 96 (br 143 block181 (br 157 block182 (br 94 block183 (br 150 block184 block185)))) (br 105 (br 143 block186 (br 151 block187 (br 167 block188 block189))) (br 81 block190 block191)))))) (br 130 (br 144 (br 96 block192 (br 99 block193 block194)) (br 96 (br 154 block195 (br 149 block196 (br 129 block197 (br 150 block198 block199)))) (br 150 (br 99 block200 (br 105 block201 block202)) (br 90 (br 168 block203 (br 180 block204 (br 126 block205 (br 105 block206 block207)))) block208)))) (br 126 (br 154 (br 152 block209 (br 103 block210 (br 166 block211 (br 173 block212 block213)))) (br 146 block214 (br 98 (br 152 block215 (br 96 block216 block217)) (br 90 (br 142 block218 (br 136 block219 (br 94 block220 block221))) (br 170 (br 74 block222 (br 66 block223 (br 58 block224 block225))) block226))))) (br 146 block227 (br 142 block228 (br 150 (br 98 block229 block230) block231))))))) (br 98 (br 126 (br 139 (br 96 block232 block233) (br 129 (br 155 block234 block235) (br 149 (br 152 block236 (br 96 block237 block238)) (br 99 (br 134 block239 (br 174 block240 block241)) (br 134 (br 69 block242 (br 79 block243 block244)) block245))))) (br 128 (br 139 block246 (br 129 (br 77 block247 (br 53 block248 block249)) (br 99 (br 134 block250 (br 164 block251 block252)) (br 134 (br 69 block253 (br 59 block254 block255)) block256)))) block257)) (br 100 (br 130 (br 76 (br 151 block258 (br 133 block259 (br 97 block260 block261))) (br 87 (br 151 block262 (br 88 block263 (br 133 block264 (br 61 block265 block266)))) (br 164 (br 99 block267 block268) (br 54 (br 134 block269 (br 128 block270 (br 140 block271 block272))) (br 186 block273 (br 99 block274 block275)))))) (br 126 (br 89 (br 91 block276 (br 143 block277 (br 39 block278 (br 26 block279 block280)))) (br 69 (br 103 block281 (br 138 block282 (br 96 block283 (br 166 block284 block285)))) (br 99 (br 138 block286 block287) (br 84 (br 85 block288 (br 81 block289 block290)) (br 64 (br 129 block291 block292) (br 94 block293 block294)))))) (br 146 block295 (br 150 (br 134 block296 block297) (br 134 block298 block299))))) (br 82 (br 140 (br 70 block300 block301) (br 152 block302 (br 128 block303 block304))) (br 91 (br 130 block305 (br 138 block306 (br 90 block307 block308))) (br 76 (br 74 block309 (br 90 block310 block311)) (br 94 (br 140 block312 (br 132 block313 block314)) (br 79 (br 70 block315 (br 130 block316 (br 142 block317 block318))) (br 97 (br 130 block319 block320) block321)))))))))))

set_option maxHeartbeats 0 in
private theorem redBits : ∀ x : Fin 218, Bit 0x2000000000000000000200002000000000000000000000000000000 x.val → x.val = 121 ∨ x.val = 141 ∨ x.val = 217 := by dsimp only [Bit]; decide +kernel

set_option maxHeartbeats 0 in
private theorem blueBits : ∀ x : Fin 218, Bit 0x8000000001fff400000000000000000000000000 x.val → x.val = 106 ∨ x.val = 159 ∨ x.val = 108 ∨ x.val = 109 ∨ x.val = 110 ∨ x.val = 111 ∨ x.val = 112 ∨ x.val = 113 ∨ x.val = 114 ∨ x.val = 115 ∨ x.val = 116 ∨ x.val = 117 ∨ x.val = 118 ∨ x.val = 119 ∨ x.val = 120 := by dsimp only [Bit]; decide +kernel
theorem solved : ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 121) = true → (∀ i : Fin 217, 108 < i.val → i.val < 121 → r i = false) → r (Fin.ofNat 217 106) = false → r (Fin.ofNat 217 159) = false → r (Fin.ofNat 217 141) = true → (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 → ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) → (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 → ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) → ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2, r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  intro r h108 h121 hmid h106 h159 h141 h3 h15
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
  apply closed c hn
  · intro x hx hbx
    rcases redBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h
    · change x = 121 at h
      subst x
      exact h121
    · change x = 141 at h
      subst x
      exact h141
    · change x = 217 at h
      subst x
      simp [c]
  · intro x hx hbx
    rcases blueBits ⟨x,hx⟩ (by simpa [AtBit] using hbx) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · change x = 106 at h
      subst x
      exact h106
    · change x = 159 at h
      subst x
      exact h159
    · change x = 108 at h
      subst x
      exact h108
    · change x = 109 at h
      subst x
      exact hmid 109 (by decide) (by decide)
    · change x = 110 at h
      subst x
      exact hmid 110 (by decide) (by decide)
    · change x = 111 at h
      subst x
      exact hmid 111 (by decide) (by decide)
    · change x = 112 at h
      subst x
      exact hmid 112 (by decide) (by decide)
    · change x = 113 at h
      subst x
      exact hmid 113 (by decide) (by decide)
    · change x = 114 at h
      subst x
      exact hmid 114 (by decide) (by decide)
    · change x = 115 at h
      subst x
      exact hmid 115 (by decide) (by decide)
    · change x = 116 at h
      subst x
      exact hmid 116 (by decide) (by decide)
    · change x = 117 at h
      subst x
      exact hmid 117 (by decide) (by decide)
    · change x = 118 at h
      subst x
      exact hmid 118 (by decide) (by decide)
    · change x = 119 at h
      subst x
      exact hmid 119 (by decide) (by decide)
    · change x = 120 at h
      subst x
      exact hmid 120 (by decide) (by decide)

end OMA.GreenFiniteCertificate

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := OMA.GreenFiniteCertificate.solved
