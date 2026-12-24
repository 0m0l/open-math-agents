import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib


-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
lemma rawR_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftRight m k) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [AtBit, Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (Nat.shiftLeft m k) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)

def force3Fast (d r : Nat) : Nat :=
  let r1 := Nat.shiftRight r d
  let r2 := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land r1 r2) (Nat.shiftLeft (Nat.land r r2) d))
    (Nat.shiftLeft (Nat.land r r1) (Nat.mul 2 d))

def force3Opt (d r : Nat) : Nat :=
  let p := Nat.land r (Nat.shiftRight r d)
  let q := Nat.land r (Nat.shiftRight r (2 * d))
  Nat.lor (Nat.lor (Nat.shiftRight p d) (Nat.shiftLeft q d)) (Nat.shiftLeft p (2 * d))

lemma force3Opt_eq (d r : Nat) : force3Opt d r = force3Fast d r := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [force3Opt, force3Fast, testBit_lor', testBit_land', testBit_shl',
    Nat.testBit_shiftRight]
  congr 3
  change ((r &&& (r >>> d)) >>> d).testBit i =
    ((r >>> d).testBit i && (r >>> (2 * d)).testBit i)
  simp only [Nat.testBit_shiftRight, Nat.testBit_and]
  rw [show d + (d + i) = 2 * d + i by omega]

lemma force3Fast_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hm : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3Fast d r) := by
  intro x hx hh
  change Bit (Nat.lor (Nat.lor (Nat.land (Nat.shiftRight r d) (Nat.shiftRight r (2 * d)))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r (2 * d))) d))
    (Nat.shiftLeft (Nat.land r (Nat.shiftRight r d)) (2 * d))) (560 * j + x) at hh
  have no3 (a : Nat) (hb : a + 2 * d < N) (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := rawR_at hN hj hx (by omega) hm h1
      obtain ⟨hx2, br2⟩ := rawR_at hN hj hx (by omega) hm h2
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x hx2 hc c1 c2)
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx2, br2⟩ := rawR_at hN hj (by omega) (by omega) hm b2
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        have hc' : c (x - d + d) = true := by rwa [show x - d + d = x by omega]
        exact False.elim (no3 (x - d) hx2 c0 hc' c2)
  · obtain ⟨hdx2, h2⟩ := rawL_at hN hj hx (by omega) (masked_and_left hm) h
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := rawR_at hN hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      have hc' : c (x - 2 * d + 2 * d) = true := by rwa [show x - 2 * d + 2 * d = x by omega]
      exact False.elim (no3 (x - 2 * d) (by omega) c0 c1 hc')

def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
def force15Opt (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  if Nat.beq b8 0 then 0 else
    let b16 := Nat.land b8 (shR1 M d8 b8)
    let st17 := shR1 M d16 M
    let f1 := shL1 M d16 (Nat.land st17 b16)
    let st16 := Nat.land st17 (shR1 M d16 b)
    let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
    let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
    let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
    Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))

lemma force15Opt_eq (M d b : Nat) : force15Opt M d b = force15 M d b := by
  unfold force15Opt force15
  dsimp only
  split
  · rename_i h
    rw [Nat.beq_eq] at h
    rw [h]
    simp [shR1, shL1]
  · rfl

lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  if Nat.beq b4 0 then 0 else
    let b8 := Nat.land b4 (shR1 M d4 b4)
    let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
    let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
    let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
    let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
    let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
    let m1 := Nat.lor r (shL1 M d r)
    let m2 := Nat.lor m1 (shL1 M d2 m1)
    let m4 := Nat.lor m2 (shL1 M d4 m2)
    let m8 := Nat.lor m4 (shL1 M d8 m4)
    Nat.land u (Nat.lor m8 (shL1 M d16 r))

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
  by
    dsimp only [two15At] at h
    split at h
    · simp [Bit] at h
    · exact (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3Opt d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15Opt M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let next := step M s
    if Nat.beq next.1 s.1 then next else advance M n next
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3Fast d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3Fast_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  simpa only [step, force3Opt_eq, force15Opt_eq, ← show tiles g (low N) = M from rfl]
    using (show StateOk N g j c (r, b) from
      ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩)
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => by
    rw [advance]
    split
    · exact step_sound hN hj hn hs
    · exact advance_sound hN hj hn k _ (step_sound hN hj hn hs)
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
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
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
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
      let p := Nat.land (Nat.shiftRight code 1) 511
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
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
def laneSlice (s j : Nat) : Nat :=
  Nat.land (Nat.shiftRight s (560 * j)) (low 560)

def compactLanes (s : Nat × Nat) (keep : Nat) : Nat → Nat × (Nat × Nat)
  | 0 => (0, (0, 0))
  | n + 1 =>
    let prev := compactLanes s keep n
    if keep.testBit (560 * n) then
      (prev.1 + 1, (joinBits (560 * prev.1) prev.2.1 (laneSlice s.1 n),
                    joinBits (560 * prev.1) prev.2.2 (laneSlice s.2 n)))
    else prev

lemma laneSlice_bit {s j x : Nat} (hx : x < 560) :
    Bit (laneSlice s j) x ↔ AtBit j s x := by
  unfold laneSlice AtBit
  rw [bit_and, bit_down, bit_low]
  simp [hx, Nat.add_comm]

def RealLane (N : Nat) (c : Nat → Bool) (j : Nat) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2

lemma compactLanes_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    {s : Nat × Nat} {keep j : Nat} (hi : Bit keep (560 * j))
    (hs : RealLane N c j s) :
    ∀ n, j < n →
      ∃ k < (compactLanes s keep n).1, RealLane N c k (compactLanes s keep n).2 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    let z := compactLanes s keep n
    by_cases hkeep : keep.testBit (560 * n) = true
    · simp only [compactLanes, hkeep, if_true]
      by_cases hj : j < n
      · obtain ⟨k, hk, hr, hb⟩ := ih hj
        change k < z.1 at hk
        refine ⟨k, by change k < z.1 + 1; omega, ?_, ?_⟩
        · intro x hx h
          exact hr x hx ((join_lo (show 560 * k + x < 560 * z.1 by omega)).mp h)
        · intro x hx h
          exact hb x hx ((join_lo (show 560 * k + x < 560 * z.1 by omega)).mp h)
      · have heq : j = n := by omega
        subst j
        refine ⟨z.1, Nat.lt_succ_self _, ?_, ?_⟩
        · intro x hx h
          have hv := (join_hi (show 560 * z.1 ≤ 560 * z.1 + x by omega)).mp h
          rw [show 560 * z.1 + x - 560 * z.1 = x by omega] at hv
          exact hs.1 x hx ((laneSlice_bit (by omega)).mp hv)
        · intro x hx h
          have hv := (join_hi (show 560 * z.1 ≤ 560 * z.1 + x by omega)).mp h
          rw [show 560 * z.1 + x - 560 * z.1 = x by omega] at hv
          exact hs.2 x hx ((laneSlice_bit (by omega)).mp hv)
    · rw [compactLanes, Bool.eq_false_iff.mpr hkeep]
      apply ih
      by_contra! hh
      have he : j = n := by omega
      exact hkeep (he ▸ hi)

def initPacked (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  (Nat.land s.1 M, Nat.land s.2 M)

lemma initPacked_sound {N g j : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (s : Nat × Nat) (hs : RealLane N c j s) :
    StateOk N g j c (initPacked (tiles g (low N)) s) := by
  have hm := tiles_bound g (low_lt_512 hN)
  exact ⟨fact_and_left hs.1, fact_and_left hs.2, masked_and_M hN, masked_and_M hN,
    land_lt_of_lt hm, land_lt_of_lt hm⟩

def keepOpen (M live : Nat) (s : Nat × Nat) : Nat :=
  Nat.land live (Nat.xor live (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)))

lemma keepOpen_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g)
    {c : Nat → Bool} {s : Nat × Nat} {live : Nat}
    (hl : Bit live (560 * j)) (hs : RealLane N c j s) :
    Bit (keepOpen (tiles g (low N)) live s) (560 * j) := by
  have hd : ¬ Bit (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))) (560 * j) := by
    intro h
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 9 _ _).mp h
    have hx' : x < 560 := by
      have : 2 ^ (9 : Nat) = 512 := by decide
      omega
    obtain ⟨hab, hm⟩ := bit_and.mp hb
    have hlt := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx').mp hm)
    exact Bool.noConfusion ((hs.1 x hlt (bit_and.mp hab).1).symm.trans
      (hs.2 x hlt (bit_and.mp hab).2))
  apply bit_and.mpr
  refine ⟨hl, ?_⟩
  have hl' : live.testBit (560 * j) = true := hl
  have hd' : (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N)))).testBit (560 * j) = false :=
    Bool.eq_false_iff.mpr hd
  change (Nat.xor live (diffuse 9 (Nat.land (Nat.land s.1 s.2) (tiles g (low N))))).testBit (560 * j) = true
  rw [testBit_xor', hl', hd']
  decide

def livePrefix (g n : Nat) : Nat :=
  Nat.land (tiles g 1) (low (560 * n))

lemma livePrefix_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (livePrefix g n) (560 * j) := by
  apply bit_and.mpr
  refine ⟨?_, bit_low.mpr (by omega)⟩
  have h := (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr
    (by simp [Bit] : Bit 1 0)
  simpa [AtBit] using h

def screen (N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | r :: rs, g, live, s =>
    let M := tiles g (low N)
    let s' := advance M r (initPacked M s)
    let keep := keepOpen M live s'
    if keep == 0 then true
    else
      match rs with
      | [] => false
      | _ :: _ =>
        let z := compactLanes s' keep (Nat.shiftLeft 1 g)
        let k := Nat.log2 (2 * z.1 - 1)
        if Nat.ble z.1 (Nat.shiftLeft 1 k) then
          let live0 := livePrefix k z.1
          let next := initPacked (tiles k (low N)) z.2
          screen N rs (k + 1) (Nat.lor live0 (Nat.shiftLeft live0 (Nat.shiftLeft 560 k)))
            (splitLanes k (tiles k (low N)) next)
        else false

lemma screen_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} (hn : ¬ Goal N c) :
    ∀ rs g live s j, j < 2 ^ g → Bit live (560 * j) → RealLane N c j s →
      screen N rs g live s = true → False := by
  intro rs
  induction rs with
  | nil => intro g live s j hj hl hs h; simp [screen] at h
  | cons r rs ih =>
    intro g live s j hj hl hs h
    let M := tiles g (low N)
    let s' := advance M r (initPacked M s)
    let keep := keepOpen M live s'
    have hstate : StateOk N g j c s' :=
      advance_sound hN hj hn r _ (initPacked_sound hN s hs)
    have hs' : RealLane N c j s' := ⟨hstate.1, hstate.2.1⟩
    have hkeep := keepOpen_sound hN hj hl hs'
    have hkne : keep ≠ 0 := by
      intro hz
      change Bit keep (560 * j) at hkeep
      simp [hz, Bit] at hkeep
    rw [screen.eq_def] at h
    dsimp only at h
    have hkeepFalse : (keep == 0) = false := by simp [hkne]
    change (if keep == 0 then true else _) = true at h
    rw [hkeepFalse] at h
    cases rs with
    | nil => simp at h
    | cons r₂ rs =>
      let z := compactLanes s' keep (Nat.shiftLeft 1 g)
      let k := Nat.log2 (2 * z.1 - 1)
      let live0 := livePrefix k z.1
      change (if Nat.ble z.1 (Nat.shiftLeft 1 k) then
        screen N (r₂ :: rs) (k + 1)
          (Nat.lor live0 (Nat.shiftLeft live0 (Nat.shiftLeft 560 k)))
          (splitLanes k (tiles k (low N)) (initPacked (tiles k (low N)) z.2))
        else false) = true at h
      split at h
      next hsz =>
        have hz : z.1 ≤ 2 ^ k := by
          have h' := Nat.ble_eq.mp hsz
          simpa [Nat.shiftLeft_eq] using h'
        obtain ⟨i, hi, hstatei⟩ := compactLanes_cover hN hkeep hs'
          (Nat.shiftLeft 1 g) (by simpa [Nat.shiftLeft_eq] using hj)
        have hig : i < 2 ^ k := lt_of_lt_of_le hi hz
        have hp : StateOk N k i c (initPacked (tiles k (low N)) z.2) :=
          initPacked_sound hN z.2 hstatei
        obtain ⟨n, heq, hng, hr, hb, -, -, -, -⟩ :=
          splitLanes_sound hN hig hp hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
        refine ih _ _ _ n hng ?_ ⟨hr, hb⟩ h
        rw [tiles_shift_eq]
        exact active_step heq (livePrefix_bit hig hi)
      next => simp at h

def roundsFromCode (rounds : Nat) : List Nat :=
  [rounds &&& 15, (rounds >>> 4) &&& 15, (rounds >>> 8) &&& 15, (rounds >>> 12) &&& 15]

def rejectCompact (N g height code rounds : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (height + 1) code s
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    screen N (roundsFromCode rounds) g (livePrefix g z.size) (z.red, z.blue)
  else false

lemma rejectCompact_sound {N : Nat} (hN : N ≤ 279) {g height code rounds : Nat}
    {s : Nat × Nat} (h : rejectCompact N g height code rounds s = true) : ClosedState N s := by
  intro c hn hr hb
  let z := collect (height + 1) code s
  change (if Nat.ble z.size (Nat.shiftLeft 1 g) then
    screen N (roundsFromCode rounds) g (livePrefix g z.size) (z.red, z.blue)
    else false) = true at h
  split at h
  next hsz =>
    have hz : z.size ≤ 2 ^ g := by
      have h' := Nat.ble_eq.mp hsz
      simpa [Nat.shiftLeft_eq] using h'
    obtain ⟨-, j, hj, hred, hblue⟩ := collect_cover hN (height + 1) code s hr hb
    have hjg := lt_of_lt_of_le hj hz
    exact screen_sound hN hn _ _ _ _ j hjg (livePrefix_bit hjg hj) ⟨hred, hblue⟩ h
  next => simp at h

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


lemma k (g h c rounds : Nat) {s : Nat × Nat}
    (hk : rejectCompact 279 g h c rounds s = true := by decide +kernel) : ClosedState 279 s :=
  rejectCompact_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2


lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega


set_option maxHeartbeats 0 in
private theorem replay : ClosedState 279 (0x22008300040200000000000000000000000000, 0x4000000cf90080000000000000000000000000) ∧
    ClosedState 279 (0x22008300400200000000000000000000000000, 0x4000000ca90080000000000000000000000000) ∧
    ClosedState 279 (0x22008300000000000000000000000000000000, 0x40000008e802aa000000000000000000000000) ∧
    ClosedState 279 (0x22008300040002000000080000000000000000, 0x40000008a802a0080000000000000000000000) ∧
    ClosedState 279 (0x22008300400002000000000000000000000000, 0x40000008ad43a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300004002000000000000000000000000, 0x40000009ed02a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300400102000000000000000000000000, 0x40000008ad02a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300400000000000000000000000000000, 0x40000008a802aa000000000000000000000000) ∧
    ClosedState 279 (0x22008300040020000000000000000000000000, 0x40000008a90280080008000000000000000000) ∧
    ClosedState 279 (0x10000022008300010200000000000000000000000000, 0x40000008b80080000000000000000000000000) ∧
    ClosedState 279 (0x1000022008300010008000000000000000000000000, 0x40000008a802a2000000000000000000000000) ∧
    ClosedState 279 (0x22008300100200000000000000000000000000, 0x4000000ce90080000000000000000000000000) ∧
    ClosedState 279 (0x200000022008300010008000000000000000000000000, 0x1000040000008a802a2000000000000000000000000) ∧
    ClosedState 279 (0x22008300000200000000000000000000000000, 0x4000000cfd0080000000000000000000000000) := by
  have closed0 : ClosedState 279 (0x22008300040200000000000000000000000000, 0x4000000cf90080000000000000000000000000) :=
    (br 91 (br 102 (br 160 (br 89 (k 5 7 0x11129a2d2494ba949163534ad17715b44458c56d875355d 0x4333 : ClosedState 279 (0x100220083000402400a0000000000000000000000, 0x4000000cf90080000000000000000000000000)) (k 5 9 0x95126434bf07cb0e2c662d9716f03085712698b0e0e6cb90a4791f 0x5234 : ClosedState 279 (0x10022008300040240080000000000000000000000, 0x4000000cf90080020000000000000000000000))) (br 146 (k 5 7 0x2ba65cb68ac8b1a52a6894865d630b157cb7ab25353d 0x4443 : ClosedState 279 (0x26008300040240080000000000000000000000, 0x1004000000cf90080000000000000000000000000)) (br 104 (k 3 4 0x129129156a493d 0x4443 : ClosedState 279 (0x22008300040340080000000000000000000000, 0x1004400000cf90080000000000000000000000000)) (k 5 11 0xa481aaaca7a19556d495740f22048f04a577574bf96b2ae5249e855c8f15747d4d2fcc3 0x3223 : ClosedState 279 (0x22008300040240080000000000000000000000, 0x1004400000cf90180000000000000000000000000))))) (br 152 (br 97 (k 5 8 0x4a94d2b221c8f07e9515bc16f5052958c5056b09327632294aae0b597b55d29534bf 0x5224 : ClosedState 279 (0x122008300040202080000000000000000000000, 0x4000000cf900c0000000000000000000000000)) (br 92 (k 4 6 0x116baada4f41f25f93d03997e2de43a825e8b1 0x4223 : ClosedState 279 (0x122008300040200180000000000000000000000, 0x4000000cf900c2000000000000000000000000)) (br 87 (k 1 1 0xb1 0x4323 : ClosedState 279 (0x122008300040200088000000000000000000000, 0x4000000cf900c2100000000000000000000000)) (br 67 (br 183 (k 5 6 0x9d0652d41b0a9162458244bd1625987c87c96a3122c458d35504a1 0x5224 : ClosedState 279 (0x8000000122008300040200080000080000000000000000, 0x4000000cf900c2108000000000000000000000)) (k 4 7 0x34e45aae5acbf24c0b55dc61cb34a55b 0x4444 : ClosedState 279 (0x122008300040200080000080000000000000000, 0x800000004000000cf900c2108000000000000000000000))) (k 5 10 0x62d5d2de1632f4a69ad22c5a97e0bbaba5b51129a2c412929a589162525a97eac8950b197a5353d 0x4335 : ClosedState 279 (0x122008300040200080000000000000000000000, 0x4000000cf900c2108000080000000000000000)))))) (br 157 (br 158 (k 3 6 0x2be508b32fe6a94d 0x4334 : ClosedState 279 (0x6022008300040200080000000000000000000000, 0x14000000cf900c0000000000000000000000000)) (k 5 11 0x2de5dd5d2a28894d05b4ae96f444ab94d0af5aca116f17f2ded39572fc15d444912cd59 0x4323 : ClosedState 279 (0x2022008300040200080000000000000000000000, 0x414000000cf900c0000000000000000000000000))) (br 97 (br 95 (br 177 (k 4 9 0x1795bd4127a524ab94d14129a14924d5723c5351f 0x5225 : ClosedState 279 (0x200000022008300040202880000000000000000000000, 0x214000000cf900c0000000000000000000000000)) (k 5 7 0xa8ade55ca48b790e11f55d4d05e49355c11ea09355bd59 0x4443 : ClosedState 279 (0x22008300040202880000000000000000000000, 0x20000214000000cf900c0000000000000000000000000))) (k 5 8 0x16f14d2822825cac61291725bc57cb2b2eb1a7a32e55c5acaf96f2ae4d4b95648f 0x4335 : ClosedState 279 (0x22008300040202080000000000000000000000, 0x214000000cf900c0800000000000000000000000))) (br 172 (br 92 (br 154 (k 4 8 0xc89631252d641d8b5bcbb8c5afe2ba5b557 0x5234 : ClosedState 279 (0x10000422008300040200180000000000000000000000, 0x214000000cf900c2000000000000000000000000)) (k 5 9 0x688990b78af96f162c58b795f2cd254f45d44f56309e96d2eadc8b15bc5ad3f05e8d5312b690d5dd41 0x5223 : ClosedState 279 (0x10000022008300040200180000000000000000000000, 0x254000000cf900c2000000000000000000000000))) (k 3 3 0x4790e0a624c95 0x4323 : ClosedState 279 (0x10000022008300040200080000000000000000000000, 0x214000000cf900c2100000000000000000000000))) (k 5 10 0xbaa6a1912ee5f823c664b69915bda732e5dd7550465c3547cabe24a64cba97f5f53d 0x4323 : ClosedState 279 (0x22008300040200080000000000000000000000, 0x1000214000000cf900c2000000000000000000000000))))))) (br 131 (br 152 (br 94 (k 5 9 0x13d163169167574b1b161b216d444baab21c12da2e44790eb1adea094d 0x5245 : ClosedState 279 (0x122008b00040200400000000000000000000000, 0x4000000cf90080080000000000000000000000)) (k 4 5 0x2dea09565342824385ad512acf9 0x4223 : ClosedState 279 (0x122008b00040200000000000000000000000000, 0x4000000cf90080480000000000000000000000))) (br 102 (k 4 7 0x32e5581562c4d55642b26aaba9e94d 0x4334 : ClosedState 279 (0x22008b00040240000000000000000000000000, 0x14000000cf90080080000000000000000000000)) (br 172 (br 92 (k 5 7 0x2c45e82c6499aa16f2c657cd54953d0264b692616f23cab35408759cb791e2ba5d56b2f541 0x4226 : ClosedState 279 (0x10000022008b00040200100000000000000000000000, 0x14000000cf900c0080000000000000000000000)) (k 4 5 0xab6fd8b17714129ab3afa2b624cd5 0x4333 : ClosedState 279 (0x10000022008b00040200000000000000000000000000, 0x14000000cf900c0180000000000000000000000))) (k 5 7 0x17d1f20931624f44c9aa1772fc5889e847ada574872f541 0x4323 : ClosedState 279 (0x22008b00040200000000000000000000000000, 0x1000014000000cf900c0080000000000000000000000))))) (br 67 (br 136 (br 171 (k 5 9 0xc31362fc478bb835eb19a326c5f9861362624ecbf1312ccb14a44ed6f 0x5234 : ClosedState 279 (0x8000022018300040200000000080000000000000000, 0x4000080cf90080080000000000000000000000)) (br 179 (k 5 8 0x8f2b613a5bc5f97729a61830d4d0b7b722c4bba826682ac2fd6f50531 0x4323 : ClosedState 279 (0x800000022018300040200000000080000000000000000, 0x800004000080cf90080080000000000000000000000)) (br 187 (k 5 7 0x5097e26d410bca824e94902fc59aba9d8ae8c352529 0x4443 : ClosedState 279 (0x80000000022018300040200000000080000000000000000, 0x80800004000080cf90080080000000000000000000000)) (k 4 6 0x1a22843bad616f4c5750d114217c5987c8c323ccd 0x4443 : ClosedState 279 (0x22018300040200000000080000000000000000, 0x8080800004000080cf90080080000000000000000000000))))) (br 126 (br 97 (br 171 (k 4 7 0x13113258816f23d4f4d44a4b7a62ba967 0x4223 : ClosedState 279 (0x8000022008340040202000000080000000000000000, 0x4001080cf90080080000000000000000000000)) (k 5 9 0x4785ca9ed395f2d6ba93d14106b5ad7716f29e53442dbb34e5ad67 0x5225 : ClosedState 279 (0x22008340040202000000080000000000000000, 0x800004001080cf90080080000000000000000000000))) (k 5 7 0x9a93d2e414f4d4b92761724a4a685d4598bf4a5414c4bd 0x4444 : ClosedState 279 (0x22008340040200000000080000000000000000, 0x4001080cf90082080000000000000000000000))) (br 97 (k 4 6 0x4d82b24eb224782748f53414129adc98d23d67 0x5223 : ClosedState 279 (0x22008300040202000000080000000000000000, 0x4001084cf90080080000000000000000000000)) (k 5 8 0xb90b92646b1660b317223c852ac2825c9571590c3a525bccd1321625f4b9574bd 0x3223 : ClosedState 279 (0x22008300040200000000080000000000000000, 0x4001084cf90082080000000000000000000000))))) (br 87 (br 179 (br 43 (br 106 (k 5 8 0xa88d62c423cbf14d2825451f058cbb96b334aca822c6189495594f55b 0x4444 : ClosedState 279 (0x800000022008300040600008000000000080000000000, 0x4000080cf90080080000080000000000000000)) (k 4 5 0x262504b113d09911ea698613f444f9 0x4223 : ClosedState 279 (0x800000022008300040200008000000000080000000000, 0x4000080cf90480080000080000000000000000))) (k 4 7 0x2ad770dea08928932b69e8af98f53467 0x4333 : ClosedState 279 (0x800000022008300040200008000000000000000000000, 0x4000080cf90080080000080000080000000000))) (br 187 (k 5 9 0x5fa52889622ac42cad9aab58cb0a09495a41aa444a499a222acaba1295242826a8ab21632d4f5d467 0x5234 : ClosedState 279 (0x80000000022008300040200008000000000000000000000, 0x80000004000080cf90080080000080000000000000000)) (k 4 5 0x6b4f42624ed6b09919cb1 0x4323 : ClosedState 279 (0x22008300040200008000000000000000000000, 0x8080000004000080cf90080080000080000000000000000)))) (br 71 (br 171 (br 97 (br 166 (k 5 8 0x989bf4a4ac8645292f2564d515cbf04a4858f2b38ba88face2fda70cd16719abe92919cad 0x4323 : ClosedState 279 (0x8400022008300040202000000800000000000000000, 0x4000080cf90080088000080000000000000000)) (k 5 6 0xcd2b25e8ac97d5242da644b917a0355914a4572fd35 0x4323 : ClosedState 279 (0x8000022008300040202000000800000000000000000, 0x40004000080cf90080088000080000000000000000))) (k 4 7 0x15a2cc12958c571594d4b9354334bd 0x4334 : ClosedState 279 (0x8000022008300040200000000800000000000000000, 0x4000080cf90082088000080000000000000000))) (br 179 (br 43 (br 97 (k 5 9 0x16373c9d2fc4c82ad251325ca820b1a5257cd51320b92ac948994953d05b51f2754d 0x4335 : ClosedState 279 (0x800000022008300040202000000800000080000000000, 0x800004000080cf90080088000080000000000000000)) (k 5 9 0x18b49417c429aa14134e6aac627e5041254f4a69412acd51413e4cd0335112ad31 0x4444 : ClosedState 279 (0x800000022008300040200000000800000080000000000, 0x800004000080cf90082088000080000000000000000))) (br 55 (k 3 6 0x858f25689330c67 0x4444 : ClosedState 279 (0x800000022008300040200000000800080000000000000, 0x800004000080cf90080088000080000080000000000)) (k 5 9 0x10b2de5589930d410c353419a2e4ab186a781aa92a7a13d29e24cab33429e568b930d5f 0x4335 : ClosedState 279 (0x800000022008300040200000000800000000000000000, 0x800004000080cf90080088000080080080000000000)))) (k 3 4 0xd50bf9933553d 0x4335 : ClosedState 279 (0x22008300040200000000800000000000000000, 0x80800004000080cf90080088000080000000000000000)))) (br 171 (br 97 (br 43 (k 4 5 0x5349d04e8e2948a683f8934a4fd094a9a4ecd5 0x4323 : ClosedState 279 (0x8000022008300040202000000000000080000000000, 0x4000080cf90080088000880000000000000000)) (k 5 9 0x1795349a9492b21352765649d5bc2b5290ba9266a8ac89493618f4d49dade0bc95a948b91fc67 0x5223 : ClosedState 279 (0x8000022008300040202000000000000000000000000, 0x4000080cf90080088000880000080000000000))) (k 4 5 0x1310932f47c827649972334d5 0x5223 : ClosedState 279 (0x8000022008300040200000000000000000000000000, 0x4000080cf90082088000880000000000000000))) (k 5 7 0xa79867e894a223540d54ec9309493b354b91dc12929a3f9861860d54a49315d67 0x5223 : ClosedState 279 (0x22008300040200000000000000000000000000, 0x800004000080cf90080088000880000000000000000))))))))
  have closed1 : ClosedState 279 (0x22008300400200000000000000000000000000, 0x4000000ca90080000000000000000000000000) :=
    (br 157 (br 67 (br 171 (k 5 7 0xb096d4a42c42c4fd182445910b2a72544e902f5a52be4784a8b51b5176b29d230521 0x5222 : ClosedState 279 (0x8002022008300400200000000080000000000000000, 0x4000000ca90080000000000000000000000000)) (br 187 (k 5 7 0x9c858c9b16629e29b4e2223047e8e964c15d444748c12fc3a4608bb1dd6b 0x5222 : ClosedState 279 (0x80000002022008300400200000000080000000000000000, 0x800004000000ca90080000000000000000000000000)) (br 195 (br 181 (k 4 6 0x478b29829082ba5351123ccd1411621dce9 0x4323 : ClosedState 279 (0x8002000002022008300400200000000080000000000000000, 0x8000800004000000ca90080000000000000000000000000)) (k 5 9 0x558be0cd56cd591e1360505293f45bd1133458ce923da71632ba09a91e7e9115bd93 0x4323 : ClosedState 279 (0x8000000002022008300400200000000080000000000000000, 0x8200800004000000ca90080000000000000000000000000))) (k 4 5 0x484b7ad6111182298574cd23da7 0x5224 : ClosedState 279 (0x2022008300400200000000080000000000000000, 0x808000800004000000ca90080000000000000000000000000))))) (br 83 (br 102 (k 4 7 0x11ea0861815d9527aaea5218a6085255d14d30d11 0x4223 : ClosedState 279 (0x2022008300400240000800000000000000000000, 0x4000000ca90080000000080000000000000000)) (br 72 (br 144 (k 4 5 0x9914d07711aab95a15a30cc1 0x4334 : ClosedState 279 (0x2023008300400200000801000000000000000000, 0x4000000ca900c0000000080000000000000000)) (k 5 9 0x2caa69391812725e410a2b8ee9a858caeb262a21291327e91161cb091e5fd3d 0x4444 : ClosedState 279 (0x2022008300400200000801000000000000000000, 0x4100000ca900c0000000080000000000000000))) (k 5 8 0xab21a588bf19c2c449837a42ab80abafe9a962c885944e48d2b460a4229a584bf8fd4f4c3 0x3223 : ClosedState 279 (0x2022008300400200000800000000000000000000, 0x4000000ca900c0000001080000000000000000)))) (br 71 (br 171 (br 144 (k 5 9 0x75c56c6f0c51aa2b817e2b83f0de468eb85f8ae1bd6526c354cd05a8314931766ab2a234c3 0x4223 : ClosedState 279 (0x8002023008300400200000000800000000000000000, 0x4000000ca90080000800080000000000000000)) (k 4 8 0x508b5152b68ae9482b89499ac8859446936334e9 0x5234 : ClosedState 279 (0x8002022008300400200000000800000000000000000, 0x4100000ca90080000800080000000000000000))) (k 4 8 0x2d456abe15c4293505726a4c8272749215fc9b 0x5223 : ClosedState 279 (0x2022008300400200000000800000000000000000, 0x800004000000ca90080000800080000000000000000))) (k 5 8 0x30c6704c8909392a2748ae0a118a5681422745724cd530c1d2305210888d55b52933557 0x4323 : ClosedState 279 (0x2022008300400200000000000000000000000000, 0x4000000ca90080000800880000000000000000))))) (br 102 (br 187 (br 160 (k 5 8 0x618d50c32ba4f8ce1ab167705750d596f20459cab0950bf5d4b3a527e8585b913a17e59da744487 0x4223 : ClosedState 279 (0x80000010022008300400240000000000000000000000000, 0x204000000ca90080000000000000000000000000)) (br 164 (k 5 8 0x21d752ca09f32eba9d20ae975584305292fc2cc671751ca1755b5610e517d5d49d21d11 0x4323 : ClosedState 279 (0x80000100022008300400240000000000000000000000000, 0x1204000000ca90080000000000000000000000000)) (k 3 4 0x2ea376b693e2da57487 0x5224 : ClosedState 279 (0x80000000022008300400240000000000000000000000000, 0x11204000000ca90080000000000000000000000000)))) (br 167 (k 5 8 0x30430e7484f9aa29d4d0548c9584152b0a9a9286187e85f4b791e748204e959c870fd29d41 0x4323 : ClosedState 279 (0x800022008300400240000000000000000000000000, 0x8000000204000000ca90080000000000000000000000000)) (br 177 (br 67 (br 171 (k 4 7 0x186b6a920a4b5e59d292162c54d 0x4333 : ClosedState 279 (0x208000022008300400240000000080000000000000000, 0x8000080204000000ca90080000000000000000000000000)) (br 179 (k 5 7 0x2ea11e888e90c3495410a0b261712faa091e9e83a461561684ba8634c34a54d 0x4443 : ClosedState 279 (0xa00000022008300400240000000080000000000000000, 0x8000880204000000ca90080000000000000000000000000)) (br 195 (k 5 8 0xc295f0694fd06b33e92b16a095b029d8b342c9a7a0b291e538b29d230549 0x5224 : ClosedState 279 (0x8000200000022008300400240000000080000000000000000, 0x8080880204000000ca90080000000000000000000000000)) (k 4 6 0x11a94ac21754454129a17544549 0x4444 : ClosedState 279 (0x200000022008300400240000000080000000000000000, 0x808080880204000000ca90080000000000000000000000000))))) (br 83 (br 166 (k 5 8 0x18f29224a6546294969d61018a5d51169cdf98663d29 0x5222 : ClosedState 279 (0x200400022008300400240000800000000000000000000, 0x8000080204000000ca90080000000080000000000000000)) (k 5 8 0x495a7584ae82348f09491a7e9750a94454108f15612515cc7a529e865c654504588c35d5a744549 0x4323 : ClosedState 279 (0x200000022008300400240000800000000000000000000, 0x80000c0204000000ca90080000000080000000000000000))) (k 5 8 0xa693d0b52c22ad411522b91e129534a48594570949aa2ce61a9a1422d54923d57 0x5222 : ClosedState 279 (0x200000022008300400240000000000000000000000000, 0x8000080204000000ca90080000800080000000000000000)))) (br 171 (k 5 7 0xbeb7688826c5d4a4b2a948d553406a8876cd954a53f 0x3223 : ClosedState 279 (0x8000022008300400240000000000000000000000000, 0x8020080204000000ca90080000000000000000000000000)) (br 179 (k 5 7 0x35529372214252aea8209290eafa7e030d752f4549214a54d 0x4333 : ClosedState 279 (0x800000022008300400240000000000000000000000000, 0x8020880204000000ca90080000000000000000000000000)) (k 5 8 0x16f2b6534a48ce0beb585d54d15f4f49f94923c222a494d0aea82b78ca97f4fca7 0x5223 : ClosedState 279 (0x22008300400240000000000000000000000000, 0x80a0880204000000ca90080000000000000000000000000))))))) (br 182 (br 158 (k 5 11 0x8759c58caf8b195f61c6249c850aea14e2ec5e8ab16a14e2845a9bb21def2beb391e15f59d7f 0x4323 : ClosedState 279 (0x4000004022008300400200000000000000000000000000, 0x204000000ca900c0000000000000000000000000)) (br 144 (k 5 7 0x2d655cb29820d3a9e57dab182a68538bb96718e55cad19519757cb38314688bd6555723d39 0x4323 : ClosedState 279 (0x4000000023008300400200000000000000000000000000, 0x604000000ca900c0000000000000000000000000)) (br 95 (br 171 (k 5 8 0x1524e4c50394ad1aa9a9510949aaa6aea06aaf22a494a9a4e591 0x4443 : ClosedState 279 (0x4008000022008300400200800000000000000000000000, 0x604100000ca900c0000000000000000000000000)) (k 5 10 0x338b794929ebb81525dc67058cd52223945710e47a821422b44e8a953567 0x4333 : ClosedState 279 (0x4000000022008300400200800000000000000000000000, 0x800604100000ca900c0000000000000000000000000))) (br 179 (br 67 (k 4 6 0x3f434450a221fa5446e8e553423539 0x4335 : ClosedState 279 (0x4800000022008300400200000000080000000000000000, 0x604100000ca900c0800000000000000000000000)) (k 5 7 0x7e95115239429c29c574c5872aead391ea0815a29a62b4e57c8f15118a5345357529d39 0x4323 : ClosedState 279 (0x4800000022008300400200000000000000000000000000, 0x604100000ca900c0800000080000000000000000))) (k 5 9 0x888e55ad8704da9e0e561cb196f1ab2de5091e29e5bca769c39557 0x4335 : ClosedState 279 (0x4000000022008300400200000000000000000000000000, 0x80000604100000ca900c0800000000000000000000000)))))) (br 177 (br 71 (br 164 (k 4 7 0x31c1af32e94aeaab89093d3044f511 0x4323 : ClosedState 279 (0x200100022008300400200000000800000000000000000, 0x400000204000000ca900c0000000000000000000000000)) (br 68 (k 4 7 0x8707290e2fc90a9a50429a489810c16653d 0x5234 : ClosedState 279 (0x200000022008300400200000000900000000000000000, 0x400010204000000ca900c0000000000000000000000000)) (br 148 (k 5 9 0xab814ef78de142438654c894ed3acea6839469122a08b783054d61ccb8be94d59d3d 0x4443 : ClosedState 279 (0x200000032008300400200000000800000000000000000, 0x400010204000000ca900c0000000100000000000000000)) (k 4 7 0x8885d45eace72a8255d79 0x4443 : ClosedState 279 (0x200000022008300400200000000800000000000000000, 0x400010205000000ca900c0000000100000000000000000))))) (br 95 (k 5 6 0x47c152458ce152274a72b4282bc8a694114d2825093d4a4fd 0x5234 : ClosedState 279 (0x200000022008300400200800000000000000000000000, 0x400000204000000ca900c0000000800000000000000000)) (br 99 (k 4 6 0x5382ea3396729da709094e24d6b 0x5225 : ClosedState 279 (0x200000022008300400208000000000000000000000000, 0x400000204000000ca900c0800000800000000000000000)) (br 83 (br 126 (k 4 5 0x1412feb389a888a82ba93d 0x5234 : ClosedState 279 (0x200000022008340400200000800000000000000000000, 0x400000204000000ca900c8800000800000000000000000)) (k 5 8 0x292ab8a49752d61e46552953429a5257f0524ab5fd3d30459cba82ad7f4f511 0x5224 : ClosedState 279 (0x200000022008300400200000800000000000000000000, 0x400000204000004ca900c8800000800000000000000000))) (k 5 7 0x2d4a11a22ae5bc9b0930b593a4a4558d66085349e9572842eaab93d26cfd 0x4223 : ClosedState 279 (0x200000022008300400200000000000000000000000000, 0x400000204000000ca900c8800800800000000000000000)))))) (br 67 (k 5 7 0x5acabaea9a94d30416b18ebc8ab9929a82fad396b5bc1f575504fd 0x4444 : ClosedState 279 (0x22008300400200000000080000000000000000, 0x420000204000000ca900c0000000000000000000000000)) (br 99 (k 4 5 0x48458829a9091ed582924aaea48595 0x5224 : ClosedState 279 (0x22008300400208000000000000000000000000, 0x420000204000000ca900c0000000080000000000000000)) (br 83 (k 4 6 0x5d57f30454460a4a3f41523f5951755fd4d 0x5225 : ClosedState 279 (0x22008300400200000800000000000000000000, 0x420000204000000ca900c8000000080000000000000000)) (k 5 9 0x6aaee494bc97e16f2b4608d524aba9672422ae15a4848f16713e1aabb8a92fc67 0x4333 : ClosedState 279 (0x22008300400200000000000000000000000000, 0x420000204000000ca900c8000800080000000000000000)))))))))
  have closed2 : ClosedState 279 (0x22008300000000000000000000000000000000, 0x40000008e802aa000000000000000000000000) :=
    (br 116 (br 102 (br 146 (br 187 (k 5 8 0x17a7e8c78c95ed650675654b0d505e9fab2a7e1364a4ba8614ad9b25b85e8b73f541 0x4323 : ClosedState 279 (0x80000000026008300100040000000000000000000000000, 0x40000008e802aa000000000000000000000000)) (k 5 6 0x10a0ae315630b7a16a785d54129a2deac96e17b5642e2648d553d57 0x5234 : ClosedState 279 (0x26008300100040000000000000000000000000, 0x80000000040000008e802aa000000000000000000000000))) (br 90 (br 91 (k 5 7 0xb0a7a292ba8aa2ae5244ec4a54928241842c4f26c7913d2b231a594ba9635053f 0x4443 : ClosedState 279 (0x220083001000400c0000000000000000000000, 0x44000008e802aa000000000000000000000000)) (k 4 6 0x14a858ba9aab389890b21c35507 0x4223 : ClosedState 279 (0x22008300100040040000000000000000000000, 0x44000008e802aa080000000000000000000000))) (k 5 8 0x2ac1aaa6a163f4252ba93d16327e5bcb71692ea2eabb8b196f16f4f4a696ebd82ce5e8b75d45dd653f541 0x4443 : ClosedState 279 (0x22008300100040000000000000000000000000, 0x44000008e802aa040000000000000000000000)))) (br 152 (k 5 7 0x15b4f43945f54d0bd3f56b021d6f3940b95c4bd3f4a6a9e0bb9561fab78b936541 0x4323 : ClosedState 279 (0x122008300100000000000000000000000000000, 0x40000008e802ea000000000000000000000000)) (br 157 (br 90 (k 5 9 0x165282564b08869b217735426cb720ebd84d8d91070ac93d242418106abaca4f4912dcd562426cc5 0x4323 : ClosedState 279 (0x2022008300100000040000000000000000000000, 0x140000008e802ea000000000000000000000000)) (br 76 (k 5 7 0xd5242a683552105f4d555d514349e829a62aae0b92faab9775e515 0x5234 : ClosedState 279 (0x2022008300100000000010000000000000000000, 0x140000008e802ea040000000000000000000000)) (br 69 (br 131 (k 3 6 0x315611ca3549e965 0x4323 : ClosedState 279 (0x2022008b00100000000000200000000000000000, 0x140000008e802ea040010000000000000000000)) (br 171 (k 5 7 0xb296e3242b65b9aa14d2c44d98a15118ab7a9e0a698a6a8b116e2e56b 0x4334 : ClosedState 279 (0x8002022008300100000000000200000000000000000, 0x140000808e802ea040010000000000000000000)) (k 4 6 0x6242a2868c1a9a3065bd6b16f505a7 0x4666 : ClosedState 279 (0x2022008300100000000000200000000000000000, 0x8000140000808e802ea040010000000000000000000)))) (k 4 5 0x3755114d12262aae27a26d41 0x4334 : ClosedState 279 (0x2022008300100000000000000000000000000000, 0x140000008e802ea040010200000000000000000))))) (br 92 (br 172 (k 5 7 0x5b85448b1513025ad252f458c27a458bb88b494b72166a85d49d14f454c9 0x4334 : ClosedState 279 (0x10000022008300100000100000000000000000000000, 0x2140000008e802ea000000000000000000000000)) (br 177 (k 4 6 0x16e92a825e85049d32427a27a9296e42cd5 0x5224 : ClosedState 279 (0x200000022008300100000100000000000000000000000, 0x10002140000008e802ea000000000000000000000000)) (k 5 9 0xc91aa5f45c45d5571893063125ad7532a29692acea89210bd2fa43541 0x4333 : ClosedState 279 (0x22008300100000100000000000000000000000, 0x210002140000008e802ea000000000000000000000000)))) (k 5 8 0x5352110d5445343f50d3246e86e96a09d5445a8a8851ace29a2e22650d1dc5444e90e0fd4349732525 0x4444 : ClosedState 279 (0x22008300100000000000000000000000000000, 0x2140000008e802ea100000000000000000000000)))))) (br 114 (br 106 (br 102 (k 5 7 0x59cab93aac8534b6ace2b22babb963159172b696ea085dd4b0acacea0852d592d2b68bb9592dd25 0x4223 : ClosedState 279 (0x22008300040440000000000000000000000000, 0x40000008f802aa000000000000000000000000)) (br 92 (br 126 (k 3 5 0xb74d49e84988b4a563 0x5223 : ClosedState 279 (0x22008340040400100000000000000000000000, 0x40000008f802ea000000000000000000000000)) (br 91 (br 177 (k 4 7 0x28447850a4a07317a4791f20c08569c570e65588b 0x4333 : ClosedState 279 (0x200000022008300040400180000000000000000000000, 0x40000048f802ea000000000000000000000000)) (k 5 8 0x1415dd0d31656c116c5b4a14127ec58a0aeebc8458b5a1a284544aeaf255d3b 0x5234 : ClosedState 279 (0x22008300040400180000000000000000000000, 0x200000040000048f802ea000000000000000000000000))) (k 3 3 0x9d9462f22f493 0x4335 : ClosedState 279 (0x22008300040400100000000000000000000000, 0x40000048f802ea080000000000000000000000)))) (br 87 (br 187 (k 5 8 0xac9295043e4c49292d4252aca4a468c182da674a560c94ab24ed35 0x5245 : ClosedState 279 (0x80000000022008300040400008000000000000000000000, 0x40000008f802ea100000000000000000000000)) (k 5 6 0x1512c656d8f16b2f626abfab217b08b21453d8d56567 0x4444 : ClosedState 279 (0x22008300040400008000000000000000000000, 0x80000000040000008f802ea100000000000000000000000))) (br 157 (br 82 (k 5 6 0x5bb1a54541015c832dc55d352d40ae41d510b32dcd1 0x4323 : ClosedState 279 (0x2022008300040400000400000000000000000000, 0x40000008f802ea108000000000000000000000)) (k 5 7 0x21a28557086a82bb91a08392645841d5d2b255cb54d41264b85bc49a1a418a097f41c1562b96f62cb7 0x5223 : ClosedState 279 (0x2022008300040400000000000000000000000000, 0x40000008f802ea108400000000000000000000))) (k 4 7 0xb69355dc5059518c4d4b39562b22ad4d 0x4444 : ClosedState 279 (0x22008300040400000000000000000000000000, 0x2040000008f802ea108000000000000000000000)))))) (br 124 (br 90 (k 4 9 0x14b2b241caba6a4e89d82b8b710e989415bc5c929 0x4335 : ClosedState 279 (0x22008310040000040000000000000000000000, 0x40000008f806aa000000000000000000000000)) (k 5 10 0x9326a21c5b4374beaa28885b4b705b8baada66a2241d4110702f4b741c9493621c21d3b15e2e48b 0x4443 : ClosedState 279 (0x22008310040000000000000000000000000000, 0x40000008f806aa040000000000000000000000))) (br 94 (br 90 (k 0 0 0x0 0x3223 : ClosedState 279 (0x22008300040000440000000000000000000000, 0x40000018f806aa000000000000000000000000)) (br 146 (k 5 8 0x1720fe2dc2dd4113d04dab2bd84bc5bab216ea0adab78bb8338574b32dd7b4a4cd 0x4323 : ClosedState 279 (0x26008300040000400000000000000000000000, 0x40000018f806aa040000000000000000000000)) (br 69 (k 5 9 0x3645588708395726c43ade2d294a6216f2d65b95710e2fa83a7625e504b9 0x4323 : ClosedState 279 (0x22008300040000400000200000000000000000, 0x44000018f806aa040000000000000000000000)) (k 5 8 0x1fa564a682b2bb93a2ad110a91720b916e97854a22b685dc244b72ac5c9b2a0929 0x4443 : ClosedState 279 (0x22008300040000400000000000000000000000, 0x44000018f806aa040000200000000000000000))))) (br 88 (k 5 8 0xa695d4c4ac8ab8b74ec8b0b7a624a4ac93b2d405bcb726d5d4ecd1 0x4334 : ClosedState 279 (0x22008300040000010000000000000000000000, 0x40000018f806aa400000000000000000000000)) (br 91 (k 5 7 0x5bc5bcab9162d42deae9a23165b4b78a49413445dcac94d494cd15d16a2b62de5d4cd50531 0x4334 : ClosedState 279 (0x22008300040000080000000000000000000000, 0x40000018f806aa410000000000000000000000)) (br 179 (k 5 7 0x18a2954f0a0af62a4494a68b7846ad22a5415b4cd14118a22d31 0x4335 : ClosedState 279 (0x800000022008300040000000000000000000000000000, 0x40000018f806aa490000000000000000000000)) (k 4 8 0x2356f5b54b3345348b28214b5642bab6a765bcd1 0x4334 : ClosedState 279 (0x22008300040000000000000000000000000000, 0x800000040000018f806aa490000000000000000000000)))))))) (br 124 (br 110 (br 154 (k 5 8 0xb09750518995449d05d56f55cb56542a255d310a893a5bc2d4d54ed6b04c4ad55d4f 0x4334 : ClosedState 279 (0x422008310004000000000000000000000000000, 0x40000008fc02aa000000000000000000000000)) (k 5 9 0x544ac96115959c2dea8a622ce28cb0951272688d50baa622a28884f4cd27653ca8857a72b08a88b535565 0x5224 : ClosedState 279 (0x22008310004000000000000000000000000000, 0x440000008fc02aa000000000000000000000000))) (br 102 (k 4 5 0x584354b51a253c34458c5bd312dd3d 0x5227 : ClosedState 279 (0x22008310000040000000000000000000000000, 0x40000008fc42aa000000000000000000000000)) (k 5 7 0x8d083af65453d0d52d629caba6a27a5dc8393613a5042d64e9574d531 0x5223 : ClosedState 279 (0x22008310000000000000000000000000000000, 0x40000008fc42ea000000000000000000000000)))) (br 106 (k 4 6 0x26431226567544176aba9a14d59caf 0x4335 : ClosedState 279 (0x22008300000400000000000000000000000000, 0x40000018fc02aa000000000000000000000000)) (k 5 8 0xbaa6226a53453c29cb584d499152a794a98a1616714d2741652949914627e58cc08af5350d53cc9 0x5224 : ClosedState 279 (0x22008300000000000000000000000000000000, 0x40000018fc06aa000000000000000000000000))))))
  have closed3 : ClosedState 279 (0x22008300040002000000080000000000000000, 0x40000008a802a0080000000000000000000000) :=
    (br 171 (br 183 (br 157 (k 0 0 0x0 0x4666 : ClosedState 279 (0x8008002022008300040002000000080000000000000000, 0x40000008a802a0080000000000000000000000)) (br 154 (br 182 (k 3 4 0x6559b0c12ea605a3 0x4444 : ClosedState 279 (0xc008000422008300040002000000080000000000000000, 0x2040000008a802a0080000000000000000000000)) (br 200 (k 5 12 0x17308f8bf74cd7b360ad29eb59812ca57cca97731e08f4a4a7aea2fda3 0x5223 : ClosedState 279 (0x100008008000422008300040002000000080000000000000000, 0x4000002040000008a802a0080000000000000000000000)) (k 4 6 0x654d1aea5643125695917e4bd73 0x4444 : ClosedState 279 (0x8008000422008300040002000000080000000000000000, 0x100004000002040000008a802a0080000000000000000000000)))) (k 5 8 0x7eb123856b066cd191eb28fd545310396be97a2beaca4a0fd5d4b69a34c45dcac9654a54b 0x4323 : ClosedState 279 (0x8008000022008300040002000000080000000000000000, 0x2440000008a802a0080000000000000000000000)))) (br 143 (br 148 (k 5 7 0xdd95aa69353842ea59cc8a9a4d56309a95a17526c635353041629a868cb5b225e54d3f531 0x4444 : ClosedState 279 (0x8000032808300040002000000080000000000000000, 0x8000000040000008a802a0080000000000000000000000)) (k 4 8 0x2ba988c8a6a0172d7ad661d4f0bb99b3f5914d57d 0x4444 : ClosedState 279 (0x8000022808300040002000000080000000000000000, 0x8000000050000008a802a0080000000000000000000000))) (br 133 (br 148 (k 4 7 0xba8d398759d6308f5654d0478b956535 0x4335 : ClosedState 279 (0x800003200a300040002000000080000000000000000, 0x8000000040800008a802a0080000000000000000000000)) (k 5 8 0xac9753229a8b38525a723c1792b247a9a9285c88f14f5d423d914d57d1af0c114635e47b3a2ccf1 0x4323 : ClosedState 279 (0x800002200a300040002000000080000000000000000, 0x8000000050800008a802a0080000000000000000000000))) (br 233 (br 63 (k 5 9 0xa69365245f9351793f416d2b47ea624942fa3c8bf16a9a97215a1e41356bca7aea644ac967604f1 0x4443 : ClosedState 279 (0x20000000000000008000022008300040002000000088000000000000000, 0x8000000040802008a802a0080000000000000000000000)) (br 148 (k 4 7 0xba9590c0b4658d4d64426aba9592bea4967 0x4323 : ClosedState 279 (0x20000000000000008000032008300040002000000080000000000000000, 0x8000000040802008a802a0080000008000000000000000)) (k 5 10 0xfd24a1594c49a93657c1352e418969cd7a9a4d48f58c4d4b394966d7d16d30223c5d4c89594d4f1 0x4323 : ClosedState 279 (0x20000000000000008000022008300040002000000080000000000000000, 0x8000000050802008a802a0080000008000000000000000)))) (br 148 (k 4 7 0x26c564af91e2fcbc8af84d8bf5342fc47a6ac8967 0x5223 : ClosedState 279 (0x8000032008300040002000000080000000000000000, 0x20000000000008000000040802008a802a0080000000000000000000000)) (k 5 9 0x1fad091524a4d42f27e8d39873364d4af91e0bca96929352ce5cafa14d24ab68a69595442da5648f4d4f1 0x4323 : ClosedState 279 (0x8000022008300040002000000080000000000000000, 0x20000000000008000000050802008a802a0080000000000000000000000))))))) (br 179 (br 183 (br 151 (k 5 8 0x1e2372d39870dd31263c1c75b5952cadcb16a885b4acb722c417271c2dae9b4edc8ba842da75f4b158d41 0x5222 : ClosedState 279 (0x88000000a2008300040002000000080000000000000000, 0x8000040000008a802a0080000000000000000000000)) (br 211 (k 5 9 0x15116350466d4b151047a821411fc598c491ee9ac6252504f5a967e82b447ac65cd11 0x4323 : ClosedState 279 (0x80000008800000022008300040002000000080000000000000000, 0x80000c0000008a802a0080000000000000000000000)) (k 5 10 0xcd91e0a8b362f8709513162a2928312988b49895b59b14b67c6258b3f43f50b23de3 0x4443 : ClosedState 279 (0x8800000022008300040002000000080000000000000000, 0x800000000080000c0000008a802a0080000000000000000000000)))) (br 143 (k 5 8 0x2b430415158c8f2b50d1634a54d14d16329a9482e4e129a187535294c4fd 0x5222 : ClosedState 279 (0x800000022808300040002000000080000000000000000, 0x8008000040000008a802a0080000000000000000000000)) (br 133 (br 160 (br 220 (k 5 7 0xba96d2b21875b4acaa20ab17297831656ada5345b4b523d63 0x4443 : ClosedState 279 (0x1000000000080001002200a300040002000000080000000000000000, 0x8008000040800008a802a0080000000000000000000000)) (k 5 9 0x548478a33443e49495a16b2b44c86703d4acaba5d59f02445ab125e5a758c8f1592ccb1 0x5222 : ClosedState 279 (0x80001002200a300040002000000080000000000000000, 0x10000000008008000040800008a802a0080000000000000000000000))) (k 5 9 0x92b163c45c8166b49892b22babcafa08f58d295345343b4b294d1f2b68162cfa4aac82b54d58d3d 0x4223 : ClosedState 279 (0x80000002200a300040002000000080000000000000000, 0x8008010040800008a802a0080000000000000000000000))) (br 233 (br 63 (br 151 (k 5 9 0xb4abe0c4a1ab19695340c5b72b698906249d0a915a2fcab684fd58d4102b4518fd2ad8b1e22e551 0x4323 : ClosedState 279 (0x200000000000008000000a2008300040002000000088000000000000000, 0x8008000040802008a802a0080000000000000000000000)) (br 81 (k 3 4 0x18b2ee568dd 0x4323 : ClosedState 279 (0x20000000000000800000022008300040002000200088000000000000000, 0x80080000c0802008a802a0080000000000000000000000)) (k 5 8 0x1fac58282534ab5f4544b921a3d83c8c09890a8ac63da4a26470c29a22282534a88bf09e94158c6b3f5a7 0x4323 : ClosedState 279 (0x20000000000000800000022008300040002000000088000000000000000, 0x80080000c0802008a802a0080200000000000000000000)))) (k 4 5 0x2a423ce153434e548a69c2b195f 0x4444 : ClosedState 279 (0x20000000000000800000022008300040002000000080000000000000000, 0x8008000040802008a802a0080000008000000000000000))) (k 4 7 0x11e6ed4d1bb4945452f08686ed6d2b278aa257d6b 0x4323 : ClosedState 279 (0x800000022008300040002000000080000000000000000, 0x20000000000008008000040802008a802a0080000000000000000000000)))))) (br 195 (br 151 (br 183 (k 4 8 0x2daa0832a62459a1657dc718b3462e44c95f23d51 0x4223 : ClosedState 279 (0x80080000000a2008300040002000000080000000000000000, 0x808000040000008a802a0080000000000000000000000)) (k 5 9 0x2a25356302e5d358cd59a357c930375511722cd352d206b58cb49734f405f62d635050b 0x5222 : ClosedState 279 (0x80000000000a2008300040002000000080000000000000000, 0x8808000040000008a802a0080000000000000000000000))) (br 136 (k 5 8 0xa78b314f14c5bca891ed388588f28c5d4504a69756bca487091e5456b 0x5223 : ClosedState 279 (0x8000000000022018300040002000000080000000000000000, 0x8080000c0000008a802a0080000000000000000000000)) (br 126 (br 158 (k 4 6 0x1a70a896369cb2ade16d23d5f 0x4443 : ClosedState 279 (0x8000000004022008340040002000000080000000000000000, 0x8080000c0010008a802a0080000000000000000000000)) (br 186 (k 5 7 0xa68b7a821952eec582d2c590d655bb179086932c48b969d4f 0x3223 : ClosedState 279 (0x8040000000022008340040002000000080000000000000000, 0x8080040c0010008a802a0080000000000000000000000)) (k 4 6 0xb19692be4796b0ae94169cb58a796b28d91 0x4333 : ClosedState 279 (0x8000000000022008340040002000000080000000000000000, 0x408080040c0010008a802a0080000000000000000000000)))) (br 166 (br 81 (k 3 7 0x1512da4790b5ac4d973 0x5225 : ClosedState 279 (0x8000000400022008300040002000200080000000000000000, 0x8080000c0010048a802a0080000000000000000000000)) (br 96 (k 5 8 0x1b323c08f252afaea5cc11e49ac6d381e2858d647d6b 0x5222 : ClosedState 279 (0x8000000400022008300040003000000080000000000000000, 0x8080000c0010048a802a0080200000000000000000000)) (k 5 6 0xd990b0932162e68f84991f23da70479261295ccc296d47d6b 0x5234 : ClosedState 279 (0x8000000400022008300040002000000080000000000000000, 0x8080000c0010048a802a1080200000000000000000000)))) (k 3 3 0x9a89aaea23e5d549 0x4334 : ClosedState 279 (0x8000000000022008300040002000000080000000000000000, 0x8084000c0010048a802a0080000000000000000000000)))))) (br 187 (br 151 (k 5 9 0xd596d16d3161a917d5f5bd250b6ade0c58d6d5862dab5bd4b043455ba65bcfd1c2b1a822965d549 0x4333 : ClosedState 279 (0x800000000a2008300040002000000080000000000000000, 0x8000808000040000008a802a0080000000000000000000000)) (br 136 (br 148 (k 3 5 0x5754b2ca56442d49 0x4323 : ClosedState 279 (0x80000000032018300040002000000080000000000000000, 0x80008080000c0000008a802a0080000000000000000000000)) (k 5 7 0xbf0bf5ac4d8c5946292574ac8a5af22ea52d8b15916d2ba5ad3116d16d2ea7e85198b26d415bc9d 0x4334 : ClosedState 279 (0x80000000022018300040002000000080000000000000000, 0x80008080000d0000008a802a0080000000000000000000000))) (br 146 (br 160 (k 5 9 0x14f16374c69ca59636ac52cac96b071d6329e5e4fd2b22965656d69d6f 0x5234 : ClosedState 279 (0x80000010026008300040002000000080000000000000000, 0x80008080000c0010008a802a0080000000000000000000000)) (k 4 6 0x316dd96b0d3b560b694f565a75bd4b 0x4334 : ClosedState 279 (0x80000000026008300040002000000080000000000000000, 0x80008080100c0010008a802a0080000000000000000000000))) (br 126 (br 160 (k 5 8 0x9b28c6ac51b1217e1a3356b7a9e5742ea71d9158da7053cad1a226253cbf5bd6b 0x4223 : ClosedState 279 (0x80000010022008340040002000000080000000000000000, 0x80008080000c4010008a802a0080000000000000000000000)) (k 4 7 0x5b5792baa5a6205d45fadeb5a9e52d35 0x4323 : ClosedState 279 (0x80000000022008340040002000000080000000000000000, 0x80008080100c4010008a802a0080000000000000000000000))) (k 3 4 0x85a52a4959 0x4335 : ClosedState 279 (0x80000000022008300040002000000080000000000000000, 0x80008080000c4010048a802a0080000000000000000000000)))))) (k 4 9 0x29a5d47eabe58c9794b0a31fa17557c51a164d8bf 0x4223 : ClosedState 279 (0x22008300040002000000080000000000000000, 0x8080808000040000008a802a0080000000000000000000000))))))
  have closed4 : ClosedState 279 (0x22008300400002000000000000000000000000, 0x40000008ad43a0000000000000000000000000) :=
    (br 102 (br 164 (br 96 (k 4 7 0xab91e29c9b0ab5947a862ca72da21d75 0x4323 : ClosedState 279 (0x100022008300400043000000000000000000000000, 0x40000008ad43a0000000000000000000000000)) (br 136 (br 182 (k 5 7 0xa959455cb18508bf18b1423caea31623c5999b664a5053ac65d4c5 0x4444 : ClosedState 279 (0x4000100022018300400042000000000000000000000000, 0x40000008ad43a1000000000000000000000000)) (k 4 5 0xba95723c59462b2e1295dc18a4787f58d7b 0x4443 : ClosedState 279 (0x100022018300400042000000000000000000000000, 0x4000000040000008ad43a1000000000000000000000000))) (br 131 (k 5 9 0x27658c5848d152bd8ba82c6bdb625d5c133a14d26c54a3eb68ae8948c758d5f 0x4323 : ClosedState 279 (0x100022008b00400042000000000000000000000000, 0x40010008ad43a1000000000000000000000000)) (k 4 6 0x5d4ab8b68c515715f2ea55d6d23d2f 0x4223 : ClosedState 279 (0x100022008300400042000000000000000000000000, 0x40010808ad43a1000000000000000000000000))))) (br 148 (br 157 (br 174 (k 5 8 0x5848885dd8b1572de5dd6d08f0cec38c396158cfd05bd7b2fcd5 0x3223 : ClosedState 279 (0x40002032008300400042000000000000000000000000, 0x100040000008ad43a0000000000000000000000000)) (k 5 9 0x539fab1883abe2c603f9660d5234cab3a14662b760a3295915b557 0x3223 : ClosedState 279 (0x2032008300400042000000000000000000000000, 0x40100040000008ad43a0000000000000000000000000))) (br 160 (br 182 (k 5 7 0x58c284b52ce17a575753f45bc32265cc6b4eb1a4a0c7574d5 0x5234 : ClosedState 279 (0x4000010032008300400042000000000000000000000000, 0x102040000008ad43a0000000000000000000000000)) (br 177 (br 126 (k 5 11 0x2eacb8598a111e0d297569c47ade61c8714ec88494ba94ec583329e9915d42e2ba99149567 0x5222 : ClosedState 279 (0x200010032008340400042000000000000000000000000, 0x4000102040000008ad43a0000000000000000000000000)) (k 3 4 0xcbaf65d525 0x4323 : ClosedState 279 (0x200010032008300400042000000000000000000000000, 0x4000102040000048ad43a0000000000000000000000000))) (k 3 5 0x146baaba7e925 0x4333 : ClosedState 279 (0x10032008300400042000000000000000000000000, 0x4200102040000008ad43a0000000000000000000000000)))) (br 158 (k 5 8 0x534ba89297526c2ea574b78ce304b357c5c461c3f43facea69970c70a11361752844d91e31d0757d63 0x5234 : ClosedState 279 (0x4032008300400042000000000000000000000000, 0x112040000008ad43a0000000000000000000000000)) (br 166 (br 177 (br 98 (k 3 4 0xb396115d5fc8f 0x5222 : ClosedState 279 (0x200400032008300400046000000000000000000000000, 0x116040000008ad43a0000000000000000000000000)) (br 63 (k 4 5 0x1912feab8b68d39fab395f 0x4443 : ClosedState 279 (0x200400032008300400042000000008000000000000000, 0x116040000008ad43a4000000000000000000000000)) (k 5 9 0xe0abe2425d56d05b5a536a654a515d5d428421c5392235264479254fd0a519102b9422fd8d494a9 0x5234 : ClosedState 279 (0x200400032008300400042000000000000000000000000, 0x116040000008ad43a4000000008000000000000000)))) (k 4 6 0xc50b397aba8c88c517518a4849b19547d57 0x4335 : ClosedState 279 (0x400032008300400042000000000000000000000000, 0x200116040000008ad43a0000000000000000000000000))) (k 4 6 0x1673f46a8be8c55843165f97f18a5d577 0x4226 : ClosedState 279 (0x32008300400042000000000000000000000000, 0x516040000008ad43a0000000000000000000000000)))))) (br 84 (br 158 (k 5 10 0xb395f20e08d16a7e9815842c60b31425bc6714643ace41cab079019d9726c2ccb514e13659c7958cc7 0x4443 : ClosedState 279 (0x4022008300400042001000000000000000000000, 0x100050000008ad43a0000000000000000000000000)) (br 160 (k 5 6 0xa5635110b598b58c2e2c5b329284943cade3165b466433b4a17e29d6558cfd 0x4443 : ClosedState 279 (0x10022008300400042001000000000000000000000, 0x104050000008ad43a0000000000000000000000000)) (k 5 10 0xf23145086e40ab2c2c0b726656552c6054d49430521 0x5222 : ClosedState 279 (0x22008300400042001000000000000000000000, 0x114050000008ad43a0000000000000000000000000)))) (br 124 (k 4 6 0x5d45d56157c2c65ec14abaada88a822be30521 0x5223 : ClosedState 279 (0x22008310400042000000000000000000000000, 0x100050000008ad43a0001000000000000000000000)) (br 100 (br 144 (k 2 3 0x5346a8c1 0x4333 : ClosedState 279 (0x23008300400052000000000000000000000000, 0x100050000018ad43a0001000000000000000000000)) (br 160 (k 5 8 0xb682756d28c6a8538538f214e2842cc5f8a15dc2856d5d45c45594d14214e31d9958cfd 0x5223 : ClosedState 279 (0x10022008300400052000000000000000000000000, 0x100051000018ad43a0001000000000000000000000)) (k 3 6 0x594b696352ca6971 0x4323 : ClosedState 279 (0x22008300400052000000000000000000000000, 0x110051000018ad43a0001000000000000000000000)))) (k 5 7 0x2ba2ca1755b56157c5ed4124227a5041635ed415c525 0x4333 : ClosedState 279 (0x22008300400042000000000000000000000000, 0x100050000018ad43b0001000000000000000000000))))))) (br 99 (br 89 (k 5 6 0x4991169c30444a7a14d42cb7a5e25e1292be498e23f563 0x5234 : ClosedState 279 (0x2200830040000a020000000000000000000000, 0x40000008ad43e0000000000000000000000000)) (k 5 7 0x27ab685daa2179252489391395b5350b3a7a1391e54d08f58d0b 0x4323 : ClosedState 279 (0x2200830040000a000000000000000000000000, 0x40000008ad43e0020000000000000000000000))) (br 75 (br 157 (k 5 7 0x1512ae10718a4997e18b16169ccbaa25753d0bf18a0afb4e4797665d21 0x5245 : ClosedState 279 (0x2022008300400002000008000000000000000000, 0x40000008ad43e8000000000000000000000000)) (br 167 (k 4 5 0x14108f2acaf9210bf1632ea648ba9575e54d 0x5245 : ClosedState 279 (0x800022008300400002000008000000000000000000, 0x2040000008ad43e8000000000000000000000000)) (br 122 (k 5 8 0x534ae852d5f29a2be55d0b15f2ca4681e4a329662a7227252d21 0x4334 : ClosedState 279 (0x22008304400002000008000000000000000000, 0x802040000008ad43e8000000000000000000000000)) (br 177 (k 5 9 0x5c83c8c51d4a6852c8d26a3152924c27a9a94b65c4a455d3547c2e45853d26a5350b 0x4323 : ClosedState 279 (0x200000022008300400002000008000000000000000000, 0x80204000000cad43e8000000000000000000000000)) (br 165 (k 3 4 0x57c57c59a3e0fd534bf 0x4223 : ClosedState 279 (0x200022008300400002000008000000000000000000, 0x20080204000000cad43e8000000000000000000000000)) (k 5 11 0xbb216d39975d465d394f55f2a22be50430a435755342162ec6f545671391355341029c9354bd57 0x4223 : ClosedState 279 (0x22008300400002000008000000000000000000, 0x200a0204000000cad43e8000000000000000000000000))))))) (br 95 (br 90 (k 4 5 0xb6aae9493b1410aba52b68bb97b4ed07 0x5245 : ClosedState 279 (0x22008300400002840000000000000000000000, 0x40000008ad43e8000008000000000000000000)) (br 78 (br 131 (k 5 6 0x1295342eaa6ada2da1415b53557429ab69612764d551 0x4444 : ClosedState 279 (0x22008b00400002800040000000000000000000, 0x40000008ad43e8040008000000000000000000)) (k 5 7 0x11a3f48584789314619d6716f2ea26a2524e49a9fa2b8ca89a8fd2725456d11d57 0x5223 : ClosedState 279 (0x22008300400002800040000000000000000000, 0x40000808ad43e8040008000000000000000000))) (k 4 5 0x1fa42c12a29a90a9eb380f262a425b557 0x4323 : ClosedState 279 (0x22008300400002800000000000000000000000, 0x40000008ad43e8040048000000000000000000)))) (br 71 (br 131 (br 157 (k 2 3 0x2a25855f 0x4323 : ClosedState 279 (0x2022008b00400002000000800000000000000000, 0x40000008ad43e8800008000000000000000000)) (br 182 (k 5 6 0xa88a095f26a5352f1970b35bc58caeabe1fa304ae95159d3d 0x4335 : ClosedState 279 (0x4000000022008b00400002000000800000000000000000, 0x2040000008ad43e8800008000000000000000000)) (k 4 7 0x4a8a894d4bc2845689495f2d4a88c14f563 0x4323 : ClosedState 279 (0x22008b00400002000000800000000000000000, 0x4000002040000008ad43e8800008000000000000000000)))) (br 171 (k 5 9 0x13a9c8a6897a6ab182ce9c894a6a29a26a2bb36518a893926a97ada53c12923428cc54853b 0x4223 : ClosedState 279 (0x8000022008300400002000000800000000000000000, 0x40000808ad43e8800008000000000000000000)) (k 5 9 0x4e44e94f2a22824f42ec4e951272a68574baa7aafada2825356309d08d24c62cbdade29a2c69e94f42c67 0x5223 : ClosedState 279 (0x22008300400002000000800000000000000000, 0x8000040000808ad43e8800008000000000000000000)))) (k 5 8 0x359564a4af89c89c8a5adaaf94f13529e6554d05d4ad4d462a52ab82eca893d5b507 0x4334 : ClosedState 279 (0x22008300400002000000000000000000000000, 0x40000008ad43e8800008800000000000000000)))))))
  have closed5 : ClosedState 279 (0x22008300004002000000000000000000000000, 0x40000009ed02a0000000000000000000000000) :=
    (br 122 (br 106 (k 5 8 0x8d5653929e2be9e94d0ac8a34e490aae27241ca687e8534fd4e457d2159caf 0x4335 : ClosedState 279 (0x22008304004402000000000000000000000000, 0x40000009ed02a0000000000000000000000000)) (br 78 (br 190 (k 5 8 0x2625740a357535624991f225e41d590c10b1182294baa5e41d49 0x4333 : ClosedState 279 (0x400000000022008304004002000040000000000000000000, 0x40000009ed06a0000000000000000000000000)) (br 183 (k 5 7 0x3a98241d590caaea9886555915941c7ea7a33229c4f41954bc99564d910757535 0x5234 : ClosedState 279 (0x8000000022008304004002000040000000000000000000, 0x400000000040000009ed06a0000000000000000000000000)) (br 131 (k 3 4 0x13504d88d4e559 0x5245 : ClosedState 279 (0x22008b04004002000040000000000000000000, 0x408000000040000009ed06a0000000000000000000000000)) (br 126 (k 3 4 0x4f49a852ca736571 0x4444 : ClosedState 279 (0x22008344004002000040000000000000000000, 0x408000000040000809ed06a0000000000000000000000000)) (k 5 8 0x4d452caf96b09d9460af10eaf932ac89d95f4d5391491634d42640a7265392eab59955652f 0x4444 : ClosedState 279 (0x22008304004002000040000000000000000000, 0x408000000040000849ed06a0000000000000000000000000)))))) (k 5 8 0x2ea0a309094653a961672653d4bc36428d711711469a9313f415f2b2439674f507 0x4223 : ClosedState 279 (0x22008304004002000000000000000000000000, 0x40000009ed06a0000040000000000000000000)))) (br 124 (br 158 (br 131 (k 4 8 0x58cc396f32ea886685890eafb1615954567 0x4444 : ClosedState 279 (0x4022008b10004002000000000000000000000000, 0x4000000ded02a0000000000000000000000000)) (k 5 9 0x2a21b2b08b199512a058d512643d94e5293a1672be5649d4e42bcd5 0x4443 : ClosedState 279 (0x4022008310004002000000000000000000000000, 0x4000080ded02a0000000000000000000000000))) (br 154 (br 106 (k 3 4 0x53caf8ab8644a35453b 0x4666 : ClosedState 279 (0x422008310004402000000000000000000000000, 0x404000000ded02a0000000000000000000000000)) (k 5 8 0x1815d40a32c2ca93aa8851828c14653b169d8992753905a9595844e4ac81975bd955655127507 0x4323 : ClosedState 279 (0x422008310004002000000000000000000000000, 0x404000000ded06a0000000000000000000000000))) (k 4 7 0x1752a2988a485dcb398728d395844e4d5 0x4323 : ClosedState 279 (0x22008310004002000000000000000000000000, 0x444000000ded02a0000000000000000000000000)))) (br 156 (br 106 (k 4 6 0x535672bc24ca697e0a12cea695f31d6d 0x5222 : ClosedState 279 (0x1022008300004402000000000000000000000000, 0x4000001ded02a0000000000000000000000000)) (k 5 8 0x5357d055d7d6453b2c218b21ca695f5b49d04aa9a0a695f1e4a55b4c7 0x4223 : ClosedState 279 (0x1022008300004002000000000000000000000000, 0x4000001ded06a0000000000000000000000000))) (br 100 (br 154 (br 157 (k 3 4 0x2de4385388716f28d91 0x4443 : ClosedState 279 (0x2422008300004012000000000000000000000000, 0x104000001ded02a0000000000000000000000000)) (br 167 (k 5 7 0x611576545894b1572fc27486961050932534c7161175654284c59870a15dd8121ca3 0x5245 : ClosedState 279 (0x800422008300004012000000000000000000000000, 0x304000001ded02a0000000000000000000000000)) (k 4 6 0x63810ec5a5ea8865cc714ea5957 0x4226 : ClosedState 279 (0x422008300004012000000000000000000000000, 0x80304000001ded02a0000000000000000000000000)))) (br 166 (k 5 9 0x59cc718a14f5d4b185d427563182d38bab0e53814e65563625671872ce2eaa7821c9314e6256331d0d 0x4323 : ClosedState 279 (0x400022008300004012000000000000000000000000, 0x144000001ded02a0000000000000000000000000)) (k 5 8 0x62d952ea2e26556d30230a2e2b6831d712ca58cb6a964ed11 0x5223 : ClosedState 279 (0x22008300004012000000000000000000000000, 0x40144000001ded02a0000000000000000000000000)))) (br 108 (br 99 (br 167 (k 4 5 0x1ab167444b29351a719a59d4d 0x4333 : ClosedState 279 (0x80002200830000500a000000000000000000000000, 0x104000001ded02b0000000000000000000000000)) (br 152 (k 4 6 0xb894b0b5b2aa8826458ca564414ed3ae659d4d 0x5223 : ClosedState 279 (0x12200830000500a000000000000000000000000, 0x80104000001ded02b0000000000000000000000000)) (k 5 10 0x9929a8889794b4d4135544c089aae2594992be16659d4d4f563 0x4444 : ClosedState 279 (0x2200830000500a000000000000000000000000, 0x80114000001ded02b0000000000000000000000000)))) (br 176 (k 4 6 0x27a9d812a4088d29d4d053aea4f535 0x4443 : ClosedState 279 (0x100000022008300005002000000000000000000000000, 0x104000001ded02b8000000000000000000000000)) (br 183 (br 154 (k 5 11 0x53c2ea5f93aab858c544ba93d2965753129e2a2b9981264a7 0x4333 : ClosedState 279 (0x8000000422008300005002000000000000000000000000, 0x10000104000001ded02b8000000000000000000000000)) (k 5 7 0x264a72753d0b1a7ab28b1858ca72eaa8898814eca9755453d27511 0x4334 : ClosedState 279 (0x8000000022008300005002000000000000000000000000, 0x10000144000001ded02b8000000000000000000000000))) (k 5 10 0x27627a0a753d315c429e4eca74d459c18a2540d6bf96712a4c88d29d4d052ca8932534a74d50d 0x5222 : ClosedState 279 (0x22008300005002000000000000000000000000, 0x810000104000001ded02b8000000000000000000000000))))) (br 76 (br 204 (br 152 (br 168 (k 4 7 0xcb89d5aca327a55c13ab597d1955bd2f 0x3223 : ClosedState 279 (0x1000000001000122008300004002000010000000000000000000, 0x104000001ded12b0000000000000000000000000)) (k 5 7 0x2ea4e8575670b5195434444ca98e1624449a93abaa9e16f5c53d 0x4323 : ClosedState 279 (0x1000000000000122008300004002000010000000000000000000, 0x100104000001ded12b0000000000000000000000000))) (k 5 7 0x2a2605352ba0b894ada86a95d59cc0a7a17e29c2ea4e84d90e5184e8a742d4f 0x5223 : ClosedState 279 (0x1000000000000022008300004002000010000000000000000000, 0x114000001ded12b0000000000000000000000000))) (br 196 (br 152 (br 166 (k 4 7 0x1632ce2c66549e8b394621cc71ab1755450d 0x4323 : ClosedState 279 (0x10000000400122008300004002000010000000000000000000, 0x100000000000104000001ded12b0000000000000000000000000)) (k 5 10 0x146a795732aba88684e85ad91434a72ae1465cc2d65bd2f27adc81d4a3654c75453506398260571 0x5223 : ClosedState 279 (0x10000000000122008300004002000010000000000000000000, 0x100000000040104000001ded12b0000000000000000000000000))) (br 158 (k 3 4 0x1510a894eb78d5 0x5223 : ClosedState 279 (0x10000000004022008300004002000010000000000000000000, 0x100000000000114000001ded12b0000000000000000000000000)) (br 154 (k 5 6 0x2a2574a36442a29794b58c136284a305fade10e29d8b42d4f 0x5234 : ClosedState 279 (0x10000000000422008300004002000010000000000000000000, 0x100000000000514000001ded12b0000000000000000000000000)) (k 4 8 0x18e59d9514ab18b3821c51b2abaa9ea6915 0x4333 : ClosedState 279 (0x10000000000022008300004002000010000000000000000000, 0x100000000000554000001ded12b0000000000000000000000000))))) (br 99 (br 167 (k 3 5 0x8888890e52cb38a3 0x5223 : ClosedState 279 (0x80002200830000400a000010000000000000000000, 0x101000000000104000001ded12b0000000000000000000000000)) (k 5 8 0x2222a252d350529812de598529812853d0be9712ba2c69aa961875ad510c3ad652cb196753531 0x4223 : ClosedState 279 (0x2200830000400a000010000000000000000000, 0x101000000080104000001ded12b0000000000000000000000000))) (br 106 (k 2 2 0x4f8af 0x3223 : ClosedState 279 (0x22008300004402000010000000000000000000, 0x101000000000104000001ded12b8000000000000000000000000)) (br 134 (k 5 7 0xa7858d872cea685194d16b2ea61c872cea8853d752e254429eba9514d43225396753531 0x5225 : ClosedState 279 (0x2200c300004002000010000000000000000000, 0x101000000000104000001ded16b8000000000000000000000000)) (k 3 4 0x16512a2944c4b5 0x4334 : ClosedState 279 (0x22008300004002000010000000000000000000, 0x101000000000104000401ded16b8000000000000000000000000))))))) (k 0 0 0x0 0x5223 : ClosedState 279 (0x22008300004002000000000000000000000000, 0x104000001ded12b0000010000000000000000000))))))))
  have closed6 : ClosedState 279 (0x22008300400102000000000000000000000000, 0x40000008ad02a0000000000000000000000000) :=
    (br 167 (br 160 (k 5 7 0x152928b38be96d52c6a9e218b3225c434ac58c59ad62567495510b58a316f2a2b388f4942d6648a9594fd 0x4443 : ClosedState 279 (0x810022008300400102000000000000000000000000, 0x40000008ad02a0000000000000000000000000)) (br 146 (k 5 7 0x16f356c495f0dc952324c4aca0538972ac43b1257d51 0x5234 : ClosedState 279 (0x800026008300400102000000000000000000000000, 0x10040000008ad02a0000000000000000000000000)) (k 5 6 0xd55842ba66a921493044ecaf8d5584654355651892ca6555d55d21 0x4443 : ClosedState 279 (0x800022008300400102000000000000000000000000, 0x10044000008ad02a0000000000000000000000000)))) (br 157 (br 83 (k 5 10 0xb2aae5242723052127abd89c8cd1822ae7a95d1972aeb289098ab68a09fa04790d28d912424f551 0x5223 : ClosedState 279 (0x2022008300400102000800000000000000000000, 0x800040000008ad02a0000000000000000000000000)) (br 67 (k 4 5 0x2a47e8ae96f13927aaf9ea17710757cbb1575bd65 0x4443 : ClosedState 279 (0x2022008300400102000000080000000000000000, 0x800040000008ad02a0000800000000000000000000)) (br 75 (k 5 6 0xb12a22729087ea7acb8c893d0afa7218a28d57484bb 0x4223 : ClosedState 279 (0x2022008300400102000008000000000000000000, 0x800040000008ad02a0000800080000000000000000)) (k 5 7 0x2ec8f0b694609b64428ccaa42478ae162252669510274548cd5b46b2fd07 0x3223 : ClosedState 279 (0x2022008300400102000000000000000000000000, 0x800040000008ad02a0000808080000000000000000))))) (br 182 (br 164 (br 98 (k 4 5 0xf14848f047a72444971392224bca7 0x4335 : ClosedState 279 (0x4000100022008300400106000000000000000000000000, 0x802040000008ad02a0000000000000000000000000)) (br 122 (k 3 3 0x2f225e4e58b 0x4443 : ClosedState 279 (0x4000100022008304400102000000000000000000000000, 0x802040000008ad02a4000000000000000000000000)) (br 178 (k 4 6 0x2be2aa722be9098d19908d484cd 0x5224 : ClosedState 279 (0x4400100022008300400102000000000000000000000000, 0x80204000000cad02a4000000000000000000000000)) (k 5 8 0x8d23ccd25e08f2349c97e0d629c484b191ec585396607ca724e8f115233595 0x4444 : ClosedState 279 (0x4000100022008300400102000000000000000000000000, 0x40080204000000cad02a4000000000000000000000000))))) (br 158 (br 179 (br 120 (k 3 5 0x4e4724a8843a9657d25 0x4443 : ClosedState 279 (0x4800004022008301400102000000000000000000000000, 0x902040000008ad02a0000000000000000000000000)) (br 197 (k 5 10 0x18222c518608a31895bc871522722a4216478f22acc708f1464b86392929c3545197e0a331cdd 0x5234 : ClosedState 279 (0x20004800004022008300400102000000000000000000000000, 0x902040000009ad02a0000000000000000000000000)) (k 3 5 0x14ea5823cbb296af951 0x4323 : ClosedState 279 (0x4800004022008300400102000000000000000000000000, 0x20000000902040000009ad02a0000000000000000000000000)))) (br 197 (br 203 (k 4 9 0xaf98e52c6ec24a3f49c98969d4b1464bca7 0x4333 : ClosedState 279 (0x820004000004022008300400102000000000000000000000000, 0x800902040000008ad02a0000000000000000000000000)) (k 5 8 0x5bcaf8478cdade57c14aa895f4bcbfb0e0af96342cc717e25c24ab194b29da7 0x5234 : ClosedState 279 (0x20004000004022008300400102000000000000000000000000, 0x800000800902040000008ad02a0000000000000000000000000))) (k 5 7 0xb795f09cabe3c58707891e1e253897043abe29d8709765cb3 0x5223 : ClosedState 279 (0x4000004022008300400102000000000000000000000000, 0x20000800902040000008ad02a0000000000000000000000000)))) (br 156 (br 165 (k 5 8 0xbf1ac32e3c5b918a10e10e3152518b3d5a717a5395f 0x5222 : ClosedState 279 (0x4000201022008300400102000000000000000000000000, 0x906040000008ad02a0000000000000000000000000)) (br 168 (k 5 9 0x30e2fcab9975ad9102aca317e21db905c97b4946aa825956708732a2f52f 0x4223 : ClosedState 279 (0x4001001022008300400102000000000000000000000000, 0xb06040000008ad02a0000000000000000000000000)) (k 5 9 0x30e5dd8b32e59d6b0bc94605d89765425cb957d2f1290bd252518314a56552106297a1e26452959d57 0x4443 : ClosedState 279 (0x4000001022008300400102000000000000000000000000, 0x1b06040000008ad02a0000000000000000000000000)))) (br 160 (br 120 (k 4 6 0xa8ace16f2ee43a969281fa234ab59cd5 0x4223 : ClosedState 279 (0x4000010022008301400102000000000000000000000000, 0x907040000008ad02a0000000000000000000000000)) (k 5 7 0xae84bc6e52562c27454a0ea8858d791520a912ed58b7946928558545791466249d354fd 0x5224 : ClosedState 279 (0x4000010022008300400102000000000000000000000000, 0x907040000009ad02a0000000000000000000000000))) (k 5 8 0x5cb4e2f4caa4a0bb9974bcaba423726242fe55ca72deb09514954b 0x5224 : ClosedState 279 (0x4000000022008300400102000000000000000000000000, 0x917040000008ad02a0000000000000000000000000)))))) (br 122 (k 5 9 0x478b59573057d524ae89295d5042de494cd14b2be6095d4f4282ae8c0a7a12127a52cab59539 0x4333 : ClosedState 279 (0x22008304400102000000000000000000000000, 0x4000802040000008ad02a0000000000000000000000000)) (br 177 (br 158 (br 126 (k 4 6 0xd2ac2604a92e212a125584af9652a599 0x4323 : ClosedState 279 (0x200004022008340400102000000000000000000000000, 0x400080204000000cad02a0000000000000000000000000)) (br 146 (k 5 8 0x29c4388f62d99334372504b8952a88b89810c0b7232a5c971544f1 0x4223 : ClosedState 279 (0x200004026008300400102000000000000000000000000, 0x400080204000004cad02a0000000000000000000000000)) (k 5 9 0x1610c70354b0b2aa89812e4544668c12be2a5994bc095694b299a57511 0x4323 : ClosedState 279 (0x200004022008300400102000000000000000000000000, 0x400080204400004cad02a0000000000000000000000000)))) (br 164 (k 2 3 0x22241d65 0x4223 : ClosedState 279 (0x200100022008300400102000000000000000000000000, 0x400080604000000cad02a0000000000000000000000000)) (br 160 (br 126 (k 4 7 0x548638a959423c22c2748711ed58c491a928d5 0x3223 : ClosedState 279 (0x200010022008340400102000000000000000000000000, 0x400090604000000cad02a0000000000000000000000000)) (k 5 12 0x15223c62d994945942345ca4aa8862466817b69d2f29cb799719ac585495159d253c43555d 0x4335 : ClosedState 279 (0x200010022008300400102000000000000000000000000, 0x400090604000004cad02a0000000000000000000000000))) (br 165 (k 5 8 0x594b0a422ba9485f4c5053b4e59c34e539673c5892ca0cb952c09670c09676b4b954525 0x4323 : ClosedState 279 (0x200200022008300400102000000000000000000000000, 0x400091604000000cad02a0000000000000000000000000)) (k 5 8 0x61d8b15f2ce25c624af91a2f40873c44e952ca831236ac22c225d952e525 0x4335 : ClosedState 279 (0x200000022008300400102000000000000000000000000, 0x4000b1604000000cad02a0000000000000000000000000)))))) (k 4 5 0x5ecae831d652baa585ecafaca31549 0x5225 : ClosedState 279 (0x22008300400102000000000000000000000000, 0x420080204000000cad02a0000000000000000000000000)))))))
  have closed7 : ClosedState 279 (0x22008300400000000000000000000000000000, 0x40000008a802aa000000000000000000000000) :=
    (br 102 (br 182 (br 171 (br 174 (k 4 6 0x1770fd1469f862a7694921 0x4335 : ClosedState 279 (0x4048000022008300400040000000000000000000000000, 0x40000008a802aa000000000000000000000000)) (br 218 (k 4 7 0x52431428c6648d674525752ce948274a30c530521 0x4333 : ClosedState 279 (0x4000000004008000022008300400040000000000000000000000000, 0x40000040000008a802aa000000000000000000000000)) (k 5 7 0x1a12de929492421495d4525994a419b4a46aa9a52573 0x4333 : ClosedState 279 (0x4008000022008300400040000000000000000000000000, 0x4000000000040000040000008a802aa000000000000000000000000)))) (br 131 (br 158 (k 5 7 0xa596318f2de574a5b821830f95fd4b62c165664b8a9657567 0x4444 : ClosedState 279 (0x4000004022008b00400040000000000000000000000000, 0x8000040000008a802aa000000000000000000000000)) (k 5 7 0x2eea59755240b32ce4099f52d250ae9635241363155d4ed29 0x4334 : ClosedState 279 (0x4000000022008b00400040000000000000000000000000, 0x8004040000008a802aa000000000000000000000000))) (br 179 (br 174 (k 4 5 0x16b4a4504504bba527e911 0x5234 : ClosedState 279 (0x4840000022008300400040000000000000000000000000, 0x8000040000808a802aa000000000000000000000000)) (k 5 11 0x1754a54d0b2a22354a6a9607e9565c54124249494894a9a16f2d61f85d5411f24790ecf81aaa5a7a4a5b5 0x5234 : ClosedState 279 (0x4800000022008300400040000000000000000000000000, 0x48000040000808a802aa000000000000000000000000))) (br 187 (br 51 (br 218 (k 4 5 0x17d2741aa9f9754a44bd21 0x4333 : ClosedState 279 (0x4000000084000000022008300400040000000000008000000000000, 0x808000040000808a802aa000000000000000000000000)) (k 5 8 0xba94b44452d25094a223542cd2507ea82494908a4a5235bc206aa52485a52965255d 0x4323 : ClosedState 279 (0x84000000022008300400040000000000008000000000000, 0x4000000000808000040000808a802aa000000000000000000000000))) (k 4 5 0x1fa4941614953f5ac2eaa493f0b35052f 0x5234 : ClosedState 279 (0x84000000022008300400040000000000000000000000000, 0x808000040000808a802aa000000000008000000000000))) (k 5 7 0x4f4c114b2928894d0c54bc2eaa6ae61414a4cc8b91494455d 0x4226 : ClosedState 279 (0x4000000022008300400040000000000000000000000000, 0x80808000040000808a802aa000000000000000000000000)))))) (br 189 (br 157 (k 4 6 0x129292aeaee2ba838a68b295d48557 0x4333 : ClosedState 279 (0x200000002022008300400040000000000000000000000000, 0x4000000040000008a802aa000000000000000000000000)) (br 187 (k 5 9 0x22255d295742ac4a455aea11a44455abaa48948558929614a4664c69652fa5d4810ab1363f55d19d41 0x4333 : ClosedState 279 (0x280000000022008300400040000000000000000000000000, 0x4000002040000008a802aa000000000000000000000000)) (k 5 8 0x97a9a5045045392f29ab3949053a9a14e9ea0e0d553557 0x4335 : ClosedState 279 (0x200000000022008300400040000000000000000000000000, 0x84000002040000008a802aa000000000000000000000000)))) (br 126 (br 187 (br 160 (k 5 6 0x9f4a45588717d2eacf8558d50baad61aa33aba8ce9482ad676655d 0x4444 : ClosedState 279 (0x80000010022008340400040000000000000000000000000, 0x204000000040000008a802aa000000000000000000000000)) (k 5 7 0x156b08bf874d9d30628d751a52ea5cc27c558b092628d5d4fd29 0x4335 : ClosedState 279 (0x80000000022008340400040000000000000000000000000, 0x204000010040000008a802aa000000000000000000000000))) (br 167 (k 4 4 0x28255cae859c8f1672e525 0x4323 : ClosedState 279 (0x800022008340400040000000000000000000000000, 0x284000000040000008a802aa000000000000000000000000)) (k 5 9 0x2c252ca08558558dc9952e2c58a759c83a7a14e4fcab93d1072ce6a819ca750529 0x4335 : ClosedState 279 (0x22008340400040000000000000000000000000, 0x284000800040000008a802aa000000000000000000000000)))) (br 133 (k 5 8 0xb09412ba53567062d752c6a094d0ba828d7567d410a3152a6acea7977 0x4444 : ClosedState 279 (0x2200a300400040000000000000000000000000, 0x204000000040000048a802aa000000000000000000000000)) (k 4 6 0x5f49295d2425242ee525752ba53529 0x4666 : ClosedState 279 (0x22008300400040000000000000000000000000, 0x204000000040002048a802aa000000000000000000000000)))))) (br 157 (br 92 (k 5 7 0x272ca95d1ca688518970bc8f25d8ae9512ae41c93139234d5 0x4226 : ClosedState 279 (0x2022008300400000100000000000000000000000, 0x40000008a802ea000000000000000000000000)) (br 82 (br 98 (k 5 6 0x839575442ee55d6518f2eeb6a720975dca68a706aaa22ca5b4c155d21 0x4335 : ClosedState 279 (0x2022008300400004000400000000000000000000, 0x40000008a802ea100000000000000000000000)) (k 5 9 0xab8ab8aba0eb689c8c7a0ea884446d53929a4e874a1a6e84e56d05bcbd97d55c9931616d63d07544d5 0x4444 : ClosedState 279 (0x2022008300400000000400000000000000000000, 0x40000008a802ee100000000000000000000000))) (br 114 (k 2 3 0x2da83957 0x4334 : ClosedState 279 (0x2022008300440000000000000000000000000000, 0x40000008a802ea100400000000000000000000)) (br 110 (k 5 7 0x2b893151242408c158428c08d544e955d0d08895720eb68838e96549d 0x4335 : ClosedState 279 (0x2022008300404000000000000000000000000000, 0x40000008ac02ea100400000000000000000000)) (k 5 7 0x9d55d21182157043aae2ad6530413abd8abaca2ae3156d4e4d1 0x5225 : ClosedState 279 (0x2022008300400000000000000000000000000000, 0x40000008ac42ea100400000000000000000000)))))) (br 92 (br 177 (br 106 (k 4 5 0xae4183f52924cb509909724c3f49a9512acc1 0x4333 : ClosedState 279 (0x200000022008300400400100000000000000000000000, 0x2040000008a802ea000000000000000000000000)) (br 104 (k 5 8 0x4f4c132aa895d1fa15626c7e9ca18220e55c8f05490b1fa438ad96f0a891e5050b20c304ab59d25 0x4335 : ClosedState 279 (0x200000022008300400100100000000000000000000000, 0x2040000008a806ea000000000000000000000000)) (k 2 3 0x12527551 0x5225 : ClosedState 279 (0x200000022008300400000100000000000000000000000, 0x2040000008a807ea000000000000000000000000)))) (k 5 9 0x2a20bc9322ad3511a1774d50b3542820b7ace69d89306a8a4a574d1 0x5223 : ClosedState 279 (0x22008300400000100000000000000000000000, 0x200002040000008a802ea000000000000000000000000))) (br 106 (k 5 10 0x1574840a5b4ec48d3ad660d6719555d5103c859da742d2153434ea88fd15653541 0x4223 : ClosedState 279 (0x22008300400400000000000000000000000000, 0x2040000008a802ea100000000000000000000000)) (k 5 7 0x16d0b5aa2524c10ab13228226551494d10a893a484a68624e9434dd 0x4223 : ClosedState 279 (0x22008300400000000000000000000000000000, 0x2040000008a806ea100000000000000000000000))))))
  have closed8 : ClosedState 279 (0x22008300040020000000000000000000000000, 0x40000008a90280080008000000000000000000) :=
    (br 131 (br 106 (k 3 4 0x5fab2334af 0x5222 : ClosedState 279 (0x22008b00040420000000000000000000000000, 0x40000008a90280080008000000000000000000)) (br 124 (k 5 8 0x9e9321595442825e58352c0fe7a8cd5f4504a59515bcab028c528ad5056d02647f5053d0994d4b9 0x4334 : ClosedState 279 (0x22008b10040020000000000000000000000000, 0x40000008a90680080008000000000000000000)) (br 94 (k 5 7 0x1314f4132a08b79362e4a3092a7a66828298ade2b216f4c5412acbf 0x4323 : ClosedState 279 (0x22008b00040020400000000000000000000000, 0x40000018a90680080008000000000000000000)) (k 4 5 0x3fa925341fc60caf2deac80bf5049b5bd31 0x4333 : ClosedState 279 (0x22008b00040020000000000000000000000000, 0x40000018a90680480008000000000000000000))))) (br 95 (br 171 (br 97 (br 183 (k 5 8 0x1592a24c45442eeba92f31e9ab2a31e0c7a62a88aca6a2397a1774d529 0x4334 : ClosedState 279 (0x8008000022008300040022800000000000000000000000, 0x40000808a90280080008000000000000000000)) (k 5 6 0x7514d2924d57d25217769c4d42a54d0548fe26d2915d1f 0x5223 : ClosedState 279 (0x8000022008300040022800000000000000000000000, 0x8000000040000808a90280080008000000000000000000))) (k 4 8 0xbbade4da62294bd1aa16a4a42e4669aa26c57 0x4323 : ClosedState 279 (0x8000022008300040020800000000000000000000000, 0x40000808a90282080008000000000000000000))) (br 179 (br 43 (br 97 (k 5 8 0xa3504274b195653429a7e8948519635347f47c0acb4e4e91e28c11e7ea522ad6f 0x4443 : ClosedState 279 (0x800000022008300040022800000000000080000000000, 0x8000040000808a90280080008000000000000000000)) (k 5 7 0x16f05bc5cadaa08b53e42bc564b494133453cfd0b9544d5 0x5234 : ClosedState 279 (0x800000022008300040020800000000000080000000000, 0x8000040000808a90282080008000000000000000000))) (k 4 5 0x3f8a787f2de338bb94d18f5bcc3 0x4444 : ClosedState 279 (0x800000022008300040020800000000000000000000000, 0x8000040000808a90280080008000000080000000000))) (br 59 (k 3 4 0xae2aca50a09fa4d4d5 0x4335 : ClosedState 279 (0x22008300040020800000000800000000000000, 0x808000040000808a90280080008000000000000000000)) (k 5 9 0x5e8d50574baad6b68559faa08284ab10d26a6aa4a1aa688262a78fe1792d6a794b5bcc3 0x5223 : ClosedState 279 (0x22008300040020800000000000000000000000, 0x808000040000808a90280080008000800000000000000))))) (br 71 (br 171 (br 97 (br 43 (br 102 (k 2 2 0x194a3 0x4323 : ClosedState 279 (0x8000022008300040062000000800000080000000000, 0x40000808a90280880008000000000000000000)) (k 5 7 0x1a72be5342e4d385288953429a98a525182eaaca525345b44e862a52534a309aafa26a52d5d26479 0x4323 : ClosedState 279 (0x8000022008300040022000000800000080000000000, 0x40000808a902c0880008000000000000000000))) (k 5 8 0x4c8915649493a08d1fcb794b2cc1fc3792f28c1e457c7f0a342c67 0x4323 : ClosedState 279 (0x8000022008300040022000000800000000000000000, 0x40000808a90280880008000000080000000000))) (br 106 (k 4 5 0x4d4b902b9892e56302b9723354f 0x4323 : ClosedState 279 (0x8000022008300040420000000800000000000000000, 0x40000808a90282880008000000000000000000)) (k 5 9 0x1a753c97a6a23e4c4858a59590de4c49b12f58c11adf90b53cbd1292622fa26a4c8bd53cf9 0x5225 : ClosedState 279 (0x8000022008300040020000000800000000000000000, 0x40000808a90682880008000000000000000000)))) (br 179 (br 43 (br 124 (k 5 8 0x29619f0a8b4e618af5b54105caea61c5d5411329e834eb6a824c54f 0x4444 : ClosedState 279 (0x800000022008310040020000000800000080000000000, 0x8000040000808a90280880008000000000000000000)) (br 106 (k 5 8 0xab30c14a7e89ea163343f4a0972b184f4c311aac8928468c19faa087e90b5354f 0x4223 : ClosedState 279 (0x800000022008300040420000000800000080000000000, 0x8000040000818a90280880008000000000000000000)) (br 97 (br 175 (k 2 2 0xd994b 0x3223 : ClosedState 279 (0x880000022008300040022000000800000080000000000, 0x8000040000818a90680880008000000000000000000)) (br 211 (k 5 8 0xaca5216a07958cab2a20b91563c8a796d28d0b09496a294fd50413a6289914a42d4d 0x4444 : ClosedState 279 (0x80000000800000022008300040022000000800000080000000000, 0x88000040000818a90680880008000000000000000000)) (k 4 4 0x314a315627a296628a094f3f5d7 0x4444 : ClosedState 279 (0x800000022008300040022000000800000080000000000, 0x80000000088000040000818a90680880008000000000000000000)))) (k 5 7 0xc185bc8d152668a50ac94d264a08b91412d60815054f2950b 0x5234 : ClosedState 279 (0x800000022008300040020000000800000080000000000, 0x8000040000818a90682880008000000000000000000))))) (br 59 (k 4 6 0x2bca786f3e46a82ad2f0de1831bcaf8b953d0b 0x4335 : ClosedState 279 (0x800000022008300040020000000800800000000000000, 0x8000040000808a90280880008000000080000000000)) (k 5 7 0xab10b2966181fc8595629661abe16f30657ca515630c6f 0x5223 : ClosedState 279 (0x800000022008300040020000000800000000000000000, 0x8000040000808a90280880008000800080000000000)))) (k 4 7 0x3069880ae1bca32bea79aa26253cf9 0x4333 : ClosedState 279 (0x22008300040020000000800000000000000000, 0x808000040000808a90280880008000000000000000000)))) (br 179 (br 102 (k 5 7 0xc78a92ac2ac61abe0fe30c4a4f90ac94d2be4a48d35457 0x4334 : ClosedState 279 (0x800000022008300040060000000000000000000000000, 0x40000808a90280880008800000000000000000)) (k 5 11 0x7c8d529a2bb0606f19c5585348d038a9a4a462889132618ab15127a4a4f915ca3 0x4334 : ClosedState 279 (0x800000022008300040020000000000000000000000000, 0x40000808a902c0880008800000000000000000))) (br 187 (br 43 (k 5 7 0x4c54928211f2947c84d57929e6a8c328c52421650a9e47ccd 0x4335 : ClosedState 279 (0x80000000022008300040020000000000000080000000000, 0x800000040000808a90280880008800000000000000000)) (k 4 5 0x988fe0c60c61794621652c60caf90b33467 0x5223 : ClosedState 279 (0x80000000022008300040020000000000000000000000000, 0x800000040000808a90280880008800000080000000000))) (k 4 5 0x10b2621aa15614a2ad4f42ca3 0x4334 : ClosedState 279 (0x22008300040020000000000000000000000000, 0x80800000040000808a90280880008800000000000000000)))))))
  have closed9 : ClosedState 279 (0x10000022008300010200000000000000000000000000, 0x40000008b80080000000000000000000000000) :=
    (br 106 (br 91 (br 74 (k 5 6 0x13521aa088111f0de11e499861772fe838ab97f5bd5d 0x5222 : ClosedState 279 (0x10000022008300010600080004000000000000000000, 0x40000008b80080000000000000000000000000)) (k 5 10 0xfa43457420eb58499075747d15d13a5a8ae94d12623cc32842ac4e8af32c7905749c8fa3b8579962e4b1 0x5225 : ClosedState 279 (0x10000022008300010600080000000000000000000000, 0x40000008b80080000004000000000000000000))) (br 99 (br 88 (k 4 6 0x22a4e47701f55d5a49c89c9692bccb 0x5223 : ClosedState 279 (0x10000022008300010608010000000000000000000000, 0x40000008b80080080000000000000000000000)) (br 74 (k 3 6 0xa6abab4986508ab 0x4443 : ClosedState 279 (0x10000022008300010608000004000000000000000000, 0x40000008b80080090000000000000000000000)) (k 5 8 0x1bc91057274ab0af3742be614b3a721262d64e4774d4868264b594f2d2558c3534a1 0x4443 : ClosedState 279 (0x10000022008300010608000000000000000000000000, 0x40000008b80080090004000000000000000000)))) (br 71 (br 131 (k 4 6 0x30c0c328457aba9a84e8bd1512e541 0x4323 : ClosedState 279 (0x10000022008b00010600000000800000000000000000, 0x40000008b80088080000000000000000000000)) (br 171 (k 4 7 0x2ba30c792ec15caf9421425a8ae850a6a2d499 0x5223 : ClosedState 279 (0x18000022008300010600000000800000000000000000, 0x40000808b80088080000000000000000000000)) (k 5 8 0x99126558a10d9a9aaf86f0a7abe3b88a85d98d574544aeaf218d5754d1a131a62d3913950457 0x4443 : ClosedState 279 (0x10000022008300010600000000800000000000000000, 0x8000040000808b80088080000000000000000000000)))) (br 131 (k 3 3 0x29a2a257541 0x4323 : ClosedState 279 (0x10000022008b00010600000000000000000000000000, 0x40000008b80088080000800000000000000000)) (k 5 7 0x16b4e44e48fa8207912a9f9390aead61429ca823b847ca113937419c4e4572e45048f8bb32d67 0x5225 : ClosedState 279 (0x10000022008300010600000000000000000000000000, 0x40000808b80088080000800000000000000000)))))) (br 131 (br 154 (k 5 7 0x29a29a5049d0c317a2c4316aeabe9c861aa22ae1912da265415bce5 0x5222 : ClosedState 279 (0x10000422008b00010200000000000000000000000000, 0x40000008b80480000000000000000000000000)) (br 122 (k 5 8 0xc49cabe8c4abaa084e8bd0792e40c317aafb162ce5caba9c94d 0x4443 : ClosedState 279 (0x10000022008b04010200000000000000000000000000, 0x440000008b80480000000000000000000000000)) (k 5 8 0x9502cec2aba9c9ba2825242ee1326256f504a4aba534e5 0x4323 : ClosedState 279 (0x10000022008b00010200000000000000000000000000, 0x44000000cb80480000000000000000000000000)))) (br 136 (br 138 (br 97 (k 4 5 0x32e0cd13a53a7609d29d4d 0x4333 : ClosedState 279 (0x10000022058300010202000000000000000000000000, 0x40000808b80480000000000000000000000000)) (k 5 11 0x1632dec59672ba5e49d06b2d42ba9faee2b835a66da72de65ca72ee18b4e4a6ace2fe5bcb39775748d 0x5222 : ClosedState 279 (0x10000022058300010200000000000000000000000000, 0x40000808b80482000000000000000000000000))) (k 5 9 0x31cb798518d2de5a8668c717aa68a88b3859d3f292478508bb9365bc870932de5baba534e5 0x5222 : ClosedState 279 (0x10000022018300010200000000000000000000000000, 0x40040808b80480000000000000000000000000))) (br 101 (br 102 (k 4 10 0x5bcb72ce29d5d21a292ab9610b745429d4d 0x4333 : ClosedState 279 (0x10000022008300010260000000000000000000000000, 0x40010808b80480000000000000000000000000)) (br 88 (k 3 4 0x2ba9a8b5831d4d57515 0x4223 : ClosedState 279 (0x10000022008300010220010000000000000000000000, 0x40010808b804c0000000000000000000000000)) (k 5 8 0x13926a15d274a68b38ab4e4f50a08a090ac293543413a26415ca723453c9caee8a85dca094d2dce5 0x4323 : ClosedState 279 (0x10000022008300010220000000000000000000000000, 0x40010808b804c0010000000000000000000000)))) (br 91 (br 83 (k 5 8 0x2723e89d2ba3342ba5b53929a7a82ba9fafe2c2b184fc2c59719ac5ad65bd1513f29a55d0d 0x4323 : ClosedState 279 (0x10000022008300010200080800000000000000000000, 0x40010808b804a0000000000000000000000000)) (br 71 (k 5 10 0x2de04e95d2da7a9154e42854d69c455970e50729864a88721a33557 0x4334 : ClosedState 279 (0x10000022008300010200080000800000000000000000, 0x40010808b804a0000800000000000000000000)) (k 5 7 0xa09423445f4a689490d15d2529c94d28411642899272179275612e477 0x4333 : ClosedState 279 (0x10000022008300010200080000000000000000000000, 0x40010808b804a0000800800000000000000000)))) (br 71 (k 5 8 0x30c17f29c43b4e186ab96a2da5742bab395732ecc86356b0d08bd5756732ec59ea32e07c8c329d8b5ad15 0x5234 : ClosedState 279 (0x10000022008300010200000000800000000000000000, 0x40010808b804a0080000000000000000000000)) (k 5 7 0x5ad353741772ceaeb162e4f515b2fe1776346358b5ad15 0x4444 : ClosedState 279 (0x10000022008300010200000000000000000000000000, 0x40010808b804a0080000800000000000000000))))))))
  have closed10 : ClosedState 279 (0x1000022008300010008000000000000000000000000, 0x40000008a802a2000000000000000000000000) :=
    (br 151 (br 138 (br 196 (k 4 6 0x6cc29c6499d09932a614fd0a73758b 0x4443 : ClosedState 279 (0x100000010000a2048300010008000000000000000000000000, 0x40000008a802a2000000000000000000000000)) (br 64 (k 4 6 0x654bc82bcd10af29d6d02648309b29c5709b2958b 0x4443 : ClosedState 279 (0x10000a2048300010008000000010000000000000000, 0x10000000000040000008a802a2000000000000000000000000)) (k 5 6 0x2de5aca316f2be5ac8304d97608362c4dade0af1ec2bc5729db5 0x5234 : ClosedState 279 (0x10000a2048300010008000000000000000000000000, 0x10000000000040000008a802a2000000010000000000000000)))) (br 154 (br 83 (k 5 8 0x2f60529362b83f44eaf23d8ca956b1862cbc89b58c55b0e02947e8ae4db160d38ae1ec9b58d6f 0x5223 : ClosedState 279 (0x10004a2008300010008000800000000000000000000, 0x40040008a802a2000000000000000000000000)) (k 5 10 0x15662c51b062be5d8988664ca99d34ebc98558c50476b8e08e0991da4da0e0bd1da3f4ceb0e75c8f62d6f 0x4443 : ClosedState 279 (0x10004a2008300010008000000000000000000000000, 0x40040008a802a2000800000000000000000000))) (br 166 (k 4 5 0xb6ace18a5e459cb194e9882ce5b5a758d41 0x5234 : ClosedState 279 (0x14000a2008300010008000000000000000000000000, 0x440040008a802a2000000000000000000000000)) (br 126 (k 5 7 0x5bc316b7936a08b58539396546a90205a4a529d954c4052b16c493918316f6553129d85 0x4335 : ClosedState 279 (0x10000a2008340010008000000000000000000000000, 0x400440040008a802a2000000000000000000000000)) (k 3 4 0x888b18bcade59d95 0x4443 : ClosedState 279 (0x10000a2008300010008000000000000000000000000, 0x400440040048a802a2000000000000000000000000)))))) (br 160 (br 106 (br 116 (k 2 2 0xc494d 0x4444 : ClosedState 279 (0x1010022008300110408000000000000000000000000, 0xc0000008a802a2000000000000000000000000)) (br 80 (k 5 7 0x2d653428c69d6716b5bd5d0b3aba16b254a5a6a534d915d29a43589 0x4443 : ClosedState 279 (0x1010022008300010408000100000000000000000000, 0xc0000008b802a2000000000000000000000000)) (k 4 5 0x52cb3828d6b4342d651851ade59d5d 0x4333 : ClosedState 279 (0x1010022008300010408000000000000000000000000, 0xc0000008b802a2000100000000000000000000)))) (br 126 (k 5 8 0x14f18b12a53d830951b5534b6ace1b5254e965453c2bac586c95d255830bea9e57469d6352d35 0x4323 : ClosedState 279 (0x1010022008340010008000000000000000000000000, 0xc0000008a806a2000000000000000000000000)) (k 5 8 0xaeb169c828c55b1658d071d276815408513aa798b625853a50d 0x4443 : ClosedState 279 (0x1010022008300010008000000000000000000000000, 0xc0000048a806a2000000000000000000000000)))) (br 133 (k 5 8 0x528cab06312b3a620ad946c39594e432ab395909916729c7694a2ce2ce183264dd4c4ac92a3554d 0x5234 : ClosedState 279 (0x100002200a300010008000000000000000000000000, 0x100c0000008a802a2000000000000000000000000)) (br 106 (br 167 (k 5 8 0x146beac22f260cbea222bac481a531aac97928d6b0a358535 0x4334 : ClosedState 279 (0x1800022008300010408000000000000000000000000, 0x100c0002008a802a2000000000000000000000000)) (br 104 (k 4 6 0x578b09462acc482bcc595928c2da5758365539 0x4323 : ClosedState 279 (0x1000022008300010508000000000000000000000000, 0x8100c0002008a802a2000000000000000000000000)) (br 76 (k 5 10 0x5e45db665ac5745095e08f2d661cc4a9a5f4142ac94b4d4caac61952ac65c65c8328d8b 0x4335 : ClosedState 279 (0x1000022008300010408000010000000000000000000, 0x8100c0002008a803a2000000000000000000000000)) (k 5 9 0x559630bc94b5f428c59caf1766e841d8330e52c60cadace5bc1592ad5f32a28c7d2855d 0x5224 : ClosedState 279 (0x1000022008300010408000000000000000000000000, 0x8100c0002008a803a2000010000000000000000000))))) (br 196 (br 116 (k 3 6 0x1313f58521462915 0x4323 : ClosedState 279 (0x10000001000022008300110008000000000000000000000000, 0x100c0002008a806a2000000000000000000000000)) (br 81 (k 5 7 0xd389890eb396f0434aeade2bb160614a532a989fa3154f 0x4443 : ClosedState 279 (0x10000001000022008300010008000200000000000000000000, 0x100c0002008b806a2000000000000000000000000)) (k 5 9 0xa698a4543f47683f54f1dac2853c53c7696b59cfd0a79fa8694a0d12ba5ad8b45487 0x4334 : ClosedState 279 (0x10000001000022008300010008000000000000000000000000, 0x100c0002008b806a2000200000000000000000000)))) (br 205 (k 5 7 0xad8c395e05f15d8b0af15d5b49309c8bea225354b1d24d852d972d615e2ba14e32a6ea9aacace5bc7b 0x5234 : ClosedState 279 (0x2000000001000022008300010008000000000000000000000000, 0x100000000100c0002008a806a2000000000000000000000000)) (br 167 (k 4 8 0x518d393530a3654b197167306d3a627e8e9 0x4443 : ClosedState 279 (0x1800022008300010008000000000000000000000000, 0x20100000000100c0002008a806a2000000000000000000000000)) (br 118 (k 3 4 0x6556d1355cc59d5d 0x4335 : ClosedState 279 (0x1000022008300410008000000000000000000000000, 0x20100000008100c0002008a806a2000000000000000000000000)) (k 5 9 0x12a3a459cb78435972de69d79069d5958d6b29c0a32224e4dd14d455672deae85748aa72434d1 0x5223 : ClosedState 279 (0x1000022008300010008000000000000000000000000, 0x20100000008100c0002008e806a2000000000000000000000000))))))))))
  have closed11 : ClosedState 279 (0x22008300100200000000000000000000000000, 0x4000000ce90080000000000000000000000000) :=
    (br 152 (br 100 (k 0 0 0x0 0x4333 : ClosedState 279 (0x122008300100210000000000000000000000000, 0x4000000ce90080000000000000000000000000)) (br 124 (k 4 7 0x2de558558b70a9504cd1ba5f42ea3265d4e55053d 0x4333 : ClosedState 279 (0x122008310100200000000000000000000000000, 0x4000000ce90090000000000000000000000000)) (br 136 (k 4 7 0x25216f2ce55a82728668e55340ba96ead9592d53d 0x4443 : ClosedState 279 (0x122018300100200000000000000000000000000, 0x4000001ce90090000000000000000000000000)) (k 5 8 0x14f29a0b52d2baa827e843a7a28208759d4d047ace9e956058c955042554d2a27e861d634f4b7 0x5224 : ClosedState 279 (0x122008300100200000000000000000000000000, 0x4001001ce90090000000000000000000000000))))) (br 157 (br 91 (br 102 (k 4 4 0xad2d4584b283f5772b541 0x4443 : ClosedState 279 (0x2022008300100240080000000000000000000000, 0x14000000ce90080000000000000000000000000)) (k 5 9 0x6a8a093d2a2868fd0b59628a85a88694d0a8a1a5344345349c9511dc7d5ac4f42be9ea424e4b535491 0x4323 : ClosedState 279 (0x2022008300100200080000000000000000000000, 0x14000000ce900c0000000000000000000000000))) (br 171 (k 5 9 0x27d61654b2a1a534c91f205da42335612a20992fc478cd5942c4126458992fc478cd534d5 0x4323 : ClosedState 279 (0x8002022008300100200000000000000000000000000, 0x14000000ce90080080000000000000000000000)) (br 67 (k 5 7 0xa7a2a7c8869153244547294d16213a3345bd3d0cd1bab29f21514548694d32587 0x4323 : ClosedState 279 (0x2022008300100200000000080000000000000000, 0x800014000000ce90080080000000000000000000000)) (br 187 (k 4 6 0x13221a29e8a9bb27c584a794928226c77 0x4223 : ClosedState 279 (0x80000002022008300100200000000000000000000000000, 0x800014000000ce90080080000080000000000000000)) (k 5 8 0xb53549105a93913d2825c84f4b9214d51361931728a9653e48f 0x4334 : ClosedState 279 (0x2022008300100200000000000000000000000000, 0x8000800014000000ce90080080000080000000000000000)))))) (br 102 (br 167 (k 5 9 0x9f15a1f2057c8f13e568ab534d519c2925345d4a6a82594c91153e487 0x5222 : ClosedState 279 (0x800022008300100240000000000000000000000000, 0x214000000ce90080000000000000000000000000)) (br 146 (k 5 8 0x1650156afb1a94a9a02c96e4685b9aa9e861c8716ea085b85b96f4f559 0x5224 : ClosedState 279 (0x26008300100240000000000000000000000000, 0x80214000000ce90080000000000000000000000000)) (br 160 (br 177 (k 5 6 0x2ce1872ee558a68b52ca6490e2ee1aab08478892ee1fa535612b4b7 0x5222 : ClosedState 279 (0x200010022008300100240000000000000000000000000, 0x80214400000ce90080000000000000000000000000)) (k 4 8 0x16ec685bad25d41262ac5b8c9434ba8595613f577 0x4323 : ClosedState 279 (0x10022008300100240000000000000000000000000, 0x20080214400000ce90080000000000000000000000000))) (k 5 7 0x2ec156b2a9216158d4d0ac9654a42c223c5ba2aa48478b296e15f654b09aa2ce2dd594f4b5 0x4443 : ClosedState 279 (0x22008300100240000000000000000000000000, 0x81214400000ce90080000000000000000000000000))))) (br 167 (k 4 5 0xab12521cb885445588743541 0x4335 : ClosedState 279 (0x800022008300100200000000000000000000000000, 0x214000000ce900c0000000000000000000000000)) (br 172 (k 5 7 0xb5a7e1395f52516b1795d42aca8a828686a88704e8e52dc23c5b9aa9282ad691b216e59d515053d 0x5234 : ClosedState 279 (0x10000022008300100200000000000000000000000000, 0x80214000000ce900c0000000000000000000000000)) (br 158 (br 160 (k 5 9 0x18732e2dcab5a4ca9711951aaa886cd672de32a684c78d565d75 0x4323 : ClosedState 279 (0x14022008300100200000000000000000000000000, 0x1080214000000ce900c0000000000000000000000000)) (k 5 9 0x1aa21c5f4c08f91aa5c485932c38888b89752d25f4b116935525 0x4334 : ClosedState 279 (0x4022008300100200000000000000000000000000, 0x1081214000000ce900c0000000000000000000000000))) (k 3 6 0xb718e59d7d0d543541 0x4666 : ClosedState 279 (0x22008300100200000000000000000000000000, 0x1080614000000ce900c0000000000000000000000000))))))))
  have closed12 : ClosedState 279 (0x200000022008300010008000000000000000000000000, 0x1000040000008a802a2000000000000000000000000) :=
    (br 166 (br 174 (br 179 (k 5 8 0x504fd29c6eb2a029d29654fd2224a8c514101bc49b2a614a14a4d5 0x5224 : ClosedState 279 (0xa40400022008300010008000000000000000000000000, 0x1000040000008a802a2000000000000000000000000)) (k 5 10 0x60cc292642c32255835ea0b2a6146a8c53343547e962c38355ad3122c54f 0x5245 : ClosedState 279 (0x240400022008300010008000000000000000000000000, 0x801000040000008a802a2000000000000000000000000))) (br 108 (k 5 7 0x830ab434504a793629e1e4c5069c8553c644ce967504c486759530e19560d674bca7 0x4223 : ClosedState 279 (0x200400022008300011008000000000000000000000000, 0x41000040000008a802a2000000000000000000000000)) (br 126 (br 77 (k 4 5 0x10b2823a4a586d4ca96942d2f 0x5224 : ClosedState 279 (0x200400022008340010008000020000000000000000000, 0x41000040000008a812a2000000000000000000000000)) (br 116 (k 3 5 0x1522ad4107b282ca985 0x4223 : ClosedState 279 (0x200400022008340110008000000000000000000000000, 0x41000040000008a812a2000020000000000000000000)) (br 80 (k 4 6 0x625851734d4b484a4cd31221a97869c8359d95 0x4323 : ClosedState 279 (0x200400022008340010008000100000000000000000000, 0x41000040000008b812a2000020000000000000000000)) (br 83 (k 5 7 0x588498ab3342823d8418deb38c19872cea78558c4a9e6540996547b106b3b4e16d2e6d396919559d2f 0x5234 : ClosedState 279 (0x200400022008340010008000800000000000000000000, 0x41000040000008b812a2000120000000000000000000)) (k 3 6 0xaf3024c8a96a426589 0x4443 : ClosedState 279 (0x200400022008340010008000000000000000000000000, 0x41000040000008b812a2000920000000000000000000)))))) (br 102 (k 5 9 0x6c4548ca2845056b0611125042824d9525283547d1411da29c954a45ccc2b0212f29ca78cf96750569 0x4323 : ClosedState 279 (0x200400022008300010048000000000000000000000000, 0x41000040000048a812a2000000000000000000000000)) (k 2 2 0x4a8a5 0x4335 : ClosedState 279 (0x200400022008300010008000000000000000000000000, 0x41000040000048a812e2000000000000000000000000)))))) (br 160 (br 154 (br 126 (k 5 8 0x62cc199d32e3561b2c699533abc95d0d592a34ea580f6d3987156bca5e53862da70654d3adebca5e65c9b 0x5225 : ClosedState 279 (0x200010422008340010008000000000000000000000000, 0x1400040000008a802a2000000000000000000000000)) (k 3 3 0x1aa5843555d 0x4333 : ClosedState 279 (0x200010422008300010008000000000000000000000000, 0x1400040000048a802a2000000000000000000000000))) (br 174 (k 5 9 0x20e1293321361dc4a899694b50a119a2da674b50d4a5236495654fd0b39062ac1268396b284d5 0x5222 : ClosedState 279 (0x240010022008300010008000000000000000000000000, 0x1400440000008a802a2000000000000000000000000)) (br 134 (br 126 (k 5 7 0xc198734e2d20ee6249b1691ab2cebe92ad289784d855255950ab189284d5 0x5222 : ClosedState 279 (0x20001002200c340010008000000000000000000000000, 0x41400440000008a802a2000000000000000000000000)) (k 4 5 0x6545285299516932a74824ca1354cd 0x4223 : ClosedState 279 (0x20001002200c300010008000000000000000000000000, 0x41400440000048a802a2000000000000000000000000))) (br 126 (br 182 (k 5 8 0xb49360a92d4b4a62d29890b3b12ca86248714e16932a53a5e26db5 0x4444 : ClosedState 279 (0x4200010022008340010008000000000000000000000000, 0x41400440004008a802a2000000000000000000000000)) (k 5 8 0x132169255a532a1525a44a8254b4b0634eb394e26c23c5a4953a5b5 0x4443 : ClosedState 279 (0x200010022008340010008000000000000000000000000, 0x4041400440004008a802a2000000000000000000000000))) (k 0 0 0x0 0x4335 : ClosedState 279 (0x200010022008300010008000000000000000000000000, 0x41400440004048a802a2000000000000000000000000)))))) (br 164 (k 2 3 0x1d276935 0x5224 : ClosedState 279 (0x200100022008300010008000000000000000000000000, 0x1410040000008a802a2000000000000000000000000)) (br 165 (k 5 7 0x1a7584fd0c2b122f2889615744345b4ae85dd79177575853f5310b8829d794bcae9a73f535 0x4335 : ClosedState 279 (0x200200022008300010008000000000000000000000000, 0x1510040000008a802a2000000000000000000000000)) (k 5 8 0x2ba0a5694c2869d712d2614b1052ad2c49fa1835e414e6047b0af91e1dc3d85c97d20cb13f535 0x4335 : ClosedState 279 (0x200000022008300010008000000000000000000000000, 0x1710040000008a802a2000000000000000000000000))))))
  have closed13 : ClosedState 279 (0x22008300000200000000000000000000000000, 0x4000000cfd0080000000000000000000000000) :=
    (br 124 (br 110 (br 154 (k 4 5 0x55cc31512bcd506555930d07 0x5222 : ClosedState 279 (0x422008310004200000000000000000000000000, 0x4000000cfd0080000000000000000000000000)) (br 178 (k 4 6 0x30d072624445d459d3d2a24e5610aca724f4d5 0x4223 : ClosedState 279 (0x400000022008310004200000000000000000000000000, 0x44000000cfd0080000000000000000000000000)) (k 5 8 0x20e2ea1868382ce2650730d61204444265072742a257cb389f30cd5 0x4333 : ClosedState 279 (0x22008310004200000000000000000000000000, 0x40000044000000cfd0080000000000000000000000000)))) (k 5 6 0x5398626c9d05bade0bf16e619aa9e82f45b93d30d15 0x5224 : ClosedState 279 (0x22008310000200000000000000000000000000, 0x4000000cfd4080000000000000000000000000))) (br 106 (k 5 8 0x1912725dcaf1dc9ea760bf13d2cea8932057ace2fd6d4e4c3 0x4333 : ClosedState 279 (0x22008300000600000000000000000000000000, 0x4000001cfd0080000000000000000000000000)) (br 97 (br 156 (k 2 3 0x2da4e8c7 0x4323 : ClosedState 279 (0x1022008300000202000000000000000000000000, 0x4000001cfd0480000000000000000000000000)) (br 108 (k 5 5 0x53a6a095535670aba6a21aa697e17f4ec29a59ca758d3d 0x4444 : ClosedState 279 (0x22008300001202000000000000000000000000, 0x104000001cfd0480000000000000000000000000)) (k 5 9 0x1314d57527a05fb2a9a93d14d2ae9886543ea6a2a24f5316649d13d31c99 0x4443 : ClosedState 279 (0x22008300000202000000000000000000000000, 0x104000001cfd1480000000000000000000000000)))) (k 2 3 0x6244c939 0x3223 : ClosedState 279 (0x22008300000200000000000000000000000000, 0x4000001cfd0482000000000000000000000000)))))
  exact ⟨closed0, closed1, closed2, closed3, closed4, closed5, closed6, closed7, closed8, closed9, closed10, closed11, closed12, closed13⟩

private theorem cube0 : ClosedState 279 (0x22008300040200000000000000000000000000, 0x4000000cf90080000000000000000000000000) := replay.1
private theorem cube1 : ClosedState 279 (0x22008300400200000000000000000000000000, 0x4000000ca90080000000000000000000000000) := replay.2.1
private theorem cube2 : ClosedState 279 (0x22008300000000000000000000000000000000, 0x40000008e802aa000000000000000000000000) := replay.2.2.1
private theorem cube3 : ClosedState 279 (0x22008300040002000000080000000000000000, 0x40000008a802a0080000000000000000000000) := replay.2.2.2.1
private theorem cube4 : ClosedState 279 (0x22008300400002000000000000000000000000, 0x40000008ad43a0000000000000000000000000) := replay.2.2.2.2.1
private theorem cube5 : ClosedState 279 (0x22008300004002000000000000000000000000, 0x40000009ed02a0000000000000000000000000) := replay.2.2.2.2.2.1
private theorem cube6 : ClosedState 279 (0x22008300400102000000000000000000000000, 0x40000008ad02a0000000000000000000000000) := replay.2.2.2.2.2.2.1
private theorem cube7 : ClosedState 279 (0x22008300400000000000000000000000000000, 0x40000008a802aa000000000000000000000000) := replay.2.2.2.2.2.2.2.1
private theorem cube8 : ClosedState 279 (0x22008300040020000000000000000000000000, 0x40000008a90280080008000000000000000000) := replay.2.2.2.2.2.2.2.2.1
private theorem cube9 : ClosedState 279 (0x10000022008300010200000000000000000000000000, 0x40000008b80080000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.1
private theorem cube10 : ClosedState 279 (0x1000022008300010008000000000000000000000000, 0x40000008a802a2000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.1
private theorem cube11 : ClosedState 279 (0x22008300100200000000000000000000000000, 0x4000000ce90080000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube12 : ClosedState 279 (0x200000022008300010008000000000000000000000000, 0x1000040000008a802a2000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube13 : ClosedState 279 (0x22008300000200000000000000000000000000, 0x4000000cfd0080000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.2
end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c hl hr h0 e145 e123 e103 e115 e119 e135 e117 hc hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    change c 128 ≠ c 150 at h
    cases e : c 150 <;> simp_all
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    apply cube0 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e114
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x4000000cf90080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 122, 118, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e112
      · exact e122
      · exact e118
      · exact e116
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    apply cube1 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300400200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e118
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x4000000ca90080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 122] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e112
      · exact e122
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    apply cube2 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300000000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008e802aa000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 99, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e97
      · exact e99
      · exact e118
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e67 : c 67 = true := hq (67, true) (by decide)
    apply cube3 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040002000000080000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 114, 67] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e114
      · exact e67
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802a0080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e91
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e110 : c 110 = false := hq (110, false) (by decide)
    apply cube4 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300400002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e118
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ad43a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 104, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e114
      · exact e112
      · exact e104
      · exact e110
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e110 : c 110 = true := hq (110, true) (by decide)
    apply cube5 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300004002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e110
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000009ed02a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 118, 120] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e114
      · exact e112
      · exact e118
      · exact e120
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    have e104 : c 104 = true := hq (104, true) (by decide)
    apply cube6 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300400102000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 118, 104] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e118
      · exact e104
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ad02a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e114
      · exact e112
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    apply cube7 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300400000000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e118
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802aa000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 99] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e97
      · exact e99
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e75 : c 75 = false := hq (75, false) (by decide)
    apply cube8 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040020000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e114
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a90280080008000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112, 91, 75] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e112
      · exact e91
      · exact e75
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e172 : c 172 = true := hq (172, true) (by decide)
    apply cube9 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x10000022008300010200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 112, 172] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e112
      · exact e172
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008b80080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e116
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e168 : c 168 = true := hq (168, true) (by decide)
    apply cube10 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x1000022008300010008000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 99, 112, 168] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e99
      · exact e112
      · exact e168
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802a2000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e97
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    apply cube11 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300100200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e116
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x4000000ce90080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 122, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e112
      · exact e122
      · exact e118
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e168 : c 168 = false := hq (168, false) (by decide)
    have e177 : c 177 = true := hq (177, true) (by decide)
    apply cube12 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x200000022008300010008000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 99, 112, 177] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e99
      · exact e112
      · exact e177
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x1000040000008a802a2000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 168] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e101
      · exact e97
      · exact e168
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = false := hq (122, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    apply cube13 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300000200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x4000000cfd0080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 122, 118, 116, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e112
      · exact e122
      · exact e118
      · exact e116
      · exact e114
