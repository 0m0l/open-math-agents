import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib


-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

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
private theorem replay : ClosedState 279 (0x22008301000020000000000000000000000000, 0x40000008bd0280000000000000000000000000) ∧
    ClosedState 279 (0x22008300010008000000000000000000000000, 0x201000040000008a802a2000000000000000000000000) ∧
    ClosedState 279 (0x22008300010200000000000000000000000000, 0x10000040000008b80080000000000000000000000000) ∧
    ClosedState 279 (0x22008304000200000000000000000000000000, 0x8000000040000008a90480000000000000000000000000) ∧
    ClosedState 279 (0x22008300000002000000000000000000000000, 0x40000009ed42a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300010002000800000000000000000000, 0x40000008ac02a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300010002000000800000000000000000, 0x40000008ac02a0000800000000000000000000) ∧
    ClosedState 279 (0x22008300040020000008000000000000000000, 0x40000008a90280080000000000000000000000) ∧
    ClosedState 279 (0x22008300100008000000000000000000000000, 0x40000008a902a2000000000000000000000000) ∧
    ClosedState 279 (0x22008300010028000000000000000000000000, 0x40000008a80280000000000000000000000000) ∧
    ClosedState 279 (0x22008300040020080000000000000000000000, 0x40000008a90280000000000000000000000000) ∧
    ClosedState 279 (0x22008301001002000000000000000000000000, 0x40000008ed42a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300404002000000000000000000000000, 0x40000008ad03a0000000000000000000000000) ∧
    ClosedState 279 (0x8000000022008304000200000000000000000000000000, 0x40000008a90480000000000000000000000000) := by
  have closed0 : ClosedState 279 (0x22008301000020000000000000000000000000, 0x40000008bd0280000000000000000000000000) :=
    (br 106 (br 122 (br 87 (br 179 (br 173 (k 4 6 0x57c770ac8dee18654a69fa31267c4babe31457 0x4443 : ClosedState 279 (0x820000022008305000420008000000000000000000000, 0x40000008bd0280000000000000000000000000)) (k 5 7 0x5a53d29e2c6575410c54e42da2c48b08d1221bc4589918cbb 0x4323 : ClosedState 279 (0x800000022008305000420008000000000000000000000, 0x20000040000008bd0280000000000000000000000000))) (br 131 (k 4 4 0x2c618aa58a69761fa3155b 0x4443 : ClosedState 279 (0x22008b05000420008000000000000000000000, 0x800000040000008bd0280000000000000000000000000)) (k 5 9 0x141169312a690b58c42c3f46290b2c490a9e27242d5b0298f229e588ab57c42c5e44e4c515d77 0x4323 : ClosedState 279 (0x22008305000420008000000000000000000000, 0x800000040000808bd0280000000000000000000000000)))) (br 79 (br 187 (k 4 7 0xfd53cad95d5049282b8c195f5bd35 0x4444 : ClosedState 279 (0x80000000022008305000420000080000000000000000000, 0x40000008bd0280008000000000000000000000)) (k 5 9 0x30ca782beadb3e13518a58975242a7b0e1352f22f8c341c61c61d972f230c484ac97953d57 0x4334 : ClosedState 279 (0x22008305000420000080000000000000000000, 0x80000000040000008bd0280008000000000000000000000))) (br 75 (br 154 (k 4 5 0x13d29eae82cd59146ab823c629562cd63 0x4334 : ClosedState 279 (0x422008305000420000008000000000000000000, 0x40000008bd0280008080000000000000000000)) (br 158 (k 5 7 0x15f65c56cb195916957d9d04291a186859662161763f4858de21567 0x4444 : ClosedState 279 (0x4022008305000420000008000000000000000000, 0x440000008bd0280008080000000000000000000)) (k 5 8 0xa687ea822ee2345352f0fd11a31461856857156bb8f29c921 0x4323 : ClosedState 279 (0x22008305000420000008000000000000000000, 0x4440000008bd0280008080000000000000000000)))) (br 171 (k 4 6 0x3ca724d44d4a6ac626aa782725e93a28cc3 0x4335 : ClosedState 279 (0x8000022008305000420000000000000000000000000, 0x40000008bd0280008088000000000000000000)) (k 5 8 0x518a695f26a5889953c5582ec55830625a825889c98a2b8ae95942d67 0x4323 : ClosedState 279 (0x22008305000420000000000000000000000000, 0x8000040000008bd0280008088000000000000000000)))))) (br 102 (br 182 (k 5 8 0x30d692b214d199685694942baaca8217a17a2ce2be59cc75753d05749f19c57a7e08f2ceae88d50529 0x4443 : ClosedState 279 (0x4000000022008301000460000000000000000000000000, 0x4000000cbd0280000000000000000000000000)) (br 175 (k 5 9 0x2344295e09131ca78f629e0b38c35352127a53d5923c5dc30cbb94f2349f 0x4443 : ClosedState 279 (0x80000022008301000460000000000000000000000000, 0x400000004000000cbd0280000000000000000000000000)) (k 5 9 0x58c9e98e08f15ea08479072ae0b59065088f31d2902ba3e93ea0aee33223c2bd6753cfd 0x4323 : ClosedState 279 (0x22008301000460000000000000000000000000, 0x408000004000000cbd0280000000000000000000000000)))) (br 97 (br 183 (k 4 6 0x296948ac94f55c15c5744d56d14b24228d4f55c8f 0x4323 : ClosedState 279 (0x8000000022008301000422000000000000000000000000, 0x4000000cbd02c0000000000000000000000000)) (br 133 (br 75 (k 5 7 0x32a9093527a32a2be5dd5d56459c69c654aeace9eada31a4d54f 0x4334 : ClosedState 279 (0x2200a301000422000008000000000000000000, 0x800000004000000cbd02c0000000000000000000000000)) (k 5 7 0x15ca313aa68ac97509116ab1a7a2ba122a693555c8f 0x4443 : ClosedState 279 (0x2200a301000422000000000000000000000000, 0x800000004000000cbd02c0000008000000000000000000))) (br 203 (br 43 (k 5 6 0x26a26aac850ada1393f452d3d13555c8f1632b253cbb89e9594d497 0x4334 : ClosedState 279 (0x800000000000022008301000422000000000000080000000000, 0x800000004000200cbd02c0000000000000000000000000)) (k 4 5 0x135564a78ac93523c56426ab196d4f497 0x5234 : ClosedState 279 (0x800000000000022008301000422000000000000000000000000, 0x800000004000200cbd02c0000000000000080000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008301000422000000000000000000000000, 0x80000800000004000200cbd02c0000000000000000000000000))))) (br 172 (br 154 (k 3 5 0xbb85fd77574a094f 0x4223 : ClosedState 279 (0x10000422008301000420000000000000000000000000, 0x4000000cbd02c2000000000000000000000000)) (br 158 (k 4 6 0xcaabe574545070caabe15d282c197354567 0x4334 : ClosedState 279 (0x10004022008301000420000000000000000000000000, 0x44000000cbd02c2000000000000000000000000)) (k 5 8 0x2a2b397929e0bbb064a47905356748458abe32a28d5105fd3914653d7742d5d 0x4323 : ClosedState 279 (0x10000022008301000420000000000000000000000000, 0x444000000cbd02c2000000000000000000000000)))) (br 144 (k 4 6 0xb3859c4b98a648b38bb6254d 0x5224 : ClosedState 279 (0x23008301000420000000000000000000000000, 0x1000004000000cbd02c2000000000000000000000000)) (k 5 7 0x534b104baf23c9fa18359c59c59d5118a518b14942c40ee5894b26461cbb8ae95160cba94b1e535 0x4443 : ClosedState 279 (0x22008301000420000000000000000000000000, 0x1000004100000cbd02c2000000000000000000000000))))))) (br 100 (br 104 (k 5 6 0x5b4a78f51251fa30c2daa09ea4b85a8ae9ea15129e5183f459d5150479494af 0x5223 : ClosedState 279 (0x22008301000130000000000000000000000000, 0x40000008bd0680000000000000000000000000)) (br 122 (k 5 8 0x55cb38fe3124d4a75352f0614aea9a98959053853ace7ea8216352cae9594d479 0x4323 : ClosedState 279 (0x22008305000030000000000000000000000000, 0x40000008bd0780000000000000000000000000)) (br 97 (k 5 8 0x4c4c524a4f8534c524a2ea59cc09634347e92e1252747e83c84bac608d53531314a7 0x5223 : ClosedState 279 (0x22008301000032000000000000000000000000, 0x4000000cbd0780000000000000000000000000)) (k 3 5 0x12f0f2a698a29a4d50d 0x4444 : ClosedState 279 (0x22008301000030000000000000000000000000, 0x4000000cbd0782000000000000000000000000))))) (br 133 (br 110 (br 97 (br 83 (br 154 (k 5 7 0x790fa3389907925e4e83a89924455c1b42c8bd5aca3 0x4333 : ClosedState 279 (0x42200a301004022000800000000000000000000, 0x40000008bd0690000000000000000000000000)) (k 4 7 0x2b2988b184cace9e85acb1b4e55c6dcb3ab26254d 0x5234 : ClosedState 279 (0x2200a301004022000800000000000000000000, 0x440000008bd0690000000000000000000000000))) (k 3 5 0x13208e314a316b4bd35 0x4444 : ClosedState 279 (0x2200a301004022000000000000000000000000, 0x40000008bd0690000800000000000000000000))) (k 3 4 0x152988ab87a94f29cb1 0x4443 : ClosedState 279 (0x2200a301004020000000000000000000000000, 0x40000008bd0692000000000000000000000000))) (br 104 (k 5 7 0x58c579565aa7a30c16729c5ea7a18614f2ac53cb3986538af504f5 0x4223 : ClosedState 279 (0x2200a301000120000000000000000000000000, 0x40000008bd4690000000000000000000000000)) (k 5 9 0xb182c6574a792ea09ea16730e7a8cd5344bd3515919a18a2ea2c6574a68f27a8fd25cc3 0x4323 : ClosedState 279 (0x2200a301000020000000000000000000000000, 0x40000008bd4790000000000000000000000000)))) (br 97 (br 83 (br 110 (br 154 (br 94 (k 3 4 0x5ad5916d4e4a3 0x4333 : ClosedState 279 (0x422008301004022400800000000000000000000, 0x40002008bd0690000000000000000000000000)) (br 166 (k 4 8 0x65451aea58c2c6caaa2ab8ba93d25ec396b 0x4443 : ClosedState 279 (0x400422008301004022000800000000000000000000, 0x40002008bd0690400000000000000000000000)) (br 76 (br 192 (k 3 5 0x3f9624f4a58a3 0x3223 : ClosedState 279 (0x1000000000422008301004022000810000000000000000000, 0x400040002008bd0690400000000000000000000000)) (k 5 8 0x2de27c4c58f17c1512eaaba623f8570baac62ea58d5929ecb82a2988cbab258c4714f1fd6b 0x5224 : ClosedState 279 (0x422008301004022000810000000000000000000, 0x1000000400040002008bd0690400000000000000000000000))) (k 4 5 0x33a4346282c6baa9256595 0x5245 : ClosedState 279 (0x422008301004022000800000000000000000000, 0x400040002008bd0690400010000000000000000000))))) (br 98 (k 4 8 0x43244578a31bc544ba834a622cea78fea68bd 0x4323 : ClosedState 279 (0x22008301004026000800000000000000000000, 0x440002008bd0690000000000000000000000000)) (k 5 9 0x15102054d3f4564a68b35b4f504c4b3a9a2f4752da29a7e8408bd26d75 0x4443 : ClosedState 279 (0x22008301004022000800000000000000000000, 0x440002008bd0694000000000000000000000000)))) (br 104 (k 5 9 0x46adaac82ce3c8a327a13aa59fa26d41065c59cbea7a335630b39022ce52c8d5b43354f50525 0x5223 : ClosedState 279 (0x22008301000122000800000000000000000000, 0x40002008bd4690000000000000000000000000)) (br 166 (k 5 8 0xa93d42963c9512c61bc2cea784b97f58c8131413a2964698718a3c8b19574bd35 0x4335 : ClosedState 279 (0x400022008301000022000800000000000000000000, 0x40002008bd4790000000000000000000000000)) (k 5 9 0x28207a93aa084f4a593a16329e4e8c520446a6a5584e84685649e8f22cd353d499 0x5222 : ClosedState 279 (0x22008301000022000800000000000000000000, 0x400040002008bd4790000000000000000000000000))))) (br 183 (k 5 11 0x9285d5412962b20572ea4c828c99624ac8d94d494aae4f907 0x4323 : ClosedState 279 (0x8000000022008301000022000000000000000000000000, 0x40002008bd0690000800000000000000000000)) (br 63 (br 75 (k 5 10 0x8693d65c7e862aa20ea29a4949e93517529e55d971fa2e826a4f55929ecb89e4e87a8b39fa31479 0x4323 : ClosedState 279 (0x22008301000022000008008000000000000000, 0x8000000040002008bd0690000800000000000000000000)) (k 5 8 0xdd141334588a32960993756709a8a311ca884c8bd29aa781d44ca6a2f494b2e23d57 0x4323 : ClosedState 279 (0x22008301000022000000008000000000000000, 0x8000000040002008bd0690000808000000000000000000))) (br 203 (br 43 (k 5 11 0x1724f451a6a50494824a4e90d1fa2d54125227a9a8c525c4948f 0x5234 : ClosedState 279 (0x800000000000022008301000022000000000000080000000000, 0x8000000040002008bd0690000800008000000000000000)) (k 5 10 0x2be5aca09512b255d070ce27a2343f54110d0ea2ad3505e8b19567a90d344970b39574948f 0x4333 : ClosedState 279 (0x800000000000022008301000022000000000000000000000000, 0x8000000040002008bd0690000800008000080000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008301000022000000000000000000000000, 0x800008000000040002008bd0690000800008000000000000000)))))) (br 110 (k 5 9 0x31c2daac89a9524e49b0838564ba8fa4c4a7aae4f8b6822d591524e53529cf5 0x4444 : ClosedState 279 (0x22008301004020000000000000000000000000, 0x40002008bd0692000000000000000000000000)) (k 4 6 0x13d0a72d455c1464689b25c5b49c89b29cf5 0x4444 : ClosedState 279 (0x22008301000020000000000000000000000000, 0x40002008bd4692000000000000000000000000)))))))
  have closed1 : ClosedState 279 (0x22008300010008000000000000000000000000, 0x201000040000008a802a2000000000000000000000000) :=
    (br 78 (br 156 (br 172 (br 138 (k 5 7 0x2be4bc7488f14e177316c98172d6ada6259f0284b95b4264dd6656b 0x4444 : ClosedState 279 (0x10001022048300010008000040000000000000000000, 0x201000040000008a802a2000000000000000000000000)) (br 154 (k 5 7 0x17357c60c17650ae662d5d2821420a7172ccb1633e17c438af47d6b 0x4444 : ClosedState 279 (0x10001422008300010008000040000000000000000000, 0x201000040040008a802a2000000000000000000000000)) (k 5 8 0x5188715eb38f6176bbaba0dd67c11eaf85188f1262ed67574d5 0x5224 : ClosedState 279 (0x10001022008300010008000040000000000000000000, 0x201000440040008a802a2000000000000000000000000)))) (br 182 (br 151 (k 4 7 0x29d732f259d4d0ed1baa494b 0x5224 : ClosedState 279 (0x40000010a2008300010008000040000000000000000000, 0x211000040000008a802a2000000000000000000000000)) (br 165 (k 5 7 0x1a229c1aa688ed0d298526acfa82de8345891da4d599 0x4443 : ClosedState 279 (0x4000201022008300010008000040000000000000000000, 0x2110000c0000008a802a2000000000000000000000000)) (k 5 10 0x32e20ec3ab60665772e55b0295c16d4c28c515ea68af90e15e5dcad99728d67 0x4444 : ClosedState 279 (0x4000001022008300010008000040000000000000000000, 0x2112000c0000008a802a2000000000000000000000000)))) (br 152 (k 4 6 0x15d0a719530ab5861ca5374624b392f3154d 0x3223 : ClosedState 279 (0x1122008300010008000040000000000000000000, 0x4211000040000008a802a2000000000000000000000000)) (k 5 7 0xae89aa9217d57cb0a962b65f456d150b0a922f2a5a6a083ab6c18284d518a3756757577 0x5223 : ClosedState 279 (0x1022008300010008000040000000000000000000, 0x4211000140000008a802a2000000000000000000000000))))) (br 174 (br 131 (k 5 7 0x1832f2bba6a16713629d595343754902e567136768578ab0c195624ca135541 0x4444 : ClosedState 279 (0x40000022008b00010008000040000000000000000000, 0x201001040000008a802a2000000000000000000000000)) (br 136 (k 5 9 0x1955dc11e8a8d552c2443745653111e284564648d9255951594554d05aa9633549 0x4335 : ClosedState 279 (0x40000022018300010008000040000000000000000000, 0x201001040000808a802a2000000000000000000000000)) (br 106 (k 5 9 0x518518af2ee59c2b65183790624ca15ad41296057ace508bc98953d4d 0x4444 : ClosedState 279 (0x40000022008300010408000040000000000000000000, 0x201001040010808a802a2000000000000000000000000)) (k 5 8 0xa084d95f10b2b6252315672f2216ac869dcf30e6254f28d4d 0x4444 : ClosedState 279 (0x40000022008300010008000040000000000000000000, 0x201001040010808a806a2000000000000000000000000))))) (br 165 (br 204 (k 3 4 0x25e868d915931258515 0x4333 : ClosedState 279 (0x1000000000200022008300010008000040000000000000000000, 0x241001040000008a802a2000000000000000000000000)) (br 222 (k 4 8 0x534ac85f4b6a825349a869579282989fa2f234515 0x4223 : ClosedState 279 (0x40000000000000200022008300010008000040000000000000000000, 0x1000000241001040000008a802a2000000000000000000000000)) (br 213 (br 61 (k 5 6 0x14f14e3658d0a0ada2f2988a093553cfd0a7ab253515 0x5223 : ClosedState 279 (0x200000000000200022008300010008000040002000000000000000, 0x40001000000241001040000008a802a2000000000000000000000000)) (k 5 7 0x6f16d15f16153c8f2ee498a70cf8bca9e7e897a2a32e2c2a79261fa504bb92f21c83 0x5234 : ClosedState 279 (0x200000000000200022008300010008000040000000000000000000, 0x40001000000241001040000008a802a2000000002000000000000000))) (k 2 2 0x53515 0x5245 : ClosedState 279 (0x200022008300010008000040000000000000000000, 0x40201000000241001040000008a802a2000000000000000000000000))))) (br 183 (br 160 (k 5 8 0x1614346c8be828d895b45b5610c994669c28c9b051a6a5f44db3226a5b5ab53cfd 0x5222 : ClosedState 279 (0x8000010022008300010008000040000000000000000000, 0x241201040000008a802a2000000000000000000000000)) (k 4 6 0x614a309b69cb59fa2c202b946c89833f535 0x4333 : ClosedState 279 (0x8000000022008300010008000040000000000000000000, 0x241211040000008a802a2000000000000000000000000))) (k 3 4 0x16b14e26d59 0x4334 : ClosedState 279 (0x22008300010008000040000000000000000000, 0x8241201040000008a802a2000000000000000000000000)))))) (br 87 (br 156 (br 166 (k 5 8 0x628a1037895146b392f29c37459d590a71ba3557d26435541 0x5223 : ClosedState 279 (0x401022008300010008008000000000000000000000, 0x201000040000008a802a2000040000000000000000000)) (br 154 (k 4 8 0x57414e5091f564a4ad60b69735acaeab2af94b 0x4334 : ClosedState 279 (0x1422008300010008008000000000000000000000, 0x201400040000008a802a2000040000000000000000000)) (br 138 (k 4 6 0xb6ace2c4b0814e6ead6ac810eb69a25e54b 0x5234 : ClosedState 279 (0x1022048300010008008000000000000000000000, 0x201400440000008a802a2000040000000000000000000)) (k 5 9 0x4a88f18a28435ac18af83c887146b3ab26e830629d8b2ceae8ae8498a08d130e23ca360c6656756cfd 0x4334 : ClosedState 279 (0x1022008300010008008000000000000000000000, 0x201400440040008a802a2000040000000000000000000))))) (br 174 (br 166 (br 195 (k 5 8 0x2c42645897926a3c8cd05892a12a8a8cd6040a31bcb12be6254f 0x3223 : ClosedState 279 (0x8000040400022008300010008008000000000000000000000, 0x201001040000008a802a2000040000000000000000000)) (k 5 7 0x86b9e3144782c48506eb0629d5918ab38df8872be59d4f 0x4223 : ClosedState 279 (0x40400022008300010008008000000000000000000000, 0x8000201001040000008a802a2000040000000000000000000))) (br 164 (k 1 1 0x111 0x3223 : ClosedState 279 (0x40100022008300010008008000000000000000000000, 0x201401040000008a802a2000040000000000000000000)) (br 160 (k 5 8 0xbbab62d659c509aa1aa83824cc1b3a5dc1aa21c5aada306bbab6053946c195b59cfd 0x5224 : ClosedState 279 (0x40010022008300010008008000000000000000000000, 0x201501040000008a802a2000040000000000000000000)) (k 4 6 0xc185dd933f40bb972c99fa9a89a88aa225854b 0x4443 : ClosedState 279 (0x40000022008300010008008000000000000000000000, 0x201511040000008a802a2000040000000000000000000))))) (br 180 (br 138 (k 3 5 0x2ce5ac24d8729d4d 0x4323 : ClosedState 279 (0x1000000022048300010008008000000000000000000000, 0x241001040000008a802a2000040000000000000000000)) (k 5 9 0x29697861cb392f29ca0a9a668d504bc4a94f29d4d16729a2cead824c4db3e59d4f504fd 0x4444 : ClosedState 279 (0x1000000022008300010008008000000000000000000000, 0x241001040040008a802a2000040000000000000000000))) (k 4 6 0x13529a11125eac94d4554b 0x4443 : ClosedState 279 (0x22008300010008008000000000000000000000, 0x1241001040000008a802a2000040000000000000000000))))) (br 195 (br 156 (br 60 (k 5 8 0xcab06bbaba32ab68b58b3afa37428c2e653a5eb69811aaa68cf88398b57541 0x4335 : ClosedState 279 (0x8000000001022008300010008000000001000000000000000, 0x201000040000008a802a2008040000000000000000000)) (k 4 4 0xae94916b16b60428c5cd2f5b54d 0x5224 : ClosedState 279 (0x8000000001022008300010008000000000000000000000000, 0x201000040000008a802a2008040001000000000000000))) (br 160 (br 180 (br 126 (k 4 9 0x8514a5194d18b2de53d9325e19283b2a14d284d5 0x5234 : ClosedState 279 (0x8001000010022008340010008000000000000000000000000, 0x201001040000008a802a2008040000000000000000000)) (k 5 8 0x53d4d16b2c2624a68654e925e5346ab6e1932d67492f62d0d 0x4333 : ClosedState 279 (0x8001000010022008300010008000000000000000000000000, 0x201001040000048a802a2008040000000000000000000))) (br 174 (br 179 (k 3 4 0x6a8418b7b167e907 0x4443 : ClosedState 279 (0x8000840010022008300010008000000000000000000000000, 0x1201001040000008a802a2008040000000000000000000)) (k 5 9 0xc896d64cb098907e946838216c5b2267cce949306b586156b29a29a41dc733a5255b 0x4334 : ClosedState 279 (0x8000040010022008300010008000000000000000000000000, 0x1a01001040000008a802a2008040000000000000000000))) (k 4 5 0x2d65850d3342dab08c99a753cfd 0x5224 : ClosedState 279 (0x8000000010022008300010008000000000000000000000000, 0x1241001040000008a802a2008040000000000000000000)))) (br 166 (br 174 (k 5 8 0x1842c42c53509545466b021aa6254f18113614e1aa2c58353c6709918a2c44d466b0235428c5e4d553c79 0x5224 : ClosedState 279 (0x8000040400022008300010008000000000000000000000000, 0x201011040000008a802a2008040000000000000000000)) (k 4 5 0x59c4d94e0a335428d8953d69 0x4223 : ClosedState 279 (0x8000000400022008300010008000000000000000000000000, 0x241011040000008a802a2008040000000000000000000))) (k 5 7 0x57469c5f4c2ad2574fd0a31830c996218128d83574fd4d4083aee2c4cd57549 0x5223 : ClosedState 279 (0x8000000000022008300010008000000000000000000000000, 0x201411040000008a802a2008040000000000000000000))))) (br 204 (br 51 (br 160 (br 154 (k 3 3 0xd915d18353cfd 0x4444 : ClosedState 279 (0x1000000000010422008300010008000000000008000000000000, 0x8000201000040000008a802a2008040000000000000000000)) (k 5 9 0xb79673f49505bca5aee59ca13555d0509aa0b7b16584bb9673352f0c1a9e2ce5bd5d3f50d 0x4443 : ClosedState 279 (0x1000000000010022008300010008000000000008000000000000, 0x8000201000440000008a802a2008040000000000000000000))) (br 164 (k 1 1 0x135 0x4323 : ClosedState 279 (0x1000000000100022008300010008000000000008000000000000, 0x8000201010040000008a802a2008040000000000000000000)) (k 5 7 0x1f46e86ea6a0dd5ad1515d0bbad2574fd0b79fa9aa9e2624e457454a6a26a574b098916d2ee5e5394554b 0x4323 : ClosedState 279 (0x1000000000000022008300010008000000000008000000000000, 0x8000201110040000008a802a2008040000000000000000000)))) (br 156 (k 5 6 0xbb9ba2ce57cd55745745b55b2be7e82ba5a8b59baac85b48152d35 0x5223 : ClosedState 279 (0x1000000000001022008300010008000000000000000000000000, 0x8000201000040000008a802a2008040000008000000000000)) (br 160 (br 126 (k 5 8 0x17d2c204194e26d4f4d41793164a8a5142caad22ce1c15bd8b09b5dd5d 0x5224 : ClosedState 279 (0x1000000000010022008340010008000000000000000000000000, 0x8000201001040000008a802a2008040000008000000000000)) (k 4 6 0x66a5e35439e584d520eae81aa5856f57535 0x5222 : ClosedState 279 (0x1000000000010022008300010008000000000000000000000000, 0x8000201001040000048a802a2008040000008000000000000))) (k 4 6 0x16aae8ca9852ba7e80f626d6f3f5350ae92f4d54b 0x5222 : ClosedState 279 (0x1000000000000022008300010008000000000000000000000000, 0x8000201011040000008a802a2008040000008000000000000))))) (br 180 (k 4 8 0x25e585411732bea68a6829cc58a1106ca8d5504fd 0x5223 : ClosedState 279 (0x1000000022008300010008000000000000000000000000, 0x1008000201000040000008a802a2008040000000000000000000)) (br 192 (k 3 4 0x41cb54d54b 0x3223 : ClosedState 279 (0x1000000000022008300010008000000000000000000000000, 0x1008001201000040000008a802a2008040000000000000000000)) (k 5 7 0x5847b4d42dab094f14f1ec53c8350426a4186f14e26229e9a94d1ec2625056d16d53c4c57724d4b 0x4226 : ClosedState 279 (0x22008300010008000000000000000000000000, 0x1009001201000040000008a802a2008040000000000000000000))))))))
  have closed2 : ClosedState 279 (0x22008300010200000000000000000000000000, 0x10000040000008b80080000000000000000000000000) :=
    (br 102 (br 166 (br 148 (k 5 11 0x539310a741c5b8a08a705395a2dc5794920e08716ea49912b6c092aca82ce11e5b986569ca16d30cd5 0x5234 : ClosedState 279 (0x400032008300010240000000000000000000000000, 0x10000040000008b80080000000000000000000000000)) (k 5 8 0x18111f20e19629d670c3a824548f5a4a48a08a716725430cb4a2ab08d5 0x5225 : ClosedState 279 (0x400022008300010240000000000000000000000000, 0x10000050000008b80080000000000000000000000000))) (br 160 (br 126 (br 106 (k 1 1 0xa1 0x5223 : ClosedState 279 (0x10022008340010640000000000000000000000000, 0x10400040000008b80080000000000000000000000000)) (br 202 (k 5 8 0x16ec5aba2fa574950a716e6485855d1290478b71a43cac231659d9325569 0x4333 : ClosedState 279 (0x400000000010022008340010240000000000000000000000000, 0x10400040000008b80480000000000000000000000000)) (k 4 6 0x4a44782ce2c244ad216929d29255a5 0x4334 : ClosedState 279 (0x10022008340010240000000000000000000000000, 0x400000010400040000008b80480000000000000000000000000)))) (k 5 6 0x2c65b96739411e5b9aa0b70893550d0ca96f2dc2dcd557561 0x5234 : ClosedState 279 (0x10022008300010240000000000000000000000000, 0x10400040000048b80080000000000000000000000000))) (br 164 (k 5 7 0xab1695f4e505dcafba616a5d8cd8438b75dd5b4455d 0x4443 : ClosedState 279 (0x100022008300010240000000000000000000000000, 0x10410040000008b80080000000000000000000000000)) (br 152 (k 4 6 0x5bca72eeae8478a755c3f54f 0x4444 : ClosedState 279 (0x122008300010240000000000000000000000000, 0x10510040000008b80080000000000000000000000000)) (br 159 (k 5 10 0x177654fd2d46aada16a354604ca97758407e90eb594e5dc5b8d562c3f4ab96115a32c538d559d5d 0x5245 : ClosedState 279 (0x8022008300010240000000000000000000000000, 0x10510140000008b80080000000000000000000000000)) (k 4 5 0x1615f4b6815c30cb723c62cb095729d5d 0x5222 : ClosedState 279 (0x22008300010240000000000000000000000000, 0x10518140000008b80080000000000000000000000000))))))) (br 179 (br 67 (br 131 (k 5 7 0x1722eeae82e55b3d4186b789488f56cfd50417731ead9fa2b67aa721ba5854d 0x5225 : ClosedState 279 (0x800000022008b00010200000000080000000000000000, 0x10000040000008b800c0000000000000000000000000)) (br 136 (k 5 9 0x29d610a72eeae9fa3940bd42d8b312a8a7e1fa1772b6ae96a2b68aa7214e30d4d 0x4335 : ClosedState 279 (0x800000022018300010200000000080000000000000000, 0x10000040000808b800c0000000000000000000000000)) (br 126 (br 156 (k 5 10 0x5346b05c8504beb166048f0b1172ab94ee98ab8a0b261725dd6b2ec2ee5c8b69774a55b 0x5224 : ClosedState 279 (0x800001022008340010200000000080000000000000000, 0x10000040010808b800c0000000000000000000000000)) (br 152 (br 168 (k 3 3 0x19529a1ca26589 0x4444 : ClosedState 279 (0x801000122008340010200000000080000000000000000, 0x10001040010808b800c0000000000000000000000000)) (k 5 11 0x2c61292855d15d09d17231c479a7132bc864d6963469cc998b5bd4f1851ca1325e55d12955d4d 0x4333 : ClosedState 279 (0x800000122008340010200000000080000000000000000, 0x11001040010808b800c0000000000000000000000000))) (br 160 (br 71 (k 5 7 0xab1760ca90a5d95b2bc31c991b518e54431cb0aba5f58b 0x4333 : ClosedState 279 (0x800010022008340010200000000880000000000000000, 0x10001140010808b800c0000000000000000000000000)) (k 5 7 0x584a718e3162c44c8af2de3384a418e57ab6ae8508ab5456b 0x4333 : ClosedState 279 (0x800010022008340010200000000080000000000000000, 0x10001140010808b800c0000000800000000000000000))) (k 5 6 0x5aca72166242ba508c58c28b5624a74a458429d0d0a74a54d 0x4223 : ClosedState 279 (0x800000022008340010200000000080000000000000000, 0x10011140010808b800c0000000000000000000000000))))) (k 4 6 0x374a685dcb93d4534bea2a0c6aba534f51894548f 0x4443 : ClosedState 279 (0x800000022008300010200000000080000000000000000, 0x10000040010848b800c0000000000000000000000000))))) (br 74 (br 156 (k 5 9 0x57dad3428a97d08aaa2504be8beabac594d030d5d69d3102b6ae92663831d5b2bd77 0x5234 : ClosedState 279 (0x800001022008300010200000004000000000000000000, 0x10000040000008b800c0000000080000000000000000)) (br 160 (br 131 (k 5 7 0xde5dc7a86755b3555d0b4ab665cb7869d6f094b3aadaba7e8b19a731e5454d 0x4444 : ClosedState 279 (0x800010022008b00010200000004000000000000000000, 0x10001040000008b800c0000000080000000000000000)) (k 5 7 0x4c8af1bcc78574ad95e31cd505dd5d2fab58638af19c16a4c8a723cfd 0x4443 : ClosedState 279 (0x800010022008300010200000004000000000000000000, 0x10001040000808b800c0000000080000000000000000))) (br 152 (k 5 8 0x14d04a55d62cfd29c8382bab59fa55c5f4588ca8e54a463a9a37977 0x4444 : ClosedState 279 (0x800000122008300010200000004000000000000000000, 0x10011040000008b800c0000000080000000000000000)) (k 5 8 0x11e948a7053b0e192ae8c38c39935e54f0649792b45a4bc9faca85897945467cd398f4a54d 0x5223 : ClosedState 279 (0x800000022008300010200000004000000000000000000, 0x10011140000008b800c0000000080000000000000000))))) (br 88 (br 166 (k 5 7 0xab98d2d23945a5150e51524e5310949fa15e1327e9aa5a4728264a79962d232ca745563 0x4323 : ClosedState 279 (0x800400022008300010200010000000000000000000000, 0x10000040000008b800c0000004080000000000000000)) (k 5 9 0x171614ae97d3f53102b4539fabe8578d514e0af354cb5754122a0a72aec281aa57aee29cc5aba45539 0x5223 : ClosedState 279 (0x800000022008300010200010000000000000000000000, 0x10400040000008b800c0000004080000000000000000))) (br 156 (br 106 (k 5 9 0x19956d5d3165f4a6830ca117232d6d2bc186af8be95d62c8f 0x4323 : ClosedState 279 (0x800001022008300010600000000000000000000000000, 0x10000040000008b800c0010004080000000000000000)) (br 138 (k 3 6 0x15eb6ad65dcbe94d 0x4323 : ClosedState 279 (0x800001022048300010200000000000000000000000000, 0x10000040000008b804c0010004080000000000000000)) (k 5 8 0x15d05c91a7e8574504adada2ba56d853f429ced2d42da5c98b0665772e4c5aba534f5 0x4335 : ClosedState 279 (0x800001022008300010200000000000000000000000000, 0x10000040040008b804c0010004080000000000000000)))) (br 160 (br 126 (k 5 9 0x15c8f18e508508b50688a130c5a91e0a13545a98e5585dc570de63caf0ab0a12d44c86895d3d4a7 0x4323 : ClosedState 279 (0x800010022008340010200000000000000000000000000, 0x10001040000008b800c0010004080000000000000000)) (k 5 8 0x1ea394574b084c8c70adaba57a9a6a815e2e55b0a1172b7aba2ba7a8b685a8935745594d39507 0x4333 : ClosedState 279 (0x800010022008300010200000000000000000000000000, 0x10001040000048b800c0010004080000000000000000))) (br 166 (k 5 11 0xaf1323242a25a4a915615e648bb2346381bc4c8a732c374b498e858c30a118631c374508992bcd5 0x5225 : ClosedState 279 (0x800400022008300010200000000000000000000000000, 0x10011040000008b800c0010004080000000000000000)) (k 5 9 0x2d58b57c8f14e11161469cb0a2a35457414e62d156556b5440a72344c8539862bcbb9fa54531 0x4443 : ClosedState 279 (0x800000022008300010200000000000000000000000000, 0x10411040000008b800c0010004080000000000000000)))))))) (br 207 (br 131 (k 4 5 0x17933a3b835472ac6a6935 0x4334 : ClosedState 279 (0x8000000000000022008b00010200000000000000000000000000, 0x810000040000008b800c0000000000000000000000000)) (k 5 7 0xd51fa4540deb586a91532c29265aee29a0431bc5bcab32cc71dc1875349f8ee53c87 0x4226 : ClosedState 279 (0x8000000000000022008300010200000000000000000000000000, 0x810000040000808b800c0000000000000000000000000))) (br 138 (k 4 5 0xb91aa15d3f46aa9e2d26254d 0x4323 : ClosedState 279 (0x22048300010200000000000000000000000000, 0x8000000810000040000008b800c0000000000000000000000000)) (br 114 (k 5 7 0xababa9a81dc4d9fa2c683a8208726c6a8ad16e41d4d 0x4443 : ClosedState 279 (0x22008300050200000000000000000000000000, 0x8000000810000040040008b800c0000000000000000000000000)) (br 154 (k 5 6 0x13a2e54f0cc88fac25c92955c664b78a697f5e41a75e4fd2e55d 0x5225 : ClosedState 279 (0x422008300010200000000000000000000000000, 0x8000000810000040040008bc00c0000000000000000000000000)) (k 5 7 0xa094d5742ba5353116b4a416b5a53129a4a9fa2820b70eea0aba5a4d5 0x5225 : ClosedState 279 (0x22008300010200000000000000000000000000, 0x8000000810000440040008bc00c0000000000000000000000000))))))))
  have closed3 : ClosedState 279 (0x22008304000200000000000000000000000000, 0x8000000040000008a90480000000000000000000000000) :=
    (br 190 (br 85 (br 166 (br 179 (k 4 7 0xb19693720609322a4c3216c68669152c62a51f 0x4223 : ClosedState 279 (0x400800400022008304000200002000000000000000000000, 0x8000000040000008a90480000000000000000000000000)) (k 5 8 0x17f2dc5d4b185fd752b2304a769c5045fd750c0ac62feafa7ac3819a2a4c357d07 0x4443 : ClosedState 279 (0x400000400022008304000200002000000000000000000000, 0x8800000040000008a90480000000000000000000000000))) (br 164 (k 4 7 0xcb821c5b8ba8bfa42539973056b03356b30d07 0x4335 : ClosedState 279 (0x400000100022008304000200002000000000000000000000, 0x8000400040000008a90480000000000000000000000000)) (br 160 (k 5 7 0xbb99a4954f16b11f2d632cbbaceae85dd7516730e2dd250993f563 0x5234 : ClosedState 279 (0x400000010022008304000200002000000000000000000000, 0x8000500040000008a90480000000000000000000000000)) (k 5 8 0xba9964ec9a830e196b38b74940ba8f22d48f30d0757d3d 0x5222 : ClosedState 279 (0x400000000022008304000200002000000000000000000000, 0x8000510040000008a90480000000000000000000000000))))) (br 78 (br 171 (k 2 3 0x29290935 0x4223 : ClosedState 279 (0x400008000022008304000200000040000000000000000000, 0x8000000040000008a90480002000000000000000000000)) (br 186 (k 4 7 0xc4abe7ca7a5643e476a920cb53c20e32d7759d41 0x4334 : ClosedState 279 (0x440000000022008304000200000040000000000000000000, 0x8008000040000008a90480002000000000000000000000)) (k 5 10 0x4f410759d41177564929350bd14141d3d58c5240c357c5ea7a839594840c4acea0a0e4955d 0x5224 : ClosedState 279 (0x400000000022008304000200000040000000000000000000, 0x48008000040000008a90480002000000000000000000000)))) (br 92 (k 5 10 0xbd57458c2dc10e83b16af95b2ce9e94f1752ce4942f45aa0ea0935 0x4223 : ClosedState 279 (0x400000000022008304000200100000000000000000000000, 0x8000000040000008a90480002040000000000000000000)) (br 124 (k 4 7 0x14f2be2923056b2ae05e8991529eabe55d07 0x4323 : ClosedState 279 (0x400000000022008314000200000000000000000000000000, 0x8000000040000008a90480102040000000000000000000)) (br 118 (k 3 4 0x1369089e98214d30525 0x5234 : ClosedState 279 (0x400000000022008304400200000000000000000000000000, 0x8000000040000018a90480102040000000000000000000)) (br 94 (br 172 (k 4 7 0x14d57cb196e24ab39570cd24230507 0x4443 : ClosedState 279 (0x400010000022008304000200400000000000000000000000, 0x8000000040000018e90480102040000000000000000000)) (k 5 9 0xbb484604a085d4ae9412ec87265a90aea9a50490af21825043046914f29a4f42dccba824889093d2a569 0x5222 : ClosedState 279 (0x400000000022008304000200400000000000000000000000, 0x8010000040000018e90480102040000000000000000000))) (br 97 (br 76 (k 5 9 0x524a093d22a3f4d118a0afa7a839572b2504b50612fe2c62eaaf9674f4c1 0x5234 : ClosedState 279 (0x400000000022008304000202000010000000000000000000, 0x8000000040000018e90480502040000000000000000000)) (k 5 7 0x5b9a24a8564d12349a8534791215243345aab2408c1 0x5222 : ClosedState 279 (0x400000000022008304000202000000000000000000000000, 0x8000000040000018e90480502050000000000000000000))) (k 2 3 0x58cab887 0x5225 : ClosedState 279 (0x400000000022008304000200000000000000000000000000, 0x8000000040000018e90482502040000000000000000000))))))))) (br 92 (br 197 (br 172 (br 131 (k 5 7 0x7cac62ce13d2eacbac6a0843857c59d1f23c438a730d39 0x4333 : ClosedState 279 (0x20000010000022008b04000200100000000000000000000000, 0x408000000040000008a90480000000000000000000000000)) (br 146 (k 5 8 0x9a8da618c929c30c648bd09e9392ba6184397a47ace32e57cb7 0x4443 : ClosedState 279 (0x20000010000026008304000200100000000000000000000000, 0x408000000040000808a90480000000000000000000000000)) (k 5 8 0x9a85b829c47d6723c26a4791f2ee5b9860ae93a5b8872f539 0x4223 : ClosedState 279 (0x20000010000022008304000200100000000000000000000000, 0x408000000044000808a90480000000000000000000000000)))) (br 167 (k 3 4 0x4386e54159d25 0x4334 : ClosedState 279 (0x20000000800022008304000200100000000000000000000000, 0x408010000040000008a90480000000000000000000000000)) (k 5 8 0x6689e94e0d3b2e478a759c1322f53d41c24a3e4c4a7a4e49aabe31210747d4114114147cbd1413255d 0x5223 : ClosedState 279 (0x20000000000022008304000200100000000000000000000000, 0x408010800040000008a90480000000000000000000000000)))) (br 211 (br 154 (k 1 1 0xbd 0x4444 : ClosedState 279 (0x80000000000000422008304000200100000000000000000000000, 0x20408000000040000008a90480000000000000000000000000)) (br 160 (k 5 8 0x2ce438a74942da2f57516d17a9cab20bc8a759c66a4a2da2f466aeab1810e8396b16b09d2f5396855d 0x4323 : ClosedState 279 (0x80000000000010022008304000200100000000000000000000000, 0x20408000000440000008a90480000000000000000000000000)) (k 4 7 0x5ac90ab249423e2da468439672ee47cbd56539 0x4334 : ClosedState 279 (0x80000000000000022008304000200100000000000000000000000, 0x20408000010440000008a90480000000000000000000000000)))) (br 100 (k 3 5 0x92841cbaabaa0935 0x4444 : ClosedState 279 (0x22008304000210100000000000000000000000, 0x80020408000000040000008a90480000000000000000000000000)) (br 124 (k 3 4 0xa09350af96741d3d 0x4335 : ClosedState 279 (0x22008314000200100000000000000000000000, 0x80020408000000040000008a90490000000000000000000000000)) (br 97 (k 5 7 0x4ea722ce9e820e9cada2ce9e91a17710759d5d083ace9ea8215d174264644bfaba4e8b195f4f535 0x5245 : ClosedState 279 (0x22008304000202100000000000000000000000, 0x80020408000000040000018a90490000000000000000000000000)) (k 4 4 0x14126a4e4264a085ad594d4b7 0x3223 : ClosedState 279 (0x22008304000200100000000000000000000000, 0x80020408000000040000018a90492000000000000000000000000))))))) (br 197 (br 85 (br 131 (k 5 7 0x18d13a68abe05a91a19723cc31f2afa7a2ce0bba3eb393d57541 0x5245 : ClosedState 279 (0x20000000000022008b04000200002000000000000000000000, 0x408000000040000008a90480100000000000000000000000)) (br 91 (k 5 9 0x9299a21c7f0cd042ca0ac64ed974f44391e2d62b230ea094958ca7 0x4323 : ClosedState 279 (0x20000000000022008304000200082000000000000000000000, 0x408000000040000808a90480100000000000000000000000)) (br 51 (br 156 (k 5 9 0x23414e4c9a22a4608ad30c2b42a4b318276828247ace21cbd 0x4443 : ClosedState 279 (0x20000000001022008304000200002000000008000000000000, 0x408000000040000808a90480180000000000000000000000)) (k 5 7 0x6b2d2187167564afa7a29e19ab1a829282ca4ca7a2ce5dc29d63504fd 0x4443 : ClosedState 279 (0x20000000000022008304000200002000000008000000000000, 0x408000001040000808a90480180000000000000000000000))) (br 83 (k 5 8 0x2647c8ed4e47e81675653d0cd50525030d635049d9fa2b20c311a2d55959c5fd3b4e48f 0x4444 : ClosedState 279 (0x20000000000022008304000200002800000000000000000000, 0x408000000040000808a90480180000000008000000000000)) (k 4 6 0x1da929411414e48f04948f42c87 0x5234 : ClosedState 279 (0x20000000000022008304000200002000000000000000000000, 0x408000000040000808a90480180800000008000000000000)))))) (br 131 (k 5 8 0xcbabe06248f10e61823c439867cabe9e8186b3aba175136618bd58d41 0x5223 : ClosedState 279 (0x20000000000022008b04000200000000000000000000000000, 0x408000000040000008a90480102000000000000000000000)) (br 91 (k 5 10 0x5ea8221c053ad6574caa7249495564668504acac657d3d 0x5222 : ClosedState 279 (0x20000000000022008304000200080000000000000000000000, 0x408000000040000808a90480102000000000000000000000)) (br 83 (k 5 9 0x3042b259c9da7226a928fd30c2ce9c9253b40ae9a2a089c9f24d4c3059d5d4e453d253b48f 0x4223 : ClosedState 279 (0x20000000000022008304000200000800000000000000000000, 0x408000000040000808a90480182000000000000000000000)) (k 4 6 0x282928afa726191e16b30c4d86356723c87 0x5223 : ClosedState 279 (0x20000000000022008304000200000000000000000000000000, 0x408000000040000808a90480182800000000000000000000)))))) (br 167 (k 4 5 0xa0a162624d419a53996b583b5752d24d525 0x4323 : ClosedState 279 (0x800022008304000200000000000000000000000000, 0x20408000000040000008a90480100000000000000000000000)) (br 164 (k 5 7 0x32e60ad613d5945acbb899090b0e65c8f3b5390c30c92f25d45d5975ad07 0x4323 : ClosedState 279 (0x100022008304000200000000000000000000000000, 0x20408000800040000008a90480100000000000000000000000)) (br 160 (br 177 (k 5 8 0x4f4bb99719a275750c39974f466837ace7e8cb87686f59d25 0x4444 : ClosedState 279 (0x200010022008304000200000000000000000000000000, 0x20408000900040000008a90480100000000000000000000000)) (k 4 6 0x16b19d27a335671770fd2722eec996b59d5d 0x5225 : ClosedState 279 (0x10022008304000200000000000000000000000000, 0x20408200900040000008a90480100000000000000000000000))) (br 158 (k 5 7 0x59c5bac609a8ed61d632ceae85fd87065c8f6cd6716e08f30cae8b541d5f 0x5234 : ClosedState 279 (0x4022008304000200000000000000000000000000, 0x20408000910040000008a90480100000000000000000000000)) (k 5 7 0xcb93116b09916b234b509d18d2640f265d6d234d14e559 0x4334 : ClosedState 279 (0x22008304000200000000000000000000000000, 0x20408000914040000008a90480100000000000000000000000)))))))))
  have closed4 : ClosedState 279 (0x22008300000002000000000000000000000000, 0x40000009ed42a0000000000000000000000000) :=
    (br 122 (br 106 (br 91 (br 166 (k 4 7 0x3645084f45ed593049508f16324d2f169282668a3 0x4333 : ClosedState 279 (0x400022008304000402080000000000000000000000, 0x40000009ed42a0000000000000000000000000)) (br 157 (k 5 8 0x5093a335591590bb2de2755d0bf8c15642744bb12afa7a09d1822ec4b91e908a3 0x4443 : ClosedState 279 (0x2022008304000402080000000000000000000000, 0x400040000009ed42a0000000000000000000000000)) (br 175 (k 5 8 0x46b1a5b55925e9c827424cc12845d86082793a2bc4b8468890de5d91e08d06c498972cd3d 0x4323 : ClosedState 279 (0x80000022008304000402080000000000000000000000, 0x402040000009ed42a0000000000000000000000000)) (k 5 6 0x16d15d2dacaab21692baaca7a066ab2b786c8cd58d41 0x4333 : ClosedState 279 (0x22008304000402080000000000000000000000, 0x80402040000009ed42a0000000000000000000000000))))) (br 75 (br 143 (k 5 6 0x1570bf93aae8a34d42aeac8a30a698a235670791fa2da57c8d52d39 0x5224 : ClosedState 279 (0x22808304000402000008000000000000000000, 0x40000009ed42a0080000000000000000000000)) (br 133 (br 156 (k 5 8 0xac85d4c69794bc4f44ab4e5dd5f0af97732eac8ca9774bd57 0x5222 : ClosedState 279 (0x102200a304000402000008000000000000000000, 0x40800009ed42a0080000000000000000000000)) (k 4 6 0x955a4aea9a15f65c58cae8c4969635674f455d35 0x4443 : ClosedState 279 (0x2200a304000402000008000000000000000000, 0x1040800009ed42a0080000000000000000000000))) (br 203 (br 154 (k 5 6 0x3d8ab88e11e388599b20c491ea59fa2ae18b0bd5b48f52c23ca08b356539 0x4444 : ClosedState 279 (0x800000000000422008304000402000008000000000000000000, 0x40802009ed42a0080000000000000000000000)) (br 165 (k 5 8 0x5b43f5412be5643f43f49e92157c628ac95f4bc13257cfd15c8f 0x4323 : ClosedState 279 (0x800000000200022008304000402000008000000000000000000, 0x440802009ed42a0080000000000000000000000)) (br 187 (k 4 7 0x169504909752722827e8b3 0x4323 : ClosedState 279 (0x800080000000022008304000402000008000000000000000000, 0x200440802009ed42a0080000000000000000000000)) (k 5 9 0x14258d5f4f4a08a09790fd2845f18a18227a908c509d2341025a53d29e504fd23c43 0x4444 : ClosedState 279 (0x800000000000022008304000402000008000000000000000000, 0x80000200440802009ed42a0080000000000000000000000))))) (br 213 (k 4 6 0x52cac95f2cda7107146175272af94f23cbb 0x5222 : ClosedState 279 (0x200000000000000022008304000402000008000000000000000000, 0x800000000000040802009ed42a0080000000000000000000000)) (br 93 (br 47 (k 4 5 0x48413aae9394d4272b38bfa7a28cfd 0x5224 : ClosedState 279 (0x22008304000402200008000000800000000000, 0x200800000000000040802009ed42a0080000000000000000000000)) (k 5 8 0x4f4a093513d2765049a88e14d0794d4d3abe53c564ba8afa42ab81e46f59c8f 0x4333 : ClosedState 279 (0x22008304000402200008000000000000000000, 0x200800000000000040802009ed42a0080000000000800000000000))) (k 3 5 0x58cbf9670be2ee52cb3 0x4443 : ClosedState 279 (0x22008304000402000008000000000000000000, 0x200800000000000040802009ed42a0280000000000000000000000))))))) (br 87 (br 131 (k 4 7 0x6b6ad632ce7ea820b1967504bc9693f54d 0x5222 : ClosedState 279 (0x22008b04000402008000000000000000000000, 0x40000009ed42a0080008000000000000000000)) (k 5 7 0x14b2822be5684d4afb16508d60d65982348f13d2422726284c93d29e504fd15d67 0x4333 : ClosedState 279 (0x22008304000402008000000000000000000000, 0x40000809ed42a0080008000000000000000000))) (br 71 (br 131 (br 102 (k 4 7 0x2d2a6819cab14229a7e80ab6855f5a4635592353d 0x4323 : ClosedState 279 (0x22008b04000442000000800000000000000000, 0x40000009ed42a0088008000000000000000000)) (br 96 (k 4 8 0x2d2169142d187c9596347157d3d05653d5bd35 0x4334 : ClosedState 279 (0x22008b04000403000000800000000000000000, 0x40000009ed42e0088008000000000000000000)) (k 5 9 0xae9325a53d0794842ae9a82425758957cb185ec38abeaca7a5049d 0x4334 : ClosedState 279 (0x22008b04000402000000800000000000000000, 0x40000009ed42e1088008000000000000000000)))) (br 171 (br 144 (k 3 4 0xbb5948d09d06f2ecc5 0x4333 : ClosedState 279 (0x8000023008304000402000000800000000000000000, 0x40000809ed42a0088008000000000000000000)) (br 154 (k 4 6 0x5352f5b53907918219931abf97b4e559 0x5222 : ClosedState 279 (0x8000422008304000402000000800000000000000000, 0x41000809ed42a0088008000000000000000000)) (k 5 8 0x5a4c119a2b230e1e4a31592da2da7e84eca13143125656d2349d15930539 0x4323 : ClosedState 279 (0x8000022008304000402000000800000000000000000, 0x441000809ed42a0088008000000000000000000)))) (br 51 (k 5 7 0xac99a468132a0ade5349c9fa29a1692ea6089d4f50b 0x4333 : ClosedState 279 (0x22008304000402000000800008000000000000, 0x8000040000809ed42a0088008000000000000000000)) (k 5 7 0x908792644e42725594d3f4a30a11321422725dabe4e82d29e92157ccd 0x5223 : ClosedState 279 (0x22008304000402000000800000000000000000, 0x8000040000809ed42a0088008000008000000000000))))) (br 131 (k 5 13 0x55c30e5d45a4ae9872ea3c89095d2742d24699a0d624cc1176afa7a5042d2668b49753654d 0x5222 : ClosedState 279 (0x22008b04000402000000000000000000000000, 0x40000009ed42a0088008800000000000000000)) (br 171 (k 5 7 0x468fd04ed995653517c2844d54f23e26a57c7e8ce24226a4a88909db5eb791f11c6b 0x4443 : ClosedState 279 (0x8000022008304000402000000000000000000000000, 0x40000809ed42a0088008800000000000000000)) (k 3 7 0x19a5749097553cac95f 0x3223 : ClosedState 279 (0x22008304000402000000000000000000000000, 0x8000040000809ed42a0088008800000000000000000)))))))) (br 183 (br 91 (k 5 8 0x1210ca98165d350c584eb56b18cd2baa0857cac8671361324590217157cac95d2753d 0x5225 : ClosedState 279 (0x8000000022008304000002080000000000000000000000, 0x40000009ed46a0000000000000000000000000)) (br 131 (k 2 2 0x4f499 0x4443 : ClosedState 279 (0x8000000022008b04000002000000000000000000000000, 0x40000009ed46a0080000000000000000000000)) (br 83 (br 126 (k 5 6 0x17f4f45d4338979671e42823c89e91a4e93209926aae8b394b4bcab 0x4323 : ClosedState 279 (0x8000000022008344000002000800000000000000000000, 0x40000809ed46a0080000000000000000000000)) (k 5 8 0x4d89ea6a0b893a6354b2821992c6275594f52f13d13d4d4c1 0x5234 : ClosedState 279 (0x8000000022008304000002000800000000000000000000, 0x40000849ed46a0080000000000000000000000))) (k 3 3 0xacad612f4d557 0x4444 : ClosedState 279 (0x8000000022008304000002000000000000000000000000, 0x40000809ed46a0080800000000000000000000))))) (br 92 (k 5 8 0x5babe0838b726d3d2baac89e95d09e96e83a8224a3047e825d4b09714e608b762d35 0x5223 : ClosedState 279 (0x22008304000002100000000000000000000000, 0x8000000040000009ed46a0000000000000000000000000)) (br 197 (br 78 (br 131 (k 4 6 0x9b27a2349dab22c659d41 0x3223 : ClosedState 279 (0x20000000000022008b04000002000040000000000000000000, 0x8000000040000009ed46a0100000000000000000000000)) (br 91 (k 4 4 0x15f2ba9e8b18b1ab257d2f 0x4323 : ClosedState 279 (0x20000000000022008304000002080040000000000000000000, 0x8000000040000809ed46a0100000000000000000000000)) (br 126 (k 4 6 0x4f49aae213d11a15c4f49958d41 0x4335 : ClosedState 279 (0x20000000000022008344000002000040000000000000000000, 0x8000000040000809ed46a0180000000000000000000000)) (k 5 8 0x4b8ae96b29c0a75053531a2ce9ea5e053a829aa4a12f1365fc9e92e29cc1 0x4443 : ClosedState 279 (0x20000000000022008304000002000040000000000000000000, 0x8000000040000849ed46a0180000000000000000000000))))) (k 5 9 0x14b0b197519d3d1754e458c2c6a094b59425d8d0a74f52f09b30450426c9705734e0ceae94b29cfd 0x5227 : ClosedState 279 (0x20000000000022008304000002000000000000000000000000, 0x8000000040000009ed46a0100040000000000000000000))) (k 5 9 0x13d0a4b1a06fd7b29d634f4994bc53c26c5992e26a53a4a15f4f45dc63cd384c88d59d63504fd 0x4323 : ClosedState 279 (0x22008304000002000000000000000000000000, 0x20008000000040000009ed46a0100000000000000000000000)))))) (br 138 (k 4 7 0x2224e4ab14b2b22d49e85b8ab3356113926a2dcd5 0x4223 : ClosedState 279 (0x22048300000002000000000000000000000000, 0x4000000ded42a0000000000000000000000000)) (br 158 (k 5 7 0x20e4e8539075bc1942dd110acade2beb0a0e668af8970af92eb195926a2dcd5 0x5223 : ClosedState 279 (0x4022008300000002000000000000000000000000, 0x4004000ded42a0000000000000000000000000)) (k 4 7 0x132097564c115705e57f5645292e2dcd5 0x5234 : ClosedState 279 (0x22008300000002000000000000000000000000, 0x404004000ded42a0000000000000000000000000)))))
  have closed5 : ClosedState 279 (0x22008300010002000800000000000000000000, 0x40000008ac02a0000000000000000000000000) :=
    (br 138 (br 151 (br 168 (br 197 (k 5 8 0x17109d152b18cbad616e1596549914616e28c3d352b782964e8a365d8f 0x5224 : ClosedState 279 (0x200000010000a2048300010002000800000000000000000000, 0x40000008ac02a0000000000000000000000000)) (k 4 7 0x32ac09fa5357915e051b2a534b898f5b4c5 0x4444 : ClosedState 279 (0x10000a2048300010002000800000000000000000000, 0x20000000000040000008ac02a0000000000000000000000000))) (k 5 6 0x1590c52deaba6a1975ac30eb0aae2da584aca969c8585731950bfb0e86ac655d4d 0x4223 : ClosedState 279 (0xa2048300010002000800000000000000000000, 0x1000040000008ac02a0000000000000000000000000))) (br 165 (br 156 (k 4 8 0x9d356d396902fa2bb4ec58c515eb6959 0x4334 : ClosedState 279 (0x201022048300010002000800000000000000000000, 0xc0000008ac02a0000000000000000000000000)) (br 136 (k 5 7 0x5f58b17d65c5f56f051b16c7aa211e65cc58bf9575e559 0x4443 : ClosedState 279 (0x200022058300010002000800000000000000000000, 0x10c0000008ac02a0000000000000000000000000)) (k 5 7 0x1791e57f31e0abadaa684a8bc88d1632da5c93a31663ca3544fd 0x4323 : ClosedState 279 (0x200022048300010002000800000000000000000000, 0x10c0010008ac02a0000000000000000000000000)))) (br 172 (br 156 (k 4 7 0x9d0990cb8c7664a8b162bd6b 0x4443 : ClosedState 279 (0x10001022048300010002000800000000000000000000, 0x2000c0000008ac02a0000000000000000000000000)) (k 5 8 0x55c55c0f22849d04e9635fcab92aa696e09515c5e44e9322bc2d6a797f0b75bd8b16153511 0x5234 : ClosedState 279 (0x10000022048300010002000800000000000000000000, 0x2010c0000008ac02a0000000000000000000000000))) (k 5 11 0x3ca9a7e9570649fa0b59973f5512ba55d3514f2d65ccaba9a518152b4afa2d22a4c8ac266939 0x5222 : ClosedState 279 (0x22048300010002000800000000000000000000, 0x102000c0000008ac02a0000000000000000000000000))))) (br 154 (br 151 (br 168 (br 92 (k 4 8 0x13a7e8ad65c4487e8ad05489d63d6f41c4c8c5 0x5223 : ClosedState 279 (0x10004a2008300010002100800000000000000000000, 0x40040008ac02a0000000000000000000000000)) (br 81 (k 5 8 0x302314ac8c787e8bd15aa0b160c5adecb9875aca5957 0x4443 : ClosedState 279 (0x10004a2008300010002000a00000000000000000000, 0x40040008ac02a0100000000000000000000000)) (k 5 8 0xb581fa23dd758c75d6b62ccc84e85ea8218b18a2649d63d6f 0x4444 : ClosedState 279 (0x10004a2008300010002000800000000000000000000, 0x40040008ac02a0100200000000000000000000)))) (k 5 9 0xf6b589927429a4ca1a3145e831661d4158c5bd5729a7e8b98cb8cbab2b595715758539 0x5222 : ClosedState 279 (0x4a2008300010002000800000000000000000000, 0x1000040040008ac02a0000000000000000000000000))) (br 165 (k 5 7 0x51a9a04eb2eb69594e40a35456f2ba197674bfac655cfd 0x4333 : ClosedState 279 (0x200422008300010002000800000000000000000000, 0xc0040008ac02a0000000000000000000000000)) (br 172 (k 4 7 0x15741c9d05cca341ca6aa236418b65d6b16155d39 0x4443 : ClosedState 279 (0x10000422008300010002000800000000000000000000, 0x2000c0040008ac02a0000000000000000000000000)) (br 81 (br 126 (k 5 7 0x16f2fe282c3aba161179192ceade53c316c39975ad51 0x5234 : ClosedState 279 (0x422008340010002000a00000000000000000000, 0x102000c0040008ac02a0000000000000000000000000)) (k 5 7 0xa0ade5e429a55c572824e821a4a8bd15a548a6862d6f41c5ad5727551 0x4335 : ClosedState 279 (0x422008300010002000a00000000000000000000, 0x102000c0040048ac02a0000000000000000000000000))) (k 2 2 0x7e957 0x4666 : ClosedState 279 (0x422008300010002000800000000000000000000, 0x102000c0040008ac02a0000200000000000000000000)))))) (br 122 (br 156 (br 197 (k 5 10 0x11ebd8cab326ac9d5640c4a5ecb8de9ab69c9d1522bd4b5b459d5d 0x4333 : ClosedState 279 (0x20000000001022008304010002000800000000000000000000, 0x440040008ac02a0000000000000000000000000)) (k 4 6 0x55cb3ada5742ce146a5ada5742ba4e94b2ad99 0x3223 : ClosedState 279 (0x1022008304010002000800000000000000000000, 0x20000000000440040008ac02a0000000000000000000000000))) (br 160 (k 4 6 0x36458ca5851ade2ac5e452d7d274fd 0x3223 : ClosedState 279 (0x10022008304010002000800000000000000000000, 0x1440040008ac02a0000000000000000000000000)) (k 5 10 0x4e8146b789d16b312b3a9e05f4a95e49d2d25754b29a7e82ba4a9fa534d9 0x4226 : ClosedState 279 (0x22008304010002000800000000000000000000, 0x11440040008ac02a0000000000000000000000000)))) (br 98 (br 134 (k 3 5 0x2a22a24e8d95345352f 0x4443 : ClosedState 279 (0x2200c300010006000800000000000000000000, 0x44004000cac02a0000000000000000000000000)) (k 5 7 0x51a721493344e55d3b42d22da9cace11ea58b495108f52d610a32c613a5756702dd63574cd4a54d 0x5224 : ClosedState 279 (0x22008300010006000800000000000000000000, 0x44004400cac02a0000000000000000000000000))) (br 74 (br 194 (br 126 (br 148 (k 3 4 0x16330ea693b 0x4443 : ClosedState 279 (0x4000000000032008340010002000804000000000000000000, 0x44004000cac02a4000000000000000000000000)) (k 5 11 0x2d2978bca9a0be93a3c82c6c8aba5444e94b36431ca90b598e2a252cab5a53117d0bea9ab38a59574bd39 0x4333 : ClosedState 279 (0x4000000000022008340010002000804000000000000000000, 0x45004000cac02a4000000000000000000000000))) (k 5 8 0xa08ac863967444569ba13a5442d659d392c26e8d9061da7574b1858d67282b097d3354d 0x4335 : ClosedState 279 (0x4000000000022008300010002000804000000000000000000, 0x44004004cac02a4000000000000000000000000))) (br 202 (br 134 (k 5 7 0xb58b18b19322c65a45657b2bd4d15d05849d5bcae84c8578994bd633f541 0x5234 : ClosedState 279 (0x40000000000002200c300010002000804000000000000000000, 0x400000000044004000cac02a4000000000000000000000000)) (br 126 (br 151 (k 1 1 0x173 0x5245 : ClosedState 279 (0x4000000000000a2008340010002000804000000000000000000, 0x400000000044004400cac02a4000000000000000000000000)) (br 179 (k 5 7 0x15d1a72fa584b48b19694a54d0c58af5745ecbc95153541 0x4333 : ClosedState 279 (0x400000800000022008340010002000804000000000000000000, 0x40000000004c004400cac02a4000000000000000000000000)) (k 4 8 0x544b494116b53447c18d61ccb96f58c5bd4f504cd 0x4323 : ClosedState 279 (0x400000000000022008340010002000804000000000000000000, 0x40008000004c004400cac02a4000000000000000000000000)))) (k 5 9 0x2925049c85456725e2fa5042cee798716715a23e838b758d293342ba5457d3754d 0x5224 : ClosedState 279 (0x400000000000022008300010002000804000000000000000000, 0x400000000044004404cac02a4000000000000000000000000)))) (br 134 (k 5 9 0xbcafaa594f02358b1322bc4e9faa095117f16e2ba544b49462a228c991692bd4d 0x3223 : ClosedState 279 (0x2200c300010002000804000000000000000000, 0x40400000000044004000cac02a4000000000000000000000000)) (br 166 (k 5 8 0xc39733025ec3f56905499a2c6a589c95959d7d18731e2b2b391f5842bc47d630cd61d29 0x4443 : ClosedState 279 (0x400022008300010002000804000000000000000000, 0x40400000000044004400cac02a4000000000000000000000000)) (k 5 8 0x2bd4114159c1a42c2c5a724a4b189952c4a4a09390bf8574442453937450453caf3f55d 0x4323 : ClosedState 279 (0x22008300010002000804000000000000000000, 0x40400000040044004400cac02a4000000000000000000000000)))))) (k 3 5 0x9795d2a286939 0x5224 : ClosedState 279 (0x22008300010002000800000000000000000000, 0x44004000cac02a4000004000000000000000000)))))))
  have closed6 : ClosedState 279 (0x22008300010002000000800000000000000000, 0x40000008ac02a0000800000000000000000000) :=
    (br 179 (br 166 (br 122 (k 3 3 0x2fa30e2bd39 0x4444 : ClosedState 279 (0x800400022008304010002000000800000000000000000, 0x40000008ac02a0000800000000000000000000)) (br 98 (k 5 7 0x5e4b49510f201e57d4a55d2744a4cd1a50f220e15c9d17930a694b58da4c539 0x3223 : ClosedState 279 (0x800400022008300010006000000800000000000000000, 0x4000000cac02a0000800000000000000000000)) (br 74 (k 5 8 0x274669510915a4691324e41fa949512721595fc519692726a8574b488f9fa9490d654a1 0x4223 : ClosedState 279 (0x800400022008300010002000004800000000000000000, 0x4000000cac02a4000800000000000000000000)) (k 4 6 0x28c6686720e19a1fa57d0b0af0fd2a23c8cd47ca1 0x4333 : ClosedState 279 (0x800400022008300010002000000800000000000000000, 0x4000000cac02a4000804000000000000000000))))) (br 134 (k 3 4 0xa08355413f43352f 0x5245 : ClosedState 279 (0x80000002200c300010002000000800000000000000000, 0x400040000008ac02a0000800000000000000000000)) (br 126 (br 160 (br 174 (k 4 7 0x3326d4a8b162650b1891632a2f18b199969d6f 0x5222 : ClosedState 279 (0x840010022008340010002000000800000000000000000, 0x400040004008ac02a0000800000000000000000000)) (k 5 10 0xbc98928cca9693442bc52c9d3d45c4b509494b2f6664cb96f78c838a59990589ea6556369d7d 0x5245 : ClosedState 279 (0x800010022008340010002000000800000000000000000, 0x40400040004008ac02a0000800000000000000000000))) (br 156 (k 4 7 0x2da4ea96544ae95f14b2ba57d7d 0x4444 : ClosedState 279 (0x800001022008340010002000000800000000000000000, 0x410040004008ac02a0000800000000000000000000)) (k 5 8 0x19518b2545a4bc95d0c49a75c458cf18af5f54f185545310bcb0a57529 0x4333 : ClosedState 279 (0x800000022008340010002000000800000000000000000, 0x411040004008ac02a0000800000000000000000000)))) (br 122 (k 4 6 0x62457d4b057b16a084e857ad6ac8ac94157539 0x4443 : ClosedState 279 (0x800000022008304010002000000800000000000000000, 0x400040004048ac02a0000800000000000000000000)) (k 5 9 0x6256332a499512dea08624c52be176ac98b4e42ae545391632de0b55b539574ed 0x4323 : ClosedState 279 (0x800000022008300010002000000800000000000000000, 0x40004000404cac02a0000800000000000000000000)))))) (br 171 (br 151 (k 5 9 0x3c90b16a2ec2ed6104e49aada5649d176272859aa2623469a8bd9a35456f 0x5224 : ClosedState 279 (0x80000a2008300010002000000800000000000000000, 0x800000040000008ac02a0000800000000000000000000)) (br 200 (br 102 (k 4 4 0x1292621aa4a4a112926245479 0x4323 : ClosedState 279 (0x100000008000022008300010042000000800000000000000000, 0x8000000c0000008ac02a0000800000000000000000000)) (br 78 (br 69 (k 4 7 0x8a85216f4d4a88fd1592a25351528452c65 0x4443 : ClosedState 279 (0x100000008000022008300010002000040a00000000000000000, 0x8000000c0000008ac02e0000800000000000000000000)) (k 5 8 0xda0ca252508ae2640f25bd350b79592fa9aaa22967e821c29ae097915da1455c3 0x4323 : ClosedState 279 (0x100000008000022008300010002000040800000000000000000, 0x8000000c0000008ac02e0000800200000000000000000))) (k 4 6 0x6a81427ea6a454b1043a6a454a3 0x4334 : ClosedState 279 (0x100000008000022008300010002000000800000000000000000, 0x8000000c0000008ac02e0000840000000000000000000)))) (br 172 (br 138 (k 5 8 0xbe8cd2c2b185f4bb54432eaf85fccb8da2545717930a65cbe82b8992d4614a122c9d 0x5222 : ClosedState 279 (0x18000022048300010002000000800000000000000000, 0x1000008000000c0000008ac02a0000800000000000000000000)) (br 122 (k 4 5 0x2853527469c2da4e8b566539 0x4323 : ClosedState 279 (0x18000022008304010002000000800000000000000000, 0x1000008000000c0040008ac02a0000800000000000000000000)) (k 5 8 0xc68614bf9429c94b169272a69aa16f28415d274a135415d2dc43b322724e9632d535 0x5245 : ClosedState 279 (0x18000022008300010002000000800000000000000000, 0x1000008000000c004000cac02a0000800000000000000000000)))) (br 165 (k 5 8 0x1712c22722e4b0ada1792d4a689487eade26a53415d39292b693ade82da9ca6a33599 0x5225 : ClosedState 279 (0x8200022008300010002000000800000000000000000, 0x1000008100000c0000008ac02a0000800000000000000000000)) (k 4 6 0xa49150b196d5342ba2ba7694931 0x4443 : ClosedState 279 (0x8000022008300010002000000800000000000000000, 0x1000008102000c0000008ac02a0000800000000000000000000)))))) (br 131 (br 183 (k 5 7 0x4c41725e52f2b29a8ae89a8355595749d16a163146c892f3f541 0x4334 : ClosedState 279 (0x8000000022008b00010002000000800000000000000000, 0x808000040000008ac02a0000800000000000000000000)) (br 175 (k 5 7 0x5747ea7616335666a9a1595445aa6a13a0c59ea4eab22d418b2746b4bd39 0x5222 : ClosedState 279 (0x80000022008b00010002000000800000000000000000, 0x8808000040000008ac02a0000800000000000000000000)) (k 5 6 0xae99a2b2cb8a495d11f53461ccba82b18534cd1bf5a432eacaa25756b 0x4333 : ClosedState 279 (0x22008b00010002000000800000000000000000, 0x8888000040000008ac02a0000800000000000000000000)))) (br 99 (br 80 (br 138 (k 5 6 0x15925ea584454b25ea885656b2be9c8bd8bc96961d4d 0x5222 : ClosedState 279 (0x2204830001000a000100800000000000000000, 0x808000040000808ac02a0000800000000000000000000)) (br 154 (k 5 6 0x275514bca6865d6b0b913aafa722c657cb78b7a5e52cfd 0x4444 : ClosedState 279 (0x42200830001000a000100800000000000000000, 0x808000040040808ac02a0000800000000000000000000)) (k 5 8 0x15f5344bd0d0af9393f58525452c53cb1a825a8504a795f5b4504a7939574504a8a1a2be28c24d87534d5 0x4323 : ClosedState 279 (0x2200830001000a000100800000000000000000, 0x808000440040808ac02a0000800000000000000000000)))) (br 92 (k 4 5 0x13914b14b4d4fd07e95f52c22aac9414bcb5 0x4333 : ClosedState 279 (0x2200830001000a100000800000000000000000, 0x808000040000808ac02a0000900000000000000000000)) (br 77 (k 5 8 0x51a6a13522a4449d1322f46508716f4bc4e4a58ac94b4d47909aa5e444264fd58cb5 0x5224 : ClosedState 279 (0x2200830001000a000020800000000000000000, 0x808000040000808ac02a0100900000000000000000000)) (k 5 7 0x17d3f45049c94b21a051adea094b574d50a58a354515 0x4333 : ClosedState 279 (0x2200830001000a000000800000000000000000, 0x808000040000808ac02a0100920000000000000000000))))) (br 91 (br 151 (k 5 6 0x1510a4ad65bc544a69491bcbb151292356544a4abe0fd16d275515bd97 0x5224 : ClosedState 279 (0xa2008300010002080000800000000000000000, 0x808000040000808ac02a8000800000000000000000000)) (br 172 (k 5 8 0xf5062d6b4e5152742768a8f52d4534cd0cd2220b593a8a8f54e597 0x4223 : ClosedState 279 (0x10000022008300010002080000800000000000000000, 0x8080000c0000808ac02a8000800000000000000000000)) (k 5 8 0x9daba2fe15d22abf96961d4d0b496b0b196f61d615045a4afa9a524cd 0x5222 : ClosedState 279 (0x22008300010002080000800000000000000000, 0x8180000c0000808ac02a8000800000000000000000000)))) (k 5 8 0x312a7a822d24554d15d4e42444d4a09fa5ac29a9a946c888894929a6682a2af9761352da455515bd2f 0x4226 : ClosedState 279 (0x22008300010002000000800000000000000000, 0x808000040000808ac02a8080800000000000000000000)))))))
  have closed7 : ClosedState 279 (0x22008300040020000008000000000000000000, 0x40000008a90280080000000000000000000000) :=
    (br 97 (br 143 (br 165 (k 5 8 0x13125257c534afaba53c2daa6a822824a5970a6a5257d57 0x4323 : ClosedState 279 (0x200022808300040022000008000000000000000000, 0x40000008a90280080000000000000000000000)) (k 5 8 0xb195f4a45d541050494aea5356704d52929a2baae5f8a3 0x4333 : ClosedState 279 (0x22808300040022000008000000000000000000, 0x200040000008a90280080000000000000000000000))) (br 133 (br 158 (k 5 7 0x2daaf85f4c098d23d6315f07933ab1b2e16a2e4625410b9494534af8cf99b4a457d891bc29ab195963567 0x5222 : ClosedState 279 (0x402200a300040022000008000000000000000000, 0x40800008a90280080000000000000000000000)) (br 151 (k 5 9 0x8f69cb38b3aa2928302565971b35cd572ee9a85cd575241632dab3b4e65d41 0x4334 : ClosedState 279 (0xa200a300040022000008000000000000000000, 0x4040800008a90280080000000000000000000000)) (k 5 9 0x1665dc2e57904a5952f2dc85b4a697d58caea825dd670c50c49795b4ac8ac86f504bbace53ca3 0x5245 : ClosedState 279 (0x2200a300040022000008000000000000000000, 0x40c0800008a90280080000000000000000000000)))) (br 203 (br 43 (br 158 (k 4 6 0x1e5630cfabe58d9d0baac6868928fd2be52d67 0x4444 : ClosedState 279 (0x800000000004022008300040022000008000000080000000000, 0x40802008a90280080000000000000000000000)) (br 60 (k 4 8 0x7ea824d41255dd7d2da57c504acb4e4a54b 0x5224 : ClosedState 279 (0x800000000000022008300040022000008001000080000000000, 0x4040802008a90280080000000000000000000000)) (k 5 11 0x2ee07d2b20fd2ac86b722925042822a5632b255886959265a70bc99d4d4a486aa4aaf8ba4a54b 0x4323 : ClosedState 279 (0x800000000000022008300040022000008000000080000000000, 0x4040802008a90280080000001000000000000000)))) (br 63 (k 5 9 0x17259c55cbb94f28c58cc795f4f44f4a089a9415b40b3172a89352e6ca9415652f 0x4323 : ClosedState 279 (0x800000000000022008300040022000008008000000000000000, 0x40802008a90280080000000000080000000000)) (br 60 (k 5 8 0x2ce1fa5d426c62ac614169cdd8c515f68d4b2ac57c6287e8c54a4b9 0x5223 : ClosedState 279 (0x800000000000022008300040022000008001000000000000000, 0x40802008a90280080000008000080000000000)) (br 46 (k 5 8 0x26a504a882f52f17221a2e55f0d99363f46295615929ea8858d67504a4b4ea58b38a0ac65653d 0x4323 : ClosedState 279 (0x800000000000022008300040022000008000000400000000000, 0x40802008a90280080000009000080000000000)) (k 5 9 0x23c86967057d4b2a25248d26a314264ac8264af8e2528ab13d2f 0x5234 : ClosedState 279 (0x800000000000022008300040022000008000000000000000000, 0x40802008a90280080000009000480000000000)))))) (br 63 (br 213 (k 4 8 0xa78a7abe17e504a493d29eb18af94f545a7 0x5224 : ClosedState 279 (0x200000000000000022008300040022000008008000000000000000, 0x800000000000040802008a90280080000000000000000000000)) (br 179 (k 5 8 0x1751fa988a897910d2c6dc8b1b1aa69770d3aba5a45b5511a105cb72d397758d4105e8de6353d 0x5234 : ClosedState 279 (0x800000022008300040022000008008000000000000000, 0x200800000000000040802008a90280080000000000000000000000)) (k 5 8 0x1722197e17d10cc691eb184bc8f57da708f26252423c564f153557 0x4335 : ClosedState 279 (0x22008300040022000008008000000000000000, 0x200800000800000040802008a90280080000000000000000000000)))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300040022000008000000000000000000, 0x800000000000040802008a90280080000008000000000000000)))))) (br 94 (br 152 (k 5 7 0xa0858d4129e3f8a89412da1464bd353c42ba5345d4ae95b504fd1790bbb4e55d5d4d529 0x4444 : ClosedState 279 (0x122008300040020400008000000000000000000, 0x40000008a90282080000000000000000000000)) (br 122 (br 120 (k 4 4 0x3f946a085655d1675053d 0x4443 : ClosedState 279 (0x22008305040020400008000000000000000000, 0x140000008a90282080000000000000000000000)) (k 5 10 0x518fe282858a09591350b49fa3149aa9656457c4d9354f45d06f0b91323f8c528d7d 0x4334 : ClosedState 279 (0x22008304040020400008000000000000000000, 0x140000009a90282080000000000000000000000))) (br 92 (br 167 (k 3 3 0xe930628228d0b 0x4443 : ClosedState 279 (0x800022008300040020500008000000000000000000, 0x14000000ca90282080000000000000000000000)) (br 177 (br 85 (k 4 6 0x748c2a08b38315672f22e8af8c53a525 0x4443 : ClosedState 279 (0x200000022008300040020502008000000000000000000, 0x80014000000ca90282080000000000000000000000)) (k 5 10 0x17d282929d24bc054acea085456711e928ba2ea1412f2604b495142c65caf9511fd253a47b 0x4223 : ClosedState 279 (0x200000022008300040020500008000000000000000000, 0x80014000000ca90282082000000000000000000000))) (k 3 4 0x28256c9b1672be1ec7f 0x5224 : ClosedState 279 (0x22008300040020500008000000000000000000, 0x20080014000000ca90282080000000000000000000000)))) (k 2 3 0x3a44789d 0x4226 : ClosedState 279 (0x22008300040020400008000000000000000000, 0x14000000ca90282180000000000000000000000))))) (br 106 (k 5 9 0x2da2a28a82356d1faa088f8ab4d45dcaf53c0bcb32b195d16329ea88ae14f4d42c65a5254f50b1833f4b9 0x4323 : ClosedState 279 (0x22008300040420000008000000000000000000, 0x40000008a90282480000000000000000000000)) (br 124 (br 85 (br 193 (k 4 7 0x34e5dcbaa825e44c5a301f57d3a54f 0x4323 : ClosedState 279 (0x2000000000022008310040020002008000000000000000000, 0x40000008a90682480000000000000000000000)) (k 5 8 0x17759c2a2b385b54169d6305e54b2c653cf50a0ab258ca7972cb817d59c74ac6a085f47953d0b 0x4323 : ClosedState 279 (0x22008310040020002008000000000000000000, 0x2000000000040000008a90682480000000000000000000000))) (k 5 8 0xbea9eaf91e4a42eab1853cf515e18a0ae9a94127a5cafa4a499 0x4223 : ClosedState 279 (0x22008310040020000008000000000000000000, 0x40000008a90682482000000000000000000000))) (br 133 (br 85 (br 167 (k 3 5 0x5046652559c748a3 0x4334 : ClosedState 279 (0x80002200a300040020002008000000000000000000, 0x40000018a90682480000000000000000000000)) (br 172 (k 4 5 0x17958c5b53f2ee12f5049e858d252e567 0x4333 : ClosedState 279 (0x1000002200a300040020002008000000000000000000, 0x800040000018a90682480000000000000000000000)) (k 5 12 0x1751e44f4e91674bd410a0ace5dc0ae96d29a3c97d59d4126a52414165cce91e59d3d58cf5 0x5222 : ClosedState 279 (0x2200a300040020002008000000000000000000, 0x10800040000018a90682480000000000000000000000)))) (k 4 6 0x59d4114f2be478a0858cbaa824c9721632e529 0x4323 : ClosedState 279 (0x2200a300040020000008000000000000000000, 0x40000018a90682482000000000000000000000))) (k 4 7 0xae94129e988af60c5b597 0x4334 : ClosedState 279 (0x22008300040020000008000000000000000000, 0x40002018a90682480000000000000000000000)))))))
  have closed8 : ClosedState 279 (0x22008300100008000000000000000000000000, 0x40000008a902a2000000000000000000000000) :=
    (br 152 (br 94 (br 158 (br 168 (k 0 0 0x0 0x5223 : ClosedState 279 (0x1004122008300100008400000000000000000000000, 0x40000008a902a2000000000000000000000000)) (k 5 11 0x13aa0856cb50126595d73066857558cada825b826c4e9632d43344e8b19522c60b89a175d635d49b5057b 0x4223 : ClosedState 279 (0x4122008300100008400000000000000000000000, 0x1000040000008a902a2000000000000000000000000))) (br 126 (br 160 (k 5 10 0x382b19952d4a6825449ac629e59d4d0b3ac653c8700c25a4b8b6acbac62c6a796f26d75 0x4334 : ClosedState 279 (0x10122008340100008400000000000000000000000, 0x4040000008a902a2000000000000000000000000)) (k 5 8 0x16b5444bc43a9a2d410e2e44d9695d40f624cb910e26d7d09f5354f 0x4334 : ClosedState 279 (0x122008340100008400000000000000000000000, 0x14040000008a902a2000000000000000000000000))) (k 4 6 0x5489c9360c526cb58b2a8253d4d 0x4223 : ClosedState 279 (0x122008300100008400000000000000000000000, 0x4040000048a902a2000000000000000000000000)))) (k 5 7 0x16219a5ba9a0b196ea0858c58ca92ac5b96a9e826d7b09b374c9 0x4443 : ClosedState 279 (0x122008300100008000000000000000000000000, 0x40000008a902a2400000000000000000000000))) (br 102 (br 167 (br 98 (k 3 6 0x8f14649aca27ced 0x4323 : ClosedState 279 (0x80002200830010004c000000000000000000000000, 0x140000008a902a2000000000000000000000000)) (br 126 (k 5 9 0x1ec51a8209b13e24c24c4d88758c27c43b0ea084aa9a5e82e25f59f15213e2a481504ed 0x5224 : ClosedState 279 (0x800022008340100048000000000000000000000000, 0x140000008a902a6000000000000000000000000)) (k 5 7 0x55858d412f411e3d8bb15608f24c5595239e2ee535a726d5f 0x4323 : ClosedState 279 (0x800022008300100048000000000000000000000000, 0x140000048a902a6000000000000000000000000)))) (br 172 (br 91 (k 5 8 0xa6ad64f416a604b48b48b558d3d2ea92892862d7536541 0x5222 : ClosedState 279 (0x10000022008300100048080000000000000000000000, 0x800140000008a902a2000000000000000000000000)) (k 5 10 0x2eaa084e8c929a04ea96ba97a9282d2b19812ea92804eb4a604bd192b1865cbd5d52526d5f 0x5224 : ClosedState 279 (0x10000022008300100048000000000000000000000000, 0x800140000008a902a2080000000000000000000000))) (br 187 (br 160 (br 126 (k 5 7 0xba84a9021632c2ca8b1aca167316e09715d4c9065cb7aea33aad96758cbd 0x5224 : ClosedState 279 (0x80000010022008340100048000000000000000000000000, 0x10800140000008a902a2000000000000000000000000)) (k 5 7 0x1632f5251da092b2e5e8ed16517a2b6928252b1aea76936bd8b4864563494b7 0x4335 : ClosedState 279 (0x80000010022008300100048000000000000000000000000, 0x10800140000048a902a2000000000000000000000000))) (k 4 7 0x59494a4a057d216d4b983d85a879315753b549 0x5234 : ClosedState 279 (0x80000000022008300100048000000000000000000000000, 0x10810140000008a902a2000000000000000000000000))) (br 160 (br 91 (k 5 8 0xba9650bd2ca3553d29a18d2d2cb9910b8adec5a4a152292ad94d2b43f4b581365e8ab4f42f52565cd9 0x5222 : ClosedState 279 (0x10022008300100048080000000000000000000000, 0x80010800140000008a902a2000000000000000000000000)) (br 126 (br 118 (k 4 7 0x5d41662ac5aaea5f59f04d8952ac254b29662a481 0x4443 : ClosedState 279 (0x10022008340500048000000000000000000000000, 0x80010800140000008a902a2080000000000000000000000)) (k 5 9 0x2e2cb96f26c5945a97524c2a432a21cb4936284530b3aea2ca9284d893142ca8c22d4bd 0x4323 : ClosedState 279 (0x10022008340100048000000000000000000000000, 0x80010800140000008e902a2080000000000000000000000))) (k 5 11 0x24a62dd72f4558ed0bab2a27a5e8ab1dad3b2e56c9785ac930c69252d25e8ed65ca9 0x4666 : ClosedState 279 (0x10022008300100048000000000000000000000000, 0x80010800140000048a902a2080000000000000000000000)))) (br 158 (k 5 8 0x568931872e65e8ab5942dcd51651652f42dcd549424c55823d5f3024bc9b1653f42d4c992f2a4ed 0x4333 : ClosedState 279 (0x4022008300100048000000000000000000000000, 0x80010810140000008a902a2000000000000000000000000)) (k 5 8 0xb2a4a0ed595491651aa2ca7682bec88c52ce4995b4954d 0x5234 : ClosedState 279 (0x22008300100048000000000000000000000000, 0x80010814140000008a902a2000000000000000000000000))))))) (br 172 (br 91 (k 4 6 0x5049e84f49d21a04b89d65cd92f525 0x5225 : ClosedState 279 (0x10000022008300100008080000000000000000000000, 0x140000008a902e2000000000000000000000000)) (k 5 9 0x2962c6a0a1a185097aa25a53d504a797504b97354457ca8a723264bcd9494bd 0x4323 : ClosedState 279 (0x10000022008300100008000000000000000000000000, 0x140000008a902e2080000000000000000000000))) (br 167 (k 4 4 0x5ea4a2e2625510ed0ed5446542f5252a541 0x4443 : ClosedState 279 (0x800022008300100008000000000000000000000000, 0x10000140000008a902e2000000000000000000000000)) (br 158 (k 5 9 0x2e25b836269c364b75d4a8a821510d92a2a092f26c32ea09812a5252f435a5c4be941544ba8978b13f4ed 0x4335 : ClosedState 279 (0x4022008300100008000000000000000000000000, 0x10800140000008a902e2000000000000000000000000)) (br 160 (k 5 7 0x544bd1da04d9b25e96e1512f476952928a885e9952a50d 0x4443 : ClosedState 279 (0x10022008300100008000000000000000000000000, 0x10804140000008a902e2000000000000000000000000)) (k 4 8 0x49b12d699232a5e8649da9281265e9514954b 0x4323 : ClosedState 279 (0x22008300100008000000000000000000000000, 0x10814140000008a902e2000000000000000000000000))))))))
  have closed9 : ClosedState 279 (0x22008300010028000000000000000000000000, 0x40000008a80280000000000000000000000000) :=
    (br 154 (br 151 (k 5 8 0xa685e4c55456315e5385bc5bc37563545870a895e5bcb1ad609d2dec694d21abc9322a236541 0x4323 : ClosedState 279 (0x4a2008300010028000000000000000000000000, 0x40000008a80280000000000000000000000000)) (br 165 (k 4 7 0x14f1ec2ee65d792ba53ca30a095d15cb9 0x5224 : ClosedState 279 (0x200422008300010028000000000000000000000000, 0xc0000008a80280000000000000000000000000)) (br 172 (k 5 11 0x1510aeaee6e941060cb7b3a5e450aba16f29e3baa24e4d50a79aa272a09462ba4e4b1 0x5222 : ClosedState 279 (0x10000422008300010028000000000000000000000000, 0x2000c0000008a80280000000000000000000000000)) (br 193 (k 5 6 0xd52ee2f2332bbabaa785756315d5040b958cfd1792c22e55d53cb1 0x5234 : ClosedState 279 (0x2000000000422008300010028000000000000000000000000, 0x102000c0000008a80280000000000000000000000000)) (k 5 7 0x6acfd53c1872e4b7a9eae85acae99753cbb85ad4f5bca3 0x4443 : ClosedState 279 (0x422008300010028000000000000000000000000, 0x20000102000c0000008a80280000000000000000000000000)))))) (br 138 (br 156 (k 4 7 0xa58538688a728c5895e2b65b4ac93a3125cd51 0x5222 : ClosedState 279 (0x1022048300010028000000000000000000000000, 0x440000008a80280000000000000000000000000)) (k 5 8 0x18909d2bc53c1775f49929e5755952c2f2a58b394f0a73342baa796257853d6961c61c59d2f5454d 0x5223 : ClosedState 279 (0x22048300010028000000000000000000000000, 0x1440000008a80280000000000000000000000000))) (br 134 (br 160 (br 82 (k 5 8 0x2144eac6544152b187913a312a88da06f3f44bcc48a35a4a895e18953499 0x4335 : ClosedState 279 (0x1002200c300010028000400000000000000000000, 0x440040008a80280000000000000000000000000)) (br 106 (k 5 10 0x11e588a329633431250ad22444c82158954423c2de418af2842eeb49592442c6564792655d 0x4323 : ClosedState 279 (0x1002200c300010428000000000000000000000000, 0x440040008a80280000400000000000000000000)) (k 3 4 0x2a24e85355d21585 0x4223 : ClosedState 279 (0x1002200c300010028000000000000000000000000, 0x440040008a80680000400000000000000000000)))) (br 166 (k 5 7 0xb185a5672960d94bc58ac653856410a6aac6a893216729c6285782c44cb06b18a33555d 0x5222 : ClosedState 279 (0x40002200c300010028000000000000000000000000, 0x10440040008a80280000000000000000000000000)) (k 3 4 0x2baa884bd794c54b 0x4443 : ClosedState 279 (0x2200c300010028000000000000000000000000, 0x410440040008a80280000000000000000000000000)))) (br 126 (br 194 (br 167 (k 5 8 0x379620af1e47b05a4793122b97707914d2c46f29531 0x4333 : ClosedState 279 (0x4000000800022008340010028000000000000000000000000, 0x440044008a80280000000000000000000000000)) (k 4 6 0x4e4a58508b1962428b3815e2bacea68b19a752ca7 0x5234 : ClosedState 279 (0x4000000000022008340010028000000000000000000000000, 0x800440044008a80280000000000000000000000000))) (br 106 (br 160 (k 5 6 0x1632f42741bcb191ebe85789d1126256d0a315e23c5b4655632855d 0x5222 : ClosedState 279 (0x10022008340010428000000000000000000000000, 0x4000000000440044008a80280000000000000000000000000)) (k 5 8 0x1892faa792929a05289d57d6705087d28d7716252d39 0x5234 : ClosedState 279 (0x22008340010428000000000000000000000000, 0x4000000010440044008a80280000000000000000000000000))) (br 82 (br 166 (k 5 7 0x538a79462ce2c458cb4ad610715eb3a822d2a7b6a15e57c504a794633595 0x4323 : ClosedState 279 (0x400022008340010028000400000000000000000000, 0x4000000000440044008a80680000000000000000000000000)) (k 5 7 0x7b162a794b09893a23d410a70ad9463354129e52d6d 0x4334 : ClosedState 279 (0x22008340010028000400000000000000000000, 0x4000000400440044008a80680000000000000000000000000))) (k 5 7 0x1514c49c8bb858ca15049caba169282548b193a0ae2f4559463354d 0x4335 : ClosedState 279 (0x22008340010028000000000000000000000000, 0x4000000000440044008a80680000400000000000000000000))))) (br 166 (br 106 (k 5 8 0x58c57aba2ce15eb596d30e9c94f01e49d30e9c9510ae8d960cadac653d41 0x4323 : ClosedState 279 (0x400022008300010428000000000000000000000000, 0x440044048a80280000000000000000000000000)) (br 98 (k 5 8 0x15d14b26c0ae5395e05717326ca75b4292264b4b0e5ac2ce94abab194f 0x4323 : ClosedState 279 (0x40002200830001002c000000000000000000000000, 0x440044048a80680000000000000000000000000)) (k 5 7 0x151654132c383dad62ce57cb5a7252858cb48aea82ca858cb48b196915ca718d17d5a541294cd 0x5224 : ClosedState 279 (0x400022008300010028000000000000000000000000, 0x440044048a80684000000000000000000000000)))) (br 106 (br 156 (k 5 6 0x60d8728c0ee28d83079146b3aee15f284274274bb59d59 0x4443 : ClosedState 279 (0x1022008300010428000000000000000000000000, 0x400440044048a80280000000000000000000000000)) (k 5 8 0x16303e96d11eb1ade1622ac51961142bb82ac5715e56c5d82ed8316b56d7759d41 0x5245 : ClosedState 279 (0x22008300010428000000000000000000000000, 0x401440044048a80280000000000000000000000000))) (k 2 2 0x6144e4c5 0x5222 : ClosedState 279 (0x22008300010028000000000000000000000000, 0x400440044048a80680000000000000000000000000))))))))
  have closed10 : ClosedState 279 (0x22008300040020080000000000000000000000, 0x40000008a90280000000000000000000000000) :=
    (br 177 (br 102 (br 63 (k 5 6 0x292292ae82b59734ea089493d0ad31aa08d3a9a92834e29a520914a4511415bcc3 0x4323 : ClosedState 279 (0x200000022008300040060080000008000000000000000, 0x40000008a90280000000000000000000000000)) (br 87 (k 3 4 0x470ae2ac56c8f 0x4444 : ClosedState 279 (0x200000022008300040060088000000000000000000000, 0x40000008a90280000000008000000000000000)) (k 5 9 0x262344ab0bc4c45705720c47c8f0a5052a52eb93612227430c8f04284a49d1e47b131186344a526c4f 0x5234 : ClosedState 279 (0x200000022008300040060080000000000000000000000, 0x40000008a90280008000008000000000000000)))) (br 95 (k 5 7 0x2f422d291560bd4a42f56f26c0aea094a0611163f8770831362b9721755bc11eb78ae1fcc3 0x5223 : ClosedState 279 (0x200000022008300040020880000000000000000000000, 0x40000008a902c0000000000000000000000000)) (br 116 (k 4 6 0x2de52ad60bab226256f50417d56d411414f4b9 0x4323 : ClosedState 279 (0x200000022008300140020080000000000000000000000, 0x40000008a902c0800000000000000000000000)) (br 151 (br 204 (k 5 8 0x275912daa885bcc1b8e61c5658d0afade60cc3a6a9e871d6f30e5dd41 0x4443 : ClosedState 279 (0x10000002000000a2008300040020080000000000000000000000, 0x40000008b902c0800000000000000000000000)) (br 190 (k 5 7 0x29a5645653d2821413129a97218a23caf025c3b42c15157dc75bcc3 0x5224 : ClosedState 279 (0x4002000000a2008300040020080000000000000000000000, 0x1000000000000040000008b902c0800000000000000000000000)) (k 5 7 0x14160c2b97230c05cb06e3860dc7396c3aa218d71c71d6d5056f 0x4333 : ClosedState 279 (0x2000000a2008300040020080000000000000000000000, 0x1000400000000040000008b902c0800000000000000000000000)))) (br 158 (br 60 (k 5 8 0x15cab2be2ba5049a8530ee5985d44db2e61c5bd9d16661931 0x4333 : ClosedState 279 (0x200004022008300040020080000001000000000000000, 0xc0000008b902c0800000000000000000000000)) (k 5 9 0x8f13a11e274b798617f037214b91865985456f4c42fa478b30bab2e61c2759d166618a11294c44f 0x5223 : ClosedState 279 (0x200004022008300040020080000000000000000000000, 0xc0000008b902c0800000001000000000000000))) (k 4 6 0x17d19729233a5bca6a6a61931 0x4443 : ClosedState 279 (0x200000022008300040020080000000000000000000000, 0x40c0000008b902c0800000000000000000000000))))))) (br 187 (br 160 (k 5 10 0xb93356d0ab5245d4ae84d4d2989644bc8c49d33063266adc732eb6ade4fd590749595bd5b 0x5234 : ClosedState 279 (0x80000010022008300040020080000000000000000000000, 0x200000040000008a90280000000000000000000000000)) (k 5 9 0x1a70948c34c4bf0d196b5bd2f1591970aeafe344cb925335294fc13abe8ba8ae99a10b575594a549 0x5223 : ClosedState 279 (0x80000000022008300040020080000000000000000000000, 0x200010040000008a90280000000000000000000000000))) (br 97 (br 172 (br 183 (k 5 8 0x32ed3aea2654106f4f42822345a8528b557c7508f0fe4c8b993d4a535 0x4323 : ClosedState 279 (0x8010000022008300040022080000000000000000000000, 0x80200000040000008a90280000000000000000000000000)) (br 171 (k 5 8 0x9a97902e48f66cb98948b9132bf89ab2e3f8a69352922642e6a69494a50b 0x4444 : ClosedState 279 (0x18000022008300040022080000000000000000000000, 0x88200000040000008a90280000000000000000000000000)) (k 4 8 0xd39971326245c8feaf85d4a8b2e42d6b 0x4323 : ClosedState 279 (0x10000022008300040022080000000000000000000000, 0x88208000040000008a90280000000000000000000000000)))) (br 152 (k 4 7 0x1914a557045ad63351f055d2f4d4a093d1574a56f 0x4223 : ClosedState 279 (0x122008300040022080000000000000000000000, 0x80210000040000008a90280000000000000000000000000)) (k 5 8 0x53414d5f5572de5052f27a2de17e4bd51292292ab85bca4a5eaf85e557066aae61c8f1693542fd0d5356d 0x4323 : ClosedState 279 (0x22008300040022080000000000000000000000, 0x80210000140000008a90280000000000000000000000000)))) (br 87 (k 5 9 0x2be5acb9ab2ce90d2622820b5afaa494d282b48a688d282292c3aba4fccd 0x4323 : ClosedState 279 (0x22008300040020088000000000000000000000, 0x80200000040000008a90282000000000000000000000000)) (br 152 (k 4 6 0x12912956c1a7505592ae5456f 0x4323 : ClosedState 279 (0x122008300040020080000000000000000000000, 0x80200000040000008a90282008000000000000000000000)) (br 122 (k 3 6 0x13c4f4a08f9292534cd 0x4323 : ClosedState 279 (0x22008304040020080000000000000000000000, 0x80200000140000008a90282008000000000000000000000)) (k 5 8 0x2824f4a48f929a1a25342de9ea4a2dea081ec7c9795bc5e55b17f2ae2650b2e559 0x4444 : ClosedState 279 (0x22008300040020080000000000000000000000, 0x8020000014000000ca90282008000000000000000000000))))))))
  have closed11 : ClosedState 279 (0x22008301001002000000000000000000000000, 0x40000008ed42a0000000000000000000000000) :=
    (br 106 (br 89 (k 5 8 0x13b5bcac89d95941c49829aabab22424ec9e95924c97015f5347927a4cab20710993f49358cc7 0x4443 : ClosedState 279 (0x22008301001402020000000000000000000000, 0x40000008ed42a0000000000000000000000000)) (br 80 (br 99 (k 4 5 0xb194f5342b2b1a7a07956535 0x4443 : ClosedState 279 (0x2200830100140a000100000000000000000000, 0x40000008ed42a0020000000000000000000000)) (br 79 (k 5 10 0x9aa9e4e4a887e8cd55c9eb2e5bc4d44853b2b23582f65d55f4f507 0x4333 : ClosedState 279 (0x22008301001402000180000000000000000000, 0x40000008ed42a8020000000000000000000000)) (k 5 8 0x9d9024d45349095d2a24d426a4c93b4f44f057579484a88aca7a4d479 0x4334 : ClosedState 279 (0x22008301001402000100000000000000000000, 0x40000008ed42a8020080000000000000000000)))) (k 1 1 0x107 0x4223 : ClosedState 279 (0x22008301001402000000000000000000000000, 0x40000008ed42a0020100000000000000000000)))) (br 131 (br 83 (br 166 (k 5 8 0x1590334baaf6989595ac2ea669592a2ab827a7e89eaf67a84d8a519a9283892131563 0x4444 : ClosedState 279 (0x400022008b01001002000800000000000000000000, 0x40000008ed46a0000000000000000000000000)) (k 3 6 0x19527a7a8a0a4a4c8bd 0x4443 : ClosedState 279 (0x22008b01001002000800000000000000000000, 0x400040000008ed46a0000000000000000000000000))) (br 75 (br 93 (k 4 7 0x56459c9d9592be45862aa21ea31479 0x5234 : ClosedState 279 (0x22008b01001002200008000000000000000000, 0x40000008ed46a0000800000000000000000000)) (k 5 7 0x528af9ea2c61e52515f4f44f4fd24c26c504aca7a3145d49e9fa49597 0x5224 : ClosedState 279 (0x22008b01001002000008000000000000000000, 0x40000008ed46a0200800000000000000000000))) (br 79 (k 5 9 0xf24d932ae9411fa0a52ea6685ccbca62628979eaa692505ecba9713d45a8bd57d3d 0x4444 : ClosedState 279 (0x22008b01001002000080000000000000000000, 0x40000008ed46a0000808000000000000000000)) (k 4 6 0xa68a094d1e49e9fa14d26ccd 0x4334 : ClosedState 279 (0x22008b01001002000000000000000000000000, 0x40000008ed46a0000888000000000000000000))))) (br 126 (br 99 (br 177 (k 5 7 0x4f5350538f24c8668668a69874bca724c14a14a19c7969c1eca682954129a3382954126a534794bc9b 0x4223 : ClosedState 279 (0x20000002200834100100a000000000000000000000000, 0x40000808ed46a0000000000000000000000000)) (k 4 5 0xa68f229a66a9e0a5534574b796b4d531 0x3223 : ClosedState 279 (0x2200834100100a000000000000000000000000, 0x200000040000808ed46a0000000000000000000000000))) (br 83 (br 166 (br 167 (k 1 1 0xcd 0x4334 : ClosedState 279 (0xc00022008341001002000800000000000000000000, 0x40000808ed46a8000000000000000000000000)) (br 152 (k 5 7 0x1521524681a49d17a27a46a6a3140d24bc3c8a62c65acb38ce264a5 0x4444 : ClosedState 279 (0x400122008341001002000800000000000000000000, 0x800040000808ed46a8000000000000000000000000)) (k 5 7 0x59cb58cec397565459c5ccc8a5e33461c5c5674f563 0x5222 : ClosedState 279 (0x400022008341001002000800000000000000000000, 0x800140000808ed46a8000000000000000000000000)))) (br 94 (k 2 3 0x2629a8cd 0x4323 : ClosedState 279 (0x22008341001002400800000000000000000000, 0x400040000808ed46a8000000000000000000000000)) (br 76 (k 5 9 0x17127a0b195d4f4b3b2a23452a8218731e5fd631712ae58d4b0504a893d0f2c3ac62a25d5314bd35 0x4334 : ClosedState 279 (0x22008341001002000810000000000000000000, 0x400040000808ed46a8400000000000000000000000)) (k 4 6 0x9794b4d403523448ac60a511ab19311ed41 0x4226 : ClosedState 279 (0x22008341001002000800000000000000000000, 0x400040000808ed46a8400010000000000000000000))))) (k 5 8 0x4c5750b8a6a26a2f5314bc66aae29a50459d3d05453529a508b905353155c9b4bc97 0x5234 : ClosedState 279 (0x22008341001002000000000000000000000000, 0x40000808ed46a8000800000000000000000000)))) (br 76 (br 146 (k 5 9 0x1412a205494e31c4dac6a6a5e0a76ac13a9aafea584d49d1413d53d 0x4443 : ClosedState 279 (0x26008301001002000010000000000000000000, 0x40000848ed46a0000000000000000000000000)) (br 156 (k 4 6 0x2d53d1571751664d49715929a5742753529cf5 0x4223 : ClosedState 279 (0x1022008301001002000010000000000000000000, 0x44000848ed46a0000000000000000000000000)) (br 122 (k 5 7 0x18d2853555c0e25092e0a6af69e8ac8c08da1975658d29a18158d3d4d4a7 0x4444 : ClosedState 279 (0x22008305001002000010000000000000000000, 0x1044000848ed46a0000000000000000000000000)) (k 4 7 0x5a83585bcb5963434a70b528535 0x5223 : ClosedState 279 (0x22008301001002000010000000000000000000, 0x104400084ced46a0000000000000000000000000))))) (k 5 8 0x12f0bfac61a758d2f27a33429e4e8a519a5594e09b334c7 0x4335 : ClosedState 279 (0x22008301001002000000000000000000000000, 0x40000848ed46a0000010000000000000000000))))))
  have closed12 : ClosedState 279 (0x22008300404002000000000000000000000000, 0x40000008ad03a0000000000000000000000000) :=
    (br 156 (br 157 (k 4 7 0x4d4a895f16662c17f4d4b6921274a702cd6d274bf 0x4226 : ClosedState 279 (0x3022008300404002000000000000000000000000, 0x40000008ad03a0000000000000000000000000)) (br 182 (br 175 (k 5 7 0x469ab27a41c9f05a9e215a4e90e1262cc8f82cc714f4c7 0x4333 : ClosedState 279 (0x4080001022008300404002000000000000000000000000, 0x2040000008ad03a0000000000000000000000000)) (br 166 (k 4 7 0xb996b2ce638c513518a788d5 0x4333 : ClosedState 279 (0x4000401022008300404002000000000000000000000000, 0x80002040000008ad03a0000000000000000000000000)) (k 5 9 0xb59672ae1672d4f10b50348f93124e8d518e3ab4e2a2296146ab9513c4bd 0x4223 : ClosedState 279 (0x4000001022008300404002000000000000000000000000, 0x80402040000008ad03a0000000000000000000000000)))) (k 2 3 0xc157cd5 0x3223 : ClosedState 279 (0x1022008300404002000000000000000000000000, 0x4000002040000008ad03a0000000000000000000000000)))) (br 164 (br 120 (k 5 9 0x5d44f426ac38abaea51a9a4bc8385c49d830e5dc875d49eada27a52c5c4cb9775d5814d4c1 0x4223 : ClosedState 279 (0x100022008301404002000000000000000000000000, 0x1040000008ad03a0000000000000000000000000)) (br 99 (k 4 7 0x65d6b2be58c2cc9b05c4c094d5d4c107d54535 0x4443 : ClosedState 279 (0x10002200830040400a000000000000000000000000, 0x1040000009ad03a0000000000000000000000000)) (br 78 (br 197 (k 5 7 0x4446082a2caa22051b2ab6a5e538888a88a895d2ea8591f5ac87 0x5224 : ClosedState 279 (0x20000000100022008300404002000040000000000000000000, 0x1040000009ad03a8000000000000000000000000)) (k 4 6 0x1351f4bab3a2cc654ba83c83e96d28d210f53057d 0x4335 : ClosedState 279 (0x100022008300404002000040000000000000000000, 0x20000000001040000009ad03a8000000000000000000000000))) (k 3 5 0x2da2ea4094618a5a8c1 0x4444 : ClosedState 279 (0x100022008300404002000000000000000000000000, 0x1040000009ad03a8000040000000000000000000))))) (br 100 (br 144 (k 4 7 0x2961829dac22eaa8831459d6118e518c10a33554d 0x4223 : ClosedState 279 (0x23008300404012000000000000000000000000, 0x101040000008ad03a0000000000000000000000000)) (k 5 8 0x585350d515a28d5117514e15f55ca68bb89d21c5d44e94e16d5d410eba94b604c74d4c1 0x4323 : ClosedState 279 (0x22008300404012000000000000000000000000, 0x101041000008ad03a0000000000000000000000000))) (br 124 (k 4 7 0x35432a584c0aea9a93d0d50d52445b441d3527551 0x3223 : ClosedState 279 (0x22008310404002000000000000000000000000, 0x101040000008ad03b0000000000000000000000000)) (br 68 (br 204 (k 5 7 0x2be182b8aae05193e14663982a7a6a10e5c42da58d0757d3d 0x4223 : ClosedState 279 (0x1000000000000022008300404002000000100000000000000000, 0x101040000018ad03b0000000000000000000000000)) (k 5 8 0x51aae078aae60ae252d350af8c0abab6a7a14a21a14b4d4f16054d 0x5245 : ClosedState 279 (0x22008300404002000000100000000000000000, 0x1000000000101040000018ad03b0000000000000000000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300404002000000000000000000000000, 0x101040000018ad03b0000000100000000000000000)))))))
  have closed13 : ClosedState 279 (0x8000000022008304000200000000000000000000000000, 0x40000008a90480000000000000000000000000) :=
    (br 158 (br 131 (br 124 (k 5 10 0x8704e90ece9892ea1b12ea624c11753348f57cc30d929c36417ad897539541 0x4334 : ClosedState 279 (0x8000004022008b14000200000000000000000000000000, 0x40000008a90480000000000000000000000000)) (br 97 (br 172 (k 4 5 0x19a2ba3645e93a1364d4c1 0x5222 : ClosedState 279 (0x8010004022008b04000202000000000000000000000000, 0x40000018a90480000000000000000000000000)) (k 5 9 0xba8bd05a4c5b625d42d247b3ab898957c3125a8d90a11729a84c84c9b22ce5ca822f55d 0x4323 : ClosedState 279 (0x8000004022008b04000202000000000000000000000000, 0x10000040000018a90480000000000000000000000000))) (k 4 6 0x5a4575591692342ba4c9693625d541 0x4223 : ClosedState 279 (0x8000004022008b04000200000000000000000000000000, 0x40000018a90482000000000000000000000000)))) (k 5 10 0xc39413e45c42ba5058b2c65b9670c6ace2cebf84795f2dcc31da928b382648f1725b861d355fcfd 0x5223 : ClosedState 279 (0x8000004022008304000200000000000000000000000000, 0x40000808a90480000000000000000000000000))) (br 154 (k 5 8 0x15705e986838cb16e17a39658d8d3042ae5ac4796e32c2f44ca0e72832c9294e2dcd9 0x4223 : ClosedState 279 (0x8000000422008304000200000000000000000000000000, 0x4040000008a90480000000000000000000000000)) (br 160 (br 131 (k 5 7 0x664ab17a17ab18648bd21c2c64786190eb3814e648b736436430d5d27559 0x5223 : ClosedState 279 (0x8000010022008b04000200000000000000000000000000, 0x4440000008a90480000000000000000000000000)) (br 126 (br 102 (k 4 5 0x2f4558b75a42cc5b85b95659cc9 0x4333 : ClosedState 279 (0x8000010022008344000240000000000000000000000000, 0x4440000808a90480000000000000000000000000)) (k 5 7 0xb71862f42ee69cc917a192a790e1950bd132d391e32c30c21cbd6e567 0x4323 : ClosedState 279 (0x8000010022008344000200000000000000000000000000, 0x4440000808a904c0000000000000000000000000))) (k 5 7 0x1675d429c16e5eaea6685e85bac614e5a45b99a17d2dd59030c5e9ca3348f59d25 0x5223 : ClosedState 279 (0x8000010022008304000200000000000000000000000000, 0x4440000848a90480000000000000000000000000)))) (k 5 10 0x1f22f456408719a65cb7565571fa17a2fa1652fa4797a324c11692fa7e8ac84f8a7334cb53d31 0x5224 : ClosedState 279 (0x8000000022008304000200000000000000000000000000, 0x14440000008a90480000000000000000000000000)))))
  exact ⟨closed0, closed1, closed2, closed3, closed4, closed5, closed6, closed7, closed8, closed9, closed10, closed11, closed12, closed13⟩

private theorem cube0 : ClosedState 279 (0x22008301000020000000000000000000000000, 0x40000008bd0280000000000000000000000000) := replay.1
private theorem cube1 : ClosedState 279 (0x22008300010008000000000000000000000000, 0x201000040000008a802a2000000000000000000000000) := replay.2.1
private theorem cube2 : ClosedState 279 (0x22008300010200000000000000000000000000, 0x10000040000008b80080000000000000000000000000) := replay.2.2.1
private theorem cube3 : ClosedState 279 (0x22008304000200000000000000000000000000, 0x8000000040000008a90480000000000000000000000000) := replay.2.2.2.1
private theorem cube4 : ClosedState 279 (0x22008300000002000000000000000000000000, 0x40000009ed42a0000000000000000000000000) := replay.2.2.2.2.1
private theorem cube5 : ClosedState 279 (0x22008300010002000800000000000000000000, 0x40000008ac02a0000000000000000000000000) := replay.2.2.2.2.2.1
private theorem cube6 : ClosedState 279 (0x22008300010002000000800000000000000000, 0x40000008ac02a0000800000000000000000000) := replay.2.2.2.2.2.2.1
private theorem cube7 : ClosedState 279 (0x22008300040020000008000000000000000000, 0x40000008a90280080000000000000000000000) := replay.2.2.2.2.2.2.2.1
private theorem cube8 : ClosedState 279 (0x22008300100008000000000000000000000000, 0x40000008a902a2000000000000000000000000) := replay.2.2.2.2.2.2.2.2.1
private theorem cube9 : ClosedState 279 (0x22008300010028000000000000000000000000, 0x40000008a80280000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.1
private theorem cube10 : ClosedState 279 (0x22008300040020080000000000000000000000, 0x40000008a90280000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.1
private theorem cube11 : ClosedState 279 (0x22008301001002000000000000000000000000, 0x40000008ed42a0000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube12 : ClosedState 279 (0x22008300404002000000000000000000000000, 0x40000008ad03a0000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube13 : ClosedState 279 (0x8000000022008304000200000000000000000000000000, 0x40000008a90480000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.2
end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c hl hr h0 e145 e123 e103 e115 e119 e135 e117 hc hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    change c 128 ≠ c 150 at h
    cases e : c 150 <;> simp_all
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    apply cube0 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008301000020000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 120] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e120
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008bd0280000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112, 114, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e114
      · exact e116
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e168 : c 168 = false := hq (168, false) (by decide)
    have e177 : c 177 = false := hq (177, false) (by decide)
    apply cube1 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010008000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 99, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e99
      · exact e112
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x201000040000008a802a2000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 168, 177] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e168
      · exact e177
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e172 : c 172 = false := hq (172, false) (by decide)
    apply cube2 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e112
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x10000040000008b80080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 116, 172] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e116
      · exact e172
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e183 : c 183 = false := hq (183, false) (by decide)
    apply cube3 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008304000200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 122] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e122
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x8000000040000008a90480000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 106, 183] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e106
      · exact e183
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    have e110 : c 110 = false := hq (110, false) (by decide)
    apply cube4 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300000002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000009ed42a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 118, 120, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      · exact e110
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e83 : c 83 = true := hq (83, true) (by decide)
    apply cube5 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010002000800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 112, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e112
      · exact e83
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ac02a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e114
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e83 : c 83 = false := hq (83, false) (by decide)
    have e71 : c 71 = true := hq (71, true) (by decide)
    apply cube6 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010002000000800000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 112, 71] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e112
      · exact e71
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ac02a0000800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e83
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e75 : c 75 = true := hq (75, true) (by decide)
    apply cube7 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040020000008000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 114, 75] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e114
      · exact e75
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a90280080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e112
      · exact e91
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    apply cube8 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300100008000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 99, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e99
      · exact e116
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a902a2000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e112
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    apply cube9 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010028000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 112, 99] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e112
      · exact e99
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a80280000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    apply cube10 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040020080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 114, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e114
      · exact e91
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a90280000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e105
      · exact e112
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e110 : c 110 = false := hq (110, false) (by decide)
    have e108 : c 108 = true := hq (108, true) (by decide)
    apply cube11 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008301001002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 120, 108] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e120
      · exact e108
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ed42a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 118, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e110
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = true := hq (118, true) (by decide)
    have e104 : c 104 = false := hq (104, false) (by decide)
    have e110 : c 110 = true := hq (110, true) (by decide)
    apply cube12 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300404002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 118, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e110
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ad03a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 104] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e114
      · exact e112
      · exact e104
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e106 : c 106 = false := hq (106, false) (by decide)
    have e183 : c 183 = true := hq (183, true) (by decide)
    apply cube13 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x8000000022008304000200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 122, 183] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e105
      · exact e122
      · exact e183
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a90480000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112, 106] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e106
