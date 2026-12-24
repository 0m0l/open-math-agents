import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib


-- Credit: @bigdegenenergy

/- The branch certificates adapt Michael Siebert's Green14.W_3_15 checker.
   The checker drops a packed lane once red and blue propagation force the same cell. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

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
private theorem replay : ClosedState 279 (0x22008300010002000000000000000000000000, 0x40000008ac02a0000800800000000000000000) ∧
    ClosedState 279 (0x22008300040002000000000000000000000000, 0x40000008a802a0080008080000000000000000) ∧
    ClosedState 279 (0x22008300040002080000000000000000000000, 0x40000008a802a0000000000000000000000000) ∧
    ClosedState 279 (0x22008301000002000000000000000000000000, 0x40000008ed52a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300010020000000000000000000000000, 0x40000008a80288080800000000000000000000) ∧
    ClosedState 279 (0x22008300000008000000000000000000000000, 0x40000008b902a2000000000000000000000000) ∧
    ClosedState 279 (0x22008301004002000000000000000000000000, 0x40000008ed02a0000000000000000000000000) ∧
    ClosedState 279 (0x22008300040002000008000000000000000000, 0x40000008a802a0080000080000000000000000) ∧
    ClosedState 279 (0x22008300000020000000000000000000000000, 0x40000009bd0280000000000000000000000000) ∧
    ClosedState 279 (0x22008300100020000000000000000000000000, 0x40000008ad0280000000000000000000000000) ∧
    ClosedState 279 (0x22008300010020000800000000000000000000, 0x40000008a80288080000000000000000000000) ∧
    ClosedState 279 (0x22008304000600000000000000000000000000, 0x40000008a90080000000000000000000000000) ∧
    ClosedState 279 (0x22008300010020080000000000000000000000, 0x40000008a80288000000000000000000000000) ∧
    ClosedState 279 (0x22008300110200000000000000000000000000, 0x40000008a80080000000000000000000000000) := by
  have closed0 : ClosedState 279 (0x22008300010002000000000000000000000000, 0x40000008ac02a0000800800000000000000000) :=
    (br 99 (br 131 (br 154 (k 5 6 0x1421512c251b220b9136a8a5e2de0b79466eaa24e559 0x4333 : ClosedState 279 (0x422008b0001000a000000000000000000000000, 0x40000008ac02a0000800800000000000000000)) (br 166 (k 4 6 0x2c650857cb3926181272ca96947c95 0x3223 : ClosedState 279 (0x400022008b0001000a000000000000000000000000, 0x440000008ac02a0000800800000000000000000)) (k 5 9 0x6142544da820b92d4a88d55b41631aa5ad41272b386eab209516a355415bd5d 0x5234 : ClosedState 279 (0x22008b0001000a000000000000000000000000, 0x400440000008ac02a0000800800000000000000000)))) (br 47 (br 181 (br 81 (k 4 7 0x5bccb93907d35465d152ec2ee4e4951393550b 0x4323 : ClosedState 279 (0x200000002200830001000a000200000000800000000000, 0x40000808ac02a0000800800000000000000000)) (k 5 7 0xa68dd1974445344a9aa29a282534fd14d354cd10b095222a888f8bb1972545c8874e567 0x4323 : ClosedState 279 (0x200000002200830001000a000000000000800000000000, 0x40000808ac02a0000a00800000000000000000))) (br 221 (k 5 8 0x444b094d11f52c444296574a89fa988275972a2564aea7253567 0x4223 : ClosedState 279 (0x2000000000000000002200830001000a000000000000800000000000, 0x2000000040000808ac02a0000800800000000000000000)) (k 5 8 0x4a88594d3556729e15129e62ca59fa11552d115bc57c2e44c89559c2ce5cd5128dcf 0x4444 : ClosedState 279 (0x2200830001000a000000000000800000000000, 0x20000000002000000040000808ac02a0000800800000000000000000)))) (br 77 (br 151 (k 4 9 0xc294d04308aa965049a98b19c1ec475bc5ccbb 0x4444 : ClosedState 279 (0xa200830001000a000020000000000000000000, 0x40000808ac02a0000800800000800000000000)) (br 165 (k 5 9 0x3f45a4b6a722bb2e13a05193a16f28c88aa24ab4a1fa5358509d2725343167e94d18b44551455a7 0x5222 : ClosedState 279 (0x20002200830001000a000020000000000000000000, 0xc0000808ac02a0000800800000800000000000)) (k 5 8 0x1355bc0b5504fd29229e888b4915146a699a0afa9a2d4b71151ba9c88a94d44559 0x4323 : ClosedState 279 (0x2200830001000a000020000000000000000000, 0x2000c0000808ac02a0000800800000800000000000)))) (k 5 9 0xfd27222a6887e88a96e4a8272544b19266a8871fa2dca1 0x5224 : ClosedState 279 (0x2200830001000a000000000000000000000000, 0x40000808ac02a0000820800000800000000000))))) (br 87 (br 131 (br 143 (k 5 9 0x955347aad22a20c3afaa6a72b380d534a6549518a94a9a54563 0x5222 : ClosedState 279 (0x22808b00010002008000000000000000000000, 0x40000008ac02a8000800800000000000000000)) (k 5 8 0x2ee5ac29ab48bbaba5443166e8f5151355595ec29ab495114d5cc25e3354d2a2b1b5608759c93 0x4223 : ClosedState 279 (0x22008b00010002008000000000000000000000, 0x40800008ac02a8000800800000000000000000))) (br 91 (k 3 4 0x12aa689d0b4a9a504cd 0x4335 : ClosedState 279 (0x22008300010002088000000000000000000000, 0x40000808ac02a8000800800000000000000000)) (br 179 (k 5 8 0x568951262ec6ecb585352f74c2fe2b9763589c8534a89427e89c94d21c29a9c8b49633f57f1395ad1f 0x5234 : ClosedState 279 (0x800000022008300010002008000000000000000000000, 0x40000808ac02a8080800800000000000000000)) (br 187 (br 51 (br 53 (br 80 (k 5 8 0x4e84e49a902504d509c95d2224e84d4813558b16943435529 0x4443 : ClosedState 279 (0x80000000022008300010002008100000028000000000000, 0x800000040000808ac02a8080800800000000000000000)) (k 5 8 0x10d26a0aeb164e8d521a6e8ab0c5a721594e4a09aa454d1 0x4323 : ClosedState 279 (0x80000000022008300010002008000000028000000000000, 0x800000040000808ac02a8080900800000000000000000))) (k 4 5 0x15a28c558ac8cd14685893 0x4443 : ClosedState 279 (0x80000000022008300010002008000000008000000000000, 0x800000040000808ac02a8080800800020000000000000))) (k 4 6 0x2964e4564a7ad622a4347ea5e358a3 0x4334 : ClosedState 279 (0x80000000022008300010002008000000000000000000000, 0x800000040000808ac02a8080800800008000000000000))) (k 4 8 0x5347e99ab581352b56157cb190d4bc6b 0x4334 : ClosedState 279 (0x22008300010002008000000000000000000000, 0x80800000040000808ac02a8080800800000000000000000)))))) (br 91 (br 77 (br 151 (k 5 8 0x1bd61028c4e9fa3141164ea2aa884d47e93a0cd5850d5056f 0x5234 : ClosedState 279 (0xa2008300010002080020000000000000000000, 0x40000008ac02a8008800800000000000000000)) (br 200 (br 154 (k 4 7 0x2ae57432a5fd4d2c2ac93a17622a1611ecfd5bca3 0x4443 : ClosedState 279 (0x100000000000422008300010002080020000000000000000000, 0xc0000008ac02a8008800800000000000000000)) (k 5 7 0x518650f27e85bc9d2a286855c9d0ae93aa094d3d456458457d0d53515 0x5234 : ClosedState 279 (0x100000000000022008300010002080020000000000000000000, 0x4c0000008ac02a8008800800000000000000000))) (br 172 (k 5 9 0x5849c93a13a6684e8b5272534f502745a90e3351f139222534a11610bf97b2754d5e51508a9465350d 0x4334 : ClosedState 279 (0x10000022008300010002080020000000000000000000, 0x1000000000000c0000008ac02a8008800800000000000000000)) (k 3 5 0x953f54116112aa6949 0x4443 : ClosedState 279 (0x22008300010002080020000000000000000000, 0x1000000100000c0000008ac02a8008800800000000000000000))))) (br 131 (k 5 8 0x9d0275515bc7a94604f2742ba4e49d3d55916d1fa09d1fa9a96d5452f062a9a524cd 0x5222 : ClosedState 279 (0x22008b00010002080000000000000000000000, 0x40000008ac02a8008820800000000000000000)) (k 3 4 0x5a89d14d282274cd 0x4666 : ClosedState 279 (0x22008300010002080000000000000000000000, 0x40000808ac02a8008820800000000000000000)))) (br 67 (br 131 (br 183 (k 5 9 0x2b207685c99527451a5e565355442ceae826c9d3d4585350aeb3216ab195116116126c9d3f541 0x5222 : ClosedState 279 (0x8000000022008b00010002000000080000000000000000, 0x40000008ac02a8088800800000000000000000)) (br 213 (k 4 6 0x26a4bd392a2af87e8ca98553563 0x5234 : ClosedState 279 (0x200000000000000022008b00010002000000080000000000000000, 0x8000000040000008ac02a8088800800000000000000000)) (br 143 (k 5 8 0x29a4a89c9ea4d4a8859d5107aace9c93a27258cb504a563534cd 0x4223 : ClosedState 279 (0x22808b00010002000000080000000000000000, 0x200000008000000040000008ac02a8088800800000000000000000)) (k 5 7 0xb19572c41632d6ae9512755902d55d5049c8dd0b93d567 0x5234 : ClosedState 279 (0x22008b00010002000000080000000000000000, 0x200000008000000040800008ac02a8088800800000000000000000))))) (br 77 (br 171 (br 148 (k 3 3 0x1fa2d43f535 0x4444 : ClosedState 279 (0x8000032008300010002000020080000000000000000, 0x40000808ac02a8088800800000000000000000)) (br 92 (k 4 6 0x2165bca105d94b3227ea621fa2b51f 0x4443 : ClosedState 279 (0x8000022008300010002100020080000000000000000, 0x50000808ac02a8088800800000000000000000)) (k 5 8 0x9a91f1153321faa8ade1792b23e94b23e1111f48fac20a59fa5753126a1464bd515bc9d 0x4223 : ClosedState 279 (0x8000022008300010002000020080000000000000000, 0x50000808ac02a8188800800000000000000000)))) (br 195 (k 5 9 0xa79632a27eb4e4e416f2b44c8a3176a8816162cb1b8eb7a825252f 0x4443 : ClosedState 279 (0x8000000000022008300010002000020080000000000000000, 0x8000040000808ac02a8088800800000000000000000)) (k 5 8 0x64458d4b27253cfd14f44452ca30a4941664a584d54158d2f 0x5223 : ClosedState 279 (0x22008300010002000020080000000000000000, 0x8000008000040000808ac02a8088800800000000000000000)))) (br 47 (br 171 (br 148 (k 4 4 0x14261c52c52cfd2d42b535 0x4323 : ClosedState 279 (0x8000032008300010002000000080000800000000000, 0x40000808ac02a8088820800000000000000000)) (br 92 (k 5 10 0x8a88f93a584c38a10b51ea3f5994e49886bd6f1262ec9891f4d42b29a96d12f45551 0x4323 : ClosedState 279 (0x8000022008300010002100000080000800000000000, 0x50000808ac02a8088820800000000000000000)) (br 78 (k 5 8 0x26a544ad08aa222647d1311992b29a814656a6a3f5515bc0f22ec7d15a2542728a9a23f561 0x5224 : ClosedState 279 (0x8000022008300010002000040080000800000000000, 0x50000808ac02a8188820800000000000000000)) (k 4 5 0x2d47e84c8ad2ec4447e8ad0a95456f 0x4335 : ClosedState 279 (0x8000022008300010002000000080000800000000000, 0x50000808ac02a8188860800000000000000000))))) (br 179 (br 151 (k 3 3 0x14129a0fd25551 0x4443 : ClosedState 279 (0x8000000a2008300010002000000080000800000000000, 0x8000040000808ac02a8088820800000000000000000)) (k 5 11 0x14b29a54414b4c4545413f48883d46705c8951ba3f93a2d4518bb4e5bb14d16a15929a8fa725456b 0x4323 : ClosedState 279 (0x800000022008300010002000000080000800000000000, 0x80000c0000808ac02a8088820800000000000000000))) (br 195 (k 5 7 0xb5a6a14d2deb599a10d16aaf8bb14d42c3165b5515bd2f 0x4443 : ClosedState 279 (0x8000000000022008300010002000000080000800000000000, 0x808000040000808ac02a8088820800000000000000000)) (br 78 (k 5 8 0x1ad2f146c582c252ca33f452d2f5bcae8216c5a5e5ad39 0x3223 : ClosedState 279 (0x22008300010002000040080000800000000000, 0x8000808000040000808ac02a8088820800000000000000000)) (k 5 10 0x1612721725192f06dd4f2924e56b0b786ad5f216548b51462edc74bd99 0x5224 : ClosedState 279 (0x22008300010002000000080000800000000000, 0x8000808000040000808ac02a8088860800000000000000000)))))) (br 81 (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300010002000200080000000000000000, 0x40000808ac02a8088820800000800000000000)) (br 53 (br 179 (k 5 7 0x9d16a56a7216b2d51113916a9783390b03fac61ea33b4e2a25352f05db0e29a9c9515acfd 0x5223 : ClosedState 279 (0x800000022008300010002000000080020000000000000, 0x40000808ac02a8088a20800000800000000000)) (br 195 (k 5 8 0x3f44e42e4fd5ac0955342d64a8675251114d2827e99a14d42c2723f49d16a2ed5f1636bd2f 0x4323 : ClosedState 279 (0x8000000000022008300010002000000080020000000000000, 0x800000040000808ac02a8088a20800000800000000000)) (k 5 7 0x444d782d4fd504a4ac64e42be2b28fa7222a575110b194f50411cd78c498553d4b3f49d 0x5245 : ClosedState 279 (0x22008300010002000000080020000000000000, 0x8000800000040000808ac02a8088a20800000800000000000)))) (k 5 6 0x4e455d632a2274ad0b39515ac1352b56109516a2752955cfd 0x3223 : ClosedState 279 (0x22008300010002000000080000000000000000, 0x40000808ac02a8088a20800020800000000000))))))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300010002000000000000000000000000, 0x40000008ac02a8088800880000000000000000))))))
  have closed1 : ClosedState 279 (0x22008300040002000000000000000000000000, 0x40000008a802a0080008080000000000000000) :=
    (br 171 (br 71 (br 35 (br 151 (br 133 (k 4 5 0xa896f494a48d78acb2e5bd35 0x4443 : ClosedState 279 (0x80000a200a300040002000000800000000800000000, 0x40000008a802a0080008080000000000000000)) (br 63 (k 4 9 0x15974d6369cbd89ab2e5bcd189a85ea62564f1 0x3223 : ClosedState 279 (0x80000a2008300040002000000808000000800000000, 0x40002008a802a0080008080000000000000000)) (k 5 6 0xbd85649d17d3d5b365c69cd182b2d3ac6e98b695965c93 0x4323 : ClosedState 279 (0x80000a2008300040002000000800000000800000000, 0x40002008a802a0080008088000000000000000)))) (br 175 (k 5 7 0x34e68d4d069d632daa6aea29a4d4c496f56447cb79a704995ab68cb96f5654b 0x5224 : ClosedState 279 (0x88000022008300040002000000800000000800000000, 0xc0000008a802a0080008080000000000000000)) (br 211 (br 166 (k 5 8 0x1a3644a5851967163336624788fee984a4c4ace1af4a57542c1a319159d314a51f 0x5223 : ClosedState 279 (0x80000000008400022008300040002000000800000000800000000, 0x800000c0000008a802a0080008080000000000000000)) (k 4 7 0xc485b4bab2e5bd5952c5ec4a5750c156549 0x4443 : ClosedState 279 (0x80000000008000022008300040002000000800000000800000000, 0x804000c0000008a802a0080008080000000000000000))) (k 5 8 0x8b47cb795919b28c094b66bf894a3ea6ace33630eba898ace52c52d6f7bc6f 0x4335 : ClosedState 279 (0x8000022008300040002000000800000000800000000, 0x800000000800000c0000008a802a0080008080000000000000000))))) (br 51 (br 152 (br 183 (k 4 5 0xcb8d39a30de4d82f4cab9a6857b 0x4333 : ClosedState 279 (0x8008000122008300040002000000800008000000000000, 0x40000008a802a0080008080000000800000000)) (k 5 9 0x3f89b07f0ae3225642f67e88d1ad29126296564979e2df82b8b6b4e4bd97 0x4223 : ClosedState 279 (0x8000122008300040002000000800008000000000000, 0x8000000040000008a802a0080008080000000800000000))) (br 167 (k 5 8 0x4d4cb8bfb6652c0bca16b5a9a52da704d4b11723c8518991941b35f54d2fc570b114659c346b7b7e69c6f 0x5234 : ClosedState 279 (0x8800022008300040002000000800008000000000000, 0x140000008a802a0080008080000000800000000)) (br 172 (br 217 (k 5 9 0x2f21c226c571bf32e37e9295f1954bc7f033a9497d1bf5357f2c4cb8b39974bd0b 0x5224 : ClosedState 279 (0x2000000000018000022008300040002000000800008000000000000, 0x800140000008a802a0080008080000000800000000)) (k 5 7 0x57d7f08d09b11aedb2e5ac376859a71491bd14b76d2f65c0e152ca6af22a2535c16fd7b 0x5223 : ClosedState 279 (0x18000022008300040002000000800008000000000000, 0x2000000000000800140000008a802a0080008080000000800000000))) (br 182 (k 5 11 0x1511792d214652c5f9692f66257d1e2a68bea9225e2fd35 0x4223 : ClosedState 279 (0x4008000022008300040002000000800008000000000000, 0x10800140000008a802a0080008080000000800000000)) (k 5 7 0x5193626419a9497d2b45c85f52529214d2c46fd4b1494bd350bea9a1494bd35654f5 0x5224 : ClosedState 279 (0x8000022008300040002000000800008000000000000, 0x4010800140000008a802a0080008080000000800000000)))))) (br 166 (br 120 (k 4 4 0xb114a0ca28c9b0a793128cc5 0x4323 : ClosedState 279 (0x8400022008301040002000000800000000000000000, 0x40000008a802a0080008080008000800000000)) (br 106 (k 3 4 0x1692444e8a3 0x4444 : ClosedState 279 (0x8400022008300040402000000800000000000000000, 0x40000009a802a0080008080008000800000000)) (br 190 (k 5 7 0x19a2ea52cc508b13a1e4314652c4528b68b18b6ab2bf97b09494a3125ecb169cbf 0x5223 : ClosedState 279 (0x400008400022008300040002000000800000000000000000, 0x40000009a806a0080008080008000800000000)) (k 5 7 0x2c4328518c3ac66282fe5ed35564b18629891672f658cfd69cbf 0x4323 : ClosedState 279 (0x8400022008300040002000000800000000000000000, 0x400000000040000009a806a0080008080008000800000000))))) (br 154 (k 5 9 0x2d43c8b1264518bf0ceab21955d5314a47082e4790fd2c55f 0x5234 : ClosedState 279 (0x8000422008300040002000000800000000000000000, 0x400040000008a802a0080008080008000800000000)) (k 5 9 0xe1625312be302136aca5216d5f4948948995652552ca885655d16d5f549 0x4323 : ClosedState 279 (0x8000022008300040002000000800000000000000000, 0x400440000008a802a0080008080008000800000000)))))) (br 43 (br 106 (k 3 3 0x29a4ec47ca3 0x3223 : ClosedState 279 (0x8000022008300040402000000000000080000000000, 0x40000008a802a0080008880000000000000000)) (k 5 8 0x795344993a08926c38a521595349d96f172276276c49354a4a309a9311795344993a07f126389634a4fd 0x5224 : ClosedState 279 (0x8000022008300040002000000000000080000000000, 0x40000008a806a0080008880000000000000000))) (br 51 (br 183 (k 5 9 0x9895126a564bd1774a49d82daac8bd252a585e9294d49db421fa2a24d4bd1774a575 0x3223 : ClosedState 279 (0x8008000022008300040002000000000008000000000000, 0x40000008a802a0080008880000080000000000)) (k 5 10 0x5349dafa4e85f49d1914a41aaa687ea5213a3549886aa9a4ec4d4bd89aaee94b421594a5491adbf 0x5223 : ClosedState 279 (0x8000022008300040002000000000008000000000000, 0x8000000040000008a802a0080008880000080000000000))) (br 148 (k 5 7 0x146ba8518ad5353127656428c2b24889d1352f251926051a6aba9591fd77 0x4444 : ClosedState 279 (0x8000032008300040002000000000000000000000000, 0x40000008a802a0080008880008080000000000)) (k 5 9 0x4d4a89591264edd323e16d2b22f25656b0bc9595ac1fcfd274bd276b784ec8b12647cd5 0x4223 : ClosedState 279 (0x8000022008300040002000000000000000000000000, 0x50000008a802a0080008880008080000000000)))))) (br 179 (br 43 (br 95 (br 166 (k 5 7 0x2ea544b4a1a5f4b18478a316324c1fa988a92a22ea52d6d47da7 0x4323 : ClosedState 279 (0x800400022008300040002800000000000080000000000, 0x8000040000008a802a0080008080000000000000000)) (br 148 (k 3 4 0xa5959069d6f3f541 0x4444 : ClosedState 279 (0x800000032008300040002800000000000080000000000, 0x8400040000008a802a0080008080000000000000000)) (k 5 9 0x5049893d3f40b196d2a25648f69d6f49403cac6479fa444518d38504be95969d7b5bcab 0x5234 : ClosedState 279 (0x800000022008300040002800000000000080000000000, 0x8400050000008a802a0080008080000000000000000)))) (br 71 (br 175 (k 5 9 0x9e9293f465c33eb498d2a2c597b1b32f6a684a59752d25 0x5234 : ClosedState 279 (0x880000022008300040002000000800000080000000000, 0x8000040000008a802a0880008080000000000000000)) (br 211 (br 126 (k 4 6 0x5754b1a54f4be83d4992f24a54d0991793d541 0x4443 : ClosedState 279 (0x80000000800000022008340040002000000800000080000000000, 0x88000040000008a802a0880008080000000000000000)) (k 5 9 0x2526294b2a23540952e4588fe189534c501722d5636e54129a85a4a14d31511 0x4333 : ClosedState 279 (0x80000000800000022008300040002000000800000080000000000, 0x88000040000048a802a0880008080000000000000000))) (k 5 8 0x1c24a42954d066c949462d258a9a62842c6299549470911049494a964f5890991c24a5413f5d7 0x5223 : ClosedState 279 (0x800000022008300040002000000800000080000000000, 0x80000000088000040000008a802a0880008080000000000000000)))) (k 4 8 0x29a5186b01794349492aa69fa3551f 0x5245 : ClosedState 279 (0x800000022008300040002000000000000080000000000, 0x8000040000008a802a0880008880000000000000000)))) (br 71 (br 175 (k 4 5 0xd9a9a3125b42d25ed255653d 0x5222 : ClosedState 279 (0x880000022008300040002000000800000000000000000, 0x8000040000008a802a0080008080000080000000000)) (br 151 (k 5 9 0x5ec32ec5adea08264acb1a0bd18b4f5591c210b2ac5c96f32eb6b72a88dd885b6661d4d 0x4333 : ClosedState 279 (0x8000000a2008300040002000000800000000000000000, 0x88000040000008a802a0080008080000080000000000)) (br 211 (k 5 8 0xca9326857b5bc498468a8a622965658b1412b24f4a88fecb862cd99512f65bd4114f5350b 0x4323 : ClosedState 279 (0x80000000800000022008300040002000000800000000000000000, 0x880000c0000008a802a0080008080000080000000000)) (k 3 4 0x1592fe8596f 0x4226 : ClosedState 279 (0x800000022008300040002000000800000000000000000, 0x800000000880000c0000008a802a0080008080000080000000000))))) (br 95 (k 5 8 0x1415dd5d1c35d462cc794d04eb1697aa2141141684bab4e63cc580e9b1edc9d762d514bd6f 0x4323 : ClosedState 279 (0x800000022008300040002800000000000000000000000, 0x8000040000008a802a0080008880000080000000000)) (k 4 7 0x13a97aa213257d3d62c55893 0x4334 : ClosedState 279 (0x800000022008300040002000000000000000000000000, 0x8000040000008a802a0880008880000080000000000))))) (br 95 (br 183 (k 4 6 0x2da2d6aca822d626c9d898b4ea78d585b57b69d4b 0x4226 : ClosedState 279 (0x8000000022008300040002800000000000000000000000, 0x808000040000008a802a0080008080000000000000000)) (br 213 (k 4 4 0xfd1292765187e8695a75d47f 0x4335 : ClosedState 279 (0x200000000000000022008300040002800000000000000000000000, 0x8808000040000008a802a0080008080000000000000000)) (k 5 9 0xc5a9e4ec1114ed5d2921fa3542f69295617b4449282cd5d3f52952c094a76888fd574ac9491fdbf 0x4333 : ClosedState 279 (0x22008300040002800000000000000000000000, 0x200000008808000040000008a802a0080008080000000000000000)))) (k 5 8 0x29e4eca32960fe42ccd12f27652cb314913252c948a4929282688dd10b2ac6b 0x5223 : ClosedState 279 (0x22008300040002000000000000000000000000, 0x808000040000008a802a0880008080000000000000000)))))
  have closed2 : ClosedState 279 (0x22008300040002080000000000000000000000, 0x40000008a802a0000000000000000000000000) :=
    (br 95 (br 183 (br 157 (k 4 7 0xaea2206755d4458b2d6ac93d 0x5222 : ClosedState 279 (0x8000002022008300040002880000000000000000000000, 0x40000008a802a0000000000000000000000000)) (br 160 (br 148 (k 3 5 0x5d44947eb2262d63 0x4323 : ClosedState 279 (0x8000010032008300040002880000000000000000000000, 0x2040000008a802a0000000000000000000000000)) (k 5 8 0x13a2ccbc9631251fa2c6bab4e2b21a1564a89631512b25b57569c2b2d0897b161022e57565487 0x4333 : ClosedState 279 (0x8000010022008300040002880000000000000000000000, 0x2050000008a802a0000000000000000000000000))) (k 5 6 0x5990eca82cc4eab29489a85653521d5112915969d3d 0x5223 : ClosedState 279 (0x8000000022008300040002880000000000000000000000, 0x12040000008a802a0000000000000000000000000)))) (br 143 (k 5 8 0x14d14d292b69775ac5242daa69292622fa4a5355d42525b5350b5a523554d64557 0x5224 : ClosedState 279 (0x22808300040002880000000000000000000000, 0x8000000040000008a802a0000000000000000000000000)) (br 73 (br 171 (k 5 8 0x2da5654d2766a8a48871632f23365ed595349dafa1632b25ed4d2ea16b15ac8a6a52529 0x4335 : ClosedState 279 (0x8000022008300040002880002000000000000000000, 0x8000000040800008a802a0000000000000000000000000)) (k 5 10 0xacad60730b69bf356a694969d631694ed7f0c8ac6524222ae9494ed77 0x5234 : ClosedState 279 (0x22008300040002880002000000000000000000, 0x8008000040800008a802a0000000000000000000000000))) (br 63 (br 171 (k 5 8 0x22c754d4a4822c8f5349dafa163534342a697914d1626749aa92ac85ed4d64529 0x4323 : ClosedState 279 (0x8000022008300040002880000008000000000000000, 0x8000000040800008a802a0000002000000000000000000)) (k 4 11 0xac81bb5349e9ab4a445ac6d393b5fc4ed77 0x5222 : ClosedState 279 (0x22008300040002880000008000000000000000, 0x8008000040800008a802a0000002000000000000000000))) (k 0 0 0x0 0x5222 : ClosedState 279 (0x22008300040002880000000000000000000000, 0x8000000040800008a802a0000002008000000000000000)))))) (br 89 (br 70 (br 151 (k 5 8 0xb782a5512825242825456f265950b7ab2316a894957c14927447afa4354d 0x4444 : ClosedState 279 (0xa20083000400020a0000400000000000000000, 0x40000008a802a0800000000000000000000000)) (br 172 (br 183 (k 4 8 0x4c93a354aea760d5132aea6aab8588b689950525 0x5245 : ClosedState 279 (0x80100000220083000400020a0000400000000000000000, 0xc0000008a802a0800000000000000000000000)) (k 5 8 0xbd9734a4274398abb2e4344789299711e588fe058d7f2f6a693557c5745752952493 0x4323 : ClosedState 279 (0x100000220083000400020a0000400000000000000000, 0x80000000c0000008a802a0800000000000000000000000))) (k 4 7 0x12928203157f58d292bea684e85ed5d4a549 0x4323 : ClosedState 279 (0x220083000400020a0000400000000000000000, 0x100000c0000008a802a0800000000000000000000000)))) (br 60 (br 183 (br 160 (k 5 9 0x1352da27a1913166bd632daba9fa09d11eaca4a2f658d2f 0x4323 : ClosedState 279 (0x80000100220083000400020a0000001000000000000000, 0x40000008a802a0800000400000000000000000)) (k 4 6 0x4c45755905eccbaaeaca762ea0c5a5e5d59757d3d 0x5223 : ClosedState 279 (0x80000000220083000400020a0000001000000000000000, 0x10040000008a802a0800000400000000000000000))) (br 143 (k 4 6 0x17332eba858d7d0abac694a9a2eaa4941 0x5234 : ClosedState 279 (0x228083000400020a0000001000000000000000, 0x8000000040000008a802a0800000400000000000000000)) (br 133 (k 4 8 0x53405e57f1915ed295654d1594d557 0x4334 : ClosedState 279 (0x2200a3000400020a0000001000000000000000, 0x8000000040800008a802a0800000400000000000000000)) (br 73 (br 71 (k 4 4 0xd58a693555c2c41b89e9412e563 0x4333 : ClosedState 279 (0x220083000400020a0002801000000000000000, 0x8000000040802008a802a0800000400000000000000000)) (k 5 8 0x2b2525752824ec2c4a097213d57ca693b35419113ad3ac65ec69d7f06a8fd58c4d55765d29 0x4223 : ClosedState 279 (0x220083000400020a0002001000000000000000, 0x8000000040802008a802a0800000c00000000000000000))) (br 148 (k 5 8 0xab91e29a29a525632ee4ec3345349aab2abafe1413f44ec5653555d97 0x4444 : ClosedState 279 (0x320083000400020a0000001000000000000000, 0x8000000040802008a802a0800002400000000000000000)) (k 5 8 0x5349e9352762b255d9704d54d55caf91ebe8588aba6a504b9 0x4323 : ClosedState 279 (0x220083000400020a0000001000000000000000, 0x8000000050802008a802a0800002400000000000000000))))))) (br 55 (br 143 (k 4 5 0x29a504254534a496250575 0x4443 : ClosedState 279 (0x228083000400020a0000000080000000000000, 0x40000008a802a0800000401000000000000000)) (k 5 9 0x1aa4a91627425e21c94ade5dc2f65fc8f2de35494aae85829ac88565295f49d13b4347f 0x5234 : ClosedState 279 (0x220083000400020a0000000080000000000000, 0x40800008a802a0800000401000000000000000))) (k 5 7 0x27a65c2c45c8d524c4783be4e82999b23c4a59755d0b0439415d51f 0x4444 : ClosedState 279 (0x220083000400020a0000000000000000000000, 0x40000008a802a0800000401080000000000000))))) (br 71 (br 171 (br 164 (k 4 5 0x979752b22fa32e58d7519756529 0x5245 : ClosedState 279 (0x8100022008300040002080000800000000000000000, 0x40000008a802a0820000000000000000000000)) (br 154 (k 5 9 0xa69292622521914a53116d21d7519733a64453413a5cada65cce8f221d590e10b96440a63c9595b52f 0x4323 : ClosedState 279 (0x8000422008300040002080000800000000000000000, 0x100040000008a802a0820000000000000000000000)) (k 5 9 0x5645c8994bc2eab49911bf31aac8acb7a2f6c48314baafe0328fe42cad644aca523554d 0x5245 : ClosedState 279 (0x8000022008300040002080000800000000000000000, 0x100440000008a802a0820000000000000000000000)))) (br 195 (br 183 (k 4 6 0x978b29892a22c65b4c4abe9e858da72d64bd41 0x5245 : ClosedState 279 (0x8008000000022008300040002080000800000000000000000, 0x8000040000008a802a0820000000000000000000000)) (k 5 10 0x504c495f2d6169534a48a893d6acbd84bd4929ab5821caf094a7a5a8cd1821e45c89b58c93 0x5245 : ClosedState 279 (0x8000000000022008300040002080000800000000000000000, 0x8008000040000008a802a0820000000000000000000000))) (br 203 (br 168 (k 4 4 0xacabe9e85655f0995bd2f 0x4223 : ClosedState 279 (0x800000001000022008300040002080000800000000000000000, 0x8000008000040000008a802a0820000000000000000000000)) (br 164 (k 3 5 0x19a88ac657c5ad2f 0x5222 : ClosedState 279 (0x800000000100022008300040002080000800000000000000000, 0x8000009000040000008a802a0820000000000000000000000)) (br 160 (k 5 8 0x372c5ade34e4a44c89e89489e27a29a1618d2742c4fd27a3345716d31a2ea589356ed63 0x5234 : ClosedState 279 (0x800000000010022008300040002080000800000000000000000, 0x8000009100040000008a802a0820000000000000000000000)) (k 4 7 0x129132b1a4a0973d4b68d1ade5d42eaeb8b958d5f 0x4323 : ClosedState 279 (0x800000000000022008300040002080000800000000000000000, 0x8000009110040000008a802a0820000000000000000000000))))) (br 183 (k 4 5 0x2ea2be5653d16d1af58ca88bc96d56541 0x4443 : ClosedState 279 (0x8000000022008300040002080000800000000000000000, 0x808000008000040000008a802a0820000000000000000000000)) (br 175 (k 5 8 0x9499158cbd9a316310ec4a9a1632da4984a5251632ea5ed4d1fd3d 0x4444 : ClosedState 279 (0x80000022008300040002080000800000000000000000, 0x808008008000040000008a802a0820000000000000000000000)) (k 4 7 0x5b54d2a25245342b2a48df9892166ad4d58d7f 0x4323 : ClosedState 279 (0x22008300040002080000800000000000000000, 0x808008088000040000008a802a0820000000000000000000000))))))) (br 77 (br 183 (br 158 (k 3 4 0x16517514aa0925 0x4443 : ClosedState 279 (0x8000004022008300040002080020000000000000000000, 0x40000008a802a0820000800000000000000000)) (br 160 (k 4 6 0x35eb18b194aba89d8a50872051103ab4e4a525 0x5234 : ClosedState 279 (0x8000010022008300040002080020000000000000000000, 0x4040000008a802a0820000800000000000000000)) (k 5 8 0xaca4a25208725298aea26265d5955d350b695d13132e32e5fd79179575575653b 0x3223 : ClosedState 279 (0x8000000022008300040002080020000000000000000000, 0x14040000008a802a0820000800000000000000000)))) (br 143 (k 5 7 0x55cb1a9a544a0b2209a9495f453458ccba6a94aae50575 0x4443 : ClosedState 279 (0x22808300040002080020000000000000000000, 0x8000000040000008a802a0820000800000000000000000)) (br 133 (k 5 8 0x1594a45c8438458970f221cb929a29232ea0865cbfb169e94d4a563 0x5224 : ClosedState 279 (0x2200a300040002080020000000000000000000, 0x8000000040800008a802a0820000800000000000000000)) (br 73 (k 5 11 0x1e43a8570e29487b21a17f4ecab8ce21c2be55c16a1e4bf9c705aaead78f61751843c982b1a524344f 0x4335 : ClosedState 279 (0x22008300040002080022000000000000000000, 0x8000000040802008a802a0820000800000000000000000)) (br 50 (k 5 8 0x2be55c7527612558cab8ababe222aca524b858894a624347b 0x4323 : ClosedState 279 (0x22008300040002080020000004000000000000, 0x8000000040802008a802a0820002800000000000000000)) (k 5 7 0x27ab19571750fa4f52921a0b193a3a8aca7628228213aac96228c4953d4a497 0x4443 : ClosedState 279 (0x22008300040002080020000000000000000000, 0x8000000040802008a802a0820002800004000000000000))))))) (k 5 7 0x2fe56a52a68b1894aaea499a0a688720429a3f92a5689a894a922da58d4d31575 0x4323 : ClosedState 279 (0x22008300040002080000000000000000000000, 0x40000008a802a0820020800000000000000000))))))
  have closed3 : ClosedState 279 (0x22008301000002000000000000000000000000, 0x40000008ed52a0000000000000000000000000) :=
    (br 106 (br 99 (br 89 (br 73 (k 5 7 0xb389e93557d5904f52959cafada32e19a1e49e84b1c415f4a45d4994f4324cd3f563 0x5222 : ClosedState 279 (0x2200830100040a020002000000000000000000, 0x40000008ed52a0000000000000000000000000)) (k 4 6 0x9911e22427ab6857cb791eac84f56d2250b 0x4443 : ClosedState 279 (0x2200830100040a020000000000000000000000, 0x40000008ed52a0000002000000000000000000))) (br 104 (k 4 7 0x5d89eaa22b204cab258c8f4f50b0a78a3264fd 0x4333 : ClosedState 279 (0x2200830100050a000000000000000000000000, 0x40000008ed52a0020000000000000000000000)) (br 80 (br 71 (k 5 7 0x4d56f13507129a3f56315f2ce2f56d24c534614b4a7a27aac8a69590a6abe59d3d5b50b 0x5222 : ClosedState 279 (0x2200830100040a000100800000000000000000, 0x40000008ed53a0020000000000000000000000)) (k 5 9 0x1ab58d4d02be534933f5634f40f2aea6a0afa7a1594f451a6acb89eade53428c28d6b42c5f 0x4334 : ClosedState 279 (0x2200830100040a000100000000000000000000, 0x40000008ed53a0020000800000000000000000))) (k 4 6 0xbaa9a3d9765444f429a4f56d23d0b 0x4323 : ClosedState 279 (0x2200830100040a000000000000000000000000, 0x40000008ed53a0020100000000000000000000))))) (br 75 (br 89 (k 5 6 0x1590bbaba9085b5a716d2b2585674f415d2b2b0a7a2ba5345853d48493 0x4335 : ClosedState 279 (0x22008301000402020008000000000000000000, 0x40000008ed52a8000000000000000000000000)) (br 71 (br 133 (k 4 6 0x4f55f29e13d1bcb0ace27a53d9718914d48557 0x5222 : ClosedState 279 (0x2200a301000402000008800000000000000000, 0x40000008ed52a8020000000000000000000000)) (br 93 (k 5 9 0x2f6acb2e53c2f6ac92127a65c4f4978bda42d3abe26a13a5d52125e28d5701989e8796cc6f29e58567 0x5234 : ClosedState 279 (0x22008301000402200008800000000000000000, 0x40002008ed52a8020000000000000000000000)) (k 5 12 0x13d14615f0afa4a614bf97526ab1a7a2ae53d211572d25ed2f10d97 0x5223 : ClosedState 279 (0x22008301000402000008800000000000000000, 0x40002008ed52a8220000000000000000000000)))) (br 47 (k 5 8 0x4c83c93d25e389760bb59c4f47e8a31f59709316d27a5444f4ab94f3f456451a6acb84f52142ca1 0x4223 : ClosedState 279 (0x22008301000402000008000000800000000000, 0x40000008ed52a8020000800000000000000000)) (k 5 8 0x12f24213b3f44ecaca6a15f4bc5653511ca1024cb0ac65b54d26a4ecc5 0x4444 : ClosedState 279 (0x22008301000402000008000000000000000000, 0x40000008ed52a8020000800000800000000000))))) (br 87 (br 131 (br 53 (k 5 8 0x25eb196d2b217d264aca7a12f5049d8285632ce9e9fa12f18f4854d27662818f5ed3d4ed35 0x4334 : ClosedState 279 (0x22008b01000402008000000020000000000000, 0x40000008ed52a8000008000000000000000000)) (k 4 5 0xd115a2f82f84722c56490859c8f1e493 0x4333 : ClosedState 279 (0x22008b01000402008000000000000000000000, 0x40000008ed52a8000008000020000000000000))) (k 4 6 0x272858b308f01acd114d314bb15d67 0x4333 : ClosedState 279 (0x22008301000402008000000000000000000000, 0x40000808ed52a8000008000000000000000000))) (br 71 (br 131 (br 154 (k 4 7 0x316af97b32e13a2ec8d1510f52b2af87aade9e92f 0x5223 : ClosedState 279 (0x422008b01000402000000800000000000000000, 0x40000008ed52a8008008000000000000000000)) (br 158 (br 168 (k 3 4 0x4eac64ec28559 0x4444 : ClosedState 279 (0x1004022008b01000402000000800000000000000000, 0x440000008ed52a8008008000000000000000000)) (br 126 (k 4 6 0xa10b797b574992c22be53457c8b17630569 0x5234 : ClosedState 279 (0x4022008b41000402000000800000000000000000, 0x1000440000008ed52a8008008000000000000000000)) (br 70 (k 5 8 0x5656f2ba2d25856305dab22c65654d2c2bd89495915925237969060ad24a5a31592d24a4d4b1a5855f 0x4333 : ClosedState 279 (0x4022008b01000402000000c00000000000000000, 0x1000440000048ed52a8008008000000000000000000)) (k 4 5 0x9d1567a8d09292b250961 0x4333 : ClosedState 279 (0x4022008b01000402000000800000000000000000, 0x1000440000048ed52a8008008400000000000000000))))) (k 5 9 0x8d12933497857dab4840c29424e91a545595342da5e55d4ec1bcb082da3c91aac8b19594bd41 0x4335 : ClosedState 279 (0x22008b01000402000000800000000000000000, 0x4440000008ed52a8008008000000000000000000)))) (br 171 (br 35 (br 157 (k 3 4 0x65d3556453521 0x4443 : ClosedState 279 (0x8002022008301000402000000800000000800000000, 0x40000808ed52a8008008000000000000000000)) (k 5 7 0x4d44e442d4d32e1669aab226a16b2f69aab209793a28d39654f505194b4e42f5351671465349a9a34a56d 0x4443 : ClosedState 279 (0x8000022008301000402000000800000000800000000, 0x2040000808ed52a8008008000000000000000000))) (br 43 (k 5 9 0x13512126a4c97628c135274668e213a4d50b12926a7e94213a294519a22ce2760f2a6a4252cc5 0x5224 : ClosedState 279 (0x8000022008301000402000000800000080000000000, 0x40000808ed52a8008008000000000800000000)) (k 5 10 0x275971260a515a2c669cd195932aa6abe2da4ec5acc38644aca6abfb7ee78d626a69ccc8cbac66cd0b 0x4333 : ClosedState 279 (0x8000022008301000402000000800000000000000000, 0x40000808ed52a8008008000000080800000000)))) (br 43 (br 98 (k 4 4 0x8b4a429694a9a14b5b539 0x4323 : ClosedState 279 (0x22008301000406000000800000080000000000, 0x8000040000808ed52a8008008000000000000000000)) (br 133 (k 4 5 0x116484a106355957417f75d596553d 0x4323 : ClosedState 279 (0x2200a301000402000000800000080000000000, 0x8000040000808ed52ac008008000000000000000000)) (k 5 6 0x14d13a54427450a7aaf8a093d052a82146275393d44e4af94d284fd 0x5234 : ClosedState 279 (0x22008301000402000000800000080000000000, 0x8000040002808ed52ac008008000000000000000000)))) (k 5 7 0xa5963234930a5aa22527eade1b334e948574bab162fab1a7a53d0b 0x5225 : ClosedState 279 (0x22008301000402000000800000000000000000, 0x8000040000808ed52a8008008000000080000000000))))) (br 131 (br 98 (k 0 0 0x0 0x5223 : ClosedState 279 (0x22008b01000406000000000000000000000000, 0x40000008ed52a8008008800000000000000000)) (br 86 (k 3 4 0x5b49d8d616d22c8d 0x5234 : ClosedState 279 (0x22008b01000402004000000000000000000000, 0x40000008ed52ac008008800000000000000000)) (br 89 (k 5 8 0x2f619a3165ed3d2a21594f53557c2beac85a58b1bf5ed3d4ec6b 0x4226 : ClosedState 279 (0x22008b01000402020000000000000000000000, 0x40000008ed52ac00c008800000000000000000)) (k 5 6 0xacaa255c4d4a88afa7a2b89d84f15f1e4931352b25442f69e9594ec6b 0x5234 : ClosedState 279 (0x22008b01000402000000000000000000000000, 0x40000008ed52ac02c008800000000000000000))))) (k 5 9 0x2f85bc498bb17c53c1424849aa9e339590ca929276b7890976564471ad57 0x4333 : ClosedState 279 (0x22008301000402000000000000000000000000, 0x40000808ed52a8008008800000000000000000))))))) (br 146 (br 148 (k 5 8 0x2ce65cb7abe9e9415b42da59ccd1690a7574cba960a710e468be99527429ccb8be99559cad4f563 0x4323 : ClosedState 279 (0x36008301000002000000000000000000000000, 0x40000008ed56a0000000000000000000000000)) (br 160 (br 177 (br 83 (br 158 (k 4 5 0x332675a708f33acb8d397b31e5f567 0x5222 : ClosedState 279 (0x200014026008301000002000800000000000000000000, 0x50000008ed56a0000000000000000000000000)) (k 5 8 0x2643388f59c63c5f4a898d2da33246b4ea5817b6ada72de5a58b0fd09d33aa897b59d2f 0x4323 : ClosedState 279 (0x200010026008301000002000800000000000000000000, 0x4050000008ed56a0000000000000000000000000))) (k 5 8 0x62c0f24b82b94b19a47b2e19759c32ab396d19a4397707531d6f 0x4323 : ClosedState 279 (0x200010026008301000002000000000000000000000000, 0x50000008ed56a0000800000000000000000000))) (k 5 8 0x55ad2bb855adaa585bcc78469565c5675441952daa896f59c0d393ab79995f469d8d52d4f 0x5234 : ClosedState 279 (0x10026008301000002000000000000000000000000, 0x200000050000008ed56a0000000000000000000000000))) (k 5 10 0x9d14a539671ac25cc50548a329c63a966542344e84e94ab893d 0x4335 : ClosedState 279 (0x26008301000002000000000000000000000000, 0x10050000008ed56a0000000000000000000000000)))) (br 122 (br 158 (k 4 6 0x30eae9690564a712eb1a5e2be59d39 0x4333 : ClosedState 279 (0x4022008305000002000000000000000000000000, 0x44000008ed56a0000000000000000000000000)) (br 156 (k 5 9 0x26c42c4d847b2e528cb8cb9776acb38478a76648d56432e5dd4b50418d136ac9325055d 0x4335 : ClosedState 279 (0x1022008305000002000000000000000000000000, 0x4044000008ed56a0000000000000000000000000)) (k 5 8 0x4da5eac817d58caeace0b6b4e5388752cfd04dac614e65d4b4bd41 0x4323 : ClosedState 279 (0x22008305000002000000000000000000000000, 0x5044000008ed56a0000000000000000000000000)))) (k 3 6 0x1740caa829794a8693d 0x4323 : ClosedState 279 (0x22008301000002000000000000000000000000, 0x4400000ced56a0000000000000000000000000)))))
  have closed4 : ClosedState 279 (0x22008300010020000000000000000000000000, 0x40000008a80288080800000000000000000000) :=
    (br 87 (br 131 (br 85 (k 5 7 0xbc9ea31419a728c55ac14b29a7a932b385dd4b14d19a544aeacec1831466a9a4d51f 0x4226 : ClosedState 279 (0x22008b0001002000a000000000000000000000, 0x40000008a80288080800000000000000000000)) (br 225 (k 4 6 0x1bcb383196731e4bd5112f0d51bd4b 0x4333 : ClosedState 279 (0x200000000000000000022008b00010020008000000000000000000000, 0x40000008a80288082800000000000000000000)) (k 5 7 0xadb0e52cb9b7e3069782ce3155b63c4d41e49a8b135463c2ba628fd59d291bddf 0x4323 : ClosedState 279 (0x22008b00010020008000000000000000000000, 0x200000000000000000040000008a80288082800000000000000000000)))) (br 179 (br 43 (br 81 (br 193 (k 3 4 0x6895d1cf5045754f 0x4333 : ClosedState 279 (0x2000800000022008300010020008200000000080000000000, 0x40000808a80288080800000000000000000000)) (k 5 10 0xca89c8e510d545792ba17932a344a08bc9412729889cb3ec78a08ae8b92529caeead94f 0x4323 : ClosedState 279 (0x800000022008300010020008200000000080000000000, 0x2000000000040000808a80288080800000000000000000000))) (br 60 (br 166 (br 66 (k 5 8 0x1392d21794e4a08ae94143422ca0a52d988698757c50551 0x4443 : ClosedState 279 (0x800400022008300010020008000041000080000000000, 0x40000808a80288080a00000000000000000000)) (br 222 (k 4 7 0x11a1aa3d41ea3548d1bd411861fa5448b 0x3223 : ClosedState 279 (0x40000000000800400022008300010020008000001000080000000000, 0x40000808a80288080a00040000000000000000)) (k 5 8 0x50457461ca0a7232aa8be21aa57c1835748b1ba52c4e51f6cdd7 0x4334 : ClosedState 279 (0x800400022008300010020008000001000080000000000, 0x40000000000000000040000808a80288080a00040000000000000000)))) (br 156 (k 5 8 0x6e8c28c52da4e9aa09d5b456d852fa294fd0b695d664f515117d5e515 0x4444 : ClosedState 279 (0x800001022008300010020008000001000080000000000, 0x400040000808a80288080a00000000000000000000)) (k 4 6 0x14b1611954bd510b09514347a8ae95b3f541 0x4226 : ClosedState 279 (0x800000022008300010020008000001000080000000000, 0x401040000808a80288080a00000000000000000000)))) (br 102 (k 4 5 0x30c94a9a044abac18ae94d56d41 0x4223 : ClosedState 279 (0x800000022008300010060008000000000080000000000, 0x40000808a80288080a00001000000000000000)) (br 88 (k 5 8 0x3d55d15d2d253c3065a54d2baa09fa0992b25a4a7a9a8a8564d529a18556ca09fa45539 0x5222 : ClosedState 279 (0x800000022008300010020018000000000080000000000, 0x40000808a802c8080a00001000000000000000)) (k 4 4 0x9ca9a29a3068aaa21aa39541 0x4334 : ClosedState 279 (0x800000022008300010020008000000000080000000000, 0x40000808a802c8090a00001000000000000000)))))) (br 59 (k 5 10 0x9782ecd50c54a46f01aaae976042976ae96228c6f25ee1860c5da5e478ab 0x4444 : ClosedState 279 (0x800000022008300010020008000000800000000000000, 0x40000808a80288080800000000080000000000)) (k 4 7 0x4e4c306686f2ad8306a8e561cbf95f1415dd1f 0x4333 : ClosedState 279 (0x800000022008300010020008000000000000000000000, 0x40000808a80288080800000800080000000000)))) (br 187 (br 43 (k 5 7 0x2962625844447e9932854f14147c56c2ba4ca920c9ab2aea9e0b13f49793950477 0x5223 : ClosedState 279 (0x80000000022008300010020008000000000080000000000, 0x800000040000808a80288080800000000000000000000)) (k 5 10 0x2c4978a7a162ba53c8694160c53ca087289d21aac8cd29615d27e52d0d262c18a794942c454588cd47c67 0x5223 : ClosedState 279 (0x80000000022008300010020008000000000000000000000, 0x800000040000808a80288080800000000080000000000))) (br 151 (k 4 7 0x4345713522a0ae4793121a4c86ec85ac65ad41 0x4333 : ClosedState 279 (0xa2008300010020008000000000000000000000, 0x80800000040000808a80288080800000000000000000000)) (br 88 (k 5 8 0x14f27215d5349cabe3c88d07a8dd5748684e4574549906d10a26a5049c9aa0c4abaa69414346f 0x4443 : ClosedState 279 (0x22008300010020018000000000000000000000, 0x808000000c0000808a80288080800000000000000000000)) (k 4 6 0x5756c4c50b058455a1637875d4f15d83 0x3223 : ClosedState 279 (0x22008300010020008000000000000000000000, 0x808000000c0000808a80288090800000000000000000000))))))) (br 71 (br 171 (br 97 (br 102 (k 4 5 0x588a31fcb78534b111528457 0x4444 : ClosedState 279 (0x8000022008300010062000000800000000000000000, 0x40000008a80288088800000000000000000000)) (br 114 (k 4 6 0x26c48a960fe13a2b94626415cb9 0x4323 : ClosedState 279 (0x8000022008300050022000000800000000000000000, 0x40000008a802c8088800000000000000000000)) (br 78 (k 5 8 0x52465d4b14b57c4e48aa5e11a151564a5abe524670336518b122ca10ac8aca6a6559129a0b91b57d1e457 0x5234 : ClosedState 279 (0x8000022008300010022000040800000000000000000, 0x40000008ac02c8088800000000000000000000)) (k 3 4 0x1fc284574e454515 0x4443 : ClosedState 279 (0x8000022008300010022000000800000000000000000, 0x40000008ac02c8088840000000000000000000))))) (br 167 (br 43 (k 5 9 0x146bc9693554d04e8a91fa5f4b114652d3507eade53531 0x4443 : ClosedState 279 (0x8800022008300010020000000800000080000000000, 0x40000008a8028a088800000000000000000000)) (k 4 6 0x20c5084d4a9072b42b78de42c1872ce5d96f1bc77 0x4323 : ClosedState 279 (0x8800022008300010020000000800000000000000000, 0x40000008a8028a088800000000080000000000))) (br 177 (k 5 8 0x1622949d10b2a44bc589492d6458548b90868a96245ca2a25e7293227e524d1 0x4444 : ClosedState 279 (0x208000022008300010020000000800000000000000000, 0x800040000008a8028a088800000000000000000000)) (br 77 (k 5 11 0x4c42da1ca868f52049899303147a8e5204570de1ca454996cd7902b9026889a8ada962fe69cc996f5655d 0x5222 : ClosedState 279 (0x8000022008300010020000020800000000000000000, 0x200800040000008a8028a088800000000000000000000)) (k 5 8 0xbe90d18930e52410d65d2f19aca9a21aa264af86a9d252c65d2f5e41aa5d94b19a57d5d 0x4333 : ClosedState 279 (0x8000022008300010020000000800000000000000000, 0x200800040000008a8028a088820000000000000000000)))))) (br 179 (br 59 (k 5 7 0x97aa213a2a54d09914a2c54158c14d15dd70f7b0667cb78de57d4f 0x4223 : ClosedState 279 (0x800000022008300010020000000800800000000000000, 0x8000040000008a80288088800000000000000000000)) (br 43 (br 167 (k 5 9 0x534668306b195d535150c4869d892faf19fa3d4a6a621ea0b79975f5e33f541 0x4443 : ClosedState 279 (0x800800022008300010020000000800000080000000000, 0x8000040000008a80288088800000800000000000000)) (br 177 (k 5 8 0x15d6242ba61b4ea5869cc30b15754d0e529a434274355b50a919aca8f50c4ade5f4e578c2ba4e8e526541 0x4223 : ClosedState 279 (0xa00000022008300010020000000800000080000000000, 0x8800040000008a80288088800000800000000000000)) (br 97 (k 5 10 0xda7e8296504fd0369aaae94d1e4354a12742ac52ca3394504cd 0x4333 : ClosedState 279 (0x800000022008300010022000000800000080000000000, 0x208800040000008a80288088800000800000000000000)) (br 207 (k 4 5 0x5749c8a687aa72af85189d15d53429a7289d5044b 0x5234 : ClosedState 279 (0x8000000800000022008300010020000000800000080000000000, 0x208800040000008a8028a088800000800000000000000)) (k 5 8 0x14b1872ba52c4593a5c847c42a9a52ca0952132274bb 0x4333 : ClosedState 279 (0x800000022008300010020000000800000080000000000, 0x8000000208800040000008a8028a088800000800000000000000)))))) (k 5 9 0x21660cb78574c30c323e1bd4f15d06f58c53429a728cd4c54f6840dea7906d3865c8598653d5f 0x4223 : ClosedState 279 (0x800000022008300010020000000800000000000000000, 0x8000040000008a80288088800000800080000000000)))) (br 167 (k 4 7 0x1bc4d4d52822ba4547e88a8fd1bcaf9621fa454e9 0x4443 : ClosedState 279 (0x800022008300010020000000800000000000000000, 0x808000040000008a80288088800000000000000000000)) (k 5 7 0x13a2c4534a08a69492c474ac610d56caf99114d163454e90bb4bc9b 0x4223 : ClosedState 279 (0x22008300010020000000800000000000000000, 0x808800040000008a80288088800000000000000000000))))) (br 77 (br 160 (k 3 5 0x2a25dd3503e93a7a8e5 0x4223 : ClosedState 279 (0x10022008300010020000020000000000000000000, 0x40000008a80288088800800000000000000000)) (k 5 7 0x18a1fa314b11ca26a3d47e8e51bc534395352642ee58d590b9156a5852cab3355d 0x4335 : ClosedState 279 (0x22008300010020000020000000000000000000, 0x10040000008a80288088800800000000000000000))) (k 5 8 0x4d55f22ca082649d0531322b87a8c519a2825744c93a0b7ab257541394ab5dc2743c84e9624bd63 0x4226 : ClosedState 279 (0x22008300010020000000000000000000000000, 0x40000008a80288088820800000000000000000)))))
  have closed5 : ClosedState 279 (0x22008300000008000000000000000000000000, 0x40000008b902a2000000000000000000000000) :=
    (br 120 (br 102 (br 133 (k 5 7 0x2eab68b397532ab19fa0a0a626c92915d14eaca9a1460b93b4fd0af9592ccd51592be1622f4a74bd3d 0x4223 : ClosedState 279 (0x2200a301000048000000000000000000000000, 0x40000008b902a2000000000000000000000000)) (br 98 (k 2 2 0x52529 0x4323 : ClosedState 279 (0x2200830100004c000000000000000000000000, 0x40002008b902a2000000000000000000000000)) (br 126 (br 158 (k 5 9 0xb50ab504b358c29a57c4f9122e457c2c4b915619730661c6a96629d2958ced 0x4323 : ClosedState 279 (0x4022008341000048000000000000000000000000, 0x40002008b902a6000000000000000000000000)) (br 160 (k 5 10 0x4294e146166146b3858cba967204aeada949da2c628cbb8b396d69cd509b15a19714eb68a32ccc9 0x4333 : ClosedState 279 (0x10022008341000048000000000000000000000000, 0x4040002008b902a6000000000000000000000000)) (k 4 7 0x34eb1aba9493152c354b6842a6253d4d 0x5224 : ClosedState 279 (0x22008341000048000000000000000000000000, 0x14040002008b902a6000000000000000000000000)))) (br 77 (br 118 (k 5 10 0x12f17529a0c593eb6a7a83817167d4129a4bd6329625eaf82be9e94d27c5347b12912967d415b525 0x4223 : ClosedState 279 (0x22008301400048000020000000000000000000, 0x40002048b902a6000000000000000000000000)) (k 3 4 0x5345352514d57c41cbd 0x5223 : ClosedState 279 (0x22008301000048000020000000000000000000, 0x40002048f902a6000000000000000000000000))) (k 4 6 0xa796353429ab4a4a2d258cc59594f4d5 0x4334 : ClosedState 279 (0x22008301000048000000000000000000000000, 0x40002048b902a6000020000000000000000000)))))) (br 152 (br 110 (br 94 (k 5 7 0x1594d421c51a9a136315390b59952faa88caab25352f 0x4323 : ClosedState 279 (0x122008301004008400000000000000000000000, 0x40000008b902e2000000000000000000000000)) (k 5 8 0x10e28d87058c9961cb5a5ea882ce5ccba963265870a75ad4d 0x4333 : ClosedState 279 (0x122008301004008000000000000000000000000, 0x40000008b902e2400000000000000000000000))) (br 94 (k 5 9 0xba93d26d411351591634f49b29c90826a4da5e41c0aeaea58c9b5045c9fa4a94d 0x4223 : ClosedState 279 (0x122008301000008400000000000000000000000, 0x40000008b942e2000000000000000000000000)) (k 4 6 0xb1a8229a9a826a4c8b4a827e94a14d2b4c9 0x5225 : ClosedState 279 (0x122008301000008000000000000000000000000, 0x40000008b942e2400000000000000000000000)))) (br 167 (br 92 (k 3 4 0x125167192a08d9 0x4443 : ClosedState 279 (0x800022008301000008100000000000000000000000, 0x140000008b902e2000000000000000000000000)) (br 87 (k 4 7 0x9299229a4947e9512820a3284478c54d4d5 0x4333 : ClosedState 279 (0x800022008301000008008000000000000000000000, 0x140000008b902e2100000000000000000000000)) (k 5 8 0x6c8a094929a7687e8b69a26485352507eaa2a083d8a3312284478c54d4d5 0x4444 : ClosedState 279 (0x800022008301000008000000000000000000000000, 0x140000008b902e2108000000000000000000000)))) (br 172 (br 87 (k 5 8 0x28c9c9951355acdd1922ce29a4f55f075d5f2eeae9414d4272ae8bca9a15d57d3d42cd5 0x4223 : ClosedState 279 (0x10000022008301000008008000000000000000000000, 0x800140000008b902e2000000000000000000000000)) (k 3 5 0x282429365e8d1 0x4335 : ClosedState 279 (0x10000022008301000008000000000000000000000000, 0x800140000008b902e2008000000000000000000000))) (k 5 8 0x539414bcbd0504a5027a4dade43a4a7684954b02152526d41324d1 0x5234 : ClosedState 279 (0x22008301000008000000000000000000000000, 0x10800140000008b902e2000000000000000000000000)))))) (br 118 (br 102 (br 177 (br 164 (k 4 6 0x4db2e3d829c5a9362a416223cb531511 0x4334 : ClosedState 279 (0x200100022008300400048000000000000000000000000, 0x40000009b902a2000000000000000000000000)) (br 158 (br 84 (br 131 (k 1 1 0x12f 0x4444 : ClosedState 279 (0x200004022008b00400048001000000000000000000000, 0x100040000009b902a2000000000000000000000000)) (br 126 (k 5 8 0x165504af8b56e4504af8af96acc8a08ce2be10b2beb89416e4948a095f66479 0x5224 : ClosedState 279 (0x200004022008340400048001000000000000000000000, 0x100040000809b902a2000000000000000000000000)) (k 4 8 0x23c7903d92f20d9931657d250b12ce60511 0x4223 : ClosedState 279 (0x200004022008300400048001000000000000000000000, 0x100040000849b902a2000000000000000000000000)))) (k 5 8 0x30621c24a4dae257c17523d4121610e57cfd2e405391e59c102d3966a09fa57d29 0x4323 : ClosedState 279 (0x200004022008300400048000000000000000000000000, 0x100040000009b902a2001000000000000000000000))) (br 160 (br 174 (k 3 5 0x5d5c13f4888b9 0x4444 : ClosedState 279 (0x240010022008300400048000000000000000000000000, 0x104040000009b902a2000000000000000000000000)) (br 84 (k 5 7 0x528953f488965047819da72ccb390609b21c5e8ab62d25 0x4443 : ClosedState 279 (0x200010022008300400048001000000000000000000000, 0x40104040000009b902a2000000000000000000000000)) (k 5 10 0xb382cc5399211e09296d2ead3902598a74a4fd0b909297247823d291f49b 0x5224 : ClosedState 279 (0x200010022008300400048000000000000000000000000, 0x40104040000009b902a2001000000000000000000000)))) (k 5 8 0x24a57434eb0a52a589296518a1e4494315116e4648558b34a54d 0x5224 : ClosedState 279 (0x200000022008300400048000000000000000000000000, 0x114040000009b902a2000000000000000000000000))))) (br 167 (k 5 8 0x165494a685d56d0548c95bc14e26cc95d4fd5040a698abaa22a484455f1fa3155d 0x5245 : ClosedState 279 (0x800022008300400048000000000000000000000000, 0x200000040000009b902a2000000000000000000000000)) (br 187 (br 160 (k 5 9 0x17504da4a35426cfd1f45b45bcada4a444548ba8673f42924e97567cb3028cb33f55d 0x4223 : ClosedState 279 (0x80000010022008300400048000000000000000000000000, 0x200800040000009b902a2000000000000000000000000)) (k 4 5 0x6658149456d290afa5e5d42cc5d4c544549 0x4333 : ClosedState 279 (0x80000000022008300400048000000000000000000000000, 0x200810040000009b902a2000000000000000000000000))) (br 165 (k 5 7 0x831262be505751922eaa485850714918a889751aa49599 0x4444 : ClosedState 279 (0x200022008300400048000000000000000000000000, 0x80200800040000009b902a2000000000000000000000000)) (br 160 (k 4 5 0xbaac2b78bab3e094aea7e861cb33555d 0x4323 : ClosedState 279 (0x10022008300400048000000000000000000000000, 0x80200a00040000009b902a2000000000000000000000000)) (br 158 (k 5 8 0x316b795d0beade5742e4a48ca25e5ab0e19957c1993f4b51aaae8f216a1e44a4a4b3e62d75 0x4335 : ClosedState 279 (0x4022008300400048000000000000000000000000, 0x80200a10040000009b902a2000000000000000000000000)) (k 5 7 0x1750af8a761cbaa5e0b996718a51b0e0bd292315295d54d 0x5224 : ClosedState 279 (0x22008300400048000000000000000000000000, 0x80200a14040000009b902a2000000000000000000000000)))))))) (br 92 (k 5 7 0x13d097aa2504a50fd2820b3324b8862c87505514942c292843a825754f 0x4443 : ClosedState 279 (0x22008300400008100000000000000000000000, 0x40000009b902e2000000000000000000000000)) (k 4 7 0x28d21534051a82a8a4a444d1053499624d5 0x5225 : ClosedState 279 (0x22008300400008000000000000000000000000, 0x40000009b902e2100000000000000000000000)))) (br 152 (k 5 9 0x519a75bcb1b0e4c8c5ad60b996761c9915130236454ad6a695b 0x4335 : ClosedState 279 (0x122008300000008000000000000000000000000, 0x40000009f902a2000000000000000000000000)) (br 102 (k 3 4 0xa71426493d 0x5234 : ClosedState 279 (0x22008300000048000000000000000000000000, 0x140000009f902a2000000000000000000000000)) (br 100 (k 5 7 0x14d14b17e2a2264ba9469a843830e47d89264a307b051a1a59d750a30f659d5d534af 0x4335 : ClosedState 279 (0x22008300000018000000000000000000000000, 0x140000009f902e2000000000000000000000000)) (k 4 7 0x1890306448c4932a8a6a534a5 0x4666 : ClosedState 279 (0x22008300000008000000000000000000000000, 0x140000009f902f2000000000000000000000000)))))))
  have closed6 : ClosedState 279 (0x22008301004002000000000000000000000000, 0x40000008ed02a0000000000000000000000000) :=
    (br 83 (br 154 (br 76 (br 172 (k 5 8 0xab96f1070a517565d2f654a78336ceaae53cbf84eade2ea2c44e4a365d6b 0x4444 : ClosedState 279 (0x10000422008301004002000810000000000000000000, 0x40000008ed02a0000000000000000000000000)) (br 167 (k 4 5 0x16b16b62c2d64389f5d455d4b 0x4666 : ClosedState 279 (0x800422008301004002000810000000000000000000, 0x10000040000008ed02a0000000000000000000000000)) (br 152 (k 5 7 0x14d0a894d28d7515d29a9e8ab94d52c2deab8c496b2f62d65bd955442fe295895352f 0x5223 : ClosedState 279 (0x522008301004002000810000000000000000000, 0x10800040000008ed02a0000000000000000000000000)) (k 5 9 0xa694b14b0fd29a9e85cd571611892c2a696f27a545874bd63 0x5222 : ClosedState 279 (0x422008301004002000810000000000000000000, 0x10800140000008ed02a0000000000000000000000000))))) (br 94 (k 4 6 0x14d043ad6608ba8c141d59051ada56539 0x4333 : ClosedState 279 (0x422008301004002400800000000000000000000, 0x40000008ed02a0000010000000000000000000)) (br 166 (k 5 9 0xbf96352c262b997f4bcd9272102624a30312565315ecb08ea2fe3498209d2a25d5572d631507 0x5234 : ClosedState 279 (0x400422008301004002000800000000000000000000, 0x40000008ed02a0400010000000000000000000)) (br 67 (k 5 7 0x5649c93a2c4a30a141c524ab9590ea292564a79575c4c1 0x4323 : ClosedState 279 (0x422008301004002000800080000000000000000, 0x400040000008ed02a0400010000000000000000000)) (k 5 6 0x60a9217541c60ab2050ab283828c52ab20a35d5494bd95 0x4443 : ClosedState 279 (0x422008301004002000800000000000000000000, 0x400040000008ed02a0400010080000000000000000)))))) (br 166 (br 98 (k 2 3 0x3649c8a3 0x5224 : ClosedState 279 (0x400022008301004006000800000000000000000000, 0x440000008ed02a0000000000000000000000000)) (br 122 (k 4 5 0x5996708d1fa625311892b25b539 0x4223 : ClosedState 279 (0x400022008305004002000800000000000000000000, 0x440000008ed02a4000000000000000000000000)) (br 82 (k 5 8 0x4ca6242c4e4fd0ad2358d09c9fa29e4bca59392b246b5615923551 0x4223 : ClosedState 279 (0x400022008301004002000c00000000000000000000, 0x44000000ced02a4000000000000000000000000)) (k 5 8 0x15128d590acaa203c8a326c994c4b38a7886ab21732feac8b5a72525311d575 0x4323 : ClosedState 279 (0x400022008301004002000800000000000000000000, 0x44000000ced02a4000400000000000000000000))))) (br 172 (k 5 9 0x2345e8469322165444f452975216544994bc4e49e84e4f52a22948d41c4f4c1 0x4334 : ClosedState 279 (0x10000022008301004002000800000000000000000000, 0x400440000008ed02a0000000000000000000000000)) (k 4 6 0x2922649c8bd5f420e3f4b0a7a52571 0x4333 : ClosedState 279 (0x22008301004002000800000000000000000000, 0x10400440000008ed02a0000000000000000000000000))))) (br 131 (br 154 (br 67 (k 5 7 0x26c2b2b7b163585d5ab2b262c13aa8ade3e8bb96b13d31227aacade6aca1 0x4444 : ClosedState 279 (0x422008b01004002000000080000000000000000, 0x40000008ed02a0000800000000000000000000)) (k 5 10 0xa89594ec2756b0afaa2654cb83155728c17b655594bc2eaafa7a4f96f04f4a1564c7 0x4223 : ClosedState 279 (0x422008b01004002000000000000000000000000, 0x40000008ed02a0000800080000000000000000))) (br 158 (k 5 8 0x1955646b029a4c9fa65d6315913e1712ea5894d21d5f28424c574ac95132a438564bb2bd67 0x5224 : ClosedState 279 (0x4022008b01004002000000000000000000000000, 0x440000008ed02a0000800000000000000000000)) (k 5 7 0x5b42355953404d97a2355d56459c6ad6d16d4ec5fd5953539 0x4443 : ClosedState 279 (0x22008b01004002000000000000000000000000, 0x4440000008ed02a0000800000000000000000000)))) (br 99 (br 77 (k 5 9 0x52d512624e4ac85e83aa9a9eb4e0fd5bca301b2caa9a5449eac62c65bd311955652f 0x4323 : ClosedState 279 (0x2200830100400a000020000000000000000000, 0x40000808ed02a0000800000000000000000000)) (br 47 (k 5 6 0x2162de3d8264fd0bb2de9a8a697742ca30fd26a14f4d56f13129a5250b13965d6b 0x5223 : ClosedState 279 (0x2200830100400a000000000000800000000000, 0x40000808ed02a0000820000000000000000000)) (k 4 6 0x1390af9266a93519c0a89fa4e59724c7b 0x4323 : ClosedState 279 (0x2200830100400a000000000000000000000000, 0x40000808ed02a0000820000000800000000000)))) (br 67 (br 154 (br 171 (k 5 7 0x32a2cc518564ba98228d5109791a14251b4213109b53c992da13129e4cb125656f 0x4333 : ClosedState 279 (0x8000422008301004002000000080000000000000000, 0x40000808ed02a8000800000000000000000000)) (br 195 (k 5 6 0xb09390a8aea2de51ad61515ac28d4f2c6dd82d6a894d4c42a25349958d2f 0x4223 : ClosedState 279 (0x8000000000422008301004002000000080000000000000000, 0x8000040000808ed02a8000800000000000000000000)) (k 4 8 0x14f2ba4e4609636ec5bd6b14b2926552f 0x4335 : ClosedState 279 (0x422008301004002000000080000000000000000, 0x8000008000040000808ed02a8000800000000000000000000)))) (br 90 (k 4 6 0x13906247e9464d96215f4e4bd 0x4444 : ClosedState 279 (0x22008301004002040000080000000000000000, 0x440000808ed02a8000800000000000000000000)) (br 122 (k 5 7 0x4ca7a4c4a493905bcbab2a978c15640a32044cb1216b2dac39674e54d 0x5223 : ClosedState 279 (0x22008305004002000000080000000000000000, 0x440000808ed02a8040800000000000000000000)) (k 5 7 0x14226c4e4ad02b4811592654d09c9365e8ac84d93d2c4564bd1d575 0x4223 : ClosedState 279 (0x22008301004002000000080000000000000000, 0x44000080ced02a8040800000000000000000000))))) (br 79 (br 171 (br 35 (br 202 (k 4 5 0x2b21aa90813a4ca5e3f535 0x4334 : ClosedState 279 (0x400000008000022008301004002000080000000000800000000, 0x40000808ed02a8000800080000000000000000)) (k 5 9 0xb6a162d61d34d58f32e13b4d5af1354c4629460cba6a5354b1594bc354cb96f4848d 0x5225 : ClosedState 279 (0x8000022008301004002000080000000000800000000, 0x400000000000040000808ed02a8000800080000000000000000))) (k 5 8 0x61d0b2de0fe24cb7b5e136a789a89d19a2624d813a97a6aca8a365c0d5132ca8a317c57 0x4323 : ClosedState 279 (0x8000022008301004002000080000000000000000000, 0x40000808ed02a8000800080000000800000000))) (k 2 2 0x4d8a3 0x4334 : ClosedState 279 (0x22008301004002000080000000000000000000, 0x8000040000808ed02a8000800080000000000000000))) (k 4 5 0x264518fe15c28c3585989319d67 0x5223 : ClosedState 279 (0x22008301004002000000000000000000000000, 0x40000808ed02a8000880080000000000000000)))))))
  have closed7 : ClosedState 279 (0x22008300040002000008000000000000000000, 0x40000008a802a0080000080000000000000000) :=
    (br 203 (br 77 (br 136 (k 5 8 0x7b2c4acac62b29d8bf9a72daa5834ea59564ed7d0aca964ed29 0x5224 : ClosedState 279 (0x800000000000022018300040002000028000000000000000000, 0x40000008a802a0080000080000000000000000)) (br 126 (k 5 7 0x2c45ea9eba93d16d1565945a4bc8b123e5e8c49574a54b 0x4443 : ClosedState 279 (0x800000000000022008340040002000028000000000000000000, 0x40010008a802a0080000080000000000000000)) (br 146 (br 165 (k 5 8 0x2e4558d38f61cb3163124a5a357c8f0b6af266cd395705d1592d25891e28c57 0x4334 : ClosedState 279 (0x800000000200026008300040002000028000000000000000000, 0x40010048a802a0080000080000000000000000)) (k 4 6 0x316ba8acaae5440b123d635040fa14169c8f58d3d 0x4333 : ClosedState 279 (0x800000000000026008300040002000028000000000000000000, 0x200040010048a802a0080000080000000000000000))) (k 3 3 0xbd27615957d29 0x5234 : ClosedState 279 (0x800000000000022008300040002000028000000000000000000, 0x44010048a802a0080000080000000000000000))))) (br 89 (br 151 (k 5 9 0xbe8d555d350b6abe5653d2821513f4558fe52c2925445c8d55ec93 0x4323 : ClosedState 279 (0x8000000000000a2008300040002020008000000000000000000, 0x40000008a802a0080020080000000000000000)) (k 5 7 0x15f1352e41e4f107126a5fc4ed573545d459cafaa226aab84a449af25054b3f425419c4796252d11 0x4223 : ClosedState 279 (0x800000000000022008300040002020008000000000000000000, 0xc0000008a802a0080020080000000000000000))) (br 47 (br 92 (br 126 (k 4 8 0x5a4a789aaae26a4a54b1892fa63c9d95f2ae4bd51 0x4443 : ClosedState 279 (0x800000000000022008340040002100008000000800000000000, 0x40000008a802a00a0020080000000000000000)) (k 5 7 0x4789a93225e27a859aa21654452c948bd28c21a2e8a326425e57c7f23d25 0x5222 : ClosedState 279 (0x800000000000022008300040002100008000000800000000000, 0x40000048a802a00a0020080000000000000000))) (k 5 8 0x14625e3f4788af8a594928297afa47825e5591f146468559fa0a0a4a444572a4d1 0x4323 : ClosedState 279 (0x800000000000022008300040002000008000000800000000000, 0x40000008a802a01a0020080000000000000000))) (br 71 (br 151 (k 5 9 0x15157c5f46cc7b55c156b68c505f53555c62c132d99ef5f4afa967a8862be0b69756cd3555d0b 0x4323 : ClosedState 279 (0x8000000000000a2008300040002000008800000000000000000, 0x40000008a802a00a0020080000800000000000)) (br 175 (k 5 7 0xa596d2b217f4d4d507aa6a4a49e9fa1592c42dad39570acb4e55c5752c5b4ac97f4f525 0x4443 : ClosedState 279 (0x800000080000022008300040002000008800000000000000000, 0xc0000008a802a00a0020080000800000000000)) (br 211 (k 5 9 0xa7858a920fd5d4a896d52c59d3d09eadabe870c624baa96545670baa4a4456350409e9722c5251fd59 0x5222 : ClosedState 279 (0x80800000000000022008300040002000008800000000000000000, 0x800000c0000008a802a00a0020080000800000000000)) (k 5 7 0xe23152514f3f4430710a598a929110b296953cfd15dd7 0x5234 : ClosedState 279 (0x800000000000022008300040002000008800000000000000000, 0x800000000800000c0000008a802a00a0020080000800000000000))))) (k 2 3 0x2527e8d5 0x4335 : ClosedState 279 (0x800000000000022008300040002000008000000000000000000, 0x40000008a802a00a0020880000800000000000)))))) (br 143 (k 5 9 0x4c4a086a85fa1a2c657d29535670644fd5f44d4d504d4c10cd9a3534c49773f5314a557 0x5245 : ClosedState 279 (0x22808300040002000008000000000000000000, 0x800000000000040000008a802a0080000080000000000000000)) (br 133 (br 171 (br 148 (k 3 4 0xb39910479662e559 0x4223 : ClosedState 279 (0x800003200a300040002000008000000000000000000, 0x800000000000040800008a802a0080000080000000000000000)) (k 5 11 0x29abe8336478d5534a7a4a1592dada8b691e66cc797718f2e6e080d52cd7b2ee5cd2f146ce8478a331535 0x5234 : ClosedState 279 (0x800002200a300040002000008000000000000000000, 0x800000000000050800008a802a0080000080000000000000000))) (br 179 (br 71 (br 160 (k 5 7 0x3721fa535cf0bea9a4a4d385657b2c6979620b14bcb9 0x5222 : ClosedState 279 (0x80001002200a300040002000008800000000000000000, 0x800000008000040800008a802a0080000080000000000000000)) (k 5 11 0x5a4ac9795f458ccda52a682c5892da604a89632ba3b434ec58d3b36928af9592e53d 0x5224 : ClosedState 279 (0x80000002200a300040002000008800000000000000000, 0x800000008010040800008a802a0080000080000000000000000))) (k 5 8 0x27a504bba5e5c827a5055d2a22824f5bb19c2b2b485a57d53462c6a8b90b95b5514bcb3 0x5222 : ClosedState 279 (0x80000002200a300040002000008000000000000000000, 0x800000008000040800008a802a0080000880000000000000000))) (k 5 10 0x27a5b55f0494b11754f40b12da5ca825452f23d630a30c68a6962b195f23d4f051a9e4bd77 0x4323 : ClosedState 279 (0x2200a300040002000008000000000000000000, 0x800000808000040800008a802a0080000080000000000000000)))) (br 213 (br 211 (br 63 (k 5 9 0x29a53c8f57c23c29a504a791e2fd25222b1853c8f12f2fd51 0x5222 : ClosedState 279 (0x280000000000000022008300040002000008008000000000000000, 0x800000000000040802008a802a0080000080000000000000000)) (k 4 7 0x52c790e2238bb8ce296bf8544d51fa28cbf 0x3223 : ClosedState 279 (0x280000000000000022008300040002000008000000000000000000, 0x800000000000040802008a802a0080000088000000000000000))) (k 3 3 0x1494bc17c3b 0x4226 : ClosedState 279 (0x200000000000000022008300040002000008000000000000000000, 0x80800000000000040802008a802a0080000080000000000000000))) (br 233 (br 63 (br 171 (k 4 6 0x23d11047a9a929495f4494f1 0x4223 : ClosedState 279 (0x20000000000000008000022008300040002000008008000000000000000, 0x200800000000000040802008a802a0080000080000000000000000)) (br 211 (br 177 (k 5 9 0x9e9725447b23c2da16d2e4a88f60b94f4a7936478bf49426d11 0x4443 : ClosedState 279 (0x20000080000000200000022008300040002000008008000000000000000, 0x200800000008000040802008a802a0080000080000000000000000)) (k 5 7 0x2ce57c31647a9e2b22e6a691105cace4eca79faae82fd670a353d51 0x5224 : ClosedState 279 (0x20000080000000000000022008300040002000008008000000000000000, 0x200800000208000040802008a802a0080000080000000000000000))) (k 3 6 0x53c3162ad2f1461ed67 0x4334 : ClosedState 279 (0x20000000000000000000022008300040002000008008000000000000000, 0x280800000008000040802008a802a0080000080000000000000000)))) (k 4 9 0xa304a4711fa4e8b917728c9797e05358cb3 0x5245 : ClosedState 279 (0x20000000000000000000022008300040002000008000000000000000000, 0x200800000000000040802008a802a0080000088000000000000000))) (k 5 7 0x14b14b5fcab9511a70d50ecab8b1a5e0aba9acd859cab94d66c3b28cbf 0x4223 : ClosedState 279 (0x22008300040002000008000000000000000000, 0x20000200800000000000040802008a802a0080000080000000000000000)))))))
  have closed8 : ClosedState 279 (0x22008300000020000000000000000000000000, 0x40000009bd0280000000000000000000000000) :=
    (br 110 (br 122 (br 106 (k 5 11 0x5992106255f26aae82944882be60c795ac4c91ab39774e417d23567484af 0x4333 : ClosedState 279 (0x22008304004420000000000000000000000000, 0x40000009bd0280000000000000000000000000)) (br 183 (k 5 8 0x7e94eb3a7a53c14e59a6a17753c264baaae1fa53a622620264afa6aab93e0ea264a730c9d 0x5225 : ClosedState 279 (0x8000000022008304004020000000000000000000000000, 0x40000009bd0680000000000000000000000000)) (k 4 6 0x14a1352642ea5993152457cca899564c3 0x4323 : ClosedState 279 (0x22008304004020000000000000000000000000, 0x8000000040000009bd0680000000000000000000000000)))) (br 124 (br 106 (k 4 5 0x57d6b16a26a4854f09a9462bcc3 0x4223 : ClosedState 279 (0x22008310004420000000000000000000000000, 0x4000000dbd0280000000000000000000000000)) (k 5 8 0xba8b3975146a8a6216730c175544a74c53d05f9861866c8ba8c309915298aa29a82cc6296730d61 0x4333 : ClosedState 279 (0x22008310004020000000000000000000000000, 0x4000000dbd0680000000000000000000000000))) (br 152 (k 4 8 0xa6ad6638a72950b02ea4f5713649c93a434c3 0x4334 : ClosedState 279 (0x122008300004020000000000000000000000000, 0x4000001dbd0280000000000000000000000000)) (br 167 (k 5 8 0x2ce6a8c72946194d0af4540ee31c7d04e8d518e528c347d35 0x4335 : ClosedState 279 (0x800022008300004020000000000000000000000000, 0x14000001dbd0280000000000000000000000000)) (k 5 9 0x31253a1aa6832aabaea52d3527ab1805194e86a9a6486a835585535395b4c3 0x5224 : ClosedState 279 (0x22008300004020000000000000000000000000, 0x80014000001dbd0280000000000000000000000000)))))) (br 122 (br 106 (br 91 (br 177 (br 144 (k 2 3 0x9d2cd5f 0x4335 : ClosedState 279 (0x200000023008304000420080000000000000000000000, 0x40000009bd4280000000000000000000000000)) (br 158 (k 5 7 0x1122deac8b782eacba825a47d674274ad8275415bcb3 0x4443 : ClosedState 279 (0x200004022008304000420080000000000000000000000, 0x41000009bd4280000000000000000000000000)) (k 4 7 0x2d2a685792f1970ab1065984291e66a821794bd35 0x4333 : ClosedState 279 (0x200000022008304000420080000000000000000000000, 0x4041000009bd4280000000000000000000000000)))) (k 5 6 0x13909757ca68588ac88f334af0335592b6a085049d4e577 0x5224 : ClosedState 279 (0x22008304000420080000000000000000000000, 0x200000040000009bd4280000000000000000000000000))) (br 87 (br 131 (k 4 5 0x2da2827e9351350a68c6b39761fa3155b 0x4333 : ClosedState 279 (0x22008b04000420008000000000000000000000, 0x40000009bd4280080000000000000000000000)) (br 179 (br 173 (k 4 6 0x139169272af91a314177574b4a824e4fd 0x5222 : ClosedState 279 (0x820000022008304000420008000000000000000000000, 0x40000809bd4280080000000000000000000000)) (k 5 8 0x9c921234628324519695049c9fa07922c3d829e46abe3f4458ae15f1e45885753d2824e45718cbb 0x4223 : ClosedState 279 (0x800000022008304000420008000000000000000000000, 0x20000040000809bd4280080000000000000000000000))) (k 5 10 0x14f3069a94127aae856d4127a7e82655f15b28c5ac2ad5f2b63ca7227a53d2110b1351795043153915d77 0x4335 : ClosedState 279 (0x22008304000420008000000000000000000000, 0x800000040000809bd4280080000000000000000000000)))) (br 75 (br 126 (k 5 8 0x9f856d672963c8c195b07928c17a5f4d3aeea5a82057c9d5dd4b4d42eab38b495d282cf8af96730d3d 0x4443 : ClosedState 279 (0x22008344000420000008000000000000000000, 0x40000009bd4280088000000000000000000000)) (br 133 (k 4 4 0xa68aea6a4f456c30d571795dd39 0x4223 : ClosedState 279 (0x2200a304000420000008000000000000000000, 0x40000049bd4280088000000000000000000000)) (br 154 (k 5 7 0xbb94f2c655c29e28da72ee03c93aac8a32ed5d05b4bc986cb84c8ab5dd39 0x4444 : ClosedState 279 (0x422008304000420000008000000000000000000, 0x40002049bd4280088000000000000000000000)) (k 5 8 0x1e5390b184e9869e94f29a0791869c8a7a4246abe16952c32e619774e4c5 0x5245 : ClosedState 279 (0x22008304000420000008000000000000000000, 0x440002049bd4280088000000000000000000000))))) (br 71 (br 171 (k 5 6 0x1764bc6684eac61894d46692153c4e42424693a334c3 0x4223 : ClosedState 279 (0x8000022008304000420000000800000000000000000, 0x40000009bd4280088008000000000000000000)) (k 5 9 0x274b48a32ea4854f2c60cd13a17658c4e91a09d0b11e5412727e89c98a2b85753d42d67 0x4323 : ClosedState 279 (0x22008304000420000000800000000000000000, 0x8000040000009bd4280088008000000000000000000))) (br 171 (k 4 5 0x2d22b29c94f13948456535 0x5223 : ClosedState 279 (0x8000022008304000420000000000000000000000000, 0x40000009bd4280088008800000000000000000)) (k 5 8 0x3f49a8be14d5e462975242a78bc9590b7a6a17953cfd5049f85e4574e57713515f4f507 0x3223 : ClosedState 279 (0x22008304000420000000000000000000000000, 0x8000040000009bd4280088008800000000000000000))))))) (br 183 (br 91 (k 4 5 0x5cc58c274645633354105993130d3d 0x5245 : ClosedState 279 (0x8000000022008304000020080000000000000000000000, 0x40000009bd4680000000000000000000000000)) (k 5 9 0x6692f5dcab93e29e28253cab04d56316352ca79566481fc4e9320ae9594c49b2961fcab30ca7 0x5223 : ClosedState 279 (0x8000000022008304000020000000000000000000000000, 0x40000009bd4680080000000000000000000000))) (br 204 (br 85 (br 83 (k 4 8 0x2eaa09492960fd58cb314159ca78595492964d4c5 0x5222 : ClosedState 279 (0x1000000000000022008304000020002800000000000000000000, 0x8000000040000009bd4680000000000000000000000000)) (k 5 9 0x56466aee14159c2824e8fd14b1669eb2e2ba274468fd60c2eaae8fd25e8592e2924f4b7 0x5223 : ClosedState 279 (0x1000000000000022008304000020002000000000000000000000, 0x8000000040000009bd4680000800000000000000000000))) (k 3 5 0xa59412ba4f4c3 0x5234 : ClosedState 279 (0x1000000000000022008304000020000000000000000000000000, 0x8000000040000009bd4680002000000000000000000000))) (k 3 5 0xbaa825749e935 0x5227 : ClosedState 279 (0x22008304000020000000000000000000000000, 0x1000008000000040000009bd4680000000000000000000000000))))) (k 5 10 0x2cd3d0b3262052cad27ab7a6230d350a50b718a66a2a5584b816eb1a7a61830d3d334d5 0x5224 : ClosedState 279 (0x22008300000020000000000000000000000000, 0x4000000dbd4280000000000000000000000000))))
  have closed9 : ClosedState 279 (0x22008300100020000000000000000000000000, 0x40000008ad0280000000000000000000000000) :=
    (br 152 (br 126 (br 94 (k 5 8 0x29a0c72dec28c529a18e0c513eba95125d7d53c2d4448ba94a26d41 0x5222 : ClosedState 279 (0x122008340100020400000000000000000000000, 0x40000008ad0280000000000000000000000000)) (k 5 6 0x9c96a5442fa1dcb153c5d426cb5054afa5a45d56f29541 0x4334 : ClosedState 279 (0x122008340100020000000000000000000000000, 0x40000008ad0280400000000000000000000000))) (br 158 (k 5 7 0x2f412e2dc63ab60b74e5592d42c65b82cebaac65e8ba859c5b98742d632d541 0x4443 : ClosedState 279 (0x4122008300100020000000000000000000000000, 0x40000048ad0280000000000000000000000000)) (k 5 7 0xc70ba93a31c16e53d0b33431c4d816e85ac6b585d57d0c93c54f3154d 0x4335 : ClosedState 279 (0x122008300100020000000000000000000000000, 0x4040000048ad0280000000000000000000000000)))) (br 102 (br 167 (k 5 7 0x6a83547c91eb3824ab3a160fd2048f12529a3f46c93e338af8c515f0811ec4f97a354c7 0x4333 : ClosedState 279 (0x800022008300100060000000000000000000000000, 0x140000008ad0280000000000000000000000000)) (br 177 (br 160 (br 91 (k 5 11 0x524b08ba826c52aea635972c29e8fd2ca31a5c4ad9914942eac88c88a92e2b78baac2524d9 0x5222 : ClosedState 279 (0x200010022008300100060080000000000000000000000, 0x800140000008ad0280000000000000000000000000)) (k 4 7 0xc697a63826c478b50428c25598e7e90b 0x4334 : ClosedState 279 (0x200010022008300100060000000000000000000000000, 0x800140000008ad0280080000000000000000000000))) (br 146 (k 5 10 0x31c2ca564c72f46a82dd654fc35457c6a85d4ca9872045e9365b8558bd1aa63a7a18a42d4d 0x5234 : ClosedState 279 (0x200000026008300100060000000000000000000000000, 0x810140000008ad0280000000000000000000000000)) (k 5 7 0x8a96e18ea694914904da7a1fcb705e8ab1aa9e94931cb5 0x5223 : ClosedState 279 (0x200000022008300100060000000000000000000000000, 0x810144000008ad0280000000000000000000000000)))) (br 187 (k 5 9 0x14905253f2dc6396a52c0ba89d27c5d4c72f46aa9692816f2749f96965d252ea3f541 0x5224 : ClosedState 279 (0x80000000022008300100060000000000000000000000000, 0x200800140000008ad0280000000000000000000000000)) (k 4 5 0xab8c715742c5b82dd410baabe2ae5d4b74949b 0x4223 : ClosedState 279 (0x22008300100060000000000000000000000000, 0x80200800140000008ad0280000000000000000000000000))))) (br 92 (br 172 (br 134 (k 5 7 0x5049eb121814949f93d57c0ab18e428b19751364e97a2dd51 0x4333 : ClosedState 279 (0x1000002200c300100020100000000000000000000000, 0x140000008ad02c0000000000000000000000000)) (br 138 (k 3 4 0x2a253d7d0b196e2d53d 0x4333 : ClosedState 279 (0x10000022048300100020100000000000000000000000, 0x140004008ad02c0000000000000000000000000)) (br 146 (br 94 (k 4 7 0x5b9672e63064b93aa882fa4eabe54539 0x4444 : ClosedState 279 (0x10000026008300100020500000000000000000000000, 0x140044008ad02c0000000000000000000000000)) (k 5 8 0xb51822be9cafa2ce33eaf96f2a22dc56caf85bade4d88595f05b94a3555158d3d 0x4443 : ClosedState 279 (0x10000026008300100020100000000000000000000000, 0x140044008ad02c0400000000000000000000000))) (k 4 5 0x57d6325c638b485bcbd54541 0x4223 : ClosedState 279 (0x10000022008300100020100000000000000000000000, 0x144044008ad02c0000000000000000000000000))))) (br 167 (k 5 9 0x12ea8a2a18932a649ad17a3545f4b8ad21695f4544bd50525 0x4444 : ClosedState 279 (0x800022008300100020100000000000000000000000, 0x10000140000008ad02c0000000000000000000000000)) (br 158 (br 160 (k 5 6 0x3c45aa160f917aba864cbab6ab4b2e0c78cbb064b97a35551 0x4444 : ClosedState 279 (0x14022008300100020100000000000000000000000, 0x10800140000008ad02c0000000000000000000000000)) (k 5 8 0x478c70ab0a51628585c49b1625b85f569063ae2a897a3552515f03b97d2950b1aa31cb5 0x4223 : ClosedState 279 (0x4022008300100020100000000000000000000000, 0x10810140000008ad02c0000000000000000000000000))) (k 5 8 0x995f42f5250beaa24a42fab4a4aa58c285ba4a9f84346d431c4baa25d4bd05ead25d57d49541 0x4323 : ClosedState 279 (0x22008300100020100000000000000000000000, 0x10804140000008ad02c0000000000000000000000000))))) (br 106 (k 5 9 0x22a141634bea4a0c53642c64b90b17530eaf8b395730ec88478b192ec4a425a54d 0x5223 : ClosedState 279 (0x22008300100420000000000000000000000000, 0x140000008ad02c0100000000000000000000000)) (k 5 9 0x63417a47859cab91e1755049d0304ab13a4b97a929155f43f42f52504e88f17aba9cd16710b1dd255056f 0x5234 : ClosedState 279 (0x22008300100020000000000000000000000000, 0x140000008ad06c0100000000000000000000000))))))
  have closed10 : ClosedState 279 (0x22008300010020000800000000000000000000, 0x40000008a80288080000000000000000000000) :=
    (br 134 (br 87 (br 179 (k 5 10 0x2954127e282b087e91511528c18c2146f032a528851ec45b662b8f2a683128aa9a5052f 0x5222 : ClosedState 279 (0x80000002200c300010020008800000000000000000000, 0x40000008a80288080000000000000000000000)) (k 4 7 0x37ab252c1462c54d01bd4d2c466ac654587 0x4323 : ClosedState 279 (0x2200c300010020008800000000000000000000, 0x800000040000008a80288080000000000000000000000))) (br 76 (k 5 8 0x55c1e54b36428cb3aa20f22f2978c313f26d590a8a2a26a26a654565152ba3c9b227563 0x5223 : ClosedState 279 (0x2200c300010020000810000000000000000000, 0x40000008a80288088000000000000000000000)) (br 98 (k 5 7 0x4bc66aae5bc6189795d19a13a334c35b42966185352f12f1e4d916233563 0x5225 : ClosedState 279 (0x2200c300010024000800000000000000000000, 0x40000008a80288088010000000000000000000)) (br 177 (k 5 7 0x12f5342c466b4e2a2cb85489d08513a334b488d52da1 0x4323 : ClosedState 279 (0x20000002200c300010020000800000000000000000000, 0x40000008a8028c088010000000000000000000)) (k 5 7 0x14b55cc38cb8a095159c5e5571572a261c9b6cc1462044ea9659cc3 0x4333 : ClosedState 279 (0x2200c300010020000800000000000000000000, 0x200000040000008a8028c088010000000000000000000)))))) (br 148 (br 154 (k 4 5 0xab8bca962b29c858c57afe55d5d 0x4323 : ClosedState 279 (0x432008300010020000800000000000000000000, 0x40004008a80288080000000000000000000000)) (br 126 (k 5 9 0xb695ea695d1463341629f858d7952d8521416333458a9a52ca5 0x4443 : ClosedState 279 (0x32008340010020000800000000000000000000, 0x440004008a80288080000000000000000000000)) (k 5 6 0x2c6ae8b19492d25289c82bc4d93aae80ae668669672755d58cc5 0x4444 : ClosedState 279 (0x32008300010020000800000000000000000000, 0x440004048a80288080000000000000000000000)))) (br 176 (br 138 (br 78 (k 4 5 0x31e2da30c52d8915c624ac86297958d2f 0x5234 : ClosedState 279 (0x100000022048300010020000840000000000000000000, 0x50004008a80288080000000000000000000000)) (k 5 7 0x3340f252d63314d912213553c9795d059c8d2bd890b11222646288d30c8f 0x4334 : ClosedState 279 (0x100000022048300010020000800000000000000000000, 0x50004008a80288080040000000000000000000))) (k 5 6 0xc506698aa680ab50485654fd051b0615158cc0a5e56535 0x4443 : ClosedState 279 (0x100000022008300010020000800000000000000000000, 0x50044008a80288080000000000000000000000))) (br 190 (br 78 (br 199 (k 4 5 0x15727251858d4d282b382f27e9394c54b 0x4334 : ClosedState 279 (0x80400000000022008300010020000840000000000000000000, 0x100000050004008a80288080000000000000000000000)) (br 43 (br 211 (k 5 6 0x548a594d2823c85754b0a5a92564a326c3f42043148d28c3c8ac9493354f 0x5234 : ClosedState 279 (0x80000400000000022008300010020000840000000080000000000, 0x80000100000050004008a80288080000000000000000000000)) (k 5 6 0x4c4dd0c528cb18ae8a7aae5bcb1a9608a8f25755915d524cd 0x4333 : ClosedState 279 (0x400000000022008300010020000840000000080000000000, 0x80080000100000050004008a80288080000000000000000000000))) (k 5 6 0x19729e29e30ca32c633419aa48690aeb124c83d91530da7 0x3223 : ClosedState 279 (0x400000000022008300010020000840000000000000000000, 0x80000100000050004008a80288080000000000080000000000)))) (br 85 (k 3 4 0x29a574a0949 0x5245 : ClosedState 279 (0x400000000022008300010020002800000000000000000000, 0x100000050004008a80288080040000000000000000000)) (br 71 (br 55 (k 4 9 0x1ea294628fd079146c38519151faa8a9e18a61963 0x4444 : ClosedState 279 (0x400000000022008300010020000800800080000000000000, 0x100000050004008a80288082040000000000000000000)) (k 5 7 0xb18af0af116328b1b4e19a18a29a668fd1e422a3f4534b199aa78af23457 0x5224 : ClosedState 279 (0x400000000022008300010020000800800000000000000000, 0x100000050004008a80288082040000080000000000000))) (k 2 3 0xfd28d35 0x4443 : ClosedState 279 (0x400000000022008300010020000800000000000000000000, 0x100000050004008a80288082040800000000000000000))))) (br 183 (br 154 (br 167 (k 3 4 0xf64086f14b0b13f457 0x3223 : ClosedState 279 (0x8000800422008300010020000800000000000000000000, 0x400100000050004008a80288080000000000000000000000)) (k 5 8 0x518b11572a29794b04c55128c275590d90cbb56a8a5e1fa2da5657f146a59862b2152274545874bd63 0x4223 : ClosedState 279 (0x8000000422008300010020000800000000000000000000, 0x400100800050004008a80288080000000000000000000000))) (k 5 8 0x14b05753d853f43f46555157531083ada1fa7aa821632742f2b194f05e9866255952d15 0x4223 : ClosedState 279 (0x8000000022008300010020000800000000000000000000, 0x400100000450004008a80288080000000000000000000000))) (k 4 5 0x5747e8b388aa962724552f274454cd 0x5234 : ClosedState 279 (0x22008300010020000800000000000000000000, 0x408100000050004008a80288080000000000000000000000)))))))
  have closed11 : ClosedState 279 (0x22008304000600000000000000000000000000, 0x40000008a90080000000000000000000000000) :=
    (br 91 (br 144 (k 5 10 0xf91726248f30cbfabe56c2d627a5745ad8d23c59abe9d8b597715730c2ec5997757539 0x4444 : ClosedState 279 (0x23008304000600080000000000000000000000, 0x40000008a90080000000000000000000000000)) (br 158 (br 174 (k 5 7 0xb1ade316af85fca12f662c57cc59895bdc713b19527649824d9358d87 0x5223 : ClosedState 279 (0x40004022008304000600080000000000000000000000, 0x41000008a90080000000000000000000000000)) (br 160 (k 5 6 0xa12b6b197506c88558c5a55b65c5649d86c8fd58d6f 0x4323 : ClosedState 279 (0x14022008304000600080000000000000000000000, 0x40000041000008a90080000000000000000000000000)) (k 5 12 0xaa2456927262462cb196936457c32acb830e9c9632d25ec932de0e21bc44976af94d23cc3 0x4444 : ClosedState 279 (0x4022008304000600080000000000000000000000, 0x40010041000008a90080000000000000000000000000)))) (k 5 7 0xb49fa18662cad8adaee9c85988907d1412ba4ea7213b29a61982ac8b48cb823d5d2145d51f504cd 0x4226 : ClosedState 279 (0x22008304000600080000000000000000000000, 0x4041000008a90080000000000000000000000000)))) (br 71 (br 131 (br 158 (br 175 (k 5 8 0xb4a4a3162ed5d1210a69671aca103586f2ea164792ac56416589274c3 0x4323 : ClosedState 279 (0x80004022008b04000600000000800000000000000000, 0x40000008a90080080000000000000000000000)) (k 5 8 0x570de05caba5a54131217a33460ab2b782ad971761bd67 0x4443 : ClosedState 279 (0x4022008b04000600000000800000000000000000, 0x80000040000008a90080080000000000000000000000))) (k 5 9 0xcd1590172c5a3eae8b78bb3f5675049082ae4c95f57535 0x3223 : ClosedState 279 (0x22008b04000600000000800000000000000000, 0x4040000008a90080080000000000000000000000))) (br 171 (k 5 10 0x29ab395901e55d2761422648f98d13a61ab29c8508c88f23042fe5ed5d2d69ca6a32a4ed21 0x4335 : ClosedState 279 (0x8000022008304000600000000800000000000000000, 0x40000808a90080080000000000000000000000)) (br 179 (br 43 (br 160 (k 4 5 0x1fa1faca94d75c58c5d8308b930da7 0x4444 : ClosedState 279 (0x800010022008304000600000000800000080000000000, 0x8000040000808a90080080000000000000000000000)) (k 5 8 0x49457ca68c698b32e4942ec8fabaaca72092b72ac94d19f19719730c57b160592edb357d3d 0x5234 : ClosedState 279 (0x800000022008304000600000000800000080000000000, 0x8010040000808a90080080000000000000000000000))) (k 5 8 0x2c661cb78c68aca7253c65c5d49ca3e5bd4169c5742baaca7248462cd9a7aaf8a785794f57c77 0x5224 : ClosedState 279 (0x800000022008304000600000000800000000000000000, 0x8000040000808a90080080000000000080000000000))) (k 4 6 0xaf182b184c9692be9da7a27a53d21 0x4443 : ClosedState 279 (0x22008304000600000000800000000000000000, 0x808000040000808a90080080000000000000000000000))))) (br 79 (br 171 (k 5 9 0x5753511f4e45e45985753929a8f92a335591651770bb976aea7290975 0x5223 : ClosedState 279 (0x8000022008304000600000080000000000000000000, 0x40000008a90080080000800000000000000000)) (k 5 8 0x2b65bccb27664d3d0ada764f4a7a422722722f4af9355640fab585e9955d4cd15d15b3169c94f48577 0x4323 : ClosedState 279 (0x22008304000600000080000000000000000000, 0x8000040000008a90080080000800000000000000000))) (br 131 (k 4 6 0x6685755b4f49a859cba9fa0955acad96757541 0x4333 : ClosedState 279 (0x22008b04000600000000000000000000000000, 0x40000008a90080080080800000000000000000)) (br 179 (k 5 9 0x15f02454d574908de2ac47c272484a0976272adad60795ac1e437ab6658ae0d6386ad81e53947c67 0x4443 : ClosedState 279 (0x800000022008304000600000000000000000000000000, 0x40000808a90080080080800000000000000000)) (k 5 9 0x15d5b2be9e85753d484334142254cd3f413aba8ee16b2baac98b4e41994e55f4d45acc595d48577 0x5225 : ClosedState 279 (0x22008304000600000000000000000000000000, 0x800000040000808a90080080080800000000000000000)))))))
  have closed12 : ClosedState 279 (0x22008300010020080000000000000000000000, 0x40000008a80288000000000000000000000000) :=
    (br 116 (k 5 8 0x14a7e9150c514a3f46689d0fd5049b0a506aad60cd295415345445ad4d45563 0x4323 : ClosedState 279 (0x22008300110020080000000000000000000000, 0x40000008a80288000000000000000000000000)) (br 151 (br 134 (k 5 6 0x16b4fc5a45bd5950436430e5dad208b5a4c095e30d4d 0x4223 : ClosedState 279 (0xa200c300010020080000000000000000000000, 0x40000008b80288000000000000000000000000)) (br 166 (k 4 5 0x22d792bc61861ccd18a45561 0x4334 : ClosedState 279 (0x4000a2008300010020080000000000000000000000, 0x40004008b80288000000000000000000000000)) (br 138 (k 4 6 0xb585b56f2c29a8585574e41896756317a5b551 0x4223 : ClosedState 279 (0xa2048300010020080000000000000000000000, 0x400040004008b80288000000000000000000000000)) (br 154 (br 168 (k 4 5 0x16f2be13a5784e8ad30c5e432a2e4ad58563 0x4443 : ClosedState 279 (0x10004a2008300010020080000000000000000000000, 0x400040044008b80288000000000000000000000000)) (k 5 6 0xa0ac618d2c2ab93a0c30c35056f3945dcbc84e8d56646acc197958539 0x5234 : ClosedState 279 (0x4a2008300010020080000000000000000000000, 0x1400040044008b80288000000000000000000000000))) (k 3 4 0x98830d6f504e5 0x4323 : ClosedState 279 (0xa2008300010020080000000000000000000000, 0x400440044008b80288000000000000000000000000)))))) (br 102 (br 160 (k 5 8 0xd55745b4ae9ca0d557415d2159508f355633f40d55dcb1ad2b0858cb4b0e4fd4d 0x4334 : ClosedState 279 (0x10022008300010060080000000000000000000000, 0xc0000008b80288000000000000000000000000)) (k 5 8 0x2ee58d2915f18a26c5382beb1862aae94839529159152be84d91f5a47930d4d055aba1865f4ae96953549 0x5222 : ClosedState 279 (0x22008300010060080000000000000000000000, 0x100c0000008b80288000000000000000000000000))) (br 88 (br 172 (k 4 5 0x26c21aae9152bc57445845a2a30c9d 0x4333 : ClosedState 279 (0x10000022008300010020090000000000000000000000, 0xc0000008b802c8000000000000000000000000)) (br 193 (k 5 7 0x3f4a689d4e49f95e0b4b0e09d4a55d5345745a4fd50563 0x4333 : ClosedState 279 (0x2000000000022008300010020090000000000000000000000, 0x100000c0000008b802c8000000000000000000000000)) (k 5 9 0x2ba6042657715d0a922a2bd810c4a2a5a46a92958d4d27e1870a51aab19773f541 0x4323 : ClosedState 279 (0x22008300010020090000000000000000000000, 0x20000100000c0000008b802c8000000000000000000000000)))) (br 134 (k 4 4 0xaf8f62ba504af04ca7e50577 0x4334 : ClosedState 279 (0x2200c300010020080000000000000000000000, 0xc0000008b802c8010000000000000000000000)) (br 138 (k 5 6 0x13a6184ead63065bc6646a96f2855d0b6a7e0bf89d55cc353579 0x4334 : ClosedState 279 (0x22048300010020080000000000000000000000, 0xc0004008b802c8010000000000000000000000)) (k 5 7 0xbb96f5745449c8ce89d15e2ed5d4d42baa085bcbc9835753509b534e5 0x5245 : ClosedState 279 (0x22008300010020080000000000000000000000, 0xc0044008b802c8010000000000000000000000))))))))
  have closed13 : ClosedState 279 (0x22008300110200000000000000000000000000, 0x40000008a80080000000000000000000000000) :=
    (br 138 (br 156 (k 4 4 0x15f31613b5ac8b0ad95921cb5 0x4223 : ClosedState 279 (0x1022048300110200000000000000000000000000, 0x40000008a80080000000000000000000000000)) (br 166 (k 5 8 0x1512744a8a91891aa31cc08b185bafa31c6ab0e4c82ec870d51625b833e3b92663ad610e31d4f 0x5224 : ClosedState 279 (0x400022048300110200000000000000000000000000, 0x1040000008a80080000000000000000000000000)) (k 5 7 0x5bb0e47858ab221a53c16edfad616a604a7821cbb5ad8d14f5453f 0x4335 : ClosedState 279 (0x22048300110200000000000000000000000000, 0x401040000008a80080000000000000000000000000)))) (br 134 (br 160 (k 5 7 0x16e16e18b614694952a56902dd8b254fd0638b75ac2dc59c6393a18e42b0a35551 0x4335 : ClosedState 279 (0x1002200c300110200000000000000000000000000, 0x40040008a80080000000000000000000000000)) (k 5 9 0xbcb1223418ec4a9e2dd8505b98b22c23d4f3555108d1623554d 0x4323 : ClosedState 279 (0x2200c300110200000000000000000000000000, 0x10040040008a80080000000000000000000000000))) (br 166 (k 5 8 0x4c49d8992dc22c769627e82dd4133419ac695113b4e4d5 0x4333 : ClosedState 279 (0x400022008300110200000000000000000000000000, 0x40044008a80080000000000000000000000000)) (br 194 (k 5 7 0x18b08f18eb4a9e0b9624beaa20875ac654be96a9c81162d53f58529 0x4443 : ClosedState 279 (0x4000000000022008300110200000000000000000000000000, 0x400040044008a80080000000000000000000000000)) (k 4 5 0x1315c45449482d5574e4654a896950495 0x5223 : ClosedState 279 (0x22008300110200000000000000000000000000, 0x4000000400040044008a80080000000000000000000000000))))))
  exact ⟨closed0, closed1, closed2, closed3, closed4, closed5, closed6, closed7, closed8, closed9, closed10, closed11, closed12, closed13⟩

private theorem cube0 : ClosedState 279 (0x22008300010002000000000000000000000000, 0x40000008ac02a0000800800000000000000000) := replay.1
private theorem cube1 : ClosedState 279 (0x22008300040002000000000000000000000000, 0x40000008a802a0080008080000000000000000) := replay.2.1
private theorem cube2 : ClosedState 279 (0x22008300040002080000000000000000000000, 0x40000008a802a0000000000000000000000000) := replay.2.2.1
private theorem cube3 : ClosedState 279 (0x22008301000002000000000000000000000000, 0x40000008ed52a0000000000000000000000000) := replay.2.2.2.1
private theorem cube4 : ClosedState 279 (0x22008300010020000000000000000000000000, 0x40000008a80288080800000000000000000000) := replay.2.2.2.2.1
private theorem cube5 : ClosedState 279 (0x22008300000008000000000000000000000000, 0x40000008b902a2000000000000000000000000) := replay.2.2.2.2.2.1
private theorem cube6 : ClosedState 279 (0x22008301004002000000000000000000000000, 0x40000008ed02a0000000000000000000000000) := replay.2.2.2.2.2.2.1
private theorem cube7 : ClosedState 279 (0x22008300040002000008000000000000000000, 0x40000008a802a0080000080000000000000000) := replay.2.2.2.2.2.2.2.1
private theorem cube8 : ClosedState 279 (0x22008300000020000000000000000000000000, 0x40000009bd0280000000000000000000000000) := replay.2.2.2.2.2.2.2.2.1
private theorem cube9 : ClosedState 279 (0x22008300100020000000000000000000000000, 0x40000008ad0280000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.1
private theorem cube10 : ClosedState 279 (0x22008300010020000800000000000000000000, 0x40000008a80288080000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.1
private theorem cube11 : ClosedState 279 (0x22008304000600000000000000000000000000, 0x40000008a90080000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube12 : ClosedState 279 (0x22008300010020080000000000000000000000, 0x40000008a80288000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem cube13 : ClosedState 279 (0x22008300110200000000000000000000000000, 0x40000008a80080000000000000000000000000) := replay.2.2.2.2.2.2.2.2.2.2.2.2.2
end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro c hl hr h0 e145 e123 e103 e115 e119 e135 e117 hc hne hav
  have h150 : c 150 = false := by
    have h := hne 0 (by decide)
    change c 128 ≠ c 150 at h
    cases e : c 150 <;> simp_all
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e83 : c 83 = false := hq (83, false) (by decide)
    have e71 : c 71 = false := hq (71, false) (by decide)
    apply cube0 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e112
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ac02a0000800800000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 83, 71] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e83
      · exact e71
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e67 : c 67 = false := hq (67, false) (by decide)
    have e75 : c 75 = false := hq (75, false) (by decide)
    apply cube1 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e114
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802a0080008080000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 91, 67, 75] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e91
      · exact e67
      · exact e75
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    apply cube2 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040002080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 114, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e91
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e101
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e110 : c 110 = false := hq (110, false) (by decide)
    have e108 : c 108 = false := hq (108, false) (by decide)
    apply cube3 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008301000002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 120] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e97
      · exact e120
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ed52a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 118, 110, 108] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e110
      · exact e108
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e83 : c 83 = false := hq (83, false) (by decide)
    apply cube4 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010020000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e112
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a80288080800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 99, 91, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e99
      · exact e91
      · exact e83
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = false := hq (97, false) (by decide)
    have e99 : c 99 = true := hq (99, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    apply cube5 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300000008000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 99] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e99
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008b902a2000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 97, 112, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e112
      · exact e116
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e118 : c 118 = false := hq (118, false) (by decide)
    have e120 : c 120 = true := hq (120, true) (by decide)
    have e110 : c 110 = true := hq (110, true) (by decide)
    apply cube6 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008301004002000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 120, 110] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e110
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ed02a0000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 114, 112, 118] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e118
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = false := hq (101, false) (by decide)
    have e97 : c 97 = true := hq (97, true) (by decide)
    have e114 : c 114 = true := hq (114, true) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e67 : c 67 = false := hq (67, false) (by decide)
    have e75 : c 75 = true := hq (75, true) (by decide)
    apply cube7 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300040002000008000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 97, 114, 75] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e75
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a802a0080000080000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 101, 91, 67] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e91
      · exact e67
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e116 : c 116 = false := hq (116, false) (by decide)
    have e120 : c 120 = false := hq (120, false) (by decide)
    apply cube8 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300000020000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000009bd0280000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112, 114, 116, 120] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e112
      · exact e114
      · exact e116
      · exact e120
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e114 : c 114 = false := hq (114, false) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    apply cube9 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300100020000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact hl
      · exact hr
      · exact e145
      · exact e135
      · exact e101
      · exact e116
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008ad0280000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 112, 114] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e114
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e91 : c 91 = false := hq (91, false) (by decide)
    have e83 : c 83 = true := hq (83, true) (by decide)
    apply cube10 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010020000800000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 112, 83] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e83
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a80288080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 99, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e99
      · exact e91
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = false := hq (112, false) (by decide)
    have e122 : c 122 = true := hq (122, true) (by decide)
    have e106 : c 106 = true := hq (106, true) (by decide)
    apply cube11 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008304000600000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 122, 106] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e106
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a90080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 112] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
      · exact e112
  · have e105 : c 105 = false := hq (105, false) (by decide)
    have e101 : c 101 = true := hq (101, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e99 : c 99 = false := hq (99, false) (by decide)
    have e91 : c 91 = true := hq (91, true) (by decide)
    apply cube12 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300010020080000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 101, 112, 91] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e91
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a80288000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117, 105, 99] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e99
  · have e105 : c 105 = true := hq (105, true) (by decide)
    have e112 : c 112 = true := hq (112, true) (by decide)
    have e116 : c 116 = true := hq (116, true) (by decide)
    apply cube13 c (not_goal hav)
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x22008300110200000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([128, 129, 149, 145, 135, 105, 112, 116] : List Nat) by decide +kernel) ⟨x, hx⟩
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
      · exact e116
    · intro x hx hb
      have h := (show ∀ i : Fin 279, (0x40000008a80080000000000000000000000000 : Nat).testBit i.val = true →
        i.val ∈ ([150, 123, 103, 115, 119, 117] : List Nat) by decide +kernel) ⟨x, hx⟩
        (by simpa only [AtBit, Bit, Nat.mul_zero, Nat.zero_add] using hb)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h150
      · exact e123
      · exact e103
      · exact e115
      · exact e119
      · exact e117
