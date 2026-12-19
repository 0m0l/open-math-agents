import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H1.R1.H1.R1
-- Credit: @AlexZander-666
-- H2 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 113) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 113 → r i = false) →     r (Fin.ofNat 217 100) = true →     r (Fin.ofNat 217 102) = false →     r (Fin.ofNat 217 114) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/716c049c5c8338cd2515e4bb6f23a80ca7eccb97/proofs/Green14.W_3_15.R1.H2.R1.H3.R1.H2.R1.H1.R1.H3.lean
-- Checker and generalized closed_to bridge from the H3 proof by @minimumnz.
-- The lane checker and its soundness proof originate with Michael Siebert.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/716c049c5c8338cd2515e4bb6f23a80ca7eccb97/proofs/Green14.W_3_15.R1.H1.R1.H1.R1.H1.lean
-- Blue midpoint bridge and new certificate for the red 114 branch.
-- Extend at index 217 by blue.

namespace OMA.W315Red114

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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else false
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
        have hct := hap ⟨2, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq217] at hct
        simp [c] at hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 14 * d < 217
      · apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 14 := by omega
        have hct := hap t ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 14 * d = 217 := by omega
        have hd16 : d < 16 := by omega
        apply hno
        refine ⟨⟨d, hd16⟩, hd, fun t => ?_⟩
        have ht14 : t.val < 14 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht14)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 14 * d := Nat.mul_lt_mul_of_pos_right ht14 hd
          omega
        have hsub : 217 - (14 - t.val) * d = a + t.val * d := by
          have hmul : (14 - t.val) * d = 14 * d - t.val * d := Nat.sub_mul 14 t.val d
          have htle : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | hxm
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | h217 | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def rootR : Nat := 0x60010000000000000000000000000
def rootB : Nat := 0x200000000000000000000000001f040000000000000000000000000

lemma r_bits : ∀ x : Fin 218, Bit rootR x.val → x.val = 113 ∨ x.val ∈ ([100, 114] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits : ∀ x : Fin 218, Bit rootB x.val → (108 < x.val ∧ x.val < 113) ∨ x.val = 217 ∨ x.val ∈ ([102, 108] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (rootR, rootB) :=
(br 91
(br 62
(br 75
(br 144
(br 80
(k 8 15 0x2669e156821552da88e44c82d98e7f24e2f3d111368cb83a749193b7f9398b96520e7f91f6592b3d1de9d208ef3fe561363dbbc3da54ea23a4c89d23b2b42c246ac348b8998fc148f9de09ecb254ef208953ac1f02099a7a824152da88e43cf1a6122e10b177c8cb2e5e649dff3d075c44da3be0e9daa8dc828938b9173b64e27682d3c4ca0f4127a4ec5d724ed410f927c5d360ea6b1574b53b1690a1d5374f04ec35e741132255aa435e6ed1369dc5dfe53c731223d8829ee56850d63aa66133f24e4163a3be121ec3f9da1d43907b9fa0e61b09228305b418d63da541eeee398991cceda5bbdfed113a418ff4a89b312ff12888a0aeba19053ac1ad32798ed82bfc20885358854ac26ee3fcef25582bb)
(br 66
(k 7 14 0x9d3141b42f8de2db15660f6ef23c1ed8a4f4d53b4af093fd564d4378b4a18b3074e8b30ba4f8b2c50eb3dd8b194c94462a3a1648e8721acdaab20e4384f3491d2eacd72610ed348691fe6d41d724f4ed4cb443fd3176a52c10be419721b4b327dee072550c5b085731632514a83da7d7e1dac10519eca49e2ac5b0bf5713f1f1fc5c8838c984ba91)
(br 73
(k 7 10 0x27cfc6385f799fc129d23cc7cbf0c23447f3bd323bcc748c747ca0a20c4fcbf8b96346e3ecb7bb0c8893213391418d5444996584ee7e5fbce4a4449977c242ccbe2569924e839fc83a7d964c4b321283b15deeb132348f21a42ae5a554085f89e5f12d2f955223cd094149e8d2414f79da5b1d20a830d17bc1cc2b9)
(br 52
(k 8 12 0x83a740ff2783a1a13b2584bcc3fa5648c84c2ddeab03d2d4d62e4c22e4e941d094ec5c988eb6aa4a4fe163cc27636ef3de1a12584cc430646a5c35ff3b0b9434ff798ff13ad50b63dba4da1e421ac33fde63aad4b94183ccc42dae50924ea5bfe0f1f0ff20c7597307929511d65cc1d0d16a2c91aff749073a4b560cb4308b20eb0d345664f8ab1b5511d52a3cc32cb30703c8e4830d08edb50da0a2e92ba53b11)
(br 101
(k 8 15 0x41d8a9884fa0a615cce43bc83bde7a245da434b9949314eb543de7a09f47e1283cf7062549127e364f4ab27cfe5d21686ba4939de76a128288eb160e990d6234b9308d51da9f09e9762e8fbe445e7b1d84829eb9779177cd5523859273ad4b1df2327a4f5e675904f7838ed82e7479a364ad319393b8f8474b99ebbc7caaa4eed31f85895a3ed113b31828939fc4c6771b11f8491f61a4e998691f09113de73f246ef18a868b24e5a224f23416624120af783d941ee8e8f783d84ba1850d7490b4345cc1e4b2d0721b4423ad092aca221b293c83c877964c29b468929d2611fd2211d6892786aa2394a4c54c875c94618a30d3a53b11)
(k 8 15 0x308ec3c87725075985665f1362fa74418c52898246cab68a644e8393683f95437a744260883212ab288ab1fc9d3ca541ff4f425179e9714d53a13b534d6da132833bc68ae6321d30b2a6ffa58ed828c52cc204915a9328315383879c3494c158684a5484bbc42e7a4eae702314b30c51b509166ff2887fc1d02252571fc7548a543fcf35b56a4ca0c84bbc1d30b5b5324eae6ca2523aa445c9841233177840922952e6c25d131839068eb040b2b5419072daff4a9075cba43fd1e435079f879c1e960b57fa04615dc965a0c51b45555944628fe3a892accc28d042378ea1d4c21867fb141ce4b5128a74628c5496c22add291125314b21d4c54956630c948eaff68a66225b))))))
(br 130
(br 136
(k 7 12 0x2576527661a1c41c9d2889d13a519d9869f14f75a122a5fe26230a7475a84186aa94a45aa1d66894598c24f60f6ff05135a463dbad3e45c9f28a8dc7c4f932ff618ec9a884d94549d66203fc7e52d112b81ba6ba27c7b30e5a0b6488fe1574ba7932ff09a3de52c3869544888dd3c989562753f1775931849866f)
(br 80
(k 8 12 0xab4531c27a4426874cb4aa276720513fa7ca7b1cc24b44c69f3d3b522b91398d898d3e4626c6f41c36be43792639a7c96c2e2eeb27a545179684fc5e7248d1f0d191a3e27e2e4598bfc2b9512a931344c0cf450e63514894f2733d1226896604f48cc69f512694f4e84995c8714f0fc9e3930c749c88dcf5399f91f9889fc6c98a7f0323a9cbfe8a6391d3fc2773d8ea17177590b2766d13a76a734531c40e6e42d1d8bbae8e4dc988344c46d268c27110e75a15f250c5f9cc0eb9ed85514c6d628a47e7b614c67e7111b184f637a152309)
(br 152
(k 8 11 0x8fd95294b4ed1394250738a1423a6b0933588365a7ce20eb9ea529f289e432d0d0845fa0e85354a247c8ec5d0940a749688225a8f24684b2d0223e8f13d848f761b2ca247c8ba3a8fa069b1868e88f4a4becb38ad47593d30ceb65830e7e712daa44d88ed84e98190723b43117b09d3030f3bb96194c7cb656c832e496a06e90ea0c872d517e3ad66714983de7a79ddc79ca41b6ae8191d9687b5f8b32ed0d0a91)
(br 104
(k 7 11 0x11f4b4ff4749e849cf68a4ec499458fa4586287038ec643de361ee3e3087b27cd54884dc7c851ec9f7f891bdd373fc256d2a88378b73f1731b48874d165b1f618ab2d55108dae53b2d819c7d1b49a463b2923a23aa1c0c8e88f8cc6b5a8574752b610b623a4d81926913888fc0daa0959ea450b09)
(br 72
(k 7 13 0x4dc64434b99491d8c94f465091ad848689b8c9c41ee5ae912915719b088cd863674c0c1d4ed958b5424ed9485cc248ea06e914384a3a9dc649d828cfd7f4191977961354e94a8b35cca63e061c36c3292b29491d45ec245ea2e99696c3d84a5aa185d238a7c995c9194242fa641e61cd86527ca1a0ccbf8c9c5669321215ce227b0912a27ca5724ed03236c718684d5c9ebae3285)
(k 8 14 0xa91fc8f917969373fd3ae921286881ce481c656a4b447672848b5b18f2cb10e4fa1440d2d9cc3442a13194a9030f6cb0f69311f3ca0e10a3c9fd458eacc2d90b4fd262172b4e476ca4aa995c88eac6cb1f2850f6268992a60608d2642c64968722468bcb56a4cba6a27102aae65216a4cca4f916a2e5327cda43231c63a6c1352a4cbac81bfc4989a2aae67211d558eb8bae4b5308498aa0e63d268c2b90cf81a3f19848cb47d19a8846e9e26ed52070b8bbac8fbfc1d65ac0c938cc26e281))))))
(br 123
(br 136
(k 8 13 0x17e166c58fb0c186ba86bd44caaa2ae2e8fa76ff1172fc4ec7d8611a3d155ea2971f2b73b7fda43d51da8899274f2315291e4388a3512847f87961a744a4e265a668a30c5463af528421b1f619fe9d13a94a66d26d20ecba3ea78f22765b09ecb6192360c55ba447d05ea1312d298c7cd73b2adfe7f12d83848d29a993f437497b57448c99aed0dea25279272a11d24f88bb2cef27ed222ecb3ca7494942a99885124e8da474130c2548fa9c5e32eb23a1d4de2663e7983ca4c479d4992a68fa37290deab11fa5a5a254ef8dcee9e2649689dc9c4a9974b86ca5862761be4e49e8b6d06f93a8b0d10662cb62e91)
(k 8 15 0x13f2d096ba62eff23e0fe48bd4a5a842532ba2899a5c7dd23d51f9c9411699cc7c8da73318185aa453903cda682758fc2d8fe3047909d368b33fda4eba0a1c3a69e3ac40cef4fd4f378ff3ba0aac608a1a09d29983c74173231563ad331d83c641568ea449392d5acab4fe9eb9838ff2ac3fd56b5818aadb4558c565d753d4648fa331d1868d8c31e68fdfc1b6a36b74a732d8bbe4619293546f13b4fa82f52fa9486592694d04e92c93b8fb0e2e46ca0a771f7984d1d29cca44e4e22d2b540982c3252a284c9c481368793fa1c24c399e88b9573d268cb27e52918e8adcf52d25b590593ce5651460d2e3e5b65b412d25b6861fde731182418c14aca49f903bb855c0e961fc548ee3e4f49da2ce5ff0d))
(br 116
(br 129
(k 7 11 0x45d1f11798ae42329bd7e2eeb07b21c1d5370b8f89f24a98a6b5d0a24fcb62ef513620e3ca6ea64a4f63f9171299bc2e7e3e494a830b8f89d5fc9c26e2e88a3e156c512da891fb293447c591b859289d6d22ac590b25f47cfe4452543532ff)
(br 131
(k 6 11 0x26a27f172663ab2a843e66226e3a474ff2e6721769f8b5a98ecc793c7ca084d346a64349f1102e5567f47c9193ece3e4ff4767e57cf36393e2ac9b26e4451dadbae2f2d)
(k 8 14 0x12a52eff1d13e9fc8c9389b50d239fc5c133795848691d94a5537136a78a0c76c6cf23aaea6aa083997e6f179f8a5a468f4fc246cb2546e28ca64f0b0912849993c444c93f265ea0a5ca5eb3f27a92c9e1626291c9e22f309a544a8a826d475d62636b6984b52a50bae720f54796c4e942eb26e4e30c39d3c1f8734792da789db4a6c4769e96aae7e4fc1e64f250a1938a167957358580daeb8bcb41853a478f32788be486a9645c91a570d1331d9f90d45c9b2664e15f50657278f89ca4f7d13f3459e58e2e4cc75422828ba1b278889b1372713692bac48a8a122c5b494347c593fc744fcae3693fb48ff0d13e595293c91a1352254c9b5051750c465aff)))
(br 95
(br 117
(k 6 10 0x3bd1b11d59c9c93be48ea2209188a3aef2ce2863b378d84e52595cde470908ed4e4e4dd2759854d97272d8476cf3b4dc24b1d9dc9ce70313b92a3a141baa3b252521565693cc622ff)
(k 8 12 0x6d15c4f8ce830a1368f33d4fe13b7ac24f3489cc1b4be2b82f85f3f922a94187cc7d2723e9b89ad4e4f032982045d1d552910f395a067f10924d426d39b2c46c530ad42599090a17fd2d521e639c2467a2e4dc837984f7ac6cfe1269d0458b84ace30949a84da6b24e1119dc2414612f53e6363fced33c7fa7cda7b0ef868f91856984873172938188cc0d0d161b4c24819094763797268695cc9520408672429b6aa1179c99639c0d0d0769b51d3892b4ee7242c267e0e62e9348b9ff750ba438c31ee5205b6d3090423e371de73849864adfe571173e5867a83dcfc79be6121863dca5fe835480b63b3b11d9d96379c6c8498630d2a1871b4ee4b1f22224c0b63b3b819f3270699d93b1d64eff5984d1f2c32e43cd963488bad2cb40840c94ef49c241ceaa47bfd3a5b))
(br 74
(br 158
(k 8 13 0x2ea3c9389176c951d020ceb2d7a8cf2ae3b39092a443892548d85417aca48f8eb475de79c641452fce494c5dea5048f9eb398ebfc49c38a3e1ff1750ce63a08fd05e7271df1d117968ef27e76eb8cc1c3d4ffb09821df1d8d8ef3ce323fcc11aa3fec2475833f0e2769ff2794863bd4b496a811eac10ff8ba86730d1423fc1764acf1414964ef3858ff06f29936eb23d550d61074f6987f2dcfc938b6699d65f11d378d2798b8ff4740b6911fe5a42e3f2783be4ba90a9c8549c48110a3f89a912e87b1a4488d2f32c2a0c2cea27e759c48f93e1fa842e8e249e5291768d123f292ac7591b77cee3a344488d1aba142d8ba489077f87120e91769177cc7c4086d38bd4be47c38922f527238a858e0e21c5dacb214f309)
(br 172
(k 7 13 0x4953a1df25b4884bd58e084bd5032bca4c52069d5aa048c9038e86a90b5d47612d111d215038c88c91db2934969d5eac10ff4e8ea1ea84bbca7bfc23a6f838f5425df6927e7f87577d14b609a4aca2209bc2d856753f90d4258ea105d0d53bcff94c0c2a91917ca285284ae0b66f174fe1444f0f6a113f425292896cea19c464ed2897c40e1a40e4a609d41da84a536192a1a14419c420ca15038c9749a91)
(br 165
(br 141
(k 7 10 0x1b49131c244de1226f198911bc569b0ea09f268ea2b2ecbe27e7ca071f3bcce830a1778da1eb0b41d8e1a56a6b06f08f7cd3c5a98f3f93843d049d8ea91838c301bc1987472530b1eb3b8f87691b3b3cd0b13f134ea94bd484ae5de5b)
(br 89
(k 7 11 0x1e711349423915679bb43d5090a31140cb72902faac663cc48aaceb298639bc671d8868b45d23e48944b64d01d9bc722449a2ac918ba512db141d64d1d90944483a728ca133f212608c348ca4b67510d0ae628db0b77831d0f1d1b63e42488bae0e6b)
(k 8 12 0x9b24b070f57c88fce44ee3e93d064a4b6530b26e4fdde3d63e0ed9f98f273ae0e14c5f81c643ae329291fa2894aae911ff451feebae919555db090eb959de8190747d9628b6d1fe75cb6723be47111aa9c94107acfe731d09cbd63b298587cc9476a727cc760e2ad2d1fe8ece48f9eb2986885a47294755723ab551492bae1249c7f9ea8ece47790936d5c7f92377d143bcae4f8c53785b3aa4449d07929eaeb88d3c286160f98ec1c3be530d9f83e6da8e9db0b11f7a9df0d0ed8e9d7079c8475f27a9db1f13b8ea464fd3b92c1e12434cf1097793b83c952b13b83c7420c5fb18cb4390b4251d4dc7e0769)))
(k 8 15 0x10d4fc1ad0986bbc09b2bbd61a8896d3b491c36131f1234e6130709f9eb0d206ba9831da080f6b5c7e061a36d83c7476c36724ecd50ea6297448a7c3ae0739206b305b48982475039c9fca2a7685c6e323148f9e67a91eaa96c49d1d7c9e67ac6c8ec0c47aaaeb889273d41e71f9fa4f0d079cfcb63d6370b08fa6e3a45d417a85a9db3f33e4f0394df4aa8f33e68aa088dd1449eab6d127a0d76222bab52769f111ae8f3b69db398c88c90981d74ed948554838bbe4769417c8eb88c0c8d8ed3691941888a458b0b24e759119dc1e5a20eb6ce51111742deb2920e50d03445eb411534ed2984cdc273538ba5227c2ece6761399fcecab4a567198ed8c475423b63e7a92d23b094a4a19e630637198594109cbb5239d85dc9de71907f1d8388ebbcf313994bd61ac71222cb110f3b2c25a21c4856291d0e248c261a79))))
(br 67
(br 158
(k 7 11 0x139152790cf939571f23e657393ce2e53ccf2822ebbe3618e5d3d43496331cf6ed3e63f0909950841a84a97a91f7983dc6ddf0d11f0f6ef8d87cc743e57369368bdc6cf93ccfe11daf9fcef75c1c508fe214da2574b49cb6285d60f98fc24939431db188123b292ec3163e42b44be17269214f2ff)
(k 8 15 0xcf3fc81bbc9c91781883d3ccf2563da82ef8d92733c81bbc81a4effa2853e4ecf1258b85f86bfeae5b0f34347c99f03938531764f2a47ca063b8b835cdc28866144765f7f92d09e32ea659c9ca094f7cc6c86c0c6989dcb49dce5ff7b1413e63681da60e7f0f528612264a186b1c1525535820cd2ef298ef3fc9e2073942440e3e7788dc7cef959fe590ff68aa47f9de4f12b1f3038f85f7fd5c46d4f83888a72a98b926e07412072b8f85488126d0484cadde4ad632725f7fda4b60b61d8d6ab0ed848ef8683fe2221629729d135849ea344f5126591a25b8e986993684c63a8ca4f0720693a6ecf12b88a46ef18aff758f53cd8f4b))
(br 60
(k 8 12 0x3bd273fc9b24e7fa64425969d11f81ae44e447c46621c4d14c8558d6d11c5726d1722e60e1a61ac71299292510792986821330725aef8890910320c7465493cd58d4753a94c4662eb073498eb04f2ea6c17ce69f0daab26a4415679c2c63c1e82948a0bbc4c6765063f073fe3a19649a4434bfe1a214f33ac152cb1329338d042e9174f95254c7fa7c9aa74a220cc46590a54b441fc4f9359615c6d1cd2691848c112691314b688b9c49165cc5f33d)
(k 8 20 0x9cd547a9373f1694fc9ca82ef23e9fbccf95c84dc9450be5290ef38943417a92933c8c92da0bbdd70b1de45cab8e89dc649dc75d707054b2deb0d0f93accf41e963d4cb21442db66e47cf533cf34ecb326c9d8f48523ab5264a92168ba3e4d53a54986a2174798f5625615a9522a53271a083e5292eaa46590a45d6a2cd527113a5a9466216af36891d45cf319e63a0e5ad3f09f10934da45d52309c4758f6850da9950c2420d4252c2865b3f2962867f451769fd5cb60cf3da844294299368b6a6ea113741d4242dea2e4a196cfc4c8bad33f92d22e8ea85d6ff)))))))))
(br 117
(br 136
(br 146
(k 8 13 0x20e9d48c53e0e2ea4cc2d0341dde7910b4ad2377a4e2669d83a545493a29652e069d438a924e81a75293c89d4a4658f591a1d1e1e47327d662445985b149868f24c378a9a5b2ca5a7ca8c8d2b2f0ff082995d94b0ea6f0ea94a6d2225f033fd3ae91223a4235772d2f6a21228f2ecea1cc308e7552ab27041aaaec5560f4b4ec845584a966ab17a94a7d224ad2312f948ac7fccd52083031ff331fe478f248c753abf)
(br 152
(k 8 13 0x912747512f268eab31523a93a8f0a93a9c45593a4a475599170851e1229f0474e893bfc55bdf1a296ff414a9bdee68f0c6276962750aa110e82a6c9a1527528a9aabb2938d6c10ef74144895239b28a12ec5fa445daa4ea51517048a7d7e2a5ef5d949092128f26c2453e1cc828eafd3aef103488914d84889b1cd9475508915482fcfe499cca5a0b03206839ee41c8bbdeba41e3b73186848f75d460e5f07aea3a3b12217e9ad0499d2dee52e0e84e353acb)
(br 140
(k 8 14 0x7f1ce662d2142744fc1dd2828b9c5dee8f26c46cc3c6afc978415524f2e6874797e4bc2a49943a3c1be82bfb697c1b542548a93f89b0a9a8d84914c8414bfb0941488a20c647ccdf35d15148c7448cb6b612240d07c698426d7613cbf489535125a489d6da7114b9a8a99d67259c96b0f2f6189c9bc4d5ee8f26e2e2648d1eebb0b2a924682ef085289526089f33c41cf7608f7489bc7c9ee83dce663dc8da5a266ba99cbd27618a927d234ec37d143ace62e95)
(k 8 14 0x4bc91d7c84a826d2644b4b2ce52a40d0965837c249321ddf2b097b2c95908f7484cb25497c5e5b072822769e38899274a582d26a849bad827e9e1d5232d4a805b610e661a66631e65a2672d94a4424f45a783ba069532e66576829d04acbe061edee13f5b83aee86244bb20a81a6415b81d06ba9d95ba4949225d92724e97ce44ccd6ba2a44a4de915e92f49c77996a0af49188248d2faf823dee4a9d5335d2831da187793997a1c94a3a953a656f5))))
(br 144
(br 150
(k 6 11 0x41d222ed8483ba453ec21fc9e9da5d2fe86586523b52960861a7a7698aa1a5291c0a143bc9298b2f858e97f9251d292d060f4b25e8b94147455c5e0e2860abb)
(br 101
(k 6 9 0x911de27aaac6c9e93f9bd862f091720ed50aec5d90a76a766305131314276632526ea0cf45d89b2dd562e2c2c54c63a2760b07)
(br 94
(k 6 11 0x314ab1fe9b1055da841563d8c691508629fd324146f272ff4d8a4aa9769d8bb4f45db1462e3c85cec532513e07948b15325f09f2658e46c45e0f3d0a5d5653050b63a9324fc9522b9)
(br 157
(k 7 14 0x5daac4e4fe358913aa64489769f09f39a96939095da740c65dc644fcc60a7fa124f617650958b8a2c644ecc60a356122b71950e17811de1de9d62931314995c863ce485c9d2a9305daad2a31cbb4f8ff176952e53a6903f92691558c54c8919853a45d0b263056189d27299959057ba148493db59de20b4f2d6ff27c98bbc6f23a55319090ed82c648e973319f9054247fa7e9510598bbd76a1)
(k 8 11 0x42d2718b0718a8489142db43f98e2153a21697c658240a545b483cf522b913242897a0e854e84f48bbc4e89d117becf52a2749c939b58f9416aa95232ef1b8ff41498a7a3a8a44153a3fcbea67179eae422f3d4290793a72952aa8cbbe7e3fc83a0a291054f91d3fa54ef5d8ff23abac14475271d60e1d4b6d560a29093d14ed8c85d90a9daa8859d483a177108537aae7a950aacceda1d442aae7ab91336353a4150b4e6da8ebbecaa1)))))
(br 132
(k 8 14 0x123143551db3951422f51103398cc74929394963a77929475fe107b0c75253c88cc7477c947fc8d0f4b13610b1710b3b4e87fcec8ca36cf13e4d927175091d1174a5da8ed8419c9db0a045485f4295d2a6a29122e4ecab45e3aa14a84984fc5d9648d8424d73412763e44cebe9f50596283178dcc4f2204496a2a0a744792aa908e3e51d9c996a143cf46590aa884ed85024896127a915c82e8c740c85b09c426e0618f3f3bd26812463213242c6c959438ca3b8f236465394fa3b752324e4914cd1d9e9c542054b2c9da7e2f3d22e6aa876d98c14769391436d91894d753d8d840cae7111a81247339288dcdc1cd3e50a149aa3b254e80ff37918a140c858ed0c12aa13d9660a913e6e7f39c6c33cab919f21fe9f949518ec9522bf)
(br 140
(br 129
(k 6 10 0xcf05d244fe2671d77894bbc4ec9e2ad2307a5a549389b1fc1fc6f5589d1144f4dcfc26d3b4893a9f8bba44e5de4cd372629aba48ece62f0526e238ba25672415661252153a7f27ce6bf)
(br 131
(k 8 13 0x1833913d8ea5f2746c8b8e942eba5ad5f829312a3398e89ca7d2f0fe97cdc49cde217393f8914fa544f60ab920a8ebbecaa11da82882ce4fe1fd251bd27099768a9953a8ab7812ee3b39978255525093c2563a82b1dde1771d20b3346d3e3b51d125476966b15159877d449f4e543053a42d6aa20a8ead49fa88ed9ca567f3b09555848a7f3b4d52f76839a766b156958593b0735093f2f2baa8ba45095b8595f4fcf62f2d)
(br 133
(k 7 10 0x139abc1427d23429059ca544ece24ab3c4167e09974bd50567cdc275362a250ce60a0a938923512843d4854d8f6c14abbc9c8516ae9dcf52a2af398296f5753974c5c5492342862d75ea16da8c1434ce65d69654d56760c34287b23d535730250a8355099b8ac2284c5c0ac75d8d8c12baa11423050b5713f76cec544c5bbbd6722ac55e8452c76ce52a6d3165b2f)
(k 8 13 0x1422633d42d5c1435d4752f9fa8af508ea675d4f86dc192f494ff2d2722f8639d3232729e8a174d7cfe12947526475eb5f48d1e0ba9cd7cb389d76ced235f8264ab428dea105d5985f255333b891a164b572ba4e63af51554a4d616b67938c152c851be733b978182952e6ca933d4a1102272957a89550c75ee25eabd0448e829dc9c9e9ef452a616a42a3eae1832f9dce62efb151408b9276624fd2226d312e62bb293033d9fa444889d98ced0a040ad6732346c488995b51bae8b59c86b256773f49899a6f5f2731723a2155fba850ea29138c8cafa462469fb98f71ef2f0ef1748e7f572be2e646778a2c6c4cc8e6e2968531c48951ba97e6f97d94979239f9de24c2525e4f9aa738bced4305))))
(br 142
(br 152
(k 7 12 0x1392a225f5f399614f50a9cbe427b3926eca27c9babf731d36525ea5cfd395e874cdcef96bfc628b326ce24ecbd45d414b5de4fce94be6e4be4a10f3d3dc4e9432f65c1c40847937695a8814e84993a4d9cc4cd819e93394a15224e49c8ad9cea3170852ee869cccd430514218a4d9e487a5873284ab3049fa5e9d5f8a1286912d432eea42a760b03)
(k 8 13 0x4943d687511022053a7a8ff9e8a2cbd3d52e4b6113d4a93225462a649b5d89b5a84bd8abb12a4fad50226c2657914ac2810995d96a71a88f50bda58f59ec95820ff55a0a99905176cb5ce2f3d50ce438903928ff438b688fb0c1cf57b82449d92c0d7e1fe85dcc3be0e85cecf59ed049d9961fe8196a810854d92f4ca458a28f1b07d96b2f2fe870342dea1432a34b97a2f03206ff2970b92ca4575659491722ec8ce542026a867b394a582132bb274c10fe9e8cb309454e93922e274733d26a844ee4e0ff274ce7a3fd0796a46c24e4ff42c1c6da4fd390c262cb6b6285399bc1e82e9))
(br 130
(k 8 14 0x4dce909697274cfd233d058551aba5b2f9e8389812a5433d09938ae672285334d42bb3db08998a12b69f83d7503a8cb425ebaa858e5ace5d210b6d1d4214a93889fcbeb73d13eed1399e89ca7dda251524e8856a9861dafb34d3e3f0a947936590ed4e92f24d4240d33355362ea6f34d3e7398c5c9ea521d33d0e99eae3294893904ddb6869b89b1c49d2467ae9a889b9973d0e99ebe496aaa2fe7b39509391394fccd9d27615d335c9331373965cf41523915275a28e999db4748852ee8630e732d98c8c20440ae45543692f42eb73d63a8672122f71226d09948ae6531b)
(k 8 12 0x98c0e5f1704c6072f8b8a89834b27643a7a4ee5f4113e4381e4e69d97cc60e25b3d0549e67a97d061623d3912d4dbfc26c8254d2f6293303055cdd4181c2dd32514106da8a7b3124ec297a4bc97c9d459eca413eb513e4da45d24c448953512632997c0e2e09574dac45dd28f12aa5a5e9a8929ae832d136548991ae5e1c49ea45d24b452ca948891b0cf52b2985bd41d28db3c4f4db2d1565e867cf455cbc67957a12b98b258586293b5d0cbaebdc7693a20876d544ed14da62cbc31ca0d6c48ae6ae7a842aa49b65cf4978952f454b2e7a2758b2513626c9a3f826a4c6390a9f10aab36898d750399cb62ef9)))))))
(br 99
(br 77
(k 8 12 0x47c30c5c4f5177a92377c3419c4abd492bb63e1e51e265df0b272399ea3d6160e6769eb3d8491d42e0acf0912163e52c8d96c1960a52d2586c8dde4750942dea0e29292b1f7dacc8f88fbec8fbb4f58484ece5271ce1a11d2566e91c6c738591f46c3087340ce60a7b24212b1f9c879255da4fd39505217789f255d242c38a3c91ba44abb64e4ed233bced84877a426b0714963e778436774b769e477a32245db053a663071318286127423f172f64258539828a43c939439074e60a4d9b88117b2109d8bba4438ec438c19e9364a10b3d02c4f87c74a3423ce64296c429e4e2214f5304270e6428f29f10745c8e43b3d06f9)
(br 78
(k 7 10 0x9994430a4c3e45f21ce99291d4253177c7c4992341e76246878f87c8f6931dd2207983932930f31f28ae420e51908774887b0f6771053dc7c2da4d02950b93580d45183ae4255059cc25260ef8eb3c3593946d1f8ebe50ea1)
(br 79
(k 7 12 0x1cc931267b0918687d9b66217674c14fb918917cb0c1acda0fb48be5071f283d2c9e1e44c5f6839b67205d4a5f7230f6414513f8daf923e0f283a78be3ecf79dc1cc222e6b1ec7cc2ce6b91398f883a8491c7df62731f272a17cc248ea128582152b0b3d892a3e623a40e73735a85f2f5)
(k 8 15 0x5052118248926245ea1b48f0f293a593c30d1d969267a92123ac11e92130457391078f92d79826a45eb272522463241c83dc6428511e43907304fe424750e67f1861e4870ae7220efb3b64f1f3b87919e21a82b0d093684b3c84a9b4573910b7988776c9c3bcf27349883ae57a12961b0494843ca586d12450a9917245c6112b090ef27a442e49e48dde734987d93c39cdc950737492b270e62ece24751724f0d2ed2af51059b89c8f393acd2b0904abecf75983aa546b2889936ae4fe434b922ef51eaf70c24364e3ed0d22ef77a8f984904348f55d8574289ca1a6f93a54428ef1b8e66b4183cd1d5999e7c84d938f54cc60c747dbe49e1667c93471309fc09588567058e91d7ca150ea1))))
(br 93
(br 96
(k 8 13 0xa710d465ee81a6425a5b1f677868f78883ce22955390d0a794c4488a1532c31295ea1a10aab01ce232f929291361aa910e86a651e15253ca47511d40d1153934854a89092a749fc429ed42ff007388bbc6f41bdc8eba542264a93a454932874785061b3d1524d1112d8ce30cfe754abd43fd1f33ac609f07968ff9f8953a6061de47c5c98c7c9c8ae21b294cbfc3a606938419330d3c91130926ae1f71721b1f132969234b6969fbfc3ee7a446523092486a2237a290721a41d0d9e9e43791e7fa1c779257fa5420d424aba66611f7991d8391f7dcf4479fe86bb45861a74ca6429b)
(br 131
(k 8 15 0x4447ba0423eee23d4e49c4cc7c8fbd9b422f4f4791797c844c842a64da7f11e49424719506aa92ccc289fc9989f9c86a3dd9d2a4fc92a464f23a3cccb47cf2b51de5b50d3b4a333a58ef45cb49654ee66ed2caa0bce7a14388bbc50bce430909f3f91727e662749f8f91749c7f09526453e678f3192f77a2f111de5387b5483dc4452d4e712052a46cb4b625a54a549f2229d13e2749f88ddc4a88f4e9648d3489927c18d3ea71d205d234f2a727ca9988c51d6421d6228f5e83493e2ca744cb444f87317d524ea3c9089f88933ae892c45212ca550a24283083909cc3f8359fd3e1fd4e13d9ba469f3994441848e669fbb87f20d4e1332f3cc35a14e66d2428f89f1cd0a7b50bfc2088f13ce25087fa146913ad527e662a2710e3315a9233541cc9e9fbfc50a3234cc447c9c45eb64ac76429b)
(br 145
(k 8 12 0x3ec4f906f72ca7dc242562227c4f1d24a9fd42f5272799ea2743450a9525e18c734fa860a16cf5242a18693984bfc5a83fe568354844506d11c47da5e4b4f57faad2a2127fb140cb2496cab40c753a214bd1117b8852f5ff53085418832488323cb63fc849fe713fcfc222f58f8f57b89cc7cf57fcad321ee7fd5c7a902b512a6597b21042a55fe631ee2f4857f9cd3e5f1f62648f7b88fbec4c93ef76192727b1726250c3447a3e749ef117a8d53d44f897a84508e731b68ab9e89596c144e89d4c49a4f49d50c347a85ba59314292f151b3a83398fc75fe6d09ec7dea0c38fc45ee11ea910a9f074b163e42a7484a843d4692863e42995fe7b)
(k 8 12 0x1214a8854ec148182fa76954844aa42ed415df0916af5095235033d61a4750a4956984bfc968992763e16c778687bc74389430d7a8c53a5374f4819ea4f4f517a969ea2da58a13d50b1d27a7ac5c25499274b64e42d3cd430d7f9b42056a1eab5559050d22bbfd522a45aa04854f827a3c88b144259662a053a3fc618a77fbdc4eba4618857fc141ee9d6191f215ff971057b89d2849f8fd8c2ad6a548812153e3147fa053a5f0f7415861523153b1f13e2ca15ff2f3d83fd023d56aab03d50d28934815aa7c2090247c1354e1a51f11618a723e889341df11479a5fe9d242414f7cb94e7d876c844190b610fe53aae5e7aa84db31))))
(br 105
(br 127
(k 8 14 0x27c2cd1eab26442850c25322e53a10aa12749f96699979ac55a6213e55935a25c88f90b094344793a3f13a6b1564893a4fcc67a223312f488a6417d1eab979e434416c9a8f54888a962d09eccce241c249ca127f0fe2d9ea855088d4c91110aa123ab94ea1c23e2223a88a442aca9b691d446b68f9895b16709445a22649d5cc14344be4189d5c88f0ea992845ca764e2768889d2f8b459c7e732123a4c87f204b259d2f20f4b8f82160f2345c48c94246a31d7c91d4957724e92be4153414768692c8c49eca52e3f078483f8ea1ecd67109a4e8853f8aa2747f35a84d113a819c84f09d50a3e27ce42044f4ec9e4295)
(br 122
(k 7 11 0xe90854a891d3c99245d33f11d9f90f0311b445234790a3ec9fc2c85a47670f933d3f85cf52a42c6f2d5d32709906d3fa85d223ca0a72969418ccfc9ec7484c8d2b1f1f216b1d8193d23f238684891aa727c1d632991419e8ea20c6da8a5496895959665067e6b27e5a91948ba6162af3946e232f)
(br 92
(k 7 12 0x27a96d3d2707f595428f845d2130a465b1d20e45ca7274be3dc144760e22e8ea54e94167e22ea5a54e9263058f931263050a75449d98c765f0302147f8ed44754c87f5089cacb1d2728289390d3d3a1ec3ca1c5090b4752a7f5988ea72476caa1282484918ea0a9d98bec508539bd22122ab206a71092888536a845095717133a7891254a7a88a2cb439cfe7b2f3f842a844bc8e39c0d3af9)
(k 8 14 0x3096c4b2ac67a6449c50a22f9838a14edf6516069d16627459ce49e166a130886931346ca4156da8cbe067f13a888e209a5b06b599fd4285232206a77c855af4cb90881c6521042e26322832d40e4af94a84c642fb01b54e6f97c0c47853cc53d37be4f207736907678b492a231f0a72553a2750d3b9bdd220a5597c82a06cf222236734f87340cfe2367340d9e206839b44790397a4eb312f81b3ec21cc7c9f7270e681a7c46e0e8593149606cfa58b43b97a32cbd398a5a544acbc4ec16066f1f63ee7a41dd2414c2255054be071f07ca7c27e63052e83fc652a858ea448e84cc74f282a4e1435f83a622968711d83a5498c1606242612bb3149432c854952224ccb4a883a2e7f50cf5f20a18bcf4828854e52ab303ca9e36cf0389e50548842a1d2150cc5db09))))
(br 63
(br 129
(k 8 16 0xc6a72ac9f47c82c240e9aea4b1193a1229c98d443a4bf1d331416a24d17e7492d416a2611254abb5f2511563a5325f07624c82cecb62765b24c733de2223b5d46c5cc151913397a0a399ef111ee4dcab3ee5f31b089f0fbb0a4a9342e3e4161227c931565d42acc2ad7e4a831aac992e8e6cf1ea54662828ed4150722217e8341d23312f85fa14ff0234e71b4c57e2460b096791b4c44366282bfc768e686c2486bd566a902fa9c9f4690927d263452a47d091448f97ccf48ad44151b508ab1cc3f11128d7448c6e0e2849117c7d94422ebf39c6c84923057c8849ff1112a21b0965a841cd7e4aa0a9167937156912847494e65884b2c82272f7415426d12f23abf5550565b3c32e3e5f09e3e50584882ce5255c8ab7f946629d)
(br 123
(k 8 13 0x1292528514e6107dc9c850857dacd2a2654ec30992bf392da4629d56ff13f29c184c683509324e42c8de4f2152af5132a78c12cec232d86304de798ab17c174c6512365387655acc618b3b088da84a7798c1379cc4443b5985d304de7993e4e12c39096558bcbf0b31d8969513e18d424f12960907475678107d98ca20c651559323ec3ecc695172ab59c9d0a9109f30883122ab93ad4938e611f7fce542488658d2410ab7fa8421c692094327368be13c2331b7c9214464618a5f29ccb98b0c28672124998c9f2b91239084ede68fce4859882694f3188bfca29d0cb1ad867f87ca141c6627cb0c958d6ff262f52f8fb2ac7d8d6c3156ff06b2ae22f55990d0d7113fc4c62e7f91b1acab88bd582a9)
(br 141
(k 8 12 0xa0d649d2444eae418259ced865cc2c122b361c143993142895938a141d3120acf4e8b333d530917e8ca4a2741bc8598a463a15d88a5b1723f056195d3b44eb1490cc465a3f258488f90a47c851cd949097ebc9844abb447e4a42a7572f927a0f94a97320e7b271423e52a53c5c55d0a2629d8889d24639a4543378484d1a442d114aa0a8509d4449a17e9d3489d1829918259a550a2b22296a4e17f3f12ab38f96d86f313d3b5524c93a1731713a5ac9c3064e83d952627c849734f21c369824195f3cd6668c9d4212a82b0c27eba4eae494905afc263efb085a863e4f4a94389cd94609d436ca55923a2465284cf52a29c8ea842554213d4e911172f98249d66a95f8a2accf9132868e612cb31313e67e831326bab9311843ae1537a2b044c8c1378fb8fa44358c14aad65ef5)
(br 153
(k 8 14 0x2accb156658ab7d839bfc308e76f15684a146586355c9e0e196a71969f2adf251009526c9e762149390b2f55bfcb60e2a110731a15f6b3041a84b641d9655b3c8492224497909244957c9446d5386b0d21ae3efb4fad42721e8e621888735081a5e67dc24b913735956ff276558ae9adf679c8c1099cd954207a6b8f92f88be4a21ac61dcc6f15661c9c838de9393c9d8d6659ccda2ac26282c25e6cb67a7442484c7df6414a155909658f9197093fd9e41cf92460c72b1224692b3b2d888a1a4d55bfc21b3b20b2320a637f93141612fb59aa4174fb1cc958f3558a1232857dc9d2243445e56f961892a541ace642c842d47348e4a3b52986cbc284c2234a739ba5fec1)
(br 57
(k 6 10 0x65a442d996a90a260a643053219691122a10be09c18a5b498a4a29d27c840c6513cc6f4885112b2470b9fb05422463194532284b92453ae91f22d8a2be656bf)
(br 177
(k 7 14 0x20eed216f3121345424c63efb01b8aa952fd0a254e92fc5619e5b10eab5490b10e5faacc34e8f94c43ed8655b04b98c37c8ab3ee629dab9734c424cdac31fe1322b61b06433913216d662cd5614e832cc4caad822cc84aad525d1e619ef3848cf8584f6129096c27ebd96d3aed83b2c4185f33d520b69330d3a09d7f8a9849e556b5)
(k 8 14 0xc14c8a93a5061bc94bec87598ec838a94197ecb091484f243863066fb5faac4c9374c4c31e630e167dcf4f20b37d8fbacd74c34a83e6ba98a0cc37489509d9ba46e914c41a4c12a633056628506fb083dcd311f679cf4f2ab198f932c3d62efb5f8792544f12f42ca23ed821fdcc4197e7d9964bc3fcfb979e4bf55cc44de16c3c98ac5495632cab838aa2acb52a49d0fc556784aa42f30a191becc31fe55095838fb61aa566274ab088bcd962a556cf1f63cc855588491a792fd52b3988489869d2a45faac4197c55b3c308ba1e48541d52b37c82f822aac9a7906f539323bba4bf1421d566950ba6112a5fa1432d421bd4e4f018c567955ad42786593c49a547e17e2b18c6593e6261a74a25b)))))))
(br 57
(br 123
(k 8 16 0x3a8daa290a419fea1119948ff3aa641ec82cc59632d264c6221f345484a727d721b43d97c7ca9dfe9d0d63d87e6590a32c4a1ac7b7faa453cd177a5617e932f49630c7f91f271ff032d8f957d9624cbd041d26248ba4f5396c7f97e41cac27c83ad8c32631d53c6c23cdacbb0853cac09ea74997a4b11e0da598dc4458657c83cee3a4f5396c44662839f2cba584f95c751429d0f918d2b508c11039dc1c1d582630366d2d86d3e44fcda7ca0f2f23b0365a9cde28acb0b61bd4283131889f27fa3c27e5f93a4de627c3d9521a27b4f9343d93e5724d0a91)
(br 129
(k 8 12 0xa90f54fad47ca1a20d4b4de6213ea73785742a44a3867c24b97793b24b092e42cb3b5a8cf264b2ced231d83877a9cd1314949438e89d88cc5fe1bc37c74868992d96662bfcb9979e4435fe27c9b5a86d1328887b2d8db33262b54e84ae3a47612d10ef84ae4979437fa230d23688c64476c22a49f0ae5d4291d45e5e426233148c145088d27d520b94996c4f9266d4e8a75ac2048e9326260cec204750da6f9d8662126d0daa109e9d4996c4f91b8b8de1ab3f20a20ca2f933c4953eb38492c1026f53896cb48afc4f8f91ed363fc42d4e5084c652a71d5ea6f0617c8f69b4881be16911ea7fa847f8ae498c29b609193fcb924e7fa6d3ae9)
(br 147
(k 8 13 0x1fe659ea3d4de911f223dfea91ea3d486cedfe990bd32d3616acb5386595c9312660a843cd6a3e4f348a9c45df220f3f799fe9d27c84969964c5ea498f91ed361bd4b1e685d149dc643fd9e3cd0b9191183a641d4de7fa847ca4613c8fad8f91ee8a3e4f311f078ca6d220ee9124c2b9262d4c29b25e134759fa858222f1104dbe62252d3785bcc21a8ecfe764c6230722250bfd3ae912229c834d8cf42c50467a5f3148c1dda19f0913a9186367983112225a9094444dcc52290c1de62748d8e985a9c22f313a65a3a6229b7c8834ec4c9062229918d4e09d98be4b39588329e765b09290abd445330b0f9234632ce5a266229b7f9e448a120a74253f4893cb37a82454e54bd4a289d8dbe62e4ec1d5224e96c429edfebf)
(k 8 13 0x484bf0b30d41c9089dc85174461a43479167218ea6c429194e92183ae46296a223210f6e20b35f8cb286969114292a229d13188942a9a29218cc2445d1d4d86b1ec4bd22b3306162665c9314884ee6291a59e60e12298a8a2467a792768b93b2184861a129182bb48b91790921414275075756598a463a3b4c52425fcc52584917618a11bc8508550a7572f905f942ef1317788567cec9b85fd1663118491145d862849d5cbcc4c4c17784f90a9113eb51ae5e0479268aa921a18297d3c1b89f178889ba2f4584a457ef5))))
(br 123
(br 39
(k 8 12 0x88b0cff10af512643a84114677a8930a26d61a9c14b49a55867a88ea969353ad42b8f60b44150a7b5089396cf50c6cb23a7989fc9c3a91d16d2cb641cf324a4c659bd4e46c24e3afb16612e0612e962d1bc2565227afb7aa153e912628c917445ea1edfe1ec3d8943dbfe6623c47a6a7b5a8cb27c7b48aa41450a27c4c4b68788818c512f91d83a1d963584c50d36b0c2460eb90b99094245c90a1d0248c752630c3fd33aea14829bcf69d)
(br 51
(k 7 15 0x5b15cdaab14e2684d7c8be831ec2ac831065593f31368a71064d7c96624e629bcf7031f24f893a84f66105f41846df6b34f8a127cab3da143d87b29627d2d8db0c2f8f6ff0f61edff3324855996f927c8890a7b48aa42a5220f67caa52a1ed3eb524627c5590f27263033691110e6b12a53aadf23bc910dec33fcf69d07514216d2a6b438a1252438ea953d8951eaa1418c31ec50a0d4ec1)
(k 8 13 0x26461cf446533291424d1844ca7a30cff9489a23b3d4a44d1e8a130ce4475ea7fc0c818c2790f623d564c830bd4ff50a143fd1e4988f12f6090337bd54eb50ae18d4e17e5f4984d12d4445aa7478a13d875378478b3b0a9c53888afd262ad1f4b30830906a126420a889351e41d113784d1846f49e6624e2eab4287f98c4717c9929c539de29d7e931562863e7b0755594e6f81a444147fd5c7fc867230a0610e81093908939c8086728724e066d9885f12b778812f8da8723e46484819b481a448285f49ae60e236870ff43aac2550e6b11d4a88dc1d72937c8212069109fce485778c6c33fcf69d)))
(br 129
(br 39
(k 8 14 0x1394347f9e44a9426d1fe061469e4574dd5c4345d2d85d4281eceb0d32d421965b08e14b8ea133b49e1a931bd4e4bc8522f091264bcf76302597d264bcf73b0f6ff4f8948b4630632d85737a548b9fe83ba4599f3054da4442433c5f2dd2c93bed261079dbec4a9ed3e12230be494861748939ff294ab04828c27b4dad417d3e33d074383bcdb090f95c84957f3f84d14b507c84abf84a452633ce93fc82a6a378944aa0a16d3342849e7e9137a6b5d3d9332d47f86af90e9318ff829ed369d)
(br 51
(br 78
(k 6 9 0x27c4759e8707710243cc4da4ec92bfc6f6782f91d397caac11c6a9b1222f91f7f8ff33c849fe4dcc4821b4829f267c6c678ea4b4a899cfdd247454ccc889b50e7b)
(k 8 13 0x2ac5389a8305d15657156754a84dca42bc260a1bdd27b1061bd5620cab2f897a230513e36ba4f7310c61421e5330b32d063d9114644ac949da4e6f1ed56cf0ab2f85d9385ec2c7b2adfe15c2e88e37c7c8ea168ba7c74bfd36f91de5f87d9349b254538af0512f0c33b25afd3e1e42acb67b1de9b2eaccbba762650e21dea1edfe3e4439ec254f6ff998ab20a2c9ec21e8af5248412647b20c871da2b8ea43d14598873dccc43bd4418571d4f6ff2d81edff050f941966bf07f95cf641a5522a9131aea1a7f8f54c43cbbcff4d88f9de9b09a3abd421d36ff04d1d5ea15dff572d83ecf629c5a95264da132438953dbfc8fa4e748134613cbfe9647cef43a6e661e499ba426dd25f91c8e9fe7688e96c97bb54e4a4ab18c9b0d1064a8ab12a9b268ea1344d9fe5b5397522c1))
(br 159
(k 8 15 0x1294ce3a790c2184daf51563d8794dbfc2b9063b9263a53224c6f5591d4246f538793a449afc748f25fd948e26c611d42f8de4da9d9614e19f0b2ba0c7b07b4a9da538ab26cea6f2e8ab1b47b2cc5111d6088336966a717e9324e7f82fa4e6f20d4e49bb43b879254a5c95de5f8e92f9341ed074a97e1bc952fe667586a4448891134934a874a340f67130652950de4a8ee91538f907e749294ab0536b509912aff5589123566414848ff2b8ff3aa54f61e43a8c12ba54bf41aa4408b50db0d488515335f931828e9255feab3b82fc964706d5f8814a97d26104204be1449137a54e93d813be5369d)
(br 147
(k 7 12 0x98c34cb0de539741f259c7cffb38f997a547ca0ee90934246f5386f55966bf14e1f29b7492ab512f838797c82ba54f641c7fcbcbf3b90720e831fe7b43aa44be0e33d7e7493555d0e1fe873a4504fb98afcc64bc24a931bd9ebf23e97a56aa314e941ccf0bf34947978cb136412455d3b6827dcc4f29d)
(br 171
(k 7 12 0xb320aef20a29d0e17f318b834a82bf4144d93b5f87b82cc4b3778439374b10e2a6528bafc98c163f091de2ce3e0c697be53ab91224bc4d934cf8592f7c85f90e4daf426d225ad762ef5099255563e50e1669521c8fc14f62a4994183a64a612cd36ff)
(k 8 15 0x9a94bd4ff26c196629d2a48488e4bd4750e1a65a7225e77a5476a5299368474e50a276ff54da41de9b3c843bfd0a2635518c989e41ed0a4d994994eccc37895848837f8ef276ff4dad47f8f53fc7925226a16d23fc9b99841932871de1edff335494351c33e5262d744dcb43786f06d2c1bd7e134bb510ba6117e9789dca4c5ae89b968cb11ea369023a4c6f5f89b3e4b31de97c1d2a3fdd38d10a2fd064ecde3bd3733488ab29c379069519e931de9b5a8ff1847f9ea254f242da47f937330f90ae5d32c83c352a20d7e41cc174876cbc59a0f4351c1ec9b3b0f625ecf948bf62834948ed96b040e174c21328323e77a6e66910754a8f941cf53fd062ac559ed0ea91565388f9ec834a867a9d263e4c14dad73e37))))))
(k 8 14 0x17e6d53a0c9b27c4f9367b0a1418a13d93e1ed36190c62cc634f8a1127509bcf61deb31ed364f14e2cc631ed3e415366113220aa13d8b30bf3089a7b30d3e3bd0513c954da14438f617d062642fa0e8a998833e4b31ed860be8312a7b041268ea872d8630be8324e428cf41495849ed22a908d2f8f60f6952454e1ecc34f8610618f9ed36b50f904f3698c32e825c9ad3e1df0941431b0c45df2369ad0e09d361bc85a0b373ec6786343be4858cf84bbcf69d))))))))))
(br 92
(br 78
(br 60
(br 144
(k 8 13 0x41c939ee83a131d12a8fa765e9714ecbd21883c950929ceeff1d63ed25168eb0ca48a4cea1ad7b0b216849e24ee3a47e0e3c55942ca0a3afb42507a190941ce653c5c1ea4e1a84ac544da5c5048e7d9ec516da9e926722da98c5430a133d428a0c1c8bc2d45455d226307196f342c23e974c6f623e974c672ff928745e8630ce872f5fe59461cf4bd918499145ed642f53d74a4b418b87ba1684cec4c6c3170f62faf63ac522a1f693126c25551509e8a926720be358ca690c32f4290720f171d683c2e4b35)
(br 152
(k 8 11 0x499971520a8e881c746b6127a47e0a8e9741268fcf60a3fc9347e3ae90a641ceb3b83191475328cb40cbd2ec948194b57e0e17c7712e49ce5252161245d238292515f43829c0e768bdb4838a381cd63ab12c22cb071aca79c891ce448eb65d828490d6438a85922a123077697c849ae4a5111781876a474b1db2f8385674aba939496da9ac0e3a1a4ed45c28d0a45dd2fb3de2a3cc554baed48e1247d170ee84934188be4552347cf6651d24bd0a1d4d60af1)
(k 8 12 0x425150f62129f75a4c8ea2a63925455d69712e8389ec8d1782881d7d3b45d61103afac3358e883d24207174b8fb24b1f43c768216d918fb4f60f3927a81a14b8c9612b12e245d1db082074717b1b83c7492c56824f4369d62971d4f60f612e32584a4430cfe4750b27b0923b0520a424c3aba5c9ca126d9f89cc5d1f22f090510ee878f89779a2f2583861a2f0520f25139b6a4b09918a31f7333a484c962af1)))
(br 159
(br 61
(k 8 12 0x14f0b24a90824e76ed3ad4674c1c5cca7519d30308fd35257c9fe28c8ca4a951463b46f4ae3c4621676c649ac54839ff25ad892a12952c64e511da162ed838ed1e33d4861209e4c4e92fc9c8ea8293c7c908a7aca87077c8e92e29dc85fe6310912583a07732da6e9189ba470929e1610b152064e543097f9d4748ba212a13c50a2147498446cc342897266a13a4c355077428c26194e65ba81948e50bb4a730eb705)
(br 63
(k 7 12 0x3782cb0ca71488fbe4ff928368be3b9252c975321dc84b2d1f20c840c634925da538430431b49a2c9cc10a349352e6b37a842d98617cba14e631d46f32a4430cbe2646f258994250309981a0eed48d9647c61b1418a3d16cbe24cce0be5b1bc96598d85d47ca086f39ba616212c518c6f10430e16690ba36a64d6f1135494b24958a1bc37afc3d359223140eb32be4ba590de45d866b98884ce54251)
(k 8 13 0x17436a84778ba9b0992286f4f8631bcda0d46f2e97c62925266925089b658e92e325819940e939c2d421bc2f4be73519071de37bac5e97d3642c92932266ae908c210392915225f09977baca68921267247c48bc483cc64a51499d4378e92c4c64144b1463a496991466f041748e95898cca0294c89637ba4da28d2f246b11470b3a8244a1519bd2a147250d64a84ac8cd313bac314ca1847a5f499dc3592a1ac95348ea30cf1086612e817f213096235162109789625bab9d6164424cf1b1868bbdc58bae425f4986f264848eb37a843b8be3acde84ac5462646b059619a4254b23496250da4184be2c8494be7f9ae560ff35cac6e0672cb0c30c247c9ff252dc848b8de35b1d2e85)))
(br 49
(br 61
(k 7 11 0x7d884a84fb3a6bf27103495092994e2065329edf0703f92e412068d9d75f83a7c465da538acc7606484ed8493323b031d64bcad2382bbc25c638fe4bd0c671db8f1193d484908943099c4f52184d0e821865d474ed93c7c47e722790a29c5330c9793877284526428575882bec42a3f256991d273053a606ff)
(k 8 14 0x9317a6f186ef0be9f0952d97a25d420a17fb4c30b1c49a5cd602896c6a61091268b2a70f91a8f928994e630c5b1fe185f2bd32c7f9318e9627cc0cda1fefb17e778e6611157d9f2c30494944a2c94cd2870b14d8eb1d62fd4c69499d44f839caceb138e92c447c66991d258994750c234a1c952188fb4cc71ccbe7704a9bcff164737c84916c86484c72f81ac8aa13c4218ef75985360c2588d40c6421a5625f4984c96c77bac2f9bc8ca367b98e3e4b1759ac164618b87f96586694ba14488ca124413685d06b24c542c8ba9717a1a6fb8f91b8189707f8c441359b6d6338e8a13b442926fb2567d865498773594c8b8ba4c450c6ce6a70329cd4241d7a3dd1b8f9bdf212e6b08228994359b53e2360845f10cd6fb3482f8971ee5f78a147bb2c4945f1064249ca20cb1548c7d867f))
(br 170
(br 16
(k 7 11 0x3fd0507b246829883990b3146e0a45c1cc16420ee610fe8584bac85a2e3d85d264511f621495619ee0a9287f5b6132306b308ba3490921c30c14f62425d1a4fe27298c1445e1682c850942a5c21c9c9fca2073053d827a1c504d6539ec21cf677309412f4769945d4fe21c7f3b8b4d20ca5f50530c843b92a4b8f6f10de84a850b15)
(br 38
(k 7 12 0x12f3907dce49ca7b3391cc447e62390f14c50b351052ba42c5dd64143090afb9190310b0598c64438f6a0879848bdcffa6d05312495129b4120b3114da086950a62499c8789f74d0c305595d222ea125ef142c541a84a962871ec284da14cc249a68511241ecb143986721e2950e624687414f6912e897284611d69cac50b09)
(k 8 14 0x10b48c24d3e652466d0da414651b56232c9361853d1f8abecff34a1c24cca2e8cb24d861ac298d66d0da289953e1b45d09740e2e9ba4eeb132378931bccb1522a938e72385828bec3fca242de2c31f6859bcd27f079a2efb34a16206451a442c8b97cd3150591a4b6164fe97789421a44ba55628521223efb91a161099e945fe4dcff26281a2a493a4909e24a9225d0b124a160a7b093919173de2a424424e72304136a5e1966d6182d10c6d34c5458a0a7fa5d0e1feafc9c85af448e127fa1c0ba61196eb053d8929d21fe5f9ac5a6905f5e90b659741457a14596424ff509b44154242d9613e3dc150b5e994fe24c8b8ef7590c9588297a5911734c55e20ce34a4cc224d625f119358fe3fcd2971fe3ed7a284979ff75829ed0a37)))
(br 38
(br 181
(k 8 12 0xbf27c0ff34c5486254c7289094b8a31d2539cc30915619acda870912e8a13c4d21f65f8d3392625d2886b0d6619a52e142490a13c63ae9369fc1a92e22a4325d0e0c24325cba28c25cd64f06b50a54de850e93088226c65d7c34904860d64922a4ce3ae9369dc24433a544646515ad8931fd7a3ed0920e1f72f41cfe19e3e425df1d22a84bfd0e1de950a13c4ca142fb30d0a5251930dd47d98618f2f3f933779037fd6e0a7b)
(br 192
(k 7 13 0x1ef170a797962ba9d21748fd34ca22f2f42d742368783a073527a52e62236fb07b179cc144d672189a0cf418e8730a623ec47df67b1cd235d2e81bc7b7da850b191591b69220aa15053107d9a542a0886721f34d41450d5d3f8f6fb29dd207b7da850b15098d2c7ba689ed340f697ab98e619c858a54ba0b2a11850b09)
(k 8 14 0x1a9d29f1d25d0ba3283e44ebd164c24745d1946998e61378f913c59398f14d51912399c749994663c54d20c247e929889142461b08d44911518f398eba4da8709f1a423a6f34886720da34a849124863a671d0da34c55d20e6912128282ccc63af12e9fc6986f998e9539150da7cccc26e63033ae2e2624c69a490db391761277146475d21f63eca781c7425cfef93fd0e2b7314643ee73152889110358915988c3789943fdf69987fbeeb661829ec4382192e3d93c0a4d63da54de4c498c142558e99c749aa6309588439312e965e21dc999d70326675cbc4b8f618f1da8c64c285)))
(br 27
(br 192
(k 8 15 0xcb24c50936bd10b4d90542441dd2690be0bf078fc2d26751150e6f90eb611a8219c897c55d20cc6924e146fb979210e64dc9c8bc6e62314699b656f95e87dc1c4bafd263bc83a0b2f6587b9472f0677b86f1ad2e9506b4b9b412c5e4d84bd246d35b1e3e870733c4ba74842d155ea0b2f20aef3feea47cff06f97af48f8d37f9d6822a663cbc7ca171f12b50bfe4e7b034a8434904510ca219c8594c80754ccf61611f7dd362f214148fc55d2484f118a3c462944cabd20e4c60a42d2384b2cba7f0ca508c211c620fb348c2315e82c472651278b9a52a05f619f6692321f9849e4245087f78cd43a8329fde33107fa0b490690ecc69a9a8c3284619ec84b285)
(k 8 12 0x2849332c509963ad267512f39831e3e7fc54861271b12c50926fb32ca21cc3ed7a6b3682e9ac731b42c8ba398df050db073fd2e8722e39834a840cb1b7c9d6bf288cb0e646e63390821bd4228683153c4da23e6b4b9fc958ef4a8bd4f95f10743863c1d7a82cbc5ea1682bbcffba91f3fc97a3e7fa1c85a3e59cc783af6827b0d22384310b414ef3feea7b25697358310f118462bd04b3d91721a544f3283fbac35a5cb285))
(k 8 11 0x174b696d27994348438393318f2309e4ac54a213c950ba2531d2e870de12c4f0ce59136611a89b0d6a3218eb0dec74ba141acba1fe7ca0e4f348a12c8378d2591752e0659ca844e69e20f254567684bc425f25328929957f31289fc48a8a208439845907f169a48677115ad88ad6ebe3eca29d70b0a12626597c0c90c1d7a26277a3f034243fc1c83a13230eeff4386119431cca7f206ef206ff17a3bdd60a7b)))))))
(br 75
(br 54
(br 118
(k 6 12 0x7b1fe849ac8e9a42687b41c0c17539789a216c6b0620b228c7cb634a0c47e128e9ed62951666a810f1f26a8ce2910fe16c7f1ad0e990f61ec9138932a1)
(br 142
(k 8 15 0x2c942285de74c1c3d65250d570b12130859c0e5210e1c9476710e31afd4b2692b035d2cc74d095d9d4b8fa1cabb683fce2a12969fb2c2ac78d944732ed290a167a1845fbbe33091f284a162163dca5fec30ef8fa0e7f8b123e1ed624ad9c0b68718e3f4b81b4432cab4090a32ca3388854a88a98e489cd424b4818571b1032998637c2d621d28310a1bd423b32cab30818c6f508ecab3f85085f0dd0a63061429748735c5c8186597c39a85022850a102e922e87308cb03b2f96451a84fe3fd19232871fcd699)
(br 150
(k 6 11 0x50a2af90f5b0a730b13e4d49a359030eb408c6a13f921588ab19683244850d2a13083b14c07f2694ce6a1081268c209aa31cd625f37c5c588eb2ccf98a9fe24258c5d2985b0c5992383858c5e06d1)
(br 158
(k 8 12 0x4ac2c85ba44a6160c24aace2ac314148e0e0852ee141fd4647dd235d0e16484908a1a0c55fe9908fbfe2ad1083d0e7e4ad1b77877c6d7e27f270cba685f2e8ff1f7c91f05177e141564aa15de25677ca53b8fd0c1568577bae162549395557d2b9d8d11fe3e851022992a4e4fea17fc243acab1ac5554f84a428cced0a0772b1a6359470b8f8e91564d3144c9ad96081a89221c499a0c246193e8590b63ca45444cd069b157a835c248ccd41a6824f92b7ca6b1508530829bacfe35df4518319c506429154317)
(k 7 10 0x2420becb47c556628fc85f317042c5dea3465645d238f8958eb9bc5cc37c94b22ef5095a5c7dff150de9a8c52826896c91bde42264f31d3178ac1c2aeaa2ae623545896cc39d8a88c32127c8ba659646d171621976d8acdd0714558cc5421277cc6c93c8c5049f8ac5dea27f4b59d171214552a28c90c6cfef93bc48676a5bfe3f09)))))
(br 66
(br 46
(k 8 14 0xff47c831ac859bc858b382b0c30e0a1ae169909a6286b309210993391d22485631708e52d3f5188f9ff432fc94c5c416323fcc451be6ae3cd071fe79d952912a3fbe64211c591add7090c326290be62e1f3258382467a30b0e0a254470a36250278964518b66b84d343586b8b835c5cde3fcb109a2facd872d10278951184f1c68812c5462a2811f2b1216f16384d2cd22164b3166a4a544ca7665cf49b90991b16431d)
(k 8 13 0x18b171212f8c538b0c455ee818c382b44988a7c7d36524f15981ee3e47de64fdde7bc142ce2aff68832ebf078b895a52eb1969c91f4e4cb82814a0439b2a5475c642cb059c9967f84863204eb1fc789bc47d2a1e4950f1829c56612af9414ff4db0c94a0e818f1524a18b33182b465a4d0631c8710c641a42430c6570319fcd64f30898c0c63a42612282292130c5cd228c3f947510958fa521c6c28113284a8484986b113b95a2e4c85961c847a216c7232910632d9fc81a321029506f03206911427fb482fc0c451bd470908a1ee6b3787b9ac37a8cab3f84999c238ab7b98d224f50563c5c9b1d))
(br 74
(k 8 13 0x3563e31a04911e42c4de3f85923e838592b9bc6740835b2cf242c16263408f257cc53c4df17063408d23cb0c3c8d649e3ed126cb44960e828cb47cf58b8591acf50f6359861fc8737c7e121fc810cb37966919e90b4f483ac4348d717055c2e8243831144913f9bc0f6912690b58b0e5a5d091318e90538ba1231378870e93f9bc74934378fe408f4b21fc8107ab1d6278a4231042652829ee861fd8974966912e92520c810b18b974d2354e90c6299a3030d18a8d1269a4f31d1623c4b21e31f1ac35a1c439ecd22cd220a248b146b16448867628d6830b3488b27f2a842d078fb543c4d247cc581c94f2ed)
(k 7 11 0x92c0c691d227d960e2632da4458a4a309861a4cb3a4618c31f9e865cf44d146908d4e98ea0416291093589e5da1fec311540875a04799ac5c147091094a54691388f2ed1463dcfe1fd021647f3c8308f2a68d4e91da1e69630dee30dd27148c749a24a8ec0c908b630d0e0c435a7c9098cfe9920e1e67a0c3218ea04bac5))))
(br 99
(br 66
(br 54
(k 6 8 0xfb2443ee3ab11a217c37d0df60d6d104d2f914239be2ea30de0de830de7f8b8f90ff1d7da8428c872562a8c8319fe3a99)
(k 8 14 0xa31d6a11366111b8292a06c7cc8d36c3097acc779ee0a1ee16d10a341cbf171232f9f23e5218384ac860a11747cef4d9464cc2c3ad669d9178fc1c0bf593ad174d91753d462cd33059e9741ed2f8293b859de1465f2cdee13442d669522a47c59bbe162542f8f60a9b618b32168b8f92e87cacc7aa30f999a84df2d0be15c7b9f26b3786f22f1f7d8750f945cd26123efb4d8758d43acae5f4caf44fd464d86f24c8f9de9b20e0e22a589947d9a42589e3b93b3598450885cf515788c33ed623d09b2558612a677d934185363ed461dd325d599072cc8a9f61e2c33ec9a3ecd64646930a6c2627922f3f3791722a8c2562a948c23ecfe992f84a8c30511b82b0c3fbec7896230cfb4d8829bd465d06f51af4f71d))
(br 54
(k 7 12 0x6f7da045e84f10e5f268ee9112221de207783a171d07785ca40f63bce63f09588379d4688a63a4de4b0de1ada25f51a54358ee4893b49c319fc9588a8d458926367d9bd06a111b06efb0e66b508299cc7b4887f0d67b142834a86b1066906b39a8442e7e84837c2ce62530b9c88b9f6713a62af540a7c204871fd7a1fd422544f51f94c247789568c1cee99)
(br 58
(k 7 10 0x1c4e9022c5dd2911e4379a22ca9ca547f84924269ea264a33b884934f5146779e9742862e25482a6d86216a3284df2d0353ed2242c914d82460f210e29cc5542bd0ba3982ec7cef4d8a3272790ee914a8344ee49c2d32ed)
(k 8 12 0x6b154d3151391e89e13996a3a3d8aa047985f8588f97e0e771da1f678a12ed28849d6c83a3e57829ec0f7272e87b118ee3b479974ae11f2f85d289ec7726a443d865498513ac7b7a87aa4449c844edda21ca63d4def1598931dd3206b194a613c5537935427f0ee9491f4ec498f5298e89ca53050d12060a94c743c61268cf49a1e339078c7e0f25769e41c419ce22a8f941cba5709e23eed3ecbe4d06a1347f20a613d8309ec989ccbe9f0aa08e41984ba1f64d518fb23f1b82a6d220fe48c147cc5430a2a1d70541e666f23e21d22fb10e4192213e611bce614428984219bcff1750840c54388ee20a832a841984ba9111525eeb8284720493859cc7b897c15d23ad0b05b418c7072e9fd32bd))))
(br 105
(br 66
(k 8 13 0x2129693417d231d58a4c588b3266488fb369d6b13786d1250568a54135292526da69151d5295e8aa8f2bd0f31d2330909e418ff3b8389633f134bf172284e656fb20a7d8fe9fc7ccb8f29fc1c2f8eb3583e67e3fdec463ecf91f2b1286f11e87590c5f38c5cde22a9793d8fc148ac5cfb68a8c1ee3a0da3fe133d22e3fd3f51c748a162631626d0b143934c2a12522b822a16b39e88aa041ae2af15e93d23ef10c69f86b0709130ace3a232bd1ff3d27a9f83fe5f5194c74da99)
(br 60
(k 6 7 0x2048e97a930cb2e85d8e909216f12071d3686f2ad7a910d1424d51b67a22f071d234673151d2498d6ab082bc63e81ace3a95)
(br 72
(k 7 11 0x1270d5aa6507b2a90340848e0af11cd2d3a9341345888f97c7f26bc41fe3b034a8f532c5189a658ff425eb3d0c2197073794f2d3a97455841974ab8283fd424d1d50e22e5f1bd46bd2761de4e0b63c50e3ba9c98aac2ea8cbe102988646123a96c0dfe2ac5e8ef6f08bd345897499a08772bbc43d54e730951565f2d97a3bc9cde6d)
(k 8 11 0x25b3911f3b88bce4ea13f36c55061947509a3abfd0ea122a0db157f82f65e4f4987c8dafb0bd839bc0f4a6ff43a04418498f4f1103155e87f8cf1521cda990811e83d3c4ba1dcda1023dc752609e2fbecd11bc1ec9e0f48394cde8106f74a3e772687d837cb6163d1b4ea9503ba8d26424fb0ea0e6e936a0c45cc21f63dc748baf4ca3aa1d420eeeb0613594641c42cd6eb2eaf45ea0641d0397a462b8979ac748a28bcf6160d6319847ac5497bc5038e9b5323ed1f23f070622e8fb3a6724f037cb51d9cc547ca2af1023b3b37c7de24b642b308fc75091b9613ed0929a84818f1859158e84553f8ebc50336a652a7f))))
(br 81
(br 66
(br 54
(k 7 13 0x4d1032907b94af47ca16ba9e6194fe5882f8811e97e79c5c8b8f39ea3b099f8b10ca81268849ee13df6911f681949bc5884667b090ea1d45d35c5e7e45d0922e45e7f1d26914858fe47565244425199e9d44880fcb62b9ad03159f8910d68194a64849e622afb47c8acee2e3ccf79e8f716298c0e5ad1)
(br 142
(k 7 11 0x21be4b31ec262818a9667914d3d9178a967290ffb28ff8189ca5303464416073f0ba7f8fc241c8578a8598e4358af151b835a127b2684309a5f119a8a43099f88ba13153c9148b9ee0841b90df225f1b3d8af8f199c7d6623683a2ef913b8bbde7e0bf6f0778a966f122a83bdcf222a59becf7949bc1ee6b598408ff84a33512e6a49ef219f9512ce5299)
(k 8 12 0x59c1417c8b170813c4de1bcfe22eeb8cc2424d0b8f8b37985f2cdeed107fc849fbe60e4860a20a7b3e4ab1f27f848b11627c90c4c4d27c84f1dd625f8b85f1568c85f4a840c648b0920a84a4a1f32f1a562489bc59a644be0a25f05598f6d19e9742cc733de0a7c90b9286b20e4d0eb359071ac9a2e90c488ee5f8b8b2c150b07f4be770309597cb3a791541e76f768cb43c4d21ad263c4ea10798c147cc94839079792b46ceb7cc5cde1149787522f159892f242c511798a5715c08dc486ca093216288f9a43da4435a062b550ea2062a790eb2ce5e3da17297d87fb142eca4378ee9122a811669dbc532bd)))
(br 54
(br 76
(k 7 10 0x11950a422f4a18a9fc2f9030ae4f865379cd222361f06b50aac6f3f839cf4399d41c46b3986b7fc55033f03fc76062071d3bb440eb408ae724bd09398812451925eed0fe15d671d818a4c74a0bd47710248af62b29)
(k 8 14 0xf540c299c442475a2afb7a9ac40c6b40903206ff1cc3fd4e84909212ff12c3792f7f8662a1179cbfe06117259bce73f50a0c41de21a31f262ff819031bcea194328e2d11037da9d0287005a78ba4f897c6c810873ca5221c9e7104f94eb6e923e11ceed58a92d0a1c6e6283c745e88317f125d0ae3b8a62e8eb2f4f623e7f9350e7105f2d8eed53a6062f4d105f8197a3b9e421cbea68873891d74935e2134d122e838d1b787c8186f978473a4a18b8f33460e4f1e60a1859be5e3ce0e142134971b26f0b162eb8bcfc17e06589e641c3565e8cc54def739a442691f949094548aa333f4a450922ff3ac8f84fa0c96758a4c55037f86dda45c550f23a4ef470ee6b2983b93c3143190943391892aa371505fa3a36f13787b07f2fbec3b9ada295))
(br 74
(k 8 13 0x1ac1e47514c9309102788f26f22ad11ea1acee3d54b27909416723d499344910eb41cee3d9e9742c82cc1ec21e4aa9764a1053d5021893c3a4f2f11e25d03b9e5e2288eb0d47ba0e45dd643408f4de1ed0722a6b20a83a8b1f68cb45992206e688ee692489c9d3154a4f21bc4c8be770de591f22ca040de689dc938a9e47a204829ec3c9030907ba048659a0e53212a89e23c47a3c4f26f0be47cf60d22987b1e4befb83b449a1e2b31a2909e27b1ea3e5023b8f44c8819567b689240f729818819e27b26a44bb1d1a21dc328ea2ed7539278349393cb44a103b8eb4d24a4a918a81ee3e3ee76d102e9ec7726877156829ecae3aa44a18188285d3f9f28ac7c1fe3e1f64f1fe760ff1f84c1de2ed)
(br 58
(k 7 10 0x2c48106aa4d0279212490b3a79ee1664f3a4e691122245023b8492169153824a1cde29cb106f83a047b2d0eb498514189321c7a26c839d70b4087fa174f22a2bbdc859cd22bd01bdd6912796642d0309f1709127c1ce69cbb44388127b0b4c8b30fb2784f1cd665b10359885accfb279348390341cf61ec7385af5225d)
(br 98
(k 7 10 0x2493455106439c43b5260f50e650bd20caa12483a1c8332820e7f8187f1e9c40e6bd47463212ea6447d261350e7906e13d319f8ff0ee6f3c9211331502393f2981bb4aa40c9884cc0e528cbb4ca14c1c62a8c8711e63afb10338c241ec924251d0e7295b478a5e10e973138bb49a91)
(k 8 14 0x20479098a2a8ca1d42207254a447cae49c5522ed1660ed0f5668724d3f5093b1ed022625f48c740f25716d223e51d1f33d409740fe93166838f6872689320caa0868322a1ea1cd20f63fa4c0ec4d1fd661fcf6873288a929454fe5510743906651d64190e5d4c8372073f092c54e279232206789ec73a3894a648cd548fa333d82881c7c39a0719989744c89e1ee065503c95c5317ce21dcaa93115988948b65e7f95f0f34b8f84f8f12e9ec26315389e5f61dc791d6718b93522475194f49e89a46d171330b94bac379f67b1223c8269c490a724cd542668226672f52ac5502bd))))))
(br 129
(br 142
(k 8 12 0x41c42541839740d47126b140b44d3c8d53291f13692be416df70702996cf6b32ea54239967ba2a114617c87c99c6a1326518566585170149fef607f598be937bbec58a5309268778ff0717c828c226df67b132b32ea14414e23c88112427c9b8b83da7c9b7d9c49a2649b42af4539427d80d6ca658ba9514e55afece0cf1f23f07a582ad4e4cc1c5f93f1b7b840a0c93a1c7da5a7b0ab43883a6361214f64f2c22ce3e3469216ba8bec38da66267166988a1a590a589ce5e6d)
(k 7 11 0x4a9053450a0e274a9cea22e9f0854d9844c53659b442c56683a9cba09f2acc31704196cba16ce274a9c55b44db2d24a9492916227e37252e8b162839a5e790f6870ba32c14ea1552ecbcb136894b54aaa5a16761949743d8ea2872d0c4aa8dc952aed2960ff17b0a4a4287f419251cc1b9e43988e3eca5bb4f2714f88ca0a3532222b314660a71508ed45cfb46d36167293dc4565e87075d86528cc1532bd))
(br 117
(k 8 12 0x1ece216317749d44cd0930986850ea428a6a0b33314c20fe3ba549f61cb425284c5dea2ac30a6d0a42483a6c495093abd40c29b23966859e84d9d4ae8c31be4e950474da165a5d038837c5e82f7156798a8aaa6497bec7da468bcc60a22abf3dc979f64c62f057c8751243c8de10c6f5587f4c97c1d6b60ea5f3fc8b9bd569b1075846f99a2e929327790af44c8b318c22a611bcb197a32734f847204791427505fa14ca2f985562144a8ee9f1f6ab0f93fe667d92110b3d84a84f66d082c1c83c6c3bc5eba27c4a53d3ac14b1308239d424a4a95282989e62a20a8aa4a8cc1c27cb1989431739850a544c536792c64eed)
(br 123
(k 8 13 0x10b173d5290952ad0b2109f7a9962ad0b15252123838ab8ba16422160a5d19641cab12ab3429ea1238c8a77cc1cff0a1298e247c43b2d32264832ad0b153687aa9ca113e21ce26d1a29515650a149b3d142204794a8b114e46d66c33a8c33450a0857cc5c2ccb642c14688d553c1cba1cca706f29df307156ff12a30cf14c5d20d4ab32daa27ce22aca142c54db2d1426a8b30c61fd677716729428509aa7490cb3124599e52a0e69f063408f29522e6185f24c24d662f9fdf6852690732c78a543ee0e264be1fc7359a14ba1f650aac318969f0b665885598a755a1c3fca153a0c508218de5316650a632f8a899839ccdb1d0fe0971b3ed3e11d504b64559610a9318df6992f81d4731ad8422b413089e399c542bd)
(br 141
(k 8 13 0x3cc97a1c95142a18b198c5c2fe4e8f85993ebd23eed8c890d3d2f8bbec0ea58a55450fb4a9769a0da2ebce7a19650a563a13ecb2844c562184f19e9294ed47a5c7ddb09142979153e62e3e44facc3c68f0907b76ced458fc147a90a32c859888559883b145d19617d26509d5da474ed02cd4e4f248f526cba7505f4d9428526850c5c2865e3e62f0509b4fc2d7a20e2cdeaa727c0f6714257ea1369cc47cb67a8319347d9750a1545d04d8a9e2950f51d996654f8b33d54e1c45f4c810b497d93437af41c49a2ccca828654abb5427f)
(k 8 11 0x40c2c85cdc3ce0e3a54b8596c29e0e85cbc8b8f3848b31d28185858b14e94c60e45d091e691c1c2531d749670ba790b0999fc1e5e5f0a18487ca6e2e16ca1838e90e936a86166f196bf086142432ccca4a8952467510a2569a30ca73acb42852b1d26885b0c83a167aa9c5982ccca857daac31a0e992e8a72563fcfbaca1d2f255da0de76a84995e8cb4251f20a7f8ed7d8d527e0e1d2ab3edf2431329e85b32cba6286abb542285f6510ff9d907195560b69523aa123a857dacc0bb1f32c85268cb4f85306142935422f47510541d7a9f389ee667f))))))))))
(br 122
(br 70
(br 72
(br 38
(k 7 12 0xbf3a51f07b948ca4dacc5f8871ec759dd6623b039494c1dd8a46ccb5f8a32a50604e8cdd449c4e81ac5361cc831c49b308a320cbf13ecb29c5c3cc87a88753cd11a089b2cc5994e9a20c7122e7994e1b091464f83f946931ed7e1fc149d4439945493e77598b14dbec4f9961dd36b508326e2e46ca37990e3a51b1368110221cee4b420c44e93acc4be3cc8da1df211ce967834caa770ee438f73f9d566a7)
(br 148
(k 8 13 0x626d075214520e9243d97a2cc2d97d4e1d46d11753954ee22b552a4bf419043ed0d53936474539b4518a332dd606f5ea8d7e41151a3a62e90bf29c9e63976760daa769837a8d0a01c99c4f0e8ba5f0eb5f996970536294e6d4f9c426511223551410cad3255983794f0b2d303679512321f725a08e9aaa051b8a91b19e3a5d624f231b44dbadf67fc5c749233c636147793a503150b35391f9287b9d7531d6b18bc469a454ad8f781dac8199e9324a27e9b4122a2641fdf6e91157de347f9f74dc084f31ab3bed248b814dd4da2ea6993e1b298a743d44a394b929318dda63a1d2814c424f4d24e7da2f7598874a05318a97c628990a314dd54e6d24e2a53253ace1a65)
(br 159
(k 8 14 0x9916274824ac48bba4be9b045749622c43a7717a368f72c43a830a72c44cba4ee1d2a72fd064114d248e90de749ee838b84720cbf8486d1d2cf1d54ea111f43415c7537a84475418b8974ca12c5086c5c9ea75191511f9291b32e2e53c0c7991b8bc257e40d2f48c98bfc659d7177b919052524829710d466d65462e92d1d31749c42069a40c7f9864a10d24a4c7f314b123f2521a8eba4a08e992a3a554f78c984508c5519062c5366f8b837937151f2b1162cf19e599d54e28c8cbdca4ba53265)
(k 7 11 0x525515a492a5ab312d8bbaca8c544668a2669243663652624c6a2585511464d8e731048c518459a9d0e28c9b125255e9331d14e19e71a88ba9c4c22847ba9e2a25c9892ea30e232a658b4106d2090929c5094e4110e46d32658a829cca87588cf0de7da1c32a658a1d28cc5474899919ff6510d2e91525ea34cd04b4a2a456fa868a114665c5c50c248aa9d0e5ec444355))))
(br 81
(br 159
(k 8 14 0x1250d31d43484836886a6c63694252e1cc23e9b1327318da4a6c24d652c9b1198d92421473b3853ca69709b08a71cc2529b5a94e1bca700da43796a53853c36d2494266247c9dc5c314e61353697136848168f485379095a9ac3696a2bf172d5434963b31a89c40ea834d838a6e121d283254710ea62849263518ac5c3aa2b0937838a6e9b11536966734c94ea124a3165a868854961225c730e28b8711ecb29b5a8419cc5997c8f93721a598ba6cde53ac45084d2d4d24246f284e622b5123281c248f86b8b9bc37a9d3681)
(br 148
(k 7 13 0x88a545484c9062229c3152d379642ca65e216437acca75887dc0c3696a6b0da25c7a9f2148f83d358b54ba547b8a637afc8aa0669a9ce25f1fe2665e45c6f5f86f26566730758c46d214e2133490b32559854904652b21c65a54cecd353a1c2aa42c5d9e4b44cc0dfe2627b33cb322e206595aa5e3e9b)
(br 93
(k 6 11 0x2568da22f710620d4225d365384194e6d25e9e12a3142094315ba9b4973f93f170967c84b3692e2650e0379c6ce974dc7c18a714b86d1aca18a92d495f2494fb2d4a79884ac5622ff)
(br 38
(k 8 12 0x26c17c9b4b50a45c7fa6c62451ee79896c7c3aceb2f8585f33c62936eb8b9bc41873388ff4d92ab51fe0cab31c4a943827952b12fa9c5481ce4ab304f32a9c9b5891b47c979258fc741cc41678954bc5de210b150ff45d3626cd6cf0e67b17e1ff5f4da5ce21a4731fe8ba6d036b13625443bec45e23092984d93c4104f4d9c48b90e13659a1c7a444aa590714da04de1c4a919e9b09e5497d4e25a5d11f4d9c56b8110d4256208a37a6ca740854a9c8da2b1711fa6c262355)
(k 7 12 0x11d3ad311421438ecc4e3511090a66e33c1e8da42a1ce2c5084a842ea6e6e07a9b388328e28753ac4282a19b8851b434b14e20a6379a52a142651c54f150b250841286ca1069b899c893720c4439a858a4c445c9997a5a9894ea114e818a829c24434ba4bd1788d1486cb437a3e97c6d62099508cf4d83487b39a849b14cdc137172db098889b5897c989621945f8aa9c4355)))))
(br 90
(k 8 13 0x78a64a70eb3898a34d52504f14c9ac36aa22ec4fd1f4ba969b07fd46965f9482fa3b29788c31252a8925f40a5426281c5c4bc2d0d7885392485a1af122e4961751389031278bd3478aa325151207418bcb4a890b40e8296c64c2e9129868256525f81840ca72a4bf3112a3161a973ae2e465319191d22e9192f4111e53cc47b7fbdc33cf608f38a5c7b61825cd64986741c5c25dd22a46724849408e30d0ba29ce3092f82a4c242ce28f398378f64d0971f8977985f4762e710aa389dc2487596c1e99ce2951d61ee060def93acb6216eb46cce1763f21640d1b309c47b4b96536b1)
(br 99
(k 7 13 0x309cc1847a618389843139a5c1cdd23edee9f0974082a8f60de5b1ed869758a54618c33c47f4a91123ec3424588c388a125909a619a461a4a88a127490e614bacc4ac75c9e22858399763b1c4950da67a0c451760da7338915176f9419862e25439ac61211e5d9a4877da8456438974c225d2a092a22618b9cdd29b)
(br 75
(k 8 16 0x9b1864788f4c91f0d2819bc454d964a90822c9d27bacc3887112d4d8c42c8d2553781c63f3b61a54598819853613c8fa6cb36186106b3089e71205d218627a6d0e21c35c251723e7fb0d2b570594d8599043be220470acea37a6c8f92964279c56223c47a644f2cdee162478359640f53671949bc27e8fced62c34ad1409f0b23681afe6e1630b2371112b8889585c25de09991c45ee40cb3059ba6222ce82994964e3dc5883b21cd6c51621bdd29b0e27789a985d27ba3c748d647a562eeb0cb3dc1ad292f86b39afce24a875075378756196411b3adee5f61a1261599114748f08717e2a0d639bdd1e714c9b44c9115f92504d34893ba4bf3dcc25f07bb0e9224ee9929656632c1864a4cba4f7478c33c4a92052a7f)
(br 84
(k 8 14 0xea7b043419a40611a62e8313dee16283339a65f0960c2f95d8c33da1c4463669865106621cd662c4617c8c33ecf7451a60a7264bef12852a5888f08f4184ef90ff69a065f25e8f9fe7b4384cb4c50a22950551d4613d9f28723624a849ed7681ac68a3c4a10be7cd2c495e22ee2295206b1b496c3fc3094e50cbd0e04cc6d0e46e5f110bef14a9151871f28b2f073329f2204bf1711b88a624088d9ed0e34830c6ce72740d7e237173ec409e2526222b653c5d11988254d7173ee465f0958d94e7dacc7d9edee7f0bd252c33ee5e29f113edee0a68f2562e0958b9242562f111f684a2e2baf8184c3a69245f8bf62e63252086111177c24ae23c9518532eb)
(k 7 12 0x1feb3a541333f8585f8fba4859321d52955c85bae820d6613c64a277037dcbc2e8a143a1430c863e471538444b2eb14e6d4c88a90c7b035c54863d96c4f9deeb1d63d9fc454962650e509e207fc550e9929e966d4a84296c7b22245ce65148aa1d320e6712553e46c8aa6287539b41cd1e1ed4248d3eeb7b84387321c4e5b12a2d9ec45c8b93d364abad62bb)))))))
(br 54
(br 76
(br 158
(k 7 12 0x1de3bd1e4a859ba4a3255270b1764b9de4fd4e4ac5c8d84b93f5197c3f98225dd2519cc74a46162529fa44938a19cd8493d05ff1d0956092212e9c9c4811269f8a793a4652204a13ac342e2a19c859e3a71788952845d8e628c974392271a0c5432c43a3c95388952c94309)
(k 8 14 0x12b230e24a8f724ee912774e34c23a4953ac4488a927785dbbc445ee748f73fa5e714786519e71538293235d92328c44222315d9c52b2911f8b8a4a1e4645cf7978a088f9aea71105b230a3a08ceff2832f2b84aba48f9c439a853e09588ba49761c5438843de4c20ca9d976a70859c4e6439228f948a717648a3c0dea339a862abd061a1d76488a4a5e9cdc44794e48d6528d2b418a8651de25cbb38a3c1752220546a710359561388bb88a565223c285d2970f12fa8c3ba44eb0d0e24452a11e592843b8ca50a7ee927e2934b438b0a6a51c97a4c9d3f74e34c24dcc093bbcc4411fbdad27188ce423c9588d242ed3f5d54647dee30a7152697418a877bc42f8c8d24ef32a448b9463892f45c931c5d2a7102488873c4910e87b9fcb598623cbce28f22ab48a39cac214f651768778a56531d))
(br 72
(br 83
(k 8 12 0x3ed031546c8dc4445d2784927888818abe47d85f9ee738da7c25e7cc9e2e24f179492746e125c4e91d45d2051b8acf4a0855d0622504ba595111feb2a232f2229591597d048a3cc93bfcae32cfb46d3e24c4fcce46e2e6f3ce170d1d24c51922b41d690b284a0b04e93a88186f3cdf3172363a50315a691710e95096658b6712ecb44be0625f03968889cc8bbc4a3c0e3633c67e364e0c6f73fc9f91b869ff4f3eca79f79f2568dda4558811fe67418ee3ecb3438069649d3b46c81931286376b15640d964a5318dc5c868817bbec8193f0ef6f1d8875f88133ddc4be0625f0396855acc4b9388712fa6cc4c18dd8421dee7fa8218c877dd2c861048f254209cc7b84f4391534ce6cb284519dcdf1d)
(k 8 14 0x19486a543294d4458a4aa8c5e8c69f14d1a875608a312af788a844788f3a8c511d46dee61418834985f829a848da3cc27318e7b8cb5fa4d3e26f6b0ee4187512d1b5f9348d8755094162cfc314863a9bc24c692047526a52535183a90cf307520ec27988f2850a4507212b0b3a9bd571704d1d4f6438628c53e6aa2110d4569a46531103414748a204a64d0f646d7a254ea254de4c48129ca54617b414743d86f418dc4198c3d92a41a3d422571512a8ca2aeb04ac5d15a691912b1797bdc45d7e4c40def7a8c750d97c0d56117a684c5eeafcbe3b0310d78a074511d26f4398903151633acf6408948f18ad3431a2f1d42c6d3efb156284b323f4b4a86f14b8f94d464c5273cc6591b49eeb1728298c8c9bca57e5351f3cca091b4fc5e1a3ac691174bd14ab21c45d0646e6ea310a2e89a3aa567b09))
(br 80
(k 7 13 0x4a9dc1bc75148e24552a7f13f38a0477855bdc25a8d0615d2a3bc60a220619db1c977493f2ed46830ee3a8de958b823b395d91d6088174946831461d576957d93d25c3dafc4192aa3849a4778c73dc96976a34186908163c5442d067514622a833f88323cea6f0773bd2618cef478973dc6b419862e13763c5c308f6535378aafc5366ea3848e92fc419267507b20deebb34c17653378ea0eebf49a8d4e73)
(k 8 14 0xa703ee3a8753a8c0a234a7c4f9ae5e465290ff4b92d0fc694fb15ee51ad48523a10f19b28f99e8c31063197c9a3a86f0ae3dc24c310428cde61c34a89871d2066191d7d8418de5f51b048496a379091566f43bc4b2139869650a79ba474d88b0c7d8a74b5f229b1161a12872891514d29b8da8ac32907f2981f8fe3b974395a82d85b868bb7d9dc49a3d4e5f0f627a7f02d358ee428e41fc4f6390a48d764bca53e1f6bb53b0c3ed76873882d61a9690991a2e3a517272a0aa2fb2d63af103aa5d1e186bb18684944519069a8ec44d295))))
(br 94
(br 72
(k 8 15 0x222929844794240d3e710728a98a22f3112f2bc6c6e24c6297c4c95e7e45c430e2c534a8c309194544551f1138bdc13e538b8a90f69f26df65a85f89ecc5415191529c5c9395149519a39198d84da8e62fb2d4d22aca3494559464dbed022069f13e59bdc87309347d8389671d4c865c5c46e9e91bec3150659a665e4c426e2f150e3032a453df61c5334b206418ee45cfb5089959cbd4623b034448ea2afb1063f9030df1551c5d7e17e659c41c682a17b95423e2281911228bf0dea3928515ee3de2b233fd0b7d88ca232f11e9fd04789a50b8b9d41d5f622a7b1157baad1e28d063ed3617e831197b9321cd3e8f20839afc46e2e7da8c0ff1747a644c9f637a6ce25d)
(br 64
(k 7 11 0xde4c9c48ea9c91854c9c284c197c6e2e2a4a797e45d1d8fa8e2afb14628c2f8e63050e0be931828710cbc50936698b853ad4758f6a38ec0c4c8d2284e64d839a642f8a1399ae5e23dd20d2a111729d9e8fa6d470b0995482aa64fe5a89b1154db043492585b3d46ff)
(k 8 13 0x5f3fd1f2aa1c3ed4e931ee0dc5b7d85d8fe4516a3fbdcbe29cb53990e8f0a7499d4389ee81865176479d622049c74ff2a50e479c4146749a4aa10e3148cea837d8870a34990e22a872ed8a1fcbb16b43a8e3a710877ba36ef0c127f2f3a4d21d26922898a32749a50b3aa0e2e194419d47d8411179ea8cca3aa1d4ea106b41820cd6590c53597cfe0d63a5767f06b91a3c9b0b5748549fcb535883519cce23a4a08732845d9bdd6870f758542629fc0e6cf519d20eb62a8cf7111628eb94ba4fe22a45469ca65e3309cc55471d439c4aa1d6733a4a312f3a4f739a3c30546304d68327a40d76518a3978a38ea1cca2d48a982a30e68f0e22c27124a59398189c4f1304be7f21cba99)))
(br 46
(br 66
(k 8 13 0xf9929258dc0c788eb11b546c29f1f6b1948c109a9198c5c26d824e52910248a52950814a8a6f217e255f2c10f791bc693151222c4915852a4a4992cc2409940ce49c8f150d327dca61604ad852249d63290917c9f7318b8304f17da54204f14a90b12af93c4537910b3e5824889142de3494c62a134590f915ea23ad627896148a56133d0c54c8c14a8c14c44f92eb17589b2c422ec3858f1304b17da558e2644ca04314deb15189b2a230c5c41936fb115949298c88f0befb37a5446e622fe9228c4c5d6ab2a2b1379326548c7426d2208a9130447bc4244b122cc460c662e2c586162f942c3591f1710252562c34a8b32d)
(br 74
(br 72
(br 134
(k 6 10 0xa5ca48a9154a69a60d2460c648a94d91c243890240e8e2a82ac86f731ca38b88bc544b9a7238494c28a9a0c45505f0ec6232c833f4b8b160884e7cc78a9bc5982ba0484c6e2aa7)
(k 8 13 0x15174c5c3ec978b8cf1071746e07290ae4a482a48a315451c5c20682a8c94a62831723623d2ef912e8dca4de204525f31b53c544a64e28692c9d1747843de52345e3f090f9859418b875c2c7d855a168f4bc5e5224a40be44092f418a8b522a2309209390d962da5cf120a3c799f2fb84cf43a51fb58798eb0b47841ba48f8b9031361122e4a606e922e0b14b9ee168f5a867a2af113e57076110838bba42163121a3cde4543facca48ae8f53cb43fe4e818aeac2e91568f8b89b0447f8b185a3d6a19e438fe230b18bba41b8679d70b454868f3787f2cc24a2e8f539955053d12945e8e155034d27b4b29a4a6931b5d458d74576921548110343a0c547c84d93c43c0ce2a49258cd45f71d))
(br 63
(k 7 14 0x749f72938d44c101e8e475388513ac972d50242d0d25a8ea329c94e4f1ee63c548b9394caec59a5d82c30c31ac75a82a8a8c7a0f45247a19ca4aa1944c8cd821c449265e20cd02232c10a3511e6598bb4cc545062a848f12061a969d41ac5399f51389024b5e329188788f128ad4608b53c4a2408c4419249a21a2ed097da9c40986993b97c6087134c31976c15385db0d3287)
(k 8 13 0x182424f6c30eb0c6c13ba6c6911528b237896219ef11095dac424e78c2d09589ec3e576475e2830b11e3292f8d2815a83ecf64197c8e932265063da6c4ca1d82670849ec879485889e31304ea4344790e53166c30872987b3787161d14b61e6c310f170de23d870b0719e8a0c5e9b096389b10e5b11e40909588c42b9093590e40955d61fe5f06358a043a4ce25a78ba4d217cd68310b1acaa18c594d8d27b5aa5c35a1a5d89a23e869946f4d8a71d4f617c5511986a9cb50be993b8378f6590ee9919e264678f6598fa6c3d8ee697887fa6c5a94ecf1d40f7292a9dce222a269a429cfb7f87d8dc8a99e998fa6d02a3)))
(k 8 15 0x7f15461a084e461b8a043f9d2212c3438aa22a8ea7231408f72af3d474c3414b84b8c5469919625b553dca332d06081d5636949298e91b9eb153e12e5f4781369f8bca5091fe8589fa5eac9370b09230c5e5233e133d1fe3ac41a166591e97a0847a5c65789831d4c881132710b14c47fca62e8481565b7fc5c206530b4267a1563d89f3993471968ff3dcb18ea3c1ef5f8ba3a20c736092f67839ac4e97ca9c318e64188332883106650ff96a7a7174a6d22b502c902a34d92d1372512d858188e34586b0c516166f0814d83d0634547c252e48c1c62aff22a84b0c519e21fcc260cf4204f11552e204f11e30b51c35322cc8a89959cbca2a92e914997cb46250229c9e524a4935673d0a75193629c8f2798e0be53acda65711e51837a8c7353853934654dac426df61628f849ed2275)))
(br 134
(br 58
(k 8 14 0xcf519ee8326c84a1c389d2438c428d2e1465f3f8749fc4b966a32aa643a51151ac43d8a12fd2e25c932d85d97c5da1d46284439c453c44993faa4ad99653a623eca7a4887094b1106c229cf1104e22471729e2225ca77492325c51c2d32911e28884ba6c735091158861a5c1ce5e4fd2985a8d321ac88a8c5990b4ba84aa2cc51976b10e65da64922553113219d154a97c58942b30716193297548b4888b240834a8c9225c4452ec71d288a8c16687519764958830ed25b053c452a7f0538b8b37d94ea354858c8d150714b9d288914888e98a8b11d249e23491a65759a9c3cd17a6c245392946c4959898acc7b162351c69afb4893428d02136a3388314e2fb0c538c24a75083daec1bc621c6129710229c493c50ea35888897c4a966444f6931663d923788a7a4a1c3f8b161a5d523d)
(br 74
(k 8 14 0x23ac12a48ebc50918216d5248c41902b529d09338690d287204714bac4788c18c8a325c3fe72c1a6c545c50216aa95882c69b274e6232922260b2a182508e443ac69a16ab18e84b9625330c6f2522d56216c727b27a7f2c837a5c7f0c63793e771f68496a678c67b12e3f9292c48225e3ac30a39d93e25cf69b03392552524618b18bb1d2e454bb4a4fe873884bad44b8973fa1c22e6f51a6d023d08194881212911833d0971ee8187b2c8d2b52468249e22b1181408911c91154ca69a1dd0903fb047b7d87f618c728c7f3796451922690fe29d223fd4681b284b964c71022c9fc2053634a8c0f649232c17d8b353a463a4d)
(k 7 11 0x25c438f4e228ccaa1040d8511074aa99069a6917888831fd32106525f6454df4d264ca2224542450493ca69afb26a440b12fa3e9a182654c8b11837d0aa329631d1624b75a3068211f34a0c98a52ff3a430506304e61dc9b34ac69a4d4887bb1432ac4538f502b5)))
(br 142
(br 30
(k 8 13 0x1627ba3ca7087389765862ea10874d826c8738bed4228c509263e4b328546fb0e2638714bb0d62851420f6c3248852d47d90ea13286f063ac4de970b5a88b50c616a973595562206a31c9ec055e2509fc608c161a14b22143da5c43ad27f0a68b8c110ebb7d89f61bac9486f33cbe4da8c23d033788f3186333c4d8c667bacf6b5389511f73910a18cfe1bc5a98d2ec30c1758fb63a1c6392e2733d51a6d0295)
(br 38
(k 8 13 0x1031363a48a147153ac38a5ca6053a6ca47b98c51a1df691186558c34d8eb11e41b1c9f18e81a5c40cdea358847ac443855a3c832fca322c5c11eeb17d3e4093d0e6522c4c618d561c46143bed2285088a9230c928558878a147f162338dc4b8fec32a2589e2494b10874b947111894f3dd826f2c89728c51924d21823db1c1898e970d3539fc1a4a6a340847c9d031277491f17102338f63dd561ec33acd0e51c10925306924a5d2550663a51918a04a61663dca43f93e63106ab14bec318ee3ece940a9d2295)
(k 8 12 0x3e5468ba84758e93dcfe5d946990a151994608c50a77b946450cb758b12f99502b513649451bec4bb0d6244451a22654c84192d4fe6ef94644d8519c50efb27a8ca229950a143c5112c8f13484ba1cef408959a6973883fcb2c10d2a10fe304cf429c47221461a5c619f6eb0c3889f6c70ee22e817cad5622d633cab9cc2c51bfe7a4e4291c438b04ac8fb4bea2f10715381fce2bb23d33118a8ff14e551243ad7624a554b8fb1d64bc95475112e1fc2aa5d15a8a0429e062cc9785a2a29d154d91543bc4428c34b8815aac65295)))
(br 150
(k 8 13 0x47a5c589d2d683ddfe0d2e92c507171d226d6303a6a4461a2e0e341094c7e0613e74963032564dbfe2f4d48b1442d6224448ac4c21634d4d44d5626f0bf479362c5062448f789162e13ea909785ac5868506f21481608e95889296a8dc0c74a5247cf9158b0c7c4b93747e06e941c5c3069315a6a54488958b813b51aa4912284d9ccf758c5e06122a3141928a79c9234e5829529229c8e14378d8442a4b4939a46b185839a44122a398a16a7216c309b6189b158177572d946b1418b162c5dfe750971c453a84a0a526289bc5e0623e16b13a8592927c962949c42a9252c8f138df414655409030a826e2a22ae92aa04ae456934d02891e7497c9b5390b378ff0978595d86754a83c5955352a3c4c58b9bc4a83fe9a952b98a78b0d0a3d)
(k 8 12 0x84d942627dc5d09a6aca91081989e2489621564c62ea9ac847d49618c17dc54989f6308f9af9294c5071722e58827e2ea93fc269a56c8bcbc2c4a3858f184aa66a85127505298b8a0941091408d2fb14e44a0d262a103611661205924c26ca95054a0c5766294c9c9fbfe2e2831724e14e61cc44ad062e0fe951e2a92829191bec2468298bfe2a0c1b8ce49ca3c306723a4c13c6b249460a5683151222a53992875c9e8329858489630b28228cb1afc5c7f19632c929ca561275))))))))
(br 77
(br 147
(br 74
(br 143
(k 8 14 0xb5115769f22f87b37a448e831d34877c96630460ba4488914cd836733c0c42455a68f33fe2a21cc3344858d1818de8a0f9a19aa5f1fec310d1687516c692e9bc40c9ad10e22686f59c764f486d2cc62836781bb52206f2d8d25d276b3a7f3901ba5268d4c76495099f8c4a38f941ccba9a964fccf4a6174f0deb39084d0ed031c427e48cb46734a0c50e06319ed6a970c13392e2228e887071e681a5c33b0430e3a84909908b15abe47e40cc14544cd865abe45e22a5b5144c9a321067588f23bad4bebb23a4a484c7425c5b1bc2de222b0942c25de248c1dda17df6c7)
(br 127
(k 7 11 0x1224e90b4918a4ebb442a6427ad483a2a1e4589025b9683066e8b8c53909983c36224f555111348cec51d6aba2efb42aec20c7b5a9a230c388beb50835a9865b9689bb0c76b450a4dc2db4622972221a248c45099b94917b2d459a198a59d648888325e2ee99284bad49922260d545acb61b03)
(k 8 13 0x1d6fb1aa4e4b385d5c274b575a4c868c783cb42351d4c94e68c44758eb24c85a482d61a83bc483bce761e70729cd196886919cfc25453ac84976b5096c38234b6b5245064bba6062442cef3619a21ed6a9703bd6567848d1cfa8a182771827926e3a4c6559ed6b0312581a0eeb27cfc2d53a1567c9ed07305220d45a874ad4bef92ccb6063031f24650d4696c6288a96c6986a444365a4ee0640cf6b54b90723a252e98cc0c7ca0f11758eb20e9721a8396c06ef9217212452e13b0775c469e22e79a5c7720e1e2408859d5225b4bcb48693a22e790e2118ab3da5c2f9073b8f25b5a87497485c35220ba912742c4aaa3ad5d7039f9bc0f70b059435db076393b12275c44d13b52ecf)))
(br 88
(br 78
(k 6 8 0x2768fc7511216ad91142cd21ff1142e8a4fe07250b23b9091498ea22eb23a84ccc9aa123a7f9233fee22d6062d6b61947696b5b1da7dd24be0d43997641ccf279071ecee650f10d3212f9664b0d)
(k 8 13 0x671ce1a1dc7374a343c5033a838a34819fe750ff174873a88697c7146d14b6222c511a12386bfcead1286422631711a50bb5d6970453286324b171950212e759648f9421be06811f2609dd1a1e4436432305f3fc86d14b63ce4297267073aceabb037a34e61be0617d3b1064749a4346b611f68191d4346b4d1177fa8a3fe071112e81897a791712e819d61a1d476a064d39c958a03a32c345385b3a974ada0647d261ccee8d74a443983a4947b1dd8a0c65d748970be47d033791d388f6590e24987b0b6710e6ff10d26825e763f45e7e6f8193c0e2c120e7f97d35399767746845d1b1d1034b49a2f82f9ccee23a90d85252cb145d8ff398c141e070d0d298b44f204b91b452d8731ecd23c44bc36065920648e1a631dceab5))
(br 116
(br 78
(k 8 15 0x48442e4286ad43b89e2ed31348f20d22d115020d281a04524649191440a328e9e285bec1d6321a61ab52080e719a392e61111a2931819e445cfb8c90d81a046a16d2327a8c98441d7a9d89781ad6b64847cad43fe62fba497c25c4bc0e2e40c78c356acb08f3accf24223dd78757cb610b47c3987df34b039d1d21505f240cff758c70be736796c1f345888eb81a5cc2061245f240d0b3fdd65b0ea3da5d6a17ccf42c86bc488a96af8a78e711a2a32f91f2123179fa3f03378759265ea3c7585d4e50240e625f06f1dd763ad1e297dc941dd020b6411dc813986f3fe06a7)
(k 8 13 0xca9162c7448825e07295a87f9865a98e990d14b976a116615c554b86f31c658d22d88597caa970ea44eb0d067419259682dca481a9c25cb63498453b543783550b819c4b640d96754889130d0b1fe83a06c520e9ead5325d0831cc81609333ec8f11e9905f3fe3a39a057641ceb5aaf441eb634871918ba6584997c68932271a2379a51939886bfd1f20cfb0732f8f66f8190d0e292bac378aaa0eeb309cd8227e8f879c197c62a529a93c55632206379f71742e4aeb029628cb1845e9d482184e2735a9150793096af911e8fbec39a7e446aa1c4f307638c72170301d64a591d8750ea104e6612f840c3b8941ce25b0b220440b443a964be3cccf1d4e26910353cb242d0340b2d2e8d))
(br 144
(k 8 12 0x3cc4e90a8fbe4a4a4a8fbec1da795a8a7a5d1a1f6839233fe625f0e6cf1e218a5d3a222ff1f6c71f6bb32c344095523d0e32cf224ccb1f68393d221dced1da4f0ee37a129d1feb5398610ff3e6b6810c23fcb218427465028722e4093f47cee795d80b6ad9651a48c445a9da75b2c2f91d2c8811653a48a152ec50ed3c90a455761f6c723e86a120be871e5fe974687fcc47db1c32cf2974890d3fc7fcc4975ab440de375543a90ad14b823481208773721675b2c9ea1)
(k 8 12 0x2d4769f73b1da5aa64859da4c5f650d117fb447587522a9d212edba9292752d19e55c76c24251d3b53223a76a64ab92b1442d1d4898242d1d3049d398996388ac7dda7d9074ed2d183111078f86388aec849a2977fc344281fe83c74c2b52449d84f102772f915425969d62809b15424ea62a44b56893b24c1a6762d65a47d764bbfc5a90948bb4276168ebc61b3d060a149d4799e2744b93a4cbc4818684647730bac309331feeb40aec2c8617593a9762821b454b9093ed8e8d6888511932cc237a744359e7fa5d422ec5d8ff4b96c3fcf95d8ff4bd143e507ac8636accc4b44962b1b7c9f6c71258895f7d816cdf5f83907246a17fbae961da3098e46582850bb31cca4750a99068a152ea10c2515330c2eb6288ebc61a272659846f50a767a87)))))
(br 127
(br 129
(br 146
(k 8 11 0xa9dccb9d04a1d7c3d93f7ca0c114b52fa5c989664292a629115e9114ecdc59897a196f22284ceebe274ed9b93f1664bcb48f9663b52d62cdf06b10419967621a916282d52ed11099d8ed9b91796b15622642db450e2aa96915afcec5592f43109456be96ccc858d11e613374ad6488a16252a8a346096abd13f758b54ba762e56c599833b4cc356671112f1f05ae2e7e9cc5ebe14625d6b0d2625b50d9faa28d145185392093fa4a768227eb114f1116b1f09155479a996f9fc5e5ae9)
(k 8 12 0x2844b6228bd0c629f260828d4262d2ca4c162a284c5968a73b4ac922d122a76a9a88b1653370a7a585196b3f1660f34b60cce3a1233b22aaba6652c973be7e6713e4e67759084cceae9f92f4394850e2a273159fa9e5b0d133b7882b0aac93ba1c365210d3aa8d051434e69650bb49ca9c82b462a14e6729b6f14e346733f8e96d4b5372c4272a32c48aa11374bb449684ba349d88a0ae98bcc4356ae20d3750d6f51852e6e911da4ca8cce3b42623b66f4b2fa443aad52e0e9a9a8667183570c623b052fa5e2e2dee90ce4e89b99df21e55360d2e671f))
(br 75
(br 117
(k 6 8 0xb341c2d52a18aed4950a23a90bb5433725a849555ac8c4c54288a6e2842d58a8ecb511a98a112562cb64717)
(br 165
(k 7 11 0x11f314c3875a2a84a285b2458a6106a976a1316424c44198b214a6763bc5092a41cb6255051e522638fbb48f8abc8f0e47450a772312a54e2b1f48841c5441c351d10aa4a3a8d90b4442a168f84f04a9366e634892347c47da262cde42c321a908731d47110d90a3a699684aa0c77877a6e91319d63eb5)
(k 8 12 0x2cc20e760fe3e2fc5c3141497e76216b38fbb41d48b9a65a20e3eb52228f95348c91d7c86aa691a0e2e27b170c33b22f2322ea30e2b5968545399ea0b1728e2a214a147ca9c8c68942284824350662cec4a9312558a25507179082550669088cb676a30b48bf538f8a1918a12234f4b52321b570a1418919158b179dc86debb1313455986891c364224a610e6254e23aad4bda46a18811d4bec30e912220e4295618c211792ba43a50d418f6955a9a65a254d10713452a2548bb46425b1a2828d14aa44a3428691d515242349021470d415213a914a294530c241d61a8eb45433f)))
(br 81
(br 159
(k 7 12 0x4ec05fbda865ce77252d92d314a19b87751486a4b3b41c5c20e4a3b88ba3a6911a4f0ea3891a7396820c7174a357ab50794a81ea545a92b2d1073b3b84091ae95ea9c416428e82157a1f9b885ca49cae65669721474c3943afc94b62f4955150699)
(k 8 13 0x1174eca18730b53ef264f1f696848b157a3ed42679bbac4eede18221c7d3b33867115aacec33c7c4465a61e42243879b89ea63ec1d4aa47d3b9887c2e84c9e5290c8833985d1e99cee10db3a0eed1da5a96cfb18f59df65acdc9f4b262598773ec0fcee5987ede4dc5916b9bc5c0d276a443d994998a9dcce0777d8660e29549452ed0bb928bb38842bb41ec734452269269143b87b46ad49f331259d89b9e4bb9987d96b3709a7696b5327861d1f2f96c17d333708592a4210e4d1e62afb59885182256436b086914ed8a9150917696b0d0ed8aa563e0c18aa124510d8a88525672ed2d64a4d0991e90a1222e902452662a79095a090b4c83d13d6b293b850ef69d96c9c8c1908d5277418abec678229a4958aa0e2f57))
(br 117
(k 8 13 0xb5117444469028888709d5ea046b6d524be23488aec398c2912d4e24744c93f5751a40af52d13a5dc464ae9262234851f6484c2811510be5ce4b2130a74ad9da915e85048ec84c29d23a91a488d1daa0a4492ad65ac512276932123094a4769323b4992dd250a18a912969c976b59688d88a542d8ce475d21ae4207558a34810453b4c135a157619c3108522905444c24d14930bbd3a184184e2e90ce21473318ea3dc1522a1)
(br 96
(k 6 10 0x21c671e447d2da28e921a8bd167e4351148c969df1f10d4ac5eae12b590873190d77d2ce99996c868798a8446970d284e9999242542352a5b1a4f217a81234e62850b21)
(k 8 12 0xd12544f4fc20511628e26888ba5b6d5652a56c692b29524d5c629a22544a904d1338692f44ad66ae12a68a14bd9fc841073306acccc76f0f92112d5aa434b102438b239ccc9e2845ea5ab51099bccc2d73317b5b9b8b52642547f6b42697219f890dbc25a5ec86962d6773f21c1c48e42969314b51fa592152d1748e7e2d73f10abd21c1025712a129c65a12a83214873398c88a3f1799890c7c1c57a8fc8c968958fd2c2565a2157b3f21890c7cadc8c6184a99e3f4b12a5e9433f0f240881748791952a20d433313be49d9592425acb49e22b371159bc7c9ca9b233395352d3b0835a93b90c8ede16b3b47c243538f84ca7e771521a25b0da98bd4550d4fc8eae27423a835a8419d4812dcb44189929d02bd10555cb624a84b14d190a167e5f))))))
(br 117
(br 139
(br 74
(k 6 10 0x12d24ccf4f427458a34de4293d3cd548ca164ce0a41e5a466226b3ec2654f2f8afa5c58c0c8587b2d3799ec527296a06069246073f4e63213337cb60e4e5f6e9)
(br 98
(k 7 11 0x911073e596791224ba042047590a141a5222069140846a44f24292132c85cb465be50908cd7cab74c0cbf3f10e488b5245390b5246a70328c372f8cb4dc3e50965a5b4f4b9bc13abd32df208590b2e12cf13123b3d6585ab2df224b574b6160bf5b4960e8f)
(k 8 13 0x4dc40cde9bcc4fb1f73d091828236633f33d46216851224151ecb13f51c0d1132c649692d7788765873115909628d09d25dde872166e23cef1aa3b53e206658ec144dcef4eac4ad867914476d6a99be6ea3075149de1151565c866232c429da60c889953b051de275972112d9ca8e3210a4508ea049f21d0a4e5233a851a448121d7a7120e8e96b21282cfee60df0796cdc4290e214972760acb9ea844e97a81903246731a81ceba81cfc818b75f2ba8aaac96a065aa5eb611d32c648ecf424448a64b52d8b54bd6c102a32d57a22b3109f986320546db4e211a912d44753b050974693a98c0d962744551a5e9051d3ec1bcab5d4999fc0e4ae9)))
(k 8 15 0x8c874a456a4ca1209d8cc1636132a12524cc66173f1191bced82850997378484967e32c4693aa19bc26462644f525378a1849333785b3c8ea222d48ca660a4f44850532c644ca7a25b5525ab392a5484932a185882c6459a4a9513f4ce3aa181bbc8a8a38ca4a49451c666a196a4a5a4fc968e2be9f18eb788197b6d0f63a4f34909563a7c8fafd0c18d2e2366354c9e464aca42a1255df3730e4a8e95e890cdd325581bcc65586f2dd2e8e4dc28e4a5aaf490a9617e6e990be17c8fa5aaea6142b13a4a31374653d319570912ab514674a66bf3f8e9371f65ac74589431b0a1a491b65c644cd1e8ea36156a19095f266ef23b3f8cdac9f858d24a18d8ab1329590d1e0a2df491199aa650914ba9cce2246448aac9091125aab37c944fbb44997a4951996ad45084ac7692465252451d8892524292d2d375ea661707))
(br 152
(br 129
(k 8 15 0x4f3a42f8b574c5c5e95692a36a38a5957530b5a5acf3b8e95b11d4bcec41d159dd6492a129ba5ab104b05f27eb665d4cc3ced1a1828d5e8f912e2fd6c7ca4b414eba47c93e8ec162f3f24a2772546e1a26f254b6221da8d267594390d13b2508dd061a4ec445ac75624dc3dccc2d632a68d188cee0aef17a9aa52296bd51935588e90de8714674af5f2049ca4bd92951a6d2e3a16b41344a2bb454e923b58a535398e99c689495353976a832d16a292677da4e8e0ab9f325c1ac4a689712c349964fd4c934697a32d3ae9133a6c162f1f)
(br 99
(k 7 11 0x13a871e43cad45a8b59ca23050930f2b5425de4fdf31b13a1da6713b3d486123b51113ae982c7caca1230c3a6b71d8291927a4eba425c8522a85f31723217a4edb5d22329d23612048cec594ec344e4914950a469c5da0799da5a0f33b32c343ca0a711494eba56b0726e5245e8bd38a4b17478a12f43ca153e475374941d25f20e8220d252b84eba7623a4769c6de6717b55e2a9c82390c5e3efb)
(br 81
(k 8 12 0x21a84acc7ccfc7c9e61f279cfcbe1252d65b3b0ed1ed671b0974692d18a9294f5527d3c8e9f218296a4b3b79cfcde2b296cec4649eb78b3968f33313b59c6d9f070f350e369988392f1b1158889bbc6763cca0bc4416b6971e6833eeae5fa792d1073b17b050adcb61a2f46f83bccb18851222467a5f1226f5e82851ab196be67e4743cc1c8da1282bb49da3682a1243505abbc429c50cdd7a4765a29c53ad67320e6612d6b8dbe59f1720a79909465f20ba5aad74b213672133f1d8c519e10b398c9c47d98a415a34926668a12272a17dcdc4b883dec8397539a5a43255996f0f9b596f7d93f9db543ce0e3b60b2d1423c522673b8a0d4c99bcc389e76b3ec3ee827984b9bce255cbd2fdb44ba669fcdc346423ecc174c962f1f)
(br 75
(k 8 11 0xb79635bd1e22282d8c7977c5c9093b5a8b5b7c1c2062a28b413a6de416af1f21220a595a84165af12d665a1286bcc90874c753d6588d54e5af98b90517183c5c839836b2323e6123cc7492560a331783d4c82cee3f3f0e92121df3b76a4492c847488d27ad60e4445093962bb42d5db0705d275d276c144896a599da484b58cbe63f4b2ae1de7ca443bcb687a585abbc658b577c244896b079e8a115786a127c96c779f2b524562306a1117769a2275430909d8b98b071de83c36431b)
(k 8 12 0x4544f1a23c4653a91f629e4b10be3e45f1be7e1edde3163e9d0f278ad4849825a8f916a76c1c4452386bbc8389d9969d1dab586cf4f211d48ddf0d0a1315224ec248b9e2315f3079084994307122f922ef3589cc869822433f111629421f76f28e2d6be9f4fc861968f13be47d81951ab186b062e1f6694644b4f2424d22768a276325f0792849996a69b884ec84b58cbe41dd177db063e3b54b29c4fa3e9f8fb1de4fbb4a71a8ef60ccc08fc5d0a377d89d53c841a4593c82c4ea9d1da79478909624346ad60ebb)))))
(br 132
(br 80
(k 7 11 0x1464893412eb1242f348e1a25c91106a3769d48c899c649090e3d8e92111f8ac641971b4b97651cf5da8509e3e5624388bc348fa0c68a8a8c88bcfd1f81cdd468d0b2768c237a3a28d8a1573d2075514821e72889a48b8de4e63f031e71926881a1c8fc159619f332430747c6792183c6453492474278f6879cc35de9d)
(br 74
(br 143
(k 8 12 0x8aa7442c8acede242a448386f55d3a4a52220a3e69657529b3a44cf0320e7c8460f252e7f0727af9a089da06671f3338aaec8a83d2ee32475238694d2cc3c5da8bc1d159e84893b1582a42c707b8a9667c8d14ec21be4b31f81053cb551781cfc414f65999cde0ea5b0cc2d96a0cc6e2073f37d0c1b8717d99c82b549da17172fa8c3c4b217476a832948902174ed389673e490a3663bb6de4f50513d31a0af921682c0e861e507464a2881518ed48c0cf96a8519034a5221b09a46b440222b97469418f6b510e158f228c3aa462a6f33848e82bb18f6310b51d5c4f5f33f1374e6ce82c0e2e97)
(k 8 11 0x774453f1f24b8854ec9bc0c454f19da234f2f8a33e40eacb4463681a5cde4f478c34f918e8197d3f170c618df2206c54362e79863cec4698b1111d23b4b81cfcbe16a9d2445a8b52467e5b13b9292227f031ed6a446429707545c7ccfe0645e22a33788690abb222c74fc1c21b039f84ee1b032062d4918d99c8684f6831ba6c5d2e4749dcf48ba235527688893446ce6b2062071dac9268bc360e18e81a4433a5d66ef))
(k 8 12 0x6947c4e932cb06947c93468c41e53a2b28723ea346bc4207294692130cef23a67a9c91a3b254ea044748a90e2074351a36961743bcf9a291f81a356223eb52167a1468526428e0e48d22b51468d8c8910835189728d6247c6f489d441d3d3c9460ee819d562b52064a62a4390347d4624d0358a361a71086a5cea45c4f4f24550a4d11f40cc73a93d42975221630d4747b122975a88dd2c8f90aa31114b99ef323efb19e2231b22f1f4bbbc8fa7e3bd1f1de475178fd348bcfd2e59c0d1ad107ccfca38593b32c4e897b78cbaccde364450312e8196f50e233711d8189388c944cd0e90b2e0e222a340c9ea42cb19e3e4ed9e8bb25e1a83236485961249d888b181cde2e454f90ce2d563032829e8674f50e90aec4883096d0e236ed908910ea41345629712e9f911137b3a43b1338991f33720725a1883207378ba8e3ec5)))
(br 142
(br 129
(k 8 12 0x1430b5a192d28696d9d759de0486848a752a629e412e6f29d2a254b1488c5182951419dac56a24abd2969d943564be9951cfc2d34b2794b5aa7c4b5253060e28cbe465432d3534b8a19435654682c6451c967e2ec2460eb14153f171078c892a449f82c56b679dc1c1da5ad9d059d8b1494b59fa5e1a12eb1415420b3cee834520a9159bbc42d462cc7cb2c629a25cd63216534d41cb989521d2e49a669fce6ce16ab4a5c1bd821bca324a67ae93f408874a494da52f530c1b08971f2674b4c628a6749d1c4a582505054bc2e971f)
(br 99
(k 8 12 0x4ec4ec14875042f6a28120a9144412f211daf1469114e8485da8d1de3ee9248a229d32c343be164ed1f7d8795ab443083097c309950208cc7cc2f922a4562efb061454be41c1d1a23e7d97d254eba48391f23e30c5df24dc4fa0df641d0d21c68c15dea10ed4f63e1219da232324699a7b1f7790d0994e63f3d3b446e6e9192eef85888a64e93b60e41d393c46191568a0e8bba60a4ec1234942a7c1f8d22ccc122a3c4d11e97c9f338b7c54c18bc7df695)
(br 75
(k 7 13 0x1172770721a4860f6f078c3450891344b54aa33058f93b1d2232cbba93d3891f53e86f9276b4c162e1398691f74bc45abbe1624274a4a6f23ea18a32452d74c5c255deb583cfc41482a2a3b5464544ac15225abe63e5b4912d490ba457cde1ab3b8fbb60f4b27e25af124af98b847ce448be60e254a112a50c1c9084ad049165a2250c35df1b)
(k 8 12 0x10b415471f33f0b14896a9c8a17cc1c90a0e495e27cc5c5be76358d113b0d90bbc4f8fb2f937495f22cc2d6470d7799c133c791965a5af98b8a6c14fb4540ee8b99df6c127e04e951d24aa4ac1999195abe63e13c9dcfc1e44b4b6953890d2546958ad446e9e778efb7841a6f6b45e7f2183aec46c793783b8815ea9c398be992be5e95950ea6f99f868cec306364ee0e2f9bc4b4c3cee0e1433725a285826f09c90b735ea5b537ccfe2e0ed1b8f3071372176f59a7f1b13f5e919968ed2f67a2148350c5d9e2a6f941c7d88b9c5f33316b42cee1546b59d2c7d9f21f3530ba4c9dc1e9e2b3a59050f73b12ab345e6667099a59458285d9bcb57ccfe3ea3))))
(k 8 13 0x2d4911bc869e67ccfc7c96a9f0869f6c125af98b8c13ec9fbe482cec45d1143583458faec414f93ce3612d86bc4f33e53728a78886bc6167ca0a5f9f8cb21511236634784e8c0855b6a56425a922f92da254ed48c148294379cec4fc5267e8dc3511798cb0389bd225b82d163e971056891f74871869173ec7692b1f22e1363e41b69153e43392e4a9114ec34d23a48abec429d24ac14418eb0d48888b44e91de25d2b0d20a34525858712661a11a4ec443ee2ea1c7c836d11148dde3bcf18588bc7df6690778f90b09f0d7793e919d87ca7c8dcfc24525868b330616ef05f7d9263ed054fc2fa7e763e65b17ac877a4474a321d29186ad4465f60439d4ed2cc861a8d03dc64ca9d25a48c91c150b7788bc7c777da568ac7)))))))
(br 97
(br 74
(br 75
(br 136
(k 7 13 0x7908d2d9fc7bb14434de10e91368f2349345f91e23a46964639d64d378c711a5b0eb8ea14e21230d348439f3173dc7b9bc7c8f71ee7cdbc763cc851ee864acbb8bc7c468f6ff36ac41a549468a5bfc4d86aa44291d3c8791a49a14c28a0cda46a7c378a216c3f9bcb23fc3dc3484944593691d23b253c8869046d0a27b94d7fd24d29d)
(br 66
(k 7 11 0xff0c641b142ecc615d071f10936a3a277090df0b24aff6287598c8347884a0a631da1bc63829fe7b0ed8493f3dd23829fe0399f98f3948e165b8fac4348ff8e91f1651d8481a4b71f588691659ec242e8b31d90a7424248c7cf724e1c5217fbacc62c4319b48d851859bc762450911b8fc148abfcb6b3)
(br 101
(k 6 9 0x4093e7113e6d21c3de3e6f1023f88f9d6755483aa053a5b09f348b61e6691d4ae8307cc25058f81dc7dee7b)
(k 8 15 0x217271594161b170718696248c3fc6d66f724e9190d589d629f23a593f85bfc4187cc247983f9760a913183c94c8306d4186e164ac36a1248c6c7614c3f98d764255708fb1a369131c2a922b52128ea74f6204849c445d27178752fac43da74a6a72455ee2451d13f18f0659c25f20c68348e0a18dff4b29a8290d798a5a934d22f3f1439494d2764305455ef3b20a4168a3e50d29e52677054883897ca0a8f9109d92be6131b0f98d98e8b8f90fc0b5623aa0c234723ce82475d25f9fc2cb71f020e7f0b7689fc9d0d42de622f0d7b89fc8d1722ef90818abfc5991f0b23627e5b7985b7fc365a18c8321af3212f90f32984d0da5f41c2c76892c25f27f8f327e8abde762a486bccf98d84e562748f93a4bf3f8596c5049ec5d277ca1242445c7f4f7faec425f27f9ee3e69))))
(br 63
(br 72
(k 7 12 0x3a49d4443ed665b32c3cd662743193622658ee10cc11e688acc65a764e4f0c618c759bd963acee1d27dc9c3d9d69d2ccb629d1117e4e93ecb1dc9e0c65256618d3f1f08dafd178f94e25b1b3ad665b1e63cceb4e8794fb2c57150493a81d4b671768ff09642d3327f1b2dc7c7cb2cba02dc7d1126acc59a4b151ee1aa90a23d9f618a434f83edee631192e8b62325d3dcc6651c56685)
(br 132
(k 6 11 0x8a8db2745c266814e8388b3799f7270b3179da140b68dbee4e8ba4c3ce4ecb09d2fe4b111668aa464553313d8aaedfe15271485da27490c944ea729989f5dcf5f31f)
(k 8 16 0x105434f91525a93b6121a2a65a3ed26c107724ca20ad822d49d1263b944c19385b5dc842a44a2328d4b652628594ec44a09271033b42c23532bb2d885c9c2c6fb42c5b2ee4e75d242d9d73b3b885a74a9659150dabb04db2a2ac10f29d888306323062b271db2123d0d0eb7d92386cec42e4e97b2eb24110a10a71485663ac35c54854f90d1664f2158213d6a4341fc44850fb3ba22a705d434a21dd1136a7d765501545a85388633c91153824dee2b093cad157d9fe854c877444888b47d93e851177da0a0fb389b53f1f5d9111e49084ee4e8f9ddf67ba64758da9f63836982995a8851e47f9f23cc447b88ac7e2e4546f4381f3279e87b7bc7ccb31a053b1d)))
(br 99
(k 8 16 0x2ecbe8310d28a0a7b12621c7a1ec2fa0d7616c7b0d28321a279dc85a127493f86a4e7242c9fc264e6d0ee25aba06d418f669123279de4e912420b691a4e162931d8286924b2d476228503590926c441d9a50e4543786e20a4e8a96c444a23a9a4f60c13a96c77c8d261ec438f6694888893484a0a7b07a3bc9e933c8829ec414f688934439ac4760a85a4d0ab301d96c8f1093a90e930931ea2a7736814c7a9320c773c84386d498ef1d42a640d249bacf20bf153ad0a2447b9d71136a7c428d61d5111d63acd6854787b9de5b10a4652588bac1f90a4962216c3f8fc550e48c2d8d6eb162889b526424fb21286c8ca6c44428258fa2287212869094364675222212b1246babbc14f69d)
(br 123
(k 8 14 0x18c1de5f429f6379ec4f5de8703d2fa4c0c6878e8872053a5a8a28831e63a4747a6d0f6498811ea76721ec9314e9112621c7b1ea764e075379669110e1ee7e1ecde9d8a89ea331d0fb4190e59a448ea750a5b22a60837a453e20a6f29cf621437a4447e467daa50e432224462a7c9824e8274c6379a4274c6854f82762e5b0c154e9e6f1524e84893b172d8fb59cbc434b665bbd0e0695a91148c342c48548acc34aa443562428de9d3d8869b4b50329d08d7da1a5516a5891a3e5452c9a4434da3c8795a8919ac8cbed0d4ec75264f07da14204268d279919ad3e1548aa3f5f05f8289f233d84b4b610a5b1d95d2781d96e2f2f1233ec28a9d1d96c2fa98919ac2f8bc7d0e1e4850be13f8f8fc9697cda42ac45aaa506bb)
(br 117
(k 8 15 0x37a7c8725e8f132549dc3487b658a93b87c204d6122cb2151e15cf64bc47c5d0e27ca93bd5c5482cd228f0de7b42cfc1bcf62fc5fbed0e21459a4488a751f271272143b8aea91de37a74f6075549554a482cbcefab8ef10b179f97d260fb5fc9c51df72f3bd0e5b24e3c84cc750a15c3d0df275a91124c7ca32588ef3fc829ff3f1fe5fd2c7d9611647a5fdbe424251d88a147fa2f151f617efb439214451f274e8751de48cfb2f9ec7da4e445de87548dc8890a24c790878ea15661d449e4687062424ba16e467b0d24290eb30ae9f48882902931269f5a8469da931fe358ff0918ccbdf67b1197d9de875493c1f66935923123889a42b917359497da151e1257f96c4465e7fc8cf622e7dcbd0e2467da7ceebb)
(k 8 13 0x3fc48dfeb1086ac5fe7b21c7f90ea707b4e8124d63dcccb53c8550f999c74da2a4609f2b10f99f97c3e67e4fdde7b1578b8be872dc7c303157f87dc8e1208727d029d7c8f39d8ff969a4414f60838690d8f9242f9de55d278f96d521f6a72469f3c8f91f71509f9088ba3f4547563051f64f927033452868bc75630d369dc3fd1a246949561a48c7b25a1da0c3fcb6a72643ba7cda23e6922e1a5218fbe4349ed3a1a53748ce92927495460a47731e60c5232da43253cc442a9193482c559969da551066923e8b8ed2767247cfb91da4b6106511fe7b1fe20df260a463d8dc454a2608779dcf64396e660fb4cd494e9a41ecc54e9db092c2a4c764245d154449f1f27f9322c499a4c74da85))))))
(br 98
(br 78
(k 7 11 0x46c8d9d68724c23a88d249a16ceb2f9fc5d8268f365c9cbb17e3e4ff919fc3da5c9e1340bebb43c4475a4c3d8ef3cd0b39b2cda2145d2fc8731a3c8b8319028503dbfe4297c457642c184599095740a1477a5e9332dd61de3f8f6850699893ba492377c448bb2dee6b)
(k 8 13 0x1f285a12eb25e8f91f1b23675a441c47bbbcda3dc389b4358d249a056a17f1b10a4ec288c749269de2cce2f748a7c1450688883428f721a5119649bad6a1eeb30eeeb22a43c341de735987f9ddd68d48a643fd320ff1da128e8b51a1fe30a14429e44263e445ee7fa347fa64be11f1d5db0b09c9378dc7dda75c24216ed42be447c16cbf178682ecda8d26431a4622f72965887f1eca5a165b8f8911222da36222fc7903d3b4b6b142bfce2234b52c42349b1132c3acc6854783b52223e6d4983fcda4d88831bb50a27f1711b8bafc889f22168576c7c9fa2eff2dac41ff1f2d8e916d22126b13dd02b50ba1218a97465a230d7ba650697))
(br 116
(br 76
(k 7 13 0x32c12e9194c347b9158ba0a12ecb1de7a087152cc51442de3276592697869d48887586882cf412368c167a868d49ea1a650c8a70eaa2c34aa3fc7fc44308a78ac149088f8a87724e0b3d24e438cb8a8eb0d488b323c45622bb13e47a444167a598cb47a5e3a6d09714e5b88836a443a91e9765816c8232a44ee8d)
(k 8 14 0x1319ea5a8f0ff4365a106bf8f820d2f174352621a45e0a2fc34a3e3e973aac42fc83368934446d2d425685c7d11269968f0829ec9a2096a834b9151157bb2c7f8934353785843497c5437c46965b17e37b2cfb7b9b47f859983273f94b0dacb22e937b9d54e3ad0d1743edee6388f1dc979c4cb759b4b54fa44123111670d7b8cb1961d71158a3c4984b5277fd543cd297fc8622b34b88abdc31e2afb42c7da763f0b3126659c477488eb31c978e89789af70d8f72d4c71fca423d8e4bc5d3e3ec7dacc2d8208e25b368fb59bdd4e8d))
(br 104
(k 8 14 0x1de4090b1da97c150a931060771b1fe5b1092d9c431a3c83429090852f9066d23f0d3aa5c889119885b1dcf64f8f727d8e03997c3de823b8d8ff1feb1236f72dacc215628f4ba34215668a911064550fb3bc74da11536c44855d847a341c83c97cff5991e6d4ba640fe3de1a49dda931ee16d663b43fc3506973a85b109269da7f2663fa7c9942821cf64b96c2cc7b978a720c411f6419a5ee7f46aa44f91e1eecb1dd4e1fc349cc3f9dc3b80ca5d21cfea98f892a7e4f1fd267505d328ee0e2f74f932855988746c3785b3bd2645c37c3596f7126538ee1cd1e99368f73d90d0b6b320c82a3d2e91)
(br 134
(br 56
(k 7 13 0x2641fe46244f6a920a1fca94a48e8938b89dd063f3f7ba5c1d43aa5d5210e970134ba5b3f9ee16d2e75488914a4754c891109589ee9746acc1ee439b51a24c755498216c4b4b64f234c11ee20c5b399b522a70995d922246993f88d0d6993983da4488ac52e8f)
(k 8 12 0x12ef73a87b46aa4770be3d83485b1fd52754b8f74eafc2c52e2126d2464b9d5324447f87f1ccbf2324278a2212665c84f19f8cb20b11989b488996974ea3c2355227ef74453a2228d1e2144f19888d21e229d36816c7f46aa4f61b582a718e244a92664e2749908f4e952b12723b64af10b12fcda2c4c759a45262ec1b522930398fe934e9231aa3b9b522bf0fb9384ca4d8eb39d89cbbc4eaec7f0febf0fe548494fea948ace3e01d0c54e4cc48e043fd235523d1ab104966693aa66203996e96f713b7bc9d2329078c9cc720a5f9fd1e07e244b73153a762202fccf2778c6c13ef18da3e0da85bc64e7f23aa089d3d8979299da4e918abdd9665))
(k 8 14 0x3ec46c244255d47652791322450b3d1261fe5b2127fa34754bac47fa172f11d9490e2d4972667a4450b14517126999785aa5d628f0b13a91aa72363a8849fe5b1d48d2a52e13e27c9a851d47594e3fd2e8d48afc4789723a9912e175328f5a84b94e9126454922cb1dc48909549344993148bb52d3a848c74599ee12e4d5fa7c2cddaa9429091f72f0fb48afc2ee22f7469050a93fc7c939dc235524fa0c3ee5e22273828308fb979ac245f61351747df28723a48c153a0d70b3ec48c15328f04f1750a05d48c7442a35320ef7ba3552b30f94389d236918284ec44937ba9ccb19))))))
(br 117
(br 74
(br 52
(br 55
(k 8 13 0x1111c4a14b9ac206a1446ea1ace2a30204f26b4f888942389ad2e1111dc812694c136ea3890c8a92e204a129f11ba8e26b51cec223492223bba52d10b3d369112144469a6a8b5939ed3a25e7b22a83a135312e25d7c1546b3d92e4671f3b04a2cc5dda5112e3d86b16a7b13f859118ba8df213946525ac9ec5f8bea381b3c212c725d6610c970868535a1c21911244ae10c889225736857244ba4449a25d1540c4ba078f04d40c854092f752fc3ba8e4b92540c9d3aab)
(br 90
(k 5 8 0x84bb4a18ba772344f6324f484c949c8cb4b64b19a8a043b8c7424f691212b1)
(br 41
(k 7 13 0x465f27f8878e87fa1dda444b5d364b4b1d288ac4465da4963a32e7b090d6315623b4fb6384e63aef848a107550996a69b4889971d023e234b92a129d1258199648542edc88945898e2434719e6b7690322255d2e4a4dc4e8328184ec953d4bbfc889378ebbe1343103222a909d92a1218dda97438973b45d9b4f606716a75025910e12eed2222a64a8e89776e8cb22427521e96534871d6128d)
(k 8 12 0x9eac4589238113953463206cf3d891284ef512169282cd9d439e88bc2d098cc84429768b85dbb4a25587b22a279ddfe0a32149e7b146775f91706d9e9444298d3e1b48547bec9291790851ab315058d250a4947fd253a36c869a4643fd1790ab2294967a1464ea045185fc8d3a36a84275d2b1195a48bf9ec863a21ca1063a4ac44bc9dc5df64753d495fe4ec7585c85da23a4eb145463a4ec948b93a103518ec644986d5085f8e33b2e93b45d3e0e31765cf61237))))
(br 67
(br 76
(k 6 10 0xa2959768cc60893b5840b1cc19491e2765b5d8284aa24a141250a1c4fe3d0bb389826d1090740c206bb2f90540cff2f33cef19c74609521accb3f90332d768d)
(br 55
(k 7 12 0x5f5896c609112687da12609fc76a5d420cb1d4240c49aa10aa849441a660c74ed9c9c50ab308ecbe2a0b650c54fe4242aa845b4b82a94926c7509037109ba8c49a2aa841431d4249a810962a9c50a6b11114416c62475eea10598e9f2814e8810a6ef4b8211d522ab23a8b93b768390c647bb522cb)
(br 41
(k 8 13 0x9340ccb08262a7a1fe320725a6592d12ea17f91d82a065748d474b183d644b9963b18e589520cb8eba66e0fee93160e5518e54890d140fe8193a2a81c753a48c2691ea598ea10bb0348bec1752209765c64b112f210ba91ac83113a410712752f1d14262a447616290d24aaed2061fd262455632d111de912ba8111d889653a5249312260c0d1154c948389cc1d8a11d839ab5920e8b97e3b8c849ce45d13acb9e88ebbc88bfe4b09)
(k 7 10 0x12e25d527104250a59b2881a749765a8442521b28207498ed7672b1156509960caa132c4aae91d35652910a1142b30a135cbcfe274857f83aa744ea4c0e3498ea151e10a9d5f8510f965a84b114258871b69049084967271486da5506b194855093d41d6209e9738c75da4f48f27a92bfc3fe763fe670713d588f6ef03b288ff38aee23b2baedb423e0e0eaa17f8c72c47b779061237))))
(br 72
(br 55
(k 7 13 0x3ec8f03b95c53519c4658862d8a63b9545594618cfe2acae650a618a7b5093e2848f558e91294ba2b7549e2e08295cb1a4a14a113f037d8658658e50b3d849b43ba0632d1e01897d0a0c4eea32c58a4f5091279ec8438c6542ed1423b8321d2a1237118a82f8c46716a5b04468f27369ec2886729a8e069d0ab7491e28c17dd27d9ec3d96e060ab1d8a32fd248f429965d)
(k 8 12 0x21477042a7d6655818d667f1ec7726c7432a7410a3b3d85b13c854784fa8c7b3b9b43ca066589f23d0a0f6cb1293d1053ee5e65c66ba4f50914293a2b212168da0b19a187b35440cba65c748c8b32ba7e5223663cf44290942cfb9e90b3ee4b211039298b290634293e65c6452ed0f63a9665887b0791d64a84936224243d909b28c4584fe1093fbecf65d818424fe6308f1fe167511e76ac2849ed4225c76ac241e127f658ed17b3d8c42a4f72332cee530b149cf61627b4b82f85f2684f17cb67b81884a3c83a127b6587b27ceeb5))
(br 42
(br 146
(k 6 12 0x1671d3b42169696b148ea040baa316e0649874c0c933d8cf1db293b84accb8eca4659f70940d44207298eb04a8a2a9691a14d6d76c84a1a8a5463a1bc99059379326b3a51b11)
(k 8 13 0x1098aa5a3b9b42a28a9fe2e243154c88197ea337a349ca2a3bc9ccdeda368499ec424d6214f640a5d6223a84a848a9f2849c55508ece61379a888ba6e42c286173722f079cc744ad0b2a296bfe3b290998e90a05b1d50c26c223aa12db3b1daa5cb49ba1276a5e42c5115468588b137c5cb59687cc85111dc7d96a7b10782a872d22a41e22265650f31590a36da222909b52da281dd3b32e6e4ee564dc7bcacdf1725e11b65509219dbec4564288a663ae911518a3d8ef2110541e428a9769a162b596885c843fd0542c5390db5da3043fd8a8aa527f0a11426d304ff6b05dce4c110ab1c88609427f1292ece277a88931dc97a143bca47990bec4a499a88ff42e4258bb41dea216c935887760ad63b49))
(k 8 14 0x62cb49693a76d248c89d3b6923108f42a0623526c120640ebe2746f3ec8cad58a1758b9bcfb83932811263b50ab111788846c94990de5acb5032d82c9d47f4986f584289332109974c44ee264519744c8c446b0449ac43345099a28ce4949a4443112e3f8f65b818ed1196088190bec2047dc8676c53b9044656a2c490cec90962ed10218a609623d389bc3ee92409829942905119629d30718290bec28d327682edf662d44e260d24769d228d8b2d3b840c9c2c2a33887b609623d182588b51fd024f0e20e24ac662dbec6e4ca1526296c513e51c8cc15464bd445d837c653a132c5b0a0422ea37d966c18191513e91c96231d242485f6628318ba3d8dc992044f4e2b113e2c3433ed0224b2b9089e9c5633b4290b12b9ea329dc5c3ee770749892b14476325364b5123281818bf0c49f20f4b48e2309)))))
(br 80
(br 72
(br 55
(k 7 11 0x3e50b40c31bec829563987d9ec73b583b9ec36aae7e0ca733190913b0508e3bdac3d917518a33bcfc238e66314cdc13d039f88d3d9c42389d1b51e0752393d562f4819b481ccc5fa0b093dbbc2986d0db6b108628e27b9f87b9b51e3dce9071768ca2aa1cc6cb)
(br 118
(k 6 9 0x848a48d98ccb0e633c4259e7f9347f89f3f38a8c21429994c6212cb478328c21fcff299c48199e479fe30a149a8725e8aa321244649a859b827e7397a2b3110a4fc64e305)
(k 8 13 0x771055e9c490a0aef206838713be0b3f13a0f6713bcda8f0839f2a5d069ab088aa328d1b5d22c28c905a4e5c2149db9a3e224d0a3388ee0e2936385593ca3428710d44ea3c318774989d13e6d234e61708f3992f8d90c07136a3ce6c711a853084d09aff08d399fc8f0931ccfe47b1ca71703688d679ecab5f84d1d46d2760a4dd461de4f4e30508893682234e2871f2919153153d4649a47afcc22776b18d6d32c469037f8919357f3729c24368ca0fe53246299b8531fc84b14e224e4e9fc82bfc3d90e274ff370934f9c4c61b51e3a51908f318a3338bf1fca651c55414c36d11b829318a82ccfe47bdc3a4c69f8e91d414a31269f8cd6c438fe1fc851487f93e7bc751907bbbc14c20f78ecbd310ff8ac8ed60c6ab20a18c867b47d2421c7b7f94f277233fcdc9afb)))
(br 67
(br 38
(br 55
(k 7 10 0x1390bc7d8fb35a1477a2e849cc428473dcc22bf373bd5617eafc552f20618e6749212ef39a7445cf72388bce6fe08527c1e923ed052127dc7410c73278734088f179ba8c4de2e9395383893dfca4c1c398a631cdebe2133749d9e45dde97)
(k 8 14 0x19484aa43aa5c8c9198e841c6381115adda6624f48acc612851614663a4c451c76da3dc0ca2f27cbc8aa82ff2fc40c1ec5e4f979fe5fdac5490a8fa48730628edb4a590a8c8b4a163b4912ecb7693d0f64750a62db48bb2c4ac3d4ebbe123718e4dc712347b9f2c73f881234b1ac5fe478bf23c23632a91fea31ee91939b098e7f7d839a8c972a5da234cb0ea5351b378494c29265c5505ac87fc5511416da272f90732c8c69d222c78e93d1a48ca7a27c7453431ba53a4689ea329cc750b5911db08359fd8ebd035aa83fba4c59b955839562e12f1d23af922e83a0b19768564d22ac5434ab31913931d0a2928f4ec75f6065cf69a88a7438a3427966d4a161261))
(k 8 13 0x41315091bc99115265fe5cd398493b7ddac298399948ea14de47532630751a53a1fc6f09d3291d428dc328c6274de48cf72072f1bdadf61fe93903978dc49d0a637686b21533490ca46839a35321468d379091665e818a8e3a650610f63a4c50976a144ed8b9e8658c91d42442c645e88576cc6da2f4ed085a98c15ec76936b1b81826f0f63a3e4471cdda85318469cc10cd63b4e685479c497897c1cfe17a8b9843da0e81bb48ba0f094e84e917b58dd5510a3a93c4ea052ecb03d4e91d13b0510744505aa9598cc5c4ad3a46c24c20ea7311746b04971ee398319ce6684a74de444428632152f1d23532ef))
(br 57
(br 76
(k 6 12 0x1094bc9f042e2290a56217059b954fe40af442632ed1153690a0c26d2146a1da8ca148f328973dca362c747799641c8898aff9782198b197b87f8ec7151838a8dd28d)
(br 132
(k 7 11 0x27aff0589466d9ca231720e12f3b2e68aa167a41d8b7f090a3e2ecb1114757e18e6d09a9d82bbca68fe13428c9a6f04d3693a3a9ec32d03314759c87b314e27f4b855463d86765569a491c51a4c41b0a38a975239bd0b37)
(k 8 13 0x134fe4653e8d2223a81ace277bfd07a68ffaf85653a410f71d82a3c3bd260c77492f371c4fe0a25b25c8e9c4276c2ef06d236c2cb4783fe6e8d25c4e8ea4dd1a7f23ca71711a4e81fe761fcc70740e3a3bc3bd1a47bdc77997078892711e4098c46af5f23bc9b9de7585898a1431e5e8f1f20f68582cdc0f68523e0aef32e6627e4d14c2989a8d2142693a10b0540c767f07f042c3e7f8a934da454749fc769732c47bbe2e6f0fe4651d1157fa4f314288b9193aa348517e82a3c49d078a93b8e842c1d278cd249a2326917e466768bc7497a2aa484320e82a1483a0b511890520b6d248ff41d83313891740d074159622e3aa340ca6f3f95f45e3a1fc5f9ee62851fe3fa5e6eed)))
(br 42
(k 8 13 0x6d31484934770597da1220a9f8cc3ee06a3389961d43a66e13e710df378b91d849b52e0bb9b9963151538af40d6aadb62a3a9b5327f1413899625c9a16214c6f26829c5e5a3bc1352e531de659be9a6d2f662090c5cda1363a9762a04444de4c4c50fc610f62e1bc6116dc8943b0ce432eb309147210d618c3b8e22d06f18e724d09f26aedf74904d1034bcc138c5cde20e071af9be6e4d7dcc63a850659f8454dea32221863a7f268b11941ee7f2987f22a41e3aa337936621fc10948515a0915269bd460bf8aa12908c45dc8cff37126ef0fe49b2eaa8d)
(k 8 12 0x7d9da1d2fb26d242692740cde149091d24d0a6473720644612cb1da0a26b18d3a3689d0da3abb432cda4ec24f69702f2699642484b3cf63b95b0f73f9c4849eecb3bcea9303f638b20fc5929832ca64f9b4239de9d378639fc711d21fe47377d93d27a9d84a0425cea184fb3f897274769fc75a4812cfe75314e218a45cdaf91218bc25961ff330f737c5c58c25de8f09a62871134c5555da0cea319e9323ca611963909213239b9967f3088494617681a8c8f37176ef32cde8d)))))
(br 98
(br 72
(k 8 16 0x3a90b3990ea31032161210b3776a5c398734688776a641daa312699599947b881c24ed59897c5c039cfe0e85d044fe973176c94299f613cdf151f67683994c189bd7a40c7327c744986d9d84719e7381c254624c630e68aa52bd4c9c48187b208ff0b8933c97e10c299cd0e0c232a748d102779e40b632bfce6874c88182fbb509b28c43797e4709e9797e21243cc5fe73519dc3a4b1268da429964c90b29684b2d3a8f)
(br 78
(k 8 14 0xfb17a1257faf4d20f22cc75311070f70965906422129317f31288792147b1965e8bd32e4211797af4cba0a1cc232c8524c2650a7f11542d7a06f49677153f926691073bd267308517e6122e7de049a10c429fcc61bc2fbfd7687409ac3dd960a29312345e12cb31a3c1ff252996a8491520725424f216432dd23fcfba4c75310873c88a21c84a165e996734c906420ff42ccb39a3c8508651c398fc3e22ef93fd09ab8f951e4e1cc5253baea8ec387c919f67fa13571fea3c9e8207d2790a1cc22fc5d03f89cba206ab3c9035fc742286a1e49b3113b064bb23303558f64109a264fe730f9ab87310c219e4bb93a1c104921574b164ba1fccb7487fd05790f241929a50277)
(br 75
(k 7 13 0xde3d09e7fbb50a3b48149ac43fd0b768858ea64a8a123c91e0fe1dc5cef1290ec8f8b9b44993cd610930a14930e30359a34428851e5320790ea204b67b8190a212ef49ac4204798e9da9938899031bb56285359543fc59429072c440b2c3b4abc2562853881748d2ca6476ac41da85588854c8ecd6870812527146821e1299658ef1de6b4988496a204794a51a28ce94c9c60673)
(k 8 14 0x154a0c1d7a42846bfc42846bfd075ecbd0e17c6597b2f22a41cff8e90965a1ce247a642047783c9cd1eb14988f24d32b516243845cb59ba4a69127212c412927934e60de473dc27827c5d1537a1c7f9cd7a0819167e5f49892c245e89e2f4e74117a0c44927cc4d2714686f0399dc41e625f28c841be3a4691722f033e48dbb41484f37a3662712929b83ec8bbb6731d424e20878ea42ed4256636ac50a0fb1bd7a194871092f8a2855988728e5f3bc8445420e559caa219e871fe831d5e8fb0338e9652621d473b9c532a3))))
(br 116
(k 8 14 0x8ba7c45d1988848c460682a642765e27e2e7c81ed4b1fe5e9d22e9f819dc4945d0a327df66d4890312e519c44bcdc40d460ff3b4fbed3311d14dfe5191d3fd3f2546827d22094cbd234922b1124e3a6d2f4216735e90b8191d246228d4cacc2929d8881950e20b3737a76664544ec9c1853a27491bba3aff22a13b2713b2f88c0e4a11aa30ee81a44819461fca33b861454d69d7dafc1b52223a714c90b216290c224a73489353a1341853a5f13a6909b651322c4858592f91d269853b4949855c5d4949458834a5c40a7d1a0e63c8eeb5489341cc911a52e234b54f9c65a0c682a744e89141c45b9c5c2e637a766749093a5f494e91a2446f8b83f42d325f09f0de974691d4c9c4468246621e4912694d2cc9d174e88d0a69ce4ea2859a0a75ff258889f1114e88bc4532f71322d4476669d8bc15968f)
(br 140
(k 8 14 0x3dc4c8d53d20a4f84893e5d54cc47b9521fc910d5324fd0c082b55965d13942869a4bb5521ee8d2d44289a2ba453e20a7bc7484b2c750cb4442f9221d8e9b488a35328f11e47425cb63b8971dcc249a44da3b491264ea0da0e73d76a44c142851974f70f7308a33de7e3dd1f6d25e51c951ab31034f9461daa93a836a450a494398f74ba7c8199e3aa8d1abf20e4851113a69246aa40e8627ce221c690ed98876aad228510541ce654887083214e82660a734884cc74710e341485260fb55a450b4908baa5f24752182b2c2463a2a420a3a994684bdf28711720c1432d22f74ec451e020c85da28c858ea64a903dcc31d3b50a13230c7442bb4da91103399ee174f7548f74bd4626494932914fa356665)
(k 8 12 0x11548af43a932444ae8d1155e8ea9fc1c4a43ba651a96883a7d7a2a50e13b76cfd474b1466090954883a8c7948cf4398ea09e4720f4f1da9b9cd1a53c734293d10e9da7e94bb55253c734c899107a59f6911334517a24653114fcbc4456d4752d3c885123494b67a5251110b446528ba7c88911aba665e8f1a12071d4685d0f6bd25c8f548ff2a4184e63da453e111359f68d2125e931426068883ed231544742570fb222bd488fb42d2488867c0d1146897c0cff5ec7546bf))))))
(br 127
(br 57
(br 80
(br 132
(k 7 13 0x551d48512325eaa86a741273692ef344656858752744e9db5514e77c367626f2142c4e51151caf2e2b29a2363a1b4369de9ba341b67e4b92149e0e9daa9274851d62843a0b65267271074183aa054f219ed8c41e3a5543694f3d43488cde4212eb9cf4a5c344bcde4e13b4bcfc9ea1b3908daac46577d14b98a7a4353dbf90d2db314f5061ed0b1466d1339ca0a98a754e42d030a359d314f68285cee6f15)
(br 76
(k 7 10 0x42cea46c3443515468859d4485828db69048292e48c2ccc146d8432314b24e442e9241c843051a85c445b451d23f9114557a54511107aac551a1068d09716b145d92e758695449e162344b8da3b14743a586b50c28e6f0b1d2a1c8c368c125a176106d1d8a3a1d2c5a1b4652c841a8c2ecf7a4a72889ad0b1d)
(br 83
(k 6 9 0x1da1dd468705a912622a88e9f28732902bd1021ec31b051e18d226d0ef838da2a426a8cb10827b4391e42c858e5227523a1d62241c409b48e91d368b69616c40be46d2c9e69d)
(br 104
(k 7 12 0x4f49da46476564709795a7b4f1dc4e61a8e8f71591122f1db188727a858a91113d42c5448c76924d090a15da46885244164b13da5cda474829d26d24274a345210f1d4544283d9b52e48c149b371110db1d8294b14b47aee42ef13d269da02d869da754b8e94443148d42cea2ecd24089fc851d07e3b9df23c28ec3a4d285944469074aec68ac5cda83)
(k 8 11 0x8f26c451d2228aa7aa905aa583a96c7b829de91095a3c7b269de9d24213f494860a4ae2219e3abb13ab18751764b5279592c134da6a8c146ceec21449dd8d622c4489828d7983692146d841b51af308d96ac4418979b8910b9e658ba49091d1769f1d6c279a2b3d30c5c45e3a8a83592f0d06b79c5443c768228aa5cbca5c9c43c751712d6a92f6084397ec1799073cc51d0d2f16b17f43a4906370a50b159888723449e628520a97cdc23d76ef12e1248513f4d11af336a0e42ed)))))
(br 98
(k 8 13 0x11b0326e3dd7e2064d214f685a440c2bd468f742aecae9de21c46cecb624eb39587940e165248aaf48ac457649d035aa6416883589314884756285087588f321ce28d1064c64a9176876a143890a496062169d94e228d24a03aa364b03ae89bcee62918488d5a87107f5e8488bd1dce35d0fcdc4a51d2f93f928e25b09f1c4a242c819659e834ca8c2c64e495da2c4e95a884a44928358f738cec7b68a3447485a34b699888591223067bced1a244811d23b858e93dcf6286c1cac589ef3b1632d11a264b540d2cb6710e9b5a76494e985874c2cb68381a5c132bd12b5fc451e13428e865f96c93c2cee0673de66611155e90a41c9788a643085918428d31a5a664188c24d69d)
(br 104
(k 7 9 0x152246172721636b4c4891a23d3e42d328512e0d69727d0611a9927c27c9969acd0a08d5495d205232705992d3e4cb4cef3b0873b9063dc76c14474b685a9d2247445d1b3b1672b1d30b4c85b09a2ff0d2da0d2f0304861a754b91d4c84193275548598b63faa49f0f659a5d1b11)
(br 116
(k 7 10 0x9d8c325051d84b19da5717028d628d0ea91085a352e619288d16c970ee2da4532b3075488914e84e89d26c2e06041a063abb1322650640c2d7a49c9b89141c2cee27485ac233e96990da228756a84d588b18593f40c4c9dc63a5a44b6a709d93834a5ca79688d11790a748b8e2995e8939b47508bcc5ee2fca5cc64e9d08bd6e4ea5a5c1353a4caee228f)
(k 8 12 0x9913797cc42d8f6238a74cc7b988d6bf152131b0a457a10b489332f2c40a62db09622fe12a3468a31464fbb50ab31171e46b2472f2fd7a2162216ab11233d1772f96a3c0999396e96264a7858ed2cc264875185593a9c3d966699d92712b47c5c49d1e9913a21922244b613b273ba9e2210c245dab109d76afc2190558848c2c4896e96a781836a5c77a7419e3d9d5521d53206d98a3a19a1c814ea9c14f114e9324452d54a3cb21031dd2d135226d1da849114ca340b685a44da0f2915aa9c122b526248a9e5a29c9988a3ce30d)))))
(br 67
(br 81
(k 8 11 0x12b1ecfb1f64ac7b3ece30d1337d932e9079589254883ed621f64f489c4831b899a964f0fb48c5446a5ca643417655388ef1d0e22c9668d4cb14338a6266922348e91a99388fb1f76b0963d8857d84b3ec7bb59c42a4553aa0c6e4dc83aa83f07b8a89d47672456824c5da19d6d20e123719e278831c44a4c51a1947e5326a842ee627d8a9177111dcb386d41a970308352e0652e22652063b9c61a076bb10699a2e9bc0dd208adad4b259c48a87b819944547b934ea3b96d42a7)
(br 93
(k 8 15 0x485611b48d2648190a1a4588e26b4342a49d8fbec2c63a4e8a9a567da2b1f9e91540e1b091b84291d36c1c8e8872310742af2455f61748d8faa488a06ab688a4a071d18236a2281a353295042a223706947622d14a86b09a2f9853a17b1d22a4ba3532c51111b86b34830d4c9e344990994ac85330ed96d642a62296c944c9dabd95896d64bd1821f260d5cb61f641d5e43258ba3c1452a3a57a2741830d3a4aa2349d98d4c90a0b1729652e6690cae2221a6d0e988a1a43511d19640f67c96d2a2627b3e51b612aa4561a98c2606a7)
(br 105
(k 8 15 0x8525c9910a4ca5e8f09d47c340f6752221ed22094c961a83a465f1ecb68d548834b86b4cb444264a25c590fe1a25c91299a24849116ced9689d932a92929d3b8712c458b44994284dd67250b19d8a5a2b2f76a130d81a543187b6888ad25f655468933498391d45d65115acc8c8ece67a1da848dc7da2e165093f9224b94e1a2ac4b9ec3563a8abec3460e48d739e87d9db414261a9507b07c67096661a32f4f4fe4c49748cdc3593a154b64f4468b32f3f88d48d249a244630912586131bec3190a4b8517d9ac25ee67b388550f667111b0a125b0cf2aa4435a5d06a1)
(br 75
(k 7 13 0x2fea648d622b69895b92ac4f92ab219596c29883a6f534ae124adda7b0d2428ed0d2533452aab106508ab1aca603f9d96c959ac1fe3e7b688469ad32f706a86d58cecb626e8fa548e9a284a84f6086a45da68a5557030c60a6953143aa844a98a50bb46ab44992d87ca3ac54355655c691de9596c0ed42b1476932a12c894bb52a23eed4344aa35a3211624e8ed344992d859429b4d74b)
(k 8 13 0x152fb05396e627b03d8b6a750aac5092b82895a0aa1298a1142632132b5387b11d272f98ba9d561a4a10c6a905e061919249e299ecab59842a54508634552a1b90a9d028935422652aa935ccc43493cac67cecb6011b6d86d2e2a7c96d52598c1254689d2254e9b295713c8e1a4ba1b4331a26986a447684322a7c96d4e9d5583bc6133a84869a2428ef0c7054a84a9425b1840f8fed146aa4235a21b4ed20c5496d2a08f7b23e84c354220c688ea9555a44299423a43fc254e9d3dc0c308954c8988b66d1fd4e22a2f830d4d03a596c30a072b2cc7b22a3087f16d4eab4883db4499055868833383db449f330d13d95691099919567f5491704c96d1e5f25452cb63da9d3af7)))))
(br 52
(br 74
(br 90
(k 7 12 0x1467baa492a5e822c6730d24a4967e49d258390d91c247da1a275d3210831ed5227c838ef18e82831ed7620c41883a7aec189ed2f1f24a7c90d9c82ee43252c9254e4e249cbb0b12ed063da5dd32d10d74892cfd4d8483dc34e99c85da5cab24acf1061ec86a4b732a9de4b0cf869968303)
(br 104
(k 7 11 0x1742ea44f720e242ed28921514be1f6b1284da4cc7697c511426d47848cd61da49219e4854f83b4ea31957773daec8a892d36121b479246421ec6d1e4918eb4c7691e748850ae2f8c629dec8f90d760c4f61da4696c46c84d64755697)
(br 41
(k 8 12 0x293212041ac45e1a81699ee9d1033bc4a05b3dc0e86910ee0eb07a5827954418ce810ee125023c9ae2a444269548181a8c2c8289e44ea05f24450309447881a8d063f0da8d8a87b03da7642790aa779b413cd6a383aec0c4f6418f240c41c9c5891e47d77572d87951840a74969748d9091f1622bd0d2211f928790f34f9eaec4b502ab1ae2e176831e433c627b768ed11a2ae3a4853b2515620650d6455d2e2a3cc341774d45e3e0f69d244799dcf61297)
(k 8 12 0xb11238113d4561228e735109d25cb60ee5528546368869c48693f2548d0495a3e47e4a142a39e91527e9722a4bd2e1b210d64890a52c2664f1085d1033926c54855189d1b44193e47c7c1b47e33a1576fb0634f88527b4b27641e2eb19c93b106632723028ad3539869d4478f6cfa088a92f1f23ecf07e2ccec8fa7a25e1b4b11da4cb64205d7cc5cb313b8ad2c4f9673323a8a8b34561a29292c563e45676d323a8a836a3c36a4e838f9390b2a4c850abb7d8ed1118eb14909118e84ba73274ec941466ba589795923454408e22ca8ca18b2979d82cd46fb2829cc5542284b11159ca9b4181c3420c7e1ed021c41ec92a1358ab27e2ce4f5524f410d655d2d2e27c4f941a7c7d3b5dcf61237))))
(br 80
(k 8 14 0x69bec23ed11ee1f984fe3ba341b51e0da5318d02156f73f84bac4f62449723c88a2a23b1f22af37d93d11f86a8dda3dcf3689fc274fe9892e588972c9ee924d09728c25d3a309acfe0cf35914d140840a749125cf60d13f9468d14628e62911d828cee3da4434cee8d12e3690951897a7a042c94628c5d9664d7488d274d67f14cdc0752ad1e7b5d8811ed2eef17625cd62449f25ca62351522e28d7b1d0f3235470d7d8970ea28d1b4104a249233176891162519d48d849c428e1a1eebb28c9a2a49ca8ce95e85b0bd28896c352e55184ea2ec868aac24499ca8c21b1734622177179cbdc7d848b44fbbb88ba5c7ee93685e98443546cf05dc45ee749b51a83)
(k 8 13 0x974bc4bac441d099fa8c10a375485eaa65e2a4174b69758a3c20e0620c429ac848fb4272e4d51afc25d0619e3da8cca3b429a3425cf7488a3469c56615654ccca5b4c8fbdc1ad3a54964469c51f0d20640c971162e40c97309f612e8d0611d64a7da456645c7da4e559fc588755653abb09d13abb9282464a4d30a5d1ee907f0f7a68c67b488f7214815d9561562044c606b53f9dc0a3312147b5da3c8a89f0a27b5d9ee6b4e8fb1dc88c0c83014c9e6b0492996b3138898a0c6b88a341061dc0a5510950e76958f73181941444236763dcc62a9121296a4a425f60911893f313ec2e93b091ba1546c50830f63a5070348886bdc41a340bf153b50a4bcf746a3d521ee5dcec5116a4298d3e0ea5f1ee589c458cec9fa766b122ab11a488b18890a8f16a09aa92d4852185b48a0d2ed1)))
(br 61
(br 66
(k 6 9 0x3dca30c277146832c214614d25f618b6176a547784aa866d2361248df61473176a841362a2864d82877278832e8813b45d1b52ad1)
(br 80
(k 6 10 0x24e4d368c31d4444ba4f211153e521262a3415da1d26d0956a90d749d5a234c54a2b237dc7c25d2a5184746b6113d829c68622a4bddc829234ed2f7f22a4f8bf91cde9a11c8ea7e2309)
(k 8 15 0xa3424e2b32ee282ed2d61a748ed5894919f4116a25da24addb298f8b343612950ea6289d3dc9717c54b44c547851b14d1418ed16a76d845a9dab10fb8a85d0eaed54823e56778d4689047794d2f1f213111a2769660ba57418828ea4f09d2e8ea7f2989d2fc0d2a13c2bc0c96895b1a5c769f6a304a9d5da1665f89747c7c414b34ac0cbaa93896c86a3a2d4494ed4b8c36121847a5c5252e9558810d09629c428d8a8305aca58a748b5868e94550d18a41218ed2d56227f61534344bf2584a56061630d27c7b9844952b098883dca362a0c7b89774a3c414634f90325d46711ee0662a2c30924aed3445f818bf0a65716a8f191849a2414ba563e4d13a1052061a3104ead6be7cc9cb9a673f4a8d133818a86ac4b695278d102a8eaed5490d47e069569881b141528ad261afb018c352a1070362bb54677)))
(br 85
(k 7 10 0x2a45493429cfe1350703075888b329c8381ba43f8219354e41b443a94e1da7519c8304097d2e22b0d41936062043b52e752d8ed3ed0a950ce206674185e984653f83b57a20a7bc750a7f0fe83318c10853f91f2f0fe47c2ceaa1)
(br 81
(k 8 13 0x2144d03a934855992b0b085894c95da953a859a343b69646a16753896c4ba5e8fa7e47c7628476a554921aa7818d3103a19d44aa067917e2547120552254714b9312870d496065b9d85525c1d5da454f929a54a105b81a9e1627c50c5c8a9f2a90755093df66723e14f079f92f3cc764342ea1b53818814a4a7103454ce2fa3454881994792f92e7615c4285f8192c17e7e7b8269b52e5b9588fa774b4ac8ac5df61033b1424290913cfc42cac4561b0385a0c40a762061627e75264811579da5685c0c76a14408539d4812d88185d94623053f01bc19e695858a7e949d4819d96caf952204d58abec4a53f3a93241d030b868a901c671f615c2d3e77)
(br 65
(k 8 17 0x284bdc894e5cc4e31d4c7759c748e993a5e83cfc8fbbc2d4a7144990eea648d1f23f53318a14b67ef721a8f85ecc44cc7ea62624561b3312a6a9d31f31c0c9786d5387ba9daa21a82aba2d05a99d2a5d58840ba4b114e5d46858a341b54e1b45f21bdc67b4c539aa469fc973b067d2cc69da7e4ec7498e4e184851f3037b85f3e42a88d50b3cfe284b19eea5c7c3684d2848531c0c24e819ee633f85d3889fac4da5b4bcac3a6ba2a854a54a1698a733cf914e3c92b158182d52a5d0e9818b68110a994bc2c2a486174a224654e0e634ac439988f97a50c1c50be5a6fb)
(k 8 13 0xa1184fe4cd2747bec4c54224e6342d1e5b03c962776988d2c493915b28992361b030a4a84a7228a929d1a7f0755891a972d81339fd7cee66c53cb4a904f54e6681d7d233f82e90a469c41eeb4934c67f11a5888d169212b9d52e5b958750b7230b64fcec7cade129526314211a68a86b225553270854793355d273b8fed37d83c91ed305613e9514281ba4767f0be15881a129d934a12983a92a38a143a4ea7f1da5e16b3))))))))
(br 132
(br 57
(br 80
(k 8 15 0x7f2c6372714e28d2224e624c4cb8a8cb274754bc5c047a449b9fe3699d654b439621bc20ca79d9fd470718ab1931938c728c486aa32e7b4d29665a1e0e8590b13a236ab1113312e69d3cdacb8bbe44eca325e6e41c2d9632731a85c4493b2d1e10e5fe7428cda4ea1a1b49d2373a690bf368c6ed17e8a8cb83c64de0ed4290b3a89bbe50b4e9449093b43a0a5f90c518cb4ea5c829175f907519b4fef3117519378289132cb489128d2f3720a4ed1751cfcde09b3726eb6dbc9da2ea3277053f8854153e32d3b08da9ccb98c5c446568da2e1b4aaacc979dcdd7f0302449f1b8396628a48c6cc74b84e9a48da593b13f2cd224ec6c5153a3cd1736a5d7e1454b98e6d042c649a9d8291152c850f69d2ecc723a45e9a1b4a5a76221b4754ca5e42ef)
(br 98
(k 7 13 0xd63dc1d0b24e7104b9ac872fe36ef20e419231274fc6348a56f39290b3b41dd2295bce6e2744faec0d6ed8da5ddf3b083c344bbbc41e3a85bb5321df0b12742d1e35bcd3acb0a1aee0e77859bbd07be84b976ef8e8659de3be42872fc5f94621cef909dc3092183897779ad3b11046a45324e8710e34709bcece23bc1d4649d370976793e7124e9ba0d6252d1b13aef236274ed9dcdc4ec9d7f03)
(k 8 13 0x790a73aaa415cea32ca736a6445d96204f18e848445659752534a7485882aa59626e8511a5193e7729e67a4e45e1a839d85a90a2ecf41a4b13ac3429d2221a4d589b42a454a0e761468323e228d79825d1a9f2162e91aa97785f02da168d54946770a34688d9885aa5cb24761a8306d4987510d8ea166d48a9e06d10b1368b146865a566b0fe77d0c4fccf81acc9a1b43696b1d1a87711e4bb2c32c53489b43f8da859e86b32c59c0c5990a4c96a41dde1469a96a99215da350da5496a4c51a4d065bce8232d22097264d6cb5a89142cf632206b5059a8cb18ea14c18b3a583bd6647d2cb12fe2217e58946b381a364a2c48d1253b9e65992745cf33bc9353cec7790e51c4eddb075189f58c0c4384b8f2b59eb2e1a71)))
(br 67
(br 80
(br 70
(k 6 9 0x918a395c443586bbe9f611d237c88323ea31a6639ae2a430ef2d8c735b3c34877d54421ac54cc438c349a29da2b31de1888e868f90e36511ec646c42bb45560e8fc0e2a0ff233e5f67b)
(k 8 13 0x77a5ca312e48c341c5461df1d09eed489343e5961a6720e30731c2226926a446889a63a2a978e84b8d258bcc4c9f7232064892f1d868691224b94145d07604fe7176a5414cf3063bcc6e718681d8d6299c5da4356203b23ce2ed3d9d47c8f9838a33bcfb11e41c51ce5f73d10748947198e8cf27b1b11748c1c4c52e83ac423d639ea62f909a454c67b76a1483830c6c8e0811860f1d1ec9232c588f75507b3acc4b288e4c64640d6d29c63a06ef869269a3cccb18eef09a897223e47e530767792a6f19629c6f268cb134510691533c5124a048198e0c70331c926111e759c8486366323c18c8f348eb312364ae063bd8a49ca32970383d56220d63399624297778dc2c4a2249bc769214b933819850a9d))
(br 74
(br 143
(k 8 12 0x3bc6f2a48a9f259a44434931ed521bd3a1f6a92752733c0c2885120481a666306b998bf0ce3637133289bd3a40c1ee0a3ecd73346d527f03ecbb3d435524cc99a42f93ed3a0ba46aa5a220e4f62b1d23532bb13923afb59886bc6463c48ecf48ec162ac706f14c298df912086d31ce26881a5965b18c58519289ec6b0f1358f6531bd3a18c6f0c6371071b6961b5078d9ad6620d2b46c1bd149da568d9fc8d8b63da455297)
(k 8 13 0x1dd110a78da06bf1269d8b323c3fd3de61e6919fc6594db38de2ecc747d7c4999688d3c7cafe362fc57cfe4357f4d3e607271968690da68a09a49ec748d8a88d3c6462753725665cf5f3171114b86d18a4ee1a9108dda5214bd3cde4dc934443d9f2cb10d81a764ed39b3a7b5f13d4ed263e5964cd2188d3cfe2671147c1c09f0707b33ace060b39cc6d8e495214acc70889accb3783da3a8bced111bc6c4ee1a59c0d2eef))
(k 8 14 0x11e53a640a78392e813c63a2fc8f34a7429d1f909e28d0ea16658c750a17e9131ca34683550aed0f64750a28ca736a441470732e3a991da2083691a4a26a3632252538d548903589d4408a74888f12e51c75326d0d223e3e81a361a7110d4b90a11f81a8ca3a5cda0d549c348508547975520ba45cd51ee1a7521423d561dc83519033554e6d48823f253bcee3bd065b206911fc928be388839bccf41a8c970bb3be2224e8eb3cef81a9d1ad11324e84289a658998da74fe11f378d61dd1e9d11d31a65761572746c163398f92752e0e11f55d0b3732e36ed083d2c47ddb1b588594ebe43b5118f921099b4858d2e42ed1624ed1636ef4b838d3c7893aab8bb22283a7c5c4ee0e1329b9c636cf0b2369063ec3891d4e66f855987b3bc7d46c5)))
(br 80
(br 147
(k 6 10 0x32c7da9ca6aca7691d6888a98c75236819f24f0558e22d18a1a6f9f865d8d1512e63bcc85a46fb3e51e952627da06bf)
(k 8 14 0xf318a2149b1d0714a8953a89513c3aa8d0aed0752ad174a877cc43d8761c5173be869731e0a5f9b43d8fe9d13a2393e1b4752088d9fc3aa7a90a0b1f3bcc74a88519141d37679918f91d46111958cb9bc0d7e28c51a1446e0e20a7112af98f9df6514d36a0a8ba7c26f0334d2a5fb2ec64b02b89a9541895274fe28c445465712a519a4ea1b49ec748293d4a87551bb50a144cf126444f941ccf3fc6c27459a562ac734c8ba0e2163e1a4429bcbf79a8c9620a4a9fc4a91a71027a8c9538a22750fe4f63a46905254a376a14474f14e435de7d8751de4f8286f33c1eed64167e7122e23b073787567a9cbdcdd463453f054444ea23679cfcdf0b27e214fb8f9de7b18e7790d81a7c3789f1beee25d03a19a52a4650d077a6ec5274421267f1ec9b6b11781d5479cfd7f3b))
(br 74
(br 147
(k 7 12 0x5fa9a6d3b468aeea183ccbf779f97e4fc831fcd33b876d945d23b2342cec628fe454974787f48c23cd31b42de21fde6cb13f9e8b0ced298e883a9b1d7d943454a0c1cb8a429ed35da4f5f31f24b110b3278949ecde2773f47c3e6befb28279b38f920e599f23e6be7f18a5992986cfeb212cab1673b45d7f03)
(br 157
(k 7 12 0x1bc8bafc83bbc4764a46d5d455079e93f77907465db1f115349250c728e2b4d8f88198f1d29b2383bec26a9647c0dd3c42a7e7a474ed8cacc9e9654e9031c4aea7a857691b28c9745494a97038eb1411d8dcfdde3cc53e828cc8d1d838f13be2e17caea5d1511db0bc446d1d9fbbe3f0d)
(br 167
(k 6 9 0x1664bbbc4a67b1712e0ea971fd8a3b51ecb13a62c44446164a511416361fc948ea97658852568dc34504e33d7689727aa6c95f23e48ec1cd529a62db5f71f)
(k 8 14 0x92a570320ecb4441bd065983abb4479b423e0a3a974f608f2e95c32d2e598b51704796c852bc1428cba753897f1f03f93f034460e41cb331dde3ec2fca6d9d05819466988323f16370f6839f23c9f63e53f788fb428a38a9bc82a1628e3ad18f8cb18b111f662967030fe479051d48c9a25d11e1bb285fa0a7b4f83a9fcd365c7ec64b2568b855cfcb341d1781883c96225e44a5061d5474b2330509a10a7ba190b41517ae93f25e533d8f86d3b4d10b31569777a0f0313a62c4469842ec28c944859d67a2169790837d84429c44765657e371910a268dad182c7eee3b4929f6629670313e62c442a67a68a32344122cc4f8752ea8cae4f41767b0538c7ec65f))))
(k 8 13 0x455294753d11a2354ea3016c750a12eb324efb46afc8d93b5391e1db3f27ea7518a18f39e9b426a357f191262531d818935391e14e269b4b51d5960ed4998e6992e6d1d67a53c3aa4b3b2768ba9d470d11a25de685a3a0f3658d25d1344794e750ba389b67a1e4752151d23e429748e9035590334d4e6d8287f2ac479069712e63bbcfb9081c42fc0d4e0bf0341a34538a70de8325849bc5032f9b433cfb4186d3ba1546d112e3bd1e3b89f20c41c0c4786d41a5d621c41dd3a3aa427f13a58c0c269251c52665a5cf205b49907031fc8d9177788381a5d7e2069bb3ca187533c7c13a9f23b0d9291d27d0d2f9dc1ec8ebee66989631f74f9591f3cc8bc1efe53c81c7c88c1e4a0d2a2a068d4f51d9b9c440d9e17cf3444da21a5f3ba0d46c5)))))
(br 72
(br 142
(br 74
(br 129
(br 47
(k 7 13 0x5048b96b190794ec9483a96275793ca524bc791273debf410c197ca6926894313b078cbec21df63450b3ee0a3edee28e971f11b4bdf68c85d27e4ab3063299a2769114eb148f8d57b927536b28282994e4d438ed5591f25685a766f13b97d74a1a3e7bd2c7d96a76c9e530d)
(br 67
(k 6 8 0x53a0f490a765c641fc9d658d13dc7c3f88ca74a72e9197bbec2994e8c8949764ab31624e8c13792f2fdf623f414a5da0cab33054f0d)
(br 147
(k 7 12 0x8354c67906ab17e5982eacccb2169d86e528b8a116a769ecb367833954973543da85576715f45cfe5f83db2d0d509414a5ab590fb2770d4665214f0d3ed1f3189f9bcbf55a2ef712d9d956929251db293c61a52453686304b3a4ca5f72f)
(k 8 14 0x27c5599e2ac52ed0634f8a12ad9625295a32fb315ee41c7b3061a6f107a19deb514255b444082baacde3f86f284bf15657418cf50447d2f829566795cf616c559066f25e8f99e7b27e279dc3d99e7f25d8cb38832cdf620d5625c7d9665d1a43b9bcb63dc3b4533d8d24d08cc34c5378c55acfc5ab46da0e225c7119c427b0533f8ce5d07f2d93f13cee195426f2085b117b3d04a4a32bf0afabb29505199fa0f0d07f2e83dac4a72d86d5089a410c6369da0d2f727d7e59cf7a08a0a333f4cc83d761b6d1b833cdea32ac33cde3fa0cb309f2692fae8f74bdde4660b6d02997a2e52519829258d87b2cdde412588cbbd1741495929928b554565a494d2ccc186cbca48c186bdc473b))))
(br 147
(k 7 13 0xa709731c36c660eed27a32d1f4461af10fe6983da1a91a1cab07f319dc148ab8c88da5eb32ae5285a48c71667f9d9255349dc1e3efb05ac1d17698b3085a4c6c813f9173b4b54bbe488869286822c4ab2563190b3b25e5f91ea116631a771f7d84b93b0d5bd2d5a863102ab13d8aa0ecb538a125aab32e2ef7)
(br 138
(k 7 12 0xf73ed891ee9da3e78a043fa5c3ed211ef11a68c725eb22911f82a0e7dd748387f47df6d109da8d1b7d8fb505eec5050bde82788d146d963c47da0e4bd063f3d23646d072568dbdd4e1471f12f07689294144ee0e8fb1c4ed41c4a0af718242c6df749)
(k 8 13 0x17ceea331c7d8811bc875590765bdc2cdf612d4ee7f0720eed3ed464443b9432d6383b682a132d118dd744b49a8b826b460e1a220d6b3f11721d2183a1b1b7782c4df172d5f2196839742d956658cb37c5c6590d9d8beb57b91b1218b9570b3e4a595d9f8f98dc1dda9728248cee3a65a12974c149d93b3dc34519d30b8f89fa473b1d269a370b6590d29c4cd4b8fc9622f127a3c521466763dd338f921a48433043facc8c9e24d1b45205718ce228cd21a67a394a43dd2e83b1452562464a4becae6d0a311841dee8dd25f62c51e5d3793d11f8cbec8b9570b13f8cc1dda85))))
(br 80
(br 66
(k 7 10 0x3dc8aa3262c0c81a0a235ee610833f88d6287ba328a9353d2287bc64c3170579e8b33098a4690309e613686389e0ddee1ed4643cc47bc649afb2167d863184491948d92f25f5981a0e8c80b6b3314f5f24d4384fe628c9c447e068384f8c93546ed)
(br 54
(k 7 12 0xd120c9f9a286a349f0e9419a4559066f1f6768e9689ec20a7108da07432089f3b3d88abdc9dba506370c206c41b1c38a231b8a90d2fc3ece2a6c16064b08a94f07246fb749035f8a745c55a2e8f7bc9c538c2768e906f9dbdcc627a6f5e8631bc7bd3c389d333042d18284d27c4998c8d1da06aa74e8208d4c26f25685b1e2e73)
(k 8 14 0x6792e2d0bf3ee9a1f67ba6271c88824d02b8dc2bcfc638189f8c66f2791727a7f314d20e2f73088309f818bf19c9e710e64393e40e3e47cd3170e6829031a4f94450e612684f951456d6fb0fb26a2b3120e40d9ec52aaf411c533d8ef3b8fb3145a0fe3dbec9a1f27309a4b06a4867a11e7b62c6cc29d0ce0b4d22a8691d2611174ee0f850e2c54367e3a5a205f89e87299a26922241c8727515749845197e7b9f23ec40ca68b8ce873de6222b3113f19ba947749c49a8d1054e874cfd1a147430399845a76b5446c51c55039d8c732ce7170e930917628874e8d60e13487222a494e10c9a9d7c9030de3b4fe24cee9d06f21d461a30740d268d6783bb3c5f8ed1da1d6665)))
(br 98
(k 8 12 0x264e61c4cb4452f1b0792c6362651776c2c10e714b84ca8e7e32c9ea4b418da4e24221d414bc6dde3449712e9ecfc1cd332774c1ca488fccd1b3f88da96bd2368511badc5546fb27639877589175f83b9cc32e628cd1c0be97b1c7c1e4ee1473138c1e9605550d47294444edda68cc65e47ca493b2f106b125e3982aa632f9da8c4bd179d9157dafca6222b12fd2d77c0c1e5f6132b33282f4f639a7c5e9f68ba8c2f45b33a2e993884ea666f2d4aca65174789918d06f7)
(br 104
(k 8 13 0x73073309da40c90bb62a4312f485da5f08340d56518cb539741e45a23c4c606a727cbab50732d865a3c8355808e2dc0d9e7110e3997c67a0c49893438be399dd461c47720e21e064311e8187dd0cee570875983997c79096653ba4d32237050cf3bc5a32c7737c2c40a366990d3a5470719e27f07a58cf276ef829272cd3126294c365f03539b445dda49c3d9846790e4cbb4ef8384cc8446de2a30c256414c9b2978ba6161263bcec4bd671f7d8a5a9c769e44c85b53a1c16a3e33d060b68753a8e068d)
(br 116
(k 8 11 0xa341c862d0d222aa7659741a663a7c5fa8df609351cec8f32e2e1dc9323c24e167bb2d323e440c1c7d93f0a7271274b85b4c8393f859f6a309dcb4b614b2dcec28e76fb4993d45596f7539b429d964a4ee24ca727e611f283e1525434e2126b30fe309633f1f622a8ba4ccb7bca4ca45c51beccb13b21df6b31062ccfed287cc5c598b4a61dd0ea726a341fc8fa2ea31ee3ef12655f8351ee4d1eecb0c2228da9292f5146a0f27f269dd4e4940b4c236db4658cb8c994ac97e8b9351e9d)
(br 56
(k 8 12 0x4fc85ca5463cd2c5190a85cf49384c8fb4fca60688cbc52c2d9f72f4696aa711f21e7a4465e8f2221f647e97511465393f2981afc829663dd051ee8f32c7b8fb32e06bf4f87bc7c3dd1a414f71f68736acca18cb8ba3d32206429bd1710afb10325c732bacd463dc939cd031f66590c47818cb61726d842d91e40df74b09e518991eeb381a3481982b553c644c93e1da2796c7713e7693481881ca53276a4c1db43948fb09743bb49a3dd268d5985aa5d1e1dc7bb2c52cda6592788bc41264b1265b32cda5a9cc4a505a182dacd1a0e765282ed12f49a872936c0d4f0d)
(k 8 12 0x9911ef13ec445ee81839a4d1140d4e47cc42f2290e69389d1a89d4f4b12fd243988781cc54e4451f47c1cbc8426aa22133414a5791486a893c44d583a9c6abec23d3a99a489340c3b8e6d50a5bdca5c0d4f11989b47684213398ac6224c826a1c9909fc0e4a4cca51ab30ee2233110383a62fb1119893f49e0f0d5391f11793a1d0519683a22f7478613b47bcfc3bca421cee49a226d0993b5260cc8730a156719)))))))
(br 134
(k 8 16 0xa596c7b25a9d8f72314e3d95d9dc449ea224f6e216b559d89da22499cc974cc2c558f6658a4ba4711634d5656a4c8998d853ae64bc1d1b88868983539d4175a2ab0cb2e871444f2998592f2c4c7091d16b33b27e8aae2accb4468e9ada47118bbc45aa6632da24ecab9f89332e5216cab1568d98dbca9c31931538cb4ccce2211198cbc94b54968444db313065e32ca16ad84888ab3485b11133aad426f2622552eb18bbdc2d4d19493b2ac9795537c945565e5fa9c3065e998891f3055b25aa4a533f85c0c17e9340e52262a14ee2e285772c4a7b1e4631c4ee429489512f949555da49fe16fb0b1a6840c38b2d4e4e877345432f988496970b2e698bee4215d4c65f078c893060beccb97c0e52ed)
(br 136
(k 8 12 0x4529ac50f27518a61092d34789d52a4a58b1714d585d2162751e5574aa9c23cde22eb16294229ca3a63331631774898a331723250841def3b1aacb74a9e5a6d0a7ba54e0a13157e1327374c0c21d4e4c5198bbdeaa1320be599354ee9132c59484c8cb53ba4f28d047bdd8a3dc37a3d42bd0629ccc740d9e1ef1991895852e9a4d4794ee92543da85f21967723cc51961ee79b2ca7170ca1ed8a509bc31af71ee8f508819e6cb74a9e623147b88bbdd1ea1256369d)
(br 133
(k 8 11 0x2c4d10b332d4e9529250be418f535ee0e60825a5d09a4ead51e957c8cb134beaa2ac9f28d1f29d74c946885ed0426497a0b143ee7aa5a92d13c87b1f63b542599fcc70f9928de285da974a840a347d9029d276aaa6e409cc659429774c5423f2d2f4237754a89374cf5e329141aa8c19294f48e7a3a57d2f462bb4aa274aa8a79eba4c5408b33b4f92aa22f3f53e7a3e64a73142c7a385aa2e9522e6d23450bb52f21)
(br 129
(k 7 10 0x11b29a55a36a72cc5f9eea10c58da2e4c4e97ccb48f8a6cc4a6bee2e2631b47ddb291591f72f768fb2cc4ac6d1f7c838cc43052afb3149d93165ba62f2512a29d7e09d4a92d6086374e042ad4e2556a92cfdf266ca1a4b413e42ae86929bc5f85faf4a125682196bf2a6e946d843dd1a7ca162f19)
(br 131
(k 8 14 0x9dd2dd31529b210e64fd2e23e3bc64a9a6715485967d88f27e7f25d56163250fb748f727a52e4a95a0c54142cba0850b2e967dc869a1490f33da0953235d31513d78c944b9a3199dbcc04bd2b55a0b45318a9312a618b4b4be7e63d064a2674112e31c973d91b31c97a0a547d85298cbe32ed0abb387fbd8e91f69d2f4255663ed8e59467ceecea4cf4659564a87f7dd763232c7da74bd0d1b28fb2ae9265d34658cb9892f3d90c8c2a4a70875494f253892d7484ec9492c7c46556525198dcb52a20c76a543b52a63262969345391b25e32908a798a3c46d4e76cfd42f9)
(k 8 13 0xd157d3b29ea0cbc538ab142a718a99a0bcc46e3211b9e96da32304ed2e8dd067a2758f15b8dcb66295c5c408a4c952e25e5655855a5c8129dee57c7bd4d2b8f8ed254306831917e53cc14a85f9c48fa5683258d919604216335712a989d22148f19e47a0d432d24b1b12d4a91910b3150aae2ef90bf508f90bd5ab064a48ca69f2556465513b7498a810a1ab97b3190a522546f47cbf252235e65062e3e51f3cd17a782ce829dc7cba27623692f31f25098a85919fc2f48d508f63e450d6566c713b8b8afd253b91bde2a1da4ea55491da3e68e94c7c1f2954297a3ccf98fe9c3d98223c957cad498bdcb397e17a431499e97a94a15ee2767510a5d2aa286ba8d142255e69d3f87f11f5f63c8e32fb)))))))
(br 74
(br 75
(k 7 13 0x10724e8fc0c135292d8ef9098e13b509acff171de1acab2370d23f157b8369d277da477c860e5146360e67a3f490c694c36060f93de5a8d8f79d9ac35a2acb0d240aae2e3e4a296c1ad667f31e4a6f092c6e2e46c50636ef8691f21a6d0e2509fe0618c711fc3496e0eed0da3a5211fe0e28606d1)
(br 78
(k 7 13 0xf649847e2aa1359fcbf07b5086d498c78fa3c1948f508f9455071bbb42fd42589021264f40c07c682cc1481a04763a5e241cf98b85d5ac3f98c8f7688118c83dac8f9294c259034ecb61fd070d31535883dac998da4d559bc1fc2d9b4b241c81be502a7)
(k 8 13 0x2647c9032fcbc0bf154cc7c7ba2e37847d11a0a2af722b034cb041f6d134886bb43ec5f979078fb456223d4e2065f23c19e2a5bc6791c7d32444869f6b1086a4cbb788f788a658e166b10ee378b63dd03a0a9c444937b88cca60699609b43e4fb32f03979033e62e13d509977b454509664f0fb97a37038386f06f7b837acdf6a12658e06f7b93c3de7643636f16083061a2d0b632cda60a65767f166508b313c8f63850bed032ecc718e37768b30cf5081dbed66c71563ed62d3378930d76b207290b6bb1e217ca13c4c12d850bec8cc0e56888cc314aa248651247a304f1368853285)))
(br 80
(br 66
(k 7 11 0x236f93dd0323e77a2a7b8f731d1982a06610cb39a0e45486608639352e4f51930c5c3186e28c4e4b33fcdc1c8b23718e61268e2fb11b8b92f46df60fe5ac9a31cc60640c972067f0e2a383bb428e3232c6e3b4c699)
(k 8 14 0x1840c21d3f8b33056d0d6d63718e6098c308d2408816383a4aa1e9c47d9a4598f76b519343dc813f845cfef73e4aa1f2551da3ec623ec7ddacaa7151b142ca6a40c7b6a87f1c46aa9c355664d12f1d89ca2afb40d1f6a8ed1fcf76b23e3d98ad1518f963994689113a49a1ee2cdf64d1f2736388f60840cfb189c4e90b31edf64be061597dacc7b26dac3ed032ab45468d09a484a30532694e29c6af91dacf0ce27359539da7b3283d83b13c5926bec76a6e658973ec9a531de3286399e3b269bcd23e49714e3d06598cb23508da067f28c1fd1f7d93381c5486454575d2310d61f63b45c87397c8829de2d9bd2e4d408a73bc77dac47cef1e883bbc6a6308b98c4f5390777a3c0c6673d84f1b9172d87c92e6b63934c29d))
(br 76
(br 70
(k 6 10 0x5dc64670b362c54236c58abec46cd12ec761d2bd1a2cbac91b8bc1c51925222658c9251766568c0c65a061da62b448f8fe32c9d3165ebb206acca476222c53387732e2f0d)
(k 8 14 0x176e920e28dd28c8c73b9948f9f64552974929868ee0e30d1f6e95990d3a51e2cc8f1dc2ed9681c5c8199c12e638ecb2258ef24a4da26d10d3a51e9d2143b4ef838cb17b6f1114ba2a6745dee1fc518ff2f1462d8ff1f7db14869d241cfb62840b157606b3b9b5a21b49d478b31c465ba483b14409822cccf290e245d8abb0ca1df112a91736b46762742752ecb09d0f98e7718a85b583a62a86bdc197597bc1c2ed7afb10d659a303a9883ba4c50ff6b0a73690a62ca41853a8f0329245b36b45260f166166e9464ca28c2cc963d25c1f72f41ea2650c10b338ce6530d126478bb53996e90cb828777d83eea2394560e11f51ce451c1c51cbe06d1368789b46511e41d4ee94e8b34285d9df0720e247218abdc1c45197e2a19c8559bed8a21))
(br 78
(k 8 11 0x3dc934794f1110723483d051147917539845f87bc4488c64378a68d478bf206cf41c4451af10794660e81538888cbac85349a2e8f0da49d1b67afc206cf41cb2165e2a732c3449d7e3ec3091732892984b25f32c1bc8cbecda45d8e56ccb999351e10c839f7610ee2f4f230cf52522e308a320ebd32d024d22e2f4cb40907308d445e6632e4e5953ba43590724240c5cfb298084d3111ee3ba04de0f97b92f1719cc2c5)
(k 8 14 0x1464bb441037ba8d4e01c48325dbc6781a8c97689b40ee714949a4bb1424cbf29cda1358a0da8f176a70658c9d2a35ea045197e478a33063203de2e7137a8c0e288acc45dda7751ac58a851073597e252428f731c9a6b5987d8debd10a591f64f0fb2628bc0d0768a0c1a2792f8e23d8819c47d94c4bd1f81b44760fb29af441da303ac812caf9ee06d196acd4622e5b1f646e0e40e2e7f0e90fb8b9c57a22af78888d87983b3c688ed5b61b2f81a8c20e819e5a21b47b38aed4e8d))))))))))))))
(br 95
(br 147
(br 101
(br 132
(k 7 12 0x14e55bb45054d50854aba7d1429d8887d07d549ee5207d55a74a51de81a863acf12e13b11348f62963a14eed618528a167c0d575f1527a85d92f7714a8712e559115487b50b3dde13aed8fcec418a136841a95864663a4f4cf2874d0a59ecc68210ea113a55b551d768a52ac4995699a77417a852a62870d5506ae6310e27aae07171aa263578987b2ac6794da08f65da95eb23)
(br 129
(k 7 11 0x94dcc5094a4b23a495d62f663532aead88ea32a5284963d4259194c4b37714f5389750d8452a16a61768d474730a97a9728b11911b3152a0c2628b16eae15531a2a1cc71710e0c48714e29e867320c439072f0a916d2e41c5c664a42754f1d0a543d7c53907173188b23a298914590ea107d4392ea503a96d2e26af524516a7a9b3c2d8a52a44f8b8a99788b93c2459e674189119d0e11267a44feab)
(k 8 14 0x2acc30c3889358ed1cb38a72a5172f2465583daa5860feab2668ba852220c43a5cbb106c34cd4a43c8891b8ea9c48aa5e30d0916190d529565dc29d5614b5f4fd870d8e8a714b4709729c949deb887ea9bb88ea5c4baa68ec3053a443f9f6be21a7d30e8eab8895f1b4b9083106c12768aa50a28711cc8348a5d4a1cc8b0c2834cd52071488ea409cc9a87123561489527753b0c8aa32459110a18ec368a29ca1908730e20bd848ca1522930839988f2d88f21aae2ef70ef53d0e43c87d05333e89da5c4798c0e69aa5e1e48a4c2ed1a8ea1e2e1066921e8d088a1f33919ed5208b8790e08da5a450f4999f110938d83b9172f87c74234c610ebb22c97045a34c643bb8a9226a9d3d1b10c3a44391b0d2692a17b0899c450f9ac5d4e23c9128e9199c2462253841a462ef706987a1a539fd56f5)))
(br 106
(br 85
(k 8 14 0x3ec7c8b97da2c60c0c4e88b10d4588b1fdcc7c9ef318988e88aa85231f881cceba0fa36becf798a2d721129d0b622e89378f6bb5287ba2d86630935290e13352a2576126b911d3ea85160ad030893d93c7ba062e50d1f4f240e268b489544a51d4582934788a1a7b7b8a0cbe06ef09133848bee5e478a50ba911f67ccbc4899c7d9ee7b2a8929129d09e91618f91262e542fb0f647bde620529225d86d0c244ba506072f1edde7f)
(br 78
(k 7 11 0x236872344a8ab92aff4584abfd0e631d2b108ad25f68b91147840d3f30a231910928cc4fa11139a3c39a1d12a51fe21cff9d802b5f8bbe461bdc4b91619c45d0cc646bfe22a704b7f87fd4c7f98d0e1157d9f28711a16cc6ff39926a1)
(br 80
(k 7 10 0x670fb1ed4a7f0933e89210e499989d92c7b9087c92f45df6a53f9cc18c7cc4d0e1ec3ebe57221c3d91b5523c08b1a2a8c24498dfe8b0f624d1752876cec8d917174383996c8b116871edfe971173790e22e6f10da9a1d160fb86a1c754988d1f4f691)
(br 82
(k 7 11 0x4ccc24a86d46a9c0aa9898e2e3d9fc45c9614e3ebfcf6207178d91345c42beca9966ff21b0397a1c4391e07f49bed033883f8937da07190ef9e8ef94c34fa2ec930fb2c68a999cc79236779fd2ac10730da938d847c5c871091f67693098c5e361f5f27fb0cb62af1721d7643c1dc3f7fa9c869f2256637fb0c4adff093da5c29c389b4475f68b81cdf671539ddd2175124f4ef02ec34b63b9fd2a91)
(k 8 11 0x3fc7f9868d12f819f6619033e6120e645a1c2991e977fa54445162e48ba1cc61298ea2287424e22e4849fe7b21240e2e2aa59d6d317fa1d2e25c4252eb9036cbd164ba1c435de9149ac41c5312c5121c52a18675075619bc7ca1d223dc8bbe495bfc8692b3ec9761848c35157fd247f85b1fe7b4b821cb6c348843c5d773b3b89147448cc448986f7048d7cfa21c9146be418c8939976242879ed2e1f45b2aa774593b55522ff888731f22e51397a2c1cd2f2931b7d9de4edee9109dbdebea3a5d26a7)))))
(br 96
(br 85
(k 8 14 0x439d68911d08bc8512ff3d4d2a109e4c5428182a24d7a9431d1130d2a8286828b29d1777a4423c328da232fb29c9a912a5ea21ceb0ba36a45124b43d4d240d226d0feed509d40caf53488b1948ea850e49423dee3fc5c23b195249a92bed228511e0da750a7488eb1fd1e4d0471e4de597a8319266d07536a443791d8b9497da1423cda18cf70aaf93bc9a7f50a943d91e1ec8f8883bd0ea106154a3c20c6e238ef4390dd6021978d23c4f60f6a715810cbc9a9ec8eef13320cc23aaa41b83e47b1fa854e0fc8f26a7b2398d16107450ef330eea72944bcde308771de6f428770f64745a8409b3320d528f5d85098c489543fe6644c921361ea933842bd486bc4f91de918918b8214137d9f35d4c4ef978ac92824c4f173dd068f10a4899cfe7d)
(br 82
(k 8 14 0x13ba184d566ae7f3fc234fe6f14e505172064b9788b92d458da1c0ac7da3c0ff3b2454e479be2e11e637f91b2267fbad9e2ec5092f23e666f07f8d91b259771725e28636a7439cc46d2f33d4e21a4355912eae4798c5392e3e47d5da1e2e14f1b103399d72f33c5da5612c2361b3b8dc5cde830a728aab87fa1c5c3e62f2b2583998ea714f170555393d4347cd6ca78b8ec3f9173e68a45cf9638ae360da97a369127686a2f4508f398adc5c958d9fdf6930ff1f8eb43cff3e8c71cd3b1dea0cbc87bfd4e4348f1bca72467f1eb3599831e461cdfe8f14539a4df67b)
(br 80
(k 8 12 0x8f1d4f61de3191e499b5ea10d4591e8d071479d5fe6907dcbcf612642cf4751263d0f949889a4d2327a46cbb96c5cea6d7a81851e4598c478a7259d4318954794e6f1d60c64d1da30c34da7b7f9cc67845c4b3d0e23d9840f72d4aa66757a87b33c18cda938984598c378753daec538f646d55fe7d0ea4fcff23c8b3788d679170718e9f47508994d1a389b5263ec25cfa45b3c298fa753da441bca78d846cfe930ea3b51a7325933081a366640dda737591d1f4850d246d541fcce630d2469497cc4d16234428ff46a2ca70c6899f4ab91397bb4f687)
(br 84
(k 7 10 0x33c6792f3b90a7b2063e68a40e6687a1c5d90d1550dcd27d4587d3e41d4fb233d90d1761194e0ea493d9f50ef50774591e1dd2a176779788f678678929f49597c0c3dbd50eeb10e0de8a7587794e8724a9ca529525298a3482434eb1f63d8869a4495668745c3e922348f03d9cd1e0fa349ed166508f318733dace66ff)
(k 8 14 0x6f1f4428757a88190a6f1f50f2f0677a845bd50f230533d485439eeff20621c43954637aa4c08591a2d0e22d26970ff43922448917488e9c426c941c5165dc5dea0e244a1c9146843a2cea0e6cf176ff45c1ec9121e1a2071d3d4e247c774683a87ef5214c68b0ee318ff3dbec31d337a899c44ff7590d1552249488a06eb0e2468c68b439bd2a11d3e4e28b07b87838a2c734abd41cd1a9149ac422d0e10e8b3a92f21e7b17640e3a870e61ccda22c4d40c3d9dcfaff44890a064d0c6770f64987b318fe2051d1ecb13991721eff10d7fa2e737dbd4978f6116cf0be2aa369318e7b7a890a1e4b7f9f4aa80f63f388c68b1fcfa2363d9cc31a2c7f86a1d2a09dc6dea6f21c135ea3b92c678873ba2c6790e3ea0c154fa18f1d0e67136a4d22a7)))))
(br 116
(br 78
(k 8 12 0x22c8ea0612547c75f28733c93222a4a4a4b86d4388733ceb3fd1609a47bfc8729c278e6a54188b0b2a549a3427683379113ecff43b141231b419163e59e10b1b14c1ba468b43878ae4489722454a5323d267f0a72ed4a5c8a52e47e3fc4b91a588ad0a2048b3ac5da94b907d17d4a10345c5d727fa168645d03294eb0b928516ff040e2eb945977432989da46871f628a87a9d253ef0622c96ff339112f47dd2452a4c834951e63)
(br 80
(k 8 12 0x43453c45170a6478da39be41ce4623e2efb04749a877d8479bc246fb5988d3ba1ce616c294aafb2925c94f1b23a4651d25a8ee5c9a1cd4a71498468a21347743becf69111d0ad261c4731ee823fc67c6c31a367b5380ec529c5271b8ba5c3d88ea227114e4b98dfebb19e438fa33c7f54d2333915474e24750a3e443ce25cc8c23ab9a1c5c30912ff1f21f6712e64628671172ab94e2e184897fe04c648cff22b4922e7fa9c7f9215eae6aa0a21ecc6ff5d86d2f51e8b)
(br 82
(k 8 13 0xf6ff246978474e32f37881cbd4e10b1b1ecfa870da5c811d26bac7f88bdc8ea7af911f8ea1a1d64d88bfd860791c52667c6cbb08898c777f9ed4e10a5b3ac7b083a89293c9643f9dc3c4fe1e30f3fd03389b4fa970fe47826cf438a34498a22764994d0f1d7d811a2d4187538b0c33e36a704bab957959294c53d8dc5c9e16c1ecaa4d0530965b1cd26269c4da24c3785b6186f15d0c9d8737d9d72f06fa18c397a146183996e761cc3a9c439d25f63ec7d9fec37594c1346d38a3c1c4869d5867d9ecee91)
(k 8 12 0x10eff12343a2c7f888bdcf93fd2246c445d645bfd1ac307b14dfe3d48710f435eacf08d92966ff45867c6c1075b2e4c62367143a2e2e1174291a7cc4446c34236523aa2eff6181ed224d1f622e9e90f8ed6c7dc8c9a85186489b4618328be4185b2908b29c5d228d49ac40fd168186190e895888b8538e95416896439c52222c4a4634581ee5ac34bac4168de127112a8fe134e2913a90325c7c8f69305b378751bcce0da9338a44fa3e48907b4750244a2d7a0f619e79388cf3fcfa1153ca2e67bd486bfd0e8b07b3fcfa46d86970ee4590618e7149a451aa7))))
(br 71
(br 141
(k 8 11 0x930959664d8fbe424b0978822d2e7b7c89287b45be706cf07b8483312e7b7c8f70369c5f2c74981c522f961d1c7a8509ed4f505f22cc8b475f72f10d18f197d88cbecf7ad8aec653d1099885ec65f67bd6c6188718e54943197dd24e20c37c9eb5f21d063d4f71eb09042acd0e61926fb4ac8c62a7a126a1bd53d0c3204cf98a7b5b38846ac48ea94a941854c34f73e4abbec2ed0e29526f54a8969eab12a64b17)
(br 146
(k 8 12 0x3b9f662a2e873fc7a8a3bc4f525efb8e8bb245f21c4877f80eaff75b0d2eb31121f27db0c874a8957a8ff2128b1863da5d8a25a3fe227a9cc5d8ce4ea1d1a22c7a9cc850ff34986970e69338ac4254ee42895224889f275b14449fcd23e442af4953e82052ac51fd763d47a8faeb0fb4263a3edf23ec2190af58b9fd22ab2a6598f917675c44f63ac84a26f90f5879d7115588fbe59e222f91562c5f27da442ed0e3e556f58b8a4cac95a5cbd911ada568b28a10e7b99aec7a94527215af90999a92fb055e46224458a22d31a4c3ca2953bd8f995cb44565a50e228fd05fea9)
(k 8 12 0x1f22f5fec51ef1917621aff122f73d47a94a6f9982ad8aff61d2418a7aa5d621f41f5d6f512e45d227a9ef195288ccb445af4989e21ed8a7d54845a131d23445af542710bba09161174725e2e2928cbe5861f27bb144595d09b1d3ebd47f9ef0db98f70a1459c44e98c8d37822d9f1f21b1778a5446830d3a9512a8d1c44b89745b15620c67d2447592b78a5d4a2ec5e9fc5e98d562ac2ec7f99e6254e3e48e1b7312b8bbc445af552831eabda561230faf93aee62268eab4582ae32a6be452922f7176f58b85599e33e8ef53de66116f96194d3c446bd61313)))
(br 136
(br 61
(br 62
(k 7 12 0x1290ea59aac3e51a3e52aa71094ce26a107c96d1612af53dc651eb359990621a4a4922ce6687a2c4945b96a1a9578aa456d239087f9ef5b25f312d97710eadacc7f8ff97cc4899ef23248a5284ab75aec285d633cff1428b2772b39a5c33c3a99f1318684a6729548134835544d42116672cd5691)
(br 134
(k 6 10 0x7b9fe8d12231e3a3d59e951550fef752898d4dea7f852d5cc7bca9c899ee22dfe2cccf535e333226245de0972452b557fc945ed77aaa5a4edde4ad2d7f9e2c3)
(br 94
(k 5 8 0x152f5494295135088928556639bc2254a54a9c3ac7944df214299a45ee25e91aa489a85ea8b)
(k 8 14 0x2c448a4a89122424a71bd4af5122245fe7c8592cdea1531f2ce4a950ff4a92ec516250853a5c31cb3430c71f0de61acca14a8f5286508c3b29131952850a458a2926288b2ed6616662a2d569528484a947a15653b0229c53a3e8b31855a2ca75da543de327aa94bb1d24a0c352d5453c951230ca73e4a1c952a262c3020a255654c947a46462b0d4116662c949b2d0957b8426474d7a87a94273294c314a54c8c548a9258caff0bb2489775884a94a763cec4b8c3538955484a9ea5952ca47e3d47aa2c7ac2411c7ea3a12c30ca59839924ebaf8f594839924eb9dbfcc63d4a10a72509558a2ca73a841cec99a12495419787325c84a4a6129e76f50599cc9724661848509cc54943234594ef912e224733094e14ea114e5d1d67345bfd0e8d))))
(br 151
(k 6 8 0x3baac8b1565491621c931176d4692524ac70f28b8ebd43ae26276cf3ae4a15392dbd2943e63032624c44c6baab61a66156794b44e8b355d564aff)
(k 8 14 0x629f44e859c965ab10637f8142f543a2e463ae762cca524aeb55c7412649458ff75a341ff4b4ecb675b0c30d2e3fd1348516254b3285d62444892a6910e48ac41f53a48b0d561d623af591a1c92bfca3947758f591aac459563fe4a8cb0efe67126166872ac31552529f52d24a3387faec93bb933426ca9d34845b3c48aac50a744c5ff2d588a514281bfc40cff45a1c93468315e309097262837587755931194b345bfd87570c34b89712e1e93b8e93ab1292a549823b254cdfeb3759763fc7a9fe6f0b131a46cf212930712248ea556219d52c3458929bd172136509d34922b12121bc8b7fb0c3fd153acde1eaef4948e206599bc4ea2cce2467d294c33bc75574319e3d64628e9348e9e2468d1262ba8d11b4dbda4449d5e121264392263ac62e28e8bbdd871b)))
(k 7 10 0x508f578892bc494a46061de9fced0384c74245860a1c08c357663197d857cf643d342cb4dbd94dabbee1323186123399868722c5894a937d8489bc9da1c528c527efb4c562938187f10e0e691589877b08718a935894d61d5e1317)))))))
(br 84
(br 62
(br 96
(k 8 13 0x1f24ce067dc6420d1a1ed2e3c4ef43c342470d9e878a5cea3dcfb4f411e49105970d94cc4978f98b8610924a9d62240d0f968889861a26686cc44bcfb3aa6b173e67af525e7b83b65e871f319819198783a8c8c64c36d0ee1ed0e464a17c9ef5d88bac1f325081cd64a99c64c2267190837cc94ea3d447e4a9abe67a4cc8d08b7aa0687d4cab888a854f2f9687babe1dd3177ca61a4342bf6186ca40f71f92be5db130a7948a5c4498a732d7a89bc0c81d7c88ccc4e5da85176446671f928ef29c99d0415d3329634de68226741889842ba6625c699cbb4b2ac298ca61aff)
(br 121
(k 8 13 0x2ae2e43a9414f453fc4ce2286bd49223c47cfcb611e43bfd6611a77071999e28752aec4349221c1ee5b1330c3d91e4396c4191e53a44ce23c678f6a739887424c309bc5e8a2710e0d68730e6eb310ecf0f143a94ff1b0cb3990e1c443b14f1598223174790f3322686bc54a2cca73c478c6c43ccc438871d5e25b1ccf70f21a98895262917c877234955984688b3120a86acdfe08d245867b8980ff7788c344788238cc54af70e2658759f8ff22e89cfc2272d238ba4ed1386c6c7f8adc5c95a6b139f820cea7119e618dd14b632c359d48d1139f9ecb306b269421e2752dc6d220ba6b32cf70ba21cd621c8bb0cb71b3f835d840d635b09190e63d954e25710944e4a186cb98bc61e97)
(br 101
(k 8 12 0x1e210fabbc67a92c242830944e070d03dc42a5869133ac819d7619289db0c6190f4fbac3d97aa57a85eca475a12a110d948ea9198c44849d6226f1212a19e8a58696353c87bac8790f47e67132db090e210b0f78b0e63050f7888b2a7cc38d83acc52529e92af43dcae495e33d89844c2bbad2ecf09da5dd625d229f1254f62682b0e3ef9085988aba6f3113f25849314e50f4cc61c35de23e9713798a4aeb1871b7c90f2129113387a1b31092d1eba86c45eb231118684be0a7c9c66221a44662f72624c4868fbe5862ae99cc44bc4488bdc4c525819eef9899332ac156629f099a76630327af98490f123310e29888f27cbd88a9488a36878914fa5cb0a2225b0346c8684be5eb17)
(br 71
(k 8 12 0x913c4bd046be6264a443a527d9f323848abccdff1f10f7fcb412e4521e814c6467fa2ef51d6424f93ad9e25eeb2ccbb4392f22675b3c7a97b233dc6c7a8020f53ac69929342c84fc6c97268493145313033cbc79b09414963214b0d2ca54420f53c93397c4c3d50db9a0c09f7f9f25d1f27aa36c28cc94c24bc899d65724a46ceb116269f0ae228ba309ed2210e3083da96a2f54c43d84d2ec949298d494c23dd0924aff62db4495317fcb41ee523e47b62af4e311)
(k 8 15 0xffabce43feae233579cbac3d4ff75ccc2f64699bdc978eb4cdfe4cdee3acf7259471f27acbe37611133fdd69993748d2d1292aed3337be3426729314423d43a8fc98cb4bd388be9d47aa349712ea5309641d67ba0cc56181d4c5b69c418722832763ddfe95a0838a5e75544c52ca5eabb1b12ab32363dd065995c659985d9d73343e4b1f13b44dee2372f125aec7cb62eef54c61e4949298430aa2949c5d7351fe26648b16da071285d64961f5124a6126329aec24598b3929ea2cc2ad2331b28b32948cd949a4c4489ff252624264a3ad0f48d752d9487893f351febd0bd9887fd952b2d628212853a08b619a4296661f67322e1e4881e4832bbddd69f27a628f11ee91949ec7aa3222c529172b116bd3889f1ec3d95d4233d3178a1e3685)))))
(br 122
(br 70
(k 8 15 0x592921fcb2610a12c24179c243fd464a46194f31798a8a77292a286c648b96f14e65cee1b31ba88b9f3191e61c8eb3111b528410c2a52cde61662ce5af39dca6c2492123ed22408b22c51512240ca448cc4ca3bc8ac6479c254285087479962f428df7914891923f614091f1668510e8f5892911f53653611964091f3eec29109247ac458a2b312089121e3cd224a503715440732923e9b313290f23d2b252669a82b6b1a6a1b1b43c7592559ccec203f9ad0ac329d25a491b4cd758c9152950921ac32120f67f6188417cfe6111584843ac27f3acc2790eb3d86147ac4b21fc8aa92731a4a4a443cc91a49841ce528a94930e441cceb3d91eb1328539d498c54544c20f7378add542151afccd2508c9ed66479422937dc48746594647dbc92a121ed8653ced2b11)
(br 94
(k 7 11 0x11f1fc8323e89906871232529c2adee97843d5c1ce66f72190f07987d1d2f9a83aa1e3e8b04fc5d220e29f25e919ed16cb02b8a717418fb14a1568321a3f174883e4d2ab27c1222fc465e7b45a8c1f6a348bcc46e3e87a8e43cf746c8d879559162e0ce4508c914e23e64a4d7d8791f2691f239995168f)
(k 8 14 0x12926a586361f73f46e5317040ce546ff11765982f902fc5c62a5e0ff609c5628b13ec3429614e4949f226634b0479a5d627110ea13a81f2c14594e8730d2a30c3c92f2c8791652b17529293147c8c3252c20d6717ca523063212938982a51d494a328522894d84c1314c317097255e61ad96c329c9b2d1e62454628c8ba128f2684589f489034d328618a27b194792221dcab21c69a69343295623cc1438b1444d22d4a859222184f22d18623d2211147984d24d52865a8b313c44c5e76114a21cf61e2a3a6924266a179ce44889728e2e1ed1625c7b53c44eb0d)))
(br 80
(k 8 14 0x12c8792e5b2ac76a667b1828b07c9851621a752354e3e47cb2c96bcc22c8b118ba44235e6234f64f8428f388a350d488fb214157269fc918da1e43d574ee66f318a43d1e429034c51b1143c24869f222e721331869a9cc3498c25e6608469844ea2e220b64bc3c8aa1ac10973094e1ec43e936b44d17114387b21e9708d86b0452d03a29493161e11ac12cc7b99c444b8a725885234ae3b4f6a339886cc4f921a4366284bcc22d7a1ed1a29cb31ee1b1148bfc829198887ca0aa308fd26a28ac4465a744ce223e6328d459154147721df610a9d23612305daeb)
(br 74
(br 132
(k 6 11 0x7f9c40ba7b235fe10e4f54d235ff1f47c942468ba150e20a8745d871b051bfd3713729986690ee3c50e859dbcc4e8f945e7a05da0a44f186b2cb091a4e98b11)
(k 8 14 0x11f4f4519e30d04d1fd46fb11b47df220b494947ccf41a6229d235161dc21636877d83da8cb176bac3e523ab825cf639a1c86a468e4b53d17651c3487156918b8ab05d3da443ac929ee2247d0d60a1d160c11ed0f0d539250a779a1ddb13026a8d0f3b85d28cc11b84e5e6b1047e8f25156da414a8a8325349c5da3044ec453d145608911546988c3496a0643561888c109734a3d620e269223450ba918f90b254585728a751ec3061a7da1c869f61f67379a454eff0c54b4ba468f746e1a0973bac44ec25ceb1f2d8d2910ee25ce6294ff110928c5888912c65a5d234edc28691de6e7b18a4942ccb658cb4ba25dda717989111948c6c524d248919968eb4ec450a444276228c9641fdee222f74188cbdc96be488c152f1f04fd0f4bbcc89bdd220f7134a49d88c3596c3))
(br 98
(k 8 12 0x22d2308abdd87171f275891c7e120854390934aeceb16242a130f7f83e63f0925e42bae368f0734187747c85439090f77f9cc308ed45e2684a1d1e3fcbd0929dc87598849351e24a753dc3522f313b4f84264a3d9c41f2849c51e4250a697f884883310ea3d9c5d645c799d67faf41dd3e3dc3522a322e45a660e23a8f6bd24698c35220f61a51e617f88321a911227b1ee4f8b1968194a3314ea15860d28723cbea161311)
(k 8 14 0xd23b88ba128f658419134251ecb22ea33049a30d3d1439d9365a14a48b2c519348b8f345e263e4f361cb451bb4ea3ed093b52d4293d27a4520622cec98bec27aa322e2e53845c5ced47c4d7a09a45a1c2689ca2ca3769a49e83cd3d4b46a1896c51934ba9103aa452d26861ce5192728c8789630fca9a5da8507cc7c7ccc522123110ee9ba8dd625f152c245662411a42165228df218622917faf64a7110614d1e1ec61424873c8690f25d14acb10e52888911bdc4cd28f4e89712e296227b0971e28b61b2ca33a852924459463f93b24cc40c33bbcc92b11134387b1fd8652c451a0ea8b13a1848b4689f2068d849cc5993a65888a34f6c30ab2ccce2ac8ab0d960aeff518ff4253117cb346a44cb0d))))))
(br 140
(br 72
(br 66
(br 139
(k 7 13 0x6b46839a35d22bb292563a5961864f0ae6d35d443ee1f3d38874c7512a50873590343c8f27ce6a127e3ed5d55ca1cfc8491a73bb92bb19032069327e76a304513b65a5c849f63ed2632cdf3f0d624d9623a712e5f73151839bec438decb0de6b5083062661886f70daa3558c41ddd213b9e934bd388c34486b5093b30d1d2044ed123eaf5567f)
(k 8 13 0x35a1c3da8c65a7c1ac752aaac439423dd567f0f73d6224f60b1b0eb5583da7e36445666103da7e3627c7b599f423b0f15187c45ea44d1d81c942e66211b7d7a93b13e7ba3f29918a527a146bd5ccc47b89ed5e5eeb82887ba4a3c944ec87b3a8e51c3fa1e1f2f8ebec41438a4afb0eb46dee1c60a970fa2ea55662227dbac4c5e70f19679a22f75583b8aa3ecf3469341363a8903a60a79cf47da0b1d268f73cd1a7152b0c9b8b327b5b10f9ecc68e5764627b1b82903584a8c963b09))
(br 129
(k 8 12 0x84a3ecf14e4761e9b87c9be2f2526e8b9534de964dc2764b89c5cdf1122212e53c745194a53ca511678f91ef1d13789c45564cd4328725444a18878fa6249498d86b22adee24b3f4de264b23e9f86d9b83d66361444e247d1b838bb2c4144757d564967613b5d4ec14d2d3e83e65a6f47d1af58bba429cef43897116a1294949f24fe3aa7679110faf921e7b88f1d5595d226389f246cb492894aac9da8c31a1c762ec1)
(br 75
(k 7 11 0x3cd1d4347596711087bd56651c943a4468b6f3598889fc3a9ee4460a4f455799c420e3e4f888cdc41c7ceee952b0c0a52dc4d9e3bd0f0a165c4c3e48d898f99dc6d26252f73a48dbcd86a7095b2cef8ea0a52d1b098cee36ef13d9d9ea65cdc9e89e9b68f0f79c247b99e43d3b2d90943d3b3588f9ea84cfc849e70f3dd9604fb2c8a11a9329a8c21ca622a842d86d23596a71893b0732d8d6a129cff17)
(br 138
(k 7 12 0x21e666188f98933948c3505ee2373b8f8505ea61c349294e61c3e5ef326e8f91fa091b236c728289cdc61c7e7646ca723660d052597be489a1267889be45ea6692a82f597855cff332ae74bacc78f892986f94266e1d6fb30def230952e93d27697a8c1b67a3ed7a1d45d2f73af3388528db3d0eb3fa75d305)
(br 57
(br 165
(k 7 9 0x29c539744450ecb0ae4365ec108da9de62b0f53dd1e748425e7470df3751b14598e952843926cb1e6e90ea43b05421274719cc751a34529264f89313e7dca45a5e8cb3050e29cf94259e20c9321ca706395c774990ea11f653a8de671)
(k 8 13 0x10f3dc7f10e4993e711f28e93f7911b8688dd1623411ee4ec938289ba5f1b888f73ce1ec3074c8dee14f3f97898bce1efb0f31e7639695f20d1d0cb798afcc4c3a1d1474c844468f2d7b81bd472f1f623aa39dba43e4de24deecb9f8adb2d1111e5196d65d8443926c70a128e621b4c352bce1f1711bc18f93d8ee20af7223132230f1f31b4983e4a720a878dcdc8dbbe7643c3ae1e4ce3711226f94143b89353bee5e28c8991382a131b43d9e0f74ce2224c5b774244442dbb89f63a13a591860863bd513978f746df2a716b23dea89a12a12264ddeaa325e4ee667d93d84a95e76f117969d61f6c7246eb9f8255e674a22a512a47a8479986a71425385cbcd46758c47dace665653158c98cf484bbc61a9d470bd82cde36097bee525e99f1d1517ac5c3e98f1119e5253352bce1f5d))
(br 48
(k 7 11 0x3d525212cb3a48da4a1d6e97dbe41c51350899a85d3051662863614af5424fe44dee3d4388f6930d6a163bcc63852a350d7a8508faa74ce2624a9d75c44759ee43cf7c18f53dcf98d8f91f6eb14ef57484f54a509c51e2cc438cf33c3c539664cd4ac7059d158689bdde74b0ba2cdd20799fe668d91187b0e8a43c62c343a9f5ea48d251427abcccb848509c52532c82ba44ce0a7ac45d75d)
(k 8 12 0x43cef4713ec70f387c5c29cc7a991f798e93ce2e2ac7c966f327f171b95312587a374726ef30e95190f79c5cbf63088c148b99a363ce1ec309f0facf19e77ab98e33d239bbac1c47dc948fa1e7dba63a23ef53de462671f43c91986f788861c445e913679c43a99e8d7c83ceae63c3c63c7c55ac631e763ccf9899874708eb3dea7c8f979cdc5618f1f4fc948619d4ab298ab46d8230d964c51348d3379bdebe48c41956cb0b363bcddf4b)))))))
(br 96
(br 82
(k 8 14 0x3dd110ab7b9df0d0715188775c0c8e87f37855bdc91a36ef868978789ba1c4bb3cab819f40ef43c3479bdcde3cceb11ef53090f4fc439840879dbce1a3ccf7889be3640c4f4da46984419de3dd3f899f66b330c71e6f71ef0328a44d8e73498731fc86a1e476066d4387bcad1343d032268792c9e89e9cc6c44e8a44d8e44c79b1c96515338d9cc3e4ef9792f21af5799fd2a10fac8aaf328a87b3d2ea70751d639c8cf611aa329de62928f558731ee518e77714f3b49bec7c83ed548544c968ef86cec7c8accee5a75bc94515698d7443d2f7aa064edf32d13f7c93381c76a204f249f50d25b1323e7da071d9490d3ec8fc7455def134ee7b17)
(k 8 13 0x8ba1f0307c95781c5d42474950eaa1539033dc445e67c92d1b1ee2072d2ed5479a06891ee8197645888a3d0aab1f2819ee21ef327af9bc8f740e2e99a84fb131663988b1d4da05a6110e29c82998411c65a753e83f934755e445cfa4bd178ebec0e6ca8ac344588bc75f68688ecec45de67f1c4e6a307a8a8ea4750d43820a5a753ea8450421e878ed44721762a0fe7d4b4eab34a88aa548e90e3ea84508933eaad0af5077c0e76116cf07da090399a1d424e47333d461f68f1ee43a143bd133ea8556eb))
(br 81
(br 82
(k 7 12 0xf38d8fe20a7ba075110540d7244ce62e07f5cce5f68481966f469647dce483310a289a761349d08259a09770aa46c4c4693940d062ad3599cee2f1123a40c920dc47c4e6640c7ca065309a449544993e206932992906e4d37a1412a529e8f923f032985d8dd132f45da34de4927a2630329ce62e5045b51a505455e881a2f298eec44c5418ea7b397d879a34545e73d19e8183dd45419cc761271)
(br 92
(k 8 12 0x7b4550242af43dc98c0c92be62f2d0824a81125daa8891acc422b3bc0a1245e731f08925676fb40bb422cda13e8b4e84ec851208b3daf44486b226722e879a25aa6d4088bbdc1b4de3da841bc9a3b8d6814291c11737112a724e5e43c87cdc9cbdd5640c8511242d8d3b0bb7c9bc7c92e938b9fc4f4f90e67b49822a39a4caa7b4088911609a514f8a1115e68136889284348f4493a8454def304f62f315e91d449094ba4d0a71)
(k 8 14 0x16b98a969379c3c468fb9f867cf66e8bceccb0952349d8bc0c4b90945c9c91d0da67c5e0777258134bb29826b1d1737a343891788a541d4e21d52aa19d88144484a86260928491729c418893125c7d9b479a15092528d924e28d06f3ece2952f86d0b38884d20d021ee2065dd462e22af3849149d99e5338a342c84d0f6679fc8d4088bbec8f38a54978a743c37cdde68ba84e6f52725d9152393b0957693545d5cee0ee8b4966e22a8b23e4f21303212768ed8fa5c92a124bcdd9e3ec3b63f61485110f77da12415da710ee9d0da4a51f4b9ee8d4f90f4bc3ec7dd9e5e773dc4a54145a1292cdd56eb)))
(br 78
(br 71
(k 7 10 0x44c24a899f53e32c3e6af174388b9bc92a2e79a12876283787dbad0930a1d1abb27288818d067d196890c31fde645def11288899f482899bac61c4e228930a9475832e5e87bac4a997092128bc4d0ea1)
(br 66
(k 7 14 0xeb30c226622249534824c8a619247d905a4a66695cc843ac31a54d23acfa2ae1212ea1a5e37889d5d3b0bb3189e6f79899cf44faee367d1d6619030ba82ce54a899887593952a2434a5424a724aa0a7d889447690316cc743f0630c6244c62c2434a6aab12643a3612e6379ae6422944ccfa52c4c2951226689494faeb889842add6628c518c75aad2a8111622675aacfa5c884c54971118e90946bad0ea1)
(k 8 14 0xc71a45caf45cc7c6184e61a8952c44494fa0699ca861221c2ecf74cce64198d72157116199c1748784883098a04ba88a9d862671152821c8220b39494d3210998fe751b67251103318871dc8e0c68ba187ba0e3e615c83ad02484511d6812598c619727f4a82ca3e1d76d35c45250c388a4a67061a06a23097440e620878bc0cf7318d512081bad0e21ec249034c251d4391d1a57339040d16eb43c4542cb097bee668788724a239969f0458ec4399e6e65a8430a064dd0f3dca63eca110f30c450333aadd61249ccc54ae920643d2e9883b662892064c62a7ca8482a0640d0f31836be48e7d89887bcd1121e45aad8648c7f23e48cc6144fe7d8483ec4444a225127e40d11449854ad5)))
(br 75
(br 82
(k 8 17 0x11729e7aa1444214e24988d27e2a9c54e3546388581a1e1e66d31d0f5646acfcfa354f322c5c1f4a21b5423dc65cfc4749a5538a9c154a243c5538b0f0640c1b4e250ba41b45538942f3186428760e234934ab113fd444ecbb11f3f1518194e2e2845093f389b4254a25091d389554e07f514a3310a3110aa7161ce41f33b6aa221750d0b27d0fa3e682889043ce3e22af387d258610f49b2cd51962bb491b4f6f353846b2c4edaa7988d659049d8216a29e9c48d659e66d8b98486a7a151269ab1d0ef659e73d1518e9519ea148e954e20eb8ea1a9eb2c3dbcd422471b3543ce7a869b4c309)
(br 80
(k 8 12 0x1ab1704e4e2539f5ea24d72f30ef4dde62227d7a884bbc3dcdd172726a90a235ccec27d173cc95215720f92d9761b50f10b593dbcca2c44fb1305b1ede60da4ecfaf310f3eb55723cc1ede6a722c47c5dea13ba08879b52643cf6f30f345cdacb849cc76a121d24a8ea691f59e0aa8b3a495071749f43ea153eeb11d3acaa2147d1ecf918b1d505160d6f319703103299e70f8b84750acb03d9f4aef3848eb089c3caef3355da87)
(k 8 12 0x3146244d098da5421ce21b4eb659aa8d084d7d4530e62206829c63e4151247d2a2367d255212070f1177c847f0717819b5aab924a4291e4244488321085a8863110e92148f7a8c37588584984618f31f525849c51a1860fe8547d03849c41a50a23dd60a28584c845464a4588510b3911d388d23161c452ab3043cf6933e8936a8c31027a8d5455870d0d544488c6cf67d4a8932121ed11899f48ba924c5158787b3fb0d1aa7)))
(br 69
(k 8 16 0x6192384c84212876a9c410a878e83f945ea75c448d90e8988997a67222771ea89a4c19682bacf5aa842996eb3e46e45465bb6268797882bac3197a3d0e689a4c2162211aeb658f5475d28791886bd43e8f6468eeeb08ea548d65838bd5d287678439aab93d5090a2a42f948d966ac4e2ea10711f51a036984e277bd465c247a911266d53e831df28a9850f130e97b8fa32d1a1f48942bad420cb31a848da2243c4c3a542f55e88b8611ad02449b4212ed658cb4489340cfad55ca7c8b8612541f27d5c8819f626a16a8bd285d20faa11239284f2ecaa951ea89828a558675a1622ab19e5c8fb08bc0d1a5c97cf92068db3d0e097a2e8d10ea17491721d96f52e509bb8b94241f3177aba48488d255eacbb193916d454cc46df284b541432f3e4469433143b2e26a7)
(br 99
(k 8 13 0x11b1eaf30eb37c443d4fe1cd0e1728b86d84a4c873884cccf3712643846a1dd671748379fc7d8a259a1d0a12a899d6849cc0c271234e68747a840fa36a84284e68d7488d087469844387d11a878d9b43692a4bc3090c6d469cd1e44c1cd42eb1175dbd50a9f131236f90e7090732852617d1a4bd2af501ece6bd4483e9ed26b97988d74a9c97a463f923429392ca96a52492da6115d3e87d9e885468a1abf170db094cce3511098984be767f0c22a9cc39a7689a126d3892f2268d42a849c91e1cc968879e9b4e22a29cc5c4dcff3342cc5e60a73da34538ba26b33276a73d83ae6b3345d1e730ba0f5434c33327697a9cf6479fc979ee3d55d3092d4ad3b8ba1622a5)
(br 82
(k 8 11 0x1170dc509298892474a22eb2229a90d4f53921a9e92637330e21c4f61ec7a050a9de69523438a1c927f09c9066232ce950826c753d11340d4e354f38bd441f687749e739389b43d9aa3893344ceb26a1a1d711354fa0aa3f112cb1122a86d3f9ec368fa71438cb09a7a887799c43ad9629cf7111e689a12d546984758733ad420fa8ece662848d53cd351e67f10e40e7610f8389d5e2e1d71107d4388736875aacee7f0ee43acc2b91143c6e6685)
(k 8 14 0x1ea7b0144da69246853e91d97881c266e8710e2223188990ef32a99c44462854aaac1f6260e2d51aa891033b9f57248d21102388f4551133e8631c50e49196eb0eb908cb389b4889cc8aaae0fa39b09333ad029088d9f622854a83e50e4910e6d22265bad1a9f0fa7983ec4d093d52a0c27b1f21eb57368fe8746a9c1ed238893148de61379dbcc79996738488d06e8ea2e1e69523a859da267d06d4f9e6266f38b9cdea1b479a543fa15724dcf70ee246fb7ba6ee92667bc45d6a1)))))))))
(br 98
(br 81
(br 72
(k 8 13 0x6f10346a7a2068d92c2499921435f67484f8f6770ce3b8772135d3987742d1c469151d70337cdc46828a7ca69792bfc45893147a4bfd3b7d93b277431264259f5f8d850df7474de5e1ff0920627c6f7712f7d91f7fd1c7fcde4b1d1fe207251133dcccde3dc9799ef50f7134592919e9d1ff1d84c4426e7b138d21b9092127f8f66706e777d8ff1fe89d1c88a273722a89bdcdef319e3ed12212cf0bd435ea89cc5e20933694c35a567d9bd0a4ec84a349d2528493b1eae946e626d092d552d9d9168db3c8981822e0c8f1ac8b11d7da5612af724b3f9d9bc1b4e2ad84fd6e12237038ea4c7baee7f8ff678650fb9f9c4792f93f4a50d424ff36a362a0f18188d88ced2b12624ec624c9f9dc6d2f17)
(k 8 13 0x8883c9ac3ccc427c3d1262e931f684a14e28d13a0c47744884cecbd0fb3a8de31908378ea851fe4e913312889bb3c5e8ee0ae37cc50aff3881f71d379c43b4a3210f610a3b9bc7b90a547fa423b43b4ef21558853da241d55619f1d4bcdea12abac4dc7c88b42662711f259c451a07a45d9e3d9c4478f945c4d42092c0c84d1cce4266ecf1311099ca863aab7588d23d5f1f6768f444d1a4aa6e54c88a7cce475ee11236cc62ebb03bc44a14a8359ee3394c8b9ee6f46898bb5130324a848495092b9ef313886f42622857f9a47d903678fb7a842d1c9d82d21443cae33cbc3bbce8eed22281a82a39035ecce4cdee6f02f6530fa3bedfe2224461e07b79a84ce3bd1c0cf188da7146a5c1ff034689d1b90311a6737cde1273))
(br 121
(k 7 10 0x19d0f3dc3dc369cd8621af729884c3d26b10d63dcf64387349a844dc3d90eff096a05117fa12ab4a90911ef50fe7350aec4458621c77109429fc8a99e1e11588b0c7d7b898c3d1310e3984aa1c938d88587c25424447d0de8f2228a88bc46122f71789a1d769d)
(br 116
(k 7 11 0x7fb0c8e986910ff308ff618c345a3487a0645c6d45829bfca2a5246e22c30b61eacf87a068b1fe36845a36878785348c5d2eb1041a3d16ab0892c6363d836bfd763e4368b111a6323e1ef530d160fb8e9346d1037f98648cff7dacd229f2365048bc85f64887da1c87a06ab7586b3ec2631f8e83ea7c99a1e22bb20624a8ea04d210267214fa2ec8543aadfe9d)
(br 136
(br 61
(k 7 11 0x1e227d097ac6c3fc89bc66661bdc899ea094c4d3e671e2779664f884d551350a1e360ab89ccc18c8aaad2ac37ba2c0c73b619424242d922c328636972121f4894f9330fa955589784915e6e7b9cd42bb)
(k 8 14 0x23a8712d61a3a848c323b0959a543e90e2263eb0d0907d7ba071d4aaac4489242642424f587a7c19ef543a8424644aad2a03ebfd1224ccc7fa13214f8ff50aec47427a4d621dd421cc338e63b4fa443e88710e4f9f41f5ff2517d468878ec248788d18dee1fdea7fb0d6612d2da1ec309587a1c1dcb09363a06b2694d1a915881ff098ea1d429702adee7d8981fe4644bdd860a250cc5033c612284225ee1dc8787aac4ba2a55c9f98aedfe9d09d5161e25e2684847d1743aec3e88baed0e45d871b7c825d622f48d08da7dfd42710975895683099c5d764592f137a88a93a4bc3ca3869131969f6ae224b399aedfe176ff1fe731174f93a113134c5567d1fe2f5174fa45ee8f))
(k 7 12 0x11787a12f102c6471f8488b25e268bbe47593a2563abacb14b92122b571175593f2d033a1d3e21d3b1f5dbfc12eb18490f2ce971f67ad1c14fbcbbe767acdc1674d4ed86f78e843a9af5454988fb8ec26460956190e30c84a1d2e107033dc81a5d22b104ba2d0ea18b92322ef114909f8bc24e211784ac50689bd491a2ef711f10f476789f22c971429d898a18a8878bbe51f1b)))))
(br 119
(br 96
(br 82
(k 7 10 0x1e22468bc3e62f508745d1a7a92a07f969346104994cc446e6a98bd4fb110a14391b4a53337843943311fe88cb4596232f4a54e25b111767f8f7177339dd045da7b314a62e25e919172f3239d9ff410c31112f3111a7f863c8d033fc96c4ef22227998ca4fb0d)
(k 8 13 0x5092aa7143395045065b0f25a25e621421f52f4186c8c29a9ed04b19882ae7a2ed634186c5c4a923869311ef234bcb294f97c6d0d3ec442ae1e2ac104faa188bac2443d503439228b86886a1c914b85d8ea4bcf33d876a5b311113dc35127d08b1ba1e871624392f399169153825b310b279c34fa890874292f81a4556266266a29f5da9cc340faed86c844b90e2ad162aa2261a969f54e1f4f78bc45431304391b0d4581ba1d6655881aac870bb45e421127d0c28d889032ca9694989aae8bcce1a8b508631ea869ec1ed2a1023da542d90d50a24fabb097a1c36a667d156918682ba929188c0d4e113ab9139696c3ec84899223b4a129e434b113ab86b48c0d2eff))
(br 106
(k 8 14 0x8bc350544486c6c1fd5649c3c539074b1230779f96e1e44486d2dee1dc43dbcfe61013e7d98c161e4f491c4c9492987c744f47d98c141f663117ba142763b905499b54e2254214244c354a7311210d999bd4b0328e618a17f83b48e3eae450a534d4485ca7c3b926a714b868891edeeab076c4e8e7f8672143ea443e90aff44a8662126b10ee1edeeab172899fea19184352a50986143337fa1d668b0f729c88a966248d2a22d422232523a01a946da4e4913ebde221f60b3144a74989234a5318692108b9190f4e5218bc157223614c8da1c9f81cec2961a82c8c658cb87a37178e895c444ae228ec0dfe97)
(br 121
(br 75
(k 8 14 0x294571131cce2930ce3fd132989ba2eff31aec4886d58909529491b54204894c7f7a934274b2599a4772e8ed21e7fc5c2e895cfeca9cc250a0e6570b31b6968da1cce6b1721a4768fa570ae8519d4224d660713685d42c244961e21b21089b4cc62695bb487a37175896c21e95c254252b2c44ca61ad0d2365384887768ff0613ec244245c8fb139fa1eed5089fca52b073af90f1b5291343c55e260a75f9dc6d4e7b)
(k 8 14 0x284a722ea58b314e6716630ca21ed4ab79fcc210eab2cc6714221d567f4283b90ea529ce70f0539fc5399eba14e2347b52859a1ca7b79fc67308509fc5099d0a45ca10ae97a9ce71b2122973148452e638b121a59b53387911214538d64199e369d046a950e419660e68720c4392ab3338849b40dab11a526a58f45993c5094e4254a61084a564b1ad4a1ea7d29d427338890c141ac5b439270f4450a42421276ced26b107d9d887ae495224e6a70879cd4e2bf5d1ce12a53db1c3d4ff4a94a2144a84494b13429dc2ae77899ed56266308f54a9ec444f6444710e2771ed1aa50ce14b0d3b88da9490bfe22895391145c4ac24425118d88dc45098ba94febb))
(br 101
(br 78
(k 7 12 0x49957318e88bcc6220ab61c75e30f097bae2224af143e3b0310e25491a43555c842c848ea86922567a22e9090b5521e28cf4aaa84891579ca229a828a248ebc50a7d98c1425d4210d226187d4454b0d09f087a7cfb25286222ce8725c8791128657378e84bc3c29526678bb4fc6c61cce2f09)
(k 8 14 0x1acda41482dd48483c9ac93989c481ce4fa9711784a062124150924e6271213393ea2c2233b8d8b925c898baec43c9bc0ccebd23a23a889bc43ce71727b097a92a13c21d2a734461a0df172364ce2e9f5d882a1f3144438886986234104f50d439271d8d92b67c24276369230927b0d8d9ee1232f9ac1f406e365fa78349c4e69387c5d2ea507f43a1e40d1145deeab1098b8fe20a88d5496a3b310c3413b4186363b5319591d46e770911d82a124c4e242c5d2e40ced0309f4ed82a06b904bd0f11818999b44c50a7d82bac438613b62f094590d48c1133181a1a84c748b9d622e3a84c4522a1))
(br 136
(k 8 12 0xfa2347d084a7cfa2baf91722eff11b092b84384ea1d1332c7692a10cab6aba294ff8b8911ee9d61839bacaea1d1713b09508b312da7a844889f5eca45294227caeca522892ba50abe4e50f8e9069d3ecc45292a11b43d628b8e861544a8c74fa22f1b1168bc3c2ee2e41c251af51fe06375aed3e22467a463d4ff4bd0d5509181cc56228640e628933c97986154c321c57a3bad564b4eb2ae97a6f03143a3c3d2359c942c52a4254a256735384a9f47a88d98c244a8954fc944a95731c7f5285b11a52924faa75d867a7cab11bae9e26f15d3c61f251ee2561ec30a14690f3ec2522073508ea4952d1fe929870d4a8f43c4b3166f52468dc352a5d0b329d2a1ea86dcc89509f46390e17695588631d687a1d4253a35160a62561221d16b11313fe12a50faa10e68d99e7fa9d2e7b)
(k 6 9 0x1f6af090f74960657caf95f4fcde129799f1d0664f8f516229e2b52cc52655c4fd3c871ea1cd423309f2f8b17aa4c1fcbb2ae97bccee1317048c5deb23))))))
(br 70
(br 154
(br 122
(k 8 11 0x3cc6725e8f0f33891e447027304454af338839a951f4b088984499c54a4f8b350a1432d3e0f61c5d26344d4211774c0d4e8b09f3891727ca1429960e2a7322a1798a7928a513479a844ccf74fbac45f227f88aec658591c43ace288ca48d96d5262261528a898487a3f11598bb116e91d36d5384988523e2ec723688bad629722220717446a20973890351268a11c4b48399046212e1bce6413cc44ea14a1044d3cc44758852788b94d035289691453399c47587b3ace241a0652a3)
(k 8 13 0x60b1df281c747d86d0e8c726a9431e2222e7ba07111daf98984ea0685446135514a539da618a53b4c30e87dc84f90c345e3681c46aa29d1d3acc33289dbcc79c4487a06328f940e2657e128706260909aaa954254509196791da424aad514e508879135d57c44c752e40ceb5dc4444d4252b04fb311f608ba8cf3111827dc543ec8ac5d473b13b45dee7dc754a3e4fb44488c0dd61375251d4b814a7f26a5e2af73ed86e9098c3df643e06242f921f0313e539c443cf940d4e7d899131576791f43c9712f88d5d3f0311d87bedd6274fb61847a7c98a9c428a32c4799f7719d879c3e22819c61325))
(br 161
(br 122
(k 8 13 0x39a2a7123c389113086765a2c9123645d963ae22bb0eb429763a549059888c3749e65f075a36e926c952e13e8f0f27b4aacc2ece64583d87b26a450f10374a22eb4b90f0e632a44268e6c749ac4127174287311b8ba147b8887b3ede611130d04878fe445d6c306b8d8691b5971722286c252e1c445d3ecb22e658f7110fe4bbcd7617ccb0d6214ee4d0e9398848f37d9cd260d7174b9c522a52224f87498d161e6930611f4e6c711ebb069749768b3884b576f3116248ab114aa849ba222131f24e7640d2531e5e4350343d9e2061bc8b9b99c9d87545bdc977f832d3798a3a92a224751125c9b51222496f2750499c4be25c368f832cbf0353ea72911da8a2225e6b4453106b5453138a225f0de97ab691a988ececbb8fc562ea3)
(br 132
(k 7 10 0x3e4f31fe4dc9be0ebf110399227129de65b4769cc6929cca1aaed165a8d74fb3120640c0a47d638baf314690b552a07b248baf33554f0d08240e6203939ac48108f1a62290873589052a09198acc98a9cfa18eb11fea7252a30f3888f3a6ccc3e6bb75151a6c74e325)
(br 127
(k 7 14 0x599dc1ed22f714e67075a44ee1d6f721a92a751e10343dd29d4f9cc5993a05f8886b38ba53e18c319c458a554243d532454e8b117153358f7572b88a90d08ad24d73b81a668b9bc13a2dee12f48c54730d64ddd65544b45c0cce53a8c474a39283894c28e77171d63cd667d3583bb0c18586a521ea728cf60cf3c8c70f0b374bad1697)
(k 8 14 0x11512e2c4974566f1712e28d4e1f5258bc0c8789db1d0f40e2efb22e1be2227e81a7d4514229d3a22e7944c448b9f715b68fa129378facb1f6819e6a78689bc5c539418bc0c40e2efb8e823b178d9493a62af9074d7e2214ee94c62a2526d57e1af70fa26f318b94f0311d818c726291a52f78abee76a513e8da3e2aae94962a22a4c5414ce229f7b828f1d4fc3df61413e5291deae4bb3e06eb12e14ecb1ee1e4c4748a590b319994521f31a4c44122a529dd24ac5425de632e2e22d492973388c35ee294a7275f6c3))))
(br 175
(br 132
(k 7 11 0x4a51d2064a5eb1708745d422ff177aa3c9889f137a6c5dea8514a29c4edfe8ba8e1ad528222a8bccca2c8dea23659657410b191d161a4ec529f426eb1a6bd417737248a32ecc73887f42a8662f315d456569b899a771f1233d9335d88fd3637377a8f53fcae89db6dac7aadb3798c447c92e4e823d2ef507d9ed8e4592e9518e4a92e715887f9267abcd115388f9029513b8fbd42463e3fdf6479c54725)
(br 136
(k 8 15 0x29c4b66e8f8a7a4a841ef1faeba4819ef0d11b45450a162e1125b4cb74a6e6f050c6eaa86a9c869127d7b8a314e3e9e48bac49d7ccc49ba3e07d98a1b3b2466317a917b92f81c748d9f24cd2f0add14a1aac5e0622e53cc49994f0d10d26731249f445d4922f315087d0f6a186a45ef1318e5554d4563e4cc4ce629f7b91381bac27d23177177b8972ec4bd8e4fa9c26f4d42852d35764dd294bc5e364bc31c9f5e636a70bb8fc949894d8dc5e2a3ac7b14a599d6659153da44659153da8c5ee3e44e2ebb99bd429c928fb315d8b33041f9ed161162ecf6f709ba2ebb22c9e1edef330f620c875d89d45d5c921ee4b15312ca68b0757b9ed2209622a571707b2b87b7b9bca714e8b51899ba425dd32b1414cedaadcc5d6ff)
(br 152
(k 8 13 0xf70892c65a52c51a1666e912f250a6bd54529d258d8f59f82753e91089b68fa2c551aaa944b8b15dbd5f20f35dbdc458f355d77337fc5c224a151a3a999ee2ec65a8a9fc5c9fbb49fc95f313079a3b1f23a30e7ea7c5df6061cee371d2ae8dc5c5554a61bcdee0a322d42c10f5c489720cc13b6aef30a799c95ff151ee3dcc73b9421ee8b31ca30d53cdee4fa59331fe31eea3fcf7ae8c7c0cec6a9469f18e7bdbce646c188f2591227d3d52e182891122ca4c29eeaf50916a821ddb1360a862b0d)
(br 148
(k 8 15 0x28ce24ed831d0fb60c5425a99a15fe2925fe76fb40e2ae909721d13818972c4a7122a37fc9431d624f8c744c52865599031c46558a16360f6f7014f1b8a94dee8193c7f048a9e2ac7206758f697748bb25c2454b036591717c7324a9746c328a74b92f1f7178da4433cca3ece68151bd47a94a28d0214c7b14ad514acb25e749152cccaa348848a8c3feaa0fe7d9da958207b4887b4b916e9113aa8f731c979db05630d)
(k 8 13 0x22f03097819ff250a4ac32d0f5c896fb0ccdff1d1ea4edfe8e851bfd2527f1dac8919237fcb481cbc3de7e81cee930d0f791848b0e2e8e87bcec61c8c305ef1da4822ef748b0ceb22ef5a8c543fcf52771b818e9146b899647d76f58b843a267fa5465bd496827e5a9fa5e2ee98e81f6768cac11fed550d2428450a1c304ee09b1b15542918e9d6e91f62ab378bbd62a40c588b127e2e8abd411f43aec8bab94625f1f14e7d48c4c8a8910e6b0a8e06ff92be4a48e945dea08732d2f1730c28d1f81bfe4a0c152c9774a4aff11b509ea28e4b038e93723a7f8f31fec14ad248b897d35e6f508f0fb48a8deb258a88fa2ef509d25de67689122c8d9ee978bb0c147033ed3a12ac1589db1d11745903929039587be15159d87ba8c22c7345582951eea799bfe1b41)))))
(br 146
(k 8 16 0xc11fc798eb7fa5c5e9311c5769f0ed33cbd229134247fa073731cde0fc3edfebd26ecf29a8c39873498871cc914bac43e90e24d22a7098c5ca39e7110f587a0643de640e2f41b68539f5da213030ff4268f11ae851bad130eb4f94e51bfd7a32cf528e22aff8b9e7110971226b7ad04389033ebb46589bc26075d0349317a9c54653af4af751fe3fd3e3fc7f8e929a123fccf370bb7a9fe3d44f171ea84b1d46212c72ec74c0d6253a0cae843eba1e7375dbfc75bd62207b5dbfe262b36d0f55d8fba5d361221ecf2267acbc55ed627ca73191f446a6ff81ccc88911818fb61888d144486938cc41e65ec44e2917f9eb4916f2a6a4d2e1e4cc88ade446bb0f7f88ba2697a8b1f12eb38191f40e122c4c72745e85f246528ba8c31d1751b05f71d)
(br 122
(k 8 13 0x4c498a524550422f0343d29456620d22e8f5147f88f8781f67bc0c97a6cc428481a0d3345a772d8b87dbe44bd2d534da1233b41c5e2ae911d819298985ea2b31878a9a9c3686d4b84d48a9437931349312f8e6126851ee6f48902a38bb2c23d4187a2605dac69b17988fb11e61c4e520bb8bca6121fd314bc98de45090e52a3cc38abcc1d2aaa96838f88a94a839b97d2774b1ee45e2b379484ee3e4ee2f152930f9789baeca69d643cc359d2e6711)
(k 8 14 0x26eff44c3cc4dd13beb04d57fc84799d640e262433747d2b7f8f740c40d4e8bbfcaf112268fac24289584d51e6f7588c248ea263cc79b04d57f9133dc4bd0f032569d8a5538bd99bfe2210314af938b2c475167db04d51ee21e064ec51ca5ff114ad240776a982ff30e2e1fe61bcccb1f6c1908a70e2cb3063a18317252f3052c5e067fcbe2a44c4ec3d0318265c74a6c24294914295960860c7458c269a6a9174570a1d1227d8bd7f94d4558207384d35e66a9948a88584d5542143210fb8e94b2f23a7b8489c5f2cb0c1909137c89328612f3242878492049184b54fb310a5aeaaa40d3f206aaa962e14e5890341c5e5a25c5bc95d35ff0f90847dee818f761cec276f78fbacada9640cbcd2eaa4ee9a25c8322e4bd6c8194d87a673714b499594926f4d8fbfe2240ca74c47dbac22c32a45ee7db0e2ae9))))))
(br 63
(br 154
(br 78
(k 7 11 0x7d9378d9965594447420d0a65c24a2d51065594f110f9788d22890a53c9429d86105aa8fa8523d4a156c33ae4a8911b40d0a658f94e498c448584a8421e5e20687338214944962e93518fb10e46d86236878e88797a2cc6e2ef12850ab9)
(br 82
(k 8 14 0x1843a4ee22a123d6825450a236f5309c49d8f384a847a86a946b921ef526cb4828718a874c5509509095c9514a451c25ea2067cae428e0687bd65a2127110538ba484ae4262849c48579853a5dd260a867a6d1311f6a18a8397a87a9c4a19e89b8da34a8451a247a14474a843ed0950a1451917479a4288a72cd0e22e97679c41f6a374a249b1d0a111ef58889da4c214e26f51af424c8f39917298873590346dd624c14d2610b1b6196ceb1ac9e23cee10e711e621e5e9b9051dc7998e2e855d898a128da2ef36381851d7aa63110f1988a77ac3d827d)
(k 7 11 0x24d568508575834a2c51c3deabd0bd25c7d3554e45c23aac8ba4c971568925e0dc2fa4c6f8ba1546b921e639f20fa978192f3b410aab263178ac0c429da3e845e3a8536bec1b62a10f2f81be57223a6d1177487551c0c29e630f0615ea3b117a83e47ba69cc3d8c74997271063a4c8738898a7a71659f48e8873da1612a1)))
(br 168
(br 139
(k 8 13 0x1222894c30427a2a81974799025ea152221498889429f4e94e82edea61c943dd228347aac4ba623dd823ce1230497a149f91e5d9c4957a88a92ed55ca8484837cc65a8887dc75423544b8bd98be429a5ef530dd21f2870ab20e5ef560909122f579a9c25d421f61b450945ef153e44486d2250aab1312f9f24ba4d7219ebd097454daa117285255eaa307993488af4449d29d15d7aa62c10855c912a355881b54818531dd22e91ee12ef53a5f2c1085379091bc962e498a2556a39d8f308922be425b317ca3af7958f527a9891f81b547cb04448dea306910ef97abcd76a5)
(br 135
(k 8 11 0x16130cb184ba7586f348c3d5e6274f725d863dc59a5e461ef2303da5e12504977abcc1f7704b9ccf6425e61ec3d622c3529461ea98b0430c9a5ea45565708b3d8d561a463d47d98c7dacde68710921eae21ece4ad332a737b18734cc286127acdeee4dc9b90c459da592230975b3c2e485558b94997730c1eb5bbb925b19deae3a4c1183610f1609647dac661a14818c15996b45ddc5c8ab275867ad5d0e204adad7311e7631114eb0d4e0ed36d8c76bac95b0e6f2f)
(k 8 13 0x25ef308748d1661c7c618c379879a9e561d2c391bdc0eb4ed4255c8dee0c643c8cf38fbec2729ec75ee23b2f7d8f7063a85d2eb156c307d79a96461d24c474cee66a513b52b0e3f0509d0e2a179923678272a0a62a1495e7239b865a1c5994ac31426aa4b238fc24424849872b79843aaebb12b48d0e9db1c4ed4a79a121d33b7accc74a127abae3e3a4f526f231375288ececeb50c7def1116b32cd513150892a6353539ab1d13aa9882d3d25749ab1526e429d68ec465e4751120a24453276d52150f2f4992b276999966ac7511075d4d3b8a93b88cdc354a7a7a8292843d9ca78e91d3ae232f558456ae4bb2c65865a1eceabcbd9f03)))
(br 139
(k 8 16 0x42a4ca717aab1153697a1f4fb2acbe1f69312c31cfa4297eb622417a89285565ddb43a60a7d9b92f3554e3ec829f2bd47d038e874c0cf90e91062a4c60b751318aa0a29e1a6d21a5052f74bc43e63681c7676a51261166323a4e94a932add22845da946f11648aadaa1f71520a22df2bd20a7cc7c7b84f3b0fb428a129f0345aac348fb2b855e63770de29cede214ab0d3c7312947e07398ea4d46b927a8891e0966d24c49a72b90775c825a4d2aa55188f90a29606b9435aa4447ca82a179c2425e8e9ccb98a93b1cc9dd6d6d23a7ca12951d2b99e96d0c6479ac40cb67d91d8da4c3cd2a1828898d0abb5293b22c7d976256766f078cec9653df640cf145a4d4643d332668a9767cded0d0ea9e9a487a075311d4291f6d55bd40c69d0a64992a2da5d4a131889eb0f1eb335588d93355c454ec3)
(k 8 13 0x819dc9722a4a65643449c2646c7172294b9223413e9f64151146d862768acade630c6195c276937d842c55875f91bdcb3830cc6a9b0ef3538a52ac1dd56c128c84888b0d4a51a5cae1d6ab9dc9767c3c4447d7b8e90b68dd7d8e3acb32949da4e463d5e60abc94954bacc275ee16c1d26395bad2ea561c7c2375f9d9054249d295d6212ebbb83ac75d4c6acee2a88c0d0f5593b3d49fa1f0979865bad1b43d9e46cab1d22152a55acc598319eceb52a5c8b0696a84baee2757d9642a7587372067d9031d73322cfb558fb4ed7717259498fb618c30f1b0c149dbec5c8ce65c0c30cee95bcd4e20aeb1e6759870f22a88911a088932d7592c0e6e3cc3d5e70d4458f2f))))
(br 154
(br 56
(br 80
(k 8 15 0x2f411363a3cda0f64d0f66d4b84246e8993413f173ed091b9b50aa50bb369261ec8986e3d9b52e1543a53e3d9b51611637c5c84946f342ae48e98e3ccc13687cae45462e88bd42f717659e70901e8d6c74990a32c32d9e1b5e65b0577999e6b4b829a7c31ca63d7029345d8c4292e45d3729dea4f53184cec6e18e932468e8da8b2585da7c0aef363a4c5d9533ccb632c7996d263b487c24f6970614f8bb184f64155f1ea2ac74609b5268b899f43ccc198836b041d26d3ea5c7da3c4e5f63ea154a1dafb15f8bc0c3690a1b48581c74308bd1f673050c2f95c8588f430af4a88f9309b474a2260911308c127a727d7a8f30518caed368ed3ecc43ebd422f5b3b5e73d849cc1f51b1e88e9f52e60833c0c3e8cf20a89cbd171ba2e66355112226a9e6973061e4247a89b2d2f442909999f58e87)
(br 82
(k 8 13 0x1463c6dab0861215ea21c29a062aa5c678aaa31e27a89cbc51174a163a3d48aa0ae9504545d21625384a14798b0bcdea619e934525318a94d269059e91d10f61a12428a70f9969850e4d1097992f7ccf572012c5e6351082c0ac254e06adca49490f23f17a8cb47889321c7218251896a31d12923e2609f318788dd6e133d7a9b4428e93d5261ef3345cde3c47321439a3df6097a160ab92224391ef563af432c7b8786175881c3ceb1d67907b7a9849e16ceb1d643ceb949e43d984b241489a0a84dc44c4e922f5b109e25326274d1446e6274c0cda3a43d86b1ed3e970da1b49a4bd0a875d86d214498f922f517a85e9b478a1662f36393112e3a845ea32d30898c3d139ebd5827d)
(k 8 13 0xeb2147586945845c4c0d28918516eb428f510f23ae940a2d4e1cceb13e8551af425caa1d28b368bd355120f6731038b9aa8b10f49a5cfa08b819f20f9988d4d66d040ea2f936b54117031f67aa06e90a6459035db2cda8109a3c8439acda1547924d16475095d903415d240cbb161819f2976a9f53e08a9ed26bd0c409a514f9e66d2242f4be0db2f7988baf48909a9749a1546b92122d98210975a1f1d0aa3ad0e4d3b41170f0e945a12eb8e88718e73269da9f09a2e6ae1ea4d3b58e23a4d3b61e93428304a77a89b2d3a8c135409781c75096aae430e0a8eba4dab1)))
(br 78
(k 7 13 0x8e9e28510af311e3790320843111095d888da5217b91d87b5440daa65865bad7619c67b2d4f250797ba064794d1171f4a278a140a7229e60630cab7bc459610f65b0c6590aa57993f28a22f11b4bdd0f6a8cb23c3ec4c55b0c6591eeb92a246a996206d53cccb1e64f449cc5967d8987c88f34bcc444d28eb2e12a123e12f5330d0a3ac75a2f0940d96b9)
(br 96
(k 7 12 0x1030da10f81a15422248ea2292a9c908c2969da296f99e8f740e62a13ec4c47859a5c4790f3eaad0a1b43b11d8ba9c88c4d42f51137bbac8e8da474b27487aa3a3d1f2309b5423dc4e626c743c879068f0c2873a4214d24f4f3310539847c9b52643a84faa5)
(k 8 13 0x29ca52841ed1210f1a9ec3da154a0fb3999c8550bcc2c4b94f91d5094e7c8adae62a45d1f3ae0ae90eb478f62f4f242c441e2309f44291f3da1d4a2947b19c0c7988c27d52a144c46aae4fa1aab936a253e0cb19688a953e09a65a94b99d888a7ce685065a14fa8950aec1aa6d22e6a8f1659f53e3554e1d6263133acfa850f775972891ee9baac659113da9d7a1d4224a724dd26d5887bce436a723511d27e067ba142071f45d727aba45e9651f261224fb11172131558898bbde26d550a2c11d749117a9724d3b562474ed21276a1d421721ece6a10eb8285cc5e06e902253f0342572d5368619346d14ea13a88544422f036aae453a2e476226aa842571f45d8653ba54a97))))
(br 81
(br 127
(k 8 13 0x4ac2161e33bec21e7740dd643df76b0a7cd8ed60dd645473215f6331ee3b5d7531da45c44bb4d645b3c8ba6e51c4d29ede20b1711675c4454d16214959dc55ee22c7591703339bcb586f1db6b19aa63b46f2685f0ad1217b1d4a443cbd3ba774745df6458f513437af44891e44a94d69f11628422e52b94084dd1792a44815e8892061e9bc348374a4e6814a84a904539424ad242e9da2249a3b52f1174895e53033a92c2547a252529dca73de2a3dce629d2e7b)
(br 103
(k 6 8 0x8bbe4959618dc142866292c0c4bd378aa0a25e06eb10540e2ea520687881cec4ce82878decb22e2ef5)
(br 79
(k 7 10 0x1372065da9f1f105459db0f0a5878889da82c3ce61da82c3c496131f75d1c7ca0a3d61e819477dcbc7ca068891f445039290315f9ea0b1f849f73b04b8be957a82b92d3b2257204d8ea1415c6b2faf417b292f86b39829917031cc966d489094ec1cc799e9747a87da4ebe99af44553d22877214a66d1f64c60643c97298de245610965d1bc754b17)
(k 8 14 0x13f5ac331722ed4b5358c15d0a10acb4aea65f236b18959f8bd7b92c488ed24482244957891b8ecec829f63acf11cd61164c7879ec878e657d1d3b48d9db631daba8da45503a0a3a1b43c5231d12578a72f9b186595c6bbb92c768f536a8243ca54fe3a29541476c610b3d07ccc54abd3b49fc76ee5f07aaf47a9b5f22f46da082ca124fc7695d0a45172a70f54a8de3a738b89294b1d10f21e735e878c5e8a22e87d8c7d91781dde3aa7ae453e2ef597853c0c8894e7dbdc3bc7c11552af6821cc8a97ced7882597cda2f38728a2da5c2952f1b8ec5e7693))))
(br 75
(br 62
(k 8 16 0x10315b1cc7b14d03268574991d34887a4daa2064fe2ef941596b90a8cc4f5968a8c3e3a43d1b212791855f0a64a9b487c767a2071d44509c6917213750f62d90440e5a7ca126d117879d71db992333c8da1ec311d1c86d74c5cafa7a8ec267e1d26d255e2a50b616e4a0b6cb0b216c94d150336cc43c8dae952816ce936a4d2222e3ce1e9340d72a7212828749348fcf6be0d74f102733fcae20a610f346e124fe0b3d08fd3e0b2d368853ac29a447490f3ae7a4d8ea84348f33fd42126910eaa19883aa54207293cd263aa464ab3)
(br 54
(k 7 13 0x789d2b9282f58b94f1522e8d9f27acc47aa3e7f8d581ca41976d8f894c6cf37a8b14a663090eb43d0a206b910561a12a5284a76585cc0daa4147f94187d6c7fd15d31d10543cff4f92624d233fe82098ac5d3050f598c3d863cc46e0ac313187a96799d2ff53cb4848bb8b8732e4c329c5c516adc5dd22e448a9c45ce6a12b61452a41461a2a95960f591a2f0f4247894274c16373d)
(k 8 12 0x88a12b12442c5ea24447d264a950c3424f6478353d49548a9427d96244489d484a54489054252a45517528aebe1025996c25442cb046e2f3f52bd4ae78884a9492a128514e849294271a3d5099f93f496ea571418a8f312275ac28584d7cf126cf43089f45822e1eff5390f23f05445862544f9fe5c89f928ff5388da3f0561d7c3ae467f94e3ccff92d247a2c45c8879edfea711b47e0a87a22c326cb42e512508ff4a879528b92847fa548ba94b633d0523681e344fa14529662cca74a9741ad3e498b5220918b917b19172f86b7f91b61a14488b11687a951864154e32d378b89ba9d1730c9aa5878b130d0949445a1222274ac5868509a84a95d71d)))
(br 69
(k 8 15 0x3dc671ef3d494444d21cc690de857591161a12475099e843ce6ff0eec39286087b1d0aa5d7a8f51da8ea143a5866d49ac41b4475d28483d7a9290db177fa15621026a81bc5d966d11d498d26a82a88e670be1bc5d967d5c8790c2e919647a44850c73ddd65c8e97fa257a9f2467f8932884f9b487a371d8b8a2bd59e25e8ba4ccf27c4993f731264746d589546f1d639905475d2475aa0e4b188886d606ef70eb74b1c6a87fbdc1b6e717398ed184fa471623099c429bcc64e430a441b53e3d97a734783d87d4f94412c734f98c4f8df175da8452c818b52621e7dcbc2f6628ec5c2853e97a2ed55c89345e1228492b0452e1ee917a4887b3ec45fea7)
(br 72
(k 8 12 0x5b44d4f439a7a950d63d87b39bd415cda0ae450ae6d0fb7b8fb879dce60f6f563a4c1b4d60da613d87b3986d31c368ee7349a8423a77748751ed2a1f479c2542b305994c30836ba60640cae6b3393b1ac7b6388b8931425742c6c358c73d826bad0b1108a9ee45607771698e3ac1149afb42ba4878ee415ee1ae2ed539a7c40cde14c5b618f740cc7498679b43695c2d9f6749742685721e4b3698e9314b31df68d887bed1b6aa7ce6a7)
(k 8 12 0xa108645c852d91b454e6a51033988b9ee5b5888abdc3e90a474db1707d1b5458b9cd4a932cc16c8ea2a7308ec0cda46d0339a4d4aa70893d845e7aa514a8953839ac4a1478448aa398893089524d143ece7332067c881b2d2a23f1513b35c0c81996895c839a15ea6d084d1e3e7bbad3ebb1159e888a246d1f2879f6621b4878ee892147c9250f3989cd4f87a4d722943ecc63d9cc22f3b2766b2771b1b835c5ce69308f23635ba62e88a7dea25e9f042af46f4fc45d614e1f46d0d629cf67349bcc5287b7587abcd1139a3e12c7)))))))))))))
(br 99
(br 136
(br 94
(br 80
(k 8 13 0x27c38893a0e2e1fd3293031a266174a2c3e5d21bd4618c97a4d821f2e93dc2362a3aa8c609397cc4c4e3a4f72ab132188d50c49c9cc10ef7b89f82a65d673116388ef478752243a8e68f0d68b89846c8b47bd41c6a244c65ee1262ba64184fe7182a940fe9327c609862e11f1313ee928c45dd251bd50545907415329b1211de4f91ef71eaa313f3337844d1e410c2399aca345882d75275fc90a0a416fe830f339a2b372f23088f93c4e2e910e93091911f273783b1c51621e999bc1cce25548f4192789c5c898e28b7a838a666f227170ef75a641f31338a2dee0eb3f9df2f22a30a7e0a87)
(k 8 11 0x1a68e9220e645cbe6f06f38a45eaa323a4883589a917aa7c4acef1c4898e33325e8dc5c2fa2deaa52265181c516f98c913116a37a91706146875c15074ca7c9d74a6c7ca2a98883a0ae92328d2753615da8934104750e616cda7147a62f552a9c3e50e4d847c4cf71769dba43dc7947a620f61ece34723331749cc77a420c2cf1fc3a8c2f50ff0774a6d4e4c48ea638751429d177ba26f51317488e985f223687ba5ea9b23a3a4c245d197b8e914dea8725e1d689c95317c9ee217153dc8aa3dea914f83c9c48f17947ca44290e49cf53be5e24ef93ce27310aaa16a2276720ff330ff1748c654a89))
(br 93
(br 78
(k 7 13 0xf744a94c30f3619d607b21662f7449421e63cebe6f47e4e21c22ef744c7c1d6f744a7e32631ee3dc47bcc3adee8768879b0caa89a1ea1a23c6f7c88f79a1c25ea73d946a5449428d0897987588f98b448989926e7b7b91986a241a4f675a5586ef18608b74be50e9b)
(br 70
(k 8 13 0x1ef4f1f23389975c7c7f142519093987f1328f4392714f4f14e58896a9d0989bbc7f52bcc23e8a1ec8f4a87b26c8952889a56ef1de7f07b2693177a3d4ec304bac4a1478c344c2650e61bde3f230a1348a1a288328ab110653bdebe132c3146878f8a13f873146284e66f162c308a9bd468747c5c3d4f98ba0e116f904dcb4eb9dc1e964950712af13e642424850f944a8c8ba3c91a7707095838f551495a888bbe6335711ea78984ca5442932a129c7590e8f7ba7c7ba261624c54ef761886a332d0f737d0c7bca5171462d044c65f27ba1d4a34452edaa1c65310928de8f4f942f914b4fc1dd72f)
(br 54
(k 7 13 0x1310e92aa62c30f74fbd4a292aa51d2449424c4a53d5711ea98d14e33523e838a15460a7f0a5799f2266a0bcd177ac9c4a9625284aa9d86ef0715889f2549ca85d61624fa558612b190b142a854b2d08727c4fa85ea09fa6a469513e99618264b225ce2a7284778991987b26a554b0d12f3d8890c629e764cc64979fd3e0a2950851ed2b3b1de255ee996188949c44906631fd0f1d)
(k 8 13 0x45c51ac4850f52a862848f521241dd3433f89f4d9070aa3d96259bce4e14ef5162c377a542149512a0fe8544d448f9c5eaa51d650875a5e7149c1bc9f26e62a142843c4c77a0e29bac3bdee82b0d2a07a50cc4a890a1ec654b2d0f7534465ee6321c9928d1250858ba45854a1d69f232f74ca242644d4fa850a14952cbc2947b9d8f74cb0c41c7494483a64fe4da7c939363fa1d2b1d0a3285ea4d83bd27a6a46c321c41d3e9b4a82548961bcca31ee778f749c948ea2d2d9173cd429909a77a4e4ed1949e5a0f737a472fa19ed4b0d))))
(br 88
(br 74
(br 70
(k 7 11 0x93529d63cd8624c7a3cc8710d77b0ceb938a7789b4295e6609230bf6f4842b9384a49287092a578a2c798870dac359817477b79c4c14586f21cd607e79a9479b0c873da5c0c51e3cc1fcbd0f09779a3d8643d1617486b044247e7b0c15550720a3cde73)
(k 8 13 0x525e60d475ba4a1a9c1e68bba5ea8b2ed3422dd20a73d8f545b3e861ea4d2952675c741ec30dd250d3489c8de63ae0f2d12e1e843de6c33ad0936823de6c33ae5a187398687aa12552126d20f2d4364e710972135f41ceb19c092690f6a50df09689b69a23c22c3a25cf630d0af512f3d90b258e83cd8643b4448c953a1b4619a40de91116a5276c3a188b49db4183457a836d154b890f630c6f2724b9ec489876ba1926392727186bbc4953a8e88b0de91116a530e1a0eb479269d07b24a8567c743a226f50b4435eacf086abb434b4baf31c88385a1ed9f1d1e279cb4aa0a59cc34e30b))
(br 151
(k 8 16 0xef42d27488916182bf455059e98bd4913a87533cf50f27b9c4d314b49e86236939ec8f49bbd4b0d14e92899a84f141da62948f18692a15df1d24a09aa71358ba66519a289284899d67529420da222f0744942856981d54ef13ae16246c32da41da2eb04db6a1aa538cb43bc873b86188768bbd1e21d429d0e6488ebaf8499cc49d4e29cd149a944987b53b0c68aa62cca7618b4538a73d9d676544f121af5075d7dee7ad5c3ac86d0d517b9b453868bdeba49e1aef9484ed427329491089bace60e67144c96a262d52922930a77b8a53adeac38b8891a2b31dc8324a30916f93c4758c2f511278b4c4594145dea78c9c338f575bbd0e8d)
(br 96
(k 6 8 0x45863074f247a9429d224699453834a3c23e16858e845c9a6929e1af50c326927474ba0c71d49892cb4ea24e633bc77c34da0f34bb0d1a89)
(br 162
(k 8 12 0x479121de39a3c793884b8a73c9c45b0d038bd4e94b4ba19c3d6168f28c4cdea3d1ea23d4a112a52ee2421ca5309c61a7511230ae91a893ba448cc4ca28649e26e94c449dd2509a3559684ccc3749a2658e90b3a469a8c329ec3a58652e240936199d12488e41de4fa4c87529c61a6d0671ed261de51a94ee26a8598c328aa927b6a4a611e443995a2ef478939a677a1d429d1ea29512224ce10e52bbc7ac3ce23dd1722e237172fd3c1e5eb0f1e31f51893a163f0654994e688a744bbc929eb0f126448eb68c7cf60f561c3d2314a438f335d2c5290e908971e67ac9eab1b1093994a61c2c6890998873284977abad1e8d)
(br 195
(k 8 14 0x4c50936d34759872d1eb0d1178f8a53ad9e475094fb4c11b7aa943ada26da68871b48f112858e84acde92a3d3a22c91d2ca1c6e1aef0f55990d49486bd54e33d2d434968a1b3e3a5d21a6d448a51cd430b084934e22e8c33d50a519261e68d16d46bd54a03ae0e99db4e2a496d526be8d14a6184bcac8ecc5ea86bbd1e0de346be8d1d6d31eb0b08b52bbd1227c22c751b50aa508b77a1c8591e42d3e73508f40d126a94eb968459261a20aeb11344bc5a619ea51426d11e18d0b1d11e9d091d051661c35de28496b461669)
(k 7 11 0x1a250889479471d1a32d2363c67296c34779d227331448a55087498c74b3e3a122e914aa119ed196877a9477a16c3869b496847a943ba4626285d62970d7a9d446d3998a123b90b13946e622950968bbd1e50a74449a21ded14263a3465a29298d2c8bce52d86852b44619d689146a1368713bca6b4486a5b173a8ef3a44b88f75a853a69))))))
(br 89
(br 70
(k 8 14 0x48c9b09baf9df6b1151bc99438439331d918f57992f61c6c8e92f7ac2cc08ef4ceba3ccf58acec29474a6c1ea52db4e72f3d8a59cc4863e3d61e9b8592712a5f0e993a440df2752d2a7ba95e614f9384ad2d2187bcc8fa5ef525e9084ca52734abbc9183cc3c3fdad165dc7729e9651e36f761d0c3be3624af53e65e47d2f3a4850992d92f21e96f74258624b210e64c9432f2523a9329585bac5290b7587112f439e7154a4164f275458eb3ccf76884be1629ef779a954e2521ed12ef14f3be9690bcc448e25387123a7b4abdd872d07e11f0f47c3894e1c52b291833b1684abacc3349290e2791de53bdc164793d8c31e4e295528c11ec779c5223a48512343d1da38d1af9e53693)
(br 134
(k 7 11 0x42c77c7586992845394546d338e8ef42d8621ce92672f93a4403dcbd22ef93849a9ca17a9d448e5a07f49a1e3a045d0c931cbbc499fdea0a5bbd0b26d943887b4b4fe2976b0f64d77a244492329618870798ea6477b0d36951461271f789e60f3431e647cb5de0ef9d9ecc38288fb0dee254a32367b11f30a960f73b9691b53e4eef236a5bde5ea5)
(br 150
(k 7 9 0x1de29dd28ca4448a8414ee90a726c952229d42750eb30d2211d439bd42850539348509a8998828ce282bccb68e24de6af7688894a632a50a553879a0f271228e9fc9b748999b4aa94a892ba998db298c849cc326a464a95)
(k 8 13 0x4d4887b946f5429251864d8c342a4430e864d89ba49a42babe286c34d8fef54a87bb4493a568f8a72543af552867926a52443387f499d68724e3d59e245e64264612293256f3a98f5122f321323a095c142cf21da6284a53f9275dd41425de69212528911de957a9ec74a4e3a474a54e222447e8693a54fe14b8fa55dec336d341ee74a9d223bc891ee83ba4d14c891508970a31864a61a4422d0ea124a1ee638ca5e99428790a10ba898cbdc998f93d5a629c7bcdcfe3d5df2f0f5a4a6ea35291f19ef50c35052fa1a9e132a523e3249e4aef14a1ef3707e4994b23a681fa5ec305d2145a134e6529be7614a6f678618de4d2950e7f0a5c7d0f7a87aa1ca5459075aca51e53284a6d2b1d))))
(br 96
(k 8 14 0xef15d0c30d7790d06330c7626f5023a8526c4dea9b1164dc86a5eef439ee0877790d4ca668b984969d626a109a29a2851af3a48458fe074bb4d1418a9371d7a88d11b1d13b45ea24d25b298c879b0d1712d7788d465ef2986a54285223dcf53c88c8bb2d1ea465ef1d07a9270e733ca98725a4fae936ca3d461936931ea8e9ec2a9225d44852bbc3dbde530d4a898cb4ea1267b882508a14a9cc3c9264c8f33d41cd273790b3be970d4ab0c0f747935ea236f75081ecde2b252551fd2aa521625441a6f1310d44d264f938633bc4364f0b39a44daa70e65287ac7422487399b4a52a847c3694acf8ea1af585845923132951a434f53e536a3)
(br 83
(k 8 13 0x3a50d11b7493186a4413c3f9ea5da684487136b4452e67199688f2663a04b478bb131df051434c8499ecdea5bde1aa511e43cf613c97474869b4890b2479340de2d9cc9786ddd4a0513d8e9a893452e1a50d273bcdb2912e1ec6d39a269a49c0f72dced1b7491e7f26e2a9511e23e2e2561e1ec4aa3c3f8f74bcf644d1f77528e925c9108f8990d245ef4509e224f34ba549da568d9fe9a17d4b1e72725e623a47aa424ed1b749fc748e942deb2f07b3f8f536a562a8d0fe418de3390b12d1e1df3b1ee631eef3414f63bc990968f25e779ec7e1ecb69d)
(k 8 12 0x3588530a2a8b24c77a2e3bd17358ef435198292d02b25c35a44e30d041b68972791795bd6268f045d1e4f89843d264365aef82a6c1fc1ec993fcdc133233dbbc21e4c9edde930632fa7dee24c47a5a86ca447a6f1711e7ba665e22c8f1263882ea2cee42c475710a49896bbd172b03be1b774a51e9189a24389154582d95c771fc9b23a86a4d321de891fc21ef70e2f51f90d4c8ef4660a9326c79a0a973d8ef07fa6a3af507f799170ff05a8934778efb5a967595d4347b244de4352d85ca425ef546c551e95)))))))
(br 151
(br 133
(br 97
(k 8 11 0x9bacc25566ed1624fbd48c88fd7dda204b17a9293b459a2af592a3c1dd152154a085272f5ae939214f58ba951e4ec22cfe52cef87139429291c4ef5d10a214fe3d51e95598a50feb3089236a2a0c54a58de7753bcc7983c91e6f7a8789357aa4d620de3fa4c8c9e212b5f45dea8f5287506d37a544348696cfe434373985b1fc379cd120ce4b47bd486a3257c59cee72435e20f33b76a4d4ec1086ce4793c443479789d7054989f42886a246d3c4eb0534983e92ceb47a943bcb6a72ccee99)
(br 92
(k 8 12 0x1171664f93952c5293982a4a792c5264949693a9291f50e2e934291f23f6308e9f167272be378829bf0e5394347c414f9673b3dc1c3454a0e53a284b13893d274379624ec5d25428930f21f5124e9ed4e52c768eda5cec9ec9d664e5253d49ea4b270898fd0f539427109d92a2e8545bcc5e89d13ebd17a5096b3b49d49966338283997aa727cba1d44993e59cf4498eeed4aa649289fcb47ca7e37b18a7286b1c5d25399391f29f91f3c5391bd8c929175052596852a4c915e8b3769ce8a023a6f153d85124c9b9ecee3f15b29707498ed3d93c4c8d639a7c4567a4fcf922ef19694b2ab3916673769be762946d045b4e2e92af49d22e928adc5cd178cb626a3)
(br 122
(k 8 14 0x2cc9c94e16b5f2f6ba8b8a72cc7cac4539667d0415242c4b3af8cfa4cb4ba3e97a9192a3c8b88b91e459ad421163d9f42e8f2735388f11747d4443d16254a53d83d902cf24ef939a9d6a12547b3c14247d7d4996be486a93295895d494526ba29d7fa5ceca087992c9d66f31130b6a54a836a9542037cee821ce2ea5224505174aa26a1498a106b22eba3bc95a0a2ea54780fe732825537a55660f2931428b04d09e6d49a443c519b3a1a1398da54794996622c9ca54f67d149465224591e59c8f4346e59c9fa26a10afcfd4ba0c34b39d9cd4ec126e08fb187929676c14a84ad8d13459132528928423b0447af62e1132d167150879ad1e599ce4a52d153c4149022973b2a9cd4ea3)
(k 8 12 0x1398c93986886ce746d109594894ce61a8ad7452e822530daebbc14f17506324e4f33048550be4292c14a9a2f122a12b154a67a3c61a2cc58bb45991ef992868bc4f94f45662f0d52c9c458de9b88577915495f227ab52f5e2162d10d178dac5ce7226b398c9197c8acc35e317529171252da6ea716b4951e126a760ad413979c5e3292af4fb1312a132a15e8c112a995a8778c1278de95285620deb12644a942c14588fac4a59052d4df0716a994f88bc648292352d2d3b87ca963e294829053c9194a9f526b511f8da0eb14789911e42847a152a1dd321a28530499509bc5be765953bc3899293074644cc96960f24720e9ea326fafa4d66eb))))
(br 122
(br 124
(k 7 11 0x4d453d1b5512792a6719053d44fe2bf6f2151a14aeb4ec5455375a77331223ad3ba8cb63211646d1ea11724991ea52768da9e4f1714629d4a071489135293e8f08f52a9c5c54138a7246582a15e88ce04539d245d475111f51d0572282b949424f4f8da9d6715)
(k 8 14 0xb1749471308b529394a49dcb56a24f294dc8d91badcb69e22b199285754b192343c95d8c88f28c6b07d50d1e3ca2ce2263250f29fd051b4b14752e331b8794922a95d048acc452c9ea67398d85393352d2e52ef14a29c576caa56088ad7494d05662956b1908922ca5a3d621de95a2c48a2a95a3d4a08f4552ac359d0e1af32be96874b0d51468a334cef1a677cb49acdc5be4a4ee6719898575253d93fa5c641eeb68db4c494a751858c956b74a368d878a5cc429ca1598732445998562e914911e322375f3fb044a666245a646a8e1b1d2be2e4bd256c150cfe2f51a28c969e3874dc94889295e24712db7cd49f8aaa2551604e6428aaaa229cc36f214571908375c9e26282b692b4ed6d4aab7432569dc64127318dc9e1a11a3c839d0c8db5a2c399864c66a2bb518c8a322a454868f46cac9ac6e1f17))
(br 131
(br 117
(k 7 12 0x58a345991929a8f5aa4a29425632b524e9295f77acd320f299274b176847d1e3f92d8ce1c56e5b5f1398fa5aa9b4e2e16645ce33509990bbc479215cb4c76966122995ac660a930d64184aad4b10b94e962ed1215cc15261498289520e3ab523eb1479ec38a323f8f617a8ed0c498e65ac659b0712e48e474f639d7cde17a29319829c4929da8da58389a4a112634ad4b1044ce2b99aaf5069f)
(br 82
(k 8 12 0xae853be45e94f33939631cc3997a4cc76d67b0e69889329e4e07d9a915a1cc422b4f799f327388cf262f34691f474d74b0fe45c7e1fc429cd3e14f31246a0a67273daec3b8471fd26518238df5f1d4e61dc7f27d763cd433bca19def71de7535849d722cce6518b1bcc3ebe6e6471272333328c822a29ec651d1664f94e73282a3af9bc7bcdcf622a47c7b9177ce1ea27f1f2a591dafa868d0a8acb396893f7cc64a0c9cb73b)
(k 8 12 0x1264f89f99cecbb22a7793faf9ee4ce260a1345e6a70f21fc58a0ebe939385ea34d30ea454f78ececd6414992f41cd6a5ed6c2d4e64feba8acec588b39dc9cf69108ca8de61d23cc9ca7a4e714995f23aef1468f9663b420e96d113f3fafc644c94627f194743463a82cb49fbe5134996e761de7702850273389233fa7d765256316b56e9253505969cc0e675b5cc42c5da928e95392d5dc9c8c9199c85dbbc4a8ed59a63199f875998539e4bb143769f37324a476bb5f93cecf6b9)))
(br 134
(k 8 14 0x264b591bbc468d324aef588afbdc28532ef5997630421d82a111b465ee77d247b9df3b1e31f48c74589e29384993ab52ec79a443066692a1ddf131de76a0a2528d3bd62414ef5992322d5b1e27bd2d1b1431ae965d84aac4b329ee277a4859a64c10d63d8a739a968da451310e305265983dbcd4e16cb52cd32770ef58879a5566699d89c88b2be7f2dbcd0524e24d1ab127c7887b79a0aa7968a1a32f7296608b32ed32ef8fb0c60849cc51d8c93ba189512b43277270b127743469a6a312a38a4e9978812a50a2e46c11163d91b49cf149942997789dbc4c491b455719dcc4969494a676574a14ed4998d0c9992646e62ef0d145c5da866212db2a2b8729628ebf339dc65e6a5)
(br 135
(k 7 11 0x44c8c898c650b1b0929c491a96626188f0a53b94e29c49a44c3388529dca746a2e4f4b03cd4ab2cc40b34cd76971d8c8294e643c7498b0d1af726208e9665ca169229d3d96ba5a7051d29e89f29c43ba42631538ae57a1db4b2862964e7113144c98d7d279489192a3692f1)
(br 130
(br 140
(k 8 14 0xb52cc1b53299a8423d6a5c8b9429435709dae8ed4cd244fd65a888aa722ed0b5715199d2423a867a30c9cc5ca4987334e848a3d174cd7b131659c8a491f2cca5aea2f512a22a387576933f0bd47ea3331022bb6550ce5324cc23bdd471d11fc3a2e27ad13b5e62145da57171224ebb547311da166ed618b30956193d5ae1ca8ccc9cc5dd217b8714e454b35cbb452ccde61ec3b5731522e285725abac2d5265d9551bcef53a9421526b34c8f927247cf659bb5473b)
(k 8 14 0x254a15dc7c8bbac91986f323a3ae6e2ec52cee3e9914a23f4f17a3ec4d7247c91d3d134c58616259ba44cae5d6294918de3d87cc4c7bad91f44e36b913e5287d4cb0c74bac8e23e52e9e22b1f45e62b9123a7a62c3099748e926572ebaf84fa2e14b4f4ca36b91d224d5b2c72ba7a62c30995cbacff351a20de76ac4b93450a11f528f644c5d7cae54634449a260faa51ede2b94c88fa269529c4f8931268f75ad4b30f62cd0e10a539347d22aafa7526b974b4c29cf65989d2cd7229698a9eb99193f4e626474a52c29c88e9ede2274eb0fab390ae422c7890ac352b444767290a8532ef))
(k 8 14 0x3cd17474472462cdd75f13b25b4f5c9d74313d276627584cbae471909ea62c1529724b66a4ecb9276c3a1853b0de620c770995c97aeb9193d27678cc43c67a9926274cd63a7f1d68e88e9d6b37485d966eb8c96d57414243ae85dd7edb171d2214c150c76628d1625189ba3eb13054256d1b4784665a1ced68b4ed1b1168dc9d222a25a962e9176234bb4f9628f1310d349e3ae958976a175853c64799468ca249b89ecc5e610f3d60a854a01b53e53d44fe2369369a4ee924e8cbcc46da64ee32a35c88da9cb30e948c74274a15d966eb049d833d5091b3ac4f6673b8ca94465424d5592b3814844293b517489dc64a78a529e76717988da3f1934d1d51ae62a14f9b94d3cd1b352768aa364ee67191232928d9a93b2ec51c951546d338c8ac23a5ca85d207d8daf51e1736b14f3b51b4c9e8a7929e25251591c9e26f9)))))))
(br 96
(br 133
(br 80
(k 7 10 0x5243ace25ac37a966f4123afb09a7794e3acd721096dcd3708f27a962e22c4f53c4c758913ae7e2681d67e3be267d2421b4de91539153bc1ce86f511686a4622e4cc1c3bc7f96bcce71901acdb3d3f8931cce33952a544d8f38988f0da931bc369d5eaa3)
(br 74
(k 8 16 0x2264dbc412ec352bcc0eac353bbc09ba5b0dde7892709b9cc75f61329b30c7b2c4a31e2a52dc7c5261a21a44a9e5a434ac93ba8c752da183c8b39fcb423e21a4f47c6297047cf62e8f96e5b5710f8e8678eb674f54b969374b62b430b3398753e9278ec968228c8acfc8f08ba8cb346e7e479bc1de7d5391d51a041cd57a892d8aa963209a7d112269cc9b07b868cf0da75478731ec39a04969d4faa70393792d5653d3aacc21aa73ee7e26e3ea30233c847e974138a9672f52da9086f13e3225a2651786a944767a1fc8bc7e1a9b789192b33906f2331b9f807e9b5a96e3f3b028ce23fcb5159c9d4a19e28cc5dea0faf513b49cde87a95e6930991870f48d2647457e3af53d8ef20eeb0a2f5378368b47a9744b86f499211cc756285)
(br 68
(k 7 11 0x166518c3a4cb44756251d0c29e3a4748e896de51ea78986d51ce429e765e877a9e265894614b87c74ef9489db0c4ca26ef0bd4d986fb3ae432507d49ad230c7d968c33d6923d4b128c618fa1a493be82663ef18ec4e7247c939489326447dda9b126911f60d6b32c5868d12e1a49359893539f6430d0932642365a8ea5c17aef3eacea7898912354719)
(k 8 14 0xeb0f24c9f51909924d870d091214429e442ac52e51bd43e9162957a1253e9199f9bc3ea330f4983cc347d07d77a1e8b1271633f37a1e9307d92a5a1f68244e32917aa9c758852f5220ef53c4c24d4e793e8529aca309929ca57782967abd7cc4e3244c44d4af10f661c7c529133e9da9386824d7a67a941233d539e42454e30c61ce54b1304746c730399c42d64e49c8f497c9365a8e8b1d061ab117a52840b3c6f38a8dea8f16a519133e49ec849d8993c92935acc89a9cfa1f6a528c20eb559cd622ea547c4c388bd5a966264eb90883be45e90aef899f45e996324ec8e90f48ad48ea94b288529cb5236a59e9e418c935a94b131174088b52a8dea264a711d52cf23b5299089326626b50ef1964244d29226715a9468d0c29484bbbc779e67a22ef5519294e4a389a961a9b))))
(br 139
(br 80
(k 7 11 0x74a4c9b1f23acf5749ee711f27d93d41cfb7491f23d0e831373719e41d1f26c9e26c8b47c4c3e4e221e937b91d1f67bd04a891d9ec652a20ecf26b1f1ea7ca3e26a51062b9137c86d2563a4fc3a91b2798cf725467c4cfa13c8ea54f752837a867f0e64bc644a8799cc9645c9d22a710e21e261cd35465ea21d36a3)
(br 83
(k 7 12 0x14af91164654a3e536bd18614a719a88b3cc3e94174be64e1f33b8c90f4da4c74895c55ee19d5728c878ff5f4d88b13186a3b8311e4d9f249531475f686ba4536628e87991efba092d2e6fb26d3b7ccf423d164dc4e4e3dc8f2df31163139a8529841c4a52057a30cf996a3b512ba15efa619258ea2632f5)
(k 8 13 0x2f48f12a930939eb0d41dd23cd07898f5478f54aa5c7d8f125af90f2f5349324b4f53187c906e91079284f419e44d63e16c7cc8d1f131073d50f33a55269b0f386a0e44d0d7a90f21e2ac9c369c439a352620c44dea8b086a2d1b7a9c48d135758f53896a1d67346a4d1e24c7a8f5939c42d9268d4aac4588937b896c347b9c6b621a7ac9d351ee7aa7283c66261f2710f99ea1c4c60e8688cd5deb134d91947c8e8a1bdc8abc61a1d6f73ce32930a19fca1a6e828cbd52aa514119e891418aa4a8f7a8a52266a21c4aa951a1eb1d1c48d08d268f549a3c1b63a46a26323e4f522420d37839f222a8b7ab3d36a3)))
(br 145
(k 8 12 0x26c8b3cc09e7d749ee931137ca1c18cca3dd121eec34a92730c24ccf30cb61f2c345c4d2e47c869dc1fe1a1f9a43ba643ba3e1dcf186894a62e9879ec898e929667879f247c1f5d2bd2660e934dad43c61e1d30749877c350e116f341c8a91ef90fe3dbec878f13e5261df0d3e50e9b9384c9f48d0957d9ef1508fa55df0d0494f349789ef0f618f720e7ca6c43cf9236fb4d9ec4988fbecf7a68fb9d8f74cb0c3dc763dd2a878eacc3891e11b0d41d121c427a243896a46a3d2643c869c42d98675a3461a3eef4aac4899138e82352661c4c899c6320fb38ac51386841e26f110f192268da0e0c27944de27dc35363dc869ee7ca1d424741367f1868f7dc54142efa083bbbcfb94c34504998387f1868f7dc652aa5)
(br 121
(k 8 12 0x538b329df71504ac6677071190ac3c8574b458b31428b7dc3c43c1de1a9558846e5b0f2644561e43d1542a5566434ef53b0c4a8fe14f278a93f2969ea9aef86896c9c8a8b5a2d5b96d049a89796a2a1d258a968b3ee4f3111b505d20f64aa9c9a14e28682e931c661ef510d9e9621dc9124dee3e44ed26f711a875092724f3921b29099b28c39e851bee761dc9394c652aa521a469322347aad4935894608b5891952bbc5296b274a8679df4f50887a4c83050a0c7377a1e4b21e77a2d4f13)
(br 124
(k 7 11 0xa72948fa3a4d87ba854a29d1b26c508a14dc759f0723a22d1d51850c763629c21d368529586061c7cfb7aa9449c90c7c974292746acc49d2252a9c4da3e1bd0e49a867715050c7c2346326cb68f09b8fced26236a527ea714b93a324da3d861f4b52364da9d9f13)
(k 8 14 0x1469b49c52c344961e1d7250a34db3e0e4ec931372711a4b88f9ad6a5388923562c386bb42361e49d1f1273192529d370f21e4d88f8cc4dea25443e6a8cc4dee29d1323e789ef0d27e8f87f27f357b81365b20c9f1f1664192e7f03b48850a0dd66fafc1c5191f898a6c7cf786a1e7623452a6c438a528d370f1360f7272b628d43a5c641f48e86853d7e6628e4a9b878b12973926c9993f51e4b1989bd41361269baea9d4174c1d9e13327b398f82963e9b4662614f5f46414a852069a2550e9b87bd425459ba44c5271b5451a43d159a889ce632f722a05147c9d37af83fa54b12950a0ff5f232859d91914d87a6dea11a8c9327b1fc0fb3d3a4f69b1368aa328f8fbed871d))))))
(br 131
(br 157
(br 79
(br 123
(k 5 7 0x47df28eae43a5318e91d1f2bba8a3447df3431f2475d62241767342a854b35)
(k 8 13 0x3c9d27120a7b28c1a3053dad48583dc2c711eac43a54b0fa30ce5365889b11d749f2895d850e827dc7498c143a50238be5726911d448758f92fa249b5da141c5f21b48e9f5d226aa1951071399073536ba57207a8558a8489a0a7492d45686285319a94b4dca5bee16272a50da4c8cea122a918caf49ea0a29692cf4b1414e2518eb2e5d22ec5d1633911a2e90b9ca8c50c4d1f67a8688ccb50d9c9c4758b54d8815cba4d22654222450df23c6161d2891edc43097678a2b5b13550dd26907a0fae95da2b195e9049291f789d64f49cd2c21562214994abac5d9624889a9fd722f4bb4dba63a2e4264b52395d41a6c8ea2a17aa8a6b199fbecf12323a4fb4a942eb8285aa6cb91762f4730ff67bd8b916a4ca6e96f13ee46136b915d8da72414e93485cc14e95e9ec3e8d23a4b1508b92957a7114a4da1437a8df35f))
(br 103
(k 7 10 0x41a9c28d429111d49946a50a7748858987497c38902a751a6c4c92a1c47b53ad44a9420d6a551ac4264fa0fe7b08ccf66e91c24688f291877284820ee4b08e7bafc75222143e9cc9326e7b12a749fc749dd361cc71214968b191bc4175398c8958a87f93bcd4ab3)
(br 55
(br 73
(k 8 13 0x42e96792c6c38b9245da34ac442d72a30d611253a947d5e879a3a954156644d2742c5087659a54a35c96c3ad1a7ca4e095a5ae6167526af723292925b1a363b4b19388e842c76ef63084d9eba2267d23ab99cc6c4a96327cd87b0ec631325920a5513c4fe0a5b10a754bbbc8e8f73acfe24a4bcfd1b7785388eb447c9a32d5cc6e860a32d9054b6e73f0e23b4c74b9ad3c5c966465250f11c52a74c9cf62c42b16c58badda0b5348d13dc660a282e959c53bdc3c8d14aa649892258a14a38e88527aa59e4494992157275a542cd2ab3925428e2b10475ca8e175f)
(k 7 12 0x1ec05d8c9a4d6b51224c85cd2df6398ef3da9c2b3195ca8c4951912b275c8456bf190a14ac9d4ab3172c791bb394e2ef3952c52c6d660a52e4ee7b29c4163646c8ec9ece25e9624e731f31b0993bd2d4a25dd6b308c92ab35288da3a929448dd0c7ccb572a3af84aad4284e6b90f6a70a13ed72a323249d1b47519529d6b39fc2c508bd418b1214734b8a12f485a32b9518428e69728646a8e9f17))
(br 73
(k 8 13 0x14ebb8670b95396c93c8c7e1a2792542c6729294e3b92e7b0b14b8ee71068ae44aaccb127a16beef0f64944ad748d0edb08953b491ae88346a145e972a3af9638b87599d171789b494950a5828674aacc2554ab10b63d8794b8ce52d633bae47f1f074a65424fc7cdac3de463e523a7ddc829d22177348ceb171d2858a5428e942d32254e93dd7d7226c4d92a7b0e95c8734aa656a1ec953a44a9d3771d24a8d1254e94285b3dd7d667f)
(k 8 12 0x1fc7797a5ca6c76a5caf876a4a9b24a9711b4ba9dde2cc9ea0a9b8f9c42b289ae53647c7959a6426d0a2ecfe2145c9d27f9f83ad62971d682aee3f171de1fc848a73ebbeee17c41bbc12aa55d9febe05cd2d2777ddc29c832f9254b5574fdde069829eea5424ff5f3184554a5ce3cef05d9675f529fc7ef314679a3e0ce53cf4f7778254b14b874cccf791c7c246955994eef1f64b85997b4dc7e47a71f89289ec251993bcc59c8eee49c92bbc22495529fc4754629c97779274f5058f875c9c3ed362f54e59c1442a54ff0b09b2cdde26c970b552a12bb3fc8ebe7b)))))
(br 133
(br 147
(k 7 11 0x5ca4c9b1f24799f5b21b711413e8b58691d3c5733d172598b92cd0a16a53e3d1e166b909759a14599731f14ebd2e8b30994dad42f51f3d8fb4950ab93cc845a9a233e4b131d64887f4d850bcc264fa5083fa64858fa4c47cfb4ca6d7223a1bd0a10a7f50bed250f39692650d05669514a4b43f3983186f96942731e67b4b93f0e6a1538913ac155f62164a955988523c9c8d14947123cc75f3cd26b1)
(k 8 13 0x4654129227d7b2107f27d725bd3658cb7a6e921374b8fce425a912892d8b84dce41374b9cc7d494cbb4afa0a4e5212e5424857715f9fd8c48a0a90a6e924e53d5e8599cc53a6c9ca3c8596bbc2d52a58847c5c40850ace6f050913e9424b56a244a159a563217a494f33d2c6821175a97a508f33d23e508994f56a59a542cd722e5022cea20715cc5d430512d8b91f1da82d263ab19c88ba6c3a9ec9924a2551e12b1d4cacc27c9712a8f8bac4285364faf642eb25a0712567e4fa4cfa13f17508a327cab88ea4278cfe5b1711e50a9c4b52325588cf24a3cc8f9ccb422f394951e23d32935a8a58a39bad6a7232b5139a9a6f170aac869691c957b13))
(br 139
(br 94
(k 7 14 0x146fb0fe4fa6c5189327e361770511b5ca8d4a2148da8c3a6be69a865be46b58e98da4c24a8f908489c4388fa85829d29f4dcc457d364850a2e49b4f54627df60814288f9ca6dd31d0a55d88f13341a464e5f2cf2b68ca7d3713010506416be9b0e220d123ed5f4dcd53e2be9b0793fb4c9fa2648541adcd526eb)
(k 8 13 0xa53ac52c3414e7328df61069f24dd6b91d623ceb588259fc759764da7d7208d7594a495134da3c9909627dd61fd36b9135425d6b1498eb44c4c54a75ac4136632f8933fae50b5708324dd6247393c49c9a4b59d6934d851a7c24d3eeb1d6998eb498712653e9b5c89f0c649bad621fc972428289e9b0fb4d9d6828b5bee429f5dc7c4da263b63a09f38a5c2d9275d0e28ea83397591b1314869e26e49b4f0244cd39cbad6229475a3a6314e4dd368ea2625dd69f5d8631629311938a7c226714faec3786f12a9e8fe93a78eb9ac6c13c7f498714fa6d732d))
(br 145
(br 77
(k 8 13 0xafaae854b482c7c4761e0eb274765a245091d282cc63eb50990e9b594a779de9224e8ebb65a1e4e9475098fae427331829310feb974af47490552887c9c749db1d42566cf14a1db494b51f132ef04d1e4f62654a7f5c84949e3392223ccf3cd2c87c6d6644c39a368f87357d1f3f9ec225e2474abc4cc28f1133092244de2995aa4c3e9134c50a3a513508494fb314263e254710e99891d8f91349c14995a8898f305264a520a4ca557210a4e43ea160a1f5d3310fb82885185d31d0f14892542c4d7a9f)
(k 8 12 0x2ec89a3e255665d85da84e7090b34793e10a4cd3d2624e122cc2cdd258a4e4e24e4b2cc9f7d842ddc5a9cd0911e25a8f58967273da445050f2ed2e4181cd0949d2ab321e39a5cf60e34947c93873b59ec53cff1b498af97b3142439a3e0e6bba7a867f1323d8733f90f12d5dd3d0944ce33503dd7eee39a27194fae412a8f5991f13c972264aa3d2623c9f7d88f079254fe478efa78b1254f993a4c9f8d88292a7f0b598a1289839a26a142a7d762f5314248da7c7d8589a32d8e898cb716731492f60a5248da72bd8e8b184ddc0fb44c34b9086a3ceb5b5892d4ac9cf6a5))
(br 121
(k 7 12 0x494484719a8999edde43e3213382a6b1926b1552cc4524a14b838d04a0d84f949850a9df62668cbbd7617a2cc8fa6bed222554b272b612728d6649d62fb26a234b91f6822c72149ee6bb50c241195186f43d26b9126b516225d6a6ba5823e4e23ddf4d0972bcd57713)
(k 8 12 0x24c1471949662bd09b53d72455d684cd448536484526428cccdd66444d57b150eb9a937211da7daee26d4f1998868c6627051365888cc152623cb121489a8693a489b0d2b52c63e262ad8ff351d68d105ad87d2d4d23fa6c246962849b9cc657b1d0f259a4e28e1214659cc5099a88d27a7d0e93e94ebd0b34dc9c3e9430916a26c49537535ec4df22d45b0a7a589cd66663b5669b0b52a65ba5a361f4a74dc4e0a25a39d0d274245a94a08247a44a535d2c2f451e0c318f75f0c64f946214bd3de3cbb8e9afa4d222154b1b11fbd93762e868d851bb69629c82a26ef0614c94ee95ea6e3acf))))))
(br 146
(br 81
(k 8 13 0x11d44a446991f2151a870a0cb447a16161226b08985dbc4c69e3ed135b0e6438aa3c94e1cc2c9e51f4546bd41e6234898b9cdea0f547d1e8d43823efb47c5d36bb19e42d3b21a85c7e3a0959ec7e1243c87a16b12163cd0b2e84d46a45eab31f2488790de712041c4e61c62a917a94e122f90e6116cf488cf45d02f5039a448799e817ac2d36bd13e3e53d8ba6a24c7d89f9bc897cc5da623e3ecf53e62e874d88ba7c44d3e286f93ee2f3f1177a9667dc3e321ea456773717a2f66e9f0b325cf22f6530f0954b8ed7cc7e16b9)
(br 76
(k 8 13 0x3dbbc8ea16b907b4dad43a67e67acc7784893644c2c85bed6a27e87bec61bcd665cd2423afb1217da75721bc9092b0b24e27b518ec3d668521286893acc77ad43d9868ec24598ef4ac2e7621c2cddf0b3ce92932124750a1ec9f42c8e9d70911d2750afb5c8c323b0b1868ea16fb10b89a430911333e3a30e46136ef3ee16770957791d78a4d6a1f70f43411d49c3d0d78a54859e423b4b3ee1e47612256173d0771e442a56172159c7c5c85cbcc939731704ddbd278bba47913a51c75c6d3e877d8eb1df131e616bd)
(br 121
(br 78
(k 4 6 0x4fd8f31ae43bd762e57a1727b49885ae50b3b)
(br 83
(k 8 13 0x225dec32e41e5151fe4e6783dd1d2777cec388ef61a272d10f45d4b44e4e778a2ac4911223ed02b51de9da542456a3ed2a4d9e893ac416291204bab508a9c47f478b159a565a2272d19c25562488744dcce44e5b3b10fa58bb898458fdd36f4693d22e87ba496c4c67966953ebd4135ea0f6b53e84356a4699c71489729319e989f210f749ec235d23ca2c4494142d0273093c5c98c3dd233cf9899f5ea22c89a2572bd)
(k 8 11 0x9fb0c7c8f69304a9369a282952444a9ec4a52a812e887ba51346bd4618855c85d216859d84590b428b6c39681f6826110f35a45ea186912e485cec84a4c61cb41de749ed22f54aacc6193b1232d13fa2922753b8812242e9d406b3996f61a3e8a8d7a90f42c175ea42ccf9694ced4291349c43e4e85a141ac48c352e42cec23493c3c47c2d8689cb44a5de96877a440e28f4bc24ba16a43d17694251af54a82550e48d3487cb50d3b423dea48a3526b1)))
(br 71
(br 94
(k 6 7 0x9e8924c859ec4d8318df2748a747c917131449cc8b881898f27d7aa9c45d127c828922fb8e83ec8531246261d33121e898cf9e9c43990b8a91989a45ea9f)
(br 88
(k 7 12 0x3c93a1f7314291d0ed8592a772164769a94a4e923c485be65a0a676be442a74215de9504f3c90a938fb0c3e4ed858957790b21667a92ef3b8ef23a4ac2d0a9113a1f29d93927388f90e6954688494b86c7dde8712a2168d84e42e5b7116a95268535148b92d4761663216ef28a3a92a712e8858e69711742ce642d86538449cd27450c34b8ce42c6b39a551af5)
(k 8 13 0x2263c9150f6974abd44351d489861f2754e8c32167b4d89d216144f1269f485a6c144f1618f94dd25261d667abf0b1218bbe65a1f4134f691126c319e1ee3a07b26be586971097d9f20c6309f5269f10b909263a485c8491a2f871e9231d70b2425b1e293a287b24cfe9b8f889be45361e25529091a8b3e271d0949767a4a4899274ab3ea233d29a0c2c18c9f3e444c3dd24752d12ef189893a1f419ec5deab509b7c94e4e81d5371f1ec1f2872363e9d918f51f24288d7ab0c3e48d8fa1e2e11d45c7afb11a38be47ca148e9138bbd53ebb216748f21d421e79a5a1c7d9f285c8498a3a7aba51a10ac31d2cf0ee7a9ec8748861bb47a90952e3f1d23a84c8c388f51ea7b488cf90c2d2ab3)))
(k 8 14 0x1171723b4b958a422c49b27e8fae6268abe4275721614aa44d1485663e447512912e427df2f558c2c48491acd3647445e42b9172b14e8bd1eab14fbec918b52c62e173231624a56b1f8782a3579f95196c5c58c745896624eb1678b14f9412b64997222d2ab11168da7c8da9c5c8711e56a9b8bc3dea112526630f13a5884fad41748d44ac48d88d8a86744a9dea214235363ad3eb527eb18f875931485129f5ec5c4f84d93f3b5167e4ed394563f237d8c313f3f093a45625a91913a5bd3933ad53612e7f34c13f3f3fa6c24e9e1fc979fc9d722ba4b89b9fa3646c5393bd49089d98af4678534fa4d4f171662e643150a6ced1f232bd9088913e9d48d5598842b4d2758c4df2e9)))))
(br 141
(br 66
(br 88
(k 7 14 0x155968533b662d302b34f96a475b3b663271724de9a90a3b4313549c8d7a823df33126b21abbec2e64228661d2477a6af78e91d1e68bcc5eb0f0f549de63bc77bd63a34c9a9a6537cc4c5ca76346261a4a52e4e2474d10f913d96ce62e4fd0f91ae40de68cb5d23ee521f71d2e6729569c144867a08bbd5f32d08bcb5eb29af8a13e5293689ebd63a1424abacf520ad110f59a3e3d49547b0e930b)
(br 89
(k 7 12 0x3b49fc8cf32be49de6344a119e461f6e928c76dc42768733e3a26ca32468746a85f2262f348def1503ce32526435961879c86624c5ea2bec333c98c8e3b0f050be5399ba3e3ac8fcee6a19e91345a6126c327b3b8cc149da4e0ed8cc14a309561933710ed8cd852212a995089dc15a212e37bac9ec76430b)
(k 8 15 0x1c5314e482c6422e325d05d7b8f28920a68a629b0716893189a3c3ce324860a3e444acb219a89cc5451be4828ef11f61cd64222e43a84a1c85f29d0ef90a525da686889750a740a58cb0e0a4d5317c9f6ba3d5651ee7a91982b0c7a93b829ec242eb688f543d1f61a2f0b9e84ee0a7b0e24db0c45dea77c2c246e2988a126cfe08b9fd43814869e136c342e3ef9969231398ba163e47ccd50228ce948d847da6a859df211f67bcc63ab90715287c87dc84714fba43d94b194d8899f49888f90a6c8ca443ed2298a951211722e429d0eb8288b9848b7c9f69b23e2787137a8d72bd28630e6a8c81475f98c5df23e4d1187311867992791c6498850cc5ea1868fabc5df63bc9d91961be451a9e479def38993b4743449b9fced9da273513f90a261a2c39dc660abb)))
(br 76
(k 8 14 0x59b3c4d6bec32125293d0f6ed5cc2c5842170523a81b084d98523291ee3de2b410f79cc85724849ac15d24e4908ed2960b3b2671349e32bd0f689847566ef8683bd661f5728728c30ce21de7b232eb408599c43b4f68193a2a958491927626e1e8f8d3466ca7b23e75b0d1d828a0c349a8b348e334b21a89ce49a8eb44e33157b8712e4598b3689e43ccef08f2cc662b9c91f4364e24e9fdee2a9511f5ca8e169311242d059ca4e4f43fc8505309550f73693643cf62a44c4fa6c8b9e6a55d8872950510d93a132314a9393675c2c33c299b87d5387dad87d21d2b1d598f345c3ed7a331158b93d91a7c43e7b0b22a2541c9f46db28f79d8611946da4c7572a1)
(br 81
(br 93
(k 5 7 0xed212a19199da7c4fc44e5a8d9a95f8cbcc43936a18a71247da127126e6b17)
(k 8 14 0xd344ca527629e16f51363ccf9528f314f0b7aacc4394a4daf4233059d9e63d43793f6126f7585ae49d8f50895c94a47858b344cf51eaa520a85ae5a63d48597a1ea9f36ae4e233d0b4dce4488a51c66a6987a912912961626d1f216a13d5661268bb4c4493f3546572174e91d24d50b3d47a3a43369172529243d63285a457a26a1eb191ea8d26ebe3d6170f049ae5da7dc7c33c9f9aa3285cde962949b052d3da6859371723285cdc425da26df23d6171f9c93c1eb778b9ee1a66fa790b4f8a12729304fce50213f39448f67e3b63e4c426d2298bd4232a7d54465ef3da0a62b90f91ef753883d48ef9a689b1724d914aad0672a15e91f1f2cf27ef31369da6f0b59c5442438bd4ea52893079a165f53bd51a45d4334c79c650b0da438f2a51a64d90945ced85a55720d6f32764dc2d6697))
(br 71
(br 94
(k 6 11 0x871f69b10f455e62ed158ba16f508bbee6274923a48a55390677c741d21c49b43c5df685c9c52cc6465274988ca4ef96796b53de713)
(br 80
(k 4 7 0x9d3d445a9444d273bcc646a1c8b88d79936bb)
(br 73
(k 7 11 0x8d12a82a94294eb1ac927489089361534899867a9869626251204294a2408ac7c8e9a49ea619c88690d44e72611a261a547aba64eb507d0f29b46891a8ef721d4a0b61243db09c5214aacc19c30a956a21c4398c52a353ab1)
(k 8 12 0xcf3cc8993644c4d9e4858ae4e0beeb20aa526d2eb504ba34715290eb10d14c5e67c874a5c1da9b3aa44a5242505213aa556613e955d8415d29729471589a49f92a898a196652be49fc1444a0a26ae928f197c9358614a6b1ec5296c94a0ab120a7cacd9e4142944d9cad4848714e4d2b3069436be3ad27a4ac6171f12a1fc36a554a13e955d9175a89f0fe951175393e256e2b54092909585a5c74c9c79d84254f612a7b85acd2221f1d1225394af30749773549d4f179892914dacbcc07522448691137152845d2e6b3a98c253712525d9e8f342e1a12a5a92479969c4938f25d95506f3597c1e67b2e8e2a54ba3562f5))))
(br 121
(br 61
(k 7 11 0x2169390d77acc9d09159a942e4d641a5c5fd0f4a90f5284ba1ec31ee166f73f9de87a94d32d10f4a9155985ccf448a554a22a9ba1ee90e91f502955384c50b2634d84a52ef58bd452887ae4a553af429c77ce51558c9608292b6737cfccf0de868974e612ef9d81c52a58c249ec2e4e93)
(k 8 14 0x33c61a1e67c644b5f2454fe44d15a799f2710e25c2cd2e438fc3f966b2294fa16297294598912ccb14b94a6996846ac2a708b5a83f93c5721d66910ef458a74191743c94bbd2eb17a8a511229516a75e97413986a5ca216a973e85992ec312ea506b488c344d6a588912c4b34a89125d4a6996811a6b48895b0887c5d2d58a5c30c6b2e52e2ed0ea5098c3d2e25c9511b315d9171de4d41916a77a85c883468b945a9d7a2ec6f10e8b03d1b6724e509c294425cd24a8fe87c5c7a85d9fd4a48cb49e97a15c6d5987f5d9f5422944b8251e54e52ae4456765c843e7a829b61242e4eb3045a1c46a5ddeb1499c48984de8e94d2e1e26e28449a9e970f4fe6a276a124cf530e160b19d94d87a16f5093278a1282162b3b3a7f3b9c977090ae469394a53b58c4dde67))
(k 7 11 0x43489a4cc34ec96ab22869787c5c8a8f64566a4542beb98ad0d358b90f91bdc09b93bd426e3a93af62e13f1d2f646fb1869193530c4ce329391d9ad1c34e3b3b89859ae291096ae4b3918b94cc719da862a0e29b05ca866e98b4c98c9c4eaaa8a85ed7c4eebb378ed0e2ef908ab0e3e0d32d16a5cc7c5a91f5ca4da61335ec4c47c9348b0e321731f284ac83ed85733d0b1b0cb450af66b05))))))
(br 121
(br 147
(br 133
(k 7 10 0x25a7dd2496a5337091538a73f92d689733d0a1a48b99589fae4a19ec84bf84797261a5c939f8a767c4c4793d7c89691af56787a861cb6928f9f894ae4f5a29dab103fcf61227a9cc2446a7b21598505eb294859e0fa389cc7b08d5883e8e6f55aa3c2cb3d84a9693252554974de1290ace7e132b90f5a49494865630c5d9eace2a95)
(br 135
(k 7 10 0x1232134d22658cc459894a569a24cbd91ad44389eacd2a58b3c54d198990e58a049e94d4c5ea244b98a9418cba45891e2e4b14998628461d241f682f559858ae6a109346a7a76d2490a32bd22a98bd5174b05352ab32950a23298a948aa62a77a8b923c1e52198a2aa75e8988bd8a8a5454e644a2c4386244acd42fb)
(k 8 12 0x13b0915393a52be49512374923b79fc3e92a3d4a5b7874a82f9bfa3c107311be9e3a4fe2c51e29cb95d8a117252af49a931538bb294a79e93158bd5f7171865c87b234c37487a9434f438a711e484febb2e49d8764f6b2b34a82ec645ccf425d226194f5cba425d6653d4a877cc5453ca7a2e9646576174459768f0cf94ad4b9843e6d7695929a5d3c47a565dc5deb1319e3bc77ad4cfb2867a5d5f2be57e8e2e4b12568365959292be9bd34348a53f90e26f6114e59d052b3d2e6546561c577130599437dd352ab17a8fb08d39aec2cd2a589c44388aa352a99508952e44bd0c7d0bb4a9a4588959ebd47a9195c93f1fc27b554de9a9fbbd2a7b13f4a8a52c2cf3e51526f4d9e9c45c81fd2a7b4989550a667709)))
(br 137
(k 8 16 0x4fc98a3ccf43c4797a4fc50a628f5d96a690e221271265a24a52d7ad144b652172274bd50a4696ce487a5b290b1bc8a125a85688a561cc60a0c32454e58ca45d93b61cc61a24d3b276508cf2949fa5eab2b087d1d4d55d429dcc61212d44b0ca5c3d0990bbc4c6769195b18684cc6ae52c8929523a3829e8e29e6eb56782476f5abdcad90977d1cbd92b2eedf17478bcab74787c648483a52ed14856a1dea127eb910f51ed6a7af4ae14a5ca852d3d45d9195194e571de2f72222a8b879ea69a98b926271465f21124ca9c3886d9e8fa08f7aa327196a949d6188f22ca725a49ad41ce327aaf44fcde7788b9b49947aed1b352c65cc97b786b25aa714e5ea8d9e2433b14a24c574bd5c52d1dde4251713d2d4de932f28f13d5c8b98b85b6184491c8f08d4a92d3891e6b5aa5e7f0b)
(br 122
(k 8 11 0x1154dc28e1225ca0a873f8687f13b30d665ea362b2b2722b3394b62a4dca38c814ac312f3babbbc10b75c38b11634b5061a14a58b0cb5968811f65aa44baac67b3f94c2c504ae97aa3cc428e1651e9737263358c8a6983a1a6623535b5a2d5b161a0c2e5b0f0a14690b5e839972a312b96ad44d516a774856e1e18d1f1942c5090e07353a04a14a9feb215f96c2c1073f2f9318781c483c1d141052e9547a356221e9724c99ada8f26211ea561cd44d61e11f299fc2c528952f5423a495539fe7b17)
(br 132
(k 7 11 0x4dc55d2e5ee56ef262206573f21a0e297242a36893f256ef4a9a427b3f858ef0b92c4e6a7cfe5624294c3459cc51987829f2b9fa2e4b21eae2af294653f17b778b12ccb99fcad239da4c3ee7e22e37b191712b23a788d2648343895bbc42e421cd4f9583fddd4f91cfc438e70fb28a78ef1fede3bc7f9ca2a4b0fe87ab890c2c9f99e4153d389332b26e67c8e76a1)
(br 97
(k 7 12 0x9b9299fab30b4cd2b0a5216b33f9174dc4ce2a8bcfcef9887cc5e9e42c9923290a5485ac487a2a8ca9692852168aa324fd7b12e73958ef10d9590d2ce173f3b83f9de8cc151513f4bc2d0b3b2868590d13b42c2d0f5990b2170f047c2e7e22d0b87ac48ba1e2dad52e03ea1477975121ed2a8b04ece30d4aa5c868850e2429fc1c67e7785a1eb30912178938a9a9c885cfcee21eb14150a8f5294f2d)
(k 8 13 0x1353bc68a7a78c2ca2ab22c50550e729184ac2cef94c3412b494367f1513377a6f1903d9f323829192352386a2a3ed7729651a34ad9f67b87891c351945450853be65b175d88ba2a3ccf4a30fa50c157a4149c91a77c35633122a262bd8b82fc5c8bcd69e04e92f0591a2f3503b43f7d9664bcae770b1179a8274ed95cee166f9f858cc48a9318c89fc8616bd1318aa52a1a162f6334987898ce44ea9b211162844992e4ad1669b28b322d622f45ecc44b93fd1a673b3dc8c4a519486930f252908a0c85299dc2ddeb9))))))
(br 116
(br 130
(br 140
(k 5 7 0x30df64ce273f0a14ecbd89cdc24d6a26d3310e33d37395ec5c2f6da8e811e7d9fad5871f)
(k 8 12 0xb39fc8d17096a556b1f1318bbac45d2a09f8ba562624c751161495f116558ea552225b177587c9f44b62eeb5a8873ad6627687a4c1ed2d879578fc8c438a39682fcec0fd2e1bd472d42a3e1d69dcc4878ff2b47d27175cb4c8982456a998b927c3eb0df72311e67847d3d3f139f8932ae12b6d9d93d96ae42732d34926b51819e931af850cf49cc4d31a8af62e5145ea1b1d19e2d647132922d65a5445189d3ddad7b318791727c98b0c1e92b1d1a65d117afa742e6466185f3e53ebb0c3aba627c92e30d3b4c4f6b50f19893d186da08538cc6a2bd8fa6c27afb1d73791833e96454e33725a99cfe26136bd1263ac7f2629b5e87d5ca7c5b65a4b5d621572b109f24c85ab8b6ac65ac38b89faf42ecfa2ecbd4dc4c5aa5a48d7a157388fe9f3eae44c56a58b0e3f35))
(br 124
(k 8 13 0x2db2324661c9c27e9f28c9b1c6da30d9155c61dfd071f1359184866ab93e89b0679da7c935380fb4747a4c26d7a918679da7d6a1d626d7acf998b5047d633536d344ee6a8cc7587130ea23b2113ea15d88ea1c751274399e3aa44939ee8d59891829c9c7f48e04429232453b5110a4ee3a0d73b4ec8573150468873f93138a24309121850a9b042cf4874da8c235ea09d191fd36a7136ae9433989b9c84da3e4ea15e8a8c54a789d9be7ed329e9fc9c27eb623e2fa1449a74d29b13b69931a88fb22c4f93a938aeae2aa8b3ec2634fa8daca629c9d142d326cce3ec1b49d8aa4e8b09f9fa6e867f5c81169f53d5d4325a484c250ce626e726709b234499fe621375b9684cdea611ea918ca3d6a1b45ca742b68f93aa248a34999a693c74c38bfaaf27adcb56317)
(br 139
(k 8 17 0x112a0ad46992d24d1ab11724c5370f053cb4aaa5a42c8448c8546a3b3513f5e96b198984ed8689868a6835917433fae62af7036d0d724cc4ceab274742456a1e24ba556219e99d453693cb449ca616213f7314697b0cb6b6b8cd44fd275e96b198980fc8f4bad4a184ba2d2993ac61a09f162631e68650c79ad839d0ed68b12d5c88f5a893cb53158cac8ca6250c38a3d6a5ca6e1ef50f1263154684a413f4349dea8f93950c54db4d1f41a49f5362a9d23e2731f0a350ed73b8ac757230c9f186484694fc7c465314684f4f19fca49ecc53ef55a823662f50eb69a1e4ee4f1d588a3274534641291a67e6d22433bad1a1ce324a4890be449a444c65369f21e3ac9b4664293a1d7afb)
(k 8 13 0x27cb32c5270186a240a9c28e66b189bd48f91f24e146cf4daf61e1429509546ac429e7ea39392c5619a9a64ccc38cc4c5389b15d5ed4d3e29c89136a112a53a8229c3ca5666b30f6a187b93ac59f0f7a87ab0d1f4550f14b5e93b5895b4684cb0e2b3513e14f1361c65ee11f1233b8a9151122c4a750d6b2df4998d1e1e9f23e26a29d1b3707f9dc9d1f8ab0df71d093ad4b189889a345897b270a1a6349598bd24d1314594cc56a4f515475729b8792116b90cd44f91f191725984ebacb3688b361c542d71346c3dee18626e3a9f13b4f91f26ca18e93ab90671de924fe7650acc8f94227c55edb1f5a88f55d665ec65f723))))
(k 8 12 0x4eccf14a277053dcfb5cc5c33d3b89884d1c3ecf58e9db3b8f8892f47c92aa526224e121bdf6b98bb4c2127cc7d1354d3e1f3133dc7cc7e7614a58c2513678f927643c245d97aa50a1829ee47ca110e4fcedf6b98b9c45e8ed1b9326891d3d5093e450af5136787dae4bb0a17cc7c8f33e2e9b1323a8a1849ea4fc9dc7d4a21a4eda2a558853bd57a22a2ab139ba7c23a82a7b19238a7425ea7dcfc78a8e4ed660daed4b8ed9fc7d730b)))))))))
(br 103
(br 147
(br 88
(br 77
(k 8 13 0x1a4750f54587898d2e3f0394590f12e25d16ff34892a2deb4305b7cc6d0709d2a4e60d25729d1629ca28d24ac95094bbcc222eb43e868d894856f504b7ad0d1b4584bd0ca9798a9839c422677ab7114e830c5c6f4885162e9d18a11c3c6474588aa4e644477b45092264b63644c3aaac7fd6e231701c51a4e96e8a09a7548a43254b9252940e34508dea434d27515b889429d45a3c1a49f8c677a5c7a8d273153091a675cccc224427a7427a5cde1ea97539ec1170d0e61d67337936220971ce866f0c68b7a81cd2b11097389573cbd4479060b2f503b0d459a54a25d1ac1)
(br 85
(k 7 12 0x1744ac451e18d828b1424a8f623cbe1ea8f60bac107118192d0f225ca3eb4f61de33a2c9747c4425d12c10f7077f89709518d1e23d1d4351711075a151ec17a9a42228f2ccea23cca262a705396a634ba3c9a44445acca7916838a697477c76228f4a8851ed1d1177a8a1c460608592c465a2563a5d1b51291)
(br 89
(k 6 9 0x12a3da144688d23dfe52aa4848174e6e905b39a3d4e9125a11247a4453a94b611e5548f37a5423c6ea534836bcc4486d4a8e2e950852a3c4a97c1cd2a254be38a1c438a17a99d0a8b)
(br 83
(k 7 12 0x434f94947c9fee910b4186345ce63d848ba4749b4a52d8970f23a4da8b1fc4442c8b60845a1cf70306d4188d29516a10b63a84f16d4a818979e618d1f0b398999cc398ceb50c6973d8b51e45f11798828974319d48d74a224788c0e28d14a757496c52a8516f5)
(k 8 15 0x428f68722273216758c11ea71215164943ae368b2d4f63a4428ff2371f0dae93ccd28b1252d4d20d29d439ec1219ba9f11349ea8ba067329a5450cf33982147f9b5166921c9088b749e67329a241c40aa6d4a8e25345887c243a672849a4f6a10b64945b247217f8ff7583a8deef529254244a90926a44f6244eb0912696c0e2b54585062e45c961644dd6f512534509c78533ad214590d236f18bc44e68f1d2458e9758691fe4388b3454a48ba445b06ae1a448985092d4f60b6710b621711759a444616730953a4ba2549a91479114ed2b2129598c439227b0912956a84c2c4254a7786d38e0de683)))))
(br 89
(br 69
(k 8 13 0x790cf0b3bc33a17031fe21da242d2f10a0fa913c5ea9547c948e847bd503ae829f06ab4dd2377877d0ca18ce851de3e4f54aa3e963fc49a86ef9083c95d85bd485c0ca094e2af0d53eb6a5bbe5f110f24750e55d0a2133d4bcf61e44292a6f85887254ef91c6c7a94a26c4d976423d5210917acf45ecdc34bbc4c95c7a94a49a9cf223ca129c7a99d2a10f5492a4844ac3d0a5d26f3911153d090e3413488546a5f2343bcc3d8fe24af347869244ce1cd4e25f1d3fca1a9695bccac8cf0b2167c8f52949179896d45297f8a6ba0797a97b1eb4b79c3c4ad7a06f6f7ac2c7a892c3d0dab9374344acae5aff2a84d9e2295eb0f14e88bfe6248c3f9230b2821be16f30fe42d3648be636e9)
(br 84
(k 7 10 0x23c3888896c853e90368a44629a23c477a1a3e663079ea5e79132a29224bcf34ac9621f0746c1c60e215e67f4d8628fa6921479a845087d2850b3d4bcf68707b3e88ac1c9ec95117f8692654a10e852653695)
(k 8 15 0x445364a8953dc1c8da228f0954ccde53ba43c5117a8e92d8f55ea64424ce424431b50e20f094961e11e471093e99c2853b3d87b4da1e668525e3e5d225e3e5d25bb983ca4c4c8ec1e5265ba58838f29321e461ec83a9c3c956063889e35b2bb0b3d90e6787842e5e1370714e4cc2dd210c5599c538fa5f0fa5b3c8a74aa3c254fa595323d6127b061264f6876991b25446d0e156853dcbe064849b24274ccc1ec614386190c243890a11c874685b26cab2eb443cd2f3c92a7d3f89d90ed1424950888b5d23d45b47a9c9788574885a3c7b3c92312c7b43a642647b1b846ba48e2363d8bcae9b39a443cd2242d1e23d321764211e0e27d2454e1fd4b0714ef312f7aa64f21a5033d447cf33da452ab5)))
(br 85
(br 74
(k 8 13 0xf25f1425745a94eb16a428f128516f512249848be4ff428ff12252d162452e6305d489e2d37a8a91ea8b0ce854cc943d441c0cce1dab1a063b4627b0554887d7a99d2ecb1ea1fe1f4a14899e0623c7d0478dcfaa9275d6434338deeb0a12b8dea50791f47e508c50d3213781a4baffa5a3c475677a94212321379ec3fcf53485719cfa854587d04dce70629c627b122314de42c6f19c63a5a3c22e59348f13e9361f51e854bc443b5220fa32d4291819671f353246142914863aef1228ec0da707)
(br 60
(k 8 12 0x8521b0308b4794ef525209a7d0b23ea6c4d89cc2d2f3fa3dea1f4a50a93ea3c9b869211133ec3421b2f9893544e72f544b0426c677884dc347ac3c979e30b0997a95c673f80da7d43e7af11a286bbc479363c4913ea964e626f54b8489fc3e8f71381b2c2ba7ccbcfa08b979f4478a71128b3be5f1d7a90323c2269d3ea65a2264a51de8190399c4d2186c4410a5b76911215a609b8698a44d9c48a5f532b62447d978304f13ec343eb167aef3f8911f288c4e0707)
(br 137
(k 8 13 0x13a7b16a54a3c1427aa451e112913db4c0ae912a41f46d2052254b4d1e2649d0fa4ea44f65b060a3dd623c99088a1f093da74fa20c135ea8f0f6296c1444eaa109d2d82d269967d4899c16cc13e91126ca73d860bd42c89136c451e2227d22436902f565a5c47826e227b0912a6222452b4fc6e8f6983d9bc838918892d7a85a922f575a3cb629c27606831d68f338a70a7889ec969ea3bcf588a3c95a2e7683e94e5b1ee06cb4b97450883979034bc4dc95093d8448759296a7b0838ba4b2f6092b45d0f3b43dc0d964f)
(k 8 11 0x1ec3e9a2449fc8b11e344fa41c47d2c8544bc430498a151208b88c95313ec0c4c6b6a48368ff0d7788929c7f21a8381a94059215131181bac315061174b0f63fa15121ec3bd828b53892c2c57622ef21631516494ff1747bd450889314a13d877a743bd42916584c5fe891d6aaa850d6088f11e49616eb0424fecb68842a224719688a3d129103b5433f87b4ba75962749911e918884ec944253ac542a6cbb21))))
(br 90
(k 8 13 0x789eb0b0e60e6992a4f3090f5399d7130cb3e94a54a4219c609f4892724c8d1548fa8f3c881bac1038eb04f13683c63a3d9ce1af54aa4c65a064654a0cb3cd167d4c48f7a865a46420f547b4c409f21ea81859cc3d4ce23da624442d7a3b5963bdea8f3997442d822cf0b79879a16736593e262427c9033e4fb3109340e124752148b441967b8488ea4c8d3e8c152c3452eae52e5e45cb0ca5962168791e8b2127379bd4f224cff073658de910ce3d82d65887a2c737986f32e1a34d1ef54aa9c20c89488ba2167987e5b1e6759961f5831c87c9f522539cc79a0c3d87b7980faf3858d25b0d2488fa7b6593c2051e629194941ee9a3167af53884a6c73d1072d3e976263ac304fa8b1e6731821a5166f0d23e879b2ce63cc85b2d06810f53984d46cfa0aacb1e618e3e4d4883113af3349ed2a97)
(br 94
(br 83
(k 8 13 0x49c3c21e7d7a99c1ed0e1f49922642e7e778dc4c8413a5126da283d9366f10e350dc439b66621689909cc0509ed0f03262196323cc3ce32990f920a668f3e9ce26a90f607b32ca92da1e063389b242205218c87b98a2445e1632c7b4d887d654331ba4e69d081294262894dc84ba3cc20cc6f91e2a51333ce220f40f52f2dd5c555371f94345858a1096c198c3e912a587bd423e1626cf3c1bfdd222e3988952ba42228e8ba635286305d31a948d7a9f4f2197033fc97c3d0e8b)
(k 8 12 0x5050b26648916f512289813cfe7d7490320610cbc478ef83a071d113608e247be50e20e5091e8754883ba441dd21423787f34cfa873a467410f274916207111f48ba78a11e4e922c459f6823a4791d2218bcbc40e329e83eb2c8f7a81f48945bd507748f31d52a4c659333b4f623c4f276265053323647c5c23cde9d0cb2b9113d4f91ba2dd23bd55134768de9d22d0e2971b23d0f3fc4cd0f699554f4ff0721e34e0e3ae1646c23eeed31e68d917479cdf313548f513a10c74152714c8ef46cfa4595c0e26f1f4fe3993a4743ccbf0f08f2b90eff1070b45ba44a6668bc4d4a9b))
(br 96
(br 82
(k 8 12 0x18d0b39916f50cb12a7f244e62167f418659f465a54a11968bc3d1697081c351d4a87aa06954591d11195907749f45090d40d2a8ba78758cb87bd50710f4ac0e8225423dd23c92af540e2e930953f9d619650d1485bac7f458398e91bd144a8a11a5167f3ae9e3d4508e23fc30c1cfa8723e2c8269fd4543cfa9510b3fd164a4fae9a082af0d43dea7fba4658ffa1a36951d7138b8ff0ff254ae43a2c196952b91e7327a1a5163d52a7f99a6c8786310b41a44658cb8bc3d2e40ccb42c4a90b388cb42ef6911974513665ccce60e9228ae632223cd969b42d16a7)
(k 8 13 0x19c3d46f21e7b4da5c43d0e3da2c1746e0cc37998cb24e4217447935227311643849a06672068b4887a9bc2e8378e52a991fe217454cdea8908e21d1e24dd291399b440c3cc6e176663a4daf53983d92a7322d0e0ce3b52e9306365a167313187a2d22751060de7b20c037a54ab0318cf70f3387b106910f64dc3d2e2541d49a18d961e52624cb6b2ef6911363d895264756591744d274509a40d97333988314b2823dcc61e4198c7f8251d5ea489427110e9b459f44a84a94e7b87a660f6514e6a71961ee1e973e89552c266734a90ea77f9d628418c710e28521a929a50e43c7313d7cbae267d13d2e85922e5a5161a2527321c58e527b3ea5536a9))
(k 7 12 0x44c913ac2647b2f8cb4e4993f8ae23c57a587b0f65f0f61ec7a574a8cb1d4991ec8b97c39a3e2623c991323b0f346d0a3acf64f09579a2d0e9b20e1b8fe339423891e43c7f3ad2a1a23fa6cf241cf31d63ac672f0ed428eb47845a748793984bb5e66908b4e90776be50e93216227933daaea18a14787f244eb23e50a3e3644e223ad4b1d63da5454c7b81c4d9697)))))))
(br 75
(br 90
(br 62
(k 8 15 0x11b45d3b1ce120e7097892922eef7590b7a87b21a8d8ab87c748e91d7893f7ac2ec606aef49b2c7a82466f25849a2f31297a8f5a5842cf9378f6cb077609e6ff1f2eb27a216cb3ce52f5be80bb0b9e89a216cb3ce52f50ff7aa364a468a1eeb06b1ccde3da45964a5831db1a548f877927311613893d98c2437a5243c9398bad9623eff79c14969517aa362a5092523163b032a2b0bd492be59612b0b4c5193e481a527c87ca36c649c744a87ccfd0392a0d824250f1264967e87cd436c6de713)
(br 72
(k 7 13 0x318b6f52e8a4cf43ae167fcb49a8f0eb8b8f51761e85827a6b2ebd4349da27e42e526b23cbb1d4a90b426423e4c503981a348c8718188ec65eb6111a3d6eb2589b2c4b53d2688cc4ce23b5120d65d0bb1d4ab04226262a4d60ba6b4a88ea5582315324142e8319c44a9ec9b1f216cb47c6c7a9fe4243192af50952e9da3b6cf13358cb089cfcbaf54793b21687a37133fe3ef3)
(br 82
(k 7 11 0xc10a70c28f0d69a1b4759cb441fcda4251a0f3b6a34b6c74779e63bcf3a4cf6321e6a3041b2cd6799ff3d2361cd97050cb46d1e45d1b13869c46087110b41a8d13658519b42ea3484842e1ac158919898734246d519c51ef5)
(br 57
(k 8 11 0x49481b2c40d463e59624c38b2c99b68e43e54658d044a91e7b0ee538c529e7610d538a70f6a3b16724764aa381851cfc8e8f6d1075208391eca2c5089b1489c35321daa3175027165c247c93f40d0f8e835cfd0f9189eb2e2e18a47a8c47ac442e7e28e061fe1e95a091916240c2d4e23ca70b247a54f6f50f59f854cc50d818176269927e29e06a39293b11d7ad2c0a6b128d1253d2b03608224b72d21a87bd5e6ff)
(k 8 11 0x41884c7c9a1127120495cddea49862a4e362250324c47e0685d2c3d63a96c4e4aa309594a263d48ec64e24144165289a048c91d7a9c6a211b1d425a20d63aa248323a71113050891e91d38c4e62cb2768991a134f310322e0f9d84d1ba8c65946609631344885c7d392321c4d686b2c4e61a89bcd2a11a409a2951199c91d92a246890622725448d14a889bd509119a891d98c14e2cb7589ca2449616830ef41bcc7aa1a43c8e9166215d1d90b05fe69)))))
(br 85
(br 62
(k 8 13 0x1231325a1d72d11369bd52a8f14b07787d8c6e9d90f2964a61e175373d3c82a936f52963160687878c2d0313662c3ec71d4a877cc445d0f98c249b82881a7e5b1f23090368d14911eb0f89b2c43cee2630f21e165373d3c825b254e4821fea924b3fa296c9109b92c3e26c11de15d1d989ea4ed0f10aeb136339036591f4b4a8346734b18b032cea3a128196c51ec645d09368ff2ceefa58a3b2c7b81d1481a443da2e2067ba3bae260da55d0f4dcaf650f69f82c4425b1743d3622e9b7a82565b170a57ac3dd625a45e3a9b11e7f0764ab15fe1a64fcb7452450f25aeb8986293f85bfc4fd1f1714b4fc5ba29224b5d7132561c8254eeff3d58a1ed3632cff0fb1865c2ca59a7131fc9118a3149b94f0b7fa264dc3c14d372684c9de263452aeb3c91718a3fc3d26e9)
(br 77
(k 7 10 0x3b9ea750d68512a7791d7c815df27ac4e961678ed0c84c8c8992af587b2c254f629cba23c4a9765a495172ae3da9dea4fc8e91729dea29d1782c3d9613a8ec950ae927691921246268b859e26cb2268f21285a58a3c8c4790b177591729c7ab2c494c285121abace9b9671eb432c75ba39ee1f110fe16432cdee93c9173b50ac1)
(k 8 12 0x3aac51d7494614d328924a428b2314378cf254454618b2d1a27aa231d74a540ba894281de5d42a256243c51a1e5545c8c86d779a66f08f53c6e8b4a84e888a75d251a242162207b29c44b24744b62ed326e8ec2dd295226928a91d28aa562e8f758e91528f11d4285d1d582092c2e22e94ea2445d2551890c948b0eb3d91eef2a622282774351d74a55fe690f51fee93a86d0791d54e4d04d214c6e93451e22e5d3b423d4e2e9193e5da75119538689ad966d448670cb8e9bc689da217136585d889ac3d4ba9199629e228f119969238eba52a910e94ec6e45e2632ce9688c11eacb10b3a8859dc593cba54e20a51b4445d462131189bd48b9d689875c2dfee9478ff3bc8bbac3ca8c1de06206d145ddecb1118687921e91a32778eba52aa5)))
(br 96
(br 82
(k 8 14 0x42cff10f8e8f4254e28d11a1c5463f89b136ff879348d8872a4b62171b3f82b8d2e907ac2cff7490e5b1fc21c9b7a9fe26c1e52a6b8e9e30fa09f432c8351cff2d8cb0ff2ca561e8b0773bdea4f4f53e9134788744d42992168d9032069487d23e173f3fcb6018e172d3a8e938934239d25d4887faa6570794dac50b216216f54d83b917437fd061ea710f3a61a42d2d0cb55c9111e7f232a385cfc48d114dc3dea435de15150d373f1164dc3dfe3d43e9433112a89c660717)
(k 8 14 0x4842064223a7fa426f2a67b87a6c2e8570e64d40a444845b7f839c2d3d10b398c65d3b522752267f89b8d8ff1fe891263d8ee449321264fa2c4cb611d44df27f8cb85cfc399970310b8ea271b488f53fc8cc4c46cde3da6e1e7d010d36693881cdda9b448768768ba3e7122e0d69b76a249e42c8121c96bd48591aff3a88697445df2445fe43d1f28292cfd177a9bc1c45d37a44216f510b7aa9e7e29c469be0614c8d1d47a9be2e734aa8c789e626c435033b457e4af90f39f8f98dd14b6232f3879f62614543e26a59f48d0ea458fa957faa47a85a8d83ba229b21e421fe1ad0d1171f7aa6e1e08f26c2c9b1bd224f444c29dea478588754cb4ea21e22dfe89244874285b21c9106f448879bc3896e3e21a879bc8b3ba6d1ab1))
(br 88
(br 121
(k 7 12 0x23e4f4ac5486921dde2267fb447a88d68943093592110f2b0ef439ff23459212273785d2c56cada6e261fe1532d89c145291348d362269b18c35a202d9dc6d1368368cec85936f512142cd24da86133f1ea7f844d1496d7d434687b29c45a269554943274278d129cf6234e3690a73d83ba9d092e8c5364b50985c3c088c355257e5a9b9883bd36d14962627677b4485a86131b)
(br 116
(br 164
(k 7 12 0x18a5c6d230bfcf108da52eb8591d3ae3e3adfe1dc8d91e9b10a873d42ca96ba1fe613c6828b046985398e93526e0ad11137c93f43d0b7a82392b51cef0f256075a2985373f7fc944fd0f476168d887a54185ea3ba34309d5361b44161e36a547a9d4e60ba9b46c19dea3bc2d22a7)
(br 190
(k 7 12 0x136958fc2c88c3c8fbe43463f0507142d0f82bac889a2495f31323a8682351d53cfd458592589829eb64ac751187bd4398868a7a2d25348e639139348e67185829c8b2ea5407b6d969d48fa75361b4d14958a1257acfc2170e4acb51aff)
(k 8 13 0x43dea7f835a16f5929bc86a0ad10f54d90b234b6a71fe3c61e8b07aa544d9fe888f93fe5a7ac94de44c9b1579f838d5e1eff6881c5370f3fd160a39fc4d1b2264dc3d4e11153a44879f21a60a9b1115393f8b8a7245f313135959397cbac47c95a0dd626d5714f2d9f90d28b2d87bfc0f98bbae5a45d1342d2b216a79f92d4945a6868b29e1ef5d88ac4de3e0d634bac7396885bae3646e4a13669237871375b0914793725308438e6c52349a92d47537056887ac7cff16c439fe6d1058d9059c83e63f394a9063fd059bbac3d64a2365d1ed2a184e30f4584dbe488a5aff1174d93f85bd54f63)))
(br 136
(k 8 13 0x21c892441e536a514e494a10dec59688b8e6a7869d46892d62853bfe1a6d0e648875a1f1d164349342450f92837539752a29c7ac2492cb4899fe7ac34ea3fc509bd0929c62875a371d77b44da20c3acc29b0c221a614d898c24d2a10ba26c823fd2534a553a7b036a854a3150e142872947a1ea893484c4d248a24c512d528eb4b50ea1ad8ef0d248a244c54a3ad2d43a84c5818574743adde871fe0eb29a2c838f925174d6692452a852563bc2d89b90a747c9ff1d4b69622f2d1a222d0a3452b1d1366892a9d7582553a86c7c75a6286c5c4761286bbe368f)
(k 8 13 0x1c4284c57594a44c409c4de18b2d4f478c348b1720610ea2c7c474e7036291d1b50d50c24a709a36852c351707362c7606d11223e51f0e614d1253bd4224e643c0d1a0894f44da350d8b9146f2067aa9cea122894284da17174ac22691958ff22e34dad5b4dcfc11af584884a26ef85d2d1f250a184889788a17c8a7244872960614e928d31721252922514a5244b634c7c388779d43da7536212eb52a851e1ad5b1096294c951054a9a40db0547542a51124aa4414e12358ef13a8ec25424aa1d0b1b))))
(k 7 13 0x14687a16f140c3f946f90495daa38182e8facb1daa37cbac1cc4a4e2789f49165a2207d9eb2cf2222994383c8e25d048cad1f38843c7e72ed13976c35470927a52d1e1367683fd3c8a7521c99518871ec4cd2e22ff081d141023dbe53d3ebac7ca8e7224d7f21e2d99c1ae06969267b07b21ce248a8c96a3c819f2cb92903212ed3e63621c969f4439363e8ff46d032dd1496a8c3ea462313)))))
(br 83
(br 81
(br 77
(k 6 10 0xf11e2f50b243486d16223a50d22dea7521a6591d11737a1f0d7ab047f8a99888d204799642c9c6322643c4b222e3d38a340e6789d4823fd312c8752aa05d226498a05eabd)
(k 8 13 0xd31122cee62908e3c51a698fc2c5d23061a23566551624488b8bd81d4c4f46cc481840cdb1d22a47607138c94b4548e943038586987984916479d42fa35663a43c51af558a4438850c4d520892790d81c64da1131c61aa934c6d1e2509ea22683a4b5110f5bca998cd6068d588155ea7b04d819ea6d1422a5fe2628d34dea7559840d431d1f23a63a40dfe4c5ea8d2621d4ff50aa42a5f241d0f8192f43d037a90743c49c0e3b195ea1c848bd7a8ffa190309d81a1f1d2441963da04daf516b09081a663a22e89d5489a0640e2f3b7aa125517a3cdea48a12718c8752441da935ac2416e763dbfd520da379631d089aa895148b340c60962aecfc44d54aa17b3f1175eba42d4b19fc3502f5020672f52f67e2869fc352581bfc4091e5886d59c261673))
(br 69
(k 8 15 0x21af121f0508298e1e21e635e8b13bd83032362c61ef31966990d8d860bc4609965048d5ebce1e9b1a61358dc4443616c123de209531b06067783e99c4161e85acc368eeb11428f216c120640d82cb4889a9df1b02798d2f3bcb669c0c749830f438448e2bd21e85816df26342e36c14dc7420448966e94de16135258abb04cb4dc5e6645d190a197c2cef10d18cb6cb819113cc6593542de67326a6993134ce78b2166990b34f020da3ea34d3528d32166997c699ccf3631170c6c1658bd79a6e1ef50da3e93a0a19bc6c7a94249c3de624a5b162f52851e0638dcdc58ce70f65c24c38654195623ac108f1e63ae91524dc469626e7b438ab03f19e96c18190b2a4a18f5408a926e62c104dd754b1370d136893085e88c859367739ba4469420f6a90ae58a6c4561a8d3bbce1eff)
(br 105
(k 7 12 0x2628ba3a2d94249c6d0b2229b067488f514a53122673c885bd4788e69159836c745d58ba43ba421ddd2439522542da16f53c8a51033ea444760e7a8f13d5d27955a641ccc6859ea0e71b2d8a5236933d56a1f5071113e9e42d94216cf578a45568f)
(br 129
(k 8 15 0x1bd6a0deab48b2c21ef53bd0b3c88310643c74418fa43c4c32cfa2f90ef536846e271942d22c12624bc953fc658ef113353dc4c43cf6a909989a1626b1331a74fa0f255a6420e16c1156cb4899c5a8658cb46926b52754a2a47f8cb7a8f5979e424c3da24c61b6322249977865cc449b056a0f6633bcb54e84c9ed5313414fa23a7b0ec77889c64dac110f424ff3daa50e156cb041e3b138cb0459a65225b0b624c9d16b073d843a4446e324653abd4c843cc6892a40e2a53d5124bc8cc4d223d52ab5658cb16a4c9ec4990e24c87bb84651313152872c9622267d24407b3ecd62658a2453e3627a1ee65b2362441ecab674a8449230b589bc16a891ea448d66212aa53fcb21227a9e431a3313216953ed2c85a0d8273)
(k 8 15 0x48acc44ddec122e226f99f8b7cdd171397c9e33f5ab2c7c931528f910b74a74b58e8548b527632f916b0589af424477ad46096b73238528909229b8eb044aad4de930931ec3cc2dde51cb32162d60e42cbd21311c3bbc6e24460bbc4bee717278f942c3e4c685ad4449328294a1f2549f536bd1823e49e939f96c499133e842e7e8bb2c932c442e961274b16e12b34899c3d8ab488b508155a443d9567d898770a93e9edfe0ce28bd4ed3fc858989f536f10f31509b42d82389961f4cb1c6ba174cb1635d3089b42de209b3aaacb38aa444d8631969b55a74849da1edfea92d8670f526616b310d4a9661e713216ff5eaa426dd242c414f69b44a7449844af49379848c24f1216f565ad4e70f)))))
(br 67
(br 89
(br 69
(k 8 12 0x2144460a87a8c4dca1215e71b1469b8e910af32f9dea50d397a3e28d1b40c8dc161e25f03416ce40c498f71110f7887b4bd1b81a64a98f6a3a383ca3ef9237059bc743cd42434498ee4a43c87d5c87a4747051ce48dc8d0b372f836c7c81c948e8fb112ae48e8e214a19bc6c8da1ef3388444a19bc6ddf091258f90369899c7cde34e460faa0a123cd2aa513626cbe7987bd43bd114c8a1235d251cef082cce6e12a5d1ce1f113a4f62850f2565f0762895271518bdc3de6ff)
(br 81
(k 8 13 0x81a0e993b6771d21e1a4a19bc244946f4debe2395217da61a276d2c6f0df5f2064724ad39890d20f1d3fd5b20e34dff3707142c94aa43c56e62549c487ddc87d5c7fa1e4660b379592c3892521e710ddda0666910a388e944421662f334c3da24c91b17c50cdd2524a494976f0a512519a349a2fcb4de9b09a0e32902bb4c824d1a6377690f20e2be87a36071d0f39ba1f09688428e48917a42954508f140c69a6f398ec6d327b)
(k 8 14 0x5ea94a13a405088cfb0738a6c284a6234389dea1309ec07ede1ea108c6949ec9e20f2d1ea7d20e8d90eae2124a87d52c6c83827c1cfa9b14214233309ecfe4ac4a8614c9ec1f52a4c9acda1424a98c26e6684a94849ff2987a14528ef4ca5618a38a64f620e8d9f536791da4c82665ed34ac9618a674ac4249983a56d3097a76674c8389a687d2e0f03042bb481a663a1c462a1462a66131b3586d0858da0e79884c6c36ed033284f50db094f98487942d10353bc71698e6993da441fe0e25e58c4606798f30f33f8ee429f43890a222ef699a29b9888891169a0641d031bccc215da46a442153d41636819fc0fa858da0e8889bc1dda1fde70f848429373dc1c1ee2206f3326e0ed322279c3c4347d88c0dfea9)))
(br 88
(k 7 13 0x10327a848f18a5487107618a4d235d6a12780ee8e9bcae4a53027a35421397593d8a6f013e12c50e2a97991175892925a8c74a981b444288d06e7150a2c3b87b4794210aa3085629431b1463d8d642481c763725298850e675a3ca1308eb6886b07142a85169f0a911b3a51e9d758a903c9a4c27b6983489ed11e22733741c0d24d96d9c9e6f51834b044a8e2f30791a4761a4be38a8d169b)
(br 96
(k 8 12 0x11b43ced27a2a45a6c7a919819f293023c647f0432f083a1f4153e6a207418cc75261feeb07d8387abc52a46c9e7f23679a2d36a50899d5424352a2627f9fc4c5de45c6c3ccfa7fa270f11f23d1b7cbad36a91122256b468869c4468eaa101b4690236a25da46415cca9b11d434f536a24a14c84091a71119236568f0bd8187120ced27a8427a6cde4341d6651c51aa104f3c4ca528749042b9947146a6d16a3)
(br 94
(br 81
(k 8 12 0x1134ca62f50ed89be41ee27070548ee56495d6ff1071eb034c829cdd1620b3724c8399cdecb08fc0d074690740e321eb130e6ff62a0c20f19b383c63a7f871196ce3b4c883a1e41e662764a20440dbd2db393cde0e274ccc82c6c2ec3c20a69b594b43d2d2a6a71f45a6c958b7cacde4adda8f0f59587cd9c9e11965c56061f24f19626c0e82207311a5611243fe5627a06717689cbfd151ea8cc0d3214c650cb370ca8291d81b2c7f84922a551b9c516a1)
(k 8 14 0x1129920e888865e23c898e876a746587176a44818427ca2d4228552930f63b46f4e87111b47e0acb459072149d11d3d5968b5283ec447b08523df31b0712644152534a327d69898a473343cff0754a6c2229d8e9ea12254a847ab140e627d1e2609165a2606839eb2530846da623ce7133adda1430308e3c8c523d22f54c846d368503fa6e6221ed38991b285d6a93e91126e919c431a3e43deac5105918f91d3058da6c1ee6e0eb91c15036587a9034170237103659d26338a85169f))
(k 7 11 0x11135c3c1ec8f3488f428ed50c6c398489eda687c4c87889c3c44e1f071e23ad0945c6d0a3cd323fc7fbad1e0dc7f236eb3da6c237093ad2f19876a142d9d68f10987bccd21169d23683bb5f293075934d23b4533a8b38ec344d24f05f34a2d3607995a14849da4d478269744a6267f93927255256b088b174759ec6e12ed083bb4f38492b7fc34e2a3)))))
(br 131
(br 77
(br 81
(k 8 12 0xc1152a10de54b2c0dd6f34d0f2f8bd32cfe109999fece3b052d3398a26bd14246b05da43cb121e998b64553320af45e9976f3781ae9699899cecfeed26652d33b794b4eca5bb49dcce5a6fb393c0dc9a4687b21e7f23dda0dca54c87f1e2bd26ea11255edbc46c798e88d28662c7a3e4de77430ff9ba4a1e4694acb4deb301b97c7f3a8371fcadaa629452a266f9dccc50e629dc6c989fe6989941d5d7a276372767f26f1b0ff47907576091f04f379a427a856317)
(br 105
(k 8 13 0x12516eae3fce4a5cb41dc6f4a84b4c27b588b12731182ccc998de1bd1e2ad33210e225aab42855962928911e6667b2de8f0795996271378f90f6ef1e42cc839995353c5eccddf053a4fb310a50f64cdf2a95e899dbc99949c38dd0f5580ee61999ec7158c4c244d6898829fd4a0fe254fb4126525598a49e4915bca19214b6467f43d5611b494f6389bd631d0ff47e7a8991f27a7948566243570fb11558a11c56309)
(k 8 12 0x30682e907b5995610a214eeab4e8a560891a5488c1552ff0304faef969961826f9091507b55a74444faa9828831674974cc48b8b390c247784f266c154842a4566122e94ed62254484e998838ba63abd13122f099ea0aa907d9ea0a13d768fb1d23a90a470948accff1b13d4d4f2908f324a7d1224e9be620f33d3a63a14abd2aca9aa6261663a4749113cccd253ecc479a43093f91321242522b325a4c50988ac4e70f)))
(br 82
(k 8 13 0x2ac9306b20d3e12ac1498464a93baac37a4cb7030b610a892544896a42a3d562acb54245ac7526d30688994491eb54989511eb54f874a44852368f21e77599cc414958d8ff042c75091d223a790339c6c9e9d28184bce25b99ced6602d42522549c4854f8455d31d42450a0aff11126b3b748e9415417fccc3b8bf0f06b42c0d567f2328688cc5d1a428711178190342c7f5586b42d62d14182149ad11641326b379a337057398de3f9c56622e46ce30d09179b44599316891b8bba51e42c8691423b1b85b449d932b31321ac7f68aac8e8f1988718c91d3fca4cc61ab54483fa648591a11b038e9fe6f0999a4deb313240e2e44cae478d337aad2aa3)
(br 127
(k 8 11 0x28488aa66e37a767b085a19521d2f93e89cd448ad0ca934aac90a5aa1895242911f6664e5211219cc8c92a3a4f65a8acde161429d152952141be662164a84a3c44e2212a771fd4212a8f969f4508444fa8f54911143094b50a9155b4c55d132ae256f7338b8a9c949cad6161da8bcb4aac94bda7254cce761da8484499c776718a548ed424d685d4e96214a92162133125a84d3d5245c4f428c44a97476a252218a6f20c2164fb3d2ce6a3)
(br 132
(k 8 12 0x51acc8f0a346566710819ad3e47847e7aed54835a8d623b511474a592c3591d48e374f0f25889299d473b59b14a68a379a468eb440d651cdcef598d30da6b1a654a8d56a10ab24da61e781878932ac9aa3ad10abae9db3116a4755647c4b59cf4f243c8f13eb506e274913393d69a1eab899f42830f49887c4d3e3b54623681a7c658c520e06a313e27cce32cee3e8a347a4d6a43d030429ad8a47a8d62297110f2589251f33751ced6673)
(k 8 13 0xb34698aed1a3211a276c5411f4f96b4c688ab505db0f07f5e9621fca11a2b549867479172f4b1518d12d4399427f2544a93b51bb5671b18a0f6b30aeab4a8ac8dc55b444698a79518c55889f1deab04c9a2a327c2ccd693a595118b4b9d9c65f0306b0f6b51625a99c40d6a43d62734f8ed2a477942464cf030ba3d92a508ef47b4d5625b5b17a7106b6291250c3c4f8895a8f9415531b4988bac4c12664ccdef91a287bcc9889918a1c542bd09554aae32ed142689173b4b11330957b11628f9445522654b0a11c57a6f8cc0d462068787b5e9035aa7c206915083dc0c39c3d6a930b61226295215f3e3743c21e7b548609522eccc91238913199e06266879dc5b6671108ba15d32d12a488ee4c8f70369aacfb13)))))
(br 139
(br 85
(br 81
(k 8 12 0x89628993fbc5151123cc3c4c931133354492b030858e9153683688e7f448428ce534a86f1422699c2249a4295d063fc8984aa0c8926c0c44a068abd44a912932fbac474aa9886d40874cb48cc4442e2a54a860a28511849310cb1313162c960611e50d0c58911508f144889ac50ac51423c4a13590d175030b465ea1125f112509fc6289554a3c314a94a8a947906677f9a41bd0913a47818856983d5098a84791c5742cf46891336868cbc632d08923a744ed3d748819568692c761610a9554a4417e16444268b303216696890b2065923b3510623a3d174d65726a429fd1242c358dc8592d699bc1ac5585952574a8a90691b55b2f834bc485419fd1ea5)
(br 129
(k 6 11 0x18a0c5339f65f13227250f51f64a514eb245118982235522295759437ac94aac4e5e992324652f50b049792f19eee16e9e24477119529224f0fa4899e26cb)
(br 135
(k 7 12 0x485051d6b11ea75cbc2265e4d93775a3a78888d7458a15fe14a2990a89284950de4a9363389b42a45eae90ff9285d2448a9e32f495ea275231eb2f2129f88a64a19421319b93192a14f144b048e826d0a4896deacb)
(k 8 13 0x4a8a11d2f515363259fe1f48f13ae90f11e269a1a32c10ee3383b92e5e1eb633fd1e830ff889eb373fccc7a9134be624864a57485a1482c542165e4550b464ce9112d8290a0dc4295c859dca62848ca54ce8b74819e26464aea3b0b74a847f92f85a25823a43b8de282771bad63a6ae532127aa16671157acbd322c48a89542ba424448a15d24ac94368ff4850596c4418485488833bd821df31466236712d9f888994e91b89fc2cc54e4cf131114b5f20fab5913118287ccb485c55eb2f47bac4b533495124bd8a25f132c5424340fa8b758951f4913382563a348a13ebac4492a9126d0af912d26e2655d2b057490942d32d3))))
(br 77
(br 88
(k 8 11 0x1dc15a36912663d6aea19118da2c1ea3d4a91b469c411aeb1170f21f571f887a2e864b5118db042286e1e2693d4348eb1113871182812443c51a1644f418414091c928c53484fdd2eb7a833889395089cde04f379a21bcad97f3633112418832254a3c51a2a4076b1ea50a3e12587bd5e254a73532ba8c75a46b9844dd260ccc96c6f0e1dc54a738716d75c8eae1cca98eb3196c1bc5b7587351dcc75c8e7e8f)
(br 96
(k 7 13 0x278c2184833fba513087d05ea43d0d26687bd4a8bfdd20f5378ee8b236759cc7a9068ea167f4aa26a50ff4a91942e26a908ea1af54c82ecf51123a7f91d06e8f975ea390408ddea570729e934de13c650711ca441399b9fc83508509eb15489a4399063fa64879069ea057a3a50d0d214837a54791c6ba1e662f523a554aeff528ff037ba4f942c72730a17fc549890d9dbc51aa3)
(k 8 14 0x1ff25196790997fa542329bbe59669c4c3f8488dc84a1e7f1e2508ed4895ceaa323610af91f247932a19084dd527ab2cd38983ad5227aa146417d1575a1f3145b2e0a4948321e3722278a9432c9e30a844454a9d7484f0dc38b4d0f078b148a9e271489321f2331fe7acec13df27a91d1a6f062788e909ce27f0831226f62899748917a88d12492a44853895c11683858d31b8d3085228714ca0c65c3caf570e90e9a9dac277f92110a71245f2102e9828912044890273123157acf432c268aa26e7f349033927871204755487c9bc4188ea63399b9fced8aa8546bd)))
(br 73
(k 8 13 0x424424f97693aeb0a1518a12a41c58a24542a3087a3ea151c0c1971d1428398a7b05758629522a60aeb01d6c5519bf0f03899030c232c6e3b8eb0c2471dc7e4749705528cb21e81a2c8a83ac5f879c58a44d4247a8deabd03ca27093e48cc15d620a84c8c829be3620aeb878d13d43c5ea951ea494be8951873152338e61bd4612af992bac75891b2e131b47875b2c758a322d044960640c62c3deb2f0da3c491154479b4909e245358f21e2f54ac7532b510d4a83886f75a8ca97c8a3037bad1351a847590687a5606284a191d9a87f11632a521e9a88f3f87343d038ca8deac1)
(br 79
(k 8 14 0xa30fb132061c546698f99ba1e06291e7151a4626041decef989f4e90691ac3a6168b92877b2c41a166289246418cb1963745a85d6047a8c8b74c14f1028d065798a3303529031cc1fd0f4de5e74a2c46a6a1c43891d061a4992458a47a8deabd0696291f0e292bd52a10335a444a5ea954c92320d1eb50d3418e63d4c50daa14585f1428b1ce36246eb1d71b478eb2748e885295ea0da7120dd68b0e630916917490b122c508b4290f2f86d7592206b23c2c7152a242164741a3d46b1)
(br 81
(br 88
(k 7 13 0x81a3481c2c0ae6b4289ba127fa1442bd4be23aeb08b1b4de2262fd4c831c4ae853488b1bc45a0d22c510f0f59bbaea64aceb1a49141875b4d161b43adea81a34e63d48795c7abac68c2d3b1e262a166985775a0c7a8852b87a89e168b046bd616732f88b083819038f896ce50389bac468a645bd49133a2446885234de3fc4b58a85c0cd2a111b237872d8c50e68d07a429c4de0e68d116c52aed7c2d068f)
(br 96
(k 8 12 0x3a91913cde39a447aa2c529037584c60639c65ea8305739840ba5113f8571fc4899e1e40c7f1d23d61a3c4678fc2c7ca07194187f1ea658fe46d0c3ad1d819031cdeb1914a7584f4535d20486955eb0b37a5420c7fa88ea1b47fa3481a0cd232c468ea37c0c46a171548a841170f232838190b1fc859038cc7c474db357a88d50dfe42d22891522a48d1ea7c91ee642c75a348c9e271379151ea57616731337abc5068f)
(br 90
(k 8 12 0x254c5224e30308915ba9a768d97bc40e299234d6337034184d6c25a64b0312b39378391021ece4ce1064791228cc45e9ea11a4a9be067109d9ac419be06d12fbac98a5e42d199284aa2d5218a7125440a26720e244ce5fe2243165ef17a9a416468d5444cc48f7584191ecb8482b912812a2204b32f06fa1a63257a9cc1031a5a204f3595ce2cb418f51e2415965e9ea71478f54344d49e3d503abcc4d112f8fbc512a5)
(k 8 14 0x8697c42a44428a1758ed489d47490342c81a2a8d7a8a53e440d231906f4dcd61cdd22066b4ee8620621a329112981a2a8d98bd4e24c446885908a22644288598945064c44c5f33711b4138bac0f26b388f1349154cbd43c4ce44481b2cde22c468f242a6440e4a889bcd61e22b9c48b0339c485979032164a69103214ae33a6465a226f41a458a0b3311071f131819fc46939629bc40e3e10c593f89cb14de0de26e8b20e3f397f9157a9a445843083a7a2265c7cce0e28891122c0d1537a45422a577152591fe8511b23dcc294e29f9052948d8d9bc455ea7fa7e5dcff44c7399a0d1ebd))))
(k 5 8 0xf910552ce4264e2319cd6a44c234b6f90fb0554bac42484a656a20aeb548ef3ad4b1b))))))
(br 155
(br 59
(k 8 12 0x3cc90a26c107f9fceb2821e67f99c3d82a50f2222ff4a89899688c1476c4d7a4cc7fbac4c5257f9e30f60aa4274710e211a5d87a2de622d82b125e314689030b7490f44d82136c12781f53244d0f1f50b11113759eae96990f4cc4eba490a2274a5e991d61d2ff87b043d49b87b2cfe11d7ac3c0c58ebd61f631a60ba44c44c13a61eff0f5978bdae682c2cff7490f60bad16ab0f54c9d22b63d6c64dc3cfe2541ed6289c44215ea58ba5a69f0ff08b749fe663fc85bcce91d2798f3bb93658c9b8ea120d12e913113a4f37fa2c4447fba686979ce1e1ac485ff113a5a6b3)
(br 35
(br 81
(k 8 12 0x2744c952cb1673b068c2de27c842a66264ed112c4ab0baa984a44475a226442b4483216879325896a89788378feb30b33f87f1ca25e6a510f1114165a6f98858b46262361242489084a1566d17884549693d42629bdf29b24a22444c2d6a8293b16b42e7f1f16acb84bac5bd2d02359c9eeb14330532849391d6735acfe1627c7593c848854e6173f8f86297c4cc9e3ae7e6f0c11cd6a3ae126b0ae3ac58cfcde8189850e2a39a652522ac1027a6ca137ac4628f144ad61ef5)
(k 8 11 0x9e90a0a7f182a5236608c13c91b03e98ce6578983f9f60aa90d33ccf61bd82b105f3d84c88893d367b3988887b42a44214849ed22a10d627b1b799d2a51523c4a9444f62843cd1b68c152142a6cfeb3105272e93da861fc9787d3da447f89b28616c17582b9ec3a5431f90b978f67f69aac23685319132172f4187cc4c78a445abd443e223e6369b3d90b4ccad8cb2d64bb191132d370f0b58494a07b9dacc7d2946e10a5ec85054dc6cfe9f))
(br 81
(br 127
(k 8 15 0xc5494e91d262af458a143145356476494afc7686136c196bd412a8fc94de142c12ccab9453067ebd4c90b26ca947ceb216548dc52c3f9c9124f24a4b622254838ad5c448a158c3d163149ca86126b0eb08b9996b433f81d5426f1428b4d93d54c143784867269d4c3dccd1625aa1933599bc5a8b59686f2d51a7b1364e5125087634d068bb586291353759092d4508c134d128ba5cc42f4c17a8b54a8234d2b5305121a4133159c88b34af54281)
(k 8 13 0x4148287cc4468c163e4a4162d19f85d2251b45bce1e9b2b234563a192223e21ba4d117a9124a68a7a9b788a5c7c4fe369b7cc7426c58b45e6565f3131a21970b4458a136c5285f22851179c242129b8f89b87a2642c4d9430f1822f50313084ce6263bac93f15745a7e9b116b59110ed370f07bb1842d174b4dc7e8643d0b44e5af52a6454822f4254891bb0445a4413d6a48889609ac2256a5ea0616898f547c8f91f92997294761246c8fc247a8b50dc9e25a692f485458b54267f0b44df22f485d3d090cb44ad60aeb))
(k 8 12 0x829fc4c84f828c135a2c45832d163fa551360a947f9d64a8d31f265bae261428cc14698911f4e7135e87fa551360aa421e8d8d28b79846ce6879bc888d28b60ac42127f9eda624434522e911184bccfe10b529fee917a245427b1429945acc4c9d2226990c554a145a8fe361667344d0b0e642a6da61671b32c4157a59a6cfe3d47aaf43d57a9911d5e850a94f558a1410f82af536cb45a7c1ea2fd8c82a6e1e03f2f83f14ec70f4590f26d132267b1de21f6326d137aa6444deae96984898245532f50896090574a15d6ab))))
(br 59
(br 163
(br 117
(k 7 10 0x11341482982a518218af542532b519660932a91d22227fb054a4246920a7b23ef954a6c489137c898c8ced8296a9f1124aa06549054bc954591d294929424a9f48e9133da6d0a3d41f53e8ec4c8e9eb2f0b2628a94d8a93ec9532224226797aa6d8218279226853fc52d434ec15d2ab)
(k 8 14 0xbd2c536f309b3792555bfc2aef62ae96c587aaac7aa4e2627434aa5fe1232fd2c0ff54a645498a9d3e91952aac558852ba548cc5490b7b798f5415969b2d82d596931621e6b14e9110d258bcccb54a6ce607a9ce463dc442fa96f30a917ec62a4e6931ea264c12f892c44c17faac468de41436304a18bd65bd64615269234bdac5e69b45c3c4861227cb52ae262830f2468ec2459956ff4c84cd1f312668cc144894292c84489361cd0ab11332c5362da8e9f557138889b2cc215ea3d626ab74b4c2ae1a87a264ac95d2e3a22cb3166549f4589669102f8e3315990925499c4c97a95568512f5989544ca555a66220ed89a841298fc3c6f4aa4d821ea4654a0fb1333aad9703))
(br 171
(br 117
(k 7 9 0x111093929236589b60aa4748e94460a4992324a4cc2c82c3d3ebd2461330342487c15262653eb511e4b4276969524699c16224458212d91a0b0f0859864a60916ff7495b1036284ec0d53971313e85b4ebbc1d29d506329e84c87d47974e992c2e5eab)
(br 127
(k 7 11 0x4588b08b99a3e227488f609a4255d24cc85ca62225445ba64a7d1d23a6823a616a512d4862222dd2162a91d235a664ab310b3472350c48c8324657b28e9272c1a0cccfe20c2c60aa5afeadc8c4c53d2e892b04748ac98bce46263234b525a1c3d1624258c45a69b)
(k 8 13 0x20b1f1a2346460a92db441e4a9389968b79a0b0f1160ada92b368bccbd8d12dbc61e2ccab12955b2cc18184bd3260c0e76a5081a1687ad44360627e1e699f443d568b095a972f818992ac9f8797eee0b7031567f16655b4c779668b1255983ec0cef12d85c3d56370a0cbe062d4992ac9f8797ec609197983039d8d3088cce3e8b0cb15659c94fa24a7f34d321e432e822f6baa545c3d36f520632c93222d395a669f8d32642c5a7118f879d2d2b0cb9589316c65a2e963cc78c94cb25ddc126f394a4a8f91195d8c48498c8de63d64a13aab65a6e1f09)))
(br 135
(k 8 11 0x799d2a514a424e63cca91d298a57437f9c4a49968e92f25e65dddea13a4d1d2957f819d96a934e2612d4aa92e90854b52b11142c175aac1cc917a8d11ea99749771cceb8886744ceb65a7c1157aa072f3f8a5a44959fc4aa2eee0f54a8e28b1055ab2ce60f27105a8fa542d5ea84b2dd64250314b5a99c7389a4c4c50a1628b7494b4fcf56088b12a850e61627125516e913216271255d222d8217a18e92c4c11824ce224f3d94944ca48c189cfc2a6933342c949414f6462c6675b152162688f3433892a8b06b54871589cde60f360a9484913799d6a903ecc5e248c857a878cc4f53faad969b)
(k 7 12 0x3a4cb60c84c8e262ae16eb226d314a50d265991365c0c7593b6984f0fa671fc89b4ceb090c8c8b75ba426e9289b05561a67159bfc3d5e6304531edd61eda6818f35987b206c14990334e7e34c758f352d3b48a4c9dacccf1f0830a538acc3e93b5287d19e26ab8185e96a4fa0c44cbd2d5ea2d60b230e98285a91ca9898d10aa3ed7616264c181aadd72f))))
(br 51
(br 163
(k 8 14 0xe70f1d250e3705166368c132d193995b46caba794b9dc0c2d4b14f8b54988cb04b151903558769f25aa7c32c4292311142c181aacfb13125389a21198dc7d114791d15b44ddb1b12646e76f31038ec458a276b32ad422d44f8f246c5497e0ab322692aacfa0858da22498a5a1e6b51b148d8b188a3c46e7688acce70904cd0a9caae260d3444f665a7cbba26932ae1e32c55b06061970f1a681d3c4f895599627345bd450cc5818a492b1129f2554838d2c2f9ec4492a2a51e8b348e61431149424a9523cd2444fac512988a4aa955bfc48884a656a1f48789ccc60a3d6068919645a8425485889d2b12d53e22773089284d2d3226829ff4b11a629131a5a649462a44a597eba226c509a8987e315132ab4e724f12a1ff4b17b0f389093fd8a730d14c51a0e31f2c58b0351889874c14ff4ab4c40d2a274993eb1556eb)
(br 127
(k 7 11 0x81c7d251151509e81846d2d1612b032f5d65f0ba6093144525818894249e06b3a8f6c52849554a444960640e1e69890aaa892f88b47903419a49283e8a68b4a8c512392a230b418889d29518a85a0ece0f642a845183f15516950954594c3e9ac48e1683bf88286249646690e975c2d7b12a41a2c215d2929d651cfd1e2863d6468b088a565212aa392c0cbeab)
(k 8 14 0x65c7c3ce629e8c52cc4458b4b878b52c63e4f5254c48ca4b4b28a46e7aa0c7eee5f11e599424a58a40e629283b5671b778cb44488a167ca07258fd3c29669c6d0b629314f542222d320ddf3b13b17d6655855cc50d2373d3c89f2ae0a7d02ce171f059c2d5b97859c2e3e5fbb8059d2e2a78a8e5e9fc2c2cda65ac52e7227de30b51c7c14660c7c518c6b5c961703a785596a598b327d3f51c2d2325e6092f51c0e76f5216878ed1193aa360620a91074a24be22cd69f0e21230b26241c0d0f62869a1eed26542a35e9051464f105498994f90f2164f51d2c51a4682827a8e17395a86b23ca590f14987a970b2787120e06a35890940c4792a41c2c4660a8182747daec648acf44fa0640c96172f091a56ce2469505ac952948d2b7f178c520a952fc3d56eb)))
(k 0 0 0x0))))))))))
(br 119
(br 83
(br 96
(br 122
(k 8 11 0x1173308b1067f97c6c54d2f2d65a2844d65a7d8cc4c4f65a4cd2d505358c8588de630f036cb626ff1454ce5a8688dd7cb7d34ff2560ef6f58c3e6221f5910f96a1ac321b2f8c9252b32d25a27a8357e670d29a4c49ec9c3ccfa4da5f1212eab26255e1a9b22edf0fa0c5c9e88dce5419795727a4ac6ca590faba5f4109789a37399684aacc27a95b8a6a7d27741928aec6c4bc4c2644d3e858d2f5f10f11297afdf65a2261a958cc2c4c48991330ec624f13a49b69a23c8921ca2c4ca093b3dbdc39843aaca49edee0e6898dcbd7a2842692711952cbb2f449b4297459394597a561a2248728b132372f0f653e5ef708924a26a5487a5957514aba8b1b9792f177aba8b190493a85b1fd13317bd74988c2297270afd14bb3906f7ba973144c34fb11)
(br 127
(k 8 11 0x40d2989903439632508710f495085154d36d2c8190ea12ba9390389969516967d9883e897cb523031632792c4498a9288883cc45a8973e94b1de62891764ba565a3550b21cb2a55432112f3e8ab1ecf225c7b4a90e12a264fa5b25a1f642b794548696bb2969094b4847f278892729293a2c90a269384ab54b1a5a5cee117272220e6429550894c4c2ecde4a5572f18725288aae5f41226276439bc43a92ab97cb496a262d26d28f332869194d2e070d)
(br 97
(k 7 10 0x8bc350b04492abb25e8bbdca5c9c244993694b491175da4f2d869dc798911dce61f4950fa224ba52d2b0d5d844cc493a5e49ebb192628b9454864e177871124c922ab28b4b97c35ee5352d2329896e1f11)
(br 137
(k 8 13 0x8b039916a16aa5ef30b64b85da3c972b88b6a83b906bb21a81a2e5eab0a5a6a4c96cab4bc2c88857e22f79a9253b50d97a1617b0f435113b5e67b0bd44896c644ad542f513312c8d50f78112b45112409175acc61a18c5595cd50671cde67b42cfa9b0104f736a849588911217791349a9d44790b39af42e84a9b4e65acb425f2d3e8859cd7b3d8c88bcc43ca8a18445ac4db11156254aa85ca61aa50839392e0869434b31a5e1612f0d21a770953aa85e612e93c4493a843b60e97c0d56910f72789793c53e228bbdd0f2d85b1032dcbc4bc8e2d9ece6222f325a889430d0ed97c0d1687)
(k 8 14 0x162f3162ab058c4557032561d487459dc798833795612b0d43a841352a23311b3827a43a42bcbce0e81c648bc94fa222ab16255a3717868451ec246225aac441d0d3bc843f97a0f31bd8c793ea1e629b0a2a92a18891112af345c83cbe322525154f88cbc5162250c5e1a0e67ba92a112d4cca18b81f6f2612c62249cf340d1194c34488509cd034382e93339cb53d0de266732ee964bc352b199d92d10740d0e7bc641166d10f79a2e710f27d3b9430d1422532f1563aa52f73ec4662a5)))))
(br 61
(br 75
(k 7 10 0x96c44f3093a77139082ba54da20b697f9f4434ee5087a42c839aaff3ccda878372170f4dac40f311818593b9ea3442e9644a8b30d4d93b0610cc5d1d9dc14b112c88a4d1134a8414c96cfaab1056a84ecee81aad0b24eff838509ea371424f5ea6d07d499427ac3de6b9)
(br 69
(k 7 13 0x21c7b9248d8b121e667ba849312f888438fb110b119e2643a4ef51f8b125e87508799632749dcc44d2644c931dd1b79a170f25e7f90e5c96c3dd276a889a1e08e95c4e4ea1058d464e7779895c0c7bc9c4b4d536c4c40d277f893a5ea50bb31899f47b83ecbc87cae060335b93a1e22ab)
(br 78
(k 7 10 0x872943e9e6bb177490a55597243c3fa1f1d83c0c10f31448475caf48489c9aa5b1e64d44abce72bb3e840e0e5b072611054760ebd43840d0f83a1d72a108726cfe21e7d2d83f839cc54a4da24a15e909294295313dc66424824a9f57644d5712a78a3327156262ab9a89dc9c98cbcdef70e62dc3d8711)
(k 8 13 0x2f51b226768ff1723e94b052f4869724354b03978899fef592a645c83fa432f06d3e94aab8e9350613eae499a960a4cc592be469736114ab9956484b284a85ff071050f236c4c1b6275f238b3abf1b11398c9cde25290adf134bc0fb8b464abcb6272755bcc2267bd347bcc51a1574d4a850a1a6d1fc7b893aae5f4301e52aab368ff2d528a1cbcf7147c39bc8d92193dcc2d895a2d7ce61324496c2e86f20e5e490990b72f249cc2d852bdd13a2a421647bcd65e6111e23c823cc5b4a9b4fb1103caec5e9cc4cc6e1cc920ba873fdcc8e0bd1f6663707d5d87d33925061094a974bd1115d8d512b1193b0c16303938fe870bd40f1a414389e29521cb2849f4b61cc8712a1f479cc57a9b1262db0e1ea9))))
(br 71
(br 122
(k 7 12 0xd32a443e1643c1636393a9697558b10b1528fd16255135dbcc44de23fe7e2970f9890f3fd0b5991d1562d97449cff4a93f899f4734bc9442c45a96ee51c92d2c2c61e44cb14bcaed221f47226439772724e2a61f4b29630eae87cae9a24e699775325f2b1457f87d559273de5e536562acc387d2e63112be4fe262cc59d762207e8b0fabb79858cc53d09f4bce643d362e12c9f9ce171b)
(k 8 15 0x2a4950bb379255586f2ac558bb37c95fe7d2166992708a3692b610ae85c942268936b55569106d48a1c25c87a362b85887b0cb32a49624e2836352dee0c72769a44488fa975589f092c846d89892c85fe7d08d44b0d7609d0826d44aec1fc185566d45a94871a606d21a6152aad167d1f89886f7f96625c4ba55567d1622267ba2e6d1949506f4482ea261a20f2744e3213497989f55691041cda9155a1cb7110309b5161b47bc443561a369842490d475aa1d43a8da8909b310da4ac1e232748837bfd7658a843e9132949694a849cd6a54a4c41479448449e4989b4989e2b52a424f11929272a44460a52e5e495113caee62ff3e8a9439310e3192754abd))
(br 76
(k 8 16 0xe61ccab4e9a60793e9bc735dcbd1b286869420a13985b2f4febb24481a74fa13a48aac2225c9f53a2e5225496c7313e284e60aeff2ad06bb1a855a740ca3e96d569105b3eaecdb0705cd0c0e695476221694ac45eb0d2847b88218c3d1b4b65e9f576474415215cd0c43c34444b6104b93b9f53a8910388863788bd3992221c9d0794989107cde223053faada620c224de41879af4a139ccc6d10d3c9112860a4a9fd76a51ea2d82134b3e99c8287d3c9bc25ea12f4fa4bd077f9cd761f49321d521c43e862f524c23b274996d22b30f3206208772ec2ce605b7b9f526242ff1e71b093828f30b5985298c3781f4f26d484aeff0c650bcd760f23fa9491126174ee44d430da1dcff072d9f55697)
(br 106
(br 136
(k 7 13 0x9d14b8684dc9e6224f314ea243b8f74ea945289b1f4a50891f4448fb2f7bcc44394a4ee4f074e90f11383984868f726e6221d2f4ee0f274889112243cc493a951650c448fb07122534baac295211318392a49d1291868a525c25d274490d4aa463ab10ff4c5524b8a53fd16b3)
(k 8 13 0x389d43dd2e45882ae482a6d6a89186950839bc5591e863b45c8e24b9125d2aa6d988619c455a628986a444d98659a34244a52ac7bb0c5296686102d11055aa243b5a25553d5c88c0e7173fd6a549666213cc314aab86873086a0c9630cb62629d55bdc44d1209189a261ad3035988f72c61a42d4341c5355a5e761278ea4a2cd0c1ef1d2972183869c4c7bc760b3111a234aa4e63a52865186439c5230da49dc244973988ea9516588485223fc1c21d3a458fd561fe972a44694a414ff43a2d66a110734c85c3c9e29562112b923aa57b814b1d486de61131224a5868ab3cd3b83c9c19c9e439cd224c4b3548871723ea2442d055cacc8c8611ce1aa5458b11ee58c9c4483d408fab921a7ba952e93))
(br 121
(k 8 14 0x878ab48a5c8d92d5da0a7f0a52acb349d161bc7f26c4a89546a95763f16a12f93aacb53f88d0fe8925576162a5163312cd161669894c830c63987d5a85998c57488fe4d4bbd42950f14ab14584e8368fec344aac369bd760cc530da6f0732ec6e3f98d2e7713625ebb44af40eec34896a0df1b1054192c9b3f85706352ac49da262d4e60df3b276529cc370b10d1f5ea3ba6d2e0de25cef1312e4bd122666f1dd1a790a51de964ba55762e4bb2628925c5084394d26b3459c449c9d8d8b9458469bd7649cbb0de244af0f8390d061954f586943930bb6197243036ac5164e9761231b22c4bcdebbc9890866bb21cc4a587387d6c939112f61e5dc1d1249d4b43c5d9bd661cc9b24e9303193bfc5048a46a166f1762ee4e04d8dbd5362ec7aa6c464995d2e67)
(k 7 11 0xf724e7ba442590e2d4978e8bd14ab18bc6c4bc8d52dfe172549233b4996c4ed1355e5a0a189cb42c6731d9f93b27b1d8dc2c8cb16244750979683bcb5fe40d3eb513e7fa2654af434cf245d2e54ac66252c8ba54474ef0516a20709548774bac61a9b0bd60d6b0fe3992c4a98dfe2220fd2d3ebb)))))))
(br 89
(br 67
(br 69
(k 8 13 0x206710eb7b9234cc444366681b0426f337f898a9f11918ab3fc608879331d49e2323bf94c21ec129226ef752c93b5c464667087cdc619ff27ad84743c698c19bbfe6621ec11ea0a993ded5f0797ba1b5ba483cbded711919ec5088ea1aa17f9254360624e1e529b8c35823ad0d0df030a186a072710523a46f74c9030a4c75ee0feff476076b30ea4a4a51c7fb1bac759514e54f574afae65748555e4dee292913ad4f93d6c619ea5152193d2e232f08e4755d1bd4b7a896a4c7a91e0657c6f86898a931d25e5369e246baf52224c5ee14bca9e44ca95eb0f0f549d824cc36471b05449b5ee464846948e97114264e3d49b49c4c447c7e2d4f21a43485047bda4cf23554b630f21750a50834c8f1e223292947f4b8793129ef514f4bdeb0d14b7a8912c54b93c4426f459c94f86c2636f3)
(br 75
(k 8 14 0x91516cf033dc123039d94991d2c7faac494ff9d884909b3cee3eeb10f244d51eac15592524a991fed575dfc758909229bdac9b11184bad27122475d7039d87ad2c9b9199c12788d4d563ad277f81253494c6b42aaca5b1e9b918a59ac428712157b4d959819fca59569111d4ca125653d92bae770706d48476445d648485212eb69884bb49ec7511a089913d4250a4cc743491d1dbb5223b442c7441d7341107768714ca445c9a63b442a65226b0c21e4fa9b91c6c5040de1e83a469642484a463648c7aa6e3d6470f0f53e87d5564a84c9d5641c8491142643630851e6c70f0d24290fa0c6d36f3)
(br 72
(k 8 14 0x43ceb1567f8ab46d038ec1c44487a163b372768d92f194a97584289eeb55c9c798ca3c888a5247a1483947879119b9363a2767fc1cf38687fa14f34687920e88a3646c9b1d1e70d11183a36799b46f0921a214ff838358f6215d69f11aa9112ab9289dc1d1b20eff23b1110d3fbce126110f06f03839827985060f1d0a7a144734e77098dbb4435099287f79891885558f6f72970f1275588f87bae22c30d62f4f64ec518d86b3d493a961d67116af4194d6853980d63b42994ce99)
(br 84
(k 8 13 0x86c6c3e9dad340c21311355a644606370509ead3278ff2127b3991b13b8db4d6309e3dc8d9ce4612d3da76ff3d5a72f248f720ed31bccc1ec8f5591b03f4d891c9556d3278a5a36f30fa988b11edeb2303e9e536c333892bd4c339c3c4f4ba143113fd1a4152714188bdc46a1e304851993c2b8d2373ebac1db073ce120eb19a550f48ca60ea9b2221eca23ac66951d63da35861d45d294354c1358a13da34c223675ce4f703ca6e6626c44537418dc8c26e46415e70f0796086b42aacfa7f)
(k 8 12 0x50cbdd60c3234d87f985093dc1c295258887b21aed09e309f5421363dcec24a7d55cbe06d513640d113d826c9b03136696a84da351e0fabd0c2f51eac54c9e41ee4e1ec9b2783e87b9993c4f932673687f91192892bfd1b8493c4ce0e6712f839ff2775875d1ca9ab63549eab25288c8e1e4bd1b109247079e891c1e0b791d5113fa14239ee10aeb05ec3d03448650ca614299c41c9e90834c1d21429fd363fc6187d0853ec65d648c87c45ea67112868eb1b5ea734c8ff1fe3ad2f338e70325e21f23338633f8e6f50b17a9293ea152a1d6671fc8ca1a768eb40c309fc85b58dc2f4991c888a350d0dcc276d540ff238686f0fa893b6fa22286984eda498d42c1)))))
(br 75
(br 127
(k 7 11 0x23cd530416dea0ea5b4d91d5c9091d485488235232523aed15553c9f42c2706354c123eb2b10f227e93c750947893c3449e3f1d6a91f4fd097992712286cb484a3a8583cf4918eb4fe6205b91cfde647e2215350e731d48e0f052228588f90a88cdc4ee4f7f13260d5ca642d238381bec73711aabcec9185b4289950a773f2f6535379da47277988549d2347d1f21)
(br 79
(k 7 10 0x16a488473b172849cc18d058589ec751141676eb08ecee06829532061f60f3b75b547b8f77a8154d67d50a6455a36156950bb2ad2a3c9f6121ef110f748c6dea17c6707d44a642c53d246168393188c2418d2a90c95d685)
(br 73
(k 7 14 0xf58dc8c1e4b18d886bcd0742c2450a2446782c0cb3a0e5de42245631b07cec43c13242a46eeabc6c1f6121f4855cc84d61727aa14671c562829ee5f079162ab10958c6de61e77b22c7b9631b918559e437ac67727282aba3e558d519c47612486171b20a414b1afc1e76eb)
(br 85
(k 8 11 0x112d513641d2548a3cc10954d9222555712b411232ba44fa25448c944c5824c6824864a7d26c444c9821d62dd7e0f031d62e4889f41232788bccba0b52ea4e9b608952172512a48475d2e4a1f61311479a49195785850ebf0f49ca0937238887bc453224a96c2c27b413ec8d8248c92a8691c3c588b188a132779bd479922264c63ccd60eb4794c4957f83a163ae1e631aa3490f40d627b96ebe1ea691e6b906b3cc531c927699f4de85)
(k 8 14 0x878d53045aa13771391d2971b1054cbacabc3ebe3d4388eb2991e4d11e3898c27a7d2687123cd212a8f7a8f5446127521a829ea50a64ae08fe1dd65c8a74313f2d5367599c4ee7e75c1c759722e4eb5aca63acce2e44850aeb83db43ad6b3389b3ae36071759733b8393c285d647987608f5285334137c2c4264e4d8755045a86b4ca449386e27bb8994ec4cae45aa6ebe3d4b104fcd61b917777a97c24a8fcc485bd5099f858a851112a58bd455cea3891f098da6c50890a9725888952c51112aa184c9cae48488942431413c845c9c5f4abd490a3e8d90b46c3e88e761a4852f9070f30993ae4284fa4a8670a19fa4f831c81a67a49f067111667107199272db065d27843e229506784a4f21a0a6cdef3)))))
(br 71
(br 123
(k 6 10 0x167a0c464e572229f007d55d8e830f49e234720e1d6ab0ab75855bac4fd2eba9917a49ceb55d06224742d556eb82cbcbb8e64464e0ab4588b24533117a83d5165f1cc22e8283c9d4b23)
(br 131
(k 7 14 0x609f47fccc485fe75c948ebb4759522d48d4d8ff3ac87c8d4b5596c0a5c9d572f4844664e953e90f484939d74b1572f9281f5d64bdfe2463a5b4c8792c49584c445d83cc95097585d488e6528849d6174feab1bc6e1bc48a7cce8503e9127691907f4dc8e6731828889f40faab93a44f2bd12141536529d63ac82a6d5293)
(k 8 12 0x88c8e0a9b136ff03eb4c4dccdfebb0d37fa161d469865159a45b27a2c11175c3d2f4f98609175d2c3ae4a8d96b0f858319cc45b0c69926798d391a162c46f0993c9632520a58c4427bce1e9ba399c2c4a5d1d562ac9929658a8b419188eaac9915652dd7412a325978a92969511ab104dd364b21798758dc619e66f1258889312711223237a845dec244b61bd174b79d1e1e24c22d87111871d22249a668d92530e972f2361ea8b5891b4d88b12f7aad434b0e972386852d21a3c442833d25446ac5ea4953188bce12132794848ec8cad9d61ea5ea64f2909235891c99a462c47f1638b558a99a6955d911758ddff27)))
(br 63
(br 123
(k 6 9 0x49e5e23491152788a544a2d8611a9792f48b0d0b1109f214ab2a4fa5ac1ca08ab6183d95687b0e46c1)
(br 131
(k 8 12 0x528bb0d32d2f4fa1ecff42a6c1ece2b1a44869721567d3c65a2128ec9cf1488a909e78a4526791259990b2949f758e613e891e68d0eb4ed3e2d47d55a44ba2951d444f32f0de8487d1bcea34cd52169a3cc489ec6f358bb5353e48c858f27512393976f34d82153648974499e557212169185090a88df4797f923111b5bfc529725118e9a14288bfc3d9372342cea24c21aff609bc40ceb97a7b3726693c8e761119bbfc3d9764949dcf5372779a5443ca934c7f93f333e9192ed0f768d525a8589f9d9c56b05)
(k 8 12 0x27c2b93e791097984dc26169da544ed3e2bc8417dea61cbc428f23fc75c2c5062303979111aa9f1e60f6ff27a8642116d5176f3828bb216117392a60a42d051fe75cbe06d5216c1090ac6abbfd7642636f32b834b0c61a44428d59d9869f08b4eceb82a843cd0b424f24250f908b58f6d53ce0a9b2125c83ec24b99d87b2229f1e2819bd3610a6f75a54cf37094c35aa1230979830c8f7348c1ee222ba943cd2222c912baac4448e4344448f731e72354894c455679978f3214930f627a7d79a6c30485979093da864204d298f6ff3cc3ce23231fe918dc1ee5e91892c45097999d2b27)))
(k 8 14 0x1ccbb16ad5122224f2244a54287fc451b5d85dd5caf370eb40d225d90b40e5e084bae3ebb0f29117b43d03489767b0952c61e26c84a1eeb698eb485035da16221e4eb0fab56a887c2c21e9185a645d922244f6254b12ec43cf258b4d0b11356ae2777909184882a9a8ec24c342c448290b4163a4943ec461261a64d59b99c4cd0a08cbae0b2f2969b9ea23e42c74f548c4532f709d97a7d338e61ee63296425e24bc9bcee062249da54329750a67081cdd23339337b87b1364284f23879cd220eb33abe470eb258c61f9119d818c6788cec2e4cf2f19d2c979eeab92f0db3b33cdd7707)))))
(br 85
(br 75
(br 71
(br 122
(k 7 11 0x1393ac8bc3cc582c69af3b1c9c858a0c95118b8951b4b55bcd343ebe22658c5c9e89eddcbf0babcac42ec67f8609f43ccda913c927152f32f23c4b2acc95114a889204791d67509a4963a86a44888ea429a563432568992714d93a330f44c3eaa5e624f117f89921b4121f252235521b199190f15192ddc91a5296d9e174b)
(k 8 14 0xeb26c609a2a5076a44694498a254494a63f974fa244c5a4a14379e64d46f3ce7250489c2e4a608d11f495528b53447d4d827a24951353ce720b3131fe4a609f41356a4082ec4d053ea6c0de35ad4799aa6d448c1174fa2324d4aa44b64342960e415aad124214a48c3daa8390d4858317089aa4fa44ceb3fd2b25348304fa4f522ed131464fa1d6939ff3d4a98b170eb85c950b2d13f13fbbc261620aa503c9f656256a5dde1e8bc24be22ef32944a89552c3415de6255218bc264e24685884c9e2f2122f054db2c2683465a345258ea542c4ea4292aff3486d34445cda68a32955284f45c9282b37a1295488a5224d14d8992a4868893cc84458b2264ee2e9454d531434f3130d2164a91a6a63d9ab05098d064e89913919132462ef724e75a265498a3ad13b4a54fb11))
(br 62
(br 61
(k 8 14 0xba57c1a543782ea14ae11c9b19c1413a26b44c52092a15cbb1318af703b15e0a0b6411da5d899ef972227982e93e370deeb1b4ee14cd240d9614c314a22c8bc6b0a22c95d0a4f529485252524364292cfc92d0c5c9967bcac8490a1b4b24710332e76758b9358b91b469438c57bcded23444f88305075c758af70cb214aa17309214da6b4c887a1c43c8488911c8868d4e724fc4c445a30511162bde6b7d10a43c7f93721358d10da698c1819ac609762626cd13cc68b549ba76cb8289db2dee45)
(br 121
(k 7 11 0x21e26f6329b2c44996c12827a8a0cb4d257c4109596c841ca830f3b89f8bf0f0572f90f4b65974899fe438d643c83a546d3784ac95092ba1451482c3cc11a821e4ecb112c1299052daabc3c88c850b350591dc54b2c892e8591b50a7f0be0bf3d7a879939fe222214f524eca5727e5cc2e2699)
(br 101
(k 8 15 0x8ec1c24e470f109548da3c4d122892c2ec63706e2d9090c17a8a491cc4d11a8432e97d3b10d7690d9183695c9f888122d38bc24918fe4cc350b131c29369bc3e7a791728481bd3d3b2990a10ab910b093c88b9021b0b93067a869a4bb2123a4fd2b858854d8269bc83a966b9d85310a1a43ac251d4d8a65b08514c46122292e4d11b9ae9e0a66f06f206b195c6e6bc1a540a635d3c6e26440974be9d88544423af15c9a35b0d38bcc61234436c454a16a879bc5b1831c9211fda65d21537050918e9ea1ac8b88e764453b2231793bdc2b8aa254b61099cddcf53692712ba296c1663a4961321299112078316c3cb07211fcba1052c9fc789b495c850a87)
(k 8 13 0x77174790ee950f244d12224c588a64445218591782b5490a0a20b114c9114850d11175c15aa48583430b21442eb1491449194a890a240f4a22083b9058a68c45322524150da1cec1ee69bac91448910e52b116a81dc8a55226939ee476094c09348a241ca562249d439d8308fe772e844d0568c4434543066599d889c745f1e6227726a0cdee1b4d6344f2934c885bfc910b6408793b8564444096c98a1a691dcba9b608c1243173b423a99244ba35c641e62690c943ae1621d3e3688ec84f12cb1478922b90b6304ee9b15d8c85b2ca550b07))))
(br 74
(br 66
(k 6 9 0x49479996b924245c8ea4284c1d721ec6d43b1412165c246e45878ae48713a692996432c79a18b120e910a5da242b122ef10ae91a0e91298f117243c3c43c843b4aa2ea44de6b)
(k 8 13 0x2452124f4115550e4a86c443583186bd481a22458a1a0f272871d8686f35852c444663a88a766b11152c34a6d50ee0af0d276433784da248c98a2ca1c772d84fe162943aa469e370891d5233b0b63684d48a1cd613e8b9dc8724248bb426ceeb50f54483bc353616d0e6f2e89d9e415cf23b8dc1de2e2bc9c354de41c4e9650d58cd28729b2c42d37889ea0f72dc1e764ee264353644452c34c53b84d98a77cb81c964570d22c9ac9f9079d9433164f8327769091c189db4843c1ceb27675da4a725222445d6445fe1966d1a4d662b441d67f9a487889e68b0b63b89fc752765bb6fa09b659e73920e26d972513b3589186b548686d9489a4ec44f27b))
(br 77
(k 7 11 0x48e1f1110e3cb2c204792149ab905ab2cde31a241bcb526bd43c84e934f6214775c86f2d5ea2313a1e6b94288290ecb19679974850769d5a27bb39630623f8ac82887484bacb304849da851a23f9d67b989645a93716d232e91742896974859f891c44d51aab93d4f62151910b2510a2e98e0e6b22e2456a21c52b041e47f6587f79974529ecb21aa79975130d)
(br 68
(k 7 12 0xeac1092a7662850f3898c158886a5ac134bd4928d31766208e694291d18a5f4cbac4c905069828f33112d47642c5036d3c6e2f9ad960bb0520a1acc41a9adaa06a98bb5e6b90879a26d29842c1ccb8e9050d582c768635453183073cc5884d82d0c8e0ba3a827c950aed0a6689da6d3582e8690f25393b541bc635ab061a9103a9da378ec1c9226b6581bc764a4d6cb0b635bccba1969d314a687)
(k 8 11 0x79272628871e46a204529e4bacb0fe528f2d507f82a646588532d0e2144394c9d9ec4386d1ed3210e6d488a53c84f617091ef1742b2c429da2e8873d48536bcd726b1ee8293b1e493bddea0f64cbac7f87b4760a10f989ee26a568841cf26597d8a2153b17c3de2f27030a148e20607cecd6d50ba5889f19842cf4b21e42c62e859887b0ba992fa8510a7962c1c52845c6ea69750a35493c5c3ccc4428cb3d67b4336bcd7277))))))
(br 67
(br 69
(k 7 11 0xee3ea849514c3ad2a22eeb295432f09d9890f9b8fa13a7d629273ac93a0675cbc93858c9e5e5f4a8b9842994772f13a86d25427b0a55fca612a41442c0d42eb050c760686a965e57c286263de562276b1a34d142eb81d1cf6d50a15dd4a4249bc4513988a8a6f113fe460bb3129417cd21a4b14298b3dc8e1ef30ca4283d95cfac1)
(br 63
(k 8 12 0xc349d0324636b4c2865e34c449424f4e952d51212470f246eb4d8bd12193bb4549f542c110540e5e79888a330314248984a98384e9b4415a72303ea76064bd2369c1d960fa9b0a93e9daa1609242068997848c0ca983849ceb83a6d8216f3092341de2d30962dc9c4166e2765f036587d0b69b0b6889eb0f79974314d61726b182594d86f42460a0aed508359b4510db55134a50ca144b29d1e25094aa913650b04fa851a68186b1942b8caa11e61231434d039dbb4528f3093093b4bceb43c9d91182883c751197c0da21122dc3cf73ad867b)
(br 45
(br 123
(k 6 10 0x369193d50a0da850ec5ca112a1851e4743d51e225aa65c9cf18b8255aa60cbc7b32d869107b3544491193b2d864bc224a197b544ac5944b2e2e9d)
(k 8 13 0xcb41d6307b184799c8849ed53870794483293a891ec478f61ed3a4c5233cd15090f321c393c6a8f620ecb3553a35432e62919e49da29231aa284896583b4da891351f31153aec1d23270952988bd4d4b478bac14a5bfe5e0892865e424f747105978a91ea1358d1f17278548f642c4423c7b88bfc48896a44a947888d2e4a142912a6830793bac4be0e0f62149575cbf0e1a32f1ec97d1c9e14175b543e9aa7b262cb048c451da98bba446f9dc1e4f030eb6a9824b44282fc8ceb5484a874a948c943ad522a52311136222309f552c147881a9ad508f91a4e48ebe1237ac4e8f2524e2848fa3c44f64441124793c859895b52e469116210b493daa444d42c1798bbd2ca5d7c93a7a3448953e6b532922149a4c509479254852d3c9212133110b3589d1c3469249925344d224476a163a3b55b1354e9525f172793dc8e0f0f))
(br 39
(k 7 12 0x294c10a614c8fb1c5c4e92ac30ea479aa444d587826e1acb3553a084c5e8a27642cb10f549128f354f22226ac3d0ad318253448b04859784c53b4518298a459642428582ed13a48b44f70305eaa450a445cc47489528f029986f54792a50a16220852e8d136a45aa0da4dbd447a4a8928582eb)
(k 8 12 0x1b414d1252a4212cda7913e2546d358f149ca69126243d035290343ca5aa72783b542a4f1046534883320e35512533ca3c93a1e3090f1248794ad13b53a206d13b476ac50948832a6c8f15c533c9ec6a83ec44509174260e851112e830c44fa8f355522a5271421855293c445083b12a5383a142993b3db553a0c241c7b3ea6c1e4853e8da8f10aa160bac8787d9392724e488f30f8390f21f074290f21f472132729610a91938912161f0721e4d64f254796f1038ea630f098a461a5060f276a82fe7d2991e28325223230f66aa0e9d1fe81b046f6f17a3693a27491304c223c1f4f6254a78f1365091e3f4288ec1c3468e7b81c3c928429bc4be6a7d8891d097d2e6292c45fe4be061f44891ed1296446a64f6772583c9dd61ab171aa25a98a1a8f0a647b562e1131161a443d4a13e98614c1b5ea5097a8f8bb05ee43)))))
(br 63
(br 123
(k 8 11 0x50c14448a152c341233f26296cbe0687897a74b982b2c96a062e642272a107d48a7254cc60a30c5089d93ca998a52a586b5423e2e918479431786b041d7534ee0a0ca7d262a0932912824bd3b8193b93ad63a05b4c85eddd355ac9c829412d63b3b91c1c13245d2347b04fa28423c7b459a48c89d988a7a1542283194c51e7d7589a90a7d145ae8854d64e1d66145a843e84f1ed168952823d164cd84309e2819bc4ee2e4ca1522274368f6c52463d50d6087b0f5393c4854e8f148a258711)
(br 130
(k 8 12 0x9b30cff1fe619b42f986445fe890bb2648579a22a511910998c46061127b3cd7622dd60ca9b0eb4491c44868aa536592624c8850fdaa225e6659f48197653c9b968a913e1ea12b85d90af310397a64448da75b54cb3bcdc75a7213944cc519089a195b97a64449318791975a3e224bc2a6630f13144885265424c53d47badab1727652827f6b45e435b4edfe48d2114a4dcc49c8b9a793f4dc744867e11f39a193991bfda62632326c9194a8e842c8d734f8788525a0fa50ce52125a5d4291f171113e97250a65d707)
(br 144
(k 8 14 0xb522c8ba164dd438387fd2511b78571dc41c77b591f6f87a14112c17590d445a7391a645d0787bc44291e21532bb11d2e5324e83fd83174bc83a1f494290d4267648d0f424798fc9195d2f658994746898a9d2aa91c36232721e1e70f09b919259dc3509222868c13ae8291bfe4e4266e4bc6895798bcc91a3e2e4f0cb10965a22579385da1f2d24c92c462e2e45b24e15cb6cb0da4e5d6930929f50d4e91d44c460e196478ed60ad41e67d47a24107939f5aa9d0d13ea64ee79091c1c77429111dd07788ff3c5a609bc1dfe7d22ec32e5766b)
(br 151
(k 8 16 0x3ad03206572064c55b40c45bd62216316d8645d754f4961a40c47a6291c444585f4491f0d1b8758eb1f5eb1129e92c34af270949114b447d5eb72734e1a575454e6171714f93a064fc8ec0ca7919a0a4b27c69273c496a071d5a93b4b49ba5b1d1392872d4492d4e51f1175c1c2220a554e361b631125b11125b1d7fa2e4e435762e4858b44096485818c523ca08c5b08b44c85623c96590898898285759dc42d122070720e8691143653271b893a248ea230711753e4f0d065c9e1b3d127868f529623291d70b2b92d3ac86cfc61a2f270f1838aea2f272ee1b3d09d81c2c819397590d42de623c892cca4ee790ee8391741da611152c1c88a6e839de066b)
(k 7 11 0x658b30b42479a4632d3b84923869fe1eaf34250d2bc9c6a982287272ede61414c61f2321a2ed317ab04eb47c5c3ad1e274a5799aa24e6d17d96282f513652c3582771314d9222a49d2c878de432c822cc341a5824b51e65cc4fa3ac47662789f58a2127b35573070ee8ba0e1dd1705ec5ea64e647076992d3d491c1c42ec64d9de1e6b)))))
(br 79
(br 69
(k 7 10 0x2848520757081a2442bae263ae1626291a3c81b546a90a14b98d5d1f11879570d544c3e6e570bb0b111257889a4a1479aa1a675a1e8908934ac4449e50b171d6285aa11f1708344b0c3e92f508a4ab72f47bae22f7)
(k 8 14 0xb50f60faa1215aa4ee0e910f2309324786acf4bd06110a57889f5524c46a90a0ee9912a85889f53a13a54c1c4895241e0624542d512f8b9ee25f176a91743cf783a1455cae1e42e42e5e111a5c3e0e2a442a45ee8f21bac23e260eb429bc89a3e1e091589ec579b943042c45fe3546acc43d9aa1f89cec55e2281a46121889aaeb87903085889ab1324626c889aa3d89dbc6a9d61ed370f0f8ff1363ac6acc47b1361c3ad415489b81c3c6f471fe878588f33148c6f373b909196224ee2461ad50ee991962b8de2629ebac1f3ba162ed307b42a063ac1feeb8ba3e4a11736a2411d1208e89284de095619b45e92a50bacee85044d1cf7898a11fe8920aa9bae2e8f1217f8eb2af133b9417b9ee220f6eb08bc9521bb87b05d4291c697f90527244e5b117587b5cd5c0ee2bb11479f5d65cbde0ebb))
(br 71
(br 123
(k 8 12 0x116eb10d609314f4c10a196c45d717222257176084bd2b8bb052325898c464e2d455ea6889ab17899074448895c52e221113cd2c7f2320e23299506232f1aa283194c62317759f410cfa4c826c9e2e49cf11d432d2d8c9856a548c1428d52b689a5f1145a940bd83c8d051e31d5a8f512f88a3b630c254bac8ea4611d75bd4c188c9e8224ecb0799ea6286b54a295b86cbcb1889bc527a292725aeba0c462e91)
(br 69
(br 59
(k 7 10 0x12b105abc4c44c5c3292a0dc4b4482e96289239090db0d62c9c8592f8ba4eeb12a2258a1d4490ea44c3c4492a6d7a836c9dfe0ba3163a892a5d6692d6548755aa0a2d4892e876b046118a7f9a6893c8eb1d52a7d02e98475369135a896cbc97c5c445ff2775884c4c3aa561ea5)
(br 139
(k 7 12 0x58bd4a12944494b4d0b53a91258cc43d511a1c8ca1952429421112fac44349e4f5ea429d446122b11e27aa24b70f20a89a165ce4e91bac1a6aebb10a888852864256cd530e2658976119899118295b85cbdd647226848691257a8eb88c9c3ae224f4b17ac3cb626a426222a5ea7d29a86a5a2a4bb7a9a442e72162eb294ba162f544a1436a86ae57)
(k 8 13 0x22685d8c2127ac4da7572225494244c529750a141bb9a4262f5296820fb253ceee5f297131f8609f4911223d4fb132dc3c3696a4a8ba608c524675a544abd41a52a3142058af52e895620fa58aa443d25bba5ec521891214693a82c6a2f32423b5630f29648e3aff2423c962223312234da5888d2e470d061c45e67a891d2e1b13448c322286d74ed424246f388888bc42c66291bce1e297113ce13511237aad486a1225e42c8e224bc2c48588c8cb71d2b92f2d43aa043e92f8e84488944d2f3ec44b61ec2d68616f16445d72f7a8a54297430e26444adc365e7f93c1bc7525ac48f27)))
(br 93
(k 8 13 0x4ac1c4a89583c441b4759e64ef50993692a25489268758db177a85aa2481082359114a9b42998a793b84b1d622496770f56091749dd63742b0c88875c45fe849570f344983770429125ba9bae2e44d4b12fa591d42686eb839132c41a33f49dff070ea0822ea42829b512174b142c5c8e214f520e25f5749e2eeb2b86d0daf510597a2eeb3b9a4838ed609d64756a224da444c215c889b498a14889060a1d6a9222611d6852e9112d4889b488a152a0de88934bd41c21ac13ae2e44e0e4b496c1e7e3d42f65226c4488d047aa234b26a41cb64e570c318244e462625f57505d64d64e1578b8893064a8ec4c97bacb63045e93489259dcf27d)
(br 117
(k 8 12 0x4f5530b44c898a5c949eaa6172f226504a5c944cc8c266ba92cbe224941411bdfe5e58ab60ea449de97117fc9c4a8573c882d4e1e2a4910f87d0bab51b4888b5969e4549122e92a84a146e07d548fca125e52e128521885c950916b05061489524250a5d09a3b8912ba5444a164b67a222969f4912b897a167d3b9e4b70725a588652424f3687acf4f24e52713c3084f5067293cb424b5344e4ef55a850985272120ae850b67d3465a495eb3d4884c67a889744e5412732f889f55317)
(k 8 12 0x850fb130da42bd42b92345cbe182854d86122644d821e7133d95cfaa9092a13471332305497e86958a1c9e4660c5ca985d1e495af822a6c79c4e8f071b844a0e4b24a83c4c45e629189583c9c1f60e0625d3daa492a0e2264e63113174fa9b2ba444482151182d6c989eb234d90f494ed14d88c262615b88a1a222919097497a4713086cbcba444ed48d2f8992321a48dea849f42f456913c95c298c21f4b60c27b5492f123898ff4365e5d09a954884a623311aa34623233c8de4e18479042623478992548dfe42498a22ff22323939f49b3b83ec9c4d64e4d96c1de5a499848287d5a9134161e20a96a227d2daa45e8bd113113e8b52227d2253679088a5f133e9363fd1d84a145e9420ea44c4c329748e44c3372f37c9cae0c4254de6921254c445949a3a912bd212a11ba460ed3)))))
(br 69
(br 96
(k 3 4 0x1ea5d12f13e26a1)
(br 121
(k 7 10 0x61c34bbc5ca3898a4347ab848485c2d5e9713262a6a569193122323a584c54da5c2511a18909749192325ac6a2424a6a8a90c466f271721e42ec4cf52e6620f289bd4b99186aa16390d59893c93909899ed4b0f)
(k 8 18 0x98a2414646449f414d2aeb0eb44a941093e94b1330ceba38939f4ae7f82d9d658a43474dc82a43430c52c38540e8e195ff572f8ebbe8f740c90c9c44942eb2621424ed1dd66f14a5907d296ba31586859785d14a174fa8513a43ceb529bc3e9134ec26e25ac93a42226265d1fe75a2655d2797a543693ab1097baca4b0e4689bdf1e44c899eea51133e88975a744e93cb19a9ec2d54a0ffada245aa943fd6b2393886b0dee24e90d0cc5285d623a4ebac475d6c3928a1baca6a467b86892b4375b0c509432844eaa5d6414a187a96229902d2152a22444def234c57206144bdd864743453a5d0fa50a54a18fa797590f40c7b88c9f54381c744b65e87897bae067bc4450c354ad5)))
(br 93
(k 7 11 0xb929452cb4f536a541a4a52127d4ea0a2e5da14aa113a8914a689865883e93a5f84a562207d274b644c88a272736a545093a89799ec22542c10792953a1e660a0e7d294b1508849ec891723ec1c18a893ad860da288f6eb3ec452a85)
(br 105
(k 8 11 0x26c1ae3a1a51d36a544d92aa9123416721f4932568279082c74be9d0b55c895095a3c1dd612a5b2d42a51783bac5f4db5420f0520f133e9074a87f9a49b092925362266b4166a7d4e9ec3c9d63d8611b5723ac4a8d67b1054448235a743449e9460e315d6369e4fa9912a28435943170da995c836bc461284114f6878953687c4a8532ca6ac1c7b898f11860a5b3e82130f8e883c75d635095174571581f13e1e2544f759ed3685)
(k 8 14 0x11d308da9912a26c95889aa4c8751350aa90a5309219381e94a6124a8bc9e222a46112588847570839f47a548c239112509a27b6a8c529449e42346227d4c9091ee3c92a7d2950a9d0793e8ea30841185420fa9944b046598212fb1c5c1ea932628965ad54a5c8b56189b29444b541427b4d8893454a9d0b54db06063541e5ea45d4244b05d64f1133e9361134c9f42f89ed04b160a6d5212a7b143130be9b4e85487fa26c14c8b54a84c9b48292a7b4c443e27074e9f42e9aa4bc97a27074cae4354878be951aa476771383a6e06102991111f4d54a8952850a18a3a9f532a90184fb074d942c10c54c835314f64d8448de850823ca642092a7b3ea75d621ac30fa1ed8689035a14faa10c518ab94cad42647b75a75ee5b)))))))))
(br 93
(br 79
(br 131
(k 8 13 0x1133d8c623ab90f6eb33823643337f91b266bb9fe761d69da2757af91c899192f3119d847c85fe2323ad0988cec4ee225ccbc5e86d42bfcce097a767d7594b117b93b0948c825ad72f039dec25daccf3b8892d7fbac828857fc843f4b22e144995a91722e25132284932117a4cad48ea2e47676235fe6d33882ae5ee24a23642ffab85288c90842c8666ff27a82cec9ca4281cbcff3716a3f831d7dd606ba59eeeb1fe220fed15760a05cd5c473b08d9dc4c3e9799d93b31bae2e28296c5c486973724a1ec8596cedfe97)
(br 136
(k 8 14 0x4ed4720a90a5f3709da949b1b42f662eb82a4317136528254fa3994b1712ac33681f44d5087d448ba4ac14fe1f51d23b4d0b6a4b3b3ea5e4219caf91c508677f97a6f04aa76768ba5dd6850fe3fd867a826c479ba2e7fad8829ee216b6284d67d4b82847d7b83f4b09b3392f8b8890d6a17b9bc0a132e767d35a5dd69909b5e9177f9171866dad83fcc34ea247b9243fe2e619b6623dc37c5dd68f2423fcd304934c8e37d1c20b31535ff3733884c4c55e273b075c0cdf2f3b8077a1bae5e276ebcd88b1b42fbaebe6f4ddee1a4a512a5d242759f422651414fa52a752e7b)
(k 7 11 0x17210aff45c8ba42f7ada2423305a5917142f737bac13799a428925e9a15d1752c9775822626ff0f63fe634724275c5d1f252064de9a4dcf7428b94765e10b3b2950d8bc6c9788f81fd2f1b9dc744b8973c8eb4a89d9d69790c5e1211f4bc740f24ab4d4a4bc5e1a51d3723b2f14a26c4da773133884ced2f1f099a96764cc4cc6e894d8329bc9775c5e0acb)))
(br 75
(br 121
(k 8 12 0x4245f2daa0a0a83ae4849424aa9413abe2124141e2e9b20a3c8811168210c416a6a5cb4d20b54dc851aff08fc4d4bb495f1b67e41426e264f1118991347e0aff13a5c90546c88acf132791f2233749dff653483e9372109b1f56a52c4d1a10d5a943211e6826f034bfc41e4ecb0fa4abd56a2e51116af558823cdaff0dab9042c847f3aa6c368fe2ee60d944cd06427d5095c508368fea17f8409b4426267fc8493a8a5de267fa74fa16c851b4484fa36a84849138c90990a75724254a7b)
(k 8 12 0x58c889961433bc444d9d6cb304378307747ec64d9d76b1821b4eb22619c8f759365b8891326e3e26c3c9ee2fe9b93d2b82bad975307d2949b888531ad32608eb1425c94a4d8759a753139be88b1d82a1b7b2127ba431b65cec9e83493652c445291a235630742883ae43dd42a54c89b29582630a129452a66226084e9432149ca091b3b0eb9394190d2e0e2c499162298ce4c9252851f111364a94a44d2150b04a0a0a8b8691628511d18a8448511a586f0613f90d6c9ea7f4bb5850c852724f4b31c1cae314993046293260dac4c850c858267089c7cf55a96226c3c9f4449a434ac44e8d2a188846ac5828f378b10a1274d21329d3e94b1114a4791350b049b850cde424de4e1425b486264949e963279dc1cf6ff))
(br 63
(k 8 13 0x254b90ff4a8b982a250720e19c7998699099829bd123fd729b06099cb69b90725e0ce0f372b84dd2ac17981f532eb1114ab05864141cc698387fc1c67c396c388cb18639c24f54acdcf6a908ecdd077f84466e29a4ccce0eff083bfd099bbcc7fa1225a8ea260f170c11333d983077f88f8b93e42305211d60fa510ea6d8393760bfc3686090983cdcfaf3076c1e5e20e47bfc759db2f399ed2a20e99bac4e66e1123dcde2212f999a3211a31d83bfc2430723e3b52d90cddfe84bcc3acde8391e41ceb5ed331782a841bc838ee794d9070f1989078c87786a24868f3838eea1978224a1428f7111fe4ccf70701e663374484cc479b9ed42f3828c320eff11af31427b035a860e284ae3302c2860ed3186434a12b91760a0d2aa5)
(br 71
(br 97
(k 5 9 0x2249918245d12304854aac479a2e212798dd0a51d2f0f6758eb0997f99e96256332745e229d)
(k 8 14 0xed20f3307788a744c89937906287118393382bac3ace61f4eb4e86d46cc10caeb06d469cd4249d312f4c110532bad3717054c9dea17a2f51a16d32a93e90708316e0e52d8220dd6a91398388b60a84d216b83b4c83a96334d8495126099c0d3532d8cf1703acd188d2f0613a50cbcb1a9c9cde222b995b47d33cd96c1527d112992dd2c6095b132b9d4cb637899b04609121bdd711a5c9c4854275895242a160c5c5882d88e309a47350c1c960b67d2524c8a929a4ca86824aca196c9c44e220da59424849cd43073dbfc4e8f511333a4eff1ea3d4e612745cdeff4ecc4da0ef47212379131be623fe7f273d89d09d3e8d252e4e4855f8bbfcf524e57e2e9b448a911c3da6612c655087b4e96c3d93fafa9648511849cc4e9f44fd872da6e0ef3))
(k 7 10 0x14a6f0cb52c5c5494a60b0c142496094a182571ee6e2949d3787b284a523bcc3b4c14454252860a8465a941d6792154a638b8234f6a929425eb5a2f0d4ab058683196838c13ad0767d3341899b2cde21ac161933057839832114a6f1072f8a912ab16096de69b)))))
(br 97
(br 84
(br 67
(k 7 10 0x10f4bc4a8be10d88b149517d332310a2230f21e673ccfa435273dc2986b1fc5b79c3d2ac121a4c9094dcfe4c5094364e4144a923117b8b5a52608be950f29b879ec20a20e22953149187d87daca620c953d49ec165e48c106f74ac4509414f6eb)
(k 8 15 0x1cdee235d69310965882932cb3cd4a16c2da4747213373d88992aff25a2c62f0d608235622c5ff11424304ce5a85aa54b1bd83052acb8bc364e086cb26e7b08d52a0c88c8dee41484cf41ae523aa34889f5d68b0673b8fa628609e6774a92725408d3b9eecb21bac9792ac11aa4aa947e32c3e9a305196f70c13a94a952b82e9d4979eec50ae7ba54f6106294ee79082bad06878b9c45a2f7084c9cae3b8a57ba55260ee6b1f50d07b0f6b1cdcae8bd9c43499608f61326745cd642c33c3cf33d0194af37296660a59b95d1787c15367f1aa354a594b33b2e1e11719d970f0fe7ba1e51918f723286b54a787d87b2d4a047eae3f2463ed0dee3de5f1121282b2dd69f))
(br 82
(br 63
(k 7 10 0xf527c8895c4451e4de5e2447341479cf61e21b3d304f34be671712f0d53047f377591730442a6ef3999dc22c889e65e4650d2449792648c4f3ba2d2b2710d6a8eb1ed2608e8912788a64434c20fb1193b5516f7)
(k 8 15 0x48bac489cc9b08cc1441c5d966a87b162309b49188911434239724a8793e895869b44aa448ca1a6a98265ad64e56d230c27b0d1a690a4250d4ca6acb030c5d2786b046086a4290943491c986f4dcf6f3998f749c82b2cd53048fa8648e5e82c45d68b0e2256cb8292a1ec26982959389121447097c64f516282dbcc225f1909d2459660cf4e62133d42c5c88c9dd623e7890a65c3c86a463c5232b897bd48e0dd231ea477586b2c48904f06c4b1e8749b16221442946ba445e2572225891e1f171234ca6a4b57348e2e11eae45dd6770374487732c8e34488c356221a7d21e86a26262c4848cb8e95d2b2745a3c7ba328689104161f372ba2e8b6588bbac73085255d639a44878857ba2e229f))
(br 88
(k 6 9 0x608c11824f23a79982854a92749a2c759222553a1d69542898a2de60f722e8b86a5582870893053611768a74c175875222428698b834a14ae49cee950698889542a75168f)
(k 8 15 0x1b4891fb2c7b9aa9324e43d0d0ca4c4fa756582470f3ae4b17073879d66749a3c3ace60d6951d475b144346e436268945886b052343cf70f448d963bc9c38912f1028a5646933f884c9c93886c9d163ac75c3ce7171473384f489399e33327b0f8bbd48489588e7319e1e75a4c3f84722f2311327459d67747a644498220acb0ed609dd1624a868d624e7d9092737932c120a0b26749cde4ca24fe9b123878a58f473758f7494eb4c8eb22c9b6aa7c1b5162246d0be933f843deecb1273dc7bcbd968b07b224f74259649d0f79a1d3a0b224d2d8f893bfd0b6a9fd3624475a66f51e220aeb079338ff0f4e823f333ec144a4d61f4f30f45b2c3b905498879ef233ac7348889bdccb45b553eb9))))
(br 105
(br 75
(k 8 13 0x889ec24c7b358991ed0e4aa4484bac8d850a2317758a124b2306d688831dc876286d18436b448b50c44f61211de1a1230d8190512176a2f0d2067fc963e951da2629186a243ae3a8687b90a85aa11d50a9487222829110952862f1b84bac3d911418ff3b50335884cf5254a9129142ac41d643926254874dcf5218ba060993dc8c54dd690c5e0a0914863aff037c5d37056a8849271d48c9e93d8e849bac9158c5e3607f8ea42899ec24eae2965a6585098c8723a58a4e3625b3128537172d22657b3f89b4893d90c8e0eb9)
(br 79
(k 7 12 0x13307b2ec4c458848dcf68709924503889fe1223ace6991253ba2e5d89887a22f50a55087d3b66303136ff43888bd43d89391a3c3fe4a445ea893c876a2e21ced2af3310a4f553173e826d0a8988cc4133989c59688c660abd103388498da415d6a399c77478479b44792aeb4cad443887628a13693a16a9987b32c349512581a24a16a895284a693a212a18ec44878ce43c6d0ab1)
(k 8 14 0x11d1d57291c1c4aa0a5c93b45ce63ac1e60e1ee0ab94e884cf505549dc2783ec752f50893b1b1d464910274ec8452c15095ca1c87a0a07b86c9c8797887a0abd14ab591a3c32dd651e0e1ab572ae37bac4fd522146649e4616a333789116a3e8bf7125497077f85aa6293c8d1721e83865c3d1fb18718ba46eb105659238397d2622682c8ca104ac8d0a4eae4768ff414754e922b13d82260f05093918991bc98943077f87fb544b4de4c4b250c1e2eb914a4985ec1dfeb53f882921416469320e414aeff04e9dc4cc1c82a4e46111828918995dfebd47840c6e7f13a46c3e91250c1cfea520e45c88acaff2b8839f461349233daa498a2e14b1784a060f690bfc44c15aa4751748e3613b2142442a84274df3183ae48691140cf213a6f22daa3b449511309da9d05943622793dac50e9b)))
(br 92
(br 75
(k 8 17 0x416073747c484734fc24e7b1b8e8af83fa4dee9ec760e3ad1912143cac51526a5c7e0b3b087055a695e4e2631929aa0c860e4ac95c860a4148cb5449e867b0fa2d67b4187bcc78893c85e64ac9f1ec4b52b4393f4b09fb68f6bbc3e0a484870a0c850e4fc6c484914393f4b07b24cae4fc3e0f2314529b41909197a9430cd6b28295a86937b82949b2b85d12643ab64ad844ad3499a08b4a731b49e3a116eb0a2cecd6458911e5271b4fcf42e932a284a8db4da091b49e3b21848732552123a90c6e0e4c52113da99614b52627a234fbac9592608d3f0f82c5c3c63a4ee1294850c6529ac8282a54a6d2919ac50581849e279136498a526cdf3f09d93cd60792f9ad3e2444f1e5271b9e85aa04a51ec3da7c1033d8491d48de30f829434ac4dd5d1722f5b48c41cde45c994ed3f1b1e69485d4ccfe430b)
(k 8 12 0x354c239843d278e8f47d45a943ad5f23a461ec939249987a7448d3a52846e469d90850c1d228704f21c8b5092f42d0f0ee3c90f234e9fc858579192109d9bc1440eab313b87f40c2473352a2d0e9b10f5bcfe41dd648c41e36879fde221c94d2c11cff2f819170dc45d234263629b2345e1e23b538199c48c7a8d90907982ccd0f7893743e067f4e832a74266339850375843d0333d1c87c5cbe6b0ae20b398b9e41947b91a1281a1d169f))
(br 90
(k 8 16 0x3e8954161a37c5c87c2c449820fc9395de620f0b379fc23a82ceec64bca0a5f1748dd621f7b136eb33841cf32710b4168e4c4cfd0e2f0f398759bc1e452a462f0f02cc364f234592317c6d3fa4c424954849397787bdc0e240c653175c144d8eb8c89543505604e646ceb9c9be2e3dd231ef172464c9361cd4b0d11d4d9ee4c5d7050ce39c2526123a0c3d09121918a584c9de62123f889294e70f85a3c4154a7a8a5a78f523687c24e6485051d536485051434ace64d8929ce9693c244abd5e613b50e128692b3d05b1aea69da57054840cd3b9ec6c90a0a286958ce7b0f10575a7654d3b3581b45bdc43dea2573f2422cb21a0c3e12f30f553d0f27a764ec9b236b48f39fbd48d93b3ce7f094aa0a2649fa6d0990c2cde06a7d2468bb4435839a76a29ae132114a225d70521a8281dc891ad34998bbdd2697)
(k 8 12 0x2630d4651109e0c30d458e68703da833d86a220f3359bd2242c26d3d859bca09ee1e971ee13d0e21e4612731bdc7ba1a878b84aa5e168f1d614af53ad1e255367989d87d7a9369725243c4dc364685a3cf60f61d43d1f67a4c4f27bbd4eb09f42e7a0f6971d6934ac258aa90771bce621d422853a3ad251ea611d6991fd52131549fc528ed4ea1d3620a9b23a9113648cc10f27ba647b9f5eaa909e093225ea93a647d12679a171739a951e1ea794144a4612860a4393a370f241d03439523ad3a6725e3d483bacd63d4f240c9d439fd3ebd)))))))))
(br 123
(br 83
(br 140
(br 97
(k 7 11 0x489e72d3d482b2c8d89d248f532c4f3f893098d2e26cb488c1276666f052d15212968aa45d29f22e244ee7a89323af56089cc745585b4b890a5cbf1765cfc98827686cb8b917799851968bcc6230f0893383ea64891ea1f5178ea54fe48576111b6a352d1962ce367d8fb32f1a7f10d60967332630f5487b2868683db448998b2d3a0c17da5a7726255a37111f68da4c3a8771bd4a448998ab2d232f)
(br 139
(k 8 12 0x12b989bcf927e99a5632cc71d27c2729ed4e3a1d31d7c832ebf53088ce6a72f98a1c81956608f3515724e47325e9caf503039ccca240d2214699d7d2f43b2e3a22c609175d2a4959314aea65f20654a1deb7722281855a3eda3061a515723a499c452f7a93328c7dba430a72959772f8ed8c3cc5d9bebe14b7723b5b286f913dadac651539a9dbd1e3a44b95355a06cb9f84985bafb2c2956abb15332ee611148a3eb61bcaa184609335b3faac608939f87aa6487ada86fb97c9c12f454e6564c4abcf45154a8ece6a613179d1455c9d33af8b0a7223aafad4c63e5574e526cb09165848b2cde1f4911223e98d1eab9f93f13)
(br 151
(k 8 13 0x1152ec7303d18315ab96b771f257623630fa1e6711e6a350ae446d33398adacca58772ccf613d56c1b18b694b9caceeef52d67d8c285a9ad6e6622c912a226b5b9ccccc25d88b4ac4cc48d25351547fb5a7c5ac7a97afbad89fd7666959ece62a3335bc2db51999ccb5859d4667390b327cab998498e56b4bbb8a8861878bd21cb9518bd5ad745b537ae90740a9695daca88a9c467333b1c74c68550a8a96b67b10dcd8b33eaae661dcb32831579856d3d99a948da45f2055a4a44c39f6b51662a35d54eb67ccce3b27)
(k 8 13 0x1670f41d0515b459665dc4498893a3c304fe49d1337cfdf224e99ce499a1ee907f5aa1f078e90f2c65e6269f8893314b56d3fb591321cf6e924e8794b89b2c938a521c4ba44aa07da9c9cff0719627f134cdd249d1360be49989cccec6296914cc5da7e260f67f93c46beab11bb19331831b3fa1e14288d7cbfa3c4457f478ab1566fafa464e50450be4a0c3d725153d444438a3bccd44887d52e6a3443ede6a75f2a6469539ac3e26f3))))
(br 84
(k 8 14 0x45496f3086ad65e2fa4c235e658a1c43d9620d338890f4551122b3d20a13ad58a832a74878fe8d88cc5a22227dd243e4fa48cf52a11a32ef64fc5b311967d2929687d2964152f45e873165c3c3d8b33e89d27e63330cb219660fecb4ba461ac326299a1e14299a7c286628f08b79c3d0e24cc31298a9f24b22a8b488a11f227e233108f27e230d3ec4c45511b692d4891550911688f92b248c567a05ddcd3a05d26a1d1b1103f244c1889f48aa2260976a198852e66518fc9387b22d2ea5c0c4184b95851a1c879f4f6266a4c3c83459dc3d9825da861aff087a4f3197852e1b3321aa39c89fc549f92f2916a4682fcbd4630c8d6589ea6a7d60cc62e0f67508f2862a2848f3daf427e9a1666511e95a490d0f647a1a65989428d133a5a5249e6208398d74bd9a9f622f5)
(br 70
(br 97
(k 8 14 0x10d10d484da1bde6773d4ab845e8aff2d886a2515908ff16427e870d36c44aa9119d91b19646e3b0d444ffa288d91b0b2cb8b865c5e7e5f1e68888ec4d11748afc6d27869bc3d45b5d8f524f113dbfcda22698c5c6a863889bc50e2f3f13749cf6ff9088884cd3cb71b23629b2c7b3f87b22ecb2bf1b87a5c5984b967216888bcb489c847fa4f1d12f1fe4e2cca51fe97a1c4432ca622e531deaa0ce9f04f219e67f26c55d24bc8bc6c2665e799dc299aa9314a1fd2ecb17f339554ecfb9788896c938d89765c9c3b8de3c515338fe0713796d2f4386a4407f26cc5121651707fa1bce1a44c98a26d129629491a1c36229d)
(br 72
(k 6 10 0x819be2ecb06712e711f61ad51f24a53e10c659be2e7fba486829ba47d49bcc24c3ed7721899a5a1e5e7f82f8ff2707745bfde6b314640dea1b47f9dc4ecb620e367d935d2b1)
(br 67
(k 7 12 0x5ec5c7a8f53fd671513ba78989eb1d9789596c16d627b7f92f9ac0c0ee50ba63a4b47d88887965fe7985b3cd0f24e4c4a32dee98e9117acbc799038892774bfd6244c88d243887b88bd49aba57a8b03c49b1d0f68dc9dd29d0592d9f6459a223d1146dea2b6a5a5b114861a08f3796c59a8c32c7e478ba6d10d9788f89903445fe5909785b518f75f0d1aaadf27889e43191619488bd50d36859519c662bb)
(k 8 12 0x22ef140c59a5c1ec79599173fd628b2364f8a8cc65e262e97f84b94d98ba51b11da8aa6cb8bad48e9e2689d2262e92631b7a86122449252449e2e9112504c2d51e64492750e5271868799ec4f0ff45dd25b079bfcf6971117992f3fcf68b588e941cf31e63cc285e6493da2d660f711037c5cff2d943311312587fcc51193c34f55da943cdd249cff3cd664b8f112d89c84389e22af17899ff310f1748816a850e832938c3445d9606f96c5dd2f55a83fcf7110adc452193c348b8922d883a7e2628b117fcc41fe5b88bd5767d))))
(br 63
(br 147
(k 8 15 0x4445a9e61ea88a444ba95571708e85b2eb2c4760e6f55861923151568dc45e606f5c98cf31f283222c30f541cac3cee68b02da6aa51aa91479e6ab8bd3c83907a988ec358613b6a986fb1822451eab8bcfc1bd8222a4b622a507d8e88724622cb0a996c60dee3a54e2307558e913f65c743bc55861317c8f6156f948c449ea622ad2261c55e61112853d55bcc868b950a225e9eb1b8bd7c39a3610f0d1dc0fa89559f6b310d55c5e661f6c39085c9bc818fb599968704354a4362b3b2d847659497db0c2628f172329749e40aad22096798b67da1c7d97a7b2623d9e64b498c4443a85aaab458a507d225224c4889327d52aac43ae488b0d3a3cc44903489177a972ab04ec0d4a7b5acbc1666eaf8832873757ca19aa79ded1610d37b04830c64356a7b9d847ce456cf647c444e582a0a5b2f2c6f3559373ce56ff)
(br 154
(k 7 11 0xd5329159ea84508cb4ecc4969e28a83eb049e9cba48182747d97a2eab8885e98315183119d84bcdc268a1445033ecc45e89750cf63aa50fa4b54a097889f5821133106347459554d121e7d98b2d3ac32364be063056d20e2e25c6199d1708a4f91d4dcaecc5824b9f622f5)
(br 161
(k 7 11 0x81ad4c118227c4ad825acbcf73b1423548b3181bd3a7322d3eb916d2f4e622e9743e56222c116a60a94f62233722a5b2221dcf38ac3d16ff21e379d20ded54888bcbc12f771be9e87c6c2765ba99667b8892f0f1488b2fb3b88ae1c4565e7ccfc7713f8798d96c3)
(br 142
(k 8 13 0x13b4b92f78cf497d2465a0e1e35b58e5f310f5272a19e865c14509975f98888a92f50f5559969dcf43e8cb48907415433116ddc57d3d9987dd249c9e33d2a6b1cc65e15b5adf696cbc98a735f9d92f3fe561224d09dcc54a48a842ce7a9521e8b99651a22f514683ae42e24440bd46a93b83ae44e4faa121e4ba545b6120e4b6921947d989079e9649e895bd465cf4fa41c9ccf497cad4241c7ab04a37d84ec36a865ec128c4ecab50a07070fa509225ab2e626f)
(k 7 12 0x98a530513b0bd45a7681cbeee2f50f14a619fe971fea325a9137850a0e576632f4ade71521e8393d2f62b2117a96a523e5394545e9427aaac3a5fea788aaae5f3b9e8356b6b9266a995723cf3bd855582f5adaac7498251cee621f47acf44bdea61cc5f63fc79d044c4b98a8a37acbc5ebe657171d23a55b1d33b7f84bba58629b290a4d74555ecbdea3a60f11)))))
(br 147
(br 42
(br 127
(k 7 12 0x2ac7aa0621a45cce227b043aad822845269696c35aa13335496b0e970d14ba6a2b3733830557332b2a6888c36bf5b2826acacf77f0a592299cc6224b62af30c18889dba45d86755b052d0ee45d2e1a5754122a86d2e632f12e458c19992230436a5d2d1874b86845a462b43)
(k 8 12 0x9122a398c6445275f1162d91b1265baf86aa2c8e962934bc5c23b07558d550c5ecc6474b149c6e2e177110db157984896a4368b170931223baae3b0720e7b0918884b9226d8abcebe6f15f2ae1a4e5072ac32c6f86b0e3a3ec7ddfc5aaaa1cebe2fb2c37d0e2f3f1318886d5961a1dc7919c40cda398ce6f9983ee1ac3908a1a945ccc486d341b87da1aa51fccd214591d13188a3b0d5d9290bf17242b907b0c132c9e931e28b86a956a1dc33916ab1aa0b44d174c268a1c3383699c298b9338b6961b562933cc598fb444b13cd265f18620c937d8c155861bec49942ab338ab218ab22e3bbc5032d9bd232f))
(br 56
(k 8 16 0x16d164bc5d3f041b062e8f0f63cd762f51626ebb60bfc0bd44d3441be4c21bc3d9867322e4bc8f7f9866112f3d986792d85e8c239a1c8f21ab990d9fa54921ec8710e5f14b88a5e79bfc3ed0e8f3681f5f31345c8f1ea5ccbc1cd12ff458c3127171aa0c622ff04f9f91e0b6c31edfe6d4b87a95f3ecdb1722f131395263b0d60d14419fe1ed1e1bcff23cf220cc33387b22e8f399170f53dcbc4dd7aff45ccc5282c5165f25a7aa3c5d9be2e7991d0f5a5a5b0d7fad4368b33e8355f665b04b90cba7bcc45bfc9e87abeccba68b30deb586cbe621bc9332d2e087478df173cc2cd0e498df2f8d8c6c351125e3acfc46cb67d9bc86bfd8691)
(k 8 13 0x2ea2c8e4bd7c45879a2ccbb986622c589225ac6d2f172568d8498fad54444892e2dc1d5650c5aaf62aa912d6e71b8b84462f1b222bb7989330cb9911434f5a7c5c2e5560b64baf6ab48c1c25d178d9115dbcebe6f01f5aa2771d839bd561bd863ed930e60e75f2fb2c7d997438bcfc5292212ea520e88a44de036af4834592e5aa9465a45e63ec8b1ea88a44516363d5f665b044992a658e932d1b7aad454d2d32e9a888971166d1d54a2a6cb4e46ac44faab8ba3ca5ab6558223332d6bf5b21b2b3d84bb0486942d50d5ad8a69830d4545368a99c469667086a2a88d7eb67bbf9414b495d4c515318897b5b0e98ea2a2ae234b47896a970d18315276a5c46862771114b98c55e6ff)))
(br 154
(br 56
(k 7 12 0x8a9245550af458a2c74897ba532bb0da3eb0445976609175e82ee22e913e6096b313ec4c379e6276874fa5e08e9f50e6d98a7a0c28f0e94c49a895a9411418eba4474da09312c74fb316086d16af31aa588e98ec5d2ea507d13f2f9b498c3d2e3e4529131d60b0c52e722733b4be0630421e632f87874d0474cb45893f2914a294a1368bb284fb318b88da2ebb07b3994258a2c0fb0f61a5e22f5)
(k 8 17 0x4cc1d26d1f5825d907a793f3b08f98c5c1b4bd6093a2f49d1d2b508f74a629eb04fb13117748c14450723d2b46d173cc8b9cc23d3f27e2f7711e8390faf844505b7d6c475972b50e2e305e74f9885be6225ebeab16af345e261d250b04748c15aa661b48ead4bf4f0997487d2751d98cfc5a9762d4f69f9da944447d448995d911344894b83dcc42c27387b2d3ac32964ce7281860c6e1e21e89aac2636f368fac31532c54f3793f3b888a52c41b532bb1d2970fa21e7d2a26d8eb062ef5))
(k 8 10 0x21ef31825a9772f0bb3785dd3cc64993f171e625d262ed5f3787b122930fc2d9766f978bb4fcec20a9f8d8f9256f325e4f5e7310de2ede64fcee2a2f4a140d45207310fb97cee2eb90a5254898684c92b115d86f1294fcb717117989054465b0f4b83ece69f0f12d92e6f48b0c5e8a39d888b0c8b9034b61b2b0e73b2d843c3ea5e564b55f2569da5e530d45451c44f64541d4963d9dd0327a2a946a1444979f24faf516ff)))))))
(br 79
(br 85
(br 84
(k 6 10 0x4d97a22f511141a267d25e2141947742b0c6911e3d92e7d88a0ec508526a0e487429f6223adaaa1)
(br 63
(k 8 12 0x48a24a11421f6892849b49088bd5123fd433720c3557f9ea6216a4d8383eba4d541c6aa0f8d21898c5d210a14c8616ac76c219ca31430737ae44c986102e92644e9464cddc5a11240ba4a30d641a64861d288d9c7487d30e2337277073787f9ea3b13451a0d0ac50b93ae2e2147aa2a3088342a665e59c2f247370fa75986837491d042d265e4fe3aeb8390312e818c30bd84a48c39b9bc21dea7584d20d868588c642765ea25d6355867a8892847a889758ee92146fb22c88bd46a89714b0e6e112c33ad0735)
(br 140
(k 8 11 0x2235110a33a5b3908525ec64449893388e5e267d11d9792f51ae4998f622d0f74a0e2154628b1d41d11bd9332226d222a3cba1c7a8ee4b5d24bc1f92498c3e22c31d6828eb21d778b8814544ace421e3a75a14455ea50a665e05d946fb43c742656a99c4c142a9cfc2869296cbe3aeb838910eb4a922a323a5e8914d4653ea14618837591d89a6622551ea1f48ba46262ba23ea7172624bc8dd6474abc5d37618912671327ea993382bae0e1167d24447a9645d5f9988ba679752646eb266878ebbfb0e2263)
(k 8 13 0x7a889748aaeb22223c8375874a2e267d112c310e2c6be7c8b38eeb98b8853fc8eb2e870ee44ae42863aa088ecdd0d90a665e44c90bfc4b5863d56a8a94187c8c3e440ae67a242619ea83102b99892d486271704ded69711e8b8793110ab15183eaf43ecc2618511850e8590c75d23ec4391d9dae42067d5aa67138386f22c28e6629b318bbfc25c618b916870d2999334c5fe2665ecddea11f1711733899f44592e4a91307d36a241fa1e9d4288e8fa4ecdd0d12f134cb0e22c5))))
(br 89
(br 81
(k 6 10 0x8d838cb443a528d75c443fe6e8792eb51d612a8d3d62212e9bdac7b13743d7a42d4c5ad0fafcbe3a1375db148d7fa644c63226f6b091628567b8e9313ac06eb61fceb077af9ced621c733dc765efb)
(br 75
(k 6 8 0x83a1cb922220e994850e7faec18711a19191861c533438f812b11a1d1e0eeb1119b88fd0d4bbb84660a87a16be16b1d1228522248a647a9d67c86321ac38eba68e1ac8eddc4f6fe2166e1db0e471b)
(k 8 14 0x11e17d1a2f503389cc62a866710d3b9267590f21aff688eb3d503215324543f90f62a331d7dba47d87b0e23da64564612067f19d0e11a8cd250339bee3a232fb0a5cbdf64cc75d7071862663a51c3e9335b3d82664c9c65e4bc674b1870f75c4421885398363a4851d95b7582c5eb2325e918c630ef6282fb1eebf1d6289bd1c61c8e860f6218e6454ff2f22a4988d42b0c4c67b238cc6c17287474eb83891a351e25e19bacff68803338c465e8f97218c4bdd61f8ed2c0be42a1e3a315ff3711f88895504da90972215157a8c57fc8d3246c31c6451636a99192352111a47d498cbae5f1d090cd57a7a9354854539890c7505bbc8df6bb061339763fc87c8dd20f23d4f6990f52f9d68f8d897893b1c741c4958ebae0eb5)))
(br 97
(br 76
(k 7 10 0x3686d38a241ce46950eb314faa913d1771f2e9114d4da2a51a25f413c447e4654c447e13536aecb516b2f12a629531111bd4628758da5f4491d242c54a87597c628f28354a148a9d63692e1d67f1acc55486b3acd50d61ae4675cbd6a77)
(k 8 13 0x2ec971fc44cd4485765aa34a909d11a36a24955d95223e8d2542767d50da286a9486aa47f110fe0e32908b468fe3f5296a4bcfb435529304b90d5dd0ce2286972d4fe0d1226228aa1abb2d51a11a389fc86a4552770ba3e877908da4441e8e61f4dac50eb4bc652a03b8da815d9160d67748b1424c774887d459fd7207e7f2344b8911068b3f891469743ca32448888fe20cdb1b4b89522522715283ed438b9fc8991f4b62e9d81fc4c89c5cff4689748b14488912e9294650d38a556ae91234a8314e295234da222891118ca548d758951121f6220da898db148d908511a4711fc489dc45a5e273198da0c11124636638c8bb388fe89528269071511598896ca49d3e90711027a9427622eb3ec6c43d165d90f10f2fc8d1529a998fef98db155285))
(br 70
(k 7 12 0x47bac37bfc14d124342b7f9d699094a631722ea32d5ea2154a346271b1a24851598a1ad51f225b1391875bec3ead4a88eba08a190a663b070ff3ac758e63e9c43d4eb91a54435124ad75323d4ff0eb4ca841cce28f1152466d4ca56820a357e266f0774487d4aa5c44d1e2850a276afbac4ca5423e8b138fc8e2e28cff14241cd61f471214ee47bada311)
(br 84
(k 5 8 0x11326e91bfc47ad42149b9f63ba1d8a47a8c91911454fb42907297113e88bbec1f6232347942eb)
(br 98
(k 7 12 0x505173eca30434d56fa0a2e7dc841475325b3b88a3a91891c462e20e5152188b4498a47173ec4c8e845be51d74917224875191d28532b90994ece25a91391a2e0e2a30a34cd0491891a3cda51c5e22f516a11d9be5d324b513099a0c75d228a90b444cd044bc5e22ff)
(k 8 13 0x17c7311268cec46e620db3b8aae44bcf9133238a89925a3eb4622eb1318b848eba9923f412471788bd43a45a932eb44c7dbd51e10a52c74214a54b5d64d1d6bd131438997a9b5120daf52954220e9d1327d1ea528fb51483d6dd6891ea29676a131cd4514eb9c889888888f640a547da25462544a8fb83bac4aa8d0a1d6899eab69f4bd4340db390eb91d45294a9074bd1144c75321075ccc44a9120da97a8c4cc1d7241d45132a343c748b9173694648d17439174c473c5917b1bd4445a2247118bc4c26b114a49a8a54d6236d3e92345e7a223179682969988c8d1725245f2e254a1afcbe3aeb388749334506746c5c9268a263233ed1736a428707125515918154894cc8c4cc5e2283bacc719)))))))
(br 63
(br 85
(br 92
(k 8 15 0x1169912b3ba0621f1d658506771d48e0e97121979f2504f9262214da44cbc8ace62e13244c84a11333f1e63aa30cb1464ccbcd5146ff8e84ccbce906a9d32f4593377256116a3979bc489f61b532858a953504f127b1d045a44ce2f546e9028d0b159e867142a398b54455313edaa4f53220610a6a9bc998ad3c9d9d67751cbe2e2148aa92991318ba463c682454b32965ee932c4b62ad5878f90b53ee632329e206fb48d0e5aca0a9481d3c7d94b2f4fe771d83d447d9159e9174fd7f22b2f6a89940d963e4a09414889dd056b1d0935a90b2383c9c5a86f3090a45c2848142cbd461bc123278ea64415239991d28df685838a8a82508b530e631d4159719)
(br 65
(br 127
(k 6 9 0x434a1111749117a8a3091529746d448a50a3459b44c90a7d50d444bc9923e2222488a85e7271414c861749e618445d3ac31f622c5)
(br 97
(k 6 9 0x3eb0460a441f4da9d00a31136b2c88a153a09d8a94532c510a26485159114cd964448890aadc5c82a228ca1b3379836c5c8b05d4c9de5e89)
(k 8 13 0x22442a8481c643e87d2754244813d0aa12a865ddc1f62265ca44349ec198c9c26aa1225379884bd82a125e1f62e8f08ab05425186d47c76c64d49aa26760c67d26a2231d8ca249644488cc52b0630fa8513d8226516a110a435328993a940a551ccd37af93344423c87179791128c62a228bcbe7632d0d45440e5f1704f11a788f48d5b11722b2b478ee9bd8c14a89a898b3b25e3ba6e11eee206699dd7c32e062b6f1112993062e091a99173311f1788d3c9612388a3c44a2a88b2c86a2a1747d245326587d264770fb1722e232f93bd48b842c5e7e5193f0c688d7e0e2c61deb653c93d6e771714a8b09982a0f3f978a313b8b8558acbd8a45442c5c3b8a3968771d32d2e8da4ecbc22a779791d9dc1d124fd2f07d989634fd2608e259a4d5b9c5d1eeb)))
(br 101
(k 7 9 0xc1509126f033a74b2434da7d1125054240c978c85ac6423d6a8928488a1a7d93a445a93225f0f434fa264476be97878952c1a99f622f50979ec6d4e91149c1ae1f3f1319398d1249d0511d86cfc4364e633e93f036c367f2f25ceec3)
(br 155
(br 20
(k 7 10 0x132c313a4b9327d0fa1f5522152e085476627d3a522b310a0ff3acee8b34836a3a851328b5281364ebd20f1d27522304318d685264faa111d10abd18648a744e94a21523852884ccbc8289787bcd07ac8609332f25e9d8998ec1dd60918389d2f5e6852647a9196182ea14619792f123078eb04fa89)
(k 8 13 0x4e9a4439ac3ad3a429f424475a743fcf6b59e7333789d0e94e6be87a0b1d7d8eb3fc8aa23550819950e3fcf51d2eb3492237295161824292b22c7f2f086368856099c445fef33ea842754a28507758970973e8ad822d45aaf4439d69d3d87594a452d47f9d68b519313d46b14a488c23fc79874798ccfb330913e93afb42a24488a140df62956a3cc50505889e67b4582a542c10392949743a14fab30c31dc429f53a1f52e18242a5c19d0a16a6b74a456624408687999bc8283d94687294918ebec6a98218c87046464426b429f54252457dfe455d644586e929a2a7214565b31222f52aa1871124707222f3989eb271427d89d3d8d540cb5518fb30d0b3512d08f534766661c65124d))
(br 164
(k 7 11 0x693ac49d0a910eb21d42449bc7aad42a49d14244955d62cca11126f1850e5841ad059e95149e3a8548bec245663cc42a449d44b0c3b84990ea921416a433cc8532a4566111354e945828a2caaeb0339951610b4f37a1c3a874c0ca93387d9350a915088b26610a60c75f6147337f9ea690de8706f4e8bd42a45123b)
(k 8 14 0x2741f53a4b9dc3d4851e67d488f34bacc1d279a450a2942f14a3a522457d84f50a913086aa74910ae43a14faa109dc1dd25355d4747d8d53ea8423aa33548e28cef3b117a7a1f2d9884be2a25f4d98c5d1d445ea26286942c1262d52227b11186c1e4e2563ae0ee91863567688cc4f59a8b51d288d9c75c1c45ea29c939af896bae7e4718245d46778ca24309f63a4617f842a8489142fb1844b512b55288517ac112da8ba449d42fb184b54885492c25c744657b272324464e9111925f3188bac8297a2833188bfcfa8f))))))
(br 89
(br 121
(k 6 8 0x17eb646e6ed126e8b2628a94f456369589522b1b4ad4b271434365625b432872311591dac86cad16ff0f62a4972544466e2a495879ecad92e214894a96e360d2239c45ae6ea525516c3)
(br 127
(k 7 11 0x22c1434bcc5d68504aa2586052a35a23b548a92542dc7d167b2226896a4595f3448b508164f6b518613d032ca2d2a21eeb4ad2ee9048d374ab0cb51372d52a50dacf6284957587d2d656c103dc3d16a3)
(br 145
(k 7 11 0x1532747c10abb97c734a942f510a2d6ee1eafb399072164ea522246d11bb85ac6c5febe9fbee4e930f65046b3e91b0c32f47c83aa5f63d51f22a2cba516871229885e20a91978a4cc53d50e1e47c56cf64be3685888488914bc55117488d2b616c428aa4f4e63623f197da5487a5d82c3)
(k 8 12 0x45cdc43d52688a32b641c68a8ed7057d8cc0a982bee0e22a54a2d4660d4c2851610afb2547d90b2748842a235b4dc7d8a1aca5b1d0b58d9f72752933051a1eb6a9bec43d17117a9ec2d474a2c8ddcc8e2beb1ae7274ac244d1b186090a7d22f0eeb2d95d5061e1d70712221d055092b1d7da4c5290f4b91d3c5f246448a5cac9e2a98283c446d0a91afa5f152c30d3e5d224c5b0877a8fb3ae3e3ed269511d4abe5822d69705bb9aa73349c428d645cdc25e3646d37b5c7c1194ac6eef0f1374a885828955cc8cc3d3794cbe22c3))))
(br 97
(br 84
(k 7 12 0x25c38a2c214e27d0d23b888bacfb46d261e31b4ba0c3b85947c46cbe60c350622ab990dafa3e47262758eb3ec3c25e8f97e2a759f283458869d49d10d5a84f3a9c41a49e7d222774bb2c7585f35899388f90cb23a46430f54c97c869ed16444cb4bb1449d963b8f50fa7a8f47aa350e2467dbd5261f4594b8f307d87b2c244a28724c1ed9697c68cb1dcf522252a4c3587a9ac7e79a1c97b98cb24e7e95)
(k 8 12 0x6322aabc5c369161169321636990c58a8632628b2431982b2c788415e293b2d3a35417d724352a994988bc7c45e1ac121af30d27a8b63d49316e2f1b1e68e80de4fa9c7e0a87b2c2790d6285309a914a9ed2eb503f23ec14a91f7984192a6312b1712d445065c92a5b8d8398c74308f955071b758f61c497a368310a3bae446c9e13cbe3ba55260ee41a2428922950f1448b59a4779b8774abcc23a86a5489968832249ba1a9588b54184ee2552621a8905695888f17aa64274693d4be1a25f4a9ed16a5))
(k 7 12 0x8d8d63991d4eae447e56a312b3795204394648c75426f5e91d3e4a89f30706fa7c15721731d0b98ec1d055aa4c5a952314a130445ae61b4d122e6e4ac8b37ae50e3d4992a488932a0899506e63d416542eb87848882d45d6a137af47aad487a0a284837c8992d515099a1c14f9288a323a9d2fae5272f0975496af3))))
(br 71
(br 89
(br 74
(k 7 11 0x16b2d47c1ecfb11116a52223ecab1529397bac48d0e4985060eab27b233182165f291269498e3221c934688762c74a391191888d1c8ec8e32129559f43ea5b23549114bc889632346bd428d523ac7b0f6915a91111af54c890bcc7ab048790db9c44faff)
(k 8 12 0x12d054aae1b11122b53ec3064e52848c450d54888c351a09188cc58a7d152246ab4d48d2a5f6314a95ad24958bb20afb11a54a4c43e56475f67b9791d3d48cba445c4646295e613275b147a9a22649775a344b86187a46a97f88888d97a943ee4e2391b19cbb91a1cf30a08a968917318897affad879a3a9107b24d119789321e46f50a949bac549162e7112f495bd532ffa497c2150e3cca38378dc45324b8b516b5b0f3488f35ac9d4a12f5aa944c85da66468724e3a54c731f69388e4b24dd62ec4447d4b505c396c9ea3a82c8c4298a43515446864b485445530f02896cae31a5dfe71))
(br 85
(br 98
(k 7 11 0x919068b246368cb44c5c8b841cc65e22dd283bac8885dd04de444e98bbfc44ceb2685d9dcde1066f0da29a8c7584d30aa62e871fe3d59625aeb3fd2a23aff2631141874a231710a3d43f88a2c4b8f3958a9a3b6312e458b885444f34591c8391788c9c19dd2548448f7114598e267d)
(br 84
(k 7 9 0x2443c4489767a44cff96a548c848a165a2457aa10c132d298b897b2e5a32c45c4d7af51fe2550e20e418f695488590ba26a554b0d2265a9d620c89b2c3d67a251114a83062f3d65ca4ae11189c34c21137c8914a6233124e445d6244b54ce271912765a230d19618c6988bd49a7d)
(br 49
(k 8 11 0x113182eb11616acb12e9e20dd63a41848945a8445bd626a51ea2d48b3d69e7593919cb522c85899f45092a2225312a8b7a9fe04f509b4456228b1ea1bd2a971ea86ad54a17a6717d88a2c44c3699d96b53e8893d4505618bb2c436624749694317b0b5451dea8688b456631122291c1d2327045d0a918e91743dea097a2a665aa9422f5b526229193874a231712349088d6e2e8313f8ea464e62e1be2225e0e9575852c747d19618497b5ad488ccc51c6b25d4a2144b9152251c813e888bac8bb7896ba42d922cb9fc5e2719)
(k 7 11 0x11d3ad270f595d2495a461d279914489a62e8325693b2c122f34756b5a89717a1f67a20cd2cdd4c9ebe51d8bc4c43a3a22317938b51dc88c5dd621c774ae9204bb1a4ea509337a1c49e2e91658fb1638e9ea10291939d7171467aa3b2b091938a175a2d072f09641e4e0b64b1964cc9d4a085b5d5d2d5242862e8375827a8532eae25a8ea1497748609f451a9673170c18bcce273f))))
(br 93
(k 8 13 0x28f871471bd6af32462b89d37c5c4649d2851a32d8a111a9d05194b4e2398fa1325a8fc5707d3b90595cbcf6eb116285325aa262baa92c51f88836a34b1226a1044d426d469cc7d8bbd44d48547c65c5c3e62e51491c863a4bd1775b14265964188bb2c83758464da2646f44c5e268d4e88b9c42344e8e21066d46c645e91336b162e6f0838bb45461158bbd4a31f641a4e0ef119189948c838bbad528707d5a87350888c5c36bcc1ea6f8ba8c87256239cc7d16a508aac4441cc62e95c9d1a2d451c7496850947418abcc9f84cc8d0d95cbc4b62f116294b182415d65ac8c938eb28d0e3da0d52ff)
(k 8 13 0x52c959bd0f2a4a30a94c8fabd2d4223412654a549273d57a1f4a52a487a356a1223887123582a5047879f214a7182ad4828864a505278eb4461ea93d871234a31051dd323eaf50f2f052af42457b159380a952a2c7da7af44668e2335152945254fab589bcc758fa489e64c893097379c49391d9a87ccf42bc3448a1e43d0b1d8c98c428da1348a3e86d30a344688e9c475a34dea307d75a1e2648343d26a96088710e44c7a8fa930fa8723dcc7a8f9899133d4429c54a11a73509bc48a3228ca7a4deb0f5e853ea69713a6324e54a4c4c94f60d2e2a4c628d26f50e29389616c2d86146a5cde2a48d498a79d61d689c66de61106a909e5ce272731a941844b61b27528314f5094be6f4b9527d22618a973783562727232a931a456b17))))
(br 75
(br 85
(k 8 14 0xcb484448f35c9143cc814a9123a54a1aa749dc79a0572b503dba4f30752db2d2a1d319314a93bb0c3e8311024d4a830e3a8bc4e7e1dc839e695939072e483a32953191949c659d216ab916a7d21e0f1d2263bc5c43c4444d96226e922681b2d078e881ba43e50e23af93eb2e2e107484a622e53448d68708396cb214cda7d88d3c44c96a77078ea2e32d8641c48672484b583c75173ecfd8a6f112282e91d643c1c74c5c1f54561a26f30eb30c618c52b1122683a2e30e22638c87d1373eacc969967a9193d62295548f529ea0cb489c1c1f62661b2c7a99717113b5a0f2304d29f1d43833cdc9932d871162c3c10a95889117984a967113183ecb4163413b83ec3dea2623d07d5c92b4196c748e8c33b81ec754196c842634f8b84ca24851ed8614c4c99c7b3ec458a3cc4b549799469531552ff)
(br 89
(k 8 13 0x244c141c45a0e8dc3c3aca1cac21b27a49275cc6d3f2f88d9d749232b98791162c36a1e8749e46932223391f43e860a1a161e2663f117580a242d0e3e50e1f1145911222446837720b5f1491e511222c1a084650a4f48c3c82891bb8afd3ed71f8db0c8f8be126116a2c7d0f1949d720a4cc6230f2822da3f1b14346e5a52d318891b8fa2d86f326e23a88b15d26093949c4dea6ad9d7111d28891d4458b6b2988f8c66b08d3ad868502664eeb22e224ae1ae9256c1a189b9d69595cb55188aaa293aec8f95216c8d2a61b2b02f8752247f43389520be4ae342f92a5546a2de6ff)
(br 97
(br 84
(k 7 10 0x22645e7e232711f63ecb08f9c59695088bd413b1565cc62e13a3b92b1507d659494ac463e263117fbac799176588da0c7b236798f346cf60e2836593e3e08d3b9edfe9122222e2ecf43d6e24c6332d05f98c359613129982cb262444d260dbcfa1aa8b14988dbc3182bb2d162750d3d9452b0f)
(br 90
(k 8 13 0xe98fc642367e7721a22ee91eb0f4351a7d23222e2e8e88ba4f3f2864a64e8cc7e1a2331f8296727e279ec8b879c41f60a3fc37a3f13938988718fb2c8fbce32b9116318c12c48ce0c7222f0d748632c48cb0639096c6465a368d8992986ba4be3a51310d6a9826320a1e76d2461a71378cb22c4763222eda392461e49d4326221b2750dd279cb446982f57fa245052986a0a243130cb94c3421b1f4b5d26098c71938cb0e2f33a47481d388c460a3e87c6e32232f307707d50ca650cb71f86b0494a1a8ca42e946a5429b1329af92261432f96e7e1212d917534ed6150e3e87c5d9611fa6a46232cb8bc4c96bfdd2c5)
(br 82
(k 8 13 0x2347491b3f08cba4aa8321e7d21e3a50d1c82f43c2f81d8721d2b8c3453686f3b8571d488ba487bd4869114363f2703a47dd687c649e7108d88a0a1ec94a361a04f3084986624e4f45369c430a34fa0f64cd14388b1469b47988d3d996911378fbacee0cb38cfcff41b443ae0a8b905878a29b4196778abae4e47d1323eeb07165a370f8cae49e8fa3a61a17c2895cb13681f8ec3cb0677111a691f9691f8e894a461a550e98887fcf63a4761a71939111f41c89a5dc74968eb8fa1f1b8c8f33fc8cc7c868869b622b11d6879351a95)
(k 8 13 0x8508d6a895235e71f18a1f4de2621b66f277f84cb143da0c9088b118c58a9fe8918a958fc4422a850998eb2d8a20a8532cf38cae42370544488c3e5a43e1a1514a9131111b82889256232d434da0e94750a1178fa22e936a266a3442232d475fe8922223aff9ba2644ca19d7118fa543a47b484eb1114a93e3e214951dcde6304e4aa9510d8f9fe6da29113fdd671938e91458fc440b65f7985dbcdfe47c4451db4a365b222eb74a243ccb23cc87b061a1b48ebadd2954690f07b45dfe4b40f65b451f26d23a9189ba41b51645d1f8d84ec872d94d5b25a4b63a954281f89543daca1cecff3dc458ab1))))
(br 93
(k 8 13 0xa318cc50d5a78f611b13798a515c632fcfc1c45b18c6ba792725a68c4c1453eb46273f79865c4c1e727196235e7139f9dc759aa518870f54c51a62bad9618acb35449ca7155c84acd6a311162888b1488a365aafb2e274f8b9bc264c6416562d493a1c5aa948a915939278cae5e61733b44c528b589868c441f955d67b1a24c90722cd113a993691175a1e462341722b9d87993e266f0b99d89dc45d6630ce4d51911d6291a9d659e63446f51a1e2f1f0a311c3cc63348fa53448a314d2a0b53490e3ea2488a56a214f90c4d1d07b132a34387b3ec458a091a2d0e20cc61aa6098ca61a47d20cf77f1374c6228abce4eff)
(k 8 14 0xf962ae48c9822331d3e5055a92b41d139f8770a58cae441d1346ad4de1d6305198ea0ab52e61e28c38ae483860c7486b551a54ad676930c5235ea17d3b12a3ba8c73528a528c23a8538c64158d61b516164791dd46c55c83169f534ec4b53557e269d8f962df446dd689a764511ba7a8650ca31161bc184b6c2a19c42269aa1a345c922c5a98c528e765f5a837d149111a40a8c47e321bc4586f51c7d8ab94390f06f388ea46a8ca924e4744ca949d8cae49f88311d27f53b0a86558c88354830922e93051ab549c5c12287c5d4a1232712637919528a91f3353ec4d6a4a5314ec8a92641d158fc9c47c4c9c67a4ec6572f3)))))
(br 89
(br 127
(k 7 11 0x22d5b88a2b3722b23085444f345868a9499238c70f115ab8eb21a8b7493347c4597622e5a3ecde235f11125f213ad3206b218e6994882a87d0f51b142ad82182ab97888a2c42a8e993d9e727246238bb1ccf61ea688fa4c8fc5d91621ed11379995b87a2c767b8884352a992523d9f582265461a296cdd1f0fb0545487c35e6a9)
(br 135
(k 8 15 0x3891ac124679aa421511619e63cd22430718c8f36287160842a6493222f55499c5fe462526899c3884c898c8c7ec32fd5c98aae7b8883c911a3b0c56cbf238d8a7b0c5ccc5e68b1865595d979291724aa940ef2f9494a718c850532519e58a20e2935d516e63bbed332364ab0d1a0ae97e3283941296adb46632f07d54aae221d661aa60a236c31cc1d25f98a3e8b91d7c29662509a21e6a36287da532f0a53465e61c445c986f38c8a10fb48e3a618c3759c46893228c7aa154a5f1464d468d11c488926c33acf55491c919e661868c8cc3af98a09588b0cf38c8994cc4ab0d823d4eb0a3c6e2279b0d5263)
(br 143
(k 7 12 0x5451931468932eb4dc5c85d922998ebec10dd63ad7646ceb9b87592223282a2c75aed3251c75f75f1114281ae9695608549d67d90c8b4cb0c30e36b593182bcc3d4fb999311326d1114cd1576267111e797459330da18b11a2aec829e61ea8edee228bbb888a2d8723)
(br 151
(br 47
(k 7 12 0x3440f4ab192229aa328d0994450dad8f38db1475aa4609e61ac4322cbb4cd2c4c5a368a83231768d9d6a591910a75903489471d7d8a2899369228b2ee475f0eb0bba29d633a58d14564612275a429948df72707b548a9152992183d90aa510aa90792492236a65163ec428e2214f35d1e741172d10a92ba654647)
(k 8 15 0x7dba4c11f6a09a3370ab748c360d3c75c1c7591d3d5073d875a2c11ab130a45d23ac75aa48d98668a450a1c442a5486b0d835f186234c52e471309a2284952e471458950e2c3608fb3ad3354c9c329163ada23466e234c52a49a1a2a5092489d6a9388ab1d279a2d724707dcdc68934712e662173234dcfb5747d9b5338e9ea1f6a2a4299c74b93d6ee2a44595337619352a45498a1166d28c17373ec54aae9e0b93b87dcc66e3d6661825da368a4923262895468474a2fb5d88d1c5826d18a1f671838e92647110aa93066eeb1160990d8f71d7da8ebe1d6a91323acb968a8c2c836964a19b842c6572153291d6d138a2c8e3f))
(k 4 6 0x45c6c6728c22e36c32564ac33a5a6ef3)))))
(br 85
(k 8 14 0x3cd169532c45a8421a6148879a55164f0a64189a4a9bc4a8f6285e660bfc4192a28d961dc474c33b8fc75a6648a6e4f11622cde32d372667727d7c12a8b3bc9e5e2244d10a9520e26a26448e941c914ad7e1e3045341c26972a309351b2c6593351cb44594149c60916610a35c99685378911d26589a9d14244cd42699632cb92d9949f2f23c641f87d7f8de21af312f43de653c3dc751388a551622d2b03799a4236865a0d864f077838f91071b8b71d1152265eeb74899b0ca1799bc8e88eba4f33c8a4c751322285afc3c42921444339bc3da15d22823dc45e6ff4e83c9425ca2c45c3cff142418288dab932c833b9bd46c511620ceb508f51eb334a8f31aa60a841dc8b3d90d6a9e695279113cc7a89aa1107759ea951135091141d2b5f878a10f3185428b1e6609f5fea9)
(br 97
(k 8 12 0x62a3311093b562242abe6f10a24f1162cbc1169909e459ed8a20c6a8f63787ba9a251a2649bbcc5ad1b0871a449ecc71f23e26443cbe8508bc7c8bcbe2acb6289908a98e3ef322a8fb2e32b910a3d9824b4749eb1d2a886a2ce21ec88a3a8523a868f6378474e2851ea2d8a1ece921a434e6c111f43cf68b468459c5260f71f4d43da353ab107b6a9e61345d2365e088bad1b2f41887bcc43cf6266464c51f75c44fa1227121e4889d4bc913dc4420e3e48a1ef32467992345622996287aa6614c9d9ea7727831632eb2f95329e8b1f717af87dbac9193cbc445ea9987dc651504f41a47117588348c7c8b82f98c9e435161ec1ecc64f2464449375a2c7a22c7346c3d2aa9)
(br 93
(br 127
(k 6 10 0x294a3106b5888a0cf651d7c68a2e264a0cbca2bcd4a1ec2fbcc8d4ec9c2831d7490d79863131689336f2627d263178892b45c4bcb29951b14418834a83f2227b75946a9)
(br 151
(k 7 11 0xde458fb3106d1f32111537a8d8ab91354654a0fb45e42c54ec747da2e4ad534dc519dcde344beeb08b1f454e2e899891511988b44fb2a61f76b8fc5dd61d244a94a31173ed47190a38c87d226628d098c5d46c58e80ef1751b15735f08d4e93d1970d27a3ee1a712354a22e8e91a9d9082fd4c3bc5dd727)
(k 8 13 0xc549ca9a06689331104c916cb9a98b1d3e42647d31927a984745bcc8d99640d4635e4719651a4e778b88d91b9d862c45e69d172262cbb491b3ce8aa5036a0d1a0db1762a8e9e6f13a5188391b4126a62a74a93e85b32c3ae8a41d1b4d54a5498c82905c3cad3204a996631ddd711415a215331173a99174f13a4c915628a0a7632b913745932a57996b0a9418a97d99c354f93197d3e6324351a112834eb2c4554ac3bcc0b2711dc3170ea9a0cdea38b88d15726ea9d14eb8ca9447468a2345222eb8c8f31d685264476ba989ed8a13289314f341d1a9d0346227b75aa6471f)))
(k 7 13 0x1bc378fa4f0de730e2222e93d64e22e3222c9d13c22c9ea5c7c339168c9bd42bd23e3891f2426f24448a428fa7632b923e24cde17c1dc8bcbc9a6f11681842a0689d7c838ba771f2383e50a0da831be2b17628771d6a11324597c4c95345a6f1f1d25087cc5c509eb2f8c8a11351a11d8aa232f10a8ac5d8a6f5e85f0734565e1b51a9908d3a9bd82a3))))))))))
(br 127
(br 83
(br 147
(br 116
(br 69
(k 7 13 0x44415b0dac4f32a87550cf34d845f1290ad50d4695c469115283ea3d7a1821f99d3616cb26310f3ee5e79a1c7991a8588d11b311ea553d846cc45543acc4395b50cc63ccf67f0f5535124b55f7c90d608872f48d0b6234ee5e8a43d54d4488d16a7d7c8951f5823fae8589ea1d69a8905eb32a8f508fad90b60af5020c647bd52d2f44a57b1709248c46624b)
(br 93
(k 6 10 0x5ec1c12131d2d424fd4b4e57a2cd1e5347daf52d97c747a9423d69628494a3d0796c34a592f1454498ea6112a528b2d5987c94198cbe0711)
(br 75
(k 7 11 0x632c48325a88b0c50911318928ff0f446067b0c62b98605cf64447aacd1e47521282a14460f0b0ee2d95b52c7e2227ad2c1dd225acb70643c3a8722548ba22d596a7a5d0f64b511526864b51183c349d1883ba22c341cf31ecfe9b)
(k 8 13 0x1ea8917ac116a26c4dbd4a1609ec2f53a5b018e1ec1245363d90d05d264674da4419d369d2dc0c42e229689b588a19a2631c56642c2863a52d2d86d14a591d7d8f64dccc2689b3b87126c6a910895e88950c858209da0f0d45cb72d10b97a860c69526cf70314a2530b37828c3c96a1f0d3dbd43e8c11c5314490b47af56a40c85af53a731116190b16d666882d98c772e50625e839e73b0b240cdf0b2166a8be1bd4a9b10b435ea26d39819ed6a284a88ea4d87d26d12284a8ac2893090d17b0b39db430d121dd361f48123c7aa24a13090b142fb2173739ce5820f70311d4da16bd07e26c7b98ae53a7f))))
(br 67
(k 8 15 0x6aa235b4546acc4912a50311e798f3a58bd20f4b1e65ecf4436072f99886892d4cbd24af58ba228f222f3166266072fa28a5d1c23eb2a288f989073eaf642bb206446622a83da85e618c1ed425eace0e1527b2ed53133030bb2a95b98ace5e7f1f6588950ea2eacc47af55223d3a2567b23c909172dc441c51ebd11e5047b79bd5763cca591e41c819d92c7988f5eaec819427b609cc54c879f78307ec19783b96492ac4d516215487d1e422ae5f113d8a5c4410247c787ea11526893a2ae72399dde68b)
(br 88
(k 8 14 0xc13d9dc24447cc5525b18303044b546a9de5a7aa060ee711543d56a1dd0336a2438a3c248951dd6a9b6080d8de9b4887aa442ea3c3cc962b8ea3b4f695549cc1bc1fb04f34d8c123d56243492e4f5284f613687c343da343ba0650d649290d6acf44362250c846642c3049dcfe1a509dc88c0c479439d9e655cac2e07aa6d82771572ba58558b65918241c91485362dcc4a1038a0cb655a3f0616c2aaad669722260911988609362a86c368ee60bccae155563cc294ea21711948a521e77799ec478aaab598d53cd2d1562d8f31fc44224951d51ef5284968b)
(br 74
(k 8 12 0x1c455a4438922d50b53e523070978f70d609561831515660c743f9560db1d60bec30d3906b2960c36925053d494929f497a730d969dc5d92510f94c35830310909b1d9c93d4261a2130d48879a5b3d25a1be4284c34fa081154c70722af30976a8a9244974e60eb31412663aaaa1ac139a8428221f414e67a8f92844a3b3952ca0a1a50486dc6932f6092924b0f29692a7a536531579bd450e1a19d4323e925261e1a261cdcafa5b0da286195697136619cc9b8a191f5d86d1423d764ed0739ccc8a95ba49eb0fa58c3296751bcab0994a6ee7cd145588ba5ccc5864b0f9789128e5554b0fb37608772449d619cc1f69655a6ebb0f6688a2923552ce920e644d54b39288f4954b86a5e4311)
(br 60
(k 8 12 0x3cc79cec224c89129d3e88d275a22b655d1cd186c444c582478a3a2460cc4fa5caf45e8a0bd490af51e117295ea5ecc439c55e60fd3112e96892d04f99d9dc1f4b93faf60f3d1311724c5eb15425e64fc908a52d4e6772f60e41cf50e615c5594ac320e8d44cc4839564853360c36234b0995e9ea182f503fa25820e6f54cd9c21a995dd4c760b5469121a2ab489fc3d896dcd3b379f6bb18623c993d855379cd660c1265567f09985986733b887922c10d186a8287a660601fc2d827995c1027f6089147aac799ed172f)
(k 7 12 0x60a648d274608e679cec488fa275a21f4912b7450fb4b86c449885ac9454e0f313e972bd0b62a491399762ee7e2eea60f60aa4696cdebb1521bcc14491a2ad227f0a94785b3ed22735985b1862649d559fc5493a733b89d112c11065d8bb3787f24b0b55a66062f41fd563dc44444fa1de1a295eac10eed51313b8f58abcd172f))))))
(br 133
(br 129
(k 8 13 0x4589d55cbc4bac4868b92a42da441230d55966799792a9909dca52d86837c34368ce3d8913990f459e65e1d4f50da48c3562293112925a91136cec991669292f25eb3cb4b38a34b86ca52ac11457c95d1551657455967454885ebd49da724fe8209718ad6970d948a7855a5c4e85eef43282599832f1562f49db895114cb21835d2349d379633792ba45a89b5e8bd468a59372d0f32513944656928f94465b8322292af42a46a418b34362b293a8830aa549cc43ce62b16c60a6d321062548a8568120caa3f9cc05d2da541c9b5829109560a6cde4bc20e5a446564de4b3b10f3986d6089d5ca64a19d25ac9bae86d26c96ae502434e94bca4f6a3)
(br 135
(k 7 10 0x12f24292a8c486d29fba44552192925354ef2d0b34564a12eab166163374bc95d2f51aa4865e2ac9ec85d2a111d495d252e42bd16274845ac44ecbeb626f5ba5874962ada946889128ebab33992d24a96b05522432b1d290a8696d1c52c6f374b85065f250f22934b4b52a51cde2b11)
(k 8 13 0x754ec370a9338bd8aa2c77051d24a488f28deb7b09950d4e7215b28e72f521b119495f3d58526f15063bdc1e5a14944673772222ab0796d1d3b90a5c4e5436a8b944c4861a5a956958389090d96a76b121a952421c489a427b96c1ca18b15063a90ba4ee0c18a96289cb4748e9254c64cc743e83e922956a8609d4998394974c85422d49b93223c7b19e52e97a89e972590aa48c34a182ac36732b07b5881ecda975c8b91be760fea2c34950b2b9969dc968b3243490ab2d3a85512c3fb053212c599be762cc4b2346f4891525c4551d388ff395ca849489eca433c742e937948b33acb6721067da96815765ef517220ce6234774d88323589574199068125af5473f)))
(br 84
(br 161
(k 7 12 0x2564b2569721a45507969421ec8a882cc52986cb4bd22e48a85473f21a8885ebed4bb793717afb3393d1f72f0f61ed67053f82d92c888e67b51ccc4be4a8a83718c9eaceb69dc50547868fa414b7319689528cc150850c557a25695345250bd978bd8294658cc6230f2660e67b2f5320954dc3c3c92b336089b12a7693b4d9ed4703)
(br 189
(k 8 12 0xf91ea7512b4a61a9502857b338a819e663fa561a21a9b081199cc4b62616c4da5e1a7b02b9c4a13aa1d473914b4c53986931257490a5a636b4e61b2d3b8872cd42d522e9d845c4d2ba58a4ca44b68ea5cc61e43c8ba1ac10f5a785ebee924154b98c5666f31498a89bcecbd17182c4c5097b159891311711b1550cc50d96c1c08d8abd57a4de065bc84ccd0328e479e70f0ee7a8c181a54b7897818f599a8eb243487e0c86a76969dc2361ef510d51c0d6227e86cc41ec970f6a39f98799d7c7992927f31c3c3e2725)
(br 168
(k 7 11 0x45448c4488929455112a9229520e5247d3b90950cf489a1282889a2f051462350e48c5543312629d89521d4281b448794b8a85ec56720875ecc52d6090f11b15798711428d0bb1fe668795d4a9f622f50999de5a1f57a21e99a3c4a90f3eace2253443af4b793e8d7a89707bb992eb308d51cc60725)
(br 175
(k 8 13 0x2cd294ac59a5689e1c4dd2bac9099e9fc24b3b9c91320e5b6f1071b889b050720e98a576f22a375184450796c4c799472b4bd2c8391e4ac84a2b9f0b65ac4cf61ea509ec398fa8f07b3f96b075d886a2f390ea4697a44deb25256b589ba995c0c15167689c34f54d8e67b51cfc7d9460f72b2cc256561d50e48a8c44d4245460a8294c365a1832b26f6b52e228b1b92544c285aa4c5154350992a8e7e1cc2ca1c183254c62a3062f5910992cf46a986218a321d66444f7053fccc26e5a0ee5ea2e621fc3f97c39a564590d4c536571152f9661427560a1d4611158a965b142fb22d1e1253ce9277182a106af512bb3c44f70f)
(k 8 14 0x4dd2f25a79a124ad2d0fe1c969e6849fc888fb9ca5b6f04acf5053f87b3d56a09b4a92558cb483c14b625a794144951e25b0d978934525e4b48bd152a829fc4d97a7aad5762569d8ae3d9cc1072d86a6d473f25e3042da5e8a44d6a0967310788a629b51d2c3e93b4bc589249d96e8a3f87321a9b0e64d9ec16c50a0c9b1fcea46a1d464b5114348a887508bd98a1aa360c0c7d8834dcfb0f679a0e6314747a5e4708759a564ad460fa5b4587b28e078711541d0641e9622a737ddbc6e30c4313e2894707206399863e9ec4c6228a83ed36951f61ac133889a0b315050940ccb90d4da8e7e19c8ad642549d8acf4a09f72f08abccd598a122f623053fccc3d52588892c0c97a672d446824bd2509b9fa8ea58f363515d095c3d96652d8333988a5cbc4151598bcc95c46930f)))))
(br 161
(br 70
(k 7 11 0x7f40c2c4c28a8951e61e0f6e981a2c4a83fcb5037493f40d629722240c8b589035ea8c5eade4ba2a2f67e3a428e2eb1136bd81d4c444c20e952e1f114b825e2224ab54d922e926606d10a38197a4bd869d)
(br 77
(k 8 11 0x88a5c2591d4452f3711d8382445b8ec1e5a20f2d08ac7502bd51cfc86a2a22c8adb48ac1482a8e8396e5a2c4a320a7f8889d09d8eba474a2c4088125a8d7b3323a0f651a744bd1e4a27b310e64f52ee91465b9691511598a4a032ce594733bdbc9f8891111d98a8c308e6e95ec3c13b052c4998890d1571d24a8694ab116752e1a956089fc14c5c444ce1b2914187b3ebbc940fe5b0b87d16acfc952901755ccc722827ca747db8c5dd25553762c25ef6571f258cecbba6e4b9674dc979d9ed4703)
(br 63
(k 8 12 0x4ac7b2572d256a12560f6a17da8c22dd2445a24460a4bce9222d122305b792d257112f4b9a56285f76f39949444d11425ea229d07135662149989a2ab88c162a2f71d23abd445499cccc1d3111dd221dcbd45888cbd0525a95d9ede3ec4ca221dd472b398d10e6430609e5567d9bc82a2ef38a89fa5651a6e7b1d288a5aab4bc3cb3a6e9796625eab4c8276225066621a91a48913389f4caac318b28b086ca54a5c9edd21054a96a1649292f095c9ed4703)
(k 7 11 0x16c262bd5a9cc0e644b0439a44b7032068296239a969d86324b5b11182cac2e52d3b91d43d2b50cfc4456243d5b74c0cf697095488c18cc39873cdaa72b2b8284bdb59cc6f7d852c58c3ce72b4ec962642da1e60a5495a06b50ed8a92e25c5b17e06b93da8c445374b8731f618c1fa5dbc444bd204964f82dd2cc66799858c44454ea3d9dc27caa51a8423b37a5af61e1d2630b18787d4b9ee068b))))
(br 77
(br 175
(k 8 12 0xc73b0c3a8d07968b7a8c4461a94818d225ac1ca398a5e774b22e52d3b0febd838e91ea3f9ec9d87f4b53b3bc1d2e234355830d0e2234de5909d4b43e52a6f9d9dc22e8eba460c352a2e4c140bd43898241cc140af5473f1462f5160dea3077518774587ede13b5d9711aac18aa8e7e23abd1d31120a7483f528e960bcc60a227b0fb4a8ee3e57a3a622a33fccca08b998882d1e5a22c73998e91cc4c5115e983151112ba5d463d44b9dcf70f)
(br 168
(k 8 13 0x2aa989f644cfba3b1f1711196cecb78b51112e92b213393b0e989949356766711d484eea9c1d2e12e41e4288cdc41d112c85891b2d74c4d474b20e275463a44ea8e92474e925246a262362e8ea8dea1d26713246902a35ecfc5193e4583d913391cc27d122c5828b018d2a5b28d121d251a249560aecce474748e928deabb9f90522ee91078b93e3d9cc2f4f5445125b49da43536090752aec8ba23393fccc23a2dd1cce4dd331465b9687d1e73114dae92e96a62e97a8e922a60a8ca996fa2bcd7a09792ba6230f0956083193355c4dd2162c13a6fe0fe9709787b04f624b551531ee4b3111a4eba54703)
(br 129
(k 6 9 0x24b3f4cd7f21e2ae663a6fec10979684ecce4a0fa9d8884bc3cb5609ec1ec899c88129a712264a54c7b4ecb92244622f3111143e62446272d276156de1ee672574843d4c7b11598a5a92cee1aa3)
(k 8 13 0x28ec7c5c8888396cec16af5b588292174af60e277070838f72d8983fc1e767721a74bd52e23460c34265824b502f52d68991525c20e5a6f9d9dc469027d88198af5473f04862a44982671219f860c857a88c1d7641c4c4f58ead496a22434b52767d60c852e0ef0d4fd150e917b3189a6f1d2763a57a88c842233b17b13748a9c4c83cee1b2d51d2c17b079f89f0a58de632da24254c6c13380fedef3182674581de1a22df62adbc2562e4587b3b99c3dade304895d8c18acfd461d2c10e960dbc608f31eede7323a8394a4f8f345a2f392227a8873a57a41d4a17b3f22d82bb0a5276623d5f686c54ff33095609133cc749465b9690d23a9293f96ba5ea25a92b0460c8428ce7315e8e913352ede4fcc6230f))))
(br 70
(k 8 12 0x10ea30f52f94a8b1221ec5b16a7f8794b1670f4598410ebd87c549d9ea0e93cd4a3e9ec8b8785fd865b22e96971ea2a9114a888a554a444f51427aa54fa1e65192128ede1f031888893d4c2689fd0ebb12243838a1c919291d454aa87b59c95324dd2b09950d24122a31ed672588889a233b1ec8897a58a2dd30308751916091749fc59a225e8bd87a2cc213b0f167a997aa32665ea2e2a24aa34ac16c748fab53b9ea7b22225688dbcf645c3c4451661d2d2e3d4a588bc1cf389a94285114a899c46267d02c96c59a8c3da0e51dbc3e4447b41ca33fa1d775f)
(k 8 15 0x7a8e9103215097a1430728cf311907242f3b9cdc94a42243119ba2f3b07cce62e8496188cac2862a3a48e8fb2588cbc484bd444888fe5e222b0a123f9584b89751c5e776f23a88897c751143848c45d24460a45c5ec74ad93a9da57113982ca24486c2950b91f6428ea848b9258eaf451a4a8bbd44be4a7a87a92f52acc8b74c4576051d7d417ac751712f7ac4673331f6959074cca39d83043ec1d769511790ba425909474f62727b5ca8d4224a5d3a48e8e95dccca35e92f5044787d9bd47170a337c55eb3f0897490e1d2b34885d2227a97b5b535161113dcac2f47745cbede16a4ebec97a232b3987abecf38a8ab07b4a9472b4bc3c4ad429288aa572f4953214555cbc4593a7b12f9bc45177485d9168707321cda4e9ed4703)))))))
(br 67
(br 85
(br 147
(k 8 13 0x1dc85256bb10a9122a8487b4bcba426724b61aa90459ddf25885512ec50952aa4b5729884a4b37339330b32ec965e15275aceb121a2747d4364b21266a089d11c4893a894364b2f3d82fa4ad31d6912120d25d6892f52cfaa947c4424448bb50a2143d8b6a9133c7b4cee11eeb1fc91a5d67072f69c8bb4790726692c54598ce5e0da3123c24af59ea9a52e5a5d20e2cf418acbc2eece25d66458f529a4ec452dd681f642fb222d112b09c7d94d24e48927245c952e50b2341d6216c972ec2a8ca8b16617cc2459fcf6f3112869313d42868245889285db490ea4d913251d845bd47d1621ecb1768b18ba24bec1)
(br 84
(k 8 13 0x4887751c9450c1cc1081629421d7074a88aaeceb0a19ca4aa308f5d91599a1ef322a2ce67077d9112842c51162c9427542832222cd1783a5612371824792f19c7b23d8a1354261113508b31ec1ec77bdbcd2a8b107508ba2824a8d2294999761a44c954ec44348ee2945d869da1dd3b073d8a51112ea551ed103a98a5968942599332ce0e1667a92d62897c94f52c94311428811845d9d7071072698a315a23450d494c3114781a2a52cc432f20e599a47b7993311399a0e3b17d827d)
(br 77
(k 6 9 0x23c839fc2841e49a7d889173e42692a7d83a143ccd21f3033ccce11783c7483be50a1dc4f3da741f4d279875c5d033ccce0ce83c7483be50a40cf6970a517cc2294de0973f8ecfac1)
(br 98
(k 8 11 0x49512790a1838474c284a86228517b3388ec5d2b4281f4fe672127b2153e25e81069368811a50a950f31be262fa251ebb02e9a6220299ddd6612edd2223093ccf60de3e93495859908b6bb0fed320e3bbac22f118a9d70f42a7419c594a962254f623a589664fa160e1f4254898890b2110aeb17b55c5f2989f33c3dd2970b192844c950726690a2afb2222764b091b8419b45912f2b13c7c90677378a593c4491150c549704d478513b90750a14a6a3)
(k 7 10 0xca914284d1f54ab310a2073317a76d266e1ec42a44a326a840bf0730497bccba274f651a24378a19ca4a14b0f22f33748bb17642cce0eb90fa24566494d11f512165135087f185150f23fccc7783822d1789a841e51d2c888ccd6605b3e87cef07428a4ccc5f44c4889f4288921e4e666b3a3c942446e1e4ef074782f8ef310a54345929a24429172688b09e5389a8444876934890ea3d46d3)))))
(br 89
(br 147
(br 75
(k 6 8 0xc7ab69dbac8b2a6222e9265d75712d0ff3b5d93b75c1c08c4324244509a99099198d7647c878da8528516f3)
(br 152
(k 7 12 0xd11f51e83aec88a0ed31fc798fa8522c2ec58a7a851ddaa5065a41c7d9772f3ea94435f6082f521a714584f4bad527a8511a2fa3da22da86cbd3d3eaa43d8dea09a24345cc1cf37d93d2ab598a883bee5ea1)
(k 8 13 0x4ad1e83d7c4beb6495d695c3c7586f1d688a1ad3978991bc6ad7c4297b3783cec4358223a5eaee0f230855d92321516f308b6a8eb608e9306ae4844c87d4864ac121ad512d3d63a0fe9122e1e86ba4f61426911d75976c114a509fc348455f692d7c58aa50a21afb1f6eb50a560e1ecc1212bb149bda4684a2a8b7985cc3bd6e3a475eb491554a91da4c1c1a73b0f75b29a4ca0efbb08fb37c3442a065d94134552215332597954958bb22cd34b43dd7d0f21a8ea5e23f1d435096abee9a12b9292599d7d41212fb7c892b4c48848c95a75f1222ec8b86a12fb0e64d8479ccf623b2f45c3eb64ec87a23574bdd747)))
(br 84
(br 146
(k 7 12 0xe2ed23428c4d868f92543486685768d146840d2a42bb468a36eab1131455092be84ccc235414c91f23ab909292969eb0fa3a6e455394cc308fb2d09a772623b52a688fa8583d64a4a5a7a8689362a1f6123b4611f2914241a485389f60f3d10f3aeda0e70f3ac9bc0ea24b4b09a2316636d088b166e3ee0f513f888b15490f68f53c4c911a8cdc4b62347099c452d27c1da72f)
(br 74
(k 6 10 0x5092f070a4c8e0e4361224617675cf63f077d8dc428d51ea86b047e51cd5444f643de68b14207b86a860e608973d50d889f488871289113d51a99)
(k 8 13 0x348ba4f4b241d113eb44445a2a10f34287d88b146288206ad1314d644446bd4b21a28d1d54349082b444a5a285212c576876e146acf48a8d288b14ba2621a58a5d132818a33ba943ccd51e655116a3ab887a2c9710fb68d5af93e8e176612829cb460e758687b23cf32a7074f4868f250813ee7116988522ca13fcbcfa71222969a2454d19e8b14f52f868348dc96ac45061a3083fa1f0d3e83fc35a32f22b3db683ea3c4791543e5ed521ef3ad834c34479f66111a8ab442862a0ea712861aeda486b1dac5142612128aa22d11118387f43de67d9b9343ed1f10f75a767d9151330fad87dc3511a4cbd23ab92b12f1f04f2392f1125f0fa38c12da1db156a9054be22d112d88b166e5f)))
(br 98
(k 8 13 0x6d47a342187f4863e890c246a14478eb1fd0a9b042c1ce94446e222853ea5417e42889ea222bd3d4e63c87b06f213ad0a991ea214bb1764dd1c4857a42a664a494bd0854dcb60e4c49b26622d30711ee0e4a89525e479ce1e1327309696a15a614c428e69975a44215a683a4a0429ee6690a2afb115488ed42c246e34d2b044c953b6995387bac2432fb587f2568545466215159dbeca60ea732b24ec9b09a38aee5a1747375a3421e71958691c576288791a4588f47175a14de0e2551222ac547a86eb7a1e730a29585148a22854ca8c24b21518175d64da8c1d75787ba496abe4952d484eb074290f7a84cc846b26e878ec4ed2b92cb4429f62297)
(br 105
(br 131
(k 7 10 0x5ec4b52eab86c4b2422f49cd2521496c6fb2ae2152a278ff5316363dd72f075d265e1fca31324aaee423552f0f2428fe9b28c9592850905388eb2ee5e4a93c51dbc4d8b7861969ec7e10a6310a7bb99fe2b332ba3990a0fe855d84b8945265a7f2643c9f53723)
(k 8 13 0x26315484474a3330a18ecdc1429bc750d9c89bc750a8a8a111642a54b08a23eae5332f08dab89f4754123b3d484a61447d3d8bd2067ad165e57491214bb21f474784bd5c0e28587d1c272eb5e91596cdd472527a98a4a2933149486d5e66263670b1aca7b2526255cee43543219d9210759f64f8e93187d1c8792d86d5e5e4844b46d5c91226c98a154315097908a9dec9cd8e924ce5b1d9bb543544e65e7d1a349212448fa7107d9797e621211c6662735b97d5e1a1219d8a8d6e5f5716225e422ee5f479294d1168eb540a68992cb41a2a528499979f66f11))
(br 77
(k 8 14 0x9da8d072761f4920ae839f445cb4fe47d2d51d5c3c93711e3c8c2490214fb23839fd7651c358d238d5d1626451cf6fb28e1768a9565a6f51ccc9d8f625c4ee5a6f51c0c22c973e88b2678b96c3c5187dd5e3e5ac1354244a8ca9c1e6e4dd5311e6399bacab8921f4491078fa6eeb30830c1cf33f887a1441cde3e9fd8228411126b54ca5282595408c9a4f469bc388de55e6e87a65464cd831d3232476b1f654e6ea32ae2661ef3459233cca311a23495a2a23491471d07f28eae75c1d2f510857587b3f891d5c99aae8f2ae4ddd7075d93326622337b5a47574589dd5d074b8850ae9743c4b9472770343c9e234f9087ac4ea21f4f4351b2d259bc4ded643ea68b2ae87a65475f)
(br 70
(br 175
(k 7 10 0x2636d263372525dadf2513740d0f509ea1eceb43d2b6710f262eb262c1cb6220ec255165dcb443d035bc777592a0eb1262ab90d267156a88aa6691d5c1467b87d1d37928eb4560f591417588b4755d2ba51e3a859985192230d74a3a149787825844a8e763dc44abc3606e9)
(k 8 15 0xeb0e2bb1d628e062ba445773320eeb40c9e4ec8abac5d82eaf370bb998d53a450c1dd626315abbec345772306d28d76818749a483935d697098abb37519e651d0748ede08b5cd4615d773748eae1cc759a22554a8b87848d175721e07e993a5d65308fc95d6a33cc5d93b75c1d2f7b03ed2574bad2241c68a64a55d81d9647490368a643ce6e38a85163d4215a27ad6468c840fd0775ba52e47083a45d624a4f92b215d814cd2eb4b98c2924d0c1a7a3e950da22cfba497eae474919da7d89b4922260a56ce425154441ee07750e93d94733112688d12f92a6d222117116a92f96d266e2224449b370eb4b9472522250a560e7f))
(k 7 14 0xf3146eb103b5aa6172a395a4658ceb40c504fb36a930f97d9cac98223f336a888ccc22c3f03c99031165293e6d2a7499783dae438a9429a243ed0a5ea854679cdc7d888cdd235d911504d14248b1820fd169527c9728cda144d527a87cb69226f1140e675713b2476f2762932d48647575d93b3ec4447d4a94648d4abb9993b29292c4469095a48389ab159ba85d707)))))))
(br 105
(br 81
(k 8 12 0x9f45d2524a41d118484ecef2541df63726412e6f22d0786838cbc3b5524b87742c9416cdf11628ed0fb278ee534483acfb2788ba124f9c92e370759f717278ee530e28b50ac41f7474c53623b390b31123dea51c9148422b1727e77311d72f04d9be62456430704ca7c5b9d8994dc458a2ca9c9391abe418a72eb50af49d86f27622b29485f684d9c9e4e49d9395e915215329b1425e9399dbee2e26c7b3b91524a52e5e4d86c14b1d05f2baf428a76627dce516b9)
(br 75
(k 7 11 0x42ae4a910d4a91221a9521a8908bcf5318ea1aa15892526e6b1f41b49142cc48aa42a15cb543d82758a7b19d76224a12149d8a3aaf3b49c8e314a19b9ed63110eb1fd363d8a1142adae4bb3195348454d62eb2ee2f07)
(k 8 13 0x41c4690641d2a4788d0b28f1062f91f572d89935459c9e8fa288b96441d2a47be441d2a479442b886a5492479ee66a9103112214f7254c895225aa45c8ba62bd8387b1f431a2e418fac52a68f1323d91e8988a742be2da1489c0daa8382c606d541d2a1ec998ff0744a943d87b5c83baa51e4348f19c22cce3dae496942818de12c6745ac5aa14ab58ce54d1ebb0cea991a19d0a1f51ebd071458a9184f6b18889387d9185eccc469a47f07f2157a7d1bea64f10a15792aa45490a8893ee20fb2d4a81be5ab915748515a98f999af4ff170795c8615888990a3d9f499549de0e9b0eb5e88f5d87710abb2f45d8bb9887b136bd226bba3a3e4a434850a17591228662b16a82190a216267b26c4d9127590a47af43e8be17cce1a27d224f654c7b0f697a274747aec508a13150a314a10a6275a245cc422e630d3dac6229f)))
(br 147
(br 82
(k 6 10 0x1830d3d4e91d2f307d31c1c266060fa4cc44b12d87d268731ec7f0dc368e2991fa54838e226315ab9474c483a8e999987b41c45cbcfeb90fa3f8d57da2e4453289)
(br 78
(k 7 13 0x11f2148f8eb8890a59204bd2765ea23170acc95aa0fa95164cf030673cc928b1e62d87d8888134888a3e564462ec505f23c836898a1a25b4cd454a8f9a39021e647906d111e428f67d98aa423e563ee2e0b28f2244797a6f136d12682ca653141a347493212e3e3a46ae0c99bf8652e4893d8953b49d90c908be408ed98dee0e12a2e49b988bc1a4923697de663)
(k 8 13 0x11d90a66d53a46a9d23a4cf570ba76bcc31c1c1cc6628896092733291a3a4fb2564597caa0c52e3cc8f1bc4cc83204f27dc5d032ae908968b4dac441cfa2a72f628d53048b2830308197cc1ab99cf310d1f4c7074d885246f30c7070fb48d16454c18ba562470d0b641c7c7aa3efbc4903b98fc4690617cb60dc3d96c69a294b41d1f0f341e96978be661067b41dd65523e3ec7c96ceb2fd1d2a1066926675934aca629e8ed304abd653d92c5c445d6222eba991157d2d3dcad1ea9)))
(br 98
(k 8 16 0x19c3fa142ba64338f612a4791579d3490c948ea42e90f647899c75d2839e65b0c2184f3a68612064a23b33749a63e1218e99c8f097a3642995e874bac3757c5b25f2b2423e60e79c5d0a485330aac84a22644b6f098c744a2c9f45053790c5e229d0571ec54d2ba39154b62e8f9292f1331509e319ede64c4968698fd052f1254c666f9839331073e66622a7cd5d072dd2d2f88aa44288511398a8e4ce468f9289b65d7b25a692f42657a42c84468e66d0479d921ab87b484692f485999fe0e494224995e90b217488f0ff0722a839211ec0bab91399cdc1acce4780fc1cc64dd2c2160e3da5e229f0eb41c7b54854912a39c52101ee66969c552ed08fa2271548694ec246e17a7113e5ec84418e3114c845d217c9d6311061f283958838b964419b42693a4193cdea3)
(br 84
(br 71
(k 8 12 0x4ac246714fa576724627b1f75c5c51e579f06b11cd21847d268a2c7c3dccd4b20e4c55122658dee4b234f8611a45b083348e3511f62a6fb48eda9b1314e5f64e5832829991dec8a9332e85bbd895504719c9072632591d7e2f57153b987b54d061245b3ad33918bd7d8609d67d4d88d09aa79f48e267731338393147e4b233ec309a20b4fa830e216cfa9b0e21c455e0e99d3cfa47a89112f41c42d9a46e953d488b442d82f96cd23051a20a693d9f6be4f0b616ea2247571f641e469f246505397d92399c5ef667)
(k 8 16 0x1ec75c44f320b070998189d1d68d2635f88a0c3c86641884cf63e988a2a133d7d91140c88a062d9661a0d288842d753f073e860d3b6ad5c16cbe673cda2294852641f582673cca37aa6c88a0620e7254d032d883124c2a065ba2891c351f3ec6a8f64f999114948fd25d622e41ce47aa074522a7dccc4c8fa5b3ad3627b4509617ccceb31841cc13ecb4f93f881a0c0fa6897ea6506065b106249032dd147daae27ccca4a4aeb03daba662ae6741cb675a6c8a9823d91f45e0e6315741ee64557947e6e52646214f57d9fea23ec40e3f5709d0bc838f891a64fa7b13975891c5eaf07af93740c19ce41331740cd64b5032f96c7aa061ec1e8fc6e53c94a64b74520e17ccc928358c4f6eb22e4b60e21ac123e96c1ece0fad1829fef695))
(br 77
(br 175
(k 6 10 0x75d9c60c5c4ed3347e061247f45891c7e2f5717213c9d96c9ba2e4b378710e2590ae6aa0532a307fb38758bf7b31891dbc8ad5e2f0707d1c5138b9133ac4e52344eae44e671711a3ed4c9e8f)
(br 168
(k 8 13 0x41c47d2c97042d2e0f6f182839079b90620e692152f5708f27a06b787dab841cceb7c84419ab572f842c1df61a26708d1729945d5e2a492ce47a0e1ab6741e4208f8b9178393ca9a0e8b99e6644d33818254d634b5431a064299c278fb8b984991f6ae5b2ce4cd23ab8fb48c3b52a46ac448dd29d33891d5c92c5d1e56cabccd83133889332634b8fdae0eeb0e944a0e1aa44d5c2f9126741d720c357089308fb073cd4a7f0815c8710b920e2e20e065914a3d51a4f204de3a44696444a0532a3)
(k 8 13 0xc217c9e8f2143eb04444bd3387917c8d306de182670fa8f0be79dbd03a2813de613e0ea50f241d4ac19985f1e44ca0cfb22a45932d5246454618393152c5c27c8d839827dab924b3967bf91e59e0e10716317449826711e4f99a0611f17115495336a86333b44991f6ae5b0c12788bdad23ab92323e609d2b10c69d3394755c9bd6c4aa6f4b08fa7ed65048d304c7338389f0b64f47bac0961f4999199d1255c22eae7c9126741d721174c92d304fb073cd4a7f0854097a45c3489c5290d4693c4e97a8137842a0532a3)))
(k 7 13 0x2049a7a83e92f1142a54bc98d4ceba9488acdd29818d27aae4238990bd199c42320e4c8f4470e24c8ee3e890712050a26512a30839f491a663e8487d2063e932379c4615c8991f46144a9427c219f64a7a8fb1f488921445d647c7f4f94658c94294b1798b188bd512294b14a8479069d10a9f6884c6229d047ab8833da0e51a2495068a74a38b868a74a327a3ebe8d))))))))
(br 75
(br 85
(br 136
(br 62
(k 7 12 0xd110f1b4ee3466e4d1a24797c42a722e8c523e9e9511e264d1a1892d5d072548f858b6a3b0f0be4acb58a25536e9048c34f223b2b24e69c342661a748d76d2f8c514b62ba66e53d0d216359d45d92824b07428f62ac2c476b67c8be2cb143ca6d2b210a9b689b34d37268c327cbe2a52b0510b26e966994f96853e164dd2c4cb4e4255ca899c3449bb49ee0713)
(k 8 13 0x4b50ae91520a92fd2d137a90b74a3c4a44ec942c4ea494594e9bcc37490f14a6f7aa6c1eca5136b1264ea264da294184f69b4eb446191316289c9444e4b07969253a45d1275dd863a21469986910be61a64da0aab13e44590d4cc2cea1fc1fcd24d8eb29ba444cd2851d261a653a8922e0625d4c842932771628992d175d289618549d416cba890c2854db144282ea3a8f2cd0d908535072169743434aa2cc7b0c3268ea8f23ae91864b50d3490d488e4137a5d0c90ba63a9690786956161a49113b4941d5223c52cb12261e484ee36a147b628488b63ba147b1e633842463033d9bc8e91d3db453695))
(br 122
(k 8 14 0x16a5ca048689ea470f8e89b8b51f6630f0851e47526858a14891d47a3ecb58a2ec8bc0c8ea5a1a6630f3f83ec0c5266296c3d36e9113408e94881528f4a90b4d12387a4e9c9d43a92745522a8a725d9e86184d48a3ce91624e67a89847cc54674d7c74848a3ca33a8b12450b49968990fea304d40d274892758a1434d1e51a563a255130913f936e9282993ec94a584792b0d12a7d5481dc7b21575158c3a4c3d362646b05290a479a47b87ba4a33fbcc5883a8619d6925f0b1122852d49a2163a3ec95134783a51328e730b03e9051d749fd121e461a140f64d48912b52268e9f536c1)
(br 129
(k 6 10 0x3e9ec358fe4a8429fd1222454a549ba2620962c592a8c45ca4a6e0a45c3e47b3eb148ba269b2ba1e4eb4ec2e4a4a495a4b0b07b255499494392a6e1ae9086ba489a3a7d4d8b52ae3f28d12c1)
(br 66
(br 157
(k 5 8 0x98ae4908692e49151c9484927147257c8771a50b12af92d8c53ac1c89a6249512c1)
(br 150
(k 7 11 0x3a4ed0909f60e951238b91783ae43a6ae41dda27e9e34e2f1316228df27490b44e923a52162885c860f2511726cc542e4230d178a8a6b0c89a6c912427d242749764b5524226e6244c609476116283c951230d3d20f254a92524a8bc1d7274889a43070c31f4a258925c7ba58b370c5768c13a41acfa4d9b8893a4c58991703d8b916e95c8b94f513216a498b212be89ba64a47)
(k 8 12 0x31490ba44551274915484e962862b0c9492382a427d26cdc1e73141e9a244fa3e51549d2907d2dc867ab91d248c84a2e47c860e9509ec852985861cfd174d921454e962c4c4fe4209b84b1448a54b91367a2c5312444db142a922957689530c9b4e8339e4951ac309225d3ec945c847ba69e24282852cfc51d1e45c863ae91363fbcd8618ae922430c30cba6190922b94c8c318a4aa6dda24f21122242b91d2912ecf41864da2662ed0d29d1d615bb7a875f48e7e9392713da3a4e2987c764b49)))
(br 150
(br 52
(k 7 10 0x90ad5171494a973411315c9e74d28250517478aca82a5c35e621ab545d47392be256922247d152954785cad454a554627e59cf51312144cfa217214a8fca890b909660f251120fe4dc844d953133eb04488fa1d6861841c986950bab51f536e9)
(k 8 15 0x1ec75836c750d486c25d18a4ad3422e2ec3521b0a9af30c530c0cc9a4a9f51e49de61545aae5472523a3ad364fceb3fba41fd123a94a2a47f3eb044d8953e9255185a8953e94a8f12a528fa7b8389b1fde6254c5748a50fe7d60d544489a0aa3e9364a14a3ecfe263a57247121759a6254c52729296ab92954622490a55e66082247ac574cdc3ac35a69212e845c9b86890a55132ed854d798a08ce3dbcc1756a4a854a55133ea3ca39283aa24899f58250c5c98623c7b3eb1422eeb91a269b748c32c474a427f1d252d8222495588a57ca6c929d2c50a518c7b8392551c2eaa1828118a74d245889b42e4245dd3251d2b90e962a165dc4c8e5b))
(k 7 12 0x26d8a30d2a30cb94c921085c852a412c5472506b4352a1d6d36889526ca5479253b546294b94cc1c2562a16d363f88f34486a5552f30aa186754c8d1528344d63149b1d0c318c352a23ac51a4a5121494de68a6d3ae92264d9d23ab042d9d60bab92427d14193c1d322249518a4a954a506b9c8ed92ae546242599f4896089b27c759dc909411a7219283fcf57224b0d44a8c8693108990a270d3eb04d33b))))))
(br 89
(br 79
(k 7 11 0x265074fc2651a17c496124cd5e8644426c958aa3142214d21aa5341cfa1a51a18c6a9325369844ae4839f58abb09da8e3e47d1a28c4a9133b69828e2a88d5c0c6779291a266af0f27b1f22a8e8c9cf63f07a1bac42921495d221492a420f32516a8e764843aeae27b57a1ba43ae9e9f89ec24b5ab84b60688934424da5a9dc859ba8e522ae83c842d4ba1bcda4685f2450ae923a7a86d3b88942a8d330b)
(br 55
(br 131
(k 7 11 0x4952707d509439692d4967647c254e20cd47436997b24274d4c5acee4e9b29e5be8e16a319331d1323bc867e2f67f4843bad64f0b29a25b214f68e9b8a8a8527a989ec8496cdc5a932a78752666e132224f65a2664347859491a45aa12952de3314f96adf6b42c12b1d9c97b96d1c8f8764146763a18a0a232d47c8aa1285c9488c9e76eb)
(br 121
(k 6 8 0x7d46d448fdbc3b9871ae569bcfc2877b4dd370f08aa567a2564c687117488d11ab1aec8fb169b1172b0fa9bcee4327)
(br 71
(k 7 10 0xd23b8eb2170f8893f43deb2b0bbb192175c7c3991642e3e2eec624ac50ee4dc2e7e20aa1a6c0e69b22e4b0b87d1c2eceb222c595e1c1321f62258e3f2510a94932799084298a5109b879d675589470d261d7c75947b9c2c4352596861a1499a4d4dd222cb99170b23a88a1618a318eb2ba9911a1bad2b27)
(br 81
(k 8 14 0x34888a069b1cc69a7953445031a4be1d7218fa342f84d97d0309575c7c9a414d23b9e4628e21d2712a90b18a389251edc4955c8951058e9c4d28514304abb26c15543958aae0e3eeb19892a6c4e50a88cac84c7ea6284948cc0ce529b10311a76a66aa879ae177715f9295f95841706a9a172b094c3469c8672206c52664a095759ce233ba789b09981888a549a34c2c4467616c4d3a9328d25618b119d86b85a14be11119a06eb4ac95dacbda564f68f0b121445d73b8fe1c9d88523a0e938d0e4ac512a0e936d05427f24a74a35d62345cb1576276691cc6b09d9299ccf48eba4e25894150bae16222819427f07525466791254a91162a353737)
(k 8 13 0xeb1dc1de4e5b2825ac0c3b942171aeaa7272d90b819c412b71318953a8b58290540ca138b5443d622070b74b040553aa22eb26f0f2223735875b0c764957727b1f1d23a6ba68a4b27212689091bcad3b2da141ea3cd14436170374a0a9910b4ac779f83e9331107785ba490b068e1d30b3ae6e2b242c859d5624fc8b3ad2b82b549910b8190b4ae7e10b4ac3c85c0e8e27f0b23aeb9bba6863f1d6c187d1a6428292107d46a0b114c9532a6eb0af98c9993cadaa2ed0f177276092b2771f1d681abe444e9629a657c9ea66174709985cded64ec859b485ad4d3051415aa4c9d2eb13d969119292d85c3c24b9f43e1620ad523a87ba5d73713b266564f4b7aa6e975c9e8653)))))
(br 97
(k 8 14 0x3cd23074cdc21d5c7e1ce8611f21a3c2c7a8360d5a48ac74d1d1ea1cac08eac66343c192918cc13cc56505a1b3f7b4d9471aa3d411f73a3a6e8592a23571099e963438583d64a88c2d3795c3c798714951e0e28f60d160868f22eb623e2b031c96ae12d31c94732bf5b17392dee8e8f8583b9ccc18ac04f348b53b9c51e79a2e57270914a91f23f77909324b498a428508f90c7daa0ea9911d93a4285137214b18ecb5d247c56e4e8f04ad3494a34a0a664ee909546ac495c1622eb)
(br 49
(k 8 11 0x10a47cf40ba91929843a4e2428489c48f8688f36b44244d53ccc1908914a90782bb4478ba16c69112d5829d2b50c1095349111b522531121368562984255826aad43ac7593c794285f47b46421ea731a4790b639d241ad93879d65324226e1a03b0f7aad414992a14aea3b1187885073225d71193b45d28d1221ea5f3c8428b93bc2c44a345090a6b042c958a79908f5444889b41cc4385c3493a1e1b43ca16b618b112868b1d0f5ad8eb29a35d23ad3f2a45cb4e0a99)
(k 8 14 0x711b44d952691163f88b5481fca39f858dee1e771624a97c5b4d9d426d620d5689073ed464221e9b2528b74a3444871112388f3296281a51e7107e1c60a734a8e90718e9da891a2791a68b368710da388676b2432318226c7d47814cb526c2d46444c128c0e703aaa42e91fca4223375d88396cf59f86d3a43ec864ef34692b48cc1c0c25646bb12a2da06255433f085c1ce64d045c9c561d30b2ec7ec11a6ab8893a4c11f92347d11839234fc2dc9de65d03e9230727ef39e842457431d707142f3828d10d281ad5d2711ea0f476a3e69123113d536255168f11162a1a245421773f10b57e06968a122cac4892a50850a5a2990a0b1f76842e42691214d9d71f26f035aa8cea0e63e8398fb2520a712dc448883f748424593985cd553735c2c3f16d4703282245117488f87f0b51bd4749123a869a166b3ea853257)))))
(br 105
(br 92
(k 8 13 0x485131ea3481dc7f8f8d66f4a90945d0a27eaf92b1d03b8fe6f4a90a5d92a8c4862e828849449ec5d4a286b589b198a191c5c7d4086b4c89527aa53185d109266426d1f4f624e35a872d13654cf61dd4645e871f37b541f51f34917264278eb8bd7d0a26d42294a12124c94aeb1330b3195318c31c2c9688bd0c1fd214149b538fa6cde21450aa64f1426309936946771053b90534de4314ee1a63e50904f707)
(k 8 12 0x2269909f264eea314b8f87b50c1c9692d51c442849d416226a90524e275174b6263460b111422554b0736842a4a83cf452c14fe2229d284889429b0a18381ee22a1479aa6990aec4b54234889285d648921075b4676751096290d68ca468c14f60849da313d88fbac4861b3f37a547587590a8410aeb244989b4ae20b3137a25aa11a1a706369c43448375a142444698a4abacd6242951c5366f2122d309344ea829ee0e0b30d10a45ca621a770ee9b9289b88b1445dd6272ed494ae891363da8546b1))
(br 93
(br 147
(k 8 13 0x8523eb509b6282093234a6f254488fbcd075ca749091f0c71108fc864a2575552e225ee0eeb10d88863a5a7a6d4e83f9d64dcf54a7905ac345ac7ca1318b9294f618d112148f96d8617cc331483a6e91a846291a8fc182db0c41d6a52942570e22a9ec6228445de683cf45ac84fe9523a47cf541c3da1b035a9311169521a79a0e9b5289908b40cde9b12a2d536099ab8f7114750775ab2634e8889a51d11d9ca461bc624cd0542e92425a9d64867e81892a3e2e52c40e5a8eba4aa08f689ea9b1828906d19ca647a551a0bef341c4c65a83a3ae926e83a844585b3488361907247174d8889ea9b46a3f06b1)
(br 98
(k 7 12 0x4fca490a524865b1304fa66424c5ea8f812a4da6a7ca396c7445ce95a871518486af5311e51c5c276425192d749363e0fa9689f8fba413e3dae4e2a3818b4931759174fd2b4de429d27c4f8e2a342c9448c7b5a94652c5b8f87b18c9f42825b1729ae43aa6d4307042a24951374ae429d618479bca10a137a8d3623a2ea14378f64ca74fb11)
(br 77
(br 175
(k 8 14 0xb71722c45dbc45e5a158be44cb73f03cd171f9a63e3cc8f7a88b89e3f3ccb613c8b8fcfec307f3088b40c58a2644efa8ac5c519023e8a3428851f6d2164813fc1444e5a4564608c4092a5b9fbccd24fd032072912d9fbcc11e45588f555e7a16e271738851bd4a140c50bb4255112862f07214ea571d25a8a5c7eae2d5e65a4eb8398c2271f26f3f79817e7e0fe2e5911a4093c5b5189f917131139fc5d1e6f)
(br 168
(k 7 13 0x2c62f071174905f20cd2246a488141d5cb60e28d1d2799a56a184279a4813fb0c918a12147d2043e90a40da441e7e9b9fe0a4fc8b40e521214466f5322d3f7989bcfc56d1347898c8c9194713a796b48e0f57051cdea7038b95c409e68384a906691c4909078aa04b6205d65a98c889ea9d91345c8996d032b88f98267102a32268f8e8a52743ccb651a36926f)
(k 8 13 0x13b01c4952d8ff078b917571421585acb60e486933f0692f847c7cf55a853d239f89e47d4f8bd5cb60fa4f1d4813fb0c22d0791828d079f8ec28ea70322cea2d483c8c3e90a40da43a5079fa6e7f8295322c4096b11af527cfde61ea7103fa04f59f891ce521ab851d4e064514a3b51a2848b254eb7d27a4460a446420754091547158b95c7991e1137499c7616a670e246a8ca9a7ef32783fbcc8f0555091aa34083a4d2b5459bc25b4979a0e6081be3ee90ce2550b051d2254e942983212d888a14829d3570ea4699ca5c1dd60cee90e22bbcd6a63)))
(k 8 12 0x26305254e90fa34cb47489bcb60a1f44d1066990c7cf50f6748c11d2714aa94264d645c74d5ca61326b254f607d42d760e9f0b913e4210669132a50de359327d82896c45232232174874ae4a50ae7d4aa842052a508a1348be4254a4ac285023354c74a3e35a7c214d66f1ed72a301b562c30b57985abce42519a47d449132c43cd46692267d478c11fd3b23e478fc83afa8a8ff170d64863e634a83d5861bca3348fa891468392514f89c7c7d29a54495ea14c5a1bc53274d23ea3ebe8d))))
(br 84
(k 6 9 0x798fb1f10644cfb11222c50d182886a94899f58243d0544de644d1741489dbe229b21a3888faea4150da4d0c7e16c7f23e868fd824351f2b289b0482a27113d88fa6c279223f9dde695)
(br 88
(k 8 16 0x11a7b42c3d62e9b0ea4c5ea42c3c96959146be8b94947d0f4b7072711d216924363e3148d11a8b22691a6e5a23a85d245163b1f12945d8a46cb5d61220f66d2452ab891d4368a2865b42d248591711b295a95750c7b2dbd49583aa0b2b3d847c5d372d9f89cc750d09b869d486ca496c5c8b92947c75cb63b8393ba416a3aa2c7b3887b4688d257170f53891a754488595421ef51e90f45d298ea1a710ee8fa352a0367747c96a1e93c5d36c10b4c3d164350f3d821331459c64e0fc3ba5487a2e8912a8b11e7b4688bdec09d5b3b96c458e24a8b64c5eb0f49d36f3036d0d1a4da1e5dc23d164de0e4e4ac4d92b43f072724eeb8b852d27aaaba8d143a5c3486cb6524b50d25a87a6e0b11)
(br 82
(k 7 13 0x2e46acf40e5aa16d82798552349b051a4b542db04f3268ea23f1d43468922f39ea54a490d96a3e54487a6e230502e4e24296d0f4d90b2549fa1e9b6092d88c4c8e87f8fa2226d0b136859d48591f3fbae724348d26d0b21a751fc8e90baba14919418e8a89c65247662f59f8134858e885a461b4923a4aca6d2e1b1f0479cea25ec8b15c86d553794c464ee9)
(k 8 15 0x79a4b1341415d2560a545f48f17d3695a1653d3717d63a59d693ba413cfa28298a4a90a347d74898c142c8dae94494d28290ba52a6924213144c15aa0614dc4d8225685a4e7584a9070d44e977d25626e967597c86a2e85d8dd27702834592c2dd209faba8e9b89f11f47217373b84da874d3acd255d4323cbe4dec6e911a859294db069624a2bec186ba450616356972193c7c26c89608892272d08d8b8c189a173f748813cc44b042176344ce42a2717491379951225833f1e65b5830f4abd4429ea42e260bb1f414a1a7c297059894b8fa6daa24293c7c1fcfa2452b2d02b14e169f10a8e92d484a4a5a1fcbe1fc613bcfc8b8c7272ea6dd249c2e93a3d61e93a6de6b9))))))))
(br 79
(br 131
(br 93
(k 8 14 0x3e8fe671c42d60a8f1319987d41697110fa1fce2479a41d27d224ce3faf448d2a1e51e55d4b88a14888689a47320a899f51e162398eb2f9133ec950d4d8348fa44d37250fad1033cce26a1bdaa423cfa12a88942ae9f489338690713ea84e61cc4942842a6c222ab264ba4da627d344414eb3ea855248ca11f691a22224449f4449d2a542d749993355888a92b9cce6e20a9ea851f27276d5e477714218c7b267734ee6e214415da9ea5aa1919ccfe4251510a255423ed2316c5c9098c44c474fa9550a651b51095234fa4d8952049d9f49b8f83fa242a66288899909f57a12a7b11347a6c31a761ac954c9cd421fc4c64299aba7d27e4ec9d9f6d13f9112b8ce7342846c4ce90a22857a2706d1fcc64b5578b97a571d24a946212ab3ed4bc48559749528ea23a4368848c6669505f98a22a3bd99cd2c5)
(k 7 12 0xfb45462a2a7b2228520a5ea72b5071214fe1fe86858731053890a7f7d88f1dd391cd6aeb0fe9fa1627f4342dd645492a7f0b9b8289fc9d93b9fb150b7da8c18a9d4e462aa4d25089b2853244441622549750a214272864956a859535703c92b15476865a83e984254e9aea14b5276166710b4293a415527f75891122892e4868d65c90d07a9521512550ee8a888c548534b14314d21123d455727f2a546ab))
(br 139
(k 8 13 0x2d490af4448a17590645815a7f43112674d8869dd035ab5410689494c544c89a657a2068928445a156311075ce52a10d52ce492a228544a8c5c952067699048f11ea911e54a15036a862a8c8f24239895a892354bac628f9698a39b8aba3e46431378e91317b214c91310b2162a264a4844da5b1361c4864a03e90e766789b4c69882c5469905b6905a8a24ce224c551cde22bb17221a8969952286819ea772143f8a631506106c52a4be314ce1ea5f12a449a462ae4eea325a2ed0f7a8519a58a4da3e4a4c5251a6530fa4a915629426709bcc60b431361b49d8a9d69912a10d2e86f2169a6962a8c5d90544d523ad368f88851a0c28912991232889944d0ca191e40d229b1312d6061130321546c574aac55d0a7a89ea72b512362aed1e3ac7717654a15aa7484ac3c1fc8b999d6ab2a44291e9baee22c3)
(br 59
(br 155
(k 7 12 0x892ac558ab2660b111d25a89296ae90b5859f72f399250979627b54c44e90894c9d27f55c3c132c1cbe1e42cfe2641a58a9d132275d27f55c0c4aa420f721157132c622242b32c5aad309512a44b14d213244b1440c2d721529124a9c9a5a61329d9ec3d9aafb12d47d22a389935c2d66a3)
(br 163
(k 7 11 0x21e7da441d24798c4bd325ec2c3192585ad61e730fb628fb43e16a30cec313a5487b2224ec0c4ebacce112495d2eb0d2c518aa951aac348b52cdaa20a9dcc4999a22347749146589c40f655cc66668c4e2244cb15749d93243c952c6ba7312226cab47a228511f5a962a0a5b3909b7c9133daa64ad3)
(k 8 12 0x2930b26dd26a931889cca5897d8cfeab03fc14e65c96a5494307187a3d663a42a6631155bac9d84d8e73b5896650c2aca622699339132c4f73b88b4c4889c944bd34897bec8aae4758f6715982996a485f66922ab955a8c4953a44525548a95ec74a234b1d23093aeb0c54c83eb153b0333844a64e93f81ae162648362ae41b8a669044cc58a5497d460c30f0e987a44157033556a7f05385a8d66136990c219d2254bad861098fbac849a4256ba9892127b5d4c93111e852a547251364ed623ac9b59b54908ab899092654658909434d182c45a757)))
(br 155
(br 51
(k 8 14 0x8eba4a684c9ae2a18cbd98c4428d8a50aa4448829fe220fe4d215aa9b044934856a9210bea5a424c627111492426896a5f98a7ee96281f4a13dc44d528d537b0fe40e4a5dc8d2a503215aa485131fdd2234298d27f519051b47aa4a17cf74d0f535a0b1588d4490a2a1e43d4855da564a14da392f98aec42af4b18884ca6cb52c5aa1fc9522546d31362ed2a2449b1f542284950fa9b4290312b1112a85285322845c88550d0c5092b0b1033d9f2c5748b91a662a5546ab1d218abb349414445d88c5dba5ea1e43f8dabb2ad0ac3)
(k 8 14 0x10322c89a4259962d31132c43eaa5396986f1f48b81aac1fd1228516bb2424592f50e0620a7f5983faacbd344790ab99c4c94ac5a620a414a7572ae3f9ed76850bb0b8bd358bd9087d1430544e2222a59c0c598fad397a640f6bb34c34e7682c445cc0c9a07f44aec68acd0a50b542161e2442447d3f9254a616ab8188547c8f94c969ec444d61fc853db1576e912141490a0a998893d4841f577056a8bb748599fcd3111829d22ba189117a6a85d1e532d3099698d52228531eaba66da1fc5e80c8aa222ba8aee5e30c40c42d5cfebb059a64ba58b4ca620c8915d06f359349924a8faf616b30994a8b912ab33f9522147f62aed4657))
(br 51
(br 163
(k 8 12 0x18c7322269132449f47c89dbe56a24b33088d2cc71f758b50999989918e3eeba8a6c23c82a48a17c8f6a905aa971323f1d7492d1123d9bcfb92913282969bc2fd2e22c51d62634b2a444ce5461f503214a16a87b08f98a3e0f73389aecae81c6628f99af4b18889b1374d0bb4857a58a24318fb11d4f9d890a3a85a3c62a8d7af917aeb92b4c3ed765484c91f0fab84da5236cc4890479bc4799aec85baee6c31768888126dd2518a34fcda26c9da064711169a1f671034d97c81ace40cbf3f12f8893bb389b2fcc4f611c4a9430b1033c84d42a6dd6ab)
(k 8 12 0x828a0c96a71f105a9c4c4c9516a96d2da7ad46233352c6a90d17b773d5d2133255ed5209b2fd6d6747c92c549293313a8c8c1f60a9095d10a550c64d8951e6ba4845dc4e628f92844a6c4dad42260ab16a8264ba3ca0abb125908f282af426e0ab1888479a45897b392a546d31ea52d4242869a54b917247cbd462e434a544084d7a97a3ac3ad22431450a8f2664a3e41f6ba409f25cc6b91c2c215d69b1217cb15d223c5e8a411f2f3ea9226c4285d3ea3e4a4d0f61f5f31318a4da544a916132953d82e90c692f4fa5f88aac44dd22a4ab1a62221eb51135dba45064643c62997a92309d2faa44daad0ac3))
(k 7 10 0xeb10a8b2062350b519f6b333644c1f55e967daec818c6479056a8225aa225464da487321637a8c8e898e0e3ed514999a127a89b8fc44e213247c44d528e262a48518c730852a4d25d9368f1161128b1667cc2c89a6d1f5716259851a2c6375c7e4ad3))))))
(br 85
(br 147
(k 8 15 0x1112225f0279fd225483fa2cb32fd243384f22c8e8316a133abac6446b67f262d32a5164c496c44549dd075992d9fc9448856d1543e5e85c957a4344d20e830a6d1eaaa0c96221769918a8511268a469228486c4448891338c175d24246225f10d88a0c1da8942a22145173157b2527c841fcee95a2e4450d2f642345391d6b59e8bd07f60a2218abd1172f1215ecf64a34ca91fd1da48dd0727e17b254862e672f8f5445070c15e87d436235b0ed548f5488d344d248890b5e8224fe1fd667717a96cfe5e4b47cbd67b25268bd444b5264c51ea3e8758dc6734aa5067916a45885548673ad3619ceb62ac4223174ad761a43484ab10bb3ac6e838ce430b61f57675935521dd0719c2d64a83bac3391675318338753bc9434942428753bc1da695)
(br 139
(k 8 13 0x6b5dc850509e3e50ae928c7a8c23d62a9c844a8eda5f2220e93d6bb33b99072ee7adb488d6eae831412825ecfe42215d251c944e48551905ad8a392d0c7a84252d1b9112862a695191d1ea88b0c51a262152a495414b4ce3e511239a576c50c18aa72182123152f99e1e41c5f10a9191127c95d69b0bb10620abd2f9fc17c6e6b08a3e9366224a86d5e7213d34a2b2d14711a08f54447a98a4acb56224a96a8c4b5473f1074192a89ccc9294288badf2a9)
(br 131
(k 8 12 0x19c1fc8e338fac512575a6c4b4d62d856cba4d44c8ed312d4ce2a1a69126c7d908d308c62dce3a9284dc85255350b24b1d5e89c978a9225d6699511e4978f2d325e3cbae4a0b642b4d2ab30a926906134833382d9064713685982677591310c2162621cfc4889c2452a28323152a0ccf1e676998c3a4b50a597aa49a1fc99aa413d929e49a49626134754a9f452525268a189a6da6125524ba1f4693c9342a49a3aa55d61123fce43f98b152a43fa954677)
(k 8 14 0x4a52d495130a3859a72f1d669c8d3350d7b11542d7a3050a2f44e26c75c2c9f3f1d248c4952b0b759a687852e1ee921e95bd8c122a748e944d830f20aeb9f98c215623084a9d461698c310a610d28992a758582d97c1f333a8a16833fa2c2f67e4593fb98b622c62cfcda18c3eaa49b60d1c62a1a4287d0d399c36222943ad8251beced30e9214669ccd2f2462c6669b272424d1549a41db333f93634842ba4fa291623ad86163392a4d20c5979e442ba4fa4d9283d54a3eaa49b0f9444fa4db4e26069358eb26aa475946c534d2a444eb34c769874910f5485b4d9a71304a5e688c3ca33ad5269a56ce0a530aa43047b26c30a955203e9a536c1338692c5170f14aa324a3d92534859913253eb4e8e77))))
(br 89
(br 131
(k 8 13 0x3b43ad365494afb164354eb7d9da529463b61a893a44ca7a2672d2949974826cfb98b4ceb82837bad62234a51f66912c6f5192f41435134829464c99424f1d7d8de4cba47d8fe698fb5189b5dc348ea2a3ee0ad1a49c44d896cc5470c25d26642588910de1ab143a896895182a7317d8fb2e86f3ccf3212c4a90ea3ec69d1cd22a5222593f37a8c9a51c799332f1221f7473489637a8c1bc9b518e6b138c94379f63acbb2d90b49ca33ae3e16c6f88848a224d0f293869aeceb3ec9e691381c4d2bb25a9f87bae87e2ee8e1a47da969a510b69907b3f86f47da654c146e95)
(br 147
(k 8 15 0xe921a989213ea1261c443e936bd28e988a0a1e6f998eb7d8968e675a45860c3a8a454a3ed534904bdea5ea64f23cd624f5313edd244462af6b61d297a645ea1a7abec749eb4106d2350ad1a482a454d25ea5e84d470a52a4d25eab6116911d2a52a693312b8a913d74a642c5523a533491b97c7987d9d6a5222990bd4c9e65e47511222d521a436472d7487725279aa4a5589c41e65e89114dcc6ad6dd23acd590845bcd623ec6993c96b0e7dba4b12b82d4ba3cc8499ba4b13b94730c7a88b3bcbc9787326c7d0fa571ee8e619e45e9aa75ba5320fa990f51f415e225d4ccbc869e6b154c949184dd1aaa0a25b148696184455f3e96cfb22e8e49488d7409a7b7cd1c3fb0c0cc349ee8e315874d12d3d5d21767b30d0b88ca42a6227aa646e95)
(k 8 11 0x254b6a94fc2d9f6075aba7e9b9c83896d52a307928ce2928a5278519c451c967223e7125e51c9552d302daa4953e895349363ed5f17c549a65634c2daa44aaa66924a3884ca0a5ba9a6e66bb18aa38879a62130fa3cc50d88890963314f469c36ae3b4c31f6998a3698fb10b51d74a987d1c6994a3b55234c8abed4757a484dd74518b5345373130c589520eb989a5464d09990885265d222d621a54629152485a61bc4dd7411a7b588f2a98783495c6f51d1e4a246d31319690ba4cfc4bc79b44e99e8e9958b5426630f034e5a54ccc9e1bcd39f94314a1ec9e39d744da143089a31aa61f470a913279978614e4857488b588fb51d5ce277)))
(br 93
(br 139
(k 8 16 0x812344091a99a4e235129b16349df625a7acfd27918a12a48e1c46e690b63f91a628852342d906c55187f1828d1e684b154205d2f48d206be4a96c969ea344d645c8c7697a46a0d52444162afd4cb63d5f62c6472507aa2325588abbed467103e67e7996ebe214ab91647134d82188d24713609d6a93e95c44c3451251a3662828c12249b1f5021c454d472511a95267130811a55210269628dc05a9e6633f8991ebe55c7127f252722a4a134936ad87caa67f131058f9ea2a49d3c8698aa5646046a7643251c41adea1f63e957d92c75a3e2235322654e3f333392d3d42718a495134d9133396e7e0e279306b11212c64a5b939bc7a88d0c17aa229b588629371f4453ac3)
(br 131
(k 7 11 0x4320d52518fa143234cd36572461fd2a2969b8992c25a69445521f5114e91f2c5091cd427b136278fb139131074b0a93e8cc0cd376b0d63e82717d36f32b96b52cfb262929139691b5f12f2924ac851d44d43512c6a5833c1c9c960b6a90d320c4e2262739a84f73f)
(k 8 12 0x2a269c8c1a7052f4d2414bd4dd4c2f5364f0a9348fa4da2c1115498b531364f069919f63ec8289e58c8d368bb68990d250c8c89cfc7d93c4084aa530591a2ea24b1321eaa8c8d36c333e629a64152f44c699134da2eae0a32a5f2609a4609f49b278af9a6474d3c59f73307d629532b051d7e4a99987139f93325e899875747c26cdf3f13c618de8b33d1c274a92f8994192a0fa4dd7c750a998a2af32681b6622563e9d2a4d22c49526d4226ca11d2589325091c24b1d5e915475ea25542279f8e92c4a112ad31fc2587ac8cf6a905f4d87948c348fa835495c3492a4189517aabd6cabbec961c41c5371f378856199c5e8b13890628483b391d160e94c91142484d9ebe7b132c3038a849d7482d9067b4a8dc4c911549115095e5727)))
(k 8 14 0x2267b0f98990750907528debd0778f92144e4a0e292c7c37af60eb513f51cee1de0e0ee19e723d5a8a3a0e49462123252e8f528672bd242224e228e71528beb52ba8c1fd361324dc9c8b24eeb116494fb7588b4d9de3e43c3f9169b7a88b1823e46f48d170de7745834c5c77399c48d11a9d0b2304712789d1d5169b5889fa6d0b0459fe66047a4c8c46d5dd677020cd67f99882db445a561e47c8d75c5c1cce241886a0c45e0d621d608eeb48d24278f61ecfe4750d444e67108b8890a837483b9fc1fc82910fe8b4ac9d4ac3))))))))
(br 131
(br 71
(br 83
(k 8 14 0x12e7b1a63fbec4b87d1b5a61d4413a45d3faaca1c6c13c5aace5e25de61117492a7f0e63a52f3fdcc24e7e59c6c1fc5b31a5e1642c4b863558ab2dc440e66385956a148c9c5d87da32bd518c628c49c38be57a88aed1a2ada62f44bc3c609fc284e6698fefb16a2acfef9528871a68caac2d9f31110e34d56a148c744997a46cab50917156a1117468c6bd099d1d0588854aeca35edb48217abb1175da3438aa46334e622ec8798c5184f5da34d38e92f0ab5dc5c5d87e45cb7110790f6a923576bd0e65aa4cfa0c1389ccd30b150a2297528ab42c51c5c558c12dc44318d355a8523131a6518b528eca2ec3faad421a63faacf117655bce2309)
(br 89
(br 74
(k 7 11 0x754352d16a7491f7dd741f4b555a5c15c7b85c6c156371f75d46d5248a9424ea612e54aae22153110ab888a4888b649c165e4e52d1262447d42d7496c141a4df1b08fa443e9da692b86937a5e16eb21618d0534cfa4bd3d162ed494d21cc31a7c49e3e7b07d2d9a6ab488a32454a10a1c48d369d6bb0e246b0434d1f29a450f1d1f23b64648cb54994748e3e11a8aa3b6d4962309)
(br 146
(k 8 12 0x2a4c27d09fbcd474d8eb4f8b1bcd0b4c485bacbb210894d8c548ac442dd63ce12a31563e4eda394b2c64624258cfca3a470f798f903ea5ec6f32370b0ab7c8fb859310ba3c9fc3ea5de691938a321c47d1b989f276a463a1274710d5356243c8cf38488e9e48727c3e91f526632f0891464be0cea55c2dd64d1623cc85a5e919398f1624384399d234924f1f236f9087a4bb63a0f30b10e4648e92311ae91198cbdd648d1f4461271)
(k 8 14 0x25c610a5a697a123514d48d8ebec7ca0ab510b4d5d6ed16a445363ee4e8e9230def33b49344448c9c174ed469231d32c341fcd32344896b27528468a35288548bee3a23afb236b575ba4518f621c4b1cdf60b55d927471e25a84faedf676c8c9fa1ef34d87d96b3125c2d5d258bcd0b10e58a947490e9193848b44246329904394630c663e49d7afb3e48fbb63a119a3a7c4cd6323222f38491124caea620fa4b1cc5454bb5aa68724e22575050e982a7c9396cbc51ae61f92e82c2dd60de5a9226511a5eba43b64679c3444869912fb2d49a2d61aa512e348f39883ee1aa92d54a1f6a5bcc5bdd30b10d7da172f48c9c4f851cf6162d50f9190f28d0e1fc689f6a30c2b552827ccefb3e5231d13382a62286416324b1cca98e64c44f6ba82c652725a1c939788eb444567a8eba41da7551848ad60b1985bae9271)))
(br 85
(br 137
(k 8 15 0x1112855233bac2952650a8c51976143534bdd611d9697a199f58a24a078e3caf5b99cbda60fa854b43ce5a50a04bd4d833baca31094894aa11465daf44f3f14a25cbb3e8a521c9a1f4a58584caee08a3c934611fa1e7d26684a1da610f4aa1ca51da42cf2176bd979f552182670afbe46a3db4ceb0f2308ea74a5d367712d2324db06723050a047570fa50a2265013aba225b548bba15531571125942c6443b149c9314b6ae3ae7e0ae66a9518e93aca9c448889b3170b96d5d2e1f48710e4bcfaa913355eeec55dc5c10e54a32475d9192a429b15469f05d549333052254c778787d20a15cb69111949d0b48bacce294748452e92a7d14a16c67184faa910f9fa45a62949e891768953b692851da16ceb8bcb4476a68bc452e63)
(br 74
(k 7 10 0x13f45cc534c4b17c2ed5269a1c21d8a2448727e2f90ef969c74698912967e24c4295287294ee0b66992e9131c9c1393f3b8508279f8ef1d0693bc2cab8b525e5b176288ba0b571db4924a3ec455205b8a84f9345742a448ba2282aa415a5cc6eb)
(br 65
(k 6 9 0x424bba1654a8c426661468ea944466651c269e2452f0bd489e64e7f12f9f97327f578b8abae71716a42a7e161f5520a3b9c5cfe17427e918599cc6eb)
(br 47
(k 8 12 0x1273ac75cfc425471718c3047a1b62a1fca39f8c76524e4d9d63193e8bcb424cda8b8971d27f318a32ec368faeb4fc4431a2e4d9392ee3a93af44f8eb8b843bacb628c51d4c22b2d75c5c63498a32a4549346992e3a5d66312f75c5c2a46d1527d75a7e2245cfb176e949d7b5b262849d62972349c25e2e85bae5a2a475c5c5898c7597651a7e220c7271f71d5ec94369529283fa94eb498eb122bd9f81bda69107588a5c489d67f31888bad3f49)
(k 8 14 0x1a4baeb0fa0eb0d1f6225ea445e921359629b22a8ca424652122f574993d3b5423a50f272a0c54414978bc843b6164bcaba7e8125e2f19968464c317079b69d27d88843c88a448774d3c7597a08c98b3f97bae5b1716575bec5091996bb63a122b112f998877688743c7dd7d0bbd9dc2851113d4c434f2245633f9389fd3c871da1fc5ab4c9744879c3c9734e1a9b12e208973493f2847da230d9894a2d431bed232703fc3c3bc9df621e9b76c744895228c875085acb493c74ed4485ab4c309fc5ac2dd2eba4879a230f2969734c43a9679a163b6a60895ecfc5898d232708521c91a4a231d12204fa46bb111232d9789892e7d314f25183eaa49143bae4a4d)))))
(br 93
(k 8 14 0x22ab987713a468fc7d88c2444c2f48f5f9f8bbabe353b925425138b87117c998fe293b509071494ef27117426422f56b131f851cc51350d2709f4f0667d838a4afb1a8be13d2f3f2ba6c02672f5e9e6a92749e20a79aa49d3bc4cfa20dd67b29627296d5e461e3111f61252c5ea66fb16a23b1f7dc5c89a664cc98d5c9211f8ba0a770cebd5ac8d362a43b9c4474a9a496b8fbec25e4ddadf71775a7c79844d53234bcb63ac99c263e247134747d5e83ea742495747cb6a93cc1a262a741edd6a993cbcee0678dc748fc24afc4c909d6afcbc53d1b90a664cc6d33892a9f13abc8d3e46d5b44c75dac898965b08aa36a3388b5c7dd647e3afb0e247e121b49cd5e272313a2c4993889d1a2a3468eb2471354a0e2e87)
(k 6 8 0x48d0b136f93ac47526528610e93b86149c8d36b52163ee3a89890be4adc743b90e4996a0ee7d78c8d36bd)))))
(br 79
(br 93
(br 145
(k 8 12 0x12516a8ba9458936162b552a3f3124a8bc4c528b52feafcecac96274d3d72234b589cb40834f5ca2721135496769893b44d879c89dbc478d3c898f15cbb42e5e29936823451389a438913749dcbd5a82e4c628641445374f90d2c9e94a4ee12243432b7352861da9b21eaf31424466f23694d55cbd5acef1e1c4a1152cb07ccec3fa857343a7868cc44eeae6d0e98ea12788658e99d9f499b48e94eeae7f2765ead6bf1b0f13ecfa5a87f1f67d2d48c96a78ced4a0b54da3f7909b658c52093d2d5f33b24a90979135259360dab89b314bccd4cb4f5c94d16da7b1ecb125a6a1a7ccec78c44868f9a5c7e1333)
(br 151
(k 8 13 0x3ed332d43b8e6b92960ef4b8c95252d1aeb0eb9d87d534e62cccb439732774b9b839badf62c3633ec563ac3ed462cc7d3edd6872067baf93c9093389855a97192964ee06c55c88d2333b11f8c82746becab75820a0699b148e882710770d899b59f644556eba18c54ccb5956eb1599c4849d8774ec3657ed6eb0ce96242eb7d82765f44d8ab9152eb55cfc9b8fb8184ee073723afb5293322a8ec0c23b6d23a90d0d192084091d486868c9049fd7c5b6114f259152bf6b43a7e99cd412d337dc7d722d6214b5c7c96fb07d224761b41d896893baadd67f)
(br 139
(k 8 14 0x13111d4956221c4949575a14a3acc0c4f53151c90cfed64e435cfec71f2062c7838991b1774b626acc0e7625aa88ff6326a28cce213593fc0e9e17278cb4cb14f26d13c1c0e7f3704d6f2b99d8a9465d656e261fc08e893fbac509d689d5e9e44c3fa7689ae45763254bae7eab2d61d67f558eb21cc61c4cb2e435a1c3b87d11a4ececd655c4c9da0a1ad0e7f07f0cb368fe71226775c86590a332250ea323e47d09468a0a134f9a91f8cbaef227689ae487277431d621a12415139f93b8fc64824249d957130909f51f9aa32eb88a5c4d8a33b8e6086870eb4386ed64fc819fc40cfe1f09e9fd0e3ac7711282a7a7fcd91c8187f8fbec9617b2e6622349fdee3a6d11d82887429094c9fc819114b6b6eb3195753c28cfeeb44caba1d575f)
(br 157
(k 8 13 0x28c7f04f25c9d235463fc243f93d8491303f4b172ab9998425481464749fd724dad455a9c4b58a25cab12ea7cb537a1834541adcfc4b875a36971f8c8eb232e90a7c4e0659d1f75a5c505199faad37bc884a37434b446d3f5ecfe51ba44654689c0c4395618c46a1c689fc8e4f43e9424a9ec9e98d2eebafc748d9338c9360ff3526e9b1d719bf94b25e3e16a99a6e9b16a999a319208f129c238954d88fae46a9329b3fad48eb46be1a3132948cbad530524a345462663698449612f10c6af9870d165dc495468a1549715d4a325632eba589b29496a8226b2d689154cbadd2294eb8294f04bd7e96a3262968a392d5c07e9629c7d55cce2711)
(k 8 15 0x81c75091191fe3aeb03fc75195c8449424ac74a5c45d74321288a3b370aa21d8a54c4c2861213398ae44f67eeb9289b426324c478a63250473d93355c66264844869a812428705397d12535024383990f19528b54dcc411c929da973dc4c9091b8184dd34878fc25f22bf191338ca942d63290a6c4dbac3466260d364e5338cc4e0a29c9b07d9083ec863e2ad4b99bac4d84757cf6344a73ac7d55c4c47e963ad563ad2147d3757c9e24aeb29b214bc26220c676cdc28e074f1037d863a5c7c9b8664dc5e8d612a81bad0f1fb59213ac759c4c61135f1358dcdcf64f11a3b6f610e1b2ac7b519135a8f990818c8d4ad0c255038fdadd697226758c6b5834525899d67b15b7598ebe4b4989cc57dd76b1d6630c54648233a592e0c55cc4ceb55cfe3b47)))))
(br 83
(k 8 11 0x7938a6c1c5514d8cb8ca449d1963da9e1967d898bd44452d6a54d1d362e4a912655996234219f53691818234794da4c5ca749d8f94153b8c8e985a444887d4daa63667276548414f633ad4fb498166fb8c936912a413627c5ce23dad6063ec9b2d49d212a90718e89d3dcbe1e731034250e112a55e874af43a4f7035c84326c8da160bb0521ce2b31e23c6661d29d81aad224cc276e952af445dd3035a8bd425527f)
(br 85
(br 75
(k 8 12 0x4241f612206c527f0b5c8cb42c3b8c54c59623b5345e06b908ed0d1781c27165f081a967d8488ba0b3f07d9fbe452e3a8bc0d733b02e9f4fe62890b14629db0f0fa3fc0e3a1db4b0fa1f4f30384a1cc88658967e878cb0fa48a141f47ef90fa3198ae9a5844e441f58a5a8fc76c3e07130d10f2b93b8671525f44c3cacc3fae4fa44c470771dc2c11c661bc767f05d6a86d4c8378ec470f23b954694298d122cc3e9665503ea14763d87b2a86f31c2d2aeb)
(br 81
(k 7 11 0x2244ec564c4f9819541a42f9dd2a1dd12c511353eae13b15ce4c8a87159fc2c224962068a8ee81226767f0819063ba05723ec689d30b4a8769f66d2141dcae5508523c2c4e90a7f44bac1ad1241444c0c852a865a54893c48585952910ca3389d6882184a691dc348d144cef0f19ca687)
(k 8 14 0x439071722e4392b19494255058c895133058aa4b8f10e318be8b88596a4b7f0de419aa275392a4f61db494948342879244a9214ae20b3320c6f13cfc10e9113a638c8572d5370f1da888791f684a26789f42e92a854d8772f56a2267d23ac54e891a2309246525da99c4d52284bd1034b0a185937150618889512b43858196225d25536851021f49b1e90b0793e8829b30ad41dd2a9d758951e485226749f415d0a44cfb511d2a5d0c44cc27c9418b91388c648c899a1f1362a7458a122729887d99ddc2ba450f89aa6066710e1724de4c5621c5aa6c862cc7922f3f43c8a9e25aae445e7a90c2666134a91f44883cad5732f172e9818bd45450e5e74c0c3a5121369292a144446921c74c0c8544a743e8876888750aa5d67f)))
(br 89
(br 75
(k 8 11 0x14b81cec1f311a5a1c3e503439231ab37069388fb251234666e41063a5c4677090c6056a19191d26a8cc2523438c521c50d199b84f4e337093388fb25bcc245048ca45f23b9dc6c3984753b9f8a18d9cd730b0c618e228288ec0c5c9492650a639a92d1db31255254689ec94466bea3cd4a48a18e87d88d0ea6292bf9c5252fe2d6924a90440eda2334b4f6924ad7c5ac14465a2bf84c9b69252e4a1f52b119d88ecec55e6a9dc6c4967682cb48aa4292d3c2d6922daa4c76721da5a9c48596d7c5a895214c69d9214cc7e16eb)
(br 81
(k 8 13 0x40d1943bec82bac036877d844bb505067431254388540c338ea35d7832361198e889278cefb439ec8e84fd0346572a5cc487a971d7d94b1a292a3222a8c9c47f8295f2bf4b262689db438ee0dd72f0710e26f1fc8ea4abd26a45539a19252658f97c45d75317a19d1b17b3f20a4c9ce3a17a3bd2c829326f75c2c4b4e2495721bdd61c446e6e23e7f464e2a50ba5eae60a232a57c8712e52524a5c9bc75bed378e92d06b25a94a5a32eb23ef90de3c90b278eb40cfe3ad4b9fc74824b446de27da9437a32eb085d74269cc9e4d5199f868c6cb93acff050b552be45288a9a5a21f61a5a2eb3f82075d3d8fe4725a255d66f9fc76be40c4c88d68bac92a6f09095999a284a96233b)
(br 90
(k 7 10 0x25cbc8ecec7da9e23b5348d361053e8f29b8d99c3c45cccd030f68188e761d24a8e916cec909d2bd2724f4a578c15367f0a5c8e628e84aa9678c6e7601fa6e470f3b88ecece91318ea4b2f819cc1f48d11b0f378ee04743ce26b0ba389bc9e136858c29c9e42f4e27d3393b1da2632f2563b0313b7d947879dce6eb)
(k 8 15 0x88a0b372761e418ed6c578c8c8297347e469793d10676fb10e48ce608fc24c6ed23a3fd4c1e6963f82798c9939c8d36041a58fe25f4939c75f70f0f64251d233231f2284833b42d360ed84c650e1849b42cae882d7de274cecfe4743f8ce1a35f91cec3ec998e91d9686557e768523a1371d3da4685923b987d3a676a139c6c4d84ca6c8733887399252bf1914f0ce9711476761f2b92969d9317dc765f031a23ec85af495344438fa612865e90f0310e3445e9862a819fc11e1602bd7e3a2562285d2cc618c34b450e232ed119a59f60a4f13b508573b81fe3b3b7d83098e1e73388a9d0d0b1258ea177903993c389fdf64387f23268d248f5f0713090f1dcfb11428610cd0f119818c24299c4ecfb43cee429cd32eb))))
(br 94
(k 7 10 0x44c2860a88bac446268c9362a4485365490dd6232872628ea1e75c84ce0ba438f2b92071d152eb3fa44629178c862ae4ce13276ae4fe4d4b975a7409fc763e245173b662718c876933130e21da889c626916291942c48b146295f8ccc572a3)
(k 8 14 0x10910f3ec4c0fa250fcda48e1e7588da1cfe07f3ea269093c1da713ea16794986d1fc1e5198bbad060ed368ff632263fc0d0f1daeb3d82398c8722e2bb178cbac4a8ed2071762862906326710e2092a134ba8e31324c7b62889e4616971da12fa8c7cba2852a3b58a14463264fa7f4897923a828bc9e431a1e6a7f2721fd214bc2c81847683353f84abae322429785c7c174871a2a0cd4fe57e333103194cfe44d2e8589945e06c54e893224912949d0234e9fc224a5276bf191da17d3b9f8671da4ca1e26c526a62a161fc9fb148baa69dc6496c2c8242442487415db8113ad12167920620c878ca16a5af8f90da4ecff3514b0bbcc7d46b9))))))
(br 83
(br 135
(br 151
(k 7 11 0x414d51e652cd53ce2a52caec0e22a50713d85cc54732af161d319234cb1727bb1828cab19234819f6d3135c59fd0f1d1820f3a4a06fb1e6cb11181966ab48881bec4896aab5c87b10d4e92a3edd22d4275d0c13b88cbed6681954b18cbd18a5bed6681cc54b271d240ed61f5962445b34d5713)
(k 8 15 0x1375f2b7792365b1534dbec44e329694b98c0c89a6278c144d8a5c0e3a84c443894a0e72124e1224e4e1dd960a950c2492a275b32cf612744d7b530bd9992e3998cb582c6bf6393a6612e2c55331a388d10e56e8eb1c788d26296ac6f6774dbcc26d2e3f87f599130849733534e9e10d3a6971d4d9212c458b161752e4e2069712e5b899bc15505489114744da64c12d9a64752726a8886d8ec0c934b95c4d85d6987b3fa1ea64c44da743c6224b4e98ea441dc599be4e49c74a3aa53183b9743047b4b4ee658e952e226f4da5c0f3318eb4c2f63a4c5d2439febe29440c971da6389c644251352cc247606274612228ec0cb6206792048e9dc81903a5a266f4ba6c1763a8984a9331d81b4e8eab))
(br 151
(br 92
(k 7 11 0x9da96a306f2cc98942f313f9dbed462cc9dcfe1620640d26b52464e55206488f321c81a7e9893f7d97c2ce963ec8aa173b9f9bd460be7b12781a1d76711664748ed247dcfd174984993d420fb2d922872ae06d327627ea185850b5481a655622e59a845ad537d957034389d8773f0bd44acc3edda8a89a8b2fb8ec0cf67f)
(k 8 13 0x2acbb1a654c0c699b4658ee1573f45d7632da63a48ecc606b50f620ae9b6ccc818fb2c6a5aed031032548d5db4c9e3ee4e0b35dd8d27156969537dc0cfe0d32065b5d96334d03518bb34e664f2072789a1c5bd330cb37cfda613f37aae0609337cfcb3152388be1bc58a4e7e599cc7d9961bd57031e643903206811e6b3559fe4e0fb98c0c5184696e0669a4c818fb588fb59a1c2c48724e819bda649d033faae3a9127e4b531698712227b13b3b476060b340eda41aee4e0659bc6d55966d30254ded31fd5660963031a68187140c9e2acf33fe7d224b40a6ab0719f9ed1246aec297318e9358bc0c29298b561a3e4f38c8f98ec9d6a32c7487f54e32f3149aebe43d8d31e27f55c442ec7f8884f0ac798f38a8b345e727f8c919354f92bb1193cec2849fba5766989fb4c733788727c4e66a5))
(br 63
(br 159
(k 7 12 0x9b23ae920a9d9bc7c89dc75d35f05ed3d3b5c89b4b412252c34959e9d327476be4752724e5590509774a0b7b5284b93ae928d72a132cdf0b2169d828c96b950a0629482a7a146f9afa6d7a2941d33b52b04859056a8a7a85034edd2b93189923a2069919c82e9132792064b5aa85974848bd4d8cd5717)
(k 8 14 0x40c26e63331037ca2290c9c4466617ab30bd32e435393bcc389aa27b912d473a08bb18c2faac5d956875293354c40d112f5d2ab17a81a1d3646cbd4b481d4e3a2ecab40d1184c5c3d87dced0e2ac59d0c4b90e27a74a4a88cb45287b5cc56af3b5d8e942d4322a84a2296c5da63a5052cc3a6764ed670b0748b93792c5ca1d4250c74a1c5184b55d0f315ec5e361553eef659bcc871961f695798b9254871f6858f34a9def625d3159cf43ecbdcec9117b12cee9b7982f4c63ddec48ace16e993d7c51a665ee363b4f981881a6cb5a771b050ae636255215d98c2a6362bf1b34d034d84757a81cdcd35da1e2e2e4273614754a264bd5cc6c748b32704f28d72294b92ce4e65a226f85845e6ebb037c56a733196a9967277993342c939d35f0f921e4e20a6f21e67531429988793acc438a169c5c74c0d574f))
(br 159
(br 55
(k 8 12 0x534bd29489c145e9315ad1b81c74588c111a91b48c13e446bb5055a81b52319235473b069c0ce62f37334e9e1cc8ea134f081cc47d5ac4d967d83ed628ecd439a0616a5b4bc66763ec988fa9724c464f1898979dcb49891d60b2c2731951af45189d28d7a44c9dba56a25ae958c0d371709b49d2224e631228992a7ca2e9b2d9052a68ec4c76c9c49d226308ea2f035a84ab2d220fa410ee5d02e8ed22952da6d2e4743a63b4b31628f1d2bef965c4da6ab2921cd42142970a346c51c666a1476196ae67628c910489473b50ba63a12d5c9f4e92846587196b4c1f2b9509d2a38983b9429730455874a8477bda443e52696ad43ed42a4c864f0b)
(k 8 13 0x1769b089c65821cc4ba6dd303106204a52c4e6a11a65d936cb04bc5d055291a44cea34ca3147493b8912948e94ab312eb95084da8d7a34c4849150996730812943aa45429731c2c48a3669876a5c7e46c97338af848a42493ee367309a96cfb3182dc747dc5d37030893a94a3ea5d820fa33a5cd36587caa434d024490b34ceab90da46a4546931a69d891122b98199612e3d87d5c9dccb11a5caf6161d43a696254b67710b3cb2caf8779da4e31aec8ea4e0f226522973191d45d37030776a87965b4d5642cd30d5306623e91751e428293c05b8d9cc8ea2f03608399ed6a95093bece61c52e69ac42c5220e269cc4fb5ca8d265f))
(br 55
(k 8 13 0x25b0b5bc6045c966d19d885ae4b510b28927538993c44c89c75568593b0794da3289aac1671d9da270b768ab2270b79a5c0975c94b3b598bd25a84d1d438bc6c2277125a951975350e2e44e16093488b52443f6f1229755b4c0555c9dca14b825e162aee69d8ef8f12669d4c39ded2242c1aa9da5b0b3b8b13a526971cd6b270908c1bd98cb3858244b327c2d2722e8599e362acb32168bc6c89aa63e474967490b6a11671185c9d2e0469364bd0d0b8bc6d335184c62e262f955b2ca9a2e24f5325b177ca4da60a196c8e9225aa6e769312e1564e49c4887d6099c1f56a32c2348a5d363e5a6ab0e232d1b468b532c4baada60b558947312264549a9f4a8d5662e94dc5e074f)
(k 6 12 0x558732ee4e698732f6f6630ae4392732da75312d0899f556cb698af90b28d2e255a6938dc5c34ca5ced0e34c2b24a9d33b52e866996c69a6d2649cd31f212e91408f93ca6d5703))))))
(br 85
(br 135
(k 8 17 0x296a18c69fa06348f76535492a5ab129693d048ca82506929684ad252d29663292a1acdd627e346868ccb5d21433d92319135a5a874181c7418a75cd43b96674cc69615b75cb43469331a1c4481a6e92a5a0eba1cb52182837a6c1f5254d952eb14f92c26222242cc59ded0e4d53f40e2614b1331c644450a65a821d61f6b72d445d2c528240cf67490343a124b4cb40cde3a4be9b8ed1c3b6920fa5ccd50511944966226b631626226931d498436832503dcd5278c9351624ac9e831d8180fb259abac29292bae6a9bc749298a495411624ad0dd681c9e23530cb4b53626c2d94b37c9d66153130a9a5a2727074d1e26bd8b69b3bbcc17293446a62229b318b924ea5d24931094dc456649d1324ea51da9b3b8254b74f0b184a6c4a9632727b131523f93659bcc49a92ed18a4dba45323)
(br 63
(k 8 14 0x26d3b1768197bc38df273ac9ba766598216cba1729b0da7d428f649cabc5c42ace7a871a68e896a073775ba48b85ccecee276b93ad12a305dc8d0e12d7ccf4e94d93922343217377595f1bc174df211668793dbc215d621e4e09a86a2493b2c214b236ae6ce1225c8be891acc61d25d3043ea12174e97588793a156605cc2d475710a96b4c3e9122262296bae2e174850b98bba41d88bae51d448d6a381d3c28d7240c5196428d73358e851d7d17848cb40c8195c32e3b0b0fa4483b28d7317a7857e622cae452973059d90b1e72193881d4d3b1053a47e1ad0a45d0540ce92e84c8b9219387d84bcd373f)
(br 55
(br 159
(k 8 13 0x49c5aa42c507e2c83db14b632c3f908748f6551d23db156b131464c99654c499970b17e9e0cba39e62d54b858fc658933e90b34cee59898774b4b54864e0b1bd8612c9b44aad4a39dae44a91934d461dd6aa514f49c2eba48ea7617e4f0d065974ea6b4a8cb154a1b4cfa49c6d226d30ba4298d12911963398202ebc4c12c9f43a47e8923a7b5a92516a348ea464b72d1f279844a54b6cb908c14646912acb2267c9098ec0d229b)
(br 167
(k 7 11 0x226858cb9da6cc50919d93b446166326e2e6161b4b53e676b31269692d32de24b496a4496c85f2d309526e2224c4ec3b4aa144892a4dc44c650c42d0b3b2774b59829a55138bbac2c495434c63e5668987ca92932f626dd711a9859962931e22832575c461727063939690fa4c62e1f63a9169844445a99f28e9f58a25425a5d889aaeb0e91f8fab50632e87d33a453703)
(k 8 13 0x11314712a2d537438e8136958ed9d599d93726a47677512222c66f2d89c0c474b496a9ba18254638c98a245371d0868c1a0c7525d788728e32ed0a3a0922f99d859244659031f931c8da44d606b589d2c4ec9dcb62a4ee321672d85889cc444da32d8893b4dc26c8931d4c26e8622a9544d8b0327626a6e4aace3a44c44e63532264289b81cde2eeb1729e92a5890e8987d2070d07d81ded224449898c12b1d62c0ca090a4cacdd61743bac479a556b27)))
(k 8 13 0x4490b2a4c53ec44939da7cb2c931433a6822961628c9309133b2da64244d8b72d0fa44a4d1175c5c26cf2112212791fb54c134848a24b94998c6aa8228693d04d5889257c8a349d138e874a26bf95c89a1ea62269294b8ed7c879d8a0c768e0c5518c54ad6475a62e923aa9c4e2f0318a7482c58a891d2953b84ac842ead46d40868a8c1b9a26d3c88122e84c84b54d834546748d14a9dc7952868a544aa046893279076a546d518ba8948835a4c57cf2cb05d3043a6266096e5a265261a713485971716a254da2d9dc24a8bd4cf91231d8992a74c0cfb3f))))
(br 89
(br 133
(k 8 14 0x13b49c9b126b910a79a4a2e47597325a3892bacb91d65cd7d261254f4ea789e7274740e2693a926eb2b8eb2e55f24e5c8997595c5e24a4c86358bac7f1f1724edd6318631d6829d293af83a4ea2d49b79c9c8fa6eeb2b9fc9da0a748799d2b50ef2193839d3c5196a9fced27126428e69d8932164e3b16a3f8791cd469b5c8a124c283278aa4a1d6421f6234f0b128672147418a8a4bb55d3a4284ff418e92d12db5cdc4a8be325249588d7c8e8955044aa832d1da16292d263b39a58256bf199e83e9d49990c7dd66f)
(br 121
(k 7 10 0x4fd090ae878a4abe87ae4df2706f8790e6b212bb2120c71f13f49cde5b5ccec9f925048c864a7d0de8fbb66224a90cfd0f8480665d3f95c8788510a233fa1c3a52d24244471b1c96f60b6b59d9be4e9b)
(k 8 16 0x28c2362a8ca4a1428ca067149492a12958e89982898afea49c52525622eb244aba36369234f23a8482eb46f91bc9ec942b282d8e3681bb53618c335d8d612a531749ea0a7111a50a8c6aa3a46a15d61f2bb10a26d4617315acc0c26ebe62c6e9e7f23a27aa5c9541212a30d6917c837a7284a6c5cc6dda2348ab54b12734109520927095299155044f31d2d3dafc74448589c495b3871254929745748d93a2539a5c45d71f0b92d90e3150929e3150f1d8d888d7c25a71496230f06f38a4a5ca231f7589e94f378feeb1224e5d77f1220de3f9c5d74906f7591f5650e9e9632510542838d7d225a88cc15d613cb6b99da4c1ad3b24f0fa594f1d35f03b424b911c3e360711d27c91a851ae3610a7d2923cc6d36149429847d5d9fc8d8794dc3d0f23)))
(br 93
(k 7 13 0x13b26c82a423ac9b199211c49f1f132758b918295529fc7b06d818c6918a55ec12a7b16ecf0318c29419a8e074f14b230c226c3ea554a1124dade3351c5cfe23288bad7b0fec798c1a3572798f31c8cb596b81850673672da8aa0b639da47178fa1c2966a3e48d898b518c574d88496a9b15c6305b388c64d86cbe4fd2722ea513b9fa2f093f93914782cfc1f632529373110eafc9e3ef3)
(br 105
(k 8 13 0x1f291a169f97d1f0425d696c5c87428b8c5d2642e7e314890a7cb5d614a69445034dc5c44875a7f2d4ac2cde1a503121c598325a9375c5c45dd70b137238fac41d669464de8f94f44d0312d29f4154d261276354cdeeb13f31926658b5cb4968766321c818fe93a792d1fcb88fe93058cb69e6f75c6c184fe3a4591dc54d8a28c917cb2c908f111dbde0e86a9c7cde9b8b8730e6519bc0ae3e9311f14a570a38f9be2e475324120a4f4a0c753227a8ed3c8ecfc8e9d71f8bde49ca3a4b68224f1d4c92d4762e92d7e1618c439364c509af8cb26e9e7f09b78c7e46b9)
(br 92
(k 8 14 0x22f4f49c8794113d0243caef311742d464141e9daa31464e9e6f21fc3bc4c42e5a112b5768b58ea8c3f94a1fd3a79afa4c4c5e62770b3cc7e1d63f09d9e6954864e7593d038f82c8fa1376327bcd2387857e7f0b48cfe7b08dc5d8a59c489637993d1740e3e46d5323646ece4f48cfe8714f13244e773f858932324fd36f32763ce7f0b2784d4c485b14859f4ee28c51a26f9136f309ca42a0b1498d7ea6eb26a85c6e2e6f)
(k 8 14 0x489d69323e7b1219394127e4f2271715de643c0ef5f45e269093c23b3f2f8ae23ea98b9ac43cee44a8d263cc9da7a61e275f0f30fc7587e79cf52a90a0b1f09541536489fc58de691c3cf61ac7709e3bcec25a90c4c4cc767f0b119137218487d43c4dcfe26f3276aea5a15dafd4d3b9c851d7e3623a28d13afd1d1f8189b1314da1279c853d1a240c9e314818be499f6da1cc3e98a8d48c4e7f1737ad449a4e2626f4d83ea4e26054e064d37c5c49a44875189b5491722e3e8955196a899178ebe44653143c0d4ac1)))))))))
(br 135
(br 75
(br 83
(br 139
(k 8 13 0x49956f519655a4458a6aa512226303528935c9352a4319628d1794792574c2dea216f52166f22c909430e6162064ddeae93faac1c5624a41c662a57487a96d4693b1852a12cbc597c3a54a848517a8284df0b34452a130558881c2c42d426f0a385a4d727308f3192615d151e6938582b65f7a94a63216295820b1ade0dd2934583a5ea936591d1097ac2c4451e6a85518a54445225cc84478d50b68f1ea3148972b155c9c7a99609af532de6434e91eb3f4c40368d2067551ac4b9131799e2819eac13785a99c2796af311b4a94ac131809ea990d50d623115bcc8e9ea7999c52881d4cfac10f3ada86859218eb2d569b11b24a9e82fa6c73a1b2de6153310158e70b2ad1eb111e32c65a3d0d27a55eac3)
(br 121
(k 8 15 0x1ea65b0c59949b4a9a9a91329b799888ca4b35089a4d166595731a5822e13254b4559364596330c9babacf31a189ed04ed24a14974c950989d3424a95a084aacca11d23d4911a93b7b186739ec5412558aaf1611367a597b1568acd6273193d7c32cab0e61ccf2934581ee4e3987b4d99c433b8294b93b9161dc8b2a8334daac58946931ea3d4939dc2cdea3b86e162f6f5182774d916632f85d0eaab18c2acce30c1e5670b26cc645bd422caa4d9dc2fa4e89a4c9e1ec8b0633d88ccb47d1c12755936f524ccb54c9e1ccc346c9b3181fdea49d26ab5990b44c0a5bd95557271722547b60a6cee6f14215608d36f532c93213532789323c50d4cc609b60b2c1f4e62c4be27a4d1657)
(k 8 13 0x28a6099646d4d18c3ca65ea81c74818e92c5eb1123aa7a2705092bc622132f14649398d261bc3e89b1f4de6709b379ee0614312a89b2e3a254e988bc44d69656e4e0c64dd2c3d9632b88bd6be3b46597d13103609aa658d5279031ed4337c9c8e8608b323e2327489113a54a6320a25b05749033b58224e8ec0c8e8faf588a6e8eab0c12262a46f2575f82b2c58c45e211f2532d1326b1b12a58c45eac3065a9f378e832c65c9e6ee92e41827d3a5963a5273d788478ef2d0c35991b1ecfa9308cc6ce6a176851a4b1d1da26ee951eb72781892cf52d08f2856274846ba6e26327a992ac2d9261628f27ae9127748c347d7cc62c45f0cbada2b2716647b0cea3a43fa3d564f1824784951128a3ca14a8b32654653c8ac9c8e91b2574db446c26eaf1504d3a8793ec967a494511d251a6447aae3a968d5eb0b)))
(br 89
(br 121
(br 147
(k 7 11 0xb90b6c31212f952484873faac0b68f17e92af8a1acf4912a468faf13781bc5fb1d241363e42bc50e9b0a3aa6486c66f023b1916874d8a18853fcf49ecb5578b1d2588c66188d2247a974de1b4439267d10e619ea8d45836d347d2a5574b0c3bc93725290cf6821258fada8d0fb5d242594b584cf6ee25b250de1597492b7b2b25dafcf62b0b)
(k 8 12 0x24c8c93685c7c24b63a186d8c86f08758a2c8524a908d12426fa1a3446a827d4dcc42c67a255311a23892b19b2a46246439c443d6cad8ab46ec7574989b21d420db31496230924a5c88c8fc52d1b47236496164646e23517772f94713f3491a3f11a5a8575f06fa093f123479286f5ad253652c9b1564d96246e04235419a9e50ef527a8c93d8485f10f379888924a9e97490aae8abb446cc69228a95465310b612590e2e6242d8bacd1c4293136cde5a57c9b28e5b2bf634c4a4c2e3e5941f64a894249b96222697318885ccf4aba96871493a90ab10a0d1e4a96a55eac3))
(br 133
(k 8 14 0x2934196bd481919292ad92b417ad0c486c2255299e84a94626eeb30eaeed40e32d5048deb3d126509277a9171da79272347a9171dae847572f124e8cbd682e9046b14e97888cbad1d818e928c93a575b1274d63a1529946d249394195a55eb112329e84745acf692e98293720a90a833d1d624c9984c65da27ab904aca4999ec251d78896a54254daa49d55f27a997ac6c30d1d76874d7d1d11a997a88ec7c9ac44304e9558c1222a0ba4a3af87d4cbd48e8ab2668274c0cf25dc57cea4c8752341d49a8e91ae916a75a54c65044dd7d1d264de4f4e910ab125556f514f8f8892374f429d68ebb51e28c914dc46a7b571d68ec0e5325)
(br 145
(k 7 12 0x7f26dd30513e0e95596c4969b1b15646d5961861a4b4d98a4f4942893ba4c115766d4361c6d268f8e923a74c9622f1262306b107f4ba195f26a96a1c9f212918d87905313f4346937250ce5593eb5748b52b64d25a2d63a3ec9443a558209f31a7ee921c92853514ab2f9e53222c9b0b13a4be4a8a90fa9b92aad1ef5)
(k 8 14 0x6b11d40e4e62bac426235707945d0c445ea2b71d788913a60b1b20a8490544463296a1a06828c73504d263035188898e868d7587acd543050d1948a16127a888a0b434d5d66307d1acbe75a4e364144949aa871184baea69f24a3d5053c6221d288b151909f27ad89bc44e981884bb4a4892bd493bc6b711ab89292588bd42a5224dd6d1e3d4c1354910de4c9e2e907a9d78358a4226dd3111d305a19113b48e90947622f11d305a991124a7591da1c0ca19d250c8ca868f92823e3b25264476967d88bd6beab26a8e836b448ea562212a8512ad57692d46d112beed82892d5c41636930b19592192c45e250c23e96546872546c113354c4b2cae9611f9292b4ba3c45eac3))))
(br 85
(br 77
(br 136
(k 7 11 0x74984528b14254f1ea314a9bc255eac3262909d2206e9af93162cb4619e2819252cef591a131d1253789579892a62e93387f1a47492a756588489a6130d0a48435a54a3ba4f69d1d25494f4a86592542964958183f10a7499c244de3fb2c164de3aa6a7b1d81cb2c47663230659a4f282cd48b9fcee7d)
(br 116
(k 7 10 0x3ad1d19696a0609e5d3ad1d3fc944ea168e879d1e4a3d465c0e2e6f075868953c63a1e6cb40d3ad10912423ba54529233d1224a8f38ccb4ba4b55f3d61a4152332d034ead42b8772a89513acb2c8cb25a45d970510b92a6303a7891b2cfe7d)
(k 8 14 0x91044cef2378d252d2f616ab18bbd442d5fa1a4649c34c8c9e57d772ee27c8cabac30b9f9130b7230b70b3b88ba473d246489029544dea12550e168ea551326294a3a85a2f0581b2c13e7e3450d1f4ee05d07b93b2c85b395f2a48526f2d9f93c9b91e2c48f7a87f2250b171ea53485b28534d22b65896abe8c974a3a9325869dec608f2165a6585895c677ac5c90a0a58819d8d23939ea77bd8928d43ea3c8b8ee67065a54f506b4a84f7ad34621f4fe5d1864e9dad7813d12612066a224fe852dbcc52817586852d442935ea1bd2144c30ced89a1512196134cb3fbcc65bc49a8d2f510e89c0cfac1)))
(br 98
(k 7 11 0x76a8c23de28518623de3494b44c48eae547032421f4b99e8b90fa0b7134858791918478fa48cf33d0f12fa8c535e28ec4dea52d1323ab92267d81b2c1747d5c92d3ac5cc2e06089a6a7b3115b4ae832d42d231022048958a631d7aba4224b16189922443a146d13244c747d7aa0711)
(br 63
(k 8 12 0xa33accb132424f530c619eb6705d1a46f1b8432f9ad967d0b22d5d2354519965913d8585d2f9d6e93b83d996a78dc2662e5f21cd655c1ddd23f13d9096d9186b8ea0642e0acb3eae40d68895749d96f10fa17d86f3908b91966a9e7314360a414069a69356a3ebd4a1badd21e42fae4eb21d468924e758f51127ab0ceda48148749ea852d49a9108590b0c2a4667d928afa4417486c36592b3a4a30663a4c65703ec95ea26305484e988c5cbe8f)
(br 84
(k 7 12 0x10314a3abd41134e9ed4ad12220bef51e63c67a791e279c4c252d14ca2305659f45a8269a42e9ed4a1ea65884b2e0a3d4cb8995c24b3d7a8f189934fa8f29a24ec19742c541a4d35e62321ed86cb10d93c0daa40cf512d79a067a90418689cb5e644e067ad7c7a92744de74912989bc64a4b4a594982d0ca4a327ad9e2295)
(br 49
(k 7 11 0xa5075a4ea7a168611981d0d0d6a84ddeb1d465d29529e6185d30cde0ee992f85f0c3788c1264e97ad0c56082a64d5a190b74bac4de862fb0c7e1bc8552c445e2c313182bac428852e8daf529a242329123292a54e90e978a0b4942905968929d2f1416222c45f44c2d5099e85acf62e91848a1449e828ca563b2512547616e929a30d278ec45ea8f)
(k 8 12 0x7d075ba4ee2874f17cd60bb051ac32e7ae93eae42427d5c94320a7d618e928c3cd0dd689206295d644452d0cb253d09358368832110a65a4490a33113e8eb74a543d4fa0be6b09a7924aed07d2fa6f2d5c87d25b434dc3ca532507d88bd43d4d507e3d5967d8eba51228661a147abcc1f43e9e5eb110be1e68652d213ec9475ada24a5328292c8e3ae94a8a51113a54ad10d581a227d12d3b4d63eae41da96c4de61d6a321d138183eba41a4757490e4d44dea891617987d9290b475d2286eb8882ba3ae91d71118a56323442d5ea21c9e891969516259c8532cf34a844ac479996952cd0c408f2344b93b86a9b479cb5133114a226c1355124ac341445d264f24392a1323ae427924679c4c8719644646951f895379f64e55))))))
(br 97
(br 88
(k 8 13 0x11a759189b8ba3af5069246c5388349da3b6565f448892127ad0c84b152a06976c7c245da2554975889254769c4c545a14434d245d2384891a3b2598bd51f1b08978826a3c8907b52818d1738a94754788f43485c7d2b411254d4e244937317ab04a4a62315e226cc51174792a8d475eb1106d214e22165b05b13ce242a2c2bea98d9eca191f8597d2a08d42c725f448226433105fa3c344968246e62f528627663110f2608f608d449c47bb4898d7e371f4d808e388fe828b0a2c968248a6c4b5364b48d8d9ed1ef3)
(br 84
(k 7 11 0x3c427bce261e30d82b2c26494bc67a3c4f389838a23318281330578b2c38932f3445a232d8a7d22e7a982a58f34450e1d4f53b413fc9c6c9ef3898715343450d38bcd1182a6c45d9688a0a2131f7691f23e4b61a4b51fc595c96a3f5f08d4b68686885c9d0544e3f49798f322ec1445ea95)
(k 8 12 0x2424ac14f520af11da82b5444dea9901ed4978a163641427b718584fc14fef16591f79a74349223d93d474911ec697884ec144abd59632c9f974438f6164ba850d23d9968fa75e69b1da1f5e23c43e93f5cbcc9e28a22ee626e3a49bc45349930646f51122e44111e5c9364fa689b9fbce2612179c7c930f148572868892567f1169b98b2e0a24248bccc114d8f9a4315198488b45c37b0439cfde6cb0e2609511361247418cff3d13682f54aad4305ea0e2505721e67f4dbd67a35438b2d1111593a12129aec7d113f884a32cb47ceaf30a0cf4753888f9647923a8bc65824ad6723e45e575123f1588bd52a3d48ca1a13a86d6498a6a949f48caa6aba6f2dca82788523c9531a2ed62325184bce26444a49295cbac8f89acf50d948d128668cde5a28632cea711fc2133d455713489da28fe9b98bce0aa5)))
(br 96
(k 7 11 0x4441f4a928cea4cc2c44ca90e2a549826e82a5116b53dc8c4f5d212a3ca94a3a085f2169b2d4b7a8cde14ae90bea349c5c7a85abd61626c44cfa4dad646f10a3b58accb43a4f72709b51c76170322621646c5d4a2c63a5372d2f24588b8bc9c22d1a3dc4d6af3)
(br 90
(k 8 14 0x1eb1d414263437aa063aca1a8c731477586f0650d0313182a4245b58505d222546f5415271712744de211ae944dea24e89bc474bd6e6116f10a24cbd42273f22de24fc8b7adccf7232561092e5e27a9ec939f846d379f9bc9314e9e172499373d8b9bb8f584d6c3a4953d8953a4df3f399211d44151740ce2a50e99f9bc828ea7b4d890925485d35b48e4f0b006c533d9276393a6ea5a46ad885c852525a92bd40de9b4aa4309135b286f3d91b139f87b08d1ede2237064966b4d1363443dbc44dc868a4a85f13c35a4c7bb9c8d1608d1cc9b7492af509b9092b0929a26d4391c9e2ef3)
(k 8 15 0x89bc4f540c992043c68285a4c7a8f589a7c2643898af53c63a53c0cc793e93b3582852c74f129e9ac152660d6b4141c4c529706476d6f508cd86b68d91b15a8614743314818a6158f5a1e0c663aed69f2424f838a95ea82a4e2e0f51dce2a52748490544e6a144b6bd58a0d6eb3fa7c9aa263f8f59383bbad367b918ac9d2254e98e892d0492ba67b1714151836db67a9922e9491db494a28d323d85197d3f0301bdac3e8e94ecfd32f113d74a427887313f4f4ca2e4f6130585919232d507dae89e9c6127b038c267b0b038cf4da3ea844a88ba16312ea6c9084a9f6129387b4da75e6b9)))))))
(br 83
(br 97
(k 8 12 0x8c8fe399e3111279894a45e2a3f8a52433122f153988ec4c44a2a989e5e2cb196434fb4ca4c13df60a2797a8fb1f67a9e62a1c50b0993e8ed449e5e2098a2596f32221d526f13ec3e87944962f5339111e2cb087788a51f647a1a958abd4fec1089bc505658990f68d7a83c9d48d498829e6cb27a1f50e0fac1425114abd4fe12acb0f69339885b2d1125aed1824cbec8a9194c58285a22f52daa492a32989e24949944d0b44498c148b84c565a3851131a3c871e243438b98ca939809f1e633fbcd969d)
(br 152
(br 121
(k 8 14 0x2accb1368ca22c1274279964d9fc27874af493a785e9e5968b11a23526305965ebc4235ea2748d4d846cb4506f665cf52222d4b1512f3e8a4a1d66a912745845cbcfe03ca2dea7b0a97a8ab2754b2f5e82a5ea116fb52e4f2f355660389746d45c9ca95894405691274a94cc49d234ba3a5e26ca9152b1398e9156d51ec46d66874bcfe0e2872c489a5e58dcc145629785f4647f558a53d92726d0e7721a182589c4da2ac319e2c13ea4c44cf626cae97b2c4da823a4a544cf61e42e9f6a544e5ebd458dc5965e9e849996892869a46492c9c93d343ecd6261634b0cb274a155963278488d137b5873a3d94b14dc841b69a28c3d8e27d52526464459c54224c1e4e21c65e1e6828b2757ab9)
(br 151
(k 8 14 0x489cc65a2ad31fc5263aa59521b4d5294499421433c9c57b1d398a58fe732a71610f0d0ae36a4cb98c15097b1793becc5865aacc12e62a34c7f08b52b2c43a6a5ca8e0a156658f660a96222a22354a48b2c4d47f43a8c9ab063b030c128e065e83f9d2b944e0a1727b24c304a35e9962f46b3507d5ea3443a06659fe3af10b1196b5939521267d1565f0b186a1c1ced65ad0e2a495a37632b665c9d2612b6091e7f55dbca6927658ab47944465d265a7c9e4f4658ab270b12f90d60aa46a22f1934c5ce6a8c88dc5ebe69a1c9a95115fa8a973543e2c54492cd57a30e7f559518bd8e3a22515296a4c74a58b33e87928ca95ed7622f5)
(br 139
(k 8 14 0x6044e94a24d731513628c8eac4c124f575092509b92a8c448e693ba447536c15ebec8e89294d52973411561569b20a7c26e4ab1748a6a3a9126c4b5628edbd8221c7dae49b51c0c13e824f84693ee923ac1818c124e2c8ab378751f536e95ebc45a833b7a3a0714dba53e49ca9588754f5152068ac742fac43a56a12b49a8ce913393a6b3da093d10e49a8ce98e9271d4319265f16a46a248da95636f1d23a5625122265844c65d29f2789b13d93a6b6f08db050e5196f4dc743a53d4364e43552b105f5499674a7c6af5)
(k 7 12 0x3a62a9994b7a89b09b7490e7f78c748a891a5963111191d3811434b1d2f53c5038e82f536e907145b2e0a3d426d96116a526cf703888a594b7d935235e250e071d0d326dd26ac1408b449974b7a8608f76b1374b81c452609e1224da9acb819e31d14a2753616a4ec0c33b4dd26ac1424f4b7a89124e319a6a51823d89d2450565a969b81c455747))))
(br 122
(br 136
(k 7 10 0x13526a99d3c5293374d243e9d3370e928ca95e869a94b33e895acc4ac7451af42cce92572fad9f4535d0506cf1d6081748d58a2515748ab304218dc5898d4255137b48b33068a304e91e6b3a482c66b17a6c6c459a61a7372835b5292711eb122ca9a68938ab9995b97a441cc5f3d91e8b0faa9598f12a4a794b939366717a21cab8e89ba6a2d8347)
(br 142
(k 8 13 0x13d9ac6c9ac949a9470fa59d6e7a27a9b25ea396327a6d846590b27f358da5f5916a255960952aa8e5b087388439c5028f6088151d4426e9a9e851947295a64d84698497ac64f4d048d1d66245825a4fa52ca3c9d4b3db08afa6c14a519834f9bc2cd3ac816f979573db0a444554a4ab042452a46ac692e914b245d29290325f4b608c125f4925f5128ea48b325f33a8d8474a6ca38a5978a34bedb4bad850d64a8c94adabaa5cbe7f1908f2ad024f54d28d96182a3cf445946b17485bd82811829fd1e4b41)
(br 139
(k 8 14 0x735ca8ca8a7ab524e26d27968a3d464a78895a0686893cf4bd11f2d436de811574965a86d1e822a497a824f28a5665a86d4e32c126e4dd3fa88a7a6f519685356a8d435e23cc74a6c5ccfc97b0632892321c48f11974a2c1f5d2658e932d6a488a6ba1e6659cc659e69122c8cb068e4b484cd636a51822ba290da46956a2133acd344dd45e24344961623d5643422e4e46dbcb979899c35368125e0bf3d79d768315)
(k 8 13 0x15d49d1b0e93e9355e852e832f4d6c64dc6432ce993a564f49bd2e5f15162136bd1f5821d2812f48d8a8e9264a09e46168e8f59c944792a518752acb0a54a3b19362c4cb28ec119649c2f8953ea05827518250aae832d14d4cd2f8a82ce92b10aa2ce8f51929515644da4e39d1c4dea2153a4dee4f4d9692f113a3a5e4bcfe5183eaa70ac112da384cd4b6344e5f5b456322a5354942848f459532726aa526a93ace124b423d172729628f2d93b0493927ae9272d28ba3acc488b3254a4a7a8b26697a8eba4bca3116ab24e86b04b940c5682f3))))
(br 132
(k 6 11 0x9312765a2244562f3196928cb86a6c88a1c3cd42b9142658a3284cb3dcfc3ce1a8c90b0cef3ab88d843986424f64ef350827eb679d1cd188acc46df62d47f050c6c65ca6d24f50da6a2de6a5)
(br 137
(k 7 10 0x14660ca4156cba3869ca65f1d0aba3860d7c8d49e5e1965ed7ca9a6e3af126a32c9ac6c6ad4d3e1a69ad1d560ab658b5ba606d322aa997c1426cc61ec4352c55cbcee25ecb2965364e17a2d4be7bc798c773984d93c775189b07d54886aa6d2c108d7487b3059611ae925f0d3b92523d7a50d3449d059e8a123e6a97c5516f3)
(br 147
(br 138
(k 7 10 0x4948b93d9795f42c4358274c5c92cbcaa2f502f118292855e7ae91494997b25858b923caba84bd8bbec12a8b529223a5721225cba424566951725484eba504a488b305d3430aed2e5ea0c645483f9e523252a8bd24c49a442f4a145ae502f3)
(k 8 13 0x32c435572f1262428ccf5e62ae0609e3ca4df61548595c79a07474d99c318de978a53d8ed43476dccaa15491409fc26e420e985892aaebe50e2e5f565979541fc894da04559111d293598e95c8a4c354b47788c11293054abd2924483b4f655cbd178c92f90a8403ccbcabd1e96674884765eb35c88b1828f1627b52a4df6444609d2a3c2c658e9ac90e4654a4952d60c5e075b22e29265c365e12597c7517c489b245020b992d2c5997252d6c6596343a387f0911d2a58e894b54e9ae8b940cbc4ad263a4c12957b1718243824e931d74897d2653477d8b11574712574c5c4351d0cb86ca5225254b2f81850c8511125c494916325a3a244593d496967dacc74895095319cc7f3d890c94a1a4ae944a6c88a94524a4a7b819094994ae5e74d))
(br 142
(k 8 13 0x1375d12650d2d15055ba4c1a3839a978b9788da6cada2a455354393749498b926e4a962a51563704cd25727316646573526ba4be968aa1d4222c39a8c1cdd2a51162cd1551a1c3a4a32ae9a8a885d2d1560a6d7afb0c239a2a32e7a52c5e88aa44bd32e9f378583992daea976125e85b1749a189eca52d4dc14868959e94321ca1a7a9b04154739d0dd21329d0f2a3b9ae57a216ab13a4a8255833d85a6d961162ad224dd0c224c12a887a3c9622f112fa49432c2a4cbd2986865a229528e3228cb329617e5e2cca645d4b4d91743954518f660a064b03)
(k 7 13 0x11792a5a3c66a8c9c449b4c1e75b528a1598ed3c5039fc2c45a323ed0369a1c3cd667483fa2d7a968a33a6061ec9f1298584ec154b691e64b54785d6c4f92f3d8772f52d40e173f3993534d0f8b08b28c90a85f624c90af5e63a6062f52578d8c4e8b52769a3cc353ed123cd4a9b04a52d59a2ae9828e97888ba8c92ba606504a125292a4de74f))))))))
(br 139
(br 97
(k 6 8 0x658a991cc49e91132e630909392855c9622f117219642cbd4a27b2518a9ea656a09a9e6633d03ca2d972f54bd41d68a91325479414c952fb)
(br 101
(k 7 10 0xadcf5311614c57242491cc5d7051d24546b5597a758893acbb94342cdf15215463a4791846291a4dc54528a530a2ab94583e94a3ccc475cbc1319ed3cbe75a8d52f50748915199c4d857135466f14f0d3a792f2fe0c368b5e8122e998a6c8a82269ea398bd556224a79d6812324c4ebb09369121662a744d56b0da2d7303)
(k 8 14 0x4dc57cb174a6c40d62264a340d7b1d02264abd7d93182bad0906750936358eb26c6b4a9434bcb517a96a8d724b42665ef5287112f813669ba60b2d1d21124d1127923d46f520a788254dea37ac4475854cbf2f10b43749aa3ad1e370429fcd39787aa25462a51e87118eb2544c5d26aae4888428fa677583d686a33589542485ae4a74f105758eb17a26c75aa49af5928c54aa3c414f1888f15e923116519335b22b437a97eae28c6721ca1a6c438877a9373725e22e862748b338892e5aa4c9465f8185f26c84b4c12cda449fc3d62a3d51234d0ea309b749aa978a926eb65c921206e94be3210a6ad6d239e854bd462e5f030a951deafb92baceeab)))
(br 67
(br 97
(k 5 8 0x1ea47c44d513211f2544462a331b42accb912f46c62936672f9d6a9)
(k 8 14 0x1f65f20a1f7479291d3d5051eb238d81ec864c51b22ceb9abd50308f3163afb97af4509da116e98288ea14a17d89b81ac48ea127a9110f530ba5361ea7b8d88d86147d1c57c8f8e9eb2f7d8185ea7dcbdd60f53d9d72f137233f82071d30962415033887da3d1b1ec9b4711b7ac8c073bbc75f675cbcf2414e94447d9d6479da11efb415d223309475058d8eb54c699ee23470d357e37231a681892984997a8286bae91a64798a99206ed7dcbd223ec81bac355030d9a634dd7830fb23a32699ec7d87f75896066fbc18d1264f72f54d46b31a28288928eed13613150646f569a3e4a17ac526c3c9228a87d22d0af53c451d2f698ff05092a15ea116c526de323749091f6a14b4699523fc0daa12a45bd410569bae5e4c4a7bd6475710540e628c87d4248b7ad1c4bc8ad4dea81cde22ab))
(br 155
(br 59
(k 6 10 0x911aa1ed524eaac89b2c55a26a30fb319cc1cd0926df6819117ab4c416960e71d7d8259fd9614688bd51355cbc598b12a4ab889970b)
(br 43
(k 7 10 0x891164da947d8fbb5cbc445ea84d4d0b09b5e9721ea8b116b944822cc6bd528b91162e4976344e5e14aa926e16cb045cbc8190a4465e6d9883c8feb90fe9b074d3c9b88bd62a1371d12251ae43b607130828584dc5622f544aac2a62a448ab294b52a4fe1528539842996f13d516c3)
(k 8 16 0x53d1314c88a6c4db1e81aac4db2c1ec63899365897a26eb669a24225f63d9363d58f07d88c0d563d4b944c7aa6d97311221ed721ad9f1a65ca12cf9ece64269e0f71b11d42523114dacc26d131114dd34f644d1d3d62a222f5425a61052f972a79371d136aba230959d4c17ae949511599ea454891058dacc59c248abd69e4548896a44612b3152cb4dc2c5c87dae566464819030ac7f59ae4f5bba272f06297315225ea6a8792ac134bab3428f565b0c3188944c58a6cf626d09222f5a991b445033ee5e17b1b8587b29428d722e56b07f5c92ec689cbd0b6585ebed0b223091122f4a148ae442de27da945ea069090b8d90388a6d661ea9932c7d9152a596455327f0d51f915444f165a2d8647)))
(br 59
(br 171
(k 8 12 0x1771038894b91a169b1fc3a61697bacbb8e94d891a6cfe09992c2c85a072f75ad43d94710a134370b75a8c918eb2645110575a26a31054ca75723d426deb0b4157acb081504c2264a4935521124a98d3a17cf526c81c4c2664a3c5d26aad48986375a74ce12c9b3f844b14f5153130e91561623d52eb51aac7aa2648d6b758f51d2ebae83b62675c1476c2485a462272355bd50a1ec91a22f52467a8a385a0aeb549133d606d3)
(br 163
(k 8 14 0x4bc1ed3267038cbd1a494fb212495370b479cc3a481c4536037a181bd0c8f31a6cfb25e3588f4dc2ce64bc4953220b0b18dd34375a4442ce610a415130b75a8c2a4434144d9d66728d7a2067899c9d1e244e06a35cb2c20541308634e89b2843cd05522267597a96984f1058a6cf626cbea922675a74ce225131d254bad46ab0cb81a1240ca97a87adac3a4faab1ea5eb2e26156e9055ba64a91dbc5e8bd48833aacb33ea1450aa5d61d2b506755a1482aa420ae95a8932c552429ec818e2748790f35d1d28592acd363a525166fb24a0de869b0e95a97a2f6d61d22157b23a1bace6d3)
(k 7 10 0x7f27ea5a864a5d250e230b0829eaeb559662df052c41ea9ba1acc52cf15aaadd220a711ead31ea75aae223d43d94a9b1a71317aeb65c8c152f5b1946415d62e4a3036912f53fd8d1307da8caa28cfe1a31354bad56216475f6732c6216b63ece2585355cbad672f)))
(br 163
(br 43
(k 7 12 0x758e64dad42253251882a6d1347af43ac764dac43d6462068b1367acc40c731819eaa511181874d3e0aeb5e8f140c7a96b819e28b5cb2c3d6264d88b758146d32a52222cfb1310a9b47862a466d11340d1651a241f47e1f4854dbae9e1434c4614890c1ad12a31ea3c8d53e88f5e83f152a334a2cbeab1565288f2656a19632cf33d44d520a965bc4658f289bd516c3)
(k 8 17 0x15d8f94d0c2997a89b49ad440c9b8e92f7a8891475d215d6bd08975844a442151220a84a152aeb1d936b11d64d89539809b1d4c4029b1cc2c4952691256c71308348fa18caa89186f288bad0a2141cdf63b53621533251ea26cf58f9321ea75e3c9312b7923d0b1b1e26890b7d8854cba42f4f1929053e8f54c8829f613114883d4e691073829e4d526439873159253a5368f5a81ed225f216730953c94b40d12eb51acc7587b215114d8eb0f674a6f1e2cc26d0aeb16703a7836c4c3ee4a9b478759e3111d64daf4315e254bd450d327489b889ab032faac26c2169e4c606eb1d2f55e85f054bc5033ec4c9b26291bd5563d49abc44147b45c0d72cb222858a97a9d67d8b52a54d3189344465bc4fb948a92153224a850ed3d51f572467ab2d56c3))
(k 8 15 0xf13d44d61292a36ed0eb84855acf434d5317ac443ad1355c143561a07d42942ab7584d92ab12f40fa42a6c7f74aac688bd75b2e0a19632c86a5a369b544a78cb5c8cb4dcd5e232d5915645485a19a6e913555ac5137ac8c7a9452b62935b91bd6ee10ad341503758929da5f23c47206d389cbc76a062ccfa2471f0e959a2b3d49456d1149566449f69e2065aacccb4d891a6a16323454a4932b392d3c5e83c636b5599569b7a8bd2c48511e4294610b3d4b503948a35e8894cacc4d89ba488f1f43d65f5b0f23dd24be25b114a88f2064aab75c2c0852d567214be4a9ea6289898b552532d11216128289ec2498c15d624a2ce368525f1113a415722165f54b2de21254ccbc98a2723445eac3))))))))
(br 139
(br 83
(br 159
(br 81
(k 8 12 0x4192212ce62f5361ccea4693c7a9031d5725e97c48a3c3e596464b18184c58215d1d4bc0c9dbec5ea325645ecc446c75d23052af94d824a957ca071d10374ac52242c74cec3e6765d89ccb6167da8420df20e73b7daf5721625f2441f69bb5847a622eebecba9dbc8d88cb2ea62c6175506d1fdd242d1b5090b7dae4a8a6a85884d7515b988cc352e0815e9cd0d7dcedea6f0f940d6a57cfb1bc8daaa8f1f612a71225825897dea2066d11ab1488afa04791d47caf57293)
(br 101
(k 8 13 0x90a4442cbb3e84a9b4972ece70915210b37cdce60be7324c4963a2734720626226626f0529e6728a8792446aab69844ebe9b1134492a225a6a55d89b2040fa4f2d9367511a2251d4d91d609766f0953391eab061c851327a4d2ef922644c3ca4ebe4dc4f4f2748c12449e738d9134dd7616cbb2164dad422636ba43e93cb6c324d2ef52327a9152a6319565f1cc9684fd5cb5ba8279f2ab99a6c39a6e26a85b0485ad4de4fbd434d6b27748f523aab49c859ce5e16ad31cc9b0aa96d375327cb086d47662136474dd82631a69386f25d4a1bd1949d2227d1d1328ed4d334daae2703)
(br 71
(k 7 11 0x82825f273faad22529272d03f9f6c15283eec2631bc93aad22a107f52af40b598d553995526b1341ba52e1d2162b549a16737d86f4957618d0b2a430ebe42cc39a8939393c0ba7397962350a530c73588c124e619fdd21ccc397a0e36f5)
(br 96
(k 8 15 0x2ec0c326e165b13b31aec26cc685c0c5da076b1f8f51217d8b0bef267309b248dabb136368b12ae9b48c0cce42c3d52661bec2ae4e85c0cbb978831ea731f212273588b13a6064d54263097afa6ac315f24efb2e67d8d4e64852e938d93c19c122b12be244c64993c9a8d5eb1b3981d31b3998c9325e244ceab8185b1ea81a6d431261f556670f94c5ea3a60624c9f1b4b97c7c9198187704718ce64ba8497a362ad6b039392d276fb17a17ae950e3af90b54c5d3034d88daaa9dbe493976fb1d20e32f98a3303528bb24e9aa4a0b69b217937499c74aaa4f498ac64e9a9354f53b85c6c19d061549ea770b39cbdea6f2160fa748ef2d2f452a85f214aa17d898cf457d358d8a541ba52f0e94192d4f48d906e9b0a6a631334190b20e362163ecba83979bdea7f)
(br 76
(k 7 13 0x2844b97a1ea4e9fcd325c4b9a63fab9032f6862346d17a9d25ccee90bd7d8abc4e0644ce97ac941ea49a449d5c89540cf55d93b274a95e8a113d82af484a4b031d23a506f5c1c6c30d7640cbd4e8c32ad2217a9d17abb448c310374ae4f58a90324455b4c81aed4b2f)
(k 8 16 0x7d96a7f2aed30b64d83bb4e0b2d13a414febd12209141ad4fe2163f09f1b4bbd44f86327e3697b2e16a6393a16a184b89525f16b52361ccabc5a44ae16c3f922733684f8ad98c7e544a8c9627571277d956859273fcbc4d89298e4e85c6d062ac9b1567f99c0c1432d89f3f8a5698fc294894189f39cbc294b9819297ac6d6a0df2f2071b0deb925ac3488f50b51eac3ada86b58fc5c9355ad431fc2c5753d1626193dea50c6d2e711ea5c83d5124a9ce4e21a9da16f58d831a16f5284289123ee4e7f07f4ed0b7ac6c4f88d1b56215d5703488a12f444d565cc0d3a3d4ab216235360eb035593c31a163d5034d903559bd2e670e9435255acce2ac7ca5c5593e1fb4eae2acbb978ab8ee1dda7051d2988e93bbe65a1154892eb92ad42d5))))))
(br 151
(br 147
(br 125
(k 7 14 0xf54ed43090d5cf5ada76a1d34398f25d8871bc7f1229320d811e5d26a85ce4a8cbd51ef900f2914e67b57b9a8646c5cc0cbd16af5748aba828dbd4c3479ab3111622c7f1f55656d3d4ed6a4c68a1bcf322c1bdea9da068311681942ab0e64585527a4d2209339ced86c127640c9d929a1e7d221eb312b69ec645649b0dab91d40e8a17af307f23cbaab24d6aa5)
(k 8 13 0x15b88a5b0d0a0cf62a7683065b0d78c2c5a844ad50646d3b1b465ccc30439858f32e4e291182a90de89a16b53990b5cd6d21679a0c2796a27a8ac3478c2d82ab3f8456163f0a95aa4c8716cad9e6830a2a830b14a3c9fd820f27f47aad16f52863c5394cc7aca52d1d2a5a69431225056b256080eeab659112a583550bbc192655a534198c0c2d9262832544c8aa825153996cf61608192a7b4114b199d92d282a6a8b318d8f30a137a948ca624451d47a1d761fcaea62d52163fb04899621ea793fa3d56f9))
(br 63
(k 7 11 0x156a140c5085dbe57a2627da8e06871115d8bd8da0623682af52d40e3a4cc998ab6a982f93ec20c5a9bdd3039da942ed562171b28d7a3ec529611bdd21cd46f95082eaac21e2a991f69aa8e06b908b3ed0e216c12a48b216a30e6223351f294c2c96838d8ab244b52643ec8b43a8e0646d3b115174961750eab99bd496a22152f51eb118d8f313b74c1460bd666c3)
(br 171
(k 8 13 0x55ddc872e655c4c5cd0e0cbb99f6877a89cc6572a307acf5f71b1f60fb43bd5525acab2e66b031867d8fb1876d54854946f51067dae45db0e6a44c7daec7a926a38c8ac99878a1c32cfb43bd47da32b95183ed0e5ccc47c9e71330d775f096bd5163c42fbd49c8838aae546115264a35cc96070b13e0869f06755be4fa20678cc45da7632d56f9438276066a946f91265f5c85c92c5dcec930d532d0e4997c5a812d96875da7d4ad3)
(k 8 14 0xb516aa940c46a6a26ea296b358189f99a2c4393540cbe1157aa3465c64dea31225a945b183caac418e6b59d9032863a3e50327cb119645aae264ed0328572d320a7c9f61571330c5610e61ce461cb6be131285f35fb1828d45a9a1c16af9529733b2727c9e313111789132e4b0962e9172a37cd8da614f53546a2bd42f63a7a9868d0897da0b351f222b3d5c9864f52951494a8deb0b1762ed4a5cb4e364347a9e71921b4d069ba60a799eaa54544eda614288b4e264749ec4c548a5285773b8cbe66611311d0e48a8cc194fb5844d0ea346cd44a56a53d1d16b1365b4c28d724943a64ac1455eb0b8193c508ee465724458624449ae5a6126b920a28dea3d587350f97ac2e364b53b1f2788c13ec4c4491934df2b9236c30ab45a36f5998c11822ae26910c19a89f548a351616f52621164ca7e8669ae60667))))
(br 79
(br 183
(k 8 12 0xfb3a49683a5f33b6aad48991d0a1354cb9cc4df2284cb84aac88882a43114793b243116a83d65a6d48596bb07aa2a992325da3e22276bb22c54d375dbd5973324a09d244ceab2629b8ab4de6a8b08a89188cc6ae9b74836b4c99cdc9b8debd13a48aad97030fb7ca2a294b126249ad48893d84a3b891637b69941263332ae869f747061ba4fe506e626cc365cdebe1d27f485250b574a7aa527b150ed3c61217ae981cc66b1b)
(k 8 14 0x8b46d031f6bb0f55d874bd6074d2061973d466660fa488bb5ccec3e9aa40dd29b30cce2ed0b1168334eae28450d398d84b5733b81ba4fef917640d06354e99b8b569881a2c40e76d3ab81c49b9a64ed1da197636e93fa942ee7648a4232c8f9989134c48c0c9b9a73333aae1ea8dbed0d1f6d520661ba4ff15135ab8931761324ece452aeeaecb6991526ef90be20d37adc2c3a5f20fe9b1f23f9bee7430f965926d38d8b110f3526c4d9bc488415ab4c236339ce1645cdca187d2447f33aac2aeae2acda50522cb1763f925414e98aa66074f08f5d888be45d9b4918d91b222d508b7cb2e663a48323255ccc9c9f27893184a26d30a58989ea2777226437c8b51b435662d382aeeae23655a851112a82911236f58aa643d4b51164daf4c38dba4ff5f))
(br 71
(br 183
(k 8 12 0x21c2268898d563ec5e8bd90aacfe0f5af92ecb024d6ab17a8a55ebece61f4a50fb5e92c2c5137a8b1508d548596632263f84aa4542ab45c9c378bd0decb3e87cdf479d8c2246faf906712a45184baf9068d4383f0999a83fa5d3146bd586bb1091472ba092ba38a6cc53d2f709548cb186b99fc235d230e7a488ff7b13132d86439275717a798b132cc61527349ad64e414aa9ea3d67a484b198c266b1b089e3d7622c60d5c60a363d430deac15d9179b4185dc448d8875dbd41cd0e61b2c2948b798a3186bb46dea8317646a4e6faf8631137a9428b32ee618cb198622321939fd5733)
(br 191
(k 8 13 0xfb43bd425a95b0dea1457ab0ec6bb0875e8f965a5a1f2a942c2c52954d153d15751ed2bbcd5ea1357aa22f314a4b96a63848bb444932864d5ea65a5c9a926fb61c6c3d4c658c84d5d0e20c1d2f53faad87331761e661a5cab08cbe50d968c150997594a832e12f329a8488ac2e82f512da7a721232d3c87143be67a091528fb609cc5087d98cab7aa2c459563d4a9488a6bd452be4b6975882dc6c7f12e3f87d245161fc078916a46d2e4588b2b72d464fb318c33f9447d91a1826330cff55749091962ad113fa464327)
(br 175
(k 8 14 0x21cf50fe84d647aa1216d2f131224e42a4b72b3ed0e09edde564b6268711292b0d775703196ce221cc3238f5548a3468c324c4d4a97a96c7abee8e235630a36995821d46f51630930eae19628dea5f0a15dcc67328a4a996c34b84b1ea748f55a98c74b0cff1b1e62ecab898bb6185da1d631771330eae1576330cff330cb4b88730d7630c953a42ad228b111182f53ed0ebb12265942095558de911f5ea970f53e98632d2232c61a827f22dd20daf93ed0e0c6ab186152f943aee2603c48ab06355bd4a132c5596c32cbd8983698d4a284cb48a2c4990e494d517af9898a2982f5589cc0bd7cc4ce254aec262f55598630d2a22c5a98cc3749fca213165a23090b1889265ebc4536263047f7487358bd44f4e97a8a55ebeeaa32c0f99ed5d45899f442576871257c90b658ab50a45db27)
(k 7 10 0x65a1c3f8c34b889a1cc3abaec4544597de64c455ae65f12b58a16977a85f4544b94dc4915aabd495855e173d90be68214d89bd45d956ad95959e56f99689588b1fd571111195a16f51d27aaf5e3271d246a1659cbb938abc2cadace2956758c9c8590b9ea0b9b4182c48d98c247ac2c8e93184d0c9e82c66355b88f9426b23ccf9a0c9ee60a337c2c2c64e631ea65b0d2f1b))))
(br 63
(br 175
(k 8 12 0x254a3266e942c79c3461c144c5f223af9608c31318dbe5057496c7d9563b451bed724245d831a94b974c9c11df26095687ab83a4a33792779be50596a84439311371b1e7277491d2e5468591b1d23a51b8ea1e0abd1d22664bba5f282879ba64e2ae131104dcf18db056d237674a813c8594eaec11061829b999760fb2ebe52af39e8798b6a0c2c07f6379a6c22b5b799573329f1b7484720c3a8fc42ce612a2a8e9bbb04974d9bc26cbba9a1d46f5)
(br 167
(k 7 12 0x3e4c1090a64d5305da2e43991655ba48eb05f21572779a84485761d3794a636484e993c4474a1649d1b7ca0abd0f3277579e8556173d116e99389d92e5ce6f0b20e362366f2368751bd4929374aa0a0da38ad43690b3e572630f95ca1c4c84e9225f33aadd208d9ba1d4703)
(k 8 15 0x3ed0913d7d9274cdd251bd4177275287cbd5363f0c13a50651874a0b1b34c82aec7ca8c96276e92ee4e146f940c28dea8193449e363ed4612cfb608f95da847caf4e646c8da94c111d9daa67ca361337caa6f57989c3c5823cd1b7aa5d366f1761f321415aa4142852e3554abb4c87723a3d5f21f2a50737cbd67a950fb93c85826317628e767a91b5ea128188da8c8e9aa9b23651aa679a2c4ed2728e364d9bee64643b0a12f6328b14679a6c4166b1b13b51c0c81a3679aee6e40cbb69a1c1ddaa0ef41355321e46ac14818f930666e93385dbd44ad339e911286432779aac7c8fbab9053e65a485053a490a0a748fc29855cccbb339de224f4608f354ccc9ac6deac3)))
(br 55
(br 175
(k 8 14 0x99a6c4d89b9b91b1eacb1318684b1cdf29b99a8c88884839cc5f2b565b4c32d1b518a30e3190a343879a96268d5d855c4484b2da61f2a62349ea26a9d14da12d89bcccb5a87344c60a6d461364aeb2a31094b5e713b192b28c89aa6cb22363698cb095958f965a8c232f9519e626d6b3cd96bb9984e9830b05b609311623948a6cd318282aec3984ab053622a60d3c85a6c4e0c1b5a1c86a38d93c4b4f5b188ecb5638992b24c48976cb14789ac7116985b28c912d47a8cbc5ac65197c32c51d372abd6162e5a6731318899651dea9b8da5c60a56998bd21713182951360bb13255569707ca63452d626bb798950b54bba44a9aa24c9760ac63727)
(k 8 13 0x2f4f532c7ccec658bd3e511a8a6c8892125e13350f328d3526c9e4bd8c28d26112ed0da8ebe47c97697098dd46d7c8f984dbd96d32127ca0a3e6e64b87ca5a9316f7c93d828f95db2da62849d28c7a9376589c7c99c2d5961cd421463513dea9785c6c5a8cb3989b5185191b3513265b4c3e32c4da8c8d90b5184d5d2f56589c32e6a10ecb69e4c9e1469b0c13e860a8a5b28d3632ce906d74ac48eb05237718248e4cce1ea3d52a890e2224954d9f48d19745196749b444d0b26d965889b42d829118223a9b3b44a9d30b65ad4398b1488929642d5a3313a536a34bc0c559135da062c4c12ed452e6b3ad63610b79a36b99cc6ab4cbe4b4d313d1825ad665a3e50912703a0c6c81aaf2612d489735344c2c6577f2222ee07430e92c5261834527c6d2f27))
(k 8 13 0x4da5685bcc9316c972b63e442de6f56085aaf6be2d833bd4f3355561262dd7ce625616a60a2dea6319616ac132deaab16242cf974a4d2f2705b459463d451a4c499865b27851a4c9ebd4304994996ee615f548e985bd66e49c0f1ea6323a32cda930f549a8d2f1b1561d2f910b76848ba4897caad9611d82882ad49155b2c76a8d26d3051ae52e04f8dcdc65b4c3696a4c89160a5cc62a65b1473734d0e11abda168dba4a334d26226608917499c859a644c3a8f289ba53643b2d5703)))))))
(br 101
(br 129
(br 85
(k 6 12 0x8726c4c4f24ed148990e6d282911414893c1b9222a4917c9332462a4243c93a48c4cda671122f9022057225f414890ea313513a3eddd5351cbe438919f85c8913e97c67a78899b4a0a44d62448697)
(br 92
(k 7 12 0x44c82cc6f222d153ac8213691274584d631c4e7e286a322e5e1165184d48be413b1945baebe4726636889cd462ab64151331d153345933505314e83386f4f2a7130da8ca1d4644c89cfc31a16f945456d8a496323348cdc40931414e938814b054dd4c368eb8298d16282614c53a830be828368cd6b9a84b4bee944d8a01bafe0cb0a128fd4e32105a797e1697)
(k 8 13 0x13a969f24bc4c4c5d6465315290e1d6812845293175a8c358f53e91598a1eb23ac3ad3a4e63b1908726e3f3182834ca9cde62a50deeb9780e250d14989b5a62629fd166e27ed32629fcdc3625a9bd3c3eb4c6783047af833931bb9199f9b66e4c4c52fb194bd4e26bb29e069e2ea65f10569d3c6e0dad343899c14e94d8e913526cde15296dad073106f20ea23a53654c95d628c98cbc34ca1a5f5398c163a1844c42fd84529bce2aca8c7589aa627151ba450537a284de6271519514c55221d232f7a869a2c22d366f04880f6f10a4893c4dcfcde28c4f1233735875d4d164726e26c8b1ac9e116d3ab95caf84f9b8a125f3169a1e26bd)))
(br 122
(k 8 13 0x9e98a859525ea4426d7a1ad2f041d7e5e48e26bd54bac46952184a94557a45572222bd212b925e48aa6360a9315359ea276f0a561953378c341cbe668b04aa441582b359b5725487110248ae4a98d88d2a48cae5d69706d38862a44424e950cda2458a714b9510da918a838a4420c860c588cbcdf155e8812444891498c251518b33558889224c5372533538af4428d24549748b1552a327a7ca3226ea52ae979492d0fb090a6b16fb1304cdd77d89a7a61a886d1434baeaa314a36cf44ce7a61a08348f2448298df7538a8c116a93ccf6624dc43d7c37d3c3ae8a99c4e22bb)
(br 124
(br 93
(k 7 11 0x2a428c9546c64548768de8d8c9a451891a2448e428162818a42afa048ea2632b927a5c81ba266212f46cec9fa67138ca942558a2549986dda232629c48911a8f112631acc21ac469727145a1c75a660dc9fccc9d8869fc85a610a3cbb4158f261062dbe4256e668b9185d44d051e4de9b)
(k 8 13 0x22c8ca5c758891f48324a912321b6a221c51112eb98922856988d1d2a52454613921626d31130de44da6eb0ddac4d89298444b4c8d7589cbae272322634dd69345af41851975862a17155191b18733092b1636998913ad33ae984266a1628bd3b537154593f0419b4506f72128e7e4849090d098db144863e3146a9b463190713a67e8dc2d2eb906d42884a152224444a1d460874a87d22522d3122314ce5d50b3f4baac1233d0eb50e7a5e9c63225f5120a3acd617a713c838922a7bae5f3d05d9ec94fa0d6eb44cab5092f07da2a671328d8aa9))
(k 8 12 0x44cbd1134652eb909d8ca6223e8c8d73d5484d6beaac4c4bcf448d5250cc44f63a4ec657644d3d27a710a59ea6c4853a4d425d5d2ee25399ec65722629aa3226323ce886eb0eb3e86b2550e9712a2726d23211ebeeb11b62a3285a5e7a3aca6aec4650baba5e26b9115368be1319c9b51551848cfc4ab4d2eab76c245e9760fa972ee124ccbd12ebb8994510238a8c44ccd720db1b07146d4a5ca8dd23a49aae49a85ca6c5eaa6722f5d33d1365c9765484d88569af4a917a1f55225c884ce2abd2ec2f4faa91fcc44b93a54821ebe3f0d6478ed475435d5d9313b49d5cc65d705))))
(br 97
(k 8 16 0x159b5ea3d56a52956e9354274437c8f93d5214486d2aeb1d7c368aba433d1b63e26e5a7711e8525efb6a88abd532434496468f1194e8c590be455e8af588aec415aa88842d16b92d5d22230516a17c834bba45620a891aa4d5d2b9339111d213d55ced118c8b998c148f88d2b690a73192a676fb978a516a631095a8fb5d9114952f16b392ec8e4b5112af5331c642731f418835289298d570b1093ed763ed095aa351eeb0f144dea176f9119829317ca15aa0834e9fc10ec542a2c8a9f275aa44bd0a1068b47a94979194aa2691a6ebb88ccc4193d4c54a4c576414a916a8f1f2e94990d14586a7b0510a24249c9444cc536f9968f94245aa4c97a0a439763a49752a167609e4b6af293e4848e9b0a04294b5748b52a65ef110e9791e74cc5ea4d4828e99aa9482aa6231b)
(br 85
(br 136
(k 7 12 0x41420d5bae84dd764a8c84bd0a51a0c74c642549b748a997c96061124ed74535073182bac68a1a629522548f2a4c55883aeab039a92f3e4f11f33948419cfa4dc0c2c535438fa25c8898a9a3154697c0e531313a7c94d276264151398c24ad8858aa1244d7611f4517b1575889d3497a6a7d12a89a3c2565e89a64989f2314da0ba3fd350d44a8e66f5)
(br 116
(k 8 13 0xf92445eae42147f3165af509697ab951cfc2f33b1f32d8e90b0894fe7696c1427f6f5e676f989b4c5e6765e88125c5097a12e449c93b4092f771425e9254293b9c93d8a87d24a8596d75f217b5d2149e9428f2765097b391431509b34ebb2d8288544c42c55eaeb12e8a9d62f47d18b2d7a8d30fac5898ae89d40c947ad0c16248c952d7c92e5fdd66713a5ea8ef226498974175ea5cd0c1fc8b629a6314d39485d85cbc1fc917c92e26dd66718aa3209251eb43048bd4a7baeba3d4eb40cbc1fcc596a8ebf03)
(k 8 13 0x9da144ac0cbd1124a9a48197a5f20a8590b3ba5a4c50525b138197ab90a9629a21a52d40d1231572870d151676818f940e262545534c7ca0713488f93ec774b44c4c58ec0cbd5c91925a8f1122e60682cc42a676fb758eb0c52a4434d1124c5e242e068a974465313488f4388f48a15ea3ac851d6a117244cb9aac0c3c5125062af54ccbc818f940e26255223ec89c0d2d207431f244e06772f5723e45c9f3312062a676fb75885224957a87c87ca2aa97a8a99fa8c3e6262a5eabb10b7ca5a205317abad1e3ec5c881a89e20ac0c7d91d24606851e2226068abd533252429ea628493d1f5f2152eb7d884bacf9ae8f9a1a5a2548cc144abe44c5124a9533b4b50a26c912a475bec23c4292b5776a5a12a853ebe54208acde5e89ae489c942860a89c6606d5)))
(br 93
(br 71
(k 7 11 0x1ea893ac75a263ca5ef90eb848737cdad831d67a9318fd4c27a97db525c38f53ac75e1c92a2667cd83e64b6b07ac967e4b3b9bc24a9b04bce24bb5bae3e262589d6564b144c95eafb0e29288644911848b12551116b257a87ccf51111a95495d61eb2528e9cc4416af92264a234a9889e62723)
(br 81
(k 7 11 0xeb0ca2a8654094321c0d70336a04e216a971034c9b41e26b236714ba94feb906d5c82152e1b49610a971d9c44dc867743b141eb152966e0777594b1f7d86286b47cfeb90778f919234d6690ee0e2771fca6a54ba546889e298348ac5354c388d23692cfe3b84e9139694a43c0c98a368991588bd66e114268712e91336ae4264ce3b84ccecd6eb132874b835bac8708d92bd47a9d6484ca8ac7df689)
(k 8 13 0x424f529ebfd0cd326f350954144aa0b693fa663d6af790fea905d2127aa54fe99aaf5f22697931139abc660a04abae3298c14989d72f067bf9319783692f3babc4e064bd2117a2f6aaa6c4df22af137ac4490a268281bd02b914a890a6957c897bac414cf3f455f625422663050a544d124abe62219c8c92e4c497aba5f053b421c4ba057247d2a14c6f44be459ed697becee11933bac4ac144abe475bed0a09575cbc7c913131114a87d55e27191f6464b182a2626e585f67f97ae606d50a111375c46123b4548a144632eb8284849ccbdd71f7d83ae4a9512a5cc145c9d72f0d364cce13b92a5eae97c4e06254351e32506d33933abc45ea99)))
(k 8 13 0x11143c244d93251c4c294da15ca5225223edd60da8b3ae22415030894891f75bedaa10a45a949b0fb22c95529b41171344896c74476f2734a85d4da4497a3608550cbc957c89582badd21a4848d23ed4a851dc7d922c510d528ed2632d75a2546b10fb415d640e2640c7720cc513d8292d7c9053e4ee14a5d81a6c8222644e0b2d40c4c65a819c6be086244be772327cc0daa2727727295295461d73b40d32b524a57e623ac1d68998c14818eb97c4e2212142e4aeb206928eb97c4d3224546bd))))))
(k 0 0 0x0)))))))))))

end OMA.W315Red114

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro r h108 hp hmid h100 h102 h114 h3 h15
  exact OMA.W315Red114.closed_to 113 (by decide) [100, 114] [102, 108] (by decide)
    OMA.W315Red114.r_bits OMA.W315Red114.b_bits OMA.W315Red114.closed r hp hmid
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact h100
      · exact h114)
    (fun q hq => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact h102
      · exact h108) h3 h15
