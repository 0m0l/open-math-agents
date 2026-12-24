import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1

-- Step Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Green14.W_3_15.R1.H2.R1.H4.R1.H2.R1.H2.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ r : Fin 217 → Bool, r 108 = false → r (Fin.ofNat 217 114) = true →     (∀ i : Fin 217, 108 < i.val → i.val < 114 → r i = false) →     r (Fin.ofNat 217 103) = false →     r (Fin.ofNat 217 101) = false →     r (Fin.ofNat 217 107) = true →     r (Fin.ofNat 217 97) = false →     r (Fin.ofNat 217 115) = true →     (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →       ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →     (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →       ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →     ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,       r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false

/- Extend the prefix with a blue endpoint. A decision bit in the tree
   covers both colors. Each leaf checks forced AP colors, with three
   further splits justified inside reject3. The tree specific to this
   branch was built using the clause weights of Ahmed, Kullmann and Snevily.
   The bit-parallel checker is Michael Siebert's, with the first-red
   endpoint argument from the merged sibling below. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/668a52cf96302171ede59079b0527ef11a8adaaf/proofs/Green14.W_3_15.R1.H2.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.lean#L17-L1400 (via LTS Wiki)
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
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 ≤ x.val ∧ x.val < p) ∨ x.val = 217 ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = false) (hrp : r (Fin.ofNat 217 p) = true)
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
      by_cases h108 : x = 108
      · subst h108; exact hr108
      · exact hmid ⟨x, by omega⟩ (by dsimp only; omega) hhi
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 218 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 218 s :=
  reject3_sound (by decide) hk

def startR : Nat := 0xc0800000000000000000000000000
def startB : Nat := 0x200000000000000000000000003f0a2000000000000000000000000

lemma red_start : ∀ x : Fin 218, Bit startR x.val → x.val = 114 ∨ x.val ∈ ([107, 115] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma blue_start : ∀ x : Fin 218, Bit startB x.val → (108 ≤ x.val ∧ x.val < 114) ∨ x.val = 217 ∨ x.val ∈ ([103, 101, 97] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

set_option maxHeartbeats 0 in
theorem group0 : ClosedState 218 (0x1000c0800200010000000000000000000, 0x200000000000000000000000003f0a2000000000000000000000000) :=
(br 145
(br 151
(k 7 11 0x225190f64698a5b9558c93c7592e57963a986b0c2839998ca69128392113b252a7558c89c848d583909236861f437a0d6e2425ac364e16a8716a97628d5274486a692af4aa8d52e6caed1473d8c9049b88986c44599335950621ab30ff999468310683e247e21c2d50e5f1fe86acc8493d7f9e286a0caa1f4b2a0d02a9)
(br 144
(k 7 11 0x2325b8bf3f10d41c419124dd36e641d0d40bfc7aa328683f205fe7f089348b73e8be18a833edfe271196a9553d67217a4b91926d03554b6860d5aaccc3e5ff2d83de49685ed5410e9f0d6a88bcf42967aed9c8d525a9ebfe0e29ebd27f3d1724e9aa9717a9ea0686274518ba62994629e4628b769aa26b13f848c52bd3ba7a5e9a41)
(br 81
(k 7 10 0x2a2a92dc8887d17613431aa84c644f5025353d9b943466524ddaa2228926e1a7f16e319293544fe734d1f94327f193d87d276821499fd0c32aa43693b19278a1a346a95143a6c43aa6971f0c610f4bbc95941c83cf420c6a9051283a349286d1fdaa9ba88a6d4d674fd6e25a2ce7b0713641d3552ff)
(br 158
(k 5 6 0x34c69cfc9f8ff8387d1fe835bccca189b7fa7e26d3f3fad4a6a0e2547d3f87fc1d6aa9)
(br 88
(k 7 11 0x2164db551127242c9da6daa4a50d88841166f50da9b9299c9f84467eb3dccaa2d6ba3acb54bd0c4cd064dadc2d63e1ab335782ce735527299c94b3cb5ff070c6ac93613faca34bd7a89686b9cbfc7fd660e7f)
(k 7 11 0x3051120e1673320bfc436233f2728ba160b54dc7c4d9064a1e31f3fe0e12e41182f51677fc1c37a6cf34b29e7a87fcb60e282a8c949fc348685abfe0f2d2c87ac941fdfe86cb50a5045a9525d848a0bd49b252c115ed50b3bfe5b07a5925107998fe4451b5d0da212ff2ed343fd36a7c36b295))))))
(br 151
(br 117
(k 7 10 0x2dc2f5fa5ba0b2107d53c389668988c9c10288d0d63081b1881a1e3cc608d4ea25671f09d5984f18c5bc2440cce422ae2228c126b7b3cccb392c1c348408d673ac88fd8c39944fa2b23eca5821397ea055228c4ddda54dfa8110983a3e4f0fa7698d724a4a91da4984137ae56719)
(br 125
(k 7 12 0x25c7fb04ca5cd2744bbc32adc938a1c84a30cac10a6a5b08fd13aa1c9c54cfe7a0637e91b592872744c5ca9893cf54a49d121179cbf424d53ab8c5a5c869a1deb6d4c5b4c590a4f739fc345a94652e9a11aa32d67e0e3274fc7e8a190d3513092b24297354e722f512608b9172895b4ab8af99d3df319)
(br 131
(k 7 12 0x57accab399063f166458839d85f2bd26550832ac938b838bf4a9315168110617cae28c8355dec5589f97c58abd27430c22d4be15eb59cc9e13d16b71520ce831f9414e4aac643fc7f210e655c46e618b39174578cc62d44d617443bb4d52f50263)
(k 7 11 0x47c3fe22c123ea529a45ca52e5f20617f9ab1f598f9a794c47df209ca6bbca2a2c5ec5d82651594e45c974779529d18254a1e2f3d1823e4acb05398b8d530496be63f1927a274bd182fd0fd43cf43bc6fac9264e54b4d8b856dfad53e43bd262e54b4d8f92d23eef7fa2289))))
(br 143
(br 130
(k 4 6 0x4854335452adc96c1c2d62216a5ccb60ed3)
(br 144
(k 6 9 0x354f90f9be9a71714375ca46a82fd2c8b2de524a4b7a1c2c205d65287cce47cc95fe5bcec4b897b7a9624ca57584ba4ca5bfcb7699092947fdcc17465225feef0fd3bd4a5b9ae674d)
(br 165
(k 7 12 0x266a51073ca047f94a538794b8fc34ca63ac33aced6a18d525d626f0eb2666741ce621a5b65b0b5042822adacde5299d0759a1ca186aa82a5599d616a79699ec29a4920ea69b4d3a292d17c44ac4a6924389a66d998a6a82b375917255fa931de1e48125a891f9265389dbf50e04dc3525a0dac27cedd6a3)
(k 6 8 0x28b0b10d88bac282f5226d65048ba836ba196f33139889254654394a821ab170817ec444ed047c8493e4b72ed3666a3))))
(br 147
(br 130
(k 5 10 0xeb0a9bace65c883328832e6aec116624df6d514155ea7110b57785ecfcf97d8418f63fcfdd743)
(k 7 15 0xc156d3f0b569860ad652bf47f276b58190945e66410f98bd144a5826a94f26cb5304d5a59e44ee1a5062e2ce162cc929de5f1aaafa595d2cceb183171662cdab092069f9d70daca548b97d4edaa0db3f3043fbe4778deb39290d5bac44a5fa598d39f818cff0b4a5d64ec92c5df3210b54d85b5414a5d6730a67a85f44aac5660627f5975c356311))
(br 139
(br 153
(k 7 11 0xb188be45e95e3787aa7b591bddec12727a8a34e63220c41db4bd0fc5350c3e67e77a8e7aa50d54642c4a739b587f4fca686f60bbe864fc1737d29493a6bbd4628c55ac6228914d4f6d610355506164843590359318a328222632871729e959909fe7e1ac49a241546b589414a9cd5f07)
(k 7 11 0x14703206c116240c60962a5e4cce4fd0b52cf6296ef07c9fb533fc0d463044494560a7e493e6872906f6094641da6514c1272af20e272f9369392d4f67f81850cd3a2abcefa58b12d43e5daa31a63b4b1a2abc26cf5588ed9e9fe7f252864494a1dea524d8250c7f838a999c9fa96a315e3f8609cc93a590524a819fd0df64fc35be43dbf4a59050fe81a1c1da721))
(br 144
(k 7 12 0x3acc1075adc5eb06c3050b794ccc494a5305f69da66ff29a759362dcb1d5d0653da616a5d29455cbeed2aeff59860bbcff15935577598ff6083fd82efa6d5c2054ab7998ef2b21ccce3b5664155952ddc1be9eeb0820fe9bafa9f4da1c2c53dfe7590ba18af13a18d7aff1fe2946b20d366707)
(br 146
(k 7 13 0x4a6333313d035b069e7ac4666ff0a2926b34fcf99e8d55185bcfe1229f414fcb394f26eb33b868b121a206675988c0c4ed433d8a7a55d621cb11aa7f87fccd4bbd90352c7924e9e50ce695608255825896aef09ecb67626f5799bfd670b1662b27f2be0644435a7b4d53c1aa471cd2a1c562af27a0c5bd9acbbd742054fbdd56b2ff9983b4f22fd9d4b206314f29d9ff4d44451962a5d067f07)
(br 140
(k 6 8 0x9d8899fc0c9d90742e7b2d1827595d19c7b2ae60a7f3d13f3f94177a8e07370fd33aae13b23cfd4f83839d04aba0f3b0d5239e441df2879e9091079f9fcef3f54733)
(k 7 11 0xa33adfa7f8af0b3aea12ef15e77cec5bcfe061635f05bcfd3644c0e222227b16a7eacc53eae7eb0417eb25bbac1bd827f8c15bcec60a224e43d69ab3222eb07a4588ba6a5ac1ab84ab056f330e2565112dcb0e4d82565112ddd628b6716311182b7a6d0e1729)))))))))

set_option maxHeartbeats 0 in
theorem group1 : ClosedState 218 (0x1000000c0800200010000000000000000000, 0x200000000000000000000010003f0a2000000000000000000000000) :=
(br 145
(br 151
(k 7 10 0x4ccf127b0d1e250642354f199c1c8d93d182d5434b2494275212fa0c31ae50a0eb28d04812822e6a2872824cdd671151aaa1b2137bec35525998b2c74a378854a74ad47c56a3e43758b28b92b4877587b51d44a4c85db09)
(br 144
(k 5 9 0x514b9608ed8dbed0d1da3b68709086b5413d065cd0cdf4f107166d52f8d53886d1ad72af)
(br 81
(k 6 9 0x669aa152832e50a11d174d8ed0e347848d551cf92226a95243125a3c249f3f0409e2d5849f29e8d54448b8f531d059b1f)
(br 102
(k 7 13 0x1b4a88d52750b81bac354f18196f33027986a64a62e496074508725c23b1a832ca121844bab4a11aa5ca14284b219cda9b424fe444a124a3c497286bab69112871a590832962240d42850ff092fcfc224e64d876bc43fab4891e2a12f8609e27d2b49b9e2a1928508de6d5c9031fc6a9f67c9b44de070b3223f8db470e649ccce2af06d3ac4193e863e50d2daf188845e6669bc60f1f)
(k 6 10 0x94c6c2b4c52fc442246d4ccdf4f1027c853e06d52e5e22cd8215af11078f9273303b17d42789826d23e7f3c8f13042d745a7c950746d0f3d)))))
(br 81
(br 143
(k 6 10 0x41c8ebf4538369fa815cbe440a5e45d9b110f6a1853e2efd9d8fd4bed65048b90da0cec279ed4a498cd2054388bac4b84f608c177882a04a516e52a2247276a19ee7f1b)
(br 119
(k 5 9 0x4be7e60beca8a7a948c1594fd9990906099d6e318f7599bc0c52884bb5414a5119f9831b)
(br 63
(k 7 10 0x45c8714257112508815ca147d854a4a38d1e0e222cd818938b96483941253373ed338b85ca1c75cdc669c6075f0e2908f61c5120e64451317999332a699c5c4493786c0c28526fba889bc145cbe67a2a49b948a11478dc25db3f)
(k 7 10 0x13b2e63d4b284c6c585dafb0872c8b784c0c2e4f53b63619a5513b949f46a90259426067b2864cc81294b25aca1a0f334a421bb6c23b613172a6285da4e90e99881485f654c9f98e3645c9fa86fb46c7da363da2f610fd4fe36595f60c12aa062e41c7b22252c5ec25912e28e509f49d4096e3ad1b76c249f2f))))
(br 144
(br 118
(k 6 10 0x388ca62bf427eacc5df685c9484b541f3338b8c549dd6285f72f0f9314d53c91742c85dcd474159a3ec7c9059fc5c9f4312f51d2e4267f1b)
(br 82
(k 7 11 0x4141d76d8bbf4a1c1c95a0e5063747089828eb46e0e1ab4f45dfb1f2865049c91296cbdf61572d838c12e420572870f9378f98f93dfb331824e97a2859a2e65b0b117505fa7d8b97ccf43bd0714f4f3ed730d)
(br 124
(k 5 7 0x145314a194551cb74eaf44bd2629c835bb34428973692f4ea8e0da42bf50233526b9)
(k 7 10 0xcd1f6599d621e0eb920e41e7a1d43abed9a0eaf526e1cca18d9f5fac1071436127891f46c7596733304848391666199899a06762062eb97eb5445d1f2368bda5fa4fc8d87d40b05f646c09e2fa0d02fb83af4335d62872f7d84349daca0495a4c60ade16212b3216306a618e862e6fa8125693182b78f866b042cd075c983414268f05))))
(br 151
(br 117
(k 7 12 0x205f6714b8ad438e75312e224f615e7b0cd38a5cc62ace74307d1aaad1cd0f332c65c8713c8710e26d6685f43a4c4e92e58d0e2a49b98cbe266b1c5cde14a7110e8f90747cc76326e38d0c9e831fa1732982838bb49d2e60e17307127090d543bf63eb3)
(br 153
(k 7 10 0x84cfc568835cbe50727e314a5106b97ca0e9d212295118fa0eb314e228f9107074e8a51b4e2599e48b90745c8a41d4120e8bbc53a4fc5cbe417d170738b342a492c44495e210572ed839070b983985f6173071518ebec14a891cd73177c8102415cc1c5288fd4572f92363786a972678fb05fa87)
(k 6 10 0x4ac1073f86c6c4e90e57bec544a1a5b6924f0541da62d2ed8d88550c50a4df66d08b608f9306a63e51b699663e5070a0c6e6ec11a6b3828b19398fcacfb0732bb5360c6d0efd)))
(br 130
(br 96
(k 6 9 0x3aa9c75cdc9c8e71b14e3ae6e13d53c750227ea76a88329e36891fa3f4e60e6bd2368a2043bd663ad4e419bcaa6511f295fa252a398d9ab9)
(k 7 10 0x1fceb3e4758ca19aad7c93d424a3ce5722b4a28fe758cd2b4c6b930d041fe7e09d85cdc85a06ad759f215a7f15a26f3976bac3f9d7415ca0413f9b97d5a2ad373ac75ade722a2eb0eb9b8855cacdfa20cb983845c7c44a6f3f8da8493a8e76a3e41c89169514db1f0f2ed4a4fa2acd2076a0cf640cfe23681cdc9ba56a2a9cdb3f41c7687d94bad9b11))
(br 102
(br 117
(k 6 9 0x444b70ed2df1a591063dd844990d88a6640e527697c5553918d0a4d89fc3446adc284e6ed2c9fc81a2e40e6e18c4de17031f6858d5819843556b4d92717a79bc7c94a35526436231f)
(br 131
(k 6 11 0x42d1b0a39fe5b030e251d39a49734307693c7f418af23a929fe073b014271308719f9fc38abe8e10e41cfd1f9d8b98b84fd4f9288fdad06f12ae2333)
(k 7 11 0x206f110d81c4428455c46168fa5c528a51f681a8422606f1248a0bec44c0cfe45d0d09b7888950c0cda1292d7458da66f525236a9e1fc289b61b0388cfc22ef199a364cc3ad151b05ccce8294bbe1628e6f036c2e3ab914ad546df629e6f1de578a7cdcdf330fa5c86f449b606c105cb042ab17788e2ada189995af12ae22f9)))
(br 158
(k 7 11 0x41df31f0fa1f4a1599bca0907508d57891f609243e48faf5427889ca847d609b44d9395093f3e43b5e24720e8497d5a284f1304fa7f1722e5f24fc4fd727cd450241c3f9fa99be6824a4f92e483b55e22bc998579bca581cdcb3609ac47c8facc3ed02609038ecfed63b4f613f2193b7cc0cfbab9034eca7a7e2e53b5063f3383878c7c7dcfe3687)
(k 6 10 0x13725c85b04eb0b999c1c3ae66226075f0671135181881cecabcced34f20611e92444949da9d98b1b538855c89988330a0416666248a7a8c4441de288bb49e2aed5444fb2670725276c6cbf3f))))))))

set_option maxHeartbeats 0 in
theorem group2 : ClosedState 218 (0x100000c0800200010000000000000000000, 0x200000000000000000010010003f0a2000000000000000000000000) :=
(br 134
(br 145
(k 6 10 0xa29eab1075d450b81b343c6ae5bc84254895889b25d9a25e42af47c5aa3e788f51ea7b938a0cdc8d19b7526f5919a4deb2f1a8cfc20e56aa5e32f)
(br 129
(k 6 8 0x1292a44a8fa0be895a90762d6449ea23e951a28894a56b0506d41d2a25489209252af27a2ac4a286da887125a4a8e2755294f0e241438946a33f75a0ecd)
(br 141
(k 6 8 0x3355a972b2628f5588ef256f55aa243bcc52c5129f9cc9f8cd3b5364e53f7a84fdeab144a0c54e3e7e8b13b5dea3)
(k 7 12 0x14d25c29c7b4fc4bce25452b07b19cc369fa334fa44ada3f47ab34b119a58db4e254e4a49c93851a8cfd2a931523fcb1486a247dfa93acc5a8a73d59a21c44ac4a09625ac869a3344dd9a835289347d2b8388725ab14852759c2ca89254b616495298b87b0cd1c9bca9a7e7f938b1484b6879505eacd8f8af1cc1526383acc146b6334e2928794aa4e56eb))))
(br 122
(br 102
(k 7 11 0x47c4a6723064f0b23e5592745e52eb1e27fa524dcc529f299ca4e1ccab5b4afc96432b08d57a9e58d3f14fa39398fd1453e16a1ca4e62b7430959c53f69a874706d27e7f69c7de323256484c18f82dc97278bf439fc6c304afcfd063991f2166986162bfd0e216a19cd5e1443691a28bfc6989310663a1bc4788cc34d4348cda28d83373f95746ca1c5c8b37883bfd272362ae0ec511b3c67e9bd0cbf33)
(br 144
(k 5 8 0x7f9e22acf1a1a468d92712ab51fe8db16671d099bfc99c6d822cd6afd)
(br 88
(k 6 10 0x3c4b5025d5f23a2875a47292464a4f195d367e166732ae4e12a8b924978d894956eb12ab4ab21d65210649eda49a4a241ad0eb399a34308f23fc48d2e44bc4fe1fc3c48d3f98413cfe759e6b2ad)
(k 7 11 0x46c7eccc999fa54ca44cdfe137498d93f48cab182732467891d39986ca2d5121e475a46a9051a689b7ead65246c7fa370b12b42e9a0af0b5691b7eca4458be164b2a54c22347d2d47eab6524498b33438890895aca54759))))
(br 146
(br 86
(k 6 9 0x4cc9190b439b4849fe3fcba919fc84a0e4dd2b0be21d67337fd6448c2fcce0e4ac36ccdfe17c6d1ec3dbfc1764681818ab75b349587c9fe439b47face662add631484bc6472f)
(br 98
(k 6 9 0x10b40c819217c9034b890a5c669f33340ca74f1de819f219b031427cccdff2b26c999034085a96e3190e49ccdfe34c4bd3f2fccd5707)
(br 90
(k 5 9 0x8e9b44b642256839ce5eb3059a07612c65648cb33ad3624681ac60e95083cbe3aa1)
(k 7 11 0x5ba06a8bfd290fa5312f485424a4fb2b23a4688e91b514a8fb07059a34e625e6d16641c9b36a35fe09b59a3476ada42ca3a6c97c1e8a2acffac9b5423040aa872b273469572b02a9b51a9b08d7888d7f957074aac475885bfc973ac6092e7594e9e1e294c0c1b60616ec199bfe5606b206470310281bad3634d0348c1a8eb509452b2613b52a3ecce0ecd))))
(br 98
(k 7 13 0xf940c48e434f07f669f33f2424a53929242c6dfb2f03988244cccb54aa5e21c39a3af90c199903183338ea5a7f669512375312a9316e335427c91b44cce42ff0924b92b6087d909f21f2a9ccc524a6be666cd0cda0a67217fc7c0e649306564484b8378e72b60bf65e12e44c6c49a36ff1434b9830b90bbc4cec248c97b6890db4e617d560b54a858d2b2149cac96945ad88711a38a5b2bb6ccdff07)
(br 86
(k 7 11 0x41c4fd1b3f9d72b20e26c85a1c3fcfeb195d64839391e2a0d1d29958309fc8d9a6818fc149588dcacde1bc8921d62236f114527ade8da063f2f082cdcfe1ff593343feb2b53acb6896bfeb23c4ff6689fa4f4d3b529829fe565ecf120499a523fe8b2f28a46cd340c163f6125e4bc99cad621faef9491b0fe7e8b199bfc95c1c94a36ef2b90b0b199bfc7fa5f0725e58bbd5749)
(br 80
(k 7 10 0x20b1f06a60bbc828eb42c8599a7b34e0f4512f7e8de4ce3e47d05589072a32b66bfc3bc4a9272b58aac7fa6650c304e6fd2564d912ff8f90b77c6c7e95928dda3f47fa3446cac9ccf195a0f471e275a46226371f6090b23e3c51b95db485d6425483a566d3fbb446cff8f923838893e4eb24e8da735995a356355)
(k 6 10 0x10b0b24d96239ca493a0a97c6cab2422a4cd2c93658bfcb69fa2430b46c5065644ccdfe0a959982ff3e4469525abf44ad1a5ac14e71f2da3d8a28c1336bb337f92142d5707)))))))

set_option maxHeartbeats 0 in
theorem group3 : ClosedState 218 (0x10000000c0800200010000000000000000000, 0x200000000000000000011010003f0a2000000000000000000000000) :=
(br 131
(br 92
(br 63
(k 6 12 0x4f41a62f6d31dd9e1634e37472373f149282636989707e97d2aa149cac4fcff2963656541408a6a8419ad68f3306d3d897415265b4a0cf50257c1b4f64f23f2b17b5098e8e42d3facd0c4adff23)
(br 145
(k 4 7 0x1a662cbc17eae4b9a625d8aff1a6af)
(br 161
(k 6 8 0xb1a88a58fa5c318f61026316a7b4b93c282eb2827dd4449cce5e2569fa4e3e5f2929e8891ec69a044651ce212a7d17682af)
(k 7 11 0xb34b92b82c7c4990606327994b543895a4c30acd2eff0ba4cd020e32b18d26af24a9ea5a2972d2c72f759f64f63624a939591b2b2811274799bf406795bfc9f97d260ce9316a8799b144cd06174812167b578a520499cbc8da1618e66ff438279ec4b63f0b27f1b0fa92cad2e3fc9986795abd26d3))))
(br 98
(k 5 9 0x3fcfb0935052a92cac4996e4ad0d330999c4957fc8c0fb411e4fe9287f1e52a3fd1b49542c1)
(br 146
(k 6 8 0x86ac68f2b09e8da8c95a16b313a559e21574795a1627eff8db4c42daa3d5f23565e1d43aacc58a548499aa1a685ba74c12c6b333)
(br 74
(k 7 9 0x9fdfcac943a0a3e3e51d1628e9fb41a3bd48e91d668756a8a79aa46e82756088d9742e9eb2d58d244752f6688ea256a7884ad23a8a6c49906b728b0b58c348583f9d63628281212a0c6ec6354fd42c2d682b7998849fca51ab410a58d94140db68628699ac6f923a2ead484ac5a616234cb17cbfc86abe473d)
(k 7 10 0x69936f51827d1092467accd12305091827d20a47e365592329a7eccdfea1a497c4994a58d337fa4642c6697b9114a3a8fb4914a4fd6e46ca0ccdfe91cf54250d1b48d1f0ff7e9a7337a8f113646d235b88fd3e16b186a0c2c47fa46cdbf8589ce9228741246a4d1c3fe83337a891ad448cead53c45b94148ea285ac61a71)))))
(br 134
(br 145
(k 4 6 0x424f11da7f885bfeaed546c315db2f)
(k 7 12 0xb942c4f5731b11b5c8204ba4bcb2b949cac8592b4989596afd3bc3549549c2ed21df1b78a9424f57a796254d4b3b5277d851d1c76cbc7ec7c3b546ef8d8d51cc1f7052ac13a712ca5d729395d342dcb947d2624e76cbdf60a55b9db6d1da60d46ef8dcfc35444ce56228c8594c4a5fa890f624d2f2b5cbac4ee4e49c7fbf65624ca59ec7f9df571723fcef92ac616b3))
(br 122
(k 5 7 0x1333f431666c1246928bd7ec24305fb170bd475fa2533f48e1212b8ead477ac48eb05ff1b)
(br 146
(k 7 11 0x13d26c7b1a6971de62b041cd82fd1d6609fa5f51f0a10d650af4c5a2bb5f3170bda88ef32a9e27f1b147337f89d13ab11337faf5f3091de5c8a1cf457e7aa794d2b03dbfd734d4b8a1c25d63f4ef11b508e64983a98b4d99bfd823bc7e9df5951ced1330be26f1747abbfd670b)
(br 119
(br 158
(k 6 10 0x7ec5c60c2c2e5fb0905a962ff9f94a42cfd6098a424811099fa3a16b09a6bfca5448c129418d4e25da64754151bfd731b)
(br 98
(k 5 6 0x22f4d2362d69a891fe56616970735b9337fa2e2dacd12b5bcb616c1)
(k 7 14 0x42c7d10542e56cd3f42c4c17f9565851f42e374910a3f85ad24a6d0e3a266ff42e5a25d9a2174347c8da16236631ed0b216938f8c17dd543ed2e4bd6660d84ca12f4bc250ba792d10596cdc4ce9b1f11d84a163ed0b82d0c3fe662c34d8f91b4250542e876d23a5351d5a8ff1598dc2e5a42cfb82d251229431bfc49d1f27f29a194169c149992da1c2c334fb829057ea4e56b9)))
(br 125
(k 7 11 0xfe85b04fd1fb1b16a46d09588b9c2d1b608412c54308185b04fd27e7fc6e7a951daa295607522616c17fa361031716eff27e7fc6e7aa12664ae5e21e2e42d1b11d7fa36a116e1f43fe36739587d1cccaa760b143f6122dac525efd8d8628894acff4322e60c9c4ad1ba4bf6522472f1433892f7ec2423b2f3f50317a88970fea512320c9594eae12e6f0e649abc7fa1b0616b9)
(br 143
(br 92
(k 7 10 0x4248d8b4c6e7a968b69a71b2370ba6bfcb690b34ec245d0b14d4fe131b449430fa536aa3347db6d065705133aa8932664f10282c5c82acc53533b68f9aadcd1220547216ffa7884a668bd3451be67a12e7b143b4ad54f4ce56fd)
(k 6 10 0x2130b34e36ff3f47c8d546dfe534f9305fa3fcb12367f89b6ac2692950fa11b58bfd7a2130510ba6bfd9a236c17e844bf44ae0a73089a6bfe920bd2de9aff236fd08184be67aa111b7f9f2c5))
(k 6 10 0x1db3f8dc145055e4a4d515e55e9eb97e9db0b25e31476cbcb748e9618ab799859e82c10c560adc3056f33858ed828c118a731477e829ce6c162cce36ff))))))))

set_option maxHeartbeats 0 in
theorem group4 : ClosedState 218 (0xc0800200010000000000000000000, 0x200000000000000000111010003f0a2000000000000000000000000) :=
(br 132
(br 145
(br 146
(k 7 9 0x2e4710eaa113628729a28b93abc44d9a634ca32d48228cb53a859a7442d0ead1435992e8d08756942bda2899c1c5ea0e5155a5f23e9fa5cfeb1146758eba392f19c93564d58385ebac4fd47a2acd3621c78ad42050eeb28ea29fd5b51)
(br 122
(k 6 8 0x107237290e283a3615a71a1d149b8acac68aa11629c8a6a8b4394bc41fc839493729666c7e7223eb7252ada1899abc59c7e0f41)
(br 134
(k 5 7 0x9b2b4a08a35889fd46d6d546c2a68e5b851d2d47a8c1c19d465a91f5ba4f2f)
(k 7 11 0x54497d3cad216a791256c7c28c7fa194569c1c449aa3fd452dd424ccd52dd431f2cd1aa7fa8a94d2d5a2754f2244a99a1fd62ad7d858ce438d04505fe5668aa183d546a8f9285362843fd431d4492f354508ff254a18ea247f9aa9b0b16a9f228a491fdfead8f94523a5ee8a7109505f3c8feada2ac46a83fac49d568568fad35cd0434d728d84bcc77b7fa860f49))))
(br 146
(br 88
(k 6 8 0x10328e2e4ba7f28cb50936aab20bf3397c1c3f87f69a06274bd1277a89c5ba865f99be47f93f50e0640cff8594610eff24c7a8f54697a569be66b3)
(br 80
(k 6 11 0x7c81fd9b1da898420c7f07a79214650f625a68d32cc9990b3f9863a2b4bd7ccf41fca38e851c756a75)
(k 7 13 0x1aaaa9943552a2555a8d0b53a85b926a31273be672f4e869ae4d5097afad6523352f24c2d52a5199a2d4cd3795549d1c75adc4bd6a1fc8d66bfea27110b4ea7a3ae52aa8f93ac85a54f23aca332894a556a2b46512ab5b887f20e87156955546511d5c95ab5a8a045c8fe0cd4f4fe4f56b3f50e0628c5a9d6365345cbe45a97250cd3a2ace66f1)))
(br 158
(br 141
(k 6 11 0x3aa84f11df3f1a615a3ada458d14fe0cd5cbbd462b4b3942b95a85aa85fa970d37f8bed1d433f88b944ff0a98bcfe665063f0719a5a8bd29c5f5086f1deff588b52842e4b577bc437ac4ea89)
(k 7 11 0x11f23e47e8a47d6a999335b91d21a285178ec0c224b38e8f98bccd47390ef81a2e8f9273ec27c7d5a47d6f430f98f88ba172949e821f282c7d42fd0b38f85cc9c3c63a890fd1e256aa5f23e47fad66f0ce9359c7e660a113a8999c744e9fa5ac9df72f04f1fc950d343a7e578feb9998b9127430bd7ca2e2869a24d6ba0cce3e286d31425cc0e3b07))
(br 134
(k 7 11 0x4bc234d53f4ef5188997ca4b186544c9c8ba6e54d4d3f46a94f7ec5e522049cac4141a8ce6d63d85f4a5274b8fbac5193907b9cbbc2a6ef519aa5bcfe522d64f0327e2b489978d55341eddf418f87f51497a8ddb1b)
(br 122
(k 6 8 0x1070fd83d049cc6c9c8733c49da0c7c2dcfda0c9c3c4b728e7228eacab4b7a19fa06f51d62890de974fe3729)
(br 164
(k 7 10 0x5443fd12a11f73712a2a2fb1fe758ff7da54e23aca8bed432f1122c5337789f866a2dff3383c6c3f9427c88ed6cbd4488eae497a82ad77c9c399aa1d693c76a241e822356223a891622896aa0c1d721bc8d9265b9cc83ae48d94d99bfd42266cd52c99cbc4bcb16aa0b450974cceb589334ed055b1f)
(br 170
(k 6 10 0x224e22833f2bd43070a12266641e731b20a1d6ad4ce822245ecf956ac4b2a9b4b1463e666cd9cc7c8599a8285acfcb3a0c9c4b9f250d0b46e3e4cdde42d272168d9d71f0fe51bbd7329)
(br 92
(br 182
(k 6 10 0x85c751b11ba0844a54a38ed0c15a99d064e8ebec588872c4389632f4e94d42c2977d328815a9e339448b525e58ce482d155b1f049bae3e8d8fd22ea1b4e5e5051b1261fd3976c5e6707)
(k 7 10 0x266a34bc44c6c5968228e524bc44d6cb38ed0c8d81fe834d9383fd0cf90e21c4ef1fd0220acd1f4c6898ebec5a90a4a8951f5391de85c751225e711f43e4b399a171d20a97a74ca0b597d35452164a5a70556c7c5191d66933334fe22e8ecbda707))
(k 5 6 0x1292cc409a67b253430b52534d93a36fb29a09375cbe8a16b295160b1f)))))))))
(br 120
(br 134
(k 7 9 0x76db60ea924a11f4aa4c8f89557ace0f510cd3893f0a3a0c7eda50414697a09738ecf5df1b09fa771d778b73be8e03fd067f074746692b8ec96a303051682accbca0a376d549410feb116249ab49fc7ca0cf56e4fc1247f57a3f0723e24cad16621a6e7e1c4b9a7c96a323)
(br 146
(br 131
(k 7 9 0x19aa3ccd030b3d5dfe8fc8c256ff12f99bb456942334e323a8a342bd668da064f43fbb447d5b5191a6c3b54d9996791a06b711a20c7166838ccd51568871fd5d0da3f9cd72234952461fe8e1fe66b97c83a96256d143d9fe82d3)
(k 7 10 0x15b433b447d3fa1c8c76b4c668b39e866cce561fc50adc66b4c9b91825b6791982b727a51a66ef0fe4b8ad27b6936b4e36ff0d33be762b44e45d778cd69bfe522b4a7d462e1949b0ef14ec24da8c53871299234db3434cef2dec2378b34dcf63b03))
(br 131
(k 7 10 0xa08b3ac9651f2b31b0f935646892668d92f8f9230873f97e7aad099bfd171fe2a483a7c8eb24f51716256c8e82f51230cd38d0cfe48d1f0870dccf332b29e9b43890eb08879e9fda6b9050e82952e425c7f5cb4e3e1a6b92c64fe860feb969cf63705)
(k 7 12 0x25aad12f8eae4569731f044bbe7a3bdea47d2b9691f4ac9984db551b95826ee669c6c47c6f44ccddf3d16e4ae365486122582f58ebfc0b326d2a5391b5ccf63a0ad1fe899eca42e4899ec75df032068b877cf5170eda18319fc5ccbda71b9589fd0c1ec9e5ba5ed315a948b99685cd0cd39ec6e3f05))))
(br 124
(br 146
(k 7 14 0x4ac3b67f23081b08a35092f60ccc6094630451a867b0313f2ce564bcb596e2bd272b6984e893205733d818d33fc34cc129f719ea5f45918f50ff589820baa6a463ca72b1699fa62d146295d69ae6670723e2867a4bca31279ec0c4ed0d0225e578fe8fac47a9724ea3e6f09d9ea3e81b587eb04b11435d0fe8110ead49851ce48110256a845c850b4e8ab1769291a6b914327a7f9f8d357d164717)
(br 143
(k 6 11 0x18a7a8a19eccc2c6eb28723948c52b53a25ec550c4b529a5a7afd5cc5c2a2a5cb6461414a85299a952b6932d9993a0a3b693d3f9337ecb573070812e4fe305fb05)
(br 139
(k 7 10 0x4a4b925256d0c4194353ce43ad45a981be8b27a1cbc589292e6be2e44153d7e89ea9e736b5784a6961731da8bf43f4af53ce65f2b0834e8a123ac5a2834d3f4393c9e83d9273d69abc8e843cf65a7f5cc1c83a3a4ce52f5)
(k 7 11 0x304b1a4a541a6b19e82966ba4a56a2ff12bb3a862bc7f69ae40c19e99ac50c560ae606266c518a38942b712afd2a2768ed9fcbdfe18b29274b912a50973051729c897a56c54f666ff7d8c17a82a2ff388ff60a548191250cf44aa7af520691ada0ff5b389454ab145192b7e8fd6296127a4a99a53e5f516989f90e853fae60f1d))))
(br 148
(br 96
(k 7 10 0x40a8c9318a52d2b0b0af95a4b0305ba372b9987f5c8fb4ae9253c2cce72b92bfc43843b148592d8fa56922542fab98b88fa56174f9288f90f0b2b31728e28ea737889408c52556f1b9ebf43be1658853d151d8f91d4483fc74cd23f5503f9d4ba23f5d7ecf57305)
(br 88
(k 7 11 0x2dc97c7c44c6c4493f49e467f859c9456a4e75adc91c6e16f50fe3ec92bfcef518b7758b70ff033fd270af819ff0b0f23fbbc5a10e3fab497a259a49dea4952f0ffaba4e1fddf391d6496ae51d45730d)
(k 7 11 0x40c97946ff11b7fbb42d5fe818ff7692f1275ace61a21a7121ceb7e8ff40c8fc14818b58290b16b1b40ed29720b3f3aec28109528dd69190b12b97bfd0325f4916b258e91f42d257e9572047f8fe55e568724acd0efa7a8e1b5109ed1e064942d52f1b7f8c50cd9cc2cef8682ce7a86da486ce4257394b9d68105ad6d2e759860b41)))
(k 6 9 0x3fd1b10b9ec945ed9a2873d8b94d496063151b206b9838897f885a7f1b3fdeb1d0da8e83f81cdf73736cf54204f52cf485b357305)))))

set_option maxHeartbeats 0 in
theorem group5 : ClosedState 218 (0xc0800210000000000000000000000, 0x200000000000000000000000003f0a2000010000000000000000000) :=
(br 146
(br 81
(br 119
(k 6 7 0x45c8bb074b50c319093a9439495318d319bc0c25cc1a0a2e1b438a5c38ce6531b262948ad6096733)
(br 127
(k 6 9 0x48c4d637532cc8a8f93a85acee53031da3b4569fe6a5b8fb2d476a04b30754a4a65a9b53646c1f37599cfc43a7753276438ad94c0c43acd1b31)
(br 63
(k 7 11 0x1833726aa1c6c16b0112f099fc8c7c8712775f4b81c5379ca1a530e2b536c0c6090328e1fcec56a1c8aca4da471f28389aa533f7d93f26af53b636918368e29b94cb50a8c343cad4db6f81cc49cab2545727c8566075f0f9409263e48a5adb42533fa8903afc54da12646ab58317)
(k 6 9 0xc6810652d50e31cd4b70599665216ea12b5f225cb384a34235f645c8b8c7352dc2ce968ba349f2f1f25a84fa5884db51526a4693e663d6371f))))
(br 86
(br 63
(k 7 12 0x18c3186eed18442cca3b50e18430adc5394a4c3e4c649a8442eae42e364ac0e32929d4d2623f0d4ac84a724ee1b1b42da64a49ace50d126ef11b9f91babbfc4fcc28385d29d7e061aa5c9037897484a1739a184397a94d5d1f2373f91a5ca1a460c3234a8ff11af12472949b0425cf21e425cf3298683bcde79888379e4a28877fca4b978843bfc7f9e2412e5f26d)
(br 67
(k 6 8 0xb316d330b62349d2065ba28f13ecda42c9d23666450da1b48da885b1b5339a8b5a37454cc818477fd5e166f)
(k 7 10 0x468c6999a6ab0a1894bc6ae1bcf2b3468f91313e4de6d40a6c18e124a50946863109869e255a345c8b9b4a14b61847ca143182e9c47e3ecf9a59033fe621732707f0d379e4da970ab4286717d021026710a5f2526f2927890b55a525bab860ca44a4aa6f16660a0e40c6e7718240e0e81a28c117c40aac1e232984673b92330503299987caac7cc5c40ca4da93)))
(br 91
(k 7 10 0x17c3c994851b4368e240d0b3ec6132ca481a46909212d60e5149d7c83a8b5949641e4f9949c4da9b0ed1269d0934e90e0e2d4ed274be3c49d18df220e7fc84adbc441885d0cea486765920e5edfe78a22790e63c4c6f936a843f906444fb3a8c1318308da830831f86d31d64d221ab51473096a6d0da699494d09d5096a5f848184ed7898c2748d84ca5f295)
(br 96
(k 5 7 0x207112052317a46acc7a86d3348ba528d38a4c3691125af94687fbe42b33346ca5f695)
(br 106
(k 7 11 0x2cc2d6130d20e36a042c8b30b2329b6021fc8696a87389e4328614381fe170709a2eacc388de2986fa59b4f293129424f20a69b4243689a1b69679808194a67f21c3b46d3298c184fe795c9091d42785d9083194cda7938a5c1a40feda7916a3c965363fd014a43c96b0938a74858859a69242d270ff315c8839fc5cc0486ab3297d90b083c361620e7f98ae43fa1729308653c61295)
(br 66
(k 7 12 0x951ea38942286b27919a2cd1b092564a8877f956f91013292a14cabd64acc84f226b33275610b376bfc50a6b219c82cdff3515e4e859ccdfed37c8bd06aab08759bfd2127e869fe1209d9ac0c284da5f4fed3202274a19a8a124cff770a13686d3f90b4d666735cc1c2544c5079ca8485a86979084fe46970952fccc8390d4bc86131b)
(k 7 13 0x1b498a36184791a8da184b51fe7943886c0c8697ad31f221cf26d3f9090db0340a6c34df243612951f2434ea2cca69359dc0c7e21a610fe59bb4b5438445a72111b1f9b4c6970818e6a12d5023b49995d069d27288898bfc69d15f24447fa1b310872474da2c256618c2cd0e319b4b54ba34369da39909869720c295438430f9a29b62e93)))))))
(br 86
(br 132
(br 63
(k 7 12 0xa1a54285491d9722dd434abac5c86350ca6b4d2b07236938bd28729c883cc6c47d273cae48fa52a2bbc21c9e719c91f49d29868ff143a4cfe469723618e8634ca190d1b98d2a13746cc6855093120b1f23e91d0c43c1d265f1236a840c443197cef5082590746cc6374a9112e4710b933a2eef51846eda69c14bd053a98fc6f22e46d1748c988e7060d2812e4d522291bc6da5e98e8689)
(br 81
(k 6 8 0x8110ea19c438a3438821ce24f46cbc2053625c38a1d1b1f13619d1aff11b319330794b86344c6cce236972363c52999a24eeef)
(k 7 13 0x3ec98a53031432871f2632f37c8c20e9b25c4ba4e3e12f1fa1a061438face1610f0725e3627e204ce930be83a1c4b8872f96e4745021e933f2fe4648c9311a87978356866326c9311a878fbac254891125f5584a56644afcef22e16655319bc5c9569497d261ea672750b2350f33)))
(br 148
(k 7 9 0x42d0e40d5c7ad142c8b93bcf224d827f2223d6165c9de21d3a42c4ac44c33321a78a061e255a25ea287237cc5c5b8b74d4ef8da8648c6d16ea19353be367fb487796f159987f1313f9fe7126a3e4feb90ff3fbbd46fb)
(br 124
(k 6 8 0x4acff274b91fe3fe2afb12b8a82467f95bc4ab88bb496a624c49d38888a62ed4a8556a3314b57317)
(br 136
(k 7 10 0x3c43f0d23cc148584b9c4fe8715607f7abc4819663c5268737ccc4166224685a1c3c4aa7fa4907237053482fd6418d052ad2e42d0f4920f313cbb4838a12a30d10750a62699c88fa6c4da84f21ea7f26e19a0451b54ab0fe1b50255a851317)
(k 7 10 0x3ed17266a4961a0c549a9377d9fe4d4ff7a89bc5e0a45c81c9cd30226be839fc8fb4e2f055ccc421c5b5144b9fcf211b071df159983cc548da470d7693920683cb5151de0f3452725c9127f69c362ef1)))))
(br 81
(br 119
(br 141
(k 7 10 0x97212446731525284ae411a20cba978496af5097a087f8b8456830945ced4183bcf5730d21288866c257257484d347d99784b366242418c6b8487f8ba340ce631de12cd7a8fb0816688a9d4ba06e751341446ecdadc267a102acc251145e1a89)
(k 6 10 0xc1319fc16c752dc7790cbc4854b58529436724e5433fc5c1133721afb94c0c25e8984a423044f6132f29a31ce5298a8ed59ca11014f4208e33944c262f33))
(br 92
(k 7 10 0x40c24ed11711797c249e424ed7f88921c7da368b91b1fcbd1f31cd4839079a8b6cfe8620f334342831fa1974a193366a1a538487120294c8448e5a84a4241e1b511216692136cd5f61c4871ff2346dda7f)
(br 128
(k 7 10 0x5ac0c9abec435da5ac8c52e663b4b59185bc85f61fcbc819f616b030d58aa42fb10d769295ac8e7e7f111999072d426d6a874a646ff0b7a6a5223533298a5c8ca10662773543881444c6895ac7c46844a344f512a93ee5e266890ab998899d92f1dd4335089978ef432786d282226daa90d52ab399d9454454335266514d59fd0cff17)
(br 134
(k 7 9 0x47cff2123ecb27f0ed4251ab708d14e1248d2f4a5f676aa4548236a23aaa612b32364ed378b949212832128b8ee719f87f03f268e2b524648dd7098f84a613031666ac8dfe9b0ff8487f8b9110eb090989d6136d548789ff2320691c243f89b93dfefb11a21d238f852a0c713fc5ea289)
(br 122
(k 7 11 0x2520cb438da24a19528308dd361246e521cca1c6e228d0b5919f628620d1b3f8d88da22291432e8a546a0c4991b9699a718b9fc4de662a4f94a48a4cc5ba8628a94a3494b348b2346e1241d115ac7c48523839214a6361c56aff)
(br 80
(k 7 10 0x46cfe426b67108d2788d3fa0c13c3a9fd073d13a4696a4552376d24918b73fe367c8ed42426cdacd908979ff1b11741be4525373fc867afb19a829f23e67a1ff214456a46c4d96e9d26e5b871444ce8d13a46d24216833d84c7c1c66a5b9152dd1a0c7352dc33a34468fe5e414f919a46c24b58f8ed22e1f26d39d1476c6c33613373f8fb4f48dbb5ff31)
(k 6 10 0x10541cb509a05d199fd06fb0836692f29a82c7cff26c243b8713f85d334279fe4b8fe8d1fe2e87f6683199c7f468de1212e2913550c9f2f0334186921ce27f3fdf624255e227f93440e9a969c56b31)))))))
(br 91
(br 74
(br 132
(k 7 10 0x1de0631a6c28831a6d07409433d431c1d0a3b4613ba4c42d235788d1f2ed33829b3176a7b3321b2142831a42ed20f3d30a0c76876a1a5fb987da468dc35ea0f93ae525d22b1b236504b586d367a4848698c869d4a0a3e9f9aa86d360e7f)
(k 7 11 0x694a483c84f925b111521fc6526e021fe831fca6ab269908ff7c82b902930c27715e1f321308ff1946136a0c968ff8d8634f4f5a69fe52fb0933b9114850612720a0e83256839fc3fd0669a49010c711549117cbb41b4ee3c418cbea92c2a685f54ca4feb5))
(br 80
(k 7 11 0x485011e23f8789b5074d0989b69b1109bcf64229a3f18e0220220e9a3f1313698eb2790ed8a89d2360207fbecda8324e4240cb51e2ed1da8d88d241df0340488986665a91513b217dce42034d37841bfdf645478c45daf910a0c6857681071b3b944eb468811dd3b09)
(k 7 12 0x10d3d4848c19d87db06522961a3edeaa910a468693b4ca2526695748662fb0e3098690b24efb7aa4c3bcf14c4f24c4799481e4754191b490c63be0a20e77394a4b2127210794192688ce4219d70916a84ca4e223484a0dea13a7920c758829654a8d14a4a5217d86384a06029b)))
(br 96
(k 7 10 0x9897e6508343a9449d7e3ba4c4a506fb0ca195065291549c5c4b8ff49bd44066221d2949883a03311e2938b8834047f9054a4fe3fc9ea0642971056a9fe4be52937da24968a9889117ca522632d1f33d8b91b4548ac146a9ff013e44b4f5449f24c52d14c844c52641931564562b31797933415218dca5f695)
(br 106
(br 128
(br 161
(k 6 10 0x274af8ba52909c4278810da91a0d5e1129b379248f91757cec4b8972544b926559391f858893897c4fd3b4b8ed4a9172172148ece7f)
(k 7 11 0x40c0815e92418d6b3b91db4044c257b7d0ff679185f10e810be38a249ea944260e9d99899d54ed112b59dcd47da460eefb40c44c8efa04bc36064fe46b53b6772712624c7f5289096a226137d1673b1da5aa2e2266793338b311222726491364994ed60b37696b214a42d4cf23ab88bcce0f0b))
(k 7 11 0xeb2d8883f819c9ab54daf499b361331105989f641c525ff2113383a6311768246771ba74ed099c9c9b10a48c927f76cc61295045e4f31828254937fccc4ac5e421299193393cc51f41c2467f4859a41dda9703fcc5da9584ae49387109555bb42a53975c5c2953144ad62203ca9616ed90897bee525ad0728e9724c3ad2aa916a3f9264852b272460678fbaed62473183844ad5278da6e130d))
(br 66
(br 141
(k 7 10 0x5087a9fe2e12b0d7688714a44bd6671117227aed5094d3b52a1df3f2ac4aa1c1dd424a8bf558dc3b52a509fe67090ed989727a8a13f8b9111669daa13188f9da4b9c43b5423ed093b52a7fa190d3fd1f8589c912634cc84a722134d44a0ddf21)
(br 136
(k 6 11 0x29a6d1561fc39cdc959d62fe66ab3fd4218454d37849f2ed4acc421e6614cf9055d34daa18b8bf0be50cdc50aaddb0112a4cdfe4cc7588d2fe670955bd41c5521e452aa5da1127f3ae2f0d)
(k 7 10 0x47c76c047da172113350d0b90dbc2866680880d84bf8b9010d244c2e42ab2668f8b38083fbee422cd211334867e7f84bfc2548fbad2184c344b63e2c3350ea55d0e420fe2867f0533fcae1642c6689796a1b5131c85f624619aa131cd457c2c36b4c1852a33542499fe2e2867f0fed32662862e91cd612b9)))
(br 134
(k 6 9 0x48ea2536165ac84123a8a1c755a8a8aa495ce62f1129a9c9179894d1a61fcb52c673a8873a6d064634e5f09)
(br 92
(k 5 6 0x4d48f92e49cb46688324c49cd53b0913a9690916112731a8bee9b21)
(k 7 11 0x1daf90edbf92b31117b6899c5ddb01126235ea3342034d1db1784a35421f32d2d446c252a730a6c25555089ac2441927217a8a6a2f4526691bb44bad6029d091d450b9082ceae96c05da34c26e5a2f643235a8485119fa0c931013d54a4987ccb4b53b52a879987511a8784bfc284957f9ea40d232a451dfed328e76d0c45d427acd6131b))))))))))

set_option maxHeartbeats 0 in
theorem group6 : ClosedState 218 (0xc0801200000000000000000000000, 0x200000000000000000000000003f0a2010010000000000000000000) :=
(br 70
(br 146
(br 81
(k 7 11 0x41e3a405479a9398f9f64447545483c04fa690ad299153e9e44443ec066b191013fdf60ea7329be45690116e712b4a611d9cd854b7d90329e2493d153fc819fa7f8a47d91b7fd1ca78f23fd4f24d84fb29)
(k 7 10 0x12f08fc457e12f2b2067eafe521945fa3e617ca54389174a4fa4b87d11740947949c57e5845fa562d093986c220e73a5be52aaf1232ce5e0ff8abe45986191ca52a2472922e4454d7f93918c7f1fe8198652bf49ab45994d2ce8e0a6d2622476726922a889114d4731966826a3aa4dfe8d9a49ba3719107a38fd7fbe57ea1))
(br 128
(br 139
(k 6 10 0x2fc65249124a5f295039cdd7ea1252516961f432d14fb978999cc9ba52655faa4a69aaa517e0e2bf998837d899bbcfaa3)
(k 7 12 0x1591274b2ae1add72f05b93c639d9034392394a8c7e9274de9e2528f9951941d4f85a2c8a96121eb224c7d22c529e459a1e9620caf14a870ce578ee166ff439f44551977a2c3e94a1f4a53c8a5438d66f979114dc2555e52b543092612b1145bfc8ca5f295f83fced2921d4733052e52954161635491851d3666ff8a905354168a937ca632fb))
(br 140
(k 7 12 0x1f5370fa52a0c529073ecf23c441a52f907114a8337bf50f2f0e216d2e528394dc4ce06f146d42cd045cdd1b07d52b5445d5329819f255c819161bd2999d241f55252a0c889115094b377e86f0d54a526717dafc4dd42284ef4de2e40c7320df7051054a5f63bd598b84569f03253179a83d9054d52332c5e3ea3)
(br 152
(k 7 11 0x369fb03056ca5fa252fd8d9293f6075d23a2fc2255252a1dfa3f4ff888bf2524391b5fbf48fa230712a2b69619c5495a875fbfd16142cd252bf15a4457efd087a58a14dc7e9c57eff37ccc378cd578a35f846d12832560e2853912a791421fd468982c5c4dd127e8ff29695050cdcde898e8ff126419242da6e7f23b33017b0905a5a8e2a28c6f11b4569695115a891b45ab652fb)
(br 164
(k 7 9 0x41e2af112b9a92357e3f111117e84abf617291fe252958593581903252fd252ef297070e642d671faea2c2b5fe9491b7e9074a477a0f15788255157fc7df21febf17f3541c8a8fd3fe9b1f88ccc52cc58e88ea2aff7c849cacbf31652fb)
(k 7 10 0x3fc147158bc147fbe446d1646e2f111fe454a89df1782840c5c8b888ff7c88fa5482cdc3eeb288a0aef94899bfc7d9df0515982bc48abe426efd3e88bcdca195e1bc82efacca6c2ad20e3ed9a12938bed075f877b352e1f683be47d873a58efb0ca52a3ec5fa4d5a47419a8fdb6668bc447f9151ff1d4abe542c5))))))
(br 82
(br 92
(br 130
(k 6 10 0x1bca7242fb22e7da1645c41c2c20d2afbbd91c49906075499dc950de838b89320c41a55f65397485a0242c50c5e7b39)
(br 139
(k 6 9 0x146951462fe06871fa23af93f421cef19ae8f94655a405033ee62932628c8a7a88f91f7310fb193a93180903263013e4c18f653bf67a83)
(k 7 10 0x80c7c9ac644f682539199989cd95f71d11f80891bfd011fd343794641919232511be8228c37a0e6620d030f2a153cec48d337fa0641c49a071d789070e31d7c91b0ff070834a9270b9088524e32752028590342c6fa090b27b0353907256838a3204ff351038e9f280aa480c2c29c7d1865afd202539013790330c666687)))
(br 140
(k 7 10 0x9d90ebf11c4291620d0f3927643c8c10d0e49081a1d4e2066f47d018b88ba4c66a2c47622474cd3887156a1e661451d0eb111078ad64faf103f682873889712e25c90a2ca33b45c8da1cfad5087818439f5065183f90e51ab45b887549f6721f4fb17b7f08781cdc3ea0e4681)
(br 128
(k 6 9 0x3ec9a8bf7dc8c29946139219f9de07d286425345ccc26aa6c5517998419bd171f646f11114e6d222c3ece43f45cd25343ecf4f2d5)
(br 122
(k 7 11 0x1e5231524dd234ceb3110d23cc8441e667da7e5fce4908a912788cfe464907ea5521958fb51885bec5ba17419183bc3f57a9dc8516530614a89fa1e0e930873ea8e66ff14612a93958549f5179186922e889e4839c4ef23a222752b3153eaa666f1)
(k 7 13 0x1f67c91b08e91d648b91645df6a998923257611074bc7dafe364aca32429307d909f3237f9642c68594d99a4d237f8a76a8b72a421e5af978c7e92951163ca46116fb9c88324903066a2e6653292293313aa0a937f895a9c91d3c7ca631729298ccde2a10f24f5f21c4519fe7220b398d830c447ebe4999233fa1677c55fe11f2472b7c917416867f3bde2ad)))))
(br 94
(br 80
(k 7 10 0xcd414750fb37a2c3f8f64d4819bd16334795843c99a4d4959f66f82a243ecde8b39cdc9990398a32233450df336688b29c834e60a0733cd953d2667da26431b0de3f87f07931c852e52c99c7c8299b3523627261b0890b366a6308191cce4ce5e8d9bd16ff)
(br 75
(k 6 8 0x20d4e42cef57a2456c6c3ea020fe415faa744b540ca89598fd56bfc4482872198a24858f290c654e81)
(k 7 14 0x133097d5cbe3e4fe79266818fa870811f64a46c31ccd0356843aa5ea8084cc969aab485083329f67ea06818c9351f63ae0a6f11fb889790e3dc5c81c66b2650f633479416861be5e40440e32cd0fd2b3338ccc4cb2925e4bdf621e020fe7b18c6f82b5440d0e3ee4240c631bc8306341c760a81082daca64ce5eff07acce721337ebd64225efd10e3cbfe621331c4de39263290fa811de1fd17598cc6d12a7)))
(br 106
(br 74
(k 7 11 0x3ec5465aff0898e8a0ccd1f8dbf43ed1744c143f96e29d1d54bc429e3642dfe838fd5c87d3cc8483844a9e3e25a82a26621e64b1120a8594f45d0314f05b0892c0c5bbec5a414fd8fca43f50b538fd2d278cc5054987fa3ea73d851073291e56f01)
(k 7 10 0xff0b343a5c3f65218c81ca55e3f51951a4c3aa0a4152e484a1c154e1f67f2067dc649891f8cbf5468105fc660680a0a242b34b84bc654e850ca1fe28df67e8819f6758ca4d72a9037a4c7921d5217f190fd8ca033320a7ea0317065416628c8ff49bed461948c9fe7da8c4c4ba4c4db0519a28cb307f9f85f8fd0e0a7b0ca4ad1b8c8fd4660a80859ccd2b7f91b85a1d4e89))
(br 91
(k 7 11 0x1034cdfea707f3c92651aa454878a0cf23c478946833487920c9083ea0d46758886d1e283215f21d4930837d8f28582a843fe923c552408a920e7a9643c898cbd531f2062229c75828459741475f4b6ca22e9a23a6306b539174d2ebfc14f3d2ea0a817c89329ea31de50440caeca42e9f610a7296fb9e84c5ff2bb2a461fe7d1fe8b1274b1fe85d869e2d14691c7e5295)
(br 130
(k 6 8 0xb30eaa12b45092a10a50d6c3f60685a56828b08325502788578a12b6830b0bf1bd5a1d5432b5cc5c5c8b94494b4a8955183aae4ff508ff252950de9487f85ae55afb)
(br 148
(k 7 10 0x1e245c3d9d57e66abc7da02a303a9f4668fb40d7e815787d9d480a067f9f546b90354f5122332f0d481cf5721126f0674bcde45a1c1dcba7962aa449e2a8ba163fceb1435fc0d0b1660a45157caec205f2b2862ce4ebf16833acca38fa542672b7f892bfcd20458c8451762e710b9389a5f2254b915efb1238bc7c51c647f9f650e0649632bf1f640cfb34885c94fb9c8fd8f96d02ad)
(br 124
(k 7 11 0x1030f2668f5a395b3326681a2c8ea2afb08a41de212b230cd56ccdfe10b0710b1d5c8f12e492a067d8954be56ffa698c10792d1d4251502266a1255e20fe40a540ab338e933495faa17f92b60c8140c4963ab8c1c66c6572751522a41b5e25cab4de2327aab51687202254ad0a34ad15022849511966ab5e224b3d10b5d10623aa35fa045782aa8c7f5f88537ab57317)
(br 136
(k 7 12 0xf541d427510e928bf8c9197e9173f68a8115b8b8cd9591f4fe4655c9faaf2b27e979195b52d08740ab57f3383896afc5498b2b4945f8eb1981bc45195228c5917f350fa5124a2fcaa989d5422a48107d21e923164a69568249748121c2f92a75448a9c9490c7c80a922b64b33858ad4fd318189520e97aa4af87ba6ab4a68bf3aa8656ff)
(k 7 11 0x4c47fc848fa42fd3c4146eb83856946bf81c64214c67e8bf4c6062e4a32a428c4cebf3531a85fe4d4a9112389530378825e9214349296518fb97aa662ff11981bc454a0640de2908b7bec14d7f0312b7d86337bfe62b93a83a9218ba067eae4f10f222d0ea9044915f62e4a62e5193ea8d031d))))))))))

set_option maxHeartbeats 0 in
theorem group7 : ClosedState 218 (0xc0800300000000000000000000000, 0x200000000000000000000000003f0a3010010000000000000000000) :=
(br 106
(br 128
(br 82
(k 6 9 0x12f3b0871338ba256afd08b9567a4a90e206430b24e9086d1dc818ef3b91931095bdac20ed449e87990cee2e7f14e45c6f0fe7d9e9174edfa1bddb19)
(k 7 11 0x41443a5efb10f3315640cf61047daac8b9511fc664dd639da0512206998ff3525e8fbf43b67f1943a8c8ca4e20cb30f641d03438587b27e87818a313f7f9ee469728645dfa0678490a631fd5e42d0e3f441cfa76accf63f50b55a5441c83a547da66892f881a4640afc918634160e955785723e8cccd461125d1e4af26282a556693))
(br 144
(k 7 9 0x578fe2547949863286ab4bc1c9391f8c840ad5092543da4e17051079189325c43a767f08151891a052e639a89529446ea63196695a5e16ff0878483d905463ad3349838a5c4ccbe933e87d126559852a2d442d0e2d6774f0bf5584c5666143ccc8dc5d4a2ce2f8979dd945a90920f333184d438958bd449d8be3fcf502fd)
(br 152
(br 130
(k 5 8 0x89254870854b8fb499273f52a6109cc353d2b63212ecd939fa81)
(br 126
(k 7 11 0xdaa51f61b54f76a54958635ae363ae1210f517d8a599a249797e25eab4a83b52a8354cfb1295493b31cac9491f9d91b7fccd0e611262957e54cfb16a34a532b17f33439c44a95151851d44c62665f26695d450e29ced12b43ad67681)
(k 7 11 0x7f4ac8d1b0b39fd2a11740bb445d02ad97bac4252a102932949576c1c51d354494a0c7191467f0895a8dea943897266a50ea31a4c3f899c755251452cce328730897266a514a21d5293388cd2328e892c251931d7c4fd467526a54897d45338ca1c256a31740bec4392a19484945464748dc266a2d25aa668713330a5429d02a312ba8c3499c2552ff)))
(br 140
(k 7 11 0x17ea527a9717e930d64ba1c15a4bbed0e15e9366881a957e25c2bd9a5fa4c3ee5ea5b09c45994a1ec7f0f6518c63f9e52e40c58e0a5592f5290e9719a5f90e3ac7782a4cc24bc9710e5f99a9338d040714188581a1d4a1fc41a1c9ea1253c152e15ebf1d40cd5b0520e56a1d263ec9707d819f73f22e45d098f87f2166eeb1f6848fba0c8d4681)
(k 7 12 0x2aa5110e25e874b8bf12532dc5267107f1e52e1fd2a21c3fa5caa8a986a4cc226a8724693a3e9338d0440c978ea4e9187e94b4bdd739075b0aa345246829d7418f923117a8ce4b595341868b0d14a1953414d60e0cdafd44871d64a811471155507b22c35124251f4a8972469512e49c4f606a9499868225c4950d978ad5fa4ce329)))))
(br 82
(br 126
(br 144
(k 7 11 0x184f651a24ab23695a1c85a363e656a71592d4429065a8fe764ad0b43d3c2567f85becbb85c5ff312e31b0ce51ad5194389aafcff55ccc8d90213ea64051f518ef4993b42c9dc7da62db1f4dd199983ba8c8d9ed2723e3be66206a26731a42d3344a023bea27fa18b5143353e67b17)
(br 128
(k 5 8 0x42c4cced9dc6453a6b1f2667789ac0c5a90a2d4cf33a8851ad5199d94317)
(k 7 10 0x25b172c2a89518bcac4f62e99c7c45e8621d175f876ce44167361408bf5088fced1722e429178fcbc76a8c559338bafc29ced408ae91f9ebe50730a1ea3191468191f20b071461ac751223b511671f4382ecbc8fc141a72d9593d81a1d4e7d8afc7428e3a2c85b3b2ac2e31d30830c756a27a618ca1e662672b41c5f902a78df1946ddb31)))
(br 131
(br 144
(k 7 9 0x7b13da1a141c9fe22f1f0b2ff42c2c175415aa2ed328212b438b85addc2d4ea4d51f8bd0d4610f33102fb02ed050717429fc7d840ac27d102fb112b53a94f2a285ad4fb0ea4c65aa6ccd0e20499cc62e71)
(br 140
(k 7 9 0x514eb0891f57ea31175fa5e710fa388b4a1a9e0fea342df64e50b4f62e1c423a2ea315aaea1e67350d34cca1d04fa24c2fce2831433ea8e2f1f051d0e8210e7f3aca38b87f42df61464195649afc16661aea1e6685)
(k 7 10 0x91a3e7d3b4b6c5ca191769c144bd1f14ba69c55220b1f69c344b5da3eced91a3e0873f88569cf62ef911f216a20bab59a82250eb5266fb215520c31723a99bec86ad417e93a1bb4e226629c5cb569cc43ae825a885998858fe875364609ea342c439393d89e8fb41429fe2f01)))
(br 86
(k 6 9 0xd30a745da7052063bcd38691f3bc2563ed382bc445e86f917e40cfb518612060a126bf2067da8c3089e2250305a1885aad058d8890a377c34fb4165e504f106d23944134fe811f72f46d0f19)
(k 7 11 0x40d331df0d1f61b6ae99c64141a3c14fb4cca63ed07211318e8f13ee1a3e420667018b917434e222f01099c84cefb77899bec4ccfb1f22e21df6858c9430fb8e827881a0c5e02a90fb90961101a0a15358b9013fe3e7f13b2160640ca0c05058b9da4d443903417dc667221af10b582a627dcd481a0b431173f90d3c486c84eaef28251df676c6636a3))))
(br 85
(br 81
(k 7 10 0x232fb12e548ed8cc6c319199f87d98e3620c40a33332131b0899a9352e890a5c8740bec9f2f1da3b6661fa891db078b9212333f0cf2f0a9a1ac717113337d841e0b1920afd8dafc58e3619e662671d46d524cdfaff044a1a7525e36ef)
(br 86
(k 6 8 0x8121c2d5da424ed4ccee0ef3bc15a69505d0792e98cf9a19a6970ed3087d7888397c8520e7f99d0293)
(br 66
(k 7 10 0x9706521cbf9e99b070d643bf44adfe7786d217211a6ff8385792e30c8498a05fb1d242216930a0c855e127195fd0cd38394713d30cc47da6269205fb051a6254cd578cd1a6971a6877f82062eaf26695bfdfaf9)
(k 7 11 0x10b2543e85f42d2a2bd2f4312f3fd2ad30511da348a34b1173e4a3094a834a0d4212b0512a36c8495a0e1d72927b053e61234c932866b2f099a4e56ff408778b5979a63ea5c5f88116ad3a58209745110597a0612951090e6ed4aa84f6fd))))
(br 86
(br 130
(k 6 8 0xed2241252a3ed0475a0e12a5b9898434c69d0e3ef10eb3f8d33f475ce5432b9314a4fd0b6b1cbc98d0d5e17d193e60e81)
(k 7 11 0x4393d2fe2f091035f90f192664647b9f83d3ec9994c2d9866249647292323f6622fc9530884d0431a2e48e52a31237f867a582f99c7ea5e5e8723284a0ebf38886cac50cba464a3237888717f1712784a1a1fe2f3110991ca441d7e43c6502ed0f119a5f9c447cf184d34c623e102fd928fb8c91497a326f438207432e92547c8a16c8740c2428cbf38903199483d9fc1ed5e512327e8febf12f999be2ef9))
(br 81
(br 139
(k 6 11 0x12123283db41d4ed20476e0e0e651ec1f4e29c9fa510770476d1f3411b876cc4928ea485611ca821553138cd4a08ae50cef199f96160c3abe4204e2511ecfebf266ef)
(k 7 10 0x56c525f23ec7caba423f8a1c65219f850e7ebf12eef97bec4757e474416321427d8ece48ea6a94c967f032e22fd25769192332908184a067d9ff1d4483b53f47cca47ca27f26a40dfaff7cccc66a527c8ea3fc9fafc8a2331d4a4fa2071d17e4fdfef94a5f626a8cafc46499c1e6a849fddb23))
(br 126
(k 6 11 0x12b3114321212184bf174c6484bf256521fe6f13a429850e1562ef917e43898944289ed2aed15e10aaf4a90e81212598ed5088fc853a102af2843e9da59a544aa429d3d85f3e4612050b05)
(k 7 9 0x25646ed1f22bcbf1fdda750953f97e5793b17139248ba1fcaf2762e2731976c1428b2f0af40afc205f7218e88bccc4ec8454a1c4eafdf21e421cbf2f1024eafdda710811f62fe33571527f1f7218e862c841fe2e9523230a1df218457bec75a424ec5e0a85)))))))

set_option maxHeartbeats 0 in
theorem group8 : ClosedState 218 (0xc0800201000000000000000000000, 0x200000000000000000000000003f0a3110010000000000000000000) :=
(br 81
(br 128
(k 7 13 0x3ad565d0baf920e4987cc5c5d55bb420e7ecd4ed42877aacfa8117e284957c855a2e2fce76722f4b14d45cce5390f2f1567fbe4a6a727eca44c47d97c45120c6949cca58ed1f65e8759a3421a8a92f8f8b67620e8fa22b51f50e1ff333ed561def10fb5f9deab071999f25852f07176a1a3ece447e66fd9da062ea5)
(br 136
(br 62
(k 5 9 0x1d4115426321c5390eb312986bacb722e434f517f193aa94839fe0ee3aa943b90e898d9d6ab)
(br 68
(k 6 12 0x278fef50ef3b825a94fe531de7f8ad4c5aa47cff40c530e6bf1aa408e67f21d1a14d57091ea41c83ccc84c8c9e236671fc87ab93740d1b7fad418d022372f3a879117baa364398d1aa7)
(k 7 14 0x14e76a1476a942372f38c34468ea0692cd1b592c84322ea538bd421276aad0a48c852ac9310748e323f6624d3d4ea544839ea751de2696617f6d9891baa93f7ac54a7246ed11922a6e7ac5d1aa11021fc87468ff3bc77cbd26ad23e81898944b39991d17e8d9195120e75adc75aad6a53891957072468dc35da95)))
(br 124
(k 7 10 0x1fc98bfcb72327aa943d54a29450a328122899bf4989ea8d8485b65f1d0899890a8d7d846a85da830ff99a5e1fe932dceb8fa462acff15694d0c38cbdf648c9ebedda951fe1752a554f50818bcc497c643fe6697c7d1aa7)
(br 140
(br 118
(k 5 6 0xf10ef84a0477827c1de27d1d641c49c8ec659a8446d0a4989ca6c8dd0d4a71)
(k 7 12 0x5b9263f652750b7389fa4dcef29d0a3e8428712149b1d2b47d9a8fd2b47d94a0429d0a4cc44967478486529c9dd8475cbe3e204f120f4747c50937409e3159a840d8422502ad3f6528d0fe2050609e2b4893fcdc3f6627884f40a0e120b79884f40a0df62345b9d411a89319150feeb32a054ed50e227871a087e9c48a0fe77cc48121a3f502717d9410eb0d107baa727eac2a0a049989e8abc4faa5))
(br 120
(k 7 10 0x1aa8911d4bdab1f12f3562a2ce3aff1353e94726aa12b5da4d63e47c8f9fcbf8bc1c17f078bc0c2e8957fa1a21c861feed838810ba948f51766a8d355124c47fbd45a9413e9db0d52c6c41d0d0fe5e2352d0b35acc44a56af57f90715b2f3563f23)
(k 7 12 0xd51943b52641d566aa545b8919ff512ddaa112fd04496efd94a347e83f9ff4d23efd4a87ecbc7f3fe1ad528cc43b52a15aed499c44e67a10b3d3a91b24cab266ef76851d131b4547ec7422f3348d1b83bb51aa11da3ac9b8d58fc5483d555a13747dd620e0ea10ef55a267a22f1d47d2f20675ca48191d7584ddd7176aa0f511da3aec238d061a1fa4495b351fa8695b290fd4482d5d75156b566281))))))
(br 67
(br 86
(k 7 11 0x3541d699d2c1668b5acbdaa7105f338574ce3624e5e1c45f83a04a085e9333adab2f3882f99d1b1fa29df72f11638c1d031913a0a3411338fcc5fe0be5140be47692b979032cd1a46c4ce2aff0bda5b6d0f34999c1d036abc4289f222f060eb95acc16c6f95a4c3e51b230ff3543fab859c2d230a244926ff33a363c4ff116d583cceb23e48921ab31d659883ace66d51162d93337a4e5f11)
(br 106
(k 7 11 0x20e0e295f7333ac52bf4107199888341d2f888eb1fa5acbce30d12b40e3a4bcacd4497c461a3f475c2499aa2fb0fb41c819f751409e33d06f09a22a0d03598c897c250707ecbd4f2b0b57f884d4dfb1b1299784bcde8315597a9e32fb1fa7da0e52d3d7fcce6289045cc63a81a0e47d1b2830d11f499ff31848ed1db072370d10799cc44aeba8da1a46ceb98cbe2295)
(br 66
(k 7 10 0x9512a434fe17c7f75c251915da0902b79561173347c2cdda3ec8dff01202466ba14a8fa3301408bf212ff0ee434e26f29e62fd2a217c7f3f4ce15640c648acc6ae2545f838b33ad230fa46c0cb5859bfeae83ccd7e16cfd48c3fe03333ae5f1110d48eae18cfe295fa849153b47accc7f3f6231b)
(k 7 11 0xeb97b141fca2952367d8c2204fa07f78c3491c0519768198cea5a6d6aa51f297af41eb3340e222cd03808b311988a0333ae87687344c46361f4819062d51980a25021197d8838dd4ca5acc318e63e5065987320513330fb4482b85f7f9852b039890706f959f72f25ebd26686a94a992607a5ac051999893a5a041072f25f1952c6ce2fd))))
(br 95
(k 7 10 0x11925618cfe41a24f9137509378c8ac89af51232ce6ea18884ec7e134c6b380a14102633f9073e43b8deb345ab428653246333f8274af1722e8cbb506434505063fc6c419ff010eda68ea1eb1b4362f1142889236711125f1fe869d4f90830e29b224ea8bc648bc05faa50ee20f3345852c6d060a598a0c1da8399a364c4a17ec2445d19998a57ec048d9d609598a034d113372123e828c1d16f599c450aab)
(br 74
(br 136
(br 151
(k 6 10 0x6326641ceba1a56469cc45c2f98495bb4b62b50122f070eb233ac7ea2e76cace2932027587591a6e8315a21a9499c5f4994ab3)
(k 7 11 0xf911659ab498abe22e52d50fea190d0ff99bd445cc455d163bddb2b3390922c95bb47f95a5115f1783a4c6aa9441c42d1761425aa0f599c1c7ccac41cf599bfd0aab24e4a483a0e16454838d93141e0626eff1dc20e2b07998a51dc8b42c348772f8ed2898c145161de5f76a4e5653484ca646b7))
(br 106
(k 6 8 0x24c434c3510a21d4499c49195651839674123616eeb918eb504ff1d723a58fb236fd0af46bae5f31045cc63a818ed8394547c99cc612f1)
(br 91
(k 6 9 0x939078dbb4918718393d435d71d0fe919234c4be1c53175ca43b636918ed2f8ed5288dbb60ef112741dda4ecab52c044ad2f8a8f120ea1bd42ea9f318e822c9da6cce3e41cf14a646f9)
(k 7 11 0x13a5365a45c86c263a1fe55769310fe49c0424ddaf1528145fef921280bb4769f2ab42c1c2b27fcc5f211d3b6130712b39be4768ff7ca155620e5065e3b50a2cc94cc4cf0904ce3e8b42662f9499311570152bf47885d22ef122e8f945f21f3311f24252f2871b94bc51aad))))
(br 60
(br 151
(k 7 11 0x111274529c63217ca518602b71498cb543b86f17d16ad1019faae9983ecfd331267183846a9c835b878a25aa29d5a5b20e468d544859a6283a2c4c5fe8988a02b516e569334542b68b11838b72b5f205f3baac429aa830de93848852de02eb)
(k 7 10 0x98902809d70705f1bc7f45ab4379de4056a3e451294fe0e6a74e92610b1d08583bb4a6893758fef950adc102652b6822b48978b542f55a48c91bad6e5247117e0e22c505d70d6a85b9aa26c938396de22dc24c5f126712dc1df21fe75a16034b))
(k 7 10 0x1d6ad15a71083a2c204be9356d04498426668b56838b142671f84ab6c2f91336291210799a2ca2a129356bc414afd95a464e52355cfd4484ccfd38a4d8a0b345a3428933948ef8ba4d5b1115a18a56d4c5395ad314ab34583f4e2c529217c5b3ace2ad498a73c4539f75710949bac8888d84bf5133115624c5bcff2ae6675a160e2668b116a523418c853baac3b8a54c4de2ac652fa4dfa29d6f01))))))

set_option maxHeartbeats 0 in
theorem group9 : ClosedState 218 (0xc0800200000000000000000000000, 0x200000000000000000000000003f0a3111010000000000000000000) :=
(br 80
(br 136
(br 85
(k 7 12 0x1ec8b22490895be6c248439cad0a950ed46cf61133342afc77a6e3ac18d1649ccd7e4ac93a5eeb8283bccc3b5df1b51ab49c9d68587742ceb040a1721959cec66990b212951358c8474e4b284a36861033310236a4d5a0a252ccc3d67321041abe326d1075fbad0a0f633a3445ea276c6546cd)
(br 70
(k 7 9 0x2a27899c46e2f2f03fc5c84a150208931ccc5188b99d35febf27246ceb849493bc81cdcc3050f6266f947e5e1ec1ec934510a39a367f12639913335fb1434ce61b5e27f8f53148dc647ac250a1db0946446e2a769b4eb51876a464914e29cb33912345de22c27139c645391b51c24f6cd)
(k 7 11 0x49102891c41fe0a5f8f27b0813fc895f8891fa75acd0382ab41fe3fa693982939117198bb347f8ff978ed113170c2519faff2057e3fc6d8287fbf43fe567b0fead2558a12547d46a2a0482892a567b8bbc47a88192a56ff66a4c236ed0fe1ea69212513dad52a1da631449b5189510a212858186d49ab60ab7)))
(br 124
(br 86
(k 7 10 0x1ec7f22e8f91fa99e30527a459e44cde2465231dd24a0923768ab84a0a424ed293333c97c95a5e1fe8d09d3c62e935f91722f7922a8d519c43197a4e5563fc3c62e9306d49aad7e41d17454a6a2e932ad4725)
(k 7 11 0x24a75243170c63b490c752a3b490c757e71048d39a29b4e228a98a3a714aa342429542aac41d1740c7b5f8ff1fe41ce695256bf55bf40813698c758832166624c8595aacf24751f077998ff2ae56471074f48d2ab7062c94f23b5561e4e24ccab08333bfc3dc15fa1564ec141ff25419e56ebd))
(br 132
(br 94
(k 7 9 0x194839a48920c1d4c68123e8ca6305102484d31258d9fcf26688dcbc75c15fa7b26675897224fe20e44ccceba59333ae5e27b39166fd3ac46e061e6867f82ab4919154c4eb829391433dc9490a0cf2b7)
(k 7 13 0x1330ed9983d9fd1b0707fcce728d8ff83898d364623b1741445c9e408fc5398d1251c44c0d233d93348c2266691ce52549876c642fcf68d55a8c1d63a0d2957693182ad42acff499272dc83aac4152649d574112669768b745c99aac2fe2e20f4f55bb41f68fd6c44bbd264c5153ad6f0540889246ed0674491b8a848cf71776a8c8196622a8ccddd63c5490533f94737146ef44c151aad))
(br 140
(br 94
(k 6 8 0x2824062f3925f250f21da9d669c429c833c8734e60ab71f6978458db571439ba367f0f34582ab47da3683a621ec44cc4a4c1e0afd)
(br 102
(k 6 10 0x82a8c28cad82841c1ddaab06d9988bc7498a468acd503273055193348c99a460b27b76a0c8e81ce7e4f2fdda7183a347d9e245c41aae0e40d0722a44c1442aae36a5)
(k 7 10 0x7f3bcab206bf0fe3ed468d13b26f1726649aad7ea520e97891c9455bf4559e3075f91b0c68ba4cab51bb42ad1b768692ad65156eda488b50c11a7f75a7f171154c6caed9b83ee733f77c1410797adc42d6e83bb4f24051d10742bb43da4c5690183a357ec5)))
(k 7 10 0x90bb5051fa2ddfea517e4e51a1a424699c960e7976b144e4d2448693fe0e5b8b782af440d9a0819ca0281ad56e0798abb55a3344959a8d1165a8adaca6aa522aa488aa47493cbb60e28c5bad446dda225398bab60af1)))))
(br 120
(br 68
(br 106
(k 7 12 0x20aa74244260e4ed49107a4d451a4bc82c7c6f1058fd844be22849c4839fe86ad0b54d8c7bfd073fcf448e528392326641507a8a3484d0d5a4cd0752828eda56c243fd37055acc44694a4ec4ecbe3e28c46a749ca962e4d6061ec9b15184a341ec8d51ad48ba9aa591c043e99a1273383853d56121b4a30cd204e3334e91748c25e66cd667071468b86f99c0d4b19)
(br 86
(k 7 10 0x77c2414e8169c14f90a350e3650cd3958bf99c447f9433be122043fcfa84cbe22425170cd99b1499c65f20da84b4e0a9314646dfe14653d0c24bd61222b098881be63170b5c5e62a710745667097c83e54e47c6f63e2f3114e7d0fe5ad2981a370982a3441416e0ad30df035384099c415a619ad314cde7f14b1f63ea38b852c8bcbdf31f2068a92f50df2889be66a5)
(k 7 12 0x8d2054a50d56b501853b35669115a92607f12ca71708746a1ab5528a53145592340d4352ad4f70712f2367fa9d2a4984f5292f14784a03354a44bd0e2032f584ce4911d45d23a88ff9d87fa1cb099c933921a7ac4477a66ab09b1fc9a434e2273358091b77a956aa3)))
(br 64
(br 86
(br 140
(k 6 8 0x8b2129d0d54e8d54dcf422cbe52884a749b9e9e44cd26bf12b49911545294f6064247d2b2a591a1c4452583888c36364c4f98183ec7e46a3)
(k 7 12 0x10ddb070d376c348da2f0512624c45e0b313d847d265f1c525839119196446c4f5a72b48e1a21aa541662263050a7699df0d1aa76c9672792364444962b5f22aef7f93d0f7252a3230b5a1cc6072912a4989ec0c4a60634d438dcc4f617b2ecce2a50c88c0cd30874a8ab2fcce0e253310a89ae532591c248ba464f4aaa7b338f816d36bc88238d553d9585194399c5d2398881cc450c879194399c264af9))
(br 106
(k 6 9 0x2124ec9427491a673184a5422e712dd3a45c795284e54b178193912a295371791c0448ce221cfa26cb6ab2591f49da424fd075f9c53b19)
(k 7 10 0x7120b0d2944c5465b9070ed98c24e288897123848fa7b92a540e72b55895a332f256cd46846aac45e7240e4a9d11a277353e53a7183855cbc4db347c94e95083ce5199a8ab7c90140e529d5bb14628a53888d1c509838a512e2987d83a35461944a53ac513148e5240d3148d0784a556eb5)))
(br 86
(k 7 11 0x11917428d338c9173fda6ed03da9d2a14516b702db683f9ee862548b5b9230f691c0c4b937078cb5481a462cc921a6819ecb3082a0729599268a1a69514f052b240e0a973f892a5c94c0c7d0b231a06a75187faac7ca9c7f9dea32ce668d06d5387f458379058f9fc9d92a45cccc20fed31173ec8c1fd168f88b37cce2a2472b2363e62e91cc420a7f69c344dc65daa5)
(k 7 10 0x1f53d0615b8fa4a43f45ce32516e2dce246c042c8b09846f3887116ca33ec6441c9b1039891f7ca9d6e48cd524b0716e55e0f334eb344a93a3e441d0d8dbb49d1039490740d237ca356ec513a41dda869110ed83cc50d4a83b46a40cfb191155366645d4d91c05aaa5))))
(br 124
(br 64
(br 86
(k 7 14 0xb0c5494929a0959296c31722e7f8ff55c4422f611298aa2f553889eccd175391797917a1bec558aba0a463fe230728645d267586f918aac248ba54a799c7c3fc87266ab888eb2a7338f881a8ceb28650d2a50d4f338b8ff26e47311da2a7312942fca3a9db4e245c4cd03a791331112a553c641c67614627a9891cc65225484ca56e26284ca5264450922d0e17e1e53a43ce55725)
(k 7 9 0x28c4860e5b891add07429172dc39a8b070b7309db1198a541cd564689ca9cab3d88d22e21d269d0ee484734a8f6ab8389d12a52c4aa165e4cc44cadfeab7e8419744a93a5114e29d2a464538fc669453b2919a58e5e24b3329c774e8fb4aaad6ec5))
(k 6 9 0x4654f47314a32b41ea715198a29429c7398bf57a046c26671f14b99a473156bfc266698087b9091d465fa135999c4a33f51a20246643073f54a9d1fa12a856291722e510a795846bfd2f99c455aab))
(br 106
(br 153
(k 7 11 0x1065d232872324266a7110e538d212c810b31284135876128d14e4ed2926b1727619cbf1fe2e81102446c2875188717d56b510e5591f2042065e8753af4538fea68663784193d3fcec8ad347e17d562731f26b151077e90730c650e11a3ca0c3789da37265350c35a636927a28d022a36d35c662ea5)
(k 7 11 0x16955cfd425270ce204ff51bec468ba17e8d9a88d408df0322e388713d917041afd470946c8c3f89d1742353b2397859d2c97bed03439271199fa4efb82af43f69e10b28c8c91c545590f197d841bf43ed06a31fa20d471908b07e388745f8de2941da62ea524e18c36a8e2e11f59a1d058585fc9c5f9111b54729818529e44e8a54dafc4a6922768136a8e46b5))
(br 94
(k 7 10 0x9d102a5217570a51029d2099c8b9ec4d4a58f9f626c99a962e6b06f26b1f4e8a7409565d0a5274ce3da1c8482ed0c4253a52d4df60e20de8321ea69d4a4ab99cbc8ba6652a120f61ed0e4922ede50cd315e85559094cc999c5ff07)
(k 7 10 0x6340a8c9a8e222e5b415299c90b0926f4cc8f8ada8e67357e843bfcab22f0583897bf498d7428eb37d1eb5188a344cd354167249d170a399cd5fa1450583899bf50726619823f399acce76a34083ba8d56a5))))))

set_option maxHeartbeats 0 in
theorem group10 : ClosedState 218 (0xc0800010200000000000000000000, 0x200000000000000000000000003f0a2200000000000000000000000) :=
(br 141
(br 92
(br 119
(k 6 9 0x1ff1f0997fcf42167a29a719f8338a6cd6873d4b93d267350f14ce6b4d19aed44c24a09da48d1709943d2e52d067b0d14e7d866a248788166a5e1329)
(br 105
(k 6 8 0x23f2125e8fc244f53223e9e99c3b8e22dd0e12ff21a4365e21307495fe42483a663ef120e94863435079e842a8a9da5ca5096318ea344a72da263f05)
(br 91
(k 6 8 0x2433158486a62b09dc759da48d323ae133d07da14da40d0552b44398b2a6271194fe194ee27c819fd0707)
(br 161
(k 6 10 0x3eced52483dbc3aa7c20b75539334fcfd1f0ad84a0a48d054a4839d61de47094e84bc24f1414fb909fc0ad94cd52309fbfa3f4713294bfe12595291a225e131f828284cd98c25da71)
(k 7 10 0x112672628f1da212ed978ed7fa3e8711f908ff2069f84dec908ad8287dd34ed20e75a747592ead0438a720d54ca509b612424a7789fc90a06344f18289b9491b6fe9f2629ecbc284da99cfe1227e7f112488ea9f2aea3917344edb7a3c68c7e0e63)))))
(br 104
(br 91
(k 7 11 0x21a9da0b3d51c434d63be52a3c8c76a3f0706b4289f3bd2f41c54778da2a5395291f838948ce812721450584a162a2d06d538d621aa92652120e4ca7739424ee415294091f14e6b1cd1b4b10220e399dd0a20c77a5e76a6641e3e852369a22af527f039d836a365331)
(br 102
(k 7 12 0x14921e2263e2257f4fd0f1293394f1f46899c3c32a8227c7c4ce2e82a3ce34314e98ab21054492692416523ee724cd3f27c99a848d11efb1492b62b0584cd40778f8b68943441a7e0ad30652351223f395242665b8ba3ce21c41da550aea52da24ee2069da9433a3506a92128a90327a9ac269a485323ec9ea2b098b84492c44cd481c8c1128d84a0652ef)
(k 6 12 0x8f4f4478369cc9727a27653033f85d0f594a7481cb4e24ec99c3d2546d0c267217d88d82cd482b4c0bb3d236122774747e1a2134d445297aaa49989ac267aef)))
(br 96
(k 7 9 0x10706d20e639a952485de1feef26a3348ba35df1511581c46628923e8a89ac844194f310ef98a424d9e8a1cc65a4ccaaa5b313c478c459af51374962e21c7f18d4e1dc811c447a344b84b789fe862921f7339cc548bc4418d4e7dca5dead)
(br 102
(br 68
(k 7 11 0x96de4a389a9d6b74920a86ce444ca731871a190f1db1f4d9170ff89a62ed29da63ed333b450c5ddf211a6594c64d8d3267355686d2ca6320aada491f1dea4c55ea1179cc554786875264428da32aca10f539df35a5d34aa943179e88ba05231428acd4a690e11e7129cef8bbb66309050dea98a0ca19a7138493251c87a624163e7acd4ff538a1a7a989311e33dadc2418cff3a9593fcdaa70ff7aa65df29)
(br 132
(k 7 10 0xff26a672869b1a6548a94d94138c3427e83328650ca438389b3bc77a46670ca46aa4949118fd0d2ef51021960e0ee851de53a1cda20b431c52ead0836991a1da2590d47389172471525d021a6778cd6b2acee414ab13176c5c769562062e410ed98c44da1b4a3a5c410da4c52f1120e4ba3cc6a1)
(k 7 11 0x9194d53d24838b220f255090786ce441d2386942991ea508fb136a71f669a4853c348f9de7f91729e8a4cd4747a86722dc9b106f50ed419c4a14cc848fa6256825d331f868a712f25e3e997ac444166a45ca73fdeb29)))
(k 6 9 0x1132114286ce4272ed84846c266227a8fc261aa904c4caed22a9ea9e1a3fc3ac8a9d74d9ec25075093116475a85aab7)))))
(br 125
(br 148
(k 7 11 0x812462068783194418eb2ca021b51568adc08d3885d2dcff32d0c2e93d3691aef8080ca5da6a5a235df010ba5492177cf5121fc2633f3fd4482d0c55491c962aef56b04969054e89325d5a27481ab440884d05267fd44fe1b4929239cbfc5683695b3f5398c2e95a7f9fe6a4c5231034cd12918cc52e5e757794b4e491c0d6eb9)
(br 144
(k 7 11 0x12f4f4a5a733321ab705b9df3d9b9fec105bbd5828382c93544b4491a6a24ddea19c8a0d2d3b928a1156d1143257684de2e4951e9b1feb711757dd641eae50d239f9fc2477d30512ef9e87f8c73516f4ea6e7f9fcb7091ce54244a2684bbe66cd09c9fe6a12f3f52c4e90d36ce5de274d114b395b84e94da594366c24a18635b8819ac1e66b9)
(br 146
(k 6 8 0xf3154242b4da869aa7fb3441ce27a88bcdc9dbfd5ac11f28b90922e27e86710793692e7f5690910999cd420c6399ade0eb9)
(br 138
(k 7 9 0x4cec3494244fe62d526e3fe66919f22bc45ce28f13a86a6e7f13a13343c8e6eef68ce448dea285aa4e498a470d13377841cdd333fb55a2b7091354832e832a3d1a08d77c042e99a4dcff46cc51223d4d2af317a9372728d3bd5ac1)
(k 7 11 0x20aef0c6eb1019c8ef9e9d70913d4d6024f54d3e613330ee51d3e7790d3561213b5cce4c1819093e6673121a26ab91fe54b06032d0c12e4ca7f8c17ca5a3e40e69f18e5ab98389c96e6ab446aa8ecd04f98e6a27d6e2250710ead13e9fd34feb98492d16e98b445bc045b92f3067525ea0a645bd368f0986c8c9c99a608c17c84fd733112d5cbe5da26ab927ac140c918a5bbd720ca7ccdcd560ce60317)))))
(br 117
(br 143
(k 7 13 0x2799c4362229c4352988a65ea45d294bc8ba22f514ead7cb347c8a94ddea2a4b525a36a9e02c110986a52529aa4d50e21c6aa6e634284fd1c86c44f260d372749da230d26a88ca51a06329e8b0111154a52f513a2061a4a67a2369b095a911272224e2a4c1d9ad1056ce6124260e3e43b49f092022473f0f2a092332a7c63849fe8645c8bc349cc042792e1fd0b096984eaca7694f013e66ab9)
(br 139
(k 7 11 0x13114244cf444ca48495b1139c9ac9ca9d03222f594b441f32f4e66e1a3071f33176844a5ef99e8f925ef594b34504a724294cd4a99eb040da56c26723b60e25f094144165f3141e6a262f94243fc1c84a0b394a5a6b9)
(br 145
(k 6 10 0x26428627e9b471a3295cc241734d0635cbb52984cc4948d18abd444494ce56a4a5a225247ad5824d4d34bcb75cc045c85bc25aa0d6a3ad6230d)
(br 137
(k 7 12 0x2bcb3111669830320a2b66b09135809a6b508d8494d2ae22d10d32bc515727fa3866d1686ed0d380887c066a3b55f88cb40cb35849da28e80a133568c84328d3448b32870320659d754e4e6120ea9ac04d35a8493350f68ca42e602172f9ae96a33438ae5da0e24f5a6b9848215154e66a54c04236b68788557c25a32f)
(br 131
(k 6 9 0x2bd010a166bb4172992d6023b5a223cab436232d09da5ecd68c54505721b49d4be021419e8a59cd43a3ae6124d4a5c54a1857cc6b93fd1da321)
(k 7 10 0x9eaccb53e42cd3f94c2450e5a8abd4948b70b794c25ab0d0655c82a4cb3f0a994c45a616a68c445ab0468cbe6a27a27532689db2116a4190a4b8b9264d13f860a3cb953cb68701115223012230d969111823462301126564b99ca22346a22d4a75bc365303))))))
(br 129
(br 77
(k 6 10 0x4944260e56ca72530998883c261a27a949b64acd08f11f0109fd1e230d968a0a7b0114e84c348896e2de973122b3b9482b8d68f10644abc51c6b88bbe461533fc5d234ec5aca44a51a972ce4ad1)
(br 157
(k 7 10 0x26a2356f3319a21d371c5727f2d44388accd0621e86cb4a0ca52516f153fb4498a02668ff5a86096f0f3fd4e2dc4056e406870f689352669f099ae662ff9296c2c9aa355723451a524a749492b341e31792ae66a6b)
(k 7 10 0x26229d5a2d4a780b042b6124354ecd26a4365291889ce54eb920a8b8b722aef918b748c77ccc5ba9c9394b44344a7878c14789f25224d4f0f5b894dd4a7778849f34d1d5171724cda2538d149ca4e3251aa4149f08931994929459a494c1252d14683aa4ab524acd1096a894c251792ae66a404cd1aab925244646d1778c122e94c94688b53366a8d2024a5aa4a5239c871334d192bbe966b)))
(br 137
(br 85
(k 6 9 0x4092e43caf3bd12d1045e6707213155088b88184b4d5a1a646c15a2cd26645c265fe776986b086c250a78a2497a5ddeb9)
(br 157
(k 7 11 0x869fd5318c38a7c329724189cabb05172f931a9c50889318408c67f5cbb444982b511f4bd0f1fe0234c1aa8720d670f82b4468a6683982304d14689f2345793e7ca3e7fccc3460e6ac3e6a6b04f54f010c65aa2e8920a45de2ad6090d1da891e27cab59a29ced5c88fce52f10f55e5e6ac15a25b)
(br 165
(k 7 11 0x20a8b9ff391a3074944958268892c3cff9aa343c64a579fed3094a42b925289345aa20ab910598929a9c34a2aa6d19c866c364aef0a98684986f0929c77b551210d84a52ef5685a94f011de5a857c062e890f98b94ead60882c24a73b456cd427331b5a46ef5c8152499cc04469ab052d682bbda25b)
(k 6 8 0x12945c5cbe50519a68a3412475808af4a5f33513d66a1a4ccd5267395c93343d0568bbc77a5e2bd0f918434a223ef196b34b51094159a1d65e92ae4c6d3))))
(br 105
(br 131
(k 5 8 0x47d9af11e3232021a2b72795e7fd2c84a4a0fe3bce4a95aa6ca4a4a202895a857d0c7fccd72ab)
(br 146
(k 7 12 0x15647c4dc8e1aef156a18a0a534b09790a973b8f8854562e1329c92eb91734b1665c8b925cec5aa6e470114b59a2a8b8b91734b0ad86cec36a6e46f11159da46266ab11a769725acee62ff091c5d72f9)
(br 134
(k 6 10 0x414949298f9152962f39024e2f931feb72128aa527535cbc167018f847e434916f293c4ff97844ad416a53809e24fcb376c7c76a2a52c5e733b1e20ea426b66b9785aa6e2323)
(br 128
(k 6 12 0x3b51f1a323033c3d661671f48e9b3b0359274b0d1598ed4493690867a5cee3e4c4b98b86885aa24d12dcec688d1ad9ac2a56a9b91ce49184a646b54d83fd0f98a255711)
(k 7 10 0x4549ea2a82c5d0f48c26ecd3f9562e4f99d84d9db099184a65ea1c142e62e4ed4ef9878b93b444512b57fcc40b978c26461a21d5732f3fc6895a2e4b7a68939cc26960b9539a24bcb7059d884b3422f2384ce419d9a15d6f4ff0691c45371f)))))
(k 6 8 0x98907a588d4cb0487886bbc76a125ba590d2649abb676b927647c9d1070d2768f93b297a88521a8d4d435d2c4367e4cd4b8f94387cec87a6e02d1)))))))

set_option maxHeartbeats 0 in
theorem group11 : ClosedState 218 (0xc0800100200000000000000000000, 0x200000000000000000000000003f0a2210000000000000000000000) :=
(br 118
(br 141
(br 120
(k 7 10 0x1dc8f2643aac6225632c68f0ea1d6c69f31cd43b93e21c9f0ea993888fa7cc7190c62e883cb487a5b195293e5389f21a8ca94eaa921a50c6d0db0925f0d988869dd1952827a7cc2a760eb723241d6e232432a71f5295a7f)
(br 152
(k 7 11 0x38c649dbf466bbc4aadc4cdfa11e4f11f33a186b21c9cc75337791f5e6764650927d9a890ef3d844a3a634396ea708124a9f2dc5e25c52c4ce241c6d1358393999d150e7f0d5244a10ee77a3a83d2c9e43441a670916f073990710238c259a75)
(br 140
(k 7 11 0x13f0511fa99a22657121d433d25e07f32c1ea73909ac1ede8792954e3f430fd1de1e97882d5483d4e3f3b0b713938a7c8f13e0eb634cc7e0e27309918d11a31f0e36152d1c25f0925e83758a3a5f099187f1575323e9f83d04276891d5025c49adb44fa835720a4cd541ed6e4e54a4153f6138839a44828ea9f294994e9391225b1062948e7eaa414e4754d5c1d5225089984d742c2fd99d650f3f)
(k 7 12 0x24b074342de0f0508f2743c9fd25838b786ce40f7613a8754962e13ea1955778a196b3fb0a042a6ea2a49738a441ed2377d05fe2dc9982877a4a27ec281245fb2912e5a8ea23f393bd325b852d6b0747d0d0449161e66d54aa9fa4e5131331fa188925ddf6140844a0e41e967325ca905bc7e536148841ca2b70ea995087b1064b9d71f1de5bc349a9525589d296755bc1e8309))))
(br 117
(br 143
(k 7 10 0x9f3347c939081a5a7299849c443df20c69380cd418ca68e27f1d53e5292f213074e526a91aa4b65e4b44cc3c97c268612e4ccec24c2459c0673192525c6020ca4aca5024b52226a8124449cc5f22969320e99928ada4d4213980a9494a329ca6676fd)
(br 145
(k 5 7 0x139272a91522d1534b07f4f917464f924a9cc052735099979190fe8ca5c48a82a96a9314667309)
(br 139
(k 7 10 0x4949ea6b090a948ac297a4a54427e97257eca494a764be6a24a9ab353a425614ec4fcd4e3190e2334718c963244733366b310a91fc2a5263fc1da218c495192a919549150225e9923c5290920d327f0d63fa7ce339)
(k 7 11 0xa089ed4e6a10d414d68624e5e1fe7609d1fe77614d43fddc4d6967392c1c54925218ad4a52f9a851e0e6acc5291194c9272f8494326b2f96c4c9d8912ae866a8848eaa913224e6b199781cd6f0112e598e3199688996e8ccbc89b56524649a92ea5c064b0f))))
(br 125
(br 165
(k 6 8 0x15a7b77cbc6ac4c4ec5b9ec9e07549ccd3f1d2262dc4fcc60f2513f9aa4a2a5f21f2931fa9a892bf49e7b9488929449c1c2fe023890d779ee7317)
(br 153
(k 6 10 0x4948094a4a5257ca63131f2988f9273317fc74a0a764e547504a24fc5484e9f7c8b72daa089123a62cd0bf448feb28a57eaa44ee0e98ce48613c3bd2257b3427d121c4873facaa913b83ce66b19)
(k 7 11 0x2531712383cb49ace48c883d848ccd59a4d497bbc97c652e4751320f19549190b38c74383c74838475266391cd67357125838a93362e4644659a548a916c5eee2dea3a5f19131564e610c7f0e2224ca3da4ca79c95317b08406ba5492529e72a2a531728e94c666b3f)))
(k 7 11 0x1010998cc255b9c9194f5e27b1192a63e9acec4f8a55487543d3d435df4b212999aa9a84be135725e3be870f21e9a82665f0943ddf5b3d85f8860f699296c32d0d62948c9aea62a5670f0cd8ca6a47d0735553339d8abcb50f1f2839533304bc1e5a778b42a66709143878f919a54c1e67355582da4d251261324f3dd0c13e49c1c84b54b61ff2d35556a92126abbe9713))))
(br 128
(br 125
(br 140
(k 6 10 0x4e51727290cec2df5790cbc6094b3326a8287b5d5aa4bd3952cfc5bac643d7494842cbdf22733552cb42c62049343cfdaa08590d654afd206aea0a27cb77c8eb13f234a4f913f054c89ace54a9d)
(br 126
(k 6 8 0x912fc40a5e9da26530d137b2a6a29f294c94b2114d14f3f9a889112934c86d10352d3f9aa250213e3fced4b17)
(k 7 15 0x14b2d45c8bb4482a4a9d1234c8653452625c8552c8496a827c8216470d6ad441d512029d337f87b25d274d4c94b2f908206734b8b86aa1646ef1f250e52a924a1aa4cc26463e49bc142760b3990adc48539529132265d969232476d0fe485235babc3fa9e299a28322690cccfa53c9ccb4225aa52d34da1418ba95253bc91add3b35)))
(br 117
(br 76
(k 7 11 0x4ed064b0710a4b5432ea1a39c3c3b94210b0f32c8c48d5e49448e4a858789cc8c2753fa5a732904e8ba7724e97418fb4c4e4b3484598a747e6f5d3e93b4bc5bca65a15eb74ec641219dc7e9a2ba5d2768124d0394bf44e939898a0c95218394d4953b13b90d0e1e3e4408d349ca5418f941614892ba4ec66467f)
(k 7 11 0x754ec494ea43d26ab25e4d53b2de724de4a7e81e6474d1095bcbc5ab0447e964d4b7464e62329327ab781c94eb2911f107413e887add4ef913a908b787894c3e8234d6a53c145f67655883ade0a07f9ca0c8ca3f07a096a46423e519d9fda2a5))
(br 129
(br 157
(k 6 9 0x751253aadc3ebe48c87eca6fa10b192fafd35a6427a7d5b929465122148cbf4d60ba40a1cfed51525b826e8315a14fe27b19233597ea944385b21cea4e94e3543fa9454d2c6a8b552cf6fb35)
(k 7 9 0x3f4918eb710754f9272914abe9234a5de43c52c5dfa45c45cfa939a89cc8d29049c3e528bbf6966b25a2dc83cd64a2bcef15e778de462dd35212ef3f65210e26b254e9fc9abf62e48c4f646d524af90b3c967e2129991d044389d8bcd6d624a8ba7c8b8d5266530f12343c7594bbe967b))
(br 105
(k 7 11 0x344b5a467b25223eb382cec8f9399184e6535b1a2b5d0cf647d1723e579ee969312e7c8f220a495f27d498fd2727ecd48b890a5b7d43e0f053e5121f24b60b07494eaab12542a3e89925127399192323e7f95c7f88925e3e93a5825cfa15d0a9304950f2ed3521839d44b93910f96a534d1fe84c84ee89558b1c7c7ea040653ba7672ff23eb58ff47e9693075a097d41cda194f10ef394ec8cf699)
(k 7 12 0x16c8c9de7b07b5ba744285aaa676a59d42653d77856e1f3d13242b456e4ee326b12f4eca6a0e7caae6613aff43c52d44081296fb3999cd42faa59c8a59a9ac5090f528a7275f20a79dd5cb5c3e8643e6a7b3f93d4b47f2135743c14a85688898786aa153999cec45c9f9993331aae3214b4d4a455c5b52cec4cd023fd4a3fd2629b3314b43e6b073aaad5313)))))
(br 143
(br 117
(k 7 11 0x908d145e32a515b2428ca7682990ea24a7549893274435261fd3b4109da186d69ca53254440aa51911740a9c54a32936ac2424e6a26b172a22d6767b117a887d2d67681090a7b1740a9c936a85aa771752849c84196429d12630512d510d494ba434a74092549ca532fd13a135929fa9d3e87e9238c97406d8cbf512814c89945d4a45d2f494bc85754bf526f9)
(br 141
(k 7 10 0x1acd14a4a3a6a84c144c56a4c61268b54908f15a834c5b82ceda2a51fa3fdde51cff319494f83a9f442a1efd3da649493f828fd4d4ff0dab71317f88718dfa82a043f67e2526d2b549779edaa25c3f56e7fb043f477add824b9ac3f4ef408ef7f9ed32a71070b7226125aa7e0a0ff27d126b0ca09f077f9ed32504a09414c96b21077a09353bd6a20f414cbc477b454a9d)
(br 105
(k 7 11 0x26612f13f5051297e883a65e24a50928a84bc513829ec538598ff44d4d232b94a1f43ea756e4143bbfd26255051d482cfc24d233fd325ba745aa0a4c8b3788215fa993ba24f74b105539233fc485fa894c88c9a27f22e258f12d49933a254b3b)
(k 7 10 0x7b08c953339ecec1f24b549df4b13e27dde3e5092656e9d1357c89ac849a952f99d87786abbcf75b1ab3b878931257c8ad829ec538a7434f13e4b6a92126a84cce453b54d63c4d14243ea649ca749c88143daaa73dbbe9713))))
(br 148
(br 73
(br 125
(k 7 10 0x113232849cc3e6262563a1952d10ead3f632a91234f9392a62eeb22624aa1953134f9352a292bf4a98bd2c18333af87ed2e2e4cd393f68e23ac13e43bc8e5389d48c4c568ad3893b17a1c0c435526a9196087f98256d0df245c1ee1286afc50606ad4664b3f)
(br 117
(k 6 8 0x1de130f10997c5c35646122d5878a8bf62f0d14f84a1e296fd8b8b74d4fd81c943f62e9193581c644e5259a84bceb093e5524be3313)
(k 7 11 0x8925ddf130d54e5259a93f43d177ec0c0cd84a1eef899594c48ea8f131fb770ef3b95a689648bcd4264d13f9df09819ec8e8d1a19fa4e4fd8687b4d4609f22bcf6b722e43cb622e9f3dbf64a43492a1b2345da64943fe063453e34468c74af2fcff3dd0c346064faa6274b13287a2e414ff1de7fa5c54be626ab)))
(br 83
(k 7 11 0x414d33bd1924a25e324364260bf43f63646c89818897d8fd1df133ac31c6c44a32fb2ed1c195fa43dde10e32304eb3a91910981cf44bc348c93932bf4da810f6435139d8897d8ef24afd8dbfc8d8f64147ec6cfb1ecba3ec3be268d9ee8e3f4fb10f335127b9ab544edfe3ac319d71b3991b06d3a9fd3a1192132587bacfb2321958275c6d32b7)
(k 7 14 0x13940c52dff332369c83ac6d3989a4b35242b08ff2191b3eceb48cff848f91d6a220b611f7213466a7f0f926afb9287dc163719272246758dbbc9093b829037cbf47e8898d8fd758eb1a68c9fb1b3ec3ec69bacfe5da391b3ec7ecec194ae4f4a27b7f93949477d2ca1c2646992363e4690e220691929d4fa1192890332bac75c6d3240c40cfef92073b48c8c9edf6b7)))
(br 83
(br 153
(k 7 9 0x3ed82931822de3a81021662ff0634088943bf63608998c745686344c240c681b190f197db5440cff599036087fb04319826b8d848632c10fd464ca897da6443c7f3295a46676103191352a46a9307f8caddf6f9)
(k 7 10 0x13b45c5bc6bada961de8cc14ff6a91746487a96ef13b8c8636995b52dde6b4cc4c4b5de8c8c17e92652c9dadcb63bc3a89cc760a1fe76b70fd96a4a3be3a993dc0c878afa3c40abe2e24a7f20b0f5b88bc64fd6abac9d8c12063a4660a2330526290bf452d2f8e840a5e42ff6a8d118c68d3431a5c7e8ba58c5dac8fd4156ec11a24b9826b0fd3bd021df397f9ed331b))
(k 7 11 0xfb27a92bc47dc643c49293e51919667523a898ff05bacde31d928fd8c8a3c1d2316e6b8d8b0923090d63fd238d88977c843451991c744851983d05f699113789fa4ec16e9abc60e7ec6c8d9defb90903242fd1fb1b26aa0bee32a50b73e87d16e7634c34cb778c947e94a4cc64d624a56d0c929fc144cab70b7279354fc65f6f9))))))

set_option maxHeartbeats 0 in
theorem group12 : ClosedState 218 (0xc0801000200000000000000000000, 0x200000000000000000000000003f0a2310000000000000000000000) :=
(br 128
(br 125
(br 148
(k 6 8 0x51d331fa6b27aa71529315225c7eaa6ee430861748dac8194eafd235222dc19a06933ed8445dde7ea8e7f92d2a48d0558bbf5274b)
(k 7 10 0x44c469325d05f965f23ad4b82a4c82853975234c8918b51a0ef2e96f0507d236c2f932cdc51505499214649122e9bc554a8f099a69217c85d1f4b0a968d0efa6a962a2872d4549da5b2182bfc1fe26224a51745856e7d2c2266efa5a362a48ca58b89fa676314a4696e32d5))
(br 117
(k 7 10 0x43c45050ae9928e97c4c88a6b1f1472267f47d1a4bc7f1f31f4c854a321f48b7ca0a8d12f47df282a64cb372269187514526344b55287d11235ad488a6ad146a3c89a3e6896a14e910a19945a955b91912a51498651f496d0c32a5b1908cc44938fbf5320d63e994d1584a1d2c52e1e3449189cd4a596660c934f94b2cc8b2b88b32c7d1b29)
(br 129
(br 148
(k 6 8 0x1ac8ba27612265a8fb3528e1d56e1689cc4e6b3b11a778997e87791a794485f93f353a94e14e45a247d22f432628bbf5274b)
(k 7 11 0xf94d41ac2dd16598889f2fdf22dc1f28c9ad168d9a994ac8a6d2d4a21e8bd2c2326b24cfaa59abc424c6b2943ebe6960eaa545a3c9e82c96b23a49234c8598c828f3b2d917330efa5c8c087999f62b3544859132464b223697230598ccec22e9a2448d2247d9dcd4d64944cc8c43cd526d5))
(br 137
(br 70
(k 7 10 0x4d4aba1e45c68d0d35ad9ec5f896ad4d1b08d12d61e1536147d3599cec5a93220f353e88716a47da28b96c5753268a2e7b448d14987f8ff9ca645a9a33535d2c265e252dfe47c7524d528c8508fad50faff2661ae7252c9e549966a8b)
(k 7 9 0x1051165a9b4359054497422498aa5165a9d45085d4a8a5a9c78a2cea465353ea4c224f61267d0fa7f9a84d1f422c7b3ea8632d511911ea945d165a8d5688479f2710d59d9fca93ea94535e2a18878a543e767b22e321755299))
(k 6 10 0xd514b4696c889aa235a2575114c9ec255aa1a35b23e26735b3ab33b2534b4682e9651f1df4b4c9aca58d5276a5cccfa444d5287295a95b47d4b13b4b6baa59ed3275)))))
(br 83
(br 76
(br 143
(k 6 8 0x7b1197a87f142444ca4f7ebac7fa0a445ea44488a52fd19b059f8b2c647ecfc9e252fd3fc97c448883f5b9ac0fdfe889eddf1b)
(k 7 10 0x464ef23303232164ea1d4d71b1ea2bd3f46c596c6d58cbec07b89a36ef6894f0ef81b464a1f67d10f759f659e36438cca48c8ef3d88b9fc40bbc8c905779ae262071d08994a6e7ac5c8bc8435529b1a43197d93f1fb2f07d8c87d77919242597ea0427efba18753d5fa4148790e323d5de5d0fe3bc6688cd61412cbf50539ade373d))
(br 106
(k 7 10 0x894bd2903aa2d1f04d98c5512ff1173d8174cd3da25de2f7158cc14224fe8c82a5218883aa8aa98cc7dfaeb26241454a52fd9e9056887ecc48fa92266fd988fd9ea1c9a9fa22dde7b4493d1424b8651d552fd10644c16331b2520eaa14e4208fb299e905475330813f9df1513d8e8932062b394a5122847d08124d123e90cb1a661033b8a96632fb)
(br 91
(k 6 12 0xa1129445159887cc564a652228a88194b442969dca61f3d2771908ca4b2987bac829027f91994bec4f4d14660a4553d23b3b1a28cc144f4ca8c91d68ca5021520ba9594cf488bd45087348c64eb1b)
(k 7 11 0x3c47b11f5b1128a86b8ed2c4f4ad9a9297ec9445c64829293d89ca530515af908fad98e6a1fe8b54821e8123e6b6b8cc4c0da57c5d1e2061e8f91907d8c9e652eb0810c6755151e1338eaa5fe0da9e886891faad0b647c6652fb))))
(br 138
(br 73
(k 7 10 0x8b346b7292970705a4a51b254641ac8cc94fa233056884accc46abb4b11d3e5528cbc4819fe82b54a3ac29a856a347faa6972945c4caf931a39199994b8b831c8c54d2cb9a473f0ea1d450d356e4c4a5236bf337f93911a893447d0ea82c65aa08fa3a962b67f510952251a234fa13992a355b5f04392c6652fb)
(br 63
(k 7 12 0x355259d9f41ecabcee0ad1133bd95b3d899a629cbfc3abe468c16d62beff1297c8597fd5d0f9da2c1c4875284a9422955a2b51a8b0a1b292a23495929f5fe2dc5bc444ecf23bc9520c7d999a28ba95ea465170a58cb460b1b0509547d6a91b52899b5422c663da942dcfa2948d568b6c222432a04b2fb)
(k 7 11 0xef2a4ad1317fccc3be961ac8ccce6b03111779525683be627599c6c66b449a9de81c5c415defb10389898bfc68c0cfb549311d53d0fb46e62415599e97440d164c5f6cd16d688f19e9f5de2670319a40cfa8b07dac9023bc8121bee32d51fe1df3581881c4cef999312631b8b8ad4a482a521753b29cc5f68d)))
(br 143
(k 7 11 0x828279d5058d9d68b276409072370566b447f887c1499bfe2620a77ad482b463616a8bbf5d68d27a9a8b516a4662eeb7e87b07b98ad5fe2350f1a31b82b547790f3fcf643c43cf68d2b64f91643cf6ef898fd20aa3974778ea811deff11a7ea861ecfb118d88cbd4948a4ca622fd75a648ea5252dfe2350f8282b51a54d2df23f47ea044a83da55fb29355d693)
(k 7 11 0xb0c746897e45ec29acc42261e475a215e5fa722553f1d92d2c2fe067c87b0f6f9416c20bf458f7039a9250ad3e905688d13dd0c4493345d25569a28d1fea9a5c4c689498c9354648cbe4fd9288d445190fa4abe50589bac40d7e20690d0da256854bac8613923e4a8d224d124a89ab4399d62bc8f819199f9f6c212b314952f4847e8d13893d3452a17e56a34fd92c5c579222b5fe2fc913fd1a54c4e96fb)))))

set_option maxHeartbeats 0 in
theorem group13 : ClosedState 218 (0xc0800000200000000000000000000, 0x200000000000000000000000003f0a3310000000000000000000000) :=
(br 104
(br 118
(br 89
(k 7 10 0x4be9626677052724696e2649da284ea66770143c4e94a469294349d8f85488915d1b0d0993891a9d83bac1332587967099469534b8384e8ae7b2a287a6c4c8af43de26a93b6d23e94a1a2343ba653a29420a65ab3b80c8c43894a753e3c4d309d42c654a23e57464356d2355e2894a51a25a1ad3e29e1e8fa3478b4c29c2ea750b194c839a3475a1ca726a4063e5f95d5313)
(br 91
(k 7 10 0x1e286c7c24286d2e5e14b1941c3bc2da9a836aa531599bec139ada961a27d2f15c216de7f7d87352d5b2541e67e7b2331521a27e32a58288c895a0c3c17c7c1e52a4e5326b071b68a1928a94a9fe0f1b)
(k 7 12 0xd3052cbe0a1fc4ec660f1325e294999cbec2945491a52c7c0d2a94642b89d9da34a228a8d3189aa24a195d570775891d25191573189538919529352151b2f22e8c9498ab548088c94494a2e8d27ce2204464a28b9c54b3922e55a1a948fea97d820af1a4a943eceb22e7ba19fc4847f4493b351261e26aa154a0ab83ccc83c553b1911f2965a404fb99a347894a4689aa228955aa626bf)))
(br 128
(br 91
(k 6 9 0x454ad87f9dc7c22cab99c1c52909458f62cc88a525a9ed4e41c7b49c0c2147f4854a4dc6acce2afb094b4d2a166d510a2cd354a4a44291af1435322bc7b2526abed2723)
(br 89
(br 78
(k 6 9 0x27c2253626c2c87128c6676a51094492f1b4b248c8fa2c84c94a24e51923e92a32d5149358f7359d9192245994a348c8d32e91934c698a2338ae1246d19c57bc9ee4699)
(k 7 9 0x4a6124a4b23ca344d8f1136d53482c8a2d58ca940d591a36a24a4f114a47d2f91b56324e48fbc5a6990271a7114c84dce426e1a575290f15c0f71fa8a1e734687b2469b123a891347e7687a35aa8910347c36c4442975321ab2f06ad9676a587b1fc7c6ac3d1aa7))
(br 95
(br 70
(k 6 10 0x13ca92747f9d90745c4c48e7e46666214a997852d348ca2f3f14a4ea53239cbec4e69a29a55cbc97a3e8cc1d259a83fd36224951994bac22f4d9c82262f511174ec65aa45d4d88a5303)
(k 7 10 0x1565d4144bc41e261c49b919d7354ea041ed124a9231dc7f26d3ad509f7d9d6819171fca915719b38a90f63553981c5c97c14aba889b0591c4ef192724d87754a244d8428e24d89b2ca76326b13a207776a8519c9fe76a5))
(k 7 12 0xab0bb051de4cc9cca5a64d4779ac7f4fa0483a4a1c48b87d4b67259289394490782825f1347e77391d60b37da187b1c5a7259483be06792a410e7d3d61e8988a34819034b83fc5c26cfe44c0e7e2041e4b68d1369d276408f68991b543893622e9b3588b9c552152829c445c7709d9da2e719ace444de248e06d544512a5))))
(br 78
(br 89
(k 6 9 0x9f21e3d63e6985138878a073b8ca9423b03a6840e731d08581c66762123f1e2518f88fa1ef13d48784b233235fc0e528d28e1749f4690f41da621ef115e42c0e3299)
(br 95
(k 7 11 0x41e2e931fc9b2468fc6445cab83a3e3ac8dbec9d91749957078acd4a19263f9363ed038cca44662a8987f2331524e061267f14748e27197db5444840e73154d8fb10345e731d47c3ed039cc54e2055cd63675c1c558ab99bec21667038ca9440e3a48c8e9b43ece689848b2944166768bc0e32424f58f8819f640e466d0cd81a2413f258489181bae528d)
(k 7 12 0x115272226671d1ea8191240e2a91ca41cc839ae660d68994a64464e222e898aa940ab84cd448c89848928a3231ea898ea341df1d44a46d510344e722725990a96660eb8ea343ae12d5242a48f59ca963e3d4ab0fed5075a4709388fb43c97c7443672f54488f0da9b2ca3652b5)))
(br 83
(br 91
(k 6 9 0x78a2a7f094cee0b0f09194882cf482ca67e1aa1fd3f82cf44682ebbd2b293d881355058ac6c598b62648ea324fe37059e83fa37050f64aa062a102951228a8934ee7e6d2cc46d25779025a9ee5303)
(k 7 11 0x3da6444a26425d6444898d81c51125a2666414789eb1b12f43c8778c4c1ee3e479258791b45deaeb40e521e28911243d0594a349ea0416c81235123c4f71311a1ee3eeb6aad4758f644d0317440cf675c453221f03206355254d51187ca442505a39059a8eb88c7d1ab3))
(br 73
(k 6 9 0x2ac40d4b40903224694a8894cca4265e252e0a2971f48d033ee2a48c3da970311599a46fb94adc82882919529aafb1ab030a58cc4e2a40d1322626289a2e06073a5a07437da5652bf)
(br 68
(k 7 11 0x34d1ea509ac747d6a9770fb9a9fc4351b819f678aa4416063ee2e9b52afc1367b2a5aa3c478b554ab3039bac78a851a2d65d48c3dc453220a57272f152887bc5056a9351293c6732326a9493b9ca0482c44b4a722a63634ca98688d9ede2a523a43de228713829ded55a9071298dbc427c810f6a516c89c4489816e76a5234f7358dc157f1f)
(k 6 10 0x254a5082c6442a761c62ea952afc41441a72a114a435293d662a92122a4ba958d8a10ba950836a8953d854b54a54163685819190a26909ba0daaa9272a1255f6b7)))))))
(br 102
(br 91
(k 7 11 0x84a74498fb252f54ebe48392640c94c6d4e1078cc6dda274931ea40ceb3ee32a77ca444cd37459d61c531205f6445093ed267684a8718c9443fa22eb10f759f6f953aa446e3e20428c24146132120ef19e84e9c5292343b60ef114e949db11928919d7298691f1f275ca5ea1d6a73d47c922908889f2a724c288fb7ca748e3b55e7d23e1f64fe3647769c63299)
(br 95
(br 118
(k 6 10 0x1114f52af912a455d6898931fc52c65e2891128884688d55c4e120a3c95f64553389a34355f6931257da26ab8ca849e94245d292ae32a9)
(k 7 11 0x46aa4415254466e6aa841d620c7146bd5f208d7a8718cbe5221169291f0e3153ae328d50a7407f89ab47da86957c91911989be522028a3612414d58cc55429311a3c49a4a533899191f2a9354934587b1526a91949a2c3562a94c0c226a146c6e124240936a91b1314aa98c88d848717cc55f689))
(k 7 11 0x1231094abb420f3d4a89d7a85156be4468f6459191da8d7d85b1eda626efb1a646c4e728384f89549ca422d0789bb5e2891f23ed123e4fb206145273d539230f54aa4c819f244cf6a725e89948f15d525109899f683a5423251909e28976a6455a12224991aa7b5390508182cdc3ea0b1910353c44d52ae2a212d311a264c642499354f62325755c4c4e93255beddaa1)))
(br 95
(br 84
(br 118
(k 7 9 0x4543195688c7497a869dc644689dc05024e53b86831e0c9f94c7c284949c6324651780bec7d91f3ed3e444869ff0152c8c8c9194254280a224bca59d657529172223c5f22498c889d53e4d480cb442501a6ccc9694d99c455713)
(k 7 15 0x631f32984bac9990d759098da7c3c56a8ba948d83ecd51d408714f5f24c6224a47d8899f666813e511558889f4fb5287cc5c4a4637587cc4d570927239bed1a22c83a46eb0fb1b3ec8d9d67d805098e73377584b8dc248dc5cfb28a343a8753e5f646c4b8ba94ff150fb52875ad439bed1a1f68d09b3ee2ea53f85b26cab20e8887f818811574941dd68b13e46888a254ab5071999337ebeceb01))
(br 90
(k 7 11 0x4d4e27341ca89674ee6b390eafd2b298c4489881155f644d234fc44df7333993520606d50fd27889d45171fe25b3527cee721d606a51da1fa7b808ed07581c056ea116e2030314b1b4087b0fe8191f8da9512f1)
(br 106
(br 80
(k 7 9 0x22e89207153b48da06f11f68f89fbedda46c458933ec0c3a8764ea4a1149d89bee2b19131768226668b3b476c662610249a2e064653909d28c54a4917a59239f9ec8b8759f935819190eb23a491999a25f701)
(k 7 11 0x15a48d1592a740d73b3ec8ba0a812acd22069b0a2fb11a9f2047daae1244c8c8fe1989e9db199dbed4a12644bec48d152248a8ddf6455169d48c0429422d3b098c9194a5018188c94a8914a495198aa7636f1))
(br 120
(k 5 6 0x262ed24c529fc8aa5255d3376929819112963719)
(k 7 11 0x82c648d8a92981a4c8a88aa4e0a15982c551a28a4995713768fb2ac8aa3423489a4e2b0511e498899f556ed8c88aa24ed1daab2069388a8444c89ce47d8e2286a89b5022472544d23034988491b133ae3e07f40c4c8b9fa1fa8928638a049f4b08d2788b9d67140ce5da10247d1228444e6e813f8fb23e9ba0491a8a343ae3e0ed75cbe273526e91a2692c662af9)))))
(br 91
(k 7 11 0x404a5a72a108b59a0e48dd61c48da849e91f46e1a43d1f3ae028c9d5da048e130d4a61e116777fa55263ac9dc349dca51f46d4ea92063b4a53c826c8b206953c64a3ed0380a75221f6a714e29cb30d0eb538b33adda955481da7b8da06f107d4994e76c443e9230fb1581891a0699c55f70108dc7c4ee470120a4cd4181c54fa0c6a3c6d4e0eb7ec6dda4e55f26691bbd2f7dc6542d5)
(br 84
(k 6 7 0x29c47dd691912ed10d768f553c445388d448468eb35838a70eba28eb3e9d4988753e8eb46a262301)
(k 7 11 0x8106b4abb476ce5110fd888ff445daa103ac448ba52546228d4484490d1f083514c88b93583a24275298f9419289d4160e99047e52fd44907495323da588bbb441efa810d6409171acb24457d074318f6492268ba3f3b27a34a1136275661172091f8893d12234ed27444bac448fe9b09e6b91a667301))))))

set_option maxHeartbeats 0 in
theorem group14 : ClosedState 218 (0xc0a00010000000000000000000000, 0x200000000000000000000000003f0a2200200000000000000000000) :=
(br 91
(br 65
(br 141
(k 6 9 0x20a90a533d12ad109f68a944a8ca20a50c267a4a495435a31527a344ed4a5fe4fd3b4a4a6cf6073126a504ea27f03a6a0a2d66b42d3307)
(k 7 12 0x166ff087be533010f231c1c3c8a5087cbd25aec545214f0d25f1f8290543c1fd0a54bfc3fc0e6213915d4fc962aff40c94a3f050d1598952362b01103539317687f1528d68c34b73b1397f8652e5114e63e132329ac398cb5d9288d25476a461a127485a30d528ff12a81ca494a430d8a854cfe994ce0f0b))
(br 73
(k 7 10 0xd10858795e9915f331058f9457f90515e9983d2c3fc689b468946521b5324a494c362a0ee9911f3bc160f0b20a848769326580893bb50986831c2490a660eeb0f9769a2434c640ebe4851113a25b0f5cbe53207f689b42e61ef99484a61aa713194b44839297585f5390768ae60b2b)
(br 63
(br 53
(k 6 9 0x46d2b8288fc2e52a70595ca749ba4220ef91238697309a690b17284c6c345727ccae0a4c52557484c54f194a543c6467c86d8f8eb808732b49583875c145cbe65699)
(br 57
(k 6 9 0x68a9c53915495311da842744e9b6922fae42867a8a95383c2c868995c92341c3691b3150bac5386d0be912757208dc44db033b49293276be5432b)
(k 7 11 0x751443e51b4a4ca7882ca349186a9c4eae47588ac0c86bc6763c6523ad3114b1f14b2b82ab44a5232771fc58b5ad91527a8a8bf3b9292329491bae860de68ae498ca42f9d7098d882ae5291152ea46f995a54454b60ec78c8c5089bc252b1513f81cc44844aa6477078d88aa544a96c5452a0be959f93e56212ad212369daa12464263683a55d663)))
(br 59
(k 6 10 0x23f3f49cb73b22a40d099291f869030a2ff98c6c8ac2c1330b4edfe4950178a1a21e6f2841b50f35a65724ec202a99d96c4e9aca7a963fe661c4da4452587c2d1a4a50d132b940421b259d96d22b3)
(k 7 13 0xd69912b85a84569a2949e217ca58685ccad224a87ca44c6345013c42fc347921a855984065284a343c4eb40494c2d1a7923e3a8f14360a4152a2364121e85ae53285358424da750d1194da75a642177540459c34ca4145ca530d95a44e6a7286489432055a10a3b50d2a1e23ae1a855985992a3ca444150178a1a758788bf5b1d63b8da14c642c68c6c7586548acc8d9d640a84e69f)))))
(br 86
(br 132
(br 75
(k 7 12 0x1432a9dc978bdaca86790ab46e7a1ff25858ab448949299ed2c82cc4f22e54b26c89aac5cc6ed223e23f4324b6fa5905989e68a6d05f495562ad1b42d7291136859432f6367f04bcbeab5e8919fd2f47d72eb)
(k 7 11 0x2f51aab0b635a9c17b1b44a7c1b59a9b10542c6b24d4e2366d1574ccbd8d96ceb4f89324a66a7c99a1e7755a141b481538ff2ac184ee9b5ea441125b5e8893accd5391b4dcef081a84db2509199cda83b35367f))
(br 148
(k 7 12 0x1ff4346c810be44aac0b66f44a9cb322a46cee9d09d26556335362253e20488a0b314542e4de89539e447d1b3b89929d253c868a4b6914e8917953881d2e4a79368b92262adde991113ca9c40e1b2548a5c3680db0d92ced2b42c5392e3f24a67ab92b20a339054ba6e8640c858b91be06a70bd818b69f1e25ea6e367f)
(br 136
(k 7 11 0x136558ff4547fc7d2e791053ca141b53e2ad1229c8b9329b3f883a6d222ac890fe48a652ec520a488829fd2e27c92a5cd20da630f131a5c8d8812da7c47e2e47e0a9b075a5da2538978aa1624666ab3c85586b47d0b4b9e47f9fd32cd)
(br 120
(k 7 10 0x7f2443f87f4bce429d2e4bd41525228a8914e64a791228923e1dc29d12852269ca0e7f9692345c44a3697a9e1a20f4d92b3447e1a8291f14d35cb532274455364a43417e7a16e3f05539054343bc1d56b9)
(k 7 11 0xa703fd7d4747d4f0512e59a1624b070b37fcc4256973cd244083bacd0a1fecd3f87f2c84fccceb3cce62a50441e8279097a0ae47fa0e3fcc541eae3fd07a281e52f0775ce61a33459a641e52eb90975ccc43680c52eb93f92f13f1b3cd260ad1)))))
(br 76
(br 146
(br 131
(k 6 10 0x30ae47fc6c3fd8a6b2030b0d61149385abc68a560793790eff85acc879fe49893578b34b89f8cda296a99d6d4143ceeab081c44da2358a5e9093c59a9b)
(br 124
(k 6 10 0x29c89a229724c3b887979135393d57844cdeb925eb30935cabe963144be268bae6566b0852358aab1174257a9b)
(k 7 11 0x55937011564dbfc3f86785868c6d3e1726b1429f202a58abc06064057a669e29b36c8c2970112f52d73093fcd624227a6b30bfd098d8c5242b94045cc25562f446e425592330b1480ae616970ff425421c50b26e022fa42d0f4e4f30112988c0ca2a061be1e25e4211185a148eff68884bc4558d122c041f8872be3ad261655bfd72b3)))
(br 131
(br 158
(k 6 8 0x46d56b913b05055ae65af90ab9789b8f87faac9b8dc244d956156b978855be44a8ab5cd05ff2125a26cab9081d5730b26e4701)
(br 150
(k 6 10 0x126505fe3fe22c50d675a3655b444d8c649a167890b2469b7f8ff22249c3d57011265052e8d90512e49c06160a398d0b4b9272112e49c05d625c42d5e731dd56b9)
(k 7 10 0x29a25c9b24e971f09b7fa9b2317a406730511b2ac95a48a09232f68b6d5c8a5a671f48e030918a2d4da565452d455b151a12e55b44c566c442ac975c8d10f1b0ae45592f012e83fcfe9b2bc4dd2c41a82a1a5d7a34424dd615e7585aa2b94e8318d747111758d71f42c44abcab26d9b21)))
(br 141
(k 7 10 0x3ac75d8482b442e656689124150975a9c416567583bb14b544aac4490f958eb14319d2da99059da263e9b129a48ed28eb9172d11217fb16262f4b91fec520ad10ce3e3450395a5c8287fa0a84a6cab44890a6e460b982a127f2522e6126d4852f3d)
(k 7 12 0x51cff89be44a92b53c77a4cff2564e627470d71f0924ae1f3d5c85c9ac49aada3050eb8f875c7c7595689a4913226ab9ec241d6859cdda40cff66850bac8980843eb21cc79a2a34879fe34897a29b4918ff4b9d6cd6889b10aab1562ae2621eab95be47fa5625aff8592155a5d8b11))))
(br 66
(br 131
(k 7 11 0x31ae45f57210b31ae4da3e4b948c945c8b9368b975b441ff578d831ae5d70912a3453a335e213992875a4da28bb161a495330953191728f05498ec42517434c645d26eb09698d1780c2d72af133212eb0df0b5c86d27482cac36c2c47e1aeb68acc0f936923252984aa2e92be47ca2e1e26d2450f92ae4c2224cd117579fe87ae612ab)
(br 141
(k 7 11 0x78ae478bb4286b978c945c8da75b441b572224d11df3d24450d727fab831ae5d7091394489294c45e1aed62818c8776a2ec5888a1143a6a2e89082bd8484496c88a13333ac779fec568a7c92a1a6688b9dac5888cd8484bbc44b897224ef095caac509a244882bae721da6d25c2593d56d312da26123ac3ace6a91e58a3bd0521a434daf10eba3c2572a7)
(k 6 9 0x369cc4490bab893c05d70d08785bfc4e61a213255092b42ceb68b3453891142731a2931524ddf2a71f2979588aaa424ce489858971132c333328ed28487a9e56494eef904f9de5376a2556c5)))
(k 7 11 0x86a549d12a1fd479591741616731d64ce168322e20a9d5ca4c5e94a5490b08d859dd3ab31723e4cd1f2b99285cc1428f215060b1b07f9b51a0fe8724ce66b095a3f0da0a22eb688cd46ceb84a5c8fa1292880c5c7cc957a424a6a1b110ff98a4b470774fdfe4ec056a9b)))))

set_option maxHeartbeats 0 in
theorem group15 : ClosedState 218 (0xc0a00100000000000000000000000, 0x200000000000000000000000003f0a2210200000000000000000000) :=
(br 76
(br 128
(br 131
(k 7 10 0x495232729195f5b20a578ae48d1fa0d2c4b6ca0fe3da845b95e4bcb69a16796a56820b78fcb60b0b1659093916f2da6a821270f12e1ec860aeb121504ba2fa49c941fa8f2d4852a2fa4490f49cb60aab)
(k 7 11 0x13352c2e9fe451f2930ea47c8c4b8f642d5b09385cf54b35a1c3a95e2cc91abefa0faaf49a5454d177c90b22e8fd2cf125e9b2112a1053b8de39c2caba1e1f53a6b59850cfaab7c87d4b45364693a732114396a1650e4f0575adc42e422a72147c2ad123dc5e9a21e8f2dc4fe2e8fc84858f68714d5785d5aa5652fd))
(br 133
(k 7 11 0xbd2274d11b8c8b312984c8e4b03090a72b746e3e13ab3212174bd2cc4ed36429792bfc8f8872565216e4bc7c23d2f2b90bf4598b38f84ba3f217e88f0a5538a52052f1f8d890c645055a5bcae7305044cb60a1419cc16321fc831feab13ab3037c14e61ec73388a59d4eba0abc9e94d929490eb50b14a8a4a9da0a5c4e4c22bce624a5d4ba4e4307)
(br 143
(k 7 11 0xfda89ac3fe42c506d484f620c7b839217e9414860a9d0a8a5e5e4247eca5d62d4f612e6b3ac7f8fd20b4b379ed3ab304aca26b3fadc52d1b3ae120a8a5cd72f2364f653217e825e5e6b1031b82a9c11797c14ff12efda59053d84bbf5070b77e9ae56252fd425d693)
(br 98
(k 6 9 0x8cbaca8a4a44e527150446dfe24e0f210878c8839fa7fd1e42a1236819d622725042cacd72f7ca9c7ea3223a839fa8126e9292eff7c883ad44bc93838937fa5e42ab)
(br 148
(br 73
(k 6 7 0x2c943849ecab0fd75c6484903a59231fb4b3d956425d72521e25d0f82892be49724a6b8184392b51485fb2b)
(k 7 12 0x3f47f20a7ec6ceb1fe8312f54c663f4de7f91b919ac3f4de495fe48451919ec1fa8f4bc7ed646f48cd622e6f48cf6af06f41a8620e5e58491d2c27a966f3dacc8d9d65983090c511fcd6b70fe25c3f902f939823e8e4265f1322e89d2c829177c9fb2b35875226970fd77a1e73559193f489206225fa4fd0324afdaca5e360db0913f59637053f5d6a7))
(k 7 11 0x1fa6b0ff43c7ec64d6b72cc23697c65217e92b25f1724b137c87cb348ba1f054844b92f3bd0f39aac1faa58b83ac1626494fd8187ea945ba5eb38795b24a97cadf26b1124249dc152e3f50552c6e7aa7))))))
(br 91
(br 78
(k 7 10 0x7b0fc90903789d49d92f7887f90a94404debd093c860251c6b0d6bd99be4077349ad1e4ad262f47fa027523af9928f90999ddd69dc04de2065d1d54f2921642c9e23e7b3b90f2556642e564851f0a30116690a021c4512963f413e90147c7ccac4f4d64adf24f2022165f48acd4f05)
(br 83
(k 6 9 0xb310348ca4252819b6624a5d68107f47a940d6851cd561226d94a06f9075c6ece3e531818854a427261428eb3ccf6561f275a15261fb2b40d1b1670142c59c7d2305)
(k 7 11 0x82a542f4a3a5705479054aab45ea844e66612b0568a94a6a1a4860e92925818a7c8492c25d6214a515e910d1839093469a95829d41ed560faab828414eaab2a51e1e54227a928a9a69d4f9166243073e9a3054ac043599a2a455c2e3a2ac559f5f23ac9592b2572168c1c4860e18d5e42da30112f50da284c7e0a2543dab4929253a9094952a3f5094155a6120a15e7591881a0aad3db465293)))
(br 73
(br 86
(k 6 7 0x1accd286979fb290973592aa512e429078590917c3dd0ca5a86a78f8af244859ec890712461268a5e5305)
(k 7 11 0x9d078c8ceb1d14e17495a555e4ebe45292b4748e90aab4a895a1442a5d0e29412b62be69a4cd0b8babc8e902578f24750aab2e868c851945c2c93b1f0d19694b071a0a5e42505179cc2e0b072624cd1790883c851914f3111e42cd44aca5021213eb144f65621e06a713a4aca4958859992b948859ec5df226685a1d172554a425172325291e4c48142a9e0afd))
(br 82
(k 7 12 0x5aa24f6225fa41cfd4bc7c3d90e7e82151f07054b451e89559414bc2c8c887819e23c51982842aad031a3054cd0b478a5a7285a1cb8a634d06125e3f053e44cc409433d8c94b47c8c92b87a3e8dcf6628510f55825cda40aae7a85a3dfa4147f0d642e0a414fe8f0be0bf0535a5d5aa7)
(br 94
(k 7 10 0xad0d64146b808fd20b0785a4441cf624a7b3087b10afd37a7442cf65090710a504f64cdfa6f4eacc8390723d121ec3e4fa8f6288506b48bf42ea127e8ff1764a8f80aac5598a5683e60ec540483a026fa08ad1fa23e615691b3f5130b0fe217217ec061223c89ab442d0a3e87d558369ed42c51073d92137a744e93f216fd4387b2168f90c064a97)
(br 83
(k 6 8 0x24a750fd829748283e4c30f2624b9f32b7ea043f60a3f5f23ac56e6a25e3a45df2fd40a1425cf23f49890575a3d02ad)
(k 7 10 0xad256fd0ad47cd442447c84d12e84b96a8f40c1426a829fe8f8d88525a3469642a3e0e751d67c88f1174287d2d51f05266f90817c818d2223d6b2d829d60e4a5fb01090c744bbe410f3f43d337ca160e25c40c7442be5fa2d44c5fe3ac747f9214760e43c4c56b1d7ea04669fa3fcfa484ff92be51ec5)))))))

set_option maxHeartbeats 0 in
theorem group16 : ClosedState 218 (0xc0a00000000000000000000000000, 0x200000000000000000000000003f0a2310200000000000000000000) :=
(br 91
(br 128
(br 84
(k 5 6 0x7589d55be493bb42653a29d6b2909391893bb483a469921649d23a39d67a95)
(k 7 11 0x6b41c3e94e24f0524f213a83b91a79214d6b30f155a2a24a90a660e15f290d69991a5449e420ef4341e0a2552312155c1da212a1ecf2ed5084a9ac12b2782bac48e7a8889582c1d32b5042d1f234c88588cc964e9127641cb3859d607d59c2c3fbac9e1fe838ff59c2ceb35a644ecfe4ed3aa19088fa4e83a4441e1675a660abd))
(br 104
(br 118
(br 133
(k 6 7 0x51524794e433552509254ac548c8cd88875256992a69a10a990fb2133672a51323fc7fa649190a0ab3)
(k 7 11 0x754ec0f7593c921529531b1152cca59583e879a28b30ae7b48ab4a513194a54528f159a663e1ecada2aad12b3ca544893ea514a998dc14455163da861493c94954c569a252958d849966a9264a59c8a925e9cd2e1a264286794a63615b434ee7e7b0ba35acc4ac564a2449ca94a12b2246529513e46c8dd35375689d92cab1567b509e662ff))
(br 83
(k 7 12 0x4a4a9445092770f13224b154a89566c2c949114f484ca6622654a424a98ac6c23440c548ec3636f105a9d4999e9152de87a7f1d22b294a8369176f14a8ac3c8dcfd9b03091484a2922710912dcc4b312298966599493f4544591b42a948da4632465318491f0ad9ea7e6d2cc23ca2236514ac54f229494acc5296719126528f159c7d3305)
(br 73
(k 7 12 0x44481066d962251152509d47f92183a640ffa69d47a9257fa66464860f0b01e5fe694241d4ab3ca84a98e8790ff56b3623151fe90836a64d61fe97a22ad111569347f8ad81d2448d332520d9a48c92c2c4551617d52ff123a59159592392c0d2b2914942c84c544888da4ca55a23e9f23f090afa1ca52a25685c1d3305)
(k 7 11 0x14114a4c8f33d14a4cc844c883aa4993b907232a526506cd0a91e436d2d094863a494409bd1fa088da4b151532394a544654a12a7925699a69194ae0f0515a4a52a24275508511d456c143fea24ccea998389ca333b232750953350635a6446d33055290527c19a519c9058ca94a11058490994a562a7f))))
(br 80
(k 7 12 0x11527442e12b5053929262654e789f20f71f14f159783f93abd90881c64f113222a7f5ec245389d5ebe67a12c7b2227ccac78a573d22a13e39c6e7a454eb53c7397c643c55b250734263e17b098d84b1ecab7fcc5da790ed8489d29ced7c83dc256a95)
(br 84
(k 7 11 0xad3e4048c66827d76cdc3a91e2328f22d3a499c44c5f2a70a75688f24ca71e2ed8c8f12767894aed86878c369621a4655b410f953cc44ca1a3b55af19e9e446622435194181cd1e20e7c9c517194e90920c4cd0940ab52646c8f1f2759f5da26687c548d9eaeb1312632b87be54ecd08f5384697d073ad2624c59c7dda17c8ea74253158da9c9e92284a1aed7894141c4994ef52120791be530f53cc5f295)
(br 76
(br 140
(k 6 10 0x3b476be41e476c2483bc65e0e2ed1d6a74260aad0a720849df2eb42c7c89d2889fbb4da471da85abcfa217254dc529d6a7568eb274359171f14a7c887be5d6ed0e684c2ce2cd)
(k 7 10 0x10742441df278cf4b5107999da849115a907216539da3ec44839074abc59b251115a884ca44449591a0f1f075a354188c2d9af520e5990b544ed75881859ca6132541c41d160fe55294d71f788a7116ed1da790a78fc14968d648ceb498ab294eb53b3622ad))
(br 120
(k 7 11 0x9d24a4a60611b3148e1286a0e9513a810954e9197691f1ea296331b53a4429e4ea13058f853c5d8fc148d948849ec95415da2550511622b6d84a4c22e529d20611eab8da9d022946f4cd3b19c838bf5920a9d047aac638d90d4163ea721250e0a24a3fc55fe3fc3fc5450cfe489ec4a93ea58dbb4f2ad)
(k 6 9 0x40c753b4a70f21d63d966ed4a859c7e0aad0fe2b5dabd129499073d53a4642553a53ca48cbb522495333b57af9)))))))
(br 94
(br 128
(br 131
(k 7 11 0x152970b51058c94b90a055e24690a6ea68f13211e3dcd626828974384c89916d6443a42f511281a46c20de8f25c37acea69d1165488529a9921604130a66668b5992147d43243234dbfc2b2891225d0be813d882a2c242892452eff116489525d045cce2a455394ce32456428147843d0ea92447fa0a3fd052e8d64146b8aa250aab)
(k 7 13 0x25c859ac2d956872963fced43a844788a15b81a829cc8d3b4cc9996a26cb325ebe47cf48b9233b48f85d2d0e45d4723c5f5da23cde9d12eff90a649d8b3112ab8787b156898b853e6a1669f23e4b0b07b9fc5e9613ab326c3b5662244f4fd2c4ea5c19cd652cf64ed4b9fc5c2cce64b9424a53215e55ce44f91f4b11e9744c2e42fd))
(br 124
(k 7 11 0xf546533142276af2ce32ed3140ab3ec4dda136ff226ed50858626710359c6273307f1ae2e0fa91067210fea189bb44d9134853ec54cc948c9199991924287a62890979791790a85da21f312429925e90a858afd1124190f3b8489126b57956494a926caf1257faad8b07)
(br 132
(br 68
(k 7 10 0x1614c485a447fa162634d2276176a84851567587fa3d428fc1c8c91b47e621eca58f21ec8143bb50b50bf4409130ab4b9e498a168fc152205591eedac9031350ab4335424dc9eca42e1371f7784f5feb327d0699)
(k 7 10 0x7fa842851f1b07948542fd0fa2055a3d4ad4887b0614c95a1e51e97508ad23e2a7f1662b8a9236993e8972321954d98889a5d194cc6ca594b46d2e47d190f647cc4f20838dcc51943bf54213d329029912982a321e53714382a5e5f11691c4e629127a4b95627d2389a855aed))
(k 6 9 0x13292a16f51234795a11f25266370322b0723e12f1f97bf425d1e23d3b8d8970a3c6d1f4bcbdfaed1134bd5a42d038da0ea9))))
(br 90
(br 76
(br 128
(k 7 11 0x45c90c7d4122e87a3e42c9521d3f4491f7589ec3c76c7d672927e91891d2d0e1eaaea34fd4a9239e84eacceb1d456d1f1e5665da0c943ac862256648d36224a2bb4938892ce6646d74b09132d8988982c4427696495239e855cb6220a5a6dfe2446155cb60b07)
(k 7 10 0x7f9054d8af15f2313d1ff25509d489a26161134a539b0ab49082be5e7350d245088dc8450d6d12485673d76c2425efd458f64d89f0a1929d42b54989a261625e73216478d489d542ce5e554579574989ab5da10e7b0ef1de93c86c2ab26d8b11))
(br 128
(k 7 11 0x9126a8d08d44849dd76189893bac51d0f11b2755a260a244491e489048ca4794f844cb444c9c4b5133555c4c3c9436881f686ab44c14f71108724a124fd033c887468878ce73558425db375087b10f43a2f592164a63e8bd2c50e1e2870f47aad12fd0af89a22262894e60a22640a821e4892633982913889ec242819a9218282a65b1388a3d5707)
(br 104
(k 7 13 0x2949b14a57956242754fc2c9f89b39846ce5ea81b143fd4a5794b10d5293b0b21aaf15e2244bd1b3962aacf70710d41d022a6222230f10282c6d4e49440a0b074461641429e1294c9462c453e445092748894920683ce4f2c5084a1e4a059acc96969aa2282c2c8292a41453cbe2292ca51a082cf636a712141636486230b52a3c2528188a0a2262054f1114b36c155612f88b1475a9d1aad)
(k 7 9 0xad2f8ad3dbb4166a5bf616435da73217030758e8a5bf439a4f1b76921161478ed56c4c3891e42c98a16ed3da9622a108976a0e0eb53a355a0ef44bb42fb1444a9c1f45d55898a3d4f2f075a7d5a31462aac1e47d18d1aa747c4e22a9))))
(br 98
(br 76
(br 85
(br 136
(k 6 8 0x1337aa144ba0e5d24e2c92b29cef0ba3ec952f2112e4cd0b131fe9f892bfcf51eb214b93729d137c899c960ecd)
(k 7 10 0x4ba172512694bd44fc924952e75847ce60f1d1ea7e91383c648794224aa17682667950c75257f91d21e9bc6487a32fd41c4286b83c4d02f902825d83a3cef928eb0eb85c9496c1d2a89c042370b11246d134bbfda212e75a9b258089308f24e4aed24aff7c81e8679c8814592e8f07a4e8e6669014bbfe0f21))
(k 7 10 0xf91f283a6c8f91397883c7d16446163fc4659b0b48847673072331b75a5c25e521e4cd4bc8193f3720e1e5432544e3224a6b20e0fe7b4f88dbfd2ecd11623c92bfd2f1388ab481903203133583f6428f47e1647d3f13f8c92147ca133622638d9394844e53b8dc6487bd4fd2528f90f47e4b01759454849ea432b22e89c941ae56485371122e21f2b35cbdf2a7))
(br 85
(br 136
(k 7 11 0x29c592b42673766847a9e26f90f60da9756b444588d23c839274e66a8b2662626d20a16262167b1fa8543846ce5190f66966a8433499a2c44df2ed40843102cd0868392e5d3e91342aa44dc3db444595b339783ab444bbb4859167b9088b2b43e4ad99cd446d2d7688f99a162689)
(br 124
(k 6 11 0x3b6267fa849c844e6649ce4fa25e81458a1928ff08bd2cd6813d85b1259f9b50f20221c8b89a4b3342c1c76921495fe43c42c5d122670710b0f12a3d8a714f4142c5d02fd)
(k 7 11 0xfd0ea5483fc54c1e9a928ea8f68c7422529789394d4525393ca3cad68a346892e5490a3443fe52f1568788f1ad885aa4d189847c4c8780cd45493912a8f68c760e405fa810f2508891424d9e443a264b9d6a91423fde2858d82172508f759ff0d3cb442d9137fbc55a1318ca85faed)))
(br 79
(k 7 9 0x85b343b512909191a59a7b0f94abf48a88f948a1237314548f8c846a2c817ca9c14e26116cd21713478ed29c912624762b13099c472a444eda68ed94a3e36a90ff3c6521426922e1a33794a0622464688f140ca492a528c894bfde2ed0ed31a528588ba8432902d13d84798d1745c4626ad)
(br 70
(k 6 9 0x42cf3393c4205f31110b46c8dc74f13c9117ca3c789f23c492a66266818bbe60e22e44a163c6571313950b3622af0f625c123294bc4c79688a70a7358f32f0893d9155387f0d6914bc4de2ad)
(k 7 10 0x22e4a512f912f22e45e42898887d494908ba4ac5e0ef110342cd21eb2188911475211749583b447c843c450a1e4f92851ea709b23d0e1f32b6687921c7ca560ea908b889a22bde22052f0813b65ef135840cff688d177ca42a50234c459aad)))))
(br 89
(br 76
(br 78
(k 6 9 0x4641ac214d6afab93d44c80a1f21a18791acf72506f92a3a4762621691d3485d05511ff1d90c1c99a0e1bdff2f)
(k 7 12 0x76ff26707243112429294528a7d416222526d2342834b78956485050fb417fc1c8291f3fe271135c040da52d36424fd2d82905979390ff89a430b137bf8f71f88a242461642d032ad292e8f14a4de0db29286732ae220ca55c165ea70d60a2cb53389c0495c162221f0142c3d9224845d3a87512f4535bfe4a25c47d1345bfe5eed))
(k 7 11 0x750ff46a84458ea4bc927fa947692109255a24ed529ec8593a2849d4687fd244cdfe869562730d3fe168fa2415244d34de9d52c1c1bc972949f2224b922ab898ab03bcce2682a34ae414246528d2acd627d3aad))
(k 7 12 0x9d2aca1103688f54a4a7232ed54847c54a704dcc61224a8c9ee16ed50c443c6524a4a93c622252d18283c6533941442d02226813fc453e10d8a90585b44f152ab42adf2234ab8aa170721e4d8d60f935a766606d92a6c4792535ab47ca541ed5a9d12e7ca9c899483e94244c4c6891326d378cc4525769194144de32465da4ac398f7377ac44388ed4b89d91c9482c1e1699))))))

set_option maxHeartbeats 0 in
theorem group17 : ClosedState 218 (0xc0800030000000000000000000000, 0x200000000000000000000000003f2a2200200000000000000000000) :=
(br 117
(br 91
(k 5 7 0x8d09d808915c9e44e8a16a82fa4d72851014e94e468f510f5354eb9489cc5ca0e24d522e5230d)
(br 96
(k 6 8 0x46c04888de5388d4ca547c8a71be0a4147ca544c94f0139cdc485114ab544c60a25a9ebe5054a8a7143539ce0329)
(br 106
(k 6 8 0x485092744865a4266a13305939072131f85ae4888719a90f8192f2871f84883c852913685c253a08783c448fc248f91fb5931252958feae83c3552d1)
(k 7 11 0x212f524f010f94064eb909d2a602d121a0db271ea8d02f8ca7346aa449d3154a15a31108a9bd214253a152ed21b09428266029d5e8ab43443ce2558469c61a97135849324552111529f2fa6c24e29d6889088f9bd0b0b11f8484cc164247c8fcd50b4b9c57307044e12ab5e8a893693c3442a75a2ad))))
(br 129
(br 146
(k 7 12 0x4a442d5aff216d512738929468ff35536d10e285ae4858959e92d4046914d5b602554c4da1c57a3fcf1568569294a8f9b69541ce533146b0484909398d25c9de0bf839cd1a1dd2b08d3b894985265b5b8948d26f15ad13064985b9d4bd91c25362f4b921e378ced185a74584bf4ecaecad6e5693b4045fa34ef358671ccbd4d8ad2f49692b5bae61691)
(br 134
(k 5 7 0x41c84afc359074693641d3a1aa5b5150f54b44878e6344b64253a2e522b7)
(k 7 12 0x54ccd0905b4e9012a44ae22619992913a6b16e6aa6e12bf1437f9091064252f016a89d83af494a2a2465a3c489a0a4ddf294a567a4cd5a1124992b592169913b42e52a780949254778ad888ff2572937ccc9d92a4ee6e1ad2b94a9e62c1085a650910b394e9096a92b83ae494a7a3565a42c4c56e5b4686f2226ac3c2b66295bfd2e42d072530912b4a5aa83c553ad1)))
(br 135
(br 133
(k 6 9 0x4eaf46a8d52153ad120a495aac11822b480b54929016a9fec112b1db3d2023f6aae6ae212d53041255ec25aab9a1a5c4e8d55e83f2e4d144484a025c9a2d5a18235a2a92456e73)
(br 149
(k 7 12 0x56be46aca449cab4c8ff5691f838716a88d4e9433d50754b446a86b274e2b9126358a74949aa4e6b4b84bc94a48f1929bc1c66a4f4a1cb552a72db041726b499361da9312654922a709348ae4b629ce6b7)
(k 7 13 0x12f355070e62daf455a4a838ff25f0d568970734ca353a41d52d12861dca7132679994b92b04305de49eae1a327978992756e1ded506a9332f41d2ed109933b0439adc6a9821a25eb54c133891252935b96e961826b0c113568c1cd6970ce50c835b96e7615a83c7c92b453723)))
(br 75
(k 7 12 0xabc050d1aa68a6c688b69d937270751ab1f8084d9dad58486d26477ae61a11a6b26e0f4b1572ac82b455a1cd828385ca64d11834b2ae4f131137c8a1c7e0a1db1f838889cd231a25cc1c90a0a20e4d9b5212e61a88bfe7e1115ad32415a31f93cac34a5a2b4d58486acd6525064210136838d0e42d525a41643075c81c5ab21608399aac12e64f0b)
(k 5 7 0xf53e5050d526557131aa27cd635537231822f4c1339212443a93a9f3d448c156f0b)))))

set_option maxHeartbeats 0 in
theorem group18 : ClosedState 218 (0xc0801020000000000000000000000, 0x200000000000000000000000003f2a2210200000000000000000000) :=
(br 133
(br 148
(br 86
(k 3 3 0x1fa25dfe93)
(br 74
(k 6 9 0x50424e865bccc47d1240e574906f246ba1726f99c04b083fce7612c26f95c942af611aa153034c9beb22970140e4622ceb11d95a86a58df0349833c0ceb08232a2d6f3d)
(br 68
(k 7 10 0x99974751aa4c9f4998f25ad2422dfe50e0ad12aea1846a0b2d2074d689371d713273051fa3f5aa39d2eba2bc8b2ae672263cd0e6701222ab9333be2682c644584991699339272c30316a7ed2cf616a972cf033ae861e4a79bcef097a5a0627dd6b90f2be996af3d)
(k 7 11 0x46a7c970da4653d3e8969f481a35a2991054688d548899f490a2682b4441ae5324042d5722e4e70317232abc0feae2356eeb4f91150c464cb574b9d45486d07b36b447e86d689112de32654c87f8a5c0cda9911620a7336add222dc37919889fe3ac759cd6e993ea9c11b2520b19388379b4a924445a35a227a82905579d572244a722c52cf62eabc48479a1a5cfa93))))
(br 92
(k 7 10 0x42a4c21f19819d421c439d54224b014a83aabd260895aa4a874bb543bc939e92196849c85fa11396c043f55e759434bc869a4f49e8eb3ac8682062d0b3d8cc0e3a9921e085539a25acb60240450d07a5abceb29683a5e428c88e89975a149ead67305)
(br 106
(br 140
(k 6 9 0x43c3e91aeb08b99a244767a44aa47795e4061e75a9c21ebe82a4c81a4648440cfb3d414de20b1d1f5269908b90877d3ca1c961e97)
(k 7 11 0x89c443e92624f4f4cceb2125683893cad0790a547e879265274aa733d0a18992a2643ea4e7212f492649c8ff4ca9c9390c9421c419e692445521ff214c9055391327a92c0ceb24f0549b444c8af09557cce0e29c46a65a22064bbbc9c8d21f532af2661e6b24cc3e7b012068a9154167212a41d0f498889ec3c87c7c4ba1e37c9e0289))
(k 7 11 0x23457a6447c4f7581e672bd24280a6696a7132494f588879222a922282a660244c4c91aeb8c9d42667a0fa998c87b29e2de064f0f65eabd4e09394e7b0111180a0ad120675c64ea21caf06b8888a9912380a32bd449392b268c444155e4f5058190575c64cb3716e41d0e8988709937c1cb79deb7908b72b490a5e1e49492a5606ff))))
(br 83
(br 117
(k 6 8 0x21c4463efd0d58f8b91fdac43a260ea4cae4a7570389ce268f882a028911f44bf57a1bc3ea3aa93f533431291ce7e24cd5404458d637ca61eb7)
(br 129
(k 7 10 0x15e7b276454f66512a21c3ecf5f21ac7b4cbc44f63221d137c8932dc5bcf63a16f0f2d45ace4fd82ae49d93243a2616e5d1055b9d4bd8abfc9d83be773d1fa77d2c1adde3fab84ed7a4996e8624a934ec20aff49cacb284ac15fe1653acedde8b5b8254b516d8444d13350b74a95e45cec1cc7f8e7619f88b8795f2b26a5b90f7790f7ed2cf729)
(k 7 10 0x20aa1a9697266ff0fd12ef9415722968fa7afd12e9ea2b056a8f910e3db5499788b9152fd3c452dfa3e498bf55292cbc789ec3f52a489152a516b794c3c4b8f918cab9de9912f7ca0a930992082ec65f2829ed5e09724cb7431f282895cd4a97fcbc6a9fe4d55e464ef459ee1f13)))
(br 73
(br 148
(br 117
(k 6 8 0x3095248a832f2dc4963a8c93d4c5197e895a560ad50ab901a6a7a5d3a9571fb2b4a848c045bc0c8cbf4fab9)
(k 7 14 0x1ec9989aabcf64cc93a673926654a2517130ad2fc5a0354f4ba225fa752548d2b450e267db09334966b03262929f2808a0a6668cc48ec960650c33d5c344e22bd1a7b89d2c21e8b54a062a42dd170325c5a15246a33594750512a9e903a4bf5aa11ad107b89a244490546ab4aba867d152a1a55e21525792ef94141e45b8ec0c1e52a232973ebf5732b))
(br 138
(k 6 9 0x43c971332a48d89a2c5061e19c8b99bc4415122248c9fea93a899cf499c0498b4496c650a43c57917330c7254686321cfad5)
(k 7 12 0x3a8de4cbe44cc1495bc43d86f26656d520a415aa415e25b0d5a594b898f11fa56e0ad5071428fab995a5c89899414548f71378a2c7c854a6421e664cbf5aaeb133878af3d8a93c446a9a4cb569634457ccc7b0fa2bda22a5334b1e2235aa8b898265f2b9123264723db56063443e92a264baf9415d701)))
(br 128
(br 53
(k 7 11 0x3acaf3451240c5cad4d14882d49e44c9293daa2d6839c4e7033ad1a9f11a5e8b60b72fad846b569606152d1ad111ab5898b902a9df3b9e9253be96d581a5c5a88949c94bf5aa5b8fd3e45aa251a9521e234979751193845975118c893cbcb7041e4b2fa99cc8c9fa5bae5d627b190ef94ad627b2713d8cbbe765d2526f253118184864f3b12e578af99a075b1de49d0746d2e4699)
(br 68
(k 7 10 0x4ba34bd13e46b445e95f3304fccd7a0aed125e4f92b334683aa0a3453394a3499af6965b13257a1e2549943c3891aaf898572d4d1819ec5e9320d2992f6068b0a9469111bd3217a6f1521bd33293988c9fa82a6572eb)
(k 7 11 0x672bc6aa5c4a9034f8d54b84b8ee8d2062e6469fa596c878d12fd5e5ac5fad50f1a223532af89894a6e44d722e54b39d1c4a93257819ec6a82547d469cc4cb5499bfe268b132132d1b296a264912f444d0747d1a3e53e51d054cd1423552345324aca4e64644cadc3b92a41a7d72eb)))
(k 6 11 0x8887b82cac20af150e5693905a5a5c416563d4f191a230f1de5ea2c445aa7a9194d4a49ab117ebac2690377838af51620687b55a212957a7c52ddebd15e43caf2da366715)))))

set_option maxHeartbeats 0 in
theorem group19 : ClosedState 218 (0xc0800020000000000000000000000, 0x200000000000000000000000003f2a3210200000000000000000000) :=
(br 92
(br 133
(br 75
(k 7 10 0x103424808ed3fe2624ced43a435710190d0c959da202bd4284ed2baba1d052b27f925a1c8532fd08089990a4c90a9c539123fab9011564cc8480a242ad09494f2285012972182a4e86d520290882c646a8934cc85d62831f127250994e9053541c475d14de9949c869707)
(br 87
(k 7 10 0x12b030ea9092b0120252cea399133dbb45e8359433d414acc853217b2112290c14f6fd07324617cde854c891a0c908654aa0b43498650eb231bca5a26ed0c2184d11750a930c24190aa13db5413333132eb8c84ccb4a3906022652a4b54b828bd2648917a4c9d42652a82a4e4307)
(k 7 10 0x3540ef0130a64425251dd6e405fa9d09693b053da4a265017ea4423b43355de48cb7252fd4f89f1aa7e9ec485054eade4e404ed1da4157a4044f602ed4cbf44493254b5424280c143ea653a2870548ade1e7320a1be0e484fd0c239c1d322544fa1e935b8995a84aadc0ca933c92ad55489f24d072427ea0e9912107527c14ee2a3211274fa1f0539add22099a1a0f1f1aa07e735bc3c529054e9bd0aeb)))
(br 117
(br 91
(k 7 10 0x84ca4f2931269521e2f5293c880ca52a21487a4e5e12981c64a0a03278292910d7ea0282c9d0790a7420f214653a1dc87a9c3c92f82a4e521d4770774664e5f24e4860e9f0e63bc3c498239d4ef2f8092520b1907382c3dda91)
(br 126
(k 7 10 0x4a482c648c89f2644ce329394897a660327090af44965e998084992b2576c1c6a897bb4f91441aa9719e5f294989d93a41e6b210ed2252e4ecbd7a27a90ced3509e33cbd4a13b4493a529272107724cce278405da6b2025d4bcbd331f)
(k 7 11 0x1a31305580c9c55e5290c643b612829050d1898d1224ab01938ed1da972743b65a3b52e4a4ed8291f84d945253943d26af8ccbc484bd8f84d63313415da1012766abd0774ea943791982a4d0a47c84bb48fa260912788fa44baed978af2749cbb60b194cc1c84886aa5091314660a5795329499134154e4c489c648ca264ac25dad5)))
(br 129
(br 128
(k 6 9 0xd51fa2d4756a96e3f4d52dcb73b23244d1927a16b3d86a32ef6a8bd29416a5d9d94b49ca5357e9ac6a89f27a550ab3b8c9de1073ea556e355352b616b0fa5ca5fa7b)
(k 7 9 0x6b232fd2765e933071091df3d2d8934aadc7e96e1f24660afd0f654ade7aa712b8c94b4ac3da9695abc34656a96a89f1fe991322d4af3da9c338af3d89f2ff0fa590f4f50595a4dfa0d195aa482952a712214728a44614a887d049182a756f29))
(br 149
(br 87
(k 3 4 0x7eccc3560a24dfb29)
(br 75
(k 6 8 0x3b48c956991534a526539fe76b543e61e2f49325e998f849d2cff13a53905354a8a65270f9491912247e0f4b122a88991c5f28cc3ddafd)
(k 7 11 0x16e9d1294986b1054956e7b4e87e8ab27d2c83bc44a5fa4a55d5ba747e9e2b51260ea9355aa5da126fd12653adc7e95d25290c156e9d09d3b8a712aed1317eca526a92d89911f4cd6e9d03dcd5fa0d6f9055ca523055ba9c4c96e3f56a2528cbf482add222acb754bb4e70f)))
(br 145
(k 7 11 0xa5c046a96e215273d9011ad339d86a96e6b1de1259ea756e7ba58a9354489261ec2f4f21d4d6774eadcb60b73dc7c6b39c3c4cd7a49880a332f05797919494d67b4c824e0e25612ed0949f441a7c77a3299359074ac05aaaf2761df4b4953225444cec4990f7689aa13270b73b1df4b809adaa97)
(k 7 12 0x99cee32af0f92ae330f2b61ed3a4cc1bcb51ccaa849ecab80c9c9381ed5ef98cc9413b57c647caa60225c9d9c4579eddb070ef2644ca244c9cc465daa9878548fa931de4d519809da3bd0110193d2d266b0a5c154e46463808ef769ed5ed5))))))
(br 104
(br 76
(br 133
(br 87
(k 6 9 0x1ed0f25651088cb6024dc39b541ad496acb5db1310d149a5c4daa444329d64a0a2d58089383c840ea6f242936aa0f05)
(k 7 12 0x24cba11a592bae21ad134845bcf45a21c48513b79cc76a3abb91321cb33910e5ba148eff23e23f3d7aa0a24291c046ac14e72706d3786d2444ce3b3d7fc0c234a921a475524753a79a5849d3a9f898a799c37c1c7690d83a4492851ce63983a7642eb07592875c043ca226a9d4894583ca9d52242d501ecf2479e89190c953b0f))
(br 117
(k 6 9 0x2531f4350f049c4e53032321124853a714963e266834954b2324ecbc50d338cc4ddb07087a0846a1d219284f88d8f95f13888a928e24d2eab0a92ea765f01)
(br 129
(k 6 9 0x25c6f12eff22650e0aaf13b44e3215735c963a06faba8621e8d464f71394a7427688c64d63da9c43daa1ab0f2474b3c93f1130f4382be52d510d57c462701)
(br 137
(k 7 11 0x238bf0147c4bd5283bfc83a5c404458553d845c06ae6f1da22c6b80a66858c880a2d52af08392e45c74358809d49d458e7514693b1294cd3a53bc414935cee0f018c90720f011569d29d530f25224e0a25caf52c24c4edae5e274d51575161b11ada2c6165ea5aae0327)
(k 7 11 0x25e53c344464f0508b76897bb64b070b799bfc464751524b91224497359c460d164b8eb257683b65e711da94c953a2dc4a5194baac7b53c3c2a49d0d64e9ce1e10197a3214b97c064e6b4b84dc84949da27e99c644365f27809ad5f23)))))
(br 106
(br 84
(k 7 11 0x149116ff075aac7fa4e2a3ae3e3ad3d859e456ca787897c7ca4a2a4654b20c476964665f4976c1dd624e060de7fc0c09f4b8fbacabc3e16871120ef079d899c3d561d43a8dea72b43fcee539751a2bc2beae5b0eb3320eeb1e52620eff40c4265eeb0ea0cf5d4c51253c3d0f13)
(br 78
(br 133
(k 6 8 0x9b24e7587b0a3c64ea9357c4c819d608f3d879e422c6b2895651c949ad2652c94a130f3d90f3acf321)
(k 7 11 0x8909994646146270911384ca4144f2475123ac932067b1d6124050394d0c24e521e23aa4e132711f80a122470117f2981a6c44e722027992897c3c40e03459484cd2981afc4b9d72f24e22d0f3ae6b1384a344ed43899572aeaccbc57d1c9dc8e023ac3ad2f89aae121d75f2ac25e5e43caf89cee0e1e40f6af9d8ad51e531312920f3b35afe0719))
(br 90
(k 7 10 0xe62be069b027e12713e881a6cf2424459643d9e51a26c94a128d084c9d034d9e4eb010eb508eb4d83ad0e714b881916a52069b25e022069b20a8ea848986743a96168926a41487c4ceb468731d6892344061e7fa2e16a7)
(k 7 11 0x42c3fe169311aa707fa350b99a1eed0416430b3dabc49a3e539da9712f8c887a5e4f5588910f8c94f211125d1122de766b2883fe1641d010d7038c9650e2174d035c6485945173b57a941ae0a379337f895c14874b844e072910b4a4e3055784d9f443a5e10f308bb1989a2c43a5ddaad))))
(br 91
(k 6 8 0x908ed294ea1433a9cd4f0f20b03079878bf81aa43fe6647c6b29e1e1bc2a4ad9eccd0f858a59d5052fe068b)
(br 86
(k 7 11 0x42c45aac1ff0b45a1c2ea34978eb1ff1f89c4481845a071346ca42be522a22532f45c9c52e52af89a1605d94d0e07052744bc9cc95297f90710546a473f4b854c4c99c2d5e44c871158991f43c2dd61e3191194a6264644592f2935a344f41766b138c91194aae1eed)
(br 131
(k 7 11 0x216af103458f157a9485ad481a1621f132766f46a747691a10e93548ed42c10e6b24e3254bc4ff5289f23244d52a51190b67627c9728a353a85113445058083ac053e1d55245475bb457c2cff2061f51557bc54a47487a9449bb44cd033ad4a0e51a2128ea34a528d344d4818436725120c751a11999a0d2f14728c4d4b3b0935491d5045fd7c28a51899455fcee3222b1d849d53a71)
(k 6 8 0x8d04d925164e5fea505b2264fd0eeb868754bc4ad1599c0c46c3dfea915e10346a2d4a2bc4a52342ebb0f0a746c0d6a7b))))))
(br 94
(br 128
(br 76
(k 7 13 0x1c4d72113607d6aabc6aa5cd64108525e3212f2f9390f084a35125ae321c60e0d7236aabcf62344e9127cc648cb550745c4c5ba4620a9d1124893a738788390730bfd0f458d524683c4d051aa2256b2157876a469d246d53fd2f0b05ab54823550e0ded589c0c8586f4d92f4488b2bc97ad47aa4a3f4939ac76a265e5b9ce5247c5d44c4be530510538c853aeb)
(br 68
(k 7 12 0x13622d032076f3d90f2d49a85124469aa87f96eda45ccce29d04dbac8b1369742aac4ea4e27433ca63e81929252a4c8616fd08d1a66611b0343e122132342c42ce70f10f035a88592f91ad443c252e1c44257f0342d16d5)
(k 7 10 0xfa8510b268692a6f938a74ff13a42e128c82fc5fc956b353b652fd1d63b42d9564f90873495092068b24a459d57e10b45a760ab70914e881a74f61568709d33a06bf7e85597e750999cd7e092984e6bf415229d5b8398d29d25c3491953a2daaa1)))
(br 124
(k 7 11 0x3ac389368b0ca7fa5c1c65f150ab838973adfa233214c84c5fa6125d4214283a273116e83a27250e655c6522ed12e2068ca24a17e96ea711db0a421514864e819c632485ea1e42fd171916e2cbd5221c490c1c48a06fd448819c476a66fd11f5f9332072548add429d)
(k 7 9 0x893b444d1253a2c1de8929daa9720622c45c0e0e4141250f45c0daa14e28c7d037ea7444d5a25e3cbd4a7a090b1f453bd48594e89a26421ec44a644c9fe970fd7694e8b081c1cf640ceb4156e9d508ef41c7fc7c48cf648d3240ceb3d56e9d089226ad98856c4e32ed079449214156e26af57e8b71429d92c2d2309)))
(br 95
(br 84
(k 7 9 0x999568b15707206fd039bae6641c99c0d16b71d641c80bf54a4450155a247e901468834cc50602fd52893bac7704341dd68188d476668b5ba747fa0e2ae262955e47c405194e9118684ce328555c1dd6ed)
(br 90
(k 6 9 0x354ed12309045a06d544bc411327898af0f12754a27491469c60e4344ea527112988c0dfa11681a25ab01)
(k 7 11 0x20657a3422dda1da8b09376a76320ab45bb622a10af1568b44927045a74af49c0c1269d93c7c2bc4e95f0349c5522f90ed9984a52252c4d5e0a19438c96e9149ca606f101ac8d8489d9ac8b99c0d3a049ca46d0839dcce069d20645a25e2414fd23226e03030ed4d8ed3dabc2032789880a4e064649d22446416bf50e9399a2d42d5)))
(k 6 8 0x92ca4518785143c37a1f290b73381a7487895819e20ea0e67d559e43ad4f3e94f058ca8429e622743be3286a4cf211693256a71164add6ed09d81bc4569033ac8b83c252aa9)))))

set_option maxHeartbeats 0 in
theorem group20 : ClosedState 218 (0x2c0800100000000000000000000000, 0x200000000000000000000000003f2a2220200000000000000000000) :=
(br 73
(br 130
(k 7 12 0x2c35394c6416f3986c2c94881a4294ade7f0f216a3c4c42d827ec5c43cbe478ad2be274c1419ec45c4a9cd824ea3d3e25240caefb27246539b9bb43ba0640519aca656f2713d93899464fd94a024650f3ed635b87ea323ee7e8ba048998d5f2f098cd6268b92f2ba398f280cfe320a5a9eaf8bc2c2e93a3ec0643070ed8c9fa1029a9217eca55e4853d121435f63552f87ca4949358cbb56f2b)
(br 148
(br 126
(k 6 9 0x45d1925a2049732c84399220f69f4b8990f49740d5e2fa654653a6b16e42eae2be562be5a40ca94b4a22a4af32a547688bbb64a2747f206858a5beced93a7d6e79)
(br 91
(k 7 11 0x12342c85a7c53c0c1f4a243cf243e7e424c63343ccf606532924050d4c952558ed244f277097c0440e0325878aba4e27e9f018599460a4a35525668fb97c64978a929c32a669a435f64644a962289253cc36072b)
(k 7 10 0x5d3147d256952ba4fa74cd1192e92a66891334af97a6425e633e854a6a4be32f92e880d5c90cad2a1f2a90f99ea054e55c3e5253daae951197cb353ec1054c35197d93542c1e51e97aa61227b0d1414787dabc6425e1a8cabe06d5)))
(br 151
(k 7 10 0xad3e52149c909f619a997c9fac509123cc62a4ef0124240483a03352163212a3ba74a9848734787cb1492a121cd3301109a69093a89d24532ed87adc988c53ee4224a9ac4c42953177c921243177e899226ed0653196eb1848b120e8998e0210a8118a0a71716c9d7697632af)
(br 131
(k 7 10 0x1334249ac0423284c5d5e1027515f174fbb4529aa8b8659a91f0ab5287714d330b31683211011ab2185884c5dda950c1a09566a892c05194e44f895aa67b4107f4fc5dda7921618b1798885a6b1347e0247c2766b17848968caaf25c1766a34616ab0b72c85d31a169927a969224ec5e42b1)
(br 126
(k 5 7 0x4e90b4d45c8b9179e9e427aed4261613b254262e951f242d5642d32264f915e6b11e9aa062f21)
(br 146
(k 6 9 0x8bab455974cd21280881b3682990ad40e16d5099132b73e95a27cb74e941404206c298c4c5b8b74cc84ba156c52dd2af915a4cccd8c893c4df21e4958089519a89c645788f4089556b4616ed)
(k 7 11 0x10b4c48999b1922647d63090ed2665648e0210b21859218690b13323848b126449e16ed9cadc1d54a4ca727da4229ca6a660240513133190a720299879358982ac862f4d7cb0485a8298a423b5030a166a070b8c8898ea4cc8d211333b6271947e12d5)))))))
(br 85
(br 133
(br 71
(k 7 12 0xa19e4b1232466de1db194969e4045160b1909e4954f2252f21b38792a440912973b8409ab4b0ba40c84b19994c588b120a589766a2bc971fa4f1633324227d0d0242440a87052c5da63093bb49e255525ecb1a671757a0c4ce32246421daa11d5aa4255a3b64b13)
(k 7 10 0x4b68646c830979089966d0e3216e53091768279cea62d4ef4392c3c214c60574de2f133d89aa14464a94e5dad541abc448752260e4b483c852519a5a83a98c3a9ce8e5d0aa8124e4665a336723364aed4c88ca5d5a9f))
(br 153
(k 7 11 0x26b29484418336a6ed478c590c64a6848cd423d7f413163223cc590c1c668ad89a2ef91215b889a45622dc8b8d589aa48997f1976c244898a15f19315325049917e5051e858384f49c48a3224643075bc0494a6a52d0913e479e48c95ebf7692f2bca991b45c9e8f6284f9172bc854efd)
(br 83
(k 6 9 0x27d4c7b25c3161e9fc6c8d96e1222449e4fc6c10b3127c3e86731298d92123dfa3ec473159a8320a25dda4d6522389923d8b13)
(br 163
(k 6 9 0x9925c8d8c54b862a5c573b82bcbf769ec3b95cc74310d9385f8c522bee3631484cd47698b2520262c860e41c3a9625fc6e867315a42a4e5498b13)
(br 43
(k 6 8 0xa9122318e6b70a9838a57ea2447a4eb116e226f947932c524ea1831a4626153133b8a906722a45063f4938e75324e4961f4315e244af47c4edeed)
(k 7 13 0x46c97a2e8da3c26aed54c4c4d5211db1b43c76afc8da1e4fa988793c4a49eafcfcf61177da3c5f93e4843b633272430718a2c4cd76c6d1f4331842afc9f0c52797e4fd0ce611eed4ec769fa17f378dd8c3f6523f507be94a4066a2364f1aa13c93a7d1e4576d0d063b5071058da0f432362464e20a58c6e868f1015489108a80a25fa62a0eb643))))))
(br 65
(br 79
(br 133
(k 7 11 0x76b344d60a6893925e4271127144614e881414e2fd0e254a3c41cfe495233b47d1dacd4b91f41cfd0ba286978999b254ea648080ea472e9fa66cd5021d4669fd321fc81a9c80a427552819b1953d3c8cc5c83d060ac1)
(br 126
(k 6 10 0x819ac7f0e290ccc416524ec9dca50540c60c5e7aa7133908a1c9c4868647cce524f5219dc044fe2e8d8414ff439389d99bb49392e295355453a274d50a553b067a2529d3057f1f)
(k 7 10 0x2a49d13b2512384a0a4164e113414e29d8c8cd0a29091919a513fa764a991522867f4d5628f8a909758a270976b54253211191533d89be44f633030a69767b0553852c8450e422867fa697602c113522454bb4b11524399890a7ab105d4cc042d932414e2ed3f91913a54c5c7696227b6b4ed0476921b98c199cd63f07)))
(br 83
(k 7 12 0x15e37902fd0ea42ac40fd1712f217e9131198993990a8582a502257b354ec4961f0b10ba188f998eece3367e2131348442d22b18bb5411e7f8b876c6d6210a4b9ec45cfe27cecac90f27a2f0b909195646f216ed66a642ea524b4cd8594a4f48bc2daa253037e88b8ff6f43ca1cfe3705)
(k 7 10 0x8f409d442ca18990b18c549d46b40bb4829aa0fe92dbe0e20f0b4b85d2246f0bb074eaf43891348438d45353f92114f90c5e162066b1c441d05a1903489427f2728b84f69f21838d186c2daab10fd4e83f6669d03fb05a3011faed52838c1d62bf)))
(br 61
(br 83
(k 7 11 0x878853351b9f87c9db0f9584baf47697a7921e85b349596f119c1cfe362329f858989db2b87c14e74303fab67210aaf28a216c2a68af466727f6a8184338598aafa58f9958371fc1cce23f9843f9f285b353f130799da2e4257a49513335f224a3ccf4cda092517b131f2cd9a8b73f50b8287c902fd2f440a643351e20a7f4eade5303)
(br 79
(br 133
(k 6 9 0x828ea5d27266bb452cc29399a47d0931c8ca596f12a334467f17a4c92182a748c8ed68935838d275a19cc4653230460a4b7f35919496870314b968d190884d44cd568994158214d4a533093b64b13)
(k 7 11 0x424fb4944264649606b724e45e06fd20e7e98241c9abf5230973f9f3134ec7c8ca0e127a3a6b218f84341c4bc7cc62544ecf6060849053a57adc8fb064628e7f232264fe9ab06270112720e17e37470767f27a5fc7c8d85a99b1ba383b3fa3e63a18f94045fc26460e63e63e1cc61334ff4327aa1c645151ba3cd44c84cbe64a6a8f956c9e26ed))
(k 7 13 0x91c04102358da4ec64fd80894c4c378ad40c16164148c92585c4dda31430bb47e8fd76a647690762a5c1c503839fa9d1239083b5326345e270b5e831984329428540c509d4244992844254b8593e26ed6aabc50c29c0e4a2461215f093a8bd17a75294af8084857aa16288299a4a8399e44c60f052bc93828c14c2ad48d0dda27e3b90c20b2b5e9cc7da4a849093f52594c0d3ab7)))
(br 91
(br 76
(k 7 11 0x2c41fca73ec14c125683a5e4647d2330382a744950d9483f8c2438cb34478a7584a64b5254bc18b41a1a67218387cc84838c2cd09d42d3f058c90f4bc83ac4245da31c16566f21682a84275052c52206d90a0a912154e65)
(br 78
(k 7 11 0xf910b478fe42686ed1628787ea38919db093e69a51202237078492542c97c0509769d4908799290a42484c84febd28e4051999a1619aed1d54e48d4317f2521365242fd3f85d13e510da7515257d274f8ee496074129c3f8a752e1f2b47ca494a42938a71fc66b5894a429f85a0705)
(k 7 11 0xeacd0cd08a7d76aa48c83aafe02232cd76858c0d0b11b4ad623e59a512368092581887c6427d3e1675236b5a1681c154e910ea5488494e369d50a2f482cac3f98c76a0a7548a843e9822c59a1d4c1335020fa539da2df3329c99bb4477323606590c1d622f4b124f0580882c6dda53d070db5985d0d229f)))
(br 79
(br 131
(k 6 10 0x9920a7528282a743f89aa74e2b1141318369fc435234d8b8a9464ea53d1e3f5194c85fc951347c4cccc25d62829fce2ed1823b4b13896b0feb59bc96a72ed0de769a44b4723fd65330b)
(br 71
(k 6 10 0x29c7686698e6a8cccc8191926a465ab13af83f633338b8928ed999051c5179aa444864b4185dbc819254ce161625d266ed0ba76a074f8b93c76922244b13189d5484ed04d327)
(k 7 11 0x68c7ccd17efd3049097e42e0a1d495205824148121282ac47e91384bb5aa4847ec05250ee68c4c3f6024856184c7c389019086120afd4ec647e8a7c8d473b4695664b0b4cd0c40a0a5f929344811fa84bb49e9a2b16a8fd4148142d822d7493b48496a9d11fb992742ec265216d11da4267e8fc65331b)))
(k 6 10 0x2741c53b0722e829051be361bc9d102fd0cd44882a052ed55e837a144266a42505a18e247d0d85b55621da2b2865712ba191b14c9b9563219a89c958a7e90f21e4f092c3eb317859bd32a7)))))))

set_option maxHeartbeats 0 in
theorem group21 : ClosedState 218 (0x2c0801000000000000000000000000, 0x200000000000000000000000003f2a2320200000000000000000000) :=
(br 73
(br 148
(br 83
(k 6 10 0x22e44e069522e819f40da8f1fa81a058a530fd3e83ca3c87adc3ca0afd4a887a067ea3d8b2b08f8e89180b44549018593d4b479415fa890899e8358f28f29295d5e264fe0a3447d2259b19)
(k 7 10 0x66a3c2551eb10613883ba4a28a658a1167d93258cad2a334b0a96793eadc23ce2175a2204831ac29a56b16294b185031d47eb143ee2658a351240cd52044be3240e265d3e83095357162414fd6a8d115d309534f2a32347cad2aaf))
(br 106
(k 5 8 0x82ac44154258adc4941ac9996b4482c6616af13d8c84763f197e93d4660aa7)
(br 71
(br 162
(k 6 8 0x1131fa57c5c8e88782cf4445ea3d4ad9eac4839fa152af22ea77cb1455d41839ea13e792664a416330b05bd5cc63b9274f89929e0b01)
(k 7 13 0x1313d48b835c0cfb8ca9c7c8f920f2158cf41f5f24687d20e8ca656e21e4e62ef953b1483896a9ca4a7b417a83cc4453a664a21e330b2ae4f94f0114e85a0305132466068983f5136f8b8a52067a48490cf56214f46453cadf30f23229a998ec0c4c95f070b121e7953c5d8a4744ca0e7ace483c8443c6616294fd1f42c55e28a360229c8cc2c46c060b61))
(k 6 12 0x2c41e532508993eadc8fade9f96ea712a4153920b072547d1f2c50c68ba0a8d5784492a58c1d3e27b0f0a2b7538951e4a92c422719858712c552af11f3d856d04732a60e9f079548f65ba9e8a81))))
(br 83
(br 57
(br 91
(k 4 6 0x10513e4cc90a964fa7c2c4dc48ca67f03)
(br 133
(k 6 10 0x47c9f0a29354148194d0d1b4f8dc50e3e21414e97430968fa793c143afd9d531d9538b87b1a2114ca8cd0d3e7f)
(k 7 11 0x10540c1fe6681a263563f6b13e5883f4a98bdbcde2269f11366ac66a44d2b4043f6de3fcce228f18a9b86e27d2b3f93f819ec4ae32040cfe531d133198184f4d14fa6f6f038c0438be43ee42969fd3f5f898fd0a3ca53f018f92b233031194fc4e0b431523363247517465f613faca7a26b3d12b6b25ccc9096f3073f3dd0dfa19b291fa8ccf60b1b)))
(br 65
(br 64
(k 6 9 0xc518a651f67e8ca40e0a195059ea24d12822c4c21e55242e72f518a3148690847a869bc747d8991d4a60a224d52967b19)
(k 7 13 0x121aca2448ac42784f37a644c890a26cd58885d0c89a168bccd4a2c44161e2a44145baba7e174313ea79392bd6f8bcce8a1bc3d83123abece616a59ba3c8f8a99e935b19398593f19b1f42e2222517465f6184a97e88ccf60b1b27a0b73d8c9211533d7e844cf60ad50d119a654f9220fe5499448b15622a47f0c52ed643ec45323f4669435e95c5e8aa4899a650fb82b551329))
(br 61
(k 7 11 0x1330f0798fa373f20b2b2326289cc642de7f9c835517378ccf60a23e02272a1a3c66a421fcc59ccddf23e52b0fe6aa2c42e720e250cfe33308f966a7e53131f24093213242d3d40abc8c91945c8bb78a557a3e6e3147d0ca4fa540de575ea243790b3f6229904f91c2ed0e263c92a2f49f9ea065303)
(k 6 10 0x1171fb1b0a93fa36b7202b7854bf50122ef99e88f216423e59a53081356d6233058d8a527d1f131025288ba169f4793927c95c3d6f03))))
(br 79
(br 128
(k 7 11 0x5b9ac2fd13889f22d4b782a6a75132b112199842e07434184c984226df033d85e86558a0c58a547b2462448d99adce729105858adca421d0c82a0642c36935c59ace7539386314b3d2221554a6d0d68d898afc0c818b116e6b85875afdbc445353a9632706593843aba0c529123f5313aa2e6613c4cc9c389212793d1b427a364e1b483abca6468f)
(k 7 12 0x83102f51114a4d541bf45491f1bc995092a18c1d92a7312a828a547e7a838d844d164325502256523d44ca932113d8db4468ca43994a1055b9cd422a5291a254c6d07193a88313d466526511346d163da048f44c2c11142c9b491c51e3ec9913da1be52a414829f7311073f94985a548b80cb3366c450b11f17a292119b118dbd506b1))
(br 91
(k 7 10 0x246819d41fd429487d9fc85a532340d1f01042d1f1d3e542c508f29a064cd0312a264378fea932ca481810d4a6b99a3e022547e99a1fc218a68f998cd81a658a8b099a3c8b80899a3c7f10516a2c9e51e414ff0b0692363a235f2c550890a0a8f0767f2c42672183881a163ba491b40d0b9b90341c4851f0b92b14378a12c5053f87911ab126626f2f469ad0547c053273)
(br 87
(k 7 11 0x4a4378992272f948a547c0431a262c313a28756a8a50c69947c2c4c83586f19512999492f48c1fe2691a06a50633fa351e28ea2a531362891c842260705032a64c651d162b422e728982c4e167b12a247373f97a4cc7f1ac3fa351e2547f6288122682a34bd17a2a4ead585888a54a09bc4866e94bec44a626288f7ac5d6283)
(k 6 9 0x3f440ca3a3ef950b144788c9f34511682cdce621c39a2c9ba0d53010551ac7f3da9418494ad52a2028d11199a551e21cf5222a09bd06b1))))))

set_option maxHeartbeats 0 in
theorem group22 : ClosedState 218 (0x2c0800000000000000000000000000, 0x200000000000000000000000003f2a3320200000000000000000000) :=
(br 88
(br 91
(br 57
(k 7 11 0x424839f284a741c60e94898c3df2c511e6289b2828f31692194c5212b7a168f2165350926a6e6e16a66a3c4cb14e22135310b2d53962c0d4f0d10b94888a17295a8a694d8aa53238489b24242e52c54c91112966c6d4ef50b588a0e49c84a73378189cd1c94c2494ad6461114a45a2a46b98a3c204d69f9984c93331a3caf8eda68a79490a242ed15d94a430d4ca458b01)
(k 7 11 0x93d4d0b1226688f2bc913368663088a1b270de33ca6a62de93ca42d65301858810e2b512a8090940a447931c0c204f2a685a95e48847c04f34912b093a8f54044e95efb1ab091011c51e468c5404f2b59493323103949da4a5221f71543d11252c525297a22f50714c9f688c359a48509213050fe1fc7986ca5aa93))
(br 86
(k 7 10 0x25c8aa4e216cd8888f244a73310a4f92e63066a3c3e59a9f2d88f338859e485d4c9f4bc4c4b8916283fa9247cd1206a73c88f9e533112462ae2226686f966a6c23cab24f2f7c88bbe455a662243497be58a93)
(br 106
(k 6 9 0x12e8923d5611f034dc344488f29ce621c9d2470d4dc24828a91fc5aa0a9b84853a5d42bd0a3a570513307079a4c454245ca714e0de369c5332113242d4e81ca61acd)
(br 76
(k 7 11 0x4b92f80820c8250d14939372108326ca78dca5eabd20e0df07aa883aac6d88842cab83c84106ab83c45a23e483c8447e17291424192b57c94c2d4e23c8fc6d294d9474a41e64e8bccd57117a885c8442e43070a720da20db052c88fa0c478da79216a738c461acd2028b90189890c044b60225e42ab838ac9daa0c35290ed5594e42841a6d224bc8636c5)
(br 71
(br 136
(k 7 11 0x1c47913618d568d07946cb4506170d10d5a91a2d6a2206b53a8f54b498a362a3449186b39ad60244d230c61ace6b524693a56a976898c8c6302e9c48d2124498d6a3b48d549cc4883d49e8d54aae66bf27226655a48a1a9c53cac4cd570768a1a4c44acf34950446d4f291521493cb455653ccdeacd)
(k 7 10 0x42e52f505d3c90255d3629ce7091578aa1a435ea8284b48c4928612bf13608b9e556fb68a52cd2425252122f297ab149991b3991b293214144691554cbc8aa4244ea2202893acd57e4550d054bb6263462b011123cc858a4d441aac5bd3355c859b07))
(k 7 11 0x2a42057e9f13a4f876aa4485a213568d36129d5fa0c549028d9214e9215e99a9b11786a4c3353e4852617f010f3214253a22ec5106bf869131128588962c844497f0955853c344193950aac1da8fa0e1a3b5271da84c4d56bf888fb0a99fc24389424aa7c6683cc858aa713f9c91a5e92162826b353e50483b44454bd91c257e83216628a13d4bf888bf84aae3685))))))
(br 91
(br 128
(br 94
(k 7 10 0x4ea44508eeab1220c705a1891206062fe469b1394860e878294af3ecbc4cc843b952bf9983fa06068b028c844dc1426e46bf4890507f91a0642666bf50840d238aafd5212f48d43878a185c844ea1e85c153273)
(br 98
(k 7 9 0x57a3494839e2d569d055921a6a75f276a844684bce6797692f03a9e4e7210e6119a9a47034dafe5291042e53594587d1bc6507d3b4e6790ee91a74428853987f4982adb439a46668b9084286b1219cc1e668b05f42a4c54d2335919267218384ea046b879ce5e99)
(k 6 9 0x10522c829cc196221cc9d1169b949d4222793a93aa10ee26e3fc0c0e2818c88d8a8715362333458751fd072224464f3307f9b91113b2999c0c94909a6c8ce6a9)))
(br 84
(br 73
(k 6 9 0x454e2ad142389e442d165392b768fb11b3184a543d62a14f35878ad4c50d11eaebd6221c40f3291d4ca38a9c4cab632cd)
(k 7 12 0xad1f4951c418e2a7c86ac1e2244441e22ed4a90919a4aa9e621e49b88f274e23e54ecd252768714eafe33331494dc869c59a435375f9114252a4647585919102bf2553a3354f0313a1f4318533ca3c464b6466667776aac51e4641d099999a1d61621abf115335eaf9037a84f21327d66838ca438ccd7f194e90b46c7143441d7ea17680caf588898a3729085c452275236998cb354e73))
(br 80
(k 7 12 0x2d46aa4435522a38fe6298c2f4d53f98a85c8c84884a767a4a88cb560b032460f25f8c2637685fc658a0ea628ce7985a6c13ced4882f4ea91314c62bc4894c631de66ab1da3b6121e5aa0f2ed629095a829e0ad51055ebe41335fc957b094e9cc354f214982b553a93)
(br 76
(k 6 11 0x2747ac24569ea3b476cbe3225440cf594a9c39a320e69f86875839292869cc6439a34308eb417ac2c1c63292bb622cd19a4bc4a85353c84f58786106b3093740cbc48d3a66c8632c5)
(k 7 10 0x40d239490556a747694e0fa40d2b254e8954bc8ac155ad51155f8fa56af440d3a1294aa4c8a8ad9e9ea9d6690314e7310f4792a631254d94e4a961464398fc3d8a7399453b29125455f687aad8a0ad7692340cf54eaf44a5262664ce5f194e89b8e31976893253032530f53b3522f9)))))
(br 98
(br 76
(br 85
(k 7 12 0x40cbc40c4c42e263b59aa120e41c8eaa52a27e87c6d2541d9a3ec8cc1e5e3ed0f89b44509da12a66c5d0f12fa8c4d02f908f85a0e0ed4a503258792541d2a04ed04bb191030f9788525b0789c04a389351cbe3b4938784cc868124e58672ed47852cba9797c49c3d3a1079fa1e4e88f45b4446526f9668813b43990f89a9c4065f4724d2f21)
(k 7 14 0x66925688cd7cab447d2594929496b2b51fa46da220c9b906cd8c91f41e02a91199c91f296872529509e20c734e92b4bc85fa23ccd0d181c349b29e4d84793c4ba06322170140da2831224ba4c6684a559a18a74f26c90c66027c885c043365213b3f8ec0da273928768cda08ed50c64418e64a5217ab4636a7))
(br 85
(br 124
(k 6 8 0x1391139ca8415c933c97e28221d268329d258bbf489844e66769268b5092724f1519b172870f08b448bf23ccd9cc4d02ad)
(k 7 10 0x41cfd409271d083ccd7e8785fa26855791b41d9aed23a13d41768839332c2837ea0420483a37417ebb51ea917a20e8b7685e9db0725276a3d530111626b4757a5e40495a185ac044a952174814a5357ac6c10dda9a890c06860cd40cd432a82ed998952a527074782493b192344bbb55ad1))
(k 7 14 0x8141c267138391333616ed10708f8ea857e1eb1b2b54ed11452d4af83c042b9da8b94e136af5088f06345a055af92022028f7e847486912ed13a5d255a246480a55530725e5484491940c5df2fd578d13343b6525089ec655214223d03177cbf54e28441e32468812172522643c35dad10a14785121d02f956a4c2fc5393717152ad7c84dd4254c7c4d925089cd516a94ec1e02bd)))
(br 95
(br 84
(br 86
(k 5 7 0x11b41c8daf47ca228f97a892748c909446662330744626ed)
(br 71
(k 6 9 0x4249aa3b0744412c83469fc84a3248e2a94a749a9fa3f48d1fe230112f8a9438e92f84855cce320aba0a5f1980850c65fa233334bc80a9b2720286c8c9993349c9f134ae22ed)
(k 7 11 0x2248ea741d5024ebb41a31b27506a51154eaf4449da20d3a253015e88da0d4afd13a3b556295091070d6891507340a7440bb63209b76c644090320c73a0a749a8a3a6a8b8a94120632ab80876c648c9358fc05fa0d15297a0de833fc5420e7dcd420d4b418c88126a41a34bd84a763645455893b448b86c044e52741e1a44d2755bb62285)))
(br 86
(k 6 9 0x1ed1b1514a415124e88b14199aadda2f42060a8927444d1644d56ed8488fa244791655bb622a108b479564dcfe4e89d8f845420a932789a2ddaf9)
(br 104
(k 6 9 0x4e9424cd3f2340c1237da962a1f6a542c6c1cd6a4655613a55cd4ed469132ac4893a4d5033584ec66664d4753fa0d4b0720210eed508ed2d53e3b48488b3da5556202b5232af115669fd4b11)
(k 7 9 0x10947c5592111684cd53b0723e47e0e26ca588ad45799af9081a744e912bd8489d2ac19d3a4255647e52fd084cd60e4a44dc348d88845c0c5e838ca51a737ead6029103c8c311769015288fa249d13383bb423cab1fca48ff0576c459a4042763e23f09768a39ccab0ce9d80bf57aa1))))
(br 94
(br 128
(k 7 12 0xf76f418894f9369d121a190b236262a48989f2ea250aab23eac8af9789b0425069d4f9431ed4e13d5e0cb0909e8555a24558ed2050ea190bf4359032263f6528b4486522525107495069d4f91f23e85c8450e4325539592524966f214153699)
(k 7 12 0x438a7176264288998444e364bd5e8126d5a13e7f0ab8391f7e9aa892baa5844906fd3dbd4769aa4d8ed55ab52244c99a5e89c7d490834e94b1fb2153bd44a54e20d3b254c876aac20440c2c47e62ed7e9ec415364489b2addaad1127694e9950c2424e49e26ed0e29d92840d4e3b65255a242763ea17e81e51376aad5af9))
(k 7 12 0x11347d4e0be8d4d4226264a8f34380840c89a1a5455a5a84c4e16084a74e69f09f2360244e167b83846ca4a71ea4ac2c52e17072162ae12948ab408276130b4d42cca51b25039a56162552f80c451e1134690988a9d5a084a7a9b3ac2c40d364a61626626cab929ccadab2874bc1cd3e57c4e129d0e62368b152a19cc46a167b89a9daab5))))))

set_option maxHeartbeats 0 in
theorem group23 : ClosedState 218 (0xc0800002000000000000000000000, 0x200000000000000000000000023f2a2220200000000000000000000) :=
(br 141
(br 88
(br 75
(br 137
(k 6 9 0xcd470ad214c623c535329f9387dc9c4bd0fa690f9098d8a10f5c98a3b53251779ac43cc618e6a18c7fcad8a1091e8b98694c408c53a95a4c98ddea7)
(k 7 12 0x12b14f312521b479215db4d112428859a8ad2168e26aa3a24851c8f10d7092e86d1e4857691420eb99a90762c848390f77c2c2266a54a4e8592f43ec6224a721644ae453972314b9b4d8d32730f23385f1e4811ff3d5389f3fd4d41e8e12559dde7fd2d4d41e161112051f291351eb11628814147a9df1194d6c1a27547d1c2136f3a892c25de4467e20b3d87a9c5a50f77c2cc643c4494e5ca64e743))
(k 7 14 0x4346d11354a2426b093fe4a20e1a3fc9995af51b6620c62a6262d454c26873d02fcd184cd51a2658a1a24ac2553330cd46936227252d58a42552ed1217fc2e0e1b48ba447a8a95f98b3318b138a99c288c520cb917e629460e2e4348a184972cd368a94489b04d9b5f7311a31513654a17070c64d9525aa25aa2e42fa2462a1e18b3f4f8cd242c57fc1d3273))
(br 98
(br 136
(k 7 9 0x509326708d688ed215422434d4c9cc0f67368932b511e4cc858a87344aa4898f52667ea847a9faa99884192f2fe66f58a87accc77c8442a54bf44d128b0b28c8ed44844bfcf5688a1a268f549630fd4aea63d4efa1c8453b3442c4d3297)
(br 120
(k 7 8 0x115224a90d653a670f15b2fa4b070894389997cff43d9a8d0970955aadc4092ead7f8892dc16b3122502ad87ca49294344d1e44d3e1529f0e641cfe1a2145499c977f88cc1ca9a2697172899135685142a261eed)
(br 104
(k 7 11 0xa90ff8ea821753976883a653a4cd135a8995499c4860e454b7265063ec5fc1e663ed0789a2c90a263fd0722c46ad56e3fc779ff214fc4853a8907fc866624333928ed899214ac1d3273143478ed5687fd0d1311d7f9db0f1137f8a3a9b1376c853297)
(k 7 9 0x29c4d5f66713227e839cddacd0fda08fb9a9da8b2662f50a4cd297e883d05324fddaa915223c851fa4660ea9090c1d1e4cad4ce0857d9fb3f0b57ecc499a1e4fc1ce643cfd4647f9328cd045397a2268f3f5db311fa8e8fb9a8fb5e83be175951cff4cc852eb9))))
(br 92
(br 118
(k 7 12 0x8799a269126623e26a901ee7f3721c21a66752327e9ad2249c98bf56a21c75266a55499cb78d598a0e21278a2412b4199c1e1e1aa5acc5de1fa872874b1197e96f051317e9aa4cad42663220a83a456ecd10e3a912a99f9cc254da165093c90b4083688983b5485a64334da4cd8ce63bc3fcc6779ac43e3243cad2769977a9e2697)
(k 7 10 0x839cc3984cc848cc252e89044ca52243cb52247d9fa448b59e844bf47ead4cd94cfc7ea7a16afd94cc4e64642270d9d93587bbc4d642fd1fe8c9353fdde1e49f9df217eca48c9fe29b21778c621eef39c2d2ea7))
(br 104
(k 7 13 0x21a23a0c779cc099bfcc641a44a93387fa1f33083c3d1e4edde83458cd0a10ae839f9de91041c1d9aa939bb40336533f36a2a734882b49536cc51507541a9516a71160e6fb4eafc9988b16e7306abbd1644c569aa634b8e73d10520a5d9a895a1ca54e12199a2c4e99c3fd12839ce16b5)
(br 95
(k 6 10 0x17aa90f1266a18c85ea228554a2c22e0e4cd138a894bf5521062462715089354e62de2a5484296e7350cce1220c54c4c6a95b291aa548735bccde29d)
(k 7 11 0x18d5a41c31ab6129112aa913a13f3bcf2ed29ce6a107d3b5072327694b114c82451639a9ced788ff2748cbb552cd1611de208d685769ea3bd135684d4ed31c4c4c61eef448d5122b71211d4cd768ed4e99c8793e2251e8b077cfd1522a915b8ed076bf5069d338ad0fd76d144c515539128f45c254222aa113af51de2150623e268905b2453342d12266fb13e8b4e848a24899faa176c6552bd))))))
(br 137
(br 135
(br 98
(k 6 9 0x9716b3d4645885b4cc8b9a9351f5251f28b11d7c9538cbb50b0708110a58a25f29289325c959cc4991e8b83a643b5a23b4a596a97ca5e2465312634307d45a25f2ad)
(k 7 11 0xfa4d48b4489a8e73153b544d6624eab44c93a1ad3323254942d507378c95da29620d5e39a84d11f24d4c6ad58b345a90940417421552894595c4495e4588942cce0e13329e6a1133546c05aa29c7c8ed84a2429d2eb156af41dd62355da0974490739bb6324b424652d577899a56ed10976b5552b9))
(br 87
(br 131
(k 7 11 0x96bb45a18d2b2ca125b1da62926416168b0cd20335a392620217d1c76a4d524849689f17a8b90c06161722f673013c435be449478ad6de8f06b498ed42cda496428562d2c1176f858c642c3998c8d6a88b27239b14b3ae431af50a4c917147217178088baa53584a2208babc2c9d8ce7c19c2e98c738b868cd454b1411cc6264e70b45dbdda4648cb34bd00e5276f0a1a693b7d42b15f333)
(k 7 10 0x7c88bac69a8cae44cd3a58b3450886bb57212150b15f218a28c54a5a5cf95883b57297232f94cc9410a80aa42a50ab15f90b1325490b688238e65750bb450ac59a266f90f9958a944ac416d12485423e66a7b1f21f35736845d134d3e64212ba8a9af999a158b112024ea6a34424612b976849c6d82ac484bb4499279a8bf46c066242c5fc054a2a432ac466a84274a18cb462ad5))
(br 75
(k 6 9 0x2d4bd2a45a97290c2c2e4852653e2d49947b147c886ac49977c945c8c520aef6888d24aef849f2ad03e5db254c82253e5b568c5888c515a2b58aef4991141456a227b0c545901afa3e1727)
(br 147
(k 7 11 0x4c454923151aa56a24888ea0ea4eb562a15231a3d1333097c54896a88d1f2531dd5a9311256ad44650510b1319a98d13016a87c98ced56af43e5323c424e66f95688542d4d2033115a27d0a11e56cce6af988b143e58a0f99096ac53d897a2427d8af94c89d3b45fa24236022e4b5768b52a5633110197890a849d202915fc55aa73)
(k 7 12 0x9acbcad04066a8c98c8ca030b143254791912226a6344c05aa424f956af44989a8a18cb54849e2ad8a84051b3520221dda2353b190514eaa60e2b4478ad83c648391ea944afc1f6ad8a9122b492a22afa3c569122f91f2f7c875135bb98c2f6030b15b3391f2f08f5e895bc4a28f301465da0d34d21c5f1e28988afe0ec5)))))
(br 133
(br 75
(br 161
(k 7 9 0x54b1488a4ab105f5ca4c8ca4233623630b17a8a6a7cd580a3a163091355cc064a14a62c04588ef3f6029287727e0eb990d2c92a32908fd356022a44255ab16687ec045899a90c458a53cc52243d8f2629134d0be0acee9303d6a9fa354fda69cd730f)
(k 6 10 0x95862cae1e3550927a92cd511a6d5c5496280854c3d8a29b275ca3c8ca430722241ea6730adab83599a54857c45635741d8a1fa494fda694ca5c1d7293))
(br 87
(br 131
(k 7 10 0x24b3948453cb7432868316254d2b5ca4c90a86202c522eb949d2c3445d9085648368adc88b152a0ea4490142b149294190af5620fa50c9410a7388a54888a18ca0d9a4044296b2119b192023d16f90d057333)
(k 7 10 0x8299aa1132b9086c8527b1a0c2e4ba0eab9828a10eab93459b4320231420cba49ae642256b608f58847ac450ddf21a6b16228902de9280c851e498bd0b768b3506a50bd998a90a94a539b192b99b456e2c433632a120ad16a81a32bb19eac507b7ab362315))
(br 135
(k 7 10 0x1ea959cc5e99a0ea539cd734312645880b54ad08b88b1440480bf4e6b9a6a242565b2b4d5688cd2d6222f450e42b7808486ca50cbab70835bdde32a509e8ed8cb545265711b188f092b451976ade6715)
(k 7 10 0x4845e98a90a3c4e52119b117f868a02b72551ea515a6a8f56294f13909541c95a2ff5bc54202909e49517a4498b4f479574f8cd202bd7fc1c1338ab44225a2b50ea18d12bd22a41b151e1134d223154f89f454e727))))
(br 153
(br 87
(k 7 10 0x58a348c8cd92a649a9f22c58a8a8b93e535909254844ca7633072022a44488529633015e880a158a214499db3109ac06128ca2476c1d72fd20e13b5322e12098ce4c5b193acd2624054a335f3218c8345272b0a5688d1668934aa2e2ab7)
(k 7 11 0x17f431f32f1323456e17c5ebe43f57a5fa261214f3116e0992393ec592be6322f47ca72ad11e495090fa4eb45015fb54549a29c8a934539afa9e1023e55acd15a9cb45fe2a4a6b457eb78a8a13e43557e2fc5eaa4b784c54438bd27c17d26bf4ec64688814e8f962c860e8b))
(br 87
(k 7 11 0x29423aef4791941cf6ed1de27eb19eede570b92e880af4b982883bb4c56688f588a2b34b1ad8628fd9fdecd68312f0c5409da18b5335c1c17a818089fa0e81629212fc449425c95ddafdb79cc484763165e20e7ca7ac54565619b172dc80a62fd0c54565626468add17830b73f66241509a694d39d0e4e04abe642c52e421572fd12240642255fa66a667e93)
(k 7 12 0x2032123290c1c21325173196a85397453a053251e0eb19cc3fe5ead88ca432f0d50be99979cd4f4304a65ed52427ea65075c86d1654cc8490a02fd62a4c6289cbb56e3bc2f9153e6e6bf4982e602485626290c17c7eb15de934b8126a3d3686b918b250ed17ea3c057a15250c658a51d431a57212180af476ae6621dab9a6bf44e9312742d52984d36863b44c68747b1b54e727))))))

set_option maxHeartbeats 0 in
theorem group24 : ClosedState 218 (0xc0800000020000000000000000000, 0x200000000000000000000000023f2a2222200000000000000000000) :=
(br 129
(br 88
(br 146
(br 75
(k 5 8 0x1290eb093543a9f24ec3c98c3ca872956b1425269809f2194a184819613016a83fc247fbe55abd)
(br 124
(k 4 6 0x9515abd11e1b43fa3d8a11a8f5eabc5b97a9d)
(br 54
(k 7 11 0x10114910f091533cca59aad0798091b9497a212949e4f16690b17b2921d6ad516a579e220c590ce791a3093a8b54249e911ad8ce79318d13c4b51dc5a9a43996a7fa7615f6721e57d6e4698964388b5336621bcce7994adc1df015e8f142c68ca59a99)
(k 7 11 0xb723cf30f07933923479fc3491e87abc1a434ca4c55b8c51951e4b4318ba791955a911a248aae568d1247094796e9d21e43ce63c5093f883194a11424cd34809c55e4048a8bd80d35222133d4056a4245fa121ad6b014e94d1c49d0d65793a4899c8699a315e2849fc6b07))))
(br 131
(k 6 10 0x12b48ca098b2d13251d6a3162f111f64f62ef9020d7a8bcf66a9194b46e63091429da6229ac50febd2041c57a9d3c42f5579aa7ad591847ad65b01)
(br 141
(k 7 11 0x9c96da4c552926e1236892b15a4844d35154fe7b094ac4548acada222acd0cd8ab469245419ea61b62a4b89944c267aef16a2d55d506161594b56ac53368e19b3d788971845fce45fa97416889722b2384c340af094487792f099e8638a89bb448ac5d8a1b41e4dacd0dab55b89125d5b31)
(br 136
(k 7 13 0x26ed119a2fc50b369212ea71334f6285496a8f3542251eaf0da7315b890ef479ada32b0da16a8f2651a2de5b0118a30a125b44566ec56892d5a8409b48bb155a15ed12d56e3fc2dcad68ca657311a24c894b346896ad507f6691299ab8a92d45aa243aa5d1e25a912d457b445aa956f0d)
(k 7 11 0x1b453b149d25242e97431f2858a53e61e29cd142486ca44e8f2a50b5869e2435a248c94cc6126d12b8a8a787be69a081689b49d21a52ad672b720a3462a24694b461216efb2d44e5295ab442654d9189556c2d5122d4db3794c261a4ec3f922528bd4b9179fc9c8689fad5122f52f2906d488911226723d7a5b86d5a44796eb59c88f17e4e99c47a5c3a97a7fabc8e02d5)))))
(br 98
(br 76
(k 5 7 0x344474a17c8f9a59e45481fd123dc456a9523220e817c8f90fe539ee22cd)
(br 124
(k 6 9 0x66d0c8e8bf8092b070bf102cda78bf12640b362f111198b881538bf2553e2857afd051652817dadc1e45ba545bafd0205724cfd1fd1e5bafd4325)
(k 7 11 0x202bf17e78a02810cd15792afd424942bcb53dadda31d24a103017e8335e29f2355a07917e66a064a3dbc424a3aa443d8da81668928913a9026d5fb456f29020e8adbc7f92a8483845d1ea136c057ebd094b456e2147b1a2b7ac84664a0fe8f8bc1c8b92646a257e14e8d2041eca746b448b97e40a8483aa59b11)))
(br 95
(br 128
(k 7 10 0x5bb443a81d51e8946ad44fe4a246462862a1a2b5368912d512d5047c952213520f233fa842dd07a990791a448606b4fa44839357ea84da28491ad48cbf48b8d591c1d12bd11245daa4eda245c86c44fd54844cec1d51e6a9fd6aa5)
(k 7 11 0x2f4f13446aa247e8cd5bbe46a8cd344f95ba4c5e84eaddf223288a3c2ae6d11b92a453a3faf448a0e9284de82929fe32d55083fc8c85213070ff1154822542d506d48adc4e8da1aa9d2d8d53fa95a315))
(br 94
(k 7 10 0x2051511b41d033d1aa83b3443c929fd0e12287a747f6688ac146ab3616a12321fd9a4f440c2d324c5223342b4fe8708cc6d254399b0b50c24928893353d539258abe423d15355121bc85ad53221e19e2efd24ad51aab790f2b899204d70713243c8f23292a469d838b56acf422e8cbf4d5449070fe8cb55424cd650f01)
(br 102
(k 7 10 0x20440c950721613e7f43e2b111075487f50b5407b92a8729538891a25a61249523889ee169910f688813443e69a9913e77a441ded1266470b1231549848bc4f94e93d1f29105b1cdde454a51ce1ed12654eb7)
(k 7 10 0x1011ccad21680a3c88a9410e890a39ad5e24b4d3f9ec4450ea5858890f67921e02d5202216795092624a8292b093c44ac053a1d5234544c8d55acf48a94a454ef2bd2622c1e67a94ad54f05057a0e1622d4e49a55a2b7))))))
(br 133
(br 88
(br 141
(k 7 13 0x4e99a54c8c3559a8390720e53a1861274a9052a0f5337a1e77b350643c5e8eeff15216ad19bbbe46670890c321113095e9fc838ff455073688f10743c8fa998c87c5d12730a4c2525a59aa247095682b4da83d2d9a4a492a3d8a97)
(k 7 11 0x50ca4c8cc50919de430719a1df2394ab492a529087303bc0613235eb544ba0e8ab2612f4311e4fa57232d88f1298aadc4b90d8ab5445e022f4cd90c1ec645c4f9078b9cc4f847d1ddf23a5abc20d2e0715a8fed52949590944505a9a5e9a494335eb1112b49b562a2bc478d55798c4057f479dc23e221cd6e9f91c9c2944a59b4d5b8b51124bb147ab36221cccd0ff94c54a598a2532356a5e4b0f))
(br 94
(k 6 9 0x25e0a3bd9a87850c6c6ab35531915b4492191952465054884c9849745441a468733543091324b8b5224879e9272bc4890744a5e4212ed508357c1e0b01)
(br 98
(k 6 9 0x10f2dcaf0af66c444a8810f2ed90943010b7398949298aade1e2b456a7c4a6468aadd5e19ab724644bb433891ad4e6ff8db442bd0f49aa42263620f1b43ce62251699)
(k 7 11 0x8ea7e36732221cd276aa2419c7346877c6caf6ac8c43e46a522a8083a9cc8cc154210539c6d0f0ce0791b4eb2339ad442a1e1d64e8aa2c9083bcea6d91893284958aabda2b70839db114c877a4622a9139c6c4a4ce39c3da2102ad3544f96ed11373d90246846c65aaa1111399122228d089409aaa19192183a655ecd))))
(br 141
(k 7 10 0x1aa48d3abd066d1d7aed1432b32392906c517a538bd08f2757aa18ac2451ca76698a23c715f84e94ebd84aa42de2a54c8b0ae837688d2dc9962b445f91e8a82457ed526425347268632a4cd38a3d123345e8658a9a224652d519a9936831ab4345fe77b544859a174ef14384c957a8f4b8949ded50734a92938afc56b14feb1)
(br 87
(k 7 10 0x1a24a8d6c50e653a348a8a7549f23f602bd0cd41a46b71158292a5f854c348120e3e53a1ed0740c5c9395a7eca58a344a966a4c66a52242cd16ed176a02991235e8f948ccd4c884a1a49d09919298a9b4f95b92d48d2542424a8f2667a8ac860eb1)
(k 7 12 0x7b41ce6314355febd06348d5a4952948daab19fa5c1f3255681fc8ac643d92691c0542d55f891906970ed263017e850c05aa735e9012241ec1fd7f3180b54a392e404733fd0c2fdab235a96e274990bd2d5121225ad0cdad515a0ef35c8daa9713208f49a46cd568247298bafccd6a9fd6327)))))

set_option maxHeartbeats 0 in
theorem group25 : ClosedState 218 (0xc0800000002000000000000000000, 0x200000000000000000000000023f2a2222220000000000000000000) :=
(br 129
(br 95
(br 69
(k 7 9 0x3543562a7c884c5494be522ad182488c135542444f9113abca4a5c555a531330e34d1e3176288145cc125643b55423543e656444f98bb14285ab1556c1c102ad7c98212948b144a662c11029d1e2ad99a56b7)
(br 149
(k 7 11 0x8ebc51915f1fd5e3453a86857b04d16ac54788a18e8d1888f14751128846b04ad2bc88860cf5f27d9a251a687cc1c35a3c48a84eac50f93790d68abe20ed157c49d572a9f6afb04c60fb56c1cab9073fcd50e16e68c560ab11624955a1aa12c2b60abcb1222ada18454414e6c157d7c3e53a274ff57478cd2e41fd72ad0731fcc268ac56f29)
(br 125
(k 7 11 0xd53145c8ad2ddf20719fc1ce6294f94543a9338a9f2b71a2568f934503073fa745894345c5ca148a98a718395a2e5faaf1433f480b54a6464c526a8bc560e53475414a68ea8296d6e9111e5c88ac1c8f399572e48ea0ad52db0435436ab522245822fb410b12bd826a95a91a19273e51515a7eabc389fa8ab051e244c11823e45b48c9d6f29)
(k 7 10 0x4951d22a8e848be64b4d21c4e8fd529d418af156c5c4887ea457210286add3a10992a1ab75887ca7e9d10dc5a455b2910e94a7e939170cb274785167ead8389a98b331aa8a9b4fd1625d4e22228eb458a7ec1d5e40494a2f2541c4a55ac511748982fd04698b07589cc45e0e23c8b8eb0762abe966b))))
(br 91
(br 130
(k 7 11 0x4fcfb07b9fc341734b2da12458b17dcc43e4c17d84d68ec185c6494852e527b9f8b142e4ed11f2589aa29c94a6295285822c50b4548a881264b1668515798250c196fb5748ca5a214e68ca44a4bf313e4858af94b05732b)
(br 88
(k 7 11 0x43e4a86d34849572b684a7cadc3e4a1c468944689b61b29202435a2849251a26d27ac1068c8dde569465249423c48ca60286d34689b4c14cc2caf95f49d3e455237783295c5c87194a0d5e1dc59194668d46d10da694491a648aca4fefb0da12ad5608a23e5451a2d50db0d28a869469a43d2544436a230d4c8c121e25471608791a28d36874315313ed253462a4c61a512e6532b)
(br 102
(br 76
(k 5 7 0xfec513b291f28b24623caf7cbec5164a21f25436223be324443462325465830b)
(br 148
(k 7 9 0x2b47d29cd121a4953199a2c6890fa6a8686856bc4b93042db464b4b152103255c892c5457c8da24f4d1465830b14e28848d35f231491a55821f22bd83330e6a71aa40c957215aff24aef0caaf0b4944ea1d48d16d84479fe1b45157d2da32b)
(k 6 10 0x8ca2b1112b4c6220ff56cad317cd34938d53e5f6454889f34d9598c8690d8893d848a942450e3ab99884c55fa18a9a6c742a65711688262b929c9f8ed0c5c9e22e4c1a3b544354e85c463275)))
(br 74
(k 7 12 0x202d50b711282454849d63a0a162cae235f152116ff355820ea91c451d12b888a918e3aff202d568d347d9162bc3fda2c185a64789322a5aa0be85984919f29d12b28abd7211657cac076562d60842d5e45ccc2a4b74b0a59241f6ef418ff3bcea5b548ff4588b5146d578b43ec515491557c25a329)
(k 6 9 0x1aaa90ba4a44fc74ea3eb04789aa5ca74548b93a8756a8637c87d4ca15091f21425cb544954253831663715cc74ea22d320fac11e24e932c50f60eb1d60ae6534b)))))
(br 87
(br 102
(k 7 12 0x465094141bd451b4f7291064ade252c3dc4d2b94838a1eb9414f118a85c643460a99ca686c10652833d2b446cae522e454932713c43eb0632d50b9608a6cad0b318b98b8b120c8d35414502ad1024ad1ac19492329c78a532b14585923949ec6094e50cf66f4cc94629271951e28ac5038a0465568c568d6cf60c5939ed164a49943460c66162872912a3ea3468962549965711)
(br 92
(k 7 10 0x8a4e8c11ee17252f285b546a9f2fd2527d83fb14569aa60ca4f623a9a82cc3e5325354d7132c620f1d3e53a14f28c9489306169509d288f925d32435aa83ac4102fd2c67a18217dfb432874b11da191d43dfb2b9484e4a28cb061705)
(br 96
(k 7 11 0x938f1629fb4d161479196a92794c2c2287515b29388c525327a68d51f63ecce244f61227ba1ca4bb132225040c4a246d851e40417cf5e26a839923236968f28295d0e52950b23c423e57296292b41d2a2532b41ce245c9944ac41f7291fb3d4488f3c47dca55a4a42174394a45a242cfd05794a463305)
(k 6 9 0x40bc44764ad10f95691d3e60e224a6a029188845c4483a22f924a8bbc443622d12ec4c7c8a5ca5a250c3e9a28f889fa25711256f983a547c91711a8f8888f3c434656631e27dc5e0eb1))))
(br 83
(br 96
(br 148
(k 6 9 0x55c3eede732668b94b1055cc2c8baba7c50ca1d2e260f69795bfcab82b3d8d11fe7925c4f82d4a9628296e873f2ae52cf64051907b4091f2bb288b42c8f1ed130f)
(k 7 13 0x87d3480c5c8091623df64551195aa41e3175888b973257c8899a35b132a69e32b88b144947fc4ee2222256cd7cbfc4ae1ef1a688b8bcd419b4d888264689e5ff1192a030b1175c9fefd0e61128f14d2d92b62a17437f92534410e75255533d7888f3f4970317063fee3313a96d731d03c5125ccac719a9177e8b985c148e91d6691d9e9132a6cd8b90b4c95723d0e13eb91612da3e0b19))
(k 7 10 0x86854cad1f111e23bd22ad24a73162344811224bac43ebe55a4749ebe5fa344911a254974549a29515248b348bac62223a4ad9af91de7f86b23288a9b0b298fd3da5d32c520a9487b4b8979c89110f4ca5e4a1011e52f3d262508c642d0248c15fab9))
(br 96
(k 7 10 0x1250c55cbec92a7a82bf40d71985883ac4b97d9cc224f222e896687120e95528aba3c20d8a3894c8ba0a55d1e895883691f291254fe96f15694b42c568cd29c9415b294145afb5c96c4494a44d052947892540b355a8b)
(k 7 11 0x1ac4a55b0b08b8399a102f91f20f68b788d7130a9889f2cd5690b2524a6164a42892f0b29c9423cb7173ed62c513a2523da5c9493a1ecfe213494bd0c4e92f255683ac04244f625ca9a583da5c44a45f7296a824b2945e9679255057e83aa2e629ec13a7f58bee0eb9))))))
(br 125
(br 87
(br 96
(br 148
(br 165
(k 7 12 0x2e49692d97a9a4d49444cf4968bf8e8890a79ea04bac510b8e915908d10e2bf249152433d25ea1cb45ba0aa6a4a97c74b695095156165b98a474e26d23a938a1c4d156296e224d1859f444df242e0aad0256be5b8a87b4ae8a205228d)
(k 6 10 0x1132028aa54bf11ab12168ca2b4f0b0a2e268ccbca696e4f9057e87d9084ce5f4f0738bd0cde45d632728612d5c9d48d2b48c9a27d091a1a4e234ad119409f6b22db0882d0c8bcbd633f))
(k 7 10 0x3e47caa4404fa4152a991f282a341f49585962265177ca0a12b0b24244c718cc741531762be44661705a2a043a9324569a1c4a78290ba28fd22b212434b20242d01a5d162e2c53312a58a0a4cd064651b0ba9a3c0ea4bc86162430b4069a464464ea8bb15017c84acea56d4b8bb143a828d7e56484818bc2e3a49d1924f2113f394060ab9))
(br 92
(br 131
(k 5 9 0x15b1311fd254667e49517a5bb44e521958071b89962f21a5c2c254bf3a83b484b121690a553333)
(k 7 11 0x2433f12244e66711031917e8c94b8b8f99590b14c85cac89a43194cc946690a2572752c94ccc959ee624ad2712f68a324251928cce4654c9f15397c6482cadf2b71094653229a99416163e48bcc491a4e9fa67197685b17e514b72722625e8a3e52b48d2c4651244df33394ab440532409312e88112e991024c9764214d484ce894a880bb57e0959fca60afd))
(k 7 12 0x2a62aa2ccc8ea2aa2cac90a33531325160a8113282c348a9150a29f93884a1b31456972909fbb5333f94d1354653b153888111a4784253b1538c1d6222c8a89194be55abf1294bcbf2a60212976ab42062e464eb076882560ea922e3aa05f243429e959f31594add62c50549d458c156e10d52a0ad1102f9569134142761699c240ff0b4ce8243672d116e92c8476a162746f99c6532cd)))
(br 75
(k 6 10 0x2b483ac44160e2b4829ee4e3f47eca48ea0e2ac1696b91058381ff29414a70b10b82c1e96525213f48b14b5c9ee4ec110150c2e6567b978b9434264895c98a60c846289977c64a1cae7ea7)
(br 69
(k 7 10 0x1fe4fb046092f41c83a1daa41c50c24c156afc688a9534998386ac044a55ad1028ce59a4aaa62a1fecd7c85fa042fd3ed513e68a0212d2a3ebfd82b707b568d51ed8211ac10e229a0ad509184838ca58218a9d7cab57e5cc9292a465099cccc274a94362a2a5835f1f24eafc2154b0a3338a9f260a7d6f27)
(br 63
(br 153
(k 7 9 0x304b1162254b15367f071722133fa185129495c54455423ab34534d58aa52c1478b38a52e4eb8311560dc4a2a1248d360ebf1824c93a2a49d484f20a24ca15094a8c12b49d5f9210c1b7c2c4e9530929a354c6525254c653155895b48c84a2b65212952128acc59ab7)
(k 7 9 0x48ae427572609ec45cb61826aa842dab4f622b2b15b173344554a4a55a58b051ebf17e3562a23c5fae5f24545cc158227a76a021ab238adec2c552263394359a772194348c8a8b15fcac3d89528a7cb6b7))
(k 5 9 0x5489d3dae4588927ea2a3db04508a16a8d51f246a3d3a06d829aa62a2aa115f9792147ac582bf)))))
(br 87
(br 92
(k 7 13 0x1232641a34d4e646b721e3d9214bb5460894add020aaa09f49d4c8636a85b9944c944c12252a2645113297225630111e232ad2892e4486aa124264f131a2cd3dbb4608c14a86590bf4958c67e8ad10ad125c89a692d2029cc4d19252344971be421accd9ccad830523213265909014852a08f2162f0158895c8427e5a909939ca575711d4853e404910cb218bd2e0b07)
(br 96
(k 7 8 0x4aa64b12324668a811324a9628f1259e92725e42fd16245c8bd151e224992c4959486b12a8b6ac04949298992b2b4899e8992572128695ca5a222e8f242d513e45ca60206666ce44495a29daa47d5e3305)
(k 7 12 0x2c475414a98953a8a5a128aa543681751e95288f58aac6523bc9ca66a5a43074c88cc550782b4441e42266ed083c4e22955492120e2b67a3b6426b0d222a8f889295ba0e956891511e4352d29e5311252b72722568f11e63a69014862f0758b145b9aa15a38b56323d62235462add621152a49594adc267298a94a5360aad688f515a52881515299194456895c44fa9722532cd)))
(br 91
(k 7 10 0xc14650720e0ee5119bfc152689d410ddf298a89f06b4abfd828b1425c94f0fef5918869d4f54162a49447d332b08b94933010ea11e5128532f52570560c9c1cd7207950952751722e55a58953290809cd724acef668da99919191ea8caa4256a794ac62a11f4c9fc12a674c961494a93f6522660b2b1524ca2d830f)
(br 83
(k 7 13 0xc1054c458a2a5723d447ccc146027aa338911e6b2b480c15823983ca0a2f94cb99ec20582c545c3c14ea64850162890d3d535c8ff47d8250c1fa993fe86204a6c5286495196a9051e47b40b047e8ada19523bc92d2c7ecaca6174813dae61e97)
(k 7 10 0x296253333fab454841e66ad458a9129a5ac52ec51072b5273f90503dda65282bf4ad1fb274bae456a0a838ff4a5169292511ef5173010f689a0305938fd3d47a850bfc66ae4a6839fc3feae83a2e66c1))))))

set_option maxHeartbeats 0 in
theorem group26 : ClosedState 218 (0xc0800000000000000000000000000, 0x200000000000000000000000023f2a2222222000000000000000000) :=
(br 125
(br 69
(br 96
(br 83
(k 7 14 0x40c2e9027b05b3aa3a82c6cab9198d92f2a454912fd2e8266651ce331b19a4ce268f2361572f98e672fa3813d128f14b9483d55242c66672f4088eccd1b42dfebd040a3c40cbe66152651de25f317ea244beb210a9fa3c6636d510623679778797e897a049db545ea0b1b8ca944be32253534188e9f28f4ac859293e62a6502dd7cf23e4bd9099a97c66664e482a7c94bbe06b7)
(br 133
(k 7 11 0x730b0ca626125a590b133d88329642c4d1f270ea448791ae4e83ccc948c50c5378809ad1e295df3d1063bd0152893a72833153321132cd1de9599adc4788f16f299099a12a82ca40d6a59ca3c528899099a82a05060f6810894c91b593984e54a8f094b149ca25022728f529ee26af)
(k 7 11 0x266a9464d51193bc31a16669f13e46c3798c37ced6e16152abc56a7e262fc37a7c2a4af3e8e2378a521ade667f103112bd2345e91b59378a907db09fd4a0d68d5f87f1ec294d68f4f83fc9c295aa27c8f13ed508618d0aff8accd035bc0450897ca55e4c893873206966b1ec40c1c264ba40939504b4a7ab0a9729a3c6d3e0fe35a7c40e5227d2f1faef8da656ec5)))
(br 91
(br 129
(k 6 10 0x1147119a9d19aa70409ab33549070fe4cd23154e94f090cd0febf4e8335328162be452952378a9848ad1aaa92961a2fe722658ad11aa4552a3e57f01)
(br 153
(k 7 12 0x41c6a97b152645e9aa52c0418cbd144505aa354318a33966846ce3495fc65018a84187693acd1dabf38c660ea9119314ed839192648c9d42824e4a2ff908ef33632ed08f90a33015289f1daad063218a23f91b354eaa91fe3b47f289193aa962ad120e8c93e5393a25f198088cbb49c91948a9c8ca759a4049d0c6465014ca058af9)
(k 5 8 0xd118b0722a206764547ecdc90a727eca64e3146887f5498e364650b55c12152b45da62c6ea683)))
(br 95
(k 7 10 0x1d483bb4569ac4550e2b4d610754bf4ad3fa342b52211f0346d42262fd41c274c58cc6d521f23f603033589d2241124ed260ea90c64ec2409498e128ca25fb0199af44e8892d6026883fc5411398ccdda1133311a7f8ac64a49033f89aa32890c71599c0542d5)
(br 87
(k 6 9 0x1154ce723b50b838814687b0e70723290bb532cd099225f215a8c94f2f5484cc9420d3390bf602bd10b3da0e08189be47cc1d1a3e57ac5)
(k 7 11 0x10142c185da3f490c1d1b4489122483be4112d53f51f013588f101a6bf48cc1e16bd07ca4b13569fa49c819fcf622b1915ad18d899a1d2183b1425f3311e97bf4f920638838c663645d017e9196aa8499aae23dfa1f3339789e942891ff310c71516f3193e4c65f198daa57a214a940440be58aa7)))))
(br 87
(br 96
(br 148
(k 6 9 0x50d03611174cc7fa19bc2a53e488751a240cca6f4aadc8ca025387314e810a7329bd12bd105b0895414de8d2022567a404c52993109e9127a69266a932890cbd12b1)
(k 7 12 0x15248512bd1594489f9cc147c889a02f921705a29455e90b1196290785d151a7303fc8d1a1df0b4056e45c77a2e3ac2c82a2e464f93a86d344d7011f27aa32a752a3c7ca0a42c80be480c153eb904f9ad8a474485058c9d446a0a5ea2616224a553a0482a4a4e4bd3364211b013d44852a4b5217ad4d1e3e4298e611b5932c0423c817c94d4ce73150cd2f62a4b53f8bc847c8899cc166eb1))
(br 91
(k 7 12 0x9128442ced66aa44892a1033fd35051de819d51e40c9f2a491869013150225e2469a9594b443b6a649c9c9313e64f2110bb1c153e81ae454a7210b42642455237791548e06d14782d212754150226685a135327248cf91b64e9f247035c92312248d3b414ff0386890c8c13e4952a5191d044e5a31524652b1)
(k 7 12 0x2e4275225c88d1c562bd1da0e2a98a899c6468c86163e51a2768290537a750d2127ca1a8507f3aa0a8f588122f558a3c90899be4a98ca757a216711da1032185af408138c8616b15cc1c42427498a046b44c8602548a92f58a20494c14b189d829ec3593142d298284e94f351235912e8190af572fd)))
(br 91
(k 7 11 0x912a4c506291558bbe6613d18319abbbd4e33c0c8ca2a3b46094348f0ab1bd8992a50d3b8b10fd949615cb053e3fc454a2630c545529b7b044a886cf4ed4a562a98d8c54dd5f20f6f06ac56bf7b252264a9af83452566d7dfe7715b115add7d829f998a51078695fb3ac50512a434468a586b4562a9048e1b3d5884cbe58a434d51a3378ab36067f)
(br 83
(br 96
(k 7 10 0x8f5893359023d0b193d4daa5090d4e32971313d6b2204909eb59a989ba5e9fcf6d63f515119486a72f1192534327cfc0cb3da0892d6652ef4b8acc143d4ba990f52eac442a2a36a94ff1b14a27cef1bc810fd2e9033d328ef1bc81448a513e529c45296e3303)
(k 7 12 0x12e4cc94d51ea2667a90c6c3d5198a8992428c8cd98a15124242667a94c649e99b253f6063d4225de7ec252115777a5f1907b77c0c4c90111309465aa40dfb3f4baf440c8da433f4b890a5d030de18c993f8fd7685e933435247594c6d1223c9a94a4fdda0ff3f94c6c47a2e3f67f0312f3b47e9aa97ca67e978cae48c846d221298dcfd2f8c9ea974c8465034ca5dfac5))
(k 7 11 0x1ea46e4299129588b1429faa91fa26458953338d8fd20e5b1fa50d0799a7606162d51fa9942d2ebd09fcce3646cfd4ce0641482c1c2263683a64fe1ab135484664b1b20a7e8951c5aa424b14c9fd0b4bae4314b14ccb6314236c5aca46b117a2367ab15626b0de42933485630b398b142d2e22658894ac4e6105299bd7327053ac8b183ccc092a58a834b1462c84f520a6d58c6cfec1)))))
(br 91
(br 128
(k 6 9 0x60a7c4ca3c7f182a70d54a4b59990d4542ea1a839d8adc9d290c194bbd31ac84a4eac1127a3b567a950c1182c59988accc7c8867f548912053abf)
(br 98
(k 7 11 0x21a95095888bf12a7b12b1594932d111b9483cd34f609d5fa051183bc44a52a1a4831194451d26240ca666bf4f84659a3351d3c9d54e4748ed2c23e66cd0cd88a5532c104aca58218d0225495b3532f9)
(br 78
(k 4 7 0x99c550722abf22a83c2483bc456a322f64af9)
(br 83
(k 7 9 0x1f2a90f929666237292944ae22f94891110c4ae22f954b343364a43c94bbc7f88f3fcc72b16a2e9952a4ec778914fb34488e3058cb041d63a2a67a1e5090ea46ca52a2949da345bca98e8ff889d43a87b46ca59a23604d399e69b3d05d1ccf284c544262a1223960ca60ad1)
(k 7 11 0x24a2b502f9021ab50d6682693138975394357e1bd094aaa420a915694a2669db34bf5487114a830ba95378435531b84b448a9320ad6692b1554866a0aad02ec155a5492b1508337a95a21196694aa906523c7d8cb0420c5121a7919ac154882a0d3221a8321b0552b441ab2b68a1a5950d41a54eb0b)))))
(br 95
(br 128
(k 7 11 0x3f426a969fb1199aa49a9fa4460eb50b544662444d6c122a7e8811527ca760e4a46b60a34838ea41d3a57840a24469027f50b542bc62a7d22266c51fd42465fa08accd1e896a848913331121bd424c5535312250b543f86f9989135a749d8d610e379fc6399a060ebd)
(k 7 12 0xa1152a5a361c4d618d0799a7c54959267358caf42066a18c818880baa92448dc2502ad0a131a3d7a2b44ec898ca85aa7f13e2f69a3f4ad7c94d2122f53b8cc1e6624a849fc50637831aa35cec20f3b8ccce2a9d232358c18e856bc43a86b40b06520d23a907304d75b03ab051e18e0e30475b5cce2211f5b157409adf2444d13e4446522455a4de66c1468911073fa04224fe4de66a10fd4486f50be57ac5))
(br 83
(br 96
(br 82
(k 4 5 0x8dc643fc7fc6c56fd1fe27b1b3ca32ef)
(br 94
(k 6 9 0x7caa33d4d45690f9ecac3f535949f3250ac98d121431d5490f153297ecc4899574a4722b287ca4bb012ae8d8aba14ac883abca51b2e9390cd47d5c55cda47c6e6a2bc44a3ca9c3d0319)
(k 7 11 0x224ad9a94777894c6e33130cacd18a328f233501549133350123b3d449114753d2368ea6a88b3632751fe3da4a0eb331e317b5929226ff9dbe456894a7a754485142d1b8cc141958a2a55a448fd31421d528bcc485c7462a463281)))
(k 6 11 0x2945091acd08ea7a8c95a8ac4d02174a1226817c8ef040bc4f989ab4428ef17477a54cd3dc451ac50ff2054211ea91311fea147c263623c4de2a8146c40a37090e292be55a20af9405fabd))
(br 87
(k 7 13 0x10725247c442055a44542d51223895abd091609075ea244154a2d489608c14157a2f48c912c11423a912cd3dc2c528a526a448992347252c4c83a558241c8f1129ca0e1226b6ac4d7b011299d8888fef1b58065a5ca53721b0511222cd3d878c4c368fecd83815d8216b2b8899a7b0fe232a1668f13052b0746883c4d7ac5)
(br 98
(k 7 12 0x8156be48e90256b048c8a93c63640480ad4998993f8a6aa7013c4baa983840bc44de623ebe55a23a2eccc4a63ab508198ab5824cc37a6a1d49983ad42bf3331a2e4cab62313078ca50244532205f215741e66c110ba787f8b8811cc8f99c4552cd)
(k 7 11 0x50850cf531449f207123542d50e23691e6aa243e50538a7446d258ac2e321129921caf9354e8a120e91232896ac4e02bd066a0c718c91323c0de88ad4a5479ae0226f4f13ba79248ca449a9de8cccc3a8ae92257e67135ec048091d414cd8cc2d12c1)))))))

set_option maxHeartbeats 0 in
theorem closed : ClosedState 218 (startR, startB) :=
(br 93
(br 76
(br 128
group0
(br 140
group1
(br 136
group2
(br 144
group3
group4))))
(br 88
group5
(br 96
group6
(br 92
group7
(br 84
group8
group9)))))
(br 81
(br 88
group10
(br 92
group11
(br 96
group12
group13)))
(br 105
(br 88
group14
(br 92
group15
group16))
(br 89
(br 88
group17
(br 96
group18
group19))
(br 117
(br 92
group20
(br 96
group21
group22))
(br 85
group23
(br 77
group24
(br 73
group25
group26))))))))

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 :=
  fun r h108 hp hmid e0 e1 e2 e3 e4 h3 h15 =>
    OMA.W315FirstRed.closed_to 114 (by decide) [107, 115] [103, 101, 97] (by decide)
      OMA.W315FirstRed.red_start OMA.W315FirstRed.blue_start
      OMA.W315FirstRed.closed r h108 hp hmid
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl
        · exact e2
        · exact e4)
      (fun q hq => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact e0
        · exact e1
        · exact e3) h3 h15
