import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H1.R1.H4.R1.H4`: the innermost unequal reflection pair
is p = 106, the pairs inside p are folded, and 6 more cell(s) are fixed.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `z1a`, `zd`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H4

variable {e : Nat}

def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ ∀ x, e ≤ x → x < 238 - e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma z5 {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma z2 {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma z32 {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma za {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma z17 (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma zb (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma z3b (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma z28 (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma z1c (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma z25 {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def z36 (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (z36 k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [z5, z2, z25, za]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (z36 k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [z5, z2, z25, za]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma z3 (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma z7 (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, z3]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma z14 (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, z3]
    rw [z5, za]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (z7 n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (z5.mp h).elim (fa x hx) (fd x hx)
lemma z12 {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (z2.mp h).1
def z6 (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma z11 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : z6 N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := z25.mp ((z14 g (z11 hN) hj hhi).mp h)
  omega
lemma zc {N g m : Nat} (hN : N ≤ 279) :
    z6 N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (z2.mp h).2
lemma z4 {N g a b : Nat} (ha : z6 N g a) : z6 N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (z2.mp h).1
lemma z2a {N g a b : Nat} (ha : z6 N g a) (hb : z6 N g b) :
    z6 N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (z5.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    z6 N g (shR1 (tiles g (low N)) k m) := zc hN
lemma z2e {N g k m : Nat} (hN : N ≤ 279) :
    z6 N g (shL1 (tiles g (low N)) k m) := zc hN
lemma z29 {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : z6 N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using z32.mp (z2.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : z6 N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := za.mp (z2.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : z6 N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases z5.mp h with h12 | h3
  · rcases z5.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := z2.mp h1
      obtain ⟨hx1, hr1⟩ := z29 hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := z29 hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (z4 hmr) h2
      obtain ⟨hr0, hb2⟩ := z2.mp h'
      obtain ⟨hx2, hr2⟩ := z29 hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (z4 hmr) h3
    obtain ⟨hr0, hb1⟩ := z2.mp h'
    obtain ⟨hx1, hr1⟩ := z29 hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : z6 N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := z2.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := z29 hN hj hx hpd hmb hb0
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := z29 hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma z38 {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : z6 N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := z2.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := z29 hN hj hx hpd hmr hsr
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
lemma z33 {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : z6 N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (z4 hmst) h
  obtain ⟨hst, hrr⟩ := z2.mp hsr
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
  fun x hx h => (z5.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : z6 N g st) (hmb : z6 N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases z5.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := z2.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := z29 hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (z4 hmst) h2
    obtain ⟨bst, bb⟩ := z2.mp hsb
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : z6 N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : z6 N g b2 := z4 hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : z6 N g b4 := z4 hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : z6 N g b8 := z4 hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : z6 N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (z38 hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (z33 hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : z6 N g st8 := z2a (z4 hm16) (z2e hN)
  have h4 : Need N c j d 4 st4 := need_or
    (z38 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (z33 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : z6 N g st4 := z2a (z4 hm8) (z2e hN)
  have h2 : Need N c j d 2 st2 := need_or
    (z38 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (z33 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : z6 N g st2 := z2a (z4 hm4) (z2e hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def z37 (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def zf (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => zf f n (Nat.lor acc (f (Nat.add n 1)))
lemma z1d {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (zf f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    z1d n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (z37 M u b d) i) : Bit u i :=
  (z2.mp h).1
lemma z19 {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (zf (fun d => z37 M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (z5.mp h').elim hacc two15At_sub) h
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma z35 {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases z5.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := za.mp h1
    obtain ⟨hm, ht⟩ := z2.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (z14 g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (z14 g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := z2.mp h2
    have hpx := (z14 g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using z32.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma z34 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := z35 pat1_ok hj hx h
  have b0 := z34 hx (by decide : 1 < 256)
  have h1 := z35 pat2_ok hj b0 h0
  have b1 := z34 b0 (by decide : 2 < 256)
  have h2 := z35 pat4_ok hj b1 h1
  have b2 := z34 b1 (by decide : 4 < 256)
  have h3 := z35 pat8_ok hj b2 h2
  have b3 := z34 b2 (by decide : 8 < 256)
  have h4 := z35 pat16_ok hj b3 h3
  have b4 := z34 b3 (by decide : 16 < 256)
  have h5 := z35 pat32_ok hj b4 h4
  have b5 := z34 b4 (by decide : 32 < 256)
  have h6 := z35 pat64_ok hj b5 h5
  have b6 := z34 b5 (by decide : 64 < 256)
  have h7 := z35 pat128_ok hj b6 h6
  have b7 := z34 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (238 - 2 * e)) e) (low 238)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (z11 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 238 - e := by
  obtain ⟨h1, _⟩ := z2.mp h
  obtain ⟨h2, h3⟩ := za.mp h1
  have h4 := z25.mp h3
  omega
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma z3a {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases z5.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := z2.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using z32.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((z14 g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (zf (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (zf (fun d => force15 M d b) 15 r0) M
  (r, b)
def z1a (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => z1a e g M n (step e g M s)
def z1b (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ z6 N g s.1 ∧ z6 N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma z18 {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : z1b N g j c s) :
    z1b N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := z7 g (z11 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := z12 (z3a hj hsym fr)
  have hmr0 : z6 N g r0 := zc hN
  let b := Nat.land (foldM g F (zf (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := z12 <| z3a hj hsym <| z1d 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : z6 N g b := zc hN
  let r := Nat.land (zf (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := z12 <| z1d 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', zc hN, hmb', z18 hMlt, z18 hMlt⟩
lemma z13 {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, z1b N g j c s → z1b N g j c (z1a e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => z13 hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def z23 : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := z23 n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma z22 : ∀ n m i, Bit (z23 n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [z23] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [z23]
    rw [z5, z32, z17, one_mul, z22 n m i, z22 n m (i + 2 ^ n)]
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
lemma z1f : ∀ (y n z : Nat), y < z →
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
        exact z1f y (n / 2) z' (by omega) hy
lemma z26 {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (z2.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (z2.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := z1f y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma z9 (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma z1e (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma z0 {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [zb, z1c]
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [z9 (a + b * 2 ^ S), z9 a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, z1e]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [z9 (a + b * 2 ^ S), z9 b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [z0 ha1, z0 hb1, z0 hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [zb, z1c]
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [z0 ha1, z0 hb1, z0 hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [z3b, zb, z1c]
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [z0 ha1, z0 hb1, z0 hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [z28, zb, z1c]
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
lemma z2b (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, zb, zb, Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [zb, h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma z30 (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, z3]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := z7 n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      z7 n (by rw [z17, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (z0 h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (z0 h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def z1 (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma z27 {g M x i} (h : Bit (z1 g M x) i) : Bit x i :=
  (z2.mp h).1
lemma z31 {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    z1 (n + 1) M1 x =
      z1 n M2 (x % 2 ^ (560 * 2 ^ n)) +
      z1 n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    z7 n (by rw [z17, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := z7 n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := z30 n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (z2b x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (z2b x2 _)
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
  unfold z1
  dsimp only
  rw [tiles, tiles, z3]
  conv_lhs =>
    rw [← z0 hgd, ← z0 ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma z8 {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma z20 {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (z1 g M x) y) (hbz : AtBit j (z1 g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold z1 tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [z17, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (z2b x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => z5.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact z26 hge hsub hyz hby hbz
    · exact hne rfl
    · exact z26 hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [z31 hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : z1 n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : z1 n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [z0 hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (z1 n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases z5.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := za.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (z1 n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases z5.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := za.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (z1 n 0 (x / 2 ^ S)) y := by
        rcases z5.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (z8 hlt1 h1))
        · obtain ⟨_, hb⟩ := za.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (z1 n 0 (x / 2 ^ S)) z := by
        rcases z5.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (z8 hlt1 h1))
        · obtain ⟨_, hb⟩ := za.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma z2d (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, z17, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := z7 n (Nat.one_lt_two_pow (by decide))
    rw [tiles, z3]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (z0 h1).symm]
    rw [z17, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← z17 (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma ze {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma z10 : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := ze hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, z25]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := z7 n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := ze hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := z7 (n + 1) (Nat.one_lt_two_pow (by decide))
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
      rw [tiles, z3] at htile
      rcases z5.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (za.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := z32.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, z3] at htile
      rcases z5.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (z8 ht1lt hL))
      · obtain ⟨_, hb⟩ := za.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [z17]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [z17]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := ze hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← z17, ← z17] at hmul
      exact lt_of_le_of_lt hmul (z2d n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, z17, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← z17 h1 279, ← z17 h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, z0 h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [z5, za]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, z0 h1lt, z5, za]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact z10 n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [z5, za]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (z8 h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, z0 h1lt, z5, za]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (z8 h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact z10 n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def z21 (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zf (fun d => z37 M u s.2 d) 15 0
  let m2 := z1 g M pool2
  let mu := z1 g M u
  let has2 := Nat.land (z23 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma z2c {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (z21 g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zf (fun d => z37 M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (z2.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (z19 (fun h0 => by simp [Bit] at h0) hk)
  rcases z5.mp h with hm2 | hmu
  · exact hp_sub i (z27 hm2)
  · exact hu_sub i (z27 (z2.mp hmu).1)
lemma z39 {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := z21 g M s
    z6 N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zf (fun d => z37 M u s.2 d) 15 0
  let m2 := z1 g M pool2
  let mu := z1 g M u
  let has2 := Nat.land (z23 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := z7 g (z11 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := ze (fun _ h => z19 (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : z21 g M s ≤ M := ze (fun _ h => z2c s h)
  have hmask_lt : z21 g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : z6 N g (z21 g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (z2c s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (z2.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (z10 g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (z10 g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (z14 g (z11 hN) hj (by omega)).mpr (z25.mpr hy)
    have hmz : AtBit j M z := (z14 g (z11 hN) hj (by omega)).mpr (z25.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, z28]
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, z28]
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (z5.mp hby).elim id (fun h => False.elim (hxory (z2.mp h).2))
    have hm2z : AtBit j m2 z := (z5.mp hbz).elim id (fun h => False.elim (hxorz (z2.mp h).2))
    exact z20 (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply z2.mpr
      refine ⟨(z22 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (z14 g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (z5.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (z2.mp h).1)
    have hmuz : AtBit j mu z :=
      (z5.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (z2.mp h).1)
    exact z20 (by omega) hu_lt hj hy hz hmuy hmuz
def zd (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := z21 g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma z15 {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : z1b N g j c s) (hms1 : z6 N g s.1) (hms2 : z6 N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := zd g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ z1b N (g + 1) j' c sp := by
  dsimp only [zd]
  set M := tiles g (low N)
  set mask := z21 g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := z3 g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := z39 hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, z17]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, z17]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, z6 N g a → z6 N g b → a < 2 ^ off → b < 2 ^ off →
      z6 N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases z5.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (z8 halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := za.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : z6 N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (z2a hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : z6 N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (z2a hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, z5, za]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact z5
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, z5, za]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, z5, za]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (z8 hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, z5, za]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (z8 h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact z5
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
def z16 : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := z16 h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := z16 h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, z36 off l.red r.red,
        z36 off l.blue r.blue, r.tailCode⟩
lemma z24 {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (z16 h code s).size ∧
      ∃ j < (z16 h code s).size, Fact N c true j (z16 h code s).red ∧ Fact N c false j (z16 h code s).blue
  | 0, code, s, fr, fb => by
    simp only [z16, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [z16]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := za.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := z16 h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := z16 h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (z5.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases z24 hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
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
          (z5.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases z24 hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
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
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := z16 (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := z1a e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := z1a e (Nat.add g 1) M1 r1 (zd g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := z1a e (Nat.add g 2) M2 r2 (zd (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := z1a e (Nat.add g 3) M3 r3 (zd (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (z23 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma z2f {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [z5, za]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := z16 (height + 1) code s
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
  rcases z24 hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := z7 g (z11 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : z1b N g j0 c init0 :=
    ⟨z12 hfr0, z12 hfb0, zc hN, zc hN,
      z18 hM0lt, z18 hM0lt⟩
  let s0 := z1a e g M0 r0 init0
  have hs0 : z1b N g j0 c s0 := z13 hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    z15 hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := z1a e (g + 1) (tiles (g + 1) (low N)) r1 (zd g M0 s0)
  have hs1 : z1b N (g + 1) j1 c s1 := z13 hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    z15 hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := z1a e (g + 2) (tiles (g + 2) (low N)) r2 (zd (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : z1b N (g + 2) j2 c s2 := z13 hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    z15 hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := z1a e (g + 3) (tiles (g + 3) (low N)) r3 (zd (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : z1b N (g + 3) j3 c s3 := z13 hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply z2.mpr
    refine ⟨(z14 g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), z25.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [z3]; exact z2f hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [z3]; exact z2f hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [z3]; exact z2f hj3_eq ha2
  have heq : Nat.land (z23 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (z23 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (z2.mp this).1
  rcases (z22 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := z2.mp hcx
  obtain ⟨hxr, hxb⟩ := z2.mp hx12
  have hxN : x < N := z25.mp ((z14 (g + 3) (z11 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := za.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (z5.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (z5.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closed105 : ClosedState 106 238 ((Nat.shiftLeft 1 105), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 132) (Nat.shiftLeft 1 107)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 101))) :=
(br 137
(br 114
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 118
(br 134
(br 108
(k 8 21 0x60ace23c56977047812a6a608f62eea18474874943045bcb31768d83255521e57d5713d29d3b0bf1763048a8c199213d25c8a8b34a4304631592220875545d8ae18c32425cbb15a3797a37447c2b84b8d665d5f2620439826489ea5217e31ad22222f49d93129218321d5f2c52f0aa8609111ec87a7618232e3d8bfb36182c7853b06182bbac22aa928bba860f62e88d90a27660c9291b23c614a195a14326249c595252364743f90e24a42911029d430a2608b291e0a74ed1b0b14444684f4b34749115ab58608c919721c1ad1d08715c50d6711f25d5f2ac15205b23d1d24a2f44b8a717e17eb890e10e2c8598ce15b21d630b320c2845398214e648bb15a09393b2b4478815244ecc12e247c5242ed254748d847ab225e2c69384ecad49423cbb27a1528ea221ba325311f42424b9111062d45f8b310e15a1ecc111e2aa53855a4e15a0ea2b48f0a72cd1b1cccf)
(br 136
(br 141
(k 8 16 0xc128ab88ab8bb95b31a4f85494e4c443a825555f15514527c5694d296938449554fc9e8244c10b55648e8569422b2588b385dd555e4871551a422455d591ec1ec4fcb9a3a2b437e1bc7b16a29c43aaa54a7615557457599262474c698135227457c17ac48ad6146648e9554fc98a8a13f6045d993185574514a91774f4ba9652b6ac8224478f2bc8284b52822be568439522ed6905e55d28a5a5551122d25683d97660a5e17615a2eca92422cc34857d1d0815545d9270772c22eca109f2b4b505693d474938a13142a4890a90b487d25cc68a72b4bc9270972ec316b4ae20c1a5eb483caf22d22caaa1213525697929a5c489304cf)
(br 147
(k 9 18 0x2e65a85197e5c42d4515735644485e9761460d25a85dd4b2469086785aa465542ec9d514ad0a54a4224194529450c21865784e97e19e5a95ab482d25acad564b69730ad2d45d92917e514c50b50cf1e4524c50ad58c2d2a29760fa4e9292145142b6a194552c5ad731594fc50d2f14b2a2918aa8314895c4978a58c645c514790c32ad691852aa5a44494b2629492205d1ec0ee9189195a10e1c450a5e15a6796a11e5588905194d2525697f0da20c4a49f09b2ec33d2f30c30caf09b0ad52c294bb10e5f8534890459866345195a1d44184f92222e48c97ac619e5f85f976628a18618a199e4fca694b1ec8b8a4aee2aa5a8555452e64a49f0b54bc2aa5fd4548cbd2a4554555170b593e5dd4b0a10a5554449861455552f0548895fca4848ac69184884e84490aa2891a42569621735ac4bc9b2961452864fc892aa0ab5a47915b4bc4c52924445cbf0b48c32aa1e49117ebf8a294d2923162d655ad217e65d2316b5cc4bcb9ac632e51494a962d25445bcada8a5349493628a14e2d24484297ea197314509b20d3111752d7127c554525452d6664b98a2845aaa5481445591f2ee45c08ccf50d6914926c246ad94523ea5855867b069f8c1a5e149554a1a52568ab8b88b9a526189793e252558a284d8da14a9099e1452426797d24a5547917f52c262ab9452962ae94898969245172ecc1)
(k 8 15 0x4b8ab07911e11e1c4a909f2b448ca12d415227c5395a5f8bb976054a3a5a8b31766782d41ecbf284134a90b52ac2b4cf09f95a5d94a05295a5983d97e21c0e65699e0f64891206159c9f9450a929c5a91d10e6184f82aeac97922458d4952c4ed811760da244504678bb27a4f88d1564b857cab93e05b4f51d17e19e5684f82bac6b38bb2a4152122b19792e29e9692b205b2a4ad17e284a715f27a47cab88915a15454a5262856459a3a15255812d2328c2c89d8ce2464884ed571ec29c5592315726c3e91d09728c3d93e06918429c918f22445595a0a9474c305e54b55cbb2c457c919772ba32e12e48d6316347c52d572524f84f9062d2052a7e296a1ad25158d1250ae94ac69451e425c4f8cf27ebf85155d14525d890c699e5fca9252568a58afa76534ae93d28ab885cd3b2ecc1)))
(br 96
(br 144
(k 9 23 0x2362beb58b3830d7750499a9a2669492703496a03b95aa1b1a28687811521d0f2965dd435acb189989186499e3483495a2c42d4938ee266618b49760a18d21dd1527a87a9a2ba306928528cf28643c92a2a5b40b25298aa0821eb08cb91a53430cbb45443cc519294a922d62c44ccbb89e94eaf94904f8aeb0629d5f0f60af8eea28a52ac5da821562945d8c94a55702ec948971251dc915c45683ba921a4548a28a299e20cd383b9762eed5857ccf59c5dcb9b2ac682ee3b976bf8a083985383ba823e86793a2ce6189991a92830d255d41ed5719b19455cb52ee648ad8bb15729d0f4ec01fabe4f8ad21e324539490f6a68cf15613ea294324e34e59c5395b296634c31275dc5149e8cf5c430c879634fc145125324ab2ce12e488c694e20c3382b54b1124ccad91b0ee2ac2d4c931a4fabe1443d8648a52fe27ccf0c694e61846c9719e15433ca524a45571054a8a18ab497b18613c3da1ea08b39770a9125324970c919c4946492243d3b13b0a550c50d7529a292c68c94a51f)
(br 148
(k 9 17 0x2d2cd93514626a4945cc52a9222e5e8c30b302858f2b56710e2928bb1a0cf59d3b17555c3368b93b09d33617a48a4a504494c335264a662d22f49e94301b4ba94249d732ba9985dd692eaa582ba0a9105a129a4da66a4813a62da124a5b57324ea881a4a0a66544d48af92252cb68ab55c2ae21c528bf574a8a76aa85ad570a7867a86c092722e24ab986296d30e2745298955c49c9d97330c186c0941525330ab8760a549c215812aea186054b2aa294a8ade5eae20ee1062a4b78bf2962b5551764c45cc5f8166c693630c1fca694a568bb1834cd4916105aca1524a505a154989815c40f22b42487f0791424f94a6041dcbb1274c44ccb09752d649d712f5150c314953c545610a8a929182d248cc353c53c918ab57c48c18643a660a921cc09770c35cd510c329caa941584a115b091b025a54f266a685bd7710a1ec3385d8ab1dc11abbb2e4cd3b03da76295570524770c32f4aba9a63cbb8105815ac99a4e878938af94315f5056910f55cbd93b2ba52d1f)
(br 152
(k 7 17 0x45d272d648ca092f0a316925ea4850569292998910a69632d650d49325810c9292a5845ca129a5044d4525232b6246a5a4e634b1a8a25e25e4cd496ac4949989a94329657d4930a4f4b0b3a26a9f85c55f25e2d23253518a8d8b393515f28515021c9f097923296a29921dcbcb02266a49170a194d525272f415f4ccb1a82534a487b05aad28b8c928a2be55864a5e4fc5a52755c1768d8a59333253b)
(br 168
(k 6 12 0x13b12227d1b0c297a15a2ed3b24a5e45ccafa2a548508bd19ec48ab9335a49a9231571570afaae929232a42a5890bb5a50f)
(k 9 24 0x28545034a5e16d3022f436a5e2da2a8c3554ba8bda8a999771335c455d6b0c6a662665d9250da302ba862d6951455a2e09792e30cb5aaa9d95f2461714ccaa97718657c91a961691bd16922ec092719b22e5bd731844bc9727656c5ccb497699899a8a52d350abaaa2669294b15657cbb8b3a7648d3f13312349c928b698127eaf8ad96b5145d853a768781dc34a4e24e8f94b25e4ec1a53f28a10e49c49d2f19e99827c9b0ee23cc32d40f60ab55c5193e20c4bcbb2a4152ab81e4b893f11f4d55f1525585dcad0a695a5099e05395a8f9574bc33cbb5a423eaa8bb2e221c67af23022ec5486795a5753b11f058cad2e250ace1dc21c47c6048759c8917a4ec1124282fcc293e5a8528911766295555c17a4f85509709f21cb1ace13e2955717654838857d815c42f467ac6554c688da8a2eca5b0e99827c9d84951f17656c6053b33d452ee17a2be9290e14e25e2baae28a9a8928a595747c439355a433c15426c67a8a4b8770c38b3154872ae99846c550c683e92e8d96129e236548bb0eea28afa4a9f84cd4b2d4c90972c24ec59cae8ad9693252f14d65c535575242f46785485486712e4cd6311f29259d9714929c9f0b9ac629c574246539776349a899a9a24a3ea9215612458c5f116c480bd25d452a461afe5683e825cad10652c99a9246d7105e92e106438a72ee2ac4fc8f8bda4aa4aaa11213ea4841a3e2c633af21494d49992f2ed15099abe0ee21c3d832eafa4a29c9e853a762ae8f95617a48b0217a0519ab45563286a497723e4ed230bd1672ae4f857c918a114e3252526a14e8f9564ed451572ec142a18a715f59c9294523e4ecbb9860a491a294872ee26a5241fc4385094e9285397747cab14d0aba3647c99abe5dc29cabad61222a455c612ac9f1251812848f9862ed6943d41)))))
(br 100
(k 9 21 0x284484cf0cf2ae28a09a4a8a125c242abab214119e4b8a6ace27abb890ab2548b9aea9d857a6210e0a92849399e55c57ad215713f61cbb9529785084f4c5020a360eeb4a4aa08246a2a4a674a6971274408928b0a8a604ce92225e49531125152ba899a5215e494ab8772d629c5d88da862622e6a682ac975dc3b84394e21ea19574ec1565091f27c938b091b1362ec9387333c619234848f04b83b91ea09491c45d49391b11b5a447d210ee2bcb514d16a1f4055a4e33cb560492861ac243cb88a1524ac8a18b8a4e55c4d53325e26655c4ba82a285484ed5712e2f52f14514e678ab46c28487a5200965498128545054a4eb4971524b0899a7e5642850f236ba89d8c38a9296538a114547c5782845793b30c3e94559c48c628cf12a2d4a2a4e30625c149605232ce24ea295956c99855a3e24eb585091f33c25c67a7626647c5093b14b2bc2bc9d30c09b33c47c551dca595b13b09f30c430c30ea2b86292e2ca3eaee0d227e43c9ea76514b2867a3e28a3e86195e53a9a0e627626c2748f9560f639a9a27657aae13f4ecb28b326660c25c25cab0e62a55f16b3063d8b2839a826785ad2715261a4a03983992eaf9594ec5084b96714e15e3191d27c0b98d252d3b25c5785713e3d85091f2ad1b484ad)
(k 9 23 0x2aa10218ac095d099a865a487aa2474ad1592c413e5890f2242d418ac095a5154109395a4885544540d28aab231442981122474ad4a4a105845091d5745555714a146628bd2a45a93f28a08f2f4b291f4552f0ad0538ad50ca691f25e53c5cd6945427d572ea10f30255ca95442c54b27e08712e21e5e93b4a41ba2f52955c2a5494cc1128aa8a49d2504faf22ec28d5915f4751b0ad0ad33c5ccb51412ac9d85044cd270f224e5a8ab27627649c4d99e18649c33d41276bb86186799b17e2b87d27628a5593a07927c6792e5685dc8f03413b564ad17433c1843ca924a44d86916a38a9a16a30ca306716a0b51dc91818a2bab631a998bb23e9388fabe4ec18627d2717655817630a4e4ec3b99e5686790e19e4ed1b0a329d430448c51362fc9f14615f2b4519562d5570a319e4ec0ab5045f87757c93855a7624e6182953b33cad0bb0792e6628c323d250c30c32849d84891d0e60a321c5b14a8d88e9252bc27c43d1b09f1c45251d07130c5252314d4ec15633d1b08427c47ca31761a96a0a70a22b69491d30c2fc29c8f87730c1d57f5342bc29cc33064a52308e98655c4f91a14e286618a1aae25ca6a7613e8d82ee47c7711b29c938e616347c8ead2176508c68bb30c26d2333cad2a46e85d8b310e27c13e438ab0ab30c43d251235c443c6186293ea688f8a146ca304da7648c2ec9189b1e448c491232741a49115614212a3b8a730c2444f8c3224ad2c521)))))
(br 135
(br 97
(br 148
(k 9 20 0x4542b25252108f454b789597e5142565f95226649c5d95e50857820942524549921922565498a15253890a3e04da3e1a2ab86b08f2e628eab8d108e29ca15b416724e55cad5b5b50938a690a454284d15b5a909a8a51595d56d0e2ce827d4527664cbb9695e4438b58a5093a2a1c151c5dca326a55c939422f62b5670ad6154d08f0ce1fc539571ac25a142ca9275349daea1475349d8539275d51f19528a68a9212b13e29ca109b5e48f8684a09421469591f24ea682a45357329e2b4a123e38aaa28e224524215752ee11c5299d55caa85340b6a695a28c9f1164ec91a3e34443a7a11551c5685b54729a4549e92d23e10aab91215a27633a460ae266b384784588e19c214c951c9f14703491e47cad08911c7f0a112b11c44852a7a26a6486495a214a70c08e0971147485152842853b06b04113a5088a8ea0a15bcd15241aca916d1522ac538710ca428b791555416d3d21d6130434e29a9588730ab58a88a30a11466094e14eb48a4a2a32e55c9e9672d2af853a3e1815a53316710a6acbd8c92ea2be4aca115e2f48fa4619353c182c991566cab88b04d54d2de096a48a4a2a55cc2b2a2bc5e8608a69421825491528c1ec5551530a46ad609f29e609152ec5bd23055cc122429cab14a2ec12c454a32ae23823cbb27c45428cab48d8b51d25)
(k 9 22 0xb5912c292b26a044a5a4ad490b5a8a26cc58a117f48c5a4a2a9e4ad252ac49c112559491529295a24e4b53d16d27a40892843a5a22a5382852d23e4ec9e8710870e237d4923c23e929152b440ac20428246505b50d43e84d2845a9851272929ea5a13552551304568b085912d2c200928e6088924e2de9a923274282a684e9271520f2539826694552451d510891411126087b26a182938938a726ab5923195282a39560691492848f89d304a6ab29284389fa8e55d1d32415a2b88714e15a4e829a42a4a32881053a4a24a454ad0ca274c12c429c8a8439564b42c29a93b24e2a21021524e9795851527a56458452a8217a2845252d2ac4d4654a1a2a51d9315f087585890a090ebf8a492d1615049daea09d156508bd5acc112708114927426a539274b4c11435048505382aca745493a865685052d25649c5194755c474a389195128e28e5191d0a12b49d2822921825d860a2a13e548a394628a13e4d4c149cab1490a728e4d5612fa0ea51d4528242a4a688a387f23e29c5ac8f05090e5584d40891845705789127a2ba86344534c9152a3ac249c1769391f2764f4b094751423c16c4da3e2bca72b42d651caf93b27a11f534ab14a5689dac2ab847cab2765f4324548a1534535450d110e14e5094608fa9a56aae4e8508a303068f95a21c57a4e558a38ae169284668348af16b2848fa9a47829a4e94e19c2b8334c923d611614d52509f09d86a5a49e91e29a51c514504a388d1a54908b47d1508fa2a40851cbb28248c29c18a76be82c41a569312b085884eca38d24794152411a4493d0fa6489eafa1124099a2761a4268a12a410e29ca10a94b48f9562ae2868f8a3a9293982908564a12562a49386714e1f449c4cca388f27eb08a894d11e8a85394713f45421d8b2ad2511537d19))
(br 145
(br 148
(k 8 23 0xa909b152324324478c515c9591f66c2a493b1224e1dd410c929c5d459ca30ee302a38ada4e19a5b42929a89a90a04d8c22756d08d334558b68f68a94222a142292ba99a26826a2086919a508ca2443889694126a51c9d91f1226882425454923e508438a74b4a5584a28d39272825dd5517516147ca28d14f464c548bf02093e29413e23c9b192a68ce61c26d770a15ac47ca288f1423b8a717514a9385281749b16647c5196b17a4f8d2244ad0baa9247cc530423426c558a79814aca713e1ec2a257ca78a7b02538bd5ac304a087b1dc28c33b2e19b292a7ace34e59c21d8b39e64c63cc5ade2de668c38ab72c47d45115141544b788f22c28c28cc99512adab51d25)
(k 9 20 0x928335490690a129440a2a11ea2ac211e5e97d27614a19c3b8a728a49d2d14727a2940faa396714a928910a912d17a29d2509b2c28a93b1252faa490e18b605350dca86939560b5282694ca9852ca19a9a89558449d452d653429cdf0468514a95042b8df21c26d1f32e28264c4accd29c5d4a2a8e9284ac56b165349393d125181475491bea89921451520f64ea4a37c5040fa2d6a489b122545252ac9d89d304b12de29225a1628a9564d42929398751452466d2d27ab4851cb3a2a244968a919ab0829515081585410a893e05094a33434a2a51446ac2292c493d1610b0a2a55a822c2bf85156114917aa8ad66085481272acb117aa196f45450d4527a2869a95a2920a609d256a485186762c4da8a5382989110e558558a75040a362cb78a8a865589b3362924ea8e2921892ad3f2865f45ad4159d253443043346251526a08f534c59672b44d52d584142569470a492d304bcac2182519875140ab51d6101cd6151c7714e1620b12aca10a5274a305598b28c2b89f0a316c11ea38ab1ecaf0534a4ab61ad270ad29d4525a1611615d4548558dea3a76276146688cd0d12645a88f5f40d21dc1a45888e1f5153261629393b056c7b524cd15b4b4c150d21))
(br 85
(br 163
(k 9 21 0xee2c410a545290fa6483d85885e95a26454a2a5a44546281dca1162568b516690856858a42be82d251a922949e93b5bc2243e99222a6ca8622a14252935043a524d44113512c1b2908aa0c0ad64385097a10e9d8b15345049d8aa8a528a29253cad14522468a521a21453526c1354548724e24e308c950c0f6225292444849d93d0c25bca68fa28208aa863ea425845289147cc105886493d534488b51b24fc5995a24249c4a5752da5542aa4d91f1229e893a823225298213b1b256a3aab82a8b50a11cc598908fa8c8b28c1064b0a449af0421824a4c48bb45423e8a860b0a2bc8d1432c48e88a8b10c0a5222a55d41141524c118a2826494d0a5122344c69573023251917d181515215ac55ca1966115344588b319204f992a48d101dd6f24e3d9152846048d162292a091f3045f4a885e98f5bcc0a3209128449d1f4859b047ac238e5245e91964d3f1210c11850614fc589191f4a283e93f2a4488c2a4e2bc8919d54455c7313f112529912ca2520552c4d115a1a25d8ac9820c1484cb8fa112528a18e68a82f46890e214ab84b1421548f93e1922a49083da32274568b0919284b362d25)
(br 187
(k 8 17 0x2842aa56c9da521129693f21c4ad152ce11e5ac3447714a565570509815043b89487755c21c4fc771661211dcbb23e9d818a9490e1dcaa82b8874b4ac8ac9552829a9828d85a5290fa4f49083253b1825549a92946c2851502ba768ca9a02355b314b790e2c46886883ea9a2562528d90e4f421d210875d4c105088526c5245fc5bd1b162508d121c5549558456d670770a09291a23b8910bb27c529824755757c2c41acc51662d46489da321361423b8428fa2948a98259c990d107d11b3056b11b47c3456114a244ab94629a9389091b068a364a42749b1dc5a8d90574642de56d1b5ac26c3ea2a24223e1f42f847c9b4540c22ae3f936ac8ee6096705749cad)
(k 9 21 0x1452de4a55716b1352d6215a718f25a2c464868a3a56c958465412761cc8f97f17690863d412de5a49d8b34a55746c056857166908d925aaba76a188db0e2364a5671460909192b54d49c29413e9384a5571dd4529224e9593528604da4e9492225253853a2a0a75047d04d84787f15c26c7725647d4111a2c40aeaba524d53b30450430a5344f95218aa7aae2de9583e8a0aaea49350a550c46ca1ace14e8a810a304358449151dc53b2e22ad5a82356a18cb8a71a2ac96f16f4d527494061d2956d1b26a494a791529a1925389294d49c9d80d92b2a794e9296f30e56c1b2a0a4e46c4552b167115282a191b2a24ac505272429a81ec8914f59c93a524ecc15ac8715b05044496b15ec786f55c504731dc0fe24e3e9351dd252ce0d916256809d1b264276c798204e9283e93e538a28b38928d949cc11211a2a195b12946c9d90ec185089098a3440c2948ad847aaea093513b0548eea0a4211a8a8439621224f9821822ec8f91569c2bc524688eecb855d43087304a312927e50ca7ace11f25227e304771215341b88da3aab98726a454ad0c597629a9594f28674cdf811e5da7e304448608fa21c9494f60c534474875bc182b4a3e59c2366084c8359823b8ad0dc141324b78569a236494aae4d44394d0a08a08772255727e6091515d25092992454528c50ee16a484ad01e95a588324732843248f10a0215695042d25a4ec6484fa5211e1dd21143454c129d5f)))
(br 79
(k 9 25 0xb0945182564c588b2f65251f484a094319c29a11b4857721c9e91d56cb78ada6611b2b6b39a265c11b66cd1a3e5ec5188da4a3044398b1895accb94f029a3e5158306722c35a8dab62b6bb92b4a45d80cd46d293164546097b2b622c672825ac485430c90d1a5243943143345331762b6bb86892165456c56cbba36db99727a2b8958aa8d104b3051b11b56c5d814260a364f45694f60c770a11923044d88b09d4ac0ae18c18d691461123ba822c21813052922c59825936242a6a3e2524ac4a5255bc53460cc12862cc9597616615c4951f4755709aad225612c8d860ad22b52123a23e50c8da820c52845491a1dc46c09cc114a504d127a031b0a23ebc955504a493d2862d28e92b55c56c23e4d8bb2d6d3847d690d11329688546c9594914d55c0c6608ee4f5291930535ac0a164d4f16622c672aecb94e23a0ad93a68ac222ab789096112903d8fa0c91ecaf5ac4585894a2cc484585194540c91cc1ec9b0612cc528a34a4a193d56d4d13562cad17614527a15b4f5614849989aa8204eaea47c33557122ad84b05b4b7915524535555dcd18a48d10f6428554a14d56b0a1122344bb0598455812ea484aa9424f41a426acd86923c2aaada3e2ccad106a68d126c1352da5095b30a2b6baa921813361ecad9428a95727a55426cada3e1363243d95a115284bb585290266a4a2a47c9eac22ecc5890afaa198213a01b2ec3d8cd39e3048f0ce2c64f426d6f2b2344be826c33ade1ec8f9814a493b2650c51837e615290a499b64ca09af23cc1026d2123c2de4cc9b15e5245195728a94a9a0c12149d0604a49824d96508f2f45889d45411655d2912c23c4a51504699b4a4515212826088b0c12244e8b60b791e8c8be9a248423d61282266704a89152ae08e51a521674a41dc8f0bd275451ed6b05885396622d8507b03d91e2ec5e96716647d853058b49547)
(k 9 22 0x17a5489b46cb791f11f4a4b595b11e22446423cc1534458bf0599454842ec5a4d10909a2534770d14b45e8671668d8a191b11e648d90574a42ee3b96104794a11aa2a425541365dca1166948948ce132589820b297626cbb8cb9668da32ab80bb0aea685d9022ccab867585212de4a4a28b085da8a1025f869caa96b26c5da5217e5988f3045f51951c334688c911c1628c9be08c97a3246282847f14e484b31291214f4c115e8d859846c284895dc9e8509a22c4c117711b284e3860b6e292a697d26561030464ade56d7723ca188c9be1250b31462d56126c3055b276242121584c10d1068a2ab58c10c1324585214949d93a1a2242609192043988a81c57718a6088d23a5040bd4549b18a3261661ed1509b0a79365084da4a4f462a9a174c166c4558b0b598245890ab64ec05bc8d5246497d2aa5a4a09812b633692a9e1742a45981048d0ea50912608af060b4e454ad850a9a5fac294a8e2c2115060a525e94d5ac2fc4d91663d252ca18237d3b51487)))))
(br 136
(k 9 22 0x161252166a58a285f49d4c4615292569d816243a8e68894abe2de21c5da4a23a568438bf16a2f405d2ed3f2d20a75853123c21c515732744ec4ec873364ac7307312c4fc2ecd120434421c7115a57d290aa8f629c6317b09924a1769f91e27a4089d95564c4fc9d0a3966948689295dc2445d91d1254a4a2a6237a5e0ad2944ed3f127304388b31412242943288d10a2c49d92b0b34744acd117698848856912554b28aaa761628e89da562ed2508f0ee21c4b868a52af9560a7224274bd15225c558559822ec29658451d414c41f44eaaa2aa9496613a5f8608aa8ab2cc9d860a562fc4ed1d07d2ed2507b1275144e8a2a5e4ac1f423c39a8a275250b3294474ab12f0f69482c8412444a448853a5eb095a678464588a1554328892ca0894c4b51190c513e4c84ecb50f6314619234c44ac8913b05391e9189f09d24627d31061a5648c812845945f9552c426452a7ab781231a4988892d45e942564aa8225312442840ea5e9220c3204a48bd05f244b54649eac20a127c6644897a5648e8448bb2aa474ac962a29be165344928a2a9648c252af92369c2ae59a825a42cc948a0a4a264b4b320730ab2949488736421cd12d2c582ac9d9b2344b4929112be855af22d42be9d92929a4fc9194b2d2b081475155f16d55cd930e1b2b99232822aebe844902344235294f4224a12923152104c93a2049e85ea324942942f5310fa5089118227a62862a8a2a4688ab252968c18d386f1d71ed572fe47c69d6712733c1a29db1e19e55c5385395a47429c93ade14ec397f056956b38475ac2a25393b1a226c6f85f1061fc5188f2ce55d770bb19e29c672be08f49c3f88316628c5aca72562aebb9670164d94c42ccad24e4646889397a37a5e19e2ac7712e16a2cc6788e8fa224559191423149590e27d1b)
(br 108
(br 146
(k 8 18 0xa194b1a712ea78a09a755c55d2914159c166c18b385a5571bc973562d207b5a458aae06159d412ec184870c28ab97666c6098f15a3245fad22d243ade12e2ed970aba7a15655c50cad0912eccd9550ab59d6929d3b05889723a30ed385a458c8f50425d1d1621dd5714159cab57c244324870c1294304631610c121c8f17310a2b4ab8a75144ec5ed571cc0d49d0a48ca2f42645e91e13127aa296955c2cc528bd1674c48aa5227e4e8de9782745a4344554c1097325412ac5fad6938548979822fc598bb15614ea289d86b21c2847b064b2e8d8cb87d0f632e34837b8e0f64bdb719719c29ca52b429c4395f1dc4784782ec8f0f64b88d94e4a452c53b1e2be46d6b0bb0f697b0e2ca48452d2928a1515aca28b0b362d29da5e176c485d8c8a52a084884492e55ace16b504c79592de1cc5145d91e274282b586095666c5d8b9b068d92f49ccf)
(k 9 22 0xbba42474475152ae514478bf0fa2442949f867a3a1568a96b29c2fc4b1291763381ccb31563d86792149c11e55c0f6568af99752454aa2375450dd56468881056942344ac93a13a4c868a6215a2cc4d81c46795a1472b4b3256166a4859a7a28473047aaa9885083115a274a508f1363445f90e948b49950bd554678bdabab086ea6a176214c09792d25f49595914714e2c4438cf5842942b4bd4a408f4c5611550e69489727e53c994552f03aaea16a1615d45394b4ed6d0ca16d2b42acd12946142be508850399a25283995a14a67ada94856814ea194a9483dac29e82b52117324215ac38dd2d2505614d42b44389b14a3452f0a195621c1cccf08e19e9785ea7aaa80678e621cce99374d551a29489dac214a428554a092f285351122565aa6209892916618ca1ac22ec5394b51c28e438a52ce29c4795615626a2ec94ac23d92b0a114314a5687d33c33d7f13126a0ba9492b5ac584ac931161262b193f25697a2a6089489489d8fe57c478ce0b3182aba5e29c4ac2cc60a52558908ee49c2845556127a1f4448dd21c2cc1324a9922ec569450a0aee908aaa4e3744a53d33c484d382b46ea425557724e4bd3506145e895132276bdaaa214b6935256488488b2132338aa90615533c4692f177282559920e25d9452429884fca114f32e2aec2a765ac21d5f07d4f426cdd0bb28a6889d85d99e19e5395a16606755d5119e61c9884f5511554c46894e1424c468ab297a3a0ad33cb584a56719e3384d956142a08ac9310f60ad1f4cf1311c4948ee11d1ba978aaa625c4874551b))
(br 147
(k 1 0 0x0)
(br 144
(k 7 31 0x2242944eccd1764d45a942043a76648f61924f91d15f04fabe64a463748f1620c303a94226c4682f89f2b4c908c8d2454b10aa474668a519525448c8aa6218d2ec6485da322329889a8b514a284ad23ab484ec5a94245c8e9155242466491715a19a4f912232489be0c313e244df28c811a22a44c8c15848d94713a2aca2929)
(br 96
(k 9 30 0x6e428a999410a92da47d15276cc85152914524a5fc95a364fc2e694a2a4d5a11456449684f88d89797aae8949a22664c8912ea37c9f8514b69ba8a99101a5291326ea5ad481454b4dd26aa08d105e9ba47d1562414d22a4d4a295715713551d254a4cc97f2c62fe96891374c889493523652c9f9152aeb6828529314375891a2555810dd055c968ea9487d24aaa8548ab58c418bb28e34495af21571574b4a693f0ad46c489ba1334a525129624248548b22525149f9251e45b4990b6a365fcca87d122604ba93f34460424a948792f44c8a923e4b5155c44b42da2092d0aa25a2ae929125e5290fa2446f84f93a252a58ab1415144cd3f1253442ae5692946d6905cc5bc99969296a393b2ae5552928a4fc8d8554604495572cc4558f0a1535292b4488aa96317f27c4c9814b4dd58426a2524d48fa2a28e9794d37437cc50968df505250dd55c50c37541256147505252c2a2822eaa8b52c651c45d4509749425d353745049696724a8aa6625a9f8d1236ac86f899a524ac4a49a8a184ca6a1b5812ba164264d12d225eac84f95224a30c528ab55ca10d207509b3443e9ba2cca080b5292f22e25492b2845697a0a9374558aba521f4928911064acb08d12aa96894a76a893d0929324a4ac9550d251c50c136b79172b2514bd1be55c2661655917126468a5a47c8d93e14215927d2d22a3029491f12d4ec4548fa8e3396317620c958894c464949)
(k 9 22 0xa14a4670bd1a22f647d312ae28e0872f44b93617aad9574642c54527e1a228d332769782649e93528e4ed1909692f2c68c896946146a391d2a44ed3f14213e9894504f9594c44bd192c45142a498aa24ed3313b22a4788ca822e230c2e6455472a455d1d147464aaa529280b2254a90852ccaa8a18a9455290af4645a89105e9151332cd292ae2d4a11194fc5895a0771362fd590595a45088e8bb2044c88909910e18c4f85693b17d22e4ec5f4bb13e588598b11365a8b4a5e16206b2f4870bb1623d9424e821cb130c1464384cd170f60ee2d49b0408f65788a8ae17a2fc2d51d0ce4396216215e9193e17a328cd0bb23c2c48e89f0ce2442b88f14f1dc4755730c45c4f8cd09d48c735851913f03ba324b94d112122928478bb9670b125c53a7614d29252cb495127a9d847a6a186b590e29a25d5f0a6abe4f84b89b1128b83d88f13b4fd235bc1622dea893aac94113524a48c9e86195a1124d457cb492d2da5084ec8f495490588f613a438438da27c6151715148c165710bb95723c5696b22e5e8538aaa4630c3591716d284b39028cac264856c4ba8226a9d833986186c38a712d48c2b6a093f55c225171412f223eb495122e5649d962a29be09491d2a45092e0bd2a44c8a113e4ec43aee59c2c28e8d155c1662d45e97f2a44f96710ea893108ea2a49447c495572f25949d8ab25627c44a62589590b311e1f450814a6e8b127a5dd3b041a76504bd1a23342f4cf5c466d2f0772ac5d92b2aa27d1914e3251b))))))))
(br 85
(k 1 0 0x0)
(br 111
(br 100
(br 104
(br 134
(k 8 17 0x4e97a2bc892e21352829982598a4b8a0a7e282b485a54127eb084dab21452840b74b4879575055b056d77296a093d26ab2850c0ae3155b4b54113d12d28a629355942824395e538a193d2ae1769095f5840d65e8a78c556c9eab25bd230c58bb45c458692ca1ec9a89b25e8f85d89b12e1bc438a28bd0bd48c53412e919354f4af0b294548cbb05e92e9993a1454f456d3323e5383d89f97a2f6136ad92b2bc4b42a84488751434a4612f1a4b53142e49e8b508928c3151f09b2bc1bc449768b84f52313f4ccb985792e4f8518bb1330b92349e87523e538a292e5ba2215f274e113d0a18bd48c3395f28aa091f2728a81ec3c95e1b4409650ea29c4b4b495a15e4cc5392122427515111314db)
(br 92
(k 8 17 0x4fc4cd3b14d27e8f83d8a1a5e8a83d91f26e4f44cc8f92e2ec5384b84d53f21c132aba7a2b68f93728a9788f96714ea68ad93b5ad1105d8a293b21ca6a223169e84baa22768aabe17147c47d6718c1ec1ac518a74443e89d91d0855dc9a92547c8a96e1767085388d2b21ec5888a8af888a7ec592117115e2dc21462d2d2c48a858aca2ca5e9575446b08b04bc9d1512c5792141acbd27623808725c4593a2d53d1f452c10a4b8f60bba6a3b83daae4dc9d27e0ee448235710ee444b70bc93718c22c92aa24449f8b529d1f04f44586d09d1223b8d60d6454591024391f2ec13f1ac3e96209f92e55c6b26a28c9d13d29c5da869185e49985146b5ac5727663ca582b9460c611235a3e25e5b8a289d26c13a3688913528a4942cea8ade0d6a589aa6647c47d3b25c28a4d5790b2494a191f15a0769d9460aa2249b2c4122918b48de26647c6d2ed17)
(br 155
(k 9 20 0x27c48c57c464db11527c2f06313e8b853836b7836c2f2ee5040d84fa4614e3498a0c527c15a6d9362325a836d171170ee4f95e13e5389d96e218918628aa36cb494d2ec0532ec2ed172664f8418bb4ac19d2f0a30ac4548b1172561f81d89da2e4cc29d2b16959c4596e22a4d82b51d2ce2466285da2e4cc8f89626a18a918b11ec45c5384b85313629d3b36c4d4e120429a888db0970976cd7709f48c8b823aaf8f62be4749a91508b48c9f0632d22ec91a2e176077164730f60ee3e88314e2864d8c536d4509f11748c9f9330da13e8a87b46425c4f88ea9a4549192b07b2ec8b8a74bc9d099a9a1331ecaf27e45c6d88b14e0f615e8fa4611123a4d51f2dc20426a5b92148c1dc9f1235a4224db2ec1b64f84f8a715e918418771ec2b48f96e4bc70a2a3285391104592e534958a722a978630a111147c8a96e25e5d819c1ed6f28415a9e8fa2aea184fc5f31425c2448b47d231331622a25d8c52d647d170bb38450c4f83988315e4b8a69760b2538e136c57)
(br 78
(k 9 22 0x3169194105c48748c47d3514e65c37ab61b64f82b69d9571f44f8b8a4659d11133384534a088d1768b82bd712825244ac872a236c7091161c8e821c47caf48c15ccba2e11118ca706f2ec45d3309703e92ebb8a8ad229cce92327c12e918e131e43c48c870de55d5b13536c5311111108723a4cc971332ce21c7711d29c59c9f4ec57c8ea6a23a12eb489eaae6148a94d14e9789793b0b156d6b0970ee06b05447d2869a8c52225d89761c2048a8c529c4455721c47ca093508d29c630770871ac538ad4fc0852ec56caf14615e2990e14253a562ae4fa4626626c5a4b115a0aa5d8a08da2562ecc7a4623e6282d69c95148c978892225d53d09b23e15cc589f4fd170578a713b1dcac89aa9a12d4ed4113f4456716b65c2c58725614e8e89f91d29aab8a696945cdb5145342ea9da2a2764bc8fa7e2a225eafaf2584ac8a693f4e40ee9fa321495149e95f2ee12e08723e5cc378ee4ad5b13e9d847d3b53425c3153b11d2f45a8a32be12e4f8a74fd1117115e0af0bd25c2bc6b0af8d65d89691129d2b056d875444b9774d4870760e618a454c791f2bc29ca32ee0c555caf92e318578a731e9f8c793b07755c21c2bb2e25c9f48c22443826d1f10ec789708918c2349f8971671148eaea0bb5d42993e09e92eab8a6a661629591f27e2b81ad3d17614515c8d13e3148fa468b8ad9c214f4b42ce9a85756c9e92b12b2764d462a221672bd1516945c61c8aa3a6dade10e27e9783da3e0e630210e1ed3b56c2724ec5398a47d3f4442229f93e28ab482763d8875154d14b13615114c9791926a5142885f5345346d06b4fc4fc2d4579368f82bd1f5a5171412be8a89d9c20554b49591d0af1629a8578b14542bca70752b4444c536d7d)
(k 9 20 0x2c4538bb0afaca5344fc162508a702b8d28fa4659d35544a48594a15041b5331c236c2b207d4d55148c9986d0b125d1d11f0db25c4ec998b714e47d3f1694bc9a85889f98a47c3146b1768e89d93525e28cb48f61b65a48902843e8bd4d42352d15aa889c91229c22e9c98a16d5454113f2568ca4624655c3d89b14625c5391f1352f65b94927e59d5b021c47cb72152304bb0e628ad08729c3149b1b659d1501f4428c52c55105b846a2e9189b1ac22e12e5b85895a2f52365c3148913518aad8ada222d24ec18a4b84b95a2765ba4616ead89faae9e8a6845c6742a8ee244b710e2ae4f85f18a9187b2ce5d89a858a7e5351d04f83690e6294e30229c8e89f95f2d612e2dd2b65c6153b2924d4b3a2a0891f41f4b107715e26cad18a18a4f88b9766d8e607b1162145448d2ec4f88922213e9982bc8eafe444c50a11765e85783596e8f88f8bb11a22c3b85d94220c20cbd18a27c990bd10e4cc5b8628d6234a312314228c62a2a18a27c5195a22a0a131448889286918db0db2b4a719545)))))
(br 98
(br 109
(k 6 13 0xad33c23c4d84292e22d3b10e30c4ec4f97604325c4394213e10a4e89912e1424d89d89730d4d09d99e2ed1704fd3b162348a129c29c2989b11e1946189921a2742564654d14d2842f8992ed11)
(br 94
(k 9 21 0x6b25c7b524634359772769f88c8810b9102bb89f81ac95a7ea8813b145512e44283d91e08427c9d09d97262c6108f20423d81524974745249faae27613e6051d256285370a1a6e908bb85152f1164ac972ce55c9b88ea76a084ad0d0ca1cc5d899a8a23c11e25c7b05327d3b0ae25621d6b23e1722ce2de9597711d1729f89f25c4b44ed6f55c27ec2a8a2d6112ad84bae64ad0d4bc2949f89793e9b84ed3710d2424dc891512760d64496b2b614cb890d61426e5789f92ecb89684484b25c2253703d86b4fd8508908925d9759c11e9d94b1494dcb595b12d2de43a3267a2206b18c1ecc196f23e0d657a7e15e0d61ec9743452c9f93733c4f88686b06b2de10c6789f23e4b8a612e1ac4bc03c8eade4b453d4121c4fa5605da8286843a8a10e258cf0578c64ec5da6e10e3d8be9185c8af14b2724749293f24627c9109f4ec12e16f224349231ac5ac9d95e4e8810a69162bc5dc5327e294919720ae5bc8306b2ec0b62999e12e116488a515e4ec5da6e04b25c21c6b19e2bc5f54420c5684592e0de578bb47c0a522c2daa21ac8f8af16f5ac5db060d24bc8e89f05784594a48cb91a911d10a9583591652c5ad732745ad8306b06b2853719e1231acbb545790890b921c408528c19764182e44b08720c9704384b5346b13b0966793f4cd17)
(br 79
(k 8 18 0x14e2b440860c8302b5232948a94e2229d9160ec52c9d92310e3d89b820c4399e5393615f25c58858aae27225a55d4548cb38979234dc454465234ec29c91a8210629c1f4968afade25c4ea6e0a71329b8ae15726e59d5123c29cbb15f2a2be85388f029ade4e94d4f414e9ba6688a5606d53410d2327e33c18c18d3b12e20c2944ac8312c4448b1764e819e2593a20c5d88e14a4d8bb829aa233c33c9b20420ca68812ee2249f8a599e2ec9d92312e2321a4578c60fa33a6e8b84791123a57c8ba4225a14b14c29a5d92b4cc27a2988e14a22c489368b891ab24845aca5812c1fa562cec287b25e4fd3314b15c29a9594e22e5d8528872e25348b9160a545c488c326d1105b17614148d4b0ad11e14b4f45329abb81442948728444a422bcac82ed2f52425c6f136b291509b33d0d)
(k 9 24 0x2460ae0574e55514133c0cf2bc6f12e2ec618a692321c2ec57464544535192aa9082b87147d17047d4d45c6792325ec784788b89622e3585b0f63184e94312d484a294122a2a225e678d54642828ba46b8830d1711719e4bca089d16f514539371aa4d8918f656d3f01414ec969366785116f17c368890588af464c8955242a689c89c99e8fa2e5a4ad9151553543d93f59c14e21cb918635648c3689745c6a844a5e958e0820867a8a4dc514714e4908d55b414c1125c8a69860d626caf0872ec25d1d45c5f5451214ad490b12324844b8909422148f91d0c35242c6c591f0b1a464382b8970ce618890f688808562c9715c5d8c323a1a4225a723e1124da2e4bc146968c32764bc9c85444645929a5e599096aa227e88ae21b4294978b11769ea2e0358b22ec388910da2a2588a89028b91d61427e8ba92a2815a2f847cb925c1422b94a12e40865cc5a7e23e52a8a0a547cbb45c4b565185112ad9150f6be81a4250fa2a205f25cb197329623a2c43486718c97a3e0be179971360a125c3489b1ac5da2e1ed3722c0a522ca11774cc296142529168f82ed1f14d5245690227a116bbb260a547c57b0a09722c4da7e2ee5045182bc568b894e07c439361c41363484095e28c6b4bc3199e4844f450d412b214121c505771215c4505594b48b8ac831a825bd5723e9184b8478530ca3d84b86b21c17c4188f0f6378a706713d0ce48c8736210ec294d11f2d660d1722c294518b912312d29c8b16a2bc6316709722c33845a3e266256b3a2e6182ee2dab61eccf4450d))))
(br 92
(br 94
(k 9 24 0xaf88609092e1ec6b5dd2325e25e28a495171c21254e48ba4623d1f11122e998a511f13f21a4ac31a4657c2221da660ee07b5dcb393725e8f88708892e55d334ec25c830289354442f6bba3e2223b91505138447c86a465b88e9772324fc9793b0a28d68f89995e8b8465231c203092e1047704bd512dc889170ee3588347c8b11f05dc9722a3da762223585710e384af91e4e8448544972322244092315b2457b13715cc5891ad610aa588d04ca464744695a29637ea897924a15a8fa2e0d61231ac5151d2764449709d10a434448579214747b1dc27e0d63d8972bc4e8a52964ec8706914a4443187715e1ec4688103b0f64e88714c23e1512664348f92e88853c9709e5ad2f1ec4754b08ea968b9060892b61e4908871ac2256b1611ec4288103b4ec4e82a8ee0d645c208af2762748d03d92e45c9d89d24423a26a978ada465ac8b8d62d64193b264b707b0d64d4408910a28f68884749714a2157710e0f64449194b4dcb391e18921cb38b66781ec9ba3e15c4748896e2944e4509494547088f933106978bba2e21ca3)
(k 9 20 0x4b8a51372ec21c4645d92d0a54455111e91844443aa253803b48c448fa8883ea720654445125a9e84ed8545454488a3a0bb0a72d52308ca468a8aaa661866a91f1c20a50a714a9ea4626a5d850a2a22a0ee9e96e2461ac8a9860a52c48aa3a27630d1f1c245a422ce4b46693b232524cf04292e2325349fa6604348c6b2920b126c26c691331345448533c4cc1764d8b533c1f44d1aa4482ec8306f1a7176679368f8418428508a2358a506f0c3294bb1111760da10a4b8d65880c51122415725cb11230852c4444350b1224cb8d61125d825cb10872eca55442b44b8850bd8a2a464e44d8d64e85894a2221a49791223a4bc6190606f294bb47c8b1250710aeb799706b10c48cbb16a1764e8650a11442749f85daee2244b82dd1908caaa229392421125d9352c41769189730c2ecd54f448c5d86512e4e4a48895e4112524428510b110a4b86516aa685889b4fd3304ec8b2dc2b8631062bc28818d3b25c2764591211d274514b152c1164b98615a23a4e89601c46f4e4b126c2745089b2ed1f08514b07a4b89d9511cc25c630b111d4ecaf09d14c25c348962ec4182e86b0c228a4e8710d209d2346508d0f419a184328695c43884b1546b447d452b41622bc9ea7220c8ea4a19123a18423a9242936678ee8b825c1b42453d5244bc469128b92114e0861651507704da5e51445d3511f454b2830ae2409232426782dc8b92f274274cf12b2ec8f82dc9d11e16c25c6b15e0de5ccbb1462842bccd14e0b71e4508a30953d05ba8a44829c9a835a2e2ec4504509d48d1f11f1172d62b6af92324230c3ca7a224a50bb1364ac298aa458b507b13316e19e9188a19e438468b545c594468870971ec5b85b94e2ed3504e8891366788fa4611a5d826a6749d23517154618ee88867899921136555113850d))
(br 94
(k 5 14 0x144b71122949288706792e4cc4f8a3116384a880d65ba4627c95a2a19e4acaf2b41dcbb0ad19e47919)
(br 109
(k 9 24 0x1549f84292e1364e82193e06d594aa95121a2aa4351713714d45c21aa0a66a2857d3729a435af075058a22a6b420d6c98b78999495153b10d2de27e2746b1174cd352bc33445c4dd552ea2a2b28b9a6a5789a93e2b825c4ac6b0973062ba221832bd3b24215e1629b93b2aa485175a413a4baee0ab9364e8a29022144584e8969572324ad451674d4af1354355b07704591a2042883e93e23c3022a88f26a0da3e95e17c1b42256d13a42a9a26e4d47b2ec1ccd52848e89a8a2a2a2044f42761889aa9e454448164554348d13559411a2a84544429e1c48d1028e8b999f0d6204c493b09d0e24543c881474652bc18c409623844344e95726c23c408b114d4344e82bd6907a1362489d12ea288888e8991b4bb1f409728a578890b6284888550d221c4450d23470867886a6a25c4e8fa5dc7508d08f4ec588328b14748699a2ae4d4d529c5a4515190be9711b44fc814b41958526618b56c9fa4215f21a10d13a5cc4c8d6a781f5331614fc95ace0ae5dca730e4b90f0b79211a49f92b4dc2ca27c4b8b12ee9688533d35029d3723c4f8b10a76244dc5784fabe26e39a6a11e2bc6b0af89da6e4794308d2861acaf59c23c90b160756050d09a87357d594540c625a9fa6a28a678429121491ac47933133434c58a2a328aa8208b25c0ae2c64fd4335e9b8968bba6e4ecd7ade13723c7314526ea789fb166781ac47a6e11e9da2a06233c3e98b08f1cca78c68e8e10851514d411aa493b0da274ab8831422924ba8a09d99e9aaee12e4583985046b23a50c3795e26e2e69a94310a4ba7e8b95a0bb1b44f88310e23c2ee998f60fa4b856936454c3)
(k 8 21 0x678893841354ecad22259ca48b717619e9093e22c9592523215a5094522e2ee04f56b5245791f2b66795f2ca30c0d220450a2e56c679652749084fd172b625a678c3504ad14106b0a0a2e27c9b0da67826c5c4b5a2e6793f13e4ac4593d4e447ca10ad3852f05045788f1accf14247d2305c4ac857a82919392b4a4a2a030a5a1a44f54126a4bca49332b48f808116a34a9247c57a5e18c56c6d0ee5341c423c6b48ccf29c266978cf2ec07d284b714a4fc2ed2f4450d))))))
(br 112
(br 109
(k 7 14 0x12d0aaa5a5984e8999669a8aa93515a9889d93133419a234aa9651d5110544ad5a4a4a3a2660a112d5f54f2ae4e98b055d31505370a14444dc4dd314ec5049aac21794dc9984eaae8e842965155254812dc4cc9a91d0e64fcbf)
(k 9 21 0x9e84a92e22458ca705393a435330b7961095434a712e2c42b24f53b26627a97a6e5989b82b88913a5897a05e90d55c5882706e2fc22422447c5bd972c49717e17ab38aba1a5c85888e978998ee112338de08e92e5c9370c29662ce9a8b89491674d49747c4dc6721a23a06f2c45c9373445dc3449b96212e5ca3e1622cc9515123e908598772d42448e90f2f53b1370b32742749d8a12c45fa7a2ce1629ead614643c4dcb12c64482b84e83a9661629b88f4ec33abe05993b12e9993a1623f93e3d869d6f09a8a560d370331834dd5f09aaa2b38770772c40d12e456c9ea1a978470ee37976027ca517e5d9551a21652ec13c31a6629c9f972978294bb4f44798b09d5f42ec4c4d15840632e52f5ac8709d0a10a709d2cc274ad5844aa6a1611764e97a1352ec8e9a209d23ea4b1623aae92101dcad14e4f816290a7a5994917a13d4d4d112a1662c48917b12f59c34496aee2924ed2147c524888b14cc204bb08f95523a2b4b396614e9084493e2925e83f9a227a5d85da66328524b30b32b45e93a9b8598569354bc21e26247cad4d434442a3a5889a93a0965e85891208347d2108f96627442859a92539722b2172525332d613d29c2749ea92142b49594bc2746b0792b23a8a48afa663f84c53314143cbf9120a793d4bc4187728404f00d8313d12c8909795aac9768696e1624449789b84dcb916a26e5ba3e2624f49f0b513e478214b927412a9bb4e0832e48f88f26e1dc2869895a494968815f42ed614d416aa489d94913a25ab789529c2056716119c106539721725b807aa487f4449d92f23a57456a6e2622e45685542c95a23e98a6e172be847a4a09a4a83b9311372b49d4d4b304dc5daee172c1a3e2ca15a5c89ba624f53b29262ca689ba3a27aa091148405cab29aa5a11ea0840a2227c294b312a0894b4770853342224d82949b93623c3b9762744b89b96610a5385c96e33549434cf))
(br 106
(k 8 22 0x13527e2464f48b8c523a9085f8b30ee3c8dd16922448c0b09025e49e8619164c52d1355cc48c679172bcbb0b395e4ac911712f5212c643c4551d2e44f419e8aa3aa484c9310f23754104ad21172918aaa2e224a49420ad93d554bf9714849f80cf2cc588c54cc2cc62a4248d550990b2972998950b2937204cf1120b9204b116548cbb07525a2ec508772929ea2e43c8ea3218103f942b297e22e26a464a131e13f13d4ac9087f45d492cc284c51861661dc6297610a28aa494e2922929a89fa322244858f534525591170b69325a4ac919595410a70772ed73141292ab8215490d2162274b3474db)
(br 110
(k 9 22 0x9e8b789ba664f827c772b445c3148a93e2c60ad5945fc5fd594f5172fa0c555c19e9d96516655cad8b3a2a3b89e89f2bc4fcababa15a27c8a8d2b896222e1224c53d53415a9e82c48ba769f89f5051901dcb30692553b4d445c4bc2dc8d22e30d3914a11613f15745c770d213d45d2d0912bd392c445c8113b10a2bc5b92d14a20c2bd354c4b909f08a932598b929a04ca6a24a8b9622544fa722246294226a19e2953943426c26c9da7e14b136bb8b72ae4dc44a6627e13a3a84fc9b99e4884889c95525a3a8a52c42444b98a20c4fc9f2cc27cb188926a2c6678628cf5548116313d05b2c49f09e89b2965c49f3140b94b4c50b94d5551850232ae962b5a7a4d53909a89aa964892d17b2964ed3903b92258d330890b74e41dd3314a3385289716e2bc5989b20ccf45c2aa4d41fd711175749d95b15b4fc5748913e9e91611208927cc5058c893144594a2dc67955435110b311103b94b25c25d572ba44452d3b13b4c53913303e8ea27ca113910e5784a945264af84d5872662feab9374ed511330ae84457b27d332de3d88b296b189d8284c0a6a5f4ac850aca2e24ed575450f09da6a564ab9251594c4ad0a88929412965a4d296d5c49a8b8aca9c84cca143c88ab65886693316a1165b86b2621fc2462769289da5e9c95f2c21322bc4e4b89674ec545691395853513b2722769aa6226a26e9dae62765442654f464b10a2857a72284b10d2204b0887858a722e441aa2b288515b15b5945793309915a2e617b284a793f2ce9c9652c44184d93327c4cc8566c14499a7613e4e49da86a0a2a11a2d615e5c44d8ee56ca094b15b2965449f99528a4c43c9421429a8b68ad95e2723b94517215e8caca13e43cab93711945d3b05aa7258d112c44d426e8789f13f262504a12c64e4504b895e588589120b34ec9d08b9625755709d444994f4d1)
(br 104
(br 109
(k 9 27 0x255411414449691d22a13b5f445d410c09622fa9d8994d41593157d26a8889d88a9111e49fa3a22a4748bb1622a2b29a9490bb22e2fc62ae626a9589d9154741669aa1e5a56f02aa6a0fe56c5f535264b49492c24752d2742929a840a82594ab84e9491675649c95716d45d3b062a7e08559517292b48176b4a565bcac94922a56caf93d1694fc4ed3929e276ab8e604b84bad295a2e56ca18a0a7e53cac89da6652519056c1453f6653313f464399691694e4aba2229e57c5e54d28265cab8a09712d627eafb32088877264a088d2cca6a760e6348588b3a762756915b5252d13f2224b445c7329e0eebc88d13a55ca491547429246846a3a11a88857911334264ad17e314b48caa281650cd0fab494f0f20f2be921464535890b21a49aa762424497913a4e4b10892341cc5d82ed352cc6289d9652c427c8113a4c8a69512565a41cd3513b0d23348c9572c44ec8d266a088c94d2825a4bb93f13aac81e42dc57a32a68d391518c525770d2232ca8bd859a924553b474264a489519a3145f86916e2922b82b8594b15a44d859a7a1dc15c1b2bc234594b116e1783145714514507715cb318ab7857a420e64d8b74ec2245249d88e95e599760ee089235494cd1708d1762fc2ec7d18509b1f41cd792c42cea293a0ea1620bb204730ae3342bcb48b48fa4ea8a6249a96608526c5d8b119a0fa2b80e24b88b136588bb1cc2649d0b361c27c69315114dc4d44d48d0af1661f44096910a315111351a410a8888d224214579115650d)
(br 94
(br 139
(k 9 21 0x4b2fe244204286a290e4ac20c488b31ac514bb17d2bc0fc0fd195bc9d09113b1772449d15a2f844a1a123504a48d21220bf5dc5893f15d3709d29a50c1ed3728a6144484e93715a2852305ad2b26e0b69d8e61eca596607a08a2c94d2e40d61bcb30812440d64881dc9113e284b311a2643489b8e63d84c88921c57c5990d02e0ec2cc5089d07757c6b06b265230771191ec0ee8c84b119244b31355244348967c434a29376241bc5795a5d852cb31355e4a1a7e08ca9a5149d27e17e9181ec464b3274309221a40d6514a32bc4ac4892d15948d0d015c8124491a6e62aa210210e12c9d15a0f616b4645c99d25e12217ca8b0a2bc9d2cc20413ac28cd2cc568b94ec2e4b285c9661d4568892c45fc1728e96328a598ad68495809d1ed851dc3f84893e5d8628891621454e421c504915e44e56f1396144aca0a924e813a9cada4741ed731454ac588be1a42443484489d2925dac227252c5894318a9b809d2d539332488a0889514224694340ae9b99a13b27412c418d65ca9a18a13ab18ad08e8f62b4b14fd3304bc9d2ecbd8b092e28c3591d1225cc1729c8314a317e488bb52c27612e918bd8ea2f648c914e45cc9da3a2cc132918691422549b84a8fe1dc2843b9225d82ccac9221392454d10d17c889230d2a58f60d611a5d95a23a58c9684e4911394745da960ee1455948948c12255c56a965989ca7e5b89d8a89374fc4e54d0d62cc5692d15d1f)
(k 9 20 0x4dc13127c518ee20c5f89d87b2bc2f9371394bc9d19a2e455c55cc392b2ce9d89756c21d23027d5f21c5dd2f04e8de15c17c5f87510d4ac4190ead8438e64dcc50978bb2741dc7318a25e5c9372c43149a82a8ea12c1cc57a7652c4ecb91768f85088726e26a2ed1f2dc5149b852495a6e9a98f2222c24dc3996f56422a5c80c64ac3bade0ee4d45d85f4c49d21c21d6109f90ea28988a190e0f64baae09115cb306f1315dc8a8bbac24f8524628bb282464969022929a9114dd3b12512a4544cc1ec9722a266262b591521c8f88f9574ec4acbb5bc64425d2d30ea282cd1f2562ec9894d22a9ba5e15d272a285c89d04944a972588751021942fcb793a4baa22f22a25c8a1a728a84fd150254b922a5144e9575456f1dc0eea29152c25d8454bb4dc4fc0f63b8398b92c24dc2e47b08b1d40e64593a4b83d94626e57af617705cb0ec892e4dd3b065c972c42449d52c1ec9b9768fa462622622669b97622aa28b301943b14b2447f15e2fc9684b8e64551f1152964acb92dd1d))
(k 9 22 0x5d8544b159cb292b2665044e56d0bb5242ed1911d17b1ec4f43d850523224bb1395ac5ac9d957176958e629615148cbb112328b193b07627a1235a48115a5d82042997612c51440af62422048ea768f84d44c8552ec448ca9b84484b93923a1e4a482054d225511231942964ccb129a2b448c544a4a9a5d8a594d4751f14d28a504b8a7ab081029c97605d942469128682b4971662560af4ac428ce0da4fd1d13947c48cad03b4ec19c7b2c40d65791f1224497226e4fc4f82d45c8734ac4ac318da474296259660cd5f0b966c4f55b306256978a2a462564e53b0b922c2249e87b14b2b622c668b95941fd350892d42464587b16a4bc1853b4751f022e8c889214468691232624cd3713516a2141d49c9352468684489c8ea2154503d8d624640a2e3e94222c57c9790e16a1122793e0998d64bc1cd1f26ea28a7264bb0284bb13eb48792ca56415e4644688b1463e86d0923344295f15b3146449f17b08d4ec4ec9181548d45cbb04e51747d6312311747c4390a4fc45c9c93e3147304ca7e4d48c961475450cc88f92f4e54505d91d564690f227e8ca660962723d858d7b1cc22e9c98a03147b45c8114e1024d88b27c4cc57c734ac9d84c48f9025d8ac9191574e4a29630552ed3d1172461330731d4a108b2cc45c4f98ab289e8a6a2e4cc428f613e4758512b4ec214bb13f09727e9ea8a16345c45a3e27a4ad3515d3713f12f17627c9da7a13d2d5170b22460a15945999d0fa6d4b099545c2653f055214750b317627a9c9312c64754512f16a5155b03d93e45d6712f059932af89ca2e9a84c87907526a8e85947c9d08726a1172ec6684ed451734bd334e45949995d21412c358bb0b314d4cd352629585f4a293d15d48c45cbb2424687908d2151f11f474b92c511)))
(br 102
(br 109
(k 8 19 0xb314510d26e4a85a49b902428c55043a85682b485137314a12ae588a08505371cc2720fe27299ac2a096f18a0cf504b7a6e4082354517418a408d226e3a8ab8ab9692042822b91907333c409314dc484989192aac484085ba6ea68465452624cc90afa2ba4cc28539262b781f4a72860ea59ac2588508ca145292409370810892bc6789f0ba3148c8c35343a91e9d85880f286a2e5848c931505710a7ad203c96640ac231453845c9d957525451625e40532c4a2ad2624348910ad3142c4628b75e42342bc792cd3713705b8d21d458922276388488f22bd194742cc26e8c96211e4685143c9422c48c823d192442044696e4285788130a244650b11542c423a2c4408595144687932a598ea28a29c5b8b30eaba82053714e1c45081cd391632b655c572c42cd0d31511)
(k 9 24 0x48c48c4e52f22a58899a4217e5b82fcb71314bd1f2e425e5ca321d4bd15a31453a3a12e5088f8bd10211d4cc3392123e5245cc16623a5e92e2641250d43b97a4896216244a725c82dc8e93b4e49513608947c8c9420b147c4c9192b40da224b928a1d45297e434618c545c09f4dc2048c89088ba3247c5ea6e5996223c868102435354bc5889f92304da3e524b883ba9a2dc23e4d9661a41621629a8ee2ccaf45c1dc991230694bc95171435391730771128b8b326212c4784c49148c12a59a1e02525c832f449410a588af16e5e89b13b05d4c45e9172cc368988511224a89885b97aa4a3a0b72fa5aca68ee2644a88e88e96e48c2452f10643cbd4645549a94d0814ec495710d22bc91827aa68bd45c5688ba6a9c8830b717a1552dd1714e1065784a9362e21fc4a9668ea425c99e04d8fa6791908508ca7213e27a9c8e64749aa8a124b09622048684e44093109c8354d461c852cc1669a8852ca56c8b2c44189a81553923a6786786a1944293621a27208a235350aa23225c852c4b70cf1511624bc4686f26caf11922e4aca3025c4d88a67845a564844093212227a588b2a72474428908cf1951f11d28a1229a8a2a7219e4188ba565e84c96a5c81724645a9662944c89717a434cf23c4f4b08790cf13d2329c8b08921e4911d42dc0b91f48d0ba19c27233d350ea464b114a59827a339228688c92b11e1e48693e5bc4c94e0811720f65144f8a54e4b121a30ca10b91211d43482e4b32042041572de8c96915c2464f8b34ac4e4814dc22e3684886d28a27ebe966204b90b9484b109b96647827c538b92426788b26429a1a4b113222ea294a12e2725fc40a2e4849598614a15145ca1434c505984c91626d1f2e24ac998c52fd11))
(br 94
(br 136
(br 98
(k 9 23 0x1831492b69794b2de292af8ada7617217d56cc34ac545211414342249f0b10ca2562244ac86a4613f262435230942ce9d86792309417212a5e8c85092b08f14212abeb785f456d6f55c9981865cace2ae4ea7e362a2897b2e266bb895a4217286a5a122039977274913028c8b11576142321ccb3923244cc98127222cb92424355904593f56c9990d04c8f66197e438a5a3e2b256c5089f92b0b22320c35e44fd192b69588c92f52461555544b909119e478aa867a9256d450bf2e25fca289f93e47427d2b4cc52cb989797e8f8479770991061235445446b2aa20cb908130c4748f2669584fc27695972978cf306b382fd2f03b4ec4ac6b16733d4913e0d64fd4509904bc83464b91021cc4f89d0bba3247856d191422c45315b2aa5244ed675cc1941426191e5f8f62a24ac52d2319e59c8f896b7827c6195b2469f96b15f04c8b91ec464914fd3b6649089184e52b23e11f2841fc911ed2f19e1122449f434970a88cf3163d94b2d62ec6153b05da1a18c9c845a7e91891855c86a5e8f88b2fc2244893e23a2fea8a322de17224452a5e27d2b03da961722245f959176afa669b84c89189784c8b2244555235155113f5e4284b108913e04ec592920febb895a322b8bb2444c848a4605f8f648a1aa886509913e2444492b2953705f88909690e4ac5f937264b98be82fa6e17715d6f46430c9583f9222eca15449d048a6e17e2aa5cc528655ec2da5fa961029da722e62cd630812ed1f13b1060f64bc1644ec3d4e453491a562c4275775440d64e5192561c44ac5919e1b45448924410644a3e5c80a5a1a2756d29420428573534598cf0ca0cac28a2a329c89b89d17350461a562722fabb94d11933c5157f2e41372f6c28f64ad630488a62ccbb0af9595ed3f4cd17)
(k 9 20 0x1ec47d6125627c528398be464524117434bb1dc1768ba5628a6142d4aaaa28c82748683b22e9991207b274ab89756c10d1dc52d371ec5645642890d224225852dc1ec2245719b4344ed2f45d1f09d0514dc5b93513f26e8c83aa2e1191c44c44789d28a44a92679221175149b84ec488a52564ea661552b6245451454c4244528555495453733c5082ed490831422ec7323a0bb224a51228f93210a12e0455142448554499a324d4b10a899e2aa2d68b93a15b33c2248cac62e647c9d4bc47c8d0ad8868f65ad51116284c303593a21ab893b1350b117315b2c5551dc2147f14916e08aa29128f808a8b84dd5558c45d352c42245844490a144ac97547cb8aa22b20850852c44e8918aa3b92f03d03d45c1d912aa8588f214411e2aa32242214a2ae20551dd3533c9108c9555441344ecb08ca2c2aa93a2a22d84e83da7e55d4b067aa209933d4b1ac16e99af22663f96b11626a17352ca488b1944d56147c4bc2deae83bb0a429628e89a83b8aa0cf45c4bd45262998448518b723a4bc61ae61552624e9451945cc4499e8f8225452a28c8a2b0a15d11f554550678aa9a91d112588298892a21128f8a12953902cd2326a4dc2152f099a9a48d172c4ba8a54acb901729792126e488991452849caaa1728e8978a282948924666c5155b1312c47b0a528a2c54b1451d53905796233612291a9630c9782dc918f64bd5b55452d1d47c22e0ea30c8e9168f891ade5ac9d02b84dd7b2968f8f65fcb889d4cc0ac8b8aa8a10852e4b14acbf))
(br 92
(br 142
(k 9 21 0xa63da6a55c528a896e47cbb88b5ec4d462a462469583989daf65ac918ae93b2aeb085ba562b25bd850b5aa2454bf55448c8fa5a05b8f6678c32aa9981dc0c533614bc82dd374548f95109fa7619e5b94b11f22cb581947b1863bae62965acbf0b10298774ec5886b33c575332b42de8aa56c8852c5317e4ec8b8770b12b4294c288f17e30aa787715a2928a812a6a2f648ca493514a162a58b769443d371150533148b0c5a2ab08f212362c45d5119e4ec9aa5a1151444b5172926942c44e8951e462ad626a1025459134a30a988ca161524b285ad7909186a455612969a88aa8a0a207a588a8a5a4a862da52a259499a4a46a7210e18a1328a84ac7f25cc326e2564ec554b12ae3144553748c053315652765851713b18a455330bf2dc53c4dd4b083122b08a7a7622a22aa49552b4cf48427e3d825cacaa22cc25c544ac96662a2e2b22aa073524a19555bc99aa24dd2f08b98a4fc999861714ac55464435a7e5895d48c4ec1664b9372761915752319145cc50a69232145748b897ab22569198a4cd515944c4b706f0a8ab257412ca8a2e0f6c7a964ec244b733d19)
(k 9 18 0x18709756cbb95703ba562b44308714635823c970d66284e51508b4ac62862aae3f85e49c92e4e80eeae86b21a4fc9d96129e488ad21e8f8478484b29512b42ca30d7f464972aa58c27e4dc3f88f1ac2d93b1862cd390b2a9613952cb19710b64347715f56c61b2e2322969c90e11a0d6909191224c4b721e0c317313156c7b4fc4e44188715a2782dc9ba723189c85627203ca72bd90f1ec3b0c68b1106ada3215a58caa82cea8aba5bc9ba3243c2f64646b4e56b03dad656cb308715e2d812e568a64dc4891910e03b2dc43a1e9da5e6786344d54b33c1fc25c5789915a6785bad611245aaa0c322c11f22ca5aaa494ad0f65e4b11733141ec15ca690d1ac9d832986186958205731220b25781a57920c53452a5622c0962987b151142329460a54ac9f97301fcc1aa22992e618594572421223d9666284e8b28c8a9a06a48c7f52c2757b07f1641dd3b18a8f83b8408b282047b2258b1335acd290612a2cc61a76112316418d60aa2c81d84e8811ec5333c1ac1ac2faa5b5a514578a89866782257722c12e67a664acad0ac84ed5533c999792562a8488cf1232b5251331a91ac3d88b2a24a82547b11f1649982999e1332de2cc678b22b56b12552c24661a761615452b4d45548f94553405322491256629629c8b29391651863584e84b96133c4298d1ec30c8b15129ab182893335a30c5882d69992f58d591776245144e45998a26604e62aaab28a894513953430d3324a56409c274c328ab28618b75fccf2441ac2ca2c461861aa23581aa766782b91628a9995a12230212e2cc30d23544c504b4cd2b46517))
(k 9 18 0x11701dc51a2e998b725e48c4484c45b83b96a4e89510f23a52d3714b1171bc9d923514cf12f454b309ba465241bc918918e6678a298613a6ac418b30c30b31accf45c1ed2f17d2820ae9b96712e4843288728cc509782ecad2461dcb333c4e84397e2462a2132244b329a594244bb137166448ac88909f1c4cf0cf1322fc5793325517033c408e68b8692b448cc309188733c0966792b11712e408878e69b89198662a320ee4ac0e60de8b8b212a9b8428e28c80b3574b8aca54433d3f4641ac598cf45c464a792d22e9c89581ed5d2629b8872e20cf4653f0cf45d6f31428a3148ba321324649588c92b314205170d29b8c32b425e8c9351234dca289ba2e5fa3a22e2044a9250409224ac4f92331424619e454ac9354dc4dd1d2b647cb31cc50d7d17e909620c546409f2ec99a6e176528bf2322ee204a692327412e21c48a320bf2957726629620ca289f8b22ec9993a122b791f315171194c41cc6193726a4bc98962434a1)))
(br 109
(k 9 18 0x10232a999392aea282c9871592141e45389705b1f44d9629b8458a710a26c4b8ea27428a8ca5a0574dc21c5f49b8790ca538c32044dc8f05f2ec1cc751a40f634821ca70ea6780ae9b95a21c0ea9b88712e4f83e82b49bad20be30a7e4c4ab84592e538428504854643c84d25a5990214d12e4b4a7a3255c3c899ab258a3a04099e25cad04dc46491504850fa5984dc812c5170650b30bb91ea08599360ca184678478d25389b88509aa68b14ec990b108102b5452044e88f13e4d8c310e24434858a629d89b9325088e95f1574cc525770a4a762d657d2b5bc5bd6716217e524aba8a0a115f244a713a2c44cc8c8464b3a5a554a72921a72ae539872b28e8b8a62a2a7e1661674654545c2645244c97e2c42444c84747326c5903128a2086d0b314929c8104f9224e44c83d19427e1ea560914ad870a704fc1f6fc3698b2041365389f21429c990409621b47d1692845f81b54d2b258ca8949132398bb09f94d13e132419392442725889912e3984cd5910aa484c8911623e9668ca6e12220414257c490b29992d1171a44e52b43511)
(br 103
(k 9 19 0x1172921234fc2cd174ec06b1361f85924452826c990b545c26c8f0a74dc9f1490b226c23aa293d17126c99015d172929b9714641022d68ba8a4c49d1450a489b6148c92d4dc338194a29228bafa59a222fe09f03d26c264a324453a222bc568a548416c27c0ea2044ed3107b1ad370ce274b34448906925414e8e91119127e0af4e49192d117444a790f4645a49ca5e40888a6205b14a52c268484989221b5112cc2442d8d62bc4844f8af14f1ec5389707b4fc1b49b20422226c9196b2722bc8fa4209b2768896b2464bd7b0b35744a8e69b96210211109b2c4812445282bc9124612226d1114a9088f8af025d1759c4885396a8881362ca2e4bc2b8870ce23c53a7604ed5529a588831328b92a48d3909124247ca492314a0b14b434a724c51d21e12105b4fd1114b1395acaf8b5af64844851d29a57430a8e9192fe9d90f4dc2ca53ace06b23e8890f19c2724c53701996b1aca72ba97852c9f90f29d2304d232214244af0fe29407e359064742744887910a2bc369368b9665c819d1112f1390491b45aa224848321e48d0d)
(k 9 21 0x4ccc295509147c2444c89714e1161029d93e45cada7e0714ac3f87b0348994ac8c89b27c8f84ad234fc48c90829d3b05b551615234ac0b61ecb313307b30a3f9362563184d8d68b84da3e4084f84086b04494b27a5fc912aa4ec2947d2cc5789f45c18c2f68fa469f82f858c44a2e5982fa423d8a597e16627657cb58614a74bc3f93e4f45f83e8d609114a59a2e958ae9b821c9b02da6e5397b13b59c26e26e8c88c9372565549b205175bc1ac0da2951726c5386708b9364841129092b25c04b4ad230ce4bc4b94e45845a3a13f5f40c62652b48c15c4589c92b25c4d8aa8de8b82486d1ec909665c82568c82c4b923a5044f90e9185882ed4d1454fc8106b16291829425c5290229a2c49506b48c8e97227d3908109f94d23e5291d4e5490991022945093a099274275235051712317259c12e23a4ca561725892a2f6a4a6225e8684b84ba5612b22c870ce13a20c1acb925623e294bb0a52445882724184b84d244b913f29a48c48a8a0da48cbb0971722952b2040911945313226c9f45c21cc185cd710870515a4a108760d2f23e1511644884f8da1364085297648c95a2e07b12e12b5946d45c10e0da8b93f1443188b24414a8b84092e9c97286a220a5284ac82052d045a5ac88a6a962d4aaa2222ed38a78aba5a8e84b8968d631647a4610e0b68e850a2e47c9508f92b4450d484c3))))))))))
(br 106
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 134
(br 108
(k 6 14 0x1212b49f88750cab92926e27e11e4fca70f65dcb48478bb16621ccf15525c3251114955d2f09f93110f4a4cf025e4a4950da1dcad33c7b30415a539352be14e608db49c4451b)
(br 135
(br 103
(k 9 27 0x9b84a95227c618bf05488e09b4dc30c9f29a2eca190e19c46c7717e135252439372d2c38a093715d4fc339254bc2e4374bb18619d6715114a5385d85254327e4bca7334852762a225e9693b0bb50c4b49794319a2b89d94321420c2729a04aa864d84da6e162bb91b17e2ec77090ace3345f8ce12f276d285487210a9289787750cc594e5684cd5d2762b62d69b8a084cca91dcb996b2be554b0959276276554a4937474929295745341429b952318a49295d58f04ea66a88276ad96563d2109d8b28ee13aa4b1e18ccd04cc508a714aa083ba86c78c7a6a4a49d92f4b42364dc9494363c9793b72c4d42caa09494dcbc8a0a66474b98a1ac211b5055b25257c274214cd09ba9296a5e1492854d5ec0c6428a709d285a31b65b81a44291d1491dd6f13b16e2763ba662aa524c29255444ec2c29d84e96e428a51334952913b0b72664bc4f9675dd730a715514a9b87716e4c4999632c256c2dc42a864fca88548215554a45c8a54ec294214b7504505254b4c1)
(k 9 25 0x968a509391e3043314218210a24e478064f8199572b4bb2365acaf8a309681b52f5943a89524aa08c10ad1422e49d1415545394918f50c46d4f24249c8e96e0c19764849896e46ca185b90e4fc938a314e58ab64ec9a89a94117746c8e95f27628cb58a0aae29ca192514107505bb0a4fc854ec4ed4d0a1a829285ba3a0bd5049d92a2865349294123ab282b5254d450c55cb2a824d51b2c55115f1824b4a48a709f2745d8bf0871674b446c2fd27142504bb0bb15c3f89d0ce0b619a4b4851425345189698253a5e15b29a978c14ec6d8a88a8a9214e29213a8d925594a909d0449525848e854a62b292526a5d45dca6aa2374529422a214a549221650a493aba9555753b0bb1554ecc10c11525e80c650c3baca624850a75245e8db3342862a42e53b292978bba6a286988dd26e9696e998a889f0b2985274244bd2dca48ba8b7292544c1053a92908b2896835a98a7611c852921334b4a530493ac2010a569526155d17ea082dcc11ba2d65bcb097b2b60835044d142528aa8b71552c256c832146953305ba822ceae8dd594baa5a09691242b025cc604ba95f2f432696ab214e2fc634aa8aeaee5298112a152b28609615d449cb0ab6a48186b295534a5a4508ae8d24e98117aa685955b2ea5ccb79770b72940a127456c56c2f2a463cdd2dd5d09f19c10a5b9820c17642a42952d0a5305a514253a7697818297a924d4a095149529))
(br 144
(k 8 20 0x15a9d97e594618a719256c5da7e4f42be26609f4cd11169166948dd1dc15a5387e2662ca8891d09d15a948d209f2c4bb81fa229e84f94a1525044f91d2665948d9572a24f45dcbb2f4b74dc53429a4a8a68b295f26e4fc951dd3b2aa14f26e4a9822ea1374747746c2924a843a362689d8b62945d48d93b4b4129154b39512b42748e9791d42a256a7e0ad57d5b03a8655dc0690a6bba7e4e8bbb062ba9996b2b613f2b56713f0752aa5695d57d650b28ca27eaaaea09f27e4b8c197657c5495d2941774fc26e548b717eafaca668dd44457c2ca5695f1924cd3b29261c438a093b29c5ba4a678554c696e2aa58c5dd4352527)
(br 150
(br 103
(k 9 21 0x9f0a793a56888ae226eb18274ad17258c5f91150c10a9ba360bb14aaa93b17258c5495d2b24f42aa565b32de9f95b09aad229c478b48b795a9b89b95b13d5ed114bc15ab4a362d8428a92365b9251490830812942949f2ea0ee0ad2a288a6e4fc9daaa2d9253042a256d7f2e2152978a1a522ca27ecd894a5e664ad8d4ae25d86a511129305631a129e1612865696f0a0a5e50cbb4a4b88a7ac612f4fcb7b3214f4a4b91435444fc21d2f56d8d0bb09291b2eca511a67c4a56352444430c0b626d1712e2dd2f2b48d85693e4dcb192556416e23c294c11725d85989f982505631ba2222ca978b2a2e1594dcc79630a0b1e4dd85214584550284a9594650752865044495b252ca89f9432a24a5350751422dca52b5691b40b925c9d24a136165584ac9490ad2aa94a5e58c6352509795a5545c89d24a9d86082b4c1634928f68b8870892ea16b2525651712e978c6a4a21d9709f91755494894a7a06d21559276326a88978871862ec59ab68888f01b49d1665552f0cd4ec609252dc1762e4aca220b92b28893b27e53c1ed63169172bf8ac95d27653c9f8da5688884495a60888aea1554444fad62d25ba6e0ad444a089f26a8d8fe027cd1a5e4e8670b6bb8db9552cc13553d771dcb18978b721c50c2dc16e4e95a30450d114bcc796359c2744ec4d497860ac6bb95a5545984b97610a43a7e0ad4bc4bd110ad19c4bc8516e58ca7025d110fe4fcae93d29e555654dd33)
(br 139
(k 8 17 0x751764449a85d4a5ae230454829ca90a73044bd595544c42fcad1591522dd112922c2294c12ed3d1570b12fc2ed2714e9284c4a59a14944dd110a515a1825d829ca92b2888ac9552c53d5bc4d4097ac2b4aaa29427d110a55253d05b9525889e8a9594348b927419c5680da20cad53ca49413369793505bd2f2924dca5982aa85f541292b1975056820d8d53ca4a5e58d6b13d16f5546096328c2f664c9ba5e5b8b184fa960519824f8aa8feb784fa6a2fc14eaa8bb1664dd2f44529)
(k 9 22 0x44529162304938ad0bd24e2c49f0c153c9e8a1815c2d8c14f4459670a725c0c1166b494914653d2927c3f95755419a2d8a15c4555330a95fd2f0b493549c6091b22253c5697625e0fe4f97f2de5c44a4aaa662b45d93d1869b8a89292ce23d3b12936c2a42d2a193a18294827c9d19a5641b72749f172bf85897f2ca56842a5227a53c9997f13d56d5516909d2b4589851ba2522b55b59d2f1550574cca70c69490970910da56a5212258a5e5441492742a4ad25233e5382e4ad6352f056afe59c5394a252a7a66171252569555eca58b8a36bb81332ee5cd6129e56ca4aaa2b45549d4bcbf95155c13e59c13ec79670aaace56c274cc4cc9104b22d2f0c150c2ca0855a425c912b21fd5b09d0dd1fd294bd930594a19124f4aaad2624a895915b5244bd2908518209e999711224446dd4312e555775eca580332aaada5e4f4a895960c3baae5d855d5102a58f23c4fa222e22f52f1572a25d9350c99430832ea978b3abaaa8bda960fe5da522ca53d331331764ec9a92f5fd370979625945d8978978da29c598b4a7a2e55b050a7aac95104885698f1822e44fb3e53d550da2ec10a2442ec6d4bc59b1a94825eaa97f56ca316127aaba4e5b8b1856a7a56d3f04fa7e2ec50d2904693e0a74ccacaaa159554c695a06a524688538334ccbb0549695849e8b9125524ac9555bc2e29998d5945bc27c93b1a24e598aaa6616ebda520bb5dd7f4bc28694aa236cbf)))
(br 141
(k 8 17 0x4741922eca90d22145ea5e3042ecb105da5e668cfaa257c2f4bf11d2862866688e85a49d4bca90979a25d8c11775445fa6613e9f82142145da82b2897a2216ea48ba89e97523ab48cd84f93712ebf91d5942d28e8c95241b42b4cd843afe4756927a13e5284fd6960427eb4aea8889b8c916ca909f042a6e444348a92b45951d0bb0971722a4ad4fd51050a3a2a418c2dc770851ed3305ba665681b5111426343399226e2d99a16e266429250854dc4a9826782745da7a2141692eca884896228cb74d527)
(k 9 21 0xa6aa233415b2dc51a8636caf95924a19a9a94d08531a28d2f5240c19764294d2a2b28152948b297642a8617660894ae6b481d4594bf95297895064850d292b56512225e4a9615a45285da6a5349289294d0b74a55109714e494cd284244928bb13a4a4a68598b730445c9799a5e857d3117e14e2ecb28bd31a1769788b942152aca7a0b74f55b0c15346daae2224949485ba4e4fc2cc1414bc2ca42911142b484fa923247d05daba3365685d9114dc9a8c91442922842b4b94bc3b8bd2ae53d432dc9f8ae89aa9a1432ecae8b344429d2f0ad16725c3a94304f2ec2cc511925b99e0978f618c9d807ca4a5e3e8c92dc4393f14e5bca312f1771494bc9496e36d2727415a5f92714e2ee67818f13e9794324ae19270ad68403262524c58aba6e5b82741e45091d11d275c30975bd2f11a8882dccf0b70af95a2ed3f2ae4ed1124a49d510ad12f09b94225c1944c53f25e59c42897444ad1ba55427ca512a6792715127a4a49a9492aa474b095729e49c5042ca5ccabb865094f2aa4749e949149282134bc86b0ea4a48e8cf1a4525114bcb709f16e51ad25485684fd4312f0978692b51123a2225d8b129e15a9292e1430a9544ad1622cca0a6e6785894649c4bc19e97a2218cab856a6e49ca71b62225244dd5f0db55cb092526a4ec5f94f1252f22a4648abad217e21464a9217e5a42cca7176375114bc2ecbd0bd17e214a78772a24c46d95f49cb733429c2f42cc9d26e2ec6e82b89f2be5396e16209f4bcb72fc25e4ecb08bf94959d550814dc2e51133c4bc33c5348eaaa3b85b97a445951290a4a5e889571112dc16d3b17a5284fd110979922ce8899e2f4545570dd17229c5f8cf2a25b8648bd49d2530533))))))
(br 142
(br 135
(k 9 21 0x17213a13612a50a3616e5c89933c27c2748f09c99e274b714612a4ca6208533c988a31323684e48f92a6682c53114e1292fccf19a28e5ca4a11e27c19247896823c9f5754d1372dcbb23e1d44c45696213e2ba5b82849d4cc3a91f1ecbd025539146264ba93a13aa685e99a13a4fae209b8a946c5c9420632745f96e4948c8ae854aa21432d54727647d310b520419e2dc9b95213e5d44dcb11765a5650cf0ee2364c42d4a127d470a92044dd1f2b42ee1b49f22c2ba9889cafa23e23e6797209d136678ad46c95046c9533c9b88f102668a39372f413e2fd1b13a28c5e88f17c2ca2868d8b933c63d3717a057d7746ccf172a888b23e3da6a0ad26a47c9f10e46c5448f8aea522747b04396e47c430a317c5d84c8524b71322b46696247c4e8da6880f64a85384f2e44f93a4942c4bd30456ca69390ad1a25d8ab95b4c42e42dc5ca362b62ed3128629c9b9622ae5353b13b15b0d2a185f8b546c2dd2d33d21)
(br 141
(k 8 19 0x2cc53c4bc4bd4924255ca7a7a26aaf8544345354bc9e8af8ee588b08c3a922d49e8ad1a2948c789f2ec5f96e1624d4609490970bb89a8fa6141b4a9274b30d11524d4bb1822fcb751c4b457c445370b496d2b459456d251652e48527a1112d45a4595392a25485893d60418cb315127250c9d28425c5999a15b2d2b29510ee4aa8e5cc96a6a05c8cd2f21795a43c8952722e4a12caa3a6a5bc24aa3abe1429b9731314b55d0b753c51c2dc23c544b48eea397b1472e49789b12e34e9b95204bad223c4a8bd8da5484a9361762847716a4e85444d4bf182a394f19226c4b93e33e2541b44899a1422e44aa6a11e92823c5e51151c3d9a72d4b31370952dd21524cf)
(k 9 26 0x59af64dc50c4d54f02b69a8b32cab0af64dd2f33c544d10598d12dd2909104895a29aa799e6d84bc5c93a5444dcad9765e85ec889b629c4e92f5bc5455709ca6a4bc6d96f2ae3445e97e1764bc2c2614b71a225e4f81ecb54e5490b730c2dccf00b325c4f97334eb09375ec544a74bd35085149534db1828f81376144a4428b5554baac26085a4988c155c9493747c2dccf04e95a4c45a81fc489662142dcb526e8f8be9712ca4d56911f3041dc2dc9a95a5245f53109d2d48c85a97267833cb50810b22a42bada8b71525a8a5aea15a4e8a7942b08b29a2948689492a2464cd4e44a44dcb316a16e5ac2b45ba524e82b4b32ec2a256982129524ab94e18f2cc6084e8ab966304b717b4d49ba3e2e62c29a99e97a2e12a2f4608255472d4574b30a10cd8c5ab62229d95f11f2cc27d4f34e5b88730e25e5394704d83d88faf64bc4bda3584a91435f425e5387b27c1dc3f8bb8f65999e9a93a5bc274d10bf023ead85e966b08951769a8b917e5b8b089aa3e274d109729c8109d1a2948bb855d4f57467a6e0b896e8f9472ba0f69a9b69989d833c3b8bb5f54309f09e8595552dabb979444b198312a504ae94933c619172765ac445434dc1334449d96b162266679174dd5f058a6ea789682b54f22e6794917a94894a9a0b113a2ecb72b61669998b02cd3712e5b9512b6beaae2524e49e825a5ba5257ca499e334888bd2fd21)))
(br 136
(br 110
(k 7 19 0x2644d48ba529685b93d16656c9795727e3f89aa962d466859a7227a15125a4f8b922e07f555292729a816e5fc8b96727c9ca6a2e4599975744c41669993254427d792aa2e49ca7e0fe4ccdb056aae4d42cc973449d0689663345a8c11314fc5ea8e1372ca2969e9390b31dc1ed3b45ca185ba661669f8db33c14766c6887d12e1654d44d54733c96966224304bd46c2cc4f51b2aa2e412e27c5ba72334d119e224608494b3544a58bd1b645d1f)
(br 102
(k 8 19 0xa496e4fc0ad4bcb717e13a8d94714d4dd3314d36c46c46c56aca1522742a43b85b89719f51cc6a928d8524b32a2408a889781f47546d494e451c4fd2f13f4cd5d4f4b38db33c8b85dc5a97d4f46886483894d137644ad11734461aca575211511331191192cc46c8f2624e8bb11b344b708d93616e23c9f89b94227e8c96616e3244b8770970ee204591320a92d24e8814cc8c95a45c4f42ccc9484484c333c152236409192fa1651428d96652c25c8ba7e6792111b2425d97e266137484ad142538142464cf46c908d14e5350a88bd4bc9f8db1310b09374cc479392764c4a90ad36c4c847a324bc14e2dcb397d26e569194d44f52133c1669b89d14eab80b2aa25695d5b4cf2621652ae5749d2a29ea2e96925)
(br 146
(k 6 13 0x16f4fc9084b45baca6249793302b4cf08b2ec8f852a6a99867a2e0d29095215d33c528c1242234b31212f4b90cf14d51d29)
(br 150
(k 9 23 0x13297897a6e5987713f12927c4d49ca6e36c339422dc4d8d10b71b62669f94e2de13d2a2584a71a25552f02094e34427a979765449f1b20ee1065c84fa321725393d0991065b8418990825999e8b867820d2f11a538b913f4dc4d89b9664848f09e96e2e49b8d12b64cc6daae12e2325549b8d12522e52f12f252cf89baae25e54425c5d8a14f45c8b745c2ed3f1b25e813f21cad96f2d45b8bb12e29c36d57584272678db16e5c9290cf17616a94a2e46cbf1330fe5fc5d85a95514a2ca408b287f4d4554bb9b91364d49f0b5624cf033d294d45d96527a618275610a92aa544b716646c9493d4bc2524dd2f2f4688679b65bc1d40b5595611b211e29c4cade2ca1b84f8b315c205332febb8598bb14ecb8a18b31224f4908a913d1b45dd330332424e454b4e9b85957725eb384f92e0972a4b913736d3f02e4a68b35dccf0b929c6d9292425f8689211b64dd5701829e8b32ce978b193527d290bb2aa1122b25396309f52d294dc4dd3b2ae32a13eaa83053d5bcab8bb08525c9a93a1392324ea7e13e16625c5da5e52c275570539329faca27a5b8b595727e4ecbf12f14b4a42ed6927a0a32d6948590894f45c8bf3055109b9656a4cb8c2a72464b484f5610caac864d376d45958d097a6ed3858d55276c18a598d272cc95d1630b3a5e52c9d2b21029d8c29611552d4bda6eb789896113abe8a582ba6e26eaa858ca5ac2be93d1552c2978a59372ca2d56f544554c98b7090a96b392f3362964bcb6a7226a4f49b8da2a22aaa5ac69489b8a916a10290972678d945cad)
(k 9 22 0x1990a6045493909d4ec8b84c9764cc5393e29a618db019c98a3e4dc5393e9788d91e2624385d84084f93946d1f09f4dc478db22e29a908284bb0f66889994e5b8999172362fe9b8509862e428c871b64bd3f1471332ec9e92914723e8d97e1022a49e8aea3213a59829d2f2e49482b431a47c6726ebb93e04d2cc4290e15a3b8c9b0e1420c62849b8bf27c4283e9922e428e3b93d2b56509f1ec27a5087d0772b4a907b2dd1b046cb34bc6d9172522664fa7228e07714721c9c93e61c3d9424dc5c9860f614e5689ca5e30cd90b2ac6352649391869099e08f10a9a8ad0ba93546cb5023e4e9294d45aaa22ec056d355dcaf8b51b6a8a3e604ab94705d8a92864e96d25297a665b8c109a9121a211f18256c891a29e96d29a5b84b97630c9fa420ad2ae3253d1728b89a9b212909d152528b52be05ca662ed2f4d4b72963644d52127e5355d13f1292245449e95d46cbf2f41b24bc9ba6a47c5b8bf29a04fa6e5b82dc4f8c3224224ad1728f89497e11704127c528b70b92522749e97908209d2e46533c4f47d4d4b548555)))))
(br 140
(k 9 23 0x7733d0f27eb08a70d945cad14614215a2145ca669789896e28e13d5242b413e679765754715d43ca10b72ee1dcb394b5cc5246905297642843a7e1866ca3614746caea5222e2de13e16546c9aa7a25e5a9172dd5d27e22e9089a92f2fc10a9f93143c6c97a00db96a5bab6978bf0c1ad25745694b27ea3a364eca7a6a1763324a4b096a4ec56a1e49d4d12f0948b917e2c499a5e8782ce9795743d1b1822ae09b3049a96527c5fa2e1351823a8892965649394d044a4e4cc8784896326610a8782752f1d460aba4d52908f2ec43d3b22e5b829c9a99e43cbb96509a84faca36ccf50cac88793f5341666796e2868d95724e21e4eca18971a217a4d4b706896e93859d4d36d290bd2c226a46ccf1a208f13a9f8d15bc14e408d105b2753308f4f45c868a52978b593d15d19353d293165f433cb919313d4e4b705752917a97982276342a593f1694e5612ae365172b41765b8b314e4ec678db16727212959c8da1e29c5346796e9a9570a72ce4d4ab92717236d3f0bd05e93e878879a24fc4d49f97e10e6786784cace598142b78b1106214b293327a2b49f1274a4458b908f21c9a8b729d2f0a715529213e21c9d2fe4fcb0a5e25e5b8bb27213e31e2cd29052d6f2b49d02b52f5846093225e5b99e2525c9571b28b96a9684284295a4ec0b2a1e19ea493f2ce8d88b4d44bc5f9664ecb513b3042365a97a05b93543c53aba52c2dd33182948978568cf16e598bd236968a385ea7e4f467a2e09f99ead93d26690a4a16e266878972ae06192a2ccb751c9f92710f2c225a678db23c13a678e61622ec9985fa6a14f5244d4a492a4b4cf46c29c25a5996e2fc67829a4f4b11352f42cc892dc344bb0b333c25a5997e8da5e047a5e5389789d33d6f12d0bb14129d7d13d2dc5bccf45ccd)
(br 90
(k 8 24 0x1393344e91b1720b753c538a789491f33c68a9a4fc305372ae1828b91b4b433c45cbf17630c438b713e2c447a4a0d12dc3e9310a70da13e19e2dc938bb25a4f468a9a50cb2a520534e53b0a7364ad08f81451f14e33d4d17d50cb282aaa6a5296853972364ad0771724c86fd3928c9d04f91714e1724a4bb99e5689cad61724cb1602dd514c41ecd12b64e44e53347c9e8b910e09f33d3f46c0ad2da8fa3634450cb72c6252b595527a9b82dd1f16233c9d85fa2e49c53a4a9aa4251c978dd)
(k 9 23 0xcd0cd47c9c9172dc9484dc428a92624e89719a33c9f9434b42544d4999666e850d3513313f47ccd14d2760a62b6b291f27e5d48503d894814d375349f99e42a7225229c4b93917e26e678a793923e5b833d3750d3506ca7233c4d50f14321e9d8ea21e2dd5712913f21e2ce9aa722725dd6509755ca1a8296812e6689a9669c8bd13312d5d45a56513ea184fa1e6e95a2820b62e65b9172ba276969720a933c17e29cb3a762a42b23245c96e29c9dabe12e1525c99e0a72ce67b1611662c369991762a51709b15246c254bf1162cc3b8a711e27c7347c2a24dcb705ba1e5352927e2fc1a4a68d11772da6193118255c46d2547c16e534a1a52b586343da5243c53425d3721e1025dd1f27e31e52ca1983172ccaaa29e8d8878b728614aa793f5042e5252626788789f99e4dc94a7604fd251574c51f2d6364679292e5174b44a429e55d1b1dc939372be4ec8b94d26a3653d2b430c47c17687a3621e9b93e55c4d48712e49c2b53d0689764cc23e2ecaa97d2ca57c93aee9e93b2ae5ac2b212e554689721a25da3e5ad4d14d0b5a4e2ecafa8694847ca695712943c4dc19976bb93b10f2752d2dc2dc11f13d49cb7186a6a5228c57d1b2fc2e494826c53c9750c5fa7a8b8618b713f1623251705ba3e8d88f9769297a0c90c34e4b5943274b28bd0b18a755ca18599370aa8cf2be4d51f15526a50d3d17a5b80d2a693547c968bd30c6893a26e39a8249409c93a2c4ad1761122ecd12dc5f80b757cbc95b4d49e8598974951f29267a3610f23e5acabb0a4dc9e847c9b9311a24e96b4d433d3924a9d89e95723e594cc98b11f15726e1a57d2769c92d24a8b99a37521))))))
(k 1 0 0x0)))))))))
(br 141
(br 111
(k 1 0 0x0)
(br 91
(br 108
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 134
(br 103
(k 9 19 0x92a5654854a3a1fc2e49716211d4846d1822ba2a445c21d2f07526a589422424482bc3b952232ae89aa564a88f0328964b93a0b4aea4a8b925613a1451ac2e8892e496a5e145285590ea0a913a50a1e428878a135415253c214a12544b92b2fc12e254a9079474cd0a293a25422433e2f93a23c334871d4254672cc2a408e8ba5084711e4a8ae8a912a97888a424e8549663041a4cd32419a2255312a2848b97709790e4444f49ba5a2844a8b30fe958af12e5280be478af12e0f23b93a1ac5895908f0ee4297613d1113353717e12b2e29b88512b4bc5055301d87f54c5987756c2e49b8634744dc42a2ea7853c9d14a3883b8973221182b25089325645c6d0e233436e2e45d8da3341b4669211c57715b2cc3718d0772144983f854896574668258a2a8253490825a3a4bc348c6a78a511e03d53c3725421454a4a0891ac4841a4cd24c3f88112f2841b48507f26a4e83788e12e5281a48c99a2144e92a0850844a9370525481086b142254772bcad)
(k 9 24 0x32a3a23a1fc8ca6a28a5a49894d3244bc9b83c92e1c47514d4ac12e5497119208f26a2bd2f28a06313eada4e1d83a8e256830cc69494bc8e80b621a5e474abaee52c2b49894d25627d270de15e27ca6a6a4a8175311b526e56a2e2945bc09693e232dbab6b885ea3a36ecba5e1fc1124f8a94dc4bd2b19f54c23a21a2e59854854966134388951225e4a4866a322245c96717b3245dd3712f27c2cd2b01ba325a44a88e9720969b95a05c85f0af27ca68d512a2ca3554110ebb84310a9b8b8b0610a3f9570ad1a2a793524c10acb88e96107e1654f2ae07d4748733e344bbaa62fc2bc5449a9412541dca789f28c65d2f1a22fd0f4cc2549092d19a2e2568968ad2423a81e52f13145d8d12f24e45c5094a346644a0890a6e4bd2b1aa15e9a82851d1123445c92b13543c43c850c12fc275370a956425aac94f21e5689a90f26e564b2a9a2b6a98b8856d2543ca796550423a4d4b315a668958428a125a989250b92b42cccd16530517093152126489aaa882ca9b8bc94a3554112d2a48c949054a1ea9896a6a2fc13e4e8a519a2b46094d16147487a5e9996211e0f22e92f0d62b65485115b0449414dca6a7a43c51456c3ca6a5245148f4bc4647527406556c9990f2753107721412f2152d079244a506d13a5880752a690912ad93106329453d330af49c8e89e8a91210408850ec8906d20c8784856526a2944290f464244bd1524755b4bc8b88793529a59c8891725625c5045492112e4bc87ad2346988448b22942942bc87912444548a8a2e2a22a52b25eac91d4dc11254c8baf2294998adab29295a049912ba89114f514478122579330af26649883224244a112f1064845c53722e4b97a17911925d5b26e26241969152534ad344bb))
(br 140
(k 9 22 0x23e1761675d4a39352c48508513ca29a21745f80af2ed5b2662c52f0ee1728f8970b127d211354ac48851c0324288328e588a39262ec989a233c88850ccf26630e5f95714929a295470bf0a133d2f0a534424c618d10a117c9c8cf47c30cbb4d425a9790f13547ca2a425a82444d49396a688c12422553d09a96a304534958c10bf29433cad43c5052124e92825c4a4979224ac929392424d4ad2cc13e25e5992926a4ac2c44d17524225aa592f2d4ad24e08f92a2ccad514a489784a90f2924ad352842424d4ad14249ca48954f45c8a527428a8f8509764a45f825a8e24e176294b50a528a4d42851116a4e851527304505214f42249093143c09a95e8fa4253ca386896a3044f4bf2ba24287868a4ea685745dc579262664ea1e52cb79670bf53c24cad25655c0a54a52f126a384ba7a15e0972b4608b514a2846b31621cbb18b0bb14a9789585d2bc51c9e8855dd1f05da922e4a691f09e94928a94a8e4ad274b4224578bb25a48493933494bd09719e23c51433ca69314ac9294704ea3e30c47caf4d4ad11f2f411f2558512d5d4a2847c979452f447c6922414a9786923e5892511f044a3e23d774d41415dca388fa921b836ea095723c3b834a5e2f83490e6796619e4ac3190f0bb93a9786d0ee20c56a2209506725c2ed3116229459a3e0ea5f812e9a97628ea68528bd4f45dd33057ab68f8954bc2ed0f344cd14710f13a9a818624cb4a6a4a95a52433453cc12ccd5)
(br 142
(br 103
(k 9 19 0x142274274569622443c8a78b52fc2645785f292908d50ad13a6680f2499650935cc2687b0a890a3293a29213a428971a45784a43ca962149c935007a1da9e4d45bd2b10409e2f89710a3293a25647813d3d10a2c4770852926a94205a85a87a9584f26a22e9c8970f2508c12423346b0a59262149a8358b52824e44e8358763029a95e1ec1946683b96a324a097309307f2142bcb528a245171654d42bd5712c3348793704b55cc083f8931321d4af484ad05f12953c0963c84d25224cdd866af229e90a2e19a17d2b0b508c2d43711e19a354872fc9503c8be1174f53713d26e4e8274958af17c1da5e10e12621cb552422e4bc7b0de24c17c872e44f4d51620ca9084988709d25e524909720da3b86b16a2bc9504dca483b2d42d4952843e92123c07647854c7b10e9497e11e22e2f8c58763545c8af49466852c08c8545c165532c2242214b90908ee2141d4930b91ecaf04295e22e9e92f4ac06b44b55c9b8ee8b84dc5ca2e25c888a15742529ea560f65fb1623c0d623d2b057a423b8958c61269a8a7aa6bb95a54825ebb8f623c3f84f4252eecf82315a26228a2643b95a5241d49503d09d2ea9c84a95250a9e0a6a9e349770f21dc9699a1426a83549521cb3)
(k 9 20 0x5dc68a4215a15a909615748793525654d3324e1828b887810a5ea1ea695714957c9884ba2e304bf0c109497a4b99f51c5243051752c0d14dca7aee2fca994722e4c460a7a0a14f44acbf3541a29894729a25c6099a14f15a979212564dc05a945524959422b4305174bc6442cd4952c5045b52f22e6fc43a429482baa785f4bc2a45e5374844840c6484a4a5e49c2924aa9a3d80f632a5e2145692e2968b92b4a423c4a9822ee0968bd53d2f2569983724e266a39665c8a794b2923049c92d0b7a5ea8897aea3349a9210ad4dc525174c41bc1bd271451661bd1705254f13525c498c145c888fe0f24f84b95e2a62cc545350a14ac285490b3444578c14bc2a4076508931922a43b92a1f46091e13244416abb9429b82849aa5e0c9284ab8c145c88a6235268c2a45992b5b4c895311726a0da4aa5e15225e93ab6166908478a59112c24d4550550842cd2b07b325372b53d2740fe5c83c837850a9e5c8ea2441944d44843d0ea5c92a12a3b89aa7a09543d3113525a4f83e9520f612a12e4986d2423294112212a2743baae24e5985986d28410ab092126626a26ab6ad24c4242b6a522e468a5a5689ca4a05f272688688954bc5f8a4a4e25227a4bc24d273449281b46513a4aa9a1421352847b5a413927ca11522a2ad8ba8979212f25355112143cd109314252d3d2662ae9ba625a82d4953041663a828c832d4429650b32b42cd253342cc5c8598b5284d52c41525690f054a62049a62878988fe5a942035a62408d12644385893e1a24885690a1372b44c43592f10e27d5b27424ccd08b81da5e4dc1ac7906b524bd0bd28a26e9a9a21a24f92e28a2d434427d3112e2a4a117c1a2988ad12e13131e0fa4b97a2a65485f0c78da26a4b9a227d2f09597a2a406d5154d34497a4e2428791e304bb))
(br 106
(k 1 0 0x0)
(br 144
(k 9 24 0x1650cf505372a656815b2249895a548b143ca695e1f42a4c302ecaf2b51717e21c598448bf0589a221e33c514604a525e25234a9e296cf845ccf13223c5289f1a2244af15915b4d4ba9452a45c4c35b422e2ed6d15b29e5149499e26a68b221869886786d0752525488f9a22245897215221e55d5b14a2a29894d1669295a9682a424ca08a099e5795a45c950ad05b4932b498a6a0cf5c4a492923e4ad4b06195a294a49524e421c56a4a25647c549393444b424449861a6a494ad14a5d96a02912910f09ba6a2d495ad2b6866c1c52901da6a54adad4a5a1924a95a1322089eaf22525c88900d25aa6e534978891524e4388b92b5312922949d09ea5243c4a42da57a6a0ad26e4ba7a0af25696a968f8688a92621452b48ba7a1061220d10ec9e9170a54dcad2bd3514f5244397621e4d453cb327426a2a68f95e4f48b933494bd0931663249c859a621269e89584a9662e24ad3d1174c4bb8af33c4c42453d274594b113308b96623caf93725643ccf4945d8a78af045d372bc8886909aa3e4dc2bc9b89d5b4a7aee17611e678894bc1325a9864082bc9d0b6a6a99853d3d0d206b2bd3533c1a4a0a9a4bc1261ec3199e8b92a06e47c8896608f2bd2515b03d82125eb5847a9e18ccf23e0422588324a2d6619332a4ad0b112644451456d412624b49797611f2ed3517e1628b845d4526a9b8ad92d176879a2668dd)
(k 8 17 0x45ccf1353445dc47cd156c60827cbb22e29a4f4969a2988a2a9225a5f8358e20d615e09a89e26aad9672bc4fa5e2fc61a5a568056d912a4af18697867a2e5693a15a2a42fc9f172344a516627a0f62ba2753d09d4cc8712625e21cbb0972b62e51f15312c27a2fc3d8c112d8b0978bb042a3e4a44bcbb5144a49d4d4488b52bc1ec2749a822e569764a4af4bc878bf14613a2ec879310f64385790f24d2d2f424c47c56d352b416a1d4d11f4264498e213d3448304c9761765691e0933452b19e07b15e678bb1a25251705488733c8f8d12fc3442ecaf10e5e82b44e99e0fa2745f2cccd09e96619a2ccad23e1262d4669a22244ccbd13343c52c4e4b333cdd))))))
(k 1 0 0x0))))))
(br 118
(br 134
(br 142
(br 108
(k 7 14 0x9184e8438f607b194b10ce5985547d32455cb50a91621529e90a20c2d46342d51113d222a892148c2149b2d2538588a890a29e97891a4210a4d9420a7a46136afa42554b483eaa22421369785d44448c978d216633c9e8b51cc31c559222465449c93f0c72ccb12b44bc2d53d15a26c55cb30a9122639310cf4848f)
(br 116
(k 6 15 0x5784fc3c95aa283e99e2d25286784daae1569f8a52a45cc9da721262ca3b9610cf55c444971429085294e5d85dc2f94f55c8893b056a7e578cf1261624185691e15233c7909d19e348928aa841a762bc9521cc7)
(k 9 20 0x2849d96648c15e568f233c28a4898a042abe5a5514c4276afa722a412619e514ad0912343a8488af08719e55c7109d8cf514ad1b5255412a44e8a509109f2765486912633c528f208603890e3b841122548218ca0f2b485483b8e22c8294bb1222742483cad22bc2bc592b43489d8a92cca100ee488f61b57d0a9234578a10590f2594650ac8af8a34e49114227257848952628564ad2c2529621422445793b1624e423c59856a4633c528a32a4b54845a41225d9520f20f236c51a4621c26c2f856a46388598ca1b49881a49f0932a46d9425a8549310872cd39139048c912d49893912e214c489b1e42d4a903cad225c5d9424081b63b96127a5a8ab0fa1525d99e19b2a4248a72f2204b48790822b42423c942164a502c8a90911e43484895e0f25295a15a28c2687933c4988731c0d2508438298cf5cc33d971595845852f1412945445a97d4f4174ad2a41212a49c8ad306af95327a2e6272164650b54f456854b069781ed590a52a49c8d62729d82c887146208db244c505296a4c4bc8bb1660f22d4690b30b31c42c8b52a42a4d485a94e284850b990a2b53904e4b357cc189c90e2ac0da5a8f2328a89a90c895b21ca8a72244514a51394846f4c68b51b60b255ab216a5444e4af09148452af26296288819450498a7a439271212b433c23d211624c49b0ce06d2a4710f624429c53d3f09724c6783da824f455c53843a7a0f66793316115a33c4888727e25c934844844849c9264f5310a909192a13760ccc97d34a4ccc295a302ce8ae8ca2d5210c6a422426785993f2c53909113a2d5311a53b0790ab1394f49395f54c3389f15a21c2be2ac3148734e4dd2126249523021d771ec594a295d48c9f8aea62494515390b5272baa761562764187d2c48b95e12a2442b42a49508a122628328254a90c23d86d15a26c5d0a91361954548412247a6209b03d8ba328ad12a9095526a4949d284c9)))
(br 87
(br 147
(k 6 15 0x12309d8a709f48c4d96228c4786395a2464eca14642ec2d427c489232b47905aa463148704d97a518214a70893144d9628882c4b50912f4988c545c1365882e93127a5145aa462720874e48f4ec569173246c8db)
(br 152
(k 7 16 0x21c5193b3144e8792325749109c91e2146296a88921052ae216a4f94213e17a9c88b9765e44647b09d26c4e4c70b529c07b18e29c55a9627c6455f4e4c502ceaf98a9c89c91226c5094603d82255f2964298a9c89b1425945285aaba2ed112c40731765648f09d94d23c4898a18a2a92548448c48d812ae23cafa8a13b315391390411ccb522e648d9)
(k 9 27 0x4f424d39444ab95109ca22559350a92fe52cb8a4626e0b1296a98873249ca8210e1562b60ea17cab16627c56a7288858a462e2a8abe2462d45e42849f2b427e2b42b53713d2fe5849f8f652d2313e564a6992136588a34841121b4569921929a9211152a45289f962162484a08aba7e0ce8a96a1730892c4aba822b490915122638a093d444e9031456a2221c429510b4a22c09220792b4a895218a508445392c4b28a32ae8b84e845cad2ec2c85694215a3c8891d26d82ee21c63d3712131cb084493a648bd2a2919392b216715f031b1e648893022d2a68910752a4bca4690899a7254c4a95a45c4284b84b97a0f2588a7246224db0a11b6518a085483d9620f6484c914e04e63a461232c4648919212b4ac93929abb8589468c88b82c51727e8a95b29654456d4516527e56d4127a294999d2a78a08565410a707511a494629262ec4b8918c62a425cab484c90872742ad1112a087324a114a0f24e4a88952f42a464a322726d82f4548a516619511058a425f4468548f209fa429c922628484c528454454a3219d24ac28ab9212ce0da2a44e9452f254c52d656541f53d53421c63a7e16518a909553025e4b894548c2baba86389d0fa5d54d28a1260fa4ba7216643aee03aaee2ee4b8b107e2664395712319d2109e922a0ac223e59cab93709b96625c92a82ac854875464c91ec5044e52112a15c48c8d0bb96f2444189311a8896a0db24423ca901b5514644b92305a92645c4394e574a284e4b5444b10b128412e48887314851230539370b09922ec9724c2b8a51429094b0a11e4054a8a9ea221929c91914223e11f3257709706c178bb9760fec79330a924c2eebc9592952107914213c9c85e9332a42948c85d8c5232488a918e908ae3d8548889591e450a2e254166ac8bb36cad04ccc7324508ad19764c31d771332a45382749088d294294870ce2b26385f2d45d9d29d8d9)))
(br 147
(br 72
(k 9 22 0x2f53512615d4fd3b262648851469c8ad05e93b324b512f284325230285232f255ca99394c42725ea5e47c4bcb3a766081263d93123e9c93b5640a69d95209da7260aa21122b45446545dd754ecb10bd28454cae89c91e64848d3b123214b54640bd5544e49e9792ca63cabad2272a8982272649591528b831469048d4b22eaa9751e414aaa9520c71569f9531514ec4f8b497a07b1e42f52f13e2c4bb26e8c856c1dc4d8ad634176c694aac8c1246684a88b595325eb48a5b322254507923298852c7914521c8c8438792a22324ed67554514a88db8831855442f57518e3c8a28ba315591851552a28c8d61512325696228652d315fc2d4bc845cb514a11a4385089b1ed5908731c294bb18213616a5751952c20cba94605290628c15d8b1e41e45d2b5710bea5e21c4bc194c116a21c58aaa3424dd451731692aa41ab262c1691e4588a30e24fcbd09b2d57512f06b54c8b937315394445549e85d8bd306978685231595cca195627a5649ba761822765649e9352ac4f498a46e68214b10e22244785d54c4449d93513ec58499066c8db)
(k 9 21 0x27c6c827cc155436458a724644444299e1065186c9920b3a724f44f89ca626085cd3906d27c3383bb4220cd90690b52f42f531324192549114648f1112d265c5646d8ca16a548b129e0c11b6b48a31629885aa3225e6c86c8c128a649421521528c8444a115214d2a5191c91825893e162304549765280bd1424f9793048c8a51112a46c8b109d8d93048c8b14e4304b518e16a274608d9324872244642c41b498992173214b5083364871464a83048704bd7319756ca596529a43829d391cd110874c42720a52a442a221695fc6d21c4e4c294f27a4c4b527c5d840931324c50c11515e428d192b2314ad0162a28c71564e85e8c72b4308b53245186d10a45445c33d8b36e27a1624f48ba8a2d42f56f14647d390da6084c4324b14e5590a3262a885d8b11921625a8850c94e51905e93b1694bcc116a464684a109ea7645d510c95645895216a2c4294564518b116b52c8ba8a5e42c53b13b5348caaa0c116228c8caaa2eda913b28a9785aa62224106608850ad98228c2d98d5142a4c709f152304b54e42f410a3c9821825a9395c51112313e2b42c42aa91aa24c49c93d2b228a5552f0bb13e36886156a98a99061824c4888ab27622291b2a0ad48c773649b))
(br 152
(br 72
(k 9 23 0x5daa2314a289d089604528b52d211204babe4f88524621c6d8ee6085144f82864fafe62844ae229424660925484304bb0db2d5692841745a9514640ca0d6ab8670f62546294228a2e8285571c410e508d22d445d251356740c121c3582509d4946289092a50aca649390b30c0982648a518a2e22ec514c9284428a28a34940b63cb322caa88b11515645a51915128a495392f41629c8348c68c54e4c907b18a4e55d0b127416cb5052cc94e4711395440973247b2842e22a61b69c9370b352c3992f654a09352d45d89c97a2843242c53949427aae9351765456505388b92e4f463962628a5304031d4b2c44da4a18a296beb6a9c90a1620639772554b2fa544a99674e405b2c495156294da9c530a2d4ce871485194ec224234296cb8bd17656c65d395a54505c4c11cc13eda90e32a13e2f48f10a0be38a721562346b179119575c5171614272b4a8a1665d8db2d41365a96209f27a59c978690d6514464bb2d411eb88ad8f6b48a31822c4a50db02ead244959232b286d8890cb8bd13e4496911a1dc54da94e44f55917662a220ae171192a5a7654cb485c4a98ae5fd230509923689514b0c148c5449f2b2c5829d3b20cd9)
(k 8 18 0xd29426149e945444b518a1620f68c8bd04294288976021c41a9e5e49b95727a444908c55a4793042f4890b518213d27cd487d0ac8bb4444393b2d427d792421235c51918e3c8690a1232444890c10c15c4b10a99766c827cb517616a5e88b94616a2f45582be5aa224f5173041f44bc9ea2e428932a216f3053b08f0f65a45595336422e364bd2a28a895052cb118e5646ca7692a7206c93a2544b8f65744946c9174e42c46c8a71662ed2115315627c598aa2463385e84112155cb505da763c8478e20ca34aa28558cf1654bc0945093d4d44d53b06526a364551f418133c4b93559426e3294513ec289a8aa1d8a58b116529a90a4a14e0f24385eb1a33d6f08704a5a8978a5a4a9c84d5672ae1e45a897a7649448cb145cc13249b))
(br 82
(k 9 22 0x1553525fcc681522b58108f43cc10bb6345aa825c4509612321622f22ec2b4aa88718a9ea22222348a11790418911e4304ad1423151152c4a8548598bb2c41ec4792230a362aa816a29c4290ec29229e8ad4655111216a0504ad2458519e5344392f112274ca8c5152555110b52c5590b515a24a2b4083284bb18e222588b5564790b11a4244314a121e6648905d9791065886d13a22448858a1e2d5190c711f11a1a48f1765483484d95260a4215d27a56426d51053aa2584908da5a85a9622a429c9e89b2aa608ae95121c2d42d52119c3058112133ce909305593b0a3314919528798d0b5284b88bb067942154ad04f8ad24c8faf215513e45c6907908f15526d412a40831e57921e428a13042a487ad2050ad24848f8f25842353b27a62417a29c2c4624b526c328810b30d2488e21042a4590590d21e5690b52843163c95a08726e50982aa8b0b8a059813e1491e9e89b2a55515556425cad10a2aa5db5213e48c9d93d2ca62489017625cbd244438c515113a588a08a10f22b65da421421a44496aac8978bb10a1125a8c515ab48508ad2466a4c10aa91e2aa298bb0872cc44952bf809715b52cbd18a25e5d9222740890d2389225a85689f17656cbb962ac885182c6a220539572d4730a752c4391512e16a5a48890a16a444a91112ec5589b885176554ac95a13623c4eca71562b42425a9374bc4389719e1ec9304388a94e5a8609364dc568970ca2ecb13a545)
(k 9 24 0x31c2f54d2ea1521220912f4a90f223453aee2c5112423a417aaa9b225e242568a111f0931420d254c498c72a49ea9a09d2425d4c095d534610c714d2b4558f23d847c7b2442ac5e912364c903b8de5d8428c71922548796a15936448890a1e3a46d1770bd21c2424783f26e6488506c8ce1225886f07f21c64c439575dc369331ec2324e47b07b504bb98e19225c4391a14f0bcdb831db715a3249c9770de12e17a3e10e879562225dd172cc2445684f4589555451903ca2221cd90ad0ad635210e0a820f63829ea4223421c8f32418e29cc917a2c50f08d1922c43b9d29189c831ca94842a44842a4411a42689309d2845582665152f4e4ba93d0c70b625c49a4226e25ca11212668c95a27202a8952b4a90a94cd2f2ea4f431d191c424226eba95d6dc8f32431d110a919212a8c9762a224a10e9c9192a212f1d5112a4bd10a10a15c5081dc572a4439d26780f258af211f26e3e8c2858a5e2ec67af22e228a8a4f40ed5d048a960690892f4970c929c1846798e0cacaa5e10e9a83f88725e10e5382ac3db5654d672c41e49790a04690eb3a4a1921532d6d09ad29aaa8852fa5cc9a8554d5ace2e629d2f0dfae625e14e588bb6854b1a133d8d0c6aaa5f4c89674cc5e50f45c52c33c4bc7916219243a8a53c1e5250235455e49290f45c510b117359c67ade9c8514ad17632a24a6788d27a4cc2becb96b5945d99243c1dc09a55abe53ca6a7221e4e4b548464452d1738233ca985894550490aa22be1532da2ed9122e14e0a732e3287905908321c598fac695155452d7918e2d5391125bcc2a220a20f629c5546f0ae3e96f1766c85d858a4a60430254cae8aaaa8aa8128648bd25d4502616cb78c71629c95113944429d0f10f0cf4bc852a42140ca21c7d2aabb9350a099e214bbaae14eb38b50772722723e8a92aa5882d5850fa4d48d3a4c1))))))
(br 135
(br 102
(br 139
(k 8 19 0x1bc565252da4ccbd0b32bc49a721572cc6089ca9e9e93b13d2ee30a928d118d48d45064d2514f55462982534304929124ec91a5a0b3494609921a29a8a51750999525989293d054b026754f14521523054b0215250885534344990b31426485e84f9662aa29d4518a16631485027d25514aa9332844f45c4d114f5e52d305290b347414e50c579662da0b11ed3d14f57cac94513d50d4d13d4ec32ea68b31a2bb829c6895e2849693b14357d230a54dc4942a42c56714a3253d17d344bc9322b227a9d8b312328c4f450cab93e2c4a709f0911bc514a193b2ca24a3486d1dc50d392ecc14843145a853d2d304e9)
(br 109
(k 7 16 0xb8843a7e26e3d83d8a30ee16223c27c3d942aca9a0775348503cab24e4549822821775349c8ee18243860aca57c29a50ab22ce5048927ea785980ea448ee2cc46487152a696714119d6d0a29772324e42ed4f53553099859d894fc59d4d21ca085732e54c66ca9aae15e2ae4f9972a61ec774a4166bb826e1dd775348f17755c21d3f09d1422cc548873053b0af1390d615e999a75b42b9972ee4ed23)
(br 145
(k 7 16 0x494a7943057a7a909351974b409914624ca1a9e25a92abe0a16049da525049e8969211a22729d8de2424a49e89325a12959d4f27ca72ee29e2b62aa3154f4a49285089c850a526085e992c3829e5ea525946052d12d5856714f2c469d1d1850991411625792d0af32460a7a4ec614132a19292ee59d6113650a4224216abb85ab0e7490e1292ceb68548e918a3044a57736e65c5392d4f429d1d1294ec57)
(br 157
(k 7 17 0x4984388c8479122321d2a788c9391d24a57321c2243b09b55c935dc10e49890a3e1551dc21d191b460ca52ae2ed3f0464c91572649495f10e4989f93924234462b4e1325282c4932141191975049323c68b0a5384d8a73045985794f126119162498279763a4478af10e0ee2b8304774f4abaee2cc339431ec1620955d4648a51c10871764d9622ea47d7753496a32304464d11d218211e314930ee11924c874843a51d1412cd37)
(k 9 34 0x15e4f453d671294b49290e34e29a37aa60f68e997014c5708f4fc5994d2bc1f98334e63c3188e88e53c3d80bb9362baa609c4a94f08e498c116637aae10e29e29aa98a08ce4fc935ac1ec4a44a4252a79455348e88fa7e484935dc608871dc2ae14f5346724c90818a3a47724d7710eaf8252ab9391dc1821a22b224c578991421bc314a94a458896a6a346748a094d4648eaee4cc770bba525649291d2320f6ad99f29e13aa629a614a505344a48c91f29a0a14a4c11d2bb8ee295532661b828448494894957284c12722ae53ca0933344564e91dc07d0a34b5771262bcb782dab6162219331dca789b22423ec294a4755f135060a5253c9eaee4641775045dd4d1d21d29cabe4649e94f2864cd5923a1edb71662be4ac8704b54f5bc8e92123224cc191f0bb982614a081b0f62248f8b355dc70a686706091919f2ec774a48e92554c999b710e57d6b0afaae5aca98b318210c5d93369c2a61d22a69e919272ad93329e948c10c190e9a9852ee11f15b324671822728c864b065acbba9a30aabace0a095ead85a90e23855d1f14129a9293d08fa5255d530adaa62aeaf89089487729a67c99a4a60ab22a64d48c99309b1dc09b54cafa524655b28212554d4d5b45348711f0d10d12ce4ad454a4304e90e94e4304a68345291dc3e9391d259d3d04f4c14a4a0a6a21c18a3a43054557d21052ab28caee474570c195717707749456c87256908d107710e9c9330c1090ab24e5251a22cd351d2af89caa604cd5f21d4f1770a94cd2b27a33a604ab967166a98235535cc09557c62aee3245984dace11d1f4a42b63ba3210a24c3ba3ac393e192564588a28851216cc23e609361253044b0b366c9f1292bc2ce31b161822148709691954c4c8a9a521462649353c4a426a29a3992957c50c8727c8cb0612115f272136949833048c8b327d6d095b0210e9a9572ca2ce69c4f92124d6b04faa68e94e09f2ec5a8a527e30537)))))
(br 142
(k 9 23 0x5d95a29e06e9b8c734439831caa8935dc4f8a126e5784dc639a2589570579a21a2a79555ac3a487096aa655c9b9921762bc14f1dc9baee444a184a98e56cab0c60c754c5a88d1925dc6f09eaee498b593d21c0bb0ae58aee28cb58c9093222639570a7aae4dc2988898e50cab0c721c7b06898e55cbbabe0bb1751ed771d255d3b14e1572a455853cab0175a729e5797629c2bcc73444853b0b121c4986893b126648b51b53f13d1921292ac689555ac9b07f07918e8884f499142628851592c44e89e8a784127a12a63a424944789b2a415a4f4aa849946494c54a42c42c49f1372421526287314255854a2e688244ad1621524443c98a344e91592d4a50b1054ad29e93913d4a411e1fc54a6e21c638c515629d210c714e222aa92506555d5f037aae69c3397754c4f453c9e94e4f821c9495e594968a30c54ec5080c90cc7f2b4968539972852145cb304fc932229e8e931e6042d44386891111e15e568e94f42bc4453d0fa27e27251847a22439550433441dce93140fa8896f2cc4f4c95dc4f5430c919c30a325431a215a302c38d38a534426597484aa826d1130253c5bd3b15e9e84b5a73a4a70e94940572222c4c5484484549833444b4e90c214153c8527210e25aa78e956c2be6894f554324444908bb95e0da499522b60f649a72192428514853a53d14f14f5952531d23)
(br 87
(br 162
(k 9 19 0x8f2f4588344bd2222c44455b18a48c910892d418a3c92316a484ad0b15342445e8db2cc18a9c89d05698e2842c4d107915a5e8c5444344c926a2223686289c91e5a891a4a4b43d091a4a45c3142f4d10ba21c3c8a113911718f4f49b9a258a22544bc86893911725a9e95d26a6485e824443a226281748918a1e48f8ad2a22a29294132450a520672ccdb214252ad8614892725a44fc53a4a44485042a7e4855d0b5294e90ad25a14a112969d25649a856874a7a26e629394844852504496a8885689d17a27c529a20f62b44294230a6d8e613d117484c910a11a5682e8244ad484244794444a4a687927e6d854c9d9171b63d9a20d2344649391394444d9620ee7488b94e5d86484298a3442945e83c85988f44492aa6252648559a222245d6511a14a4fa7a1412ee48cc54843146896208908f3153d1a21a2589592423389084483ca224a53d2c22c4aa81dc4848f98e5593b0b5a22494b11212944f85889f14a8b9a22cc48448cc92847b1b622225224688a7a2ee1dc48c9b9269083d88929a2cd170b322e6d83d88917a4f95a0c7224888a53a4a9)
(k 9 25 0x2ecad9331a21b60b1605231d2a895d13f0a88c0a4699ace55c2ecdb13f3a423464a7a0a53446dad2152a0a520adaa2b593d2ea5749985dd5d54c2a4db46413d6048932a5543d854c7b141605190896ac554254892f45043d97514d4fd9d0564a989f2be4cd730a75048949422e649669c84e4a6a324dc9196a039aee50c638a748c2823d9252a45d9592720c55ac5da9a24631493043a464f8a08a6a72af862a520c769c48c9f2ee568ab8224b10c92b451a7a2ee5a5370d114d2eebaa728b8db4842843441755328221c60468842a8291a7a09190a6892a0f645d210428aea52504d116a4e4a30c71268c831c89010912548b53a46da5a0850a9089246a089114a534c516a1f45689912d344325514f44b4e91592529c93716227e1a22b43ca7a2944389eaea2b25a85d9420872a4c50aaa724f45a8c5142588ab9d288818a54a5225a6892a27a9a82f4a90a90b12ea9e8952722242a44a8b55654d15926a2d4538950588c95d4934fc1d2448bb91e2842d4a726e4385485497a2d42d5750a72ecc083da5a528ab8872cd1908b96613913a0d2489664fc2cd5517748c10a54939224bd11a2c4db1191d21172b4b306722e47c439920c71ec919a21d247c5b5592d410e648b51d250c9317716612645c539923a421c55911314324d11cc15a1a28f8c22942b8c50a52465a8a70ac264b10639262ac3d9430be2cc6d8d390e45c53c8faee2c291a7214115a15c528ab1626289515f0ae29cbb93747ca905d47b45c1323a43729450c528ae11c3b93f11729cbb4853b))
(br 157
(k 9 20 0x8c8b50a913a588569822d27482f42ccb1142265190f22b4628548bb18a2c4e9182a8860a8a34409e97a5d4538ad5451918a2c4688c15040932a4598a72ba4392916156428a9e91226e568d105dd3d0fa2cc508ad5451905051918a4389d1a2ba86885987b5ec608b5246588438c515a4dc5889b97674a2205a8b318a888a74f45dd2913d30450a5a0c73444a48c9523a43c92a047aba0c26387314e24c3c95a1290f23984c8c2628e911111a14e749412d4574b11820990629124789524c8c8e91621ec608d10932ac599520a12b4608c52522a411c5f1620fe9e82ac9ea2e3789b9d2464464628a115cbb4845449483d89547c4381829694e55c889553a42aa3054110e14163c16a3a54114a2b8504c71ec43a5a1820a94a45bcc121c6882baae37e6394d5dc182514d115a2d47491a45c3044b45aaf207748c8f14a1813051f1172cc2f4514c11663e8e90b31d22ee3e90e88859874982b2a7a15928a9e9751423a4b08aa94a2d4b103b95510e1e4132bb8589526b53d0bb366a0a2225464a6e23e9a83d97726e48c2cd4f063c990a75d4c91620da2ccbb14d2d41f48f8893053d05d9824f42b45a9522256d1410bb234648a51352c44f523344584688a923e2ec2b88f03bb2624c5a8bb1822a447a6e126439421231f4c09d290854d4d1332cc06d24d4d2de1926391f5dc5345d8a68bb1663faae23e5bc5d8ee29a538ab8b29665042d2479595345da6e0871425a8d112a2c429ce91692742d42d5771562b4598c72d2ba89ea5a30218e548bb484a54649b)
(k 8 20 0x25a8b8628711a53444d8b34a4b49521a2ae9465d42e23448b84f8873045d5230d111459a529e961142152345590ac98234491975504284b1050c21d2313431d1f0f65ac9e8c1a2e5483d9420c723e1a4599522c44f11f2b2ae8928ac84693e5093d1565d8282629522ec8b87b1622b49348410ab08ac95a3144dc519a2162344909524a4252918a1923117156629521e424428c4507118a548549662c41c47954c1f44b49b906aca7a33e0c74f49b1b362c26c39b1e2a6c197726e8fa2213756c6285697629c4f5570b554c9f95f2464cc2ed2929e494e9)))))
(br 136
(br 142
(k 8 23 0x6781543a976748650b49764295522a5689906795b2ec2421b64895b2ecad16215a3a93d22a20ca910e27e11e9b9552761229e8ab16229cc7262085159514989612425d9422422c4ae8af15255495931294514989361361d409f9d25d8551f5450ca4542c4af14a31cd100fa6795a29c57952564438592cc9c819eab8871569e89e8b10b12942cca7156345310b32b49583b8ad027d5730e3e8714f429cd124e5d85053d13d344a1887262639b21521229682c8205452445149595274848b1a10225a56ca927ac08a280bca931a9b8244db2a657ca294125e5652d0911614dca990a102ad857d854c56912d2645542a49d8692444fc87544604d1272484c5026d3d122314508a51c4b5)
(br 147
(k 8 23 0x448bb08511a568a50a72c41b458936089162464a921c045294a894b26ea2856849912b492314557495854d3b1222251909b5042a491a5a09b47d152d4e9087162294b687d1124bc1769892b1622d4e936426c2a46c8a289f2743e9392c48a8731766884bd452ea4545291f0979364ad552322846897a09890e26d6522a5145291f12f5545081e49b344c108f9152a252c9687b2da25c548a52627484e8a9464464c71b23445e95e043a8a9b94128647c958295510e9515552524c4428a2833c988b655ca587147ca88b693130a9b95b2864a4959412aa4896529a1224c452a5a12d4c4af1824e4c5)
(k 9 29 0x2329f96a1b22c42d4e9142a28bb9371ec4b85589713e04faee4fd452c43a9a20852b4588ba84e48511228c50c3997654c4fa8a688b5142a685aab628a9191500571764887528227425c8536ca992313e56a8a484518b52cc155272478ad04890a2c5412a61ec3ca765e8c711f31447c5541d2aa8754f48c8a590a02a9d29e8c115645c599372d42251f25e9d9392564d815c6c8b1142314af0af3a42c459a324ac870a296a4fc4849692f2e209f3444d87491218e304408bd1a2584ad30aa28b288f0fa2245989b565371552842c51909ba8a4a4aa98a0909415b4ad2aa5654307496a554468588aa94136452c58aba2ed3b13b1222b92d055c9b8892a62469d96a204558cf3a4574b115231c5e8b30e22aa3e8d15d46944689daaa48ca097725a465810e91554bc9918a06d4dc66cb9a7661ca091918a4b559044a765056d4f4296bb8b322a534ab95b2525a42a51927e45caf92325a504a19372bc9594a08a1942945589f09914a1f4b30913045d9b22d4588448650b88bb4ec609392ca5145a9225744094e14a7483a4ac8588655a41763698210eb085da7a2249117a4e45a98a1b231c968c113a5e4a692313e6889b8aaa762762c2594714bcab84f8be256448529d22761622f86394a454d105398e304558e90c1344528a30c12c42ac489662d44face22e1993618a117314488bb18e29cbc95923226452a5a4544d8b3272274688b51b257821c4681146933262859244588bd28531)))
(br 138
(k 8 22 0x2645ccd12f24a43a8c128217a25a0b2609650b297a304a90672c47d0821541dcb2a8a232b6981052c893051f1671675944991f25a19d53cc14c4305290b117a304d14e43445e8c78b34e4b29250a08be2a4b4a3e1362726896223e23eb685a9260d25ea32568968b99a28e8a79410d64d43c91f0689294bc272a092952d450dd136588a18b126a4bd6114f1a2504a593f1394bc9a855a3e4a9590bb2b219e4bca704d9762956718e2f69b84f90e0bd4bd3909b4ad310d12aa14e988988ee1624392930625636298ab28e9b22d21172c44943455126423e45cd12a42c459c994c5390d11d4555290b3152568548b12628e8d92b257821cbc94a748cd)
(br 139
(br 82
(k 3 5 0x992ba2b45a92d)
(br 150
(k 2 2 0x4d929)
(br 144
(k 7 17 0x2762a4588a33043d89d98a29c2ec58889152182678a716629e5dca3284cd0bb87b3349306e86293234464a762b25a44489f132324a12be197224cd15f6043359d15f1ba1f46689f19261c9daae9881eccf2622cc6e8bca762ca4ed692be8e8a295f262494919432ce52c9b94f27617614b5dd451ba5843752528648d8f05d9b627c19a375250b319a375451a24d4628f61747489915c36c559771924744f8e96a453ca2aea5789b)
(k 9 28 0x17719a4dcaf8992da8e8b52c25d4b489b93156460834831551181335312ea276548995941823343351d15248cba92753c99957159152624b4a864bca994b1310f2265511314ad5d0cd09d937264474792b20f266a62544bc8a915aaa860860af24c4225890c1634488990cd2f6ac8578a923a304b09590cd1654ad4b0ac99a274548910f666c8ea76c08334a8af2254ac8a92c43048e8579625644d8915a5250625252f25741e559334cc898aa25d42a56924e26c5aa9a1370cf2b442a3a1c4518c12a262432e585772d612ea79552664c4ac95117ab4889199262276b498913b15eac898aae5445ea4aa28594cd04ca629d81626e8a2a4654caa94b19a9d99912a28cb9a4a2e61624989b2141461942249d3346e8c513e2b44d84a8c510a5892716a2a4a297a2760f66694506953c588598a91325385944953b2665987929e568dd18a2d4af23a9c8428428bd05991a11a6695e548c10c0912ac93108d0bb17a5795926230569066952a89790a91824c87905999a0a29666690a15e538a295a3746287905799a548b5182475394f42b2448334af2a4b08a8ad227a608bb94d2a2a28928cd4ec1466695928a1cc3353b125164334910d61322b45195505554d2d23b8ad1eca184aa46374a989f2bc4ec3d98a1f53913649c2a23344c9395dd1d09ca4a989a20b1494495392969a84983d8933342f4a91451ba1666693118a5786e8cd304374334c50c119aaa9690c14949a88eaea296245452a226d5706089899ac09330ad5d4979350bd5149595d2a2508ab84f97a1cc4d89113919a514988c52bc5095134529192091314e9))))
(br 140
(k 9 29 0x504b50cf0b52b455847c3e98e1ec995c42b49797a10a2644b9666342a4d10ad0b52f4b105aace1672d49295219e24ca689913a2b45a86906b26c5d4ab31c4b447ca92cc2f4548b325c26a25c9297a1dcb109134539058a9a26a27e5853929e2ca58ada4a42a4a79215044e55316104ba9a2b54f6540b889754cbfa7a2b49907b24cb28ab29e26a5883a94f504b692924417a9c94f29a654691751394d4a785694f0cc53c692d65942ad41252325810a997a11e5a8b30992962b65693f1466394f12e4dc53a460b12ec9f2bc0429b6b29772a6578b12aa4bc748950b284892a2c2aa87b2bc7492f162a88614af2aac69350544a91624898d5d42bc790638792a4688b10b118e578b28c765c31c7714e2aabba722ca15ab4863a724d82a4568a5932638489624e831cdd1665dc214081152264af23c38889136b28950f65e8b2a5e274508e91929684887709331c54caf04c98e348478af19c2b47309326cbb93714e5a9214ec2cc2c42f42da4c9a92825a99d0a3594c08894e4162b387b09516d2d4a09254e42f448b0e2824bcc72a43a9ba2846490e28248559059850a823445497a27c4945cc652c41252f4a10cf25428c9114e27c2f4449662aa23e4dd412a627ca90951425d91e1261425e85995228ca78e212e2dab98b9aee266c784aa6e1734945e85e92a2ceaaa9e0919664fd672eec08508d14b47b13b0a32f41424cd3b2bc4ecbb1251a22445ea9e1422662ed4f5d41e415d752c48533425e4c8b105896a48a621521411225c4a7a4a4ec9794d06396919e325752545d4ad94d6d4374650ea02698e5492f13a2c44c8c931ab29954e4aa8504589ba6f45089b0a0951744ba8baa7a4b4aa96d24436995262564b519a93854cb285993b1a23d82cc344c716ab8a821a4978b1244a5)
(br 142
(br 155
(k 7 17 0xee484478b312a2ac4e8a1062a421652ed451660ce5495a3442b418cb32bc28427cc5166588508af0cf12e628488972a408f2b4912cc730e91a296855c74a8a157595690b32c46883149095a3444c4e9162a78688c55541e425d215647d0a92ca276559210b34b42a4791422745795921c23c23cb31421e40f22cc4e8f65d88503d875142548852b2344af1712c4cd)
(br 99
(k 8 24 0xad282554af0ab12648c0a92b54f4bc3749188f24a50cad9413226888730610a2b4478611322042f8aa81bd79166a89221564d8870ad37411456d41344344b48a099e48d2515b12f48d394f427ac28494cf2be3e8d1564d91392540fa0fa979591a22c42a2aca4a6c84391e25cae93925a2d5310d90d91a2294c097b0ad2449ca7a5d44a9594a41ba1b25e4ad1222c4b29310a52654f2c24ac2b54316a254628af91e908594aa8fa162929922c2518e9)
(br 147
(k 6 14 0x1ba1512c4ac84ec0ba5699e9e8285551a23752f0ad132588aa83c9223745552f16226c712ec2d487364504c519a2b2648e9)
(br 171
(k 8 20 0x2a4678489762664e84898a2661229f83e84898a678af0bb95e598564cf10a18a5489fa5266ae60732ee53d7361c28a629ba27e24aa89692c433ce916a2ba9885946e94217c3145d95d1d4a893b056a8a3146e93b132d286eb0e252668a28dd2b64aca1afa9086144a57518a15e2a2614915a4db0a92c4584668af5741524a5252c256d4506ea5250c5295b0f268867ab231a988b51d248541033ca93346e866a525a42ba4949118527e4c4cd3143345493a2d41ecb115a4bc4c8e95543455f19214f4bc1529e8d11740da388a507b1147902ea7a598988dd48429c19c5d0f256890850aaa648559591dc2946e96a14a09f494b32ee344ad8dd0a510a495312c4d90a91762cc33c348e9244152629422bc6e89d07b3345144ec99945314a189b0c51ba3354f2b6948ab14a2d4ac8d11922652d)
(br 83
(k 8 21 0xa99732b25a467a7a4b4aa93514a2469295b0991532b69e8cd1469892b27219e554568d916256c5ed230cf1e44c9291a23249c93114aa186c8c51a2324264a50d90a2c28364ae92148d6912356c364668514c45a4649231b4214124cd156364338c933c5542153d2cd4f17327a5545dc56a9e25a4edb713b28ad38a2b0e2769192b25c18a334850ab24636c870db1bc2c46db4e0c5276364c3931214cf16929e162c39461322464ecc50a31943b86da623449eaee2d248c2766d9a25cc9e91e12e33c5a8c915e1cc5295a9f8a79652a64d49f9452b24ac2d459aaa13f54461d314f44aca11a29795f)
(k 9 26 0x5885a9361766886882d4b14c4dd0b533c4844c8a12722d42b4911762a4c50bb334286628628a353c4d95b14f5849889d13210a314a113b3a453cb1131294264b50969526683d8853244fd2b27a4381953f1431dc5a4ac9530874fd3109890e1b843abe2be958b9a7a4bd9f06e8ee584b98ad0d150c36c4fd7312648cb58bb2b64eca9a7a0989b63ba9e0c19ba3babe5781f4d90d92441ba18a67ae64e46498104c4dd28629e554a12d42d4c90b52acd919a43b0e1660af374a90c52b49889896218a0af36ca919a2c43c8548b118a33495aee5644b5312441ba252629522c44fc65d292f6bc894a622f6acb6e06ea5a2529da9e252aa95b256276989412b2d3829ebb8af09daee569b64bc58894a62564a10af2649c89e9452ba0bb98aa7a76564b593325e57c565611594c4ad847a562652102b49310a628cd0792ec21466a5216233490959282c08992724c5870bb3a42e6498cd13b1771ecaf0af69c3358725a284d11924b8554970875ccce8d10876043b86e9b23243745a8cd14f2621943b93b1565085489720413f33ca921c4c5590973a4489391324a42ec4b4c53442d4908bb364564c95dc53c4382ec6e8cd166a792e12e3f8a795ec780dd25ca9132152748d116a4e54f1b22cc648cd0518b315e43a7ebf862cb989e90e4ad3f0ee1b63f9ab2b62b8948439b2b7853c5192b12e438c54bc4714f2760b2b0e628c916a2bc5990e1dc67))))))
(br 144
(k 9 29 0x13b0bb12e9886da86af86da4a11c2b93d04bac2494ac95b2869f85a8db276314648b347c438670b113b57cad93d23e4c4a705d96536c928ab19227cac95b23e4c55718e59caf0b294536c5896d2b23249c89f2621ec9a9414dc9582ecaf06d95e264568ee4dc2ee57a7661cb38c714e19c5193110e4bc388c153c14f1625097702bc65495593725f496892b521d46e4c5534cc8234b9ab22c8b28d216216623c8d5e431453862a9a9c8988c52729185b4a928a2ae30e629826552933433417629c5589916231c648b30ea3282acc11622285515a1ed3b1651772ca2c43da76224958c92b24e45698a2d4ba81392ed454ec6e8b118e3245a8c52bc14e5148f8c4aae6699530a5d49da524944a93525e504910538bb2465346e88306ea9a5dcaea722442b4c91d29d82acd907b324324b330a2849a89f14613e324c10671925a8910b513e5da6214d26e55c5a9352be4bcac92d4c55b05956726e61cbbae24d44a891afe1d44889f2723253d0478670b115c324c70ee2965393711a9d89f19e928a5a3e4ac5789719a4d811e1764684b32a1ec419b22a44893d13e2be48c6e96124ab88711823a4518af9232ae21ca08e95fd4500de598cf3640c22249b833afe5c4430891e4a583c9562c44c98e1cc628639825695d15214e55c9b97621c8f8914ec4955915e25648c304e91062453112e334a5)
(br 146
(br 102
(k 8 18 0xcf0565812c4c6a9a2b259912544609990a8ab234823d3f145534c48bd0b160428ad49672ae6656d2a4152a68f218214e4acb0952594af93103ca82ac9535e42ecbc8b30acaaa5041dd7923c59d330c11669698d10a9d859d3b2669c89985e8a31425487927229abd850a622729da4629e13a24c6283d9521425d84ecbb166a98aa97aab88704392617ca30bd0a12aaab9820c51265481ed812f4504af65c2842aac48bb12655cb994b0de3d84393e19c4ec308ae4f453d5359c314438791122a4598af29d29)
(k 9 29 0x1229c899142152a08549621524e4589a22723443641264a85991f0ee588974e53b0c154412a54d3b29e1ac51a523a49b0a30d91d29db2a2822726c983252544a58a309c9824b8db1d24dc69052d412723a53b0b325c6d8e62724a42726084f4b39b229c749364dd3b1392448702bace0b396252c48c9527a5c53b26c59d511d23e81295045e96518e1eca99552ea9d952264a894f0b34b4628b114f0504852c436ca92466b4a998951453c4f8b12a64a5510bb4b4d102cc6e8bd18ab38c732e50453cd16042cc6e8c517a2c4a9923514ca87d4e44e4911d23246c95e0a11a25953b29a5449a9530855044e4a69360bd36c4eca913a1e45195112a948910bd304182504b8a763144890e3a56d0db0bd07b3245d8439822c42c4af4ec2cc9729a33d590d102eac698325448a762c416229d3b2ec9e92b09daaa53d591235442d29d9d22a64ec6384ed7b59c5389f4a43a4a094521cd90d92bca50dd2a258496817a6e8a712a58b2e26c9482f4b114636c36935296564c11d232427c5895909f14c1064a89909517a2846d53c27c2545366454c918cf3323b83695316232863a6a2b216748d4b05d8da588369991e4748368c717a2ec9526cd904f89a99213e5e8a993b4e4d915351430474b323145892d2e244808552c52c9b3242d2bfab26c8c6854cc9544609711765a49d0c951431ce925ac284a8a9ab22c426caca723a4648a313e2bcd102a6ac8d1554d909f2c431d4b2e228c7494a9889c836c519354e4b889f2826084e5551b66894d2b23a46485343a53526c9f8554b3956b582ed592723a53b13529a5ac58a6219254c7315929a1d22ed3b10e29a4f8b59673064f4569565285648715914a62d6b30613c2e9530d6678528c917a4dcb288713e1535a49b9562a6aa89582c5a154c9f93d504564255391d24fcaaa7627612a4f54133c9136527))
(br 148
(br 82
(k 5 15 0x9918e25e608d114b274284b35544ec9793d2b41cc60a566c860976095554a90539822749d9453a44494f)
(br 98
(k 7 22 0xc38cb8a757c9f87704294e3054f23e256286515a1145504a98b09660e6d7839a7e1829daae6681462a497166668572761fc53ace296bb8c709699a29c55981112214488c113e14e2aa609424f427d2b0934e429d3b1d22f4870a11222ba47c5744faae2969598526a204c11264ec748d110a2f4a8a6249c648af)
(k 9 25 0x26249c9e9b224e6043495105a4c44a857ca594d26c3a9432566cb0a1273641d26c852ca889d36531136c292d29e5749109f2b228c5499a1821b24386cab20e91ba4ec871a229c648bb16698836cd11421141ec9506507912a14b6341b4952a2389b2182ae8d14c45694f244161374244d11423255d25a5445489390e2dad4959143364750284bd09d25c4185e946328518ea13a6889515750415c9f13b2a45389e89ea825999a2761b2ca9511421a4b681ccbd8bd92359c2542f2a20832554d04c8aa4f9b21562f4598bb2d24e95d4c43a92b19a53c9b5544b44e8a70f2254548dd11a2b42f4910cd272ca83749895115aaa85519a4c84a86528463c6e90a29e4c4688a92a2c28e9192364af05c4a927a20c4098d2aa344dd0ad364648e905906a13459860a7a2f42345e9a26145685e97110e6a4c68a11826e8aba5624e748c92141a21669e9ba3a46692b23e4d8214c10c1344364bd1923353106d9763346388d17a19a688d9192578a982d94d10e1764e8a709f28c5799a234305773121825e8b325e24e4c4d91d232465059cc12ae65c9e99a504334b31ba31c5e84bc60a7236cad041aee305710c709f2bc5e9a20608ad36c48855cdb3449392f53c3353d1365c4ad97618249c5789b1522455505399a55d2b0b32626c8c91d222836cd10d12849e8ad10e26c748eaa282b5432b22549e92b19205dc65245592ce4f45552b14622531050922748153564d94c45c53d2723a4959363444f4af19a9a83456714129a2c255423e42a8215e1425993eb6853ab26683354512261c4b9670be31d5324e234979771364ed75)))
(br 82
(k 1 0 0x0)
(br 147
(k 5 18 0x36c9c982364a295929a4bc9e94115a2a468935162324748cd)
(br 154
(k 3 5 0xd92823a4ac8cd)
(br 77
(k 2 2 0x518d9)
(br 87
(k 9 31 0xb4a765352d19a262264d10f214f344669520d14b54514d564568a8815c5689905995a469521ed3b3121a2254b11552d2a6868a625e43c8a2ab29e95305e8a290a569592aa1e429e2a4ad27a5d8a695904992e2f4ad1451522f4aa8872cd3b0854b429aa28ac92a1124299a0a7334b103e92d15a5554505e9b61e49119a62411e6d8850852c45695225a3353d0ad2c2ac9a219a98a8207b0cd28a1e5375349193b146102538dd18a2d429cb114d29e13f2ec5e8b319abb8dd262428a28ce048966a28a72765689882c57734466932099a9a9b92325a5484a88f1452624ecb314e314871372f60a6aeea29332464ec492ba4fc968b494e17a2c4538bc937344598c5244971450951a253c47d45166bb8b2a623145a84a9622f653bae28a0bd29e514db262655772a6e3824ca31ba2b45489112e2cc3344b8aa94e4c4d118d12a43891a6e3145ab6e14f14d4fc2642143d15a9d8b990e29a1253714f63cdb69ccb811eaa94d0c99a2a29310bd2cc1462f43c8a912a16d4d266669b619a5844a8538b14c44b4d116a5d4628ad48ca9ace31d391313a4648d9)
(br 158
(k 6 18 0x29e2eccd15212353cb110e29e608a6ab208f2a496a7612d0b32f5390cca764c8dd112112c2817a66a725644c8c72545a88518a1e468a62324748d902c55933545)
(br 67
(k 7 29 0x2ce2760992442aa142469713361ec9114e5dc25a761222c879106609610b0982565390c127c4492b4c4a68a90a91462844e4c50a129c3054504eca931453d234b4224234968854ec988a12cccd25e05dc8f3142cd3b0771ec23cbd0b3214cd156305411b22c46489d8c9162334e9)
(k 9 25 0x9899a12e0f65192f12a0a3304cf8db25e2f8cd14e4dcaca5a5b455ca089192d061465334958d112d2453104b95910a669315044b09f2661462624892d23e4b8771314dc6395717d8b05643ca822a4cd25e5345889d16a304b48c91b23a4a8866851ab22b2a195b16d4ac9b8c74e41469582591265cb08d14c42a625aa59432b659c9f937162918a99d25d448d6d095564978cd018a67ab2224cd18e17a598ab16a2a4588ad18236464866a62a0922bb8314cd2a22c45cc790cd4c44c96905ea82ac8ad066a5a608344b487948c262ac8d1504334a9162488c91d236414d31496828c952f4cd09625a2f8690cd4c46ca720d94e468a5ea782ee19ea094f4e4cc89c89c90a262608891e418a47875182548ba88fa72ac99a15436c669391390cd2a4568c11b2325412b248c97922a28478d105644891e314564931592ec5e99a5a43d8ad182a08b11923a46c80eeb782c4a72442cc971675149984b8b13043399a12ecba7212d19a328e91920c1244748dd09119a508ab16619c53a9e12a4b489029c9912a18a3c8b10e9194910c133444939192365972c23453103145aab24bc3c8b1152544648e912d4e4a0922514ab8be0d94bcc74ec2463444dc4f8b61b45a9524bc3349108907b25a19c5e8b31762d43b8852a4568c15044c96909f564648e91b20a9166a289716a1fcb489695928a4ec97922324748d94e417a668bb1661824f8ab0a79b613e2cc6492e2d436c4984e97a3b8850973a42392f2442446d84f99a3a4428d115c4b46c8ce61d3114e3982f22f4cd2562ecb88912a4978892b206898a31c5d8751562c45e8852a41a5590851e4568c150419a3452d4ecb48e902754f1821e4509224ac5882c99a1893344e8b3224c28d14c4648d91314e47d))))))))))))))))))
(br 116
(br 134
(br 142
(br 103
(k 9 21 0x8794118657dc712524218624a30cacb8ec389f4fcab84bb5e2ae2f89c82b50f162428bb9261355f45049994543caf12f2c2ab8a110f4f48894e30e2a49797718e4784cca10a090a2664f4a49392842e49323c48ca0a76282bb8af09289266c588608fa14cd3ae6276282bb8af17c14230ca298e338524872ca1bc2849f93619c6b17b13e4cd570b098f4ccac9732921369d858a8a5049c89c8cd4f477145165574b79410b2ad29993d04e8a5282b4945169674c10b49825154915d4ec4ecbe9414e4a753c11171d3f2b60a627e3e89fa82bb826c684c30ee5dc63a7e4f4a9b2e1365645654f2a6ab853ca122224c1f5571ac30d2f4ac24a4393b2be10e10ea095d186bf98b0ce29c058aaeae8a72a45cd3928a3342a5410b293d162438a713f1525289f304514db53c4949d8a994e27aa099726662d0f04d8734fc6192e0fa9597e142172668334bb25618e4cc549212224ec53d4127a5c91e14628a478c11423e84e4b92566184cc484c323c4cc618be1af5142f8a113a174608fa5685489d8588c34f49f0932722749e98e10a2b24f8932b421cdb29c276334690ad152152638c124c1f4908a91862c5116541454fc7d18627629c4387d07910a2a43e8a30f6c58909861422c43eae64f84f91127aca84447d1869583056f12b30c538da29e17c61a6614e6d97e07d07d2143c8c35149c9210b2aba61c9a94116528a998c330462c5dc31c4cd5762cb990e24a9d8888e629e4ecc32a42ba998c105749d28426ab49493045147527613a92aca0754cd21272171274908c111a9e9721114cc444611574f4cd1dd37)
(k 9 19 0x25c17e9b98202e53756c8f2ae21e13e439361dcbb10f18231c8b8b129c4dc5384dd4514e5f96f13f55c514b499713f31d4f05f94e5245147d28230c2953f26a608538c70c130c688694bf2b69ca5e0d12745684b94e27e6086894a90855ca08a113f2ecd133430ca095716929caf1811451f43785292329c1f5730a72765049fa6e157554284a534453c9faf28785285684d84f94a0de28426c6121410a294bf0ee26d8127414a9b89d29c30a5049d6346693530427c528af4fc524b12ea26e0bb9269bae65242bca74e5174f414256caf94f4dc29c8883f9262c5650a790eab93b0c705dad214a4dcc11623356531e14e9da1e18e246a7a5e0a756caf0ad92329cab93f12e4d89e9652ba8b84447f0cd15f305172b653c17221c378af2753f0b492e5284b93623d2b1372ca09724caf824d172be54ca515e30d690a9ad2d7863a5e03057f604ae93945d8505394aa78498a531e5bca9852afe8782ba8887f1a2304908a1294504a29629f8a295f2d22c45fc9d8ee13c21cc713643c9789da9e36d232fd33))
(br 157
(br 143
(k 9 22 0x192c295d29e24a5a9bd294d799305a94a2e66788f12230c4d8af09f6143716711c57c8c8294589412be4f9670ce9baee0c32ce2c53715c504484222a284da66145444c309b2c4186a092a595772b26793509ca6ab38ee0b515f2fc5d9624d46489a8bb962325730b90af5dc4d8cd186464770c90b5294270528224b12d43b8ad1820ce6681397eb38cf0dc4d46488e05896ab38ae8a8574812da4d4c389a987232528648ae89d2fa2bc9085fd512ce428368e62ec9c8b689b43c324b293d2de53c4856762ca50c95058515f4dc135304304c92943248897d26e4d4a08b12d416a528af22457c8d6842b44a8b51720e62be428bb27228a4e4b117b66c3256518b272be853d5f61c2ceafa6e5284aa82bb86d8b90c926c4f9531862ca5b4acb022421dc14cdb03785361d7b1111920eec3a6628d5f03c8585776049b3768c84d97b43c5dd3733c13a1cc4881e4733041364f90a4e4a515d2b24d4a08b10a55dc648631b65a8529124182d4af1621925c8c30ad0c96ec5f8b52942ce649460774e5330588c32eaac8604a5284608acae20952956517d4e4a8a320a5304325712fa54535454a70a92822045cd112b24d53f)
(k 9 19 0x13f31c528b10ee10e2942949b04a93617c6d85094131c299922f631c7716d09f61cb116d0faab99e13d26cc38c743c17b2949e89f0c15450f32613e9197722a11a2e46182b252836a823249b04b076c5af628c1ccbb8c3a66a985893e25a6d99e12622a33c8d2822441182c43b30cc729c165294668c317629d7702e96213e5293530418414e28a21c878a63b98f07731cb985391e5c83d8639352223b8db11127c24a14c7717c12ca71463e807660921152334928bb2e64f94a09f61c3f8c598e5bcc333d3704540d46eca510627a28a8a8da29e4cc89136539732bc9b8c14bc9193f59c097a664f46daca1825388a89f96219c57585246ac91126ab38b28b2843ab223515326614a08505334fd8701fd590a72d44693f26a8a95169c266b39510fe27c770505334fca7aae27e28260987099a9e5297343c0c12352f2462669f98e2a60b2af6b996f0ce1dcc595f04396210eac8a3282a785957343d8702a4a527ea78c5a823348893555ccf0484162c9982538bb31e5292516a6f4a080dc4f85333c7d09f21c14e9a92f2ca48836ccf28231cb909e93e18e14cb90b16ec5485299e2ec14c6799a918c34dcbf))
(br 162
(br 82
(k 9 21 0x27a4fa462b226ed99a50af624998b3a6a17e4cc6489559453c5956706b4ac6085fae68aa5e1371375644b9352fd3f1231920d225eb292b24c2d86096254c59448d691692a43688121455c30d375645a449842a6e9a89795e6784bc87064aa6594a713d2a65455913324c29c5f95748c524574834dd0f13304cca918627d3f13733c4dcd12fc4d89fab60ad33ca893312e2423194b29c59caf4440650f2b286757cab853c2e56730e2f6b2957346539922ba53d7305a56729c61957564324c789f2b29b89b8ab97e2b25396a0af09e8da538d1324c78ad9492ee2eeb988cace43d5915715929c5a49f594071564af857992538a49592d246567167192b28bc866992ab8cea985382ca544448812e22f26894e22ad208a8c97306894ec3868aae63c5a4970b298234a64d511a216a66a6e0d10dc2d4688ce2d8368d1325351531a209d0d116a2c459d5f13ad28afaba2d25d94e1a25f8cf4cc908615674f4614adaae0c34cd8706892eb9862cd10648b5186b387304f27c18cbb29c2145d8fe18125c548cd23c5f820c9f29225c27cd12be4cd8f05894e2ee6199e9b811261a6e4cc6886197e2bd3f4451f)
(k 9 21 0x8f25e1dca485489d162524cf07d4444fc152204cf4dc9793521455ca4a1e14f0fa2a45892533d1f13f1332c43797e22236ca71371b61b65f8930608974dc648fa2221414445887919225c7d13629e3799e0888fa53c648b133d1f04089319231d4143c3243248103a902a0836c6399e25d110852c456449a1e5395a22a1a4889350db47c444bf2d456456c4b8a712533d4108f951564b531e19e6d82e92116a6b408a2d46d266a088aaca1594548f8b20da2c4631b66484396724a324167564ab9625a8588cf29c07d16a58ab2c78488dea9832405f0c62e88f89264864a1e2ec6d94e2fc9d10a2e41f4b120436c0c92246d87b27ea0822ab259c8112e11520420559174b28a098e5686494110a2e4548b54d4024cad15232521504b39192d24d45745890a12e29c5896709d3253313f2d51f11f16a5f8c7444af045535304b28af15231c27e33d112be2220cf4451f2661525d89f97e30e1fc6094e9b94f25e13d47c9787512f07509b9522457947d3522a4088898e5682b4464af038a3e4ac9b99e122254c75645049f9375ac33d111152fcb114926e11925c1fa3e444454af32431c9b85897e13e8f8bb2d4c30d10730bb4fc61a3e4bc9193322a2666783c86793727e21406d1f49f09525c6781f53708a9aa3e09aa3eab8de27e33c9a88fab62bcc3504504679374cc1e51527a4089f92301145593a1b54104e88a6789513522432902454692e20a233d65091a6e1721522662ec568fa15a61a6e26ccf15e59c26e99825c7d24ca989f04f8d22045c8a90b299e4e8ab07d24d410ad1226184b9a22d51f44426c1b419cb389d25a4551f2bc26c9511508133c4d92e1362ae3384996721d0f11125620caf888a3e4d537324cd))
(br 167
(k 9 23 0x59c5a4a713d22a27ab49572329781425f857ca747cbca5e59414e57887464a59572921551b416a5397159cab8d129254d3d2a249421d2b27eac84f559272878b293d4dc5644f8a495709f594bf06d29d2304d93e22a13eb294e12655c9d15e8b84e95512319e27a55d5508756c8f99a17223e6691714e30caa92a0cf2a46d829d1f2d40a11022bca933c33cc116a15e25440a722ac4951f13936cb9037952304969390cf5f44d8db21c15225a408c11375accf30c8d50429c5f82ce2d4674544388f97e1dcab9410b888929c9598e18e8795e4dc4541dc9d1762720854b4a704694e8a89d0a08ee31d2b2bc5dc538b926c1dc234a72a4cf0cf23e282ac8565415953f06392608d2fc24cb52bc5c4810a75ac9f94145c6089f8b924429c29d1516712f29c1b48b8a914e5f95e152b294a23e18224452515133594b588fab253853ace4fc0eeac90e4dc29c8a97e0fe454c715107f14e8a95945c234b58c112a15a4e49f951152ac8ac96a2aa40a826182ca998c72fc8789b99e2a253a465881822683051f24a4e4488d228405e50a2e117454489412340fe8f94a5393f1150bb21cab91709d0aa1594542349d204454a50274a522e1f4968da9e89128221e12c9796a1411553929c928db08a8378c3096539494bc2344948945c1128b8be33c9f98e5782951716a594589334dc31d2b0d61a21592921c4ad88f19e21d151221f44a90f0ea4093606393a2353907b23e5a91714a48c23c4a823d5931cca881454b90578579764392b2ae4dc8a89b92b1362bccf097ace8f917334c9)
(k 9 22 0x2aaa093712518726ea08a0ae667833c968af5055b0cf544504504bf0ee55c5043ba6e5d91513728255c12aa095f5f51f12f23e1674cc5e51f2fc27ea08d13325d537149454455174d42fc282998519334dcae89b98667867a5a28257852a2e88826e29d1f19e52863a5a0a728440a2a27247d4104d92a08533d5b1224f44b49ca3e54421c8fa2a12a8b96226e8882564aa2a2ec2a653a3e6489689b94e2ec31cb11510c726e9689b91f444cf11745452829463917544408b115b4b49108a94e22a639925684fd5108712b45d150bf4dc1fc47a3e2ecb503a9552b423e4f49298532aae911274ba82464943a92b274ad8ab30aa084dd4129645c9f895aca614a127a5a49aaa22aa5285a4aa88b9929794b2a2524919250b3a5e538a9a3e12a1428ba6a8a82c5512440a5214810a504e99e2fca123e254538912c431d350a112b254529921252742e8c926a29caf4e423c5441a4a70a72843194a1b6888888c331c578348af14e454c92d4b908f15e25c2fc2eca522232448d354f42825daa20bf1354dc61ca32ee26eaba821371374458d0a526e97827e2948f4dca330c2fc64a1e17e378a9a4a678b389797e8a88a89f1151024d48897e27ab793745c17f55d8509eae61a2af93729428c57c0d130d5b4dc9f17e2724fc5d53761cab8af4d410f2554124a2d46185a85aa82579922824fc9b8d118627e4f41453717d5d48514a13d24cb54451f33559)))))
(br 136
(br 102
(br 104
(k 8 21 0x4ca8a2d43d9762ac15b4dcbb15b02d9262ea4ea622d40be4dcad9769f8568a12951f11f4a456d2b1064f8b3819d1f041ab624ca484705f23c9e87b2469b93e51c4c5270a50bea6e235314d413e0c5a6e2f93d4c438a3e1ec7709f4749592d3144a51714526a4a409312e265752745a9234f425d1f0ad87b30e4f8991261dc99856c9f27e1dc4d8e132e24d3d09193e8794723e0be1ec4da6225cbb1a514247c9a94509a1d4328b5252528262b387b0ee4fc1312145f246ab8ad90245c8f93e2a417c9d09187b1230f6b68c2146c091d16a4682f8771362743d91713748c9309192d6644dd3107b56cc093226e234a5314bf)
(br 84
(k 8 18 0x10f23e2d443ca889f13123e4ea8a22e2fd2d0bf0bf47c7501d45a97e9f88f09d15623d2b15e30e4cd1f12616a93a2a28e22e4b93123e4dc4789f917274879271ac04ca82a28a0a6a2d4478a52668f88706d14a8791711f24613f5143d84d25a12c9d8a491748c9909922e8a81ed3f13f454c3067294bf314292ab8ab843c4b973186186adb0e2b60ee4e97355d3f2fcbb85fa8e49c314a081dd650c511e13a5f8d185acbf2ee18656aca49cb9861ab6c3a7ea283a8c323a29499a4209fa820ee61aca544508b90b9a8a544ad86b0992445198a28247a6a04ca6a2ca3b9335ad2d4dc30ea09512762ca07109a4c85c8ea0eab284c93531541292a28c39574cc4d42042b65f93e9b9864551f08eaba23a998c328215d4755b0c314156d2d4accf)
(k 9 27 0x4dc43c2949aa3e45c33cad85522e1949888514a274af0cf0cf4d53722a3148109ba6209d14c49a7a18a9684b5331462d4a4a2a0932460455143a99e2944e9029097e067a3e11e8790231827413a988b89265f85caee15e49c4992e15e3183a94a8b84ba6e23c9f91f19e95847c9b849a1e45c30833cbb22e3a88fa524ac4ad1518a408da061a6225c504284870ad08f1f4c30a0ad615a61a620fa23c5f17327a5447733c5a88324e9b92922a2bc504628bb0a32644882653713749c9d99e63c4dc971275e430e55ccf176618a51852d452461cb9a4e29256cb6af225d1547c1769b8618470ae26e4389714114218aac8ee679670be20c10e15b31421d0f55c94a620a618609aa3a67b1e5045aab62d6308438ea1dc4e83b9769b9150aeab62f267a7a0cf09b9b310cbb22a4ec4190e1069e867936b988eade1c7186ad93b2bab397e2bc5149aa4e2a230c55cbf9672ee26e2ec62a82a289389b137314b50b9b1eae893af22ba9e8ae8628be2949d0b54551f4fc27a5f89b0afa8a28a2950f23aad8af061822a8a9b83b83a821d372762697e4c8ab936294cf2ce20c33c4dd652742fd290bb14114155c9b8229866785d8752ee4b86516a1a5514a547c47c4dc5297628a294cf5252113f0565774fc16c5f1364c44b8b993755ccf1262824dcaea4e19e578b51734a42d4ad98745415f2a68a96a4c46196530255cbb9592ba4f51f4ac2748a8c545c9f)))
(br 98
(br 95
(k 9 23 0xa90d10cf0cf1f4a927a19e96a8a2d48b815a1f43d85693d0e24a45710e4d48509b8fa21ca951446a7e294c313f2740a94dc528870c3464a4a8a4ac6d8c722e2344e88b92b2321dc5a96d26a31d3d2445b4a495511a13f5153d25645c5a92d26c2c425a464959526195e11f30c8ba2a1372a42f68f8cf09b95730c5a89b27d3513711f30a9a92359c45553056a929f8db13d31d3b07122a594408af0c322a294ad0618c75f4910d11b64ac8b8452ca4e89b89111526e2b4b291726abe861b4a28aaa81f56b1a245dbd0ad604528be8ba28aba89d2a40910d130d3714943c99a8a152a08688db6045048baeab6813730ca91b6296638d109d1754522ab4861987234504879374b425a0fe8b90213a689354f5310b4a8a48ca09312564cc3e8d10ad8fa9a82b65bc9f2a631c9ea9287848b1a256c089d0ad9865045045a4c31696044dd6f2662824cd312a421d2b1a236c2646893a2764ac5798e9f831c958d14dccb8a72be36c9195313555d2d0874551d)
(k 9 22 0x45446a9212721caaa6a55c454c71352949191927a12331c52a8e17f4c44b4c70b918e2fe4f85ca7e8a85c99e4d4504454c747412616b1725a94918657a2a15e3b86b0c723cbb8224af5a413e8b94a13e9f91d14117267a4e9589f93113ead89889885053f1a21a253a8aad93b25a8785953f18e4cc1494748f172119244c7098a1e538b5514618514c749c9589391d26256c4fa6a18e4753d0c32661272442e49398e0a72148c93d1f54513a0a751428a53a6a63c9993f0619335144e8a2a3a51c7709d544a91b62a29599e0a914e61830d5149c6d8d10a731c26a679331a24490f26296898a2e9b84c44c45395a1862bc09b504c389b85d31e6193e2945d95a33d3f12245450400acc31cc3ea7e4f8a095e29cad04d95a688712a41324cca906494a6893aa288d07d1152b56d0cf04fa6e59c9891524e3245a98624e19e619152661365a855c9b344528be922568549415b43241229ba622948a94e22a468af4d42445a861a2a958478618ca8af14a1b448a8a4f84f96a4553d14536d1f))
(br 138
(k 9 20 0xa72044f85b48128e5f91f19e27e2bc5746797e0da2352716d45ca906d1b22a47d1171311723849d94519e5f91f1929e833c939528e831d1d28a0b997e9f82fd3f4ac2669face988aeab629ca38a391714e14e2e28b8a52fd3d0bf27c1729589b28e29ccf02e52b10e6387d13618e8b8a328a938b982e4a94ad1f0bf23e29c52d1736c9d04b83b8bf9868b830ca4a2e5e45c90215e6d97e27c4c42f81724c95e5f97322e6385ca4e0579868b92719205b4ac29661a7e49cc7054b1e13a958c951c4fd7320c2bc31c6d97e2944f9271864781b4990fa2bc528bf986678bc8c913131c4f8bf19e51ca705b19223c9f89f0b933c9b2b618627c9989715d1862d895af229c4e93f0a75cc4cc274a736c2bcc947cad1450bf31c36d1f14e1b62baa48c72fa274aa92d27a9d81ac9d89597e639452b62ba8fa8e18e1b65fa2e14a12618e578871722a4830d62562a4564c723c2fe5249f28e54c9f8a495d2aa4b49f8af4ac438b926c2a48b8c729c6da4e384b5)
(k 9 21 0x27c2422999e4ccad9591a29b867a566195f21e19e579310bf15e70859531246385170c315e25647895ae61d44d8a728a938618af093a3e2bd3f25a5dc4d4e12760c30a749c5791214547c579331b29f8e15a49196a11f14e45c4dcd16344a5451c24eca502fc26c5fcc345d2d2b4b395b19e19e9b8e123e4fc5c8a54f413a9984ea7a0752422153327a3424845c8ae93a67a5616933d730aba7aa282646199e1232fd3329413a2955730e13a266ae89ea8a0973452109f23427c25ca92b4bf56c1332a4bf0910c3214cc842b021f4cf0b293d0ea678db1a21866389eb261b6266638cf1222f81d4cf4d49da8a0a92da0e6d9977276186ca97933c98a5a04898e27d3f1b633c5382aa9e9655143445d8ea152638c0a660fa4cc6548426439a54a6629c568e15a44ac67a5a4e85485893d2fc9a91a18618667846a7a2ec4086893e17e5394a9b85741769b8a756c58952204bc96f09b162998999a22344ccc701523455d25a294bda62ad833ca91a29b9530b2976554ae87718e29d2127409d2fcd10d128a4f88518e9ea1e09b95a6789d49d1d))))
(br 135
(br 142
(k 9 23 0x133023c99895594c51265bc5892927a2bc8708f34433896929131246a493d29d4f010e5d93e24cb78a953ca988313d29d572420b5a62254418a52bc6793d29e2e609b2a4c2a925844fca10cf24c33d2113f53c0bb53c9f24663c1398b0d618c418af55c8705c82bca933c24c24d873154912154c48d2527a538a7825a6284f982334588d2a48a1344053aae908d111e63c9f8c6cb89e8d15dd5b03052909324a6289d050824ca518a60a7a5d4ae8a916f4b4bc89e8b598ab294e25a19a9493d2bc27d3f53c99a2e0ae94e2aca48628ac99e4fc3d95e0af2725386e14e478932ee21d5b12d276524588305651624a4a494e14e4989892d24a2c4ce9491231232a49c85f18262ab61824e53d53c29c8331c2a4292a99a204cc1f4494a913242a7e54ca50ee1422a45d13f204870cf4844bc9314934587011c9f56c54d6f0ee34256cd12ca242344c184fa520fa15b5ac992529fa621a227c4fd4f2a69eaae03b9a22a55765c24a4e93d0b113a24c8514919318b4e457ab6604bf84f8994fc13e2faba62848c6098a2344e87b0da5498e2722ba55c978cba7e988594c10cd604398b4a9e4840c12d2d287b31e4c57332e4fd394f4bc89e84faae29230498a9e27a53c334a7a4a5253f4a45ad3345cbf0274c127c55c5742e64991752445c5f2b663d653141a2ad97160c2aa908da11e0990fa429493153f0c55e43156f0d11263d8928c5292344a509924a29ca097124229e554b49591424fc29cad0c12751712556c2922851724224ca513f09f2445097727615729e5dc7715923ccd14e56c529a29e8668988314c75756504c8a78ad2a409d5648531d654fc2ecd105d4bf8c553c8ba6263d2d4cc5640a163c2a4a521c4cd774fc518930bf4842a4a70ac93f1dcc733d37)
(k 9 24 0x4493115d26c5280850b95e44e94ea28a29324e4c70488a52749c86089109d295453442ba9893945d2909b8a7344c9091aca2ca126ad836828ea092a1263847522457ccf1415945955d0952ba64864982294384d147c48cada924f5451951a52826282aead9a2ba81bd3f59414427a9093e5c4c88c90a4b4a17725eab9470eebe9a21a25b455c9f5041a227d1f2ce3793302925faae47cd110e51d4f5140c155c67a3e56c5f56728e21c954a40ce59d4512914a1329ea422a4acaaa13625253c6097e8b813d55c4f4774a4d110e02fc9e9329494f27c514ab9a29f86795229e8b8252a297e5655526e9899a1a213e9e91f12a55444824c9f04994a2bd1f11290832427d3d4fc5c98a29e8b8a90af31c8c96a045cbf3044188f14e12a8f833ab62eea2860a7633d2915d1532fc2b4448cf4a4c71293849885142ec70ab65789b18248c51c8c93d26e30491aee1825a8c90af88fadaa09612e60a093e282a38875155b16b324aa8a295b5249b8ad9c266891a622829da4296814aa38cf5f49892d04c49f12a54ca515e0a5162708af19ea3a7e4dc53854ca54842fc53cb545c5149889b96a15e8b93a1dc2a61929e937294514950a2abaa496d11a2624e8a125a68838444ab62749b8a72462b62fc44a9e638a49232421529f85494a1dc8b9721a20b131c59c6395245caf24614131cb902c5172ba274274a55944b4504a948c22eaea521172bcb28a518e9f8525293453101a4a7344c931433c0508af27ca52462d6a090e47c708c94fc68863d2924633c67087484cb8468e10bf14a6889f95e19e3b864a42a384c52116b4fd370af053d23504ac8a513f4a44a5312fd1733525))
(br 138
(k 8 22 0x30c70a8e5bc25d170cf57c45c9f063a56b3822e3b91d0be5144ba5631c238832764fcaf0639452da29466a8e4ec8e91e26c4c44f94527653863a5e02d89d2bc9f8a52c428e5793f0a729467ab227628e274af25a64814a53ab24d86489d88d1625789b14a4bd3115930c9a8cd1c225d1f1472ce57c4392b27e4744b92f56c1862e42da117114438c328e9eab2528ad2ca53830cb131c708af1924a48e8cf53c3842c4b913630c669232762922b49d8cd2be8e86d93209f899564399b68f8a52524d46794f25e5f927)
(br 139
(k 7 22 0x60929262428305852544dd552de0bf5553d14a5949d14e0ba9993905fa3a6286c93d05a49e8b924e5392910e6c94a06898a2c4d9274ae88d05394a4a8a79370af4fc9c96f2ca5244893d475250428a90c73043a87f1622542a57514e55429cc527a4cc52a3a5682fd650bf15a4e8a512a26c618949c29084f5270a5384909552d413d494d94d41c29491d16a968cd)
(k 9 28 0xc5051cb52729a89d12e29ca095d47c978cf4a419e948ae89928233c5887d2e41a294a4e3244d8c315e4d417328294a3e5a898a7a1a252a8a09b87d2ba8fa8a51c438a715e31c9da42047c47d312524ec62a8228a6495926a56cad17e25caf1574dc97864a4249c4386396a26c6182ee2bc948bf47ca395a49ce14b42d46c8bb0e104c5351c252a4e27436caf0b394a56c9b8ce1dd1f04f4a5276234588c92829387f26e4acad887314a384d49494a14a6295f0a553c26a528b128236c6894f2be27a4ed1f4dca394e25c51c2c44490e36c4b8a70ee344a789d26e5f92304493f314c70b115267a4a14e27e3049693a48c4b8628e390e2b44accfa7e2662ca9f87f12629d771864ecc7053a6eb789587717e15253853a5a2bab789ba821871491a152c398b2922296cb93f574215414dc3789bade26e5f95a6782763797e05699ec59230cf0a72fc9889521c61833d8b4ec2f87f0bf4fd3755c12e5f95e14508512229c2b4538539372454505f98a5482ec5f89f1dcc133c63c9d04919e5146089521c23c55c37843a4a5f86795a9f810a3494533caf36c68827e3049daba9b81dc3d0c26789189e0ad15e244968539626786d12d5d44e821ccf326b487b26248c3144e9824281ac9d18a24c23ccf03a99e539526393953caf9272b62942424ea5e8e82a53f25610226697813a4a844a6a28a4d4309525782557723d1f16724d2115b2668e93724e6689e9451c24ec4b85a95e51c6394f25e23e939552ba0b6a3e4c4384830be5689724e29c4a93725e2d52d24a33d19))))))
(br 83
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 112
(br 134
(br 108
(k 4 9 0xa788726a27c3b856a2259c9b927)
(br 103
(br 139
(k 9 17 0x4d9520ad2bc58887a921622a4795d42b49a8598ad2a44997e4444acd512505f8dea485fa560b649937222608a2935088952284598af4ac9b89284a9524dcad1572ec475891352862ed493340da4a92b11a21e2bd250bb15a4dccd1791774dd45222ac85d4a28a499a4dc3ca3a11d2b2668e227c294bb19207126c9b8a28a5524c28d53041c45e4ac8369522e66492a152509112b53d02297e1829e84ad51334598b995729e5ac5493d1725d4ad31a18252a5a10a05494a2752f694ac8950950af2a4c092d0f22ae3db2a0ad4b49b93f4945a4d5058a5a4f49b93f5d42c4254a908d152928619aaa889e8ad1aa10a2b49509530a978429726080da4d8f21dc3e81dc408920c12950f10f28549192142324890c921e54826ca55ec2b29293721e568508ab95a2bc9501c49295a15a3daae5999ab78b483d88511d2e42145c86b12a568428408d652a5e14a58827456aeaa88959615642b53d03a94a2b4bf088a6e4f42e4a505c95a5885d4852345a49d4b426c88826d2f30c5d8b909b12aac93d1620b65f8b304f15e2ec2ec6b1660ea124a89722fc55d252b42e4598ce548be82049d12a978249252a215cad027ca92944b88909f2341e44515a1360d22297210a4a97e11d26c9689515a5898215955ccf98d31228a5497f12b5c4a483045889d14224828557164304891492ccbb0215594ac54af612a56456471071124969450d22a456454a6e5685788517e5e42b2498a91312bcad0a1524081524491623042eaac8f2302574969522b25688926d0f33565)
(br 136
(k 8 16 0x27a27c1c44b8b9256324a52b20a921c908c1186a48bd8971493249599a27a5681ecbb83d90e5981c4bb18c5ec97256ab85789b2560a93344289d1424ac870872fc1363895a0bf61c47065d2f2ee1d8334ad18626c7125c13a5d8368ad25c959729f85489e96610e2ec2fc9f27a4aca51720e2568ce2b21592ed5b2565247713d0bb09b304578c908f2cc5094a1595145653d2b42cc2744312f2e42c83a82425daee358515774bc5dc35886568978529124fc524a2a7a2daac93628a4842753d2b2544795940714f44311d26d75054ad25153509d15a15a8e90a1420da648a508f142548648648f6192528c30a52ec9b09b21424c529820a913a1a46526a1d412655c578da6497914a214ad33537)
(br 142
(k 8 18 0x4985697e2cc6a8a1057afa19a27a4c53714143c26d2124c9783788f15e1831dc9b12e21c5441744d8b229eb0afa2fa5983797e2fa50aae548ba92f17e09795a5789717e23c5d46a94510f2541bcbf55c4dda10988a292a5692f27a2429b83d896494b0aca54af20de1265f8af1422cc7902ed6512e5149292619a604d55242ea17e548a4a42c792f2e42ea10e2552f0972fca916230227abc86aa92504cc99a152524b909321e56cbc831aee5a45d88f0f22e4a289d12ea8a6a1490af292908614dc26e2cc7b1e43384790e12a2b49295207b2844dc5095a2ec1ec4395e668548ad304c9)
(br 151
(k 8 20 0x10f182c38950a914a2c44b85f2fc5c8ad25612a2e456aee11213328a4b85daee2245992b192668668951e40da66b2e12e4e828a4293321c3d89f19210e338ad2a4a110f16213e5f8bb9725c42e52b192192cb85f8f62d819a5248721e214b78439022b58716b192bb8d213a43c5844d9972564284fd592b4a495e17b0b127c59aee13e3d8c1177172569494b42b614a2b2a9935045204bb12a2cd8d0bd95325c4a8b35c423ca49922e23241ec5696615a5d8850bb166318ce0852bcafa5613f2fc57a1e2a65dc17caf0acada958ad95a15a56cc915d5714525a32443cb792d2bcbc83190f55c5d54909f0c95eca29574f45257f057a7a958ca85bc294cd26a578a92b412ebd91e32aa48c116f1022a44b90a10e25c5d89b16621827d0f1455c52d59537)
(k 9 20 0x1255f5530a515b4b49296f63c9710e57d970579593760a52bc5152d5954f2de2429e8bda622feaf9330b91b51196445656d634484caafe17643a7e09f53c5d9532be4c4b493328ab8aee043a7e09553d2133e29e1729f95f5642fac895f4cd772a24f52b08f29e64828a56424c95a4215c334852fe2c4ad25a2b24b46694215e3389687b1aa43896972bb8bf43ca48b584fc5f92ec789314a2cc2d29f8ae13d274928ee15217227ec68a7afe4e899aa65d82b69095ab88a989686aac8a78ce19a2ee5d8b9049ab60d2b295e077494ac8b2a621431dd210be4d8c597e878338a2a4a087335310b315cb79532664f4c955c13ca483d95e2ae1652e443cb1186b598312c3342597639232a214b58965f57f12b09cb88618bb1720278ea275210753342e45fc5795255c4492506d08e2c92a5681524d9772b4254b930460c5649b15e4cd450a93542a48524c5ec2422a43512b292b689f594598b694221eab89d0ad2bca500e62bc932b5772922cc21813d6506952424c9f15e4d84e8a9284c94dc12a12a1624e95a09521ca94fc514c92e227a95854abe0a10509922bc3b88555d3f0ad2b6bb9711572665e52b292668ab8ac9574ac4f87f0b8aa2bd9491571525d89e84faea64857d65292a28bb832495151564a917b3342eea896b292a28a8b06bfa6e12b564b49494b40da514952ea1629689b88514a494548428a62c22ca429421862a49507b174338d51652b2262126aca6e5848c95a668b90ac90a1423025c89f15e2745695210aba8bb5441424397915a514548932a2152524c5aae4b4bf43d35)))))
(k 9 23 0x972e2324a289f16710e87866aee444a791d26e15a3043c8bb85243244cd1d55c568ae2e21755bcc923a4cc5495356c4cc5e8a525c49cc32569787712b0e227e3254915a8b84288f12a4ac8b9511864389a9172be4984d4325172ee4ac93a7a22e4454b0bb93545d5110a57d372bc15a2cc9b9354bc28c3c852d37344294c915252449a2e23c9088b92a4cc4393e0af21c2b95f0ee8793a049af227c1e58909f2a44b4498a15251705bcba92e27d1725e8e8c30284cd4745194d2bc464a491d25a484bf06093f2fc1425789a93f2625f8c130c10f54cbf29e49c57a3a2a62fca791d26e17e9393e2de13e09d43c850bf475310ac93e9f84a9660971bca3048898a4aac8690972e44f95a3064944f98217e0ca2e565131494b88950ad09f26cc116512abb926034a7e499ab30614633421e5789f2562b49d4c46acb34d4214a48a1355175441714bcbf0cd13e1dd0f2fa13f27d3508797e4984852f1268e9374cc43c27c9b93515e49c9309a8874cd2f186ad9622ae44421c27cb390a23c2d255ca68c112e428ad2fc3181c44fcb38ad4cc4f4598cd19caf18227c478de97849935544644c312f13d2fe2e57723a27c23cbf2d69384bca893f30c9989f4dc1bc2b5910b4a8228a88a6e52413528a9b8a90de4fc5c8ba494668b154415e0da3789114c1b5452142c42453d11a1e4528fe1662e48704e90a4bc5893e09724a20c398c92f48882453d10a2924b93612e2144991212526c4f8ee1363f8ad172608a493130a2ccba93505ac6f2352514915c3449310e10e204cd2d2262b684b449a8a9e8a52fd170b390e2841fc5081e4c126d51172093172468b394a2a26097e182388618bf2b4242bb890aae2fc8f43c47427d530af1864dc5989f0b321c3195312125c60a5e2a627d6b56cbb)))
(br 136
(br 110
(k 7 16 0x13922e27a4c8248b88f24cca515a5982b4b3204608b927444855ca48ee2e44d461d3928e2b43496652ccf0ad05aa7a28c96966304a592f21e9482ee968b54a4bd0c112f0cd4f49c860a9259a3e28e1394f4a58578ad3349d0cd1392b51f11f08f2722b4c4a7a5a85aa52224d1)
(br 102
(k 9 23 0xad11912b0ce689372bc5085688b8ad2b625e9f93710612e1573445719545c7b095aee4989788b8f61ad6b15722ea984ad5712f25d1f2bc0ad2bd3d1dc15a2b87726e478aba1e23e21e6895109745cc311721c9d0bd1a25f8568971864bc598870c12fd470ada5e25e4749710e12251c8f91d2fc28e49a1e4dd3305682ee4d4a486f47cd130caf26e182a3819c5153f2565785728e4dd2f08d2cc25c6084b8a513f284568344af264608ab93716ab789b8974bd3d28e8b88b88f13643824c2f9a2025c7120498a7a1dc60a2e2da34547040a6243854c2bc2f84d4f456d3121c8f825e3986f12e26d3d25621c989352a2305172ccbf2ec26c2ca5494d16a09b09b2929a8752a45aa7a3e84d85a84e94a9e86923a1522445a8750c929428a988ca478244649491f4328f6598438b514508e90e26d4907b194244a507b19cb30b523c0872a49c8f60fa338b08ba1664e4794d421c8e8a930a4d449a560ce15c4b8da11e11e2cd3707b174958670871c47706713a07119c5294526a598bb2044c88502cccba8a4b5652f251c5155105aa722443184d93212e26467126022a6a488f69ea2e5092104dc590b2a729ea2e1669a845c4f55916449a56137565211370a29422d4545351374b5172b64c88b8b31a41ec3e8a122e6484d49d31e2cc5b52108f07608423d2b02945c3024d5652ee51434a7e1654fc9aa629b84d84d8c324c1dc5a93723c23c67134a92b41ec2ae9e92d4bc4fc95aee1494bd47464cf)
(br 142
(k 8 17 0xbb027a599370c31522f45c8bba661764cca99664b89ea6227a4393a1fcaf4bc4bd4705990e5f8a98bf24c2e4598992561c4908ad93709789ea6e9a94517e5985f92e5689c8274a58b92a24f5350ea5d4a91f42569783395a4285941669090f4d4ad10a3b84d41d42095f0ee1c4a2a422fcad10a15a988319424f821ca1166a4817e132b089d1754f53513d0be9587128427d310632565c8549370e25689896115a1354dd3d17e5745454708726ea496617227d212d4cf)
(k 9 20 0x26e9e85657727a5fd210bb252364618b904caca4d49c8b92c22a455ca88aba4251d5b33c2aea9a7a1766886884f9674d5194bc1852ca54d5b145545212b28784850f28c2429489794733cbf0970a3959514498c30a8a8a4e4548c12de5d857aca9e8d916128a52c5292114514a9e95728e6781522ec49a6e12e2e4af33c6b052a7a95852a6213e51826867a7a5fa2e050a8e45d61161614172b089d25e8f85194d1a29b8a691f13a2bc51ccf21e8c8678678caa485d90f12945c33d2f15b1dc2ca67aae25e9b897a3e36427c8f9874f5311212964bc9494726656c518ad91f26e24caf09f1dc28c97a1e21c47c8f01e5172b643c9f2ec6c8a8897a6225e5698509f1852ccc89335e44bd1907722ec185756114b4657514726e26e51cd292b31a574b315a9e8bca4267aee2a64bc2bd3728e2ec9885993109f10e51c9d45c1a24c50f23c1762b259a8e1768b97e36455cbb93728e13745cbba9628e2fd191192b25152f2422ee4bc4e51728a4c45fa7a67a5a5a821cbf12e1922a2958c18a9a668784e88794652d472b62b69fa5215e25d2f26e16a04eb262da42a5e24d450af15a2fca91932da90a3e11e4848789789f10e464af0ad45c52456caf52cbb0ad36427c47c47c9d18215e5d8d94bc2421949f0ea3b85c51f1764b887056a8a1421869093e4982cc7951c2a46494912b18215e5694710e25d290711a20fa528a10af2b49a8872ec2ccd945c4ac126ad9221129097e0ce0e24dc97a3e21c6182bc988e28b88f8fa23e508bf2d53d09d2322325d8b909d0a32b6948bb12948426c8709d2e498a1e13d4bd3712b26205295a94852897a8a2d4bb4f45ca2e04482255b59d2943c4b95722e5f8d94b4bd))))
(br 140
(br 151
(k 8 17 0x21cb517e30415e11f23c21c7b33cb310a1765e8b10378438af23e678bd2cd3d0a399e21c5ea560f62ec5894721e6899a061cbf27d6d1865741762ba1e33cc086781ec6788315a2b8c35755705797a43d210bb06347c4f8bd27217e43c6798151c6706783693e4f427a4f97e1a45784d97619e598bd2d433c9d09c96a9090e13323e1f52128e2142b4bf25c16717656caf0974cc25d7711e3784b98621c4cd4716243c2d41ccbf033942598af0952b4cf335350bf0611a25dc678688da3381ec678ae59867a8e1a24b82cd470853444b92127c938b390f0cf10e2fcb308726a4f84f890966bb86786782ecb327cbf16d43d470b10ac8ce3d8bb344345272d42ec2b4cf13334421cb10cf47c8799a2d64d465c668b111e25c2b24497e8f88f8ad4a410a578ad1825d83d8870af27c23d4727404e90a6058514d5945aa5210e5885797655d0f2f52d)
(k 9 21 0x2b4588bb1928f8a31825749f2d616a5f815a43d4727c27c8710f2bc27c2924f868a3e2b42f46f51c5985890e5f83455d49d2d09693e2bc5a81452f54724e9689527e4acbf30c62417a59cb9a8a51cbaaa617a61859c2945e9491822d4bf2e6a2a7e27e0bd43d532bc59a4a016696a8e53c8f17643c958c12d4494a790f2565699e06c90e13a4ba8e33c21cb308743cd5177182364604122ab856a8e678a3a1e0b143cbd14749d2515327412e2ee3b843d770bca423455754d1f10e4cc9284ba7a15e93817e9f92b514ae88727a30d4716605147755ca395a284292478a10751dc1dd2510e29e3d96615e2949733ccd0c1147364d55044a4040a3e3389b1a2b395e56c989870b4a1e2663028f85d8ee2ccadace176c392512913a2ec8727c2664397e0bb08f3345f833b028faae13e4b8ab821cb519a0aeaba1e13ec38970c7afe56c8f90f2fc9ca7e0cd015c8515ac797a1dc4b85a9a2534bf0731362c417e5ea7e28a2722a65face2ce58854c9b60c3653d3028f93e11e13f2d42c4bd2fc6690e059c851328f8ad1464f88909f21c60ccd1662e44baeea385a8cd13a2cc418ad3544a42b421ca3a9a50c9f96526217d0f2ae25c214c08830a99392fcbb8ee51c0ee5799a15e2f8bb94727c23c4285d99a2049747c2742f51f354c314d16615c579770bf30c5886c91f0ce0a999a8f8bb11f30d5727214230c2969f9392cab68b2aee525471770a5ada4f45897751c514cd264b50cd04cada5dc358cd162a38974b427e5dc5dc9f2725a89725a3d827d872a612a4e4a98b113e5945b55d51d2502fd87254bb88f99a51c2724c89d0fa1ccae93e2950f09f09502bd0f255772d41357f0732ee2555b0951211355700e6a984c8452b21449b12223c5781cc9915e618878f63b8478399262bc67254cd09528e5c83024847755c4f95949415e9292e568668508ad2ccd533d35))
(br 144
(br 110
(k 1 0 0x0)
(br 139
(k 9 20 0x9b04947112a53c9b3341dcb525a07b3348916610f0992ec9299aa485a97226a254a4a3a1372969294f04d4775e41dc96a4a47429e969376644b4b90774e56d0992d22a68e9252b22e49ca6228a564a9957172bd95a0ea0a79495ac6f0b9131254934744c55913f2d44c48ea6a15e6685485497e2244b8b91312f4608988b88f2ac8cd1669284389683b8ca26e2a45c959514ba85fa6a568292689326685f93130412e2624fcaf2b52513e24a12e494ad12527c6897a15a2e44f96a5d85a8264b516626d251120c94c45c89d0b5514c10b92922d51d1450ab849afeac9791929294f0cd2549a99d23a157286b694f23ac785a53723a2b292aca09b2a42a49895e152928378c66844c8968da204b92b4cf54417e5251d04fada9292d0af3345e8b30bd34427e4949313e2f49695a15e1521264b95a1fc1525789713134425cb30d163d1d0b495a9685497a4e8579920b13345e94924a3248904d8b33345281c48909325c598a92b425c5a9252642b42d4a99572fd2d09b21c2ae2042cca91254b4618b49125684b499334af1250cd9525697a0bd4943e8b527c1491d51d25a2f45a9a25d81769289526c2549d0bf2945ac9a8932d427d2d0c91824485a86691d1c44a96612a474ba8294b59393349f849ad252d6516b2ca575350af2d4126b2a4a14b4dd2d11d55c2bcc92b4cf4f4025d935142eca51526a4ad31243d6d32230415a176a793f2cab685158d296c88ba92a4e464a7a1815154313d5244b4b50950bb0af33c5985d97a2e49695a28a2cc3d9a20ad19ebba86524518615493051d14b14b1925645a8bb19ea192d4d5290678bb2b4d9)
(br 103
(k 9 25 0x3292a3241a48915e4b5451590ac9a94dc269454b4bc95a12e5c8b683029f9572b2324ad2be21c87810c13c77122568398b947c2b48d4dc21cbf09726e23c2b4b91364484b4a52cc13d2fa8f96514a5693e15e15e2da18f1cd1f27a56a6e21ca482a44fd812b4ac94b33aab92a9282e487ab62da26aee0ea4e859859a3e0894942fe8f84492e3249516623ebb95a5742f24ac8f92a26eb2a7a0b12b23249ea4a27ab28ada8a575571250a295256a5a09726c59a9266a820439725249b89f4b44a9312d427a12aa4a8215e525310b331625d250952d49688fb0ea684d826cb30b333426c7b16a928b884a92647c9892d2fc23e4a8b8a4a9e8928bf25a5c81526682651f13f2d46c8c92862628792a15cbf95b5dc5c92f24a2e20a18ee4ab3256c23e3b90f6a4b48d91925fc1343252515c2a4b927aab88f9434b40c5ada8faae49449498aa62ae9994b12e30a5fcbca5e4f4a18ce2ca47c23cc88b13322ca6645915b2b26a4cd15925a8f96912d2825a57f5b424c548d695d5e45f56d0ada82aca4a25a5c8bca7a0bd99a498bd95e6482544987718c5796a9b95a9a89e810f2b41dd8d5dc9eada5252d4a40992744986f11a324b913e3349e823cc909aaae5f4770c093a11e4dc3d8672e49315e4a85484f58f0a1a6a9693112d5945ca6e324c3812e968af2a44a8b28579832b69ea6e0eeaf9261374d52f0a2a6e8782a4931792bc0520debc93517943ca90e226e2c8ee0950bab68d20de5c8b3131325572b51d)
(k 9 19 0x1ecd10688f629227d3312a5889b8fe1624482b95a2b61bc25c5c98f27e30c2b8619a24ac1bd312b459d3706499a2f48713e5d823a2c56d0953449716a4aca482b444a9e524674a46c8344cd25e6041a2968b504d4ad3342792b064aae1396924c17ab384a99a378568568bb24d2919c23c3441bd2f0952f49295a4b8770b517a9b856857c772a64fc2b5770cd15c4ba824a45a92f30c26e564588972922252f28217615a4b49f93d4dc27e5a8568ce22430d3d59c4dc9714a9a84b8a884bd514dca9871097534c3a6215a4dc126209314d44aada52425c2ee948951925255330e1269ba7a5e816d13956cad30aa0abe2beb398729a25ca9a4a4fa3e27e4b457c9493334e2ec5fcc393954c15a4f8176a9ada344928b918b19d1f14655c56d6b59d3505d8ad2aea9a8247421c55d1d12e0aba3e27cbf9495b46891d4b415a5897a0672ec4399a9797e2ba0775749f10e2fc2eea093532e14126aab98659c5dd370c12624d419a43ab69786194917e2625689ba4ab297612a0c14b4958a52b45248e88e9865c8d126a9489b813f4dc9f2b5350b524a3b8688669934dc3387723c3443ba521353449284f8bcaae49415e56ace0ee9492629261aa609355cbf47d0f))))
(br 103
(br 139
(k 9 19 0x1262bc4f84292a0a125a1dc5d2cc254b10a11c427a1664a86189e24c648978b9a7a51c79284166508fa0b51263d8e2097254978530da2cc3897212a2920ee4293d4d45c87128e5893a0955f45c89307721467079166254c084d0fa26c5c93213224c1422d93e1c41ecb31765f810a4e84e9724a858a4a6085781c49b12a3b892949262548989660771663d83295210a2e87128e3242542b9325099a1220f24f4b30b33342c4c116a2965c8a4986172429730950d2214bf35419ab985b5512ba584b793729612524c12aa886e06ec788504d28464ae6cb8a0aae51c51c1dc1c43b93708e4a86b24c284b309527c618c612a18c2542e49c8c649863c63084093514ae9690934c59714b51c4d1574d56504dc5cacacb9472a296896826ada27228e9baca2c2ab82fca91329283789c8ee388499725d832e57857a9e378a294254c376514711525e44e8a7892a962fd8f24c12a12a9eae6648b6a5a2c4979474a4ad)
(k 9 21 0x28e9293128417d771614dc6489b04e8af10a5c8d51320a15e4cd131136648a396515e24a6058725e9c92a052c2149d21cb914d4949e92a12a495370991dc2149b1aa1512d4cd14f0668bb544a092951c6a97e958535251724c49b96115155c948324953020c955c9c92616c594774d424cab94f5cc26a27abb92a25c5d9392525785894226a2fc499310994bd2d2b42fcc38c91622ec43c4a85d97e5a9370c093a4d8d697219a6a854d5725e32469d3712515111e4a93d19a19ac085a9762ba5ca8e95a920b890e5c94525e31e4a82e494a96c28d4af225e4b5310ee1721bcbf16225e254cd09525e9e825250a8e2c2aba4a18f1454f5612d24bd370650870ee10e5093a25c27a4e83b51c2852508f2d426c4998f2e42d2244951422e4d50b93064943e89721e19a3549290f33ea38de10a4a44944d91e304378970965fa9214b2e40c62ec4f8974bc5885092a1dc042429362d29e93a09f214670bb2fc5849b87710f494cd1470b987d2d45c89d21c4b89b23c1f4990b509b125284c33543029689b06321428eab8470d652c3384b04621ed689b09524ac09261365083189525e2fc4f98612a2ca55c968a13344f92f17e2689b88793d6049795e0bf4f49797656a6a548509570c79aa378668b51aa33e07709c644d55245086aa9e142bb8508b0b022eaa615a272a4aca2921aac09655ec1aa509495745252d51c11e26456a5e06f33456a8e12abb99219a18c5947b4dc5f454d5726e4f49781b8a78ee0950cc9b10e3554706a8ad51ccd04799a64a5615a28e9293709c89a968b912a06a2ae4dc5d24a4e40dc5a9aa0ae648ad1321391fc6a936508978264b117e5683b96a0ee9e85099a2d82385687b4dcaf4d4b3))
(br 93
(k 8 17 0x17e54c4b8d126e15e4fa5e51c9385784b94228a2d45481269895e1623bad25685a4971fc25c871350d10b95143f96925c9909727c09290e4296a12e5693d28e5fa2e13e2fca994928e49d5b04dcd1953514d103696a2749f5341bc24acd845caf0772fc6f0af54c45d4712549cad0cd23c9b83f0c617a4389b9270b545c5e93e59851427d250fe2ca5fa2e2e44798215a09910e8b854962988ad99a055d5125e4ccb515a989532d256ca397e17e27cc10b53450f)
(k 9 22 0x1dc9884f8bf2d427c5a9828b84fa9213145c9505aa6256c4b9a29483051743c9b8a49aa0c787712e4acbf0ad1a293a52292a5893a7a0949492fd0f09f49c49d3d2962554726e08725c4aa2e304bd0bf3341a254ca7825c7b4f42389aa6e1a26195e1dc13d2852f26e43865caf1a228caf87f11e1492844789b21c4bd2b1661dd291290fea382b53d24c12e28cd127c0bd1a22782b96612f27d350ee578b08c357c9594749c1bc53ca492e25e4097d19232e2b4b3126286ba8bba9603d8fe0d609b2d49a8fe1524aa625249b84e53126e514a48ae5789306a8952f46683b9664ba7a27a27a4a98206692e30459a7aa385b4949752ca4b5310bd1ec25d6907902bade6fc9a9465984f4b351c2ca9e8bd25a584a48389466093e8b8688988a3ab653c345531475252919a8793a10e2a4334b309b0fe0fe17a354568d10872cc92861982a38968be13d1dc5e8a4a724b417d2512510a3f8de1722846892524c4dd3506a93662c2f9312ee30cb99531651266454f4a44d44d49bb063062e9290b31fc0fe05e17c3f898afea885e9494a5ab5ac5ad6f4bc9716524a24a498a110a0fe13925260926568a88b34d40ad27460ad2a3816c5249d24c1c96a4fa2e09897a182a48609172d4548d126a4f8c343c182b097924a28ea489314230c978b90bb969092ad659a2e17a4d4b925c27cd149c29206892e17c4aab69a94d256978cbaa61a26189314d43c5ac1ed2f4dc5a44a8910b924d1712f03592eb589f1261dc4942f4689262544283446684aa5ea8a6a17a5ca2e5f49ba62578948bd1220b484e9394d1a21dc878f613e1b4ad22e25e55c07b24c2e9292d43882d47925242a2e25a56a6213e15a10a5c97a3444a84fa722a49702b46d1a24c4b29494b49c879152598388495172b45484a4b5254c1091117304d52fcb1)))))))
(k 1 0 0x0)))))))))
(br 147
(br 114
(k 1 0 0x0)
(br 118
(br 134
(br 136
(br 86
(k 9 24 0x19e0ba0ae328bf30c5d8ab0892bc4a4250bf1d49d15931425c578bb18a094314d28b25281f4cf1e454417e2ec791122d22da8a4281a40c29d99e0d2909861e44f85f15e5a85149094a154294a188ea3e4bc29469106274c70ab1944944bd650bb1862d22c8895145d05654514515e528f25e8c50289561562f96a18a2b230c89055942194a514b156b49230524a448407b2ecaf1164bc338ab0bd1bca513a17a2a865055ad25a8f22422e8820af30c30d6b2a65149789498a45c5e9464886283ca7e2aa5182bca2ab63147b0c70832f46292e16a0c32d4891171e4aaa869c81bd2f19e24c9089f1292720860bd634aa8f65183d8629469784f9121262d65199e0f62b8909066181425e893314469172441466793b08ca7648cb4b065651d13b2ae1d45e8c518e11d314b4a4218aa582a91d2443158b00b4c517a61891136518ba04753b33c9b11a2f47912324217a9d82e92930c2349322e57829c4498618667841a962bc5d97e5485d84dc9110645c5716a1223d89f09d08908d1e5712c64e4a304894b24a2d42b6a594d514792722a4250c7146c881223ca9633c7d14512322e2ac5489f52c9c9360c226c2ac15ca552c6289e0651e46789f174244a2815c912341465e89d1f41a45547b33c4f824483063af2a48a329462a5e09d31c60c978a98ab52ca316a072418910ba15cc30aea86296a686a5434942e6ae94d4ec9c9490912d4b28a48c4a72a28d48a8b4a1f4a2a4614a62a420f22de3489daaa4a45bc9d9295c46789082caae5d97e6084ec908cf0f28e8bf1066c817e4286518e8e8970abaaa2aaa29822244e428432a8a059182328a12324e826c6928c2752130c2724298a24a594bc92128a554305390c1314615590792248c92210a0850b21a4c129aa49591231421231e4564914eca68694842844891226e8c94a588db)
(br 96
(k 9 22 0x3b82249f11a48c428a52522aca109193e4ec2f52f0a62145291e1562145a54b25e234528b11046d9220b11dc9185a9122728b8db0b1294c505547703c8964f8bb2421129d8ab0a2a968b89c9624bc6d922cb84f846a422f4978ab10a1ac528db1cc2964f93b0a12ae1429482c8f22141e4a489dafe10262a8a5d97e11e07922c5188f94b2449f27236c35828ca520cd487708f2242945595524652ca709114e1dc4483b8ce4e43d85291e36d9705c57d0d24e52929a13b2458509f524c50a50d614a3c8db1cc27c27d4b2fc6513b0d612f5cc6c8b29635e42952924429620c539891b25246555411eaa8ee25e4ecbf06b0b124467059c9092f14e2c56b2b6a197f22e1971ed232c60a765c12cbf52c286c28b394b65cab27c28a5f94313b5bc5cd5b4e46d90e04397513a52c45aaa10a5d97e244558a10bc9224e45f9121b62fc7707b1222ec9783d94a478fa0a5906448651690b490e4492210a4a4bb05d10e36c9f044ace13928a44a42156a98b392148c272b4894aaa9791e1835ac2ac2842852124458a7654c1f454a9612f28483176b98559691060ee4e46b09f52c52cbb29cc3026e54c791372b6a58a2a5e36d6901b46927c1e55304393e54c5e8ce13e1b45929a20d490b98b518ea4a7609a2845a4790a50d2244652ea179134d48650e52912f2762d22d22693e284a912f36555090ad2664ae834aa20bd52d31312534244d915210648451a9226245c9f1254bd6305ac83292448792522a652c6d83ca420bd0dc592524f8a5979146488909b2b882962c46d292ab897a8a059294a2a420de4892909f364bb02fc9d15345c122a98d9154baaaa48454c4885f9174ecb50b9ab6a28db4e49b)
(br 108
(k 5 11 0xfa11210e328c70fa2ec3b92123c1e49189f2a64bc25cbb26c48cb989110a5881ac871362ecbf)
(br 88
(k 8 16 0x2e6468a50fa5543c919139224928469551765d42d95d0a54842a5252725f83085f8f23283293a0774842ecbf0f213e32889232508a48b9a7216aa58b98d4aea0eea8afa149234294b51121769c97e1f427e5257314d13b524bf13f52cc48ca176474b98a51e413ea28a498a225230911490a90f2514530ce4bd232725385f84392214e224b54642d42940a552cbf09714ab9889246a2a920772d51928485119069314488b990622e2f49b0529365484f9122aa4649f9434e452caa8db08748c8b89729a53946041a325a91d2e631c448224a72949c8bb0b514e142908a913a4e4c30fa0ca0ca13e5591d0d22a42ad4d11229a4c5952d44ed2512e0f229c4b88723a27ca526c65c474a927205f12e8e89cab6b988e9451a42a4a531471)
(k 9 26 0x2c628aaa84d9761424089f036c870c30d2214274790851368c8498da2247709f06d30caf0bf29407228d1909f484b488e8711363c8896540cf1e433c52a76ca8908ee2248f2840791863b83b95e2242bc69284528522acb527228a2861491648c92f1d41ec5f906aa8aaafe0f65088909b2144e56311913647809a519061862ac4da7211e5096a13614210e5f842936b482fc7b10a29c4d8962d228cc315e4f85a88f2ec24c518cf08530d1d019e9c8871462d43397a126418a285514a2d4c715617a2ac4b8cf0bab182593e2468e93623a26c8f048cbd26c77021d55514518fa0fa294bb14509b2d428ca530c14aa58a616a4486794e389520a1564428c29554644d8949464bc0d64d83a94228ca9054ca5a8a26cb1ad2448b488528a1d44bc8c86b2624da7236c1bc48c9888717c9f88314a13622c5583c88910e1862ac2f8a51362bab60c18a52d217c414851f1760a1986449530be3584d8c717627c52a5e47813948443986448a90f22ac4bd5323a288978a113652c851b65a84488c8418f2528db0a510a3594e4880b5276618ee2fc2b2474610772bc5911d1a4a125211e44828a30c5d8cb95e474a10a11c5491121a48518d0da52848452c655444686916a514988a582ed4348452c4a52148ca9ad233652c5a821c47d3b6140f6a5b2e1422957330c5cd172a6ac8b98a29124a52f1591514a42254b2c6518db24456c5cd532762fd3902d52f2b2299530558ad8f6438ad93e4494b1691ac122a589f25e4749c82d53923a52d3b17f2c691b2e02e97621c1751d2841553911d1442724489793b5cc8f0870875ccb501dd9721cc8848cb514c528e2908ad8aca3a54c9d85648958c05d1dca68a5484bb6140ee21c5294b23ab488e85ad1d316a194b5cc9194608b1694e48716b085474c314a0f64f94b17628cbf2a4c5)))))
(br 96
(br 156
(k 9 22 0x12f2ec6788b82d4bd1b217aab9361b2604a785e85ccbb5a4ab8d95e52f04d97643c488f20a7524a304f96245d8b09f0671625d88b91a28c26c7b19e5faa606b3646796f18626c13e302ba8baa5e2ea67aa621c5d56327a5e84bcb483ba1e55d531862fc9093d18a5dad605892217a8b8aa8a70d64daa647c9493d10e484ab1160a68a354c5cd352d658826d494bc674a498631459c872424f55b0b49222424bcb39a71952ae37427aabaaa3022ae45c67b2234b36292685ab26c1572155315707b2ae4da2e117524cf62c2142e2a48ee4f42152f56c5c48b8cf1865d897810e45a5e59c9097d16b21428c7726c488c35cc2ce678ba8bb30c2153d25205556b262b393616a5153d45c2c65b4b38ca97d5a5812e697826d75374bd23e998aa9570bd5d4c885d52959c588ab8bb29221d17242a183149aaee14307b26d450c74942864891f1522acc52c416f4d55b4cc5152f08711e15b266cda5e5a8186639622b6a292f33a4cd750b51362ba3b83b98a5152103499e10e5897e14e0ca5cd2f0ee2fc29c2fc6521c21c8f1451a11c15146c8b54bc2b4790bca5e2f23c86789790e2c44cc6791f12c41604a88524a9b2e0ee2ee58cc98de5e45e5252c43023bab6266c58cbace3268f8d964414521c488c712c97aea1b216a5897e17e5cd3526d550378ad92234e6ec5d56b2ae4d8ba94e26a4484398a07b1bc56c911862b643b5a10e29cbf2c453426d5b4850f09b0b12fc488ab15521c979ba9d8db)
(br 108
(k 6 11 0x9d8b124613d21c26cb153421d250a8a7ab48368bb4bc534ab93d25e2b45d8ab8a6a6a554928cda5e4da9210e087a92ca9712765449b19e5f8194ae95155421d354a42d443d4d2e64a4b292f12f48d21)
(br 148
(k 8 23 0x11eb4852a2aaa89eb0217a17e136294b397a2cea498f48cbb85e9690a52855343c4f4b6921262648a5a3e09d23eaa832ada2e243d81262146348508a7ae232454d0f2aa544374bf4d42e24849131428452d5511f5c45558914b2e2a989ea1e528db55c0852d217a4899515d12262852a42122bab365d850a2a1a1104292998a118e528bb8d0a96b489d8aa454694bd2ea169295b12aeaaa5e14f2e62fc9e9755542a222a2fd4b1b64f5550ee2f4989811555d4d48559864849f0a522a568851692921ccab92106b14a5e97615a2fc9e89990a1ccba85a49e9490ee4f97518e438528bf27a5d5550bb48571027d712e643828571294c51711b61542148f021ca110623c9793d5549d921194448ad11f2aa04a2aa369425284849f2762b4528db3149105532543)
(k 9 21 0xb1604c18438c98c32c4b516559c21d690415d42a81a49b0b9a7643a4a14223c3c87715aa1854d452661b45aa961a926c11e3d88b15528a4d8d201289e219429799208f8b13241626494d54c9b25e50d5714aa484dca110645408b27c691362445593d0bf27a52d570895c42aeb882969290e4dc6d93e302624b28679362ac50d71157224ceac65086d8a588511755c9f1dc4dcbb5a42241dc9791755d790928ca52c52d571624f4c9036c69112106978bb2e2b494d05aa5e49426d453241069791e0db2849788f2669182964d90662c3c9231b6bc8dd2f426a58d531690bd10ea5a5e5c45a4978c945c6d9330c91369182fe999631764f8c099226aa9937106a6836d23116534978c5891a965fa86a4a6219e17e32a4d8a6ab691862d232b64cc56d651dca58bb1b61925144da5e29662c5d8ab4941f4a68a90f2123286a4821d492d658d2f14933c690b497f4bdd112504da9a29692aca64815ab18b2992919a31ba246bb8db13363cb58919654bd8914b08948d710624648bf5fc872c6b99420c9023d9b30c4dad26ecc5b06186bb95b1ba43d1f06796b16b62cbf84e97636cad9711564c49ead243c9b9730ee12f534b8a9650d570a4b365fc4390f0db244524a6a3e0ee0871dc1fa1e548a492514947c978a5664292294488792e2dc9d128429a594a89735fc09b4945aa92535631952f2878494bcac60aa8795234852d4d1224bc56c29ab89362a4488dca8652497a8a2e2534c309991f52c2ec5ad4b2fa2b56526e92821ca715726c978ad2d4c94ed21))))
(br 86
(br 108
(k 5 11 0x50c9c93d2d213d2724951d544162a6ace1064a84ed1d4bc24497a521422c4bf09b29a49521)
(br 100
(k 8 17 0x10213f4e4b127a464204678a58276a69332b645d392c49493a0ca388979452849b15e142548296a692926c4493f04333c2b25349b1625941752f14b29aa283d98a4953b15b50c0891ec7509b09b5154d1814bc4a8c548c2bab289c8af5145a4cf24615ea18c54752108104fa4625e4da425a82d8691264a40fc2d98e23c508af15228a2a5231122764a427253c5089ba86302474c52ca286a2ab63d850cc52725956924a2d64eca583aa46694b283d98a21e48d4553413b47cad8f60a29784313b4e44dd254fc2761a4952462c43a8c098a51489484159181296628ab23e1dc2a84a8d2515212245244f2d4c3)
(k 9 24 0x31431a2ea9c88261b021d43146912a5543144a955564a90a895514228cc327433ca19394741396040f228ca48a12d255d75544a92aa4d49b08b8c518118a9795512a548c7a462749119514354440a2a295290578a687d0a5929535150925942aca514d514c31290b25d8678a69763c83a8bb097a521a49d0f229a5fad62b214a2ac7931412f5dc8f89b30c30c592d61e45796a1362948faae11e2d49114d14d19e48c5640baac8d24e84eb1229a48c225892d4c30c31f427c2c84f29415e27ca515633c7915b25e488bb96b14948cac8db12209d30cab14b4bd6917719e0cf5dd494740bb0f25286d95ec683a8795d46283d0a511a24c918ab1b64bc328bb2448e81d4c31224ea52a19424e44bc26c30d4b0bb2bc142a5aee14b6043b9575ac2c661a5ea689112f47430c8d0af0c31ec8793f2ae2ea9c82fa87986a684689611a4b84984b48d3b07b0c0a5e618bb2762769b99e0511421e4c515931a60456c999814e434e618952d28e9235d44bd154a4a90a1097030a92244a527e224315794ec4ec604c32ca6244d89148c0a550d3b5ac4ed570691123263c89b5340c52443c89d0ca9da7212e2865291511248cbcae20fa0f24889b2acb14844ecca818e25a7645c678a324219e999695d433cb50c318f45454890834a7627648c9b041a7626cb10c30692a4af6a41a45514b0cf0b519e2a4c35d4aa91556422a58b2a0924842426196252a9a0ba1334e4b122a2d46445a9152045e88905e9360b5276279862445f9422722d44485a8852846049122a535c104914631ca50a90ac9422c69d949272618284432942ca9d92290a5e8c81525084ec6254d0e21449d14b14d1d49d8b499e549861e44ecaf062a5e5289d92214a14a9d8911865e4b14844cd5127254d25)))
(k 9 22 0xa913b04990e5344b95913633cb499237521090ad2244a29674cc8a890a72266a884aaa64c42a41028c8a504389d93653595052124a109b2241c49d922142428bd2d4948dd0a114d11209f284a94849c98a0b5464a1a621864c49c8790a126221c9113913a4c4bd11913620492952181276438911365a85d53b0ea48cb488cae61945a425cbb26c4cc4896a909929791e26e524879731525884891d25e33c9d825e4f9422d44388d12f31c474cf1562624bcbd23c64426c15cbd0bd2ec29d210832542f4c70bd2ac4bc9d23d3936418d0ab52c8f89b2852129a2f42f51914a3749c8508628b191d4bc27d4d2ca1868f887aae908545434a425e9083ca529c8949ba087a5252d510245194e4a197528ac097a548508dd2964549c89d14a2b250ca92a62f525052d254c4c492f2b22a69c8a91431232ac5656b2ca26cb98ba939474a595716b4946d84d8a494297a4222e2962f52f14d48c4bcdd1422ad192c4a3))))
(br 135
(br 96
(br 102
(k 9 23 0x25a25a4ece91a22de4f4aa8c509f256534a191512d48c9da9222a4ec958ab91562c3153912b4d49ea820a928e648a9a721924e4c30bd03b8d118a5d89b27c17a5d87b136d38a3983286c5a822d64ac874948f0409390bd0bd5ac6294f2aa1ecc58649764e495923504282929392469a8b48ca4ed5366408922a3156f2aa4789d9d213923c655f49084089296b2722049993b504525351414547483488f8929492844f9472464784689f25636c77484624a49691212461369da7247c428bd09ca5651ca18c326636d2508ba929694d09f3a434474a2a32a8a026ac19392ca5d9332b64f94954c5251510e12b504a4826d4126a8a9864842ae908e94ec6da6e08f1651532769a8b7aea2949b945286688a10a13252d2d6112a6832468a92292a38b58a30f68b96314950c54c9ca5636d2512b2868a84d9d22761a255c47d4329a494748db514b48524891d2bea424e8a38684a6829aba91526c6897366cc5a9256caa85d98b45d530a9aaab585e92d22e9c8a99173149e8524ba9365ad231b60f64f4a49234ec32447c9f0d614522a5549e93e26c62866c772041dcc92ec1dca33a529)
(br 97
(k 9 21 0x14314212b56415966c88888a563c94230258aa60564a1444968b1a42959673265cccdaee09b28465d6729e50d231530ab26c2ad2326611f5dd2b1372847d0b7a225b4b2831d215349c84d9622b2949354ec26c4797615209b48c99826a865348913b4853d088847c6528e2a64d853a765355925a53c9a8aca522d6b39421c49caaa2525d453515088a8614547c949571570ae9b92b4ec9185b4b522a4dc94945525210888a1a3e4dc50a42242b3933174454b5891a225189489582528aab25151126a3caaa23e5645646391529e5d555111156222aab222223380ac55a22538a4b0a3245549ca824d4515210aca925149aaf2588919432569e95a0ae29e358a7058d6b224285592d22a4649390a0ade5f54716f524ab04789b28c26cb103b0d623c14e5893604e51956a982b83da8e60c8b03daa660c5093d2421acb582f44727a4848f15329cbb05390e2e2162282ac93d5bc525150d6534d588608f5bc5694d32e0bc270a713e484bb35e958a99394cd25051d9b1534d4a31760ab54c136a994614228d6b16b10a439331352ec5ac51a56929232762764ac919354f423e5182290e948494b59462ec9d81bd4323e13c4d843a762aa2e831c871ac292cd94328cbbab23369182944dcbd5dc5593b4ad1108892b26a545752662d6a19294544ec4e51f12331c2ac5093717647c3a93b50c23e63a562ae94a42688db)
(br 82
(k 9 20 0x25605693e146a6aa64ed2918550c14328c3592327627643a5a688b102a54326e96a7a3642846c84711f292b28b529e14d5952b13e1b22d4a784713ea1850a2e142534524d948d210958508d9246b68c548448d555ac2b263d2923e48495822e64491a92688bf16215a3452112d2a4515592da2923448b8a155543454564a9855a2e0ab56426d5350429ca0a5628e13a8ba424cc54c439b2928a1837a464ac45c7b28e4ec145525232ac514a9854d491ec4848f26e4ac9f057063d2913b21d490bf4dc6515923c51c9192948448cab28433a1565958907508f20c555241e56d169162428909b2043a92a284fa6e2aca164415695821cab13ea184e93718e1bc478b58f62ec2b4ab54c156a49212b2a3a4a0ba8ab17ea9a925a49d8a993b17ec889584f97e549290bf48cc50ab1432ce4acba9713065dc8baca2829d95313e2764ac5589baca9089588e28e3584a46395328a69c56cbf17aa4a462ca21c28ea495b48c2ad1713e519a28884ed4519314f62c27c539760ca238a494f48c5556b2769481365388713e2ed490652844289d454e9)
(br 109
(k 1 0 0x0)
(br 72
(k 9 20 0xaa8929a259411f3a5295143a422e929469c8948852764389583aa5247c9d88f9d29e84acd10ab28e24aa991f4e44e53b2469a80f292ab248c5693d1d26c82751711f22e5589caa2286a39621764f44d92b0ba2c4438a38d92a609b28426eba98147c6cab21bb28628c3588554c58b4258c5646ca5606d0b1224a78a354c428ac8d64f443ad24a4ab2765dc91a820c528e45c9ba7a54c48c56ca3a7a2829d9532cea18d913b2a69485184c8519129e8a11924a454c8b93b3457509daaaac8478871561ac64d474942722724f59b0aca729595b28c94868a76ab89c9452864f49b8a987b2ec9d9d29684ad5708d1a35b431d3d28ea1850cd11a42ac344b29672b29c95747c4f49c8b5123514e9157050c8722e3ba764a49b8a131409d45d431562852548412b504c192d28a51d2504954729caa85591ea195b055a5626c2f4628b10bd2ac8954c1365581b4a28b51e553284484aaa7648c17a929212da3149d92312522e51848492a8a2f4792b511)
(br 77
(k 9 20 0x518518438ca48c8a88528a9485152917e3645894122a448d1021c5e9422acaba524ed6d0b29155249b92b48425a2b248d292855509d94d4848b95511511755d491574d428ca6923242948909625680ca4a47b4ec9582a49499d2aa47d3b2ac9989f13548c3452d03ea428ba7a0b98d94f4968a107b47ca49352aa9d9332464557f1292ae2ae2469095a22468ad623e11f4ec9185a92322ea49350d1246c88268a4a3e364894842ae9d95b24623e948b55e45d48f8bf55466c99899ab64ad3d09dab21f41f53d137112328ac96a1a52d4e447c55887056ab22fd3b22e48c22aa982a8851122468a8d209d54c23e58a76a285093b2b2caa9222e29a66ca11492b52b115155141455590a16a4c0af211612b484ad15317a5ccb192b27651c8909191a2b56510a0f22465184697eaaada01ed452b45397511e1e45f8854ec2aa274ad17a265170772842249b90e15a089524b109da92908852ac7d0b385953756421cbf15445c559152829592104b26e48d450909568f84389f214d14442c413e218bb45ca382724445713e47ca39372c46383b8a707b47c47c538f223cab0b114d0fc6b07b28c5faa61415ac2ad1721c21d3349447c192a2915204246ce84f9020aa3294514f32427c64a3e9485892d2744a44a4c94844eccd8b14f4e9)
(k 8 18 0x9483d84c97e4a44a4a12669d82848b2741629992328c2a48f13e0a38c550c748a19a21474955522c479290bf4dc2847b12953d6b091a8a045962505454ec5188f125274a7091ad60a951cc716b29c51c7b1ac2644580569da8a2644e94e16f162a28960864f86b2669589192b0a722c3d89d89da72276969832ee162b582aa465f91507b4a417e9d92926e06b2246896f1169188f4440ee918b128c1ec448a31a23140f691a865ac9593ead80b247a924ec11ea196b1212525bd3b6145254f1592b69585888902c479524b588f25a364508b390aa194e14e284c28b15544b413923c771b2448a3a4a9e829ca3a76242508534928a11e4479352aaa489d83b8fa5152d2521433522c4890b25542a52b2528898a08a0822743e9651111426286d16428c1dd431bc18e494590ea2864f93d15c1ac8d12b4d448c9d92b26a4a577344ab)))))))
(br 138
(br 116
(k 7 15 0x10e888a13022bc22c15c5284e91a2c49994526c0b55249692926ca28a53341624d88b2a4234ad62c5bc948ad25a22d9b14f14f09928e48460d452b4af1532841f49f04a49f284cd16a09f54ca28ad2c413e2d55312959c8c8a2ad616a998b5a9e4d8a28a98e61269489b14527c4e8a7294bb0478af21cc7)
(br 136
(k 9 18 0xac8194a528a1a4b514e0ce1523d97e16a61829c7915326c3183e88118e529621122741768b98354c50ca4956264554a19632b69b8292ad96b176a996a2a6548b384d84c9621e426ca554cbd19115b0734a456d451672ad4948c2a62f45888715345ccc98b524292589564dd2b28414330c2a6ac89b2f491942bc96d0b12b22642fca90af28c2fd8b1212b231c48c4597e252498bb08b1368b8b798616213216232ab20f25d84f8a19765faa6a48b38a6aaa50c908a9b0a8f8a98a4a864844849918e4a57915317e9b8ac8ac8b518e2b261a9226e5f9214ac56c5289b9862ac4d89196b2bc2a651d431495642ad5b2ec50c5f89ba42958528c331d6d2b45643b8439422fcb189b0a2976484c58ab0bf136a9890ac617e31ca32b422417a4daa615a26d371432fc3366196b1942acc72c42742fc56855962a996b15917e2b2a9a862aa54d374ad250559171375acad84f97a11263851ca330c5daa606394655875186c882ad9126e514639171864381c4b697926e559630b156c51c6190e162b391760c2a6ad8bb2fc0c713e5188b97e50d532d62d69ba5602654331cb6979574a49772ca27c8b9452529085ac224ab0bd162c28c3a92a1850d4517a5bc94ab658ca98bf8ada865bca997e24260d79183242b682ad4359c10e524a28c3252c88a495b2fd5548cd1)
(k 8 19 0xa4a46b6847cad04395b15e2f495852956518918ab18e5156b1794741b43c986a882bd8514a5e5530ab2428b8a396f15a28e2c4ab1862ec2ea334a317ea98484ad45c95a92688a4ab2058847c7916f524a311e15a4a8a92acd150425216548424261a92549792aa504146a08a095256cc892128e8c8b291f153286a496256a9a1625ac2acb39490d10d126c1365ead6232c585884f91e5daa6a09330bf08f33416b54ca29910ab62ca30b591954ccd1494cc5f9a229231c31d1928a50454cab2c42ad5951c0a35254345c5c4344344cd28623d531565ac619594ac2e6316a380a32ac9b8ad5044c95e56451ca10a15356b09945d4348525)))
(br 145
(br 116
(k 6 13 0x31d4323a08750d5529a4ccb19164f426ca489318e2f25bd434ec324538c54a44a54f0a0a224ccb182d51114a4a451aaa59c4d93909f4856b)
(k 9 26 0x9d8524ab03d9222ac4e8af2b58b0d11892b5451491492a57d17d0a331c990639325b40c765cadaee5753b2820bb932314b495b525470628caa28a48ada76a185f49b2b636d3d0b2b165c4b49671b91454f55b15b50c6d9469c82b44e42645595ac08c5056b165153b2faa1ad6909550af0c73162422655b0bf0a39569095a0bf121514ad19a9d82c4d12d221466aa6a4813d324a08a52aa9d96517d2da595492b42b4a31796142b45197e18e324a493917e2645195212110e3b828e51956578a29165bc162519420589562426195a2945f8cd4ecd150c5949e9b253d1d11d4d4021a8659cd116a65c4d88918a18e9e87b19123d3929e19a0409a24d462a723164e46d90a1b6c98294d126444946316bfa9204f9320869c8691b6272549462d55114350430ca13120f619a4499209e99233452932314a7955282285751b29680c318aa2a860af2b57d064ab6514b5a72908529b21b29a955534054946628bbaaa5153d34662c9993b2a614214a4e450890a9ead955534d389c94f2aa62c9d8db64c23c2726495a4ecaaaea302b5a520ea45c1515ac4798114115a5f5212a412d28a628b12a5916a413a5f8558bf61410eadace0b698e62a4214a58ad216f59c90a720892a64e4c50f24844e8579652d57905a8a90fa5f85895aaa8a285e8c70a2aba58b062ba4b54127218e322a2a4228a4e5550ab15e294d3aa62d6b3821c2146b514a98c318e5f9a21362ac5f88f2522ee5942b64289314e04b2a4712a65f8ad8bf28d450ad04595a5f8a50a28b156ca385faa617e549872c633eb49a22f49d15d15515294ace15a3160c521ca92f22764e97ea88314bf0aab522ca5558b59c56d454e410a315451361425e95d0894e44caea16218ab38a981ac655146397e2b4b50ad15b344628b515b18a61cba96d2ca5fca1a8a08f26c23d3b31c28e56c4e56528a2645698a4a4618c704c9125a95690a9236d11))
(br 82
(br 116
(k 8 21 0x2d44f8a38cd26c26cbb15a09495aa494513a22409d1f23257827cb51164785d93b26647ca194f2925149e9252424a42eccd1451765789095a102274b15342fe5a8b10b11ac68b2604896b116bb8d12a2948554a9444c998a17619a23a62ae60a6888890a726c292315112b426c4e96222254c9b8c53442ed3d0a94642ed215a413e508b108f4445792527a4749097d15a2046689e86b314274a194f13e474b79250ca2d24092127a5d850cad16229e27c588af11e8e82ec39952534c50c53349e83285d95e908a48a4aa6222a18b129e4f4b5514524514c510a3444e8d94a585)
(k 9 22 0x15b28c1371434ac4d9861b25595a1562b5470a495a8b84dc4dd852b45b4d15ac4eca38ce06194722e5689527a33418e56962a18f616950c30ca11524789e97d3164dc99484156a484c99a2d6156a08d62d222c514ab055ad22a431d492b21168b8994845a5931455344dcbb50c5352b1474cc2825e85655331c8e9b292851c4f9a230c62d170f622c5d92b02ad49256364d150c9d94d4b4365290545470cd266504a382f54d4b42c4274a319a2d63448f6141acab54c5042c466a9a95921494bb95b17d4ed191250505192921626287b0a32d65f8ad24c4a54714545c2a46c8b111e4f85f8ad5cc0ce1ecbf14117ecd88b9621b22192d11e2d6519360bf27c56c538b118e23c5186f26d8b0aa96a15a3c8515172c4629760ad1423c88f31618a3446b29a55aa60a397e60d5b06b0bf2ec9306b30c458909561535a4619a21911530c72fc53521495691b21a2ad8688a397eb6ad603d97eb48ab08524256856b265cd170564a91456246352116ab594914922e5bc549470c554cbb0518a697e2c55356c2846885785698e908c52922d4ab0ad3658550c344ba89915914e364568f214635830ca918e28431c992fc15a16a51ab2558a093721c31c545532ba364b10c3316908a192d3168ba5610e0b51e45488f25a8c8ad0af3440965484d8bb2844c850926232284aa8f610e628ad2fc21c6289d0790309425f88f2d4568d96441a21422b43288ea295518a2444e8d92320ce464aa96a1452a4488ad29a46462912588448d297704889ba522092b30ccc8bb28a13c5f85093229a2562d24492262ada2d2548314990c50f250a921492b44496218e6c85248b1362ac31c5f8e611e448ca9322b4d10ab2d5214ed11))
(br 68
(br 180
(k 8 23 0x4d9472664a4c18c31413360c9334e9141364282cd94726e47c74a22192524494d13763645891126e9c868866d254e5350e919a8c853cd14a40f6428589322b44786194655aa60baa5a688ad3162a69c93d1530c8b163c9814941864aa423168ba8631630c4d9160cd28a4e4c19d31395e5251194dc4dcc50ac8c1a8a5345bd9f33a5e41f4acb22888a2aba324668d9272a19330ac922142438af14526c45d3929e464e906349330624aa69472ba254ba97350d211372724cd3511126e94ad60ab28a4f496a861110a32acd10b2a22a487b14924c648d90c522294888a32a9ab615a25a2546693d5d4242b585691e324968d119a264c50c912d3144a9d212a162748cd4640c55249e937484a1aca07b2fc21474962564bc85f8e926e688cd1375049c8568bf18aa48c927aa2862cad4d4242888ac8d12228fa529d8db)
(k 9 21 0x5242dab2a32252b584398a232d289f4e49909f09f2765785e8f618c2bcab0b116a314571491bc17e2c45aa76143594949490b15dcc50c527c8c90e88854d93252344628c993e11e17a3da221754e56b27a0ee27ca313955c2924449ea764389092d12121c484c72faa186888728666a8e07b27c2fc5248c957484509430a115c9e8954ecad1b62324ec4ec5ac539d228c832c61ec3a4a4863a423649e862a5aa183a53b66c3246c9192724ec145314b6a862869da22559292660d926416aa4a225ac9e9252661527493613b24a2fc4ed110933a49b3062763a5431163989d888ad62223e8a1049a424789e9211624449f09ba2231ca282a56b29e9c90e22e518ad4ac2322325896518a9d84c8c728aa393d14950c51ca316d54c56ab60a354c604cb93e15cd388709b63c56d831432b6a38565112724a46c8ac95a12551d212323a56b1532864cd170ad11116224274afa222558bea321d2cc84caca16d60447aa64d45652d12d4dc2a4749791424dc60cad26aa2a765782d64dd451454e4ac975444232888c52d49e93506396505195a53d452a5211212b2272bc93d26a2b28c9452c44652d16b4a42d65f495a424cca992d4945144289292910a23e4ac428f223e4a8b12b4c930c4ac29c494993249d862a521363249d9d22c424292a3266a9a0bd2b41469689ca52324c51a208727688a3236c91))
(k 9 22 0x25a02c4b54ec1f5532ce8c8b3895a8692a222a65f8cd12a1526293d09b9425a4b3925286604ae92d19aa484ec7d125514968cd50414e142478b498a26c8ca2215218a61a825188889597d495210a9a4a6c9291922761765149b0b56ec26c7d0bba763365890e24a6685042059b28a2549b2861765144189d2bc4393e29e464439921ac26c8b04f8a92bc2325a93610e638d90af3142524949f33422cc95ace9153088aa6334748ad266186444832ec43830d21125056a42618c92ec438cd1494b46c82b5bb3a543058976458a98ad08f4945588f9861927497728e4d82fc6489095e364ad0d628654c8f04e8d950c9a858a424a42bd53284484950bb0d68c8192a1ade51c87139242668cf96f26c325335ac054aaaa484a8c947cad1b2222554a10c74f42a40b120d7537654d390ad48466a322da28a888bd192334aa8d927aa188fa6a1194452d0951522ec26cb13a53b02422c44ec5892a162558b2a8e4c84c97e8c84ca7a9c8a109c89c992274810a492954d5111d2c46c818e8c8a6a924dc9ea762ac4ed1d1375ac4fa4227615e8c89f55c1472bd2150c2ac23a9c9552529d922568428a91552c42ce2a68caaa15a5f8a29425d4bd0a10af3065642e8731592442bc7924256976888db56c7b))))))
(br 136
(br 77
(k 9 30 0x28e194b51322843d92312e294568911b2344494bb3a45198305a9d2b385499e256524929311a233c5e8c12b64385a829ca52ba11e8a94d052a92494488972ec6c85292b2b414a369864c425a5d8d9344e91314bc5f8989822f4588db54c11f2d46c85a836a9a2b44548d0f616a23ca50caa993114d344e919e304438a317a2fc6d8b162c2e67495524a5240932d4a4ad22bd3b0a6ad233ca39310b547c4ed5917e5cc1892f1cc052a764c51f19e7492d2aa5b44ec67a922845e856a4a304650af262b58db08f56c3a5235145145352325e51ca89392765cc1b49095b2e6a491f25a4652906088c99e2d4ba88ca462143a4a54ec33c3a5732da4b4aa8a99764c433d6b2b636c91a8a2ee58c9589292b2329d849aa61ec5e9172ca33c619235342bc3784486d23247ca29211422b49896a14a5d9291821ec5e8c319e2fd471254bc0b1365312565cc9696923e465392924e81ec23c9349497923262638454448a51224c40c4449472aa2ecb59315142ecb13a42ec529a21532ec9d0bb4a42a4af17e2f46c8c11531b221c978a318215a6191e31c810c103887eac88f15a36c3d88712b4842996b2ac04321c672a627c6d8ab06da762989d91e30c6787b2d69b94b)
(br 97
(k 9 30 0x4496a2929583d92b4b42945884f8912ae08753427c890895ad69047d6913f4b45733c5295214a47868a420da23c4f84794a2b4b54dc4dc27c15c3595d23cb5194122214aa952194528a32424091508aad24dc5685b2a2352b785380d15a43b47cae96d1674dca4b765aca885496914a33d4319351d3b033c5388f912b486506527e544b114a9d89d96f6ed730b98cad585389624a59caa94926e4c4b4844a2aa5850d692da59c9b853a962b4b987b60c22c2b49116a27c47860d375cc2a20ee4595a258369a25da8a24221433c8f8a55149894d2aa29a96850d214552905195a1ac5385692228628a2c4224a920c224a72aa1944fc8d10e9d88b0894ac10a2bc159122444584494629d6b0890f647828ca588b25648489262688568418568aa244a90ad23cb531c6d88f83785608e15c0daa58ee1a26386712c2d84482a491256544c712b1dc6b0548c7224398f611229433815a3e1dd3b0a122a4c43d82d52b28a1eca51a222a5691e0419675a4a180a922569047295bb5bc8c9974ecd195e09da8a4b4890892962954d262454cd86b29c5bc47d152964f84788a94222a4f89116a5d828c4799108f2d46b2de0ee258bb14e2d25785d93e1124c49b8b552d6b1b6a98c124656c4e8ab)
(br 87
(k 8 26 0x16a29825c508b113e1423b8c511e7497628c264234244ad232258b51125391f0588a511a2245a8c72d625b060ad2ec8c8d13063184945d93152c4f99b125176b59430b6a3828a5697619715c8911e112514c517a5ac7b17e21c0b4a864dcad1060cc3c8b117e464bb13e16c4392618a34416c3988f0e92b49c87510e51c8917a2640e611a28abb9531624845f82724c43912b482d4629191cc2f827013b164985391e316a38570c51a211c5f90e0763194a3169f8024d4d31c8fb1650c5d9d2285bf17e4e4b58f60ee1d221c2591205b14d112259d21124288f14d4646d00d89323e5ac9c98e3d8d117e2f43a45691918a2fca51764182a4c51452d414a7493a3445f84e9622329493714c4ba7616a8b9230d656c558db)
(br 95
(k 5 17 0xe26c8b12de2844c84ecd927413a6c9822049b90e2b425d5314a31c5187b)
(br 98
(k 8 29 0xe914c22c710f625c638511911124acb8863ab216c31d410d227cb292f4b44b48f1464a4a91420b15143090a2f4558748638569730eea28a10a217ca92b625d1d15529413b24c6d88b19e0ee4f9521944789714228c2043294e2f4558688812941410f666c4f95323a548db2962ec429d24bcb98e62b43e9290d2b481525aca194b2b63b83692d1629584fae62ac8715a11e52aa215526e29c9f9d231c2246387324617c8e8532a44fd7309f23c3b8811565a808ac28a9067aa29b9815b45a95b23e0ee92889262504aa96502945107a2d4919372967482f0e21233a467897146284448b52e24a4528ca65c36c5882f0e256a8a24611249497829252b488d14226e5a96528256caaaea4ac27e0eeb495926e0ee989d21943a52b25e969223049c921)
(k 9 26 0x2d54513a58823cb51b622c4e9521ec4682c44c4992242762824691214c8c84b058ab29595212b2c42c46b0a92342c4993444598e7486893e0b518e9588b0f652cad9461f40f6a088f33c27604b4ec4c98e25cd111e2d43d89f2b66c86c9560fa11a688a918e2c45192b30415c9794116251c8c87725627cbd1250d12ec25c5145889722a5d9233a4264678e61d24ac2649189722a28cd131c5aa3a0a3194045a8a589a22744f88f16a1d2518cf18243892847a6e2048a9761cc6906d9d22a43b92b0ca2645585a9b21763645aa3a10e398a29a224a6092918e538328a29252b41945685898ec286ca622aa5e8928ee24a9582f4494a715a6c8a30db2a4589124645a861469ccf2ce47c98a8a494ba85687b12e5492311228a23c514968cf2141b46513225a3a8589b22344e8a295a6389f88d13e5dc9196a7492209d07125c4f87b1465886898e22c194cf0c711230431d2b0c156ca584b116538638e92a4304479561d25d858a3215511e112a9845854d3b4645d8e613e9584fa6e748959375243a4652625a8688978d1224bd0c118e0c733c499590934bd3b2b60b25594b116039902464e925e2c49b89715659423a399165d8bd1465694a0a384591e2b229a52a6e08a489210871622249d2d4244a9102749290e91f40fa2449096516a5d95a03e9d22b4bb2522744399e344a28ab1822f4a1))))))
(br 139
(k 7 24 0xbf344dd2623348a8b11920baaa68c858931494a18b4a2a27624a4d94b2862a6398ab12517e54c5d8bd23a2944893a334a892d344a6881252324909321550b21f462a722a44e8b526a50c8e94d1924a4a892122a5684cd2924a4b426c4b41f5692aa9d8b52e648c629332529c89ca9a53c9593d1331b64949c8acaa658c95a620bf4ccdf9ab27a24a98894b061dc678bb14ea19211332528a9824bc748a3)
(br 140
(k 8 29 0x1224c97a4ec28d3913923c04793612a9c9ba594529322244eca086ea72276c295736a5489c9312c4b505b0c71620912645888114633c4496a2743a8d14e4668a55d40995d4dd1a23342f42f42f4992765d5512629789225e25a0b29caf247cb393111e2982a49c9322746688f05184785ea72204a68a32624c91f3741229c93133cb51744ec52c9d847ab630aa38a396b28d2f14b4a44e55713b62c23c51ade4dca98ce2c651cada2a0bd09196a9c897a761314e54d12d1470d65e95b52cdd19a10e10e5195719a1f44bc9514a534b11c411f2a4dd14a4545e88f1ec1321529193b1a214a1322ce5f95227c5a93108723c13e68848967262345512f4244c34bcdd19a2c48513b12a55cac8aca9a6542a436c5492229a4e951242b284c92f2d41754ec959334e51f0854545287d2b4aa84ed2d12d58c306565472c6a889d8c0ace2445589dac6276ba8a327a5ad391b61368a92b26652caaa4a324508e9)
(br 138
(k 6 14 0xaa8a4841860ad698a4a2b4b189993162c5595b24652ca09290d11294bc4a54114628e28451cd11292b4bf9631292b2a098229218228d2915a4c8688992c420c51cd14c543)
(br 142
(k 8 21 0x2ea574a889d2b4d111e4bc3d8850a292d19a2954325e949211920639a22525f8b51532ec3d88515526a21ca787311e50a5e1425548f94337450c5a93b0bc8a28fa2d467a7237452a42554276dd8dd1e4505ad1731ba4fd9f17916a23c5ccaa8dd50c50c2aad628a2eb2260c1264d8b51620ba5d94307b5ac48d2129e9783e83ea861cc9197e5689d85586516b1769e8a9ab2b489e9534fc26cbf1691360ea5d93b4bc4ec978329762accf494d90544dd50c928d1272518e9)
(k 9 29 0x29a548ad26a5cc28ea08992945045cce918250cada8a28ad78a2826cc1504ab024a6394f5ac31ca50529825589294517627c7d0ab28a4da8236cad89d28e6bd8b060ae629a5ccac8a0a7a59d850ab6bcad97526a314a7a520e9256a2897ae618e4942985d0e21ec4c88f146558a08a09560ab5052529e36c494cf1734d4a3b1612a4f4b9a5227aadb4a141294609351021564794f2b651c282b69672722249e9930955346295b26a53d290ad33c4e89484392550421ccf35e64c2954d2b653da71730db4f4b593325618e33d25147274a795b6659b1731b650c2e6a4852a8653d2914933c608a089294725e3a45a94a14a504c1145535a70a4a822ce94b3205295a3a418e52982a08db14d2565d57713a4d45052928e6bcc9b1656d9117314162c2d4a512933c4a49d2b651587051cbb156b986559b4bc6d96b2c64ec524cf1495344ec5585598236c2fccf25e51c4ea4a16a5cc2e65d94a147282528c31225685099e2fc44a864cc9595b5f42ae1ecba9430931b61ecad1d29d89daee30cb58cf4dc9f8dd2d252c2c4a094b12a4f42c49e8305252b652c4a9a2568504b128615524a6092b162ac82ad294f4d90494c1256254d90d94f4b3975162335350344b14eca08c327e33ca384aa520b14ec67947252504b9a6a2529e89b2563353914d24a13633ca69824cca58c32764e5210c11b2968db04e48b1b6c585557315a252a68b124265c9e92552c6889b2b64aca309b09b4a4be96925a4ac9b88b27674a3e09b2a604dac6a98c928e9293325652c9c8db47c54c9992b296428929465ac484e92864bd31021d9515669ccc95b18e0a1274558c730427260ad619c9b9451452ce1362c96b18a284ad4844e44dc524c5a9ac99a71315ac62a52214ba809b364c12d69496f192314a28c71627488f14628e58cb294f18e5152f2864b523))))))))
(br 109
(k 1 0 0x0)
(br 112
(br 116
(k 7 20 0x9d1b51f474a3a5643cb89671525249f8bb828e52d5532253ca493f4a52d2a24c51713714d2752104ba2e48413a4844b52945cae94529ca49374f452890917145465250b54d4494a293525a23e8e94712e5449e8bb3344d4d5)
(br 134
(br 108
(k 5 11 0x14929c1265388785393e1ed2f09da92618b92be6093505390627c3695f2b41bc5887712921cd5)
(br 148
(br 106
(k 6 11 0x284ad0a9554b1ad24cc2b45092f17e8781424a82aaa494e548c12dc58822d512fc5e92214224c9f84992f1122ce87952304c3)
(br 151
(k 9 18 0xa75bcad90f2aa2b64a89f887859aaa3255b12a9d84ab4621e6e8d498d23a5554905bc751bc4096b1ba1345089514acd82dc4f91d28c5350f0b74cc5a5af05d66c1e56121460c568972d62dd170c912214b2dd3314a13a2ec8f13315aaa80ca568dd2bc554bd0ad17acd82b58d28413a538951766482cd5b27a29c5da3ab482b69d995574aaa1e08914a254538c910eae8448b12142b4649422f4a32a4286a585285a5910a56114b2e4a789e8baab614e56c4910a16e30a2488550c56c224b715a5242dc2e94e15a358bf244214b105489eade56cb313d11229d691692146e94f28d550910ad2cc6e86d6a428c5c8dd0af2b453b360dd5a414a578bf2b4d88368d106d28427c5b1ba5b8578a715acd97627611e0b74ecac8bb14a21c9f34659d5b1ba5a50f4b42c41662e4648a711a3a82cc3489727eba92a9d8b9aaa3742866495a292528bb0c90ea11e0ea6491a0ea5b8dd0a6aaa43c5d8a716e5286495b1662ec16e4e97212a29463cb2aaa3248913e29cad2bc21c0c6aa89f2dc6e852b7a2e66482dd752ca4e8224871ec2dc6e95b69411e688a51ba5d82dc578bf34656dbf0ea568a30ad2c4bd48417e328538a51724e8dd056d8116b292ba8ada9a8785885392a524910a4a1e368998dd0ad244bb12d21eb490a05393a328391ba25a568538dd17e2b4850df90a8e86d1a42aa4b4b71622ec43cad089374bd0b3324c1)
(k 8 18 0x53853aaa09f2c4d1a1e0f2478ad96e23aa4829d552cc524bf16510a6e82c4770224ad2bc4889e97a5b8c096530c27d3f15b5242ea879332425a49a955040a422aa15e2dc5196f2544285b9375a5651425693a1462dc2b4bd0af1332dc5e93a48551027c6483b94eb2abe1ba5e96b0aa9662e4538b130210a8791d17e12121e1b56517e2749315f21ea496e16529c56849a1e2f4c33054d0bb95e45c648ad8a70b1986c6845ca92e6b485793aa88578bf4b42549f0a717e9d9330564b5986a8856a5a63c2953b054ad24fc5fa2e5184fc5f95a29ca48568bf4ed210ad14a10eb484a89109f5a49d09693e4ecc785256f31ebb854a2e5346e9335544c4aab5215a2f4a48255775549d95b48427c2ea90a9a2dead91747453cad8aaad26496e08f0a31dc5288b09d92a2c49f29c9f89fa2e14e2dd6929e1b46e85197229a5f8bb8bf4cc55427a4a94e2952130543)))
(br 153
(k 9 19 0xaf8bf11d4956105a4c10af274594a724aaf9495349f2ae172a1806d3254d14d54413d534aaa42b4866a321775d4aa9455851d30629e0b097755d6910f2e45dca909d3755105fac2a29494d404f92659d5b29aaf9212924c525055d4d1515dc8c8aaac28e82551d6044757311d2f45292529260809d5142fccd2a22ea90a3a294c1aeea196e0cd5bcaf84889d09091213e6496156c62464a7a15a5c955292a68a69ba242292a895d0dd5542cab09512baa68ad8a8949214aa88cb422546e8538dd2a2a6aea242584a505b90f13e1555e4bf16637561514c10b2ab614e2f25f8af5243345f866ab6b08adb5e2ba29c2dc5f8bd304b314b15d304a28ad2f21925bcc495d5854d0c1375254ec2c4d51770a293a2aa668dd5d42849e85392253c710dd534335250913543344e90a2aa354878c92a43544e83490f19207c368d5224a793d17a608214c10a72ba2a44d044aaa668d0ae21251ba668d504d16654b1a171555752c42a4a28cd17e10a6097613e2b44b85b8ad2b6374bb0bf0bd1ba4945697644852492ace1762f22f48917e3248b1ba6681c4a68c90c65389f15a374c108799a2b4aa814e66ab69289f1891255e4c129a4749a9620cd1922b4b728a27c5f85a4cd19227c5f8dd1aa2b4690912845e8af1765985986495b2b427ca70ad166608428598d210a448348524692cc27c852ceb78b497a2bc2cab785d8fa5084488b50c29cad2dc9d58415a29cbb96e354284a50a53245242b6aeaea143625552ca15ad79a127416e6697631e1652aa4eaba2e6d084f9760a563c810cd2e248ad216e2fc539828c82b43489d4ec37416207c690338d22b8dd4ec27655469274b70690fc2fc4d0a70aa9671a2568dd13c5989f0a914a374b12bc2745b8ad2f42b459caf1ba2ccbb05e8dd2dc538bf12a294c14852f)
(br 158
(k 9 20 0x27614a0572b5172bc27e29c2ecaf45c970ad22e4f85390e0892bc2bc9f98f29c9d89730c15a8b8f615a27c8f03dab68e85086184a94614223cb311d19227c56cc34ec25a6195a538568a12ec28cbd05849d56c1754515b50c4a830ca91921124094e043ab630d3f2e62b65d9830ad90e5991e16623d3b0cd052961554988529925248e82b93e4d49d0d117a2cc29c89244a32bc2bc2b49a8a515e5382bca327cb14bc276242a194e1ac4983b1761342f9490f60a14bca32fc47411917e9da421429a95a4bd4d04aa7611909f0555847714a9d9570c30baa42584488a1a8a55c2b4834ec2864a99a4994e0951bc589612920ad15725420ca529c2549d24c194b30770a72952d0a72fd1716914a14a8ca5e12a524bd3042542bccf95f56c609372922c21222d87515b2de5e89695a2aa5784a8218ea5085095b3252f0b312a8b84a9370ee15b4bca12923046b05717e106186608b2aaeb789693e18627d5f061a765255914919a08b25a554a51524c45b192152274a115a9794e06091e53c5f85393ea182765692b2755715757cac9260a52a255431e9094e9d9695341692f24e8ab95b2c2bb8539865255115b33413a508af4bd350b316125e12f5146501c557514ad15b55413eada86534538c12742b4538ab8a70b356c430518bf304369262420c94848c94e5454d14d14e3585d460a329792a2a258453a6a1666442b456d895dc4bca70a70a71e56103dab6a184b9263aa3a02daaa15e312aaa5a2852f04a95113ac695a4ac61451955185245170b3474294c129a12245c15ac4aa25344bd611794749895909523a9594955c27c2a51d0635245794348414955d514d4b10abad20be16515250ab623c2b2449a213e2a4a70a15252f05ea5e2caada621654bcc1036a5e29466a6a0b4a969aa9a1213445694d474bb2dc2dc49963030ca94745a4cd2565096516255cd5)
(k 9 21 0x1870c31591ba4890f17214654a6a2b4a6859a3a928244a74ec28c42aae15b1ba9d8ad17e21c2b49f14d30d430538aaa7e27e36a4a5dc87957066a4a24cab89526a98a2e126534ad8b30cd087a9a4a949242614535651851d443d5514d1b756d57056c6f55c5f8aa92a2de669669d93102fd3b2445cc3353112e2b5574d44d4aa8a125a928c284318712a9894345c2765492d15b55cdd2dc0b72cc25c4314929c524570ad24d171575e42b4aa85f92a2f2908538ad2153b09553422ea485492a1e442a3a608c689102a4932dcb2a6a55c5094d3541574c4598dd2d25dd3504496e30c56921534a18c11491522e51d0668a1982538a58832dc17ea1a9210a5c855d3112204997e4286719a368449662d6684c11312dd2508516e1125682356b14e5fac28b8374688a72dc4f88d0e21511ba5b90f2ba4854d0b12b42dc4f97730ca182b4668a72dd1d02dd6b3068e98211e2b4538344548439225e89d2ba334609492dc33427426a56ace6199b30610e5981993e5783683356909d29c60a7e2868789114d292b38538d11ba4f90a2865245653f1721222a4a70ad08923c379162928786893e09f29cb34b52f56cbb)))))
(br 108
(k 5 9 0x22e4845c856a6a2845385693b26221c8b94725e4a4b5)
(br 140
(br 106
(k 4 7 0x29228a8e84bccd1493044754515a5e96b)
(br 102
(k 8 20 0x8e89e94e8b8c129a22e2cd3b2b606094e9d93915e23a56895aae8f8b784ec4ed2b12b2245e8d12dca08c30a724d4705da8ead89588e8534b751d450a717a2cd610959215346095a2422dd390bd30d1f1471761326889517a4852f23c4ed331622662f459804aa8e4ccb75249f8a3a765989310a2aa4cd2b097a7a4cc8f9473442722154713d555175bc56ca6845c9d8a3a5e5989712b22e53ade528a6868817a4896e5994a0711a2528ea25630456b1647417a524b313b4ac55d1714d345550c10ad29aaa933255a501d42c4b30d12942cd1d4f46cc4bcd156c4f53f5bc8faea23e2942dc2aaa4a8e2bcb327e3062ea5a4b894729e346c289ca922953d06f5742952d0312ed171390af282aa94d093294ae9334842dc9697abe85b84ed2b29c8e8bd08f93d4ec575472cc6889d8b727a4745996b2bc13d29cbf90f55d175149d)
(br 142
(k 8 18 0x514b895d25a5688fa561335945d86188f93aa58b109e9620ab90f13e3b93a4b4a71762964f458aca097a5a5685c8a72152945cc1060c9786d23e5c93d305492b611e04094e3792f08ba7a2b65852f0c6a92515292665b84a8c147c478a48951822d25693e11f52d2b0ad2bc9d2cc176a28b10ea25423c8b84f84ca5e5985794628a5544aa9a4e9a214e2ec11f1b458a9a95829d2b0bf24c9e98f2664a458982133286bb8871294bcb58be0b7304254a48b30949669e89e8be538608da13a588bb45c4ac8bae228e04994ea398213a3688b96229a5d860a66ae85385093e4ed5b0b59662c47b09d04a4b71291844385895ea6849a7610e979171b4d12d412d4bc5345dc9793d2744bcbb2dc2dcb3524928b594b0a796ea3897a662542cca33062fc274b10af01a96e13a3884e90a1425d8ad4bc5f8934a55d0bb16e494a3a2e16215a9490f23e2dc1292dc9991f2cc9530447c5894d4acbd)
(k 9 22 0x27e45cb515ab4845cc14bc305570da95b62459b1a28e1470598e24e8b52dc5881c49d2bc5fa5e50c56aba1891824e8b515ac597d24222e2ec2aa9493b50ca4a8a0af5bc45c45d4708516e9794e28a5d8508af2c445cb909f5841469785289e8bf17260a2e50c274588b712f4fcd116118223cb34a44eca395d1761434a53f0bf025d292c4d1176165274948b72ccb0a5e13f041a52aa9832ae594b0894a9e4eca5a5e51c2c44f52f2c25b85bd3d2c29ca2e1622fd2b2b428e97828c598a4a1e21e44858a8e2aa56cad4bc51c9304ea5e1552255b09eb12a48b1ac21a24996e948a1aae08f035ab656a5e5d84b8b1051d174a44e94311e2ec9f16e6097a47d2d0478a331623e609215a4ad828e16a2c4b706d5252912f28e23ca294a274619a2060a9259cd1a5259458c5d84a4a512f2d4d685a94652d5d0c2a525ad671620b74a4a29a2ad8a4a3e176b897a1862d65d96f16651d3f27616295a5a5054d0b32422f423c4e4634b096a4b4a7052a5645cae9415144fc8b95a10f23cbd51c4fc2722b49f28e30c9fa8a9e827e8b8b312aa39212c41492e53b4cd25))))
(br 135
(k 7 18 0x3249b8a52aa5f45c82e51f276a69792ca4e497a6a25e25e45cbc88f982a28b1afa294b28a8a6e9295b1ba07b179484a4aa245c5388b8b92c2524c11514cc5351f0b496e4bd351a28e8ba8a48b90ad2fc4f8bd3046893551c1723044bd17272292185524a79832d690a9a8e88914a15a6a96705d97a9a9311ba34529)
(k 9 26 0x45c0af2924e8dd3353909d15aa18274a713e2fc589824dd3d25e534ad93314929616e2925496116652ca717217e52c9304aaae18614e548b35242a4bd14928a1352a4b747d3d0a90b49429aa5e57430416a398cd0b095a408a100a3152378ee4a92f1392864bcad3045093a16a5c94e0254389824bca715e2849d17c3042b42e4c112a2046bcb529c2745f24c68c6d0ad1ec25428c5144e44c92a538bd0a716e13a9d8bd4bc20cad09d3053d17259a2e1420b712f4f549354354ad0ad5e42545253d5942bcd10d51175bc578bf14e3982742f4ad12a8b92129a5c827a4f8c11724e8608a755ca18bf51c25454ab647c9b9624cd1d0ad04e89c8a1982146b097217a14e5c8b32d517025cb745ca10a927a45c274b90da1ec13a6089f25c304615611aa5984eab611750c354a124c35445cc12c4a6a9214e08512660aaa4dcad94d0c1025ca29268b94e6049d8a14f411729c5caaa56c9b99127a4e8b4af20b2484b11172cc0c145cb12f4554b0aba5682dcb33451d0d14d42cd1f1ba9480952b543172374bd11e264518274514a72fe5acb2a2e6692f29a44813e9e82b4a71cc6ea2e594ad88f26e26a1aa1629a88f29aa893728a5749596504ac5ba922cc5e92f3549b91f4f51d0c2972a38539124cd2502924ea7a1322cc25cad05697e60a3a2942645b96a23a27aa497f2f451c474ad27a2425ba6a04bad253cad1324e468859a92968644972423049a8a517a182428b729294830429c22c5f8af25cad09915e59a3a2d4529723741ba50c8e92f16e5853d2de5440ad1ba9e93f514b792d2c251c652ca2425ca4a8b88f23e5d80d1a7a5e44f59d2cab5a8a2e4588dd45c15155d172ca9a94d2b64cd31))))))
(br 110
(k 1 0 0x0)
(br 134
(k 1 0 0x0)
(br 95
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 116
(br 135
(br 93
(k 8 24 0x52847a4a628438a888f15a8c93d35422a222504c52ce53c9b81451515a4dc4995d2825e4b788a96e1366784c89f2151d0ad22a4a88aa4a26e24c454992d42d4b104f94f26c438b7294a9252a48a692902a64d9732d2889495446c8648a48af149276648a12fa538990458d28887b1111824f8458a71ad1502a6648b92745694e3b94108a99e6684da7aa189491e31e51c27d3b0f60772c266866b52465530cd14ab984095a0a2ae62e62655349409f26c5283b9722b51157446416aa99165dc3d881324584568cd5e51514124a5cc4547b4f51f03b99a5a498a6e26e45413e54d4329d1d03ba3a4a491840a821320ee539521525a85393d22c2ae94873246364953552113d059ca729247d2926e48488a622225a92d0a793714e948b10c544489097a621d46498516292825a0ee5142f99a4f8ad4a4c113d06291f0a094947c9499a48c9f304368b1474d1)
(br 157
(k 9 22 0x4542d55d14928a5394113a0b551428ac3a2a51d112725491927a2f202e645a8a2585b9325a4a715e6dc14edb97228a4f8d78cf54d154844f429d1d3444444f51d0b91168a8b531c12125e2c4b484b29c26c3b93e8a8485154f426d1d17c2ba5391923a4543b97f1233452d02789f33ccd1451532ba29490a3a1451620caae96b31c4a86798f14a45863b6e2d65bc9f0b513e33c52aa615a2225a8c118e2e45f4a525e16b5751d09f19ea9a428a8679153343148e9a22a62d218e88aba18ea088e9a2969060cf244ae8534b52ba968a9a222e4574a528a2526685aa421295744e8c117514a9095315218268a3a9b85384f911294608314a519aa68b514514547423c4db7616aa98b907765d1504f8773153908909f1712fa5a82944d94d514a9aba1362b43b8a72e51515d4a42dc4f88a99a5c43d88a99e305790a9a9aa084f9411169ea421020c298a478ad0de2c44745686527c484c1294294b716a0c523ccd13d224335693451f)
(br 181
(k 9 22 0x9295323a3544745086a98e4dd731152a44748513715a5cc16f54c67a8619eae98e23c29cae93e24a17228a4949194e6386291e4dd671528882952523a5bca18a194253ca89a214e16a90aae10e33cc2819ea9a6e554c294f232949151529682d415d50d15444b99392ae4749684745f53ca71734a51709492651c57862899a224b44c40b7a9a968be4e54f2e64cca3a2e22a9094e222266069cb945466a2e8889f17c28a538cd18a5bd2308b33c4845c9420484259a130a5bcb494e2fa22284a38cf54c22e54d112a44858f027c67b965140b5cc968d150c9b09b1a24dc638638cf20c22c8f04dac231d1709f11ea784d98328e364448431dc5b04898e18e0c122a2f8cf132294549061b251c2d44a9532e68a85698e33c6a94ea18a30a72dc22a1022e4b1252504a291d1aa538538d931d4f052a4a2ba6391e28e0c3a222645b87719e23a2dc638cf336508d550c98a2a23cab8d925290829d532c24a46694523a28c639a214f094a5a16a88a2e33ca71172a416a88a4223cb99362660c14742d4aea5a335294dc6b)
(br 197
(k 9 21 0x9d19e9292d27a3248c91523a48c3349e84a92345433d1d48411d29ca91924a4a393353c0a22e4a716a12d24a304771120d254c4aa2a0ee43829d43204b7933324454474455292225396211525a44457b5e1ecbbae610a4449294a25a2469e9730ae54cb793e8b8a182463ba9e648b12a65cc1629692523a3346d0a723a52847494a465cca898f2222949f14f22414e2052911a609a212322a494a192112326610296a2e4442e4a7945504a718f6acb788f5fc1253146092312919248caf92122e9e94e24645d3319e05c44085aaa657ca752453d3127a8b898a428a8cd59c222454515710a4aa6be92d2ba28aaf888a8e19ea0952324948678c916a1926693d252129335414843345a89e8a711126251d253144a4c125a0a529d1d3451f0a518a29294945123060a7aa193747414e639372ba2b45a8a2a3a8882ae9494e50ca8a5a47c4743d9552662f2444cf27245c988b523214a1366788913a928a4a5a54829464941494948c124627a0a55152922214a4485298226296894a4662856811e8f98a1825394a1b4638b716227a91a3a68829c8b91d50c9689e93159c478a193614e5491f0b111119247454d2908129e57d7323e5388891d33c478a798e1112d54352515050cc945450c539790a54954511f0514a711e8a8a54444f93926e5a891a7a4a4a0833d1513d29d1d4842d4638853548b)
(k 8 23 0x688be4f4494d9266454a715e1234f444422e53a92485150a727c494d92663c8cf0589590cf54c10a925f419e2bc48a92084b908a99e36433ca54842e424a539531e41bca513e8b8102578b110e8b93a13329cd150c246a491e01911922d4b8ace5bd1514a0a54555352458d191674f458d1d29c14e8a8a526227cbbae68b8102968a50c548c1a51d29cd112633c999214a423c2a43c86c91e4cd4912514515a3049f1925e4a08a095e9082a4d7a925384f9634a413e4944743891e5284a49f25a6085cd454c4d10909331165288a91d1e44e92933d1f)))))
(br 139
(k 8 18 0xa598f2fa5a5c9454b58cd094a9666c2962245aa2a0b13364dabe2624cc8b59c9694e1364a429c928cd116a187b27c48d6f053a8626ca3826d1524ad786b116286cf83789f5bcafb1622a2c64cc4d499ad650c3dacebf850c22a4dade5fc9695f29d7305ca2a22463844aa21725a85286395a2de5b82e45ba2a5a84da5a378b798a13a4949681262c42f31cb385f052906274810c714c27430d471623ba2a24a13a14a92912204a48b91972d4c52bc4942c57f08cafe49840abe6ac29217d155bc9f4ac27c57856461d6b454b48b99365c462b063353f4442c54f)
(br 136
(br 143
(br 149
(k 7 14 0x5645788927e25cae8528a88b523a628679870afa8230e64467ad25454d04991eae86299119e8e99ab08674cd2ba18a8e99116e25c1cc8954c3442bc62857aea668b52742742d461c34ac25bd7f0b10e22a4c38a68a19595a4833165f59115f195266b0a9205a9521862926293ed1aa619e1692744d56f13554c835cd15026a8a9163359115e504c385d16a2a4b9)
(br 93
(k 8 18 0x5a89d14c57c9b08958c3344e94554c8c80fab993f4dc38862aa629453839a4a4544fcb50a719aae85844d99a1865a945286a4b761362d4b104549f2d427c578b929415e4e8a713e8e85b89319e5684f8b509f5245399f3145342d4ad23a09b08130dbb132628538cf33e0b85a8d61722dca54d4a914d025c8f514cd13f1cc5c83e91229a5284593a0a52dc2d49f49424a4f9451dc22429c9b0ee5484d87514a2d29a87720433c5295a28a5cc2b46485396a1923b8d22e6be8c309a83357c9f17d5a515484125484a289916a6685a96e16a5684482f89d2c64cc548894c48e86d314d1)
(k 9 19 0x26a4740931b54d2625491509293508d344c514d2d424c514a53344d5150cd4a49f12e15257850c9f0588810e64faa64a45c89d0d124a2e654c40871172264a913a478974fc57c5cca09794fc9499e0b9a8a66867a2a13e15e8a96a9082d4a746428257824caf1122d4504cf1625484789898a2a6669432422a6948a99351355cd4527c2d424a5a83698a474a708f162275313448c8614b511216a3245ca6a0da66862a622426791d16e16a514266504cf12629c98a6a282449430a526aa99212a427c16a274a709f19a628c916e5284e91268854951286136a986491216aa487318a2c42a4b999e2925ba2a4586889884e96e35a8a9210b11744848f22c4485c8b115a678d6c584d8b505049f2a429a5695d2d53512e26a5785c89d2822d4618812f29f826c9f09b45462d2512e13667a423d8a685751529ab796125215a0af2146698a575450c516919a529220b7a2a4dcad2e65a8408a28b5066a82419b15fc2fe419932c6584c32f257457432227906b98a2861a9a92862866a8233d494fc20c6684fc4489d5cd252da29c3155f26e0b130a2b53f5a45e5491795c48caa614e1862da998a75a4ae9251151ec63cb08b933ca697d17524aa08c3a6e0b15042825fc83062889515252924f88e85b8c549466ad2125514a484d9726785745a4c55145291516930a928529222d2d895e9f8b985a91e0b713458ca74cc15a53aba11e29ca68b715e418c39721129b85ccc5495352a4136668a299e30a9293f11224a5a54d0b72da5dcae866a9a2bc504cf274274174cf11229cad0b92e205aaba4d4a75cc57c674c49911366155d18605aabaaf8c3655450b928abe8a2866ae65f46184e94ec3852ad28aa42089073112539362dc4e8538ae88f0ea1624ea4a152628ad2942951d00de6294a1d44e91e1dccd3453b)))
(br 149
(k 9 20 0x928890398931125685299a0b915228d911691cc9d45413a22a30c8f26e24c8b0be51c454a92d42e4568d126658823c3345714624d1527c2b44e8cd0a398624a2253307309d14c5c4479252244c8934542649b2a420422a6293a4f85a89d172152409625780694b44f98aa68628a386196a4cd4d0d6234b113309f3149d0b117c0c54b4b14fc4b931027cb553498a6a2665684ba3a0ac93a266299521066485f0991cc314b10af1923481423684e8a38af0b65cc9f90e4489f20c142438be13e1324691e5a862a3a23a0832d469029b666297215e0ae5a85c9322c45bc9988b4743589f2b411227cad0d623cc3454c712516a6c8998b90b91526192516216f2e431cc308f5dc9b8b169c2e28a83245c8621922e41f42e9361862e5717248b02e8ae5482e42965c9374cc8b28e2b5b30b918622cc76441a431d710be09b1a48111c294569120a50529862a4c50532b4314528528ad30c638d24783e8be4f84e814a6189b2b40365285a5152b4cd19222a0a330c5289d27c6384e9526284491d2dc8f6744942749698a18a5e45692d475191150c51122dc8b05b88a9254845799a32458b221422049d0ad2420c33141324082d89923cad3344e82056f2bc18a409624f84540d28a8b122c4293513ac8845ae25c8554ad2424d4a88c905acaa95e264ad4542744c85d0ea4d4a897215e225250ad15e13e8a98a6390618a2c4518b715122415ca08b791e186928a090251c14d152a416130ca099a225210cd0a92a22e97208921c474c30ad454c71accf)
(br 155
(k 8 16 0x458bb0c516f4a4112a89231292949894e1ec9f0d117699848d2108b3444851d25a1529a89193e1a24d4c50b90b931427c8e92230cc70b7a6a18f54d2d4a48f11d0948cd2ec3591e2c4418c732e5bc628b786b5ad3f0b51761dc4e8ad044a6a18b23c98a4a538c70d66c826a52456a8a26a9687b3145d8b10a713f09a8a74ec35ade464c52665489288514a418a88bb274132968b90b1494a485c9254d44ecc3092a768e98e0a885d9515849491e9f8176478a69a830c54a762ecad0ad17c22c6b33415aa8933484cf)
(k 9 22 0xb4852c9999ea294d1334c49189d1b213e31c11a2c43495a0b99974ed9111a48cc70ad18a4d82b46294a26c9f52412313e56a922955513a8a88a83495a1f42e5552d222a52894a9a15a628908589523449a97d514b504f88a96a3988f18e23431c9d0af1dc5cc8914d6144ccd113b11652c3149f08f13e6894a92831cb71291ec29230c928774ec5a88906f1150c3296448f6638548a516c252a589d2aa474a28a59263652105698e52d6b2bc2dc314c717c18e8a8a522c132a2825cad1221322ce61925514c716118e458b391227651453056ace225871250a299a9091d5c4cf12934433c2ba5c46c92914a162315491a2b78474ad09d3346299e9d8296bfa2a5449496f18e344930b722c9f0474474568b5515491721166789d2a44485a8b912525a4548e8a29252e420cc34ec33d6b09152c33c6b31c18e27c67a2a1dc04b2a463a2a23a9d89f1161acad08b2d42d43b8a54952112d28a25a4f9a2538408588b797217267867986638a91a221c2966793e296578c396e9f822a5793e474668a88d92ba45440933514a48b913a1b251c998a888aa8aa48a52a445828a8a94e15e2757f1454fd2112121c484970a291632a171525252d65049691528e4cc51499aba28a495212a410e2e65ad3f14e4a4335215149f08b22a0a51b49089127c6933c4b4a393324a68936a18478628628ad12cc72d622c091314aa95d18614b314b89552a65748331627652d2d0831dcc714aa185693614325a3789693e31cd10c747519))))
(br 138
(k 8 16 0x21c21d2d06194a2e4cf02e8732ec4d94b14d2be958a596b54c5245cd2f0a123c0f2a485d33c8b04d95e47c1d418ca714922d9116a36a4223e12115c8b4fc29627e1766188f94ec88668c317422c474844494f1dc28a5c81c56914254c4592b2bec793f2960b4a6ab69212b217612626a8fa8a14cb92a611697ae62da30cae9354b40a21dcbb13522c4d92d2a65380a6afa5628a999731690cd4ad5314e52c172a58b10734ac96a3a29a47424c8b2a24b4ac976a49520755244996d14e25c5248b0c315e3e857b161ec29e24c9995e15e4793f52cc7)
(br 150
(k 7 26 0x1762b49b94d3165245095d16b58419b1622ecb699eb78a72d653c1865049499e53cb194b5249fa3a3640bb4d529296c193d2a26a8b5023ccf19a4a8b514e0952ed3509516c504a90618c116a4a8a919e3584a8f609f935254a2a3a4d88eb1622d1f16e06789a8569863588328654c9fa5219e2d87d10eb58af0f662ca593b31c6889f029e5397912e2dd3518e21c6889f27e50d2948c8c925)
(k 9 24 0x5d89f11e5bca884fa7a22453491a6a062a6a8f8b912e27453832a3159b1768f8b72764aca50a52c414e478b4a8614aa78752568c941494638a484286793a55caf93d2d231d2b26a2921454ad411225486452b1526688fb0619e0c7976578c69424dca918e1232ed4909d116b98578515811cc1cd5729229a5a867a469e857852cc7039902a49574f42ec9ea6ac18544479762e4638b536428aa0828a67a821525aa561455047b1760bb5f57327a0c25449ea6a8fa4227a3645395114f0b3a828f9762d4121544a69765649791d12126ca90a923ea989ea9622c2ae5798e8c85780eaa4a5e31a13652d490c74f52326a15548c9eaae13d2d62ec4e9532822e9492bc142c094969c69d1f484a2a6629609d0e652d570a913d55d35292296978c893547c47cb5aa623ed393309993d24d234853105297626c1d49f93505749533c174c316231454822c8514247da71a71cd2b15d11f4d4a7b16256574c7045a6a5da3a0a54656b04ac8b4753d5bcd512309514f09322c0d653c9131c31c29c2e5210b131c8b33c33c638b61164dc64463a6ab793f15eb587b06692a15e12a2d657b224dd2112e26a1263648f09526a22c9b8c5112438da53c5044583b33c53859c951452e41a48b0af19e564ad14e2669a93d52419a9a85f1162742b431eb995e908890af29c5cca0a5e31857853a9e3b89097326a9f9760e219125463ca7116335210822c450867867a42918578ee2d6a093f26cd50cd85396a6444bae619116a3544eae65d86193d4dc458cd47c0bb1746195713f2e6578578618623b84d8c7ad6238c71552d639a428e891a760a547c618d518e1763444596a4ec8ea3252d29))))))
(k 1 0 0x0))))))))))
(br 157
(br 111
(br 110
(k 9 23 0x22a1412b4344b518a08b9624f4930ad0a09625440d21d98b27c48926444879a2314504cf1dc62c8b88e0ee5c823cd122e29858a52395371171175cc4795b27e8c824c12a5896a22c5c833cad2225b92914623d371ca2f84442966284d4b518a2e54712a454a0a2e22ea995d11752494a6e0a3962524a09290c53068895b4dc554b959c7283a89f09aa6e4c49c91703b8a393e9ba2230645cad93946456d0f2c4d1009f10c43a2a2a2ab8c3a1e4cc23243a8e0ee9b83a92e6888aa6a23294887972314b119e39452a9e4d81572c49c8810c559517142574a994908b2e48a9364a42b423215ea384087523224c2590e1269b8a392e589362e409f45408e8a89704e3a9171264d92313a559a21622f8e550c2dc2bc9f13915a0991d4b70d127c4d44eade8a8a509d1a2998889192442728894202b93e2b5194a4294258592e44f44449b90f10c0732b5312864dc48898a1ead84553727a5bc5714f1314553309ba2250d170790ad4a4688b92aa4e4998914940865b8b3859c2f102b781bc4face9f89112e2dc9b8ee4b459c21a2e0b8ab63b8ae445192c44cc518910e216f45c4cd1102ca2249487aa64a4b109929422e222a99625c98a2821351ed110b395b2e68c97f2864f49b84d51143cb10b12b6b189e95b5541ec454b123254d310b14a44c456c98a1e21e52519252122465390811622588892910a1bc4088b156668889291854e4592e4232244969312c4ad33cb3)
(br 116
(k 1 0 0x0)
(br 104
(br 112
(k 7 19 0x9ca3e25ea494d2a213e9888fa6a4aca08324a49262e41ec4b93a6143a8172b09392565254d0b908b52c1fd2f26e9887547c4e41dc9917259a3a2725a4a391d1122e4aca5a1322d48f9692b23253d05b9550b94d43a8b50f22644d44a8b92751d0994b426a8ea5623e9b8893125a4ac962058aa22e4a39451025b83b8f62749982853147c478979362624cc9f43c1625c91f1114dd21)
(br 109
(k 8 21 0x4d9331763baee55ca38b756c9a92d09b2ae26a9b9662444382dc3f99a17c43a56024d432c4568588ee2865785898a4d822a5a4ad06d26c7715512e518ab17614c0812ec770a65792b16e9b8aa89b15e2f85dace4fc16212e9b8ee5841bcab13511926a488fa11a888991450ee50cb798326e4d84e49593726c2e8890ae1f40fc732740fe1cc9b1622ec8508911524a0e618c3785311415c51274b287526a2328e95e59a2e16628e9b85710e2242cd2b23ca78a7)
(br 100
(k 9 23 0x112ad91d11523a5c89bad28794312221e918af24a2864ac60c2c5510b1143316b892b464b909326e4f47d058aee8788d13f25615e52d5124a3481ed190f21a49114724617213a2d462b221a413a3b8fa09293a2b44692e29ca3936589372920b7a7262d3f246604ae9611a75254b1632e6594c897b25616a4dc5c8c52c5191530a792ea493923297a3a4841623b84dc4b9561bc4983d8ee4d87109b9362ac8f058937644c196717651c5192f156ad81d89329c0b52ac538930ee4d8d22dc162558ad823956d483e96e0f63b8ad91d23c16a5587a1563884794e57828aae8be2423b8a70f22964bd1d1942ec1ec0ec4b9621fc5d8ee51c10a28a449461dc4588d1325b8ab07b2421bc558a323c1dca393616e2aca70a30772d4a288aa5e2ec512e51147c5bc8a825cb91762441722ec49b1616c2303484bae6578a30af4ac4744682b4972c412b23a3192e2b4408af12c559720f24ac2ad732442ac5248116c5f02e6429720fc9715628416c9109708515e5ccb7122518558af62c1c49305b0b124c7d06d16162d1d0b99461a45083f05fc632c4970fa2442d84b23a1621625c96e296498ee15e0a325c3f84b0af1bc3491d25e12e5597228448a561d818c5889196926a12c4c92e1d92f0b74745d87f07d1225592b11c0de2c4af13a1fc3b8a68f85d8a327a4745ca8621c4949e81383f92e0b89022f81fc4e84e9629c88925c16a4489d4f42c4bb1bc2044e94927a4bca687924d1f0ab0559515a464444a3e494b10b48e629a5048889f2253d18a0735a4bb4ac15e50c5093a1128f8c517624d370ab24a2e42b49288f93a314a096217216ac89251bcba9490731729082994628215a274b94f42249f0ab21c11f26ea88b5aaa0e29ca5e18a4e42b59159c3152505caaacf82e5512d29e84449d5d427d494ad1526d17)
(br 136
(k 9 23 0x1172cc958af075057a2e12e45cb34bc314878a3a5624ca30ee14615e9b9474740ca8ea9615e39857a4211522e4bc7f0ee0a315e1d8ab14212c930b3184cd47c438535372c61dc5d93926643c9f856d0f4c45388ca460b921c9b8554b08c526c454870be1729e84d99a2bd1714e04d8ea5bd1714e27a2588aa8e2ecab0b348d2b07709d0e50ee0e20f29b8e52747b0394972ce2cc7b09e11c3b8e612612ead8de02d1dd7f09d07124c4646f081645170972ac9b08b87103b22e0ea45c9d1ec45c7285da6e4985a9564d826d372b625c6917c17c1562f8ea3168b84ba8e2b61d88ba5611917d1d08b912464ac92128e9b81b8508ee51c9584e9365d95e1261d4578e529c29c49824c574dcad86f08aa3a5141c44d44693d29c7509b43c5a9560f22b69c9026688e84704551d2724b90f10f1f45d8be15925cb30379761452aa2ca728b812c850b222e5d82508a2fa8a85da462aa8e8ee08d2aca72e51f2c412b095a2a9b947266878712da5fcb12322bcb384dc4dc9b08109a1cc438711152cc918974acb145c9f04c88d162879470b34ac1154c41664f42f56cb989881bcb12cd2b43c56c998b221e919720bb4dd1d15e16a2644b84c88517a234268ab10f2242c808e48c4494612d0f10f2342c8ee2724b9722844743a95e17a2d4164b90589423a8e511a17a0fa46a3a1460fa8e9262f8284af14c21e234908965384b88e8ee22a328988b34dc4dc3294e14e264ab09916624c7d03fa2a2c4429352e4cd47cb7)
(k 9 22 0xb3a3211922a668ab172244b316f162958588568b13344e45981d95e112a48910af1cc264448931622924088a92a194cd11d4947704551d28e3f8910592c4728ad0994ac2397226a474ab04aa721469589591a162568e507d16a2342b49509511a5c851a928e82cc4b8934749117d1f0b31624545053702049a972558931752bc5245c8ee26a08c8eebb88a92a51c933345245ca5e0cd25ea4a6e0cd1dc568b885c8da22ac58488a609317c951fc464751765ba3e16e52cd39610b74c4a393749412113a44873014a9a368a68b72e462c9c8ad12628c1cc534fd1f040912a1827ccd15e2e42e49d0b92c46292e0aa8b5474b492111d4e42dcb915a2ed1f10e8a85c9211190ea2b48a8551e4a585c94603f9724d51f4744847311d2c42bc274c51454545da4a07146423a2ad3947c47c753340751e41dd1d47c47c5d07b28c12e2b99a03d8f2258a33145d9225985c8c5825cad2ac62caf1691721d8750a155426e488a6119534232b9aa25545356118b25ea4a3a8f81b42e49d053524508488b928c4e45d2428f88f9620b1a6e6282e4912748785c8a347458a325988717d17057a2e30e22a2c43f847d51232524b945c5d8be16e0b90af644a485ca3a8f89f17608917c9145d2f11543c4792102c44547511516d172cc12c890a4a2e9795b28e43ccd10e95859852cb90770a29172c4b928e2dc5c54b08f17152c914e42dc2bd17091172b8a320b94e44dc5ca32aca3e11747d2b1374844384dc8ba3e224219332b651c4999a2568788f94b4c5232f45389b)))))
(br 112
(k 9 26 0xb09723944a85ca921352dc728db1261dc4dc63c13ac79552924845188112a22cb72e4bd0db33436c9b11e4b925058a422f47281cab791f2dca3a5623e4783349326c1624a4ad13a2544789b8ad2d464c9727c6da6216a36c5789d1322b436ccd19227c5c94e1694c492828ab48399924dc3255326a5685691a0a75a4b116e254db04e94ea485693148429c6d91604291f4d45692a5c99e12a0cf2548f89d2e42c4bd0b127c728f602d8cf0774a55f25a2f4b709cac22c2b48929362a2568909321b695aae25e29c970cf13a1dc4b9a7252a7854cb08cd1622b45e897a564d4b70ad1dc4ba3e1611e433c254b12e44c9290bd25c36ca71352925548f898a9e5846509726c6743e8ee12f5b4ad5dc5242d43f93115d495291350b65c89917a0a9ac25b93547d372cd1d1291294d416205b8ee9ba62335352b4b882b56154c4d55505ba6a4bd4905948907712927ccf2b4aa8cd29a254db05285693114ab78952dc2955723e95826a4a85e8b10b111c979165b82c4b74ac4797219e131254b12b228c2b4cd25622c26e968c936c9b09f0952b45c8430be12f4a52b29d0f27a0a719e1d44e8892cc4a52b0bd0894ac2749f12616e5394629a25213e2ba5aa7e21451cbd4c42ccb91332969a82e4bd10ab6897a561122a62f4b925617aa3aaa3c84e82d5490a726e5296632413e3ca6a16645a7a0891e49e82ce4dd5312e3d93f256978a709133c498ba23e2f46792b33416623e4cc9c9725287516a908514a126a2526495536d11)
(br 98
(br 143
(br 118
(k 6 12 0x4c48911d19a409621e42c499292093445211214e41224aca9a229485893d11e564a4921324484444b1147474c3)
(br 100
(k 9 28 0x54c13631e8c91d176bf9210c78d4a42162a291517c8eada296a4828d3d063d395b4136a292123abf9491764088e93a3129284083d54c771190ee3683b89b4dc5284b8246b895d0ba484a31621fc57840899099174349363b816261817467b1e409362f84b14a0ca0970b12a6b889926c8a843096224771bc28c6d0ce0ba5d97233a1fc3288913a12c28c07f2c42c53924617418616ab9ae25189d0ecb915a03b25c5192313a5782c49124c2d8bb058a7a958ee076368a518c05f136588bb048d8f2c45d9215b4a49022745345c5388f2521371ec076908b91212c4c314619ca48a712626e978a481a4888de2a62c5211465c9370409361f44881c46f04b83194a5883188a1f83190a284349721360d25c99e2f89307f09e8630d25c890aa6296a28a30ca1022e85193a2f98603494633a5897230c28c990ea17430c5c8b15142e5371263b8528a68b82e42862f94b30d1714e918909772ba59ca994927e48c9b9194a411c28c2fa961469785d02f8529728b96223c53a3a45852814a32a2e1ec4794626e12e5c88103da2247a42044a223d9230d245c7709ca2e2b44b88f06f1dd1d0a512208222e3287713a23ca31263c8909110428935dca391728c8e85187b1769795e5e8e5)
(br 103
(k 8 18 0x1365993109101b8488ae59c5394647429d3f0a494a66966888951190a48c34644a9325e95d14b139265212a615545c0bf8be2b5612465f4539374642328b93716a8890223a2ba5e8e623aa9816a2b5172724088ba6e4452113704ba7e5e84891d29c54d6728e485292c44641dc2c4119204b126c3c9220ee6183b8da295170444338ee8b92922c2c49082948a95124a4f4a49472428bab24a4590cd058b1e3ba3a04da2e474b114a4c415516448a2e2fa9786715e48d3911e4a833822c25c288f612cb113a1112443c89d12a578ee28645c978a5474a389491123a2944a91e5e82551d07b22e22e5e8b089126229d1d26e102a4a320bd2449e85d2e25251124222248497929149474091205191715cc4c8a511226d174e4b315343cb9)
(k 9 22 0x17f48c33aee4dc4e5670528de959662ce1ed210a1091ac62da9c92b2e4a98246b19229b85cb220b914d30a4882f8ce1d4810daaa89b96a8b848426d1921e4748124c7281ec4ca3231e2569189f92b4641bd2f28e5c80951665892f204a3a3a0de12e3d89c9230821674ac7728c2b22b85945192f515392561028e88ca92599728b85c94712690830e4bb1e162499474a428c4a92b2622428b94a0ee508598232598f648c8e92245c2cc1ec1bc3b8244892564742687725cb3142588471170f622c908be0bb8ee48c17d171664891d28e43c959465c82e9761211dc5094722e2949307715b2c48b84e5171461943b87622e9792b07714c15c5c966484af09113f48c8f444bd1730b50911760ca2c23ba3a0eeac84ba9e22e8a92b4e48797217a0812e5172b645413f0f640a2e2f89d4644744e8a651c02c45f45ca48bb2044ca320ac91d1222ed174e487840a32176475470de5c89d1394ac729360974648f0772560950912e42989d45c61c5ca56256a3a323952304d84da3a55445d192e4a984da429785bd3f13a524a992f12f4acbb8e54c428e8e891a5694815d2b1620b945c470be09723c5897a1722aa5884b9770b945c45d4b12b4f4910ba3342f51d1763b8244bd2920588b94e45945c3345d23a43c5d9021172ec5c89116a908e5444c3))))
(k 9 26 0x538ad15e5244c87b1662949ca3a0485234743c9531214dc578a5112409627693325212e2cd2f27a09ba464bcb99431664ac4c9494744789d252988a112b12b4a4a49732ce4bc4f44752b1623246789f2e659c9794e2525985892b54c4f54513a12b4742c495947294518af14e33537266889251362e48a9190c90a5204918ac88e8c92b25048885454d19e48d191dc5347682b91d2c68c99a2953708108a84099a3b9191762bc15ca54dc0ee57845477474618bea18648a60c30cd09730c57a9a3b8a522a959531371924749d0bd19e5c8454678ee2565c8a527e92828e4b9921929b84c851cb78484b11b5372045185789b92259c104c90da5c82e89f137254328a35140ee6493a6793f13719e19e4e4525152e52502e5513249c91122a958648b081a5372725890228c4e88a93715a9593f36c9b09105884ca725c8244b9444a98588a2a22455671675fc2325888522aa199e29424428a2a25944e4b9aee272a18a89335549101e8de12d1d464b914a5e82325897227488a7a0b907947519176090962c69552c6678b1a222953708c97a958579da2c22c406a8ca3a06d26c5d80eeb29221f4574dc4e89936cb345c264589190b1089464c916657467821c8b166a489511123a33c9f02e4b309b3242546689f1652865881369b9625cc771462fa25e4dd112cc19220449a6ebf99e8c8535194ac61a2e29a0770934a48c91556c2398b04751c454a681168cb5a6ecae9531466792d4dc1622cc8145c5bc205174aca793609b4548711907313929240a2a1372040ee45c9b2c42999e254438c311e25619e9b8672ee45cb3036962518a1334db09f08aaeea0895a2251c5744dd292725891917214f36ca385f2e650cc30b14bc5292323a9889b85246f19e21c619712e4959312f50f))
(br 114
(k 1 0 0x0)
(br 118
(br 100
(k 7 15 0x2bc5844ba3a4fcad2b223a4852525215aa08509120f22b42ac892b64fc1568b8974843da9204da72614a692e474ad93f0f648ca0aaa1369e86192f09329cb39770974dc3687b13d12f2d49f89f90a2c25649793d296aaa3e2b69985a8b115a8b8558cd0a115b4842993d2bc30cb10b12b42bca708126e8ea468c86691d0810f619aa4936232509231232b50f)
(k 9 25 0x1452bc1025995a2aca684ba3a8b90f0b30b336c2bcbd053932668ab13a8c84951917a948568bb0b3465211862320b32649194111a9b84c9565f4b095306a10c2885f2d45282f417a59d6130c538b30fa1b64d86dade1b6578918672566685e8c34a455851cc32b51914a26a4941268c99a11a4dd2128a2ac494bb17a54d1711917a29c9a8c315a26c5292943ca1017a9590f15e528498ab1944ac879865082d4c34642d4498a71c49e8508ee0931565091247414e5a9221562f4438c31b627a9185ea1e4787d0498ab13c43955087112508451b64d84bcb527a1f44c49b14e5d89084da5e36cb34442940ad5849aa2e4091d2de54c17640a620f24e90f0a104494a176988852044e955444274598ad0b307d2744385e95e1764d85f49d30c950951862283684393a1684eaca13116640847c5992a1763e93d11218650b0a29c8505791d0db26c9519a9b83b84e8c35842296f26e1d85944090a29c570a10c327426cb327e9282bc5d85794226c5f14e1024496a8c84288916629c4d89526419a2d461a321249e84ea6a504a9847c99a3298852a224855909512e2aa4c56104988b8b514b5548e965205614644642624e9232d4b29355bc27e48c26d5558425c48c774c425c7107c12e4e85a1763e898aa61710a24a89749448cad0554552045e8b50ec4c4490b522426c9889717a2746695324a444b30409662b85794e9c858495a724949e8928a522445c88ab2a284749924645c2cd1111716612e4d8ad4e445c89111176ac84da1e0429663f85728e24ca684dcb343cad93f11d47c2cd2312e1324753109b4ac438bb15e2625e89188730d192acb1))
(br 92
(k 9 24 0x12b29e50c978a496715911d4acb3a8a28a6784741772749116288a8a28a67a7e11d4ad6522a8f97a48419e5e8618b728e0ee4acac94b12b334bd0b29552f56711d17a9f8544bd4542f52116a8f99200ab5cc678b74fd1d2b211e958a4a5e59c2dd2147cbd1364a82ed110cd1026795714e2c4292aa9710589712f45bcb74741a55245097a48d3921e0bd4452b1768f9212cc16624a47c2cc8524250c912c45086912a21c28a8f8b50f64c85bcb14ac558be8a88a8a3e4dc9596e1fca3a3a12219e8892b23a298b38a2858a1e2aab282c48115525d510b999e8e9664ac2144a91d14259438865022cb125e33a5613a2244b09112a47444a7204516e13a5184892a12a3d84e56d2cd450b147410a5885714533c9589d69415a588aa1625442288516610a44858aca1fd950598fe328b38b12b252d551dc0af2c53904a92b6542c25894b554a29220ae1b47f08912c22c2b25895628c3f85894b48c9f95a0b363c3c8a316e1944aa3a0a18aa2545b9224e84e8550af2545699e2fa3e23e2544e4b281d8bb9668f92228a8e862c5f5fc24452d1d5cc2c4a12aa0f6878ad4cca397a1111221948e89ca4a0de4a99e2244393604595a2451f0fe14ca389d30c26c9e897858a6e4945a99e27a2f933028d4505151d2c4810811464f4776644d8be866a8aa4858ae24841463b89b2d51f0b392f47cb79474ac474978cf28e4949997a6481947707716a679232ed17)
(k 8 21 0x142286474518bb1772822c45583222c4c188ea18a1b162849f95a26e25d5526c438c345c43d3302c4468ad2840bb224a6ad251caf1864551727e4752b026a9b8a24acad186478a68429620ad962948b28852b62b627c5596e4dd2b157254b302b644a6e9485995b16e9595a15b4a4cf05885895a95a2a5542c44aa6210207d1dc0ee44842962508678570d22383b92a136298b74dc4dc3b87f4ac24c5095616f2245889b98320408d1b361cb2a6e28433ade0a1204970de1cc5716f0bc60dab0244408ee16239a6e50ccf12b12b272408fe09115c3787f1190f242867a22284ab2cd1705f45b8972acab88f2ccb095311926215c5588756c94a66668a7)))))))))
(br 114
(k 1 0 0x0)
(br 118
(br 135
(br 96
(br 102
(k 9 22 0x958585750d112323d550b094a27ea48b0aaa50861a8a2c2224b318a10e2da509d29494312353451429d2b18a5953903d853c7b26c5f8949b62cc5396355c252689551362045e8a914a2ae2b8539426185d88f0ae36c5385287b5059709ca864f4cd89caca27aa2a8e11e2524ada71431d24e945102438328598a54f4aa94f13a3a418a9e8e94a421c9ca56bb8b482497518a54d290bf3a5374b410e91874a5a998a38629551474e43b8e926e94a3e13a2cca48ab949284a69432664e418694a5647c5dd230fa29262a6a2722aa96a2e2d64d4a1821c919422c4bc93d02cc9d27223c1ecbb14e2c48f8e91956558411e2c89915211e3491f27a3a43a49d29429444935204614598ea1b614e479173144d42aecbb2a524599391d22ae62a520d21492ccbc8329a21f474acabe8538e904d0d222e5094a0f61a49e90e1124f48f89d1765885d9b623ea0832acc86a294c30891662920ca0c5585654dca11651a42845d22e26ea185256148c2cc5d8a94e48f91a08d2ec6d8b118a2a445ca70a1152478bf0bf2247751521)
(br 97
(k 8 16 0x959552ea5896d155345110aba821125245492d44464a7a14925658a724d429e225592729489e84485483faf29e82a54948c4f5830895d42b42d55514a2725d4a28faac8ac9553445089e9394a5110a14d47913713d26ea085390e5d49c951252868525990a121a528a484521a2949e8a11ec2929c992222234c18a527aba81548f91a4f4b4aca2d214e23e6895729e9c8234ad0fa5b4350a72849ea6a0ad2349e8ea2221a45087514a6dca7868ad2548b54842844e423c6114519c58a8e2ec5486f09d16551c444a121c23c2ed654dcdb)
(br 77
(k 9 23 0xa11370a5344bf1292245688baae1a22ae948ba19b03dac25f8cda7a9497f176365351490949612aa1f45d1b2544a4a7a2525f811e44a522925087d15a9a8bb5d4177284bf5ac23c5f9494e44e49e8f217ea68b112902f0fa9b92d0554ab29aaca562825dc968bb853a829590e1322951f09cab203145c448b50ad48d492c458ca29750d4a6e156a28651f40a9204a2aaa4a448c8f23e5283c8d1214154428ba2aa246a285d2b40f25586f1022f45f88f10e2c44691211223cb54f51112d23e5249e8a514514a408653a458ca89410cf97e5d5291352aa2fc52aae4dc9c8b79392ea8f81bda732e1ecbb88d0b11dc4382157711a1dccba46748439294cc5ac32a589550b1342ba88d2a69c95727a8ba1a26a3029c92d2aa2a44d48fa8a21a58422842a7255c47c2297ab283285dd3926e4a4bd1a44c84342b90a04290d4e4339490f2c088a1f421533234234428792d25542b5450ca4a44e8aa2ae4dd531450770ce3428692323e9c89aaee4dc4ad570552a4b136c53c0d8ab086434ab93716531c1785707b65c2c4a726a1661d23e8ab0a395a09d3447d4d45ac268792f25889ab2a2caa690d0869621771f4a39562cc9a8434665651f4748ca07d2c41a9590ce29c1f54714945c47c8b8c70bc2c5112b42f2868db55c23ea38a722e0bc9d0db5354514f28e53459445c1fc772b45dcd12b6535451d22ee29d0d5d429258455d0d2ac434871b645c7496a9c84f47d21a3a42fe5982a94712c1aa8a1a5514748ad1141f4a72a459453ca2a2e4dc9a88f2ed21)
(k 7 16 0x21a2a69492d0419520c23f8565370a90ae94894a1a55c2a44448545c7b14e0308c643a565f89484dd172564349497e29c45c6f1d25d84f51123e4a49684eab23a48b11e0364874b47b0b122c94894a1a638439111610ad4453d18a252869561420558ae51c298fe13a2aca71065d88f1372a41ec264a1106274539232fc2ac968691652842fca745c2a4670d921c0fa47cab31d21))))
(br 116
(k 9 27 0x9f83b85d9922c449aee04284ea8a3b85711a2c45f9553561fc49aee0a6ae63b94f37614cc5b2e69c7b03daee4386702fd4d1ed470c70a619c4998b2862f89faae23e5384697712619c284568871ec1eca28c512a434a68a68478f6968aaa6628a4fd2131c1cd570b129d5b08d0ae324324364651ec03b8c70cedf87655c5386615c7310629e0238570ed7732e0bd5b14e17cab86724c50451c692a628a3d957162a682d4468b11922c8398da2a42725a98e27a6283628a438c08408c54e4588639452a45b05a97e2c48f92918a18a2d44299215854c9fa5a242a691f26646494896448504b51762ca2b49689532428e8896225aab8434a996a3445885497e449291410ce55c588152bb8b155c649bf31e23caf8584b51bc0f25a8b121c890f60b50f6534a2a4211a8884ea5a4a54756c2423b85693a4b4508872723645482844991e2745dc46a1a5a886886a8a58a464d85145885884592229e4988f0951524398e10e5f89b48c9b831c96a46cb95711f11610e918589360c76ec93176bb89f82445488f48c568af12620cc70bf18ecb8bb26e3d82b4488af23c5f823cc724c4d8638af17e438479762ee514c506d29c1ec58a7e55d5b4744a4524872aa08d4a4a68c951c51d450a916a525652a60bf4a5410534adaee578a696a9e82d4a2a8e4a43da72129225571650af08753ca38a7976bb89eaae176a1a5a03695e9f9231768e85d8bf16a4a424c4b4bf2824f43685aa42ad8ada3e4753733451c0b9aee3d8b12ca2754704b4dcbf0bf26e418339261bc4788b01f97e23c9b0b108d1624d81ed371370f688836aee23a1ec851194cc498589372ee1597e22c4648f09b92651cc51471474a4af21c4a42e611cadaee51c458934dc4d86f2ec11f5148688f484889290630f223c4d8854742748d1b2096688a298a1222d4b129ca5)
(br 136
(br 82
(k 9 23 0x17a3144653728a09b64c488c733a1225984598abb86291a18a8e90e02f4488a95dc62a7a071314565195048e90ec182ed592a2568438c50bd18a2848ea5aba82a4a490e2825991f0791865088f88708ea7a47a325a81494dc409552c22ecae9425a85a98e4a42d48e92925a5b4b0a8a28a4f4215190a38c3464a0aaa0a9aaa2ec712d45995218628623426e5d4572142787f0aa12d2a43f9751847b15557428631c239551423d8630962485089b28612c4dc2b23a43811aaa9526741584b14c2a499043a8608708e26c4295213444a5a29c3f87d1c4d1021c5712c21c9931450c9b95a1a21f4599431122649d2fc2b49489e9a26c8a182ec4196a40959143102b495d08b11918a409522440963898e0960561424090a26c670812d228aae95a04f2325a8ca3641554645a9231c48f88b1664e82cc911452a43285757b2745453709b9525a447c9d15a1e4509196440aa4288f95245c8c9123647b2c426c50cd123e2cc0bf06931c6128a2744c9a205d4d117526459a8ea485908f4a419d1f122b0aba6942fd810bf16650d3d04391f3445f8b32a424cbb09b97e3e840937050a6e2047107b31c4e89b8c7344b10b116a6c847431d4117e5485f825a3a4c8c09161322fcbb05590e4798a2a25041420bb28468b0ab68b118407a31da5292a691d0448a3b4a112949171855d0ae94231c8f89bb1a2c47915904488badad29370d24a46109baf65d87323a1e49e9221292ecc50639322c42c4912923643c92926e1cc5513d159245452b521)
(br 97
(k 8 17 0x28a0a934462863214a48688d2a86314b125236c19c4dcad4848c86288f91228429c51c8923c514ad10a1495157716b2c424c5f04f18321c7b07b12b21c5397e0ae2ba5552b28e60c90aae0f65ac316a28b55644392131d3f0c703891f2a44e8b514218a2486906917a478da2b45149e92110a3d85083698a968569392ea10e2fa3215a2426284dc5895aa29750db23c4847b17f0c547c9e90a18a9685aa3244a9a0c991f2aa4d98b51c51d6f256242b59bb1211695bd430a95fc51c958959bb31619c5a97b4842aca388f33ea191f1b6d38525472ea5ac948a1a42db8478cb98b51cbf824d2b5ac11f64d471ec3269e8bf16256aee0ca1622742c4ad6444f450d45214438b504796a9097531d23)
(k 9 21 0x4491910e2d256c4e51f23221cbd04653f634bb1192d4a68b30bb0a291211e9195229c214b311a1124c8b5046a8a5684c89688756cd11b208baa29b9235340aa214ba8b52f4488d9123344794f41322b86305693926454d451ec4b5410599522728b8b510e4b4628d92342aa4c9411668c84c87b24cbf01d91f24c4f4568a91b23148d0630a915a498ab5042a447cb51a456c0f256846952a28d91ed21036a460da1564282e20c21409642a461583f0bb17c096428ce24645c1328f84ca461234e4a28ca20c909a22d22fd1904e90a508f65885688fa8a554504bd0852c4db14d12d1b217a2ba3642fd2d6446397b1ec56d395541222843449e96231c7b0b12b54505497e2844791f1b6428a288cab24f4b513d29a2842b227ac088d2d43eb6a2b2285a50b525a1592d4a96146c85e9a22c417aad93d0db2143888f5144dc2fd2d0b147c909195a48903708d21c5dc4685aa42504a9a7a19c1ecbf11736c2744e4488a90f6a296223e2d4c72cc162c9808f6053d2d45f8d113d2f46d83d86516a58823c871452c5475dc3381bcb566c13a3f89328e5bcba8b509ca9251cb596f5151708f28aa083394e1a228206e112bb8f69e98e9193604c97e344558a290ead8c516a09310e26c6397e2ac368be5d417eaa8c893956c6449ca8a2d4629622ee18e3d86d2864dc9e9694842b42445aa4210e15b21c99314ba8d90410fa2b44e8a123207e328671551ec4849b2c42642a53709b2c46397e5985a8484a91260c72a4b16a4344791392642d49c862a4218e5faf214231a10ebb8c72d615d635912a2a28850a92d41522424c90e214c50d132ecfa925d42a45bca295a2c42da3992215a3c862b3212164d491212de6885a9b29e84e4428c52c45a9692ba5d51f48d1d)))
(br 86
(br 156
(k 8 23 0x10d2142a9812825a42cd911b22ea45cdd9223141f45242ad172cc244a48b54fc51448a1a9081ed211e41dc0b91725422e909750aba8a1dc31c4f34a5a447c950d94d48b86c86c8bb92aad86c96645d7517a0d1274aa97507751c3394d1661fc3c890a2e588f64d811e6488b96631d210b32c48f95504d97728e315490538fa5e45a8b316551c638c528690828a2147d645ad2ea47c4aa3a1bb4846c929245231230f6364bf056d4f14747c7b12645ca68b156423cdb11223217631e21a23e51cc70ee175750ca15245d4511f5945f8f623234457484252147325211ed591172541a45e89911a50451d170ee6d8648a28952a45f8d91b64995e0892c49f8628891692a45a54d48423edd9221472c4a4a4611294863863a3e29a2542e8255755b4a28b4ab22c4890a48f228665d210a74ac8fa4614e9f9920ae0ae1984f14e05b48446a466882254736cc3)
(k 9 23 0x1268b82ed211265051917a05485498e3d8934848b9532326482156528a274db0638ab01f94731cab82aaee18e348a71561bc31c5a9570de599173245da421552b2548bb0f28c84c9b64d8325212aa192c09191765888c85589e98e0ce478b293d26a3d94548427a90aae0a9484a70a92ea2d42323da3e9b93302a53d4852b0a90638c290890a6a15e508998a72ae64a7e0a748413690a8e91986030aba5fc9e8af0e62ed21030c58ac290942528868b114a6c86189ea3a0990c72a451cc92bc474911470c931c8ba4618ab48a2a9a19214e918911762462d4a295215631c315475a43155716b4dcc303095e1566496690818a61895484b119b14530c19258941063a462bd2107b2451d0c35a4d10558a088d05d8acabad68aea8230a6e2d2ab8d6a2e23e17b4dc9e90d08b31c61122588ac9a22652103ca428e94a1921861920c918e3084e8ba99257ad22c4890a722e918ac92218e8e8578ab2cc142599769090d4d41ec474c726e2fc9a92b14123a5a45893521a559b2a1929))
(k 8 20 0xb164451c9aa425945a9750d123aa4833415cbb12a136558bd0952c412a9fad21625fa3215e2ea55ccd1751750eacab222aa5893323e4d4ac831d351560c719ab28b68eaada4245c56d2919126a2b64648f8955d51d3444d4485492ea55494a463d82542548f2aa3da9a31448423e2bd2125a5a8d91a22f450cbf162119484691b61b64d45f97512a2c45aab21212746c8b11f41614d4af09d2fc4a88fa522d425519162668c52242c46c8b508c91d2d49489d0fa3645e8b10b12457503257523a2f45fa3213512a8e8bb2c591119554ac85e9b6314b3)))))
(br 108
(br 142
(k 9 19 0x5241423452f0c70c751c9595727a0ab31d432b55f09e85e54514254ca78732b49c9292da1651f5314bd6902a4c71564a56909127229c4bc678ab31ca384b97e5685a52f262ab819cad27aa19232141e43445d10e484a18908a18932d29795a4783c8568b316a0fa2b4c70b523c19e568bb27e2d47900de4c9451f5952fd2f19721d55090823ca531c42a8625c50cb117ea089785a52f12f2b4a71691314bd57086962ba83e8569262ae4c97e2ae478bc9974f414e5f90e13d5042b4295491061ec438c8932588c29a225e17eaba6226221d3931d250791512b4958a90ad2d4554a395f16a21c344dda462be97a7a27a5981e4c716615a29c54cbb4bc29cb513169c2d54713c48c5d8b3087644a096916a2e8538b31560b313d33d5f246568bb13d2d521059a1a1454f4852864aca096d0b34c4ba86394a07b294d109f8b32f2af94149421a4d96a0cab496212e0855dc8704393a4c84b95a2b633c0ceaf8e64c4a096955c26cc72fd11)
(br 134
(k 7 14 0x225254c429692ac224a9794f27a0874948893d13d48c979653044dc8f244af95515a176097176378908f656c498d395111a4a5232b44384852f24a3269183797a3240433252f21c56c56d2324a15cb78f60f615c1e4a72acc113115f4bc21d370ad48c144468791063d8a987b10e2d4abae22ec1829785f8872f44994d246aaa220f225eaa825e889269b83a90e1762f52523c9b)
(k 9 24 0x4945888d2ee1674943e8791622fcc10929392ba4f49128a4d43e90a534748ad24291814d250a5a4a2c47b163182534bf88d1623381ed2528257c4697728e2c539015d230f62c49b9325042644987b1ba9789891a4f426492a9a12f2cc918dd03da5e4b95729a4ac9e89194e4dc1ec4ba4a5682ed3d0bb08f2ad2519724a258bf88f2be4dc5da6a17615a9a87d2ea2848d1650d40dc538572d4c148450491929182749360a296292843856962a082c9291624a858d254f4a8892a62156bf81fc398ab0a18b32ac4685594e26c4b87d11e63859b5e16229c67af6568599061564c84796a0ad2ac9788102f5146e84f4ad4dcbb0558dd2b44c97129648c7b05896531d4714119e58c4acaf89898e558bb0734a44188715751c29e55947252a583a93a26291855a6e60a4210e123484a7256242339252a62c4e92941622f563048d63495852564f429d551d213d514554310ea2144dd2312f2249c8428d10ab1d4c2a5613921c5d85e89d2fc558aa8551e4155951629884ad3110621cb50479412ac978931451ecad1451622ece9049aa61bc5e8b109306f0c444a5e16224d230bd09d2c47b05ea822c65890e16255a4a4d81ec4c4aa9562cc2cd2f17a18e4985e97e4d84490e24aa185a9d20b32f426cc11f4730328b6a825692316a1254dc5056712b28659c4957f26e2ec5aa5e51c4f04dd4111a90a7a0e64f5552620f61f44bc1cd292561820e663a424dc57d232b41f5310164a7214156638832b43e9122d4790af9472aa2423052b13c419a206312620ca195a4bc31ca38f62d4b109784da4aaa8d6a7a4c426c3388f1551ec830892448709314e2ece929511)))
(br 144
(br 139
(k 7 25 0xaf0af594348c935a234528b114514555cba8a2a86594b08a53041366089d18a4c8264ab2c22bc2acad286274338810dd1825dd454e42b4594628a5304a29431c42c44dd6504686713a0dc3f99f1922d2b18972ae6ec6b57f1764d8285651626689114a6089b9329299b23a4bc3d911)
(br 134
(br 116
(k 8 21 0x4642253f1412bcb98232ad856c9b0fe979122b63d8194b50fe528cf0a5186608ad897a82438ce11e21c4946093f4cc3f8cf0dc30c9f867a5e2965295715a2382d46085d99eab82d5572bc304c30c32e6438ae35e21c1fcc314abb88c93d1dc0ad95e534894cc186978f630430ccf31c16ab38ad27e304528c709b2a4a5a462ce0932be2949b2961fc438a14bc3043f98618248891a3a2bca70b18e6282594a48b2a8a9783fa9655d370af97b19f1dc2e6db98629a3f8c99222829f8ae95e2ba528afac6bb8bd8a559c14a5a94d19e1366087719c2d4608934dd1f)
(br 96
(k 9 22 0xf61922cc488ad1450fe2744b8b31529c91a061a8a5693916a67833c2595a1eca50294418a09452ec53b1a2245484b992678871861924681949299219ecc8a558ca10929611832a46926633c2946785918658c5497605396a4da72ca8438438a914e244678234cf2ec5686388732411a5a8de4d8548551924e42286496a618b60c994b116a48bb294548891924e42c6349394c57f1491410bb0ae95a52a92c68bcafe2bab18890a52a4574870a52445e459d4930c0f2a28652fa314bca7218a94a2297877175067936648568a719218e1651a4ad0a71dd4b34a28a488594c972466c4db520ca15aa29a52ea3144892e2d62955d58436266cc918a294a6b3209e32639a864440b5244244672244b96528a2942b45f8f2bc8654a54a43246195291852414e3c8a104b1a4ad2e25299914125e5d52903ca52488891523249c867864ca58f61920f62686493933d2f16acb858d4929424a3d8cf17119233c9c87d12f2be338655145a8f236c6b4ab252065324679390de19c488bb95636c8f26c06e15a63b2e28a1025a8ab28259c9b91e16a0f663a7e11e4fca725215a1cca530d1f)
(br 136
(k 8 17 0x1a4ad0c50ad2bc6197514a2c22b4618bf2d4a914515a2a4b10ad16a3c85285a98644862b320a52b5790174ad13a0d96d0d214b2d4790716642babca3a488dd95d13a5b5710910973152904d962494618910a90a91455245d9621524892911252852865186126448bb082284c50c50534dc10e4dd49474315391ec136508a914a4785a89b1662245883089129429c529862be25c6294133c56c618972520d21e4a52ae2928e94256a5e18e33c4fc488a530c4fc4bc9b15e14e528678ce13758c9f861a724796a02cca94dc4b95a15ebf8acae25089c8830a905d30c528ab2b4c502d4a520c2743c89b2b424c6715e588234ad19e0c995a52c63b1a618314575fc12262ae20c31225694a0c54e4b11ed1f)
(k 9 23 0x2ca9b85787f1764b8870c929c2a46198e18e998a18a1b0208216a349750fa618b12ca31430d450b112950ca51374744a49116b2ce4d84b8649252724fc4b9191121cc5084d9521f48f1412b62cc9f826cc9b2e2c4ad96727ea685cc97282bb9371ec4942353f69c0ee19e9caee59c272548b131c9b92530c24c11a2b8f6bf84989b1b61126192215f30c64d4d28233cbd8b350c0f233ca12521548c83389715950c948c7184a547cad2ae28a08923429d3f30c0610b6e08a73244b9364640f6e094206914e638936ac26c4b8af83d95263829c584c726c7303c9368c87049b4744085d89b0bb15c8e94211f03cb0a5088c8972a4499360a91551d4dc17e54912678afafe12e097184cf1663146195717e528618154a92348c87912a294910bb1491528e8dd09307b27e25ca10fa2045295a04130c8909b23a9c84a8a510e4886382245993625c8d08d21c1041047b2aed581849b1a44949ba620592b43c89d10222450899952254628bb26229c5a99e23a0c2928951863e84d8c3244c9056a3a232488628a92945dafe47825c1848d294234c307a14a2481bc8d14e4d818a9c91a488284129a50a11e4a55fc18e30c4894ad589d2c52f))))
(k 8 29 0x9293f3224a4be9452e64b457c2a44dc9b59426cb12e64c450cb198615230ca19314b4c14ac524aca9a17d4ac928bb9825a5390bf3a4bd94b13926a272628334c50c14d4a6ac215e18a60a86474ba96b1d29188e8c14cca0814e14e3bb264fc5337657c5780df9363bb9e29c4c44d8fe66cbb8af51d7f09f96551c8f1472bea18be8538b32ca30c578ab0772ee3745397b27e58ccd9731615948f08ea389aa865fdb70c98298ee1bc678c30dd2e647a8ecb814e26c8d0c12c4b1929336a38ce05898629c2b89e19a338b98fe2942bcb285a48f33452af614e9f93369c1822be11eb2a4abd9771863a4ba9633269b96712e31ca0a3e1ec16147c9595a5043d9571d28c85689594123a548c315e125326514c347c29446821cce9690fe399862bcb50618a6a3e5a84da46194928c217b47cb195757429d4b1768892f)))
(br 134
(k 9 28 0x28a22e9ca9a6489123a16756d192ae2949484889c88e98a2723020eab098523a535550cf25450463986204628a08fa244ad2a40c311723224c6195220444ac2244ad27430c2b4c928418523d2912229485030cc923c8b84792215a5085490a5a88e84d8cf5044394922ea284e9192c52f08f92f2ae649294944bc52c0a95ccaf8b14bd3911e5fd1f27a2fc439230a592f26c9e98517e21c62a8254432456a522ec26c9e8791392c49115515a2eca526236c165282649362929289114a0555549a9710aa8ad4bc55479294295250830a13246d986948604c94c426cada721551251626482aad592e33d3926c6d8c347d6714b06f48c6d8ee15212f2b456d292eaaa97f2e258c0f64d8cf10e30c58a725442b4618b10bf295491394944a4a4a4609b5849e91f24a079574ba9812c297826d2f4e426d29162648594c92722c53131c1af26c52a52544a093155c1924bc43a920ce0a6b0255cbd85aaea29a59ca987b11255c37a965882aa9799b654b7ae61e4be80ca979670d44bc610ee5bc3d90e1534bcab99236c468b985497e1e4cf0b13749b07b1ba36c4392f2453914a48c98a2e60825254c9b2caab97f0af5bc4652f11921c4e494a8252ca693f155494af91f2462b6232439852464fc4a55d12323e1622a4ae93921cc10cf232ab81bc618b119cab93f244464c713908caea4493f24a578ada8ab38ae9390aeaae1f4a289d10e284cf2468e89195710e0ceae951294e9)
(k 8 25 0x2ae33c152152618b784daaead85a8c3535113a44b8c126233452a562c208f2f6b38e918518a0af36c8f12e59c558b524a2956f28e8888e98e918c91934a4a58134dd0dd27a478a512a274688a119227212521c5f8f64c84892b4dc889770cf3a46191d19a8c8a38cda7230430448aca5545082fcc127a98a2e0499ba13924c88952294aa8a11a2324618cd4648e9174bc12d3048d09d2c4b295323a3a492847a324a4978c74cc162182b094d4cc3d9512ae474a188f2823249592925e3a416a74a22a28a294d2c21823395306759c3d88f12e31c978e90c12722b26392f2ce324748cd4948ea3e16f18e514e92fe5c431d612d2564b394d2724c4a78c92321ec9493312d4bc6088ea4a22218e8ea4647d3f)))))
(br 116
(br 135
(br 134
(br 143
(br 91
(k 9 19 0x950418faa982c44e9722048b1a22d40ee224834fc08b4548317608cad95a0a522c6dd1d29c36e57c770ca2d43188b14a29c5304a93a1fc448bb23c053334549150e63b83b8de19a688b50b90514b91dcad1152342a48a92a2d45291604995e2e46d0cd2b6448a2a3a144918a523c27e1d83614f56c454a78ee22a22a22cbf8ee1d83b88e0ee2997915b4cc515411a22d82bd4514a0a914e5c87d14a8a857ae62824cccd12dbb05294e0a529c8b0a922a2253f0892bc2d420c950a62743b08b0de2a416c9e89314e104832e42d4254cf1266684cc4986f32a5e4a08a716a418cd15e3181d82e4c94544992308d22415e9f9762940da8e8b922c8f03e9b52424a84a922266504cd14e2ea5c853a2a22aa78ca979266bf94515329eeb841854876322334535dc5745ca6e3bb3e1151062a444916234528cd08319e3784596a3440ee4a8b522a19e4594e51812c454b69492945c8a496d1222e5b12f23e83e85b2e614d4f11d504294a719a0ac2343b2662d4bf)
(k 9 19 0x33624ccf0c923c548b109b0bb11e6491d2fa48c2b499926192a787f0a4895574a795e3e8575732665f8be8a29922988e93e0b126c578bf13e13e499a113f5f40c14e49513a3243a8b299a30a821722342e8930934744792315a458d10a52b604f91e13e5f94a324b523a3344483d8bf5e41765287722c2e4ad89f504294c114514522cba83e99a5942b4a5141474cf11d09f08e529a29b857860902162324908af2543044095916a17e20545272484a50d1102da81bca50649825648167c304890c91336251512116f4a49c9750a9116b28c4a2a2f2ac846a460b93054114f474550649452943f8952c215e298d157423aa68c116f1532fcb94dc0b90c22de4995d1762a48a89d09f2149b0c6d38d38c122a324a69162c63b8af2b42e41bc12abd8bd9922c44f26c1585704e2bc26c64c6f0951b71636742a936678378cf0ac138588ae1921365884d972c78ee18c16206f1dcc117e4d84a8b524448c8d0c133c9f0af23a5d82782346f13e13ea787f26c1386329426c588ca88d2946485284e15c674cf0cf2e42941dc572b48b61ca7))
(br 95
(k 8 17 0x12913a14129c8d0c12d42e63a9371022524fc99a8209f4a4d1050a52345593343345fc7527a2d47d0d1266b28919155341a22d5292440ec2d49f27e102b99362ae08d535772bc4f415a6085699e48ca70a729e998cd09f3451d0af28211a3e91d1732b49b81dc3e93a234a297215a11a8a94e26e6889f84998e26cb58ae94e2dc919372d4b108a92123aae821c6315e126a182b04f20c4d94e151574a90a71764f8b997b13e2984993716e29c21c10a438551b41b4a72ec5496a06326e3f82594e26ea98ae93e6882bcbb19e9f805321d3f53c0c643b1619ccb8a74cca5)
(br 155
(k 7 15 0x8e84f8b91ec22ca51121820965288914d27c4f4cf18e2b433c2eca51433044491619e1d94e04f91d1723247b1752255b3342d4948d10cd14a2246382d8668a50c72c418e4f9263da7aad88b09d16214a4998218253852a9a1160c14f4569212e44647d1794745154107d3349699e0589871528c94a2b6685295448311d15d0d1335290fa18219e6695d4f4334910c0982474909452e4594aea9a54477)
(br 161
(k 8 18 0x2b635e2de30aa095b55cb599e2fa2e53d15d16a8a86795e19c0b914aa8a464843052d25e47429422c979210b52ec968af0bb1dd9711d0aa5648528a2b6295572ba9e822d970aeaca0815046493a63ca896b16b2944b30e6785283695f4bc9c81b4a532a53c1b52f242a68d395e14ab284bd4d23422c284752a621c272138588ea5282ec5cb0e3b83b95e0ee2ba25a8a64a2a538468af08b19e648dba3a63897858b0e25aa08a534e55c22a8ca721872b6282538c7534b89c734e55c9ea420ea55c638b114a594b58d10b127412ca747483)
(k 9 19 0x428be1265a86882f9121421422f82a90a24d7709f0d791511c4784f942ca833d5307123c5d61c870330ec09323c8719c4742c4468498b108954caf06395e54c6787516e2c47313e21d9d04a8856746749f2943126386788f11a2945b8678a554c4995a14cab9971525c82d44a9b7324498b70ea55c5d85c96229431060a3a32415e8e9763f84091d11a29419e4f9261021fc5a95d11a2ba15d13c8eb1e1a214a8caa61923f85a8556243043246789e2e4468b794633aa98912b58712f55c690811925793653813e33d5715c6893311e9f818e4991a0b52826396532416e11a4986d0771514547b4a4a69720ba87663863a2a14c458bb48c4a4579222521292255b12626610e94a2a0674a5233342dcd68af12906f34e578c11292dd5315b21c325892ca50431cad96510e498b28b72444f94e0ad2e44488718256c4f9621615749c8ad9331ec588ba98248c9ea3a0b70532745b2ee1ec0a64e48a91611614c4f15f0ac22d5317b08c5d82988d27c18c4fab653822ca708f096298ce0bdb2e17f69c4e422d296dc8eb16116ab94e5dc5f05b8b61ed7329405f1a415a528de2bc1934546f1263b8bc94d16225229a5696a10a5d8ae91d1262a4608e24f84083309f2145687722c1bc57c8e92d15e1dd531162a8cbaf65388f18715725405ac492d22a1263243249d2045355d29c14e42827ca71a4508c9126ad84491e14e5c90e2521726491d11a2942d4a493e2924a81fc9f12a2e499ab62b6ab81f44e8ee2ecad8932bd7726d4f)))))
(br 138
(br 99
(k 8 21 0x29c106a1a925694f1312424e8951f453c1954317c1cca78ee14f2a4568a123c5242a4589322b42f9330e629cbf0bf0b50b89312322754f10a53ae617c24c8312a08d0c3a424c4aa91236e9e91929c9985245fcb52c4bf0a717c5cc1061bca750c770ae864a92539551494a424d4353c28c39a7e1d81325a8b12fc2c55d32e53c2f89d0ee3d864821d5907b324a991d102a78a794620c192a784496a3144192612616a0fc7b18a5f83196e47824c8f16213a1312da5fc9f8772754f2865244a93217e4186f16caf03b1315cc3047708b1065684588e88e8ad5548327a2aa18120cad11d14eb58b58ca0a7604989234f42109313448d4f50c2c422ca72b64cca78be4fc24c324525292b203b27e62d3127a8e8b9aa6a791e1260932224849d0961443d88d26453427453a225a97e5c8e1)
(br 144
(k 9 24 0xe11dd1f17e0ec294708c795e4bca70891b52da5fc4d8bf1dc2251f0a71363793f61c2fc2bc8894e4fda70ae8ee4c49e8831362ba5faee04c8b622d8716e5dcb993d21c0a52fc6094e3340bf264775dcca84386494e47d5d0e10a721c5d91f2d45f4b299d2da5245d91f27a6544742b65da22bcb8e11908156c305490a723d871764f48f8cf6dc15a17e8e96511247c7094e19c8c97769c3842745397e1b2d485aa921dc2fcad14322423dab08f2ec50d3d19e2ba12a52866af23851f2dd53053a3a0e1136538538ce30e8c870a3e4f44455b27c1c2294a71523343e84647086929c9932a2fa3857914323e4f55d09918729dc70e12d41365382185d56c8f93ea9834ea494e0a529c708cd47c9e8c60a9a865385393e334384bf23e3b8c3a7e14e23e61ca51c24f48b0bf23a2b68c88b34e1112d466854a3a14e6482d8bb2dc61c8b50c9e90e11e4f45749e9062b4574708ee26c2924c95d16a5f8a48c493d56c8c89521c1dc43916bba8a2ba4f4a49732d62ba5f8a294e23e4794351c21c22c5a89b28ea185a8ae9325f85fa620b54442d4a508d2651f14314316aa984c85094a8e8468a92fc5753d0a694a97854d1147ca705ba3e51cad8c392f2b65385396a5acc91c25c82922955b25e538cd05697e4c8b506bd4956c9f0ee09b10ead92a22d29)
(k 8 20 0x23c56d47172053c266a791e2224755b28648d870bf1cc9890e47d4908b08f24c6792f2a6384b913a5482e6554b693151c2b65fa9253c23428e33cbf29e439725488b0a92545149f013e4c94f2664388b0eec3a5254d3f0266549721dd3f3164a59706ec478532de56c13361d5317233cbf2a413eca877106a292952432e8f81d97e5fc5c88f8a78a62fe418a291f56c53d5308fafa13a5f8b14c4a94fc292574a928a275432dc26c8c8a19724bc6dc94aa62a6a788f026c8e8c395a53d4916e65ca395d11e39834ea491925aa98475871621f5452ba29a5688d2049888e856a22564978a498a5c8e12a44e94e02a62647728e8f88fb2e5cc54c6255d29a28a998a995d2e4bd97e17e23a2dd532caa788885a92618a4c88d0c52948f5244e95204fa925f85fafe54c2faae86e4a926428aa396a2a65253303b96e458a28a3a624aa3e11d525551530b6afa8f87f1724cd4f4fd77)))
(br 142
(k 9 24 0x4455b0bf4c413a304b294511f525771dc29e47c774a4d384cb2e1162ec2ec8f2dcab85745044a8ee65c2dcb929e61c4e42fcb75b51f2b6172439570bf8a295314a1825145c88f246294c556d8734e2b6bb8770a72dc1cd370bf0bf514d29791a553ccb86295a14e26e4e45a58728a26e5155d27e62b761373145892a15a29c29cc56146ecb712328a334da8bbb0a2344a8b72f24c5c90ae96e52a3e14a56c5b8a98c394a2dc4a90e16e568cf0c55e4bb0cf4bc2947245ad373145695b23eb2a921532dc56d452629995213733c33c19e1f53717e53cad57433c5752d11e3042c450cad08154c9c93a2a4465851395c55b0830cf29c574b1524049a9e33d5d2745fa66182179514505752d256a7a2d22625389e94f14f1dcc12720ee0cf20d371312b653853a9eae8a7a460a7abaad8ae87622c8f0512460fa609332fc20c5385515a33d53314062a925fab633c4c4834fcc702ea4e8c29455749e93f56c4f49b9530eeb288b32a27aa09760bb8f648cbb5e41362fc1432543b29c5753156c12a2a8a31521dc14eadac22fd370b94f45948b13d292a099e07b56c4dcb9095095594cd053a6e6094527e0a2ab626cad0a51829b84c8bf3354927a94a42098a5248c5293d13e568c113d2fc638538a54cc3e829d2d2524f49c96223429416e5d92257429d390a72a429cbf1628f83b86096e0a18ee608bf1325d89491f4c41325d8a217e1dc7b08f48c5299a13207d2ae5893e21c5744394a0b66684f95219a48cad04a99a2945493913647cc1052a6e4784a4b12726383b8c709923d3302d93215b27e4789ba7a47c378bf27c4d9760c11dc2588d0e61b4888a7a4617e5289b1425393a15229228a102a48cd48c9f0870872fcab95d27226e4f82694e5281524389114a0c246816ca53355d05b23e9ca620915145284dca294127c2743487721c4699a26213e40a7231cc114f2621524c9110c74fc91a5a136294b1314d1)
(k 9 22 0x15d34418268aa62440f6ad98e2861b21129e95e08726c8f09f2fc53519182909371c24fc18e2fc548a7aba5785f867a862549891926e908a194729e2b6ab93615b29c9887d11e31c5b9373444453f09f0c1484e12b43440ee6889194e8f86897e14e4589528618747ca918e14ea08a3a5a53c0a89a233d9526cbc93329e5742ba9498e9e939058aa626d1926e0d1266969552523423255d26e1a28c94d292988638d909ba7a53c4d91f12a4fd292e4c50888d9344a793316d2a451453cd91528c88ca721b25149caba1b25753129a5285dccf14a50c3d93705251f0ee54d452da5745d416e8f93d51427aa291f26e52a5268816d16e9fa3e17e4395727a50c9ba8a0a516e949852d24fca08bb15b28a448504cd9650c6ba98268813a889a24fd2313728a6052f27c3140a5574b8ab69e94f246aa84e85a96f11f4ccad9372a54d0ae9114f53127213d2a6ad95529e2c29894315d4dd2d0479a24a813a54d41534ae947068a5251c6794d26247d6514d2521524496a0ea28247c9b94d16a4f84f8da1a23b9851922053d05f85d96a26c13a689061bd3d09f1b440899152254a5027d3756c3449b92d192111344b52f29e8ada8e182534534106bb8bb0dea981d93e2f256d3f2dc264282a996e3382d4a50d250460b8e29ac38b28a54dc27e34a8e8f84f8a0a3e1329f9531795249e94333d45484cd))))
(br 134
(br 138
(br 143
(k 9 25 0x468bf1261922fd730e61b63e84693615216224a484408835ccbf1165285c88124a2f657d5d5f457c24ab99364f82fca548c2d4a7a321722c45292a2b24d46499a064965312529355ecb18c3a4a2925c4b28c94cc464b995e146494cd33c28a4d8af18629a998a318b28624c2741b8b39764d8bb99a26656861c9fa4a2329995e30cc90c91fc0af4843257b57c3f92323413a15f4ccaf186334c923c5dc4ccb108d30c5155919a5f84985689993622ca299e1894ccaf4d415d51466ace4849f1dc16d3254916a514a895913e1362353518703f902304a89363487315b0bb26c7d1492e22d5770b92c430e63c192c797b5dc1bd675241e49f09f15aac8b52942e432a568b517b234274c4b8626a5c8b2826d4504d8f2908896ec25ea2b0a53c205391652e4acb02046b12242b2b021086054f1342ce614ac8469b6578c60530ec448db23cc901691a172318b896a588579811723e8b384d4812b2284bc89d15e5f8bba7a17e4f5211122baa78325450c9484ac95a2b617e9ca662d4a557c2c42a61d9925645644d8ee27c4cd3530c5ec192ac9512e2ae85c87d484cf84a8a524240afa04bd5311e1c45081d84b0c63495e648751522143987d12615226a5698627c2b4b516218226a2c6a295b4cc4cc7f13353c326a7b6e266618608a11624e4ac95169c2ce2595e15120c53d3361c5e4c3a422d4a5464a71c509f2b41824e4a54d44e8a8b12242578d2899a6a5486196a1652b4c98529862d4484af5c45145a89ca665ecb1050a6a2bcc48b11352424697214a266b8858aa2918ae93f15f2d55909192129457d5902957b57cb15f42e45393316a5154d0a715916a51430d211394ccbdabe648999252ba326c28b508b30cd499715f4ad9107919530c30d4f15e14a30c2b5792d462c418a9a8a1714d45193956d33464494304909332a24d55f334b7)
(k 9 23 0x4cd2314c14d870de2663e89b2ba5145aace2ce4189984085f8fe0a726c4d45b4c917230ca68b6aaa9c861d675244e4a496e1875549ca529985955516717e22c204a748ca997b62ccf53c0a7186678bf4ccc598e50cb995b023cc332458861ade1723b8198fe16e23c2045ec1165892931c4b36e5c8bb99a05b0da15a5b88f2e49287f14a28d4f17710616218e9f91627e438a50566199e057d5d56453d5110248447856d7327218eac9922ce528ada529f95e17316b59ca792525a9f83886e17b4fc470a28ee2b8b3abe64c5156f26c17f5449c82dd6f5642e54d4fcbf4ac17e5288311217e26ca912a1064088b08324c2665f91e25217e5891a15f5749f06d3242fc53cc099128a4845f8a91625c89293320c494cd15e678bf94f0cf23c142b988f2b62eca7933173143514be99e48411e5aa32b3890b8e16a4cc2bc8f6dcd385a9330b79332bd6765c9685552b29e1865788f5dc083514cf11e4f8b282ee9091929449a9a09296a464a28c32c5590acaba30c810b996230c608a11029483f91a0ae8b5121495675cd7d0930ba205550b54b4bf21c59c25457d670c92ec2b49693657849af60c916257836a8a1fc2857b05695e2e5211821d8909520374e4948c9061a522b229e275292fc6d0250da50c4b11967c53c4915909d325450631fc272af9192529090229e4f88b12d1870b8a322b4ae95f59d33025ab2a28c3a8665c1d157d6729a50d2133ca706494e2a44a49581d81d94e508478e21922395e3040764f4a295e588478b11f44389e95b04e8b528408aa791a29c9e8ad23ca197215a2c40af5cc2e4554ac324894945544ad595741269091e4cc2bc5694e2aa23c5657f2b62b6539864180af274932fa588ad13e0932c4484b9234bf31d2f))
(br 144
(br 143
(k 9 19 0x172334cf0892d45d82e4cf14a2d48f083304102294cf11a2ecbf0af16a5cc4089517226cc912508961c9f04f8535672345796513f15d5dcc9182b98c3864aee678bba522ca494a28aeb0a222514649392baa68b293f24a66833c953045145153f12a2e45f41724a9925148899e28a6085797ebba820c1325191dc14a94859d2927c30e1fca5282187294a0912bb8c90618cd0a5192ae94361c30ca0b6e28622d6333c19a494a0889182b98bb23214a688910ce1123f81b9430fa2a43f9862e55b17767d3702744a99e2445a8c33246089c8c22a40ea648578ad224254578c286495a2fd45187494cf093136ad82d49b252608c393e152112568c130d41013eb28950c9a7a64aba09f1fc8b13ca50a0b2605a9a22b45f94abb95b19333c448448d161c2943f88d12a61a6e0bb07f096a694a1822943686132454a325386689286799a294670cd67c17e19c89172b98cb8c119e334529190dd99f106668a09731162fcc32321b84180e11a3343e8a70a7294294b519d9304a965294368afaf61922e69485aa82464c10cd17e36c22cc32b6bb8b9941534504ad8c3232535ab15b1165ec3b8c11b6cf8fe19e2d4af09c94133c60845953342464a515f0692951129a998948a5125594888a299219a274608c30cd1d45949504e99292812a5791a5483983699a30cb508b1860ee92972a08cf8929415cc274811861255ccbb644534ad83e85a99a1524a8b2972a0afa19a2b4529a212a2d5334fcb7)
(k 8 15 0x9293e0a907755c8b33c33d7f2be67c294949772fc2fd870b1a7a0c08e65fa520bf15ac099e15a2ca5f8b5184334a90a717e5da4630c266948ad8295251869597f03b92a5142dd2517ea08bf92b0cd22d2333c21c5f9769f8272678a516a13692a565786d48913933c2e4a917e5441934accf1122464753d1869b93314e63860852a664ac55c9b9430af24a53ab60a729a498c926c24c0fe9b94a64c2753f02594a5394d2fc4945293f0a52fc295372ec1929294d23a0c94dc2ce5394a15e30c4dccd1524952b15726e61d1d11d08b32452936125294bf59429464831d5b1252ba2a56729d330a52042045c8c114a3245684dc9592a4b5650ca6152933d2f))
(br 156
(k 8 19 0x2a60ea4a4c33365dc589252e25348e861abe2aaae81a2adaaa504554a995f155067a52c29a52bed0ace08cb0a515670a52beadae2534614ad8a7a328ea5e18619b20459cc34d433d1d35e38a30c6daee2e22f25c4c096156c585453245dc17ebda8a684ad86794d2b62dd8509321416e608cd15e534b51b6a085285f8c31dc14a9a8294c34745ed412a2538258cf2dc545b54651f06395356c56ccf4b4a1863ae62b69f85053f2ae304649352b65452b)
(br 155
(k 5 7 0x18297856d2f2245f8bb30c4948885152b30c5388898e58ccf)
(br 149
(k 6 13 0x1450a793620d5718657c55ca78c31dccf15b31c13f1dc4199e56caf2a208308329e5792508322ccf2a25b93d)
(br 162
(k 8 23 0x48c2ce12d4fc2c4c712f57c832fc4d98b2b607733c888a515f56c16a33a324fc1925282bc14c45a82678c305fa822b4448c1122254b131e136498db1dc222b38ae61c32433c77465772462de0b116a4296157c24ca90c9504504c10b513a2c2528c931e16f31e27852893215235dc6d82254115f33c648a52deb3863d11192192a085a96f15233c64a4636d871412b62945056757412c2f64da4636cbb0444a52d43445a8c321424c428c322426c918532ec5482045d94a5045485296230c6498213a67a32538578c10cd29416d5b3966f4106d395d4fc56c59d3f2eca68418584a995120d9f2f662c5749f8bb59c59d5f17e36d7715b05394a5d8cf11d1862bd774644fd232dd1f4ccab943)
(k 9 22 0x2ee0af50cc7033cc709298e538cd5bc2bc9b0b564d5b0a717b33c669822ee29cbf4bc1295dcbf2b69f86086686dc6d97526c57a9e678ada7e62cbfaae27e5b85f97714122226d570ad31c5b9972ba1364b4ad98715e2dcaa8919291890baaeeb08b70c331d2d1615c455d5530e1351845dc54a5a30e5da321813354933d4f0a0a5210e4945d49a9254a45185249b232252584a492521c4a55d0c119d4f33c4a4830a513f14f4a49191933c8f0cf2ba57824a9f97e20cb70bf31cad8aa9492ea4d49295f29d6705055b0c74645a88f60418263ca72ae3252d19a12d29d9715d0a718657452ab604998e1d98230e5f85319aa7822454cbf29c2a65399e33415333d4f27e43936030d1910a67982186638a91192d4928c285eccf50433ca5129324b29af2c2694c8aba57d674bc4d429c524a6b0229a5fa462dc668a69192740ad524a6a46548ba91915b334a6b7a1162324d4c16c456da514966416e4657519a30c5796a15b4d4c4971162324888b0a3a6649eabe19a1822dea68a92ce5b4d292a19a1d458aca18529c855044f43342bcb52ca182428ca89d17e2a49f9851dd410caa821825a925167294a717723ad7857da12b62826793f0b7534928a56455d47d330a705241dc555874a4af8ada5a4645499e31c0ee4fc63a464b53553c0ea678c31b62ec5a8a50cf175186214a719a112574a529a2d49faee0c31822225a8afa6a594ae94e14e33b4e65c30c30c52976186af95d15b11157c57cb5334a6816cbd96aa096e8fa66a8853853a9e4b45b9572ce48d4b)))))))
(br 151
(k 3 3 0x2421728a91d)
(br 136
(br 143
(k 9 21 0xc329c8e84c49182494a116b796e54cc396718a668528bf27419a2ce62a7e5b41d5491915340cd4fd4511d2945a96e08f5a44e8b924657cc3a4a24a3385a94e2ba29c29ccf08919e534b74d4a914518a4d43152536c5e41d4575531450892dd7d28e5a85f8a91361dca38c927456d370a52e4294d116906182ce5293eae96a2b55b2da1731875444496a2c2b4a9a16e16a92a7e9a83025b96711651cb52ba4dcbba7a1726789489e92613d13e2847f2a60fe9482389a1d43389b2944a41fc948da578338b72fc2dc5283695e2fc9b9760af2dc9d05693d4dca086184ea82a289a8aa26e328a28ea13e30ca533ccd48411eb79531720b75145383d8ad2042e47715d5f45dc5b8810f64e8c305c8ad19a4085a88119c29d675cc575691730d395a2246197d1795cc1cccd1c240aa69083357d09eade61d2b02ba9aace5dc9fade478a715d16f2ee539632f64fc2dedd92b0672fc9f96e07757cb9b2e2deb3aa62ba5cc3845a847999574a70628cea9853a922ce34eae8c32ee5b8bd890b0e3b8b9a7ea293e2baa38b78568ee11e5b85a94e18abe8385212742dabb85296e61c4842b55329c5f45396f16d5c49d09ca38b38b48b72e25fc2fc4d85391e6bd332ee2ceaf97354cbe831e9aace0bf4d4ae97d2e6a99775bc26c5f93a4ac9f890a8ead83347709d27e5b94914e51c53056ace16a38466b0e4cc5c83b8f630c29c575670ad14e2d41dccd14ab4853a46a48a48615a7574295772dc1a731299a6a5dcbeaa62e657491a7e0f626a334ae96d30c5ccb151c574bb8b515f29c619470bf8ee51c30ca75cc5ba42a29522ce15e5396916e11e9181a4468b12bc14e3b97215c224bf13e17e2e42bc892dc9d0ad19229c850b917726cc536d15)
(k 9 28 0xa3877252574b99351a2928db129484988a1851d1525a475232e663891aae56c3140a92d4b78c50835a4a895d0bf18a9fa8e4d48e9291b2638cd14a1872e2204bdade2e46c55b2421fc6d806951cbb9552ba969062642aa9fa4a52423d690aeb0e15a3482743a8af2644985f2d4b91474c44585688f30c2aa2aa5c8552b24c5472fc5751d13f19761c579311165fd67092846a8ec099517d16a23c3793d2ee5c8ac93e27e9884fc8317223c6923a22d5f1c2639534542b62fe4f4c719a54d2d55d2b05844388a891a8aa48a093156c4748a96e5488e85154925a2ba9290e2dcd1070a4a2bab396111d13a9898e09190e8a8ad36cbf09293116f15e4b492a7e5148cafe29c314918d6a62494ae8aea7e26266ace1525b81069f97e26cb0863a924645b8a7345470bf0968c74fd3114e4649eaae998b495708ca8e4c4ad98b1255244fd212fc458c70638ae9250b918eb984c95a9f85889f29427e484ad0a9294c34542a5350b984cabe8a95b4742be474a6a7e544ae8c31215a4a099a19aab85bc9d1775842055724a3224946198e12531c66a8e96a560b72a4a398b2ae282908629b6125274a68ad27a334ab94123a4b52b2b69189891929248c9a85897e56ca70c718745448d2150ccf0061af21573356b27c2de66b2255413e4cb262b630c4ea3a494cf0be24a5b8b5067ade64c4e912968a891d24a529874ac23a9ea461232946294e12d33c9198e0cd2fc4f4cf18e51c96a8a242a582940a556d3d0a528aa6a4a1f44689d2dc568c536537))
(k 9 28 0x1372ba2423145c95a19e0a299e25460a3a30d2d14a5b8cd014aad8cf2dcc99694846294727e4752527210628a478588929721dcaf93654c495434542425695e4cc28a9f95325253c14e4dd2d2728e891a4205d9572ee8e8b711d2b4b385fc872ce8a8774fc36d474cc6897e0324515475742656716e28a0af6045d87d2b24e86491e2c4a705389b2c464a4a2ba2bd310b12b26ec1810f25688d29c5744d93f5dd730a759cbe86705d86d29c51867a4a3b8bd89b2b24781dcb3ae630e90820458ae6234a72bc494bf1212dc49523092ace51c2c46294eb49720b91022742ca5a4a995abc94e2dc91a3a384db454057a8a1f4a989b0772e51504d94e8e8c102b45f2c23051d11a22a1c2a28a622a9296e0da1728a8b095a19c5b97e091a2a56a6a0b90a68c91e49b29c245672b6629b6345332524dd1f052c9094a5bc9489d28a9292d2ae51c9c93318a4745791517e23a8fa320b91c22b4578bf24aa38c516a4cc6793f246474c7)))))
(br 145
(k 1 0 0x0)
(br 112
(br 144
(br 108
(k 6 17 0x32433cc10ba94e0a498262ca743c5fc9792e08f5d537254c289790f1d488a1a514528b522e22221e2d420ca72b535)
(br 103
(br 110
(k 1 0 0x0)
(br 134
(k 9 21 0x17456d2512e0ba4943b92a1d41929f8bf0c94bccd0b9534495430c92741522cccd17e0cd5947113d1744bc3892a0a925496aea12a12a1ea9a1121bc58a4a19a4b96e0a726e3125b94d16c57897126528a28528b7614514c90c9224324b90a5494ba8a28c9275110b909d17e5485f89d19427c9707316e4dca6826c5faae17e398c9a863b92f2542dc3b825c954dc2752f574152574950c94dd2515726e2dc194a70a910c58c9729407e15455d3112e328958b29929288108125a52832892a565f8ab8ab94e204978a50c949495334c10dc8ad8694bd250b12ee16e4645dcc94bc3789b04d8ca0654bc2916c0caab98233226c2da9a06961cb19331b955d255943245b83244daca56c690c90a43798d5145345343713750c29d85252494af14a29a26e0c6b2e1b88f2522952f13d50ca292554c0c24a8c08b14dc2089b92513c43ccd4ac6342bd572524cd6714f0c9a521525ba5e5988628a28a4bdaf14a88814e39aae24a4ba7e09f9264a8450ca2c4ac843c950caa68498ea04989b2ee4a9451629b94f256a1856c9ea8a2cd8506d1665285284aaea5152f12934a4f427eada8a1d45b14d0970c25745488d25432979162172a88a1a522b6c28d21373251113327e5149b9594945d0b2aee634594ba8de26ca893d125104595330611622e4449990abab259c25d3f2ba3a9a91b41d45c9020971723693d464948308bf162334a5044a6e0b72aeada5e4a44dd1127e5983285894a444225852ea514564549374942a49b27d2d14f0b395759457545534948594ad8ad8e229cc14fc19aa796e18214e534afa7e2dc2554f5ac23c7511915732e8792950c5142b660cb598150d752f24f4565652529b84484499288858898a7e137316c49790b7565651651111929f8548c91bc891654cd251dcad)
(k 9 23 0x47c534ab8608ad93f266569432569689f92f15b4b4cd0334b55351f0a1ae29eaa62ce14a4fc5b84d112a69652d64f4a192d2aea2825a409431654bc4b54d12e5694523e5c845825cad27252d530325534bcb50975149993d0b393316661d5b3162dcab93d3352513d058a5a2642e84c8bf1652e4b50990c13253d0b31ec2e49e96e9289a93a0b124423ea289d11f27a4893729c24a8f9310a514e9e9353244e47b14513a5b84888c8ea2645b97e1494e4368772cccd16509bb2e55c0f2aba7a4a94909d2e51d06bd3727e2dc5282a52529e2c69b840a329691d5945949d26a12d16e27466aca474a19375f44e4a1925514574a19512965d45b83983358d2a2a1a8a2745c53714b26eb585e525032a4aa993713a6091d09d55d3d0968812ae5149c935594bc91d2e414a65c9f9635140a41941d4a916327e27ac98e62e819c3d92f1cc564652445e49b939282594b39590e63b854972928a2a6a8f95a8b82324b4b71352e4a496a0e62522ba5d4a694556c8f855d2d5956d12f2865a88fa6a25e2b6a19195e45e456c8fada9c89c96526e4d5312b40bf20445931152968992941294b4ba8a52b44a94d1394c42a5490b12d48c9821495f45255309f98d139524ad85f912a28a4aa6b289aa6e0774dd3123229a1dc5393747ccd43c0b95e44fa6a574a694513d5b44497509ea5a52871026e548c3137224ad0225372a4ab8ca2653d14b5e447837a7e2e49782cea595a4d49f94d0c49121d45496d27aa2a3e23e27ca526692828a8793f11296a5227a13d1145a92b26a968790e25d45293a0b92d54906508fa8a5449e82a89d5e42cd251690b24bca92b4a499a33215b0aa56a6e27a388a8a9233456d0f47511)))
(br 143
(k 9 19 0x19a19a8788914e2f4a5853a7a19ab383392e2325c852c9a88c99a5455304e881465451725b84b8a91892d22dabc9512b2668668a7534448bc8529351a54dcbd09a91229ca69666153d19113d28a334d115b2a2564a6b0a132bc96a30a19268a9212e2b4b944412a225452624dcb28b29112525153d3041635dca6a7a43c172a691716e2f2c0888a7a5a88b982ba84e84a843c9530464cad88c982568599a216a19a59a6a0ad232594cd17252a8a2320b7334b2a8a444a48b95342b5294e40ea0ad2cc608d145c3249d112a2a5e27e1532e44fc448a719207e4994b2cea29372b25681729f95a10c5f82249b9392b49113e52866959163058c5d25c24ca92ca564648cd54cd795a5253103997e29424c5294e14928a564730ca4f8529591bc2b4b909f324c105ca6214a52467d59614b713d29a27a5349fae231230c2d4910892b429d9909ea6ebeac622e29c4b825cb34dc0ee3295a2949f09b91e6481222fd892b24484f94a334224c91492d415b08f24489624cc9592b41e46086494a2d429c569523aa8a15258c5283a96a5ca22928dd)
(k 9 24 0x2dc1ba14a5396e2c4608a29574343748e8c15d44756b1772d229caf1854953d4dc50c060aa659d2529e544a587f5c46341822a6a193e5ad9331e2bca723a0a754d5709f18214e5787f2d62ae5185396e4e85987f066ae214a304ad29c6ea229e93945c3053f25e10d5746e8c129a87853821eab97e4dc5a8cd26a474a491727a17216e9694d2b2979624949c9195942ba8782ea878cd16a5949a887a3a5894d24a1523342b46e93a525112dc5f8d2a7e4e44b52f232ad808692e498a910d334bf1924653f13905b92228c2dcad09f0ad2dca71533245e8538ad2bd0d086a5a534a490202a656b3e244b71923049f8a5434324cd1812d4a693a13a2ae6944e92d435111ba16202e495574649a52ca86aea2d51d4bd33058cbd4dc5b52d1374342563244746492b2546093f0b722416e5897e16e539a50ba94b2ccad93f14ec282bd651a515b324b72da192a48ca1924ac5f94a86829ec695a968b528a9785882dcb11770a92dc8905b89f4dca5434538478394fc2c4b509b1625e9450b70b715a58a3a15a608688931128893543c2c69a8889874bca7a8611d1a287a7237529))))
(br 108
(k 7 19 0x1190ad14e0b292a4d42b4670f2ba92b1b65650f13f4a4b3895a6e2ae4a4524ab8538cf13e50d752ee879450c159c27d374bc27e6092f25c5d4a293d2b236c9aa228689f89f45c14e36c3d95a1e4ac9311624dc9592927a1174f5111824bcb5)
(br 135
(br 134
(br 96
(k 8 19 0x6055f1290b92325c52d1375d553016242a5a4dd2919a604a497127eaa9450949ba2944e82752f36e2c4528cd29c1dd7722eb084b44a4b74bc33427e32e1c92d4a4df9714bca756c2154d0b714e11a5f8468f25145194d544254a484a8da215430a715a2255708eb0210a5bc64a2e4a41925145b8ca554274568b72142142c945294174954bc10a528ba92a3c85388511627c5b88c94a10a4a82556f10a1865389e5886049b1722b45158305d16229d2d2a2548093294abb02554610a521429458c770b65485ad1729a4bcab91a1a145caba5a1621dc2c48d5d41ec4984292a5697e16211d1548c949077194a28c329c5289b90213614e49853aae4a8b297f16512a23a5494e2829b8b092d2624bc9bab65684d8a7093254bf0a996e4bd33334cf)
(k 9 21 0x1225684482a40533da50836fcd397114225a25a47a520ad51433c9d5341869494619ea18678464cf2665454d11e3347704b49f0a709695a4f827d2d33c4b46e91e31ebaa529785652f5144bc958b1146668214cf5340b150c6d9752b5514dc2de14a309791222a49f95a02fc968cb99a1b85fad6678a19625dc4b4a527e56897ac225e53aca15933d5145c04aa5e14e45c3bade56c4bcaf12611d4bcbf1b66786daa2568969512c42a64aca895b33c51a8632e47aae14d2862521e4cf1b64e8950a49291b64eaa214515125aad87a4c4678dd0a31551495d4c188913c5393325236c5041d5611611e41743aa520531fca48a70ad1ec3686215a9884492297818951374ab93a2955d05354519e37452abac08979570ac53450c4494d095292989625146e8a525e14a0db12aac9122c4a48a493a5e42c46d89508b4bc4e97267814e4ea5e5d4a49310cba8ab09514cc1420a12fca50a5302368dd4b43ca52428648aeaae14e5f8a30cf13a14a1552740bca512a30a53a52252b2aba12a3744e962978ac89b9624a45e96113a3755115b32e16156d5d1655dc574dd2929981742756129260ccf2a225ea185697e294518dd514a90254a28504c4ad62d69795ab79352aa678b11ba2940db2b424c5684ea2ea18368954bc5e42d97e678b11a222e6eaca25a4bc53836ccf55d5b0dbaa65dc2745397718d33334b7))
(k 9 22 0x27223e4e54d22e4c419e594ad067a5a254335395358513927416e96856a3e45c9ca8a55455c9c8b78c1272678db04e455d2b3356f2b65944e54726622eb08db5144b5430d1056ade2e5174bc0b9b5a564cd10227d2b03695a6da9a8c81192c4ac88914a969432a23054d25e5143051f2f44b43268c8232569b696a9a15aa18a90db4e414e2ee30d1f2548b93317a6682a49b97a334a34d410a51c9689a99a12a4cc8f8a6a8e19e668db4e42dcbd0cf25619e1469ca2e344ad8bd182ab88b9470cd4ac688bd50d19026456a2e96a5e5a82246793f1465dca39372ba13e609354b5290b288d09b15a5888b33c1529699a27c5e9ba09f97a9485c88c85696ac08bc8a75744aca4aa264c27d390890b633ca92fc274574c32a66d82b51705caaa46454cd11474fc9aa521a22f427c9314e4d53305a95545c2c28b856a6e278a533c29c5dc56d3f1552b65b8d14a4ab9170a709f91928653931266568d10c32f54713f22e56c958b933cbf09a99e4c44e8a6a8a5549f9b6968a282ea3baee2bc9aa3e45ca38b725a16e9988f97e0db142a28a2ae228a28a6da7e13a9597509d28aae845d474d4a699e056a8a54854a62294a717526a51c2951f344cd068aba4d46d8cd05e96e4d5330db33cdd4444c45f85f8cd0770bf0f68fa9a13a989432ae51c535490b723e3a92f1314a42525683daa65897a15726e5882dd2f09f4c52928e19a8f9a22ae47ca8a6a0cd2a44bc9f29c5bc5c85845c94ea393745c2522c4bd17e2e40b91021e44a94e26eba94909894e4dccd1af27c204bf51d1730450c13928ac095a2e42549d0ad55408c93a5b931254888f204a9725697e16e45a6a1112752f0569194d45085704cdad14355535274cd0bf2725249f14525e3349c8c103caea07129cb28a14bc254cd1324e89c8951cc2aa3252f2e42baa1854aae4e4286988a2aaa668b79436b45452f2b51733d1d))
(br 153
(br 134
(k 9 21 0x12944461c3a898aae928c4849a324a455c25cbf95725205e4997e9294d19209297eab89d14688a7e1b6338498a925a55ca69112525b85194e2aa2b4a9967096a9e3242c23253f554a29820cd27a27cc105ba3296951292ba8b189f95a9883da520ada6a5d4aa8ad55c94a3a16709725abf8584ad55c648568b38f666a7e2dd2511d5340aebb84b864b365dcb38bf1ec9e85693e19c8e8b7444cf0c10dd15a1454451d14a5544744751115a30464aae4e8bf0dd19c2f25282e4a504f1521744a95a4b8a28970a515a889020ae2040ae3689d10a2044a8a912e54cad55c304c933c46419e4f8ad15e2fc8e92e31e15a4b88e05799e4bace58819a12e5289530416cad33c2b4334a52fc294508d2a2255c850bf057936408b313e3780de4a982334630bf1925194e3361823e8b3865d5d54ca9088b1a1528e90a12532454d1d2aa5e4a494103e94e2b5193341d4548524b31a22b4cd2523044649514ab785943aa322e2aa866b72152889411552825c9294b41f42755d1890ad2968c9412529689695230459caf864ac25048ea8a19e1a52b4a509f5d4948d2a3a4285245241f15a32e9eaea504a292a152334694bfa5a5c45c48ca3a15a75c64966b289e911252252a494514a52cc19b731e2324449491d69412252b8e5956f5dc2c20ad4b5191724e89529212d29d5524a514474a289f19232eaa84e9124944a83195a5985395515a528aa8aaa5a9482b4529894b492955292474b11190b914e2d9251255240e5291254443348912d13a348853042744948eaba222494a4853992668a528a4b42cc4a4b0aa65699ed082c5492824a4dd1450c14954d2dd2f)
(k 9 21 0xa291d0b9494b7145272338970f630497a3e2521534742ce578670ad25c538c08568d117a2155b2ee5ba5a17a9285b99a97853a8a1a29c84fa8e16a0ad0951725b8814d5391354944952f11d12d55c669452724955309295a5153f33c3340cd1624e8b39022ceb08b94d44d5491b69ca3e19a4e42dc47cbd2ae5dc2f56717229d2f28e08124a4f8bd2ae9f89299e60a3204b95724cbd19e5dc24d5315213a689492ce334538db1492fc624a9817a494bf28c679263246d85a49a97e25a448af13a4f8518db19ad3815c3c94d26a6784b93e36c4943f5fc19e2444b49293e4a4bf09a94533c9299a3247b4fc3749e8bd19a28c6d96e1728e856c4a5250494ad25ca48b52a4494cd0a93253f0cd4f46e91d09e9ba2e49494515a47415754ca493a5a92512522455ca4925149574cf2cc2ae4745c8c913e4e8568ce2fcbd09e89691d5d45282b93955c9d3452f06694b29c3745e8b524a1baa9a5e11d2746793527e2985e892a923749a85e9b633852c670a736c6692f69c17e09f274bd0b94946e92e3d8c39a71dc4d42749a8932f45a8dd13516a1225e8b92725f81fca29252cc498a704d2745e8dd3344e41e4564b3ab623ac8a8a1266e8b934412e668b90cd2044e8dd5242b45e92536cb747d11))
(br 136
(k 9 27 0x4e40a755cb79b69b9752964fcac8af0ad45c51c51c9a97527423d5b1475445799a4bc0ad96f0b31372ae8695d1a2c98dd2bc1123758910d464b74bc16f1529bb121d4668a52da2e28c8b545c9d09d24c1a24e93256433425e13e60a2e5485495e13a22e27c5b95a15e5291219a4c8aa85295e1822d4ad09799a5b89f1b68c81fd1713ea394e9e82ae1829f8b551cbe96f2c213e5295323a334a72b615a4790d2a24bc25cb8833460b4a63d172b612e4994b2de51c59a7a5f84f48680929b9772bac988692e21a0af274bd2dc2e4bf5552f2ce17ab793918d2c29f96308c97ea389f9b60b327c14644a5e36cdd4a42d65540ea5690d11445a2e4e416f2b52f0dd0c6a7a27a268a51865684f5716a432e56b361824344089120c4349baaa15abf856955296a8a2e2eeb193928e2e8568b7a1a56c458ad9225553f23a2324f492856a1a6b44d84e93721a3a91d27c1ecae82e8aa8ad45c55d5b2523264a4a523a4e52f28e59cb189289113e5553f02e9390da2952f10411728a494ad13d2d48e9472522ea96598619374ac9a8a584c89f089152928b90a2a4a2e42c881294458ad9669f82d49927a5f4b0a56102544428b51a551c5ca2e1572d51d085434bf01d53f1864bc9cab65448e8a8a5614e5142b5371ba495171252322a26188ca3aa382a51723258ca3a7a0a74642b4a92ea20d0d33424466455d3f51427c7d0c495a42925145434aa8dd36ccf)
(br 134
(k 9 23 0x5455514a514c686d1462fc9e867a522fe8c8334cf27a47854889059537564544b91524c46d8bf2820d12b46695517e4f51755c33d7502ca959715645c49e841aa28b977282abad60a919a274ad95127aabac227a8c89ba5212b1b451845c2cccf2ea5dd7f11955448819eb293726a589852ee958bf18d56c5193d1b6ab92953ca596e18d33c5bcb194b146374a8a2e28a549370598a910a588bf14a28c19ab7a3222e2953d2b6ab8678a91192fda906d2e46352930417267894ab61176349f1462453f1592320c497155cac94b20cb0aaa0da0cd29c678a92c2aa8aa9622142baaa9463a83f8b75fc5d464cbaaaa3049105fd8d0d22de4499e2a4274b90cf4dc6447105794a25c15e548a5106204cf29c4f464d5927e15e12e564cf1fc518b8aae16e55cc6b322de5649f889584635411572a4274b956cad0911720c12dc4282e8378b12dc9119e14e5faaa0a525c2cccf1b465c67d372ce518a9a7e0e229c28c6e8c12ee59c214488a32dc538cf5545f93e0b113ac68a766d294bc1720bf17259c6d1b62c58d26e1623345f56155c585892622de0668a9225b51726845fa8aac8166569122942ca4499a0b2ab93f06d2e4214564cd13e9b8c11fccf12228d25)
(k 9 23 0x1151725e368b32b44ac4bc0e6b893f54cb3185514059aa6568cd1cd1717217e40ade14e1652c4408b90ba8b9450453349d04796626a24a5983ba7e5f845cb7a5e15a9f93513c29cb108b1666696a167494408aba5e0ad64cb7029d2f28acb88f2ee4f9350a98974e4bb97f53d5b0a299a1b4db33c5e81255144fa2e36ca716e15a2f41fc5297e58830545162166408cd14536ccf05a9712ca3226d8c326a174cf14e19e668bd17228c8f04b96214e66813ebe9625bca299e50c528b517a4ea8e8c9372a231e2749b89915705491e1669b8568a95a45c8bd097274db2ea52c5182b5572fcb70cf17146451a9a2ae9c8c10ad4bc55c9c82f4b918217325630a98ade2c44e4bf13e5393751c554a98b54bc13a09a296aaa5e5b88d09d17e60865c9d4e455cb513760455c9c99a67a2e8e859c28e8cb0a2f4ac9ad55c29cc102dc2d4814bca59634644bd5954cb094315305c5172cc478bd1cc6d937494274a194726e564d12ba2a495a7a0568bd4bd531a228c2ccc12ba4fca39352724dd29)))))))
(k 1 0 0x0)))))))
(br 167
(br 111
(br 112
(k 9 27 0x15309d36c2c6574bb92d54c5d93713e05b89f534b3a1e4ad332d65442dcdb12e2cc9f82c43da1e5046a9b334e54c4389f2d69885cabe56d3513104992d43c4f9372b69a9331ca36c4b92b51c9e82942f5311b614aa485e8b730614d2dc9a86d262324db05b9b64f89895b1b6589421b61b6959363a409d21cbd2e50f27e39459a5228e244cf25e4841729694905b8a12ec4bab65bca285252f4f45049d12f4c4176ad9554d44995127e13d2b65d8db0aa8c9484af8b910a5649a9532b658ccf4dc165224db4ac2e65795535e2f419ea495509f1769a9614b4a88db17757c9593f262998ad844a664fc9593d10a5849aa9a0969b656d412668784bccf16e10e4bcbd0b92fc5f4a11b613f3245b8b317e2e4274a109317e1ac5d97a9a82a867896a5e25e5f8c29b6428c96d4302a998f6542e4978cf067266968af13e16e21c5e89d5b42dc43da55244982e87925643d3712e5285282fca51b64bc50a5a2f47502dac6a6666d770bb43c4bd970bf1722ec5685da5e2ccb70b4a5e56c9a96361c21cb3a864fc2ec3685c9121725993f4ac4b84852b0a5a569787b12633cdb96321e0972b4db4dd650cf3552943447c2925996e27c998b104bc4c88528e8f83f92e614bb8af1465b83d8971ca0961ecb327411f2dc9506d12e428d51ca588bb2e45dc9989d0b719a1725251f0649264389f5342e44a93729a588a68b361416247c9751c0da4854d2a25d9a211e0d14dd4d19215eb492b36c7484843f96e12d2c48f9662ec5dc9316936cad09f2662a24d48fa5e1492fcba8a4a5e5cc8fa8e1532fa9988b13543c54d1f24c1492cc9d1024a4748bf04e88b254254692523943948515e2f421472a5a5c96e15a6da620ad04291f18cb92541352549495a2e5531491494844f9162921729a95725a4dc4d4af1371dcb30cd1652b4968b116e23cdb33d1d)
(br 116
(k 1 0 0x0)
(br 118
(k 7 17 0x6052927a4b4a09252924e44a49691d24a64895a6212b4749ba422629784dd6b2b62c4475412964c52306689b8874ac5892f484929412b22424c95527217a4ad3145455c51d1d1294bc3e89b1b624652c1a4ad0ad094a464cc879424bc7289497a408911231366482d45f90e2f421cb1274c314b11d48d3705e8851224bc538991922cd2906d0a32f5231471868799a24217a9b98f15b4a42fc9d2bd19)
(br 135
(k 8 20 0xb8a721332c4a98a5494a69592ae24c3454925a09b2c42c49a9a25353106893d2a6594acab65ad2310d1494ccb5a5205c97e8f843a1a524a093930c2f44ad230bb25617633424c8f13627c2dcc30c33141fcb3a561ad2e4a74a50d12b0f6689921928c822c2a65f9491928f97b2d65e8b300b12e48b2f5232a616e4dca1a2a176598918b7a624f9a216e8ca3a0b94342ec9516612a54cb12326a8354c315b26214d27c5196209f34e9887b192224334a3a6e4d8569222ec4b4c3131176438b71312fc2c4d54a4db)
(br 109
(k 5 15 0x23a9098a5248c8a10a5a3a9b8252aba3a4388ea6a56c474cd1862bc9992b)
(br 106
(k 8 19 0x47c599152a64fc7296252408b4755329226c9a86796694848c6794e4a433d1d12616b2a623a3d95b2c4a589199e1624d85649496252824d1d4c45d98a1628c828e9189b0915c4a130d211ba11d07b48c9508e93533c5d96630c2f48708745454c4d4bd01d92ea38c34a423e9894b22aa893f02ed3d48c24421cbb4a50d11529656c99a9216608148c9892943519052d1d11d4d4cf0b10a1986458a709baa64b49b11967c4d53351c25a55d1d2b69188c82f92928e96817d2d48c30c918ee232bd891aca186b98a1ad60eead88ea96266a489aa3e5da42394b90b91512bca395319a172618a993652469ca112314a17626ca597217653a1a0c3126554a08a1204a5a6a394c9)
(br 110
(k 6 14 0x9726d3f26e56c24a135166b988b4c48c962525151ca13709ca6652571125504b2a2a09a96526d152ae2d54313d52cd1094a2a4fc9aa46106344729720e5186554489720b955ca492d4e44a5312824650d)
(k 9 21 0x1922c4c194d17a1720a325e3028684bc6d4acb912f2bc9e8a699a64822ca325e0f20f65197a254c506288e52c4ac488af25cbf0c918a18a2545694513f1863584ac970ee5f96f2f49901ac7b16e5c8a58d24bcd109e8ad90212e4e8c930c6682fac593f2eeae94b0be25c5c4d10b89929584acc912b18cb72e4b14645989885392f464136978ad95a5850d153246a3843454c0ec459535ec5d99252d2f27e0c519c488bb2cc52c0b35754b15d22d2308b0f64850d119454bd02f5194bd472e4cf1391a22fd3510d2a62445894b0cf16a19e86a4616333c13f2c4b928e2462e4b394930c95a32484c51ca06298633cad8b714e27a9185ba960f24883149712f25a242a199e0f69186052318c54c4b92f30c494b72e454c33c8b06d48c5dc4d98652852d2f2a64846199a868a98b894b12f464a394315d26a54d232e452d4519a5e8618618af434a9921062a1a2dd2f4ac729921195dca397e948948b698633c29628e5dc48d3f2c4851294bc4c4b703890a4e8cf07f0a32744a52f19a3297a2d42c414b4fd712e454c16261817cb133c2c45751948c30c499464583da5e15d1624a4cf34e4bd4b1765e818f33d4b1760f2ac92f2f466a9218f0ee524a98a328e334c34acc504b8a728e98866a322dc46448ca181064598a989392e45b825d1916e4c497a9618f28e8c94925e54d2b1571512dcb31762b4bd2542c428e1ccc30f6091a568c8b714a4c84644892a5258b12314b27e246a9b1628e048a8e2949730c51d290ce958296989392921ec458fe5b9725e8478b9334264b32fc1552f4b929226d351ca12e0b925cbd25651c51c17a3b97625c12eae97152c63ca39574ad23095a46538918972563255302ecbd116408b912352c0bd19a3f8d617c599230ea29d2b0e60989725e87554cb709705c82fa562cc3b87b2962ec18b2e5515644acaf2f45384a8b94652307d136498b72c4d14751f))))))))
(br 114
(k 1 0 0x0)
(br 118
(br 135
(br 102
(br 116
(k 8 17 0x4dc9f14a1fcc11922d43b810e3598a1f4508c90ee4984747722e4b45ac870991422ae9691d16c21d1504c8429297e10e578a39575ec2b650856c870894dc9f12a2644e8771462a402f21ca997756c29851d5350caf057a5a648f615e1260a6a8e59d7b22e578f60ee6086b16a1d85285f85052d1292fc91a8e5dc8e95756c9b85f95b27c2465fad6c585085089f1462a4872ae14222e5f86e13205caf04e89f4544994d0ca3b85288d126338579922d402e8b8af2ae0dc3b8e64d80ee9694257c3789b0a683b5dccd8a69434b42e6a695b0fa9b96727c1dc9313213626547047294294a3a4a2ce9983b89694527d15050a2a56c11ca5474bb)
(br 96
(k 9 22 0x3b92517a0d622e2daa48c6a8a95892aa65544dd330b48865dc8a8315615b59d2b60ba29252a9a0864d4525252f40f6a99175cca103dac2554629894b430c31aae0d11863585da8625a2c8449391c44547d166145524152958599769698a0a525226cada5a55d3d0692861dd21204224509b625224632494822ab6a5214264a9aa48b0aaa13308d5244496910a9489589b2f4b292d07b14e0f6509924852511715536d5712550c30c16b4954954c4953314936c36d5b2869c8a483b8f61f430ca108d242b283d8db5cc4cc27c7b4e449418692ad65e8aa86b0fa2c2508aa8a12f4a31171b6ab855d2150cd127453449495a922928b89589594314d4552d28a11751445d6b1864dc6d93328692a7215345c9594d324136a296b22a0813444d98929a9694348c48c13a19d232862056112d51cab891a2e4dd210d095f1b624a4dcc4a661455acbd24219ca118a02fccaa8a5094d0ee2cca381eca14cc42a4a3149e8816041362a65292511a112429420d454c928d63243258b092942598c52faa4813351ca9a9229261942324aaac208e9c8344918cea92b083398a4f44dcdb0d14e52d1ad18636d574a465)
(k 9 23 0x45c10e515212b2b58a984aab615b4b48c9120aa8cda2ea98873443452b12b50c90a2a2d636cad92b4a411245c8106f08927c5894d12632553044aa631495a52266025a8b90217639a2a56cd1232534488c9162a98f6090854c775245e92d344144a71262924b45e9128a93a4c84987b13a2a60bb34458a2a50d1718636c7116b1b614e4dd534fc59a72094861a7e1463155b4e4368a5344a692323a13523a9c8b314e4dcb114232485045d3918695aae2a65ac9c9572660bb17a48457a2a1125f838a9a24c9d0bb06754c0eca18f63993f0c0a5291853453aa62529195726e4d85cd53064a9a07e19c5ad691661ed5319454d63052545195230230ca6d84dc654cca1859891a8a60cbd9732c62640ce919a250c2cc2ea508d127250d1719229d5309b1262ec6d92b4dc73094a4627e0d652852a463d86daae14c5989fa864e90a16b5241ac919431230d62fd2b0831665893a2a4a083da420a154c55d5518a62c45d7316714915295a462cc99a5202f5171662955310e4e861a561a29192126c51c4ad1712321cdb28d25)))
(br 142
(k 8 19 0x3451516b64cbb9691470909b2524ab2b46182acc293f344598b12ca518afab645c1a216628d4917102c47b4659107d345730ab15a9f8d94e43686ca2a29553119096946a195b2d6524b1ac21475cc96a6614a1869f88c89c855ad25996527e14a6caa62a651d3349409ea926486396b3652514925a51863a4256d2314316656d570c716b1ac07b4dc3397e1262544b4d107b2b4c714e55d5b0851522bca503793925a3b8a90a906e2ee3b8f628a529762721565292d04894a5d98a09fad2968a09433325d4c99455842a57133a16214e5f8c75252313318e2ac308a115a13331cb10b114e2b4bb454e9)
(br 97
(k 9 22 0xb104f54948c2548c9494fc449921923384e97e1573252908712b324c506d1625388a8b38a1a7a2c42c98e1434ac0ac6b1365383f2ae4dc21c48ca19672fc9e89b19c4ac9498a688143454949215ac9985095636d4727e48ccb8558b4a722958708910d50d671391433446282a5232529594e16228651c91ad60a74e52b1b6a689580d655a86272959a226c4854d17a4a4c72ae23248451cb116f11c0cea3952256cb85e98e55c21a9092929c27455d292a622aa38428af31c55c6393610e6d86391513954cab9232acd1494a315f051aa61a291a925cc2425492b162a68af1561461765ad4730e59c6d88e34e998538ab50c5ad7707b26627d3718355c2d64188689ca524d84dd4d4acab85ac7b2aea18ce14d464948a6a421671f428cbd08e435252862f65798e56824a9e8b1256a08c90a3067162484439361ecbd8bb2b22fe1412c49494e14e4390a36c24ac59794ac19c4a4874cc1e4494948918bb4841624d96f2f64cd0d1b63482c469164ad1291b65649093718e2143e9392f268a921392829289193314150d3d06b4a44f44e462d291565182d87b50c5d92b069564d113d24a0ab2a49ea86908519b69684ac6714eab84e495894a4a25a4349298e4d84d9060de21c8904e28e2383da6e12551d432ae1362a62a6b39474e459d232ae50c26c7b09b25248d6b04490d26d4119c26c28c6da8e22a5149188128212b4e4ab252438aaa6e0ceab9a25e802d9365196b48cab9430a71e44f95359c9580e23d96b2ae2ae29d2b4a4a1843a82ac8564a190e2b24f93704554921c9d21aba8a185948745427455a562ed210949452564948717655cdb284c1)
(k 9 29 0x2a52d12d29222a48cc49470b3a9254839a82929a255c59d4d1234342a5431170269822b44554948d21022a4f88d0875052510a509210bd28c4088912218a304a914927a6892d2ae94812529d2325211c851491a456c670ad97748ca9aca292ab94726e74829c4a4db19236451d21286a686389b14756c6da4617650c3249b1b68b88c83da7a14748d2128636c9f021a308ad6049682ac45d694542252d345432a64ccad92923236ca315927a4842ac344345474542d618e558aaa7aa98bf4642ad210bf4a49904c85393718e4d86b54c5d87b1564983d86b21c0d127a4c8bf162a98630d613e3d8871532ac850892862323447b12909925aba9912b24851545c2241ecad36c2c455844859d911915ac8c92925a286b995b4549f9a20f62d255a4226c998999b62cca34e450c50c9495aab81432ed1730e59c2ec6b2fe22e3386318e29c49aa621c3445994d22aa38a1abe13928a54ca49a25042751906b4a56b08758c51d330d113e4d85484d99255853868a524b427a3d92d3244f49b48c026d155ad9309b19d531532ec3445f9170d9252b48f61a2528b305d97d454a98c726a2cca6a864fc1ed3307b1b21929489b48c9909488522e3d97f2c65acab9b61362c648445c9d14321c4f85b1366888a8bd0448d663807751cc722e27cd12545a4a69232a64a4c52ac9989c9b65184d8285191923446caa61362cd1716b48c484499762a62ec90963266318509b656a4a1752248a8428a380dd5b1ec4d95a5544a8a118a2952908513916a8c8a118a45cab0629672ac2acc70b5a2aa38a70c926d250649362ee22a438470d91ec21c2fc7b19c4d93f2ae29d5b0ab22e0b52ad151b23243db160f609a24a15662b024a48907f2d45dd3f0b51924daf69683683d82a46293d21a2749f15618a64aee3b8a50a529cbb01ed475ec6384b0b666c31d5b1472ed333a4af))))
(br 134
(k 9 28 0x18209ba5e50c439861829891d2842d87712636c30410e176555292a431cc11620a14a4c912e978b48c13a42d221c6387726e61a420b4acad0856a421195949d474305314cc5746395e15a18e998c117a2bc7496a1522bc5a8a59820749194cc64ac2012e94a3a48474a6629d612845897b2d6604a094b1829786da6e25e98aae030ce913e9492123a999315441734842fe908306bfa4228ca12c655c428bd52caa91d2a69785851d3a4a0a8a25229414b2845495a15a4987b0ad5fc5acad965474594c94bc59cd499516a0ad19256d2f0a58c54bcbaaca5ac1cc9b89763c4a44c49726ec9827d2f15a58cc993112eb08a9284a88535651dcc103d93636caf1290618929a726cc92c65541462be5149752cb393727c4857503d992a698214d48494830529242a59192b4242a5a5e2ea3240ea908c9252a6890a5e4dd5b061961304db4cc15a15a3d8b11b65799f3264bc498c150c474e948c0ab0a595a244c14842b54348c9b9252ae2b6302bd9d29f84bd4b14917a17a9494d1821269087726e2325795728a4944bcb9a3a18252cdd2629994327e9c9170588949524942c494a5e4e42425892f29618e2529193f2a4999394648b95a063a725545693f0a4a329196215525e27c5892930cb38a52a42c51728c494525392a24849484bd812ca22ea4a6256c9f89ca8609797a9ca66302294b292115a918b094327e4cc4195526214b48d291764e42a44dc4e4c72f44dcad14e28214e94942979866082944a45793521d330af31c538a5a2e4fc29d233a51509c89b05faa22b4aca4a4844845da5e286b8a3a2a29b8bf96b04893629a368ab12352c5d8833049f94323a4e45343048723a2f52f4c4d9)
(br 138
(k 9 29 0x1312c426e2fa6651461826ca3282918989331a448c730bf45c359210d91291865149891727ca3883266438565332f65ccc99530a928cb58b5a2e2664a4a08c328a1294cc252998a32824d8c3326bd858ad64dc7b2c64fc358ab0b32d66744fd670a3186c5861aaa51d2317652d2525647421c6186c929146aa9630b38aaa666092551c5d91d050936364a886b07f52cad8bb2424c85e94b0328732964c8c724a6ca62262958b28bd11d3644dc8b894ab21a4a11292cc3e95a9785682c463abe1b52f1410814bc8528e28a8e84acc726e2aca48ad264ba94a252344a088ba621313641ed294bc19ca31290d11b24c8a321c3446c93147415a8e93148452c979592662f4b292d1595046c8a524213227c4193325245c559634c4358bb256608998c730d4311d1534bcad94b0d924231c4397f0f628d3f12f23a6449094b4dc5253314b2a62c51706ca3a21c3645e88526668a8a2329282ce6c921296544992662a68b9254c4264928a59594c456c6ca5e1b25683454916a4b5171334749b131181344c30a3a864a4af8cf13e2968b84daa656c26d33282266a28969861b24cc9892128a6453714b266979824ad3912525ea68295453a4668af)
(k 9 28 0x1252321a24649b15658c6d8ad2d656ca594529a266a193f12d232958969d230408718a748b11922645695116a4651d12e6046682a64dd33335252ba5349794b182515230c12968b821c8c92926a31cbe95f52c9288d28251c8e826451a3236d532e656ca18989194cc52d2f28a182618cd15e4fc4652b4e4156919990968c33152914d5148c84a52b55c4ad370c14e42ae959370f652d2512326458414555cdb29a48cb292d3042ac991452bc28aa5a4a29436cad45c48c95a3a4bd210928b397916651c538731024dc4e89598e97855a861432b47b2944389e84f5252b404acc710cca95a5294710e2449e8994bcb0a463047493926a12f4dc28e27c4ea5e4c862c30ebfa96928a29614bcad83046485589d2644fa4ab5a4655c9f84ca5609f4854d27250c2ace94c41312726388115555ca18752de3e89d15604e8faa89310c714e5885897e162a080fa4893110e2c4a704998e4d86397e4ca4a08515613a5f959494aa8928e6204a10b53742a4494b12721d44bca51562ecd113f06ea86588688b14e4495490b115150c790af962c18504c7484256a289098e1454ad512a64e41ec1ec9914e57d6b04ba8a33cbb4bc2a254c650e62746395b2fcad474d9))))
(br 116
(br 108
(k 8 23 0x2b42049a98a2d44ea3e23c52847c186a681b4b91868b85ca9613147d2f2aa1729194511e52a4a2342949d0a52d45682ad310c30c354c13655afa5bd1f2c21731025293508126a8f9725542929aa96098935294a6a2ea189aa461725848f8618ab2f65d843a62978a691e2464d5454542b62742ad1717652ca0a6218a454c34642962e525246304a689d1b629a628ad0c54c53729c23c628989222745698e0928b10a72045a8950ee31d592e46294d04e94a8c94143c08f2ec5651f2928a95529650c3b87f27e5048791726e13d23d1924631cd5)
(br 135
(br 134
(br 102
(k 8 20 0xb21c1722464a96e15633a3e23e9e95522e4dc2b48a84a915204928a316a25a1dcab95622e5082d96e117454af1550ea9b85d97e0ee2051f0370772aaa086f0812468b8b524a5949308f08f2ac1a25b9171ac305370771ec5acbf1a5290d10d12dc1264389d5645257d1575c44944f4a496147c43aa64dc5ac2fd2526e8b8478b715e0d124aa997e17e9b86886a2922dd1f07b2ca1764f868ab65553d4a4a505293d26c5b86b2b650c5044a5250bb3448f0b712614a5d98b4cc5ac928ab9a24f4bf17b0ad94a4fc1acc11a25b89b1251dd1f47406b5dcb391e047ab662cb58d616cb70bb1dc11e408b71411ac3b8c12ac1565ba8624a4a424d334dc1562bc6ed151dc7b08a8ee1fcab91710e2549b3242461dcbb0bb2bcd5)
(br 142
(k 8 17 0x10e4789b24a1429b8b705493e54c294af29c053a325c545137027ca52142eca290253853ade2fd693040d2a9255c8112627c688af29417eb98b92746aa729e85cca29551aa272ba9651393053d0612a4ae96224a344534608b70bf294578d54e414a5ad3912a2baca95555c2dd652929484e8ad89b2a42ac852de0bf2945b976182c5a66292232998b082dd255056906a952cc85d8bb93e09f29c8b16961c28c9eaae1dc16e52aa62d25253f5145748c9695d40ee5d8a904f4a75a48513d28214e9993f0eea281dcbb2fcc104f8ce05ec68b0e2788b13e5294e12a294ae88f17e1ac5ed732dc56cb9a7e2663d8d54e51f)
(k 9 25 0x48c55c5a4b09c12e21b4ab84b5345193d171232a9a3e2b627cb39262721029189e9692a6c493721413f06498e2a48a9335dd5b2a6494b386490e4786fd732665f84a423d1556c8b94914c2a24f4bf50cc587717b2ce8f822e4a84693e033926554a993f574b12d43b8a910204985393a2f8354549f83daf656c448b53249b024a6488756c528a923ca188a9361625f8b616210e4a8b70ee31c23e15d0fa5fc7717c9d1122445a8a511e6483b8c90be45c812ac22a12292aa6584b28a50a72b450c514ad5044a88a8913544f8a084fd41354a903ba4a1028f89b0952dcb12ecaf0b9a4ab58515230509870a148c4552568445d711825049b95152410a5255115722aae8a49824e5290b8891a9a2668a95926e1022a2ae8b14a5492822921028aa2e4980f6a8a522528a8c4a4a5782c5232b23246a89ea824dca9858a2e4e4156538b714a12a15e3244d96a16a6155114a4982bcb53542b4750a74e4494ae8a51aa58a520509261362ee45c930eaa697d234284438c71ec1dc14253a525f4acaa609329cb109316212a5d95e2666aa2ac082c44544d97b24c31c5b8b10deb780de6393723c6a8b116ead8478bf15e1dcbb0bb13623c8b4a41769f8478bf4541168a8bb29426c5b937162ada4ab98578751620ee0ab23c23cd534edd9760ee274354a283ba2a11c2c49d12657b361152bc3585893622c6705d8b55dcbf0a995f28257b1627e5055b0af0eeab811a3b8ae91615656abe1bc2fc6b04947714acd86d15222c9b129282bd859d532ec54d5b29c1924582f27e12622c8f06b2ac2b4a717e2f62ac254c11dcb747cb9)))
(br 104
(k 9 19 0x13725227aa294a24415d51c4c4a716e2a4a512a2342949d47c294690ee28414a54c9bab213313227c891822b4224b706b5ac574ab03b8a496ea295524a2a60d29285aa7a5f8b78bf4dcbb4a447c49529102099495455042fc2852523e4e99a02fa10222a925d8a29122742089ba6694823c9197626e9882fd5327e44932668c9162968b2941045cada82b799a25a9b8448a554c588c702fa9b92311a091205494b4cd2ca294a8a5210a28e66aba12d4a55514109d0692942946d4a49681d45293e1a4a992533545141027d2d24a224cd18248c9c8ae94a948b11922fa4c45895f28e54c4a4a5192a2a7a62817ca08a50da4b41b452922629250f6282608b546427e16abb96912956d2d112294e109489fa8a5d4ad8a555c2853903b8b713d5155714a60816e9e85589f9422dd292663b99a157334a2939674246628669423485741accd31433448d452ec252a28cd1dc132a2a7a2a4315390a728458a9204e9824a89f8ababa2dc9c85395f2ee17e23c5390e2dcbb56c918ba9230c1204a28b74cc12a949232342ac5f89193e2dccd13111a21c2584f82faaea62ad81249f4fcbc8adade4cc811322c452498a4662a5a2921764a83b84a9821f4468608ea13d5146d2dc2442294e176928a29622460c1244a72ee6282553f18227e9195b12355c9d15b12a58c539872ee14e3889d03599a26d5708e2a4a50c114a5644592317b2dc3b8234a529c6747d1d)
(br 99
(k 9 23 0x22a17e18a25224c988b14543d972b985352508b03a8c94545a9311264781aca73149b85897e5ca9209d4956514d04e8b885b4541264396292894a6628e9889504e8f65684798a11e2fab650c3b8a71565782e617328aaeab69495e6a808a9623d8811262746297e66cc596b28615a262282929491aa3d8c523c25894956578a71171ac2c48b4b408a8b6ad82b4204548c90c95755b1533548f17e2ac7b00e48710212c3997e588c508a91e2fc6289509645c5592628e3b8a72bc3146b12d22d1909510a18a06b0a72fcc526e0ed4928617e8b92615305c8ad23c3d8ac8d629d4956c524ab71c126a485b09307d182a48872acbd84631654c9f829d8b09317e25253ad6a497b1dc266428a48c28a4a46254c516f24d451652625497504fc510caa4a2a4e59d15d2722724f45ca2a508156998c12724e8930408be0fa60923122628d509b93a14e2bab293f14948c9998a17b2443596b2b6949620c516c3588b9261232ac438ee0f65fa2a96823c5f9331721ec9d27a674a48b108f3145395e8e8e1)
(br 139
(k 9 27 0x1224f40a74949ea6228213129cc91324e845a6e2725c98a38431413922c4d8ab4953d0b113915262a622b4a50a395e4f47096a0f613e4d99a0ab2f62dc13952481172608af126528cd0b296915e5cca717e4e813e9e936156262b294e1365f84994a6289e87b5e51d04f4af16a15e2245ac933340feae9394745ecb5ba60c5334382b59263856f0588ee1786b16b51c2148726c5b8116274b915e5245a889614495310a55449188e9825382751d27a0f666a6e27216e27ccd1731369e83351d3024e45cc3357b2469e9025f826cc105598a26ca70f61825b97717e1361ec5b99a22426d3f0cda921369f95e0fe304e104d97e91a5a94852457827d490cb96b524b98fe4e45ad310af4952905249287d2ba2159707b62c468b52bc548950175bcab0e11264e95307f0cd92a579230af4941fd6f6fc1dc9f87b12654c2f16b51c31451c9d2e45bc8726c358b719d2625942e4b995313a0b9525292868e8498205291732c446850b6624c609724b412913ab98c516e4b4270d984e5fc934748b15e1922923049ea3a4c43043499d30229262c5f2e44e8534d783b9af2a2b5a924e492a5211d4b44eaf648c9b15915f47433254c6089693158c588b747491a92284c0860860a62b28a486088e95a24c2b4b110a15a468ee5c956538262bd8b91ec5796529229c35818a53902102b08930cd2e424c9f26c24c9d2fd15)
(k 9 23 0x56c3841fd1d05fab626ccd4a4a88ad83ba522ac4598a17e524508b115e1dc4da4a16e59c54cd397721d15016211e3d8c54dc4316e55c57ab62ac45b0605b97ead8af2ce55c4d83602323c5244b51d0cd10219a8aab225a19a8e8ba1292143352d48c1f45245fa525284d93755c5790e2d6204508629254a4a8862a2a0de608b11c23b89683991e5b97618a0772dc529310b606294d22abb9872e6384770b74c4aeb224a9c70775245dd6d19b56c614a2915246b381dd732ba61cada4a062a523baae8f8b98b98c52669284957d1025640af2545c92515617e52a3a2d46696e2b26a96147c18248c2d692aa6514aa8a2a9ab4961282b285cc3051f4746a94129a9c84dc355a12721828f86a8ad96ea0a3a3852d2a208eab28f82dc54cbb47d4d14d2b2b882ecad96b2e25baca59c2dd2312d2462e4b890e494475390b0a3ece85dd535cca8a2a18a16347c969150a559413a2ed151773145c862a6e1ad56cb1a3ebe8d5474a889b9654cd310a507d07d2bc91a9a29a989411414b47088f8b716209b1729188704d88729c5c9822725298a102bc898aca0bf18b4c49f94a262968a112d2ee2dcc1454455590f68e85c857a66514474a29514942e53125a5046d02ec514a9a2a5ba3e18a4747092d16e2eca091e1264d85894e4a824cb91822c45384097e4685c82e5230a74549f9450b930498a3a568575151412e4b50c111524ca093124a0ea9988f89914a384a0a8e24a24a8e88e9326299a2629ba9254919)))))
(br 138
(br 134
(br 97
(k 9 23 0x26a4fc4652912918e26a8c98718154caa9692be5343ba6627c5b8bf0a692914a0c15ed354ccb599e2b62ecaf29610e26629ab298e0c098e508a695e9f89996e26a9695b4ac4fc9a92d5cc11613667af627cb2815b2248f13e33c539430c794e559426389697611e58458894a5aa585397e09514254c4397668c4f87b18e184558508c752c588bf2bc33d2b4bc31e294588b71920af54c949aa595330c14d4b5894ae652d490136438b10b6cd98b18eb788b15665ca194b16e2bc3b87f0ab1ac5540ee5549b12d21563326136bd9431420c94a4968b2aaa15652a963165794e0fe0fe4d82c58308916222a9614b214968af2f65397e12552c554a58358c94b56f17e2bd2b45c2dc5382354d2322b45a4a996e1765799214d142b49732942dc8c96215e5344cd7716eaf8a69aa2deac80fe9689f11662c55b6e0fe5d85b88e16e3b8a723208d182ad88b27e2ed872e69a84fcb726a95833e5399369c559a32c627c2e58736e65c56d771164ad2f0a70fe4b43b82047f16a28cab3265bc26dbb07f22c2552b45d1f)
(br 102
(k 8 16 0x5fa2ea88bb89f20460445d2d4ac0ee8b8d20478d24d4918b74a5331290cf48c33cb70ab45c95a7e171182b992d0cf0932fc43840a6694a5e18207328460ace5448ba3e16b24c1121fd171692049997e1424388f0d20ce21caf16e25e159292b4a2e2c2a98b715b5f42bea9a6a26a9ea3e05090e2986f09b22ccf29423c5245c91f0452ec7717321c33c8b88b9351a4b287b08722e9795e08faa64096e14926c338b725e45cc13240c621c7f05c902478408c211615a4d8ea22447c998af33cd5)
(br 92
(k 9 27 0x1922344944bc8baca1175952b2aa4f55d1aab48b293d1249a942d082bc8b8d55a425292b624fca293d23e6649aae62b419225233c6a93d26ab98ad6842c46a95e47c61011ab48c91aad094238847c578955a45a57d02aad2648d526a40818454b4205dad22d4ada5e4a49a96f2961dc639175cc45c4ac8b92f31cb4aca2f614330e5cd7b1624d49192b2de12a9fb428f86395a06916247caf97b1655a46ab422b5d1067d6514d5cca10d54d42babd9232de4ac9f93547dc10af0b147c31d731aa2d4710a315e0da8f8a9205591331aa28c2d2a69592fa26a2d8d547ca299d02eca118e33c9493f24ad085fa2e05fb46d09c122e8fae69c9791290d5040ad28f9252ca5648b96b2964d49f9290a15cda11b148c1843695aa4818e46977256568af2ca11f45c469622929485fae617b4d4d5165117326948d52aaaeaa20815242fd7323e1494cc4cd1f22e2d44a4c723419e8f88f94e2929992b11f4bc8b94a608072b499f15f08b8dacf8af962ac939284159284b596231d7316b33e1e45a836ad224ca48ea0b105a942cf89315e2deb985a8eaac9395f456891aa22d228a4cc9796967c56aca08b072a69820a714d33c5b88513d29214ea6a3e528aca2e0b628c9520457457c978a122e48cae97333e09d0e429c810a74bc8bad22d419eb48b72ca48c5794931c4e4b48811c54d0c72c45a57d2a246857895825ea69952564f56933c5651727e5092309991a5cd3905348b272b489c85514d2b48147c574b981a95a4e45a8c20da0a7534aa9421857d0a11c42b29592326647cb10a692f5a4569455944cc23456a3e5646395d27e45cb9a9264826d2314e5f4578bd82855d2b636a5e13629d172569489781d4a11929995f35581)
(k 9 22 0x2beb29231350a306790233abe4f4604b8aa6171534b0ad213e2dc3394d30e91a3e26a24c8714d4fc040ad22c51f272538874bc069129234a1684324d505394214e4487d11a1844ab02169284a512517e0a945ca711e30e22e2eca72845b87e1171c45f85892a27c2a84cd2f28a4ac8bb021122fc4103f16e1482a9170bf18e958b51aa50864a3eb88948c914a2ec638cf2ca0ee8f8b70a70b6a2e2b29284694e22e529923029494229ab080da5f86233256c9b1992b69585b4adb3229d1f12d0a74a4c3955604b10538c91c479045d592c4b09520acb021268b9552324a424d612c4256464b1534142638771362d4c90c72a4611aaae814aae85f87714e58a2e2dc4a4c726a33c8f8ae9aaa8833d2b25e2962968b8935243545289313611e5bab62524a833c97936538bb2b42c4285592525a44a42944bcbb14662c949425395b0b114b45d490a592b2661bc2c4a71592a5a128ae0816e29c790a745c56d292b4ac87d0aa21c1f4ac93a2524d46115b16d4d4a28a51625485d9aab084d856d8f29c958a59421f45b8a59532568b8b695b16f0fa2c4b70b4a325391747d71033d532fa284b393f0fa3363b93616c5f8b706494e354bb12f2ac2fd170bf1172552b604812bc24a8f892854d1f1dcad88718e52c2b652c8f15a2842965897e26d2f11f4fc4fd5109b0bf0bf1ec558952dea58a994962d172bd73))))
(k 9 29 0x584a70de2bc3b81243b94e0ee55829d711564949790eb485b05a43c9aa5cc9b1462b4588c11862ac2ac8b2fe49422ca705582ad6326ca58a724a578c11863b84b46494e318fe10e1365785b07f14e31430d2d14b2e47705a94e458a11b44982049b15629d1f1450a6af60eea489ab1e18d4711612f4d57105ed352d6a3ace1454bd5d0e1292a9896a9649431ea285b2f62d54308c94711e9684d4a12b22c4a392d262a486aace25a5255d14913629c478a50e163d530ee59533167142334678a714d2bc458772c61634b49893352433c5787114e4b55305c8cf0cf57ca48a694e2ce5788b0545452f66a8ee4653561ccb899aee047b1e9a94d30ea392547c0bb47d450b986d4d42d9652b2474af16a28c59d3332e2e6a68cf2ee9f89685c95e2d4a492508b29c2d8a31828b9522fc5b852c0fe2994211a2f87b0ab1dc52cad07627e478a894e5788b0d60730d6ad96b27e1dc3d86f1161160732843b93326222cab17c26253a9233c29c1a4ad0ee14e2d4a12d6478af30c708bf10e2e4c72462544f92b))
(br 153
(br 134
(br 97
(k 8 19 0x1252562bc302978b72ec2bccf029d8f122578ee16225e19a9a8891192c4a895e4283049cb4266cc388115e3346485393752d291690c1554a693d2f25c49a96111d334929450bb24452d510a8aba26e669810a13252911d14a2c49a895aa22a230529215650a725231652c4d8b72ed490a70811166a8b10c918e4fc5f8bb99e4dd2908917628431ccf0cd544688c117e9a822ca9a6e5ba5a11963c19ec384f0b4adea98a88fe2bd5b035aa650c5796e4fcb385b8ee22c18713c3055329c33c7732e4fc1dd771162b60668b5152b49354fc458a72be3596ecd856ca72ac0af54c534c908e8fec7ad261cb393506b4658b05dc7f2dc578cf4ad1f)
(br 102
(k 8 16 0xa523a0ad86948c5a8595233242ca5dd6947454c5851d246af81155315118234a5a8f96e4a4182b489f95b4a46485dd2917656ca52469b84091d1924a43d95e0af1a4594c49534dc61c9483b9294dcab9922ee4dd5f03ba522fcb70ea0d226d2302296e1ed35022d372ee499a12461d49a8388752dd1d1291924b423ab489b8bf4a44a52d574919350bb25626d9f1891d41a49a9024384d8bb1164ac26d5d17e20417c5f96e17e9b94a6783188b2f611eada5e23e0af4b49199e1aca58ab08f09a2c257885252116a89712ecd5)
(br 92
(k 9 26 0x12f0c114aa6852a7a494a282ecc116e31c97ae23246aad234aaf8b28c11625bd7509eaca049952176608615a54d1623558106aad25a97962419eaaaa25246952906b16e2a4a88958b2a5225618b2b6a88234c1595296045a55f16554ca282a49d16914a514c1475891515253727252c6048e9710548ba060aca8e97910a4693d00c260aca4a9a50da6554d0cf51411f2dc63b7659c3252f1bb0613244687133c9d0c92d428461421454aca6094a3556911f524a89290a716e31d4b08d08d2722945f8d290a17e5aa52252524c90a110a588b2abe16e3249e93954c6a8304528dd99e2fd65165214ba9452728e8c482ea678a5274af8b12a2b2a4a9b85c4af95363c2bd2f302aaaba0b71ac5a428a5d9825d4db8428c154410a3b945694524b509d0c10d64280bb1dc9d544b10a8a52308c91aa0d65a8234c11aa2ab02c48c48678bf33e2ac8d0b7294624d52a4a5a46085252678b7246053a3e29647cbf2929c8b72944a8610da14d23e2a58123a19e25252ae21375c55d26a25233c9f92326a428f22724885553511f26a524a53040f22551f15ea28d520454433c6399b30e2dc554a68c74ad572962cab495f27a5144a5352a60cf55c5452914d5a45a54548c24d2f1292bc5c45c467aae4a457a3a1aa4a4b88b498252c246c5a6e2c464a920a716a295690a75149a864a9254429c6d96727e14e3b8bf48c324b747cad)
(k 9 19 0x9192b594b399e2d22d253454c97aee16a18c45a4659c5755f1354e4a747c5253f1232929b85886914d23248ca592b5945f9372dc16ead84684d84e94e6499e16e324b10969923d8478a914e33ca50b4aa69f88c9692fc33cc711925a5744b55135426a9c88f8c95a447cb50db0eea2895a7e31c5a4136b4a566795553425a2d4a8b1231c9a85b94d575250611922d46384b4574104612749b2560ee5d84d90a678bf296948284bb0c386aaee1d8479421621366a8b517c2ec1f15665c14c875ec14e33c9b0f62ac5d88754c14a5384e99268c4f08f15654c4d8a12aedf85098e17b2d28cace14a2c464a4a9795e17614d05094ead96e60c2965fa5e17e91aae29a0baaba6092315eab98e2ae9f85485a4aa9825d4bc852a322aa48cb4ac226e9caae0bb14e5b88514a5899e0c155c4dd3967414a33c9d1615149f82dccf09d28a568b894ab48cc95d04d99e19e3b92f09b2fc234c75a433d6111929694982b28528a919e1fc68836e4d845b162ecad98f2f6538bd8fe1dcc10a994e36c9597e1b64785ec214509821565d8d091636c58454a46538b491e14e2fc775dc5a45a4a72bc584342d29234645dd9b0409821824e9250ea102294a914515257ad21455855f09528a232ae87a2d226a1dd194e4b747d1d))))
(k 7 19 0xa99452aa384515354649882b250a3296896916574d519a2522e52327e4948e92b15714e23a2a6a682551d27225a9894e2ae9a8304a2a3a5ba3e07b274629451822145098e0a296e254428a12ae26c4385f86291e63a3a0be474af02149698e4dc2fcaf23e8e84dd1d10e4f4c0aa64ea7e2ba26e9fa5216f16f2fc538dd98e5851d2524f49893748c26c47c5ba3a9294736c4c4d1))
(br 112
(k 5 11 0x14715326a8c88d119274a492f27e4dc4dc4489f93a15a6093123a8b8cd)
(br 134
(k 9 22 0x2b45398e25631c5399e2ec0fe4d4b78228c92b41b59f11a538bf0f633cb1a3e18e9f834ead85a46d18222d6f06dc6b1532ec6d2865dc459494fc22492b162ea95a3e31cb70a5a5e33d3704a96e2fc14b4a4bda7e4482153529c9589f84d94e8f8648a75a51705588124410a2ac6b31c8f88b19e04933ca90a71362a45043088133c458da0ad23ec695113f244679692ec2246396a6a80a74a49a89e9922ec58a5e2fca891203dada948ab4fca18928204c494312526ab98952ae5dc56af668ccd9494fc2eca704082d85d9692b42b5574fc224c90732d4558a92dc6d89b0f62ae53ab68f830cab93f56d2b040a5214e64854c772c41dca912b50c9f85b8958db24a3b89b0772525682b46da52538c947ccf06d2520bb244a71422c4a0897a960c32ed3f09b45c4d55105d94e1bc6185896a8f829d7b18e66c5d99e6a95e48c33c33d5727e4bc9b9170cf26e2b6a089ba5e45c5042ac4fa2e0ea27e5644d4cf5e4b70a296e4e82ed412924ac7747c811574f422e9195b15e16e05d89b6549f142214c115716e1593f1a322455c4113f2bc55ccf47c2dc9191e15e524bf0cf10e19e57a5e135525374a42923b81dd4910eab8b69250a314919e8f85592b57c274bb2864a819e8f9025686792323cb7060a569b92f0bb15a4d89583b8448774d45aa3e23c9787b2bcc902d4bb0b51fc8f0812bc1fccf354cd)
(k 8 19 0x9914e2dc22c6786794e21c63818a638b12ee2b52b06b0348de5696e9f93704799e18e3b82b4cf47c47c8d11f05491e6796e26e1dc950c716e4e86794e3ea3a15747c4e93f28e2fc5393627e0ee23c4e94709d29c58a3e578678ab8b9a3a54c7702bd5733ca728e9482de67c5f87723c33ca49355842dcab09d4fc29c244204c51424789d17e6386793614e43a3a51d230559221862ac2bc559920fe15e4aae68b8b598e15ea288b0a91860a704d94e5b47f152578c32d227a638638da8ba3248c18633c1d4bb2f64d4c5a3e2ba63854819e1aca092a285351632f63d8c60c333cc706f1861522ec9aa822853f56c314bda2e2ba10a2c46195d45c9f8614a51d35445cb50bca6a45c15e8b8ab4a45a8b097666925)))))))
(br 145
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 112
(br 144
(br 151
(k 9 21 0x13547c2b4b114a33c4a84396a013c8f1865d85b99e19e4b95a17626a9996a2aa1725b8c988f2ea9a97b47d5304baa633c54c2e5352dc9d0b70bd4d4cd4648e92928a4dc2aa524224594ad33c5549509d345451622aa1492a66697b1a2a29351651530a50cf14a408c95b5452b51f0cf1350a99451a256aca19928ac6a3e15aaaa5a067a5a13433caf12a2d5512a68e89a844a3e2dcbd2e460c2ee5ed2d12d60c514af292a8896ad654c325934dc19e1765c8b5ada0bb106aa8b90dac295a15a6885696a5242ed9b02f49716e5d82dc9727467a3a4e42ecaa85ba3a23e524cf51447416e5caaa6086780bb29414ac699e568d15b45191d4b460af6948d945c16ebf810cad2bc9584e82a6b496e28c2dc58a9a2ccaf17e0b38ce12a5b95a678329829984e84b89996e678bf30a4c4ac88f5e415e99aae2a609f2dd335242dc6097a05b2fc9b84796e5e40b92b5332bcbb09b8ea4b45c85c8154af12d19e61d372b4a68c3ada305550b718915a5345b95e16e5c94a13a1d42dc4eaca15e5d8b10892fcbd01bd55256448a685e95a2ccb70ad27c5f8b10fe33c6092a14a23ab2a929482c4c68bb2dc2cc9f26e18109b95a27c68a5a528998c9302ba854c9bb1e15a4f8b319ab295e19eab81d4af0fc2bc4d12d52426e5785ecad1664cc3869996215e9496e348ab8cd0bb1656ac2944dc75166bb8b2b4a3044a9292dc5897aad8569b2868dd)
(k 9 24 0x649772564fc0ee4a9362950d25a5145c99e2665f91f23243c504c309e86694a1716849311d27ab585d992a283348fa8a4c5991ba8b8a0ab20c7ab62c40668922e4834dc4dd1d2ce5456b4342f65daee26eac8dd06e9769a94b0bba3a6dcb398326a9991f0515352b28fa3219e95867828258ca496b6e4cf296a28a08b18b94d51f27a375172dc4645149d02ecb716354d194d425c678b52e4959291ba25286894a3a2821264344d48e8b521a2e4bb1ba59d2905d95a3749aaba10d4a4b1096a5225286aca3344c816e59c4f95a9a9410204ad54ccd47c2523b8b73044d4d943c0ad141464a4a3e434772ca0c1435290ad27a4c88f92e9f84ac3755d4a49f89728c09730423ab29752aa2bc5296e2d49699e4d46691f4cd4d0a08c7a662aa9499e4d44fd1904089d0951575145e8514cf644cd4f45151d26a0a30a2a6a5697a0cf28a568b747460a5205e867a3a568c14a4a995d28a5c89a9b28b86c90d43d4318f19e15b1172e53505696e45d1d5cc8c9572920cf2e445ccd15f22ea085b4ad2b694a3e36454d330464cdad630c16257a6e57c2542b53719e8e864d8115a24cb9857a7ea98d945c2bd2929a4cc8fa7a37539))
(br 108
(k 5 15 0x9ea2e6a93916a1024f836c589592aa5349e91f10e5a99e0db4650f26e4ac978978a695b4650d)
(br 135
(k 9 24 0x9a8cd2ea58468971266bb8c32b60cd1314b49ba8256426a9689a9312dc9b8870b72f54d36c29a4dcbba5a21c17a17a15a6da5aa696e4e52913f35408fa9a66a32066a9a8c8bd28619a2f4d52ca2ec2baa69612d62ec549394a5350bb83b8b716a9a8b3830649a525d49989d1765b8c12f49ba9a334a08ad9374e4a1a5aa985b93957c1b6524c0a9a5849c8d11525140cca5aae8644aea32a29753022ed4d272355351195043544e49891e232968bf335470a3866a5a8c9292862f51705693524c358751821262a68f9355d44391709317a9482e4ad29a21c4f8d126a5d85e8bda6a23e688609763228b99a18226613a5e957574b894926a5185b82a29a9170b74e49d1474dd3125215aa684e982354b14742c45e9ba09891925a4fc4f97657ca9ab617e0a496e4b46e95b27e4dca092b23a588b99b6abaa211956c9aa9a01dd4d59cc122e2cecf8870c19825b8db2b29484749498259c535751b64d53311717623c2c4998dd2dd4302dc54cb39262c4a94a46691d3550d)
(br 150
(br 134
(k 9 20 0x5882dd1727a52c5f8db55cad9292ea1829994311e2ae5686d9410669751763045645d55c55cbf0b92b49ea2e4a4306aba6633a46433454a6a4a460a862ae4799e099ac21ba8b9822b65689eaae21c95a7e0aca56554c496e9b86e8d11422fc57416edbaee19e4b9652b25899322e4dc2141724d4bb99e16e4195756ca28b48ab9062e49494b59431aadb3610a388344970274274b9152bfb865b9294cc9b95a16e2b49127a2660c696e99ad252cbb8b58a5b425b4b382dd892dab497707f0532dc2e4598972bd930b90b92b4cf17733e52cc28af2c52913355c65c6e94b5842e65b529564252b5a7aaa845c6e8876344a49b84dd2918227c9718d18d4a5170ad2459328a08bb4a4288726ebd957027d9b12e609752aa20c388af13723d3d0cf06792e4799b2ae27c6093756c56c608af0e205b33c8510e9989b829431af62ba464ac95a2f6a597717709e5a44f88b1591755257b2a6c6831aae2a62a656b36ad82155313a2a656a660e231a554ad4f42d2669652aa2b436919266688528ad10a55529182374b72ed2f)
(br 140
(k 9 19 0x17229a5985693e5246d8958ad147535352524e433c51c9d04b8872ec5882b46733ccc8a9854d3514a51caa93a5b96616e1555849d2f4274569a229219e9a816ecb97b13e5d851cb333d5323c197474aa8a516a2fd3304c96a2a65b99e2b42c4a39a21a25d9720d15548e8b50d12fca58b282756509d554b716a2c463499976326cf94b2f42957b0a323a2dc274ad06896e2e4ad8a52ecaf05796aa48184ad33d294bc2ee27460c9710a2ed351350d117e5a85e92b0b92fc4195a0b72244d49d3340f62dc679472b4669b6a6815a5999e4ac618db4e42fc5e89f16252c9497512916a599572726085f88f18f30ca985e8b31eca38668ad33c17e1822b4975ec478b39774cc9f04e5614d42f55313327c1731fc58aa623cd11534a4b74bd1f0bb98250cab8991464e53f0bf08e96e23a2e4474c11592c51f10eab8a302c55333c4082c4b919a9aa721690b12e45e8c111d2da5fc5d902ab86b10e28d6515328a5553d1af163684988b6a7aa389f85aa92948b08274cf2ee2ee64c599722aab9a3e02e5652b42b4b6976c9860af605eaca28468b265eccd90a294aaa5223e23a5ccaaa52d38bf8aa91d4a4336bda3ea989c8294bb4a44e9572ca5553d4bd17)
(k 8 24 0x8526225c67a3a5088901a44d51d19e6d9492b252c58aae294b917e19a214d11661671292dc5f94712e8f8a2a6e334348892b201612a55b36d351a22ccb3a3e4dc4495955cad056aae5ac98a5629a4749913128c055cb795a306949550fe5b8dd36c19e374db26423d470ce25d1f4e49f8c125e2fa0a32e42e4b558428d370bf18228c5685054b28e54c949625b85ab225fc16933ca393aba8568b92aeb585699a0bf2b43265a8cf60cba89d2d24c45184d45c8d12d24c49d1822622b4850652d4949620b54c4cd4e42e44d4ad1771464a4678544bb1694a4aa85499e568a499a4b84c83795a688a4973183252b082dd4b17a5c8a5ad62529b95305aa52322a29370519352745a972c99663222e45b8cf3052f45c2b543)))
(k 9 26 0x51429a8ea3e5b89914650c55cbf2726d89aa564fcaf8cf28e4bc9484e847c2bc9d1393452f1774ac6d8274b718250cba8cd27267a3a23ea293f0cd15d16e16e2d5570ad16a9c8568991620ee5999a2fa5dc668a504e877474ad16a2058f33c6d8b3aa62ca35e9ca8e28c2b42cc1665aa72b085a95b54c5dcbd15b3352f0cd4fd350678c128a8e867a869485e8a38b50ad10a0f25e99a9a8a2a525249f9aa8c8dd0a98438d533c5195d1552c5290cf2fca597f1292b6b086aa92334ba95727a36c17616e5799a354b28ae94213a4280bd5a5552a464a521525556104fa322ed490bb1494a49e84a4b72f4c14bc0cf304adaca5a42dda52a24dd5f067a8625e31aad8dd18155cb70cd354354a94d4252a197516e355310b751455c0b74a4cf50d2b12f06045ea5e5749ba52608db1aa4d49e97528aa682b45a4a2a7a5b8232c79532dd7515721450d613060ce2c231e548cd2dca2a5e15a254a2a9a17f01724a96eab9612865496d29a6797e177060c772564a88525e2fa33aae0a92544e96e514cf17a608a68c10a6a62679454dc4bca34750d)))))
(k 1 0 0x0)))))))))
(br 112
(br 108
(k 9 19 0x3d82b5112424f833c2e42e42e49ba1e5e8d094e2aa2b4cf4bc2b53d1b68886793247c2642868b92f2ae21e478a190f4dc47c9702e99e5395a08f43c890b509b96a87a229085681ec2b49f45c9580f65699e9f88ba3e21c4296a22e4449714e1b6484a1856a722c50f465350b292b4bc29c59c29cb1aee12c254732b44bc8f2aa0ad4bc8517711e4bd2b4a41772b53f10eaf853495a5e50d5705ac6094e14eac85389519cbb8ad12159c26eac90e17a2b49ba6a9785d421cbba9297860a6e12f23c4dc5aca70a74bcb398227e4bccf26aa6a5225e21c6daae16526e9788719ea1a1e0b34bc958c907117229c418db2b5114345442f4b922e11e25c1ad171265685685c99e21caca5215a0950cf4f5470a547ca1861ac69489e8874fc50d6521e12933d554641c497851d2f2e55d05b53d2cc4d84795a9589f8cf1864f54d12f13d33c2b54d29225e25e3788713f256244aa8ad24c2e42a50f2aa61a5221e8ca1a6a8e5)
(br 144
(br 136
(br 103
(br 110
(k 1 0 0x0)
(k 9 28 0x510ca5552513a1129494a0b2a4a24acc97713e5297d2529689b85c8aa1c43a8538359762e42ec26cb91e426c9993d2564584d95207126c6093e5281029785293e608af0a94ac5b87519404da5e1362b9765287711e1949289f1921722744f8c91d4448da0410572c627c810791529594a27aae966868514b90ca8e89e85b89f12f23d0d2fc26e9597917e6444947105f8a912d4ac4ac8112b2cc8f97217e38aaa076564a2925524534770c94f4b50348a2a5e594651321525143a87124a2b2166648a92943243293a07b4fcbf434cd029163252324aaa6e704555910aaa6ec08b190f27e56c69c564c496b2c6614abbb2104b49832aa2941591656d2d2ad8b195b2ca52c89058d690619524bd5b554c495916a295a92662962aa52d77155564c0a529b80ba352bb9525b4949634dc4ca7a968266548208a95544cd792d4ac8cc8d4a6a564e0ada1c57d0c09022a22ca9b9551122aa5485a8a913743c9fa529689baf2534b90a891712f50cad844a6e27e2a4949431329ea5a1c5450a925e0b22aa5dc2084f4592a45526608f1542114b152b685b96615e1225484b18612e4f93369c5ca6e8e89a8b88408591862653d2d20824e89eaa24e4969591690d2ab23249c9351656505547438a6e0c94f44f5392b211e54a8a04fc9922e9ea6ebc99a2aa32635e08296ab21dc9f077302448669920b50a49688b8891dc5646d51429c8f08907b0734bc2d44f07327c5d88f19a9b864899194b315901ed5912230d8f1926440974bd5113e5f49e834986d483992f13e30c894dca91552fa2d43298d1591d41d5650d25ca4a2ae1d42a44b475057a6eac8afab69f89686554425caba5e5344fcab83a95756ca894d27a34a2045487507305d08605c8e88e8b2548970716e44f8aa0ca5649b4dd5501d8c229c388811122e459cc119a5289b826caba7e5556513f4cca6860d6354525027a219925644da6e2ca5c88918354545434ad))
(br 143
(k 9 25 0x6512f0af2dc5a873344b681a2bb812eb19665b97a24c25d170aa83a9765e89313a3e8c30a562c2dc4f9171865a826e45d772ae25cbd1864d9810bd5b42f4bf14e9e85dcb71760fe3d8b52e44a4ad05495309ba7a1525caee62c25c56ada1371371724b9535dc4f5630979723984d93ac98df0c327a5d97a03d93e11e4dcb707b45c23cc325e5e98b15a6885bb022d210458cb897260454c20a7a27a534adb3a19229c4a4b96442d2569292fa645850c08b92b44fd3d16e295790b92ae45c978b725258c13e2dcad4dcd12d535185044860a962ec578a5aae1172ae4492e13e4785697e15a2fc388bb9a25ba7a2e4bd5141b43d8a53a45143989706d5b4152af95317622e6085db169e8448a74dc524a2a9a09f0fcb30a72da2245b55516323cd2813f1261eafabc9890a22a4d284c91a9b829ca919413e614d2a6eac8155373241cc1cc5987513e1a4368710ae288288aa0ad8e660ca90b21c44c8551224684c8a9194aa860992a295a0da18d0bf304094652ca568acafa548b31921e4b90c30e9604a99590a4a7a3a54529a17d2fcb903d9322e41eca91660da5d95a5a8af8a58af17627c27c6192e28a33aa617e2bcb6a5e0b364c54d3f17e8b8598549725b83042249f2b43049b0970ca1cc3c8b92cc2ccb74dc57c51427cc112e2dcadaa64bc8f2f5250a50ea4dc15a2881d45708a45cc911a30c1b4b514a9e82a64dcb70a545d3d25e3281669e8970da654a68fa38822cc92fa2d4e0a8a13716e30c498fa16a43c711491653241fc8f316328ac89909323cbb0648ca292469911861c5454942b45244e4568e28b95b0652dc5dcc2a5e12628a8b8bb21e9b85689d0a213a469866889e93f2d20c325d352be15e234a529a15b4d44fd4527a4942d4b4b3aa99d2668dd)
(br 93
(k 9 26 0x1125aca98dd2bc568434af1bc4586313530c3749f4bc54ca72e602257b15225caf15313c52c1525790d2eebda5e55c3188b2c65689a90d14515a12e5e8b54dcd114e374b70af1a23b86049295e0a74bd5926a62cb19450ee4dd3f0891722a615e9b8b50b74949f92f2b4b989f8b53446ea1e2a610e2e52f2fc2fca98b737c27416617722569554ac94d19a474cc98b1352e4a984c9555149f8aaaf25685c96a11e22e2d45c8b32b416356d2d16a27c9f8ea1552b46094d1724fc7d05f9120ea5c8b50b52644791a29a0b72b48f27e2ccbd09919266a4a28a334515255244dc9f9d215e29c9596b1be868dd5440af14a5689709cab6688dd1822cc5393f4dc494295371122d45e82e2bbaa6568294c6a921e45a85a9320812a4ad2aa3242b5395140e2688a71121125693a2dc2a4448668fa608dd45c4dd2b13737d3d054cbf13e50c53a7e2e414916e8694a344ba886972474524b50b94d46e85b50d1ba92a5e050c754bc568932bc439350ee2d4374b727415e2943f8bd2ea4944f8dd2dc2b51d0b72d53702952f4345c8b337d3304b5372b44689f96a37c61838823cb72b417737d0d0a72b4224b729417e568c308737cb908d3442dd4516a9785b8b52864fc9babe13f4b46d45688914a9ba1e0b695a52c25e9b8b705fa5ea596327aaa84b9a2969432928b80ee8baee22e5253f12e1829b8aa8d14bc1d50d1be15325e5689f16a5b97a37529)
(k 9 25 0x15d2864d45a94924a9784950d24c27c9f92f2a63449e8b937c2925ccb38ad23a978574a48dd4bcb71494fc5a93527a50c9d4cc27e5f9334ac02757717d3311e0969a22e452a66578998fe374b717737c618a98c30df0af8cd1be5b8c3434748b95dc2d46f92564cb4858cc196ec289b15a21a16e6f8c32244b93f15e5392f4dc60418127c57a9660c4fd7b292544afa6e26e165274cd09d2d57715515529c5a92554c49429c112608b716633464b1256892a9266c345392aa2d54509b097344bd1ba8b811d54c5394904e8d15950d1ba4952f4cc49824a2ee58cafa7a538e91722bc6e84b4af0af24c5e92502bc4e93d085814cc5295a2eec284e45f344b70549891d2152998cd2dc2a58554497a6e1a229cdf56c87804495eb18322a58c32b5554b452a6e57c02c6ad95e4ac3449f225774dcb589eabe2746197a2be99864452d375545a814a25d4317e27cbd1661129e82f46195e27c4ba6e4fd350fe29c1663049f8d12f4b19492725543f8a751414e3a59f31e28a9e829c3058f5dcb496326e15e296d085aa6e5a4c2b3eaa89e9854fd2d45c29660495813e63c41a96695550af4ad7715557d374340adaca524af0b6a566549d0655d50d0b70ad13a16e6885b85ba9614b2f45791216e4b89f0b756d0d5dc3f856caf25aacaaa15ea284dcad45c21aaa97e1725a8152598d296e26c304bf08f16e26cc915a8694516a53a5e044a5627ca529214a648bd26a2d4df0979524fca69350ad0ad8891a2295552da2f4a912d6049ca6e4aca4a1e37529))))
(br 134
(br 151
(br 148
(k 9 19 0x531552242549b0c12fc21e5b8ea3742dc2925b9331771a46e8a195a26eac856a96aa89b8c12ea604274328dd1552b4304568b7294b98b62aa2aa5295b52416cbba7e8783ab360b918287869336069305551ba18809f4dd0f2c464c2b50f33c29cbdb5266cc68879761f8a485298234a1c5551352d03d99208919e27cad2dc21c6f8b70971554dc5395a15a688b119427e4e8a906f12e27c43d5b0895544e91d0b72b23d93f14e56812c8d1925984e8b75b4750ad2b205495a448274b9534b70611fc5382ca5696e6786191e2c4951ba0b337c604968c2b1a568a58b10de33d2b0bb2dc33c4f8a31a22dc0d65b95206d2b4bb43c296a686896e574568bb152aa94a578524892b226e1725b8890d115b225b705517e1a83288a0a92dc4d8dd26652c518ad1d55505d44e8bf25c2754b5542dd812541d45549d21c14b1cc54912304a5155181292c68c6b3e31a555591811528796d23ab284b8af10e5882bc878b71a23745f8338c1254892da475a50891362cc4b8ad1be0ad1d46088714a5b8dd2ecbd)
(k 9 19 0xb70b75dc6f8c3021d2513a2b48f18f1bc11225cad0892a4588791222744f96e3742dca506f37caf0a0a5aa48408d08b65042c42feb59722ee1a56906d2a48caca26e21ca296e326514a093f2ae5ed59087aca55c294a70cd1a45648c8a92c43f0aa8b650ca0957197515830b728a4fd8d0449be2f64d8bb80b5772242947513a55c5dc2957b08154c4b84b59429c4f8bbaca64846868d5310625d590f660c54cc910c25c53b1a2ae2b29b89726cad0ad89b94168cad28608330ab28a55ec2a52b2dcaf0df05549b2245f8410b26645c8b2a329688c8a906d5ac588d21be649791345ac2a50f15e2ec8e8c918156cc69792b217e4d8a53524b54933c2326059f1552e63248717e19e5549b06d19e29c438c95dc17234413ec095a5485710e1526781ec9715a0aa95a278d12dc5292550c1552e4b70d12a44d962102102c18a929c052b1a678d3b3e1becab42474176569a15dc518c18bb19eb481065699e344b71ba338295b31be28c3d97e578b485a59727c34467c9f2dc60413ac0aaaca8c08ce1d4ab8c08a72442965249f2eabb88c8d08b11522e5972ce55c2eea49690754649293e0e2674c48c124ab8ada09a09a338a70a72dc3a8b6a4a6042e6529be5d82a4b710228250d770a1aee5295a96a661120af2a4b70e630c2bd1901e5650b75d46fab62b4a29a215923c6f96626c6e8335330438548be998af2dc6090f1364e8999622fcbd))
(k 9 23 0x2ae16e16e9294b12550c529765349f8928a292515329aad8a51825da1e21e1265d97e0c32ecabaca2f64fc16e9b9430ad0c94948cab63055729a2b65dc27e568564ad2a6464cd87b27ead95e30415b2bd2529a5ac56cc09950af494af96d182a19268784953f14a96896a5614ea484949ba560ee2d64995955c55cb72924b41974dc5395a5244dc2ee669824645faae2564954d0af29a304cf9252dd0f594cf0594cf2b69b9be0b713f55cb399e28c15555cc12fc1ba5ba6e15a5dd430aaab659c9b89b89f0572dc679495dc324324a52cab69be998ab8d48649be9b94b2864acb1a7aa086f84fcdf2d627e8786fa6eb294314309995a6790f16e0fe56cc39be5286788787712e6044cd434fc5b85ba6e4a815a5b8194c14b45185dcad2f5435552901d4589452522e48799e5cc4dcc317a4c4ad11e2ae05892a50ccf1862f53730426204aa629998f2b6ab94b1869b80ee172a1a6e578aba665242e48733c2f44dcad2662e4538b35dc33d2b13719e2f4c12dc21c56d0f256b58a0a9a2fd1d))
(br 135
(br 143
(k 8 19 0xa684a85dc2ba7ea999a4dc176a98a72725a9712be2e41675154d0952e5250c6ab60e929aa28748ea295530b74dc58833c538b7254688a527429a3a4ad292b286884983a8c12dce94b456c6054d14555d551572f45c82cea295954c19a5647314a2a65c94e2a65b815aa896716e2956d2ae604ac98b306615371810c1a6e59cab95a514c28bf56d25504274688c084f89d0b92ec29d8113f0b90814655313e96a9a0752d4a92b429c254a988c89d08122458a9a4dcad0952a46899a16d54c15a5496e30c6697a0cf2b4478bd1832e42aa4a823cad0a958c33d574fc2b24a94a2dc2e54d54c5ec5b55357d250a2abe9ca6a0bb16a1d2608a54b427c1062e45b96a9a9490ad3a54d0bb2f45485ba72948e5)
(k 9 21 0x15aae98b0a1972be83052d26a375370572a6194b996b29a2e5a50ad172374ab87b1cd5103294d5444e95b594b13023349c815945cb525e9882e49a8b74c51d14d3a418656865126524a69311d26089a8e92249f847823c9b0a92b4748da08f1b43b86a10c5c8890ad23460a4a1172b426d370ee1f4438a4898a4a17b4d53723a4785349895e5b81374d48923cd12f41432ce9693927e5055331614e2a64bcad4dc25a5697216e54d4514504097297a9a2865143442b46516a9ba3aad8dd2ec25a24aa095a24a9789f8b54d4a481529292f29a22e5145552f26a9695a16a0a095a8b9354b4b912d11215a5c93a24aa49761432b51d14d0aa95a6244e889262534bea5a5255d1ba1594b425a588ac877126372968b12b4bba6e2742e4a48ac856a6e2c52d2eea984952f5342ae9fa8a0ee2ae2c61bc2a61dcaf254a2a865dc9789f2b450cbf4746eab623a26e54ca69452564a88926a4b48c8608b703993666a4a16e4749a92b2d447425ea489aa626692d232494bf09293145c26a8ca8a19a9591d0205195b4aa95b066835a5a0435649554c8b8a913e5785492d1a45146691d2752f049855d854d5252ee54c494b728a4e42dc15eb5a6a5fc6094545c2dd1d17b17b4d435a5e25e25e6256d0a54952d4dcad594cf13903454912aad93909685395e8e8e92cea688912d5141763a52d0b5524b494d0be05495a9699e17644aaa9789312d02dcad1a29689356c524e912a0328548aa56a5a2549c99e15244a6e18216a74a7e05c9934bc5749f554a485a9a22a4a50b688f182564c08ad2922dc2c45ba3a2926048914915a549454bc0650896ecd489f2e621c336479a297a5a5d8932f49a8e51ba4ad29))
(br 139
(br 143
(br 114
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 146
(k 9 20 0x2a4368294752d42dcaba7a1ec134369822f24685b846922324cd0c916e2fcbd0b8af24e457ca983d8a999e498a51342f2beac62dc31298aa2324ac8258c10922bc5a8a512d1643884b936324752b44f42944fcafafa2fa6cd410895644fda71635fc5652f2b42ec294545592b4cd097af652c5652d0a52345a8d98a525e58c2e296979564ad3044f45385244c94a4f4448b312a27a469823a424c554bf963564096ac952152262acaf207514a104670a90fc978923423484995915906724cbc9ad6849e9412242c6ac858d590ee1fc57b6625c348ba17f2a430c49b261262cc4b17906724c6914a224ac8a59930ba3dafa5683a4911262cc2b2555a10996cc24c3f1792945652f2b4cd54c24c5d82fc892fe5545d95a5e8e617d15e564b31263246187719a19e60825cc12f4748a71590932c61265644f8bb14ebf98f2962725fc3057b69c9795a15a9a85789314e25cc799a398b70a709304f8ce1ec5782ea5e3985799230cad1d20c125e1dc598ae30c3d8af26c3a43b16e5a827c27c731922f4ad17927a4a8608f60832cc990990ad25a4f93612f254a716e3a4a515115119a4e437eaa8f619a6043d8a899e18d5913951414ea8b261122cc19c3d8b72b43349b54d6305e4b158c4d9cb1856f49e9a159c0a92b4609b3192a985328a5445784985994a4d47b4fc05d6dc5f59327219aacac619ac298127a2f2a2b060ad1652cd8507b33c9f83db262aa97897936a582f8989792720a62bd3f2b41ccc1112126294609361122d4995ec654dc25a528af0991265f8b992a0c14b45788d26c44826c9789503f2fc24ca71842c49f8c31b43484b9521525b8498b51520c21b45d0a903c9699e0bf145504468672a45d92f3425783783a926224348a5304ad0b52cc0891624b94b1522aa578b72b4648b32f4b9)
(k 9 23 0x2724c8bd09714507b2e53925256937052d192a6568a297a15a15a4194915e15e528b18bb2f45896e15e20c208bd27407118612e5c85294e5696e4ca5a25a2f4c584b545304949374f416e2bc530bb0a71352b454c578c32622aa5696e4e8b185b97660aae13d2a62ccbb17f2b4324b70989762dc8c8988c62625288ca7e3449aac612d6845b97d554a582c8aaaf20b2609490954c42b5191a215a5042cc60abe564711572322b2c28c11a24c42bd5f264594a094b15e5ba72a28b195913d52c515554dccd1a516e5149c9375d416aa49592f62f63445c9490204cf2ee614ad1922a655cafa62312a499aa28568cb8bb2e26a438895272324a4991153464bc99e25ac296952c5249691930404195ac689b17e224c88b91a25252d2fe324bd1535cc61c3358331e2e2a99732d22f4989775544b4132668b91572be544ac866a6228a4dc98972568bb9372f57b4d52f0b513f16a16a5dc754b4ba8a994a2544dc66a6a2e4e9))))
(br 148
(k 7 20 0x9709363c474cf2b4a298127e5785784dc2cd4b2b4a1a3a4fd392922942beba9812da0af1765693f33a2fd3509347417e56a8a5e852caaa7a2244b8a7272474a494612a0af94924c67a862f51d2ca6092d11d0af0ad18233c2d45e82ec52aee6fcad4b42f5590cf2554b55419ea9af230aa282a68e8d14dd6d2ce19e30543036982624ba8a50b72ec64a929785dc9709f0aa95a4f52d3049f94926a14a4fcb53a4728dd)
(br 158
(k 9 22 0x27e749392aa57ca189514a5242dc5b493056aae6045b99e0ea2ec9a8a50c35542241992a578b2a5a1855954933452c29c6783b95a2cc68aae27c1432b4cf1664c4af0753a51d1ca3757d0d12f49d0e9131179272568e92bc254b70ad3242ec2b44e95e33c810e90e909d61c2043044a93a2c45daae16aa4a3a1574746488e96e67874a7e3b82be182325574745cd432aa5689c85ad3913a50cc111d2644e4b72d49f9262941392545b8aba86678a195564415e595552ee294ca93a18d2dc74ada25a2bca71b504743399b1222b4952caab9824b45785384fca71621623baae14e579494e4748e66688c8b72f4728dd02d6b8826c1ecb15c4c695a5cca18e919215aab8bd5b47332a3052554c14b6bc64c65d6b33c19ab2abe19ea1a724fc2a4296538af0b768caa95a3242bd490b33442b466cc90bcaaa6094905717730c9319b2dc2742b4cf1490cf1ec6f1550de28ca74e433c084292be8de3245192a13a68a3a668538cf15a2bc598d10ad16e194cd27e5aaae39415a25cbb1662fc4a8a32922dc50c9d2f46e84645f9763952d0574a51ba2f446452cab976568ab8af3246bc5ac6e99e50c3055f0c117d2b4a73029c8e60dd1829c82ed392bc4fc6ea5a292648bd07709fa5a2dc374bd2ec2f55f112cd8ca39413f5ad2d5c5255142ba54c6eae22e26057b29627e0cf162274950a74fc9316616e6888e95a302928a98c088d28a2c42d456a4a2d28ead617633829c5899a5184e96e578dd4e42944e9d22f537)
(k 9 18 0x15329259cbc96d29627e15a5ca6a26a155335572c6524b713119a554c109b2ae554a59494741368ea6e26a2a60ad2e5552ce1725ed3717b4752d1975144d4a2a6223aa4a5e11a17e2952d15317f4dc4dc8c8b906924c1629b93e9684dc9a95e25aa5b5e2ae272b58ee5689b85487709316b4b4bfa6e5699a1261bc4b425a498e61bc2b863caf2e4194772b47b09326e1264b4b9304554b18569631942f96e9299e2f56504099a3445c8968b92d44b43344c51d2d64b4af17e0cd50d570731452cc9b8368974c4448b9494ad0cd17a0654c452d372b4b71550bf1572b45ea8a16e988448648b714e3284997e15229cad4942b45e93a24a5c8a2a3a6082f54b0b554c24c3349916a126608b285fcb1ab296a6e0572243d8a30e65e85682f4ad1b43c9729285ca3a12d4dc9d0a484caaa978aaa6e2d460b32060ab25242e4bd14917ab583999a2dd530bd4dcaaa865889f86191d50d7d18512d2fc4e84bc9516e14e254651252862749b84d855d4929d453045242ccbb4c4cd0690992fc5797209555d1d15325e30418d52c50498aae2dd53037aaea285caca63d250c9332aa849afa0b617f24d2515e4fcc79754dc4fc2bc6154555d431250928b11ccb289d2aa4749aaae0c12864755706f4949aa8a24a58cc997526a9b8ee5699e39551))))
(k 9 29 0x4a96e8f8c333472a6a2f4b296b2864ac15916756c33cb39574d4af0a50cbab24d44098129cb384496e1551932ae5ed351826794d5942bc2d45689b33c9d05953533d830264568e667962968bd859d3533d790578ea0a72bcb509ab024e852935334a49254cc1829997a9792b27a16a0c227414a564a70b555c27c9715727430cb716716e5e85984796e30ccd4b42dd314bc2b42042ec4b89d2b45dc5e91e16e274a55342ce9685eaae2dd2f0b71672ae29c29d4d2b4b50b505aa9aab97705a9765b8aa92e4c8478a696e04a94ea684a99e0af55cb189d1865b95a6685a9d29a808f55c5a9751752ec274bd2dc74a6a3053d47c72aa60a6aa627e02b53530a4e96e62cacaae2aa6089aa7266a3e494978e55042dc09325c30c7317a102678bb2728f95a28ca184e81ed1f116568275551820b711655d650ccaca22d71040acabb8b2ab216e6895a0812b45b8bfab2da8c78a53022d447c554b8aca2c55313ad3a5a2ee13a4b4b5534274275351625ea5e052a5e6789315a2f52509797aa08e52e51902ec274634bd0bd2ed350a98e94d4678e6504c094b09d14154c2543b8b329a4acc68652f21324e96e09d55c5b982668a595b2c69c853535306334679772b25a8e547c1350c130c4b84b54d33c4f95a8fa7e8c88ca7a544af94325ea292926e26255c4b8cf286262524aaa5e1024a453a5625a33c4cc2b4cf13350c5252925629298a5e1354bcbd2e4478668b704f12a678bd1290b733c999662664b5314dd1d)))))
(br 114
(k 1 0 0x0)
(br 111
(br 135
(k 9 23 0x2d49b077262588830a12625388f025296a6e28492962294ad1462a228e2dc5a8a75244bd331332625082e4a295351c60d7755c2dc2dd310932945c80dd5358c2f85b8f61bc2a6474ad0652e46a99e8f92a25208914a588a32624f813e5085ca9a94894ad216e2ed314bc535330a12ae4a8b1a3e9582624388b2242c44955324c4ac4989493e54cb69330bf0bf28e49a9224a5b8d18ea50858aaa12641824cbf23c474950958bf2245188f2e44bc2dca311e27c9d07316e2c4c19672562920932fc891625544eaa61bc2dc5f8f61065ca3e13e5d82fc588e60e6978b196e5697a066a82568b926212d54d3329a16e08b29c22c9d2e45e8bf4bc2b6b39590872dc4bc1dc4f9414b4498ad33c4bcbf2ec2e49694d262a885da562a617e998bb84f826c5f1065d82ed672fc5358721c1425d8b94dc21cb70b917e2dc2f94e978a98bf24c12f4b4b916e3245689333d29434214595410ea2525f9110732b40a25086d0872744e4449292b53102dcbb887214a111a4c44a89d5345dc5f09497e2549b8a31ec2dccf0bf15a4d84c4ad28e66892867a52649b626e25e1411455248682755b2eea9a5a5d9124e436c5b88926e13a888bf1769985da564d48e8748274870b52fc7497610e5b8978a117a4dcb14c428e988b11112242f87313a23c5d89b47cd1)
(br 134
(k 9 21 0x12d1355dcb595955caf8142928c936caf9334dc9f94d27a14e15f5053d14115f5a4db0b72ed2b01dc59953334494db1721e4a4a6e2924b53327a1255053129a6784aca99634dcbb8c685f93d18114e5b4874ac3249318758d5f09f4fc1929e88733c3024289b95926658c9895a33c2b4bf2860892b4c936d2912b0b725215304b2a2c58af2dd2b126af8599490a1334468bf1a2256649772de6d8a68ada66b389692b0b1aa62e42ccb74a42dca71762624b4948d11926da6e09354c95a7e1574c49f92d33d1114102bcb74a45395a057a7a29cb694544429417a2dc56c755dc890a7564b68568fe3521d45293a27e92a526484f86485395b1669995544492ae22221412a614e9eb0213616e438bd52d290872969f821d3f5b42b453aae5152b1292ca0448a752c9993d17e4393716e2522bc508bd0a14f45d2942ba8894917a4dca29574c41125b8a50a721c21d5356c2925649895b574a59452ae2f54d05393e5997604f2b42b452855c4e86d2e44193711215c5b8ad2ec851495c42682b52d15513ec689509d2ec52896ae21e4af0ad3342b45399225a34829cc909b2ec4f8529663351133d2f)
(br 136
(k 9 22 0x17a1a25d92914929621c51825d472625f8a99492b61469b93d27e17e3344e88e9392d46485f9768f9a21a2b585f82ea9993d4c4d157c5392617e2e424c5f8b92f424c6f0bf1ec6055f22c59829d3d13d51c2525a8bd2621a537050aa61362cd2914e266afa9607d29c262a39762bc344bd21c09d4ccb310e51c499464f89489aa660b34a42ba99abe5e866a3e04a47947c4e9662fd531532ee2fd470bd14251c5d82cd4b2923351f27a3684dc9e9423b82cc7914621c6690207f12c668a304a44e96723a598f228c538cd58c4399b28e2bd2b16310e29c4ac51c4b2e48b04b08914e51d631462bc9f0ad9370b528a989264f4958b90971424f44f5470b53345fa3e6896e08916a5085a93516b21c648bb29c0874a4538bf4ac14a319765549a82fc8713e47cad93f54ca291633e2dc1bc1ed3d16e4e88913e1729985ba5228a16e9b92929c54c9b97659828c2d5371664e8bf16e13aa2844a8e13a21c5b9762b654c27d372042245d85da8e21cb915b12e2249f8bb4cc28c2e49b10e10e998fe6881124c4af08917e15e5caee1423aa3e15e5d85151f13e3988705094551c514c92da1d45d8b34a4bd4bc1226683e88913d09f4c4b34fc4f53514928a2942e85cd2f2ce585352e40f25c94722ccf06b1332341291d4a109d4ac1d4cd2cc6784e81d4a10fa9b84e9654ac6696e14d142958a723a648285332fcdb)
(k 9 22 0x678b347c948d117a27c9692f28217e17e9788f26e1260c92744f87511e3284e92aa98b48931534c4ad17625223e1724a44e82f8ee57c1dc66a6e2f4b709620423e9995763c2052f12f27c4bd6b54cb305ea5e51c5389305f96e2f51f17616e6785993e50d4909786794e28e4bcb12549b8bb03c99eb282b45dcb319a5b98304b4b91512724c9622623c8569371aa6699e1265f855cbd86f26c254ad17e28e555734bc74a3e0b12e492858966162568bb2f42ca4c53727c2742ee5994703399e2fca192a5c8814cd3505dc970ae89d535374cc5e44dcb1133274a89354c450c5454d0bd4c43a87f4bca489885c86d4ccbb0b725e5989784b8811923a42e57125e4dd4d2f62f24bd352720bf19a2549787f2964ba9229219f334a5aa63a44dca989d4bcba8525571729aa621552a29785dcb754ca49668f9a20f24a42c42c455cad146b492d0cf15a5b8aeb1215333d291d230a26d490b12525985893a29a68a6e09308d2bc4799e1ec53947146274c936c2924a85b894a5e344538951d2a689f01729790e10e5f97625451d3314747c0be4e8bb2dc27c1bca390e1725b873252354b109513e53a620954c4688c916e6d82c4b714915e6d85ba5e4b41fcd097d26a69ccd98f0c61dcab8a747cb34ad1d))))
(br 135
(br 116
(k 7 16 0x125056a5a4e4524a54a42b5511252a6274a928a5342b624a4dc8b8949625a95113747c9f12a0870bf1122e4a54944e83996254a7e1412751d08f28a59cae88927e54c4e8bb3344e40da27e4cca393a47c4fcb12d45b8a2a620da8ea5a13a13a4fcbb3341fca5112688d5)
(br 134
(br 103
(br 106
(k 6 12 0x1652526085f9570f22dc4392657454450c95aae5c84d5592f2668ad11d26a594568ee23a2522b2ae9312a4a094d1815444d557079594a1)
(br 96
(k 8 17 0x24a0da324cd1622fcbc9692320929362fcc58ee5dd570beaa22824c4464a8ad6106106aba5612b2fd6159455c4c5514951712b232a684282556518d494cd2a22664c4bf161282545810a92c51d098a2e2629f95b2be54ca294d1774cd731650b704292ab2aea12a0f649ace09529c3d8ad2c529181052975594b9ad66ccd08b74bc45c495652b65848c842a3a4cc2a4474a709b1dc8c97325429453a5e0b20b25284311724c2a4770962dcbf00deb58924642c936254428bf14a588588a717e14e668d22ce26e8b8b704294a5f8690b74bcb95242b4102b197e174358a08bf1434cc2a5652949b84fcbf2ce9484d9432745bc5254116956c9999a13606e19d6b14e14ee38538a48a75ad9f0a730c1534a5496cc45c525a52da13abb8a48a72864cdbb05b19da11772929b8b74bd2d)
(k 9 22 0x29cb087713e26d5d25a24c508968bb14e25e448459724a42c222e9697e10e2fcb92a421caf2946d8968b905fa5e2e4ad8a7252528692c4302bc82ba4c4b9174508ac8ca4d4b29492825492a25a255751ba15916507b18636989604d89420892c4a71262922c4a51b6254255790951a4cd06f0b915e4a8bb029c5d0e64a97e584254ab91d1575054525a0ee6e89491d12a5888b9b6a882549493508caba584b494126aa193a1acac8db0892fc5842849a8c90952bc9d3029788e9171571624eaa211236d250af1251252bd590136b29022745a5351925789f01b89f4dca10af0af59d7305d55d2f0c314123a4a49a95ea884d49f14e316ab97e54810a8b96250c408a913a28a9a82a656d592ae2b24d4af1595dd3705e10616f564bba6e55c2a4a716c15c9b93a26e2c24ea8a978db4b40929425f4275690d2a195523a4b4bc8a2ade8b933232286ab82b28baca14327e4dc52a4ac085bd432ee4fc8b93155c2ae302b2a4a24a98ad61122a52d1574654116528624a3b91d2b254d61054cb1ab292945058d253025e565324b4892a2e47496892ac2286989194d42bc29441aca1a43192d0578419365e5372b6408205652541642486921499a5e6695a0871262bc950952b4928dd0dd0af2b4bb0bb25aa282c44b5bc1584bc9d17e1025bc9504592a4bc62ca70b936c5fa8a0db1acad0952b20ee3c97509536c21cb112925e4e85d495544514bf574850498a6a924b49d3022ec21c6e8b12145689e02c525564dd0ee27455c9497228456812ca70ad131282ab82855128a50525252ac96925413a5784ac9513a4388b14e97855c8728622c5092515a214c597e54850caf9531430ee8b95e5ac26aa193358456c41a5e232d984bd651264b4a483767c2ae969613744bd77055d2b2324743194e4cc4a92f1024381ba499522545385390e928528124872a4bc825b165bcbf334b7)))
(br 148
(br 106
(k 5 16 0x15212a09318615954c999252c24d4a896ec09522fc589423042dc6189359416e30ca917e5d4bd)
(br 146
(k 8 18 0x17a4d8dd14e2fc5c8af09f16e60cb18569621ac54cbf25e14d6049b8baac612a1865e8ad2c69f8a52442b457cc125e9982dcb117e14a97b1a428a68525172564bc29c5251726e3085b8a49650a74bc9517e29427c528ad2c4851372ce2dcbd3056f05b8539174bc5f98221cbb058ad62b43d8e608d15a50aba0bd17e10a979750bb24cc12ba2bc508f212f5742a29bab612625e98a7e17a25e5b9ba16e528b38a717e608a88a8ab664c6e84a88d0a30a54bc890a324c59d914fd810a517e2ba478bd15a3742fcc12ec1825f8952ba1824d8ad92f1465383755114e5b96217624c4d9350c354427ea8a2e112564ae9ba0de26c9a93129d990c11ba12a12a5f8aea5e3753f0bb1262bca5634a9)
(k 9 23 0x15a0a529cbf2924282fd492b64ccbb14614e14e5b8a10499460a70854dc9f09523c5baea0dab38b38b72fc5d9820c1162429992ce2b4c985548e90a28d690e61732922f4b3982b78db2742145ccb700f442aea5b9671b64e8a55754d0850bf294aa95215a0876144f8a722e6745cc8b8b16944744fb1e1ba2e5b10f21b130c952142bd9507b0a74fc56c99ae63a8588af2942b69baaa15e0bd5dc5756550429444aa605890ab28954c4594225694cc2665391731e9f823d3f5cca90af112554ce9310a696eb9aea09d184584b29750862dc850588e2cc8bb8a923a5649152429c29458565224589496042dc17954ccb842aaa56c9895f5a410a4186d5042daa69552c256da50b76656531a2d2b985b96b17aba85b8a74cc17529d654fc6044e8b114e294548691752f5493045dc17756d3730244844a922eea082b4751469f82c49f16e2fc539813042b42f45b82e93a448568a74fc2745f1532b615a9f8da27e29c5bada26e2da538b73048514937427c172b390e5dca48538ce14ea985f8a715a505170af09621c45d491492daa99592dc524b49651535b4519772b29b8ac84dd6f2d25cd771375b45ad8313754c5b533554a54b52f)))
(k 9 22 0x969432c48c91d0c21512c460a2e33416e9595322e0852742252d29213f256489a55e4b2919182588a6b2624a668ae28249403d245511254b4524c123258822e274214c12c48eaa25a4a2af20893043052d28ab285154d64c548cd24c29ab985f8a193a4dc608a919a588a69350a91829291923ac78a88a1b565e4a69535241252c5511829681820952dca915e45ca6aa221c66962275651ac5748b92d2a61172c6085244254429821cd811175748eaa264cb119a3f8618c11411aa5484aa621528e8488c115a8b89f94d5749694e2ae1430c14755123257c9885faae08baf650cb74dc544c097714a95962b782c4624a914e4fc66a4a4b48cab64bc3744c45f95a13111e4746e91a16e374bd15a928504a685a4850c9274388bd04490a968662c213e4dc8f5ad2f18350c3189309ba5e2cea091d54c4bcad14125a112035aa64495e5341421b89f2942bc2314e262438dd4bc19a57a3a5bab613e29ca98c30bf1dc5b846a2e1ba2fc328a516e589825d827ca0abe474668bf26e5dc3044acd524a26e8e8495a727d530cd2822caa994906e8a94944e9454d4494a0a5a2eabb84289d53450d191531690cd54c7b06d5dc60a3a5b85781382bc872c45489f28c608ad13614a5f85c83344e8ad28abb84e9ba96843827aee2444f94207f21c8504393a2585497a13e5796e19c51426d490b72ca4385149b16e28acfa5a18216221d2d0d52842b49f059cbf21c308b11123342325cb3e2b46090a14261ca696ec08438892bc8e94e18215e5b83793629227d770af59c14a2dc8e977214872ed2f13536d33)))
(br 136
(br 109
(k 8 20 0x1ec142c28c0aba0f654a8a14453417256c47a6e4cc7b0ee2a65b8bf4b45149689689d1b5310a11511524291209b8f6969392629a825254d3f26a4cc4a48ca9a0f64ccbf1372dc4dc2a5554c52d1121194fc989491535544d54d12d266534a9a4aae83a89f95222454d3507527e4eaa212d1535753f13a2242fd5508ca5aa69225e815aa6a6e26e0f655d2d22e9f82742b4810b223426e3d9421e451a8a988498a113726d2505489b1ecd109f97b47c8c9492721ec968aba5617729ab28d3a4a2145d4535811b415cad9835153723c2bc5e81ac4e95e5090e0f61524e96e66853456a6e2444f95d2524e45483242044fc9b91f2bca11060f6498bb9221171ec439526685793ea28c49725542b42b53f02a56510a57834939334d698913e9ba5a1771729689693e245350a11325b83997e67826e334af4b4aa8aea524c49989f1462f4dd)
(br 102
(k 8 22 0x14e18229c9895a1f42669893a12623ca10ea54854d1f56c3f88f84991709309893a8b982574a491d29a0a9145350c110ca714a3741428f8da22e40a8e0c695a408dd15e2fc538a11471472049d0da26a17e2854515a1424dc4dc3895a2fc81135614368695455241dcdd159495650dd13f4dc92af209114e28ab08c7863d654b41e9454dc2bd5b2b42b48b8611450654fc9d30a5ec13a9fae2574958a526a26e3ea6215a6a856a3a17e17ea291d5240ca9b87d2922fc5096128a135252a4cf0524619422f251c61a321843a8b747c0e68c97e494bd0c316e21c1428c88126e274608a551c09b0569571356d1311c4bc99e136a490228e5f92545c15a24c4dca11572862dd472a68b88d10e0c126c8f17e3b8a71ba5d852817d1f274ae92d13723e1864bc4689916e23c5aa624d42f9761ec6e88f8bb474d1)
(br 95
(k 8 21 0x1ed2d07312d27c514429028b89687b12d33ca908919e958c298204652928e8b8c124a9685795215227e94a561525154929a5280ae2bc488e628a2bd1706e27e4a427ccf29a5b49291f30cad4d424a3998b22c2e422e51c4cca92e4ad90e114284712f204387145c33d2b15b5dd2d4642f21c4cf2b44b429c9f5345f54916515d4d531017633d3f15a2a450aba2ea524a3a625352914954c26cc08a49524c4b94940bb1dc608cf45ca88ad26a26a9685692d2042b48b91626a09a96952535452d41721725387d2a62eca915a8e84d4969764a4d104f82b9864c52503980f90a2ce57935514b485c95b4b45bc4955d2d24b4a9051525244548f29481224396e50c97a660f62dc2a2309450e618645c5188b8be1ec5b90a948a685b9224d51f0928855147900f650a52a6850af24b4515192d493131474bd15110a0b5284bd182294d5)
(br 143
(k 2 3 0x14292945)
(br 93
(k 9 22 0x2ca9895b05c8fa8c8d10a71823443044cd3505fd5526e8b99e56c45d3f23a4ac1b4d12b44f821c5f09a9726786795a11e6889fab228a9891d12d1a2ad96a0d14748d02bc8c8874b51725627ca54bc55413551c9491e25228e9a9a2262508c116e0de13cad02bade5151d4bcbd03e8da34457416a14e5489f4fc2aa568b710e22c5499e9693108c95515221d2d13e5282aab5a2e344a995b116b684d45153f14a5b52d27445cc14bc8e8478ae84a4875a423cc112d2d44cd4522e67451454d374d413cb74bc28a978f25eb2215225a5dc9889a8cf2a4ad0af29429d1d11d344ac828454c6188723d2f2f58313504652d12d45d2f17212d17c9889d3444c51d2d428a5552f26214aa4864a3a5eaea25633c5340fa4393e2e4a50cf11e16a10e2952f27c6d05711e3b85c9372b208733c578b7294a91170a556447b0616a16526a978968892949f5d405396a4b4a51122842989911e4f8c10ee2a48d0cf4744ac2bd172b410a43864c4a4a9a7e4d95b182978af16e0ba5697a928dd)
(k 9 22 0x1ba14a0b72e44f97a16e284d50b53752905a8d54a47f07d29c6885744955935411212d564a12f45a84fc1265eace5488d0fe22cd54a4142355295d42f49d0495295649b05e93f13630ca3899274d108913a6e845d431862a4ab898852a5a5349f8989522bc5b8890a935461ab22748e94e438495172ea16e2924d41dca39a24ac9d11229d330bd06aa6a2f5471a256d8309d18615e8b88b8618b5126524418ad9490ea5e93e26c5cace16a06188327d6716e45d2d0ad2a5910c12625389a91722416926a6749d1425e93f0b56157508b9832d4528ad0c359c3049f49427c51d3f3746aa5222e0ad24c45c890ad49424c3f96a26e95a5214e495330bd3746aab251825a1729589684b5290ca2693e20c4ac2149f29cb51290285675743e89d4acd50d560c4b44eaea4746e90e45ccf0dd0234a5262224618c926627451cad27c056b029f93e5a498a6a4746a94e0ad2d44e82e69f91a224368554b51814652d13a8b85aa9213a6e8d54a424a448929312aa9f9490a74d417cb514947406f0d6c78b51824a42f95b29c1315a451d512b65390e1865b82dc874ccd52a41aa2d4b6a4a9585c8c113e14e56c29d2504d87a0b62b29b9021824f97b2868b85488ba5aae95a0daa480f44f84652d45c5c93928a56a6a09f1365484dcb79392a5312322b51d15d26e5452b0b913a4dc928605252725684d4ad13aa2813ebb93a4944dca110e2e421ca94b415a2a53517215a53a3a5a8a18538a50a722d3515a6a99e17211d575192620ceaba142968aaaee4c451c99949262a28509aa0e6494ad12d3752922427413326c56a52374ad93e2dc51ade1124949f91d26a3755104d8c14946e8791462dc3a8c25e8bb84397a26c568dd061a8e25a2f4871475148b82144b55d2f4892722a43aa520ad4b413a949ba3f91d3452f))))))
(br 140
(br 106
(k 5 13 0x16228a15a13a3025390a0a747c29c3b99e2941e4b726613a508bd334954d45a8c1)
(br 102
(k 7 20 0x29a4e8bb84e84c8b729d470a195a999254d43296f25e15728a3b8b7012d8319e59c9d0ad1a4274c30ae09d33c7351c588b69452ec2d6679431b51717a0ab93624a28a9c94351c14528e3b92d16f4e43d99e4bc7345cad9330b72f414715a2747304495a274a698325e6787b1472dc950954cc248574d553054cbd0c61364d53f51c26c772de4ac26aa68c10b72f49c8c347c8f08f0b72ec51c9d25e6889c92536c49561)
(k 9 21 0x47c15a4295d1762c54d3020cf57412a51485162574678a328ea68564b72ecc0814d254ad16e2c46d99e31ac088f0be29451828ca519ec28a3a7e9c96a13a4cc4288f01866792a5845c93f29a2ecb52b45194750c16a594b0aba28e54c479334e4b485a8cf2e52f02fca1a6a4e46093e0d119e534adaa6584b792906093e30c5797717255d3f4bc13f4a52f0dba5e4ccb712f65c2b697ace2ce2dca296526ab585b8ad17e16e11e08f6148915a1b52f4a413e9796213e24c58946a3897a8604f936979431466085d92f55cbd0ab9672ca2ecad27228c99a5606d0ad0855153506d58c9ca9a6d80a7574b089d2b5292925bca2856a8e28a2fc5298226a51c57a728b84cc33c9f05196e5293f17a1462b4d14d46083457727e2ba2c547026a518ad2755d4cc345950fe6044a559043a7e5d82f94e09d2b4cf4bc6d89f89498214aab8b09472c49c8bb26215e2c45f99e8b96a9685685184fd812b43e8569724e4c10ad13f2ae23cc12a6b694d2ba17351c30256a5655ca4815d60529295170bb0e615b0a52244ad4d27e9490a1466097a2a69985689533c6da8a19e2b22e46d95a2f455c67a8a1725153f18256ca693305b5531cc998c130297828eae8c14bc8f0bd0b98aea92c285ea8e4cc9a94a04f93628463c24d812fc17ca70a723d5d16b28e2ceb99495153f07b2b412a5e96528a4d49fa9a2e609313e36cad2bc2b4a12926782e49329260a525a897858c25e9f897b0aa98e617a33cb913f23d470bd2c2ad9331b696a4a1474a4ab9530f647c4bc2ee998999a247c7b28ead84b45a8da51468a921a24945f05ca9a50499897a7251d3109b304678608b505c97e6786089695a9484c4a32745144a5532ee5a4b58c11655bcb19575d416e67a5e25e5ea2e0538bf28e5b99e09d2dd3324a28c51c4bd2d2ea214a28c0a7219e5956917625e9995a2728f8bd4d51d)))
(br 142
(k 9 22 0x1522fc0a2334ae85f4c45f8a389b8d52ba989410be4e4950a922ca712f27c51c8f84e9524e4b10a3a5e2b4bb2660bf4945b807b4dca89524e52f0bf5145895a24a458d507324a3545f99a1392a2a98a89aa2845444ea622d29b9452542aeaa8b992d4bc4bdad2ea2c45d972678a894527224a669690cf0b926e1290bf1cc5ca4a67b3e26e1571325a93516e6789896219e28c5b8cd11e264a74bc3345f85fa8647c4a4b11ec6095216e12a0cf2dc2725b8f63044c95212a13c9b4bc0a11ec9883d92a97877182cf85496228c9d05a92a3359152454c5c8af09608516a2ea6092d4a451ca1aa2322a48a9146334931515c40bb947514a892d15233460aa649854c928a924c9f0cd2dd1f1251420870ae22ca9936978b715a5d815cc109f2b4438d51722dc6101ecbf24c9794919a2ec608ea0a1172478a315e5c425ea496e27c9d05cc530ee26e4d93a2c40b95349324a4bc2849d4cc1254a4a09491b54715b09d4cca48b11d40cd4c49b15a2dcbb57424c24d1f0f61d45da6a5e85b88713a1dc4dc5b858a524f84e8a8a5255ca384ea924d531098a721b51f0992aa51c619351492dc569766880a34e44aa8e4949794e1432144e89b946588a482d4af99d5acb1973544a09374a417e5697528e172589370b949449417e978ad544b48518ad16e274a09692a5291b42861861364a93a204a717214e9789f0ad1765f829cb1a8e2dc5f96215a2545c85d17a1dc4987909b186518539622dc2d4bf4a4c1042a620a8a5e9885385cca74c525272948be2625bca982dc4e9734c4498a4aa6948f61250e617e4a90a28607350cab97e60c65129304304499720aba625b9291625245c93a1922dd2f03a97e29c4a8b92644dcb98b128e162a18a385ca865f864aae1861622ec3717ec183d8732a4272b292916e9795a2aa09554c9ba4a4c4508a49451942a418cad2744c4282a2a4a24a9b8989372a6495391dccd33d17)
(k 8 18 0x55c10a9499e1b49889695b2f4aa89aa8a25421417e94898917544518b70b14b4a908b84989f1852ba4d99e28a4a412a67a8208a9a95e282368d691258c5152d21498854d4131e51c0b933d4111c2a6ae823a8e9484789f19e2bc2717d22419ea095304f99ea38a8a6a3389985799e56cb70b695e4c4a28bf16e8b952568794942746149a9452aa1371812bc244c32b4b1814d3716e2f48f13728c2dc9b93a555291325252d0a3a8a254308794942149aa72a689280655ad254dc9895f29220495892aae5789d023c890cf4e48b95a13626e534648c317a478b39170cf4dcaf4944e44dcac93119e9281129b95e30c2b4cf1a2a282bc4990a398ae0af4e49d5044c4a092d24a534b73342641172f656caf4e4988a6a526781629b9334e4cd1462f4dd))))))
(br 153
(br 134
(br 151
(br 150
(k 8 21 0x1465a46082f45995e4f85e856c2457717cb482445f2c45488910e598524b1374214d11725b84285784f82cc5493ebf9c72ae59c6696e588c120c5c4bf25210e17ebb8972d23044d8274b727c5794e15b2d205b2bd8128c14eb48688912d2c096e374149302cf96e2e49e9691362fcc11675142dc5f9251ba16e4d4a758456c29d972ce94aaa24a24ab39570b314e55ca296e18227c57ae25dc9a91133c25c28207c12e4e95e12d9f28a5a4598812dc4d8670b729c0a09729a9111024e85b2ae4942746684095e2dc5894e136dd8b333c6945797e5680ad1122a45994e09c1b8cd8cd36659c972bc6f0dd17e3385f8c605f6a4458cd21c29c9f09f8ad166bb95733c162528bd12e33409e5795a112438515692322a4b69a2106678dd2dc52442844a2210a2b488a8a5b4222429729281bcbf09d2ee678c794e05f29cb7304bb)
(br 102
(k 8 17 0x125135224bb1525246e81351a459a922f52512515257aaa23a5682bd1d1612dcc90438d22bc5691d1426246e8c95c42fe578a75a4a0826c10a4389b26a295495545d85b95e0a514e578b72b431a5697f5dc2bcc905695e2862fcb74742b46a94213a2ee5b8579625ea32057a3a598a11ba26c16e2cc4d922538598bf18215e5b8dd1425d84e8a72b42cac49691824941d4ad2a426c1665b94e648464ad33e5b45382a49b3242f84d85299217ea29a92e2438598bf9422b429ca90974641664389f99b16653992bb82a456a7a1354f442b0257429d452f25a51d33d11)
(k 9 22 0x1f51d27a22458894972374b71063243749f2aa1925388895a12e1532ae8e8893025dc6e96e10a0daba89f32a374cd8b34445543b2bc10a5386495e5281d4348c695e2242a8852dc2145257527a888a533c2dc948c92222b42bd1d28c0af1a24ea222242754917f27e524cf04390a2225b9672925d95514b2b65d4b6856d4b47432ac785eada5955506aa8659d770bb1929fa524f427eba8bb95315333cb4a3a1922ec5d4855246e8bb929294474950ada3a55d551654f44a4d55742bc56cb919e15a5b8dd1aa325250d52ca555412a429c8e89491d0a596e2b4649552744285545993a214568b72bc224bf574444574b70b72b44b97616e5892227e0852e6524295a1192928274bd10a2b49285097f2bc4945399d1bacb9672925bac214e518b49670f613a4380a92851d13e15e5692e344528b32dc28c56a7e15a1665b92214a286112b08ad27a16e5293a26c9f89729c2cc1722ec6496e26c2e47100d12e5693a294cf04fcaf2ec2eca70bb2ee5b814221d612ec5385d99e4f84385c92e8e90a10e026c9f2143194a2e45489729c29427c8733c33cb32fd11282a28948d515509b4944597716e33e27c374529761652ed7728a09d4651d17c850cf89b09f2fc9e976302b888312532426d4515a16e8e83253d2ea514c78b313a2b48e9290cf08b2fc224b72ed7744427c274b72f4c1)))
(k 9 24 0x19a214608af19246495aae1824e80ae3faae2223b95f27a9f91d25213155d870cd5dc49427c2c52d1722b4649262224e941060a9694894abe4ac8ea6e59c54c948948cd1264c48c892a5a32e4f962222494b19411534a5371112bc4457713a2b48e92e2ec538518a703d85dcad1764ad5707e1aa5058f1295355323a4997e0913548709aaaa5dc1629293e2aa96854a82244648bb2324ac28cc88bb1924aca994b4a44ac5048caee4a45b55515a5f91d11128204b17f2ea2f8fe096494968958d117c3451127c4b48709d25a2a42a5252ea344af11d4f4444bf8dd2925046a99aa984fa865bc1a28e895252324958cd10e2f628a8e87711127c25abaaa62c4a08aea9a23a94888a5657aee9b8172b893d2aa14a9587f182495372de2522c4bf0bb97ea0888a8a0cd2fd3559c18f23a59caf0a6a22bf857a825bd370de2fcbb93555c10a47498829ccd15a59c5e53d3022949595144450458a86352474958c095a92a6e1514dcb48c1296948bf57cb70d5066aca959570cd2ce9294d0c11311521d45a52b176324cd2525351113a51434e2c212617e56860992a1aee9497f17754cab824a5495a335351774ac4ad4105a5312524d5772ea0bb4c49585245398724ab299229234989334b3a229f82869f92654cab8a11572745796526a444a2a3218f1570bf4a4c11690a75dcc484d97e5d4b389f0f688a7e4f4214871112ce928b74b4060a8694a7e1512629f92949443810e29c4c53d4fc4f58750c19214e9899a5c429d2b07b21d5717e8897f0ce2dd5f23a0b1474286b385545256314347495162baa525142c4a0a5613a888605110a9474ae9494f410a438c115a4f52d056a3a27a2d228a2a44db02152b18592e2294ad1062ec5a52b13d5e424a2953128a4f4c9177525112a62aea099a9b99e22216e1454746692b2bc948a29294b53714e2fcdb))
(br 136
(br 106
(k 7 16 0x494334544a917e0c69e8810930a72a5772d2958dd28a1722965b49e8ad13a334a90ad2fd3514917221c5dcad4bc29c2fc4392627458c4ba3e1fc2dd2f54c28e5492f4fc4fc8f8bf0f62244e84e89295a306494cda8e1d421c4959b2962a4274548c61a4b4a56678494a493551cbba5e5985b89585f89f90ea38ad24c9784d52f274304418b313624c4e92b47cbd)
(br 143
(k 9 16 0xbd097aee33d3d1824e4b787492f0890b74f458c8113d2ecbd0a929d4509316e9b85b92f1b65c8a685485996a13e9f8ca12f194ad05aaa6515370a94d40ca549b606b06b194304328f22e45daa62fc6d92f2f52504f84fa5e5e83583c8b94d44f8b32dc4c54b15a33c748db2743442fc97a6a16a14e5990228a25e5a8c12e408ca8aa99263449797a0b497a29c790d633c74a6e08159424c5b97719e4f4b54ac52c2cca90bd214989b61752bc598a989793e6888c8b51452ccb70af09792e54c25c9f5dc5dd5b1269a8152a58c12ee2e4b74ac2bc2cd3536c26a9e9450b752ccf0d13a49d47415e5988e9262f43442a42a5532dc4dcbb96628a6785dccf4fc5e92b19455c5b8a736c3452f26a15307e4984b89aaae6792f1b612e07124c4b95e15a1b87d1060fe25cb30d11262f8579d22fcb720419e25c60860a5e2ae498a52a429c2a5352dc1525b91d28a19e37816ebb95a9a96616e5e85b9b63449d33427a9c8cd09f2729a94918212e26a9c94913915a6689e99e598608912f44d4568bd36cdd)
(br 103
(k 8 19 0xdaa289484fc5712d12d4d4958ca4749e87d06d20421d3727c4b4264528a7106a39725a88e89f27415e9789d26e4acad09b0ae474cd12f12f12f5149b8874b4a48a292f49417e56a52029a564381ec872929a8792e416e5a85ca5a5289f89a8ba4e89884c94e27a9b8584694ac4bd4914a0b715ab0a6a15a15a9892f514604a292f292295253342e45692519a56c9e84ea5619a9ba3a5484a427c9694a10e9b8b949410256a6a2740be14e57a5e4dc4a45c8a6a9220432896a3252c9e92b0b0a5e51494a6a4384389aa5e1c44103890e5f96a2c24f4790a911927a12b51d4b2745f94514b4dd1d0bb9250af4bc8eaae21c53897a8a15a494b714d11951440a8e28a23a5154762c232abafa2562ee9fa6e669662b24fcdd)
(k 9 20 0xad0b90caa2827cad17736d2d04385724cb787708728e21545152286538a99764f454c6d9025a83b8db05c95336c871534a44b9472f40be56ca492b204cd09293e09f495290b307d0631c44f96a5d91d19a13e5683348117216a334870a916a4e52904b95a2d49d08e93515aab8970ce3d84389727caf05c90e4a41970cd2724b8b50be28c7b2741461543593f2748706692d23a4e89f0ce3f9292bc449a223a2ec53889055c9d14a4955b28a4a4b313527cd988ead22b409d2b4668b54d45c8568892a4b79295dc13a9a95e19a6896e15a1421166896e16a2b60ea5b8b314a5c88908705f25c204bb122122448b328421c4b9a20b925c9b27412e2dc9d27c2b696a5225a5f8c104e89e9762e4569252bc495474fcbd4bc27cb48cd12b1a214a4ad2511d03ca3a4f8549b65e84a4a34b42d47f0d116636c7499a2f85984f4928f24fac61a21661665e89e8cd3446dabe438264cd0bd24c9289896a17a6d8c08bb12625a9495a15a4e89694512b47436cad2e4af4dc0b727a5d5393449a92525a244568b918227e3022b428d3d2cc6889a8569661669e8ae9a29786b0d12726693a09ea6a4b44292514a4fc568af27c8913536c126968c109f2d44692f2f4dd))))
(k 9 28 0x31e494b29590604ad474b2959282345711554b4475291665b96725613a4f9490fe9b8bf2a651caf93f06053508e95e10a5b8dd15315a669550ad4d54d09895a9c89a8cd4944e45b925264db1823551f25e1451314751f24a2dce912505f0a721cb785a8bd2bc25a5b83d99b1772dc4d51d2aa51cb311610ea985792a15a6882f4b710e2546893e17a19a5dc578b515a5b91d0b354c9f84b8c93442b42f4b727ca3ade26a2bc8e95329c9d0a723a5f8274bd12d1665b89696a4e426a0be2f4b31a25ba3a16e4b8bf17629c2f5251825ca5e172a2815a4d454c951534ac2ec8e902ab96e0b7344b093d14a1029a9d223a4f854c6096e5c93911d0af2d42b69a9772924e84b4b32e44b44e8b911d4d49c9a21666684e89f15e0af275771552e4bd4bd1f0aa9650a72d459c50c475532dc2fcb3143112bb8a70b75252d0ad4fc4fd2509fa5a2f4c14bd2905b99a0668eaa382548720c5697a28e1361424388f96e6696616224c5b8a72d416e5e8aaa5e609aa17e6da320153254b72d49f85b99a9a8c10514ad182948cd2ae92815a4a93f1321ed355045144f83352b16e2fc56a8e054ccd4ad5728a0ad51cab87b2b654c4ca72494274a2943194952528e89a813a4fa6a5692516e3046684f916978669aa0af15d494b5081172474494ad4b409d4b51d24a5b8d3a8a0c595312a2ee9796e26c5793a6683164ea8e16e978814e419a2b4a129219aaa9aa59a322a4cf)))
(br 139
(br 116
(k 6 13 0x4a4a716217e2328f88e9824fc5753d2a214127a28cc11064dc5d53f4a4ad13f4d457418224c9f26a9494722213a688a92d492847c9d112594a8947153494cd)
(br 136
(br 103
(k 9 21 0x15513734613a28ab794b1654dd6b09d66c10d634cfad6c98a5b06326b48a581d425025515652b226e429355ecad04f95a4fc4dd6b2aa49446492a962e4b506d16a2fa296a296d0ce4949b9861868696b0572aa2325a856a4a5cc9c90d1ec528488598b926e284b50b52142e49d0b32ec465290bb13a8693916f16f51428abda6e2c22c8418c62324d4529251b45c81e8b91a91b4a916913d2a459a1a16a544aa9454a4ad4bc5d07b374b180da1e98f02d81da6e1352f28e4fc5390218615c770c35cc4dd2b2c62f61142bca909e9524a44192f2324946d1371fd4b2b427a5093123229627a5dc98a6e5688c93d5144dd2f2d44bc4084089b94516a1fd4b2b4b90a926e27a1934bd372e65692b2c68689e9ba35828e13261a8a568a296a2da948958539752150d1725f8a28dd09b95a8693d24a4c45bca2895a1a8c8408b7a32544590af26e5144dc815642bc4dcad21a548142408a94dc03b5b44f4a913d1dd370c34ac9889d2b42751911628a928dd264cd)
(br 148
(k 8 17 0x4bcb485c91228e20c604b925e8c8225a313a51d3d0af25e9b89f89f26e2dcbb09b8b92745f88c8214a12942ccb914b2722f94e1a22e45f85c8a12945b97625e17e5c9825a8a986156f17b4dd5504dca8aeeaa8a352c55412f554c15dda90854fc1772ed3d66c2944f96f16613a9f8439760a321ca7182b1a1a15e4fc4185bd67057ace4f89713624d3709b186a38c884dd7728a578579370fe27c59ada9e825cbb09e2745a84e84f5142749f08928c4dc7f05797627c51ada978608305771860c127da115e9786094625c5294e11a1374fc419691725784dc974bc4bc2ec4995e1fca50bb186538d60a51acb705dada14a2e69f94e2e4bf2b428e0fe27cbb8c15554b0b54f4dd)
(k 9 19 0x5783a95a2f425c1cc4f947146234b6a620ba599061466093f0971520971464acaf27e27c9c8b56246089c9329b8c996e0a6264dd05293f13e4c4ad186065164408a514660846426246539204a28e22625b8ad040a326096a11225c4e8b71324c4599520fe2ae9789fa6e272b799b0af4ac5c4245752742d6aca8a66854861491182b889796b5542952b0c0a325dd4b43419a4fca58a32b45149b89d304468b910e0e65984e866966204a50a507f2041c4b315213c6096a15a61852cb52fe4f85b86689714aab97ea394e04b95a9784b99a2aa434554b35a45b84945ba5e2e48698227c0ce29c4c53f16e6689f51c1122044b95a15a1193342cc3f0a639a8e5f4b08b901c4b351cb50ab95e8697e2f627e6692b01c5314fc14ec58fe55495aae27c07e528852fca589288513923266ad61161a26689f2645a5510b94bc5446716e4383895516e4c46e96518216e3121d4ad18215a3745522411a3aa721020611062c825c592b5590da2725b89d083304a51590c294a66856a8a4c8515590c11cd250ad1425a85393125e2644dcb314a27c5b8c10bf494a90611932d62a6578b729c29c9f0a730c4185f8c094e97852d9330ab68b592f495194f4bb)))
(br 134
(k 9 19 0x2c4a4829c6f1312c5570970ad29c29c2fd492953d13d0578609629e8a499a1622b4bf55c9b96e05daee214374af5ec1829ea5627c4c43746089d0f62155754c55c95ac60a755c5c8589062dc3d85893e15155d635ac5244fa7e27a05b2ea6082dac62aea28af29cac8b92b49b99e27a3044f9462c62fc51867aa64fc17e52a929484dc753062744685c8a4937304a513f1664dca490211916c9b8af4d42e49b8a61452b4599371746942845b19c2924dcbb09d27c24422c8c9765285a4a517e5142945b554294bd1590a90af564a715908b29c2a4836449b95a9e826e6795a137172568875ac2b5732963d8568b9a925044dd5921426e578a48a9176292a2a7a2e2438678bb564304c30bb5b4b705284ea8ab889faaa518ae949029d59282568b92ce5258d0459672925cd7755464ca31552dc17ec6965604b6a5297854931172564224172428ad0895147f2564fc4bd370a51622e58d5bc5945d4bf112524524b155c19ab7858a924bca293760c146c98ac9762bc0febf8b714e2c657855cbb2fc28c9f4c45246681fd3115319aa295a4dc334b733c5249885f99e2e4c154525)
(br 140
(k 9 21 0x51423e4093d4c42245f86694e5985fad22aab08529762c414a538bb06e4f423a55498a3e4ac5f18628c4389895e05e99a8fafe4e82c44e95a5c8166668be1623345d0cd2b45c8bf33c2b42b4a304e91d214071274cd1d457427e5148129cad0538b7334598b12ca1b4408ca15a204a50ae95a5caae01cccd0a52748b1622fc5c86d2caab8ae8cf2b44f96b5fc1764745286d2ba5955715a1762b4b2a7a4a575055cc983f96e5fa3e5742a65fa8e5bc4e82fd4b4a409ea586128c28a399534f4b50a313613616e14a4d85d47c9f8ad55cbd30415a5f8cf2ce17e27a9f97f0538bf2b48118119a474cf0cf2dd531461555bc13e2c56f2d4264bb13d13d5b4ad03a95a2945b89e96a678a5ac617f1624d466a8e8e84d4cd0f65842dc584ad2c460860a7a8f93a08516251cad051a8e5a85ab5a30aa585699e5ca7211f5642645c42e95a9e82c53d1813045e8609763022cccf294438a989eab21762bc47c5794e21cb506d041ac226c5094916c2645b8a72cccf0b08b515e3fa3a1765e9020b616a16a5d88313e5753d23e594b084197a2e216f2b4cf0cf5944293514a27a668bd1690b754d1f04d51f2de568bd58451ada2e25bc5bd555dc2dc2dd4b0b7a96c788fa6a5ad1d27423e1065a9322dc5188514a13547c3895a15a264bb0ad2f4439720854742d42ee568b293a60573176574ac88ea9216a304bd52c31a5da7a2942ec2cd8519e29222cb396b5dc9e96d2d2aa85da7e94a5e13d15ec28ad13d10e9f8a498215a67807e4286754c4b853a7a0fa6784c84ca8a2cccd17a05753d0cd6645e832962b6833cb35645ad6354cad03354551c63ccf2fa608e60b12cc1b4cf2b258d652c216e33c598bd2e525)
(k 8 17 0x5f91f19e25c28e5aa621652d654c52d2b2820f68fac251c9884a4a728c4a4b12b40cf28a2d59f35a21c51aae1624e8678c152c5856b2525b8ab84f9625e8aa94928a344cd0b6a965d45d45b54b2b4304a98599465742c433d4b5b5371650b528c595752c25742d5510b12caa99ad4c423e9b84dcdab065d45493a6688f83f8b5146989a20d126a19e5c8688539464eb06182a58a388505894266b0aa4a721554dcb994915347c6685ac9a95a28d7709d176688688b10b994b47c5545fa5226a9b95a29c15e2fd2914e51823e4e8be4a4b72cc4d4aa82bcb726eb084ea9214b4d4275732a64c8cd33c0de5a45c8545552049c840a6e5694916e16e554b53052f)))))
(br 143
(k 9 23 0x17a14752c0bd5354b33e5d5532dc1532c4b716a59816a2b54b534d10165572cc5e8990b7344cd14d5249c86785a94d2dc4e4a50b92f4ac8428428d297e17e172bbb262ec53a9a19e51d392b427415a5b96615315e6fc95aae4e48f13224c2dcd10b730c274bd335354649e94109a91d16633c368851413355713905e96e4294726aa688d1ba1654642dc5356555c141665570b95a5451654e400dca92dccc91e3449faae1575845c8ceb029c836a329a95a6d82c65f86da3a1a2a585993aa68dd1351474fc4d56716a1fcac8d11620e0a8a2156723a17a1026d8d128e1a236d4b46459d851931b69a8a3a7ea693d2b52903b94736c4b8a71474d40c24f8a72d456cd11524dc1a28c93a234669d209f01d4bf4ac274b1059166668ad4751904fa325e9391d2504549820ad0aa8a395733428e4796aa48ad14736619e2fc668a719c294568cd2bc4b88e96ea98a98731362bc0ba9a9472d4529720a98e62ddb31365dd292cc51cab83792e2a64d49f09d0cd2bc55d772dc09ea38b71866097a2ca0af2dc5d91e16a2ed290bf2e40b72bc7f28e30c6b0851725882b4b95dc5dc4b93a68a323a454a5e01b4615572b42b44c8b9515410852f4a693736d25)
(br 136
(br 151
(k 9 23 0x5293e4645ca7e19a5985981ecb30aaa1a2b4b728e2fd1904e8b74649f0a7264374166c0aa69c85682cd891824e8dd1325648915b1664e49f84c8ad10d2dca72a41065785793e5e814a2d51920ca293715268a7a0b514ea99355444f421420c53aca868689530a997a1a24e856caf5743746896ec98a98d15bc2746e8fe326538296ac96f1596546091228616621c5f92215e2fd3d5dcb685dc5489750c4dd6d10e52c9e93a86aaa0c329c6ea7e1722ea5f8ae9ba2b41725b93a16e2fcb30b31fc6889f94ea38b6a72948464ac9692f42dd2908722c3749f0ad2a45382d2278c78c65b9571575544a53728a15a9e830cb7252a985494e15a4585b93d0824fa1a2ee375510ad9695dc618dd14e9a8b327e027466aae3795365c2f88f26e12e0d125d5b30c4f86686691e4946e8b921c13e55c5f06f65cbf9375bc2864b8618872965ed374a41862150d19a15a5494e1861612b450a6a27c6eaa208911e2a61455a50d26a1841b49d1ac514a919a568368893442249f1ba5b95e02b497344b705baba2749b9352a627cbd14e2cc9fa8e28a2cc1f45482b2514b32529f8a527cbb82b9a25a86f15e2ae8e823c5dd6128a25cb33342bcad18d2d2514ab8ad434bf2ec15a228a925256c2e25393a34a2c8928da13e4083697224a29c5c91615a2e4aa94514e15a929660a92d44fc50c0b75ecab95227d6d4dc4dd452b49c856cad27e5b4a188b0a92a28e9392e413e11259a6e4e55515b2c28ca6a2324f49286715e2b46085383394b5849493716e0b9494872cc4fc929525281669a9252e44fc94ac25bd5d054ac21522a21329b95a9a92513f464cd02d95220c1d48518219c3f81b8578fe20c11e408b618c2caa194524a564d295714527a9b8da14e2e4929a54fc56c56d572ccad03190e274478c115933455cd295a2ee59855cad19a30442a6e0af2525696e5d829c4e94315b4dcad10e5cc9f434cf)
(k 9 25 0x2ccdb0ee2e42bc2b89e8871325999e166a98248cf1b62245c869204595350b322c868bd05a94621c5e93e30a6084d89886b17e564b914a18636c1865c8ad14e14e6d99e2c22e45f94a19e12533cb78db23ccd17a9f8b28294cd5bcbe8b910e4e8368a72b24f50d0684a733c4e830ccf51c6d93e19e27433c8684393ab28439722ec4f8244cf19a274db2bca9a5610e5b89a8598a11466d8b9129544608bd0604689b609d4a4970da4c46e84e8ad5545295e2cc2746694b0ad8972626d8b32b4689591d24792b2dc2844b82b49d27212e9495e3a468817a5695e498a516637460a7a5fc252cb8b8a7a9f84a45b93a3f852d2b17717a3742dcad4a42f56b0ad30c749122524ac3f8db29c4d414e479292de30cb196e345470869460dd15a518374b718244a5230ca9815cb736c2d4e914e4f82f466857952374264d12dc9485146b17b19a4a50d1ba2cc68a7a17415e6889915226c5c8b321c2a4a713e1a27493f2ec13d63cad13a10e598594b32942945a8a11666682a56528e5551d0579863343490207b594568449592cac489c99a13234843a5256c1ec30c6b2ca2742ee568bb94526448975334948a28b5186ac85aa960a13344c90e19a529529f823c16a56ac2474a90b28d6a59291722242d5551ba9a8608b18b295a56ca89752aa2256904e90e27e4accd2a44acb90c7a7a9486693d17155d594340d22ccaf14e2dc514514a926a28a2d8b58204a95dc5946916b2ae599290552e46d24a568335452442ca578a90932e42b51d0ad2dc850cd2522cc4c9ba6d810e9e81f45490e4ad610872145393504fc87285772d44e852a1a1771b4a295a51c9f33d37))
(br 146
(k 7 18 0x161059a8e2ec2cc8f54c2fc4797a2e4524598b92ae8685b82946d634488b50995b41729fa8e016c7351d1914713e0ad4644f94a9faa615728e59ab229255cac9526782cc89514a8a5e010ead976869472a25152f50c1454bccf4dc958e9)
(br 116
(k 2 2 0x4642d4bf)
(br 159
(k 7 18 0x2b629cb395e2c416a478c115a15a5889d0ad29d531721662f45aac20bd0ad17621cb53525f99b4a4284264b318205b09a1fc5f8a127c368af2ae25cad0bb2e46699e17712e13a0ad25cabab65253d1625797f17e15521c2a46055b2b42b4c10b91825acac8ab94a12e5697667828c4285893eaa86188c9412b216cba99e2c4ad0af14a23c60922102102568bf2ec2c219eac96d29215e47b1a28d2929d0d4bc95937)
(br 149
(k 5 16 0x57856a3a5dcb599e27cb793d29a2862fc26a644acaae5acbd96f36662c6196e19a608a351c9c941)
(br 134
(k 9 22 0x2dc2dc2eead99d1632d256a52252294988ad2c65197128a16e28cc150c2ca9aab24f413a2b626e26e29d5b152618dd16627a529760ae4286693d08129c2cd4b21c4f8568f60b329c52946578ad9623040a5505691415dcaa97132a2c214252a9215a4b84dc3691233433487292295592da2f62b2c6957068ab243850a922c8448a115a30d190c33045d44645ec29c911d41855dc5799a52ae22a418156c6049d09a8c8bd5540b66682d94eac85249d15aa281b415a57922ac9890af524232578a710e5eca29372ae5dca4ad215a284a90a5304bb4f4b715516e27cb88b115a5f8438428ea10a0b6bb88715e5b8b4a8a1726082a49d0a993a5c89ab4a2ee5545295909d4d55b17b302564a9ade161275451572cc2dea295b4dcad15508114a55c326c0aaa8c9450a72a41d541055d371572ccad564a4a7a1721865948f10e2aeb385c95a2b29b8478a105792e5693756c2741064dcaf2b4b72ec46429c9d0b623c598608b14dc4393e678568c9961594a4815ab2aeea59b50b72eed283045685690a5a5432da2c2a093d61416e4e95915aba817e5bada59ccb93d056d3d5bc429755642d6ba98930616b26d6d4dc15ecf89bad20af245430bf525770d898d0bd0b32bc42aee488bf1ba14a60a9615b4dca588712e14b4dccb9592dc5f85b94e51aaa1a7604ac8294af65c5256d0ad24452567141292bbaf615e15a538564ad59c2745999e21d9b4a52f)
(k 8 20 0x19a1b88f13658c948b150cb485497211e21412c2a44895e5349495a15218ca49290b594d2bc4f8f64c4538b327458c5688f1665346899a5b84f8cd10a51854c1325a99e2c252851cb38af33cb08a32b454c0bb94a4784e8d2284cd23a2de55c3385f08f29c43817ccd15a5baa66785682ae4d8b64797e0bb056ace67aa6578cb8b285d91d5245248f15a2ae9a99eb0809e21c3d96a0be5b99e23a5d9720832b4474b395e949662a62e45b84e91d04755509d2942748516a5b85695eae8aa89d097475530bf2c5291534d410a5b8c128e21c4f8a11665d97a16a2ecab93d09483692e4e9570a52dc2142746692925cbb09d15a2d4b92bca385d97e68a322a52f)))))))))))))))
(br 114
(k 1 0 0x0)
(br 118
(br 142
(br 135
(br 145
(br 99
(k 8 20 0x31631616c5244c956688588a730c132578ab1865945051f2b422a4d41643e83e8992c4af2ca13a8f84c97e23c969a25d43444aa7a2d44cc21857a4223c4298a0fa6c8688b10d22545f8852ea5942ac4d8c315e908d923e56a720a495a64850d5117b4e4a2a7a048a721b53d2542742ad3d28c4e57507b364364bf49424c5689924a057a42a18790534f44385694649450ca70872ccab05895a2cc479755ec186568c50ec1166289615222c578b61212646e4b11521dc5acbf11e3647b09e95a4d84583da42116c18a397e26c5ed3d0791621623d89ca7a28cab345110a71262c62eab291524224ca08fa2428883447d4b43141dca9161254478bf21ce9)
(br 83
(k 8 19 0x484204b130604448762c8b50c30ca19832b422c8f143023c8750cbd8d64c8a18b7816b16889560d1222a18a319a928649be1921d21463a457cb18c6c5ac22423288697e0462c62c261463cbf21a318589252bca18344a30ea444c31ac30c5b1cf1252824356307491151457c928c0a86b090d15d2c65f8b198b0533443290d63c6b09d11e4345b2de145494b694921a9f90eb58ad10d17e17e748cd26c4841f53921a60c4a8b195a494485751be26c314e92ada716b0b588f57c5ad5b1563a43a52d524b1823c3a4ab4954112528aaa874a1a11e9f86ec74ac616a364ab0888d937655b662be56c9b4f59714310e126324af0af444b184995b0e61bc3341620ba22286748a289d49423d3d18b4346f90e71c4949a94721a4f5631ac0d6b18760872d45286490d079344b11213148b1212226181cc6713a214868991d24d8688c923e4f415a214c30ad62c4ca8609d325250c53a46f89b2ad87)
(k 9 21 0x2f627a2423a5492a6558bf074a3e5bcaa823d5f5ec9b33632ab585849b0a2a722c41f488a7a1628fb7611f4e4bf9752c2264a32d6ad85f84c8bf344888ad2bc3245a84598a4fcb5858aaa4890d0a32ca0fa5140e2628994f43456116a1a247a2226c4a8d9064ac2344a102a55f356908a19260c51a2908314ab01bd5b2acd12c5111392654909c98a748888a18990b2a725bc52946689851be2ca478e912a26c9d0c91362c4286588d903ea7a344c50d14fcab0e91cc2c4a48d91d24e85256b13666a4a1d21d2518a28a344456c9c8de0d10a328a74874afa3646489ca222755b5241493a55b13a27a55ac61a22f6748afa221fd8b15b0ab5056b05a8b328ccdade27a9faee1463a50d21c33e15f6ac3a44e4af584618d62223f8b5ade2dec29330e94358712526c5f9550c8ac23a462d771661d2c28bf525a70334a317e6893929200f228a55a72519623244789c99a2fc2749c89109b33499345910a19a22b62920b552423ca16054319b26d610a10439460af34539524969565152105596528a3145a84c8ad2c42bcc91db21466cbda3e9ca7a15a1424f4c95d415a4f5390a9a7a5b4a296f149584d117e60cba8c0858a92a883251f292a0a4a37c2baa184388f28c13290949099574b19252ea24aa2b1628a4f42659b26c11ea198330a5d49eade5eca9862c8f24a2f61a2314a8961484b795350cba8628872f62a6a1a7a37c2d40fa4398a519568885691136547)))
(br 138
(k 8 25 0x23ca4aa65b48f87d1372f218e0f29baaa5b44b5610bf525110215912b229cafa922c224216b2acb28a92a613c3c9174dd490a14d4444bf2b421c2b438a42564588ab2d466851c498ab284638b128c1629b95f2b21854dc63a42a08152b6a425d4c89614e421cd90c709d13710e1462b65447d15a9cb221468b8d9132588264c71625e4528a11b2505750af0992c42ac4e4b1132438889762b429c2c4b0a8e4f8518a493917b306a395d444c31391328ba42061b1627d111172ecbf08722e30c15e9c932669a2a18df0b082ecaf18e29428c9095630c504578a52b4d12b224258a864a80c713257a722b54325299827e438bb61c1332c42a4bf15aa198e65cbb866a2e47ce9)
(br 82
(k 8 21 0xa92a251851a9212225210a2645a4a91173455314913251cbb33426668aa20a98ab614d15142a4669452c416b51455a92a1a4a15f2a44f851a8e644b5949054a8a5445aab22fc5889b89294616a9e8a90558d66282ac6b3445ac498992fc2a4af8911464f86184dabe58aa61562baa395b2d643a2237c2c451c60410e5588b15e23c733145d87b1622d51112614657c9f1850a319c2847b11123cc322e099184a48888f21111e4732b5210cd15262c538152215372ae28c53ab62c621c47088a6e4cc9f88522e55c9d21a5f8588cd1ec18a689432665ac8b0c55ec334438a713a2a4a291f26c5684395e2ac0ad444a486e50caf8b2aae19aa989ba7a2ae9493327e5d9d227e27ca4863a3e4a49085693d28e4fc62d2150cd9)
(br 89
(k 8 16 0x1430538b1a8e4f42f8c28ad1f456d9f50c4d95618c56c31cab1ecbb8888888bb2641328896216a5586688c962538a902bd3926427cad3240fcc7023cab1f4338c71363785885893e2845484c99211c578cd0ce3d810a559923352954c56ca3a661330c51423654309b28692a8e18550cab02acb0a8e1ec9293d50c2acc71368897721c2720bb2869e9923340de5d94314654855c9e9922a4ac9562321924a8a32844e4b154c2ed210c9286b182ed194cd17)
(k 9 28 0x6694703984da8e5f85f06e28e578b111647c6719233e23c2989528e2bcbb08e4cc9f0731bc04b4588cd0dc5488512a748ad15e4f8c917e51d375dc27c9309315c24c26430e999d25798e062d952ca9c97154ca1ad604ca862ee26e4f94754d391474447714355c27c2728884e4a29a262c5689b51c9682c477324378a49375dd531471d25244d98e55c8f8888e90578aeaaa255470af27c3799f3442b4c950cab0c7136316998a3b360b163c4e9b711e31d9f050a6e62d8305f93951ccd9832665782c463a6ebb89b9395ac3344793327c18e25447a86558c921c0af31ca915a314588a317e17c2d860cc51422a48b0122589654dd77175162ab9760f626e4786b36e2fc5d8a30578f61ac5d95f26ec395756c2fc1b4af07b31c57c9c8ad5dcb181dc9b96b1555dcbb17c2fc568770bead9260a11462d51105daae5dc3e8c923c4a82c4d1494494c718b1d211f1d2a1857ab663850c23c57aa658cadaae176748b1b2e2b868c8f9d2bb854c69d6b2c62b8a9aee9b8be0c51a726ea18be1d250cbd8732726891921c2ae2ee3e97615a64854c54d572b665c5716b5dcaf1531cc2a62bc39891344370c19375ac4797721c2bccb87491110ac191f31c7b2ac1b29282d4ab0fa8894e15316b1acab088aa64788b0de2a6ad8bf0a628c21533173024a5893d54c6395e8898b2ee1cc7b15a15356ccb9792d65ccb691f2924953951d3f0538a111e8888517e05c4bb75cd38bf30ea998313721c60cc70caaae595471ec0d131c88a8655c344a728c1a251d534e40c760c43a2248450ca358c15c04f46b55cbb17e2baa628c2a6494b193947cc711121c5f0d117b46494a6661917)))))
(br 134
(k 9 22 0x5798e5445395a2929b8ad839858a7ec995d137352504b19430bfaca9f89b8b517e26e56866cc515f2d4b1a7e295892a4cc8aeaf215a31491141195524aead28882a429256d812ea3254312eaf8e4993122bf9312c6b089b8524c72b4e948c9c957006b31c875ac5ed3750cb2829d4356c1831056112628a5696327e14321c9b84b95b14e4dd4915b65c192a1b0a2929faf615a5fa4630e15d32ab5965524d5860c4dd5f19726ebba46bd9730c9acaad891ac65649c9361732b25849495b50c9c93f12e5d85daae978db064a3e09b33c2b56914a374988c945c918325532861e46388714a18e45cb515715d0ad285192864f45749e96a549450c91571ba1868fac219e42a7215f23c568618ab98a3252924422e8c9621424fc4e44daae90a5e0c0a5e548c928a4e52502495e514ab8a51572be50cb094148430d1f068490961282b4952294a10a90f6186678284a92529f8484ad2955d05094a28a9f9232c42a467a7274a660cf4e48f8488bf13617e56856b062a2ba84d8e21ec2fc872b29284f54323c18e4782849b252136908912b431c5b0ad6ac5f8478d609123d6b04bad61ec4388522c4a44b8cf14e5da5e0bb99e5d98b08756c4f84392f50c2b49115b57c2b4c189fabe4c56b087053a7eb595612f1f55304399e56ca98e610e4d8428a293f22c29cab1a726c31c7b2b64c523444d9)
(br 136
(k 9 23 0x4f42be152929662d6aa8d130a28462a8a27a989612b60710b10bb2943d95a0e63e8b189615a31eab8be242c5863aee19e4f48708b1762ac18e528f656cd12626c92d50c5ac5ad3d0b32ac67d5b1a2284628e916925e9897b12562c54cc5aaa1264bc4f4ab2dea18c74fca491909b4dc6d8142618749522ec5f8a706d176bb95f28e9f8979b20e909b9d22645098a968c71362ec6189795a6781f46c97e284538ab176314568b11224b81946895531c9f9612a64dca509b95a26e594529612fc618bb1623152116a13d364d09212fa584a99472b6a883683c8be17e4b86294a12e8c9be12e12e33d3f1612a6275770cf29c1627498e4bc364aca8e5443a443a5a4dd154ac1311566faa636d1f0ad1b23442fcaf0db2d44d8b10d118a07d314508e9136364688b1095a7e36cbf166bb89294351437c8aac257c9790e145344670bf0e91b2cb84e8b1344514a99614bc25a748ad5bc295871772bc6789098a47c970ab11e1d236c9893d272b789ea8a5244556112d50c5448aab60b137d1f0db54c27eb7abe09b2a64e96128a9794e0ab5bcb088f1ab514ada8e1be1229c86fa424553705694a1934f4a3aaa544ba8851414942cc928489d2a2854a7e2d417e74a5a122628a4a2a15a9c91931d23)
(br 138
(k 7 17 0x589a25643452f0689371322c4ad25e4b4ac9494e44bd3107d0d1052a8647ca99692b52f1ba1561baa1a721431431369095a23c439832b2a483e89c9ba27eaa943282988529390dd2da6452f11e429b2054a52a18525434e498ac216251847c38a626f8e9)
(br 111
(k 7 20 0x12b048d331234fc2752f2c44fd2b4640439629f88f17c598ad1325a94928215a9c8408b1334628a509902ad2b55c26455a3e5892d292988998994a40af48cb125e4b4a4855a569084ac97a7e19a2b49792148c4d8919532f625c48d2b1766284d4b14941364b88fa465549084da92b48328da11e242918f6648e9)
(k 9 29 0x4d9529589116f48c4a89d0852ac508af176748dd2b24a4528cd16a34448c5cc9494e2e6a38628ee2fc2a52b12b3a4639462644942a4c39d2152152568e94dc50c26ce955c4954726219a0f62b49d1453a45a92d152ac8959315442a498a82146494439a21624c8494958958b328ca913a244668d11d29489298e9986892d4bc02fcaf13e47c990792c4a29653445989e95707931c548b317e2c4ad14699858a622145aa7213128c4ace90a19422ea5792d2d259449a462649c92f484648a393d18e14a51d2127e1625386797e1912d4a48ba85891f16a51ca4a7a24651d2107d2fc4f53f2b4242a29a204856551d231ba98a720aa0cf4f45259f03094a90a8627a8f89b13909b4f49093213d1625689b1ec5049c9491ba23c9890aab848c9b08f0bf4ad5502aa949362fc26c9598e4ca620c709892b31c991623e92928a9e84e8c71522a62a4948bb55414e4c94a18e5894534431c5a9ba04b91f5dc25c5f11e4ac1ecc72a63e8a892b1cc5ac5d863a5652839a522a21e4428b126a5549c9222524f45d83c89706f12e2789f12629c2a24847b31d490972c42c52b26cad4bc2b2508a918e27a3e89d14a2cc4f45984ea5e13a6484883d8fa2466898e4c8639620c758cbf094a5e33c9194512325e638ab21c64454cb4aa209126454a7a25298863a8218e2843e85994e5886785f13e4a43986395f1364fc872fc8509104892e29c9784898eb182ccab2562fc730b32925886387929448caf8ab62c0ab3252314a0f2638559664d95a929b224a584ad96b23e55c568e92564bd1904cd432b416268a722425192b25e3a517))))))
(br 152
(br 134
(k 9 26 0x2be9088327e2441b22ed2125211e2f519121244142b196297933055cb1232315332964849f92f10a22a6ca7208513609f2143e8cf1262fca1069106439b245c6e89d14a31448c978a4a2e58826cd91ec27ca31234cc9c8a194b26690a4a0a7286978b532457c2868ba6e52c494674ca94508917ab292916914b0a3192c3b025945f93719524ab394291809b59d2548d4917650c9c89ca2a13609b0c8a7258d6b0a52eca1a921dcbf16b28c6485f9420b19714e5491ba57cb11b64f4324a48b39621ecb294d3061e49e9431b6294bd09b1425946d9228ba664fc1792f5530a159494a5e0bf2be294691561920d2142534c9524b089148c5247727e36c2fd431494cc5259d4842be0b0ac6b48912722be9e8b145c648db24252d3328a4fc9b9410c54a557097a9650c9f8cf24617a489290a8a4626ea9939296252ab93f286c58928bb0d2122bf8c92424a46d09b24a12525e4da464a426cbb524419b26089194b28a2845a83d9372964e4ab9361b2a18a5a7e17a2724da5e09104d9b29c97f2b6978cf1b657c16648a461b29f90e2bc628c314a45d11)
(br 136
(k 9 24 0x29c5f4529695ac5ad9b0a754d4308f1670892954351c162489d2106688bf0c993e24c2ed570b1a8ec194b2ee10e559360368ca4f4449222fc17627c6d36e0da4383108a1262aa4c9250be06b15cbb2f49b09b0fa6649cb4227a52c2648957417613a9c93668426c873452f023d695ac558678ab14a2f41f4a71371c47492214a304890854e45f8b50259221562f8b52ed3f3646185f91905f94a244c50c32965a89b04497a09b54cb52642a65e9626f92d0ab14a2aa2d46285394a1dc58c9728e5dc3e96f18e45827c6d92f37ca6965074922968d922ad481249109794aaa91964c314748539bebe82942c4c537c4e82c4df5746091518e2be9690e19e0be33c6d919296ab88b2be1269784bd5719c5dc8708b29c2ec4a48b51c6393612922c605a92fa4bc37d3f18714e31d3922a618554ca8c51b62fcdf10a2c44d9651a22fa574b088f2d42952d18228e8a9429581a4598b5112488314a109498a488598c51424bc9b96a112264ae93715658851d4b2ba5f9be1be25a628d117a3e8688399291565142ac2d98e538bd16a12509d1c45892227c4f47d2cc5f9b209d18e4bca689f26e2cea383dade252958b7b1613eae8d092f514d926c0bd514910b115d16725e51cca97a4d9b215d102524650fab28aa89d34426c409712ba21ca496a136428588813153904a48c8a398aa593d1392fc479be10e978a72ce1b61a52d18e4dcc348c2722be9e89f09b8f657cb109167c3145b15628cc1967136918db12352ca195722a4fcaf09193d0588c351d4b12b18a4dc2acb3a8e17a338aa95d2d430c8354c4f49caee12226426d5325214e958c34bcdf0df28e2d4c19770df296618933025a4a28c127233c6da7e0449621f4508bd1a2b49412be5549c88313e4aca5a2a8f82bd2d12d26d17)
(br 140
(k 7 20 0x18617e484284bd48c1225ea5e09497aa3861a5e22448a5612f55c584c315e29651cac84a9565344dd2f47cb10b512b2464dca11624a4cd37c6880a1604428bd51c2c52f2b2504df15e28e4e54b25a59429623e4e52f2655304fa5644847d2f2ca68a2a3a464917)
(br 138
(k 8 26 0xc11ec5656b45c6f98319a0bda2e9c94125a2ed432b658c20d4b11705e9172b660b3a4b4b18a3845d39524968cd29620c5d96350c29260aca9b8ad84c9852862965f88913a31cb28a588f3459d252304275814bc29656c5f53915623cd12c68f82fcc12ce292a58cd136594292a391725a294305652822849495312633c438c31473448f8ce58c14647c47d5307e504318872be5891725223e0dd26cb12ce2fc5196314a33443982182ad93e0a31161329296231ca191f25245c831769992106712f1821325f93e27268845906132344a5028e509632642848f1a108b264bb4bcc595b1560991292ecb397d2722f52f156a982a64c93e4dd4b09f19b17a97a3e0a394297afe4d84bc2f49493e2ac9b10e5ac9c8cf494d915f29225e286a58cf2d66ca56182294e9)
(k 9 27 0x12536c14b28aa39414b46a53926c24a609336141b626c66985494b111227295805eb124d9b63349c9821a4ac8891372725149689c96220cc389718e4ad3304c9b692a9a4f4b085546281955505fa8a9c8a698a2d4b295714a60961142215332a649495a2e26e2654309ca5a9f83c9a225a314589d232448c8f8c912308fa8aa68c525a294c126a50c12336cc12868b8605175ac14d36cb193326a45d1f55cb0826e28c8ba3e6d88f2d64d4b1943494274a29d29092f02ac9154c296b18c94bc2de10eb38b3ac660c22d3709b9821a24ca5e1560d62ac652c49117e9185591e12f17d534304670bb1eca52865849293948426e908bb3a410e18e0961ec570e64c9454bc558dd0cda4a1373041394857b14c27c851255344947b64c4e5a70ab13219292afe26e0ce4f827d2526431d4717f192428b2a729783c8b115648a461320ab28a649631231bc419390a98e65141ecab27d252ee182a3a3e1829585584bd831ba9091e242749366c8106296c59821825e86094b29c51cb317107329aae89f2945657715d1d214b17a378a595d1ed2f0c11d22549f26c52c92b0213eb784f8aba4a09b66cbda5eb4853459c6156b4954b1675749e8a89d22fd2336424a8f8e95141753f1692ba5151719a948df)))))
(br 102
(br 135
(br 162
(br 109
(k 6 14 0x53496896892a9a998608bb9335351f28203b9822254d4ac4cc5352b12547d5304d8aa98b51c9f9822cc5d8af26624a304a693f21c182a986710e23eb498618a30d2b4a41392352b15e2cc18a958af2c517)
(br 116
(k 6 16 0x1412a651c52450447c9f59c9684faae5dc21c7b1764dca3ab615b24c3b84b2ae4dc9289b976b58a192362c2d491953266494a388726c2820ae5d93612956c2049b2bcc909489b19c2bc8724a16521d6b1764dca5)
(k 9 24 0xad845c91891a3e54ca188aa56688b311f12b45458891152314890d14f539142246b0824ca48d148c8b91f05aca708756d232b20f68ba8626d211234b4ab85093953437653485068a7e1a28b859d2928e9989ca860c52346189f08f3245e8a309b1eccb8a4a2e91ad608508f9a22cd4154c51c538a111e9184e52328e11ea0ad62e60bd2149b2ae4fc136a993329264a52147246618a392321c4f9462a6186479432ed8b115187252325230d3a462f4a694154c21464a2e95813654c9e92323d2916b504252c59154e423d2b04d91e689520d60ca958a4829d495ad231362ec649472b2534a096228229a4ac5494728d21494524df09495f0df5249b0afa3e25217a5248756c56d3327e30227256d8f3564fc90a8e2c68ba462ee09f23c9188ba9208ba4a5b4a3ace48cc09334a44a5351494546f88b9572929c84a54714e4b5550d156c9e936a9863d2350c05faa6948c38285332f2a391726c51d412c617a45d230c31aca19214946296109997a272b9923554b288b82aa928baa728b894986252ab936266b195f0c350c9f921125094936438c528691814e8a9652525dd232ae1dc6b5242722c2a1a46ad890899a2a56d375ac50c2a69289b26a4b40ca9298326a5ad5726e8b89292130ca089c92d24a505331530a492545cb593e30c9fa5224a4cc49539242584aa861a6ea38a1ab65d8628a70b294e56d4932e14e948455395dc1351295dc772825346296314e4f84f819c5393e94896a99370a99420ca2f29495955cb292d06883298a2844a4490a72749f0518fe65c10a3faa64cc5d91a24a58868aca07f4a496aeea4a2e12d5dc47c9694e29a29a53a520852459709494e535571414dcc312916508d5aca125a55cbb91f26e1dd214acc1)))
(br 182
(br 148
(k 9 19 0x5757328e4548b84dca555c4f53f1475ec30c8b86ad375ac5ac8a96735e2ae3596951c14a4dd5714e1826054708caeeae8d591729a29ca3ad24d8a3ade17b1ec304a91269f85d51524a4641be8a92551cbdb3616152492830cb495d565371262aea68ae9d20ae24d3f14729c4f5172ed530c915e30c59c7485093730cc10672cd1f0c52aa2ee9b95710e4f455d4705f9d29f96b23257d5b02e6b59864389f0ae46459d5f2a665c0a366d490df29abd8a491517a554a6ad614229a2e68aad617b5ccc79bd26c428bd495470e91365ac3b9191265d95b0a48f62d222aa493627ec58a497617a5ac8ab1e56c2a64c8c32bc2b2b584556b51d731be9b86f8a49d23448ca2e9982be9a9821471612fc539423146884849b11e27c6493f18a74a9229249859c54d8b494495610d1554a695e1492246884e52504ea4a439365dc23892a2e5e824a5e8e91265249b27e57d3d04955359c4944aa8e28c74a3e1822bc538b095547d5b48c13d48d6733660cc59730c12aa2669289cae637d471ab28e5a49eabe136186a3ad60873046fab628e1829189ca4a314a48ce11213651ccb91f3047715555c26c9289296151c6faa61251ed1736c2f4478555732a6266a692309fac2c0a4a5248f8494890934fd570688b59424389b97a0ceab85094e47c534b093d2aa5dca491f48c0aba92d397726e61aa62ea55c5e95505391e9281848f26e266a98baaee29ccc9210bba6a26d572845ac4708914e8f83f8a748c9f0918872a6cc8473144946295336cc10c937d2b)
(k 9 26 0x282928e914e305530749422721333a4584d1524959028a89f8a18c11d2439972ae9082ee55c688748c52ae90ac2554a0862a7a2429a8b08d11924f4a08bb5bc81141494490525151234856124a328ab91725651c8aa32246524c19652b24644848c8998a726a4646359b52411557cb590e4fc9288aa66b286d8a724a464af12b5cc50d5961c2b691aee13f4948ca822568f85782f6ad98148c8736e4cc8f8ae2825dc6d8ee2820a7524b28a484fa422ec4dabec38e92ee36c8c8648508c9232c3986a6853b2e22a2667491f13923e314db0d12729288aa6a1592844e54923e8ca8e55c23ea39571254f49a9490c14544551908ca2a538929d2a98136a0829d232ae9589ca8e54d251255648a88a89a9a22ec64a921767484f92b4641829191f2566dade4789091929a1828a8538958bb32e5dc8fa7e56c999352321215248c8db26656caca7211f27c772ae1332d69295b12536caba8eb0851d230d14548cade26a4cca391529245d53068a920d15249a8439421dcab9174843456f24a54c64a8623e2469089ca4a324608bb3a49d00592c230533345152565dc6191f2b69c895a4a4d427e5a52550426a4c8c148424a47d4113f13e30c4c9924548b95954c4848f9d22662ae2a65e9471475cc5ad33494ad8df46537))
(br 172
(br 148
(k 8 22 0x1492e655c8f93f0bb5ad7707522a494bf028d5b5ddad04e55b19c5256b0932ae3169c8df4dc56c528c114626e4f8c93a40652aa4f4c14dc23c3b9d25244d4b0a4a29c3a54713745c554928a722eb588aa325d81123453728eb48df1d22aa2955b139584224910619421352848f0a145c4e83789293e1548b97525a4485289ca4a32859c9f14e4f4ad94766cc08e930413e2249a9825982c2a392d5249a9394549b54c15c19b26c7484da9a5a49f9af51c872b657ccb88a92559c0a31492e63d90e4d9830aa982b588c976618a4aa60f6234cb91913e56c770a516127c5acc30af1865cd2528e9b8a491529a4dd174cc22a5093f1570a7155142bb9861390a155c9f26ea983449f0ca63444843aee8b86195347cc112524d2b0c148408954d2525656c2f417a92942608911551d422453525254db)
(k 9 23 0x24a37c4f45a52523e748509474544fc8a8ee29c8c823e8aac2142908d11535f49e827a345472ce30426d57272a9a5a1761851824555313230c12d62cc2aa613e8aa8e21c9b29a57cb5943494455190d12823a451c6fa3247c96822ac5a8e61c9e91927e47cbd96b2b6a9a6614e534a09970a98ee5357709298643a562822aaa389536c51c8f80f6b3a66bd98b1155ac54d5b0a53a41d2929762d637d191b62725048c8db24a95ade4784b4e9096a8e25a2869292b4e47488f92d24a50c9586145451d190db4848f0e945c6509b14756c3247489a8e65041411d2c593e92847a3224d531355ac47c54c60887494a693330c1d454d251be6d84da2e11e282a99211b645c4ca5627215336d251253a44b5490c14848c8ca1a225a9c9412320c154c45ca0ad25352515356c4945a9d2169182928df2b66d92114d4ac574dc18628ea992d2c655cb58c2a6e8c8c91661253453924236c8b92b133272a68a9ab61474e45088b9394d48f94d095a7207d4ad3529a2924dd474b4ad851d2d1a24e48ba6624a534db12b4544952130424a4d5372aa524be859aa60a14851550c0d11ed2d22a55c57857a3e11f4e4c13a49d))
(k 9 21 0x5253324208f48c3a49d4b44cc96ade28e9b82d649424ab5a82325490a1ad655c438c1484126439d2b091709a868a2aa4862d495055312116b30425a438933a5371ac1775852316b2a64dc24ab5892a464b54114324a56c49a4245c6b11712c74af612d029d2322e55c9ba5a03f0ce48c3254d4b45391754d490478a11a21944e93752515304055c59a6a8f94154c0d122a6155327ca6a8e21c8ba922ce29c23e33823ecd8bd19762d670bd186316b0a8e47a925ac19247864982b78998ca10e2c49d48c32461a6e928266a9a8e55c27d170b521c51c96ac2274e9051d3d22e494a09d29093628e4cc8a8292a3ac24dca993f5ac5ad4129a45c26cdf2b68c829cdf087044a461b45298529c9b94d494588a98bb95726e618282bb9974b523055d4923c23cd390e4dd253042c291a2a0a4a46b0a4226e54cbb93546425a6088a9a250d174ac4f4152a6a5a12d21c2a44497951d251474dc28e4949093d3049b92b55c464df12545cdb))))
(k 9 25 0x12328e4dca182de29d2312b51cb39572664dc8f13747c4095337c37d2926a12913f54c9ba323044e94d028e5e93f2aa918af2e659cab94b12b58c9b8b1464a99be9288f85791912947c9aac219b4a5572ce5f49b96313a908272a69472529992b26a12b4dc8c850a522564954d13a5049aa42ac858c5725628e948734bc4f4909652c6494399811025b44cc18ab68f64aca59461b64ac2da5a8b314a2b85e84ba3ed982b95e192284491362323246504ba962bc959621d24095313d604324494af0af3145284dab223259a521923a44bd190730ca204b314ab19be2aa2eab1885242242b69252751709789f9372a213737d393024bca494b48ca9a322749493525611e26eac94125e2049a96313a4a5210749be1d2a991926a0df4e4a192326a19494a961d24081924e4678bb4dc57a9609b98ab694d30aa19352469092b09c8b312e33c608bb4dc9192f2425349593558c4ea2ebb84cc5243053328e5945ea72182aba2e09c8b10e627cc48bd292a5a2e928304929b62f499a6e2724954d0bb98945d292b654c9f8304a1847a9a5dd2114756ca98c92aa58c9b9331474fc7483051708d2fa5dd2108918223c9b95510a654afab625c52ccf4e49ea3e0a6aae304272bba3e11f12955cc11575f433a8e9093710a2968b88f1be5552b26a292979410c948d45019ea381a4c11574a51f0f6548a6ad22a6a4855d2950c53537266a2919272968b688b92f0b54acaa8b0ac613e485372825dca11212c4ac95328a3a515))
(br 97
(br 162
(br 135
(br 109
(k 6 13 0x24a28e65c4496714d4953323e1523055714d4dc4d4a683388955c9b91f4ac0ce37c9c97d30e57ca6982c98958872ce57c4b54726ebb899899a4a47d69)
(k 9 24 0x2868a92d15f485232522aaa38c6ace22a4e55312d252ab9830b8843aee60cac94128eb09572a6b1831c5392330658d1f0aba5260d472864849ca4a0f616959cac94927261c2ca53aa618e8aa8665c54c47983346a38304214a754d570d399307e48c518d614ca1ac68889292d18a5544f511053a4a2ae6ad2150c4848a94d4dc9f976018e558be9a9230bb60d432e651c8b05891518e29c5d9390ab1e45f8a36ac9b04540894949e9820a7495112722ae9491530ea98a18c748c24631d4321cbb818e5491550d83123286b1956d593f26ee58a0a661212ae5a49f81ac47d372c24942aca72ca888c92be26a4b492aaec1a8623ea09291361a24a4c896d1464b4565152c2555472ee11526c50c2386714e454d127e0892724d9153042228f8a38a913922a5186fad227299a4a1829f869d2550c86ab214ec18344a92ea60c2228f94309b2722728aa4a435591ac2229284449b28c5d1432ec43427e608639392e6a38d129210a1152f4893062ed114949a9622fd531210c72c416f23e5889aaea639560b11472de23cab644ba90e0c7242a194e08724a24a44547644524c733e1472f4948852c24457526c51cbf48d8b04987f14e2ec18e2b2b3890a2a2ed1149464a8655c44547167504159455434d455c9aa720c126a1fd212de1944d90d0932de6383452112126c222909565389097e242bba462a65ccb39813062fcac949242948495231431a28a854d4729227e2926093959c495554a5330bf0a948468979121564649652724ccab890ac6524a082b5214d5375ac4fcab814d29da713955cc131e4dc684969a2ac8c90a0a4a454b10b112522aac90e1461529497e1829e8a48ad2ae22a55d395dc4a410e272538c728d4d4844e4146304a717a31cb11972529e8292284a3302b588f0a72b5210871214e57709094e19cbf48d2b))
(k 9 23 0x45418e51c53a3e54c5488aa6e9c9570b14fc23e4a443a6655c9f93d152344a30bd8db17b31c548bb10e59d33296928df0929b62922ae94925282344b095911213e549822146f93d4b4494948929822a496a5e3a46481471826da965dcb3836c53a965dc528cf55c3583042b93736c55d432ee2946791626c55826a6d94d1d24f8a30260bcb384e40e6564770794e4c10a92bcdb1d2a38a719ead8c727e58d1f22a90814156d2118b4dc4853f2d21bea989ba861155ccb4b5655420d4b2728f8db25a88820492a3e5243c97925a5a444888a521492968a92d222608a919248523060a5e28c304ad2824f4222529712b68f9892ea1854bd6112f4cc9f953088a6e13719237521634484242a4a5e5bda91615c4bf95505492f484bf9554fc19e97854a22a0a4612f192908a58db2a61824bd2350488a9a18d0ad11f58d2f08d32447d4d02b44b192c6a4690a860c694b4852f18e29ca084bd4b1b65051f1214fca99234942224cc3b89b35629d1f26a24a42833d2123e979d229625e14b31c53abe2e6bb9592c68f88f8678c62ecb592f1772662eeadb0230242857d1f2bc5ea9a11e9a9432a64944bd1114b37539047c91825a7e2eca92b46e88f06b0832720875053323e97847d9728c2968fa4254428690887524c109ca5e4cc26e99a3e50ca99232c42d28f87718e4fc999d28aa1a028cad5342749498223d2122a5045352d26e14d55c9ba4a2946793f2aa48d2b))
(br 172
(br 135
(br 149
(k 8 19 0x27e25247c2244f53713331c53955534ad08950c3692d0b508f26e4482b45f8a10a14dc4396a29c4e436aaa9f8db2a68884dd5149405dcbf2426545755c338338b7a6eb58b114606b244252bb9a22c4c713f29d110b51524849e92d2be28d4d0444a92ae4dd51494a50b10a70bba225895a2845dc8f45411e8893904a43fa22bb8a91116ac2853321c5bc9b8a32a69681fc9c91524ab79ab2662ec21c8f2865e83f89c8bb97310e0fc8f1529b9430dc4ccb78ce0888f22c490ad6cb91f06d95327c3598f15225a2a49c94d19c8faae29a29a2929491109fabe479531a45588a89fa2207954d2926a508afb2e5385056f25244435811a4793620c4588927a8f8889a21a22245eaee29c3024554925a47c2b4bd1211394a4a092d57c6931cc1)
(k 9 23 0x14722a3060be4555f27e4dcb8a3e2be509111351153048715d13f47c5291521a544454608c949422a3049f8a757d390b10895a46885082ba3e29cc150416a909151633065a4bfa4a4fc9ca2222a29251c8693548468890a22306058912c28ad18e182be8c90c13449ea8e435256ac23ec194705798e2da15d1114221d210a3b1618223eaf8b644450843b064352566cab09c8a4a224f41bcd121a4d5250530ab0ea182af95a28e6890d484bb1151470d48ad51c2faa39a25588898e92856a1a4fc60d3d08aa4a4f5392c2bd81524949e92d51ca51be4e44e42889c8bd23e4d4a316228e9e9822524e45ea2a2e21f8305392ae575370c91a23a8538182c2a4a5049ea8e24a9c93512946496829c9c95525a6bc94a8e8a82b84f46faae575852ee09b5048c97726a8a99f1112d51f1431252862225893d15c3714308944450d2527222211f0bca351c4449b31c2544948f8b130452a6e5584b5112ae2d48684446b1114f59b27250d3f0ab95629c4944a49c863a868a85446fa4a4f4aab0a5dcb4a8e27a9f84f5474b44b44b4ae88aa4aa3a32bd88881e53705d585326ab8b127292832a5a60822258a4a43496ad216a8c89508f13629c252a38f28a8609150c11429492d12a2a45894a5d89c89c9350949769b982464db54c4d44dc8689b84dd2522a889621112c5871116349f886a9a2f2b0890890a6e29ca4a6a1794849b9392ca544a9ace0d124a35860a2a1114858326e2f43249331d430539871154949aa862929b9972ee55d6313729229cb395517e495291254646dad604e8a91752f48fa725445d92d49412522463ad251961094a4a8a8a88928c915123d2913d4e458a9a4fc5054308aa8e24a5094904383d8bd51d252c209b5cd37051d1517654c9288228e604518bb1b654c692ea10e5e96726ea4a5209b51c8a8bb27a59c92a5a0d24e45849ca524f45ac94a4a22cc719b47cc111537d33))
(k 8 24 0x24a50c4645ece914e869571be1874544bc63a5255d3326e05848f0c6a92569734344354b27251d2f2ae464969330ee2bc6da4214e252454ae96f14304845b50c4d96f27ead94e1d2a9a1a65c2a66fa8e12228ca3a9659c9985589fa32ab815d25e8695a296ad8a5a72584929574848c8c12a64cd3702aa9b9614ccbf92553426ea6947252b484a4c1187296a697750ca984d4998c1484b3ab66d80b119e8682c54356c1ecc908d1528a93f14d464ab8d12b52114b30424a60a6654c478b9a5a63a3e1832ee908c3833d2f27ab1947054a429f93732626e5d88faba25e31cbf97727ea5a863044bd391b654cab9510b137c96a221253041dd4d05095351c478a70a955c9493718e1e40a34b48f0a14dc28cc71564a46d1252442b4cf08929a5289d1824e490a22242498bd0a54640ea9091147d2b))
(br 82
(k 8 20 0x3ca7a4b45191543c50892822c9b8ab43cad15227a5a4c14849783049592526e2c2c589b43cad93329659497a3e1332426086395224253854af221e15a47c929434844854b27a18e5493717ea480c256942494890a18a1060a1ea0a92282318852f2224b143425621e9290d2c454820d150a14cd2f4640ce31c9091f0f22469f8918a98c72a48ca7a0b08c751d2150d0f09189b17656c8c94313aa691f07e5894b17706718e91a1a16b43d370a1a1a58463a5e1211be26e31ca90a915a48a1e5e48c8a10a494e5894b25e95a22054a222fca88a4923123256889410c72a42a53d28c0a92ac60a8611158523484484ad0a30349468884295224260a2a13a112428a8ade0892424b547454116518c110a1d4a914312326c4545496f2ac48d2b505250a30a3a2a5a4c099349426d334650f29a4bcd11371114f44dc42a5e2a69993f3a563)
(br 182
(k 8 24 0x3ca920cba3e9c9430d2214c125e284a885fa528a941058a2a86858a322864cc9e91f02fcad454978c94e45194124a0ada5e919492a24dca1915097a669c85748a8852824e52f29a52c9ba324950d2560a89a251d2527e2d4ab94926a152a68284a19532ca584aba4a2a648d512662f236d2b23e11ea49822822829291f2868685052532425644a3257449429a56a328aa1e12531c57c6714e4dca593f3a4042949304790d2a46b489593a4642148913d13d494c192b1b6548a09555748aa1e4dc6790d25e52c9ca2231628e445152ae2329f96737d630af91f22a0454a72b54d0c7494ab91f26e1825348f95726e64d432ba14361cb39374d50f25e061d434ac9b93927a5056b16148cb38c530633cad95729621e8f92f44453426e282b394b2852f15143c534a196727e4bc31d4b47c4e49794b14d4fca494118a43ca7050549304b39370b560457a46044a96979234450d58d21)
(br 72
(k 8 25 0x50c24236a2249404f51112d232d2484a911e50c6f8549691a45744f462a5a494568b09474844ad5713727a485690a3a22a185a4909932de929a24485495d26625a1529e8df48c36d510a91b4588448ad246908a2246144c90b4888a7a4296f09aa4a21cc90f2484c143c9780ab225112ba32521056a4254815214b18c89126b4849af211e64a424e45ea5e18287a1a37467ac612527254d0d26a7488881a22ba1eb088892b2b652ca098e088a1e55854d0f6a44459508789b1d2cdb024cc958db296ab8b18c7095a4287b1618e27e43d4759c4449093929c43c90aee21e36d37049497ac65c4af941484bb8979411d299a1a1823ba3e4a40df25e4949985ea1a2891125291814617a56ac65dd0d2ae2a67492522224a4850f10f2564ccada5a448430f633d19)
(br 177
(br 192
(br 52
(k 8 18 0xb091f2420472464090f11121e4bc8faa605e8ae8791f12a444518e925e4783a45729654d6f51c23e4bc6788e4e90d05aa1a2868794b0a093959c8c8e917636c4bd214cc8a89286d89b2a6879432b64bd4710f4ac6711116712111e60c5ed675850f1772de3992f16712527e52d2317b08b69ca5a5e296cb8a1aee1464950f0c136d0d04850f23252cad8cf2724fc88ac21cc2c287a464bd47097a1a484588869924e90e12b22a8892f2724844544bd1f06b12126d2312113687854a9636d0d0879023252d10f1b62ec9591e0c94849792b25a4e94e11108943d6b2464b44451f23223243c9791126c24225e53523434a392d56c48c61d2f222a58909114acc7)
(br 42
(k 8 20 0x33833a22149232a9961286266b392343c8a82928a89d2c25ccb3a664f448d1909095315c3283710222a3048f43c54d3f1150ad484ad94b1d28f81234f450d2115c4f5532328794b08f3a51125e22a22a8f892a22116878bd1114bc4751c222908e91824e4a5a1a1211334348aa4650c9f888a562c259ca1873028c889a2314ab13636d47232136998b3a1a12b4443990d1bebb8688a49111126092118a2d48c91e8785e891a324b48a886a2252c95a5e43848c88a423049c9150812d625a22a889212ac2424449b1569191943c47c4291910f0a95848ca22156be8969152324e55313a9588891f23255ca99154bca709088f95a15221427aa09612ca6089312129296a4a07116a548608d12d2928548b524256a2287888a324bc28c43d412324450d0ad292464429923a4c7)
(k 9 23 0x4549792b44426c4092b43c43c8f923296398969390e6454a712b06fa92494a192b14e8791f5bc4640c9a2ac5a8e534b78b5a564fc4ac9098369ccb9770c159c15c05e6090e3446494948c29d5312522246429d2b55d0f2ac10a1844b4a912aa08b11923448c98e2323249d1110c129cb388c8b397721c19d210e910a304a7222978929151824e51f0a08a1a4a608c91254848ca1e1922c421e429825442ad391d263a1a0a9ace21a0908e91824e50d2a6b3a5e9992b2223391f04451f2865581d5612a61cc50d0d29a4ac6743c8a8968478672c237d232b652c7493910f48422a91a3205137d1f1232324946295b2963a49c91f44422c044ac25598b0a24550f15d4308f05e95319d0f1431a23747490227467a6622248d3f25e1152bc8f8a122216115e44492ad65bd0f17a4bc4751c28e8a8458b085314762cab1364646d855a5611116750cab22ab78bb8688559924644da8e4acc18db23d0f11127443d0d11921a161464688db43c4652b10d2753305085eca14cd0d10d4542f56b22252c95a5e4383448c890a2254c10a559828789d25e5384351f2224ac4aca19191252d6584869533041a23c8894450f0c915a2be608d11d210d22d250af4842f56b25a24a1a260a1e4ad3331c41)))
(br 62
(k 9 18 0x26e9185894108f3449092b4544ac439234444dc485112568f8a708a949286908504aaa864fc136568c948c9e98254445539088a4243847c91a6e6accd8bb1b65ed3312f10e22a539235dc48c4852f23eb3a1a1822329789c92f2b68f82aca92729292d256638a389b823d4d17d2516f0a3454890891190ab485152b44948a92148c12d193484a350c648da162484a6828d1550c544b7969121454c19521a2c98db1153269182a56927e5343396f22a29d530890a3454508a71451112b123053a82549751b614e908a0b4a2d22aa4a18424a5053d22214e5890d21464c4456f19414e3225889ba425344455321a12c32a92242bc84e95260d15304192369be8784651f2462de28e6293744413337488a8e3a51511f59c48c242d79732f6445371492e647d771232ad0d1211af4bcc596f11f54c435232562428892d29c5242f52f29648c6d8ab10d4442ad2b21c2c4548d11d221a8c95125a25a9c98e0f2286a089292d0c15048508525a88888a3210a4e9690c90d1192428c2a924655111113a1e4568e615690888888aa60c14b4869115246d888a8627e8c860a5625624a24a36a9a5dc1e4a393d48c305a52323455104a8c172491892aca315212a4234524a1a822f212b30429c3193f2c5490b12a4c1a2224286854d4d4644dcd1454464919be87b7a0c148c34474a2a55c5bc97a2222a2de88a3e22a5387485352f286909390a72428f92309ba462e69791f08e9982ed21296b3a1a090a3e524c11d25449698e1b62564cca988890d534918ad2a4d28a6ade37c055a92889620a351ca995126a6890d45450c5bcc593744410a919920a93444da422d63455313736c5bd3330422aa693522237d1943d95)
(k 9 20 0x1372424446489293924244464a3e4bc15a8c8135210b6608224c144464a1a27e45490a5606890d28c428ad2a46a4908c513d3323c850ca9326b4a2222a494a994d12506d22a95a2229ac9854868a2245440a4610a4dc8f91524260a9225a484c911512b5346fa32878ad91f2227484848fa464544dd1125e31c3a453427c50c831115ed2f4845a4909114e447ca493f34e18e4652f2a618e32456a4618e48d9716f59c9ba668688c915242958c9848d674444552b0a925a454959a22544fcbf30629a1524ac28486a2aa188aa6a26cc989691148d210c1a664d44554d46448c889b687824c51ca34cc4cd2f12f54c37cbf10f48443d1104856143c639371114345f8689214cc9ca8614124a0c1644b3a864844854d43c8c85ed434bc62c4950f12f24a868a4a5a47d230b594d2468790d4448b090a4621a9993723e2824542c52312a28c5f9192428789292134443c43a224d891ab62ec16a908304a11128a8909a231431c9517e0be8c92f4ac47c5952f3a41d44485490e11a494c110f2f4db6a469)))
(k 6 12 0x9ca5a246948ad0c09621463e92f1a94a4a5a2a0aaca84f87d25286982464143162c08caa5e3051512f1f4d1)))))))
(br 162
(br 87
(br 135
(k 9 21 0xad02c55b11e2cd390e624654a420b128236c999692a69c9a215a1332ce5192126e1460d68b8bb1392ad430ab23cd1091a4254a2a0a350c11f56cad36d4d25a0478a33269ea462726d9332d6525290790c389f126ad94722e9099222e1434849495a54d5707915914650c3248508f14650450a4655817e54aa628ca18a389f13915217a8a95954cd117522e91ad60bf4a4a183c9925d89182a2429a251ca69590d15042dad60a89a21a2a490a3d8274d14e41e4b585090a8a8418bf2ec4d9622722ed2114d36d2508f15f2ecbf857cab62c2c42fc4dcb127e4f49092d2ed830ab56c15610a58a4a56c26d17055a7a948928b12ec2cd390b31769684f492a2e56cbf54c1624f55322e2b563117058ab28a89f058a6e0d60f62a4429562ed250ab4e42c2554a49591655a459c854dc63429c5a4d1455251255351750ca385894358c17655ab60892fc9fa52b582f46392514e314344448c70c51a21a23d8ab21583136484b10d123c56c4d95a0ab0f626cb15d41663d8b118718e51cab0e628e1625590a1664da7a2b612113f5dd6b1ec538c713651cbf48c4a49b9b615b50c4a49f9435ac48415644a4a4a51516726c4855d08aab61423443591f2b61dc2254714331cab11508547d290ad9622f4638b31ec56c9b48c22a909530ab1ab2c45f8628ab3448f855b2626d234e428e47d531770a1ab64858714e31d2304498e21c47821cd11f45a8a1139314ab136c58db28d11024c9c98a23e4dab624a2744989111e2b4628a72ec26c5d93e1623d847c929621ec43b1609109ea423d8409362d2968ab8bead83d8da2b6b58a69760e616956c8f1212b53f3241eca50328c924247c9c9124545d8448c72d4244548b523c52827e929124f4b08b525a17cc52ace9)
(k 8 25 0x6d8a194b1b21b69995a48c1692ee6d92924a48ca98c92b5171411a23651509c88524a4b51f058a668b92322a518918b11b64ccad94122a6f8e911f0448d916a2f53d0c528c559251423445689b29618a284a589b15a5fa4636c1624dc5e9be4b51711f48511047ca5965162a6814d2b54b2ee4fcad8930b61ad1f136a08bb0b528652cab4849a95302d44bace29a928c70a69628a9d299890a6e01ed372b4b28b1484a092548c4dcaf88f9562ec2cc628bb27d1114136c4e488a2e3650d))
(br 82
(br 108
(k 8 18 0x5d45985552f13728e12b524598bb4bd212b49e897863a425342b4d14a40a495a39a52428978599624f494a462964a4ac9510c295a344a889131c438a0a4227c4842f48f33c554288910d65983446395a5888a9769289b84bd3725256c5d9475b49185692116221c2b479106244559b9282166106438b10a195a63ac62ed250ad12f1e4438d15544945d8ad28e20c918f612550c2aab5a5e08f4dd210b315a91a7a8884852f0834f44852323e13e948b1256494494d10bb2b4e9)
(br 116
(k 7 19 0x18558c5dd732aa5a45dd4b4bc8888728e17347d3f1114f44453711f2149485dd6f14b22a978a4a7e0b14444d89faca24c9492561c12e88a6e1825dd1f12526ea3a4614e4dc0a48e62a5114848695314730e91ab608a558a18594a9484a99475ac14e9194745410e919470c147d29088a6e5d85f89b1762225885d9261628f85d95692a1e4ac17e9b92f28621a4bcac95352495897a3e4f421d250a991f434435251265656725251d33)
(br 104
(k 8 19 0xaf9522928a891a422d24285f89fa561624f421458a924a45fa461422926082ad4918a518a3b0215662d2d45c0bf51d2918b48c95a669286094904daa65dd2924256d570730bd18e43828d150e629242a2e5654309eaca06b2ad532e627c2ac50c494bf54ca08b1a8e4fc9083da6eb58559160b154d5b01f4549653044d93d48431d8315b314524469470639529e95328218e519563065e82248b22e26cb10adb1622ea197e91a2228612b24a8b84da22a483912216417c90a5212921439a7a564ad43ca692f)
(k 9 25 0x8902c62ec26cbd31231613e54a3e8a9692ae869293044992b25aa091704acc528c9e84aca312d2fc2f495a522ae4b53d09593d4a51f30427a92941146488314a92c427c5e9128784f40c127d294950f112314868935642a42fcb39591231594ac9b828c4797a949824349ea1e2c449aa203cab20b4a1e92886a461649697e52c97854c4a5592469295b26e50cc8894aaa52c979612f243515035a1a8f813e92a1e4b49994b23e50cbc92f18a8b982224a110f24645cc096525e256ab8b114625609aa192f2a425248d0f25e4991f0bb05697952d1f21e15291819e56ab2304a14352100a148c18c8f8cf1566089343450d15252568a922e9080a12ae56d7f0bf8874bcc14345d92922e9093312f22e5893e5c4b195525624a1760a16ec9f1520bc4485d95a0508bf49456b76229d10c127459aa637c2462c44992d23e285431434acab9294850f52456448c8f98a2f4a48928b2855b16af8b107308b4dc558a4aca4f51714916227e9086285f18331c3988b9620ca1564490ea18a497e182116588bf1569284283d9529ea4628e3169293611727c4f4ab2ed0f007b67d4315a554a3a464a4614a395d2922ac18a52523162c38a72be4b490a7a1be5243db2e156b395712347d0f19e4fca5887a6ead88f8488a10558f226d250a350428d3f1172c40c658a461250c52ed1714948ca095b27e22ea197e87856ca907311f2a4c50fa176568c127e17692a7a04d8a349445cbf43c5a4b12b615962d430ab5049f94b12547c43d234541662ec51d5b18948cbda7a28456cab8bb50ca5a5aa985495d29614b2fe1ec9f0a96349f85fcc698212e9b8912b4b8a462ed0d0684cca962ca2ba182a58a5976509a514b2a4a0b1a9082241e46795a1d4cc9a92c624427ca9484b4a46246a38b1aa621a31aa1a7e5548a92d4bd11))))
(k 7 19 0x2662ee4ccc498251ca695715528e9791f054d251912b24bc50c5ad4b45c2965e92f292998b395615a2d65e94b0ceafa2a4a4c112655c2664bca590d25225ed49824f51f4e411f2864f9829684a54b2a656c56939097982929331234dc2d24f9392ae2ad0d5040bd1362ac1622ac5f1369c9611524a4a095a1ac4384384397a14921cab25e608c7042a9224c5e97e8a859c8723cd105f92f454d9)))
(k 9 23 0x2fc3025554927d290ba1ac5192f17a544c102254329a2544ca3e17b15115152d4746447d631425552f0608bda8e8f95526694860a462aa55c99a2e02651926caa9632925bc8f98b54c5593324692a5a2c42ea1462c48b2c226ca58bf25e6096b2b626a5d4b288b9820994644795554c52d2f24a2ce4bca594948c5552928696a7218e22c58854a5248c9793d282574a89a225e54d3f055d292aa47c5e97f0bf524b18b1304928b515205a555292162baa2e1625e96d07747c9498223c4a52f4e50d0a314225a9789f04fa922929195514b4344fc9994b25a17a1a55550cc10611475643485194326e4fc979822664fd234944b4322a48ba90a3126f42ad2d29625a4d8fa4bc2ac4d97a077165651533222929985a94321c58d2f25a52c690ad092b024cd491540fe2ea99a924fc9495b28e2969b92f286b6826d3329656c9f92f564246449430a32b45594b47cc14e450c18e6a44d8a4ada2d4c14e425220b0224aacaa208d09b8ceaf8508ea0d2569a90694a41f5711471592869c8ad2ac142ac8438d24f982a084785245e89caa6575372524d49906728c419470b11469f89196d2b4ac91f1512a6ad84c8a08b128d4b1232962a692ac210652c58858a4615307d136a897a2969683ea4647c9928297a3211f17c348bd01041e4bd5248f85a5670ea5782d93315e5fa725843493223c136214bd1522fc4a4692da2b52f08f8f62b45589325e638214282a197e2b58125e1a92c46911e928c091f05f92f5ec4dd4b0fe4f8ad14b2ac2664d94b1565e85598e609a28a89b93f11f4bc2925689191f0d22465f8918fa644a5868ada5642652f1a92145649791e9c8a584d9620fa5f89aac226aac8a589b4bc47c97a8260a2a4f4d9))))))
(br 111
(br 116
(k 1 0 0x0)
(br 135
(br 145
(k 8 23 0x25491095294669533544a45f97a17e6185f88fa52928988948bda3e4f4999434d42f553061a62b085993156412a9a91f1424b4ae87927aa8830c66aa662812a55a6230c3b8a314e2629e88725e3345ba5619e9286aa7208916d24aa98872f43b86aa724d4bf2e416d2aa4e4b90b94c42fca51865e898a56335110b945c28a629430da56c5688117a4d48f99205f93d3544f496a5228456c9892b2864bc5f97a27a354cd22e5c849a8222e3354503552d0cf2f4649722563154123e61a1a05894e4ac5655b47cb6827a588aea720b32e2a29564ad1f2e410aaa844a8a2d44e8c513e988266a2a3e51ca9a3a028c6b17e5ba565651728624428e2e451a3e4bc474cd21a0f65f95b028c458ab2e45e55347d1114523e9597a151053a7a28c5897218b2e45b9474e51f25e24a17a47cb950c55c97a56434c93440d156cab8adaca4b4b32d64a4dd)
(br 109
(k 8 21 0x167055cb185896e59a564dca28a2a2a66864a5a0c558c5042ad11192166a682ad4126e282a28c90b36146054d1115b48aa5666a2e1832d645cae9494dc54cb09112924f4cf29a15b2854728a59c4dd3314515b224534a495b08f3149285956329226d4513e5999f0a9965282b1b2a0fe2dd8b08b937316b28adaaeb482854518a2baa69491ab32ec98b188733eadb0295856827d2b31656cb310e02cd65192a0a568b94702c9225bada25661830d2b3552909989991722a4e4b296654cab94724a21a5245982cd3756c2cd334a4cd1aa2fd590b5a2229213704fa924e577314328628c34545ba229988885991155c55cad282222334b11112dd2b026c51ab659cc551c6aa621aa4c535)
(br 153
(k 8 23 0x648334c914d15f4d414a2f49696109b5254504da92669925451704dd1711731e9595b0b933d634a498a1a2525891d23e01665eab226cb88bb256325172e4a38c52820ad97a3145389f33c3250d0b319a8ba5222a618aea622fc33c8b89f18a8ea3226212d0bd4c48f9512ac6790d0c530cb91925048c88112a6a822e598b198a3248e8c34649882c4448b90ca1d4508588ad97ea2a323148b8bb2f4a993513e23e95a2212905649b27a8b8a9af6166a4a229b89bab649456d3112a2628693513150cdd11511922e10d2828ba2a5e82ed5d4c4454465171122ba9896217a9789b2b61452cc6686691d47c14e5ba5605b99abe9ad1ad51c2e89f23a0ab51c9b4c42cc8a8a384795698898a3a1568f97a8881ed3728616609b445372c42dc9bab66e88891d324d1)
(k 9 23 0x46412f162628bf2d62ac22c5594947cbd4746e82c4599ba9a84bc55a2a29c9e91f17123a4bc648ab2c4d103248126247cb2864a6a464ab9612a26784da828689a95923a1722cc618499ba8c811d2e4cf4646ea9250430cbf02f4c32e4b294143417a589a21150cd1492845c9574342b433cb946455cd126cc945c0b94d51d192434d50678c52da5e82925ca8a23a689631474dc2f5292b622e5f859ab218a6684e54330d252220ab2dc22a2e22f4b92b6688a502cc5f13656cd1335111263146182ccb127a314619aa1660812cc8e8cd314cf11d3244aa3e08a90205c99e4f5594e58113922e2fd712c235aa8864942286a091f26a22e19e668c283b9360931224d93d2e2504b099a314c908f992508c34a42e4d10558c32e4d54342726884b4b95642721dd250a14dc1372cc9a8d14e4b92c43454908b27a14713d1471ab33a2385f0ee5897b45c49a6e21c9b4444449cab66eaa618a3344bc8a82dc9a9492e46285b8beaaa8a85393669ccd8abad6988aeaa62a65e85b93d5b4d114a16e8f85b452a1a6488885ca324345b8ad1192fcc30aba4a1868ca8a0ba8c5335292a24f4529150454cd2ca94864a3286852462ac6688bb09aaa25048c82725c949454bd0c4972948c51761123144550d115344c911518a4d8a494d30c4a46494aa2a2e15f058aae4f4a98c331e948cd2c65c8c93552b))))
(br 139
(br 142
(br 104
(k 9 20 0x4894752ca889f8b31371ed331562ec0a4b265456312e1a4668ac8599020f65c8bea585ec7b4cc5642724b94b4cc5644b89f97212ec282f6aca325256314752c6b0f60932554d07309ba66d594b2ccab0952ed1f1350b915947c43a962ed2505c8a8ae6a187b4542f2a89a124a50c9b88f97651cb5aa61621026288f8a9aa21bc62ca29372cca4a9a4d4264a48544b92a6aa8510cd2d49ba2a11f16617e8a972524baac2151535414ac27e999730b92a29594908c92606b2ac5252b25c5783a86d2c42ac2ad631721cc579534fc2ac588a9a7e3d8296558b11464ac4b8731fc4c8bf8ea5982546b2ed1f1752be5249b921272504a9a2a13947c52cb1494b70ab11f09362c439365ac27e52d1f29a4b82969fa3e369150ab0a4a3e17347d7725c25c8329a51c4644d8bb4dc4bd1511f495430588515554bd150da584a584ba325052b32445450c770998ee5788aa5620c2bcbf0812cc13a1ccb317e4aca28c955c4ac2043492b5944e873524db)
(br 98
(k 9 21 0xbd1444a49150cb99410cf12912912947c4e8b333c910c25054909d5fc30d3308b2824cca3862c668966787d17626d3712a12e2cc811373542542f4498af1025aca389b4dc17a9b8618e20c897a9ba322520ae2f53750d1f2421374a4a09a71295eca58a58870be5fd1935447d332c418613259a329582522cd3f15c52ccf1364ad2513727208a8ee9c8a194a2ec52d4d030c208f2122be8b8a5a9c82449b524cf06503cac2949552f51f14d0979020be9fa3e0915eca385cc619021732cc6f18f1594fc62cb7a9a8f94752c0572cd435acbd08111612d3709fa3e2a2598598c32c49ba66045a3e19a3b9371332cc9b08fb1e3d80415c49b1bc9b8ac872096618588ba2a2a3a9667a3223e1662c630d4b464669154ac9085e89b1762c25b4b994323e4fd4b05ea6ea992b354b91290a6a52554a0aae12e2cd190b115a28c690811432c493165162c08205370b124c3297d2de55c2049d1aab984088c95512e598a588e27451a926d82bca58948cf524c08bd26ea18545435cc10e4d8a4894906574a396f52c1264d9620be97851d4b2c20beb7a6e05f4dd631768c852441a864dd6b12114352cb993736c464174db4ac26c9b9492424ad5314326e4545289790699814a1469ca961222ba52af61742b43b8c1af6172bb82f8c322ab182b45f54c29962458928c594b4e42042e452c5f1bc6793724a24c52c3f8ee588a8881524354a326c2052b17626e1626795125630a4b8bb2ee149256458cf176a69154bc5dc322a5ac64bc644544b09162f92b15e2ecbd47cc9)
(k 8 23 0x99855cb290a2bc4dd4b2cc4ac5251519e4fca5957324064ae655c488af2ca4d84081897b2ae648ee2ccad093081594b109b2745ec8350c2041e4205372b49517e47c4c8a516a09f82c92e2cc9d1290ad2c42c428d29256488ae12639a32484bd1530a692927e2c4bd52c2c52b1362ec0975844897a2ca458ab26626c52c4d8a89661596443897a2ca9b84aac2166b899e15626c4c8c312e166b28b54ac1220d62cc3d81e9021a42444d2541280f635a3e10c5f81ec6f17c2ad2b2d20ae14c3b8bf15a4b817c6f0e2264298339565990a5e8ab91f2dcb10a2a5233c23e5984a99eb0812d510952453311f266958a38c292a1e4b127425c24a9f93a032a3e2d55133c21411652d4547cb10aa9291b52b324214679768c9212e412a588a585acb32c46da3212225258a5654c6484dc45496ac29091912d2ec5252914b2328f88f87f08b15628e5d9374a44a4cf0b14d4162408bb325430c891f4a52b2e4d5)))
(br 102
(br 182
(k 9 23 0x3251f0ab2f44a4d52e4508b315a25262941137129314b11371922ad21129374688a38b49470b9554a4a3e1865085ea4a5048688689f162888dd0bd21a314d110d09b4a4889412424945093d325530888a12cc3b8bf13e1292fc2c4b91ac4dcd12863144fcbb91514a33c6a8c943433c88867a1a0912e51917e3542e42e477324689360934648f84884dd192c45cc589925c84994227c568162444949366798a13f2ee50d0d3457b05b828a255391dcaa9471ec56a6e50cdd10d11909b3248a8cf2e427cdd1262b41192c4b3344ab4cc374868d50bf0bf1668c9251ba1625dc6296347c1722c486a3e23e628a513e17e568888b72cc6eb164584dc116354599728f89513e1d5192864942e467a1a3448a8509ba24cab08f98a166868d11ba2d80852aa58a6e2442e4508d115e448c52ccb899b2f651c4a48a89918a2946a97e3da4618a0588ee2844a89f2c651c22c9b1268c86e95a1624945689b2c651cd121a21a62a6e28a3545094124213d515112861a29290d18a598868c52fc51c488aa96229ab1949033d63245110ac97217a888a68b1464314c315625e868d54e42e48c95a21a2c46a8c33251f52c4cc86859d33444948a28b4a5210d205411413242b4c30ca1a44a47750c6a9b62d201e485204db232354b31413248a89912a11947c444bd1362642528699b32422a26d2f2ca4486b1aa5c85c8b32b4244648ea16623e16e8c912444528d50a530c2dd152fc36cd1111232594214a10a14cca891527a4dcaa8d59974942bc50857a9a13945442919112284204bd2cc2145083a8db10e4d8be6884cd19252494b293d22a5bc689721721115a4d151c3444cd57172464ad0a1085142444b315e4dc5c85b8b90c596f1e4a08a1444d111115716e444929692e491a3224a2a24cd190b94a4888a11865e8d602f5454649492f2a6454b29728f9620a096640845529246252889622949b8b93152b)
(br 162
(k 9 22 0x6a8b715633c589725543a95115a0b9264a68a514262a3e12918662a4a3222850d1433743745f92905e9222ae47c52d392aa10aa38ac95a1224d8af2c42664889913651c9b8f615a349720932f4a69421626aa322322525fa8207708b2fd1f05f9222f46789f43414b30cc526c11f314912cc0b28c96219e2ba18a12923e315632c49104d916a3a322725f90d2e5110bf0588ee2cc7b28647c2b44dcb124a50ca385b8a305c91a358b315a0964c82e45f2c51f02596e5fa961424444888d05dc6722a50c50cb1266358359111d42440bd2969189762ca483aa660ea594b74e45f15a8f9562964649b18a6884644bc1622fa324cca9855b361dc0be58a968f9720a193d2b50d13e47c9b3241664cd3914b27a9494727e55c9289b05a4b32ce53511139594c28d50648b71a23145fcb14453313318a11a648d5524222565331772fe4d8d55ac119136598d14442d2888895946aac69b85688d1191021365a5292c43482849730c6aa866d886821a9a97a26c17d29a408a994d10d594b728e5e85e8754d51f3444e4db1655045349e8b32464542e579292495292322946189e92935430c568bd23e22a5c99215a27a504408d515a2cc389424941fd571725548f8bd1250a88452e4544bd26ea68ad2828c89b92508115e232264519724dcb708536c5349b344b114d11530c2c4b317227c529233152b)
(br 177
(k 9 23 0x6a9222c419e2e4a498a928949ba1aa868122354b888943458972254aa89915a172628dd204434588d50b33744dcad13e50826c5e8d51562dc5888f8d52fc62972172435250338912e4a1544375410bf028492a521d48f97e2acbd1ba252252449721574a42cd5128e47c4d962142628d546426e6294712619e868588949860c3315190d62ac3a84d8b927286a3e1330d652d3728e6ea2222a29259827d152ac359471152fc2cd4b0b910d1722583582c45f444aa8b328e05f244a38a3a2a2664544cd234e4bd15a55a3e23e4549b18a6881364488147c1aa44a1a156678155292c095909b4a4c8a1a5448122249455a2a1561dc3596214102f8ee2bd432ae292455291724d8bfa3e2c4a895a6484552508d0a1102604505332c426c9991532426d114dca684cc9b18a684c994d1492ae67a5259c33c5942c53726c8689f95659d4b0730a4a6652c8108c94252450c7726e948a093329a1ecaf14115646842939137314b3915444b30b1354db17d1022ca888a0992354b78a0a9a1114342242cd112a24345a535246688c31aa32411297a328f82b4b30c90a621a5c91925e2fc2e46d8fe448bc91921a8f8754a45ccc58c917e354af93721a4d4a091914a2aa46585252998688a106b2fc4d8c314a2646a8c907f16e2ac26cc91aa5c8648272979a2524bd0d12a65f8c31aa8f8192284b92a2869494a423ea49290ea1a2a6951445151151422821569c855a2a4d4d130a54c26e5eaaa3549485a9852aa8c8aa8d11694d4455112525c8598a11a25685a52915654cb7864972929621661868a89ba462544d8504b110e64cdb13e264448a53152b)
(k 8 21 0x2e2948912cc156a18948559a29ba7207b4cc4cc5c4ab2cc3454b28e88859a321920ee5c8810db314a98928b4a524d48c89127e22452864972868d104454b2e42e46289b4342c4d1049b3e18a2b467895096a58a316e162162b288d22227e579366d8534db0db1564d8a519e28e5ca6648c2dc67aa60c552c594a58c917ab48594c554c24ca524692a6e1114e44597f37454c948999563742e45884348536c4cc4ccd10db4e4a98a544436caf0d12f5370b12aa4644354b1254e40bcab87715e434db5cc4e5231231234357f08c99e09b902a09b627c52836c8517a58a865984a50d16e454928d12fc43448c2f82f9392ac3b9722cc62cbf2662660998d65cc598ea9c8c5a8e0e22cc4aa86126569a218618a58855a224d8bd8ad22251c16245b16a986889b232434634678a52b48885f9191253454718524a26c868c519e9c888986a5813848a1a64a3eac92b))))
(br 162
(br 110
(k 5 12 0x9495728e9e95524a2ca9b9624b459d412922c648c5949ea7251d19)
(br 97
(k 9 21 0x12b15a22a05da56578b92924b4c9434284bf252444284b105948a873246508912b4ac95115517e9c89912a0912851114b25224a589511561622053910d0aa9612f49ea96888cf0772ecb947c1692b4454b927e25d0d26c0b107f48d1f0872ec5689193a5c8918288e25341dc144910ce5c82fd2b17c2964acbf1765084e8b925428483123111097284bf4342fc2e42f90d47c5d8af2b4bd09b09715a2fc17e5ca460be99b1666d3f09197e23ea58a11062ec7b04884a9065c99e8c852d2b1492725fca0a1a48c96895959282928192a594149496a5244416552c4ba5617acb85f15533ca393f2ee256bf833c5fd6517719e4ba865349b0f68c8ab91904e4cf0ed4324a5dd67057a22153444918bd24a4aca114a2564a499099252a18711432565897e11154c2521dc1dd391222044d9872861728c9621724a85897ec584b88c99e5348a9bb14a5f4369554cc4642722442f9164644188ca66c5858aaa3d85b45904f5112c2418a32462c4444919225c84592530a94867a9227233cba9233028c8a687709712227a9191620453462d232c4c952c23250c96a9a5443694925201d9462fc4a8459623b84aa32919154ac088a96528951fc8a9230952bcbb47cc50679725042e4c50a136cd5)
(br 92
(br 106
(k 6 13 0x8c89b16159c2044d45a519296588492ec2c4592e225258483042ad25c52b048d914644d5672564f5510bb1125c4464bf19ea4848c7717a28491)
(br 104
(k 8 21 0x17a4f4648bf0a8a5a4f4aa93922491a562c63244c85e94d2224f464b160c9272524b70a32cc0f6c59632f48952c1ac468bb9922b427812c8915a244bd12a5589b09791f0c917a4d41125e89e9928f85eb1ea885eaca17ea4a5617a5249e887112559110f626d151191922a208aa5e48d513249a961047d2f2f5392ca0bf2f49991a4652b22212e0992468f97aa584288d26c2cc5188712e4547b2740aa3d89aa5626c2dc5585b83592e05f2343687d0fe264ab47c1ac470b714c4954326e2d61f4559660f63b89b19c47c0ae3592b16e33a8e2ca14610a5dc2dc7325d1f0ee4dc4d95a1695444088d0fe46425ca6845491a3e1a4c092d232958d61dc4d9371566496203212425e8f8690af20c9b8770872c4c908726c47cb31222b44a82bcc92acbb)
(k 9 26 0x2964f41111aca4b2e4f42f8a582ec9d48cb49591022d29c88a0da528ad47c1161dd1f2664d83b99e0cf4e44ea863028a8588a581159d2c4428651dc08b15e3b94b4dc204ab0a6bb8162d09493162045b8af06d2ad1f17c2b4438569624da3229a4cc8c88f92f26c23ea5ace0ad27a4650d0eea18a1aa6418b88a1a329288a8830aa8954e49115512322ca5a222722dca895a0a599eb78a116212a27202face58a664896626ea886796520ca380be5444394724a1146b2c4508569165f85354b0ab106a18c90b12b4a3a52112322b283d8fe1a44e8a696915a25c679620911ec598ad14613262c6b0c5ada2c4aaa960ce57a460ad2c458d4b50c1625544e94b5ec3f8b7106162678b34cc2242cc3683f92251c1222b8d62d25796255a3e8c83f82cc771332fc9d2ca54452c52c8908b15952c9d0892ad1f12f33d0d2f4114284570b49231a4594595692465fa3e2a2a98269292345a52f2663244a45a49495126651c51c5351f0572cc910995942695502aa465684cc912ca2d25688a10a6485592a8c8a68c92669693503b2dc529624f48a85897617a9289c850a2a1674cc4bd1f191464bd27a5c4a8a1a9585549127a2725553728e0ee0f6519472d626e50ca98a1a964184cc7b2bc4644647b0928d62721394649297d2aa488f6a59661231064a51909647ca3837815cb3244a322cbd10e1370518f612d1f16323e232259665e9322960b2999360bd47c4d94a27212252496841a22554b1a6e09c93724441a32598a384d97b4bc46495122272464244b328e4b4b147c4e50d33c5d8454830d62c65984392e2bc97a5610e33c1023794b12f246116a98378cf08b48d4b17c22d8b0c68f88c97625e298588d628612922d1f0c692811651a3e2c40fe5891f14b13634a322ee54d0d1dc52c2a633d4b0c65844f53347c43897a86464831672a64bc47d290b14652b324c5)))
(k 9 27 0x47c4a42a20c5372568c962494c50c543447ca113210d11a6d853463c5686b25a2ed692843894922a9585345f4a684495aa194136c524a6a562f4889252464b53712b20c28c95a3e14324a4d84349b25e28d3710d176a9851ad6286918435372461c4419251ac28c9e89b23e20cb392f137534a4a5662992146434958db2cc15612c3d8a32f424a644bd3062ca4bc5a51f1691125884b18a2925551505897a519234ac9e8d609597a35a6617aa985e85d9623b82dc998ee17a5592b4dc2a2b49491464645a5670ee4dca9a8628654ca085d89788aad25e93d4ac3d82742f5154aca193e41817a25c71146c88b713304b98b2c4b58ee4bd3710659ca9a222664d84f44b8418978d68a94115125a55c9a89b2c44dc97a9a95877095a5e534bba3e2a2454a68a891f13e2c5690b14644bd4950c0aaa2a2196928e2ce358b116b17c8f88a8c69593f0959124dcab0ee26ca30b393d12e26c2fa564fc4ac1c4b147d530b106b2ec2d635a5621d233245ac1ac4f9462d63d9660c950c4ac4ad6927e0ee9b9621764ac3dac61620752c49b0d65049593f4cc136588be13a5048699b286132959666d9a21110bd28419133d4b20c4aa3e494a192b054c2221a458a965dc91849b162f86793645a3e045a3e5dd4b0b148c2b29ca6ea185e89f4ac1c42962e2958e22725049120c5045d08344426e889361692a64f4a49114bca114113643a1a6488f90d2cca508885a4b10b1274164732860b24ca322544ad25097434bd1b62b45d8a109e93206b4ac92888ace5892312347ca9851c6b06b28e3793304b0d64385b12626647c245231ecbd08fa56a19a201421cc8697a3da3e4f4a496b1768894a1a236c4c86521a4d89c96e5f851caf1472463151905da3220458966224d5))))
(br 97
(br 110
(k 4 10 0x9993d09f10a3c8af50c508951252c43b911)
(br 172
(k 8 20 0x2ca22a9285c9066288515e29214614a1b68aa926496515e868324b914b4fc27455c67817d8b2e42c4973143250d1564d923464464568991765e82047f05854b1ac9795a2961461923c852cc948c22c14b324771252b58b28e24a4d962948c8aa21921c40b952c459924086489b0f64885c98b2646144085c9362d49687b2662c26154b12a58a7210218b26cb905b49b2ce5249692562cc90b105d324949169085a82449c93d2e4948ee296868a59168898a1024340ee294c524633c56972254358b12ec0d2569561210772c58b028c991623b85315aa58ab2f4192589850e65945b82d4c92ca51c5692926c86811631664972172b0864a92628628972468685892aa58629761725585889905ccc552ca39552e4434ab1765ea328f83b848d192424c8464bd91618b151444232b1a524e42e52147d4b13911f2e48a88b434bd0914942e45551f2721c452c8c92a18b22cad094a329285ed253144d96236cbf)
(k 9 19 0x14d0a8851094858a3e9197a122b38bb2e44d94346424626a48c9d19e2568897225247ca4847d151112949f97260c0da9589303f92324a1acb913624d1f07513a2e4a109b2ed4b09329a6d85dc275292e4998ad59cc94345b427448d294644a54d0b12444649914a45448c2751512314a13a1b5290d64551f11f4640be8c84aa724d4929625c97e25614d1291792e52310629a6d92f14a95852852a56b3a1a17c4ac6481dd2948cb3a4a03b972255233265fcb99672ee17c9fa322860db05f52d4343449555017cc950c4c8b92722c573094a7e8c8a1afe2865256725a4449b13f2461b48a8a512b2c4bf18b08112305d52362d6d24a50d292aa58891a3212c09b4a4a488ca66c58f608ca664da2217a2e42f45344ca320772e5291ec2e4949621b41365c89929267826c831225289487f25e4e441a221021460836149f91915c8b13603326c258ee6482c258a520b162cc92a20a68891912a2fd2352c2941b52317e9582e83b92a5da3e6280772ecb90d61924e89992ab388c97e36cd5)))
(br 149
(k 1 0 0x0)
(br 92
(br 172
(k 9 24 0x6781a4c9464528324af2c433d791930344bd4944b2d60bb3155311a418c185e99e234578bb07707712954c979361a45e992176688ab4340d6678b137415a5e95519e4e4464c517612f2ca8c8d114a2ec831362ac2c452d250b52bc4b4bb1855244648315618a3449b32425227e4899259433c6297a2d652c5589b176888bb9631562ed511a28689985696e0852dd4b0911352c42ad430b154c9b3753715509116f2ca0de222244c558c1250c52ca48a96b19231ecbd2e28c93911a2222244e420c6f14b1515ccc58f66289ca2a5546784191a86820d0d27a528489361225581732ca4cd6324618aa1971464910b258833c92a325b8489a22ec4442229b94315e9c88309d2dc559ba5985884cca598925e5eaaa5945a85e8911020bd58ca309d4445448896617a528af0ad116324b708b33d0d0b517143452d5326c0b522a648952228684a962c58318bd13613222c6484fc5f0ee5184b96204b324325151324d86494abd85789788c8a1b1654c410b16b44188ca224d9231666784b84d812d531192c47716619e488a51048888890a16616660cb9848a22b18a692e2aa9c94704b62cbd52cc51512320aaa325e8b335a1385282242c555244908ad1925e87f1042b5791194444d9560cf4349189922a0c6628a50f62ac4a8b12225d81624b93f2462249c9561732725e8f61251224d44a8892ac578a307f1625b8488af1563d8d60a5aaa9ca220d608213a91a4a2bc2acb510a4d4c904c8961223d8ee0b1a965e9660b11ac558b32ec324a18589564cc9b3451f0b104a5631bc20d19129272444afa1a0d2c588c90e2461647b11f4cc27456939162344aa93328e2d29281b84b47d4b0a1a525fca890d2aab597a23e1eca51362ecbf)
(k 7 17 0x12e67a7a2044598314a59d3716b2965b8ab0912a6354528b095a4d88304d8d64f49c8af1a2a185b8679322945596626a4f48c92d24a50c948454928ee2ac4d97126a1366897f1112cc4dc59ace0cea1a722325696209b2c487))
(k 8 18 0x13d5ccb395329610208b1e43143c93613a35a221220814454b2662b49c88b14b4a41164d8d605659d1ed3313552c2dcad1535fc1fd551dc27c999290ee153272888772be574569555ac8c9665885892a0ee2ba6051948d3704cad60cf1628c93622ca584949b24ca4a861711371394f4b30ee2ae9189ba2226ea996204d9628894352c438444a5a6e5ccb7052d2926c4a47712220ca49433144a942099962b992314b0a991514b444b126cb19230b11411661669c9365244a89c96a0ee5ba6601f8ea59cb11562b4a48504889622343c89f28457a8e9b85582665788c8d616c49a724d43569e9372c627a99834a2a52d412c4a4a8620cd1)))))))
(br 143
(br 106
(k 7 20 0xaf05f8b317691a625c4b393f05646696619a5e9294c51d0a72b24a4ada6a25617d51c3345385e8ab2c52b26a0765da464fc2ae58c5e8af48cac88319e26cbb9712cc0cd27a284b3098a569a89148c6797112351c61a5204a88116a5641a748c954ad5128e12a54d35193256a593f0cd09148cbd4c51d2e452d490678b347491a32159232122b19728685c84099a6484b5351474c521)
(br 136
(br 104
(br 91
(k 8 15 0x1230bb54c2c52b17c514358a31dc1ac95a9208b1dc1f4b11471ac26e588e60ea978b317e8e8a709093919c15512c918a74ac0fea994727233a623242725894b25e116598bb97e2ee2723992e2b65783395603127a2f4c91021f4a308529d4509708b2ac4c83694e8e97209751c16a454a28af4e5230ab4cc1d55312f1232ac525534ac4541dc6b09917a54c8b5dc19c9597712b54d310650750d41d4bd07f2e42e5150932d44acb106b23223499474cd)
(k 9 20 0x54c54ca6a3a01b4a709719d4733451cb92662ec958958b913705f25ca694754c4dcb30aaa8e8aa3a55854d8334e65454d4d5dc334a286685da8aa982a6bd9668e8bc91d172a5856cab4ad2f0b93162d4a293702594e2e49ba5e4cc13507a3c88e9471f44e8b51122ecab54c52c2ad5324c51c464559724dc9989b8bb23a2aa1ecb954c4aca726469c99aee9885593f2a612e0aa2044ba6e57411a24c4c8fa2cca58975fd1d2b629c2645fc7d4ac14e57857a6e9882ba5f8a751c558bea2a2aa9c93f1394ac6449c899474b90750b09568e85aaba0ab4749c8ae8e6a285c9021569b88eaa614e097454ab2cccd48c15c258b1a460ae095956a38e21bc1d9492bc0714dc988cd2bc5daee116246156a995e19a2587724c2926692b0de5a42ad552b652c458bb04baae2343393707e9198f066a46bb854c3baee3d8be06f28e5dc2ba5892b3344687b48c1bc1e4ab15e23a3d8bb54c730b102fd55194ba9151552c49aa3a06f4742b9953165d4429672c64d52b0ad92e52c26e55977112a98ce11a0b12fc458ab1469183593a23d472e415c578c515b028cb10fe3784c8f65c93716423a2f92b11c4747517612e2724ac3594758c56c2f8b30d62ac4c52b2bc6705f0af25c5ec931372ec298bf0dc4dc16433972bb824c2928e96712e12e959562f83715e51cbb99a9797a02acb117c3b94b54c1565886b13d1461624fc572bd231150b948d2f04e9562344bc5794b48c2e4b106b24c4bc690ab0b148c2bd4712e26e978fa8e84f5230358b915d2c45d91d48cad9531ec06b2bcada4654c935dc2c45c8a98a3a5e25ea588d13228d1d26cc9))
(br 98
(k 9 18 0x2a66682e44889f9395555930c17e2624d84c55323a090b36465291312648e87615355d6314d12e3e84b97e619169580eeaca9667828c908b199a4c48e99e07b5dc52d834fc2448eaa64ac22c3d9531320c6958af0b1294b8a4659825e8ea56648bb86795327214e56c1b4cf29654c9c94629619251986a28458cf17630d2f2422725f8296488bb27261ab209730ccd43417ea383b8bf22c57817c4185b5472fc3ba9614752d6330c2940f4c356c132418499222945ca5e0a5922474c325e126bb8a395358c578de162484cf0b1b164740712fccbaa6a5861ab628e9793914b12e9f8988b94dd230a3242998588a309ba4623a4dc5f812c99515530a394625ea997223a15554c912c57b048a46618999190af1865f899a5e2b24343aa460c354cb156c28e498514a114728cc31532c428c3713758c55c5f0b133c28cb905c8ce63cbd97117e25ca3844aa697a96296908f611d08f262284bf0a31dc1dd6730c19c474bf0b32c4908e62ce51c8e95e186b1a5604dca52248e919256339212ecbd)
(k 9 21 0x12229658c2f52b3344fc8e856c30c574c5962a29950cd28ec7a460b796256423a9faaa9192f5ec252ae9593364bcb7a962a2b885154b59c296a2a925e814a4bc6694b4ccad94d1462e20d61ed8319e4bc6684495608d17c594cd2dd235142464497714a33cbd14506b2dc1dcbd30c246464bd16a29467883176aca1a25e16f123296534b8a62aa97514a5e9470b712e51c989862ca66a5625e13a2f4a319a246335592562ec2f45b95930d530b9a8a9a97204bd4517b2aab89371312b62f64dc9fa8a918a495b62c9115520c2244e82652362c19d5b1310b951426a5c89648854d312944c4ad95e0ea6682b24c55356cc313f19a30c988d6a38ada662ee0ae9322bc9baf615eada4626661a721724c461a3a26211d1ec27451c4d1424e45884ea3a61889514554850ea186668a48a490d51451c9bada0ce54d3125e0b912d1d2944a4262a394921a252b8a8a654aa87567c12c14aa993162c9192f0dd4b2f422c372614c315328e918a983fb165b84d41fd470aa93129691a5e644b92d2172a485bd554651d0b9232284cd2f44a50d4ac18612b2442a64892b106ad94b0488e2284c34c4bd1621668e8b92d4bf08a8b70b930cbf16610d14ab699a32521)))
(br 142
(br 95
(k 7 14 0x12a02e51918c48a4650c2e47b05ca8e4a42c4972326189196e2324a4988a505742351c48d5330e525631472dc12362c9b8964bc371190994a42944584b898a8e4e8b10f628e359722463b986a585b89792352c29623c3f8c62dcb9039b163d8af3440b923237a4625c13a58818d3113130cb951c51d490b961c26a26291aae2e6a39454bc071294c34a42bc51d233442c625e989232523f84ea321d4b74acbd)
(br 104
(k 9 20 0x578518a6a962c5230a489e22d2f12f1265345725625e2868a93f1bc116045af69cb062eca582654b4ad2318c22a4c88aa92a985a8539320f254d5914616a5896e07b51c28e2c53f1465dc9714b2dc0faa6a5e16a1762d52f07d52c518459621b40be5393a26e52c1161f84d2e41f4692b429c14e5ca5e28c29c459628ca4625e1554bcc886d2925ca2a5582cc52c972ae12e958abac62f85daee0454b912c9787b1ac2ac3593f58d4712b16258c5d87b1cc2e425c6682e6a892d2aa589720965253717c2e4c909111c12e30a988bb15958c5f4bc4994705c84999a2f94706e1cc8f0731dd530b9047847991544ab54c25c6b09588f2ac9b9632624fca9a8e32a12aa99762cc1254dca38b154c4b86b1ec3b95e08f14c59825c631462cc3b8d666c4bc5884a8ee5d851a560af13a24c22ca30d6bd8ab2560be4bcbb24458c2fa9612e1dc1bc598338f658854cab94528ecfa9616252c3b83b8a311e3db160de16622a3796228ca388f4ac0d41b5250810f62bc952acb906b09724c9b89285f2e42cc47a621163224dcab1d44552b0479268c99a9180189663c84897228cab12a2f87713724628c4ca2a19a4983f89322c0b312aa984aa5e3f8af4ac4ac979332460febb8af0cd24c6b06b0951dcbb2dcbd)
(k 8 20 0x31853956919925c43254916e458cf06684acbd92e1c4ac895a8e1dcb12142682452b146256171575232c452c958ca525650919320e248c58aaa3245b8912742284c99e2524ac0da4ad2333a30c544c8a7e5894916e0711949d19e16212845514bd16a04d852986186588cd4ac8b0f624c2943d88c93224422c2b5531365888ca926781dc619461465c8518678a51592463d99225e25e8c87708b28cb95ec24412c971660c8a6e6494728c12c58cb312328cb90a304e9722c24644b1e4c352c24425c4297251c05f25d230518975749499e51c5ec5caa612e1dc3894730c8b0972664c49793713754c4bca98cf31e949391374fca3a96588b285ca460b32e52f192958bb2f4c50bd09112b30c2485e99e5888f13a26e0e6618770b3095a464e4770821ec30c1cc1bc678be4bc1dcc322c22d490a58aba5e2752309751d2b12b13a22cb70c7b16116918f68c8459565e9722a2136678691563146199a4a935)))
(k 9 25 0x4bc4bc93186b18c516117231424a5c8315532bd2f1532962e4bb9860cd2b4b705ca5e53ab286858d0d4ac2c54517718a18a868acaa6294bd0a199a2d428a25225e564ad204c92c215aa88325294e44bc54c33454cbd8bb26e4e52f0eeac9724cc61a4204bc6696528aaca8664a322b2a6a1a25459822c97845a3254cb912952c5d97a050c952aa2d55926297a8e177272192a99721ec3255b15a2444c8b128e15e26c116868564a9963434a89311222cc9b2e426cb10ac97a48486a32978525292ce254a28cd27e26c90a966299e2fc68805d8c527e30e95a8a1a25e95e5b452959454c919a09355c3b8669375645396d4a402ac5eaa22c4d12ca33545324b69611865645f8b685d8910bb969314448a52ca2b4c08cd24a64955564a2a1a5c9310a286d02f668946ac83da7a14e5892f2bcc917e0a294e0d6b883585149e8d65dcc78c626e0be3584b22c50c7743428d3f0c51a221a408ba2b2574b118933429a2c615628c5f22c578b29a251d4525e959920c591656d5916d0c522aae992344554688a12a28692b14b116594868668a383faee519924ad452f4b90949165642c6a592f21a5645a84b88b3142e48695a6488699a0a298a9592a27e17e958950bf13f1763b8629634ac559620bf1dcad0ad97e5dc9983bac64fc66942177116488ab04888ea382c4774acb90a28b925d0d2f4c312f0ae97712b2fa5dc9495925c11d472f42fc1724acbd3157130c2bcb31a298a329182f52902aea98c32e24b4244508acae25ca524bc68899a7286825e15e9c8a51869196719a565152924a5453244e4bf2424c535))))
(br 145
(k 9 26 0x4c45c9296045f8c527e19215e5c8dd17e31495a421728a92502e4d50cd324af43412a24c4e9aa264c797113e5749f92b1428c822a478b1166c09a20504c51ba5895d26a2cc16a3149a95308b2fc50962142598599769885082bd47484a29352de06f2b2908244890b11bd2b544ad8908a125623ab79660459622fd2b242949726a82ec9592119e5c4aa8ad2e45b9414345642e50d3249284c4d50af0ee908434d52cc434a113e5c44a53f2ba4ad191a2ab828a959350b32eca39725544d4a10b93243025c96118648450a1a242a08578c94646e89f1a226a166588b94548eaca25218a959210c52443a955176474a0895895a625644ac998b92441729495e2629a82fa98a8e55457875176908a38af1472e49a8b34741429591d28e554cd2c41729098603a97e2cc62a422ed192f429c3152b14a2c24ac9e8a597927a5d822d5103b92b4845456f254544b319e4cc25412a9597918a116368908b2348812c6a3a620cf4c4bd05ea86c797217251c8912b50412b51d212842961729596311298a1a1429a85c9474a44744850d3246e9251a296911)
(br 149
(k 7 20 0xbd334a493d0668af2e45e8a5a5a554a4a3a1312c43c93d292508b482f4b9474b18770348589562f4628990a39622ec954753121c4a5410598ab34e052589914745096536c17e8e98623a6485b4cd26a504b1a1a1312fc628cd0afa3a23a4b4c319a2620bb25a8e8810ba2bc5a96521c5e8c512d30c66a8e5c86199223a6d858a8228521)
(br 165
(k 7 23 0x14933c2a64d45f97aa39194c4524b99b68e88e99222227227c26d112aa14a48a1a2545884dcb101d49793658a2223c869a222205c9361d494a224f53719e50d353742a69b92d12a2cc5e8cf19236c8c91d2529985e8b925a62433d4905cd470932f53127a9a8c91470b12f4499612f2524ad9655642c45391d33455ca4898a6a6d9411ba3448c90d26630c9491125e90925)
(br 173
(k 7 20 0x1290a39212e451d192f44a825e8884bd1554c2dc58d334fc9b9432cc4c41dc4f4cba665242c54311e0ab50c445334dc4189b96e8a9a20d12c519139232949ba1712ccb2959172464a48a51194a49aa4a05da524dc9293525a4bcaa8ad2e450c6a8d125a4bd39115504989210b91a28c83455925e51498aa61394cc94a2212956430c77167504c943430cdb)
(k 9 26 0x4a418a64a1a4b4928db16f3062f48a9294744746dafe15c6784b5210b314294898a1a2b21ba13e2ad194a468894a9a48457d1d4fc1295ad1d176284bd11d504454454d505ca3a948bb54c1769089f17a504928b10bb11d2f490a326182be242969594744893d27e23a23a90a5212958c9693f434929192e4a0826290a3a2bc4f8bd27a4548c9252c4cf0bb23a2acc917b252292508892ca30cdb11d11523a36ca48cd17a98890a523245f8d10d1131354a28c943492a6aa181062fc629414a4bd0bb05c5312e49e8c5292b485ad3157caa8db2829092d1530a7025a5cc6922d432e4aa84598a19e2a6588968bf1264c8a7255210471722f6a197a2a66d8a98db3251d1294646e85e8106474b92f46ea2a4f49685da324d5631a24954722222a0ce594598a38852922cc4992d2c64fd190be119594969492524d46b1294343448350c1ed114bc26a22a5996218aa48b921a09a8af1268a96222c5048f21a6884744757714226c5795657caa8932c60ab2f414ebda42a381168e898ac62ec13d8308b2acb9135252464b133c648559292925949a9b66a823268a8e58caaa5e0db18a16636c2c4bf4746e84d42c467a3a908474cf28e9497222a36ca13546492d09e9474b49aa2225244498a1a0668b15ed152d6434d118304dad68894d4bc26258a4a2ed534dc09bafe5649f94927c4c5714445695527251c9a858d114bc1530a9a82574b2888a9268a6e5642c488a621a2525430ad2e4dd26a2f43550d1434bd1504fa6e17e4450d0b89725e96725e948564949aa4dc868d12224bc98a4227e2e468a4a15633d190908dd12a5c9191423448892f2ec1b4c91b647533)))))))))
(br 110
(k 1 0 0x0)
(br 116
(br 142
(br 135
(br 173
(br 104
(k 8 17 0x915142fccd24228a948b10439620b65f854cbf2ec4cc5d94e17627e4e8a918214e9198a1772ec17c6098a2fc3e8b11a431414e62aae15cbb88f10e2749b09f14321c18a4a49f0bb23d3716e66a5a09b8ae6687516e1f44689506b1825286393a13a58942098aee5f93d14317f5149698a2c45582624e97e2b407d27c7b0da17cbb02f98a5583d96227e48423c7b20d3705d93e4cc9b13127e0752ec3345498a29426c8327d5706698a3385d96e2ba2e29184e94a53a220cd07d162304570c61623d83d9764f80fa628156628beab93e33815cbf13a4d82f8de09b2fc7f02794a27c5d89b0c10c257448d2d1a4a705293e5dc27c7b14618a5585d94e14a5f89b8ce26c8f0ab05b0d62ec2ec6d1cc2ec3686b5dc29cc12dd1f)
(br 134
(k 8 15 0x5f0638d64188f08726c5043542c55d4dc2a419e9b97615a14a5496e2825c8c147c15c176ae90e23c9b27a3e81aac095750c1624fa462ae9b89ba3e2ea5946a8c11f424c605412ca4a4c718433c578328b12dc9b8c74944941369f9371422dcbb286b58b28678af09b942639061375948f0c285323226d7747d330568439525b8c1891156638c795718e5c84299726c20427a27939514af8184b2929162c399726c2744d95215f13e4295660860843a3214a8f89b1722b46a9760309211bc5899e24c638a52bca7)
(k 9 22 0x5691e2fc0dc5f1562ec19e1222f93731426cad22a3042649b99a2b89bb0e0ca33e444a99432920cd1ec67c508b69b9632fc9e8314bf08e3345285f0a61f55715625254c9b1824385d8c12dc0cf47c608a527248cb70af17633c9b11519e54cc397316e55c4190e0b615c5b8b910e1325146309954cbf0a198a33c1cd1f4945343154525e54c61cb911e0e623ca98d62628a8b709b65c63c8d0a99364a94e05fafa65c509631cca9827cbf02b93e17e5b8ab1cc5d8d999e08f495734dc2fcb1aae17d23caf0176528994dc2ec9d1af12d4dc3d85d11a3e81f49d2c4265570a497d61c214625114dcc522a14a4dc8a96e5f90e25a0cf47c97997262be95324a4d8b18a095e6aa7e5480b624ca918120c4d93213e1aa1aa3ea821aa27cbf1360fa5dc1f488a6e26e9f90e098953246bb9430bf55c3712a0ca2946a90e12623c358e60cd21c9b2645b97619e157264a09362dc478de13f29248c989771432dc9945425a9b89f28a25aa082fc9912a54d494a455c6a8292b486aa6e5d8c60d2139262c3a2a278978bb54c2748a89b27c2e42ac5da6e94826ca98af13a548949535ec4f99e5383197b13e9ea42063d372fc4dd45156194c28ad5945796332e9980f612643a6e1cc832921061193144e90e58d430359061d8b90568d550caf06a8d64781264e8fa234578ad13e3541d862a4a264bf18108322a18a5f8ae9aa48c5b93d19e3e85b86290e19e22a5f95e1622fc5b8ad366418b926423c6f0c526e2fd2516c6744cc910e619e1bd9f12624228563172524a70a72664546286a89509194e629330765dc578578be4fc298fa14e9b8872acc7)))
(br 143
(k 9 22 0x2dd7b1530668eebd945504ae92526e14566c5245257113f16ecdaf2266bd84a898857a86c394e0b0aaea49452be4dc998d55043145dc504bb4fc5dd330c529c9baa60529762acb717e26c53a4a16e286a28ab2ae4dcbb8515774fc9984faa6ae95214a0a529c9d0f24b45484f9822643044f9561ac096957114c529c9b04a9361632a6608732465395d2b410c528a723c1310ab2eea48ee4949b8a527c3599a08b27454962052a92ab97e0fa11e1dc458ad0da2547f0528ab244a703f916bd96e1823d803293a2a666aee4f813eaf9652ba55d7717e4cdb333e3b86092329c48c991620e61772b46d1825b854c588a71dc9b2ecd108f2ae12a5b852aba4e42944f8d108314e48cb105b8965dcc10a513e2f85b83b8a529c2dca289514a5c99ec58b185285b99e2464e577146c589f6ac2a433c5b8a92eec58c166c5045793f11e2044989f1a214a1724e96213a5f83369992927ec3891a8214a6889330462caeb2e0d114a539876ac0853045785496224ca75ec4cc4cccf14a13362ca4aba3457726c33c9992514a66866c5f8d126c5b1252664dc5b85b9532941d4549721a25884cca509c94e2c49fa8a08548c9f304ab1451455049c89285699e534b98c14dcd98b995e1396eca995725228aa08d15dc54d6f092aa664d3f0a0aae4dcd998f1455dc68b560732dcbb8a0aaecd8a093f27a4e453af615754c579d737e30ac78a0b3676ce38a997b2de4f49f9412c2cf8d1136a189f96f1571a2bb84da869183585b93f1dc538c7a86136b79871772a69ba665d833d8b15e2a66ac998bb84faa64cc5fb162945dc733660ee579760fa4d8678ce04da662bc378ee344928672a622d9b13915f26650d5d1a23057b1ed0d)
(br 95
(k 9 18 0x14a45c5249f87725a6889b84e94a4c86392616227445ca118a21a4984dd0d22e06e638509a22862faca286cb89f97744431c3e8a70be1420da96a2e0c121c509a22e2918588934357f4cc59450d235e449419a3b93114a4e5170a486d1374c49fa2e4089f9a20c124c6a98e9482d64089345c45cd1098a669f95724226622e5388ab0e5bc4fd5750c4cd0d05708aa2e5bd9b30e4a4bbb762a658c54d8f18f14345d6b16568dab05f4b0a2ea196f2ee19c9196b65c21c5ad5302c44eb3614a5385298a4093d1262d6868349a28bae61774a49f14313e266428948509314f42e658ca11528a8948d2162595331194b5170989a28892362c9b04dd6b21ca089fa922ca9982445293214c5784e0ec26467aae081265210c129c1529b8a7136278b293f07d2824f4812d648c998c608a8fa29ca91dc1492a4252928949324549e9574fd7324614e4dd4307d152c593e09ba86ae8a70285371f45c8a74cc2845794949459492ae6868628b589e8a48cd1d4c108898a4a53127c58923344bb)
(br 155
(k 9 23 0x232548c10a50ad31c608a69654349fa6610d4cc9fb06266bc831d3314a26627ade0995dcc588ba5a21a6086299a0a524c60a4294899853853a662a4b105f182488488e62dc2229994a2e4484ae9391821422144994a2ae484b90375cd290358d518a3b8b09332ca3144351905334563077182b983bbb6438528538a53045b8588a52222e533096a66988b782c4c14ccc71312ca52427cc114a14a8898ac591609f9572dc3f8c706b24c2dcb113eb18b60478d122e31d6b08f62cc518202f93a5749f8ad31c23c2ba6393f4cc8b83f93e6282f8e62dc0be628c116e668b2af22e42c6668510be2dc4c47313109d18a6090e948ee050a6627e4383e8e65bc9498e2e44887f13e5885b860aa64cc9f8a511e9e8a98b498a25a998b1a7a33ea689c8850812948681845f2b407f1d5172e231cc5169514c129cab0c709998e558a513e1fc4188f1263d81a243a7a1552ea4c4568ee21a6a8a510a284326a998f14a5a53d16b5e45a56f2cac585b84a4b767c4f4a694e2594306092d1654c4d113d524c50ae850a1ac5a6611e2dc9f83064c48893f34492ae64cc8771c4f41a29892962c7302f91e11e11eb98478588ad2dc3349f2823ba525bc1dd3d06093f1dc498a54cd772ec1dc50499aee2ca5245282c4bb0b12ae5b8ab8ba1823482e8bb19a508608bb2950d08b48422d1162ccf)
(k 9 22 0x24255ca98c727e50454cab05da7eb58538ae88731c5d85757b434b18272334af45c438c7098a724b45484e8c7304a292329c29ccf153055a2e1392aca70ca1ccc516e05f22c4396331c5747b21abd84d84d99f344bb5940d12ae0b72ae609112ac870d158ca715e1ec172579112ae604830731c74e5211255144e427e24dc713f2bd171ab5143452126c2e4bf883334344142bc8608a1344a724a5da7a10626c10e5084d85d94e57853a222225ba422d60a961cdb890b2e33ce38a2ac62c626cb91565384d95e2d62bc8352405f29c872c62dc284ab2922bc2925cca713e2bc4595327eb5817320493336b084a95628454d4907714e5ecb90cd5949b45c29c4583b90e63a2a0b926c26d0d0a52ba2ec8a85d93122a5782c457945435ab0d096145ca2aca5385b8a53448892d0834fc4442b4af3362acb198e99a8627a02f9161161dc1dd3327a5b9060be4f8ab0b922e48c998c0a420ba6884eaca434b785898e04f8b7117294989114f4305331311cc2705298a21a13155c3f8a145c909114f45f0a2aca9182725c94a2b4628b70c12a4918c71aa8a91630a4e45042ae345a14f496921292608304852425253113357461d230d1292b78508508851231dd492de4b44a91118e8a9565384c44286893d59463d331aa21a5284e549454a72ec284628588c5222538b910d2dc29ca517618e4f85bc929334348889f18e5488a8bb484cf06789f26665c4587f5ec559171763d88b86786095653892a1a10a1af13e8b860883345571572853d0aba1ab798716527abc80c1644aab0e4449684c90a45c2942a4cf21d4945429c96a664da8623d8b)))))
(br 156
(k 8 22 0x1aa19ead94327a15756c26c615432bc55cb597e1366785f82543d8cf6045285297e494a14dc2c42ecad9352dc2dcc305892ab1860a9a26c304bf11e2bc27a5c8bf15e26c254c304aa2e608b109315f2acad84985d96e22d7709b1766199a4b861c5baf626a12a5b91617626e57ca68ee56c2e495162c78c798667857d5b15b46457d5d2d218c57c5a58f16924a538ada6e3528c85396922c22cc79372dd4515d26a8b8d288baee56cc2aae06357c9b88b0aaa694a8fa660d14a4a18b75cca4a1a31496915)
(br 138
(k 9 28 0x6d95312e968991864c51f0578b98da57c5186a94e549694d414212e9883e95e28ca919e5dc47c8b4fc2865492d52c1f457a662664fcbf0a1ae627e27e30d6b19e29cb095d2b669ca9873524578322b58a75254b2d24cc14e409332fcb2a420bf204ae85ac5757b524968c516245833d210a14b4c31b65944cc4c95e17336c61a3e9581dd1f2664a856c274568af4b40af4cd2d322bc97d47c1dca72aa5b8c084fd4b186186b49912aaa484fca194b32ab7856cc35fc3497713f1cc4387d2be968bf12b16f1869695f2f6ae85794e25ab2896a666385cd3f13f2de1fc970b952c284c716e25a53837aa624c3145c9911360f626c770ae24c538832bc4fc2c2b9929286a595325a5f8a1aca4cc1fc0da31caf0feb795f14b28654cbf2f64cd2b14327e54ca48bdabe4ccb4a3e8b847ca714d4848b94b0af04723e17645caf69c2a48faf624c22e50b22b989093f176c0814e5c8c32848b18f29650c9fa5a15f25a6192b2963023e98e9786391f13129c9f13327e9186785495b1164f5331312ba246998d389985bb4e5497304561c6da6a17305593e17a6a5344e92325c5ccbd95b1b69fa3e24652caa97348425a2fd3311e63813a4c8c531c3e82ee5b91604ead250c9f96e2fd5d47c0b0a9a4f4a996ebb89b04198e5fc284b92b69f8af97e15ec39692969985dd335ac0fe6391f01b53f1fcb72de61829a99aee50c2e4ae831c995bc57c2bcc74cc22c1fd5d18ebea7e30ccf4ad11)
(br 144
(br 134
(k 9 19 0x15e1860ab1552822ecbf2753329212b12b3449d1869e85ccbb25631ca5a5213a91a7e24c2929e92929c12b4cc4acbf2e648c4d93a29d5f05dca0a562fd3f14144404da562bd3332e56d3f57c4981334452b3022ed3f22c31cc3850abe619490cd88313612aaaa562fc4ad4355c2a4a715b48c56d5d33c4f431c3f8b724c3493f04f96e29cbb08f13e2dd2909592324c2d8c30d22569497e12b2ca4586d95b29c6199e27a4a4688b712b282678529861a233d23030b0252cb28732ba2ae948ad952344a708b2825d94219e1a2958b297630c33c61ab62562a4c74442ac0aa4b8638a948c6092633e0a325c6092630cb709f92317625d5725452829c55c6124ccf0bf19127a2944aaca1d42ecabaea17e9494109f97e27e2ba5b90e18b55ccf2c630d550cd18619e344750cf1765284e94e09d5545296e18e0fa5b8a714a4ab02508294295a519e1a2baa7a31cb6969445334dc2ec294a132a55c3489d30e24c554c99572f666c22d2b02e45395e30ca989f19e1bd5b17e5daba34430c5288719e1266384997e55d3309f14312b4dc998d109b2865d853a965cc4e94a14e2aa12e529a2296999261572bc618578c129c8104694a254679490c719e538529862bd7d4a52f)
(k 9 20 0x1d4ad2664d5170af50c23cc725648c5141d53305694e9185756545d370b708f25614b27e958d193f2ecbf0d127eab8a74f40cd0cd2fc618b90cd29454aca1a214ac09a55d53713f50c9aa662665782e452d2307527e9993a29cc744413630c4acb911615d4aca912b1166685849e84387527e2be4fcc74ac9aaca50c195754cc22c14e9ba6652a222344a99e4bc27e22c3f8ab2845ccb91760a92ec53821c6116c349ab0bb2e46397f2a6ad8978bf24c3b82757b0ab8ba538bb15724c3342fcc748c1165d91718650453a920fe1b629c6397e30c5d8bf8ee23c2858f1cd3d06393a29213f05c88f4fc615f4d486d2965dc6a40c2bd89faf2bea5ead84e9525d85394209d0409862e4952eccd13d14e5f4932bc14a61c55c18d2d4d49189309d04ca6a30949126ae82bca918637831896a56a0854c9b29c0c2618a914e1264892331d5b0ee2824599e0af30e4dcab87f0568ee0ee5c8af14230d3f17eb582bd550cd28429d7313a5285c84a9762fc930bf45c2b4538af0de30cc70bf27e5ccdb4a4d5))
(br 150
(k 9 24 0x3e9a72b48f0ee3225fa6e2bc4d89faae50cbd85ec772ae5e418aa093733c15a2755733e1fc3b88f22c5f84885f2dc5dc2fa6604799e5686798a5384a4cf17e2dcaf47c2fc628a6aee10e0bb4fc6397e29c4fc6896e1526da6e2dab082a5371650a918e9f97e27e5b8a715e9889f8b197715e6144d95d26ab297b57c4fc18e9ba6236cc2898aba4d44d94355c56c4d88b26a67a220a4ac26d98b2be5fc2dd5b26a34463a460a926a2746091f102154ad162292428950c70be0ba4389b15e9986798a19e2ee63a821523344ccad177344aa9351861333345dca92f2678568da28217f2b56f2b65f416215231c654cc428c301fccd16e2fc5890630c5488f1c156c2a53733c2c4d159419e4e833c9d1d43357d0a9214558c70c7345750c32baaa84195b26e204688bea6262a7e88a5608f31c274678c329a2fc33c750a93152b14b4d51925e45c1860c6b0810a43a7ea0ab62842c2ad8a11562c52b15b1410fe9f8a160c459791410d0ac260416c48ccf50441ab619e3a8314cf24c30c8b13a2b6538a493f2c450426c47848a6a29ca4ab622c3b976548549410cf1424c89d15b18a5385396222cc70b595d244a08ac9864fd2905d0de4bc9f94145c574a0863ccf1631763b97b2ba1865052b14d184a914d45c2bca08bf9322ec5f83087730d3f47cd5)
(br 134
(br 102
(k 8 21 0x2b62ae12b5fc35ad24a517106186294b095f2b60ab45c18550468a2e498c325d1f11e08324c4788ba7e12e1454fd41069584b485589713a4089e8da13a254c105f48c5e45dc3293d182b48888f213ab094a06d14517c9aa822b69b82fabe1772743fad230c7547cb704448f2ae9b830d6909326e494388b08ad2541b44b8489024796e8f89b2ec0c12e49b9250de1ec932462944d8af0af4fc0af2953f1268896125e0a54dd2917713658492a3e06d2946897630cbf088aee0c3142444af97728a958bb08b08314449a7a9b8ad9362221869597e1454fd430a1137444aba82142504529554a4b08af84985c916bb812a259165b8958b612623c4bab62ae11630c49a222949b13f14557ca0b0e09727e4da464dc4dc24ca103aa22a084d94a12e9184a96e584bb47c5fcad9434bccf)
(br 96
(k 9 20 0x2949f9412be0a51869b89fa2e02fc9f8ee20c550f61fc8727424636c5b8a7274452beaa84e88d654ba82345f0fe33c5292a0b64acaf96114a3482d22952b284a189188c97e29421c528529a11628c88507717e9199e2d62fc5545299e9481fc5f87d1542ec930d2294b74dc17e57d3725226c5a4a595f17e1268c88516295814a8cb025754345c14a5d4935856509f89f92b19e2b49506790e428555232fc2dca54dc5dc31c67822ccf62d3714e26c14ac58bb25626cbf5a42fcc585fc5c97e0fe26d6f17f57d2b14329d1755c2fe1a150ca512ac09452d215531ec08bf252574b4aca135284b489b56d2f08c96929414a8c8b2ad210a584a732a2d2ba94145c22c451650a745c29c8536a654ba8aa14e3b82c45294e4a88b8114a75a53505dcb18bb22d233664d457d8f2a6a284fca511961c4d55724613614d22ca529c56c5da6e09aad24b84b9763129b8afabab889a893504cf014a458852821bc6197625ca711a13d2ec4b89b284308fe13608114d2a4a5124bf03594a2ec2d24a8b90d22345a462cbb29412e4e97b57c4b0bb28a1a49a88c94a23411a3e8d125c5c8be2562ecc32dd1f)
(k 9 19 0x3ba224ac479a90ad2dc2dd55020458a7e5b87b09333c951572ca0c20da4fc3d8cf254b114e5089f8aa96e2844504b8a68fa4a89b19e458348aa12e02f98e2fd3f12e33cb113642857d3f26e4bd2511f14219e428429622aaa084a42ea561914ad4106126c488a09622aa1e4ad2ca4a8a0a225c857867a222324585f90252847c65222204528a7344294bc9810b75842ee8c91636e0bb284589572b69f8a6a2e47d412ca16d57c8c941444156af8cf4944ac31caf031d2b4dccf14a4bc2561ac4598b2dd1f122282023c9533ca11022952b2e42825c93626e618928cf05b2dc6192b2fc62c21c4d99e2bc978bf2ec2fc618af1364bc13a4d97b16e16e5da3e5385b8c70b729c4fc4fd1f26e67ab6b49522d20d14dc589610c72144dcb759467833c31c4895a27e68a6e2944dc26e9f8cf11e504ad2dc4fd5f0dd831a323446da6ead8af1360bb4fc27eb59412d2574b094b2a636c9d09b97636c5795a27e6395f19e5fa222869785888885b9655a45951912326e22c4b962494bb0ad2fc5c88c9a22321e825cb7111137294cf01447550495141119294b12a42c43b8bf01e44d9725294e0ea17e9b89b85db5236ca71a961c2ec8b2b4850bf0b929c5b8538be0bb17d9f0cf58c1ec2b53f0ee162445872bc2945c8b10a52bc1e42a56932212a155412325b8538b71222325685b9723a8d15dc2e458825cb719e568d11692fc9f8db4dc9d47d45)))
(k 9 22 0x9194504ea3e2a4275232fc48cb70b7254604ab8c0a5663855cbf12623ca285c85f17e8fa6e13f31c47c2dc3da6e5f98213f50c959370c147d1707b0bf304a298a09d2d25d4bd99130e958abafe5046282dccd2d25fc2deafa562566394109d36cbf24613a12b0bf24c9f89f976669a217e2ed531655a419d5acada7e0ee344b70c497e24a4b8c316224c368528ba9595229c59413a9fa8a4acc713f09d2fc48ca92ea6da6e05ca6e30d7130a08f0d2a5614d4acbfad29b8a713626e5caca5842d29f8a769c3357b2a42fe5052b2b6ae8929435142fe50c9e93a23ca288b18a2569b98e1529a99e17219a678575652f6314505351a74fc3149a892aca2fe56d3f0af26ad38a75a456d372462c616356c55a7e16ebd89b19b5dc26d23514a90b7049afe4945dc17ca096ec898705b97624d37246668c509b14a4dc9d0a529cd114518a2dc2dcaf36d1f4442dc54d45047a6e494bf9872ee4c454c688a7282ae88fa8a0b769d3502951f19eb2aae106bd8a994531c919528c92f)))))))
(br 152
(br 106
(br 138
(k 8 20 0x2c4a497314524c256b58b9a3e52c4bc9997324c15ea5a6a15d5ed5312f22c54d491495952105256b48499a7e051454d7d47c6699d11f6048115323e39851c816440e64099124c51d490ee908891b49685ec2b547153335492ba2668f8999262929685794925a9f8b984994e97816da51734845cc874d4a91531861332356516b4a44987d25e19225652cc88a72bcbd8895cc2bd8125a63822cb928e6d826c4b8cd156bd88914e1fc26d6927e13a162428c70a72bd650bf19157d490af2420ab2957b0775a4224cd1160af69d4916514e5ec4488b31d731632ba2d69f88b08faa24fd7b32a4f49594918e112999654b517)
(k 9 23 0xa8848a1e514b494b1524b406295e22c4d8bf8fe9692f09b2fc30d6945c4b4a288b31c87a3226666899a7e05495d19a3b891126a893329a29a2ecc985b03297226c998a708d2446d8c724c51ccd5941362a4a7061ad6574cf0c6186aa85c99a1174f45f14719e4e8274cf2ec45c67afe2d626c668cf1763f8679330cf2ec2ec7f0812fc52d8715f5749314d16b48d0f05ca7a9f8a6a92ab84984e9920afb16a696917e33c99837aaa524a284ea32abb020a529c24d6b2ba30c186a395d1574d424d6525e5dae62562d61864ac18666995184498a70da4a89a95214d464469692ea6444a8b9aaa5949d09d45d470aaa9a12a19aa6aca5753309982ed812a6b586057b5349a902256b2853a2e9e85394d26654c9795d27a4d4176a3ae62e68b965544af143256033da36846104e86b21e2ac5494e19ea88bb27e4ac58ca8986b5a8e1952540ee30c9f92b51d6b2a222caeaca0c91692c6a388b27e2c2b5af61a32fe4a9615942545d4cc69cd08548c334e31d512caaf85f466ad69e85488b0bf26c6489998e09a33c5d99a91833429caf0a72acc918631c1365397e8ba5a1930538762cab9ac6d186b19e4fca9857d4d17b2925452f0d654c4f49689515f2ecb3936ae84db0e07f26c294a72e68b82a49d1724fc45c334955cc2ca4a98655830ea69492a2ae93d25a95896a661722ecdb47d21))
(br 135
(br 138
(k 9 23 0x484a48a38c71652fa5c52103b8a545c4f8c716b1454bc35a2eac492f2ca66daf0be8b8b993e0f25493604b5cc8b16525eaf8548b9a5e5d863851cc94855b59ca715b5fc08f172a39612a44a9292ba2ce4fa7e0cb88b8894444a89eb022ecb28c759c51463afe5393f4cc45c4e88b88d2e418e349921b2978af04aa2e093204b58a728e88857a5e07b25e8b89f952ac8a491133c0fe204498cf17629d1128a4bc9f26c222584be8bb2ac2bc9d04e9365c854a8a13a648c72c4222234648324b928a5248b152484444c729c668d619e09f2aca70a951463aca0b94444f8b114713e2ec0f28b8b92922ec6789f0ab2a49fa222bea2936053b125742251112ac58c732413f0b945d1114e61c9b28e24264afa058a2e4d854a8a32463aca3b821c21c8b93a2cea2a22242a382b4b1191444be88d2e497845c9d292b28888af16b0af444b125e594c720d4312d2ca266948a38294578935849489493e2e51726c2524d84d93e152a2a920b90a521449a2e358438222b2a7e514999611655745952f2a494ab622216228e4c85287727d3f14e5d815d274af56cc709f484bf0889332a4459772ba5844a97d2e214a4445c8ada662ca51d87102172458a292a5753f15b27c5755f12548426c4099212d5249995d2c227c5f53f5651f)
(br 98
(k 9 28 0xc7152305410b129416b27a4ca7e504a3851d5b09f90aa284893d14933429d5d47cd12662662acc726e948948a3a8aaa95f0538ab8d14f431d811b2545292864dd2f15b27a9185151953431d2d059c48d2929c96a7a2fcb58a6a6e13666a2e0b3ad62949985393e0ab59c5d8a90bf1440be15a2886d59c9b0cd5c413e13e194a0ace5245499a2249689d0d232458aca0beca84e94a68a8a5ec26e689471570ab9362c45293756c2c5331166ed4517d61c26c9682449f17d0cf4b4a92641a22b817c9b12d2ec9f11a6683452d19a9986894322d6b05fac217e1764f817c8f17e2b64f93615f56c5f95ea28b95053f054a8a5ac14aa292326e68aaa1710be17d17e2885591a668be9774b44b4a714a688914f4a6817e27d4d0d6668850b92a4459550cd17e4a45ca7a8b8214b91691acc70a71366ca2214127cad8870588a527d3709ba525945cca52225394702b85049b28e438774fc4fc2c5471728f82648f4dc5395d2a457436419a4d9562e5432a228e9480be539731123ba6e8b827c9b32e17254894a2e1723162e45388719e4d9452e6a1a9226e5cc1332a24a47726ecb9162bcad89b9122acc711106b051c5b15eada225ec504888b126c9484c8a52ed3f13f57427d170bb1dc56cc72fc272468538a52861b24885297e23e4f85290e4e8978b11b4244a29374b45045d81458b28e55888a525140da8894a668c734525)
(k 9 28 0x266ada8a4dca914e2ba638d12aa888444c72144a85ad3745ca486495528a265210830af16220c2dcb913e328364b929c2088f89b9b22a42dc8322411124651ca92664a45396e2e48f1470a913e4388f0d929c1e4c922e4d88884dd3f0b15141f5492a48b8b92525f8ae851511252252a486909b47c4a57b2fc5744696e2ac29cc93452504a45b93e2bc5c94719211f0992fd29192a293d4fc1570ee2ecbf11e4dd292921235040fea49612ca2352917d574ac93d47cd129a02752512524cbf27a2ad2945c2ec9e89b2ba15627c5789b1721764394708733c23e6884d04c84d16e5045795f56c999472ec345290daa284e92920428eada7a9f847cd118c13a688428289a25d8ee09f9474a4d15ec27a4949b89d1a24face06b0f6a28b90c20408a51322dc4fa7e2ac2bc678f6a293a24ca904c8a95944a4d11291762a4498b949427c294a91342ac615245741365fa7a8b8929371522eca28815351111103445d07b26419e4e9528888d0cf13e40842ab22553f04ea6e8b94d2923252d09913729a9285952529a12aae9924f468917484cd)))
(br 136
(br 138
(k 9 21 0xa399e17e186a198e2be6da665cc36d5b13e064450d7d33cadad60be56cc34fc27cb28c32dc0c55a4c70cca7e96a66045ac215e63a662faaeabe0b94cc4cd4719e5fa5626a3146692513f30c2dc5a4a98a395328a574c358cd287127e2742746688d3162e4a995f494a90a98d2acab489d4cc5ecc097529261cb98c3034644a66a99675a4a3a5602bd5d57cada8a5249f8538af172999b68f85755f09b2660b0a6655826c669563f8c757c4f97b1614fc4fc8330ea192d2aa0cd1fc6397b1b213ecf969092b3e53ae626631cbd93f09b27c3fafe10215a5b89705b93a30c668c51dc3147f0af31c30c1fc835fc186334573565ec20c7f27c1169987f18664c1fcb71ac0fe19a2e4af2529988713e4da5612b54c0a35ed734a45ec7307b2e42945c93a0c527e5282f9622e49b0891622feb08a70999362345393a2e45195214e4f8bd8c531c4ccdb2fc05b5335a4ab3762d29589f15f5ec9eaa6256b08a393d2e417cb498d33e64cb1b361535a549169172c882ad69266c397d27e1562746684e854a4a5f85595330c25cb916329d7347d17)
(k 8 19 0x5593718a26e2dc9d14e51c678b92a46d8c7494a68344bf04aca98ca574344a55351f27e15629457d3d26e09d26e5054d12362d6509b5d4b48a6aba4a51713705faca3144e92334e0fec592934457a4a14d2925499e668628bf0c316531d3719e36cae8cb94716e15622c116428be2dd3308b266678548c54dc2644f84593733c5b99a2c2aaa7e1622745382ac588ca0488cd2b57f17e4e842a6e29d6513d5544ac618ab16d31c5385389f1564d848a6e26e668af3151709f9172fc18a5f99a2dc678c74940ad5857f2ae2ac639432b691a5a4d40c53445584386293d25a26e669a21a2a997e1625785c9160931522eccd13a4f49696e17e679470594cd2fc2fca51a90b717e568b12ba29413a52a4a30e0cf14a4d8bf274c684d0bf1371ecc50d62dccd2a419a6792d0c54dc8b4fc2f69f85f86b15e22ca68ab296156a398a63862862a3e6da66a284f85385b95b4dca528e09f244c70a52b4d9))
(k 8 24 0x9f05f45127a274a73220fa6196904f89aa32136558a6986948d215625230c9e94e46a3e628b116e11f28a53497ae652caa92308b96e15b4dc5cd530a9ae63449a87925c918368345533065f537112b4a3e0bb29d2f0479122dc9f09f13a4d84d51f4fd250b394e9e84f82ac4e89aa8a4a4a70a745d1f11e8c8538234a747c1a44fa325694a2fe4bcc73645349293d4cc57c14329c5f8832bc6182bea1972554a48ab2564d9612a68b845caf4cc52854c8bad22662d2a3ab21862e68b8a3b0e9a85c8b115eaf8bd83c8ab13a4d8a38ad2bcc90a70ad1925c8a295eb28295534651f11f33c51c468999624d418eb995545c5649d14a9f8cfa520c529c4f9470870a72ec4dae6554a592b28618663a5e8a8192639594545f8574950a72ae4dc26c9295728ea698a454ac8c9266054a8232545156494629532bc688c347c9091922e968cd))))
(br 162
(br 102
(br 135
(k 9 21 0x33623e2aead9674a41414455b16e4dd2512545444459c55a4a48d6b0445492fc9182b68897e50cbc93d4948f8b996e2d69b85b8c1454bb04455b15b33c99a4a594ab8770c519e5745a9bb24a224258275111ac6aa3e08f99e13e928ab0f688937524978a4856ca1a662929289f89faee4d851c9b5ad1118f27e9192f1aa8a939062a4a9695208a8f6888a69920950953556b22a4f48f92f0ad4449493212a115444979292648f8a615a4a57904e9aa4a48894d0ca3255d08f95a1bcc288fa4a2fd41060a3e3548a8fa0995746a91529a2d694847c9912954ca49372864bcca9712d6bc8ad8c28ad0751f433cbf0992be4485692a8f9555048108f92a11f2a48f09b2bc318bf2d42b62ed410ad0da48c3da2232a9e8504b09325c49e96529a6784c9254541765a89b2941a48f8444bf24609533d1f2645f5414a49f48402693316b09a678b692327e2247505d93a578951f447c2bcb71bd4109b8a981cc751765b899a468f885504b5899921575892041f5711154941bd650af08923c2663e817c608891dc5b85c976136ad86d09b255412468f899a6e23e9299208f12a6496a8680504ab66d3f47cb98559412426087b2465ac9f07b06726ca503391e14a25a1ec5d88127d371574a4358528439571231022b93e4dab61361124f89b97613e4393207309f9762248f0960d65587747c4196e1113141dd1f50c24a1ec28c4fa524c84c91f28213a968a32042043d8ad8c52522748f85255b2869193e88818a35a220fe4d87b11213a4291f294224b72fcd1)
(br 134
(k 9 24 0x123176093444b392b25a30c5dc5f888a4630ca996e25612b2fd3f5049aa662bc13d5dd4325659cab9374bc256a082fd3348cb895924a4e45052109ba5a2ca56497a5625e9089ba4664856d23272544b392b26e9a8bb9670919769b9572428899e0b54bc1214bd2b2664d4af45412362497a663224dd213722a2ac85b89524625c4282dc679235fcb0a66564c6812a5b92312e1855fc4b92f4ccaca8263432b2a1950c16cd412c23444a8115335e4da98d6240211869992a19489099b5a174c688910a5653f0451269c8114b74849e91520402b5851822296ea09492c263c2c2525332a29185ba7202be5bb0a1343688aa0a4225697959033aca2d5151a405154d511223449085a44cccf24625c12a5b8832742dcbf02f93a4f849a42a08ac87730c2dcd1204750b50d10ab20467cc5830c45204b708157c918a0b0e1861a24092e1411d46913f12e48c30d8715e52a6618b1d52d1511a29b9574d425cb385a8815040daa0aae22a3884a86d25a5249a9330578772ec5fd2b05f15ead91203492a2ee458ad986a081d57754c9713509d254c112545450499a465b81065b8af15b4844582dd2b59c9ba824549c8aeb0e2b612c4d963026d411163b96525ebb85b8b92562bcad8529362ec9726e99854d21494cf32409b5ccc88ca15e494c916a0be09b1d49719ea08ad8a50af4fd530558c325c27e3b9650771412ed772b613625c5733c2a62cea095a594615771415849e8529a211633d5f2dc1dc25caf61c56c3458b2be27e33d414dc0ad2dc5f2c63445dc8f1369184d8772fd334451f)
(k 9 24 0x13a0ee2e45ac5c8d25d82744a8a94b4c395d12d1dc5e44b4cf09b19e2889d2bc191204b2af22fa4aa3e4c84b49b13a15a948ab1162fc5e51f1723781e8aea3e3e84a48f9652b64a93d0692be4dccf0bb0bb204558ea19e25a1c4955542ec568a522c2b64d98d12a549861525aa4217e1164fc9495705f14a0d11fcbe9411262ecb709f2f62be5d92e0c356c5d98b4dc5044198704f976369494fc30c2b54133d1f15d1865ac4dcd10cf26d430a093e2824094305da469b92927a0bb4fd6b09f93e5a83f8a930c3b88f9372961ec1ac7f13723e5d9a25f8275411862d433c5289d1764f95e0cf0d117e0da4d8498b60ea67ab62ac2d4bb47c3b830aa08a547c6190216a47d3d51d214444444452117d04ba3e54854a22222578b717327c6098625447c8b02ce9a93d27e19ca3a228f96a8a82a69f8ad8ae93e2be2958915b30c505830c32e6a6854a8e28e59d534851f25a9293908f8ad85a8972ec47c9329659ca188328e688b3829426c23274408770f69f8b718618626d1f1260f65d97e1232ec5c88313a4584fd1f2bc5dcb387b296504af92d24a27e9b94733c15e2a619ea0ace1a2c3a3e51d354449592f030d1128e54c9781dd434fca5847d3f48c958afae2554a93023051525225533)))
(br 97
(br 106
(k 8 18 0x2a64bc9988c8c8a921724dc549b24082e42049f9528a93312a4d45aa3e0da948998e226aa081169aa32544a0a5a15207307923cad13622c1ccb925a29c5249b84d0ee2e45382685d26a1c4951165499e1511b497040a3e46447ca719e8a82a52b2bc15e4a44b92a0ee25c3e89a1749e80d23992a11c3b85d2a23685686d102248a4a2a0ee4b48b0af13f47ca90af115204ab81b4954b4b2a6a5d84c89e95309512c5c94a2a4d9043976364b548415d5cc67831ca711f15e4bca38811325d83a9529685d8c399e9b83b95f27a4dc794845a8d92665a491)
(k 9 23 0x16a16e4cd114dc3149497e33c53454c29cc50d12420a52a569444a3a4a21444490a7a5040af484484b7444b525224a9c92b09fa224cc94861d2125259caf9375349ca6a29a4f4ae8cf2564e45b5354651f0c507d0ba2c4909352949502a5351a28f93d18e56817e1626386898a33d3f2ae88a5a09a92161c2a24849ea22a38a3afa09295222d1112a5b89293969c5351947c2dd2b18e57c2228fa7e8a816f254539762142824fcc91525e4b198f15a2142c4a0850553255595dc5046496a8f8c726a0409762a45aa3e1d4a8a6e4442aa5885394d17614e2fc7709727e429494dc4fd670b597129a2e51133c2d421c678b517e4449ba7ea085faa64d45055f05e5690a51945a48116961c63d375340b754c9b94a29ab4aca1bb5a4112b48971654dca90a91f5110951612dc568af32412a64a5a1190a50ee2fd6912e14e688b94444b4b896225485022d372146886f0ea2e4112214ad2a4408c904b92a12e408cf15260a822be1522dc3a8bf097244204cf182b38d283e8bf1695bd671525345b94e9a8224b10ea2fc2dca51924d4c385face192478af2d51f4cc2d459d350d12d2c78a0ae24dcb585a8ada6ea689eabe494a9a7214d14d14d5ccc90a546425d2d26e06d3254114161c0da529414442bca9856cb715e8896a8fa4202e6266c394a4b8ad14e2dd4d1693245a9a712b060aca99a321252eea998757c272bb93f5641dc324c10ea9aa3e8aa1a060a6a0af17658ab225a59c2ed3722a484ad0aca5a485410ad0bb47cc90c922a4d4b543411f4549526452415e8a855a3e524286578998c128627c4ccab47ca493929c2bc8fa422e65a56726e868b529429c8a98a4a52f))
(br 92
(br 106
(k 7 15 0x3e86c83b8d90cf24c8b1e4c88a708107722c6cca88a726a5483eaca3654111f2824c823ca908b36422ca70da36cb548436c06d574a69351e4499166442044596529236ca70db26414e4994723e4d4958db1525a8269491b62a29aad28a8a0822d2927a3c8b510a36454a4623e4d533)
(br 134
(k 9 26 0xb28c90a52b53316256460c2ce4e97714a2145493717e14a26edd8f29985f96a889730a708509d24264867921444ad0a6a66305a90b711125c67a6e5cc36c26ccf2fc2fcb150426614e2d57744458831299abe2d4c908b5ccac9694f40c130eb494d29c61ccf16e136b38bf4d408899e2c4529364e8b70fa2545045b8b10fa2acae95b2b49e85fae62d49ba7e8f8c7022c22c9b214a58a929c3b97f10e0568d68f89b25c3792116e16e9f84592123e34e4d99e1114f55b02c4a0a6e9995117716a29cbb2f633c4cd8b16347c6389b2965f8504cf55c4fd4348c0fa13608b2ce505695ec2952109195a5594e15a5784cca526a2c4bf0bf5cc5a53d47ca5a5e16929c909731692fc2fcb70a6a66504b999e30e918c70b109b3252f14125e9ba4a14a0cf04112264a6656454ca515d5cc918b547c282678bf2965885798e12324d370a699248d570cf4d42828fa5e95813a648c147cad8bf2a6055d4114e648b514a8fa9a4f4a185342bc5a4a726cbb85297e4f51f1355253318e49447d374e404398e594539260b51566495e4d52f1694cc9185fa921025444cc4cc7926a1351823c93d29c9285ba425283496a16a0368a25389716e52ab22b25882746d0de24a3a87915e2465b871102116568af8408b1604c887129c1b4a50a7484484b53251f4542b42b4678ea26e49426d1f12a29c21429d2322a568510bb244b10bca3eb48b50832ae09b2a656c5b8bb5345693d2461ec58a3e162a494a0ea0ea488ab8ac9224e8310a21c41d481033cbb2b65ac9d27a2b4528a72c41596051f0e26c49ca2a27a0af5349e95f09b5051f2d6136ada4228204893a4d84095a4f51f14a525693250f)
(k 8 18 0x16a4840b7484918c749467851c9b96a36c52a668881168f94a1dc09d54ca492f294a909325e6394116287894848d3716114e8f88f95e88815d1f0b128226d252528798a2660a197e31ca4925242af95529629d1114d0db5cc5ccc916a147102304a893354d350c9594564a51772be4c8538188bda6a5949eabe3024c97d17329248452a4a1525a8af8b98a916536c9e94e19ebb85492e26658cb722d1114d1534cc9aad28f8d397728e31d2308b07b2a4428a709eaa65dc22c2bc1eccf2a45ba7e888bb93213922ccd977324484b98af2b24a92916216b44424aad95e638ac85dc5b51f2425492505b9529f93d08b31d1106395a94856962a4a1e2662a6a384ca7e9585f8a723e4d4958c74bd15)))
(br 82
(br 106
(k 7 14 0x1162a43c8a9854aa258451232254879230a715e16a478ad14b25409e4093d0a722c5489504b88b57426c9908b29c2644f4a72bd7f0af12a6789eb2a1365a9760af17626c3494e1151765793248cbf4841445a845a4661c9984a8d9266aa845a1e46529)
(br 134
(br 135
(k 8 20 0x176494998a8a3e0b7a3e454ad9872e623e57a4a5dcab8cd9b32c614eb385793d50d2f0bb23e9f8bba322a69cab223e26c55c1a4a488c92a3455329cc904290e4bcbb95723e15b214578ada3e5388f9572dc47d3d2425656513d4dc69cac89f10e2dc26d7715955c28626da710e5dcabae22b22d6ab97e2ee47c29cadb0eb2a4605495659c24c6d1068f84ccbb23e579652ae0b713e55cb3a3e48c28c67a6ead8ab89995e23c4d8136c38af2a65387352559d1f16ecd8919575ad4d)
(k 9 22 0x2e625c5d8bba6e56c25c27d6717315f61d1126e928b28c924aa98ae8c91a29585a8a6aba2a49e8a728614e649374651f05352547d3f0cf09f16e2ec444bf4dd2304b8afaca12e6acc38cf3245a8a696519e3393747c47d794bc2e217eb295b16e9189182145484097e17e919620b729c5f8d29ba224d42c4ad8534972a22144dca68bfaee58a461162a5490a891910ab295d11416e2febba46b8822cbb5a4584b284da9aaf89184f2ba2ec5899209e11925cb10af0972c4851562325d86889159426c5f9528885f8bb16e1264b81a4a715e25cb3ade2d454a6a8f823e5f92e21c2ed372463d82a2136215690af2ec448289a25398b15267c222c58afab6b38a68c92d25c57709b0a956c2b662d1159c29c278975dd1947c5fd2b30ea9832212ec3af62ee5d8678ea82a9164d4a708b71c26da71a92bca985d97b32a5dd675a51f16728619248d7715e5554910e52c325254bd3305a4b182d29ab6a574588af29c2eeb89951624b95747caa9734bc0ea2e64e851ab68f8b795f4cd4d29654ca1828c64a424d467a5656417762cada3e5cca49594dd3912b26611e05895e4d5730b1126b384090a5f84599e14b4cd6502b4bb2bc6794e9794915f0aa33c4593315320457d5d0aface15f4cc5aaee4f4594b884599256553060ace9a8b38a69025456929c33c33d2f16112f13e5a49b29cbfb0e25e2ce5a48ca66159324b49911534655d0af12f09b57ccf61c2fd2504f9162a6929350deb992e14961caf93d045864b4e2b65898729d3324a27a5aa468f84ac2eeae99f2f64fc99aa618257c4fa6a49415a409515a51f08f8d2595232dd15))
(k 9 26 0x5391f43c4dd1904f91943d3d25e03050f47c97911344578cf13e1a2338870874fd290a914d13a2451125e255331194e40194b12fc3442f8f6999212a62424f8af4441a25891111154c3d8bf15e2225482c43496e9f89513d27c27eb3859d1111125cb8abe0e6c38b8a6e5f464a422baa3a3e26e9c89999e0479b25b9532ce4e45793317e8c82ba4cc5b90e20c5588b11e4f53f09f8bb2ce548ab13e2dcaf13624c62d1f0b3a3e3389e9871292b2aea920b105755b4fcc5b1254a8e11154c22cb529c47c5f83384d08f156538888da9e96d0548a74444293a0aa57549036a2247cb73445c49089e95b4fc49a6e87824d0f15e043a928797625c9b8628bb47c909471695eca5a5e9285a84f4b118a4082fc8f88f8bf48c47d532a447c8b27a2baa484fd1f27c53a2204d97e16a9e93930e0478ce5a8ab17625c608af5cc5ccc92fa5948ca3e9082ac8703d8bb4949191f13623e19e4d8ac89b51c2b623c8723e59c918ae92551cbf2a53f09c9472a44c902286458579492542b6ae8ce29c4fcb3817e8882ad112dc4db0e336525672fa2a65244987b325430bf51c525650a38bb19e9289513e2dc5a8a72bc322534274c9494bb96504d8a722c1ed4715d27cb514714e4e58747d2143c05f95e43a1e29c4855527a18a8fa5e8a827d1f4ac2a42e627c9f9694440b519c23c408c929c2fcb7444575474542b57d2464a429c68a321a262a3e2429b84f99e4bd35)))
(br 106
(k 8 20 0x2a29a93f27a1bc25e4c98e4ac13615126c9909d1324a84c8a620ccf0794546c860450d4b22a6794e1a7204a896512f2749e8568aaa5e1344e95127a2a29690f264a6829c4b19e1dd4107f11e1dc2e87b14cbb09587314752c9d0994541e49e976244bf48406d2ec1dc9d1221323ca420a7454c71f413a2c487858a9a4d4a08a725a6396a1022a431cb14cc5042ec33d4105689a1412ec4b8d925423c711062f62f65d98f2a653a8e14e5054b0678954d54309e93a13a5d9152fd210a731c5a8205351412a2a9a668c895833c9911e20c5fa424f43b9492da4d45a8a08ada1e24c1ed4315b3229598e0cf43d330bb29d29)
(br 135
(k 8 20 0x452a62ac5887b24a99a2204f92517e4e88f8bf5351127a4bc2c44f85f5113151508f2644944ca524b46485251104fa2a8f92f25256a7e0aca2a524b12524a826c4c9921f4948504504a3ab65552d29250c62d8705ba7e51d6b2ba0815753d2b42552548413212a33862aae29c9b0f65a85f8b705b9760852ec3d8fa588ab04847926c4487b0176928ee2dc56a3e0bb0d28a94e23c22a538da4e9920fa2b6a08bf15a548574ab93632421cab16e5aa1a0b13144c8c921a2ac4a8ad2662d4c587709629c08922a5f92d2225a90d1922a4568771ecc7)
(k 9 27 0x12b036c36c54a7e4d4a992b242a089a8a71b23245895929a4a44eaf2969392664949ea3e19e24a2be4954d1774cc4c8364649324cc40a6a2d4a9a3e4a51518a4640db0c54d55f2324fca0a3e4b41672a51518a2dc2249f94926a0d395261d15192569412328f9474cc1b64851f2d4aba2219e17b06496516a60d7b1522555b504b7856d2154cb19431114f45cd250632e65893504089516a24a64987484ac9351625a53f47c2ce535412c62d48aa7205dc5dc3f93a3e88515b29d1f16a2fca5a8216292a5a2d24b4a08b7064a829588884d4b70a499e19e5384096e888a69b65684b9252c42825b85387d2049505dc1dc24a8261c9d162244b2856a324549aace4945b992081504b286d8c95dc325354b51f053a3e2546d96a998ad82c42c429cad444cf15614e5a88a96e22222a589b61029a8a689282a92e15c2661e49b29c5b93a2c44884ea5a2a62b49aa2a2ce5a9928fabe0968bb5042285baba01cc452052125636cac8a08c94449a95a214504951412c51f11f2d414e36c4f8b52753955d0d11508522a9f91922257c2fc9a8a0a1a0a38db1ecbf156889194cc296b394e55cc70274454174552965392b13f1f43285d92b1b49285688f14e638a592b23e4f4b5167594c909712a29c378a908aa9a0926496a19e32481115494930a58b396a29cb10a74e4549690a72045696125a244a0ab215a324958b54d50d1324a52f)))))))
(br 102
(br 182
(br 135
(k 9 22 0x1412a43125ccbb15624a4d8a6a3e948811532524a8cc892a529c85a9412d6564548c91aa96a7e16b2642942951f040a92a68d52a492a2a16e48c8fa222861395351f11f12626488a4a09d26c50c54d4147c950928ee5d82dd5b18933d370a0a3e9488f85594911e25225267a6e49455d432552d11525229a4b51f26e286aa8a520428452a7a2ca2548a8a0a7a29448c9e8a6a865a82049516a4444b4992ba2948aa3e0b754d250cf14a16a2ed291255053727d21014a9b93f484448b198a56421d332724bc2052d4f4aa82ad3715b3042fc7b1360f613e60ae648c1675dc9193f2fc55c5082fca1294a0862a5a14a314a995726e88ab60a54dcab16e9e8609a1112aaa522224dd431690a116525a6284f93a14a9b87b2fc314a91112ac224b51650a126496855923444bb16e929a2091a66a492d09516e8f89b8bf1551370cf2fc15e5f8c29986f2ae2aa689020d11d5730d1102504b285d1441125cc688bf4dc690b092a4945aa3e948aa8554cf60496a8615e22a0aa9295d12a6a4cb88959cb995b0fe0ee439570558ee5b84d89296e4785796a1731ac8f8285a908f0eeb99762ad3732422aac88913949413690aca5740a65085f8891225a8814a413659457a522d464a661426894a1614b44cd293550d03144f82fa924d90d13a5ac2e694949149434931114dc48413624d494a44e85cd294949b84e9151368694a5f85f85fb165b8ab06289787f4544f93628e3b8aca1a4dc504888bf26e5353350d17)
(br 156
(k 7 16 0x8a85053304d481454a09510bda2a9497e8b8a1a7e2669b864ab617e5b8266ad9674bca49572860aba6656d292b2324b9a6e6782e64aa8224a65c8a96132458c608a09794b4b3a6a25a58c455812a28b8af864b2a9086185296a45c92856d95505291410b726a30ca49571354bc529020c1254585353249b852a2e99a3e3550d)
(br 134
(br 138
(k 7 18 0x930ea5f8c09024b426d35192292b8a2e2dc6788311e17e246948a585097126d1709b3253304a4618935ccb2894a5a5f8494bf0a10bf25c9b33c1362fd9b2bc5cc4844192ea589491e9784d93556c0a15a460a5a34252535163584929211690970a2b09910c35f45a8c9242494a50c925a18f16a508b72f29aab227e48ca4aa28f82a4a8a5a5244b4811335c4d5)
(k 9 20 0x1572464dd5b16e0ee2bc608bf16e48c2244fd3745c6548b93724d291370bb1861025796109b2fd2907530a4945a9355045cc3b8751412f24948917e5b82ac5d96e050a4a3b95e26ab084a98218625c3047714226c8b3242d426d173551f0429352f23551f14130c30c2fc618fe2f62d9574bc26d23141222928a0ad6678578930af1268b87716e08f12644a6e18206894a0d69182fad216d171824bc2049b24c6a97e06b4dc2dd5b30e5443b8b2a8248d3f09690a14a26ca993f2bc545230854dc1424085a8ea294bf24a1dc5b9112ec26c648a0a2e08f22e49597106345370af1234a49293f2fc324a5026c931928b8a516e8893a093102302b38a526a9787716e61caf9570a0a522f6bfa7e0c59121dd2912d2fcada6e2b628423d37011a7e2dcab9372fc96a462a225e94a4a14a8899e2820c31411dccf4d412e5d98518212e26caf324cb84789704b99e4d8b094a48d11059d5b33c3b84d58b22c558ae14a0ea3362b9365f93711126a17e528c91168b823c9a9921532b6a0845ac2294929120452ec772a22c2888bf1565b848d613551f4cc48c2ec17688852a7e48c4dd414ccbf16557c2fc48d3755c504af15730aad8678bf07514a5d8ab2962e66484a45297e2bc9b2f2152b2815e4b93655d5b0cf4dd2f0112b596529656c2d4d14dc52868a222bd332dc2521865094a1651735049508a5b8948ba142be9250bb14228cb08c102985f5dc6196e2a65789494a6481dd731366a4295611924089295b09b5ccb0a2226e494bf0ada82222a193f6142a42dc971334fc324cf2220a2528528c32fc505851d42949f8448af324b547d21))
(k 8 22 0x9111f09aac247c613025c4a485252d1c445c9793323e22c814549181852d2542d22660cf2fd2517613e3b95d09b2868a92927a13e558a989ea2a408ce87f04f8fe54d7730e4dc8b47d210998619332dcb395d2e65049b854cafab65cc3f8b4ace2b6c38c5a8217658c2958b4dd2147ca5a6a1331332a650d352f25acae82ac3f9652f68f95b4f521296ab8b29912ee24aa69a22ca2920bf4f4d14ccab852533534a591548c292999251a2a382a6b2a429685fcab08a8a527427c9317b3144a47f0919352522849f0fed598b47c26d3310e27a094a86a693623e5a5152bc1dc52856a2a5b847c4f9569b8998a393328655c4cd1f5ec3596b1754dc1fc24d6b0b92524d93748409b4f521266136a484559d47c9bb165f82944dc2e47b2ba5249aa662e6295152fd4b0a59532464dc9497e2ad2d45d11))))
(br 177
(br 135
(k 9 21 0x45420449a1a21a3b84099e5f8ab5ec33ca912a3444f8f60b92fc928d12924786b11509f4944849925216a494998be266868254a91ac24a5245f182264529a20be47a3e11f5a41ad770f64fd3704f93f23c23c7b0a50f61374a4504cf4842054922a0f6284a906a90e13d21da30e6358998d522a1a24943d8af4a53f0449a25249f93e5f89b89f15e55ca492328650467a1a25a27cab03552924a9096726e4cc48c17d253442869093318f3446b04f9671aa9494722a9f83452926e86a3ead8504bf1654949085fa8e2a6629112522fe4784b48685fa4a28ccf22e092b463b92611224d3313e0a54349099d28e55c679112744b4c54dc8aad614a3449992f25a45459d2513f1674949f12d2a431434496848cd113a2bc679574440d151da332e55d3f2669e899aaa094a824f462933222a4a9a2f24cd1509794730e2544f1474fc59c9f0c522a338c5a4292ab61dc4b433c4f5414845589093e15e4e8b395b25e4cd3f1a2a18504811330b911e27d5b13362c4a57321c4b4aba860a5454671921dd0d0a937e55c6fcd11791a219ca68a60cf29aabace1530ab3445fa8e1fc4a8cf32e27d250a6a5228692b0e4cc51cc38cf10d1a29988f1dd1f09322a12f07f49515266a18a193e2924cc1265fa2a3250d45c9b)
(br 156
(k 7 19 0x4b4a093509b2bc68ab62fca59492be50c3025cc4fa524bd371414fc50c9b89997e5251724a1172ae2d595195324c2925044a2e9a8524c30d2998b09512946aa3e12933c57464a3e25ea08d54844bc0a4a669a97d61ccb97716a8f8af8ac8c3292544224a525e8f88713e1825f9712528b8d54550d)
(br 134
(k 9 22 0x17e0b5354bb19e27c5789313a0c319e2d4d52ae5049a855c9526e345294bc0ee9b84497e8b819e3b89492e04293e9a9a212aae9021f45a8558ad8af4d4678d23242d4d504b9352ac3a84b92613f2ac9f1122fc6aa2e4940ae4f88f0ce1fc3b91712e45a3e12d15148cbb2a62842ec26c9d2bc3b84091114a2924b4d52be8f89fa6e23e49807f4451f0aa93a648d5172222524c30894a42864dc692ee1aca092f0f64992e27e274498892bd17014a3d8b29368b92517b4bc9b92626e26c9793f4a41269489291f0ee9a9762aa204d511f30cbf05327e24a4fc0f64b8610ea5c84b91127e3893627e54d3712315e2044a52f2a62ce9b8be13625c47c8b2d650c9baae13624a9f82e49b12616c3d91e18c4715525a49426cc395727ea19112461769b90e22222250c61ca195f2ae1ed355a447d2d2aa13d445372820ad4dcb088f4a47713f2be47c979232ca123205411672ae9a97e67a660ad98516a494b29362525fa5e0af594a5094a6605dad69488f25e294cf4dc4fc19e9794150c358af91e6484dc7714a8885a8948bb92f4dca508b204af8b2992192192494cf10226e94aa60ce25c0ee67a4a13e328568b91d42be67b0a2664943e95e2d5111530b54a4bf47c4dc5044fd292fc97a4611614a4bcc307715e29422d6b2ec3e8b51290fe1f499a3e57c26c4bc8b54c2ed2335521045a5a3462e52f0b99494a4a58525292fc5252d45c2aa52d2948414a2a65f942484b8a4a19e25e5fa6a1254bc8f05554325a978a484097ea993513f2aa2d226cbf45c4fd5f4cc13a5092d48c11e978968af26d5b1a114919e4f5811822a69087f12f23c45c185512b6585351332922d2305353221d417c3aac2484a892525c1d4bbaca04b9869a92f2a626ac488bafa4f4cb95b1175dc9281423f8a325c6092159430ca49232664bcad9972ee4944cc25d49594470ce59c4cc2851732445cb529454cd547d15)
(k 9 21 0x29a5d8ada7a27a508998d65243a87f0da2ae102aa861a9a678a394d1dc5fd172525948fa420cf11e123624a695a19e54848d332fc3b8ad8a3a7e5443187729a1d48f9652526184ea2e908b54b40918aa634a113a19e34823c692ec29a54c3f8963ba4213a8b91615b4b44cc2bcc30b522c22c690af1b4524a91472864a47713347d211330b52a4458e227e4b4978a4a8647d170284990a122d2125245cb94540812bc2ba4c84b4af30c918ca96909748d330c925ab284fd3312f2b6b2897a52aa81ccc31dcbb0a3a5a06915e528815542bc26e948bdaca51da75ac4a450cad88b4b44e9655742464dc99ad6e099e12e0af2ec2bc9730c8b93315b5ec4b4578a526d1f48495019e5053309f4a46883f9612fa4a44fa4256c96a864d93d16e1294b44cc2ec9714a5b89e99e4d53702b690a7a52c9f94d22a4b48f48c54c25d37316584be9290246559a22e4b715e15eb085baa614d54d5f13f4dd33149185484cf0534d126e26e9f96e48c67a7a2924945dc9f95b4dc9f15317b4cd5d15316f25c5349284ba6e2e5211211375a46d1211a227c9bab60b94844855b33c4949983f91717c5c8ada6e3153f4d42a49a8b394327c22cc58535612a654a664f49f899a465cc57c4f95312e24a4e84b9721562e4b745d1547d11))))
(br 135
(k 8 21 0x2b60f6a195726e889524b49e89f25e1372aa5da52a49410a49432d247d3329a4bc9b94127a4e494ace5744a413756c889690c15242d51f3452d19e50c6a84ca2aa9803590e26c21c9f2ec518a9264274a50bb2ac2acb7047ab62b65f95d4a4d11929282ec23c56c608a52ba4fa5268868a86354a6847a2a4a88a9332d625aa48d511553413e8a8892d44ccd10295334453d11f254ae93904e9a265c9e8ada3e3548a94d4a4a0a7e10626c4951f0de34409326d5b26e30a4e4a486147c3453d15b1f49691520421c489792d6574b881b5b30ee245372c220421c8f8b3a6e68a5204aacaa08949392b65c4af92325e524a1859c7726d2511f2d4c908119e10e34426c671760a12ed37294bf1aa868b996728662c495472922529e93313a12617254c868c5a66274bf13e2662665fad64d84ccaf28e24cab05dc4997eb59474dd17)
(k 9 26 0x4dc3454d14b2d229a2d4ba8b712e9ba2e56c2b65f94d1162a4baa460a516e5a4b08c35344e95313d47ca0a561912a4ba92333c2d5651531495355d0c48c319e54c30d714dc8f84f4d12dc57949495112aa4d412e13d27456c9298a5f83b813e4b93a45c3d845c7b314bf09f8d14ccb74dd1113324a5d92f018a26ead93d2043a9952ca1162c82982907654a56152929474449192f12a54ccf2924d48f818626e22241a7e254aa9534ac4dcc91514d4cf1114f44bd2315545c19e55c9195b142244b29372542dc578cf4941d441a7e214ba89296a1222048b8c916f4dcaba6a8f856d2f02d9866791f2466aa1a9689b8b79571814dc56cd116a5ac91a1a544a194712f52c9284b53744411133cb295d4dcaaa5618610d4b46286d11229457862a922e57734264c918c145c25e33c4f8b717e96896a2e5f456c8ba3e59ca181ad3752c22d2b2469fa5208b0cf2842bcc34ac2962a630d2b0de1532fd4304097e3f895afe5bc2045c89d1261b45495e0b94ccaf97f0fe5bc9b45d110c3925444b78444b0a9a9993d12b1650d2918c952496a3e15a0b933ca94d45244945f855a3e25224c9b45c4ad5b12b20c6793e09f13d4cca592904da2e5ac6788b97e4ad230bf22e96a229f85a52b4bc4a89584bd352de57caa8a19774f4a49512964fc4fc97a5647c47c368176578da648a30fe544971692dc3245130c389230610b7294948c92d418729697942324948b72e29284b83b8648fe64c24d352de9585094a0fe1bc9f8811ac1535bca527e16ebd8508a4ade4fcc947c0da2a4a512b2045c97e8ba1a8a84b425a678a112b2bc5fa5e49430e509251022562d2ad93716955c55ccf27e3552d2868f8142322b8a2a22a3a94113a2569492a2d254ca08a52a215e94a4a16e5c8bf27a2524f53745d0d2464cd39))))
(br 97
(br 177
(br 134
(br 138
(k 8 22 0x5c942b48af4cc9682052d4fc2bc50a5e17e17e978bb5cc272cb96f52c4a415e52cd188515626c4f27e5ecc389f1422fd2f12d57c9a8af85890a4fc9c8a4a524bc17e359422924a49a894aca998259511422c42b8ab2bd1713f08b1766ad2f2be4d4cf50c17e0da3f87714ebd96b12f2eca588f5fc18c9f9490538c64fc5895e0c91b440a5226c9a89f56c4fc0d51dcbb0b92ad772b64d426c55855b1e22c9f89f2a613f26c27cbb1aa3259704aa9a2ecad8c95dc9709711654cada5e1aa2b818d7707725e2661fcc595f63d4d0bb27c9a858450cc7a9a545691395dc4d5711515945a55925e57d87099aee4b49a98b54ca704b8a314a192578b513e2e69f95624a16210a5387f13e528cdb2e1525592d12d4fc9b45d1f)
(k 9 24 0x56459429d3d5ec5593906094e13c588cf0d52823186793e1591591b49293915e5398ead9354bc0c92542a41057d56c5a97631c679774fc4bcbf2a60678a731c5889f1761ec4595f2a6978ab2d662c5fa6e2d6a8862d2926e8b84693f0cf12f56c14e2ed692b6c5a6e2b267d770c11464d433cad84890214e2ed352b428c9a91a9481364a94e07f26d1715a6486096a22e4bcd547c12e25a4d4a498e9484a52d2ec27e27e4d8a92bea198b11e56ca698f14a4d44b52f137494cf06498f2d654c9aa5a2ac0c125a6397b17626d2f19e25aa4ab657c3b9671294dca708f19e2d453a220a929caf13729a3541369793729426cb58d529a2e897a6a5f859c9b09797b29c9f8bf15ea185b055a865fc6b05097e5bc9697f62c50c4449b1ec604a494125a9493704d91245a2e2e214d1524b8588c129c9b94a272116a68c116a64845d2d35415222ea895d23252897a5ab2853853829ca959c2a4d12e215259d510a727e60ad21822fd1916a4b414a4d8529563042ac6092d2a21ec4d92e2bc9fa2e9a89b85c8a929c67a228fa6609745c45ca713f2fc9ea96040a92284cf14e25263867a9a1fc29c9b97e27ca5867abe0cf5342242eccf4a53f13f17d504648ab0fe2ee4fc5587f282a195329657c5395e26e14b266508ab29c152033604d52bc3585b1364dcbb0bb6745f45799e06a9425389b17e52d8f0af5cc25c4dc8917e0d66a8244d52ec50ca092933d2d4bc20426ea9848855152a68538bb2b63694a2d454c4b4bb3543044dca515a614b28d508b2d5290b515e4dc6acc594d2b657c9494e15f31ea68b524a4dc9788b27e3f9928f8528448368a9294cd9872fa15ab9a3e2d46395544521))
(k 9 25 0x2660da4845c89b2220a729416a5d96e3165f49ba2292816a88a4a3e8a695d4cc4945790a09f1a29291a24a9ca3e31c67894a5e13e1b25393f2862d43b89b2668b85392a1290894dc9ca3e2221b29289b2868b8cf0cf4ccc502a5330b714ea69392428f8c711126e9292f46426a4cd3714d14d4a49a92112544414e6ca323043153927e4cd1f19e31d3d09b89f14e33d350b545caa95a047a6645c4d8aa94e888c525e47d2d05dc4fa524fcbfa2e2dc99817c8898722e1734444598722e4f8ad92d5bc81099a22222c3853aee65ca388892e56cab0a72225c851ca72224784cd110c545c4a95b2bc2ec4d48b9534445c96e8f8b993333d1517e11f46447c9793745c465531170c74a49e91f4cca48295174fc0be458af01614c18c3d88f56c50d6b0951524d85f89b64c55423c5343689797d634a092a544af15222c0e6a68ee09123c2bc950408d24d9414b42bc488b52829e97609ba8e9693d09e1162ec8f25e56c638bf266358458a508b0af294a38b52ec9e8c70ea3252915f2ba62cad89ea32091192204bb16a96a3e23e4bcaa8c73641dcc79530af23e23c978b29491521dd8f14129a4bc812ec51cbe8a8a9a5949495f292bd95504892a2a45944b45d1dc9b16518e18e2e9470af14d18ca4af626d5b0914f4a74842c247ca99520a9584b88a14bc8c8a4a660c29486c8a1ab625e8f8ada7e29aa489faa62d61525d94e2b6102539494cc94a421361365c899af629ca4a2e24245d51454d5))
(br 108
(k 7 17 0x4f4a529c5b88f13656c4bd2b06d04dca55cc4a9530458bb18aae8da27a9c8b987a1f4c295b4942941021424a94e23d7309914a4f8af96e10262a2a8f829cc5444294272574a593f23cb72ae51c9788722e1ac4d96a29a2d29e9372aa504d5)
(br 156
(k 6 16 0x16f57ca589f14e17357c11464a562d2a1a3e33c6053f09598e2de8b8b997e04ba562c56f47d2f010ab7a2a8b8cf27e0cf56d2f14e2fc5845a91726e60c4dd7347d2d11502fa5659c8f87717e29cb1192578d543462933)
(k 9 25 0xb712b2a4688c715a8891726a04596a1ec4ba222ec1792b52b33c5552f1114a48f8951351532824f44597726e27c5f8cf18eb78a0abe5ec19e2d26a83545392931d6f09495a4f8b556c4dc8b156176075354948c91954f49a8b524aad853a822fd7b0a754d2f1295ac0b70d52226795a26e4aade2d433cb14ac25d4b11f12e52d1743410226e548af08113e8ba222224a57b12a2b6688b4aa64bc8f95d26a524c54b40638ad19e959174441528889594b3144ccb51769b96d12a0d118a9bab65241aa122578a9136ad8b52a652c638bf0834ac8b8244d52ea4d43f8b516245d2913733d0d4b44341a2ada6a35456d2922e8f9514fc2a44b4578da16f14328ea59732d2888a92321174452d26a33c9782dd2b10a324811165680be25a539421dc2854912f50c579aa52c27a968a48cba9a2e43a95b0fa4a52b25e9f8a8a8e0a91569793f12f57c2a45695f24a6ec5c88725e9594b28e428a68a6a568b98e0af2a42868b8bf0a6a569488ba5a07f4aca49432529f9694442bd3512d4bcc513f0458bf4444457b27e9583152927c9a92f29409951c5489f4ac4d810e0fe9688f20c9494931c5c89b4fc5f95b2d427eb7a3e25405b18e9a94215e554c396b2b654c9aa7e49456c33c9fa56968bca9617e2b60be495431814acaf0c75cc2bd650870b62049690a2d22562864ac6d17652c5795b5342298d1922b615a19ea6a560d65398e0ad9066389f19e2fc5b0d518e1aa2d90e15b1354acc72d4a14bc28496a9205d4b0a96554bf8508af4f56f4ac3b83b89b65c4fc5797b60c2e2a58588fe6acbd92b2fc0af63ca4981252a194e8b825ac7ab6524c187711645c9592517154c9e82d29eade978645351352ea5446d16aa18ada7e2a627e959468fa1a0631025093f2922323a88b0a3a5a95833c9f98e0be5251728629c2a4524812fcad91f4444aa668a8c1))))
(br 108
(k 7 19 0xb11b45a85389b8418ca9289b25614e5a94a02994a2c495a4a504888ba12310f4944b8a4829d8122e8a93f47c4acb72ca117575392224a429cb52942953518e9e8538978c74f43e98a11547c979372464a4d50b12aa5049d)
(br 135
(k 8 20 0x16a4591115e2fc24cc723e5243b88b95208b16248c3689d24a2aa54c948c11392941292acad2c56701b573136bda5e5384596e1365f8a987b15608a10e3d893294979520af45c9508b24a4f414ecf8888a162c5788b50c4785897e63a2a01c9624a4ad8534544e49f8cf07712a554b127a1360ee8f8a74541169495d644b484d845a2a29c3a84d87704a8ee588af4949e9924e8a904dc8f9624e90a13d324544ab2d40949361625d942644b48b52743d97e0dba4614e8f92f454549691372d44895a15b274648b55044f45751f0934bc535692aa214949372822444a90216a136214478539161763d82ec6d114a106d13c1b4590cf1c447c28429d2f23e8a894ae2408aa82b49e85d97e36a2a5885893a2545494a8682aea091f27e549471220a74bd4d26e4cc4bd3d13f4a4d5)
(k 9 25 0x2ba8884ccaf13328e54c5a464a4a8f84ac8b95e63856aca2661a4c38a723e36c12422cb501252b1a42051f15e0d2c0b6602c52b18e2f98957c274af14c5485393329aa188fb0e29618ec397e8b82b4a92e6ada220a72ba888a9125254a986da3e6792f06923e1773241ec14e258d22ad2f045c9d14e308a91d43224ea3e1f4428b52844bc710bf06d08731d2f12f2bc20c31c31d174ac3b92a5245249ea3e23e56856b1a2b65196214e1428ba6a0188c947c6d09592a18c2ec4782fc5886b4bc8b92e2dc47c8b94e3685f8b716c17e5396a508a9294050969604c7973294284cf1b427a2b4649350c22d248ca71b51f15b26a5185192a2a48143515115304ab82d46da2a0bf5ccc785fa2214b4acaf13d21a538c78c3a22a19332fe256b7a2e12b0b70c49365345692b2944d4ab05b2c422d3d434a3a2a1232568a899a4a6d9410db31494a3e222ab8494b54dc97aa227a192194a596500c75ed5f2cad9a565fca195b30e4a48f8d98ab48d110992babe88b8628db31cb50ada22aa89585fa962f6979550ab22e91858a3e2d50d454a0a7e0a715e50c9193309d0bb825d2b4bc294bf27e5086395e86a2e15ea382fcb514621a53925051a1a5893347cb2a2a9c812b5ac8b13225e5385a5871b45a533454ab8910914a44cd3f28248cd5))))))))
(k 1 0 0x0))))))))))))

def cells (c : ℕ → Fin 2) (i : ℕ) : Bool := decide (c (i + 1) = 0)

private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := za.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp

private lemma redAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 0) :
    Fact 238 (cells c) true 0 (Nat.shiftLeft 1 p) := single_fact (decide_eq_true h)
private lemma blueAt {c : ℕ → Fin 2} {p : ℕ} (h : c (p + 1) = 1) :
    Fact 238 (cells c) false 0 (Nat.shiftLeft 1 p) :=
  single_fact (decide_eq_false (by rw [h]; decide))

private theorem one_case {q : ℕ} (hq : q < 119) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B))
    {c : ℕ → Fin 2} (hA : Fact 238 (cells c) true 0 A) (hB : Fact 238 (cells c) false 0 B)
    (hs : ∀ z : ℕ, q + 1 < z → z ≤ 119 → c (239 - z) = c z)
    (h3 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 → ∃ i < 3, c (a + i * d) = 1)
    (h16 : ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 → ∃ i < 16, c (a + i * d) = 0) :
    False := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hn : ¬ Goal (q + 1) 238 (cells c) := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        obtain ⟨i, hi, h1⟩ := h3 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 2; omega)
        have h0 : c (a + i * d + 1) = 0 := of_decide_eq_true h
        rw [show a + i * d + 1 = a + 1 + i * d by omega, h1] at h0
        exact h01 h0
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        obtain ⟨i, hi, h1⟩ := h16 (a + 1) d (by omega) hd (by omega)
        have h := hap ⟨i, by omega⟩ (by change i ≤ 15; omega)
        have h0 : ¬ c (a + i * d + 1) = 0 := of_decide_eq_false h
        rw [show a + i * d + 1 = a + 1 + i * d by omega] at h0
        exact h0 h1
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      change decide (c (x + 1) = 0) = decide (c (237 - x + 1) = 0)
      rw [show 237 - x + 1 = 239 - (x + 1) by omega]
      by_cases hx : x + 1 ≤ 119
      · rw [hs (x + 1) (by omega) hx]
      · have h := hs (239 - (x + 1)) (by omega) (by omega)
        rw [show 239 - (239 - (x + 1)) = x + 1 by omega] at h
        rw [h]
  exact hcl _ hn hA hB

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro c p hlo hhi w0 w1 w2 w3 w4 w5 hr hb hs h3 h16
  have h1 : 106 ≤ p := hlo
  have h2 : p ≤ 106 := hhi
  have hc : p = 105 + 1 := by omega
  subst hc
  exact one_case (by decide) closed105 (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt w0)) (blueAt w1)) (blueAt w2)) (blueAt w3)) (blueAt w4)) (blueAt w5)) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H1_R1_H4_R1_H4.result
