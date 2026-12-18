import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1

-- Credit: @n1stal (PR #175617)
-- Adapted to check this branch separately.
/-!
# Physical reflection class 2 on the 349-site board 52286

Each leaf represents a partial coloring. The kernel propagates blue points
from red pairs and red points from nineteen-term progressions. A leaf closes
when a site would need both colors. Independent leaves are checked in parallel
in 512-bit lanes. The nineteen-term forcing circuit splits a row into
lengths ten and nine.

The packed verifier adapts @nijv's merged proof of Green14.W_3_14.R1.H3.R1.H2,
PR 8395. @romius identified this residue board and reported a local verification
in PR 120887. The search tree here was generated independently.
-/

namespace OMA.Green14Packed52286

private def Goal (c : Nat → Bool) :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 18)*d < 349 ∧
    ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → c (a+t.val*d) = b

private def Bit (m i : Nat) := m.testBit i = true

@[simp] private lemma bit_or {a b i} : Bit (a ||| b) i ↔ Bit a i ∨ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_and {a b i} : Bit (a &&& b) i ↔ Bit a i ∧ Bit b i := by
  simp [Bit]
@[simp] private lemma bit_down {a k i} : Bit (a >>> k) i ↔ Bit a (i+k) := by
  simp [Bit, Nat.add_comm]
private lemma bit_up {a k i} : Bit (a <<< k) i ↔ k ≤ i ∧ Bit a (i-k) := by
  simp [Bit]
private def low (n : Nat) := (1 <<< n) - 1
@[simp] private lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  simp [Bit, low, Nat.shiftLeft_eq]

private def joinBits (k a b : Nat) := (a &&& low k) ||| (b <<< k)
private lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  simp [joinBits, bit_up, hi, Nat.not_le_of_gt hi]
private lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i-k) := by
  simp [joinBits, bit_up, hi, Nat.not_lt_of_ge hi]

private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := tiles n m
    v ||| (v <<< (512 * 2^n))

private lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2^512) : tiles n m < 2^(512*2^n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512*(2^n*2) = 512*2^n+512*2^n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2^512) (hj : j < 2^n) (hx : x < 512) :
    Bit (tiles n m) (512*j+x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, bit_or, bit_up]
    by_cases h : j < 2^n
    · have hlt : 512*j+x < 512*2^n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2^n < 2^n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512*2^n ≤ 512*j+x := by omega
      have hzero : ¬ Bit (tiles n m) (512*j+x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512*j+x - 512*2^n = 512*(j-2^n)+x by omega]
      exact ih hh

private def AtBit (j m x : Nat) := Bit m (512*j+x)
private def Fact (c : Nat → Bool) (b : Bool) (j m : Nat) :=
  ∀ x, x < 349 → AtBit j m x → c x = b

private lemma fact_or {c b j a d} (fa : Fact c b j a) (fd : Fact c b j d) :
    Fact c b j (a ||| d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)

private lemma fact_and_left {c b j a d} (fa : Fact c b j a) : Fact c b j (a &&& d) :=
  fun x hx h => fa x hx (bit_and.mp h).1

private def Masked (g m : Nat) := ∀ j x, j < 2^g → 349 ≤ x → x < 512 → ¬ AtBit j m x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma masked_M (g : Nat) : Masked g (tiles g (low 349)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hhi).mp h)
  omega

private lemma masked_and_M {g m : Nat} : Masked g (m &&& tiles g (low 349)) :=
  fun j x hj hlo hhi h => masked_M g j x hj hlo hhi (bit_and.mp h).2

private lemma masked_and_left {g a b : Nat} (ha : Masked g a) : Masked g (a &&& b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1

private lemma masked_or {g a b : Nat} (ha : Masked g a) (hb : Masked g b) : Masked g (a ||| b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)

private def shR1 (M k m : Nat) : Nat := (m >>> k) &&& M
private def shL1 (M k m : Nat) : Nat := (m <<< k) &&& M
private def shR (M k m : Nat) : Nat :=
  if k ≤ 163 then shR1 M k m else shR1 M (k - 163) (shR1 M 163 m)
private def shL (M k m : Nat) : Nat :=
  if k ≤ 163 then shL1 M k m else shL1 M (k - 163) (shL1 M 163 m)

private lemma masked_shR1 {g k m : Nat} : Masked g (shR1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shL1 {g k m : Nat} : Masked g (shL1 (tiles g (low 349)) k m) := masked_and_M
private lemma masked_shR {g k m : Nat} : Masked g (shR (tiles g (low 349)) k m) := by
  unfold shR; split_ifs <;> exact masked_and_M
private lemma masked_shL {g k m : Nat} : Masked g (shL (tiles g (low 349)) k m) := by
  unfold shL; split_ifs <;> exact masked_and_M

private lemma shR1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shR1 (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512*j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < 349
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)

private lemma shL1_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 163)
    (hm : Masked g m) (h : AtBit j (shL1 (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512*j + x - k = 512*j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)

private lemma shR_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shR (tiles g (low 349)) k m) x) :
    x + k < 349 ∧ AtBit j m (x + k) := by
  unfold shR at h
  split_ifs at h with h74
  · exact shR1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shR1_at hj hx (by omega) masked_shR1 h
    obtain ⟨h2, hb2⟩ := shR1_at hj h1 (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x + (k - 163) + 163 = x + k by omega] using hb2⟩

private lemma shL_at {g k m j x : Nat} (hj : j < 2^g) (hx : x < 349) (hk : k ≤ 326)
    (hm : Masked g m) (h : AtBit j (shL (tiles g (low 349)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  unfold shL at h
  split_ifs at h with h74
  · exact shL1_at hj hx h74 hm h
  · obtain ⟨h1, hb1⟩ := shL1_at hj hx (by omega) masked_shL1 h
    obtain ⟨h2, hb2⟩ := shL1_at hj (by omega) (by decide) hm hb1
    exact ⟨by omega, by simpa [AtBit, show x - (k - 163) - 163 = x - k by omega] using hb2⟩

private def force3 (M d r : Nat) : Nat :=
  let r1 := shR M d r
  let r2 := shR M d r1
  (r1 &&& r2) ||| shL M d (r &&& r2) ||| shL M d (shL M d (r &&& r1))

private lemma force3_sound {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 174)
    (hm : Masked g r) (fr : Fact c true j r) :
    Fact c false j (force3 (tiles g (low 349)) d r) := by
  intro x hx hh
  unfold force3 at hh
  have no3 (a : Nat) (hb : a + 2*d < 349) (h0 : c a = true) (h1 : c (a+d) = true) (h2 : c (a+2*d) = true) : False := by
    apply hn
    refine ⟨true, a, d, hd, hb, ?_⟩
    intro t ht
    change t.val ≤ 2 at ht
    have hv : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases hv with h | h | h
    · simpa [h] using h0
    · simpa [h] using h1
    · simpa [h] using h2
  rcases bit_or.mp hh with h | h
  · rcases bit_or.mp h with h | h
    · obtain ⟨h1, h2⟩ := bit_and.mp h
      obtain ⟨hx1, br1⟩ := shR_at hj hx (by omega) hm h1
      obtain ⟨hx1', br1'⟩ := shR_at hj hx (by omega) masked_shR h2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1' (by omega) hm br1'
      have c1 := fr _ hx1 br1
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true => exact False.elim (no3 x (by omega) hc c1 (by simpa [show x + d + d = x + 2*d by omega] using c2))
    · obtain ⟨hdx, h'⟩ := shL_at hj hx (by omega) (masked_and_left hm) h
      obtain ⟨b0, b2⟩ := bit_and.mp h'
      obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) masked_shR b2
      obtain ⟨hx2, br2⟩ := shR_at hj hx1 (by omega) hm br1
      have c0 := fr _ (by omega) b0
      have c2 := fr _ hx2 br2
      cases hc : c x with
      | false => rfl
      | true =>
        exact False.elim (no3 (x - d) (by omega) c0
          (by simpa [show x - d + d = x by omega] using hc)
          (by simpa [show x - d + 2*d = x - d + d + d by omega] using c2))
  · obtain ⟨hdx1, h1⟩ := shL_at hj hx (by omega) masked_shL h
    obtain ⟨hdx2, h2⟩ := shL_at hj (by omega) (by omega) (masked_and_left hm) h1
    obtain ⟨b0, b1⟩ := bit_and.mp h2
    obtain ⟨hx1, br1⟩ := shR_at hj (by omega) (by omega) hm b1
    have c0 := fr _ (by omega) b0
    have c1 := fr _ hx1 br1
    cases hc : c x with
    | false => rfl
    | true =>
      exact False.elim (no3 (x - d - d) (by omega) c0 c1
        (by simpa [show x - d - d + 2*d = x by omega] using hc))

private def Need (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∃ t < n, c (a + t * d) = true

private def Run (c : Nat → Bool) (j d n m : Nat) :=
  ∀ a, a < 349 → AtBit j m a → a + (n - 1) * d < 349 ∧ ∀ t < n, c (a + t * d) = false

private lemma run1_ok {c j d b} (fb : Fact c false j b) : Run c j d 1 b := by
  intro a ha h
  refine ⟨by simp; omega, ?_⟩
  intro t ht
  have ht0 : t = 0 := by omega
  subst ht0
  simpa using fb a ha h

private lemma run_join {c j g d p q m1 m2}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hm2 : Masked g m2)
    (h1 : Run c j d p m1) (h2 : Run c j d q m2) :
    Run c j d (p + q) (m1 &&& shR1 (tiles g (low 349)) (p * d) m2) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨ha2, bm2⟩ := shR1_at hj ha hpd hm2 b2
  obtain ⟨hb1, hf1⟩ := h1 a ha b1
  obtain ⟨hb2, hf2⟩ := h2 (a + p * d) ha2 bm2
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum]; omega, ?_⟩
  intro t ht
  by_cases htp : t < p
  · exact hf1 t htp
  · have hq' := hf2 (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq] at hq'

private lemma st19_need {c j g d} (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19) :
    Need c j d 19
      (shR1 (tiles g (low 349)) (6*d)
        (shR1 (tiles g (low 349)) (6*d)
          (shR1 (tiles g (low 349)) (6*d) (tiles g (low 349))))) := by
  intro a ha h
  obtain ⟨h1, b1⟩ := shR1_at hj ha (by omega) masked_shR1 h
  obtain ⟨h2, b2⟩ := shR1_at hj h1 (by omega) masked_shR1 b1
  obtain ⟨h3, _⟩ := shR1_at hj h2 (by omega) (masked_M g) b2
  have hbound : a + 18 * d < 349 := by omega
  refine ⟨hbound, ?_⟩
  by_contra! hall
  apply hn
  refine ⟨false, a, d, hd, hbound, ?_⟩
  intro t _
  have hne := hall t.val t.isLt
  cases hc : c (a + t.val * d) with
  | false => rfl
  | true => exact False.elim (hne hc)

private lemma need_or {c j d n m1 m2} (h1 : Need c j d n m1) (h2 : Need c j d n m2) :
    Need c j d n (m1 ||| m2) :=
  fun a ha h => (bit_or.mp h).elim (h1 a ha) (h2 a ha)

private lemma need_left {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR (tiles g (low 349)) (p * d) r) := by
  intro a ha h
  obtain ⟨b1, b2⟩ := bit_and.mp h
  obtain ⟨hb, t, ht, hct⟩ := hs a ha b1
  obtain ⟨ha2, br⟩ := shR_at hj ha hpd hmr b2
  obtain ⟨_, hfr⟩ := hr (a + p * d) ha2 br
  have hle : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
  refine ⟨by omega, ?_⟩
  by_cases htp : t < p
  · exact ⟨t, htp, hct⟩
  · have hf := hfr (t - p) (by omega)
    have heq : a + p * d + (t - p) * d = a + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rw [heq, hct] at hf
    exact Bool.noConfusion hf

private lemma need_right {c j g d p q st r}
    (hj : j < 2^g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 326) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL (tiles g (low 349)) (p * d) (st &&& r)) := by
  intro a ha h
  obtain ⟨hpa, hsr⟩ := shL_at hj ha hpd (masked_and_left hmst) h
  obtain ⟨bst, br⟩ := bit_and.mp hsr
  obtain ⟨hb, t, ht, hct⟩ := hs (a - p * d) (by omega) bst
  obtain ⟨_, hfr⟩ := hr (a - p * d) (by omega) br
  have hsum : (p + q - 1) * d = p * d + (q - 1) * d := by
    rw [← Nat.add_mul]; congr 1; omega
  refine ⟨by rw [hsum] at hb; omega, ?_⟩
  by_cases htp : t < p
  · have hf := hfr t htp
    rw [hct] at hf
    exact Bool.noConfusion hf
  · refine ⟨t - p, by omega, ?_⟩
    have heq : a + (t - p) * d = a - p * d + t * d := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right d (show p ≤ t by omega)
      omega
    rwa [heq]

private lemma need_left1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmr : Masked g r)
    (hs : Need c j d (p + q) st) (hr : Run c j d q r) :
    Need c j d p (st &&& shR1 (tiles g (low 349)) (p * d) r) := by
  have h := need_left hj hp hq (by omega) hmr hs hr
  simpa [shR, hpd] using h

private lemma need_right1 {c j g d p q st r}
    (hj : j < 2^g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 163) (hmst : Masked g st)
    (hs : Need c j d (p + q) st) (hr : Run c j d p r) :
    Need c j d q (shL1 (tiles g (low 349)) (p * d) (st &&& r)) := by
  have h := need_right hj hp hq (by omega) hmst hs hr
  simpa [shL, hpd] using h

private lemma force2_ok {c j g d st b}
    (hj : j < 2^g) (hd : d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 2 st) (fb : Fact c false j b) :
    Fact c true j
      ((st &&& shR1 (tiles g (low 349)) d b) ||| shL1 (tiles g (low 349)) d (st &&& b)) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    have hv : t = 0 ∨ t = 1 := by omega
    rcases hv with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct

private lemma force3_need_ok {c j g d st b}
    (hj : j < 2^g) (hd : 2 * d ≤ 163) (hmst : Masked g st) (hmb : Masked g b)
    (hs : Need c j d 3 st) (fb : Fact c false j b) :
    Fact c true j
      (((st &&& shR1 (tiles g (low 349)) d b &&& shR1 (tiles g (low 349)) (2 * d) b) |||
        shL1 (tiles g (low 349)) d (st &&& b &&& shR1 (tiles g (low 349)) (2 * d) b)) |||
       shL1 (tiles g (low 349)) (2 * d) (st &&& b &&& shR1 (tiles g (low 349)) d b)) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hv with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    have hv : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hv with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct

private def force19 (M d b : Nat) : Nat :=
  let b1 := b
  let b2 := b1 &&& shR1 M (1*d) b1
  let b3 := b2 &&& shR1 M (2*d) b1
  let b4 := b2 &&& shR1 M (2*d) b2
  let b5 := b3 &&& shR1 M (3*d) b2
  let b9 := b5 &&& shR1 M (5*d) b4
  let b10 := b5 &&& shR1 M (5*d) b5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  let l19 := st19 &&& shR M (10*d) b9
  let r19 := shL M (10*d) (st19 &&& b10)
  let st10 := l19
  let l10 := st10 &&& shR1 M (5*d) b5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  let st9 := r19
  let l9 := st9 &&& shR1 M (5*d) b4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  let st5 := l10 ||| r10 ||| l9
  let l5 := st5 &&& shR1 M (3*d) b2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  let st4 := r9
  let l4 := st4 &&& shR1 M (2*d) b2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  let st2 := r5 ||| l4 ||| r4
  let st3 := l5
  let f2 := (st2 &&& shR1 M d b) ||| shL1 M d (st2 &&& b)
  let f3 := (st3 &&& shR1 M d b &&& shR1 M (2*d) b) |||
            shL1 M d (st3 &&& b &&& shR1 M (2*d) b) |||
            shL1 M (2*d) (st3 &&& b &&& shR1 M d b)
  f2 ||| f3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma force19_sound {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2^g) (hn : ¬ Goal c) (hd : 0 < d) (hd' : d ≤ 19)
    (hmb : Masked g b) (fb : Fact c false j b) :
    Fact c true j (force19 (tiles g (low 349)) d b) := by
  let M := tiles g (low 349)
  let b1 := b
  have hr1 : Run c j d 1 b1 := run1_ok fb
  have hm1 : Masked g b1 := hmb
  let b2 := b1 &&& shR1 M (1*d) b1
  have hr2 : Run c j d 2 b2 := run_join (p:=1) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr1 hr1
  have hm2 : Masked g b2 := masked_and_left hm1
  let b3 := b2 &&& shR1 M (2*d) b1
  have hr3 : Run c j d 3 b3 := run_join (p:=2) (q:=1) hj (by decide) (by decide) (by omega) hm1 hr2 hr1
  have hm3 : Masked g b3 := masked_and_left hm2
  let b4 := b2 &&& shR1 M (2*d) b2
  have hr4 : Run c j d 4 b4 := run_join (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr2 hr2
  have hm4 : Masked g b4 := masked_and_left hm2
  let b5 := b3 &&& shR1 M (3*d) b2
  have hr5 : Run c j d 5 b5 := run_join (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 hr3 hr2
  have hm5 : Masked g b5 := masked_and_left hm3
  let b9 := b5 &&& shR1 M (5*d) b4
  have hr9 : Run c j d 9 b9 := run_join (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 hr5 hr4
  have hm9 : Masked g b9 := masked_and_left hm5
  let b10 := b5 &&& shR1 M (5*d) b5
  have hr10 : Run c j d 10 b10 := run_join (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 hr5 hr5
  have hm10 : Masked g b10 := masked_and_left hm5
  let st19 := shR1 M (6*d) (shR1 M (6*d) (shR1 M (6*d) M))
  have h19 : Need c j d 19 st19 := st19_need hj hn hd hd'
  have ms19 : Masked g st19 := masked_shR1
  let l19 := st19 &&& shR M (10*d) b9
  have hl19 : Need c j d 10 l19 := need_left (p:=10) (q:=9) hj (by decide) (by decide) (by omega) hm9 h19 hr9
  let r19 := shL M (10*d) (st19 &&& b10)
  have hr19 : Need c j d 9 r19 := need_right (p:=10) (q:=9) hj (by decide) (by decide) (by omega) ms19 h19 hr10
  let st10 := l19
  have h10 : Need c j d 10 st10 := hl19
  have ms10 : Masked g st10 := (masked_and_left ms19)
  let l10 := st10 &&& shR1 M (5*d) b5
  have hl10 : Need c j d 5 l10 := need_left1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) hm5 h10 hr5
  let r10 := shL1 M (5*d) (st10 &&& b5)
  have hr10 : Need c j d 5 r10 := need_right1 (p:=5) (q:=5) hj (by decide) (by decide) (by omega) ms10 h10 hr5
  let st9 := r19
  have h9 : Need c j d 9 st9 := hr19
  have ms9 : Masked g st9 := masked_shL
  let l9 := st9 &&& shR1 M (5*d) b4
  have hl9 : Need c j d 5 l9 := need_left1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) hm4 h9 hr4
  let r9 := shL1 M (5*d) (st9 &&& b5)
  have hr9 : Need c j d 4 r9 := need_right1 (p:=5) (q:=4) hj (by decide) (by decide) (by omega) ms9 h9 hr5
  let st5 := l10 ||| r10 ||| l9
  have h5 : Need c j d 5 st5 := need_or (need_or hl10 hr10) hl9
  have ms5 : Masked g st5 := masked_or (masked_or (masked_and_left ms10) masked_shL1) (masked_and_left ms9)
  let l5 := st5 &&& shR1 M (3*d) b2
  have hl5 : Need c j d 3 l5 := need_left1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) hm2 h5 hr2
  let r5 := shL1 M (3*d) (st5 &&& b3)
  have hr5 : Need c j d 2 r5 := need_right1 (p:=3) (q:=2) hj (by decide) (by decide) (by omega) ms5 h5 hr3
  let st4 := r9
  have h4 : Need c j d 4 st4 := hr9
  have ms4 : Masked g st4 := masked_shL1
  let l4 := st4 &&& shR1 M (2*d) b2
  have hl4 : Need c j d 2 l4 := need_left1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) hm2 h4 hr2
  let r4 := shL1 M (2*d) (st4 &&& b2)
  have hr4 : Need c j d 2 r4 := need_right1 (p:=2) (q:=2) hj (by decide) (by decide) (by omega) ms4 h4 hr2
  let st2 := r5 ||| l4 ||| r4
  have h2 : Need c j d 2 st2 := (need_or (need_or hr5 hl4) hr4)
  have ms2 : Masked g st2 := (masked_or (masked_or masked_shL1 (masked_and_left ms4)) masked_shL1)
  let st3 := l5
  have h3 : Need c j d 3 st3 := hl5
  have ms3 : Masked g st3 := (masked_and_left ms5)
  exact fact_or (force2_ok hj (by omega) ms2 hmb h2 fb) (force3_need_ok hj (by omega) ms3 hmb h3 fb)

private def gather (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => gather f n ||| f (n+1)

private lemma gather_ok {c b j n f} (h : ∀ d, 0 < d → d ≤ n → Fact c b j (f d)) :
    Fact c b j (gather f n) := by
  induction n with
  | zero => intro x _ hh; simp [gather, AtBit, Bit] at hh
  | succ n ih =>
    exact fact_or (ih (fun d hd hb => h d hd (by omega))) (h (n+1) (by omega) (by omega))

private def State := Nat × Nat
private def Valid (c : Nat → Bool) (j : Nat) (s : State) :=
  Fact c true j s.1 ∧ Fact c false j s.2

private def ValidM (c : Nat → Bool) (g j : Nat) (s : State) :=
  Valid c j s ∧ Masked g s.1 ∧ Masked g s.2

private def step (M : Nat) (s : State) : State :=
  let b := (s.2 ||| gather (fun d => force3 M d s.1) 174) &&& M
  ((s.1 ||| gather (fun d => force19 M d b) 19) &&& M, b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma step_sound {c j g s} (hj : j < 2^g) (hn : ¬ Goal c) (hs : ValidM c g j s) :
    ValidM c g j (step (tiles g (low 349)) s) := by
  unfold step
  let b := (s.2 ||| gather (fun d => force3 (tiles g (low 349)) d s.1) 174) &&& tiles g (low 349)
  have fb : Fact c false j b :=
    fact_and_left (fact_or hs.1.2 (gather_ok (n := 174) fun d hd hb => force3_sound hj hn hd hb hs.2.1 hs.1.1))
  have fr : Fact c true j ((s.1 ||| gather (fun d => force19 (tiles g (low 349)) d b) 19) &&& tiles g (low 349)) :=
    fact_and_left (fact_or hs.1.1 (gather_ok (n := 19) fun d hd hb => force19_sound hj hn hd hb masked_and_M fb))
  exact ⟨⟨fr, fb⟩, masked_and_M, masked_and_M⟩

private def advance (M : Nat) : Nat → State → State
  | 0, s => s
  | n+1, s => advance M n (step M s)

private lemma advance_sound {c j g} (hj : j < 2^g) (hn : ¬ Goal c) (n : Nat) (s : State)
    (hs : ValidM c g j s) : ValidM c g j (advance (tiles g (low 349)) n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih => exact ih _ (step_sound hj hn hs)

private def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n+1, m =>
    let v := diffuse n m
    v ||| (v >>> (2^n))

private lemma diffuse_bit (n m i) (h : Bit (diffuse n m) i) : ∃ x < 2^n, Bit m (i + x) := by
  induction n generalizing i with
  | zero => exact ⟨0, by decide, by simpa [diffuse] using h⟩
  | succ n ih =>
    rcases bit_or.mp h with h | h
    · obtain ⟨x, hx, hb⟩ := ih _ h
      exact ⟨x, by rw [Nat.pow_succ]; omega, hb⟩
    · obtain ⟨x, hx, hb⟩ := ih _ (bit_down.mp h)
      exact ⟨2^n + x, by rw [Nat.pow_succ]; omega, by simpa [Nat.add_assoc] using hb⟩

private def closed (g size M : Nat) (s : State) : Bool :=
  let clashes := s.1 &&& s.2 &&& M
  let roots := tiles g 1 &&& low (512 * size)
  (diffuse 9 clashes &&& roots) == roots

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma closed_false {c j g n s} (hj : j < 2^g) (hj' : j < n) (hs : Valid c j s) :
    closed g n (tiles g (low 349)) s ≠ true := by
  intro h
  have hh := beq_iff_eq.mp h
  have hroot : Bit (tiles g 1 &&& low (512 * n)) (512 * j) := by
    apply bit_and.mpr
    refine ⟨?_, bit_low.mpr (by omega)⟩
    exact (tile_bit g (m := 1) (x := 0) (by decide) hj (by decide)).mpr (by rfl)
  rw [← hh] at hroot
  obtain ⟨x, hx, hc⟩ := diffuse_bit 9 _ _ (bit_and.mp hroot).1
  obtain ⟨colors, mask⟩ := bit_and.mp hc
  have hx' := bit_low.mp ((tile_bit g (by decide : low 349 < 2^512) hj hx).mp mask)
  obtain ⟨hr, hb⟩ := bit_and.mp colors
  exact Bool.noConfusion ((hs.1 x hx' hr).symm.trans (hs.2 x hx' hb))

private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat

private def leaf (s : State) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩

private def collect : Nat → Nat → State → Block
  | 0, code, s => leaf s code
  | h+1, code, s =>
    if code % 2 = 0 then leaf s (code >>> 1) else
    let p := (code >>> 1) % 512
    let bit := 1 <<< p
    let l := collect h (code >>> 10) (s.1 ||| bit, s.2)
    let r := collect h l.tailCode (s.1, s.2 ||| bit)
    ⟨l.size + r.size, joinBits (512 * l.size) l.red r.red,
      joinBits (512 * l.size) l.blue r.blue, r.tailCode⟩

private lemma set_color {c b p m} (h : Fact c b 0 m) (hp : c p = b) :
    Fact c b 0 (m ||| (1 <<< p)) := by
  intro x hx he
  rcases bit_or.mp he with h1 | h2
  · exact h x hx h1
  · have e : p = x := by simpa [AtBit, Bit, Nat.shiftLeft_eq, Nat.testBit_two_pow] using h2
    exact e ▸ hp

private lemma join_left {c b j n a d} (hj : j < n) (h : Fact c b j a) :
    Fact c b j (joinBits (512 * n) a d) :=
  fun x hx hb => h x hx ((join_lo (by omega : 512 * j + x < 512 * n)).mp hb)

private lemma join_right {c b j n a d} (h : Fact c b j d) :
    Fact c b (n + j) (joinBits (512 * n) a d) := by
  intro x hx hb
  have he := (join_hi (by omega : 512 * n ≤ 512 * (n + j) + x)).mp hb
  exact h x hx (by simpa [AtBit, show 512 * (n + j) + x - 512 * n = 512 * j + x by omega] using he)

private lemma collect_cover {c} (h code s) (hs : Valid c 0 s) :
    let z := collect h code s
    ∃ j < z.size, Valid c j (z.red, z.blue) := by
  induction h generalizing code s with
  | zero => exact ⟨0, Nat.zero_lt_succ _, hs⟩
  | succ h ih =>
    simp only [collect]
    split
    · exact ⟨0, Nat.zero_lt_succ _, hs⟩
    · let p := (code >>> 1) % 512
      let l := collect h (code >>> 10) (s.1 ||| (1 <<< p), s.2)
      cases hp : c p with
      | true =>
        obtain ⟨j, hj, hv⟩ := ih (code >>> 10) (s.1 ||| (1 <<< p), s.2) ⟨set_color hs.1 hp, hs.2⟩
        exact ⟨j, lt_of_lt_of_le hj (Nat.le_add_right ..), join_left hj hv.1, join_left hj hv.2⟩
      | false =>
        obtain ⟨j, hj, hv⟩ := ih l.tailCode (s.1, s.2 ||| (1 <<< p)) ⟨hs.1, set_color hs.2 hp⟩
        exact ⟨l.size + j, Nat.add_lt_add_left hj l.size, join_right hv.1, join_right hv.2⟩

private def reject (g rounds height code : Nat) (s : State) : Bool :=
  let z := collect (height + 1) code s
  let M := tiles g (low 349)
  decide (z.size ≤ 2^g) && closed g z.size M (advance M rounds (z.red &&& M, z.blue &&& M))

private def Impossible (s : State) := ∀ c, ¬ Goal c → Valid c 0 s → False

private lemma of_check {g rounds height code : Nat} {s} (h : reject g rounds height code s = true) :
    Impossible s := by
  intro c hn hs
  obtain ⟨j, hj, hv⟩ := collect_cover (height + 1) code s hs
  simp only [reject, Bool.and_eq_true, decide_eq_true_eq] at h
  have hj' := lt_of_lt_of_le hj h.1
  have hvm : ValidM c g j ( (collect (height + 1) code s).red &&& tiles g (low 349),
                            (collect (height + 1) code s).blue &&& tiles g (low 349) ) :=
    ⟨⟨fact_and_left hv.1, fact_and_left hv.2⟩, masked_and_M, masked_and_M⟩
  exact closed_false hj' hj (advance_sound hj' hn rounds _ hvm).1 h.2

private lemma branch (p : Nat) {r b : Nat}
    (hl : Impossible (r ||| (1 <<< p), b)) (hr : Impossible (r, b ||| (1 <<< p))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hp : c p with
  | true => exact hl c hn ⟨set_color hs.1 hp, hs.2⟩
  | false => exact hr c hn ⟨hs.1, set_color hs.2 hp⟩

private def SymMask (m : Nat) := ∀ x, x < 349 → Bit m x → Bit m (348 - x)

private lemma goal_reflect {c : Nat → Bool} (h : Goal (fun x => c (348 - x))) : Goal c := by
  obtain ⟨b, a, d, hd, hb, hm⟩ := h
  let L : Nat := if b then 2 else 18
  change a + L * d < 349 at hb
  refine ⟨b, 348 - (a + L * d), d, hd, by change 348 - (a + L * d) + L * d < 349; omega, ?_⟩
  intro t ht
  change t.val ≤ L at ht
  have hL : L ≤ 18 := by cases b <;> decide
  have ht' : L - t.val < 19 := by omega
  have hmul := Nat.mul_le_mul_right d ht
  have hsub := hm ⟨L - t.val, ht'⟩ (by change L - t.val ≤ L; omega)
  have heq : 348 - (a + (L - t.val) * d) = 348 - (a + L * d) + t.val * d := by
    rw [Nat.sub_mul]; omega
  simpa only [heq] using hsub

private lemma sym_branch (u : Nat) {r b : Nat}
    (hr : SymMask r) (hb : SymMask b)
    (h1 : Impossible (r ||| (1 <<< u), b))
    (h2 : Impossible (r, b ||| (1 <<< u) ||| (1 <<< (348 - u)))) :
    Impossible (r, b) := by
  intro c hn hs
  cases hu1 : c u with
  | true => exact h1 c hn ⟨set_color hs.1 hu1, hs.2⟩
  | false =>
    cases hu2 : c (348 - u) with
    | false => exact h2 c hn ⟨hs.1, set_color (set_color hs.2 hu1) hu2⟩
    | true =>
      let c' := fun x => c (348 - x)
      have hn' : ¬ Goal c' := fun hg => hn (goal_reflect hg)
      have hr' : Fact c' true 0 r := fun x hx hbit => by
        simpa [c'] using hs.1 (348 - x) (by omega) (by simpa [AtBit] using hr x hx (by simpa [AtBit] using hbit))
      have hb' : Fact c' false 0 b := fun x hx hbit => by
        simpa [c'] using hs.2 (348 - x) (by omega) (by simpa [AtBit] using hb x hx (by simpa [AtBit] using hbit))
      exact h1 c' hn' ⟨set_color hr' (by simpa [c'] using hu2), hb'⟩

private lemma sym_of_decide {m : Nat}
    (h : ∀ x : Fin 349, m.testBit x.val = true → m.testBit (348 - x.val) = true) :
    SymMask m := fun x hx hb => h ⟨x, hx⟩ hb




private theorem replay (g rounds height code : ℕ) {s : State}
    (ok : reject g rounds height code s = true) : Impossible s := of_check ok


set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1682 : Impossible (0x1000000000000000000000000000400000000100000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079be1f73e5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 172
    (replay 9 9 18 0xfa2e660cb69421cb4a420b61cd39cf47c93845494a0634e73c79cd3905b0e73cf947d5f1ceb68938cc9871031e730e73cc32251f1cf1e739e818e7a6642ec99ce769068a102be81ab622a9991f39cc10b5089882d87455ab2d6372ad90bb267384a45ad1f72cfb30c7d3a410596a41661a3e488664815ab34a8f915252508768999a53ec30f058d5905b0e5add10768608911427385ccc73e4664899332dda70a11993565bad6f38e8b4a8f929834dd061e0d3e41b630c744fb0f93ac23c3ec184e727d138144a4e8a2ad5834e61d5b226454e70ed22a7d920beadc98a1270b5bce20b9058747c3e9d241a244dd11322a18728c578c398e1870dd5ade730c81a3e508938b9861ab644c9d9ce0ee7d857c9d9ce15f2767395e3c98a8686646048ac3208ac32c0ac2508e79391993065849c9f67c8cc9612728685cc9d983604d286fd731cf61cc183568993b1d634a81983835a74e4b58c18c99836641932d6cc8332b9a3ed3906a1743669d83815391395848a89c961694fb2194a4dd11534a1cf61cc184ee0d69c664127815998356b374c143c22a5088a9f229a4e50d13922a4a4dd10d33213a7c87ca2a22622a31c3b47c95e6e4fb0f940c2bc79d06a066e4e74e4c50ed30439676862889a1a9c89c89ca521cb834c540c7e5153a57f (by decide +kernel))
    (branch 192
    (branch 134
    (replay 6 8 11 0x15f4e45697f056ccab58578eb0fa3145085cc9cabe2be4368793369cb0857cc50c54cc8c4c3276bf830cc566cb59222b605 (by decide +kernel))
    (branch 125
    (branch 98
    (replay 8 8 13 0x56a420b715a27c3544fa72a78fca2a05bb9630d0f0b095f0f53947c2d44e4a322a14687826e5a91561c4e9a616128c58487175274eb186a38f9b0609bb56af85846aa9e4dc30d1f66c4544541dceb2b434c578a31d69c90f69cc1c0a7c85cc99a8e226af828dab2e62e6a39cb53c2be2dc4e9116e41f44e8799156b16b5d466cbf88aa8e0fa1e56b1b93361b93368f8f3a9eb597f1612ea5fc222dcad6a3ceaf9857cbfb722be51cbfa1b07b0ae27c56a9e7cda715f28e53cbfb960f21446e91113ab592caeb069188e8c8228e4449b97f048c664dd5f0ed0773ad6b39f0c873c9d8e7b3639ea397f865ad81529 (by decide +kernel))
    (branch 110
    (replay 8 8 17 0xd395f2d629ecd8d28af99b1a7336b98b091f22ab5c0a9ca194844ecaf85a9030af9a7173614b743c0f65852166c484cc9034e54f06393b0578b5665a753c5cc82d9357c5cc2be2e6a7bce61d751ab276e78af94f69c07b31d5f34e0db53cb720b3f2864d51a74ec61b268785789d16a13921ed38b9bce29a24e2be9cc1ac984ed0f24e6a92246664cc32063f233305824e30c910fc8f666461a1f02b2609c95e49da77cce7a9ecda3e20566d0cb06106b0ad59cf1730b9bcf068227058584babcf19b5673e199d424e4e4d5cea695f31f90b0c161a732bcecd90cb06a39f24821e757c416b9a3326606ac16af9112c286d198c364c5cde743c2c2d59e73e68cc99a8e5fc31c938eb15ecd96b86529 (by decide +kernel))
    (replay 9 10 17 0x999731a6a78d523105193351c0d5a1e5b91528c2dcd353c5cce585b89f34cba9612be190ba8578ba96ec9a1e3e9da5082d59310cb2687827d4f34c1a6a3aea0d38644fa420a79474545d45acaf8cd96b79e0543e19219485612722be2bec9836d4f3f2e5836d3b22622653c206cd93b7ccfc9a6a3849c06b0aeafb265cd0f53408734d5f14f5d5472190eb51d613b45844557f075ac2122baa8e4e9f2057d2922a22a3ac818d347c5ccfc8d31f33f28aa9e48879d02a521228aafe02aa9e7c8af94d1151875d5cb14f3ce3967cb270ca1e1611ab8ccba88a919aeaf9c32089b961688190f154f951c1031a6a78aa45435b0ca8e9cb0a6a9122194844ecaf875830ac998e878638e72be30c7e50590e5d503242a789b857d4d26edf87cda72fe5cc86d937e430caf834e87b7eb9882d5f2c22e686da726e3564166acd50d58e8be6d39cf3ac61a9ecd8af93b04ecafb5686d870c769d0f03db7e35461a9e2be35461a6ec9c0a8a8af919a0622afc8c38b9813a3ada75cd4f30e466babce30e4ddcf9445849c8fca2a29e5d4534e79f9456517cd470e79937e42be64d37815833e4356af96b19b3267c9213e62e65ac4dc35473a9ec9c1a21e2d6f391119b2722be1bf0d6af9a726ec9a1e7c8416a6b7e8a85cce796b8643b469b3690c0a2c272ccd9a70b764d334a4ad (by decide +kernel))))
    (replay 9 9 18 0x9484ec61a1e60c999f21291dceb0f90f951cc1a0606ab3660c60c3f26ad7551d873e49045fc15d4f27551cc3853de71cb0ba96b2dc4fb5673d47996194a40b753c999473ac51cc18a398361cf94e488a261b630c69830d9334e60d0f0898bf911356698c351cc1b0e0b5a1ed58356c39f2a39d69b86ac518c983267cce7a9ecd9cb2e66da721e715f82dbf12720666c9d354f9043ca3c3228e43e416642dc3569d96b0d351ca35846a86ae5916b1611e75d5ab0dfad62d6d58d5ac21476acb5aea87c3214d49c909f50a3ad6f38938d38159b4a4ed1472720fa2264887901e4a30ee879d618651c43ca3b96142122cd94713e0fa1e4b70eb30d6b40d290a3aea2be9c851076a723c81ed1309c96ac185315e1392ea9d91328c7589b9863a9f2444c50a6875a8e29a2eb02b3620644c3ae055ac5cc28c75ad61a5835034e50ca422e661c16e3542d53936d4f173063863a26d5a9e1136ad8751c51d831ab08796ac98d5a9e60d3b13b13b354466df8d5b9eb982bf19c161aa87b2628ec198620b3565b8c71132bc9d85b844d932d527139063a722729396a063a720f69396a4884e4db2bc21e4e49396a13936caf2dc49c9d08986d96a93902836cb582c8659339e879aaa78e79e723364c664ba96e354c366c4e4b98b9a8e21b51d870e7a8e1b660d390db05ce0b39e43a8e60c4e86d836dab51cc19226a873e193f282c18ed5a8ebaa9e37e61cc986aa1960cc31f93e686cc9a0b1f9416ba8c366d033e42e60eb57c37f058eb01b63ad736fde78cd0da1ec9c321118659b2410cd87d5ab42e79e3343c33643c793ae195ad293751f (by decide +kernel))))
    (branch 182
    (branch 156
    (replay 9 10 16 0x1208444e701d4e786421e412191111f32093ed5a261ce1f2c3b7218719b11539d4f28e4ce174162665cc79d75105b96c38b98b9a0d72d9317509394744e056ac41648af3cca20d79e4140b0d8b99870b9b56142999ce10340ad5a8e86dcf86428e0d5285271cf61c34ef9a1739e37f058d5869ce7ab6698e7ae6f3a9e818e78416d39cf56c5ac61b566fd270b518a336ba861b563563161739ea38c18314f9186a3b0e898356a798718a1ab53c61c3154f69cb5a06f38d58c3a8e28e4556b85c226905ab28ee79ce20d42f20a66dc9d21e72844442d621ea38d59cf06aa06b5bce85ca1864746051932222be5ac3e43e473a26df894857d9330e7c92235440a44c99b562bec98899935acc1c3f0c8cdb9706cb20b9bce15f0c33e5e72842843a8c39f210f57c3a947050ad61155ad8728e61be6629f56e488c8222b43e4cc3e587120b0ed392219939e0db905873e4890818c31612bc8918240a489da12930c738fa20b61c83457c2be48b0e7cbce6a86ac44d9920622660ce78ccb96c39f216b1f50e9aa5087c8750d51ce3e8c3c3a0750753e43d9050298b22a3e1d18349161d0c3c8a1b961e0d3eb208905d18150d (by decide +kernel))
    (replay 9 9 15 0x3b5029d21d2cd8898e710d40c23e2b450a0644493818a81922738a68c151ce94cc2d685c44448ae791151c19314773ca13e488a1e1473a5337ce190c39373a4266a393728447c9ba230589986acf97443a5118141336fdb90a132666c28456c15a9ba76c9b7e7c83e8a107964c51d33445f945405789f2847c84ea229383ce73ce73a488a6640c454819332221bf4a449cf92451f02d4e940d3712705a93e454a11ab33613a1557319b35673cc38c38e7ae666d1f244356898a30a1245153e43144ea222d6063ad635462a523e488be673d0351c66c5adab20d43626e39dab64c51c9b91509122a1223acf3ad6dc98a0eb2e6df824462ae673d4710337ea7862b720d564c64c819bacd9f24450f865751f90759752229bc3226e40a938a7869a4e0871d630d934ddf90e782bc69a5250864d296fc32673d2921c86c44c5d4c9a52df93e93864d4f39c5d43ac1e48713ec981e48773d37864e903e5cf49c16a9383cb9e7483a9cf4451f004fa52b5a262229bb5660c61c5ac2d4914c364d992520db64c768518519dad58c55846ac628eb1864a4cd96b5d46ac7cd0db2666cc1894ad6e791147e1943d21 (by decide +kernel)))
    (replay 9 10 17 0x21ea386aa3e15a8a828e87849d8547d7522a489f210d8939136acc9a424540ed47d47226bac3294886886c51cafb5613911f64d4f66c2843ead70c9ba3151104445cd4f30e62a720f922253cc50ad0c50f92b64149d75011f40d29222b5849d4756c28e81aea0eb5acc38206a79871d6a3ab68a83e8ba8455ab222b598744c66c40c88ad62d6a389db0eada726288a828e43cc59042b422a569227c9115d490822a4456b21d61c44448aea62a727dbe6434905f56e44541036fcc3a2637ea79b95d43e522a4229e5fc93872d87484142dc9bf1cb37e34d7f09bafec9a2a3724457534a74bf2122266bf91114f4a47cc4443ac51a3e0fb0dd47c8943ccdad661c44c20b72da753c4a44499b5ac7e58740c3b48f844c4b26e8c55ad1f1832456fc6fc7ca4547df925287b269084ec88c0a09d9122456b07d3151f21a0224c55ad9911121a266466d5ae61291aa4489498a4356b81513066c9d89491f6acc39991ab2591932268fb32b5903224dd1113154f4e43e4749292720e99443a5335fda50e8a4213930e40c90ab609c9227da8e2060ed4ed9318a8f9f23a43266a8ed17f12216b44d391292224e6593167510c83167551c9ca42222748818bf8d564c51cad3e54f5d60d (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1718 : Impossible (0x1000000000000000000000000000010000000100000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf079be5f77c5f6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 233
    (branch 194
    (replay 9 8 17 0x30215f30e898ef2175fda53f219922a9d9110adb0e0808b994736d8747cd30444d3514fb0e722256447c6fcd38e73ec77b02695330d30738ef4cc69b6e9d815e3ed47060a8e73a660f91a510118ac09f6a3a1e2523e46fd931336dcd30d2834d5b6dd211813e4515113bd1312125228e6fd010c08f2244f90b50fa2b5113ac0489ce34cf956c51cfb0909f66e4266d399b2d6758dc9f2061315111991222b4664569d6dfa264322b666c56c75b7e08948450911182b593b664ef49d4d1811a72fe1aa445935142526e57f1b95ac56d11455ad1291290ef49cc50c998731501062961604ba9150b096b4a5210c3a9a809462b4564c113b24e24e51c3ec49d6b1473ad8760449cdb8a3b030d9f222a1f25683098a1f260a22b6c0a28a5d41035d46fd4544c6fd273541e71122d6112dfa4e6a8608bf99311324edf9aaa29a54055918720508fc0a93b026945b42be9386fd27226a39a623e758938eb61cd51270568b5245131e730e30e40adfa4e9656d5d4f92650c50c5444326b59ab1482d46056b446590815930ad9138cd872fe965149aa22928462a22a29328938a2ab62b6b68628891111f5132662b651c999d60eb79d6b8a41473ec99ada15b396224b507931513056da72d44ccc53ac4447d1f31a786d6b965754a60d (by decide +kernel))
    (branch 176
    (replay 9 7 15 0x604d29f90d2a1a3021ba9c88090d222a2b5a10f0b518a8f9270dfa4e3ece706185cc8f95e6da021f32d45691518a7dabe0ad36c62a769c862843eaf96b604dd45294856c93a4245462a2213734ef989393728eef849cd31212727d820247c44b56af98630275bce6dc77c36d2708944c22a4854d08f8896ad5f1df2bef398618a2b4449d6c39f2b6c0a15f6e4889b70dd1d6695211a72be2263ad470af9f2db9b94540f951da71a710157d932292b2bf84a4908f969c326af8acb4e3e56d5cc0d55fd0d6e52708fb262b64ec4ec8fb2623e75b6e12728e86b729c849c11157db7088abec9adb0289c9455fc51c4a4dcbce3e6d3aea0eb434222af849c61a523e57f375a54cc3be8a81274042bcfb57c1f63ea3ed6a721391f34cc8a9ba22a4e50d1d6d2ad610d22a4047c8909151f288ada06e86ab26454454f96ac3e51169c51db903050d1ba3e5b722aafa260579f619357e3f7cc2bed582b23e5ab2226db4eefa4e069df328ec98dca2a6dd1f3ac3744e48a529435a561e1d (by decide +kernel))
    (branch 185
    (replay 9 9 17 0x186a28dc8888489f20913e5b956d271391f29d89c9112527584cc1473edb934d4507cb6e9d8eb5340fb18640d452763acc50a29271d64884893b31449c75a5286c1a0f921b0686647586ea4e8091113b3e42247d8eb2220fb69d2786e1d7e40af47d390a693340494a8a2024453b1d66642768095a27266494a1ad28d29110f9222bf8c98c1181064cd31d680a8a28a4ec75a42a6851493ab61f51181448481581057a0243c998eb6944845691118293ad6d68b5899a222d6252888908df87db6e69c6dcdf9a73ac1126aa4e809110514ef2064b25ad0f16b49c244939f63acd518a9484ec51caf1d628e878d3a4eb584a63f61cf9086a7226643c8f8eb0891823ad2740488869c4056b8a5290c08af43c8f88f9d64a29052707da1e3bc9050ca3e3ad873e5e75d60d0629f2fc8c09451d636e2b5210ba92118a2b54d40421e57d0115949cc10d587d9336dc93abe1d61d673b4e4ec3ad290c718a1ce3ac64cc72d41b730d2730457c2be639bf3bcad049ce769cdf946808618e71012d4628c1435390eb1df12961cdf9a736e28e18231456b4e7593b5d430ea6a4223e3ec3bea38efb0e6fcdb9860b518a8f856a8e7593b4e4069bbeaf96a112628ad13b305273e415a6fd3925221e1936dd3318e9d861a4e18224e3e4ad3ad118156d (by decide +kernel))
    (replay 8 10 17 0x21e121374ada4e4dd20849c9b9136ac8889b8d56046dd3b86415a90861ca3b563262b6db88793728ed5a263ad012231487cbf243411321e49d5f28e127276908eb69c51c445a74cc64c2bd3926643c7587c91149c3bc49cfb1a643d295ac4448187ca3e3ad871294dc3e5f931486c1a0d515a434564ad8aca7635480aff02821a4448fc3a9c99904367c9ba35457c6aa022b486c0ac08536054556b6b42b64ec80aea0c3a2630e818899ce202618455033555b1151158153b5fc1131214ee0556cad6943261aa93a023e415b2263acc54b27cb0e2ea3361de182808c357c73b269982020899274861d0d57e443c938af964f95d60d5ac30e57c57cc311539c4529cb36ad8272ad89ca2a272949deb58182af987187115272af9860c315f2d53922a73ab618230d2740421e6ad130ef49c4dc7e46ae4137e938d5b0e61861847c7796a3152712757c39c49d5f04052757cc318a61d5b4e4f98156d (by decide +kernel)))))
    (branch 258
    (branch 134
    (replay 8 11 14 0x2ea4cc8a89ca22356142baad62225fc445332721058618eb6ad5f15f34e9989993956c1f69393351e3f5d4b5c1a1335cc9c8b995f0939472b644c999152859b5d4bf90d850b56b58ad93915f0fb186a3a662d675a2320851cdf9225ac9989394736e759a510f36e37e5aceb0df9ab44c6fcd5a763ac61a8aac857c75a6628e4ed1313b13b57d931ab34ab993a89d9876b4d2ab65b416d1dceb0fa29a35a6aceb1ad35435a639ba488518d30a316e3c8eb314222b687d3056b4e629 (by decide +kernel))
    (branch 269
    (branch 194
    (replay 8 9 16 0x66c2521463acf903e51f12caea69501834fb64c2d66e8c112ca02ba8ad44c40443c518d33b4404eb1e736e7cae6df879cb9816e7c85685b89d95acc9f693b26695bf1291f273c1f2af93b64cb9b6e5fd3324f12769cb983046e8ad66434cb69990c51aa73d27a261271d6948f90ba8d51224cc759f306a3ec991566c23e938e719b2be39d130ad0b727647cdd0a339ceb0baa023e43b47ca4269869899d2796e1d634cf957c64ce74cc252a28ba8f92be73cd3a421f26648a8b9a43279f6db8cc9215fd5b0b0a330eb5d4694bac820939aa3b4999423025d4c534b14a522c2664d38508915d4d29f2a38c99a50fa41a5b4a118a41a1f4b6b323e511 (by decide +kernel))
    (replay 9 10 16 0x11357cbf97317f2e62b53708ab562e6cc8c0899c8611369d9979c1aa8a86e8d515a304355016643b469d0ea3e9cb26b58bf97315ad2818ad5abe24329a14d90ceb5cda713966c4a44a48a8b99d6252c99da9b8664dd0a6a4e28e7589c9271d64554f0eb0eb49c2b462a72455136ac4a44048a8eb1f943c315391ab2b5a764c49c49ca79f20f922328cce22999c88a72f3ad6ba8bf844493b7e272cd8758cda2673c27314a5949da75d43142224ecafbe64cd390c122a27627673c8fb4e23e4555f2229cb2624e2be45333b364529c9470ad1993748a849c375136ace7a7244424e455ab22979ce79113ac0dd244f90c51993750122a06ea26f39cf4e4374569d64459369d755ac5149087ca2245434e80875b6e45488aea28a252ba8a2a2212928c6b4c34541aa6188a9462b4eb64d372292fe4dda556c6fc6ad5f16166c6acb995b69c9b8604f9242404605611993041bf49cd3877abe39c891e71ab39c64d0fa3357c64d19a4369cdd1821471cf278a39a790cc54e4baad61f22d61de628a39f2c0821e768c54a449c69d0f3e57521734e24e3ac61abe31539904584ad8768c55d4c9879d8110126643d935acac8c1031c90da71ceb59ba2d651ced18221e62a731483e4c54456d (by decide +kernel)))
    (branch 173
    (replay 9 9 16 0x90c322ea33651d1514d17357c5b44dc485b75d59b0b9c16416baa8f0c83e440431476b6e14d49c8aa8e94aea69451ccd890ad6b6c672c89989484dd93405450a399b8652105b5ab0cda4e4dd9306a8c54a5b796451c8084a4c582c1aa315296dc2be4dd2919b3e593865750ba8cd95f64d6b0c53ec82c31c4055f1ce3560c112261cafa3ec99ba24262ad70ca7206aa024a5751295148652127319c1a186314315068d6c331f86e8c59051119b2fe3360c29aacdb265fd290af93724e28acd94719b6dcc51bf19b64cdba335b5750c52663ac6143ea8a8885d4a3831575222cd9b78fd21047d6b057922ba9118fc0afb263e61ced3b368096a15f64cc122222319ada3364441b61ec4389f66c88ada62a72272d2c5220d2beba88a844df3113146d393b49cd50835a7276ba847d9b16b1dad5a9a3561b724eb993b5d57f4841da3267db0a1aabf83550166435499b4a4555912141a11f8a5ad13b09d9877cd1f1873e627647d938a418e2bc93922baad6122694b595a20262a721a711357ccc8afa4e2262be4ee0d044d4d13acc82dc6a8ad2460d49d9b044c6988f93b3b491835b75d48a8cd8bab324540d32dc7cc69a76c2b6e9089d89dbe62b462a727c8568c544651 (by decide +kernel))
    (branch 125
    (replay 9 10 17 0x9bbe647e31456b26272354355595fc1babf9059a7276c9ac25cc48429e9c9da2424e44e4913328091514d121584c5115121202cc876a72569475ac28eb09393265ccbf8ad69428e15a3753308918a699993e4266cca422b2bf8cd86954d6fc06ac667cc1a15b05abe4ed9301a6a68ad7ccc38448949153745349493a29a7690115ac98244dd1aa20256b32df84a44a5f3604cca8eb5851cd55cd85014f10f272898489d6a3ae617328f0fa0b17314662abe24244462afea6b5607ca4f0e81f42b4629d69989c91144d4d1392223e43e437527139534874a69d72183b43e462a9a486ccca2f9ae6d38bf9272761290c544480888afed5844462a0d9d60b57c4e444c80b320c55348360b9d5a764c25244493a9a2223e4cc90e8afc6229a57e2979c2becc88fd5f2767c91164cdd66c4048891515f15a7588a8eb66c4a5934dc222d3906abe0d31291f275a8eb9832706a0b3e53b114a520eb5cca393b33236e51ccc9227c86e8c544436e1bf1ab05a3357cf98359b6143e4908146c99f29390113b028cf964d270a7b263ac93a0276849c8a9f25688a91108fa9a0c331d5f24e4459318112721ec99f2664dd0f90914a48086aa723ac24e948f91d629e9c9da2424e4ad0808a692212261d0f272484f9011f87d0f21f4852753599375ab20d0ed0f9a3347d4d4841ab19948643319b0287a2610fb321bf374914668fa4e1ab66449e1d0d518a1d656c1aa79f22be1ba41ad5a9e1732194528c43160d6ad4f3b422924518c661230e8c547d3909c98a94bce1222020fa7691524e0f2628dd9d5475ad75 (by decide +kernel))
    (replay 9 9 15 0x61435aa38c2b4e4ee0b16d1a727689843a8a449e3369ced07cac24321b719a72b684a4629470c54e6330f994418a5b4f90db1a63153990c314eb5357300f6629d6b98888c544d376ac1ba5cceb0808f90f93049c9110c55ccdb0db30a998738d320b5cc9b9d6d3844513119b0a93899b5636e4dc2526e8c549c1823ea2207cada24f1fc328a43165126ed59d6af8af9731f24dc29a7c9116153b64c354b983ad4d0b9a9a227149baba89c89cb268642262be99a7314ada29a14d5cca39ba24e09c8f9835a764d6d8cc9b82023759303bd936fd2744c64cb98244d51993054f3ac354a685ce1912729e3b6334a4d314d0cca9b28a3307c92182d1987c87cc66bac1a8a5330484dd44c44cd303c9ba759334458566c3548884456d7cc252a3b0e0dd244b08d51114a5930739a72245b4489ba315393321391d65a8c1088a5228ea698a2526648a8a68c1244dd6ac6140c130c73827dab3ad5f0c70a313e75b4eb6ae622a1d61733e720a59089b5628c758508eb64e193e414d0eb69d3922424e61915284ed182b687c8a79da13953d4d0ed16d3e41f4666515351303c90f272578a33ac53515314432b68cd86ae195b4f920b08fd18c16a6b561d657d736645b448c526eaea1131994cc75c1a14744c758964f392c914bce4484ccc7244dd1131b63acc54e44544e8c54445648a53928e60ada0c15b41b63056d3e4304305271271aa4a4a13b475851d131291120b52243c9f2454c30af3acc50898eb6ac79c66d274841d6a684f8af18e356444eb69c44d8728e0c736c758c31aa2262bc444c70a38a2444eb8a5e74e418e03db5663a9e4ec939221e736caf0c0a9a30e24ef38cca1e6a99b30cf9375758cd6b (by decide +kernel))))))
    (branch 262
    (replay 9 9 17 0x10d5144354710d56c4841934042fe9d9da3ecad87da66aca8a056c43a0644cc996a7c90105a9215345fd453b43e424eb5a026ab32c28244244c9a6647cf920230e0809111854f6dc4447c9016ac404888f979cc50809932723e47588090f1f21467593972c9da9e10f24e898808c11f23acf38f3a72a79375ac61c9b8cd8c38a7bce9cad6ad8b59bf0c9bce15b1ce4ec8fb26489f2c29da1225ad0d5d42ea15b2be899aa8080d53eda779c3ce6fd73326af85fc69caf8d395f86d9340cf9ab6435390df9934043ce6ac6fc665a719957cfb40539565a51cb0dd18aaf818a404909aaafab65fcb581f2ad86ea269c92ca290f944456d14a1b15b436af9cb64cbfa9e11164cc09395ade7086b0e20b2d694c521f25fca3be62521593b464cf9a1b2fe94cb23365fc4a5e78a545132c3228a2666e85a9330b51272266e9227c851d5b2d62b6416cd96b22521965990dca4228a80bf20d39cb53c86514ad60aa64c64cbfa52405bf12924e1f2758274758553e494ad65fd47604326448bf8cca2964dbf1932fe30e69cbf99396514a52a28bf9bf33637ec983c8dfb261f56b19930e40461d6b2fe21b2d6508790fac9ab6909aa28a66486d93193121202ccad65fcc10316192190a118aa2856cb518a5ae2979d29445851b905b4d549c9cc5211340411364c64d732b61136acad844d5f64d4f02250f24ef3ad6444d55b44848898a1bf09393744d9b0b9c7e8cd4714723f40c615275ac5cca396b18a9c9127683ce09153593614ed0226afbcecd8f3b264e844cadb0e3e6a3861c5cc9c8eb21eb58938c321e3ad9b2be8f99379cd5066d472be1e98a7cc3218e434101354c38f9436af8d59870c543d0d9375ae19018a6d8629853ec21a405bf3ad7313924e3ac89b960b521a315390c318544c2844ea4e3adb756c202af93764c3ec759934cc3ac7d90d0c9a3e284ed04487a144c55ae2979d295d675 (by decide +kernel))
    (replay 7 8 12 0x21b21b56c445f90f911556488b4a43211361c5ac6e55b7cd390b0a8a48461d151f243430e40cc997f21aa2c5225228a3c8948fa88856c2b6a785a8dd21a89b0e5ade74369ccea25221b5fc7e4999391d6b9b7e48229a2c2a397f79d031392b41612d52907d4e50d6961d (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1755 : Impossible (0x1000000000000000000000000000000000000004000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f73d5f6793cdf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 252
    (branch 176
    (replay 9 9 15 0x36e26647c1123751351cbf87ca6ec093b1131934dc1f2db9ba3a54f10f23e5fca79cf74c5fd0db0e17f4cc4854f0998fb51448447cbfa669d86dd2153c56464cf961c15a7ca6e50c3a15a26630e5a9f21872b46e9f624e48448472c818f92d51f11f0dd15aa7a2a7484350f566450cda264dcad975242076a8a454e930617528a454e994422a5d6411152ea486199d5470ac826656c89b0ea3983514baca2fa8226276535471f2435dd944202314909b75acbfc324328ac3a17528a454e914509395a8985b48995aba9f22b23269987c90143293820293c32a28c9a2b0e81ce8690f226a281f2a2ab61d228a7cadac3beae9b7218744c44d5b02b42b51f44d870dd1d2a7b3613b1d22265fcf92b533021b0ea260ad44ceb79c44dab17f3361dd2b51356c8753307c90d875476e423e206adb0e53c2b328a66061d1323e4cd0f7760b1291f23a63d0f91754343ba8f5753ec8f490928c3a99a8ee58568dd21d6e440559039ccda2aa7856a3e5642062029391311539c7d95adc8569014ece974da5 (by decide +kernel))
    (replay 9 10 18 0x34e8a9b70dba3ec1932a8e34a34e5ac2b54f39eb998774c29e30e3ac7d90356c4ec8fb2630ee78c3a8e7489994f34aba840d1587d94f82cc9a3e0fb32664b96a6841a7d91f0b54dced17329e19b53d932763265a9d22e661ccd8fb06993b3b5372856b03754d6dce5ab216b29ee78b594716b47c39c6a9b753da5018aa796b6dc875cf5b57315b15b72ca38b6ad622b69c6a94d2d68fb0ee9ca2030ab651c56c898fa15a1929f47d74d4d16b1ab2ea13b34c27669a26c3b4e76b722511212fe3565b4d6aea242a6c32905b90a2ab230eb6856545242a6ba6808a686285aca7a66f3869a8e5fc61c6e45fcc51baa786ea3eeeaea26651c16b53dab28e5fc81537455ad0c399b4341ad72cdcafe7d840d4f2767786e54d1b930e6aa262e666ce58cdaea35a7756b47c2261baa799235a284d29aa8a8628dd0dd5342846e4c53553356466c2d54705a96b47ca3a9a30e30e4cc5354f66cdd26e3ead68355cb69521057d1f1f6434b69aa26e22b9450d90ca2b29e8a67579c61c999475b57513b2e648a43423f0caeab58a79f62425648cd0d8c51f65fd754cc5d486b56a684ccd514d2d6fa8396b983257551cd2c0a8ab5a808ee8ba83555f29a2263328f85b54516d7d4c516d23e44ddd5d5b93e461c7d97519b30e7c8d5484484565b91b906e90d325a55d5150b69aa0afa2618a3552728ab594f1271a65141ced39aa0d309f3ac61cd51ceb58698819332266aabefaadaba8ac86484cc91356055350174d81 (by decide +kernel)))
    (branch 192
    (branch 250
    (replay 9 9 16 0x2da904b597524173c2be53e296b40889a6f990dbcecd9332d6102a29484ad77472ccd8e5a665adad1a739e5d4d69dab08cd95f3965acbf84ecb9bce2be5a8d69cf2ea2ea7c93a3ce6ace791177457c66d611ab3ceba9da2025d56b19b2d614f2d6ba8a2ab25fc29e5ad454ddab0f99e75d5473147746297f4cdb994406e9f2a287791f0ad44cd52241b91b930ea3a262da8f9f24e8222dcafe0ad5141f2a2a9a355130a320643ca2ada6284ec34d6b336d684444eccd96b30e314f95b51f0f903bebfb5aa39ba89ac2089891354266514d320619275834d5f39e8993b2283366ac2d418a898d59a6a290f5ac99ca213a21e629d6baada1ba36e6fc1bf3e4b59043365ac9d97f1b6b08c98156d17f19b53c9d9bf029a4ecd3904ad1b934e4ec4486e8ef94f2b24ede7904b506995a1a63acb551469ce794f2756b0d59f3904d39b70db1d65adcf16b82d730d50c9a664844897537444c089356290b593b49e41252f989d8448354898a56b79c69c94c161135adcf2d55f915ad405d3 (by decide +kernel))
    (branch 238
    (branch 176
    (replay 8 9 15 0x11323e4cc1f690a764dc9954742e3363365ac7d8c551c998c38cd92153c9b8888909da5ac7da8ef9c5230e35a35622ac9a6e51e053e623e56453ca385ae0b47dad1872fe23e30e4dd2151df391451c4cd9b2d63142223b54706a8569a689b365acfb0cd8cdb0e5ad1312124e45457d8728e7d88a9474ddf36e6190a79a58647cc7cc51e0b2192b28a822a6ea8e75b4b02ba60cda42a793307da429d88fa6e2eaa38ac97f72ce99b90a3a0b44c82d1f26e56457ca383b4fb14737462a9e4dc0d39960b05b8ed2243ec769a6f3a3e17f51c3744e8eb4dd751d318a26e79d1f6b59b19b30e222b58fb05d4ed22466c64d471d357c3b56b0a388a9213a6af96b82d872b51311f18abf8cd97f0ba95a2d64e8c551d376e45fda586603 (by decide +kernel))
    (branch 239
    (replay 9 11 19 0x2264ce0b0dd11182d730b9912b5861c2d46e91166c445bf0d5222b5a3e3364ec8889991157cdf88f9115acfb7cc112444fb034cf937488ae60eb30e8f850888b7e7dad70293716b1a5105893be690abedf866cb5b56049df341690abedfc0a23e23eb98b9a8e6e879c62888c0a7dafe40a192df9114dd750a38698c528e4cc64d1f6dc51cdbaeacd8d696b1f351c6b4f9a0b61c35a1f3416dbb36a78bab0e28a53479c47db730e6aabe1ad37eb985d5e71756dc3cedf9b71bf535f357cc3a8e7c8cd8b9a9a1996acdf85b8ad18a04f9ba5b84f95a16adf9da0b53751f66c6fc76b0eb581ba2d4374374d316aa6b7eccabe0a797382d990a6ae6d58324dfae61bf5355f7ccc381ba3b60b6640b714661cc90d33b45ab32f9ad6a3a42898d6861d4744c4ccd698a1ad0ba8df9aaa793322a35aa3be67c9113ed7f0d51422d664dbf040c7596a6dd5f2d68f8bf8b5a42445474de1910d0e74543562b4f920b30e6ac3b5e74ed75079df30cdb570583e476be6dfae6a688f856ba61037cd4d57c11e23341661d7531cf9187315471873e64356b11528e26635a354c52227d90d5fc3e6628d515a445376e42d6cc97f17307d9bf5cd391732dc9d816a2de0d6656b47c34a61d3945440a6fc9dae65ac4557f0f94dca10b996b40a40cc9089b7276839d3b11496a6d8eb40a72cdf850ad629e0b54ed8740a8aa7286829e4ccb590d4e4d6ae624e61c4ecb5a2abf9371371155fdb931559 (by decide +kernel))
    (replay 8 9 13 0x1ab1755fda51b910d565870acb0ecc830eacb323324346a95f30e5fda581448286d4f03e4fb28aba91157c6e5471591f6242898a39d6b5b9e08a9f6b68af8b58af9453ec3e46652161d4744c4544556d06eb4a242b98b99a540c51d876641153e46a9420d2a8e908999153245cccd9f26e86d881a421872be5ccdb3367c9113154553c2ea7c84ecf95b4432d2890ae63266dd0316d29a565876645cc2859b1ce53439c9098a2e60a136d871bf1031d6db987534c90a12426a9115151f029ac3ab2cc8a28a121a445a55fdf3 (by decide +kernel))))
    (replay 6 9 10 0x8c4af864a8a15a13329e5ac7d93a1f63cea780f43a95f44ca7ad656a8ad6834c7592114f514ad07d8ad5148c5210c93ac9d0d321e1f328a699f60fb5151327646285d333554d (by decide +kernel))))
    (branch 220
    (replay 9 9 18 0x14d3ea14d244434a104389f64c61cc9be66dc10e27d9373cfa95a1f4e914d2293b460c3321394858782ce7c06ad9059cf12922b02853456c0a908a683ecaf95a2be5ab5a80ba71892087690ea1aeeac21d243420644c6131418a868768c3c3ab081f5114de031b739e694694db9cf30ee990e90eb0e4dddd06fc57dcf1ec648c39cf34aefa1a0613acb5844c40c879b613e75a9e04f8c2758d35acc3ba61bf56c8756b73cad0fa0fa62a22faca2a280a116a9ca1a1aa2425149d536310b09da314868e97745fc2d4629dd17534a76ca2faab228a4e4998ba893915266cc8998d30f949c758a39d340c2b46a8ed09395a7c8c944d871751992d674c62c328793710f0f949c272c3a3e454fb7cc57cc39751371f635673ce71a73565ac44c7d83ed4723e81b3629e49c18e898748c534c945031f63ad473e5878760303548a9f6508585152b418e2bc8a857a8a3e4613140c2a2818e73c61514c522a74a220fa0faba9149751b722b5d64158437e24ec390f1cf3ce99ac21bf26661d614e43ce20643db716b10da4e4ccdb61d61516517d56d (by decide +kernel))
    (replay 9 10 17 0x1121847d8a39735acdd0fa10357c40d1f10351cb53a620b77d6d0206ba881ad673d473b45341da819420c91b6b99830db1d673d9b0db1d6c398a2062243366e98a37e61c61ce78cd9cf40d472d423e34aa7a061b730e73caf13e899da748508c533660c2d453c93937285750c19f33b440cc553433660d151a739e4489f0d39cf2bced063abe326c39cf2d473cc189f314e93ec4e413e40ca396a74857ccdab6115374769f64dca15ae0d07dae60af3ed83061d3936f06ad674c5ac36e6d96b5cc1b67d8af86e8534db47d873e476ab62d61822bced4dca10dd30e4dc7d9cb1ce07395ea7937284c556447cb594f1a77cce79871a739eb9adb2883144dd0d5141f369ca79cf30e24e1cf31d4f1a74ed734856d04f9a52063148687d5143a6908568c913e308815a739e62869d211bf0eb27c610fa039d211f6d395e0738553254f28c1731a44387a34e66caf8aa2e661d3b31ca14556d3a51120513bbe679cc3cfa87443645088b7e8150588a91f1474cc37f0cb0e1058eb18736d1f1874cce5c3290c8a11161c47e450c523e23e909030e736e99b570e90c933482faada18734b0187d8bf9d221736d058c94364556561 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block832 : Impossible (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212) ||| (1 <<< 224) ||| (1 <<< 242)) :=
  (branch 200
    (branch 238
    (branch 257
    (branch 134
    (replay 7 7 13 0xb684ea4e252818e884ccdfac25fc74bf28a80c35ac081ab6a395e30d87875b90ed22a315d14e41228a8e90ad97f2d640c94bce2842fe356afbce62a72ac84a48153379c5849d07c9152064e894911186161274619f299afe2229bb0213b7e44a4584f9605a5 (by decide +kernel))
    (branch 116
    (replay 9 9 20 0x4848a9a51110ed2224ddb95d54f050b561423e5cf37e39e6fc6fc9f0e7a063567dabec3818e0ed0ed64cc73ec7587692940c870a14e55f0ada4e61c0f2568c53ec49d292225787d9112524fb4e2be37e4f9ce40a6fc2846fc142b5c8a81abe199129222dfa4e2723324e494b7e81857db9222bab36f38e796b1bf25173d390c3b9e1394a56b13916b30f28b4e81911062b724457551c3e4629a7039dcb34e9494233212766445462cb2d3893a171271ce445f964d9b0948e79a73e431473cd396b40c60ce78b9889b0ed39f2dca721396e488aeaf3a9e1821cf2bc69c185cf3ad8720507d98e304454cc8c140c33286d272221116650330c75b7ec9831511050a2a1bf30e73d4740db95d5375b42da2dad3853de74a5390df95f0dfb4e0c16fd6b49c0f922328b4e24e3ac18a5aa06b5a9e05aa9e39da707ca9edf840aadb4e5ac15e3ac2852769d4f66d21064c8966d370af8dc9ce51d6b4cd6d664d286fc6fc88ad651de715b0629f24454769c3263263ac88ad6f3879cc569d4f26ebac1a0ed18a4f8639331d648a6fc5ac508c54a42842844f9611f5a540d5f0a102d5a70b55aced2522063e4c579d4f0509da4e48a9035fd59 (by decide +kernel))
    (branch 125
    (replay 9 8 18 0x9c8d50664a15b51109c86a9da33230e8a98111511543d752756d09c9751e42723321d631d870db64d155b431c31db95d475199187454d286653b055454dcaea6049d2b4f908a9d14e41429c8dcaea604f9181444c506040d3a8e60d8179d4f4e44e4061bce87a9e0c9831c16df9cb53c18e34c579ab53d9b45421e76b0630e15449cc38ed12730e4ec8a0ed1563d51d815844541ab0c774d5f4548188156143c7e502902c1aadb4e09d1d12451561c1ab8149cab6f38d59872722768a8f390eb0edc8c3c1a3e673c5cde712705cde777d0f374c3b02181374c3a06a38375ab08ab56c388a90309cb326e48191543da71ab22a7e45cce78ed30e2758141a1a77ccd588749161c8750db9edc8df81549d13e21d30e0c7155f33f25690ed39cf40d4713908353943da71391396e5068b998720d69d8151de753d753e41871873b51e89d98381461c4ed9339660e190ed08789b9d33ada78159b604f906fc69cf3a9e76b0204fad66295f15b26ecdc1a0fca0d093ab702b4e79d9b0e59cf30ed59e70c99732dc64e0d69d4f3e5750af94f3e462818666cb53067c8c5219584ed05ae0553c8aa0d20d315d14e52122408751d610cd9ab3a6af8b596151c1931a6dfa2a1158652c8f94854f111147336b096b4dc15f4e54f16151ccd96b79c74d332b46281cb57d392225089c89c9f2568b58afb9e4e4cc89cbce6a85ace58f39cf6e5611cf34e79d3922262ada18a1f23b4d2818aafada64c18ab6ad6f3a7306a520893e46e8768f39a53741291f2f3a9e39e12953da727cc54e559 (by decide +kernel))
    (replay 8 9 16 0x2222be664c3a52073b26a384848ab2673c43c8a9035d55f19310322ae79994dc6048795f4cc2da6d8d3ab660c39c4ccdb57d873e45b451cad8afa2ac3860481515584326ad96109486aa2ac99cf34aaf8afaea5685d48893a4546a8a3b560756acad8adb062ea484695831214555f2b5872667c94203e54f06106128587454c09aa0a389f6ace797f39c745870eb53c0a38f61d56d2b2c386ac6e4d59423a8c08f2a79f29c87ca222be53c1a753dab28e76869d8705b5b961d5f1ab20569d4f3e488aea1da0c15acb08b0b0e22628e4ec3554f34c51ce7044a1e39cc30773ad9348414773cbf9591212525644a49f69d8740c18640d61103444b583d89f1b639e6186acdc9d1584eb61d1501d6b0b0e7c827628e7591569d8740c88b02222baa6e628c3851dd141ab5851c875870c55add14e4332a3a0d1392ea585873e4584315395640eb43c81aea4e4ac86accd983604272d59a740cf953cdd (by decide +kernel)))))
    (branch 233
    (branch 195
    (replay 9 8 18 0x1ba0b50eaad8568dd5d4f90f94542423e4ad09460510ca314560b1291230e87cbf2d5ac215a15a8aa0d6151311111137296529028e8981d444c168f9b63ece58df9a786d273e473cfc87c9298346e4fcc3681830c75a3e4a52104447cc1685e192193eadca2a0dcc7e34e5851f7cc8146e64120b39f0c902c8aef847c7da1d6e61b0dca4e1f6af8915a747d02c2e9c81d705922c2e8f873d2708a9392e613a245273e47e51169e1b10f23e4dcd39f923f43a86df50fb1f5074a2275a2b05b72ccada08aada7d8454a11152450d04851351c9b8b691357cad0d32e63ea416afa2642e2c25ce0b30c89086a7244411311336e0b1f38350ba1b69c39e32677e0b3ed0d90d98644d5f20d43202be195cd4d9156b044ce718705a1772d293142427d86185cc738c37453947c834fa857d9315f5fcb5c32949ba30a77c5ccef8af1df245f32fe73c2be898fb0a3a263ed610c377c51d7316160e0b028f05c7e0af22a8f97f85c77d1310d16d21a3751f22648b4e3beafb562e6093a3e6d8fb51caf93302bd933ed831df39e40a05122434c757e4faac20dd10f2064ccad18a6d86e8c534c57abe89877cb9b7e226af85860b60cc30b9ada44c30cafa1a1f62192e66d8c19f630d1f3744349451ea26569230d86ac82ddf51c39c5fd5f2b457cc510d893c165fc9d15f089bf22270591f9f95fd472241f91457f314fb0fc8284519b611261c16b68449aa23f7cc1227d9331870593a29a1e436c75186274c547c86b967c8888448a39a739e628b59ba948448a39331474dcad056b4e29ac1875314f93ad810898af9861d5391731f543a949ba16d2244e90d06186d8c34e51f3741d48a84cdab4e4c53e434e73c868738629f221a73cc347d3934a1058c347c5cd7f85d153a559 (by decide +kernel))
    (branch 252
    (replay 9 8 16 0x15b0b0a8edf8d5222564314569210a389147d270d3aeae7856da72beef8c987d89ba1e15b23e4ed9348482cbf88a86e8d547d9349d4d0fb16d51c15a3752756c82cc9a3eba885d6d0fb1f31d640d1f604d28c0b9e086d3b42ec99cf2b486a2a1cf51c2b5150b693b16d40cdd47d755cc4368990da762263ed811471934ec604e78c0c163030da26ba8adb4a08964c86a3e11219351c9b95a7583547d9422b486a2a1124346e8cc95a1aa1aa4490d15b3742263267d937454c195b0da4eb0b7e21a3145cce7922b4e5fcad4ccf90e728e49c23e23e86dcf3be0ad5b5bf64d2104ddcf3be2da5cda764c4ed0b8a115923e77d931932b232621ab9a76e78759df047c9f64dcf27688ad628e19351dcf15969cbfa6611f26f0d85b51177c47c9b95910d26e9dae6217416b6856a76ccb7e8a8a396b0b5a2a314dcb9e39e1b9454455114dc64cb0a4edf80a11228a848a3e7d9f2445a72051df1b9222b0b7e9daea694e9 (by decide +kernel))
    (branch 262
    (replay 8 8 16 0x47c94b0a3be1df3ed5f08895e8fad62e617347da7094a662595b51f77e050908a3a3e1115fd132595b5df6ad3900fb47d5f0a69f6938d3a1ec98534fb4cc51ceb4a44355904e55f0a69115b51f64c535333e444c6fd270eb1113ed471a74cc355030fb0c9a4e3ecf92221473e4889d61391d63e6054849986aa068f8909111212062b4f90ad3ad371291f2444819335fdf36043e4948e90dd1d2acb4a093bbe47c9055b2da2da1a737e9396d56e053e43be9b888b4e7486fca39cb2d669e594a575 (by decide +kernel))
    (branch 172
    (replay 6 7 14 0x39c276af8c30ea9c82e69ca526e8454cc8cc8694d5abe8aac22be2da8fa725090d0939030c719930d3947cdd18a7c8c105fc62a4e0758e75adab39e8f95f075a3eb9a722be1ba1f51f694e90939ba1a71035ce173a533 (by decide +kernel))
    (replay 9 9 18 0x6e4ef844424e8f9112065cdbf8654715f2e62be5ad1f1f6d383be938619d6b5877c86dbf1d70caea9b813922287a8e21e4827587590f1114554747c43c75a6ecc8efa66fa81f2e7a8e2429b83ed270a392747c43c93a22dfb3302824ead9370b98fb49c1824fa6e0b53ac9b8fb47c87ad6cc817377d47665330dfb322226fd9305cd991131d688a8e99c0b0b847c5ccfb6e42424a488ad610f23e9c875a4eb9849c88b7e22a3be939115acbfb0acc837293bbe3721f686c889276fc6e55f44c1d6a384a43ec6e9f2445852c25cdbf47c44c93894a66bf85ad1f0ad3ecb084cc88a7649c75ae6d38628ad1d69baea2e625244475ad64323e533694222c98518fb2c2938938eb4dc64c9bae623e4dcb993369c26643c93893a7288afe2523262768a864d9949c664909156ac999f22723ad1177e052413322763ac665272412440eb5acc547c6e481520b56585134e5f5744056a5289abe73c2e6938b582d6376754a47c922a227da8eef8454df9210dd18a75a8e19351c60ccd9ba5cd0307da8e29a5cd0385d1f0949115ac374374569f2998444915273ec915330224f92226955f40e175fc48464cb9a063ac5cc49c5cd031d6569f29b81d68fa4221a2be51cc546228e26e51d151731ba9385347d11226e5688898a29a41685d473750f1374861909d99b24569d0b886d0fa593744461751cfb4cc46243c93ae64dc315473ad2909ba262229d8eb24e24e26ec1887abe7d866c57d934dd0b98624e08713a6e83c98a2e6568569227d8904dd18a85cc31d6a388685844ec326e8d3875a8e6285cd4d2b5333e60514726628eb58b587ca66bf88652920b1f386c374568c54ccf957c3e6584f90d391fb9eb598a19b1d64ecb996b1869c886d9b2e630c9d9f22e63ac9056b4a4dd47c3ac5846a882d2093a3acad3e5377d581 (by decide +kernel))))))
    (block1682)))
    (branch 250
    (branch 257
    (replay 9 8 16 0x2d6b6c523f26acc197f1873e6b5ccadc84cd5f356272d3ba241a514905850cd94736ebaada3f239e24573c73e054856d0ed2521da6eab216a60c16abf9016fc864865cf81417351cbfb7e39e64c44d390e7ab6bfb0f1488889d84ed7351c43288ab660dcf945456b47e4a28ac8df99319334e758c98c98d35fd87515ad14719320569db75b45b45b5750eb1452ea72c454dc9d61d6b5adaa38d68432dcadaa38ac9028568a12230c9215b4ba9456dd5b73d371452b2d29d213913910293a7cad62263e5610f91d69b84cd6126eac8ad91107784e9a69d8eb4041d288a66a2b5a39e3065cc9ad5b0c9abe43d336dc6e58712739e15f44c759cf5ac6e50db0ed38c384e499abedb8445ad1b730edca8a1cf4048a90d9cf5ac6e50db0ed39de32661c6e5152b218a274f94dd6d0ada4e15b49d01222222222d3b0e33273c455871ce43d6b1391a71030d5405875d4445458a45ad3709489b9149cf4ed010d52b23e56b222c0816aad888a6e24e43c3a5375ac26e69d118156d2b2cc8bf9a72be112b5a722220a39738a460a023326dce90ad93a88b7e0809d6749114dd456b64574c3e4452dc8c12050e71b930d4709f37e57c3ad474cd115b4a28c18dc9996fc8a5b72514fac3ab237e5fcdb915145564245148db96b9044ec69cc39b757cbfc0a9cba21b94540dc92227cc70912dc618bf89134c608eb0608916e4ac8eb61ce951430e769295d537061caf8ed515396950d (by decide +kernel))
    (branch 233
    (branch 195
    (replay 9 9 18 0x5165126e1d2938948e92024dceb08a9b64dc454699de10156d45129202ac83a47d0455732d68798a2b64dcad1812b2809d71f89c824e6d86087922a7593e0db49c898eb39c61a8a8682d72791186c3ac888759133e63321b0fca29482efc670688f9131ce3bce7844da730626577cb98995df39c779155ac5ac30456a2275a1e39e39eef8ef8ef57cf98ac604ba8938c09a6302619131d6a29154dc454a29a72e628a16a1a6a299949c2e673cc34e49051556c6644447cb022518753924143a8aad620b30622ab5a1e75c7eb6834a89c3a45415940ddf0e7186938242b58adac26186ea061271df30d5b15b72cd347c2b462a6e08093939c834f93724455b2b21218a4dc91157c272b68434e72222da7c9a6b587e5cb0fcb72868569f2375611212521aa5ac5ba0237215b068dc975244f90dd15a2063ea22c2a2628e0ad3564456b1ab51d131750dd5ac28c4f83ea22c296147c2b4b0a6e75c664822c30e8889292031486e43e46e8ad49c88a2615f26615a88a260ad44c51c949de93b0b058514acafeb99148d31733bc739591b90489f2c2a262420449aa315392b24062937220240a1ce3e61d6e5610dcc0a2524062910120d3e6410949de372808905b93e60b614416e58e5b4eb9a4e28a1f428a80856a72454794455b0c30af30215a9ca221a56144a49ca22898ef8252c29de482244f916d405cb0808ef6e5f30b9c3acca4e0f9c3adca2ab584885ba022b487599129444eb8fdd1 (by decide +kernel))
    (branch 181
    (replay 9 8 15 0x8a83bc80b0a21e3ac3be878eb4049b88ad0fb327795a0e71a643d01073894a1e8f9d624e0d369ceb3bcc5604ac88a89cab28689b9a7241452ef90cb9e3e4df90cb3210584de3f73e19665151ab39e0809f2af90f08947de74e44ec4550f186332146b09ce0d3a1e49d0110f3bcd509d44416123f904e7a4e4e88986d8c347de73e4454758f94dd815b41ba7c8f3a72181273208355012421ab2d4738d54e6295b443c99890a6e5649d8909113ac0c5133275115b41f29b9113ad810759058eb69c43c3146ea3e3ade78fd39114a410dc9cb39c905289f23ade710d8e59998fcd31d6d3ada93ae61398a481444c4a27c8eb47c3ad377cd8158425208f9ba3ad274041a644cb6c0a7c85687d18a88b021b937e2da47de73e488aea482ccb0ae8851cb09df4e4904102a4ed3ae722b32023e6e91121b14bbe2dad5a7306821e6a8224c29aa1aa375614e4ac84cb1fc82cca024442da5848910126e568332938cca3f029ba09bac25a87931413324f22a518144052890fa672093a7c8ef91890589bb9f0cc7e06a8dd18b3a83561f7ce3f90515605ad0938eb229584c2ba215a1153326151f1833327ccef3743bc3324a4dd47c9b9d6c0847cdd565a5 (by decide +kernel))
    (branch 153
    (replay 8 9 14 0x585b902c29cb26b683bd011f24e4b0b02d683a27c8e9222c99cf04ec88b26df9cf5843e6df9cf5cc3ce6ac8a5a587c5b5cf77d4710f088a8a86d5f09d90dabec9bbe23d4530d8759994531f83e4888eb3963a26653b8fe0b19921a182a29271bf3ac6e4d29994ee1f39eb984526ea1b44c86ce71b94523330d93b43c2daad888a763ac30c698eb3964ed271271bf3ac4e4d2a7686ae618636c3adbf27641690514b968fac2db887d15bbe069c527e55b0fc9ce34d115841f25d60d1df6e436c374568c53e5811d128a1f2c0a221857e64557c60490573012234d85534b09f2405f910121a1730c51bac0874973516754a4604db8ad18110e9c8e9446298fda71011132c28784053b5cc74844c9da026648888987799b604a2a526e844513101222c0888a8a3a2222c08375813a2dba76698c319920b436fc9058af8b0c7ef9b021f369e3d3e57f (by decide +kernel))
    (replay 9 9 17 0x12726e24efc86e90d9471034dd6d1833ac2be938ac9f95fd3b07e4b6aea5fd2756df30af93760c43a7e44862986cbaab61f999cadafedb873c88ab639e2da222e8a8e07c8a2a5248480a1b34a87be612920244545242222e88e8911694c0c1673d5f44c57c5657f0ef2ff1fa1b0779ce2fe444baa1e4525d4909d134a2da405811814455f82d3b0bf8b6840488b03208c9ca2dcc7e03e63f4a45b51f57cc181b735abe6955b11f869b968f91f9de9dc1615f15b2bf35c7e0f936c47ceb075c52f9a31057d8182d1334b33c363363bc396afa261123bd3b04a2dcc7ec9ab647ebf856cbf91136c7591386c2be8996d1d637253488ab61f23bc3ac779114053b82dd149d851270f9a029d847cc1a4e4dceb0a293912923e444eb0888af890ab6dba263ac2b675a4e1b749d3b4062974424e6955b27660c51caf94d0a6a3e36e4546dceb4446e4f99cb49d5b30621a9dc161a60bfbe687834d5b6dd132762b64dceb1831a72221a630d4d56c9d844c8fa9a4dc56c9d937462d39d693c36fcac210f21d3f2a289bab228abfa1f6dc51c64d371455fdf339e0dc9ad25229ac0c7ea38d2886d1f6de1f1f369c2b71fb9e3e61a68fc5361f6dcba9cf4dceb0c98eb1b711164e3f1f34527e66786c5d421a878d31d6dbc3e73c8fcc0844443d0122a5fe1b12128b0fb6e73e454ed73 (by decide +kernel)))))
    (branch 268
    (replay 9 8 15 0x62a8a1833e58121f39e39ee5ab20c9c2f1483e4dbb070f8629cb1f24e444430e60d0b96a1cb79cc193a1e4f9605cf9143021399459316b18721ec19472b6e7b971f84548f90f2221d24453781460e1f16d272072d930c560e3f4a41f44e8dd445810889f927572d931f9222bfa8b1488a56d1932fe0e5a3ef3ad64dd810154d560422aad96b145326e58ada7688bf332c36122a66a68b98585472fead9832d69152122a5d46649c886c9b9bf5ac79cdbc7ebac1a1ab3366dd7511173d450c2843dad03ca8e61c4550f5348898ab597507cb060f922262ca28cdcf09154721e4dd6b452022287a9a4dd6b1e730e0f95aceb51cc198b32c361755ccc39cf0ba834c51ceb5d4c579d6b03e56b315838fd8121f19b24126ead98373c6ac9989c90f26eb59458a426e6ad1521d4e45ae2914d1d24448fd39187241604875393e45ac9c8f922287b9f3a8c1915c3e1f926e3024e5e78ad6b1cf0c0a6e3f2c38889871117cd0f1158eb1aac0bceb5c662175ae6303e48890f4dcc38c3887a6ef983547c9114ee4dd8179d6b86e655b5b9 (by decide +kernel))
    (replay 9 8 16 0x86d1e8dc816b79e3f4a4275112b2c084a5ad37260d450808c0945224d52da1ad4a4dd16d3b45b4c51ad39e5150d4e42d6e885fd45564436e8a7216b08956d3905ccafa72c982bec99734e55b6dc3e664cb509cb2613764cb58c56052909cb6e3a55966c13acd8cd96b60466cb595b15b2d6868a118a9ca231fc0a28a1ba435391d227272cc18e9565a58a487c81481451cbf98a0dfa9a4cc4cef3ad6444bfc2edc85b4d51da2da62a72c08db8c52054e46fc35ac3a725fd45566293f3228a2816a18ab597f3558103146fcad514e9445f9205023e9395b27657e0d815751751225ac6290296b4353974437e0e9182dfafe6042be4ecdd21a21a76a7272c18a6aa2ad68df9ab39660c5cc9c91539674b4aac81daaca72466455810cdb7e1733a4e7b56272c18c39f31bf222d59cf56d450fc94587506aea22a3f2ba8455bf306a2a1adcca23024448a486a721275adb914d272d28cc914a721ad4e41a63ac9993a88b021818a4c1a2b6de3f04e58316b7ce0d0cdada45685d452176051482d5811732b64ccac8c99334454587c8a42b61f4e5ad9142b46291515b4e4454f90b58c516b435397444545cd451198c39373ce74aea16b302f99834e41d256df33068cd458344e4bfc2e2723ceba945435b91812722fe61cc08434dc9da9c9cb1bf2fe8ab5a39635672ce96955994641 (by decide +kernel)))))
    (branch 232
    (branch 257
    (branch 258
    (replay 9 10 17 0x1011271336dd590cca4e7c9110b5b322be4ecb5ab215f66490ab6d28b097319b27251d7518a24e43c18a18aad9f62e61228991509122a43d4f285755ac9b8314314f95d53b04cd4f19b36e9daea2d65fd59614ed0d503329dab66a874c6656b49c19974d274ec768b5a66609155641da51d6b10174c4544553b56d39031457dd36056b16b0c730eada72584f915b1391f23ac7db4e88b5a11556434e7cc2b6f9ad621e39c9d8db82b66dbe62b64cc9db6e47abee99ba16b57cc122a36e69c4ec73982628db98728e31428ee7893b7e778b585a9ce1271de6ad3b28ef98c569ced4e466424eaf9ab076b3651cdba76ba8618a30c30c75d53b454f911513a3049b92739e28e31c75a1f6dc3e4454a113a07d4e4c107d1f262abe2b622a5089d0e730462b4e88ada17f1cf3bea39870efa8e6fc4557f74c31c31cef24e28ee79df10f0a339d7f30eb58a38b98e72fead849ca32660d544cc715b39c75ad60d2ab61dab68b98c526643c75ad71498216d0fa60a22d3815e2d6489ba2d675c520af0c54ecef0c53acc107d0ad3ad1157d3902a82aa2a5089d3e46048a8c091535431c6a8b993b1ad30c5cceb2d48a87587d0b716a9d9da315395650d (by decide +kernel))
    (replay 8 9 16 0x1f90e9c32d28b09212224e4354888dca722224e5e761c13956ce9b0e5fc5649ca9e2b24e5330939875653b2be272272acad644437e45476a7286b4b0e84e5f313908898a4345fca79dac0bce22228a4e4ed08691151448486a72ad843547139222ad8ad888a8e4356b79d870a39aa444182aca8a0a2ab63e624ef3a026ab32c2819944d5f17335602aae66abcea78df9d3089abe53de75ac74c6d93b2fe57cb59114cc2725fc7cd6b0d5089abe49d6b6650156cdd1393b43b50d6944347c829e2d693b7e2d6a38c522431486a7237e61c90469cd5ad6a7881a8e7c9da21a4447c8077a4e2bcfb56c5b43e5131d6b99870fb0f92854f0d30af3ec64cd5a263ad3769c2bca390d26ecd8868df9473ec6e47ca263729b89c8f91393143e4a153d6b3b5e75d60d (by decide +kernel)))
    (block1718))
    (branch 252
    (replay 9 9 20 0x484a28484a2b0ee991503e52724214561dd353619080a4e15a0fb2d4f921a2026ab021d26052112110d34e74a8a10d48a29a9149bc320c1226756ac43ea393ab36f392289b8fb051a8e16b1aab6a02434914ad56df36fc03d29adf97f14d1d420618687b7e6a91218a39603ac61a3e3ed9b5acb9862a66f393a7cb02ba84e8f9027527404d5080987355210ad9133554506fce58eb4047cad610f3543543556d3e581030cf91473ad811a74ec1aa809111e73e486a4e1d2444604939453543a4eb16d3e5870f916d19351415ac094526e75a02dfae60eb27644c274f3a4e7c83e490a3e15f44c93a026a90d0e916d07544cf961d855d5d38344344ec242404879113154508f9210ef49c9d9d22c21f639d451132766aa022760ad245273e5851272ea6043a460a8a2ea53515435d381428a3025148a9aa53490b7228a374604a29a53264491ea2a0c55148aa9a34a4544556b0bfa8a454c53055923d09999b37456c0a47a814c50b582b5bf8158134a1bf60515354f908fa4e40a5b52105698a40415b1d672cb9a4e16a305bf0c516a9da0224e1276fd1327637e6985a9d629e818448ed0939031f4c53ec9f15ad381122b6b996a30481ab2bf830444ab2c9a8a45416a4cc6fd930faac97f694e90e909d04eada13aad9ba2b4514b689d43479064d211bf16a3965ccc193320630672d93315453a47d44428adc8314791ba454448a29153055923d0c58146050d3e44848a9a50bf97334e60c9db9e0bfabe60c9db9e7689d9833144484dd936e5453a464c182808c522aa2a3d04ec27d73514e90a2a8e868d388aa6e073cad454e95155b8151180dad (by decide +kernel))
    (replay 8 11 13 0x11fbe62021458a4c50f9113276809aac282027d9aa1f60939f66aa0244573080911315616b44528c54d2295842262be7d9332d64ec354eb8a5854341de808b984ea31614749156b4614614b09393141421e58518a454d51853a50d564302d68698eb0314fb30e6a843cd513a80ab23ce6dcc38c512711144c44cf908f933244eb6050d0274569f66fd010dfa7286831456a9a434749ce44449cc38628ad13a7d9aaa2b0b0687cc5849c8ad8c54445cc56d3915b6dc3ac6dc88ab651d373a54507493956426e748afa7226e73d11515d36b428a888a2aea28ae785157514573d3709cab20e922230629515e743603 (by decide +kernel))))))
    (branch 194
    (branch 232
    (branch 233
    (branch 250
    (replay 8 9 16 0x34a0ee99b4ccdd15a4446290160466c56c6fd1364c80880b0e202a284444459b2fec09b78140939b73e43bcb98eb27680b4f02ada9084cc10f47d3b2d63ad6d7cc326a38ef11324e40c75a3e2da809332d6cd8e588f9730db1d68086d95ab69dd61cf38ad9732be1aa27462ad6db87c9132c224e2062e657c73a1b49d6d405f95d411f77414633681a3eb6889ac20c93151114d2da80aeadc8bf8758ef226a687cbba0a11de48499b26b68939454345fcc50c0933814d286e56d29ac38dc83550d1cb1aab6abe4ed2740559 (by decide +kernel))
    (replay 9 9 17 0xc39dd224628dfa02c08a68a7b263ce77d6b14d61c66c5356d0d529a80be614f23e1f653c8fb0236e69d6d7cc0f996a8f9f2c3bba908f99f945417f4cc6fd27064ac24441b6b6a02c38d3880a8a0b5404628d395a93abec084541873e51f5b4374a69872e630e5cd6d49da74860516b1e753cf98eec5218a22949cf3ad6147452a2b265ce056b428b1484557f29a22b1eb0222a2fe1aa8694d606052e629a29a2d63aca2a1b029dd16d29a80828460c1a8ab0eac869df320b61c61cb68c3a9b028ee861c99c0aa6ab206aa42445f3075ad62da9d95982c5b4d386aab302ae6ccc6235a5648885aca6ab2089a666a8b5a22f9a0211335453435ab59aa808d6a220d529a80ab2a2844c2da50a3e226266bf86d8a3206206a3ada629f24440998eb60493b7e0eb1111f6dbad63262d62d67795b1f63ad276fe3f7cc18136e878c15b5e7089a663ac3ed931a70e70890c10d53e55f29e69bce64c75a4efca02ba81f6809117cc0d31273bc24ec99f653c1f22d6779031f65087d8eb32488b0f1fbe6ba8babf28a8ac837e4cd137cc2c289a8a16d16d47c64d130b6b4ea7be66dd7503264e9423147e45ce0b2b54f6643e682d6d036d2782c75a3e1612b51361cf908f861d330a78af5d4c53ec6655b0ad44df344430e5aca78ac9613ec6dc6dcfb3322b2c3ab6192304b0a26f98babf28abbadc87cd0d8c39472e7058dbad635451ccd8db8c15ac6a86d8eb4363554d815210ba9ba28a8fa2240410353c9d9ba2c2898b09d6355069028d547a0fb30e898818eb53c8699210d3260d5d4405ad03549dc0a80828c57a020775131466ead66097583559455a5 (by decide +kernel)))
    (branch 172
    (replay 9 10 19 0x36e30e695cb1371bab59028938868dd3ad9b0939b766d45093b36336dbaea175093a9b02b360a11823366ec1a1921ba60bbab5b32060b263727d5035143263ac44c759b949e0d19324e3adf55d45d4c98c9b4a1936963d0c9b4b02b3280b7e19b2765ce051dd6e466df51730b9c0acd9f51f53badc90351447cbf8206cd8eeae66ea4e4065acee8ee8eea1a33619336cc11a528ced19310d28e0549ca10df86aa4edc864dbf6951e8355a58150166466c3ec9d942192629cb202694ee866cb58eb5cc1ba7d901696054855b1cb0dd66c8096b0ed0ccb7e79d010a166d75101694664e586e8664dd49d9b15b0cc9bacdb6e142405a5814fa86dcb59baee8dc902902abe5adb70dbc0acd8325b7202202775b9664c519b0a1694244eeb7237466c1bacd8e5b32509211a5118918c0ad39a5372509da122628dca02a68dcac237e3320808c5187225131d61424052781428480c1aba9cf66c5d46660572c1994060d17330e6641ba1121549f0a10fa20b5cce5912878a6a0318b0302b4e202dc880b4a6a9f69986dcba8ba9cb61c1463eca11994041f6f9afe1ba60877864a1abab7f06835444d1f06a9f65088986a9d628c50a1acd82665d60d66c5d53b56c6b5cb19320d1610d6b966a9f6adb4b028628dd1825846e57f77515 (by decide +kernel))
    (branch 204
    (replay 9 10 15 0xa396a15f32457cb56fc41664c24e4559b7cc47c4cc4cd9b7cca16fcef0f38c551c6e49d99b4cd7f1b918a37e898cd9ba19b3751f77423e16a99a2628eb9851c99b366ec0a28e22a9b8b9a3e372a7815e51d031465ac5fd333148ac1a1a656c8f8adb262e6939151a724e455331150dd4cda581511010f6dc7581a61e9da93bceb58435e74cc226f38938eb22626e0aa7dad6f9b7e076a4e3ac89b7ed2c1a075a8e226436998649d6af8a3b96d2c0a8082feaf8cda9a4564ca9655b5ae1913e8e581272bd5b1de4dca14ec23e50937276ba9db18b7e0999b6a784ccb9a9ecd88fad6103028c695cced093a06b5a3e1736dc61cb5888ae6a28dba764365ad27088ae62225353b17327649d6b7ccfb56c2d68f834d113e6ad89da8e0b99a6b59da9b820644d9b2d68f8b983e73e8b544c6dd069bab5a8e2e63367d882dbf44c7e506ad613b226df88f8835b73ed6b7cd5b11f0b50b551d131f910330f0588f86ea062d6c388193b23161cfb7cd5b5348977405aa3e89844c4dc5d5134edbf28e5fdf308897566c534ba9cb3ec4457f4cc29a5ac534b58a69f69d89992744432488afef9ab60b7222b5888afe26609dab67d93382c444a7893a8e22299be6d3ae718c0a1016fd1586aab62fe0a16fd753b4a6856ccd856cdb15b276519da1372e666d752260d43626e4fa86c50ab62b653cc91ba1daa689ba227dbba0dd5cc37475ab63965cc86c82d7356cfb19b28e99911044a660dd3e67dab6a68808a69114cc5355b5fe0569521 (by decide +kernel))
    (replay 9 11 20 0x1ad86407c9113ed47161242445335d4604909756dc302f98b0bf28abba2fe1ba2b56b10126647c336b59da4348abe63ce4357518708897f605f322917f2841228995a1b724e47d9b37575775bf033657d276fc29a29a80864ac2445a74cd81032488a8e044a263759b2020998eb24ef9b4ea3843c75a8e11349c759330c72666eb368f90d6fd8115b05cd271d6d390d51c8fb6e0c944cbf9370cda8e4ce0d4557512716129a47db70b0be62ea444bfc1a8a8ad8c0a6647cdb91512708f8a69110f91d64459b4ccfb60447d157cda74842fea3b5b02c6245237ec08a38fc8fcc363f222299b36b0aea2fe2b65fc1f3604dbc36d3c0a36e47ddd485f517f694774584888b0911086ad649d016fc29a809113ea774202a698a99b0269423e455f310d13328e482454fb7ccf3a2628e3ce99afe2661736dcf3866cd30699f6898a79131f699834d6b26e4827da4e2413ecb59d6455f36fd0110d4443e682d1f06993b1d7058c3b3686d470998c53ed7f09d94f26e23e40c998244c918289a8e768fca2ab0911774774f3a417d57514f07da02b58b09117745fd156b5b9 (by decide +kernel)))))
    (block1755))
    (branch 176
    (branch 233
    (replay 9 10 15 0xcdbe61a77cc69c8ac16c38c390d91582c24e45488b0ef9b7e30e43e69d7310f9a75cd5981473c51c1211d6b5b4e6dd1f07cb4e11f4856b49c9bae64061271d6d3c5612172cf90ac9111b73e5f986d878740dfb32f98d39372294e428e4dcf960464c9388f92737ec091fb32b9c0b188e78a391f26e49d73064cdba02193207148819275ccc551418a648b9a0230443e5159319347c0818af0c531df38a4ad53cf95d43ce3ce7ccad47c051b267ca3e1b680abe9cba30eb5a27226628aad8878ad3ac4cc8798a434314e919921e2b69386fce7ab6c39f20db2e661cf9075a6e74834e3acf961e1d4543043141cf86d05b7e8a9d21817cccc893aea183314a297561cf97e487439e9391515b1d64cc3ed1526522b05b7e1f23048aa6ecc8336dfa8e2d61d6a7b4e1bf664c08b5a2a9bbe610d22240c3ad151cf13769cf97cc45469c34e62b327cc3ac3c06eeb7219b1b660c9da020939372b49d12727640a4e8b593b2d5010eb24e0d21e50f13753cc53e43ac1b743c938eb1b724e809156fc99aea1cb5d443c7c824e3adcf21e53cf931479c37e75b9e80b5a23e3143151105ac999b6b9a021a649c5cc939b68a8759154ddf360443456cac98a18a748f9a022722b613a23e62b36ba856cdba264045cc9b98aa29f22020f262840462a8a308ba90119b30662a1e7581b644c75c161d29bc823e649c758a10f94de1d455876e5f5 (by decide +kernel))
    (branch 210
    (replay 5 8 9 0x9ba29604acbba0e921a075a6e22a7da425682b5151d2bfbba2b215a5fce98f5f9 (by decide +kernel))
    (branch 214
    (replay 9 10 15 0x2fe4dc5cd0d053c88ab616a43d333142d51f14723e1ba815338c421e2b68898a21e8685aa3e0b548481481641325335cd6d13317f3146e8435b71b747c314244dd4cd73566451472fe4dc1115ac5ad372b51f17f07da1e40c75a6e62848488ad62429b842e80d475ac80d4f994dd08f8b58eb4dc3069ba9e628a79bb1484447c97f3145fd0d099501a8eb590ba032039954f37499448460ca38b6a3e13a86993029bf5cc0ad3247ca3e1111f30298a9bc62c08315330ed0b99111828798aa293904456b47c5ad371f60c55b43ec62a6ef9b0230621ac08df8fb266bfc2e2724cc91462a8a0bf95a7cb022425fc47c39d0d1f69cc3b01b7274437eba887e051cf0c9ad662c321bf6dc47c5acc54dc5ac47d3787e41132c3222b85e4140a37e2d67cc99849d4723e4cd739061f5b4904b9ab2cc8998b5933064b6e75b06099c3f20b3216b0b995f26e43d6b73e1919313366c28e79c9d5ae295b415f5ad1f069b3645281472e1714f1de5fc53c77a2247c34d377cc7ce035ad470ef21e1a743d1f19b1cf43d4f08f8f399340687ad69bb063e643e64e172036dc87c72d935b46e57f4ccc5605f5 (by decide +kernel))
    (replay 9 10 17 0x16a1152e66e864a1aa284444451523ecd8a38888a3a06cd8314c916ab993723eb58b9828462a22ad91f61c47c47c9b88fb0e93847c88a6e8ab7e11f66c5cc6dd9b4ec455bf4cd6d02d661d5b23e40a99be61f34166185a915a0b454999d2df829e61db756c3a5331b747c45482d1f6fdf90b5a6e30e13b66c9b9877cd5b1872d68f86dcc90a13a5333960db2d4061454ad19222a5a9d2dfc32b6a420c3a8e4cc6dcb5a3eb6899844c8198326651cdd21aa2bf30e861c999153a422abf9831335ccdd13729e29e8a91f0c3a3e26e22a7dafee598a37e2b660d870e927232423f05b0e43dcb0b5192b9a1aacc8a1450db84dc24e5aa8e452489d2c3a8a16a18a998568a12662d51566411f3e587076b0f1488659911511f2b61a756c1a6a391f66d130c523ec19f2c3c3a9cada15a33686850a66142105b7efc95a8a8fc8c5485811870c3a72454e91371875b456c8aafe6286484e56d2b6c38c09155fc5148ab7e86ab32281f34858113721aa295977426f209e72662d42668a92090dc32a28f3920ab69cb0e11166d811811152190c32663adb751479d20a72c3b0656487c7cc53db71391cf8fc3b53761e191810879d64e58722b4cde75d56d7d5b9 (by decide +kernel)))))
    (branch 239
    (replay 8 12 15 0x1f513b405ad0509335acdf93eb4e3ba2d482d0f89d9d30c95cd5b26702885d0589da666284ec28aadb2662933815116b6310e7a411cf18320557c60c2455f276e7ba627239e85c9d9aa5accb0c8df96b21b0b53a6b9a7609d2d66a89c8d52d55f08f8c99cf43cd518a3244e45ac9d9aa5ab0714b021276fc0dbb0ea29390f9cb2babea3f20eb61df501d6c3bea568c20c26282066dcc38eb1f5f518aba85d4d5142315330e7aea0eb2662d639ca31f47e4f9873a6650b328a9d2888a38a38e73a634edfa9a060e1b0f974d6b21b3a675ccaf38445870e793942e42ea6c821aa3143acad1391aa5a849d6b1874449d8a5ad1f9133c664cb158f99d387e4108997361c1473a6c39e736e4ead611f5ace99ab1d33366adbf0e9b56878fca66a6860cd58c3ba68785a9d36fceb8a473c61c759337ce595d5f5605b9 (by decide +kernel))
    (branch 220
    (replay 9 10 16 0x888c39f211f0f949c43c938879d701aea61d010df8dfb4eb981bf5cc5cc75a9e7caea14526eb594f4558111111f29e7c91561c1bf4057333261e1d7cc4440f91d6a29bf40581396fc8b98c10b9a9a888f98cc8e7444aca2a3320fb69cccaea08f937605f35cc51c8a9271f34368f9831a733234ec188a8d3a2634e8faeb01b0e21d127356d39f95d44e4c081730db40d1f1f6c098369c69d875d5f336ea79f20c2314ba861c2b44f8a31f42b43e942cca2a74bba062b0f0e8ba8ba9058d6c3eb9b3243ac3a021875d439eb98245735d46dc40c938eb266b9c3ecc87cd990cc9a77cd87454e9043ab9a02c3ba20c38c3ae653d7528a6285cca7b4e29e47d0328a4e8c38f9aea28a9ca2a33660c6b4c1a9e4cc6ac69df310f1d6e7ad619b57c44c778d39cf1d687ad60eb43d4f5d45acd395f1cf19b1f35ae3f1a73ad7561c30e6fc6dd4506da9e21eb5877be6d388f86da9e28ac3831456a8a6650f0f9b4edfc8a23e0b547d871a753c2b46299943c3e686da76fceb5d449c73ceb1cf4ec26b3adcf43c43c9d887dcf436759f36fdad5cd01605f5 (by decide +kernel))
    (replay 9 10 17 0xcd83146a91f96b325b72452754d71fb9eb9a02fa840c7788f8a79332bcdb4e41938c4f9b4e5ac34e9c945302a7b361a75d449d815cdd1118ab62b6df88f89b8eb7cc2728f8ef0c11016ad271d70ead634e43ab59757e464c64dbf2fe37e5fd0bad6ee886c9dc0a27235693c3a46244444410e93a030eb4e22220244453439628da744527875f907e4e59f369ce7a420e5bf2d39cf42e0c551428d15444e97754f069d0eca21cb12112122a88c361211d640c8aa2274b4ea7bbac387c843439c314f969c434564ef4ed273044849393b12112118e43d3b0a349da74440c11469391187501053cdbc3a8888f9b729e7c88a91f3360fb39c56c7e4f9a9e814db21d0db1cea7a22d393b20504ea221b656a9e09cc3aa79cf66cf948445443a8151f3e46287c9153055903e8a15140eb69c8f13e39e34ea794634e34efc9428a8db839e19336e788f90e93b31453e3169d213a5dd1dd39e34e87e0503e4e9484485112030e83148a9213a6316b57313b2ea12128ac98e7a4e3ad6b1ad09d8818a369cc522a88a9e1115ac34e88a1f39ea7b3661c80887ce7b5a14514f40c87cdb22a3ad1169c6b53b13b405737d599 (by decide +kernel)))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1.H2 := by
  intro w first last support red154 blue230 color1 color2 color3 color4
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 154 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 154 from eq] using red154
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) ∨ i.val = 230 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩ | eq
      · change x = 174 at mid
        subst x
        cases hm : w 174 with
        | false => rfl
        | true =>
          apply False.elim (avoid ?_)
          refine ⟨true, 0, 174, by decide, by decide, ?_⟩
          intro t ht
          have ct : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by change t.val ≤ 2 at ht; omega
          rcases ct with et | et | et
          · simpa [et] using first
          · simpa [et] using hm
          · simpa [et] using last
      · cases h' : w x with
        | false => rfl
        | true => exact Bool.noConfusion ((support x pos lt h').symm.trans off)
      · simpa [show x = 230 from eq] using blue230
  have hv1 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248)) := ⟨hv.1, set_color hv.2 color1⟩
  have hv2 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212)) := ⟨hv1.1, set_color hv1.2 color2⟩
  have hv3 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212) ||| (1 <<< 224)) := ⟨hv2.1, set_color hv2.2 color3⟩
  have hv4 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212) ||| (1 <<< 224) ||| (1 <<< 242)) := ⟨hv3.1, set_color hv3.2 color4⟩
  exact block832 w avoid hv4

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H4_R1.H2 := OMA.Green14Packed52286.checked
