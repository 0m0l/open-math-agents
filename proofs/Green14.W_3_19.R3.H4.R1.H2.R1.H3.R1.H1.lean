import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1_H3_R1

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
private theorem block1099 : Impossible (0x1000000000000000001000000000400100000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e1f33c5e6793ccf07d9e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 192
    (branch 110
    (branch 205
    (replay 9 8 17 0x147133062a22b594561412177e050485df815331da1daa2ae61334844cd1358418a88afe23f4ae91481be616a2457cc64cb59118156d77c0c57cd116145cce990330a61c48ab98b9a06615f35151f1471471b70efa42515f330e1037cc889f6afb0a2be36e77d4714710db4e8790319302bd4744c51d037cd456fd7315f28e14714734df36fcc3ac2049ced14712730d03515f35fc40a87a6e020577da77ccdbabec2851df3584bfa6643613777d931bf82c4849b89093adb831d732da4dc31c9bb7e24e2265a8db93730c1f6d39372bd217cc1e564ddf05a8c377c9b9217cd8714d15f35461818e36d7369cbfbe6031d850db5cda77ccdb93a998484c3be681a3e7c8998a38c9a3e4dc82d7314720b5cc9b828e898a39863addf47d6b0ef93981499afef28c99472451f6c28a3899b4e2424cdb707d8899a6a29331d624322b7eb989143bf229f6908eb30e48a99ac23be1424f828495d2293e939473ed6b22222248475a6e0b54e423c6189c93e31d4522222299afe30e51c37ea693961416a28457b4e34e6dd931210a14e522b7eb99111bf0ed514c38c3222bf831d7318624e2bd210888f275ad68fbe60938f627cd31f3064d277cd5f2d457cb08afb6e17349c9dbe651cfb30e07da43029331f361dd3074c74cc343e051877cc99afe1df3a606dae674da748477d93814c3902b6e1bf30e5a81b624e7dc0a2e63ecaf69cdb987485f30ed1df64c6fe0b093b7e090a45614ed69df31216dc7cd8734d1f2b529 (by decide +kernel))
    (replay 8 9 16 0x28a17f69d330ad4a44ccdf86291f5ad390c52524dc8f89496d77c21f2bda73ce3bea3937161272dfbe61df1456fd6b09c9f618a2856b2661292727d9332d68f937094abe6fc2723eddf37eb583ed275b44e427274cfb2d6b6a3e4ddf369e0548404e42766779d1f13913999d336dd2886dc99b571fb4e1f33564cd295fc9b8514999033e490937081a3e4dd47047ced40d396fc3b48685fdf3121bbe1422463379d1f21b251266f983b4b70ed2bc62b56a285fdf3090ccaf38f989c91f89390f11328e62c6732bce356bfa8a94ad6f28242dfc0ad68d69111391df3a6569f308895a30a9cb5a948d5861afe4dc61481a3e51c86c8ade71e535b05ae62be28abf86acb528a3ed4726e0af96a9c9212068fbe6111485d33e587 (by decide +kernel)))
    (branch 124
    (branch 155
    (replay 6 7 10 0x3065b4d506d8ea4e94243451c2c24454761c0f41a630d0f1d607a8186a9117cd4753c2c2c389085a8c343c8186a8c379c1f6909037cd4f60cc5 (by decide +kernel))
    (branch 191
    (replay 6 10 11 0x14726629e5cc1472d5132e6c3bce1ab44c186b09f622624e7d95a187081a8e314fb5b40a134d1358429a508ad18aa78c396147d9b11f4cdf3 (by decide +kernel))
    (replay 9 8 19 0x29a0c54cc5aa72266db83b4ad1472d451cc507cce9933077c2bdbf47c15eefa66f9b365a95a1aa444c557d8520b53c2be60c4e8af9473065a9123ce27477c34e6fcb9c16d598715f30ef396a56828edfae628e74d5f0879473b59b30650ac214766c1f32d5475cc3e636c7596aaf851d9b0c99aa0f9b365a8f9ba6b0abe3ce64cd582d5477cd732842be5a857cd515f28eb09d328477c74d5f3158703b50f5cc5cce9b0e868272af85cdf366ca38f985aac2768d528451c2d56105abe674d2920b3ce28ee993a568f3947306629f61831e75cc24249df366cb5051df32d44eca3882cb55cde761c356a38c9ba60c9abe3e675bbecdc0a8f83e65a983013e484d32d5f366c64c48489b562e661c3267d90357c4a461caf97336da77cc21a6db061134a43bf0598747c09f4a51312747df366d3911304ee0b5cc1b6b985cdab1f6a2be6d39930c987d97347df366cc19aa5084e41b6b9b4e0f39f35cda751c1d630d6160c18382e1b42e18e2264788f91311e4fbe6cd96a274c50b9882d9b2e620b28ef3b0e89844c75c164161db0dbcec18c38af1d63b43ec24ecd98730c0f2b4e93b36112c39b618e30e618c397336de71d68fbe606db4eb983cef2a3eaf81b6d3ae6f9905b06122a3f47df343674d8740c1059f336da747c36d833a6105874d0db4e112c3be68f9b61df64cc366d2111312164c64cb9bce0a6857a42cd97336c326c38c9b3661866caf98e61c49de7063993186cda4232661c2e66d9d369c186938d3a42cd95e7dbe6948c98898c397336c82ce9a1b0b9a8e74c510db7cd031d6d3882cc3a2635674d210939b618e30c57a423adf366c36c75b066296a2e637e31cf2b363cec18b9877d9321b3a6d3b3660ceb063861cdb2bcc1b4e436c9a4217369d03274ad53d6d (by decide +kernel))))
    (replay 8 8 15 0xa694506dd1f534bfc0adc8b68d54843151108910d26e5b415e4f8242cdac236e79d6b326a781b747c16a4f94777c77d0b9b704ccb527df353d9b53427451cc38f99df42e61d9b2d56144c29a61afe7694233621a24229a8997f3b4a10868ed4e47931410f19336e4451f28e4cda713336edfae61212663e6dfae61930896fcb51da4cd8557c444b084848fac276b361731212665cc436d397f1131f6c9be6c3849c485872662fe29a64d4f3ec53490a3ef9b365a844cc98a699314d3ec4851f7cd9b8156d2b529 (by decide +kernel))))
    (branch 162
    (branch 195
    (replay 8 9 13 0x12109f15e69ce902d4f90f92bd131133a68fa7213947d930bf96b2229482bdf30af21e4cc8fbce9cae6272272c98488a113a28e35444d3922451c9c98a74c28428e449d23266a911121272444c566cf953c089a8e769d25ac4843364f9d23041f5110444fb27c87887bceb586e8c15fd290f90e923e4484a4e91f48688f91116b4847c90d3143e4b58629210c53e4948bf92947d9b3753961422609f3b51f222226dc8769b9222488dc8618d547c2446e49f22262a4e748878226508e93b4628dd66c1ba89a8e18a998b687d8f9ab64e8dd0fb3141d53349cf90d51213141f32bd13121314f90449f23a462a1a37443c3e4fb1f347ced4e561 (by decide +kernel))
    (branch 205
    (replay 9 8 17 0x43c9b9f23559316d0a7a4222627264c89a5232702889889a723541aa94b26a7ada7c808994f34d213e561085d9361428ec28c9a9eb597f4a4ed2844e4af886da709cbbe4459356c9b8c99375844e43e488b26b680fb614c9ada94afe089a7222651c7cd5b40d211854441113ec76b0a1dabfa52b5842ec997f22294864d6d2fe444b09f21211210f27c8909d60a10f25fcf934d854e54f31477c9b8efa3e21720647c99bbeb689c96b19323e43864d1f0db49c2bcd5a2622275849d1385c9f0c70a382bc93b7e03495e6d8b753dab44c5b486c909df252b58a3abe818d3a0b09135464cb747cb52242dad385b5a764c3be48a6620d77c5bad607a12122464c9f42e698790efb2685c9153cc51df37e15e15e77c485ab37e93a261122e65090db261e448a9e0c99a71136fd2727c48a3e14777c2d444b7e1e44882249f0f22451f40ced6143046fc41a85d4d44d3911f16d4a44a48f8a13b44dd0698a3be998948608d33b46291185d9316b2522c2284ed18a81afe74837e0e7182898794ed47d4764c51c0af49dbf6ac77c6fdab43d6b0c15fd2910f28e0d5a26578b9a52df8578c50af1e543d295ac34e879bf4cc356629032661ab206579f21f65ac99a52bf8878c51732bc5b97f1293e65fd93048444dab36c5b96a2e694b7e4cd1f4e4dd (by decide +kernel))
    (replay 9 8 18 0xe908798a9b8749378140b547caf6fc224b9ada16b12923edf9334e41baa384a488b7e4cd1f0f91aa08736cc51114a54f1291baafc3a4dc18aa393310f28edf8a3ba60c505a9036fce9081b7e768949cea3ab62063ac1d2ad886ae66d8749da13934ef99d313979cfb1e74cd1f15b147132c0ad3c3611231486c62a8f0b836c252748c51cea3ab628e43e1b79d4f12116b305376e410318a7da8e06a8c544d0f5ac07da8e7c8b71aa44858490a8e7682067da8e62821e509114a40fb34c48503285069da1f640c89a0d3156b53c51c628f3816a3b5131baa3b7e28e6fc6fc8890f0a12223154f79d6b4a418a1b65793369c1aa24213e8998a3be6e95e1d24344a4dd09086d9ba1b627d1343cc579d6b028e5ac5b9b64496a1292d669869df31a786d0b86a9291295ade736ca107b13e2dc1e4489b615e15e4f848488887142738db0698fa4fbceb598aa784cc4cd1f3a43041d22250dad65aa2621a6d857933087a52b59badfa72b982c2768c50484ed28462a9e7ca6ed5b0a1ab314768dd1852c22726e8b98b69a62c2284ed13a3154f05cca16146289c9ba999f218a1113147c8768e73056d1391826ea522d62d66fd3904a5736b5933a57f (by decide +kernel))))
    (branch 144
    (replay 8 9 14 0x3ca2be326cd86e56b1ab36e47cdfae657cc3a2624e37251ddf1731bf0769a6375b766d1f2be23e5858756c9b86ae1d0cd82bcb53e476ac2c38768819aa3bedc8c9a5210335464cc395a27461cc996a7cab64dd4f3a2c2866d1f08fb36a78efabe2be24e27c6186da26ef856cc1b4e66d4f1611a73365ad290b9b4e35ab5bce8fb0e2d66fc2c2db88f94f436d3899836c73a2649cb577d9b0088be6cd9d336ed395a9486ad613e456c53c4a51f2e639d85069dab306a78618e99831868fab65ccf94e5878156d (by decide +kernel))
    (replay 9 11 18 0x23ef980c31ad2bd5b43416b2bd5b1932070d8c9881ad6f3a3e1b65ac16b21c5acaf36df30c31ce0e70ef058c53e54744d8709991113347d9b0b58899332d51f047cb53e48691156d87815df19319336ecd8284b50ad98335a0508c544c69d1f7cd9b2d4f961d4f1f3103226cd83b57f03ed1f5b61d07451323e22647d6d81414744e053759b6b56106fcb5a3e4cc94ae60d396b5cd131a737e6b46d96b47c0f944c2fe34e57a266dae628e5ac9994f40c0db3eda70fb2064cd9b1030c53ed6b47df361c6fc5adb70a79f239c39cc51b6d385cc326938eb36e8fa5234e29edb9f209f18e6e8c54459b11f34e4349491110db4e79cf961e050ad862afe7d8629030f9b4e326ef90336e8f8b68df93356c2da4cc5b5bf5851f2fe0af354638d316d1a6584c536ea79f217f815290bf9f277c77c4cd7f4a4dd66c77c87851c99bbe93862a9e034e31cfb8163f03ed5b816332dac98b513313b6fc1227c8b566cb59ba8f8a790d88f86da9e4ce3f8144630285a834d9342e86cdb9f2a793b6fd0d0c9cca1ba66df317f099a4ed58bfb6e24e4ec99887ad66fcbf89393b47de78cd295cc8c432718a3e21b56db91b94340c747c6293356c66d6d3e449c40d4f0ef97f21a354cd886b7e5a8dd09999b099ae70596a3744ecc53e51305fcb5cae8fdf31df1b64ece58ef90d5ac77d9b0d39cb336489f3058cd8449aa904868dd099da739666c913e61b47e1d61de50efbe64cc7cdbf15b2fedc877d331df06fd295b51f1295fcfb8741f64cd6d06ac3e4dd77e051df4cc88ab63be0f92223556d0adbe682c1aa57c3a6eb7e2da999b747cbfb3634e2fedba5717f6e477c3551f8741aa4cddf2fe3e61aaefa3e4459b5ac354818bf851cc55b4f92221f240c889ba2da2663e6226226cdbbe4ecc71a72d681c3a8f85adf34a58705fda740c40adca1a1ce3ec4cdab19334cc3a521f634c818d399b31cbf9f24454f83585 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1122 : Impossible (0x1000000000000000000000020000400100000000040000000400000000000000000000000000000000000001, 0x799e0f33c1e6783cdf0799e1f33c5e6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 243
    (branch 143
    (branch 281
    (replay 8 7 17 0x6e9371b9076b729cb2616d11891364cad43aaf9370dd272b9b7e37e199222d5c3a1816fc4449bb26dca8e1111d214518cd51b615f0e89b63555b2b4a3b72356226ad8879da2b651cfb26e5cdbf06d9ba3a43b67d4ce311b92221f27d8c98998488dc9aa7d91113b3b43ec9986e53b0af514ac9da6dae60372b69f64ccf92b40b5122224c99f64eced3a45b4c51ba4455f4e61d69c2be2da878908e9222a38888e94de190879da0e9222a39f61933049c9111d23261f62da87b4e6a83189f15931c2bc639471470319aa1111aa7d93e36c75b4e5650f664dd0c12721126a8ac9ba272224e96fd730b6959304888e94de31075b264440ed0509931d67d9aa445a70eb1dadfae61ba372c991157d398756b (by decide +kernel))
    (replay 9 8 16 0x1d65696d3023749b81bb1898126eafae64624442c2356312e67c8748f916d354354ed0f99041aa7c8a29d23b6310604f92b4354896b46ea72c389c8354f91d244587088abf0e93715f0f9075abe37e7d9aa2310db13e6a8c53eced56c9bb720b0b0e7c8ed1453a4664dc8b994f30e7c91156c28acc9112e661cdd1b91d61d674a6ea3b2613956c9b86e43ecada72568ac8b99874e4c516d2b25083ed5b2da6a862a2217356c61cb98dc9f6b69f20ed27d3ed4707c8d516d3b45b4c54e58727d15a5b5733a43ec8882be0b2667c83484e8913e4ac9da28a564e93742846e9114de3107c9f6372444944f95cc1aa4a2a29d22e62e63ad4f30e7c9111ba1d69bb260769d23146e4d53ec1932b46a8c52dadc8b685696d16d4825a9b6b983ed6d61cf922216d3542765b4244b693336d7313b2dac39f2508c98ac9451aa3b47c9115ccc39ba9cc3ad3828443cd58c426e508d56e43723147d9da9c8508c556427262a222310c70a218a31da75b4462905a7069d5b904462ad9aa34e76b2634eb6b727d85b43543ed6d69d3961c888768c5142ac9373a43a49b818e87b4eac8444a39a79944e44ccaf1110ed1aa4dc61b02186aca1e13e75c16cc8e89110ed37e144888c991157c565874e61d3756b (by decide +kernel)))
    (branch 136
    (replay 5 5 8 0x6e86e93a30e1f27d8b68b69916049ba1e1472be7da722723a4274f953cc5 (by decide +kernel))
    (branch 135
    (replay 8 8 13 0xdc8dc942768508dc9127d8dc844d3961c1d63ec5b5738c520b4e1f61d624318ae6b598a1b92846a8909931b91d6d38908eb5acc553c372768dc98a9b89c8dfab21da5144e44856d0a38c71aa90b02062a423ada7515991a70b718edfab2b58d395937e9b9ba1b91f6a3851cfb1473ada72661473ec3547d83b98a7584e47da8e6ead64dc1126a8eb0629aa3ada70cc8449427689c8d51d662ad6a7b221475b441651c99b4e6fd730c99da28e4eca11831470ed4ed612b44ecc198a1ab30650918850a75904629a761c69cfb5b5b902e664e1999414276c821a7995871f6a3b223720b99835b5b906ac62905a728460c4a2905a70c1c329060b17330669d6d6e4ad1832da0dcadb1882d44f8a15cc5b53b905a73142db32a411da173326a39aa1ab1f634c3b46295f32862ca2113a364169d9153cf9 (by decide +kernel))
    (replay 9 8 16 0x13b0dd4cc3722855f3146fd130479bf57cc88df8c998157cc39918642c211e2bc2e66993ea29d224219327d61285b904e4a13220c74e4759456e4e93ed471814dc284dc876a721421da9cb220ed18adc8d384f8ed5aca3890851d21515bf5cc18a9c918a429d849ced2849b851d930ed1b982dbf251482d38c983ed930fb6fc18a7da4ecc862c821473eda726e3ad6b644e953c1bf2b55b2da5cc314f2862a8a8742b462b72af82514825096d0c71d656b72df8484db036ca16e5271d643a142315b94cd5f06fd8157c6ac3a418eb694212731c7595a315a76e4fb51c2b42b5b9050a726045b43ac94436e4131cad15f3145843149c95a0c54e56d285b9062b721ab82d393ed4761c2bc3b55f0c998157c0c7905393021d275ae60d315e9c831e656058713935637e4e5b93027da8e4cd910dca8e16d2728994211219314714714782e4f515209995ccb50c99da5087694709c94320b4e748b68dc8a144c13e27450a261a635450adaa398a34e15b93d931b91a732689abe2424cd731059b63143068987d9a72bd211d6242244c0a66c395a0d5a424cc9386ab26a3834d390ed139302a39f62262723ecaf0fb0d516ab9a4e314698eb266904e969d9153cf9 (by decide +kernel)))))
    (branch 155
    (replay 6 7 12 0xc196b1151bf40d472840898eb6ac81a8edf831c75a8eb59ba20b18250b721931933566094237e18361c3b56b7d4dd56413a5acdd4442bc4454f1d61d6c3875b2634e332df83154f64c43e3044ecc56e58740ce9 (by decide +kernel))
    (branch 195
    (branch 143
    (replay 8 8 15 0xa28445455b4276e89058d5c3e28e76ac21393b55b28a15f3e56d088adafaccb0c856cb6a5116116128a51d5b1391f23a56d87e050454c50d5112314ed4e428462ab22b21611aa5a9b95b4f909ca8a74c171880d6c16b69f2445d111151486c5861f09d18a3a256ab7028b095b2da057dab2767c911866650569739ae0b8c447f32beb20828adca4244419344cf2a422da819f20893e469cc51a716d3e46a864c3ec224db5cc9d8913e5d12b428a7483ec89122b08b6836c7db4e6b49d87dad6e895a0fb69cc53b5398741d22da51c3a444cc1514a13b4444a38224c109c95e3c8909427681daa395e0f2618304ed1d24fa8a62856416d43da73e4a11113149d0485b90e8b56dfc161d14e61f1215ac0c13b5391d229e20b7955b1215b4f969c1da9c857c13a6ab7f05831db987c1f60fb7cd3b1aab689d69cf9604ad964604e880c73e5a7206222b5ba2606591ab27669d590ed1d237e69d59514dd (by decide +kernel))
    (replay 9 8 18 0x44443c6ac6aa8e0d3adaaf834e0db6ae1f51c355835b50f3142bc478eb2593541ab0ca0b20b9055b0a3875b065a8dc813adc9b705902a410a3c0a82e3143ad5942b086d8eb2421f386c69caf1d6c08b695b40c4cc40ca14ed5f2b4f9051db916a28e69d0ea0616d43c2bc5ba8a628b68b6a0677c69d0f0b6b4eaf8a3a8a509f25641b951c2d5ab3e43bedc8c1a1e0dc95e7c8dca1ed594234e21e875ab40d613b415a7c911051db914787457e0b3e46e4a39dab08908a38a118a272127585030dcba2908912b4f9222ad89c8d50c54443b418ed3a8e21e13aa3a590c720643db92b443cc53e56d09ca4244456c21d2b5b9302a39f2c89f60fb2e6222adba25843b545113082ddf5b547088ba2ad96128a2be1ab44dd31a71ab87503063b4e4455b13910eb4ee9a8b2c9f243644c8750321eac9ba12ca3169d5b118b725b5610315b93b42bc5085a8a1222142445df56c6ea8ea29d20c19426e456cc1a72768372769428a821b4e61d69c904486590ada730ec3e81869cc544451c51db90d39aa21e28e898a3a0632244cb73b4a111321f0638509a6438af13ed384f9aa4456d16d21e4e83556d13ac898a37269c8143e640e1f8666503068991531c909f5265646190c1ac274460cb6b7318c161421332bc6e428eb993b745131a740d3916d1212063acd5a26e9c3a0c195b3a6dcd1a1b90c7356899422267cd810d5c3a81ceb2090e8dcc8234e28e6aca10d39836e4fb11560665089a1d51cadcea37269dd32442064844548998ed587d88a91331c7586386acc71d64856d13a8782861d40da70b9adae9cb2569f216d1d660cdcac24b2d38d38c5062b72a3876947965453a54f (by decide +kernel)))
    (branch 200
    (replay 9 9 16 0x1ab07c8eb57c88b323a43727c99920b40c275113ec6ac49c88905a06ad8d5849c7689d3e474b72604889f6efa8e0cc9df51ced12128e7d8d58769991f6043cdd6ad2177d4740c2847d837281bbea39d21d288ad618e0484b53e47495e6995f15f0f93563727491156d2715f1732be3a488ab6758938eb222b5874a66074b7286c75abe1e53a45b4899a6ad86ad0d90ea72898af8e93ad730dcb7e57c5b4e95ad0320508918ae888143a6dfa2a638eb2220c5875030e8c0a99abe1d22724541da2752740adc9811d64cc16a938eb199275033e488a8e7d86e4ed0eb1b93b56b266120c3682d5f3e41df815212053e4889f687b4e0619136ac7cd471b92846aa4243213e30d472723550322210fa0b20656b5605696e6fd0f8d56ac6646ab26a38326578c71d61b6d596a18a0769212bc9dbe6a38628d56acd30638af1d6ad8909da20b49c698eb1157cd473ec82c1ab18b27ca30281da44dab0c74ec5b46286395a5789d816590fb9050f0768872d46a876857a8e27c4e98a2be43a0b521c75a8e7d905a4143cad40da73e46e4372efa8e2da4a2446050d5965a73a54f (by decide +kernel))
    (branch 211
    (branch 135
    (replay 6 8 13 0x8a8448a10ed20b4820fb4ece9abe416a79f2568c5815b91b95b42b2139242445995ae051330fb5642423ad992b24456b82cdd128c0a9046e50d8909115ac82c998b689c9121d6628e899937488ad719a3e53df5 (by decide +kernel))
    (branch 167
    (replay 9 8 15 0x2855915f3e48887c8e90e918a88b727d42dacc83e45b4e9222d589c8d5069b567c91116d3a5733730289c8b9c0a2e651d6d1479f42427d8eb0769428a84e4a118a8184e4a116d31444c44d7316d3ec484cca06569f21f631511995f30818b69331271d6899033e4ad0ed2061f2445133142848196d3a444451db907cb72b69f616d3544e4484d51b93e4ad0638d53ec759150b69f63ac699f240c8898a1425b4e95ce0b8c416d28416a275733ea6e4c513320644c2666d8dc9f53ac3ad035cc87456db93ecad3e47487487489c9f662a23208354769420ed4e41d61f6578698fb27c34ca11aab689d3e48898a3727d42bc44c1a43c9a640c7d93e28545023eaf96a7c9f518ab69d21f52723543edb94845cc6a9b93a420b31c5796d2660c76ad0322650844d031d60af4847593305b5217cd0336d730638d595e90831d21063a42818eb1ab2bd6d063a42dc9f6057ae66d863a764cc44c36d7340c75840c939215b4fb604f92b659 (by decide +kernel))
    (replay 9 9 16 0x82d5b40c1ba81a663562666acc71ab1d2758744dc8f9222f98e940dbf049cb68dfa8b0e8b69450a2a8e3156b965031333ac0b6943059b64cc484ed1d23ac49c49d6b0db4cc7d42d66ec3a818eb6651357c56c76843aadbbedc809095a315b922302ab61278156d090b264542b4628dd4cc88c3aaf8af87ca06103514c08357029bf49d6d8c40c72067cb032c8b6a220a10c72b4628585270cca4e3acad1ab8155b1275b4f91d2445b951cfb0d5a8e3561baccabe2b2b981da3146eba29c9592220608a15b5392b281ad62723e48887cab21934e43751157e053ea15b81424e5a8eb15b2055b4fb206af8c08d53a25b435464cc71d12bca29333745b487440cb5be66e9da1f631c31cdd0dd0fb2d6c09aa1f61f640cc503ac9f18eb5903374ed82d73093a2606652736d130a11a631d3b3b4758b6a062423ac9d8e9142b98665271113ac5b46ea06b590e8ccc1617316d6e4759033e488be67da8f188508e918a3a2568508e918a3a256ab6102a72b9a0b8c4272e889ca230e85cc4456b99544beb208a28578e90f9a0b31cf92d436c4f888ad6628d50b684fa8a748305030909332bc82cc72067c9ba0fb2d65783493e0d28198a768d58c08a13b40c0a06769ba103514e95cc2227585b4c51d22722da1da8c4fab32b98e9375035ac0b6ae6c09031d67c8e92227da8e3263a693890a0644c758d5a0b18e9d8908485ab44c35689a063ac9dae604ec2856d8155f06ae0556db9484fb1d14cc7443a2909f6272242b68b98e8850abe9c9ba2da74a06b589c8b69aa1215b5f50a38d548428e4cc75ad6f99030909ab058b99331035adf537444c9d8638eb276b9933093921206b69f62e612182cfb07d98e9d933374f9604ad9651f (by decide +kernel))))
    (replay 8 10 16 0x1810e915b3edab10fa0b6ad4f0e922221e056cad18a875216e4fb1031d62428791143a6eb32b585ce330568b99b93ac242dc8485b9284ed5842263b4090a264eced0adc0a75b72466faac256a3e0305b914276a8a7484455b16128ab983b4875030893ad7328a8f9bac98b585091157c74816d36c899f240c2da356a2a3336c819daafa3e1f2444fb16d28a3ac8191118128a2dad58638eb206444faad68f9bacc8c094516b057dab49c2e63ec2e6909bab5a0616b375118748cdf566447cb993a8d583a488a0644c484889d6b9c16a78628e94cc29e2c276b564161832c86acc1ceb209115b50f1ab1ab1994b2f991156cfb1ab12118a28474a0644448488a1e1d2444fb5adb977d47 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1147 : Impossible (0x1000000000000000000000000000400100000000040000000400000000000000000000000000000000000001, 0x799e0f33c1e6783cdf079be1f33c5e6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 281
    (branch 219
    (branch 181
    (replay 8 7 15 0x15f0748749cedc91151c1cedc83a5b92227db0a090b727d83be514e96e4e70749216e41f6dcbe68191156c1133b4a1074527050b32898d5484ad0909422427d8484a140c4850f314888909590898af51c62a8a1420a11aa90bca15e39c3ec2bd5b30c608c5514aca4e3ac4841aaf2a4e314759590769423154540c889d20fb48428e9095934c1d2485473ac484242e8c6227218a15b3eddf486192b21593a25149f1450adbbe909f63ae5949c56457cc1893ab63a260547484604eb057a8e3144e8284550f22746293ea284e5d10a1564744c195b28e3325663f8c60b40c82c7682844fbe60d230c4fc161daf39833143a22daa39837cc40aa398382c121814354c56048167d79d990c1982aca1e444dd5cc6e4354564759ba3150f1d244537 (by decide +kernel))
    (replay 9 8 16 0x57c1d6a3ae62be5b4a39f62268f8f2ab62223a5370768eb57c5b4a39f647cbf95b0ed1d29bc162b647c1d2444fb5fc3a476a6e2b61613a2514759da1d67488995b0e93aca2a3eb98af8df9d128a4455b28e1d24457f3ec3a53790605076ae657c44cbf98328e7d89957347c5b44464156c1ba608e92229b8c197f0c1adaad93782c0d2908af8d3a8e60c3a2484c198e18e28cc1a4e2be60caf47cf9222332314bf91f3ca748ad9471d13025643a475a8a8f8749111d69bb7e2b61d2bf85ccad47c9b8df98328e3ca2be2bee8c160893547484f98aa2a3e24e47c514c296118547c90bcaad9370b09d24444450f5fcfb6e6058c477c1d158488c0abf888a8e28a2da40c1d12b462b72909113ec484484fb22289abe1d128adc9110a115b48488889893afedcb4e2dac18dca8e09d564a289091157c4e47d8b6a063a2758638fb0fb1ba7590351488a8edfae6048593306444dd1935844458557c12709d48475b32b69d10e9242445451d109d1aa15e62a8adc890881ba21d23755909d15e272768749d640c6ac75903375456fd7347c242dc8ac9851591593a475ae6df86fcc34453787460ca38c998347c302c19474dc2052b5212223ca2b5b956c242306445473ec60c484484fb56c40a60ced47d5f1114dd850ad873a3e60d2115b2be21e3ad4716d60c28c908eb1832be57a3e7c9110ad9830ad47d2108f9424447586291f2bd453a43a26043a4274c55151f1111d10e895a3151f48415e8fa8aadb721451aa3ed4702bd210579f61213546ea06a28909d6445f356c22676840d453a475a6e13909d3e42bced28407d95e40ced514e90c71863a2242c087689d564af1813ac1d2484af18227545374744908b69d60fb1213adf3604ad47dbf5ce59 (by decide +kernel)))
    (branch 243
    (branch 143
    (replay 9 8 17 0x6ac485936e437eb99ab7d464c6e5736455f0dc8dca76b9b4e3562263b47db720f2b0ad5b220e969cdcae606da26222758cc890b7276b0a5840b995a90b72585e564d470768fb49c16a1f662b0a8882244cced3a443c939f53e5615fc44406381d4c75cd6d3e4a1222d3834ead97f2b4629611aa2c2e88c28b998aa2b72061abeb68f28c3061ab66ab220fabcaafb263721b93ede528a4ed851e52da7d56110c96106a95a375d144c2da6a96130c1d4372568dd744eb1d11b97953b0e91baa2ae6df85690e9ba1b957c222e88f2a76515a7315331f52da2b62b5b90f2b720896e46e53b1b9515bf5cc6fc6e4fb0c55142b4629d60ad112244c74ed613b5391730584b9abed5a720f91b6748dd0db1f26283e4e918a374ed0a11f22666ea1ed38749b937e3726fcc35fd5920b0c52663b5ab37e0f928e508879bf1730c33ec584ed51c105b266aa1e3ac82d0ca42af95a0f636c8898a2e6b68446055fdb90d5222326444c34dc1aa768354db1133b475ae634e2bedc8768759aadf8b9a8e7d82656660b64c6e43b5bf5ccbf8b99aa4dcc364451c944d5afe37eb98b09739949964126efab0214706e95a5b5738c47440d2b69f543e190e910f1f65cc744878fb64cad6e487416a34891315110dc9f63723b4e8b221b93ea879115b41aa5681d6e88938af1d70e9f5664dd1b9231794372568dd744ed09f276276b68a10ea2da284fa8d2444c55cc0c52da6ab721ba3146fcc99ab0e9f5222c2a720d55ccdc86a8ed4e40a3ae67686657326e44a430c86e50f1378643b5397d4315116040ed31d7330a17330250831c60b323324ddf53750f5656b (by decide +kernel))
    (replay 9 9 17 0xb5bbe1b930a445bf0e8bbeb5b220f91da7dae62da432f2899c16744a28f2856b72ef90e876b72b0850918b726291157c2723eac0b7e0b9bbe7c8b996b6059107c8db1d6cc93b2191bf0c57d43ad913e58157c4cc758448ed0639f23a4e72c204798e3ac8913a13b356638eb2b4484ed5cdbf15f2e61bf2856b1ab1215ace777db90c54446ac9c8dfb021d22e62e69c8b9b027cb22093b7e74861449ced18127449cad6fcf96e4314c0a227da8e173864fa8b98d5a0b2b5b921b1ab64460db90dc981865733b45ccdca661f51f52e70c84627d57343260ab2768a38c0ae6432fa9393156b11591169cdf8315210c528ecc9115ac1733e54764428e7c86a98a1733067c8c50af9f2c8bbedc9f687849cc99d21dadf89398157c5cdf51391328ed3e58164431c7d8b08fb0fb2b4748ed49c27274c0adc87c8df9a72be644314b6b7274a662e61393026e4c53ed1109db32604dc8604f9222111815b93ec69cdca6687afe09f49c18a37e9393e3ace909f484c08c0a222191f5564dc9da1115acc543d37 (by decide +kernel)))
    (branch 155
    (replay 6 7 9 0x1f33ea87ad61f5375bf37213e18582d03064dbf3720ef942d5bea76a1eac84e8c53ea888df9031d637ec99028dfbca37e40d590fab563268f91117340d455fce9 (by decide +kernel))
    (branch 143
    (replay 9 8 20 0x60c12728a3ea5150361440a82cad1133b5616ac06dc161b982d21222898889d6e88738eb51474482c3a6056e494520bea7687949dbea21e76ac2c98075c32909110ad4e481ba20faa726a9115b4b083a43b4dd64c485035141f64446ea8a1ba1216e4ad3ac904a2a06c0be6b9b7ea380f29d13ec938938889d13ad916ac5cc0c09f2b9a4e3a4fb51c3a282d9143ddf19174c82d331392223a23a23a23a63182d731d11d11d305947644dcb27028b98f2b562b660c604ed1831dab0c1641699bea1ab21b1f560486c86d813e5031812227593b3744ec7590d93b794e909d9dab0886c86d812263ad5f0c0abe9d95a2260b527cac86e5812b4749d618e37287a76b98745270891423a41ecc52bd058a68615d106d96a7c8a69aa4485099920b5642bc63a0b3e4889ba3150f0f92223a481afe0b097316a938c8a1e13b31c5cd27244818eb3e45ccf29d23a2515112310b98eb3e488cb2c08584b69f2444748c56e54719316d121745731733ca1d11b64ed734865920b60421d585d1241604b6b72569f60508c55162b3a282cfa90f9f55fd337cda71930889d61bf356638889d67d86acc71133addf51c1d6a39f51d12227d59302bc7449091130275b7ea386a9110ad12737462911744744889210e922275a8e1d6fab4ef9849d4709c92715e7d874539181664ac8e9222759f569e0b5cc2da565df0c9b22372445850738c31aa909592223ac462444444d53ec75b4e64d7382c2e6e88dcada2e6794332d3ada6e52122230a13927d305a7375597cc5cc7cddf1b91734e477c82d733ac88b4efaa1e0d549c21d6652151c82df5030c6a98a9c8b98efada2e630a314509e5302efa42a3818231539121355733ead3be60a118ad3ab23ca16d77d471e51f62dab98b6905ae6fab4e564e940d6b (by decide +kernel))
    (replay 9 9 17 0x10382d5b1029f55cd331330e8c0aad9f62051d182d5b15b3727db7e2664169388886e527794fb133077c758efa76f29f54ce0b0d3be61df223029f56ac1f6d5820596520bca7d55b1e53ea99b4f05a4eb986e46e55b3a63727d46ea66d38999274167d5bf5855f1030818eb267059f344c7ccfb1e528a0744e722263be6222332af83e4768908e936d5f1cedcc16222d5a263e6372445ab3ecb08515b95cdbf02e699b4e173206445a75adf30c71d6484b9b564160b9a26d59118145cc5cc27db91bf1424fa5cd2140c88ad6f9ab60e8b570286657317330ab59831851275cda77cc4e591049cf97cd0584827cbe6c8b024442265cc3a56b22218518a37ef2a4e3aca291156df36e4fb77d47105b7e2053eab5905b7ed58372af87450db72b9b7e2e607d59937290a8eefad6f98d58b98cc8f9b22ef9028b98b996b77c88be6dca8e7d8147267058768af93b3e43ac9c8af8e9a767c9f6c8bbf0282d64cd39815f569d0f0a2a8e10c95b22af9ae663856df33563723e66ad853b4226515e53a5270605f344c226f298164415b44c2b6508e9222a2be6b9a0622a4449386059182c2e67945cd590c9ae6a29d222a276628af444dcc0a7d8397058ac9277cced088c0a205222d3be67da1e3563563151111137e4167cda75cc6ac6acf9b4efa9028c52053edb90819113be6e4fb1a75cce94cd7f (by decide +kernel))))))
    (branch 269
    (replay 9 11 17 0x1833e4bf9378fc1ab326af93b34e7c91106fc3b5a7665210e9abe3ce69cc3a3e30e79c2d487b4ea79f2c0b23028b99371a71591b93229c864436e5fd135cc304484db92720650a6e768b98c895f314322a78484938eb53c8fae620616a40d1f226af95a7c890c24e8f9472be7cae66e8814c51ba88b32e8ca30e8888f93261a726f288c997f1b92229b829edb90f28e21e8f93794488ad70cbe6323028666197942d660cb99378fc57c0f91d645476ac25fdb90bf95f1e753c79d1f3559126f0cc0ac0cca22a60ce89e51e50f3a9f31ab611544c7d87dcc644474afe1d29b83b5b93a2372749111871bf302f38c3bbe30e79d4f15f15f2da878f2a2b0e93ad1f28e3be61ce9a762da7955b29ed39f2c88f28b99031874540f2b7e72dab3b48191f22a74ab21e56e4db9f23ca11322a47cad18ae8a723a288c3a17330edc91126e8145fc9b8dcc7ec084e48f8d3a2aad86fcc11bf3a57f0d5a2647c6ad7f1bf1f2ad874b0664c8ac324dc4de311a71f36fc6fce91bf20b11328e332a78b999947de7604f9645e599641 (by decide +kernel))
    (branch 242
    (branch 271
    (replay 8 10 15 0x1f32417d447c8a9831832c27cc82cf9ae618744ddf26e326bf8a78a7a3e4dc1aa898b99df47d390f90b9b4e9cbe6c8c3a0f9ac20a38eb4e4994a2a3ec99155cd5b1a71a75cd910e94dc1133056122a34e74aff02864d7f26e1035cc56a724168a83ed7f07db6e77cf9ab623f7cc36e77d8782d730b98758efa262e693ab6f38b98a39f656df3644f91270c53acf99df1f314564d1f1a73bebf8efb2224e3ac819154dce9905b904855b26edb856e418141d2818ef8c9bce2e6dba3e4de1d2417d599 (by decide +kernel))
    (branch 261
    (replay 9 9 17 0xbf9bab99991390b0b2660c4e47491f30e45573053499a261033b51f4e4c3bbe2e664d7f26f15b730e869e3f7d48ac87822abfae664499d871211473a537026651d1323e61ce95acc1b72ef8c383752157c4848990322a9b8a393b306121121090b6ecc9373a56b10f26ec1bbedccae0dcab64dd930818cc939206dbad60cc9d2b5b727d57316121d6649bb062265fc4848aa6ee5c7f0c8cc9373960fb6e49b83edb912157c9b8e59838fe190a398357c7d8a3a3e33260d5b1476449b8ad9cb306c3c56ef80efa8e769424dd990a11aa8a9f502842dca698aa3b723727d5a70d52b606aa4e29a355035fd470d5c563971fb4ec885089d0c721e4549989d315870a3b721ab8ac6e44cc818e58eb44d5f1cf1f9f569cc395a7c8af8485476e4c38565cb3ead389092710cb5660d0322a9b9d21423724dd470769424dc1da508c540d5b057ced2851f1470a157cc3850a6e748a38c9a3e56cf93eadba9e1396dc908898dc9ab49c0dd5ad3947ca3ba224228e74a6e2b6454c19370dbb325fc40c8aa6f0ec560acbbe1cb69c9b89b921142374142a79f2dbb323725643be72d990ad94f665b72b2818d39cb30e206db9f219369c3743751f6dc6e5873969cba30e8d3bea28e37260d8713723e51c14235539332272305031f24855b306dbc331fae72c8bf89c8af97f23e34e585273a47c91556c9b860e3f0a39b73e44dce930e09994744c8f9873a56b0c39f23a49bb06efc323be79cbf86ad4707ca9ed39e76441a73068991577d5f0e91b924e6dcf92722723e51f22ac385848a9d29b83971f9df23e17f6e49ba4e15949c7589b8aca678fd1f6dce91df069d4d77d134e472cdb84dce92726de6740c3569389cbce3cec38ef9870a153db71ab36e81890c4e4db93b99de747cf922ab9c3a16b34e4de3f7d641 (by decide +kernel))
    (replay 6 10 10 0x9049053718313913928e9086291f0fb07db728f94f6dca39f31fc0a15f1592c2c3c3a10eac274a6e604ef8272df87ca8eb99378fdf3 (by decide +kernel))))
    (branch 287
    (branch 249
    (replay 9 9 17 0x2d4c5445d10e91ab3146aca11ab375450909115ac9b853c9d9f24442e64eca39f20ea18e4dc31d473144ea22b6b2216d444bf85b51157c1211472728991f09089ca26db9bab5851cc5445d15cc7443a4744dd44537874fab320af9871da3ed6d28436eb983e56d61cc504f8c7284e90d59993ceb9847d730879035cd6b6dcc39ba4dc47c8a9ab26e23ec3afe7d5591850a398a0eb4845cc2458717312224231c48a2622a738b998711539ceb206a79f2568332454489f22313e5212b443e7c8584ccc168a91151cfb56c1874ec56c8891f5aca785addf29e1f2444fb51cc518728e1f2af8ad91528e7d94f2b59109091122a62a6e306088b6e51c43c75a76b998353c2728f8818f3a3e749115ac3a40a151c4e53b44c74cb996147cf922213b13b44cc710f36c444eb455871111d29b8b59bf0f922ac39f6b6b7246287c22237e61caf8d598751cf98142846a9111f52063a640e1f18e20b31c7d4b55cc18e2d60b05ac830fb0e7ca3e3ed6d03ed21222b59f53743bea38efabe1df51cc395f87c7d88a94753c3ce61e0b0d515f2d66e8c398b0f8fa87c9111aa37436c698793161f51d1f6447d57f1114dd81 (by decide +kernel))
    (replay 8 9 15 0x37eaf86e5213ec9b87d93707da42b98f953db701b93e58744d734e40375d15ad395cc4e59347c4e5118742230e888857c1da3146aa1ea79473e58164421ec1b732081390dd1f69091561d5b15927228ee9a262b24e482d995cc6ad37057dab1ab1d364d3b3e59116d17311f2b6c99ba1736649c98a88820b5cd2122228e5ccc19f2b693709d96b1da8652106aa0b226d58b9a762be356a78a795f0d5abe879f64168f8df91f4ed93089abe0c769c57d934edd33e591605df8143a64dd931d3115bbead94f081ab653c43d37222b5b6e79c5ac3ad4f16b61c61ca7a6e09bad6db8b58879d6c3ae70584ccc3856a9e29e5cceb20b4edd307c8d586479c75b72c18e99111e753c3b4484ad1d3314664dd22279d1f5ac1ba314a3c32445376041e78658172df5 (by decide +kernel)))
    (replay 8 9 17 0x64c8c488ae6cca41090831456a9e7cb223565ac226af818a7c9156ad4f2765ac0c515aa79f2a3b220a398a2b4f90898eb61d15222ad9376e5f3082c88ad66e88aa6e2d61dab988f8ed4e457c2b4b99ab53cad93b3e591814fa848447d393b4644899f215b6e49ba2a44461cdc8899f3644ad01034457f28e89888a6ed58a39592724456b3761d0c39b94cc6444e47c9116e44e488b32b989987c9112fe2423e59116b3749bae626ec1b022b622abf9370d590322a7cb222b2332b98ac93922aad844cf922a1f281b2230e5cc9c89ca6630e2e661cdd40c8aafe242455370cc93931511874222c2857c5cc9c90353cf911329e8ab222be5ac888122a7857d4f6dc245873e41d6c3a2a56ab64ddb915f2d62be5ac30e18a3ac81a9e7c8898b9a063ad2151d9126e5fd817cc64460d377d62b (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1189 : Impossible (0x1000000000000000000000000000400100000001000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783cdf0799e1f33c5e6793ccf0fd9e4f33c9e6783ccf07d9e0f33c1e6783ccf0799e0f33c0) :=
  branch 200
    (branch 167
    (branch 136
    (replay 0 4 0 0x0 (by decide +kernel))
    (branch 124
    (replay 9 9 20 0x3270d82d6654370b8b9c160cc98331c57a4245428e9091534c99be63e681864c2d42d4d35cc81cca1b61f669c3e14781464e6586de70d3306113206a6b3215f10bccacd9a620b42e7ce1b53444de74a5392842741426981540aac99f6a696a1f369c0fb534b582d0311519351c49c75a3e3268193a0aa05564cfb043ca3b2605536d732d44e9059868fbce449aa24218634caf98379c22660cb51d42bc790698ea14432615ef9a523c811428ae660c69cc1c36f3a9a0f26a89d31460c1832bd211291aa3151380c60e1b1df64c31c579212261f6c9c2e3260c715e2e648b4e18e2bd210638c5355150948c51aa6383146d96a29a63b32051314314c745451c36da711531c9144dab06db963ec48418a89a2ad5b0e18e3ec24219336c64ce72be5a8c744c2be3267d886d4d30d0f245991272741aaaf8c99f68ab7e33231c2d4d560e0b028e57c169382bcd596ac390598e0c1a4245461cc19154e4c71391bf4544fa4fb2882a915965a7484c195e7d82be7d8b99860a262a2a73be628e4846a890890be615e3ecf9b06d39d627d91520a6610db32878ccb0628e43d730c18c54e587094a1b64c9961f20b436d38d3857c3eb98314b518e21e48b0ed5819913a28a52c98cc828922d59ce0948c54e431c2e627d292bd21082d7331c1549f06da5257a1ed39831830c70c52bd2906ab0606dc830586dc3606d9121e48713f0c9cb0db0790ab0c9cb2bc1e4c34a50f64cfb1470d569c3547d86a8fb69d833ac99bce22a60c6654705aa8e60d0dbce21b7cc41b0bccad38355ab14729a69c29aafa1b6fcb9b3228e69c57c534fb6fd1515f60e0b40cad (by decide +kernel))
    (replay 9 8 18 0xa3be685c8160b0ad4327d902a6586d99042f2cba27d8c54e417342e86da740cd5051d2122a4cc66cd3205105bbe69a1e85c16a878a39ab20b5cc43d6b34de7284274274b5bce22a449aa1da28e4164ae905f3436d387cd0db4ecda9a0814f9a4169d393ec7582844fa7251cd31991478140fb02a4169d0f5ac1421e53905089f3ec7583c85134c1121449f1861db01a1eb5bce628df905b4e1732666fd4d66c69cf3ad61ab5367d5123ce4ce412034362421df6ac226578c71aa51cfb1ce0638d564cfb1cedfb33058b986ad1369c484484fb64e170ed61c3ecc2886d931a728e1f6dfc16a6828f1fa5782c3b6030dfc164830bc36cd844ca387db7f058df920c0b0dad6698578e717309f18639c6ab267d83c98a3562e6142355a70db1bf30d933ecd30af0ed3ec1e4c504f95e3ec1e4c534d6b79e651df37e20b69c57c999bf66c3be6fd4d9f544c8a30e64c76c820c313e2266ac2e13b6fc6ac21d9330e332899ab058c5995152b529 (by decide +kernel))))
    (replay 9 9 17 0x8156b43caf94766443c2d487a8e08f51c82d0f5cc628066547815df24143221977e0579d0f5ac40a3bef990cbceb5813e21e0582c4cdf342ecdabe3362be48241685e6566cd36fcad4a430e14221e62ad61bf0c579d6b1d6afa526a851d3914735451c42e1d6f986d8eb0d52522750379d475ccad0ef98a998f9902c16099be679d2920b266cc8eb2b4628f99e74163ac7ccf3851cb51da3328ac16509aaaf81b6568ac98a9cb0e7c91110b90f28e9493903b4f3ae6a68890f9a1741651cf3ae64e8c39473142e6a694720b3e6815a715f1bf4a42063ada751de715f61cad3e420b09cabe43da7102b4ea39874552906fce9abe43da730e0b9b0e4070b9f340ad3a8e14757c62bce7c9aa444133193241266cdabe51d2920520551c252326ccc0aaf9f2568af90f28e2be51cb5a524e4c520518a18a5ad4710f082d0333260c43cc1b26568c53e55f35488bbe7d83ceb9844c99c0a79d394a4888814999e72842411e55f26679cad13a61cf94342be12979d730afb0a13336c2526dbceb9a9a19333651cb512726666469869a1b33285d030f9206f393a32666c51c87ad615e85c43de75cd293b457c82cc9b0a3e6b98af831d3b64e0513961c1f686d0293964c21e40d2902bc61a1e05586503534f9272b9bce0c2973664c39f340a1472e676843ced13b19bce94ad66a9421f235440c3e5e74e50d1291aa1f63ad392220489da9c8489aa4cc88b4e51c35477d392b212121f0289d06a95e30c794a488ad60a38750f27c91530a9c91161c1da9c9470750753b48684e9aa3561f643c75b4e51d4d222b986a87690d4e40f630c790a2949115ade73151f (by decide +kernel)))
    (branch 182
    (branch 124
    (branch 167
    (replay 9 8 16 0xa38f9b3660c6190b9e73e660cb50c3a3e3eab986d88f92979d131872be089c1694836e0b3e68fb36908868869b6c1a7230e09d44d9b047d391e743d730fac1679c2d5ab44c3ce82d7340c2be28e698b993e1a62726389f3ee4117311f22a9ccb2f9b4e3ca4ea98c6ac2d5e7995f51150b98fb7cc5cc7dbce1544ea3f2cb2619386583354a11610d322640cc19150699034e5212841d47904789f44c57cb981ce3d88713ed3a26f38fa881436c69cb2d3a170af1a747df366d211e760c1b651d7320b08f85d9b21960d4d2d44e98a2e644c2e60af534b0a4e6d96a22a35624eb9bce0b993b4066390185a8c544d2979d9339c1275ccc39b779c4549385cc1e53922a638898768f24f816a74d2736caf69df30f29ad61d933ec6ac80d0d9ad21b2e64c64830d9ad6ad130664db13e1da578c580c43682c62ae6f39f6d39058d5b0e4167d902932c36fa9b71ab1a74367d85ccdb1864ed0dbeaf3b268786ddf52c2274eb0fa885d0dbeac9a1f79c85db71f51ab5ce0b0d58d58db5cc1b6d3b0e5a8fb7cc7d464de70fb7cdad40c3be61e0b075c823edf319385cd386e50f30e57c6e4fb0b513a62bcec1821e944c19289732d4db0d3c166acc19f630e66cc31d7028759031832171932e62e666d87664db0c9c2e2e630e6db328196b328618758c345415f665930b99b6d383326dc1606651f36c57b4ef986dc2ecd96a1bf82d0b9b727659484ad (by decide +kernel))
    (replay 8 10 14 0x18343c18643687c3ead3bce15ef996aa3ae60c98f261849df33325aabe3061f3356a3ae61f585cf9a0b0f9a0b19939cb503a93b34ced0b536d611f310f3a6c9a0b3555f28430c584e73a62be5a89c880d0fa0b51c43e82d4757c9941aaafc16e9ac25089c911315870b08d557c1da30d0f5cc444b097361d0d034e879475cc22a60c76a1e462a3ac228e252afa72354a10a393a2be41661c61df33cedca5256902874c9db0e878815ad51c32687b06629f61615cd058cc9ce20b2c2619424165849d0fa8c19f533305866d229f582c3ec7d4db485f310ba1b7d5e757c7d4485f31f579d732d41f67cc77cf99d6d3889c163be3ad05a8e075abe15f2c26d8eb5ccb519b3065ccc37d60507d89dabe30cad0db0fb57cb513b0b51291e52131419357cb513a28e275e735488899619120c164e8afbce40a79d0fa0b20b43ef98c51f33ce87d034856161d1f (by decide +kernel)))
    (replay 8 8 18 0x7954d6e43551511f21929a8788cc57d137d421e4fa9954f13296a8fc62b094205ce590d31bf3e681b36578c39865a8c54e52105ad0f28e0af51c2d47da1eb982d5730b9bceb5a3e13e19b2e685d2143d4f08aa8e3266acc38fb43c4848a8f392143d4f1ab19b30e6dd2147d612841471e743cb55842843b4794e4c50b5272994794c3a2a6a822aa386fd21030c8f0dfa0643b365aabe37e69ccc9870cda9a69e170db1f50a39f56acc3c32b5bce16a35637e51d9b534d38faad702a1e22a40aa69ce28e28e32699b3620566d5f12720543c7cc2843cbce8155f5ac9f14d12119b534b5c8a10f5ac8ac8222a1b730e66c6dc34de75ae194866553ced26513321ea78a6a42055355153ec13e5a90f14d1f366c4ea0602860566d4d13b2be40a9959b18740a79c9959b5ae194851f2b52907d93a31511 (by decide +kernel)))
    (branch 98
    (replay 7 8 14 0x44443c4ccf3a0b57d4d6e4c388f911252b585a83c89d2b42743ca5211530687e0516a3e65143546189f1cef3ad69c91153c074ce7437029b61d343702b367d45a853c4851f26629ea390f814fa879e050a7b36466a3b560d21f2d3bea5aae6a68a2933102a1b69c34e73890b364ee0b53c51c3e53b1b6c39159470efa9acd8a798736cb5034b4efaa72252b581a4b544585 (by decide +kernel))
    (replay 9 9 18 0x30e60c85cf9a0b66d4f2be1e582c29b22be6a382be33285cdb69c86d0b890a1f86505b0e8783e5f31b6a39da2be20b47c9c8d6882e055350f13913e24585c64cc398379c91519c0a87986dc9aa44830c45461c0a44894860cb9a9a115306a7a724496a2224ea1a0b9a3e6d8618579b6af9110890df95f03d95ecd89f34c57ccd987584ed0c3ac28aa5221e13a40d1f30637e8a84ce171df82c4cdf318379cb5082d4d454454b509088abe608936cf2b32222c396a29a1da4cc8a9aa3cb0aaf82d59920520586c8ad0d87d50f2070b840e1718386cfabce22adbccad3a1f06a96a2448881543c9aa36ea6a2a60e0b039e0b36e60c1f336cb56654d0cc96a88abea7890902905b568a876864d5f2e61b63ad832245cc1130cb06d583a8892e61f31f351cdb090be685c18e4cc871212260b66cfaa9e34e1d44848957d992d413366c4cca38a3899abe5ccdb664b519939c1059d33ce6de056e482c999b729efa8a32093a0c329edb89055f1471ce186dfae61d61cecda9ef9851d05ae6186a7b563eac18f206d9121b63a96a1ab3e66da2a2741b64486d8ea1b64e91582c11e35475cca08f36e0b1e587584f92b44548c532b3622ab9886c7960b11526626669be6cd9d308a93310f11547de56e5730b508ab72b99aa7c8cd879414f2661aa8fc16dcc0aa6ae69c8448796310b593328ecdc8a7d529074db93366ad2945411f5cdb9102b72266c3a1a3a66ac3a6cd9b9099857a3e416a7b36f983ab568a86db32569f20c39f230e8a919915486190dba510d5b366dca385aa3e36e1a6cd8dfb5661d15995e58c44845ad02a1e3261a6455ab306a3881434c34d470af1a6a7c327c88fa52cd86ab0f2289090f10f14f2d669b6e482d381a6f984e8d36dcf92654a59b231482cc9877d4ed584a1 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1207 : Impossible (0x1000000000000000000000000000400100000000000000040400000000000000000000000000000000000001, 0x799e0f33c1e6783cdf0799e1f33c5e6793ccf17d9e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 300
    (branch 167
    (replay 8 7 17 0x44d990dc8d37948a864cd597353437261c6645cdf30c585cdbb3618a355ab5b5133e4a105b59916d4e4a116b2262da9c98a3552109d1ad31511069cb518a90816a31450ae64cd991131a64cd873ea2e64845acd388fb3661c909a64dc5fcd38638769a618e5cc51cd340d6b285f377c142f99159a7062ae6bf8d3b0ef39159a70f9c327d56b66433611f1ce3e439cc579d731a71a6c38314b5ae690b0a37218a20657c7d8dc9ce8f9221f63b4998868ed47c3723b56b133076ad672e191f27d57326e819152859982de50afb0a2da4dd871cb0a39cb614dba9ab9890890b0a4443ec758d329ab9b36050abec998787c5cce9b4e11528431573222bfc2e25151c0fa5085a8c52224fada1869b83b42e66d88a9ce27cb518ab693769c11215e40ca13b4628448c54dc43464c40d853b451cc579d6b80ce9 (by decide +kernel))
    (branch 257
    (replay 8 8 14 0xa11ba3a49b8508509ba23e74b4e0a11b674911090abe08f9332855f3a46a91164d6d0c99d216a31474a222b60d5a26b98fb51c43533015e6d8eb6ad730c51ba15ec99f64cd1f4e585062850a426153904ea1a315111a70e70b984fa067685089f15e314fb0ed18a7385a91147da75b4186c9a6e74b360b6b362b2d39d20768db3151f1ba0e90db47c39d130af18a7db72b686a8c521a15e3569d9ba1aa314564dd47d854e4274868c509118a74a22c383b43b4c521a0a15cc4858505794224587375390769373144e4ac9ba10f30eb99130c5142f3a1a608af8898c566ca3851cdd18ac39b91990c56ac44c18ad3ab6cd857a8e818b995f0b515e3ed470e7142868b9850abe372a3a0613944c86b0ef3849c6285a879182618af27d373a4434628e94456b (by decide +kernel))
    (replay 9 8 17 0x8998726e1da3750f0b51ba276749f63ea81ab210f2066e8608e94356b050a3e44cdc866d0319b3728690f5ac21e0f93146e95e89876a3ec3866c8793730c13e47cd39d2c38878cd90f40d6b4856d039d131f70588991f1f6f992108906d9132425a98a2427d4dd05aa2616a86851cc39333e461cdb374a10db3542be9994723e4dc47d87039c23e454a13ed6d81428f0589989986e4911428fc7f0299b794fab4e4561592851f07d8d31827d5a761c99afe748314e94444848882428196a11230444cb51210a3bce5a85abea818a13b4e91110eb0a12226d9821372d4e94342843e6af97f28e4dcfa9d221a43cc11aa6ead6ccae60dd1b93ed4d0375b75cc7d43b4c15fd5914714714719b2e705b32057a263ec819da4cdb757c565a714715969d8703b4c38fb64cd3818a7db361f6dbc664f95947c2062068fae622a31445481b960dfb5672c819228f9f661d7f3a447c89847ca111f13e629f618a999b910f28e15e0698ccc532615e15f19b6e18ab6a3e15969c66cd3bbe9988fe2b08fdf322b79d1f10d1ba1823751f6de1d1474d70b881547147266d5879421adcbcf028dcc2e08936c3ecaf08908927ceb6ad1f060a1a3743546ea3edbc66dfae60db226b98638af0c713e3965798a35436f0e8dbc2edf8794a142e3159b3ec6fc315f50e918acda66bf88686087d9aa3e87c92121a1f4c508ae1d3ead38999b615b266739f582c36c51cd30c544c99b562b28f8d397f0f9b4e5fe1d07c9f55ce0b4ecdd61d390b51d235a3a4c544444c2846a85344490351cdd18a9088687d50d31448462890873c3ac39ba9c862862848851c3ceb9a4ecc80f273982db8578488a39121e4d36ac9f3b5130ed1ce868908b99ba35451c66c57d7382ced1733363360f2dbabe3be5cc9f315030fb18a22618a69ab218a565035fce905a8e9315115ad85 (by decide +kernel))))
    (branch 204
    (branch 110
    (branch 181
    (replay 8 7 15 0x1ceaf86144882bd2180d9b28e7d890a1e09092969d0f1471293ea9c843657b0a15f01a4edf890848b0a3beb0b6e89818a3b4d349c49d131f543d7f1210d30938d33b51327c7d50f4dc0c149cf3abe0c17ccf3afe122305b7272226284244e90a104e8c31da34d27245594341df3ce6ad270af1d6db93e0a14e44e5b709c82853983522a4eef9f69085782763127d228bf850a7289a5248a09c9130289c89ca8f069f548a9089c9f5266ac8608f39427d440a28f05bbe87c485e79152943d731f518583428451d210485df82c242df9df7cd5b2c21d2bfb3612127204fa7290ab64cca384a2afb6e51e3f0af28f0f818a9cc1a2430c8faa1987c99a1ef9877d472fe142db877d474841df51d2143e0b05a8a11aa9081da4f9333eaaf9472313ea5097f3a5e75cc2420b548450a72af89cb7e1a7484faa1e1d228e90813e938efa8e908639d224287b4e14714724eada420b551ce96fd9b80d03 (by decide +kernel))
    (replay 9 10 17 0x6d82428fc3a619610768eb21d36c7db264cc43aa68e940d8557c3ecb09372261a619357c769b63ed1f11330a2b2faa0616144c74a66bf8899030899d216a36e61a428f9371bf041657a26dfa8e4dc82c82d0eb263269486d831457942244fb4e4244c98a682bd13224948e912276b6e8f89c89cc168190691f4cd851210dfa8e898a3c0622640d3758435664d069b60c71df2bd391df64cfb0fb22643cc31e50f9614d30af1b627c8fa661858750309ba2640c99ac2bfb3627228e4622b27c94216a3a6944a14842d4878879221d38c451e51284db12112728e43cf95844a443cf919311511f64cd321e6d9aa1420612bc2bc36cc728448c6224e51e513a49052286dca299b4e1d22670b9371391d24ddb7034c879b66a843cb50878c21f32894290804fa4ead9f3289d24a299b4e10f4849bac21d22724cc87a52bfb36b984a4a39a73a43a460afe2261ce0af3ec9993e36c56487615390c9ca20b50db2bc904c322450a73018899850c356491077cf934c82cbf9ce11f266ac88f9d24849489485a8af13a28e4cc879227cc8a7d8eb24543643e07ca26a393717f4cc64d1f8743e61b944db5cd87 (by decide +kernel)))
    (branch 116
    (replay 9 7 20 0x3265ad4f39d470fb0a39ce81853d4734c9f1471f63548918218a1da47cc116b0c553d030ed0c52e699840c86ae61133be62a8eb584454761c2e666d3330e8f87691f16b40c40cc553cd30a78c3ab623eb698a7d92226634cbf90d05b489abe61cb98c39731a6a79372fe445288fa8a8a383eafe28e5fcd318219b1e521abf94f23e6993e8cd8cdafe47ca7cca819221474542e666e1d40c4544dd931875fc4559b34c60ca2769422d656cb6836db93ec1394cc19351d850f9a033bea38193864fabcaa3a0379d6b40d5b15b26651c326a3a2a3262036fd9b40d1357c79cc99228fb1936155f1930afa261392bc122ad906a035b5933ec75920a514068193369d9b47c79cc98915289b60489f68f8faa0621d484e74e55f089abe32607db270684e5131cef9b4e74cfa90d34c75857d130c9a8e1479952934c444eb0a3cca3ae0379c3ead384e55f3ea2bf01b7e2be18b228dccca51afa86e66580de740d6b06da6564c9040f29b63ca7dc1a81593102b2680c8a9a63ac99922844c1a23e3ac8aadaf9ca2d38b693922a13944c889159049984894711156cb6ccb0bb36a78a3864c81b4f2888684364521d40a226c9ca2a383b528b4e26621aafa5128ec9a3e25151c44d28b4e062c3b289288769472230ccca28f22932beab5a9ef3ae6133222ad877e650db3bf288a391557d132e6132a5144d4713319b14736c5b92084ccdb945a744d3953c5b48a8628509295b486891528b4e435134e51f61c99451c7d8c3a3e1a71b6c39734548193e9b80e728e4ddab3b46284a5730b5ae662a72899111871370d31b6c3885c9bbe6396f28893ed9347c7d415e7d8d353c6ac88a6e5cd151111113ec57c53df383464c7c9112417d57317347d330899124cafa886528be685d9b14f4dd035fcb5 (by decide +kernel))
    (replay 8 9 16 0x6e4b994714736cf9089b726a9121e544c908ac83e6afa7236c6aada05ccc38c397353cbfa729443055f2d461c945472be6aada899f205a9f54846e4acb0aa692898237213743d2110f0c393718751cdcca2f2a2628e61c5b50f21d9451f05ccaf4843043727c8c13eaf2a26db85fd591e544d150adabe22656db728e28e944874fab6ea7a06b09da508614b082beaca9a14256428e448bf9872e64cca144d392d4f92221da60a1a0a110d10d47c8a96a1428985855b11521e61d732fe2c2a793705085ce512d58744cf9252f2869ccd9a604fab69c9f62c2b984e57394408f96ab6a729445cd6161c34c6143557343c2255f0893ec0d528451c95d01bce142dbc3332888c8a14328a9e4dd6b4843ec4355f10d61c5ad13025169cb53b57305a8c13b58747c4a43ec434e99ce34c8991f0e71b647d6161c4a56b16b3057f564c5 (by decide +kernel))))
    (branch 195
    (replay 8 8 15 0x10d4e4b089c8d5ac223f1f26b5395b41ba1da3747c86ea424456d4e4222b69e55850fc8a14f9149b9612fe37421f2fe7d862a2647cfa81f52143f22a724456d9961916b272272d68768629f20c547c5ad213a43144ea22b6ca22da2da8883a462a22b58b6851d934af328a3c8ab0851d6b14764e5107ca2616a1f2629f61f33ec3540db2bd473e473a26f382d6510b5915ad0c11332d4434c508f9332525a8d504fa42629f621a6d844490a51314868869111f4d361466c8f9ba9cc3a13a1f53288887d9e76e444c304e923e4341f2444d3314914dd6153906e90d10d47d395643a444cf907d18a8883e460a26326ad88983ed1f10d44d3979c32676a6edc95958641 (by decide +kernel))
    (branch 219
    (replay 8 8 14 0x14d27229a5649cafe18256443d3910f4856b1612422e651c48494ad64cc9145ba3e9cb36139222b6bea0af1827487d97307487b48488a9e5acc50c9a3e4cc4cce70639d218e6a874921314fb56c9b88683156b21e898ada662c218a9c9110eb0c52bce909d18a909f62261ce0ed304e91d69983149d0e907b314af3ed1f26f19b721031b6b98d5929272484d509b9b63ac4843a48891326e1d644d216e4fb09d4cc0f2749290fb48488888a6eb598a21a0e923e73a66608578b0abe5cc19b47d3964c4e57f1391395fd330c52521df5cd215acdd87585 (by decide +kernel))
    (branch 191
    (replay 8 8 15 0x2b24444a444cc1222272454889d21bf4e4dd26e1f63743ecb6a5220d3ec889373a45cc43d37565938145b47d50eb0a21e27240dbf3746acb9894b36272444b0a8e0a13e494862a222e644418a638af906ab65ccaf39c834fb20628e45462a0d34ce953d931591d29bbe625223e4dce911f30488821eb58609b69495915f2230e88893929efab56f384e5bf13926efa88f9130dd40c31c8f8748dd40d731472be47c51c44c8f911206af9d2375331110db5cc8187c8819733a4d353c22640dab2b29b89493903eb0a8882e6d69d20638d593eaf9d24dd5925235a88c0a7db261da3e46fc315ab22a4dc6ac62a9e1396ac8a8c13e6999d2076a260dd27d333043050f4a43143149b9d28890366e17 (by decide +kernel))
    (replay 9 8 19 0x3be4dc3bead91f26f02928b7e18a2726a85a88f8c50b54849f1132065cc5ccfb0c522a7390b9e753c913a488ada1731290748d540c374e74855f222898948945734e488a3e24e2524445cd3947cfb26e2be444336819114a439c8192951c9bad61b94848883ec4a244ae66d877d5b22262a720dca727d87da2294a9e2524842849b87d4449053901f4e90dd0fa284d527214726e3ea230cccb0b851d6125230429f0b829e47de7995473a431451c3e8c53a5111bf1b93ecb986e97318a1f63146ea66878b98c51ba56d470dc9115cc3a4628dd4cc5346a8c51ba7da3e06dae6ad96d0db06db727d88a9ce74839d5b3542228998a23e0d3a9a8f90d28434e85d5b23e51c36ca3886ad6f398a69a9e9c8ac847d473a479c79d474e43a43a4c5446518141476fc0fb51d5b6e477c21a375396fd7302729955b66c69c99ae7058df9b919315e0f62dc5785792127cc50dd1dadf9335ce3347c484b985b52198c1e756db99954f26f188e994f1471e75ac51d731df4cc3546e93347c79c908d50999b612166cb59a650a9e9cc8a19b44c64d4719347c0d366c7cac2a793722228e33651d131bf56c51d730b69423a4868dd4cc1a75cc36cb68dc9f55ac4fa268798a16d2e6376450c54cd1f29e9cc8237e062a2664d471e51bf484dd66c565373eb288a388fa66090a8eb98909aa2b24a54d0b99372845cc9b8fa88b7e2521b9484888818fb4a5470c52229bad61b91b9484e9099915584f9115444112a69114a4484484889295acc553e1d6ad85 (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1231 : Impossible (0x1000000000000000000000000000400100001000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783cdf0799e1f33c5e6793ccf17d9e5f37c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 242
    (branch 176
    (replay 7 9 12 0x16d2fe4dd0fa330898c9a3e61c87d4f26f329159442e644ce930e4dc87d05a2a8164108991f4e44a25fce949c9b9210c116d17330e89a7249c16ad59b9486190b992124eb6893a6e115a1f5ce5110da3e4162851324e4de4161cf987449c9c85a921074c168ac3243287d05893851c66d1f2d539814f991491447c3b51326e27332a45905f5 (by decide +kernel))
    (replay 9 9 18 0x8f93366c6a8455029d2d397f0868e917343e7dabe23e23ecd84885794243c1b68f8eb57c3e462915031ca11227ca3e74ae6d383ed5f336bf8945a70dca2b0592899b47c8ad20890522a1b47c6e48664548251d1382ddf04ee0b0efc161b6a3c5686cfab4eb984367ce4156c2066e55b0dcc829451f80c49c37286e4121991443c8aca2a38dca76b9c3ec3834e7d896499b368f9b956c276dcafe102ca2905a71b93eaa392712ca2a9db0ec2a7216a4dc8f8508315213ec49c9da1a06ec32f39f543c48243c40c87b0f0f821a40e1d432afbcf01843e19396226faafe24228e89839ca3c3a2bf20a1aef8fa83ec818eb72e1f0488868d530450c3a1bb0c862bea0a1182dcc06f382d46e8a1874244087abe44a425a86a9422454caf398710f51cdd8640b56e4c12193ea50c82efa3e1b93ea878dcafe1aa2d46e8314d521a1f639c86a198742d46ebeaf3a3ec2a7207dabe43c8fbce436915019b799408191f57c43489b7266cfa98220357cfa9423eac2a7320a52b5816a908869421212d4434a17d4285152591e75fc2b4508c540c30e23e31489b4e0db57c98c34c8188f9b644e67486d3bcf2082430bb3657c815a7964b50a11032b462818a898d579cb594418a2b4f3c829461f3e44844a2dca1a7d40b536c818d30b5154a10b69420aa5690e8dcbce5aca223e4343ec36d1f1ce569227cb0a9c860cd385fcd39ce56a1f3e42061da8f92934c7388f87395a7cb2223e23f0ca1f0d34a435434da70aa23e40e1f3e4a13ea02847cae64824cdb94a2073b26b598386469cc1b0e4ca965f544c57c2e72ca513ead38dc8eb5ac64e1f47d391931cb30619319357d1f5ae1943e4ca9150da1f7d460d0f94710da72d39f24dd032d43e477cdba1f9942da57cb50316455b4fab4e1471931d64dde7864285b75ae590b6b0a3265a819b2d48142bc8196a56b4eb69f328a4219b77c285b72fe4a2d38945a787d153a54f (by decide +kernel)))
    (branch 262
    (branch 167
    (replay 9 7 16 0x2b6f9840aafc6305834cf90c54449c89c818aafc3a11ecd864d9b53461cc99032b4f92d56d48415f7cd3309bb4e8a87c9870f966c76a421f6356898afa0626e8a8af993336998d39870c39a77cd0bb369096a748132c36878fb1cec986287d96a9ca4204dd9343c3e9424e443cbf9391126a81f5393149053e87cc3ed93486652b52906aa1e4e51107588996a9c83b5bf1ce222cda420e764d333a40aa5081f644c57a42226416b9889b26878769d64cc552b45b410f30e61857ccdae6698899732bc891730af21e3ed930fb34c1ab91413f0bcca90528b26899429c9332d443694464d27266508c50a38938e71d6adb264ccad274f910ca51272908c98a3ad669ce922206a86ab4e132c36b6a9a5fc892d40e7224c38a3a1b266d397f090912146652d4ad1059a72b4bf93a7ca06c880af18ad3a1d5b416a94415e8fb370e9429c816a26eefa42cd80ed3e43266d96a31651485a73a419b18a909150eb1b664c9d5b511050a7216a8882d43b464cb566d213a41aa3152122216a74a06b5828539030e66c73b2732a427481ce908d564c30a15e5a9120aa356629429c9f21292b45a85a98a2751114722243a18a1f26accad3835474ccb0586a8e9139222274c55ad0364603 (by decide +kernel))
    (branch 257
    (replay 9 9 15 0x43a40a455110e91210f91f70ea3e13a4551182d8726e1114dc2224855b111088c3a90a3e4dd8766c0e9484fb2260fb66d27105a0624e898939f6a382730eabe1d20c77cc2bcb54859b47c16a8f99143c43d3709385aa3ead857cfb0b52be122284fb47e1d12121e8888c55f0fb0c116a8f849e51222adb364dce90a3a26142904fb25125156c9b9d24459181428e2428f9377cc0fb22644473c0aad932a5151d910938579132060c5944e922290ab64dc222909030482944db44c40c6d8fb57cb54e51f0819134e43ad1151e1d61da75b41d216a0b58755f0af85a8a147e5103b51f2d63161c6ac16af9a0547d0f4856d0a3857a269c864d473ac2be37475a8e39d3308890d0af44d3961c3ec4e61d1119047ccd5844c86c0a998d5a8eef902851ddf994758888fb87d870ed13909ccca94a2613a8685083a9ba275116fd2721d1471212414a5a71df2b6c389c84ec3a82dbf99503102a420868dd1d6d591fc162264346eb7e28e226445bf1bb0ccca21a44e414a50f6441115b54710d09d4441276fc4449950377d6d4855b0e905789d1932d48144461d4ca608939a77cc3263ae6577c30f0e84ecca81ada90a3ecd89390f4dd6b (by decide +kernel))
    (replay 9 10 17 0x2229ca1d8151326608793724e3ad2964451c8f88987da4f02a42b58999028f9a0b3260d222502ad689824e3ac49c6fd031d68fb3610316a8988891f3ad5f7cd5b48585006d9112427db6e8fb3661c4a4888938eb22290abec986dc0ed40db748488abe24e0d507531cfb4e51f5ac13edf9114dc1f63b4af8a396a11166d333a57f0e930e1d20a14e48890f4842b690a6e24261c43c88a8e47c9bc3eb582d686d392222d690a3e1d29bb4e16b16a74874a1f4cd7f5cc0eb64d5f10e8b564c4e457cb566d1f15f5fc0b547d9b2be21d57ccda4ead93704560b47c222cd874a763ac4dd7f51c4e488888b36adb0e139075a4e4442262845aa3e4459b1114ddf33a466c2b6868c38c3a8e8981d65aabe61c3b41d2759132d59b47d390c313a88b230290282b647e652d464605089c3b20a1a139645290eb0eb81511113073a1a2b68191166c06396a818eb4e411164d271d616a2850366d1f26e74ad61396441422be0b0c364c64d7f088a4e0c999124450c0a4545aa3e5fc23d4766c739d29988189d8b564c9b826e618b564d130d385ab26af9188c316acd93756c222898888888eb69c4459b56d8715f3269990288f93713922302c8a3366fc9b89bab61932070599b47c1da5090f0ed47c9b8e7866655ad2177d6d (by decide +kernel))))
    (branch 232
    (replay 8 9 15 0x1211390a149c75862a06949110905f51118143e61d44d7f0b58b5c0a4cc30e5ad133ea9cb2232288869d5b103226af937076850a3e4de655ac57c8fa2290ada07d902a3ed387da8e22622647c73ab63ed870dc9f647d5f4e415f64cfb26661d1107d86ea269c9210fb1d613a1d63a9ba88ad70181da508f9a173143ea2d4f92b4315114841aa22a6283ed2126549c8a95a9485681127d9da40c75915315390c99152063266a942326454819391aa62886c75a0b0a1122d5a2664cbf839cafc165fd032b4f90f92061aa31481a2a88b22a783e421a0913143e48947c8996b0ea7219121e608eb060b2302a22069e053743749d07d315114857308a8c11227c83a87d2054551111507d31494420544e33062a2705902c36afa9a0a39b78fe054161d60efc32f990cbce93877ca3be682c372f9a0b47d031b96de3320586d6b48585 (by decide +kernel))
    (branch 144
    (replay 9 9 19 0x9b90b9b70c513a88a9e436266889ab57cb998709955f2230186fe657d4222a79bf0698551da101a3e24ea79376fcef986508436a7a9a4e8b509d446197cc6dc77d8720321b61c88abe3be16a2842be7c95aa78a790dabe39d4d0c1445bf87423e4ddbf08fb0e14227d3306d8c718a285390ad1423149f3ec5aabe0629422d5cb39c27c1422d55f3366d9110a116a314e753e1764c40aafc3e11166c1d21d2579f64452726e0446033ec66d1f2b45aabe2e64ed8709d19b1da1427c95a044c698f99b67cae61b639d034e4b509c82bd13206569f2444c553c80c9b91319b0b557c9bab61612e722b0e02d4f92b462ccaa7a597d43ecaf822643cdb4a47ca9e18756c9659b47c0d3284ed1293ec29e87861cc73a67d9f29d844d5f29e1a68f9370a119b36c28457cc395a7c9f62be73b961420899b6ad9ba16a284e90508c50a13a54f06e8c5284b087c8c50db1f227c1f227d1531ca13a4fb8c5730a10b53a45ccdd1391d215b0db47d393366e80d2b9a4e15f2853b0db0b557c49cf9b361b6c3a3e2768786399121e3ac284939b6a795a7cca20e91f2568c118a1f618aa787d8eb56c1a57327511815a71df29e47c9b87588f93339d730fb173222a78b998747c9b8a786ebbe47c508508dd2224e8b5865f308793713786665111965f514f1a730e34e66c87dd349c69cf3a1e13926e7d52c9421ba878748ed53db75ce05050a4e61c49dab0a11270a118a2742d44ea3ec998766c02bd5f374a14e5293ec37437475a521420eb47cdd864faa1e43a7d47d50f1bf15b77c1da508efa653751f66d030878af0ea6e83a98231437443cc12751180d6b (by decide +kernel))
    (branch 200
    (replay 9 9 14 0x11157c51d1f77c49d5b0c14dc3bea3828e86cb56151f2bf0589c95b15b23e4dd937d41e749d5b2654a222a4a49cabec984ea222229bc060ad182df89487d9d2d381f6adb4e17369cefa8e07cae67dabe0c31a718a15e315733eca147d390c998688c0a326137075b4f0287d8c99730fa9d8c31d705a2a88828f019f62528182bc43c579b6a3a261932bf0da3e9cb0e13b23e9c860a2226e1114e43ac2445088898293a3e1da47c8886d8eb4a50f79d731bf087888a8e4a57379c5cd058768510554a5e747d0309d9110c71d68f90f10f10f44c44c21f0598615f2d4eb47de73ea9c82be5cde70a147e0b40ddf10d21943c49c7590f4a43044ea220ed2222be43d2979d0380d6b088a1a3b428462a3e37210d5cd5f2221da30c44c8a9ce445df0769228f9d222a31428451d4d2d44449d0ed0aa1443b4612b5294cc16a8f8fa8a21a740ced20b20b28515079d019429c901a17120c0642e99c3e1d22b46a850873a66a6c168aa5206ab261ab05a2a29a15503044c752d42d4554e416a9c879c75a3e1da93864c47da72d5033a44e4356d399343c4e528876b261db05a06569227c83141f43a9428a89d4454f (by decide +kernel))
    (replay 8 9 14 0x2e62e6bf834eb9a2619b30c3365acc31f248a3e1871295cd13057cc73e51f2845fc80c7c8a147cfb4e4444eb0c314f30e3edb922207d61ca14545cc5fcaf1b930e4a2b98b998740d4f10357c66c3eab59a75cc2d6326a78eb1931035ae0379c326a7c2e0db1863ecc71d702abe372c3a3e23e34e9ba2a5a8af97330e30f0f83b4a116a1ba2d51f5ac2d422a5a86397330605088cb2faafe998444dd19347c44d5f0afa26bf84fa6e61c51c62881a524442e6f389bb3701ad62be17351cbf887d472fedc9824440b540cc14a5330c50a11f67c8224f908907c8a39b6d3ae66e83e5a73151322212940c85c61db90cd8c9b0e25169d7336c66cb98b5b0e619332851f1a73be2fe2fe99b7207398a0c54828f862ca26db4eb9839da72035ac82c47e5136d8744cb54e61d (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block832 : Impossible (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 224) ||| (1 <<< 238), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212)) :=
  (branch 276
    (branch 186
    (branch 110
    (replay 9 9 18 0x1e523e4444cc51c82c3bea39337cda71df1da2da7455b6dc69cef8a28d58cc76bce2da4161aa245f369c1aad3850c66f3a3eb5889876a1e2260ed79d0f51431c31c31e3379d1f1456147442854540dbf093bbe4cc89816af38af51476a3e40c1d149ddf22614228edfa061da40d1f6de1d031c355a7244c54457317309dba2515df226242744a2a3e3a2585031df3a288b0e37e062c0ab9b4e2666fcc3876933206bfac24445ccb5888b0e4cddf10da3e11324e15e8fbce12756ca3b6e04369db6e8fb260ed23ef3a8adf8908c98c9a26639331d6d3ae661de53a464cd58af85149390f69d47043c90b5689844cc0a8e8186ad131ab43c44c57a06a28c99e71d36dd3b6fd731470f2b2649dbf1ab11324eb9bce0af94764e05088a72063a269c818a89a72a2902a7612177d275cde73a6d38f28d5a8a49d7f1bf2be13a888354efc0a61491031d13276b98afc0a90b6e11328ab9a06ad830c5aada3ca488c99e71936dc1229c8f296d3021e531cc09229384e89da2b0f3adb05922878e98f39f304ec6705b0257b4e24218ed58f9a1e18e1da1da878d596d484af21b21e484c310f12ba3f7cc8761b3a663a76db8769d10ed0e8b261227698e9d86ac07a63a7676b02f3b7eb98744c0ae681a3e1df51c7cd7f021f059d377e050c09e55ccbfbe6d3824ef29811bf122a280c78fe430e8c862be4ec44c579b73389d21e3a218e2758147e3309cc8682cc0a2b95e0569d7379d331733be15b2e64562e705a2686da77942658fc40df356c8ad05ae615e2da8f8a3a26e9ba20d3a4e28e74cafa26e8ac2226062a722451314749d730914cc44dab11374d4561cf9 (by decide +kernel))
    (branch 116
    (replay 9 9 18 0x2e62e6f38b991f1733e450b0e17379cdb83adbf61d6111f20661cb986dc62862a8e05cd2779cb52423ac48a3e7c911815a726e2e65fc9b8b5a3e4cc6fc86d871036dcd39377cdb914716b49cd38889035fc31c908eb24e57c888b989cad68fbce13951449cb50c531c28428469bce8f91108f96a31456a423ac81b0e30e5fd3326eef8a38ef91357c4cc15e31545076876ac2dfb26a3851ddf49d730462dfa26d58b98b5818aa2ae639d390c52c2c9b72f3a9e0c9a26af831539082d4f56c64d474841df82d5b4cc314909d610da9e7c87cbbe93ae6d38d39059f377c69d6d0d59bf5844167cd0d9f2d38d3bbe20b436d59a712cc16ef860c3e5a753cc54e51361c77c6fd731df61c2be61d5b050ab6efa42090ab6dc844ced6fc1da89b0eb08c99871873269081da3ad1357cc3ac21b93ec31482d215cc7587d890ae60d5484b98484d556c629a6244314eb3e5a753db71470a3bbe53cb9b7e69c48487cc1ac2c3861547090bbead83beada42b996119334e6fd4f6dd031473260a2ae664d476fc6aca3a0b0fb21b1938cd737cda71a73be86c4569c99343e2e6d3c16c3877cd38ef9a744d19a4224215e769421831d63bea7abe43682c75ae648b6e1df21b3bed5abe28e2c251dbf8cc3727db4e3261f6d3ad628e326b58c987694743ea28a3ac2df8c98dfac2db928928c621212bc939331d6193944a79331d649cb50b69da489f2d3864d6b19314751451d616fc51b33a7d69c69c3b4908eb6fdb78cd7314743e327058c9ad60af0af4ecb6862a269c836d471d62e6489f2d3b0ef3a3e3960dfa4ed59931da24e32649d8747c1872b4f94cd6103e5ab2d46284494d34e8f9035157f1214dde5 (by decide +kernel))
    (branch 124
    (branch 86
    (branch 167
    (replay 9 8 17 0x758c9b0a40c3261d705bcac38818eb6dc30ef28dc98782d830c71870c764d210c987d97331c57d3379c2bc17382d1f31d870af0fb31cc3be69c9d305cce9b4e7d87ccc9a4263b6e3e661cdba0611361c7590360d5b099ac26057f1931f3416c187d8e774cb98c38ed4e418ac38b980c66d9733070583eda77cc82dd361d1f1f31a744c60cc99d31b9193306d3be67d856d131a73ed870d39df3ce6aae69396a10d9f6b987d98364c436c997317323f61c62a26d59d31d30579aa27461ae6db81b6b993b30630c436d39f6dcbe6878b98b9b061f6f98c0b0e64c13a27d736dc7ccc99b704eb4e60d8774ceb064cfb14737eb98c9a1e2be3ec87afe142db86389d61c436af8af89d18a64cfb0d51d6b9b4ef9a063562e6f38b990f3a6d39b70c1ac22762063ad8377c18e1b64367d9832bc818eb7cda736e1d6e9b0e90ada14764c57c7397314716e39ce99d64cda71ab3260a393369de714734ef99ab1ab139266d3c16b998e1930b69dad59d3076adaf9b72878ad8d3b563ac638b6a1e4cc275d361c6e451c5b9d62e67cd0f6dc18586dab0c9ada356adbe617321ec98dc8c9887a26d5c360db0b998eaf849cc9c367d87d9d627d86d0f5b5f369c43a6e593087a264cc4af05ae686c0eb1b6b984ecc743d6d436f9b4ef3860c77e657cc995e705ce0b4e417336c7d8eb5b50dbe6d3b0e32607b1d6f9b4e3263e686da761dd3099e1b3be82d7318557ce99871f30f99f6af9871d62e687b4e2ddb747c91 (by decide +kernel))
    (replay 9 10 15 0x794e8843dbf08793369cdb863b7e8f8dbabe2bef28266d3a3e6fcdb85a93b266afba2488795831a736e6fd731a737e306f390eba63063ac76b6eaf851de5306c3ac21221276acc187d92719344c57d3320660da70c1a7630c898eb05792769c49d5f48481b6e2424166dd13306c38df987245e556c0c3a66b0bca6043a26384ea4e61c44c2bf059b661d1f1da43a99922bf8c18c197f3ec4844846ac6ade747ddf57c56cd58ed087be62b64ede747c2b6f99f6b0840c9086385aa42f3a3e13b31cb0a1e51d730898ef96147d930508c29228f927242ad863843cc31e52bc758c75848fb064829641f64ed0f24213b1d6d3a3ef3ae606d847b565a89c942a38fb21f34e4ec57c9dbbe15f77cb98af8fb2e6b0c7e28e1b631c939931d6b09a786d1f0911ad44c36d271d60db2bd210afa4281ab6f98818d5a2609151cfb1d656dd361c04e4b0bce8fae61393a6af843de736eb09f6c984ec8992121e3ad7304e51f79c272f399357cdb863863a4ef98db9271ab36eada4274c879f6d38c284847cd2756c30c758c99b786d1f58460c4e55b0d596a3ac63a8e0b99b63ac44c909f356cb54368fbbe063a722be48a3e34e908eb74d878156d (by decide +kernel)))
    (replay 9 8 16 0x3022fe43c56cbfabe30ea39837943b4206f2ab66a847cd50c0869bcea7afe1932fe60c64ca79832fed5a2647c64cc197f43c5fc1f38fd0da8e60d1361c60db72060c0ac25157f614ed14721e18379cad99309cab6c38b99876ad130a395f6ac2be64e051737cda71133260d3be65cca336d870db2b618ed58afb261a75ccc98db61de747c57c48428ed5864cfb69d0f36e40d730a39a77cc372226d59a636de736ea782e67cdb943c81ac2768af97317315f64d4f15b28e74d870ed3ec2722e687b4e1dadb843cd3be674d8713964c64cd398713a34e2bec98aa818af973087ae6c98c093961de747cd55b4a114723e6dc51c998c993374cc19b757c4e457ca3bbe1397951f36ead8b99b702d4758af5cd1f21ed3ada2b63ca226a2afe2262c2c195b17317379cefa8e2415cc0c74e59343702856ca3bbe2e628f0db4e2e63acadac2f98a383ed5f4e5e747c2c28f877d733e6a3afe28e60cad8898eb815d35b5871830d398779451cc39837cc0999131a64fb4e60d3979cdbab63ca22240d45306bf844d4714d30635573105875a1b69d7330651e0518774c51c3ac43d3b0879031d6efb0615e34c5aa8e28e60dd361c61d7f06dae616a1e50f17340c0578f627d3951cd306990f21c5783d86b27cfb1d6d3be615f2fe226d3be664c61cdcb0611f31c47c6198311f36c144eb23c888d55cde70899424843c89d6dd6d53cc5 (by decide +kernel)))
    (replay 4 8 7 0x40ca796d1426e52102856d31511 (by decide +kernel)))))
    (block1099))
    (branch 186
    (branch 257
    (block1122)
    (block1147))
    (branch 192
    (branch 110
    (branch 300
    (replay 9 8 20 0x80c416faba6c387943ece9c0a4666a94747d9130a26608abbe878e9abe2b23a6a2a3e51c74c909f54cda706dd1f3a67d5a705651f3ecc18aca7705a1f61c3e6a287cd458ac36c759b73a61b640ce99b71d34ecfac2ed388f90c8a3890a3ea2847de77d5ab1471a71a7276f38818eb15e69c3b4b75151f7cc28e4cd450a39a7515030c33065148993b7d6171470242f995e2dd4547db78cc28e74c5645ba3ea2c3edfae69c87c864d1f30651d9103ada728e3ca51cd38a391f87df56ac43efab6e11f21e484fa848547515ab1a74cc819b785c4cc13369c40e1f3e47da8e2063ac28a57a1743ed385a8eb24240c1f6d3a8aa38ac8f946640db747df314726609cb4e51cdb9f63ad1f13303e4af266d39b747d3b82d735340b56155f0c516a3324eae68884ec4ed73534275114dc1376ac7cd3b1f364423e4de1702bc9bb56a2be6b984dc5ce0b0a38c544c9bbe674d4561c5cc5cdf31737d5333e413ad6a222052be7d9bf1154ec2763e679ca29f68fa9a22a47c74d3b1f52e647d4d30d595fc4162268fa8e354416a39d31f618751cb99d347cad1850c50c544c18a89a8ab997f21a0485730638d56461f77e0508c60b1bf8650fae6615f30c9bbe7cc7cd031df1861da30c6aa0719824318c1687c4843ac6a947666195cde7082c87df369c7cc24319b56f38f988663379c8fe0b43eccae6fa98747d3917317347c21ab997f030b05b4ef986657379cc3a3e9cab20769473ec12151d991477cd03089a8e1dab98a3a06f398709087693316e3150f3ead3890b7e28e2bc62bce57cc3a8a4343544859921a33221e40da77d4c3a3e9cc0618a274275f50c513a4de034456b (by decide +kernel))
    (branch 172
    (replay 8 7 16 0x4a5df64446305a170dba3e3b447d452524de051b742e4ddf55cc5ac4a40ed6ac4344a50f8148fad66fe3118712923eb5c8a36e61cdf88fad6faae613b07cc8a8fb0e40a99847e313eadf85ccfaa520b9c16cc8b9a457cc818dfbce7d47d58747d6b615392651330ed43ce99378142748a9376fc60cdf95f26ec38af876b062526dd6b16b306c39377d56109b869a3e455731730db5858711f0f3a3e4557316161d030b98b0b0ef98dfbce14d12912947de75cc16127227d2957c82cc3893bce7393764e053ec2e6769f50c89f7029874ec3eadf89484edf56fd4d12711361c4e46fc49e054348a9ce3ce7d429a86c0a8788a98740c534c38dfbce12753482cc3874cdfc630bb2679c534f3857c6654d2259343e053ec455029874ec9bbbe1156fcc389dbeab09860f3a1e4e5295ad7f (by decide +kernel))
    (branch 268
    (branch 181
    (replay 9 8 16 0x3a233661d610c5336a2840a7d547306f38225b757cdf8878c1abe51c60c22547995df664664585df3067d9370efc0a3a2c3851cc3c0a26e2e661e059947cc26e87987814896642039947d57305cd5f2d4a6912ccbce8fa420b547c6289d4442bc93834c75b6eaf9870af09095e56b3624e2336dd5f1270a16dd9b27c5ccaf8b995f795228ef9e71e7915213ec5ccfaa0b20b20b242a3bbe3ca7d5b730e3ca91477cf2beaf3a1e30e18ecd87d5b723179d0f5fc48487a6e3be82c35702a423ac66c9c87d87db36908eb7ccc389085cc5cc75c6687bea61de747c13a66e053ea3e722a221e551cdf9f51058938d30c53ad4777d9b1bf1df7d4416485df0efa430183c9d6cda3e3ea9b8d5afe61c7945fc9bbeadb8796451e586c6fc9b91f0bfb564dc8fbca3565fc5cc75a3e4ddf58cc1d6a299980de799451cdf8a39f644480c5ce1f41643e4eaa3bbe879871df15f28e7d9112414ae21b9047dbbe4fa9d63313ec664460343de70d582ddab1f63ad4777cc3877e1b05bb5637e51cfb1130fb51c879a622275c662264460379e6513330e0c78cc31e6579c82d0f5fc82c24243d4777c3563c9d64ae87c4e4909118cc28e3c9d6f998707d88145543c890f20f27580ed3262a9121e61b9944fa18e27caf3ec5ccb70fb30c88816a7d91215e3ccca1121e50f0793ae3379d1f64529 (by decide +kernel))
    (replay 9 9 17 0xaf8948e99bf5cc5ccd53ec28eef84ccc998320b1bf1f342ec9885d05b3699b0a7c87d8cc8dbc363addf13314737f058f9ba6cda5289abe24257c7d5bf14726628e60c99b6e2261ab515476fcf91ab3a611377cc9a8e24244db7147147266dbb363363ec75b7e94ae6a68a3902857a523324a51357c30e629151476644e9295cd1102d5212051870b530f02b22e8abe02e6c8a453ec7596aafa521031035cd5f05cd5f2d49158748545080de710dbcec883eaf3cca91479d91242b9abe6a8c19d326586c3ad8520b28e1df3e49487c929242f9a0b6fc4162dd130f92427d93320b40db766c64c1f31f619b6160b57cf921715f18660ccdc1681b7e32640ca3bce3263563adbf19320b6fd9b4a5911473ce1dadb8fab7e336242db932b7ea28a384ce176fc60c6386aa422424eb6e36e1aa40cfa93b6fde73e479c4670599b6dc3eccd8eb6fd295cd4d1d337e60cd6851cdfc1614777df31216dd9b0948db93adf87593b57c6dd9b7d4c885a8948f224451c9d61d1147c3560b513adfb3660c43d7310f4a54d0af89d1e5114dc1216fd731290a3b7eb9b5a075b7efab0628e1f351c51e0b6fc44ca39036dd9b0e9a261477cc4860b66c28e7cb06c38a38a39836dc11551505905a1e3ad9b1b7336112878eb7d5bf0a3a0b66d874dd6109491157c4ca7d43ed0d9ab61cf920515f1bf995ab3ea94bca089861ddf206a393385cf9051c9bbbf0289b893b7e37e8793385d2914737e09ca26948939f2a2849c8f9f2445031111273e418e89895d1327c7c9114a53330e08fa0661cf92229b84e52730e12730e7c8939874a4fb0fb4dc889030a69613e418e4793b1861f23ecaf07927d292227d53385df366c26e5cc5cd873e44448150f266455296b41871470b9c668fc2e2be2e68fbcf329f228e49c22a89b7e1d32e70ba1e10f44cb9bce226c38a69114cd296457f (by decide +kernel)))
    (replay 8 10 16 0x61cb9a3e60c584b9a6687cf98140c377c88888b0aaf93718326eb08416898fb16180c9bb3660c4cc4dd615ce050af8fb0efa8eb991f26f32851ddf2e615aaf81aadb9838fce98df905bcf019df43c1e743d730dfa4e43ddf3ec9b8ef894532c1674d852e68fc0ab5c6212126ecd84dcc39f2b996b173406226b5beaf28c38509f60fb4e55f0c38ed0b9a1b79d031f63ad2890599b2515cd5f4e51f22204cdf342ecd88193382d5f051c99be685d9b10f26621ea3c167d9d3128c0a20b326afb0a8fa9a22213344c81843c47d933ec2d503266c2a9abf8462a3a4223109cca302a428f8bf9df0eb47c2be20577d01b3674cdfa4e3be74c99475c168782857379c49c9990fa0b0c379d0f5fc2d40ab029e72851f8c5295ad91 (by decide +kernel)))))
    (branch 155
    (replay 7 9 13 0x7d4c3861889b5660c40cf9b361033e6cd9733066da9a508d58db4340c89f68a88a96d21a274f9284449aa01a62dd0f5148a90310360d4f3e453c21ec998310f0eb6dd9b30cc3ac21214a45fc4e81e89d0a29a63ac9090351c0f22761960d4f1867c9aa444c5 (by decide +kernel))
    (branch 191
    (replay 9 9 17 0x1731137cc619330a79029f66aa2a1e799427444c4e9ce14f2264ccb53560506654d1ab0db5cc61c2e17336c1189f544d99534c379d0f19914d85cf986641e51f7d41b657d1f15f44cb9961865e740c0b9a264627dbe6a6a662172d4332a6a664e82d50f0faae615e27d9b40d453b440a61cf9a264ec794416d5b721877cc74d0b9ab30e31431c51a8f02b227d827d1320628c27cc33b5154a427462a2229a29a628ad11318a6a9b70628ad436a7bea30a23eac877c3547da2a1f53550351c999b7795990ad4362e644c8a82be5a9aa584ef89c9df31472cfb51c998b9a3ef2b0e2e661c9653310330ea38a38a39ab5b441686d0f0a7a1ed59332b44ec1453328e62919a3efac2e15a28ea784e8d52b2b98568948b995a3144ea9ec881a66a9611853147da8e0a398e898af8fb2b261835462a8e69a9e4ec3143ed47276b987d8898c3276b9a662be56418e898c35849989d9595cd1f61c3563565aada2c25cc3554f30e4cc9d0a39732d45cdab23f436c39332b44ece59ab1ab1cb8fd0db0e628d593b2060db40caca1b5cc5cc9d88790386d872668fbeaf38c882b3229e53ec8f90b92724543ec3a2633699899b227d42265083c98b3ac822e62e622aaf95a2723a6454c515ac38448c50ed16d49c57d152b4fb21a13b57c36d9b057cd549c8a9f65ccc383555f3365ccc3a068f83a6898fb0b99b630c738fb31545051cd52725090d086a720b9a1f44dab21747ecd8fb514c534c186738e9a3f3564ecd32453ed1505a94722a22a9c851d1322a644d5284454ad15f34e4447d5450e71868a830cb5644c540d4f0ad0b996a6290d4ce597ccf9 (by decide +kernel))
    (block1189))))
    (branch 162
    (block1207)
    (branch 204
    (branch 172
    (replay 9 9 16 0x32687cca94464c36dab3ea5fddf0909032d58505fdb926e482faa1e182182f29f56dc8c50e8dbbea818b98bfa0b61cfaa2ab094213922a22a4cd4d14f17f2765cd612743be79cbf86d9ab6dd4f30a21e4547d5b7584ed284f90a105cd1f17325161d152d4f94340ed5cc3b58747c16e16eb9840cdb61cb5129322698489ce0db61cc89f20435731e7644d33e410d5cda72d673942a782d4f92524542e660cc396a05bbce0f95cda70f961cb53b51f04896a29a50a1aaf8326738ed4e444cc106acc3a265a9f230e8aafe62844cc28864fabceb988fa7223e9998207d8f947d390fb1f29998a18a34e1cef397330e13e39c69cc18d39cea698a13e34e73a06a795f0d3a9e0a11f2a79872fe2d65845ad4f40d018818818f93ea50ae6f3a3e1290e72bea6a9e14234ea6a3e9996a1f657cb08698e717f2d426609f31d5f82c82db72854f454e91df0fb0fb1a68fb4e0c34e44e60b30aaf882d13272c18186ad9854e58705a83ce82cc747c9112715e1b6f395f21e24e43ddf28443c16a28c3ec9139d1f0af4066db0e3be998c39330a10913e51f3a5a75cc18739c6d87d93743d735840a179c74ae62e6b082e6d3a4e2e630d0f77c49cb089c89393712726e81bbf06b7e081ab706849c8a9f640c454db5cd875fc1da7d41da4a4fabce206ef9331ab3be4ccfa942af861c578869033eaf39428f88f856df33ea142304fabce9390583b52713947de740d7f077ca11335842524dd93306050c1914faa1e21a1135fc2be4cce782d031392524cd0f21f7d5b75cc23e17347c999ce43a48a8751f57ddf043ef9bbe82d1f12757dbf1bf10377c82cc2a3e915871bf060d7323e82c5cc9bca302bbe11f5ce4543c61c6146addf49c416ef8615397cd0f0615bf49c182f9a1e2b6c3a06bf877c61c87afe8188684e92126681860e3143d736de0d5acdd (by decide +kernel))
    (block1231))
    (branch 156
    (branch 195
    (replay 9 8 18 0x6e90d05848687c93b21b20b7221a53cb08ef96121aad9158c5e509496137447d0d565850c193b2be21a99929101a1b57d1f09491518a7d8c8a3e4ecb9ba2c98949d15fc1df4068f9da12139c8fac20dd3ec77c8f9da948b98e709147d0d5ac1da3a6310e99cf2285ce3f10d80d22cb20c508f454738f974c3e47485a9da314314b991f79e039444a273c36d388688a922a526e83e9213151112918a2668f8b0a4220347c88843cad1ba949615ac40686e4114f2e7289f546210d4cc2526d8e71f289973086a668f8b0a432296b0fada20637211534c9388a95ed39f60579f2445d1115355130dc8dc87cba64ccaf3ec23c99a261a76e5e74a4372e88889aa1b91aad3bce22240c908c99032d6f3a528f84cce70dc86b5f39161f40c3725a92103e5e75fc79cbf9cea3a261ba3725a922a4286c4ec86d931112262bd6b26643281bce8fbbe3261152fe0f3c7e944db2fe89836cf90b59cb8fd0d97f40caf51c15a284628a3206438b50b50b513b315e72442d4242769a62527d95e8f890a4ed3ae611544420674cad1113145cc8f8224db1a63151311318a8196a7c87c8b518a16a74d294843a4628a1064c8947cd521a4442d469ca119334d290a10948c544c5ccc9a3e5a8898d50fb4a486894942314d31131a747c62a067cbcea7823e3e4c5173375d110323e1f62e68f9da182284c51731733a680d1f375290c506d8e76e447dad2d50d56479c15a1ce34d9b44c44cc1bce7cac22d656449c3151329e47cd50b6a3eb082230587c9115fc82cbf95ea39590f922222294a7607c98e488c507dc16578488c50d520b36caf51c1f657ad62527953b0dd16b4347cab28f899864cb536c36cc51472764842251f3541330c523e48b4e6b4db39686857864c3ec6dc1663a3e21a9984f83a9b6818c510d34cf922208f96a6d8c50c55641f2d395934d2953de76161d (by decide +kernel))
    (branch 219
    (replay 8 7 14 0x336948c516119b4a51f2fe3367d41824f8e764c4a57f4ce051b923e3ec77d2c902b724cc15e40adc9f68fab62661a756c99bbe1934a453490bbe13b56c6e50d4cd1f086c0a45685d0da76dfae60db24e4ed733eabfbca18a375590566336fc43c354fb0fb1ce18287a1adc8b6b367d466cfabbe24e1f6dc8e73eabf87dc3ab5810db4ead88aafef29f622a5fc10db4ead88aafef29aa1e556cdfa1a18a122869f26989496b1b6115354948454949420db252b9947314489f269c3a16d1e50f94a4ad0d343462ae6fa906821b328f9794b6c36089354629290a116e8691508910d22a508a389f12112156ca1314f934d9b53d85 (by decide +kernel))
    (branch 213
    (replay 9 12 15 0x22247c86888a2611f08918a86d1311f14744d2921ab5bca28e1f248ae606e9423157306e9a63151f10f0dd18a2d650a3e86ab2183252f381d6b99aad38d3a0d0a31212d4998eb4a47d0891d14544546996b4a4ad069cac9d260cb5bbe2b2f398aa79610c8a3e19b77c6e56144c77d731473ce1f2462ef8cd85846ac6615e27d0d6e5bf49d5b0df89f3a424eb99ba31437e5acdd47c7d4ad9df1730b9bceb5a3e16b39cc54355907d15a15ab08905e53542b25a95b4346e4c88dc844ae62e694856573434db0449aa1121f65aca115a948949f224f6e4faa1a69bce1832d6565913ea462222ad8aca1b644fab4e0d3ab6dc8948f96444355979cc553d8520b21b64c22228486b22a391884f94f434b0a4e21afa82d690844c909f2509112c2435270f91b63ac998889611422c26290d43d4777c6fc3b4629df0888a157ca38488c11423156b47c4444454f23e1424455f111142a381f647e330b99478ccd3284286455ad296441422b462a9e23eaf96b2224662e64cddf21b53d0d7d5e7075ae6322738c89da1da0d33a4336748e71f65796a2220b99472bc4f96a6d8579ce50856caf9732bc4f85789f3b4c10db1d62bc878e70a78fb7cc9f316592457d5a75b439ca79470fb22653e170b6a1a3b488818353cdb2173be306a79a68686d8ef9860c253cef93e39d1304a60d77c21aacb0a142b69f6a6a4e29e16d322699ce5cc1422bd910d36e4fb1290948d53727d8dc8d33a2564b69ce62a2613b614b083746290d615591f55b51f16d445e711511516b14f454e7434454744aca1a2da1f630d594a439c61915584dd07dbbe614b0886873a2aa7873ada628869df29e5b46e5613b50f09484a6310e9127355b96143b56179413e6289d94f3b4b0ba213e3144a4628c33a4768e8a177d56d4cd7f (by decide +kernel))
    (branch 258
    (replay 9 9 15 0x13b106bbe86d4f10db4e23f436d391f252f38df8f39df436a7c2eb9894847d9b56c96518ae61bf5cca78df8a791f08f94f3ed2908c51f8cd20a1af3ab613b79c3ee175fdb96141d61ce868d69f610f1f686a261dabfb72b0bca276222b58868448c547c8883e87c91221a3144cca39111f4b544d731150f922a444c553c1dadcac2e88ef9731731731733beada1aaf83b4fb161115266b99ba34e34eb98b9bbe86a1e1d20b9c1674ce5a525082bcf3ab65cc1b6b98f39ce50a1a036de75cc77cf39ce868266738f969cf3b2262a9e1a63b48781733b5e76e4fb03150d0a11823152979ce75fd5904459b56c1d234d9b47c5cd3304455b66c47c998b991f2227dabe2e644486ce753c3b47daff0b8869290c147c88bce2e62e6af80e927ceb0c536d7353c88834c444eb05abce6d8ed5cd1f19b11f57c44c76ae60c543488888a3eb58b9911142406c8a1b12bae62224a603436f38434a122262a9e73836c5cced0db13e62a9e1b64542852957c45443650a52314e72222e68f9f61151da3157310d18322262a9e1913cab9a3e86c2e68f8b9a1b23e768c53ed0f69d6d (by decide +kernel))
    (replay 8 9 12 0x2b6818949f618551dbf15b2e612756c21aac9613ed5f77c3cad390d96b77c34e7db0a3a2b085ac5cd019f6d3ada2c22e6f28b995f5b5e747c49cb9883488a26252938939f6c2afe2da16d5cc8fbbe1595cc834acb2227622a3150325247c80d0695eb692b88a8c53225b6514830db4e2b25843ec564e761415a7687c98a444614b69aa434143209114a5730744b6ca333c36f3a9e41a56433623eafbbeb689d86e90d564266868579f64668fadab9847c47c579f64cd6d133276b98bfab2c2888862a0620644c47c4a44a48944c869b6b98434949b650818ac2ae630aad9ce30a584b6874a2a15a3a24356d2c2768569851110a136d6d4a4222e890d314fb1850afa0647d0d2c230a2b686ae611566ddf0568a15b5291069d21da454ad1423a266cc50ed23e1f44548fada6a83a4b51422b529644d353e17 (by decide +kernel))))))
    (replay 4 8 6 0x56436e949595ac454416dcbca56469cb59115b561 (by decide +kernel))))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hv3 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 224), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212)) := ⟨set_color hv2.1 color3, hv2.2⟩
  have hv4 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 224) ||| (1 <<< 238), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212)) := ⟨set_color hv3.1 color4, hv3.2⟩
  exact block832 w avoid hv4

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H3_R1.H1 := OMA.Green14Packed52286.checked
