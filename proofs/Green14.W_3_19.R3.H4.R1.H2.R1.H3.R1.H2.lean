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
private theorem block1293 : Impossible (0x1000000000000000000010400000000100000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6793cdf0799e1f37c5e6797ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 306
    (branch 192
    (branch 193
    (replay 5 6 7 0x16b51ddf2da0d55b441685d295cd4d08898a14d4041e4c51126aa9e2020693146ea220d23262d48935537 (by decide +kernel))
    (branch 155
    (replay 5 7 6 0x4043ea6e86b4dd5fc8903498a3be7d44a5ad37511037e9496ac885cd157954d (by decide +kernel))
    (branch 167
    (replay 7 6 15 0xa38d694730e0d5222b69e582c0b6a424447946aa9ab9c1673e2b77c36e28ec3866d8764ddf0f2a9a35a88b9f0d8e89b712977c744db8afbbe5b4d539e12177ccc877cfaadb029cf5ac252d699118a88c0608aafed68fab6e35b228cdb0ee98df8dfa9a29a2762e6df99b04ee0b14d27636e2b5cc14d4a47c911644d688a9116e4fb336a3afe1cb33718888b7e35a252445bf9159377c6b46b64574e17 (by decide +kernel))
    (replay 9 8 17 0x64dd31d32dae78af89cb5a17366c35457c0f949c698b566d1f5346b52964d9177c3548899114d14d22285c3548894d82d6d77c075a270da9a4443ec88c2e2225360b6140dd1aa809151da1aa374915e547e050d52223be89915a331d34669da3f0b88894d73d736fc614b98b98c28d69e55cd93814202df8b999374e1717373c0449ba3159944cf28f2ae673ddf51c21f794c28e59bf5cce9840c90adaefa7235a6446b4c898a3224ec6b5293751161c73cdf87d8a698744c29a898909130dd15f5b527405bf77c5cc11289b0e1115b5cf80c77cfa85b4899f9744242b68ef9baa2a4ee98f28b68b98b9abe6fde577c7943beb6b0f0187d56d16d61dd307d8eb0fb82dab089bbe2da226568c51de3760316d74d87645291f53ca3a6c28df87d4dd2da2da94c0a73e0306b64561448ac29ad37448b029ad5b420244d993f20d544c44d995349087d8eb24f44c3ac89b3261c1f616a31513222d58b9a42242c38c28dd21f2b4629a63ae054a59177d4720b3f26646b40d536c818eb5b5ab1e56645b46445356d3540d5644b51d69485344a4a68f2c8a6ec16cca8eef8769111aa1da3548898a0efc668c4f935a484ad12122280ce993b1f54a4dd61c29a22290adae7a3eb5874d0bbea42e35437f0ba9a39f0dbca2d67947961b066cdc9aa372c3ba70bb0a22242e336222c3c1642e11566e0b49dbf03550153421ea69ba22642eb99da222c3a761d34549c911111484253028dfbcaa69f615f1a63ed2129a4ec89824ea6a263ea3ea6e927405bf01bb028d54852774c7d4534dfbca30e7d4dd0a6c0ac8a52b58534889bf82c2265ce0b8141133b4569f2374815150c898a375110f91da1151f4c520b3752161ce785b59b115a26b989091161c24e10322acd9b97954d191444fb85d4777d7f (by decide +kernel)))))
    (branch 204
    (replay 9 10 17 0x111121536331215adb756c4444a488921129222484b55344449384ed211216dc93893a3e1ba1f45aa6f19ad6df8445bf1370d54ec354608ad49d0b86d8df88890393d5b6dd915fc3ac8189393b35614f276c386450e9f661d2751c3a266c88c0a29f0e86fc49cc3b3672e054841b724e738768dd24eaf9876fc49cdf94f13b61d9b7cd5b5fc06ac661d24460311f20244502c36c8a4512922216a90901875bf0355910d53b48754d6fc40c2845a9aa4449d83e48898a242768b50a10f92d49091153d4d66d5b64c44451488b720b556c3743ec8a48adc82d44ec7d7cc1badbc1715a421d24e4814fc98726ec9b220a126edb89393764c3ac819373761d5ac53d8377c252485bf12916a454d519144428e0f9222484ef56c9bad643e4ec87d4761d730d511f1910c561d5b04e9292854f4441f53712726e13b4e42751111f11f4461f61d6b80c444a38a3ae6bf84dc53d1180dcf0488a111f1429c818aa3a260eb5ad1f1424459b0a145439ea396a22a2d5373a46fc23329a93b7e22237ea683746aa3e49c34c73a9e4459b1872d55b0e92229bb260c533702905a4524ea389cb0e4dd6b64411366c9d9cb222bf83144aedb9da508dd16a4dd6b2450ed21b2266eafe13a1da24e4a4809a6568899032026ead61baa68899372d5bf07c8c522a2d676942ada42efada26e26e915df077d3b66cdc9cb0dca2a3366e4e5a4e64d471b956d7f1cb3260bfb722723045b5b966c2dacd9cf4ec5fdcb8cc4e64556d8709c93715b6dd6d064d2713773cc3c061850dc9f666d4f6dc3264ed2161c77d0f8c39cf80d2726f2b82b6f989cb269389b8cda4272c77d47090b264ec4e490b968fb0e0afa420cd9b9485df49d5b090bbea39376de33874fa8db9cf01a59b36e90bbf22ad660de5 (by decide +kernel))
    (branch 156
    (replay 9 10 15 0x10290e99317f30646291453e1d64d4d61449d0bada29a77c24e2fe16a3ad475b5df6ac3a62daefafe1e55cc5cc814fb5fc3ece9a9e049cb557d6d15f1f6a7bbec9c2e1b91830d353cb5c3ac290da031832b25b43ee1d0dfae637e40d5b2fe2055b51f3b63310db7e34d4f645b705ac3b4738faefadac3a5230a30a938d6bbe24e7941f24455b77e050af1e55cc44c939d35fc5b45b55f17f127222adc0aef81dadfbbe48ae9a9f0b8df851d4d37e14748aefad6c28322a3bbe85d6d06e8a68a6a8ec886e9475b5df0445910db2262e67da42ef8d6ba70bafed58dc9bf06eb365cc7d888c0ab683262e70ea9adf90b8628dd77d9b6140dd875855fc43ac28c9a1b64464d0db360ed6457f53c3ca3a677c1f66fca3bbe53d9b87487415e91451e1d77d9b375855adb716b07d84487534d5b6447685ad3b3366e82d462ad60efa3e56830c3b4d377d3b66c57cb5a1f1df42e87c7695a33685d0f98ae5adac3a8a0b5bbe2da0c5202444e9abe5b50bbbf0285addf12706e8ed0eb3145aa4eefadad5818a8fc661df8156d29edbb2214f2da3a62762770bab6444b6bbf02877e332dad5840adfb22dbafe1ba80c15a354891029f26286e4e593b8cc3bc8fa4f80c0db2064856b314406b588f9475cd199033bddf3b40c25687d1228a836f019d313b77e1d3756d61dd1 (by decide +kernel))
    (replay 9 9 16 0xe894f42e77d936144a461c35a72d875fce909493a315115b4354889371d33be6fc88b0a0d52223a277d857e54f036d6d5fd8745461c4452101d23ad7353db737e1aa61cef8ef874b0e53df964c44c939df0dca4224edf84a64f53c77c88a6ed58908769d23be94862a22c3828e1baadc9f19a1b0908c122319a1b4dc16d4849bb56ef8908dd1210d50af314738dd44e1d74c4850d90312112174e1d53db75ac81466c9bb561bf3a6cdc2e2523a46e9f961c61cb5b6e1f66fc1278cdf33bec98ef8efba633672c9bc66c38ef857dd36b474d9b85c1278ccfb2061f640cdd6de1d5fd8504dd0b90dbf2b98c292726f018b68c5252ef894872ccdbbe74a9ec985cc354485733bc6e88cced1ba818fb5345b49b8a69f6182244b98efb2680c5cd0da03466819da7490da0316d1bf5cc6fc6fce90af206568b99aaadc669483156d44464c534448b99933b41e4c517332644464ceb206568c13a486d2953db7018e3ec6995a3ad213a41d44ea22c382263eddf3e6939f91291856fc3a488b270284a5df094c66df86a8e924244416a6d9031851032b4fb4a59385c252242e59d244587015f56d138cd290fb1853b4614b99ba29a569d21d230a768ad0e9375036dc314534df9cb0c3bbe72c1136addf396738888508e918a739cb3ed931bf6dd2953d7f64545 (by decide +kernel)))))
    (branch 290
    (branch 270
    (replay 8 9 14 0xa691111177d6d22a2423be1d35cc4a5df090a0b5cca7b6ea69111ad1ab72d7f6454505b44454577c37274d456dcc3b221f330664ddf6b5390a79932fe4ddf312172c6a9110e78b57ccef9cb4e4242cd9cb16b12709156d933e4266cd9cb15b266c9a22a6b322d62230b86654d2227cddf18319348448464d154442beb597309d3ecc98445371471ba47c3e53315f1ba1127384e9f6909116dd995341b91b95adb751428a88b0ee9c16217514222a2b0e11161ddf17f3061336654d1994441f248499a9a1335357f222a28e986e4af91174d455adb717f22260c51490911306b581f639d33534a29111374849483552160d9399e33053c6acce4ccb598377c12185d9b396266a39836640e751453cd520b4ec4ccdd28ecd828e6ebbec18445df0ad0c151ce98dd5156b6dc6e4a39d31df72d874e585 (by decide +kernel))
    (replay 9 8 17 0xf9222c084e488b9e1d2445371ad09398712739639735afe90937222f99915156d1910c9aff0b8e79870dd322db9cb0e79bf534e5cd6a293779472d9920b3a63ca1b73e488ada64545332a790b853488b26222c3a1706fd4d0d5222afb268cc3a4609110fb1cea693b5fc2746ead6dba8ac2848474afe64c1d2bf9934ec4841d29b84eb22b6a223222be4dc5fcb58b6c16c8b0202250f64cbf8909271474cd6b645995345149087c93760451440444b0264c48474afe4441d2bf9392229d83a43e488b024845fca3a7319853cc89f24441bac0a420dd1933555b069933515474e429e999450a7a66748999472b6909116660b535851470f9484644748455f32b64cd2166456c47c43d3328ea687c9e508f87cab6af93b485454e43a42752126e645115b59b0449116045fcc385fc7cd8756d5f4e5ad0cc8c295b2dac383547491161c6b4b69cebfa424dc73d05a339adcb08a9d213328e6a9294e46046b4cca7235474a423020e94849cada88b06ef85ad4514535460490890a8a664664a2b22a68515d318377c28433660d151e54f32288861c30f0bba66e43a58319372d7f1cb3062423a4e9a8ab5860c2667cb22485991473a672d8114f3962023a56b16b1ab51c5fe170c16ddd35154d615f9 (by decide +kernel)))
    (branch 296
    (branch 204
    (replay 8 9 19 0x2bedf98377c0dd0fa6d8fb6fcad9835fc4dc9399336e37272d877e44dcdb9273061932d54d87411136dbf1ab436bf8c9ad614d4e418240527272484999115fc4dc3a42d457c8f937244f953488b26ad882d7f11164c6ac4e499c161f22d44e51f266445935361d0af89bb7f18857e5718529e13a40488a6edf9478750f85b63143a43aa38c2b7e87d7f13b1272224ed7f09dafe445d126e1b729e4cc53c3e61d49c49ca38a3a3e9c847db74841ba2d53913b4857f222cd86393b24e3ac4cc90927875bf26ea689c921222b6ab6f9890915222c1864c5b539875cb8142423be73ce5937090b0a4dc1d614281a8aa7b6eb58ad8484e91829d9b9396bf89b93b37228ee58db9cf3564ec305b9396b5856df335630a9d9b918529e815cb5fd2705ac5ad733745aabe6e42ff02b969c983875e5 (by decide +kernel))
    (replay 9 8 20 0x4ed8516d30ee88b684dddf0d53961ab0eb0ec29157e4074adab58ac95b396bfa4229a39660c49cdf983534c38e59830939f643d4d5fd8515f30e2fe61ca6b22e8a7302829a9cbe613b794454db851d4d4e5f35fc29a49e53cd6ad649e6b57f4e5f51d3372fc8888dfa9a29e29adf9874e448429acd93326eef8a394f0dd2229bb562424449cb0e11156c27462a263bcaf8242444c537e51df33567d87d9130fb3add30909421d6e9a9e4dc30e24ecda726eb6eb58db87dc2e187356899030a6b267dbbe1933ec6ad6b30ee98099bbe7cc88c0acda9a9caff0e86dc3757f7ccfa8534afb26222c3c3a30e5fcfa82b45ac2e6dc4ed87875215b430a9c8889331331d6b9b6e6fc3b46e8f296d3a4888b6bf220215a3b5391271276fc9b9d215a31511815930ed1593a488b0e081a727689c9ba12730e30a7d844c7dbe70ea722e6878e99bf0ed30e9c9a6272272dba066a87e4ed044d274e424eef893b7e4dd930c29da1866eb6f0298722274afec8a8a15a2fe0b6ad6444a6ae6222534e98b68c55ad4f514374b68b6ad653488a6efa84ddab36e24274d8719b27622adc8c394772d7f07c90112731545056889515ab535851910b697f2e6af9ba30a2be6e8b98eb276faa8a1f51f537430ee988fb7ec8ad6080a76c28c293b7d4484fab96bf9aa35a2426ea223562da53df510db7e1f2e996b6447cc30a6fced1aac8844ddf396fa9115fd4d3060fa9ba8097f3065353781581 (by decide +kernel)))
    (replay 7 10 14 0x6dc3a65cd3b2224a5811bf2be56c9b83745aabe2522749ba22b69ad64c26e24eafb2632618564d5b66d4d307028c3bea73e3f061d6b18737e9d95f05ad913a6afa22534e58ccab6ef872c6456b2e63a6af8db97f2be4dd5b307029278df9832b69bbe632231472c4a4b54e5876142d69b9877d633 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1328 : Impossible (0x1000000000000000000000000400000100000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf07d9e1f37c5e6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 290
    (branch 214
    (replay 9 8 20 0x3be5645fc4a56d21b1cf5cd871df2fe1f213a31511252b6b26a28dc8585e73beacaea28a24177c738c32d43068793321b14f186e98df9335cd4521b21777c85d4f2175cc2769393339c9d18317321b44d5f16b4ccb5183183275373543545cc99a050b99aa5aa0214f2750298a42e7cc85d8340a56843c53c9db56808c523e4cc87c48499afea382d50110f2666291f08f95a16a8084e8793154f12151d830d5173404266276c3ae635679d4f3154508799b3065a8a39e70b560cad18331466cdd584314b08d530617f416df877d4773c1ba3156b0c54ede71df3cec193a9bc321df2050b518aa2b0e14f60c43d6179c6ac2025a8a39833146ebe61ba356628b0b06f3a6f0cc360b54042da8f8354b5404ad079d6b51c999ba4824ccb998a28e4cc81499b4e4e82d5011733154506a8a693a6e86a8b993a62a6e079cd39a64563e70fc828093a0d39377cc4dde70c1937865cf274c50d39cf3ce4e95aa7ba67c8a69d32c2ac89984dc5a8d30c1c2e878eb73d4f17f4ca37eb993329e889612170ad2e705866cc1bbe26653dd32651f399d7387c74c3157306eafe99862a9e88882cf99e7266568c5183375619052960417f30302a0222457cc19290f9584b68615010d353c4452ca6611118299a52a28b68a7abeba95a21753c57c73cd3a9e5fd332b660cb690d089b025b52915b2fe5b45b469c895ac81424f34e69ad6f3a1b17f85d4f3064822da3ae0557d012d464cba90285b4bfad61815ad6129e29ec1bcf0d9da0b69832b7158c1c2e2b224351c9498344e1f77c4b2f38ac96d81469c7958353c4164b2d392979d8586d8713318742e26702889933252bfb0243248217f86d8161d752b23be73c77cbfc2e45685c79c94c36c3b0a3ce73c28e73d136056137539 (by decide +kernel))
    (branch 182
    (replay 9 9 19 0x1f35ac66c69d0f2e64dc4545ce0b61dd311542edfb327e40e95ad450e79996fd4d0df919b9ecd8e5983455610f398726eb585860b6fd751bf19329eb588ab968885cd87011113a9bad653dd36dc4dc6dcbfb321114dccc96161de714f73c3724ed8777e2b0e79bf8cc1aa4ddab3324ece7ae674c51c1a6ad8ef28e3be74d0f6dc6e49db0e336a79bf14d2d6445377ce67079c77db75ac4a44a51127677cb0b0e53e4f0c3c664dc8cd6199df90c09115cc60c66ce5875b06b0856d9b19360ddf61c72ccd8c0b0698d4f85e650c3a72356242c38d5ae6a28f38f386ab06e787c9217cd611212229b8a28c1ac21d2445375d443e4dddf05a9cb4843e4749114ddcf0a797f26ee5bce1cb276e99e78fc1336e5e72d6f2b3214d17357dab1bf17353d3b1bf28e3be48488a662e64454f0a396a3153766c4e49091115f23f0b518a4452139d4f72c13316ab993729e6ab070bcb30c8585bf267057d752e679e0b17560c2eaf3b9673e3f86417361da70d3b0e9b84a5834322c29bb9e06da1e21e4dceb1374ec4ed3969c5d49cb0628a4e447c9baea2725d5835ade71831cb0ba96b3e49cb06e7bbf1585ac4ddf374cb0817561c5d53760e2b77e1f09997f5149c8c997f3069b8cc8efb263bebf939566179043220f9202b59377cc535d366464cb9c2e25926ef98e7c5639f0bb362be61c9b8bf93739f158e793785dcb1211613f2ba8585371611d32b52960466c36eb09df42e3ad5f16111342eefb0e9cb060c53a42d4629992c23327481131d6af97324245487ccf0d9199f315b29ee9b32569f21d321f359f33f29488995b2760b98b9a2663844dd328c4ecd321b11f2765cdd343c75c56b5843e2b60d3914522a1ba3a65ccc9a1e4a49d07d3151169e05 (by decide +kernel))
    (replay 9 9 17 0x36e396c982d54f2fe9c9990a299926ea785ad7f17f34e23eb5abe33260d4f089c364a5610bf8afa3f1992cb4e58447d295cc47c888a7a0260c2d5294dde70c2ba6e78f9bbe3061d664dd30e9b4e60c3325d56b37e72cc1c320374629d672d5f1bf2529bb3260e1b79c1a6c88948f92b2af894a6e12969d731831a75cc5ccc1a6eba82223e5bf34ec289dae62e69bba7058e99831d33065ce0b1cb2d66fcc18b59bf4dcb9c32e7866cc1b9e3a64a4b0894ae7058e99832676fe1b0dca8e4a4df9834ddf38fc64ce5886d5f276f39ab0448dd25215a374ed35689876a76df8cd8cd87786646995a898c99a7405cb57c66c66d5f5fd3307c8d519b0efa02e59a727494a666fd7385d811df3ce073b266ad131d61d6b98d3159322998c9851cf90d3404dbba62050569a68093764de717315a405ab5ad451cb0489ba2be47cad3e49484a4ad122322322f394f0c8bce69d3317f1e736eb594f20569ce7ba64ea02c084a4ad10f2fe5ac7d0b59f24349d1bacc864d9b09dafed5a0b14516b665d399df9 (by decide +kernel))))
    (branch 288
    (branch 281
    (replay 8 9 14 0x61d15187322a29396e43be9c9110f3a724451f60427672cc1a032c2c38f997f69c1b9405812c2f3aea1b9322a28c3a2a5d4444bab029b821a4cd5910d0db47c5355f266a2b0a37ecc8515852c22e6acb4a15f80d751992ea69c5d4c29731612e6d3be617349ddf060ae60ccceab9a8a1e52da332a2cea0cccceb996157d390e89452b2b9b4a23ebabceb585845142b660c56c62a26f3a72b6cea2e62b2c28efa8a2b2d29019f339677c4e475bceba823e44c94a72f3ac333b0e2c26948a828e8991121ab5a8a10d1e73156b1613b5754dc444939372172b277c2b2bf9df99c9ba263ca29aacb4a3ce11f226c284051f0c98c551d135cd4d0ef88990d18b33ad69b8a6856a5229a1443e98a88a8a34a4ce9b8bf937565756ae1d (by decide +kernel))
    (replay 9 9 17 0x21d3e637e6049c93385c0b9a22a28534bf9377cc14d314f95cd812b2fc8b59817945d4d293914d14d3e473d392fe0b598a374f94dd811375646dcc3c3b1586ac9989cb06bfc2eef8df857db7088c9ed3a9e49e85e6516b3725642b2ba861d6d4e61d0e9272444ac96142e2c24e4acc3ad2ca22b221d6e53922210eb4e0d361e1f18a73d392226955b9d469418ab6b02062b5a434b5a8a22a5156d3a432222a74ada28a29e5ad816b51115919908aab660ced87409d147314f91bf39e94b02d6ac221a10d0ed18ab6b72749590afb5656c222dca8e08a8a2a063ac88a8f0eb7e20b20b3adbf28e43d6b1b760c6b4888e969e635d53780c1875651517319b53c1e77cd93051dbf432b98315474ddcf56cb5828e82d731328d564c88ab6c8b0ea29391452b2ba8ba9910bfaeae881da9c97f307288bfceaac8b08c39834070f8b58b0b0f0584e56b7cde587422a2d674cadccacc866dcf19b1373365cdcf42ed381d682d733a6d396161c794206cd90f26ef98e7a0b3a621d74c9bbe6c3905875ba621e4ddf36dd6b5145ac2e639c57cb9bce43c9d4b9b6eb58322e9ad656cb9c3e995991019833a63061b75acc1a7f74c5acc193b5ce0b05ce6782c5ce1f2d62d450be70ea6561d3920b20361cb5840c75b4e4dd8316b16b61cc1888a6ef989b8e9a0b18740c9c9b75ac2023ada70e94dd83995755b4074d9b1473acf9ada5a87d0454c19d33bc40c758db47cf920b4a4ad1df39e82c82d0bb9660cf9a0313306aceab5ba64ea2172ff3a9292b46fcc1836e7574c7d07d2ea5aae680879c49c8794f2fe645d33e4888e99e71f3396bfa52628a399b1df60c4cdd308f8e99e751c51d8377d6b17529a56494ae625266d612fe6e85a87d0890fa2ea5aa023062b25d58709d9f2b59ba17561c4440f4699f33e56b315376b42fe808c895a3ce2d6e998a13780c6b45ad7574d1584a48096a3549bb062e660e175b6656063f (by decide +kernel)))
    (branch 268
    (branch 182
    (branch 136
    (replay 7 7 13 0x19914f0f22d66b4a68d2a292922a568cc89ba2a121115242508c39e72fe3ccca949ba17329ecc86a8dd4a41aaaf90f28e2e67797f30e30e73c6aa9e1229ba2a3e86b4a688a9751149103753b2447d3143023c9029870cd9bacc82b4f90c3b5a66c90933375810c5199375751a49d (by decide +kernel))
    (replay 9 10 17 0x404768c5514e586e8d557cc18d6983332a683154539630e79d5f079e1b466b58db9e75cc66cb9a9ea68f38db9e737eb999b0ef1d344ce5b0eb0861ca78b51bab0b067c83e4b08d561c202b59836dd75037462a9a29e73cd53e537964336b98b997f5ac66ced18a2d63b45a8c53e45cccd8b597329e2e62d5d31ab314f95343b428e43ced066cc3a9e3365a93a568dd10f19b47cc198a7cac217f2e68083364e84e98aa288f96a7c9aa4de510d593b2d65cccd9ba1733366e8b53b4534c50af9733366e8c53e44ec74cdb9cb21b79d6b0284ed4ec51dcb5d46fca7a9acc8a68c19ba14766cf95843cec394f14f33661d6119b1d616a3ad4f5343ca6447c95a0f26287c9012d46981e4c53ac17349ca38808ed18a878d30c53acbf91f8cde71b73be2fe47de717336ea68bf8ef23e56a0319b584dd5ad291df1bf3a62d6c1b6e73c2e68088197311361c61d3b1ad2fe3be8fad67c8665bf30e32319a5216a456ef94f60de717f30e53c61ca7b070b9aa2520b52c26e8c53e46aa6f3288a86fc99a9ac083ce39c6acd32e643d4f1ab21e9ba9aa283ce18a738b50f39b739ca166444d19b0f0ea725d4454ba81332269cb0e1d23e57379c26b4ec75ae66acad99b73c61c30f0ea723ce31451c9d3e479ce7881b6ea78274274c53e50f5ad45181175187514e94de511ab3be436db9990ccc36f3901b9e19986d7f1e739e22624eb990d8a2ae68188086654f3e4d31ce43677d0f23e1031de638ba93909d3e4d31df39c77cc1a1edbad61d24e4b0b0e1e786c79cc3bbe1e786c79cd598377d0f5fe2b02265cd2711322b404c89ce51c644baa1e0b9a72cc9811730c74e43550f1d6baa3e456bfad6f381d6bab0216b44c5cd3b4e5878cc17333660d4f98c44cc19878cc30f19aff0b83e4c51aa33230e73cb5a8a22a3ad753a537995b9 (by decide +kernel)))
    (replay 9 9 19 0x466b9ab22b29c88cde52333be14561e0347ee588cd1fbca2726dddf187090b6eb9890a9e090ab64057323361d39322a2b720cca020dbbbe28b01ad62b6226d59211473ac81a9e62b7217f72d594dd751291a54ec36e73c7958756c7957f2eadcac22fe1bf51453d3934ab985d5733be86c1e717f21e4ddb714f2fe4ddab5ad450b59373a4ac8ac8dd13323e5cc3b4819155fce958488b4a1b9514445375d6517e44a2332bf877c4a480bcec19bf4de1b02d6bf8e581ba3159947d6b57de717f85c2be89b7ec28b599b0bf95f79ce79bf23ee998358435651c6ad1f2fe60c77cbf91f5d5e717f85d73175175175314c1bce6fd378cc74c74d731e75fc1a6585d319111f3ac31d131d33bdbf19b77c51cdfa6ec989b8a395f1bf396bf93779d9919b3970b8e997373c77ce58f38dd6fc73d990c537e9baea29e584b9862a6ec1c7ec083224e4baa3e24e9b97f09d8c2a4e9c9756fe331758fde55344e4ba95916b139276536052173cf328b99150f3cca85d47266bfb022b221b61c85cf3a9e5fd814a424230e6fe0b272c28b98628b561d750ad091315110c5047dbf82d852b639e23f73dbf5cc77c86cadbce73d4f10da3f3a42b656a7218a56d1161d9118730a53c5acad87e5873e70d8e79e721e4cc56c9d973266c3c56ef86ad15bbe3bead877e2b29ab9a3f85d7f5145646e4224628f95346fc51d8714f30e29b1fb9e5acbf8913a5450c2a8a8883743e4c55ac3a68086eafe44983077cd35ac74cf39ab39e60c3e56b3142655acf92526ea9a1221f41a4b593a88b023021d2375595d537085d732175fc47c8788890f31537514375390b995b5fda50c99834dd7511fafe1ba16a274f960d81585ad (by decide +kernel)))
    (branch 300
    (replay 9 10 18 0x60d5915f35634e6ad7323e4dd811596b67d0dd1391735657517329e30e26eacb0a1372be69cc1c36ccbce199226332a789b9b730e75ad60c3b4e2e661cdb9375ad75514ac8b09cf1595d4514acb0e8aba614d7946154517566437e57d730d553c60cc3a6e21ab588aafe202ba853d01535596ae1d1211395846658516126e5fc15b266d39ba29e11324e3ada75cc9b8dbabe80b3215b1b90ed3057f2b45a82d5b922414f57cc3933222ad89d93313b3b45cd4d5fcc517317357c8cd2197f2e6a688897f30e9d9ba9caea222534dc93909bb6e1734049b89b95f0dd15f404ad6dd990dc8bf982568b50f98db2263acb522469cdb95f09d9a6c38b9a9a628c397f37539082ce9ae61d36e42751164c36c578eb20b1d67686d8eb1baafa72d383145090d9ba9cb0e1badb8dc9114de035d4d6a8a0af9cb53c6e472d375fd751831ba9c82024e58519b2beefab62722723be60d1f6dd730d5993306f39b719330619385d7377d4f18528a4048cccc880aea87a6e1014dc19944cc99733b464d01614514909ab1454046ad0f0a2ae620287a730bafea68a297519b0a161caf9834e46dc66c5d53719343dbf30626e615ab1b70c9a9e9cae6a68ba8a6a8a454224628b512729e61ca14e5b943456c77d7f6b55921b16b0c9ad666c43c5fd9b043d6b22451cc50d3a6680abe89b0a17f3368fac21ab79cd38df93321ebaae719880a6e22a222628dd18322a9bb5ac08b990f1ba1bf30eb589d8738879da47d6b69c30c63abe6b4c1a7215f28e60c6153b10f0dfae68094719947d6b37457c74d3b15f2e68ad6b29e6b45cce98eb17329e2be39c7594f5adb728e2e64ec6dc86d01b4eb5a1e61d752b49b9f21ba18a454e90639753745d4c54e5115b605 (by decide +kernel))
    (replay 9 10 14 0x11126ee7933ad65d434e5acc3ba72784547589b9a561dd386c3bec982429393764dd301d680b22938695474dc16d485930ad694baa3e5fde71cb27634b2199b1472be60c64d6b2c2e9b0f198c196d16d14f5357318316d21ab9ad63265ccc38665735acc1c360eb5acc984356b694baba71f8315d108ab7e23e51c77d5b2e621ea79378156d0e9b0e3a6a78d6b7e85c4ec3bca791f5ac80c8faea4de056046fcc09831754dc744e98c2b7f0d8c0a17061e4f79d0b9bf5cc306c3c0719869db71bf26e61cb5b3674c4664dd757445d43b53956490c8797f26e085d7f3a64dd818ce05535999f6310b081f5154441d35d4b0a2a056a2286dbf11574d456e429a29a5145cd7517361d7f6fd5910d0a296d2b42dac38f28f2ad6f3873cc38a2959434b6a2adf96a14f61c564a2ae61731732250d17528a56b7e76b729cc3a1a729aa285349da8a5d4c51452c22c2ba8a79615b51516d16d454a28808dd18a45575191034d6b2e66a8c18c294f535376b45ac5a851cb55cc3bc5cc6fd752c28f98374c28462866d272d469a9eb6b027c8d29372be6b437f198b988a9391156fd930b9b5622ac9aff0ba9a2c21da48487a6ec189c9731ad61c4048fa1e3262023b50f1ad61d7f10121e485370d293956c64d3785dcb1150c298385d39434374628a69371155fdad6055981651 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1350 : Impossible (0x1000000000000000000000000000000100400000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf07d9f5f37c5e6793ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 242
    (branch 280
    (replay 9 9 17 0x303208606415fc1ab37e15ec3a26b59613224dc64573080b565cc8fafe09bab651cf3ad62d687d871211f2405bf1015fd6d18317f98d0db4a2da6041d2a29a55cc112df8314f9604d2ac322c32193336748749592c2d285ac3744486ea8e32680b7e0f95ade73543e5616042da69469c69d8314721b57d9385dbf13b16d57c57da730621e53c604c1abe34a8f86a886b2314ad6f38ef8b691f87d0ba410b695b23eaf8b6a7669c53c89b061df56c8991f5ade761d3980c16d3e6290d528a2da5ce291812e6ac9b953443edc8a3c52694614c397322a695213a40b993751ce964c1832d479cb693731419b44cb52da569f2c09a558487d288f38d590fa1764ddf0b5c06c386eb0732806e95ea3a2634a61d3b18747c99b0a5842b6af91f10d5ac56c7391f16b2b676b4e34e3beb593b61d6d16121a2da56cb09dac1c5230661460cb5b2243460d610c1bce0c1ccb01b4e306406c396187d5b6e451cb68b6b06306b0c8a9c8ac8c19614e440434ab09da374434b0880a8a2e6909a53a629076a7272db95fe05 (by decide +kernel))
    (branch 276
    (replay 9 9 18 0xa684cc9d35449c8643ede743c868b69833ce3064e98a21e3142d501354354f39f316160cad16115a434809378142da4dd9b374f914707da8e569010c998379c2b4c1b4f0297f102a9a5fc814a384cc9d535732c322a52c083acc29f630a8083bced21a2035ad0153cbf81f634cf3b063bd6130a306ad840499b0abfc0a1f31aab598340a40ac28adc0611240ae881cead95a326306ad96a94a9ec889d8eb32630260cbfb722da0eb3b45b4f921a37416b32722a0347c64c99afe1932d669864c86b567cd031d632722a9e80b0217f3ecad8c8a3e1df47c3e475a9e80b065aabe1de4368fa0325260c8090f9cf076ba228e94bbf028b697f3759b0f916b3748690c91321f8156d2b611f21ab6c060d519b19333673d5f396202c196b0c8adc3ea785b4adc32c2b0e9c869d5b0c54dc69d7309b98a484808629e7242405031014e56b099b5629ecd8815a721f6fd7313316d51c30a355ab0a79377cdbf404484809371df43ea398a10118a7d81aaf9a0340451cc553c9bbceb5b0240a0d39f6ad85acc51d29b90195b21f3967d851cc51d29b90da035ad4f79c28f0185ad85044c06b09de21b1dea3a175cc12180cf9a1f51d5b26e0fb26ec2a02dfb2616d3543145acb6a027c8304c548474856c998b5a1f80d6d1016153961c40aa682da37e372c3ab66a8d399b1b939666c73ab63263261cef990356c6fceb406af96a80864d6d1b91cf3365fd0356c56e033b539085cb9b270c9d20df98634cc280d364c8193a1a644c56d01a065a9126aa02080a9e66cbf973534c5056c9d993405bf1932e656d01a065681e4c519319310ba8ec2abe5a8d383cb26568c9b3632673c64cad5ccbf9d294b22a28356191f22194047c92930425230a0ad39ca797323e6084a47391f3057f5141da4cd7f586193a5a5 (by decide +kernel))
    (replay 9 10 17 0x21b8ae590a2b2682cb0c8a21b1372b65ccb0c16183266f3a1b1152670baff20b723730f830a5859327260c30a9cb0e30f0f8c2876ac230e85d215fdb91df30e4dc4557f1df43680c9b9732c30fa51048449d0128eef8909e75fc9bc160d59058721f26e3ce4dcb0a1b5fe0521f1730d54dd931932e640b31aff0bcca14739e3065b4bfac213a2da3e6bf96a6a84e8999733e6bf94d17f584c50e7a9e3e6bf9872e616a3bd5f1aa0d52be76853cbf91357ca6a2a14d4549993a489612b4f91bb2cb022650f98dcc2f32a1f5fcad09cafe6e89946ea52c18b994f16b1b90ad4ec322569ce42e73cef21b47d8716b53cb9a8a4dc5cc7cd4f26e5157f0ed4165cc9b90589395b2e640e1739e7cc5ccc15fd613a5a50c3a4203745aabec9ada2dabf90f9cb276c389d91f60d390f93065fc64cbf856ad61012d4404569f21f26aada202c18bf983375390699123723e4ad159252628dd080b7e33632666d7f4cc1029f2b5c162d64ddcf51cc193aa6b021f230473c24460c2e3e54d0e5afe90815a7c87c98a2424dc949baa6b0217f3a5a55cc4849c87c90b9e73b47ccf3902afe62b020b515a3057f6956191619 (by decide +kernel))))
    (branch 258
    (branch 239
    (branch 172
    (replay 7 7 12 0x9c9219445fcb68b6a43189a513934a61c6957318787c1d23b4628b9a024349ba8a0af90d3edcb4e5931730ef09d9d25345ccd543e7db264e45cd215fe4517521a1012e6a69753144e45cd753744343ec7398a356484dd5fd81 (by decide +kernel))
    (replay 9 9 17 0x888cd8e5a724a62915f26e2721cb6158733714c622522294a51164464cc88c999b34b1489091503266a91115ac8a8a696294a42766e90d07d44427647c889ba4356b0d2c52452222ada1a2be15f2271493b61cdd088a1a21b44c9d9babfaea34a2fe868d299b375614e5d12452221010af9cb405933a47c97522a3222be72d7316b66c5d5871731babf91548402d51f57d930cda76bf90fb0f22a722521214a424515374244c51931f24ea230c89d8a6856a225fd292313e42fe445291f22d613a8897f485872ea2223e43a4568c12229487caeac982753751f64c13337469c9d9dae890d0698ad9ce56a22c88404b515b3b50184455b28e21b4063ad5f47c999bacd81b6d39472d437447cb51de19b3be433e6ad8ad96b11327656c8fc6301b0e9cc52b6857d6d15a3548a83bd612da7682beb6c7e3230d8c191587c2da8a8e5a1f4ccc1c2e868a38b6abe60c51caf983099abee989991f30eb5c3e27651c266455d357c5858385c5aca3a1f86cdd0b68d54044047456d3b460d0d15f1613b402b5d38c56d57d1f26619b222b6a8e6e8d2a5221a4dc44cc185351f28ecd857d9b2b56d08792774ca398704dc36c61a3e51e315b59b374d29f3148a68808a3857ca391f5ad8714d4dcf95b44dd830eb1da306224d503ad5f222808449aa080b5621e85d9b2fe51c999835348898a30a53488888a2a56a5215f306534890893541e4c511129a2be29a94ada1aa1aa9d899a9a4895a7cb2213366c5fc9158716d66d4705add34363bd6d2feaf9832c21ab266af8c8a8e322b589c8a3a9acd8202af880a1e2722b51f5ac15a8fb3661c275371731915ac4dd87336a3ada30e21e48499a8e4dd833e451c47c66d1357c445732fe28e85c9c87583c8c997f4cd9b446454a4dd86581 (by decide +kernel)))
    (branch 243
    (branch 257
    (replay 9 9 17 0x13913961c1591a75b53961cc1c622b2d284a539129644d2a222c22c253c4843266aa024455b4622be69ca388759353c86c824dd750999472766ac51d5b26eb083564ecfb27210d11f0c14ecad13b34f32ab6c3836cfb4cac9c62073cad56d8734e13b2b44ec56cc358488b27208445934dd751211474e461457b0e4ca614b08404e9222a7b260c998a74a6eb5a8a10d4e4434e90ba9393a45d46453943641565b915f13760c434b09378c45b49b8b693761c147584a7b7264443c6a9292229bb26322b58b093760e1960416b34ea7937056c9991f1d6c99f202b4db53d014e55f5d428e4ec69c86a9e9cb0e24205aa528f9830b5ba24a5874e423e60d3911f61e315b44dcaf96b16b4e44a44e51f08fac210123e445752d6a789cab62be51c51d4f98db90f91d29bb260dca3e4ecd383b444b4ea78444ef1a753c8f93b6140db23f18b4eb696b4e58751451cb59831834dc2be60d611470c560cb5a9e18714753cc198a9bb72c080949f6c9a8aaf888a6e16d4e41aa4e4a392964c36c868ed1aa3a473b4ea289ba22ad8c183b46aa72147514e9252c982b6808ed1aa32656ce74e43b46ab02d38628c12b688a9e2726043a29c98153d6b64629 (by decide +kernel))
    (replay 8 8 15 0x3a256451c564949114cd4514717f5ac5fd596e43724cd7f0568c551cc88dcafe47d6b6046043a5596941f2938ba921266ac813336c73a2642e7d8949333bd935145b4695590404fb64d4547c2026a8c115a3a2ba863921266d2a760e5b2619134d6b04851328ab58aca666d93b40464c28a8991f5ac999f22454cc72c72d338a5296055f09ca195b415a7cb027461b0dcaea0998c16e5d11b95645fc7791f10f6e54564c47c5acc195b1de1f6326acafedca7228e5acc19372fec087d9372221824457f0ef1ba3a559302d2ac232623ed589c8c9880afe4dd75139094a72c9a4556426ec9a8adc857d0104e98a7c880ad6c083a559159305a51d127234e5fc9c843e9953956593306605b91592174e4c0b0e272604e8b223063a5a586d4f (by decide +kernel)))
    (replay 9 9 16 0xdf95f1bf3bd6b09cc62e786e518a42ba8af99b0f964d61094b2666c4e494b0ead8ba87486acc53e56109d22a1f5114dc1d3149292724823a64cc94c52d384edcf4459109dab613b56c4e51f61c90528b4e0e92eb20a6eac8cd9911614ec8a57319b14f43cb9a2239e0dd4e4949115fd47064488c070cb0e28a454948f90e90e95fd2109d091315114dc1f6a293b22228a49d7343645301b4eb68945470a3b72323148b6856ab621956d294445b48a42767d89d9a727ab69c849ca38e76e488851d7514717556d1153c51caf9592da8f8a391f2229bc3ec3874ca389c8614b9a02454889375d6416e461428ac993934ab099114528e9bc52d386e45ad1151c2b62429b9476e45acbac5217522aa3a2229e0a395f276ba95a3755b2da9cb0f1f97f17f17f57c6159b21f5cca382424559b1934455b4dc6acd28a2b264448a8a7a722ea45453cbfa7320a5169e1b744514a38354354f95155f1275cc73c51cb98a783753957e8d39f208e78b6b0e29e60da51836465116132314c0606da023e45b5612294a43269d983191173404404759833ec644c56e49052973d47051cc1b9e2e666ca3c3f208c1c52c3c7e1f23ec808dd24e1153ec899010dd51dcf24515f1158ae414a2d392097307c9291294456d51d8786c29a13b1b630c89355012221cf404868d5947314f911525260c3746292951c1bf36d015d44a51161d371610d56146151516137445559088c8a8a5295fd81 (by decide +kernel))))
    (replay 9 12 17 0x2ea2b25d49cb2632669c08918a2b51353c8088091156ca38484c5202445375ac432b5b4a3a63be3be16d69c64c93abe8f94f74d6b4e41df49d5f00dd4055f77e1956c4042728f94f69dd328e3be9baea1f24548a55b0a29033e4908565272064843e5373b48ab5622a3151102c27c91131480a06432d2ad61f25d48646eb4a99afef98bf96b11f1f6322b584a54f22980d0dabe9c8222a7afed287d91323e080abe0dd4e4b6a3e7dc06024327b733ac06a78375212229baeaf38c98c9a225d45d4ac8568dd2764444e5b956e190484608ad5156b034c7c85acaf11f3e447c449b65a89d8808ef0fa579aab6be60af5b5cf1ba9c890853c9bb9623e40d5f404608ac83e5b94e5df1baba85a9151ba31473d294440b6a02226434c115aa2ad607d4a5110ad2b2bab57018ac929129444d28d2aea23e15e3e447e2944c3268f9110f91ce3bc1ce8096a898af96b276f9ada23e39647d330e5873a8edc92944c8188fad605fdb93ee0b4ed0d1ba9c86956b15934a44575040c5d5132b457ca3a1aad8d387cada3751f27616d3ec39c9d9034346e9130dd47d6b4e60379d87 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1370 : Impossible (0x1000000000000000000040000000010100000000040000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf07d9e5f37c5e67d3ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 156
    (branch 269
    (replay 9 9 15 0x28ee78b98ad8ad9d6e7810f3fa675cce794764cf9b4e3e651c2297cd733be32677d475adb707683ed9334e1aa1f656c7593320656abe80be611134a57d9377c64cd289d880a0644464d4719322234d4f080a4e2063ac88a8eb5b22416326dbabf0184059324373c2022226eb26077ca7a2647cad404768a39ba75899c6ea023723728f93b3b6036dd736fc64c64c644c9a5769df315f2fe1275cc7594777c454b9b7e34a1a737e808c55cc64d5f53c0d51272b57340462877c93ae657cdd5adb774c5fd289bf1218eb5ccc98a38ef29e5fdcb3726fc4ae3be93ae62575ccd286fcfb07db263e4e76454f12b9995cc1ba3ad7369449c5ccfb1d618aa7b228fad6768a3851db95fc266bfabe326327018bf85fc5b4a69de998bf8a38a38a393f2196a89844cad15f2d4eb40417f6e5331d60913bd3b3b5736fc14d5cdbf06d8df9d61d67da8ee58b9b4e46216a3e462c521d61012d43bc64ceb3050d18b20abe1936e43ac6e59372cd39ce18a1f6326739da9d857cd396a3151153e632510535736fce582021de75b7eb983ec2d4db0b53ad7347c64c3ec404628f934c2d4629b616a3b4628db3ad7353da70b9b7e0b540462a9e4cc28a202578eb5cca79df3228fabf1482be69d4f2d462a224a207d9dab994777c2314528088098ab9849c579f621a75c0618a88abe4a22263ac3b4af3be6462947c9444046a8c50c56462953d6b99de7 (by decide +kernel))
    (branch 276
    (branch 243
    (replay 9 8 16 0x13b16d47d5f0c51bf39656872e6340686843447cad4044ec8889d91180cc557d4f14f28a29e514c507d9221126a8a79131a61227598a8683ad330a28eb57c5791f5acdd11f18a5a84ecef133276bf88683eda72765ae0353c6e46e5f31bf1a728e578eb2771985147594f69c9dc0620215e6e8c55ad1f3b5730e9b4e4ec53dcb0ed099a026e94f10d0b51012bc759ba2023acc547d6b13b1d347c74d33053c75a028696d10d2764cc8f9bab5abeef888899a1a0dc8db2bd0d2227781b68689995a26621a6998a7ca9e1aa28e17f2e6569b628e326738d39a60c99ce34cad36d4f40406dae639da729e5acf9315130c51aa34e36d0d073b4e3ec2bc16a3143ec51c912b5a744c43469cad18aa79b67c8808c5062a2686ad68f93b0fb1335fc0db69d333bc073a661ce314d33e5a753c1b63ec28a6dc061f607d8ad244db3e54f69c1f657ad68f8bf94f0c50912b51f4eced16b13336c0db80d4547c56c74d01862ae66d82bd1f5ad130fb22615e8fa766eb0e0869019da7d8e715f0579933b464cd569d7349c37e51cfb1473b4869d60c55cc2e63ec49ce70c53ada717372ced1273745cd0d4cc18a7d98726651c72ce710d14706da02c3839cc51ba99b4e72c3723aca6a02dfae6899110224d521a0b5534c51ba08918b159da21a1f61ce145314b69f676b4e1f6afc16b98628dd0893543145cc893b6330444750a206e851404b50893b5bf5cceb1732da4346e8a39d6e9a3e326193534326739126a8c50c99a619369ce59f60484fb64da7018a909f6c98eb72ce73b41126a864c893b428e7698a8f91153c5cc24e809aa1275cced0ef9f66283ed273748682e6449aa4346286a8e7375130d521a0c53eced0a39f6758939ba1f64346e8eb57e032221aa29a62862a1a18a224ed1ba1aa4346e8449da314eb47c11f1ce34c893543ec8f9da0fb406769113154f5ad91 (by decide +kernel))
    (branch 219
    (replay 8 10 15 0x64c8185cdbf29e758b98df8eb0eb77d471732061bf5ccb0a262e648851d933ac5cd3b47c17340440c9d9dadf91f1933ad4f057b0e3721b944c75ae6df90286a834c7da42244ad2e6dfa762da24449c449aa37e3acdd13b13b61cc557c3ec28e34d031f21f29d9028f957cad081abe62a9eadbe624113b0f93ec62c0aad81ba354c318aad86a8c51ba8fabe1ba1ba20676b22a3c060ad98a1df3ec69c5fc5799357d73405270ad1472da57a0315b1ba3e49147c18a69d5b2c2535130d5057ab65fc57cbfbbe62a760fb56cb08ef880b7eb99d6193404326808f92b462a9ee98448578eb3746286e8c574c0d50eb57c2427cd3b61d5b28e6ebbe53d6b (by decide +kernel))
    (replay 9 8 17 0x15a1ce202b98fb3b41b65cc53c449cea3a1a14f2e60ed13b36c2d46e8c51da75ae6584a7a8f0287d8b99de2d6406584fb47ca7ba6d3be61731733745cd0115f06e8c549c75ae6ad8b9a6626616d1d6b9a3e1275cd0174c88c0aef81471ce8096a8688f8a3ba644c938eb17f3e4ad0ef23e53c1f627653ce764ddf102bbe34ef9afe768276759a77cc69e030afc162b702bbe22634e75ba66eb4a06d96a4cd0d1b91125b477c56c22489ae6df856df34061a756ddf5b4b50815df1df7cd5b1b917334c8187cd5b29e73b96081abe69d5b0af2dadf9b61b622647c998db244f92b5010ef96d0b6b4ef99f26281b68090d80cef877cb9c1617336c7dc060fb51ca787d87dc068f9337cc81b4e2660af1deb98f99ce9383ed4714739c99a9e29e81b960579453bdbf064c819deb684855b31486bbe18a3ee031a712282c628c9bbe18b01a3eb5843456d032b46287c8c55fc43481a9e0f931480c56d058d377cad47d3b3b42d66fe0b089ab64cca391f80c5840af51451d136fc2bd1f5adf31932d62d701abe37e09f15f02bbe22647e0315b40d3b374314224b685b415eb5ab6f9851caf069ce59ce568c549c77d1f1df16e77c16b991fa9e11301a020808d522477c9143477cb698a2da1df4041f336da747c912b4f92052d62c215e49c8fad6f985ae0357cdd74d87 (by decide +kernel))))
    (replay 9 8 18 0x22a17f0fb0df8f3ad68f8dfafe89ae6051cfb1cf05bca7cc47c738eb07d8e764c64464ce75acd379c1a63adb70d31d6f3ba6a795a80881456df30f916b1933ec64ce7405e73a6a7848834a02b998a07d85789f34c73a9e47de730e0fb1ce47d01bce3cec38db8f3b0e23e3ec1b68995b0f93ed877cdbf4041f36fd874556d09394f40c56cb58f996b40c9d9de29e4ed1f0b69b63e6698b69d640a1933ce73ceb5acc5028d6b49c3143e8514ad0fadfa0677818634d1f0a28c547cdb1a70db9cf2b51f3ae0505b4489452b51f11f3adbf405730e58df9cb7cd4f2e61bf326ad97314f2e6998c99f314f2e6dfa062663267cd4f454ef0df9a70f394f69c6193b82c322f39b739e6fceb5cc31482c7595a37e77cc3849c7595af3c66b585863364d1f39c7cc61dcb13327647e72d9379c6dc1223acad18a4ed4716d6fc18a9085149d95a2d662a3ef382b491242f2ae61f328f02ac234e61ca396d0b9856b0e056922c3ad68f869cc38c996b79cad53c61d4740439e19347de75acc509d9de2060ad6fd3b3cea78df8f9b0e73c206d39cf53cf3ad651d9180c4eca38c393328ee5872c9db0e5ccbfb7e30e2b6db847d9179d6b77cfb3b461c326c3a9e5cc2beb98c98e753c8f9879045cc5cca79ce455d302d4fb77dbf1d30916fc16aaf8b99871e73ed479045cc49c758913ece986d9209d61b648275a3e28e49c768c89473acfb79d6b80c1271dec98af3ec2bc48b0e0579f634e276f39a7019d30c561d4f2c22411cf8fc1da56cae48848847db734c51869db73ac224af3a6808a388fb6f19ae63960e5a2719ae6bf901b220a7a667788f9d61861128986288908944cdb15f39e23351dbf34e75ae61da58449d73099b7e2669d9de1bf36e74d7353c1de9d861d3b72d7f20b01dceb186df9611bf30e79cb0a77198778eb74c73c8cde714f6dcc3c068f9a660c0a86b7221a1f46e83a86931511 (by decide +kernel))))
    (branch 138
    (replay 7 9 14 0x5b45b47cc34c61861a26d599353cd50db9476e4434d31b939c39d6d10d2dabf9610bf94736e40c34ef98eb206738db90334d9153c36f02abe21a5b4af96129ee99f2105abe37273a9e0fb6e57f5643722da2b49109174cf9105b7e3bebf877ced21a0c9bbe53da739610377d3b285ab0dca1a375d356587 (by decide +kernel))
    (branch 136
    (replay 5 7 10 0x1828682d69383aa2653cf91995b4a6a022c26e81275cd991a4c5 (by decide +kernel))
    (branch 176
    (replay 8 7 14 0x4346e86e55905cc6ea422fe998448dd1b9305131d6d38a3b9614772d0361ced11f15f53c47c1d6738d344c57c758e74346ea8e372bf8e58b68c9a261f6938eb0868c53adb951c2fe9987da9e3ac15e34c7597f3152703bcd321f2bc758d2afe76a26d5831c6d8fb69c6acc9abe32675a3e10d1de28e898d38141dad58738c551ceb6dc3146ad5f14772d0313307dada93834c99a1aa7824e7d95f5b51f10d1ba07389393336d1f0c715e39d4f69c4848f933206af95a89869cad3add361cf9 (by decide +kernel))
    (branch 172
    (replay 9 9 16 0x1cb0fb1aa4dd5f07795f1aab6b0e15b39c6fd5f26e2dac3b722066dc0c5304ed24240c314eb1bf0c51aaf39d33ec73b2626e39da5193073b26f38819936fc354a686a9034344dc30d2720662b560ef406698629d6326193355ab18a80d036dc39c81ba6af81cec9bce3263ace5ba613336c759030d521aaf857d3324e3ac81b96d5b0ea7834ec9bbe34a40c75873d132063ad370e595f77d276ac2be0b6982d3886b722da3755f49c3bc69d4f16d1baafa66c989b88fad657da579c6acef8c9bce06288f98e7690d1df375ab13334af38eb69c53c34d270b590e2dcef1d624e86b96c389b95f06a9215addf43220336c758818eb53c09f49ca798a06996e938eb4344dcdd5ac3146eabed5834d5f1a73ac0dd1a63ad1357c3ad3712725134c75a9eb5bcedb8e5932b2624edb85ad1f0eb0d53ed2726618a4354f69c4cc31413e6a9f693abe21a1271d686b4e21ae5b0ee98699031d63744349b886b0ee9b7eb98af8d5a6e137276768c532690869c355cb43469cdd0e5b5674d870c39cb6aced49c6fd0310106196ac38e593b1d33ed733721731ab61cdca26173374c99f690829ad595b276dfa06ef864ce997316d1820e596e2be61a1a5ab568087d9731ce069abe30d016acc51930fb1e544c72d876ac69c69dab5cced0c99ce3e46a86ad871934dcdc9da3964ecdc98a908df869d731a739c3053730e432628e585aabe61d016ad0353d7f (by decide +kernel))
    (branch 124
    (branch 167
    (replay 8 8 15 0xfb1cef3887c79d930578e782c93abe0d579d73405991a706a8869a63ada75cc0ad1aad3ae6c9ba61276e57f17f0afa02cca060ed6e418a32656b7290809095ab59476e59940c18a909d62da1734049d1210dca42509da1b95ad0d1211473acc50a3a02819a62da434484484eb314484ad57db708f61c5b46287d8c99ce1dab9844c6acb995f30d012d46e4af9872e61da739222e661d212660c98c36fc489ce7595a1a6154404a3ae62be51c2d5730b51230da3e6a809147ced3ec2da808814d5244d31d6db8db97f07395f2b46a9b70e5cce15f0d5a0273b972b9b79060b4360550af9872d5013560340d91 (by decide +kernel))
    (branch 257
    (replay 8 8 16 0x5cdb7056b7ee985b4868fb6e424edcb22a386e5911bf74c27c779d35cc4ec21a375e739e898244dd0a30e99464ecdd3bd270ef0ef314eb1bf39e818c88c8a067da8eb58898eb24e0fb0ef0ad18a57a263acb690d6e5470af1d615e1d6b9a4e3561a73564f9335cc24e57a8e21ae99de3756b1d30645b944d4740c3ec34d13206081a26a3b6e9db0e2261f62dad5a4e2260dd1d6b5a4eb98868fb22621a374c8ae613b3bc1b65a9b944c224eb64d471a510d61c4342b464c27c57ad6b9a02938d28b6a4e1212b58744dd30645734342427d8ef30ee98758698eb4343ec34d3b30ee9a26db8a38c381aa4489f49cc3b5636edfa0281abe1a569ca38e99332063ac484818dc9d6a3818e898e9a4e40c27ceb69c0348af12228cdd665271933ac81a8eb586ea76b98c99d336e147864dfa064346eabe61d1f (by decide +kernel))
    (replay 9 9 19 0xe769437240ae9b4e34e4ec819b96dc37293ad62d6a3b221f634a49c356738fb242dca2621b11339cad1ba2daa3a064cc1aa24239cad3b53b5fc49c818c8a3e0c89225686656b20674c40db7374664c897f3151319143444c818c98356196ad271f310cbe681a8e1badb8939476fc49c44d4736e74e055b55f015af9b72938dc9d640c15a30db9056b72db97f021cef1b712247b5640d4744c6dc242899031d6a3a3e0912b53b21a36e51ce9921206b6b0e15e2666dd4511f0484ad1bad2a6624216d48448a3ec3a760ccbbed3899abe30ebf90f8ccc0a242f9a8e0dd485a50ef9f315f79cc3ad61ba6e5456dd1301de6de330e795d0db4e322e7873c4055f6dc39e7d9cb51d0d6e41a63ee0b10d6ac3cb059f369c51dcb2054ed871df0d339673c665df51c28ee590592bbe6e7c3215a2246295f1a713e95a374628d377df319902b49f61c28e578b71131f64fb4e13eafbe680b560d564423e5b59133280bce102bbe2051bacc886982f9ab61aa4343e6908912b42da578c308f05127d1309093e6998a2026e8568868c50c32b44fa0287cef10d1012b4484c51baafb5606287395aafa0220257cdd79db75ac33224499b4e5b443457cdd1df36e778ef8b6bce8f8af87cda71a76641f6d395f79d1f03a8c313e569de80ad634e23f7cd6b1f372d8774d2716d21a242628322af8dcb4e939a5205665011211226445b48691f11f3b45b5016fc5b5870664ad40462ad6db9d33ac2daad8efa8e1cf44cb69b757c332898568c53acb68a695f6dd1f15f396bf83be87cc5202af840489c82e78d3895e4173c21b73d473ad1f077d131d657d996de0b3a68188f84cb1fb4e57d27132a1aa388688993b375a57e573 (by decide +kernel))))
    (replay 8 9 18 0x5ad270d385acaf6fd27206a783e6df8eb40d470af04f95e9391f206c38818c39f349ca38d59bf3263266fd0353ce70a7a06a6bca0db92780d8706ad4f49ce75b40b5a4e5fc6dc80cf99cb1131d6d59bf49c6dcdfa06a78bfa1a0e7a2681901869be66fc3cad5986938eb1271d63be6197f435476e4fb1a71331f349db904cd1316b49c75b72a38d3890cf98bfb9674d2720b3e63e65fdcb3a68190db26dca9e738305b91ba9b849de70ed4dc40a3e664dab3a629ef3a4e21aa28289d6db83050d51c266a289990310339d4f0698dd81421a3760535443677ce996d3f2ad9ce9383746a8e74cc1df19339c6acc99aaada4e41664d33815130ed1ce75b4e28e28e28e508c99cea796d09393716eb586d8d551c1d3815271d673a1ae5ae610316d39c1bf40cc99ce8996a2064cc9381ce939036fc998999032d5133555f66440429a40a80d5f2e66e8d26e521 (by decide +kernel)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1398 : Impossible (0x1000000000000000000040000000000100000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf07d9e5f37d5e67d3ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 268
    (branch 252
    (replay 9 9 16 0x9084846e5b72064557351472ca68372809aa2fe20272d933a45ccf929a1b73e56132232288a8a1993265fce906e99316a3267392777d4d22217f17f39d9372d211112fe1aa445934556d0af91f276c986e5270dca662174cc36ef9834d5f74cfb13329e15f3edf307dabe53dd3404e5a8ac9a9a22908916a2263ecad0a7a06336699131451b9484fb26e62a9ad599315f23e372908ef8274568a13e480b329385fd4d242090abe2428f97f8cdcb40c1ce53d933961f24043e54f3965fd03515e712106a8c54dc74ce7515b75ad8509dbbe28e4049b91166461caf87395f30ea793709dabe37eb9824e80915814fb089889a9e584ed61c1f66a844dab3b5370e922a888b083edab29a808dfa42454889cebf889888a6e5cc584b99870ed4de3351dcb0ad29e24204e9cf8cce740488a8e2be39c7db3228a4453704848f8e7a26af8c8a8a53c9bc0624211379ce7919b96a3ac276b72ba84dd591d32d6a28908e5a661458cce99b75acbfb0a17303548895a8991f26eb5bce5fc1aa2b56b2fee9ac22022021aa74afe10179c15b2297f85dd353c5ac5d4bfa9e13361cbf851d8772d613b5a5 (by decide +kernel))
    (branch 242
    (branch 204
    (replay 8 9 14 0x9b9210b514294851d9b30e8084848920273849cc3a024a4d51ab13913764e0508192724273ad661cf917f0871224a54717314f1a551c28537584b5829e738eb1df44d471134dd751472ea5ace7a4e24229e0a153ce726e8188fd7329e93afed59da1b747c57ca3a2613b43edb9de4dc206a78eb0c144d871ab5fc47c49c49d1f404898e58404e5c7e28f01ad687d4f12777c3e43e491242202485ab21f51c1a640e0b0d31d6d583ad131f6a38908eb4ed4f075a2648448489ae60d31212855b0d30909a650bcea7ad6db8a7893b5651c9d9df08cd27815cb5fc40c79d932fe87c202a79df1131d6dbad69baea15f79c614739290c51aa7cb6e16b1d6db933050b6e7cac20af8e75adb75d44cd7f0f91df6dc26eb5c3e5fd27089b0e23e40c47ce70e7614758a78c3a263ec8fbe680c47cdb88991f244f95ad395b5b9 (by decide +kernel))
    (branch 210
    (replay 8 7 12 0x3a45657512722aa68ac8c88c11ba9c86fd7353430e6e8db8afbce4dd8529eb5a8a0e90b518273c15e77875a3e6ea72b9885c35460c66c286a94f09c942304e91210914af47d451f34cc759bab9a9a948908c2a52027ce929b19ae6615455fc27287c3b54719343ea787491323e53c3ad375ade721f61c11326e0fa284449ce7687791f1f64dcf951c2b28f8e708f8fb4e47ca8ec3b961cf56c6dd1f2661da22547089a3e22640c74a6ec3b3624235676807d3b53b484938b5a064cce95fd61 (by decide +kernel))
    (branch 156
    (replay 8 10 13 0xb6b265acc184ed914a42429d8c9a9a51407d95e4eca2903285914a57306fddf40637ec297349c103515730998dd6fd8551c61418223e50a52515736dcc3b361f356c9d8a788fae61ce47cc11331f62667393b1df4665cd1f206c8a8a2fe79d610a2aea1457cc5146ab0a2fe7c9e761d6d0eb29e2d61f223e73ae6c28df840e0b5157521708a8dfa3edb86291f11323f1983a88990587dc668f9aac8bce0a118adb9058a38578c547e3379d2901d4eb1f6a2c2eb98a797f0e70d54a5bf119b6e1aadf85ade70d56fd293ec4ce1761593535b9 (by decide +kernel))
    (replay 9 8 17 0x2da372b0829f32a022b48a4d5229114a526ab0a27629e2b40fb3e6619332262b42b5034a57f6ac26e4ccdb8eb3a48a903064c6de33284c70c998e569151a63ac274508ad40d295cc4a44a44a5276ad855348a4c389094d6ac5ccac815a94b56a68a698703ed4d8cd295fd9172c2e6a68628484c553c0f9202a7bce2424dc80b7e93ad63ce03163f51d4f2170998fb8cd29242dfb0ac9857c7594f5cc3ac9089b83bc8fc6673882e3f093abe1aadfc66484fb61593193266326a7ac20c51f24a460919a42c2ad6db8b587ca1f36e66d6161db95142064557332208a9275fd5919122612757d0114d276bfa420749da1126e8ad4842fe80d2140c23ec992712140ca7a034046453b064d1f11f1d68094f206af84851f1d64661d6dba26242285035cd4d514206ac91514d405376ac3227c8b09373be90845493a0312753d5f15924224e53d4561c5653740451c3e4564ed187405270c8a8a819151012263e453d03089b0eb08939032266a8b08d539d210819133b418a899033a45350122a9bafee58a38e59bf8cc9b8d589b9035ac57c51d5b09ba4eb5be6ef8b5835689b6e0eb06995e89a8ec99035149bc062fe7c8608818f922ad598300eb44de71154dd933b54708ac0abfac223e4dc644c39372c2a38df9370af93728e13e1da50a3e39d456444dd6b6dc5857f14721f2d6db97f77d216e575 (by decide +kernel)))))
    (replay 9 11 17 0x14729e908dbae61992e66ea3e2729d8c89390d59f644c9b88085b9373051f0b094f44c9b91f51d930fb2e61131393ed9353c9bad62424e5cf1370c8abe4dc11f3ed5f8cde71373adb76e44dcc3b9613714d26ed2ae62e65fd8503ac9cb26b98bf9216ac36e4dd735d5df0d585cd4f2be2029bb26c2815f6163385da572d5917313b3e424e454e92429b849e291b70b55fd212291b72fe9095a0dbae674d911b74854d13b2e680c2e68fa0379d394a424249c9bba60f95342b47c9018f92fe9090157dab664276cc89089c893a4256a521421471de50a524dd151293324ea2216b452535290cd9ce61c40475abe4dcdb9f20c73a45d4a6a0299857c1a680a765ac4dcb5b327497f080b564ed751ab5352717f29a8a85a8ad16b27660d7529a24ebfa4223e3364ecef4529c8758c89a64e490890894a726e84a5ab1375fd150f93324ea22ef86accca8e1870a397f5cd276ac2e619957c99b264e63347c6649c8cc9395fc4e480857c93ae653c4e51f3e45fc9ca52c99cef386ade721f61ce7836d8706da4ed5afe2720b56ad7f39d2112722a22a73c31d7f0f91cec99d29b85ccc38b998732699921664d59374446ace78584b5b5633688b0e356444e7115062b5688a6f018cc86654d39e39d2105cca1665391152423329ca2215f6649c89ca22127226af8b98ed4cc29a2d5992454e4e726e445df64e1772d6d (by decide +kernel))))
    (branch 280
    (branch 242
    (replay 9 10 17 0x1e730e6ac6ac5cd9315b30628eb99376960508a9216ad7f1e717560c2ea1dac9ad661c12757ca7bce695834e464c0eb3b423e76b271fae61611336155f05149cb227d8a29212528983ad4527249c87d333bd7301d6b986a9f732b4ea7857d850fb3222ea30a3ac99a8b19ae613928a8cd730c2a8a584e764d1f0c9b0a9b8af93760db78141f6b99932720d524eb9a422e699839d39242e5afedc85858720339e8a4d2b5613924e6962921f09ca4e4cc9bc2e5fdb98159b1852d6115304b5ada0b9b4a74890afeac8f9848b6e36ef3845410d3ed471df1f6afa4e40e0317f21b22a40c75b6e1a63ac1da64cfb0af99335464c9d34c75b6ef3a9e069c06c986ac30d933ec738eb206dba8a4dd0113b0d3b6ea294f0a295ab997f484614a78c28769d6375371199216e57f565750a7881877a761f64ec8191f514ef8404fb3062663965acfb1ce3e68fb22a797f03ede7323019df435750a39f661c16a6d8d50a3c66944bf94539da56141875ade717530e30e3ceaf8a78569d6252c29153eda77cd6d6e41a75b4869cf0ba95ba25f39061b060a1a0568eb3ec0af1d719a3ea2860a1adc82ea489d228a568c888f9826950d1bb209da14521b02a2a32614f1d6ad8514f9ab63ac9d94f6dc5b68979c2846eb4a2da142d2cce3260dcab65ac698eb16d2859379e654a5734e5bf (by decide +kernel))
    (replay 8 10 15 0x1610d38244ad53cdb0db0fb53d6b4e418a7d8b09ce2bf19b6ef384455f644445371211474dc57cd38995bf64c3228688095aa3856cb98305730758ef3055b57c5cd1f17318253d6b4353979c56c37e2e6444759476445cd3284e8c51aa75b4e21a27630ceb64c4ca99d5f23f199f6f38868eb4ddb75d45d49393721a28a5d48ab0a27236e4dd751391b726ebaa1ab98c2866cbf91f3a4cc877caf1b69c975435cb13913764cdb84e5732fea683a54516b0b54a439cc50b99b6202314e753c5cce596b47ca6a7208fa7211f6fdb779c07b49cdb8a31d6d5a6ebaa1adcab22fe77c3beba894a72b984e5870db42ec98948ed2422529c9336642fe2fe90ab242e1df66d27665ab72d6d (by decide +kernel)))
    (replay 9 13 20 0x2c2266afb6e36e28e74e4145247c9baea18a3a65fd851452ea08f97f11f61d8579d39435590406a296126f32a8e29e2024dc86ab25857f0a295a2c25d50d6945d46dcb5a8a45474c908e99b75141ce4dcbfbce28a25293ba6b58bf8a2ba66dcd29f6a68d2844d870d549c2beb994f26ef3a8a45651615f91df08f93730ac9b7e61c0a287d9336145156157c9b84cd852c28fbce80e410b9a8a2e690849c51587242ad84858747d612eb2cb6e1f369cc3853c6fd3764e17012922a7d8eb5cc5cc534ba9f6adc0a206091354fb0ad3acbab7e37e40aadb0e30e2c27d876a6ec1b4e075975242f389492122a615bf535931bf30628a39c515871732c29392156c51490a6e12912949d731291f2a793779cefad6dbcca1e71bf3bef98c19bf2661455b479d6161e0369c60cf39bf1bf85d931e75ae5109b85d4fb16b39c9bab61375841cea2ae68f85844eca791f5cd5b484c1b6e85c60c2daafad61ce57c9496b306b087c8c8a424a42427c92953c48494a3eb9bce3560252b993779db76656b1a50f3abe4dd7560ddf16d2d6242b98ba893ad6ef8c19e75858782c6fc6fc2026094d18764e05060ab23ceb0880bbe2c2d2c16938dfa0542e1df82d874542c22da6943e5755cc5b440d6161c5b4695753ede70fb2ea534d2bbe998ef9592c240a1f70ba9a90afe2e64dcc98ef89394526e7c8c98db9f21b724eaf93760e6740617f79d8790412124e24249c75a8a29a8fae6585b70c391564c99afe1616941d64cd61664bf81868f9331d62424cc75a264356161d9b8146446957f2da19351c80db71df5fc9baea3be406c896d26e5fd8717512933615a435b75140a2b6ec895a909150a2c86945395cc6945148a836eb9b22f9a9a36e45575905bf87de5 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1423 : Impossible (0x1000000000000000010000000000000100000000004000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf47d9e5f77c5e67d3ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 239
    (branch 229
    (replay 5 8 7 0x89927093a4224ebac0685c564909754dc66ca387c9015d581 (by decide +kernel))
    (branch 211
    (replay 8 9 18 0x18f3e9730c99878a415ab5856a522728680e744cb502bd1f5ac6453b16b13e28d73315390afb025ccd5991031d395ad751730e991f2e6cd96b0db6ad132769095a7c86ea220c543c13a629ce29e29e49d6b34c43c43ca324e031d3947c44d0f24eb9aea27649cd33742ea73873a265aa023562ea3229ca3e34c35623e69a9e07788f314374ad6ad275cc47c31d7311f036e8f9ba639275cca311f33615ac89a69d8bf99b0b593b5d4332bab02878b9a420c8ad666cad2e6938518699752b5ab44c9b9da094b02b99611015d41f239c39d4f051a3e7698a2025aa720ba9ce808878baa3e76853cb53e4ad0dd444eb1450a2a523e4ad1731d62b280aea1de33640413b66cc397349ced1d633661c375731d67c95a90839cc50314cda2639caf073b2266ca319134c758ad0c724e3acc899b3b4dd19330e34c32221a6db56938eb19b30e8996a9c8908eb4455ba35d1 (by decide +kernel))
    (branch 232
    (replay 9 11 16 0x6ac9995b49c9bb6e56435626eadb6eba8acb3226e47c938eb61c356908a6b0214d6ac79cc39f2ba8f38adb0e9c8949274cd915ac5fcac89b8d31f344d4d08a4c115ab597f0dd4449db7e3225650d06ea424dc1ba759214455b10d1390dd1d6889212b293a66cd8644ba836ecd9f290c522664a4868a6a020b5893b36e9880b56a6880aea2022265a84057543c534ba89393b2260cda3ef997530d6b48449ceb2b4f96040cc863b26252759148eb66d6b47cdd03ac63a3e6e8356c8933b265fcc374c1ded58e726623e7596a808644cd9b73755b031d1f5ac31d331821460d2115333143bc7391f26656cb54353913b0dd66449c47c898d35ac1f46ea76c999b0c107d31434cbaa02d589386ea724855b0c71ce99856811e6385d5933324fa666e9d688abe2524440ad3e56129a4458117330e9c8d591f2221d335647cf91d6af94d30e5fc79c9d88f9d3266afae630e6649bab6908cd8af9376ac16aaf885c9bab64cc1f24dd5b266afa9a0a118274dbf0c3266cd937445931e728e8cc888768ef1ba79cad14714743c75875bce444f911115a61d213321ab30f058376297cc34cb98c71ce51c2d58756c64e630f3a3e44cadc6612286a72b5b222be30e5cd47053d0f24e3ad7330e51cdbad6086ae651c404adb6e23e4067793b61d6b4e42be47d6b2b64dd995d449c868e9a3347c13943480a4ead97f18746674cef26e29a5d5735667d (by decide +kernel))
    (replay 8 9 18 0x24e7cac22e661d3926e15f0ed0ad97323ef39ba1a67cad69cb2233624e16a1b766cb986655b57cdd4e43b4ad8eb12736e6e8644c38898eb356af93b49cf92b56b2fe9089d873abe47c4ec8f8af93b31c2e62be34cc3a7663be69c8eb0b5a529985ad9107589995b1d680b56af8c8a769391505aa4e091186c997f4553719b2e630e266664c3a4eb597f484e90698f90ea568ad937061ab6c89ba0f96449d4444040ad44c7587ca024dd9382c5cc484758939476649bad70184ccdd13a8882e66e8b995a7c9110d316b37457cc38d324e3ac5ccc3a42454e909d4442753780d3b5d44e456cbaa421de21e4546acc3a423acad13915b484ba9ba7c85d4ad9ba8888f9331750b561d2117f454e90619f24442fe8a9d29bb060c3a3e43c86850a173be7d26e267228435391375d43061f5cd59 (by decide +kernel)))))
    (branch 249
    (branch 211
    (replay 8 10 14 0xdf9871872d63027d93b57cb097f26e37eb9c6615a3e423ea6844d295fc9bb020af3ec51ceb4442221f2568c53ec7698726e9d87c8eb181113276769115fc28c60a6eb08252a2844cdd09c95e90ad68f82b462a720f96fd5f15f0ad18a9c95e879470c70ad1825151f1991bf64d0f0d361d3b0c09110609ba21e4e4c51992b56b47ca39d611f05193e6283ac9f2b4fb05fcad182d589c8c11d6a39da938608c5145182484938eb3b5375cdd105842d53947c0698c549ca118747d591d15ce519f40b9a3e6e8a791f3b5392521610b54e51f0dd9467d60418a7d8608c553c2c2b582726390f3ed733751102523a67c9f63ac51cdb5cc4a4dfa76778888b99da2722e64ecad222948f953c2225d4fb1211395d56b0909f24e58747e2905647cca2608e90dd07d315114de03 (by decide +kernel))
    (branch 229
    (replay 6 8 8 0x47d39127272e890fa42c3830e1b630d273ee2b5fc6fcc997f4dc51c36c8cd2910fa9e2428f9f2665871010db48444c36c578c33ed295fd81 (by decide +kernel))
    (branch 232
    (replay 9 9 18 0x14f5ac29a2b68896b6dd9b14f19b5844668fad64ed870b5b36466c3a8e1b766c1f24e55b13974c1baa29b747c5d42b5394459309484e461c759272b46ea3e40680ad61ba88b7e2515ad198db99b8fd4714d0db13b3267da721ba8889399113922223eb5b0e7c8cd8dbb2614f4e488b0e77ba6c081b6454fb0eb1b68f8a39873bd390ef4a474cf91874440dd3ec778eb4843ec8f8c39de9483ec779ba3ad1109098e3acf95ac4047c9931270c11d64447cbceb59d353c56c6e86e8ac8568a33e48898a7d86e8f922275861cb53bd616ad5f18736e2225ad9b16b46619b19b535392526663f51c5d48885d49c91182cf915b66c56c0ad9f2db9ba9c90fa0b445991611d65d43747c91128e9c8484c71d6c0834cf91990c516b2b4f93ec1ba2b49f3ad276ac28a2725d50143c53d1112911f11f10108f9b6629f6e9a721f228a79d291751292b2608e9a7280a1e1451d34e4fb0ad3ad1131c53c47c47dd30c511f2b4e988f9d33050130c1ba4f8c33ac3362726287595aad827cc51291f256b562b213928c569f287dd33ed2764d5f16116b5d43cec8a1f30e9c87c8a388fbce6e84a4dd3ad0fb023ce61c18e3053911495a30488a8a948a28569f24040b5a3e6e856cad404c74e4252a283751f2029c98218228a4a42b53931d1157d936fd731ab03b5611de87d8766c272242948d5ad6db8f3880abe56451490a52df89d8c31132224e5bf4cc5ac1593ed5f6accda4eb99475fc3e44545148a9813e54d1592523e48a982175242454dd44537 (by decide +kernel))
    (replay 7 10 12 0x2d6a798315b0adc06b5a52089142b5b0247c15b80d2913a888a38ef111036c75b02b599347e0361c6ad7f14508fc6687d392fe1f2444b085691f2c2444bfa52c087c8b0a1e0c747d3909d4445153b0eb0c756c2d7019115142d6699111d6c0a52c9ae6075a5251493b2628a5850197361c40461c939f230e4069386eafe948938909273e5610dd445810b5a76ccba60dd3e423e4ec9f0a292722a9d986242455733a46086e89d44537 (by decide +kernel)))))
    (replay 9 12 18 0x7591114f3e4ccc165fc4444dcfb64c0c1222c9b222c2aca660305013bc1de9ca520c13bd11061a72484939f2c89590ef2d43ad376ac202d58cc98713964d591b706e93757e035d457c21a2724452926eafc0653d915ac4e436e8f97f21e3029d8518c295a9396b1131b74ec4e52726e768eb5cc43ccc93b24e3acc39371872d61f244475b320f961d3980d7509c84dd0f23eba89c89391f21e5fd753ed735643b4ac8484a2ae62e653cb595a948ad96b15b2d6738314fb0ad95e6d843c8f98ab58ed5cc2d6768608ed16b314e753d391d328e4dcad89b8fb5cc15949c17543c909391831995e3ad7310f1ce2bc9b8eb80d6b13953cf90dd14f3047c84e8a38f92b4eb4459169c3225ad1f129444d593b3061de60d6113b04dd2923e35680abe4ed930baa6ec189b894851463a027493764c275834443b4608d59f23a48880b51d27d9de93947080a4e7391156c44c7581b689a72ad947276c389d9474dc3058369c44c998eb15915936c75a3e3029b8939470909133b47c8afa022721867cb0213a8887490f10f24e604ad4a54f1474dd915ae030f92b22523ad4502d687aea14734c18231c57ab677b0e3ada70f91a712914734d6b3066e84a55930460c5ac568c14a58512934e1dac19d6d5a7210d23e31c34d4530a2224dc34c639455ad293744dc18e1a6a29ba274356639292b56b3e425220247c7c95ab586e89484791f4e4ed69ceb6041114a5450d31d60c71a6b5a5216b34c5acc718222275abe9c8888a28a288791131c60a023acf90dd15a2d6434af1822d6638889d69c888a7610f23e9cb4eba82661a631d29285390af937202879291012c24a5333055964d736fc4cc1ce36d854e45d45ac8cd3314f3e521605cb (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block832 : Impossible (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 224), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212) ||| (1 <<< 238)) :=
  (branch 262
    (branch 276
    (branch 210
    (replay 8 8 15 0x2be5cc76a0509995f514c3ba65ac15f3a66ea8a94820237e2027593312730e4cd132d66ea8a94894a2216a3e65ccc382526eafe998868949bab5a8a0c11331b75acdd4a47d4e58506a860a5240476a7213326e794a78af93306a95e30c5aa1e4dddf0808d515a3c8893ad0d6058312911f18556c8150d2411f33bf02afe24e57c1bac2ad630a2d57f4a539040ad3ab661ce7b0a40aef8f98f90a796a948dc8f90b54a5df5fd330638eb15e1bad39cf5cc614ed076b0a61c4ec759331132763ac999d35ccc39ba9484f86ea523b56b0898c31badf9a706152717330e3ece99f369cdd1e51277cc81ad6948a79df06d9136ac44dbf12940d853b43ca202f988099b77cb51011d3093a0261ddf3e6d399b3753310c9da222145332b57f514e9 (by decide +kernel))
    (branch 162
    (branch 191
    (replay 8 8 14 0xc9888b7e69ce5be62b63bf0eb5a12939613361c1bb02ca2d38999cb1bf13361da73a5f3187205099a52df9876ade51391d2d683e48891f2666b5870e59bf6acd695f0f90c718a3e4fb35a375874a61d6141935b4b514d01cef9c3a88b0a6285356d3b42023b5850afa020894e4ed0ed3056d21d4ea629f208929a18769c9995a29a62b0a748484efbe61bf28e4ccb98f97cde50a6869e0530ead88090f206b58a698a4cd3904386fdf3404ad9334e4f9614dd66c1df46674e052b4444c514d30a0c9982315df30b02a1a3742b6a79730891ba2b65ccad0ad53d033b415a315113a4794e986b4c51bac282b4ed40c6b4c982bd93044e332b45aa4edf8939130afbbec99cb11335a69c8fc31ce724ee5be6a78d698629a818ef9d31ad186f9a6661ce94a591 (by decide +kernel))
    (branch 295
    (branch 281
    (replay 9 8 18 0x5cc9bbe61477cc7cc56db96ac1ab23e4ddf369d9301de4a4db1da2424447483da527d876a76af9371935cc4855b7cc56c14726e6dbe6b9b56df856d111d24a457cad92974c3e6ad93b4e5870d3be63e6272ad92961c2720af48428e8093736d8110f0fb49cc3a52f9b7e29a61c61d291216e44a61d6ac12957e1d0fb1470a39f6c0888a52d3be624244dab0dd0c53a43a4eb0908c127462a261f63ac89a52c3ba6b588f8c09930e961c874749d35adf909385cd276aca39f628e28e2be93b7e1011aa4489385a947224e906ab024e8579ab31437ec08a3b566ead661c24edf80c6b5a4ed59da89851ce7a7209f3ec9c91161d5b0e928e16d4e4909111d2d382b66da7244469c939113a5bf0e93b43a456d39222c3a3e24256c88a6ef9b36c28336d5bbe11115f4a5df64c0898fb4a55b26ec9849d130444db1d623e7d8ed3023a694abec29371012522524047498e2523a4af28e1b630c638af1da3a50d26eb98c98c9a4e4dc94ab6f9b7e0e92724a42be89ba6c289c9930d525239c61ba61f6f9ab62523a4eb61d91 (by decide +kernel))
    (branch 233
    (replay 9 10 16 0xf9abe2b6cd93764d6d0d3ada1a75b59307d8eb26ec98949816b5bf5cc17377cf9b4e3e628edc95f1b91473e451d1166dcf15b0f91d244469d2957d9315f1b90938e744d5f1473ac0e934c75a3e2be89b362b61d24455f2526d8ad874a4e7d83e5131d613947c7792936c64cfb605f314712766dcf6fd8515b0e93accd844c7d8889d6d383e48887ca72d3ab60af3e4888f992123e4455b66c0db49c7d9d24444841f2629d20f688a26af84e55b0e92223ecadabe94b0ac384a5f31816b42424e90d0b5404484c5057a726e84ec2d4eb24e80890911276629d215f2d4354890d52741ec1ec9f3147cc51dab43a6ea261f98746acc3be694b0ab58948d69f36046e442ed6894c3aaf8fc8fcc3a7cda70dc8c9c3ad3b560af284628749123724a49d0af252252d5c3ab5b0a19308096a10136c6381aa36d0123ef99a6508326809b631c10f404db1012263ecc721cad0db1931f33266990e62a72c290fa17093a02444224eb0354b54042bc6998a7cbe6c0b3618557c1aa9c85b4c53e474832656cca3ad2969c3a43a47c91164d9b61d4f (by decide +kernel))
    (replay 9 8 16 0xd397303ada75b5391bf1730f9a0b5cd3953d85028e75ae6202272508c51aa41644c69ceb2b54f6ac4dca3be6c08df83ac6dae644dab0db0a79b644dab2769c8b99cf3e617335ac29f34e55b61c3b43ec3b46eae694816a758c50dd2bd734e424244c9bb5651c51c9bbe6c08484748748c544d472521ba9c8908b6be635a18e226579857cd3956d875ac44cb9843c34e445733ac69d135b53920637e2e6768808c51f22e676889a9a18a88843cdb08944c36c898eb314404224af08095e2024f8b72b420256df3284629a69ca9e2023ec16a80a9e24e89937139314768dd5ad8504e488ae702844d6b28e4ddf360418a374749110dd4e51305b46ea72f9ab6c3b3618726eb68c39ab1f31f34a5bf8742724056b2da56c4e55f252d6830e53c9bbe6b6a1d057df35b5bf0df91f30e3e63154f6155b66c57cc38dfa9e15f61d5b1850ed21a4442d4768c31d64455b5b60511115f6b4d382d462a22cd9d21731f6d387dabe0ad57c3a4fb6fc61c22663888b0e18e3a4fb105abe61cc31873ae0556d2964593 (by decide +kernel))))
    (replay 9 9 16 0x2334e45352922280c222c388886eb0e73d9b1cf0768dd4a44a474894c3aefb7ec983e59b0fb444445cf0375292028990ea661f2444404e93ed930cd874894c3ac9a26c3ba6c2828ec2a720f2c62466f9b4e27266ce9b9ec0873e1d11328e27251d0d26ef29ad099bbe336e79d20948e93edd310d1d23a63a52977d9164c60412947d850dd1d242ef2c62c983b480b021da3a591435bf30eb989c9bf074bbe0f99da74b7e0e93a6d38f9b7e94b26326c38ef8cd8314949d2e9b0e0949a636c88b0e66dcf1df2316fc485871f3336e7a72099c624e4133875ad57c9b89c91166ddf19b73c3a69491139e4e4cdb0e1273ec57c336f9b725a84442d5011825681393ee3f15f28f2bc626ea522524e8305293b5bf64d8556c406d590587689952728e44c81a521da44c066155b0ed4621f34e5815cc5cc22693bbe1130e93ed2780c3e701b02cd80e980d472b674da711166c0db5ccefb563be73cf9ab634ee98908f90fb3b59b4e58702b69cabed69a715f74c3e65cc6b55f4e47943a4888568e99d244c3a4fb49c2b43b58756df38c5bf03b5874e461cf92222be3b43b449d01127374f90e99df49ce98c59b64d6d0dd090ab612156ced1011821731f6f9889b366ac609da4486ace9a2635627c8893939e4855b31416a948891da7485a8a11122be226cd98a2524ec3a28e3b53709cb4e35674e571cf2577cc40451d296adbf1f30d5a264e474bbe15f37ef98dfa7237e73ce90d5b7e73d2195c9bb361bf28ecd98709ccca24ed5a530e9bac28f98f9ae6064c4e451d7361d5b7cdbf8cc0809298fd857cdd303a6b98fb7cda70ad9d321ed3b2643e2421ba272445477cd5b0e9139485d361c3a63ec61ca3ab6f9b3630264d3780c0dd61c3b59b44c30e1d24059b375bf1290d68d5c3a89a02e9874c4e55f1738c5930a12313759b139222c3ab64dddf5b56b (by decide +kernel))))
    (branch 192
    (replay 9 9 18 0x3e64456d16d5ac3e66fd39222c281113bcc574cdf9e526ea690d09d83b499a267c90122223e2be3e66451f1f34a4dd5ad852e63ca2031d732bbeb6c621291f2404a68a6a1ab988f97306fdf38fd6b0e7c6226628e32666d332024164cd2979472c74d9b4844851157c2027685cdbf1e53a6db9ba0d53b4794dd47d6b1390e9abe37e74d6b4a488874d5f43428edf86a91161c1aa4455f336dba3ec8c66c28b9899abe7943564cc2527d96b0ed66d1f53413357d4d43591306ef869c5356b1e566cc1bbe9bc0a14d19174d85129794f98af8e78cdbbea68e98d39ad37e29acdbbe6e87cd116141854cdf30ed0b5326999bf35aefa1a3be37ef9a5213b3cb19b7302afe3227cc51c9b8e9ccaef81f2c39371874a5f313916b3a64341136ad4d18774c4ec61c5a9b62763a63145a9b6878628b53ad930899da3146e844c6da4e4dc16a6d8c543d930dd3a651c74ca398a75ad69491164429e61d3b12113b1d69cabe29e8884e52730e1ba31449c898629d6949116456b14d080abe9c91166ca39377cddf8143e6a7810f6449bc0a86bbec189b8c1bbe0448c54e488a3e4dc3b48689b93b1373ac36c75ad694bbec88ef8bf89393766cdf84e8ed11f3149484e92918a9bad62526fd5f0a392726e4a5bf14712717323ecdabe23e44475862893a026aad60ed66d3b2522229b9b9815217cc2d46fcb59aa28e14716d69c3ac579035adf330e8f8df96b435390889f33a6af849c9b9b63acf99d35ad29645858ce4f (by decide +kernel))
    (replay 9 9 19 0x53dd319177c30a74d2908896b4a4222dbab63be74d7f8156d1df0a7be639e57cd390d307019d31ad24260c898b98d68d6a06ad98335486bbe4a58704cd9b30eefc0a17f034c6aa4ed5ad702847ca3875b5634e21aefa334ee055cc3b4c38db98756c15e3b4628b57450d1870c31b63ae334a464de51a70579033a66fd2757c40c1291aab59832bd5b61c22639d5b076b4e2d6186af8ed8cd1f22261c1da2be618db1d62e65ab2622618a2265ccb564d6b0c71d622613e7596a16a3ace756c444a6847cc724e3ac2d4e730ead8938c730e43c75ad719a520c715ec38878eb6dc57c1d643db76fc31c6d85a9d6d3b268cd0d815df5b41f630eadb27018b680a156c57c62a3e4a48890f5b5df8140ad0e72d439c878eb3156d77dab043c88c0ac9b0e0e918a9496d6dd01a9ec882e694ada36e1b721a7d933416d39cf12777c66cb9886a76bf864ddf1e50fb875a71bf3bec88adb36b6c0a47e7cc2da375bf4a469e4f21d17317319143c73c0b2783155b0a69110f92226e83154d354af47c99b36ef83752949e21abf893849c6aa524341b6939471cf27b2266ddf6ac6e45ccefc3a2da3be7964166c6e50ea4f4a5cf1df1bf2651bf8cd29794435b91731e51f6949df8745b4628f28b6bbe11177ca3c3a6eb36dbad60c718a0db5ccb51df43c77cc99f339e73a521b91cf0ea1a19121d10f64435460cc566d931916dddf93d4f06aada18a2da6aab62222da7ca761aa6b54f21a43a6442b5ad06aa8e19115b484f9b4e49ed69b61aa3e440c90bbe73c3ee035acb54a58761539 (by decide +kernel)))))
    (branch 288
    (branch 210
    (branch 116
    (replay 9 7 16 0x9d9aa2524f894a1739c7d077e0539e60cdfa72322758ef9cf4cd4d794217614c3a7216a16a39d330d59cb30669c6dce7a176fd731bf39e6ad0b93339cc3a723ea9e06927c82ce7813e80c2e73d7330e3a624e3328991130e30e99bbe73ca6afe5ad0d0ef97330e69c6fcd3c061bf4e5cb64461cbf9cf614ed02063ad0182d9939e42e7e4e7ae63cabf87c8c8a52c3873d851d339f018e7886dcf5cc74c405cf80d295acdd10b9cf5cc445871cf37e39e998665cf56ce9876876b9f018d587690da03206adb9e6dce9a9eb5853619222bf857d11644ad514326ad98311245469d0b84f844c16ef9cf2d41271a737e73caf2d539060a17944e7b0a768b998322a2d461c85ce79bf5ccefa723e93284ccc38c180db71391a745420634e8aae65acc113922ac3ba62023ea9c8939393ea6087d501031c5798347c5acc1a061f525260caf4cca14e460cad8c390d8938eb80d6b47cc1615cf0b9b7e049dbf57cb51bf20676849c8198273d1f66c1996fd5f1991996fda7454284dfa72115b4e29a0a140475b4ecdb3273c20b5cc9c8b9c56d382e64e4a10cca024cec284060556c5ce2b225a766caf4cc37e66d3961c30e30e3ad5f4e44e4c391f1872bd3360ddf37559 (by decide +kernel))
    (replay 9 10 14 0x16b73cc392918160c4544a51117f1ba11556c3e8dd615396b45fc5ccf9060ca161460d011453042e6c19ba948995730c39cf5cd7f1cf30e9453387d265375854e439eb58c28b9901ad6614dd4e5997945ac306406af96b6643eae59df1732b65acc1c0676a72080d5f2d66eb320ad993266efb32a69f2199199514891e5081aff0b9992d4306664d51993b4a11990b51429c8fa08996a2a89d1391f50d101a72183266c29d32e6a682d4c29874e499ab620b15f64c99bbe74c664c3c06a28f28d398780d6b3752964411230a26ec19da6085acc99ce43c11273a662e660cb59824e832660cb58fb1a73be0555cc5ccb59cee7a6630c89354b502b647c81ad63327d8cc9cf4ccf96143be60d8503e4ef20260c8ab0a6a849c3bca3077b7e819152170ef73d83614c13b4a110105a915404d50db95b2e6454d51da9c89c8e99bf0b98e799939d271991833a6d39b739e87ad6809823e853449c8791530456d393eae787d583139455d30999b730e7d5d314d1827d425260d5b3ea9cb9ec28c1999199306e78d39870b5306306c295b73c1f5b71a71d361c56db71733ea30657c4a4af98331d5b73ca14e439eb989d9833a656c9b8898c314640d1f61c69cc38adb9e39e9b861ce79a760c9ba1e1cf60c11315b3ad3973d9947c6fc73d5b18734e8fa06b59830184cccca9a099b4eb988f8cd9f544c2be509f6c18cd9bf15f252c3861d0360d5b4e5df37559 (by decide +kernel)))
    (branch 156
    (replay 9 9 20 0x10e9911b739e69d7313385adb72b6462444dba674685ad1f2b651e6566cc193391111157e1d10f9336648682b719b3251d6b087db793dbf0b51d64668791116b28e8987583159b1ce8991156da710db7e2d623e4455b66c6fcc1c3332b22ef8ada1b0dbc36df820b49c638eb5aca78a7b6e8f905a1714f6dd5b28e20b99d33222cd820b31c698eb6452919b43488b0641666c6fcc1b2602ff28c869990584cd3b8ce67222cd851d0d222c1b330e85156b3be0b593329e51e0577c9dd7f66ce58bf888a9e29e3ec5acc1947266cd828eb593330719a2b99ddf69c0fb1cee9ad656cb989992791156c8ce6766cc1b9e47e0c719939c8906a8c73ec738b995b29e75b6f0d89987d1aa1df4ccb5111326222e7ab6dcb7e46614f73dbf1df2fe6fce5ca21bf14f60d9323373e67875f36144cb1f869cc1ba722873d7326b4cec2c66fa8e781ab5fc51d6b77d911cb3362675cc99d9b39f0eb0a1a75cc69d852fedcc0a3ea42e326f9a1b39f0eb7ef28cd9870dd56457cd3a0311377c56cef96b0e8938b9847cdd1f24455f6dc29e4455f21f15f1df01ad6c3886d1f222d386e99b093a0224e7c91157cc386ac87d9957c39c7787790d57d875ac3740c224475ab662b4e10115f1ab3267398756c94a3321ab5ccaefb221b95b50e8ef95b2fe43aaf9ba17f21b57e0515b15b57c0b6ab6afc0ab5c0640aa7b222055b48a87cd6d2651f55b08a90295b3e43eada0f94a434e5ac819de7690d6460321d0f9a769955b12943b019bac3b5a4062fedc86eb0e40a2be33261cc9ad640a28ac3ab7328ad98753c37ead8dba9e57c6656b30f01b224ce372666655cc102afedbb2236e5fc56da73962b733b323be2b64ec56c9da271989dc0610d22660ca22be3b66722ac3c3af283b4945329872d430e5a98aac9e51ba4a28cd917d5d1 (by decide +kernel))
    (branch 192
    (replay 9 11 18 0x998d6a2adc83b43756b16b37e5a8e7844c69ad64ed273a64e922a66c2873d9b3e65cc6e5d345437426edf9155fdf55646445b5f50b69910fb53d2719947c466fa99151c2022858518a3e67d4dd1f547d332742246289d4dc6fc64547266322e99e5137322f98ef8ef9cf8cc6ac455cf74cf9bea30e7cdcb5fcf90bf85aabf229df30606a96d74e05030c5b513063c1616a34e1b466df9d31ab32637eb6a1e41648b19a1b4cddf814f906db2619336c6acc35b46fcd39a62e634e202dfb267593310d20b49c434374629473a6939a61ba314eb14734e99ad660d2964424ecd95f1294dc4a416a51c56bbe7cb222da31486cefb7e51c3ac23e53c7d9cb57e0b74c53cbf94718aa28df8508ad914416cd9ba416c897f4cc3ac51dcf0bfb56b58c8a9e16e5642dc8ccc76446e4ac8564ed644d31d6df8ef9bf0dcb7e77da72fe99a021f65aca397f0efb4e37ebfa663726fc566451bf1b728e5fc91475b7f1983acbfc66e5b22a2a52c2be61f321f74e4508a9cf74cc19f38fca2532c66fa8a2a0511f2661f56fd8556426e37ebfb361f56acdfa455cc21b85c24e646453eaf99cf6fc9d3e46fc48ab9ad6372173914fab7e4ea5260c3e6dc8815933e67d4c199b53c9b8435bf0a11b921a568c54a573455e553461430a434454ad1f3915296b413a3e8a695a0b557cb59bac884e8a695a3744a5ad7d511 (by decide +kernel))
    (branch 204
    (replay 8 10 16 0x191444095c47e1f5ad5f094afe9ba4e32666d3387413b7cc8cd6b49c57c73849d5b21a47d9b0f916b4a50f64c51c51ccd9d299b2207493749c3a5338743a59144429acd8d382259b5ac4a4404cd9d2445936466577c1152846290128adc81f4b518a26651426ea287d8cd9de99bbe508a28e782464577d333754d02b55b1baa290d88891f266ef96a7485ac899031273bc7ca9a4a434c5fc0b749c36c698c747c9166ca3a667485a8628fa8886a8206df9332446fd7f3a4888888ad8d58d391156c99bbe4361472fe28e5fd5b7ce3321b48b05b7e72d4d4a5456443e45153707c91f252445932660bfa663268991190c15f33699cce4463349c223289cf047d5f15b222cd98364ce7ccef9a9b0eb0a26b8cc85c4dcadc560cd93764c26edbad6f9c7e26b5ce331cf32701ccafa86e50108746eb6eb5a053e4514e91932fe26f229f5455e5 (by decide +kernel))
    (replay 9 9 19 0x5664561418e44472c37293b7e031d135aca78fb404bfb4e1ba7d5b73a46acdcbca267073b726fdb75361d6147d4445851f55fc21d2b44ea22c3b5a1b7404628e9a1d3eabf81d7029a777ce78808c51271ce21e49d6b4a5d310ebbe73d3303ed333747d41ba31e1777d01252df8448b505fd933ec9989b97f2d47694216b13724edf9226e8c56ac40c998779331da50818e769226e8759033564ccc56dd4d0ed30485c85d330c11df49dbf1bf08155b266ef893b7e47d9b0b511f18a93ba6d3849ce5893b7ec9afe22674c49c912fee784cc8194219b47cdd6dce95642e630ac984cdb7193794355d38154d021e4dd0164c4cc614819da16e30cdd6dd4d5640939aa39dd31271ce7961b1d31e551d7304498e3b53712723e4cc88893b7e1da2253777c77ce5a9ec9829ae9b263262d4628dd049dbf26ec98c2a067693356488b4e266105a063ad5f1ce1dac2886d031d6b9b7e37e40c62a6e4443ac30a80dbf1592e64dd033b499b4e2063ac60a9edb9871111bf1df081a4e1129bb7e0894ddcb64c44c6184893740db730eacafe748818bf96a1015b4d51011de43c56ce98adbe67d8999d339c44c49cfb6ac2b657856caf35456cc31cedb8db861b568195a10f1d630a93b7e0fb26674c44d5b2fe466b98eb6fdb73742e63ace986ad5f82dbf1d369c22693903396bf8818eb1b937e39c999032b5b73a52964545 (by decide +kernel))))))
    (branch 268
    (branch 210
    (branch 306
    (replay 9 8 15 0xfcc8a11f28e2723a6176fc43e9c90f9b739e74b0e39f0dbca0c9a264ecb98a68939391f476ab64de33436436f28e9857e33436f2b0e28a13b48480ba24dc2bc9bbca3ca4ddb75ad851852e637e60caf8c284ecc1c666ea3ec387491130e73d3706aa6e1d125243e43e57a8a6e8948af85799b375453a495d0f84e4a12bcd503b46a8eb4841da5793b43e74a8a56b0e73d5b0664dd1da0893b44ea8a49c28af9a1e9b8332514ad1d27688f91109cc3a2764a54595cdd06ea3e4de1f61c56dcf5ae0309c89bc9f018cc98736e73e1b0c29734547959913942e3caccab660c80d912b439f0d9d3914664c3874d6b6dc74e1724542ee79d2a78e787d5811f4604103515bf306c8866d453a50dbca3ca3ca0a6a262be4dd030af4edbf13b0e940d27ad6a282513b53b080ca24451324edf8df91556dd17cc0c9abe8993724e61de50cdb0ee983a43b49d8fb4a49cbca3a607d4ed19bcac3ab70bb0a3e6206455bf0949991874ec454cc9ce33281be6ad8cc89b982c19d31d336e332f99cf86c37e37e66d5b3070b9cf21774ce953d7f (by decide +kernel))
    (replay 9 8 17 0xcc85a84054d08150174c2023ecc1a72f982d5011450d24e4fb1011393ed5b85d7f3548884044857f35464c49cdb9015ac202f9afe609dac28332a68405995ac2d6a2a72445850d56446147959910142e202cc8a68405995ac6aa422e661c404e70ed10139d6b304c8a8aad95a2e61852d70ea8a15b53410351d5b26e404889b75ac01f5bf3048091144d5f1132026dd6b01f4c144d0b90156d7f16b27260de566437e4ecc2a721d310156dbf09bb7eb9a9a2e639ead8c9a6ec1849c7589d18243d371376643069c9d361ce7874d851d33069b8768c18afb32808cca061830afb3289be630a81982adb6eb5ab26e82d673cbfbcacc89b8b9c2e17385de515f33674d8739e1da1d36146dcc39cf56c39e40db753cad0c2b6e61c9b9bab583b5851850b9bca26e49cc3be630a81b3620230e73c61df366d3311320240c57d335acdd5fd453a65114514d1d230e5acc157c22a53429a949bae7ae636e57d5b07494d1f4c2a6e25244453488d12bf944a9e42e39660e0b10bafe61d8529efc8564c11993a42524ddf339e43e60d990645bf5361799ca266b79645 (by decide +kernel)))
    (block1293))
    (branch 252
    (replay 9 10 18 0x3065ac5fc664dbad660c4dc86cb58b591136eaf9378fd930b5c0a222a28444b5b6e5fd2161d6d073e3f0ad0c515a75b6ea285acbf90db9e28e242bfb9633639ea3861afe60d115b52722a2b22524056d101436a2873e1b455bf5cc1a72d6db9935b42fe61ccda4373e1b53c61c1916dcc9c7ea291521730ed2ba60dbbbe9084dd9336e24ebf96b0e7b6e33626ee794764e3f5148a80af69cbfb6e64d4529e1a55156b12961dd36141ba3a4acafe2b22b27496d53c4344355939eb98b68fab025142b2d2a2ae984459906ea661aa908c98535011d21d286b360e91832193b29a29a3059374d451931931935fd9b45464c6ac4cdb70a38a3b36a28efa66c9a9a12126ecd874ca3a8ac9890890a9e4dc9db6eb59f2c28a291523316d26ea684ed7f30653559173445817d4614111514999d21219ab56e1b15b3565ce0b534534332ac92156c3ecdf95b3a488afe21b6643e4a6b02b59831011ab23e43c875333e447c9987693318a435453a488b26ef851c565ab17f0e92fe4cc5656b6659b07ca9ac085fd2726e3361d2a2ab610f3e474a3e17f7d53364cc1bbe0afa6e2be4dd5b28f2782b651c8f9f22b299b0acd9836de3306ab021aa3a488a8ae9b222b62e630aad9ba4043a51103a6b581545a91299a026a864c74d6b404c10c1202202c99ba10130434eb9876b0a8a9d2acb4b02ca228a4546dc74ce58a7be6d397f484514c09df53474c87472c284748c569df353cef98332288872cc18e9145326326e58c0a1d5acf9944133565991590f974d450a39d3396f98769013a672d596054d61444408a96b396809aa32672cc10c10c1454e95665169645 (by decide +kernel))
    (branch 204
    (branch 258
    (branch 296
    (branch 242
    (replay 8 8 16 0xb5b0f018b587c9131d70588f93322649c758b590d7356c3bec996b0a3a1a49d7357c3bf198a3c063be6de430c9a4e21a3e58736f0fa769c81216151329eb59930e9242d2844c4ccaf1a53ad731131733addf0698eb53c244578eb47c34cc993318744c694eb77d5b0efa1a133a1a36e75b2636e3acf947d5f4e40e93ec30a6eabe4dd931ab13947c9bbe615b26e272afbbf198c2c2e0578eb56cf90e90d31d6b993753cbf851d85075ae606e9d660b564cd5977c7cc5fcc9bbe85c24464cbf982d581aa2b521182c29373e55f90c326326b5c063be90c304908e926ef9847df33e57387d270284f9ada4dd2734a266515931a51421f2c2a722b227230a93a1f7cd7f4ed9b0694c128e9389bb262da42e43461d2115942ed2ab69c864d3921f49d7f72c4e58319315b26f0f886b9617364ddf16b39613751e1f3e645 (by decide +kernel))
    (replay 9 11 21 0x1bac38222c3ad66455b11108990f18236da730e5a99153c23e57cdd1a72d4645115cc9b8a786eae61ba9b88a8c11babf8a684353920230e75b265fd5b6945fd0d85fd2713b1d6485b756c4848890117f51c2fe90ab6d285fd210939332428f8939cb0894ed7f222df8a6993193444454909115fd5b8c5850ac80c23047585790f18e3ad1f375135359b06ea3e1d24442428fa4eafb7e37e0749110550d290a4e6eb369984fad39d2a393712726e24e4dc9db7e24ea3874a66bf8c997f2224ec4faac85aa424454d56c28e222af8b594726656d4d4841d24ec49c75a9adf866da70879baa6a66acc8a11111164d5f08793764c3747d8d31931a63ad5f49d6b27629e5649d82456b0b9a4e3ad593b5ab0a7ae624e222698eb4165cc86d05a9ecd849c7491157d9301b6245f330475a4e12118231c488a31d66e90d4e4244749110dd18e3153964d6b47c2021d674911514534b59111115fd2103e48911998edfa9a9cab6222a387c9111218c4e8807a1ba2a9f244856424ead8608b547cf95349102a82a9227c93acda66c880ed1f64cc304eb3750f565831211132e637ef993307d9730fb2772bbe6a38a696b6dc5145353364c535393e451cdf9cb306888535330c514243448430490a666e84ccdd3268087d921202bfa4e16a374df861d6b3968f8a6a6660d395661d18521d4042b66e8224c1905a66c295b5342b644cb51823545cc5359b30619b49d3314d3ec33689ab66eafe909111d21333267690101a450a66c2849c579f630e8998356c82cc18c2a66226ada9a11322a6090164cdd1391871da5a857ce5a4e3ad0122a0b5405333a559695df (by decide +kernel)))
    (replay 9 11 16 0x2fe1111f23ac60adaaf9370afadaadbe6048488b6e222bfab6f9b0a2b616d47cad87cd5b61d3936e1871291da1da5a8c111f11f57cdd5ac3264e8949ba4dd11115615bf08f83ea9e56d856de6580c6144444ed8715f4cd6d0c2b4eb993713b35672c57d335fc0c71d68690f6ac13a86a6624243c644b989d3ac3ac87a6613a30475b0e8f9370d59335b49bb6eb58acb0634e44418e34c66cd297312161527266d3834c50ada1f634c51b0ac3a7216d133615a72d660db724f5fd5b1f313960c322df87d53960e6b91456c4e488b0626ee5856cc8b7e27230a888a795f2e661c9b9d2c1cd705856876b3672c374484758916449b8909370e924276b36b589d88a8e964c444445130e91da9dafe43a3744e4374758d349d9126e3b44e51f5adbf1f313b82c1ba88ae63023e722ad63e649d0bafea384a474862a22c98f98e90dd28e888609115fd2722a11166d3914d22a4161a628a6eb6ed386fc9db6e37e24ecdc2e0ef1f69d9277cd7f0cd9a62d66ea7290ab660c3364dd9324e4e43745fd270a116b20b2845aab69ca4228e12916b315136ac61d5b21a4446acdf8749d62b66fd3909d4444450f08f95b3e47491166d93086ad64dc4444e56b0e909d445936fc1d275a8e0e91ba9086e87cb7e11205a95e34d1f3b59b0910fa75a721a63ad1156e0b64466c4356b13922a2523e50f22248415a3756b16a75b4e36e2260ad27ceb139222914db242d397f49c9b8bf8898898769132852723eb5847c9d22a888568a12222fe74a764ddbf0b529a29a454e90dd1d63a5112fea384edb715f0d31ba51d9b26ea687c86e8b54e41badbb7e0c723e45493a9acd93764c51c9b9bf4455b7cd6d995df (by decide +kernel)))
    (replay 6 8 11 0x436614614b6901bea7cc2daf988fc9bb0ae7c3732864d7f0ad56cb686dcbf96b514e7b0b1981131ba1f4e9222c28ac844cdd1d2d2afe1820c2568438579f64cc9d942b68445852da222e78375a55fd5b7ce51 (by decide +kernel)))
    (replay 9 11 17 0x29ac28b68f2b6e73c77cb98faa9e6ddd3045444a263ec9388aca2df83ec738fa5adb708a9296fdcf6145b4f29730f28ad86aa264ec7d455850a2929615d361d39053449cb595ac28b99d32b673c39ead9e53a6b58b995b3a6c89592dac388881f33ed5b8cc3ac7394f1f6e9a9a1d30c52e719a9ac896d6dc6e57f48453c47d01bca5b46dcfa9873be3ea7ccc1b9e3ea1df6ace79f336e2b649d8393cc3c6647e6fc7950bafe77c85cefb261bf34e1f66fd7f336a788cdb915b2fef29df5adb70d68fac3cca3ea42ebf8a29f56dcc39cf3bf22b0a9c8374b995b1bf16a3150d61430a9c87481aa3a5a77cc3a5cb1132e6e9afe8ab0e0e99bf18ac2a1ac986150d26efaca3028b68949cf7d42b260d1561c2d64dd851375b453df56fc29efac2e29e614888d58e79b747ca39335344446aa6e0b9c0732bca5fe056046b50e90e911434c183a6af96b8ccc1a45139050a9e5343ac88b06c0a1a29a9b83ed3956df33ca02b5877cce7876c673e9d23ca21a6148894d2fec0c0a183354306614d506fcd5614b5060d15354a14e4455110a2a2a608202df96b514e99443b4306454af13a2d54d20505ab0a30a0fab9a2a8088a88a8f99cf42ec189391581501944d52331e59942e702c8a07d45476ca260840583205101252e98948dfa0513a80ae6a684490105545461dd11cf36e3eae98758af1f56dce9b7e9482bd22a022b661d151cf07ccaf39eadb7e7d5296153937482c9988915b1132889496a3b40c29aa578df98331ca1101252454b51f428422a5095e1f369c3065791f6dce7a526e87687d304e9565a5 (by decide +kernel)))))))
    (branch 250
    (block1328)
    (branch 214
    (branch 252
    (replay 9 10 18 0x64cc3a8a0568c53e44dc44844cca809930c50894057f3541126a89098a37e5fc9ba02a6b030c8c998707c98a434995010c9a023e4ad2fe21a13a80a9ac0c8217364c85d7f1931935ce1f45422b0c864d475d4c1834e87d475d58711520b4045acc99a751cc1b0a22a34e6fd0128eb98868b998a3065358508aa022e651cc198a147314e95d5371a739e28e60d751e739e5d5931cf1bf14726ee7c828aab62ea604905155fe05069a8a29a81464d02a2a2e62e6df83ce69ab6c9a8a6a8a2902a2a28a2e653c62a2aa6837ec997f454c156419b15b13782d7345490c0a16a30647e05064d275fc2e6c9c0a8a9aa7c88149b902a1a8a90f842f32c3287d870f3b2673c69c61e1f0adc32e7ae702a8a74829a568c55148aa2240a29a814d50b69aaa281f40fa609da0515ccbf8793144ecc99bf19353c1448893b61c4ec1e428b26b983c85131464c2893327640ced1a766cbf95a193034cdfa4e56a765cd011a7326cd97f20644a8a74c52c883054d0c0a193e4ad102ae65d4889ba101128c0a449aa3745fc21ab99f256840486ae65fcc10a393369c5fcad2514346eaea445150c1bbe1a7306af877d5b23e4cc2b53b61d852e63be85c2d4374c15659b10cbe630e4cc9d8516192524454f79c90502bbebf9d2d28b685b5df5ac72d7f16d16d2b30d8bf8b6c32efb2617f64c0bf8d58a5df64e19614444444b5b0e2294a2d3888888a3f865cf5cc43274862a22c99019cf10d2224524dc88adac996b16b22964c88b0ecd90d888ca2094a9a4ec2b5112b6f9888a6714874914b96b9888932c36c984459140d7f19345294414f26714bbe45279d6b0314999d229e4ccc164d7f86585514614b988657330ac997f1932fe16d5fd4f034eef9272b46e8f22457344515159074959944b5a2961430af383a488ca2efafed28ef98526e2b240a3ce77e6586d7f5d61d (by decide +kernel))
    (block1350))
    (branch 270
    (branch 232
    (branch 186
    (block1370)
    (branch 210
    (replay 8 8 15 0x405391f2c895a1291f21da1f5392d6c8a1a24e4848890da064ec99888a263324549c857cc3a262767da424cc3227c8c3a424e50356c4e49488a499a5226640d132763ad4d5cc66501ad66e81371031d614299a02a69395ccdd564121354a122a16b2667c87ca2a56815e39dcb37244ca3b0e242bf87d0a7a0628e0ef28e90afe9983e4af2661cb53d0305fcb53e46e46e5473051361c814515ab2661821f2565ab61d152845fc3e451440a7d95e3053947c276909de37239c3ec7587cb56c3a2a1331472193f28f93361cf944cad3b417349c4a587304814c3a2a0bf914b0e8996a2b41dab99829ca1a2524dc9990c894bce814fca8e3a679c44e054e44e440c432ad92949c4e481bceb588a52910288a5a77ccaf4e5335fc266899271d645486514a5257d8737561 (by decide +kernel))
    (replay 9 10 17 0x3271490d8868eb1590b5b364340c166c9bb56899429385095f21a99bbecc83ad4d1872d65681f22d656bbe1f2e9a9a585270efa4ebfa420404ac93339c4dced77dab454182322568eb0fb1d637473a660568753bcc11f21f2808eb129375276642b41295ad9b2fe6e8c548415a94a2a888ef84a51313316b49c5ad870e73141a71df57d9339c7796a8084a5a71011f6db9874ec304488db98777d1f0b59a749c9d91f3b41da60a1b1486280d6168f91e4ad0739823e83492922a6ea229c8af9b72c22e6ac82e61934045ccad40d4d645291b92d61b75141292b5bf40d730818f95356d4843262fed5a9a5851509d89dabe19340681b36182dc8dcafe3721f639d7f1932ff0d8c987cc6a8f99a639cad09d9a639cc55fd0353c23eef90280eb1da354fb1ce62a3e4860d51db14ccf0dbcea7ad6c883e428e79c93ad640cdd0a394f40c2d681a4e1031226e8e78b5bce3730298a8f9da091182df823e60b7302a1a0893b47c860a1a0df9f67690d40db764573081b4e20b5cd6b2763ce82c77df30dfa021736fced30443ef985ac2b55b7cdbf0db79c2d428ef398a899f21f36fd156e5874e436e5fd3324e12911f2ff2184ea7cae70f82d50108f91361cdb97f3e6196e539665e5 (by decide +kernel))))
    (block1398))
    (branch 242
    (branch 166
    (replay 8 9 14 0x11489b929127252485df05ac81b024e93728a2d64dc454e908789394734c73a525683bd1528a5d4d50e918e5ac5acd31bf26637ec996b39c9bb9606a89095adfa5215a244f95ce45646190b599b05d5df5acbf9376ace5c32099ad62d64dd5b5cccd890d19ae65fc11f90c3ad0d5cddf1291f21d676a6ed584e55b0948c53acefb561391d6b5823e9c9da3e47587ca6ed5be6d39cb8163104a56b04a5731293ec9bad6f9b0236eba8fc915c1624382c43da72feba9156ac44c98c2022e6dba8a454bac3efcb7e19b6dc64412734c8a87d88aae657c57c7da4e4dcd56fd817cc49c9b8d518a051d0f44ddf11321eb994f0e94de0b20b455ab20b0f9131bbe808808a79273ec1f2b986a8c577d0f26ef98a7818a8791f79d730a122a31474851d0f2be8088991521e21e809aaef93782dab1375fd75865b9 (by decide +kernel))
    (branch 280
    (replay 9 10 19 0x87d75306904272d382724ec49d296fe1964e17187056c5d51f354514e9864ac89390323e9c824e0c33ecb514540dab355011392b29d85a8a28449012d6294a5bf13760c29ec984ec759da2be60cb505a8c53ad4f02d4eb3b462ac2252404a3973075a52a79aac084ec938eb2b49c8af9834057530ed38a38a791f57c9b815ab9a521295ccaf9378654508f937121113202314c9a1e4dc404908e93ad458658717323e0ed43c3be5aa421f6758e8a3e4ecc18404eb0fb1d6a2b724de195d56b79c6e412121e7cb7eb085848097f09126ec9b7e17329e4dd6b2fecda8a26369c26b5cc51493915585bf3962ea4553786641066d932fe9484a4d526e37e61c9bb360808d518a878af8c525251d7326ed58a393766c4841f61b631513057b7e77b565cc9da72c3ad6139252cdaff0c8b59cb11523e1151d640cad53c47c8aa723720eb53cafb5680b4e60c436df8e8ab65ac47c7c8b9a4277cb0937121081b7e5aca79df2fe80915745ab0c39376ac1f2c89376fd3b1472fe4ddcb13760c2d67c843eafab647d3930628a87c4e45ad272063addf51c20357c61d453bed59834048a81451aac2a023227cad660d0f26edcc32baccaf9887c23eb99376ad5f09bc3e9d85cc9ba522c277c9c8809296043749cae6094ae69c8f9202e8abe3be30477c21a99c661394cdd157c9b831456b028cd296dd6b1b71296044a437463ae69cb0672c16b3e4ad1d214f6ac64d01ab661c07c91f5ad290dba52ad89390f18147c749da6e8375d1315734e5a71332b21855ac5cc375d157dab30630e1d29b842eaf93b13b49c9bb2642e4ddab2290dd48474a6660ddf66c336d58564efb56b9983145272f9b4e129605cb5fe05 (by decide +kernel))
    (replay 9 10 19 0x40b1482be5a9f228a768a29373a42b6e79814526a81f29c92177d148ad8adc36e78749214dd6b14524228a436c09aa28a4856b2fe16b0f91aa4dd0db26af9835d417524460cc89122b4f9145242454e906aa8a605295ccb089494526e39c4dcd51215acba8948d51ce9c86a8cc9215ac5accca7230e1391ceb5bce19979d475d4f972e458641b73ceb58c19e769c60c999cb5fc6dc2eac1b0f0fc8228a5d47ccbaa2a2e65fcbac3edf89c860937514ba82b545202df84044a573129094ae6dbad6f38d59335fe2b05cd0da6321b4c6f98c1894ae686ceb6045d5b779e1f8a42b6cd98310f0adabe60cf91ab3068ab0e1d218343c9c9273e48ac3e28e4dcc187c8748ad8eb28e7cae6db844ce92023962c2c19f23068ab0e08a8eb3a47cae66661f5d449c8799928a4e40ad9e76ac79d9930e3327396a19939d854e461c9390f0eb406615451856dc43c73818644a1e0eb2d55f057e33224e779c21e39c896dd995d479cc39b717528adf849d871cead9aa808ba81f649dbf6154516110fbe677d4561c2e628e53d0351444c3549d87db7e1736149f49c8f85158539c75a7211f40c938afa7661d9979c6147d8e71e71d611327653cd31d6ccaeadb9373a46ac56c27413a938cca1eefa8e3029bbe61451377e4c193ac38274628ad1aac0836d1f2269c8898e918a6640c544d3961d450c3a723be227018c1a9e356b9a4e17349c0eab99d620b5cce730e8f835482cad18ab99833e60c55cc28462a8e20260c665470c31d662a9e3328fc0687aeaf3879cc50912b4514ba8f3a9e4eb6e7cad62025d440449c99b325d4d51753a42024a4e71833553905a8c5044dab2d46fc5cde742e8795a16a6ab0235666428eb9b0e9c86146ab5660c37e61d2714730e81b96ba9f226e396c39f90c3b363066ac99987356174557f865b9 (by decide +kernel))))
    (branch 182
    (branch 280
    (block1423)
    (branch 268
    (branch 200
    (branch 136
    (replay 5 6 8 0x9c98e6e8c511504855b0d34552928a3c95a0f23e49d (by decide +kernel))
    (branch 124
    (replay 9 10 15 0x77c1d179d730a1202050b364edbf0e99ab43ca388f922b5a4eefb020b5a4eef8b5bce73cdb8e99ab2765ccc183a6cda4eb595b2252103bd5f2240b557c49d9b3060b51468f9871130c714d25261a3ef3ad6449ba112628ad8af96a15b80c61c4ed273ce518c70c31b6466f396a949429c86ac75abe02d4c7186dfa9aad8375bf3a69d8759870b9a4e1735350f23339cad8579271d630d19a3e406a7a4579d6b5d466431c5a85a849cb579d294e46651516b39e6642aa427481f6c98eb53c5cce98e88eb6ad5f12708a9217455f56ca38c387390f64ce98b995b30e53dd14ec6fcef89d8df8d5a9aef9cf53ca38cc9391df39e90ab6cd82bec3ba215f2d431d8728e3ac16aaf94d43ddf057dbf49c7584054d19953d0f79c49ce78af8ccab651ddf15f61c15f6fd270d59735350f0af98e3ac87a9ef392224e4e8d58d5b9e1ab57ca7863ab6f38d58ada76c3a42b598318717313b74cc1b6e1f6534a786d91330eb5b021ab57ca795b306302b5bce0c3ad690cca14d454535270c0a4ef3853527486454a4ad (by decide +kernel))
    (replay 9 10 15 0x808e729a29a2b65cc9d8ef85acc70c73ad1f01dc6dcf3a3e2b62b4db404c75cc31cb59873bd5f3745342be4eccd857c9da0220244c758a347d6b77cad9ba73a720c50c337476a72ac86e8808ed01d6c9a0237e8f95b57ccd9ce44844844ad66285cd019df2033065ccadbce22649c18719889c06f3ad66e9420ef66c6fd730b556c3ce87ad637e6ac56c9b89b8ef77d9b1211bf6056b12122ab985addf51ca10d599356c79d6b08f8eb79c44c75b6e51d730c71d62be9386fd275ac37eb5a1e51ddf374186ad9471475ac484ed122b260e71d6df9d328e4ccb5b024e84e98a80a9a0f39f63bcad9ba2b651ced0a78fb64cad9ce91435664cdd15b3bc3b43ec89b562be30d5b10121739e769475cdbf30639e39e508ad9471a680877d2737449c49c99b2674cef66c0fb6fd9319922a22a37e80b26ad99b39d4d139080a9a99581265484302914ed79c77c57c4f8ef61c49c44d39302f39bab595a9488a93917317351473cb5a420d3484ed031c9f64ce78a39cf3b51502e719bce8f8e71df49c45479d3924e4f808fbce4ccc364c75abe39c77d274045ac4e48ab9ea396a0c218731d0ba42454406f39df1df4ed271451e73be3be9da4e39e8ac8a24564c49c16a93a4564de739cad4a4e9 (by decide +kernel))))
    (replay 6 10 9 0x74c60d730e92eaef8efb3215915b4856b0eb60d6113713a242cca222e62424453717f32629ac093b2221215157374c1d224e7ca9a22a4855918160c3068a8c3a174851177d9b (by decide +kernel)))
    (replay 8 12 14 0x7c8a2894b0280a511591f2608878e7127226af8938604c324eaf893a9e56cf916b4a4ad061d6b1ce2be5a85aa522be4ec22618e30e619e747c895acf91db20a722528883145a8b586fd732d64edd31df64ce793c47c57ca38e9a3e5ade74062be4ec9985ccafc9e8fbbe6e828ed393b03c98eaf95a0fa62a2215f2d4608c5434326a29110790e71d636cef94f2d53912712714744dab15f1273ec77b3624e2be186a29de3ed931854ec614f38938e764d4f2b5298a591 (by decide +kernel))))
    (branch 280
    (replay 9 10 19 0x32677ba61f6bfb720c9abe4de3372c74c8cdcb2e62e653d836944dddf1831932664ec8ad6b1f32b2b084ec9baea2660fb1d6dba3e4dcbfc562fe4dc8f88791f2fe7d8274449aa0f66297f4cda75ccc1bce77c1de314f91332026a86ab4e3e685d9b306e988f8b995f74c2e6f39d35fc1835ce333bf0bb96c0879dcb3265ac998af9372fe1913e494a3e3324a475a224ec695cb05149093347db739ef9ab62b256c5fde758413951c2fe89ab62723029089c8b75151f26628e4cc8f9d6db8a39332fed393707d929644ac89b91f1f2db89485ad1f2767681f28fb2234e47d594cc18a949d6c08dba4269451c43c0fb64cc34e443d1308798a75abe147266d39de1da3149993b5fc1f228e6a83d98a4cc39c6dcf93b513186226ac84cc769227581595fc9c9dad3a7630256431c868c511327656a723ad6b47c3ad375d5e75cc584b983bc5651f1d6c09a51452424cc3bc75ad6db8a791f145266bf8514759218fd5b6658574c4a44cd810a2a52c886dd1f1b74cd5919b19b6dd2134a02763ada74cc43c99a8eb98dbb222b651c47c2263ada71136dd93034d3b1d644da728ec8ad69c8b9937566335d415f28ec297f2b62ea9bc662b23365657f85d9977dd1 (by decide +kernel))
    (branch 220
    (replay 9 10 15 0x19356499afe5846945fd811b75157379c1d3266f98569011bf2b6486f39d3645451d31017cc2b476b6e90ba2694202314404ad111056a263bda715b6dc9b8af8ef2b62b664cdba3e4dcbfbce34e21e2b647d210ad91f2b4244c53adb707791f26f21bceb9c66e8aeb1483ce2024cd5f6144556174c404695e75cc694ccab60fb2e70b86059979c2e61d2314fb79c66cb9c2e99afe0af9bf1d61d68fb021011d299a8ab9890899947113222dfa8aad8226bf8508c547d815ac48456d9903a469b261d299abe6fd4574d91122a8a1d29b99909991f57cbf84cc77abe0c520275ab61f60c744c2b4629d6b5a3e37e51c3edcb276bfba228a4453715f1f26dc7592111f2fe28e62a724ec28e4ed7f13b3bc1d64ed8518a8fb022022227791309d84f9d6c9a8e28e15a3a5bf47c6053714726e37e8f830c6aa023e50f1d6dba8ab9c66ba87494f33228e47c26640490a261bf64c3ec99b6e1d28fa8aaf86dd5f0445132424cc8fb6e0a2a2694911242dfba2ad9370f90afbf24cc47c47db751490ab63029bac21136fc515b734a1a544c4e5470ef056b7e8fb6eba8d28a2b6e73df90405e744c1331d6315e70ad6fdb747c6fd228ba9cf31547604322a28808c5605375ce337ce19 (by decide +kernel))
    (replay 8 11 18 0x19986d8516b25314b2230a5fcb9a296944843e6e9b02087afe82ddf06ea5244435494834e0b274f912908794f0911d68fbce0ef34e0b3e4ed6042663ec9491164c21e4ccf90f934c244eb6041111dabf8f99e75ae333a61da4a4888948a39f24459386d9974432618e7688785cc87a3ef39aa7c88895f2d65cca785ccad94f6dcf901273ecaf8eb56c23e878eb5ac9bc66f9b3207c8eb44c44c6151f1d6ad847cf95cc0f90cc8c737462b028793944c56c27c8798547c9ba4e2b647cb99373ad6b8cde774575644089ca2c2b324663cf288c997317329ec1c2eac8b98e9ac24166dc80a9e4dc0dfcaf15a42bf8c1b9e2c260de76043a44442c25ccdd202ac8405cb3a6511d309dbce85dcb915f969619 (by decide +kernel))))))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H3_R1.H2 := by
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
  have hv4 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 224), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248) ||| (1 <<< 212) ||| (1 <<< 238)) := ⟨hv3.1, set_color hv3.2 color4⟩
  exact block832 w avoid hv4

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1_H3_R1.H2 := OMA.Green14Packed52286.checked
