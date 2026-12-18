import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H2_R1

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
private theorem block1034 : Impossible (0x1000000000000000000000000400000000100000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6787ccf0799e1f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 276
    (branch 238
    (replay 8 7 16 0x77d117443a677c24e53c8fada0ed16a3066fcad9451386d875841870a3876a9ed59875acdd0e59df1136ad6b11f3a6c398a0d59872d54716b30e768c53a52108f9377cc7cdd311f26ee5899872ce947c3b48fa6eef874afe0adbbe0c57cdd3086be70da4ec3ac212117f29e57ce98afbbe6ac74d8744c44cbf8d5a9e8188f94f2fe61ce9315115143b4628888ad1112fe62ba221b3ce5fc3b4998628ed47ddf8144cdb70c51df17f14547e1b3b5875853901d666cb5b0e3e6bfa3e30e3e677d7f4cd61222d282063ac8f8f29d344cdd16d05144c7c98a1ba3b42265fcf9315395141336b5d303e6a793330ee995a1df7ccdb9871df4ccdd06fd7f284ed44c86c5ad132fe30e0db1d6df8c999b77cf984e8c398ae9ada7ca3eb086b451d1323e4e8bf84889d1baa791f31511056a420e996a7ca3e0db98774c30664ddf18774c75a3e7c8ef91f4449d4dd81 (by decide +kernel))
    (branch 210
    (replay 4 5 6 0x28a28ae9a0228a7690d1611d3514e9 (by decide +kernel))
    (branch 162
    (replay 8 8 13 0x2d6e5c3230e7cdbf16b6ac6acc0b061e71e760cd5b963e6306f3888b2222260d876fe1b080bf26acdf8b59833e647f05a1b61dd31872d642e815cb09bb3660c19186cd38f99035fd4f72de704e61b60c2b42fe569da2d63224069bb065cd01604226768c195a4044445acb9a02c084455b4e5876fc2023bc9b877937445a719108887595ac0a6ef98405832b6306605370c8a22222d3a66f3ba6d68c39931bf2d62d63e583604909910c516b3264ea223226049c85accd9812664ea2302869df31112722bed5bbee88888cd97369c9b83a47c9118143e488b4ec98d38b99033022e675b0633699bce33687caf89bad6d5813a88a2b19360c60d6b77c274b598386c5349c8534c31b68085ac5acc31b6938d3a267482d50113a314f90ad18a15b3bc7c93a88be61115ac6fc4056b534d382b462b0249d833ad8774d6d (by decide +kernel))
    (replay 9 9 16 0x1bf5b561111088adae88f9869cc1ba6dbac302860ddf22220222286b22111814f3888adae8866cc199377c7cdd33ce40a51c5cdbf3ce15f34e40d5b14f4ec6fceb74c61d836dc306db89b8808eb13753db774c21e1da9bb0632622287a6666de76b5615d437e35a535d3404814f91932d61f235a80ba6888898b68b6856a2675b0636e4dc758698eb266cd80eb4dd6d7cd6b19b14d1133aced202f2b7e1113bc2746fcb54044054d0a7b0610160d4d3141e747c79d0f6b4ed72c2da26e06da3e18334e8f8d3a6e7593ab695a7c8a789d1032664ec4dceb2d4a68274c90af9f228e6fc5cda730e7596ab6a020938a320630c61ceb3e56d05aca79d6b694d404c513b28e11157d3329a1016fc4046299b53c6fcaf94f4cdad375d35858105b5012b4814dd037e80830674c99abe43e053e5ad2b419b2bed6ba66eac21b75ac999873ce60c1bab598716d22461cc88d68c89b73ad5f1ad3be64475b4e60c4456d4ce054345d4a68b68999831a75b50d814c520506e8878d311f3ac6eb6e61dbf09d90319147c5fc40c9988f94f34c75b2229e60c4ed7f43e1b1bad6bceb0902886da75b5d13b539 (by decide +kernel)))))
    (branch 268
    (branch 306
    (branch 136
    (replay 9 7 15 0x2428a8bf9872525a8d222a5144044a545187455ad2443be2d65fca7c3674dad14536e6fcc3b220c39372fe26e6dc6dce9b0ea7a2a74bba694612b42fe6952915b1df2fe9d847cefa1736eeead6276436ee9d353d15101252332332455ad2ea3496a35a4545348aaea489ba19134c26e34d4517f2d62d69b86456b34c484e99dd1221454ecd361d152841996b57f30e5d4b514d2be5ac455611151ad2d5293742426b54f090a6e24469ad661c3324dcc39d26b4b50dd5d4c91f477cd5834c81ab644d9b1752422ea8191357c5fc8cde7089afe0fac8bbe9d8cd94d19b29ababa60d5a1e3a6c3bbe3be72e170ad91377c35a7791374db75ac35acc8c38ee9f96444ece9b5a8a83247d484484c88db0cd95f2bc63a260c91f50351457c5b50f30e2d61de61d3b2beef8dbb963961b6af93b79d7553cc514f37e61c79c3bdd330e19b79ce5afe11f5ace5b263362be39dcb3156d09da6e37eb98cc8a78ccba6dbad60c99b73cf0da9ebf8f38b5bbe1df3cf0da9ec3b5a40a1dd3ce22adfc3674d87332515910dd6943bc6e8eb0628dd0dd3ad4f26eb598719b16b6dcc3866d8736ea3bbe0c39923e866d4d2766eb7e19b326ef8b98b99d61d69da9e37e37e4ec3246fcdd3ad4f86c5b4e59bf8cde75d49d (by decide +kernel))
    (replay 9 11 17 0x3e474c61d3729e5ac36eb5a066e8c18e9ad61b75ad931211217e587159322cc8f39df3a672c192db8a7bce4dcc3a1760c3e46e8f398ac8b02b682b460cc54841d33363ad2918a6e9010ad20223e53cc51bb0bb0220221747c7794f31474cdd37eccb5a02d44ec75bce569f216b29e61ca12023bcc95b46b42b6efb6e3a62426b5df61c15f27660d8777c404778eb3bedba9e43677c60c57cef9d64ed814663064ed4f79cc51d3121332242ef93736eb5853d616b4dd5d43325085d4d2be66ad0b874e452becc8ef8585df3a6c3874d8779d1f19906dba6c0a6e30e276cc9de091664eb2b474c3ce29edb98786c416df8baa6e61c77ba6c0961324332e98b5b8237e79cdb8c3bbe28a8f82eb198c399986dbf36e3365ac2ea6dd6b51c47d8377c664c3ba64ea423a62d6e09914a4dd1c121b396226d599b2175cc79d831e530719b025d46ac1de3ad4f15f77c664f9afedb8bf89452132223ec0bbf0bad6181242644dba3e3e6bf85ad9119b584c987c8dca4228a372909155855b306efa3311528a664efa331dee9b0e628f28f3b06694ba81c15d5377cc77c915d36dc233605df85d6b1750c1bce6461b3a61a526e3adab2eb19b7e3ca37f0d8568c574d874054d0a6ac221726eef85356161c5fcb0c0a90826eb6877d6160d4f19342e3569b860ddf29e43e306efa6edbad636e1136ac6ad0d9a640cdba9ebf811316a34d7f4856d0c516b7048088f8c5585f961cc8a8a17f0488b54dd6b5b4192a28c51b73a66e8ef9e737e61cb522ab083ba5687d1cb2d6456441377ccc1b828cc6fcf38488a1079d4f37e819131d65aabf0d82d64574c22a2d6456440b56461b3a6c3a9acc8628ef9f958477c3beb594f6dc23e1995cceb53de70efa036b46e4c1ac2c39377042da665bf0cda1b466dfbce3be80d0db6e72d915d40ccb7e5fcc8c1a6e8a28eeac2644ad694e9 (by decide +kernel)))
    (branch 296
    (replay 9 8 16 0x1ba19b74c51dcb0ef60cc948461c774cd9d3327029a52ea8883066e8c398a7c844dbf21b61c37ee0c2e30e36ea78adb7e2da37e60ca39ba2d662afef98c390bad6ef815a315130a3a2634a77be6b5905b0ee9a420508c55b426e226c38eb6dcefb06908b685b9ba40a629f2ba861cdf844d8764c36e6fcef9da3156b0af83155f26ec1b6e29a306e9b0e18361d935b46dcef93717330edf8efb3618ac1aea42e35a66cc1bce3062d66fcd2987534b6be62be51cc1bbebfa42372c89d205fc69ada5ad151f40c97cd6d102ba6d69912b413764cc395a4e85d43e67395e40c1f4d356c1d244d874ec61c77ce9a9ecd902abe22656c14d7cc21edbb5a778af98744dd33bab598a88a8a16d0fa3146e99210f30e649da0c54441ba9b96d7cd751bf16b306db8b5b963265fc1d344d0f29e5fc3b5376dcdfbe61f3306b69199d343618386e7d5343bc9b8cd96b47c775133b5870e9b7e72d757e436e64c3e5811e74ec26ec09b71d21ba13779cdb95a314f960dad04861b61c5cccd93b1f33beb58374569f232537604dbbba35a08f856a6ed681d656a3e3156d3e58109b8508c393b3256d057ccda9e999ba4e8b593b16d57cc544436e61d6b3361b751c8fd8711f30eb993760d1574c29e5fde742e21764d3772e051dd1423745acdf93316b2666fd7f1d3436c384cc7cd0db0eee95a1bf30e5fc5fdb7774645cb3b4e969561 (by decide +kernel))
    (replay 9 8 15 0xc09c10cc945645f9105c7e4dc29acc876a6ee080748ef1a63ac7cad73badb02879e6b7e5915d45fc2be6e8b529acc9f90b50ad1f9535150a1274a2b2216b3970b866de716b1e753c2d462abee58808b58fa375bf17304e8c526edbad657cc3ba705b0220b30e087a8a4dd3b2bedb89b98733641aafbbe36ee5c0a15f74c3bec38ad8af9d61d69da9f0f85cdbf0b997f29e4dc9d18ae5c66f383e8dd7e57544435a56862a9a22a1377cd8121b61c53db7064ccd9839ae1b79c66cc199313b38319bbe0c090f79d0bc66e5c0a1cb85c72de719b61c3ba1f2274628dd60db71876fe0b7e561119a0b436cc857e1f47e35a60c30e5ce457cc7960b86c77cc38f2a9e4de33604ba853db730e21b72cc198779cdf81814063f6dc2024563f61dd3175064cc398353e1b79c19b26ef9b025d4cc86eb5ae9c3e1756e4795bf0a7c2ee58df8df9c160c1d23154f72de71e711361c60c5d5b94ddd38cd610a1077ae64dcb08fa2c2534382b5bba6e83ba72c3e992a68cd8af8e772d6d3145fc664b50cc8e9b0eb0a2a1f31f46288a8b518aa69dd5142b46eb4a7485ac47cdfac22d69bba638216166dd387dad13730e1011f4b50b53745acaf84ed4f1b729ee9c3e14f3a6c3c666283247d16d2843a6c39b706ddcb1a54f31461c4ec4dd6b77cdd2757544659 (by decide +kernel))))
    (replay 9 9 17 0x22b0284eb228885fe1721b19974e4f37ea688cde75d42b2a28b69ad1ba2e656ced4e48ccd3a1f3be2024e84ea6eba8d68dd0e914276ac2062836da7454e95b4275750c56b5111991a586c86c86c7ce3f5b51121b0869e53b4814c516b2b674cdd8fd3910588aba61d70283ae0522a9bc7ebac1b2c8c0886aea1ad44487c86a9a585f91810649114dd7514d7e5d3069c445b737f0d8db88f9112430db0eb0862862a4230e7488793703b4e986d8758488a8aee86296d1ad22a0adb4e60d45314c911521aac85b5d128a434f908797f56430661cbfab2768c90d69b751460cc39b73f2ba8db9870c395ab9856a6e8a8cd88fabe4ec53dcb1f35ac226568a394f37422a8981b70f90f9d656a3eb6ba61ad37456a6ec09f2b088a959191514774564e9b2621a44c75b6e3f2ba91534ab08c19b71dd61cd2834eee9d32765d45d5ab0dd18a3adb73e545484e90ee9152b4454dd010f86d4f3e56d3144541de568dd16d3150f3b41ba29e629f21ba2da62862ab276a8a34a8685fc4560d3745d4b69912b42fe3221229dc1a6e85d477ae661cb69914345d4b69912b4ed20d1e736e5fcaf9a75b4c57453901d33e6d3ac26e8a2961061ce90d31b69badad39ad061644ad1dd0a3ada644bab4e3ea2a0c3a425d4484bab5ab085ac1f4db0f91de9db5a21e2d65fd0fb5aeea8a1224cca28c8a728698a09d8568c918ad3ada276436d3b5ac39910ad0b6b4e4ecc522a6459319336e1a77cc75a8e4cc836331370c916b26662b4e8a84cd0d72d7534a1a716d3e435a7ca6e644ad1151e730e5fc34da719164cb5879d931157cc77cd366c75a8e29e69d3337413b336a7bba72caf89d8c39df1df0d369df31df14f7cc89b6eb58898e772d4711f2be53d33315812751181651 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block1067 : Impossible (0x1000000000000000000000000000000000100000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e5f33c5e7787ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 200
    (branch 238
    (branch 136
    (replay 6 7 11 0x5b90295a30829e73890c0a5684dca7c0a1f41f6457e5153a440c226c3881a9e81461030c0a39e69cbf87d8e753c3ebf28a98a0154f9486053f24e41d41a67cc0a21e53c9b8e70f918b22bf28a9421ba3e49d (by decide +kernel))
    (replay 9 9 17 0x534057ccdbce50a3e3154d3b499426720ac240674d0dc7a6eb023ca0ed86561454227288b59f686c1133ca509329ba14239e29f19b02454c54a6193f24322844a3029029f98f4dd58443332a0515b29e77e3d4b240c744ed0f2cb28f50292c8c0a058f4dd4a4ad4841f32842d60d0dd0c393a62bf290823e23f0dcca23e86e4128430666494cca6e87688cd271d7069334344349d0a3c365cce998ac08868a118a8a84ca508508dd187315f91871bb02a4228e18709d3ec1b651a3eb6834c751332064e9da5083b4a10ea2750d10f1473069393314714713ac393374cdd17317313b09d3add3814c5604224266f98b68b6ccacc84dc753b5028a3bf250860c2dc7961cc545561018ab0c8a18758424e40e194a449c899031d64ecc198b3284a53721a4cc60c9d8f44ec9990f09d3ac79d4f10f1d69bc0ac082c24de0b20b61e45094b0237e43674e0d21b3a70cb0f32882e651df3a61276fcef987585f98f418a74d8714f1f64dc61c99ba63ad818152109b83ab3261e410753320eac3cca17326e39e5fc5fca792782c3ad059ab44c9b973586457e4356c3853caf3ec628c3815152b4f910d1da06150d9f6a786ea3e316413e466c3368fa1a2e628e8995b24f53c3beb690d21b66d1f3e4a11870f918a23e76c0a1d3374814ed9643b42850d0adb320adc0686dbf3a6c39229f330a74e053e64183539039e898e7a9e39e4cc4366393366d1f3e479c4a45ad0da3edf90fa1b8160d4e464c23d0e7c8a1cf9161b61d613e5f90994ad4a4d38c3ac273c9cc0a90828e14282dbf6644cd7f01ce2d65cd474cca1665cf1732fe64c37f058eb6ac2b450b9e9b8b98eb09116129a568b093780c6661b82ce985ae4504173aa652859986dcf61e1904888a155f9454e9 (by decide +kernel)))
    (replay 9 8 22 0x60514888bf239e073d453a49cab23e6053f31e84545a8b9a8a8881da5fce7a8a454e90c09da0a396acc83065a8792b42d43c98a37e79cc187918a4eb027cac21bf30e3a61ba3ad7339e94872ced3a5450ad97f26e94aea4554d7961903ce6acba9db14bca0759f32beb6a424544a44ec999f206da023b629093ae70d83ac7cbbeaf8628ed1f29dadaba82522d699a4226649c73a022d64dced0f39d33564ec9043b65143d7505adf31a73b651484f90f94556d145076ada90c5256820247cdd1012b462ada4342da9d9da9c83142d669d2137409d4856d3e469c9da2a50a2302ba21f24a44e4c389ca3f7cc4e4c3bca089a9a3ca2b657c94c069cba2f3b3223f3ce90a1b3024449d06e8ed21a4a47c847d0d1ba34e1f64cc51abe61c69c4348fbbeb5879c7390d834c75b5624e47d9377d5f40477d289f21861ab326809ce3e4892d469cef8efa3e1df30eb58c39f332623e75b4e34e61cefa76224b53b44ecd3901a1b0f977d5f3141f30d39f69d9db2895ab6ba29c83b47c92921a9c9213a41f24e939446050758c51db2ca290948629d6868ed1f3208d589390f11f3ac99b2618a4dcc28878cda3e4dd933b42d664c99a521ab0513155f3ad0d0d399321b288c9844cadc06b6c827c87ca23028e893921a29a26ee59a736e36edfa023a46fd290cc8e9b6f209f2f29288db9a786c49cc394f26e51c314a39d66187687598a904f922211124e4ec618eb07d99351c9b9870af0ad3ac62cb21da3162918726e18a75c82b5ba21f634c9d8889d6222df888afe1033b488a6ecd82e6dfa8e222ad97f29e2529ba4172e3f7cc1f237e94c822262be69d3310ca290eb9055f64c28e8f95f0ed4dc3151166c3e46291126661dd30226af9f218a888ed94424e21a314eb57e4180e4f79d750999d22b660d117e60d (by decide +kernel)))
    (branch 290
    (branch 252
    (replay 9 9 18 0xe998344458472d815340a2bca16a8f9ba3141baf2a52057cb5a2628e49d5b66494834e8ab324a54f1992528f95a2d62d6a798a1d315b14747d031d309390369d5b61c4a46dc81a8ab9b7e6ea42a6869d1518a1a73ce61cb553469cb581428a8c55b4614ed73c1f332660ced18334e6293ec3a8a7487cd3713315b7cd872e660c10360ddf093b7e40e1b0f99df19353c64d3748481b367c929077c6fce794f1bf69e1b61d2118718719b53cc51b720676a8a26e6fca7a2a74ac21f339e16b275934846fc77cd39377cc34e7493773d150a798aa28ef94f26e47c86cef8a39370b547ca7be66e8ef8b5a3e396a798ac08db9df069e05485f314d16d69c66c49dbf306b0c361472742d51f18ac0b0e88bba11f18a0b5c32cc93a3324a5874844851510290d98340a4a5874842d669ca6b328a9d220516b535991df19309d69e1b382c388f8275dd0b513acd9ba28e40a2759b315810ef9bf29acc96b14f1ba13a62b028aa225d60d (by decide +kernel))
    (branch 238
    (branch 136
    (replay 8 9 14 0xb996b0c396a4dd5b16b2c21f24e61f049d5b13a4ddf366c604c9a1f272d6c0a13b2c853c5a873cb0b0f02a4219982c56c9b94f2ff0b88f8ef8c51baa7850afe4ddf30b09377cdcf04f94f48429e90ac2c3a2a14229e73cc55143e6e78ef9e73e63be3adcf47c336f3a1716b81466dcf12916b275ad19b2e65ac60c82ce7b36a7961066cb5a3e4e9154dc94be66e877c77d131f31baa78c216112153cdd6b4c560619047d8130e5a877c4cd1f29ec082b653d217cd8731474c47c77cd69f33743be9984cd9b53c8f98ac093a13a16b0af53c5ac51cfb23e53d817ccc551629 (by decide +kernel))
    (branch 176
    (replay 8 8 16 0x1f239e79d0ba4214248439e53c7ce29484dd06ea6e7c851ced1cf4843b51f3a54512123e1e553477cf3856b9e75a260f394726e21b7cd4f865212526e828aa395f44c758f38c543c3e679cdd2fe99873cc502ddab28a898e5a663adf353c266f989990f15f3ae0b1f341701a3e37e73c7d905857be680d1f082e0336d0f0f989d47ceb4dcf960421e4cca3bbe2263e687b9e53c94a72073cdd2b65fc6051f7cd01ad68183e6e797f1058eb3e6df9cf4dc1d2f9a9f0ca2a30626624245443d7356422643de760e1b0998b5a264555906061944c1e730c76a2653e1b60cb9c1614744c8a5210909f62d687d134e487d1514709ba427db02090a8f0ca0624e3e42d660e1f45720849cadb7e21e2b689933206cd8dfab31487d92716b1df39ecda2639e81866cb5a268788190f22abf94f8661b7cc2be43c9b9f22e6ac89398109ad32a423a56b73e1980d87 (by decide +kernel))
    (replay 9 9 16 0x306274794f9a5211f18a86cb56641d33ca26682dc137453c9b8f2a2661ca1181314f9252a2862a2a077d1323ef39cf42e173514dd0e7a9e79cc398a28e46685ce78e798aa79870dd129315737cc16d53ca116b1cf53cc515b4361f656c8fb361d339ec3be66eb330c811324e40ced2843e6a798a14714756c8f851c9395ea7be66e815e7d9273e5875162948460ccc88f9f34dc4e91519907d9d31f356c8f86e9cf53d992d66482b674d87664f9484794f9999242455292b447c8a860cad90fa3e11f266adb3702866e05904f90ed19b43e12126656df30f993369c18af9b0ee0c5226674cc19131830c544ca7b37209f2a29294e423e30e3ce8f9332065ab3245451c3ad1f26e5ad1484ddf31878a59b5143065cc49d5b26702861cb50819872d4628e79874556b10b9cf3ce5a9875361925218a30e22ab594232673c4dc51d0339eb59872d42726dd6b11f0f99b739e69d6d4542d4508e7b0a768c5946051473ce28e53cb59933743e5871cf2d664c51ca10b99f244d873b415ea7847c9f61cc58a545484e9 (by decide +kernel))))
    (replay 7 9 11 0xc39151e73beba961089bbe74d5f13712130218130d3777cf3b061274844e8c1a2a88887c88bbe26e4457509b9f24a44a460ccdbbe88899ac2c09396b44849c8cda221214449cb5a219251564ad94d6645364119929a1df2b702a229bbe7068606191cf0b9b9f0287cc3e5cf5843144049d5344e4dd60429e2b65cdcf5844e4dd6644e4ccb0ed6872d9914d604535c108aa9a2529c8a69375d641835e5 (by decide +kernel))))
    (replay 0 2 0 0x0 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block832 : Impossible (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 212), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248)) :=
  (branch 250
    (branch 286
    (branch 229
    (replay 9 7 15 0x4ea9e1754a4ef0af8ef5b430a5093a45285c85d4f40a1838149d1612429495a7c82e65fdf92ea649028585f92d56d4042c2f38b0975284fc86fc5d49cb5636e6ad7f13b2666ad5f0f3aea93ab61830b5142afbcea7a0234a514cc8dfa021bf85c206bfbceb08ba8ef8d2c2ea6866514bbab0942899da17333258488902ada90902a723f23071499151422957de715b1e78fda7080a0569c20243e3f6dd6b102b4e47edb880889abe20228cbf98343c88bcea7aea628ba9832e6322202b092910119934a5d5334441b73b462aea89abe51c2298fdb742e42eef866444494b4b0bb22b589385aabe16ab98c8a8a36e2e64a299bcebab4e2c22ea4a5910d294564436e79cc55d51153c6ac515b7139173272ba88997319928a81a9ef3a055fce9139161664c18af8afb7e79c66c75933815149f95d442efc85d56b8a5914341ab85cc8a8a1f928479c3254d40575161161284814b595a908ba8c893a2ea80a2233228ac88a2a221923f29487e52928e88aea8688a54520b23379cdb8d59b740c4a4eb5d430628a3ad6b2b5a53a537 (by decide +kernel))
    (replay 9 7 15 0x3564dd0d77485cd5bcadf90f9e774c40489888b22434694cc9ab7461b13712982c2ea85d2956c8a4252d3a9e37f0fcc6245356a7881456ca78ef09d4dd6b4463f0af8c9a6660444456d6112113a9bad6205484275812ea645a716121a1f29bb071fc523062b6222303149de40a6644346049d8a5375ae1f74c74c869830275d3306c099169c814cc89390f1e753cdfaea34e2eb14b222b640a6643157553c4a4df902a66bf8628c895ad591157cd2ba234a09d604585a58a5dd86c15b5841d643d6160c2b699b4ee98bf89d8c38eb51c206c3ab64cda7088ab61d328e56c88c0ab684edbf14540a5d547434898ad864c88c0ab6902afe99abee88795291a73064a4ad1111295d50d10d274744ed4de036dc86c86cd2c2e30f02819374d212eb06bf240686c9c8e99836dc4859308149bab651cc1b6e79d7519b2fe4ccc1b4b148868a2c520ed15a31521944322664d2a9a1de16b2da5686e94d2da5aa261de768694ad1da2da2daaf96a8088a5914345b4c54e440429a809ba3b4868c55d5d16ac5fc6ad6b17f4cc2fe64cb5bf22d64e6296440c55b451c99a1b02914bce21f66cb59ab7e575445df (by decide +kernel)))
    (block1034))
    (branch 210
    (branch 116
    (replay 9 9 15 0x2020e77cd5b5fcb589c89091160d9b37473cdf8565c160ca696a1462be4ecc198e1cf44cb507399b53c9b889889c16af96b39f2c9da04f937099be6bfb825a864885d5f48216adfb227681833a6938889d64ce45704c89ba948a689cabe1272d481ad63ac945332226450d83474c48294c1a3225849b842f0c8f964451490a6e584ed72e3d016aafa26a6836e79c5aa3e16af986fcaf13e769cf865451b720b36e36e6e90d4cc8989491549c37e8a8819da9b886851a510df9cf36e4fc328a4ed2511270db3ae1f1b737e37f0fbf2245484768db9bf4561945256a3e16a0fa7690d11329e37eb99ba1da434904a7a29374c906acaf146898a7a6621f226af8909031d6cd844c75c3e3e70cad68f8dc8e78cd9bf1b7058e79bf29f32c328a95ac384528f8ad1da9c86fd1f5141922b5b74cc39ecd8fcb7e16a2b61945419b4368f88fa671487684cc8ac366e8ad865f35fd61114a1a2c2454dd0bf987584584612b5110768f98340fa5a841a9c9211d6949153740f28f9130c32269383ca0624216a9390373ced21a4f83069b876abe0ed49c49d335fcf9137444ad645dd (by decide +kernel))
    (branch 134
    (replay 7 7 13 0x4e44e4bf9f2c084dcf98a43246dcdf8b997f30e142768c944e41452b09110b5a7244426656872d6115f4e4a13e59177422a3ca115796594a44b28aa02a68904f90c195f404b50b59832be809ba1ba3e4a14e4888b59151d118322630c57cc19d65aa022e630e77e334521e73bf20afe7c8948b9a022be3be7cc77d333cecd90291340686dd15fc6ac6fc905cb454c1a9e6483e46493a88aea14d4a42723bab59ba888f96460d (by decide +kernel))
    (replay 9 10 18 0x10c8e798723d77c2770c9835fc60d3736c74cef1f90fa22af29920ad873a9e4ddcb33641673d5f794c193929a2fe61caf9471921f561077d9126e66c3be1f70db0ae8b323e453d15077c43e1739ec8bba4663963e6a3c36e88eea0d192455e55343e40e7afe61e4577515584a13b41212720a6d1a14d31e51089cb29ba424e5d13b45344a244ca7ba2909923324e4904cc870499ab6f99215fc48a37f20b32ba87e4e0c8a1995d6415acf92221d13b4888f29f2c8c1a40a40ac89e50f960e3d08aac2644191864119ad68f54f14d2bd5b23e44dd126e19215f31c649b93ec40cb990595e9b92286dcc39379161947d613b52111f11f3ad111d11d126e9089ba221b747a99987132c323360db73dbf22b4361d70fa0b61e4145414724e2263ad8756c9951f17320b39ec38eb1da9bc3290ac22e660c39e3b5031d339e998e9b0e3ad5f15b3a65cc154b991311e9373b461c75a8e4498357c306ef8578b51731da6398386c454e75fcfb644f9774ad1113ca3cafc81e53be61d0f1e549c998f28c3ba675a522524843e6bfc3607d9037cd5b095d135fd6b2b2e0b32a6815f286050ac983796417041734055f22ae8842e73de59045647591322a2d645659745294e47442be5add14a42e644c75abe5ad914460d047d83252c08cc92964496466429e47d6b11f29e86d837ce1915b29e4328f815f0dab653c82c51a452452d51f3a6cc9292e6fca4210ca3ec18ccb22031c7590595f0dab637e60c7cd9b53ce988989161953d6b122c3674c8656b47d99484ad03a680d6b9660d0db9cf37e39e87d872fe8991f0814f91133a6454b5a52c894320a294e429e74e190f9644ac89050cad63be1da40ca166d1558477c4554f23e4dc948a793721b09bbe70ca1747d6b11558422653c40c73ad65091f64511774dd (by decide +kernel))))
    (branch 220
    (branch 258
    (branch 134
    (replay 8 7 18 0x4e45d5151112c279cfc901b222022247ca1e2c24449b9913ac79cc9a66173306b08488c513a88888bba222c8a8a29e1f6af94735a774c297f3229c85fd4f2d61d672cb5c660f92230d83ed5f29ee99cb1cb5ac99b5a1f2222644eb60c445dd606291199cf18a46650851c3c9da2fe266a78dfa4e51c6284ccc51f6638d2808e893711313a07b80d3716a8091220229e26e466939ab57ca395a466644c53ac649068a298729f0fa333227c839ea394f2fee893714f2fe28e9b9928aaea1913e428a26660c9d3227c8569913addd22ab083e8890af94f5d4d688a94f35a614ef0b0bba8988aafe2d651ce797f2be775912b4774c50c529e20253c57d913e4a14e44e4b0919aea3ba648899452ea0ef57d3315f1753e51f644bf8644eea8a29e3ac51dcf455373a641 (by decide +kernel))
    (branch 118
    (replay 9 8 17 0x24119339e53c8f8c508f9cf4049095aa288088f85cca784554f3bc79d139052cc36e790d915705a72333e6c88484ad12122a509c14dc4064063ce93b0a3ce2d6466a3a1e23e11f29edb9f64dceb64c64520a5911f29e28e4ec6452ca4eada42482485377ce3f25986c56c899372fe28e66d1f1012263bc2b51f1e753cbfc36d68c89211428aba2ba8db8449f223e62851475b061c139e14f79cc1c3687847e86cfb60d4564c12131456828cc515a87887b227c90d90da3e29e47d010db9e760d0da2675b02d681a6ad937285155843e6c88705a72c2998c38c2b9e29e3ce89887de722973d5b23e4dd931b713773d61034e1b30ae7b22113585dd514644b0a2a19151445561484e91cb1de2c245472d213a42b694824227651df339e7dab647ca78a791f3ac8aba20d3051a3e3ed9308f8fb64cef584c888aafe25274439c87cfb39e34c75ac211534c79c6dcc3be67d8e739ec8ab6d684557f2b6ee95a25223e1272764847592c9f6f99cf56ca797f74447ddd31539 (by decide +kernel))
    (replay 9 9 18 0x15b28e4dcfb23e17f7461b09992756c8f94f74c8a8ad9b71de41687cc88ef6056122216b2b69c8c9ac2444584615113247d0bfa2a1933021b756c322f39b73bd833e5611451911453bd8319128a1dea7a2a29e4843ec69a8a4cc8aab61453bc3255b1f5113141a764c315912eab0839eb985ab26c884a4b55d5011911874053918715b2fe3158548420218734ead98a0b573d91514b0a22748b09110b09de4dcf91292c2878889613ac0e78db7cd5b1d6b08488adac27c843e37f0d99b34cf9ab64364ddf940453cb58a79613e50f5d4444748c18c1b0e7c860d611d161ceb0e91a743e7c922a5973c745f316b1d23e5b71d161c3a2ba9d6ada422023e4e884047cabe948df8ef2d65fc44d8358425239e39d91039c79cfb64ce798eb0894a42748485290c8ac225264641404889a6322322e79d13ad5b4e41cf7cd5b11f66c29ecdac22b69c84e4e7ab613774d0da9e061cdb186afc3e72c56cb726e69cfb64c86c61ce7ab63e64324ddcf74c7cc9c92730edf9f95ac11f5d443eadb0e809291754843263adb719b0dbab63ad7326ee7ac20c39b639c7ccfb1a63ada73261862b6186c99f62e64ec86c77ab6698eb73d913a418ab586dc1f6f9b061cec995e2723e6c98c8a1973cfc9a6ad83089d3ad1151443634e904dfa1f795871111cf137904445f95ad45259139904fc84e49bc82e78905b721f7ccfc9cf6455b0c94b23a69b8ad94f745754543ac2529c8e8a4225288b0a58457cb0860c8ac36a7b221112c28a8948b0b26454e95fc3ac3e5211614553707c9153221bf18e27d27c664667c9114a43e5614e4584584f91613a4584eb4855b774ad (by decide +kernel))))
    (branch 238
    (replay 9 8 19 0x3a461cc5915611111d24dc868914db922b9e7487cc1a643e7dc36e7ab662ac28a822a44819386d912da44c44df3534a12d44a416d30e7d94f4a5151151f347c47d3b3063ecaf87d86b461c75be6b6a3e14f82cf99f9455611d316136caf9872191e73e7209f63e68fa527c95a08a93328461c1f94556d285610c1a4e61c584c19870db18330e9d861cdb45481ada08a9b6c39035fd1f1f31d361c30e8aac213b29ef9b06306c9873d151cf3ce819935fcfb14f28e60c7d830e69d6d11573cf39f95851f3acad3e422a23e7c95a8893a12110d8a388195aefb225b4fb07050d9e54a4ad05adf3436949e5285135342da7da723063067962912222947c7ccfb224484f294215a3e661de51ab12147c39ea39f6fc8999f928515584ed0226a7890ae6437068d6bf24b2f9a9a9484cc60cc31831866d8c89d67c87c8d687cbe6b68ef9ad5fcfb58435a2fe44c99bbe23e4cca39877ccc29f63e5110898222a39f6b58a68999473ed7f0fc8a6be6738a69d6a7a521df23ef99e51df07947d21585150fb077206a7853df339eb998708aafe2e674d6d16d0af94730628e60cc33ec75b22b09f230e226f9864a2a2267ca224e98a0e722a4465917326e4b30b9872725864116b1611395fde58a50d6040ed32714a413243e461c64cc1c527e4ed22444430eb69f222622656490c520f28909f664c81c527e645584ed28443eb0a1a2414b2949592332293f2b595b4841f250876a429c861c2423e5877cc485f956d6111f0fb53c2da1ce28e7dab6f9c5248afca22628888c38ed09f1835b4c5584584898c38c3b82b6861d611c15b51f21a0e7b2623e44d87584909da1874ca39e61df356c61c61d610fb4456d316293a545 (by decide +kernel))
    (replay 9 9 18 0x1912748a844464489a9a9488888089b95a315ad4549452c9154342524b290a9a4449d60443461cb59373b4484889d63365fc28488b0e4dd151111da4349b8808c521a3e4758fb1dadbc5216b1f23b486d1b2089996b26e088a8e1da9b95b0e79da22273c73d5b3156b9d6594821f24e4454454c544651075a024349b91148319920c3610d49c9b9b7088ada36e53cc398a0fb51c3ed5b19353c74d8726e8acb232229e24e4a55ba34325379063f7cc20231476c7e20261c9984451f21a314eb1131373aced80c18a9cc82f3830f19991994434c8886a2328827476a6f22874d6d1d331486874c8acf9a1b79c869f2c88c1a3309ba334a48091574e8d0efc5618726eefc664cb0dc8b20bf2bac1a06fd614044e8c19e7080be6df8ad99b1d260cdf860de737f0fb0ea2b5a12ca524348aa720f9c828aa9a45241632256c5ac8aba24ddf39640c324529049d5b26e9494231456c949f23a46acf39831e72d694a1a1e757c7cd6b0d392774cf99e7306a7853d031e70f3b7e949d63a218379cf9b7e93ab61862d679cf993a9ba0218726ef9a2b20aeb0684b2315210dbad680856db73ce94890875922455375d419161ce90bfa0b0629f24ddf3605616b461c30e62880a0b30e4eb021d20c0a6e87a0216b49c75a594a412956e594857515b0b9937965ab0dfae64dcbabe63a6c3a2aa6c321910d38b9c3ec8b0e7483e6c0b7e0e92025cd45074a8a1bf2b6a2a0320b0e4554d7e5e5 (by decide +kernel))))
    (block1067))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1.H2 := by
  intro w first last support red154 blue230 color1 color2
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
  have hv2 : Valid w 0 (0x1000000000000000000000000000000000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 212), 0x799e0f33c1e6783ccf0799e0f33c5e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 248)) := ⟨set_color hv1.1 color2, hv1.2⟩
  exact block832 w avoid hv2

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H2_R1.H2 := OMA.Green14Packed52286.checked
