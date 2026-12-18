import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1

-- Credit: @n1stal (PR #175617)
-- Adapted to check this branch separately.
/-!
# Physical reflection class 1 on the 349-site board 52286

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
private theorem block80 : Impossible (0x1000000000000000000000000000004000000000840000000400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6787ccf0799e4f33c9e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 211
    (branch 229
    (replay 9 7 17 0x37e36d731f10a166416a305590b5664ed07c9391069f96ac835e71f974d0106b1011a4c536d7353c888948e8a0d3f28a8899293bc1de3e51312979cc50e0c16231115946030b09c16ae3381425319bce8688aba69d90183250153c2037d60b1737e5bf114ac241ac888aa2970453cc5774332a7a2914f7e5d310115f44c3bd3b0809b610136cc118a4440d2478e88db0db404892226a8778c53254f080b7e1da0ad1acc916edba8a0c953df905b94215e2d5010e9a02454c92310809151f5f92312457e489355597c5031732294821d11d10db404628e894527611323121d01564d5706338141923557322afcb5620d462cc8cca023327e4c52521392026d8404db5641f95cd013245ccfc9189f92b4f90b9ab27e4d50d5314815208c8c527e5291294ee3379c7744a47451510122b15c0a323068b98b9a0d455f974c2d4509390694042023498a199404c91390fcae6809aa3a2276e98a79d3325150a10b53a680864a2a14229a8089c882cfcae629ae9a0244882dd3454d5565f102191553cd4a22452904455d310fa336ac835d37e4142768c51921993b4404d52244ec3b464a9e8a9e51d31136660d10122214664bf205b9da5086fced1d32dc915f92240fa808518e996e7e48922a6491883e8897e4d5565f140cfb (by decide +kernel))
    (branch 257
    (replay 9 9 15 0x7e505a7635623e6acb99b63f23bd3b6b4462cc9188cc9df028d6877a76fc8fc9113e314a662765cc66c9dba6069a2a272584ef4ec121202a79b61de40a7e5154ed136ac40a7e54f60c6451884622e728b322c23bd3b744889a981443e8f5ab22232258488a76fc849c644b09291edab276444c1c5299bbe45290495ccd89f50d11f11f1ec438b73bd3b245482434cc9b71887c4808c58c4ee9148db4a63d06644cc80a7328c6245722a3d13925244641053d014e4c89118a48c44cc8994f26b47e413e60d79c35b14a3148235af88df8665614cc3748c52095a27662a9e0a1564b0a3eee824e11e8994f36c1ad7c5592ddab276fca061136ac5cc2e66d836d732de2b47c3e4564c10b740421a3b479d20a29314db5cd4f2311d329f1491483b462c52a7c827c5033060d58c5484b0b0a304304699f274c8c487df1102ca296520ba28a44a29062b4520f706bce45290418f06bce7ca3e0c7324564b0c0a2c2f3a1a3a6818d58b0b06372324acbe243e699033bc3e4868946053e274c74e414554f4edb7 (by decide +kernel))
    (replay 9 7 15 0x98c2772b86660b07d44447ca76e8c828a5c1049d737941f23554d834a28455f11151f306a76dbc3ee989498312977408ac7ad5c3efc9f504a5917741b6e99dd8a474df90614fb18a40488b5666c644889011f9455d311160e418342267d424eb9911093ae6444fb66c6ad3b8cc2e666e1f2221d145441a8ac669dba646209db32e9c3e11574436d730fc99b87caf080b321dac894f04059936caf3530683bcf29f987c3a6e892935306a771987da2299894906a291c18c47dab23ea83462a311b73ed21222c1c0aef8ee8b98b9cc63064ec38314cc6e9c3e12bc629051e9f55cc82d1e9f560c82c352ef9f987cfa87e5298f53b8cc4ec4a44a53b74c1f977d9b03b52928d3b1dd3e24a477e3124523195e050949f977d271290f9252445dd1aa4ae9146ac0adb9f6135c8a48a8c657814db5cc1469d82526a4dc921222dbc0a7db061838a45cdf93ea4af0284ecd53a695df14ce2b128cae4ae13b6dc6dc6a9f71591160c8a43e488c567e47e4f8911306a78629f14edd3835e7 (by decide +kernel))))
    (branch 229
    (branch 125
    (replay 9 7 17 0x2c294a411c11155846150105bae690c0a2c21da3550125256433245501324908c8921535f91151011592c248515333028809152b222a4ed4d7e5d31c10f964490857cacbe6242744dcc0a242fcac23e60db744ac97322229adcc0a08957ca69bf7e5011f33f24ed290e89b922b74e051e5105c6287d5941af9a2a159272a2961049dbf3a63f281912808f99d319b58435424561565157c5870d58d5a41276948b0bbb0581738cc8c65174488c0a1924a4614ed1291f2629918a40ed18a909111bf405991032224827c920914a418cd296460d3066a5f30a691543ee982069cba23a2315210e89016644ed6132418aa7a22f98e8880992314b08405993225845ccb0b722be23c2265845522503354888454c914d115324404454c9222488b9a190cca026460d0808aa32503224d518aa7c6660c664416c29923a619974c6ad0f86295ef9a418fc6ac30caf8cc18e80a0660c89515f16dc322276b08744913e4ad06495af8922919a45644905149f914f0c71932dd3b325610c9ac2332326b0b0a9091230a3e214d8c51eb3230ab0a4214f6448c51eb322766dd613e416ec29f1564a10a78f958415eb0906a3d53d2160c307188518ac9831f1306a698ea78af8161864fcc666a4ccabe33229b19b72c98dc853d4586506b065782b25ba1a2b2cc89394f21a6481ec61912193224c90a13e4b51d112728a53c7512729e6a4c91f93726a46920d3e4ad09ca9e7e4ac8ac9b91937e46935573404355111011921a44e428d2122457c5b88096135216ea290e7c9111612424327c91160cc517305cc7b664535b92311e586429b20c1a4622e68ce1945266d45644b091eb52579110b0c8aac82c23d8a38cd3b4a5e7 (by decide +kernel))
    (replay 9 9 17 0x1ab09db5660db70b73724ec4edb779c37e4ece08dbb0630e60d03036ec190e2b23aac22e62c23242243c87b355ab206a780b78fdab6dc1824a4b779d3b284ed13b22a3e9de060d2136d5f1910ccc7e704664d59f112979d914844ed612dc66461c64ac2438939871830d65b89046324179cb08751b716e358e89a93f258515306618644b090e21f0d6c896e769f21a957cb08c19031914a5451611d34a53b3bc4ec8183543590e2dd1316160c462744fca0d35477a2aa795a36e40c5a9270819b6c38cc8899993521aa6655928a74d7306b3a614d2b229a29a56a8ae9b6e3ca7e58740cc3063b6e3563ce332e9ae660c6fc2b5d330e819b6a7a021b644c9d81453e43cec8a526a51306b40d5f0e99e73e4584949de9d9862e60c71ac8aa760c1222f3b06a798a0d6bf305918918a3d8a6032334065ce0d20d1612b266631814276fcba627580d06894915814373029f987c5cc834fca063f27053b6fc81481506a2a40a83514919a295652974d8712cbea8c48c496518c1af98fa82bef9c7e2517cdbf1bf8cce99838364104e5d10c3314404c91f32086d9591d32b261a522b2c1c52128a76e89b9815b7093ae63328cc3063527d633816513f230e2de295641134047c9291f541acc8939297e4314809296a5731991275ccc18faa31118a41746053f23ead4c66dc8dc902ca22e6fc8c1c52ac986080b726a4405992e66d866430f199dadc86a4cca02b98c530c36d8353c2271986a6334a53b79d0d (by decide +kernel)))
    (branch 205
    (replay 9 8 16 0x226199101566054342dc8c5e53ec2411918a60d352f98f2886901223069a98153321f10f915834774775298a5f374c82c82e193e21f36648c4f8ab26a60d73c226266dc901a061da37e90a7613b4666a60508aa4306919bf27d87d506c8235302906bf2868fc8fca2980dd377c20247e2941a1154ec0769a630c8983514a3e40c45514ba6ac8fcac22c20b5404614ed22a43e1de489ba585597c487cfa86290d22306b52f9b0e2291d115908947a9db322426a4c1857d1330656460d3b6660d1595ce0b95c3329d9731591d13f29d9738ad0fa2998c1d13e25660d6b50fba62e64ce836291d387c45222720ae626390498e294cc276e9844d331011de948fca1a3f27dae693c56ef83f322a3d4a29049452b922a51565f18ac8ac23e276768508dd58494ab26a657161161252ac9a998e2915f14d2b28f93b2e674c24ecc9a93f23a7148638b73529dcc70f880810118a29a449f715ca20a12424463195d0fb321aa2264fb2b935918cae87d1f3e514b22112434808664a10a10893551f113405f1564945a9835f31730ac9615cced1130809ba332644f92c2444c33141de3b488c521da3163d4a43b4628b08584c33143b462a5277a764821b982e3147a1998c5208d4c7a27d8c544ab306a1a0890f70c882d993e706856413b2de0b665f38c48c4f9c8227630cac8ed111514b09298a51f80de7 (by decide +kernel))
    (branch 193
    (replay 8 7 14 0x4327e506b5a416dc80b7564fab828a418eb0b729d84ecc715e13b3532096e8183d8d48d4a8a3727d506a29564b71611ad2dd3b43418a9d901159704d4a0d2053ea405b93e2253148e09b91b96a48c4dc8e0a312314a302bea8a559434c31d34567c433248488c56834d4be67db6e0ee2e6638dd0648f953cef2314527d5069b93528685643830fa9ed58809d321b0697336c6a4404704c318aa7a221f214f70406b3bcb70dd31d613b43bce9a520c3584a798a4626b42ddb90d4cc6faa0d4353b121252564888cc9a935a6e4e9c3e1df36f19c3216e43274d9937225248488a193526e5b78ac87c66432462a423726a5b78ae0d3ede7 (by decide +kernel))
    (branch 157
    (replay 9 10 16 0x30e82c35b01b9e45221a7d4814948868fb3148a8868fb6e61f6ac159352868fb3f2c387d8e09f94360b6fddf11fc1a2e677e2b105b7f0f84543bd296fc9048aa1f1156fd0d1b9102ca24a30f83b47cc1a87e59744444b0c5290482d20a2943ef8a3f01b6e11f0c522a4a50d115115834fb1ded588f88a5dd94481462a29704f8b5a3e280c7c4acc1a40a0ed66447d9135306c5607c95a324ed2531483ed993527c61f076c5222a6e8949de45682c3b48a8ad834fb21c19286906a1f3ed270ed0285155650fb823a246630ae8ab232294831cdd1a92b4f947c3f2835930d4ab30f9f6142244608e89593527e54d1a93250d61dbf7cc3be87db90fb121454f8b5a2220dd444fb19941a43e836411618a4f91df20b43ecc887d993ca7447460d905151911618f45864145294b6ee983246a9111f27d8648d51f27786a42dd59374484d50dd4442c26a9b73e51f0d50573bc266438cc9467c8664f930cc50d52c2664f88b9890528b32c9b727687ccfb12144c8683726ab827c4b09114cc3a2768f90dcc826a86aac24441aaac939222f88f9a634064ce80d31c16cc83b5212c23e48883087c9126a9590f2c0a8a4aca1a7cc2d5998cd1f6fc7cc64d991df1df8cdb9241372665d387c904352768c28dc9f9482608c53bd614a5e7 (by decide +kernel))
    (replay 9 9 19 0x404b98db88a840cc347cd4c1a1d3835ad02b48990fa1a9394f74c8cc252404af665e76e46dcf99dd191333069111136e419147c808cca1b06a06df815e53cad1731596b4dd40c2526a861cd5192819de0a29a980d199018948ac9da37235494999405e75cc4cc8ac8ab0e7795e088bce6b4dd0d54341e7436031b974c74d732062e618780d031e740a7d42b60d74dad404406dc8202cc90d6e573161332818b99036b4ed0751990d6222405731a466481b5a62a9e0484d52c24a4584489f256a3e0dcc8afca033ea32306a1a939b61da4543be6646b077cf3c5682cc75cc40647a0616136c585b92524a23727d506c82161376296b5d34042c24a4cc8d6a8a568a68cc98721c61c466c999979c439126a8948dc9ad332809613b440c40dd1103202cc9a91e7564dd0a10a11126a8b50f2ac243e3cf058f2c6674dc13525686b599374f947c2e6768faa0d20d06da7302ba26a46dcefb726b46b41b702b72cca020a174440ae8c1a3a6fca2a1b69486e5e75650d08f10111547c8731410ec384828c514c068cde7087e6b79d93021e033e45b4c13eadb8efa2a565b9080a72454dc9ad2b20ad3e4629914a5d30c3992819de61b56af8ef8dcbce466127814d4a0d1a97e5df094bce61c206c3a9e2424a52710129e0872b52710122af883e256a4efc880c1ad6be6d588a51f15925253c4848a92949dab1df6e449d05a0d6b5d31730b98b9b72db9ad37e36f0fba621f3f2b9bbe127094a4eef83e43252961441b28a5748a6a42c2768c55b5b96dc36cef85b5b96ddbf5cde7041adf9996dc6fde714f33249c3e4cc95923148a9492779dab57df310fba673c202fc9cf77c08ac3e2062bc455df37e93b56332253149f941a16132440c578db1929cbe2d6abef985cc664d69a92bc664ef97349d5f0d524517349ddf0b692757c2bea78afada49d7395db979d338acfb (by decide +kernel))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block106 : Impossible (0x1000000000000000000000000000004000080000040000000400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf2799e0f33c1e6787ccf0f99e4f33c9e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 257
    (branch 276
    (branch 219
    (branch 167
    (replay 7 8 17 0x2e640d013e417336c888c9404dd0d597336c79cfb3547688f9112e640c5853b3143b49048918a75ada115a023148acf910118a75862a22b6b720c51ab189112313e5c10404d518a3adb90c54459106e4202c8961905e58c4e58808809f29048886a9011ab31488b2306c6647af882e6489e73b43b44ec8f9227c8eb3e237559 (by decide +kernel))
    (replay 9 7 18 0x614c95841dadc95f2e6356704e99f140d0118a1b93542dadc9a9324185325135843b4648b69f166d030224c9142245614ecef1ab0db5ccf898339640c2c264a76868404c913b3e260c18adc8f8992a39127d83cb209f140c202b993b0a3c8281ba2276d49ba0d22448685cdd13526e8d50578d5abe40c79242352c198a04ecc18913eced0ef315612026a4c93ac51c44de50a38c5745e707db72b69a90a396d81477c4ec759db2087d8b99d61d63ed9b276f39833a60fb5b45b583315610b69f6147063a8e35462ada7d8508a386aada578899226dae660c2da6a8768b69aa244ad1ba1da354ef1471aa60c1aa60c873bcc54ec75903704f90ef09d98a7da22049c1f4629d719bcab085cc3bd3b584e981e4f931420264857d0109dbce509aa1aa3a66e46e4912b41e4c53e4fb1010893541e44898a75ada1ab57ca3931bce27651c44de73a63ce7d9aa14766c9d8d531451c1aa7d90d5cc905038cc22440cc53ad914a45b4c28508910c999b44dd1050b36fa850a76b089098a3a22c2272b6b72484d50628a3898e3179cd55b43ca30a355e78c4faac218557c30ae8ac21857440ed44dd15859b1b9462f3c669491100aa508793ec3b53b03c8a13ec9050303c9f640d6166cad18a3546a58316d0a11da3146aba21131472bdd166c1f6568c51aa22628e354af66e0d8cc2265b45b5c13543ec36c1da1ad6d3ec0ed15eb69f64fa57d1366c9dba22dcd485b4ed276e095a489f21159f640c8993b336e89f51f56a4dd1610791126a8dd0405d13826a4b08f21614a491314eb47c4a44ecf884ec9147ced09d903284f91d61424622451f37559 (by decide +kernel)))
    (replay 8 8 16 0xfc81b635464ada445392b2f88815932064830f8f8c62e0918894b2270413b1d65b5471c13225b56b3062da584c8b3718844591834944586337d425766e313ea1296460d0eb1ba88b2702874d6d30699d31864d9b0949116460d3073b915a3d9d64177c1f2e08e0a0644481520861424ec3ac3028c2c821032c2d59d6356acc62323069f58cc21a444eb2b2f88b09113e2222c8a9ee58b98c9a265acdc9ad26377c99c8ac7c475ad664c5cc6e4f8a3ecdcae19347cb9944a9e30a416b09294ecc195907dbbe4fa6b4f8a3ecdcc71883a6b09a977c3a61f63bd9b0ed1f63bd3b584d495929f31c7a23148215918a3e46aa3f28ada0c55b5111116a43b47587598a226202b59aa3a65ac75a5244591835e7 (by decide +kernel)))
    (branch 288
    (replay 9 8 20 0x15e74c4fb320ef7c41b94ec759f688ada22a4043ac7d4dd4454f0fa9ad7c477ce98f2a0216d6b4db9df3ec77b72b09a90818819f220d49ddf3ec35674cdb9b61f11423d8f894674d271bf09f74c818ef9b71d33be6ddab06dae657877d6b0a166c4a4d51928183e8fb445475b42d4648c50c90c118a94a061ba1923ea2275876874ca14a410e1224f98a88a7677851aa2cae3a66a4d69cb0b993b33744a756de1f27509dce9a0346c1a51ddf0d528d3144cc4cce998b0687e5031bf5cd0120b3a6948257405bf3a7069f16dd5f44c51c5ac5157387d06841aef99940482cd6828e314db6ac36d731f15ac95cd51d6e0906a0577d6d4e4314808dd0dd3ad1127520b8342d436cc53ac416efa0d8cd2913ac561aa57c512a3a7566c74d3b03e8791132ba755ce1f20515f83466df12223ca835298cdb720d6a51f0e9d1a2223965adf19d43a70fa3325782c64480b97449158a260d3e319b6ea7ba23be6dc9ad31a8908acf2ae62c23ac7db071988ae3347ca254f6de311734af1e8f891589de8d6650103156da351105ad0116b2e69485b66b3e48894fa35912772773ada9835e7 (by decide +kernel))
    (replay 9 10 17 0x33228eef8c3b966dc72cb58c98f947c3ac72c4f9f688bba1b75b45b4db850be2ac991353068d4beb0286e45b6892b2f89f99149ac0ed1d636d7306914289b562e641ab5a3e4ccdb8c19cb0fb1333bc2b277a3eb5cd72883be6dc0eb2b45acc55b4c8a1f9ae516667d0a786aa766e4ac8cdcae4ae257744745612da8f86eab2466a7b6e1613bc8081da90961382cca9ee5c0a3065cc5b53b1735640435593bd1f0509dea783e46a8508f91aa60a3eb6b3306905919a3e4164ed4f6dde7a246e472df1105cd61912e6dfb9722bf318891431480a310779015cc10172ce9a2aa799235aacbe2fcc7a1d116d222d48e896d7742423327c92916d3ec484484f953ddd6460d0a2a421012d46e8508dd3542e68090d1ba22a50992ac8cc88ac7ae88e09199112b2e5ad6f88fa8644e0a9e3828fbba119a3e53db70628628a16646490d53cacb96f8c623727d474ce08f89111f1222a7b966de2b1d13ba382fac661bf306f88cdcae1991912dab58b59835ce0b1912c210d5ac322cc9f63ad7366c9f5211732d65b51116d099ca2c8c1aef8664acb562be416a289098a4663050d1450c118e28d59405731ab3e2445610acc66416cca9ee592b853dab2223a28f9f18cc3ac908fb60c795b96de3181659 (by decide +kernel))))
    (branch 281
    (branch 262
    (replay 9 8 20 0x8a88aa1aac8768e9a2ab681de50a2a0b698a47df90dba3e1da454fb18a5b605665210cc8dcc63028c28c199b3acc99cb0d599333660c2bc62ad621a314eb18519349c6fca39833acfb77c64cb99830b99da44c6e4d51270ef98e899f256475b368f83556b74c6fce9a4f53db78a41935addf3961f65acc199339630664ce5a9ee9bf21df30ae89f916d2e61f55ace5a9eccc828083065add31833368f8e98cd9831d65ad0d0c199b1d66aa3eac82572bcd518a3056b53db71f91011f9435591f91f95654f72df12051df8a4fca416a406a8b994f14d47c999933e6513530287c87cbba20215e40c9d91f1213ecf974df9021d390c536cc9a020c99b635649d6b4050d1d608994f36d0118a202448fb1d6112c99aa24f64c6a8eb3a694c52040d390c118a6db56332c98d59d64625347d8ccb266aa0240a74d0589990129e47c3ac489f6c987d8c5326d49f225782cd4a5320bbe0ed2412e66a8629d6949209f93e47e44a6294343549481d644bf27c9f60fb3547e40eb224fb904f953dcb03eddf3a7029f107dbbe74c81877cfb3a67c9299041df3eced21a22620244844d011127d9aa3ac3b45ccd51d63ed298a44161bf44c758629f6cdc627c428e768a39aa3e494c8225231436c44c891f66a8eb0ed1131f66a8eb66e2947c20b6fc34cc2b565688f8fb06da023ec89354628df86da3e609f10d518a304eb39640a904e59f2a7b6ec88808ef074cef35423eb598a1aa39e629f6b6877cfb1d6d486a8ef06a9f636c23ceb40436cc553d11 (by decide +kernel))
    (branch 252
    (replay 8 7 13 0x105a1f24143e24174dd12450ef2e687e417d5c10dcc628f47d6450fa9dd64e2919b3ea8f5158cdc3f208cd93b1150dd16a809d60dd1d63eac23ead486d8355153ec74cef064a2a3a63a9d6a7a22ef86d8d51de28e87d1310fa262c2779f140c122bbe568c52c289851c94ac277a764442b436c4398a4340876acdb40410136c48480992445df13b2b26a9f611521a4448f3ac61c744909612b287dab1a979c56464be2444ef5cc51c629010ee9e73e5910f93a24ed612b26a41f636c75ac24edd31d119243e20264c7af891153dcb (by decide +kernel))
    (replay 9 10 18 0x904dcb822425845ac999831211f2b98af890ad68fb82eebca23d95c8c51e8c18a7ad6dbbce2e6794664584c8bba4454f17323153d5972df11d32e68c41de3add11148eb48249e9dba30590f86fd131bf5b62b0905e743e4442da448c14edd13bdd3036de75cc1f2f38eb6e440475a22d4b820648f95b4a290fa2b51cfb06e4e88e88a6b73159f61831e4eb79c456d591174cef1730d51ba3ae1f075ae61b63727580eb5b62948291449c354628eb515b95ccfb8ade747c0c99738c5e78ac74cdc9730508dd18a355211613e51f222ee91888c4664dcc8315a4f222f39dd5ad4f6dc337188a793e9475cc9f6311331de3ec87c87d4744c1dec98c8ad6a78eb16b19b87d731731d387d3b9652084ed7313b3bc5cc779f61b63bc454778633ed4f077a9e1291f41f5015cceb4445cc79d3b133bce3563ce578eb222dbad666c95c0af0db47d6ba366764c564c88c99731d34ec4ec898eb5adc193e29744d4bbe462382e883bdd1231259744224ef4ed610b0c6204895a314f91df434664b09da3328083189c9610a3a72e0a2628e9393b3bc4a4a390105728e779d6e8ae6444404112284fb5842844ec8c5733bc5cd017043a677823c6fc8914276864a2a1424545cd01354fb0808c92c2778508b9a02454139744ed192047ae62a9aa449f699be21614ec7957316b2765cc44c9d9731012bcd57050d5646aca39f13ca3a2276b0bbaa783e475ae6445a972e0505ac9d8eb82c5b5d33bcd4928a291c16a5df0b99e50b993b3e5c12050999294ec88bceb09de6a44e4c886290d2023bd9910d1df028744c890123ceb2226a54f72df5 (by decide +kernel))))
    (replay 9 10 16 0x14f404199284568c50eb3520eb47c9d8ad244fb21b069f2352888794fc8ccc1a7c9115cc2e660d20bca4624d720c1a1838c441ac99cb4eb20bf3228d58e89dd8a443ed5bf2191774322d5bf30691491ebca3230681f2c891183522a3d1dd47ab0bf27d914a411f9452e0b06229333029a92293e3068c18c18b593b454e5a75905228f8c7afcae72b8fa99148a24f834306d48acbe21aa4a5911731f14cd618f6571c11e566423e5cc9d99922a6a880880915355b91e53522db069f235288b223ca48306c8a2c25cc2dac8c1a20d45244475a3ed484548fad62416460d7c48a5209617965787dd3128a0b79c7c45ac444444eb4fea7bea7e496440c9d8b0bbb14816d6660b1611212c2acb9f2c86a9031de23e202778eb79c6b4c916d4444cc80ab314be22758a47c63d7e65706a5918150686b4dc90597328eccada1212246e915565f123d41afcc8ae981213062423e59177659834fa83ce7d5d35b43ca1d6acb6e7d4d48ee8eb222e0b0714822ab583e59114f2b282d155cc276565732c24458394522bf20dd49c8a9069f2444396fc853cb6a22644d4c1b22c82efc562411478f4584e0bbaf29208d49918a5f502b31ecaf14918c8a13abbe704e5c530fbf21f535a888faae67943bca786b51f29e14d5b4a79df1483bc8fada4ec4051329f209189c10a39de28e89b96b9ba22d616b3ed731733ca2e6e8a260325153ed731731d3324889de9d88a9cb2224ae905d1462a7b324ae72d0fbf23064ec39e77ae636ea7a3117346287df91d30b994f23e6a90d1e523e2e647c91375b78a47e514bce2457e43a680c524623a6fc8fca2979d4f72d597c663 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block132 : Impossible (0x1000000000000000000000000000004008000000040000000400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e678fccf0f99e4fb3c9e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 143
    (branch 281
    (branch 205
    (replay 9 7 18 0x118a1f815b9048505ae6f284054d11211228e509da3ca37222521089584ad18a3040f2568c118a758dd516191130dcc0a0a38eb6e6311478660b1119057374422488888ba2222dc8e88284ed18aa2911482b0bba43e745f116d16d0d515e15e28e584913b58509118a2e66a8a39da5842c2488af0c71aa3143149127d8544c2c2568c53add13e22da3b43548918a18a3726a849c2bd4735462a52488629d6c88e89bb1485b518b3244444c2058c475c16b9844bbae88e8a1f21af88e8844a02057c4fa4e28e57d0fa264ae99d0f98620275ae6e89f2446410af98213e628d50c51aa7cb222421da30a224d54045b4628b99da2da618488c544c6142856d354f90c544414d284449aa314224eb646298342e634ca11151d61aa449862056e4e8a19075b06205224c3834c10ed21af88e89baac844844c626e4444102c6305ae60d5224224609860c11aa448c53ae590891bb2090290d0891832ca4144d5f7445cc4fab9c6290529044c320a39132cba2b084455f7c46143b4c12e67c55905b4d5222dc85ccc28eb7452903b547745611733e2375598a603 (by decide +kernel))
    (replay 9 8 21 0x1019e70a2c06904615d30898b99862e67d8eb5145cc75ab30282454a2584c8982905450f9182b695930c3226189f3ac5149044a6295b4fb79e2b2051c12c2f2915840adc81126ab229498612130b0c91125301a8a565736fc3ec759ab43e1ba31431c4f9aa36c4161189aaa28eb815932050c51f23ae29482f383bc36d01129452905031d71592c880c0a9059980c81520c3e61ae6e885843acf9252568905149220f256882cc31d6449aa18662875a2620b744a29590d51f24450fb326ebba32622622318b320c297382e31744f88809113322022026a8c50868c5202b998633289835489079314eb746410628938fb35422680a1ac98898eb616290449aa314814949da0c522444cb99227c83548918a75a410fb226244448c50df8d54a4ed0c53ae296460d57c79c1272263acf9585e51030ed121375991d644545102bca2e6f3c6206a9f2c8c1a00c8c1af9b2633301a060c8c1a33301a067c9861f230a375273ec4042bc1aac89227ca2615a1f23548918a75abee888149f5bf8c416d0df9f63a27692237ef38eb8ad918a417335462b222e6c28448c53ac1d6dfb261736fde7114911616038646649046fc226449aa316296460d4a40f96657305cd990ccae6a2a42173664f92226e83b514ac20cc8d586514a421863a2489f2444485453759377428a18ac8ae61da406a2b26dca8e129372b6a031993ba6e545090901222ccc1a20d0894070c84860d432f88eb3548c50c918c1a60851475bba7c4dd56583 (by decide +kernel)))
    (branch 276
    (replay 9 11 18 0x101b0e1c15b4c89a90c2ada645298ac5859351c3527450f8c8c1a3a26e86d8af5b4f881dab08768c54a46aada7c60340c644c983b5911ba5b4af3ec37418a18a3548906e8c57748c4e89dd355c164d6d1610891221e4c508ad932b4629f2375a90ed06aa02488c50c50b6b266a9121da16d354890fb19386c5b5d324462a5245687c819bac89861aa2da18a2c23ec917443545b47d882de51938345b9da488c5645290913e45cc3edd36a51357c3226a4dc929326a386e9a9094a4244843440561352568052b69a92c2644c3314888f225216d64c5682b98ab0831529644315a92455f3ac7044a5910489dab084a4129244ad18a7c8e09610a1644d50c5445f3161252252584d50c5446036e43e4888e099135418a758758d518a7cac23ea3ad2974c745f14ec2c27c92914d1617d42c2629d60c53acf9222d4b062025b40dc85b4c75cd012b41d6b698a375390ad1da1d6b6922e88614449e52da6a83c8759226282daa38b6c062dab9ba218503d9a60c744cdb186b9ba24895a9487c82063c8a118a2e6a39f23261213b462c064495e0f92b46a86a8ed7451308918a142768284ed0908793066395a314f94ec06aba23c95a0f2629d6372185744744ed44c3b53b0ad077314eb2456116d1da1aa448c50ed080a5716d77db93542264eced1d6b085b4759aa14730c7598a949223a26eb22cd8c29611f127660d0d15f27660c614b096d66c2e680875ac2489f13541d4ee93b1a92442459b37559 (by decide +kernel))
    (branch 288
    (replay 9 8 17 0x4eccd9834363226a4889f51b941a7d5e78ac77c74d993ce2e62e6f3b721c18644ceb9c63019159dd3eaf2880ce9a8e3a680c88a2b4627d55f0a39f12223e24443ec7c9225bb361f18c47da2b0d51f24447d5189f130c75cceafae6e884cecdbe22be60c57c28b3394d66cc1ae6808306b98fa1f666cb98c331511128abe4d6276e9b7e18acdb230690c83ad5f835a982c3230c8fac564566660d20d6a5cf06e506b3632230e89a76f99830f916d534cd8a69151f24453b0c89114edf505ba9a79e2b0a69151aa7d87ca7628e75c1629a66c60e0b95c1aa8087da524448a8f977c382336e8c1681ae60f3b7228a6b5158eb53573036caf22b3ca202374c8ba26a4c307b11e75ae635a64479da91917451357c79c21a3547cb224454d3269d85cd130f9ba2584f8a06cd8cc9a960e1b0eb1f2314888868891baafc06095cf91d69488acdb1d6a6ae607598a3ea2dc0d5245913e488a9ab9a7660c2dae896114d1bad48d48891bac888896116d744d49911913526e9f616d1f6645d14ed5f74e1f (by decide +kernel))
    (branch 300
    (replay 9 8 22 0x1b916d664c8a2b20586c173306ef8e993b13b326a383ed8529a3ac534665851d6a3ae61012c20ed284608c56457366c2243acc51993526eb071fc323be2e6044abec98405131d651c9d8acb36c28614fb1d62023ec75a8e4ec314484609da5b48882bcfb06a91261844a26808809d61da2da7c9117759b5cdd13520b69f23ad733a60d522475a8e1da1aa448c10893ac64ce9a76df8744c115f28e3e4c51aacdb2219b744a68cca22142acbe31fc1a22251cc18eb27629a314888ee9833b45b4c19f23744459b0448c18f26186a93e444eb5cdf5019b6460d64cc185b5471477745b428a568c51824446a99983451ceb3ba7c59b3067d5738fc6fcc19f586e3182c41a33660e198fd0d8dca0d1617d44ecc1bbf15b9e1a90cc8af8568c566c9d8af8a38d566c895b5d13520d55cc628f91821da354758fb22591835f30cdada37248accae63326a477dc11b9585837d46642da112314608dd51573705dd027666d397cdd12b2f887d5471911f6af8b08fb0dd18a75b060f92b41e4c51a93226e9029f57453b74e1f07ca8e456444d48faa0d664f88815998c48c4f88c56e48140eb6641f27d8eb5b43326a60d1d65cd138ac444224d58c60b0892052055b59330e1f2374fb06a912314f89d61611f6e9a270fba2af8a385cc3556d16d3e4c31990c51aab69f62c23ec3ecb9b32898868c53ad5f1470890d55b45b4f90f93ec898eb57e1f1b933318a522c28c435476b3215a315b904a506adb059028a39bf82e311730d564c3e476a26352564dd9fc5b431c7d8fab32e9c3ee8861e0b43ef8a761aa3741f4c520d20d8c43b430c7598afa912c185088c5992b4628779134623b4890a15648c56d205057e2b08996e1f2a3c32b9c161aa1d63e4ad18a40a608639471aa44adae886e4226194624460b5846e4b682259921a1f52b462902982182354895b5d11b93a23a2faac30f8ac96d2c287df166e03 (by decide +kernel))
    (replay 8 8 14 0x3a62770f85ce1966c8648350cab26a58319113b30618a75b52fac0a0f93ec889cf43e8ac8148342b2e89b90fb22260d995ce3f82d0d8c999b3061f14a302cfa14719957cdcc16f3c07189068dc82e62e651cfb3bf05c0accc6219133660c6144486eae660c74d4d6643caa39bf306b0c1620b5ccc18ccba63a62e6276e99838fdf51b930701b9f0c860e0b3a61456e43546eab301be23526443521d6305452da568322dc8fb1d6af862a7660c7d15f37481460dd35359987c6a46646a5936e43326e5932e6df82245ce316641123159921a10130c7da8ac8837305c627d42e7058dcc070cac27c46146e9732c27c55966c6e61f79e45 (by decide +kernel))))))
    (branch 125
    (branch 239
    (replay 9 7 16 0x3ca307069110448eb35ab9a020122568648d522428f029ba3ad5f6650114702263ad475cd5f405857444444fa9046655f24e3ac4172ca4151573405b917322213b8c5e51211833e5dd0b9abe101664c2ad622a9d84059930aa391115f28f14ba2105a1f22a48573306f28404c1cb2906036e5c10df99b28e28ec1c326e414766514bba3329d857c9dc1687d18b72f288091322a66c614dc92c8c28dd8a59b51c9dba2b082e719a521472e64ec57c9dc5294bca19922a20b3572c8315ab8f520a52af85cc899f210fa0b66520ae694a8e1854a4768769f24553b2220b98c509144c314eb4a55f276119b0a40c9d8eb4a488a8f14ba2113119b7e173355d3145145354758c540d292221d3244f957c6fd3b18508940c9d83ad730a6ae73a918a411738a6334a42319f4913e488a8e08940ca682250351c888af93b20646640d473e59b8340cda8e18543e3ac8aabe4ec87d475cde50eb1bf4ec3ad450f3cfa3363aca298a4454780e190898eb57ccd93b13b113276e88e898a3ac88a8f1483e482d131d6af87cb362e69d8cd8eb1730d3466949423e43e47598aa3c1adcb2222251c6b53b0eb22adc81d6568c513b2226ec3222a3adb960da9 (by decide +kernel))
    (branch 257
    (replay 9 8 17 0x51422a3ac905d32411298cde78ac0ad1033a6514d53e479d20a33614354629d694ba23a63a7209f16b4dfae61d14540d58f4e783e6590449aa3164174d914a4315614ec3b49d8f2920a3347adf89d6294828f5e74a4404c89bf3ce4ec405b92414623ce22462c7a87c6fe334a54566c2026fc454226c888aac2f88d4c82e9abe0e9ae70f8afbe28cd4572c39e18a73d18ac26a43ace7b72444374484759b9225f1515830202ccb0ab9828a3ae0b6659b0c93a23a2142c89f235a30ae899b5853b03ad45664d4b06332173276e887c8eb5156135222a2195cd209f2c8b96106b32b99a924147a8c56124109057382c482b9bcf0c8c2c7a1cb5cd0fc1ac88c889052cabee8c661d630a3ad6d4661733366a8c519b8cd918a5290b69919651883ad731991151f23ad9172ccdc3243e3a26a4b09911d11d719b972086e8d68e8b36b6a338a40dd1d6e8a722da51519992f8a06066ccca02b9850ada18a3ac7cb2209fc75a8a80ae62524547c8eb644b69618663f0e5c7f188649359f23ae1f39e3ce3e495d2c94230a648a28eb87e336e4115306b69aa31466418a9dba26a4dd44547 (by decide +kernel))
    (branch 233
    (replay 9 8 16 0xee8a388ac4048aa4187d6d57c8ac3323ad474830fae645622a9061f4ec774a686e9d622a9053b445d10b08b09913063ad4587c774e7c5628e73c60cb59478cd0fcb2dc8664d49b94841aa8a8af9059cf43e72c48a8e7c92c9b94a5911cb372808e7860ceb87c5cc396b9a8e4ee0b58457c2da62a52173664b0a8e0ef5cc444c51aa0b9a025685798a7592083323ad015cd6b2766ea8af3c3211357c72c39640c75a02c8875a22a386e8f93ca3526e48887c9b943eb6a3351c794405a960d611853ca3ca3ad6114d372b683154d09151c314eb0eb1aab693b645298a42c30c90fb7211357c226e58649d6445470a6985332809150eb4456b0c922240a8f520a2a9dba218a20264829a809922066a9123ac332b589d8ccad70c9baa2be22da22a2e680864d015b5d10b6b0e20224240489515f10f922a4669490d094ada6284a4c5445a91010b9a026a862a2229a3ac4529054d35490444527c5319a52252354628949478ccf96460d (by decide +kernel))
    (replay 9 9 16 0x6b4dc9dd1f183472c0f9645cb22aaf83ac372b08948f9645e572d4782c1f218a8899121f666051f12c24a47c5990e5c5616191428adfb224861f6e5e51b93961f2af88cd912da3b480b7e1912029c8c8a5244414509144c6453b87ced18adc8666334164458507cb22e58eb51dd10314c1b329091108a8c5484455117c4664759271b9332a2a020f957c40486d0fa334a5bf10104894553475a334a4482489f2445476460d0e594774419320b7237e51cc1c5228e32240451cc59060d6a5f30645998348a42026455f72c5b5bf86c1d65b66b05314d3245b4f918a3ad4526b86e1f0285470f9142ccada48a10fb330dca2062c3e43f0db823723ad06a02446413e2a2ad60b6b72b587c86e8d54055f15f2d6948dc9d12c23723e5910568568c55b4a29f23ba6e8eb6654782c2be4a5e51c148244460ce5c32a28949477443b457de50ed18a3ada915f2023156d018e44abe3acad1013246a8c551495d27a5260c4a5059111d6a3b7228e28e7686e8774dd1f2a3b324a418a64dc11016e43a24348918a15e3ad011dd375990a12520dd2bc75a02446410cccd6905f15156b8cde7 (by decide +kernel)))))
    (branch 119
    (replay 9 8 17 0x435bf28e4823aca3b06dc844825248547224ed18337428ee8830451c91325f143451c905151474342daa39da5080fa508e7ada514332769a930e1b973d6d0f91cb64ce783b47c83d87d11e4490d6e633514af51cdb10d0ea2242228a886a02182325291f412924430c79114129245473063a98a75ae639e24221a3c84386e8d52bc6e4c32844343c992a38284519121e46e8c957c3960c530c7951c444648e09a91e5833ac6e444dd10c1a26cc860d135844331ea314821210f25686194314a524341823a8793ac404b08dd21a8a4f8ab2cda0637e122a38244faac2242e0b060ed2c243e86b722c20f9184488791d66198a1216e48887590d30a64be21124346145b9da1863acc50c51d70f875b9ec187c91121a39e39e509dadfae69d85cde51115b4814fa8e5bcacc8a386acc50eb0eb6ad015cdd10356e8ae63572098ad4860c61547864666050564d4a8a664ed1a9405bf0efc0a40a446410d594777d0d851cd5080b7ea69851d719c52080b56372a391181419987d19c0a446410891ba050b7ea693b3b4614b68eb1116acc58a5f37448ac81520c3e45648a33320c3e30705ae6111814416a39bf664c1c36fab820e58eb1011013adbf5cdd11bf6a46fc5cc35651c75c0b19ba27d5c14340c566d391015644ec1da4054774472cfa8c5202649596643ea72dab37e0c940488c82a28e88c907692212319a2909132559435f15ac0628c96a4eb0314eb5346e58711160d6d51c28a2da6a50330c32294920a2a89abe24210d16d35a6e8f9184888889221e44458331490457d914a53b0e5b3225910122b20a292417d5b91990c58a515889c66c2829a7d56d24e0fa314eb4057316d2529dba24322423e43e4dc8eb29a80ba21a93a2628e894d1d6808e8c82fab823963acc28759211210eb324c50eb405450b993b87d992b2f88534c51293a23a2cc8fa3ac22a534c56a5115add3 (by decide +kernel))
    (branch 137
    (branch 239
    (replay 9 8 15 0x2dcf38904d490d206c18c188a5bf6442c24499120218382c60e1f3b460cc51e748286b7241660d0366c19b40c435736fcc19d6af8794faae64629060d0df914bcf0688ccc1c52f28f2a42dc8df86286293ed5841a7d641452dcba60f922a3b48909f3144350361404fb566fd0d405732291e7904e99f52591f5905991e73ea9046ad0d10121a7d42528690dc82f3b32b9942e885cc664ed86457dd122b43e3330dbea2b2ee8666190ed1f2796412417d5b915960c5b4868af8ed7462970437496474506c825686e4fa89f6acc198ad4ad621a2c235674c48b22568868e09a91ab3a6c895a3743a30594d306322e9c828a8e98c88794a4c198a1c16fc564704d4a42d58e0b063a25850d106a2943687c7460b6fd913b53b0c88dfb82416e8ae60a33b4628c8ba69d8a68c18e7ae67c8584c914d2850d05ccd319b28a3c9f2628808c521a1616ac9d85b90d87c96ec896121acd9830434b0b3720a2a509dadc82422da615d13322e666c7cb23068b99833362e666e038660b0df8dd6443146eb3660e291d13e683411566dd1382584d4c3e43efaa03905031010905f379490b722053ce7d50113e9f537599062a59275904fab723eaccada41a21a40d01615d11853ea29a462774fa9d1375391991857446640d2ccba26ea422da664dc83145088c67d45248c0ae890fbea7cb8240a7d5a95ac1126a8cc8c91031995add13526e848a1a16e40cc53ad47 (by decide +kernel))
    (replay 9 9 16 0x9087c8909dae88c19470ed22af8b321833e4182246413b48a8769153eaccac21993b46651506fd038a46ac5b922948b09f2c887684056b3061d660df56643b5450b59f51d6808a393b3b5d1076ba27cb82568564775f1322a28758f915f404564a693b3b5d10cda8e3e27056b0404617443247cbcaaf8f2b06cc9ba3721994828ab820d54a48ab220c9ba21f2ccad61995adf540457ccd8fab062024327d4f93a23a2202f39833eaccad66e920905ac21b9584acb82147306e0843272d4782cf3ca21475864166416e7c9611bf3e21f2305e73eab68908c15146fccd882d20a52a2a06c89da5083b48ab723229486460d2417d5990808ed2053ea3ad836e41da404c96643b46e876901325f151422a508809f510179d9918337e7d5c106e94220264a297c5591bf0405993e47c4cc9ba3ad4708cc913e4df86d96b6ac5ade71d6948759cb2524ec1f2192dc922665473b5d14344a4e58eb3ce1e74a4192cc86eba2515211210456643329d8e89993eab5b8207ac89f2a38909c10a29f240c75b32c198b1f8455b9081ac2c186e460df58fce78dd1833e44a41e44899275b0e10122ac981aa80b26c38b098330e81abe1d12b43527d6414526656d1d10d6ada6a9f56ac744dd1990d515a7d490514a526e4c2ba216d6e42b4dcba22dafab827c8225212024a4eb5ac22aaf83e56160c664374628ad30ae887d4c57056b4edd3 (by decide +kernel)))
    (replay 4 8 5 0xa3ba21da3ac7c89d8eb4a591 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block160 : Impossible (0x1000000000000000000000000008004000000000040000000400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6f8fccf0f99e4f33c9e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 201
    (branch 167
    (branch 136
    (replay 6 6 12 0x3e9b613e7d9aa808648a68f90d53ed6b31435a35a774faad6cc808098eb99473eab5b3228e4edad744fc8d69836a4dd (by decide +kernel))
    (branch 220
    (replay 9 10 16 0x28e2424364a315a1f405992c24565ac8ac51dcb0e58f91d6a3c16cc89ac75c565ae032411011d63e651120b32396b08f92293567586d9103bc5ad011212c2c1c328a6033961832c28a66786c584d48b0ca28a62b0c19998ae0b95c1f59ac82cfab7e0f9644809bf24551cc1ccf0d8af8afa3e2be809bf0908644b095a7c8eb16143480b7e3f218a75c3ea38b0a4107cb221f95ad0da02586517d5f321f1d14626d8c19bf3ec6fcc187d47d112a38a3983314eb12114718ab0a76778584ed07b03b5d13f2b59862572bc3b9b680836d012c24843b53b3bc3bcc5120bea7e49f6314340c551caf0ee759338769610c31b6809214fb189f6e5c662518ad0594712120b4056b0fc876c1a41a80ca228e28e3ad0182d9912116b3066650174c8c4704b0c823f21d620d665015ae510fb0ed5ac75b23018944d49f90909911bf404db3060ae23cc18893a6314eb10d18a9d8644809b6112314eb2767e51f1f618a48418e3eced6456b8a5f32053527e5cb8ce4f (by decide +kernel))
    (replay 9 8 17 0x3e46a87cc521da35514ad68f93b018e2d4fb147284ed0a39423ba7c8ee9ba8f8ee9833963acd698a9081b63ae0d1f98f520ad611f835bf35a3a2fa98309060d0eb7e57372d016642d6a2818ab59da3556d0a69cb405d11d13ea3b41131df0c9421de6a8c548436c6aa02cc90f93ec6227d6642849f5991aab68e5999916194827e4f92313962dad687cbba0d518aaf82d45ac7d9aa8088098b3aba222b3a6af86aa76202112768d518ab5c9f14b821de1d6ee9188ee87598b149f903ec7595a374f90c91aa808fc8d51d662c32c18e89f91de4627443e5f93ec51ceb72c1f275a3e1da1da3827cbba1da4328a4629f2d69f51149f21de72e194627d5e50ed1ad8a5d110ca3d1199dae5d1274df94ed611cb06db330686aca68ccb9618a2bcccad6808a696b47c5ace59f66a8534b9a1b864fc8d5a1b7443a2355ab436fa882d993f29050dbba07d95a3149d4b5664416df94723e6ac1a4827e506b963327e44fb18829ad58d577d01876902a3f0dc327e520ba246677d0dbea333069cb5acf96445cd2089062b81477e0d4362027590db5a18a3ac3b4484c56b53b20d0b0a76276834eb7d5830ed0c331418a6d9f220264818a324af51ceb72da9 (by decide +kernel))))
    (branch 143
    (branch 181
    (replay 9 7 16 0xdf8c74841e537475c328ad20a3148ae0851e1945643643706c82915010488893e422b94505a2648294490528a270d9da1da3150d9e507d18a24f18b2092306882c8c61b3b46a9127d8fa905918a4186d131f5794dd06e8c524451c893ad9104fa446518163112b8efcce0a693b31dc193e0586457ca39f59044046e8c53ea4a424e768d51d64a5911473ea14d3ea9c862a521aa374f90a3a5276a261aa374629d73384046e8eb1393b47c9111aae086a8354af12727d390dd3e431511252f9c9f1489ae313ea1f63b4404eb6e44d7189f53721ba3b46ab227c83eb2087d5bf8a5914a49143764128e7d5997946648692910119937475ba20cc9ba44c75ba2242445dd06da02dc9149b91217750c8eb705471f325327c063224043b5471b948a9d48a59193df98cc03149f4062937431511120a293eadf8628fb0db112314af02d62948244986af93b3e44e4ed2310639da3ad212021d6416904c70c73ea1f92264541aa69f218a88b3246243245257dd1332809208e0c527c83e8eb07d31511354482cc9068758ed1aa3164522b1bf4570d8808509da4ae416ef9d31126a90fa7786e0d04493e62c820a13b493d069f5354628768769123159b8a5914a56d (by decide +kernel))
    (branch 163
    (replay 7 7 12 0xa6911191354768eb0c8ba21da6b5a910d9da41686d9124f18a90b72445450ed1d6b08b09f91b92c2456c88fc9a93a686e1f9046e4b08808c56443f2b99610e89dac8b363ae294a437480c29b06c563370d9da080c064830d96166e0b044e2b0ed4570d86e90187d7336c2c26a8ed1213521123e5c12221f2225613bd3b1d33ad9913b129202444eb0a2c327d4c287cb22276b089da2232294922b32df83b4e89292421f21de76ac24453b6e633 (by decide +kernel))
    (replay 9 9 18 0x80d991291d333280ae65b4af16d322938484c8a336e46459944c6649161f089a1b744405ad8a4744d6c82d49b60d55b4c89010c896d3e480ba2584948949012c2d6844c4a57336d992570ef8cd0580d627c44a8a82d012c3018b08768c56461b6e418a6d8ef16d3e4948b98ef466dc8948f92c2d6ba63327e4744d6a1b8a486e411df3a686e1f6a4c307c91177c5b4949b935ae9920c667d8cc835479199322488cc8ea3225b4890690f2629f216a5841d59106d96a3226a9121616b4c54a420243409e6284f84f224d580db90dd4446e49052906931488b5275abe352664fa8e9a0313eb32b98c88fcac22e6cc87cb530dc321732da535991216a405a9123150db32434f96460d0665733526e8c54442e6cc87e5738ad0186091186db901d6628cc96d35486c88a8a044a9a7c91116d1126a8ed18a94b221e5352b9a03586191910c5444b09297e64520d41686c7e4cc905a1b6e5730909116647e45b489b32b0c0718840599080ae6dc8664fcae69486e830cdd18ab6a2237229a41a3ac2e6a69d3436618d55b4f90b9c1687c87e1b4a59120d3724a5a91b91a987c8ad0f889c3680cd496e4456190422448488b722be15f18a2dd2151488b5205b9427687598a374314449b935431430cdd1d688b220f91126a8224d51da444d31d60f935488bbab08b69130c53ac2da3b4a109f314744888eb2d46e4fc95ab996103bc7d96d3545cced2841b65a8b6986354890eb315914a62966c30adc822462a42445991131850a113e1da448c5484315118cc4e457cf91aa18a88ada2424445b4f974dc1062a4248294894a22d483e47692090cc8a6aada2523e47681da4a4872843c86e5292441e56e4e88b521c893548890f9112dcef5853b (by decide +kernel))))
    (branch 125
    (replay 8 8 16 0x949012be3320c5485c14ec11335457c534e59f9354f92220d5222af86a91172d4524115f33714857e19462f2a0d0afb960a118a2261966d454a59116b1dd3ca1271d680ba27e55f7041f94064a64f514744314868d5222998af9271d67940f6e5a8a948af857cdfc7e2d701a8a7e5018cdb90dc991222998488894a447a4c68f64123d48289ba21ba372449cb47a87df9101922a4186d271d644e0d405990ccabe41acd8645292454c68cd0172da95cc5cc99898d198899a93f2b991157c769290ed1aa99b963724458302443c98a1292b4768f29f93a26a8b7224ef1d135230666ce99a97e4dd4ed6107cd068ef1616b5010b0b5a94abe0e8abe0f918a3e727b2294ad62521da25262906a02cc9a966c4cc57d0102b4648d5865069f986d296fd730a103b89f315211d35843a6b0a529d8998d513b04f8a34ec3bcaf57cc54456d (by decide +kernel))
    (replay 9 11 15 0x53453489142e8872c75a723967cb82252c88cc9290eb5854712918a2be1b635587404355611d6dc81dacca425b42b4b68af98a3b5c12416a451c76ac29d8c89611b966490514b8203ab32568e89a919b1b6cc9ba9986a920961245482585df2b5290f91aa4a4eb090b72142948949c10e5a8edcac21b994457e411477046e5611c11b616a3826e4db396a3942cc9a93b419b4a4e89cb332a383227c92151db90dca42199396a395f3e5c13526283a26ab8258429a898af2763320eb208b09a9184c3314644b08c89616e41d141a89b9611351db9276cc841b20b3672da93b457ca39d63ca66c759a9049dd190514920a29834835a91d6c8a52868dc9d11d16fc7441b6a3b7210d36c6aabee08afb3241a7d43e461cd5252585f911e920bea834db665cb15f15f6fddf405730648d557c4a5b908088095e6d8eb0251405992bcdb1473adb90db226202d48eb0cc9b63ad4772c57c938b083ad5f6648f475a52d496d66c2413b5470db8cc2724a49083ea026da8a336b68a39013adbf5cc1bf1f4948c55cd110889995ccb684a521222d490f8af9aa3720f2fa8355b94ccc50793b43b521222e08355290c196e7681d12bc7b3244f8e89f9354758c31831d180cb743435811479315614ecef (by decide +kernel)))))
    (branch 156
    (branch 181
    (branch 167
    (replay 8 7 13 0x1a6435c10d51b934d0125726727cc58a43e4628dc9cb4046e4e5be220237427cc54464110110118af8c6609f5649060d0c91aa0af36d0118a1f346680d010fb1a66293ea2c9e1f24342247c875a1a8f8869110c31a62bc3ec698e89f544c9f3e413c3b9d66283e4fb20d1f2304fa83ec9f93cc53b4774b98ee94237e888a38ed35a7d451c769f56fdf137426787c80d06c9f22a410d6c9e1d7068759ad9151ea413ea4064827d6336fd5f21f4368cdcb4059903aced794462f2b7e1da445dd3ea40a7d4f89111f19043745cc8918b14ba24820dfb3328a417cc0fb284448c57ce298346e4fa93a8efa294eb19902a412227c43743e88918b14be6e893a8316514828a5f38364f0d50fb3b47c9f52410c58a488ba21f390514c1ae587d8eb1b92da665bf0a39d637e3eced18a1baf8a29222e88769117746fd14c1a3723e21dadcba28364f80d91 (by decide +kernel))
    (branch 143
    (replay 9 8 15 0x12b8e89991f51f566e291999061b19902e70f9068cdae718c0accca2075b324460d257257666317c441a0ef9f63ae0d8c45ce1f664f8c8a173744f2905a51101664445f132306a1f1e53a24a2202cc9f132306a1f86e4106fc775c1222ef9aa4a4f8837462889744868508c54a59108918a202314774a11271d6449aa7c43ba508c54a59b8a5f3066d6d322e89991999143eaf2a0d3a32083547c8dd1d6e884047c8c57446e8b793c86df535a2da3ac35ae89bacdc52e980f91baccadb0c8b68b68dd666310b68b6b3318836c664c28b9b36638d55b43741aa508dd664f8ab30c92993c16d8c5993e3228332afa778accd89453aada22b5b64599c3e427d290eb1bae8c9f2086e851cd5614614868e89bad6822462ada3747452966e2980c87c1b63ae2b5b4ac920889836d732266ec621aa31430ca388893e6e8ed1823ad911910f92bc6eb0ee88dca290db1ba666190a3b0a1731d6afb22182322618eb434645290dd666316fc3ac6fd188b9c826e86a9290d518a88b0a1da354904224ed4a5917746fdf5114b7227d66436c82c3548930c49d330449aa4a41126a92927d131d6c8a7513ec627c5f3057889354112579da31415ef99bb14ba23721d637437587744664dc9f10eb1ba706195660393e33 (by decide +kernel))
    (replay 8 10 14 0x1a636ccc8e8b223ac6fc745911b90eb6fc80ccd86e8eb66466c31456b323ac6ea4ee89594045cc374569b9514cc8a38939995ccd507cb82336cc9da0cc9463ad473146e42e720b3218a74d914a56d3ec7043e5b93ea252c38905990758d518b148c3947905b90dc9f51b93ea4ecf91d6a3b82ef815a355b90ad1aae5999404628568c54a47c4864fab82a384a47c95a49e7d4f89ba147704c54ed8507c8ee9ba434905f50f93ea62b823727d42b46a8dd6fc1badf86e8c57d49f404242405bf396f881826da022022da0eae09422b415cc53e46eb0e16d40418a80ba27c59b06a8c5404202e899b3967c8809d6375995cc3546fd0d0fa9b95b5069f2044a8e6a90d03a8ad18a449f23ac6ea4110118a3ac244fa9bb14ba21e51e53970c9f541b2287c87cbca3a672c87e1b8364107d21a2da3cb19942336628eb8a52964513 (by decide +kernel))))
    (branch 205
    (replay 8 7 14 0x21f47c88ada6a447e2925116135322899c529042c22da80a416e48a520b52898744795b9584c89a93edf31b91b95b42673bc40428c889de3ac7dadadcabe6a43caf990ca313528361b73c2da564a2b725128a520c1a252d491e8f2c629066b094c52905df0dc9a948335c3698e1f5cc944644b0c323ea3730c8d4c1b208ef9f11912c228a584ccada6a6510375911335b5df28a322949618a42daaf8afc3720c3ee985b4b0a762daa38af85bab25851f0906754fadc90d85b5612022dac8c320c5202e89612531483ed6d437188efa1b90486cee9ba23e23c15c6290d11e4a4ef3ad5f5ce03 (by decide +kernel))
    (replay 9 8 15 0x1b93bc87d4f0dc8b695e3730f9b689a8e0ad6643e4e99ba3a646674ccca021994050d36c664d68f9080ada87c5b480b326a48cc74e0d644db47c36c6e46db3213e35a2bc4459936d6d0ed18a3a26a5068768ad18aa79f2c88c88c896e27c644db0ad1b63226a46291127c51a9e0db744a29a92bcdd3ec3e6c89611b9664a78ccc662da53e1f3bd5f25124186c9063316d28acc86a6333ac43ee8935bbe0d52226e6297cc6a61b0fb0f9c827ca5215e3541ab0f8dd5143554f36c436dc847c8090d1e44347536c224404b518a9483ea227592085b61f20282db9105a51482dc9d614f3530f9cf1cf3acdb6655f20d0e0c3e9061937236c36d8508ce297cc7d61b1f3436836416a5bf5cc87c7584a4a118a7d8ef2e66144a47447450d2531985b487c62b827c8dd16e8983e5136b4744948fa9d12224a6330dd905a961d3b03bc89b0eb08ac8aca021d151d1315915940489b32b981466da023bcd686fd0d61440487d736654f106c82d48f2851e0b252a28a39bf3ac3cab99059d30ed3ed0da8a9983545cd0f9f2a3a2641a7d5a90cc83ec75a8f05ae60fb3b47c9114cc82c99c36a7b2229e416404f2ae66143ea24e0fb21aa383ba5275bca5157306a9f628e758314fb3b45ccf9222a7b222b253c898a7a76c38949011da1463acc51010ef0ef23ced0a39d636cc55cc88a3d1737d5a98cdcb (by decide +kernel))))
    (replay 9 10 18 0x1f23ac7d87da021ba44494821a3749147cf964448427d0120346613e6e8eb47c7d83ad012227d5d3064890942768eb0354ed284569f23048687598a4442b2f89113742be6189f2333a6698699f5374759cb4054f08f8899da09f3e4c51dd375990f91133b4868dd56494853cd31d62b2664a7b961f61f674cd31d694a021ba1d680a22c28cc8449f63ac6e8e88d51d63751f06a9ba3ac3adcb4048883747681e9cb6646a9120d5534e58fb1f549e72c904fc90dbeaf9a0353c2dc6aa3e489f20c5865208508c58a4758fb1f574c1d193e331f574d1f4a5915ac1611aa7c92933237275abe21a3bc644c29f63adcb0e5a02322034c32405992b232294b0a76816e8096d34c34c888b72b2e582b4629f625272d1303195e1ec5b83a93e80b320c11d434c890d506b34c91644f901f70fca290599251222565dd3741f2c8911252664eb5ad7301d705ac218a88a9e1f2445069b90f91d63bc3ad011f5376191210869422b4f91da3147785656b374865011d620237475a22a78dca41075b9f0ca3d43e4668f50da1f7d5d36647d4e58dd1d6202e985860b1618f475a9e10186506919a1b87e410ef0c51ba3ad4f445a960c37286440494c8286dcf43e24211273cb59994043ac8c520b72b69a90448eb242dc8664fc8fca416e56b3e41473e4a118a3ac82c75c62905290759216e431475a5314b22ef8b699109090118adc95977cfb1de4524168a48c514a415b473d0fa29645f30909f144cb684346ebe2ac9a980c7e520914c3ee98cc928ab2322915f90fb905148cca4143e8a5d315915925314c06b5a3e2423bc82c9048f81ec4f9a63ec6095a3ad4540480cfc9f55b48690d8758fb11f1d6808ef16b3761f6641d6dc875a421cf3b4608dd1d6a291121f4825b443ecc8d5244f920321f41718905a1f90495d01c5245275a52c887c4ed202202868dd5642b46290d322202314869d63326e8664dd445a95cd9b (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block189 : Impossible (0x1000000000000000000000000000004000000000040000000400008000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0fb3c9e6f8fccf0f99e4f33c9e6783ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 239
    (branch 163
    (branch 249
    (replay 9 10 19 0x1ad081c52cd9f95842d644c3be0d37e9084a302ae620d48ab9bf22e72091ea417d501122a7d8c443ecdbeab0b32205482e8918a41774775f907e48c6593e5dd0202d5d227cc8214d1d68c4df9d314d1f23addd9641996fe91905290a69aa118921965dd3f2904f966e0d2414a2fa81aa80b560c51da2263edbf534224629d67d423e44c9390353475b3694c52c8864481823e1f2b68eb9d45b49d94d8c6054829c91524127d8c59974445487d6d3f2d685acdd27d8c446287c5cca2c667c918a1f1ab17347c2247591f5ae334865948230a2da7cc52ee8cc92160c9f5f5704534c1866d6d3142d44883a891314454648fa778272d69f57042412456b336cc847ca7ad62c26b48aa760d347ccc8cc9612459b7444ec4ed9b7e4dd06a8809924547d07d122628a79991ad276fc9ba7d86483c8ccba27e4dd3ad110405912c24465148a2311012da3bac8c3f06cb243e776291dd12cb221011f2c888088a891315119460d20d8c67d259161267646291612296441f41f4c5446517d49fc7e4eeceb20b724b220d2337d4834fab0702ca229a4ec6443146ea22322445f55ac5b4b0b3660e290d68fcb730fa0d905a9 (by decide +kernel))
    (branch 261
    (replay 9 8 17 0x2da964fcac2206744d6918a72276775188b996b0f91d6e593b22ac3983484404584dd0c71aa27262ada7e511704354244dd22a29a14d5b6413f22445ac9d8eb484f910fa9a112244eb22a30a45501b7e2e64ec75b960e5ae701c6248222a23eb6cb23addd4a43543e4c51ba3ad1106aa024346e91520d14d21b46243ada41b209f93e447c5b45b476ae62db01c320f2a263be19454514b68568c53caa68eb8a5290f922a3146e8eb4459b644704b688c5ab29e1d340622a6d8eb61cc185a8eb18a4060a311f2ca272ba4166d6d2594829f4fcae68083a2768fc8c55347591540486862840e033b4a68eb22a9485688a942063c827e4a124507798e336618eb9053e95a19b1e4c55b424f90486cea9f4913e5910eecea9f4fc9155844045841f501324324eb07d10e7e44898a888568569da0f2a2a56b220fa30676856a2ab0883518cfa7e466de54041e48a8eb315216e441b1fa3d1d647eb6810110153c89b96e8872c50a26a6a732086e8f29f935b2285b4a78f2cb21227583ac32515794fcc8b0cb723063361225b5dd0e89212232ca41614224489d607d445155ce0d95d99 (by decide +kernel))
    (replay 8 7 16 0x2031851910a118a47c77a423323226a8648c89ab48a028a8808c5446331912c21bab98b99613228a82446eae666c2c31ea2a1b92228ab233ac3e3525b47d5910e09a9336b699180c087122454fca02cc9c12c23f280c8ab222d664448ab98eb2270d8948f9051973285990dd18a88cc660c80d9b5b4322b59836a4905d30a2b82584272445c15b41f30191564444c759836a58787c1223ac1aa3741acad244f9644122cc875b2227cc29f50eb72d011910c929a72d012c28a8cc9612414527d59110146277420280c75ad6e89019d172cfab8241a7d5a923106aa9a4547c9f56444551887cbba406e59f5704d49429c87c8a10ad47c7788aa020fa628dd14615a314519d690828c6198a3ec146629de14f744fc9a937414627cd49ba75a220c71291f2488d31463acfab220dd15a3ad3b13b74422ae89212224ec75b967d5c116b22a3ac53c9d8a7a223adf56a5878ce05 (by decide +kernel))))
    (branch 195
    (replay 9 10 17 0x20258629106a3e4ee0b15916d0b5adb14a41405ad10fc0a0ed35474d298343e420335480d291d6b5c6616d4ec5cc8983146e8eb47c89adab5c3e16b1d32e6a68913e40c55b56b0ef0a318a8f8eb57c47d3b4a60b8641aa1ba36c9140488821a1275ad1f3a6a68eb74472e0315f10d09118a8fa9a091314eb83474df54a6296448c50f88c60b43eee9ad2337d45ac9d8b6c3e0ef5b4758b0b9623e44c75a77198c18af9832763ad6d0eb16b72cc187d9134ee334842daa79152e627218a88a7635611f2227756d5ac455cb0455131135b5bf4ecc1a4305c32233744744d6a761da744d68b090d3e5cb0ed1f2ee8eeb0714860e0310d72cfa822a53dcb40440475ada2c2306b99bb0f9f30b6c3e15f3964ecc1a430c8778b6cb3188b9b5b05ab2e08306454768ef5848088ab221132c2768b598a2d680877901226584b9a2af2a4290416d16d87d918345848342026456b16b30675beae9858488adaeec5223143ef29f517329e44c3b41f6a68eb4a45b4f9222c8c1b20be6dc8326454ef8643b48a9291154360d183129835f31834661d616e809293064ec1832443e9de88b2606e9118ccfb1d614f8cc899bf4ec584908a7a22c1c3e10dad714844d6b87c5ac53d3b8cc58490b06fa88f93b111276629199da4541d6c8a5232286c1b028f9816e808eb2524ecc1b264547ccc1c3f0281d6948f96460d905a90a693b64472c94983336b0853d111212c244522bea2424460d6a5f9 (by decide +kernel))
    (replay 9 11 17 0x1157e44560b191242242445f9121222646294830182291d6c8c67029f91a90449da46687cf918ac89118354d0808c5191456031f98cc0d51d6445914560b72c614c88a68c92841423552147c1123ad21192628508d518a3251519137437511774406b5881b963ac6e83e4dd1d611574e1f47c1b982d15102929744dcc067e43141227e61f3e60d1290568d548244920942244f93f2e59f60d55b43e60d05b43164182d029f2375d108190e27ceb0fb1a6fcae61017e4d4810e3a25086495eb99f6069a3e5cd011ba0ad1aa325011ba7dbf23f2d4c3eccabe32274cd494f35a2296444a60d1617e4fb01aced22b0586e8b69b63ac374629018698dd82d0111f18a75a9e1149ba1aa4a4c520d2b5913ec2b462869a1a3ec1a63327dc0a6e86e84fa3e434629d6b9abe1d69043ae0515f23f1483ad5f835a90664fb1d682d011a974c3527e51f53488b5a121222e086a882d20a3e94b22eead60b59d6e89dd191353068d69a91911dd3226a61f30dd32e63a2584d69f69d8b09a907c9111994054f2c2226d49337e40fcac24cd013ec6a51310106aad6324d4a2a35299a9f05b96c981d34070fada106b23198c8c521a63ac664c89f64361f5cdab0e9c3e44da908c489ada11f1ba3edd15ce1f05cdd33728084045347598a2b529372c8c522420c29f6e9a0224246687cf906aba68081aa448eb40488c52c884344cc87c3146ac668f9f2c89110c2ba680c8306be606ec523ac6e6413220f92b4628dd482d487c9f624116d7450118a3ac6e8768c522937427ceb6446e46e5913ec9050d5cdab82d9b (by decide +kernel))))
    (branch 195
    (branch 271
    (replay 9 8 18 0x222a3945704b08dc9611b9514ac9a935a86c86c9dbf2b98775453f20fb535d135a3221f6b090d6e45acc1c161bf4a4c194722a43460c8a9ba3144348a8c91d137462875ac320b522724b2ac8488d5912a38dca8a3a2905290c128a18a8890d036d47744ac836d477e4a2a020dd4e488959159515c11292b2d6ae63721b63ec9d8eb5341f636c75b72a29296442da564a3c067e4514905f97744a30187c8eb202afba21b660c51c569d6dfac22b24827c5b915916d2263ad475859b1f93ea1b63ac53488b7e2db01ba237e66c4547c8568c53acfab06b0822ae894d40480cf90b6c0620d36c75a9a9487cac320b528f8a294d0c89f24345b5612423a27c5016e41f68a87c8dd20235a1f2dc8dcb267d9b61f1482e89f940d5f05b5b9259452ac93aa41466fcac2c184e5913824349651513924319a76120c66e8919bead4a9ef988ccf8ba27e4ac8f98a38eb82cfcac21aa3e43ad611291f2868a68eb252a287cbf2c88fca023827c4ac8f99f90f91da3ace888aab2466fcb56b091990c88a8519b63add11456b436c759ad565f12057948cdf9404404436f8b723e59153dcb (by decide +kernel))
    (replay 9 9 16 0xa29df359cb1d132258416d3e480b8314b26121222e0875ac2fc81ba89a723ead48868b99f5374809130d52025cc4a5113bc7d4938eb47dd30f90f91da4a5132021aa3527681ad010ed2424048951474cc8a527786a8ed1d68f8325f13526450d1913760322b1115142025b5d138314851c8a90114740d131152525b4ef0909111b916b1d6faa02704c8c528fba6203191835452da4ed7311111f8ac51c8a51f80cb9ac2c9be61da0449f29ca2643444c759734046a4775c13745b4f88535013ea888e5b821da40488b52778e0991183584704b0ada4a27044a5910e0ada4628f5e541b20be638264410123e7c91174d20ac2fcb270d8c18eb1b928a18eac9a91d6b58e0c3612790d5ccef72c6e43ec75915206898e89cb0f9192445b95cc15a3ad9b48218648256920b263adb94620d51bab5a1b1d6fa8dc8ac8dc9618a59b80c564909112411d6f884e4ed2224a4904f91d6c8c1a8f8406b69734041b92249495966c6e488849d1522306ba61016e5737446e4acbe23966e4e98e9911514acb82173744515b9584ef08a4ef48301877bea1d60c23b4ef2524460d6a5f38cc64c4543e54703091e8096144c1aac890116d45418464a8e32660d113bc0db44c7dbe62c2fc88a961352758b68b5890911202c2ba21010c174435486be2c29ad5641f63266d9131d6af8b68dd3ba3ad6b13922227227319c9e9d86e42da568dd4ed21222a28a290d565c11f328a445a90905dd3ea3262b22259b30718be624593e1b5860347e0b (by decide +kernel)))
    (branch 163
    (branch 201
    (replay 9 10 17 0x21b1baa791f21b1d13228f9610c8c3670491506b32a7bea1d63e43b4a114f28a6e8444dd47c4050689461b396e8bea0ed64428a7c82b4f922adcb821da3bd6114f22672c6e5c1405e58140ed47e292222263a67791f08983408f9126a8dd404404834ef0fa945354514ed41a8fa531486ea22c88f29d1029b02a02e88584814b0c63199dd3e62906aa021de6ea22e08144c827cb221d13e4a1191115285210eb121053ca18cd0d83264187de527527d8c432651744ed585131c10649da3ad6108c4f924591434091142769453e42b52919222a909110f2814318c0ae89da4363cb19beab09de113744b0856a8a53c5152c961119cb2e88b094f2e71890689d57323353c9d49d61b44dd1161796413b4584b994f22a6488a8910fa2752c2489da0892b464a8a53cdb0c91452b40b5905d1192449d680b723ea202445188509012232890dbeae883ac184ed48488844b22482482a7a0306b32f989152122238228a80ae614533244844a420ad1baa786ea3e434f9222c8843f3ab724441f24463f72c4533ac36105b72f9a1b91466472c9d87687691275b721d63728091174e57585f9 (by decide +kernel))
    (replay 9 9 17 0xd52224a466cfa9917c453c5cca28e0beac88e5b370f8514fab8228a3ac584869011d6a7b97198d48c29cb10d28b069f54e40ed53c75b22372c29f586c28480880991354888c8a5228af8c0620d4e4dc88a9f9482d486e475a9aa290d90da2afa8c891121a3ea454ef088bba7d4dd1cb4048c4d48d4c8a7d51f6643bc5b46e8dc9292b51f03554d1ba7d8ef10344c758b699123ea29155cc6e56166e1f1dd3ea1011126a8f9222c884827cb22404b08a29011de88b7210fba28c6051912424442d73ba0306b323ea14244c5150d1bab98fa9de3a280c759f547d9b0a7a7672cb98a6c52482dc9110ed2230685843743ea227789dd2cad64454f7d5a98cdf30706037cc7d44447ca8980e1b16128a1d719b961d64549dcfa92ca411d6afa02444b0906a1b20d5ac705030914ad21a9d8eb2d6121202445f387c64a2a5341923e48aa26466778eb064a2a3ad0172c8cc96544cc6faa9ecc848480a1b2230684a56d121222a2c06c28a286a92904065922599222b696166e0b (by decide +kernel)))
    (replay 0 2 0 0x0 (by decide +kernel))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block3 : Impossible (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186) ||| (1 <<< 135), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155)) :=
  (branch 191
    (block80)
    (branch 211
    (branch 269
    (branch 288
    (branch 136
    (replay 7 6 13 0x7748c45b53abbb0183bc6ea4e14d3146ea76199374eb08a98a2766eac20c9404325150f922a40c454c9314774d69baa7bf20b5c06406c98eb47c5b4779010b690e29a4898a4060914e53b3741ba3bd3b1f42026e9d6b98c990122a07d36c8198a3bc406db9e741674c3bc9d8fc9f6c99152066e81d48a9ba75a9ee88b694f20211f1150dca2a489f6b694f31418a35464ada3223bd3b1d60c53254f1f60d (by decide +kernel))
    (replay 9 8 17 0x774372f88f89e728aeec064564c6eea311f18f5e51e52058ad1eb5249e0d4973405938ac326456b9a02d682774fe8f89dd3fa3e53cad11f29e62ada3744ed295848ad27b22ee831573322586317e47e49d8939031034169da8e127c067c5059f9206a38dba0b3f29d87d93b1f940d5f44c3962033b46e8eb3ce6fd73173101127c06508c51d69491557c4b33f927cea4eb31a8e898dc89486ea723f280ae67dbbe4fe98cf3840650b3698d471476ac80cf89f92be2035ad4716b20b29a9399322a508cda064ee15a94a76e982bc7598a3be7c44e5ab13979c44c6dcc9a76df9da41681498de73f29487c4fc95e3e279cfca4e192122628628c91f4eb405733bc45702843e9cba66ddf11731df64c3265ae4f74df922b2d68c531bce4624ea4ae32735abe4ee2da6a4cccd6b5c3e3266a5448b69f1a364f80d1f115c0a3a6272645cb7c4417278405394531e86ac6ddf14047c8f8a63a259180c64c3973aa6382ce9bf247a95d31bcea7ba211f0a1454c2be21851df3ceb994f306dc8c99837e47e43265cca79839dd2ba7f79c22ab98b99930c99b6508c997379ce598353cc9665013521b720664cf3a3e1933b437e7c4e5a9ea69f92771271d73fbce396534664dcb267e453ca3bce6a8a69e76a5010508eb0a134c819b753c8f8df8dfcfe23e3bcfc90174c9ddb75b47e5a905cc89abe406b593b16d276db9d3a340fb16e355933a7469b747c9110f94fa345b4d494f1a947e7716d19347ce99a99fde73e44eeef9d33960568ef10331474d131d6afd1b018e991f77495c3e51f79d296460d (by decide +kernel)))
    (branch 276
    (replay 9 8 17 0x10fba67e41d60ad644ef3f2e9bea21f74d0187798729e445cb3be6dc49e1ba88bf2c98d6874e4f77c6b515b6e1011df93dd164c2c2ef866ddf315115b464c322d599309dba6db81f4c54456d7d60525127743e456382d6ccf228d681b627cc544c2e66da3e1b751cfb1decdcc64fb18816d1293ac88b227e44ecb991f0c51ba1f5116a64599c51c66c6dae64eca7cc6fa8276c28b9a9f319a98f5e716d16d2b23723ecfc87ca5237264c4d698ddf3f2d59dab08355390b99ba122568c98c3b5672ca11934ec818c50b09da315b73a67cb82898b6864ced5842846a882e7d1aa7cb8209cb822da7e5613b458482cc99d37041dae09227c95a4443b474cfcac2444dd088ada3acc553c484ac83f2c98fc90344ced0d515a314eb0518ed2843f26d8eb2b46acdb9930fb79cd518a7cac218a37511076a4240a4a2f39f244440ac984e5931d640c88ad61aa3a26e8489f20912b46e8c53ac88b6e4ee4fb338909115ade78cdc147ddd06a8f3a8b018fa99b794206db844c75a020ea628818dba3e6e8ed66dd1053d85584c907798a324122e88e8a9e7e4dd10112275a220dd53c1baa7a263bc1baa79421de2036dc6dde721f47a3f327ba6a7a0221f3bae9a0323179c1226eb6e8fab2f8918a053ea77440446293d85044c80c9e3bd933cefaac2fc8405597c4326fc87c921202fab521216e48c4795dd3e5c120314d7e4405a944583 (by decide +kernel))
    (replay 8 8 17 0x11332610153c6d9131e747ca38eb5cc39636d4f0349ba22a3e9d688ba22263e21e7315115b60d2031f18348358356474506866cc1a4232475bea07d3ea628e89f537475a22d4ca3028d49913ca0ef74c454455bf199352c1a9efa8dca0d2337447444048cceb0dd445a91d104ecef1d63ea22b6beb0290183969c8eb5cc74cb98b9b96a79e50c2a9e050d1a4554f306ccc062e637ea7983406acc7a2b245480cc1c6306919c0a4628f42da44d9906aa263365cd0156488c1ae7be32c8c9864c3751f29e88bba1df33660e6b09d98a1d6809a91010db39662a9e88c1a35661c584ef0645d33ba7c96147c6acc1860e6b74ce5a9e79c2c27791f0db276202374eb53d117d47d62b023ec998379c585f59ae31088bea8c48c689915f9 (by decide +kernel))))
    (block106))
    (branch 219
    (branch 167
    (branch 181
    (branch 281
    (replay 8 6 17 0x1730ac94237e18aa3ae7028080a8eccae7028d5ab2f98202ccae6202ac8b98d58ed5650cc9ef3a297444623ca2e680c32cc84059921aacb96202314794405991e5486192594820876aca383ed9379cf2c6302b721da0ed285150b6a425686652131419986466605485148ccab26ebba0515f38c5b907c8d51da72e0512128e72cc508164f744814dca8e6fce5a02cc835521121315dd1d1101666410890c98c995e6aa02142868c58a60d0cca02115744ee9ba315112051208815211227595b0c87447ca412b43acc583418adc83e4ad48215e3acc5835f310c9da90486920a192b421cc572c37462a22d48615d11998646660d14720d6fdb91992223326ebba202332101664a13b46086198a27237e60a1ae58cca3d43245327bce03b4a13bc72d01664199284ed79c66493de73748f50d565f1 (by decide +kernel))
    (replay 9 8 18 0x19974c332455d36e46e4142768c51bacc9c177420215aa3b32e5851ceec16382745d312cc568c414d405ab1016fc202dfc6286ddf1c1774404d4a1b1ba14630cc5445933970290d8dc886e597444551fb5247e46322b3305bea0d4ca2faa2b16d2053bae086acfac1686dd10faa4582d0db33188664888fa9dd2230dba31e8dc9590df982484242ee98acc86fe3112bc620899d659744944dfb32808808c54442024b250ba215a7c81d6b6a59744c5222d4c1af986e61b0f2b72462e8c1647af98508c57747748663f436e583a715c8a8fdf5077ce98b9a7786dd120b1bf7ccfa9cb6650111518ad4c1a1de192808455d13ea6e8e88c90eeba27d4dd3151190414772c375d366482df3106b323ea101222a3b0a18a56488c1b279cb088b0a72e4186df10ed1f220b436ccada46286848450b32332b698a2b220b2b25ce19173775993743270c8b9c626e41cb3725ce1922b115ae727c1b28a3d665011990fb315111f54561da5647c91120b251315998c433318840599222316193eb228b993b18a44515922bea1990dfb261da404759f2568d55b41993266aa023a2332509da4467516d0c30911824f9119d4c58664f704462cc88c599375f107c8ed7046e46e60d1bf3970d81d6dcc5647b0d893e8d22b5cd0dc1acca0221b8c46ebe20fa314664f89ba88c82f38834b68e88dfb721130682bcfaba2b6b26808e88b69851aa44803ec363edd164d01244564a13b45b40fa3add11d12450114744428e28e614888f91d6f99d374420227276ba23ac888f90d593de73bae09f10d59da3e488b52628ac9a93746fcf39f143629 (by decide +kernel)))
    (branch 229
    (replay 8 8 17 0x30aa28745f1434ac88995922ab09a9048475a8e22a2423e43acc9222a39de07c9f52dc75a8e80ae6cc80a17c451c7598a1f63ad154ec7c91180c818769151f23ac206444759aa0d5244f951d7364474c8c482e19048488a8e79c79d01664d48f3b2232244480c8306a298fc904584584ef20d405990eb6a47d4df920bcec8c36c9880a410479f6664c88ef7cc0818b09da7d83b4af2e640cef1e52b280844d612b24050d8c4199484c88cca02444fb0cca026a50d835f36fc835d31d337ef886ae313e24446fd730b087db22664d4abe768eb173565e71d118a1033b5617743bc0ed64caf0af2027c50321940ab99b6088901664354888f9645733ec324354868c52bceb51e33 (by decide +kernel))
    (replay 9 9 19 0x1993521930793ae0d1a9325bf07d8eb203068df8fb0c118a759f24443ce66436c6fcb708f444eb86c66415a7c9113ac64c16b98482482c8c1af98432089a02cc87cb2306b7f2c8445d19043e43e4d50d51d662a4135a382645bf8a603101905c36d5bea7c50322b1a9022715985404834d582c3270d8c58f5d10c53ea889f1964704b08e8a227c4835a99043e464c435a91ab222b090cb828088999335a629f18a441a445a98cdd357c0f930a664665153ec354629993ad7322b22b7d5cf04048a9f63acdfae71988cc9060d24179486df5404482f99de23336c8988a9dee99209f51da199113354f91da8fbce0b74046288a8c53bceb0ef096605404834585e53b4db1f60b7199325011912021138ad05920c365b9da25174520920bca8a9d6dfb2651db911f22a1cf6acc98d5ac276864d610dc88ab32b99cf326b69f61d145466486c47c8ac16e888a864b32b6a42332332b682be3ae2b5b52089456d4830d8355938a5c1105b32905148c98c9c52e89227c88c60b16d90464c64cf98a5612b411539e7d9475b42da909613acc5082d73103445990b9b32ac8e89112b218b14ac27c4dd057d0d97340a28e1aa1aa7ca3e3160d665210ed0b9b326eab21aa3142e6e8903375110c9c0a37320851d938a5613e319bba1613e46491112122207c9da7db23068ee9bf0c5444945d3128b3274de78ac482ee920ba607cb224460d6fc1aa43476b7e7d4e89210faa8eb0862a22f3c3643221a33276c1a4449062b0ed1912c26a9118a41daf3c7b0185b4779da2060ae759f53143ec868c88dd745150912220911d662b3240a9051551c77c044a3e3165995d992c2ee8a39991994828aba608a9f63bc1f2769151bac8c061da40a7d51506a874ca11f6cca2a3bd6d044b324344368fb2306b26dfc1637e1996fcd687c488b3306918a5947aacc061739ac51c665d38adf573d3b (by decide +kernel))))
    (block132))
    (branch 243
    (block160)
    (branch 231
    (replay 9 8 17 0x1d30c890d36c758fb0cca4180d068e09017e5ad6ac564fc848afcb268f9d34ec614cca4132622677d20ba624180d058e0a0d352904614d4a41405d36b4614ccbbab589087e5992413f2efc322b26a474d9920b7e5ad1991f9645dd21b3a69dae637282c70453c9149dac240720b330cb0640a7c4904f888c4f8ab2482cca27069e51e5241835a966c456f9906857c9dceefcc361f917330720a02173515c16b41d3314f8ada1de5b4f8ab23727e56166c6e4fc8dc85357387e4147a3a65cc37e66d61964fc8a6c830c888c1ad4b0e30648acca1f1e51f96e47e4b99117d6331112c3018b099113ebea8c5c12031f57e511080a23068584c919b445f110fc063f20fb1d688c1a0b0ccf20a594a2445f521f22222306b3719b7248a2056e641456835a97cc80cfc8664d49f96b429e889f90ef80c584c8999406444eb6e4644905a9332332644905a92c28ab3640622306920a454a223e53d117e5939de1b10c9f964432290453cb6a22ee91891143222253486d937e44060d6fd991012c2d691887e5933330cb823f229a35a9491186506b5228a322405871912227e4f8b363a6cc8cc9a91737e5151612022028a87d961616032031f920d1917767786c9148cc8c49d641514905a981429e88c1af9b261912c218a834d4a1a489113adb9106b322c2d68ccb823228cd0f89d88091121a306629d666e7f2414b22c2436517cdb97d63f0835014448656132270466da9122a317e45cd1985b561115406038647e506a03905b91613824fac888cd288eb6ac58475b3688896633183191222cdc7e2c2436516e5f577c644336f2b32231259864faa45795611011b93827c58524558418ac29011ba3bc75c0a25240a8659b372c8a8a1dd35ab08df9ad2331d32023163da452c922d12cc90fa3f1454b319b72a789151ea331d70c84a5150dd18a75c0ad4948a590c1b8264466da9815df48547 (by decide +kernel))
    (block189))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1.H1 := by
  intro w first last support red154 red230  color1 color2 color3 color4
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 ∨ i.val = 154 ∨ i.val = 230 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq | eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
      · simpa [show x = 154 from eq] using red154
      · simpa [show x = 230 from eq] using red230
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩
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
  have hv1 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210)) := ⟨hv.1, set_color hv.2 color1⟩
  have hv2 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210)) := ⟨set_color hv1.1 color2, hv1.2⟩
  have hv3 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155)) := ⟨hv2.1, set_color hv2.2 color3⟩
  have hv4 : Valid w 0 (0x1000000000000000000000000000004000000000000000000400000000000000000000000000000000000001 ||| (1 <<< 186) ||| (1 <<< 135), 0x799e0f33c1e6783ccf0799e0f33c1e6783ccf0799e4f33c1e6783ccf0799e0f33c1e6783ccf0799e0f33c0 ||| (1 <<< 210) ||| (1 <<< 155)) := ⟨set_color hv3.1 color4, hv3.2⟩
  exact block3 w avoid hv4

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H1_R1_H3_R1.H1 := OMA.Green14Packed52286.checked
