import OMAReductions.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1

-- Credit: @n1stal (PR #175617)
-- Adapted to check this branch separately.
/-!
# Physical reflection class 4 on the 349-site board 52286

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
private theorem block2140 : Impossible (0x1000000000000000000000000000000000000000004010000001000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 210
    (branch 98
    (branch 136
    (replay 6 7 10 0x15e7d42bc9f0c715e30827c27d4d16b13660cf931c19b53c9b89db0e2764cc53c99936af98efa8e88ed0ed266fa95e3821d366cc19032bc744744e5c0a0dd53c396b5a3e39629ecd8e9ad657bead48fb30475 (by decide +kernel))
    (branch 115
    (replay 9 7 15 0xa117329e23e44c6ad731e71ab77d836a43a29c84e5d113b0c32be998d593b64c4e58377da901e98630e60c768f635664c66d033064db825a9122721da3ce73df515f39e6a43ac638fab9ea7a9a949611a92c23b5b71ab0c71033a6a685093715f6a5752c2cd844c7e503276c383d98e3ada70744a696174d4f1c113327644c50ba2af8835c13f2d393764c53ce98c91d11c118efaa72c1bbe30e14f60de716126e3369489c89c94f4a58373c3b5b71d311313947c9b8e9a9ecd8e98f39068ed6ad5f26ec9831c4e4e7b82a7875a3e4dd8377c9b1e429e12915f7d453d4d795736ac53c5358714f2d6356af8a79734edf574c6ac61c4e59b79c66c57dab7d5a91d335635674c6ad7326e2e61d6e9a9e1134e4a793718774c61cb09a979c7966c3ac9d89dbce2e627640d4f13b44c9bb56d3bbe29e30e79dc11ab19b79da91d13ea12929b06b823a2336f3b52e782024e4b08a6b824785cd4d3825847966c41acd9f56a5df4cc3ea272a7b8214f705cf1ab42e252f389cb6ed48e08d48a78fba666a53926efabbec195e3821da27666d4f2d63ac2a942224202d5844dab3a69d8e9ad610377ce9876880bce74d731133a6a7b363ecaf08927c44c8196b20d15f8143a681bbe1da3ede766c5ccd58afa511d353d9b2d6fab5214222412983461df574c7d5e77041d3835c173c6ace983b5ab1011d37060d1d37e5a70d59da4dc7d4915d353d9b77c74c74c74ddf12979e0d0e99e753c53c89abe945f56a43564493ec983b45acc394f7d461c74d4f13929ee78e99cf64e0d704326fa89d8af18729e8184e54f3ac44c53d031d64dd93835df1d11ab25185e0d0898eb4a2fac0a40a7d5e711323edb88988994f40c29e9d95e0af53ceb77da960cc1 (by decide +kernel))
    (replay 9 9 18 0x1290ed6ac3e5c10f906acf9704ed815998c41da1da94b821f24ec112252e09dad38768f972dcd8644b21e4751922e64ec73d6b0ef61c2d461c7d98eaf87d863abe0c73756b1a961d1f26e7c81e4c198e1467786398327c2d4648fb1030c727c4db3611e31c186ad9ab2762e680cd4ad65189b61cc1a3e0c31363ca6e768648c38c3b567c8c39a90e0ae62064cd8726eef84a40ea818eb69d731f6352c387ca6ed58ef928b52c19da57ba21271274ec1da9d98331c2d66e91f0d49c179cdb9cf53d295cc3061c13753b31c3b4778dd4a58707695e2d45cc3c83b4b50f2ef98e1ba1da3ca52102b8294942af84a4c19429bbea30e10177c79c8fb52af8af9a90a330e80ae641a7dc69ce79872beb98af9873eed49f61f63065ccd48b99a93ed5f0d4a76c39f21ab61c53cef8b5356b981e5a93eced0778649df3a643274da947d870ef064b9a35672c64bbe3ead4a3e432814faa26af8508a795f6a4fb66444c3a20a127c80b826a55f40c40450880abe1920c71d42a942352c39deb987343a250a9ee5831d730af0ed2854f70457da93ec0c3a02e89422be1cf3ee63ae60aa1e4fb70430e3ecafc1a3ce61cfbc322e67ddf56a51f4a54d0818ef08f8aa64a9a23e53c9b8e5b0e25213740dd357df50a30a347c9b89d89dae6276d593326e579dab0813653d017442be5cda98343ce36e79dc11b76a55f0ef23e4ec4ed7361c9b8142af9870450fab9a02a7bea0b98d5b0f0e880c0ae8881844d5f6a4cd8a799b09f18eafa030685acc193b61c29e8193b12744d5f11f060ce998e8090353c60c9db0eb98cd8e0b069bbea14266c4f866c4fc1ad49f63a85089c95e142439a90891421de4385ccc1b8218353c66528ae6fa961352578ea30e23ecd89b1731731d466cc19876a4af14f1de5093709b3527dba23521a949c3ec3ec899376ac3ed832bca127ced07dba22be3eda93e4c1 (by decide +kernel))))
    (branch 96
    (branch 58
    (replay 9 7 16 0x444768202e09ba05abced49f6794226584a78ef61c44493ae624e53cb084fb527d8f2a6e768808d4864cfb30eb084ecef1a947cf29275cc9b9db28c3a0b53a62c218779d1f17353c9b9df3b5d10b984dd733b437eb98c19d32e6a6a3e0fb14276ac21d353466d61375c10b51830ef24ecd9ba9149bbbf029229f918709b9da37573815e58c40cd86e96b29a49cfbabe80cb28c5d13f22026665108f9270ed66c2d6fb9d361c2266eabe22222676a6e3a615f49e1b0a6a4e61c9b95f7dcfb9642766e8c389da4e7d8899373b6516a416a3a67d9370ed0a11122d4b58fba9a8fcfa1371f676911173536058c47e6450cc8a126e76ca23521db34857dbf29acc8c9a6e37e57c9b8dfb331892281d69b9736fe314a42263ec9db0e3a6cd875934a313ed83173534888c18fb1869bc0a1998c4945a90ccc626a6055acdd7060d073cfb8eb29ab983bc75ba69d87051f1c13756b8143b4a794d0dd5ae69053c53c8fad6d49ba888a79730b9a9a16aba8fb9d30ed79d6b47c2bec1874d5f64c64d9b0e9b7eb98e98ccb6e79d6b3746fcd59871ab18779d4f0af94f3eed585d5296fd733a6f2c6223e45476ac213b454888a787593b5cced0ed586510eb0619d70283a66fd733acd5c62444226d49611d1307348584b9b7e60cd58898c4ed161161286514ddf5 (by decide +kernel))
    (branch 68
    (replay 9 7 17 0x2313ea1ba325151d11297048148ab521de6496a1735ac5ac535d3306a791f11f2025a918830e89b562d653cc3ba637e74d937444ecb598321d64da93828a9ce047cc392726edfb3279430640cb529a3cec981cec98cdae66e8b56643ea6e88f96ab0b83188206a79131e7127226d59dec3844c9d9de16a93ae627218644dab3065ac44d3b13b2d6d489d8dd66c1b631c9396ab9a3e14f2e620644cb9a9acd830eb9b7e39e29edb9876ac834c3a3e2e63828fbce38279c61c705e747c53c619136acb9a9ab588999b23118e6fd731731731bf44c6361c30e47cc316b3bc61d136ad3b16b1c11c15cdbf20d1e58c5ab20d106c16df9069e56ad3b3f2c98a7844e0d47c1c14ed1311379c3823cf01c1a8fad60f2c626191f16b2767784f85a8c689b5641a24e3cb2c89d89398636e052d5731c1089c1a7e53b2e63ca835e7118bcad5b26d38e0b06878a791f0cd8c3a766a5136ac44c44da95ac2063adbf118a72535ab5cc70583077a316acd48584ef7046ac3bdbf5cc1c14ec93b7e60c21b18c9389f462f2b566a51364ce70af20541a2765acc998313f349136a537744ed (by decide +kernel))
    (replay 9 8 16 0x6a43ce43d371f513b24e0af3ec8f93b39c27c79ce598335657a6ee8b5276831c509da0ed284e7404b510113920211f29e808c92847056109d9de47c9bb522c25ce053b4404202f29df352769151111a75ce051d114d4043b4949df3a6b0bf31e8fc9e509b9da26e585bf66423e6fced12979460cb9880a9b02b831889484e5994546650109da2ad483064da7229ad490109b09b2bc6a54d4a41e494a2ae0c1a30657c4ed151a92e660c53cb9a767683b5ab19b462352b5a3e1a95acd5a9acc8508e09ab6a5370df90164c6dd6b1156a416b1896b705291151dab0bea6e8e0857ba24045ace99933561e53a67e5938c4b0918b82879a91a97d447a9488aa026d86e99216a1873745347d9c160c404202e8880beaef96114f6a4405c11d338243ad49f6c9a521f574c2e65ac8fac2db8e896177ce0829e47c7db065ac8759374453c9d96b7d5a9454e71189421396fd0689b96b7d5c11372022766484dc9b08c4b9ad660d0f19213b5cce726e19239cc19f657a72e88fc9f52023243ed395847d43bc1878156b30687861d6b47c7d860d4f2d673937745a93b47d (by decide +kernel))))
    (branch 90
    (replay 9 9 18 0x36c74cf28fab821f5704e8bbe7384627cc1a41a32640ac1c62ef8639870ef97331d0110139c0c756dc10879df835011ced3b3221e462462e09f63ca6a48c5df05cd337d5c139d293748350c95f3066a411f19957cc71a92bc77ce73064786fc66464ddf57cc198e35673c3566fd93306ef9ce4da0208786ace7986af93729e46277a0646218640d293068f841a1b70cb4e1b6e58e79e75accda0630e252f3918b560ef61cf38938ef6ace7ab6618c3a661bac195e3564a42e6f38b9918986d583be73dab8349bb26d398339dc1047a4e34e60c4ec6acf398660c8f43c21e5ccc391e4ecef26e33661c18636d8772c36c8c461d2723124e61dab0f29cd8643ceb5a1b1e53bed5c6287986d393b3068f84ec53da743c1bad582b66191e77b0e0479dee5823cef69c9d8779b61de4ec3bdcb1b70cae610356c6a5ab4dcc195e08f5cc5cc9d9de1b660c99a3e4dce7744893b413b3741de8181b641674436e1972d8728d1f11e1031e743dc1077b0edf83bd8774411319b40d8726e30e4dd338c41de36c99ae613926722b0e4de1972caf0745737944e5c139c891871ce1df39d3b284ed12915f3968a89d9dafaac21da1832e62c26491e778734d49da1f4fb1f73ea1f63bdd3094961352252b99da1f460cc9973225c106aced6a4226c1844e0d64c745730a14cdc177ce70c19a947c43c76ae65846ac61c74c6ada939d330c38f9a1e0f9a1e44b36e69d31332266ada947d990d49da1dab08fa934c1ae08878e71da5842b6d398320566dc18c5df01738650f704d48d49ce8985cdc11136a51f1cd35243248b06843df78c5c13ed293754d (by decide +kernel))
    (replay 9 10 16 0xe68d59831ceef8758e715ee09a908f1ce734d4873a3177d9922213b1d430e7d49b8ea57ac2050ca26a4e89da13b1ce284a303bd1fb9634e0fa61ca7b96e6c321871d5d13ea57ac2648b09371371d4139115150aa1e53820d5c6287bbe6a4333189f54e5291291297d53709da1e276e89f91bf276faac23a94629a4040aa88a2a382664665f50999189f54a5c112ca1d744fab5221d40ae88745ab40b18bbe6654d0efc0a7d56120d0d4b065cccc8e0b0e09f4cddf8146a42c26a414c57ccd936ef93e99bea888ea6385094d1995d46646654d0555d4a30154a3744faac2648508d3c626a44548c529704e88e8894b82462705df352fa8e99990fba52e083b460ccda66e08745830e0b0699c62ef89650eba225943ae8c324b2945f56a54d0a68808ed744551d126efa874c9b94f2e630e5ccc193777e1d1df3cb1885ccccbca0aae09a9864fc8cc9377d4755d48c43b4a6861d5b1c179c61dd318777e1d7443eee988a9d333279dcd0ed706193f23363cedf89491574df558422a2a8b09a904fa66ef89d96b33635230e66ddf4cdf51d5112bcdd (by decide +kernel)))))
    (branch 98
    (branch 212
    (replay 9 8 15 0x2191b71a753c4e42d68fa2258587774f884a5e7060d033564f8c92523565845fcc39b73ce949da0c22751186474c9399b0c961c192c3bbe79c35660ced2be43239624e4328fb36f3b3211f60c47ddf39e0c744c758fb0ed1b73be61a3ef3b4e0c77444ea220ef61c3ed7f2be3be7cc3b4618eb6dd1f3ce94b9a0c91daaf89996b66c325871cf3ce2d661c8fb6e739df7c60d5d43b48a83a8f91cb0dd744ed4e427c3a88a8c22751115f30e66c66c3749f07d13627cfb4447c866dd13b4ee82844f9da4463d30407961ddd0e88f2769110af8f3b4e66c79c44c5784f8af4cc75bbec1c1a36f1e827c57b0eee98273c0a0b0b068f8d593b306276cc88899316b22218e4463d6dd2953c2520ed4e5b760c864445f13ce22302b96bf89d96b099b3247a4a5ab0c725277c889cb85d4f66c7c43bdd30a6861a724451f77456ca7887ddf47c49c77ba60c34452966c4a447c77ac223e26677bbec189c911040d117052914f23ecc8639149f747ddf4ed870939b64a447c3e5ab047c7793e768396db9da89be2cc8baa050793a677e2958440c29e3ce8a53331c6ace9b0e808f91da60826cc718707914263a02252618ee828d1f3066ae053e418ef89da9c86089d11f34c47caf1872c2778818f39b747c6ace99de63834d1f1de36e1ab21cef31dcb4455f15f2fe3563a6c3a170bfb5664c2c2a7894afec1bcee08cd8d589ca7635674c3049c84ea22585335ad871751ab4e5830c3a26336f3841a9cbcec1afe2fe44c6091106096127233688cb2a25e74521ab57cb598315f16b2be7788993e99c2ec9bbe35674c61c276c39820f230d3960c0f213e6089d222afa6611377c3bcafba62be5fc9c877ac2c186089d3a60f22264f89d77d335adb739df5 (by decide +kernel))
    (branch 204
    (branch 115
    (replay 6 7 12 0x3ba29ea69112843b4819871923ba74466dd33ca3a60ef26e3db56fa93316a11f2661dd5cc9d95f6adf53b422a4a4998768cd97f26e4ec26c3dabefab565a87a9c9120faa024e87d1ab224c1 (by decide +kernel))
    (branch 211
    (replay 8 8 18 0x3241d410e2bcb53e40f63250310327c5a80dd1ed1f33681866d1f26e7585aa7607b40c4dceb276d595b2bced224794e6815e3da9eee84ddab0ab02929129454a1075192137224509dab0827c7c93b22436c57c948af8aa4f8ed2847c43b59b1d4734b089d9037c4c95344047c8448a13b44a25d60d0a1774404b982d57319b2e6509da1422bc4f9f63e6051d4c103087d07754f1f6814552849f0579da093ae70299b3747544445440c40cef0c910357c9b98747c34c3750326e4f906a052d427656c7c43763116ad59da41a3e2f28ea579120f947c9b86ea5241a8c42b6ee9298743acc395b814752843e43a84dc8914276ac235674c73cefab6089734f8a3e53c43a22702bbe3cee687d9137c55f0c961d4d0774e6a054e4a1444c3 (by decide +kernel))
    (replay 9 8 16 0x9f64d370e793e1f6bfa4e206142ba9116dd7330e5343b4888769114dc3b4445371111115cc81a9edbbba0ea4e40ef705f50ea888f898707db56bf8c386e8c96dd1f0f919235630e3bdd30d59da23e3a8c97c5f553d4d66c4a464815e7796132464cb514f2c2509da3267d423e3bcc91429c88fa9ac38cd89496161c0a131c94a9ec981f54f06398727c753042d6305028ea0c140a3aa52bf9f61f12242242fe3a94260a6e0551393ea439423364dc47cbf857a6efa8cd97330e5fe051d51172c10e127814755fc29e47c29e509da23e3bcb0992dbae61829b87d90108aa2253436d3928447ca69922d5874ec3241da40a7c8818db40a5a912e08f29cd40a3ce815f51291f2ee94213b23eee8ee8751dafaac21924a428464a3e36e3ba79d031034a5c11e71dd7047051f77d4d0b9a023e4224509da1e583483522bea142ee81f23b4a16dcbfc0a3a982219734e89dd3ea4e43a81848348a860bea3ba23e4cdf531c3d10cbea8145527c704e6a7250a220b514276901081a9a648750a6831c9b912284ed22299bbef880f979d750f3aea2ea53488b970cb9a0f99e77360d0751924061d7442847360d26e26e2ea8fb6eee823d4d07544428c28c3a86393727c893b5f10a116a13b1429c87c982534404184a13b428511734f88938648a13ac778c70a14dc22a7796aef81d4c11dabfc0a0ea22a648939373e4112f89da0ed1f2eeac202256b9643e60543a2023e63d744c179414f5fd4d1270f91da9b85fcdba3e3bc9b9429c84dc38281a9e39e769420c753cef4440638ef5ac750c726e4f9da1de88be21420ea284c1405f56ad5f (by decide +kernel))))
    (replay 7 9 11 0x768f90ed2729d822276a9e4ec3b4888769114ed87099ae63e43ec77a764455f0a79f230e18eaf9dab085086093e03049f3b461bea88a6ec98ee9f527614d6ac3e25842853760df5060a6e53c5849bbbeeeb267390e8c3c0a5845cc47ddd3e453c9d85086093e9b89d86189f4dd613b44e43a3028ea8886aced0ed86461cf3bba0f3c3aee876c327e59339da7 (by decide +kernel))))
    (branch 90
    (replay 9 9 17 0x9c86eac226e6acb98808e5afe818225870579bab0a72d38d58875ab3ea9b9730bf8eea1e448a13eab0b267685ccfa88fbba6e8b99ab534f90ed3ea1834e447c87bba535a70d59de44c39e44dab4dc43ae89f13f27d876a663ea80b26738744f8b0e3ea2517442e66ac7c8b99b648a73bba7d56161e0509c88f9ab27693937137875d13e2704835cb1cd1da4a54d0ed0ed8f528820664d613b453460c77d33202c99cee0bea47a43a29b0cb8218760c4cd5f0ed4dc6fd6122927626ed59f177df5375756a415f1128f83baa78eea0557c23ce79a91ab794734b9ba69d9428a9f211509d9bf4543ca9db26878f29a92fe2fe6a5934dca13b447c70451899993139266b99031a735618734e21ed5a72f29861d16ad3b23c1331376ade564ca13b45cc6aca1064df137e6ad5f06191ec38608d391eb98a13b461cdb454ef03b5ab57cd397f2d61ab3b43ca6a4ed4cd9319b1a72e615ecd85ccc757cc3821e36c23dab39eafae661ddd3e423e4dc77869cc39ab5cc99c0a26e61c998fb0af6ac9b1a48143364cdf11f16ade5224ed4e435223e448c3861cad9732bda708957c8f4e51514d057c1a284f285cc5ccfb2bc8f9da9ca526e815b057b56a7b366ec1a72c1870c9bf173814734865e540ad5abe30e326af8b998720516b1cd6ac5ccd5ab657b4e0f2a0639ad58e098e186f891eafa7276829e356afbcac9876a72948f28ed1bf1dac3a7680899877c3edf166d4d031cdb1466e933252099899b56afbea808d589b099866cbf93b2befab56f291276a7216b61c3367d5bf356af8fa8fab9e16b775d35cc73cdf9d34ec7d47d5cf19b0ef6fd874cd1509b1372841de15f3bd39794891e5139374382f29f6948af87d9d34ec5343ed3b7e515085df537eaf86ad5f2ea948f2a7680857c57c9f0f2abe30c7954f66cdd0d5bca5349d9de089bea356f2abe3ca9da0220d5d40c18359b794fb4cd9339d99 (by decide +kernel))
    (branch 138
    (replay 9 10 19 0x1611ab336585990d398343c7389f09f1ce7d5616a469cc1844c3eae791f3be9db7e1cd3bea69616ac23c9f66447cfab52618445871bf3ba7d44cce75840ed7353b69c774fa81864ea22073ae6ee9f5586051d119b30e60cb0beabab522220c33a60e9beacd863abe99a2218631c73826666caf1b73a63a6cd9bf31c74ce78c5294e4a1664dd0c3b4e3564cd5f08fb6e57cc392928405573411e768e71f6f8942a687d5f16a4c918708c5d35cc91561774585f50dd0af9a7444774f90dd324774585ab1a72ff029da508768c92243ea9da02e691e835614328c1a8f5cd74453cbf95f7d5e507d0f94043e41994edbf35660ccd9a70755fc4f840cb9b7e34ec18949616ac1d59b3bc1d44fa3e769421bf3265fc745069dd61c49c879cf0ed28436caf69c7d3ec3a2af8fab0637e6dc4458711164cc1a662452fedfa5230e9d81f63b506ab657906a1d15f814c30fb1da9db4e1da40a998faa52cd9ba37e83453df515f13961c7dbba41a30e47c7dbba3561bacd8cca76faba673b8221f61c8752287d9f73a72cc1a0738666513759b0778e72843e839c9dca2964dd61c18760c9d8a194466cc3cb276ba3028c99a730e21e39c69cfb1131f22d6738738af057ac224e2bc7527c7dce79367db0f02bba3a274c5cc745878742eacd89db0e14f66cc3a2233623e3bd875acb085ad83396bfc0a33633627644d7f814142898c19ab3bd870e99cb81561945f56a4c1 (by decide +kernel))
    (replay 9 9 16 0x1613523e84a4791a91cd664b08fa6086a4e098244860ca68eb1830d5a9a1936fcd5beacc8faac2a7a1e27c4a43e26ad0f664b08ea4dc7ccc19f520227c10da3e3edd13ead485ad18b6e6accd973664352c399b1b77d56126e3a95e3321ab30639d03584c90d5bca11e53cb09924043f2d389bbea33280b821d181453c9b9617d5a9069e59173945e517f0d5a055cdf570440a2068fba27d5a90fab826a447cf288fca20c65789f0d598353c7949f7d45fcef9e58c5d14dc36eee8ee9f54dd611d4c12843527c93314d40477c4edb72053266a5733363269b9da20238276ac20c31465acf914d4cc2243a2d3b52324ed050bea80b321271271831275cced7445cc60d0f77424e1037350f60e1969c8742e660dcd86460df56a414d8c42e664bba7d55b0faa6eb589d90283b53b7350f21922b7d5a960db7049ced266e88f2933382ee81a930d5f56cc18f899935277d6b29e352998e09833529bbeac98e68815bf7c4d493b0c1bea9b8a68816193ead4a663ca29a8fb6ecd93a1613befa849caf93730f0e8c39371872be4dcb08b09371832e64eb4f0c89b9278c60521d11f26e21e938b0b0f02bba37e4cc4e4bfc0a40aaf88153b272c38608769118153704ed8327276888a66b0beae080f9774e8abe3a2cd82d72cabefabca0bfa4edf8b5b6e6ac26e0c918293ad61f21377050f3a6d388895f11153c4446d8f947c28488ad6dbbbab982b6db87c5376ad5f1ab36eb5bea118be2a69f51e56dd9b815991d4dd (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2176 : Impossible (0x1000000000000000000000000000000000000000004000000001010000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33c5e6787ccf0799e4f33c1e6783ccf0799e0f33c0) :=
  branch 78
    (branch 250
    (branch 116
    (replay 9 7 15 0xa291574c0c966487ac2192ef8325613be9bab613756d4f0514ad192c087594d2b618e26e514ad0d327d3b64429e29e75abe0eb53c1dea6ba639a64ad63223255b15b16b39e18ec9a1e53c4f85ac31e1b43c34d3774c1154ddd33253b665bf1873be22adb8af8afab61f33a630261ddd4545cc699dd5156b17f21f5cc31d874edbf6a422628a69a3e4ec4ecf38dfa6e15e4ec79d6b47d91199352e98648c89c113730ed495e24e4ec704ef9a92bc9b93ead8348c89372bc648e74cc3a69d933199352648898c395f74c37e4a5cd1271ce61c94b5264a8aa7b363220d2142af98e21c37e21d910d3326d4a6e1a63529b8875142e666d4f14f73426e66d4f6a4c90b0a4e5143bd3b1b7352ad89d94547c22a36e8f94f73453da93244545ada916b34c34d934dc9f0454c0a9ecd8e09373be09b66d4f64cc8840d4f2d629e5ad936a4999cee58b08b994f034b7e9d98e3746485ac9d9a610f336e68eeb5274cdb1923e54506db7e29a332644b09a913734d6b29ee981925186489f34dbf19339e34ca7ba69da2a1cd08fad6d488799b0aea79920c088a3c86444eda947c3254f17308fb5287a8a3093e758515a90a295a1156dc454185df396322dbc0ad493e11514f5d46dcef91561c5d4e58c3b6e456056a4c956da7 (by decide +kernel))
    (replay 9 8 14 0xf91ba26e3759b07794f66cc90dd0dd66dc16042b464829ae994f5ac56c9994f57c4dc704f8a6629ae994f66cdd0618eb1de3ba9b8e99dd2e63ba9bb6eb58b998726e3bd3b11f10f1de3adbf0f91b73acc757c0c9454eb1373b430cdd0c33bc45474d9326673b3650b3219b07793766c8a48a55b26edb95a14f66cdb9ba9488a8dd15a7cb2217330e9d861dd30b98e726ec08455df11586c39c3acef74d876fc4ccad8778569f2375d36dc3be6fd370c9915a1743adb9baa78c9877cc961d1f7756b09f16b47c284e993b3bcbf8778534fba3e3bdd361c514508585d32ea6ea6e1e730e5151f26e1873ce77d1f4cce70ef19330e8f8779271d361c74c4cce764ca11d327647cdd53d9b0ad0ed3266dc7c8cc9b71031034ed87094a9ec985ccc9a9e7593331ca10dd19b514c157c37eb98a7afe2fe53d9b0ed26647c14542edba053b463942af8508c919b5d46dd6b11f5fc3bc8f93364d370819332ea6dc3ce47d0ba9e5ac99b26509cee5b5213b6fc22adf8ba8c999b664dd53c284648e09a93046ea261ba1d60dd3acef455d317329e17303b95a3759b53ceb17533215a324e7b024543744550f1d6a7a7615a15a74c5093b6643a6c38ef9cb64c375f36a421764cc3861cb99d6f9b52648322704f919314f7cda9375755ad1f0325150c911f30cf92b4129056a3e7c5991456a4c13b439c5acc32768a942276192ba9ba9b8d4866d4526e27cad0cc9a92b40f2ba9ba15a2296a47c9429b9861de58423e53c5d4ef5cc36e8f845515a3eef8db9dec38779cb1f177d376a4c956da7 (by decide +kernel)))
    (branch 162
    (replay 8 7 17 0x74ce93e23a670605030cd3ae6c88898939a630c18693ba6cd8df827d931cf5ccad11513b47c455f111521d4528fb5264822a9d86389f09f3259304f98e325736fc79c39e8aba630e09f64ddf19304fb26898d3ae6e78c997379c39e325736dd1f66c74c6dcfca0547dcb19119177ce5b0674b9b0c81911e4ad0f88f8b4e878ccc0a509dae886499b19b0e791f43da773422a56d9b704c887359b12911f66dc13225683ada711539660c60ca784fa3ecdb02644734c889f39613ed38e986d89f1ce8f95b66dc13a60d01cf18c60b4e30e3a6e688fae664b3229e43ac38ed08150f454f910f305a928432443c4f88ab4ee6887b8205cd1f73502a1d325a93a5dd (by decide +kernel))
    (branch 138
    (replay 9 8 16 0x1f10c943ae88704cc8e79991751d3664e79d20dfb3274992fcc8a192f8c320324d38e96fdcd064864b4ee6be2cc8744cd9421735346fc9bb9660ccd9a70c9745cd6a41d2cc9297060d0dd1b73366a447c9b8db9cf0c1a1ed3986768e728418627cdd1ce3527052930429ed48c09834dcc888f8c0a6e3c8d38af98e47ca78cc9a94dc739427c853e4511f0eb53dcd01f6d3b9e9b89b8c1b6e69d1f19b2d623ed3869d9b2846e8e753da93241a913b6653736c2b64dcaf1a747ca7b361427c874da739e3363a6d389db7e6d9750a7b36031d93915bf64453c1b6cc9cf69dcd7e50f1ce23e19b1a54f1b734e66c4dda956c18474cdbb9a14f73da94ec9f09154f1731b739ea78e7b4ee6b3215b2e6e788f9732b6d3833634eb9b9efca9ed499274bba0c30a21863a4dd7042b474874a6e2523ba74b9e1830eb5cc9d9d2252e8b6ec88e08748dd1420dd1d2ad91f0c326647cb5a9e1cee9b6eee81ba29e39ca166d330b58c96dcc3ab617f66c66d3b74dd109b9f239a648648e7285cb15b0e94dc999d30649d211f4cc9d88fa4e2661d5372b41ce638ef28434c2849bab64ec1d65687394214f324e94cc7766c7341b61f63749f66d335fc4ed876fd991d139630e30ee8b0618739e9db3613b0a119237473a9ecd8a78efa6ec089b94f306db9cf16b39ec3bbad488f8324eb0a1192a6ba60fb1d63a677cc32843be86d0f73464830c649d6a7b0639e3526e81dd324a166443da947c21e7c8eb0eb03254d664e7986508c09bae9a7638273c28464860cfb0c18a21e4c31427cbba9b82b479049d4d1994edd309dba675866db739e3ad8373436c36d3b1f2137306438c19730d48d29d98e39d0f0610cc9a91a53b27ddd13b39a1873ada9324e904f95a12736c6984ecd49ba4f98211f2764dd990ad6a4c30d312730e61847c6306330ceb0fb30e3ba1df61ce7ba275b52648191775a927c6a4c93a55b69e05 (by decide +kernel))
    (replay 7 7 12 0x21ecc9a90e6b326a4352cda0519b4ecc1ba2774f91a93a2205664949a91d4c12847742764dd9b306e68d493e74873619064466cadb32a6866d9935299c0ae8819313b3e51f43da701868f9f2c882b6938adb4f02b32cd866cccab60e69f166d9947c6646191f53db7774dd (by decide +kernel)))))
    (branch 86
    (branch 162
    (replay 8 8 16 0x14d0e99bf82c61c34dab874e79831a9324664e0c1a19186472cd39cf706050dbb9a69c27d9b0d3986df8d48d4b4e2e613e75b7e64bf237ef88f89a9745151f90e986439b0c843c698c76ac34c77c9d97331dbf834226af9731cf64447c23e73cd349d9b815c11cd6a418edf8797c434c69c34d9b27240ad49821de4dc8f8f2e89da0e97340c90ed23e69c3ae8b5221e31c8c4e898234c1b73ec73c61d1f34e0566dc118321e050a2b0298e1cd1cf40acd8f21d4d3645291a926e356064a9ee99d28a834c3c9da0cd9da69857c61c9bad657869b4ed49d2ad83a66a4d361c1d26a4db5cc5cc43c7cd373b434e74b0e9d86983ac9f3b55f0e90609421e469c3c9a676b368f86ac8991f31c3a4e888f94f30e11361caf6a4c90e99de22647da9304704c89a934e1c173c644e79d2cd83b59b47cd34a5f5 (by decide +kernel))
    (branch 210
    (replay 8 8 13 0x3364328f8fb1c1432df8df98774cf8869ccd93b53caf93737e74cf8bea1d337469ce995f0df9833b46489d9cb306d4a9e2fe7dd333ec1f260c769360c91843c9d633629a7d4e5ad633661d836a51f0a10ed6a53774486449df93e234ee987c4c76fc6a5d109bb7e0a157c4ddcb4cdf55844e44f8758f233660c9b9da11f2764dc7d8791a960ced3e43a2d4874cdfa9a7d4b0be264823c898d4913744ed1d1076ba2d484edbf3a61dae8be27d829efaad60db3b5d109dba201a54d6650eba27d56b7c42d68143e274cafad70e8eb7442be74ce5ad6fab528f83b5f11151da1da47df56a53730475 (by decide +kernel))
    (branch 258
    (replay 9 7 16 0x26e7d5613a21d218613e1d59b4a429e618619d2d3b820e9856db71d361cfb26e7cba23a218e1f624e7794f66c53cadb4e1863bd87132c32e7b823a626656c4dce9a7666df50ed745b74a5911cd1c161c73c39e69b4e32218e69ce7b3661d4f77434ead8ad9defa866cc1a6e13b30630677a9e3ac09f69c61ab6186c193b1d630b0ee889b853c6161ce88cd9a70db1d634c99b0efaac2d4828c30b9a4dcb98fa9cb5fcc38e68e6ba217374c4dcadb9a07493e9bbbe2b6a7bba2661df7cd5b0a79d629e4dd611f23963e4ef74cf8beadb84cc8fa9a1d230e7d8ef4a45fd3b66c7d4e089b9c10e68c109393e4ec9b9a6ad8154a12769991f6dddd0bf9d23e426e4f83adab31ca10db98747cf899219213e0aa6394299b9615b5ac9d8bfa6e6445fcfb9cb0c93ad337455f1d30e993353c9d84f87723e93b3624e31d5f05189f1f54ec56cc31853707d93e36c57c9393712726e9d9a6bf830475061a6e0e90e927c61ab674d270c74ec6164413734c75074ab64dc0a2ad9dec886d8ef74c6443bc75ba630b0edf84ed3713b0c753c5853723eb99f111f0c31d6a787c8ef10f10e75bea1b63ac47cd31dea68638d34edd303ac61beab986089b8e934d5b1272764dc534ef74d91077cf8a9a8f8648e99f632223eb9986a78518d31869b874cfb17330e7d51f4edf369d99 (by decide +kernel))
    (replay 9 8 16 0x39ac88fcb5270436e69cdfbf20a7b4e6ddf9775610f8819274dbf073dd33a5a7185f986415e4ed5b1b737e31d5f04789f7ccfca4e36e276cd873d5b69c1f2dbabe1863e67c4e9a76dfa6e36e8f8308949373e6618f91f33247ccdd061093b7e69ccd9863e40c2e78eb23e6481d59b375f953ddd02d6db9a756c69caf99b4dc3a43acc90fcb366ea9e15f0c94ed4f2d666d1f77443c9b91f29e1f353dcd0d3b9a3e60eacda9efc9c16fc69cb5be306b3215e34e698c39a716b0b5bba7c4e9b0e8fa9a30e69c73469cb999b30edba3e16b6dcef9cd3a63a6df9a70dfba6e7a6e9d84ec9bab63221d2e09f14cc26ec8b7eaf86fc5ac1853b1d65098e3042b66fc8f9d30eb206eead66e88641d4eb6a4c953c56ca786e866d1f3b53b1f14ddd10e88db9a76a4c8a6e2b6778d58c31dea7a5235214f26ee78d49377ce1911f2664dcc88b5899b36a78adb4e1b75ac4dc73d9b53dd31913a6186a79376fdf915b1913f2df834d6b30ee99371914cc6fce989b9862d674cdd53d99585f5 (by decide +kernel)))))
    (replay 9 9 18 0xcc81d6b5b32fa8ccbba382665331d45ac4ec3256b74429accb362760b995f31d995ac3326a54f66df50553827d4864e09f526c3bc1f553c9b39ca321938235628df52bc07389f2be638a79332bdd16a4e09d694b4a13e30c1d61f13ba5cce9b36cc8ea4e41542762a98e4f81f56dccdba6949832763326a49d922a524f874cc89a938294a72619ba35214f0aaee830d5b4a409bb3706ba20aaeeabecc9928a84ecc1937454a284ecc1a2a5149bb4e15b26efa89496128a4dd911d45fc2c23a94566c5d43a27d5a74dda927c584d488abbe5cc5853b28a14534af39b71293526dca2bba28a129644d4a2a6944a43cb262526a5736fc4a59b53c3ba66caf0f29b89d86a54512908fad6b0a2a3e819b814fab5257a6e1e5a70a788a94540ad388abbed48d48af4dd831371a92bc3c93e619da5081291291e5d11293321333a647d9b53df51993226a5dd454dd13925251437e37e74da773469ddd106b827c47043759914533273bba15f276e0991745390949ce43ae883ec5151f39ddd13b11f5adf56a5151f44a41133eae78ef66c0d387502ba2336fa8a2bba47a09dbe2e8c3a7d4eeb9eb9b321136948f8ef1133baa28815d13ea9484f8e795e9bb520519f553d990cd98334e578e89f553da909c9a915f17313756da71d1089b7e69df53ba2e6774455f56dd6b11322a56c6a51f3a62269b8d4a66cdb3302aea2721d626ed58e9a9a0ed3a6a7b3632211f5341cf53d9b83487475beaf8ad6cc8cd96b09d9373ec3ad6b22a22653ced7444ecaf89b8e9a9ecd88a91f5adf56a414f3a675b5220d4627d96b70529694dd0e89dd3749482e673bba1defa83bdf50a34e5d10fab5248a8c4375f5705294547446a46a51f774455f55147d1d4c1 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2217 : Impossible (0x1000000000000000000000000000010000000000004000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33dde6797ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 166
    (branch 212
    (replay 9 8 17 0x6acf3c1a4b21e75d6190c51733366acf9a8b14b9a09393b10db368f8cd98339c94bce6285fc40d1f66cc397311f22637e27ca797f3ecc3877ae686c69cc39278a460c36ea797f6ad0dca2f9a8a0db90db4e509f61f63bd87454f8c3a1ab834516290f888fbce29e47dab66c79c79c4cddf64cdb83154f114c365ad1f6ac79d7f39c3ce3cebfb262fe7c5b712cbce42ebf83154f133c368fb6ed5ae63bec3c3afa866cc19131e7306bf8fb0df98385e5119b2e660c5cc878b990f4a4c510f19b49d131f72cc1a0a791f37e63ae62d6c3861de73ed28c3a23e53cb9a1b0cdc370685ad7f25186df313b2e63361f35ad0f19b0f9a1e63a760f996a3e68798eb9b7efbc3224e3ea33661c7dc3a5783ed6b31df12171831df79c66c60db712772c3265ccc1bcf0d85fd1377e5983486c17f8ad13965f50f3afe0c1a9e41abfbcf0d8cd9871c160c6fc315835fddf8742d460a170b51b711f944c117f30664ddf875f139da5 (by decide +kernel))
    (branch 204
    (branch 191
    (replay 7 7 12 0xfb7cc4ce0543a1ce3564cd9b7d42264edbf06d96b0b58af36c4fa4e16b73ce744dab266ef824e8183752744dbf1f53ce22b6fdf347c23eb5a6611f10f1f62d4c76fd3b11f0ad04f9822d46903152727c06118a4fa4ef99427d8fa9df0b5c62945f343dab7347d49d86eb360dd40acd9f61753ea3759b44c11e608dd39df1 (by decide +kernel))
    (branch 195
    (replay 6 6 13 0x7d8eb2b60d31f743edb919c328f820b47d9369cfb10c9e766cef11f6fc66c79d029158b5865f70dfc6705a1e23e41623ef98c543d3b7344562b66e82064f8b593b43d5b315270f9a1956cdf9deef9f1 (by decide +kernel))
    (replay 9 9 15 0x40a834d593b64429ed396b27647dcd3e27d873df70df9ba2b66ac8f77c2052846290356c3153b09d9f12b434a47a4dbbe454a16fcef0d31ce31444811263a336fc327198c9c36d3857bbe10e27cd388f7c445449cd59e769cf89df5acad47c39e3bca10f9374182184fb2666286987c88739e7d81ba93a260f995e938c73edbf2661f63e61bf834ee90dc3ac99b739ee0a3e0dd0dd304374e79a69381a4fb31dab07d98e9d95aa7b3637e79ce79069a520d0ad18a20b2bc891822d60539ecdbee20d25986dc17d439c31c608b566cfabe23ba6947599b0faa0547d6b276102b2223efaad619b86c79e2b41623e3ce82ca119120b28593073b265ac32898b58ef21944d3b6fc20b8c49d99b106c62814faad68f84788fad62d69d98a3363e23f221d913eab582b466c39e0b47a4db263368f43370da3d69d1591e6d88ccb5a3d22b73c8f4ed136ac30410e8f95a1824788198a1362bc21d03224964f88a28b5864fa85ac0a50821d029ba2056ad911b77d56b06d94212723c6398a33677a760fca0549d910ef0ef31d3b34a23d4ec4ecc77d5bf56ddf02b4629e78ac7c61b6dc2bc629030ad0d220687c8947c82d0da0520b40a8f86dd1f865df21b23ef3b3611f6dc66c86d9323e3270cbbe9d88f90da3353c49c1b72b462a9e63be629e22647d6b11f4ec47c47c5d4a116a315930c524e89c32efb562d615a11f5ac8931c1471586116b1ab814a10cda2b4368991293847c77a4e0693e42d48f464e193bc8931d3b6fc82cf38eea332331d71599b08a8b58ac82e335ad1f19b47a32715be2093b7e3363f2b5a3e3ad9386c47b0d90dbce2591df0d91377d3b07d15a0dbbce8f9423ce448c51e7056a3182d931e71b6898c586c13b8c43ad6b47c864c50568b595e21b5ac79e2b23c2b4579b6938eb44ddf6ada77350f (by decide +kernel))))
    (branch 148
    (replay 9 9 16 0x1736dc8349395a2d63acdb82d48354586416abac5223e0f28087d6291a72d70ca1e62b5622964cd5914b365ac6fcad9ab1ab5ac47d9b28428447cd58ea1a76ac7d56b43cc515a93bbe11f6ac3bc6acdf98343c43c698fb53c6fd9109f47db707db7e37e6ac40cc89f687914a9e40a5d41e4c53bc03c93edbc528fb3634a17547da70396d3c1a7e57534adf86dc6dd7547c2b460877cdfab66388f84dbbebaa1e10e27c10e3c8a153c1e50f315ab40466c19b79cdba3eba821e93b566de0514f0ef5cc8f8c5396d2c32e68f39bf0e710cad6878e79bf6dd9114f19343c73b4a114a061dedf830c4f90c9bf3bca1081ab6628ad77d270628ad8646fc18ac8b6f148dfad68f86952cc321bf266c09b78a54f66c73472c56b3649c878568df89b15a5ad1f1ce08a8ad18ac8ad687bbe1cb34a8088a8ad1a73146fcd3b9a432d2a1e0ad82cf99cb66c73a9ed582b487b4e1912b5bf0879b75d453c40c40d811e739e604baa1ed398a0ba94687840d0f315a5864304628ad11f1a777d0f0698e71d428c4f98a2b54f6ad7379453c7ccfb8d29cb15b3565cc87b4f028a796b33629ed28d2ae732c3221e39a56c40d731a72e63227354f6acb586ace68df9cf0dfb9a8195a938f98e6b2673cb98df90d9f3734b98e695a81a3e20211f64cd59cf2846048f880b5673cc52052b54f66d458a5c10b58bab5660dcd1bf1156ac4f9753ec694dd0a7b4a60810eb598343c24ed598353c6ac15ed598349c49d0369c30440ca127cc51130fb23ee581ab26702b36e69f5029ef9c32879029f6d2834aa793331d73704b517307d4b518a0fb0c144c62b5673da553dc139d7f (by decide +kernel))
    (replay 9 8 16 0x3be27647df35fc47c77b0e15a9388f849c8fb3660c9f14210f23ecd98322a5685690f05527c8f983315b70a104498e568a28c518e80b5618e452452df9ab432b59a70dbc52815830f2a053eac08628eb17539ca2b6e0b518aa7b56b987392739e3e66ace79a61ce356939ba14247d150a79cf0938e713e73d132fe5cca7b56a298a3e67e443c738ef9cd49e053ea5ab36e0823eef8c1be6d3828456a2a3be432f988f8ef66d756fc26566c7050f865cf064c79d029cf77d5b10ca0547ce7a9ecd98301decdbbe4483e69d9de2061f6cda9e0af27640d9b77cad6fd270fb062a3e56e1961c86447c8797310115aa7b8223e43c1cf66cc510f2b54f2265cde5026d1f31cc3840c8798a2b52777dab0f291f14f23e62c320a10c729e56a2a2b65cc6fc698dd53c628cda3ebaa06dbb221f661c2b418aad9128786de3147c37ef9afe1bf23d60d0f09b39c47d872feef8314569b747c16a8fb56356bf98758415e15a638b547cc387953b5fc10f47c276df9f75fdc1057a1e08f532a1edf98e5688f8e71873568798af2ae633636eb9872d1f1de1deb9b0e33661c6ad9305791231c628b55cd0f22b5fdcd865a5 (by decide +kernel)))))
    (branch 157
    (branch 176
    (replay 9 8 16 0x1830d4bea15e3ac60b4ab586945cc794fa9a63ad811a5101794e085ac3216a7db26df839aba8c0c0a7db063825fc79416af2a26efb5617f1f6c18a797f6acc569c05a8c136d9343c75a3e0c13022ea305ab0c11f52759343c698322735ab306878fab528186acc18c19335ccc115e0d29f664a0634db70c9864b565a8d3206cd9de32223ecd8644d29f629ecd9f234e1e71f56fcd59f240d9b1730ad1827db4abf9029f50569f6d2b5240a66c3cac99ab21f37e815b7644306db82d5810b564dbf05d4f92b46287d11f18a3bc896ac3ceba877877bbed584a57535615a3142d4779130c877d757e59369dcd0a79916dc0bab82c19ded388a4fcb2616ac0b7efa8206cd8f8b263823145691e912d5bf215a0a35ccc991ebe644c32d290282d619694fab528785a88fb6e23e3be878a36ac7d5a90c98a31a9432b9a3e16a15a1f5a73eda5324c70fa97f64ccd88161d3ead4873dcb1936a472dab11f6dd9108096a0fb1baba8e59df6acc919b2d611ebf2dfb2637e8157f0b597f7e4815a96acc1694e7 (by decide +kernel))
    (replay 9 9 17 0xe08226efb5617331d1f0eb044a3e63bcecc8e6823eefb0e38279c1de47cc710eefb9ad58f39cf6943743adcd0734ef9c131dab1cd79d4f1c147da786460c9383bd2720543c7cc43ceb47ce7b4e3ea77c3ea638638eb77d1f61da90dd1f221ee69a923f4367dcd4a2677c2b615e31cc19bf5cc891ba3e4ef0fb07cb826a5bf07cb826a5ab06a5153ec6a5731ba43a9edb85d5910d399b08f8e0b7e7d8e711309b3ec8fb0e6dd6b7e5a5043a3e43e6fcef11f081b3677b4e41a0fb1de3163d6ac3bc698fb192dba9e062b4a18e73c6291f1e540a735df0c9b5677b4e8783bc63b4eb984043bda553c4cd7339c77d8710f3e2192814f89335cc39e89880ae6ef8f99f13be3e24cd733bc3247591510dbe67c4f3b4a356fa8325a53ecb9a9edbad6cc869ca78a7cb30e840ad3ca234e53c89cb30687c4efa1e53e3d07794f23f0e873d0f2261ce7d87d8ef9a739e878e747e0d0d5bea3eed28628c89de3227d9a58163d0faa8b14ad6d4818740c758dd69d750b98fb69c3ace76947d5455fcc1 (by decide +kernel)))
    (replay 9 10 20 0x2190af1d63e673c2851534dbf1130ad45462bba1c139657a6639e4cce70c10c128469cad219352d28608c915a22a3bca10a11de62901899b96314e7795ab19303a9a626cc534a8fac2a78865b71f33ca454698e0beadf864bba3221f6d2bce19331472c86de7406d2850a2ad58fa8fab266951f10f1a615e31c698638d3455ab1811ab39e1f531d9366d1f2b4284d48d59f564c6a515083518bca878c99f67047d5a91ab10179c7dda95cc8fb4a608875cf0fb6fc22669dcd43c15e39a81b6e34e61cb9b7e34e5ccc3b56779a90db29e3bc3bca79f65fc0fb1d6db9cb0eb69cee9f111321d21d1d4fb1d60d3a02ef81f63a942f2b365fde76647c4eeb529383ac699871cd3ec27c0eaccbbe34ae7a261df39eccae693822ad3b3269434e405995cc41a7e475b26694fa8c99f61014a27c4e7b32b9b6e1277059b53c2ea2eacca1e49c36c27d136dc69cdb893a02c39de24ebf91e9cb3ba7c514b52d582c2d5942314d48b99a536e5fcd4b9673982a2ad61a91a96ac382b0b020fb66cd59c13528a9a54a434ab587c5028775733e30ead68a5a951583 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2237 : Impossible (0x1000000000000000000000000000400000000000004000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33d1e67d3ccf4799e5f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 204
    (branch 157
    (branch 223
    (replay 8 8 13 0xb590f31c66d370c719b2514624a30cc366dd1f0ba95a18e2053ea5690f86ce94ddcd0fb2053ea879370879122ea454a10a11b75d4ad47dc10dba3e43df112708650599331d9143c64d372261933a40b561d3982c30c6988cce726c50b3622b28464b6e1f38147c66515f30e4de0b031da78c59b047a2b99431c9baeadb95a8fbbe021b73cdb93a7caea509288e907388799b31c894e4b50639371cf286513e264818ebac620db43c3e4c726f28873d371151153ec3ecf931d9110f069cdb84db267d9f2454c7704ad53c4dc816190879f647d9103ecc71ce1ce13663a3f0583ecc70c747c73b36436336efb6e18e43c43c63a6ea2c6210f0e718ecd9b726f18a3d7d561 (by decide +kernel))
    (replay 9 8 17 0x53ce7ab608a95a11e5a89498a39a314f8b9ea79f61cd3ea4a2734c93a41925198a2ea39b028c39cf454fa95a08f2e6c385688f3ecb547c43610dca306b9a8fa1e1ce1cd226efa1e034ca118a73c4c647c62bbee6b4e3e631ce7bea87818a9c912284e79cea78878fb1913821823147351896a7d53915a39a0c77350ec1673cf947c4e4794e78ad454087b9a73c890e69d234eef9cf23cb50e791e628a10e7a1e40c734e08e69c140cc72b4f90e9272faa9eaf9376ac61c56c44ddf0b9942585370fb0ad3ac69834c479d20f6628705f32b4c747da71ab13377c69cc3a3e34e61dc1099bbe5cdcf39c1d6ef91f0a108fb4e568d383da3e4ccc570443c628d30e59d231418ae5c2e7393708a826cb564c25923cb569ce918a08711f1f65a81f6439d23e68fa2ad395a63b560e9964fa8b08ad18b32906b56e7a9ecd83ec23156c8a9f6af845456cd59f27da9e25156c8fd28b569b81d2d3a6e8f95a09b88f03eb4e8fb9b2891e89b91f8c453c8f9e5945611df0c553c8fbe2648e78e6a1e21e73c99ae61a735635673a26ef8e09df3e258477dab4dc39d0f83eae0ae67c4455df17322ae6b4e8f8ef9cf3ca47c3e44dc4ddab325751753154f285b7 (by decide +kernel)))
    (branch 181
    (branch 115
    (replay 6 7 8 0x1df1617048748ad1fbea3564ccc97c4324fb191044b220c5325f16ac875c153c77c47efabe213343af8b9e72c64c508890f8b264d8c57051f (by decide +kernel))
    (replay 9 8 16 0x1ba284f88508dd1033e277c7c5cf23d9b04cdb737e6e93e39e77cdf9ab3e264a260bab6e81821b735e766ca11156ac432e69ab73c455bf0c937ef89f61f608f0c721cfb2b43ec9f192192304a139eb9a4e1069f11df8144330d9f17d42d4865df1c140cf8a8adf81b657bbe73c2bcfa8ef9f5305456ad131611c10ba8cd889b5702b8318bbe36e705f11453e222b86d0b9bf8c42eb18c1a46686c38318bbe25738318b7e4a237e58463c62d5c0a11228a508ba88983444e05865cd231432814f8beaad873d911df12bc0ad38f395b6de310fa98a2658644e5f5515c15cd0f10f1d621e31450c620a1645ab062a72e0a6e22a324fa822a508c96fcfb015b188c9735bf132a3d6dc2319961b6fdf543c7cc5143ac618949a68a8f8bea509058314a16dc3edf370428c698879d218e3ac284d3704284142e0a8a7d830c7d4d3192748944e92654a256a2a93b7ecd8734cd84559b186448b09f13241126198a1d218662bea87839a22adfc62878448c504dc9f10e8a95acd8f8a337d40e95148a9276fc79501b363e2fa9928982eadb8578a31b734d1586431466d459643e6cd8e92ea16134c28c69b6e8ac6223d86c86df71f18cdf50cd91e2ea2b48a8c911566caf49c2d469a6e50b561cf0e59cf454a16443240c32bc698c76acdb95a1ab36e8a94214262c6243221f47e879397d5c15cc314734e90dd644508e6a1e3827c4704f88f8a1743dcd322df90c8c8b562c2e086ebe2fa8284dfb9a2c2fa87d8c57c4c940d4f08ac0a37e2ea29a456057361904cb0cc36df8c8a316ac4dc9952ca3f865c13e2fa83ed7522a18e5a818a2eaf3a05225cd39e87858499c0adf8b086498a8c4f8bea9c918828506c6643715b4e1f369cc389389c94d1d687bbee08224c326631c31c2746395a938648c7455bf0578c73148a8578a10ad14213e64a2a9387d47d64318e6291573d4f66d1f (by decide +kernel)))
    (branch 166
    (branch 167
    (replay 9 8 16 0x436e0a3e142758436e690db828f8e73ec251734c89c18342063ecc97c55b015a938e08e0c3682cc30ef8fac367c4e0a0663abe20d704f88e69f131d0f0f8992284eb10eb823f2835910c97c4fb1059423227c4fb39d936fc3828183ad1f0c540cc90db28440cc99f61f643681b0e1f64cce772c2d46284f9bf34c73c05a9b689a1b8adcd2333e286df508914222686dcd3eadfa1e11216a509ce11218e7c87d91f4544a2585cd3e264830d150f9a8a26702ca242ef8902882d152ea57c623e2fa86dd151ce5194208ad0dc1a7e5933e6e69f121b3827c5f5047a0639a7c4fb1c13e2224e74e4b50e710f1ce3ac6d84f8e740c8f3e27d4c557dab0e918a1b782d0b8638eb1453ea698568a118a7dbe6e087e48660b39e898eb1f3142382a29f611e9cf7e4e949dbf0a118a998644ad021c4d88f7dce79f13ec8996a26611223ce7a26628456310f98db2d4995289f334cfa9cf51441a579cf49ca16ac1427dce7b2216a7d40ea15e34d156dc2d5ab286312510c5645f90ad18a23f7d44ce0507cc0a69df32d47cc0b536c758d38650eb2618b05942e0862be21cd382568898d322418c4394213a224944a10c98892d462869942e0a8b06a3e08907528506b2218af88c989d11226620d82d0bb2650889933315c139d9b (by decide +kernel))
    (replay 9 9 17 0x186ef87d4c898714566d0349c12715e3ea81b8232240dbf77d0f1c104fc62f9a0520d40a87887ac224e33687be27d815acdb4e73c815bf21e1c183466c64915a1efb8db9a739f0d96107050356c86481b7e1b61f71a78163166c436ad847bee6fc99a0673d2777c142ad8c97c4105b8241a86d936fc99bbe1924cdf139d5f44c69c1f17d41f6df9ce43206d91226ce0c1a3f29961b8ac8ac4666d912382ef8705bf1370d8648df912f8c3a4867c5f56dd931f540a20543715a193eadbb9620521e2eadb82242245091edb9189f527c30cb586dcd0e6902b22836590ad0eb0e882c8adb721e618db89f21e3247d1b728499c62ef8995bf3eaf8b56af84570d9bf2052191336de1b72dcd105ab643e82dbf13372ddf0adbeaf8b0e10291213650918918c368fc6fcdbc6706b9a0ea7e42847e5278140c349c43cd309b39d918348146460d1150ea508af8a16ae3177c3be26e0b07cd0ec7efab6e0d316af986acf9b4e6fc275b78ac6fcdb9df4ce0515f1bf7cc4a315a3f466db848682c36e48693ab6f9c624ce0577e0d70439c5a91fa1d7d5f166d1f (by decide +kernel)))
    (replay 9 9 15 0x206c88f28965e540ce939f06874881a6e50840a2844fa4e4dc8350369dc10794e98343a58107d95a3be748ba9ba0a32242eb0691e62a062063045ccfaa6e5083760d1372843367d4a126543b06a06e0b6e20640a7d856ce90e93be705035142b464ccd9d24a208908923cb54e4569c140d4f26edf8112619610af27db70e6840d9b49c23d150fa99b40dc10efb6e454648db28c1467051531cad12722a1d4c108f0a626c5198a2052b44789b034889136c98578224c331d730890d281b822e639ca32d53947c49c3045a840a56a4e9c9f643e39c30d0f8c117328e0518a1ce5aa3e0e73a41c13ca9c93620634e36d0f1ce448618fb039c894e50323cb50af13e19b1865786196a0ea8191e6284b2cd96a5087946ddf540c374e7a4e3141128196a56a9e08f2d416a7491220662864993231584a10c99f636c0c6578a13acad0478a1835cf4ddab0d5b360cda2ac887954f605a701d2cda4e1d269d0f26e056a4ecd89bb6e8fc62645750c999b07dabeb9c620fa061c939f6dfc0aad869cfb19b3563ec7396a3154f2050df9cb864b547c1b640c40d5b11f1ce4dc81b566284f8ad861a3e39c818819371ced59125ac1ac883e84cc81abe0873367da9e56827d0f07b39c8187d3144cc9b8449ce18639c2b66acc3136318226311a446302b368f8cd93311246219315a7c9f6348e70891f21f38c59b47d4f2d5c14e529 (by decide +kernel)))))
    (branch 200
    (replay 9 8 16 0x5841ce21e60460456e1973c19b7e593073b36bab7e0c726e5683ca8991f604756ad3b039ce5a3e30239c3151f26ed591237e40a39dab4ed39584f908a85a90bac273c62885d4f04544fad6898c51e518a79ce78b5c0ad3bbe56b021cebac320f639c4f89b0a7b56382738c99f339e6ad1f3740db5cc6ac6ad6b7050f20626e4ecd59ce2ea8143026d93b7cc28c5cc7b1a621e618e76ace78b59930e76adc10e772d1f22453c79cad87db560f96ac1f6d3a2aa7b825685cd1f10356c0f68f93720623e4dc8193e13e72ce76ac1b61ed1f2b610e4ddab1e4c54e460430244a591152c250b56302e78448a10fb79c7dcefa1b73ce7057c72cf9a9f0cb02302e798a142087ab642e1bad39f64cc73b823ce8f8ad91f39e34e79ce78f262a73028509370a147c0a147c9bbce0fb9f6e79370fb26ef3b9673aea06d90e6fd2711369c44c5ad5f15b2264eda76ac8649990db4e64c1a68990ea7d69d32b5635664e1753cad66d29 (by decide +kernel))
    (replay 9 9 18 0x949611d22528f9df1292d61f2b08c39271df42ee59d2a78a28748a791f584f903251357c44c9f1613ec13e4667dad6a78a299b47d296dc5d43a5450a793b584584a7ad69487484edbf585df43c9c82b62e632644a3e1ce2e61ba20636c8957c5cce747dab2d46287394f23e3159b4e43a457c9dac21cd4ec2e63a5450e92c29d83ecb518a2b474a9ec0b4e2c2c18568e7081a3ec0847cfb2b61129db0e60c39c39d5f08918a1129db0e1811738a5031f63154f20505795a3140d2224b518a8fb0e1ba224629ce05795a3154f0f98b9c0a15f0f96a3151f1cf1493b5849bb569c8b98b99874ec0d3aea81a8a20634e9dac20c540c3be9dac2d5abe4dc0a157c3153b5851f0a118113e284c5018ec9863b56af987584ad53c27687423e9dc52b093760db71029f30d3ae639c62a7237e40a206efab6748a6818669df318a578d59f330e85c225a718a698e73a54f5144ec8f87dd5b27615a7cd4f2053e68fc32b082d5610dfa4e61c5cda71ce1ab0fb7cd4d03c889142d58578c70af56df33a42843c8f9ab662a9ea2c52cd9f236e66cc3847cdfae627616adf8e5a660f92d51f66e0516115a05aac2df9871bf30e6dd1f0b553e170a696166c356b0b4e1f661c8f831573062ae647e3305a8c569e0343d6b81619057d3951418a9c91f08996a3154f36eb580c54e57351461cb5a3e272a7b4e07dcf99f2a796a08914211f3a45082849f315f353d450a797323e1397dc44ddf11f0a127df356cb51732260f28f9331f330ead98b02829a939a78143e6939a736e8f869cb553cad66e294a5c1 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2262 : Impossible (0x1000000000000000000000000000000000000000004000000001000000400000000000000000000000000001, 0x799e0f33c1e6783ccf0799e4f37d1e67c3ccf4799e5f33c5e6797ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  branch 268
    (branch 229
    (replay 9 9 15 0x34a734d4839e4dda51e539c6966b914462bf90ea454e457cdf8f9a174e5a5995c10b528a1ab57c739f36940578d29363a87b1e4c51bf0ef97331c4fabe1ab3ed4f26e1369151f2d41e415f795ab3ce5a9ce9c80c757da55ac27c739e70795ab3e6101225e757c4f86acf39127396a9c86fcf389381f6a7a4e4fb56af9b726e56cca3be47edf9870df9e71e705093ed3893bbed58b99130c74ec23c4f8ad98e3bd036dde557c315371e71ab77ce75d5910db847d732bed58a2b0e36e15f515ab30efc8d48ccbce7c4314a7bf2bab9a028462a3e39e1423154f40c11f142efa02d5abe14553c29e47da73157364469c29e63b564d634f32a5973d0b828a6aca153d2766c24edf91f36e0a145457ca78c50d33a450a8ad598706fce95142b65cdb74a4416af86286ad5f405a72fee0aeae6bca1f683444c284fb0e9142a7886d4f6a461c3ecc3a9eb085a87c86a6631d6c99f6103514758c75ccc389da570fb1d65ce3f66d1f734964325290c9abe61c26c6483adab284326afc2e94b9a18a3363aca1192136325295cc07cabe638d215e50851992b0bcad285cc24e39e9996acd89496105aa52b9b4ae08bf96106aca13ac30e9d8db9429988f97f94599736050814e790eb56b9816ad59cf05abbe73d338159b10bb7e6acb58514a11ab3154f050b561397ddcf42eb990ec1ac8b826a42c25ce052590d5b264cd290c5192b0864863844dab1614ccaf31573795a539d4d (by decide +kernel))
    (branch 211
    (branch 173
    (replay 9 8 20 0x4a461c75ac23e2584b986dd73814644cd9f10d31d645281457b36b99617944162725866569469605080c9f3a457c8a532a9e56885d734069c914856a2940c9bb6e2728150bb4a579991a90eb0c736e3ae055cde74a5c102848f85093e62831d5f106abe45466caf13e6991e9de56a5225234c454a118a325613520578db18a818eb0af34cd495a3525087c9a927c24e4528fa06cd8b51a9584454b088a95a0f3c6680caf0af30e0a34e4568f28f91498719b1ec4fa066288096a94b821152b440c6498a020647986af98e27cb50c515a8c5750568c540c758a116a0eb28633066d1f5d45d4c913b31440c5188f8ef66c759422d61b11347a23e15e4f94218e5a853c77aea2d4c97c54d6642d42bc4f98a2b537734644cc919905ae62454a60d704664834cdb82161122c3eb9bca48afcb2248a83502b530d8b09a938223d8fd9923d064b3332c36f8b9e1911ab3145099b145132a06ba866cef284206a297514262ae63330686ad5f14518e0c54e48a8b56641f2d58b5265665275ccc385688f89f37421c11e5cd2727ca13ac27656844c4e51f2766291537434c8998714d49cb506654d49c7582524f9d225277a2a50b361d69bc0ae084f8758d391440c8a85189f3145a87784f9a611349caf2763368195a12940c9d81a6c9a3e4ecb509d9031e4c54e473c2d473c2bd1f1d650aea13e2725a88a8b528416a454a12b6053e591115103192628206af98e27cb505aa02ba8818cd8d347c9d8c911f17540c9d8c931444c9d96a21b11f27719b3608f27ceb28447c648c516a4ec66c27ceb2862b5359911518a2d49d86288a942f285cd4516a1872d4664a14562b5842b44fa6ee68704b089dc6680c30e8a8cda0615a2844f9d715839ec8961914406bac7b0d937734f8a056a5df (by decide +kernel))
    (branch 230
    (branch 213
    (replay 9 7 17 0x2e643cc313e5a87598a9cb8208914216a694628f953c3be5aa768083e93e20627c1e43e89f31539018c40c8713e5aabe3ce4ed4515f5d49b95ac886993b2061034a462a3e0a31a694a263ca5144547594528410fc363ac8f39e8791f3157314527647c1a68a94232447c648a1315611270c52c28f8758a28ba9f6638a297511f27cd30ba9a63aca10c710e28c4f8a13145aa9e02d4db43d135fc795158d30d35d45a8f296114f73cc50a316a28a16acda0615e43c43c790af2845a9b63151f1293ac2b51594f14f31423ea28c54047598eb9b8211f6444ed611911b73363f2b5a3e1c15d45d462bf2878698508b523c47c6488f8c891e3150f31c40c34d1f27c47c18a2d51f27c2d4a136d272763ad9302ea3d98a34d1f1e518a3ca315c143c18a2851f1c143cb09b620227ce08db1a623e638c89610d317546261c1687c563ad730454a28b51453159143c3360d31d6cd91e15a2d6579069f940a3ac8f43c3365688f1d64fb2293a26ef866c053cc7224b564c206cd9426d8cd9a68f8818cd9a632413e32503314336818579b650a4e2055ac1ac42e508dd1928183e83e9426da9e5fd0f2761921926290d942758648a127619231432462942758a78a30610a313b31c691922d48f0648fa29e1f4938d24f8cd82d50f7dc28c6d8b523c34c9393e3aca164cfb102a1e34c5786988f834a9e568326569a64493e2fe77c629462760d364ce7a9e15e9391e10e08f2849f3ad136654d (by decide +kernel))
    (replay 9 11 17 0x30e73c645e714d14d34c77c779019a69d9033cecd866440db7514534b0b4a0db1995acf95d46a59b1913820d30f391f8ad036dc3e30db9ea685341a65ac9bb22f3aea46213b13b34d916de0530eefb7eb984067d91320347d6b26e14d514534b0b4a142ba814247d291c123ef3aea192d29872031297045347053986dcf26edfae6758cc9450eb33686ce0b4a1376dd7507d8cc9453a40c75cd015d45d4a295ac88f29a548ae08454c322b5cc66d031d64ec1a6cd96b07c4fcaea73d6b3368190b831d7542f15ae624e2ea878ba9a631d3b1d6e088ad1f0878c91d68f875a26f88f3a76cc813a31d7516b149cf1c182c2eae09d627682c32423c4f94275b3210353c47d270ba8c89619154f0e095a939f606995acd8878d34046492296a8983c8c93ac2c322a76fcc362d623e0b5a3f22bf30d8c89615cc10e27d0349c51447ce0aea0ba9e54367e50f6441a68f9149f986c9f49c47d0db328985d5c11017e4cc8f2ac29d847cad14223eb083259944ceb77d4d6fd93 (by decide +kernel)))
    (branch 231
    (replay 7 7 13 0x11310db22436cda9e1d22d45aca798a43abaae635647ca797305ce33874ad2c233661c3145691357c9b9610c0be6436c9a9e22a3acf98dfbca79d7391529704815a90c89995cc5cd610b0ae629a31416aa685a9d23154f2c22e6586654a5c11731738fc9961b7c5a5 (by decide +kernel))
    (replay 9 8 17 0x644644f88d59f3322322948eb5cd4d0e918e146648518b998e9d8648a13ad611012455cc914c523148a74840ab59ab57c6ad18a455cc4365cc8c50f2d443ad5821d57dab2d5933e44ed1553cad0cd93b7cd0d9f12c21a664c284eb094a063ac694baa1e25228a5d50f34c63be6b9864432266cd32654a4a10f91424ca9498aa78628698c52be50ac229e8fd736ad4d0585e50b539cfb16118a758274818eb57d0d83aca10e92750d9ce436d2a9e10e8eb2842847398a1290a118a739f6d2836c2d50d9ced2a26a7b5618e21e0a164ce753d3b0508c521e57df343634a645e53e20a79f613b31c6291995e3ad0f23e18a64ce7695615ac050a523a51f11f0e953c3aca16ac31c4a453dab2bc75b4a23e1427387ca9e21d48ab5a526288991f21d0c59144e9d2babca04789d43ca79f234a21e62a522ea25262a3e0d307b1b634d0f514d284eaea748638d2a1e5ac0ab9bcee0816a3a57326e1396ad9130e1456ad0e84e5ab6443153730eb590ea4564c26e9ca2a23e1bf10147d6b1ce3ad9316b6ac15a314eb106a9e3ca89b561a613a73a761e710f6ade50b51421d66285a8ba8f2b264e8c543c13ac99ce8fad6c8844c75889a0634c285157cc47c29e69915284874c511515a06993e2bcad11e9390e98a89b5623e24e3bd3b1b73022d46052744c47c9d88a8ad0879ba39cc516a0db0dd1d64395a15a3142b4dd27c27c8f16a93a26d5c0acd8f38f3a3e0818d351434e456fc9149651f22ac0be623e44c39ca122a87447ca784f9ce2850e98ad589d887862a3e44dab0a13ad750df91f16ac0922aea1a61b63150f11f3ac514ba8878e731436cb544dab81573535c12056a5df (by decide +kernel)))))
    (branch 223
    (replay 9 9 17 0x1cd35228a45485da516b2b445443a4cad28695274056b2d5397045d442e86d9379413e31c31d5f40479418f32a023829cb4a40a3bef39e55d56b6442e622643e79d0bae63368f903735913521cd13298eb98e70c3285e516a2e635235253c85d7331c7396ad2b823220c739ec8ae63561d273c63ae6e69f11cd6a464cb58f99cf66c64cef29e39a15f7cc53d936943ac9db2235673cd494f10335242ea79a6cda4e39e3ca734f8b2639a6956b1cf35247c6a50366c6946a59b3229d8a78cd8eb11f20266c75b2673e170d2be66453b5ccc7074b221a5336a786dc40de739eb9b22508b539dc15142fe7c5a5191115915ae6d28d2b266398773464439c43eb9b0e2e63e43e53b31da50f8b4a64bcab082c25fda581418e34ccd8e76ac835a98741f32845a91998e4ca64832513875a57c42d719857a4e4565d4c723f4a306a1b21b0c921b49d137c5cd6643365cc10fa4e28a3565a9ce8993366c3e53b02d5ab39c3ac9993b31d731135ad9181466c43c6993b1291a6818cd96b06ac9643ac4eccb0d986c996b57d270f931c6ac4b2994fcc36c99cec8bca0dbaea2060ad34c7590f2261a63ac8993e93834cad1031d6af881881abe8090f31dab6443acaf92712744d02a0d13b8f5990eb202c381d6404c3119a3e86c8098eaf8b509d88f91528a11f27c9d49c1d68fb0e3327e44ed0d93a35647ca29993f289a1e618749011de33621eb5a3e1f243d3b31c40c9d82849f44c778915f947cb56443f28f93b3cab0b260baa1e2ea584d30babce3270b88f8eb1e742e878a2a02d598e61c43edb86987588aa1e63b5621e3ad87815915cdcd77d4d (by decide +kernel))
    (replay 7 10 12 0x15e2be8184ea3edbb221ce53c5fdcd39e17312734c758508c539d4f0c71ce4ec15a26c5089f6dd0347c15a0ad87caf11e1f24fa4e18a2d4e744ddf063862a3edb94f15f73409f374c716b1f72d68188196b7ccaf0b5b0239ac988f8c50e92854f34c40c89887be664cb577c81532b9eadb820c54cad286e88a9422264ccb514f73dc114f1cf44c7055b0f3a268f919913456d288985084498aad919a3ebaa0573599 (by decide +kernel)))))
    (replay 9 11 17 0x5d4c39de49c9d91f66c5d57f04cda539cbf885da57e42bebf8af97f23ecd8b997f29e73b56f28336748a12fe2be45650b56cc85cc4055f6ac66460c266b99838ada539c49c2e6d5b4e089b5660c2853385ddf66cbfb83028ccbe2023d5f21e5fcef928a3e3066dd4f66c3a43364ea02df9f13221df0dd6dce78e6873d9b8a5ab02d6517e429e1d293b3714b7e7cb82a28db99b093b2223e37456ca2df856b56128a3ecd887987128a3ecda770292886ac99ca24a29dc0a648d388fb3646647c7dcbfb9669e0508fabe11f119a1b20595d1f31c8966c24e43e0569dab8c437e352314c3b9634a142ba8c566cc97c40e769437450ca2df843c22b28a4edf89d96b6dcefc0a1f7049d5f7dd5b1271d623e4edf315b12744dab77e058c5c166449c8798722b5fc3a48ab6e1ab57c29f1eb6e3565d46fd875fdcb0db9870b51f661d4f2fee5847db7115a3f79d7f34e0a2b6eb5847db75d415461c9b96a9c815e6e88198e47d6b5fc75b7f18b326a41756dde740a1752b5bf1b78a5910e5afe40a6ac2d47db4a26660ce753405a90f1cedfa9ad2c8a0569377ccc184e4eb56c61c56c9b8c098747da72fee5c0a2d632649c8193b29ebf8808fb1ba3265ac3a8c98b59a640c8157330e56a8a4542038144dad626649cc19f611f61c2bc4da1e49d5b0d321e24e69cfb53c26d372051a50d32b702abe8096a9cb7f1885fdab0c99cf5acb995b3565fdbf073a9e5cc9d85cca7be6b595b1811cd29adf8c395a37e734c8847cb50752bc56b0e9c8f98eb2337357f6ad458a5c14a60d (by decide +kernel))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2302 : Impossible (0x1000000000000000000000000000000000000000004000000001000010000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf479be5f33c5e6797ccf4799f0f33c1e6783ccf0799e0f33c0) :=
  branch 166
    (branch 90
    (branch 195
    (replay 7 7 12 0x26cc560ce98568e956c062b56c8a9e4ed73106c323065844e4b98ad745ab1d169460ceeb5210e27c3b8e69d122943245215b0eba2d4a4e2c2744d4936cda3e34e66cc19de1f626cee8d49dd66c3be86cf9c3223ed3ab674c56d3b66453cbf8e699b3a639abf9f63bc112c88e68f9bba1dee98e9c0acc8745068b0bf2cd849dcd865a547dcb (by decide +kernel))
    (replay 9 9 17 0x3be3a664ce79a947c73cd482845695e3bddf040de71f941ae78d595e3ea3f2d597520d3f2d2a4ee6815a74dcd49e0547d9b56c85c5d5e709f18ed5906866e334370c9f573d0293b1ab2bc87ae639e302695d3043da71f373dc11c16957304a44e8ad912c98d29a939eb9a3e0d2bf221f0285d5d304a5ab5d4d2ae657a3e326326cc840d1f27c79c5cc86d14b26ef8c9ba687a26d387d50db2673c66df31132c234e3f213ae7b368fba639ec18c9827dab34a815a772c09f15a4559374c73c0ee26e1f6ac79c8a5d320d43a139706293f26a5dd21d2eb0cb268f8d499b0d4a3e694d5ba60eea728f914a3d86c47cfa9f987c3a27e4d4a3f0cb26adbbe93b9a16143c738735a71cd40c27c7350f1cec9864ce7b4ab0a3e3967cc2bc2ea7d51f43c64ce77043a6815d10af3a6fc8f39cf3e70cb4ab9983073dd31cf47d9b11f72c34a452c99cb47da70f9a2939ee0b0618174c604d28ee9d31a73a64e8e7c32c9a3e302adbbe1f334ac9ac2938e7849ce7c327751f306d4beeaf835306b4a12708774cf3b3612774cf3b4e1276ac6adf3049caf13694bcee586acf3b967cd837357f08f9123ea5fcc517f72c3eae08fab52c18d48e98e0b5660c705737d460c704c0ae702b4e18e60ce58c99cf21e2c24a5ab396c89a90fb15b34c3148fa061f639e7351f43c1a956c31c879a947d930f99cf4a44e481a3ed5abecc86650315f6ac57c356d3863c2e79cfb1ab34e878638d496169d031ab1f67383e6d3887921921c363ef05abeef843da733234e0c757ddf8a5e75d51f64cb98f98b0b56c1b82ee830634e87bba7d4382ef9d35cc74ce764c352432e0ae660c60441ae09cee9b9e18a35230260cb982b4870750c24fa266298e3521f543a50b823ea60477473df54e4c539dab10f0fbb82e787dcc76ad1f0e78f99cf56d8111335221d644d4922b8294b56015e74bbaf99ab39ee09a95152766d4f (by decide +kernel)))
    (branch 167
    (replay 8 10 16 0x10c9ab644cd9a936e35269ce99ab0d59b77751f04eab613ae9b36cc8c19b71ab36ec89a90d59b7775992b40e69c13bad5a061d16acd49c160ca10a10cd8ee83a9a96ad5f30e5cca10e09a9285830d39ab57cb998733619b30efb96160cd323c61060c3db566dd9119136ecd9a91e43ec604d48af973306ba8cdb3250826c3d8af99b1c160c8731c792b4206e09a93321e4664d49031d4c10819a956c64cd4ae623e43a61da974c04f90f40ddd47c2068fae61d6081c3a7d5a9302af8569011d6c38879031d6b9ba6081b226a60d0afb6e6a5f507d95aee8fa9dd20d3ba7d5a95cc3ead487e4fab523ad73332332c3ba6adb4e10e17331c27d033ec5fce99a939dcb0770775cc382c0843c4fa4e1dddd47c6046058709f0ad13e1dd1f49dd366c2ea1a766d8170430261df56a583274c5 (by decide +kernel))
    (branch 195
    (replay 8 9 15 0x745a91a97743ba62b9639622a14662bbed58b08e5ba26a486ddf60c4546284e9cb09d0c572d1f49c19149c9d77c2b4205604d28d29e56ad273156109498ad4ba61a7396f281f643cc5694ccba621e1f574cef1150e7c364361f969e2b74cc31368f8f988a88ac330d9d366405198662a3ee5b9a13a18a6e90d8e898182c664c0b3633609f28cc517522a568604cc814c794165795a4eba693bbe09b47c695f93e61d166c3ada722b0690dbead4ab621e3a28f97f09b09d56ddf15b66439ead8fb9df60da94ec744fa9a90645b7352454af1d6d3862b9634a644e884544551f775a94ed73 (by decide +kernel))
    (branch 125
    (replay 9 11 16 0x6445155f0adb22322d5bca39e34e578315cb6ac43a57ba6d283ba60d5f87443a864c1abed2b5219335673c7057515f352a2bba22970447cafc1a3366a54574464462810e629cf56cf3b36040cc547de70af8af6dd5b69c56c8fb9634ed5bca33674473c4d98a11f744ad2313f218ae889b30466ce88e895a57b4ab98c886adf71a774d990e5ab6336e9b4a0d339ea2857dab39e74c6ace9a1ed38d586388a95ed39cf1150c713b28cc51d1274744c16dd910d39cf31c744e58b09d173cd395e15a1d4c16957381408756c8fb2628a18e62ae615e2b45149d22a31415a454206568772750db2693ba60bf98e80849d152b449c5ccc70c710ebf98ad581dd374454ad18aad85089d15e0aa4f89b47db7013e4e9828f84e8ad09f3155b1cf74d270f9a4e3f2e99e75fd9b08a502b6e6adf7094863abe629452fef39cf145020534a56a4eafbee5fdd17cd8307483c95a0f262a3e24e36e6a4cc89391f64c9d05511f21c6398aaf849dd30c71d349cad07b1ab30679c9b1ab3064398abfb960d4ae660d29043cbfb826a54540415e43c93906b9e8a95a15b1a960c86506a2974c3a660d2779d75106ab641a28b0cae660dcf02b64fa4eaf874c8a4eea1941adbaea8f90684d722ba64530dc32e784edd304f88747e0b1f91458a4e7c36878e991f72d9313b32674c22a462e9a052b55b6649d028c5528430c2e647d5b21c3b93a07730c356af91f2fe43c871e4c569dcd (by decide +kernel))
    (replay 8 10 11 0x6286289f3759b56c64c5d5cf0c56ac74ccdb4a18e275b75cc18e8f863a0219b35260cc722a5688f8c71d330627c69c1e5d313e8fa4e4e83ad1f09d0ad94623e4e93e9398aaf83baf9862862bbac9a3e0ad18ac08ef17513a04e8f23059b49d1f74c7748a8c56ac18ad5879ce798ecd8315e70865cf47dd308ac56315ab69d730d2c328143f28a5b720b2457e502b4e2eb0c914b524e8639270fcaea814d2b4e56828a478c21b739e93914b522ea24f029cf69c9d09d98121c5cc73d1f3be13b23efca0586da71e4c560d0f (by decide +kernel))))))
    (branch 238
    (branch 167
    (replay 7 9 14 0x6a46a4356664a10f9b366ac894e5290cdb221a72d42b64e84a48fb265ab36cc9a9064ce7a5234e1edab0e79ab47d9b64447c4ddab336cc86dd9b515392c230664c2e68fb326dd7537410e4e4d4abe382c18c191f04e86127da71830c747c34e664c382847b6acb50f294a722b660c13e39d390ead591f5859b31466cc888f84dd396ac47d9b6642e6cc9b75d4ad (by decide +kernel))
    (replay 9 9 16 0x16a1ba9b86660536e8f81b72b42b45ab328a8cc98ab08b98e798722417339e2e673dab47d91173326432814736292e6d5b82948ad9733563e63cecd83a88964ce79ab102ae63ce73d9b10db9a73dab2bcc3a3ecc83e674c606032e6e096a40a6dc518c70f3c065ccb56657520533231c73d3711f18e4dc1d49b8db98726e3c95e7d873d3709b95a7d8c0902b8238230e44ba28f8ad81d4ad3ec3ed7305ce052b473c9b8af2251f664b54541420ee5a87947c1840f2dbb029b84dc610f22c26a4753ec1e41843c9f616a1e43aa3ec398a9cabe102b4ec89a90e7851b56af9870d49914a464451a3e5aa723320892d5a70e798769da90628892d53907db6e73c23e73cfb26ed383edb703edbf604e787d9376ad910605ab0db8f2c99f6e0abe0df9cd10db9ae7abe36e69cdfb265ccfb1730fb23e39a77dab57c4dc4dcef91f57dbf2d59902d43c8754e59103c8753ec8fb8220569da91a70e69f6e7873cfb6fc326d3a3e1e569c73c77d936fc4a2df9a947cb5665872b5150ef9d357cdb856ddf0c50fb30e56a5216a43e7ddab47d910c50d39f656857c5cd87314dd0e6a1d1a78a5d347dc11a70ad8fb23eaf98a3a66dd730e69b73ecad665751a739e6dc2b62b657dab314315b75d5614ec3a427294889066cd588a89d64c56d8757dc1087a761132b65cd0f1154e55f664d49d25a85cd993522e66a40dbb266a4fb57cb998715b15b3eed58adb6e40a6643ee57b6eb9b369ca526e8b999b13b61c6a58309b8ee13a1371dcb56644dc1ec9b9429c89b8309f6b087d8ea6a55f31545 (by decide +kernel)))
    (replay 9 9 17 0x16a051b561469d983584c518213b6941f6af83edab3069b87da768a95a1014546a428cb996a0c72b5010610f213616a31c51b0209b31c4f83754f30e47a061123026ace78f29bab618e28d1f3141f65684496a8aa721ba272628ad060a8a8082fe809a93046a4b51a53524dc704d4b0e56a2a9d832663abe3a2704d498a10ea455ccdd3525a8f29a5229704d49821a9454ad05697316acc9a95d434a6dcd5abe61c1f62e628d1f57cb56452983406ae057451f22a0771e41e5733066288089cb06274604d589c9a960cc55155f08f873d9340447d156fc1de47dcd0ef0c095a2c24ea3ed38c086089d64c604c9b525850174c17537469c3c98a8fb56063b2673dd30808c522ae9b4e202202b0880a8a455bf5cc4546acc50879a96fd1361c5145cc39ed3a1e62b069d8c18ba8c757c0cca7293a8acd82528f91557c4543ad7311561d3b2b461c11f87d8760c2c29385189c94511f5847961d5f13b13b10327d270eb47da73141d340ad3a764eab60eb0ad13a879cf18a9d8a2856a2a1611734e514b6e73c66d813155f1cf1872becd8c388a95a15a276c398a275a756c302f390fa3f6dcc38c38a28c569df360d3711f26e06e86acdd77ce7a7230e878d39cf30e8fab630e3ce6acc3b4e23f48ab9b9e9bb363826a460873d612fe9b88a8c511547c22947c8a4c57455b047d2979ce78c726e1374a48ab7eb98c39f743a914d49d160d3957c6fc3bead91f2fec398304e51f3a6c88e911f585a73529d96a13913966d9109cb56356cdb3227660d75101199352199284b50df9ab23166c2e6462d5b365ab321812e6cdb826a4e918294a8a0e09a974c6a431c818eb69d5b2050b53521e42d53915a3052926ed5abe0772053e661d5f2e6ad89398739e39e9c9b747c0ad2d43c85aa72305296ad9b0c09d16acd49c160cc553df5 (by decide +kernel)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2320 : Impossible (0x1000000000000000000000000000000000000000004000000011000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e5f33c5e6797cdf4799f0f33c1e6783ccf0799e0f33c0) :=
  branch 181
    (branch 110
    (branch 219
    (replay 8 8 16 0x1830d5a1e6193910f3ea568a7939316591152028648f50e8e6c322658659b7945cc226d58afafe5cc304304c553d01432fa828456c1a2722722b54f0e90c315ac0a1e5344e44554f0e943e0d814436d59bf17374c6ac5cce943df58c59910f41a10f5361906093974453445687bcf0c8f381d4a13ac4e4af0e928c744c1219535e5199432faae63ca0eb068f283ac1af3934a31181865f553cb0b4a40a39a6961904b2608fb8c3ba6a6ba2d2c1a2190fb9654577487418ad5c7a865f56a48647d4994fa99909983aab6c0b370289d80c18150f534faae63eab0b4a2195343ca57a72327068ccbea29a0c343c7d8eb4e4fa829a61a1e3ac7d5995cc49c6ac628c343c3ea878fab7eb9b37028fa93b1938347d502ae6608d58e9c1a0af44c8150f7d421f029995cc35620543d737d59b2b5458c5c107539a1271de43ceeb9a202a787566c10f1e5017d629 (by decide +kernel))
    (branch 224
    (replay 9 8 20 0x8650e90e818aaf932a1f0c99b77599231302272272604c58645349cc3afa8cc89150f24547c915ab0d3b3306849c87c1b188d39f51f579c10f7d4f38ea8f922a3110f03ac519b68fabe5fc9b89f087b4e77bead59cf10161cc54e410f352584586657d61909959b56c3ea879011ab66c21ed5973272bf89d8fa8c313e87b4e62c62c0c0a1f734e584b9c0a87479cfb847d2739e2e657b4f0c90e8f390f534d490ea05432b0bea3ea34e1d6e79873145a8e91188ea608d58fb9733eae7864c4cb0cb9e43d7369d4d835a50af8c09a543c8152715f2e640a8799b3ba9c8d48f2a1d34ab986a464d735349ca4f7d66514d1a92e62be61cbf9731defacca56c3217315a1015cc5ccad1f529a3a45ccad43e0569c41a7d42b4d3c0a878778fa8fab4e878ad5cd991d33ce6fc31c7585a9f70c906a1943c3eed5887ba66fc7d5e75cda50c0be617349dd31f32e6df8fb9a71f582c3be6fd27875ab1271d30faa722b5bf21ec087d5bf10115a5cd5f1f70b9bee3caefa0369d0f6ae0566c49cdf9731f52e6d58d2875b323ead597379d7f8c54510f027cc0a1ed385342d5396ae0d6441cd2e643e1969c39ad38b583439a87bbac997f19339e69c43c77cfb89f49dab0f9b7e69c16a5cc61c0aefbbacd8e6849c87b9b068df83ac865e75cc618df875986e6a1eee830d0f0dfa4e3ee3a661a1ee6849dbf30e40a1d17ddcd0c377d0f7759b51629 (by decide +kernel))
    (replay 9 9 16 0x58475902a0d1872fefaa020d5862a1e47cfaa0314b360202e8b56a6bca093bce43d9314d272d5c1a1010b54e62943243218724e8650f5345688c6054528f43ae4311516a4fa72d5bea43218a454568c320d3020c58651f69e057741e51d649c77c0ad580ad79ce7ccb0cb02030d276ad4d10288fe6579d8112715b43c8989c83c9393154f1393bdab7d6290638eb6ac8746ae05102a1d4e514bcefa816b0c8c3815dd47d9b644d483bc6a5376ac61c9ba1710179d730e69916acbf8305a540ad490101a780d5f486f28ad6447746948a9d6d489c821e9c9276ac272d5abef283ca3a982d2877dab2fea2a032cc1a1d323f14580ce9a1b3eda90315732be49c2d462a3f06a030e8814fa9de16a8f820539eb9abe47ca7bba7d4a1039eafbcb068e6bea8088a9f529e0579bf53c8f9a50b527dcd834e91a70d3b22604336a7885ce7b56afb267d88f90f302808775913a24caa7a2a3eaa295a35674c322fabbe302694fab520c549cbf8d2a053ea878d2a3ee6a9b0c8695028d2a0543d06b4e2fe53c9b8eb1de3a6142d588ade743687b4efa8fa877dab3a64e456b22e884e4608ad26ed583eb0db9a77c4364ddcd074e056ac9bbbed3a1e074a1e1b631418a7d9429c8ad6ace9a9e47ddd13913729e326605cd3a420d4e474b9a7d8734e9bea7783ed5f24e3bc21eeea0d0e91defaa9ec887d54f47dbf8c599 (by decide +kernel))))
    (branch 98
    (replay 8 9 16 0x8191f21e1de47ca784dc87dcf1376acf3ae647d0f7d443c81887a9e29e5cc56a3eee853c8191f7d453c8fbbad481b717315b2e681b82878fa0fa23f06b522893e09d14447c1140a3604d597534a61dd147c871e46ac3ac6954f744a105cd1f11f53cfb21e2be47cd2b530684e86054f34c3aca110321e1ab15f21e47dc121c451e5f5404322704d48a353431c7906a57330ee88e086ad02abe61da97d440a6a5d13ea40a6a60d694c11d415afa84cce9b6e73c1dc0ee759428f84e8fc9f52ea39a7d5ab1f5604356fab6e3ca1e2e66a4e990f0d5bea146e59a947d875341f6d38fab0e17564db70e095a448a69f51912b4791a730e34c27cb51dd1a536e61df52bc83443322a3d775cf18747c48afa8eea0d73c2b4ef1dd1a736e61df52bc61d1f1e5a93a4c3 (by decide +kernel))
    (replay 9 10 16 0x8c4f2a0d15f26eee8c89069dd10f7d5a927422ac88694c893ee5873ce589cbba6fd5f17f2e618756cb99cd43d4510f23e21e21966d1f7354d069df5044b025cddd43c1cf69d0f1dd0fab9a87b26a6a9ecc843c8197330e0d5a29432c9a9ecdbba0c097353c6acef97356d0f7d41f76ace79a743c21e73da517377464cd59cf087b4e43e90dcf5cdf566d4d70483474c5147cd0bb26ef8a2b8272df5145775a920d3ea29e40ad3bba60453c53c53c8f93773631664206ee8835cf23ea69f570426e2317351f0c70df918b4eeeb2673d4f6647d41f964ce7a9e39e8f8d29f540a7e49ad329f573d27535c166c22a4fb52618352ad8cc981352a7bea8096a1f911f8c5cd352077866cd349c9bb5674c734f29bf2d59932219b77464cc39b77d5a90a78cd9b73a6e69e5664c88a789b98736efa8965dd73da930d150e920d1b729efa9e5202cc9a90638b50d596a0b9b3673ce956d0f15b0b9ab6cd843da714f79ce7987404d31f32be73cd59731271ab43c865cf36ead8749130f9b9a39aada1e5fcb9bce81bea10121efa90ca1d1e58c420287bead590c9d30f2c627d5ab66c21ec9841a8c4fabee63b5641a7d5cf20d0e7b56fab6e4327d5e75cc73c864796313ea24f0eb5639a22643cbfbea3ea8657379d03535c1514ad0e6b323ea79dc13520834faa1e4ecb995a2e62765ce0d405990f2c625cc9a522bea1931736dd0116b069dd452e08fab52a282d43e843c9bb9a5cddd3a6cc9a9454c1 (by decide +kernel))))
    (branch 166
    (branch 90
    (replay 9 10 14 0x3360a7c2ecd9dd644e8829eeea0d43c1d287b9ad38fcb4a29e43228c66cad47c774fa9d11dd3ea7455f1ce898738878e8a1947d8715b69c744eeabf06b5223e39a41ad4b4e5fc0fb64c64d132b610f47c7ccfb2fed5b9a34e39b0c87d906a3eee9d11dd266fb9136a55f027dab1f31cd34ae98749a539ac99f6d38998748e774c39f0c873e1f74ceea3e1cd3ec7cd1342e074a1f18beed5b36a7b322fe39e5fd7334a6a43e63eed28bf94f3eed5beac182fee68ad983814fb10f53c91514ae61738146a4c99f553df369c64c27c73913043c4fb9a7d59347c40c3ecd4a3ead88790e90cbce7cd148c0c0a8fae635264c452c9914ae687a9ed3bba43a21e1ce49ca310f23e49cad81434a34b0bb9a21e15a93c0b228f9a1718121942ed28bf873abe3e68751f6645fdab7dc43ad58604d3be6ee9f51f504db56d2c2ea7877d270fb69c53cef843d4f7ddab1f71df3a6a79ce3e621e1f6568adbeed5a3e1f76ac99aff02c623a614f6ae191f335634ead9738141f757c206fb9a747df31f353ddd8a59b70453c6647d4fca057051f09b1429c8e0a192bc2be93885c5cda7734644e697361d1f0a10faa793e2c25cc8f94f1611335cc8f86959353dc139c41a4f8e75fc53cbf90babe2bc47c9f03e93e5fce76a5cb (by decide +kernel))
    (branch 98
    (replay 9 8 17 0x890ef0ad47c79008a3cb220c710e3cb8280a9e03c89d0fa9d16ac745a521966c57ccdb6ea798747d013740ee1f4c10519862be34aa791f13a23e5690e30623ecd9cb26c793ec1f44d870501274e71ab3a669c735832e60ad1e42e62893e0f25cc9b3ec08a3c8cc93a05513a2893e0c1694305990d2ba60c127dab0c113a69573306e09cea7853c23c518f3b82146d5abe2062b440ca369c73429efab82c18f261a1e3ea15b2be5cc7cd87774734c3beb228ad87d8999ce34a87b061f53025d5a75cc1837dd751d33563a61751e50eb5734beaaf8b988a90356c774d59d357c40c7d8faba67458361e0d6a443c5cc1d68f87730c694d59a930e4d8274871a526d4f40421c1dc9f1030871de27cd49f6d3849c818c7734d48304d49f6d5abe1de3ac878438a33ec99ae63564624cafab026a41d628e19694cca9e2a9420a798774461da93ac5687e5a50a7b36cc906b52608998cc91f15f60473d1ea453026a57353c6a42b8eb61c3ec3ed832be352c399b49ca30744e59c12854f2e61f6d48af8cda1e3ec6a5870a798766c7058339c7926c2c2d29a903c9a938273a661f56a58740c75 (by decide +kernel))
    (replay 9 9 17 0x3ba61da927434cad834e699d26a51f21e24e31c19974c3a5ab69c6ace69d366cc1a1e1cd1cd6ac6a55b0c0a02e9b4e60c1f56ac49dd37059b34d4f0e6a026a5870d39b73528f90f0c703a5a71f53a6cdb826a50f021f0c9a93a6d387d5ab3a6cdb8269a9e3226a5875cc39641a43da764441ac9b321933a60a16ac47d9373474d7369c39ad597321964dcb21919321e2197352774d9b704865a93ec6a40fb31db70db9e73a66a431cd4ae661b4e35234ed59d31730665e78c50ca3edbb363226a583735031993528a95a0c3a02d58dbb0636ecd81ab2b621ec1c327d4cdb9a23e3bc878638e995e7d9875cca78d59732b5b7644087b56c9b9a30e0a13ec87b9a2b5d308906ae19734356e690cba6a794214f6ac8f8c38d3a9ee995acdb321f63ba3ecad849c8a50f0d31827d8e764dd31148568c164cfb6ad5f0c0ba656c21e43e326568c149dd32fe7db36034dab1d70c97f21e3022bc7590f74da711f1de43c432638c1056da7864af3ba7db6e39e43c21e7dcbfb5673c74ceeb267d8ee8ad8618af47e196dd9b5cdc110ca694b2915f56a453c3270c9ab57c29f0cb365ccfa8794efb566a428cc3ba62b621eb98809463ada71d3099ae6e092c9873ead4b0643a7941ab24f02bbe79c3830299974e3166c750fab321f666c834fa99b5cdc13521c1834382584fb0fb666311d4c1694dd (by decide +kernel))))
    (branch 238
    (replay 8 9 14 0x39e69c66cd3b02039cfb64c43d73073b2648ab9b569c839d9366dc119b0e78d39cf2451d1964e7b563a239d933ed5f4e59906046a54f43da71a7028d733ed5f29e29e0fb21d5f1e53914f2e6336adac2628e09a90eb18e1f6d387d94f66ccc8cc9a919b2e644832621e7ddab53c6a46a4fb1d15cd5f6641a91a9136c99f6af832687d14a3eafae6e09ba5a8c54e404db267dabe5cc915a9305451a73226a4645750cdb5221e1c13327489b912af96a2be62a723263523524f8c89a94dda702b6d3899b6e6fe31664c8848a30e5ce0518e7da72e0abe56856c815c102b50cab66e8c5102b82b99336dc30f029376ad5f0c080d256c0ab9c623026a6451737e5bf58515 (by decide +kernel))
    (branch 262
    (replay 8 9 15 0x69c0fb29ed3a72c886ad7f0d595b43d39664322a795b3522596a58307514f6a4c110135232270461da916ad38e09a960d3931429f188c8b7e6a40eb1f6adc62915c10e99331f661ca30eb18728c1f6af8e726c793145a8e91990b5704d484059917f17f3267db522b660c7d8b570475305a50c516a0b513961c3154f70416ae58644628b557cc390f69c64583734e90808756644ec3ab8260861c87b6e10c93b734b994f10cb9adfa02cc81cb6fd990d3bea5fdab0c71f97347d8875f553c40c7d96a8a59357c87514ae62b63743a5a761dc10a7ab60fb0af6dc63abe15f6dd8337e53d011ab3064ec6ad4f375912b5451cd056c9b96a2b656861d331f63ac754e5c11f537e0e977d87074b0e4dda76a515 (by decide +kernel))
    (replay 9 9 20 0xefb4ab09ba2c26286e9152b4584cc9733526089d9bf1d33569144ee1977cb983ac63861c49dab3331895aa28cc89db56628b57345162913318a332226e096abf8c89811458a5a70d598318344d876a434e5fc80b3235674da93042d42d5a91bf35260856a2a18740461da931575060a3e3bc604c89a90fba4535280ba660c2bc63ae64dc999ba1bf35656a2a322462cc8b9a45704d48b99ba4dcb5051ae61e40750f2619cb47c77b0e1422e680a6662a721ab19b79ce7914b6e8f92730e4dc4046959b4cc5a8998b51b70ef26e99987396352c185ab4e508c1849ce79860c7404778f6af880b0e1011dec3b4e3c98a36e72cdf8cd97316a21977cb9b0e30e26622ac395a3145aa72e09229bf6a4704d4b4e74ab61821bf23166d9918321969c432e6b36c89b70bfb36d48cc8b9834dab66cc1b226a53918206ad9b17369d0f3a431c608c99ab19366cd3a1e3266ac32669ce966cd3704ad5145fce787e4f9a2939ecd98364c5cc8a4734e0c62c9b4e5a873ce589d90f69cdbb22694e09811832fed48bf9c13041913a26a4dd16a304750dd08a3ca7262a9e0c1b0ee084dc9994f4ec404d3ab626e4ed8313726653d9b6dc74c4ecb995b69c4ec2d5736fc8c50c89bae639e2bd3366da509159b396336e790cb6e61c61da756c86469cd4cb2e98778d49f93a47e5736fd15585f5 (by decide +kernel)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 500000000 in
private theorem block2137 : Impossible (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144) ||| (1 <<< 182), 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) :=
  (branch 172
    (block2140)
    (branch 136
    (branch 98
    (branch 58
    (replay 9 8 15 0x1a62bc2bcdd27c0ed26c579ba1ba2bc40c9b7d52909b0d29a93eca30ef1033063e27db4a0d2ba230efa9ded495e6481dae88e88a2c32c1b4a33273cc38cda6e26ed38d4b5628a4dc63844d1f0d399158461cd39b76a55b2bc72caf87055b4dc3249ba3e4dad61c119b6a5ab19b2bd4f7d404fa261914dcfb2bc28c2268f98e4db360af136e8b063227044e5a92c2514d381428a6a55f30647c284c8a6e23e4dcfb028ad5936cd8d49c160c28a28ae7b363527058320657a9eee9f226653c5accd866cfaafee58cd87b15f2fe3825fcefa6e53c9b10197f6dce79f669419b53c9cb52644d2b96c1873cef9cb3eaaf99b1cb39e77d834ccaf39c744ee8e8b524a4644d49dd5143229d93719b53ca28a7a7206e9cb1cb39d6b47c374738af9d366d4f11f515a9066d730fa53dc111f2fe11f5ac9db0e53caf8e71e71d353d9b6a529057c9b94f7052911f19b5fca783750357da9139089abed494f19b15f29ed495e73a66fa87d86e8a794511314f60caf39c7db522053eae081f5374af66c81840caf39c39cfb6a529694c1 (by decide +kernel))
    (replay 9 8 18 0x5cc87856dcf4dc7d84f8e74cca7860c192a689cb066189f1dc1874ec7d55f2c2698af9831f54e44f95e3d843c4553769caf857a9e1a73eca7b5226e31ca2a7221e18ea788797326e61ca7a7626e44d5f19b13b61c43d8311357c31d4f6a4f97740d349c638ee8ef4ec15e34c778c75345844dc578c7665dd3eaaf8f634e027dab6655f34e39615b27d5f15b69da97d429ecc9a915b1924dc8798627ddd144ad184774fa8ee9f56a42e6d382e68ac0a29e4cdf56a4c91423e205732469cc313f0c8454c1c32746051910c915c64456c99b524f856c9f186d3864a8b0682b8c316b30e21e61d4f6a46a55b266fa84cd4f08713e43da714f09f3eda90d48f613729e69cd4ab64f9d213e0438c32bc4fab6d39831832be43c27d4f6a4f9774610c91c1814192e6c3221925269da907cc0ae0c1a23e73453c29e57c47d6b61c9f206d48c195f21e47c64537035b4e60c31c87b3664431cc390f11530681b527054f3e429e4cda939ddd08f95b3e4738e095b43c1335ac3bd3b15b69d9932447c2e661cef1a730e30eb5a3e11f5ad0f30c1873bc819923a666d0f53c1de8a46dd6b0cd97336e61c0ad395f11f2063bd870649de19281a9e1b75ad0f56c99832640dcb53c999ced4bea2893a26e23e23ec3b5260c22a4cda9306738d49451b730e13ec9b9a4dc73b9621e83411f1ced493e43ddd1150454fb2bc60c30e9d98347cd36a5cd69c1b7382288e743c27c6dd0f04ea1ea791f1ced48c897f17f2bed48e772c4dc6188f96111527d3b1995fc53c3bd3b027d3b34d1f1ce0af1a64fab6d48b9832270447da91449f5ac40ae099935239e30a7687b4efa83bd390af39cc109b90f30e39c73473b962b610f7354d69d9910f7442b706873b96774e8b52081ac27c5990f8b32d585cd4f040d5b43c77b6e39673877857a3ec3b5208f90361c6a57353466440d871996ad3b1610a7a060ef40d876a55b69df53247d (by decide +kernel)))
    (block2176))
    (branch 118
    (branch 232
    (branch 155
    (branch 157
    (replay 8 8 15 0x5d59b2293f2c99a51bf32673cef8db9df5adab0694f93f25091495ed383a8629121f55ac3cb1e879502b565ce5169ca166422a1ab79575284c91a5332bf836e40ae78b5be6ad869df360c53d14889b9ed58899125790e83c87d9451e8c9c524d88351eb4a17f466f391e8a7ca2d5a297d421e0ea75b4a45605285a900a12bc69b6e36e66dbf19b6ad7522a30e694db8b09cf6acf964436eb597f101869c3666c3ee0b0d323c3edcf1e740a66cef56c49c734d31d68fb4e06986d86344caf1131a63e6778db39e47b4ed581a63265aa3e11536c47cbf9a689aeadfb321f31a631c7592722b028b08c19ab8f5a56a4ad (by decide +kernel))
    (replay 9 10 17 0x1e73ca2e63531e8bfc0a161285e53040a1665e52b43525683be8197335236e79cc32bc759421d630cc55d42b4285758a423c23cd4a3e13627dab0d595e1b6266578c31d68f9121f413e4486187b1e40af30c758e59368f875b567c98a34a3e4224628948c91d65093349c738cc873d9912918ac9975704e5827d931d6d383ce73d9330c69ceb6951f0f2a520870873aca10ef45218caf69c2245cc7794264836c8f9361123ac9995e9c8998d31c10d32843a9f61122663a98a11e2243c8318ea8993ed58d581e786cef8c544dab1270db0c657be618a21c15e278ea18ceb1a6d3862b96bf90ea291cf26641a44c7db56578e70af1d68a51f14520d1ab3e30ea2a22a4cc8f88f5cb6adf51ab396d2942d49823321b7284c50c539e6a57506d850b6e695e737e3acf91611a61a6898c88629a52267c9a92bc6447c8f887cbca7d43bcfaa2a69477ce79a5644af1a60ea759a9285ab1bf1bf1b6608d395e326618eb0af13630c75b4a15e3ada947cad5ac8a4694baa523e28349446963d8147cc8fa513e30ea296a46a426c1a68f90327c7d518a0d2bdc1114b52568618fa452452835c120d452d49f13ec7041a64387048f10327cc310f2063827c4fb2bc21c40c304fb27c206479860f930c304fb2bdf369c5d43e6051c17d5ab1f1694c54e583 (by decide +kernel)))
    (branch 156
    (branch 98
    (branch 193
    (replay 8 7 13 0x14f1035cc47da930c53cb9881ab62247cda905ad7347ca797f080d1f7cda91f63d95e0af73c3ed7f17f16b77c815068fb73d0f0b52fe77c1e45ab9e0c2c39cb47c87030a021ba3244a4d347c2bc225028610fa8fa1e192304fb27c13b43c7d84d83e4fb3be3c86120573ce5a3e43840d4f09393b5cd7f0d31a736e41a28b14b9eb9919a0361d1f14f20d114b83029f173c814f8afe7d8f606129e818e78b51a61851f07d14f1b739ead95e878309f64f98e1821823e872ce0a9e3826a51f2fe3c872c4fa3e44818e3ad1f2243967054f23e5fc7926ce7 (by decide +kernel))
    (branch 157
    (replay 8 7 15 0xef1ec30e30dab0699a53325cc40d8720b6ac2e677c0a30e5cdcf30d5b23c05ab4e0f27d83adcf5ccc3a3e6d830cd59332bc6dc998c89f56acd3069b365a9de4381848711f0c109b1e4fb1030f2778f66383be146a78cd9ded3ab621e66c69dcf0a311ec389b09390f69cbf887928ae6e786d89b1f335251b0eb5a3e2d653c26ca78cdafe7d82d4698a31368f94f61c66cef6ac571330bf9ded581f6bf877a9ed58c3a665780f2d4a3e11f22447cbf94f1e5ab26ce7 (by decide +kernel))
    (replay 9 8 17 0x39e27d4f14f19173c336818eb77caf08f29e19b19b32269a9e2e615cef1f6578eb6ac3ec324452e78ae618639d68f826d731f661c1d6b98fb30ed58648fb30e8fb962020f2d29a903a8d327d0f0699cf43cd4b0e0e69f534a87b6ef393304fb4a734694e7b0e7743ecc397f79d0323139e694fa821caf08927d270fb2fe3bd876ac79c36c4fb565fc1f56ac57352c3a3e13e40c15e40c698aa069b826dc558a51f1f540a0dba3ee0c523a8578ef0af47c1ded5a9e10f0fb53c779cf56c9986d8eb0bf98799477629704d4a3e438f2cd853c1d61d68781f49f10e7dbceb5a3e09f3ec77828d73119bea47cd30af0c127cfb1d6a7b561b628c698699863ac11f1e4c31d61821863c9f60f23eda92bc30c1e4d495e1123523c9de1121f49f40d5b69d2904d83093e1de3363cac39cf23c4f8cd83a8793ecaf19b6a52709b0792bc01f503734695736dc182dbbbe6a4af27c40cd48d29a9336b9b9e87ab604f8873ec75ae61a53526189f16aad8618571dd3e2452f39871ec4f8704c32296a464cc39cf09f34d4f06d8fb2fe79c36c7db9e43ae65a83a8618d32243c936cd85ccc9b3615e3ac3ad0f0610f239a3e9f6d397f0f89f63825fd14ae6e7849ddf0f29f13edcb61c775a95ad1f1033529983ed6b10f1cf3ec75a3e2d61b672d1f1df08199b2d6ef869b968f8aec385a8224c32bc1120d4b36818f22065a881b0e0eb53d0f30c8f0609ba0c25a8609f64fa4ed5a9a1e729a1f6e589b2d68f81b6b99cb0890f272c9b53c29e224af13e35213675b96b588f9a90eb18740d4f08f93622440c7585aa3e47ae6a6b56079112a796b4cce7 (by decide +kernel))))
    (branch 90
    (branch 128
    (replay 9 9 16 0x4fb5639ead8e79bf19979cd58df9e73564fa9e29e6a4814cc914bce6adcd30e0c21e49f0df9f330e73d028e6bce639128f86acf3a9e224e70322a7961352f99f60d669877ae63ce664c388a6031731a70db9e1a65cce798777d5b08f0a791e73b5617339e61d5b19b6ac6ace7224af1733562e661d0317f3567d8b998747c6ac449cee587d87d8cc9ab53cd30939a661c7d8c39cf37e1992b5e747d030c9b7e79c998cd9ab0af15b20547ca7a2966dbf49c3261f6d5a9e20d1cd8647d4e0c528f8569f6b9879cd5a3e356579148b9c0a0892bc72c66ddf23dab49ce7ab6d39188e0c52c39861f32e62e6e5866d2734e61ce7ab61cb2fe93b564ccfb0ad87db7e6ac66dcf30e5fc73d7349d031a53265cc694c399b3566e8d347c9f0fa9cb4cce74a434b06899bea0f3b527c5271bf39e3e2c3a3e1f11f13eda511f24e3e27db9e3e2c395e3824cce7875830d30d31cb1367d95e0efb9a698bf9df39e93847dcb1f137eccb0e478438d49cf077dcd69dab17f6fc56d9923cef1993561cb19977c64cc1b9e61c8f0e5b5664ccc9872253339d3b (by decide +kernel))
    (replay 9 10 19 0x66cb595b0d3bca3527c5cf4ecc185786fc644d49dd5ad03073d5b69ce599b1f3336694d4b7eb9a9e336998874d2b52c18df86fd9934aa78f8afe6a53b31c7947c5a508c4c99ab4a4e7b8239ed49f293847821cc7030caf56c99899ae647a9a0f921c4cc5fdbf1276ac8f4ecef1a506d9a531d733061f661c136639f2b58fa9cd1cd6ac5ad8734ab0827728c0a1bf0db69ceeae62762e67756b13b61e518744ee296a42d679c187704d49f23a8694e78b5b0ee0914b523c98e3826a4a68e09a91a91e4f927647818c790d33064a28a5a90f25787d8d2afe0f2e09a920545260cd48815c14526a4753e49b1292296a52727c452e09a907d961352638b09a93bd3b2d613e93ec0b18a1d1cd8a5c13529490ecda3e1ab39e77ca7ab612727c61ce7a293225794f3528f826c61c5ccc3b3657ab64cc1bf34e579cf704d4a4e39c4628a5c135238227d70469c62173406e0c52cda3e9488a4cdbbe7c42fed5b5234e39e3bc738d29a91ce8fad65fc0e79868f8ef69c73ae60739036fc5fdab49c9988c4f947d9b7054d05fc6a51f96518b82c18d59a54ecdd1033362667393b1cf1b622973d9b0db43c45243c631a61f72b44ecaf1366db0e073d9134a6a4c188a4d495acd856b0e6d9f29383226945cdc1996191931861f3705038c464456ce79dd706290a7b365fc29ecdb2661c0e0b366fd9330ead9864cc15e66cbf9b6b9a9a3828a42ea73cd28f9866d9179c8a5cf30c34a73514bce73d9343c3ce7cda739e774e5ae693ad61c1965188d4c52c18cc8df9a621e186b98cdb4a336dfa4e9d89b31c4ec999ce8f8ad91f0e724e3e6578a36ac47dcb0ada1e2061b68fb36229352b599b61c4cce70af13651423e61cc31ce47ae6a68df9ab0d5b225cda70579cf356b0840da713313332673dbf0ad9a639dab5848f66d3b3bc89 (by decide +kernel)))
    (branch 100
    (replay 6 7 11 0x1a511526d1f11507d11e18e4db4a7d83ecad15b3264d97528a0878e764c99b4a66c69c998dbb7eb991e77be22d62ea6ad3b11f0754a447c2bcfb03049b47c3e23a8c13ecc70a30af0af6ac9b39d3b69561 (by decide +kernel))
    (branch 96
    (replay 9 9 17 0x81837eb598340c9da4e37e5cc40c514baad61e55ad276ac69440c795ab16b33661caf5355b0faa8a9d98343c25260caf0b9b0e9d8b9847a76938c18a2ad628a9dafe37e37ed5815e93b562fe6ac819275cd6b15b0af24ed5b364ed4f37422acd89399b40c30e73c3ec0a17534a3eb7e14f24edfa062e6998794645cb49c5cc66c73df5322698e09bad38f294561c61c7d6ad6b034adbab61a55fc5d44b3069f1694fab26df8815a52ea794fa9029752337d439a7d57f795a76ad0f1272662ea23dbf5cc2666fcd58dd5d59b4ecef259452452fa869c3a66c34e5fe592e660ccdb4a3061125fd9b19b6ac34c6ad873368a9a58c46a4c199b07d6952907909d92934c5149d914a523cb3617f27d8326c33270461c3bda7416d58ccc0a79e3119139a8a83eb4a18736c75902901bce7c4b990eb37188df82e680e0543da735679ccdaea454dd5ad1f053c8fad660c7584543bcf8b4a1a9332df8ef205306462f8b4a3498e9d8f88809451a47c42e660c51c0a7c4696952723c8c4834e797f1a739e5fd9b30e9d98320d4a466d151271873366acc19a90d59dd3e260da95148a8f20b99dec88ea32261c7d5ac4ec1f479c755ac3cad58cdafe0fb069029e76a479118a76462b5be241a7c583694af053c7917f23e8a52966c1bacd80fadf98e8a86fd0db36d2a7624e27615e794f89cb6ac276ba9a579d4f11534abf8454c711898ed28638f22ea6a4d28fa8fad611531c8c4834d49f131da560c9b19b1152eab59830a791f24ea6983694454352a286a529306d28aa3c86e8b0906a056a4f89836947527cfb14f1732c21614ed7f1bf3564ecc1a9e1a91dea294f0ef11e53cb08eab59ba3223223070eaea1872fe9d98369432277851b4ab58fa29e3bcb5866cb59de47d150b0afe27660d4f0b99ab3bc28d1f5ada5224e7 (by decide +kernel))
    (replay 9 9 18 0x13e30e60caf2e62d666d4f19b276778b59830a2a06cd9872528f83ca26dab127023caf49c0f92bc8f0d6d3b560f224e1acaf79d6b252a783748aa9e2e66acef4ec34b0d9bf2e62e666d292762310c26e8d4a5230e8a905a4320586c86df330e79c579276956b47c53c2296a5f534a8fb06878d28c1a2a2529389391f352454758f22d61e4352949450f9694514514e7c3a6958349caf3ec81434e80a521de47c2fe9d8ad88fb7ecd8cd87906b224d4ad660caf01e52966c11e6a4795acc193ea29a61de61c3226986454f39e7d98769c3ec3eccda9edf8cd9872fe3ed33086da764c64c7db4a2b66fc26c7db96c386a4790610f318b368f8e78759dd39eba90cb4a43c998ee8eb1df5143ada51a51b75d4e7b368f83c9a540adfae61a72fe61d030dfb26352c3a3e3526fd730ef2661dedf9451cd39e17312780de56fcee8e79bf2fea29153ec6fcd49dd1c15151f66d290d32e61915cc3826a4c8a0669a9e37e115115644d29f53ba81880ae61c17d4d297579d4f1cf06eaea6949b11521c26ca28f21c11755cc4f8c228a3c9a9173694af56d0f1872e61b739e878878f24386990b8f8be669445469b2266cc3a0621e2026a54514f5d5736fc61c4057310e999de2ea69445449da53e41deb98c8a9e5142e67cb4a3c9f60af5ccc39a907c9cb3e26a4793ec8783c8fb1ba03ad7330ee08f21a51e5e73e5750d49f63751547d6b0dd1f522a6950f102b52694fb114b526951f60c694df88a9a5191352306d28f27d83ec7d50f1d6e099935245461c7d80a244be673d0f6941e49b47c43c7c82d60fadfa1e5cc7caea1f6d28f266cef4ecc7 (by decide +kernel))))))
    (block2217)))
    (branch 238
    (branch 212
    (replay 8 8 14 0x1f12723e31e869c87ab620536e27d1357c4e51f14d2d64e54f4a443c40d4f13b43a8a51f58418736f029f369ce7894a7218739e94a9a23e1f639d4f26e13730e94c0a23e4dc2d68f9371cee790cb0e26ed5c3ab0a2a3be1cf0b90b88fbe6fa872e457e411f2865117330ef8c3a0b9be679dc18a440a2bf14b8223e44853cf9315390c398312cb824d96a187706291ab0c3c5233237ec38b5b570e8c39ab815c10a6b7e60c61d6b18319b3065cd1f69df303c98a27657cb586adf55ccc19422d660c47c739922e660c9f275b715b33657dcf944e9229102ab660c276c398334e3266ad5f39e6dc6dcaf9834dca118b289f130545 (by decide +kernel))
    (block2237))
    (branch 250
    (branch 248
    (replay 6 8 10 0x6ad0b8698c7875456a466c3ce6dd1f90ec66466e79428990b921a2732843d32b7e72c5d48a8c566c43a8f8b58e599b53cc519b44dab32599 (by decide +kernel))
    (branch 212
    (replay 8 8 13 0xafb563563ac949615cd4d27648a12926e75ae625948ab99374ec61d5b69c4a43ac9dac24dd8315f2768fc56c9bc5647e4dd831732be6ac8fd19a4526e9d894843d3b5849bb06e08af8758b988193957d5b057cef21ec9a76d391eb361c169cb0b070d8f388cd148cd97f2295ce3f535bf0bfa8a43611f86c5fe3f452dbac24664b31fa6ec1be6e689d95f306322b59374b21617e42d687cd39155849cc0b22a3d4522592d6b0922a59122b5643a73b82336229915916fd4d096522b0e2fe486fbbcecd8f3a1d64c28a2d50ea9a3149bb56af879d9b0ef29e22947d6b26ef999309d92ca06c39b726e4b2875148698eb13e9bb26adb4f0cbbe4b20c89ce1759a55f26e3266dd617e502c8a8f45865114f23f69c8ad1fa172c2af8e726e25940ab0c8a2c239e51865cb (by decide +kernel))
    (branch 224
    (replay 9 10 18 0x1cf1df39e69c32c9885ce7c328157369c7cce7877db739f02b362b61b739e81b3619b40c6990f5cc5cd3b1ce2b64ec39c9d8eb5cd3910321e66cef80b531d5f0f9ad669a0639c39d9b53c40a18f0b9f343c60ae67cb7e08fae61011df39ecda06af8af91f19b53cd308995e1b6b9a1e39e19057e1977cbf9733e426548a87887cb2ef97f0ad98634c57ccd95a39a27cdf99b40d1f06d8eb2068f8e75cd396ad451ab20d6fc1ab66cdbad63563ac36eb5be6adc0a7349654f132c364cacd87388cdf343ccdad61d65ac47e3e719a3ecd93b19b073ad715b568991599b4cc57ccd8644f989d9f331dbf43d5b132c368fd4f39b0c857c73442e7cddf8159b07ce0577d0f56c53ce687345ace6abe66d1f0af90f7357f8cc2fe738a791343ccdbeed5c62cc8ad9a52191a743322bf210cb3643d5b37eccac217f11fb366dd1f08f95a3145aa7211f27656bce29a2b45fcc994d15aa79617e43366fd3b19b4dc66d4f0cda9ebf8a29b70c54dc3ce73d931cf694db8d59cf4dc79ce79a693d4f5ac6fcd58bf921a3343c226d5c5647d6b2b61e736e35679d933e70da9e0e7bef218d3c6634e29e56c8fb6e79e2b15f17f8ce175cd4d1cb26e19b5ccdd0c32e62e681a022e656c18eaf8cda1e21e79cdfae65fc57cb99de9d94f1731a710bc0642e61e336ad5f36e40a6dd9b47cad07789f29e4ddab08f94f1547b05508a3c98a9c820529e61d5b31461d0b96ac0ac30ccca061c9b9b75ac694c9afedf9831a737e60d4d1451832665a856820680abe39cc39372d61d2032e634ead9cb30702a7306cd215f30e4ce69dcf5cc61d610af9bf5cc79ce59df4e4a796185c73c39ecd8b58ef97f7cc3145aae6d3b0258473c23e2fe9dbe6d3a73029f991529 (by decide +kernel))
    (replay 8 9 16 0x2523e65cda73965861906fc23ea2b5618343c6ad87315015344ec39660cc553c72c79c186afa3e3bec18cda9edba8a748815b7585cd60458439f029e714518a5d49c8ad6ac9b89d866c759e7356af95b0ef2b66ad3b23e18a9baeadba522c247ed3885d5f1ce4dd28b964525d447e4dd15b360eb2b64ed9330efc8c3c0a203456adb9ed381428ac0a1d2a29396ac584a29296dce5b9b0cb2230216b2771f88fc3643687d9b1a75fc2e64ee3f15b69e050e92725fd1f89c829e4dc8fad65fdf38fe0d436df8748a696b2fe3364e428487a9afbc0ad5c621619661902be272a785fe335adcb9961979599 (by decide +kernel)))))
    (block2262))))
    (branch 100
    (branch 166
    (branch 204
    (replay 9 7 18 0x5ac99a3eef873cc53f2a7c8a105a1f916197d5a903a42bd4f16a949158f5cd08fc8a11f15b26662c8afa834a5ac8ae6ac239666c9983a493b7e8a886dd32661ab08f8ef2063ac2a94213b3bc7591e1f55b69c1f4ad98772cc51f94561911f1f3454e988a8ad91518aaf8fc89dab6878998db85790369cc51f94554f02d6748c569df940a07493a2d60d5151f7343e68f91511f74d877765115f02750f3148a827640d613148aa9e4cc66d1f6dc11540a4ec3ec6e8b098a3bd0356c14253d154cc4551f66c19b53c7da6618a3bc7dab630e6dd1f2fee584553307789da1e62ab63ee48b0fa3efa811516a63b36a788f9cb5fc938454184c514f1d244b36878375750fb044bba8fa2a0f947cb507c8c31b62fe81a4e62abe7d5ab0835dd47c8348aa1940a5855b04545aa3e25245447ca798a818eb57c11ec987d08fa2a146206578eb0aa629427d856929094a053a4b508911f3be3aca14543a44488f93b1b643677ceb23cb084f8fa62a1ed5b4ee68c388788fb0e7d47d42fe87d1f454c3b3624540a7d48aa3ed387786988a9d643da71f50c31f68aa4e9db9a3ba21e21ed2899b0e34a61d27814faac2e9c6230e3a639ccd90c9f55ac10f30e75bea6fc7d5035151f0fb09d206cd843a4ebeab598a33613a738c384e9ce62a6623e0d3b9ab594239c15caf8fab0e39cc51dd0e6a0569cc3ba640a61dcb09f3a6df84e8c39a540a3a8d2a0529e27c551ce50853cafbba24ee5813e2a8f639a73c53dd31dda708fba6c38e7314fb455f1 (by decide +kernel))
    (replay 8 10 15 0x1d337e1155ce190dfa190c572d734a48c5df3e20dbbea30e306a79f50ad18a0e91f69393a2768f94f6dd9b3960ef1f63accd8e92742b4274e94543364e93b4527d418e3be173971e987405bf7e433660c66cc1a1e23f60c8fd9b6ddf524547ae591fa450ad22a0ef85dcb8f5bf4a5cd0629f1695611290b99031d6a29151cf1873acba91569cef8315a52eae5c322520dfc8afca2943a61c7343f2b9b7e61d1f515dd066e173e6c08a2b5630245456c6ad6b5158734a21e4cc3ace9b0e24edf88a973040cc522ac3ab6d38999ce1d35cc43c53d031d6d5915087877ae6b08b09ce62ad6dbbea7c5a9 (by decide +kernel)))
    (replay 9 9 17 0x40434ab093913b34e4057537434a2b672c9d86dcc3b52c1beab087d5613069c98a14214239a7d89395f74c6654f5d49c87d98729ed4a2a1d223e30647c1f323f14c3ed598ab0853c5aac20a7ae6d39d240a35640cc09d211eb098a27234e74874874a6e77ca7b7e0a13ec1d2e6a6e044b9e748c50c31d618e8195aa7b561d21d21d2e6b56f2a2a40a3145a90c8b9987814356618750f60f64a30fa1d30e5198a462224b54e4b0a3e074b9a34ee989b9df0e7a6e1df3a52774dbf251251795870478d3839afcca2e793a748db8e6b4e61c1cd945f973c61ceb2b54f45426ed38e69df20569c3ec9bb56af8f29cf1a73a5871a73a61cf23dab53cc50e9ae639e13987db70e969dcd0e9ca2df86382bc758c50eb275a73a434e74b6ea787965161d1f04798ab0a76cc853c53cfaa1d40ad3a2a26e36e315872be60d450e907d90f30647ca7a7662ac2d4bba272202ba8454455cb8f472c8f5b718318766c5adb7396a7bea748b59a71a753d0c860ba2d282d4bac7a8640eaa29069f520d734b9aeae8864dbf23d69c23eb5902b4e1936fcd3a9e5cdd38c59907483a434e6dd7330e779037d4ad14f0b5beaa29ba3163d018b1ea45515f51a7835756a46a47d5a558529 (by decide +kernel)))
    (branch 124
    (branch 181
    (branch 86
    (branch 110
    (replay 8 8 15 0x3026ad5f6441878155f064cc757c604b9a0521940ad5a4e94b8208947c9955b0d5a02af8578d3a6e34e26e43df50d598635657b36a78865931e770431c745376ad5f4a5990cd8faabe61cc198e6a45cc7dd9b332a688f9992c280b4a08092299979dcd864865e5069d0f1de302356d2a3e49c604c19ab33661c6acc399b49ddf1016ddd10d29cd0c724e18e3a213b18a4eefb368fb33028a68274cca4e127664d395e2be69cc390cb9e6dd0319943d5b12710ca0549c8650298343d5b77c7793b069cc3ba2e087cda721d40aefb520d3c0a734d4849c13a93bbf02b36a6b328f847c6a5a7202cc8665016dd4f7d575 (by decide +kernel))
    (branch 155
    (replay 6 9 10 0x694c89a919135275ba20c1b561d4db0e8b4e694c081dcb98c3a3edfb361426942b674e05432c0b6e1df34e30261c87b7ef99b76a4c30753adf5 (by decide +kernel))
    (branch 148
    (replay 9 9 15 0x8fbcebac623f233273c47de73f2bac320db9ab1bf1ab3a6d3a3ee6b321ab8646add1644e0c0a205357189c10f39a743c29e57cc76ac74d028f39d38640db14f37e89942cd8af6ad2721d0d5abf0c9bf3ce35693a06c8bca1991810878af57ca79276acccb22f28ccc0b1e836c9d83826a4b536d1357c15f27c13ed5a4e3563826a55f1ab3826a55b2bc604b99364ecdb2053ce4ecd5880ae661a1e10c97f21ee6b32332875c10af186875a947c61c4edb718e3064ecd5a1e77836df33526641e747c9d98ec98938ef6ac20b70474da9181352455ab31c93ae630237e17374cdfa4ec9849d7373cd586fcd598e1f339e74cd59b693a3ecd8664c09ab36c8a8cc98130d0f08a8c343c604d5b36dba9efa836c638ef57c7d90f30e051315b70df9b7202e69e566443ae891e9d17d5a90790a22d46660570437e352d598e37e6ac3bed5b4e878878df9f693869d0f29e21e3ed2779c3ed8708795f6acdf843c49d5f6ade51e579d036460d (by decide +kernel))
    (replay 9 8 14 0x66449d9b0eb0eb35647c47cd48eb60d5f05cc7db062a93e16a81436d0f1df15f6a41446a44d8ea4f87d8f66383d85aabe39a74cd4b0e8fb32057c7790f56c66c3ada73a68fc32d28618eb7d40eb74cc1a4f02ac26283966fde50eb74da50fab026fc6dc3add337ed2bf23ead4828434a1e1d643d5b23e7d50287e4c33eadf90c9f50db1d6c3ba6cc82bcc39f63061f6af8145cd0892d4814fab528f98e0fb6acc18e699b21d6a51f49c15ec38af8835a93ecc74ec22449cc38f20af942638ea75ba28a8fc9873ce34f188fc849dd330639e7e466de747d758640e7b7e61d913030cbca11512761d911b730e8c464619604186ad9d30d3a1e61d3b0e69e766c74d8747d998144540758c3454adb9aa6b321d630d0c90c877e19875d140ad49c11e56460d022a57866dc147dd33066d8eb1bf6643a68fb5224e57c36e6a55b30608096acc86fdd13bed4a3ec3a7632237e37ee9b320c36fce9b521913a68a86fc455d3665b711519930f0ca056a53b01271d6cc9cf4edd345473518918ba68641d6bab821d3865a947c43674d3b815a71c136e30e6dda960d0f7d49d (by decide +kernel)))))
    (branch 110
    (branch 250
    (replay 9 8 16 0x1a934e3530c86a55f0899d3432e69a95351f1e511f7343a6c39a76a48652281f324f0fa176acdf90da3f79dcd8c59b4a439a9c8df8f2b5674dd140474c49d9b11f43243287428c9cc0a03a93947e055d4b0b3620d745016644d279d390dfbce6ad9b43229a4e61d18739e272d5c0a1810d5c62cdc0a865756448a49961904ed877cc4e5ab30302b52ef87dce79872ea665010915392c26a528b4e2729bbe63ca14d306d39377cc584efa0373e190b9860d737ce1996429a4e46a4ef95b86447c9b9a539e272c3ba706849d4d0af987405452694a2d49376ae1d21d080abe39c879cd1011ceb98d29995fc6651f86466477e1943a94894ac2f38b995f30e2726a4d298343c43c34a9db0ead82e6af8b9a0348ad3922a5161d392694a2d4a3e09d34ed488f9834e537030d7347c22634dbf49c17357dab39c13e93813eb9a4e69831dab1467387cda914d1462749da513e607b16a27451a3f15ae687b4e1ab2b65cd4509d06131456cb99a628d3b61d011271276942e693b9e2be1cf44d456ac272d5b0e302694c38d2b4ead8ada6e12715e9c843cc30ad986578618c71812bd7334aa6a3ecdc0ae08d49610af98713a31d4577cbf821ea2a76b98cc85fc1865788793eef9a944cb9a8ad58af94d0b99a52bc69a76e98d499953c66453429e81abe2be61cb99a93be53cc35146a4cc8cc9c13530293a0cca9e39a7055f66c33666619352d398aad8815c12056a4584d49cd8658311f98a35674c3a57323143627d1307b3150c90cbcacc844dab1462bda52196a486441b02a1d9a5c14a5b7 (by decide +kernel))
    (replay 9 9 14 0x6a48088faea08182aa4f0eb3236e21e1ab36ea791f31c73c745b72bd011913323826651f79d75864534b088fa026a4644e0bce1732fee09a947a21e49c638745012bc3a285d0f0ba987744af1b72e6cd8cda3ef3b9b0cb4a1bf40435680a31093a52db85ce192191e71462bd734a5a52192196fc4a5ab64466d0ea3103151f5cc47c21ed3b5634acdb9b0cb82a6bca0c56ac584d494f6dc644644d4aeaef8d5844c61c8798618644ca36044328c59b49d9134a10f24f0c8c89cd10cab6ef8ad866d4f74c56ddf6add11912311ab30e79e1973443c09d0c293ba20e8a26d5c62cdbbe28d1f66437e77d2719134a87877d270efb4e664d2a1e8f88f82aa1e18e302d39bf6443eeb99a76950115b0fb98ed58d3b4a10f56db71ce09f6ac6fdd3231432ad8df91888f13ed5816a30d8186482c27df30c36ae3156ddf49c6947cce99bf49ce78d59cf34ab9844dab089b5693bbe8fb36e0a9b02853501118abe46302813eadc0aa6b821a71cd6ddc14a41ab53619056da75365913934e6ac6fcd5c0a61dc118114d272d59028a688c6054e5ab7052964411e4ca4dd5b132b8226ed5abe5a86ddc132294b32202272db84e8432e6a9acd929202cc8629b7086413a4fbbe9385cc49ddf39f02a1e6dd4d66c1ab37e69d0f1cea6a02043ddf57dab3a6356bf8d3ae61ab31c6ace995e5cdb74a5c1514173405d10af15b3ce2bc61ca35cd291291731462bd0115b19b47d4d664744df94d6442193ee74d4d745a9132c324a44d2ad922b0f028995cf3e61a77cc21e2bd730b515ecdbeed58739271461274a4af74c66c878e79a75ce05535c16960d (by decide +kernel)))
    (branch 98
    (replay 9 8 16 0x14f0a157c738518e71429c8288a10579ab1a639d9b2241462a8511dc4e46127c5849b87b0c39ab3bc4f91f21e21e27c8fa6e39c890ad85ab5660c9d9de2b63bd5f1ab30679c57c5cda773cdb8d5b36a791f1ce1873ce142e7a723a6db9834dc7713a61bea1a92be4f8c19ce1a661c5186985527c771992c214534b0c8afbead48f616a1916a444c44d0366cd321e0c747ce722418614618e73c7b0eec888f8758ee39dc140422449c610e70e71ec5127c04fa4e9487452961e0d07584fa4e1011d68fb0e21e6dc7e58760dcd86434e8791488795f1ce4fa4e6dc12730c75a3ec38f99b730e21ee98f98af8cca1e3f23ad8774c57c73b968fc32fab524ea9a1e512979cd59a5187356185c1834356704d496a185f51c11d366c356e08fa9e572c705e76440e723ecdb820c9b82127875ab2846acb508991f57cc3946c8bbe1ce1845a8808939833bca358443a2be61e0d3f23066acfc9ced2836ee988fb56af847dd361c36e43abfa2647ce77d5a95343ca74d99102c1a7d5c1322584834514afbea815a930475 (by decide +kernel))
    (replay 9 8 15 0x7361918704fc3a93ba679c61ce0c0a7d54d087c3243293a050e7860b7e9389f2befa8d4918b82356faa9e6984d832270447d9934a79dcd8647060510f1df2e673d271a947c9b8d59cf53df566ce91cd09b664d48a145464436d5f0c1a4e352664c198e1e9370c38af93730e6add1454ef0ea1e56648359138234ad4a1e14611534caf8e91de618704d4a4e3a26a4e098e36c43c604d49c149c6fc878e7a4ea79d23326a4e0863863a4e2bc4d9b68f836d1f3bd4d09c81edbf5351539d9b22414549c49c3eacc9a6a787b0ea5087d4e91dc0c38fa8cc9a91f57055b57c8f34cc71de061df56a457c77b323eae09a63b91211273a0201de47d2766d910ef9cd43c3ce47dcd5fc61c61cef1cee9b32087b262b6819cf24e39d9b70423f0c8df86052730ee98f99295d60d0c1c3222ae987795b23e74ca17d5a953424ee9a051e51a936e3a6cc8e784fa3e79cb509f72dcd864202199404202ccb9666d81734405c11d32ead499183449c74db708c61973599040502b4e0cca4ea793766c6fcf38c39cf24564ddf26e72e19735910b98d32069495b202e08326ef9b739674c6de6586474e5118130e14f09f49c9b8e7276e99cb64cb518322974d456a5f53a424e40d9b3522026447d47460d6a5153049d (by decide +kernel)))))
    (block2302))
    (branch 148
    (block2320)
    (replay 8 9 17 0x3320db9cb7d5a92744cc8f8cc9a539e72da909d266e096a077cf3a3e18e80aea584a2b8236e515a90352cda26638a31d63366a533664dd0791832663ca8191262869ccd8610809122be5fc79ce7a3e3ecc3be2d288a54534a454c11f119b15f4cd732d43ac8193b0eb5cc1363ca0262ba20a33143745a9122ea2ea4561d17521d16b266bf8a2b5618ac3a02455f51f50c531c2bf2c8d5c7a057db75acc3be30e81e786cc757ccd987864dd15f080c331e879cc3be63369443066398af8c3a7d88f93318729e5ace991f22a608b50c191211e3c87d8939ab44c1f5031d66098a73b4ae8b521a574474caf99b30e1c1774f89d3352b595b1d13826a5337d474c382b58af8509c166cd398756c99bbe7c6050af98708f66d0306a5d11757755f0dba0674d870bf9f739e79e0d0bf9a931c7c50f7d4704d4bba814739875ac8159b47c39cc39029a957c8159b4cc89664db (by decide +kernel))))))))

theorem checked : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H1 := by
  intro w first last support  blue154 blue194 blue134 blue214 color1 color2
  change Goal w
  by_contra avoid
  have hv : Valid w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := by
    constructor
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001:ℕ).testBit i.val = true → i.val = 0 ∨ i.val = 348 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with eq | eq
      · simpa [show x = 0 from eq] using first
      · simpa [show x = 348 from eq] using last
    · intro x hx h
      have shape : ∀ i : Fin 349, (0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0:ℕ).testBit i.val = true → i.val = 174 ∨ (0 < i.val ∧ i.val < 348 ∧ (52286:ℕ).testBit (i.val % 19) = false) ∨ i.val = 154 ∨ i.val = 194 ∨ i.val = 134 ∨ i.val = 214 := by decide +kernel
      rcases shape ⟨x,hx⟩ (by simpa [AtBit, Bit] using h) with mid | ⟨pos,lt,off⟩ | eq | eq | eq | eq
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
      · simpa [show x = 154 from eq] using blue154
      · simpa [show x = 194 from eq] using blue194
      · simpa [show x = 134 from eq] using blue134
      · simpa [show x = 214 from eq] using blue214
  have hv1 : Valid w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144), 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := ⟨set_color hv.1 color1, hv.2⟩
  have hv2 : Valid w 0 (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 ||| (1 <<< 144) ||| (1 <<< 182), 0x799e0f33c1e6783ccf0799e0f33c1e67c3ccf4799e4f33c5e6787ccf0799e0f33c1e6783ccf0799e0f33c0) := ⟨set_color hv1.1 color2, hv1.2⟩
  exact block2137 w avoid hv2

end OMA.Green14Packed52286

theorem OMA.solution : OMA.R_Green14_W_3_19_R3_H4_R1_H4_R1_H1_R1.H1 := OMA.Green14Packed52286.checked
