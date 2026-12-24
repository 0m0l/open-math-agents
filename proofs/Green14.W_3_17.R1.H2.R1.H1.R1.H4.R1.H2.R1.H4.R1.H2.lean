import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma zd {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma ze {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma y6 {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma zl {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma zx (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma xf (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma zq (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma y7 (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma yp (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma z7 (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma yd {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def yz (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma xn {k a b i} (hi : i < k) : Bit (yz k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [zd, ze, yd, zl]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma xm {k a b i} (hi : k ≤ i) : Bit (yz k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [zd, ze, yd, zl]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def za : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := za n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma zh (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma zj (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : za n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [za] using hm
  | succ n ih =>
    rw [za, zh]
    change (za n m ||| (za n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma yl (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (za n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [za, this]
  | succ n ih =>
    rw [za, zh]
    rw [zd, zl]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (za n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (zj n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def zi (j m x : Nat) : Prop := Bit m (560 * j + x)
def zs (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → zi j m x → c x = b
lemma xo {N c b j a d} (fa : zs N c b j a) (fd : zs N c b j d) :
    zs N c b j (Nat.lor a d) :=
  fun x hx h => (zd.mp h).elim (fa x hx) (fd x hx)
lemma z5 {N c b j a d} (fa : zs N c b j a) : zs N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (ze.mp h).1
def zf (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ zi j m x
lemma z0 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma y5 (N g : Nat) (hN : N ≤ 279) : zf N g (za g (low N)) := by
  intro j x hj hlo hhi h
  have := yd.mp ((yl g (z0 hN) hj hhi).mp h)
  omega
lemma zw {N g m : Nat} (hN : N ≤ 279) :
    zf N g (Nat.land m (za g (low N))) :=
  fun j x hj hlo hhi h => y5 N g hN j x hj hlo hhi (ze.mp h).2
lemma zg {N g a b : Nat} (ha : zf N g a) : zf N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (ze.mp h).1
lemma yj {N g a b : Nat} (ha : zf N g a) (hb : zf N g b) :
    zf N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (zd.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def zk (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def ym (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma xi {N g k m : Nat} (hN : N ≤ 279) :
    zf N g (zk (za g (low N)) k m) := zw hN
lemma yq {N g k m : Nat} (hN : N ≤ 279) :
    zf N g (ym (za g (low N)) k m) := zw hN
lemma yb {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : zf N g m) (h : zi j (zk (za g (low N)) k m) x) :
    x + k < N ∧ zi j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using y6.mp (ze.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma y2 {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : zf N g m) (h : zi j (ym (za g (low N)) k m) x) :
    k ≤ x ∧ zi j m (x - k) := by
  obtain ⟨hle, hb⟩ := zl.mp (ze.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [zi, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def xc (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (zk M d r) (zk M d2 r))
                   (ym M d (Nat.land r (zk M d2 r))))
          (ym M d2 (Nat.land r (zk M d r)))
lemma xe {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : zf N g r) (fr : zs N c true j r) :
    zs N c false j (xc (za g (low N)) d r) := by
  intro x hx h
  unfold xc at h
  dsimp only at h
  rcases zd.mp h with h12 | h3
  · rcases zd.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := ze.mp h1
      obtain ⟨hx1, hr1⟩ := yb hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := yb hN hj hx hd' hmr hb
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
    · obtain ⟨hdx, h'⟩ := y2 hN hj hx (by omega) (zg hmr) h2
      obtain ⟨hr0, hb2⟩ := ze.mp h'
      obtain ⟨hx2, hr2⟩ := yb hN hj (by omega) hd' hmr hb2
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
  · obtain ⟨hdx, h'⟩ := y2 hN hj hx hd' (zg hmr) h3
    obtain ⟨hr0, hb1⟩ := ze.mp h'
    obtain ⟨hx1, hr1⟩ := yb hN hj (by omega) (by omega) hmr hb1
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
  ∀ x, x < N → zi j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma xw {N c j d b} (fb : zs N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma y0 {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : zf N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (zk (za g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := ze.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := yb hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def yv (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → zi j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma xs {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    yv N c j d 17 (zk (za g (low N)) (16 * d) (za g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := yb hN hj hx (by omega) (y5 N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma yu {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : zf N g r)
    (hs : yv N c j d (p + q) st) (hr : Run N c j d q r) :
    yv N c j d p (Nat.land st (zk (za g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := ze.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := yb hN hj hx hpd hmr hsr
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
lemma yn {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : zf N g st)
    (hs : yv N c j d (p + q) st) (hr : Run N c j d p r) :
    yv N c j d q (ym (za g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := y2 hN hj hx hpd (zg hmst) h
  obtain ⟨hst, hrr⟩ := ze.mp hsr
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
lemma xb {N c j d p a b} (ha : yv N c j d p a) (hb : yv N c j d p b) :
    yv N c j d p (Nat.lor a b) :=
  fun x hx h => (zd.mp h).elim (ha x hx) (hb x hx)
lemma xp {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : zf N g st) (hmb : zf N g b)
    (hs : yv N c j d 2 st) (fb : zs N c false j b) :
    zs N c true j
      (Nat.lor (Nat.land st (zk (za g (low N)) d b)) (ym (za g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases zd.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := ze.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := yb hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := y2 hN hj hx hd (zg hmst) h2
    obtain ⟨bst, bb⟩ := ze.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma xt {N c j d s} (hs : yv N c j d 1 s) : zs N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def xh (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (zk M d b)
  let b4 := Nat.land b2 (zk M d2 b2)
  let b8 := Nat.land b4 (zk M d4 b4)
  let b16 := Nat.land b8 (zk M d8 b8)
  let st17 := zk M d16 M
  let f1 := ym M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (zk M d16 b)
  let st8 := Nat.lor (Nat.land st16 (zk M d8 b8)) (ym M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (zk M d4 b4)) (ym M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (zk M d2 b2)) (ym M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (zk M d b)) (ym M d (Nat.land st2 b)))
lemma y8 {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : zf N g b) (fb : zs N c false j b) :
    zs N c true j (xh (za g (low N)) d b) := by
  let M := za g (low N)
  let b2 := Nat.land b (zk M d b)
  let b4 := Nat.land b2 (zk M (2 * d) b2)
  let b8 := Nat.land b4 (zk M (4 * d) b4)
  let b16 := Nat.land b8 (zk M (8 * d) b8)
  let st17 := zk M (16 * d) M
  let st16 := Nat.land st17 (zk M (16 * d) b)
  let st8 := Nat.lor (Nat.land st16 (zk M (8 * d) b8)) (ym M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (zk M (4 * d) b4)) (ym M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (zk M (2 * d) b2)) (ym M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := xw fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using y0 hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : zf N g b2 := zg hmb
  have hr4 : Run N c j d 4 b4 :=
    y0 hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : zf N g b4 := zg hmb2
  have hr8 : Run N c j d 8 b8 :=
    y0 hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : zf N g b8 := zg hmb4
  have hr16 : Run N c j d 16 b16 :=
    y0 hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : yv N c j d 17 st17 := xs hN hj hn hd hd'
  have hm17 : zf N g st17 := xi hN
  have h1 : yv N c j d 1 (ym M (16 * d) (Nat.land st17 b16)) :=
    yn hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : yv N c j d 16 st16 :=
    yu hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : zf N g st16 := zg hm17
  have h8 : yv N c j d 8 st8 := xb
    (yu hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (yn hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : zf N g st8 := yj (zg hm16) (yq hN)
  have h4 : yv N c j d 4 st4 := xb
    (yu hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (yn hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : zf N g st4 := yj (zg hm8) (yq hN)
  have h2 : yv N c j d 2 st2 := xb
    (yu hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (yn hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : zf N g st2 := yj (zg hm4) (yq hN)
  exact xo (xt h1) (xp hN hj (by omega) hm2 hmb h2 fb)
def y1 (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (zk M d b)
  let u2 := Nat.lor (Nat.land u (zk M d b)) (Nat.land b (zk M d u))
  let t2 := Nat.land u (zk M d u)
  let b4 := Nat.land b2 (zk M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (zk M d2 b2)) (Nat.land b2 (zk M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (zk M d2 b2)) (Nat.land b2 (zk M d2 t2))) (Nat.land u2 (zk M d2 u2))
  let b8 := Nat.land b4 (zk M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (zk M d4 b4)) (Nat.land b4 (zk M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (zk M d4 b4)) (Nat.land b4 (zk M d4 t4))) (Nat.land u4 (zk M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (zk M d8 b8)) (Nat.land b8 (zk M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (zk M d8 b8)) (Nat.land b8 (zk M d8 t8))) (Nat.land u8 (zk M d8 u8))
  let r := Nat.lor (Nat.land t16 (zk M d16 b)) (Nat.land u16 (zk M d16 u))
  let m1 := Nat.lor r (ym M d r)
  let m2 := Nat.lor m1 (ym M d2 m1)
  let m4 := Nat.lor m2 (ym M d4 m2)
  let m8 := Nat.lor m4 (ym M d8 m4)
  Nat.land u (Nat.lor m8 (ym M d16 r))
def zr (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => zr f n (Nat.lor acc (f (Nat.add n 1)))
lemma z9 {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → zs N c b j (f d)) → zs N c b j acc →
      zs N c b j (zr f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    z9 n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (xo ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma xj {M u b d i} (h : Bit (y1 M u b d) i) : Bit u i :=
  (ze.mp h).1
lemma z6 {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (zr (fun d => y1 M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (zd.mp h').elim hacc xj) h
def xy (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (zr (fun d => xc M d s.1) 139 s.2) M
  let r := Nat.land (zr (fun d => xh M d b) 17 s.1) M
  (r, b)
def z4 (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => z4 M n (xy M s)
def z1 (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  zs N c true j s.1 ∧ zs N c false j s.2 ∧ zf N g s.1 ∧ zf N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma z3 {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma xk {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : z1 N g j c s) :
    z1 N g j c (xy (za g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := za g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  let b := Nat.land (zr (fun d => xc M d s.1) 139 s.2) M
  have fb' : zs N c false j b := z5 <| z9 139 s.2
    (fun d hd1 hd108 => xe hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : zf N g b := zw hN
  let r := Nat.land (zr (fun d => xh M d b) 17 s.1) M
  have fr' : zs N c true j r := z5 <| z9 17 s.1
    (fun d hd1 hd15 => y8 hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', zw hN, hmb', z3 hMlt, z3 hMlt⟩
lemma zy {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, z1 N g j c s → z1 N g j c (z4 (za g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => zy hN hj hn k (xy (za g (low N)) s) (xk hN hj hn hs)
def z8 : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := z8 n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma yc : ∀ n m i, Bit (z8 n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [z8] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [z8]
    rw [zd, y6, zx, one_mul, yc n m i, yc n m (i + 2 ^ n)]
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
lemma ye : ∀ (y n z : Nat), y < z →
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
        exact ye y (n / 2) z' (by omega) hy
lemma yk {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (ze.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (ze.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := ye y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma zp (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma yg (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma zb {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [zq, z7]
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [zp (a + b * 2 ^ S), zp a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, yg]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [zp (a + b * 2 ^ S), zp b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma xr {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [zb ha1, zb hb1, zb hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [zq, z7]
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma xl {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [zb ha1, zb hb1, zb hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [y7, zq, z7]
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xq {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [zb ha1, zb hb1, zb hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [yp, zq, z7]
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xa {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma yo (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, zq, zq, Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [zq, h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma yx (n : Nat) : za n 1 ≤ za n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [za, za, zh]
    have h1 : za n 1 < 2 ^ (560 * 2 ^ n) := zj n (Nat.one_lt_two_pow (by decide))
    have h2 : za n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      zj n (by rw [zx, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (za n 1) (Nat.shiftLeft (za n 1) (560 * 2 ^ n)) =
      za n 1 + za n 1 * 2 ^ (560 * 2 ^ n) from (zb h1).symm]
    rw [show Nat.lor (za n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (za n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      za n (Nat.shiftLeft 1 279) + za n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (zb h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def zc (g _M x : Nat) : Nat :=
  let guard := za g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (za g 1)))
lemma yi {g M x i} (h : Bit (zc g M x) i) : Bit x i :=
  (ze.mp h).1
lemma yy {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    zc (n + 1) M1 x =
      zc n M2 (x % 2 ^ (560 * 2 ^ n)) +
      zc n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : za n (Nat.shiftLeft 1 279) < 2 ^ S :=
    zj n (by rw [zx, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
  have hle : za n 1 ≤ za n (Nat.shiftLeft 1 279) := yx n
  have hle1 : za n 1 ≤ Nat.lor x1 (za n (Nat.shiftLeft 1 279)) := le_trans hle (yo x1 _)
  have hle2 : za n 1 ≤ Nat.lor x2 (za n (Nat.shiftLeft 1 279)) := le_trans hle (yo x2 _)
  have hxg1 : Nat.lor x1 (za n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (za n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← xf]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (za n (Nat.shiftLeft 1 279))) (za n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (za n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (za n (Nat.shiftLeft 1 279))) (za n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold zc
  dsimp only
  rw [za, za, zh]
  conv_lhs =>
    rw [← zb hgd, ← zb ht1, hxeq]
    rw [xr hx1 hgd, xa hle1 hle2, xq hxg1 hsub_lt, xl hx1 hxor_lt]
lemma zn {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma yf {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : zi j (zc g M x) y) (hbz : zi j (zc g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [zi, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold zc za at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [zx, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (yo x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => zd.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact yk hge hsub hyz hby hbz
    · exact hne rfl
    · exact yk hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [yy hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : zc n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : zc n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← xf]
      exact hx
    rw [zb hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (zc n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases zd.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := zl.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (zc n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases zd.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := zl.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : zi (j - 2 ^ n) (zc n 0 (x / 2 ^ S)) y := by
        rcases zd.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (zn hlt1 h1))
        · obtain ⟨_, hb⟩ := zl.mp h2
          simpa [zi, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : zi (j - 2 ^ n) (zc n 0 (x / 2 ^ S)) z := by
        rcases zd.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (zn hlt1 h1))
        · obtain ⟨_, hb⟩ := zl.mp h2
          simpa [zi, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma yw (n : Nat) :
    Nat.shiftLeft (za n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [za, zx, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
    rw [za, zh]
    rw [show Nat.lor (za n 1) (Nat.shiftLeft (za n 1) S) = za n 1 + za n 1 * 2 ^ S from
      (zb h1).symm]
    rw [zx, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← zx (za n 1) 279, xf]
    have hprod : (za n 1).shiftLeft 279 + (za n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (za n 1).shiftLeft 279 + (za n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma zu {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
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
lemma zv : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (za g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := zu hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, yd]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : za n 1 < 2 ^ S := zj n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ za (n + 1) 1 := zu hh
    have ht1_lt2 : za (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := zj (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (za n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [za, zh] at htile
      rcases zd.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (zl.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (za n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := y6.mp hi
      have htile := hh (i + S) hbi
      rw [za, zh] at htile
      rcases zd.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (zn ht1lt hL))
      · obtain ⟨_, hb⟩ := zl.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [zx]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [zx]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ za n 1 := zu hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ za n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← zx, ← zx] at hmul
      exact lt_of_le_of_lt hmul (yw n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, zx, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← zx h1 279, ← zx h2 279]
      rw [hsh_eq, hheq]
      exact xa h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, zb h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [zd, zl]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, zb h1lt, zd, zl]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact zv n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [zd, zl]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (zn h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, zb h1lt, zd, zl]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (zn h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact zv n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def ya (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  let m2 := zc g M pool2
  let mu := zc g M u
  let has2 := Nat.land (z8 9 m2) (za g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma yr {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (ya g (za g (low N)) s) i) : Bit (za g (low N)) i := by
  let M := za g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (ze.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (z6 (fun h0 => by simp [Bit] at h0) hk)
  rcases zd.mp h with hm2 | hmu
  · exact hp_sub i (yi hm2)
  · exact hu_sub i (yi (ze.mp hmu).1)
lemma y4 {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := za g (low N)
    let mask := ya g M s
    zf N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → zi j mask y → zi j mask z → y = z := by
  dsimp only
  let M := za g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := zr (fun d => y1 M u s.2 d) 17 0
  let m2 := zc g M pool2
  let mu := zc g M u
  let has2 := Nat.land (z8 9 m2) (za g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := zu (fun _ h => z6 (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : ya g M s ≤ M := zu (fun _ h => yr s h)
  have hmask_lt : ya g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : zf N g (ya g M s) :=
    fun j x hj hxlo hxhi h => y5 N g hN j x hj hxlo hxhi (yr s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (za g 1) i := fun _ hi => (ze.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (zv g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (zv g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : zi j M y := (yl g (z0 hN) hj (by omega)).mpr (yd.mpr hy)
    have hmz : zi j M z := (yl g (z0 hN) hj (by omega)).mpr (yd.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, yp]
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, yp]
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : zi j m2 y := (zd.mp hby).elim id (fun h => False.elim (hxory (ze.mp h).2))
    have hm2z : zi j m2 z := (zd.mp hbz).elim id (fun h => False.elim (hxorz (ze.mp h).2))
    exact yf (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply ze.mpr
      refine ⟨(yc 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (yl g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : zi j mu y :=
      (zd.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (ze.mp h).1)
    have hmuz : zi j mu z :=
      (zd.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (ze.mp h).1)
    exact yf (by omega) hu_lt hj hy hz hmuy hmuz
def zt (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := ya g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma z2 {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : z1 N g j c s) (hms1 : zf N g s.1) (hms2 : zf N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := zt g (za g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ z1 N (g + 1) j' c sp := by
  dsimp only [zt]
  set M := za g (low N)
  set mask := ya g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := zh g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := y4 hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, zx]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, zx]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, zf N g a → zf N g b → a < 2 ^ off → b < 2 ^ off →
      zf N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases zd.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (zn halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := zl.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : zf N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (yj hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : zf N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (yj hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, zi j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      zi j s.1 x ∨ zi j mask x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, zi]
    exact zd
  have h_lo_2 : ∀ x < N, zi j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      zi j s.2 x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, zi]
  have h_hi_1 : ∀ x < N, zi (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      zi j s.1 x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (zn hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, zi (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      zi j s.2 x ∨ zi j mask x := by
    intro x hx
    rw [hoff, zi, zd, zl]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (zn h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact zd
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, zi j mask p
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
structure xx where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def xv (s : Nat × Nat) (next : Nat) : xx := ⟨1, s.1, s.2, next⟩
def zz : Nat → Nat → (Nat × Nat) → xx
  | 0, code, s => xv s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => xv s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := zz h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := zz h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, yz off l.red r.red,
        yz off l.blue r.blue, r.tailCode⟩
lemma yh {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), zs N c true 0 s.1 → zs N c false 0 s.2 →
      0 < (zz h code s).size ∧
      ∃ j < (zz h code s).size, zs N c true j (zz h code s).red ∧ zs N c false j (zz h code s).blue
  | 0, code, s, fr, fb => by
    simp only [zz, xv]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [zz]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := zl.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := zz h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := zz h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : zs N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (zd.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases yh hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((xn hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((xn hlt).mp hbx)
      | false =>
        have fb' : zs N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (zd.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases yh hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (xm hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (xm hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [xv]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def xd (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := zz (Nat.add height 1) code s
  let M0 := za g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := z4 M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := za (Nat.add g 1) (low N)
    let s1 := z4 M1 r1 (zt g M0 s0)
    let M2 := za (Nat.add g 2) (low N)
    let s2 := z4 M2 r2 (zt (Nat.add g 1) M1 s1)
    let M3 := za (Nat.add g 3) (low N)
    let s3 := z4 M3 r3 (zt (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (za g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (z8 9 clashes) active3) active3
def zo (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → zs N c true 0 s.1 → zs N c false 0 s.2 → False
lemma ys {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [zd, zl]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma y9 {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : xd N g r0 r1 r2 r3 height code s = true) :
    zo N s := by
  intro c hn fr fb
  unfold xd at hchk
  dsimp only at hchk
  let z := zz (height + 1) code s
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
  rcases yh hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := za g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := zj g (z0 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : z1 N g j0 c init0 :=
    ⟨z5 hfr0, z5 hfb0, zw hN, zw hN,
      z3 hM0lt, z3 hM0lt⟩
  let s0 := z4 M0 r0 init0
  have hs0 : z1 N g j0 c s0 := zy hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    z2 hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := z4 (za (g + 1) (low N)) r1 (zt g M0 s0)
  have hs1 : z1 N (g + 1) j1 c s1 := zy hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    z2 hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := z4 (za (g + 2) (low N)) r2 (zt (g + 1) (za (g + 1) (low N)) s1)
  have hs2 : z1 N (g + 2) j2 c s2 := zy hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    z2 hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := z4 (za (g + 3) (low N)) r3 (zt (g + 2) (za (g + 2) (low N)) s2)
  have hs3 : z1 N (g + 3) j3 c s3 := zy hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (za (g + 3) (low N))
  let active0 := Nat.land (za g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply ze.mpr
    refine ⟨(yl g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), yd.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [zh]; exact ys hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [zh]; exact ys hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [zh]; exact ys hj3_eq ha2
  have heq : Nat.land (z8 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (z8 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (ze.mp this).1
  rcases (yc 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := ze.mp hcx
  obtain ⟨hxr, hxb⟩ := ze.mp hx12
  have hxN : x < N := yd.mp ((yl (g + 3) (z0 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma xz {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : zo N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : zo N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    zo N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := zl.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (zd.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (zd.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : xd 279 g 3 2 2 5 h c s = true := by decide +kernel) : zo 279 s :=
  y9 (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : zo 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : zo 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    zo 279 s :=
  xz p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    zs 279 c true 0 s.1 → zs 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : zo 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [zi, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [zi, Bit] using hb)
  simp [h1] at h2
lemma xu {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := zl.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma zm {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : zs 279 c v 0 a) (hp : c p = v) :
    zs 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases zd.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := xu (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (zm fr hl) (zm fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (zm fr hr) (zm fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (zm fr hl) fb
  | false => exact h2 c hn hq hne fr (zm fb hl)
lemma yt {c : Nat → Bool} {v : Bool} : zs 279 c v 0 0 := by
  intro x _ h
  simp [zi, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma y3 {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : zs 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact zm (zm (zm yt h0) hl) (hs ▸ hl)
  have f2 : zs 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact zm yt (y3 hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : zs 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact zm yt h0
  have f2 : zs 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact zm (zm (zm yt (y3 hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedAll :
    ClosedP 2 [(1, true), (0, false), (123, true)] (rootT 2) ∧
    ClosedP 2 [(2, true), (0, false), (1, false), (120, true)] (rootT 2) ∧
    ClosedP 2 [(3, true), (0, false), (1, false), (2, false), (135, true)] (rootT 2) ∧
    ClosedP 2 [(4, true), (0, false), (1, false), (2, false), (3, false), (120, true)] (rootT 2) :=
  ⟨(pb 1
(up (k 0 0 0x0))
(brp 1
(brp 0
(vacF 0)
(brp 123
(up (br 105
(br 102
(br 83
(k 9 17 0xcb09cb1e5bc214aea920fe658bd8cb18c1fc31a3ef18a489f1a2096c790a47c2fd7355c16c8fa8628665b96175344549ea17e08555d8f23e35483961068aae3d53f13f4e5b30ac9492baba9610854fc9c95627252423d4507c91ecf8a2ade182a787c98f43c0ee23c5996759423c930ad5253f5ac3244c4a187c9312ee869aa0f53248f19613135418f4cc98aae609610e0ab29c82d23b99228a8fa864f83ac2c2ab94f08743cc123c2ae3ad3321e4e4a7a1a1828f8c697910e61d310c5a3e67ca794550c9354c53c30458aae2ae1dcb12d66087c99610d4fc55cf93543045146d23d8f0ef23e2ae4e4f90c115a23d3f69c304c910d1623250d55cb588f2862145dc6d584c98458930931b5572861821b56b2926a86a93f4941fccb21c24c21cc119621a23c21cc389f8c163c933546315d04fd0d5ac5acf93543e4cb0c14949c956272524ae86088918c2a4590890aba3a7593115723a6e9161ba6896e9d8ae8355490a49aa2dd1f2ceab8b5859d251aaae86a8b755d3b17513e32a8fa8608516135459543654ae85b8d505dd752dd9555c31eab98b2ce5845d56549431e6a8a49561164286090eb5a7e1575745d5650a93d53948c27c9c83254314327cc7a7e27e53c214b291f50c31644aae478a793313b15a06d2c2479260da42a7e24617247aae9281b44988310e6485c46d0930b6ab93328a448338892e42e4850b5a7e53c2e557244d508f8ab0d521d4527231e21c3d56b4fc66cc58eb1360592c247834a7e43aae8389f96707590a2722d9695bc5bcc7842b16ab8c998b53c574a295747c47cb28850eb4753b2dcdb)
(br 146
(k 9 17 0x366564c59732ce50455d6329e2c22dcab82e836b164784354f24d3f0b7849aaec59731595e423d4f16359d4b0a1967143564a593e14b09f26d5731652d6908f5b45b46aac29f85e54b56423ab48d2ae25b54f17314f52c59d635058f15727e52c4fc27c3049b55d430c118b09b53dc12dac78a58b19732ce9f95ab2827ea187f2e460aae4d84e926296548839561572866093e13e568a589f99f59c31eb4856b025954f0eb08e9612744d8349526085489d2f55723d9b36c4fc4fd652722ca2b54f01b48926c26c5e9222b4d509b09b24454a820fe1dc5988b2c41669c94116716523c434ad0bd26c59a7e55853cad09d09d3545491e29e4fcab1662864fc9b063c8f15a2cd3f47463c9f858c8f136ab94f18d50d650b49122ca548b3504db5ac1b32ceb98b0ad69f94f14b29e564850584a7a7e49b1e0cf52c9c87589b0c990d63d4f14311e16a5a4b921d3f5945bc52ca791241ccb3cc2f408f5bd650b3ac6c7a963220a96cd6718152d5716d3022c6b2823d6363c594f50bf1b32ca5ac59d9b2c647aae9f8b68ba98b1932aeb6aca09f2f6ab9755654348c5649194f0bd5a47584785f8ce9123056f16761c2dc60a9e16f23ceb5741961de5d85e9722fc9d01aac79266086090e17a9193613a5b85e89b16e304a907f2c5571a731e34e234c791e21a5e8499621522d42e50d086ada4d97321c6bc23d0d2ac55c5b4c796b23d9d07715a34e5f8469a723c55ace31e59c58c8f2f65b863c5bad211eb085baba2d231e55c8f21d8b4fd3b0bdada0bd6056118b17533a62cbdab22b2bc96752c17aac86b56d604b8a662e6316ba97b08d13635426c16447b324f8b15b450c50d6d5c411a60843a0e11a2a4cf162bc8b8847b025e56155c30eb682b2ab98260455ccf0bf4ec75af253c21c2249f16e2ae3523cc8d35613f55cb923c26c23d5733d8b0d9b5e09f5ed9b59c1d65e85a8eb604b357547)
(br 104
(k 8 14 0x1521264d811f3749f93e48c51cb150c2a651d4324cad0599232b48f15d2d21774fc2ee42a8aa18b48bb923166a195a0f9214b08b10b093e2a57755c2c2c797728eba96e17a1362ca49834872214548890d24987523c2a48736c584a394308f88f55c4cc48a862255904da862d2a9a8a2ae47c5d5435dc9f04493e2445488d2dcc10a196316e478a48ad18b15a21cdb24454c5b95210e58a0e10a23423c4395202153f26cb924c16d55c63d1f24cb511f1411f24996e18f26c4fc8714f05f4fcb492658847c9f9262460db5953f23c07541d4527e10a5896e5684fd232e624c27eb9aee10e62c21a2faee1264daae2eea482249f97d246574abaee2ee54cab94362c55c448469824d8ae9795651f27cf3)
(br 153
(k 8 13 0x63c8f304b908f2a431e6093e2725989c8478ac93ea195a0102aca0e5248f07f08123ccb5dcab02b45fa9229e65aee14941ca78bb886a9e59d5714f4e58f2dc156658b70870fe3bc5b8bf17707aaee4391e83836c8f0d53164984796e2fc3049f55c2ea438b712627d4351c2f46a89c98232c1b64783acc791e4986093e13124c4f9de18224c27cd52fd570ef11e83aa61261bab38b309323cbb8548439262cc5fa8e04298247827eb191e568b336c4fc32c838fe0f91eabb94917727e438c588763c3056323cab5ac3045b83b89f2fc53c3165caae14f55cbf09f18b2fc4347711ec792617ea48c79672ee1524794f32cf3)
(br 90
(k 8 13 0x3e5535d4a196b24c5585f81027a94323d75054aee6596e19e0b1152ba8ba936438b70812ad0708f16eb081022469f94b27c4fc9350c4fd61049a86b584086793f594594b72a68395a13e0ba2464f89a13e2a5750592142144691210a0854348723e2c22141f24296124c8f2e41f24988113e2a4bf16f1573e4bb82ad615a447d071126582924789320452c8b15227c08f2048523a31e49845aca31e4fa7e569e604d87510a5883a97211626c4f8f228a4489a1722241a8b4959635b50b4b2a055c8958493055a7eb59596344fc67865aee276b59575744c461d430ab4fd7543457426d7113f24c5c49f10e1e4489362245c84897e24d8706d17241c6585c8ee08f10e20e3ba7e4d9560933e4ab832d075ac4fa8ab68458478ea24c24c558ee2da3249f2b4d5)
(k 9 15 0x4288d11232c1f221cc10574933049d0b68ba3044e83e49b60443433c9b11eae9e65c8ae8dd0f92e45947984789b584c108f3543e4cb2ac2c210d5a54336c4fc1dd612ac6042d2ca9653029f9e6302204cf2b4224274b91061693e48f15a50cb706db261562e4f30b30f326d6b2860cf5ac5ac449b61727994323c36cc78c7ad62ac2c44d89f35479a721e65ac21e3b956658658d52860b92744889d8cb225610790be53c479672c69c96e09f0b591e1dcab354a1851c9315621eb58ba96e658152ae99627e5d4b913e1612ea6753f15d2a49b05ca7e5b9e630a821753cca184e8b11568385887935432c9d85499e0852e4f30f909d91e7596e09b2c441c79355571471e6a580792c45ba0e102b486d166a295a2de3bc5f88395723c1366a85589b166a299e11e3165e5452a628aa39435a441c21a498ab0ab23c26ccf05c962439aa0be5694315221a5c8ab1dc33d67165276479e69fad620e28ac7862d752c2594ab9455ac514be8a1ad6b785e5b359c276b5b0e9c88e8584f31aa9f847cf31962dd750b71aa23e79a8a2ce9ca8217a33c2c4cb13b0eb0bf4ed612ea3669c96e23e28e4fcb388f23e5c83b91f374659e60891722fc4da4613627e58a1a6a82acb90ab2345b8bd16623a2346a93a2d651ca49392a42a55341d5d0b905889b16e23e5c9e61225a4d50bc91f2ceb4996b089f8c794b64cad079a7e19e2dd4550c3e42e43cc5595a156514d54fd6b06582149d2e41025c936798214589e66789d96eab85e8931562dd3953c8b))))))
(br 122
(br 156
(k 8 15 0x28a5657708f234a98e715327ca78bb95329e59c59c54d0763c5dd6723c9f89fa9e33cad18514b10a19ea295a4685dc8f2ce0db41cef14b2ae564bb9672d69f82152533c2d62ac23c952345ac4493aa7b1a18f61c55c9f96709533d250a95ad3d2e431ac28ac93d17530a4e8ca8b4a9e568a7aee1b312ac6ad69f81e54f0b38a796722c92b1a4693d33c2644f49507711e4e84896e13a538b91210909221e58d07907a274952b5233545ac9f8c796b13b5bc8f179276b382ad6b2a6598c796f61c5bc5e55717959cb18cea4641d8731ab29590122b78c6aae47a464fd6b0b31872c69196b1d6ba9320c5ade2debaaca2c65bc31ec5ad2a582d247b1631eb18a5aeab38c798b18f68439d812d65e42a56555c2e45a4895652515708f20ec78838b359d330bcac659d410b388f6149a8c8959634bca9e5e85e8b39435ac5aca726650459c59d8553c2a4998992ccdd)
(br 162
(k 7 13 0x2dcb684e84e8b52ec2d5810b55bc2ee6e88d2145e4d555c55cb794f32c176374d51660ab2cc6e996b5827a648d11ba4c8d50931ce27c6794b2b41aad297229e2645a84ecb55bcb7054cb319ebc8a996a1326886aad65da8628e5ac5aca08792ac538b73544886a9323456f014e4cd772b4ab1a2788b4833d532ca5c83c9bac08bb8ab16b33c5ad812d42645394115621cbb86a85dc5d2d459d4133c5dcb72ed07)
(br 144
(k 8 15 0x5d459a8e53c51c678b3a7e14928e53c8f19e5e464d675ac04ecbbb9e47a7eb589face5d9aa018d5ac9936cb3a7eac8ac89b2ee23cc58d98c0b162d2bd8d9ad654cbbaf22d25d56751c63c6785ad4727e63c302b5b2631eb195323c5ac5595316ec38b59872ee59a928386a86785c9aabc82e4d559c276b39962ce53c254cf1ba5b8739770cf6258731256462d692e234abc867afa8e9651710b71e2c3aea0991125e83453f2ec548b76741365e8b91072d431cbb96eb691e2ea36d1f55c3125dc5f57555c67d532d60789cd2b45db1a09fad6c6b3a0d51332f468b3abaab23122d4bc899878a9e3458d17926631a68b3a3264ccbc8998d1675755a42dc5c85d96a2a62dca914f32c18748c9f94f23e5e8b318d2dc41c9f96a1522dd7705e8c25c93219e2ceb59772662465dcb5b0e53cad5b543)
(br 120
(k 7 13 0x15a918cf0990bd504a79aa32c1ceb48478b348c67a4a0478b394e6aaea04d97a6a8a72d2b497a2ec539aa478b318eb58598ad14b2ec54a4a17a83a7e1691475acb1847aee31ea9a0e32c20eb5b1229e51d252869988e89e91d29c6584fcdb15263823a3693209129c4e84f93214e49495354548369a25d813e2da9191e6a8cb14633c10e688919532650703693241c265870995e49b2f557)
(k 9 15 0xa993f16699ad60850a910ad889eb1211e9184788fa464c96e04797a4384a87133d0755c41c33c8313f20e4d8918cf266564b18a396b4fc59419eb2ade5654b1472d64fd4f23c2da27c6796555d790aca9659a4a0d11894956d107054d4348c991574942ca51cb8a4a9f854d074ccbd09fada4285953f28e1235e436d25266a58a1aa65685dc4f95367c27d470cb0bd41d8f1072f48f16e11e4f8918cfb3654cbba8633c98aae24a15648d6f16f2b415651d252ae67a9617750d1f16518124aab9071653365dd430cf2e2b5a7e5a891959143196a585b8e713eab855ad620e50d531532a49d5d408927e9294101bc8f136928cb1cc11e33691a4aa582250716e32c612f449450d4f0615ac53ca718e12558cbb02c9765c42dc950b731c67463da51165e4a797aab9330bd0c791217a91a4aa59aa0a19255bc5da7e24aa595a17a29e0e612a12aa59b62967391e9285e89541c36ca304a9b6568ba89f981494b72e40bd15699a0e3122f422cc496e1922d65e8e20de39ccb55c1a28389f96e4cd4314b20e568b58a70c91072f5331a2ba84783689d21c52cb28474b2b1e14c34a96479b650c23c9fa765e8919561654fcb70b2a864fa4a54853d8113e3160cf53c8f0b71762eeb7a8616e83a7e09eb023885e8c79ce286678b74943241c4bd13f2dc2dc9f12318f2dd2523e548bb82f4954ec918234a917a4383899211e6785b92527d6f06f19616e13e478cf494839763164c4a185c4388892f4a95d55707392350cab853ce71562462b4254568b363ccf4954b2d569)))))
(br 117
(br 110
(k 8 14 0x388798389622cc51821ca396224ccb039ad228ac080c2658e2ae96e4e84994320e0bbaba589e628e53ccb48432c8397a09314e2765f8cb3cc5181c5572dc32d4309fa8624d072a410d55c2dca90f332c32d6157485107181262ab8a58852dea182cc2f50762d5d26427654d310498f324d571b62dd0d53c5985389f50c29e5b5572862cc9918104189f16d21581296ab9070a593ea1a6613b09313e798db13b2dd0d20e0c4b028696d5855d0b712628e4f9f6608998a795d1692ba17aa78d209f55c2c54f0b1585812b2868a78a794e5bc4fa862ba5dcb328209916e5bd3b3ed39)
(br 96
(br 94
(k 6 10 0x143112bcb1e6794318713f11d232ba53c33c55d4351c9b09309527c24c9b3ec4344394332c17c8785bd5307351c9f05cd3f51cc79531fcb3)
(br 66
(k 8 15 0x1332ea5149d03085991aaca4a2ca7db3a2862cc50cb509924abc8a195705ca4ab089aab212aa993a2c65653309524aa78fb63449411aa19532a43bc4785d1669a8469255c427e9296321e0cf23c495751c129c2349b55c695451b56d0a713a26c5b81ce4ed2553c9293b16ebc8cd8db2a6c589d8a9b92b6aae067a4ac596d5d41a56123c51c9f8a9ade5989d9f6ae855d872ba2864ec235471471b6cd8f90b6aae50c4fcb339d254f409354ca714b16d2c29d8b1a7e928b308f4cc49423d8b2c211e4ed6d5740bf4cc61ca755d311770bf51cfb47450ca5899aa6162594678b753c33c9a89f0a70cf494930a72dc6d93355c29e2dc79a7e52ca98498f30c799e17ea9b1627c63cb71874745b53308f13e6daaec0854d4f2c62c2b997714f0bbb1e625572a6bca7213326aab867a8652c26ac38b6a663ed535d423a16e58a762e616e9d96509b14e276a79267981f6b996e16e9daee54c26cdb5750d)
(k 9 20 0x146268538fb2dc14e868fb161474b1055cc793b2969284daba172a784f91d29d0d0a720e98852ca79f227c63d1d23c4e4fb24c1662686d08f24a2cd3d0bb91e24a59a3a738b196f20e18b132aeaae2de276366d296f3e4c9ada126c5aae152b1a4a24a32d430a991e2a6498b713e9982dc8f53c16e27c8f02ae7c92647996031e498de479522da574992e44daf22662ae4f8a910709955ca3af253d310b709b1a41bc55d3313653c93049a66574cb4341ce4c8a3a4a5985b8a79267d91a09911e5f8b710e16e5385387c88d2e44c48691d04392a21a5c879936c08c210d2e44da9617231c33c66d3f2a68689f5749308d18e0f22ba46a1a11e599961310aba3a2348f60432d4b1662f227c59aba7396a0a93cca3879826c8714e23c23a5389897e4f8d2ab83cc5f14f31e262a39360f954c8f14732c7d9260abb024a8584b4a9e2ae928fb1cc19d5a5572b223a11d494bc8fb605611843ec55d252a449424c588db4344344351d5847daba9d827aab9592a635eae94f14f26a29e9da4a1572ba9e94f584a591e31e43c9f96616a4fd4339c9d)))
(k 9 17 0x2344943cc11eab8b74948d2ea54860449a4212627655c2ae929ce478a30612dd69274a284fd0d28a4f4850498b7196308ab849a4a548738499e632d4b05b8a591e73823c9f952498a58bf21e65865adeba88e8b90b94948504289d4fc4cca7842a967981643087908690a7994e29e418bf0b6a1a5caae2da5244d4c7aa611ea594729e584cb04fc7908f265612c64ec33c1e46583797273886a7618f4ed7955c31679873b3621a9da9e2daa3a4ac08bc96d19613252c4748555ca1a8a5a80995853f049b16a784a8cb52d2504399610a0e2264a304d22cbf10d08d146bc936ab854d7941c2de658428a32fc4d85b8b95e5571572f219ea5a4a24a868b799654852c51d3f494fb5d40e25b8ab86d82fc732dd2517941ca593a2f21464ed250b92dca9053c61274b794b10d2a4cb5a424651c9b19b24c8385c96e1472fc5c85ed3b2a651ccb09b09b1472fca91729282fcb714732c5cac209b51c51d5341d7909d862ca351c51cb7494fb57419616eaeac241d2109faba5bc0732fc4f93a13e5a92151c32d4b2a6598c3839a9e2da2a6ba8cb2a45a85b9930cb5bca59075a54304aade55c4d94f063d630db55d2526630210f214b95e45e56f17953c59054ca32e4244429532fc36c564a79572149b18f0a95bccb43424a6789f27e12ab794f50c43c63d3f2de59a725e8254b50b927413e71aae2cc5bca987796f02a51d23d3b55c55d470ae85496a47859ac2275770bcaa62f2a3aea6585b84f8b72f4658a910aa18ae85e9520b923a5dc5baba4e85bd532d50709304e9534ec8f13d2ba4285756f15d53ccb3ccc9)))
(br 142
(br 92
(k 9 16 0x19641cab842b4a2ae2454b1071e427e29ec9ad22144fcbb062d5719624a79ad2a5852c9290d073a4a5ead2ba93a19e2cc41c0c22f9071669f93a1e55d03b93108533c2149890715733c8b3545a45d8b4817c47926798a7996a585da8a24a429f25a841cd5083a8e4fc86841d4709916a9f91e3ec4fd4f64c23d5d17628a51ca786aaba678b348452c52d3f1312da5e5571792665d45d4bd067aae92ad213328ebaa4224a33c83aba548a389da9e1891772d65a53b2541af4fd251f618d494b0a760288bab167049d12a9293355cdb1471932c263933242514a5b52296c7a9e242296b88b6aba2ba4a864c9d36c4cca955c2babb9575d4e723c2ca9f8b496d3260e62e242a9eab866cb98b993b5acb2a7e2ae4ed7715754c1e6cd9771a13125dccd84aafa9d879acaa7aba09331e79821d5736d4b43416953d3f17352c31a998c68d2ae2a7aae2664fd754c41fc28e9296b4fcb314f042b1a9f86d84aac2a594514b5d43cc4987d9b62dd5d47cc1)
(br 67
(k 8 14 0x2ae2dd6b1523eca7a4215241c9510a2642647d8b35141de26c6593a08f4fc4fd0712555c13247851c8f494ef1ba5486595720e9097a053cab9f26591e1572a6c094910a5387115710d11e214f3254b50678b32c4659e21754c45744ea0e2dcc904e94e14655cb117a2dc1325e89d8648b755ca716a478538b543426c4a85b962678324a709b14e588951212f423c9116a838324788b15a466c78aea2ae5d4b54c4214dd3542641d44288d6741a83086f14e2d4711532ae4a8ab98f28e658c797712516517ab5a7e2d6b79660e22f41dc5e99629c4aa9e17a39c29c55ce7276478dd0850468d24ec184851250de1c4bd23c9b62c5bc2eeb7aba16d5aca59250b7a76ae8b5a7a4cd5704daae079b362d6b9936ae85accdaae594a74fc28c55c4ecbbaba594a7079977574a5936a7a1a1362d49984fcb793b55ca706daae2ae6e8a71962ae4a82555764d4f4c4c1)
(br 57
(k 8 14 0x29c9d41c5b8575474fca916e242598ae8b72642427c9965e89095a2c43cc988929312b4599e204a94eab853c274a755d69047aea1627982f49b1620b1574bf14eab85389d86f23c23d4933a4356b1772dd3f15712a176122d2a8a27e2ae2648f48451c3c84a992aea0e6a8588bb16e2cc14eab9521aa2dc5acad21406aa1a2cd3f5ac29d8729e3ed2137447c25459ad613b18b5ac2fc1bc86ad69eaae15747cb5a8a4fca70bf0932540934ecbf4344ec8694713e4d89d8bba8e20e5ad850a912a54c4cb165848f09daae276b797318b54c5dcb590d4fca70a72cd5d0a5b760de39c6daae2fa624cb0c5b1213a3165397d55c23e53ade2fabb9e60f929cb709b15ac98478c69694ed6b53c27eb594f15d4ec62d470c5a7636c5b4baa8e27655d6b1932ae634b4a9e5bc5ac55d474fc29e6d8e752c24c5bac647a4a1b65bca79770a7ac2a982cc4d9b6b58a594f24c54c9f05a53b23d473ecc1)
(k 9 15 0x24241c29eab85a45f10aab94b28e7c8cf49410d214a73cc8396a20e56821421a4292623cad0aba1a53cbf0d2aae53852d3f2cc55c55c3d296b78bb3042ae2fcbd1072b4a90b309f95a7995717a7885d4b4aae52c16e538b597e16b5a4ba853aae86a7e41c6784a84997e18286b5e078a7e5bc5f20e2d2584a5982ce82a65d8679e25e82dd570a7304851ce5245ac6d94716e17660a76478a294b3ec4344ec73ad22d2ab8ba9822ea5ccab9e2989aa15d41c2ec9103691e3e463ccf0abad211e36d5d2c683952484214a796b09d09f27686aba0934eca915716b04297aa789f3ec1fc5588f2ac6790a07f63c930ab8aba7e4293e929b6608a58a784796152c52d75304909452b40933055d29613f2f4a92c432c54890aae2144fc52d4f1323ecc10b3514dd0a394f49410a8689f1f230208f3e4854fc0932550d574549e624a28e9f97a5a8274b10b133c17747d3f2ae2ee9d8aba8e608738c108f51cbb84799ea58378679261269d89f2ec5744349113f2d652c2d453aae608265572ea5ac6744a98237545214d50a78a7a3e6083ccc106d9822a4264bd23cbcaae23e494568b592523c1250de33d8b3544948f55c23cf304c9e624a574a784ecbd1bc8f3053f1750a70c153d574c4494b33c49b))))
(br 92
(br 162
(k 8 16 0x3c84ca42244730a78e610aab839ad660826442aae50cb5ada0953049d0c110a9e83e56b11a7c8b513a2cc2555709d41c9915721412a8388393a10a2342157108f3e5573041f2b6847d575f5751710b6a42b586da0e56b0208d196b585ad6d3541aa4693d0953044eaae1aa1a26095a0935ac2d4cf0ad13a6da0e1262ce6d9771655ac3048fa76a19762ce50c50d1f2aea58b482d4d516d5ad3f16633c5dc36d650e71b6ab88d11f354c10c11a12ee8f8b9a7e7984683493a23e4a84f43caca2d655cb991f254d541d5d053cb291e13d2649502691e2555d2863ecc11075a44844a91212a2b47d821495574cf10f2cd39)
(br 167
(k 9 15 0x62c08b224d509da1a47cf30d533d5d0cb31e2ac10d5a58b2667387398f33d4b04690d39c6785b4f905b52510a7c8cf434f3604b512505b8f325486865b0a30252c604604a59ce5f5810e652cdb23c5b84497a9288695ab48494890b13cd5d2742742656d28628612a5c4595933547c8be16d15a17a5bb264485b99e2c2aea4218d1e434a5e8ad2444345510d57423c9d0b1b0a1674ec5e86353b62d690434871a518b634bd4ec2ac5eb1eb59814fc14e2ad0d0b716b4ec955dc1264a8e70db2f41b65e90a67a721ce5a4c089288d09d24255c1264e92a398b09712ca4284985648f2746d8f352c1f6235850b5957234954e58d08d34a1f2c086890a4856d01cc6daae4e94b272be8a5864ca58a59ce498b299e2ad8d06d84988f39c234f3254b8b0212a9c9212b425416e4a91a29c28e4a873aae13a6385842752539c4853b2cad48bf0269ce5b8a984949d6a4db23c3129d9772a6051b124a9933cc54cdb0f355d1f0db16e7daba27610e54cc7926366abaced0aba9d8abae24996508d16524c6153963c3e57d3cc0ee799562ca136ab99e11e336498cd84daae17d55d3b21ca98cf0b497d4e4c9957157594b6b1e6d84e4ae9652544e857495234b713b2ae18d6044ed852fa9c8908db5956b434c1)
(br 157
(k 9 14 0x31a4e96b4fc2ecb516102d64e8fb634b6ac29f9821590ad18d2745eac29fb0208f3e49890d12513a2629e86da1a12a6db029e96d2ca928478bb344548b68db1aa5950d634c107c93a13a0f9275251cc1f24e9762f42f49289d2a462cb55a5570b6aa60d50d5304b3ad6ac8b48acafa5b5430d50b517a4c8b698213a2245b4995f5570c1302302568c697d2f4634c0ada2d6d28be96d2ed6148423e658d524a2d264c3126d9a116eb084341bc4992a12a434db152cf91e11f2ce798b72fc21c6a8ab3bcc10f324a34a49479892ad25acab8624519aa8698224a304a90c90ae0c120cd50c1264c596a9f89087f0f30b5354355671642dcb09250c2a422d4d50bbb3e4fcb39e6478bd9610c16246aa3e91aba0bf59cbb8ae85ea4a35a63462cc2aba4785a55d31ab38ae9f617718d5ad5d06aad659d594353f062c8f2ceae85656b0c5a7e59d5d17d55cbd2869185695d04e89a1852648d08d2545691e03f8a34fd5d434a18478d51262dcfb30539)
(k 9 18 0x36d8f24633d4b08fa86bb86daae5ac998b0965039d8f39cc796536cbb9822aeb5b1a0cf63c4cce72465dc50d651575ad750b6a4a5845b473982c08304d124a15a4356b1252742ec7396a16b31e6d97715739ca908f52d694fc182c28608a917e0c12a50f5a46346a8cb52d530b096b181152ab90d2866086094316a1b648d2518106a9b6abad6b4a7a073b2652d690c7a4a41ca950452c4fc919773545dc11f4fce7304a9847a7a505611234944fca9a0e3023029fad6ae84fd0d2462ae6793d0b9a7eae8b29232d654cb39772ae11e4cc928fb63c574e730424ac789284aa82678aba4609b63d0712518b63c434479435aca0a7e5ea72041d5d54c20eae85a4e7494bd27439c5dcb28e7184b4856886aeaa5873b1a11f19e4fcf31324955d14b0ab4fc4fc24ccf22cd508f9e6435812d443450cbd11a17a17aa19aa10d50c5993a0cf50cad0cf8cf50d53181166302bba6613a3025688d1652f42dce70ad17a0a764d0d3553f4842c69e890b1a19e2ae9faba1b359cab93f434316ae8b58ae9660cf5ad676cc19eab96749441d3313f2ce5597a21abba72046b1a5697d046976b6839cb295a3542cc7791ac284cc9f95a1664685e4ad52d711cd2e24941394cc929cec293a16a50c59a7a08511ab686d85953f24c27e499ce56839d694f4d10ab8d511a13a55ce705f91ab291e3ec598a589faae8faba60ab20e755c28ec094b18d2c652d791f62da15255ca5b1a999820f95b4a397d1520b550ca5a1a14b2d4ad15710d4fc59d4b17d51cc15d42ee54c9d2ea1166a8bc8549530a955ca5a663ecc15a531))))
(br 152
(k 8 14 0x2ae17652c428abad26a9e64aa7650cb18b6a8e52c5144ec4c99355ca5af219e1811b6ab9453cd4f13b3ecc114b0a7049b0e6eaae5486a81326aaae58ca5b0e16d09f30557296bc94117d53cf1048cbb14b5d45d485354b50b70429a5166274a705991a2749916a3ec999821595ccab8b513a2b28682759d2da4344ecab89d2ec0e6ab8bb64c55d6f0e752d6913d13a2b42b5750c38e62ed6d514d504f4c71762b4d53c4910a7196254ba88504696d24419655d4530a2ae32d75274d50a989f1aa649e22ae41ca9079ad26e8a182c4dd55c658c397526411a0ca368952648684794f27579061d0d1792544faae2aeac95310d1813cca199353ca70e710d55c65a6660851408529d7728eba8cb35422d072d487)
(br 157
(br 77
(k 9 17 0x2c45a95d0cb0b1264264bb0992ac2c5691527881229c91e5e8788a7aba63cbb8bb8c597a9c9aa0b59e2588b518115a2d255c8f054a4a5188684491e28d392f415d2d4d110d2c4569e631e51c5743bad65ad392ba1f623d692f42c4a3091162558a7090b2656863c369475ac7997e2d421c5ac932ecd54fc1322acd51a20f35742baa39575e43c51f2862426896208f5ac62c2c54749436d570ab35447d432f4085234f315d2c4558bd2d5231930bd4845d8a9021a9f9e65a8a960458c5a46345eac2594d51522c53928a7c85e82ae6595d1e6355210ab17a13a58a722ae574575392a50d02b5212c44e53f3ecdd06042a436962b58de3546d82f58f04e8369125e8a921c53c235470a95dcb195614729e584b19652ae5e8de1aa2ae43d6b0c9aaec386aa8e28e63d4f2c64991e1470de2ae51cbd0bd21c48cd514724c3326a8f92ca6d91ebc821c379774e40db55c8f28acf8a78fea18c784e54f21c3555d15d18f24c3f868a7e3025754f3cc55ca7846aca3e462c3696218b53cbd1bc53cab10f2ba31229eb2aae6da1a0ae962378d52862ba50cdb1612ca5645ecd38d3b0e5cd5d1812baa281fd5d5dcf347cc1)
(k 9 15 0x9295a30a254d516a34450c23d573265bc53c92a725e8588d121abb85f82245a48f4e4bd04942fad25e86891a5b85196215929e9c9452b44948688f1f65a82b56d3c411ed6862c8f2f449462c8f6346b45a58d59cb682c45f8bd5aca0878a4ace8ac8a70565b3614ca8b0b4a9c8b54345a4a29f66aa7e14e1a25b86897e2723542d65e8b72742726a95a2a42ecf10bd16e6886a96a478688bd13f0d15a49c95a31e16e2b53f1625386a97eb38ab813a6a8bd4e56f1dea1a4610d2144789909502d5252723788516b6348f2f41e65a97e1462ec21ca70bd2ac10a4796a0a71cc29c4ca720935acbb2fcd512510d3cc519622d2689f206d29c29c951a22fc585694945682558729c5a85b48517668856a9e4f4a717a2645a8ab96f344a984e85e95aa7b161aa1f22f4ab1b6b58c396b0e749468ace478909390b4a9e4782f88f5bc11e3785894e14e439dea182b5393ec2ca4845853f1cc14e39ada27e428689761f629d390bf1f629d81434c1))
(k 8 14 0x4e48d08d26450c6d1072b422c4c96621e3e4b585e47727a4a8b287caf21e6b58ab23426413e8f9e62ca2656b57455c478b2a862ae8fa9e14307712a8f9e6286b594e0db126b59f6608ab82ccdb50cb584284297e1827882f68f982ae9e60e750c7996b2b4d1157060aba7996a2861072ac4faee4a93f13f63ca797718f27cf30c78de6789f8ae9826d8ae90751c304638ef1072546d8cf5ac41c41d6b28e458b694b2722ecf93541b65ac67a863ecdd))))))))
(br 119
(br 102
(br 101
(k 8 14 0x508a2a6250c25e136ba8a5142a28baa1e4e54110f14521e21ebda82b583ac8f8a12eea0aba10641cbf5fc5fd756bc7b2e60af1825088791e6d8284db11e24d6b09354c5cc6d96b2a6438c79732dd330529c660c304c18a520c9990f2961061b6b983090e2d6998932841c6ab8abad25ccb789d96b4e42954117752c21c4cd071d6a3af227216eab8204b75dc36d4b50d2508f842af25282a4b723429608728e4ecb11ed690af2ee7c85798217752c4194a4788f97311e4d87c9452ba2d25293324cd10a58c190650c284a1ae697852c8714b1622fc7b51c28641851d6960c10650c9d8b2b984e9312fcb70bf24c8b)
(br 113
(k 8 13 0x27e31ea39230a3a7e5dc91afe0a7514a78baa9697827e43ca717e6a845a46b584f8ae94e2bc4fb166a82bcd51924797913f2b5611791a22ee538539aaab82f4a713ea18282548a62a62fe13ebb98748ca709194e5aca795a22d3905e88529c5d8588bb14a14e5689d92614b48caf1232964fa86043ada1eca50890831ec5f93e3585489f16208355ca594a14a56af20ad1232bcdb029d69272448912f41066d8932a452ca502bd235dc49863a8e2469d89d94a58820d4b17751c20d5714b2349f23d25)
(br 117
(k 8 14 0x48c5049f853a729f93928e4ec5e57357457449a9e30e5cd571574ccb72862ae504a7a5e16e13e13eac8a50bf1ec2c53b17308f61c419b62865b94e0c78c794e4faa60f62dd474cd0715714305295927d5324610e9d94e13629d4f30424c1642dc8923433c5d97a33c5d9363064cc1129fa465b85b926c5819e5db164189997e1521731649b5e44cc2e69f93362c4cd7929c276ac95d126152224304549064cd570db14a31c5da96478428aba761572b25d8ab94e1873d45e8852dc890f52ae2ca55cb727647a8617314b48ccf14e17351c6797e07b4ec2fd4714b2ba9197a2b253cab93b29413e29e55ccf30452cbb14e574db0bb2ae9786798e13733c538ab91e31c9328525)
(k 9 15 0x16b26e2c216ec588f2ca16e8fa7e0b74fd4928e0bd8b2ce862cbd4fc2bc2d91e20ea489fa3e28e509391734dc16e9285791629c5fa76ae8ae8bb8579595fd2552c2d29298f043cb7296bb8386a493920c9b94b4bc29d5917955cae85b9a21792952520c24d374ed93067a4a26e97ad62b22b2494b71255744ecaeac25ac5152f12552d830584a7304b5861ca74bc9caa617712524c27255d3b2dc1a2a2a5e33c831532aec3897a96a19760449362bc244b91426a8a9a7250c26c2dcb0b0632649953286a7850c5b1392863869f863d9355c41c56aa653c830528f954ca18a1a0ec3816cf932614250c64d3b316838575934fd731591652d29f98713b5752329c574ab861d4f2dc2845a5392d655ca18a594329e55cc12bc15aa793f2ae214c397329d330574ab95e2ae4f89b18b5d426d6b3044ecae93f17355c9996e14e3164f8609232bc48cb750c29462ca28aba76538ae95727d0734422452cad13a2ae52829d2307f21e48ca58a589fad243d8314b4cc8f1a32ae282428abb1a2d255d6514f52d43194286528b70ad24c214a714409d3048f06093e1825791214b23c52d4326656822543246538b60d12b42b48114e2242965694a16555cbb042aca4ecc114b2a4830a186090624d570c7aaea585fd4b282126ab94f43c2b260a661262da91975574a1494db))))
(br 103
(k 9 14 0x4fc5ecc5a8e2b21f622c5da8ab58394eb55c1723554523a3ad5d0a290a5754f08e9f626e51ceb13953c3edaf048a9e55855ca5078a3a3ec9b0e50ae8c22b2214529f6609d611617668890a9e4e4f520d930a396b4dc484d114731e2de62d8b2fa2956b0a50ad475794dd4f1372d64585295629e1a25f85f9161470915dcbf09b5ac6f1311ea294ab1470f553cb5942a2853cbd2ca9f89b1bca291d11d316a7aae4c5c30ab8f147455c2b290b167a84955715753ceb0f54fc28e8eaba9bb4651829451a8a47475855d1d18b23a788e50bd1d65645ca7223aae8b2182282a28474a90b93055d0a3916788ae8574eb4954b0ab9ea56475a72508ac842a8a3acfb5cc16f5cc21dc35149c868a960a92e55d17326e52c32d413ac304245453ec5bcaea9ea98a5845a421169c89f94b1f64e43055d1165c80a152cb2a4a60827cbd0b991a2de4f8a94955d1590a1574a5827c468a1494bd2a69c9d64c523022cb905c9f648ab214a3ec5ca8a1220529062b437aee5d9ea05bc8d22d791390bb90a2965e8bbaae5cc2a4cb305252827583ac2c48b20c7d94b53d43)
(br 109
(br 96
(k 8 16 0xd12b49989993a11f2755d09909110e569430a1af24cc55d5d09915d4cd6b16f3ed9b043943125224ad27c17a5749e91e0d64d8689332445c8a1354af0519831394cd790aeb262e415a5798f4cc5b4b594a508579f654c2bd4353c146b594315e2ae50d4f13d0da16b5ccc195e14a21c5795a2ae20c9b3445cc2bc43ad699a8a2d264c5a5730af26c57b265cc5b94356416eae9452d2c18c18a795764cb9b1e286b58b487da7e60448d5d14355c43c7da9ec48b08b0a4a5ac50d4f08355cf90478872e448cb988708750caf1830875cc9b09b10ed384197610a2844a8912dd6508f54d3b0a30b0a4654c55c8f04da4654c47aba272214a594230ea193211e2b2574a10bd14b29e509571ec4f455c9d09d5a4b69f228610a16c8f1060da10e5e942b284784290630ea18a127d250ae95e1423025b55727d333ac2ea7d95726653d31)
(k 9 17 0x50c4c42249d0872b43e4285312bc2844748515929e1429c84389b5a49d10f0a113b16ca711d61c4754115929e998fb24426c274a1574b73544753f28e23aa78ad28c224569432bc13d3e48530252d4507590a9c8474d528a23a2b48529613212a56a72488ab8508a9b02538b090a4e443cc3a9e2b20b29c93252c7d93a05688529c652823ec5095202553f214a3574b90a70ab139504b90a5165242574b9264bb05148506d145214ad0a71572ba4c9e257815a57a8632c8395220e5d8438aea7653c5d429cd54c42e4730a715a32c83a3a28635432c6aad2224574a1a465782e4993ac0f64c9072949d32428c28cad1e216f2b456452c2943dad2569e2578568f121455c5a54316d16b2b41b4f50a195aac94f484910b79574ec276ab8568f55a56d2a410a7c96914a1765a4ad0ad41d4505792a24642842952ae9a207593223a2bc759122961d64d88f89b474a112320e5c87d8388fb574a5853a861aaa78a18b74cc3d46a9890ab1123ed1d4956927449455c28525604316b29ea1d62eaabada12555c494838928b73aca984dc651f62aca35742853347429c2152511e26441d6b16e32caba761415749f8839254eca987a98152c59423c99a3a3242dcc794eab82ca929ea4ed435a4a914313a09d564a19810b4b0ec59ea09914e54d8b3ac5cc87a760891724e89118b12327427553141244b59ea24615eb9a7605c94e428913ac5b0225255645bc9fa76276a095615e61ca18a18b62acbca9e14626c4ec29c3f9d654851ab21233d49d1332442454f285391431ea51c52c50c9cab2918a0a7e53c55c91a760489aa9fa3a2a62b4a53c4bd))
(br 106
(br 142
(k 7 10 0x2d22e6b795e2c25242ad592443169f946214244d28a31732dc911493ed6f1571a50915bc89215450851072bd5d055ade64c494ab146b785e56f55c99855b26b483ec55ade695450b49692acc3b0a448a389db0a54d070a34fc16e4493f2555d274146ab95d13b2e647d3f09d08f13b1ec5744e912558af04791217ec5946b48ab953055d532fd334c4f1)
(k 9 15 0x48c909220bd48ce505b8ab5749e9820c114b24a55aee17948418e60aba52c99a8e0a3304a493d5ac48451d692de31a674995e45bc8b52c156b5a720c597a9ca4a04798e4c89d1492855d48caf0c12ee6096e57b1a15e56850d692741f2578c121c286578c69423ec910909424d860ada06095ebb860a8e54d5d53c11211f2dd3f26c15e4284d93a7c82bca115631c2bc9d41c0e63ec9b0af09b55cb5946608142468952da5793d15a4881464a96d1742146091a4f456972a280e64c95627a538b70b714e10a438930852ba399ca22c0492155d0e655c485252dca71f6b48850ab1072dc2c45ba461f6494a15749d19309d5cc4584e97748d390ab3c40e65583996e17e326478ae93f29c57462d3f2f65ba46609362425a4788b0a722d22d24e4bf3ec2841ac5097210628e3997e2b220c2e49321c3162c96e0bf10e9f9393ec22c2b4b689297ac991e5582f53938c910839060a141d732862d250af62f6a399f575232ae4e49b1262924e4c194516b2de23ec18b5891a0ebd88b5744e423c508b92d2aeb262b25148f84689d2857310715d64c932ac2ba4e52338caf4ec614a79530e5165182182b4a8a1964ec4cd572a62fe266baab24eb3a2ae4cc2a64296f1411f648a8a17e32c559e2b68a595728a9ea6214655c9994b0ab18e2ae2a69999628cf119314b2ae78aea0a31564e85acab15e32cf1157214a5a8a1462bc2ad8d17232c29e5b85bd0732c9d0ceaf22b2b596916f5945a54f2b5210b70ab0b75dc8908f2869f8578564af2f4564ab1692dd234e4f5))
(br 104
(k 8 13 0x9e89e94a2863949194b2b452cae9691825e82f460b36a38484ad1e25741947d8f11225e93e08709f234234b73042dce50bd244b90b717908d2ba5b8529214bca3196196a18608af3ed4f08d1735dd572dc2ec58a5e10a234b909e96e4884d8b73044fc609072b416eab94320e2e6b595e1961464bd572d615a5bc65897a96a994aa286095d00f6b7a86574af3ec2d22c2b79f624a1367daba5b8488a295e57448c484a290a2465496e718305452d20af50d570c11522bd5d0a915e21c294c15bccb18f2420b65c855d5343c15a4190f2bc5e4bf26e16e1f24fc9326cbb4ec14a20ea989f2465182ae428a9484b712128a2ae20e55d3f4ec61c9daee28ab59532ec05bad2469525d44294506248d5a52132cf5)
(k 9 16 0x10a09091a5b48508d4e4ae97208b2665893a1330a796ec18468a14ec52d5312529eb48a5a864e97a0de126998468bc94b28652972157286574b92dc25e4ec6f16e043c591bcb9aae28eae95324c2da998a38a39262dd5d2842da5ba865e95228614223c20d434ec2f2b994321c1ed331792ba4cd5306f1574952f3043ec51c4bcfb5845f4b695950c998b6a9e23a16e5d43eca7ac241c4cca79964ead213329e6584ec8b55c10a8e88e93a97a8a1532141645d4a111e4e8a39771624e84e93e2f413ac292a2e68eac2133274b9aae5b82a63f84793217e2659d30e4e84e92a83aba1f60b75a53313216e5e451ca9a66264266ab94b2a665aea27654c32c4ed1d2dc0cb24d5328e2a69d85093e5dd07574a91832761962855315729613b23c23c65aa62a650aba2a655ca1b0e4c82764784790a225610bb4bcfb08328654d4f02f5472dca9a666099209b15660848c5595e2945b95356424ca28b72e4514132558b72bd770b72a628eb095725e758c08a39f654c9c96b2ae4bd4f2620f611a2f4eb14529e5dc9d94a1723ac4cc4bd452a65291e28a2951f05a53b29e5dca51d6a185b84693d2953132ce502b4f12944c4918a52e42b424d1d08511e7a897939284989621ea132494978a13ac8e94f2f416916e2acf52a41f2284989724285494a2b407b3ac9d9525e80a315222cf55a45dcaf2c45e9e22f229652943262729960bf13e1325b8b09575748502152f15a9098e1ea294f10a5121214bb179266196ae8f50eb21c55ca52764c4a9324e3))))))
(br 154
(br 162
(k 9 15 0xe504c54b2de728b798210a3946093359cad042af24cd6d0eb0eb275530579b614a1ca6083948d3e4cb0509671cc6042fd5d3043056f0c12ecdd18115e14f28c5e5632a62cccb33d6b0e513a19e4689d8f92ee61c498e33743745d8b558c13b5dc36d9b0eb14a7cb460b72bc529c610a2ec5dcf158c1a2468dd13a5acaeaa6658176728788d128c1a25289b36c33ceb0519363acdd68c11a7896d1ba2ed630b5ada344758c5aba37553305570c10e50a53059d0a4aee3366d85d9ce568648e727417660833d6f2b57d1a50ad16f32c5bc4e83095e4c8b7982be8b59766e8bb8e70dd0a5394739960bb344c105d9ba6d8d79772de61cb347d430ae8cb2741b4234eb15e4f9af27d812a66e8a799e15e302a795d39cc10a99961962bcc119e39cad0b699638cb50469822ae529a214a214c90b508d15d6bc61cdb3046482343449f5bc13acd8c3982c084faba54cdd0dd39d1f3cc1d613a6d9821b65685f56b17d196b38b5ab20cb2c432c63932ae832d6733a16626c5fd9d5745f4b3b224e8ac8c0ace2cebe9826e854d5d33d39046ade2442da16ab58d12ba6782d4ae99e659e20b3304eb031d330cb17731c9d0cb13ab5b020a72d632c9d5bc26c5ac7995eae85785785793ec08a193617750da50b595e2ad6f3042eeae96f066cf32bc3cd8759d390b5a865d9ba16730e5743e56b16f54cc115a176538d136d07)
(br 156
(k 9 19 0xe314f33c15eac8e70e753c54c584bc94315d2a4a99d62245990732c1ceac8ae9632de2fceb18114abc96b0a998f3ad4f33c14a6054f16352cab95d0ac989694c6851afaa78cd94e48ca50ff2cc55d0719b16628ceb1a453c16c2543fa9e2ae75b363d83ad4f54c3ace736cbd14f0a10568b39667f98e738739961852c22a6bc94f32c2faab959057a1aa789297a67862d59574eb1672c2302bc867567266ac96b15957421e2999b0528cf5f4f90a50ad08726d9b17d3e461056867936c08ab2b22285ac9b15a14abc85e4a35f4692a61593025697d1425e4e753c1633fc54d3b2942de5e95356417aab9592a6c08434a517d604aca9e4c9b66081792d6cd98903f94f5e55336c41ccb15916b22ca799e1530e7564abb3a635812f4f50759592f49d8b3863a9655c4ecababa579ca2d61ad1776947db02a7834a868991f62f54f6a45ac2d6abb7a14ab182d69daaec0828cc719e1b4728729813044ea9e2c630e5acb396313aa7b52be85794f0d495e43ca78ff17d1f62cceb1a55d01a4bf694132639421365d84c87f94256858d852f432c638604c71965287d9762246748d15a0c7694991e415eb59ca0c72641325fa9e29e53826427c7715657a664e8bb813abfb365dc60cbfb5ece86bd9d6645dcb5b4aae81ce6bd671855dd331832ee674c098526453866caf5ac2854f305590993d4dd)
(br 174
(k 9 16 0x246688c11ca0b7142878cb15718258cbf37441c5b8cb1826d833d610cb19e9285a9e60c1a4a3cd813041827987dac26e836d570dd41c6586d9e60b7374304cf2342ac2acdd0e5157374b71250b364ccf5dc33c6d98233c688e31ba9198305ab367993e0cf1a21a2bba4a2dc374f339d590f11ce0bda465dd571ce6083cc3cce730447cdd19ea7ada24a32cb58e758c39c32c39cc11c6bb8f3060ad628c43ccb2ae584dd06da4a5842c255c519ba2ae6d86e97e608234c11b6324f348c1762ac6b0a947c508a30992742d4d141d3b2bc33a584c093a3162ccf309d17e17ec5a0e2c26581b64e8c595217e33d79494374a9a0e24a7d8b3059a1e53c548bcade6597a2c208562cce8c099558432cb519d2daba96e0b332cf305f97a25432c5f93a0b332cb541cc9032c8f316ab865ac27286e8578db26c5f85e84daae678679ce17e6bc5656f0f335e4d8bb99ece823419e9bab253c9b19b30eb68a78cf2544ecbf0a393633ccb5e411a19e49b021b62da9195355c2fce727632c8f06bd4726ec09590b55bc66c73ada2fcb3304eb0cf0db18933c5a89d88d0c147cd109917e1665b46246913e608c094716d4eca9374f30db1621b6548758c72d46045e99e1771962cceb19339c17acd8e71966d9823521522765a85a9663056d073982675593452513b1ce47c5e817ad79771bac086e96d23e39d4f1231ab60451a766085e86e962304e5584ff)
(br 165
(k 7 10 0x659710cb564688ce8aca862b25c55724a6d8a79ce9e8f313262456875867ab2928bc8dd3cd4f1574cc1e67596a2c636c33d590599d673a4a60b0219653c1a2aca863cc929e21ce2f2179675590ad33caf0db15913653cbe982ab85a9332f253ccb39432424a679532f472832d530bd33cc10cb057acebc9871f6988798d10bfb465e4b39967f82f43ac68a4a2b4b50ad17932ce51532f45a8e75e4689330e7494c156575)
(k 9 17 0xcb20e051a9e52ad60c11ba39581584244c09072d6a4814a3ac9916b53ce51e215929e7296e2d63446043023e4db5ac73a9e608608f1495631592d616d15a658c158d751612762ea41ceb54c324494bd064a7630257852a6219e21a4c45d8851526050d0b6a1a5eaea658b6992758b68798cb15ec085d4cb2f4e7177344b516d0b6a7639c67843d6d0b7ada688b796d53c5bcb5826cbd13d294d1564db6342d5310b5067a1aa7867a4a19b1969294f37261d6d2fa2da53d590a316a17a658990bf61c53aea758b584c88694e2849b3753b0c5899375310b71e62da26c4c4346cd8f6519b6a78a79252a629e6e99629e678a792539c5b413e5f8cb12a5a821a4c4c59bac38cb29c62ce08374a3434468c797733d4f04a99e0e71b69e85b4cf2348f19b62c63ccd9771b686a4a75b0260833ceb23e14ab38a78b54c4344294cb0990a71a257976a18a78c0a3227a5a86e9a2052a7668b3a1462ec6d86897548d872dc56408d5ad596743453d0a716a36aa78d1634167375815f4734ceaea609ca1771ce4d8db17612241cbf054d072ee518bb18e38c49417d1ecb698953cc12a627cdb0a333ca50e31b63441c636c469775ac5b4b506097a68ab22ee30467a9e57832c60895065b2a9e96a61c2d54f4c409f14e11a4ca0e08d345252ec2465e9b638c0bb9a29299e31c62cc397a324718db28c2ee33cb11073445e9967a9e2ab87f8db19234439c2bc2f4ba9d6658c90ff344b50302ab98f2ee51d6d0c0ada1812fd7554ceb0658b69b61ce36d573122da624f36041ce1b61ba39cf3604c78c0aaeb6b26a7853c2bd676f455d9d07590a36d8d3325d5593040c136c689fe20e2ccf52b2788ab97502bd8d50cab8c9aeaac8ff39533)))))
(br 140
(br 114
(br 117
(k 7 11 0x5b996978cb16ece85e4cb29ebe85b97e36c739571452c252afa29e678da1964c89327432ce71b633d8d0635452b2594c28bc89914b4cd9d32c8d1572360b32e4db19e0b75847388d2ea09b33d5730458cab94f0a91725b8b32a608d5e4cf32d5d0bf11b0b75844c855d5d181584c125e35832c9918246c979661ce2ec514ac96e2b228a5b982a19ba0ac95d2825b90a09d2dc6788552433c33d1b16e4bc930b996e2942dd2f32ccd)
(k 9 17 0x2962c25e85e9435945a4266b496114b0b75853f2b4a0b1a0cb6349d0bba66be8bb8738db2d69f9235745d42b4bb83ed3f2ae2fea19cec68c693a15abe85acc12aeae8bb97516b5745ac99859a86608635612fe17933c6da86a5833aa3aba2f47383049b1a267868873967304a19baab95e04eaea2aede8abafacd8ce97d5dca994aac850d69026cf914abaa82182ae8c18a51694bcd10d1266504be8a094b15d5cc504af15d524ab13304dad217555d5d34452455d5d29cb719ebb8574b702dcb315e68aeec582e6a494ec089995d24614e6d83d95615d0492dd9d1824682dcc69753445d4ab0ab29c67aee0871b624d7519ea9ab2668ab846cb1ac2524cd0cd5a4b7819a8db2660cb1b022d2b0983304b4b122c2b59772e44bcc19692ee668335575f45a57916e32c8d95763c5a4b1a5e5dc5856b0cb60d810584b719666a8211a31ebb8215432ae73ab2c68b48b48af11f3358d1612fac0b2a2ae2e414b2b4cb3e42b4cf18137565157161304112b08c12ae6685853f02556139cc12e55d53c2a614f604f9167594931770ab19e468234cd3e4b795e33a5bc5c8568448bba3e66aea33a2fa6756f08714a6685697615a2de4384e99abaaf214b5d419abaaee2d65c843ade5999619608732ca78c12945f829e6d94a2ad4b0a79b62ac635812e45dc6e85f89b3055d17f15347cbb0930c094a5cd791772cccf05f9f22cc6086d95347c2dc53ccb5dc5cccf3351b0b71ce15e6d85e54b33c32c6786d95eb7832ca715e0db69c931832dcbb8cf3354302e6c08a32de335772dc49849ad62ee374294cd54c29426cbb1462d4578b995357422ccd33c574e755d45))
(br 162
(br 121
(k 8 16 0x85055d1d2de658e30cf5b4b50aeaee10a368db06645d5b42cc3699d5742049d3ac679921661651f250cb5a9e0da5749936c57411abc8b33e4cb0b50b992aae8a7a96678c3842a66302a78ce8951722cd5d39cc116f06090ab6818e528915dcb482156f085244a596614a0a52156f0cb126a58e7304ad0529225bc6c45696a16632c5bc5bd6d214c10ad16a1225986799d304634cb52c8d04f8429721b4438369362f22cc2dc871b7173264ff234c1574d10a18b32bc26c598af14a5f8ad0990eb54c67565324294d1064aba604850e25f85f9322b45885f95e2d65984295d132324b704096f50c59859aba6593a19619e56822ccb2c45bca78cf302574b716b099574b31e460429c4c8da29e5cca18abace4a8b5853cb595e4aade29ea582dc8d09f04f90a4db4a52cd104fb162de5ccc58af2cc3fd1f0b10af2342bc9f59d5d304dd)
(br 161
(k 8 14 0x5a8e717230410ace8e71766885dc738d1304ce99e1963e4538cb3fc6d9d60cea666d98233c5645d5771b65b82bc8f8ceae6608a4922688658ff13e7199a0db0f9162658ba96e33c38d773344c86683fc6d8da758e73057d0cb2a639c26ccd274176658488528d68da2cccd0852662ce47cd129e2d2b79821821065cccd4fc5a46093f2ecdb0b2a96334cf2b42644e8be98215e2742bc658db3056f0d10538af594cb1593048507f95e0a7aca6d98233d4b05795a5ac6084d9a25d85399919922c4cc45a922fa7c81b6368692b45b88d10a304d1334dd)
(k 9 17 0x558c78da254a98b4aca3522bd5d14f14610a26cab1632bcf936c5d80ff264dd2145086e9262e636ccd1731b63e4af2cc678594930f92bcd10d10bb3e43342a6cd91e6d87c8c119e508b30b78334ff214ab3744748f8ad0f921454cb486d9f22d28f99a10a3e42cc7c99a52c334d15dc344bb9821b62923e4cd1a2b78664eb1025249d5d4cb0d10b39872d652cb368426453caead22d26898208513e2bccd0852e45b4a78bc967166669827c857ad654cc59af0f51692d657a8e2c6c78578ab5dc6b1770db2bc19abb9473fcb30db2e62cab1817eae9fe2ad8318f2e65b85baee3023355347c352ae86099a18e17e668ae96e2ca5dcc11ac19a52c5dd5d1acaf0c116e5d8a584eabade8664668b995eae8b28ceaee54c7cb0215e2dcbb21567374172c78245830af2ba63d772dc61d6b0c09ba3d4488b5172a385dc9f334e30dd2a62cccf0b1833a2fcc957466aa6bf84f84f96e2ba578bc9fe19667aee1fe2a6648b71790b762cdb085316284cd15318267a9e75a360294bf28c28cae89b2dc21c608b72ecdd09316e2eccd0f91ba65859cdd14667830428c9b14a0a52142dcc1334dd34429e6083246794635eb1aee2ba176b19ce2ba316ce85fb0e0ae942608574c12fc6587c99abcaa6758439770d11962fc5ca8e27c738214dd0af172ae8b52dc32ccd38d57)))
(br 174
(br 102
(k 8 14 0x26e579731662fd331a20c12ec5cc10a5ba4633ca99d638d570bba92166a39411410b1524eb0eb305610675692c25d4db2ee23e19b5b4b9b3a5fcb09ba2e61667f8932a6759961b62666085b82ccc916e2ac85167166b08a394f3044d9ba13638d770dd33c2dea09530cf524eb46c21452c9f0b724cbd3062fea589bab21734fd6b11d51c9f9264797f26d8126cbd1965482f53f29c51cbf942cd8c18bf94227eb993e28e60ccda9e6d82849f5dc48c64c759262cc2dd7333c1a427c8534455c1725986757f48d47091ab215ea382bcb115632d7752c5dc55c60d9d3025e858c8f24d3f38d25)
(k 9 17 0x18e1e6599630b31460e2498c91e616628e7997e2dc22c59859ad6659fe1664d9ba1e61e66485dd1d0599326e86486eb5eac96e14222c264dd32c2cc649627581e6718235bd0a09495b46d079af631d952d2688e70c08c70af196a3842a921952dacea8232a6049946c19d5b5413024dc5ed490cb52c30234932799ba7f813ac096d3cc5251b0f30c916ec58b31490b35051b3745bc302475af2e652ca9992659d65489289289299e5481ba8d88d93224a519522dc33c5acdd166659fe06e94746cb588f065474a916e5797a1812544f98502cc9d32c718b4832a7e6d8cf2f41744fc8512358cb69a25c82ca55cb923a16f1722bcf313f11d254b708f35e5e4cb3acc91230f319e5c865842842aca19e6591f3ccff344b509f091a6e52ca396723e4c8b4b1628c2bc5518b5b451cb30b5966ac9fe6e847d5929e5c86e83fcdd51ccb093172678428265891372caac864c7b51c5cd3f3fc1e65c84aaa6a78ac9470aca8e4f94f2bc09523c2f4369661d40e25e9429286054729e7d85e8cf93f6045ad734cc254b68c18c9a8e92828ed7b025cd331734fc85474db09faea13f2cc9d04e89331c6d82ce639e636c9553c2cca791a2c2b186d8b31e61e64cd4f0d9ab29b9632bd7b2ce266bb865b062cec998b0db53c254f32ea31617ec199358451d570b319e0a155ca79e62ea5ccdb4dc2ac254db1832cd3f4742ee0b3625614fc126b09931870c7584bd966a389faea7f9ce0798929ce6385b9b6a79731890b731ca9aae1b60c95dcaf0f3062daf285571775cc3cc37e50aaecb99e2ee7f8798ff1b6a7a962a61721255943cca78c0aaec492a564a999e37454c498f30b9085284e7079923254a999e638a78a7aca1723cd5914f54cdb16f2a659a6e2ee3162ccac9ce2ae2c673b1260d3f3acc1))
(br 102
(k 9 15 0xc125e14e32d572c22d62d2998bb865ad2ab95918129eb0afa19646d9514930254c4bc344b7196305571612ae9f868ad22cea79410ab16699ada08929658d412ae0b722c55a9e2864fcab85993f2ae50d6115729eb494e0ab5dcb5a6615727c55c3048d2dcd163411d5fca785eab22b24f8d6ac292892892aeaa0832d750bcaeab48aca4a688374a596314a638639415d41423457514e14ec0922296048ac2b78508ff52cb1a82c6a3617350c6894f19b182b58b68b6ae660424d610f55a45a4bd4953f163066caf6044f8baa7eac8ba9492a6b68be892adaa786595928652ca7b1a27e2ce5fcb595e58c336aca86047b3692a9eb4a666d8bb8b79731b62dd7358c2dd33504584b6a9e14f2865d571564286ba8baa66a988d8b7861d1b54c4cc5aac6baa922da05b926b9ac25642c24bd755253f0b0a7e25ea785b8cb50d6918d18d032d61634b533a978998b50659491423d4b54bd751821b627c564a11962d259831e49ad233c6595292a960a150c304930b98b9a865257714f61c4ccbf2dc11e5e48309294f0c758c8f116498a494297817550cb52dc7044f84fb3a2b2a18a14952302fd33286152285795d450c27d9d29c2665fadaa9aae758ac82869193eab8ab92613f5a4bd05eac256458d43036d8b5a4b195909f5dd4b08d2ee2c466c9f55c55cbb93f296a391e24617755d3f0d1133296c0ab217ab090a1615ac54c2c2ba90aa585848f068847b0eceada10a23d8b2f2ab8214830bca824798b14250d6302ad3f1790934954b23d694bc36c51c9f0b328e52d2f19b1ec51cbf46c4bc2a54b14b54c6e8585471430b55e54b5a42947f87b0d121d77052ca9294ab32ce3)
(br 180
(k 9 15 0x2ec17aa7981176659ce29e17d53d6f0ad29c64d33133196c08bb37450c50cf517e27e5d8c70cb38cb516d1765bcd102b4d10cb1fe5e8294e331c2e47f99e0cb1eac687aa3a7596a1e64cc5d9baa582545b9ea0ad52cd11ce2f42f4e305d9ce17a718d131c6d9221722d42d4f51f63441a23752f0e34953f0ab86587111b2b4f551c759634cc4743cc65a6631e75aa62ca1ce1fe6dac63ac374374e313336cf550c2d40b32ca928fb474db1c633c2ca5696334432c2ca929431f66d97a23a33a688c695a6ea96548234b91fe5b450c5b4a79fe14b0f355d330bd53d1d1430bd55cb5ab26e8a394b15950c09b3ccd111d2f54f32c53c2e4aca96678928c99f650c52d6314b56431e26c3cd1d52c52ca553c302a78b69a2a386056b23e53c474bd4fc18f28e57a3a2a6b18a5a9e999b60494474f364d4f4cca385784e8ad2e5431810a71a27f83997223a548bb4fce70e714a33cce8b31b6928c0af2a58739f656452caca661574cd530ac9962746ea860235812558d2da3754f3acc1)
(k 9 16 0x2fa2a655d6d14a30a4e875a3a648cf11d1415b4b90b195a27e55ca4ada68825e11e52ccf3d454ccb47455c55cc9196b68ac8a4942ab95319658455c658a516e7a8ac98e8e89d13f5b45244fd6d0955844e992c084fd6d0a58a12f28e99627e474a599219224a4bc52cff0a52bcbd0bd32c46832465a962947c8b5a7e8eb022c2504ac95728631c32cbd634e30ad1fe6896a0e72fa53c5e8dd55c55d530bd0c58b53ac3acfb474264dd52c4ccb591b0dd1d63e5571331d6a987c87d8f936d4f5b415a214db19623a6785689f93a7388e82947b2a639d4f2f452cb58bea9e6eac20cb2749f89989297a55ce707d826c8549415432885264bd0852b4be9b6132266c29baac8b28cb1ce14b27e5a8ad33c1334754b27e6d84fc4ea3aac8564564b92b4d105cace1d656473a7e0cf4fd575b5750d1073a7e29e6eaae1893446645e8d155d330c08c0b161a3326c4a9eab831673aaeb1833c91172a182e434e214a7a4a8e9b61b67f828448c49a4a12a7d94f33c6d9d623a6ea96b2839c2f4cf1baab863cb59b63ac5acdd4fc2e5430bd08512a53d1d1d623a6ea96b08658cf02cd3f5aca58b5a66266c29ba17a0bd3741ce5e8da4c8fb36c59452caf0dd5dc4fca595727c2bce716b2344fc568a191a52cb934559634c1))))))
(br 161
(br 102
(br 145
(k 9 18 0x106bd8929d6cc8428f52d5650dbb068f9feb28f55ac15aacaf65bcb98395a9322565770f50ff32a5dd6559d8d0c89994945956b0b2b32396d496aba8bb8344c68a75945ab2a5ac5eae21ea16a8f8d10db0689061a26db1a1aad2acab68ce96524a19d4945a8d13d43451f5a45cc8f8bd0b8b2a16e5a4d16356117b1a5332b58ccb2a0d5664b50bb97f29c6543f8caae25aaeaa486089b09b14961cd50db1873ac16c9b2dc0850ba93e4d85bd7529cb73ac71813e578b761cd52d41824d841c9f2ec47c36c9f09f20c5b5492dc10e6d96d11626c8f0248b290a5b84d982579a23365bc51c26d95336b6831a4f99b5b5710758e32957719f1995b5751a30d53364d84f8e31aa16d27cdb09b2bd991732f61aa678af69466d7509f5dd5908b09b6642bce319936c5bcbbad21621af27c5b9d636d755952555c2bc3f96713b19d654be8dd96b166b294e17729d8719b0eb1661c16346547058b3acb4afe2dec19730c1b2a1d6b997f4fc5fd57594b581c640aca2cc54aee2ca67cbbace1d60bd675692ee2eecf8ceace33268c4d97732a644b9aaeac8b98d4afe564b79672eebaa4a9c82ec23c8f9662ca1822b55927c304bb95e6898701a257ad215eab838c9f1e6355655dc5dc55caf19e15e15ebb9755fd594954b)
(br 165
(k 8 16 0x28a438478ac94f21cd117d2ca10e37eb49a261caf1574cc10e1fcd12cad38b2a821a238ca08b49a2b3868ade1a2bf97918d53ccb0cb2d4ff07195e1a226c344af2f261ca08594af53cdb60c0ac8aa688418fe26c2ce98a666d8b527c33a5796508fac651462d652ec58c9b1d628a17f5f56318353c2d2a79165e4294988eb2d4cb166978504db15e1672829899655c1aa5f58d53cac8564d129eb29e629e678798979960cea66504f31a25782ae798bb3444ccaf27c7f8798ff2d42d4cf5dc19e19ebaaee2f2a0833a7985799ebb9835a458ca797708f12636ccf59455c6786da9e5dc2bc678ceafe53cf356525)
(br 65
(br 185
(k 7 13 0x12626cb729c6593b5bc7f99f1366d8214a71967589789f22c6789788b0db196cf89b05b9aa3d45696a33d791494fcb30b724c4d87993e29c13ed796f27e6d8cb0cb166579a22ee4e430654c9cadec688daeaa08b39392ee1b6ab8ab89caee678ab87599e36d690598db1d6b2a7e9287f89f0ff2dd33)
(k 9 19 0x14f16f5946757916f5959916f5d45d46cd656c4a7aae19e3445dd2529eb1855d2523e9f89297512555d3906796a16d2d5791a22daa7a8a2ea514bd8a2a9e1a21d65aac60873cc53cdb14e27c16a8f94f2dc67aae14e9cafa19629ebe89f4cc344345450d10a727c67aae0d1514ab9161aa1571966aada1aaac832d575d427e6a92f594b096a0db47c5dd452c25d41aa5aac65bd790b714532c6d8cf53c2dc65a662b217733d571595d52569453c47c7f94f46c2d467ac65ec99a821d62de53cb712f2ec4fd651656742cc6d8bb99e7a8b292629e5bccb09f14e2ec678f313b2dc2de5dc8f32d5714f14e5045aa3eb48ab8408c22d43748b13f16516a7f92f23e598998b507a8af344b327c3fc8f892b3e55ca79b607f67c5a94e043a9e6d93616953c2bd1b1a22ee5a5250ff1573cc8b14f28a46cb532d9b0679e627c2ae539b60f35ecb396632c47c1ba7995e1421fe2d4a532c6d859d250a53444bcb52cc294326a3868ade59cb327c2843cd5714f3d455caf33c36ca718c21c5a8439e627c2d4a709d94e758979761422cccf0af25e21ccb2342944f8cf0214b327c528a13ac2e45984f9a26d8294b51fe6589797619e1e6a392f1fe27caf15447c758f308f94e6d855c8f9b64f87995e1fe659522c623e9d87a91f1967f8b193f29e9794707face5bc9f94f14f0d15bd5713f5ecf32dc3cc4ecb713f23e6d8a799e15e53d4726dc30eb11b2ae5bc4bd6332c5dcb199e2de58c28e3cd710feab83245b9aaa2b2a13e1262c6428f52dc3d4b308f2ec21ccb17709b2dc4389316227caf34455c7a87f8515a50d158cb716a658458458d12dc3e4cb3cc75862c3ad7755ccf17d1a209b5a56536d4f05c54f2cac688daea58d410ab9592d232c55cbb93e798ac9669984ec33614abba76abad22d2a08abae21570f55dd992f62eeb486daea26679ab20ad13f5a4db1821b65986d89f3ac0b75dd5733d65495af))
(br 185
(k 8 16 0x3051f15e1fe498928a9926678498ff08533c2d26893918d46ca29333745145b8af0ff16e5388da8222c4d849ad6282678b5a66729661ba03f9fe5dc1fc11a8f90ea29a24e4b306e95e4fc8b0688aca8a4e4b326c22ca089c88b494cf05ec41c5b5149f9a249447c8b2dcf305293e1827f8304ff060adea98a089fa4a799661e64d86083052526c4599e24a13e24a9f8bd26c4944d9ea2666e8428530c210a998839165c8c196f1fe5393b2dceb05699f41c654568ce13e2b51b10a3542144ed1f2dc64c9b3fc438a916610a244a711b24c29c4f93f1fc1a44f95e26cb19a20ff1d68d9692c6a082dad61412bc538579aa0aa1664287f27c5ba660b31fc9f85d4d28abb325a55927ca0860853a7e6a831a3ca7e2c6b48c6aceb2a4a6d824c7f0b516f14e22c5f21c28a5fc5f2dc05bad2dfb065ac9d8f30ab9e62dd770db2ae5bd472bc9783751b1453acbb9693fccb)
(k 9 16 0xb917c5688f0ee2ae2bc3185790e05f27c9319f1572bc7f0af266479b60635fc55d4f33e538ab92f09c91e354468ad2bc5dc7f38c4d8c685fcba97d2ee438439b624aa3aae1e6bd821c344a79e636d571571b653ad225e08f344f30d13fc6da8a08736c5dcff46ccb04bc6306a8c24386b38c3448d92616a1e6929332cc15e799361c62d29d94e24a1752d423eba8af34492aae5ec2d452a8a1fe8d9960a75fca78c9a7e31a8d8a7ad210e29e8da8a15e9986086aa664942bcd114e11e4daae6d88ecd82846ea9e4bca38468a53cce30a527caf0e328e27c9313926c4bc9d94e3ac23e10e47a7627c979760af29e17c870af1dc3f80aab495e18c8f0af24c1823f85787f4cc9293e10718c4f94e6d8bb8eb20e1b62f8204db1263cc4eceb23c2d4a708f1072bcbf9362d29796e2ee2ee538eb0a9a362d6a29660fe2cc4785bc8fb4e53826cd7853b3eab84da3e4f9b63063cc3cd570f515751cdb1262c255d492dc330b31260b495e438eb09323e10e579769d92f02045b10e718b31261664d9e616613b53c9b14e14f66c7f1452ae8f8998b19335046a95e6d87588f06893636caf0f35fc1e6ab8bb9ea1d69da9e4bcb711d87)))))
(br 103
(br 125
(k 7 10 0x58c6d826c41ac6739720609cea795e172214af4842d56912217239c39cb395e6082e4af4e5591754c4085176739822b426cd50428a15dd632d65fc9b1772d6579baa284a8979232a57327c4a88691e428e716f2ee08f5b4a91652725149521a509820c1284342469ce10ab98af2e42a42145ba4213e2ea58c9b12a6085484d98228e29e4a9222e5692f4eb)
(br 145
(k 7 10 0x468e518d3545642e4d51fe3acbd0f15b4ba942478f31ac2848b0284c13ac830e52cc3acbb2d42caac85989b3d56b055cd52bc2bd4b0635572bc8517d0bb5b41aa579e216d3c49116a7a8304b99361e25994b3fcd11892ca1aa788b50579aaac8488abab25d4b90f12d2b68ff04f8952d42bc234a116f594c11390b798b4e56508d5a4bd3ad25)
(br 165
(k 7 9 0x659a21a2564af0af0af32d4f5dc5dcb92ee344bf9361a25785057f24c32cb50b2a9e459fe0cb2958d2945c9395f45a45cacaa785f54f2fe182bb82bcad2fa5aab22ee4e42f5751775a4ac8db3d42a45a85a4a52b20da2557d3043045653912f5d4bd3ad25)
(k 9 19 0x2f65bc116a7aa60af1e25954f14f71c515675accb05a8d129eab96516715e1a2ab94f32cf305499626c53cb795e75824a14243aae2ee578bba8e318b39470abaae495630af46cbd8c6bb8e5846b662c63ac3adb323c3f88665817b5dcaf1fe11a759963d82c69ca822ca58ca90bba72a79361576cc8b07a975484a2ad618b51cb59261d653c908f10d129e2f6b5a8a1655ac55d4f4e4f36bc0630eb1eccb14126c0c668831a4a57aee24235ea293f1455dc515675acbb032d6f13653d7b1450c15bceb0db10ab1853d2116f5148b17b0cb58c53c8b3c41826d8eb64c2c692832ceb5dc4594f4e41421a27a8ef8ef9073d46314532d771654bcb797616a0608b523d253ac21cb189b3440c6bb9761d64584e4eb1e6a7aae1772b259545078aee3ac2e4f355c3d43d4bbaae2ae59cbba8a2ae176a295e3fc26c6585d95e3fc55cdb58cd1015e9caeeab860aca1d63cc65ade3c54f19d2caa085dd750b909135539065aee1d62e452aae60855cbe9ea78a4ad787f84856f17629e9c94a26c172428459962ec32c5d936ab8609570eb2d45d8f1284214758bb2723fd65054cb33c436c910cb3ac5d9ea2f658cb3890ade242798b7a8e17929e79aae57b864181e2c691a2f45bc729793261fe3aca91453c4b50bb93f0a9594b386dac67f8b49770af55d591ea2ee1e283a8a6887a8bb83c5771267fa36a089fad60ff2a455d6d2b21773acba95930417ad29932deb48bb85dceb2e43045eab21aa7aa722ae196b19e292ae60be9525c8af28a2ea1590d9996b1aea5c824ccb3d423ceb28a0852ccaf2d431a644d290a1e6578f153c2bc5ca820b297d5dc2fab3977565390bd2ce4fd750b50478af13e608b90852d4eb1260953d45c8af1265d85e8f126d57494e7))))
(br 109
(br 84
(k 8 15 0xbd064b2a14e5c89b1752facfaae28217a53aa624a6556508508555c48caf07f17326c5397a1575a5871ceb682bc4d9a25e461d6b1535a4b2975344265790bb5ad8b1571472aec58b2a7e928a48375895b49295367c21c67caf13e9985685293a10a4cc4c9baca9ea1575f47c89098d1f2b69652d62fa738af58c2f2ab860a0e98858cb791e0c95b5211212bc2f2b7853873b0e57826caf3442bd2555c8fa761415a42ce9c868ade4fd65167196b18e71411692c66893352cff)
(br 96
(k 8 16 0x29657886afa19652852d6526c66d6d0b694aa28b70eb27623e5bcb6a8a262275c11723957d0cb6741577049d2a6c682842ae7893636ada14a032936ac95e3ac7f97abc8a98c3ada296ac8b6a8a29664d650b29cabea9e13916c2bd7330e58d6b2644489b5a49e9672d60a56345f5692caa78a79720cda9eab93f5b4b18484b495e16e1aa594af5bd3b13d14a16b2bcdd15aa28c68aca960a51367896f14f2cea5ad22965a5651695d42966e96915a5bd453fcd115716d2aec38a79632da7384284fa72b98f113129ea5a660f921455c9b1590cf89b6fc73aae51caf16d1671692eaabab24f85ad634fc33e9c96916d4fcff0b39595f4b5866d7d2d6b49710f12d2b68a5acaa7a4a0b2a9e5b8ac89f9364f81a459cb28f6df8ac94527c53ce72bcfb)
(br 78
(k 9 16 0x1960a529c988bb3942ec21c9d8eb13653cb701eca732c1ed331f6264a284c96e5787f8bb2ccdd12128a5a4988494f5276262374af2ec1e4488514b4a76438a09ea5b864cb726cd504394e2d624628aa58f65784f8a994e3f81ba6a95e3fc1aa5790e1965289f154c90a716926cb330e4944fd6b14b5a4a09333d41fc2ecb7a760f516caf2444fd6304d8915a45f4f553c24a4d8b313329ceb0539255a49f8eb3fc2cc4fd331335ac6354f0cd8ce8b339d694945a47f8b09d653852d690d53c5715642cc658789390f1624a707f14ea98b193b5045d42da4a13b29e3fca7196308fb294bd1750aa2d22c2214b764c15427c53cb761c2665b95725539047ad25d8419692422c62d2a79574e419cbb18d2ae3ac5c52121430e2cd390a74fc5d8f95ac6318d0a52462cd391592c6155751d311f19d6913ea58488aba722962963ec8f1fe4e44945b9392bd690a71f69093618d2c29082dd691664fc5050724615e4ca721961669ca963f8758599074e4d28bb0853e43e54b514b9)
(k 9 19 0x2da4f45b49f96f0e753c27e55c39d4f2ca4d83f96e1724a8b34e4bd1920dd08f2f40da4ca421ba2b4853d4484a513f2425c85c92111e758c38ad0a529c2149e8ad2e4b584ec8510e68a8a5d82648f14211f2645390e23e528ad3c42947390a10a6e8b317f2765652306d294bd0bb2842646e9ea06d2f4ad0564bd48cd505e9d62ccb90598a595748cbd0abb1a4c53d3c4294568598b295948c5c82ca5c97a75a72ba86e90d0a715a15a688688d52622f4950d53241c4478ad294f104487ab0e5e8d51b5690ad08926610a538fb1a219f2d6429326e86885b49e8fb214c9176368599e2a2858cbd133354758688990854cd9b06ea721ba2d2a78f166c5b027668ad2c48a29aa2664f84f96613e75ae617a354214d11721662f49939c5fcca8b79a21a2ab85a53b1d6c383446d0d52f49948c4e427d6f3ed212bc21410aa2a7a4341363e4b92b423ca08a710d28a5b8b089b15e1c4ad056a8a434909726a82156d0b6a46578a51693c45b8a596616e5d82bc710af4845b95a2d22de83a8a6884d89f96f1762d857899133056ad2a785c93214f5049988f2dc5b4e40a52bc5b3c42de53cb714f26c5d9425e92210a0fe658b304d89905b294cb0912dcaf08f94a10d2945684c96e579762822642d2ab8cb1693542cc564eb2ea296b29322b2594b496e8685789989b2145d95a5c8224a70c226c7883ad591391e2528b92642c63f852a9e14a9d8ff04d93213629cb71667590a2ec132758b31ba1122e5690fb1654ed232bc23c912f4e5))))
(br 106
(k 9 17 0x12218212246972139172514588234b929c9109f09f15952c27c85244b538c4e4428b51e22749b0419f2304930c21829c824cc11e4b913a2d42e48b0989391454ecfb0ad17a4e426686a624ece324447c730569c61c65e89d3d44fc1a2608b5116ab86e88b514246ac94548428a3049f11653c9fa721234e41163193a394609451cc9b2dc16eb7849a5e25e5a48fa7627cc18d493b4bc9312f17723e39c47d3b306a296e2765dd591455ac23d2326c11a16e86b4a58c0b71268696ab49451492744fc5952f2762ae5b84f97f48c9b1571775d4a290e988ab82ba762764384ec934bc55c6f0932b225ebf9ce1f231a9da3e0e71922ce49a8a08939c60ab22da9193e5c8c38e70bb9ce4f81163792567c242bb93e91848c3b88767cb7a760ad4e43452113a5b8c388f9ce1a2bb88fa761771bc1bc8f16e918c189ca464f93602b91e11f26cbb8de9189318721d6b3d4bb0b51ca0f12d45d82d49b1ca448478459ea1ea4493a16a5cad210a4844853b28a7c81e49b13a6e82964bd752d42d5330b95a53132c1a2bb9470e725e1ce106d79874ec1bd6b2ec27c2349518d2765b50d3cc06096ed78de0c63444f9470bb4ec8333652c29ce71ec29eb695905d96f30422c855144e93905509ca9e177695591592d6b0b1a14f2d6b88b5ab2a2a426e85d5330c3aae52cb5133305310b792a27c7888b1592d661c9789f1265d81226897626c998979162d4b741c5a4b78634953d45fcc6ab217acf8728489952b213a22cf56341b56d1ba0b74ec2f25d8e3564bd55c2eace85fd755e4375950b72b29d8458cf96b132ba9ea90826cbc8d15dc988395792fe2fe92ab22d54b48caf)
(br 104
(br 162
(k 8 14 0x598a50e32bc3c49b0af16d2cd7d058ada5d82bcb30e32946091f2947189b09b39c578599967885b843996b78304cb12f2cd4b17656816d2cc9f90a41c394428bb1e24cb1a0b78e67989316d32c3c49b16d16e1ce7f9662ecc10c10cb5bc2dcb792252c2ce598e31967884d976568694a596f3fc4d8e507f96614a609e20e31065b87f9662b42dc9b0b329c9109b2ed9d2349e8b78b78484a52144c8a59362deb595e0732dc1325b9fe52c27c7fade608578b715a3040852dcaf25e27c9b2ecdd)
(k 9 15 0x15916e578f30af53c1e62b259a7e4ccb7865a967f8ab87fa96738bf8bb9ce09fab2868ad2e45489982ccb54fc2d4a53fc5647f82ccff3ccc10549667aaea17a2b2738b708d39cb90a5196718b312512f1fe48ce32bd4b0ff5bc2ccf50e72ca598f30af38c2cce71770b68fe8d9967f865a7618704696e658369666e9ea5480dd2bd3b2c6549760f30bd196b69fe4ec17652cdd5642a4a59721522442b4b915e7389d94a60ad20c12da73818273ada1ba2aeb685b9ce57a9e0cb5f4b498d1774bcc384daae15ebb95253d6d0e764c5a4b686596e1612da529e6b7832a578cab5e6e83745695e919769d855d891a52de2ec4f8e70549ba2ecb71532cd6d0b70b72cc2bccb19d2ed6906d17aba9ea09139c5a82ee27daf63464cb9ada674850e72bc10a5e857838caf214dd0b31822d416e4295e73b4a0c127c2dc7aaee54cbb565210b728e2fe738608ad0b72964c89194abb84fce715e15a5b8738bea5eb1855cb74f4b915718d32c31a5f4af39cb2a9e2ae64cb182bcb71af55cbb05b976b48169484a532c484bb5bd3b06e85953f2ea5a49b2dc718b99491731ce5243fa7e2d439d692665982654b16648caf3fce506595726c1232f4266acae639c235492cc27e599361662d25b4c132cff04d8a95a413f5b49909e8da4783fc9111e2d4bd0ac9322ce7391a2a63f96606f2649f88f2ecf50ac9531fe59859ada2964d94a27a27a7383fcb31821752456927a5e85994a14b2b426456afa2fabb8e727aac82952103da465e85eaae39d6d2bcf1))
(br 110
(k 9 17 0x3fc1331366956d1c4eb14a09f4ccf505b4852dc2da4296f29c3ec214b0959694af0f5163276b487d8a713614e5eceb5b4a9484594ad14a264ac95e28253ceb1262b24f89b09e965214b70af2cd390af18d139242be85b8b35a4a50b71322cd593941615bd210eb4fc2dc90aae61c61c276b096e2b56916f4e42b470cc396e4bc61c9f1cea28428b69632dc39c15ebf9772dd5909796e116578930b727c52a8a7d814a3789095e568b39ea162a2845a0eb584290716ea097615e2d62c2515a517328a29d6f045ad24cd4b2745944cc811663e4850b790a21a4e94f099a1a57a720a58c6a7216d6249cac6a0ad25ac5a5332a416e57899a620a56954f0548a72dc5e85794a7589b3941eab785294e17614a53853952ca842822ca508b2c56b2bc3d4aca662d62d69c99b08539ca2842ada16e514b6adea7a42658b688b1f61fe2bca70fb2c22b25693a0fb2a44fa9614e5acbb16516513e4296f2962ed451590cb142b682764294f5b43eca7ac209f695592bc29e4283eda52d62b4af176a28be8428cb5b422c59a8a2b4a5484c91310ab89dad253ada2da2ce53a8a27232c5d8b69592bc5bc5da8ab5816d434f32bc5dca38f31ce29ceb0631a52de10a9892a0eb136b697a5b826c538992f4cb53c1124f8a70499764d84289925e53c17aa7890a5e4d96e29e167484a7ab21594853b26224229ebd9631215bd6d07392a2ce4fa8a579f60a714f2dceb0b5ad24c4634b4ada0bd0f31664fa7252d5909f514af4ccc1)
(k 9 18 0x2d45d82bcf52a416a978ff152a58b48bb14b2a4bd05497205c9f25497a58ca796d1b35d4b91661527a8baaee296989452d414f13b1fe9297a1ea3d8b35a4bb93a11f29e5c85e9fe609ce08d08d2bc892622f416aa79770a93fc16a29e5ead24d93139cf117f0bf8ff2a5691690a5aea7aae24bca28272928b54f48685293a1ce0bb92f494a95a452cb528a29e4cd212344e451d21264b908b1451710bb5a5212964e48d0b5434b1037ade3fc2dc7385bd3925e379522742a42753336e1732756f1762de9cad21ce51c9782758d1590e75b48553cb9a422e24bcb50b1a5e3fd4b2f45bca585a8a717abc82bd571fe2fa2947fade4bca38e74941e657a6606f14b26cbd53cc13ac39c304bba7612639c5ba9e28a1822d25151f06f2d2b7a760debb8b494f29658c4f5454bc5dc5154f2762d25152f2dca50ba8ad27a7c8b306f14f25e49852a7616a4cca788139c1bc9997ab48738a55dc264b485693d3e4b72e42d499a620a50a28de5bade14e2d42a47f39c16e2656f51c2762dd8d2faa792f3ac2a45cceb26231a29ec499b28228a5b85baee5284846f5ac161295c32e652d2f17351caf394cb08b04f49948c9893b1332ea7f9524842ed451450cb2e49893b1231232d24f8b73d44ec296baa46514ff2d41662a4bd0bd12f2a654ada1526749d032d7d2749e82dc9d1965e82944a97a17ab693d2d5691691692ccc107f953215450a507dac2266ac97a0204b75f4fb17632c5f5332741762bc5b9f661d6d16d53d213acc9)))))))
(br 182
(br 91
(br 162
(k 9 16 0xbb868a7a428a50d52ee428d53243c8388652c455cce94a1412ae26c850c24c9ba0d54f4b512129209790ac5969344a795a2ea2b41844f90a3542e4db116344574b333417231cd519230413231c46d9d2fe4bc853740b9a0e6a916668508d51322e4568790d514a668c11ce6d856826cc11326e8cd2ccab0ab91b20e6e86e8ad2ea66883983354354e72ee6a9831e60bbaba6a9822e6668e71c62ba5ccc39331f6264dd27c2d42b4d510a3063242945089995a3c8429326e8374524ad1e45c99a33a60c23eaeae26098e192282162ae89937426c758e730461c57499ae66696630e19d61c58dc31ac684838cf5e460c41d8759c62d731872e6598469ce2ee7d9a2bd8668d50305a530e428b39572e65a44699a6885a86a8d13341a2ab90acc841d8116733461d575c4694c3abaa38214a499a38c678c10cd10713627c8d107524d524213f20e1364796962c2fc739662de1e6668e717633d670bb3ecd12441825a8b908d3440e62ae2bcbb234269aa1965286d8468791126a8ba9662ea798689826684c8cd374f9)
(br 144
(k 8 14 0x2142d442b266052f0c3a5e36cad063d2f374738db3046944298118f30e56afe1934bc718429ce264608db55c2f4ab8344db98161d2f0c11934bd69624214c0ac219e1fe3acc90b334433cb50b31ea33c8d0a797d2e661c142a7a5e7586da0e1f6679232f45dc758c3a3a091aae4bc8571453cad19529e1d6aeb120b321430eb7b3ab09baa483757715d4340dd3ad6f3ec8f88e97763c31eb49770dd2ee2f5a553c4758753d1d11d1ec474c1189234624b109b5dcdd10f2c6738a785c97e2d4e355c344ab815eabb2a6e8ab9820e597eabb0e16a0b12bcdd1952355d3cc1c6ab8ab855c9b344dd08b060da5374718eb2f464cd153d2f4ec38c2d42145a952264588b9192ca858432a4da761ba7ab3a0e73fc264b99574ed0d07fac2598abace6883446d8dd11d39d574cc264715a510d1ba2f5610c9aaec48c153d3f)
(br 102
(k 9 15 0xb99269f96904190e9d89fa920935ccce860a762f6a4aba17e5253310d31621ab088698231eb39790f927ebaaae386575933065cd3f27621e51c3e4b2aae4ec10a4f8b3aca9f9a213f5952515d15d584b49631472c616758d8f5d5411872d230eab82458343d4f058d755044fa666d8266a388da9253cad14f4bc27d5716f2b251cb483cc8d162ae81e4a707514a234d155c55ca495d4cc2154167457451cb488d3442d2a3a6623ea798213f63453d0d10d5a4524b3282112434588b35756137432c5749fb0617a53d33276266a48bb8f355c22cb32c62922c6ab8aba8e53c2feab96329253d33147276aeb0e27e4cca485c89f98b26c5f84993b29c6b08570424aab93b04d90e9f8aba66868999574c44fc4fd251694ccae966b98ab93b29214e58463c9b24c60d4f09b316b184953f2ba524b343c62c09b62d2516a17362ca718b23d3f2621b69d8ae8ce96129d4948ceb1771611616543d5254fc16a9fab20f91e44ec912c6a08aca6610d0cb3e4790db2666089153c55c6553f0bd4cc22549075085654c3933055a66a39222922ce7ca823057511b0a716a9f843d9317e32ab986db0e30e91aae58d9905e9334fca08244bd53c565990bd25eab8578bd196868a094f3e5690b920e16a2fcb99872245a45c8bf3042fc2f6a494e9184999e16922464cc197311661c22d231e42f4c10c758c9b574d5)
(br 96
(k 8 16 0x5e95d2ce58c079952344dd16f1a26a86a83ed6f584bd06aade6daba9d83166895d5dc574db0e71b6c78b1ace2ba79ad2b497a3ac73875a1a1a26e826cd136c5ec234739a2548918bf5753b0b48c39ba9d8e71d6978868a94c499aae17a0b09fe6e9571aa08517a4c84cac27584c9ce2d55d04d9aa5743acdd1ce5384284999e10d4ecd50d51b65e8b99ce59c574b34942149d95d15d2c22ca799fe688b48738ab57460cbb9635cd334fc4944ec5ed9d1ce1d63cd870f35a461c759a55855d05eaba15d3758146c0dd675812ba9984942e5330852fc5ab020db494c38d11251a25fb4a34a3165f98757436c8f55c4cc19e9293316f5e5571a215e474758e75757551c1336dd87055cbd374678e70e736d8101ccd50e7604bd0a118e6e8ab8584d53029fa1a24a3ecc09b6345a51a31e639cb199312560c64c7595761d5d0d50fb1aa39cbd0bd374374c70d53e42f428caf1f66885e8d51f639cdb5a54f)
(k 9 15 0x2f5a532a63c59d8910725e2348d82823ed9d46cbd15aa384ec5246754128e8d9ba07fa825dcdd21441c6249f88ea824edc915651cbd0851a51853ac1c53b15e21cdd0b110a648b93cc624bb855a7e4eca3a4aae8c185e8db1ceb18d115d18928239cbd4fc3441962fd4125e2e68e8659ce5e8f551c1d66247397a3d5495d417a18928e5e9d61233acdd574574574db192374a70ae9d6294578c917228e574bd4cc3127a8dca766885c8db16934436c6395d2f5250a397a17a738e307c9692f47a9960bf2f4cf11d32468aeaab9520d117a5e99e8e9311ea5496f55c0a3af23eceb2f54916f1a52dea3ab226235435455cbd2e639caca1a1aa8f8d14fc5e4989615044fc524998678c94fceb0b98b99962662e26797e38c5cc9198e75875992ab823ceb18532c26cf939d81065aae53c33cf914f2ea5e8a09aa316504d16344ec3fcc09570d12bc3453b1ea71899820ce355ccb19e0cf2f432cf51c61965f8c70ba91e649d605d55728e54996344e708e93118455c2f51d2ec30eaba766aad208939c27e798458d13546586a97a9d8718cb17a1966783889190a22422483a76688b49ce5785cc61d3b13b2aca39aa4383cc4ed23344658c90224e73445e92338c679fe0bf28e548505712842d2bc99622423cc90c961ceb574b5)))))
(br 63
(br 120
(k 9 18 0x2f455c5e95d13d5ac991752f4528528da4c95d0a994f29455cbd4cca1304538304a097a598c90a090a304cd04ccc12f44c86090a658528890578cd55ca784d850a9e5298214a54a4a27e336a39530b98bd57453c64d3b0a30c136cbbaae30ea38568cb3cc8f0a51eaa9b8216b27e5dd4906591a2f55d0bb866a1e59aa61b62144ec6694a23c5e88d55d9d0db10732c5786697e28255c55d4f0f31b69d94a1535dca3966bc86d9531960a536c46cb59fe54c4f966b39a21b60bf55d3b12548c33a5e45faaeb58ae94927654c4ed3f29e19aab9e60b336c5fa3611e19a5dc89262659c608d17a225572622b454cab8ab9b66084ed6927e13b55cc113359c2d460aba9285a84d95a18e6084d9a22bcf339c26c694a10bd1e62a65aca3a0e46c8b0a10f311b2cc21e598a132c710f32d6196ab91b214525891574c423c2855d2f24c4c12d459c59c59a1e54c294bf1ce19d2cd73344574878b9a36a08b98aea8e27e28c59d3d55d250bd0e2af2e196753ccf)
(br 115
(k 8 11 0x32c48858cb50b519627e569ea2f46eb0226617a928a71ba2ce68861cdd0c71f236d8113cc1157068b325157512216ac09e66db0e29c55d792663264cc9fa4a0d623cd13045dc9d9930c111f2d53f2669090a2a6578d118e30423cdb0b923a4cc5a4f532c32c1ea2e4cb6244c96aab89f832cb51a2ab864cb9a9254d210d13052f167292172a99411332cea3aea5486e851ca906e926589e62d22ae5497a1fe10a6896a19e4fd250ab9422ae478a39575e4b39611e62c28f854cd298751d753055d)
(br 110
(k 9 13 0x196588a114a142294588e208a5598e33c528529a225e3ccc9214324429a505dd1b1e642aba4c8324852b429c688eb29e14e344998cda9e638a487995351415ea294f5ac336a996b4cd810d12d6514a484288fa5ea796108514534499b3ad287594f0850b1674a99775155d4842ae4fd6b1a24cc30e2aeb4a1a15e8fa9e28a2ae4c8c992f1e625e1693cd574354f1125590a28a9e94e0ff4fca293233230ad61fe28e868b3345a518517a28e54c475574cc55ca994e042a664fd1d1995156b0ff23e1b686a9ec08a38ce8a39771e657a8a336a789196730e27eb99fe27e266598c3a1a28e509d6ae9822d64fc689330b323e67417ea9a6611d55d3f484344a98aba66b4869533187266c0a8e14914946c799fe1fe3cd3f2a633a3fcb3a8eae867436cb30b30cb5ccff57459d63504a9068a5e1965688f856941266344853cc47d071452ae21aa78598db2ce6888f93f29e51d5d05dd572a6868b34ccc1015e68a8eab8214a71a2a486d9490d141d3f16b15a28e55cc109f1e629255a0e99836c7c8b5a0e524a71a229299a8a2d25154109b19e30e66c125415ac10ab992333661cf30890c1235075759d13f0c113f2b46b12f16228e162a798232d0d584cd)
(br 117
(k 8 12 0xa084cd9d51c17aa3899aa65244ccc95d4a990736c6785e99632407346cbd1963254f097a9e584b948411a5c8a5192a28a99752c22cc2a51b24a51ca10a95e45997a196324b10bd0cb2a4b95740bf2154f2e629ebc8a9850a9e0b34fd251872e6999b614748c54d9b30e17733d735741333cca10992fcc912528e19b51d5d1534cc5e45ea9e659820a753c65899aea27e16232c59aba4cc5f9e60bd32d2f053af215329d5d02f4bf51d3341c24cb985eaba1232845997351c998aea7621a266508a553c33c5097913629563494cd)
(k 9 17 0x6388f2f232c21410abc94a244bf0b98cf1967f8574bf4ed0d0c394913f2d264c4fd5d5ccff2cc23c5cc4fa1a5e41965481774cd0d10aab94a5f8214aeae6524a29666686483246d2a4494688c912555c9f8e613b494612a607cb025c839936a78336a9942998419a53442e4a98d12a4c10b91922a62e45ccd115260a420f92643047cb02a294a12319e4fd2113f51449420cd12a419e659922c628a53c9f93316564ca9a1e11d326ab83459d4fc5ad1f5cc63c5cd4713234454caba6611d4cc798bcb2654d4f66c4f45c8aea769182ae9d93364ca7b0e6090a246294448c99232842ce48d7514709b575250a732426c51d0708932cab1232844c95212515632ca92144eca38a10f62764fd6509b16613351ca147416c68cb19932ac2844da1ea789d8cda9ea99821560e2304a1244bd0b49332e6ce866d571632d6688aba666084cccb157196689415d410d344c1166b08548a78c3aba308c3a66344919e613e2cc55c9d824643aaea98df9c34fca72c60892ea53aba838266ab841d475cc9f29e4ec2d299b360c69822a53f59470c8789f98f58d41494cd36c2a4524ab87ca420b3484850b529ec084853b177524a906890aa28648b3575870276b4b0e14abba4a09f61c55ca994a4c4599e60c95dc830c3a4a5599a042a36166ae96a12f1f2a78b0a769087c95d0d121545090a76548cd17f17e0a92f46691e0b53e4a12ceab93166c1525e8b485e84890a9f99a07fa7e669662e41726da363243446695a15e324548528d12d4344b917a0b629255d9313f262b199a9785697706d99a989968789287045759d08f4ed2533422c648648cd2d4f348ce3)))))
(br 84
(br 171
(br 96
(k 7 15 0x172ae8a702fceb33c23c7c9b692a7e0a11e219e75a4a2643756b0db57414ec39ce9e8648932d617a4d88709b574a718118134ac395d264dd19a1366d84d8cb17e3352515d1b673a7619a0bf3cc6d8e70db23d3b34433c24675a4a17a6d8658db2647389d8993745cc6d99a0bf334579a2a3837475863b36a987587999a0af334dd51c336479b60931745f54739d33)
(br 151
(k 7 11 0x2f4e30a74c4e7474a496a658b48528eb2d4c902e4e72d4cf05d085196909ba0cb1c62d2798e73329d9a214e10f29ce31e620c4599a1d639c528c70a133c2d2658cf2f45e4c90c39d6668719a2ba8d196319a2f4638668418d118e334c9b360eb335870bd19a879c633d25)
(br 184
(k 6 10 0xbd0cea7e33aa3aba3e58139216ade99913f635890eb0eb575250cea7e90836d252920db4954723a788a38cf1b619638c32c9310754c6789297336d9d19b3cccd)
(br 52
(k 7 14 0x7c99633a6d8674bd38c29c999ba31a1c95a4c68f5674d11231ba1967890a0d16449086eb4a4c86591d193276de89d9bf7244ed8d344999955a4375810e31b631a5a4d13c58902645d9ba32c5e84d9a29d8c4972ae8718f31331b66599a19a4fc51c9f92338c59c668a12623e4db0f939d7505282c99a2144d8cd90f2d24fc5797a6d89d8cd047b1e11e9dad22f2918bf38d25)
(k 9 15 0x6392338c798eb0215252f44eca71320da688f936c36c7599208f5d49299a1e62764c8998991c43cc853747383ac918931b6839750cd18e26c1ba3349b0d618cbf23e79828e5e9b62ee688a399a928659330eb093334579e61d6335490dd19a344a98dd1bc1d687926658dd2fc648cd0bf344f318717e494e34ec20c61c8f15e66c2d69fae61a24950f36c2ba3748b24a344cf04d9963242f4e30db3d46886888f1332fc45846977494cd07a9a215eae8cd1326ea8e1792ba4cc23cf532c4ecd139d9d0ce9d61ba4c4574eb0c7a7615d655532661a2334aea8ece9961471c617e99b3a8d84cc4595d374668d105289b2fc8f8af264f30cd19e15333ccb15338c19a7c82bc6599a5891d3cc1c64c4cb0cb3e4b39ceba89886586597a31ceb04994e264ae9ba09b0bd3ac7a99631c574dd39c1727385f9e668b1214a24c28e639c60934ec719963443ac9199e92b661e86383cc879733accb0b91922e65e90f36c21a41847a464c4e305c850aba494479d61d69899e1a210f32c32ccf2d4434bd39c5ac4ed8910a1d6ae8993742c45ac48d8f1235dd753342ba6e89d9a22a636c3ad475cc3cc54c9d9961ba4ecd10af1066db8619e19636d3b26287832d0f24a3ccb999a10f32c4ecd139d9d1c30935cc3e467a1e0eb1721d653a1e1d61a24d99e7383788710f24ca38cf2468382e6a499e51d1b07592333c668d11471234ece349412132c32d5d37433cb51723444c47599215e4fcc70bbaea669e6d985e8919a231c66836d230db4ec4eceb41c51d1b03ac873242eeba99a31cf361c53)))))
(br 169
(k 7 11 0x5749996315d266ba851d5d0aea3e5bc5fa762427584186f0669425f85f99639d333cc4991d2e64ec66aba58c29232cbf4cc4ec2f4eb43d0705f8999ea6e8b910f17e668cb10f3665dcb19a20fb474488a519a6786255d0cf19abc8b89660bf4ccc11730de31e5f90f6741723045f99e7d9d68d81f675ade21e5e5690718dd3269d8b49d6192c0a421c662468ac60fb3ac718e75d52f)
(k 9 16 0x46c83863dbd32c41d8d6245e425e678cb1a21a21565e9b6b498d49419e1566d97a1f2658b99a239d750db11e32c978bca36668302b59fe5dcc48eb1ce1ba36c2e62f4cf1a210a6da4a2e683865c3b91d10d1bf2cceb5cc8f9e61d673a7e08d8659e668864c8fa3616647cce9e66e9fe20e758739720cb20e6d8cf0b919eb597aa085c4b497a5cc838c12ee0b33cc8d8ce91f5d54108d8b597532d414cccd032da128230ec49ba38c43cdb0dd0dd71408d2fcdd0dd5a5891894fc7582bd210c928c758cd6742bca70772fcdd19a16f3accb0bf3446d8e7304f30579c62fc3accb1890875a4d118936d25021eb595e1564d9ba3343ccd1043a826da0e9daba0f12ea1b63fd1b58c3cc3ed732fa27ed28978f310758d874845bc9f836d1b20eb199a0ff3241fe799c934a689751961c62b4cd0d119678846c9f9332ccba890a0e334db0909a2334ba99e1a13126f4604850c0b12c38784c0b0ecea4218e43d9909790ad29bab58b997723a15e141714ff06e9fece91d1d67983ac919e6c485eaea1833ac43c2ccd13fd1b05798933a9d89d936475070918a0b3a2eac39773cc36d0717532ccd575490baace69441d810644deace788b38e75d4495814fc5047d839d9d0c14ccf31410ce9d6998674cd345071072661ce798d2996335755a459c59d8105f8e1b3631c55ace3ac67aea2f22665986e8cf22c32cb50f534461c599c6266b38758e33ed6946c392ba8c124a0a0a1aeb8d9b365a4cb0659a22366e866cc71a533699883ad261ccd17a0af20c26c678af2fc2fcbd1f661ceb6741ba30675b0e2d28e869dbf48c142214db1073342bc5888d97f31ceb0cd3759b604474758fb2462826688db0e19a41c504839d6cea922ee24ac387f9875ec49475b365a53b0eb1e6304e757547)))
(br 77
(br 120
(k 8 14 0xa51769d8a791b0c12cc575253fc4fc27e499662945248d3cc55c524ab9e64f8345251e67385dc8f2d21127393132c2f4bd27e458468bd504a78a7a4a29e5084590a2940b155d2516b5243cd5d11653ccd0aba4a6085d5490bd574b1848cf555c2354517953cd133c52430ea4848d1f4ec5ad771492c648d7f57433caea9e15d0bf4ed6913b30441d4913d33c31c9d85e95e33d2305dcc7a924ed8714919a538994c4a7aae15617e2ec63a3e2762ac6391e0d247c334cf07931d231414c53f0c7aae31cb588b1a2a29aa13f564ae89fa9e09198f64d3f1e6bf86aac60cd57443d4f4942f4638a513f43c5149f93d304574b310f33d6b0508c798f4ed252f2e095d2e213e688418cda1ea798214a5386886898213e6695e1aa27e4c84c8a788e60891099284bd55cdb)
(br 102
(k 9 15 0xb992627e514ab8a513f27c24c8d2fc55ccb169162145214574893041ac9890d2451f245452ea0f2ae8b9ad258ca3a8230e29cab9452ba5a54f0434b0b1a9f8a7ad227eb1848851d2327c4bcbd21aab8246ab97b18ea38b1a9e33a2f53f5752508307c93f18d6b11b51c112244f913e7989f9695640f2244f92d20912fd3f24c2849d831d4955c2ad4727e9196a27633ca3858858ad2244f30a4aae2aea398f08f4fd2322cd50b107911b224798d616660853a6229e4bc7986085f9e6ab8ab996868428cb15a21a3054f061504a137433ca2824d491e658d2f12f5042cc2c65cccf0bd08f2bacea4692907049923494c10b30b32fcf34fc13e598c708d93e2f4bf0c70bd2fc60cb98b99664fa4a24a1829199ea385f85f99e2f2a38bca5ea79d613e5146553f16330e66c87a9e13e3555d1750852ea79865ac227e6aa8215a3044189108515a879a218f17351d57075a8e61c8795757464cb1a9e2c6a081e48791e1266b45a4d562c574b49652cd3f494db)
(br 174
(k 8 15 0x8d2760853cd45059a362ec1452e66785598e8d9420790854846d9426583cc65885484d1085264dd10713b18353ccb2f419e248458dd1e48396935409f2147384fce7494d10d132c32ceb10d09d87969439cbb2e69f8b594741c142578b948c1125ead26a96a04f97e42851cbf2345acc38cdb3e5ea8e0bd58479a9e29eb18a284fa7eb9848cb995e2f466c9f55cdb1833262ae9196309f5ccc70b197336ccb06598351c9f94f3ac2fc6885f90a2f47d8aba461e655cb5879aeeb999e1322ae2fc2fd452763fc246c58b34fc6b19d079b0e9d85dd732769f82fd3b55d0d13b32655d4f13b0b153cfb1570db53c378ab93e509ba1632d6565731a547c35657a8e1e648c2fd3d1731729faae23e352ce88d942a2866c6daae47d4f0bb1770d151cb197e30e5e88f8af36d3b354c1)
(k 9 18 0x369aa6d8d51a262cbb868cc5b1a5dd6106d10d2643552513b1b648cbd13f3455715751c276b592525e27ebb8cdad2a78b494746c55c6d94f58c355750a78991d63688d0ff3441dcdd514c10cb07d94f304db1490f34fcd11570d118214ab0a7e514a48608a11f6a79ba90836d3b2b258ca786884c94f1a23ecdd1aa1f66d875a4a9f8344354bd4fc35433c6d982345572821a2a4aea0cf3045ac305710a1664a49ba21e304d11571a2374db06d1a91426e8db355450509ba29e978524dd55c2ae608a79d629e6e86eaeea285e8ba9610db28cd114f2d62ca799573053f0b29b63cc738cb4ed2121427616b1a248c7da7eac867ac60c643c5acbbae648c354688db66d570688bd276abad218e33c37439ad227e6da9e608505630d5182ac9495d43ec53c5e9b614633cdd04fcfb36c679821b641c7386ea5e14236c73aae1ea12f284dd524c702152f53c33c33cf318e15a2ca609b60b93cce74fca49a290b2629e2e46389d95728a53c5143cd5732c2ae9f8d3ac651ca794536cc10759961326d8b58fb29e6ea420bd36c910b90dd31c36c284639ba14229e6e99627e5142b54f2e5210bd21e5a8638a797a14716aab8a3a9e19e9f86ea8a7584fd4f14f58ca384c94f55c3e54536cc11840a11962b4dd12f27e172ab8992f521027cc709f33c4513f0eb55d0d0ab9d619ea3867a9e5e89e892a8e53c58c5ad5729e9f94536cc108693132cb5215810a09493542eab581aa3458d4fc3553b2eab086e8d158cc104bd3f35424a9f982b4831eb49aa3445acc109fa4a6785a4d54ec738276609493546ea46ab8304738dd1a29f96b13f5641a2a4aae12f5ac658869a29da42166386b5824cab9ba2766ab461875ad830d11a91f24ecd50d539d63514bb))))
(br 106
(k 8 13 0xb782e52569428cd11592ec133564b927e53c2fc4c8bd0bb14668a76c689d89885e8abade578316ab9225dad216318755d692e4b504ed0d304508d28868498ab2fc5a4ab9762bc4f98211627c578f25caba0b92d42ec7c922122304850f51761572ecb91b71765bcaf08db762d2ce8798d155da11bc55cbb0f25c83e4b91cc0d11cda51671f65d922116579262de1825bcaf0af2154717f0c115eab99d5742fc33cf50f90489f25d87d8c1344b91a50472ecaf0af5756b5142f42926791614e344910af5140af2eca719d32d3105ad3f29258c6955713b634a29761a22ce459967a9e20919c6558bb196156498a3855a822825d871aba156998bf27c664b48e30a993eac84f92627eb58a4a46538608b91232845395e1720bb27c558b223e4496a1222e42d4579961562fc5ca82126184b4855cbb2924894e7c85584185ca465d8af0cf15748ca10a3a464fc989c61425cccb169059244bf22ccd)
(br 110
(k 8 13 0x2920b3574cb1a21422ba678d117ece8509760c25687c8af073176588b5966292568518b333c7910d64d8155d330bf5ac60455a9e3ec5d85ad0d0a3a1a5acaf5743ac55847d4f32c5d865875b52ae97a3442ac7f8689e628e978578575473fca2ad65998216632c8d8c3a0e0d0a8a15eab916b582bc5f9162a632cb34cc3cd5d282057ad6599821822cc429a26685f8678bd2ba5182c4cb19e2f4af01cc85284ae8b12ec214d10a7ade146c08850fb2d65d87a9a215eaeb120658f2428d10af1845acbb2b413b3ec9995e15e2ad4f15d21c3eceb30521)
(k 9 16 0x16f18924a51d8118f514b50b521451d5d14529e908ab9530aeaaea387f8af11e5984ed2528e53c599f22a65749994729e5e98208b32c13e22d9d2fc1fe8d94e033242a36305b91e64bd9d2cc13f29c9f0bd94e5e85e9961422f24f97e28e59a4a6683c85d8c4aae494b510a2622ccf102854f4bc9992505ea4aae84c8bb0872f557304e70c1049a5e32cb514f0bb55d250b99573055d0c12ba7988688d9f62d227d3d27e51ca79825a8a7a420b99f63e4c151451c51cbd574674cd0bf16a2f4334b909f94755ca798210d3045e8cd5a433451cc1575253ac2ac6589288b17124a2acb528a5985a94a1e6494a102859d0a14948b0c4916494a2966588ae93f1735042d6598a1624bd08714227cc13c4cf11b11e13f28e59855ca393e13eae91e11e11e5897a9288d8459e613e1b4aea4a2465e8ae93f28a3cc5152f2cc8512113111e434b50eb574428b49313c4494cd32c10a514b509112514e22d9d334bf38c085514910933fc4845a84983996f55c28d3b3042d44ecb9574bf1451821cc2e55d121214cb09124a24c11cc108f32ccd15d13f28e7f949091182335452cc0ff484bb0b30aa2944ed691725a82948509fa765d9221662142d25384793e2cd25334e303d5210cb1666090a24a1967f85989297260aba0f32142144ecf31f6609227385189f1ce0aea4a7f97617128a5a99e0bb41cbd0a30b51462c8494b5146479961962ec5295a1460d65d88f14a608428c113f24c236a48a4a825644ccb4a8e7f8929225145284c8cf2d61328d9253d4b33c4d1)))))))
(br 189
(br 84
(br 171
(k 8 13 0x23a3ac316494eb52c52cf514b14b2f2798c133425e758cf17917639d6312f28c718b1a469b8ce8e30c09d61d6668579f248d7907995e16e71ace19a3758b4ec0c139d1d0c3b161252854b21a19e5dd9d0c0a96bc873a6e7581366e9930f35e43ccbca462ee48ce32bc2dc65a1e9daba0d164c37473a3a5cc1ba9d9461ba718789ea14e32a495811ca1729d94719e5cd8131618e33d770c59bacaaba7586092519e24ac096b2cab1a7a1ba334474918e31e6bb85a873867aee48c324f3574575790bd5d45742d453aea669d60bb99aba88eb2a4f5630eb3161ba5b9233d5491750e30cb3943cc7199a458658b7187374648e31e648ca70b28cd27a31e48c66b1a1ea28e86aea7586793d39432ce32d531)
(k 9 22 0x92b6225ebf96b12f167494bc99625e4958917946c495751230c0aee59473ac616332c2bc6bc499966e86594638c246689672e667460858992578bb936334dd0a7196759e619215e06f2bcf31563125b89b3746685c9a2838668d14953b0eb4749989d89d8ff2ea609074dc4ec758c2a3a33a172c29631d64751b0578b92cc7583ad95374f3079b3a2dc1775ad9d32cba99aa0aba1c62e697a7e0688cd2cd0f2ea32c1d6658d148433c9f8dd0d1334f316f46c5d43348d9fe1e6758648d10ca9ba344649e620ec08cd4ec46c658e71e68eaba0ae9ba3443629d9d68385183449b14632d8f0ff30e4983fccf2ac37463ccf23e5b88fb068dac60ad1961664ecf333432cbb9362ea1e638d3b12225e1e6bbb2a0ceaee624dd604af10708f9ba33ccb58c33c33c46ccd2cc3748799638c2cc6386699232a688cf3ccff0cb19a242598f34741566e9eab5a922820ce91d2eebe8c3872b3ac28fb5245257913f4f56b0a48f55ad750ff5c43ec799675bc39c5cc5e8e74bcb5868a0e0b35ac2b4475750eb33c60af232a688bc89d9a2cea423ec5dc32d6b0af3cc83a6623a32a1a27a9810dd2668eb3a1963fc192cd95e604b319b59c1261d68eb027da36b48a48c58c599a0e732c67827d49196648cd65427c739231f64dcbeb0275817a5789f19e758e72e41963cc6fd072bd3b0dd06095e2ac798b38cd9666588e1bc2cc46cdd61c305370b339cff0b318e33c3accb1ce8eabaa3826c678eb47459c4c5731c67f84cd675dc2ce3ad7702849f15e718c719e116659fe0bba66b494119e988638cf19a065a6622d693751d3cc024cb33acf33343cca3996345250f31ba24a758f50c29822d492a3a066a4a75875b1618530492a3a1ba504bca62b48b299716560c20cf314132d774bd4b))
(br 91
(br 102
(k 9 16 0x86906c78304529062357913f28a524b314f30e2d85144fb1626c524ff2761fe4ed3f5cc55c9fa4616934429d8151453d49157564345651592929990a2ce564b48a71331335248b0812e25254f163081594665492b21652043aad26895a10a11ab2a8211ace8ab11b6bcc38a4a465cca08408c91a279891afe42aba0a727c2ba4696908d594d130453c6889fa825a41ec4ecb113e2ee4ed4129eaeac26e8282b988b2e4658b184989f9e6b99362e65381614fc790a622d7314e59855c9b13f494574b9092a7e53a4612613158c5a8a0a4a53c9b0279262f4a71412b2574a4966879d61962ea22cab845aba2ae4bd4f20c2764294f30626c4ed7329c1964598705b0855e4a708d0a72c55d11b05521a21ad2ac23754124c2825746158c2ce4bca3916141584ae95928a4fca72cc17632c831af106498498cb2d24fd730428ea23448897906599a229e2ea659732fe9984d88b48ce506b15a2ec25e4994e22c2244684f8a724c2bc8b20c22c1266094e1064347a9220832441ac418790ea4987c91a20e2bc20ccf22cb92ac2ac1341e4ad21a5a8a70a75cc4fcaea4617a4341649f49448c20d0729e4593614f22c09b20c7510a5888390d11629e514f91e420c8932cd5)
(br 174
(k 9 17 0xbd1ca15720e879ba1e647cc111f35455ca78ab99e166374f30cf41c41d7f51438c798799ce1ce64d473062eeb098937437422cf365432455cdd0a332a68a4612a196728bd192c086a8d141c2846bcb98e760428cd13053b0e71670d541c9288fb129dac60d113a26c4f44288d304434609426a86a88938c344449ce1a232ce517f12109f275571aa20e694ab9826eab209b09b55cdd17333c34a6a46bcd52e68d9821ba798a3afe2e63cd07514af0c11c61ce19647cab8c39af5257711f16920e57a766aa3a16627a4844cc53c630a31f64348f92a609aa32439ccb03a8869aa1364cc8d304308578c1484d10b324671853cc11452cce50a28919826a99e5c873819e374b13946487297a1ce4ea921ba35e61c2e668b3a8d86eafea283cc9d1a22d4154a28b9395410d11e61e66e826cdd1a260871a4a9d9fe14729e3fcb505096a6788e87d85e9429082151d1852e451cfb274474474852cc09561c7d9c65a9921471929082c6319ce14232459a1e4e81c4bd1425a9960af4ec584c4a921950a1604490e22649d0ca9770f3166739892822a9812141812649d5642bc3cd9d2ae5fc2149920ea29ba2ae19e5dd3d0ff4ec2aea286ea76b78ab93b53c136919871f6a38b79666081626789908d3049b12338c43c608b11572c24a8a29326e8ab9721ba538d78e710f1c68697332c5bcb3394eb)
(br 66
(k 9 14 0x11a3d4196ba97a7584fcc738c1572ea2251d3acc90a133c51c7f8f534427e869aa3024943546ea764fc4f5470b087d9aa0fb584dd1e6c6a9e27a19e2666ab1a2666eab228e266acaea1635845849e93b564ba879a9e689821492c258c86aea17721abaab20d098353c63c6958918917268a7eb083fcdd29e9f86ea76b09632eaa084689f9ce35499ab2c68b7963075a928d8deab24ec29c2e45d4ff3444ca7e1791a2868bd13b15e6eaaeb28ab887a761652e563262604122166609a268d594f4e513b23a06ab1a2b4868579ba9d8a78992ea9f89da3ab09470dd1611a54ed8d13b59431a6ab2a27ebaab215915765455d9d474475655252107395a0344dd39ca3afe16a9e8b2b3a6a82d47d9d614e6e8b19aa0dd594d111d04988eac6d28a35c54f4bc1af5dc6bd2f0dd47d63177564c0835471ae23026ea9e30635ec08d7aee3fd6746c304648b29872826e85dcd28dd59439d5919d5bcd11672fea79e635e0d51ba1ba68b4ab18234d10a7b5e6e9e61461a253cb19ba0dd344f370c23411a41bae35e6e9c61c65e43cd4f39c126a38e71793546749e9a2171344dd5cc18c758bb11d1313546e946136798d28dd38d8755d45)
(k 9 15 0x28e2664fd5902b4b08c15f44cd1d53c3d473a8eb48584ac94f43c292a795946c998758a496548d573944742e44fd1d1234ecd517929e3eccf16533a17abe9a2292584dd4842d4758264468a53e4cb06593a14a3d9421c46496a5e85c94507d9c63244fce72d4c714f28a11a32cb533c0b1a3a3cc9513a2f4c70fb17a53ccf30428a7d93314553c29e4ccc727428a2f54f304dd1672b227eb285e8dd55c59453c2b5495f46eac22469e9ca14228e7d84599615a274304c70c12cce70c738c48c2d42d53d3acc9099a8a3ec1964ea9e15e53c2bc9d4841e463932304dd13d810a50a53042ce2d92213b2442422e6a295e418508538a11f6489462d2584ac89095e91828c9d09d514106519227a9aa0c20d13d54518e0a729e7a93a1452c2908a793a31ca50a294f484514fb145274af0a29f60f31f628ca295ea79826e859853d213745a9450a1051a9e6e8b330448cc712305e9461ac3d94267879945166659d60831f6518eb1832bc53ccb0519fe1963ec5595e3ad731662ae919cab783555724a0c12423945bd6755d650e72ca1ba4bc394af0dd43d57584b480932d5af30e24a60aae1cab19694f432455c2449515a2ae4d96a1594ec7a9a22760ff2768696ab08688c14953f0e32ea27e1225d5573ac55ce506aa3a3741f6ac91d2bc33cff1791f6758f50d1245215240a5394b4ac258d410ab93b68c1aa5d45696a15e23e4d89134441d872821367dac625e3ed8311d2ae5fce3514bb))))
(br 70
(br 103
(k 9 18 0x28e0a54bca3a6e1363d47fad62ac28e6a8c115729e658694a5a9e5952f14f21eb592625e7d87597714b2ae5952f20e41b4605c96a344c113d093594b486056953c4dc49ad6978a494f0f556420cb919a6a8a7a3613615651a0e2421266095d2d67db26262196ab9591694341722f841cb53d46695932ca38a294b2ac46c932bd791453445141a2978729451a2abaf24d88da8228a46cfb0b5236758ababa2927fae614518f6042f432caf18f28c559e2334aea9e14a0f1294930f12f24349b0a3574d10ab14629e988bb0a28a54bd790ff57432c97a1a1aa6696a10f2366a832cb9b4297a820c62ac1368d9aa7d8d786092619a6357918d0af284cb1792ec3c46058d0cd1e2509561375e4a30b943428a6a9f6b5ac60d11455946696b4bc5042ad470b59fea487d9735143c55946c2942d4b595e26d072cc524ac8b1aba2b25756b0aea0e518b2875abaab8ad0ac95e29627a52cababa5c85256b0bb344f50b5334d548c10d2bcc10eb28459cb904d850aba6089119a28a5744c46f06f2848695e1c31bca353c29e37ad60d50d5284af0d50852cccd0a7aba514669620d5334b922c334ae8598b13c5410b38609fe1824da8a2e41fe26d45244a79a215e15a598658b33fc5c8868b34742ae5750d3ac6685685915d4354f2d4f3)
(br 106
(k 8 13 0xae9723353b0c153c3744a849a3ea28b495d43451466a6213a29c5183c45f0f147c9b0989162d46f1312ba52cb907712614e4599a1471ec1cab583ba8e558978630a2a62c1828563266b58de0de1dc8688691608b51d313ccaf32c43cf519a3cc918428cd4eca719628c14b3e4f30f924c335232625785c87996b2bc48d5d1bc3347a8af27ce305aa8a1567a8449722bc1e6579827385381bc73ac65ac918b19235dcb903bac67a89196333407748c37a3e2d62625146f14526249a5e28a2969187a93128aab95d2b24f9360bb892ab2238a5a62918931ce2c69789191f5acaf13f21e1632b255b1e1564bc8f90f5ac64c47d6b2bc23e2ba2393222c22cab96b24a3b89095d2b2524a748c2bc5ad8f16b4bc934ecbb)
(br 104
(k 8 12 0x8b07f9e6294b50ff1fc14a1fcc1172608a51f25a8cd24c13ea49591471fd5d0852447f524ff0839253c4f504d8b99fe7982447890a13e3ccc11fd452cc26c528f528c2443fcf11ca10a3fc2147f9961e632cf151408b2cc5a9feae8b98b58a4a3641cb324a6694e04294e5c89d94a14e2ba929fe2763fccb0594b3494798b39966682953b28c52446d5928a2ca524ff27ce30ff0aca4a41c9f1454bc3fc97a7624a4bc494659590f11fe609361fea28ab9222e46f2ec574564ae96a2b429d2f0b33cc2d2928f30f33c49b0e516905f2cc7c96a6582f82ba565253fcb3304e7)
(k 9 16 0x538ab0b30b31d6978e321457429253cab06533a578a285f1491fc214af2ba599c6798cea0e03d97a538a38ff2cc52cac8a3aba4f8214b31620ee5283d8ae9665585e93b1592cca70b32bc2cc51d5927ce30bc9c62d2574a396679a4a09f20e46c978f32d659982668176909721313e452857a1a5a84c4af3c421a2b43e4b126c7a8b314513a14b28a7c96a5c9ce1255a43fc429664cc718839e25e824c5f0de1dc494ff3043e41724c99d5142c5690429729095d12112552c428378599ce3fca3aba21a24aae8b32d4bd0284ae8de1fcbd15d0af55d0d0af0aea8e3f96653cc13ac28498824c5083cd252cc538fe758c13340f94ec514a52eeab8759ce2ac2bc53c2b5452942ccce99a9783047c8ac94129426cab4eca2828d1f1662acaf0931662accd5ace532c5a4ac95d11b0af4bce50518af1feae82aca308b3943942d6458e5514ae8458e5264af1841321667faba0e52bc612742bc3ac7f96608b08b284af0992d65983fcb357456a8a15e294e514f2921d6ae8aeab29090a6585943cc379e65089da3e1e686aba2ae4bc434a38a29811bcf32b2a78509675ac2b2c987990d574a5a661654bcb59f65782f49906f3523cc4ec7fa1aae879a66658a393d2ca46c236aea8a5644bcfb07f9455756b16b4ccb330421e55d3b15e15e514ab96514b5a4b1a5e28a2925156b2b44ec4849194e5150716b057aba55c6f304bb0309e615e8d8a4857a8a28a107515650e324627d572d25386b4cd91b14e428cb20eae83fc79aba20eb4a662ca5742e665ad2a0b3a2ce3cc3cd5d18d2ca98846d5d15d3cc3cd4b2cdb10b30f327cc1334dd))))
(br 102
(k 8 14 0x29c9314a2fe558b1aee65849a8e48c2c45e92314a688ab93e0cb18e5283452f126588308c106594f184a12ac2ad2310727c3044bd1b2ccdd01423f92629459a5e25e25e31c931ec5fc14249a5e20e5993e0a71ec494c148ceb12f23614243459855850ac65cc59a36a082c642a82ae8429166785d8c7156098a5e4981dc792acaf0c751c2bc8fa461761315fcb4a464f8498a0ae648ccf354344574689621823b8b48772cc1842ba3a9690f2304509aa0d524645962204af1450b54fcae95727c0a3aba10abc916504831792ae575732466782ba369452bc3f89f2acf3)
(br 120
(k 8 11 0xaea4a23e729070e555c5a8ad17ab4907142304989960c12f4224e713e3cc304928f348c28ca50ff11b5643cd452ccd111b1e6051a9e5e8c21463943fc8e94f2f4304a51423785882cd6b2b2574a797a4584a8af1ea15e428a50f52b253cbd1666899e0f355cb188f8a11832f54f26214f1693cc6f28451931326ab839c284cf0cf2ac6f58d8f11f1822ae9884bd4b5a467867aba49897897af247c1bcab1792ba678f30bd0cf31ca15ac23e9f879a6208b3cd0713b1e6608458d133d5914b13d564ab82853d2aeae8574af4ec55d3148cd5)
(br 165
(k 7 19 0xa3996196978689fe1ce3fc15e3045a99631d2f6cc5fc928608b54bcab0d50ab13e51c67906c986e8379aa25e55897a8e1d64fb061ca19308939cbb1312bc1829798e6a8608bb14f55c514d53746880c2379d66a8b111223aa09251a253d690b51fc3543549d1e42746a8dd5745748511f5143742f46f0ee53c6898221a51c8f9ca658a78e5182182ae8d11453eccf24c28a688dd068a5e608cf0d1494b306886eac260855cbf8cf564d50c749523)
(br 174
(k 8 15 0x12617a0798a397a2846f11b3eceb304cf0a39d633ccb0799a217a659ce1d611f3056b0cb0cb2e5610b999648d570cb0b32ad1b0e71626885945898228c658408891825e99e728678af33c589422f427c5e8a299e838990678b1284a31e629e2c42ec8115631c5e89932c27651caf1560f327ca11fe53cc10ab0cf0af32c5196213b2c45587fa8e1e6a79821824ca1a2365fca79f616b564a28bf8cf1fe19e3fd4746cb33741829e833d3d0651ba2841e53d19b51cb484f4a1304af5641e6bf8d0827ca14f414624ca1375570a15ac60c79867ad6cea8a13733c79977079a92b58498a351d1d0284a390d23e798254f35dcaf11f2ac06348caf2ec73a760cb4ec5fd470c7374608434af2d2798798a31ca304cf53cd5)
(k 9 15 0x37467828cbd15a37433cd1484374c10a3a3615a678b594f13f584ab8cf304e502ac41982728474f91ca126608a517a18217a514b505ea925149913d2942925ea9e759960fb1825e8a515a16b2b4e533c33c4c8b59961e632d4f17a10d53cc111b19e7d9bac08264294cf1e66e86e9a20dd2bc639aa145344514d52d4274434b517a29e6e9960f328a65a8a5aca78b5ae25845ac7dab26e8a2aca5acb19612b253caf3545cc918d51e627a6899e608758d508b1f6678ce9a22ca53d0d0a7ac25142b2508bd524dd484276ab8b095927ab58abaea1ce2ae1727392651c2f4cf1312425599621a19eab8bd354524a793d28e8d9ca14728a1f23045e9d66588688b0c12f44354f33c53c53ccb14746c39d5719e7289085accb5145986591b145264c717a0b32644f8a794e15627cfb304dd60431c6a833d612b2608738dd43c46c4fc8d94f31c46ca799e19e6a9ca06794f1a2798eb304304e555c19e5c8569ca19e5e8524cf3743443eccf304374344cf3552164c8516906786a9ba1a216235467ad6978b1996a4a4206aa5e5ac83a921aa374294e513b6047f867897923374eb5845ac9d8c10d50d55ad612fe41d594fc1a21aa3953b24c3942626a8dd4bc6f05e9aa1592626a9ca0de6ea461aa32ce70c12460dd48cd527c48c3d4d133d57097b0630e3ed6b1a355c5acb306a8d14bc3447d99e18b4bcbf95739d63514bb))))))))
(br 196
(br 91
(br 167
(k 9 17 0x5793b0474d564cc09ce3ac3544ccbd36c3545e99608691239879ade604589ba21a1632146d8e6b02326604b193f584b7b1a21a30264d3f1575bc87b5ec686d98d61c2f46eafa1ba0992150d12a3445c460d0d605a559436c689630be873a3a2f4610bd374868d164c5f4c690d60462c345935bd693042625bd710fb23ab088e96f5a417a32c609ce17e678e3604b516306aadec282ae3559564cc096f5a421a21a6eb2a1a5214b78c79b364c1325eb02c684286eb268eac20910db3453f09131a434eb07d9af63ccf1f217a47486982b2a4234a34a09109d2e5a5585850388588bd2144c864cc3a42304a51720fb2ce5e8ad245616341b3634695851cc31a39873b0ac9ad22c212f31e60c126d18429c664daf5858d60458464c1d56960455d492debe8e68988ab972182c0a1a18b2ce488991725e848afa19e35e9f9692b463c182ab9a54c4dd594e5044921374354b11a22ee27e2c26ea7605aa1a689690cf394224d78b10af284b49ba050a926eb0eca89d9821ba276608bd3ac550a10a11871622649d37433c8d957132728b097d1833261ce79b5e60b0208d1ce6083046593a21a429d633c30a4353f394b90e31b60b08f34ec999b66085a4e71826bc156c98a34ec4ed873551d57418f5f5670891621b6394b906130a608614d50c292562c64c6dace5e8fb24435472b2ab48c28f3306b7875d8b18559c738fb58c35ec6835eabb1a5c86097d294326b7873ac6c2872b2abc8d78b90891726a84c8869727282acd78bd1ced4982172caaba0d684e95ab4b0a2cec68dd3d539)
(k 9 18 0x2d239a1ea4e85e96a16a8e8b3952345751312f2c681725eaea728dd07f93b394b187292107fad24859516f1693fd8b0eb2425a5770eb58c634488689820d55bcb38d1484274344910db1a252ad29d8309691825c8678929b6375814fd61015e9eb2ab7861d932824e5671831673fc39c39cff62c3047f873972bb8b48c1839d6962ceb1930db2467585a89b60daf6053f0609ce5042ee9f9aa8e8d28b3a82b185a8a91ca1463acc10b12d24e84ea1e484dd08795e2f4a91a22426a8b49822ee758822ee47c1ca8fac643cc385dc36d6f48c739c659cc58d5b0664c48d6f6bc2d58719730e8795e1a2374ff0dd18530443ccb0cb2d4eb1543541466d8d513a9f90f11241c354519822ee2f2b19d65c8b196f0893542a4b916314636cc14753b57462c2d59518b0919cacaaba0d52d43555d47443436d1d2e43456306a93638c36c6e94e9885386a96a1e61ca304a715d22c2ba6096a758b48e50e52d5310b51a27aa7a2620e736d1d4cc5e4b28beaee12aae9810469caca82a5953d4b1a721aa1ba5e432ce508eb0e6093206d89126c4bd1d61c635611211962de6a86a9b6ca94e30e5a46089896932cb50e52d26345a53d2fa5e421acaac2688799932460b5604eb0b0ad21bac08c126c4fc355231825c8518cb1ce36d1d5753b55c3025e8f50f503e51d60448cf555cb08568ba8f52f48eac65a87a87a95a0a13551d1a20fb58c1f6b193b594ab97a2c22de58cc09f66ea422c22420d13fc9daca48848ac62fa58d810ba963595311812622624896355ce5090ac21774ecb185dd3b61d950ca89094230a549ba2d44ecbd3ac27e4edaf2fa2fe55cbd0eb1b6c388793f2ae61cb19bac08224bd06a93a508a90952d51d57549))
(br 77
(br 167
(k 9 16 0xe552c92a96b489f9696042855d15d3ac284b595774c15725e47b0e63cb5b5e1b655c5747299e19e75b1627e1d6ab8b49574e473d5d43433c6d8c0878ad22d29c867abae085f8d51ba3ac23c679b6c585e8ab8b4a726d8b09652ba9d92f1812ba67a1a51834a8e828d6963431ec0acaaba62d1857539302276182aeaf22f2575571823fcc79b62ba7384899e2965748d95739439c7f8c7ad690ac212131c6786798f302484c114b2ae46ce507f8e76cd5d59431c694db0db3fc6946a9ce35e39c7d99e23619e36d4b272c786d8c719e39d215a40e52ac4bce731c31cc11aa24a0b915a73a722d29795733c24a354c706aaae5c8679822d24e4abb1e6d90615d3c433ceb182394688d50ff16b33cc71572725742845796513155d9b1393ec3c46e8b90b926468a1e6d946c980fb5858d304146608eb1ba35436d2557432ca59ca125574f10c0aca196aea421aa1b6b5a7e0cb2fe36d5d05cababca72c1833c3ec9c9ba19e1567893935433ce517919e65ad61aa1ca30a9c8f10e575c46c72a96678cb63c0f162d3714260421cab1853ec3c4c38fb07dafa6153908f52d8f16b0ae6058314b262659b6063a1a1d6478cb4e44847895d2726a84e58f196ab9ce0a53c42bc5e9ba1566086e98e1693c4d1078afa738a58e70c74c4cb4bd630d1064d653043058116a1b633cf14fc4345f4771aa1ba4a8cb3023446d8e62ca428704cd8d120cc393764cc116a23a634f155c11a3545798239c6589f9b63ac142608508952e45899e0c0982869baae8b495d05a4bf3746a818569157574c1434182ab830557575794e4f3)
(br 171
(k 8 16 0x738db1ca06f304dd2bc5a8b90a52fc978499631ba3cc639ce17e302608c748c394182c08bd0c12e55d33c27c1425e8ae98217a574b9264db3ac12648d5d052996728578ae95e918bc9692fc9f8ae21cbb8b4b1e6a85f8689aa3045e8bb05ad8b604b08a515d6550d06595e1165d9426e85f4cb17d3cce709e94a3946e8d51632f45743050d2e410eb495d1232bcbc88f34431e578e729cdb4ec31a4ec6e89f2ec638e70b911f2f4db0db11e6587897517d5a49e9a22721763c4d11392843457933c2f26596a7a83cd6b0609e6126678799ce36d5d06083ccc15745e4f13545acb09ba4c820e5a4f32ee6a85a49f9aa738548869826e8b99b6165434574d51ce36d3b29c1425e48699613f176869aa5aa3a0c12642466a8658a3394354f113b304bc94e06392673821a9d9266a9232d531)
(k 9 15 0x262b490d272394262474f11ad4e5790e997a17abc8bca3a1427a9315d4236728b48394d52fc60b4a1692e4694c136d3b0c686ead234473a76394bb0dd18258d810909ba3047286099e0bd604428c136ceb0e518136c4343946a4c1694434d7b02b9842aee182c59fe9fac22820cb63c6d898b4e5dd7512530a9c84e4db5f45fd231970979d61828fac621e47c3ad2f62c246ba897a727a85a8659a27f819e7d8db30431cb5475650eb1fe1733fcc3823c8f9793fc7d8eb6346348fac6608304fb24a1965ab02b0830467a5e36c39d770b1afe65da30fb11b25ec58ff065b7ebb9a22621665cd77097a62b1a8216a32c65c246bbafe11e5dc5fccf62cf506d8cf62d630d519633c1f63c57f36d1d4956952c32c58c6a85ad8146ce518713b5941bad28375a561cc9861c2ecd56944fd931b68ead60dd5ac3946e9872eebeb0211d76cc099358d2113f0f50f527e43cad5aca586a8bd15ab1aea19e1cac391b27e58c2f4b197d0e519e7f9315d4f152436c9f86d8e548c4e4e70a918267839c79a7e27e52523091a7e36d8313f5dc24c928db182a59d616117730e8da9611b52d7f06e93d6a43cd491934dc21ea4b2a2ca36cb913d30e4dd815ac2e45e8679e617a518c1a4a17a60a7e7f86a8db05f8d51ca918609251e6688519930dd3cd7d196bb86085f8609466e8c599733ebb9876a448c48cbf654304b935430435ecf8a4b0e5f8c39a279860848d77354e50c097a2e47988793728cdb196b5841cdd09bad661c33e5fa466a8cb17d39c43c9f9b6b1a760a593f36c6782acdb41c6145a51f32cbd0eb1b66089f8b51853c46792108689d4fc5fd4b5a410e9d87daee52c28d1f304d54755d)))
(br 165
(k 8 14 0xa136ccb0659b6558c71a215a32ce31ce33c344b39635fcc7ad2929331a26d8b4996374f50c71961ea33cb92461ea374a55dc36c6e8b199e0cf2943796332c7a8798c117a0b9494ae9b63758b05e85e99e928c715d3046e892996c09d611e1a233cad1323042bab197732c36c36c4998e1ba6585fc9333c394b546c574bb86eb0232cf33fc3046e9570bc9416349e9852ea658f34c44bc5a45c8f91d62ee99925282574cb12f15a1e624c5c8cb57432c78a4a504182759f618b3c4b333c5c40ab5a5252e41569297a2ce5a4c10c161c4955d0b95047d9b61e625e7d8c114122c594993751d)
(br 169
(k 7 12 0xab8dd32c5a4d11c6528608cb36c2ba688ab99636c838a532c5e8e71c60a11fcdb0db33d630e327633c9eaee5c86885acbb1a231c659693742b46e8cb38c29c29c29cdd654bc88fad64cc689b67a84bc879ba15739cb9996bc97328243c23d371f6678478c717e38c3ec4599e1f66e94a0b4a66504cb08d9f65e4a099e185504dd63c09f285870a71bab993721e39cdb0ae93d1ba9ca467581eab48dd1796748693d55d31)
(k 9 17 0xca8294cb25e7284bc92a1a21abcb1a1ca39c6d93a1795d45d4b91bd494bd1750cb3c51d0c6ad26e8bb85e87992639ccaa7e13d3444dcdd0e71961963453d654654b2a7e1e64f430537604ff02cc6056b4f49b9fe0e73fc3fd3d5dc594c091f1252f53f2e417a594738ff1256053f58c2f4738cb14133d1d0b79d616f32cf30cb3943cce70af17271875859cf30f333a9c95e04c97e79b023022bccb0bd0af6045a4ab41c5ac838cb0659e67fb2a6e86091d1392e40d29c8b928c5accb085494375070b9196799b69daba17a4349c85a860a6e4cc1ce48c374db4dc375955745f436d5d2c60db395950db4cd393ac2f24cc5f45e523574eb5dc33c5acdd0f31ce33c39d5d4dc6589b9b68e86d8b54c41ba9c9ea19e36c5a8608b54c44c4911312944c4af0eb1ce1d66d9721d639d770a70e71b6608b54742d66d8e70e72d4f54f414a5f8af0b51a2272bc875aba3c4cb0d10cb5f4e704346f12658ccb394099294738af32ce301825794e1325f8bb61c15e59ccb0a72ec2bcbf5ac15e529653440bf3ccaf1962f55d37461c3053d0e71ba1a241ad21a22f44c8539bab284e8bd23abc8578cb1e64745caba6da76ab8ab87597a1ba3ecbd1962ac3ecdb4747f86793f59432a6eaae23ab186f53b0ff5f4d10bd1a22d6344dd3d5210604ff5f4ca85e9ea55cb19e20c393f5ac46d6f3fcb18af11b0dd55ceb1654c4e51630b198b3027597a2ee3ad7d2622fa1d65e9eaba8658c09e62f441c758659e69d8b582fc6591a1463acdd3cc3743758116b6551b3fc3ad1d57549)))))
(br 203
(br 91
(br 156
(k 8 15 0x39c2e4eb0a90b1899ab24294f099aae549d62ae4ec759c65e85cceb0b3514b195908f53ce532c0a13043acbd1667385e95727e53ce30b99571572bcb10bd594a08599ce2ae919ca638418a31162eeae9410f3091aae4585e95d2ae9294f14f3eceb33c5dc304918c5a7e17a564914ec2b4488b10c712a50863d4f3e4063266519426095e1461445ccb199e27a2ae4ed0d13e6085650d10d254458bd2242f49da465c85dc9f8a094f33c910b493a449233d4d506bd77282276beaba17753c5f4abace58cb2b020af274448599822ee39c3adaf574a78de1d6539421d62bc53cc13ec5742bc759ce17a3048d04d8af6bd652645949d8af2ad5902ac4daba508559f659c2ac4d9662ba15ea785903189f574a11162cca0827caf1367db5e09959c59853caf2ca509f2a285bc63c97ad2a78998b497d53c6114f5647d8a293229e58d41294145284c2899316a79413d4dd)
(br 84
(k 8 11 0x20e46c5d471a4a167654604eb075b029f847d3f16327eb29772e40b946cba9fea086d9414741baca8caa0e474928475252e53b574b99d662c375630db4742f27586ea461a260a761723ac39d1d5742d53126627664c2ca9d85a9ce1b6344738cb63d6312f5cc4c463d6327625ec39469eaae2420c7a3a375810eb5f55715739446c5bd210e54fcb1aca1312b45e8738bd282275635d447460424c798b36bceb11b1813ccff0648dd3ac2ccff1874759557549)
(br 66
(k 9 15 0x18755c9faca2ae4fd711791e629eb8933564276ab88696553c3253d15927e4f436cb28c3a7a24a53ccf0b939c6eaae608ab93d5258115721a1a26088ea821d6a4aea17f4fc18297a9e2ca2b29d91d55c34a1aab99874742b2ce8ac8f52b5751baa4a422ea5246354f053d214bcb184c52f4fcba8245492828daca17533a6aab21aa39c4bc9f92313118233a5e8dd2469daca5242745eaea16318b345654f5573945fca7858975266b1959165674b38baade07cac6bf8baade658e191d09e9aa2cc2bc519ba3ac324234d138d654bc694b38c0b0635e6957714f5942eeb3ae61a73163ecbcb4a5d56346c18c2c6758dd1ce498758db0cb4bd7313d1ba30eb18678db70cb994633a374c39c62e6b7aaea28a28bfa7a2ee9d8a784f8d532a4748375c58c236599fe2bc9d86e8bd1922cceb0cf2e50f1452767d82bc579aaa2aee4742eeb2972266738f314f2924fd83276558514dd1d61569d89d8f3654598a493b60d8711b1725d479a8227e1713ad810d0a7a5c875ab21aa8e87595730427a1d69fb020d54f4bbab223655d4513d0f31aa9f972e4851446cff374284eb0bba365982551d33c3ccaba7eca8564af0ac9ba7f89f9332e41368da8a5584fd2518227e6e8929d664d3b5cc1733ad2512538c38c658d558cc987f857963514a48bba8253d1b04f5b339c38d3b55c2c44fcd11ba23a0d11b6c9a7629e7593d304f36bd5d)
(br 174
(k 9 16 0x5e9b62ee31c609aa23e55c3046aae69d89db060f34ed7717756459a7e27624ac18519e6a783751b3263266a97f24a5d563058cdb2f43043053b3551d26c374608ac9e62b2c191d06eb0633c83a8a1aa2c664d3d23a4cc5fc8d925182a784ea8209535446cdd11b674354c116341d45065afe72aee16312528cc1071a1a6e836cc11927986e88f9463cd074ecaf0448449ce4e8d513b48455cba9ca33c2cc25455ce70ea6d8d10e7234678e517728a4cc53d83276276519aa609720a093a2f42cc6e9ca2ce2cccb0dd304678504930e52ccd146cbf8608e34941592d4d11820e2304999ba799fe2763246e8658c91ce1326e93a07f274b919d2ea7289f9712d427eb994f27639cc10e70e75dc4ed8315721e4ed7d10f5a43741824f94213f2c50d05c9452c4b30812fe2cc459ceb98bf94f3ec53c2e53b306c3873987475c90dd1730e24e84e93213246ce50c92d45257565441cba85a82d5833246e9262767188d89daae38ce516616a7985087d8e718c1e6ab94f08f39c7d9262ccc16bceb)
(k 9 17 0x15aa78d527416ab1a8227aab89d89f9335641d6c89691695e4bb95953c17a3751d1d63d448a929085a87aa9227eacaea11d53c9989eaae5d4c10a7aca282b19590dd0c15f45959d27aab9ca0ba8b5525631594fc2668397517559432d670b3aee8da8a2ee1b6929932fe24a60860a5ea784ed6312613b58c374b19ce1cec9849ae6758db18f4cc918c39231ba71aae292107524ba92558c9e8aca7e30623641d6710756441cdd0609b15c4ce8f95a5450b90cb17a31c991922ea276be8c39730c739d1d27a5a8c389e96a29cc104ec9961cdd2660db3045a93b495570de88db0a5e85e8e55f42f4c10b28719335dd1b2fe3ccdd0508509825e8b493a92a9e30b0214f2f24189d9563ec29c5e4831f6d1855d2f05e58f62c6da8a3acd38418633fc9dae611f1455e47daee1967f8a08d11f6c7875a4a4ed631492b22d2a79e617955c9fa461d611e318fb1b613b14ccb04392f0cb58c7f897a7631ae6196524a09592cc4ed2313c5dc5387f9063ec5798f12f62c7f8eb5145953f2821ba62c75a9213f4bd3b1cb1d6abae60fb20c558bb87faea518729574ed930db2365fc928728db5d41ec3ecdb69c9dac618227668855cc1374f30d527a4fd231856f)))))
(br 169
(k 8 13 0x1961969c8911b60c72b49e9b629639ccb58c32d3916357436ccf0cf5dcb90e310736c25e718439b6648ab99e9882851b1e60be33c5685c9e614e838999826d890821cb308733c63ad26e8b494117265a3a1965a4484b48992666d829cdb31c2cce709cafe4bc659c631a689ea19e2cc14e608a30b795d2f26098e33d5705e4cf31eab8a494b266bf8b797f574cb16f13e0c95fc6daba63d07053b0e1bc61cb31f616629d6f19e8d819e7d94b594604a596a1f62d5694bc18e33cfb1954cc2f46790d5e424d5d4e4eb)
(br 171
(k 8 16 0x18f39c4fd652462ca6786e8738db4f43045c8798e32bc658579bab28294cb1a238c6daf21e636c36cc995e38c3cce75753b0c913e31c4eccb14b27a2d24fd6512527cdb1ce7a819e92aca302978f31b648d650cf63c594aea763164ed7d09d65579033c9797a275750b93049e853867a4a4cd390738f319e17a9d8c1192c08738cf2e432595574a1027a4d98227a5c9b61ea648d984f52f68c9996332c4943169291a574cf23c18f594be99e1ba296659e615e37460a76869d60c12666e8db13d2e448cc705196a67a6209309b12673873ac64cc9d99619633cf309285f0c7a4a4d9632e63cccf12f16339c999731e62f29d9963361427998e7586588b06094e798b59322d2999ba05e8e2214a72ea1692ea4798217a3055d020c8f5a41632e48308e27a5098233c23c67852d750cf574652f52536d1d)
(k 9 16 0x20e4e4cb17946c32c4745c99e2d2434d14940929725e9b617a678474bd32c32d8d5d41b63cd3f2ee27eca85c86793f1d66d8e71a15056313d27233639c3169eaca27ebb9720b933adea820b9ace8d9750b2a7e799396541c69f836d3f1821b69ba4ac09fe0bd0f308f17292a7e6d8e709b2e62cca099e8e822c3756332c7185c9461ce1ce9095e6e857b261babb86d9724fc374659d6798608bd1ba9c82f44fd1d36c718d14941ba11e649d60bd504db0db345074ed5d13f1d64c4ba819e979a219d3447591d3cd2116f46c4841bac59ea2663fd9516f266bb890a760dd61d1d5ac3c4c08b593d23a6586786da0e5684757914247d1b0e70a12f57558c5949d859ad60ff32d772fa16b46c3ac678dd3cc32437468a7683b2a2ee2367f8baafa0dd41d3b60419636d070db46c79a3aaea9213f1f224aa09b60c15d4e70db48c594ae88daea4e436ccb33c15e2f5250e73cc25e33d2532c24a4885dd252e565177067aee5caba2720cb63c6da4ab183ccc10f32ba6592f0234cf3044bccb0c799e2846d8cb2f525604eb06056536c36d1b0ab1b66586e8c94bcf50594cb4bc32c75863ceb24c2d4b31650eb574f333c1f66785a4cb3cc5f52f3742822ee9995d32c196ba9821d62d433d694bce705cd8f0cb58c5cda70bfad2c1a4a19e2cc5795d46c504f31694cc60cc79f66da3a1921c633d2f0c95d42fa7d9792ea4ccc14c54b))))
(br 167
(br 156
(k 7 14 0xe74fcb48b4916276ae86a9b61aa6386a9961b6608609ce3949d05a48b354354c11ca4682bcd50cf1b6354c10d52442eeab94a0e75a455cd50639ceae972868c7817e49b1e25ec5ad2604bc8978e75f42e55d18531e62d593061425f45f58b2f2302c1ac65e87a8bb97d17d58ca1073aba7d8c08b0afa14ab495d434dd)
(k 9 17 0x30e3355d1471561ce9f98206ea8a4295d0e305a4e32c673b66145594ae92160c574356aead2356a28a4a66a38262b8a8a19ab496363cd5132bf88e836d1d4842d49d1ba165375451650dd5dc8eaba31a574e515d1e61ce3753b31e11a2746e8aea1abb873a3a4c8c785c58d17921aaeaee684b92e2604bc8aeab2514e71bd12a23e6e85c931435650cb1e614e6da3a42828c79aca63c374758f35dc2ba6d86d97a8e86d8f339cc117f0a334621ec99b3136bb82556f2f25dcc3a762ba718609b631a514b48cd2ca4358f3555705e8b2aba3746111d484c09c504e99211a688b48309d65e85dceb3945144c9ba335b10bbaf20eb5e55d2e21bab28bbb02428a38498dd157126688bd1ca468c7a3a1bab298228e28eb48a2969112bb8498a32ee67824d47304d546c5a46e8909aa39428a6a82f4d5484354e51cc434648bd6042accd12109d23a306668344284e35c4c19baa2875c64d791311d6c3aca6043ac68ce35c55706e88112a345450dd33472ac6428b888ea4260409b2f46e8e512ab28d158c1bab18738cd64d690dd0cd34437495514c14bc1a22e4e51821ca2d4e70e50e736c58ccb17725e648d52746044fc758cf3944bc6a8e7304302c79714843ac6088fa7eb288d9630e6be85caba5e810687b2625eb1860a3e3cc2fc350d52fa595b533424258c9b14a6e85dcc10d5302274410fb1e617a2bce30851e66049b0c11ba758aa16a304688b79aa4889794129427e504f313f2ba1268798764ccd435611610d50732f46886a8d162c5bc4ea1ab485bd6918f58c33c6db02608b48bd1a2604ac858d6130217158c998f35a48f1712ae604b0a1a6686d8c59aa1853063ad5918b1aa8e96a30e55c61c75a766686a9422761d6355832ae39cc157525))
(br 171
(br 153
(k 7 11 0x3cc61c4e57705090d5dc759315cdbf03751d3665f97732d471c60bf51ceb0eb30e6d8c391d3cd7f0a39a762c3ac5f8acb22bb9711472eebf8c59775cd3f1692925fcac8acb1658c5fd1d17123a2d26ea6214961c1167598b0cb5dcbf3358f)
(br 146
(k 7 12 0x2fe62c39c518e363c62d630ce9eabb88697718162d6118b0c11713346a8d1039d7360439d8b2f55951c334644bc85dda36bcb78ceb1e1c6c5ad216f355594ec3345cd1d0d1aee5bd3b071a76c595957462c5dda30bb99eb98b99ce34434eb981828eb1eb19b60af3165a95d38d3d13b0915ccc798b21a6088d1a30c158cb99422a4eb0912f22eeac9aa1592f4f509513a1ce5e87591a3545cd0d2e539)
(k 9 16 0x3026e826c8e9ba6085084d9ba6386e9ce192374e30b297a3046e9b627a292758c5a76728548609812726e8e708538cbf0b91922765e86484e4bf2f4eb0a39d6262919590d54ece509f2ca2f44344e9ce3e43948d2641964c8c91aa8e8419731e666af2292142366a4ae6182c5860a7a06594239c6d8459aa4da8a1825149f8cf246132395772e41ca17286b2a13a3945ccc15642ee72b16346196b9a8a7585dceb1772e4374e70b09ba4d8d54ec564a293b3166682e67597a316608e71733551d57419d5643958b3ac48c9f99a21e5bd3b0eb5148e85c51d0eb2449d8488d194631679897ae6bb8bfa462e2594baa621723ac3751d19a1ca335313e587033577575610dd1522e4648d50a511a2743558b0bab168e942316478b49451ca988c599a0953546e8e547c4ec1c4e50913546693d27286b2a27613a6a8a90d52e44ece51920e54ecc1087a7666af25380bd38cf531c16958c719ea6585e99233c6686086493a2c231660a7a0cb3d46385dcb9996648c147460423a9daf25d433ca38e362cbd042b162924c4292919eaba99a11d5e4b985f8e318c5e4cb11d284c5aba19e1266693b1c63050d3ac27a304baa622ee25427ad99ce51c4c4a4a4611ec392f182758659a30c1584c5a76728868aeab20a34351d10d24410aba91d4c41363c84d8c39264348918748ccd1cd514d52d41829e848d471e632c595632926685f523066afa2f262d5d51c3948f8cd374634c58e54fc39423cc14f5590609362942149b15e24452a7a5f58b2f210a2e4484609362448d09b15e2cac59ba0931b613e7990a6688f0b99773cc294dd1828fa8a27a48433c47c909ba24545145334335753d4d1)))
(br 177
(k 9 16 0x24a12ab08659d639441c7fb0e43c3551f0bbac23556f13b17a62c62c4ea4a31668830a9d91eae86a85aac22c268a3e4c53f03957718b08f3ad3f5753918f1af32a2fe5c8738739ca15e7daeeaea7a0a11f68d89ea4a5d45dd610aeaee9c8d185ab2a2c24c862d3957499a7eac84c91b15d58458446d8f30e69c345930e75fce50c296a394998913542c25a8d13343343347d8d15941a2669f239c334d50999aa39c7c93a19a39d5d5d549018cbbafe2d4574d10734b55fccb2666a9a7047cdd0952766ab621ba4c862cdd4e4344db41c61c3fc5cc7fb5e2eec18bbb4ebc98f18f62c7d84a8dd47d1b0c11aa1ba1ba428cd34410a3046a96ac3831a474850d1354b55e52f5143549c83d57527231a13ab08584b91ea5e8495611915d4cd1754748f1694f436c5d4c695d1652f48e99663c7a91e1d6474e718c5a91d3546785499a3447286a91d39c9311d38d7f1751aa19ab0a92d785d4bd31a2ea668bf9754741d666a4a16933561272bc83457719e63c4757f3ec41c394ba8cd4bc474d54c541)
(br 172
(k 8 13 0x41c355390d10c72746895e214dd1ca0af4e4d5085335770e72c263d3b034565674674aeaea2ba1aaba96541c575390d19ce4e4baaee06a99a575752eec5868cd15853f0e746d3f6cd252ba5793b1252ba4f8929ced78a28d7aba5d49fb1624a5d4c596163c394c1aba5a5af1834fcdf98f16139d930ba97a2ea8e8dd06e95e2ea5fa661330cd345075157315d2ba4c8fb1a24cc15eae8cd4959d32615d1f63446bcc11ca3359d46c2746ac2759d5744cccd5d4485615dd4709f93d346c686ea4224233aae8aea7eba8514a70dd1753ac6084599aae8b28d52ee68a0e33a20ec18759af1f6a386a8a49ca558ae8ab1a29e85f872a7a27a7d8d13051b066a3a27c13eae9ba23e5dcd119519d5745aaca7983acaea8e1a23053d4956f)
(br 176
(k 8 13 0x6888f96a15ea38cb0b31e6a082f465a825240e72cc39d0d5fcbba7e5746589fafe19ac7890873abac3b662ee39d9351c072a1abb8cab1e9f890a8eb99d61ca1ca5cc214aeaee27e5256f15d51ceb62c19531e1cebb98b2e69f8e184c8c162c62c5aa7e1666692151ceb604374344ae847d931e6a0ade1ab2cc31a655bf0ca94ec79810b51ce4bdb35cc0db94eb9b1ec58374951a22d4344434e719d5cc39d8b215774fcff01c686a7e5a46e8655bb3c632ce7aba0dd27e719ca15d0e5434d564c2047299abb8538244d52ba918575953745746e83555d48ccd1413cd6f0d505a9253553f13f1aaae9650cb0953546686a9cabb829d3f1953752f5cd3b)
(k 9 14 0x2fe2eae3a662824cdb31790dd1eab9b2a1ea5d4354e719a32d770eb33a3d460b022823ec224b519617a2bcb99932ee9982ccbd15e25eb98bc99d5dc5042d5331f6bf8e21aa133282c797a1854cc9d0f52d42ac9999aba87d9828e93b0b511d3542759d173306608bf899b3a66816a504374d51321366ccd15fd3f19d1aa4f48e860885374354cd5dc1ba344850dd19a8391b17f1ba6a939032c8d3541467d8c119a6e8b50429ba68a5eb9aca0dd68c09936d655cc1aa10a354dd1821f6ceaca9781b1374851323066aacabf8648cd1ba23e689e6b7a8a1fe4ec8d81b68eade908688b51aa1e6354cd4fc0d50d89ba42a5eb983443ccb51aabf82cdb15cd3f0539ba41c374d50dd1321a2ce9e6b7a8a15227e4889f97abaa921fe33a5143746aae639d7709eb2a32a62cbb99a1b15246aa3a0d1177374f30bba0e608d55156f0d523e3fc4e50f09b3745cb9e324668878dd32c12ae78cb3542d2579cabb892860b263556f4ec4ecc58614e733a31649479a7647d7708fb16ba8c1b2619a4ec60cd198b3ac35e524f33165d4ff5bc39c4e4a491d1ce7598b0e719a47d77079a3e2ee6a86a9cea2afe0f326c73c728738e52e53b0f317f354929753345dc7389d9b68e8c18e532a7581bad78ceaee799feb9a7e2ea5fc3045c9331ca33433a668e732d77073b2a2e46693362c5dcc385e5af32c73a8a30a1aaa489286aafe738684bd62c5fccb4740d541c182334eb16a929936bc5dd3f0f35bd3b51d5d))))))))))))))))
(vacT 123)))
(vacT 1))),
(pb 1
(up (k 0 0 0x0))
(brp 2
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 120
(up (br 182
(br 171
(br 186
(k 9 15 0x18f644685252ce678669821c6335690cd41d431431b95a450d0754c49427ccd2f2a386854319a2863e98b16b59d3f01de669861a157c39d8f5e441cd105a4bbaa6778bb9ce182c7a4aa18bc876b9a65434c518639da344bc99a0b54c456d791da262b59c609f24666871aee2bc2bc628ef17e758304eb39d2551c334bb8508568f338c76b2a32a59cd1075a1e334718668a13cda30bb24642c42c589c632a798ca8cd34c654db5ac48c51cbb93e32a738b98689ce2fc69a3a92a7ecc8684eb1993341a6cbab219e5ad81312342113332608af063b8a734eb0c1684a10639d6718cc99b316342e284fb4a15b664c0979734cd51d5d0ad17930e2d6a2861c73a8661ace246514a10d119e15a6d8d321e9f8a29a12d248c3b4cf16b1ea9f9c69084491307d4c4528eb0cf1ce618798679d619e658e73b41dacc8cdbea674d28fa8ccae661cd2b9230e12320e3ead61aa5a8839da344bcb720893b45a876986344e69791312ee23e3dd230c79e630d0761dd1334142448c3a8630e9f8eb14a1432d431cad48c33430c4f96a989c60bb2249b15e30ccd1421da528d1068a0e5a8c50c31a23245ac6198a1025a99619636c5ac48d8722430c32c73b3a838618db0af3448394a15e3353f06193e9895a87a920549da091142d09866283acc517427c28ccf0eb2a43acaf10711243c4949130c4c8a10bb95e30c2bc9b14e18649454c9915e4f8c7107262549920e719e6196215e30cd11f40cb4c433caf04fa1e372929d63e843ceb3b4224c30eb304b50db19e34420e3885799e15e6496330c2e8322bb83eaa666c4fa4a192132618c143ceb29535)
(br 198
(br 196
(k 8 13 0x1b42d4a917a2d22843dca51675a4e71de609a10f764c7593116741d331b906d9e61b6528d166461c688cf63c244bd15a549f30a959c5a8f99e14020e2f697a7242f41825eb36f2859de5345c10bbb7e38c66d670f5142e48b9b26b8a8634609934c6a8db61c36c77ad61525a8778e71ee1b561c60ace372bc9a21522f430e568c136c1865e9aa14f3dc5e8bf1de6985fcc795e7243dd8708934c23cc1345c10bd1790af0e25e9820ba2d64688397a6a8498c136648cb55753b0a50cf1a639ccb19e29e52ba26086089d8c3234d10891a22842a4618d1234ed0e319e344b50cf2621963886593b41c66cc38d363cbd033ca530420ecd9731a61a6c397a8584685ccd330e5e9ea0af1ee39c47c734a133cc10db2fc50cd108f90f48ccb58d35)
(br 146
(k 8 13 0xc5a7a8396b34234257d9b32a13d30d770c10c11ea9eb1ee08bb86d9eacc875ae20e710734c5a4bf0c7ad277a6631667450b32a98b486997639c39caf0d31ce718738c12ee5f84f8c11ce284eb0609950c163c38c59cd1295690ce9c6bb834d6f19963c59cd148cf70bb0a93326186196734459c5499683a761a63043045292336c3445c4cf14a718698e73ac68448d711235dcf7052ad23acbb8c10a533c5dc678eb63cef50c182284ed06793e2c43acc718638c6894a2e214ae099d5c5f91cd323009ed1957842a4224529a20ee60ba220edc91a1c6182738639d61d60d6284af33c1c4c32d4344344a568535)
(br 206
(k 7 10 0x684265871b663cd09329984cad615a1aa152569320a57d5796642a4ed1912be2660a7186afaf2a1833c61a8676ae20609963553b0b48eb20e9d89d97e5e88393b3342346aa8aae8698e709f3bc304a90ed33c6187796213132c264c109b1d62444cb1e26220e4c97e1d643c305cf19b6ac7b9871c4bd04ccc11866d8cf29535)
(br 226
(k 8 15 0x678cb20e1071a620e6187b9963b4bd0769a632c5d2a46887b841cf72f4344af2d43442bc2bc7b9465e94a1a20f748c4c4a19d646c7131e59c1b47a9a22fc16c3f996186638c795e8397a13138c6596a0578919ee6d97a14650cd118e529321122845a848c690b51c4bd0bd5c4d5083b720d341c918da0a1b7268ad24c4b889890230e34c18e839364c4578f51865481da389076841c418669a0e368388bb18e2bca50712f2b48c38af4c4bd2b4142668b50cb08715e30cad1362843bc9993b2944cc3bca11262261323b53b23c4cd670999de988658cf2d58f2f42b463c4ed792f4769521120cdb26e89c10bd6843a2fab023884ecbf0cf1c4a1574246e08d096959c4cc47af268899ae231e13630ca11a21a64c821e4f9361365e8989d617a619da31e26c6d06d112344b54d4c1)
(k 9 15 0xb88b8ab22e22e2c785eab2838ac971112c985e8d112228a83889684575690d1332575231b51da2c43bd0f32c8d4d411e46943345b909a0d16e4d503687131c50c23444b726896a1a26685486e53b344b8821e4d8bf36c186469a29a94a0309cd5c48d08f08d50cd108d2ba768a18a19a2704a51a41e54cc68d431dab88a90acba23ea39add9c134ad0aba1ce2d4468264db295351d117e294f2876a6acc94209b21c33426cc314f0b54d4cf0693443450b29456442ca52641a48d2d654c68a6a21658ca1b366e5f5684d289ab6a1a536aacba226a685c91a1065b4261d35704b48e21d11b55c4d0b360e74d5b90daae2c383ac738af19aa193b694b4b1e5e9820d123459cb502fcc3a0eb397a0d11345748d17a5c4d50a29aa8f85e8990d548ca10bd1a25286a84c97a2945d15d18123e4c8d09b92866882f5a11aa2d5c11c40bf34cbd4c47041b68786cd9939c6e5c14c465439d312e2345a10745c14c59309f0e09a63682ceb598f34ca91b91b959cd11815c4264264d308f2866897a8385e89d943344685c12625c4a51a118710f30ca78992f42bc2cec3a76688838f75c5232b5ed)))))
(br 174
(br 206
(k 8 14 0x33c618508ef0f344c3897b32c6793e19e30c32c9b1352bc773048d09d95e27e13e579d620e3acc33242d26991b11b4fc1c4619821861d68d9220bf4d49f95e20e68460a261963bc9f8eb17e19683a765e831c48a920fa68545079986468bd06997a07d13e4d9761866082e97e9d829c31c9b41c5f8c144c48c6489109f2341c45f97a579aa0af41c30ca499e4fc0f34fd69091a7e785a13ac234c12261ce0af32d0708713e608578c33bc5fa766285dc324509130a11823c88991a205c1122fa8382bb8f34fd711f568418e8589f41c6784f95e2fc811a13825c4890891e4224c1085a7e304a10813cdc50893422929181124da0ee18e1834dc33545ea7e1932e69f8af14670ca499e093244174174c9224bf09b1a10c9665772e2ad85088d3cc24c4382e8932241e47791a2f4c1744cd)
(br 226
(k 8 14 0x679523343acc90cb1d65e82bc9f8e31873ac712d43cc648a9a4633e838af9533ac46c9190766c991c4b390e1c4c50da19429c2f46f1531ce7694218a3c833c758e72f41c49f2d417e5a932608cd8898df93b30d0719e0893442bc7b96a30e6a86998a21624cc148c3cceb0af9876ac3cd9f34665d3f6243045e86fd9f6044eca3862b120c560444982cd9795a428415e738c35c4326e883dcb556457ccdb8238818ad9b36b48c58f0af27049908393f62cf08e9ae270464c7c58b5a43cd79305a50c3949224ac8d9989704355710d50d561cc4ad2ca84ed810839326882650717146cbd13f0e75c4c50d15144fced0b8942668579aa06505d21ca10da23a1d63b49f0bd30c6285e9aa388324cd1aa448668d51e42f499305a1)
(k 9 17 0x1872b66cc1a69195b7d4324eb0e699b1a3336fa98219b27c264e72d427ccd99a246d3a4a1773042d4142469821321f4c908d33432418650ab6304d50a3b0e30e51cc5b7628ebc8c9495f50c30b51360db3352523acd8668a157c48c5a9324d8ed1a2122668769421823ccb50449826489d86d913304997d42e261d0712522630d230c356ded0a114724615e9f82d4cd186a4bea6aba208d142fa8508508b511f234bcc2a608fabda1ed26afa8c12643a2478c50618e7304a10a15c5257359904699a19b744af9423240bd744a91121e63b45e9420f35dc14226dc362cbc869dc31e6e891a608688469822f5e10bd24a4c86056723e1ce324c5099326e0bda06191323a11a669822f5f52e2514d50c99826041829aae62ee18ab9862b0262d2509fae66a8e0833c53dc1285930d531430492b020c53058b66dcd6842b2e89e108f979664685971c161c1a69d8cd226c5b9e3322f68f8c991e3427857932c334234b531451c5149d8a10a151dc113b28ec584698acd83147358b6841b639ca118acc89d85a8cd795790bdab60a1234629820d1234508b59472d428428477335f57045dcd08d098a28e508305a162dd10e08758d33153f0af0eb285475c5256941492e2e89c13559510b2be32e7d5c312308796730c9dbea1aa794136fa97a1865a870de51e65788f9e50b53cded42c1f5525235e42bc2f45a8c17d42f45a8c17953570466cc392165441c7595b12118ac3890a46242d086d9235e416a2850b0a12f291982e686590718639a578c116711d47cbcc2a23e2b6cd9876546ccd09ab0c59c632a879672f2618488d51422a41aa4996a20e5ea7630e20e91a2622659c41c89a7660bea33630476860b6634615e70db335644c664c348de574589)))
(br 162
(k 8 16 0x1962d464b02684688bc81a24686d6845ab8206891acd9814d42846591e68b4a704735a130219e5091a335713043429a9711322e8638c91c1304304da9c93825e4d11c4344644604c8ae26e4644284db19ac0842d714fdc10e0a7edc8da1863229f91219b6445ad3f64c30ce093f1a2d081a6c7873afa5c58718730c11ac89a22ceb5a0e2d698bda568196264c90d09324fcd10c72c47d1310cf1a2838c39d64fcb519a1922e86184c8be986698c38af39c68861c1a63cdbf216c8b1e18742d714fc3447b8c8a7ed08698b5a9230d312b42a427d352e260b8a0f71734fc7d131264d08c10648db1f42345699126460b0e19a2b460af20af1f4468990d30a91a683869ab610f525312b44d4c130d9d1790fa2340d34fc8908933c83815ecd942305a12f2b8841d79524d5)
(br 210
(k 9 17 0x70430cd11b4508c513f2d430c738db0c50c539c65887986a482bd070a520e3f879a7e688fa0eb32c1ce69a0e13e474f70e74fcbd057832caf3447d17a3489f9da1313cc2bebca0e605870908c30a11966396a14a1a60fa3cd8770476823c6d1311f5ed3242ec15e518c31f4186bc94a234d10838a12fa1ee2b68db42e08c58a51c13ac91828cd117d34d071c131dc52f4990c519a0e25e86101c5790cf21e8d8a4b0e618639071e617a73a6624641c9d93f5ac7d1c90c32e2249da0812421925486498e3e86494a20e286e097a4cb3a28631419aa18d09b90ed2848f97a0bd142d085e9f56e5790689cd6842f4a3af254c220d09323682d6d09325e8479472866889daf20da0da1425eb8a5ab8204fb0e5accd11a186bc8469da26431cb50cd052a3a3348f2f2314d10ed132ceb321da1b63b51f1a611e16a50b821dace8c50c791a344344bd0db294234ed16a30c284f319d17a66a8609f3ac508478a144c66a8eb89820cd08d47461a861b618b51c3bd3b27c32c2bcc10c1264e70c120e619024099a19a488991a232439cb509916abc8629776745dca115c4fc7390f56c19232ceb1de0cb27c649c613e698db23a18a304e763c2d4314cd33a5fb3219e0c739ceb1861b429c2d661946314d108d26450846827c6d19e6295218a0fa5499206293e0eb284619521866891a6080fe679ea1ea73873a3a17d39c33d7714351c305233ac39cc32d42d4608a11230c35ac8d1a12d632491aee66b820a915e335470a399a32ca10eb0eb51cc504689f23a47a7e0a1136468b518a608628678cb2d432c8e95230c32caf06299e30ca308d0cf63c36ce7305435c525)
(br 90
(k 9 16 0x67827e679e6e08549961961b452433c725493cc658678cb2f471714312715492b419e3686495a31246ae22fa3ac659321ce04c9d6638cf7045c4a94940c739c6d0438e71c47583891a26cbd30438c33d89262163624495873ac32c991311ee0c717a388a113257b8a0eb7041b446b720e2e29829a832ce313234427c126234d139c264c70618da5098207d32c196284e716718e4c4e326468bda262344264c310e2bcb1a6220e368659127387181f4a939c68b1218e2167185787998a10e26cc739d3f0d1304ad02893611d224ad87d11a6886898209926cc7354314b389195318639c62b7250c41c51cbe9d63dc56c759cee087ba8e39d873860c95ddb9073ace5f85dcc343c186838e31ce3ad9b10f0bb3dc638a148df50c719613e758bc9c61d63048e9ce20e39cc37943167b8e318b3ac62cc30c13167386a9421cea187398ae6a4acc8718cb1870c38e28384c98148c9fb8a0d13cc41dc5186568738619c61e6294739a20a146c518619ed524c0852a7e1771e6d995e724cf625210711892f41f4c8989344608f88ad31215acc8cc9aa305b5073b8a1071cef18c5664192688688a939ce295a1c639d890324c7b0ecc9aa1a260861dc52f5b912119132a624d17242bc59cc997d39c7d4c104997d39c53c6099ec48ad8bb95f24651cc4bea6a848ccf1a2304af9472fa312568a3989355b5059c2f8fe61c638d58e75f4710d109f9ce4095a28e6a818e3897a60b8a3ca1231cebb8c8abefa98f15332231e39d817141d68d9c55f52570569)
(br 102
(k 9 15 0xce8c393f07934c608c787796266c46a4a3683e9c50590a131c714b14943b4929821731da9fb3ab88e88a507d2b54905f826c9f224ed14a1b614327e8588393f27cd12f209f4fc6899d29c43c1a6a4a0e56c989865685e49f1da2347989b10e5288d1126884f96213b1a2838ef30c6d59d30413e8389da1e31c304b894e053ba2ce9b53ea186e6b0e14ebc863d870db5ac41c779863e9aa13e54c518a71861a69d89da464f89f9aa30ca993617e4fc3dc9fa4630d770bb9dea1821c6e49f5dd470c52f24fc4fc6293e30cc7495991530839a63429fa6633642d4f133294588d11072b66184885d11b0f34fda10998ba44863cbeb0e5ac1629f8d34ccbc95ace82b50706995a10285a7e2c452889715210c30beb3a724d095a0c3147186c395a2f230e56cc335430cc101653b19d18abbb7292b320ad674bc8bcb0ee286a9792f41a64082c4628bf14632c81192928798af99254c63ca99025dc324c30671a63dcb12b42ee234c7b0e2c45e9aa1b51b44481c97a608588e29860faceafae0827dc50f51c97d416444b72715250c73cc2f4c134569)
(k 9 17 0x51b4214e13f3247d60430e34cbd0f734433c56c6793f2d25e8678db18668a360d12f467859cd130c39c34d23315070e71a27983e8a718658b1217a5f8d313e6d827cd3324718699ce31c13f59cdb1131673d4989a62627194e15b27e4c4db1c6b583dcdb0db2fc5d87a89b34c136698c09b66384fdc12d22ec699ce9985290b16954c8e8e718e6886991b0ef56c918c499141c7053130c4c461cad93130c59d6b1d32ce1ce98873986998a1887986688b5a3e20e20e688688c3a3a9f8345b95a44ec6894756df50d31934cc5a4e31cd0fa7388397b30c74cb39a2dab3256839c4088e926568cf13e2342b41125688d1672a59930c0c736d670d150ca50bb18e30ca11811d630c3ac61b421ce3ad993144ec61962928758f30db0f54fc34d072b64c4ad16215a38c9a86388f9766d81363d5c10f547c9895a4d4d311b0638bf59c7153134cbd1670db18e41c798eb7048f992c087a9a20f534c7984d8db1c63245d8bf23c5088398647d21264132a78cf0bd4c433d1b0cb19e6281324789899629cbd13331439c7d41c2c4548c90c9264f306d18a9283ac2a49932c1de4c9a631c2a459c9934418e3cc618bb073976c7b0e142b8827c8d1860fa58ab66a8176448af3546743cd1f264c90539a22b62ce689322bc354c907d2a450a4a0e706d27c8f1963cc48cad9aa1a22e98acc8d08d50a933a6241762a4c511a92823c69a4a24a65962057a0e388cb3125e82bc7d355c102e98a1f46548d17a19561cd504897a38254b12688548c50c791a31e62a4a32422456c913541331f4d52c5995a455))))))))
(br 141
(br 123
(k 8 11 0x1471e66682ec558a391626d071821364f9aa17e0b33d45793e2b5892f44f8c48b59324696629e51cc10bf294ff1733ccd10bd0a3284264504bd50c568a904f9fe1332a51d19a6083e85495a3046a8548a09225ead20625691a54311d51c1fc9f0a918234466aa615e2f4548cd504a536c5cc3346256b524525590bcac65cc3359d163525410bb99628466aa60cb5e450a9e182334b795d0519423cd7b16615270d750b35a54717f3365dca786f50ccf)
(br 131
(k 9 16 0x871861365e84d93e7585049314330c23427c3794130cbd0c32fc2fc6195e1e506f50cc3524d1024c911762d5411ea50c2d44fa921495acaf3545bc624ae86f4aeb12bc858aea2b42bcbc9aa0ae9d6afb3a47d492e63f8b191615f1fcb518a11643cc31521da4d85a59d15f5ccbb86345aabe5fcc7aa61feb1a261521262646196a099234b1062b126745497a758619632bd4116f31e2bab387598d54d3d1493023f9563364f82a45a95628cff0cf93e3fd5f06aa264385a9ea13e1625e55f3ac30434a4695657ccd1832bc19ab397ea39961412f421c504af19a1666a88985399a19a57962a38574c997a17a7a8b799aa9851d6f0c7a8e28e2eea9ade47cf518f23e4fca993628e5784388f08f27e51c8d1532045799a558af8af9ea2bea48af30cd305e9a319d5e4574bd8bd0bd6054715e09b5ac6755d0b55d54933412568c691252345885bca35244985aa8215e52563058d692ea635415cc2c45aa7a0b508b5055f0930b3505731692ad433fc5ac57ccb16956cb18b78bcac6a485a8cb16924c2dea497aa98a4a7a14157ca4a860b1524af30ccf)
(br 135
(k 7 10 0xc3052821d813054f36c5dc4f8db32c2cc67ab6bb87face1aa5dd5d0eb54d3d05a55f0d0b3a6591f29c29e6d99d23e2c675b0e1c61865e85e99e47c2bc618ab1fe33ccb5dd4106095933c5cc6094e166bb99e334ff0e32ee182669d608f93e3556736d3f030a899b63fc668c30c32be75b0e33d49)
(k 9 18 0x59c438e30bd36c29c29d5f3ac19a538a495f0d3926539d619d0d33acbd0eb5cd7733c5745cd772d619e36d5f15f59caf077142292284870a10bd59cbf0302759962f4cf29c2f229c29cc50a15dca199e57a9e23a0a14743445a54f2bd8f17a5244943ccc12eac085c4ba860b02508af17a524cd07694216a388a70bb8e262857a4a2a657ccb03795f2840da2a5815e4628cb304eb06798a18a758a48a49d632c2b4bd0f32bca90cf0c53ac59c5e9b63f88988997a17a75856893112204cd0bd1e62c4af34cbf51c30c2ce2de1fd410a34f4a39661660992ccb55dc2ee5e866d7b51cae98265824d412ec284538b99462348b24a4699a28e508a0853a8651cb50b10b1204c50b12a4cb029962578ce9891432646297a08d4fc2e6bba8608d2cc57ccb51cc1053abe61ca498619a5f9d62c64fc2e6a0abe2be182b9833573504ac94e4f463543050ccb29d4f14f15e2bab982a45c55f50cb999615d5cc2e63b9825eaee0a16045985e9263023ccaf1a3302162ba8bd99b50ccb51c6246a55d19a28e18a66aeaa499e27e50c4841ea54ad2242578549460da6098d2b4142c481f5891c4568998c330459c992ba5e8c699a6d86187a9762be5784497332c17ead95d0c316932c608b350c3d53f59c4fca782b450d4f6e4cb14371c3d49315e15a304bd0c504ca82599430b34fd7329c3d45f83795e2d2286678bd9693042d45bc57ad259996a3856a92689fe1a60af1aa15e60a9e67826c504ad34c60857457a7e51ca09660aea82bb94733c34cbf33417e2bc1423b8873046a85795aa78a082bcb334c6099a28e5a43553f3d4db0af94e2ee678bd83057b2ba5d45199e16a2f6659662fc15d5d4cf31430e60867aea668baad2a38c489f0c133d4f0baa8ea485686796a3345d8bf05a86d334c550413ea39430cd504db3fd1f))))
(br 146
(br 135
(k 8 13 0xad266186ba9ce02bd6932cd115e35a659855d54157c07d5d40fabaae661a6a0d108d18a2a4cb0cb5c54126ab18132619ceae83ac5a8e719aa0ab60c93ac1fe58caf9962b63ace72cc57cb98e730c15d57cb32bc304574af62c5a4505632ba196c0873986b3a7a0ad36c678b1846b3a1822bd810599aab999a09f18e6d8cf08d354a10c1b025ccad9633ac08d2b5930b33042cd5f1d61aaae9ce9f8668c71d618d30c668b4981704508c532c28432cdb186d586048f142314af0af18a32c618eb0c30c36f46298134a5a4c139d4f)
(br 153
(k 8 12 0x17730e0d37056939d5f0c13bc7b8698c79ce31c31e658cd19b19b21c55adede85bd9163419d6649f0c95bd693d50718d1ea38ab48b49deafaa639c6d8cd30432c7396641c2845dc838cc982739fe37a284a5069a0e6942fe59b027a8cc95d05f98a738ae99675a8e1a618e6d8ff18941c1e6698db6045cca39d611d19a6d8608cd17e758799aa5086942cc62b1e1fec4ab61820f3694b498aae95f0d11433045a4d5079b025a4ad474e70e716b56cb18778d31c631c50ce757cf54fc3ac638f70ef1d61de6586a8cb1567b85c4cd3fd8f03fdc10a15c4cd0cd29436c659d6c086d9fe608d318e1431fe558469965a8910672b637a5a4c130c3046198a1432d42344098a759ce1860b51162ace71b61ee698c759c30c30cff0d139d430eb1ce2adc13d54f)
(br 159
(k 9 17 0xd13dcb30d52ec5f85d86055f15b26cb339c2cc738af97658d070bf0d139ce30ff19a16630eb39ea1fe62851d8116b57caf0ff18136c7995f2843d4302d6871ae2afb3a2b620eafae61a32ee59c694ccab6d397f2e664c799ce6399a6146a87a9a213ecc8cf1bd3cc19e6899939cba8344991e6d2815a354b318a738bf19e1ce718a786954f39cf32d42ce57c7f9ce5cc15ab3826ce72ccf50a396657cb59231e658ccc94263b8620e16b20e698f3191605670e3156276698d2b02a78382a78d16f4cc9750d118ad29ce0d339c5cc7398e142126638e73cc39d0756d7b0ef0bf3cc33cff1810c7b02588b99e6668798d518f2e619a4d860976678368b998e13e669b65089194f19d38c838639e61fea19470f359cb195e0ff56c0bb24cff1c6af84d8c553ce706895f1aa5d8234ad13e69869847976678284b3926738668ad049942639b633a19ea19c67ab3e1770d34ec578f53022862e2629cea79470b318e1823cc9f11e1a68382857333c284a09890a127cbf0a116a08111a5984d96a284c539d5b3ac57c6e4deace62c19d276408c168460473b060f73ccad9071cec786d8a19de0c150ce70d996634d0757c14a2d46d0b52a58970419ad29bd0d572457dc518b1a159cbb8e76e43064ec39d7f6847a82cc799fec7873b22e08dc9c11cec49a207f9ce3129d8d2b2a17e1e673b1eadb32b4833c6396a1e630e166c193e57ccd15f314714315895a433433419abbad22ee6395e13e15e469d6ce8bb8c704f99a5dc244d51773ad9d06a95e1febb8eb3142bc7b90762c3bc2ee668c73cc354db0639e675942b987b8e30c198723c61cf30c95dc684714d541d690af1de17e83b8630220ec185faee624629d69d867c6386085798ab48629d6dd8d19731a617e2bcf321c38c7983acc524cb5075826ceb08d2bcf31fe628990b511a60b4a08d2d4608b49aa1360499d67992216a578ff314b339d5d)
(k 6 8 0x66c9e85a82ccff0f32bce711d0fa2358151c284234c115209b234d10d51a25aa7614216a2842245a93e9d9662bc4ecab0cb22cd48599e64686788d53ccd))))
(br 161
(br 144
(k 8 17 0x8f8af0a997a7b82f4a915e1ee4fc5796a7382bc7597a17a2bccf18617a5a8b388b3150705d11a1ee41c738a4b0e3e91f20e3141365e8ba408628fa0f72f4a111a0eb2f46187d11a5485e9620b141c538ef19e66af21ce76b3a0c69335fcb7833cbd53cf70af2927786d8cf47c1a6738598cf3dc39ceb32c39c32cf72d447c294f727e798588cf18d3442c634cbd08d0912f4d10d1294c30c3b7a6285bcb199e5aa0ec4867814a578e73446d8759963e81a2838fa32cc90e31ce246658c319e5a833d07075af261ce73141ce759daba8ce8c38d09ee67434d072f4675450a507729e564bd69432cb50b10759ce2d6838a52f47d4779073445ab121a21963e91f0579a27388f9da2d5752641a630d7713321c1a68f94e17623e53a7e1b623e5dc674a73bcaf0d31232f421c53d5315e6d834cf323448cb119205736ca53dc0af344c31920ab33457cc30ab133132379ea1e68f8bd0f32bcd341cad)
(k 9 16 0xc78264e7694b48b1ae634a5e8b19ea312695490d316939c4d87b8e733c09b3d4f72ec2ec3144741ccff2ace70609ce6796a2be1a257cb48eb39ca768c3fc838265a539c3ad753b43fc7b8e30668b51eecc867aea20ed2b8634e15e2ec69aee59c34c55a0e0bb48cb987a9a67bb3e0f7694305070cf6457b5ac2be838669e63ac176244b48eb57c3aca71567782d4d2abe1b67596939d870d31360cf305a50bd23e538d29672bc47c579561b63bd8718705798216a4cb4a738c48e70ad2f56953c30e73839d3f53c4fcc39de0e768434d770f72c659853ce70af36d3f0cd1622d4684c135ab48bb8bba9e39ccf47c1de5786a9662ec7585acbb1aa3ac334af30c1de30cd530461ce7054afa1ea5242a4af5ac5386196b2642cee2826d1f31eb88af0cd2faa4af2698578bcb3a2d63b5750f72926a822c9b14e6099e07d08733575132186608699ce11a0fa489aa0b53541f575182264af0e72761ce264af292569a283a8a060ad2c38989772d4b5664cb6945dd8d0cb3ac23acc982af8ef0c3aee30e60a9e19957d6939c264355991dea38c3834cad1aa16a6087ab7a514d286a8bb182b49ce9f839cc10996941a273b1a7f8d58a39635cc19a7585e9a6c785a4599fe0c1564a718f2ec2d4eb1a630ce7073af62f6624d10d12f66a85699a08117a568e698a17a6a8cd0a3345bd06193f39cb53d42f4664389a228a17d6f426d7b34cad19237a674cd08f06f5ecd50479865aa92838cf8f33dd33))
(br 121
(br 144
(k 7 11 0x19d0c315e14263b0e5ecff0b12ee7bad615e2ee7f8688cd41c7bade20e0cd5bd4923e3dd5310747c63b0e3ac26cce9ee2d6674d303e88d264af08f9a63dc5795a31c838e71ee2bc758fa16647c8395abaa8a1963fc3dcbf0b13ac6987f95e15e11269a3e1d673a7616231c31cb519231239cd10769666683b8c70774ecac8af2b437e5ad6751467472433dbf2166256b5253f)
(br 153
(k 7 10 0x14528e0609eea79470c11ee2de378d313119a5fa0e6585688f136698d51a20d35bccb41c1ee34c66a0e262334cea7e5fa9218e18f53cf70db19a9f8ff28418ac486298921c2ba9f863ab62d2574c9a9e8e8568639aa3144c4c16743045a8c50c5674eb10730ce7)
(br 159
(k 9 18 0x932fc2cce71a60d159d910cf93b56c7394961c30ede9c914130e53d6928a192314688b50c52bc2a4858c531c42ccd7b453cae8c90a93b459cd10c91a24c8b333c718bf0a131c6887598a5a82f6a7b0216ab49452b4344cd7141b6398a2862a9e142ae95e09b18a4f8db24430e8598e6a8508990c715d2ccb50eb3b4314d11ab30eb39590c553cc15fc392644d0a8a14253ca4b7a15a1a219a26cd319e2bd7b18f30239d9f0c395a15e838e75142b2568c3b02524b998ef682cc344b50ab26c31ca11a53155d0e718ead8bb98f342a7873ab2608a089d8c0b0663c73a9e29e2d5590639522846087f8af18226cb519a0e7304c5575c50cc9592d418a5786298eae85689b51410e638685452b2459666ab261c617b2cccd1b634c34c504cd2fc3345a95e2f6c0842d4931c605450c90ad17e698db1a24c85f86896636c24ccf18e2bcc10aeb3e216bd8a0a8a0cd42cb998e2ba8e84c962e28335bd12215e5a85a8af574639453556b1bd1d618f1cecfa9e2b6604b50628a95042cead8b32d44eca79a2b48de8eb5242ce5a8cf98a1672d43fcc55a44ec7f96618a2cceb575890474a9284284e715e2e6604c516b4c4344c38c3b0215edcace15e2d6988eb524292564910b50a15745fc5aa92668334d319e36c42c8b15263d9f15b1a5564335495ec30ed6a8a19ab4a3eba8d68a92d661c2646686287d15a548c71416b463cb5b32282b88ed56c2e2b5ab209128ac38c71da6945ed415240f29d1174469661aa5f8af2441023f86698e13b1c44095e10275857922628c90d52643144c98213b1d66288d2a433e66842ccd31ca15759d)
(k 8 15 0x648509aa2341962cc6891a1aa509821071829d8689fe2768e96a11a246246469426682d451c5a9825d4cf15a2ea668679ce15d47ca3907131524d508f98241c0b51c4cf15a1b6608ae9aa578354af08399ece91623e2bd755bc334568a386695e2b581057a0eb987f84f88b15e8385698253ccb10710761c12223d075bca7a9217b5fcba8ad0c394f15eb3b267398e15e2644d8a49865686198234426c579aa11666a0e53c2fc538468d51073346493606d18741c9b08b334ad0cd19d2b4ba95e8f9a616260426430e39c578e25ab8a04c88d1ceae9872ccc58469715e4c104d4ae98233c8d19ace8335ad107525753ac5dc3056916719a2b53104c8ad36cb30cb0cd15e6786a93616b2b44d9a6345073dd45))))
(br 131
(br 159
(k 9 20 0x5d55f162183675bf0b31629d84d8c10ff2c4166182469d63064d93e2be858ab3341cc5f81bcab2bc5cc3d50b31c2e61feb186256928a4988608d264590b1b722bc7aace1ea6397628232a5a4ff2762343d50b312599a202f49111612226d3b2acef1472bc598b98ab1365d83249b2be2ba5a42d6c3926162265910cd57d0b31cd502adb959c0ff27c2a4871222665697634e27c5a8ff0912fc930931765384983897e2c41c4a73ac19d08621da315b2c4ff2ac58c5895e2c6092498ad26cc507d0ce5488713e2bc624913146248d0710c5624b51321fe10e6283795e568568812ec22c22cc50c52bc4897a0911d66283795e5f8769872ba4cc8f9821825885a8c99635749b2cc16637a5d9ea1764d84daea5742b44c8b11361265da8a3042ec34575149514ae92208d24cb514514158cae9472bcd539c4c45e86695e11628a4c56b2ce49846822cad166334d516b2ac578ba8cd2c5470458c92b41ea5697a19a1ea6a94e19a558a28910bd21c991632ba334af162858af8932b20992cc2ccad0c524c564a73d42665986094e75856d410a763cac95d26c24cb398f2bc6554739cd3)
(br 144
(k 7 11 0xc78eb1a62de6585f9ce06891a4c80ba4499ace8368992d42f2688b55d4186c38c32acb59a616b34caf196344ad51433ac7ab20b57042d4d985bccf1a6e0865a3ec49750479a647cad0b50bd7e46f45ab1230e588528529bd624d1193145344ad19a0ad785755e432c6941f4c3b7a2de5ad5d2f4648174619223a2174891626686185d23419a698a996f30cad67549)
(br 135
(k 9 17 0x2de6ad8f2ee73986a0873a66356324eb19aa986584395330d6b0618d59ce99913226ce98326661c30d6f1535a454d755056718f196282a982d4624a913618ad6863d895c54139c69ca9abab1861861aea1d6186c396f0629ce33c44ccb1d630c68aea19e16626c679ce32c166738cf63d635055f065a82ad85bc65abe54c33c0c32b44d996738234b315e1ce32c5e96a6aac61dac095d4f40b4aa65e8469aa2b48b3322de4ccc12eaac8624bf9a2654bc8688af15aa08668d519939c664cb0eb19939ca909b0c335462b5a2f217e629a2b1873858cd5504adb0e17954d812f616658c33226ac48af39cc50cb2d430e2bceb32457cc385798918628d9718717965c59859ac64c9a215e65c3c99a15e2f42acc504695e658bf0932ec19cb31790e25a9aaaea7630218730c2f468ac6de85e4d15742bc262deac6678b795d1a21ab5bcbd98116b5747b8af1c5c505499617a678a9992ce86895a0912a630c4489f14a2b59d1332ba469ed3340fa2b59d0cf067a3e2cd5313e2d626cc333419eb5a6215a33c2b4c315332454ccd5e5755241862ea136568b19522f2609ce65818632cb59824682cc618e25a84d47d5d4cf09f0af1366785d4912ac5d4c3149234568c13342d415e5a8c11c416abcaea16639c8d06591a30c579321665247395a6884c8b509357432d6b08d0af5acd10b58932357135545)
(br 153
(k 9 14 0x1aac7819d59cab326bb8c9a161de5fd6b32c58c2ac618c796b34d673d415a2a4c3b3a33a33ad9ace0bf6746aaee7382dece8b7b226987b99121c499a632d8f1c515932cc786756f644ab1ab169674498c78cd2ce6597e08b3221d65fb1e3bce70c71d663c34c63c93186778e704597a39cbf066b0209f39d8f65c17e33a6990e1ea61adecdaa61a21a2c7844cd50d516a6197a18f1ee5acbd34c1a2618b515b2c65d86a98a1a263815ade8bd624b59a67a84c4bf13e42c2a4459862ac2f4498b7a162acd332c1a66cc5face1166f4624d363c33aad9b361c2fc6f58f58ce75043341eebfbda35619a7bb8a0ab334459aa1de67cd30cb33624c24d6b17f5ccc151c63cdf8d52fa64c668458b79a62d66248f19a11623cd570416a2a41167395a6585699217d624d31451992d4d519a988354c38e764c30ec9b12335790ab09119a1531a6659025e82e9121a6468a295d19a6a86595212216b514de8fa234669622946f469869987334ad67549)
(k 9 19 0x156a484695e0d53349b0cb0b595e1235dcc39366aa7607b9a234c8d0fa2a439cb50b891639c30cb597d07aad7008c78d3a8230dad0c316b3d4c0ae22f22f261a92698bc8d31561a66199a2923dc524d31ce1665244f95e6895a2ce2a61a2cdb862ce5f8b3b1e1363b459c8f91ad48345634ec5746899a2d22c6738499a62e25dd7315d0ed1a468979302cd8344ff2ee39d8764c5dcc78b895d14747c5c4e76946a53b30230edc86591f276166738a39a6cd8ae869a3e62c98ae6d38c08bc8c7ace658668d14ec4c5735acc10a90ed0638a31763dc7d2646083e8da6883e96211234421654ccf13e19e768e70cf18e618e21964c96a196326a99675e4a096b35a14159d7115230c5e54934c6895a09f1625682acad174cd71459c3e84395a62c0d3504ad16a0cb2b4ed1821023b4cd0d5ace68b5a0691f4a90b50619dab3a6a2a6262b5a92ba82f22e6678b3574c10c134c292b58991f40c3902102c9a82699ad0e7524ad16b0458af1f48115d6b45f422458ad6a499ace8c38c396a08915a698b395e0fa63ae21a12764984c93b3422bc2cd735ac3dc598d351d5d15331e3820facead6372bca920913dc638af0bb1f4d135545)))))
(k 9 17 0xb519a1a2314724628d119a1a25aabe0fec285aaba87847d630cd3dc50439d8f2de879775242d4ca8d14d4a98d1847cbbab623e3dd6f0a9af2b3b365cc68d6903351f54c1312b5a12d233d67089166688a9505450b50eb1da344bca8a0ad6b56951c2c63dc98a8a2c629c8f83fd2331c1fea2ace19e7ba420bf8cd2ccf718e3bd330ab19230c30c0a35dc579ee30d4903eace5dc46a8a67847ca099e2b5850cf56c2ba58d492769185257518e38218ea4a8a216b1a628787f8c728e3bc2d55d1a22babda764f4b195915d54ca79473dc3126d826ccf0d128a5d8db1667f8559de1de1b66382bd2318e67a161ee19a5e93b34d3f1470f74fc28e5e9fe142778cb4cc2b224d3f2c60cd54c65a664d46048fa9e10e3dd3b0a90cf4d4658468b3b025cd7108f3454543cc15ac1368e89199a0bd33461cb48cd66426cb490b2d434448d4f30ede831d870b548cb98b9ad2aea7e24615d39c9190b1b69fac60db3dc334989de51c1de6da7e9982ece718e2c62ecb318736c182b99de44d45061b1a574634a795d2bc5a866861abe2baac95329e1ce9da160a70af2cc499ce0af16a28cb333c33c1e4b315d2bccb1131866891a0db1569f8b48bcab298829c4999a186519120bd30c57982778a994f13f574c543c282342aea1e51c3424c4688b4b0ed6a8a1233dc3dd635242d46e46e4ad6142b5410599ce688688b390f2b6cab3216aa48224664b514933a48877942668b391f2e62851d5753f5d418ea385dc2bc66a46ae8cf3dc4cc8f8d312319334cc70a705fb32334ae9224cc524b50f51855d4ae88f8a1334574af17a524c742c1564d84d89116a31c33c6399a9185597336c334ae9a67ba7e1714fc898c39de3dd4506797715e27e63aba5c42ba9f97a19653c9f9456e41269f8af2c654c3454563c1de1822ec678ab31c64cdb4fd1f13327eb9853cb185dcaf574f74ed0f5acd5)))))))
(br 154
(br 174
(br 117
(k 9 15 0x28caf2c69c8cb0cb37a33a13624c59b166998715e8397a3165142355909293629d811451071ce55d59254234a295908d6044a91e3a44944a8bd2ccc118113907d09323d2533c494ab9c615f31c31caf13e2f4e904d1632e656c7d08f1323041f4717042bcaf8618e743c5bd5b2cc749965a82cd0f276159254a2aae1da658362ba9762d430ca90cb22c7d19d107041c896747d2ae6195e15341cbd15715341c132ce98b2eebab020fa3a4ba83ea4a1593041f5750a38fa57a0e4f9920e0b4215e5d45dc4e4e720439c5e8da15e2885e992d4857857b564ec2cc33ca31372bd9d19233a54b7a3e8388cf107324254c1071235810af2e23ca182ceb0230e2bc24a46b02e08879024989b14631222c5397a102578658e71392bc8d3022a5bd08397a20e3cc22c932cc41c598f325434cba9392e629e6594e1e62cc32d632bc43c7f8b1a9e51ca36a4690495773025d4e72ae1ce4dcab9e61770672eac58c5b025ec19d7339c55c9c95e8384989c97a2bc34d5728c33ce9244272458648b334cb18488b55d4674c1564c5)
(k 9 15 0xbb9390a10c96749c99e192748b309533a12a2aecea163dcc104f95b55c7386999e1827b9e618208d304cb15b34c5aa0e1d23bc9b8699ce1de39d570c941c55c9c8b30e741d0f0d10db30417ac09a629e659073dc0b339c2ccdb4e42cce90b33cc116688bb41c914ec2cc2cc50a7203896a679e62e63cd392d45489941c20e5a9d208d2a59d0a10f332c739820d33a41a69c99e19e39d251811250996546858155d2301f4b533c33cc519279819ea28e7234495813054f12328a2ee62453d0b33c73ac616a34428cc91a627259827c599733441f4cb0b39e618ab99ce8383bc7ba723cc3bc1f4cb41d2305eb025141a46591a60a7657860831cc3a7232a5655748c2ae449231660628bd55d3933c53c9d8bdaae19ea29822ee12355c28aab95e58ccf32d0b14f26e798488a11662d4609ce0db2f4598c51e527a6745cc59d9d19555c53a4631439cb332c2c6514cb33c2aea7a4a87834ce70a15d439cc1023450b9a60aae18a1f41333048b234116608d32f464b3a0388e91f4b503e9a24c83e9420fa548316d0971194b99820d33059d5142ec196578bb0a318268aae1731870a32bd973445cccb19287a76839860c091f3ccb518118a928628c741c30c58cc507396a599d20b331c990458448fa2341349e88d03dce71447d2cc11e28ccf0b320e7388d2044f4749325a9960cf49433c4699641ca90f31a9122928d584cb0e0fa5797541cd115b19e2465189c9962722726596613322c638af41cbd0146c49717347354519422c46ab2254564564bd07bab252c9991a19e2ee2ea8ace83945eb3a2558106931423525304ff))
(br 158
(k 7 12 0x2e2748f324a6341867f8b50c350c7992509924a634494cb3d57d302196539ea838ce86993298821d31304304eb304698f519e23cc11ce5dceb16a92b020d28fa1d64ab2a1e64ed811a51a22c4264bd3d57d030cd32624c813e469863b4c11a22d55955c30c1d249557182678aba6e39c7bac61d65642fa16ac09960eb3b467559262634c155c0d496abe8cb58c1b6ab85a8c158d814950f)
(br 118
(k 8 16 0x10721e1fea595718224a32c60ac62662c6de8ceb2a75855d0f1ce2b662cb183eb2a15215221ede8fa0afa0e73957244c50b50e721e62b5275832ccea967faea2ea1964c54b61453c6755705ccc5aae54ceb15358d7507f85ab0abaa96c087f8c09892ea798a597517555ccb0c91523fc3ad572ea1d687a0ea486d8d30bd19d1364e4c10284cf30c75aae0c13ac9943c19d3050f5d40cb1329991633a33ab7827c32c990cb2858d55cc1061a1eba826c4c8ce96660848aea1825ea7283ab22e20734c3194a1304ca99100d24d94347cab9672e2da982468c916a2441823493218d304838634c122ca156441c1e65acabb6a60b0215208f9321ce18e8f9523eb9a284648388991965a8c15d545)
(br 94
(k 9 17 0x1f5a91a9674c330eaf96b0ff58cab8678c294aa784c8d5963177695391a53042c6608e90e68cf96330d850fa9cb7a2d6c086084c4c158c9985dd4b2c6a1834d33133305070f50bba9e4cc4c4cdad613258c58c8f43c2956730448986da872b221071a65fc990d35dcb1858cc3068aee528508a55bc30c36ca55ac5ad8f305cd55c6ac5fcb78678bb96716673b0a608a796b3dc4cca78991072ce619a69c852d8512a1ca4c93308f8e7614b53a58d07b8d31caab98116f2ae065ade3950f5acc30b798109963434c3eb7a839ab1073dc02ab9a3485d284388950d3234c11ca99b3aac8989332861966046057d55c0c3b12deaee6042dece981564be83ad6f312878c48ceb02aba0e0beaaed285f5771074cdbd3a54905199d52c296ac8a5304b18609335ac5bc18e28c60a66aca0e18718e30d4b133564b19d2083b4a175cd1d2186ce8e69820eb2941c1294295cd3054f0a50a5735631b5604186345893d58d55d71)
(k 9 18 0x395572d64cc3ac3d557182b8830557133525812720749867280e23b88b13e3941ce99966619821336f46f5393155905fd0707fae65dcb7a6660434c30ccf5acc10cb2c5450ec9a23a43a4b50cf0e92bc10f19e65a9e14a58d5730c6f4ca9d60c30cf2c5253d43a5595c433265a720c314ab18878a5142a784e44ed6b16b39aab98619eabaae4d9396d433ca10d325443d8553c32cb50878eb32d3313336a27614adaaae68ab2608658aba4a047aae7594b2b260b020cb1a24c99d018619699b72265591b11a45ad816d4196b887f830ca799e65942316dcb9a26615933c69ad6ce830d71344c106099e34d395158d14531ad691a262053c9296a345e555c3ad332c6d29b10c49313625ab0210724a87818e5a9d262492a9658dbd07f8518cf3ac32c3ad256f461d31292262cea9621ee683226e4675c9191784295cd654eb55d750a7b125d4a18ab9d27281627f9070cb276738eb07fb52678a557c16a395a937ab38394639fe39d6305296aab831e6796218e52858ccf1d65a8e553d39019e684cb734a90e90eb38c20e20e9c98608b42ce90de9d2a78749395accf19d35a0b36a4a4b7a58c2c69cb9a659620b318e838638cf3cc30c798eb1c639ce916b2e26a4448e926265826832c7120e4c5cd6c41a9794894e4b506e5750a4aea4c5cd32cce86791f3a44c9920d2054a0ee68645cd7c57534545039cc53cc64c4a96b14952cab9d2095514c4a0e0c90b1254e6a8a1cd515576c428c31c679d23946a4678c29865a858dbd19e6281ca618fa314614b5295390e30d33a45a8e6981394649321421ce4ecb1b5237a4eca51ed605251b57d)))))
(br 174
(br 98
(br 102
(k 8 18 0x19e2ae2665084fa761e50708394251855899a0e1164f87914265822c67819c4fc7f2cc5089f9564083ac812759d09b156274508f27983ac67840823e769024fa0e20e50848946ce82059d32c798920f21fe3ac810cb0c33ac3fd3f46c244cf0cb19e51855d47057aee4fc9f18654c13e578bc9422ae61a6e8384997f2cc4f89f9561560fe41c9f1dc810f21d64e85249f1860d4912a6292344a315e20e5082d421cc593e26c579021d13022287d244cf3cd7513f1460758ee618cf1e6ab8878798c341c77a761071564090f1de6588387999e204af061cef2b66183f95b33c5ccab285390508af3cc23481016a2ac518af3fcf32349315715e2a6508116508b22048d33c58ca793b0a127632d231fe61853ca1079aee4093b0913fc9f4943bc2ac508519fe3bc5791a10b0792348b33c1161e63bc6d11a5087527c12628441c8f8ef22c5d274c1)
(br 117
(br 172
(k 8 12 0x2ae2728393729620e46c284cb1bc26c6791a31d390c319e74867982df8ba9cd11a11a11a67a7211a33ce9137157694bfb7a2359708d57c2ae5184694e67b3a13941cab8ba9574dca59861a91a422c4699e60b361da1a65e85189d30c508274ef1fe65852432ce927430d9d32429c2f44a94630ccf5dc6cc0cdb7ace9735bd0717e1394dccb8d9aae6785189d3bd5317508d30423cce8509829c84d88b14e2725097513a304469962ea6749f87f8c111ecb8bf96957c4e57b41ce7)
(br 202
(k 8 13 0x2042a43a4811f41749d0a927e5cd390e72a4c093b3b44e47d0c3274690712725084e53b1391222ea17f205391d93cc6939c2ea9f93b0bb9da9cae61e60d265939285a90349da1f417743d7505d4e7186ec98955ccb15728c33c7f94746c3242bccf18674a9227204edbd7046f5e101e996eca7234848c768d2c48679d22724891a0e72cc20e7392a0839ce409da12a1da54c9b15e6485385392a19e236769522bc710810c33249d0e713a50824ce70b346d3f41ca914e28c39c6792a196254a13b424c174e7274690248aa0d40e73b22a9da3485107a48839c49ad22d2678b49922721ce9f879a921e69db7a15e4fc498bb99e30c30cc96847d0711bb1072cc9193713a34855ca716628c910b33a4244a11231d21c4af2359d)
(br 212
(k 9 15 0x2549317a12a648a391a15e24c272174cf186508658658e23a4bd0bd18639c9d15309d39c4fca392660883853879a0e7387999e1ce17a675a132c4d88b1422d45d9ce33c5789217a136679d240841c6190e3bc5dccf0712bcc915424c296518c72f414622cbd30c46826c674a733c46865845a0e5e8ba8a713a5fc838684cb4e44fc5794f3cc2d45791e7386384d99e7490213a09d41c77aa633c1dca997607723c4d95e13a619923e88d9071d23cc23c29c4794704510279a3628e51857a4a1472bce933c46823cbfa7228e5fca788f494624d189b0ed5dcd09471a13cd0739c910931fe31c1fe8d8bea7248cbd1071462fc32ca71e6196639da0af13a29c41c7f8ef5dccb1e61dea59862ee0af2e6bbb4a31c31cbb857865aeed290e10e31c9b0d2a8e21ca305dd73196f398129c5f4604a794e2fa48caf18e51dbb04aaee2ee4d84a88728c63ac66789c84ea9e09d28eba89294e28453d3909d5fccb13b266163624afa7e2fe9c837a8e838494baa8e6ccf308d08b284c139c69)
(k 9 16 0xbe999312332ab9490afad22d2c487f88db6648d7f306146bd8768ff246bbb3a3321fe2359d3a410726ecd926126c486588d3b432c32d071d25e8bb8a927e55c9bb12137624ff0d3292be8ed28e34829c691162bc508c12344dca3aa614628e8d84dd893665ecba9e615e7492267828424cc132c1a421c9108d3052518932e5ec2fecb8bf937624bd8de2764dca3aee05d4fc9b41c182468578a3afe3066253f24c33a48b4219ebe9e6738f299d1e62d220ece87991b715531d25d4c96043b43689d1071d25e8768bb98611b2f4a4876b026785eaa6488489390c395b1da0756259d2442ea0e122798cb182738674342ce8e23a43a5892448d0658f33123b865ad21261929d88397aa98196d9aa652454d8933c1526585dd8952427256ca304932c458e92f441c87a766183bcce8b21462d45799e2448d0f324a23c674494ce97523c29c578493cc2bc47a7216626c5389d32c8105d1960ba5d4f32a4e71f44cc53d3913f09b9472a424c6d0fa6788d1dac08e08a3a362fa7486594b6249c97a14b1fe19e9f937624625531896044fc6397726e17743c9ba96b8b3a2fe1264db125fd3f28e32c478f304993a0cf51c8b17d205251822ee58d3939c5a41fe738beaeec4879b029d85dce92362de5d4c09773cd491a5bd))))
(br 127
(k 8 15 0x879664fc2f4a48da5d8479663a4524c346c4ec74a4a08f9a2a08578b351c176688c74fc166624d14ed0714609331c24411a3f966292639a227e579e613e2960d2b993b344c11630bba8e31c46ced2cc838bb94b0d2609961760d25985991e2c6234c988f2fe1862ec13e8784e91e244b356c166999820c98b52cc8d4fce905984d8b360c68d734fc1769fac65ec2f2bb8cb8bc9415dcab14130c5ec505772ed3304da7e57a0e0e9274ba96320e52c0fe4e982659ce0f258c3cc928cb146548549070a588d28ca0a8e0a30a31f4a912a26d7712529d1b09324a14e4dca343c32c47cab186196518932d406946c9308d28cc10b320e30424cf3146638204de828c8d2f44a8d26543a45eca38b546c838a487491a658a58a38d25186253f4947d09291a1e44ab0257823e0ed1dd772cc538bb98623c4da360af2cc51c9341c2f68d9462963125cd3f3cc3cc234af28e53d25244cf)
(k 9 16 0x798799ce34c2962041f57d07d324a39e658c3cca3946678bf8cb1670e2292698a49aa7992548c2ae9198219e10f32ce70d5aa65cc342d496b505070658cf065aee9c9de46c798798ef55c6641dab9a722f29b8698659571a69c8ab9334dd9d41c157674679672fe2cd390b35d4244e939d591231233bc5f4e70a314b22cb185e95734c494699ce17f2ae8595e3cc5e4a4a3667a9e618618d30ef4fc3a43a430c5da72369ce32c0ee13e69a7e0488da9f8a315e5f9e624a3542ae8799615e79a461e62f6272699631254fce723e1ce0be936244479ce28d391aa879660d0b12798ab0739221da26d0f2cc43ccb0bd9832c6738b1893244bb1460b99572f6799aa09b2fa2ccb18de16326c378be87f3cc8128e738d115732caf0bb16b0d52ec2ed7307d5e4794beb062f21aaaf98724c654578a365d0f06aa1eb181a48d19521e32a3ccaf1f43322bd9d39a489590d128d5730d070d30d32fc1de39cc091a579829d89c8739d228e34c1e64994f28e6382549f1161da4f8ed4cc6390e2b2558af9472a65fc9305092629c51c4cc9d27c768458ce97f285591a42ac1a49f11e469ce28e579820ab86939cac982b4834d470f32fc28e2fcc71a60c1234b495e4cce70a718e08f4e42b6458d095b1bce909313a6a9ce879661a21160d213a3ea1e29631caf09b94f31cf33542aea39a6918b9827c57986ab8608af4ec21c9f09f1a4af8a0afe658bf0a919627651986186489da3a44e42bcab0ab2f45043a53727cc70910af18e9b865aa65645acaca66196a385f848c9f17e878af4ecd50ab282272564bd15709115e5ea8e698cf9470beb3ebb89b9472fc306a08adaee1da32ebea76126a9a1e0954ec9997f5ec43d6310f06f5ecaf061a1e0f31bc4d89313b5f4a395e32d5715f34ce741d13))))
(br 119
(br 116
(k 8 13 0x558a31a639c872743fc9f0679d614b32cff23433c1bc9f11a4a820e55d590a115eb58ff234c330430e1b64e8c7182758468950fa7f8c38469826182ad3f024c5189b3acdb2751d031c933ac838c11865797a034c9d28a30a8e9125f8ab97730c5e8af04cca130c5784a82bc7d2854541c2ac2849b17a24424431cba88b29650986679aa024d0718127e4c9763e8514932ae4ec47c9d95613e6092a0eb27e3e8892bc13e24ceb1773fc2242ac4da0e27ea78eb2bc4cc2fd5747427c4989b10ea993a13609b2ed3f13327a0eb21d53274254c11730eb24caf2f4c9)
(br 146
(k 8 15 0x3029d8cf09d8d4b02479960264af3ac4fc45a76ce832ceb276549920c34ecdb0ff39c648d61643e847413e2bceb1f4c932c3021a53b0aba3a6491e07d3246188e9a6069304db2a49d1a909113b2ae47b166884d8c117e30c09d11a4da762764889d8fa0ab23c26c7d14630d772bc27444a3a6a84686909d19628c678c715e1f44749b1862f655d3b0c3244d528419224c3544994e28c5faae09f23c5fa7611e2765e4478ee6084e8c132c0bb89b1f48d11e3c8bb9920fa13e4691211a6095e10e0c11464699e15e6d84ccc104698232d2327c1768e93b17e4985ac5ad3b304bb8ab9775c4c3284cd)
(br 131
(br 188
(k 7 12 0x2844689d30460471559264c484ecc08aa13a1333044e97aac87f8d15142f4cd7344d13b1864e8bd0eb2ae9dab23fc275810ac91a668608a9514061a6e266a999aac8334a99969d846a8a17530ca2866aee1169d8af354a16741922a651cbd6043246a899982acb0a1762bc09f2a4eb32c638cf0ff0ff6c44ecaf3125d4d11490c31572bd3b0a998ea29aa19d2345e835445ab25d42f45d28e508c93347d)
(k 9 16 0xa299e3545ccf299a1aa4a81aa9d8c31d62faa2866b02ad9970cd1aa2b248c63982b9b9a2b2c2830c75aae0af34464a761aaa4864b022660fa9d89db52604bd14905e9824e55b334c286081f4d527266815e3e9aa3345ccc14ec2e63e8cd514c2942e085dcac86aa8a1265dd3b32ee6862448cc15fde504a98233c6a85e99ad48618515cd1456ac39da90cd6057f30cbd704548af176142704c70f73821fe639569d9451a17144ec990ab4e46a975735730af1521fe3ac9d97a9e8fa1963625d4c91891775d4d119a28a6a8ba9e528549075ab2c289e873b0a1a62ee648cd6043269eaae0579aa9ea761b11fca28688cf6246a9870bb09b64c699560cd61c55aeaa491ed78488c106a8bd26d591593ac564c90c93fc524234bd0bd29c5788933415eb5864af618626ccd4ec13e24c26e4c98654cc919e0cf13e5d8a70c32bc5e85d992668618618bd5642f4cd15e0ab26c32c4d8932bd3b3547d0608bd192618af01f4c3324eb0cf3fc2ee6486a9869d861830c912f430d3b046aee3fcaf3348f0c11595149d85cc8b08b13311631d5930c5ac609a1514514af35417aac8933ac524a293b02e93e0a31f4bd1bd2ea304c311aac852461aee1869c857a769199a50b3a1fe312515ab2e63aa795811530c3182f2a761d62b2648c30e73fd850ff1a61fe2bc608bd344304cd0c13243ad857040913347f8699d65e8668d52845dcaf0cc98d1645049caeeb989994515e3fce70baab20c3684b597d514186325773ad5703dd772bc4d85597e19743c65c8b35661866861982324bb4edcd061ab226e4ecc91ce2b2514cf055a760bd564ab84e88b2f69d9861425145147d2bcd504ccc3176186235590c348ca1192142ab84885089b1f44697a2463fc515772bccd6758b))
(k 9 17 0xd31863027f89d8eb55c55cbc88f23e2ae5097f56430c2164a84d91a30d575142844699d08f23e19d21c46942b599a19a39aabaea29233433c44a3a11d36c36ccd11d2ac66a7e126678c114f48c9b043daf5cca4986bf85fc66a3e2f430d490c12465793b23c524564cd048c9b18614e6d99a13f2ac578c35157f276ce8614b48c114756c3dc87aee29e91afe5186691d048d4f2bc23e538518db2f448caf0cf1124999a19e8eafe4ed930a4a9e23a6193b624334564a2a9233a5648e97a0bb986305450a10a117a3e99a1428e8af5cc5dc28d1d47c22c5e89186989b5dcc6891ad2578698892fc5dcc31829dad617e2bc498539a617e448ce8ceab661826c46a8a33a669820c729c4986998623a11a6687d0890a12343e9865199eab9aa0eb2643fc7595228428e7593a28e60851c9f186668608e56145fc334bfaee17e1a65591211a5d4cf3545d42f2a79751d63eb1230a30a6085cd7724633c7d060b9a39a9d93d0ff6148f18524633c60a3e19a2fe5bc8723e0cd3dd770ff31d9d5ac27c2bc4e9922f427c6481f4ce93d27c6a84d9ce4485f875aea61aee0cd2243ad9d5a46246244ec668d0a8ace866bca33a9e912ad827d450db334c1026ca9142305450c353c28d1d1d667aae6581ac26453c7598e1ee678fa08d62c4c87d1a428c3424cb3aac826c61ca362c28c7d2442463dc7d13a658ce89f8698f748d3b1fe478619591d65097a33a1776748905e8c6382438759232b649826cbb8fa2b2ce91a508508518a1224cb05097a0a1244c323ccd1850478a15dccd1c153c6bd45061b822eee6a762ae5cc2fc61a766158b095246bc8335232bcd50cb06395730c9d861a8a2b22ac9b0870ba668bb8ceab232c9da465084d8ac97a2bc7393b1ac67430c48d774ec758ff28a3348f30539))))
(br 133
(br 131
(k 8 13 0x5cc3a4ad9795243445cc9306091a2755719618e304a1564c302fa67aee33aaca722b2182ab8af4dc6053f33427cacaf22fe598950af08b4cc7d344748b585f949564bf8564bb1232bc5dc23c57b2a564c755cd50a4ad60a95255715e2fa5e9a626e66834cbd1ce9ca263422d461c5ccd09266a8ce99a0d367426c284cd3044f430445860ae6ce9aa16326c9556434c2ec3e91a4ab3a578a11965242bc31d9f5ccd50d330252434d571575ccb199eb5873462c285794e47496a25454afaa282f2b18c92bc30c6597618606f30caf1ce2be65aae1ce3066a8cd4fd3b)
(k 9 15 0x10f52405ea7e638af3045dd0f0db47c2ee304b3a8a1426699eb58678bb85799e48d9d1cd27a674674891c45155b089a9256c9db125d414e8986595e2b23828e94531c39c2266d8c331ca10930db51469a3e1452bc514ac98623a2e6a293613629ccd33cc1028a8f8a170cba98210f1ce47ccb2eabb83055929e9186089f1cead932ab82cce76ad3f0c3524b991f066a7eba82feac99a44ca293b67414948d4f2264ec16a9fa3ac485dd73057ae69b831d454fc4fd490639874fd1f5ac6244fc684a1654ad9791950d0989714eaaf24a8678c48a228a4fda10cf56c334ac8bcb42918284cf15e39c63982e682bc564cf62c30d674f4196508c30a133c19a514cf06698e9f867a3e39c9b0608cf5145149f99a44ca70c119a51448d3f19e57b3aab9aa2ae2fc1b64d8b343c26644cab98256c5fcb312221e4d9ce08f89b64d450514bb17a4d8508bd30d5733c1ce4dca799e28a17a325770cf6855730a2cc604a28a292a6095e19e36c1827385e99e16617a55b0a13a5fa3a2764882cccf1b619e718d32bd3f3a40c32cd770c338c2f4579b617e2bd3f02bcc12b26d85199a9b86694515e1aa2b2ab86097a2bc55c6a99a9b93f31c0a133aab9860b99aa2e660aaea285786989b186aba9e2e655c518acb3a0f22344489b304cd33c29ea28a28b18d308923d4f2bc182a79571a61826386095e2cd1339d390d313931c1a263855c9f1332fce713b0d355d4f0a72ae8f88f95e6089b88f8af5bcb313729e17b53caf2de0c31452e65784e4af335cf0cb14626dab1375d4254d355ccf1a11823241aa5784d9522d455c57982a28698cf18918918eb3975049b56bf9ce0c75fcc295e16ac08284c719eaba3a126142ab85f8c193e8f8a795e6684f8c39772fc598cb99d2bd3b4fcf3))
(br 105
(k 9 16 0x56cdb15b2ce79857ade0b3ab679a765dc68c62d57177304ba91e898609e61e6304749d62ee59a8e2ae3ccbb813e47a36a38609d227eb3a9e0cb44ca489195e157254eb0ab9823ac57a9e091aae51d130cb2727597a23a12a758bd4fcc7015e55c9511a2a51d1590af53c67451aee66a36053a8e8d88f038d1b2f46684d99214e136c084a91e60aae11a9284a9d2758498a49525cc2542ce4a98233429cbe9672a5570952bcf333c2a45e8244cf166224d50478a72b2475571666081e4b30b32644489108b12a22659865889aae10e4793a30cc13a42cc4fc991963044e8d54e429c688749822a4f308e99629c28e8e96623a29c51cb31361665794f35451cd1494e703548f15212323cbd177304305794ec4954f12513a2ac4945d8469562f49b14e32c32cb33340cf55c9d98523c39c598bd1961b651c9da9e2eeb99821aa30433453cab98227e5e93618224cbf09b08f55c9299e2cd8b2f28e9ee0d78e9524b9826c5f97a5243448d0bd17e4eab26182549918623427e609262ee2b2af97a17abe85bd531866485dcbd0e72ee2f4c1192a39d617a1495bc5bd6b16f196a38af2ac5ac5782fcbd564c30af39c32cab86a95e9182f547186afa2618239a6a8a908d2bc5247389316b2a4234af1a24aa8a39a192182205cd2f4354af2924942cc22d492461492442925991aac830c5911a5e8558f32ee408c9674cd41c624798918cf3542340db304bbaae0a7254688609aa0da548c93cc2550726d450c1027cf71523249b0c12fcf315e9d82745586daae26cc119617955cd50688c293632c5398218226cbf15e798748cb09d3557547433a2fcba9e62ea83854c9d2ee13a4f84f91233a4698212214e5dc23559674d53351f)
(br 175
(br 77
(k 8 13 0x15e2ae8f8c736ccf16634436cc919a2ec55c679861d2638d48bb99abb8c315e27c638a748c6799687855cbd0b196633d390d14942cc31c678bb5646d9aa1521162ee878499764496932c302475a74fce70c705a9824fd750cf10f18e59831d4b3042cd3f3a431c6d82ccdb23c678e90c730448ccb4e4234b9867b0227e7393b1969285f8c30439825a4cb1922e62e629d7733d1b3fc1b65e831c6791d55c33ca119a608bc8a49791491f49eaae2ae43d9d05e9421f466a7265864887aae1826d822c8733c55cc73a41833fccb1412c654ccf0873251b3ac3fc1da4c89d1425d9631633ac458a4a365e88f9826585e8cb30c2cc499531fe1d26193b32446c5642ec9eaae6196315927e9d9aa01f44897ab18a918261981055cc130cb18d5564cf02ed5730c30c67a720ed2c69caa60bb30d3b09f4fc33c2e8675873554933507)
(br 84
(k 7 13 0x7f876a36c48990cf20ece9251130cf2eec4bca19ec28bb891226cea36226ba87f8e718632c64858cff33d0718212292ba21961d60c136d1355c18552ccb5d433c4fca3966678c49b632cff0c144c5dc679d68d865851ccb0cb674eb0b31966482554933d0724ac0832c18275aaef286096b0eb46d8513f4951d)
(br 63
(k 9 17 0x2bd1f0c33fc474e71d61b612329cc317e1fe30c6789d85793b334e31d618633ce723c33c33ccd2843fcc14e430c4c8619ce33c6d8598599a27fa4a2ae3345e8e519a878c71fe918cf1332cc23a7398210f2cc9187f99e3053904e824d1d304e719a19a878ff4942f4609d617919e4941824e8cf16ac2a96027c9d39c7f98233467939674a99410eb246a3aea658564bb82f5591826798618d19ec0867aee75851ceb4740a136c68a1e8986885e9b616667829cbd292618b38cbb66166675131415cccb3fd1b01f4619762bcc909d9925985f93a14736c618254ff1866786588730e4dca38c73ac5dc1fe598c2a3ad386493e9f97a0649fe59863a7e5a8578a39d61b627cb30ff1b6898468479262cc4f9860c93fc6386589339c6785e9868e9827485dccb0872cc9d85e8599262e631ccb0952462cc18e9fae65d9fe1662a6638648598a1304cb19d17713e59953334eb08d8599a2071274bd32c344bb17e304674cd44d07)
(br 70
(k 8 13 0x5dc27c9d86698129cb31672ae27c3b86655930253ca70bb957354af48c2844597a3045a99606a9226194e13b43c659660fa21c4946a9865d85085249d93e658a70cb2cccd41c0ee598a70af11e29ccd02650714946c929766885a93a2cc334a746c3445a8c12ec2cd0f15e659fe0c341c0b522c5e94721ccb0c10a3a0e6693e11666432ccd29c304af3ac0c31c46586599d55c32c990cd186928e943ce30b31ca3045e8728c113e2cc41c5a8e543c305a130a998ac98543cb490722c1fe4397616a2cc5086097a759961961666088793f41cd10cb16608b2cc609262ec579aa738458d494221eac8ac9820c1284bb0e913946c2cc50ac648850b3a5dcb1a0e23c30cc11c666832c73ac65788d8c353c304ab8a3a368e841c9114e1222bc41c748cb22cbd08f33423e5cd1b20e49424c579965a8658bb304ff0cb27216a29cce8a119a28e60a3615e1863524989f304e93accf)
(k 9 15 0x6d8e3087a466186589198627e6d9fe0ff2546199e30e18e7fa0e21e17a7fb3a27629e4ece30db2cc15ea799e18730d070b516616641cbd3fc910db0cb0d52bd230cb41c36c30cd524460a2604f9b61c66795e1c631a6da260609b632c690a4966bb9fe1922366787498e08b2f45a99619246c65b3a08db82714ce94212627c9d067aa627cc292a609d6c086d829263a0e3164ecbd89143cc3071a7657848caf19615e7188d99ea7922609b61665388d97e31d3f246304bb85985992a22ccf2bc1a2c492615e2f429643cbd2745a99616aa085e97311b5240cf52cbd17727460b3a619fe0659fe0bd634db1a259833a659666a822c579969186d98212a18687a0e89838cbf18615e2d4cf09d16a1f4cb10731c5fc4fcd58c74e458ccb07d18e83883871aee8d97a16620e5a8c71752365799275b520bf1d632cbd19e0db274c10c131c18236d130919730a724ccf0cb41c639d64f8758cf0b331c19e8d9c616a3043045a89d3accb5dc14e2d4839962265f8c719e6a8525850d231a2c6d99ab4f4768c10ff04e966878489d617a67832c9d30463b3a61ab21a21660b346c6595e6787f98617e1852f45a99e32ce309d0cf46c126614cf304255570cf147614cb3ad1d)))))
(br 189
(br 77
(k 9 14 0x2461820a333d2355ceb06695e33c1526788f94e06f2e6679232bc33cbf55cf30e90a719e658659d6878a48b323e15e798a0a36388759232649c92514f23e1acc129c3045a8368fabf97a5ac518cb0cb4e49298e0cf4e492a6e7f85d43942a57533c5d4eb0b50cf2f53932c1a265a4a3cc0c333cbd166748678932b223e599aa7384c9662ccd1304659fe0d13fc931aa2363549f0b59aa558ab9ce166354f312513b0cd2bcd50d53cd230bba3628232d6b0508bd32d57051ab2336498a2ad648cd51233042a4609e60a133a6a99a679ee17d56c56d9d1da6585e99e2ae6487695b5dd9d3345dcd5524674cb19e28a6a8c919d3342ea46ccf30d495ac186a4832eb5a9248ccf1ceb18638cb19a33a35ea49aa9985e8cf0cf32c66c694c5aeeab867857ac673a7218e1aa618b199e16333caf19619e354e70eb3243423257715966c6fd6b55d3d063a4619a618b199e15e7f8e74dc11628c7b97a35432c7395e13e32cbb0b59aa5f86a98221e6185649f0fe1aa5f8af33430cc94ed07)
(br 70
(k 9 17 0xa71d238c46c72a1e39c839861fe3dc13e5d8458a730d0711f20e3dc3fcc33cc41c798c31ee6082acab98209922c2ccc141c166609e6739a21392cc578688ce87f91f1ee7996620e3dcab17427c3fd3924a2bca30929373fc799071ee28468982668334b30b311624614e57837ad614e6155930c5da0e15e2cc15930a24d0f2cc2cc4995e899ce19a7b9aa29e1ce878bbaae51c43ca723e3dc39c46c929a23a4ff0e51d25780fe7f8a5a8e4f847c7f2263fc116a7a6655c3fcbb39c1a27f9ee1fe579821673fc5387fa8e23e3fce711f2bc0fe7f8e73dc3fc2fe8993939c39cc31774ed0f2cc27c55d4f21e29c5782bccd90f5dc7394b3fc16673a8e758d287faee5649d96b0acaee5ad690c315727c7f8668ff51c2ac73a3ef385589f09f28427d1f0a4bca494c29fe308ac99b1492727f8cda8e0feb5afe3423429d88128e166b595e839960e9312bc8d48d527229e748c1195764af1791d27589c88d9071ad32a9c8c09e6e08838f3272c48e08d699a35253caf3541bd6a4bd3a46f435a509aa6249c879b4abc8fa0d51d257a921e62361fe79b1206bd492f259ca794b3fd8932c47ccd28e3cc499232b250830ca11e63b8d49120ca6889530428417ad98ff2bc142a398274bca20e15e29251d1b1c428d390bd1523125099616a4e4f30bd20e748196349fe1426189b9471968e8658c3142ac8a39d660828cb195e564d561430443c3a4e72ae61838939196304304e93ad3d073937246758cd1071e6b58378519d628a6196b081334236668c13b5771370bd1672a4cb0a497a598a70b3334ff674cf)
(k 8 13 0x7584755733c44ce7019e4896ac289d0d119e32439c8e9822bc950d11c62ea678739863247d0c1674f30d11e61474754133a28c28d493fc24c618af23a7999e0931e6264c338c29c33d5728e758618cd99e4f4c146c0a351cff15e33aa2815e27c7d1a41f457986688678ff0cf186a298e3247584589515e33c609ce838718d14941fe2bc618509853ac9d0ff0ce9fec0851c498a3af2c09d65e813a60b0a8e8de98149420e618eb4f427c30c64830cc927ceb14f0af5142e2459fe3accf0beb125d4e70e720e2f2758a29412965d4cf27a14533c8f8ff1ce5059d684704bc8cd941276ce8cead619d22ca08ce8e2e29890eb495690cf2ea494ce83798627c891f4cb)))
(br 196
(br 84
(k 9 17 0x3ad571ce6151d044c73aaee6867b3ac083ac3fc690b54744d8910fa2bccf09d8c2a3a4e8759da1f4db0cf30c0f72cd490b344c4fcab89fa3e8e830c7d4ecd13cc166798524d13fc758b58f717e7184fc47cb33fc2cd1329e4741325f9d66d86045f8aba3a6d8d130423e538a49ee55c3fd9509f94b3fd810ff17952d7714b58c52452d8114b55c8f83cd4b2bc55c7bb5e2ac5fa9e3024fc1e6a5aae8e99e8d89d85d91f1262bc9d9fe2922bc4998614914958cff33c7585f47f85987d44cd11820de5f4498ff30ce741c24258c3fc9d9496043fc3051f0ff0e752ca094f6f5cd19427653ca5b7a1af6f45dc33d0748c55cdb083a4636c4cb825dd492b658ca79412767fbca0dea927f8a48b31ce41d130a4b7a75855ccf1bd3ad4f7343fc2f5a111308d17a7f83fd493aca994f0f34edbd5e47d08d2924ec3fceb059d4b2767f8394b344c55ceb60444c6787f9d63eb3a13a1574ec43c2c6a49fe36de51f444d9d6541ce3fc7d0aba9647ca0b9a5e51d08d0a798617a7f8eb32a34847d4b4758532c19ec099d0d14ed25)
(k 9 18 0x1820e53024743947d1d25a87693e034a3e838bc9d61fe1321a5071f4bd0ed13e1d61d658c9da0e5e9426582647680f74ed1f1a46193a05d27c9511f13a8e88eaae6080b323c694e411e4e8e21d6518578a32642843ac9d3a423e34982185304614e94741d28e92a1f42844fc8f244bd36c0d208b2bc8f9572344dd8112a1162551d30423a4681b4d7a362c69c90714b28c490ba3e8c10368fa74822ca3254690369fe2543a4eb08b4743f87f87b92a518518b32c65783f82e8a98fe2d8fa38839c9b9573aca78aba3a5083fd1b16341c912f4cf08d16a1fe2351d091932f289117713f3cc32cf70cb0b33dc6794946c3cce70bb19e2bc518f355c7d073a3a2ac1ee9d8e723439c9149447c7b8f325447c34852c954749d9826889b8918db1ee39d4f11f1792d26d87b87ba3eb585a4cf9a932ab58caaae8382ed7726e4fc3cd1f0950bb27d0748d3b09985d8cb55c57a0e20e5f8579ce8987b89da9e2769b851a3e382735570f31266782d4932d217924d570af36ce7474d5))
(k 9 15 0xff51439c36ceb186ab8679531855ad1d17533a3dcba89d11a7f8909ce59867453a8a2ea3dcff23a6788991d304474474c1057a8a28a6183ea3a6797510f56d570c114b5d4879d6658898346cd84d8b35dccf1b611a13d33d7732c11f33cb316332d413fc33c33d9b0cf28ebb9533ac12a1f4712ea30451ceb0cb344302254c136d1d053941674a487f99e0ce87887aae61a3618115326c3e99226613d60460d491814eca39d607f3244f8e76543054532c2541c49d8992f25247d05d47d6f43044c83fcc123545734d10af05ac8d1daa2846b2a17558c911451f4c30de8bb973654c0a362e6514a4ade2d6505633fccf41c6744ec1942922e9751f5b10ff276ce8a793b305bd09f84d9d61f4a78af33c718a98cf13e6d8274759826586788faa664b020c09736c5c13ca76444c324659d6ce8524ed61595047d85093093254cf304296609960cf1f4e68953451d3cc5f415333a3e996de8dea760ff32c718c708d33d810cb0c111e28e658659e66784787d36c3fcd147525))))))))
(br 162
(br 133
(br 86
(k 9 15 0xc715e3348134d070af18e34c66a7e1c62bc668619a627e6d91208a60ae223e2ccb543c57ad653d3f0598c331d5b0459a630c6a86a86997d30cc741c6042bcdeaf26545ac43cc35f4a7a620839a6b899d1575f48952460419a31cdb1a6ba86391f21e2bc489660c31ce59ab608722c4d86598660830c342619b9674524af5d489394390b31ce39427e0de57a421ca2bcb312a2b2a48618b35c4449aa0cb1ce186579ca60863c2ccaf41ca7883a7e2ae2bc55d5947cd32341e64e4ab98e30467430c5d59d061863916bab2aa498d0b32922bd79022d7541c22c31d8d5e42bcb3484d50abab614931d311662b229264863aea9f9c618e29c5d431c951071b4f50c724490841d3329ea48839860bcac65f50729e32a6053f166579a618e30c4488796618e9f8196b59862f249982728e216b2ce2bc2ae8386f5075adcd1870c7186deab637a36c63cb59ca6082bcb347406d63cc110737ab58b5aee1b354cb3635790638db08399a30cd31cab3877898a1e41d6b0698af30c34d87072aee0a741cd3225570c711639422c619a60c339453cd355d5b5f434c34c0f534c8b41c36cb5a7e2bd490cd0838e60f2669a615b55cdb1b42fc63853d7d1e46d96b132988668db3044bc136ad86d982ab857ad672b021a606f0f5204d30d331c1aa638204f534d870b39aa31c3d4619a6366a991683847cd31b639cc10639ce0e66d855cf534c59c31d573353f04996b16b20507063ad69f8699122d63cc44a9e1b653cc12bd7170443c5acc717e27e1866094336c1b61b6b1a622fa448b31826587187198e6482ae3ba3e2624fc6094e27e55cc700de3598657a0e6982ea56cc32245986d98272859d431a626265863aae17619649a0e29e2bcc139ca9)
(br 102
(k 7 14 0x16a488fa2cc408564c6bb2508d88af32244a426b41562cd9d0518af674be912728c12e21c83a836d711e4448b888924c5a5390791121b424ca1304284810a10c70a133cb313e083916284812fc558368893045d7040fa2252117111260b4a0e50595c4c8b9a1ea2858d0678d57342858d1745642e844867889354659ca1562cc816742cc735070a135a67830cef15733c878a76745658d067907204af4e420e4d8651cd284598893048d)
(k 9 15 0x13218f5a4b59620c331e54867ad616b21c73861aae7298209b12a60ab22661ca0d32cc578c15e46f0d31492bc609695ac12ab48c124c33c698839761169f89f90f0e62ec5196612a60ab26a841d530cf182ab883ac61622d419e5789b304136609aac78284d50e6ae260b420ab98277834c57b365cccf0d50870cb30c55caf33d0f0699822e2254d541d6b1212e21a639cc10b89aa30ccf1432ae728678c12d5596348d07127216a748e50909c63a432ca9030ce52a41573a4b12bccf03a4cf2c4a10e50599c63953903904095ee28d6a7267831ce31ce1492bccf04c4678e2e6996ba8619d25a8798cb0cb15e3cccf13119e749923eafa2ae59c254a49711d25a85a957324548ac8b526454c43c5f52f0cb0cf5f5072d5a3097ae61d23056714325e41d6931a5f42d429cd55c5871631635dc31d6715b30e2e21d2beac656507065ae659d0f1072e661cc897732a5655730c4bc3046592f31c1966397b59c2face98131a729631a66786798217661c518af18277aae0c717636c9b19e29c0b3354c714e264f517e0e9182c09692bd3f07496234c608304cf2d434ccb0f50b89ea55c950b8b2a67549355075ad3d04c8cf09513f704e92c41b69f8c713229c618ab8678db2554f2d6608518e91752ae35a748fa304c90659ce2ae0faba99e19e254c12d418f2b26795b1754fd2114f5a4254675692eaea85a4716b45a5c11cd045b9a6082aeca9cd6847d0c122431e998a718f22c2cc9f8cf1f4b116a255713551d)))
(br 161
(br 142
(k 8 13 0x1a61935e4af39c17758cb595e22c519fe1c62ea778579fe4487388f8ba9a2ac85387995e30c2667399615e126254e73fc47cd30699ce29e579b6b89821ce1ce688798669de15e55cd30db3fc166688538b31566085096a73ae23461cec396b5d53f0a1254254a73041f4e90c78af53cd508d1aa6885096a0d11b12d47133a16274afa1fe07391a608d5344344c35645c4549b1191345750a70af5bc3fd632ae15e15eab96339c192bb9a6bc99e1533bc28d570cb0c31752d55733c19233d7714e7f8ab9871575e4af0c392a15732cb539ceb)
(k 9 15 0x39c15abe8a32d6618ab3bc5987b87b95e7987b8af39d770ce83458d02bca1675792d66a91a0d33cccd0d31ce7699e3221e636cc895a34ace856aea9f89f94f058932738619de29e578a794e7589782927996629c8d15611a25e4d8568ba942778a4956618af030cad15ee096208b2ac12a498292459e6b595e27e4cc7996605257b5acaf08f1de9998629224cc79592ecd507b9661822cc539ce1ce0fa5595e28c2acbb07a91e28c3d44997608d3d56f0bb55c5dc2b46f2bcc334454c59c2ad792d6578182cead60ce86f5acbc95e45af60bbaf6b59690b59772ad672ec3d4498598d12bc39c2bd7330c4d85acaf22c2ce73873b1e5dcb5976b18176b58b35cc689ee17617d2a4c305d57d0ed5dca9ae6162c7946ab99e1790ad24c11e558930ad1de5bcc309519a679ea15a234345672bd6b02b48b5e43346695633cf5126b58990ad19a538d11791a2264af63c149334911531aa14e73855cef30c524710c3344ad0cf234674c693211a2d6568c11a24aab20a90ee39c5acaf0c324c4c8f30739865595a13630c579621862245899abe9a6838e68e90b326419e34c304d55e441ccf29e608bc9962d4688564d1159304990599a62ec579aac691a2f20a31ee598bb8b319e658679921b639cbb5f4166688db0749575f4cf29e5a4af1f431a2c6beb0e2fa4fc39c6d982a7836d4f5a439c54d751716b420ea4afa2fae082bd712fad08d6ad2634d105d83264c936699ce1ee438689fe2bc1ce52dbd15e18d3cc6d93614e3959d3041e6698c117639c68a0ebc95a0b308d14267872982bc86a96a25e15aa98c111a6886098d0ad5f54f3341462ccff20e27e7388394b2ae4fccf0a72ee39cd33b51f))
(br 119
(k 9 16 0x2b5751691865d53105584d8f754c49afe30ccf0b89465d45fd69224192152688fa23a5884499a2825685d467569224284cf354cb1712ea04a992389750a3196cead20f733cb49aa08fad24495a0cb5a456a9e97821c4595a30c0c367466857a7abf9aa0cd5a52f30411eb49310be98d2ea30c895dc67ae6dead25c51d6541cab4b3a33a679752f2634989aa18e1125a4f70d54fd2f06598610e6d8438ad2acc15ac634698a3067afa19a32432cdb19eb58fa0db25e39c5dc892b42b4a329c27c1226987329c2625397924c4c4af04687d33cad93128cd50cd0db53cc117d11d19aba8579aa0de56c7388f92627c4fd772b42bc27ccd304d106c4ad5f4c68beaea2ee354cf17d0d514228ccf68415a2eec3afa3545f4b5aeaad8389753ac5ad3113d33a5d4c130d570478484cb234b10a708d28457815e449862f2679462f2588618b132ccd1750deaf2ad844ad25686684a9126a8d6895305390638d30db10e34d3f0bf224704c32b44a84f84a95611211634d3f2b4224af32427e638d519e30ca10ad0554742f230dc11b4382ad8648c398e7584599e1929f8fa588368e512a609d2065979234c696216b2662d21a6b597130c8d3045e4d10d314e234244608609426189e95e0d32a6468468a1322acb1a6a8658498a49226a86a91a19e4a86a9422a4688fa0cb1a61b45ac61b82588950688518c35d47d0ba1b4a95f4136658c309b1712926198e18657861830ccb4cce70c30bb18d08b5f4c35e430c7d0812d210eb58932bcd108b0c324c1775641e444afa1eab59861cc8f1221864d8738b5986579a61aa0c7114c304d9ce08930c931222bcd33a4ad0688a326654c54ca71572bc9f16b13e4381165d93e0d127cc12341a6458a714667856d771730ceaee244d32eaac8568568a161c224bd95e2e2608a4aeab58305732ea0beab650b0e2bcff30c13b1862b67f9532b432c284c31a6b58c1704b133507)
(br 105
(k 9 18 0x1ce53c31c56c489ce8f88f8af324504618995d41cee09620eb0ad39cbb96f1ee19a8faea658a78344ad19aba98214744cba8f7024ce55d45e4b897515a8e93d11a739aa1821963dc57a8e196304c70b89829f8cf5ac5dc5d54718e27e7b8a499e27e5794f11d0ad5d42b29fb3a73856c12a2355b0c12b59d26c14ece9221416746899a09fb3a4c467ace14e5d5692bc1a26685897726c538a385694e57b268f9e604c8ed17911e688a71867398215a3cc6085f4ad18273ab64c40c144d5b2625f84a82a453982738bf3ac1ce608ad1c617e79a7e2e20ba9712b51d19a67460a7e224989ee1ce3cc618e91823b4cf02e65c53f0da5688936c15a26d7d56c5c4c10cd182a98cf2ee1a25e4468ce838979474488608a70da4d95a1921a2608a915a7682bc8919ebe85f8d115a669e68faae1622ee7b94f033abc91a588d515a73a721621163544c86092a0792cc6184894e2bc608ac932ce8a90c798d4e42ccc12c463cac9a2468499472d631a5f423e7384b22c1c8e2259562342ac8129c2de5598f04b51cb58de0964c88f9267a8b58f50f524c7316b31e1cea3a2617d56cac98f18f55c63c9f867d791795055b08f55ce707f11e3cd7708f9695dc9f95636629ca098f54c63c9fad64d829c5a4d139c604bc847d5729c59d413cc1aa504f35acaf0564479ea0895257d5bc524bf08911e0e65ec44846952b58932bcc32b463c605772a62a6162354c397755ca70ab1491692e24a9aa26424cc11521262bcb15ac5ac59cb5ae2292ac82bca91620da4cafa61a7a1e60fe0815248f2ac07f2ac8d08d1e62acd509b0b3234cf08128e5acb122c2345883a88f8b21b4ab06d33ca709111a688b58579a2564c333507)
(br 189
(k 9 16 0x5f47d04c9d61751f459d9d1674f4cb4bc32c176659ce568bc856aea6749e8ed30433c898c71c6b5824ce706095a6184f8bf1ce65829ceb146678569c6ab8704ba97933a8e84c83eb3a33abaafa166166304d115e27e39ce32b426447ca4aea304568c73b4f306757515e58c2ecad0b51ce9e9960ea1a45e47d2fa2646f4be83e93e56876b1a68836a76aea22c6083e97d182b18af33d0703444a9822652f073982ab82f2608b31ee29cd10ce8cf2cc5799a7986783357112a6083dd8d034b1a609a283839cc10e73ac578f70c167467459cbc9825c41eeb8ac633ab4a5e19e3dd6b17127a5e43059d0e22f24c8b896b068982ac99d6350719d0c15e4b88ceb2a1ee2e223e5e4d13045e59d1cac6aae658ab85d8c110730c3cc738f72ccd11c623e41c22c688c13fc3049f12f08b41cab9ce2bccb2b43341ce758af32c15e668ce99619d39cc13fc29c102b48ceaf265a0e15e35658c7294632c6acf318267a721ce27e33a7395e1ad0af6742bd8d3cd1f0e716b2bd131ad33a634f7171059ad2d68c7b3a19d5a5951955ac18f08b5ad21675791bd56455c19e458f756457b1a839aa46804995eab8cf0c113263a5e7591f0cf23e2ae9f8658a7860aae6a8cd053aae6795e7988f8678af196bb9870953245a85795a4bce914625e2b4c1272292b5860996639fe27e1329c8758cf4bc31c5a859986748498aca7e2fe599aa1aa2d45f8c31a27985d8b194f3ac3955732ce70a315a3cc65969051177224b49aa1aa334729820cd3cc518335790fa6a8c133c5acb33dc19e768ba99a3a42f2ce9aa0c15acba8679ee27a9fab21da44c2ee6583347d1da679e606f27c679aa19e44ce706794627c63986ab861cf31875dc4fcc39ce5e43cc558cf63d5b06796219ebb8d518618661cbc9ce1ce3553b0bf0cf25ed79795ad6341c9b)
(k 8 11 0x18e32c6786086599e29c304c743c0da8fa8e9963b43047393f2b57521e499ce6095336c304e731c67873860a1e618769d623e2b6638cf28c21e2bccf1ce15e58cba9d633a4f42b51d304cb55c3fc28c6099e284569862ce182b499687830ccb09309330c76982738ce8cf0cf08795a61a624fce30a313233c29e5788b2ea6586598275a5e08795a4cc7585d31e5f4458ca9793ac999ce3e89e99d0eb63430c759822bc8d32c3047f85983e9867680eaba979524ad0c39325d42bc6195abe9a210f3b4b198d13d1712f276982356be860b3a0b18fa518be8b531d7513d16b234af33d07))))))
(br 158
(br 156
(k 7 15 0x75b7a1776f4728bb97a6186b5bd0ad394694bd1f411629c710ea8d2468d51221aa5ac950b599e30c718e72d4f50d197a55c0ff50c2f5a51ceb1833c244ff1865a830c55177694bd57da91d5332caafa18b3546145685687389195a7289d0c7354c71a624436841cd318e918eb1822be4dc8b1c65eb46618638659433fc7387a8e7216ca96a18616a7a8c29ed04cb8a2d59139a0f71c4c2b1a2eed297a15730ce55ac3325a8675ed34a5e8e53b559)
(br 165
(k 9 13 0x1410a09d243d0f664d531aafafe1a67987b8d346c1ee2be73a3a1cebb8c315f2bd2561416a24ae0b521d29887aac63d4c31661253d4cf1633ac3663ad570eb57d1d0bd1e615f39c7ba8698b6222657d232b67a826439d253d57715f0d122457cb34741ce8e8af9eab18798a1b823a492b521d21d22b5430ad2a5316657d03fc8eabe113234d51debf8474d33cc8d831abb9fe31a19624cbeabe3fd1d0b51ce1fec68f758c61c739d6a1ae20ed55c31c60a4a0cf4943accb075a4a60892a363b41c692af65487683d54731e928798c78ed14e4955739c494f734c0609d692aae77b021ad31a7a83548d9ea37a89b620afafed88cba361ce6c54318b0ad5f4bbaae61857cb5157113344d50f750c21e6a87190f55cc307f9ee65d1b68c1ce43c779aa3cc43c7b8bb9fe8da820de8c15dceb04eb320da5a87b9520e763c6657737a5f4d13d434cab95f15f1992d4698699aa2be34cc139c32c548609a67ba3a0db19e548759de0ad5f4d30e76158149569)
(br 141
(k 8 13 0x394c30c31fe6582c4cb17a30455c438a730ceb11d1633fc5050f3466d8a395317d55c56c51d693fc346ab95347456cb4966149614b8981182b199e0af1e66a8979d615b41c578a730c718878f73445a4578c31572c67586a8c1564cf083a264747a85f83ba5e33c539473aca90a721e186838f717714e33c878f756432c7b8eb0d11da30cb599e0c32b2678bf3cd5726d7b16b02bd6b2fa5a51d122a38a3ab259c3ac3b453aae564578ac97d30ccf0f52a616f54cab8a0aee54cf52922f4c0ad643829cf515e558b5ab233c0995f4bd97a61a0e6981ea19e55833d775ccff58c3dd530eb20eab8234ff10755d8d1bd1071fe7a8de8689773d5635a417a32c619fe1da30ccf0b49fe19e9f85ea0e3dda356543)
(br 135
(k 8 13 0x33d492d21363ac33d2f1961961267fa4a4c55b1950eb2fa9d8caa2632a6186d8cf4c55706956932c19e758738b332c33c65a62ad832d6352419e1321d649996c097d14930d570d51570d541d951d2ac8ab8c10cf41c39d5b1962ae74865ad21d218683ab24daf616f30c56557157157494324e93ac186ab9594c4ef1690c317d32aabac62c69882c6ca8e95fc655575650b0928899aab4949089b3a62d571876145f59d061afaccade1b10b53a492afab1892b220c113ab785989d58c41c758ff2d5716a444cb18898d8ac6b89917445f430e16a3465eac6beb6217d2b4608d566458d912ae20e0cb6141964eb3a6a81c49d25e17a17a4e84e966838738cb20e5685fc9338a3255730c39c15ebf8e735439d2f0e532c30d5729d694c434a76ab21632b2349576355f)
(br 171
(k 9 17 0x10b2c644c332648c319622669a0eca85a99e1da2d4325251953a4eb0674cb664688664c916a7595b0a933c33c5a8b19a2d8a3a1322c44a89d1a204c8cb6c453a0e5e8478bd1922c4cf07391218e152929d624a678992d4f55f433c51d7b01649d6741a6988cea0e56898ace08d33cb50c73a5950eb26259c5f4d08c15dc15e64afa4fc5f5070c928e988c134c718899ca36c9910b1925ab0e0d32f41a65ea0e09d675310f533c3a46945eb3a634c129209b3bc2b409d4c4a91072fa5e9326989f93136c3d4cf704182859cab58758738eb5ec304d33b4162304ef0759822c4d30759a632c6d8698bb9d66082d4eb33ca9495810bf833d5f2d41c65e8304e719e5aaf6c681aac68c697af49491cab58ed0a1967304d118d1a21d91d2bdbaaca84c4839862d44ec5a9822ce50c305a332a6885a9dacc85e8838cf5ac0c313214e8997a3956b3041f5950bd182768c594334431650cc11d24c46796ad2ab219633c44ca19823cc568d51130739a613a56a3a3d45f4648e32d426244c42c69a3a53859ca7634d561c564d99b130e1925659b18b0f5684342ea8ea89d7158718b0739769db461075fc6d87a99d0f5262e2b0edf836d3b63471abe15968c304ce992bb85a8e51b12f439cd895abe98620e4c40c162da50c341c8993a69471b3a6d438cb50b534abe8e28c3b3ac6bd20bd4747149d09d44c6058d0d53d442c9d8d32fa6183051d1ead28b570442ce55ac44cac86a88f286286519ea2b4609a20a96042d4649d60b115a08f274c93bc33d5f0c11622be1eeb598f33a549a68e82759916a192548b13d418636c678e73d4d149569)
(k 8 15 0x838ff2d630635ea38769950c71a692af65dc2b634d251d23cd730f35bc0b54747fab63d4bdad615b41c568e952420ebd90b0db49469ac6c083cd6b24ac88162d48d16c46c45a90718b18e6a9ea0f556dbd1670f556d9515f5dc3bc41cf560450c0b123d251aa7aac63621c63446996b18e3625aabe2d60d34945a8c16055b47450c3b55f0609a62a4ca8609daad9d6b883252f18220e6a9430d525e1aa838988f550cb50e3059a3a474d519e459772c623a7197a15f474b195e1b633cff02cc9d0c76f4d516a7aad61810ce9a5474e71fead8af15b3d439c2d4648d53d55f494047b6a2bed2a4a7a81aa7aac6de8354f52bcd15a43545a818273a865fcd11070d50e73a4b50e71aa304799a2d18ed0d30ff3021816951d2f42f58f29209d354f55ad59))))))
(br 186
(br 142
(k 9 15 0x2d631647c0cea5e54986d886795234cf71ce1ceafa4aa58ec8f50d3236dcaf212552c1eabca42ad8494a928eab8a38ef54c32aa3985187674674304d30f538c66ad60d31b633c77ae615a7a871abe2be738b8869952aba4a15f494548f50e32b4b54fc4fc50c16a16656a8e909375e45c450c56a4230c5e4996744fc305692a61473548daf230d850b50a116a678d10538b53ac7385a8a10d48fa22cd133d43077a421d63bd574dc6d45c4cc8da9a2a59821ea28633c3457f6d45a5851996753f68d5904c88161cb58a916a15a1921c4c4b5a06195a54b620978cb2a42b4b5755a352c30c68cb50756c4caaae05696a6c42d4c4ad69f9470c352c16b36c699951675e4ad2a59906a8d357c34c738d89523e26c58930c51c3acbf8c72641c6b594e9f959615310c5ac659c58ce90b89a63bcd5039cad614b983bcd515ace8e957c798658738738aa15a2d4669fea18c2833cb119a2d45526c166588ce99a2b4d30bd8d32b43542b4d3614528b51c46145c4ad16ac481ce5a9664fc528cf344143264928f30b32b5b502ccd3196568cf6141b6568c713f34c67b3a54a960af57c17733c688cd57c32d690b9b2eb19fe30a2d257ccb51c2a4f746d41)
(br 118
(k 9 14 0x47c9f46c27c75aae39abb8e711f17133262b926d4d19790c2b463959d57c47c615a308fb7abcaf6a586286f4c551d53027d070cf19a62aae9b8bb850a0e3fc758609ce57c69a7e1fe2a6b88ab98627e73833cc3484694e550c2a45689f91e9788999e31cf355c34c4fce72b4c50eb0ff23ea58738cf55ccb20e1463cc838cb07599618683ac62b62ae739070ad20e87a2629624230c3cccf2a41467998a32cff62433c294d10c71d6226ab830d0758ca915732c3ac32c67aae28c30c678cb4bc4fcf33143144489d15a69b2e29615a1ce898cd1d6ab88f9460a53fc7587590f44d2f13f2b22eea38668eb0eb33d5709f31cf310f10f32433cab99a11355ca941d7b10713f25e758b1977061aae8399a1d67389f9fea1a9223e5245248907f18e3ac449962d44e86690f2a62f6334a48cb58dd1020eb39ce39ab1ba247c9108f9fe44c668a1a925285dd6710f1a6a98568cb1a65256314b50c47ca96f5410ca8fa33475833441c758ff26cac9966246986598acc87fa423942441967f8c5204ac85649116a908e539d39)
(br 102
(k 9 16 0xbe8d68a0b3a408508b215a32ce51a21022267289cb5a102a08d10b1a5e50456c47d49282bb85e4c35657b26c2f2a987fac60871e67b855a0e156294ff055ad6494a099ebb81fd7711b41c41d5730c97a8611f2b46788b2f22ee539251a20ab3dc538bf19ea988398669897897ad65e44dc30ca4ad615a305790c33455928225ec08689250a194aa08a49921961127a8a110f19d55d4930d773bc2d61f4ce9794e4a18ce90f2f2ac843d6350461c3956b282332798c14fc2b29f9a22c62f2acaae858d49bd06591b2aecc8a0846dbd30c0f720ea19125aa9218611e32c9f344f50af13e13e40a4a0a09251924e8ad941286588a16645042d477942b881de758b32c422c5a841d4330ca1075a861de6193634d49061ae2608d17342c44494104c56b0c94948913e5c45e4494bcad2588b21860c36645c4d5164a10b4858ae2b58112cc91ea08778f6ae2929021862c42c5710591124e8b8979285d506397b0c71deab877a1e618579535aca0a92ce8aa2f2674a4897ab616b4dd5908f060ab2689870f52ee29297ad65045a5254fc4fc50d2f216196a0ac617756410726d4913f286acaf6282282a1abe2f628cd346c3365dcc325e26e5a56b24a5e42943e8ac9cd30ce516b16b30d490e69d1362ce8e6a92b88529a21ca362a18d11810c35ad495f55769403cccf0f32cc75a82282b4902d6834cbe96220e5583a93e1dece8ad0eb32c79a820b13ac7d04fd9d5a56b1534945a9021022d6588b493e2c83e843ceb1de3c8912ae284c36642965059d14121e658f51cd55c30ca15c446c1e62ac588fab588d95730c31c5f84799e0b318e27c911592265dc813ccb51631536754152446c52c9f94147c5a4af0813d4294b48c155c2445995b0f34fd49344c5)
(br 86
(br 98
(k 8 12 0x5649c8ea8f51214e45e5592e2de8b5a6e47c9f8ff0c343cb308b0de98e6894a1aa18669a46a48564d133248452cabae21ea564cca72e68166a59ce1c543c34c4fc879cedea921ce30c87b329883e8911230911a25e5bd0c716646c9fb2aa482d5492f24fc25e9fa827a82d4b36041821ce40a962c6a481cea09025253f4c5ad19527214b3d54107aa7eb886998148421e598b59fe246618a552408129d9515730cbc841c9baf215630c65ad63fd215659d)
(br 196
(k 7 10 0x149149302898ca9fed68a59491b12f29086d54b0ab9c6a4afa14ae69ea1ca34d4b0e55044fd436b4548d690f2aea4a621ea734bc834d4b1871865e455d4328254a62282cab1a0cb6e44e4f53022962966190f1632bc36c6894aa48a581a252a96a089cab62964fc32d0f14358d493fc1a25ad492b654c19687a824e51307f9864bc52d8501c579302a588fa7e7289f8c3887ac6a596f13f5ad494c5bd)
(k 9 15 0x34d3f31cf89022843c9690fa60444c618da9493d430ccaab2159654d15f43d4ac87a95934c858aca86292c0b9a05ecc742d3f296186a48a5a8629650d7d13f2ae6984fd0b32e50dcd4c4604605131792d629261ab2081504f51ad36255ca08619414022aed8a9298856cff07d3da186f8861baaac8acb0218650d313959d07f8bcab658c7aa922f218673ab20e7244578504914c47a8c334c524186ad9693fcc0821ca49862f273ab2778b88689633fc394a49861962ee61ab24c5430b58c32eea49590a1931524aca7e0af1ce72a7285b7a13e39c1ce5a83c992a4841c738fa2fa19552441c451ce449ea286504a492261981068a5e296618a493e39c41c46cb3504ff0d114132c25e44868a0e8d95744c63457c38cc6aae4f92f2161b6a086755739c3246543cd4134c6da7e0e755cc34c4a90878438fa5ccab887a9221e5f4e7077a920d33bc63a4229230a65865a42878a492141c32c41d4934455c3050f39d5930d851526055f36c57ce51491ad57cd113f2be5649b14118157dcf0ceba22824fca96cc2cc9c949296688cb0ad9a2a4830c7d39dbd17917d5243959d6546f473ab2bd8639390a14fca58a33bc6742cc558c11ce32c52cc3292de8688e7565433fc2b26058529217b5247d0619ca10f1f54914929439cc167432c4e4e73020c34e4a0b3a1a643d492cc524549428984e4cb19220e638b489fa8218627e638d647c18e9c942c2822d6b16a28665841d430db1c69c9869088381cedaa86229522860e350cb5041dbd50c50d7d30d493d40bcabea59416b46b41796b439d9d57c39cd332cab90228e2f2346196bc93f6755f0e8abeab9ca1caa1836c9f14b39c50cc314b51ca08cea7e54831d0b1aa1962d6839a6296a18b594355d494c471)))
(k 9 17 0xd194b24af899d0d496a1071ced198614b68cd10bba86e6ab218a1a352d994c45dc678e72b244c43ca596f30c20e529a208db525dd5b0c960498b0e10f3143723e2e4986ab842d5b0a555dcd65424641d5721e21e7f82a4ff39431c878879febb86da6221e5ecbb8748629969899eb5a9218e0eb6a4ca99616aac831ca5394654cf18a9c81ce14a619950a55ad490a4ab221e186ab939655d931416b524c54c42d67f8eb0c956450cc5062a96989397342c452c8d8a494b32cc53d4665250c4a820e5625312b217926eac869a7250452d316143fc75a4a242169354713d44c425e98941614ab9251ea54b1a1d15e464852461da56f4d497914708fa96af93f292989411a5262c0b0a0e218634c6a54358c60838a62e68186524d51c4f51cd0a0b0ade87fb5260452443cbc941614614e54c41f44c469b0a36ceb0618e21aa3489916a7ab1229214120416934c814c5071492f20d552d3148c22627cd307139c618989aa598618409ce758c1315ad07589b0af3a4c91253254b1954e43254308b524cb0eb149324c30e21de5243fc5f9b6728b48c2971242ac885a262863bd31061ab244d490618a495e91855c87986296286ab99698843cc322439c87887a62598e26a8598a713e2e22b25c4c30c43547130430c524af0710b35643bcc310744c5dcaf8c98a49169f9574c4d5141132588c134c159664b88458c3524c90a1ae2608a48619b60c25f959395a50619ca32a524c913f0c352d3115727e609521575642d6ac8738a73ad3f0b8ab2a5839c53ab23fc7582cc758e750cc348415939d214e46542ccf527e20eb487a9d62954110f2d632aa08738659d6618a5524c56749d)))))
(br 190
(br 156
(k 9 16 0x778759075dc6785dc579ca0af624b78b10af3acbb99e17a659fe1860b141c32cff1a95dc550ef314cd0d49d661ce70599ce2be618cd14a3ac39ccf0cd0cd0f72f4739967f857c2f4cf30c5dc8599a18a3b4c39ce83ac60af1a632c7583dd630e52bccf63c1ee2c667b1e2ee63cb19d65e8224af1a643c2f4f71d69d857ceb1bd15a15acaad217a679cea7819e5a96339c52819e2a96924429458d852d2c497a167854c2867a465dcc297a5a85e93a15f2f4bb92f2947282c65ebda2745dcb50b561430af69cac481865eac616339cb50db27430c899ca2ab521776a4b182f5a93ac3aca531431629e5e9432f23156914f0678cb17a7fa8629e62ace18f3fc3dc9b1a62867387398ab1b7a22653c5e57705eabece8cea5e1120fa25e4097a0ff1de618ce8bc9fe734b11774bccb0bb8fe4bc48c758cf242ce9423cc5519931458d733354b0618cf58c8985a85f97a758644bd10229e1ee2ee6792f5e5a51210db2f433ce5624a519914a754c51cd0a114abc842cc70b133c698c525448c42ca534a72842cb548425472baaca89083e92130c4852f2ee75458c3bd771da295990b105e8cf2043cc479623e8891421da3426582b91e0b141c76b322f279bca0bb962908810812f45e499942ce8aa08141c162cc8c33ac528cf314112478b1394cd55c39419ea7832cff19e768c2b4a5e87698a066a0e43c7fa661fe32ced05ea42394cf06299e1ca65a9ebb86982fc41cad34c71033c7120eda99d57c0e27f83894f33d430cd0e20e25e9de1632444c8b30ef27433cc296a0ef614a1058ca12f44c89d41c550b50b51ca2f5a90bd29ec299d69434c53ccf1de629860712b44cc136b1a0e20e6997a1da5a834cb316a284eb0eb06d41cea85fd072d25e98a17b29e244bd16a314cf39c2aeca8778cf21e61818669a0e9994f42d59)
(br 164
(k 9 15 0x1431e62f62fe2d65fd07286998879075bdbd1bd52cab8a3865aae2ae798b7a0e3b455c6056f4bdab14b2422260fa335210ff1623351b11355d6b0bd1810e24e9a50a5314728ab9072ee66a661311126687117a274c30e519a274ed6745bc5bca5a5e2428391b12161c30c8d88da0e32d990ed6042de8da9e19e23e9093312121e9783450f26665830d210f54cc688999a683844d073028dab61871771eacc8f74cc659335dc5fcb7a0e3dc41c87b0e0e0a0e99af6de81ee659074cd810f7100b7a2f6f69fe3da7a9814843dc34507041cff5eccf46d6b0528fa332758518f31a5295131330cf07d3cc65a9e1d6768768b544d810d297a7aaaec4856d2f10715f4c4ca9592d68787a9952b28d841d6b17b0f5705950f328641cb7a6223650d594cc32a41d13061bb208f5dc892b6294f50a5565570e50639ca334a506694a599070e09ce1a6ab8e31c13348d8e51b410f704caad625ea5a62c08bb879a9e0e74bcbfab610f21697877a0e3cca1ade1471de3dd6b0b59de2b62d6bb898ade698274698e2aca0e15941d434cc2cc51c69ab641ca1a36de8244c085dd814edbd0db1ca5289d8184d35dccd09f15b36c36cc31c633430cb53d450c699570c341c30d1b565212b41ce1ce4e9891bd2bc31ce509d34d4f1862b6356bb8a51975657911f1fe3bcb8863abec38638b594f16b3bc5a90b0db1968985aae62cd0f5bc60414ad29e51f41cac08a52d453d5901f4a52b2d298606194ad28ad0628fa5a8528eb2759555c69466c55cc356465ca38cf97b5ac56461a0ede86990706289d695576540cf1d6628d353d8146ce9)
(br 172
(k 8 14 0x7687b95f0cb186ab8f352c4841de3fd335a4cca861a612151c5397719d55cd5a9634c39d332ae58ccb50c2864586898a18a4e99d0ce98a699e618a8386995f2866951b1c466434c83883ac61a657d1b1d518d714cea86388724f0a4250c57c614e2992192a199d1a2cc8aa33a728664b18e71a6838698529771d6a7a361a67985eda92ae16341c344ff1eeec87f8e73954316f0cca86abb3ad2932052d1f276de9a20d1143204b32d43bc61855c9f10730cd30c319955c8d88faee68899a1620e2f65a5432c655ce731447c4ccc9a6652c699e65fdbd0c355c5e4484b49a637a9995750c28e908a1a9643c48cc6aaed588394358c19d57c69a962bea3861a8628683a363895a0c518631d4b014a3153b2e2abb4a32ea58abb1abc8cc94765446c31c7391b52c314d319155c55ce553ce9)
(br 180
(br 161
(k 8 13 0x17a1574ecbbb3a0a7aae3fc30d3b704ad0d13145dc9db82314ce95a33a2e8c6b82344cd1ca3143442f5a32662d5891790ff4cd9d2942d44ea4af28ce9a518a0ad4cc55d251251774cd9d12553de52440e72f259d4b3fc47d771fe52c7b8d311b33d1f1cea7823ed8b6a1a31d9625b539c6285e9792b5630eb1e9163665b91636ad251b52f29db7a05e8ba6d5b10cf916ce8db1a6344344b513613a6585a8619a510719e5ab62da845933674bd1c4928bb8448ef1521a6578ff30c30cbb8649ee718618618e26d8b1107152224e72b4f50bb9462ce65832ce70d341d3314b6743dc838e72b531)
(k 9 15 0x1a25ad0f24a18a3bc6583827ab123623cc3956b674ca838af2c399d19d3943958b3121ca2f2779877046995a6182bc39d5f0cb625b518a5a8658f31791c41de34c52b8214aaf95a1eac49a21c13bc628e09a61a62f277b3215a68a4aab82eeb59960ad18a73856952344f50f534c62862b7215223c3ac7d18a65981495330699a56c428c65b1230e334f31b15e434c6048e8f5624624f30658fa3147a8e2e08688c39631ca548c51b511d704d31793bcad0db1ee2c66287b8689ce698c59de92aae19e3241ee6252f34433cc30cf32e19ec48ab9862ee30a97996112569521d636c678c357c3cc4bceb19e628d346d4f1570c52be2ce69a362bebc88e92f13341c7983143fc7597a2f6d5a0e14f5ecca8e0b020eb2f4f523a8d862a5e0c5274f36c45e46295b32eab8e22d62363d4d311b31434d5708d91d0b32bca911b20e9987398a2d6698bcaaecb825eb38b32a4345c11072d659cd31074c446c7398abd84f91d1ce32cbf88ead655d5f2b54703895a2c634461a5e19e36c3d4c31a28d8679ab2c6928928d11e60eb4bc8d8f324a678568cb1e6494e731429ec2979189314ce86598955c55c7b8979ce568568b518a345250cb1fe1667ba364d8494a31962ee53d573bc2d4688cd0cd31456cbc8f332c3dc7394f0a799a60453ca51ea475572b432c4c4c50c53342947115abc8e517958cc3062af25a8bc8c4b16688624d9ac62b479a9e97833c688678c3346344a962419ea78658f530c6c4d157c07130ccf1e6628679a68d819e57a9e2c6274eb1572942bc75b020712b42b4a90d32c51d0ad3d42b4d1494471771774cc33c56a9e0ad5dd790db19e518699811790d353caf2ae67453cc53cc3345e4d11796c438c8fa9e978ce8618cb1a30f31c636c61a9e5487a9a2c485e4e30c336d5f0c49fe6288f9a68d8cc865ac618f0fa5795753c3dc59ccf1666751d1c133a152a78eb6043bc7b89d3d5257ad4b))
(k 0 0 0x0)))))
(br 142
(br 160
(k 9 15 0xc2ad619a1de32d6b1a531a1cebba8618d5c44e8c6b0a694e957c3dd670ef2fe1de748f354c3a4738739aa3cd5b0b88bd0b89622a45ebaa2ee5a45a5676f45c4cd67433c798e91aa6746742a5255a43a44956957d8d09d17b3aa15a6987393a634e904d8ad39c53caf9a615a33caf0ad31c7ba4a15234cf36154b0e91e652c2bc928579e62666ab0ab78312748d524ac69790cb1d2d296932ab18234bd19d36a295a508f07a91ed28e7494494ad18f2d636cd50498d339c2d51f2e679831c698738c7355250db09d3556b06993a57c64c39c63ae25bc1b685ace23eb5b7a17a08131d5b2bed29d213a66435447cb10e72b5bd34a79b0a1de1aa1a65681664499a2a46a8ad674f304e99d3556b04e9aa2bccf18e588b519a15a2c4d31521a657c54b8a0ad34c778a96f42c4798a90b13559d06748f335a5495694fc16919d2fd3f28e054a8e1c6bb97b33d8519d29cbd05a5472be2d4cf32c53c29e51d690a528eaf96333caf0d115f6741622d4cf0af345730af33451c2eeb8a9628ebd8bb9852d2af8bd96956c0a95c57758ccb3fc14a678a7867ac6bd85cca996333ca93dd1b)
(br 172
(k 9 15 0x609bd2d29f8285bd48446cab8b7a426183c88b0a14842ae3c986102294538909423088d3346645e8c58738c131c1ccd54fd0b1693bc302ababe073982cc8cc94e3bd4375430434ca197a2b452b7a18173430881242142468bd335331712de484485815e45c40a1734692f43a42f499204294d10ce93239a6d450cec8a1b3a4a98233a7483a0ce9a6344990f71ce09b53ccf0ff23e39cd13045ac67439c1267fa9647c344cf3054309926219d39cc10c11a267aae65833cbd1860c2609d2468ab850dcd8440bf9d6da8d999e5e86991b67433a6d4bd304679823bccf33cd3236d78679662945e45a9d65a4957a42667982ce739774cd4304e97a2f66184cc95095734c10cf1ee5aaae0d350c3055734433d1b75450c1d633cbd32cce85089b9666aa4238b1a29e29627e1fe356738c74cd933a44cc18285a7e3264fcd33cc0ef6f5331814fc4fc9bac629e37a9fad227e1aa8faf6266c6ad61fe2be9f833d5f51c3a467af63dd1b61420450c8d87d2843445a91b099957242cea86388f314711b32c6893f0d318e39d930cb0eb39c7793f50c344f313f2621b32f4bc8c93ac68aae13f2f59d2643cc53c9f94346c46cd10c70d33dc9bad617118ee687397a3445c453cbd2d623e68b6a2d6ceaae60839caba6646c5dc7382f4cf55d43030cc155c5ea6e18553c3e89913318e2346797a5ad3f3a5a5)
(k 9 15 0x54ca796b31225e568f314f35428e7783bd470b33dc3bc615473543dcc15ac32c1b67b84e8b50c7b0a609ce192294f553c53d5b4943121822a473b1ea78a7ab679a6614733c4d8614304eb51c32ca39b656ca914714733d5f0f719e674afaa60c11665e54734d1b18532a0ef5fcd505695f38c36cc29821953dc1a6ca9de19a56d9d3556b0bf1fe33c2be679c629e6d851cbf34d1b0e70d534a2b54f18f1ce4ccb5b0a1cece8b53cc152798c793b1ce69834ce70e76742a5670b31ea39cc756c1b6548d358c23c11e699de0c723c569c630a674e757d254fc182e087f8e717f3266c5c515a2be608d51a6c786598f15a2f463cd56254f0c5a36d1863c739e699b0a17f3dc73819254a5e619a3674624af99d0c795f674810798d31b632e75b1a5486783dca7b1e39cd30f760cbd8568a96240d5274609ceafb0a92a960953041972a4ad0d51eac4b2a3121ea6ab8231a1821845ab82e28c6af21de0893bc7593a0cf1d654b2e2be0a923cd31de3723d2e0af2c68634a918d2f277877abee2a4a1522d42243bcc907d2a45aa4a196494f5067952f298906d8af89d9a6478699ce92931305a50d517a2942f46791a24a0a932c5886591b2f5ed031cb11f4449aa095234c1154224588a9179254304a506193b7a4bd6344fc5286597a27660b4a14a10b1deb89120619de44a422f4494494cb0ef2b4813359d55d69)))
(br 146
(br 160
(k 8 13 0x18d4ec5dccd1ea754634a919566458da515b296294549d56742d416a52cb30cb58c6798a408b13341b48395a0ada72568b10ad95a5a9ead68674af1aa32c7a857d8d0738913d4d50489ea3acd32740b54fc9c859d3f16752dbd3d41a67a8a553cc695a3b5850eb1ea0f5694cd0cd1a519aadb3a0ca9962ee3dd9d5ec57caf46c1ead6ade0ad13a2945dccd46d8d18d0cd31e6545e58d32c6d4335ad5cc7aac6b883d46987a9fec28d11521e632ccd1b5069122f289d09d2946e4ad1d5372102bc99ac689d8f51aa1a61073d4599aa4e85c5953141d662c2cc75a7629657902668478cd2944eca967569)
(k 9 16 0x314ad1950a10812ee1574ecaf977284cd06d1320e72b4669027ab821ea66466baac6854d8d61452cc69da142614334bb9851621de2949d98a40b3a16a0cb31eaf9530bd9fead87b95b4eccd05099ab18adb2a0618c71b4634812b41dea5850abe54cad99a1ce5a9ead68ca8152a795ec78cb13f4ecc08618388a9614e09433d4382a799a13b664548fa3023d4669a52740eb2762cc7fbaa488690c10eb52c9db021863544f9ee2966789da0e39c50cff1071ee52c7f966688b88a92c4f50598b5152658599a60d26083822c8712e27a87ab2a30a4893b3549d0a70ef14b2a43d54333c26cc10f52ae1fea18a19664ecd11432764e94a0489811a650caf19639d4f14f3fc204cc8779a22a46986892209f2a5814ec29e6640f7224db2a4450778f718e6d83885139c698da1ceb89ea568a7853ca5baa5c55f0b11a62944e86991a205c11392be2bea5b2e13357da50cda765dc9787a98b18b2f263d7752ca783d58b54cef07a8d50f52c4f714e1bf1aa7b95e342bb92f052ae26783d5333fd433358d00cf3fc164f52c45502c9ea24460b1a19e304a50f5354164c50d31d63fc7a95218ad291a02c97620e599aa32c1533158b157324eb0314eb272ad8838eb54d951710c903e8cb3254b3ac32c7a9cebb836ca59d6c08a18bb8e752c3bc5886a8b239c549ea6180b3314e71b6ad9fe0e715234cafa7e3321a632c6d95239d574ec9d0cb0a5aee54cf5051aae9d81e6a58a19c155c50ccb5dc296579532aec58838598bf3ac55cbb9536642fcf74ec8104daee2eeab8449ea2ae3fc7ba86302ad9535c4cd67569))
(br 198
(br 160
(k 8 13 0x3ac8994b065b3a354568568ce8e95dc8394aaf82f4cf14a3ac8785e867a3e15e3dc286bb99ec7a36a7814a46d6b07593132d6f53c41c52c674838eb46cbd14b0389b60e267a365285cc8fa36236ce9071aa48abe2363a452883b1618e52d1316f53c20e998658e95bd3154d8505e85e94ada99519a0a52f466bcab18a78735390ff2b42059d3343a5630f718e15e1fe8fa360e32bc7b8c711f46d4f0bd4cc15e33d1b14f47d4b0749075cc5eac6528b589790758c1a6388a91b9624ad33a98af214a6546d53105d794ce963276236a7b6a29ef288393b67433a658c4a0e9897a71450c50d310f6a62624bd143186286988c71a6ce8c28bd0ff37ace8c29e54c49108db6aca95a1e62be3bca195a6685289d87109db3a14ac2b7a316276ce9225e81a6c2922568bcb2a0f2902e099a9c8674674bd30a4899535569)
(br 172
(br 210
(k 8 12 0xe517a1ca60aae5ac1ee52a361d241c5acc12c616b304dfb3a668a13044cabe0e50c12f4c33a430466a16aba6e20e3cc12ab59820ef17932ccd8c30c139c8397a182182ce9caaba761de31e838f70cf076aee7f8234cf0cf3443d4c341c6bccd9ee8d8839c517767466a421de132304668d141c2ee918f33dc2f4538c10e25e986344304b50c316a668609da678608bd2f673aaea1823453c4eb0a60832c8d1825a85f9431855ec3ac3ad7b04aaf6608cf53c1a6c899d57c6156919b18631ec28e6aeeb597a3b539)
(br 70
(k 9 15 0x2ae2ae6783d4ab99ea78b3957056aaea79ce09f55d1f131021c61ade19ac7b2e99a0e137304998a58c11335acd50619823545684c8c3675570c790f10f1eeceaa631e13354d9d5bc354262e69820e74ccb58c3675571694ed0714b18643c999d21911d21d2c2ad629e5acabb162d6bf8668bd1aa17a6986198232a67ade30a1d2a7aee9c9de23655c304839de41c618cb1aa39c60aae9d8bc8ad1231ce33db50918e75fcd552c52c5fca795739ce910712a0eb107304cb14f34d850779a6c886a8839a620e2cccb6d455ca78ed32a67a72bd8b58518cf10f0e221e529860d1304bb1a6ab8abac64843bc295570cb0c133469a0e2ae17632d0739d330cb0609de66860850916678618cf34c2d46088796673a7285860887899ad6266ce9aa21e2d46196b2667486091f13b13b32d0f1d610f14233a9d982738ce826e61b6a26ece9821427499eab85e4a7a1e33c33cff46c4ec2ec9d8b5b3a276bcaae8382d4f51993aa745b50eab6aec8cc8d317ac884cdd56753957c1a2305d10d1684265a90839d22766a84895a0a3134116269a10e4209825e86a4c11d227655c7b9aa348998d5171133254728bc91660857c7fa66294c31dace87b8ef07a96626c759ce1967f8678539de2967386993341c5c4b48bbac68f9560ad0992f26aa4219e6086a899157304e51771fe68d991cd13367422cd507a9a6568b55c47706dd4f1a2bb8abace1da5dd630e6a9e2ae68ae20e71febba66d7bea0ad6442543544cbca17a5c5cd0b8b9a608b89912b54f0ad2f6d185dc73a9618237ed1875b566cd57242bc848c57caba9664490af2ce857c758c339c34c7798f41c7b8668d13fd3375417635433c739824a846d4f296296bc9332d211b33c52d231d61fe39c1c4cf3044ccaba0e5a5e92f45a4bf869877996355331335ad9905e9fe3bc32c9d9ee39ce50ce99a2d45e85e8aba0e32c32c559de3dc739821821e4ad0c33a5716d543)
(br 56
(k 9 14 0x17e30c32d230c30ab41d211212cc4ec4cc4d9664a9aa156354b503489b354528c330420e2765986d94a0e736cc125432c182738658e72cd130638d341cf50db18252b0a10739c52ccb1794ec8f8bb97950cd1061a76186599070d30ef18e619ea18652a422862665e452d8534d312b423617e6984d8db3041ea909861ea55c47d8531c34c63883b0a7385e4e708b1823dd3b344ad1b4354738739a22761eea5af21ee4e4cf0cf31c73aae47c53c8fb6646c32e99a0e2ae59cb78b3a9e9c89d8bca964e57b34c1863accb1074cc43cd52ae52c9c9860fe21d4f0db186998da979344c1083a664ec9c9ee2d62725e50734cef0f4b3a3aaec8182bf875aaee28e2a0ebc858d571d25ac34d07236da8346bf99d52c9bb0aaf8ec86788b13ace8f7099b3a5e4838f7083af256baa2f255cbf867aee58dcd0cf0cf5dc3bc55d0730c4cce719720e47c58ce74843d45dca53ddb550cbd15f17a15a908af9a21771e6a5b0a0ab8aba96f4921272da9855ec1ce90852a3e41c55cd150ced)
(k 9 15 0xb8b9a608d50c28c21ce2d64cc9c95742c810811ceb8820e3f8c22046e4653447295a10b1ce2ae4cc43c991772d64c461394395791335c4ad67431c6682b4236568f7132598cf14a40b3a3946889a06933a528b5068922568ce942264ed07494a3441dee68d11341a44d8609de0d2a19421ee1b68d9321cd1aa5085d8ed1ca4c84c9d210e1a64c8438fe15363c9b04c9364587786d8d226e6194a608838a1a6230436ca52b46506588d9a60cf46d4354c3482cd3939c1ce4c875af2749025e86d4ceaae18631c67ad641c9c855d3b17952c2f260a46678e56755719633a838a7a36af8bda7215f20ec299d3a49b0bd30a254614ad11b19755dcd0ad10229657c99764069254bd0c127456b3a10225459c5997a9c84a881132749a62d6060aa630d3341c186da8e915aab899853899186ab85e8ad41c30ce967430430a569cd28474a7277819e61aae2ae8f8598c311b11667a0e20e1823accf29c0a52f46919e272a99ee1d6274e750c1d))))
(br 180
(br 161
(k 8 14 0x17a3225687f93b6746249c85e9821862766d95a23e3827b8ff2f26889d8ff674a50d11890ff29e5687fb3a4887285e856af26d89c97933c29c36cef14f2f26798215a624d1295e50bd0d51341341b632af2608e082954f1fe382bbbaa3aabc95a15a2ae6093938ada84ccff05790730d3b2ee2eebcb3a668bb8738cb33a998a595a19d54c56891aee16ac4aae9888398908d08b2b42b4a5266266b5b3a17a6741b64495aa7853c30d712b4613123542b4b51ed1aa68baa20e0d50e22949d184184ad0cf2d41c4d1715c10cf9a6312b18f71160ad20e618d319a36d8706a9c557cb89770ad6254f0ef20e16a2b4e71fe99899ad6da86a8a95e4f5)
(k 9 16 0xcf2942f2bb99a12a12a5683898f1225e8a53d4ca8d183d5c10ad644d10d119a1de52af21a2ca8c8877af2b58af9a119133a59dbf0cd1ea42d870a55e459d8910f20e3bd6b32a61a7605e986c48bc9953bd310c70bd4bc274224cd4bc8d979294194bc91a2d608d55ca56d421eb59e54c4294979316144c42758117a4a9820f523c2f42f5670bd2cee0b6a13a2f51f0e516a98b1209130ade8e088d334ca84e9ea6a8254cf13a30a608ca96a1ea52838869033c7123cf51225e8225c11c12f47a99a9c88f8608c484d9ce15e39cdb087b1261aae3cc9795218f55cb5873a724c4d3087a720f53fd1b18e4bc8f89c9ceaf8979de56a9e29e33aab861a5e0659525a87f94f0f69ea795c1345891570c08cd14f3d5c1157674688a78f50e76057963c29e5e58f0f30d13dd235dc39c6891f624d31791794e4345890e7186ab92f3bc3d4bc8334d518b35658cf5302bf844d570c5889af2ab99a6085e4c0aae65833452af21eaa7a7229e30d2f1791fe60434c678db186a783fcd13d51b57d4b04c4716742c53918904d8b2224f50559ea38867471244d50db0eb2764c4690951336758114a608388af8ef4bc4c507098b0a2942ae38b3a60852a723544c49c88a12225e14a9c8e214a608d52d4794d10658d1704ce9e5624bd1c10c2b1e2ae4ed8b2f20d2599aa0913545e4bd16a294caa7230a1ed6153114a6081960e260a62152898f514afa87a899b02f486a8679ea4c4528c2ce91a09d704468e0a723040b2484408c22340b246af2ce99a29e276189244c31073127a8718c3195625312a426247c9116f29e2de838a7a3e1b6638e713e7a85ad0717e53cc30f70b141ccd34c31c878ab9ce14a9787aa3627683abe0549ea3357911f4ecef2b553))
(k 8 15 0x5995e53c5095733c0ba608679861c638855ccf42cbd14f31c3dc54c67a8630caf8a7a166d8bb8d318b08111abb875a76af8d685091a1de41c7ba7662c89aa60c12f54f1e53d27543bd9955c2ae5dc2a6cda7618229440abef29d51d56d42841e5d52b5c13340ad255d51530cf12aab94aca8af8eb15f19e5283ac5dcff20e15e34c5a99eafa8605e9a66795f5ac23441c73a8629e41cd359c2463ad5f0af99eb3859df51d92463b2ea9c157c35448c99745771230990991b6093f2c4a9618f34ca792f0eb39c57c264d341c1a65e99e02c97a2465684c93ae09de1d6918e71de41cd31861073bccd07b9de6a82acca9463546599e468265a904ca43049f9625530699d633c5ac52aee19e2f5230c3b1e2950755cf54e579))))
(br 118
(k 7 12 0x19e296659822b441da519e2344fd9d2ee30d1b57c4cca59360cf46cd3564484294ad2d6bd95f17b196c48678cb5bc38c2ecad4fd2f0a918922c6253f061d4718edeaf615a699e615f58c2757b15a152998274cb332c4864a7e83a920c32b4799070b50d35cc1c436c69a2634aa797a1a656a362f613ade93132d41)
(br 206
(br 78
(k 8 16 0xd31131fead95f2a6bc8619530d5262b793134c618eb41c87aa63fd332be15f6ccb88758a5262bc839cc368c35479a66a58b587a8ff2be99a7eb48898ff0f7136196af9aa22621e7f94b113354e717b0ff52cb49d61ea21e57d130f74c43a4eb36c3dc15a7a87aabe8387aaee2bc4c4c30afa0e898839d669a821d213f5ad310d32d632c7fa821fe998738cb2363543550730c41c0d356d074cc1aa83ade1ce36c65a1e52d1312f1072ee749d6a482ce9f93941c4e49f94b1074ccb59ee2968f85ad3f29632a9c8b5826ccb18683a667782e6839674cc879812422ceb483d5334fd0b03046aa669f94b57d59)
(br 86
(k 8 14 0x56c52cc4852ce73fc89ad256c9993f2d25acf50a93fd4110f0bca727aaa62824cc122ad9fe1b631ca552434c8786990b3129f95301c697a825496f52d310d313942c2f4c35644e45c4c79892be3fc4fc4e55365452d1314b4c5690ff1315e5491392d2296618468858e22d277a6624252d7913357d597543d0b596f5245254b06556b5245255f2967f86593327e54ca5a6229652429d316044c5790a54e42d2af8b593965c296619393bc4e50b564e5)
(k 9 16 0xa59534e57903fc7a94e5e461abe27e99835483abe6241ca63ad6988c7a721074cc61ab61073ac19699a62a9ad20d54dc57cb58b59329f8bca96186355690bba669cab20549962a62ab7a2d646ce5089ad619e8db4a2d654cafb0e1ca37aa59872f620e8d9862d61815aded0d313132c34d0716b3a452b7a20e20e898eb6944fc41cef177605594cd490a91021ea4c47118916b1c4911bd15f2d64fc716c43d4624b3b7a9c81aa98b7a0e27aad209cb52898ad9ea5a4988988992a622641d6717b5ac44ca99674e424498ad2f684887109c94b44c9891e0912264d9aa2d626cb39d2de8aa1875dcaf8ad89c9323a465af60f54fd710bd9eab587aad2d2a821d216232d39034891504bd0912642655904cd592827a8a095924457891a266a8b4899979564c10f51415a4ca8a0a620bd505b11135c44c43fdb1524186cc8c15642266089960419ea09594e42f4d51a62be7586a9ea3fd412e2139655690ff5245a4618bd2723a559181272302b4982ea8aa0e21794e44e5070ff46ccf08f1465ac4e44da0e6981c54b07150415539071524cb13f292152a08a99790d3505392c40d35ad4915b5045282a8bcab6504bd05ea82b39d2131075aa69996b5a45a5393042f2186272999793bcbd0c13a5590c309fad698877887a962a652cf52261deacad20bd24541355bd0cf2b627eac8aca7215e04cab67a83a55f3acbd5041c415930cbd3a54969421e39d4913327e52c4cd534c41863a5491827f8b48a54e45ac748bc97a1826586093216930cd50a54e5593948d)))
(br 214
(k 9 15 0x13f23c7f91f1d65a8b398610735e59c911b11aa624f558c1676c460a661825ab02b48e28c106955b2a69c8d2932624f55e426658d0715f46c6c41ea3896a27e20e99b4ac48d51a51796f45a9d2a48999bd01b53341c254c114712211a729aab48b4af298834d0719644c8d8ad96716744d390b32722bec59d62d21cad88994c44c4de9d2a08236999a625e6182f54729665825e3dd3152c2c68394b3d426698a7e11b6544cc77a6211b34d1351cd503897a30c65834c6da263fc75b021a4c1026669a0e1b68d97a2c61333d44cd31022d0758cc36c4d50839132623bc7fa663025a9d2a48898999d2604484f50693057107a8739536543fd632cc22669ace0ef09934c48cd53d5794e417a6587a9a526436d391ca0f52723887a93220e899a637a2f65bc9c8eb654e916925e3a5315049d1691692b65249114957c312a496908391b25e52c9c98648ac627e56cbd95f60410758d4915f17b5049117b4e41cede9955a45a4a58a4a66c0a26042d3920e638c496910b504db11b3242664fd07133504d31b41aa1b65a4ef30c354e71761391695050713969c4e58910764c30d1b34c1121e4b332c9d12f0c7272738979921666596a7a8a3820ea9a662d2afa82034eb3a82839a620e5055f4fcb185a55f1a6a585fc34cc3a0eb18c093f57d494c4ad)
(br 94
(k 9 18 0xbd96305ec9fafe74856a364e434d6753c5ec748cd9af34a235071634e5335641933027786aaf630d5928eb584684bc8f9310f45ac4eb8a3887788b0e74cc29e45a160aa619d2a481a68d8c30ef14f6254b2660e953d6f061a0e46c074b2ed9b72c4ac617b1b358c3a56f266dc86796f2c64fc99b5e18620e698e317b3a5875ad496c42362b29ca662664e54b098ab2b5897868d31236b587591b4cd4710f10f5ac63d39061b2e3551b1631c642d2f53c51cb58c30f51d634d071d626c61898b16a9a6626230d63075b169c84c4d50d55ad3f0c3061b129c8b1a5ea5843d6b31218651cb595346c1c6cb90b065b1ec4a5e0d363c23d0b4e54f6c5690a1097b8a2f642c32c8d99eb588596b3a47116f1963a4bb8838e90ab32d632b6c48658c116b25e5ec608a7b8a1c659c54d07624858e229e6aad20f542d7101963891a0e2639d2136244d5564b5054d072d66243a4285074cd4903bd934cc43d6b56463ca996b25eb4838ab4a5e3545c43bd5964d4b0898eb63c528296f49027a8eab129caf2189166ad859c67d3341c59c85a727a84e454d073d58b08f13630c658ad1aa4bc2d65bd0b1de3ac488d34e4136528eb46d4f14b034d7956ca7953069b1ebba72236bd834d39266b5a26312065a9638a5e2d22cec489fad65bd0717b2de7484e96b1de1a62448d35414b4bca92b5315040e346c6056b1de182d2ab22b2bc883823c508d2de89105aa7e52c4cc262b5ade266c494b32c152b193f0cb31239c69a66838e20e537a1632cc711426958946c152c08718d36f46f58907125e46ce52b42745a8f509993a348c98ef244d552456c32d6b04eade6a82d6989963550f075ade8d81aad89894c446d4f4fc2268da96a08ad8b316b62c52c8444caa634a2165098956c53c34d5b1c154c815e44fca7862d9f2d6778b98d3695594e5cd)
(k 9 14 0xf498918e30eada7253ca59eabc84c4cb3023d451cbf9ce1ca0f535465936c48624a99b615e32c7a9c62964fce72a429e5788992220e5ad311860c2236369ea6988396b25e1ea51c8f23e77ad210754ca392f34e5dcc48296c492f236a7ae208b186698c3989186748b899618f3a436d8964c11a74afe46d63061834d073d57911b2cc3fd1f14f0e721e898469fe74ab62de18636d630a7a7e4cc7a9de838bf15e31c9090f17718e41d6342c2fc41ce91ca1ca1de7498e32d7b13321e36c4cccb6243d4a7899a2620e618af34d6b52430c6d90b1a60814c4adb2a3fc528698cb13130c20461d312bc5ec34d392968986188f98e32cff11f295b91330ff18e528b592223652c2956f53c4fcb78b793f2966997916b5ed3152415318759cd32d2838b3ab61aa9f871a5e52c2b65bd0b0c71ce69a727aa8223e39c39c4fa2620e61873839ca130c6a85099647c1cea79a64d8898d518239c3fccb0e730c8d16b1d20a132c7398647cef041d4914232c73a6613339d390c729e26d3f42d59))))))))))))))))
(vacT 120))))
(vacT 2))),
(pb 1
(up (k 0 0 0x0))
(brp 3
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 2
(vacF 2)
(brp 135
(up (br 182
(br 120
(br 146
(k 9 16 0x1752de0c533c6586598217e6d8c384faea64aae2a6b19d60609ceba96f2c6050aea22862865952cc85a9822ea68471052aea2d460977324142ccac6ab98610739d331690c516356c57c6187f8db58dab1692bece99618b58cb38b199ac7857d69068aeaa99cea083058b16a2a659855ccf2a639c6d942166648af96f0d3ae639d5d11a5dcd106d2b46a8bb9422d43426047116a608c955cc30a919215f32cab986b18618a095f58caf187061b56af8c995f5bc282548c90cb2b5630c5ae66055d3fd3d0bb8c797727d571b610a1c6bb84685993e136ab92614e27c37e63c9f26cbb8c508562c59ae6668cf13e2ac5999a2fc1366698219e628c71aa07b09b27c6399a6d9420b3314e704d8758cf5dc738c757431cbb89b57caf0b398731ead97315e0b30c76746295e19ac0aba2b67385d85d99e39c284638569ce6dabe7fa7e13539c334758c30db1861b65086093e324cb0a12bc3ac304c315e7386d8cd1d6246508c355dc10af30212e2c6918e709f304cb3143fc192659862fc638af0ab8abad2dc8579696acdb0579b6c08638db1962bce759d4f)
(br 141
(k 8 16 0xc098617a3027185e9b61b62be61996a787f8344ff27c57c29dad33c2a4609ad36c0bd3fcd11570c12a4a78ab9a21d653cbd36c3fc4999ec48718b58ae9666785d8b317333cff156bb86785999a6aa7e18b58c58cc51972d613eafb3a53c186628cf1b6b595f0eb16c4387107118a498ad6740db5759d62c30c678db2cc3ac36d8b16613666b1e5e830d5f02a475b3aaf9262c667840aee0b315abb82a55f674ff0f736ccb0a999e36d1f5041b6568cb19e15a15a32cff1862bcd10d115368cc1061d571666198f3553d0e30a73fc1661fe9f97a0a908f142a797a5289f95a6d87f9072ea6685e56b30a618294af8bcaae61841cc310e3125d4a52d455cc50c326c1a27b8b794e4fcff0b58c32822dea9b7a4fc6f49f93634e4fc629075d4cd33c1b654cbd0ab952678674a930c33ccd04995733cc53ad49)
(br 171
(k 9 17 0x778bb986113314619ce17705e922292ba88613e3c898ac6618bf19b2165dc61992123214498c309f90a8599a7184fc56c971eec48ef0b19367384d93e15b0bd4fd4f1a28589888909b48cc314f1922fc6883c986549b60de25d5b0a311f26ca50ad1364f8bf36c2a67594e39c2f4bc99e0cd0a917a314eb33c5c4cd84da6a26ac495336c18a758509b6739da1420864d833ca71362b49f0cd192778a9036c8f26229e4f4a178cbd026ca54c42948f15a285c90db1368998618617a5185e9d617a7396a04f9761362b458ca536c1a4c31ce3584f8bf06928c5d85e98614a218569ce4785a54f176b3825cb39b6898738cf314d13042fc61829cef0ef17a618b99532ee4ec2f4c33accd05193e0a517a9a8a298252411e60a760572f4afac6619a20933145d8304d117a2f6568b530ce70bb8a2b1658c9894624c0fa4d8c11a25d82d4688a497aba8792c61366098667a0e13e36c3dcba84daeea283dc498a32464da763123356313b19a6084d99505e99ab58b54c40409ce5a85a8d9a92ae9795d429c284b5304b19d60c11526d93b0c15dc126204a90a93145d4b517a304e718918234453dab1775d49f44c5142b58d03c9312ee56b32086302624b5a622628984691e59c2d42f51311abc98218a31a30454828cc11c4bd0e72b563028cbd16a2b45acbb99aa483e8bd16a9aaea619961b61a22b4314a316a9d823429cef33468a8a0db5ac32ca74c4315130cca7613b13d2f5070b497a98b0e30ec68baaee16328c4b8a11a43bccc8ba9a2284c11312ee684234d15142857130cd5)
(br 131
(k 9 15 0x795d54910a4d84f93b2a67789d9450ce9de26c56a926199a05d5533345a93e17532c9d9532f454cc10bd0bd15f2d41c446982659861961969d98a0f627e4f860aa6153674ba986649d60b354c32c57a462822f42bd490c119a2bccb2a663cab18f04fb1e5e4649762f227ccb0cb182558579669d8ba9632445296b196a08af029d6b32d450578cd07d2a65e8a515a2359d03695a23454af2a48bd9772be2bec396b15f58d3b30cd102d46598629415265ac631e57a824d47153d0c30c358cce83c8f73343341f354ccd2c64d8bb986ba858c6186597664d6b2bd4904d9ee1262a64d982182618598ce9a2326b59731825785a9790cd5ac6083e9a2ba8608a958d4533c15acc8204b55d42cea097a15ab185a89dab60af27ece9755741ab57d7518f5a45d56350458cba89f16aa998a0a73ac11a499862bcc102f4c35d44d854ac62c65782a4c3304cf0c195e0a92ad131531832c61ad3b13b26a579661890a75d4911122341c4a915a2c659caf14516354cc130cd139c2ac29c658932c627cc30cb3342ba5e95e24656458c9319e2b263ccd2cc2ec44ca7196af85acaf0bd13b2bcc30af32cef0aead630c30c24c619222bd4113b4fc30d53314d5)
(k 9 16 0x2ee4ec33c5157714511a2baa0ace5785798e28a19ebb9ee14131c26263b12b18a28a4866d495bcb395b2bebc9950988bba4633d495ac2eeb583bd775bd5d098936262388af9d60e219eb596a2242ac678bd344292448d11021b32be1a2d0977204b597a668af9ce58c971663ac678574b51c43c844c812d65e98a0ef176af811251aeea4862869d4917a39d31166b195aa085bc5dccbad6a4a6aba80c719a1ee216b39b632dc126a31eb88b99a2a293b0b1b02a78678ab1ee1a27787b9761365dcc714f1ee6da7eb59821a254c9d8a998a5146746282853f3355d0db53c36c638cf0b195e6585d8cb3155f02bd5d28a50424ca733c15e5395d29e738574b1966658d1234146498af0970bd28c21c518932bcdb09332c564ae95677819e30cc28db57ca9836cc33443345eabaa0867437a3e85999aac973574654d10cd50456caeb0e9f868a8aba86795f0db19e23e1765e88f867aee63caf5645dc6388f85098e669735753f0930cd4fd5b18f58c47d4f0c7a665d4b1aa61a1574688c7ae2a282ac574af3dd3b5acd5)))))
(br 162
(br 106
(k 9 14 0xd30af244334b914f30429e6094208d08d304b902cc8d24caf0931b631c6892211a2445695d34c1cc574910a12bc5c4ae9721822d4d12dce70bb0579635ac5f9462ecb5b1e2c6499f22d6688488db0db0db3357118e0a333a489a22e632c2bca312618f5046896b58cf906d99a15e41cb519e1072bd6b574b70658ae956578911c429c3e5750ad13e29ccd0b50f961ca7aae57418f4fcd09773356b34cf70b8a6610ab594f05095eae8d1113304619ba0cd61cb58af1570da0da5991a15e39cababa0abae22449f157574b59a6344e30c115d0cb09faba508d12142d6a7982578b98932a609fb065dd5d2a6bf975079097305572e441c6098630e5fc69c3459336c5fcb73421a65fd8f1535d461d572d615e6cc5b9a12d61735acc75749115317f3424fda716927e56cb70db41c216b8953276ab8648c35dc504ab987266c7827e4394e30c2149318e5dc5b87046d2b40c64cd0b1b624c6594214256c24c618b710e448449773e45dcc128d6b334ef)
(br 96
(k 9 16 0x2ce978638cb186b58979667f855c9f0cb5ac5b8ee2ae488890d21d4cd09b1b426cad1ba1ee0da3342bc295571362854f3e4610ad1ba378b5a662d612209a528508da7c9866d8c193305c8cb2d427d330bb1526184788d1222664b9a283830d7916a11316e429a29785682e4d361c32cb50b9344234548b530d570899522e54f39c2ae2d53131613632c8f0c329c1f26194209d93eab86996a4bc2ea7c9772de58cc361c2d41d44299a0ee46af22f236cbb9531a72ee30c136cd9b6aba9e758b9868aa61ce998a996f30c32c186c0a9e31eb2883aa62cac3854cd119630d775ac56c999530cb2ca54d6b29ec9828d652a6bf82856b2b6ba869c8593b2a619661d7730c27c648ba986bc86d90b0a530d4f0db0b73356b0ba98633423c9108f29423c9b345573bc27c336b5a9e13e60466d6b23eb385cc9f186838bf9ce173302839930a12e6b5aa60a9af2548d14bc18162ca918b4847f4214d10c3484a9af22ce0e766c61b429a86d8c311339ca9ae2ab8b98a9a3e1763356b11f2a65ada71a729e56da52de1de36c8f8b5ae64ec73b263364ecb991f1cebf8b396323e1ce0b939d6763cb993b2d633664c64d9954d0717d31e54cbc86655362cb3a5e13562c63ccc8cc93e5c50709f20ebc866d8b17159c6d4d2af226adc8c981d5a52859936d57804342d289ab7227639d9915331e0ba2d53b0cf17d36c5dda555c6dc2aedeb1e4d5b95e425e7384995315344c69854d0730d5759c59c37233ca934a2a6cca361362459304da0e58d7f19b2a630d5747e151812ce342dc86e58b1631632a663dcd47c69d6b6642845ad355e419e9ab5a34225c5d8abade908d15d4ed)
(br 186
(k 8 16 0xd30d339cb507396a6583bc850e48bbb22505c915e5290a12f2bc910ef31c1b6429763e89785b9ce1ceab8cb2d46449f8d18c8b0ebb9832d61ce59d410a090ad08bbb32156bc8658ef09739d692b4d10d316b32c3066585a8ad5dc32d6b0d1b0231c428bb4bce307b9966d832cb515761ceb3245dca985a8bbb324f8a730e081665792822d6504db06996b66454c27c69aeea48cc95742ce30b52f2504618112659866d9f210a34cab83e4b71366d9a22b65aca98618a9ad613e30cbc9a2ab9de66839d072c6056a6ac892155c1bd27e568cd25edca921a62d4668e6b22cc852456d5720e5a8a49572b45c8d11491a266af20e762c31683aa620ea49661992926d85b84d99a67826d532c61368d98e1572d4569a68f84bc6649aa0e678db12f3246886899a31c55cd359ced)
(br 206
(k 9 18 0x758faae8c31b619634c7b89f97f2a677ad61d60e361ca915e3dd2f0294718648b73bc85061a0e1bd2d25b9ee38c9112f20e73b0e39c54d4132233c44871037a0e46c65ad20cf39c850e736c28c5a48515746c294b4996719523e84885187399e5481c8488e21d4122c890ad08428324ef184a5057a5e39d692b42142dc7192239c2d242952469a215e1c4f90c385ba661760e263ad65088d0bb0bb4cc5785ad3531c6194a0c9166618a4a66568598284cb16e234715740e28988d10723616e13638cc71760ce2bc38996b58fa3061763eb0e1071a4528664579691f456a26226389a23920ff5ac5d1873e4a70bba3641d332a428432450854ad63e8b58ba0af2a48d0af2b52108389795720ed1b226a4d096911b16e6842a50757460c60cd161c2943fcc79522766894e2ee54d330cb0bb284524ae87f952678ad0659525284bdc9344152638e49a25b89f86895e3dcc95ac8537432c3e4db1ee1962dcbb9de1567183e51b15713127eb5a922d6c58b595341c2a431ab59f2d096929c74454da92d26855d14910b32d330f90f946c32d5d50427c5082ccff23446c0fa4f94632ce30cb11b196718cf1a65482a46196e7c83e57703b96e24c548a1192ae82857730ceb0c304496eb58b585b986839de1ba16e4485b8ea1de489a2248699770a53dc29cae844cb7345570a70a70a761ce328214a38cd11d69786d8d317727654c54cdb3bc574eb41c0a714a3b8ab0eb27c8d1123443ac9b0bb9ba3ac1dc892dd1b21413e3fc374cf1865489f95b1ba90830ce3266152b5a921926982a4e3266504db0a72667b8528ff16e36c5dcd09ee25eb49a216b1a230d5706196e36c52a0e5a4ef2b4cd)
(k 9 14 0xc3a5e13f55ceb1ee34cc90e725e41ced0a11da184294c30cb0b598e5085295e3c8c90ed0cb5ac59d070ed4bca93741872a4638af4bc13f3b4a915e83834ca932c4bc7396a688c785a85a9962e4e717131e61d0b2a666c3dc5b8659923b41fecd9533756b0ef1da0d127e768eb2a43bcb9054cd136c1ec2049f3ac7799a1133445c9ce33639c39d1f2ce54cdd41c59c548d15ac344af2f2718eb1ce2ce7681a2c795738c374e71d6c38f74bc16e2e45089b3ac25e2d2529a266ce31331fe1a12a52f16b25e678b596e54cdd1531ba31ea092f2a65499e336698698a916619e7196a24219e408d33342d45cc26d1f2a4c70b331e689da8d90a1ba684bc9312ce1630a9594324a95ad4938c15e524e334432627e549a23265a8bb39c63c2a4738cf58c2d5493b47ba5e19362c59468af206d922724d13dc4ccdd069b26091344345c92a45d9ce10a3c972b1867a260ce6193f2a462c6651f32259c9115b2ce5d8b396a76a0e1a20a538c769760ed3442ec639ba34c6db260c8b7a31ed09da19b36c724ff1da6e9520d095256cbb9c63dccd46c0cb5ac2a490a5e10aab8be9a152461c2856b13f1874c557324e30c320e13f20e66ad6778e7073a5e2ae2ccb2b8212f1cec88d0a8231eb4ace68866d5714f25e55cc314f61c18e61ad630663c4c56b29c41d330c7ace689baf6861d7d33663c33676ace226d381c639d8759c9f8f74bc25e22673ace53d7f0839873b452459ccb38c778f75ac2cc1a2c786789f1862e5812927185acb73dc59c33c61a3e5cc2a4a795b604ed46c2a4678cb5ac7ba5e32632697afa20e5ac988b5b42618c389f9de8582d57d1527387b98737e0a913e718719769782e4e3226738739a630e85b1e1c646c3b4d30d339c4d4f766d57714ad)))))
(br 102
(br 164
(br 136
(k 8 10 0x2c655c30c61d6f19d166688c3ac66e8b79b616f2c62eeab98614eca9793ac2343c88f98b2a4528a98679a6b786783ad5719ca1059a0e19eab8b7061b4e4b8c758ced0c39860c3245952f210214a30852b3218b26c791bd2ee509da1da6d8bb8d3244528a167427c91b165e45ac69a6271aea1bd33c11a61a0e19e34d230a91422cd770c3a461425d5771772cce31a120e48cdb09b2a44893e30c61cbaaee2cc26cbb94275833ac59870776645991a0c370ca13755d)
(k 9 15 0x48427e908619ba8d8778bca4283871a5e0dd1de8386d8f91ba8d8cc8c31f2ab841cef186375210ab9c66052f7b42a65acf90f92dcab8654a09f26584fcb712f5dc2dc2251f15307947c44936839da07c96ec78abb364bc41d5315316e4bc850c514232cc5aee24650432d7733654c9b3ac6b4bc88d8cb34c638698cb5dce30c32465ac30d7707cad630c27d9b0c35dc9199617aa99deba9231a638d3f0ef1c636d572ca8d93e1ba9794e5dd8705694ebc88391b0dd1d63bd5730c5bc5bd0712f5dc5dc32cdd55c37471a7e6889f9771530a3186ab93f41c31c9f8718a3166bba5e768afaa63e46d8ef0c938d6b1570dd5ac97b0e15f41c97866da31ba61d570dd236b598613f41c34c9faae768186b5a0e99b022ae2465ad07246b593f2ae5dce309f9a26d84fce324641d870bb986758bd96b30e15a618b59a26e861d2f3b52104fcb58af99e718af9d61a15acdd46c5e455d7b2fe5dccb1a516b32ac38698c319e5fcbbabe1773b4758bbad63759b41d5d0cdab263cbb8999792822defa9232eea98ac9961d6978719770a98bb3b465cef41c3bd230db1c6678978ef4c447cbb848b727cad60e4b2a30ebb85ddd3575d12f231e5dd990d11d3392b58ed19b31ec3852b2a5e5b90eead6c0aaebab3a0e9b0e5b95734ec398b1d638da563c63db518f6b45ccc3871a5ecaa7e41c15e1d638dd323ed49ad32abb855c5acc3a7e187345770b73b4896743ac1d638d8f4fc3e49197d35a2d69f8f20a5674c9604504282ce8c5b5abb88f8df977674d2ad62ee6fd955743bc5dcc59c60892dced0e333c1872dc65aee63ceb0bbb0e31ed1876a3e83848d773e40e375cbfb1e1c65fd770d3a825dc7699e9f8ab93f11f844bbb2aba8c589168561))
(br 157
(k 9 15 0x539a616e14e6993e0bb29cbd08397a65827ca096e2c2608569aa32c304a0ad62d60b996e4f9a226d0736c0b4ac256aae1562c2688c341c5844d8aba9e19d5842958d344c112312334c498ccad636cd53e441c56cce996186568538b70b714e5985b9967f95715230434d812d221ab095329c234a98c7ad258cd129e0db41c27cbb96eae9ee6e869d5d19d30c0c1215c506090a5385485b88915210a6094ece8bb8dd18261aae16a674618c14bc19662858c86b9221aad96e2c627eae9072cc4fc6184fc8929c4fcb4891504574c96742c6a0a5e2ae1a5434c6a9e60ac20ab952619950a75e43054f0d319761c69c59ac6aea2275853c5396b33214eae9aa199302b59821ee3543141e462a7e56cb71952d650427e5b8af196ae82bcb715a68b3a33a16f23cd10d1314c10689825ac27e6896e2d6aeb16b08ce9972d61962ecd1169634538ae9866042eeaeaf63069fa0e0851f4538838d154c33acc9860bb30cc10539aa1125684f8c3304d355cef1770cbaba61c3c88527e58d0719d0bd1662a458c853ad2f18d09f96e5dd211630b72ee9fabab0831a58d215841a2ce8c592109b6648f05d29ebc84d977315570908bd152758479869786992f2c6604bb8c35acc11632ae08d122838ab8c10aba0e4b952294574aba462ccbb98617229c102ae96675855d232b65dc2fceb1632ccd3444ed)
(br 159
(br 118
(k 7 12 0x18133a5842dd730bd60c16eb08c0a4a1a63ad5720e18f584608cca4a41dad2342c2af9fe57c5858f2dcab8c796118157c57cc7aae9286da0e34e48c316abb1e1b63ad5f18f47cc111b11b2be2dd9d18149447d7560c9f0ba8afa4a5e91f19d23e58c2c65eb1e5ba821a611f5d41525e8679a619e8f9736751b15f49418eb9ac2067b3a718d355d771633061812f423cb398b55c509c61c6366ab8932ec2b6c79612cc2cc5d8c75cd2f)
(k 9 14 0x16134c7f96e4bc16634c4996e8d90718211b1aa2ae3545ad611f416e55cd32c660d4f058d575d42bd610af304d13e4db06789355c2d6608b5aae5b8b5a0e4bc2fc5948f8c72dc2dcbb0ab17e2d6538ad34cd516b20e354604b998f163332b2a4a3665ccb1aae34e10eb58d3ac62d6c597308763cd30a0a3e10eab84d8b32f4a78b28bd58cb736cf705e8c949423cd51651654943dcad08f3544b85e89b41c69d5736c0db584d114e1362ca648b292636d2509714e6aa4629e26c53caf2ee2d648c3553321c15c5d9921764996e1764cc1a324cbb96eb084b8509062ea5389319d4ccd52ae859de1fe36c6797715f29c36cb30bf60c2f46da0e32e46d5d2ae08565ca76745757517b2aeb08abac604494ece8baaae34e282af8bfb1e2cd6124cb70a12ca2c25aa5e15748c58458cbbaaea79821b626cdb21c29c6d93e3fc58ccf25e2ae575771712ee31e246ab94237e5dcc1ae610e58c648c0966b290a0b758c5cccf1735dc2ca5bb062e616629ca13fc770bf31631e36c9b18331e538918c18f65087f842b064bcb30c18b3575772f411eb288db1e11a27c2dd8f75cd9863d2309f36da708d2822c2b29fe11e11a428b760c23c429614bc93494eb0db19e2ee61ca793e302484ccaca1576746382bd5f0a158cab8932b423455da315a62d610ab17a2be11ab096a31618b27c5eaae2d62f55f29c5d427d69169294d12152f0508b333c34263d5f27c5ac56863c9f2342a4a50a924d2f1b68d8b18b8966574bb9690a757d9d085604192ce98e5e8694850ab23c574b32c65781664692f214bbb1e11e18f5dc6d8c90db62c9f0c7a1a3243248f2c613ec5a5eab8868c6966166b18c91816f432459b32b2a4a11a10a5082448517f33ac697a18d42cb184358d695651a516642c1dcc95dc25c5acaf94e2be579632eec785795d21ab08538859de36c0b9214a72f4244c78c927d57354e3))
(k 9 15 0x66cdd2b68d85e8af1960b3b06c098237619671ab6928ad8e31ba888659115dc5d4236bb8c11775d41deba8f7182b497a6045dc2ceba84f9a658c639c61a66ea221ee30c77a0ea9a664c446c5dc33d6b1f26a838d1b2b458c7151b0e49f233cbb9aabf8355634bc58c1d6b1b1e5945bd7749454d9d067479685610cf0d093163d630cb3acc5ac6d099e658d52c6988bc84c58f58ceb0ef1d63b5771771dab397a23eb086755f163196599a21c96cc6da3e63c244bd079122ceabe31eb59670bd07932d633e419e2ee7597a0bd5dd1b1aa17a7caa6ba8b18c78e34946752f0ad10d2e4d517517563c5fd9d57cb19873ac6715e34c2a6779b618e61cbb9c63dd250c79d62c671a5e5e8778d347c7faf657cb0892b1a2ce585831615dc3dd2f058cd56e42cc869775857f0afb8e65cbb9675d42c26da3e33665c6ad7f2f65dcadb3a65ad22ee5ac5d433c6d8679c63ac33cad867aee13675952cea360ef15b3b51f16b0ef47ccb5842dc5987b99e1dead83c8915a4d557541))))
(br 144
(k 9 19 0xcb0d141c53cf71b629e718e71890c518741d5725e5e9ce1ce5dd7509197a5dce30a31752dced05085e9572dece8c5124dd08d1921da5a8488b5315611770639522ece316a0a916aab9611812deba9da0da6e95a618658c50b096e4bced29466caf8c305b98a16e52ac219b46c5757728c5dc30d1b5d42c2af8e732c1755e4ce97a18664a0e1ba2a457cbd1da979d60b09921632ea5e99625e18746ca9314eb0c938c4bc659ce047996718e73445dc979da7fa920ab9c62ea304e7344c38b50ef10725e16ab0b2a61cb595e1522d46985c86d98ab083bd571ce34c3746dad660815eb59b68da9e18a1ba16e62ac246c24cc1067abe0c92dc52ac2067ab65485990a8d85492f2ea2e6b09827683056153ceb0768b30739da608649d61a26d8ad1c6b08214548548a49762bcd138c2c25396739c75a5e1733b51b3fd3f1930a91d62d50725ea98698ef17636c6196306e8c11f27b996195374779650d35dc6196e1923dc3dcb90e731439c7b9a21760db19d5a4d11da4285aca717f3b461b4a17639c4b96b09753c618ed63425d630ed0c553d6f3042bc488578d11d63e88511a18a5c8a505749f186759920c9674674d116356cdd1631a6768a78a71633b4689825b830c658c139cb50b70629a2778d31ba0c1634ed16a56ac219615a7787b8244a90c99ee4d8769761526195a6d87b96339c3743146195a1361de568ed23c5a86e8ed28cd30b19ce0b9224d305d9ce6d8498c33bc39c2945e9b67b81464d9ee34c619ba2d4b709b0d33bc6e85d9ce1b61362edbd3b411e62dbd2f2618778699da39c314dd69439cb53055705d8b73dc768618a91821a2558304c52ec186ab996738374609da3466299530e5e4eb4bd3b)
(br 96
(br 198
(k 9 16 0x4441a258492ad25bd8b125284b384ec5997926a688ed2d25d499ab213634644cb39a22c6047abed18e259cc30c31d69285e8d12d458c7685aa622162ce568a136c58cd319e1a65a9da16b36c5a9f20e221cb19ce61811ecd827ca543525061b92c382a433c854345c98b0db23ced0cf19610a5c96a75a6a0bcba6c793110d6dc2be658869b65e5a30a7356ce86a8dd1933445a8869da0890d57745297661b16113344344d30db3b461ade2f21d6698d50b5186738869da1da5e4b59b614648c6986d9360e2619633448f4ed570b7839c6d8a523d577045bd1f0db1ee1b6758abade3550d035626c75a466d85f9670db434d319b64d572d69a836c735a155caf86dad6b181bb66d812d25dd251c939cc48cdb261671425e8afb028da66a78b781c4c355c6883ad57494495630e71721ce5d4c31113acc085c8eb1861d688ade0ed1de3e4c30768db16a4790d3ad574d43bc7b8c98c339c30d770ef1ce30c871360c336ca54cc4cc36d8153c15734c6aaf22d468cc98478b35a4b7963344a78bb8afaae58ced4ed5313b0dd1367f8b18739fe6d8b19a61b659429ce70769665c8374ff26c344a50538e73fcaf06ead61b67683dd231a658c598b192e68a76b089790711b29c30a5c4ed0d32d5611852e2929d608f36c58c698db2e44ec9b16b4c424662c34d0d3b43b5a30508c66052509305c90a6996a75aae2ea0af60d070b326636660cbb3267686895f2ae0d157d616fc26c578ff5ad590eb05d1f26d8d506d9ee3b42c66d9d647827c699832ee75a1a15e20c4d8d347c1f26d90b1a62bd6753d3f)
(br 180
(k 8 16 0x2ae7b8bc88714a778d197939c6d9a33dc6e8839a32f27784b9ce3585fce71ba598abb0e12e15e778e7314664c78c7957326a995f0738dd2be584d10e755dbf073aae375a31a3136c394e2f268c302d196f33662c6eaae1a25286eb0e61a7613613e48d5f11b2c21ce2a468cf917a1bab3aae6186d8e71571573dc778619ce478b30c359cd10779aa186294428bd36c2ce619ce15b39cb308517a75a4a9e86cc6197739c6ea661de0af41ce71fe1fe29c4cd5f2ee60c91b0e1612ae53b460f72ec4b854ac6266ac86d8e73fcd104f9d61fe7387f8eb60c3ad774953f0dda76604a98dcb6e0eb4945e51b17964c1b647aaee086e8f90a911b615bd13b12e2a4d10db0db39c6e8da62864ce70c3196388a517eb38bc8c50ef18a36836c8f2f46eb4a1ee2c2738d31ba8f848ceb4354f)
(k 9 20 0xdb1fe33c3b5591730c7176344e70e71a277839c5db0a7690d1f25c86b48696a31e56d25067a1a769d60a14cc868ed04b8285355bced1de12e7398617a1796dce7176898cd9d64bd5305ad31061d0d6d4eb4fc25c9884b8cb30c7589886d82b4892ecc30933adb74d44c417a3466da6a2ee7798626a75adeab85bced16f3ac17a4456f2ce61861ad64cc9787592511169cc497f12560d9330acd95336c7789286db267388d9ba9996b53cb28618ed064cd3a4a6d8e70eb0a91a936ce7444b59a553d630dc860d8758cb7a6ab0889933175266618539d63422fe167494c4b429986ea363ad4f57c0b939c1ce4954f36c778dd4cc98ab625e30629c618a79da4bc1eea78c2b4eb0ade0a725eb7aa69d87685a8b39daa99250ed0769d6ada36167495630b35853d0b32765cc2ec694429d64341d62cce70e733c6996a1d660d25266ad8ad86d9feb58c3ace24a24a61d610dd5ad650ed0eb1b692ac62663e46e8ef0c48e73fced0ed08d37434cc396a75abe30e1b960c629632463ad2516134c36d1b0af1b634d6b125236216b59836954f4fc18a1d6988b933c6485e8f932c33c73849aa669824618a9d9a67584d8932166e84989e9a644c5a9ce36d870b50a98f918a9d9d6bc96b06988a15a6497908f1422d42846591a2f4bc9d617234c9a8cf3e414e5e850b0e33cbc8b539c36c1c4bd34a1ce369ba6182ece713f1a726a6785d44293e6d8c30bd39c0a562cdb4f4979d692833a3153b2a44ecbd0c795f33c5c93b1b6868b1ae237aa986f5992ce9e839dbd0e71b62e53b09f0dc8ea19e5eb7a17a5a9861bb434172dc99b6f42e5750c52d4eb4d4ed0b919218a658ad89d8f2936d18d3ac6136c98c9ad666cdb0d31865e4ef11f0db434dd13b38218acd8e1b4e7386d96b59d4f55d81)))
(br 90
(br 174
(k 8 12 0x5c85ca762ae2aead861aeeab8abab62eab09960c32b64fd570c527eb9a4a0b31894ecbca6a2f24ec6196e8381a6599722ae8985ba766a9ce2ea55c2cd612ea2ccc31732ae8d87f9461733fcb733c41c8d98e32446cd33b42f2a4892b0219619661aae19655ca30a499e8d8ab9aa71869826cd35e47187d0b713f494a10929a641cb30548f75e48d8a1050aae56ca0aea6586786788111a24ccb06990256d751422a4cb0549534d50739c292584810e21ce4896e628408584d32dc19e508bd46ced054cb318a838619962f2525751571774fd25324eb)
(k 9 17 0x17a0c32366792f54c3fd3f061a6aab8528c30b734d490619761aa34d573121aa55d990b957caca620d5564af0d13fd3f0c78c79721f24c5ab57c4c53f1b759d4103451318634c678bb8cf1865daaea48628c3326186928d525ea99ce1aa2ae5253113f3fcf702f463a62a4967085b2a0d54fd3305dccb5256b56439c988b957cad8bc85ea621aa2e452a7e21661aae2ee0bd4c5574d426263d5f131525410d50bb30d5338c0b925cc50a08e2658c9135034c8163c4d5572f432c408ed5242042054931427e54cbd069b0ea491209a8c555ca990228457d417242f44c45eaae6489209a9f2ab8c92b220ea984485da7e76868cc52f23b54925e0bb4fc64ab6cc8698b709341c9782cc4788696e7398a05ba5eab92533c913ac061b0e56cc555c25ea995f2b60c34d5575d431e41c7f98a13e31cb719e9f861cc915e19e1312f5572a6ba8d18479922e4569254fce30624c50c55d5070b32262bc44ccf2b45b833c5caae6182e55732cf90cb097992718cf3dc1966483e426cbd41cb0853c93136659250ad2dce70871367b9a62c2153525750d353c928c38508cb1613e4719ee18924a548b91f26986996132418f2e464a6a4bc68d535d5570c524a4bc24c6996e24a4bccf1572c264a7e758e28cf13527e33c3143accf62427c624b734d57039c2a6618b933d0716e57d351230cf41d4927eba8ab84fcb361447d4921ab08c385c8c918e38c67a7e0cf1d6a48c75d52f3b581))
(br 174
(br 72
(k 9 17 0xb3444af2f42bc639770bd494c302ccd318e88972063889584584971666884ecbb31434c34c619a2135344a90d10af34cb91354d469963624ba89a95e09f2bd6117662a0e186344166699722ae16ea798a9291139c17aa0867a7e55c27a57a2206d2bc4f8559a215e5e85653b2ece711331cd50578c72ae5e86889d8a795e6a86aafe176ab82f4a91633442ecd541c889ce6d85e8cea0e17a5b8314db1a69d834cc515720e4448f0d328c5b8a108397a549860c3494ab82da0e68823e698b72ea2228397a2c26297214e2e417ac59863148f8c705dd234fca088f8b5aee9d94f2bcd53bc33c222495b30d317e38d9d1771b6c3b1620e24a698c32cc18633d1124a5085782cd7734e738499411a74fc9da0e3121775d4c496e13f2dd610e228d571530bb96e54ce7494c53ac32e5dc2dc2f4c3172c585cace9e94f0b317630c5c86997a9d8698c3a2219e5fcc558413b34cbd0bd19e5b8cb9a22c2444b90679d662aae0889665c84d85d9665e82a4b08bb39cc50b918a638618b914158ccf0bd19d39cb98ab9864ecd141ced)
(k 9 16 0xa08898db17232c9d99b2a61962f232ceb39c61aae14161c1cec38f74ec3dcb915e0c923c4ec768e72ae52579166126629d61a661a0e0e333cbb89d9ba1773ac6d8e704d4d33accb06997a3146d8dd0e72dd3b07130d570ef0b336c36c579ce15e629ce32c3b4cf1a61da34cdb0853751306db3e13e67cbb9922a63b4648db26c1923e98a758738c51923ac19ced0af504c341d9d1492a62a64f94115f067aee9f9530679771b65e85e9c614226c284c323e7687698aa0b3a8d82f4d32f20c39792f4eb0679265e4b91865b87f8c32762dd6b0bd1de126628468bd18a76839cbd0f7374769362c62c67393b2e417a24c524ed61c698a4ac68981bc5b93539c388ef2bc2f4498674dd4d45b8c30dd36c5c8ed14126a3322bd3b314eb41c0cf2eedd8a4ac65e867861a3e27e53d810d3186ab9da1d61da5c8c536c688b18a999e17a6d9ee1b610a768618cf1da639772d671865cc1a7e55ca987fa9253cdd46d890695572141773ad3f6745e42ee9f86d9fe30ca9b3a1a63366787f8eb36c1fe4797938c55cc3604bd1573440c95dc2bd353acc5494324618a795e10a2f40fa5e9867183e8325871a52928d8af2842eea493b1493259d17b2c6c583e966758e709a8853fc4685a48d2ee6181f4c315e59c62d6308d2b6599ce15e30cef3441c45088d04ec8934c8d9362cc59c9dac621ca786986b11e1865085dcd32cc30d633aced153055d8b18b58c58d6768446c57887624624ad9663426f5814f499856ce31de39c75a9e1de3b53b2e511))
(k 9 14 0x61c61b3a6ad4119d34c0af504e70af3ad2f2221863bd250d59d61d6c78bb9c68d81a6cea0e236c4868a5e11e92a7e27e0e7342978d0865b1abf871b260eb12f38c4bce72f43164bce73458950488834431e5e8cb3ac63ce35052558c27e27e38d2f3448d83152f13b3442c64ed072f4314978d16741d6699961c631468a36a0911046c6997a3142f4c1a7e758759fe92ab60d9a826541ee5e8d163c99b124bc30c628999ba4bc1ee9d9a23259d0b197a38d250bd1ba8d899a22a98cd8758db2f43dc69a3e1b61b61a6324eb063a1a7197a9288f96e0db6cce29891c118a9295b32c2f46882bce731475a22a783749285399217a494b398622607139cc32ce68a7a0db39c1a2ce87bb16315951630cb1de39cd168c34c1c43e4ad30d790db1d639d870eb18739c6e832cd117a324f729d3b13b1310d125ee28b1b121a214e42b3aca8698ef1233ac6d8e361c17a314979d692a7e0ad07c8e72b4c52f24453b1636246cd7753d57))))))))
(br 162
(br 133
(br 151
(k 8 12 0x394b196e5dcb38cd0b72bd6b0e9167394394ab967294594af2d43945794e16b29cdd07296b14e418bb9461ca5983a54158ccf09f1961662ae498bb8de2949716929c5dc5dca51665b996728304cb374c30bb96f5940a5126728c35256b1ba173093594294cb39567141186b198e2ca31630c30d490ad29cc3853b2eb583354117730d631630c994e326b5826249b5661b021772d62d6c59ab33424cc35945dc5dccd2c630ccb59c0cd4fc528529ba64ca70cf18b294bb96a14a374c355ce3)
(br 156
(k 8 13 0x59414abb8bb96b56c2bd4f0a32d6c399a19a56c1426699e2e452aae1c619a0b7334f9182c38c0a9e55cdb0579aa32e33a539570af28d8b3e45083e98756c16e14630cf91f5773341466d933056942618c71960d6186508a7334c13bc56c19a658af38c2bcb998e166186529b60ab9866d9820972bc2bcb330e5d4609aa0a13045dcaf33cf10658c726c5a86a94f2bc61cbc94f3045a4ab95b29e5c9ce19602dcb927456966698cf0b9304304678db29414a5d8a79821b6738a095d33c9b1332ee594b58bb8cf5745dd4f2bce9)
(br 171
(k 8 17 0x4d84d9762dc13632c7395a38c6a87199a1aa32cb918d1b66086e8bb9c6518bb95b34c39428cc11633345dcd32dd4f16b294294971f2548bb0a51d228cdd0b59965683bc719521365d99235409d3949b0e91ca5296e0e51b6be9720a95ac5d4bb09b28ccf0d516314638d5b27e3743bcb70b196e7c8ae8ad33ccd1f409b33c6086e8f90a333cb739428cef0b918226ce70d314a0f126ca332c2ea61c2949f8c3b2633d670cd5e433d6b2b419e669aa7194e052b267285dca538c38cd50f930432ccd0c119a3e4d30e52dc172699761c66786a8d319e1a66089b39cb50349ca09b14e28ce532c2ea146569de38c2b4cf29420c518a114e6a819e6a8cb17558c58ca3394971af0cd35e2ee508cb3bc47ccf1a62ea6a82684699633a508d79774f4569e2091284498cb36cc10e50b78cd394ad0389625b8c11aa6e8728509b62ea0face93d32c32cdd1711715dc2858d2ea5e4d53e4c3)
(k 9 15 0x17933cad05789d0b34f4cb176304648528af1967184f4569223165c8af2ce6996a0489760e3192bb8b999e578fa0af0c92ccd319626cb55743546d8cb1592f25dcb795a1966ea660578cf1a6394392b436c9d06995a5a87496716a29c56cb38729332944cc5a9725682b5672de61830c569e23a46196633c5c8b394a146b78529de1de4e9ca3e8c89790e51633e57308114a3e4294e309f36d670e356ccd32c2d426c394669774cc5cca716730c2d49d32cc105a9332b42b432d6f30c1ca5699a1860e2568ee99a2d2d69711f4d55d43345a8c78c797730ec594f32e57824ccd14219e618ad15d2bc6eae618d0e52b4ae95e10e5dc538488a13bc15a489ca3e4cd0bb375650f91a7374678b181cad7b4ea786d8334f908f294e51bacb96e13a56c0fa7294a4c46e98e18e14a778f104794a728989aa35e6786746a9ca7c86653109d674509babb8528f90a533c1ca528bb3742747297514e34ccd59ccb0b2867ace53cdb1a615a6387899608716e5085b95e32c638a73bc11e3342b4c72bc538334a732ce50c7374c105d98726c1962ed772945dc2b4ae9aa27e6482eccb2946795e0728dd32c5dccf26c32c7303e9220c2244a795a2ba5a8c10d3274af0af13a3045d8dd0bb33ca52dc1b65f8e309d09d2bcd31af0ee6782bccf17e14229e579b634c6083e94f374b721c2ec698cb0a533d673a56b))))
(br 154
(br 131
(k 9 18 0xfa68b3a2b433ced0ed36c6742b49d3742d6678db0bb1ba618d31ee1a20af3457d0c332cf10d6a262d666cdb17333661861aee768234ab1b62cc33d392ea7682ed332b415a5a8be92a6989d2e416a678d118f0ed2ccbc98227423c4e9a6898568d30ad3446e95e15a4e4c884eb3a33a655792e213a6bcb99911dd6757719d15aba84b8af1a633a548f166cc339d6704888d6743458d13a2e41ce9984f8569ce68839d672de2b4c30f115ab585e4c3274c10c71752e433c5e45acc316739c4f9b6608234c115a214489a27682bd3304d982769771a22ee32ab3986182b59baac813a659ce1da6d8b99a216b31e4189333c3b4688db28c15a6896b12633cd309c9522b4234c117615aba8dd09311e6984e456859db13057d2d66342ecb7aea4e86e85dc2ed6b62c275733042753969419e608549da0f128c3b4a93443acdd04f9ba4e8e261aae0609a219ec68345592de69834cc10c367468af24687382f2ce9866d93a09b1722ea5a83e9912a4cf05e4b9b1a6645cd812ea6083e9526d83057907d5d4d13b464cb784d8b119e2fc638c360434c4e8c3654605913755305790a05995ece9220c333c688eb2d44e8579420af3c4759523ca7684d8eb1862bc2bc68468457b3a54a7215238865827cbb1241c4c309b1869c93a6e8469392e55d)
(br 156
(k 8 14 0x1a612a1672ae53cdb15763d8f5e45e59d1335f4c3ace53ce72b459c33c62cb996734c2ce9986bd675e4a79cec68739336748d0bc9a636c1ce36cc36749d3040af33c7d15d32c468c38cb2ea5a8ae94219e2d4a50b591a609e2186065986d8987352b3862d570bb98632c0c339d33305671672de53b021675f54f18f3162cee29a50b3b52be9995ac2faab8658c359d9116719d604b78638af5cc6656b5643162cca30a31ce4e862cce96e5485b9421a93425084488d1862c45093a33660cd095265aba6e86383e9520912ce34cb32b42dc56430d672ae5699e2ce07d33c7930e274b90c0952302569ba06515abc9b902e473ace5ad796d4d69a53422b21665e5736641c11b6c695a1b6306b994f0c7ace7395318b55c59d7909b5adb50b31b559cdd6042b575304ed)
(k 9 14 0x674468dd2bc2345f4ad0ad6743dcdd17936a76b020f133c2f2bb9da1773b4d30be9f26d86d9bab98564bc91e9d8618728788b39ca2d43c4d15f47d0c126233c6e8608dd1ca29c678b730c6746748d17d374f91811b15f4304dd0b10a9394648c113a18616764caf3745644e8e5182302b394ace82759d302baaeeb58395772fe5cc67439c5a8429a2ca8c326631abcace3363fcbbade26609b3445c9ce2c4bb872986b18cd8dd2621c6156728dd0e533d770b70e55dcb3986b595a6580d16d5b10e51a2ce91a27433a33a3e4711f57d0679362e45dd9d1733ad5d0a905d0e51c49b054ad6344a513a0a5394c33741955dcb58b58e51a2ce8faba84edc318663cb594a3946e8fa1ce539521ba768b90cf2d45d0c909b32c738394a333c5ccb19d62d6346bb9860dd28c294cb64cb99ca1ce618b99d6ce8e233a57417762ceb3b48507d16b6741a35dc7d30c1d6e68cf3b5752dc3dc698679a23bc33c549ce19e344b5866d752ee52cc30bb9861866796b60468c98946b79930cf52c54ad663c528cf2ee186ceb02c68bb8e70cb112644c307d18659c59d6b33d7d39438c61862ca117747cb399e7682946885196330ce50c32ec1e4d30c31b15f49d0a7136549ba5686f4cc86958b6356b16b0d0b165cdcd3b469c34c6d8618ed18f6bdb56342359d053b3a6eb020c31e2da84a93a0db47cb39da1862624d9bab885686d85dcc32b59d0c32ee76aea18636c698699ce1cea797f2e60da316704ad09d6748f0c3056986674e759d7d30557)))
(br 119
(br 171
(k 9 15 0xe31073343b4c110724c24c7194a0d33049b027ca734c608c93ad530a306894632c630730c61a2ae85d9dab9828ced68c28ca78334a35dc19a519362ee65ad62ee20db312617728d8f2dc0b753cf905b99a6a85b9360e626ca78eb1310c164c324eb5945f42e47d05caf2689f2d3813a4fa0e3e46683b49d2943049b0b93ad530b295326c75b1e6d85ad650bb0b2976304db0a913a3946899629d9317d08f5bc5758b0d51f2b5829cc11f2bc85746f5dcd306aaf262cd78688d5645534ec5cc6d8b70a98d12a4719721960a723453c9d107574b915a6981bcb91b632cbb0d317660834cb914e0ed34cc116e29e49834cb91a24d8e30ad0ed36c60976489ce069b2e3adb31e362c192b2b465cc0a917683b663e462c29c3f8bb6cc29c50ae6609ce0cb0cd354609f21aa38260b5e1f232ca509d196988518609765b837a0eb58334d517314218731a4f8e76bc1c423e2edaf5e46bc9d62cc104e98224c649d62e661c1aac3926126126bcb565acb7a0ea986541825d9976bc35ee99d63427caf21f232c5e4c68b13045bade1ab304728759e365c5e56f5f441cc585d982b5a760c15cc2ed8b2a668c8f871860afa564304ed0b9a3e5bcb713438db31a73c68f9b535e5e5ab3761da2b23b5e362c6ac2b58b38c305530ed2ead18dd8bb0cb1fc71b66dc8be88f13917d47c5f4bb1bcd9833aeeb5e574c8ab2325d30a30fe0d31a23497638d6b5dcc3)
(br 131
(k 8 12 0x524b2855996196344d196e15d36c5645f56530da75bc5649f9ce16f56436d6563c2ba6197f177594ac9761b6b286daba07d334eb1261775745dd7932c2b2cb986b9a7655a66668c704d99a658db0ca9a215a668cb30c30cd31a70d319a30cd50d517330c69b7e0ab2d2c99730d317661aeeac82acd10d133a6186199a3a42eece830d775ccd557426c2ecaf0bb33426c578db34c176c3986b2ad613628c34d6b0cb063146bb8eb2dc14664d9f2d63ac4d9b619663c4d97717715d26cd339c3a46a81ccdb07d2ec658354e924d73036d8f24d794ed5b05ccb91826d87b89d2ac4984d9ce0d51c41c49f1ce1b6186668ed06d99ad9af21da1daae8a499a5ac9d61c2ac618619d6b785755918629430ced0c35ad7706d99a0fa334b90769b65f8304ab3542ac27ccd18b28cd10b913a334d363d53)
(br 156
(k 8 13 0x4f85d9b619a638bf1aa19a19acb85acc799a2dd870cb1721726a827c658fa1965b99abb93e34c5b8e30b936c6585c8ae99a6aad20a35a42bc8f0b5aee6a8cb16e619122a632c6d85dd3b1332bcd513b17754ccd05c8cd0d519abc8f22eeba8a993aad92e0cb2c4508a909f13b29c1f4b71972ee2dcc3334eb0c69aa1aa4e8a905d8af1969987d07d2dc5aca733433a2d6c599a2842dc9d30cf90564ada66c793b2ee266a98a99871a35dcc316917d19ab28c7aa6bc86189d0c32b421c619792ee2665b8a7334bead60c6ad65f5811cea787385dcd318654d3b3b4c1)
(k 9 16 0x5198b0cb53cbb8e70cd15e9d9531771ce7182e58317763c296bb95e1265953b2a65584b85699a34e4cc56d5321c60ca59332bc54d8b0a9a829d8b28971462bd4f18d1a73342bd5d1a72b59f36c27430c27c54cc31b62dcbb99ace86685c4cd36cbb8449863e82bd4b18b4fc5a5770cd5945dd5b1865680e765c61b06a58ceaee5bc4cc16ed1aeead996ba85b85f8c72ee29c2b53b18d36c28cb733434cab14f1f25dcaf16519a988bb84e9f22ca989860cd2dc2b6a094a156146528b996ebb82665b858af21ee4999a7c85b82ad931c634d774c46199614f59408333451aca284b705b9462ecaf19616e3b42eca74ec0da234d11da55863c5945090ec38c708769cbbaa61420cd65cc3aca16e31caf18153c2bc50aee32cc33056b05953f2b430454d5b3b456c7585945798b057acaa78659d65bb061822747318328c63d332dcc387cb4e30e08761ceb2b6a99b60c15cc31d5339c5053b5fc2a631c519da1922ba5d8c79462a61da5198ebf82b2aeb065cccb1a6bb82b5330588d50af324758649b6aeafece8568e70c70c0ab224c6d9722c412654c9713e1532ac8732430656cbb92e15e448bb9d65baba3665f45945e55d60c575532eea78608609ce2dc648499531566384d9a676b26037b0e63c7734e18ecb82ba3b4d32a628cab5dc2ba578a31763944e86594a304b70579b631c608609460bb912ae8ed34c875ace9))))
(br 105
(br 217
(br 181
(k 7 13 0x2ee768538cd16e7c8cf33c558db0a7354838334cf2b433c30467aae41cc30378cf354af196b38ba99d0890cd3e51b2721f25393f29cbf16e2c59d09d254d51961b6838b207c8d13344d9ee2ba354224cd1522b4e50ab38c4fc69cab98211a9d9da4781751aa5399a16e659ca15271a622ae6740b71dc30e579ca9f8674895dc67aba2ba12a3e4b55f4272604771ca33cad04d99e504525773b4e9)
(k 9 16 0x4789a668394cd2b414e56b260b713a5d82bc9d93a102394bb95a0e721c15ea795b2dc56d3b1752922bc5b9562762baa994f24cb505a8ad39c2057718e2dced64ce9019a558a093abaaee0a70bb2b57539ccb0ae8b514e344e7072aca3e42e468aee1a229cb10910f92625c85c8a73ace70ba87139c7c97730cb719d14e5493a4f439c6db2616a30d8117603527a548d13b41535e4a71b60ee06a548d13b4cd3040a49764e96a1b61ce5b89f8b52c42e4cf574769d21c613a29cf90cf19a728669861d26d8c58cf05caba378c3254d50c12b61da6d8c30618892dd770b39764c45485d853952609ce0a92e42d4cd1361ca618549da6795aab82caa79b656c2fc5687499eab8ab8db63c1663b456ceb1865b8c70c321c5783b51f31610aba8b995e678ad865a6655aee322594b9875a921b614e758758cf13abaaae07490e2cd870875cda718e067a3ebaaeea9a3613a1aa304172538c12742549e96a0a73045a9521332a4538b52b42a444c5790a689ce33409136ccd0db2ee5c89b3dc304618b53ac0de16e39cb52b416e0e64996a4e9d28389d88716e0c139c7184285496a254469d616e33c608ad3b5790e70ab0c11f2738c31dabb824d530bcaa67393b61c32d4f1531aa39c618f917936d5723c2ae16aad93a4cc5f54f0b5177504a795a1827686a8b113a2d55d3a46743b58f3164ec2d453ae62ba28239eaeaee1ce768bb8e763d5b0e71b62a69db0e598d389e86d99aa984ccdb63c0e3334ab04e93d3a4af5dc16a2e49d27a1522e4ad0d51f2579ce0cd29c3555d33c2b4c305688f30ced59d39))
(br 224
(br 181
(k 8 13 0x7289b15e2fa448af0cf26ce505799e718634690c116233c9b15e7495a0af16a748d111a3555d024d3326c4c4a708910a234548a72bc21c2bcb7344dd149064cd53942c44494129e2d4e92bc304ce8ce9562b43e4e5056a826d8dd44c3a47c8559ca36c9b2741aa304569ee15a15a9984494e344e504986896e29d9d05396e2c4438cf62c33d6737421c152b399e7199a056b36316a99775cc2b5490e94ec4ec66ca9ae65dcc13b42ce6786a8ad0d54c4354cf39424cc1063531224838c136c1aace8cd3e41cc9c8b111a354274ad0588af1c46a87295ab38c1374c3)
(k 9 15 0x2e4564498ae96e54cb50b52b41cebea9e16a16744cad199304ed182274569ce316a9847a762a611a7384f982428a936c2dc594db182569a219a3046a8d10cf2b57902b59b39c6da9e0eb2dc2dc335651c6428588b73a429c6e8db3555d18b06696ebb8758be8b731ec5874a922b4e70c11d2a996a13a2d454826ccd1ba1b64e9820b51c48f06d9825182a4bb9ca1ba6d95a1f25dc6e9aa61aae15b2ae6786689d15a34e186b298115eb38cd8d3aceb982b42b4c130c68aae0d50d13e5672ca55d8f36c1bc6185a85791f30d7d0cf5644f8ed0e51d630c47ced2dc3943a53315d2bc76956bb81367690a2e619a6d98235421c619ba1ba3045c9d215736c2d5493ad5346c3dc748678eb15363c9304e8ad3a4a9859caf63cab0668eb5dcad96e09d1bc2b4d136c1c47584e9b6618344650a91a2ce97d0c34f4214408579a22ce5486db025685c8d1574e741c2b2b385ccb798166cab9b617318159d5939c59c69ce70c119a2b4db594334a73749b29e4987197220e7582ce7c926618669021ba1864e8609522e430ccd36c304c08b3ae67687695762d531992ca2e6ad8a995d1735a41bc1ce4d9daadb0e0f962c3ad7955c2245c89d18233a5487695a1da6e87c986b7a760e73b439d333020739daad85aaaebc839d33282b484e8dd0ed332668b959c3343546e94e10739cb55944cc4cd812f21bab49652bd8f0ad19a2ba2ac334814cc68cd084d857972c78de1d21d65b8c79ce5a82e55d15d2d5590af1ce618302a995d4ec3ac6849b39ced5dd39))
(br 210
(k 9 15 0x24416e172739772d55d04f96e3b53d1ba12a2b24ecb51da39c9d1792665593b17739d9766c3a58f16561c5dd7956c2ba5f53b0dd69cbb899b1e1821d25e55b3b5730e753d390ad952266bb8c115d3a4b7b3a0d11daac8d1aca30c21c638b70eb30d4f0cd9b6b985b9652d2c7867ab68d8b9819ab295d69c619b60608be93ab1b4e7381a2adaca56456d6906d9a2505630689b6b7b1e0dd72c5a85a99e0964682445a96e6a85046896e3199b0e911f56cab18611a1d26755d13a56ce75dd07062d9b1d26783e4d10cd13a6195d0c117347c7498b3b430c30cbf172cd8c58e963cdb19b17315d62cbcab21823b4ae8cd93ab884a8c5a7a6757d0e9316c79ce11f3b42d46886e8d13b4b718b3965742e4d11da738678ed66c0a93046a9721824d8dd30d770ca8c316a57423ced62cad87688f6442faae8ed3a414ec38c36743e42d4e90c314e608269dabca76ab8214b71b63b42547c9aa272186838ce8214cd15e30cdd2dc1f2c59aa3166085585796ed78d60cd3dc62ced1c647809a768db304678668d53e471af212218227e41c2d4f91dc9d32a3b43043b49d374374cf3a56b)
(k 9 16 0x75ade2de0ed5bce966d751411a2838b283358f59ca7a360570fe6189b13e63c27c5b952ab8838e90b915a19a4faae20e548a78d11da1ba61a3e2ba33455ca924c594ae9330c753c0c155c9f3b48569cdb0c5ace322b189caae17d2a458c58ced64c6045f5935cc59d390c5ace166b1aba53c2dc6585c98211a5f4f9262abb4e1521865642bd654e42d45389b0a930d570e90d541d5d0769d6ad82b460afaa7b367388f84e57d2b25799a3dc7289108d9ca5c85746f3ac374c30b50632bce92dc30c2d4e932430c9c9da0c31da9c85a9d24f8136aeb4e2a438c57847b363ac4da721824e4569861524e59d1391daba8ac8b72fa13676b2673883ace63c2456f2ba5f4ac95b2d42b4ce95d19aa08334cb20e2ba74857a3615e9ca661ca46c838e734441cc311b3b4ab5dc2c63445399a44c65862d6526cc7883874a62a4829c2a4ad394126539ba6184c4839561567c8dd0dd24caf06e95e15e6689d13615e518a90a93042a45798606199b524c704799a7b8af2b4db0ce8b197720ebc8428a762c214dd3343e4af0274dd20e4e4af3a414e374cd4c43946e9865bad614e32c3b4c10be8ed2d65059319309116a2e47596eae9d21aa1ce3b49f8eb2b63e48f16f2ba3b4e90eb2ba1f2c987599a10a2a4c15e55716b2ca0dd62d5d0b91d2ad85cd5d17356cb30e91732ae7582e55d2cd794e53b))))
(br 203
(br 91
(br 117
(k 8 12 0x14f0c113e768609d21f4770a608528ca711e2722927687690a29cb30b91621623e8768a72cc9302256555c5ccb1aee24c9b33410a2bace9391f49889c9660b88c2508e90b33025c4ed07729cc137426c4bc55c9f3b446d4f0498a4a9e4e9d212a13e4d8932d41f476966648335790d183eaf2499132d43063065955b24c1ca7486f58c898bb9070cd1629c8e92cd5d09319360cb1a9e65832ccd1771f45085d56f2aece8598599622ae728c90cb192548b51c458ca7847aae6087c8dd4e4c3)
(br 115
(k 8 12 0x1361526186d95b30419cb315e2ccc7ab65dc56c60aae2ae56d7307caae5ccc311353dab07f93b30626cb316c2453b15726ca78af20c55b0e4d8e226cb55e45d4c714f2bc3b4c106e9961ec558639364ea261961caa789b24c1fe26d5b07fab6688a70ed1a2564ae8a74ecb364c22662c61b4e60cc786085c9661412cd5d13930c2e4ae996bb8839731774e56909caee1915dd751750b31829c9fead8bc8e953d330345a52ba6a85d41ed5d31c609d234e2bd070c155c32c1baae9aa0ab16672860ce525c429a22ba35a5694f09b34453cdd0ad3b4c70ed1ba15668982c98ab8d115730c55ccb15730441d7f2a563)
(k 9 16 0x26c28d732d613624cb1851aee1560c2b595e7489d8b19ba5acc30611391f4136518770f60a31ecab0771ba26c933a4374b31a217324c2cd493b42365ccb294915e6e8d130c3a44d84d9260f6594a096612f24cc3394ff0dd0b917706a9bab58b3274c714a2b65a81d263ae254aba32658d6b1f4538599866e8b50b583eaba6e95e09b2bcd13fc2665288d99a29e5785256b58c5dcb30a53a45a9f22d656c2a45c85791a7c8b18c325c1936756b1d26e89e86195711eb591f099aee504e929458c2eec994a1d26ea761522941d4b90b92749d966326326b58274e92d6b18b1aea0ae986b1a3633a99b060b31bab28b7ad25ad2f394cb16316346c2c683860986595a714164cce8b4965354354b2afe31617330c4c56331626ce55d42c6b28d513130d570c105299615a37565182728569aab5815a4d83e8a3274c714a28227458ca098e1aa5044f9465c89889713f574af02255d29e6a89f2ca4883d83093e609d2175112b18b7868ac6b295b2ae2e65bc344bcac64cda70cb0c319ab295b60c2fad38b19d2a78c68af15215ebe8184af1526e84cc9b04eb3a6e8cb3356b3e4db0910bcac612e24483266668a10ba9a2528a08b19f25c820cd107b4ccad0244d1334a796b13a6082ac9712615615a6d87c831aee6599a0419b6b193324414e9e8ae9725180a665a660c732c8304b9b615d58c9995631856926106574a32bcd50d1042b1a1f5631365980a6b19962c6518b996316332d6f12616a53d811632de5981f41f2658a6b183457308d58c830831360c257a6611e1f44d9262364bcb33340b35dd1b2d655d5d3941f418c1f4b192609d18caf0a14cccb0cd15d1774cca78932bc830b9ad64c44c53316b58c304639424d8418c5ac64ccdb13b3162848f9311071336049c95d13926cb595e10a529462e62e66895d13615d5dd330d158cb3374f7)))
(k 9 16 0x638db0e30bb933374af0e358c58cf11823e430431cdd1f26d847967394cb0344970830ad24c9f36c1b66094613e7183acc130c13e29cc1024d7d14e5c4b2982619ce1f20dd26c5f4eb1b32e4e714f1cecd839cf91d6618729cf1822ca2f2beb322f2b1a760de30d6b32d570538e31da15e1ca658f91dabb8c19d65acc30b28c331c60c9716b1bc1f2578b28590de4b96b0ed19b374c715c1da4b875aca12e618609f2d3825d9b2825958f36c304c7574cb12628c598a737453cc31a20b316559cdd36c14e49877394302638c33b4ff46c19614a23e76876ad6619a218f11313e2d64db36768d10d150427c769866d8304639b66e84f8c30c311e2c6598659955e53b3ac15a5c836c559da5e4998c33041864b8a713e16a29cb315b2ac579a2133374ae97d19967419cad13a2e25f4c10ab2c6bb99673a0e1561f21a22d459d413943956b32c0af344f11822b430465859ccb46c519ca61830ce73b42ca68868ace5ac49850946196599ba17130cb296f2d275853853853acab582bd6b0eebb830d6b192b48428579ba2b41dcc911b30c2946e9961922bc668c313e32d9d59c334648a319616a27ceb186ab9c69781824cccb0ed196598569867386088d8c3334eb0ad1991692b6c391b15e15ebb99a31ce304f98e182738b59c61fe2fa0fa7faba4cc52852ad66583fd332ba3b4b337539))
(br 116
(k 7 12 0x5a82626396a58c14431c4898e579aa15e5c8a4992ae8fa05798e32cb514a9e85a9da0753b45a98229e6e8574254410921849f324609d63542ec609ce0932c6558899761ba41ca31492ccc717117160c5c47cad60639aa37831cd50dd27c7d5747684fd5d2de1ceb185196331d4136c5dc5dcdb8af12f1735dd6b1b625e294b5a923e81f5712baa08b532c9d)
(k 9 23 0x359a22e44d8b3214214890851961a868a7a29255c9d0d5085085354b589b3347d09987d3340988cf31c4f9421427c95e2e42e47c88933427c4e8cd24419eae88d13a4a9aa14616a244af15d1aa334ab842ad60cd3e59d0b290a489b6688a7855c4899a4f4d1304f701863e93311a4499a1864e8688274cb5ac9995218e26612619d1f4cb3fca904ead65746894f2bc294508a948415e4e9863885947f98313e17725ed78d79f215d5dcb28b29f260454b3a1f2c5ad63e82ed7307b99626daf5ccc18f96745dd1f11f58c4bd130f92ca4bd8b0b2a5e25e7b966688ab8b5acaa7856cb19f21ee41c5acce996bba661f24bc3fc66aca5390a1ee2ba53c484594f91924287c93a579aa142054afe19332c5db5eb58fa15253857859952ae8d7a9e30d3907f91f344538c3304dd0af15234430cc116a13d10a234d113a2d458c619ba978344a90d12d4374c10549a2304b955c30453c548af13a29e609ba9c82e459b1a15e15e5aaba2262bc9d0a11826e9aa7386486493a1ba548ae85dd4f1866e8e2077574618c9152668ae96a1130ee2cc4b9121f25a8679571b632cb915729e27a5a9922761f42cc3eaee60c308c195729c5dd4f3748515715753c3e46e9862d4c10bb95d18230cdd4e4eb0a90679526e84f92f32439cc7019ca939cd117315715736d8713a11237468ac61b6b586d8a907d27a688dd46c0cf55d794bc850375595ccab86e98156c47c688dd53c3458b07510a3441566891abc836c63d8b55c2147391f58ca78bcad6da8be8abb029e98213d2a4638b999e13d2a45998205995d2d6d798b2a4dd4e4ed)))))))
(br 167
(br 174
(br 116
(k 9 14 0x899b63fd1b09d11b32cb509d16ade87f8b958c3fc5b85e9b67286d8738379b638c85b665784e8b912239439cb57242c6639da1ce26628cc711311246c28c9995e394cb0af93e31c57c8595e7185645b96a2bc5f4b119269aee0ff31c26cc909b1b61ce6386d87298e7f97a09d46c4e936638bf0cb2d45198a18e18e18e4b93a394b70738c196e638e52e469ab60b905caee5b865ccdaee61cc0a76698ff0d3048a665c818e2bd891a65cac60af2dd8336c2dc16e69873ac657899936858859c69f857857c85856cc726c629b615e5f827c6395b1f4cb2741362bc654b72b24e9a617e0fa5b87d3fc5f8c49b642c3f8b712e2165185b95e5e85f45b9a6589ca6e834c34c934ec2c669c9357c2fc324a33fc2bcc380ee5a9a62bd770d355c9f0a993a065cd39364b97a1365cb1215709f28c9d15e7785eabe1871dcd336c2544ecada924ec9d13b24cc1b7a4fc36c4989d8b560d8714958c2f4604b916a2541025eaca14624c8d1627281ecb913a3149113b16a57cd32dceb)
(br 136
(k 9 14 0x4998e04a85498e5c8c31362be669da6d8d799615221c9b11e5e8af0a92fc25c6e96e1b62ee4d8811525796e1ba2ce9199a30a37459d2304e8febb98617b3355b32c1b64d830cdd2dc9a98e0c71ba518bb84d9ba2f24b89a91e2f2374b730c28c549b67f9ca19615e5b8614a91965c85c8af26c2745b86e95e0dd06726cb139425cb51c32a4c339c3fc30e66abe2be728c183349719f1965fd231ba61448abe578335af1232d2c58e689528473456c64b823e96705e9961725dc769862362bcc7192c29521ba07d374e54d4e30c31a51a560cb706eba6c4861af619aaf82d47281f4c92a42bec083e8772a4cd7048f0e50bd374152b89961972dccd1971971365b82dcaf4d4c91831c61861632dccd192d29890b109d15e648cb4d48f1970dd624324b7285af05797a09527429ca90bf04897e5b9ca6185c8bd0b72fcdb0a916e24636c4f93629c5f99ac5857854ccd46c3356316926a6058705b962162669cabc9d60b92a461c9f9d630a5786184da7e12330ce50b71b63549d0e528c3066d8919c630c48ca32bc61c729d6c580d51f4af274c384e9873ac2c42c4971813ace55e4ef)
(br 141
(k 7 13 0x7b8c70e516e3accb1c60e56cc619a61da152718eb27c30cd9af24992e658b70c33c4768699ba2ca159525850b9192375811815a4e30b185e4e329c9318b2dc4e4c33ad5f0b917e1863ada717d2ca30e3b58906eb365f9521ba1dacd98a15e2dc25c2dda9614152c0ad22c675abe6d8518729263ac394c30bd18a6d830ce5594594cb0c91860eb30ce50eb3346885f9b60a732c668db31462caf8d7b12314dd524ff0f71d634d53)
(br 146
(k 8 15 0x2f42f4c338c142174bd36c1466d8f131448c3bd830c30c566cdb0eb564af877aee42ccd0c318b1225e8b538c648779aa5783bd3f15b58cc399a1872c6668cb8af0b5314c93ac698508c695e2dcc59871521d6629b616e1422a4db3dd650a12ca163605af0cd3026296732c3145889d0d31aa3443acc51a42842f49d564112c28d486891a54c552d417a698579a231c628479860eb23434d692dca992211e10d11e698c593631416cb72446ec7910d087234b50b70eb23c3d8cb274b906997a2844fcb10af31442cb560442d6539c48c858d192332634cdb09f9a6738c98629a63362cad18c3b266d864aee27e61c66cc98c534d233ac36c5a4ef1a619b34ceb30d57)
(br 156
(k 8 14 0x5e86a8d22fa1a6e498a1722bc2bd771972ceb490d18534c59d3f13f315b30b73b418a698b50d318a5cab608f3ac6e8cb1c61aa699cd38268c71b361c166d890eb30c30db336c0f728c32cd35dc6196e15224c5dd131c63ac2e4314eb34c34cc309d2f25dc5dcd356ce70c31a685aae1d61ce618bb8eb0eb30c56ce71ee698698a915e12e3acc50bd30c668758ff2e4db0478d32f43b47599a1ce3ac6d98a0ee18634c8d2d26e96e2b63b47586685398a2b65dcc58c53b4d315918a334dd28c28c18d564891ba698779861de4985f8c3172374629b66a8ad83f95b23c3664b95b15b1f475af204993a56c970af3acc532d3b)
(k 9 19 0x57ccd15e2dc2bcc55941a642d1f0919a63242bcdb4ec48c325832160c1b2a245bf14e604604f72b642ce718118169c3758318a498bb9231b642cc18c347c16ac589f98a0d35bcb90d31ba698f7226bb8604dd5ec34c6e8db64c34c3956f19324ceb2541ee4ab0612e3ac7f0e53061b764cd356c24c69869afa1cac19da9d8bb86eb121bac5869485afa18b245890c598634d77394312d7b2a2f630ed299a1ca34c768db19a8f83ac3ac7d2743acb504b8eb39c91177334c5524b707ba763bc316314af23e0c52443ac7d19a1da8fa921b63b4698bb96f3ac64cf73069d96e518778759ce0b72ee3947f02dce51f55b6bc6bcbb9710e718aad91e2ee394c09712b6bc8698c98d51ce30ce51b61ce36cf747c3956732d6113b0b92462ee11e9199a10a6e8c33941362e4e52160dd394c336c25c9f9de0d14ec698db3dc36c64c9b047972698c38d344c65cc339c654c482c2ca98968d772fe1ca34d7b0e50a734d930d192a5dcf70bc9a14ec0c56252374d870699894ec73838986cb8bbb161a31469d8d356ceb0c495b3ac30cdd17918a778b895b39c1927584796e314718759ce1d6668dd34c3023341c47d2f426ce71231d65b8bb9720fa2767587596e2c2668bb8e72e55b19b3665ecc33941d6d19930cd6ccf732c394518e30c50972467298612330cb522606dade5fcbb959734d89951cd684910e30c33bc5dd7b3342b69d8c316118ab4861aee48c434b51ba5e4d335557))))))
(br 198
(br 156
(br 171
(k 8 15 0xb70b76cd770d09a60a734d8b4ec21ac49b63163165b8cd0cd34c2dd0d5ac33469a161960cb28c8998238c5a4304b9366322f997a2e44e8ed060972d9b7a1d6ca9a61c61b66942e48713a699673dc59d871973665ec8599abe8bb9690a311e5e83e48f704b38a130c5bc34d771aa5dc4f9a638c38d0b0bd30d8b1b30d2baa4d58b6442f6255d526a508305d517a7489aace1ce2d65dcd31c636d0d5644ec36dd52162167c85b97b4356117d2d62d6366d79820c4a766096b64c69ceb0609b332c6684a9862fa62c769c10c16dcd35dd79)
(k 9 17 0x30469860abe09357cbb90b16e3fc334c30db1c65283349354c59c3ad0d2e5691853062bebf83ac7693e1de65c569861d634cb75dc3ac718bb9a6bdab215f1d26cc57d793065b85e5693dc66c608acb06b382f2b4b6614a6085e9d1565770c31b61827f852885b5e59c6691e0dd2ce61559284614be9d2dc9962f23e40d33ad792f46145e86992a2b4e907cabe6e8718d31ba1b67b93f08737e13e30d9b0db60c5acb70e942c1c6b48eb1673e55f2bc3e436ceb1ba50857cb596e2beb3996ef8bbad6bca6a3125487cabe2dc2b50b0b72165e9b62be36ccd16734a21ac4886abe284dd0b715f36ccb85ea1616e638859967485dceb16b2be4985b9d26984f8b718634c30ccb0bd17e6d9de60831d1b0af9d631c57cdb1cd2f25e9821269f8374c30933acd33b5810a12ee43423567177182a997d0c2ab217a86ad22d2ca85dccdace6bd7721a59cbe9792c2eb81deac9821d669aa618515abb9612ce1a6bc91a3663042f4de8ac98234ad22c2152b4b2a15a08531c758f708f34c6cc449525e8e19820c132c3045a5b334c8d1da5cbaa0c12be3ad7915f342b08bfad22d2ca8bb86bd87366b48c3ace584768615612d2609720bd6bc34ce913559c59cbdbbe1853a4bdb663662d469a1a17730c5c9daacb5605795a4fc6997a3a42bc639ba0e935eac9790cb0e2b48c2ac20cb1b654d351c330a5e4a91a6b39820c31b66084d9a676b0273826ac185b8f764cdb09f16e698bb98716e6186e9460bd36c6986cc97354669871da19a3ac6d993305790cb16a3b5af0eb0ed10e13e538f90eb2dc7b9a611a34ccb0b735430430eb48cbabe698c339c17215a2f46f3dc2de4bb4e15a2e4768c139c5bc9f97d2be5e58736c8f0439820b71da69829d5f304eb15f16f34c30cb70b797226cf736c15a698af97a1da61cc339c5fc14eafac20d329c34ced1865b8d298928cdd0e717b2d6584bc9a657cd54353b))
(br 176
(k 9 17 0x36c6a8dd0638d33a47696a1d228c619791231231653fcb70d54ec6583686a96e16e4a8ac8b927447c8694a6d8898c32c673b4a08f90d6953b09d8349ce1ce46b4a54cb934c758e71b664c69a7e1a2a596f0f904d8b13746d89d8c31b669a1a0d33e48d604274468468ad3446bd712e4344748b88d121a6d94ac480d130c5c9ce36c778eb09b31c2348f8c29d265a9623e6042dc389ceb4abe1812bc618c08972e43a4a52de859820e71da5b84ecc096e6e8b906945654b2bc9509d9864e852caf2b4374ca9622e4d508d11e47ccb09d9b623e2de9d95313b5ac52c75abed48c98d2ade1cea5ab210b39c778a591f57cb9305210d2a161a22d45890d1ba1d62bc6190d0af186434c11655f439cdd0c13b5a91543265b8569860c32b45f8b51a227e6a92a1cee48ed0ef21657cc156442c2dca98c32168f80f24a8ed2dc434c14ec47c6096732ca50329851fc6949503e54b57cbd90b3120fe5295a34a15a42b0e3047697214a30c2b4528c32dc16e699622e43bc5ecd334a57c5c92a1620cb294710b1624624b97241b68585b91a14a1366181848594a6d830d0d2dc46b12316778b4abe6085c83888d6149f847cc3294ed604e50c09fe32c36c304eb18138c47c48d6732d5f15f1b64d8b2981157276bd91f2dc16e9d8b498757cd30e50d538c618cb0ad36d0b05c8659c92e2f28758e53044d0cdaf247db51814946e834c6d8449866083ac890812746096e1825283049316e6aa1ad287c9531570e19829d8609e75958b3bccd)
(br 146
(k 7 12 0x2c42c58116a1a2528b90eb06db0a1b6759af604234cb0869b65c8d58b939cc104fd6306d9d65dd37216668354748db1d6f18758d31de3b885b5e60aca09f9e72166bd65071acabb99a39d410d10d12bc78b16ca8ca9aa17e608234c10c12b5810cb0ef3047894a1813046a8db1e2b38216738bf14a609722d65dc5c454b022162d6abb161772bee099610b62d652ce66869866aca0b59c66685b9b6c08e743569)
(br 141
(k 7 10 0x2d630c734cb1c6c29ab38c63aee3ad5f0718cb1c5312c091f57d69066ab232c8f8acaae27e15ab4b026985c8ab8c134ced1ee36c75ab21865dc5dd69604b7052a3e2ee5c4cd1ab0db47cf10d505eb1216e6251f394624f15a5410728db3165b8334db1772bcc59a60c330452cc09ca2d45dccd57d65)
(br 171
(k 9 16 0x2541ba618b585f96e1d66185f9b61d686a620699d6e082fc86bca4d856986c098239a39a70595030dcd6f5b10c10c12a421cb7056952304c31df16b3aed19676c443430c4395ae0a62182c086e826c69a6256b22728989d907795261cd9b222161de42cad1770d31b63f96e0b736d876c443422591354382dc85ac9197e1a6868869b6d898266aca2ee48c858f196a1861863dc196919d6374830c30d2b66419ce608704c16842f428c09f26d31434c11312fc334b70852e40c34d4779822dca51c103098230d3127426e5acc116b0c166d312a4db18114a78ae21e210b334788e51ba4284e86899a0cb4d48584d9b611a42c9a9863bce503b4e51843c9810cd2d4d32b41da1de5699a0c20b914a3095a604186568a51e4e52dc0a532ce51a61a65a9d20f217e254e51233c4d507798613e2dc758cb1de1d66194a246858618870d536c858c59ce6988587596e0c325436a4297a698699de15a0f130db53447109185c9b6698b72fcc15640e54c4ef1a60dd4c4a906ea623c41fce5624714c49790dd4c49d0b10cb2945c84b9a230c989963ac1bac49b617a2626e9a614a688624d3434619522e214ec39630d3344cd036c95214c486da1a4e96e1b71e217ac48db189375312165e43944c4699ba1ca618c49b63446696e51839426c5c8c32a45dc4f99a698b58d32dc39c5b85b8c31b6326739a6d983753113a16b77cc39b32c6728658d118678b123bcad0b914e0ad3bc5390d3344e8778d330c789aa1722944e8daac616332c294db1ce9885b91f0b71b69898b0db16e86b4a2d636c5bb2e17e6d42fc62ce74c46d86d977434d317713b18616eb58db4c4d99de17d4ec6956b5e458d0b30569)
(k 9 17 0x27643457ccd7056916915f36d8b17b1775a42eeb497b4ed7915f0cd2beb4a821422be869131822d2c58918b70db62c8699ab28d991f0cd0c2866b229fb662424aaca3821ee9dad25c4142ac8b19316cc2bc9885dd312f2d9ad21b71ca6186e8c99ca5b86696965c2626ccdbad2bb9671fc4c57132c5641ca36cacaf22c6b88b8a624fd810625812ee65d315a4186b48db1691b634c8f21a2ee98834cc31aaaca7617a3dc5b8c7051b0664ca99b618e61a3e1b60c732e4d865c9b3fd8906d9ee5b86d9861b68586d8f934c19a508509861b642d313bd653056b0af17113f564d30d30ef1535fcbd17f6145bd6b0d30c4b9a16e17e6da62b182f4658d34c475ade31226d4b59417a375312d61af734b5b021b6a5ae2608a596f16b5c47393a14b5fc77cc2b0261c9b1960bd26cc717e15a608a59461a657c8595e3025acb109310b2f4b506db0634cb184d860ac6c98698cb1d6b796eb28312b2a96be865af22c647c1e4694b7869b2630eb1b62b2a827285ec6098517b64c31d6b564625713c4e9))))))
(br 190
(br 156
(k 9 17 0x62b76152d28c10d31828583050b1fe2ddaf069b765a56706d9af304b38e90b5946146c38de97230e7b8519673041526d8d35a4bd0b396b0c3306d29970eb57cc115f2d6698b495f2cec3860a16498ef1d638d690f90b73756b16b3166d8b5b362be2a45bb062bec38759871c6bb8c3a1610d2ce6d8f710d3747785c9d26095ec08658e30f913e698608dd0c13e42f262c5e9a632c71aee61cc316b0d3b12c98c49bf0e330e61b660d2946df8c99ee30cd98d29c6cd9b606299a618e31a685aae14633462cf705385892627c5b9822bceb0eb1ba15e7487785e9d2608f732c18a6e8629966185bd890b730c578c1b0e21a5e4f736c3a41620ee4889b2ee748b91de608bb9da5a430c7b8b78933a4dd1893363dcbd9771895bc2eede8bbb4a5e5973acd34ec2f4548669ba31633462cc10cd5e4eb075986778618758dd2be578cd0dd61ce34442ce5e85b9861d26e82dcc316964cc50ad17a1690892e5b32a4694b73dc37459cb49576f424cf72741d23e5770c50549125e44e97ab482445498a2f4eb34c5dc23ceb3b434c5844cd696bc302af9611bd5a45c9c3352628b485689d2e5791bd0c533eb4899983604604d359cc105e9f2314654c30d30d36046a4db1bd30cc116735212621c4d9a5604dd61ce7)
(br 180
(k 8 15 0x6e8d30cb2ca63b6e65c32d77060aee3661a6609ee9d8186609de2626e860977394b70cb072aee34c6083bcc13dd3b060972654e718934a1963bcaf9a52167283bc8598266b021a664cc08cd0cd2bc7b8724adb266dc9d04b93a334c12dd611930b76945e4c11a534c5e444c699ced9861db51b76bd890e508f0db1a26298213a42d890c518936c7795a1823943049d19a69b820eb0d9b7a7398a3bc3bc62986a5aae2c6344186b198a0989c6b197a1633ac2a4e33341b6334a90c93ac7395e1de2b6db95f32e61d3119762c325793ac30ce72742dc3acbf0a939c628618deaf2314ef0e70b73ac7786d985314bcab6608da839c61b12196bd936146304ef0619223346ec438fa549852f231647c335792dce54441c6c08c113a34c34434cc53bc274eb0778b7304304c51a673873873b0278a4a07f9362dce51a61ba54857ca938c758548a518a304db05e8e36048f8af0ad18a1f4cb3c457c6e8db2751b)
(k 9 19 0x316b0aae2ae8f90d0c31852f466a223a442c3264b8859d25b88f8e932c186b0a360916a589061922334254dd445e10a5b520da296acb6a11e5e9851ba1ba6685ba1a6086851105e922c48c12a434a1c15bcabaca668b19616a455d95088ac65bcaba6ad8817a37423d5919a88839d631821cec99871892be3bd4b58442ce9695c91650548449ba8880691f452bcaf0b121ba74a922ca608784e91851ba60ab20e0adeb285bcc9aca30e66aaed8b7a0ed34c2dc69925196444e71c614934ce90d31d21d27395e1a639cf70146b29c155c8d8ab96b524ad15f2165ec245a50f92e5610b19d62a46d8549c63b5113346d47055710d0da9296b1971b5694494b398b2ae64c5dce90d346dc115742d59069ceb4446e8e71d29883a492869aae46dc132626e2c63bb122ae352d282a4eb18a2ae7785e9d2e08e0b12518e08ef1c16b454a22b2856d0d35a62434a4a8f97b45c8374869462e535584c10609232eeab9930c8aae182d88ef1a6ab8db1626c4705a71632dce90c134a65cafa221dec9826d636256515f46c9a8528694a5b121ce42c42c34dc1714c495aab86d85299631c31cb11a6748568e90af8ff1b630ca96251b52434c4dcb196e62434cf3abe3bc5ecb1a160d7ac63f8da86d8d32b5870f38c995eb19829a86bcc116a2e43345a86198275835e619d656ca51e3346bb8dd69561395810a493132cbd9810c48564ad31272b026c4294ac982ab8bd86387395e146b798752461cacaae37a61d712c6748d29814940bf5247583ad4930cff2ee1863823958157c2a4db46cf1)))
(br 154
(k 9 18 0xb38b79c9182d68244eb1827685ac4446583e952de855ca937476b121873745ada51dacaa920ed585591610b7b62888d8982bc87c90d1c62f40d3435573ac1a65b9da18516b6f4b09ba0711591a64786eace285bd2f25e830c739bd0bf36d2512555cbc8d2985584ed157034acd936ab9b65ac36d7906d8dd694312d2bda754695c55850d0738ef0d30bf36ced0c53742c6758dd1b686ac2445ad30430436cab9253b4868dd2a4152f696116b2ae7685acb70d79526582d6659526e8c11dade860836c6191117932d6f0bf58cad6b4e56042ae6f455ced5c429cb195732c605253c410d36c7382145b10e42cad6b43ada56046b4d29ba608a50e70c1374ca96235a2ae6e8cb1ce4e86096a1ce5c8ca8ca9ce30a6e98a0d32d44e839da50cd9af6b4dc9c51ab35ed2b022e4c13b43ac43443436ceb16139c39c6d9dac09821ce1827698a1820659d6af8c1694bd5e41b614a71892873b0ab38609421f4615cd2f46150d05a9d6043bca1ce6f5b560460da5304ed0c8b7a10e1ce4eb0a35e62c614c1694dd56539)
(br 146
(k 9 15 0x38cbd2c234c1de34c735a52f457cd29da5843b5ad21a60831691abe5dc8686f47685e982d2ab266866876982b886d860b7a39a1c634cb503898242cc48c56f4bd0db4343ac609520c50931869b9d638c2ee9b9de34caf90b3356507795238c196444a91a22f66545dd57222152c0b7a3021c1645dd594cd0af96b18b6442bec5af6316bbb4a59c1527185b8e31a6e0986a09b634a669d63bcc293a3058b0e31b60e36bc6958b3347d2ce1de62b7a5e87587596e31c6185b8f736c54c7b9a61a619a2bca9069abe2be3fcb58d2aee5497a152649c68685e83154b1950910d32e42e45b98ad2a1a4e9ceb486bca91692ee585571421525781b656423d692ce5e871a1ad5b0a0e91b638d0d0c521a069ab25eb0ade8434933b5810608564b4b7a59cbd6142d2c284e98a868699da7385645a5771bd2d2c28c59852be5ad892f4061ad65ddbd15f1335ddcd2f5810e70b70852e4274c50e71fe36c5bb56b4862ac255c5a4af96b306c0a1ad28234304e716732c3b5a5584c48b38cb16739cc0b0ad6a720314e76f5693025c4f1)
(br 194
(br 118
(k 7 11 0x34c9f9d24443a45acde9de222cb8f696157c5ac9318644c69963585a5304548ac8c0a2230252cc1048a2260447c5c96e13b14b39cc33056139430429647c5bd3b304122e496f13b14a39da52dc2d581585210c3302304f1)
(br 134
(k 8 12 0x245a51932de186bd98748457c245a5604395690529a515f1a6c0ac22a65ad693045942cab48b796e728718b59a62c2618b94845a45a472ac2d29aa1c634c4ecc0858aca14a505a53942d62beb0b02609d21a55aca98758609ba18634ce3091181304db2f41c62ce6db56508c09772bc694b12745a9d23047c86a9ee698698c11a53dcc39b634a6ea761721a513ac48c9aa6b48c996916ec38c3ac21692f6274d356436c638628c39b66986989d2dd5b39d39)
(br 110
(k 8 14 0x6d8c30caac247cb716b167584cb1615642bcb09aa2c215f216c0bda2b24e846c56511216c0b7a2d6565a53041895251b2a42364451f09d59c15359d1b2a43025647face62cc1029d1b2a43fcb587fb7a6089d14a11b2a44eb2a62ad210e58c6990b60460485aca0c2d29d21a614a6596505bcad524c09868f8608b114a302caac21862945ad8b111655690e95645945858118156430c65ad2b39ca2221a62a5670564d3694e90d2af6274a11dd37a5842a4a531539)
(k 9 15 0x2b25ac64c64d4130e18636c6990b5bc46cb2b02564e515914147c564e70e91cac085f8e30c739c8d8b59b630c5accb524f106d90b2b234c77b021811de52d6531242ce530417b5656b15946c46d810c0ad6bc834d1b16b38c46ce5525210789966043c4d516b0db3fd1b0b59aac48778549ce3625e45956f1b12c6c49ca88ad21823142d27391131c6585b8e734c609ce38c638609a628439caf0e344436c608d3604182bc9963782dcd51a61ce6294e1ce0a1304ef1520e75a4f930d390b5222524b085c98103bcc08dabc9676f5391791bd3023687196a908629310bca72dead20e915f4c42dd935948d8b78b7ad2888b791b50417e56c618c1234e4ac27284c4484e70b9179195584e74e42e4584e715e31498ad2d582d2c997b17b5bcd2ac21b62e4618cb1690ef5e4749822c26aa729d8d891b2c22c2b4a3e5249d6b41aa4e88d9116042225e5691312d2d8864c8dacac086c4b79d25a54139439c59cb49220449b63a49d2e454d814e431c659111b1048a2246c5bcc085bd81724e90916954918113130e74aca72836c2d6b29d25648d911604d298223650460458d315ac605712b27882456f2d62debc8d2ab21a55aca98ad8bb982acb029cb9a0db594594e914b5641d64e87b8e35ac1deb59822fe5acd50e31d688ad21d238c658d32d65a85bdb116f1c91c92a56b18156d491b1302bc8c986cd9361cc0aca564604a59820cb9526dcc0ad6362bf8d8b12b49ca1b6262354cb0b4ad660831571052ae2c49410bf8e35ed5908718e58d6b3a4186b59592ee54c6da367885e4c11222945acbc96f2ce53853ab218b0db56cbb86dade1a6b38a60f714e9dad6a085b96b0e31b6478d31422d25ad8b18a356b384b8c098256c305870c134d791bc2f2b38bcade0d3216478d898a59c5ad795a459d5930d396f4bd))))
(br 178
(br 114
(k 9 15 0x65d6f24252c304b091b222c08c0ad21315a4c0b261696241215a5890c35e4c3b6e2c64843e490af2c98cb90b0b7216c4ade0c31dec4a960cb1fc0da3e47f30c3bc8598917e608ab8919c63bc30cdb17e34d870c194b734bcab6c0b7a1a5302c985693113130274afe3122ae3f855c7f2dc1f45498146c244d518116e07d214d561c32c539821823a4ab8b496f0ad8fad283ea96c4bfa15b2447d624608a59935e454855d8917964c6256f6c42ceda9312f21b6304e9604ad6f45ac5ac910a932c624d28988cb1f4a912ed898155c3e48f98b46c3acc0931181098936308fa748de94b048b7a4b855c970f91871636cd3164c6256f6c452c2a56b2361b674b025686253107114b2b58135260b9a5e8da84296132c2c4d5054b6a888688851aa11a135110f9584b71b30a73543e46aad62ae25c758d52dc3551b0a90cb1d65ba2216eb08fa186608618b11265e411f65cdb0d330ca90ab9212d21fcc395b65cb707d16e778c39693025855f06c5575e448c6d96b182c097f2c28595a668ab8d8ad60c9b625bd6326e5b8c89520c1ac63a4b726e2a5811311636c44c4e8b9a1871d2b1858d315a5bd0c10c396ec19676058914b0d3b02b18c8ad2af85acc309b604322ab9613350b0c483088d12e24c5180fac08c25b9d25e86598b0b747cd10af11f2625b82dc49a624d82553130cc102b8e74c4c58db236182b5952d29ba14630c6d8c08c98d2b0261cb709f96ec4ac20919d6344334d32dc738669b61d636cc155c112d885184896e29c36cc169416e32ab5b4ab48b58498a72dd970b1182c48d296957cd50d331260457c5b9821822dda53a50d)
(k 9 17 0x1f20c33e4db0e71b43bc29ceb1b63a4624bf8ac94b55c36c57ce91a68d8748db5adcd2f43bc6d90b1a632646cbd34a1d23fc5b911235ad0cb9892e2315bd0e6aae5aca9062a9660da50c51616945fd0b6b4dd1612ae2ae34ceb1611612fed28795895acdd0c715f36c34a214499d6699d2868888eb0bd19634cd69d22ae3a4e32d456c3e58716116137421ad29d613f18ab59de60858cf92c26586e8cb13f5857f171071a1630e58cdb1ee27e778549a65685c4c8b625b87cac21b670436dbd0a3434c155c374568699828d82c6549790a969458d5f3ac2c6549c68899a1896ccad82dc7d2621de658fa6d9b11865e4bd06d95a628739a232e694c49bade85b86ccb739d0d55c15adea36444222989813da2625e8778988ca362da8538c33745ac569b1314688c5af2de848c3acdb55cb5a1a608694af9d638c1f21a548cef1c6bf9aa07795e34db716e366bb85dcef3045e4b1b2e1821b6699eeb585ad970e316e34cc91975e43541a686982d283acc13145e4d98c93bc38d0b55ccd5a4182c49810b5993296c49813bc1b6a5993354604579c60c338c698609b60c316eab9ce0db624eb2f40c5244d50dea36584585812b5ad0658b71c6d8842ce323634cad0c50d338d6118210b38cd51871a615ab0815e6d9aabf869ad61aa518cb0b098a5b8ab8a106daaebc86d98a34ab598277815b314b7584584c13accd0354d339c6d8e30c53ac5187195a1a53acc143521))
(k 7 12 0xe70d30db625690f71b63ac34ce70ad5643ad790b5242335712dc1ce6c448b4a5a4e516933464c25d890c35bd210b10950ed24472b4ac096eb08245a50d3326698c35ec254c3ac2624bc97148455c668af5a4d5052989584ac8584d3604e90db1a61d636cb70c0a7e2747b8ab9a64983dccd1611da619524f8b116e758f934c1eed298736d3b142177584b495e069ab66ad791875dcbd8ad9616045ed590d50c52b44e8a90c52e56939d39))))))))
(br 157
(br 174
(br 136
(k 9 16 0x32c57827cd31660b334cb717e09134c5dcb32d42d4cb3a40af31226c9d0dd34ce936c5dc26c8716e112748618b713630e579ba10e2dcb313f166538559a565c65c1c56f30cbb8469aa4b8c48579aa12e675770bd93a2a4c319756c2a4469665b85994e6585385e55730c244374c32dc2d451844986c3825da732cbf0a330e2ccff065c9b2f4578cb16e354354a996616e25c599861222a4bf36ce50970e51ba37e60d7b06895236cbdb2e618599ad0a960455d9b15754c2dcadaee24611ecc986699da1591926e85f9622a46686e8cd29c374274b116a2f4668b90ce93a1ca56ca90ceb7a3896332c16e5c99d0af93a15b15ece952659923e8408ad9523b458856ccd2e41f42d4b93248f0b11a61ca6582b63e9026684e8bf12a64828d6313a13a69972bc834eb998765c65c6585b9ba32465cd31c461c6f4c38b71c57b0c32fc1bacbab619734eb185b9975cd3f06b0c31fc6255b15b19a478d38c319256d975dcb30af1462540b11f41bd890c25b85cabe1626993a07d2dc5dccb2d416a698b1244e93ac30c839972ee0439572f45892211f162488b929cd312e17a324eb0694db244588d11925d81f47599230c5dc27c6195e68832e648fa0facc9960c917a47853a3e2e4d32a41867683e992030cb72f23e8919832a630c8f3245c9d60ca8fa649d20891d62e461aae1d2438a734c1862c41f5952ee648e917265865c839772bc12abb9866a93a19609b32cbd09b14e5883e9aa09b2dc559a232e5dc3acb70eb55cc3394ef)
(br 131
(k 9 18 0x498628932f4314b3029c5fb3a7685498a668b184f8970911520c51c5352bcf13446e89a8b72be10a0bf30caf9a76745e5392825485b83124896e3e84e9727484b953199314cd36c3442bc14e6a9221aa5c97632e16648963048ae62ccbb31432e2ec5398a16e6e8244b73542ecc32745e44e96326c4889f19723e598bb3140ce629862f66a9e208d2cc17254c4d48d2cc54cab3142ccbb1aa30cb50a7062b2654cc1956282598bb186048ae654cb198a30c4fcb197a166688429892725c9b60c526cdd2a4e70629aa3341025a86184d96a4e8bb0c5195274a91727382f25c8db2a466ac61522ee6a84fb2e578b19ba658314bb03e9761da5c86a855af6172324bb30c9d0db1923141f59912218a5c9521761762dc9d0548ad96e3e9962ee54c9b0b70648bf6749f09d23c5389c936306b0986668558930d50a92e66d9223344da7e0934fcc18658c365c32c5d81c5d332e6182ac6b48c30ca092360d772bcef0629223341891f4dd1720a9254c50c52445a8488b519c152ce99a16a74b0e0675bd5ec785830c9665970c91bac38649835dcaf19d1935dc6741bace83759d215e916a10a0934d4afb3a60da719733abd8bb865cbdb526e9d207d3746db12c38be81c4c333a68d7b17b64c68d8719356ca98166bdb2e5e58305b8c96746c4cb18a6242dce95ddbd0c51520619531f4acb3a6482dda30b715e28d773a4174cd6649d0c919d312614cbb060af99737466b3a1727484998ab98b34fc5ec5ec23cbc8548712cd976c4af8c50b72ee65caf97b3a434ed2ac21723145f4bd1792a58958ceb0a989f17e1531f4a93ac5e42c64d86249b1f4db2f42dc1f4c90c92bc5e82ec7d26c32c7589b09f17a1c4648fa0d25f9526e8b50a919616a6497209f16e578ce99636cd10b58cb3bc498b902acb58fa2d45c95e5b9aa0d52dc1b63acb761c13e2ec693bc5485f8db16ece858d8726c2dcab334f7)
(br 116
(k 9 18 0x6d8692f46585789d315a90579662c475b2a0af1d69c8659ca09b394758a30cb274612e41767789f95e1765b82bcb706d314e70bb37428c3249b16e1363145d8b74fc2bcdd36c1cace84e8a30a31ba57aee1761765bab66582e4b70bb37413a584db31455c274b732c23c4984995e2ae57c9f16e649d63e8628428b71ca0792dcbb93a5c875995184d303b8e72ec2f4af0bb05d9e22bce71226283fcbb05baae758af32417a2e4eb04e8abb0e7598a05d93a628af37460cad8dd2dc324628b94fc146628b72ccdb05b95e394cb1731d612a5988d07591a498a316e4fc4d8951127287590a1ca5996232421c23c8d12262832e759876143ada10b15dcad8b996b4fc4493a0872c45b8308690692c4ac93a6e9a63785b8c909131426cdd0b70478872444d8a3314649a6768394cb1a60479226984895e06312a6996e13d34c7f9762fc34cc9196448488ac8489da2b6234e713e698bd17e2b26a85799211e324ff17732cb30e70b703bb0a352729225642cc72b022e4d34fc2545bc2155b19216e588c392669823c499a6af824db30b7126ad9960a98b123c439922dcc53acb5)
(br 156
(k 9 14 0x1571ee31426ced17230a0db56cc517221661ccb966738cc8db0c52e4eb0c50af3acc30a90eb2445c856ce72cc1973bc6f1862b67397a04098a738739725a8628918e7aee2cd8b0ccaeead834af2769a60eb31436c61cbc97732e769a61793b475abe141186c5875af22eead9de6681724d8c56249a8669da3ac875e52318a5dc62ade2aecb8cdaee75818c439da598cb96236c3acf734c0bb3dc7d19a6e9461da2cc3dcb90af05d9ce3bc664eb25c244b33141725e8738549da599a627e34c34ca70eb0ed65cb30eb30c7f82ec6191225c759de0eb1f4539ee1de28256ced36ccd0ac8739861f49d18a0868a64495b3343524a9620fa549ba5b83e8d305c9a653824ca70a711e6985e4ab1f4614bb98677834d2319325cc516603e9562fc619de7882dcb918a2cce70c597230c598c536c1f4dd3542d45e856ca91666283f9721792b6789aa19a6d84e83e92307d25ccd3bc16e77877b2e578448b1030c8f5dcaf3ac56c674af3742cc2f45485e97232e55cbb99a7583146f3bc6e9a61772ac0fa6e8cd6743ac12e55aee326b7af219d375733dccb)
(br 106
(k 8 17 0xb55dcb7972599ca1cabb9961669f844853966698658e758c654c49b6374b704b8af163334b73dc32c334db186778778f71b6498668c29de1853bda70f75dc5aa4634a2e415e4e9de1de6699216e2ec18b3953f061d8b394bf34c32e29c579ca1eebb95f2b66585b9b63c413a698558d314e4887b93732e246bb95e12362cb48ceaee56ccd3bc2ee9182c4a734c788db314254469bab58658bb0e53446687b8cb98b2f2728c496961cb91791691692e58d1695842c29fb2648c6e94e05c9a656ce51ee16e7396a31619d5a58d2f25dc6e96130d57)
(k 9 17 0x31616927e37469b16d881c5690e548c6c4eb5e41691bac5a7a316169302c5b0ee08bb8eb2461772e4d35e4850cd0931a630ceb27ecb8604684bbaf242ab60eb1ba9e844ce71a621a72ab60e71a6374728a6c58688e50d99525caf2c48bc889b0e0c53ad0d0619d69b8698b497e0cd434899bac586eb2e1ca3dc758e21dee18344e51770b29ba499d63bc44c699ceadb3a0bd9ca5983256319a1d669856c8591f34c17275986728b18b508f2bc30c47cb33942e4d339c34473ccd0eb394ef0d10973946981f5af374282ce99a7baee0cd122698588648cd1a7314c4ac6758b934cd119a598ef0b936c2ccc30559de4b86d8c33742c4668b51792e4eb39432a648d10759925c85dc53156669eeb78778618669891a5314bdac62ee579d636d370769a63bc5ecad9d61b630c5e46e9a672824c518d32546559d19a7baae1663dcb586256b6dcab8b5b4e0d347c685895dc3142ecd11922e65dccd3bc62cbba169fac207296e91830c246ce96e72891891936334618ab3bd771770d39771a62ecb71733dc624a71933c2cbb3a6e86e9890ef5dd5b0972b669c0fa6483dc7d3745c8b51ce03e93a2fa4d4b969411f2b65cb4a5b9ca0c3394ef05c9de67439477ab62accd5dc2c61922c65b93a758ef058c618cd25c25c5991a19a2042ccb9274b70b936c1725b9567287789d1922d42acb91a5334f75bd610eb18109d0bd3947d674868d192312312ec98694d7af664c2f6e99a3674eb0918cd675775e40cd674f70dd19d3acd317733a72ac233a346bcb2e0e726c2f45b9ca03e8b92dce524c664a3024d892ee28c7d0e52e49d0dd0b73ac738cd34d5b55ccb))))))
(br 160
(k 9 16 0x1aa19d3ad2f5942c6978b2ad61a62cc7c82dd3f3ac1a25b90b58d6163419334d611a51a6b58b09aa1b15859506952f2cc6986ab061a62f4d2b26b281726985b99ab08c995f3558d054afe6c4bd3a5a50659d216e6ab2634ab586bd2f665650bd97f32ad2ac26245fc694434cd584354b0af2c6ac62c26543bc5bb1257cdb16130c5acd30afb32658748cb6f5850cb9932fe30ab08ff6c46a56b594326ad89ea9258cbc864c658c309134d3d19ab0834d616544bc2dd7f0db5847f96b595a50a51634bc1863dccb0790d294a2e59330a1727596eb08254b919a6ab1ab79ca131624f10395650af8ef4f4b28b919abf857d7f634d5058d3d3446287b9aa0f734457c629ce788628528e716e5e8c33ac1aa2fe2ccbb99630d3d15f634c298b39457c15a72aca6747b99a9782e432cbd865aee598d2b167285b8669ee39c688d50c79b72dc3542e8cb0b74bcb904e9727b8978ad334e56343359d01ca5b9724eb0a0e536e15a73b1a31a7bb2ab086d87b89d0b1a622e44e8850bb13d2a49136cbd0b7354274c51a22be354618c51a2654f141d690adaee3ac3146d85e98717739c74b0e39c2f4b716b5dcd31991a6658488b93555b0698d1b7a5ead2c285c834c6a8ca87592262b4a868ed19ab095f1611872ee5858519517ab495f6741b68385b8ef2be0eb334768d51cebd983584bb83e452ac2b5834c66ac22cd6f179316584382c58b0b3a5e4cd5a42d45e8af8ed36c2be6d9720bbabe478d9ad26687782ccb934cd554d8d0e908f16662c6597a17a6a84882cc912f22ded497a6d8352d2b3a628af9b30c33bc16e759a63dc3dc2cd8736ccd59539)
(br 118
(k 9 16 0x57c2f6794f155c34c4446999d20e18274ab619d394868869a662c182699d2abb029e830cca8618cc9823acd30bc8dd30c66c6057734c6d8699cebeaae1de26a136af9b632a62829ceb2ee26c668c68c313629cc134d530d356d390c905b9b61b66193f18a9c85a82d4910912b5352fa4fc9143459859a6a614b50c332581139634d309f8eb4bc2ed8531a9f9632dc274d30be8b734cb505ab0a634ad1469085f452b4a4e40b5615a50348c3157234d31b686b021b634c34454d0d0a99b6c08a50d12e55f6342e4b79ad242112c29de06753954d810c08c09b62e5a555d353040b7182c69de166bd9a515f0c1694bd89f8b7635210838ab98214e9fb1a6899a0c093630c30cb757c604569a634e36c58cc30b316e69b4a0b7182aba6a1812b4688b917e22231a5b99a17755cc35ece55841972f657ceb4bc1d2699212d42de6197d0c34bc5f4d8ac2604e517d0c341cf11110b7584cd5242fc10e10e47aae69829c439a6518ab0eb08734c839663bc17e3d83a4d31463bc871561de3ac14e5a85aaae304d30ab9a63ac779073348d6fc31a6145a8893042de55c5a9822c62f6ab8d08609d6b796eb083acd31661a66ea721ba1572de5b9d66151117317d2f2ab97b0c119ab1a0e618ab86349c9825bcef0b78dd1b69c9074d5530dd0b5157394b709f96369c326b09122d4c10ab847ac66098141c7486d84e97a13a618bf9731735f4c117d2be5ecad97334d3939d59)
(br 104
(br 180
(k 8 13 0x1a66a91120e39dbf216bf86690b6455915f58c41cc8aa633a3e4c39a642cd199562c34c34dbb21658d9155c2de3665c8f111116e36cc799a19acaaaebc81965c85c95a6083dc6594a7289f95f1a631eab90b1ee6684fcab6556118b3bc69b821de34d790c31a68585ad8b6243bc698aba166255b0ab8aba16bcac62ae79432c618ad9a666abe3120cd3955f584acafa08396b3bd7f27e2be4bd5318d0a36743dc6747162c62ccd0ef16f62cbf0bf19ac88c98cd5e5570e71872ec698ac9822b27286e8e56542dc3bd5720e66ab6b28739870479825fc32d2f57c057394a50ef1a6394b90f71a6c5aae18f2163bc2b4d355dbd1575653d)
(k 9 18 0x77828d6b16b3bc3e4ad8c119d2f277aaeb283dc674ef5842ca7b8b09deab810d3356555c5cc5ccb94fc52b1242caf82e57f19aab8afadeb0811a335575857930427e41cef1ba2d65e419a64d79097196b78b5a7e778bc9ce6087b86e9821535e4e721559055cc1594bc9521ce55cb56344f42443e8d0a7ab089a94965458c32adbaae1614fc6555764c3743756b2463fd6f1932c616b6746eaded48b788699d55ccd5941bd55d652debc8334d4aca2be5ed615f42f619629288afab78b1a7a15f2b697aca2fa17e21ac58ceab6b297955d9902e53f2f62f6528bd99a16eaf96f5840c158452b1619658469a1aab857cc14f421aab9655f455d7916f1c9332868b597b3327258b1992ccbc8599792c62f2b7982acb1a7286586557d2ae9e8618cb0b5b1a6a8bda0e31a2dece96b2f631ac597d55d590b1b1a182ab9495e4f10b085bad62d6b79875245e557048cbeaae4fd616546f45ec5f4ceaae186b59616555909517218615e6aad62dece85b85cd3f0cd48cef1a61ce8585baf60bb4fd5f584585536342dc3dc12e26c26c8d2dccb1622ac48cc306696e699ca0b09562cc4d8ff4fc4fd591611aabb8ac9827386087b8c155cdb05d86a8ad64d3f19a19a2d6acb1a1963056f09b1a63345dcc355cef59521))
(br 90
(k 9 16 0x10d6040e52dda56543a4728bd19ab28758d357c3242f4604ad34c66a921aa33422230474b0269ab21aa1aaac8b096b34d8d0caac2525894f4e90a71853a5112d669874856ceb34c60996222668d51532c27b80ee55877106748a72dc1865689894e889a625e16e2928896134c9a97e30458416e69ab26a85855b18d32a42cbcab230a734b28b58b5b4abe8ad27aa4996728a489a9962be9e8b5ab278ade1ee39ca4814a30d4939469ad62ca072ad6c283dd0d654d51ceac82b4e51ce1ce32a2b2bd8adb4a72a1a334196728d35f5614841ce1ce34c758cd5943144345e9d22f275b0aad84fce715b34c1a616ecaa1a74ac2069d793acd31aa2f273866acaa987487882dcc69aa738699d2caab29c828c5d9ee0bc9460ae14a5bb260572b64b85296edb84c57b57ce532c62c4f45bcc0856aca988635315e44fd61098aca5855b3946282f5653e4d30ac93d32cf117d10d2dc5e85ba7a0c12b65857d17d1cab28c0a7a698b09593162b6be85e9965949e9760d34f4245650b75f434c9b18a5f9d205892a302c38b917d172bc9a61a61a6bc94e16e30e6997e27257cc10d330c34c5c9921071067b95b1792be728af99534c584bc93a21a5e4c132c2fab08435395e4334ccaca629d616104896eb2875afa6984c4d35e418ab28628c12dc182698cb5f51307296e2fa5853505cafabc98615f0c162cd313130d5939d57)
(br 97
(br 171
(k 9 15 0x12e7293965d89394cd86db0e1cad189cb16072ad6c58548549ca4e5792b40bb3bc62ce52b4c16f416216e2f56f3941a65ea720759465e9520ef6f4ac8389ca1962d67791a6085dcb49522b2db8698c116f39473b7a56b3a18ace9873acb08ad0eb3046a8584eb1822b4d317915a5ac5ac60b321822b4d33bc2dc6a8c10a71de34cad1792fc36d61394cd0518970ad2c26689898b304e50951cac08c5a726e874d9d0668b48c134cef19539c2ecdd0889a65ecb29cac586ac34d8b4e4b2b220c532a738609393ac594e506089d4e4b91a5564564f11770c13bc58c629d666af227258c608304e74845a4cd0e9b4a5ec33579395615f419132abea723945f42d6acb3ac08b783959d60431413a69b3a37539585350d19872ecd28d32547386d17a36c65cef6046056f18931661c9d062cdb0eb34c77ad217a304e72a42b46a8b28d79770b7312b28bbad2d1854b0e988bb8c0b125f46f4c0b0e342bd8c097b5bd9d05b8a369430e69b0268d8b3945a4c399132a56430436cad0bd99672b0278a7a1813949c8c09e20d21e4cd069ad215a728568eb1b6669521ca4a95909d1a62726a8a90ce9de34ccd0bf3c4354979ca2d24e5870f117a334674b09392c4674a91721ca2a49c92abc8b21de1766d86d9e21823c4e70ef1b619a7c8a90c1255791ab1232b2bc93d17b584e509d0ad1ba254529822a4788604b714a2b4519ca2b26a8348790ef3944488d17e1d65499ace8d60da36c34cf904f8f93accd0d599a182334eb0bd19a5d85e853982334d33bc34c2b453897304e70cd0c1564cc86d94a1969a9e247868ce502b58b3956516530433a728cb9825ed59077ad6624c39955a42a45ac889a33bc395973125ed794c58d)
(k 8 14 0xeb03356f1e21791aab79ca30214672982b585e45e58d3942dcc14442463aca716e57c334698f11d639d974e55917b15f20eb586a8712743465d9826ac4c5872b25dd074f5690568c2982978d506a96e1ca608b5a0eac85b97b32e88ac618b68cb787286155f2c69097b03c85b9d631ad09ca179394c15bc65539565610c6ad258c57c57ca70db61c304e706e9a63bd774e42f2b78bcb0e1d6b18c6ad2888bc9772d21696643c46086d99ac686e8cd192c0abe312b1a0e0eb57c6e8e51ce97aa63020a9614624675855bcbe85f5d32c66956b16f5ec614d285b8c299d6c56f58419ab085b8d294eb58b08c29610ad5ac7f156b19962a62d62d65b996979ca16e19d2dc6686dcd596ec09630cb5bd6117b0b79ca65819a584b75ecb783356561ceb4bd2112f3c549))
(k 9 14 0x20e3062ae49976668d53bc126778c902dd212725a4bb0bb28cdd0779562ecd53dc56cac81ee9097b524312b4aaebe83dcbb957394778f14d42a43546e9ee1362dc519ca1ba48465d592bd6532c05bade5857d0c5aaeb4b120cb3947ca6a0cd2ec2ecc51462425b85b9ca15732c32ca316e54aca0c50ef33565354db01d662ad227269aa61115256f0d5192072a5e66a92b285d8669073ac4e4d31caaf816ec58c506e9762dc699ee18234c5b9d61a61a6be9ceb28758c51a617e3dd8b1ceb4aae09d39c18a9c91134c31a5c9aa193354e5083a721eeb496f334a48648909aa31a6682a6b78d5634c156444c698c49d63946698a394778d50e53ac3941d672a1a6985a4d305ba62728f90314b768ceb335652a4608d31ee3bc2626999a1a33341622dccd314eb0668d320caf9cace8738989623e4304d515f32c1a61a672ad241c2c44f9d61267c99ac6aaebc890831ac48c99a63353f0cd13f484695395fcb7ac20d31ce1266aa724bc274374a919a83aa61ca5ec19a888d55bc42cd28bf8dd3552111133ab484f8eb21a172122869aa9cab21391de1deb49a61362ec2dcd309b32c564d539c1529c8b93ac3165484da426e82f63153f30e7583e5612f262cd319d21a58441d790d362cf709309f34cef33428c7587593113f1ba0dd5953162c1cec5a1a698bc99672aaeca8698a495732c3124d4bb0bb1465b8579aa2f617a5b99a2ae354a49960cd62cd33dc5643341ba5b9467b85a559089a92b78bdabe55ccb0cd1111572dcb10b10b12c29f889354354f91312acd339419a2dc60936122394d517608d444568ce98d3544c4478ad3341aaac9820933359709b1263355734cef5aca7)))))))
(br 152
(br 160
(k 9 15 0x2ee19d594c28c50c53ac1c6ce99a97834d3d2c6838b59aa06155f41ceb275690644435a524458aca654c28b48b79696145bd6516b624cb17b0cd57c1f4cd2be48b4a34a5482dcd515232ed6b8a2dccb97b0e2b4a54a7ab487155f6242ca6255b65457c57d6f2d22bea5b0a9782f56b2de4f4ca858cd2b2607597ad8adeb29d2728ce84fcc38c3ade5e89d0bd9ca56b7a31e18a97ad21d2b38274d50b495ad681964e86abaace97aaf86c4ccabe19e2be3bcd50e31aa56858d7f2f660cbb9961aa83ad29e9953c40c73c45fd650e517b2b43c46ad796252f0e71e28382b4e53a5636342d41b61e2bc8850c33c4e519ede95a069b26728bb38cef28c31cdb09b394678c53c4bd5ac2eeb58b5a5e668c48788cb989395bd18f2d666ade0bd196778c552cb38618bca967246256f0810e51f418ad5b3235432cb295a2ca5b92f5c4b592f16e2e2659990b763c35665b46366bcb9a6682f45b84e9961a632cad3941021d2498db31e5e8628c71ca2f4ad3c41b35e4cf983346366bf9962f25b99ad6813a1d21c6678d509d14a618e220e3a4690d520e4897a7882b4f91a72ee658cbae20e3354658a12f4cd6755f03265bccb96e2de698978b3996d695a18f0db65c6256f2dc26d7b14b2de26c65abe09110a6a9a65e8698b296e4bc5eccb634e5038c748cb2f50b0859965681b6316679d219ec797a1b630cad1ab1772f4cb26c32c684c797a629e231e2ee18e8585e97710b31d5f32c698292659ca07d32ceb2dc1d6658f13145942b4d3354cd58d75)
(br 153
(k 8 13 0x17ab182b45eade19654ad61d2c080bd6756b15a6585dcad1772f431d6b3a4f10cd1073c57d18f0cd0e95dc2eed79732de694e556418e7497d1a6334778698ef1962dce55ad7519d1596343557f0e91de1ce6285e9b638c748b51ce65839c7799618639d9d3955f0e718619639cc782f4cb1deceabe314d55d4334186334af9ca4d8c50b48da2d4488332b396aba98a738e35f42ee4db1a88a96057c6e8cb3045a8cd4457d0d99b631cbb8ff0c48bd39434d771773354914b0a58cb3157d06596a5e9cebaab60af96a1bd58caf86091a2d6564af97a788de9632b2694e516b0cead6afad2c28738c71a638c31cdb1aa04f9a7724c10e3182c98ad95f604bd21a16e56c779a53943546d86d96e3e47b8af9493bc7199aba85e8699822d65a90719a19a18ebd85d8cd34d116353f)
(br 97
(k 9 15 0xf13621d6b78bea0e0d299d4bc710bd1ce568b70bd1ce2ca8398217a6a84e8d28ce93a395b132d6957c58c9796b15a1992d6be99a2f22dc5bd770c297758c67419a549a558d6537a674b2ade2c6549872f6b5a2217b5946155f0b2b3ad28b2b12979ca0f116aaf86d858ce519a65ad62fa97b020cd58cbd9870cd34635e41cf15dc16e32ce51a61ca6d8659e23bd6f097828d7732c38cad3c44e858d810bd196b79ca2f61ca698c51de66ad6baa920c48ad152dd9891815bd9d195564e50acb3a789710c11ca1ca5681ce4a8ef30571635352ca1ca3c437a7295a0d9b02568b793a2ee78b3a1b607299ebd9362ee2b4d30b72d628cef04dae2d28b898a66839460b3a18219532232d9d3027295a1961e20e31c47d2d4604789ca58c0e2ce9820608c2ce8e5274bd4d5750b786d8608d19772a4b7694ac9ca1ce0d35946d8ef0db624bb9820b92dec48b18b71b6b28c4aee72b020c160433a2b5815dc605953c4346b28d186d9a6cd98718718734a665a30ceb0ecb8294ad6455f0d316e3bd771bd0931b6438d18a90a5665a5625694f55714918155c312ab8468c113ac2862a22b48b397707c95a1f24e8c52ce788b51825eb120db624c1b2e0cf3c471af62ae2ae608ab9464453505a8cd32c608568bd61435460b3a19a6746a8718e74bd9757c2ee6a8cb18d33a30466aae77aea2de2c6cb8af8b794e2be7399617d2e21cebaabe978609bd18b6759b15f6ccd39a15d4b498d05a8cbb1aba86598d2eab4b1213a6357155da317731218218215aceabe18955c29cd59571571cece873982af8af89ab36b3873b0665aea2f62ce18d59ce54d45bc28c65aee55cef18a8881e23055f5d4468ab8cb8c7614bb9de6a8be8629d618a6a8e30c539d2f5e54b)
(br 83
(k 9 15 0x33a0e30e335469b0eaf8ce9950e71712d660b1a18278838cb52ce675810e518256b1a1973ac34ce74343959d17ac5a1a308912b4b51823c5cd0eb0cf65468c699ced8834ce761c146728d308738d6b5d46055f19263c738c1060b4a64ce518f3c439d8161cca838c75aca302ca99e9eaae0bd9e25a4d50ad5d48387790b5ac7185956b3265ec5ad7534c5d488813d68c6ea221ce839a6126c186746cd65302979c6c385d83957534c674e35ad5f0d3033d895d4af9d61d61a673aca15a71824ce713d2ea31615a4f5b339c4f8438eb3165b9a625e17b24d5f31e71b0e1ca3ac35415a729a6738e31a52dcc786a8cf18a97b2a03548718b2dc4d9ca698ef12f38d6b55d3f0588c795f39c57d2f15762575065aeabe8658e31ceb885fd590b113e39c7188f99d68d5f15f1cec18afb120cf4d4718718e51ceaf8649de31511032d7557c28cef175182629aa0f1314af8e34bc0e744c718739d6af872b12634978788629d638c6cce533d575e54b0e32d62de1ba30e97aca16f614bd9870cb664c0ad67286242dd8733a15ac09caab824c71a5e19e32cbead655cf1056afa2fa8899a0b519ab2868ccf5bc1e230e66a461625b8334cf15a2dd8f0cf4bc18a34cb50cb39434d9d39d5710b10719625e518669c6788d31de0cb1a6cd9873956b5d549)
(br 90
(k 9 16 0x304634e71c60cf19634dcd31a39c34c33c68cb999675a1a1ce34cad0bd38d751872ca0cf395bd0659d2be82f4e534c16e1d2b2ab60b756d8918f0389897355b2f418e758e768c698eb68d970e91ce38d7756c56d875f417732ce50bd34c32c18e5eb7a748bb98738c2167187496f1e26587899e09d3a4d35f56b5d45c4c389795f5f4b584bcc51a6b299a37a1a613638c1a63895a0d32b45c4eb3144eb7a1220cb62438d357342ddb51cd34cbd5d5575240f1182c6aae0d319a19b5ac5e4ad6f4bea920e752486b2abaab21a3189135222bb99519532433d8f55c34cadb0ec083a478b2ab382a463cbd1a51b134a5b98f3955759455d5902dcd8aaeb28f157d3d0d50613a4604c102a4e561c6056b6242443985acad8c2c98970ada16788354748e31dc888d32ed750c485dabeba854aca2bec09596140b5af6789812e2a48ab8c0b6225e54aca17b68c35467a162d669aea1c6564b28548699ca3e4c2b021ce2b6a486254959434c5daae32aacaea56b7a2220b70eb33c69b462162b46a9c619e216718d35ad7533434630eaf816ed19d61ce5dcd31c6ab871ad62d6acaea868182d2aca1d631c3ac316b9aae678c49c616e1ce889a6c08698f157caca7a0d33a460826c5b89f1265acd31c61a61a6758e333d576353f1890c0a7aad8739970cf25e0cb4d4e7065b66c4aaeba855ccb055c9b073aae62aea758ab9d238d711711a90e331c55c2fe868bd39ccb0bb196e3aeaaf8ba8c08abb1a0cb4d4434c50bd57d7539c19e88859d352be659ca25e0cb57c32cc55d433473a222be314c13ac39c9795738c5d4d55e54b)
(k 7 11 0x17a16f5d4cf3945d8f116916926ccf0cf31cbd3c436c7185b9de66826cdb0ab31c354779c67290d5d40b197a6d9ca18e718335692bc36c578ab18e2dca90cd2ed654fc2fa36c678324cf19a2ec639d232cbd0ab3bc31cdb5d4f11ba0c0aae2dcdb051a6a2dccf0ad31c37a548abb3a594cb32a0bd32c26ccf0658cf2f4b70778cb2f49798e19e16e5e8cd9b626a2dccb2b419e4d8b73357539549))))))
(br 137
(br 154
(k 8 14 0x6042e5672fe73a965ac1d6ba8e7564b503c98159c33abcabe1795d55916f052ade31c3e5970cf156bbad6a49ca05a8e539c62872b3abaaba1ca39c1ca39d7557c2eac0aa61ce1962ce284ed1a636c6ead6ac98204eb3a72860432d6f564ba86043b4e709d67436d0d5d55330439c65abab080730a13b58133c68aea3ad531755843ac73a925a89e85ccdb2be27ceb1ce0b50b5604cf0c53ac1d66d97a18a16a679ce3446eaa6ae8bb93d06d8bd1ba30d811d617a34425c6ac6d86299ec086d8cf5bced0ce90a5bceb5d553305070574bd3ac30c18a6ac8f2d42f4c117319eae9ce146718dd0518ad16b2ba5e8b90d58e25a9c63ac0c73562d5774cca98dd39c0e73746986997a36d33305590739591d660861cc3374aeac2266047af2b398a16723c609861867185a8e3182564cb071af2678bc9d60e74ccdd52d39)
(br 175
(br 158
(k 8 11 0x58458d2f39466460aae18955d5d0568cb55c61d2f0e535460ad22ba634a10574a16a40b1395a94bcab8b486898755ca50cbabaacb822ba2d4679ca3c52f0ab9ca3c4ad0b541c2dc38ce515e2ecd50b49ce5cc2ed5730429483883afe2bac48b70d110730c2dcdb55c0e75a4b9304a903ad5d2dc1862d557354584739820e75a4aea0e69b160e730c196b798d12f362bd8608bb986ab8d4b0e728b78acaae788ab9a30af3441ca6894a2ae4bd870f1504acad20cb3acb4861cbd1a6838918cf1a641cd55759d)
(k 9 14 0xc08769ca25e584cd0e50e505e9ca3b56f6159d0589a55bc46c5bce51e555cc39e21ca3465dd993345ac61cf10b597a2c4e50cd3b42b6b58b0b0e5ab02be85b8c28c0aee74868ccb0cb1626985bb0e196729230cb1c62ec6187596ebbaae33662c4d833cb72c4c29870b165c3344db428d8bc866b8219633469b3a1633b4cf0cf34474a0eaea920b538c26ce50c30eb0e510d3b5810c098673875aaeb09820c92ec738e30579ca3b46099e748618970e529c29c9b15e2ee12e4d8674ed29ccf0c919a24c53825ce516a678388bb96a619c68d87187195e0e5574668b533c5d8b28579c655cc33545d45d56505e9e23944356119d0bd59d750e5274c306757d1695d47d060ac25d50d344604d9ab230575175274b48ac9693c446cce8c139427c498608f92ee6199abc839d694cc1ca5fc2759d3a433abb8cdace5fc24d9746c1aa39d7f185246728bc97730a48cb91791ca67aea3662f25fd230931696cce717727c5dcd1986ababa65a960d55ec6587399d5a41aa78b3217a5a815a6751b2d261c5a563335650b919d19d3e4674eb0cb16e595690d563ccd16a05eb3a5dccd0e9294f163413a5c86283b4b93a25a8cd0cd2f58f0628e31d666aca0d12ee17a5099a19a48b3a17a5e42f43ac83852aeeceba278aea16741c8d89d1d24e9d633c0d24ea0e0f141c916a42365e85b8bd41dd11771aa3accd0a9177334cb6746c441c66b3a33aba86d9aa16e74aca33a30e6151b05aa0ec48cb2d63a54957541))
(br 105
(k 9 14 0x15b39c65ad22ca32ca91611630e35956b0b0aeeba99a2ce16736d9b073b421d62c67396e16e2f4ed5dc0e95dccf5ad5d0c086d87596e41c65aea2ae56833d7519d69561334161655571d2be8bbade1d2b5b0212216e3a49d0e92b2244ad0eb3342ae568599d2768c09ceba96a2461862de678db46c5ac2ccab32c749ca18766c41c918cf5ac0eb46d9b1963a56f06db122c4618659ceab85984e8e50b7334cb09d16a748738e941d7757549056a662ca27cb518221a574d509d2666e85956b2f4618d988f2ce5e8ad4cc59d9716763c6cd7b0c15cce70bb97a39c2b27398f0cd5942dc91aba2f21ceae97a5a85e8ba8bb8b930a5e8bbaba73a661d22f41d25aacab5ab62f62d661c3a45dce72d6b3aba16e2ca6d85ead61d6c786d8bb95631e5dc2e5676cce756d410be90d1952b4e70a70e75dc38d235746d853ad618a354136738cd2c45e8304e727c5b96b2d415a2f4bb9ce374c355d390479ce20e918c085e90719d5855d0e716a9caee166cb8b493963c564ae88daca584a4907196b7865d9b0db1cec79775cc504304aeac2b18768ae8c5b1e654304c78c30eb5755910711e63c23cc1604e7039c8f3165a8d10b73b42f43948f30d7755d3d)
(br 98
(k 9 17 0x15d36c574c08c095719e594ba8ae96a3058954d37074b0233439c4cccb2361e26aad219e0b539c67873afe658678cb28c3ad570658d99667386e85985aafe739261ce4f84e85a92e55953189146679d204e926244e72466aabaa58ca8e72d61ce5dcb5aea59433c31d8913ad98d9aee73831ce72dc918379b65ad5d0bc9ce2e6ae873aca5a832d5d0b718729c4e8c139c6d823ccb14eb582eeae88695d13aca9ce5a8574a91ba3c46a85489d36cc355c4cc0b92d4ce85aafa305791692ea2ce2ce65afa999ce16a918cf0baace594578f11aa19639cdd30d4b023c933ac0fa7499e13a1d631d5d36c13abf97714e0c129d87075aba2ba548c108394e4eaf22ba5a8c339c17a1b6ae9d62d66e836d5d31e73b12a9a720d199513aba9d61532746541f2abb02be9ce1ce2aec09da2a42ea2ea5b96a23632cdb15a0b75d4ed3342ae28ceb15a19a8d85ad7d059ab6739d21955f45f56f2d6659e232e5bc32c32c32d77655572d619651875a3613a28c26e3e99e19eb58274e71d613a658cf5dc0b55dc3c92e2742d4b319eca9d2aea92163272b4852cbd9693c45a59916a02759d59ce709d54c2e416a738c719e3ad0d0bd0e72759d56d396140af2f5391392442b4a95942d63ac33275a72b299a0cd52c33d6b0bd59433439cf117a19a76ac609d6cc6cced19aa9aea1d21aa3a50719e2926d8a99492ee75833ce91d66586d8e95942e456ca99774e432e2cd852b613a366638b55dc679d22ee56cb70f113a2bcd515b2a659cb196541ce757541)
(br 91
(k 9 14 0x344f92ba2ba758c1186175302bb8c30c30d5574759221861b66a93a1d65aab20bd1ba2ee75aba1823ac6a8cd2d46d8548b504eaba638c10d5654c39ce0c739c63cb59ba31e6da661ba3a430cdb0c116a75aae16a1573ac738dd5743745ec31c5e8b365ce74cc5dc739861653746a8db5ad594e455c2a55d15b2ba152186c387913aab817a54abab18ab98273865d632f45aaba0bd5755b2ae3040bd39d5d61c539d61636044896116a2c66086085e9b62a439d5d55ced4f405e4d29f26d85399eba811276aea7599a1d62a42a4ed6046047386486597a1d67c83e9a209d32c27cc73a456ccf1daba96a2ee2ae7384e8bb96a32ce91b616a244d10b51772a4ed0ce96119d3b5773355d524076af6baac20cb18ebb8ed1d616a738674e760d5d2d209d15d2d4e91da1b666ad607498e33c6d8cd4e40ed46d771971ce4e8b597761d5d0d50a934436ccd5a55b0524e91223ac39cc4952ae83453d13ab48979612ea36c635970bd3b4cd58d41)
(br 84
(k 9 14 0xb285dc8daba1b632cb2ade2ba2ba83ac61a736c36d8f55d3d07187189f1ce638eb56c594c796b0b29ce61aae9c8738db0bba3619d39d0757438d390d8a361b683ac6a083956516f5ac2f2838b2ad6b18b1b0231eab88d9570c75ac3b4b5aeeaea9216354c2f4ad82d55b5942f460aae15e6e8338594dd46c57aba9c81cab2ade8daba768c09826543b5870e52d468ab610760461c6ea7231e8d8c09ca2de60aa6186294574ed0b7b4e6d8528769b6c78618569b61ca65853b1e304e755d3d10713919d574672361ceb188d88daba58cbd0b1aba5acaf0ce967574cb5046143445bd1b4f45acab99625e55cad065ade58cf10e52ae768abb0232e61c32d6b2ee1a15dc5dd232d683865873b0e46c48ce555d5d525890b2a722caad833c73a72ae8739390bbab68d833d5d1ce838adaca2364bd63071aee18673aae2ba2babb9652c665a7a16b38c38cad0b59c6658979d62ba7686356327273a820c746c5dc604e755c615630f11cab5815a66a3632d650c31ce48c32d6b17755c32e61cff46d5d5257b)
(k 8 17 0x36ceb1ce1d618e177196a4aea2ee1fe5acc72a6ae9d22ae6896a5a4634b483ad4b55c56c18f604db186ab9694f4c10cf18e2d68d8ae8ed58cab8bb8b5ac60d11f55714a6585a8cb2ae5685e4ff2f4688ed14e5fcd399e55c32cbc9ce19655ccb986a58a58c154c0c79b66087397732d570c30c33fc5dccf0cf54cc7a369e8c994b2ba999ca15d1d2a585e8db19634541065a96ab82d4b58b1a0e638d10184bd3a4db1772c665865872831c713a43497a07d32cd111224432c36ce928458abaa49e20ad95a788ab9821b67583ac8d8af2f46099e15b2f455cb518e61c579ce2ae17a2c55d2d66ea720c739c678cb8ff0e51fe12e61aee0bab3658d971635dce709314e30cb5aae65863829ccd18e27a7299e2b255cb59868d80a732ce76cccd9231bf2ee19e9b98619e3756b41c5fc56ce70ff5dc498274e72ee6585ea4618eb58b594b2666e831c9196b2ae5a9922d61774e55d15d394cf3a57b)))))))
(br 127
(br 154
(k 8 13 0x728b1872b02304675750d11631b660a4a19e30c6d831d77177185304dd4cc18671857a66af8193674c139c049b2660b7a6aced59d3906095f4e4b79751e265ab21b633a344244bd0b517a38d8116739c689cac08dd15e5b8e758423c274b1ace2ce599960c59d61ce68952374374758b92745aa229e8d085187889d2ea2ea4897acea72ae82ba2f4689e21865749d0a133c33ceb14a2e5752d4cb0659775d4a30618cb0b52ce564e31b6375391ca56810d30db1266ba89c98b2e65fd5915f15f2c659c5caeabc9822e233aba8728eb163305791790c330472ace1771c65e84d8cf0cf29c689ca09d1f4c09baaea22a5834ab18b19861a2b7ac22be1865e4ba8374e53456344549)
(br 175
(br 160
(k 7 10 0xbb3a45b93908f36ccf83c89d32c36c738cf09331c1d27596e19a0af5dcf11ce65ac615e19a7582a4eb32c768659b62362ba58549394494b093939cc318f0e939d330cd0cd2bc1653348f1652b53917515e58ccb05c8e52bc5d8b53a4e3)
(br 158
(k 7 14 0x5bd2517f1852c6498e32e632cf10af38c4fce70db274c3874ac6928ce98b1ce12219e499d2374244e34455d058ce90e1a22ac874b52aeb1a038d7f574e93940528b92a4e319636c344f14956909b1960bd23c275a316e6186ad7d1d217d3a45a4c313f38cbd49432c196ce9e227e718b90e33a462cdd57431c619da11e36c2a4dd61d39)
(k 9 15 0x3324846b46e8ed6146143956f6743028d99906ea36c3846cc35bd7d09d15e2c437474ad61d25b8c58e32c630aac8658dd1c6668b18579c6bba220f12c65cccf1a91a930c3a56337458c0e25398675a36ae8b38638e75e46885a8bc9d633d5d05c9ced18d58d596a1d639d750d19ca18629cdd1da346306619ce60ac219e2ee578999761767685d96a1232fe4d8bb31c2f231c5e96a1ced19967483acb50d39b69985fd3357417632ce718e176bbb060eb5e5630d12ba08f3946594e15a12e478a707f32ccd38d110b3aba374728aeac65e434eb19260a72f4509633b41a26584998e18e618618cb1ba53b068da9605e8bbaca6356734617d2f4d1b16618bd3a46d8c31753ac304e7123186bb82d4bd19a71af217d67469c5e88d98ec08c09ce302ba9da06eb02bf9774cc1ce356594594e35dc495a95e439c1d65a8dd594594e36042ca604bd0c73b46eb4a0cd5e4718e7196604b2b3a17626c1d25e9963ac2dccd19e2666d82e4cd0931765e9c6baab65742ec6e82844e8c1374c317733c574eb0bd2d633aae99636c23c678c338c6745d49296b2ba718468a715d30d83266cd83b4e316730c56ccba66306ae9ceaca7226639448cdd08d0ae9922e4e90bb9da689760d394e5ac9b2c66783b4a7072a3611b574dd31c5d9260a72dce704796e222538e917346c60d870b09822c25b849a3676815eb0a4618a434932d4eb16318324c31cb5ae61735747b04398909b1ecc70c2b4e4ba662e634eb18d159459cd39ce6d85d88f038a725682ecb15ac0f66688f0932a41523d88f25c2f4bb16b2bd2538d3f)))
(br 189
(br 160
(k 8 16 0x2b4678b28ae98e7282baa4a36688568c31a23955d19a2b4ce85699d5951b0d119a186678e35ac3b5390e3494a905698e2d45c8bb0b339c5f9d207d3c42d62d6b19c639c0b35747d3c4a932c08519d32ceb334688688678ae8fa33a669967885f824ccf46c46cc339433a66857a4a7189c84999e2d4294659e21372cce50579ca718bf3a48d0678af3c43b4ad0caad2738eb01e4e713a598a50e71635dceb19a65832a196738b92755d15b2ce4cc574b315d58cf13a4c50aea922c6b28ad96324c618274cb2c6758b29631a72ee658b18932ca72865986058aea62d652922925d4b09ca5999a2ba2c2b28af344584ae8a4ac676832d390a493aae867893394e915b1610c71a25245a4c556cb32661da5746884e996b18c339cb7)
(br 159
(k 8 13 0x11b33c3c4d11253343b4568e931434459cc50f629ce72cc19a6387488d91a11a5399e0f117cb38a739cab03b8a70b327ccd0e9314679d60eb3345a4788ed314166668d11ec2d4e92ec2ca8d91113924a32a4956556ca903599716129cab0c51592c229ced1d25d8ac856d752c258ced0a718a325251612d4eb0669ca2ea4e439cb9ac219aa49da2c2c38398594e525c2ca6e99a2a4d10ed054992758e74941232ea42ac25241b339549594a72ccb70d998f56c18a3455b5944445b91b52439431c18e74a665a8a7072a2268ab21d2324728739a237561177133524b0ad64d80f666a4a2a4e3)
(k 9 16 0xb319e469d2196738eb1c61e266826d6b266274dd09b3b41ce768dd1651865dc76ad65b8574ba97a19e18e5e863aca74826cbd3c42dc598cf0cd32e5dd753ac2ea599ce2ca5dce30d48cd574999ba1773ac5dc65ceb19aba8499ce374718498b33c4cb56d390bb1a709bb26272d39612b418e748e75fc9b09318697839c9b1d638c26e729868885085a9262ba4e83c4f726ccb037472a5e0cd1c6618e50cd1ca68a22b28679d20f768c594b3af2344cb17f2720c368c68aca18634465ac2c682ac718cb3a459cbba22ae91aa582dc5aca716b2c22d6978b5a36618e9394274ed029cc346c31ce91967885bc9783455b46c749ca0769a330e5ba42b08749e230cbb9233946286049b37446cf11963a471ad6be87691b0b71963156b0c5187695610b5b328899a1c60c3ac275816e75a221665ac56d1b0c311a34511375993340dd1a29796e1621362dc718b334454a222222dd6b0b31861865b92f2b429c6f4c3163374c295b46c749cab283a45b9ca0e93945b8b59225e82dce52b439453872ad64e87292f1d2274ed065ac60b33455b09b5acf103443e96618675858c61aee7696e2b68d830cb72b46599aba86557719e35e3156b0dd16656d7f0cd0b33a634e58c3756b1a75ddaf1a76745bd8b2dd610eb17f16e4984989d32c624314ab196b18638dd4cc718638de98132a5657f0f632c5b966748b78c70e31d6cb8ad8c5ade0b3374374c31d6cb96e1973443749d15273856c7596e5ad870688dd30c2a4e31960e52dcba8d7ab62b665966bba220f73ae65cd09af58c3756b0bfb7ead84cc66cb3186d498b5bc2ccad8dd61d1b57549)))
(br 196
(br 98
(k 8 12 0x484604b50f10b3ab64ccb19ce375691a907396ac096359437458ce70b19ce60419e48aca7488f0b315e24c2a5812ca8daba18217a6fcf1344d19335a459c9d17d2d4485610998a32c6604e91672ee6051b5754b07495e2ea0faae8b50eb2a4cb0f12c61e24e874aba5d4e75043b415575073a4248828c7d0c74cc36d633a4912362a4154cb5746543488d9522449093a19e2347d2c42cc91574b59d22b61667496b23c236ae96b28c244ad0a34bc52cb5873ab60fab18b595d5dccb3c549)
(k 9 17 0x1793c46755d065ac6b482bd5d5acb38659112ce18146c888cb2ee59892a6e9e82f4b28cea3623624a59b021ca1ce68a2217a6046891123d5d4fcae9b639459cd11ba39c1ba4998e38c6046056532a59827e61cd138c574ed181374604e51b69e838c68aba9b8718ae9b6998574dd0933b43b4499ce1ba719331250dd574db32a9c8738b18b932d4156c66456d3f2de48414a998719654fc30cbbade34acaad61ba44465ac60fa2b62cc718688c332a0ab3447d3945ea220bf17a889462b65bc1eebf99734eb18cab0e8daba0a746c658394b311b3755d6054903a465b3a5854108dae617739490b2617a19e888e71564cc91aba5942666d8cf17731d6b4fc5944cc9faba0f111157465aee4dc48c99b2e1d2c3ad6a486389c91b1967b834ab0afe63da7057488b5e61872a665cd770db0bc9a2b0a6ea58304db17f4e4608bf9d22fe3d8cb0ab1268d8748499491ed3333ee384989f941166c996b0935cc918e8a66cb98e32e2cc24ccb0ae9664e57f39c2fe738bf0e711e2e64cd7f2d66db0e1b63047586d9a219324c64cb333d370ed11b31c728eb1ce3046e84e4b333c4e43c55d2ea65aeead9363020e51ba31d83196316c9ade0c19235dccb868b0eae96f2d21753ac678679da2ba6ea7219e2726ea6e4cd5b0304688c6a42b9ac22c2b8872ad61a22662e6b09cab482d55b2d62d6678d15941caad8b33742cc584e958c2e4748dd0549ba5e8bb96333c2f4888599ce58cd15753f0e515d04e9664cd5b0b358c5dcc339c3a4cb50419e344768e90b1152316b19baae82ba6597a176688b09ce9081f5a5061294694b19521a22c419e30ca91f55d1bd1a237437ab194a6a56f0a908d30c74b020fa2c6478ae8528ad584b309d0fa638478b32c6688e9244e5524b7))
(br 98
(k 9 14 0x1d2ce87491b5cc1ceb8ab617a5a56b15d1950e957573594574b2ac627ce70c16746e8608e74343b4b50b99da3746d8af33439c5aaba1ce334608b5352605655845a97d34ec08638e75a468cb48b09631cec7aea25e2c673ae22e61735fce717328c8daba1732366755d182444baaee1d62d439cc119a1826d8dd069c91574e95954b1630cd5d458cf10cb0cb434cead21d232d5d0e95943c4172748cb5745744949d5a4e7504674ba82a83885fc693a4b593a1ce2d60fab29d24886e952ae8444dd0eb122b08889b6668d18ae846ad67487496b23c3a4b59464bc39cb58c732cf15242ce23616674b3a236b9aee39c2ceb48e756c19d2e674aba0b7574e75c423c5b92f15d39c0b333c5daba74aca16a33474818273acab4839c65ad22d28dafa2ca69c39d8f061acab38b4aeeba8baae21933a43a47391e0cf2ceba996aea9619a2ca5d56316330a196ba9e215b3ac6d8548ca93a73ad21962ea3a5650bf85a972749ceaea8219956c908cd16b1d2c0833d6b16b1da66aea1753a45d4cb58c0a746c6599a19a90aca0ad9d6bf833c75afe61d1b1872ee2b633cbb8489d6bf8378912cc5fc488a088d6549d3a55d525b315d0b3963574e70e95941d64945dc5957346c6daba9f8ae8598dd59426c59a822826d8598f132c505330eb16e9bab616b2362d6659e20eb5d4cd12f11b4cd810c31d62d665ade1e235a1e2658cd1dabaac62d6444ba8758cd485651951953c46f4913021ce15e2fe638cb3a43a4b70bb996196bf9d62ee3aca35d42ca7584d99631c6d8dd09d3a51b0dd5ad5d52597)
(br 203
(k 9 15 0x31e67414a718b39b632a78996051aee668e559430c59ae632ab282cd636051b0db23c2ce3751b16724ab19961b158c36d2528c375390c91ce8884956316332d414f412638c16663a360db4948f066aca9c9115753f0929952829f97d1415c458c9f8c9b02b288d9932821b688aba282575330479b69b86e8428cb3ac738889b69e826cdd1ce3022babb8dd38c2ba6e8e332d3956c5bc9f9810cb2c62b414a658e52c651ad619232c3acc31a215a214db18e1635942155d3751b029ccd1a230cc29ca33a3ac56cbb91e62c18eb19772b659aba88a922ea1963ac738dd4e41da395814f45056b0e72822b69fad20e558c748748dd4e49b8ad86ea729e83a46eab69faca0dd2cc2cc3742cccd3ac374b186e98e49a7e30c1ec5586886e996318274b19964989c9da23668b4262cb30c91ba518c5892b065dcb99869e8748e51ba30c73a660ada727585a9d23946889c9ba9b830d651ce32c2d45c9d2a0aba1ba4dc4dc4dd5d4944dc2745a937122ae9d21d6ba888a665ac5ac5dccd18e0af31ce90e91663accb0dd2d6618304bd3b42cc18ebba6673a72222594ba8769d29fab20ce861b162ccdd574738324618dd0b11ba8d85eafeae9d6236c0817a65864986758e75d42ea538ae99d3166e81bab2a364442c5752cc2ccd10930a73acf71da66846cc70b12226e856cb18ab46cd10b182cd63574b9a225bcc30b2ae6316b7a5e13630d6b3945741631d63eaba4e98115d244e9524b7)
(k 9 15 0x6bc99aee16158cc98374a35acc186e9612d61bab99861ba5ad650c996333c6e87298611e2ccd15dd372de2ea1965d4e90c739c63ccf1ba2c61ba9c9751269b89ca66ad89c82ee768b54e4c396f56c3b468ac61255656905cd5918362c44474acab795b1830e959460d8b1ceb18b08af19659458ce916339c2c67498b444192d4b3abbaba9e8ba85ad75594306ad8cead636e61cd9ae62e6c58599a311e0e95cd375dd5d15b2eeb48738bb9651ceaeac60ed3ac2ed3318e1d29186ed771752ee6395b316598b28c19ce63c93099a2262c574e958d590c99260b3126d7b0eca859a6e2d6db8b5b0226ebb859b16b986e86e94e34474a461ba3b4574eb0b324c73ac6b0a7e0a915e728b29a22b62c2b18ab1362c656c394b1afe638c3986738b796332c2bc1cab290a15e24d61054ac66599aa08548bd13a22216661c5fd9d08962d5d088aba2bab593a10a54981374214ba8619920c3325610a72f42c2ae84e9866e9d60732ac9184a8a530c5f4469660ab3445389b17317f30e62c25e66ae6b095b12f2ca30d6f2cc910ae90a2c6889527283081923e93aae8913a549)))))))
(br 117
(br 172
(br 118
(k 8 14 0x222ab89ea3641cc30e72ee4d89e8b1aee1ca4e5830933069f84997752455c30472aded386095d1cabba7a33a5d424cb30b3316b18c1aee9f8285771869bb4a30616622261aee27e4e4e7177525b32dc4e430ce70cd1824948889baae2aea484dd775d427cbb8934fc2ee668c34e4b765c27cdb6ccbdb16ab99719b09f36d3f0a732e6185e860a7e7382c6cb9ce16a324738c155d3d04fa7a32e1ca3053d11e5b85e847b3630539186bb84e5c11ce316abaa6524d30b096e19a52c5a8b9444838ab9821a71a711ec2a2214e4459d0bbb16ab9070d358439486aea9f82f51116e2d4608b09ca9e8668c11731c630c6085a8bd34d8b0c33064782f45a96e2e50d4e55f0baac216e2e45d4b5146ab8ba9812de3361665e8b79776052517319719727c8f08f13ec5aae608cc85caea0c0aa6ba847aae60a0e0e6aea6ad8b0b711e5a8dd18b16631647982122304b94e535)
(br 146
(k 8 13 0xd32ae32e69485794b09773042cc23c59982060b3a2cd7710a64ad216a2c62ae698658d35bcbd0b1aee64aba0335733bcdb0575992dc166b18c333467aee9b818b5d4cd0cd2ea4e8ba982778574669ded9aa61860a35dc618c10bd2ee17a60b4a17a3357b2dc2442f430ccb3042ae5fcb997b6e4b08284c35dccd3bc29cc599a2e44a84a98218f62cbd55c41d5b05e9cecb85e8c12c2b79a69c8658c599a30c0955f4c10c12f4304cb0608cb2ae4e99209d28c618114a10a72f4c10c332ccd3bc39c1823352304e9822f427ccd36cef65d4b062cd32442142146d8d362c2f6868b32453919d2de11a479632de10a59a7a27adeb022742f42f4d319e17a65aea608434cf2f22cc698c10b32f2304cb2d416658d3d21a17a9c886aea3162cd5d2e42f2392196ccb3aae8112ce93a2ccc132535)
(k 9 15 0x9097527255c9111a1de50961334284f11113945d4584e52e4192b286791a139234b70cf1235c4ad93e0a155c9b986236a9855ccb39cb50a13740b743433ca126e5243bd533343349d09c9de7884685099a5a86789109139ca99ca0e52dc678c32e4a71751e22fa2b6ba96a33433c2f4e519a07395f32d7b2d43bcc152c2f43c49d19a1820bb9de60aae0e53bd1152c2bea5aea6182dc2dd570ef5d4c316a9b82d4cb20e9aaf20b71755ec46c5b8a32a6c586594b2845997a2e454c2e4674bd57c34c4349b33c634b733441c73850a7214288839481055284b73744e4888e909b1d25b87499206997a9186993511a678509b3093234b296e54c2dc699ce298316bab9a13e7488da7a27a888aba1ab88a9834d39222678498cf2dc738748c096e6492a5a85dca98658d339c4f8b72d41a65a9d215334c738a999e10a659721421ce5b8919390a146c8899e0ef0b765d8b34c1c48888533a1e22d4a132c34c39cdb2a6598a99773a4bd0ce836a725e85b90a16e1d233a889764e9ba1b62ea595831751b3674b98e909f96ec1aee1dea99923783882e54b0bc9969aaea3322bcb18d304eb3a9a81125ea6abaa0e46c15762cb999a2545a811a8d8d362c3bca12f4244b94e424434c62c912f42ea778b7284244b9077aee0bd3bd9752d1130d5d)))
(br 192
(br 174
(k 9 16 0x1ca2a59d0baae683841c41cc961d61173091162ba8baa4a6ecf28c5b82095314314b50b9395611c132557083b0ebc8324931ee4d55332e624cd81dea99eedf9b65dc36d25064aa60c5244db3a45ba6e0db56c26c698a917b175624cf55c1a65d55730c5f45490716e7381f4cf1752ae618b18c32ae674315751756cc625612dc78c67867b6674aee17b312aba461775fc6ecc38659a616e674749caab8cb89f0e56851b17b2e65fd0757d490cb19e34c36c36c26a6db0e1b6b197a2c667854cbd1075dcd303e9b67492226a2dc748d33244942f5110db19232cf712522257858d7715708f65cce9928d823cc934c19e8d83251b55c5dc5b91b58ced1572366e9521962f66c51b24a2f6749e232e1b62dce91531b6bf836ce90e954c5dd9d55c46cabb120cb4d4c4ac272a7a19e0679225784d4915d4bd0599ce30cbb8bb99e6286d99a1752c6718b32f42f4db2446e81f4af3245ecba99a888668b116a1420fa5885e55f1794d4b50cf16a30cc50c9214314cd5d425c4286299ab18bb95e6584d8c303e8b32f25e8af99a2d51139412eaf89f057af61226295f33c2f47295f0c5244db3a41965a9eea5867867aee39c74c7b821474b36678838b739c6ccdb17748cd309196e2ca6d9de34e2c6b283dcb18d319d5cd770d9aeeb296ecb8cb8166648cd16524d972dd830bfa462224791b0e741c172375232dc1522d52319e2467185a9a6dd86da6e1b32dc6d9661ce222bb92358c2a4374b760d890c91231d21725d57355c2ae32e5b8614b16ec5a8b1b4e3758b0b53a42c42f491152cea220a778cb98e33068d86986eae658d0757d3f)
(br 118
(k 9 15 0x3955b4bcb18978b75d44bc2a4ba96eab8c785a92313ebb872b122ee2444a98934c18abbaf630a2e686860a46af9495845d55305a8bd95f69c15757c6294e6085a8d398a73ac2a5832a2eeab95252c2b6bb982bc8beae60bb98955cd3296b78434c117b18269ac2152634c4aa60cd316be853869afa868c52f2af85b89b10d5844355f0933142feaf85b85bb2e57c5dcd319726d5b0c48933143155f1a6a99221221225e972baa722c625eab8c90ab9520cf56c18726cb354c21a4daae6086796a152152ab9cac48152678c94fc14267a3658c2a4e55ec16643436cc1a722d472ab65245256f026ca35dcd9864986ab8b08d3982b196e0ea182ab8a927c5b8a9966428608b3234214950a92f454ce516a32416ead95718954c9134d3d1610428e70b31b6325075d42d468d750c110a2d454af29caa62c2b1834c911724e4324f11521522e4e50b0b1627a5cc244428b558433d7543429c214389365d4214cf6742d467575314c155d35)
(br 146
(k 8 17 0x4e4678b28c7a726d85baee05e92210a5c8489a62d4314c14e4e70b31c633c62a5e1892ca6d97725e19e36cb74dc0a12a4bd16a16e608838e734d3d0cd1363140db19e60a6a3356306199633d6f0434c53041b6608678c5244bd0c52d430c628c11de2ea69d973356508698237a3dc608c52f47888699ab4a9626a5f44d452c9fa1a12a4d53d304166978c509fa5e304adb4a34a8699ab08cd85b99a548c5182b28629ce19e315771971b3315751cd33ab881b677aca3325d4c552c1823150d58412a6286696e19e54a5e0c531e33c18acb8a90cd6ccdb5953705eb1e0db1a6c7b1a0bd6859d08698a335950d9b326345eaca0c1314794a905e9527b8738bd16a69afa9c89786db361d2199254c10a90e92d4bd5f42c6bd86096ebba7a18a1bd3145e96a1ee58ca907388f08f5dd3d17a13e0b936d9b1bf33c5857743419ebb8e7314c14d557)
(br 97
(k 8 15 0x9317734e88888aea0c52ea4786989baea518478a70935e4c14e43bc9b849b662726284a9a657c34c6084e4c55d53541c3145e55f46c27ac495f4bd5306d9824bcb08b282a4cd17a6997917d6653906ed9d58458cc51617945f58b161645350a91e22d43c59d0a916e3e88f1c4675613940b54d42d49523cc1068d1b2a4394b70bd34c23cc162c152609420e20a92842944a91e608910e32d4304f11af093584e561d3d07d33a4dc66aeaab862d5706297a43466aea2ee59465c88aea578cb86598ab189b8e525e1821829aaae34e65cabaea25eb1b4632e19a2bcba8c14e4b08ba96555c65cab97744458caf8c10c55d42bd7b4bd7952c2fa728728cb62439465b3a0bd3c434cb519a83818968cb755c6755f4bc0a95f5572c657d1b1770cd1955f44d4698c566c2f4628cd5dd57066a0e46d535d427a27a3896a1b46e8e505b9ca4881a57d0b7244cd58549)
(k 9 14 0x2c215f30462aae44454cbd84994b31454d610bd1533155f0b29a631454c33565305574e455ca9a6e02f5391caba91120ea9a6a0cd5d5490933061a60cd444594c14fc9e833557525230728dd13d305572be60ce70baaae0d339d071b346c4f51154d8705cd3f58419e7886790d3946e89189194927cc78525232dccd0a90a928c27e549ce62aae19a2ea11e41ccd3143151b54d9504355b4e454d610d34f44bc8890712327a5d4b89652dd3f03157d56ca98ba9613354905b9922342dc5499a1929e8e913d19a69834ccd3141a69c8adac21a69e9754355704d486aea4f5530d32b657d3f0e9066ac248caf96e2c297a922fa38c9e88684aa6a1ce9e89ea926987398a17518aa486292f594cd55d8709196e21a6988698a9f97b26ab08624b2a7e5243129f97b58439c39c499a69c86ccb72fa31486aeaad84bd7b09331432c304c539c9aa9609ca1a62c7490734c648608499a662aa61d22ea3e8c489c96e31e69b9a0b762469a921ee2dc62d7518a2ca524d333462c73463c95594b8b1a31a9a8c79751754d4b8a1a1ee0e932ce50cf30419e5c843aa66984d8b93253d55da31350ba8d30b756d0d1532f424c5b99a9c863539066a6eb2aae2ea584af8668c915f23462aca1969aa9626a335495e4b5)))))
(br 187
(br 160
(k 8 17 0xa98ceabe2be1c6ada5e196b18c297552458c26ccf0618a90c33956332c24ab18a496630ccd05999a32d832dc57c3a5490e958c839a61756bc7498d21ad28830c505e9366758928c71871af667858cb73341665b9a61c634d9b06987484da3628ccf62434cef54d8f023cc3334628d315f32c39457ccd05494a12eaf8c332c2ea6598a9782e4cb0c54942c65e8c31a6839ce1960528cd18ccb58c5d4a4866ab627232d5d2cc3343343355b2ba5998a1ca1fc668bb30c1fcb18cc96356cd32ddb3083ac61890bd10a9c8d99ca0a64e97217a2745a4b195213d4bce5294cb05498a2f42f46ccb92dc4f9a617b38c519631a60bd58c7b0a566ccf0699632dc4f8ae9252ea5e897963284a499a0ceb6258c5297a1723942a4a519a658b19ce19aa4986d081c654c26ca333c5ecc308d99e30d5f16315d2ccb72f433c5d4cd5242dc28ccf31413623cc50c52dc679ce11b1dc478b734ced)
(br 118
(k 8 14 0x6692f179444524b712f0cd2ea928b18baa925b91115430c39cc50c533c0c54e5752e43144d8a496e668ce16e2cc618a499a4e84455d0cd17a30cb095f4e43155315d186aba3617d3c46c462521524b082f5350b752467aea09b444b097114918aba99a15f33cbd19a0a37354b0bd19e31473ab6ba862aae5e439d614e47d0b19e22ae9e866921524b08698c526e57c5853f2a652d756d415725e46c2d48f27ce315726c598598c111e738919462ba39c8896109f11e11eb7aae222a498614608e13e3b9a630ccf66c2e423c8898605ea92889361725b85189b30430c8d8668c3444978c12cce5)
(br 146
(k 8 16 0x366166738cf32e16e3246785c83dccf35258c2e4549965e8ce89d17215e5a8ceb522a4c95753d032e5b911574b499a33c0b73bc6757332eae865d9d5d4675691666489185bae66282bcc916a1925e8cb99a3042cc9198ab280b32dd5d324314574b733d634fc5cc2ec48c9e9631865bb4a1924fcef0cb186bd86286596e366678609869c84f8c317a18a5b8619ce1752f4e30f11821862e55d32438c32daf0e31dccf4d5570574af2ae7887793a1e2618b91ce1925e864877aba5a4ba992192618ba97a3e89c94a1364d4b932c0832f45193617a4d4b916a678618bc9754d4c109b1860cb48cef33420c618679460b930ccb10e0bd5a52f0ae8bd3242f4cb48c23ce73154b0a50c904db66678d99ce62863c718c5624a9066986186649de2ba2ea4e8e31723145e8e717517a314cf0baac25e4c14d553)
(br 174
(k 9 16 0x48c26ccf04e9622f4d30749760a30aa588508e92f4cf05b9ca16e4e8bd34da91071533a44e4b73140aa588a90e50b72c4d30b11423a4cf0b724662b2a04a99e748588b739426c4a8ba9425e8918839ce33c5b98a4883a44dcd998326a366a496e2a9920dd0e92f4648408a9314246789952845532c2a64b8e91a609f274c91571ce6281a69caae1529e94b32c2ae739ca5c846c9c8699d2b28a115b32c2a64790739c2b665a921a639c2a6628e932467864a220b727aad94932d950204cb39c4f8cf2e427c5b8c51072222dce717a33c9112304d27c678c50629365b85b8cb434cd2d419a38d1126a26a13a2cd113742aea98889c62ccc9027cc919a1114d4bb54c6290e19d3340c55e49aaae4e44e53d07f524cb0af0af992658549762e42ec649ba2ea6687797b2f51148c2ae35256c91a921732ecc1a7e123274c5374524b9891aae1752b6a4a2232e524889634fc6ccb0a6e6682ae9186689d58c674a91b32cd4914916a5a4674a94f4ba97f2c2918a4891b3ad18b9b062c2b19971669f9922be5243a414c91a922cd6314956c675350a4a464f4adaae1972e6ada726596e1352225d856d830e51eeb98a59661722f45494958ccb056d3923c838b193f2dca998a738152b1a222fa4dc3264da224184daa638c5ccbe871973445391732c613d444e32fa8d85f58928c2c628d11072a22aba6a0a926a26aa59c65cc5fca30e5152b18bd95f366a4996088a7a35ea4ac62c6c99b32e65b99e3e83887299619d2ae4d4cb5d46751b1371ce46c4d43bd4932d610a985daae9a9370254dd2dc6497d17d5d54941c46c6988397a2bc65823cd355cbaa72077aea2f49d16a2a45d4e51490e31425e92209e93a3e8a49ca2d46eb2a0fa5d4cd0951855d4b9444c3)
(k 9 14 0x1570c6b522e454c6999a30aada720b2b522e466abe3326293552c9f9530bd5249e97d324738e31822c255c5853f27a16e0bd245755242ea739726982dd3f062aeaa499ac38b79532922de18a4345eaa617a54d375d42926d486aea4f5571492c29f8ab8a99495d43053d3c4222b286997b26eba8b08baaca9f99a27a17a698698cb2ea8686655b2ea66869afa9cb460baab65f434d654e4b089ca7e0cb1a64e8adafa2ea66856d755ed490bea924f42b669a722725f49eb4a27ac48434a498b7245f4c398a2724a9714d55765441c3041e283abe5a53d26e1a626a1de888d1aeaa99654e44e4b49535840c56c5750d8aeac8867434d8b5f5390b79ca4e5610629a6bc83747188e0fa83861c7d3bc304648f11ca479951429eaae12f0d88594cd675994456f0be8cd66478aae107674c4a420cb395610b79920b72746598a1955f4e509d3c41963e8a118a5e8cb8ef0cb2dccd5d54906685798a9c862a5e26a8885792f0cd13a6595703e996ba8ab9353045d4324ef445b152cc3)))))
(br 202
(br 169
(k 8 11 0x5e53918757455cb2ade18a08f34d39187524c5069a92aba3619a47aea5a4b2a5e1b634c6486d8c33350715718a2ea5a8628b9b0e55d5d3a5b3066a4a5a461c9baba1b627a928c355c13a628d30ae93a64830d37335070d304096236ccd06992619a6d98a14224cc30931b619a69b1e9c9de1734e45d54916a549da678e504793939cc509caae698f72c6bf89bb4e1ca6358705daba30d5736db339c5a9e2979ce4e8739392a42a46990a18a2a45e53955c3c4908ababa5094971417955d391d25252362439c9c83b4c92c22e65853955c0c93bc932ae39d875741e2768b91920c95cc7399d574166648d32d57518f5e455d6f41d35)
(br 171
(k 9 14 0x4d45ec9f29cb1334868bd9da2c246bc62c24d88364c4d5a336658dbf0d304996e28cb53e429c5a93959426eb28b2a723e4db05baba4f42ea668e5594366bea723169f8769891923147ca6a0f96446956126e36c3342d4e55945f4bc9654e58f69c2d24e5250cd5949aa4a1421f49f32428c9286989f23cb909c834c6923cc513e7683bc284c51a64798608f34c13e69a4a0f66197e2ea5249f84e4c51d2698629370d362db30baba26944445aa7e34a9c9376241d2315733261ca5d4e30c534c3149b986bd99ecd98b34cbd8d198a18b34c62b660c56cd732c60d31ba5883c48131432c32d5d2a45d434d5d2dd490a916e618699731633c53d0729622ea5c8c50e51623143149117318a54aba09534c5c8c317532c584c52d42d45d44e96332cf14d432c3b4d3162091584bf869af21a6b998a1a618a5497218a61a727383b4c50c532638cb50c51ca6181daba8ba848a9230ccd272d1993066ad2395632dc30c9e9792e25a49c8bca9254a5e1650c56ccb70cb1872e26ccb7524584d986695d524e09a60c559427c5ba92cb85e474a922dd7b0b72ba2baa4b1216a334be866aba674574bc9da16e34c5498a9c816aba8b099d574b71614e42e6d985747d18ab890d0e5674cb4d523)
(k 9 17 0x5a8c798a3341726d82cd9739cc1876a5eba860c6596e33d1b059aba5d418a548b5172c78cbb366983c4ed1392d436cb293a889923065b83251130c2a4dd11b2e6678325112ca6984e8cf30665ade39c61c34c6e9ce32e61d8356c2c2b98e91960b939d111111112dd830a9595635753d062872b1ed2890b1231e05996e9798356d75078ab6b889c8a91ca19211a5984f922284548d294e66833c9785bac26696ab281522dd5b02dce756c33565314674c9495691a51652c2668f158c36c60d1b1ce2c6272c18cbae618a584e72dc5cc1bac19ce1923066daca1b61b6b9b36838b985fcb7306d285b8db3bc66c5fce52c660c306589bac485b8126649623746db06cba22aea7e161068d7f315653069f860cb70c536cc7ade0c514a1ee66a5e594274b295d07d34e18362d65334b70ae98a16e32ce5152738db18d21a16e142929613358f58c19e18a61c729b609ca6e61ccd1cac7aca20e65825e4e98a5742ba629e20b9584e539d5b5043a4bd8336ae9715fcb9841d5d18a37446c5ed1120e4bccd03e9921526e8444a93342425b98abfaca9f8664e51e20d998a738ed0244c52d52f5d432c3a4739070b532c67b36aeab61752c216eaea463b432c32cc51892a4e758d49)))
(br 177
(k 9 18 0x1221426d8e70912dc598a99a65e8c91531ce62a0e2c25c8b294946c19e728bd1921533165e9228882dd230a92e42c45cabe65819a8389e96e0bd41d895946a4489d22be39ccb1231ce27eafae62be62491a9209113536cbd16617a5b8cf1623242441b648b125c86655f2f66684f5993122bea497d2a5111f42221722442f4a9362ae862d5f304574b7ac29e8a9a6e2c2152b29691355d4284c113d3c4584cd55c2ae4d5531535d423c5bcc3aa6c48c4833454a22c395748c6246246ea3641d5f52465c738bca5e58488a9661819a575611112c2c28aeae22c2baa7e0c55854b025c54a2239c44507574608608f15f4b0a7a2ea182b0a6a30a222ae883aea20e48ca31890e763cb7524ed0f11532f2608a99610db2a6b2854aba9b8648f11a92f43c4a916130460d694f46b45a4584cd1a519ab8a5e2c2c498308896eae8314a90d31522fe62891af666aca9f8cb98f19759427478b12a5a4a2ca5a4ae8bfaea09731e678c30c539c394b71521862ca2dd2f0315a74bccb33460d5d5ec69c5d58f34c1e21ce4d8d31225e8698cb2741b64e8e52e4528978c31a66686592f2a432c3352f31e594c502e56927410a5c8a518f5841f42e4613a4584ae965244e507d24a062b1ed1aea584cd0b919a494a92dda51611e231a24a5ead21910b796ec59ca17a78aea292aeb1236231a978aea0e2bac4819a595a75e4c8aea1a725cc38529e2574e957d41)
(br 174
(k 9 17 0x2ae051a6a5e91116e67822461a222dce50f11526d8518ab9b62dc7398a2a62dc8d9110bd4e4dd13f11118768c33cc3a6a5e84445b99e5a85a8b78b32f4d30aba221a6518b72c42962bea4a2227e55cce8ed624624675355d4444c4983584e51570cf49430ca9a0e39c0c66796e2bea498a26e5b96eaf8e734e1b6cbad26c4cd98919b695572a66982f4d31253147493a22252416e2fd8955c33ce939433c38cc492312366d690b760d3f17f2465bcd68bf96f66c32eceaca2aed99831833b5997949104f8db0dd34c618e9274314789422a61b639d0713f46c5a4a595349413a34c42b36ab86d9d25e82c8679420cf34634d9b3b49a89a87391e628839ba548678c323613a888e92c455c5f8cf17a09d444ab9861b6749ca17a55c152889ca2dc4d426a4d97a2d44d4889525ec5b99e1e21351de5e95217a749b61b660c918c4aa630cdd0bd0cf66c4fce72461ce33c28cbd54cc51f414e698749072221a6ab9b62ae5b8cd8cdaae61830d571754d4a0892a96738a596f48c3bc3b4888e56246993554c20e6d8e716ec1922de8af95313d2dc36634ea596f36c2e25ea4617a2dc34d0757c5fcaf9ce1895fcc395f1071d250aa6ce852cc512518a488dd0b53a42d457ca997a2be628a99ba9c8749cab287284d5071d2a993915352d73061d9b46d496a414b27e73a4a46c2be5cc699ce838e90c1ae62e6af96e31266c312395a709f14630d9b36c1b6698e31864355f15f2f21d2d99691b15d43926d8ed6255355c1224d8b71521ce1dacd85b8fa6d8549c61de2dc274a930c14e30d9b34d112e446c52d2520e27e4e41862f4ef0bd57c21cc50bd2a4db1073b59d0a5a4a4e48d8a58afaa642ae633624a595b30db57cd08cd9da26e2be9cafaab860cbd15f55c57cb2a825b8d8857cdb2fa2dd1b2c2a485c53f14910e2921eca757c162a4857d4966d5715f0bf55d3929630e34d53444cd)
(k 9 15 0x1ce5c41a63145baeac785cce56253f2de066aea9f97312f05a888986978619b6b286d96525ec7adea48c79415a466c19ab485398a18a5a4cf48c624b094136c65c889862223152f13734e0db69d8f09f186cb86ccc518697aca1863049a82cc53982629cea5839d4b2d29794b0e7584c32f2296768a5a6a8d9111a62bcb09692ca5e539044441d73584c29da5a53f1691112d29e8e726a595870f116f61c61c3b434cb5444978e939446d215244bc788738b0b0eb48b4a3616e748b4a0e0d32dd390749072725e88385a4b7335651cec6a82af817ac7a0e26e39cde8594c1125335990ef0a757ce50e725eb48f752c25eb2a4218d0c557d792c214e20e69ad206da6e29cc115f34d650cd3dd3916961c33c5245e8d99ce1b326ccf31431e5388385ea4a6d8c33bc2f41b67899361c24a67b1e9a853829d3531e429391b3334d35d5530d31871a6af8e71110c519a1356c4c121c4d4bc93e33d531652c25d4c38c513d2fa2e4d317514961c61c9c8b7594cd17505baea668afb1a19abe89c972bc96a0a9a6aba8c69755842be9ead210e4dc21d112ea61d650b4b7abe8b09692ea36636d7d17d2ea9a8b49752dc19aba969445b10ef2be312ba8304db222b28979490c14e57d5e4c30b49ce19736c34ccf66c6192f05d9b613e668bab662c25a4d31b1182584cc860b1a9aaa61861722d26289a9a6738618de9a6cdafa0d34e4314b50911a6608a98a993e18a6789b98626e5b92f3356549439419a9c94937abe98d17b19b1bd3045ca6a26a434d1b12ba8c6834d395f46f5755e46345c8c109a98234d390488b94d575149335613b557)))))))
(br 172
(br 102
(br 164
(k 8 12 0x69456911163077ad6655072361c688b3218b695611772de0d35bcd2ad65e59d1990a5604604655a558466433ac09990e4ad1951da69469a22be8bb8594e55ac768918ed30c30cca8cf196b59ca38c2dd3306bd6b6d4ed5ec2b41569983459d5ace30cf26629c245950c3344e50b5912769a62a616e768ca8cb30c998619531535dc59461996b59de0ad26cad8ef0cf2dc19e699660db5945ecc30db0ef26d9b1a654d075e5750e51da091996b58918c341cef1a623632cbb90757c20e679771232ee7783bd07196698316ceaca24661872aee3667696eba816eba9ca1cace862d6536c7185dd9d57c66c19641d9b674d32141e41f49117738c34caf8e3674674509da88834d070468b5aee5fcc5b3a5b830c8d0792dd113755d)
(br 155
(k 8 12 0x999b609b5ac538d1594bb8c30bb0cf2cc468db083b065cc345772ae619da3740a360c28d772dc2bc509652ae0af3042bca3175285770b70b091e6094ad386917a28c5b8604a15dc146bb95e8398626c8f30d0713f3541368395a28c30cb708f2f2186b28439426085189b56cdb15b1b35ac5d553186499de18613f29c5c9aa2b424aae8916746a9795d428cbf96b17f5753905699e30d5738c6086755d15d4e45745ccd55d4609573c45ac60d3f1462dcad8578b98c32dc2ec51942bb9de1862665b8c13750b)
(br 156
(k 9 15 0x618b70be8fa67af613a33c6384f8c336d5f1ee42c599da2cced1cc31a7690e2bc608a716676827c599dac6b1658455c9b0c130c30263c26d57494224ed36c1667690d04d9dae696b19d5745a8c35dcd30cf11a31a1da6d8ce986266be829c4db3aae8cb57c2cc508caaae6742eeb9aba35e674cb42cf10539332dcdd17515e10e4f86789f5dc21cc30d9ad662c62d7b15d16b5ed670a72d6cb86a85390eaf8ae96b05e91276aee6986396b19d316538bb986102928bb99d19d62d5d42ce315d15317727d2526613e7690b0ed2dc2dc1f42e65bafeae9330b72ba768ae986186574304ed4841f4928b495b4cc7455d2f59d07d0aeae65086555d17ace83eab6e9831eb58284c149461aca1b35942ee50ae6ae831e508c149422450826d9b366bfabaceb8217a0e6b52b28e6b2a39a30c56b1a5f4690d317626c6d82249f0bd29c6a4ba94217730c6d95e4784f865ca130c65cbd28c5684ccbd2dd9d061b1a17a0bd2859d4941425ea6660823c4887d2f4ed62cef)
(k 9 15 0x62d5d0ef63431e41cef5d43bc9b2160d522255c584bb9962fe7b91a2fe4443b4bcaae6785e4cb0cb136728ed15b1255dc48cd50a733c32c5391b27ce30999ca3b4c709b2ae6d81da92b1632c8f857492b16ce9970c12eebc986af86089186a9b6bf8bf9960db3549189f19730c4ccad061b2e609775d42f26d85e5532be2f2bb986ab8438a993e06918213eceb165fd6909f0cb2f261aee13e2bc5dcc0afe18628ca119691a4a77a960d335455c41cf71de246234e534c8586a9c62162c61a6bb96e2ee559a2b58569111a23166a868ac2ca85ac859c65a8678af93e2ce0bf34d8b166cd8c589f2dc2dcab8cead61a688aee768b39071aa302644b398f5ac62c62ce5445336343542f6678b729c394674d50ef2dd0b0d318b2dced0d30ad654d102eed29a6c5834c77b166a85dc2d55762d0b5ac0889a6bb90b62c62d8118b0b5b16698ef2be42d9d4cd7517f3361b32dd0b1b363c1de5bb062f629c21658c7d39442c539c60fa77ad619d2ea2eeb096e1b6839110b31a636cc10e52acd10e321634c5b8b58d12b4b559434c8386056744446d9d1c117f1662859d19d57c6986d9de6a87796e1b642c5bb2e10b1de6a9810ef11b34c57d070a142c1663c883b2e5bb3a1b633c274b7216ab85b8634bb9a6728dd4458b5753f))))
(br 97
(br 120
(k 8 13 0x304ef52c12611a578999812f4c1076982b99495ac2be25d751792d65396717b2965ac6a8ad182bb9960b52844689d06bcef52c5ccb58ceb9a9a8dfa7a608bc98b2ee518508bd97b5d54948cb48779824dc9e95a17742ca597b13d2f6468ef3555706aa7a30a33cb497757d1b13d05dd7552431a60a664f4ef0cf1ce4d82753d2ea2b460abe065ad64ccc109d15d2f454c2f4cf5accaaea9aa0e27a3225ecb306aca15dd850a51350ed2baaf97ace83486cd5d284ce8c15cc634c296b0bd97aae8d586591acb82bcbd1829aace0ab9aa1826d9422ba5784e871b3a1755dcaf9572f6678679336acbd62d39)
(br 114
(k 8 14 0x5dc65ac23548d89ba2227a2c66591b524888c113517228c48876982ab8ab91b4f58113c48c4dc196a493733c4f4c11752ae91b0227a2ea2eab591116b3046757960499aee3088891b1795845ec5e45e4c13b5571572ea4dc32d356549704f4d50d346cbd05956b2b49e86e93d5845dd751826585d5490ed4f431a48c5e9992b460a6a0fe3049e996ab85dcef2f6199375494456f17517532c15e9b95727a6a834d3d46c34e31c55c9b1c12eabb8bb9a2375494455d0d50972f219e4da222ea584ab99619617955cad1aa11e60865aea306b0abe17a5dc1bf28d8b0c5b3a478bbaba246bca2217539ccb15d2f2ab8c2ac2778ba8ba95a179674c14d54b)
(br 119
(k 8 14 0x5e85ea9635431c52cd516e0bb97a699122ea34c57a7a4dcd513762c50a0e3b43541c42bd3741c3169299d5a45ad233444446a97220e11244422507192698cb05ea0e768ab99d26e52cd51112e49d57432c1a267456a928381a283a92ab8d52969088381a61f431d231572de5dd072459d2f4224d5032e20eab977244bd177354d317720e354af62c04e97ac59a65c80fa63a462f42ed07285391370d326ecd8cb2a626a34c2f55360463455c23d6f6053d05e96b5d42eec59371375cd572a62ae9e9762a65bd330db853b2e2a69b97728c3445d4d50870875dc9ba2239c48d6123c274bb9963661af6cd7917719d5e55355d4b03885e9335f4274ab8af17ac68478bb9a676b16046b0ac68cb8c6b165e94231654c36d6f0d35dc2344e8951ac6582b5332859d4e4c1)
(k 9 16 0xf21ba2542f425c679aa4895e2726384e50b48446c2bcd51961aa5d4ab862d754e459c46a365e96a11a2dc34d5d15d0a9a0eba8af95317732e59d5d4944844eaae15e20e4884483895a698479071962eeab93a9c97a22255cb092105b95e2b45ecc296733a4ea726e816648a4a1855d4cb2d424aa58a5aae2f2ba93313d34c08f31cd315f2f5391812725b861455cdeb022e6a58c599d19d275754941676f58118141c675990b3a72c685eaea9985aaf29a9827385749106ea6a2dc9d0838cf24410e27456a6a1ce5b8bbaf63ca7227213915abaa6a0f20bd4e49126c4e411eaf97b26c3893a2920e727539139244b7139484c706da6e29618511f5854b2ead38a593e4cd5f15f18d59c18eaf9ce2cc122b397a65d391572de5ac18b494c292eba8aba9633a1cea58c0aa6c2aea5bcab8c2ad62d6605676f45d46042ed7555cb78baa964f86d8b388f24c59c479ce31ac58739732cc634478b32f5394d4c10cf0cf2729a833cad1612728d88f982af8b706088f4e4888b70cf55ce72d41e462cb3a7205aa22ae88884aaee2d459c6e84891e5ea724485bc5d55709f605350c591e31a332bbace9c8ab9392c65bc604bd4f4c109109ca425684f8388892f4c10952d4cf34ced))))
(br 92
(br 118
(k 7 10 0x4885ccc092263863b0a4889fb021e5110c293aba8b99110b339c7783bc9a9b61de39c9d2ec1e49a8c733d3909a99e1c6af84d9ce5a857ccf09b13331a10e5287527d815c4db0e7296ba933146778c68bb57c5d5a534447c7386389f33c5696127c27d8d18b2f2ba8890b33169c9b69a9820931ce60855ce72dce5)
(k 9 17 0x157394678e7034d0d484434e53543544d86a93d13f2ae739530cf1ce9c9a61aa1a6748e52ea859352d42d42dce526a0b54dcc10779aa2be1ce4d9352d42d4c152d7918d1a5166b08738349664296f3162b43bc7391a11a4d579634c11572441f48689aaf2ba846846a9611a569371574344fd7514b5f52118d2ea52c2341a6729a555c8da7ab49a217f30a6a8274e71de838ba8d555c6045fcc29221ce5a9d2069b025a877995074b0ad29228887286585a9d2738658cf1b62f2718fe30a55c5186aaea13a13e489d2444ef11107b96a6a86a9de16a7491aa583a46aae61aa1aad09a518d3a55707944435455ce90e4b0a889221a63bc3a46f4e72d472b029e8bb85cce93bc3bd57157355371d906cd7932d7509d41d350d99730d315e25cef35430ae090d16615f2346ccd326ab39ce1962ce57d112ae718d99670d99a6ab8598599a618e67ae613f39cb53a5395741b65b836c5e9aa698c18d288f15b2cc255573045a869a6a182a584d85aa6aba85a8d30c71a64eaba065cab91e10a2756734cc18c2aa65e82a84297a15e468b513a5982dc9d11a4d4c14e4e70910b334c5d433c599a60b734c9d0b728c5cc598d32bc10a2e64e93634cc74e42cc7398118e21a5742ce59a7a6996a27a5c44a88d304e913d058c8d57c699355743a43e8ababa2f459a7271a4a2fa1795d4be9ca08d8c20c2569ca326c08baad2c686a9731d20f288869b021070d3495810e71b6b9839d85444910e93955d0bd15f2161ee5b8579de6a85e98e2b61665e96736c20e2cd5d0579ce09123c890db1ce5997a1b639c31a4488a42cad34d3906990b1de1de22229668877a72738659d2468429ca0e74e459c8395a9ab1a1de7057d30533))
(br 153
(k 8 11 0xb99de6a84fcd539c354e30d536c28cd10d11aa1d2698f70bd1115f4444bab1a738698494d11aa738658c709534ce9574b51071c639c354d15a43a42ceaf9ce12e2ecef1ba13719363cdb2ee1ceafa966083a58d15f1963540616758d3a4730c68dd694850ef0ad2dc16a608cb42c9a87497d0bd675a55d467439c5ea222dc658688913555d074aee57c73a9672859823ce734c2cce30b998257c39d6736c2443bd8b1421de60846ace216599aa1910e76158d0fa31a1666991a18b5d46458d0e7614bd0af96736cad304528af97ace86a8bd574e90db09f57c65c429372dc17a5d85b9b62cce70db0b339cc137539)
(br 174
(k 9 16 0x1075dc5dd111993a4444e717542c67c41d970e942c10a65867aea19e8885cccf3a5775ac5ec5a8638b75ac48c614dd185332bb869b3a88871a36af8918678c186a9c6dbabe15f5fce712509f32c4f9c61c67387199eaf8678cb26d770ab0718935fd5f196cb8688c90d1192928638a70469964b9aa19225ce93bd4b04897a2d46485d455aee65a6a59c444928bbb262e6366d7afe2ee16ac28354e18e1996ce8c28e33a57f0ef1c6122748c296a92abe1aa1ce92871a221aa57c5587499e1aa494e75ec57d970cd9d220e739a624a9aace9e8126bf96b20e23e142b58ce8bbb36bf88f8e762d0b10b65c5ad5f16b20e2d4d335415620e778dd35441ce72dc3c51b0ef1a639c3941f4ef354394dd1a219e5aa221832c6cc8b321634c2ac5b90b10b38cb50c299d05596a698c2728698e51423258118317742c4f9972be2d4f1011a559a65a89f1b616a5b8cf0b59a642cc18bb2c638cd5244e94fc24a41c6a9560a33bd6b19e1aa0e53a4cf16536cb70b29933543557317717764cb98b53a4394718b70b299e74ad685a6e19e32c718448b334c33c698b339c26a39ccf0d999e748738cf38c166739b61ce1c6b39a65e833c658bb5cc285831a61cebd873857d9933a508ce8c72dc7d0698cf1bc9507d1d25e85e94e6e84a8ef216234558254368e0b0a748c21733a42cc28ccf18e374a109534c690a10a132a3e8dd12a12a468b51e439c39cb99d238c15638d773bc31c33d7734c9135539)
(k 9 15 0x10b0d529c718cf10b39c778d33546e8c90bf9aa5d45b8d317f39cd527246ccb87396ebd96a9f96305a93d3541ca39d3f34c9aace2be4dc1aa9187899e1ce3a457cd52d43a4409ca1ce19e39cb51de60a96bc84fcd50e53a4484b499d3a432cf11aaba8748d54e49a95a09a9e25a59d3241cab286d8e55243bd370cf2ea9c89ca6a5e832ce50728ef0ef3c53f0a14e4d50e53043bcc90bdb36394778469c6354bd29c3a47286a9e219e2be4d4e30e32726997a18b0d33a53f0c0a7e718f126a1a638d39634b513726a0d62845947d4e4dd5ac52439434c85b265241aa9e9e24d5631611de64c0ceaeed2ac222234d8d3945d8f14fc22257c9b18d2fe7793552c0fa7389f8d2ac226e21a9faea7286e90d0b74dd211755a42f656885a7e04fd0b5fcd54f4f16545d458d371210f70ef35473877aeec688d9e218257d7552d79072a921075246757731a0f1524bd5d43942eeceaea1de5e8354e3060b2672b1a2ca6ea7e2ee9aad668836c608274e759d690c158c5a9370ef0c142d750d119e6043445e8d538c26a7387389f3bcc104e88d2be6a8e30c718273ad2a582be7197a0bd36c699de17a182598698cf57c2f44d4b31a6b39ce1671827396a13a114de89515f1a6868bd35431eb98608d5196bb9672d618e30467abe34ce94e525))))))
(br 177
(br 102
(k 9 16 0x839a62d2af97a63c2beaea22076b4a3c4cf16536c19e32d7717f31cc5abe1f231444457d255a4aeb2ea58b29534dc2d6bd8584db3142d66d96eab8f731638cafb326a55d346ba9712c22d6444574d559433c6d961047da55855d654654b589790718236c88aca17b0b742d8d5842dc698ab12f38c5acdb5d42e65b911574d106aaba44533054849abe718b29b62d62ae7187baca698629e292816669cb70b334c1c634d8d5ed613b53f0568cb3946c4dd34a1a72dc698e31b10b7664d2ad6332839a22361a53525ece5444839862d63165e462d6b36c394c30c31b6768918b28f91dab586785b9ca19e768e35dd7b0db05b95a6185b8db1f2688e31da698678b702dcf9344619b632c7898aba8d8848d7718aba834c850cb5d43946e8ed2dd6b1b12ea2ea76a0e2ee19eaf857c919ca33c619a62ca6d8f29da2f66ea2234230ed2ac2aea9206da4abc9611771a61f285aea0bfaf23e5750e52ccb718a24a31a6a86d92f09297734ed2892b1abc8bcafe0db6544bd8d584cb09b1b342c6982f2659ca5b865b422d232cdb0bba4a768c55d5ab07198b5a4494136c584fd8b0cf6bd911f416ec585b9ee57967142315750f125e46c6a87b96e21ab0b2a10d5858d63c31e3145b9975d46942ee5baeab085d45baee65a920b746c2a45682dccf4bc2fe9782ccbc95aba87cad6659ca16b2ea3e90d19736cf712534c32c284f70e534c5a4ad9b61962cc569f26a831d0b0ad46c2eabb99618b2a418e67a162d2af8678b134d250d3354e359541)
(br 92
(k 9 17 0x1eea08698c518632ce712f13d4942f55715a20e55cdb092a827b8a08a08afa5e9e80ba689b14f55739ca95a419644450430cbd41ce705b8db31c1f4e71a67484449b3b427ad88be8db6248d8e30e349454c362316d09674f4ad95339d1118eb39b65dc618e34f4614af99e54c33d1b06d93f2a688a0e09f96744585624ed2a40a9444748af33c688d50b98af3a409f952c48b72be76a226d836ca9a666984685dca9a22548af9a671852ce90d31743a48506d9d234d751075841a62cd3f13f584b702dd3f31c699534442bc6d9aa73922ae8928b096916943458455d690cb30d3d10d27ac09b606aa7a5b8689a64ccf701669fb1a6885e58d4d4142549a529611a23c56c2a4b35a4d1046996c0a7a2d2999ce2ae0cf4d44d4b89b6c09613b4296688c326611248ced1571ce15336c739da9aaea6086353f2ba2bea5a4210d31a4cc695575a4a9834461936a58624be95a30c0b31b69f96e768769812a69aac236246c5a4beaae177694be9da0cb55c2b4305570b726ab09da3a5811612d2186c0b0e0b095768455ca92beb4839cc10e70af5dd616942a6b0957634585910c12c2be9a29e88f85b91b5ccc086049f96eb086254b16e2a4312a5b024d4cb06596e74aba34a5a45e80c25a561694979ce16163c08f166b096e354e763413a73864cb72d263ca5873874b1ed297a18f0b739d932de568739daba81e58d0cab26b484f5692c2d2821630b265a4a585e9696957532cae8a9504e5)
(k 9 15 0x121026d4b196284a98c0aae608aba420c555ca936c34c24412257a0e32c88aba41cbd1962dc888ad1413141ba88a964e82dd070a4a0ec489e98955c0fa9e88d18a5251115a54854d351811423029e88f55c47c196baa6a5854b304e716115216659d3d2a4a594913a122b0867a361812a650457d49149624a941d5d16b17555c605610c0a6a57d4b1610a934eaba7a609da2160af5748592225e0c72f4ae8cb494ab8a093d3128d859d5d1775251105e93d5a4a495a549c631a57454c302bb953584aea6a2c2302a98bd8b7594aea6e18557c5b8548dd32cb75ac2a42b58155c694569521bad2b0a1526959516f0b137565444654d2ac20c08736f4ad1a52de6048d8449965eaea312312af8918712ee88848c6ea225b8bd8c0b12b088896b2c2658275850fabaabaa4860cb70d8abe978cb1aa15a30458460b4a34216e305af604196c0aceab82ee54af61965ba369e85951b0ad4bc2ee8d8658e72ca978c6ac23549704b8b70cb234d113a0b3244bd0cb294624a969432c2b57517517532d4916b5956f0a4a362dc2ee3e96732d5d504304568d504baea658c5a5e0d3b2e32c5dca31653058918946cb09362a660cbb85dd7518959ccb4d54b39439c57c33c6598aa58146a58a9982baa6a057a9641c659256044957357436c3e841cde97b5d46595d2f407698abaa0e4bce750417719e928c14d55717b2be18b57d2f17b2be6a89798246c59c598afae618219eaeb02928be8494cf17d304bbb0219ecaaae9e833d1b1770d118933ca90cf07699ec48ad26c5e55f41c4f41565dd5d1f40fa5087118520e28d892f41c49d0ab2b4cb524f1)))
(br 160
(k 8 13 0x38d2f13e2b62c27b96e33c294719861ee6985b8928cb57d9d5a4655611910e358468abe1deb08f96757502dd9d57d8d1752c2ae9496841967284957b08757ce313332cba9ca2ccb70b73bc21c2ccb734c3bcc316919d1de928728e30cb3bd75295b30cf11b1c6698f11ee2c233c584f72dc24aa99dec7826c6986995a31a5d4cb39423630cbd95210e146679a6718bd9e211e35443843861aea518cb16e77ad60a9236ae8d32f48f949674bc8a4ac22c2d2867434d1b25e49457cb72f416e69a3e33aa4aea04795211e448a1674c791f634ed)
(br 164
(k 8 14 0x618e50ed0c730c6787b8b32dc394cb1c6bd82cd1116e38c136888a33b4659a60d31462dced3141576ccc30c312316e838618b732d6b0b710730ced3bc38c34c2d677a4283874cd9b3238d57061ad65e4cb1330dd30c76b0219734c2dcabaf61867787798a33d070ef2dc718d314608a274cb5ad7516b18634d6f3bcc36ccbdaaecc83bd072ae9085ac529864cd8117b1ca34c7182dc62ad677aea20e332ab98130eaf95a1862ea678ba9a618634cba9ca1626e8ab97538d111211211cabd8ca97b5d5615f434c90872872ad618688b320d32dd750b7a0e1865bc28c61ad65b9de175444659c6b28344d31de1563425ac850c3246ce9961a62dc48c5b8c33bc1de6598a19651aea1ca32c768e312319630cef5840c357ced0745753b57b1ee1962bc5d4c312328c2dc61ae6778649a61235ec699ba8384d8918cf56c2a42ccd319d57ce31ba19616e32d5b19e1a6619ca2f618633cd31c63b5754455d)
(k 9 17 0x21641cbaa6e1de928afa22191444838c5911322b5ad258553195033ced0b334cbd0769a633a859c609f19e2dcd31c6888928b52663e4cb5d43c471af22e619934c629da32c6e819e889a642ce357417542c42cc3a46444b595f0ad34ce35941daba85e8ed13e2e65946596eae9de2ca5e45ed7d17d0a30962dcef1ba1de718a530c859c62ec5b8cf1863dc56cef1a6ae8664c397b38c332719863dc30c3056b31e77a4a0479a65e4859c617d14a71b0e3e4b50628ef30c11eaf84f9de718a308f09b31ece9790a3182629a676aae1da0fa778d30d498f5d4635792ba0a538c38d5f071a462466198f3bc2cc778e334d9d2f42467183bd753b5810bb0478a316ac69c618a3bcc31991da3bd5d10b1c6ca8ca85aaba3b4d355c57c858e31251861865d56b31e7794213e34c1a64f9da31c61a22a9a721c61c60e30c134c2dd7555c889a24cc55c7b834ac5abe71a4ab4816e699ca3dc7783459116a30eaf8b598f494e359416e7b8e50b298115e469c61a2858918c5a4a778595a30d165411e688b761c5956b34c2cc2acd31c676ac2152166858719763dc26c859de17667826c5999e8d832e558cf46c2d4d534c1da69a220bb5ccc185da162cc4cce519e1da698699ba2e62c2698b31567b96eaea7e19610e2bc6789793e32c32cc338c674b883169297938c5a461996af87b89197b38d650b38e31255ed231da0af13e7195b4455d234186788e51da19655d7b0ad3dc9b0599da374c50674bfa4a2fe6a876aae718bb14617f48ccb0608ad55c55cb29462466a848ca34e455c51aea32cc33bd4b))))))))))))))
(vacT 135)))))
(vacT 3))),
(pb 1
(up (k 0 0 0x0))
(brp 4
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 2
(vacF 2)
(brp 3
(vacF 3)
(brp 120
(up (br 182
(br 146
(br 171
(br 204
(k 8 18 0xc90a918216a6496354c32462887ac69a873a860cb28c9f833d7750c36c2d4cb1862c89f8c531ccd06da7e1b618e838449de6186193e19a2846299e1b6578e726c2ee7187793631c31c6498613630cdb29408f19646846a8614a508ed0a114304793e6794a3698214a648ee24c2a4cb14e2bc608bf0cb39c2947398e1424f8c3089324b508f08d17726ca10659dea199a24613619e29c3790f24c5faa60b5196679532463b41e4c95dc29c204b50c7284e707799e468c3314eb0c50c115a2d4e706284f996758e741c1a62fc334e327c27c6a9b6294f70cb17e31466ccd1861d669834c9b0e72bc36ca50a530cc13bd3b0d31d632c1825285796a3bc2d4cb33c2b4678cb36c28e4f8609b615e6782a4db294f70b50452f25685a891354e74740b5a7e6395a1126184ec9f04d95a6d8cf18631ccd07795a6486394a19232c6195208f146678f715e11a718cb19230c33ce70cf1924f8c72d4f5)
(k 9 20 0x69469466cb5186dc88e8b55e45e5750a52d27458d03285d63434c608cb19e468294758ba19630c8d2d463c335b913b2d6528f51d6a38cd7d419a5687196a2c5c52fa24636cf718e1622a4d3236d98af9a13041d648e053fac3b1a1363ac2d44db0231a528c378409f98e7a81c4c71865a8a119a14258b0214ad0bda0d3afa30e7a98f605c9179030c9357c4eca50c154dc50c6b36dc864491beabb81c47a95a315a10f6b720c52a438cb5162335c563c2945aafab48da16a31423419e5498a0a397d1c49f1525a839cc519a508dad28678468a9694694694eb2d448c679a53344ec8e8648e7196234529d614a6282fc638b14fccd0c915a162668c52bd69205c10890f529428c3d58d18a2b450ca50a1b1a66b4228e1ce1866797750d75066bca34af88578a999a0e31ee36c2fca5334c6a762a66543257730db91c56442d454ca519a2b45f4ca9a131e48b9231e2949d863ca513e6685a88d14a7a86947a91a61b82b49a23265dcd08e709195e30c3ac609ce23628c7b8c115e34ccf50c0eb4fc1ce75a8ee98608a908f0f5204b50b50da304a17042359d0e729e2ee668c33143bc6d86694e3ac6185a8cd3dc2d4e70cd11a57826ccf1771de36ceb0eb39c234af63d4369423427c7699e1d61d6a38d399f30e6953f7046959d18759d815c41a21a633cc118d2c48d0688c099e4694a3146040db1d652b1a0a5604c3304628da19e60433ceb16330cb50ed5d5350cd8eeb1ae08668e085a8cd51da5147714284c3ba2bc8469c51c11f17153b2f20c54ede113b7459d1c108d14226651dc169419ae88c967451d795c42d430462c5096add8cd0678e2234234b10afa7651ccd74451d7960415e62839cc5244234a109b1d6284578c53046485dd4708128e28ebc93e24c27cdb057a7661867489324cd6855d))
(br 153
(k 8 15 0x2ba57ca194709f9a619a6db021734fca39d630c1de15329c305473ac798f718e6681663f89b3340f70ee3694a2ba5c4cd30426cd51860da102568b999a639b6508638b39ee21e3bc7b9072ee668a797720e618a796f2ee759430ef17733427c5f9d62cc83a8e6586184f96630c5091a354c116214f22c59827e45942204234a73acc515a13f24c4f86591a2866196a1820d118e408c30e2284b50c52c42cc2ccc10b530c8d13f29e50cad3fc2d426aa78509da50cc3056aa6599222862341862ac8d112244609a212230cad0913551d39c54c31e5fc30d6f54d071fe0699dea99ce0c7aa673ace2a6b185387f98e12231cc38d339d5f07398d57c7fa862de156c09a518561ce4a8e0db069b7a73ace0ff1ce478c39d618e50b821ce28c39cbb9862ad4353cf5)
(br 141
(k 8 14 0xb533cb305399e6286297e1826d859c57ca74fca399a2a641ca39d630c36c334eb18a30c8786a97e1aa28e669ee1d65d4bb93f29e27e5dd731ee1c351caf94f10f4fd8133ca10db1e6b98e35dcff2cd771a636d5f20e2beb38af9771eea085aa7a0db0b533d5f1eea18c08679fe33475a8e167604508c553caf1770bbb4aaf8468b518ab48c7ac62be5dcb48f750cae8628679690cf3dd4353c2d467aa617756c3fd672a62ee59d5d4f4604669750ff20e1fe59af623a2de5ecff2d41fe4685f99e75a8e6583027b8d351ca185dd4314336c345473fc1b67fa9e4fcf5)
(br 135
(k 7 10 0x1752c619639d4f14f5743346a8b4b3a1753146a8ba89115e569ce31e1ee2bd690dcaf220e6296758c314344cd5d4cb50423458cad15d0cb58cb50b31ab59cb99811ce6186186aaba508c585a8cb11a598a13ad3d0758758db28427cb30b226c6394266b021b62cc24cff1d6b986042359d574574ff0bbabab38478cd2d6af866a9e57831d9303d966af8eb2ba15e38d4f39d3f)
(k 9 17 0x39c578468d598147424c32c8d3fc2f2c099aa38678659733453d0b518d15e6a89196231a31a6a9822f26857b0bd95e2ac588b52f26685a8c10c1234548b15a53b050ce72ac41c39cb19fe0cf58c739ee598c08af1ce71859848c7195ece8919a32c65086d87b16227c2c4931cec0839cb1abe18723ce31a67a8668c55ccc707a8ff0a119339cc71c641c142668639fe79ab60d33dc7998119139d6713b1a632634c2bc69a86738e318f1ce798d2b02a7af62ce2d429ca39070f359caf0db05696a598469a67a87b8ef1b633ca10b50ad28e1e6d2a9ebd95e1627a8608b53fc34c5a93673838c698b397e9d83dca15cc3fc34c9b39c354698cf3d46d0a119d2ce9d85a9ce3f83343dccf1de5589d8e71ea6982c54338c0f62c4e720e598b38e713b1ceae8b395e799221fe3cc14ace87f99d314b395e15a29e5789b0b30b526c509fe738b3856c9b2be59820cdb284f531dc3047b0218a31cff0c71aa09b3fc5299e1b618e7987988a58ccd28438c698b38c0a9e7990704d9b67f95e0f3284b383cca118a5789b1fe738638499de1a6678e70698af936638a936c33450cb516233a639c67ab3e0ff504c49810f763c58c778539b634c3fcc714338c2eeae8aeace799072bc11a6085a9a21fe588d50599fe53c53d432b453cc539c1367787997e2cc1665f9c617e15a7b9b618a2fc5a8b31aa3046d9ce2ce18b23cf71ce69a762be0a934d6715f15256cb30d16745dd430c7ab6cc82bd5f0d12a469857ca531dc13d5690bb82fccd0a532431cb50a1305c10f550c19234d3b3142e2629cea783cc62a8e41c13e508a0926638598a10c72d4e756c31c6d8cf17eb182bc4698a2a46685dc244e73149d96a1b634a739420c123458ccd6055d3ad3f)))))
(br 186
(br 118
(k 8 15 0x142658ad3fc0cd52432d6741c32cbc9673fcc5832c5a93629466a3e196304e70cf1d650a8a26a1865140812d45e8619a2a09ce17a2d4a28eb4d432426ccd14aa4a0e1ce304ad43c334678ff24239d4304f8c7aee678668bb9fe658678c50b313e66a3e21e19a8f8ce9a543cbd1965e48fabe51c43c7fac6a0875847dc911f5e54154c1d6344ff15f17751ccf0334bd12667a0e14e59c59d0730d4346c334334f31d61a62b42f4eb18229279833c6999a8faee1d634a79a8208d9d614a7999ec48315951820a741ceb39d3f0a11c615f336286bb8bb9c61c6c499e39ceb0a28c139c2854944c5e4a1820e9ab72715670eb12e59ca130c38c6d841d4926a618618a31826782f4c1053902629d687833d770d0aee5e8345c92f2665530cf30c26c658a331c20ea483eacab7273460b3214a332608c5724285812f26849f33557)
(br 102
(k 9 14 0xa114530cca840af20ca1de56a822d40cb684a111415f5e434d9517928ea996b46c1b62d4b56951f316ca8589d15e5470eb1dd3a26857950c1dea1986ab841d0b0c733c6a82ad1b15a32a798638cf5ac284d52d43043d4ab95f68c24c5786d8d547c7a8a1654a74fd990c38d097955d430cb1de245410a716b46d470284d52d4284a72829f97a27e0ba7a852aae2bc65823c1e877877a0e2e9225e89f8a1969342ab98205d244244f31965a87b88595e2446595a0af0b332d0f079a0e31c77a8e50c2bc6855721e3bd45063a162b47988593e5053f20436ca38930879662e9126885dc58a7e16b4fcf31960f75ac9fa0e58c54cbc8619962a618641ccb0cb19ebbad6878ca8a099e31ca28a29120b53dd633543143dd930ff21e75862a7e34661d0717b17941c29d1f34c3dc33d0716b4fc20ea9a1e4da3666cd29f52d4c08314b56e41e6e8862b721e668b0e18a47d951b95e419e41c7f1773456b27e41c75a8e13ea98698c748c1a631d235dc15a4f9b62f25accf1870d26a94e21e0cb43d310bcaa6192bb898ad68383150f1b631c67a4661aaea48628910eb16333c60d6f1a910f7457752423618683a920cf5245a9aa4485a891bea5ac36661c3259d7457739aab8c12a629219e62869a3e684648a4af260469447d99182684689811875e4314b555d470b98af3cc16a79a3e18250834cc155c31434c4546c42c4f8ab41c2245a8e88650db224a7163284d54fd5d)
(br 94
(k 9 20 0x36c33c2fe679a234c6d9ee3ac738c3a7e0ef0ab216698cf97b39c5a834d675a45acaf98e14318ad49d69f88f94316f30c75834d1f0af5accf0cf30c738eb50c50c564913442bea192354da90738eb30ea1b261a3344b5a7e27e54d674850702847aa92292618ae87f95f5e4eb484cb14714216a29cae8bb89b34422ceb0cf1b650a7e6088e85a4ad0ad59c59c31434d675046885accf1a5564bfb264884594204da622bc7109b284b54fcd516b0eb0eb58c899022b439c63cb5a2619e7f8c30ff5bc146898c35dc2d4409773ad490618cf5ad3505aa6206792238a826a8b5873a7e3ac5acc309a986a98898679222c657824d5f18a7581c5a130c30c30ccf5ad4141c68c19e9fad660a1e0ff58c33c83ad60eb19e574a11d30ff47da92ce38d47068c8fb363554956441c7b91f28ea985accf15d36c574d34fc1868386d9fe20e678f71071eec3a861c61667b84b90744c5781aa48a1e36c7198614733c2cc6289143ceb5051b0cb0cb3ac3ace71a1051a8e8e873a26ae819e518c13ac7a8a5226538c30bc8d1186a193559c2463d48985794a4c4ad04794333d1b0e72366185a8c31d618e899967181d6bb875a0e19e19e5187396a98865852aee41c5ac625a34c4c35243046d8609863ac3aca30389863accb4d41822d4eb1a15753f43d57)
(k 9 16 0x28c478ab19230c19634479848ccf22caf16a28cc50cb22418a798cb2841d66286294132cb1050a7e6084084d9aa32c618738c71821ce658838d30d13dc3dca3830d4326251507354354e77ac8b484ab93f1791953548b1791aa5a831ea293f2bcd115728a618a28c7aae4fd8719528e372a29535ac1a62a46aa8a1aac28675453454159c524485590c754c34cb58778af344292bc9cea28b58b99a2312c38b99876553f0698839a2a28b1a7ea0b2611334c324689ee29439caf0a519614a2046595e7780f6ab89f157204f52621ce1024f95e2ae344a531c13124657aae31cc338c186a285ad9d1a133abc9a204d996738a288119d244d11f12a6c2a821c61226a8db0af3447fa7e098aae344c318a31c20e689921424c4689960c355c638c795732ce709198631c689b6a4a1e5687a863826c9f1ce658a48cb324ad05299e5e4524e731433cc1098889524489aa065ace2928795a1127a891067a7e3dc8787a94931cab94a23620ea4a266886289f9520a1314c15741966295d08b2a42ce43c548a3314d110f0cb10f20e89a923fc4fca29523d4ad5040e63d44d996192196879d614913f3d4d1182126659232ae284c708793f2044fcab15a0eb31cf307a90226c204eb0a121eab99621e27e43d8b2ae688ae871304e710f1ce1e632cc70cb4c4e307713e10750cab8a10ab902659ea4c428424c5514a7f8478ae9421161c4548a13145dd433accf0a494526c39c87a266a96a2e88d8c12ae19e305470738a116755c2851b4fc2d660a8e2ba55c989960bca3665a825a85e4cf19228e55c9f85293f3fc7396a16a55cc150c46cab83451b51c31cca87196a1ce1ceb99573453f2825686146159316b59c50a7e55c32a46d476b42449f82e94230426cb5282ae82bcb512255cd13551d))))
(br 196
(br 174
(k 9 15 0x1572ce4496a0ff2c42c6479793448d15719e3acbd08d0cf17a5498a0f755ca10344a498632c8d02359d2444ec6909d8d25498a15226d5f30e27e61dbd11c48a263fc314eb0eb69c5d0cf1a24f8f70a927611adf8ef2ae6597a12239c758c319e1571574ed6732c2a446891314b541c149196688af23455c5ad492d432c718cf2c41c6c585dc6913f62cce91e27eb391f2ae5e8a48cb16b27e678488a936ca10a49862ae758a49fe19e5acd30a12ae6598a8d834c678659fe58848cb1284234d10348678e718e588da0921a48d08d1562bc7106d2a41da489426282a4cb0910e2638c09491222465099e11a6889a9ce5a9e617a42c1ce55ceb13644d5311b0c5216ab8a153c39c508aba4615e15e91a9e16a8e8ce8e71e658cff4fc5a43458d1d63143acb50b517a1ce62aae9d982292282524c31c50b555d3b05aa922ae9d8ddaee2769f86193b27eaf8cf5ac13e29c26c6395613b1b4c315e4882253f276608489690af4fcbd36c4ec58cc30b5a7620e619264682d53f13f2bc6185e53b55ca78ab8c71863dd4948cd5)
(br 90
(k 9 14 0x68a0e2de39cc30cb4eca781ea7b99e19e57828c689ea2bd070f739d430cc96b30431c7b96918f39cd50244c539c7f8cc9d60b33fcd141c60431d730bf4ec578a789339ca49e69f830c24432cf51d630d4339c354798eb4fc50c799fe1aa32ca19ee1fe2f4a48899aa18e7a8a49863ac63c5249f15b3fc5f875a7e31e6a8c339c54c3f96f1312fccb41d3318118233c31ea0831ea0ac67395f2b61962f24c4cf1a2a4873a761ce9fa0e18d1c41966198d15e4685e9226aa1e1fe2822867f9da1da509690cb38c284c518b19617e32cff1e61eab89a216f5242dea18b594f525bd0d1a92cc8ad94f0eb5253f0c7a86c68a793f0bd504c5ad2678578c304d986499aa8d82b423ce7182738eb1e65093131c1825e85e9351c4469961ee1d630cc115e1e69f8b1a62244cf09898e0c1704d5049a862a4cf0528f5704d107aa86b885e87398e38c6e4d14d58d05eb7217a27ec787595218632c638cf3d5c11b938268ad2038d692a4989717f4e08bd04c4cf17a38a6ae483ccc70911863d4e30f720e3cce711d0cb3d4524c31432bc9f99e908718659521867383ac619421c6284768c11dccf07699e19e3b4c527c15aa48c50e34fc305350ad1429889face6388589f0c7284d566557)
(br 222
(k 8 14 0x699e6c3ad612341d63524ad94f06da9e3440bd53d8734c7586188399e47c25c839ce1a27bac6a1859c182778cb53c36cf750c39cf318f1de6a8234bd1622b45ac32d0b1ce0b128673b1e1a27fac608d2c434cad063ac6234d15242ce5f83b4c35bc7797f54d074cc18618639cd12763ad070314e70a92a66793b41d63061aa62c69d9aa2d60912f4688b79632a456a82ad86589196b3554f0678cb2f42445288d3441126595aa4a1e06a97a61a0e3d4a7aa61ea7b8ff10f29ead88791f2a60b330cd517953c2f465ac6a08bc84696230258cb797a61c2e2839a2a48354698cf41c6d8a7a3e17a3446a8cf3dc2de6354f0f55a41ee1a24bbae6dcd396758cff50d1b0db1a60c71a6568ed0ed314f30b11ce31476a0e16219e286a78eb2f4628759a68d82cc33d1b1e67f87f95a3723cd3b3442823693b06d91f1ce1e6c78da4ec9129e2bc2bcd13553f)
(k 9 16 0x9991a2c4122e697a1220ba528355330c12c48d664314504df9572f42f4d10659412c4184c10b31826891a30a2f42f4d13556909d94943cc086a9530f353ca1a6629e67ccca7e0619222665095a1420f531c5e8c326256b022c55713307aa6630d57099ab655d3f29ee485f85387fa660c999e39d4353cbd11b15a618ab9071ce6289d96290844822cc313b186698a498e5686d85098e528c78a1853a3ecc93b0a519e509822421ee1215a5572b41d690a0e090b6a38a363046a97a30863c7a95a1fe588da97a46c7047ab0aa08679330a514e332618b497a1c60e342cc710b1ce1ce3783088927c1de9d96730c4ec61962698988c88f74cc5ea7e3dc5f85e88934d4f18214f59c8784d8d34ecc336cad55c2c447c26c8fa4213b3dc778e734cbd04ccab9a6778e730c55ccf069a4255c568e73140db28473b3260a861d66642c46099955c0e7704aba9eb486d8589a6216638c54cc2c461a4279833ca514214f55c33cc330234647cdb14368c8f9b629e7f86d98633ca0ad227e47cd32f417a294cf1a65882d2a799e62a37028da1330d341c60a860af43cd51a70d55051b10f4ec5c48d8d50f70afba63dce70db3fc3fda750c50c5e8f53449a8a0a76b186884d50f33c6994313b3cc276619aa2d6608528f53dc20ed38f746c43c3724fa0e3dd3354c70417a60891b0e266b79630ad1a2b4a865ac39cf30cb8a1ac65e91f1772851b53c53c2b4838d51cd304769ce1ce3266d9ee0ed66434cb197a2f254a6211e59cbc9a21aa1a71a153cbd1866d824cbd12330cd30af23a1c6618529ea68861863cbd2e22a468a9e1a2bc99e1ce152679711a276a8617a2d6684e487195261815a619b61866a86198218669b821de39c8396305e94a2bcf70fab72609a21ea5acb1b329d82f5071e62c47d5028295cd14f184bd09994a2e826cd31864682e846b7214619e30ca52f4d13043043ad8f3b53555d8d))))
(br 206
(br 106
(k 8 14 0xa103cb321991e48d3345bc99b7a08d6645eb1a5a41265ac8d514156154c32242ac8d122cc820e668cc982998de8dea669fae2133286de8deb1a15ab493f2f4a28c265410f22571056ae2de8afb1a0bd19a9fa925a4a2a8212223a2865043dd3b1ea182ac91a244244b495ac687384fd230c322c518c12b244c8d055245a5067a862b208d3d5534cc2a6618af15a2450f09115e9fb7a1bd2d2468c1112a29a20538c31624499a13b7449105e844a166685e89144c216488710f2224c30d419ea4845b3215619e5e88395b2d2618739820cf1c4af24c4ec6189d95e19e9fa4609d982e88e885ddd14fdbd5648d08b097182156458a34ec2ac42c4d97e6684682fdd1245130c115b2462369f8f322ca11755d)
(br 86
(k 8 11 0x610db18631c65a66266bc8a19492764fc4fce7073a7e579a20d14cc6391b0f54fd4110f2364ec262638989b61b63b53b55c26677861873a666d8c150c4cc43d3b060a7614a204af286ab9a221e266afa82c685391b27eb58c265422c23653957525791211872dea491b12143cc309fb8231ab89490779164fd214cc43c9f96950427e8585a4af23627e63557204489a26689984589fad61b95dcc30c33a2c3a926b441ca90839521162a4579966b5410bb95b20e61a4214a19639c5781fd072cc810e72343dc878e717955c7134545)
(br 46
(k 9 14 0x15237a20e8d90f1bd3dcc696628cd106889f9573b45155d33c13f2ac899a2284e708b2663b4574d115d514cb0d127e196999452ccc109a8c208da9243c9f883a76de95705f90f4ec8db1a6884fd6b09fb7a6899252812268ad25040a13b5571a20d155c99a8619e14a68a0e2663451b11b5058d09139d3f2665f8eb18e33d0713332c5aca19820db4cc54ced0cf5aca098b1532851b6f42a413f3fc8112212275a0e122ab84fcff1d68d833d1b2843ac19e5093660aba5e831cd133209da0e8787f9492a699883a7e0d14fca99491428db7a0c131c43cab9ce19e11a6084f98e25c519fe10f10219e4595275841c8b08d4fc33d1b055ce732c678f22166093622650aba628598db11b27c184ab1432f431c1426597a28c23c4f8a319641cb31561de42c5998208927c528c109b2f43bc7b8c72843dcab185330a19963045047b8ff23e7985f9952f213eae8bc95d33d070ff13e2924fca999e8d91629217a27e46c3c95627e67aee18a5dc41caba924f850a862b643c838798599967f8a493e27e67899879a7e46c879561666091a0b8982ab8eb18e166998cc8c143c50d1b54c2e28d95d504ed0bd14610f24418e48a0e5584f87f08d9ee0ae2924ec7f41c912cc2a661d0710717e9f883a3620e524c72ae408518930f32361ee46cb327c8909f11a09f224b3304266a193f079a0ea4879ad20bf5a55715731ca5344cd)
(k 9 15 0xc38678e355c8f8ff0d13dc3ac99863ad618a1675ac8d2bc2f49982ba6791ab59ee18a19e4d45491a6195e34476830caf334334f70cd2f55732c68427e2bd5d14518a588a294118a6791a3246885488d0c5244ed0ed0ae99e5a4cf22c1bcc3154d10b33b4910c21696943c22bc4fded6855d0d124227eae865a66de90215d19e3b822ccf2ba4d8b30d0aba6291a5e8588c383c95e618408c211a4fced04fc8111e5e89f344cd41c06f33c7f8a0996588718c308f8ff204468a132c344a48ed1495ac3b54318b2ba6954133cbd0c314932c3b43b5432926798a0ab3b43fc7ba661a220e61a921fe2f45585599e1fe618d150c2044884d97aa099a8d8284bd0678e7284669da3143081365e9da5c49a819e4cd8d4d4cc9711843a2b89594fc8d9432661d15c4f0866b92ab8d2079943334695a4a29a252839cc5062952574ed02c44d574cd1e44cc768618db19210b4fc550b12161aaba1861fe498bd8aa6891227e1a23b55728a18750c9f89faba55c43cab9a2515a50678ed196ae819e83aba39c574cb0cb5ac8b09f15639d3309993f39c51439c7fa86658f714533cd116c2d69a8878559de33cd10678d155c41d3327e27e57aba116344e742c27e514d1056507345331ee1a24fc41d3339cc38514f75acb3234c100af6a53f13f55da53444fc6089d957344a4830d1b067a365388d93e116658c11a5294c53b42362855d0c69a25289a04f996ae81167fa361fe6085985251b32c60860aae878ab9ce18239d3f14517b304f73441d6ae8de99e55c909691ce1412ba678e70f31ce68b4a6291a1823dc9f808d4d430cd12664ed8d0eb226ae982ab82bcf71ce0bd99e39d8d0d13dd570f74cc9fa860af23e3fd4329219e1c6bba7e1264cd8d18d18b1eede88793f1eed2a821d64fc6084f94133c33d495751b2f471))))
(br 106
(br 171
(k 8 15 0x6097a0ad17ae0ad25145e4acaba15e046b4a609422b5710cc92218d284bd182332634ad04f896324499620912fc634b895a182508c2998246c98e726c668b109b24c13642cc719e2fc6597a0e728439c798e20ba1c49111a4f96a1422ba09f225991b45e836869446ab2704695695742464697a17a5758d1a448c798db0799472446d93e1b65e8d288594707763ccd15e18e899261e610b28cef0c936c890cd15e46b0e19a34a634f50b11a416a448c12842bc6691ab894e1e605ead68596733c2464d89134c9d97a0912f4cd0c759c1261a46097a578a997705252361d5f2b24fa0e1452bc41cbc9692626644c55b334334c11427785e8b4823569705871695742f4c1179322a2860b32878468a1112304adae2618c6823c9b15e5a84d89705d28c890b491d694c89220cf28c7a87b9361863d49702e8936e4c892246809b2bc712d430c8d304d1)
(br 141
(k 7 11 0x27e19e579470a085996a66a3e7989f829ccd15e8f9b63344593e2d42f4d31472bc334bf04d84d91666855922678bf95f2ce26650c2ccbca92245590bca92b59868382accb17e2d26d853c9b09b334cf3dc126564cb0cd14130ccf09736d0f)
(br 161
(k 7 12 0x15e5e94f30e34a688798ac9ce5a8c38ab0f32d59970c41c36cab1b63694e322a78d10cd15e5ab3e30e1deb594f0b395e68af611630e4fcef23e1265ac5a85ac8b2bc24cc3093345070d139d4553cb1514538a30d128abd8af16a20e5dd8d2de58cf70db0bd35a32268a7e665690af92e1562cc2d24fcbb92e7a89139c39ca705e91e29c5bc5e89730c4fce70d318677a0e3dd33)
(br 181
(k 8 13 0x2fd3b09da0e33caf14908d17b26d3b23a19932aa48a493b28ed28c9334f71410af4ec136ae9411a27bac60c751c778c396734a5e4af37215ec3af658cb315a2c4498cb09330c579a6838558af2ce5dc344cf17331d0f04d86991e2f25798b18f59d071c11a2bb9eea282926984985a97a1366597e83869858a8e3045fcc730e778838a39de23a5f9ee28eaf8c78dc9532f4b9a1e998ca8b88b18f515e2d5b90c7184f511608b2f4911a22765a85a95ec8b7a5140da538c114247c6d24ca71562cccd04d2bc11d70471142334b50a499a1563692214264433c912f42f42ac698b36e416ac29e12bcb887a85999a1a63bcaf7042bd91235a50f507a962638558cf0cf1de36ca708b2bc2bc4998e488598ef08b2fc678ca98ebd8334a743c26c7a87a98e475330f70b333c09347d0b31cb56653f)
(k 9 16 0x16a8f82344d9ee31c678e7574a7826c5996a504688cf8c75742cc4d8d15153f16f29e63d3313b292112ae8e727c598459963dc698af13b28a54d0f27e0b32d468ac6c78738b3a8a21ea98cf13b324514a9b8a13f2bc9d89993f3d44cc9b63c9310f48c4ec54c9da1e292998ae9954fd5904da760f33dc58c7b9260c324cd30589a62cd475143346386394e14e488538a2a824d83ccc71ce2ccb54fc186b1849a824fc0b54ecc3574234c7a8a87b4e83826c51c8d2bc34467cc994729e77815e46aba53d7b1792ce53d691367b811a7b891a3eaeade068a0e3246d868b1ea2ac6093246ae9690930e6d1831d0b0f71ce0e2284c726c664b32d42e236c4dabac38a286daba2cea398f5043cc918c553c2d4a288d2ce2449d9a29f8658c728e44c31cf30c929213ea9865a8e1dec7a0e1792627788598e6d87784d8c10912f4db31e234f74cc2d41e43895a0a73bc498ae8ef30ca10c116a196182618a33bc8918718f3bc9102d4c32a64ec9305691e57829ccd2244ccb495d1312f49142c2c6a095329e186ae98a1a213f2f4ae9262d25755913f48c8d43d7f)))))
(br 226
(br 56
(k 9 17 0xa28909ee19ebd84c54543c998678f75744749d8a3a661a633c33d0b51434c858678d36053f3042f471826d1f34c5f836c7b97ac6b1a4fcc398d2264f9a6302634e313f42cc70bd34430e2bd0f30c30ced04f8af31c6196a2163244c4d318627e68a8a17e1524d44ccbd056a1e2f4c31a53b40f72f4a1574db0634a92b423e4d97a30cd305aad617aa78a90bd3b49a83150b23a30275aba1420a12f50f30ccf0e8ace1262b46356717ad082a91e3142d569344c105798a2b45e86196a0c55741d65e8cf186344b53040bd27cc723e69826cb509d9365e9ee65aae28e23ea28a294723ec389095e0c91a23b4628b52fc59ccf18e9f85a8e31a22842d46894a7b85382854f31c578cf0af59c33c604b998e59d3f0d31452bc53a3e15a4fc9995d0d119e2bcb53dd9305157b2bc998c110b23a9f8a39a62ba10b4fd4561c5048e8ad3dd6b0f71a244c8e8539d61452b4af0c918e18e7187b9a22bc1b4cf0cf474a50cf30c19e5f4a993e372cd8c33b42949f88998e0bf3449f1d609f2948e99e23a578c32d5573cc31c26d3306093eab82d4a295a16a31a52899863a7e7f85a9ea2e8d2862aba153294598cb1862b54513b634ed0ff0af3dc2bc459865e9a209f1865a82a44598624cc50b53042d4a50a9aba2a65a8459965e9d60a997a15e55902304448368ae8c32f4a913f06d3d4a291304997e57cc31452bcad34c5bc18e5aa8a0c516a6186194a87829545304698529ee0bf5143b45e9363d430431d6730c30cd355c2d49e8ab94928e5e95e67a0e19e51445817a67aae2ae8395e1a247d8705e8c523eab82f4c341cd30d128a28a294b51532f4f70d312e19e5386795e0cf2f436cad19b2a65a9ee1a217a578eb05799e618628c697a186569a683a421863fc2f4619a61b67ba660d141c5691d4fd43)
(k 9 17 0x3b51f16764d450cb4cc23e4d8b306931419aae90b2853f14715323a7b90f14f08798eb38ff28e3dd4508fa1617a33c42d5d60436c68a3a9fad614a23e368c503094a5e8448a294a7681b4892d4276514a502e99a449a211f2241b4bd0932d462aba838334af0a396a6583497a31e2a463cd10bf34d6715915f13634d3f0d351cc7b1619a19634d4716254d1f054854abaa393f13619a51ca78ed16a30c2f2841522e834aba2ba3c84fd730cd47c6d3142c4b4887aa64f4334688b51815ad472b259a360ba1c129444866942368b898a14a5493511f0a16842858d16260413ed28b13155d15d1525c4529da0cf1b419e2e942224b50a10db294302684a109d936284a569464836c6794a858d09810cb2d4d296963cbd0858419671a542c6b29447859ccd224629a2ab82ae30d81143186186abad22ae5a4c70f523a1ea474f53d5792863ce05282b489089894e20e9988fa9e162bcb0227e15341ca09ea44c8db7a1bf41c41d6710755c7793b30cd309b50cabb0e26cbd282548bf11b0a355cc3055cc91bc7992e0f750cab8a78e644c2cc9b1866983d43985093630d5731c302b595715742cc136c6d0cb1c60e3204af1ea26c38cc32d42dea984085a8a1a82102bcb82b48f897908130e20e558b13d450a4237a242e4ae20a1192e08e0b9a2d446cabaf2484b8b020879692cc5a53f18f55c81344cd10f10f24215720450d213bc3bd713346082f2ab8f52427198e3b41ee1ea2f485b0e3b46097155c3dd212366d8a18a1aa653c50d331071ea8d87a8bd55cd30af2ae1345e9a2c6855d0b2820af27e2ae60a9e27e4cd6b2826d8304a19b65a4839861022d61712bd411866d99619615731c9b1867681fc2d50b34230d570578c755d930ef5fc548638f73cc3dd4338c3dc22c4985ac8b2ad0704db265ac579e609b2c483a861367688398627e30c47ced55cd3179081134d1514ad))
(br 96
(br 266
(k 9 14 0x29e2ceae8b895d47c63c5c5451a31da53cb9af69f898a6623e5749885754559c11a26d5d1773b4a7a7e2ce99afe1672a699861c68ace4c5450ed47c6a426d1f57447c57d312c659c57459d7115d6843b5b9515a70d1098aa656533099ae23b459cd15140cf26c7f8cd47d5d64d07147050a8e142538509ee16a0a7284c39d6d389fb26e98698db17b1b94cccb0cca66c786e4cb5a44cc69b02b38574574ed30ea3851d7b33470cc9a9e8fa36046abad08468ef18e1da548d097a28e33d5d69411a294cf1cecc8136d0aba664cd0fab420cd61c6e5332bacc8335a1332f28c39a1744302b89992d2daace16a19a2d44688a39a5493517a9883425eaba33664c26cd31b6a78a394f3342f42f4af2d42ba5c5a50cd664ed47d5718f0ef1ce64d331335bc39d6317161c58c31ea7af661c3465491a5ea9e1ce68b1e64c5ed874fc186e88a9372326334d11e108d684dc97aabb4a052b4a2d4694d163c2e2345a564c99828571372c3b9211a6d4344be82855766da118f30edc8285716a5451ad1b9345690285a52365ecc3030cd323452a6614e668b566543)
(k 9 15 0x11f0698af515670b513b1ce688d08e753caca7e1fe29e73a661a253c314b3aba142234d18b8b0e1ee31d4f4fc32d335fc4fc4fc345452a6d183454561c514b38b3aa6998618d1a8a58c9f8afb0e2ce2f4b18dcaa699afe0b51673454515b61c61c694d14fda702bc6196ab3832c9d8af59c8d0af47c684c55750705e8d3b1e2d22d4e753c12e2bc7b8e7152a78c351439c216a78c351439d6961c2d4bd85aab25a4235453443dc2be618619fe3ace715f18d5a441c73b4231e216beb7a5e863ce71de658778e72853350c1814d463ca7863b0e0af33c41cd359ca38f77045090f1ee41d810b3b02578638d320e659735c431ed09a934545066b72196196ccae63425e8a994709359c65b021b623a7b9429983dc8d2e60f7604bd18a11d3dc62a7647d5d0d323a1426d8cf069b4a5e87b0d323417a698b113b3446d85091f33dbf0c085a98e578a10ef18e36d1f1812f50b4fd6b0cb0db2842bc2bc589662f4334a14fc2c4c50f720ea987b93f1a234d6716b1675742f4d118619e5aa7a3022cc668c50b318a6585997a1a234d6751c3dcaf8a79fe33657cd29692f453d8f30e20eb9a8628e2c4a78b594f66c3355347d1b))
(k 9 18 0x242cc8a295e1de698a29ee15f4c563098ad6045b3eb59411a230239cb50a4ad6639454fc29e9f9991a2b4827eb38ff23eb5a4212632cbf9491ce9987b87fa7e13f284c714514953c7b95e1a629d1f13308b1a63dc9b0c72bce764cf30a7266292618658c30cb27658c9f9665242ccbd0912ce578b391e7042f4c534418a32d3310f58c32d4510f2bc0af2d4c54fce711326230c1969985acf54fdbf16b5f42d67a91315e30d670c916230ccd0c696b1262d6c3916382998b398634545085a7e1a2a289f94e28aa0b2669a0e0b134c539bd14f5a4324b50cc8b542ccd1912d268834d0716a19634d4f09315e39cd10ef1ce34cc351414e77829cd32c683834c6da9e7b8b51861ee53c59c9f95e3bcd14842be53ce70e74fc2ac798e7077b0e61a0e20e0ce739fe11a66c589ee99a8613e3143ccc963cbe9812e26d825c6997a314e718e1b64742e26da9e1b629ce704f8e75a44c4898b39ea538a78b126cd361c0f534ca714f36d6b06d9ce1b6294bf1921b61b68589893663827d1338c24431d671a14c42c4b3a2613e5f49b34d3303d90b085a9e61cdb08927c6049094a53834c9f1ee9987341b44529cb13340c2508890f215b3bc5ecc88cd41c2ce638a793b34ce70519a310c36c9b43c6d30c23eccb2a1ea284988488798c72bc31c9b39c2bccb07b9ea648638639ce6181fc9f334b50dc8dc95e335693442626386193139c15e2626389897e2d24c4c36cc5a461b0e6d8508cc898b0e3685a902668dc8dc95220e42cb48a19eacc8919312f4d30c389da0eb387398f50cd1083a86b8b1a27e5c439d7d13130c5f430d7161c42c619315ac31c6496a2e2644235a13454555c1fe2bcf70cd0cd41c29ca7a3e698ca86350734466986186334cb030d5f43c7b85f98151ce30389671527f82f4a93dc0de54a1e1935a45394147c5053f36d1b))))))))
(br 154
(br 174
(br 117
(k 7 12 0x2723528382344e962254649c123c073a0e3cc916a455c6c4f318221eba8b9a0e29da915e39d391a441d5931417ad48c93a411e32434d8b41d3d08f28c578a73043249d1522ae4e4b105398241c6597a192748d084109d1376f4690e71e641c4e8e92442744698262b3a062b3a4e9890c52a4204224b50e716a4a87546d37a738a31966293ad48468469ce2bc5486193a0e7624235a92d491091023cdb2744a88d3058109d32525)
(k 9 16 0x344f71b61ee69856d3939c182778f70db2fd570d31b618a55c699ce488bb848a72878458459a226c43ccb41c33c48c7398119e928478c54e42166984899e7482d4cf192314f308f18a33cb513a234629960c533cf30e70c517a679d21a6038a726299e18a7485e89d324254d141d590cb1d21ce9cac609517aac84f433d9d564564c50e758c2b267b02469821a2246494cb12328c48d570db1969c87b8e71b6608608564c139ce90e73cc1566887997339d074ecaf04db6213608f26cb14e42bcf30953a42bc162678d12359d03a4af2d454a0e0578d12359d041d9d046b3a8f9364a9821cd6c4ce8e924545087ab228a2ee19eb3996b58ad977684d89811c4275892ea27a14542d9d1ce6087790f18a51aae1de43c19e628e723c2441c4c51622759d1670cf314cb0678ef0d4c14e414f2fe738c756cb18c10e35dc31c53c274ef305810c50a79220ef30581234cf4944dc244e71b631c33ce301a4c1234648a118a2f4ef3a439c53cac99e7986888795e2ee5188797618943d8717b0ef654654d155c18a748274cc98a9c9750bd142608244d097a0a32345e9a23146487393aceab213d2f4548c90ab9964e8b560408b33c68b3a2d54541cc313b1ce05199ece97a0ca182ce848d674e46299629607b91a658c33446d88f86295e679e6091234344b50913026789d1812a419e659621ce09d36c678cb604c10e73152505e99e15e28ab799633a2bcd10a299e344c70931ce99a0e1821964686092a3145883897a4dc495633a4ff))
(br 162
(k 6 10 0x5646c58d03512a619a2d1ae65bd331576046056b6742557130434c26660b3a9c82a5b10448c0971235b53049c9753b422c5a87990706999e31cb153c1366396a7492a32212ae6a7214f1ce5c4309b1254e08b53057d)
(br 156
(k 7 12 0x19d0de96339cc53b4ca9d616229456cb18ed0c70c752d872f4ff09d0db17a2aea794a0ff58c274274b1048b0a5e8a553dbd05e8c3a7616a75abe5ac3fd630b513a2f452a9ed48658a798acaafa3d41b516b734c12345a872868cc33043147293a18acab3a1e916359d85038bd22d6c2b1a0d337a30b222deb7977185244c329e10f644c2ad62d6bab9a0879865bcb98e6aee99b3a060a1ec296a5e8738bd11a20e4a89d08f2d4674c13b559)
(br 153
(k 7 10 0x55c758f52863cc6c42f4bd1a25f4f56247fa0e37a74823cd11d6ce8748bb8ed0ed304b198630273aaec09075f4de87389d67441c739da758838db1da12536c9d3fd711850d33a4e28628d10cb27441c4e8468a13fc32ceb3059d032cc10c134464a0e76805d675bd1ee34d07030d07674c09853046f4e92f559)
(k 9 15 0x1813b414e7f9671da61853c28d872b27785396705aaee2eaac8ba8b559ccb3fc7ba862c61de3dc53ce75f458cbab029287f87fb022bc6193117131aa79593cc4945c42ce7f9635d4c32b22fa1495f5bd17d2f54f3a413a2d53d068b627a8929222946944c59d05aa627697d62419e928e9182c68538c4afa1860b518683b6214e2bca716a32c509863acc116320e09d30c254479d66087396a92a7a1071c4928c105aa626743048f3ac4889e860a4a619dac0833ca513a1b5305810c11253ad7d030c8d14ac689d3127a8759da14a24ac08c09da1a23144e85d3d59d5c409e982c686d4c130230cbd714768618394bd5ac31a14a6097a688619950c3332b587b94e4682466d8e530c9d0509826647288393a76b3a057b9a678ce93d30c5a8b594f16a5e9d2ac84e8564ed0ceab2604bd30c33a4e838d9d2f4be8c51811da1923b5950649de52a4a758ce832838986e687196a98aeaab8a780a711e75a7ac08c0afa302ba861a62ab8ce8759da17aa7855cc330225417a2359d734235b51376156b05e86db0ab5aeaac855dc504689897ac085dd855acb8b622ee1d61592341c4bd30c68aae2d64eb3a15713118155cbd52589061a962c6344b58bb8bbad613a68d4b30cbd0cea6227557030d312f5595d4cb0cf0bd5d49e830d750bd1753455952417aba831624c5e98aba9d6a985d4c30e731432a4e88d0eb2f4cb0af01c5592f4c333c2349d8ac95e68aae83814a6058d181675570abb023fc2eeab83058158ceb4f453ca581ce478c53ad575f4186a9831450aa67681953246593a314eb55d754950f)))))
(br 174
(br 98
(br 102
(k 9 15 0x7955c33c348eb46c34c5588d96a2344e9e619608b3cca30af1e6ab84593f13a1e45082ad3f1362445084fcab1363c86195e24a0e20e4fcd082e99e1422c4eb46d9d11f29e13e33d5714f2ee2753f0b8aae9b82ad074ec42c838ab9de3fc798b106911667b9a1fe3cc5cd0713f2968f8b9ad6d484580ba4599e1de4dc9f2843bc7506593e33c5647f8ee116778d12344eb3a6086a54b1b13326793f13f3cca994b6a460a3e0ff27e54da9182b9865af2068982e69a155c47d7727e3ad1b09f41c3bccb1a155c3bd531074dc55c33d4b0eb2c4c11a15059d09f0cb2c479843ccb0eb46c1de65aeede8de84588146ccf525751591020ed156156408ac93e8390f32c2ac4f87594e2fc32cc70933bc28ccf0cf20e5782bd371772c63b8a73057313f15e0b125c619de0ef30c558af13e83a76067b3a34867449b424885e4ed16a408ce9692c423458982aba722ee53c1e67f81e4468816757728e53caf03ac7f8f60ee1366a5773cd3f17754c2ee67a96b983bc28ccf186bb891a9eab8bb83bdc167413e24cef6643ac7f8ef68441d794ed25)
(br 172
(k 9 16 0x176176838f30e934c5184fce71a64d81bce91aa1a63bcbd034b3a6784a8748f319d0e91bd07274609ce1771773cc4e44e4f31468599e0b55d423c274f34e4e708b12a2d4e903c9ce2ac10b22ca112a6798226855ccf08b39c39c74a0e06f39c69869883aee67841ce90458d241ccf1a64da7207a1ce41c8b35420e1bccf1de6091a5783045786097e7981b46098e0c7304bf35465831c970bf304d3064c55a9e9c95703495727c53d53055d4b27c8d15e608ab8d498533a60afe2ae3e26a8cea72b49ce0c127c6aaae638bd15e2ae698cb1396749d8578579632fcbd95f1572f6bf9ce83a2619e19e41c3451b0cf3059d08d8f302e92a609a2e284fd070cf0a399ebd8bb46c60aea0cf2eeba8a5b3a304cb0cea7e20eba9ce2364fc31c2ace74cce93fc12e7f89c8cb3bc33a6aad214658c5dcaf2ae2724b87994234c5dd1b0f323645879ace6781e46756919e9c97517532c749ce1de11a2f423639c9108d1e59d08b3b53904e9994ccb18ccaae2ae5dcaf4dc58c5d8af4ed0730c5d430c30c73aead08b98d089bae69c833d735d45d4cb13939d850c2ae617769461aae4ece91d1342608a3812e9c97a28ebaaee31c5d4798408c14e4e70cf2a6272738779335dca5ae63269db5218617732c76aea2ae8d8619d2a48284df883a42de9a119927e33dc515724227e18e2f5770c155dd1694324678a59572ee619de15733c31d770f32ae738609de050b366788d1ce9fb661964e45d49fa0e46d5f674eb)
(br 72
(k 9 18 0x2ee27268474873b62c28d08d9b0ac48654e8b0a1074ec739856246900e4d51ce61589284142d0873bca92843d131d633c7f87489cb421d27f892a8e7387fa3e1e61a67484d89f35441ca34ec50b521a633c8d8a31e60898ef615d11852d6d49993543cc7385199e3546f4e9625490bb08b1ce46cc30a733c39c39cf31fe0e26795e20e3442bc459ce8982bc810e722ceb67423c276778779a6918778f61a61de27cc341c41ce90ff0bb08b41c928c31ec1ecf309f23c41c3d9aa7386189308139ceb27429ec28854e68d2754e91aa495e130a0e6b66738d9a92d8b123e24ed69043cbe9d26c433d1b5248f93b66415b494e76841fea487111313b48c18e89a8e6a9391990ef1fe3423fce7625257444fcad9870cf08d1c46aa920c32267488f13f3cc3fd071473543ac6cdd54e4e711b47c1d2c48f320e4e443cd51469d8a16a46d1230204972fa738ef12334c30ccf1d61aa31c758cf1ed39113113355750cf1aa1374e52328e3fca313b2264e56b19d146355570679fe1fe75a361aa5d43fc3a24fc496847956967413ea08ff11351c9db521262ceb589f9fec48d48eb2264ed3941cbd18909faea09f1262848fa3641c716a427c5181fe67a3638b3a05199e55ceb0539d67393b4e4ed)
(br 52
(k 9 14 0x60cb898909d5f4a385259d13f15e39c2bc73a1ec483124d97d704cead29d87389d93941c39d4f30c13ad88b49b11cec287385f4e76246253b17727669539704246246bb93b234704ed67419e74867a362ee79a92758b597d10f5d40dae089d33ab88e299d5a45e8ed23e234ce8e210713f494619ce4e89fac615e9b843d7530aa4b6226e09b2a4468af17a9f89ba961251074fce70cb52c9d08d91a3cc5897d52449468a76c49fe20e08d18691a9e24641ca4810748c8d2d657b121aa39d694ec5fc11a838ed61441c468a218541c7b08391ab4a2611a3b441c41d9d0cb5d42bc53a7228e799ce08b246468a113a618b13ad9505199e292a78e701cebea9e28e4699e41c5249f947272918a39825787388395e15ebd865857a0e878879462d648cc34ec31c305471931e614752cc103698ebf860aea0c73053939c51d230ed27239c61c578bb4ec39d330d351d0744c1e69f91b11b0bb4fda509291a578a313f11b28c234af1c417a234af09531c33ca358c0d12ac4d89f15e469633040de41c4fd2514b32ce7274ff0e70cb20e5e82a8950cf1023694e2bc37a41c58cc12bc5391a12a5184986597a2ea102928499e6304e705e9fe6193a2c658830c9d0768e22742757524a304a709312a57851c9d28c1343a46d2c41909b08113625451aee2e62545cc8d29c638b10812c614e7697d39d393ada9)
(k 8 15 0xd327e3049187399e24646cbd10f0e734c2463b8970cb41c738c12bc2f28384095e5da7608b2c47689d8e71b45e841c71274c309709715329c618ad936738738d309b32c61839c699021bc368950e25ea0e1ce41caf0931962f45dc3549b39c5798e89841c9d17a1764a8cf11e5a8950c725c4e49b03d95e4e8a98b19ce5d83a49b0739366597a19e1ec494e71e6539020b51864b89312a274274bd0ed1862e66794e3883a839c539264ec5792a274c104d1391d246c950ca12e3a833d1b182369627583249b0c92541d64084a9921c4b50930eb67432c6750739ca901fe658ba1027499205d2720de74902738578d31964f8649860b215e389aa4e83249d1aa2c44a87a08b32454c29ce70cb20e4f8838a726c810d31d639c950cea0e549da09d62432c3b4e70e75a51313b2bc20e46c6589d5a4ff03a48144c39cc309b15e30c8d0e93fc76b0a30a30a1aa38844c7fb0a4093a235a910595)))))
(br 84
(k 9 18 0x13d31a5f417446b3a5c40e744c57b9a27609f36c63a26ce8768c34f5810579b632436cd308f39c26ccf4743029d861a8a3fc51c7f94544c36c23ee68d32551d5ac13a0d4c2b024757504745d0e223abc8475b128a625cd194608a29132766559d145226332509674f41890ff605cd1943fc7594103fd131d6c08b3a3aa5b0a075b02a5b3aba86092314533c6748f18173428ace889aae59d3d0ff11ec28679421fe6046151d47d6b32c30ac4830a7fa3ede8484ff1d6ce8d886998547c688cb3fc61862d892e24f4a0b3a58c674eb6f46904a9220db1fe62469615d1087a26674758ce9fe11a578b3ae6ca84b8e684a95e182c2a9e038a7e304db17728e4fccf04699e6593d3fc1b6618e31a632c5f94744c19eab94f15f11e29c3045f8db2853f0b151ceb6045d419e5eb122f22bc5092a1892f45cc284bd19660b0a8ea360cf2824fc9e9fe19d3453b1d608f9fe2bc7453b3446187f93d13d674cf13d34c91044d4719d4ec9e9962be51c9d8cb13b1967f8af186648a393f0c94f44f4c334c2ce284c328e67b02069b629e80954ec7f8ba68b3a1a6c2865942ca817433ab49710a133ad091a608e296a19e76a8a838705891897341c44744ec6991d1d6d88d0869b622bd455e46044746954547cc10a10ff47cbcb124a8658688ff3042445ecff2263ac5d0bd93b27e6258113f654489da0953246593a182063af62e92aa2b3a23e0648c33b58113a38832471674ba88f88986b23ec0875869284c108f8a13047384a99e18265a3ac29e63322bcab93b04793ade830c918348c3122678eb0af1d66991a1744ec758539863681b64d8ff30423ceb0478826593a19e244b560451c51d670db1de19e75aae19e2744695e1d63dd3b09d8d11a58b137067b02a393b5e51d11d28525)
(br 105
(br 116
(k 8 16 0x27c46873827c8d17e4e8ab4742344fa261de6185587789f2349b0234898c320c30a4f49d23c9f14626c6d0e711a5144f912030a3a4f8eb09f26c4992a1ce0c714c9518524a39caf8cf27642c6f1164aafa1de31d6b11f24c3ac20c6f02bccf5e49551c11226c5513a13ac49ca23e33c204e70af1d6245472d64696217612a44cb11120692ec5893630c1a4af04f8bf1628e91315e41c9d0af23436cb584fcdb0af276b5b6251cac9990589ce2bc8f93b6a4332aca92489aa1122ae2bc13f2bd5747c8393a16213e4d8684e6aae8e92a30cc9)
(br 143
(k 7 12 0x1571621824a9071aa2ee2363cc2c4c16c46a85dcd50c1135cd1590b15dd753342545f84d9629d8798308a7354839892440db3058916226c6886492a29cc1066982624a30c132c27e539aa5e55702f5853546097918532d7547441cba838a362ea798488a094761455d3f04694e9184f94712e5dc9192a12a678c2a0e6a8a78a79233543553b624af)
(k 9 17 0xa3812a3494e2ae498ab92e29e55cbd0bd122a399e0d533c35492a8e5782f4d52ae49455cc13bc474304bd3dc2f475826c5f97a324c309b28a3ac5e9261573546884086f2f4a395e838304beaae18227458a4a20ec497514f136564d50b13cce7033d571ce928ba92546c2c428cbd05e9367ba720bf0c326c3ac952f43acc919a495070a717a24a77829c5889555ca48bd33c5245e89d9265f82f55741c564e73545902049c8711d6658e684e4cd22626c810812bd072f432c4e9922e639c1c5490af2f4d51891aa4e48d0779923352502353926c5f8524a73543552509293629ca312332cc49620d546c26c589893cc515390eb3029288d8f324a2b26a95e4aaf20bf3cc55c53d1b0c93cc658a2a0e57841c5649d1aa2c4bf1ce2ae5398618235425c918c10d5614cb0af12a83a260cb15e838a719e19641c7997e66ace0ad97e388a397e3bd3b244274af062d3d2442446d52413a0c327549614328244c309d2bd251a430c8d05fa260d2274c3224061912539ce0690ea4f8ab0ef234cb075a4a134448928ef2355709f1131d626cbf18b15726cef4ecc10bb17e304758af03497e3049d25444c6184e8952bce5041cc30c14f430d2512526c8d1221224a8af34419e2fc1de618bf4e430caf1571126a9812ea328126609462ac618af13455c51d8b18d0f762d3b2c65e42d21e49d07930448b0292844975524cd09d1452b23ac8e84e986ab9810eb32c3bc6a9254ec2746a95e1d64a99214719e8d86782049732d571b11136250709116b6141a49535441c28c3548d922c28c2902ba8244b3883a262bdab11355c2d23489112a9d87346912266a720de13630cc28d209b73430c5ac9b6149e91a254c12f48f)))
(br 133
(br 102
(k 7 10 0x1670f320ef28448b89aa1aa1a9571a28f8bf157284c1272e082c44d0816c4ba8d55e45d42f53905f4b14e46aaf21aa41d1f13b2842c450853ca111667982e68268751070bf30458a1e29ccb59c41c890891961963b8ac8c94ec5e8b2196072488304cb0cb29c8d1571964486a1e620ea28a72824ed1f14526e4fc2d6a28aca664fd070b5a8a20e3053327618e9f9aa10709d354c30c330453aae0ba304f32859d)
(k 9 19 0xab91a0c747c953043041ce459766a85f4b599e354b104a9e65acab99213d31c31ce712a5a85ccc996306f1792d55720e6586a97e30441cc90f3182688558e30d12fc344bb2453b028cdb15748cd518227e27ebf9573a41ceb18304e760c2f4e34e439c234cf3cc22c244d103ab7a508c90558e22844a96a0648de748b518521e2849fb3a1c428c690a3254a716a6a93a0751344f4bd92a6080a129c2848b33c29ccb16a6a841855936284778ab9966091aac86a85a93f3a44e4c10e355c1aa9f9e61923446aa0e9d819e1d4b50b522433c638cb2c45089a0cf30479907022ccf304e925438c47c15941cab9825099e46833a45895234d5514af0ab8e317e18227c5a8b117a2466a97731d37057ac612e15e15eac982ab860823cbca9e9c8564c155d3304b827ca112a608af55cc739c1426585e88b0ac97e2bc2f48f126639aa3165e4b39a283a26246304bb85189d9571424489ca46302142ac93b159276ab8bba8a609de1462b69b97e1aa1225e82f4d5284c70ce93b354518718d555c19555d2316959c17527255a46bb86a85a9ca2f4ba92e65a1e0712d4608910da0af514ac9aa0a312e658728c155c3a4ab95e4687985148d304246116b591a6a9422f4cf01962bc5ed573048d33c5e89d8b1ad604db3a2856b514136468c588b2742bc45942ac8aba466a858c55cc1234d109d3250730c0c90abaf25e9d23ccc4bca2b66a8624b51a21922f4e9179354951571930ad9aaab92e0af1b6748c49aa9f87489f874aae4a8d533dcd047cdb17a17a284638757343448d134176738a71a931c1b67495e1873128f9364a9822661aa79839c973a439cc109997a3045a4999aa19e79a7e1ce504cb6151d))
(br 119
(br 116
(k 8 14 0x19e1265d92a32c19e7f8658de24c8d186274b10eb0eb1fe6587587f94f2b24ecdb2743fc6046f2b2618e50588aa1b6ac945254c10ab08d20e5785f8639562bd1d09d1b624cac9362b61422bd07112619aa1121761629d89313e2ac9502ae5da3a2ac7307f9762a89d89f09f1531bcbf15324c32cb13ac10f2ac7720e55c499360730c6308932bc9d32413a878bb0de5083793a2341bc951856f4564930a313ac09d61831bcff13b0c25786158310654c51a3a1850a128e39c9d4741b631c51a3a7fa662b66145650730cbd)
(br 146
(k 8 12 0xb123409a64871274324950668cf2c44e89560428c3483499a162bc8de80f65da7628c6599ace86585899ac08b231653cab86085d8d22453b0e71622f29da3a09519e609796040e74fcff0eb2bc55c234d1157354588c94ed9d1ac6044e8cd1570bcaae66851ccd18657aee05895e9f9fe0cf51c2c457a7e8e8688d4981304588c099a4d8af1a22ec618b106191666b160c5a3aab99d3243346a8c95e53b23c1aa18667a3a0693047591d604488146a399e18e91832c51a46588ab9332466181149d93748c2e93e3022e28e8c0a9e1869d9b61d633d790eb3024fc93334a1)
(k 9 16 0x668ab1864ec11613e5399a2ac55caf0bb93b5ac9b47c5dc5dc578cd3dc284c718205099a565cd0ac97a14266a921fe3ac2c461953334a0b3a13a2857911d13ac2aea1763342747584e92e0e24d97a11a578ba8bd2841bc619752c460aae65819aa2a3e1ee734c28c108e97a335750cd1fe5141c4334a2ad6bbb3a1b63ac6788798619a60aae6594627e2ac0c1674508955149b13f1821ee9199d2444e86097a235591232840a329d595dc5e4c2a9e514af1770a721eac86093a2f59d04dd23564a10c75dc5dd3b5ac5dd890bd5d42d2878a155cc30196bbb9a8f8578b117a0d48f1cd284bc8b58de8352d23055908b4ec15e6192313628c30ca75dd9d3346245ac50b821ce5cc4fd1f61423ec292a17abc8488c492a2f447d8518527e50b9a8e9aa1aa614668c297a02c936468cd13a1aa6149173433c634d11aa4a86885584e9866a86785793b0bd30cd50489862bc9d9a218d4ec9d07593a1d64a992358348bd3359d011657ab26a8ac93317a05791aac861559274d530c27451cc13ac0c333c8d19d355450329aa33c734194d530c2349d84599e48c4dc13446ab248c48c9d30d9d02e86197a27d9d39aba99a5084687f97a13a618739821862f4cf13b1362ae31c5793330cd509d3246042bd3b17552413e5d89d8269426186197a2bc64b3a1422f4c704ed2330c9b3348f0c31aa32406a4699a0eb15e3897a19a1d62ea2e26a99aac8674d5514a15e507058b9a12a09a66af23047043344aaf25e81d63fcbd12a274a30b132c17a29c518cb164cd182ce833cbd20e1ce55c5786da76514c104aa766a8d60cd2f40c1234cb0c31fe5e8244bd1261165799ace8ac97739c30c7585e8cd186ac861a8aab86085e9963166a8cd0bd5e417a3299d30d3b23d39)))
(br 175
(br 77
(k 9 16 0x4e48f0e749433d0713d0899aac287f8d56744f53908b14e2d45e8cf41c33c738ff0ff675257442d44e9d21963ac4ed071826da26614e70b11827590719e478a7873a7620e8988d9073ac6b0cf11341cb993b05e902684e73a433a9da3e23e468e530458c950c1274494469a21ce41cd50ce91f30432820e60afe5ad3d12a23ec297a1aa508d22361ce92867a0e19e41cd506a8b539c30d3b3a46151f14248b5223630446c46c838a162455c30cdb352254c17941b62c6678c90eb5e4953a432c7484eccb23619e36ce92f43524fcff26e12a27433c8d3ac9d98213a1d24a8c30713acc96743b430e3589f3a4b58b59821960bd5dccf0eb3043acc946c1d233d4927e83b0a1ce12a12a6099e2d52560446c305390bd1aa328638db19e39c39cd50d541c3a4c125420e5093918d3526a8ab9071aac5858d0718674a7a08f99639d7520e22641c5d4e735434e4b89f9ce41ce909fa3641c8f982c2843c44c619d21868d90704e902694508758c71c4394d5883a36469965e8469a21071ec8d83d99627c619921072342f467aee20e44c9f13718e41cc330411329c41cc355c9f91b2666ab3aac856430ce924a5f4e708f98219231ce906514b614cb0cb494ff11b17955c55ce93ad1d0eb05e9d69c8879965d46a8c11390cb19e2f2618ca52507075a1e09f43ccf15327613e89863a462466786388b30d0767432c41ccf4945d447cc108f4e46a92536ccd)
(br 63
(k 9 16 0x33a7f8cf050b3a738eb0488cd0af38c8f4e436c29c29c334af23ce306d94e7fa4a31d252ee624334335395fca489ca7a2eac283049d44c7f97a2bc274b110f3359d0db10f334246878ba9ce898a39d624a8e94227215e4e52321e6693923ab488e99e0ff48d7516918148d2519d0cd4e4eb30abc87f89e8af1fe33a66a1e0cf43d730cd4cc4f43fd4b48c21ebaa26b384ed2317519d304cd0cd54d1f32c38c564cf0bb99e32c2c4c9182758bb8bc99e2ce33d4f17e6182fd690cb5dc758c144c33d1d0578bb344344db19e18659c899967fa36153604508910b99d6ac84f8cf0cb48ca999a14e48c499fe0b509d2f4b385e9422ee6099689a0e0eb276579130bd0459964e84e9622846913b0ff1b69989d95e0712bce309f1b689b0218113e4685897a1ce182c096a6184a85e8c7226508614951133045095e073916658af2746145796a09f234c35644cc3047fa2638c38ccf04697a61a3a1622344e8a1244e9)
(k 9 14 0x2bc6386d98633cd516a292047a72d0b3a236355852f430432c6d89d9c644caf09516a12a6485a99d32c2bc4f8cb304eb2263aca70bd2bc2f49d1420bf1fe3ac9d15e608d20ed2d46885a9920cb29c578b530420e4e97a284c30a71a24f8af13a47cce97e28411ece85fa7a6145097a0952f4619852d4916a42841d64589108b18e2459d2f417a658db0c29966093a20e32cb509d49433c33caf0bd2fc284c70cf2d40f67f86d8cf3acc10eb3249560427418e7485ea720bf44cd50d097a5792a0bd684d498d4f419e7593d30419e5a90719216a7485e9960a70af2fcdb19630cd50db2e62e66789999615e8f982c28c318231c5389f1392bc46c912f41b644cc104f97a9c82bcbd0cf3051b2542f4304c30db1da27c2f4c332c9d09d99612209d43cc336c32d133559d5643246783249538c1d2678cb095304eb474107284578ff0539fe3349333c2ece70579fe39c39c6a8c128413e46c304bb0cf22c6749299a50a0e12533409748d07354728929ce5380bd3fd1b29c2444fa0e494609a26184785385e9d223c3a53933c29d07022ce933cc13ac1266192517a11e668e708ea3624a4888d99a6785e9d219e49433c33ce946caf38c1dcb513a618449d619e3acb10eb22660843d2323e3047595e2263fc83899982182759851a4624b48c110f14b3fc758aba76ce8618ff4943a4608ed615810b51824f441cbf96b614614d51a94e443c13a6197a2ec266739821aa304af10f3fc41c5e9d6ceab216939c758cf0bb24a7f8928ff304494564a3982c2a3a055d23674b5a1e3fc60811650b3a29c60a0e0458a741d9d4e420e4f8ff494cd32c8d)))
(br 189
(br 70
(k 9 15 0x6141ee51866a0e3cd9d0e349439c6751b12541c799a219e2b2c299d3544944e49296219d26c53843ce314e9299a2725e84d9593547924a2c42f4711834e4c489289299a4e45915930a6a9960b2674d15e416b3fc6189d8c341c304e734428e8d96b2ae0a79ee4d9822c63fc4da0e67833d1b38c29e7390f1ee136679aa3583342bccf3cc1e6186608e31ce4f87990f0c139cab079986679a21aa3cc2bccf29c4f93b156838e70ce99a5ad0f0ab9ce8e8cf03b50725c1aaac84b926878768932b2739860b5224588449762c62eccf09d14b27cc13fc51c879071fe57996b382ae41c7993667846c5199e3cc5d9a23026a44749db1214b3fd8519a0e5304af32c306608678c10f332ccd05d9a228239ccb28a52cff0f70cb179345070af3cd3b67413614e66b3a254254af065ab2c29aa8f83dc7387b9821824f8af32c28e2b2838f31c155cb599d3045899e23613e33c5d1826683acb19490ed53ccf196c4873a4a1861864885ac91b3a494cd18207230aa395e18541c608d499eac9aa50873820eac8932bcd51821d615e1fe3ada91a453c7fb021373fc38d4747424c8e96b1fe61822cb11862849104d8eb18628cbd15603897ad09bd2bc352389a513958cc1564cf067aae23aa38970f347c12e898c10459828e849986738608d2aee1827384e97951cff32ce9)
(k 9 13 0x2fe658ac9ce3cc55d231231a141c92a7633a3dca7b061e64ec8eb125fccb17e43c2bc41cbf2b25784997e7b9aa20e638eb0f320e4946a9ce30255c41c608608c33053d5648e97a05d6742eece982668459aa67942196382382c29aa3a233d750669d639c6a8cf6743552519a67a7a9c883b0a19e41c30a839aae29751ee55cf32361ce6a89d8cf192355076743fc758e74958b159159354675832724945a435492a0e9daf22c8494d10a34dc638f7057a466a8eb0919aa30d0711b0f72ae6084a8ac9632f507060a722c68391d4dc3dc9b891aae6a88d8d553ccf06a8f641ce71ac25c6a8a798e0e711b2555733c0ee3257730e12a494c70c739cff0cb12e3ac2f46498e1632f4cf43c31c1fe6393e39c6185e89533c2545e93b3243549d41ce91d12821d232c6a8c14ec274ff0cd51441c46c838cd1074eca2b3a28a4ecc10c13cc4d0bd1753346c4c90bd3a441cd51942965159d145276192ce9d22ee608ce9aa1aa1aace91b0d88da74841cff6243dc579e6a492a1ce17a67874a962966a9416151f))
(k 8 17 0x674588d106b13711f254c106d9824e8b504699e5885884a8e274b020bd2544dc3886d91f1d24a89d3040ca254cf1d25882f4eb10f26e8985e8e715ea793b2345e84496a2742d4711a230a4ecc123c1c4ce8ce9621233dc799074ed79068a762244ecb147c2d430cc10c28951c4bd16274b521a212a5a865962ca8aa0bb2341d6469821864e84e96208d1945a59d30a254bd0d51853043549506512a12ab197a748678d11123540ff2f44d3043fc618f71ce41c658c11aa4e86a8bd2c48f0db0c148c2f4344c104e9826d8d54ec23436c9d06593a5e8b112a7fa3e3481ce32c53ccf6042d352654a10cf16a19e0af44c9da0e2266d8e73541ce479a22d226e41d850678e24797a0ff2543453b0ff6151f0329aa509221b624a688c596a35433c8d8cb2f41aa9294213a3a4508ca05e99e3558b1633a4950bd0bd39c2f458cd547d850a116a26e4ecbd5e51d))))))))
(br 158
(br 161
(k 9 18 0xd896a30e7591b0494f523a5a88e8f52f6de8d89bd1ce75883b1ab187f8f505a99e33a3a46a8c139d1d0e73ad4b0cb0a135420e6a8b3b1e30eb9ad62ce39c3d50730c1e62bcc134476a8a0af9d6d48698f70b199e2c66596a3b4342b39a2a2817333c758db0b532d633fd1b0bb9ee1fe5dd6717757c16a635251da3ac1a28e96368461d3139c5dcef52c36c23ad89a115a304d10738eb1b116a67a3a0b533cf5494514ed55d7d0e51a21d620eb197a2eeab9bd2761961a25787b8e758c9d833cff27624a4e4c31aa488d217112a9282bc951c4cf15613933cbd2d419e5a88d13a0da17a5a8e2618458cb0cb2d4a91250af2d4ce99233a18651cbba360bba7e7f85a8469662a45dcaf3dc234ef0ab15e73a4a68812a67a4a5884e8488b16f4665b5068abe504b896b2eece9ad0f491a7058d354f51872d652c19261aae0e761ca08ab98656a623465ac30d871a2a2ad20ad28e8d8d32c60c133d5719d1aa1232bcad1827b87a8ff1771aa304af0a71ce3dc9b4fc196738eb1571ce29c7b9a216a16a659fe33a1ee6a8c116a284cf0f71692e25eccf22c4e4bd9630a720e33d1b0ef0c697a50aae61b460af4fc324679fe0bd34c4fd7b41c41c67ac615e33a5e9eeb58bb8694bd19283832d1b27e7f8e73b559)
(br 119
(k 9 18 0x2ae5144fc2c4648c113aab94b4946047593f4bc3053915723a2d2ac94b16f2d22d2b5a8a6a8678d50d556430c6aa8a838b78879812de5dc2f4e355ca59410ab12312a578ab9452b4564c125e688a28cf8b8a8a5a4d5182322604be99355d6b2720718d355c9cafa5c46658107a869a3a5dd571a56056917752d251830608c75ad592b6122c197724a9f8eb31a352c3abe0eb48d6f063cbbad292a961ea9c87a85dd931c6928719a2ab8718b5969345450689992923955730e2be346abade2de55cc3a8a2ae13a4ed5f1955650f1391814954b30d9d060b0217a2ae9d8ab8ff274690608d2758be93f157162928ab82c5251576756952c64c2753f354274bba727a8af86985f4c396b34d69186ab95b47415e2e25a4c32b40da61982345457048f05f59955cc29711492b220ea295f2964585fc5ed775142f4eb18161c5156f05e8ad182c095955c5c54b30c43d413a4324394d51574bc2ae4d8af30420e3a53f1aa55c55cc15ac1ca2f5695045a46489114b28a3a48d043c71244a597a25e0e2ab82f47141ca930d31)
(br 133
(k 9 15 0xb559c30eb39865a4c70cb16b31c1ea5a99e18e5acc358d2f17b031c8b3541e6578c733d6b1a60d363c63cd50cf1aa31cb558c564ad869ace2eeb19860d330c5acc761d070c38c39aa7a83058b33a3d581060b0e8e8bb8d56542b4ca8ca9aa305590d527c6a8af2d2638838c76c42bce904d98e608284af33cb5187322684bb8c6ad620e609070e333c2bca10d359d6b0e95dd811076546555930c08f58c5799e15e448ce8d89595f4b498268aae19e15e8385694911d2f4c70cf0a11622f4c705098e2f5073d447415a69a0e4bc2d27a94917b2d2ac89116955cd511d2b26094e3021ce55c26d6b51455c7996b47455cb19590c71c626267ad63a4af12f3d4b50f51a556431c578f35a4d14fc3042b49d9a218132a6586095a618ca8988618ca922acafe6a89d8305a11926182bce30c115a61861996355314bc2bc659410cb2824d9d2878de8caafa0d515a16a4ab2a16a29c4dcab99e31c61ad6ac8ca8c330e2aeb5a8a12a18604597a67ad661d693d539)
(br 175
(k 9 17 0x1a53fc2d62d5312b20d3354f541c1d63d5074bc0c739c6d9fe1b5031d9d5c5c104eb3ae28f89c16956935234ad08598679622e263838d712d5b1171644f54940b539c2d4eb4c46a8649d633c6d8e730c36c39da31a62623aa5399d61c30d6b0eb2d5130f53440a934cf549432c9288995a71ad20d31c67a87a90744c34c39d1319e8e83a4b51da75afa05ea0e9d8e318d182182cc94233a2b4ed0619825a86751334441c30c6d8cf1c6c6ad6acaae0d517a55cd8ad20ad5a5a11576642b492afa2c6e8830c92ade2e212f6c474afa4956317d635a90cc84d89798ed88a75f4ab819e8397a324658d19873041929795a0bd15a61836c6498660aae1b130c5388d355694c455c55ced5650f11d2623043057d17f16944c234aba1e6a8bb97d09f1a221ea08ceb463b57f32c23ad89712fa186c69d217d18f0c15f5694742fa7398d3d52552c3fc3b42cce70b53fda90ff07295a274182ce97a6185e9a32d4b5ab22b217a33aac986b487186b56915e664c699e32c1072d465ad25e8d53d539)
(br 105
(k 8 13 0x1132fc3a4eb1ea8d85f8af494226a2ad618223c749310c31da0955f52533d570759e651449489aae4e4c711b067a362ae929d6236b585f95715e79a7e1ea4fc56b623046a8b4a3a5f4c091e928634ad196355310f559c274e955c55cbd96929663c9f9772ce7993939c23ab58b88b1a969285ea7218b13131653a3a1aa152929eaab89284ed252d6608b595715749479a7e2aebb9367b811e578649eac58b59661812d6aba6209b18d27e7aad64e48b0a984c4e755ca761c524b89532ee2d6b787aace162ab85686056b55ca91572b22b2b39392f4c31810c91527aa4a50507)
(br 189
(k 9 14 0x1571c43a53710f2b43a4ab9ce12f24a73873a1e1667b9a20b51665787a8bb9311e6579ee28e3d4ac8598af44ce715725e14541cab95e4dc879866a852ce714b236a38c785ea5eab8515710af16b2cd591455a4ce857ace4c5071ce52cab9d61866856327634a2d5310af63caca1e0ab2bcf732c304ce8e90604b8986609da0f52625a8c36c430c31a57ab24c47aad616a23a2f4e908d97ace8d550439cab959159474a28f5344cf163296262ab8d88aba6259db116714b6c569163614cb0b32ce8d8e20c35dc605571b132a5aca09452966582ea0ece830cd114538c27644cb5b025148e872a626595a14523a688838d8aae618678f75ac0a7166759071ce44d813b4c10658b33ac6387b9a2163276599c6929521a23a5a30e76553f27232a878bf90f0929ea32cf717f346ac9315a45654513f20e46c6aa9211b5641eeac8f34fc1e632c768cf18683a8ab5897861d073043051b07b982b58b592f2361232d461a0e6a841c2ccd5525b124a1669c8498eb19e0cb2d4e70c31b133c31cb541ce958c1ce3453f19e4dc33c65874a628788d93f3cc3b430cce861a4a508619453a50756c2d633a182d29da2761dabb986192ca8619952d674865a4ac08638cb06096b1accf0eb12539c679421a2798e95f435433ccab16316768d2a6237e2d4b59d23455955c9b)
(k 8 13 0x638ab9b628a26ccb0c71ce1a26d9412bc4bc8d8c0aae6195a1632b6c09d6514ed16325e20e8d9862fa46cd11871a230d571575acc10b38c741c52c59c59a8a658b18b79632e228e52d692cc1967face8d8a2863ac6b58b48eb1452763d56755c15a30d570919866082f4cf41cb5a62d8830eccafa63455c46c3629daae619950db19e226ab8c72a652ced6041dac095331ab88a58838cb504ab8abad6b486c4c332a2d268a8ace861858caf0ad3fc7a9b615e6785a88e8db30436cc72841428e99517d3d433c2968e942c099619e21e6594b0932967583ac9311d36d570cf1a20cf59ccb18e36d6323d25)))))))
(br 162
(br 118
(k 8 12 0x30c36a26d5730430d2f0518c31366785d5b534456a0e11a194344a50da608304a50ca388b891a3022aee28ab868a0eba952da841cb50bc93632ccd1829c87987f99626ccb13e83827d0730c5f84d8cb31c7184d8b310730ce72b57b0c115a23e32c39cad5d42fd6b0bf19606d9368f95a0a92e2da8ad30557272698bb84daae3ac2d4e70e747c1592cc912b47f833cc106697630458cc326c3cc6786797639c618c12cc568618619ce2ea304cf0cf2ecd141d43)
(br 142
(k 9 16 0x52ae259cac8668689e6159344c16741a2468688a9304604b56c4344548372449962a46096a19aceaea3a41d4d51c47150c32c89122324588a50813a42d4c10599b15c48d06a8c34840b130d212359d1750cd1432ae52b3a34c3048d3443519d0d130455832c688b89666099d2345d45c4c12841827057106dae2449aa1712426a86d11a58833cc133a1de1822ae28c5787f982a18ef674d108b1867494a26830c53c3699e748ba99a32414aba88d3445d4a91944bc33c28cc91742863cc6896a1461561fe51a86648799a63882e239d4f42cbd8b510b5ac5ec23ebdae2688508eb15e39c2bc739b611f36c739a2a1826d5726611a6896b34cc117919d10b1deb49791c4d505885e4a522ca099e11f22cc90713541922a98e0a14cc6a54f3041c464837962304ab857ad6699d24a839c8108a1b442c684b48b330c39ad886d942408d099136a5e4a55c411f07555c9f1e66983a8609a661865857a163bc1a2aba3e1824cc31c779865087f93f50cdb0c13420c11d450ae26043043baea15b5d5790b35fc30c5e417461b42b38c10c355d9d045933186cead2739520811792a49099613f166a18c1171186ab96b34c2b2739791de6891a1ce6c40e750d4f6e4ac81ce68ab218623e2bc739a2d09b1060b62065a8655c50cef345a1372ba877ad2ce8658d36042ce5ad813726c438c698d1684ca83bcd116b28669aeada84b8e302bd211364b9aa08fb3aad85796668832c8f92e39c578b59432cc619a60d12bca55e4711c5187362548ef1a6b4873a662ae2856b1b13457d0c9ae656cd0b5a1692046884f8db0e75a4a9674ca8ad8cead2c880e4588e71b41b4a1069986388738c30c336ca960411ac08bebaa1825082a4a19fe2bc4d8a563c286b39662ce50c39d4f1675ac4fc31cc155d0b5c459ca38c098e39c5a43a4a50ef2feadb0e1662ce529692bc2bc2bca555c5a43a55b166698599693dd79704ad)
(br 102
(k 9 17 0x5dd497d43ea5dc8395abcb6229250429420e778e52b5796e411f394ad102285a117556425ea48d136242d7d0c11a6025cad1e4489ca8597d6040c09ca56b9a1b95f54965419e2bcab8f73cc30d070bc9a230c909de2422ea689491756c44bd7d1a1564b4a860c314a23e488999027292142d9d02fc599122045a85a52f050af2838295074cca0b3a2e841c77a920ef284588815e441cef28632a4489114aa4986504204b509119d0c352489345750b516236a674a50859662d2a19129c818650439569674891420bb2d2ceb2a63429250af26a85a4c3039344228b10d12946d46d305dd077a0e156a18f31490b2619410a48cb2ec5991634416b2cc7985d9122e8656c41a230c45921674c686a35a36aca8778e528230d9d19d1ea75579041c8b4858d4e419d2857919d5a4ac87a959634d5015eb58b893620c6583a2e2448b89a2da850c2ccbd8ef5a4d1674c12341e45f4890891842fa449022d40a131e55d7115714f142b88b8ad6345cd134344b8b6a60830581044a66304294d15f422c2c8d15a59d0c68f5033d6b2c46088d142e6ae20da12623479142bc9952d2674d506b46536a3d56908d73420420452af2d0822c81674ca840b1a9c8838b59ee1562045f96b29e55c5784b840aae41d1f0839165aca78d13dcd307910220ec68368f523c5c47a979284284185794844bcaba3e7783d8a7a5e116589490d167464c5f5771872a6634bea0ebc82bd490b13d450ae20b15f4cead2a1831a3c8a11671a63045acad94f73581079684d68da20e56cc68459a6408bb8ab96741c7353f5c45ac34d4f1674ccab8b55f50b2b5c10da9a2302e6850ae2242046ab2609693459d19d71434450ce6ae2675b10142e6ae25a44d18d2f27a99d355a5)
(br 86
(br 224
(k 9 18 0x11f1b4548cb99354c1b58f34220e5ac34c41c8120e204d318742c6d16b2a5672d27a869a9206d3a4a15e45e450c29ea1b1e2ee0d359d075e459d0b7543fc689330d32d6a4b260b5b42859420839a61b61741e912185b13d5711932925e4354a16542a4308448839027a8eaae20b89aaa1859d7164ca164442c9086dad61b6b48619952d6071504718db5a4a905118f204e28613459d10b1de1ea30cd309b1fe09342c599860c36c4a09eab888f9810893d430ca189b14334c3bca18839a67a8da16a34c815a40d51c569345ad0d10f709c9eab396b2cc36c6894a0d56e41527a9a6285070a520e38a304304d32a43a434d6b1ce2d6718db1b5810b3069a0e64c34c6d982295810609b638c6a9420d5224f55c58d0779ce2a42bc73a163a42a4408bd857a863bc7114a6880e726dbd22c26cf715e6582a4a18e7344344ef21660839cef0971cea1850d4f2d6859b615726c7a88394322c26ca1a6609b2c56b1a21a25acaf34d7d)
(br 56
(k 9 16 0x59c8f898bfa50c30eda869931186a08d15d46d5810d185ab2a186c38d15d5490d31672d67245adb1052acedc9596d41ce4d85793134c39483986295791b9354714d16340d534c344a98c350c6cca1b1628498aea0d31525e5e91074841b4d50c098639ce51a2c6b9a1aaa48ef18b39c5090f2ce61839d492d41ce72a820838ef5241d5432ced89d13426887382f9a259ccb14941c41d3b1b939cc3064ac65ac4e4a490756d0725e20eba8baab6196b5b724d86894a2f62a4a1879a9e15228672b725241a6395b95acaf0a916b354a15e40c71a630db95e47ab1a31a65423ecaa920c348434c61a923a252cd15e5591e91071ce31e092d09a21b5d51b9286728bd861a8665db5068b42f88f51751d55e4a1a62b4b7a14a13131ca49ce1ea64842ca11de50c29edea922929899639450c778dea92688345c50e71ca344324858ab936eab62bc88391f11f29e85853d0b324292a797939c5e49893e69afa0cb39c648504e75ec504459aa19225e3fcabaf6618ab8751792822f255dd12d20c747c0e4e70e32bc7b98b6857b34417c182558282bb8a0ab65a4459362bccb47c304a10a12d2294609867786a86a8ef4cca08988ef1ca2ea5acac860aae879862822bcab879a6673a160af1963dc798ff3442d2658b30d12bcd50ef30c344e750d9d)
(k 9 16 0x216d8baa193143685d55e436c619d5644644f55c437237261aea34665cbfb6217161c4bc838e764d79077b0e33630cd365549047c79102bc8bc8b528230d751b95a4e517914a194489a21922163bce310b10b2acd30a79795c42f253db9524e709b12268afa29239c6442057934414a688598bb196408c350c30c68868902324ef0738c91864cd4942c5e447cb313318622440a1672b3a20e4c43686d9b922434c6083d88936c3cb023d44c4931221a6368839121b6509861c8282499b61b634c9f17434c4c4db20429e20e9986596a73842cd332442ca1885a666d8738e317b3bc55cd30839ea2bd0b27c092b49a2be8bc8a78c150cba8a0ad66d85e4cb24c6f0658658bca0e409ce4581d4cb2d434c4bd4f2822d49f0d33241d43bc83a7611206f2d6839691d4f50750930931d50706f50ce71926181c8b48ea68b7a026ccb22c32c59a8273842d332866d8304db0f539c1963fc390e35ac6d8f22445a48930c31c719920725e415725d7f2bcb49a2ce9521773bc7387787f94f08b26c998b513321e1fcc339ccb0458a19ce5d87a94309f26c51caf32c3cc1e4e72cc32c578c78deab273a1616b2b25789f21e6184d8459862445a4af3bcd50ce95e12f24c0ce77833a1e39d9d30c5dd8d17b2865d9c633a2d20c31576050b674e5157634b89821075e45ace52b21ca40841c59af29083dd6b5241e64d94315e2926196b0b59527aae213939c8f8dca0e20e089484c32e27ab1a1e629250d331914e415e83986d69a61bd5c4bc8a931a67412e3588119d134b33448d)))
(k 8 16 0x4a8216378d89164a9920528b122c6992a7486797110b14f39cd48548b594f42c3425289b50dcd1cd184953041821c639d1342c548eb0e926cb502e99e2c42e2e68c08356d434c295712b24a982344182e68499592547a9aa1623046aa720b30cb22cd5099941354529762a41ce75854ad208b5a5332825acb1032ce51ce999820f75ac5e4a114a2a416b3fc5ac5095e3ac5a49b14abc96220e60854a826787f817b32cff5e42b2839aa9085896b2b2a48a518225e3bc28c2166095e2c40e27794aab84b9fe182739ca18222450952618558a517610730cb38f733d3f1ee3fc970fe28c489661ee5d8a550c5640ff13659ad2a19820c31822cd690390519862cc715e57b1772a4d16748d)))))
(br 186
(br 142
(k 9 15 0xc7152bc8ad16a658d51851a68d8778d36442bece8bb96725e57d2552c46cc899530a2d4a5ab624a19aa3aae1dea98c399d07a9c614ece8cd5ac1ce5696a1a6182738a90599ce1ceceabe2be674b395e1a6675574953f15f2ae1365a833c6757f344d48bf94e6153f0da96a9b82b4e708fb52674ab867a7e53a8614b33aaf83bd3755c57c6755750cc306999619663873a8646c2f468aae1de0a133d574dd7916917b1a67b8c70a30c155d3728654d6b56419acc86495214250cbd0a90e72f47798615217aa196a07f9ceaf873a5e2be625570ad2a41a91c4bd0f515a5496a0458e238cbd12f2ae57cc30ad0ad30ca96c41c63ac5187f98634cbd05e986355ad0c361432439cc32a4312354bd1525ab0ea5817a63ad21aa3d438cad2d430a6086995a0c961cd50ef1a638d6b157654a74fd310599aa09f4945a4e712533d5f0ab19e36a6aac617a0812b4c71aa274e91e615a3322a4668d50a91025ebfa17a1e65ecad18f1feaf8d5048ace3fd43674344ce8ce95262d250cb9a605a9ceb3a861ee3fc2a5676241965c4b51a22f47484495a3555f6d41962d232c30c698fe7395a0bb14757ccb2f41ceaf8db3558552c51c36a5a86595a334ff1472f42f4f746d41)
(br 118
(k 9 17 0x25e48420e6158943c30a83ac63126755708f8b30c2285890c71b65295a0899ce3fccb0cf14b32c690759966686794a12f3ac7f9462b437aa5863aae7998a22606195a3244eb02ab8cd1e66986a433c8399a30d7711f20eb18ff50c2445681e641c32d855257b26e4d8614d36943fd1f18e39a4857717755d471861420e21e52139c47d530ab9ce47d4b0798e755d370f30cf3fc758759ce9f98a18a15a2944fb6a0cb52c66d3f67420e4f852ccb39d851375dc55c568c120e32cc357c4fc838758bd94a24455c6757354ccd99e1e62ae839861d673846d9b0b30b5142244a599e14b2f4eb5dc73867a7e7fa86ac83a89d17a24ab18236a195f17ace865a4a0f3292408409961a4c533411359c2b4bd6f4286739b558c915041fe2a6a18bbabe0ff50d5967417a26ceb10714e2f5595cc2b25e8ff2b433c564146d49793acbd19a62831ceb0518cd58c3145e9d6838a1866abe7f8a1907564cb0c50bda0e33a87ab209b14e1025e98a23c5a85e982758ad865abe50cff39d39)
(br 102
(br 98
(k 8 15 0x68498a8209a929022625e5696b411407b24c4504555c33cf5244608b58452d258833d312844e4658ad09f1741e68f8a10ad20e7a82ad4112e2624f99613133d5714c504a0a7e4e48d90733c4dca394165433d5309fb3a41d6922c294b48ab99e92902cc84fd951570a76756b14b30c1ea408a12d455d250568b1674734815057108b14e25e7591b0eb21e3fc4f99621e3bcc30ef34c31cf311b1463cc2043cc5d2d43cc6c51b03f9e65aad61023cd790408d2a099ea487f8114690f31823a8ad08f0b327e7985995a27e839024f83cc3d88f20434847c752b4ab049949244c30839861867f84789f3cc244524810f31a4c7294d1)
(br 210
(k 7 13 0x838ce9cd4dcbcab258c3455b2be2b22d28391e166798c13441d6838f31cd354b515b61c50c2d58b0d539aa48acb3a20e7a8c599d5a56b4fc1963550f50419eb59632860cf2f230d4328eac95f1491866982f55f5051b1470bca82af8afa8692850c9898614a2fa53b6a1432926193173450c6d531292734b51cd0f539a61af2292182e69a213730c5c5431772924c5b130e077a9261ad62d6565791432b25c450d491494c44c57929d9d17149557)
(br 42
(k 8 14 0x6186193a294458b51712922f4cc8815e420444a822b25aca9a9227e5057122c18e458a09123085057113a1415c48907f8db50c1aa449dea484e97a5383bd4914a10f2aeb89492742eea491211e164528b1083184bd30d9d13f1434e413a53aae18642d0f1940af136ce89f20457c778c322414941c2ccf30448b647830d4311e60b3a529a21076f4a082c949274186186aba92448504692f44e4a090212e27c524892d426c448c302d9124f8b5344f5011e77b3a1eaee9021020b31eacead26882be55dd539a7459d5c525)
(k 9 16 0x979d61a2798c30acaf267833d6350459c524d111f50467855d1f54c55cc334c5e478478579362344345416744e44c49cb3a565b517725ebeabe0c3564a5834461aaea494114b4c45dc9294125e9f85e9794e4ef13f2ae2ae834b497d1496b4f08a099d1b16b45ad7d6644945059d1a2d0aee1865f4b58494cf0c130c55aee5043dd2f58c2ee688dead630c785cd1a15e55950c32aad93f17754c988b78538bd9a22d460a7e5e559068a7eb184fd6350450cbcaae8588792325e33c33cc312f19e75830d492b28386d5a3139196bc8608ad1962859d24a17a345071b50bd674bc8bc9ca204689250d10ad2054126d5f1f116b282cc85394168420579179344f524a294688b515a2ae5082c833cf71fe2e8508f52622292207b11e2687f95a4086e19e27e4b95707a95733c6d9ee0653fc7594ed18458b5186157524a111219e408d141d43018683a92448610a5344344c117a0635dc22418549294ad137065112a488b0f529cbc92528416cc783d9ea2f4910bc8f654c92856a82409de10218229c931562f45242aca09025682d8f510228229c9319e1a25e8d524a48883848aae619a633a33a6889b8cea86b5995199143295cd0a994223640af20b597ae68d130461cce9950d136a2eea596636a52d8b0cead6a18344b3286665250a190255d795a4102bb96b14e61c41cc316a0d26d430d9d0cc9029296617a226b9840b1e3d5794e41de3fc8116613ae68568d11122742d24097ace84e8205692b5795042965e4b594210750cb50c32245ac32cb520432d414c45ec9f87f177186ab84086d89f14a568c591f2624485393a16b30c13a61aae52c459427782626594320e4081b6a19024c4ad0ad2c422ca114a0ba344619124d86588907f2b42249d34d49075dd))))
(br 94
(br 160
(k 7 11 0x2a615362c911cd09796721e61b7ab1841c67436d8557c41d671672c654dbd24513069ace19e41c77a7219d4e55f051dbd67c6758b5a441ca49791937356311352cf50658ba63434252cf50ce90f23c351cd31491083b9219d725471c619687b62ee832c778e2d0834d071d22a8d698a408ad0b3a0e58c2ce1c4349964bd4b2a531)
(br 181
(k 8 15 0x14a14630dcd1070a143d130a567432c69861922508c48c543c19e629436a4ff0314a18d267867986c5890867a1ebb8314ff065a1e61ac6de858cc30639fe36c678c49864d8ef1a6c0856cbb94661428c9f91b6f43bc7b8c754c27e34d0725e3dc8b0698c5485936f434d7d13f2945f55733cf518f0b1b9ad48bb87b8ef54c3bd5b2be1436f5673d53909f94719d38cbe9ea3fd691372ae1a629c21ede98e4dc26eceaaecd83bd3718a6a862867b9a15e6a86ab3a9f8c2843cef18ae6a720a327277877a7e31421ee68196e4af63bdbd52469aee21e4e4628d354c3fc34d0707faee7b87b9070e35dd3f50d591891c61b61166786385194e858ef18a87887ac613642c1826794e34c19e638e31a645a7e2cea187793f51d31)
(br 195
(k 8 15 0x608a109b3a42be479c607a91e11e989c626c7599209b4c4d515327220ea994929651cc715339d131493fc62d691532d2758a595b28651c9f9694c48b0b4a4641d5328e52c51d5715318aa49ea1b64e47f94a1dec086294910755d1311b2867583554b15f4fc4fd690ef09338c38ce731aaba625386a55f0c4aa68986a55b2a6bb841d6708b1a438ca53d456c48d4b23643d4910f14a38d570839392ae7a98b0f55dd690ff25e3bc52c73a860e355d490c543d3130c41c41cf50ef2947f833aa193f3d450d775a4d1)
(k 9 17 0x1310b3b0a3d43d59d12f0af8e25a8269820e23087384d89143cad07f194314690e32ce54a62a5843c7f98358c6a42ae91a1ebb96f52413631477a9250d530a4852d693fc89b7a6a433ab49ea6886f4c59ea14a8985298308394ac4ac60eb216388838c334d8115330a2961de87b7a0af6f4d518510f6f4c31572be1cea58ab94b1c58d0c2b1a186186a18618cf48d8d55c8394a0c332c879430c32a6a5b7a3f86998532e4f9472a630d230ff50c43d0714a55819664d4b21e355bd56c4dcab843cc326e7795f0ab98634207139c6383552355dd157c31cab98aa58758d0aae2ae90a86ceab228638a7aad22b221e284ceaae21eb18c7a8e20e35473a861ce0ba14e14e5484d8c322c5a8e2204cb0a728e55ca3286071152204e718621e678e34bc06130c710712d4d552d310af8624a56a4ff07aaa6c58c795b10b54d130de8f56a431ca558d395e4294294eb0d360454c6a9430a552d5910723e4bcf506592f52c839434c42727a9811fe2ae898ce96905088b6ccd4abe50d31073a962966a953073a42a18ceaaeac94e0a18e228650a623fcac80e6659022922c655d311c432c529360eb1c559131245b5075a9217758d312a65644c55f61410b2be479c639c11e3894332c57c32c97a86679ea5a8de8a1865aeeac86f53f296b483898220e305130a49fe564a50c78a1aa6de97d081564d0841c779463dc28cdb29452cab93f5a4f534412f3d539292284624af9a10ef1ce22d4b4c42be838afa6e0cb20e3fc6798a296af855d071fea18639de50ab214318d1377354b5645dca592f2dea496314925e41d1b0c593a294588c68d20cae6891091315396a44bc4c4a5abe296779c614b58c246628ef54c33a98abe15f2ee58d3155d0f30da3))))
(br 78
(k 8 13 0xc52c69f83ad2552c615470d50d3196b59250e72d422cb392530cf50f55e46747a83259d4946454765439cc9614d51ca33a62a6e1ce41d431cd10b4dc3146aa7e142654c329c1ce32c6ab9a3e2635852d4634408af8c5286ce850d9d48472af21b614e2bcd5087aae50cc32a626e728ce8674af30a6aa7eb5ab22261a61aa3155919d30caf19d19d2c6618628d344c36cff39c35233aca9fe072ab2ce9862965e4b595344ccb0810539ce628c30e7186167484a73545a9ea9c8658578aba26738eb0eb3246a8cb56c758324ff56434d1316a18a7a8a55e4394698d51b6b586998a899967388993e15a6d88999211b2aece8e6ab26a8a50db3fc18a658d31b67594e14e4dc7390714b2de14b314eb14318a8d841d59142ab8b58ef2161d662a1ece834d071d639c7f8ef0d346c87b5a61a920a93fc394614d518a488629d606958cf8979163524366a9b3aca8698c317108b2046998a296658d53d541)
(br 152
(k 8 14 0x2be1021a6459aa4bc798ff08129cc75e4af922b39ce3cc718db0c53fd410ff1ce618408e717d1c6a496a1aa2acd313eb48c709f314e71c636c6aa8213e1a6738489aa1aa638db1c653839d492d53f05ab0e30c34d410d30e7186354715e462469a7e728314314c31792054b062902a086186a8c357c1c541394394314e71c616326cbd8b198a658659b60e2314c906dad661a92878618619a650c354618728c357c395436755706993e2b60b561cbc8c71795a46754152c2fa5aac673814ebca966d83d438d9d29c0ea5393eab82d54b32425e3fd4b30ca9)
(k 9 15 0x52443c50b7a18e29255caf14939d95189216c08ab8c715e528529b92e2316314a705cd0b1ce3f868ae2e68344c509142d9d081246a590f0a76f5490d50459aacea4210272820ee8b26326528408a5684d15e4324738d513e5a824c29cdb1ec3bc6d98d06d8e648c65b3a27e7988799d3250b0bcb7a1691c43ab3a6aad62864dc27283ade0e342c2850755c1ca41d9d57c5ec4856f1421c6ab94b3bc1429b89bb2a142216cea920e2bca1e083a92879ce61ab22822b630e52a920e750c33a688a552ca3848a722c6a085e4a50879cab5963525bd0738674e74fd5b17b27e2d63150f2c6a485251b51d950489a236c345dd13e10f5e4ca9ce0ef27c21e659ce31c6486095f2866d8e21a2336be89f1ce6282854b2862be87986ac83956b063a964fcef15257d813fc1ca9c8688c5216a48524af0c52ce65838a1e2c6524e714955c5245250b1a2314a56541e434c7107142c50b0210f524628a094b16b524af2ae186c08638619a63547714b0a995b43d490d521eb4840a7255ce70c52849110726e3fc0c139d4b57c314a497b071aae35ea4a16ca8af8bda9215e9cad6aca260a3943143634d688a44824521144242488ba1842ae22925296be9526f4d68c3a42152ce8e214222c26ece890b9a4fd6b08133aca8c6af210b38cb556424a31da10c21560e31ceee873b5a638ee9b61462d4bc996408388f8838b1a6985e4cb20585044b121b6186698e2908908d508139cc54e433a33aa5b0a122112658c7057ce71a69f902d69715041aa459930d3312598deb160f2bc87189f90722d430ef0ef64c7398a0e7316538a18e72d57d524f5)))))))
(br 190
(br 156
(k 9 14 0x1fe2bc2f4eb0ff24415e6794a2760ef675770b11335dcff3343acc39ce15e3fc2f45299e3341d62bcc51a60cd5e4cf41c182929eeb1836c678c529413633a8995a2d42fecc98a18e52b2a1332f412a5299517a769d6076b9a2f25a89a6d45dc4845e94e2be25e4d9dace8ad0b5858af2cc8409da6299aab8335570609da14e4cd0f1e579266f29cd334de82d49999ad4aee58c2c62f2b3a8618e33c668bc99639d5f1693bcff1790de8c724459da939c698ff44d4b0d499514a55c654654a5754950ad0ad2c60ad5a4c50cf59ce706a5a51de4e996c28578cb27639c39cad394668b1867aae0bbb9a488d88679220c5244e7615bd1851bd5e4a50c50b189139d8509115e678614693045bc39d633ac19ec78c5295a9011e67902e699a5ea9e2ee39c638674ad16a314314ce99aca83dd8f34a55c55c3dd8f6fc694ab83cccf63d770e50972b4614bd0e5304e7069b0a30a608cf42d4f07f8d309f57c3bcdb2f43cd570d31b6858628568c53343149b1d66581b46086296a2b42b4629a52f65ea262867f9ce9985983046393e3fc166bb99e41d5f1071771967fa8618250ce71a620e2f4c53b559)
(br 164
(k 9 15 0xd15ec5ed6b062b7ab7883834d075ad3314f2864bd4b1ab1ea654c0aae06d604604a50aba46a785a89d1caac85a9993d434c5aa621315bcc08b7ab229e30aacaf62dea58f4ae2de8ad97113b66439c2c45999a62855ce756410b2cc55cc5664e49ea3321ce56cb5a6698847cd7a5e39d8115908d96b2cc236d7b7a2d68fb02242dc9311c44ccab82d5bd0dac08c0a9e3024ec4bd4f33457c99a62e0bda568d49c13c25644c5315e4a72b4ad3351b2aeb58569ca4cc2b49d1dacc89989895a484b89e90ad705d50ad0ad485c915f26215a77872a160c90e246ca710b4cc57ced295810529812f5a56743c26956f29620ec38c3a3614b4c48d8f566441c8db022de19e57d1b53c18a4bc65b7a6043b4688eb2763d5210c72f2344629070b529e274cb30e87834d0719699869ca798725c33cc0a0e8dab61bd64c43c34469a0e20e7fa661c160461cc0b523021fec3b7a1eabb87ba76908688c51a617b3fccf0d36051b5ac0bf18ec094a069a16c09a544c31ec084eb4a7584e9c13aa16acc9eaabb122262b2a58bf8dc8315bd7059306f4c756d890c511343c69adea781362bd311892bec0a962445296a0bd92e12ec0a9e2b65acca98161c25c628cb2d483a360a51e10e75e55932ad28e68a50a52d58155ce9)
(br 172
(k 8 13 0xbc84e90b23a7985a89d17a6f54320e1de17955c9f0d31a26289893342c1c51d1cd15f46c39c8e90b30a1c8998714c4615dd7b42364ccc6869b325a4390b4b8a6f47118aa195a29617750c9d8a1a96286ab9a20c59de8391b06d9fe274e717a838739de2ee7ba861436d5574cc34a6657710739c46c6294b27cab9da31e0ff57c62a361fea5867a36c796950c9d8e6b021331d62bd4339c1c50a9a518aaba9e608395570242df8bba36b49a2a18a19da1a35a4af85dd5f32e7685a45a5771ce3dcd1346a197952c55c3fc664e750c8d8f702759950cc1143395336742f68d9430609ce5e54b2ae0deaf2a591616aca850cc69a546c63418233caf19334ce719331d4b0cf1ca34c78472b4a30557060aae6458153ce9)
(br 180
(br 165
(k 8 14 0xa19ee39c50c63db11e615a36a52879943334a18f3334bb891674ff2c63628986754319d46c1fe8db127a9a218a0d1624f50691ead8839cc53041c48f9a68e8449ea17a3447a94a37a25e3ccf73343d434d1d39cad052b8a0bd304cd18117a11f314cd1bd11b604ad6c4294b187996315ac0b120ad1eea186da367ab6a16339c3d54307395a79a621ee2ce2cec484d9ee8d8659e631e3122b4608c54bce76154f0e714f34c6286048e8448ad3d4e709b1a67b8ef55c39d434cc50c2beea9c54bc4c4a50c50f325e5699a0ad236d89ea17718a6699f0cd4c59d5e424475832c698c70c492a7395a33cf514f1ea55ca50a9382c082bcdb1963ac32d892f657c2b42d49b182738275c115762cd347525)
(k 9 15 0x1871ce1a2839250c51b15e4738ca8bc94a3d43dc2a86998a33a6099a688c48c4b6a704345795ac36c688719ce3163bc2b4689ce698c54955707b9775ac3dc7388e8758ff14ac783ace760432c638649de34cf54953308598211d2a44d95a314314474ad19a15a7a9a61367395a6d8f51a2c4871a5e1a67983047999a39cc561c3d46699619a79b620e734cad072b023d5890b394a21623cb3b023ca62982da8698d11b633c4bc39c4f8cf34c8f0d359c654c549415a668475c17142b4f55e5570d116333cb397a304648d112f32c6795219e63c7a9670cf47d7b0eb19e3d46dabe12f3ac6798a34d1b53c1eaab88e8f55e41a6e095f46c1a29985e9a611d32d6b1e61de978bcaae0f523a17a69b0a0da3d5b52f28d84e8de99509d3d5b11bd32a8d98a388ab8458d12ae778ababe23a55cd30ef0f55acbf8f32ae998458899a61ce34d573146146999711f162af88e8f511d34c52b821a262a36568c2877b265fcb58c091d0b157c2f4d346c4c46698a32e31557305471b118a49458c1b6a7a3e1a29d92511b6743bc53ccf0e31b656aae5286298913315a675e5157494910b1a66314ce8bc8a7b366fc67460a1618219ed88588c92b57755ccd0d5b82216c3868b120e22546681363897ae0b621a622c41c778db4cc738b52b438a254ad5e436c32ce71a6324688cf4941ee3348d8a53449288b674f50d597a2b4ce8cb4c543))
(k 0 0 0x0)))))
(br 142
(br 160
(k 8 14 0xf70bd2d2779aa3cc2fc779d20bf1de6a8a31d2b98b3874abe7387385ad8551c51cb39ee6582a4af86d96947c50cc49fe0a95a4c49eece85dd7f0b49cea78b8a3e2d27f95f634494f71a659c34d4735439c6f4b131a748bf874b125e8929523321ce34c5791f6f4ad6154b06a9ea52c34c2c4cf17a1b66ab0ab78a187b9aa34a7485acd51793a58d24ab187a8e71256c46945ab121e6ce89295a162748b58779b66a8748799471473bc1226989b36cd51520cf1b6748afb625e859cafb3209b3541eaad9a62f5bd2b5850669de15a19a35456b3a7987b8f333ab58779a51a53d4578355a539c39c36cd50f52c5850b10b133c638b899acea4ab4a7e1470db15b63ccf1eec2851c2c67faee2f27bb1e5789f833cff57c7bb3a1fe3dc1635dcff09b3dccf5cc1b62d2a399e30a2eeb895b0b55a4152d2ac67f82a58914f5ecf732d1b)
(br 172
(k 9 15 0x46cde834cf301ee69ad62849d30434cafa36e286a4bc8bc91f1b4ea84ead238817a4d8a715e4884886927429cc1154d50778e74cc5ec8d8234e71de9997f1865e4b5b7a1a629e32699af6ea9d20bd1a21a2ab82d4e697933cc288f9665a4d51c4095734da9851c42d64a9cd234c108d85e4bd55cc32d61822ae5e85e8234d330434d4b18e4a867a36296c2a9e0bd18273860aae17a5f8699de31d333a58d1cd0a7a8e3cc2e2a7aae17b53c5ea8623655cd12d660864d331850f523eb5a7e2d25c49897955c51c9fa3617b2c655ce71573bc2bc344509ce29d3f0a116a244cf50cd509f96b2ae5e4350ef0bd39c5f8c714f46c18e5e94f2d69f86386397153c294509860fe5c57955c4d019ebda9ec996b614e96944dc6647b93755c4cc4ccd515a9f8d1844cc11de3acc368d572f21869996b2361a25ad3f57c4cc30a2e2254c14cc5799919918255d6f4dc55c304568e90569ce79a661d21426a86898219a5685694eb5a7e858b88cf8abb4a1774fd210af634634bb9bd52cd117714eb582f452b4abc8ab853a7e1a22b4e70739fe12acc8a73053350d9d)
(k 9 19 0x2d4568cc9aa634635bd35a031d6b354f5182e084a8254d562416a4a9712b4c6b220ad12a635c518d355790c917a29e60829c389790c922429c913548d898b127ab4a0bd4bcc48368698cb1ce4e95a0c499e62c71b1e8d8cb53c5889f99254c1b44bcbd12f6254b034d3f3cc1a69fa3618646d4b2b44bc57c2f4d313a2a51b0d32d6274ad51db10a59e6266c989f9336240c333c6d8d323c3dcb32ce8d8a38d35acc113f2ce29e5acef25e33c34c4cc6997a2bc5ac9b3dc28ea79ce6ab0a11b1e69986a95b0af38d6b2a62660cd4ccef0eb0cd6543cc5acd50bd19a2b4db4cd3f0ef30d5702bcef0db39cc32d69d8c49b10e72ae9987f93357d4b6740699ce1a647854996152b3a9e9983fcb391b53d5f14f56c9d865475b2e18d39cd304e82a5c1332c6af2332634e0b16778c587b8698a90a930cef4eda5012a579de3dd3b6755718b18b0e71926993a2e2668b32ce19e57c57c4e8d539c59caf95ec2833d8515e39c0ad39d8556dbd15f0c139c3d4304e762c1ee31cb32a43824d8a755c2fc7b8af0ef1a61a6c5aae1aa7a91ed2873829c639c639d5f1521523bd576753f0ab99e2bc136c28c48cf2a4614d33dc2bc7a98e1d65ec7b9892bece8af83058f1aac299d39d4b49569)))
(br 146
(br 160
(k 8 13 0x27456b2a0ceb32408678ad16a2c46648d6b41ee9d8da6686683684099a15a5a8b16b4162a5b3a7a81026799a19a75b1a35a1cd69434a7a89fae6d699a07f9a556d3f6742ee674b9a36c6ae206a91a1a2634ad6541890e73ac7fab6ca89f87b846a7e6a8b13d59d09db822e2345d507058d205c50d16f42f26589d8f54fda505789a2a8690b31744fc59902122629a21a23dc8d0bba96cc87593a15f4fd71674cd5a42b44fc39c6185d9b632c28e4fdbd34cad06791a588b53d40b13fd9d0738f7354758db3d439cd327453c75b1a3b585)
(k 9 18 0x67433a6355709d3fca996365432a629d61fe3ac3dd3b2946541fe46b5a09a6b4810ad95f1771de629572059d16266831c66b5a6742358d18d08388d2ac4f85599e669020813349d12a1de15a739aa18631ca50c719a5a9ea0d353c65868a76152c08296548ef312c29ea3023d43449139c3bc73855ca514b60450c12a5aa967a99e276698489aa0d3604c107a4bb3421522edb90e72d4599ea1fe5299534455c1de52b2a1a62bc30c2a4af52d810c08d3104344a54ec0ff39d4f2766049102ae779c661830ca918e6d8468638e257cd515708f0e750c8918e2cc54d0734cf52b46047a8de8738db20e3dcf5191244d507395f20e7a94b05c4c33d5571d60f53dd6314b604a79a64eb1a0eb294344ad9fe05da7e19e2ccf709139c4fcad9fe688a504599e1526198d2c4f50ff09332c6093b6043546283fcaba7e68b2a0db29432c648cca762a5bd0c52a64ec3d23153b55d950eb6041ce36d3f2867f8a58a59430db4fc2bc589de2967b9aa2a4f52759d09fb1e34a34ab88ab93b3046d1711a42c4590691ea6889d850cf709191e5789d55c817058d06946957755ddd1eacc84ecb88b8a86286ccb1a09dabe50d8d345d50c78ab8814ec2c4f57044ed79081694c0b8a3321993d4e282f2b597755c3bd4b6e42c6ab8f55c45c581635b50a19a229e705a51432964ed996f41de18b7753f6643d49d957344695716540c728614abbabe2862ee62aae266a9ae21e50f29f50af7754b0c555d990a195ee0aee2961d6abb162be7f82bcef27e0b13bc4bd772ce41dc10b13dd3b20411a31e4fca18af943294af0c318a50d575dc4fc3bd4b2867a813e838f755d3b3459d33569))
(br 198
(br 172
(br 56
(k 9 14 0xc319d0a595ec28e6861b0a30ace93a05993a53833cb313a45933254d506d06d39c578a108a0da528d507791a0e699e1848d53c35434c8d4cc953046146a96a36a18246c7bb3a68850dd504fa62fe8eab6a1a6bc8af1e66d8839a61a68d8599674e58505fd4b266c29aa30a408354ef0c32cc30cbf0d531c2be638bf1866d8a78c30c34ec30cf534d210b32867542bc8fb6a3a2bc9a2055d433bc2bd1f1ee6886898e26631c42cd11866d81eeab9a27384cca5b7a05a15edea42614b49aace95a2861a630c55cc719d344ad0d316333c738ce8da95a689820d3255393b446ca5831d4b3a43dca79aa1aa9d8c2a720988c17155714f2ce6153915735433d1b1391394cd0734c29e5e5570d11aa2764c5575ac186aba0e186186aba9621e55c619d21a653cb5a722ae186bd861ade13930c69ad6999de1a93a26a830c57a9658c999d21d21370eb4ecc1266342d5b3aab87694f46c36a9b9852f28387a8769a36753957c16a7a883963734778af19e3dd7b2d259dfd0739d241c6aaf210707f3ddc52b438a33d074c415a909a90779862bce909095e3dce8b8ada88f89d8bc96b2bc22ccf3dc77829cf739d9d50cbd)
(br 210
(k 7 13 0x46c255c530a2360ed2d634557304304304bc8688ed5c55750d9d0971deab9712ee5e45e47a98f5ad370b4ad612a8384a8c155d3b08d23620e998b8aae5dc6d4f2ad2a189bb0a26e2f24ed5715750c1ee839852ee5a533674d5033c8d17aab8aba360bd1820e5234c316aab84ea662aeb1a6e1a62ee8d88fac61822745e8469862d55750ce90d513a3225dcb5840b523425ddcd16b614bd18517a608bd85ad85644b50c13b539)
(k 9 14 0x1cd7143aa61414320469aa62f668b8a1c8c2931304ad03dd070c32668d97a3b441c2eea1a362e8186ab94b236af873977186a188d8a5883a361027ba8668868a16568bb8296c0abe768af9434cc3456909b9333bc858afa86b5982ce84a957061495184bd0b31532f65dcbd204488614bd2842844a8c28a197ab59820cf22c9985e98652818e4a8c22844884d97a5a8998c11a64e9d217a2863a56b0b53227943d5cd05eb22794ad5dc14a275776742b45a9a95ec5dc244b333a3a45286993a3045ab0a9c83bd5715739c48c738f723e698ab9a21a22f434cc341c39ca581eeb3a66b58bd873a668398217b34457c6d483a8660847cc134d1b14f30a29e2d6c28c21435adcd04d15a5a8b4b2a17a28441cc14cc2d22c9a26a89b93313726652cd50b596f4dc9da0e0c3304304d115a1866aaae13b0f530475a6e61aae2ae3463b4c152c5e51b266af83450f179276ab8619071ce99a161ee0f53451b0bc9863b419ec79a2ab829cef076aee7f8e70ff2f229cf752c57c7387798f41c186bb9fe3dd3350d9d0608e734c2ccd514b0608a515eab91b53ccf0a19fe0cf42d371de26e58c99a0e2c6739861aa38cb53a41ea758758f52cc6a8f706a52330c23c5399d334334c13bc55c7549098553c3345a9ea1cd5acbd1da6782b45984894e2d4609aa30ce7185107166568735b336a668568f50f53342b5852ac33c8392a167166c28568b594f614b7b9a29e4a97a36a1cec29823b4d34e48d)))
(br 160
(k 7 12 0xcf1395bc47cb7a3652c65466ae21136141dec29d62de98889ae20ef50c9891f33553023c56af23543423ad1b674cd20e24433a2b51b20e3a46ab0aaf8b8817a2a5315e58958c1aae08568690912f5e50afa265dc2f42bccd7942be66a76ce84e84ec6191ace8d51b516b6154f4e420e9db3a354bd13933a668ce8cd13b2f4ad6f46246a8ad6543725684bd8918941cbd03ccd3286568b5152e2852cbd14b2b59d4c569)
(br 180
(br 161
(k 8 16 0x15a4e4c49d50bd1a217a345892721b6344c12945dc4cc688a52f27f93b674724c489cb82348bc83dd531ce14a382c4a3ea78739d658c3ac7b834d4f4e4b1a76de87945aa725e44e5b50bd1335dc2ae41cc34ec55cbb9a22967fb3a14f0ef4edc12f22ae5dd9d3546743bc838a7a3e4bc4ccff2eee095a6689c85acef1fe354738db2b4e286a838b8a6e4bd0c397a16ab8b1211a66861cbd14f0e330c61c185c52d6698cd1ce568274ab91b30c5ad330cf22c689aa2bcdb1a617a468cf13a15a6a8a519a19e5aa7219e1b6152698cf1ab028469a2c4b823824e5790184a511a688468c361cbc867ad62ee998b796730e45b3a7a84bc4ccab907674bd12f2d42f455ccf6241ce3fd3316355cce9822f2304cd0b51fe0d330d072b531)
(k 9 14 0x19a8985e5e55dc254254ad0b3b3e5e42958b2f433cb53d4ca8bc9910e095a19ace8c131268815a87abe21e85826cd51a234285a0e1b6738d30b5ba608f1aa4eb4629468cc13bcc34ec3bc5a8d34c41eae083d5c12b457cc7aae64cd525eb3859db538217a668978af2765298247c1a656a622623ca1a630cad55c31cab8f74bc42cf31671a68d8f28ad37a3d4ca9aae2855c8d9ea19338d670dc99359c2f452b821aa2aeb39eada864d2f1e68f86d85e8ea95a394e0aae4bc79a62c48529b51ea1a16458b06914a0b5224569ea0b52743294a388d33d4bd04516a6687a95a47b820f51eeb5b0a067a165284699a3d42b466b82bc8529bd1c133436caf9eab3a72a7819a569c511b20e07141c704d5714f51853043167a8bb99a0c136c66b02cea660e0b8a1a63bcad1821de3459d55c55c859e631e83a761874ec7947a85691f53dc16242b47a8ca8cd1eabc9e50cd6743d58519d30a2b42744ecab94af283bc6995a19e468cd13a0d32b4678cd22433cb53d5c14e40d341d6b1e619e2c667470589182548838669827781c4a718262448cc334d574c5530ad0d10d118656b122ae608c4a5e15718616a638569ce1826d8d16246a93619a53c3dc53d1f13939cad0c4a623349c98229e5e4d511f46c53c988cd3ccd3177177182ab98918b0cd5e53925e77862c6a8c595a305571771ea2ee53c334c14e43d4669aa6057f1630e353d2f05e98f53cbc86d8a799e3fd810ff3d51b57d4b))
(k 7 12 0x15aea8c294b3fcd597aa79732ae6783dc3d97a30c53d0b36c18755cbd1572bcb998e5285687f91a2940d415a235d509ae08f215f674ab902065204468592f4cd06d8db745068da5689d06d13a254d510734c3bcc31fe39cad0b33348d0c71c65281de42cdb0f71166789988b34cbd08b16a1162d48f3341ce698c70f748cad204f54e579))))
(br 118
(k 7 16 0x1a557c23457c698e2f6a3627e838ce9e618a28e538b31361fe658c319eaf86798a34d1b17b19334cf313f6744cc9fad660ab21fe1760a33fc71a963ac23c56a1e15a9fa5e192192698458d32b426cb53cc16a2c64daf62c66783899283a9215a10723e548898489d65e86995ade86283149137ac48de9b108d8e24897ad4859d072962b4699872f65bc2b53f4c541)
(br 94
(br 160
(k 8 13 0x62c5eca58699674e51316f53c34a08139c6d96b1a69ca2613917756c4fd5f6744e49fb4a75b522d633a2ded8a0e33a16b41db14fca58bbb3a2ccbcab652c5bcc3aa620eb396b4e4f50e5072ade2deb5b9a3aacea621390c5a0ece9ea33a2b4754d54c4a7ad21663a4b78a9ad21462366988d9862721a68d9221861a69fad631275a9e1a60b356c9109159d13056a0e27e41c779aa3665ad8925e17715a5bc59ab6266b59692ce9c9ea17b59c30cb3a9653c34d532de17b19e9f8a789fa8eb496f0d361d6b4c5bd)
(br 164
(k 8 11 0x1332b28d9332d653cac8b5ac66a8389cd1cd7458905bd4f16ae89593a458c58d3316a266989ee41caf8b193a5bc5a9ea1a641c6a8624b32f27a8b593f1892d6b184bc711227289f89f96f42cb54c5cd1310c3a961868d93f57c1ca98ad6ceb6239a0da3ea4bc41dad0c5abe8d8e2d884bc7171442c4cc85b9a39a4588d94b30c21e658d69ce5a9d2186196b58a596b0a74fd2f13f41c14eaf9591a35ad1b6758115b2c62c6bb8469feb18b1aee5bd8914705797f5ece72eeac82ee3dd0f2c665ad62b60ef32d335dcac95b2d6bd96f27e0b795a9998934d0705ac5ad13186b785aab6878b5a7e978c486798958c3156b16b34cab36669cc392f1bf51c3a59b07498933d6b0c334d7b46dbd)
(k 9 19 0x15b10f52c758c4ac653c59c6f54f0c7b7aad9533d415329e85b7a52854c918ff30c272d8883ac61a6568a589fac614ea39aa16ac49ea075a6652c9f82cceb54db138a21e3acb38ff3058115328e2a651ca59aa27e52cbca5e98819683a623169c8c0a7e1a32d64cd3f57c11b57db11815e499a96ce94f18926615e3ad4711b1d631647c699eea78839861632b69c863c62dbf2de3dd5327e9994b13351c5ac7553953c5f0eb13630cc5aa63fcb195b41c58c51ceb46c4bc46db112f6246a96b53c0d546d4725e624b596329e9f83dd1b52c3fc61c73ac6216a789f94b29e7a8758a9a0e39cc54e48b0c79891833125393352c6256316b4fc3fc47d6b53c3ac5ad4f54d0f18913352c2727a883a621eac4aa651c63ce2939069a3632d8925ea7acedead21ed1d2b58b5ac66743a41a6e6a0e2667351b6041ee9f8b59071ee99ad21cd5dc58d3708398a34c77a6653cb58b54e45a420e6289c8c559cb1862aee998c98c553c5a8739075e46056b0b517f53c272b48d34cc266c999d5e458d6b65c2d26a86aad66747493969453c18699ad62665ac4c43145fd9d18f4c48fbd2dfad2266bc9de29e29e29ea59d229e8d87b8ff1ce3d283a660a39d2c9af20e94fc3551f5ad7b6f559)))
(br 86
(k 9 16 0xff6c40d8986b1a925a4910cb069a9257c57d5330d811b11412441875255f14734d81272898c09672c63da31457d413926049d030d1b0c941c6d312b48558e71c62d26a8b49869c85a4c50c338c6496a7a86552f2822d221e58cc3051d071e6b4a66505ed4c41924a848857ab230c54cac9ea3fc354a4a62458859b62a432443ccb14136c1aa146484db29caf0b4999272ac859cdb604c315909c9ce62922302266604b4ab219636d390c5245131590d53141de6a94b30c564a093932c2ec618b399646cdb3d49d14b1b11953fc30c8d96b196c0a920cb266a48afa7e52d3127206195e32cef1ce12118440a162be2728591aac9cace828cf507a5873d461ab62cea58a529e67439c20e62873a62a98778c51a6ada727a831459cd34e5631892d62d53f0ff10f1feb38bc95e2f27b88f8ff1de7a8d193319d272bc9cea58548549fe1aa9882bce731446cb59a632e34c3153344c604ef51c36c738d312f1e625e73baa12f39c699896e4624698e747c47c98898b026586a88d9a639cf553d69085a620ff39c89853d3f0e752d3114b29e57887996dc8988916743bc2a656d07272698999962664e4db3d5410f50ef3127540da699893d569189295710b79ea1713a49791b53c34c3fc559072e2c48b89961ce36d7f0e71b641d93236b18a78e71331225ec629fe1b621e7387387392274a2619236ca51eaad87785bc8b28e3dc3dc3ccaf242c99a63944cc30d0f32c32c858ef1a66dad6a48748e711f35444c8f84f95e272738c334c35441c739a64688789c90748427c4dcbf29e186878e74cc1392fea78b52bc52a7e8586494f0a714b5e44595e2424cca593930cef07a4811043c8738a219452422ce70f42968daf22922846d0e72d4c5565bd)
(k 9 15 0x654758b39ea628cb1cad883ad9537a3fce904cccb3a43ac8d8489d2628999953254901a4c51cad8ad2091a92758749fe2822d4f562441c9185397908b1632d254cafa664985a48b16929d473d44cc1a6b494b0bf2be99a8e899aa30444c34c1de659fead86a8738b556cf505a4d53d5530ff0e71fe6185a9eab1a722d63a43ac411693d49c8a587baa61162bd49154b114227252cc12b2658a495910f0c152c8d93930c538524b11524e57907596b2c41525ed5b2d257cff504cf03d5d556ca987a99ede9952724593f18273ad25c433d410de9fea48304e707387aeaab22b22b24e4565490911eaa099e2b24e45654939da531452c24d410915244fc4fca58f75049189f9415acf5153246292b5a6214b27e4cc30d0b75414e578c36f4d2ab26a88d93111b1d26187fa721d2ac829caf22630cd51960e74cc4fd6b272609ca2722ec314bf1963541392ccc50db1d65f8cb0db0c2608ac9aa998498f30b33d47a86f1132045a44ccf556444c911367398a3ac5043ac9cb2a26c3ad812b22ce54c2f2c0abe5ac57d59246898a4858a827f9961d61d27f9924581e622656539069304e73146d8c91532962d20be65d3f296ac86da8229615eac889922a49aa53865850a962922851b1e626e52cc10b4aa62b23bd4b0931b6a08839592be4bc77a926a8ad9532b23046d8e54e4c32759d)))))))))))))))
(vacT 120))))))
(vacT 4)))⟩

theorem closed0 : ClosedP 2 [(1, true), (0, false), (123, true)] (rootT 2) := closedAll.1
theorem closed1 : ClosedP 2 [(2, true), (0, false), (1, false), (120, true)] (rootT 2) := closedAll.2.1
theorem closed2 : ClosedP 2 [(3, true), (0, false), (1, false), (2, false), (135, true)] (rootT 2) := closedAll.2.2.1
theorem closed3 : ClosedP 2 [(4, true), (0, false), (1, false), (2, false), (3, false), (120, true)] (rootT 2) := closedAll.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
  intro c he hl hr h0 hne hav
  rcases he with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3, e4⟩ | ⟨e0, e1, e2, e3, e4, e5⟩
  · exact useT (by decide) closed0 (by simp [e0, e1, e2]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed1 (by simp [e0, e1, e2, e3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed2 (by simp [e0, e1, e2, e3, e4]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) closed3 (by simp [e0, e1, e2, e3, e4, e5]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
