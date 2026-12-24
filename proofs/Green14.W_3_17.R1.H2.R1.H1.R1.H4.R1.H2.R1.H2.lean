import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2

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
theorem closed0 : ClosedP 2 [(2, true), (0, false), (1, false), (120, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 2
(brp 0
(vacF 0)
(brp 1
(vacF 1)
(brp 120
(vacF 120)
(up (br 144
(br 174
(br 117
(br 121
(k 8 13 0xa90ee09912a5baea4ec61966a48cb0cb13657aca2dc9b196a493b15ece9523e8a284da8e4ec2dc479964e86a47d33a5b44c9420e733c39c9d0f72356f08d51ccb04e94732cb317b15262451c8d2da5085988d142368468b908d2cc7506b1661ce2f2a295959416e73ae611d2665b9421a69d8a295e4a9821491fe2929b9520c12cc2a45f8b3524c908d28e28e4e9960c133c6253716e509da1fe054ade8382fc8d16ea39962c233a54a9219d61ca3a762922f6a39422fe28c4e88f0459661972fe598ee548bf14926c33ca14dccd0492fc2fd391a6334a90a92cc61832c8d09c91a5f85493e152bf96e0b74e4124a92bc0b72756120412ab099219614e4ccf70af41c9b84dc9996e2a4e7304dd)
(br 131
(k 9 14 0x1af2de18a16e336304db284c11b630c7f8b9b4a5e86097557c2fe2e6cb8605ab57cdb15f3255315e065d7556454d9d31454cbd159153314c139d370c30b70b7284578d082dd9d564bd5dcaf85bc61b2ea985ecaf97a32cff0c518219a30457cdd28417ec58afab258cbd36c0d36742842845991a608dd564e74e430c5b8234ff15e608669b62a45bc6095332c186668db16e50865cdb2ee6e8bd860b2e54ce70e71b65ca8a17e2dc699611962fe5845c4b097a628b30bb97a3bc2dc658b365c2cc65af617a69b3a2ea26e17b27d9b05faeed2b3a5083759d1462cc62cd32bc152658629a60a9674cd0991855dc5dd9d324b08b09bac086085ec45b3a0bdaeeceaea153306379822f6579613142bc609ba34ce751c5842ec9906d1424a83e89504db0634d9d1424e8bc8244b76742dca10509b6c48b79795b426c30ca157c6983e9771765997a12a0fa1759d2ea0af936794651b11a36241fec4bca3e8c09836742fc69aee33ab697a548b08648b30b71924d8c19522c251cbf17b28469b3a6685b8ac866d6d1a628454aee0a32dc698a951d9d0b7186224146378b72a58937549)
(br 141
(k 8 13 0x624bd1af14517a7f8af5dc36c2925cd6314918ead8668ed192a29fe0db5b4c3aa6bf82dd4902f4b08cd2dc62587524ff5bc1a156d772ca5cc60cb1857aeea28b28bd54c5bc346b796e19b36d875250f03fc679360c532cc71baa49332a6af8264a131214e1fe2ee5b9f618e2dc7d18128429c5b98a5e87f95f0f754ccb0db16e3256515f1865942dcc395f1bac48584c766d4953c34c2be658b71f426c5b86998e2fcc506f1ee2dc5f8c72cc704c29a928428c6995e18216e6e8c905b8c52f6bb8bf0c5564bd0c597a336679a60cf13ecd8bf1a665b3a18e33cc516ed986794219e33a638cd8c716e50b2e1425a4cdaf636226450abe1723746686398a18e3146e9526582f45dd9d1c42f4990c55d4b095ec0858438c5998e5b8518cb18e33c9b05998e5482ccbd34c674cd04c85998e8e961314584dd52547)
(k 9 16 0x2922747688699d304136a487f94731c306166a3afe57ce70e74ccc506798a57d530af0af6ac2f5811ce1892f43745dcbd6ac73a9e33a3744e8254550a3b4a3e88e87d274c919d2da694cd19330e2eeca8ce8a7b2ac198a0912f4274c5625491a729e34ab785b56f60c5bd470dd18ac48628579923343749d18958c53cd798134d774ec5cc624578bbb3a9b86294f0c54dc5b9ce34a34a7386295ea38d387394760cbb87fb122da3bc23cd315e13262b363063067f96e9d9820c73146bce71af2dc69d7905ba9229e73afe1af53cf709913a32466a1e0f74ecbd860b12b785c8cd05caea694608a715e28cc51a534c1326288d3bd4732d611591522e4048a1e5997a69830c9d99a374334a10a91893dcbd853cf70b343cd32f43742f4d32bca30d31de31c43c1f4a704dc912f4cf0a13bca31a11a1244e715e62836c18a489862656504594e738af0b18f733c314c307f39ca109d99a33a7395214e17f3142fe62b3a739da165314578e72e48f26c628518fa18a1a6539ce22446822c7b97a5086293218a7685e9721ce2be5e8c53741f44c839d631ee5e88d06297a6e9520bd31ccd32c0d612a598a10fa5e8518991420e6b42b19bd07d5d4910e70e7244af3140fa5e8b92a415e514a103095e3e8a93742f40fa234bd58c2a4cb15f15f58d651652ee6999a5b8af94f19d2be9b8a79830dd57ce717718e29e678382acaca2f457a6e0993b42be508c515f2fe59ab273834d591b67bb361ee6745785dd372be5e418abb862af2a79ce1ce57d734cc0a7594cd02dc6393635866966254bd15e39cff07f87790ecb85e8ff3dc2f4c708d1421fe548c539ccb30539))))
(br 102
(br 121
(k 8 17 0x2c8558598ab08f34d6d2441f44084896646b3a1667687d0cf38c23cef16c18e599491dc46c9b04d99e27459859a36d8848c839166586790734ca90cf2e451c9b8ef20e508ba0b28fa274ef0cf07d14b0fa5649db3a77942142858858ef2441dc5c8af057aee5091a09141c234cf34cd507d10210223e17e409a6468bd8dd1a64e89d8a493b34c5256d13a4883b8dd17728e8fb0e2ee5b46ea360dd1f4af0d30af52c9d87d2e56104eade1521523e89159434d730469de32c678810bf244234678b717e5caae4ec116778cf28423441c7f8cf2a43fc8113b284af4e41523f89d046a8e59c27c674ef0b933c4ccbf55c7704593611a65aca1371deab8d34ec1a6bb82dc911522744d8688d0a36468469a61a230c4d8fea28c394714755ca991616e0ee2fc4d9a69da3e0a922c17e3a84ec8b47c1fcb319e4695e1cd0ed675711471ded49790af4ec1164ccce9de11685ab20af4ed6d284c1)
(k 9 19 0x2cc34ccf2dc3145b9610ab0d327c27cb747cdb19619e304508b0827d1f304ab981794b6833d4721ecea3617632c2766094608f96e6088d065a8ece8618cb3151b0234cb5ec2dd9d081122628bb93b5b56113b1969c9fe0699120a916e3d81a15149dab630ccb2255705f95222464830caf28428465848c8b52416c508c9274698ba83b3a28a5ccc31a631ab28c52da142b991f5ac4ec8fb260af28c2bcc3050aca28e57a0e0ba234bb1a652c99b3a10e1868399626628a4cd6b5fc684bc89d864a162661ecdb0d333c5b8c373411665c61ab22b2a38ac99b62c9db3a1364ed6d0c32da17eceaeeab9823426a4284285710fa11a1723eb42e6949083b9abc830c698b25a41572dc5391a2765f92211a6084e8c110722c305331232bc639492859d35432c2c86a8c391f2dc52c69557304911920c51a63a86584da4634c8d2e411e47c65169314ce93a0a333e2fa5fc8f31a14b304abb16f2820ec1a925dcab8bba6e15e1a62bd7751c32c2dcaf1829db3a44ac2019565635e50478a111a65b5258413b2e6382b2982c684ed8b684be8c397d1f5cd0a10a91f57918b30e5cc63860aee6a40c12dd770d34ed791426286d8c5863ae65fd591fe32e186aba760a318261cb718634c2a4af12328577675393bc6e855d0b063a16c38a795e21e698cd8ff26ebd8679de087af614221e69b3a46833c910cf2850b07d17233a5083e95e779aa27261c354af1972c622c579521aa6996d23c3fc234af1a614734c5856d48c58c58ca11392a4224d356c43cb386188d55ca39ba65827c2fd472a45dc28aceaae51c2eeceb2e6784f8355570d551ca788f33cd30a2a1e5856d46ce3))
(br 87
(br 121
(k 7 11 0x1f4698a496b02ce69ad68384a99ea280fa7b85faf63bd234ecd50354d35146486795206a9427b8c907ba7254a766e80b33546791a1340de51c8d1522dcb69baa286a4952968e8c491a8f9471920a7374f71de32c28e4690b1de6a8db4ecc1)
(k 9 16 0x699ba19d22416e9d96d11f05bb12b7ad6514dd3041828f8cf46c9c9f61a22d2274a91723042dc23a4d9820c14ed6d0b68e25497a16146c27ccea76276d285eadab088d2dc13ab09962da2d69d8a911a2765b4b709f11aa298227627603ea76d4aee5ba720cb60c60c585230b74e4146558b732c1672dd233053b060a7632c4ecb758d8937432428c234ab16333d6b13351c2ec4da462761ba304db09d48c58c2843ea4646b120dd29e5249d8c6d7ac61450fa6e94628a41c234c15cc9982859517233a35ec48fa9196e6a9ee16e16e6e8628c197d3742dd7719eb1826ebb96eb98688b6982314c31a60509864ccdd0b997611a0d629c6f30c6d98234d571451470a2b066e8628b73047306dac20bb2dc67afeb1853d574cc69851d7f2ccd50375630b3ac66085b81f4b7375730dd1826186a88f2cc2ccd34ec7f8608628c130c31c2345b982315331a13060dd3058932ab18d353c35430426cb737469a8a9c88e869a8e306b18629fe17d5cc65c85ac634d4541ce70d1039cc51b44cc5ac458c52666a91a6084ecd514f19651d610ce9aaab8a30d54e427646982b48156a483ea8a51cd10c72e4658c90c731416e618b9983474d541c0d55145154741cd300fa7b83dcab17b26d77354698cb0cd96b4dcbd8314d55dc354f73053b0d351ca589dada0bc8c5584d5065ac260a9e919de15748cb0819e5b8e25a83e92a19e33a33c132a39668d846c8919eb08b492316629e67a725e89c82f4cf2dcb90a38c4aae584b70a932c13b1ce625a928454a726e817aa39a628e598a396b2340aa1e4a391a6e84a88d18728453ccf26e5b8c487b8ef0ce91a55c5baf634d3b13b2e523354e3))
(br 127
(k 9 15 0x5a46591b0f747cb50b6a9211a658469694ec5a9520bf046af6a2846a8e8f82d92a04c9ee1fc8d32cc10a901322d8fa5b834952a498e1e62ec304a31610619825d4bb2666882444a9a22a45c8c113a19e6298e7783cc5998e2ec0c5304c70a398259a3e16b3053b0c12f40a351d1b29629661a36272518b72f42da51c28d4b47cc105e98e2ec23430cbd3059d0a31e6c085ba926784e8b693657d1b16714646843ac62be5d84695f2cea584f88d314c10af8afb0a5b4628a5ae68d8469892ecb50810b51824c8af93a0c53049f31ccb3b45d46383bc6584da766095f07b8c747c5c8cb2a49d1a20f72a4518548624f726c4ed6d304bd14b18e46c8798a0ef1824e87d17a5d9b60b29ee548bd10f32c3dca3013e79ad29d96a2925d42f465ac217a32d392ece307ba8e14b0bb1753158305598a2ecb6ac629661982b0827660ac25b83dcbd16a1722d4b30c32c61ee598598afac65d82cd5f4ccc14e4182b18c50b31473153341ce7)
(br 142
(k 9 15 0x18e9b80bd584b7196638bb0cf14951cd338c8385b85e996026d89304304a92742dcb9052507624b082689dada6097a6d8cf0a7957304839a60c15cc35e5ccb709b33d7b05ba9e16e9d94962441c55d4f17e27c28e4a99e699aa7b83042ae30ea498e839a2157304549b60c597eab90734c16e254c116a678608aba161966987ba761a6a49aa798c3830ca104da92c39aa18a5d86aaea1966f4c995b30a5098e196354c90c73148b06a85098a2e44c98e5183d9491764e8c48992ea31c5d4cb2a432c5b80e6b9a0e6a8cf3dc3545e4c586aa92314a2a0e699de05cad22256106798e0d5a8ebf966172698bb3541aa998c31a6ab831cd52641aa5996e1661aa2d4cf3cc0bb2f434cd552434d4504d98a3445e84a972a38a484ca8e54826d472d5070b318a1673cc83862aae5d5590a906f1f63149d13e133314a136c2ce629332dc32c839572c2a385648d1712c26849502cd97254afb9a12a2b251c8d17557c11ea39a629e5bb0a2ae2ae6997f2c24ccc52e46146d86dada1b6584ab98a14f34c4690b0d2aae6296d5648702dd892f6ab975167584c3304e7)
(br 97
(k 9 18 0x798ab9c62b229eb08b383b46e90b4ec244e707799d62cbd865dcd12a296ceaf2ac8858b58e741c77a8a0a139c4ecef5b48b55c55c2c652d1f3ec29c5b9e62ae678514a7977284d3a9ead9a15142859b2ee5b5571a114b564b697747c659de2ae3446d88f9ba839461591961755ccab9425b4ef20e0a13bc5b96d3cc1574dcef06ea7255d5f0508ce55c5488b16ea78a795f5b4e74cc30e6d8a70db2dc3cccf46cc102ee5ad1f3ecdd1b61a2142838c904493a3444a9821823b4cf3bc2dce30dd07794255c5386d95211a4e8af97b2545b98226459c998afac6524ab8778b75146da0e739760a1067a3e284ce9da8d9070e30e3234629962c62dc0c51bc8b32c4c9ce29232c73833d572c24e4ed1aa5a87386d9da3749d09c9da32c6d9461ce1ba9c85dcb75d46a87394541c3b46ea365da1e21e41c29276abe38c4e4e72162de43c8f8e70fb08f16e272609ceaf87986a9ba85822cd5272149355751da3041428392311f1ce6093a77ab223623639cc11aa1ceb082a45b9ce9ca9e06aab602856b61cd541cef19e36c718ed13939c2dc41cc1375450d10711a2324584913b42d4c103eb3a584dd0c12f56d31c09d22c55cd119d2926a9de2ce13aac84a99e1aaa49e63741523cc59cc11baab860ae67681aa678dd55c5b455d4515753c3157329277855c354ef514a4a0e3b86e8d508f2ae608f316e9d84ecc114546c56cdb0ab9827785b95737428a678dd14956c5cd53053b0e9d9e60ed46c13e514c11ba33cf316eb38564beaae83a3e0c736c46d0f1ba41cbd0cf1e62645b82746891223c2cec29721852e4b70750da538798b7254c1023462a722725eab20ce98227559514a48a2afa2dd0739cd3)
(br 92
(k 9 15 0x55a0e0bf4ed2316333cd5047cc154c29e9c97a1822763058521a41c4ec9192a6a8594d50a79aaab99e69812a608609a6276918cf354b7062a72276b09f60f716a4683e84897a6382fd2321e2ae678b334c32c0fa9c89c8cf734bd2a4e30cf1652ee5b8254cf17e12a8f9a611a11f18b23eab8cb08faf259567304d31570c11a68f869a0e182354679eebda8a0659ee36cc105b9822a4a30b706d899304bf34d3b3cc4e461d9734d3b43ca29630c50b53557f1390ac9a66aaea3ccb317508f4e4b082ac9117615f234b535434ca29e66786585a8bb5844c939224139564b28a392a12aa29a613243c9d1452d45644e4c52ed070a904e94f2766984ed852a4db14f1330bfb52a79b61769d98a1792ce2ae9d9a609534d4f51c32c5a8950bb15f0ee658ab0bb2cc8d05998e18eab82e8a12ec5d45d5794ccc518518a1661669c91a18a2344c8598d24e9a6ac8b389d94f2ce2bec29a62c613ab384ea9e638b18afa9e9996e609ce0cb3144c85d4bb18e2ae34d4741c2e6738cf14619e69a7251408f8f26790728a699aa1ce1cea3850ae61ce30ab2a6e0a13cd4b1a5342ab87394b0a3116508629cd55d9b09d09d51c4e48d296658658b9839a8e7381cec9af262d574cc39c1bc45a3e1ce7d8a108d32d453041a62acc116e0c139cd50c132c34c659815842245e4739825dc67aaea78798cb1aa2725489d0f62c24e4f7176196448bb8698a3b361a665ac2196b588f9e61a632cbb0d355cc14ecef)
(k 9 14 0x19e469820bcaae47cc134c4a8d31962dcc10798cb304cf3bc09d3ccd33242640de6093a6d8e70c111f196688e72d44e4132bc9822ee3ccb59575b40ef32cc10c134c653b4304838bc9ee1823dd1f10739c598638d31e63bc47c34ca59573bcc10b999b304679eece858cf717618e598fa6a816e3c89d354274638a939c674cb0459ee1aa20e5d89250834c5b93a0db2dc639422fa36c39da12a53919d14232cc137416e2be9c8d539c3bc73aae1e65186a823d470c95dc305571aa778a38c39e68f89c8b339cd306e93a0ed1ce6991e18a2dc4e4db2643366994616339cab9968782c2688b51aab485f8b72ae2f416a4f8bf16e3bcd50bd36d2305b9e606f2f4438d2c489f36c66c274db34c1242659b3541bc558b5132234cb3041b61b64f9821825d8cb0a335e304b702dcbb28c2a45b90d0a3284cb43c27454823469304bf374f70f30609aa18aab8db0d1182778e32ec3cc1768f9b65186d89c9ce3550f05eac22c2768a38c53367397717751c39d6758434a73873b3a161314ce9deab98205998a8787397a2dc608bf0c1053982629de9c8b38c50c517e778779c66a82dd1f1de0c147ca38d12fc47cb53ccd32453b))))))))
(br 162
(br 182
(br 186
(k 8 14 0x179346e28eb1b312f2ce55cd39da20ec78509923ad530ed6847d47d87d834c679da325d1342de9a35dc33c878768ff10726cc718234c75856ced15b2d4ab85a8d31ee41d6b60431ee68b38c7a0eda99d1573b43b4a16f463cabb8ac8819eed9dae88da876ba2a487ab421f57342ae7696b7143b5a1604a90fb0c118e76832cff15e3d4d10c13ad6f66c352768d4b46326176d498d33ab58c98fb7443b41daeead6c081d6fab9ac8ae619363c3e22d5c51672d6ee9ad604f0859cc1b02e8838ab5b02d4841dd11d1326bbb225bd87)
(br 206
(k 8 14 0xab96b4fcad85d8ad38c678d30979f6132c38f33ac30c5d8cf0bb2b43e96211a2d63ec39c56b360d35ada530ef48d09320659073ac2dcd3234694e70fb36c1b64d8ba15a3aaf2608d08c115a2845895e5b9126847c8778b9a7e79827e2bcf32247c9b617e15eb98e322c33cd30589de60ad616b3bc3245bb2236cd0834d730d33e436c718eb0b73e450b0e6845d2f21573bcc129c1f41f4f90ccad61de36c6495a34c8911b1792bda108d0eb2b65dc7516b6a4d082848d5e4c130ccd0e5afa18e2b47058155cc181f4b7146061334ad30c7a4c10608608458c20ee3c95a618284c31f5a305d8af2840fa5085b849224cd16205d8f2f495a02e912204cd1c112f3bacc9423021b630dc1392568c23021847747d07d7a44fca48d315ee49a12a42bc61982b585182a47d2dc284758ba234234c10b39862bcad3ecdd)
(br 226
(k 9 13 0x1a234ced1620eb2842a447c8906d0555c4a13742d650866ae276826b420da0758ea5086d8ca76af2608688c1020473152389a632418e316524d3182389da334b5054850b36608c90c3942668ba1522ec3fc3d4d31823243d432cff3b434c304ed39cb50611823d4650b50bf073952638c90a934c224b53b4608ea13431c648c11749903b5c933c704dd2e20dbaaedeaf220ec086f4d5aaec98768c9af2ad86e98f07b92f2ac698b3a0e7a843c9b09b54c54ccd0cd10754c54c9b216698ad8cf20e37aa9986ab8978698699baaba761a220e685791f657b221790dd43c5787ab42b3b228fb261ead08c9a92342d5897ade638c719ec8867b2656c31da1182ab8d58638a946c47cd30b51daabb021a6081152699ea2d66e8d141c604605a13dd9b0799575e441d9107996741d81171322de8162b58f3604302abb1e16a3344bca95c53f04f9a63fc1bac099a1425586384f99a18e559eac98de8c1b22146382799ab6055b61cad)
(k 9 17 0x2922eda11f4382d291a0fa1e641c6d1eac89a21812fa6996a2d63cc34279a7e3acc90d99a316b69dc11f65c46058d0dd1bd65c59d9f326604685a3193704286a49a23427dafa0668f73d5a136a19ae08e08b59ba6847db02cd82646d8dd2841baab92f286a78508af12f324b29f61f62bcd16442ce3ecc9b7a332e09a112f1f6e68524c98f56840d33d5bd724e0864c2ecf52cadeb32b583d5a1332bc8c983c9a12a51b19341c10726d93374c719343c5788383d4c764cd30af0a918e8d8d30dd1ea8399a342b78f766c326d687d8704704cd1c964df55ad9910719a64d715cc31c244d313f32656ca919341c64c9f95b3246645498d3745acb1871966332162e08a1b5a9f8b8883af235a142245f5664e0b263326b55b0e0b326e99a382b7b0f0095a09a0fe688c3a9e2ca53853942316768bc9993521423345ad652aecd82d6eeb3220ed69a95cddb05959976cbb0a919a2d626c658cf0738e6688349763348d0d119a36c648da1ce3b4b51bad287f8595b508d695793420f35ac5b84c9da1366d8658db3fc730cf1da1426e9d60da1a92357315a374bb1791da53c1d44894e14e508538cb344cd64c66c63c3cc83b36d49a519b6856f0ed17723e50d990b2b3264cfb1996d46a454ae20890fb26c5509a0d13746d0b88a191f196d0a9e11f53c9daf22f23b5570ff332b291a04d1da3996ad283b47a4dd694c98d28de9a20ba3b5b51b536c0dada99abc8c78c78e764c1b6508c795e668d2ae2d48ab9712ca1b663c63c8d1d35dcbf99accb0f0a866db516b16b0cd32639d9b0fb36ca16a411a3345aae2d28668dd0e766da17b4c1))))
(br 210
(k 9 16 0x7d23a234d1031cf52a46d42f2679592b6605cd2d4509da0c92542dd653ac578f70bb344704a48c95f45c8fa23a5a88d0594d88aa15934c5d9a220e5491ac6826834cd13d4152c08a11f418e268a10cb3d4b53b49911d0ab9423ec05b8fa5097634d6b1811f62d63e9526e87c84d9b611238c579ba05fb6244aca3a8448fa1b6488b28778fa50869850a36ac9861421f5793343883e932ce8ab8cd03791a335cd1b514276847d4f1da1865ac29c28c63d432848f8739f62554f734dd09919a1dada856c685570ed5ac4d7344aaf2079ad65dd57030c8d41c4c8db56d9d04a8dd3ca12abca9ec6850ce69ce1ce34d9d0e71967588f8a196f3ec224348953441cd6b374286738468b79f6176b59ba1b43a8b547411abc8dd08fa862f2abb9a0da2d5b53b473424444b3a5e430cbc8ed284cd5641b17348e861855ccb39c2f2659d60f71ce4c839a0e62cbc9a6ce91a04489a234112618ea29d9d3356530405bb0e3ed9d2341656748d6341da468678ff675790ce8cb1ea468768da548738fa0cf674a10c0aae56c3b4b595b0d353ca906196eac87696b186609ba0b29593d48d2e410f564ed0639820f53b4cf55c3d55b2d539)
(br 133
(br 102
(k 9 15 0x2dc638e30d35f45c455c1c6abb22b29730ceafaa18354e359c55d531811c61c6be96ac38be9dd22c6a916e685b95e3e88109b08b2e48d0b72c41573bc8b0cf38c6d95211611a778db30455c8781163557341c608cf3bc6d9420812b4b55e430e2c4ad27217e23e6995228459c304ad9573bc7c8469ca374b715b2ca2ca6099215b2e2ab90736c2f27990f2864e433d57564c319d1af5e456c15aceb82be9970d31c6116798c359c1722a5791812f23e8b30e30bf3cd675941793bc3bd9d55c6986da1eb98588718b335438cc70ef15756c61d0730c38ccf031c7d4fcdb1821466e94207ca1e674605731c12f2be8e69811075f479b16ab887861b163023e8878cf10f3e483af2b295e1ca09b5e50f17e21e5386e98e0f943caf0f341c1f4b99de65ad616e272658549c12b46d46087c8c39de34c3bcc119ee687cb1abc8579432aec8828461cef2b46a85798235e65ae21820c12dd571871c6394ad1570fa6a92f5954f)
(k 9 15 0x2dc4fce71b66086084fcd539c47cdb10f32ce510709939c8f82cce711f1ce8385696e5c8658e723e539a623a132738ef474569aa13f2b4e507da3a608539ba638474568dd17263816e6d97233c638cb06d8b731c2f2879964d9ca308264e50ba9ca4e85f5752d41cd5d57d23a6484e8b16741664bcab9ca5686387286990721e3995a6eb020618579e61de55d1d1b6638f935431c578bf0fb36c35430c9d0e6779820448c12b4b919e2864bc524cf12f1495acc70b32ee56c6096e13a658ce86795a5cd5730c5f432cb2aea3165952f17d5ac5942eeb295ace8a197355caf39416e564c899d3941cd5c4c3304dd5bc1a6c081b6609de38c55c5786098e18297853caf19130ccf394ad0978cf2b43ec0d32dc6dacac38728e71b6bc89d3059d043c8d35439c4e97929e608ad63425e2f2ab95a0e24e84bce51ce5a8b95f5390718db3240af3ccc934c38cb511d08e9ce678738c323a698174ad36cc1073aae14e53cd30e743c639ba548304db1f20b32bc638cf16b047aae678f930c21c5b877877aae2dd73304e5030ccf1f2ab9a606795a23e33c8d394d509796b056afa6455730c3e8ab93625e7d9ba06d932244d506748d23a6aaf21aa5a8579821aa6e8fb39cbb))
(br 161
(br 190
(k 8 12 0x1de2f62ea3cd6f5dcc38374bb05695e34ccd41c3746786e96233a5d5773dc344cd9a646cbd85d8ef67d770ce99a8f82ed7713939cf75640e733cef52c3e44e4e70b71cebb8cf04c9762d4578bb86189939c39d873ac0fa5bd750658c92ec9915a7ba5e1d637461cdb0bb39c3458f41c1a61ba5d9ce1ce374f747d63052d8739c5b8cf0dd1e609952c9c9ce5785c86e9ea0dd4e4af0579bab79ee0bb30c6882ec30ccd0cd33cf534c2ece741d6719b1e62dc2b4c31ee0b73bc698778779ca34c6e98619a1a6778f73cd770d118673827ccb08f34c7787796e33419a779863dcf90f327239c5486d8e72ec6688d8af0f3236668e09ca2f2cea961ca3dc6c4cd66c3345a85a95a32239c2b4669393ccc30dd6542a4388488a92b4ed34ccf05a9a63443d434cef19a1a6cd98619e3921729c9a6344f30b917619acd8c336c19e618d116a2bce741d57)
(br 172
(k 8 12 0x3ec9c89c89ca0e47cd31d620e2ee768d12eec699d34ccd09b1951393b4d31d6738b59ee23e3bc7b9070ed0c1374e71cec699d2d61ee4fd8306ab52bd91a0c32d6ce97531abb8bb97b2d6e097608faee59cab99e045ad623e618d13344e4c141c4e41cc69a7e738b59eecd8c98ef1ba3ac3ac33abf9ba7b8cc8ce9ee33a5e4ef5dc3746757747c1aa36a668669936757919f5accaa0eb98738c78ce9ce19a79af21860bc9a667aee33a758c78bc8ce942bb98218d33a609ce778538ef0db33c684e747d4b)
(k 9 17 0x609ad0c13b4304c683d4a90ef304ad05685696a698eb18276b6a0ef1dada98d3340ef61d4f20ea998d1733347b873a9e5491f61ddb10711f1ee1a673bb6b18cc9970c398219e66bb663d57054ae6f6855c53c66d576c4c684bcad58ca91aae4834d57157334758978769ceb1b2611f107335870cb3ac32c758fb30e7b9575bc1827791f14e1d61a11b6a7982182769ce1c63cc63cef0f939d5752dcd0a919a172324d5645710c7a0e1b61b6c9860a7223e3dcb3966c3860877aeea58ab838c79b1e2ae2ae60ae259d4b33c2c43e831e679074e48116b284b98c110723e30ea7836d535bc19eb8ac60f330430c34cf341c31e6854b33d572d6e699a18236c16e608b9ad6bb815eb3857aeec78b72d63366d99e0c163c58cb709936c669d615a2eeb1869b1e1ce3725bace5ad0763414f34cf91573bc34c31eab9de17673a0e336678eb4741772bcc117733463c6da0e31e186bb99e36631ea98db5cc54cbbade0e51827392f0c13dc1aa608cd18f34d0759c41d6b67438c26ce50619522ccd30cf1ce5d82d4cf152284cd055cdb47c63c6359b33c2ee569de39c19eab8ef1ceda9821ce4bceb3b57906d86d8eb54c58d8f2ae5ac3e84c8b116a1766a9ea2ce30459cbb1a11b6b7830cc155c5bd6b6743acc909b1ea182ce9524e8798799a63d44bce30ceaee778bb8bbaae33ab583959d2f2b3bf20c38fb5dcb71872f2c796b2e22de1de60b62684712b41d63bd8f0af1deb98cb0c12c67385bcc11a61de5daae8e826ccf0d31b68f834d573bc26ce70bb17727e698cf3d44bca98608a939ceb3b575)))
(br 119
(br 181
(k 9 14 0xa72acd30d32b45dced0db1a6674cd0cd38c1655dcba8b7af2608f930c704324728cd6740bb2b4cf05699e54b7a1e61a25d8689a61c12b4ce99a83831c2e4c341c524cf6847042ca699491f6678698cd41d93032d9743c2eece9930d365d570e55bd5b0cd1a613a334b93e57d1c10f52e4668d50d341c9f8c17358b352066b266c565302ce8e097519d01dcc3335c15945958156c6c44fcad0a156c2259d0ceaca3d22b57d3343621622dc6d9931e6ce99a838b79aaa4b0e1621aa344870cb1822b4ab0ab3b41aa4587691e678fb0879760bb5dd7b0bb0bb304569762fccf1c934d570c161c34c60aae3055734d990cb67c594b8b0e1796757b3341828784598e2bcbd8bd976b798621e5bd831872f667455c8786598e34c55cbb0e51522ae668669aaceab61aa2b58b0679ca34c5d8cd0679a654af21f2579c61931560cf5246091632cc715e16e2bc638bf334152a485dcab99ebc9bf28e2ee19a61ab6699e6d786187ba0e1aa7c8ab8abb3a608bb8c319a87834d5b67c3d4668a71a2c984e5cd2f22f2dc84e58b7043e59d16406ab3266a0e0c92259d06698619a8786690f28c55c32d75089674bb066a0e63ab61da3342259d4fc33432d9d0cd354f91f432c32c639462ca3e4db0b298d334335393543322faad8bb2eaab8354cd272c39860bb30cc68c69da609420bb3043053f3ed73)
(br 171
(k 9 15 0x6a8838669f2a38a393e1ce60838ccd4bc3667c96e0a3334182d99a66787ca7615e16e5d45798219a2b45786a97231c60a0e23a334cf3cc3945f469b164743246a8f95cc474b71a6b98e31e636c34c9786a9ce2ea6d8838c09f2304f362d8704e992354674ad19d33467b2219d33c3957d23a0d3304cd0d31b61a66a8a399a8388e8bb8b1334be9f2bc94e2ea1b456cad0e533c0e23e81cc0de34aee5c836cd30d33cc9b0b72bcad6f41755ccbb0ad34d1d1651875f430579334d1067af2060946c7977334334d31794754f06daf216ebb85dca95d4ac8a5ae218236d652f2569950e516e325770c15641f26a8c91f4304ac91ace861cbc9b62e264862dcd33aac99a0e72ec578d3173334334adb0e8e8728395792b4668316d88d88d36457718b61c890712ea17761cad56c5dc2a45099a2ee68a0e1622e4f95f4c305d8a905b952639ea2ee6685dd792ea5c4c1051a5e39c4e4568da982302baaee4d85ecb9975564b88baaee36a6448918b2ee65432e56afa2ea2b59133c1756f5771915f55b30ced)
(k 9 13 0x3357f3544bcad19625e60ae22f29c8bc96f17f0cd304679aa16f2961795dcd333c1ce524c74fc334bc96f296609e61aa5fc3ec75ae65dd3908f0e762c3459516f0c133a354baae6bc869d7518261a0eac8638639932b45e4c10e69995fc19abfb226a86198730206998656afa2e62f2be9913450705e57730c51c5e45e56f30d070f30284cd30d0761d9d19d076b1e31ede841d8f674d38568b9b3abbaf22ee3b5814e41eabb96f23e0ad47cd10c31bd18656865a3abc87987aaee304508638c332ced5d55b1593edb1734305391cd18241cd53ca6442bc508b10f30c341cc10af2a59d2343cc4bc798baa0e3e864b3a1729cafa2ea1754bcc933a8e841c284c32f2ce841ca708d344619820c32dc648489f211a609aa07d5cc56d8718762c16e46af20cf64cad9072de4585ccceb0e62c33a5f5775e4a74e4cd063ab62fe1b35d55b19e6a81935dc8914b33cd30cd18e9f9e61791863ec52ca73ccc10bc9822966787d8d14fd2f061d8b30c36d791791f6c985dd791f667861ab69c8578668de88b56d790af11e5382b666b0e0a13fc645773163056f30d072b565)))
(br 189
(br 105
(k 8 15 0x5ac0a953caf33c2f257a8e17eb3a3607596e9f8cf5d42dd1f059d6b2ecf709d176196c99ce1792b6e296733a27e16764c64d5b47c7318756cceaee37456d3f11f33c47d6716739c2fab3a8e548bb93f0bf15e2d667ace15ea399a2f239d4b3cc1e63dd6717d195674e70bf19e39cc0b160ed193674e71eebc814e14e5c89b64c644be99d3345e476b0279a3eab8ab86796b18f5e54f4e415abe9650669393cc73b0e2ce6183cc3cd7d0b52dc644bea8e8f8c319ed1859837257b525942ec66b3a33ac0aceb586885d9aa1aa30cdd65433667867ab223a6f467d9d51c19a7aad62b61363345399e3ad8f04099a302398a91764e4af5e507)
(br 77
(k 7 12 0x2cc9c8609961ce5f8ab979354e706e9ce659761761ca7f91b30c3942cce70a728c2ee7f9866782f2679ea2f273a0e1a22dc6e86e99e25e739f62ee19aa38b295b61c19a688cf1ce9f8334d51ba39c6783b51f305570c116b2f26695e7986e85199e3942aeb99830978cf11f2dcd11f65e5630a35ac4bcb32ecf70b90af14232cc11da19619e9c9ca07d4744e8608a13b43ed9d32453cce9ba12f28ebc94f334eb)
(k 9 16 0x1a1635c135215ac882ca5c5bd2b4d6856b1b008a598d057b7a1daf28cd095775790a5b7a6a57135a3325e5653046b4b298d02ccc13443943cc738fe399823accb07f98267b260dd4bc4bc7f95a1fe8396b2ec66bb20bc97652dbd32a7742f2c78bb0e720eac96b6343ba7a99a1475c5ad35466433c578224cd3fc53ceb20e39d8d1656b4caa720579aa0d55accd16b304149394ff1d62d6838e730c33cfb59419eb58cd6046e4c0b2a1ca2ae608116738c3304759960b13942d6619826783fca39d6668738e51ee2d65d8cd3557967432a658b88ceaf2274c10c13443fc608e71491493fccf3b433c7f8e738c2d6838c11ea6e85f814671a722b4608f53fc2fc30c770470ce1fc3ba3e16632c5f86093f1dcff0811da1dc9f16b2bcf30f341ccd1792b630e41c324669fe3b8c38ed20e53cbf0bc99653ce70234c139c7699e1825d4cea8e2e661ca594e759523820eb2ee5bc5bd1f525a30e09ce3ed9709918d332684ad59c23eba86ea72d486487d8af12f30cdd15b3ac1ba588e095a728cd67455c9d8a13821da55c9d97e1aa8f88eaf21ca3dc718b38af3cc38c6791f12f3dd632ac20eb386aac655c688dd39c5e43946eb2a56d9d07b861976b3879ade1a14e5633ed910f716307353ceb0af2721ee5d9c616a15e608bc9d6798759660cb4bcc30c30cd2cc7188d9963dc758758ed284bf0d51ba32c2cccf0ed1a27990702ed6b29e7b9c6558728d516332638d4f1792d432c6e9da1822a4d10bb30ce70e32ca1863ad4923e2727385acc32bc799f6d783cc7f8f7344738dd07f9963cced0bab7275873883a5e6183453f1f23ac6a8dd6542ce30d951a35959d19d1e61aa738ce9d633a8e85d5b93b459d8d5e43fc30c6ea5e7dae60c93ac6e86e8ff0ad3cc304eb334394668d50cd3753961cb7)))
(br 203
(br 105
(k 8 13 0x71172172ba99d04da36192578b92b42c46ea0e0ceaae186568ab9820ee6aa1e0c12f26da3e047a1e5b89f94e2926789f8cf2bc2dc67a3e8d85ac5a99e36c6887a94e1ea618619d68399a28e5ac36c304e719e37436c678dd47c71aae13f21c4fca71492ae678a38cf2bc55ca489f9ea32c3ecaf0c359cb70b70ed33c23cdb47d1b19d2344e8a739c618cf1670af51cad96e061b22ab88faa658cdb0db1bab5a0e5485794f0c99b68f8b297911f55ccf0bc9827388f8e73554b0cf0cf55c15eb385993a0cf59ced39c39c1cebcb1e16a29ccf0cf30d07067aae2aeb98479795ac2b466aca16ead87387395eb3a1e0f562c5e4af53d39)
(k 9 15 0x4d8879960a120e319d61ca718718fb1ce2e26e83dae66386e8d521e5183e4cb1f61ea718a32d42e4e532c2e4db0913b4648599ba1222ae6387d95e718718cf1f25a83897533a5186586d9461466e85c8ad08d3743e4b538c6160432c0cb4ec630cb3fd7316336c18ceb0db18d5e43fc759da1b641d1f0c137461cb5b3a25e7d94606eaee3ad071fe1d69786eaae19635eb18fb5acc306da0e4bc43cd52d659ade0a392f3ac3ad0710736d8706d8c341c3b4ff19d18275ae60c628c598c30c13b42b2ce91f1666e82e8b298275a1e6682b641c284dd32c668cf1d6318668c719e374374a128c33c6e86e9467d8768e50ed33409d58cc739c678d51872d66e9661ca39c284669d60ee6095b0e73e43ad07083ace564dd30c3e4ab8448711665682447295a7685f4ac942224dd38d390db0539ba1b66686e99e30d0f029e56a3e15a839751326d9ea19a7f86d9f610f11f2cc2ae8798667830c609fe11b3fc9c9666386393b302284fb11b2ea186878bc975304db3b430c304304c30cb3740cf59d392ccc70bc982a58598c32bc1822fa839860cf1ba4bc45867a0eb3897a9659883ac6879ce15e4fc6585b86e86da7e6385799e8d831c5f4bc99d2ca6784495e4fd1b33407b334bb85398619a57a361fe13f1dccd0cf2ee618af4bc33ccb0bb99a33d3916b14e2bcdd43ce3058cc105b334182b2a1e31c738bca9e9c86d8cf0c718619a67a9e17533aada8e28e61c5c4b2a9e2c6b9859ab67f828c2eead96630cb716529d0f46c264a78648cb16e33ca316629e619750fb186b7873873ae2a9a5e30e19a3057907fac65bcc30c356d073aca9))
(br 224
(k 9 15 0x10f2ca2ce4fc674768ad07d95259d6b2b4dd60433a9f99a52cf31471e61e6b399616721e63443ccd5acd50b59e605ba3e79879af2ad85cd472ee43d591592d66a81ea47c990f562c47ccd3cd6764c29e29ec3aca27e0c0b0e9f96e0dd604c75ac3d4a78b295ebb861cbb8ee32c57a1e2e627eb2879ab62ca56c6055915ebba3e1562dc5788f98604799a8f8af11f264f359c1368f8c09792d67a8605672bd4746c19e39c5b8c359c292cc98d18d3d56b2b62b61eab395a30422cb90d8ad6448d15942d6c59772f2ac8224ad5f4cd1732fae4861d6731a5ac5cc33e7aace5ad792a45f42b6c797711f51c196b588f99aa987a98d59d790c7af22f2b39772e65f55964c3743883d56b0cd5e4ad16a0b53d499605070678dd6c439cbe8f50c16743cc6d97d2b45f4dd17d1ea1ea5688f9ba1bace8beb2254b2619d5ccb299532223abc85aded0ad64c2b472932be97639a15a3047c8cf5e45e5910c11652259d02895a16e2d42e9123e467afa668be859c539e6678be9ce2fa3cc73b3aa583947aafa67426cdd19a1ea33c7285b826c578f22ce5894e6e84789929e6d95ac0aae2d618b5ad570c5aaeac8c098b16b2bd67059cb5b1a675815dc30e33454b3a10761cbb8838cd59d8d1070c13dc7d95ab282a50707ab7a2ca7b869c5958f6f4db2b463cb585790759d8d06089943ced5e539)
(k 9 16 0x1328d9ca2e456855d8b2ce5e4f910f3244fc569da192ce83cc5891a6e83ec3d50714e08d3d4b74fc2cc53d8b2f21fcb39ce1ce2cc3cc55d7d29c638599b61ea1325c96e8f8438ab16e29c9d85b99647c354468ed39d0f64c33aad96b13f21e14e2dd1f19d51d1b10f23e658d898d0ce91a2b57919d2eac88878cf5f50717717d5ccc5883b1a2e25dd917240692ceab99e19e73873a0e2ea634c88c8ae29f841c5ba924ec738cb2ce8785385397d2e446c839661ce14e798538569da679368fb264d8f52fa2344e8598cf20e5691d0adb9a5e4f915363411a33cad3743ecb38e98f934e32d6b675812a415347c9faea5ccad8678d51822dc47c73b26bb87b8bca1eb583056b175355670db0dd1865ad9d1c923e15ac0b161915f43b58159c15a678469f23057955c59c26455ca736c2e5770469ea5ac5796e2ce5e45a99e0f533c8f8af30c234608b918611aca8b539d072ec17941c7987a8cf10721e5b8f35ad9d19d32c1dabc96527632c594bca3e608288810c32a42a46188b3ccad0594a7244d50b70f51cd244d506a94e30d9d08f9e63b4c1234cd0db29e51c7982bcf333c7382f2609ce0cd5e4be8c5ace2f2ce99e2bc33cada3eaba961ee0c89af2fa3dd8b55c3dd671790f55dc14ebcaae1ea3756741c3b4e733c55c55c5f4c3ace19abca0e5786193b1530cd5943b5575e41866e8e71dab38b2876aa65dcad966878b5867aee1eec795b53d39)))))))))
(br 182
(br 164
(br 102
(k 8 13 0x1debe9332f664c58dd13c25e478427c518de95268881112d082841b43e962205ad0a93ead0b9218630e308838db1f43ccb51075e42cc3cd07049374528b13459912f16226630c97b420ef20eb98af9bacc816283b32344e4830d6b684998b5b82bebda1b61de458dd07f97713ec3a66266bc8c38c39122ae61ca1067aaecd9da04fa66778a99d6044a0e2fcef18712f3aca10bf142224e330c0b72fc332ab9a64482aca91f413e4490212f61ca13b4142619ba2489f88111203e9621a661ad60b141d332f2778998919866d822d6b2f21fe999c618622c309ba56b3a3c21dec3876a3e1222041e6838ef17b2c664cb750c8f8f09f913f47c47dcd052b923144fcbba3e7e5dd61da9076b6ac08c98e4ade58c3b5816b45942443748930c3ac7d29e14338cb50838b71433c2c3912294d169416f30c785871873b48967561)
(br 186
(k 8 13 0x1a21de20e689520c73456f07d2ec39c6798a19e31c978bb17719eb79da6185789f9ce6398a1954fce7314bb04f8c318a6d94a19258831cdb1c62ecad16f17676831da5176688e88c49a2314769527f87385d9ce2ee999326542dd871743ecc38910c397720e648da5282ece70c71ce6586198925e5dc5bd872dc18e3985b8a192f264658f215e2ec508da648fa18930e5dc9798a548508a919532c3685ed7324632cb798a61cb104cade28661cbb8c71e62dca914a769d616e1764c8910bb18a688638eb1a2528689522c434c204e718a38c2accf2d417666ce31cd10766cd309f9a6b995a0d31ce6285acd32d464cd161c31c31c5b9521e60892a4e72d425e629d616a2a4bb3b4f5)
(br 210
(k 8 14 0x3ac91016e3e98e3ac1f4bb0c2509ba392744a90744a91f440889107244bd02dc979d6628698c51b41b41b422c7baf254827e7198e33cb50e48ab2a4d32f41b45287b97a6885483d0c731475b3a38834cb308d92f4fc2a43cc6d2ccd10978fa0fa3ec3d09a25e3682bc7d3cc3a99211b0b51a297a7e0639528d9d62d69198a1d6059a5e50c698db4fc4bceb15748cc567455c4fd1b1c141c31c599074bc11234c73a7e48c83b3a1077b47b52f3acbd08393f1a21a2bc8b334c6d3d452841c6d32439c26cd304d8da5d85298e1b6246718e72a41eea19d60fe2ed072f43d47784751b3ac2be759ce62b8a4c84c826cc39d619261c6d82645da7e7398a3e82ece72340b74fcc39ce38cb503695e2d431ca508d2ec2eccf20e64cd103c94a0638f2528fa14a6885791a0c72944098a6e84c8758bb0cf1a2286718d33dc6d0d3246132758aa11e1b4688891ba1a25287a1ce30cb52f561)
(k 9 15 0x578cf0d338c7599214320e4bceb07b9575f4e310739cbd06496f3dc2c4619d615a2c4d314f15a549ba0ef55c7398a1661ea5488397d2465782a4c543c27e41d732fa699a21c60569ba34cf71c6b586e9f64cc1ee3bd731a15f4d10d12ae4c8e7030cad1236254316647d072ec18e5e8b118a3360eb1a69db0ece86756b1a6ce8ce9d617a2d6ce98ecd9cd30e5f42aecebdac08bd9572ec5acc38b59ba1f561ced034c5b84d98e3a87d3b4302cd8b2b0e6283ad870d09f95e4cdb8a5e8e2276336674ff19d3ac5d2a41ba3d47b8f2085ad654cc71844886e8a13754f0c51f4684d10d15e42c67f89f9ea7682843c98e5ec3b56330ca90910bc98153caf1812f23b4f50cf21e3bc33d1f20e619a605dd2330e7b90f4ec34c718bc9ee13e54cbb8559ee998610a93b4f564c0ff5f42eebe9eab587aaf20a1af6316abafa6189d8be9863fcd112315276976568314b10cb1a21866985895e18a758e60d31621ee6887598a399221422b44ecd118434cc08c09630f755d23061aae6dc5fccbb022ae53d9333ee68a78d306294f55d0f069aaedb99f0e72aec9b361e639c64c838f336c344e303698a3d44fcbd1da6983cd3b1ea6e82f4d318623650cc51da3cc6e9d6c39521793d46283d55727e688ab9da09105e8da244c30c3345575f4bb625bd08eb262aee487ab0227e1ce38c4bc352a4bd063a7e152604d33b4b7855ded20e11e50cbc832c839767382fa6991e2acf73d41ea699e61232f44fcf538c34c9f9da4c80a927c838be8c0a0e6784f97720e5b9ea69850c41d571ee11e9f8c3a3e699e62f2134488cb3442dc7b8730f531c2a4c312216e579c65683dcd30bb861d8f15e302afa0e699ea11238c7999e30e20e2f42ecc52dc60467afa7384fc679e639c7a96f0ad2a45d9a21125bc528449ea76b121ce13f39cbb0c56044fc698cf3ec7b86896f3cc30ced584b5))))
(br 157
(br 102
(k 8 13 0x43c9f8978bcaae45845b0e10f55cc394e1962e661d2f1e62dced0769870ed4fc57a5e1861862dcef1773b5571241fe2ae778db4fc36c8785f9c63fc4fcab9de338ab8cb1fe45822c5a8d14fcf30619773bc47d4313f23e799a61c629e2eeab9de37455c55d6b3ccaf2b43ac7f8284a71a65ac5b9de0bb9d6768769fe3744fcef4bc26c6d811a699362c4ef1baab8bc98713f2aeb58234b717e54cab9da17e689e66086756f0758b4a1e5388f8b734c34ceb14634cb71c62e679a7e2d614ea795edb869a9e5ac6e8ed1a22b53f1821a65bc28c698ad1829f94ed386983ac97b4a3ccc885b8f36753f1a53057711f58c36c798e30d1b4a778e4afa1dac0827e448c13b59d55d61)
(br 210
(k 9 13 0x1ba27e62a5e50c1c639cbb0c31da69aae11f34c30c6986996a7686d83aca932c2a4d30e31a65a97a1521966982a52f3acc50731220718db2f5570bd56ca911f21e39c7598ace8e20c913f56cf303ad4f3244fd5b4bc0f71ce61d4f3ac5d8d32b2a18658718e70e74fcbb0c92bc36c659ee0f738cb504d9772865e8a196a246332604f9314d355c991430759da6583dd4336c53cad95937429ea1853d435e42debcab605eaf2a7ad25483b44d8cb36c342549ba2f269aae14e1e67386daae0f21d4dd03c9ba1ba34cc50ed1d4490f31de2b273869aae1a63ecf766c47c2be759ce3dc3bc73aae6583ad2f1ce3ccff1cc2ca6d8ef0db19634d790a50e7374c30690cb1fe469da5d9821ba2ae3744fce71570cb5bced30428cc918a22cb707356f2dcc109f39c28c6e86598253853d6f2ee579d60659827396a3023027c8c90b72f46e86598a0a73bc8f93f304d309794a1925a83265dc730732454f2d62d4bd08937419b50d4f16a3ecc13dc38c34c2dd3f097b2a61869ad6628a50690b75ac619ba1865e87184c99634cb509798a29434cb53b411a1a4ed0e730cc12ed61)
(br 198
(k 8 13 0x5b8f33743dc658738db1ee2e69f98229e1f6b99829f8a321e688a78608f34fc50d7734c16e5e86e99609134ced604730509d61da698d11841e617a6d8cb0469462dc458d1374f70b708d15e7d8cb0ed3cc7782dd612863fcdb16109a474d1304264768bd0c117a53c7699631217a2c56105096e234c10f7182579ba75ade34253c17e6e8769820cda9e7b99697873836d1f15f3bcd303b55f39c2dc29ce753c32cef3ac5a453cdb1a632a6e87a89915a68872589342609eea187b8a9982799520ef21eaf8af8dd4bc1823743745e9eeb59950c116e39ced1a2b0839c75a5e2dcbb9670e757c57c345693bc3bc30ce747c2d248d6f2ee59cf750cbb)
(k 9 15 0x374648bd1a27b8af02ec56cd33bd570a19b634c1fcd13dcad0e321e1c61366e9ee054cb09924c9f653ceb4bc34c688b78a93dcf307d9ba36c1eeb597639c3bcb79a20d31561a25d9ee29c3fce764c624a93041fe1761fe2b4c93dce30b18448f93dce332c38ced0978cb1cc3dca90978af96e628b181e4b3264b09965d9ce1792a4c085e4f698155c47d4326423e2a455d81714f307b9e61eeab88fa8656839ccb0449ea5b94313f3cd8904d0659ce5e8648af9da48c7cb02b09a616e3b43b4658ff0a13cc73304b5039d573041567b9ee3bc8f9822dc6582c53f3ccd306483e8d1374f728c1a6648558d332c61060a5e3cceb0d307a9a6568e707a9a6c48c12d43ac3dc7599619234cf30b51b633a24423c4895a1ce4d9a61893745684d8912f45a9eeabb020d1684684c9864c79bd2c3af21da19662b0210f1eea995b0ed1795a5570d310f1eeab92f286c382bc54c759929785e871a5eab8f36459d058cf70b761d433027b9930dd61c9f871ac61ba75a5e32661c9f9e61c61a6778658b739c2f4c58d10d12bc1f46e82e9a26d8b53dd576243cc2dd4317955c3bc79a7e1a22d2658d31ba324f711f1ee5a83dc778d10d33b5570ef32c6ea1e56836d872ca684b4855d9b3b455c34c6db0ebc98254818958cb4ab6978b397b1890dd47c73ac6a18a196b3043dc30d690dd644768978628dd1a25b89196b2f26587396ac486d87b9ba2f2718c309b1c66885a4d13bc38cb50ef2467695a2d21ee688ed305572edbd))))
(br 159
(br 102
(k 9 16 0x28656c28d571423ea5cc2fd2f14218e374778fab582ac5b8ef1dab5b0e04fab25e8af142216aba660db2ca5dd57038c7d1572ca548ee13628cf50db2f41f431cdb2841c63b8678893d45e8b2942564a75ac16e5cc27cd355d330c797761c508285575cced17438c604b295b0f51de38c5aaaec386e8548c92bc3bd1f0d33d41925088f8f936c36cf30db1622ace31f41ea698af3cc31d2317e34c55ca33bc2ace322c3d4b55ac0c39e642caf0f32c434d7755c2c4699ea18157cd699133a50a660a16443d4284ef0c894271aae1c61c67a8ef50d4f1572ca6895a1ba2ae53c698a79d65382ec6982bcb29572c48b142778dd1b6b586d95f2ee3fc55cef06756955cf34cc19d142bbaae1e636c33c79aee8f844897966284bd3b409b3bcaf344c10449b61c6a795f02ace31f5771a506e8fa1846787c91ace83e5a55cc33a58b02b58c08569a65a8d10468b129c768478af18e2fc538478bf15e449c634442cdb2f40db2bd9d0c895e6956b29e15e68aca16e3ac718b28f90d31432bcb99de08f2bc2bc7d3cd6b0eb1433bd4f1432d430262844b3a768ee29e1432e6778f35ac5acbb84f9e636ced47d61)
(br 93
(k 8 13 0x1b65e8ed0b72d439cc51a21c648c67857d6b36c34cb51773b4ad0ed31a0c5234124bd6959d0e31da2663b4db0ed33c2d42d4ed39c3b4d15d4f50679ea18933c7a8a13b47186295f39c3446d82dc6098a738739c6b09fe33a5945a56b16e7a860aca2bc42c6d8b716aab9a634a1b6ab8b52fc4cca18264b5564b48c139c1b4ba94316a16a73b221de34c6d8e710758c4bcbb8778d35ac374db55d730cf1a6374286609ceafa3a1ce2b257d430b196e4bced2c21da1a539cc51924c8b995f05997a234694a13b4c1039d6350c39d616540cf30473ac21ce2465183dd23305433eceb)
(br 84
(k 8 12 0x1892dc8d8689320e31b64c9a63bd771ba7198d2b41ba698ef0bd1ba6db125786787795e069294db30450c50cc139c39c6886896e2ea5a8c536c5686d9ba2cc36ce30b339c3b4f331c2f4adb1a27cbb8c8aca56a46ad9e657c5a44c9ce17a264f97142d6568991713b59d0738f9644c0aea699ea1de18e738638cf169374f3099982182a79b61562fcb98ab9ba39cf716a16a5d4312afb1a1821c462b4a2d63cc5bad6d287396a57c1ba31479b4a1ce5ab0ec087b8c120e46c11ec79e616acaad269a3a0db3bc31cf50db3cc0d2509da1b63ccd11c639cff12f1a52849985eb0e16e31c629ea0a196ec497520e305630634a130423a8db8a0c697aa1b12182ba833ce71ea978baa0eaf84c8fb5942dc50c46c5b97ac486254326469416ec7a8639cc153ceb)
(k 9 15 0x1ea5188f86e9ea18e6795a18e5a85d4f53442ea509921771773745dc2dd1d1f21e62b49f2d45d4d13d4d30b511d1ea69838c7986998e7a8698579b62d4798e332416a7a9da1922b4698c73746115f12f3ec46d4f0e72c276834a4c992309d6c087f87fac241c284689e623e47436cff3043d45dca1a9e7b828c3b45399e7a8678c714e264bd1ba17a64819e5397a6082dcc50cf46c19ea19824bc324610f331ca13ac1826487599e36c4bc608f33743743747998e344612bc15e7996ab781ea7b9ba16e3fc7b9b62c236c978f311f2e6ba98e1420a718ef697a18a7a9753ac36c1c6638639ce18e7597a10b20e6385096e2f4dd09911d1da5684756b2c4d3031c6d8b59a6c38eb39ade98a0eb6f4579920c531c18e769b615e38c768eb3243ecd35d581031cb71a67383d4d33cc39ced16b1a6584e31611e66496f2d43241667387f9b660836d4f0aa1fe5cd8d0e75d4c70c50839ce688e32d46985e987053cb561ce70ef1ceb9a3a1ba36c5a816ae299d2eac397331c15b41c7b8a710eb58e705b9ee9186389f0ad2dcf334cf564c2b22b26e8c93ac2ae1ce9996e41cc70b734c6046385a9a21a625e6398a16e2ae5a92f2f416e314c70bd34d9d1c417ad58af9ce3425655708d97ac083ac7d16a16a34cbd1a216a2366998af6831c7d0759ce11a6998a1225eb3a4c8578ac8bd5948f83e4db0dd2bc73aae0fb3743ece70c5264474d10a13b44908e9ce3446d8ed0918d355d4f0bd1ce674eb6d42bc36cbd1a2326739fe60836c638629a6af8af9922e6688af98233a47d590f534c798e32d41c65a95e2fc344c71921b634cc511d305575d405398a73826c9914609b264b706d29cbd0e70992f4c13ac1827594a21636c3ac3bcaf3043567591f0e32bcb296e2861ab2bcb739d4f0c50e33443ac6d8e32f43045e8d11732d4e73fd6169473))))
(br 161
(br 102
(k 8 12 0x20e266b48b791b1a6a9822cef0c31e636d870ef34c112618f31b6838af0d30d33b4cf55c47cb188faae23e17734cef0ef32c4d0e31de508998e30c6abe1e6ab9773bcaf0ab99e3cc34c6d8cf47c19e3b88716e15ebb9de1a61620c234c8930c34d330ab2d5073d45bc4cd590e31a30ef41c578cf3ccd330c18683a6620e16269af2abb3a568c396308f8ee41c4d0bb9de7799934a2686644d47c67aae1de08f3bc4489a57857cbb8a73bcab876a3e2ce55ccf28414e1365b9d632c3accf1a636cbd0a9a0e33cb38a9a3e0f33bc6d866d8b2f6618c7b0e1873bd7908f9b6768cf55d9d3042bc8f9ad31a30e66cef41cd2b0eb497d2ee6783bd872bd570af5cc3cc322c39de30e64ced47df10b716947c34aab9de65861c838cf55c30cb58bb9da8f8718bb9de0e35ec77ad657b3a2ae38c3ad2f23e0a73ad072f561)
(br 93
(k 8 15 0x6f4690f934c50aae778bb9572bc2eeb9a5e0699de57c3e4db55c5ea0e1ba0bb9a6cf96f3bd1f1c616e16e4d88396a0a1234284dd3043047c932739862be5dc1ba3046948d15e33ce71a636d570664fb374c98e32c6978688c53bc15e778264c517a1325a8c139d074741da5e86948d17a23e3dcb50da4c81e5bd17415748c6d31a1ce41c7b96a16ab483b45aaaebe8768b518f5ccb4883abeb1b120c52a44c86514a0da68848d071ee0de2dce72d4132628ba1de76aea2be1a648c346779b6ab8618dd1a68f8156918b734c22cdd1792d66d8b541c5ac5a9ee569ea1f65bc3ec73873ac697833a6e8c911e1ba2f4469827d85e93217abc9ee0e74cc5ccc341c2666acb796331a5b8998d0ac62fab49ce17a5e50757ceb)
(k 9 17 0x3dc344659ea17516e264f519219b2a636c33c9f3d4ad34c284eb0779a628c34447cd31de1ba34cb70d139cf511d3045fc39c60a9e2ee7790725e758a792f23e20e39cf52d41e646c659820dd1a10c355ce7304af0ab8c13bc3d43cc6fd7755d070bb96939c39c61a0e2bd5f0990e73054f0ed1ba3145ea3e6982bc7a9a237464839caf196609ee1ce1960b7314e70e73043050757c39cafa5e19639c39cc10993d54f3ada51cc1b647436cc31333cc5780cf284c355c36caf3bc58c5d5570af34aa78bd986739821570fb1e65799e15e778438a715e26ce715720e11615abe8af3bc3b45b9ce6182ee768e71b63245b9868f8f31b62ac618af90e0de99a0e27c48c839693bc1128f96939c3267388fa0e5b8634e738cf534c2bc55ccf0af36c2dce709f0919a627c578e72f434cb716b1ce4bccb0bd29e6d8368992ea234d13d4f718d0f541c61cd58c6982738684c10c79876f4838c3b1ac4ac61c557c58c7ab420cf57d895d4182af87a98741cbb8cea5eb48ba8f719e4bc5d50754c17ac483bd891893dcf506e96e312659ce1892f49918f17a19e73982a79d65486d8af048ca308b2ccd115336cf50ef11f36c2ae7987d9da19e32cef0cb2666d9861ba36d1d3043dc2dcc38ef0dd1967bb1a19218661cbd41c17a3058d14e1f67b99e2e620e5e8f50dd12f2ee5eac232ca7b4a19e192578629ea25e3dccb5d4eb0f32d56f)))
(k 8 13 0x1ee32414ac38ab31c7583b4c70c938c264584c53127583fce31ce5ab020cb1c66386e8c728c374af0c72d42ae6e83dcabb4a739821ce0c1595a53ac3b4314314cb3ac718264eb325811cc19232c689ee15e17e6387bb1a718b50f70af0e71c6344f70eb61dc51c47b42f4eb1ed684991692c61c6c38b719e5e8e71c61ea6886359b32cf70f52ae604b562415666cb49461ce3ac730a31da39c594eb6943b4778bd9ce55cc3304a906ea163fc304ed05196161c284c13bc32c594c13accd02ecabb1e65855cdd17718f3d5910a917eb4854982326344608dd2945fceb3dc15630cdd17e0cd17a6fd9134c6442f4bf3ac1ea668bf1d61ea3357f0eb5bd9b0eb17e73a0e0c332d5f0c78cb1931527a9320b51ea54863b261ba6695a0a136c6e836dc50db54cc71fec0836cf70db1a6c0b1205bb26d58cd30439c64c73b12064ca53dcdb1ba33460b1e1ba85839cf75dd5753d33)))))
(br 178
(br 167
(br 102
(k 8 14 0x33c7c8bc8d33bc46ce303ea5e314eb1120b74bc22cc555d71284b11cc8b3141cd793bc688779860c53bcd316b3e4434e50c32f26d9821821823bd8d0449a623e6d833cd338c39471a160a17b4305b13bd5707295730e2f2609de42d2f0e508934c34cf517727e33ce346cad15f1a60fa36d0b1ea21611a5f88595e216679c60f52343e8bc8c6982509de6a8629a50db42c2b45b8db34c29c31c538c10c161d5f18734c25ec098d1a561cb73ac15e4fd0b0d3112d288d38c5e46084595a0ea2c4488810cb234c53bd61)
(br 198
(k 8 14 0x3941ca284eb32c3acc70b733c3fc5b8e53045bc64d0d25e52cc49aa23ae0ade69431c5bb266d9821b6688639c60b92b2609ca1ee3946099605ba16b787ab120a15bcef35404c97a2e4d515a33d933022dc36c3bca9304d35ac296728678569b66982b4db57c17ac096f15a11f34c7db265ba360e8a7e5e8c48c4a4617ad28394b742d6f0b708696ed28615b33126987d9dec98ac8e8abe2be8e8469721a6d28f2860a3ac48738fb15a77a9611a16e33c7c95a0da0da698cf2463e4bd60561)
(k 9 15 0x1ea12f2e4e51ed25ec083e58112f2e5d51971a62d2b592f0719b75e5570d11b634c7a8c16242dc3bccf19631d970c92a48598938c312ab9b60db0da395573121b68d9a6c085ad851231a62f25488d8cb1b64bd8165c5e4c50c51b15e4ef0779ca1ea7b87b9822d63d4d31fec4b261de1826d91b18a19e1de3268d9b6698578d30d363c36c728cf48d890c59ca97a96de836846c7d1ea754a91ca236246ab8698b73129f848c264eb27e7a9522b260b4a1f6314c48698e515225e758da0e67cb020c12a42dce50a96956f1810da1811b4d3033d89604e51893ac34c729f21fe1ca8d8679a6d28c49593054b11b2c218125e728c08da25e302b0b4a1a6161694b764c608e634a1a64bc6d11b181584e51613054b6b418e305932160b139426cf716b302698c99d61b660b122e22f255cc3b62097b2ed88d89a6c0839c718d355c33c71a5e1b634d1b62436cc12a41a6e683eb6a5e42f2dc8e6305a5069aae1a646db111b0e51a646cdb62430c8d9822e25e436d893543ac3fc72b1297a96de97a31261c3dc69b2634ab78728d360431c7b8e70b939412336c679ca38cad55c3dc3dccf4bc3dc5c94b3da31252ce50859cab79aa34a36c64c698f734a5c98217a314609d68687787787c96e46c659a618a624a306cd712f2de9ed13f1f2d88b48679a61f26289f9a2c49521571a6b89690689b6c48312399cec99820c736c718699ce1bd1bd314e73054b0db2161cd305895bc3446284fc679ee31468b122641c69f98e1ee1860db314d339cc16951d)))
(br 165
(k 9 16 0x1e638c738919aa18e6d8609fe0c5946778548ef38c698db3341ce9f8739828e8698738f347439c779ea4c87983251d0d33ccc09327583bc7999a1de5c879825e67b167785e9ce7a8668c70669e6678e70ac98226e5191b394ff1590d28aa304c08b09ca564eb0bd3d4990e50569a67a8c109799e3fcb48c1334334799d61a63267f87f9d61fe9187f9610a9142669b6c087f86a87f982778778679a639c63cd53d43d4f305199e39c7f8f3139304eb5dc06999e5c8cd55c55d970bd304585a51a56755929d790669824740e73fcc123ab08ab8cd182474b1996157564d50b19fe1debb873a3a3d52f0cd0779a6bb836d1d2b260832ccd3fc1526691d31cf33442b43cceb19a2ae26e7591b1826d830e539de9185799205d9d630a3ad391e69b853b4e1823ad870cf59c304e73fc0ef2b4f50ad334112668e567415a718334af0ef304f330e304ef2f23152f2367f8568679e61ca8d833c5e4669829c8638eb15e7991b3fdb3057c669fe38c334d89793bd390ef3552304bcab9de668e30c13acc95dc4e44dd890bca727f85e57d39c394634629fe3243255f4bd630ab9ce2f232eab9de2f2bd8ab98a2c20ff2de9ca6e1de5ed57236d1ab21a61373cc3fc63a5e758e30f3161304e716f0f355d590578c73acc90ff36d1d30c15a2f5590c69ce8e8c08beac618a3bc73ab21ca0af18530ce52b45c9fe9c82a46295e3bc182629ce186678e3028cef3fce54bc15f26ce51a68d87786d8ff2ee564c106d982578d33ccfb)
(br 157
(br 171
(k 8 14 0x1ee2bc6f4b73547987c9ce15e728cd0ac9a6778d287ca1e2467b86d8d339443c7c82bcf70e543d235e4434ce91d304990e33546d9761c65785b8cb19236cf717923a246868ad0da6985c98221a2e4bc8c13943047b8f30f71364e4d513f36c3dce30b71825f44fcdb3958710b21e36c7799a5385f82465b9ca2fccb0e50c10af2dc64c5d8c126cd53dc1a54fcf70e519a879a61ee19a7c8c136c1b6354f70f734c6684c97e798694b90db3143ccc90d33542b4c11ca1a6668ad8cd18b1325f8d338cef5ac312368172c99a62ec60a1a1821b51d06d5f43165e4d31933167b8af0569ee15a779760db2b4c16f426c2b48681f4af11a5b9765bce504f9de2c2798b096e16e1c691b621e66099a68860879a5e16936cac97d39c2fccd0f917a1ce608cd18b2f272a1e1a60a9192b484599a2ec7b19532268c5f55b2243242b669ad6bb834ccd3e45e45082bd9d2342f2ac8db2b4c13bcc3)
(k 9 17 0x4d9ce36c778c10c15bc15a6898d1ca5d8a495e3340f72ecd50b31aa668608c5061982186669de1763043bccd2dc4fcd30614bda7e5bcf723e33a0c35ec699ca63466a1e12222c7b8c99a6304ef355591810698e32dd3f10f61d5b5ac3ac7d8c98c997619a38d7705b98a13264864ade39432c6196f06493234a5b854b7ac397a334eb04c9922d66a87799a1ca334d11c69fa921ee38c0c9264eb2d2d9aa62be60838d3f21e3ad5b4bc5643ac196758d33947bb022b2605a506099d5ec5eda53342f6bfb261f25ed8d0f7055982778609b60fb304e707bb1a1a2608698db1467296e17a3145c87d982d286950d19334413668b1a31a31a7797b0db1c6d282e5a53956b2ec34c6485b97a3158118d1a51233bc698bd9c6b599a9f86d8729890db69477ad619a3dc2dce5032ce51dec6982688564c13ec18a7d9d60ef30419a5b9d661adeb08c68698f71866a8699721ce6287d8b39866091aac87d83bc7da7e3fc878728ef0fb34cf7564ad1a35f4382694ceab25e8dc86f4e6877b1ab5ab26683ad2f0d343c39cdb0db3dd5306592316e698d6856b1a6d97d19aaf85b96713f0cd1b687ad621ec3897986ada720b73446084f86896e2fcc387386893236c8e82dcd1334c10a499a54a7e0adb0e5dcbda3e23e5ac2b4868cd3447da7e1b719d2653f59cd303e99a17b33434a668d54fcb7a92578698c3192186668a73ac5bc5c8cb0b934c244578569a66a8579921a62dcac98219d524a93dcf3))
(br 159
(k 9 15 0x4344359505696e1a6628c71831a628cc90d338d1d1890c91a63151d35ac085488e85b97a698d51b6634f51610d30b733a7788d9d62c2718e75dc19a2f5813d419ac08c085e99ab09fe19a34d1d0c521a3fc1d6868869aa1aa72ab22c2c691d654a710d0ab9613359525e304798718f33345ca1a37a7a98d5dc1ce8681525c95ade8c899a3d4c6ac62c2334774735a537ad19751cd1a35858d0ba961434434bb655591071e618456829ce7304304af07798e184a30f32923126095211a55cc4841ce764cba8f334c3bcab8839ea5d8664ad3351d3440c097a614b1b7a046b9a695591612f58d0d30d53dc72a1a5c842c42ce31b610e2841dc509367788b3245f8d30872845583b96e79ab203550b1f4e31a62c233a3547d1a2778665491a533a579e6bb99a17634c31a6995a069ab20bb6f4c691a6a8bb88d3159d1813226346959d2f41a6458d515915934d9d1a2669ea17a33c6883957b3342dc2dcbb19a2a4e307295a2e65846943cd77674c8850b02668ce8cd634ef0ef19a312549b61b61de6698a7f831c26c5f86095a11e5c8d134cf30c13dc28c578629a6778798518f32b4608d33343145e85395a15a688cd1826d82dcc71762f642ccd1a671a3ab58b08718c9246c09bd12f65446c5c8ad17a0e717a75982ac89cac618a434434c1064b022e4394608bb564ad11b146304bd3fcfb)
(br 155
(k 9 16 0x1871ea21e7f8624ff58c1bd6046685eac6bc9d619558c6043343acb721e9c83cc654eb2dc1f6608619ca3ad9d5bd971391752dc8786285bac2b78b099a16f2345e8cd305a51392ea0a35acf730cbb8c733a33a7b8e5072986668ce85099a60833a5098626430cb70fb304eb5bc30430ccd43cef56430d5f06d9d61ea0c362473ac632e1865192f1322ea608c79e67595221e3d441c312b1a7218f4e59912f61c2f2679825d4eb075ac6304639ce62831ce70cd17a3042ea64a5e0cd58d073ad5f54c3cc4bceb19718b2ee7799a0cd41da5033ca30cf176618cd3ac1d630ccd5dc5dd610bb99a39c28c1f4bb344334eb41c334d55ec1765685dab22fa7a8649d6ba8af8d519ab18838f319e0bd41c7a9b61866a8e50c31ca34a62828d6131230cbd1e67586783bcc341c564c58c3aee798eb3356f52430c30ce70c338c38c739761c6668608cd18a16e6186182ecc341c674c116b33a5e463cc5982669deac86a97d0678c31de5d95a2c60d126cf72f4344a90bb1b638c6195e06195a678de8bd2fa8398e062cf33bd6b1992b258cc31a2669ea0bb41c60831cd13cc33c2b65d8ba99e0ad22ccd15e6185e45099a799de1072ec638548bb304e747557)
(k 9 15 0x2f2de862d7d1b638c7398616b33a16e5f4c5986bb83bcc120e33d7933417634c63b4a2462465b8db20e4d9a33161233dca718e5e8bc98b30dbd06984c8c32f577316ce8bc834d7929c1b653b0e316ce8ce867af26199a7a85f442d9d5bc62d570665670c3615bd1c137a346e699a3326e4d283356f066b1687b9ac6ad62ce39c508b90e7314fb18d6555918b0b919ebc8186de9725e82e45acbd34c62ab21165646199a0bf840a5edeaf22b218acab3a19d2358d0838db5e4cd3ac57c6a841c30ccf2b46355f34c33a8387599e39cc505e50734c1a6bc99e25e5e4eb04c97934cf72f41a6315bd31a638186af8619a6838205791866799a7aaa61ea1991f43fc66b9a30e5643bcf50d51c639a728fadead608b0779165099a1a6394bd1d619e1d6978ff58c3ac7a87799a675775e425eb183bcad17a7a8568b197a61cff1770a92d636d790b767458cbc9873fccd0bd9fe3bd5930d5b18918a3d42b4bb95215219a758799615f477986ce8d13357732a19a33a3cd071b13122c2669d68eb0e2ee0ce9de3ad1d1ea4bcad33a1a6b58699e6bb8bb9aa66b320c91523151d07592f20e8e97a23a66b4a026cc71a63dd1d034cf72cd8b1b35dc4743bcc5097a3a5dcbd19a75b0ec985e50730e1ea20eacafa1a25846a99a0a35ac44b62ee9755dc0798ef5accd0cd39577674ca8ca830cad16b335590ce9861e62ec2b438d9d3356b326bbb7a1872be1bd3ad2f2dc34d7707308b15e34cbb02b5793bc2bc699862f26899a176334eb41c25e628d139c7ba3abd831d1d0f50758cf46cc4a3a2365e95219657c6a8568d141c2bec497a5d8394ad1aa66ac617d0d567475ab23d43dd8b0bab5a5f57705d9b619e63813264b62674c483159d694eb0c73451d07f977674e50f321e0ef2b26196341c30cb199e2c275828cef044b3a618d15dccd5bd49))))))
(br 164
(br 194
(k 9 16 0x4cb3a758839b64e8a585787f94f2a5812b43aca509d0509d60f434c6593a4c83ac9d584264a5077952569a54742bc5d80c75bc991551d1592b4f682ccb7a7630c5d8738f70639deb794b1662ed1d274ba9aa27638c2464e9aa5a833c659620599325a8264e70e70e25a9964e830c186bc96e5a8699760d35e4c70b532c6d861846844b125a99e5685bc2eabc9764e82cc550992de52c5d93a8e9aa7a82f6b5b7a7b4b084bc7f88f98b2f2a7846ab225e619896f4ad04c9965841765bc99354584ff09d14b2b44ecd4ade618eb0990ad14b30c8d0d527559674e50cb1aa1a679863c41d3f0a92fdbd474b186a91d56434c599ea43d614dc83af657c5091f05b9d63956f30e2c2d2873897abe61cd88d352cc311b0c347c2945795a5846a86187b9961ee6a84e95a50a9e14a23659856b161860aa579aa15b15275b3a9987b8c70b59462ecb0a5e12f67428458b1230213a588a558453c978af8afa5e758af14a5496e23e799f66e83258117516a30d5914a1d613a5d4bb07791f294e503bca5264c70e72d4cb09d1920bf3ac5d4c917530ca9064b02152de86594a186ba9762d42a4ba89d16a638678639321bd52cc33952f054aea2dc3bc56ca90c347cd307a8d32a4c73cced)
(br 142
(k 9 18 0x7598a1926a8b098930c18abb83bcc55bc162b09ba7dbaa06e8718ef31c3ecd36044dcbb5ac3ed5907595218722cc514215b61cb115abc8c485eaf261b7a1de0ef34c718eb5e4ac961065d6f5e4c1850c8961c5e57b30ccd1bd0628649622ddd513ab085b8dd18431c264612d43dc5a87584c9a60c25a96e13a6db121aa13a16e5ab120cf2d44eac25d82dc3d5630d35ac36c7598a3aa7b4b98b99b65acdd624a915718a312b1862ad607b1d6264c51924e82cc55ce7264719892d43ac4e8b519eb08ce8fb055584dd605950c51b32d44e94b2de09913a7d8b196ac08c0af20c2274326b19812d4a596f625ad03e97a2f25aca90c0ad66e8ac99a18134c2bc5288b1a61d6604a916a628b5822ceb15e2d43aca909b34d7907596b2a47d8b50a9675812f41c52d579344710fb30e16638c62ad60c99a6838a50c518132ceb19314a688778f31c620e69ab6bc8698c92f22f2628d16642b6bc85ead61d662b3a1ea16ab58d118aca839cb517a0f52d5ed0eb3145e4d11937645bcb58bd6755926406d264599a638c678890c39073ac36c73aae2ae31e69ae60b734d5f0eb5bc27e718db5acbd0a90ff1b457cb595b34c1e67a8e72d4d1033cd32a456ceb16a6281f4369522342f48914a2be0da5d85b9ee509bac4b4a33a22c5d8c71522bc7b8ef143274254d32642756132430c64830e649793bcd31b638cad0224ad2c26696219a5a8678658c709934c1c4cf055d0734c6795a5a9ea07d69446cb50369765782d56131c30e10e2545da8616a2b48f1668395b34c0b33ccad334d10508fb154b5857c5d8f70c31b4a116b2a41fc1b4bb3458907dbaab08619613340f77056b1a22a4ad3757d)
(br 190
(br 122
(k 8 13 0x797056b6f41c13dcdd1da4e8cd0891431c4b51331861576f4ed16a5485a8d28699661124ebda4c8698388e72d41a61a88f68c55265a537a16613419e738e20e24496a5e8dd0b50c32940a3a86659d634c5adbd1c46e93a1623dc638b50e216a374a919b10730cd32b5c50e71b634c286718db0a934cad1a20812d42d49914a2b46046bcc72a4ed5d409114467841cd30a59a6679125a8688619522b62a8344699222a5a50699222642a8712d4bd0a91762be699da1b63b45a8c3055ced0732648934c9d0950d12a4d289d37589)
(k 9 16 0x67434cce9e638c2c2768d13bc2bc3ccd31571de375c11ca56841d3319b2ee3b5610ed6743945d8cd066aae5d52319705699ebdb7a2de598ba91f56c5845bccc8ccaaece9755dc344668779a639d0730c3344e8728cd2b41a632a729863ed613741de3b45d8cd30c274dd11b0c31bab0975394a55644bcbd8624ed604c385d8394c9aeebd85db2a0c964d872960fb0da5e85e8cb3b42743eda532416e7d9bac0ac21876056f097b1233a839612ea2ee312674b0887aea768675610c91ba83b0ec08deaf2ad8ba8d29ed0998c3275c51a5674bd0d29612ea3689993a2ea769920b71f6b08b0a866eab2061a0ebb844ab234a3b561334eb19d2be15a1a2c495f2a40dd3ec34ced584658f310f2ee1ba7bad60d33cd8760467421ec395a66879877877a5eb595918958593016e97ac243c564f768c34697abe38aca9870dd08f9ba1469796e3bc6182bcf732c878bb9c61ee698698c49ee79ad6bd85d90f2160bb5dcef0af3ec57c61d433ac334f306ead67bade9d8186b78e70ad33abb96e2ea1a2838cd3bc36c3bcbb1eec497517b2b4d10c095a71854833ca938cbd0bb0cf196639da16633a33d1b2ea2b4e505495a1123025682259d5dcef3356b0db1a231c7687585d4c931c31cd13bc46c569ca0c71863cc76ade0c73958107d0e517ab784e8e530ec09d61d6394718ed2ecb71872ea7942d64ccc90cf3b5812a42dc56899981133674c39de1771da4498715abd99aad83958906d1ca5d4bb0ed0bb39461cad3bc1f4528e5192d28c49a51810c917ad2af60c9605872dc1a2d299ab08cc8d587298134a6acb730eb08638eb30e838d69891890c3b122b4b33951b57cff))
(k 8 13 0x36c1cc43c992de37a64864b02758629fe0cb39c1326996a102629ea1072ec619aa2b618676559030cc55642c4314bb152ec8c93ac324896740bb56c1766d8b758c36d6f3d47f833c369eac082dcf52c62c65dcff67c3fcb1b1e62cbb0c711609f34c678512d5930f516ac095905dac63122a4f52b261b7a1761c60e2729fece95a07d28456467ade23e5485285b95a1de15a638b72a439c9d1770b74fc20411e549e6638cf2d4132274549de39cbb3d46043125697628c3249d0ad976548264b7394ff0b71762864bc5dd5b1ea2eeb19520c7196c98a929431c5b8bb1532865498a097b12548b70a132d8105ba861eac48a18cb3156f3aced))))
(br 172
(br 186
(k 9 19 0x1aa10d1794754721e3fccb07d21a13f2e4e511d21a6a8ed39c1426ab3a0b595a6986996a142638638b50ad34d7905b9a61aa63b3a7a8a3943077868a0e6985b9aa3146cc6a98e7a80ed34cef0779a6bd8c751c9b86386cd0d654608cab3a3b4d18fb4fc26cbb875afe11d21a5ca7ea19ce1791331a28e8ed3bc6546e5790f7346a1afe1de7f90f32c2d43445a8a523e284abb3639c134b573447c738cb61434c39ceb0cb31cc50c513f18e5a9ea76832cdcafa087956688ed39c509cd1f41222645087586598e1d61f673982628e53b59d07d06396a284f514a0fa2d4b91573243465a9826751d694731791793143942646498e2d43acd33b44743150d33a346e68b0b2a3ec3ac18a4c9ea1d6739da9f86997954c1426487598a1ce72a6e33a1d6768b90734eb284c90f31ce5a87595332d33604142d493f03edd14dc99b3a1d6e68ce860b9a6283e8619773b4304284eb19662b4a1d6336352f09da18e186304ed0c3196758d57343ad791a53955f0a139a186ce8639ea3ac284638f511d3ad470f511d1aace91f4fc3accb3bc4fd0b5bc1b31aa6286a839daf3bcb70629ea474d30c51ce2c2ab8629aabd88ea1623a18a768fb57c0b72d4f50f53143e99d6953f11d33a16a8685a9da284474284658e71f476b4a21a352d2a3e033ce7474b515a1a2769ea1d63d4508274f50c33bc2ee4e8fb3ad9d15f0a14fc779da62a8618a1ce304ed0f50b339c6a4a10739dabc8fb18aaf86187699d23aab8674c53d441c609ce77a6e5d87b8ce8ad0c30db2b4a13043bc7598a18a30cd515f3b45f427e12231c5d9f68698a2666a8614b93040ca98a5c9a3434b50b30b7132628674990c514e488598b73fcc13b42e4674c50af98a76843d9d304c339c39cca8c31321dd2e58d0e715a314ed3d539)
(br 194
(k 9 17 0x5a8a10f515a5c8c90c711d284488b93540d341d475cc16a6a90739c5ec4754f14f4cc4ccb51da658738b599633a43434d8d3553b1470b515a4742ce7ab8218d3d4b907bad69da7e10f32cb9887a760f3264b089f90f16a6a9cebd82b4b911d324728bd9332764fcd53bc21e9da160d33b4b08b09ca2c26499d1bad28b9834c6a9de9d84ccef0a7932698b517b3b4e70474e74fd0b0e719609daf6b088fa365aced09f91ace91d073a7e4ecdd694c11cc4ec33a4e853933375070859921a64c8b53cc1da648e533a8d8659dede98d0b72743b46eabe42c32c4ec8f9473cc4fd0734c34d0f0ef17234c234dd3dc1e67696a2367295a14a13a374ad09d09d1543b5a532415a294cb3945c89f97b2be34c7396ab0b021b638c3d4d311f1ce60873ac207aad66ea0e1ea1ea4c8b53545ec5a86e89b16e1c643c7786e9ee2dc8d0ef30443cc35ac34c5b86ea1618632d7b0b757c2dc6eb4a37257c5eda53042be469aab0a7618217957d0704c8c341cef1aa9b8778ff23619618d35431a46982374e741d332ec53c64cb18d50b934c43cc316a0c130d1f0e711f34c34da50738d2a8ebc9de1823943acd357ccb5844ccbc8186569426082ee509827686787a9de698354ef39c34c73af67983b429cf557cbb83d4d323a18634ced0e526cc746d4b0d518621a5c86085b8b3869a9e7b834d8d3bc32e7ba1e6a8879869d87b94f19d13a60830cef1ca53cad16a2ce31aa79aa6582dc3dcd54ec32cc337426630c598991aa1866991a39a264634d52e439a332704599326093a07913a264b933a304e509f9321b46cc354ab2346088693a5a84e8a1374e70cb8aa3542dc5986a4d32e45ac99976468184d52b413a698b73745a99d3d539)
(br 190
(k 9 15 0x2f4c70f32d41ea5a8ab97a69834cbd1cd17a3d49d0e0979274b91231a656cb50d28da68831d931a61cd186ada3639aab8e0a0ef69320aa4cc9109134cbd1da1227285d8d31da19672912089324990c92843acf6861b32192b48e527418e2a89d1a6394dd09d1692044cc910ed14346c2ae769a629c2fc55cef20e2dd33224bc99ace8c08da861af21cacea9642c2be8d8ce9a619a34c34d1b52c8387857955c3dc778ab9e641d331570f342d3b0ef55c41d3323633ccd1330cd5ecab877a96698b499323e2f6838678ef55cbb0ef2ae72836c698cf26c3d5771ba2ecf750dc1033ced2d42d4d10ed17a1da23e5a9ea3269d9a63895a15f0759dad2a8e3ecb18af8c995f4dc8582dc5e97237e5e4cd695572f613e3bc2be759ce336bd8af97b30c56d0b4ec20e39d930cd58c64cb519339441c2f2654d355c22c30cd333420e66a36d28eb05e8cb64c739ee1da16a5e8e51ba3aa2ae47c83af6d2976a1834ca197a37eab8ad8c31d637434d9332c3bc8f87791f694bd94366c32d1d0d299d2246e9cea5ac22ee1ba2aecd8cb0ff39a5ea666547d843cd30d32fc638ff1de0ff6a4ab99d5dced1670cb0ed59c34c658e5675570dd1ca3486e9075cc3bd3b0dd33a3bca104d9fe37a87875a0e5e868cbd0d3584ce8ceaaebb98618616a264ed0c71ee34cce8674991a66f4ed1ab2d29997a102264674891ba274e50e697a1ca2ec7d16a274b939c33c19d224553345dc5a4919de334b942d39)
(br 142
(k 9 15 0xb5735810c50d137464cf28dd2d61ceccb522e234452cfb15753db53acd39571e6334c18abade5acb9b9a60834cc517abc8b4bb22f21791b4c09ea14ae6864d7329e56ded083aaeec8658269ce609320739326286292a2f46a8568b739c568612346a8a11922f5bd1cd0992ae13f2865d94b39c3d3042861ce9f9321ba508c917a26e2867d86e8db5acc1694694254314991921325e9a62965bc28432c996942d2d297a3743ecc93ac3541ce4c98a1325e8629d517a354a58dd284c7061b4a0994cc9f96f1cc2654b30432660da50d31f6a583dcb717a146628c9604308638eb0d32f46aaf2de8aa1574dc11670cd29422f53f0cb3fcd53bca10c21d45e8508612b46087f8ef2343cc5685b8c244a6616f284c303bd37284c0840b4a2ae69af266b3a07b8926e8d107a8bb344990d30d31ee27e41c52ceb2645db8a14b50d9d2f4266174a117a234cd19d0f737450ceb14f2fe59c42c69b3a29e2dc83a86c78a599633a64ca5853cbfb260ce57c3453f52d4306d57b2eea1976739820799824a8738f527429618e398aa18e52c8b14633a66873982508b799d0e218ea58bb264d5073a0e176b395f26e18e4dc7f8c98d339d4b5858d)
(br 198
(br 70
(k 9 16 0x1ce2cea197f0e720e1963bc4fc4ed4339cd179479472ad60d276830d6b2965fc669ba073a865d857cbb4ec50cc30bb2f63dcf507a9769983dd3b5bc34c6185d9eaa58cd3543d41ce0f2d29ba2665acf57a41a63544e9eaca8304dd3b5390b7a72272cb83343051f1a60dd304699f6a7ad606eb029c82f43dcf54e43050713b1ea6aad610757d1b62c42c43ca59de4dc9c8d52ec3554b236af8cb9461de7b839d5f3ac1da8f99abf89987a9ee1ee52c57cbb5fc2d65d8f758c29c3056b3342663dd6b60c334a5ae2a1b9a1ca09964cd28a1a96335d90bb15a8389b8ef1ce26e2865d883b4a276b7873a96f283ad071ee3b4296a19cee68779072b4c10398f708b0e7304bb2e4394c30ef1861a673a961ee34cf50f5334d55e42162de77a663ec41d790b39860f75dc335674ccbca8620e26eb58bf899ad619a5e50717f20e609de2d66989f9392768582643d4ad34c1aa6993a0991361aa618f25d89d8e73044ece506e8e55dceb08fa0e66a86fa87790b16b34c5a49994b32c8d8618bb9d62eea5a861de4ec4d9aaf285ac911ca2e25bc3bc4cad620ebc8db859b167698231641c9c855ad66e88399ad2b3a1f61ca7f89b8b73ac3fd9d14316e59ccb0eb1bac0827ec09a627e728394c11ba3ac9f96e1827f87185b9a6b38af8759de9ba7617a8389f89f9de8f89f85c887a962ec1ccff186608688c341c4fc52c4a8bc907302e697220e619a621e182619ba1822dc13e609961827284e8c13747944a8fb2e4eb39d61)
(br 42
(k 9 15 0x16f0b79ba0b5a763756f29660868d6b2fe296a197a18266b8ae686a83546097a508794329824e84e92a38a4caf20c37a4eb18234cbd13a13a22426ca1374ca81a46e9827685bcbd0ef3dc6989d86e8ed5fc50cbd17f284c130218221e6e8bd0c11532f46e85c9aa7bad6e6816b7348b2041fca11123b4cd4e43540e750c990cb1ce6085ca1613212a734c11431126eb4a1326a8e60e718233d430ed46c3d4d552c2841426e982224cd09514e7584507bad6e697a274284dd1aa102284cd0913b43742283ed6b734769829cbb213b0993ac5a4e71aa3d434ca18b3a721aab79864e8e513911f27e4e4a5a861392dd9708127226439d4b34cbd06989c9824888904e45b296448bd2744ec6589b17a4c9da17a1ea3ac639420eb284950a19423c8508b7224142618b58699f61869992a1424ec9b04d8c31a49d1120a193e449da609ba09f29c16734ced22430c448c20229865093a2f4224c108b0892dc813359d11f09d0c7374a70ed23e1ba39c21c31c691324e94e0e60e72754b13b1ce6e93e60830c891026684e8ed1a235432c68845902668992dc1363dc2dceb5ec374738758e718e374c31caaf86184e4e73ac1d673a96a187584da7230c39c8fa96698cd2f42644a89f939764182698e7274204cd2e561)
(k 9 16 0x10d099296296254c12f42f539052c95304dd09133425450cb093917b304bd030c95304dd39c1222642f4c134c50ccd0839a619a60869a72cb8a19970cd41c9b54c04a9ba608f56a43742646a4ed2f466b3a182265795dc15abc9a90c10f52b45eb3a0bd6742ee698c72b45e4a1982a589b8bd8bd9cea5ac2099674b0b020dd274275a91613040cb3045ead6e6860b3a9c8112b5845902ce939182272d4811f1b43098623e85ad6e68ce8b9142305790ce912205613341d0a12c239a114c10758114d339c1a6738eb1a4c110209920eceb6a734ce861ad6608a1907182b08ce9cd4e4912f41121122459d2c2182286ce9325e9ca0992721327282844d89a6097a528698489d61827392a0a17347a883869ac250c50dcd16b13234cf52f46d02c2da9125e8a10bd1ea4c84c8c12c25282ecd11a64e439ce52540bb9a64497a14266b3a7683c8a508916b254e6982042d8b254c11423359d0b59cd304668254c14e5430cd14a39c5eac26eb4a0ce91226cd30d324418e41ce70d30d339cdb0739a67184c8b70b71cea18a7a36266839d62de1b64c84c9a67b8236679d60e752cd31b41d631ce709c8eb57ca19b6196286a591b20e1ea9c9a64e97a0da2f45694b0ad17a5bc7a9ee14a14b47cad31cd116f0509ea14b3d49d31c5bc6392213f4ec33d4b34cd510b0a13bc15a0ef14e56ade688e717b2d65e4d31aa9d8cd8e705e9b636a8f868a7632ca53b432c244e71420e714352c9cb9a2962eea1b6a5e82965bced2f24cc1cd432f59d0658db16e27c738e652c9d3ac26e16e9dade1da2745ea720bd39a9c89d39c36c7587799617a2ac4e9ce1de57ca10e715f5851f52cc330471)))
(k 8 11 0x859e655cb08192ce9e633aab862ac23acc521ebd9aa4fd3b29e6981729f9ce858598b70f727e738eb50d931cc13242c698758e7132a1837ae09726ab263083950b1aa314bdade0c55fc5b85a8e50bd9aab58b5b3a1aa136ceaae0dd3544fcb796eb0a764dc1733dd7f0e719eb3875a7e2e6aba865d834d3f19e1b60994fce713737a37a264e73ac2ae53ce731cc505d8f71722d53f0b95a4254508b533cd50b51020f732ca50691d915455cbd973704b913f0692949939539))))))
(br 156
(br 186
(k 8 12 0x15e39c6d86d9fe4e87a95a4343fc3d5813b55f04355f3ec18ab09da7587d96b1420eb3b432a4ca1a738f558c16a0aa608b9186658769d60c75acbb869b121a62f25686996ad6867b3a3122a433c7196a34c1fe3bcad31c2ee758244eb33cc53b4f556c1f4584c50e72be768838c78c30b95f43ac4d9da738b59eeb18bb8739da18f0ed57cbb9ce15a838f758cf550c0a119539cc518f2c50d1820a9062b024c8cb182738a53b41f66d8284eb0cf0c5366759ce8698d1672b4b90cb1630c13b4e730c36c63cd30f73543dc6790718e5686998a0ad25ed9b3a15f19e15275865976738af8c531ced3d553)
(br 190
(k 8 12 0x172738d310f0a13bccd0af1de1ce6055f33226e1da54873abeb18d33ac33d7933a5e98113639461c33ce55ec3ac33c659da36c33c26cbd1ce7287699aaf8c08e7196779fe186c397b38c19e719a65e45e4e50af16e34c679e62f21f4162bc8cf16e539de1de34ced3b4718e718e10b6f4e518b6542a47b8b497b05542ce52e439c679a60cf38c8399ab186d83359119567452aee30e33aca8778659cebcad20d33dd230b58ed26c6185b94a37a5acce95221e698cd3753b55c1722bc30c7697634ce70b941c33c739ee06ea0e1571f42bcc31da77aee668af8af16f0af374624db3dc57cd30bb9da0cb5a4b93bc34cab99a9d8bf830c3b4e758d7706e8cd58d6f061a0e39d6111e738bd0e732c1725e9772bc2e4a70b19ce2e4b70dd41c32c8399a33d5f3ad43)
(br 194
(k 8 13 0x53c5c8c69ea2762ce7a98f354911ba568af5acc7b0215252863cd53d54f0354ad13aa79723086585c98121aa78f52d41fed1829cb38869cea78678e73ed8f14f6241ea738c49fe5aa960e7435950c793b1ce86899834c9b4ec3bc7393a608bb96b0c163c35416e354cf34cf563418d33cf51893041ea678c10d34ec1ea67b1e5c8394cf6042bc6d94a568608609d60ef18e2dcd50839ea6993a1fe4ecc0841cd31de6f4f507a96a7195a13b3550d05dcef4ece556c1ce6d98229e659de3547a8678e734c33c31ea79a62b615a7a9debb8ceb061fe2741fece87295ade8a51eac4a96bc85c8ca8b931a1cac086a8ca8b92f61cac0b5a1b6355dd4ec9d18f0a54ec32d812b42942c4529ca216ca82d5953550d0ca9cace82c4d307b56b6057b37561)
(br 198
(k 9 18 0xf2b823d461d9d02a4ad7d42444099a625b5056b6a0c36d4cd30236af28c084699a062234b970454c274d28a9b6aa78275c50cd6d55f0a7952ec9ea2763d4c7b3af481a49d0db29e0b397ec08e74eca90f29226a8af89db2231ca50bb0e72a46384e9aa294354ad3d414a4e87a95a5c8c210d765950bb8699ea778779d633c5dce70c70cd3ac18134c8d87a9ee63d6b33c1b69d861ade60836d331431af4cc182468bd0c7254d314308d3046999a758778e71331a675aeeaf80eb57ccb3343346da76182c789d9aa1c615f194868953acbd0bd1827387f95f2d663c2345699e1b6529eab4a9e17739c19e7385dcc33b419e739a62ee71a9eb381a6738a7b2e15e50c334ef0ef34c3bcf55dd693120d35dc63ce70f56246f4bd9feb38768b90ff39c39da90ed6041967799a3ac3fc1a6679de332758b49771aa739eaafa961da3cc1826d8659da19e71a9e15f334ce8d58698679eebb8d5a9e13265c41d5f604bd14f0bd3dc8399532ceb0b9032ca92f42e4c13ace710f1d617a1d6768b90ed304e70699d61b6529ee9d8758759a615219e6985e9d673863a5e1b629434cbd19e14a638cd41c1b6a18c79a633c0cf63cd314f132a1854b125e867923354f73d5535e469430ec79de0bd48c61abe17a14e3dc579733ad8b32a17a3743aced08d3358106d98235438ccd0b598f34ca19ba1fe3ac5b8f73061c636c5b8afb4a42d810a19d636c694ff1a53dd8f2f423c63d432ce19ada86695a374cb0c105504dbca488488c12bc245812f42bc9d1aa1825c83acb71826e9cea783ad4f14357c13f304ef14f3ac6d8c31e63ec519822bc3b4538e34fcb70b5a7e27eaf8b734db70c10f9246af87790f2dc304354b70a70a75acd31952d65d87696b3353f69c3cc7face1223b43e49d0db1da274c10c12e44fcd51811826e9ce29e31e2d6a796734c29436cc10c13543556f1baa185c8d53bcf74ed61)
(k 7 11 0xdb43c5dc314eb39c2e5570f715e2ae1367299e2ae738b79d6a78cb20439ca911a2544e855ce529453cb50e72ae1d66597229e29e5c9aab480914ecd30af16a6aa7e33c5886d87299e32ca51431962c4eb0ed1b633c0e74fc579220b72eed28aa758a531561)))))
(br 176
(br 198
(br 161
(k 8 14 0xe51ce1ee39c8397ad485f4e72e44fc979871da17625e659baca84bceb23e1325ca961d65d9ce1322e4f70eb41c25e32ceb2943447d96b1872cea583ad8f5bcaf0a59ce41c2ed1f2de61ac619e20eb187195e1da8f99a0af99a5b8f72960a5ace678a59de0eb334b763c1822dceb0810b936c5b95e0993046db26738b79a736e59c274699ce2de7b99613f13f2d2c399336c4fc6996e1aa36cf70b939d1f53c1f61d66e8cb0eb2bd2f1de0ef334698334bd3ac2f47797683864cd30db30437463cc12be5d9ce8e86087b8b49a6a7815e27cf759c3dcb716739c7795f07bad239c5a4c147cbb04bcb70eb39d7b09797a7b85e972375a509796e59ccd0a723e182394ef0ad1aa374244d10d1294658b9123654f70779d61dec98d79ee0d53dd2312f374b75bd3b)
(k 9 17 0x21e6cc3ac6050f57c7ba761632ec3ec9bb02c489d85b9ce0638af19652863932728b106d93a5c8bd0793758111b16e1877542dd1b1822dcb897ad59816941babd8c10c096e758c09ee9d81da479671f23758132c5a42945b8b91dac0a3e1961ce23c4f8a734c34d7b0c13bc3125e91f19639cb764c731830768db1de6086d85b85b90b2bc7798628c28d933941de6d87d9ba11e659d61a528cf74ed6f0ef0234409d6bc98b2ce434bd0eb32c0c1196af9d60e529d0f1932465b87795e15a2dcd32ce9d8468ed1b68f99aa783fcb398219e186738c29fe728758669fec38728af30e25e758e719623e0db3ed371373ac3946d9fe19673b124d81b68f98f0264b923a2bd8f39d4f34c39c91865a3a11f36c14a3b51f3ec8e8e730c39c394d58659ce619233fc2bc3b51f1ce32c8e9a61ce14e31e739821ca659d6af829e11a7398215e32ca53fc3543ec7f89d305a91a90fb53cb906a4c13fc53caf62c1fe48caf19666866b023acef52c42cb597b0fb6242e6af8af9da2e4b5b1621617639ceb6543ac1ce4c9dac08b18d13342dcb5828ca5624c7864cc139c52cb78c799a39c6945b99b0b763d812bc36c62485ac60db2e45b9a63351f53c394468b599a136688434d12dc6246885d9c608d33c71af61ca36c9b0eb1b62dd5f2f41896a4c12c61a25b8e339cff0669231c636cd50fb1233bc699822be3ec858669e61da69ace2d62ec1b6608609a61366a8699a209926cbb62462d7b0398bb1a6609de7b8172609321825d8d51e6738c086a89b624b3829cd5099434b3b2a25e39ced09b344264589a71aa2bc69cdb1a5312db8c4aceb58d296b2ce668b596757cb74ed3f))
(br 186
(k 7 11 0x2eccf99534a604a9831c519da19618eb78af3bc5cd5f0e710d5e439ced0ef32cc52de18a659da435a565429c7683993ac09d60d132c3546895e1870ef5e59334cafa3aa384e86285b82dcbb3141ccc13b439c1767398a5ecafa1a7f873873a1a0b7264609da75a7e0718e74bd9516f5c455c64ce75dc5f58f0b91960ce98a4e90d13f3b4bb0e764c3141828699d1da65ade7583bc659070f955cbb0b5176304e70ef0c13ad6f47543)
(br 190
(k 9 15 0x1761768e8af9a51de6686251d67cca9810c990b58c6988e8ed0ed1e63bccd19323a1ca34cb919abc87790b02dc9d16aee976caaae2b60ed55ce515b34c6eb020ed1720a53946eb2aab97b0658dd43c699576042dc394bcaae0a55e4af335a54ec6043266493a1872244e99a2ae61c7b8c39d633a1cec38bb82bd7761ccd1571ee9d96e0ed55cc399a23ed4aee1daca83e4cd2e42449d8dd6043b461d793acd369446c30ec09a618b604eb0cb1a630e7599aafa8e27639c758cf0b54743ad0705cac68f85ec919691ba698ca8c5ad27b8739072f634ac39d61ceb18838e74747311f06c4897542259d55c2c45cb9219e41d931a936215e6c59d392bd855d8b15eb485ed3b0af17b20e6991b5dc3b49d97955da511f11d674225a5077a3aab8695072f58733464cd18bb95f33e758759676546681ce3dd3b2bc8398b12f0579f6bb9d635634d1d5ec46c39cca8bb9693bd3b23aab83ad2f0af41c12f6553b1b633c5c9ee2d241c3b59339c39d1f58cbb50c34c4bce530e32c4dc6987392f50d630cb2c66687391b19618e2bc739871967786acc30cb3068dabe7f84d87d95e0cd61d7b28619e69834cb51a2374e74754b)
(br 142
(k 8 13 0x60d6f0c9aae1ce1d6b7a8642c50d8961c4dc1d6b78bb50cfb0b10a2588592343c2bc8bc8a3a76b49020af50d87034c3fccb234b1182538b48c10c1234c31f918715e30912668264eb0eb1b63127f9861d634cfb52c1127d8c498233446d6b7b412a0b7184d30993ac2dc2544ca8e638758639de42c2bd435bc3bc28e698eb314314b102bc792c44a9bac08a188d15728662976ea864cd314f6240b710264cbb39d432de1a6c096a1893dc3e4d32de2d23e49b86d8b19cea19761432de51cc53ac0d33e5570c951d812759507ba761a661d470dd14f32d4b034cb11126e82dcc92544c8698a71326a8a79473045505db1e28e738638c794734c65a9616f304624f70e728e698bb4ec32d8127585)
(k 9 16 0x2e63153f1692ae4fc2fe9f8768e5294b753c4fc6289f9922953b062a760b753d5737430e628cb3ac2bc39c9789795ea7839cb73ac32c42cc90eb0b1374d313f1a662a76c088f85b865a867593f0b11ee0aa274a71463944fcb505a9a63446292219643ca507baae1e69f8d32dc75a760e74fcff64c3ac0f36253b0f71fe9f86d864ca369461a9e0dd1ca32c57b4a7596e1f6196314eb0274dd2d2578a51963acf70eb30d430b718e27e53caf42d6f06d8a51d65787587f8628eb15e5b9ce9f81861f49d34a6e8694b70b99ce694c52161aa69a7e286758274dd0f71fe728db2953b2ec60433a4347385a9da7fa7e2be1bac08274d339c7681827394e0dd2bc609f63b53f18132ceb19d13f18958ce70ce95e2b43ecdd605370a50e73b46e8304e70b73ac36ca5172c996f08f23e14a768b7ace65858c718316a3b5a6995e25e868868dd39c28c738d33b41ca34ced1ba65b02a7861caf0c139c434a50ed32c3b4294af0e51da1da52a3e1673b4cb53c3fc14e52986186738738ff2bd8b0a53ac4dc69ac60cb3bca3869abec084e8e72e54b052af637430452a7e2e45ec3246da7e34c3245a86a8b54fd9509d3165cb2603dcc934a5b9ba36c1de7b9961ee32c5b9ba5888696a11e5c86e95a10b274c90b5192769a6c0826ec490b0fb2dd930b73b5630ca9aa34a728529da32a694dd0608c3674769de1963946a8604eb3757b0778cb3950b2beb78868698d52d46046050d56c3240e72753f354568e567414a538c33745ec43cd313f3bced13f57cbb4ed85)))))
(br 186
(k 8 11 0xb53d43d416abe9ceb1a8656c1eabc8674f55dc18a21ab99fe0b1674f56541d61ce639de2f21ea5a9a68ea8e28623aab86f4ff07d2f22d51d05aaf2474c8b2a08e8e65a9eaa3b4a1fe3ac7a8c2a3a63415a3d471aaece838dbd06d95a7a83fc9d21aca84cd9d2f218a869d630e6541f59d06386d95a7aaf28ea8e0afb1a7a90d23aa98be83d5bd0f5634ad0f71d686839c7d1eacea86548eb4cc7f8aba3a1c63fcd115b16757c689ea3ec1eaad87aaaeb583551d6542bebc96b32a62c3d4675575dc30cd11f65e4b595e186738bb8e718d654be9723665dcb59eab1a8623a0ad50cf554cbb)
(br 194
(k 8 13 0xc38b50fb0afa764756b13b0dd57c2d69d9aa2be1aa33d6b3d4610d69ea2be9d96a6545ad634fc31e57c312549b63fd1b0d31821960dd64cd50d32b434cc13dccb8c75ac0c7374374eb2a4c98e71c56052f53c3bc3bd330ef29c2b43bc639aa30b2a75b3e3d432a7a94e4ec23e8da9e6986a8e719f27653cd32d42c427472b3a374649a66e864b3a3085caf22d47295ac08ceb4a0e532c608a791d35433c33cef0bc9de6a8778c10eb3945a996bd8ceb4a27646d5f5bc2743243d4dd21a3086f4f55e4ca86582b4f511d2bc9d8ca9d66e8578a73259d0758a55e45c91d304434b52a5470c30ff0539fe7991f1ce68cfb0738e314e31d2f0679b629c65cc70ff59d1b53c16a79a6628e65c3cd930e31d6182738d54bc3d59d5e54b)
(br 190
(k 8 13 0x3753b052a762f5e50ada76c091d06996a344f50689ba14b276b38a5b1615762d433d5c512f1e62eea384cccb47434cbbaae17f51cf518718b0c318430c5596a7aa861861e6ab8d10e52ae43c3bcd31eeb58fb4ecad05a97a296187152669ea2cec08c39a34ecad344728eb15718b3ecc30e72d47a9333464ec2f43ca5e8b558c2f53b041cad2d4f550d896d42863aa1772a54b3348e80f31de36ca950dd53d405e952ea9eaa38a591d71455c3bc36cf750c3346dabe19350cab9a69d95abc86198b0bc99a4cd770dd65439462cf513360419239cfb4743167799a68c2a4698f55e54b17956c59c3bc7986e96b19a1ba6994e13a395950449de6543358730c39466af2aba762765dcc091d1a60d33348eaf21ba32472b2a1ea3ac728d3177334c083358747427472b2a538374f507a9a62f634ccd5dc3351d0d36053351d9d)
(k 9 18 0x3028d8d520e62441c605915ac25e41c7b86ab4239c6687395f36c47d6b58c2d6bc824617cbb2ce334c31a2af9eaa18c892f0c386da3e5796711f29c34cbb9de15f36ce70d13dd434ec1527b841cd33d4af8839ce4ec4ed891794bc2f42f48faee2ee344b59b333e7a8978f711f36c2be6d9ce9da86a985e8c08b92b460860bd21893fc50d631ea6881cac09fece829d4318e39c8db461ce99857c97ac6604354f51fe1fec78ce91b0f31ce60871a5e19d6cd431aabbaf2a583056b0e31ce9787daee778529ee56856b12a1856a364bc1a2ea982435c100c24e9ea1eab7b82334d50f48244bd23e868529a2608286728f71a613b50cef704ad1c1355e534a2a4bd1726e45685cbda17a2e5c50ff14a6f589036cd32b462456a367a83267a9b66a8c492f38ac087a88f9823549799ada83bd3b0f50f5334d50569ea6051b0d54bd9104bccd21a2540ef2349d94a2f43fcb58db335e51ce608778394a50c12e466833cd33d5430ef4bcad0c78b952c34c469ea1eab78b58db334d55e54f053d2f33a029d473ad9d32c79a1a08d5e44bcc995719353d0d3559505a86187396a3ec39d4f305c10c1624ca8d284e9aac880d3694c516a2b5c509d355791c1044b82609953225e5ad02f4713d4608d50ec9823550d0235e9305e532214f355796340c13dc1ee5397934c39cc355c0cd30c5e4d355c6a9de1fe1ea41c698cd0cd61d6b0fa0859a636c36d731e6b5879b4605dae63546994eca87387797636c549a50b59de66a66aba7e0d363c9d92f54c25e7d87f860aae99a9634a0d36943bc6999a38c162668758d32a42a462b4abc854b2a1a63bd8722c1d65485e9a63741d65498a15218e628d346c56855cad33439c779aa1fe39cc14cc30475860830e8d9527594b65c3057b1de0ea2a44499a15211a669a61a6305a529d476751d))))))))))))
(br 135
(br 114
(br 102
(br 186
(k 9 18 0x2dc930d12b46081f48f94e2cc578674c11964d912047cd530c892742b42c85b8a719444962089344a50a714a1624e83c8ca1f42743ac658f20f22945887d26d7b0650fe1723e8499110a730426ccb1e41e429c4d8fa504b757c2745c84995a69857cc109d354569121262dc24ccb14a0b124c14e4493a6a852887304ef7e42cc30cad0b32825b8244b729c2cc6594a2242cca082b48114a0ee0b231c8f9660b2539225b88965c1862cd9d21a134910ca0fe5683ac618a7244790598ab1a2488a71723e8499025baf615a10e14e499120ba0ee518678b718656853a2208a1dc569aa489a614621c244c30b70c7a8a31e989aa5e4933bc514bb8224933542ae5c8a503eaae4896e15e28a49a5e15e24cc103e91265865a8285833c29d5718632c790c20591742ac5b830d9d4444d21a0c34447d0770b656922236266504ad22232c8108d8ad244b90a08611025694a19644830c2fc7b15648859912112328a53049b0e44341964e93121a408658658a096e5c8fa08711e204d128252857d1108891f294a481ed331a223e6190d13416c7d161504b72445643b53f0ef52c2946d3042fc524cb1824485dc61a223445c86d0a4b3a44811e9890d4fc8134da5)
(br 174
(k 9 13 0x759a12ee33c794890a4ad6224cb0eb19e0fa5e8ed55c0ba4489d97a2342f45582ad6b174a904681ec9b17e488538c31e5572dc5ecaf8d32ac7d56c2e8bd97e5485486196e3c81f4a90ba2449d0791a119e5491a08d19e24cb30d32f433cbf18644a36ce85b8c31491960dd234b75ec122674b742c3ac3d90d0fa3749d20416e40972276524ce9220c332c89695610770fa0cf17ece8538fa46819e538bd0c31461a65397ece83e9664480fa32c59956468558ce9664e8f21221e4449726a81563e99d15f1a60f630cb70ab1f4b30518ab2cc4d9e511e5b89a04516629dc305dcc31342297eceb4a4881ec6506556c1ec5b8870cf2ac604ccab63e85988708705baee54cb356d9d04508f194bf2a40f6bc8911cd2a46e90217e09b30c4d0d31362dc791020b723c16e598b21f4a90b71866e93a0fa2dc6e8538b31563c8184b714e28c599a21e52fc3e87594e2cc9107b1d61496647d1665484ec9997e17e538ad96619609d374b71663c82cd5b0591963d8eb2a59d23511)
(br 162
(k 9 15 0x236196ce8539670b71dcbb8cb2b42745889116b23430c539126a82c4ad09330c478cb06195a5b8d516b15e11a15a3c89130d9d55c23e4986744d8b6488b11020cf1664d858cbc9024982d9225689b2c62ccad19d1664882e95724c23c4998211e5e4d51e42b46a93a11e14e2f24d8ba25e5983e8ab94e30d9d06e8f26583e9aa468b299d16533a29d1b0558ba65855c9796b053b3ab28ba5b83382cccb1265b8c79412f26783c98656823c498f20ed2347705d2245e4c08ca6095216e2b62eeb38b2ad68d85399d1861622ca5b95aab82256b0a71dcd534d970bc96e15930c32c5196e0f6262bf863d6b22493354196b58b5986608bb851ae613a5f4bc9863165e53b07b54c5ac6195324d573bc24c594a715e0fa3541f59d11214eb3996054b3ab295a33a33a11abc9aa32262cb98b18a31f43554f1865b82fa24d1f2ce5386e8cf30c644ce8fa07733d792b557043a661652f2ab98629c29ccb30430c5ad8b0a7186b39414bd0b)
(br 178
(k 9 15 0x11ace96126c0cb16c9b2f45844095e0af0db2dd9d14932c889520e35ec584b714932cab1b10af0b75257b0cf2a46050b1de5682dca908596e568af1612ac2245699615a2a51104d9611ba5b8604db0512dcad0ad0dd2dd1110b2ac7d079122224d50ad112234c153c15286824cb4902102548cc922184ad05bb323329786f456a364bdb1079354b08faa082a4488b32dc32c5b9561661f45b83e9521a6234b144416e1ec9b0b7244478870812c4ad03f96e224c134455c8d92f0511f4308b10a4a364bc9104d96e32c7904d88f0af21c31a98a3eab8890faab8611222a49308932c34c5b8cb46cad09b07915446848b4ab086987911a11a489aa0b723426c7908d11e1a64d9621361fc4988714b5ec26cab2a41662a57b0b32dc4d84d9a648a2209b0fe3c88f07921c2a4ab0bc8ce1ba43888a6e468134790dd234b7304c30911121b41312dc6795f55c8d8a0a5e3042f4d32dc51aae4bd3b2a62be9f94b6745d06e8f2224588910448aa60ac211a11a2dc7d1820d31545a48d18f57c16c7d224d50d309f96e2624fd5f2346087d07d1a633aaf92233a1f4a94442f69b89316e14124c5584d96ec78778e315626c5b90e0f20f22e8610dabc83753b1814fd0b2b4a7)
(k 9 14 0x1572362b54f0da91e888182d48c58afaceda991445331a92622ce60434c34d67444305316d46050d5ac66ca98c30c330422257c794cc14e4cc612259d026c4991260846a2276ab20793541aa4683ca222048699d09d8f256ab21962b4234c10b7445315e40b7444b106d2b41e45893a0da30ca08ed1a25288f9121d53047544fd1115f605b51ba14b27eaf8ed67429eda82cb3a604ef11f2f2eab6a3164ed9d0794443b453b022ce6eaf64687942be538af674890538674a724cb11e4224b9111204112ce830d9d30430cb39ba468aa0d12345049d0ce9964bc890812e433a374a791a5642bc89305a558444455c4487930c23433a5858f1e44e94e0a70c355cc119d4bc6744095a16230c7788d34ab08d505894e0a763ca91868888a06198218656aae2d6234d513b58452ca9a22bc8bc8eaac22b541055996112608698da91a32254a2268ad214b2f657d1125e06195a5e45e4cb4ec5e51155c2b4152695b54454f0911336748d8a784454f704999792b5590cc9522c41f476888b4ace981061957664ad52457c26cb11a63bc5ecb721633a2442247d07d1f25c89d0b70dd21a688ed295a55857d)))))
(br 165
(br 119
(k 7 12 0x32c3a460a8a196a7931153153354872be2f22b2378bcab26a8b2977305570b2982c4857aea15eb085957757452aee5d4c11d6ac8bcad22f2a78ba98d4c51117732cc30146b79862bc30cc11d232c53c618cb355770889861869894f31d230579312ac4d82eab48baaf2ac860a9e2b2c2865aee2225d53130ce7)
(br 154
(k 7 10 0xdb0a967453c6055d6241c469498b12618ceab24c58d1455f42faa2b321da53d812b46d4c09a5332674c49820ad0625312b4c368cae82b2999670c32b2bc829cc32f29895a172ae996ba8be8beb326742d58d18d6b4cea6269430418256b5a1d6ceb02bc8bcaea0fa1d6548539222ee3acb32f20bd2641f4b50cb2a58157511)
(br 175
(k 9 14 0x1fecc8d29896a4584911aa3a59907932c60b0a0b0a1ac29b534a262595ad5a42ca658a72f219e76b022d24cc768d49812b2bcb3a04794a658479d62ae58467455c8f564c3052a263fc758c329c3ac3ad5914a0cb46d132cc624295610cb604af63429c33cb305e9d21666a95e16a2cc57996159354c35743024c4cb19d2b4186cea5e11e2ee4bc9899625e568898cf1723fc19c438a730d1b624624ce93d2ca60833c6595e33a2cceb14a4c5112a429cb1832d612ea8986d853af20c129c599da31a14abe97932c32c2a42f4a716a2cccf5742947f98ec08c29610d55745858d0c729e2c258ca524615748d7730c2bc738ce996091574cf0c10b3aba6792633a524ba94a898608bca2619eaeb0227a674584c114f60414e8daba7fba22fa67467432ca56342cc6a99d1d232d5d1852ba0bd5759d19d584bab920c753c5e8b50bd312aeb020b333ab2853d656349e982d48ab99d12f614684684d4b3a0b1182ceaf2ba9814c4710ad8cf15e3fc7588d986bb88d88d8c133c30cd198932ca70d3a221d2bf8499535842ca61a3617214a4992332cc70b319662430d6139c1da186bcab22f23b5812ee19630c3666597739d1355c9b)
(k 9 18 0xac865981584748d1a5e1572b2618678618cf304ff0b33ac182de9812bd65032ca50a530433c57b02b09650cb1aa33c33cc15642b273873ac22ca578b08d529c5655730d8d0619965843a49906e95e34465a2222624c558679862cc2cd593555d02227f9562b2bf9a72ee638eb0d139c2cc584c11112b4504e933c48d571130a792633a2aed9a26738ab2ee65833d59073aea65867ac234e32d770cf55cc3052858c772ac7586599e19e7f86598622243aee0c133ccb8cb29c30c30c21c608af36d4f19e19e63c53cdb2f275aae0c136c6797729e2367f9ee0679222d42bcd14442d45c889916659cec493614532c0cb39d5715736c5f48d98628a604ab99e5686583b57746d9d0a2af22ee36d1b0eb18646d653041652b4be98d1da675454bc0af5f54f16503e99e36c61aba7593144415e11e5e4eb32c126659720d999673a2634a5e44e8ad30c2b5311690c095ab287fb3a302c68e689b1c6678b31a215665872455b7a794c31f430c658539feceaba29498a2213d14f302b2aae6088988997733ca781267b99e29cff0f708753c7f9b68d85f54918d196a086f4d15952f6242ee6188985c92630ce71812626782eeaeb3a2ba36adeafa071b167f981595110b2aae608a496518d5052f5eca9))))
(br 84
(br 141
(k 8 16 0x1bd0529812f41667f9ba30d491da292bc8c49bd282b48a48a49ba182a78a094930c47cb38a0b16604bd59416f3fc5951332a605490ff4fc55d6967437a3ac56cb5b2a604624619811892954f524b4afa15f31636c29cbd19d5dcb2b7a3162646db2a17a2fd813ac3fd4f08fb125ca7e30c44c6786e95f3ac33c374bd0f72fc2346e9652dc619fea4953075a920ff524525cd30ac48bd1961fe62d655055d1812d256c6255d069302b28aeb0654c56c6055d3fc1a6ab8698e32f44c8cb15730d770ae9871dc56ca98c4aba438b794e0a712621d892a630cbbaae8985b98118f17732cb28c7a92598cb85e96ec5861aceb1a7a13236c618cf09929c5dc4c96e1b6136678c32b459c30c99aee11e2b56b16e29d9d0658ee1b63381dd5733c33c658ff1572ca6194e2ee2f22cceb0eb53c595630fa2442ccff0bc9963e4608b330cb765d45)
(br 136
(k 8 12 0x52b1a9f868aae18d4ed5329e31a53dbd0ad65454c54c4c436d4f0c326e4fcaf6f4ad33ab2814e9d9330d355d695f49a8598b73ac3164d99e05d2cc6d9fe1fe6883166798318d36ceb2fd3f2a61bd3ac5999d4d462c34c2fcc314e32c32c6188d2cd8502cd9530c950db0c3166f28fa0b334c5b83e9960fa61830c912fd9d4ed5d01f5bd1cd36239a98b0a5e8de9993b42ee9997b0d30a9b0a4c4c35bc2b5956743fca78c3056ade1f59d5941bd5bde5059b32caafa1861b634439ccb18633c690cf07b11a17e6197a488468bb85d06a23433c468c3614654951a4b30deb320eb32c598f2986c48658c36746f5950b1b1265430d9d33c7d57549)
(br 151
(k 8 19 0x2ee304a98cb0af18662dbd07d3ac44c758c36542d661a62ab89eb0214e3453f2a616e1b14c4c357d650718b299e32c4c4c355ca9b1a2a6594afb0a0eb2c6af876aae2e4c0855dbd5957d16f1310eb264deaca2b458d8d0b7abec4a8234a33a37ad88cea62b79990b9b4a3162cd6f061b7a37498aca1962ca61b3ac483125f830d9d32c568dd5bc768678c316b32d7b614056a6267a7eca8c5859adebe8be8b59962ee76b02a482261969d8ff4f4d29653441a2abb2a2be276abad60af8ad61c06f3055f6c53d30c30d530d29894f4b2856b0a15ac6a82b48674af2ce30c16e619663742b429caf33c6342cc579412b459ced09e91e2b4594b32ce658b58cf3742b4cc9912d20ad2cd7d3442cc5f4712d2264c30e719618653861ad61865acb716b18667b3acb8cb8ec9c1332b298130545)
(br 171
(k 9 15 0x69869a625e84c4bd36c688bc937246246c49912c6c6a6261829d3133d650b92c6604605131814c53d1951864c4bea921c61ce6981bd4f36c58cbc86253163424c6da7a27658d7d32a618739a20a76546199eb48448449b62fc688b28bb912618538872f21351ac5247d26c5ac538d32bc23ebe9792922bcc333c36c698bf375450769b611619e5389898619e294d15a43b5350a78c31b6345bd05698628d31594302b28b2a62bc87385799e1325e4769b61792b476986a29820dd17230452a9e1b634d3b0244afaca2bcd32f21a6a48c496b36d311491495f4bc8bb8e757418f26ece8bab28698dd0a515b4c44897e1f4478ae972c486e8a711e4c8c0979304eb03e86091ab2856a920a55f44c5654f406b24ceb0eb5dd5d30c33a758db0499d66184c8bf33a7c84c45dceb34cdd0a31d61a6578b29266783aca318624cc1514b70568c0b12a785791303fa26bb8349813ac23d9557415f574eb0eb5dd9d05958918d5a4595a505b95acaa9e988374af165674ae848c5dcce9d6ae8b4afa2fa57c1f4af0c136d655e46742bd654343748699d0af21abc8b4979635314ec1af53d890ad4c44c59907d262ca898b020c34c59d0d7a9e59d5d4d42ee8985c8a530286844d81186ce85cace18968d314f424c5c8bca7642c174cf07b26233c5795a0f63747c9310af1f424cb197308f5dceb2dc19e5f4ad1f2618898759262dc33c9b15e1312b44e8bc91a6186186196eb5b3a15a0faae87c9866d8468db3043e43049b1861ce2dc5dc8f3ac99514cb)
(k 7 11 0x2ba5942626191317b2c61ba2decea6260444d5d5dd4917716f186b196ea495b0770c31725baba185574225493dc57ca74ec5046042dcdd524375650ad0ee3dc53ad2a782256708d3e436cdd19e132bb8478578fa4c46196e16e77a8a0a72ca9f86d8bc9854ecc08b49631792c6989815954f2a618153d350b28deaf2568dd0ad2ce375810950dd1741bcc30ef19623c8d67424ced514c1)))))
(br 174
(br 106
(k 8 15 0x1a61a65f8918498f65b8e71b615628c224599a617ab185acab14629c59a7616629d5f031093246488b30c21e44a96e5c8778d493d2442dd9d51428c5389d0bf1a64e90e2544ecab1461562b24e9450ef1f56915903393a28c9baee469121594f4a0855d0b514cf08d216444b316727655d230b304aa768881ec9d32c1e42cc9ea464996e618af8af9ce33c57c57ca709dabe598e22be33d9713d276c48615590db27659829d855ac6792334d130d32be1bc4988d2221a22e5691bd32a3625ac5ada12d2a286983ea764349116158c42c36cd316ea78498ef1a65c8859669f823ec495753c5ac32c2acf75dcaba764f52316328a17a2349133caf)
(br 136
(k 8 16 0xe2c0b0a468658ff19e30c7908d186186678fa09d9963e90231256426d8522430c9b1a633c30c5b97e268698bf1664682cc4d09b30c46bca0c3235cd0cf1f49106246c59d1f456429d855a48918516926cbc89a9591f48109d8fa6158109a9490fa758468f2a927f89f94916617eceab21a61de6188f97e9d84d84da3e23cb389d833986598e64897a09b30c5f8cf25413b13b604cb03ac912b2ce9a65e8c709116a6193209a0c30caa49227342cc524ff091564224244591321c53b6744a87d27430c1866993a10e01e986ca8e7274b705b93a4084e8810c48d2264e90c32cc9b09a98613b03d30c992dc7d02747d2bc5f912159061604b71864684c9810b495e30256c991f4564812f41a41865b9324a9ba18e1662542d2469461ba0fe3e8b3264c30950fa2349b0ff0599fe3e96a0664512642653b1612247d05ed49654952bcd1)
(br 141
(k 8 13 0xa3126514cf26c524b19fe5e41a27f9660f65c8599866743445249907b2e41325e949172504eb0eb1ba61b4a3062e416e31d493fc3fcab16533a524c304d8b75245a85aaee1fe30d4133d7b157244bd0bd122618619322d455cd117219e6585c82f4ff244a783e8911727584c8b91226196e1a230c4c8a496a0cf244b497a1fe1fe488eb2dc52581235890c49412e421cb30eb1725e8594438dd5dc759862ee2e4619560b35dc5c8c32dc24c8f84d8b32f4cf1492ae374d2ad62e6604b2861a3e2f2abaa66980b72f45a9d6132375a10c716ec2a920244b333c2ccc73fc1663a4bd16a75a7e044830cb31d648a9214e2743ac914fcbd6755f)
(k 9 15 0x1d651856cb948c12229c39cb93ac2445ca46132579a60911a69f869a466882d4489d6514cf13b0b93acc303ac0fe2b83591661b2a136665590439a6c0932624dd05c9a615e688db0ad8a34ec7f8db1863d83166d8c0af25c813a5e4e72e4c33ac3accf02bc49986604264d11f41f49d37561019ebba928982ee9183e99d2242dcdd26d3b03743e932a49672822cea295e11229c4c8a484684c93a6e96e28ab3986292ba85143e96e578a314e1161fc1fc9d30c990b715e132619a207d2ea655b110d2641f589099604b509d1771794ec7d2b21360fa75b025eaae30213228a3024caaed888f87595b2f25a557302c48a0aea5c8a486891a21a1d62a9322922342926e9323e816e6e932c08312ce90d2ce6e93a3122dc47cef1793ac4ec890c09d62ad352e56132c1d61a6c48b30b357cdb13b2ac276c493f09d18e23e6d8f6126a08498cb2ccb706982344c9967586597e31cb709d89334c34d490b332cab2d409926cc703299607d32c4693a0612649b0af254b705b899274b317e6e8cf0c28bc8bcb623e99d06f47d1c44e87f9131d61ba9d90213644b522482bc8105b9463e8498ab2244e86207b2dcd897218e1b64d8dd0dd1d6658b30638f61b6758578b7374126758c71ba4d8cf1f431c4c96a0ff1a432c992358109b2be3bc132c096e675592f4e9))))
(br 183
(br 57
(k 9 16 0x1b62dc53ca0885a8a6a8759320b736c46c3b9a634446cc305292f2dc7498ea486d8bf1d6186778d11ba5b83595a14a3746a85b9a63bac206e9ee5b8294618d52dcdb0374bf2dc354a734d6b0d30c99a61fcb316e16b22c2dcc59a62d4bf0b717e6d9d20af96e618d54bd3b10b06a9de42d7f0d562435469869acab581884c8920fec08638d55ac4896e2b254ca7875a8216b34c374b75251b0eb0b757cc4861af642d2f2f41a526a6d8d353c1b62fce91a631a618b58db2c26aa760d52dc598c305b9413a4db4c41b674a8a8f82d65594e1de4ecb915f4bc31d0b16718e6d86256313a2ac4c88f2dc0e21614ecbb92f14f60c9d0a093a598c194e5b9d604695636c85a6a27642cef0ce94e31d5f1590be9d2a48a4b1213b63486ac2156346ada7a292ba89db3a5b85a88d0b0a822e6a496e42d2f29423c1fca726a3bc4bc2647f0bdabe282b084ca9253cac93a5b85d50b0a74d54510b59cc332c5945a53b17b05ba76d2ab257c1593bcc34dca985e54f4d413109d374588a5664e48c2931131595b1674675751a92ea564d2afa0244d31a2ccb121a2245a5068aee7785b8c296530d7b0dd4d5bd52511)
(br 39
(k 9 13 0x2fc2ae5698636c354b31460e9166439a6304a515625e598b3344608db2445185587b0a518c518b32fc2cc5c9a65b82cc21cd317e74869a361460fe1de5188590e0c13bc8591e6187797eab8558439a610e10e6092f30c3a428d572fc2827492f2cd3b1a41665b86394619e9788d9a62762caa798209d4ec778438b59725d4c49a642c1665954157cd50db0b748c678519d644d571dc216678a70a509e98607d184a50b7434b50a53048f0a716e13107130c598b09351f4b72b416625eb194f2dc7794a45856859cb92ac1f4a708b16a52912047a160f26245843c8e25b8559de5286d8ab44c3bc5b8538e26193a6582b4599b628c31d5f09d8db4d457cc332c13a29421cad30c6386094e28cef04798628c30cdb18e2cd0b0c30b9354d347c3129d8c2848b12312be8624c359549069d633123056553c3045284093a2443ac6891ad282344384e94e23cc314916229ceb34c36c638759a627665abe03f8ab10e29cc319634d3b0c30c3635310b13acef18d0ad5f42344c4ad674294dd4d511)
(br 48
(k 9 18 0x5288b0f630c2fcad0db1861b630ca509d34cb70d518616e6d85b9a65589a82b47f1311a656869aea3044eaae2948f10e6186199e11a1aa2b45248f34c52830d574d4bf07791a42c4ecd326a558558a531c690608b736c0fe254ab14e6782acb731c2fc16e638ef2ac679160b90b72fcdb14e33ceb0cead616a2fd570bf46c19d4c4912dc75855cb0a765c9a63b836c6992213134c459721232dca51310d52362b8a78c699d4c4b70b71de4389898e1311baab8c1514539868f85f84c4b736c678525310ab3fcc70be89db3a489a60bea921316954f2b25b8a98ce97d524d314f18d564a48cea62778d698d1ba6753530c2fc294c113a35a634b506098654ca73ad110b514517e1313acb72741161ba4c4b730cad04595a2742649e88f0eb274b72e41a62dc4797227446842c6730cab0c70ab42c282c691a0c71ec479de1852fa4e93d133674b70978b1ab6674b711a4594a16e44c5645b98634c30c528eb3025655f29ccb)
(k 9 17 0x2ae618619d614a33c584c3149594cb0cf15930cce95606da761467f8b96240c628c58d81624919d62ae32c4f58916553cac94530c58c7f832d332e4374319d627a918354b923e29ca316529e1baa295930d970813322b251902264689fe1326181f5b13ac5c86e8658fa1724a88d0e2c089e85e8e22944c88d305a52dc6c43c9810b911319e5189191e33a558d206daae525131894ec2e4a793b6948706a91121cbf1729d8504b936c6785c8872ac21ca74c40872d45b8749165f8b919616a4786594e264eb0872ea46cb089e9452ea695571592f42ae9db32444c334c1169d85889e956294614bd4c42dc518659562626997213d5dc564305654eca980fe9daee3055717953c5a5450b297a9898611130c538619961965b9d67782e42fa52996a78698cb4eca2858d411614ec5f55713b564112568569baa29861450a332cc30d316e9db3a858b184788734c678918eb2dc1722dc8f0b931cdb04c4b934c7594e05291e988294b74ec5e4a09d629c27a6755744ccb05ba761656b5412fa2c216e658b48beb62674ccaae9e8a0aea61abe2b2694de8a4889b3a514cb0a28a4b3a65aea2762948f8c31820a56749e996b0828d4f33a30436c65a6219519d515b133213119656aea61860861b3a262186ce99675aae32a15a4cc4c8c3674294dd44535))))
(br 57
(br 201
(k 9 17 0x88ab21222344caca18ead85c8db1a2b083e93a4e972658a79492d44f44ec659724c86597a09b2d4444a50e72e4c707d37429e6591123e68ac629e56d3310d0e71f44e847cb936c5dccb5d4276658af14e3fc758889ce1ce6d89d8eb16b53c47c24461d4953c6354158c58c4885056372432d815843ac71d4f1fe32d5b2dd890234ab2ce4dc7f95e29c2227f98e13b564a486a91153ce70e71662b62eea793b32c32ceb2dd7b16b0b959ca4959163312a786d8c71ba2c60fa59cab32d610b1ad659cb09532ea88a6a0b98b3a8a6d97228a738b09410af29259c6aa8a6382825cac60e7515670b5972bb99616e3542e4cb5642c25b8af1ce1ce6aa76858888579a214a344ad84fcd1584b70e92f45144c873a9e4cccb0af053ad29d8b4a6214e2b65ba8a14e53c5cab26a9de18e54cd38e716e1b654c1aab4b6e28a58da70d3ac6514b71cea789d8a785cad614e9d8a795e5b8919a72d642cc705b8ed584889ce9f85d4919aa1452e64ecd55ac1326d8ab12616b2bc4993b2dc5f49d99d1531b358d3d0991666e90e74829d532d68d89d96326288b0e22624657824ce917a46c8890e17548c5e4a79b6d386a91139d670b90a095a5b8a79562d63546586596e0fe9d8e717a17558cb0a3e30e1fd112d411e3a4238870e71ac2bb7e2ce15e47a1615e48ce306e9232dc2dcb31368f9320cb5848891b3442dced5dcd3)
(k 9 15 0xad96b07b9ba69cbb97558c2d6a094f5a418e39cbb83e90d2ad631d6488af4fcd10491f4dd2641d6ba93a1f227e688c59ba245630b18f913d4fc7d2e41dab18a491f1844ec9113b23e6189e8c5a921d64ed3f5cca52dc13a4f4b9141294a7ad2b085dccb0e717a29c5a44898626263abe1694ed0b165081132b18b1ac2196ba8912dd2f05256b18553c34c5c9735843525eaca9f82f53f5642764d8b5172332529962f422c5a97e5b84f46e96e16e5e98e1495ac2746e96e69ac633a2b2be90d5d4e90ff282132b29590bb9a69e86196553c2f4618d3524584584a50bd1c414a659a21960fa6e8bd0c35949911f2e4b746c3749d83741864caca6156319d5d42b26e86ead699a921da1da4785a96e264538db18e14e14e528b29326e8d14fc1224d4bd2d22b2584dd2ca26658cb4afaa7a220b316e8d8e913510b3a48d821c9b89b0fe7497214a0fa5e87915a0e92e415cad2442c2859651f24c96e6d822c5b96216e6d8b52fc1723ad3f1f23745941ba5b8b55842ce2dcad5d40bf2c4870f91ba5bad6748ad9312ca17758453a76276ac95344410ea985e8ad36c24ca71772ac1325c95f29e5ba366985150b0b32c2052ac22c2ba8fa2b4b90b09162d4b10ff1724bc9188f94a2cc992dc1ba2ccb70ad1622ac2c4b734c2f4ef3a426a2beb4a9e564a9a226383c87c94f2ee56c990b59320af28a4ca9e6e89d8a7046989216b1a9e5288d9791495acbd0bea9e4d43bd4527a5c84c9750ad17aa494515b4f4b532d81))
(br 192
(k 9 15 0x254c115a2c26986984a8a293667ad614a6585c8518c70659725b833d351c63bc24cb7052916658af98e56ad63e8a49451822fc3043053522242c5b99e222222468ad16e698af84d8b914a3e8a290d1c41e4ad32c126748b0982216978b19961962dd574f4b505a93b2b46593612f2d465a26196444eb0cb18e528f219e15f28a6795a488888e71574c43aca50ad5144d8584d34ecb115f16e13b26cad10d1b4528b09874f439cdd30434c63972538568dd0dd2dc24c5b8a30b126c0e2569b660815c7d07116eaf82b4c14d47798e05c8b521c2e4b73a42b51b34c0e25a842c5f5351f4a509b07d24cad32d4f0b30ad36c4a89a86385996e5c85b8aba6a6792217252828c468931665b8b097557c7789e94511f11e59d570ad2aebaa6a609da23632c48c62c31ac25b82fc32cb7584710b7624ba9110678d32dc294469960cb2ac5b8c691a7482ac8d1da8896a04896eb081b65b94a389110d33a4950a494a4f42946d09e92a26cd319613616e638a70cb1d21ac2dca79a6579ba4c8468690cb16e33c6e93615e136679d20cb53ca2863a260738da698cb26c9909b16e36c679fe05b8e23bc4c5352166384689192623655898858d312162896e1b4d30a48a2b3ab5812628afa5a86ed6b4c44d4ed33c910cf0a738c31cab0cf2bc6e8b71b629e5f853c8b11f264cb294ad032c558658b736d7d1f43a53d09304789ea465b8a226a19655816cb18a25ba6209b32c6d8f65685b9da0b70b72366989198e32c768a23e49909798e5844ec9e9965d4a52e433c53ca51d629c5584d97218e2945c8679d614a3ac22ccb15613b32c67936b18658b7156468a62be1fc53c53c9b434768b72160ad3b5350af0da46826d4f08d2dc2dc993742166d8c396a3b53d24c05595aa78995944357933a5d455d3527a918ba8ac94523457c2ae9eb124d8584ad27a514675754d51330461)
(k 9 18 0xac84c56b2b6266aca922b2b289d94129227a16eb2b2e282c48578a542c4453558c2d65f44c5955642625b8d117d33a654cb524bc8578ad182b2aae29e33a0ed5acb19896554918521632a182cea6a30a5cac25e41962461ba3e96e9d82b54944ca78674c295a2f66250d0af1326eb2a19616e34cc714f305315942aecaafad88ac87190d1a66756127a5241a6688c159416a74839c6796a31d111a6be89b1ba34426c8894a5b81329e96a2625649d1613125299627a1daac98217d1da4f56113d09b274869d25cac60a4ac62945c96e34d1b034d3b5844ecbb96b53c264a4ab63164f4beab2159305655ec292ad8ceab2998658db1ba34c6782957d1a233cb515915b1d2b09722fa3444f4cb09d34c48d9d0d33b42644e8b094a6e96e2b22b29e965305576944ec1a69d9315acbb973068ab2b296706991f584584e70d3182b2a9e0b3b1e65485ac25943e4caa8228216742d61312528a0a6218b344ca89b93b5ac4449d9daacac60cb276ac94113b53cb2af609b4446595329e9982c63047697244ca78cea761b642c76b2ab08e696159414eb2a6209b2b4528264c5b663b4b50b71a6354b90cb12614a6d982acaaec680af5053f26e4d4ac873aa6282564a9aee5c8b094126a564ff02b4d3196a493544c16a698b70ad31aa085acad525315d40db2dc2dc9365c16a2e44e84795e5b99610e32c538c70c72dc3bc630fe55833c6596e0912dcd50ab3048d02b4b70ab3441c4b50b72745c867af2cb85b877b32564bc9824d82b4cf16b1565d4499829a82b49b16a0a624cb70ad16a2dc24cc12bc3549798e1a35d418ed1ad65dcab93b13b2bccb1752f25f4b942d45))))))))
(br 102
(br 119
(br 146
(k 9 14 0x5e98f1732be2be4682855d354675410af58418757c875953f0db16eab8b4aa631e2a632e14aab9b648c32cc30872462ea618ce94a50a962ba574896745e86755d244408918bd0fe508674bd30409111a5eb3ac5a721762ea6186d8a30a3332a98ae84e97a13eab9868384f8bd126c9a6eac8142acb1e2f263d530284a748c55cc30c360c36d8f06093ea9a9629614630d5731e2ba5d46185db1611e49aa69b85ccb09575c410ec0aca9f8a9a8275850b3aac8ceaca2dcb08acabe0af1422f59d5742e65b84e97930c2dd9d17e63d570c30b4a465785d8c30579c6438a362c32430c8713eb98a9860986bca9617317a5b89195e28c508578b721d3f14b0bd5641861865d4a3564a117517a2e6aeaa62bd370c30c357c60cb72a6a0aee31a182b286d8a50eb24c5b523146c08b286d8a360465aba302196b48659575b4b88c0aba2d260460aca62826c5088716b0a55c4af6046443058d2ba605651772ba5955762d4f)
(br 156
(k 9 16 0x1790578d34ec8f13b2dc628a9848c518af1875f4bd57418e26d5d24c2b68593b17f48c9b14613b33a2b64da4633ab9aeeae8574515e4b7177794ccaca2ba565a936a64456d7915d5d43e57d028cb7224b48579f2a2ad63e82babc8314935f47d53c3e45645e4ac96e6583e97a20e304a115d2bc5658b15907b0db2847c8bd54caf8b59592dd810bc969634ae97d15f32d4f4cc48c0652a4a30c53e44ec5895f23c931232845942bd8b142246ae97935411e328ae965126509791871f44ec60959674bd07589b2f45aca31234ec3147c8eb11e5e4932dca715713f4ec91843aee10e1366da0e11a1ec5e98226624cb70db17a24c46946768578a9824d692fa5753b0915642243eaeece85f4792ba2a4a78be85baba9d98a13a11a6282246093a4799615e1224797a11e0f623c8912233a4687d08911e23461c5dd9d28a3c85683e96e5484488d304af62c23415e838eb1e42cab48c52a460af228a304ba85cd4508f1461b6565071595dd9d57420e4397717719d565375945dd79284c3)
(br 106
(k 9 13 0x14f1f25e45ac28579296505990609122c4234912f4282b48bfa9eb884ecc32ae9f95321655ca75ac55ca9986cc85ea6653c2f5415b417a27eb8ad65dc5e45a43055730d3b0cb17a9982dcb5aee585410bd1425c43e57953c15e3048d13f2e22666094228214e2c8ab93f14161cf91415c441c5ea6644adac6852cc3053a96296cc8b594b5c5310c5865a66b89795646656d171504296988448b91532b5410cb1865ad773e57506594f0b15ac1125183c9752845d4b493a6185e44ed6b13f20e50b32538b20a10fa304305c111ae681e4cc9122e660adab885c84f96e28c1e41f4b92bc216b58b71865385783e972499f2a2856d99057b16146246538af47c244bd0518579b69f9232b650ada145664b6b52316b0841ca15e424c0fa5c8518a5942ad8f60a72442447d07d2341f4b91872852315728a4ec284db08d32d077342bc4e82f48f09327e5382c97e4882c99226e51424c6da7e0f224d3b0c32d632c51aee15e29c9d9532969185fab65084e93309f2f46c4bf0d329c5182842854541cb482ea9b942bb91f09d2f4c305ad6d68c8f93b2b6276b093724c896755d)
(br 176
(k 8 13 0x16923e23eb685d4d131430cbc855ca598631aa79f22ca2ea57ae22962bcb296d18b08f6353b344c102d253af214eae85d9a29d9491491570af5753b30d0715723e62d8d4fc5d54112353c47cbb9592ae53ca312352429ca093b29e49861cf917953c76b0227e23ebf89d0cea4610b5b49311f2dabf8ce946448a097223406a5cb02ae88f8a4aea2ea5783c85797f23e4488d5745d4c130cb703dcbbad22be5dd755045057904d89313e2753b574574a0a920b7574bb9492ae504c30f718ea58e68c553ccb)
(br 171
(k 9 15 0x13e42c1f49316e16e5184d85d9da1361ec579861da2e8a702164dad64983c9862ee7688594e5b84f87696e0f213a648a130c2dc538e31a62e91e13e17756cb58a49da5b8a70a130ca30b5a8a28c27ce31260a12742747930ccb67454c3a6bb832eaca924c427545284c31a628c68cc68c313615313e619426d8af96b16b24c858eb1a328cbb8688f903e51f2754926e6196e18f51428a619316c430d7914914b30d5d085a8a5dc28cc35accb5d42ca9f93b1f213627e4fc932d228ca993616e588fa5dc2b6498f94ed6b09f1625b4c68bcaca42c7c97753c061325490a9064aeea4a0e199524a504507b2a5690baada5a4f930c2cabb8c7ad22d25658d1492b2ba82d9795145e56d0db1022c44f9a66895a17629c0d154ca793e13e29d3b34c3b4344db2162ee344b709f1772dd4f0bd0f6539461dd5a42f55903cab252831a47a6e39a674c90568da23579594192479315b470c8f8cb514514658bc8c952c9baea02359d665652da06b27c3da8a31a528735715d4a130cc1)
(k 9 16 0xc695d28a2ee514b713a0f93dc9989d87ca662bcb718629230d7709996e28a7b9771a6a0b3a332634274c7ad214214244a8a2ee3e5792b416ea282ca2c5492dcb885b8a53456b0f92b6564afa660892dd5d0509b6294af97713ea585c8a518e2625b8eb09f5dd410a2979149274b730d7514b02f2b4b02a786d8a516e142b88469772f44dcc3564a98ac8c68b753c1a6a794e27629e4dd6f30ca9aca0a726c9994f2a6b681468f8a115e9f9535d41b657821d652ee61847a761866581ecc908736c5dcc3285455acc109182c5491535a4c3153186998998564a10a15ac274cb15e61a8a2d615e9183c96e1366d8a28bf0bf61c284af0a11e4c315318664aba27615d4ec9d29209d9865dd5d146509da5258728c9f846a76276a9aba27e63454cbb84da76ae9da2a69989dad216e2341963e9522844cc9f5142769f95328a538bace84fca9ada2ee4fd6517d2daac85ad5b18654c9fad22ca5658d05383e9964ccb70d136c2845fd3b1595dc332bcad661a8a568998aca7e5a44fd6d0a10c34ed5315327eb28588db021cdb5942e250ab26185796ea298209b57454ca706daa62e654cc327e2a62ca61861ad6a29421865786d861ad665854d6b2663b45ac76876aa64cd9d1592da3a66acb7aee6189186daa6344769331771591535dc54d6b284c36bc30c99a6231e186b586ccad1b330d535e5495d507))))))
(br 117
(br 182
(k 9 16 0x10713666ca997709f9570b74eca725ec3883855d774fc2a657d994bca49da16e32c54d070911262f4548a130c1646643325f9522cc891493023e8911427689218d09126cb716928a1525251b1424785751b32d4109305ea7eaf9451450dd55cc30bb96629c4d97109b55c548bd3b4196a295708d4ec5145394226d790cb2ae2ae508bb9575e4868ab98aa79825dcc54bca984d926284b51860c1284ed0608a154d7908132cae86595d50441c2ccd31960b3196bb96e14a244c50c5284336ae8b530e3b4bc936a4aea126304a085b95d4ec3b416e9daba276a08448ba94aa4b3a21a11a2254132c26c5bb1609226cb485a92228c30ec089b1e42823c94a0f92d23c94e304c55842ee1522ea61cbb9222eeae9865e41a6548ba94276a922ba2fc2fcc391e18659861af21222a4ed0438a930c10ced2853b1811421362857953c2ae1a3665871665745e8a94eca794e88863417a5bac62ee2f5695046ccc198f1631660b32dd811923022cc6d8c524cccaca18f2ca60c935cc126978c0963192302c7999595570548b22cc2ccc5936574bd0869c62f44d8c5166bb82c82c8f60db63c9b1832ca2cc9f18d5042aeb1a5e12355c67aee50a7e54d25)
(br 175
(k 8 13 0x5dd1114e55c9d82247681f4b5444abb32a488da9e30234cc3ac218615268c23ced6ecc78769661a6a784bcc50619962f4b9aeebca721fe16227258c9b2dcb08ab9612222f22cd3929c55c88883a76505870538b74454f1692ae4e45a45e539142338339393044e4cf2c261aca055d4b305592f227eb0829d872c216129d791613b4584b54ec5854f0479da21a21cb50ed2cc5ec618a75e4a7a7217a1394ec8f0a732c5945945d0cb584b75058d0b7236525c34ed0711b23c41ca708d9365b88388f16ebf88d90755c55c5251b32d9d0cb33a1260fa5e8a121c34c548a10a146d790a716e5dc65c9b2cd390b91423245497b02b91e1da61c9f0b521c26c1f4dd2dc244a762c27c5b9665e427c5382dc8d09f29c911c332454b3a88aba1da30c54c9308f14230c26cc155c46c508868a1304a70811665b85c59d2ba5e5110bb89896e29d655040a752d790b72f2674bba825740fea587ca8227cc332d75)
(br 189
(k 9 15 0x2ee8885fa4a2222225f84fa4a24c4dcc32a42ba679360a90bba82599fe2fc25e7b8fe30c186ab93e6586191109333c698a11721a6c785caf22751127c5984f8c332c62824a5fa464d8ce26e55c584ed02cd373fc16649a5e2c252c9f09f30d2501a69fa4a4f8ed5d427c32cc353cc1032d612929785d87697e27c7b0bf1522ccc341c24c4f93b09f2ea53ccb0cb14f30d2513b0a93fc0fe6098633d390c3123186608bc99eab853cff46c50427c48ca949424c5ea7216552cac94f304304508cf55c658ab9394ec7b0ab9861ed0729c58429e3169fac20c153d596340cc966628a74fc9d8ab986b28c69610c52c662d6550455c12660d25316b28c6849aca26d79165564be849a6e2ca564b34e44bc8881dc88aca5e59d302a48674888889fe6cd491774e419d4e57719d585410aba929198315719d1ba5dd112725853b5742c65952f139282bb86289796626d490a760c524494a4ac60f958cb2aae272ae8b1a824c4ac92613e2925989f9364e4aea22177186a48bcaae272ae8928c5504cb5d4b7)
(br 203
(k 9 14 0xae92f11b061a0eaeb3a0a7186ce9962ae31a29d4f1da2ae514c33045744f838c9f18633d5703e8da0ff19eaea923b8c794f29d1115b29e1fe538538ff514b287faba2ba146bc99e12261a722b612f1b630d572ba9b85395d0c6abab8836c9b13e29d652ee9f831a7f8c31b6b29830c35dd4f04707f3dc4785a4f72ca4f84894e13e3ba96928838498ee25e30c2cc930ba96a30cae9961426d91e1460774945195d26ccf0a78cf5942ca3e42ba4630c67aae1864ec67aba5398a11e24a6d88892527c29e3b423d2555d23060aae28ccf0ab92324c63c2ba7624622232d3b27ca709d8cb27d771572764444484991e314c334c32c30d652762cab78ba9110bb8bb96a5e57558d490ed179444ba859a722c6272bba4aac85953709316563d3909b24a314b530e12f11a598a498a2ee4d9daad8bc8c51da49432cc318f10d4eca7097a4a23c6582b9862ca4eca71643145e4a71865881dca737427c5882d5710ed5f52f0b19394956526d572723b88993e196b2824c9f23c5950d1863142249d8b29522058d1131a60fa5183247d13923461966102166448a932c2444e98abb84e47d07709d2051137415b4445249f97a32d7713e0518ad9223e8615dc64aca4daba2ca2fa5dc575811635c42eeaeaf22bab2a220a718ab29822e2594bba4a18260d451372fa60d3953cb7)
(k 9 16 0x28a41c53d650c30c5aca53aae2ee0a74ed791792eeb99690ed604ac8bc8ed282c785dd41186b28bc8b2b1e2f2b99269c855d490abaf2c685a8c59522cc19e5495b5dcbc8b9192ae8aeaca8889f95916556ca98b2a9e505250cf18616e5d45052520eb184948db0e41d530929412dd5b08388f21c3b45d5412dc678c35dc31ea993b29c36c2b65f90e11a5b8b10db2b64d8304bf13667823c9b09b2d45892627621a678b709daf27c94e09329cc355c0678b73055728230d650c15a455c2dc618a759414eb295b17d186abaf29c8ce85b93b4e44e45baae0812dccb5740a955d69302282b885085498611e4dc539261422444699e0814e4c0963163504ab96eb2830d652ae1265b8cb575250ab94136c528438bf19e30c53829d53304a113f2ae58cb70db16230c2d43c8911625ba9212555c24aab93f15769c8f15705fd393055329c14e58858d2f2824d96e498838a08bba925b8978c355c53996ba98ad98ab83e4bbaae5953f0b5524a08bc95929e59432c8112216a449415d5a314f19d5049b07694115d4ec574bd674674cb5dc224549ba24829eb2aae0752a429c771f2a2829cbd564ba9822b20b30815e55d4ec564bc9652ba26c6eaae152245490f2aba5dc6ea9e8885dd371711111a12f5774fc58d41494102282ba9816b41f4409795c42054913f2fa5dca093b574374db18b182604f90bba7e16a2453b18286ac21222041223e82dc81584490bb92f55c65a4a0aeae29294214e53cc10b1aae2ca4082d48124c6594104896a196a08c352429cc10a09b64bc55ca4986204a15d4c513f05aaea30c6e8921495d45b85eaee8d85b99641c53c12648c5b8db53c514ed55c29d751866082d4538770772dd3f19609f32c5c8a314e21a60a7619216a40a92b0829d3f1795645e4c589daeeae82fcc35251117118f27ca095918153d2534da5)))))
(br 113
(br 133
(k 7 11 0x1451455d44fd5b13f58424cab851aee53c58d4149455c5189f8409a61ecbd0a324c6744fc7d284204af4e42bc1e44e4a11b428253caf204688c09450a14e4a919908107d344af17714254aae16117527240b5a162cc8a924cad0ae8db112574b314229c77594ab86d95e07d5a458d5d11a0ee21c910a15b4bd3542ee31cab8a793e18e27d755141615a4a704c56324c528a131d4103eb5e0face9794e4cb)
(br 105
(k 8 15 0x10e9c847a221266a86e95a2d22cc6e888aeeb684342a4cb29c438ad89898d2c24997723d5f0a79261392ee479520c90b64795a1fc598a489329e578a9864a9e53847876a724948748c4fc928538890bd11b24c1dd2523c11e4995aafa9e5958b292af9712fa69ccd98f08f5dd570aba6248ccb1572be8881335dcb3ada8895754c9f17524a27e3556b0194a91532444091e9c84995a0b3adaa9a220da2d6989462ce0f20ee4088d5dccb2ac2ce16aab84494e5685e819cbd2245047909f244d508908115a26244aae29c5dc8728ccf)
(br 84
(k 9 15 0x11e8d8cb1630b28a0b1acea5e3025751b1745945956912f2aec695a04797ab480f6b49771dd6518d2ae6755d047a960ee9fb0211e578a7996928122b4a965745754f14f4c4a4a2228253c3b8638658870f63baee1812ca8d9229c82f45795d494494cb2365ac614bc8f1410af4fd2506128c504a2a360bf23c5185f996448a095ace858cab8af49455c9299610e204ad634525110af8ad4fca994513f5240d43c87d15a0ad33ca146c2b4cb0b288697a2bd3f0bd196a09534942baa4a2263853c32ca7087344ad07d15a3452f07b16b33c52a366eada1454bc246658cf55c24c524cf46c5a43dd33145292326a0a7e478af96552d2f08994532d5707b1262ee76a3625e25e4f946ce8508cb25e1ec284cf1860c657852d2f18651429d6518d296a092613f24ca585795f31eab8a2867aae50863cbcaae6593e568b48a29575f45dd5d2ca0cf1ed7909315e0fa29c61aca598678a34dd3918d2e2574c086d8af17723d6515b0af0af57d7703253f23d6d6742da6494f2ee0f6294678af16c30ca096519eb1a1a0ce28c5785e94e15e55c5b62c504504cf296bca4a15d4e45a458d652da5754f0adabaa4837ab4b4a1255958133a2ee58d8d0cca62be8bbabaa5a22cb85a4a4861acada8a595d67431d6d033c61b3a1796749f2222f29c8f68d819d5dcc095d2da58cbd18b13eb29110ababe498f69284483d8c9186508b283ca2246c1251fc451574dcaf27c2da4f853aca2966188da824995a0499627f8a514917757cab93e262262bb88914a618bb86707b3dcab32d7b)
(k 9 16 0xb90bb93eab95a0af15c8f053c812ae4f8a132c23c528a115e1022249f1dc1424f85789f1425690e0bd23c1ed1115a32ca70ba99619d225250cb2b4284ce8ba8a132c14e97946196344ad0bd1222bc65a4a2182ad7517527c32c5a465b3a1a251a5e1662ae408b39a256823c574b32f42ccaf0af0812f50d08932c505794957702fd5d19d5d433abaaa6bb8b384353c1e58d44432c55c408b31a25686654929e889ba2ba43424c57824d0d15e518ad4fc2b447a92b0ada17f2ba6a96b18d55c354cb0cb0cb635610aeaae58427d1b6741a2a5861a921baae85754b6742f22bd4b635111dd1796b4c68a59375745fcbc9661ee55c53b1613727c59b3a928444811a224a44827c59a223c82cd251251e488b1a15d27d111aa2f49124a1843325a51134449427c610bd5a48907708f166888cb1e4430185490f253d1111132cdd07911e21c55c811a2b0ada12533c46c870b929c68c7682b68da221114947927c10e4f8b317433ab48af302b091e2362364f84084f8ee578b0aae2eeb19960912f42ccb4ae216629c5789f5742bc2d4b3664d557c8d))))
(br 118
(br 105
(k 8 13 0x2cc44aeea985595356c9fa3e089674bd04fa7e5dd5709109304db3a5e9122a61dc6748d2a53907713f55d2502eeb695d4fd9d08132e1662f5774e427eab9495d45b4bbac21522f4aba4a518184a309b0a32fc62851966408598598ce314539220ee2762baa48a9966339520409992baa48c0a764e55b05d549204488b69492a42a440a729181466891a2ee548102baaee4fa7e47a221a20ee56c3591f0bd0ee47d7722456caf8469115dc47d412cc5042a48d33cb7047d6d2e2584baa7e2aea2811eb6a764e4a29862c211e27d5703bb1ab38a294ea985b53f0d15845b4b59572c29d854a7216626c55d1f5148d111272166b684f91f5d40eab6952139664b8855d6d2a4770234d12e25b557514224bd5dcc1)
(k 9 15 0x3042c29d85b53b304585491495d51f014e338c12343e9a21f4468874ecb195315d1635b5492a42a42cd5d0b35649144456419ca91112eaa49452841574e4a90548915ed5d053a72af819c895b4bd16d0c9524524222a4ada514a909f57c5dcb198a13e1664e85c87d26c4896e638ae91b0ce514a48a28baa92b1830d630c51492ba548bb5dcb689b44457415d5dc2854546c57492ac6548508ba91b5ec9b059a7e2eaa4ada3d87b58c538a5152224468ab0bd1664d8448911524996e1112cc1f4538892dc8111a2445487d0b32244fca75b428a525972da4d8a496d27e5d4a1091142629462da2daa28a594514b2a5711591525146d0ac9425e982678584c10d114e0c1234929660fe50ada0a31428d92511e28a6095217629247860986af852451aea11e8d850a4a2c26098a2b658416663961292498608979669d84f92f2f4b73fc304524a0b3a4941112cc9108f9666084f912045304a1050a221112cd0724a08f47cc118e548a993b2c64942a448a220bd194449820870eeab91124a50936b68838c70295072cc4988f1fca08c31071524f84783f98250856c6709f2ae608ae8c32924e50726d5f09f06093e5c8a089105b47cb31121122744f8c11224d84785b1363d8889865b8558838a357455c58d0718eb689c8b75046182d94f02db32b693e11e304a1314db))
(br 123
(k 9 16 0x7c8ac93e1633456509f5749287c89f4cca781f492ac6a08b08b09722cc2e448956304505256940f953c49415a4992553d65292049ac692a820ff5055d65ca9056a3615a838479960a14fc2c6c6a82928c11f2344ad16b32c60883aba4cc2c6ab8cb53c1ec665654945ac65a824d82a6998d130429e60aae182ba8688b341c282448a09522825085984787b2853f4947f0c11520ba5847b0d1244344a79f20b62cc9f1332c624a59a825bada15a304304244b595a09f23c54860936ab8b6ac26895d026d6b30456a6613b4e541054aca53c53d41494d3016447c498c25f8a12ac14eb69590a72da918932ec2ac3e455ada24ccb09f15a1725585e94e1f211e4499611e32c931410ab58c2ad3b09315d58ccb09318d32d4f5ec11a23e4894e2242c2539261f2224cb15ab696e0f20db1e49307932c17a5c91a28a4889d05e9264484489d2fc21a6d95a16a4949993e13b3e43b87c87caea498b089daae5d49f29cd33542924ed5d16129c9994f1331595acab8c6ac616b24d4f09b0d12cc4994f5942355d17d09355c2d6b2a922caa786894b2661b6a7b1a574a965c27c2dc9b16609b584ce8fa2d616eac94e0d1525871494cc2fa5ba9e0cf26c4ec5d96e2cc8d8cb5757b0d10bb41c2b52f04995a8d85d89b1665b8508548a124c5288d32c199224528a1152b58ab96128a54c9994e1425855d0612b59d06893336c3449993e1525b8a791a60ada016ca755c6d8cf126568344ad58421c4cc930d127cc1068aae2d653853a0e14eb096e0a724d3908d1265accb34cdd)
(k 9 17 0xaf09b93e292659862ca5988884f996ae8b28d130432c46846ac215d5dc9d94f4442664f8db053a8a61982b684384695e2ce234c308d29c23453966af832c594db5ac4fca58c0a9209319eb68a751421d5d46c19e5387d4e4a9040a222ca29ca79961964456d2ba162205610a7304c50611662224e423499966272498fa34428ca7011a88aba13ab594508d1529c8fa27253862a9e6584985749f1112cc1acad08d58549111196a7859a7213e12659a8a6196e0934e423e618314c32bd071450a2957292ce96134c53c61a725b824c890a30a311a29216e5793615e498fa27e514a75accf0c32b42ae4f99d15a13eb084488d2bc266a496e0b71f5391390a79a69d94e18611b2a45f92627c4c42d62bc998face8b32dc2a45ba72a29962da5942dc628cb0c0ada568b4936ce85b9aa302b08b28c6ac215abe8b086a8cb5a56d060aae2dc2b45c8c1585810c15149ca9e15a31a34cb69aa0c24dcc396958458ccb8628599aa2dd872ceba82dc8104d96e3c85b9520b1b1a5b81e4b75d48932c1dc5782cd654ec2dccb4e54103e90e27c4789b187342a28a0b32332abb3a1666a8b6987282ba9392242162dcba89b09b32c578f25a4ad09d10b2da5698208f26c5b92216e17927ccb07d15a5795261846c8714f2ce10eaf95e10ea4858ca78dd1365796e0ee2bc0f23087d1752041e49b14f0e62bc892c65b996998b6855c51aca5a44ecb4ada5682ae4095ac686958d16918a23c609a55b56128a29232c2dc8911f2444d8224b7136578b691e0af5b4875d4d136cf9))))))
(br 162
(br 182
(br 96
(k 9 14 0x7c85abd26b4186aba6a3443ac5a99625e7f8374a7075a0e19eab96a1b6a796b0751750b541d351352441b650ae276b021c10eb1967c8d133abc8cead209b36c6782dc46ae21b49a9ba1332b4ef09aaea7683bc8d3e58106a95e31c5c4cf1961362b4db0579b631cdd04993e1da6d9d61d636cf964c610d30ba2ac2649994f1a229d1312f15a55cc30d1186458d116529c4c4359321ce9985396625e53c93374ff0b33e42b4619de19630c6786593253c1812647392f61cdd3ac136568690ad0e72844c8568d28982ce5ad3544c750b306e94262c285791668988f234184284838ea26cab02d66db325e43ada128459c44d5719946c6652f2d6dc8ab8ab9ce29e55d9b2a64bd81174ed2a41222e834cef0b339c998d12344d468873957142469da1de3ac688da1524cc13653b3230c2a426ca13b455c619674d430d6b069344dd0739a637434c739da1361a4cf0489da55cb59b626a1b45496530c32cd12b4bb)
(k 9 17 0x1420ae8fa3e4a12bc1de196718979d63e9921de3dc6a82ee77992578c71765685accf18613326c5d1330615acae96e05dceb2dcd316b1a6196ae95e15e29c41c16ecea5e3986131c6843e5a9332619321323426641865bb3aab84ca5e648618af08d264d506115b31c3fc61ade043a0e15eaba6a66411616e42cc71a6b594f5258107394e1ce99822c8730cbb2b4dd0e31de20e7388d1930c766431c31c55cb595e778579c6ae8cc84cd9939cae8e32ec1ce5b88d344d503542bd073bcd10d12927185d9ce5685bc344539766a9751322de509f216f16615759c34cb32ec2ecd10e731cad1420c70d2689327692219620e2ace712f3ac30c30c3acc918e2cc67a5e19e839da27e41c1748397e0fa5b8ab996c086586d6946ac8db4219b46d913741d6ab99207d1ba83869069b023751b3b4990e30e30771661742a62e8e7604196e09a53223e9ba0b5b026e91a4cbda25e55c1661164fcc94bc8d8bc8c955ce31811ed38a2e8771074cc2bc898c91673fd6b057acea781a513344dd157091344ef0cf11630c9f830c930d360433ca146c604b99490c32856b16313f1a4c08a108b30e4fd494bc46c6188b1a60c341d1327eab9da56816e758718cf0c336cad55c664c393f0c33ad2f0b71ce26426432477226978a9a6609795717489b0ed18d28639321fe43893069b36594db0cb2dc4bc568cc99664ad60d213213e18e4c99b7a46484cba23eaba6e87f85f8b761c3fd332ba1fe2dc5acbf2648d04d8ba11ab582bc67ad63e9f2ce9520ab96e2648382bd2f0e332cc90e73447cb8a15e0c355cc91ce16633cab87fa7e15258c73a0e7695a0b34bc24ce304d9d66584bcb584daee41d49030ccf41d350c99a632450889664ed05d9c6688679f2ba8688469ce0c6aae73aba5bc6e4bb0bb3dc234f9354b5))
(br 133
(k 8 14 0x2ae4e9820b5936549ba2ae374d302ae5793a304274bb36cd50ad1761725e41525c94f4e42ccaf3041645c42ec9555c2bd5d3545c42bcc11352e57539c19729e4f42d6439572b4c10c10c12b4c936c31c18261a720b5aca9c829d9355caf09104e98261ade13f2bd5d354ef05696a3749c84e433d5d2bc664b896a6a86e952718166ae8599322b4d318227a6996a16a5b8bf19e28c0e66992210e5bcc1173043b264bc65ace5bc2ca43843ace32d6b2ed31032c254d35f43e44ab1a4e8b8a7a0cf704ad2e45d46054f0b74cc33c55c870cf1825b8dd06e89d2dccb0ae99e3166e9ce5d8b526c19358c272cb856b1ab594f2dc16e5694f1931f23056361c16b4fcb75741824fd932e6326ae94f39c2d415d5e4c8b26b1864a6617357433c65a92b58184ad0fab28b5a9ebb8698c90c92c61322d4d31c69f832c7d17d274ce93d3e40da2b56b0d5574cf0ad305572bce9)
(br 154
(br 156
(k 8 13 0xbe8c5831eb39ce36d810bc85e56739cad0738778e72b579734302b396b1675e5b56343ac0cf5e5672ae564e70998c39865e4e71592a65e4ef2b59d304264c328428cbb18e30c9918b28caf167050b325f5cd2b4578c716e4c8604be90e5682dd591675f58f1e463c62c698bb59da95f4604b3b3a2fac89621ce30633accb623065dda11bb31e6757d0c3acec0853d7d644a903cab2186b38b3b0e0a98a9b524c8f217e22cd0952ae96633a30250861c61b3ab38b39872cc565a118169456599304dd1750ad0738eb235790bac697231659c1665d5532ba5acbc85c860986b3867875aa63758f061aceab92609115a132549a61a62ccc10dd30c2de5998b1535e4db4ec0ba9732b42b5592ba599223745e4ae95230e2ccb91731671876d4b9b021b559d791cd5d4c139ced)
(k 9 17 0x6745083995d302284993743745d95a2e41862e4e30aeb3a4c4b39ba5486796a15a2ce604698569424eced33a1da6d8ac981374c103acc907789997939cc10609ce5a95a658e69daba8648374eb26439c6d8ed0c58ba264eb2a43b4910ed2d4735750ae87cad61f25dc991866eb3a33a3b41632d4548d33b47b8af33c34c21cb18c92bc618579526e828c7b8b595e6ea625681cd5d57d06d952ce8fa2345dc5a8a92b4674f904c962132648ad05d1d61c6578ad2a42bcc3374cb1810b5b02684619ba1ce0b5a62285cd375710b9b3218636d7118d0a95c5b50cf1b6c09da5d4604735750db0a1336ba9da5685d4c32d6187604dd674c155c0e0b02a985e4619ce2b2758738738c334c6d95ace8618579162bd7916a30c2b5590ad54cab9ce3ac6db1a6082f26085bc5d8a91a4ad6342a43eafa6882a57d0a9057a66c0ace0c159d710c12ceb79591812ee5bd530c0b1e30454ad66e8618b71323445c82bc5b8cf1326e9522d55d031c6f5b11323e84c9ba548bc8c70a922cad1b50a95e436c1ce89af22ee5d8c359c27d570b9976694b78dab02ac8b388fade126abae260831c7d0b797917630cc12b5750ba99e0c35d4598c72b4b53b507))
(br 119
(k 9 15 0xad175156638f631cb90e717731cbb0b718e5f81849c9726d84d85d837a72588988a79f25c95d34ce90c71a62242b4b93b41772d665b3a5d475ae634c2dc638f62c41cc3093e18e55d533a45a4ad3242ae53cb495e20e2de5dd572d661857a721072bcb488f912ae9aa4e827a5741f59d13aab82dc7d5d42ee5795a648ae85c85c95620e4e8b115a6982850731c53cb49392962d62d23d863a0e192bbaba579aa0db04495e648c71f4574a119d1312e41f5c12741f24e84e895112ae9aa16b31c204b91071125795a748f21da0e22ba839a23320fa23441c71344ad07c95e1ce2c4c705f4b92ba4e9a62b4e904694b08d5bd9d0c30c32bc68a7a08a2546749e8e256841cc31692e45dcaf0b71865acc7574d52443e430cb706d85b9a2568398ad3241c4569860db2b4a30648af1f46749d15a15a68996ab81f4344ed1a6388478a49a2284b486d85788b34469af25699d41c0f622427473873986839da9c9521161ce998d10b7a0e18d5655730c28c6196e15615e6a8674d530c658d15ac5a4ba8296b889a0e71b6b896f2967c99916b2eab884da7226b9ac681b6354a16349504d8509867c8b59331865e4951792662d25acc32a59d2740e20c336dc1192368e697909b26616539cc3674950e719236ca90db17523c63455af22f2b59a25684785fd6516f55c594a996f2ae5659d30c55d311d2306458ab9a29e85c85c856aa66d85190e34c2ae8f9771533029d8998a32849b19906d20e4e5792d62aeba88fae220e55cbc975284c33b4c1)
(br 105
(br 203
(k 9 13 0x11227a768d117216a648619ba0ba1c616a738b32342bcdd35412a324e91b43a439cd513d3b4911f233cb909d36c768c30c337432c2745e4cb2dc538c30cb2d4eb1ad33a36c688f91da488688d89921ce6a89e8d51721ce5a8953a41d6224324e92759d06a95e1aa5b8c33755d0f43ac276749721b6838c30c31da2e56b026cb513a16a5c9d20c335439cb541c1722d4e9095354cead6ae836c2e57746c13656a0e1931ce7496a16a2b5756044f0ed304c78679da11e2dcdb1c60eb2dcdd1960693b46195a19614e608ad0ad4c4304cf39d570eb11f3b433c931562ee6186789315a6da361260c115a5c97d2ba2d42b4d139c2bcdd0c32ee75a0e5483a43acb732c27a574e914f2dc6e95e1362e42dcaf5ac2ce2387695d3a45999e17517363d5b03558f2fa89ace2ba2cc7c95e10726c898bc9d62bc29cf955c5e54f09d08d2e41025c91e264758548af2444daee738ad8749821da758f918b15e6e860af215d5bc62d590bb9cead9669d824cad0a93b4274dd30d39)
(br 217
(br 156
(k 8 13 0x35eb98c68609da5757908f62d531732b22e6aeaee0dd15ec59795ac6ec70483b325d43b5790b7674c8ab61da2b2b99650bcab6b48b2aee0dd13a7490e3dc930b31dc41c16a838ad26ce70f70599ce3750729d5363c182478f91ba11e6d8548bb97923c6ea0e0db15abcb3a11e57823ced0ad41c5787c96a74826cdb3045a8ed16236c870db2bc29c7c88f30c5b84599ec5aae1575f4bc85e4c139d4f13d0af2ba4f44f4b93a415e6a99e31e5ac5c98213a16abe93d3e476819eb595e6e8548ed1ba09d374f930d67)
(k 9 15 0x13b2e632c3743749d0af2541e4b90cf1812e4910b312a5a9d229e2d654c4eb0e15615e678c35dc2eeb99492d43acb705ba3e24cbb8cb69d1b0b70738952d4e909134427a5a86193a13a30d9d3241862dc9d37415e3c97913a2f2458db3555709d9da32d7915a4c48f88f87695a36c5d0f91da4799d06e96e3e49906eaca2f2c68c68ad1da14eb2b261dab885adbb2cec098227618273996ab8678930bc92615a30d1f3b46d8469f238c47c54cad9666ea361262ae67424cad27a5f42e49d39c264dd06198229ceb41ca90f71da2762bcae9aa1ee5683b96e1532ce2bd6b0af5dc204e716b2dce91962a65dc1d2498af21c538b746c30c62cb385c9d2302bcad656c36d8f0cf0772dc61aee05c90e244578c359c5e45a8a7186b984dab673a0e1530a49125a83c902244ad0d13042e82b4b51da368cc8811f25249d5d42ee4885b97d2f29d83055315e0f91ba748c116b3553b21c15e5ace907c9d2a98dd1da498ae8ae9d23b4cf02fc871221f25c85c95a4c87c95e344769b62ee374c308715e30c5c86a8c129c6589f8cf20e4d9ceab97605b9d23553d11b1323a4ed11a1d2ae86185bb2656827a368ad12a748b71f2c08b582dce9322ab8712fa5c5a52f2ab8abb16ae8aeace2ce6940eeabababb85745d9d23b4694f95adb10991963542ba27ad2aae54ce91a541cbab321b61d63e4b710e16a738ed1750e755cb396b29d9310715e32c9d8e75a49d0ae871274112ab88d85a95d186ab9769e8ae8ae972468748b72b40499aa57aba30cdd09909935424c274e716e5a8e08e32b453861cbe977264dd64c14e2dc589ba2d41326e91a1b6524ad6047905ba7a2343e49d16215d354b9099344568ed1531722769e9d24883b4710eb1f23743b9320f91ba24cad91f55cce96b2dc1f2374bbaae5accb0dd41c30cad2a473))
(br 210
(k 8 13 0x768dd0549ba18b374990a9344264b507c93a13a7382ece72346e9828382646d06d9326e88d1773b45cc4c96a0995dc9d04c9ba3b56b0bba9e5ac3756517660a360e70a9264d11721521b4c918b16e16a5e4993b44e84e9313741322dca909d3259d0b288d2a42a4b893a13d2a4b89da1526e982ab84595d35a634951776745753d2743682eeae89a39c2bc55ce715763c55caea769e826ad61ce274952d420e2ecb593a176769821f25dc4f84a982264dd3a415d5e455cc7ae65ac3b4e693d102255771f25a82ae9e9da274a91731775e4a796b0a93b4c10658d2264bb8c307c96e2644685dd5b2cca91772ca30cc137539)
(k 9 18 0x2740dd574bc97d1e41e4ad3021b4991da2b224cc78b71772bc31c8f8e754cb50bcab659cac8ac97d2d42745aaba13676b323322d4c10dd15a69c63c9d0b3b62bb84684c9baa98db17230c9d11318656ade057932568dd0a72824eb261ba1773a49d172ae86e84e8ad162748da2fa54cae96a0da16e2c4dd1721534f4ae96ac08b99770cb5bc2b5810b50991a25db26608234c11672b454ceb15b2a659cdd2a50709d2ee54c2ce156bb9533a46e9761820f256b0206d9d24e8b557463c1264c9ba0eb54ca796736ca90b39860a9936499775cc07124ca9604ed46c0d52742642649d374f904d8b916abe833c1e4679362d5490cf1b44986795e1266095a22626c579ba04d9ba4e8b9574e905d9827682bcdd13a18676952b58574e90989d23e4ae822ce91f25747304c9ba40b6206d9aa44899664354588ad172c982e57d2ec3a457463d3d6c4132ae8d56645f4bb15a5a82ba4f4e92d42c41325bade2ec13a74aba6e82bccb0c3374d51721ce36c4086db265bcad1e40da2ba09b39c5ba7a5a9d22e42b45b98f043932589bac083e56b2f230c689821820eb0e626c63caf2642648713a6e8609ce2b4a955c2b62bcb311216a7c89e8ae93d274e9073932768579720b32342d6469f2274c10c10af1f24488d13216e0f9265870995ac6184eaba3c9ba13a17915e116b29d2408449825683b4c79ce0893b4db04c9da758f919b2d663c59cf92ee6e86eaca167374af2a539))))
(br 203
(br 84
(k 9 14 0x4d8b9274272578b3053936266579631666584e4cf0a3166b88630992ccb71422725ad670b316724c5194e6589c8658b356c4f98e7f9ba15e1a23e864aba19230c19ccf18e5687f91a1865a829cff09c9fe6785695e0a73fc990af25e4f9ba2e4e315d2764cccb16e6e81ba899962fa61aae19e374d10cb2e42265c5571574ec55c4e4ad2e4c10c11722d233c609a21a24ecdd4bc5f4ae859d132c630c4d99636c5f4ae8b498d2fa568609b6688574cb1b615e498b19366ea0e73832c6e96e29e538b90b529630cb7a5e2ba9d9922ba678db1320cf234c112f2766e830c719922646eafa33a37460b1eab8678c305baba304dd4e42845e4c141ceb056af216e33c344569ce2f2136b8982171304c355c678930ff31c55b361425b8db0eb1c6bb88fa8205399eab9868d834ac61744d88d95a0a15c4c0982678eb09b11616630c22cad344604b8982738569410c127c3049b186264db0509366e84997323e63a0e0a133c2b433d7d302b3861987182b78524cf5ad2f0598598ad936638c339c718458ae92655ccf4e4ed)
(k 9 15 0xb916a758db0b909e9925a86395a748ed07d1d66e853c469da254254dd1f2608738ed2441826d83b4c12e431ccb0c130c3a4ff051a9e3b43046598607d32cb53ac1d2658db17230c274274cb09d1d26e84f4cb2d4eb0f56f0c70c7071354e90d50579aa7486a8749d66493a33a3a46a9ba13a18615e4c89d3741f44e84c8579d26e9920e731c3a4254cf06d893254509ba578c3354791071963444f47b9aa1aa7384d8649967587699e5aaba0e9172245630674d52445c9461fe998c30b930436c648630ce93a61963182758488768cf0e9324b508d1da608c78bb99213329e4a9826e85a8dd3e5810db1ba1b61ba679361f26589303d93a3b426c499ba1ce4884da266392639c658cf1a235439cf904998e33ced2d433c2bcdb0c913a6e94619e39c4cc26d1336c36cf930453c608c91da1826e824cc91965a9d6c987684e9ba027ceb3249d09d0c739cb29ba7482345086e93a1d2838cf2bc5c8c33541aa7492209f196748509aa5aaba3082b432c574b31f24e9d23ac768c30c313a166274c73742547c95d33c1963e4e92d45e42746eaba1ee4a83e9660af594599f26a81ba1ba759424a8e92f2159374b330539))
(k 8 14 0x2ba3747c8e72741da688e21311845248119d5acdd1da4e8409921666893227a1844a8f90ca9021023085dc612642652f1f26e8758c189f6b43ac204cb18ebb8b59794bcc90f909d25431d5d244e90991da172748f90950c7574914e40fabe95d30caeb3a7599216b374f91a21f26d8ce9ce36a1f4ed0f68faab92f2ca234dd1b639c7c8d10dd3b49909994f0cf5742841f5af5acdd0ab9ba56cae9da9c9520993242742d68389d31c2bc63a7a18e3e422d3d32ce90c73b42727599e1f22624fcc739c6896a0c3254688c08d12e20ea269da1b65c49d0548d13b47391a1650931863092a3441feb78b58552a57108d1320a214f44c6125581374c1)))))))
(br 96
(br 156
(br 172
(k 9 17 0x34c186614bd1851112ae4ec354b90888bd30c4d4b934d8b634ef0898a33fc2dcc326a6e84a8dd17a5d4de9d21b60509de1fe30ce71d2c297a0db4d4778619a626a1de6195a0e732c5cd351de4686d8d32759d1bd0599862745dcff614dd07384d4452b59d5d462c1bac597a1722f661ace2cc6196930d671773fc39a599727385c9aa2166d8699ee0b9284ef0613a5856353300d36147353539d331aa18539cbd1d6c693d2d43bc3ac67a6a18669850841da52de34d9d09a8ca2943881e86924411e3a43d225bd16a5e8779bd1b46149d0284ef6f4ad075b4a17a1864e8a50c430d990ef1d636a7a9287781a5495816f4186de87391e59c3bce9614bd0758f28b795f734bd7542d4e90469d639c74bd213b34c172639ce216274cb0ef2166d8778b39a65eb0a1b639c734a1069b6ab3a6ac685096726a13a146d28e9614dd53c33ac685d45d4d3664089664d3634450cc9360c72cc61abe3bc6d0e717a4f5c10558a730c5c85cc2e56722c26c2cec695a6d8c699d31c6b13b62c33a59cc59a60b955c6193b0ad39cdb23c674674c30c359cbd1731811973562ed7f0c75cce71734ec0e21559d2f4b34d4ed)
(br 167
(k 8 14 0x47834d8b15a7c860495153754e9065abeb38d09a52be86b1a31a16e57c85b02d686e8e709d13b4346e8e76942a6749de3160cb634e942d850d29b639c6046da1a34ac2862d0d1261da1264ec8595a6d8cb1932ce73b5a35a694dd4d40e7274b90e70b7b5a34cbd6047a4c487a436d8915436c692f430c7393b275bd0eb18136c36d3b4345dc34d5f0db2d6186bbaae10e348db3b47786d8b93ac3bcd54ec5dc9d95732c2f4de8b90b9614e715f15f32c714d30699bd3a56b0d33b45acaf9b6c0b1a21a0e2b361a6af9af634635a50869d63b42b4db6b5814d5790e709d6b41ce478deaf25e8c0a1a3026e859cbd21a9283ac6d8e721a5c857d0d17e25457ceb1962f27781c4ad1161fe469ce375811892be3aca563569)
(k 9 15 0x2ca34a888bd30c2a636d571532f5251613b443454cbd0c6972abaf22a633c5b86797a17a17aa98afa1a2ca54d5722c39c194bd2642a68682c45b849aa686af22f49e96a2e6438b70b339d5b1535bc39d4b1892f24d5570a9a6a21a4d5a55842d421a49b1a2cc1cecc93521abaabe76833c1b6ab8d2ab6cd9ad63c63c52cb339c39d8300ca54b7a5e8c531ab2a4ac08678abb1a4f433cbd0c68bd34c629612ca5d499069a1a2f4599790d363439d753b42844790d1665e4c305e9962a6678c3495771692ca57cba98e5942dcb32be2a4cb39c2ee599d62ea768595231235d4cf0baabe594db1332ca6eab60af254594af92621a5183b44355f1ce4986e96ead9355845e4c28b38bcb0ac48c4aea34609d68d750db4cc12648d8d186bcabe37a0e75e4c359459c30273af29aa967f8ab8a70dd30c59861b3a2a6c285a85c8d2b027696b18b1da18134d0d0ef1a6b5b1a10d1bab58c3615611070ef0c2aee29c7b9a639c2646184cb026d8778f71ce3026da6aa98434eb1de17217a4c886b166985c9aa1da30cdb55d7906e94e1bac08d29bd5ac39c6d839c8b181264bd1bd675790de92254cc35953b073b120a739d35039c5aaf21d236d336155b0ad9ce053926a9a1a2a64e84d55359cb5aea0dd54c31e5e55b39d6909989a9ceba82f46348d08d4d4629ce35475af2054a66314e70c69cebc8dd5a54b1870933020eb5e4739161aa538c36355706ea6a5ac4d57903accf1aa39d790dd61cb5af618f55cd358513)))
(br 192
(br 118
(k 9 17 0xb18d32f63bd3f2be1a71ceafa960678eb52d5f54c3ac1853fc7594e3154b09330aa78da1893fc52c635573ac634c2a9e15f52d75434434434d30738ef1b69f8739a658d854ec36a53c62d7514b14ace9255c43a669d9d24a0b513ebab6a14b5d5a566436ac68c694b14b675a52f428c39d630b711a598598a734c33c1667389317744c44da757c77a961fe18e5ca6609309339d930e744c1de57da74cd4f19b0d339d3b0ef296a9b0aac81466e8cf17b634b8aae508b318aaf9613ac3ac86aea17a19eba9220c51422cc5e9d65a8538c49fe36ca51230dcb1ac498353d3f1131fe9995302a43d9d66e8614868a9234a99a615234ce70b09a65a8b095336d3b5b439c2a4cf1b611e15236854ca916a598498e718955c5dd631890a95b5530d32f6ac859a96de855c9b049ab655ca917a2ae86b4a7586d86d93637426ccf0bbaae39cd344c0a92cc6e9d63bc584a98a9aae39cd31b69da7a049aae122bb8b708d2ee439a620e6d8e70b199e2cc778c714b15355c738de9750eaac873a762c6434b0a9e6d97216113e54cdb0db41c4ecd31ce09f04fa0e6daa60a593e3565988b54ce72b2baa2614f5846794b3fc29e5e8498b52eab0854d7539c1b6baa0e17e14ec589b0bf1522d436c914341924d8b509b36c8f0cf2e42a6de98a0a9b46b692521a2a6ce8b95d5571b12de494b33ad35)
(br 115
(k 8 13 0x1350cf5b55707fada4ec5eab61752da9aaa60d791eb1834c87172aba7a18aa584443ad7554cac832d8d09aa622ea2d4ff172568595a326a5ea9615b2b25848b1590d31b6c6853adaab85b5572646149a96a9daf2053a6aab8b28dd06995a1666e94e14e0a9264b30a114e49ada0d35b4b54fc4d4baaa616129c2a56305cac656cb50578b92264c8b555d3d61c32c5590b0ac9ba1b4dd2a46d2b5bd5942a48595f6342c622cdd31a9a92618d5842c274b0a898584932264456d0db54c2e42e44d48d6345e85b9355b4d353c0c515f2b46d0ff1a646a7e56426a75a9616d1b468cad0ad60c69a9e11a16a11a479d69e87597a928c68634a7a22b486342e5111ba675850b941d5914f2b2928a7a6a1ab1de4d54b17254d7514f5b533)
(br 117
(k 9 15 0x18f2762da1262f4d354c2dc868bd1535d49eab618a19626a8698d13c0da27ada09a89b1b56d09f4f4868c21f213e24d0d5d5570cb18aa59a62a45e88891a1ea6a34ab285e8da5d456ca99355b411a2f5570bd4dc4dd5322c16527614267aae5e95329c2da12aac93523431aa59352da5e96a2961b95b4bb96555c314315535d50d5e4086ac29a89d8995b557027c27c996956d0adb5a60d654fc4dc37535165265531570d354d3d13b08d0b73746105953b2464f5572a627a8d92f2a48b13f2a6ba834c868c213b2a669a7a5ab0e2962ca548988c53da1610a757d6516ed682858534ade9ba34a2c66955718504694b59452b4ab0a1a1ba16a15ed2893069ae236d572f286a6a37a37a478468c5694276ab94243455c648cb2d4445795b413e3dc8d1311d25e8588990a727c549ba0f732ca98ff2be1ba539260fe2c4538468c224cb709a9594ec1c11b44caae918918bd0994ecb72be6981ba7bac21322463783589327cd3aae0d61fc3096e6db1aa783a455d0d294698564ab8c6a964f859a5e3fc594b723427a6594b2f42c2594bba7e21a5b43693d0bb2f4234a955c2f4594a94dc177435574d45dc5dcb28a12a54b33c26a21a2a53f2966798a0a10b31a42a49b2f413717a4db365947b10d2964f49f01a54b434c536d25)
(k 9 15 0x548d33dd8d2b61844d46249a9a558423c5b8699eeb5a1a2d65e8c68bd14a31a7cada30629e15a9f9fe1525c85d46913e52a4a02e5535a4ac95a29e564bd2da9981eca99592ca5e8950a53e44953d26436c26453d0d26c2763122a4db53ca59332bc56c34ab298d30a236b6a9e26a56453d6d4cc21a57c6d98b0a73154f187265610c718936c5a48b2ca32c312a795914f5b4a35acff3744f49980bd6946491e172bc9a69d85e85e55b2d627636d5734c99a621720deab2594a118a5685097a0ad14a6d8c55b54f3bc5847b4dd10d6956137aa793314f5e419634d612d417a9996b29e0c752dbd16aac85ac34cb558452c1729f8bd5ad5966ccb5dc8596b2ce58caf9534cc5649b1de6395f3126956136c584cb0b934c98898ae2a7b1a2b24eca99bd07fbda06991a1eb5a116de84395f136c68434612c624caf53c2f42b54f0a59fe1a6a7a1abcaca35a0c2ce85aa1aba8a79594945642766996a0d32d5874f4e9))))
(br 198
(br 165
(k 8 15 0x17725e445692ca2ae171295231653fc2ca7fb520e9585130f717932d632ee29e9893329e345691da3743453d0db5e453d652a5891d630c89ac2306a797714f5c43ad651714c4444b92fe3ac5fd13186739610e719eab8ab9eeac8748b2959196344ff19e15933ced0659fe1da67923166759362ca4f4a95ec1b61d27f87c986b28eb2ea1d236c738739d63fd61039cc318f3fc55c59d8f44d6102a4e711a658cf0ff3446a8c79752ae6dad25c8a78b395736c55ccf1a22c27488f9da52827ce919e36c53c9988996608d2e4c339c674ab8bc97a758499a717f44c69cb30cf46c3167391f11b674c32ae76ab2af8186469ce1ceab8235110cf4c5790a7aae6d855c5c86939d750ab9ceac85e4ab9720cf33a50ab276a6a0d128c54d7908fac25fc5fced0b0b76246bfaf20e75e5751792eeab8bc99661861a661ce5841ce749961d2b286ccc355d4f0db1592ee6186da9e75830ce717518f55cdb4c4ef)
(br 93
(k 8 13 0xe722cc78a51a2b485e4b48b78b7aca3556b4ec5bd3503ad6f4d4344ef4dc99ab21a21866b47c8d12b29e93758448c374768919a234d3b0d13fc2e49d8ff16b2da5ec699da2c21d23bd6b0d15ec5dcb58d32f676b7e0bb9ce5c89b1fe99ab208f2bc27639d592e43a4ff0a116648ceb57d3f0bb90b10e9a9670d11860c35ac142619da9a86194aac8479969aa46b685092630c30c9aaee186ac9d61864d43bd6b4c44f513030cdb124738d5047892688618479362e4989a6316316dc868936316b58d298b136bc8778b59b63ac76869936478b09651d330c89a6ee785286ea625881d6bcade23cb59969daae2ae1da2b22b2ab868aee7789a8aba767398629421626e4ccef0e74d55927a276b09692e439c4393b0ab4cc4dada1573b474a261373bcaf8baa6a5b4b79693ad53)
(br 183
(k 8 14 0x7596e2d67787587786db32b58b597a9d80cb23cef1669d8dd34466ccc8ce9974dc4ecbd3b41b6b589d9da9a888a661d630e9d9130ce9962c29d9865653d0d30a315934ceb13533a768eb26eac8336c59d69e98615f3b47c823c34d3566c6184353532ceb5b448c6d96b09a9d661a620c59d61da3ad6d4d57713d44c48c32ceb19336c3546d8bc9966186d8bc9d607a6185ca1a0b15e4b5a62698768db19689a76ab8558ed1353e4999633522dabb8b916d08f877aae61a6aac82224f4d319e3756d3ac2e69aa2615734c768374b13ac7b8db4ed530c326226a4c4cb19b3262dc1b652ad642c19b36da319661826a61aee262b5821db91d21724c56b36cd3226066ceb34c65a621d6528769863266da46ab85acdb2622951f02d6619de6a8eb1ba1626986e8699de09f34c2dcc33ad570d50ff5acdb0a71573dccb0769a632c778db0d31b65b82e4d33dd614ed4f)
(k 9 15 0x16d073a7e08f94634d3f4ed6113b59418926e42d612762f29a874a7a5c9312dab18b69691962da5a53b0b939c5b4b1acaa78b08b09d61d6b48bc89e9a227ab497126a5c8625612caa78528529da3bc16a7c86d21a4d4eb0eb44d6d0eb1ce3bc5acbc9b632d3155c4ec9a81a6539deb584a8e92d65a855cd30d33a46a8b49b61aa2b446bd20d339cb4b0a4d54f0cb04a9724d4899ce9984ec8f05c91e739a213533c4cc9d85b5574d4db08f31c0d2479a276ab227a27a1d639c76ac65c86193f13f25e759350eb1ceb19335b425e58c4fd895b4bc8689a32d65e5694ec39c9d89296d5e44453d0e75c4b2868868a22b482ad6d4cd5316506253f5b4b889faca1ba4c5695ad4f17117153c5293d2f214a53c23c344a54ed690a503b5355ec39cf91674f4c304d9ba196294db0a130c69a761da67a1a3746583b4dd674374678cb28429e6591e1b94ed793ac276738ed1ba1266d93d44d6d1790eb34c18621cd32267383ad873746d839cc333cb5a620a79de11e5e48689e99e4c4eb1a23ba63ce75a4768468b5a6211aa78ed5c4b955ca9))))
(br 186
(k 9 14 0x2ee59c34ce6b3632c9884358b19b196b685aa62759130b8b3a42c9a85ac8f8a166c7fb9a5e53526676866ced1d6b6ab22c6050ab2768509de5dc2ae768f95b4c322616d55ceb54c39c5c85ad9d0ed1de3ad372daac82da33a2b486a629f8c2ad8284888e72b23acb954d9302da768b5a62ab84cd5329439c39cb393155cad0e7056aae7689994aaca6a1353b442c15a186509da9aab230a5849d075aa686a6e0da564868ed08715e3b44d8a55b43b449476ada434eb0ed06d39c22ccf039c6f314db1a27fa7e5d86d873ae23acd68494eb1711d622255d311ce32cbb986778778e926c06d5e499b5a6289a99d44cbb9631725642ae989631792e44cd594d44c4c539c13530d793bc4ccbc9d25683169a9bd3ac58cff2262aebb8678bb8c30bf8e273abe0c3614ef0ad1660ef7351f34413e33aafb9ab8839cb3061a4a614a133a5e535564ed0769fe1da6198b2ee44c32c26458887314eb0d50b1315314354b)
(k 9 15 0xd697218553d3109294a17268a7a1254f55909db4a276a7ada0f74ec6e8494b94342e4ab8a70eb172928d29a29e869579089aae2ce618aba4a9e8b2a9ede8ce96b2b61ce1073ac6d8e730d3d1bd34a30e33d3d55c6f45ad8553c5acdd4c434457c68a7e1ce61c55d79032aae61a7637a6254f0bb93d55c30c6892557c30c53a760c54ed4f694344ab94f2666e8664d129e1a253ded0c34cd535b4a905ad8534a6b54f2da14f2fede8c38c3b7a2a67bb0a1de3746d8ab96b30cc397967455c6887594e29e7b832d575e4375875b53b0619d634c6e8ab9de13b17a698b3075986658dd57c3bc758dd56432c689b69eade18b2da344314b6af2de8374c316d5e5a50b29862764c5b121c9341cb38499ce29463c918c914a53abe047aaeb69a21d692a7a03fcd121c83a7627673ab61d65dc4d83dd855ac4f4d1266ac855d310ff5ac998c28cea66ac8d10a519d3fd2515f0ff4cc4ecd134a1a53ad255b53f1650d1186b69130529867595954cbb03acc36941664689d0c49b64d8c514f3bc68ca7836d3d0eb6749d295e50eb04d93a1ce468ef6b444cbb892ac69e9721aa2ae9ea620614ef4959d56455c374bd8bd9ced88c29de11b6154f062aca36c77af21de9982b55727a374d10a914f3bc0cb274a917a434eb15939d256f54b)))))
(br 156
(br 172
(k 9 17 0x15d21a6995f19516a44c1122ba59a266982cc8d16e21a11a599a65c9ce0869a61a6469727b834c4886158b1424e98631a122ae972778758af93f1ce5a8186af8e719e5a8d50cf0b332ceb22c132284598519de6d8cf3dc126264eb056c8f15d2cce72243ace334c34c08934cb90d311e619de0b72667f82ccd304c9a665a260b334cb90d330c23cc739c614284c33549d1330d3354db1362ac36cbb1661562dcd515d33c618558a795a20e4d8929332ccd339c2beae8db067aba16a33aae9a6c58509861b6868929667585a8c713313216a33aaeb1657cd308f1572d6c5869abe6f45acaea7e3dda50739a60b334cb95ece319d1910c3614d30fa1852ba5c8eb0c730ca10e69ee185574e69a60c334c11e69aba4cd9d62cef244bd09f8eb1165e87382b45ba2620e0de738b32e4d30bd1fe16e5c8a532c9d07f8b92747785c9a605c9ce6749d08b2f49b31c4cc5282541668691a698699a511aae84a85991a6797227a574d50e731c910ab0d33546389e8ad9aa4fc5989f85595b2ccd339c2dc6a94230a0b756caf8a543431cab2ba2ee31c3fc5c9ce59996073abe6584ccaf9965b84d98e5e96a748528c70ad2ba16e6d87585c99e6180b35d49a95a15a9f9ce638a5031c8d89b6755d11b5f4575bd13f18ed29352f426a1d6be95d09d966d28ae8b7b3a4497a699220434b90e2599ce1ce5e85c85b98631cdb0c30891865e9a64e854ccf1d613613531c12663abe598bd39c24c739c60e738c444cf30c24c2dc499d644454cbd13f2b616675859912738888eb30cd32d4ed15d1ee09b2ec4c8c322c22c7b94605084c986cc93f1ee4d98e04db8215a1962ddbd4d4c70c718618626a638b365ca3061a665d8508f709a86196e4c86194263aba3c81266393618e6186a87911a142618458952244c96e16e2ec3fccb07397661abe4e856876913274274c334cdd)
(br 127
(k 9 16 0x4fc46c2ba75875abe5485993a658a795d0659ce30ca90b32d252cb296b2b64d81dc2649139c39cc357cdb0172c5aba5e4619d66786245ac7395d244af0912ec2cec48bdaca1874f55f0b95749f84593f53c33cc393f56ca907d15f5f457d812ba5a8578d88d5af2b395d4d4e30bd26a59936235a9142578a30264bd0c4932ae95e162518579863e85acaf604196578a305995e618f204c95eae8a59864e8af94f03e93aae96e15d2740871e55d21a2cc990a513a5b8d29420f2584aea6a6382f4518ad996ae81f55d07d56c5754f6f45ac32d4f2944ccad8adad653d812a4dd0cb0ca96aae8cf15d1810e75d55b2ca638638bd29e18e2d41f45289d5d55b0ae996b08cf1bad286e8528dd16a5b839c614b733a6045dd7556c1ba5baba16a2f471091594c705686d504b595d33c15e274cb0af2ba678b52357b05fce333c5d85d9b632c22c578873ac2ec33caf2442ec6d93a0bd15b2dc930bd48c5996a04e9969184896612239cb29811812e49b31d5f3a42d4548bf15b14f2bebe9790a957424457dab30cbd1812ba19ebc89a8488b513a4d8b70dd2a49331c2a53b02dca937456c6e8bb82e55b2dcb326a27e132ae95205c8b5122d496613f2cd8157cc739ced)
(br 137
(br 116
(k 8 12 0xdb0db274274c70cb29e55cad8bd2d41ceba831ce70cb4ec67aba0af32d6b0915940632bccb55d971651412f2ce8a78abaf229ea5afa4e95e7398e3c9ce8381a49d37441c9117515e678679d60af276d482cc5fcaf6a4e71b55d0cb036aba7396a6282dc5f45b8cb5dc59ce757410ebb8b717915d0b92dd7739c274c7af27387396a276aeb2a5d42b448acaad85accb0db2fa2dd3b0f92b673a9e08715e9d87c84e90263ce70739726d8ca8b917d2441f25796a5baae6983f89198e18e2eeae8d32d6678116ae98a15e2b4d314129e18a2f55d26c574b38ad9a6598458628dd12f56c931a66385998f12618e63d5b2d4e706286296a7395e5742d55729e658cf0cb19e5d8ae8b529e638569a608d34c638b319e4886e8c70b314a14aab96132c674ca8b934c9d2dd7b)
(k 9 17 0x26615eb594f0af1a6618a990e59421d672ae2dc594a92fa6284e827499374d30b72bcdb05ad5729e6e99615b5ac6d8b533c2dc5d44e98a0aa13a3489134cd50cf17948c2a421cb10a92b42a4a314229434ca795d2bcdd09915633c374604b295d46c3748b0a515d33caf16b09948cd32a4bd1810bd52cae9534d4e30db09904e96e4d4c33742b4cf0cf2e422c498b735441cb98be86189d3e45e46d2ba375572822fe35447a962fa5754f31408b1772cd5d1752fa7c8654b32baad98a2b65b83e55729e274b095d2ea658274cb2f456cd514b2ea5745d55317556ccf2d409d32cbd19e36c09d2cc36af21f2b4854cbb96709b0dead96637a36aba1662f4aeaca21a2bcae99e628575bd133604dd2a4314354cf0bf8ae86755d664baab62b6b28b395b2caa589aaa66296618a15d2649b0b29325485496e15d3145b93a6e98e21a2b64e85e55705f50755d772ca36655d6708953c26436c8f0892dc23cb356cbd0ab9222caad95a08f36c56c4c8b513a598cf3541f25e4aeaae2ea5dcc785eaca1b6aeab62faa798a699ce1965d457454cad94f46c658ab9165e82d55b0b555c2d54f0ab9612d4a79626988d8ae9522bc574d32e45a416aab9692a6126adb2a6941e5bd4357916f2ae56c55d69674116de99d5941775e45e439cb56555714f5a4b2867a96be826473aa62f2ad9415d4236a99232ee146678679962a6ab82845991e2bc2ae4796a20e22ca91961226849939c11a488489ce5baba6285b84c9bd57416e5947d132604a9374eb))
(br 157
(br 105
(k 9 15 0x9a8d21792fa4785e4eb28d0d0c31ceae98a186568ae85693230cd50a716e21c57899186352ae9ba1862cc1367385e4ed3acc51f231a1793150d05e4ed3155d1952342ccad0cb11e5e8d21361792f4eb0629d676b020b116e5394f1da264ae9ba548505851855e4be82f49b18a3a43a4dd5745e4ab874aba578bc85e56b2b6c282bcc29661aa448dd186ae8c28dd5f5a9057a461d2314f907395e598354f91da61b2a4e8748c69850bd5742ba469d26043ad7d18d2ba5f44c9811810e72649b3b45503acc51613e412a579d2136264619da2ab2a5a8479230568a90a7275233bc7389195d2fa748574b715d2d457c575731415a4e70e754c274ae86d8b739d5b2cc13a2cd8514f5f456c2bd85166ae91217943411e6295211a5a9d65c97753cd4a825acadb0a30ad299933a1aa0eb55d7d654434b5817a75aae5acaf8b35f59117d6243149a83ad955f43a585584614628c88dea9ebe89a97d3b58117d1852f5690c50ceb0e504b597a3a5650d506f176316618a9172478bb98a112738739b62c232e518bd3ac15b39cbd2cc2f423c5192a4341d62cc8f1466285aac2768629772c232a5a8758b32e4e957491)
(k 9 17 0x10b176161244f715e30c5cc2ca488585232bcab0f9246619de010e2e573574be8e6838568993e4bb0af2a65581ac9913f29c5ccb715322c478af3ac0da22c8f1530af1734d4768b757461caeafa5950715d5a47c98609d16a4d5792be5a40f207961cb9183326cbaf23421167693516eb9aba19d24424457aba2a5651932e6be9667398a0574c32d430c5c93a2ece715e1992d45c85f4b529429e5f4aeaee55caf3a4354f7199062b3a4685e55b0b555d0d0cc98aae862862862aae5750d2a4314574f72f4eb32c08d2bc2c4574a126cbb0af1765984c97e1763ac5198a0509d62cc8b050a6a162628b32bcc30574bb39c2bccb15d0bb2bcf70c33ac2c25753528c0e7574af1d6598f21662dc1621a43e9764d84349b32c32ca50af0b312a5b9860c3574c52745742ba5d95e15a2cc5b9ce1da19d28d5d3ac0b31f55d32c2dc5accb294a937430c4c82cc6e93257857857b025686198a18a52835430cdd2bc30cc50dd18a528868598f7574b91e43bc578584ae95e5f5a90d506a9f241c5998626d95077a0e2245997215e5282dc5cb12172779ee4e8618bd0f907c8f29a98a26c3025e89d6245b94617d21a574c517a05eaca5f45841dc6f574c509d2bac48768bd0c5574575573bc11e3983c8a648c284c32dc2bac3a6a5d89a8b70c33124d4c528c3541ce4790d2f4af05f54f2f43bcd53dc9103685c89b0911b55d15d274c519d14a052b1a614590a526d410838eb54c5e4e708959454c2e4935043acc51bc314c32f409d655791990caae6ce85c8e75e55d0e75f4ed09929e574dd2a4db))
(br 167
(k 9 14 0x13a2445a8a939cab8548db1bce734c3986739ca923c1a66d93a1f4bd07d0549ee479960db1469f82ba435574fc4fce734c5a8a208727e2baad9b622232c7398e3d8768dd16a0991ba2e4db3dc1352bec09b66382f45f95217a2225498e32c0a93dcbd4d45a90b38ca50ef1ce0ad34c2fa698d518738d770d31ce769121b618a34c5f4b096a739f20c738c7694a0fa34c528a3374c30a91a660c2f45b8d324c18134cb757c6ac17a69aae444c30518b93dc2f4b72223260b923cd39a6ab9b618622c14e629a605491e2f4d31962dd5b09305f4ae91e629a6769ce7585697d03a57d6f47d0bb88730c32c69a162c25b857cbd15f59cdb6ac3542dc3f8bcad6698574bc852afa74a161861865296b38c336698bead630c718698f93123559336d5706d8a913a65830c5bafa57430ca555cdd16915d38c6d85f535374374eb44438c42c2f4f916e698eb06996e6e8488a910d2e45686248597a528f9079142142549ba6db0233664cbd8b4a661a617a315935f4c18e30c51f26188f1a6444628d55a4584be840ad2bb862b0616964c64d3f306ae9562ce0f60fa23c869aab48478c289134c5f4e9224628be8c504798ab49f2d981f4a926a26c5b8c53745a42a4538b718a26c719ba1b338cbb9834fc2f411e6998a2ce55c60d611955a4c33e58739caf)
(br 197
(k 8 15 0x5895e11a508a094a678d33a412208d2bd5d67457457a1a186be82bd5d5945f41425e4be95d15e5199e0a733c6d8c334d5731416e30caf05395f0a355cae95e679112d4234122ae98a1a65a88885bcd327e17934d571115cd5d2a4ed0509860a16a4de8f22a42a4ed374634be828d4b59422d531530fa132b2aba07d55c3361f5575742bc51acade8be94a0cf25eab9532bec084d8896042d8c5494ae8a33dc5f284604bf12318627e46ca305b1f4a709b2945c99e2ba6e827e3d94e21c7b9c654821d5720e10e7b8b70b72e4d30af8a5153604cf18134c33d5d2d410eb7833abe48c15cb72a63dc55c5748738c2fc2fca30a91a671834d5d069aae1469ba4a3b49b09b2ba57cb733c2fa7685f86f142ae82dd5d504db244bd)
(k 9 16 0x6348d10d3141ee2be54c8b18a1166997a548628628bd33c6d0ab8a5aea5e4af9962a65e463d5b2be698d99352fa6296a1ba2d42e6be8978599cead94b062af2a98c6abe5485a8db17a0fa678c52441cd1353327398a488434e69225caea7683a433cc5594314db0bc99163c336de9995f42f462acaab81228698a2945aac20b532e738ba9b616e36662aca19e2cc1e4db1a6c7836cb70cb16e2cce760d5b4940f252833c16eba9ce8689783e9f2ab83a5a515b34d61063c931ce6998954cb515216e10d5e5572822d4b916137a1613e45e5995f409316eadaf20e732e2d55b5d4b796905aae61b66257906daf2a9aae16a694346738739a648ac28698a19e36c4341744c9ce04da1a34b3a1f439cb28b2973764b08b0aae08d33c4d4e71b62dc4cb3a488235d91d95ccb53155d016e48a1a2ccb50739a64087d06996a4685c92a1532d49914a172204c08126ccaa62fe1ceb9aba312605571a5584913146044455d15d15b39d7315d5bc36c4fcc50c52f2234619a6ab86f434d8d5e44dd5d54ca93b5950e91ba33c2ccc302f24d4a333c30caf2f439c618ed3746d0b934c059953434369ce33d2506d5041b4d28b497914b595bd06d5d4c31da14239d5d3141831cc1da4c8b718323cb30b31da575530769666198a1862b65e8314cd97aae8618b73b4d305e85198a928318e31463e8c78a516ea085e9da18a6199e48838c2a667a4a0ad8fa2e4cf57415e67af230c5e4d32f46945fcb98d0ab6ae89295d26ace8574bd5e41ce478c31328689295d15730d7d3141f4739ba0cf5741ce4c8a30871ce478b734c5f4aea36769522221da56c21ced2643b434d5b23cc539c3b4bb0c52dc5747395e1532ccbd15b2fc17d314768b339cab9111422f4c31c615e1ec888b705798a5199e1362965e433c71aaed985e4b713623c73ab627a2f52f0e72cccb2d577)))))))
(br 90
(br 174
(br 117
(k 9 16 0x13d29c4d8c08912cd111112924eca30c0a22ba888ac226413d23d111325e5570c094e5b9a60bc94e888245112844445096e678c09790afa3659857d5738c2cd1106707d1255e4444a11ec44450aae22251829d8b1492851b17915f284a096e6782041f4715e457cb31590b35b4990b72e22a4a132cbd08d08b2645042445793e16e13e8891a13e4c8870b0a7654c9334c2c65b97a748284c30929a64984684989a916ab8ab94946c928a333c7481dccb26423450845846949204a0996604504912dc302b0858d6120460c275572443069f85e4990915853b1794d44ec4c9356050704caae132b08a48a11723024caea65866465d750bb966ada9613aa795309316e9fa4a7398a12a5b44d891a6a16eaf8438af27657c67b3611123c57d5715746c136ab9d20712cc4da0e13b23c48c9b2dc9f04c8b724c5785ca221162a4cb30c494314b71255ccc0827ce94ec4944c828c9b3a42364f9665e85e83e93e06b27c619665785188913216e4d8b315b23c264a932c12ac084a8b19362cc7d0d32e5115dc6643a4ab8abada498b69572f45d4698af9d2c08598e94ec1812cd3517234d1154cc9)
(k 9 16 0x892dc2dd571732ae091604b98b685092261847d632e507050a0e30ca3048b025b99e0a92e4ac8c095908914e10e5992269a2211313b56ccb27e2165982acc51412dd070c72fc16e89815457859859a2248aee1123029faae048b0a254c0a7e5ba7611121c4ecab1265c9a674809f2dd1104989fae6166889362dcc717e3142dc5dc89166659d209346ccf3fc2c613b22cd32e44ecb73dc126748bd0e95243fc678c332c244a48e91aa32caf1770cb292918bb98b1bd1755dc91986ac89195e0579aa32d230af0af30e91986a7832d2344d5738c2f4564659d20c196eb0857a4a1a6889a217a6a8c30b91565c4579a632e4d86997212634cc714b1a64894b2e42e5771223fc2ed3b314e90d31862ee7fa4a069ac65d4b91863fd1101263c91a564b9354b3076b262dc4884daae354196b1ac20ab44474858c9932c2649996e5d42ccc53fc0fa244c504891a698b709996e5b4598d3355130c53147911a749112cc688d51750c098ab19962a42cc889a65cab61a2314314578ff3a4166166629fe2dd2502ccd13fd110b70b72bcd5068a221a62b231c3fcc52cce9057d113447b0b30b357cd52e53f016688ac611a24434d63354b90ba996122929860a11aaba96144ccf0cf1a23145f4d313632c30665cc496615b26c599961662dc659760ab584d11aa9d85496d135054adaa098a2da5e85844c98a9d98630e1aa4984ed7d1bc5f481149074a92af84e9974ec9e96e2a69a84989b13b5f55b04ec5531433c4c96130a488b184a98a5c8bd17517522cc33b51341ce7))
(br 192
(br 116
(k 8 13 0x8395f09f09315e9e89509b2f4b73ac1d61b57d05854b0f915a1b5495f41b4ed39cc517e0a522c738b1995524a79165b84595e296296ac8a7ae2468af96115952d0d08b1320b796e75a9216657a7a11a292d593d15927a27aa4ac65e9960bd42c2e419cab8e7234859967184cd5927e30aa493d14f2c22fa48c98a922629e9592dc2b24d84fc9b3fc98abe2fa086a7e4dab22be2f53127a388a48b8856a929898a63856475a7e0eb5654f161057d0d58439ced6141b57d4ec072c2861cb58dabe81623246d0e22457d6f42cc8d13b3b54905ac56d755257d11a29ec6a622a627c1d4558991ce5c839d610da55d3b17b2e6312b78caace58cb8a6229255caf4f4d3)
(k 9 15 0x15726488a761a6599220b34449b14a2c62b4979721a6628698b725e648a49751352e5071fe1112e47f98e2ea1924f4a994b1135252f057cff324528659722bd610659752c264848ccb44c152568cb2e457aae49415e3fc4f49f94b4bc8f16d24a5185253129615e9293207144c92aae1fe1f42647b88b294cb2f4e31f21490b199eb6b1213532d7502dd0d2f265ac20934bc524234932dc26424c1c4b10b68f21c4b71f457ca58b72b616e9da1a6598a15228c2444bca12dced02c96e29e234cb09149432d111631164c8658659fe14232c5889215c398e25e82ae152b19965e92538c0ee0e25e83894e0e217a4c93d32c2fc65aeaab85b8ed11a2656108d19e9285ea0e2b24d4166aca7e1222f459a7a888438488bd4455334c2ea5dc9b15b2ae13e2f55f13d2daa9a0e30e3b4be9b115e2da4c84d83698a3b5754bc5f45e8991495d49e9961522cc4a8a594f09f1534d455cb74f416632d3d2a47d13d1b40fa4d97a888a48838cb07d095316d296e34c62d7b4f43685b9da06d5f4c50c55b561324eb0ad24a44426c4c95341c1da4c92515a5845b91131c44c0a144c489da838a5a4a444cf14b16341c3ac41c75ac64c458d1355c929962ae26a838584a494f24c5844cafa5d42b4ab9614d4cb04d8eb524a796e0da29e5b8ab9612ea659a67c82a6655491574c5751da07141c41d610d6af2584ba95a6f53509fac22ae9a86cce2a962dcb09352a6ba84d4eb27e2e2a7a4a868166888cb5d49284bc89aeaa4897ac638232aa4aae4ec32c92a9e1633ad615f42a6838838f92ec5495a19e658c496e20e32c714eb1a63887c89891a4caae2c664c8395b5841d6a7a4a0cf524ad89a8eb54d7507118911a2c6b08758e25b82dceb4942dc991311222bc24ca92b43ac4c9da25e2dcff4fd6d314e7))
(k 9 15 0xca83147d3ac315315245255912f524e7199324698bf9a23e427e649c6b6856d492ae18a738c284c98a324659d24e898898a7e58cb08abab6868748698c310d4d557048a8218a1a675a7e2e4ac9ce1ce508a0a3e2b2889da161195222aca7e989954bcad9d631c65827cad38c18a759da179564e752458c5b4e723e52439ca49daa08654b5a920e744d5b1fe2923b56d1494c428434d1119627e7390b16d35559058d8d3a46a8699daa08c223e3ac1a6309351833ace71495b55364c3a434c1466794232d130ab911061524cf30c5f4c6a621967f8f91ee1bd135654ac9311355b5570b70b6aa66985099ea48768c94442c25cd0d2da30c18a4ea9213aa099675ade2c2196a085854139c52439c509da38cc30659c639c1ce869d21865249a9da22232c739feac85cccf1d21d2a48ab996292284e344c2b6186ab9ce1c6658cf0ad34c434d514107395a1963ea9274a622923241574bc930b714956c2dd5739c39d5317d2c255ccb3142623154157c504a484e8ed1495b4c91964d8a98c5865a1aab83b9531ce2ae6598a122264ed4d4eb2ec44c18e5dcff3a42b2639da1927585dc6cccb44cb19a90ed15b30a73874a6630abc8eb56407738cd52fa98abe1da1a24db120c35dc8986584eb7a434eb10d2e432c1021b5991492fa56865ae26a4bc97118331ed899636297a1a73a623442e44bc0de2b4409ce658cf4c4f90665315f4e90b93b4c50315631a34c57d1d61ce9289895a0b94340c32b5312b219e3ac68d31113344bc8fa2e4e732c32c86830ccb2ae0c25c95a718ed4d54b)))
(br 84
(br 180
(br 110
(k 7 10 0x9886f58532a4f51b14b52cae95313155c29d3b28d9d15d0b5b3aab93d05d52ca79960ba1951135ac22c37abacea768385ad5b15d52c9e8b596d53c32c5d8af0cb2623fca7065a763fc529a29789e8a595d3fc3fd3f0cb53d1b0a3126ae9d62bca996313d44d0762465427e52cff6043fd6d0a71669d8b691f53c0e321d5718d5ac32d4f4c4ad)
(br 104
(k 8 11 0xb196d1f58916d49458c55d3b07b0eaa795a2762aca598619e5995a1662962ccad5f4186568ad9b6ab8b318631a568de0debe8ae8c4ada2b4db41d0715aa093b6542b4b90fade90d2ba3a85c89eb1e3fc8d12f31222636d575b4cb16d444e702b50d49448c2b46d95e11e2bc2bc712955714a624b68c71f4294918929fe4684f89191a5699615a15b2967fa5e7387f81f5bd2da2954f444e30618224d34ec52aae1b117d2da315890bb18656a7683815e62a9e9289d96d444ef)
(br 100
(k 7 10 0x3dc53d1b0f732c30caea0e10730c54c87444929b613b3bc22277a6230cd307d18646c9283fd2f24a5e85e8c32b453c30d4b125294cb0b6a9e3fc2f43ea62889c630e13f21ca7a3634665a7627aaf93b32d5d09d996a781f47130d5717709d30c30d3d27e186a9a0e33a27e3e83eada2a652cc30af18b55d4f44429411ea595e2ee6288f2742f56d09f0ee3e89798a2dacaaae2ee15d2a6bbada438bb99513f5b507494eb)
(k 9 17 0x14f5f49e82ae9e9b62c636ccf2b45acab8cf1072ae739896344ec838ab892ac65b4126568cb04394a92a9e7b843a620af55cc390730c594ff12504993141c312989964445b5253bc7c9a61362ba7f99e1790fa5047d14615e22ca362d2533c2ba67a220db28cd326c1dcb906d9790fa4d81bcdb2e42e4c341c36c53d312fc2bc4fd112365381c5790a711634c7bb6e14eaf89d93109350424d7941ccb3ac1a636c2c6ab8ff30cad12f2e634cb18c332c58c2e44cca0a62698ae95330c2a658d410b919626d5d36d0739c29c478bc95729e2822ee5b5572f212f29649ac66185dd5731ab595a2be58c262a7ad62ba52cb18d7a9eab8988c32c6569960fa2c634aa796d2bac499d05cac630cad46c62c1a453c7d2bc3ac910a0963296de9860da5289f9fe033b5e2c98b2e453c53da518e2f2aeada92809f53cc34cc2ce6194f2c6a586f54f4c51138cbd0c324a0c31b51116d03c9865045b53136d070c332c494a50db0a79b6be99d0a095736c2b54f0db32c69ada7c82e8388ee29c17a36d6d141276aea0e19e41d5717704e9264790749412692886aae41c55c538a9a0e5e9460ba978a58a594f1dc2ba29d3b08b30c67aae1868384bd5717a30c9d32ceb04fcad2765385694b30c6cc8697d2daa785389895a4795d09d95a15a15ab6a820632265694e2966185e54b19d504b699697853c61afa5b5111412f23129995d16d694694aeb2a0db4ec5754127ece86195d5f456c9f9535cd0739cc5))))
(br 136
(k 8 17 0x324c315317a0c941cc3056cbd23cd34ec53cb904894213ede8a116637a54c6f49f26c7d04a8aa19d6f448c9b26a3eb2a091936579635b4c909d09d2b6bb830c7d2c6838bd32c32cb90bd34c2ee658bf0ca8fa50821c9f0a10fabb8ab9861425397a679d610e27c2ccc31d623613e30d4f1fe14946ceb0af2e452430d4f1493ad871a61d630c21c61aee56d632f4e31ce03e8c32bc69a7653c1fe14e26cb94fcb685ca0e0c31f4b699e0b958d5b07fab6599ce3162dab38b315b1fe3126553d1955b47d38cd10389671669e846a920b32ce9e94b2921c63126d89e99e1ce2ee9eb0227ab3873a6618e4f5532965c89e9495b56309fb0a246614c353c15326cbb9a610e2dc5f8919a6618b916d17268a763361b61b65c84899ef28336cb98936c36d9d0bbb0a674cf6f426c336cb9772f64ab2a30a7944a8cf38219eceb022b638c538bf13630a2fc8f34c29c4d88f1422cd6d3aced)
(br 146
(k 7 13 0x27e7f97a3125c826a5dcff0cf1225b4c32f407b1f4bd15732cb90ceada649c60c597a3154f3bc28462433d572f21b633d653142f4cb0db15e19e2f25eaae18a6583125e99e36c65aca3e85e8b727e52d8952c9f8933149a99e24669850841c1b4871a4c50c51f44f9b6c08718c505dc9ab022ee2c62bd376245b97a6792219d31230669ccdb025e4bd5b436c1f4ab8678db604604a10a3314314cb2f4b902bc595991f454c55d4b5e5bd324eb)
(br 141
(k 8 16 0x58cb90d117a2923025dc9911a0a327e3eaca19e2fc5989f96e17e4c8b794b14b56ca79961633dcc38b18b32dd49624dd3fc3446486189f19d3025b44899e5e85e977099374af06db125c9c61412aeb6831267985166b697747c4f433d4b0284cf5049e9810bb99ea597a1a6b995744ca78315811ba1ba30cbd3fc3026d86058933cb93b405d284bd0a132c1421f4bd15f32c9b1811365c8ce8af9366483e8a333c7f97a2dc284db0674712f4ab986292284cb04fb0254cca9923125cb461fe54c3fca98c368cc501363e8a0b3a678ce94213e7197a1954fcc914130c2f4cb0cf28262aee0ed26c14e3e97a1366284daee4c8a486542dcb32c67f9772be17e6db122ca32aa48a4ada4c953374eb)
(k 9 15 0x1410cf2926187186299d374ff17208d0b1b2ec49773753b1230bd172448af0b688b48cc319e15e6e82e5230459ce274dd44c2ee2f5230f713b1bc932be12634ce707d08b2f42f49d1723249f09d30c524578649ee679d62461a648d3b13b374112698769b61ce6ea260ed5dcc319e1922ee5f8648bf30c2845f97a17e2f4d30bf14e3b4cf05097a1bd3247d32c4dc6046747d1241f48696d264dd3ac1ec624891d621a1a9725baae18a1a65e84586784cac6688a098a7387394908f957292c484584597eceada7682ec598769861965e9ce624ce9ce28c1f4a98a32f426cb1b02a994119d13a619da6d8619920c367c768b69793bc7b9a21323145d84c9966ea76099344628ce97918a7781ce5d85b99624cdd1de9d95e0db0d14ec76b125c8284bf16e33c36cbb18618933ce70b19b62c6658624ed33c33cd32f44d43785cc5c95b4ec4d553282738cf1a66283423b49a9ce55c67d3b6243b49913b29232cdb3442746758913213633c578b713d32ce73751309f82f265b025b43e97a1b64d4bb98a0fa2a64d44dada6c45dd81324711811bcca8c50bd26c9a9b617a4d4cb13b32a27ec18a32a66e8c096d1531f4274c33241bd39c6d98a32c6ec9b89d2f44fcc91759d04d8ed30232a4e8448fa1466042749b26a6283e9572c64ecc09726d84fc9a98a6982dc18a37ac60a34ed7d2f457c931794d4cb18104696e3e89311632c2ec314a317e1ce6584e87d2dc493758903e832c7d3745cc9d8e72f632cc56540fa5e86e99627e6283748b2c67683e992c081f4bd18a302524ce9922924fcc5873953314dd5b4993ad07)))))
(br 174
(br 72
(br 104
(k 7 10 0x61aae31c9d89aa0e24a4795e1662242ac61a0e5b9ce0b32dc1125b89a84aab2839ce698579aa1761a6598a30698b33b4b7236354db10b0af4942da578d355c34ce729271852448d591752da83883aee618ba97209195e62a9e0b49862dc2dc83a46578d34ecef)
(br 106
(k 7 10 0x58cb713b314858cf0578952e461444a766983151331c09d36cbb1b62f4d318a5c858cb90449a62753b2dc63833d130b74eca795e7385597b2da6789f9a6a595729e27eb6a46578579460af2349b976186859c611121c5dcc34f49fab22aea789185e84793a448a74ec4fc1ed770bb98624d0707b53c29d1f4ec9f8bba9e52d232bc1126181ec5dd2353caf28c33a2224796d23e13741ca130c3a54f31cef)
(k 9 15 0x888a10b09412dc26cc0b124d4db18611126a6d83d99e0cf57d1b2ec4447398e35a624bba0e24cc70c739c5f84e96633c3b40ae7582e99e3e89d1fc19e4a82293a13a639362762bc2646a47d12a758a798e7785791a09509539d3f15316e234eb19e08d39c4a966699d202dd3f2364d87d09fa4a2c6888a49411868d94275814675a7e1428d9762bc2bc618b70bb41ce70a111155c4c8478b38b311e52d112bc33c186bb9d68d88d97615e1427790b31c42ca338c1661f4b69350d194226d893ac26a3bd8713a5d85084e97615e3acb709d8eb674a355c3ac2ed0717e4c8508758fe1722fc5996e8d85d854c41c9b284599d60b19123e87b2bc5b4284ef13615e5f986889b61722b2174132ac9de16e2cceb41c33c2cceb0e32642cc3a24d889966388993b51b09b09b3bc17d564ef23c598c58b338d25047047a0e22421c23d5717e2253b0aba76579de2b25c8b315938c1dabb8599531365dc9ab1675a226997a14f34c58455cd341c584619410711cca35946f1361364c93517f585070a32c2504a7a361261492ae918932821363196e04d97a9291b0cbb4e34ab2aae5199e29e10236d1b0db24aab8b093541cd33ac1762844fca313e8387594127e2ccb70a32ae678c71131d6699da0519da9d8c713f3fc2ca9d854d3b1b42ca9da7e2ccdb01a4a98de594db3ac41c758b32dc44c0de8995e15e2cc594a33fc28c1acaf16326ceb33ce90bb1a505b1a758cc188d584276b093a758b314927652c2cc4d97f0b92bc2ccb70b315e46a7e17f2ec578da0c72cc5d8b956c2e4cf3a417f2cc2dcb98d30b72cc60c934fc2dd4f0b323c2dd353ac0532cc5ba7e7fa4a1021865b89326a5bac64d8cea7633abb89dac216ead9572a62caa0859a6a758a08aba6a6984fc4fcb2932758ce9611953a53b2ed0739cc5)))
(br 92
(k 8 14 0x444174c51111f4c93ac16e4587f2644f9d641c1bcb33a46cc0f4bd2e2254e71da05b8d66488d18a16e1de41c3bc5b9d6648c53a413f3acc539c21c498379921ce5e892877a2241cc30e92dcd31da188658d303587d324699d63b420e758444db1960db196759d27786d8eb0b21f41f4cb2dc2f4228a98453a4349a6034a4a584eb1d262862e486586596e1d61ec36c6596e7481ece916e7387584a8eb1ce749a61b61772dc36d3b3a43a466d3b3bc3a4d30eb13b1d67499607b3a4658d339d850db1de32c1de649361925b912308494838ef3141dee08c536c1ec31c5989f8b336c39d0726c36c7f0cb2dc41cd30739262dcc50b313e469d23c86986285ecc958434c34ca997755d253ac1d6b084d875907314314ac99634d2539c27632473ac20c3584cb3bd69)
(br 172
(k 7 13 0x75ad265816675ad2698d52f40951a1264d50d247c5e9a6448a130c284eb3bc20e125224cb5a44c8699aa738694bb18e33a309993a43a4ce9da13f2dc7687693634c2e66a8db1a66182ea6189f0951965d8bf3bc698248bf1764d8658184cb26cb73acc910b16e33233244cc70eb34c6647597674839c6196e42c1d6cc9a62349904d89d96e5d85998e16e5f8758b734c2644683c9361326998688839d13354dd)
(br 202
(k 8 13 0x9b15e3d9d21a60552643e94f2bc2dc6587b30cef0674190c230cb71de5a4810f64ec7d32c4a8a113e54c142659862a9d609da2613b44cb313b3fce91070349661e4e91324fce70690bb132248408691ce0c834ad22d22d2408991f4eb3144ec618eb3b42dc39cc50e734c1773bd230af062aee3eb7a33ab487481851f285851669d84ec5995eb18169614af1ec91a9e091aee34cb4a76619aa2a60cb1b660c918e72bd4f0b318936c26d0739c85826ce72dc2bccb2ec26c12a6a8992dcf7015e5daae12a5b9d269a760f220e354658d23244c9860810639925ba221ce0c24f45796e748185a52640c24c91a23632cc507d0c2c49fe03e98ace816e40864892d2ac203e9025b8d344441c1851128436c1f4b70bb8408f65b88d17e34c6113e7486287d0b7124cc8618a7184993acdd)
(k 9 14 0x9d9de26c8586187b8579de6253b2266a84d98909941c6a84d8624ff2dd110889361894ecb7584dd01fece8f26e98a24a3bc7584d8e49b6748918739d630c7f99627623641c7124a6986590709b20e08d3fcb33a4778b49b10921b6749d6628778d33b40ed0b330d7b3128886c4b89363ac2bcff312749ba0c51ba6154f0bb9869d9aa09b32c3325d96e0cb20444c1a4af3a4204739d66282cce71ba638444dd30c31c7386e86e90b18a3bc79079284af13b30cd50249de0793bc6da220ef44417688a767482c82ec4916e16e2ca22758759712841e5493247d6f436c6e8d50b317e2f444cd53a432c3ac9d8dd1751b4e93143a46a8991666584ca0e0b334c5accb2f40d32bcdd18e7485996b355b10d509939c3fce93125f4b58811fe54db1374c50642bc36c9b18642c1b67593230c4f9ba6591f15e4ece90e924a41c4c9ce628ed0ff09298a73818a74907784db1071d66597a0c544c619aa2481b4c51fe06f0bb1b4c53a439cc30d30ff31c11aaf8d32bc1ce898ff3145d8659866e8f20dd4ec2765d95e176618839251d232ceb0c91ba112649d23bc6e8628d539caf0c508398a748749ba1ce2dcd51da898778d51ba39cc30448e9136648648e932c2fe65ce71926282ec490c93a4dd3adb10928eb204748619321de15e748a995f276276bb9d664844ce93740bb225131866ab322a83253b1fe1962768389939c2bc314ff3a41763489905b0de4085b84909d91261953142649d62763fc24c518bb3a42fe7496e1773ac6193b0e72d65dc9db4a42d610af0538b33acc52162dc990d8932c49ba0af4ecd51f5a9)))))
(k 9 13 0x478cb0929967583892536c41c2f49d9a632c739721022e429e9291113132cd313b282196a78bb92f2b653d253acc509294f14f30c27ac1aee75832d613dc32c4f507222699920c9654889ba17a759961892f4db192354504a9873a9e374c50db0dd1ce538a094f494d30aba760c55f4c6a9e4f453d333bc3bc758579aa1926986a8e731c26c324d32b426c858d337408f3e4d32163bcb91859306a89898e778dd01226aa767b853d3131a6195aab8634d55ac30d111969d9de1866e9a618634c53c9d98a24a648838c92f43246ea221794ec4c54f2be3142f54132ceb5bc4c4ac8c30bd24a186838ad0ef32cd30dd13b2ae6285793b15730cef2166d84889888d3dcd50314ad196354aca762e405995aad98a7f9ce10724a6d8dd0889de27a929922765049299675976064abe6d839cf732c23453c9b37411130cdd04da4a4bc32d112f4494c93ac1ce469aa55cc34bc6f49114f4443e48f172738cb0e70e749414eba8c3073aee92996758d5111374c505ea4a2ae4454f02bd253245e8ab98619717a929b62ae629d60af30aa79aa186186888c28c29862665e575355313bd4b)))))))))
(br 141
(br 114
(br 127
(br 161
(k 8 13 0x1ba2ca524fb07d2f46bccd05e96e17223c162af84697a5399a758ab0bd0a75cc334eb0769413346896e598479112ca3522f417ad489b59499a225bc5bd6515f47d7d19a3b857d691694442be3facab38e2bead22cc758c11590cd0feb29672f459c558bb8a32d2a5a221675a49315f2968f94e0c15945d4a496557cb730c624b286e96930c59815a53b265c8594f73040935944447b29ca38758ee668618c6a9e6556736c2beb48b78cd5d416552ca7033b26b9853abed38af93f2ea0a35cd6f1565b8444a495616eb98635af27e5a55f65c29ecd84994952c2824989b16f2cd731651165e9ee23e1865959b16128a564b19695cc30c3b86197a17a51a9633652d7505947f2cc5387b05e94e7589c94b26d5f06d1751fcab5dccf)
(br 175
(k 9 15 0x7d97952c19abb95b50444cb496353c14e598c71f69f85f8bb53cc48ed33c6689f96e19a5881c59b162638d899931ac28d48cd57431d75504694a097d584acae61f65cc6055d18633630ced312ce8614d4a820c1634b4a963026a55b0fb15d6a45ca7e17929ead99ab292631a0632cc2dc9b5dc46831c19a5999e2ed770cd234370a5b0e19aae94f5945643ac5b8c708d16e5daee0b729d651442dc678db1731761766d94e2fd6f0dd14b5f42d4999796346055d625110538d396531cc32d219a0cf5746e9651b1615a902d55d30c6685dae6bba8258c2d261d4b2c61a730d5d53c2fc6d8b351d1f0d5aba1762ba61848aca0c326cc70c35a54b0bba96ac85748d162a38bb9612ca5a423416e59db133abb98906c5736a42ed675955d4fc16524d7d2660ee594c31592cace8b30d49676ac6adcd159674b2aba9c97a30230c61c5bb12594302c49656947442dd992b26a44882dcc3724245b1302c28598bf1a919a0dd1863f96ed886786e99d34219ec296ebd86e8b71367584d8b28c32dcc757549)
(br 189
(k 9 17 0xad88fa8a53c9f88fa824cc58d732825946e9261cc59447cb2a826755d11f0ad24ccd13f4445741c440aca9c8595392f5d903c8678dd166688b297aae82cc3e9222946883c95a66981524182a2941066a3e0992cd5d5242e68faca07b30c5183e8992cd110b2a7e302a48b2aba2ca9c97adf85e897893186a78b0a7e564b288fa820fa09514a6884c8f26e8cd17a1324ea92d285cc7b09f8f65189c8a0959187282a799a30eae8aca7e498a4853c930932fd1130d8b049a825645056129215a305651861472ee888678598cf5051f147604b2851d332f430c116244d12dc3a49d08931230cbd5255d13f16527e638adb4e27e5b85585597abb862cbd61d3902ccdd2fc7326c17a758338a714559ca498611130cd10459ee0dd22ca708b51c24c5995d14530d672fc0dd574d11592ca28aae9822f42baa48ad94f2b2889865b862c5ea722721da674bca8a51d810bd5bc16ec0a92126674b297317a16ea4aba678608b09651f41815149fb1a4e4a48a7ac21862c253acada8c0860939594a48ae98d584dd1792ca0c1514a3aba19e30c44a922ca574bf674cd234574675450539d65e8a48a4b022f4348a494a23ea297e11f22224cb717e166ae9a215608b2cc5186e9265b87594e2ce1d613a598a32dc528bd2fccd05eace2ee2ce5e8ee139444b7187524539860a39265cc888aea3ed08a38a3aba504a28a2ae633a9faea07d15abaaca2e62dc2c65b8fa47c4fcb796651d490b7a9212630d4f27e51d8b33ca9)
(k 9 14 0x222604b2833abb9a95745754f05aae6595614fc4fcb2ab215d44456d651812b24bc2ad772fa594bd4e425e408a912630c2a45c98b5942eec09329e847d7508f98658d6111f63d410dd03c94a618184a5161254d10c31ba4c8528cd504136375332c21325191a19a2f46eacaa48a48b29111771f63b85e87711c27a5d4a28eeb39861812f42cc5188f3342ca3785388e619d60ab0b317237aca1262e45e94e19aa08379866d89f8238b351c51c2cd631bc24cab1490b34fd7305699a186be85a8ed2cc458ee29e2ca9f94e2c67b83b8cd90e2e653ade6782cc504979261635041265389b166b296b16d8709b282b296709facaae8ceab64986324cad94917757456d410ae92229d65145292b5966099524a28575654fca35cc0c7505651670c35945cc60926a2830d65182604594bd53cfb12f11a12631c608a3594888bd02f89b1f4478b78c72cd492acb765c18752c47d4f27e53853b2e1762ba47cc30a596904cb4abe9865e8a597333d770b317e32e6790e059a9233d6b2e609333d4b3dc149344bb1ba36c136bb9862fc2fa59cc30b333c5f8ee166292282b994f33c0d2504db61cb390e0bd2c6a799e345492662fa6053915d504604aea7a0cf5a54b3dc53c3265f5111266045eaba2fa2eea595d5a42d2ae93d59c122a58a7851a966daca539521862922b661d5d524d12cc9f8889493ac52447cc329431a4f4a50911a2598a49d65f8bd14f2ca4fcc10b797e17e498a48912acb999e0ae1520fa5e8c0982758588a928c32ad29b12ba162c08d15243ac5747d26453c9f941634dd2dd89))))
(br 123
(k 9 15 0x15d0f9060a3e5baee0a79265bad614618f5ad732c62cc2cd7714b50ccf15717b32d470b79615f4305bd1b530ac48312beb1e9c862462561382be8b4b2e5ed810a916e624584dd0992c20b75852f0bd3029cafad288f8695610cb4e57d6542dcb7833d4352cc0b1a528568b08ad6345045858d2f4634558569b6b485b8a9182b2859cc116eae86d82b4db4644d8c095d2dc7ca8a2ca2ca5686db1a1b6ae8ae85eace558b28bd0db57459cbda7a5489b2861f2294594ad1412ca5e8b2a7a5744f4c12dd6305694a0db2a6355692eea18b295d286608a19661564d85996eac9722ae4cc2ba5d5332ac594b5859a925740935ad7355c12633d7330e2ad6316353cb704e8b91022956115229e60b4a0bf5245ad450b1956a797703742cc9b2fc930bf14f24cb70bf2ad4705056329259817c931492ccb74bc29e5cc930930ab5e5631492b22d6a29412cccf5ec29258cbbafa177634ceab22ee5845659d0891526789984cc8d2fcc15742442cc4e97e29c59849b3a4885f9122e45d07b0cb5dcad0a795633c24cb714e60a8a25e136224cf044891514f914129447d775d519029e4987b36ca715323c53cb728e1021ec47c9b0b723d771410ad136a799ea199a14658c5e45f89b5cca1824c2fccf6ccac82cc9317933d8f17350d53026d432e667aee1822f4638cf05b0de65a5e1822f6658c7065a866783d97ea381f25188f2e431c53cbd29c152bf96f2ccdb15d2c6564b7849861c932c6a796f604b9830ea7926b289784bd8716c5faae28e5bc5f8ae8bf33c61c595411f6978a185c8fa37424c3f9c629c7d8bf53cbd097850d772c6a794716363cc18de2c6b78c1ae62fccb2dceb)
(br 103
(br 137
(k 8 12 0x26c49a3217a6982ad7711e24c548ce054996bc8bc98e3b88c8a90a4af23a4d321c34c30433565222bc94e1692ccc58a4af215d5dc7caea193574668ac96f3025e8be8b519b575490b51622a466af26983b59d0ed2fabc8ce97951432c5e9495742d65bca328a17e2d55d16b15d2d49362c604b48c0a8a17762c62d110cd6755d2cd1951c5e467ca71655dc2d65e476b025bc32d750bcb02b485387599a5f55d51d5f0b48b4b02a385bd7521d692a59b054a8e558a4ae6cb85996931c5245dca962424c59af61691455d4a93165cc53d7b29c594a48a757d2f)
(k 9 17 0x2b24bc58d5f05e543152aba8a2ee29c3f81c43e9792a4a1aae2ca638584c497960429c6388b286a581fd7d4e42dc4395252a9e0468d5565470bd2f634c97aee2ee514a39522b2a1831d7728eaf8c59450bd5dd3f17b0c757c28c568a734c2f4518932ca29d430b1152bca9e0ad0ad57c7d15f0a3464574a29652a58b15f23c2a4afaf215a316539a61da6c45dd7950d573340a395767d450a3a321652a68f86051951cab8b751455cd32be43855d451575945ccb2a82c599a19ab181fc1a57d0a096ec694a1463345b8449a6568c10610c108cb1a5699a574910a314a55c53855ccd1a628c872a54f36c17ec785f8fe5bc54cb294e1a6638548479a618ecbb361c6186cd95328634d7717d186be981054b0276a8a5bc1a63b46187d514cd0a90bf335530c33362c65f8a29a6a78254a28a966c5e5772a6ae830c316539da548c48d30a96955d15326c1dabb8bbaba5ba7a16e5bc2f4d3053952b984d99aa1aae31e16523c5a8748955dc63c9b11129cd309b0c59465746994eb98282c79a616a518a72fc2fc62c698a329d9b4fc16a5f830cbf2a416a5196e14a2ee2dca916d2f0e31463165e45f8931462f2a995205ecbf62c3e9c65e44996e2eaa1828c9b1623165a82d4aeb165f8548cd29c7485a8b1136bc9a6a38ce97d1750888e697aa7afa9c8c697735258d6f0b507d2f414e2a5bb2c648aba17d4e42d45385397aaeab2031d6353ca517a2ba3b41bc575772dca914f2c41a6a795d2f253b0209b4445e8479261363e84791215723cbf1111262ae4785ea861a624d7929ccd57ceb))
(br 99
(k 8 14 0x18651c2ae978fb17b594bd9772e624d3f0c3a5eab8ae8c3a5e3ed473ac4bd811114e4a51ba35e126c38c3986758ab0bd3ec186d78ab36d4f0a79f658d1f2dc26c47ca48db30c2e5590a496530c3746946057d038b02c694a7186058507f374609b614a4d8c682dcdb304b953c1ba6d99a09353c5985b9723ecbc89f9473b42cc2e438a9e26c5cca79492825b859859ab2a3aba09914aba95d0b1b025657d09326d390810ed26c488b10930931665b972669d6af81326e84ca9e304599860e329e6194a2ba9fa8a53c59cc12c62ce4fce31812ccb90e30b32e424c5d4a51e4cd0dd14a14f36cb3afe2fc97a262e6604a48498a4a5e5984989953c5dc97b3a13232c4a89b5e4eb0a516e292a38529562ba52ca798629e5e9f68c8598ae829cdb08f09d2ccb71269f84e8930b9157274db17a2c54f3ac3ac9b043a8e165374ab44c2ce54cb591308711f275452ee57cdd07714e23ceb30cd3)
(k 9 17 0x17d1aa5ec2ce05b64d4f1663e4b90b3a960dd52d431452a45755f30c584634ae8b395d515192be669b62f619a44c59430d9d5142caa78a7b0244d5f0af9a553d89113464e34bc51c59ca78274dd30cdb093334d31d616618d196a794a2be53cab9862ee3754506b0a91612fa6682a4e330c7d0378ee5c88f1af15723ccb19d14f32c38d8b0cd0a0aee55ccb23d5f1632be56cb78505632bec39667587594929e18230c304eb24c2a4a79812f4fb0354ac8b65c83555936c334bb86a977564d30b29b65ac2e4d353c07f1527189b17207b36ca72f436cb30a328624c5388f15d1b624cb33045cc24cb990e28a1835cd5d2ea4e8b995d2cc2cc5383e8a726d5f33429224c950771265c8af89323c2be62c9308d13a2c51129c1322ba4ea222caa48488399325e966699d69f861861ac636c3541a764d7336c3049b0bb9f661a8a2ae6585c8619ba2ee599a68f96e1c62d636d450acb161c647b062ccb72ae1ba2666d85b97ac78c58479b62cc2dc7b0b729d5f18b05baba1a6539b6439d60613accd0b728a0b296ea09d61c6ab8a7054d873ac2dc75ac65145bc2a4a29c6ab9861452dccb1453ed2f01266d8b2ab29f97230c668c4ac6b384ccdb049ad67185b829d5f1a53023165496e718e90bd0a9594c09f69785ac999b625e2d2af9c6b3a9e0db2d26195314614ab18bd9530c336d4502dd3f0dd30cdb34d1f16906e94a5f5a50beac21b6b4b0257415d464b916e34c4dab227a26c38c6daba6054506d9a61ba34c6db161b6574b344c1aa24c5f4a538ccd0388f614630e598e318b29e564b0b4a5b85747c9750f9584a096e316604584a096e36cbd0b70b7604b134c5f43ecb70872f45f4b111117a5986958b1ec29cdb57ceb51cbf)))))
(br 156
(br 131
(k 9 19 0x12617723cbd63c19ab78bb8bd24a2644f4b519aa98bbace2663355923c59caf63cab1672b65b85dd6f30c2b4668c30cd674122ce9652f430c5b8cd17ac6abe057aeea195b2a657c2eea28c30af9862fcff0c315f3fc63d4524c3fc31d5f1865bb0e2b607faeea2ad261463cb1afa31ea9a662262caa28ff5042ca32c6182a47d2ce57cc73fc11a7f8a914266aba6e850456cac8bd5dca9866abe638ac95f0cd1452a4f530c57c57d530a91593045a8c0ac609b16ccd2f42f4a285999ab999e2be0b72beb385c8f5102bc8c52d4314a305aabe5d8468bd0c3136ae8c53041fe2048d16e66996768498a985e89357ca716217a578b78b9aee63caf96e0933b457c5baba6082dd5d31417a7f9532be5f83d55f17e618528af8af9ea6185cc2a55f3d4b70ff15d14eaf85b97e17e50cc32f4cd0bf1633125ecad9fe30666c2a4b75dc3fc9307f0bf21d530a917e618668458669022f4c51521733155d0acaba5084087698e1022a64599a2a4aeaf21da2e6ae8314875e4ac966af996159162b782baacade5b8931431595bcc30931790bd504b70f530d5f34ceb0eb022cc150c1b46095d57c4886095d28c50caf33c2bc5e867a8617aaf9861862ba6798a0713fc3fc679362e65945e97216526cc305095630caf8af8ab09b30cbd5ec24c172ae8cf57c5598a6385795f031eb395ea29592ac564c334ce90cf1834fc06ead25d4bcaa659ca91131fe58d5d62418f505630b78bf3ac66aa62b29f8b78c59ba58463aba6283ac668ae9412f4604ac9eab782b2439450cd3ad5363c2bab98f54fc564a2ace698618b28508b9aba5f4b2b16758a08c32ca7f87599a24a31aa9b020b198b61d65061d5331d750c719abc9ea19d49430ced5655f14117d2b23fcb197a31a654b19455cc176568dd172186608504eb2f430ccd59463434c5e55f30c28c244bb1752a4634cd3b4f550cdb)
(br 127
(k 9 15 0x2a4182518a92f45dcb50b70b92f42f4a708f0b715b2a4a195f2cc539ea6681452ccba8b717257cf533426cbd31c2dccf0cf5dc2045e94a5a8af8a183face2eeaf96a59859857cb32d42d4a527417abb8b328c57c5b9762be2c21675658d2f46755d3040b35dd5f31ccb0950c31161dc2f2c692a15eae91a35e2ca53d4333657c57cc317e5e8c485e8a9604bb98f0bd186af9da0592ba204166ac8aca861f4bd2d4234c28a18992f42f55f15f574c10f70992f45755f2a4cb0a702d96565c5f9520b32fcb72861662fc538598c717e1522cca74442a429cb70b72cc2dcc724c11a2a4a718e2c65e4ce96e2c2439962855f334eb0bb8af17a32c2bd6531c468142c089997a0a1604b31811362f493163594c70a10c72bcc30c30c69862cc578c159c4385884997a63996af859cbb99619e608594872f5433a42e42ca638eb2f42f4a905749331cb38c33046680a53dc7597a1ee60952c484e86095a1891892faa79ee5946197a2ca5046199a2ca3aca750cdb0ae97a1862fc598b297a5385745197a2cc57cc35dc2be5947f059b5221c3eca726c2beb08bbb0a18726cafacac085956714ea28a2a866084a85e8b58fb594ae824d6515e575453044e96e0b29b62cc758cf17e4386585958119d32e5dd45304771650fa32c53d810c099d3045eccb5147a94e1852947a98127a34a1f5652ba1822bcaea8a5b9520bf2742cea29821815f4a094b2ba594a918b2ce58c2a4aea9e07f2a54b62453cb08b2a82a19ee2c25dc53d6b28a33aad95d0af59417a4d8ce82cced6047ab1a16630d6507d5755f0b49675145dd8514114533abdaca1455ed7d0a2b3aae858d652baaf9520612ca3ec5747d2a4604c1111264222c38f22c25f4aeabe5b98e1452a4152a7afa1652a4b18594a92cd5d161165514594a91455f430e598a95746742a445ace2cc5758b2dd7b15d1651665748d15d2a4beabe0a71995056515258543334dd)
(br 151
(k 8 13 0xb29e63ec759950f31d6be81f4dd14f1d6be856cbb9651da2f46f17eb19d62c656c58cb994f514dd14516a2f42d45ea9e16aad89e8c2a9e2f4b285fab6549c65bb4a17d3345a86e8438b514b594cd29ce30e32bca907a9c61c6ad8b29f65b833d4f2a635ead9d61d617d5a54f17329e5b9eecb85dc32c609ee14f16a6596e2fc5f4c53ac3dc758b298214f2bc3e9522fa5287b9ea6e82f55b1412961ba2f2bea9e549c6c4826cc70c11ba17e668ad98e2ee53ccf14529e539e632c2dc514dd19e7d85147d96337458cbf0b51522fccb1772bc6785f86055b16e16eb28de639d6bd82eec096953c3d5650ed5d45d83b4bc9ea5a8c097933a6685783b4f51835945d58131c18ebaaee2ee5d42a4ed674152ba8b298b504a782e56533abc96e0cf15e4385e5771536043d54f31c504bc8bca9e5bb1a7582f433d810b18b598ec09c630d4f5f421c6054f3ed5f)
(br 123
(k 8 14 0x3ad772f45dcc117714f5745156537453c3eccf0bd1e6ae8669c60b321c758f31851e6a78669561e6578b199e6e8ae98f2c60eb19aae8cb18c518e316615e55a8abb96f1632ba5ad4f2dc3743754f067aba53c075b5e57aee18553d8f58cb726d9701bca936c14a6d82a4db14a5c8c10bd09b1796358f3540a9302be98d2ba578b596931a5747d9366ea9e2a62bab18b9aee34a2fac086099617a3758f53ceb0494b297a4f4db15329e6e8d516e7ab120933546084999a37454cac8d08b98d5495770cb53ccf0ac9411af19eb99875dca796e0a50439ea5c853ab22b2669630a9ae675afe33c58cb395e1d63d56f0a51533d54f36d43)
(k 9 16 0x28c3b4604e32a45a82bcbcb1e5f42e45e8af604d31530628d36dc65c3056b694d38cb8cd5e4afb020c4aba548c515d57c694bcb0a8894e16f5f4ae8beabe18d57dab0bd95e6585ac7991a2fa5acb13122c67cb022be18911a758f31623747f07d89358c314a30a344c284f30f908f2f4d36dc36c698fb1613cc5f4c29ba57b1e5b838ccd0afafa758c786285b29634cf30cd38caf0c58b519a7198f15f0b763ccd8cd95f1a6c09d65e85785495f3ac3acc132c2be759d530a1da669ad0bd1dad29950ed35e57d5d445771772a62fa34a6d8718ed1a6c681c58d38d9b2faaf875867afa588b49a517b564f305e867b36bd8c6abe0d3615a55ac38c518508a318d2fa8999e2d6698ab0a118a34cf35dc3ac3b5972bea9b020eb1baa299530a1775e4ac96e0eb5e46356957c374d318a7a8bd8bdafa16e16ebbaba17d61417ac2aba5486e98a3422eebe838d5d6955f444c714f0db054ace798e32e416a7999a18a758a78c99730b3ab21eab59a66d86db065dc3b4669652ba2c2564bb853caf5742ee66aca62824d591ea16a2c4574a93ac2743ad5d2bcd33cc3ac34c758e33d55f31c0b33b4cd0cd3142ece30af9ea5645dd4f31c56caf857cf55dc6047aa9e1e62e55934c2baa78c72b26d8ac8adaea58460d5d14159460d731831435bc5957336c5655f05786997ab094f14f564ae838d5d15d2cc76abebb9d65b87185a9a63b416a718cd1f63b45fc66838ccd62d5d56438c6995e0cb9e615e6997719ac0911062aee1e65bb1e22266d5d53c336ae85eac22baaf9591b31751975bcd32860d0b2eae8baabe5943b5955cc8719b02bc7734d771652baaf8314f30adb2e5dcc59a650c8705755f34c7194319b5dca76ec2bad38c0abe14e2be63b362ba624ca9655cc62d1114a34c538a366c31469b6650c38d5f0d4aba655731dabbb4a11a16a53d771772ca668928a1a9e5e8bb9753b453da71691955959763ceb33d3f)))))
(br 102
(br 174
(br 123
(k 8 13 0x3065ac932ee2f46a86793e13e35467a8e1aa24a19e6ab3624a5f86ab0e13e6091a2e641c27cc10c1374ab1870c117e798cf0dd2ac5dd7309f2243c9aa61c5f866d4717761d2514f0b351cc10c12ac8d5b45c42e629aea28e928b98b6a8252d9d10716a374594a095329e51ceb61c374ab09b2ae17e5cd333045cc5b4bf1476740772ccf361c2fc79982282678ab5eca90b30bf67429e92975147305a51615f423e799630cf1ba3ac93166d783ad4914f1453049308d2cd870b3177514584dd0933ac608a299e17e3fd330ab525732dc19e2a66086793e6d8225611522a6234c13742dc4987f93e28227cdb2ee33c284598bf30e5cd533ad19)
(br 121
(k 9 16 0x13e67450a9218a56c2e5451492f64dae6172314d30c598a5fccba9628a5f8628628a13ac28431469aca1a626c508c555c3554933c31c4397b2da8881f4548a118a678c12bc33cb70c519e5fa9e1671812cca0b4a3445bcb35b4bf14b1412fca90a088d52452c5faae628b68c516647867867a221aa53c930bf1dcd306999e2346a854aee17e598c12bc34c2a4688b51665f96e19e50433c57aee17e33c6054f31415255af62dcc751c2cca582da59b2eb985c99d34c51cbb875b0210eb995731453cac9811a211a23cb38a114709361cb31413156d1811415b4a914714f59c22254b026997e1775b4604b2a4a2bc888578eb0b35dd9d05988716553c5b5731562fc932ee1263b47715e6298e23a27c1ac6783e966b28c08b5a3a27c2cd6524c302ba8c92c2a482748d2ca27c59a2215634caf2dd3f03b97213a5f81dc889475ec5ed492cc304af0ce859aeaa48a48dd1dc0ee49ae60b31dc478bf1bab28598b917e2da47a221ba579521ba23a2e64f9412ca4986894f4441dcaf0a913f344166469baa496e29630259431cc3a962e65fd4104511aa39260870ee5482ea369662a49313e2342ea5ecb32454915e629fe09b27c26ccf0b31ba578ce97e0c1102244b30b310228461cc103b9821825096117ed291ab684f8c30772cc578a085b33c5f9521560ee27c2d48717b5dcb30a0ae6678af1670d161c6097e628618d10b613f1ba2cc8d08b594a09560b7a82598dd09f30427cb296d4fd732dc2dc578bf13630e5cd810791260b64888d102678a286aa9e5dc27d8156c1dc5f83b93e608dd34d1f)
(br 117
(k 9 16 0xc3888abe19e11e3d8c313e5483d98a63857cc729c5dc31d5f2dc5f838caf89b19b5cc324ce850982a28a49a66786796e0a9a8a6795f2fd570d30a32845c82aebbb36538b08a73144d95f04f8ce2f6ab9871ba2cc67469ac2314bf15f1331111bac58c1ac23145997e1a6bb96e0f613e5484cc9b07b196ce8b357c628af96e63a8e10e51454c9f0db16ea485f8bd8b693ebf8b6ade16e69a8e027d4726d9d18254d5f41c57cb797717f1612eeb799618e29c444b72822f53319d61c17324c659822e661d9d51430462ca90cb152bc84696615261d970bf11161d7b2be30e32cc551c2a418e30d9d0c7444bf09d1526e831ca931432c62aea14624462ac2152324444dd2cd493fc1667f8b70b760c4cc2dd9b1ba1266295230433ca169429c60d8727418e8c88cb0e2dcc90e30c713ec1b5e28e36cbb96623862c6496e0b5161235a519211a374b33fc16565cb75dc152cd9771362ee6299eb985044fada26617ac18b32dc66ccf2fc0a732ebb96e2c2498a393e16e6d8628a3853b36222bbb160c9604c599723ccf34c0bd5056d2ee44417ac684689f4442f488aeec58bb82dd7722213e63b3a16e444935cc26c16e4d97a24c34ccf3045b57557d3f)
(k 9 15 0xcb2748110e0bf234538468469025b82dc8128d11079102b082dc53ac24483e877146166438892a405fad65591a29c1164693a314514b708711632c499652a4c119b16d179166c08408ba92288a8e5bc33aa39112e6bb85babe222302584ab86296329ea59450a133a1a6abb1a6782259d0c530413e9f98d5b4674b6aae13ec094f0b75151f36c2a4c70b719e17733ca30c33042cc19e28259926ce84993f3157305489f24c126584cf235811812da166ce97a33a16a5988111a11a609967f809b2eeceb2e34a62859af63362f56d08d35e18acd99622613659abea382dc4d982285450509b631d3f41ced15f29e15236c49a7e031ac5a7e4f8dd57c4644f843ab60a956cc713f584598dd51c6197e28e27e6395e0e197b6754727e0ceb36b6aae33a494478ab99d2ee6a8ed57c51489b365b45f98b28a5ed9d5054729628252d770cb9a566cbb97953c52d3f0c718b4fc5245dd3f14c76abe548514bf17b316146bf97917f2fc62daf51c09f28d4752c0f628d4715752d7714757c0af51d8b2ee9fa3228a0a712623d8b10e2bd47047aae2ae888a395ebb8bc88f57c62c5dc8f15e9f8478c92f2336ab8af53cd333ce3))))
(br 162
(br 106
(k 8 15 0xb70a136d6d2ca1865ac69847ca3857ada4d88f9a6798618a718e2dc29d0736c232234bf38c14e50c4d88d41c609eecc87988d0679071827b88d2dc38c3046788b3dd430f534c284308890838cf3dc790f73056d5c42fc9faae4bc579c625e33c9f18e2dc698db09f2ae31c26d6d0cf34cf313307930d0717b0b733ca196d3dd4905059d0f5245dd2325c40f2b8891734244e091911a20e7ab1a0f250c5b8750b72456509d172bc830c5385f8c25048907bb321e4b518216e1ee4d84994e14e7a922b68e68658890cb15ecc8a4922b697909b0f72dd651f4f9)
(br 186
(k 9 17 0x47c2ee839da3fc47cf70a71da6786cd571576bc3fc67ae6758c385f9e613e33ced07d1723b4448c38791da1c856949091177204f5344b75ec18b33a5ba7e14e15ea3857aee14e2d47697955ccf068a7e33c61cab9b68f829c204d12dc2bc8f95623e6188f93f36c67a0e09319ea396705999e2dd3f0af2f22ac678c341c5dc33ca09e68faf608155c16e578db19e83823d572825dc5056517759d3f0619b68fb2e69863c758db41c1da67a7e47c19e6d9ee23e6983e4cf0c347c6bcc3aee5b86d83b59b2a65dccf0db27e142678af41c36c678769868f86795316e7b8722ca30c6b4689da3acff50c0af3d46da0e28e0b523d5733c55cc599d2b65953f0cf14136c2dcc315b3b51f0678bf51c2fd3f1b5322524839a23e438cbc9ea1a28f9e630cb594119e5e424ce334c1f45cd790b51491f58719d504eb11f0fa3da112da92f3d4146ccaf276af611f1071f26d9ea1861b6638518c32b67f8d319e768a58a5a5e5dc63869a7e7181a66792f55cce8ce8619fead8618a7594eb65c2f22ae7699e2ae33cb3a7e1b68f85b88f9b62a6758e68f53b50750ca91532ee3b47fb265dcad86da7e15336d0706197741c639d60db41c639a13445e4cf0db3e4a902bd3f23e6d8488b511276861d573ac3b4ab0f933cb70f916723e5b8e32fc6643dcd118731e282679773ac09f284eb2fc9b18f0bf51c2a6478cf15e838b58abb1e5053f055d7954ca0a3e19f27e2bd995dcd35b41674fc7f9b60bf4fce30c79b63e4679ee1873fc5b87f98e2ae5f8ab9533dc55d3f3ad19)
(br 86
(k 8 15 0x14e8388f9864fc4f87f8cf07f8f21ee448588f71b4678d146408b1e54914922429e4cca08c2408d12dc1567b8af19e4d832cb712612629c5999e548d33745b4c38c30ff14e41c5b8c62ca1860c21e9ea0fa4cc68b1e19ea59522f2374c313f27d672e62f259d592c60ff66c9fad654c29e4f93f63d1908395329c4f8c334c2a4b2a826d85f84f9a233c24c33c5b05999e2fc579ba11e68ada27e28214147c610615b4619ba166688cf2dc13e2dd3f06b11e6782da2bcbcaee2daa99022a4a08c31a28f9a6798bb95716d0b6a8e5dc21d570af29ccf0a390e30eb698e0a733cbf04f97e9f95216b24c33d4734ce3)
(k 9 15 0xa733c8f82ae6794f0cf1d69791f0ed3fca907f95255b2e1da1ee29e7586e96b33c5c4ed1a6cb96e0cb5dc5e4cf0dd19ea791f0b71fe5dc679eea18ab9670b35acbc854855ccf3e43e45493ebe94946413f38c38ccf15b3aca919219e3aca49421c61b6a49221d67048106116b28236d990b69332ca504eb1a619e719522666c5492245b459d91049a66c09650b71b128c598ab1fea087f94e2aeb59652a42a4a09332a4539fe33ca17044ccc0baa0812245085f83ead65485ad6523a54c8b18b1b6a0b32089142b5a926e85986d93e2a423c36c1263d5873ad3f0dd4bc4bc5b2dc24c458a72fc11a23248849952b599e20e5045f8cf266699f20b715e2a41127c94933cdd07cada2da54ca90eb0dd2a46983aca92dc7cacaa085584d9ee16d41c9f0eb3fc0fa6e96e13e2045b97e9985483fca925e7587a8db0d30892fceb09b375990a91a61ba6d8e352436c678bf3e4c31259d0999522348b1265f8a70a92dc5c43698614f186548b736c11a6e9a2266374468d10db2dc4d9ee34c0ee5c41fe45ada4685f82fc59ada579520b3ae26e96d0dd184b70c334c17eab8bca3e689e608b66c69853ae61fe23c22c7704994e50b0e2c656cac8b9ae22e62856d1969981a6abaf258cbb86996e33d5714e2fc24ccb142375711431a6b28bc8cb17723c5dca117eb6a9e1a655c3fcabb0e619d60469a22857908d39a142bcb3236a54836854c54cbb88d47cabb6a54b0209b14e32d570b715733c93142b88184a10ea0ff20e29ca909f34c5bb3220e2a49b08d142b88658753456d3b4c1))))
(br 186
(br 164
(k 8 15 0xb51165b50704599e449ee09116a1e56d3e414611ea99562de6186196e69861987083986ab82ccf750423e5b8224489f2ab9a2186344a30f927e998678b72324fc6298e6d861d6d1ee65c5b4d10ff05faae688688b331c5accf31413ead93f14133ca9028cb316d3e447c893443443456d4fc6796e0bf55ca38bca3e16a0c355ccf23e33a2828fa7eb69a67982a450d572322826999e3dc2d6c98b59935b52f0d356c2fc19ea39a661c2a4c74fce30c90f225e508cf0b796e51c3dd5313f18adeb16cd9712faab8c7aa651ccf02d96d0c52fda34bc28c5f91116d3cc25e628bf18f35ab696e23250d5361cb50b720e16e7b87b8c751c31d530c53fc2a64f8ff0b53cc5b97e998c38c38ff5bc34c5f52f336ab85099b17e34d0730c63c63cff0ff61c978c596d4fc66cc38d31612fd47504eb)
(br 160
(k 8 11 0x2c63ac3ad770a19d67f8718c39d63dc3cc7bae6758f72ee18e9f83dd7133ca90e31d636c5dc799fe0ab58cf7594a112f3ad651653dc594594eb3fc26d6d1651ee2ca7f8eb674f31ee2c67c8eb2bec98cf1b6af8b730e75858cb3344ff0b09e61ad5b4b29d69fae6498284599b60d53dc9f92f38c3541a6569c667858cf73e4594bb9473ccaf03085dd5f2ccff1c63e457cc72ee29c2dc29d775bca39fe758598e30c52be67457d792da75a5e18d2cc355770db3e45dc2dd631525b4a99d67b9961da1eebb81a269ac254cf30ed016eafb1a14ecf9f231cdb5b51f)
(k 9 15 0x32c34ced32d4717744434abbaaeb88ad8f71da629250eb6cc494769a657d476b45dc3e98b2dda52f657c2b6a598a6888c8d32bea987b83aca71872d4694d151ca99f22ee38c24ad69d62eeb882e46288faeed69da0933acf90f31fe68a7e08133c6587f9b617715e679c63e4186698cb30e196b99d6a1861c674eb1c653853b4617e284bd9d6628cc952302698314ce9d636d970e357d25065ccf0cf2be6d9792a43e4c511f34d4b15f54c3dc838ff1d62ac30c7a8f717738db106d9863ada307b99e16e9f8759fe92a86b2813f3cc23c449da30836c611c6658b58ed24438c5284896631e9f92607d185110813d4d10ce98b51c62d3f0344c54fc2d4449a61a62b692a8ed28d19475ec1cd5fced36a6755f0db1d61d6928d150d990758f70ff0b53dcf5196a181127aa0e302679a616116157cc59a60cf31eab8e68abb46838f750df92f614217751ccb19d3d433ae6ac20abb46c78f513f2ae19e7bb3aa1b4a0e30e31e41da9fb02678bf15733a638c09fe3027ba32b8ab22de63c7b82c55f0f306d3d4ab17e8395b0e32fc3cd771071b638d9b0ed3ac3b55f66447c838eb19e5dcd311161c2b6558ad9a60b12f26993305196a244509dacd8679252663b55f0eb2eec3b5a0b59b63aca70dcb0e3d4b50f53443ac458549a61525a8d15e4f951c64cbb8598205773b4ff0a71ee7c8af9d60db3e44f8ab0d363d9b0ed57c6a5871fe7a87fae61a61866d8ed47c57a0e1f22445cdf10912f63e4bcb3a1da508a933d431251da56c6054718361cb383b5731a13d4c0abe07197e92855ad62ee1aa5dd6b24a698564abb4a7683556b5cc2c46a8ed57d990f30c717eab871a5e1e636c699ea1c6579a20d31d65a849855ca33d4d10539b616e2ce5f9e61ea29ceb0c19d636d8161cf94fd6d)))
(br 198
(br 160
(k 8 13 0x7c8d50ad1f2e285e87b83c8a1734d50cb1425683fcad0f727e6aae6b88b18b19fe13f2c657cbcb1e1773fc9fae6b8a4a1711713fc75abece834ce31e63e44fc3dc47c893e4224bd0f71f2489aa0f72bc3dccb0b998f1eeb8942928af9710913e59d5b41ba16ece836d9d29c89142244674674dd124374698699e60619b65b9f256987186758c70eb33c53c9f96e29e698758cf3dc34cf30eb27e6da4a27e2d6678c71e62867b9aab2853cb196f27e5b8638f347c1a23e4ea96e1f2ce82dc559f2b28538912f423e5b98edb87f93f2ca33a5e91f61c179474a7af60cf1baa7a8629e8c8c7ac63423e56d3dd61)
(br 182
(k 8 12 0x7bb3634caf831e60b4237469438259da166c6dd872be978a999b19b4bc69b260ad1aa182bc91f8041873ac7ab8292aeea786d8b9afe5bc3b4d355cb78769a157c34c7b8b89dabb99e2ee3dc33ca70cf2bc3dcb753c3dc6e8ed47c3226e8d09770c33b43ac76adeaf9c3053af63b59b0f72eeb99fe11619b3d4c316a4cc47c7ab0e2ae768d11331221b6c38448b09227697a83a8614f374688f91773b43443ccdd16525e7582851938cbf0f90f936c5acf307caaec78d38d55643ccc79251a50b329d6b5946757734c31ea7838d612ce5e8a7a3e36669cb0aca50c16ec796b11f0d12fcf30c59c697829cb711f3cd7755d870ff0799aa0f555cf95ac9798314323ec7879aee23e1d6a1acab98718c38ad18f354b50b5b4a3821426a9ea2d6354b329c38c4f8ceaee3553305eac2688166679c634c6da4a24a4bced57d3f)
(k 9 14 0x1ee3554f0678d54643557918231647c1822aebb99ebc9a6a581ee8c97952c5b8d32b40afb327687b8c1102bca96ce838c8d15a1565b86a9331a23167686a9c6af833cd51da29e758508ad1122f4db1a28c83ccbf0a79675c4610d50b72b4b50b893e36ca719d3b43cc7a9a269a7e2e25e557111102bb8bd38c8f87a96e0d13b4ff0608f55c43b4bd1a28382ee33d3f34c17a69a0e0bcaae6785e94e18211a27d112dc5e50757ceb08b17153c9986a96a15a689eea199eb39ba3ac3acf91871ba5b8768eb5ec69859cdd067a96768a79c63ad5f07ba3234d590f90cf464af8234768c39af2dc3751953cafa5eab857d4b54c222698e303b55f62cb598f1ac11a33acd98f19d3e4d30eb1c6af91e2b2232b595f59c63c7996b47d3f05ea0e16e9f8ab90733c3743445e8af9ba5b8374cb59c6d8688db17a839fe1b654cf715f18f53c9f9c62a612214e6097a18614e9f8ff44457ccb3ad435841d65b829c8f9a626d4b2b20d31f2a5aae54c704bd8b0b4a2be1d669a4a0eb494285b31822e6bbb0e30e69424a1b6b38ad7048f9a6a7a7e0ab41c2acdd15f3ac1c6bb855ce333c584eb0db3042e2b0991374374ab53c27e6d8bb9c605b8b33fd733ad2550d65)))
(br 192
(k 9 17 0xbc8b094e17a6953304697151c322a3942316142a58c12f4142759770a133c60a9e584548758bd29607992256c608eb51cbb9071b428e499770af63c2447597a9fb5a19e17128434d991a52e23ca8e2be48b3a9289985e87cad63b5610314568b11b4528dd1f2b0a9ebe83144996e2fc7182c65b9d65dd5f0e30a79ba1b6888c12a4374c50304db65cafa4a15724a678a734d4b16b18216b29d1118758418a798444609e628d970a117e182629d638c1b63ac6134d4f0c51873ac3cc59cf534c71a4a0f31c692af69faca19b0e357cc3b3a1621ba458998c21f431c718d31ba28e55c2f65293e2c47ca66ce86d8e31baa786786e88c99e192d2858946a7ac2bea9213e1567b95f18e1ee3ccbf038ca517a37425e54982f48142c795f14a759932b6e086392f0dd0793ac609fed686086795b704b3ae22c27ca9e03e9660b13743e95ab594f19d1533dc674ff4cc3266296b585490639a537431cd28599c63e8a99ea1c63e42b48b22219e60af21ba3365e43e4bc95a6d8bc8889667183055f33a75855cf90ff3ac71b0e538718f318256c5ec21cd294631cdd0c12c27c8eb53c29211ad687baa62c4dd05eb3a61c67571182758458d318233a75a0e99856c758d319b1a6ce8c10a32aca90a92342a4889221112c2488c12f456c2be6099e509da1520bf2a4eb0cf332468244bd0eb0cf56c8d0db1e468475867ab650b5a14619ede8508c71c6d082a460b3634c599d60b338c75ab64f86796292a8e1ba1f43743d4db1c621ca71871c634d4f0b14cc1e634d4f1b628e53c599d6166b582c4eb1e69998225e7687c8e30fa071ad6ab855d6b18eaf94e0db1fe3cdd106eabed6a6630630669cb5b0e5ccaf850a5e76b3a1a553cb58ed5845ccaf8c38d36b54718f3fc61cf3173684b89a718760c36d5f27c1d67f87599e28e698d69e617e7191a15761c63cc18d30b32fceb2beb2857ce32c5254fd6d)
(k 9 15 0x33a3ac6945256b5646757103ad490c35ec186a4aae1daa5b3a34616b5ec5ed592ae1b6838dd52436c4d86d98a2a469a965683ac11e689872d67fa922b2ab87fa8688afa19d4fcbca8235a2e67f858dad31eb88bd9716740cb51c2fd57694a5ab292855d072c62a6b782d4f51feaf8cd9773dc2ae7b8b785daaeaf8afaeec38698dd1870abb3e619b68f861ceb1c65e425ebdad67b87d5ac5998633a838b50f720e688619ea2c50713e4bcc9b0e1a62f659af2568374b795730c61ceb1a28885ad07355490a117924a284eb15e52432c494a112567447da311f5ac34ab59791aaa4af61c62f6798eb1da888af95b61c1b62d468b3618257ced10734c69418b68c839aa5a8d12fc41c69d5f222bc8979d66095b11f7b429ce892f6746a86391f5dc31c5fa22c3836cf716e2bc61cc71a62fd2555d470b995f3b42be1d636cc161c3046d8f31c6b585b84fa3e76c021d60c39c69795a1821fe97ad6f68718bb9fe3cc698db0dd18736c5ace31d6538e89730b330427c27d7734c47cbb9561fe5095f3b59d030e57cdb29cf50bf38c2bcb50b50bf18ec39e66a835ac7ab61b6ab8abaee92a7eb68374838f761c1466ea3e20eaf86a8838f71fe41c7d3756b0838ad9fec3986bd8bd86e986222758508c53acc33262cc6eb0eb7857d2f1fe2ae7b8af8c531d4b08b16f30ca58a754c47c758f71fe0dd41c57ceb1ee1d67fb621fe0dd30d1f68d430ff2969287f8db1e638c55cd30ff1c615f5b4718af9d62da7f94e5dd8707f8bd8c73cc56879a223556b18738c444eb1f41d679850d733fc3ccd31b61b65dcf51c692a7e0c738c898db1ee2eec5897ac61771496f431c124a967431cad374ff0bb8ceabe7f82fd5f4bc4bd63061d7b3fd250dea4ab785dd9d4fceb50565))))))
(br 96
(br 162
(br 84
(k 9 18 0x19e2fc5789d04d98e39a28e13a638a720e3826dad211f575a115d15d5946f45ad5d0451b6b2b827359915d39a22c7345bb1e14368d655c45ccb395b08b16e2847db4615d59d076045dcb58aea6616e7d8b38bf29d9d06926c448874bc468c796e2b663d7719b24c3ec5baca2ca284db0bf2c4604995b4ff37413a6d9a6034c690d11d41a4688d3235b506da966bc32667b7234cad0db2857913d2f2cc830c30db933226d1f083986ab86d8ff5cd6d10723e24c15a678679fe41c6d94220e3fc6db1eb8841c52d1333c24c509fe32e20e899b623e69b027684fcd30a72ce7f85b99e25e0bf34c6d8cf1ac4bc2e4bf59d5706997227c4fca796e23a44ccf0cf26c1dc538d10b6ace6d8cf16731e5b86eaca7f9260fb0fb37ab39ba578538cf1860599ba7f8d31dc61c678a79b6438768872e430c2344e9725b8678d309222c9b16d1b657a3e79834c931421b4619771363022e2604bc8da6785b831d5d1863ec930cf2bd3d0d31b15c4ce87db0214720ece97b5a46055d47428e5f89783b9fe1661febca0e6586583787fac663c51c8b1dc574a38ff2f24399e0b634c498379425b91a0ff20e55d5d1814f455c7f87f936ce831d5d09b674a104fb3a6593a2f22a6302b8869b1e4996d083af25b573181284ed09914e4cc768df8a7266ce8598b69653fc8b10717ec594312f1267d84998106b0eeb28b295e5b8b88ad94f694ce8b685b8a73b59914f2a65b5810b729e29d650b7574a1374eb)
(br 93
(k 6 9 0x468ae9ba255732dcdd19e11a688469aa1da374569b6b6836ce91073b47d8a99833dd430db0af375190b70db55c1a230c9341c65830ce947cd3)
(br 165
(k 7 12 0x2ae1da67836d670bc9713b4a73fc29e6d8af19e7b8539b633c33d7131e18ebba9e15733d470db47cd30ff1a619e7b91a15723e698bb9fe3dc9b0db0cf0cf36cd31833dd970a782bd5d2ae2b4cf1fe7983446d8ae95e30c5943598e2ce594a73fcdd0db04daba344dd3dd19)
(br 174
(k 9 17 0x25451c7f92a30cc720e7484a9aa0d53cc5587993e32cf70c90953fceb0ff18e7687f90729e55ca39773742ee748799aa1fe51c619773759d0748af0af3ac9506aa8e5dcab8d48da798b99da678a38ff0930bf47cd10ab9473ac3ccf733c32cab98127a76825447c67b3a799aa06591f6841dc57b027f8b39ee28e3cc7f97e6e91a1863fc7983fccb1867686e9d61da6783b4a11aa23e5982ccff0ff2fcdd05dcff3b47b84c9d66583fccb2e66891a20e33c3b4d10cf23e2e67b9aa2ee7585987b9426e936186186142b59ba2fcdb5b42ee5ccff0c1b5e2ccf71ad0dd6bced17317733ceb1831fec38d49c336c674b395711f0af3fcc196b1575dc35430d77675af0d0aae595875ec1835cc9f18619ebb8b99aab68578578db6743b46e9262ae5083ac6daae3065dc6da7e15e7fae611a09b19e269da36c6ea3e1d609b254dd595a52dc5ac18ea98b753c31c5b8dd51c255072ce16724c2cec6a7e33c59d075942d65953f19e5dcb3ae628e41ccb0db14e2ce4f90755c26c55cc398b09551cb39e619326ccb8c354c594619b61ba3b4604f35dd1f34c04a9a21a64d86898632462ccf47c147234ab9a2594930b32d26d8af3cc14611a224ab1962dc5acb31b6264bb9fe112234af0af1652cc9b0ff16b2bcc33741591b4a10a7142bc863867aca2dc3257753c2dc1b44699e2cc33c9f17f36cf7027c8d0fb1664aaca2bcff06999e3fc5dd9b30636d3f3ad19)
(k 9 14 0x7587f996076926638eb19641c9b0f30c724ccf0559fe3cc678285713b4132638cb0a733ceb0a115e6dada1073b4658eb0f91566da860ff374254639d633c21c639b68c86d8f90d11d61a26e9260eb24c7995e1e60fb24cdd594374798469a236d1f2dc09b374f30dd2322dc374db0dd5b54f0f30db14e14ec5a9e0db53d6b34c2dc758cb19e3a48b15319211a29e5b89b374748b58b392612633c24c9f51c5b9a67d83d88d0d0af641c9b2da0da699da0951da15a3b4cf1e64d82848d08d254eb0f30932ac4a88d3742ac7984c89b31c6789f1da1ba6dada12a12a12a8e9ba13e474db2dc18f2345b99e14f274db3e43ac59ccc9ba35a4a85b4cf3e519185810ff3cca38953cd1f1da41cd30699d63b56d0538d315ebd9922ae2cc16659c8d5b44d89509334cdd0dd10734cdb029cd33e434ced08b374b70b31d61d62bc951f20bf2b4db0f932c51c27d1f34d190a385f8c5a3e799a619276841cc309d1472348b1f2658439073a413e3fc5b88fa0e5cc41ccb3b42dcf7344132598b317e4644d91636841c8b5c415e34cf311f15e6192a20e3dcab9a208b5c4b737441c5f85c49d2dc1326e85b942b684c895464db6943746a8eb05594e1d6a399615683821d1936c23c27c27cf31b68f9a61d623e6d8d311f344b764c73)))))
(br 174
(br 159
(k 9 14 0xc716e6d82dcdb18e18a748d30e93ed590b390e1a6bb89b0770c718a43834cc71361dccf1892fd4f0d2a9e5b9e604db12314b68b73ccaf050861d812fc6385dd732dc57869aca0c70872fcc50c52dc314e90c559c2845b9675b5573cd1d0bd0349770936a4b698e6e8598578b30b3625810b35b42b2889a27982f4ed33c152594dd165314db0c512a2d44695f059abe5e9d27f831ca382cd810931652cda93fc2ca598a397e79857c4e85eada2cc2a91a5b9ba0a719b51c9f05eabe5945996e08f1665b8d493ebb84f8af96e4987485f98a799a62fc8716141c5787b01eda760434d4f31c2dc62da707b53dad18b30220ed496d6242e455d590d353c60cc495f6043ccb315f15e5cda90a15b49f02cda91744885ccc716e62aca1e634c2a4c72da2e60de4a96e3063ccc5474db09f0af5dc31c60c5cc69983126af93e18326c4a8f6c08af8af8d366c2f45baeeac8bb98116e5656515f15f24c6982845997a2d44a96e8e99219b17e518475a50c565c4982e58d18eafae618e28e595252e617abb84796e6986946059b2da5089b1d22e62d46248b314f333ceb)
(br 163
(k 9 17 0x3543268f9813cc3ccdb1d216e31c1a66396936c47c5788f98a2d2c29113cc7b97230a222798579b6488508c091f3cc7b93619615334c6a9e615f3b4db0ed0ed604fb0d53dc32c70caf97b604ab9d2ac86bc748dd31436c9d1812bc17e6bcf30db2ccc98d19468f88c96d4441660aa498b684995215e32cc51a4dd0cb166768598c717a2bc659d2cd870cb31e6b685f8b49e6c0859a6628cdd0659667682cccb3a464ccf2343a4638d116d36c9f0dd1660c5146769961bd2bcbd8599a27987999e09f2bcbd86299674aee7f82845e99e31c2ac3146c4ed3fc57c9f19e658d30cb18e0f63b5812ae6d857ccb1a619b16a628bd13e6385099e7482fc638dd44428c5a8c7284444235812bc2fc57aae79a262d209f64c6cd8b2ee366b49a6302302315b361c1335ddaf0b719e7d85a4cf34c29ec08b761d9718713e33a61dad1695dd7b1ad2ee5e46048897761d6d0b90cb2342e4ac96d1fe60c34ccb27c674d78d31f633d776943741bc9f18e19d5b4d4862cc1af213e59b02d6abe0598875dc5849f18a658db053a263146956133c29c2545393e2fcd304989f10e698548fe0af2cc2a4a165c1a6498b35ec604bc89f1a934c499830bf142b68b357c604264cb0d355c126679426298e2ee0bd6a46903496623464b020f62356d16d07f18ad48af8c522c32cbf21cdd66ceb0b70cf15f2dc5984dada1364489519619e628af1a917718ed094208d614c5857cc3b0a5085dd8518e5986398a5b4b0b02758142b68d32f4c09b618a2cc6382fc9d18e234cb09f2540cf57d81284604af0678c757cbd3a43ac2ee75b163146d8c089298a749610679d634c284628bf36d6d55d1d)
(k 9 16 0xbd23abf8ce97741c5b56f19b0eb3dc3adaf55caf86d8ab1771772ae799710fb1a62eed7aa61d2c6aae2845dc4f8b96045e4b6a22cd830cdb0cb13e1b627ca117a7591157cc70c31ee37419b24c5098e444f329c376498af9b63dc2846386ab1279888863992bb95e1262becd8f307499b2bec098d54c59ca99ee5f81d6af98e36cbb96e2be0c757c7b9b63366e84785b9f63a4bd0dd1d636d113fd4f0ac8b936c16558c699860c336c2e4b28a1165314889e618636d5f53cc700933ccd31baa798e5383cc53cdb31caf0db08e8a13cd570ed079b6e5383a46daca1daaf98e0c5142798c31a6aba9e0a1192799111813b4abaee6781960fe5a4db62444d5f59c30c65aee07f32c6180fe61b526e8548c53cc64c4599e538bb84f8f32ee2ee768db2ca6283a56304a8b93a4c30c312676abe0c55dc2c6c0abe2be31565374c73fc0f3624dd0cf1b606e9e657952a79591894740b336d192e43fc9b3dd4b04d989159316698c5ada2dceb0b919b0c954c798b716d36ceb3dcb385c8619da1da5dcb31ba1972da6bd5315327c34cc3306192bb8b796e7586196315eb382f57b15e34ce941d3d)))
(br 180
(br 117
(k 8 14 0x1471472f451cbf0db28e255070a39fe538a39433dc31c53cf706794e1b67ba861b68393d14f4bc34c9ea8ec984e857c9d18a62d4f29c6397729e564a99f607ca7e1baa7b1a2a646461d5f6141856d4cc06db1a4ea9e5b5791a51870d6abebc8af9661367d86e89d17a69b0a1a53e45eadaa38234cf14f18a6d8bd4943ec3ec6124a9eb021653748e8c09474f4674a517219d4ccb2925286c9a8e4fd1d30a594235257b43ec92a7a2e45509f81267d9796054729ec289f94f49455ca3a7a4e8a796514f58c53d5b2a60c529c17a8e8c53ed4708d5e4928494f720e17a5e4cf50dbd033d574fcaf8bb8a52da2ca7f95f50c11622434cc1926444fb51c196468dd0dd6f54f694a91072ae08d0a72f4af99e192838b68b6abe594ff50c9789285dccf1dcc3834d772be1167f8dd29c36d074fc614c38c3ada30aa7857d852da7d84e96d5e5471570bd564a38db4f56f)
(k 9 15 0x1764d84dada0a593667a860934bc52ca38a3a667b8bf14732c8382d651cf72bd4f22614e5b4c314728652c2be2a446b0a1676154f0fb52d811a5286308da29e4cca916234453cbd16f30d6d14330230aa7aca1f653c998998fb29e28e459521529f87da9629661a3a7f9ba34c50c2fd4f1a219d2da3094313d2da6889994361c33a99ad618d3457908ca961653fd4311d5b52511d0694d15b48e925143634a50a908e9a52a56d08e952a5b1ea79ee15a1652b54f08c863cad2e452a9ec6852ada0bf15ea3a2612a2a452c2fcd349462933474f914320e3fcc336c35a564d31590639a6a7b1a1a614f34cc70c51f6678af4742342ae8e8c334d3d0bc95e1863e4d3152b6847d4f23a31a8c8ce8474ad53ca918a15234a5f8b3a6631459ada2ca1fe998ab94f475870c518d53c9ead62da29e99af26d81616342f6c0b0a34a2a459c7db0ab6a9e5786d843a7e0b360454a8e14ea59fe2de52cc30b395e2665f8a79ee12a2a4a714b2cd1d3742ae44414e88ade64d6d15752c2ae2aea7adad293d344f3))
(br 192
(br 158
(k 7 10 0xb736c699720b709951cbd1562dd6b3dc34ce907bad6798549b68e841c4799e2dc698ab9b63751308f1532cc3745384bca92cc2348f08f12f2cc2cca71b4ed0679ee17a24d471534bc564b73ec19ecd83ec54b4a2cd473062f62dd77494eb)
(k 9 16 0x375191a6a58f914b57c63d570d354c3ac57cb39f617ab586d833d5763cb5a9e9f815547474474c68ed1a61f21f65e9d692866c2dd771a53cc2e4d34fc1269fabe1a62ceafa960eb57c69aa60bd3ac17a674eb34c768dd0274f917a474d36cc8c83a476a2619644ceb57d47614232a795f0ed1d216e2e4d3053d7127cdb4fc17af48d32e2a5869d5f07695f33c324bb8af99e758af91936c11a758bd1da69a7e29ea9822c3acfb15f1a699b3a1d65ec16e759a6336af9daa3834cc71ee57d4b61457c6984f8694eb15f1d64eb3a0ed1b5bd0d32f547296928ab831d331a60a131cfb0d318e929d23dc15f6153324a31649437ac29f60a124ac2b4aa39d61a66da3aac82ae75b3657c2a66e8c38678dd66dbd07bb36372de84f99b61caf9b61d61d6af85e9da2ce6eb1a19e17a2a4ed69454cd353c36c31c1846d374758769d6899833463e47b85188986d11a24ceb08d3cccf08d16e0ab1b4a11662f422c3ed1d2a4dd09919f53c27ceb23a3e4db0928991f627c7c88d3acd369436c19e76a260db53caf0a90c2196768cf1b67f8494c519b28461c928cd8d353da518f3ec61cb307c91a1a636af275b7aa38af9730498f361c758fb29e6342b67f96b5cc31c75abe6e81b45ea3a2bec694f34c3064f91d31a5cc3ad5f36c11d61cd19d63ec2647d9e60928fb0fb6cd473ac3ad5f1e65acd31da161494ab8ed2d66d8d18f353da54fd6d0469d60fb3acbd1e60a78bd2bcdb23a15e7487b9ba0c737434a6eb620c73758d11936cff52c5b48e8a784c85b4af13616ec6a9e798fb37453cd307fb1a08d3fcdd1254742ccbd3a43825b4a116616e0f4c50d30d298a6ea9e1a660ca716d17a92866d4f63468c57cd33eceb4fd65))
(k 9 16 0x2da6e9650758b09ba7f85b4dd41c7ba861d62bea1aae2ae20eac92f4f41da698e905f9a62dcf315f29e11617ad48b75b45b56137416eb095907cadaab8ab88eadaa785eaca6da7e2b25940a732cff1ee2dd432a64f429e5b4db4fc4fc8f9a60254b714e7f8558d341c6da8629e9995327a16553c1b65091156463c624c7a9e31eb69652b2b0a7e30b262da2aeac855c74a0e20e2ae7699e23e16330d0736c58cf750c50d532661fe2e61da49ac25943fc748db5653f2ec1d62f4cf3fcbb8b733cfb0255cd474dd09936c57cc797a5cc59cfb1896bc41c30cb757cff584594f717331e57d790758af9fe34c7bb322ca30ecc9b61071feaf8af9f63463eca7b4a20e3dd872f433c29c5b9fe3dcd15b458cbb9af17757cc3ae2a19590eb15f33c798db0dd14f36c5ccd13fcb3814e6e8db3fc1b67f96b336a7aca172b887c81b6a18d49465e9653fc1467f97362c66d4f5842dc7d8cf1a61a6748678db3ac35e5b9e6aca7e1ee2bc6589fa222a6b98345591a61a2b6aae9eade0cb1861b669a3e1e65791d0798f955ccf0f323a6396322628603ba86234cb232b38688db61c57cc198e7f82e48c91d36cf70db18f0933a47b81c4ad36c6a4dd53c1366e8e93fc1fe2bc3fcc71ee6e8c79a619e50cdb475651571ee9e81dabb99e0459daaf8bb8ed34cc70af98e18e769b62ae464f3032ced29caf87691931cff0a19a2354f75654b)))))
(br 162
(br 90
(k 9 19 0x8f9a229255c4c9c61a65b426c126838cf2dcf705ba0e33ca1057aae284e30f71e6a49aa1327584c82cc9932c5096d3b434c83855cbb9a657869a3e32c41ca111f27e2f683a927488f864a9223e7685a46d0e313f34ced3d42dc698e30b710734c27e7198e32cf50c70a133c16d073b4ad0ad29247c17933d6d3ac3e5071fe2dc618c71963ad6d2fa7a8b6863836a5e7a856afa1f4e30f507a98e718c311f1426788f8f534ced5d416e6983e4bea0e0f934cb71867a8cb03d53f2dc639c64c9521a2152538579aa04d85f4fc7d8f920e688799925b85b8ff3ac27e3d4b715e7182ea758549c67a81b4f524c15a7a9420ad3d45595e1ea3544bce91d6b98688f513f38c7485b54f3ad4931c3b42b4f302b5733b4a11750b90a92b4ed47c38c7595e12215e718eb52431e719aa67833c758f920e0ed5b4a4abacd8678234bb9da7fae60c2558a932c5cc4c879a3e5246a8a793f0ab41c2551f3a41d64fc24c9f31c27e7aa8e09f3d44da3e08d2ac5ba0e2e6524cf2a4d364c344718eb1da1493cc5b9aa17e41ce90bb96e38c768990eb1c61da7a9923a45cc7a89f9472ee3a5070499d25f8768e92ee8f9a60993d441c4c9da38c748f932da5047cd13cc3fceb1aa16e7181fd0711e1fe538af16e47ccb1490539e62a651c9f16e8f8a48478871562dcf523e839a6c9847c47cf50c31f2838bf34c3d4cb0524b71929f8524b74bce30f5344a91cc33c978679da15d38c568524cf355190b30a4a9e1f2ab99e47cd314f31e0af55d770cb19e7f91f1eea1a9619e5b42dc9b14916e16e659c62840935ac2dd8f41c4f93f02a4ad2dc4f9c67a8639070ad33c4fcd33b441c47cd33a4bb)
(br 84
(k 9 15 0x10736cad07aa7e04387b2f6569ea718a78e333cc902daae5242ae348933cc7a9a219e2e655c8f8ab9730fabd8838e36446d2f67a96d5d4c0957302daa3e2ea7ab2e1ea718b8af61eab68e21364c834841c598db16d1f0db3d4ad3b416621c29c2dd411da4982f87d10e519fe1660ff20ea09336751319d1922cc768ce9f64d82bcfb0fb136d18b391f41c68ce309b3b4990870b319d28c6749314229217c993fc7a86a09b1427f8af0c92c60de3b4b333c504579b615e2cc9905f07b2bcb70a31da1da6d8599533ec59ce321c36cbf2b4dd05699e1427f84bcdd3ec33c4bcfb3e43fcf50ad1693fcab87aa7e1da838569ba13f2ae6e9f26d82dd2f13f2bc4bcc717e7197616653c59c579ba0ce9ba2cd470579ba7c97e11a15e568579570fb15aa79ba2ae7699e19e1ba3b45f8ee05d3744c8ed21c38c768f51b65382ca6d89f3d45dced0cf38cc70b909f0dd3e45ac8d3d41bc0ee4c9ba344af2dd3f02ccf52b44fcad8b319e7685f8af19329c29c7699e15e30cb73cc3d42344984696e568bb85b9ea4c9ba8f823e2bcab0de2dc538c31322b4f513318b0b595eb38bf23e4c84c8ba2b4dd41cd301f41835247d57421c5b8658ba8e86593ad88639364389b2bc2dccb0bc867abad09423e8bc9651475a4ae92a51c2e9a1574a98d094956cb493ace813657828ee6afa674a10b732c7d1cd1496749d5d42fc1f42551d13a5b816c7d0d324cc7264c904bc8127e5b8af20e12a5f85b829d652925f8cb1411b6638c91745dc978b292f17e2e832c438a71745f9fe0b19571acb7126639076c42bc3b88e8d19961652ccbf2dc2fca71a30fa6381dcb70b753c2ccbf15e69850cd31962fd07264dd17202e99ed8869aea16d19e30c648d35d418e648cf14f34c7124c41c23cc73d41266386396634c5b9320e69911f47a96d5d4a13b4eb)
(br 60
(k 9 17 0x2bc509ba3025683684c84c9866e86e8fb324324f50cf3542b56d26c0ba1422544e88f8fb264610c32caae9ba36c47cd52dc12a79830cad09536c57430932274dd14738c588b946426414ec986d9663745ba3e1262ac5b84c9b61d2d2a0e1661325b84689f26c679d21ba39833c5b9ba578f52b43a4b90dd2c41b40da4e8a495a9f85399e64b0223e15e2cce908909b1864a9922e427c41caf04a9ba2ccc70579c65b8bc8579661665c99e6aaba16629e6e8354638be98f5dc30d5753c5385795751ccf0598cf2d26da3ea59a619e1425794b0c38892dc5cc508b733ca59363d456859836c992bc52cad1812ba5b82bca115a67826c8c932274264ae96e29622c5b95a6385b55d09b1165b9aa6e811aae8b7354569721b63542867f8cb1ea16e579ba649ee0658fa302578398b72544e9921cd38216ea488392f1fe39834c735b4991930c96059d07d95e50c699d26e8c689e9d25c9d613a3244c816e7b8fb1c63e41f27b8fb1c6469aa36c29230c4095a0fe2b42ba7b936508c388d1332bab99aa16e2b4fb3756d0374f719633cad0b719e47cd515d2e5190679533dc718538af0af264619b6a183f85c91e2dc41ca713e20e1ba3a40de9f96eb595e2a61922e46e9b62dd1f13f23e55ccf34cbb)
(k 9 14 0x3b414931cdd18136c611811ba324eb07b9ba5dcc90dd264eb1723b423e7b8af3555d0c9081374cb1da1f26d8c7081324996946487b1da5a4c098e0bf32c2ea4d8aeb3a649d60c731c83b02124156c995a4d824899099099574613025b9ba0b48b73dc57aba6aaf61920ff52cdd0c90cb64ceb0dd1aa57a861f22643541f27b87bad230e9f9b63ec3546e8ab41d430dd234bb0b106109b574b71532fc618c70c92e43dcc082fc5d90230c674c9124204c70bf0c68b3574309813dc634be98131c9937412a799aa8c833a6eaba1d2c08578eb1ba1d61023ec574993754f0dd0bb9bac0ace2ee3ac2ce4c9baab98e0a764c374588c90b72e43ec748992bd810c09323b42bc5acb99812fce909b3245caba0b936cbb4fc1d2588264db16e5d8189691321321627cb023985d98609515e7482bcbf3555d41c0b1374839d23542ecae9e626c7a8b94fc3d4aea0e2cc16e578449866eb621ea2bc490f30b93d56917706911a6e89b1620da648f5172c0a3e698688ed1aa604302558f50a10e2749361da3443555d5b438d190e352c08f9729f96e16e47c6da0e19e799aa15e7188f9da1e64e817c5f93a74874972ae87c8e91623b5810b49b623e53cc70bb8abae629ec79753547699ea59a61b60ba9b6a185dcb4a32569a219e2bcd53dc2dc678b28f92ee3a446a0e1d28f8568689ea3d45d2ce1c62ce7b91a2b415e7b8fa1ea8f8fb3544fc838cf157344ed5b41b62bd3f0cf18f2e66da0e1a28f82641bcd136c2bc6d9aa54c3eccf3dd430b90ad345192ec91))))
(br 90
(br 180
(k 9 14 0x57c126a1aa61561922ad750ab2b547047ad654caf8af8c950cc341c2aca58839866389f05cd5d5ec5756d058ccf2e543354ca9fe53c5751f22215a574575195644fc575575b431cd50b32bc2b575316475730ff47c244c515d2b25b4628c323aab85995e6785b4ff0a931cf508e8cf55c2e51f0a59572ba47d4f0cf27e8e95e44447c59c5784f98e9f9ea699e614715e57ccf0af952978c311d0a794a19e4bd1d14f30dab2f44bc17e5297a0a951ccf0d312f14f52c52cf764caf63c15233d3d296286152618d2adaa785f8c744c25ea5933056a86ba846abe5c8bc89e8f92da14a5b4bd694af0cf2b244c15952ccf30d5d55c296a3827ca9024d752a5472be2ec30c49a96639ea7182ae5e97e28e324ff0f51a632d070678f720e0e67f9961e633d73083aa627aa39ea4445eb2611a0c55b4cb0cf146286658b68a7b0a388a762d332fca51c44cc7d20e9297a0cb5045e833c64aae24a49a7e17aa3a3a177312ab867ae632d3d11d17a51c51d3d1ee7a829ebe97a235112a4af8ff25e27a6499627a5c8578839963fcc317e1961965497a061ada65864afa62854c324c341c4f8bd34c14e1ec518951965e83e8c917a578578549966285ea2267ade18e0cf62c4746256d2a4af8b32f41c4659613241365e95e17a3242f418a6499e9fae631631457cac93d16151ccf2f215349462961325570bd0c91f511574eb)
(br 186
(br 174
(k 7 13 0x55d070564cf55c5651f0cb1113cc314e93fd4b0b08584ff5ccc50bb98b2e5850e4ae6b68ca87fada5dd1f5043145b4639da3dc6a8e915b1e63dc474cf20e1597343156d2f275aae1d11721aaacb0a5e434475b9a888678244cf172768e947d470c48cf3ac8e8c19923b41a27f9e6354930f3475730e305b98a1856c4d49927595e1d65091f0eb0b9614aca229f841d132da5643cc3254719e18e0b6aae31d9b33c5b8cd94151cc53ad49)
(k 9 19 0x28620e34c7aa920c5192758f52741f43fc9d3a4524d108f87f9a27985f9d632d6d12f38c38c2b29f87ca8e7a83fcf53451d0408b0a5e50c2e54132c32cab99223e699da1aa1aa0f538d3f2dc1da3aca0996344ff0ff0f534c27ceb41c3fd1f09f0ed32c30a5c4ed33c474d511d1ea27e7c86793e0204b73e4a99ea8391f34c58cad9592a616ea38b6a9213f3d4a490723e6998e28e28651d8f13f5cc8f849ab24442b54904f89334c369ea688c2c98af963033620e699ea58d491fe56b7a12629251c619c634c29257cc72ac6389f10757c5dd3f0c347c5b9a632c2ac529a27a86585e4c707712667831c930932047f98a369d611f51c6993f08faa6a08285470699d69fb3276ada32a3d57d0b68a13ac344f507c9ea69a3a54841cc90c92dc13a658bf3142ee29c5b82e4b6a8283996768629d22da2223d53f0f547c3ac5aca99ea839a61193cc8e9aa1fe2fc7a8799a6244d108111d2c2d888eb323324fd590ad0f55f5490ed1470b7132698f317e30c62b3233c68ada15f5643e87aa3a0d33d56d16d16d3d4d10388a48fa4589d132628922921da408699f2344910f43d4a496d08f9ea3e45b50734c6588f883996768508cb119292798769a6678344f31f26a87f9d230834cad23a29247c3d4b70a10ff142628f53ac6587a9a2b689f8cf0a1504ed2a56f07a8e31eea1871831ce33d416e71a3a1d27fa7e22613f38cf552433c3fc5087f8a13a47bae61fe2742e4ed23a6591f292a09761da38c354f714744c44d8b0cb5dc1262ee284ed1ee678e93fc35457ce34743dcf50569c63b457c678679a6a387aa7e47c19e768cc9d27f8f75654b))
(k 9 19 0x51ca090e11a624a09fe1322245093611241cc30558fe3127f97217212223eb08b097a624ff1470cb52c2f2a3a22222624a11075cd1333c31caf9130af976049a3e628b996627e28259abe6384997e046a8e599967f9d2226244ac8ed34c0d331d133545cc5851f2221594fc27e2f4c73fce91aa7d85785b99e2c65c8bb94726cf7029e4998e2925998a14f1873fd5b0b34445045ca3e222bb9a21866982b28f9666a85f8c70d51422ae59c639262dd1d09f1d2474b68a79aa5786aab218e314648638c9444ff4fc24a7f8a096117230d1f11d55c2442a4ff09130c5ca221471aa898498d5475490a7b161da6186aa26474a10a794e254234d52bccf3cc152678b71ee23a1b14755f4fc33c33c2bd3f47451c910cf0cf53d13186a48cb063ab62be16d2fca5838ab2618af33c2beaca7eab9c60b31243fc4084098ed884d8a393f47451d5f1362a87d07d1f65bb520b72be24ab2092b697a1472827f8bf6643a4610b714720e698cf24431c24ab889fb125e8658c724ca90cb1250f719e4fd892a4a113f3061924fd7714f57c9e85ea8207aa395e01fe499d2638264ff16e18eaf99633d410659fe32467a7a09331c41c639953242c2314c92dc17762c62b62584cf4fd731bf0f31714fd9b0f362466cc30c733616e9e8c499e15933c768579923165ba7ebb87b8d799ea985dd3f13f5b4638cf57c24ad2874b2a187694cbaf234ab0862d9518b0c56557f19565cbcb621d2132494c917ecca8eab8b0832469932192b086798aa38a38c93cc32c2a45648e932648c560c2dc33c33d57315890638c506126c990b76255f0c91592fc13eaf8a08af8d327d4715f30cc73a5490748bb8bb93e5fd591222e4ab95f31c5dc57c5b98e9f851ccb3fc1022455905bab22c64892a28e184a109f95f292489522e23e8b933c19e15f27c4a96e3e8c70752e4c9444eb)))
(br 84
(br 180
(br 117
(k 9 15 0x468f706f31c5c9ea27e14ea0a8257c4094eb69b624a4ccd31c61412666582a94e0b6718fa57cbb8afa826ed6d17e0bf6ed815742be28ec097e38c3799619e618d293636c638e31f5af0a72baab89314653a7e504cf0af94f29cdb0cf1865f85f8afa0e69b1617d41c658b28cb1867f83e8451a50ee388a090e1a557cb994e1bd5dd6333d430bb8f728ed287bac631c31e7b94704329c6186797e1c627cc709b17e31cd31c4519f65e830ccb19d17e0d351ca1afa0b618e5fa4a5e830c32cff25e2bc494c70db2fd9d0e0a8e50d7d2740ba14e3897951c1967f9a550428ead95f14754d0725e2f24955719d26650445863d574953f47433c174bf06da7e1e6a39731bb53ded5741f41f436d2569453c658b6038a9e6787f9965e81c492b4a0931c44097a698698cb1a512534cbd5742f42f4712fc32d7506390724c1a62fd5733c1a6de95d2f43fc978cf32c5d5b4c50f727e24a5e87da8e14f07d494bd6f4196a38a387d2f43145e54755c2be678ff28e41d435f42f2a3827e3d8af93e54d9d19d5e457c51d9b2cac2b0213a13ace87d6555d1250aba4ade95d1772ae1f61f4c3a8ec08f54f455c6142547a865b3abc86289557407d2f59d2ea7da8e20e928c78cf2b624a24d5d08728e4584fa669fa3a64815eae99207b4cc54d5d2f44cc519b6196a082fc63a666f42f4658c75042ca5e94e0d324c6489797ad88ba0a32f4838a090732c55c7b9072fc36c3dc838af2f45faba0bd3fca982e9b63cca7624dd)
(k 9 19 0x126286474b681b4ff0bf1968e8ba3d45f8cf1962bc5e98132a7f82bc5fa9eb681a94a0cb53ca594147432cf5624654b68345bd14f604ca9fe07d99e2fc6d2da8e85e9ea274ad3743125e8a595a0ad19215a6e95e15a5e8928a595a574b953c1bc528c49ba0dd24c479893443247b13e29632aa185ea9eb28528659baa09fe0fa1123f83794e3745785e95a2cc1bc6e99e29e52cc9047a4a2b4599892e51d09293d2e40de5c95a17259850cad3244f46e9a214e1431bca58ab494bd3d4db0db196324a5832c5e92553ca506e97a3d436cd12bc36c1fccb2e453cbf38c1867184fc8f9b632c679f214b3fc8e9ee14327a1fea5850d253dcdb19609eb1254c6d344f51070a19ee7a8678539413dc2b4fb474dd2ec2da368ad1130cb0496743ecad1268e85582cc7b26c6588708110e5184d8c910e568204a32f4504933fc529ba11e1561fe21cad374838cb3d42a6568a71670a33fcb194f37489823e3d87d2ca7f849a3a44cc90a514f13e1225387d3fcb19133142f4ba9720ab51c27d3f038a7e4f451d532965384eaf20da2745ea9e04397a3886d49454ca394b0c52da9f9e608f1729294a2be52c4fd475d4f514f27a619b611332410e569ba1f614a3e97a30c2b4b917537a5f4b68998b394e30cbd27a374f538cc70ad0a399e2acdd0931ba15e18f2bcdd33c374f953c19e7da3a30c1ba30c5d4b955c579b605f90e27eab8c74748f9471570c52bc324c70388b28ba1b4c506d2b46499e0c52bc5ca3e04399e2fc4db1215e29cad3754f3cc51c4f86d8de8ad2da4746d166374c7024cdd47c2ca27c8e8f936d3f29c5bc54d432be0db57d3f18f2ee9e824c38a661b65683e4a7156ba8d151d073d4d3))
(br 174
(br 117
(k 9 17 0x508a996333c7d8d306d8a0abe26c5bcd341c58ca99ee292ab87b89b53c14ec18a30db2dc718af9a69fbca0f710754d7f171165306a49531a15056f0db2a6ab85b8c59fea7867a7ed1857ca799607f1426593e28e7f8c31c605b66c7d8d30b99a51c53d0d315f38d3f2b6034caf51cd0b3a16ec4a8227ab199ebb8658658b7051d715b4928e250834c9b0e32fc41cbb8af93f5b427cbb95360461942ce84f89b0a11c6438a394f2dc2fc7b3ecc707998e17e31c79a8e1327f8c30ab9473cc524594ca9834fc6f4b698151c6854f31cdb09309faae3fcaf90e29c142b283ea92638b9aee5046c4ec979302a386391d1475dca08a117ed08c0947147684c48c0af22ca30d490c4a4ab6850a823699e6284a82549d6742bcc511127a362ce865827d3d445a10c316513efaa923e84eb0a0cf3144fc3fcfb0f361c19e6bc4d8f6bb81c63d99ecd8464e30e35ec9f1861ee53c83aa63eb7a2e637a0e3dc13663a9e2fc6795f04db420ea284678a790754c5dd476143688a17e2bc2f55309b5dc7b13d59432c284bd27c31c5948390e27c7b84fd652ee5b89f9471a157ca999e3eb0215e314614d08c2b025e8a10598fa2ee658c09852f43064d98aa38a38a398a57d530b30fa1741f47108713662a9216e28418e4c9264aa3a648af862a9e05b9f6315472f453cbcaae22224c508bd0f32826d85cc2e49f6fc2f54109f1c6bb98e9f84fca08de3026484f8af96d24cc741c7f855c55d774f45dc694799776245dd410e357c38ccdb020b75b4c0ae69f8ce8beaee55cbc8ce9422f2c08cda22a399e7685185f85f97a3247b06856d5045059514932ab296e0bd3fc36d070ff32c1ec4397e2ee0fa5b56f2ae292af96e1963dc5fa9e17e2dd3f6240d2b98a09890c49b634a921b627e3eaca3822ee5953f28e1071fec4a9238a28e34b0ac08e28a493f28e5dca99660c558c4fcb36256d264dd)
(k 8 14 0x6485c99ea78dd22623a6d9a60db44c69847cd330c7f9da0b928e29e2bd772ae6793f38c23e5b45045e99d30247cff11153ced1a61fe1ec1493fcd115e2e53f05b1267f82ea26474c50ed1a23245c92a0d2344648a11f4cf0ed2ccf303d865a8217b504348a0ada166c0932132132658a35dc2cc51aca7f9ba0bd07b2e44fa9e09f29e6784c9ba898679867198e08703e9426797a0b78b1b126ea9e57833d491b616628c99868d8119b2ee50595177266b69322ce3cc5185bcc3a9253cb1af6c49ba7f8688ab99e5c85dd4f38cf7))
(k 8 13 0xeb1b1302524c50db32a3fc3ed81524719923447d1ea16327eb28f73d41863154931c31cb1a826d86884f8f73d45c9c609faca7a9a656836d4918115318aca883a82186192315575f4eb2741fe44c2dc83ac6b987f8eb284ed0b9067a864fcc91a28e859c7c847c5f9f24fcdb0a51a63e4f319e19e28433ccc92655ccf25e14769d992f63686f45d5243fc6799619619ea48fa7598a08889331c64d493cc33cf7023cd31fe08a638f71b42647b8ca294f511338cd109f9b6027d3f16cc73ac5d8a198627e50430cad33c30c15f3acc751c6787a9414fcd30889863fc2f2529ea34cd13b56d)))
(br 174
(br 78
(br 117
(k 9 17 0x18e3025b9b62fc6182dc469fe30c1849f17e658d303fd7b0a117e5b9960e22a64d8285071473fccb0539425babe1426185b81c5813a42dcb30638e20de5048e96e509b617e2dc2fc2fcb762c31c53cb73ec0632dd3f20e599a65e8a395f1962cc538af05c98e53c539b610e36c4fca798e2bc619a61321e66d8731967f87f8928a71326d8ab9865f8a78bf2be2826596e18132c8d0c70f306931cdb284c5474398cb1834fc27c5cae628ece8ca94744465431d7755ca98ab8311954454f0565a51253d0ab99d0c4889497843fc3065cc7b2dc2ee5b8bbabe34c9f15f4744445dd57186222afa9e12633a3ccaf17e23a7d8cd8d30d3474a304f8fa888bb8af93e5ca8e20e1a6a38f754c306694cda8e23a34ac1973336ca8c291d57d496c426c6284d92533a314af1610c5494ce97a24a28ece96132c88ad20bb9361968e8af91e5b85dc8e936464af1952fc09f134b72e42dca118428e65cb709b17e30a5babe16e69831d5f0af34c1651104449f164b70af9362dca115f1852dc997044fc7f88f05eaee5b81651d2fc5798a16e27ebb89f94f2ae3fc6155f27ca9a32c09920cb204648690c90d22fd113121662fce90599b630c30c8d1920fa2ee674490c910230d113125b8524b70b334c9902fc310d2d89690990991025b86917e2bc49315950839d227e0995049e94f32c57c264ff27eb987fa92d88a10c90d2102264438c332c141204b71861662dc99524674a1125a905799614e2bcc506293236cc70c53242cc57cdb0c53244697e2221664684caee624b719d08d3a4a1604dd)
(k 8 14 0x314659d220e6a87685985f87f8ab1ec3fd3f0559fe5998a04fa8254cc541c2e45249f8b33fd5f3a4c71070618e20b94fc55d69314c70c72dcdb0618b71b6a78648810cb222325495dccaa82bd9360fa4c8598c3132222264b757c3520d2c09320921863cb3a8c84c84c8f21562dc1a499124655690790439323a469604c53fc3140c5504cb16e16ea7861af67fa262ecdd04fc1562fa0e8e8578c744c20e6d9727483246d3cc7685f83cc18e349b6a7879aee578c3374d302dd1d41c4486386483e82b96e166c0817e59b02469327f86a8ff1424d9ba2d25e86a9b62e4f7))
(k 9 14 0x14e44c688b314218a5c9e617a17a898a118616e5c9c63542e429e2be83ac62cc9b0af0a30b33fc24cb909308b33caf1e4292598af2fcc53a412a2e412a5eac62ae688de186558c53b41f42be679193b4284284db2f417e6d8fb1da6280ff58d732ae769a218a36cd51c65d833d472b23442f42f4af0cf2e4e3067ab228e28e55ccf38c2f479a9e3ecd514f36c33c33c8f8b72f4ed0224b908718667ab213f19e798d50b93a433ced53c33d1320edd838cb92ccd30284b736c3ecc70b72c657ccf07d04d99e2fc639f62da5c8bf34c3e834d3f28e7d86390709f2fc674c71ac7d95eaf83e83997e28e7d96edd857c6d8af93657d4733c33c30d5f21c8384396e1594217734c5f9071fe598af90729eb197a13634c30c6791a748f382d9630f318e509b60b72bea485f8234710f453c5b79c1e628d3f29208ea390e678638c316e0b74fc838b298e6d857d4f0798a366c34d772be9f8bba8e67b761a631cb3314eb))
(k 8 13 0x1361863dc7c8fb2ec18a7a98e0c531cf315f1f64d91918a638bf0bb41c1361e4a09fe578654b10c717ea78a50a59432b4ff3dcdd07114b08e9f25d829d4b0ff2ed7d11d18e9298a3dc15e7a8494b915a35452cb316f296648a59252f458cbb3dd4336c53ca38a78634b96041b4c73cc53cdd05f4af1b6a78c347c3748f85ca6649431cc306d8893747c88fa7e539ea09fa3a6d84fc2249e94e6d83995627a4cc9316f0f950cc30892f4f541cd30409961925e8bf0bf314618249113742bc314a717e57cdb0c70cb2e436c6e97e22261832cd3161604ce857a86444c91841471dccb0b91623250710721c1b6838c923c4f83fccb1ba53850cbd1927b85e8a39a63743751119232cbf1cceb)))))))))
(br 123
(br 156
(br 131
(k 9 15 0x2e6504bd3d40c650cbb0a19765b8ab89daba54ccb33419e32ccd0cd146574659332f5591570b1996564bb99a2ba2baac8ac8cb334b197219a5e8504b72ce5649189e8ad54c564116c7aa62dccd141179334cf15306149d54c30a24d532a4b1af2122b285bd2556458d412f4f534c12526646865aba6081a67797f24c2fd3b1534bc34c4896e5e81f4539435dc2fc5b8a94ec21caeaa64bc2ba2dc8d3cc2042057916e588a194a669d602cb5a4e98d12a2a428c5284c9413d4b71dcd305b1fc54ca08ca14e508a995d28237972136142518ab8a355cef26a18d265433d414e5d8c70fe758da0eb49454cb18ab5e4a085c963574a91612a62a630ab189d963504990c29655046f244bd09d8a91225e8276a995723ca194e514ad16527627612a5c8eb5745e4274b913b574575591792ba758aea8a4c98217259450ca115209b514a193b61c1a6b2a4a0a129d5d334db0af063aa67a8a999a2a61326987c9632dd4503e9634ec5081f4a90b3a765dd351452dc4ed632bc2f46089d8db2a45b9d61a666aba1535fc2acbf1672b25b85dd4518f2dcaf4cc2fe5dcb48b76242ba9d95215269a820f55bca093350cdd)
(br 134
(br 154
(k 7 11 0x559522cc584698bf2454f2ee5bc58d793ac53ccf0bc8ff1a52f209b5e4a553cdb19e14a2c2c082c64da9e29e33d535e4eb3043523c8c103e89517aa7855ca314f1e45eb7a0a353ca95f4132d28612c252829e52ac2304644a9604dd0db1320c7374a115a29559)
(br 161
(k 8 15 0x3acb19ca7299e6db625497a3626eae6d88fe2eec39c93357d0a78bb8e758d7d6841ba32c69afa2d666b321a91573357d674172172b1afaca819a9d8e758c334caaaec881b6488dd5f45f4bb96b28254ccd6340bd53cb3afa2d636c3946ea763fc30ebe9ceb1b120e758c0a53cceb02a5253accf0bd3341bc7997d2bc3ace75dc33c5f41b66957d66c33d7755c31a5f44895e73a9e0929825e8e71967f829e679ca3fc39c6a8cf2e5955a41d62763acc10af354910eb0993044e8b11ca1226ab520dd634634c10bd5f4a51412fa304c399d2ea6682ec6794a15e6a8b1655610b90cb3342e453ccd13ac684c96b24a5e8669635f4494495772cc1aab18b36540f6668fb67559)
(k 9 15 0x27eae86e8c10eb585771615ac172be8bbaf22fac099518163d57177182584b98bbad62f21c6bbaae9d828cbd1ce2e46d8cf0db304584c28b0b026e86e846982aea9e07b3342ae6797a18f33c9d98213b55cbb866aba658574659822f463471579335530a354c9d99614a608b90cf2cc33ccd0b31964ecab39414e2cc4c9d62e41326597a31ce71631d60ab21ccd0af2cc639c613b1b9302a7afa2fab4865941302c285a4690933355d3741e638c99ace5cc53d6f05eaf231aac9335ac32c39c9d95937439cb90a11726a86a8b93041726a99aae853c9d92f0b939d7d2d60eb19e728d56542655955cb765c1d67295d0952ba60872852a76304304eb55c17955c63ccfaf2ab8abad25741bd633ac7f9961fe07d32c12ab197e284284bd3accf03a2ae9fe2ba758d229453d7d07f8eb5f4ceb026e95213332c4e83acb702aca9294cb394126728db1aa6080bbac665952758d5234b90d50bc9d658c374728bc9d6beaae075972abad20eb1fe7385dcdd0d54fd3b17917d2f2758608bc9d65caaeae83ac678a316e2fce50db2d20e555d5d3045f433d632d217eae985169304dd0ab850aba609693554f26d890a78a933c4ccb30b598953c17963d4f312ab9532ee608ab98d17a27459ab21b61812fa1b36356b24c5ea9e0bd53d53153564204cf05314ebb99a15d13f15d28c3f8d2aae5c98213f3542b8db24414e6099a19a31a60aee19a7c854853cac946316575571b64d9ba9d832ca90be95d2a4dd09f94f24c54cdb14f2d231a5e5811a5584bab1e1b69d84a8bd5dcc10c104997a5485e9221d44a9720a922c26c8111e29c2a44d96231e2ae53860a9e4986d893244cd3acd3)))
(br 146
(br 102
(k 9 14 0xab11614e7583fc91ad2316b28b4824c33d8b52d6517767433d753ac52c9f94f2ac2ee758b70eb19e7989f956ae9521562b217f2dceb48c7985583d8c12a4cf26c5942b2ce96505935a5948d2f431e36d4b167564abb320bcb369d862c8d5642356557419e46811e6daca33d5716211aae94118f53ca918b13a06b15229c478b59663058b2345641d647aae15d62d3f0eb5bc5a54f1e5c134c2f2de8564891222840b2ce91a1fe5d45958d3222eece952ea82ca548b29022859d32211a2763367faca354595410a95dd8d0bb90233ab2ab21bd595797041d6c69750ceaeeac8234b715e35459cab9b6b2b322c62fe6bc5dc7f1821421dc1dcc10cf6bceb122b2b5aa18608872a44e8549d615a26c759022ba4486a9412ca63d6907f1d65086a843aca609b60c11d650d735dc31ab589f8c11a65ad8b2f21a6b78cdaee2fc0b7574ac91a2eeb4ae69d85e8578bf853aeea18a15942849d89db16ae86d8234bb8bf674bd16eac8754d6b162f56148c2240f63f9422445f82343d942608b59762dc204ad16229e0c162d652a42ed7733cef)
(k 9 18 0x614d30812b40d32358d14a5493d185274b90b706f04d8ef1a43f85187a2b81ac739362ccaf33c2dce30db0bc989159674db2faa186d86da665b8c71893bc9d0316b096323ca19674ec16b59463d696f45a5a53d459cb7ab21694cc4ca9e02255726d3b04ca764894f2b213f2de598c29127a93a09926c26d8b166759a609b3ac1891a4eb1431fca31850b1b5abc8285435949a89d8b496550d632fa5946a55d2d2c48c4a6a348519655644d4a536c2cc29e6d8d4afa565430a199e9a9ce1692bc594b49ea294e30bb8ab95d2b273a6a638da04c92211a624b28893d45c9a616e38cae9d61563fc1bc7f89316e759961fe0379462fceb1b4528b915e678328deb5e31203d6bd651ec558409720624be87a37b7a6944e85a46f1b40e2c48b957448cab1a453cb1a82294db2a4bd0588bd15621d3b2b20634a51fe2cccb031ac0aca54854aee5649a95d1591b4604f933c8d0359362ba1b4a128612326cd314e0ca2844487f932658b32f4eb0b30ac89150cbd13a0cf50c8d16e0b33ac9d9a673826c50cff29e1a915ab2a763482a44c8d21a631a9a95a4f58101a4448cd9362cceb0b2a867f97aac87f93a1571ceae8274692a4b90b49f25e4ac853cad4d4a536cc1063c8b17a5c82742745a48d634af0912f41165caba2ba60a9e09b3e40c48ae4887d15ede97a17a4e86149d09d3e4244c28f92343e4c16342346085d8224691424e8779824d83bd2318257aba9d84e853c8d61431ab2b5a30a13ade9650b90f4bd3d4d5))
(k 9 18 0x17a2ae728c70aba761eac69aa30a39454c34a5e8d559434c6ab1a18d594dd2ea7a8b2a761c67f830a674c72fa728eb2ae58ca997a3d44ec9d1651ea568b293b3042f4b936c1d65e823ceb172609a61ea30a5e9aabc9321de17aa1862cb497754c52d6716555cf516917d63cb7a763fc2741ea6d8a993b3bc1526d9d65e8c10284f5274d55e4ac86a8ac95718e1aa6d93a2a435411e50cb936cad654a70c59de31a0cd18d25463466982bb86e9feb2a8631a7a81aa519691771ba3540ef62cbb94e66b1a33c5d59f3d55307aaa6b1865c7aace182bc85cafa335570664ba9a6668669c619a6784f4c719a72826469b0a31a26426565664264e50f54d4dd0614ef2ac2d2c2b8219a729aa0da30a3bc65d8d26a316d2b925e84f4e50dd664594bd26a60ab2b58be8304931ba7581ba609d650850ac62bc5bc5f8b90d53042dcdd4ecfb0519de3625a463aca0c75645497a55c2fc5c85b9ba13613219d26d591725b89a8da0fa16e5c9525e8595a90a15641424c97a0b72344a8a908f264e50e52e4c13ac3046e8234bba6a594bd3fc5bc6555717217a7f8bbac65785e833ac5aca142b988b0bd1aa2dc7d3bccd0ef0b76241424d8b909d15e779aa1de624624d530435415e28d352f416eac859cb76a4c109b16e5f86087d30a549ba0d51825e49b2ce09966c1fd672e4d30ef0fa29ccd4ed5d))))
(br 162
(br 131
(br 102
(k 9 14 0x3cc15e798bf2c66a83189f1e61d635479b3a3048d05e49b3cc5999e13630456426c4fa6609f26cf3354ab15d1963ac598cf06091a798fe0b13cc7584f8c12346785ccbb3541aa3048d2ac116b5855a6651c51cb32c64d85682cc4dad63449136d6d0eb09f304569a23456d1161a2bdad6182ae8b53cc61c234d116ab185fd6b0ab2bc65a665e47591618c635ed6529c2bc5fccb4cc58cb50d508967460aba0db5d4609a21a2d289995d15d316b58ae96b2cc68adab996e0eb61c6585d95d09f3442dca70b70b732c8b15d15329ceb021c6329cdb5cc61ca38cb2d62d65ba66778598f30b52762bcb70d114e6d8578db66c2bc16b5dcb713b2fa4f95306a95e79b0e16b14ec39b62d82d62044696e33c16a5b93e5d815a6896e2ec679162ee3cceb05a9e65986081e4a7142bc98718d5acdb5cd430a996b2ac5b8b58b90ea2742b4791126d8678b10ad2ac5b8478f51564096a1620a491ec795619610255a8e19611e3b9e61965ba661aa3055d07aad63cc0e65b85c90e6a86a83f91f3cc5b96211e2a68f9561660ba3549b04b2c4cf22c36c5382dc812b4468b1344d3)
(k 9 15 0x698db30432c284c7187304dd0469826880993e46d93a5c85889904c95e1b6639af18eb59872dc67847cb134c793742e49107c93a13a3aca70db5ac5b45ad3514e0e616e5392a6e859cdd2da1ba3089d4ccc109d0c12543a8711351a67596ac0833c264569a61a661cb7374458ef32c638ab05595e5b8569a66a83548d040af2569720ad2e46b41e6579f2234675492da6a8598af3449111e21ce0869af619636c699de2e61a6b596e50cd50812862342647589534cdd07c9325c93a2c650c15e50cd53cc2e4438488be90211e504b716b2ac2b48d0b721c4c9ea6985b9d65a89a96d19d5e4142a9856af2538758d32d41664685995e36cd10a19e636c5985c9a615e68ad660ade0af28431c4e93204ccab26cc70b712a0ab32c638bf26c26cd327416e4d96d1425a828e3c9e65cc5ccef065ae65b9632bcd50778b72bc254d32e46883526db2e11ad286aaf61b62ac659de1732ac798d52bc7345ec9547412a16e4d49f374264db08d32ceb0a109d3165e48f9e61b633ca30dd1aa998bd9572d6698c3ac62cc9b3055d0b995d16229cdd0dd274ba8990db2e41b65395a0559a615a679ea5a8b99431321b6264d31692c42d6b98931361b622cd30b195e5b84c8b59165e5431e42b426ca487d154504b59491f24685ac63c50d6b664d6b0e50426c539f2b69220cb2dc30e4d8d316b50c932d4d50568d30d52340fa6a89d95ab69226884c8b716536c33a4e8ad5e43746dad60da2b46e9a20b989316ed18d3ac69d86d8cf16eb585f8ab5dd5d304bb))
(br 142
(k 9 14 0xab833cd55743e44fc679aa5a86a93a0b19b616b58cab35459ade09d0f92d4990c7375a50b18b19561ba14e6d8eb5cc32d3365c2b4ba96666868d570b35bc3e4cd0fb29e3e436d6b6942aec092a2d669428d571e6ae98216638c4e83c8bb9124fcd51f21126745699a15a2ae2b4668f23546949937460430230ae23e4668b30b592aae9820ad374ab1ce2ccb39ba2ccf31d6608e30ad0f3304cf0ab16e304cd2345d43cc5e575334608608ad33c5dc5a4668f607d2ed3f0bb19a12aae99e2ba609aa2962ec6045d982132d2963056942304cd066ad6599ba4daf63323e46055d18d165664dd059ad62d6bc8668c1142bf9961420b72ec254c13743accd17932c0b568c9315d54c5197933c176574c139d570dd16a1f247c25467b1657409d574e759c53cae9b62ccc13cd1905745753f2d24e9aa31c2e4cf1961aa588ad0eb0cf1793ad2f0cf2b46584e9aa6485cc93050ae66586795a08f61c56865ae69785cd3f15a1ec38d7719e6a99a778bc859ad6274292b78a4aba334ba8cf35417e3162cd3f11e2ba5c56f16553d6b3045ac6e8c59821ba2c4264b5982ce86a97533a30414f4fcbc916568b5334f30cf08b0712d49f9aa19e2b45389f8da5dccd0a71922d4eb0b50b52e4f9063ca729e568b11326e82542658b574302ae91e18b5747c94e0a73e4c586d91eb58b517153cc155cd3)
(br 140
(br 121
(k 8 13 0x304993742646e8c92745c832c4e9ba1a62746495a35e9a95a15a15ad692a5b446859c730c26e98209d3e4b90e31d63e4b56040dd3043046e85a96668a3e5241a22e4c116a274cb04c9962d43249d18216aa49d61b61b66085989d0b326a609ba57ade0b91a24682862ccbc9b66085c8910cb304d12b40952e4d32742cc5685996730433caf3754b032c2cceb1362bc993745a8599a209b2d43743449b23427c9d03593639c26d1f25427426d8b09d5e4eb16b2bc264b582bd6b26cb33041b612a8f84eace2ccc12e55d)
(k 9 14 0xe5050982bc8b316a2f22ee599690b33049d0ad5b42de599770db2842a650af26684685095a3744e87047caf2668bb8bcade2e4699660cb34c2549a8ccada6d8b69a21b609136cf9199284cd19d19619b36d810db5955d026d5d1b5302674cd24c2cccb0ad16f166469652ba579ca16724c1acaf04e99a3fc579666e982b587382d4d333c13e33cd31366e8b595316239cbb0758c79426781425a8bc94e75aa61ba2f2678a9976344a30eb153574e70cf3165d414e7c8cd1a24985d9ce699820509d6a9834cc1176739321f21f247d531ce33c3e4718e7284cb0bc9a62ece50dd2745cceb1813e44885755930458d8f39c2fc78cd309d0f9335b30dd19ab181cc990cd3457318116a718698e317934638de30b51a6d98ce8c15cd5d5dc37434d7916a344668718d35754705f9461f23047287c99e1674fc579bab986eac62ee2e4669a615e71ad65baae1820c1374374c92745cc3749f96760c374658539821ca3049939c6781ea9f8af2dc31a9f99f0af59ccf5ac5a4758dd54cbb08d1820c115e6e86e9326d85a8d11651752ca59d9b36c1362bcdb27cad0c10af3745a81a26089136cad3fd4b0ce9922d4274c105796b33ce50cf3442d609d3d4b75dca99a60911ca568ba932192ce8bc9826d8ce8d08beb624c81964c8f21324e96e2ca15eb484c8af5f454c8b09d3fcad1826eade0b59f25b86d834d770d12c45dcf92dd750db0e51f22fa5d5492dc5d0599fe2d23443d9b60d32c56b0dd13ea997707d16a6795a04f9b69982cc4d922234d115329cc133543))
(k 9 15 0x2ee39c574db06696f60c5b4b7ae632eb196e182176b1af62de36c36d731735dc4c5530bcaa6a59de0e55dc39477a621deb4859d35304304d30cd16ab681c4ad0b71a6668a98f51772b4891315b40ef5bc9d0ef0b72ecad141334b6a7e2da609aaba8608a30bca624fc27c2446a94e3459b34c4c49fae60d54c4374cb1b60cd5b47798216a5e4668dd18269aa60d35cc1de3946e8d15cc5ccb197e1ea334334d134cb75dd570334c71666e85d86e8e532c668688dd0d1334b69820dd1825d9aa468254bb4c4d51a21767287288933434a398264a35bc5cccd16d58cdd0dd0952ec688cd0e6608b18b999a5996e18233459936196354688318cb126669de97860860b3a192304344344c117f33a5b8d55bc5046a85b860aea2b4d13343043059d17f3fc9916e578d51720d1304cd57415a668369821a2ae8ae9aa4daf6141122304db19218219aae9ba0db334d55b408d34473859cff14f2bcdd3042bcc94d415a398d10a784faba5dc36da53049b14f0b7504ae8ba9a22d25a99a0e62eab78345753343055d2e4d33cc354688c39661923456905c9ce9f8dd05b9a2276c398214f0dd344c16941a25d8649aa15e6e86885d9aa17328cdd2dc3046e86a95e7986e9691ca1ca609962e6394c3966173654bc8c10b9b2a304bcad253cc39b61a216e7a85b97236cd35bc2b25c5a11a12cc34c648704ad34437e5699d305690b315e15e7f9baa5836c0db705692b4394c116ea785cc60ad2bc85986aa7e5a8bb93f05993e1ba4fc390810c216236c598dae095a0870f327ca992611a7f83a89136c5ccb7304d133543))))
(br 174
(br 102
(br 146
(br 157
(k 8 12 0xc396e0eb2dcf30b70eb3ccdb1c61aa38cab09f9b64d86d861c5f9733acb71c6d289b22455ca91421aa31a7191a1aa23448ce32d43042d4a93ac156cd8bc9aa3ccbbad21361aa4488d2c65fada04e8a111a579aa24638c9f0ce9aa5f85b85a952196468ce97e24650827d9b23a499d615e1c64f8b71a52fcf35ec1aa234af12327c5a41fca12f422ca916e30424c5097e1420fab49795ccef06d0a71723c88d0a918d694336d284fad2c58b0ac64785848f3164e8ce8cdb164482fdbb1bb27c3049d2c6b38434c15e4d3)
(k 9 15 0x933cc6d8b715613e3bc304b49b61427797b5fc79ab20ef5fccf07998353c67aca2460c12bc1829197a32cef0919de6a8bd9e62ad7752c0d324c34cb29b62b291a965acbbaae17155c55cc98b30ef1733aca79b6cd8a79e648c5c4c09fe13e13e17a3d9b61361426786d93e316919de3cd590ef0d51b6abad69b83164f96d48c778c08798f60f62b8b683da324f877aca6d86d9aa1735b4ab0d0ada69422d711a53165b569045ad2ce85c88b604b399d166bb8d093e33c558810a92dcbf0b89d6156bb875b0231c5ab525e8c08d516333c798ff1dc55cc18b88ab1fe468ab98327c234c19821b609b27d2319730619e77b363d88e96e2da47434c5c4a9604f30b1b066a8b99631193023bc62cd30d316eaba3ab58508508d994f0db6047fb2e2cca916e2ce698d9ac6b29269f8468a910230444834db111a204608a92f4152304bd0b695e468ee2da1123045497a4987788d2f61875b4d50ef5dc7594215e16d5fcb305f91a6085e88d126548b69331de11a5eceb28413e918f316634c3acc133c2dc8c88d0bd34cb96040d3235792f608d66d6d0469722cd8132c3cc698509b619e468b70932cc0a12fc62c3e96e16e599d607b6a4db09d34c34cd52f4474778b711a3547995e3066bc2fc79aee306cd94b1a62da59996d58bb8ac8758e35dd7f08706dafe4eb021b36bc13e608eb52cbb9875e434cc38b70ba9a660869a32c5866d330ce9d636d230b511a18e549c618b27c5e48d34d6d55d47))
(br 106
(k 8 11 0x49867956b99631414ccd798709318714216533c509563e8838f25a4448fa3049b08d0cb1c6448a1123182224b4a760b62745fa7616c8903eaee508c126d9d5ec14c47c5dd871f4b88234b72465b8bf2246489193b19e5084481e52326c29ce35dd9d133304ef08394ebb916ab97a2fd69224468449821963c933053b3a63429cc1107182998b57342d44d875434d30ab9762dc6345cd3322c4397955c8d0ab15e17644ad2136524658892d461c21d692f40b6539333041f4a48b53241569f828ec39de918cf18205b48c8d2856d)
(k 9 15 0x13b33a9197317e33a5dcd317464c918a393e1d65c46049f4fc1ba4f8eb4ec3ac26c5fceb48c3564f9a62ad770894741b6b984999e374698448b93acc1963505610438b75dc1025b88c87d2da448dd5842dc2da448b75856b05b95216e408a114716e3fc89674224584b4b3a2ccdb0dd0dd5844cc2e966559961b60eb22416a57a8e1d69f848c4fa9223a5953f55c5dc504eb32cb70a49331d6d28699961af30e2acb765c2465b9de17755c65ada47aea01563eb624685c87593a6986482e4eb6c4b708d5b41d6d88674eb19ebd8ce8cf34c6856d142548ba1a212348c599b61662fceb19e50854ca13256d23a9f92309fb2ebb8869d66742ac4fc9f33654ca0ada0a65c4ce99e5487593327e2daa096e246172152b6a7e33cd35d44741025a83ac7d0dd274b711f0c38ab1f4b72e5a509d07593a374811693446483e972bd96d584f303bc26654d971f5a91521776a499af61336a56d16d2fc0539122a56d36c32e69826c89152b68a13ac13e75af62dc5389f1162fc890771964685d8a726622ca11771a6549de2eb3a1b633c36c558cf65c36c778eb2665b8a49a633abd84fc9f2eeb683ad7b1332e2674ef17734c48c32d9b5b455a8e0c7284b6aa6ba827c559ba1873ac524dd08fa76d2855a8e4fcb71a534c1164f89f94e77815e5a59d224276539922d56d5850716d1652a42a41b6ab93615669a1a0a94357f10d5841ecb097e16634c48c2a6aba964dc4353b27c2ae10d55ceb27c930ef2f434cab07f1d617548d5717a53cb729c4683a85486527c3685f9a91ba166b691217e1962ccf31365b48d3442966d95315909b8ef26c698dd6044fd7307295634d775ac2a64f8549562dd0709d11a181474469262f65b4a10a394b2844f88d2bcf30cb13e26c498b69e60c927c24c4f9e66985489f1363bcb69b62dd574ccc1)))
(br 114
(k 8 16 0x918bb95e0c48b959d234ec6742e5753121c42f45f9522ca4c88d133126739d61a23fc0fa4c9ba1b65c8c08811412e4eb0b533d6106bcb9a7e48d3b5ac1b611a578db176d48ab17e28c694ec26d6104c8af07392a75ac212a2345ac9909b36d3b6041561b69d826c692656b04c9ce5b9720693fc7587f8eb60575010ec988d07124c4789196e265813ac36cb90ce97948c5c9531469daae1722ca9d84488d0b92655719d5d55930428c448b5ad21ce434c10af55c1612bcdd18211223e4d91916e5cac656418547c60ac2a782e45485b9323050d0bf9ce16ea38cf5d40b5434b7584eb32c312608790c12dc2dc1b6609472d257a9e2f62ca77ab218212328c48d572e44682fc3051f2d2bd855db32d6c48ab91f0b76252326c2d2246bdad655cef4ecd5)
(br 96
(br 142
(k 9 17 0x4ec4ecab09513e798aba8e0fb4ec34658d3b61c4fd732dc4ec3553f17a2a64ec29d3b23e5c847d3b26cf315317311e9d89f93b5ac8713e498798bd5644ec5c9332dc614b6a8e6986984ecd3254c910d32c26c5cc2f43ec9526cd533c232a996d05a9263ccac8518cd92614279a7e152a9811955c9308d3cca10952a44da96678b716d51c54c2f54716e08f66c7995324cd30bf19230250a760509521fe86a962cc2cd4727619e5e9967583ec9293616d1a413f5ac6f6a4a102ad250de4d85ad8524a4784cc9b037b0a494219521f63994238832c6f16e156284b1936136998929661616144ed2516e7d9121721890e2c294224a13f29e55d331f6c488f89d8b1851b16c4a7e276a7835e9f90d625571bc9b05a451b169f91f0870ea4ccb911f2ccd30bd27627e59ca129e2e64ed5726651cb72742244e8b708913314766ca15b41d423e4e936699aa0ab942c48c4ac261458c302ab9892a46bcb996e2766985a56b2c28c8de17f60417f4658116e509730d316e26d574cc5ac8c8b5b127d92a6d8798b3893093254285572ea5484fc7f28e28e468b35b40f32754f09d51c494799661661666597a254624ac947196aba321e64ccb99a50999aab18b32dc23e4a88f85b92a5c89d8ac899b52a785ca8e0b951d7523c4fcb334ce7)
(br 127
(k 8 15 0x2da2d22d64eb123123d89509527c4944aaca0d26a4136348954342ca6d89d9562765bad65ac3993311a558931612b25197e146584cb05ea7e51c999666e84a82356b13632cdd3446784d84ec9f2ee17a36d250dd6244cca3afe358b68b7434584b291e17951c2354f0b517ab099614732d751252cceb05c84a97e8c96d09913a4d43f88d49426a9291e0639669f94f2dc5645e54f0b3126a3afe09960c274932c62f65999616e2757539c32c2a48d16617e0d22343b93608d1dd6d16e0b72641dc7f1360d25ed890772653b2964693e2da8fada9d8b6ace3b8651360d23584e86b13b132234b38ee0d64db025482668698b15e0b6b389aa3ec092a13251cb337407b26c3124658127c951960ee0fe4f89513b23e4d93213e5984f97227647c9d36c05f234b38de2d4cf1731660b35948d14b32c8f82d4cb0710b65f83985b2dd3b344f3)
(br 117
(br 192
(k 8 14 0x11a13a5089f1de4e88d5e4a39532eebc86d942388738cf62c1923d88d1332465097e13a4785b85b99e0479a64e84e9366d88d4342dc4f84f8c59ce4a8af04797209d1bc9b36c36c4a9ba14e5e84e96a17e2546e88f2656108c92a2d44642a4bf0e762c9d0595192546e84cd19274a107b0a1275790a92f20d64a81a4a9132254a123424c6e83793a1a63746249d36c27cb709f2d43126846f16e46a1a132599e600de46a8e4d89d96e28e4f8599ce698598bd32c2d45484f89195e1dca391a67827c4d93a1525c8b31321de3a813a3d89f1c4a136d250c911e0d366cb28c92ee1de3255321c3249305493a2cc4a9e61de23c1424c95317f624598c491e348c4aca6d8b70478de2542544e8b53244eca9ae62a64d4c707f1422a44d9ba4fa0e0b713e3a84fcd316e2ee64865c6936c1de0ca5499236d531191de4f8d999739c4fd8927575)
(k 9 15 0x20e31628ebb8bb93b5a59d1773164eda50e75d426abb8bdb1653d710fb1ba0c59ba53b361b6a7933196c48bd86da6632c1a6998cb1ce4ec9d147235790479b634d532e62349315e11924c4697328433c08d33d8b48c6daca09d4644694739c28e24ccf32c3069996e13232d3b2e46843cc32d775c4196bba8e0bd1475dd9d2e6cd85e8cb62432cb919b1962eeb9aa614734c36d1916e7389e94b27e33652d7706d9e6a78cb59413224c67b3639c264cd9b61b69983365e9de34c73a8e28e2f4cb1a404cac23ccd366c2f4cb4eda904790d55c434cb0cf28424c2f28c99e0a93cc599964685b8a391a7386585f8cb2353b0b199d1664683688d2842663591233a4c9ba0a766c99826d9b5e4234fb12528428ebc99620e5997ab689a8a11362cc27cb29de5ec284ce82ae4f8a79ce6985a8698a3234cf09b1322cc4e9a936d250c90bd34c264db41c19d55c9d1ceba84e8b5166284f366c28ece9771351a673907077b165b43bd7916eab8bbae69987984e88d1427385084d8a15e45e58d55c2759d13759519024c7394263883883933284bd16f2cc39c8f32d59))
(k 9 17 0x4f8d12fc5ecef09f37416e9184349f10d2fcdd04997e17648c9f0bf2ac24c8384e85b48cb704a96e519aa10d2fc6a88f9a279b9e0932b25b4559aa093434dd66c5e427c34879b36d48abada09f1e6cd82d6d48da1e6cd879946348cdadac58336c591e47d590aca3e66c9934c34c6e8798ef234559961a92c6c48624b5869aae2d62d65958d6a4690b4aca27d590d55b413a34946e78b296332cdb13f0bb27c5f847827d572d6c59a617e12613e8f9a6798cb0bd2ae28c55c5189559459569055c932549f36d8106792a36c36c8f86d91f734f30952dcc286d86a4db16e47839c9d59c50a4a1572f66a859cf32a61532744a9b66986a96e86868829e4795355c53ce736c8f93a1ce599a62ca2748f8a13bc1ce69a321b62666a96e13617b3549f1072d655cef1664686a855c8d39cb5564133624db0db46459423ce734c5587399e2345b8bd8b52666aac613217b27c34c953543f866cd53bc34ce70469a626c49834c950bb2345b8b66882dc43499354a31570a35e428d6917318755c312254d316e2a4a309d1deb4b0221a17330e4e834895435811fc5a458c7f152b39b61361ce264d32d411a3f8b532d3b2e44f4738b086db06354bb8cf16d08d6046d8d52ca2da36d1f3cc4946a8f351c2a47d88c9b63cc5b9cea782357907f16b5ecab90d6241b691ad228c2a4869e61ba1a236c9f03c8b51424d8a3354738778bd9ba4683ed230bd0d517abd86e8da4d87986d2342347f08d28c696a42d26e92510708d5a4d50d528c5a5611771b62ce6aad609b2c26e84d961354b58e75ec39cb506ea46ab81b4bd8a32ae5a4dd1ce3545a9e6b684f865c955942ae4348d16e1574345084f90d4dc9b079aae17eb49526e8919de39d810db09b16e234d50e72d4b94ecaf))))
(br 84
(k 9 18 0x6242253b0cf3fc2bc2764c98904c97ea493d09d2c6a09fe6e84ec891922cd1d0eb14707587d2f4c499e39c324db47419275a7601c4cf2f444a3a374d887117a17a5faee192a38e70648fa91823a5e8e25a8c485f9326e9d60dd48c21a6e9d60d33ad1d4ecb70b70bc96ec4972ab81d6bb9922e45dc2da8e8fa3445a8b932d7501f56503e9c63d8cf3fc2ee2285f8f60598fa508bf54ceb032ccf1660d224c65899234ff3448e82cc8d2765c86889b10e1f48e8ba9723acb50659320fa0de4ec1956d036a7634865864a763e9325782cccf09511a5f84696e1666583f9331491f42fc691d1192694c4ada4c85b4349320995ec7d266ce9fe1810358d24c96d1665f81f49932c0cb1f499324eb374f30b1a8201bca31c4bd07d1491691469d8378c49691f4bd1c4ba9b607126c2544399269a3a08631c3289b0a71362846f04992a06b2f44797e2a6474a10932cc2a63b8af0bc8e2508fa64824d730de2e62e65bc6f2f416e5e97e6584a826cdb2ee5e822cbd51c5b9a60bf32c6996a7582bc5f8559962f45b85ccaf6744907d09b15732c48c36956579321e650417a34b165b41e65f8a997a17a3e8b762413a2c8a083d1f431d6d0bf34a13a4c93762436c5b89ba6a13ebd843ada24b3a189124a13acdd0dd3441630d33acbd276c4972838a393b246224718cb0a38498de22cb994b0692fccb08713e26a9d8a396e18162d2334ceb0b683d88b2dac58368fa7584dca59261d6302bc8bc9a6a38ff474578b933c6048e8998eb06a348651122e42facd8c38b6a76c48b4aca276bcbba1693023e8c48b2875b12de8d2336b68b494709b1072ac43050b5e3787596952d1d1c4db024c659fe468af34525)
(br 90
(k 8 13 0x3fc578225610b3102928c093227e5b9ce33c26cd305b8e216e5081c444a3a32d61099089124992d26045910230e3e8564d319e388c0942928a98b7996839d61072642e44785e51932c2a66989f41c2f26588f2dceb0cb01f49d91d2dd6109f55ceb05ba762964eccb3fc5c9c66485241d43e88d48c368c5ad2798bb99611a3cc9d9750d358411e46a4a41cb909f89fa4a5a53b07b1252dc1ecb339cc39672dc5389197e4fc24c316166ba9264f89d91ab9859a3e798505752d2659fe0b339c13b48ce32dcaf3442465b827eb894234d1d028d3b089474b71f421a6985ec8384f8af48c8d1e417b31241d3b2c646862284b90bd0891f448c3a8991420fa838458bd224490bfa3a15e15eb6a464fc448f20f20d34ec579231c4bc88e912b4815e918f2284b926cd5)
(k 9 14 0x2e4b704916609b2245c933166b482e453ca12dc494ff28e52d7933abd8b79667584c8a13bccb1251691665c91d20e1812dc3025ba4a2f26580bf4945990761581264eb34c33a7787f91d1d6c485b8624b70692b2474ef1245cb9216e09b2cc0d64c871069284eb4940de494a10e22650760413b62507034d072e56102b9de625250929de34c715a4db0839721613ac2c234cb90db4745f97751c4f82fc7318324d3b0e097a2fd533ad073bc3acf30eb05f8af3ac3d9e68c848c41c9d9472ae4f87d8659a51de2b8838838fa5849f14f0cb525195dc2646c57709955cba961474eb2dcc90838ab9de1422240b722430a91a0e24af607d1e448c8955c2243c9464d8112c582fcef41c57936b4a7620e22439d6905047b2842e6999122e631d072dc5a42e65ba0ebd8999731460e624ca98ab8c71f42849541cb484d925092ad23993318528c3ec951691923e91277819647d851365244aa0e69a3a6a8159464b755c3ac5f83025faf617e605193cc1d67394108b1664687f8b59668c9963026993228234a5ec234af2646989b41c32c798578952bc39c7d13ed294f0408fa0739023eb4a34a4c9d6604b70f316e264d305f9320b71f4af465610348759962bc32cb3264246839760599d607d32cff264b7142c483e94f07915e53c9b354dd))))))
(br 165
(br 114
(k 8 14 0x1de464cd1592465c86d93519e9894f0bc9335a4b2849a9e1b65954f464d2853c9b5ec77ac22ca2f25858d1ba675590b91fe5642a50d5d41b6bc8538d15d43bd610a71a2b299a6082ad750db1562e55914116f28e5dd793ac55d3105a9415d45e4b091f464c4ac608fa32c695753ccb0b915926253d7b1593bcd50a7b0a59431e5ed651656245058533a2c643466aea5482b45e8cd58c2c25a4cb2caa784989919d294eb4645dc988eb3bc2c65a4a90b296931254a9ebea5e1b611f6cc578b29b6b19310c696566c2ca352c696136d830584c495a264db5f54f075975065a9eb28a7ad2d98b18a7ad23ad7d4bc2caa799e17d196738a526a15e2952f5dc23c5e4cf14e2cc2e46792629e5fc4c97919e6dab20b35643ad790b54c415e688d7b0ebba4619a3041327195e1824d8488ad17a17926cc136c26ccf3fd43)
(br 102
(br 198
(k 9 18 0x1c63bca92860db24633cd30cf5ecac93e48c58891aca5dc2bcff19ea18a19de19e36caba320cf50c29c778db46469ac22322d4548ef4bcad0a99de0568a5112ac9b614336cff2ee68848d6115725e3fc77aca3458709b0db24c5586d9a6a786d9710bbaf2b49594ccc105dc758c150c50d192ea7f8a79790d08ba1bab09755042d4eb1de978c792f0b0b1e47cd31dea98a785083cac28c8a09de05cac2a0860acaa19b6658244f911233c4bc67af60c136c67a863bc5648d18748cd51791694cc5a8b49792ca5d5411a210e29e2e4458ee22447853c8b16a27e3b95a2ee5bc3f94f32c29e499a269822c2ad336745a4b29793046a91a2d22eea085996a0af4cca0b0e5e45954f0af1fe53c8b0b319668a86798bc9a5086b1ebd8ef0931b68c8e2877b020e0b666599d1230ef295b95dc382675430d1465a10a7996cd834c65b8e53c7a832c4bdd51677143ad793ca549a16044bd630ab15e3bc8c8f55dd8f5a45cc29429455aee36ccb0659b61c658c59aee33d8f5040a93ac77a5e2ac3ac1267995229e698ef63c1e428653d692a41e4b90548f21b4c11671de29ea1902172509b61263021a6499522041b4604a9102152609b66787a850d6f62c3bc5dc46a8657862c8d2852359525)
(br 186
(k 9 15 0x1960d54752f18b48c62d7719e0f316a9799627ceb0c148c558918bba5e25e568a0850aee798cb38c2d2999410cc9422ac285414942828e9966d8928eb33c1961963ccb50c1196538cf3ac2ee3fc4f9e632c929c6bd95208f0608d123cdb0d115a4f8cf55c51c2b4db0a91690eb55cdb07727c8f0ad0479265499e9287c8c127e47c5dcbd93e33cd50bc8be19e5c8558929332b4771651652925691e13e689e608f1e6c78bb8f32de438bb96f2ac8f9966985e468982354978439963165944f8b289f5642bd771472c4284a50d333d253bc24a4cc47d690bfab215955c9f0b4a4ac5b363464cca09fe6d832d310d13fcac9e61574ccc39255dc19956427d7749462cbbb0e9185a5771ea1c67f82d4d558c75a5e1772b29294133d431610c10b48f6cc8d1494564564c150c344344c14bc48c698b315633c494999b61fe6895a0689711f22a6bb90e1de3d94a0eb1a158d2f23e63c931691d67f8ab0c71795a4db32d19)
(k 9 15 0x2e62fea1832d7713e77879af69297d08d1822b4d1564a4892af22fab88568c10a995a1b66092f0c13ccd112f1e6bc8d50bb8ff4bc79a821de3540f613e609d66d8548932b234cf31670a109f12654b169186995618b48c19d26d235dc675590499e68e91a92aca13367453c67433aa48a92b55725e24664d615f415a304b094e2c21527992f53d650d31de0fa1de23c9119d2846097a434435611196b42a4152679a60f31663043accf2a41d679af64995918b48c48cef024c5c8cf13ed78ab1a654860860aae779b6b2a4ac08a782b4434c153c30479af2ab868877a9e5e52f1b70b91523445398231653cad0ff5e54306daae3bc36ca19a6156bfb8256865ac22f253d2f054a9e62c704998549a256869af229eb09e6be8a09793541963cd331415959d065d7d2b432c2b4db67497836d3314e60831e11e65b3a548d30d32ca6c4d2a9e2d4196cea827986999d584224d547421ac584358b23a36ca90d512631e4f86995636d990b1a5e1debb8db5e432c798798b333c55823ac79e60d16852f0eb1e6c192617a5dc79ab22863bac5a4630213ec1847822447a3a60b1e18f53cc1a826db4a17a2ca1e64643cca963c62cd347411ec79ea0db31eab96f09317ac5ab221ac08204c78c7a465e86a95e1022a4cf14332c2bc599e62322a4ab5dd9d49569)))
(br 96
(br 180
(k 8 15 0x11d1fe738ba865a3a758c58ff1aa4d8274634b50b5434eb0b521a39c6d9fe16a435315e42f21b63cc916f45282b5631634349e9720f33fcbcaee37eac9a20df8bd30a8eac20e75fd9313106a9366fd1d4bc475672867d855c3e577634c58b3865afe21a6355707395a4342fe65b0aba8ab8f30ad136465752bd1d05d4db1ba634a91a650c77a6218f5dcabab215e50cff4cc37464d0d1b63cc3fcb56b431ed68bd64cb88698b5434464698bba86b384d8b09a67c86d8ff1ce63c34d610b394e799a208cb8ac7af2c68c083cdbd23ac483cdbd35ac783ab4a64c3443e5c16342e5795945fc3cd930d3312b0839c6eb123bd2f6154f1650db0de92611e2745e9b64358f14aa78c7834ce724c08f63c9333c62c67a4605cb1e6049d36c1434bccb1b6529d630a07130a7597aac860cc78cb0ba95a8c8b39662324d9b639c6a863c62d4f39c18f26d57064d8563d4f36cd347525)
(k 9 16 0xc28928b0a1a474d310d4d41cd4756515967434d0d26a26a928b51545842d5871f616a92a7a1524d46149e8ab94f4d5712b21576256505eaca9786d8152b29d65e90d23a0eb4d46d91d56458d3d495bd03e4995847d94f16a2c2c48435612c6bf85951d4bc2844743cc918d31b6dfb0e5e414286a9e3e5570bb9634f48682643484d9591c4658b31427597a28e17aac8699ce36d1d495a5092b0a24a5e8c2ae20d31ba36d851f215334d0d11d6b4ceac211d58434cb510d55c47475a4a9e93a172092b0aac9716742aecea621b61fe18e6dac61febb8494d15642d5312b41fe4d4db13134c34c36c9d3ac58cd543419e7584ccdb0db32c67a3206136c7d89924a548999ce2f62f6c98a13546a468cb096a11e2eec99f631e99821a4988f2b44ea4a33a494c28f91524c9a68eaea1ce36c3746d86587d9ba50c5ab122f2bdae21930fb36d710b548cd31713bc23a16a659795d45c45c5790b566468aae0d1464f31930bd9792ee7f97a142b899950d590d129e2661ce538b50bd345710989e660418f21c529e6acaf209126286aea9a8c0a7a1672e436c234cb1e67f875879a3a3fd870a12ce34450cff29c33c5588c8869a6798ab873ace64c59d893cd8f0cb366979260d1624ff0659fea1864cbd1a2ac821ac7b466cc232509e62ae4c8e08b916733d430cf64cdb53c0eb24d2f0b91d6a19f6b289187d9ba3543ec4c9b618f61c61cbc9d623a7d8798e719ea784a9726984f4678fb3ac1366da9e1f633ca5172a188e832c9d3ac2b45e8fb36c2cec38a73751903749b3fc36c39d431e6a78d334453c3ad233bd610d50d30ad36c2e56114aa7861486ac24f433cc08cb594eb05ed8f232b0839c935951d4958d))
(br 180
(k 9 17 0x1ce678869a20c91b61a6bea9e5e429ede9ea18953cbc93d13167436c67afaa1855d4f1431eabcb1a1925e57506db7a2e45954f2ae6886888e94f37471a5e568498af0ad3d4698cf058cd36f4758cf053cc7b0a8e99d07a9631670d378d8f23ca197f16555dbd36c2820da8e87b0892acdb1c611e67b4a5e86d86da9e13d36cf5345250c2a1a15a6257d34a1a29e8bb98167433a998a79a64bca098947419e5c8a51b61b67a8694db475250bcb420cf344af28230aa78db1413628e863d631d618f2b4f50db475256f422c36ac4856af2a79330dd17aa08c49a21a22b42acf54958d07f9312b4648569ea1f43250d5d4cb0a09ba1726d8234b90b9474569a631c49486823525474166a094f37429e5c95a6582b4cb0cb3fcd10be9754c457992798718cf1a20d31567a86997a23a172be8bd08f3d4cf0ac9ce0e723cf53452507395734c2ae7a94333c34cd10a915950c698f5157324e32b42bc3ad2f075a3a4943d4868ff23a1121f4eb5d4a903e8869fe25e3fc6795aba93312f2bd430c4ac61254749326650c3d4d126c2f47591d4642c25d5530b923e474a79ce51cd332c32c6348d18f15a18b6cc2e58f63415a5cafaa78658eb2942e5591fe19639c31e479a68e88c95e1d632c578d3324f30931920d3286b18a195923443432d850cf2bd4f2e45c434d850d18d3435754c42e42ac9794726d1d354b5014f3e43f8bea9e58cacb4a674bd50c66cef07a91e31e5e9529287c95a6d86d856a863bcc911d1921571265ca9e2c45a81526d8498e73e41126d87aa465e83f96a47a4a172569a60d3266569ba0a3a3a58c2e55939c53cff14a23a6481fc928ff29e4bc2cd1d2f4eb1430b924a3128e8ff2f4db0a38db55c2c5751830db63c23ca79ce929ea26629e56961161504dd32c28626c77824a6d97a2ac5d9127a931036c5591234c9b4746e8f93549d)
(k 8 17 0x23c648f304c98927a4d55723227a928a4a5e2f24356132c0eb0b93e57b0eb11d3e4bb87fa62c499624a67892a6a7388c9351250a96243fc75a6a0bd2851932c2b49799223ab09c61ea08f1520f523c7597a9e823ceb5842f5594940f95bcb091f54c55ca791f2c273875a8e6583e4b91d6799a624a3240ff38cc943419664a3a2c63fc4cc64a3a56833cad2fa434435633441962666d95a15a3689d1a27a8648d10798f534c6487a9ce3549d0fa067a86698688c934c739ea2f8870d11f44882ac659ea4d8af1592e438c67a622626a95a1660699aa2f2659ce9889b15e1a27f86595317275a1a15224a32cd30659d61a6738e33e42a4cf0699966485c89b3551d2d575)))))
(br 153
(br 102
(k 9 16 0x382292ab9670a3aae16b41d495b414741c799915b55315720e3cd596745f454c27c5888caa6b8ada142ac8be87785b9a683a92568b9854d070db2a6ab8c39e6b68b8ab26086b433aabae2a39630d2942166488c11c326e694e6ae2ac85b4b8b361715b464dad2345897753d256041965656b2a609332c6a8779b631621cc79a61a6bcaae17955cf315731e3cc4342a6869522f46898228e1532a4688345472f4c115683850cab9ea13e548269a2568608dc8f56b44359d07d0912344497a6aada6942ac2f683883ada20e34d4367418f34d4f33a19d55c57a86564f30704f353c1b6ab9591eaa18395190bf2a42c4ef09f34c892b57d15907f8b11aac784358f66c2ad770ff0af3cc6db4aa78475a513eab81366daaecea4ab481e618166c326cdb1e92892892b1ebb8d55b54f05e4ad3cc3cc758d31de60834a5baee66c61c79b1eb6879ad62e6077122cdada5acbc97d36d571570c11aab68c7af22da77aa616d63c4f9770d33cc1262f2c79a631eb68839dea9863d5358c3cc36d6350c19363cf30c10c13cc6a97755c2ee608d550c15e31e659e63fc21a59d8f36d2553d6906082344f8ab305070892da234d52f455c4dd9d1aa5a4734ceb0231e5e49b982b88bc9ca1262b4d156433abb8bb9e658c50ca99aaa0b1a0ff0c79eaa9ad20db31e17e688bba1aa9ada4fc2c65dccb1aaa0834ca1ace5ac0ab41c65aa6b6877943069912658ce855996b68d68d13d450c838b699638e6aae6b4a8e342b998717e34d470e79697543cc3bd3163d9b2fa1e663d6b1431434c4c0b2e694f316e63cb585fd3151d7106984d95e32d435dc63c588d510d66c196868d35dd6d0c78ef34c2fc434d35b427c56a32a9aae049b36196bb8c5aa66888c833a9bb2e50d570cb942c08cb5c45dce55642ae5b8bb99610e1a6798d597f2dc4f8ab41c1debf9aa0cb4655352575)
(br 84
(k 9 15 0x53c131725572a6b889298928639cb393f0c79ba344698c396b18f5ddc91b639d570c9aaea9ada18219d4755714f16a54d351531ba10754d8d0dd31aa78a7827d251ea718e714720e262a988ead6698294698eb1c4569921a6c496ab685697d525811410e74fc28e5c8f50e74fc39d4359c1960ab41cf55b5530609d61775b44e863d0d2ee989923441d6869721892da608d30db2e43ac658db3251d1470e327c738649b632c689eaab82a6b69920ad41cbe9eaa4aea28252419686aea72864843989474cab366d85b4db31638c5fb1e17ebb86dad61e6738c59311b6196bb82bcff58c5dcb19cea1836c6082e4c134c34ca355c474759e61ce58c34ceb0de6586583751d1d658c63d6d55c6497e19d3d4658dd17e17e75a0e0499a63450718232cef54c58c58d0750420e5d4be8dd4c420e758ad0eb304baada1923ac3acdd0eb5b5951852dac083ccaf3fc41c1a6838dd67432c8395a7a8b986e9562fc738b90bf34c2d432d752b45d4c1475470b69b6304634c986db121922bc6eb022f23442d4bcb1a654b68c934aab8d299339cf30126c9a3a73863d3111e799960ad5f46945ea1a5b5430c482747a91e50d9b36c11d1672e434cbd23cdb1a232c1b65e8bf19611e69956c78c0868996798798ab5dd2553d69)
(k 9 20 0x2623d40e736cc10b5344304d51221823549d564a488e8f554c36c2da6d98232c2d415e5a9aa2ae29e579821de2bc7a9921b66588e3ec0b553ccb11d0d5182a795e5588c8b909d50c474b539d691492b22b2ba9ca196196494eb0f938c3cc3d5252d65d4d305a8f534c6d93a15a6e8ab8abaea2ea7984ea0e0e31e65a95a6486d92210d494568cb10732438c24a41cd33d441c929d624a7386399624a04e97d53c9f947494d313223aba9f25a8b68464c726a738c909d3bc19626d1d10d2da2344a856525274eb10d2e4d318513a2aece85689d5641712b51d21a2757507f95a9a8ba86149aaea56ada6d9822ae37ab6860869aaeb4907374616042f43ac778a19ce658779aa1aa6e8354ef32423234477ab254c565790b9ab250d7505594a565351531ab53cab973332b686354f14f62432c73a861b677ad219629e18d5b5572b26e87fa6a24a6242da4d4f31ceab8b6a8e1794d55315326a2f5593ac17f54c4d84da8e0e74954f5b455c4959b53cbfada59cb58baa8e58ca99594d45ac438a114f6345657546451c61d4f2b25b9b616e2ae09f495592da5d4db3bd813045d43456918e0c0ada6084e96e6d84e9aa4885f4a7a8654ca49752b25ac39c6e8bf94f32da539473)))
(br 171
(br 114
(k 9 17 0x38c2d4eb17e16a67826a6395a2745c9b61c6978a79231b66082325289b08b1265b8f22d44bc8c97214e2d4c10db17224c9d32c6f4ce833d0d332ca8738acb320993752359431cd88b905c9ce5cccb5f46242d452ac215932c990992c25c88693d305a50c719e1324bc6e8cf10d27a609d618e18e5b9c60b71824d860a6a6d89e8c72944e8ad16a3044c92638ca997332d811842326582dccb5cc6d86789894f276658db50c3ad2306d8b72e44385a95e32a758bc8b74ec33cd28870bf2dc6da9e51ade2d20de38caf1362d2518718ba9965c830491aca32c48d7d2f25a53b05a99e3042bc5cd7932d310bf0a710d53cc10ba96a16e5394f132659d605e9d6c3875af2336a79b6548a191912f19621a2f2528b917d60499050c4aa1a4bcb565418e4c8c161c2867394e758539232bc16e65450d790b761ceb05a95226c2d4b5a325c8d158c0de5189311a2ca5482bd612caa18d7857b0e5b8ceab20af5e45e56516b0af5e59d48d3b10d31235421cad0cf2a64ec7384a96abc86a8b561c54c6d97313b16ec38a19ce53a625d84ec62d2f0d895aa1ad215aa4829e6584896ed28658b746453c8cb02b08bb8a1aa617954c8b16317712226c5b8bb9522c5495ac5dc589a2ba8a797913b584ac8498e315950c6d95329c5a44ed613458d09d926152b19531b62dc5e54319733a34523594cd)
(br 102
(br 186
(k 9 16 0xb71b64bc48d370cf17727c62cbb8bb97150cf314354c7c98f2dc16ea1aee54c24c509e62866592f3ac3cc979c62e26a89184f8d51433cc23d4734c3e49196e12327c48cd525e2ee799c609f3cc9785f96e75b0e5a8302ac8a4b1e2e63cc19e589a61e6c3a8e45862d4323215a29d6d54c524a989b9736647d0d3a8e1a650cb6aa6564b55e41c634d6d03e5776446658b17719d3e4698cf5b42f66a86aada1a671a1a9f8c8ae21dea9877a6e0ee22c41c3552354c34cf918b12323cbc8a133c2247786a99e36c7d5256b0cb1a638c14a658930cb16e34d1f2f22dac59e62926d8c789f8d2a86cd96b0f328634d77143232a98a9af2ac86dac616e0db41c9f1627a9a231e33c918699231815c59b0b123ab58718b39a60869a6c8ac6b29770778ccada3ac719230c591e6993e3325851d0e35dc5b4b151c5cd2f0564b28db25e7592658c36d2319d2f271a6e19e09b51c6942c8cd936ac93e2c466d650b71de33c2bc589c632d7750d25)
(br 180
(k 9 14 0x2a64584ecdb67d3b2eea194ec38c59795ac34c978bc8d522d4f0409a6584584af1aa2868396a11a13b34c8c95a1e64edc51c10db14aea8b8982a18a19a1584d108c8a79de978689a61a69d827cad13b29c2ee58cad177584d10cf16109d192569e6a78799775e5435f46941b66992f02c247b1e69a761793bc8c85e53b34d5329c2c265854d0717932d9d1e60f334cbe85e4933bcad069b3a6a9162d51d0c8ad61debc83bc79b3625e3bd8717ea7836ca93444ec4fd6b0798cf30424cc595a15a6d8d553c29c704c7a9ebc8304db3225e4c59a26983ccc59a62bc354609b633c3042eee095a6897950d650ad08f37e37ea18a18c5b46b086d8bd304d10c7aa65dc9d8d19b351c304db5e45dc6fc3459b36c66cbea761823547150763c63c6da8ec38d0826d0d1a2798db53d6d05e9a631eb89650f53160cb9b662cd363ccf0699b61b6c5ad62ce31e59cdb33a91834a6dab21b6b68cf96d48d430cf16d48c33c52a86bb82d6c59a62fc286b286ccc59a6c79b65dd4f163057b2e5e44fd8b2da719734bc23a2c263cce97936c8f2ce11211e60b1617632c5f8e319b34c68813e4d8569a6c79b6b682959b05b31e498bc98b34c5f9de2ca316cd97715e18729438d9b0a55dda11a136d434ed25)
(br 204
(k 9 14 0x5947195a674704ceab21de6a838cb98db67441c7c93f25e5ccd50d548d6d03cd8b0b694a8391d292ce8a98659de2da798e30f316e6995a31a1a62bc97ada27e2bd6519d5245b457ae26a85cc699de10734cad1c61872e6838f935475af24587358d182c79aa9d92f13b246bb88389f95a27e4bcd513b3056b5b4276c3afa1aa54c0d55b53f5acd8ae236d3f0d341c658b725e24634cc113f35430448c97a76c3aca18b5dc594b9aa630e9d9375e4a70be9a65b42e61f241c26d2328ec3ada0d341c46ae26a96a2ca1b620e9d9771c11c15f55931a286b695a21a54c26c8d2f22b2c682450d09319626cb2a861b647ada609a213e18241c57a460eb62cb71af26e3bc6053f0791526994336c34c1aa9f8b898f27c26caf48c27e4f8b996ebb891869b1e1714fcd5077594cd9b64bc2dc6d8b28d093e342b7826c9f63d2308d12327cb292f61c1d6918919c6bb84d9772fc12363c9f0c79c65284d926cda762ee2e67584da4609f31ce304f93669848c26d731a64f8cd98e1826a9b6a3ada2fe1b609b36d7f48c2d426cbf0b56945b82dac59361b6ce982a38468d51b62dc26cbf0cea461d6698d19824fa7613650c51cb75dc38d3756525)
(k 9 18 0x2b20b911933d4f5857d098b0e09d95a41ca709b9f24bd6b6c4152434dd1de608c3ac21b62b4305b11a55854f5940f347469a922a6bc87d04fd6b564b094ece897854d071a53e43e4b71e619e9784fd71045aa62c5491633e4ad5ac54cc11875e427c7196a1b634c60a9e29e61d615b448c2ca759262ca698e3048c5d19eb28c136c5281af1945098b6f469aca2ca48c594db1a6e081631c6dea6eb2af218219e23491674b080b22c53b7043048d5b4bd0285650a5674eb1c62ca6d8ce9671422e66d8699620a111ad2a8eb6ae215909b16e34d653acb68e3435251cd2f26c4b08799791c62ca5e4d316d286a995a3622e22e2bc8f91e44349110761cd503cccf19606a2e4b758438c6995a1f233cd553c2a4698b71592041e45c5591226a84482bccb1363c8a50792b45c86a90d24440ac25a8b885687aada355432a65c4918d3305cd13b049982a7b0216e354b53625f42a65ec54cf961cb99375e415a5c5cd05eb9a608b50869a6bcab223a1b11e46c4a92b41522eb3a12627c5b9432a615e91982355651731b638c699430db2dc4347ca760db50d5318748d6129c0811546c5a519b2442456d584122b69651652a4ad09f1220d3244871650db244930f32a63d8a989f22454ca5304564305b12da469a21231e45886958f336549771a150c4fca192314338c6981dc9f1aa6dae211a6885dcaf1b6868c38c88758d37048385b8db3053b19b0916447041826d952435814fc3ac919632f638c38cef4dc19ecd845a46a1aca276bc834d7116748c5b4db10d4bc17e27e3acd34345c8d14ed614958d))))
(br 180
(br 84
(k 9 15 0xdd3d41b6b99470db1923753d4741f42ec5f8d31b638d8b4ec1a61a620e474cb0cb39c7197a1ea32c578658d3474569753248b182bc898821cf516d093624eb19e8385e8f51471ce33c69865992388324d32b51d0e70f515341c7987395a69b16192192868718e73d4324ad5d4b508ead620e435950e3324ad1e623a658654c91ba6da620eb1ba988e7304195375311c6978c388e9b60519b68e8d35ad3d0c91ba1960ba6e8c13ac36cb950c39c0dec485e46f2f4658b291d324db18219562c674ca8c15b4b39433744742d43695a62c2d68e98236cd34eca70634ad58c6e8b1afa0db1ce1724f87a91ac6863d8b07396f2b5795f42bcdd4ec8693d0f695a31ec48624713d45bc479825d56d3441b6568dd033cb52b42b57931215a68b1a6546241f25c8f515e568db5f415a6d87989314a39c5acdb634c10e70e72bc6dada1822621a62fc67b16182579e615e15a624e34bc3162bd890d32b4e74341a53cc3ccbf167262659ba1e666cc39b619332ce704c5952f25f4ad18215ab68608dd6944c44c4e732cd34754f05798b38c33c4bceb1c617a5ac0de5eb1e6d8d11631af63c63cd32e45ac36c69b1e5dcf54f42f415a8e8918d32e45c4bd36c36cd11c614618b33c2e44d9b61b6529821a65a8678db3165e9d60699722ca5e9b62ce919ea9f81eacd9b605c9b67a93e2466785cc659d634471aeea18344579960d12bce30c11f2474b29b60c11f2c58608ad17a15a4f9b62c40b5182c58c38c16bc2359d23c3ad79474d34ed25)
(k 9 15 0x14e23a7799215e15e649aa1a63247798e0f939c3e4439a6324b90cb08e996738dd1433243bcdb07c972172648a796224a23cbd14e698478bd14f17a6d8474bd1b6658b099229e6eb4a3983bc36c434be9f2698c72e436cbd10d32c2c4dd0d30ad704d2992c086e8c90779463ccd514f1965e45ccef36c3751916b23a1b6a786494e0f92e46e88e9aa3089da4a69ade1a611d34cd51de46434c355435e434c658ad0891363323e4913543548d0a999237412a989aa39d430c91a67791929c39c4ecd308936c3e4b91433823e4d5494bb0c90d31433160d36251d64cba8c59810c91c13d51d6944ec39c34d8b50c47589302be832d4318b181474d34f42bccc8b98d34347a86ab82196344f90659f2c0ada3082bd4313b08713e234f534c15a6999220e658c593b15e68850d713556f0919aa34426c4ec26d2f354648469a2b684c48e9aa41c658ad12a6982466ab664ec2ead9aa620e0d35d52304fa766a95361c61c658ad39c62c8392aa18a18ad464bb2d40d343565069a4a8e89291d67418f34cb50f91a6928d14f42c25a85a9f2b683084c4a721a5b5790d51de32c564e713b36d250ac8a550cb690d27a6883756b06ea3a11d34c6da1a6344356d53c34c32ce70b91366da4a1721b6a79a2d28e61a1634b68db0c22da36d0d06e9364649321a3247c89f0932d61851d34c778e729c34c1a6758cf3e42745e9ce0a52f4db0ef5c486a4a1894f4c696d1250d34f43e454d0d5b4eb2d5810758dd13b3456d0c919e19e75a861d6344ef0f320e2bc2da3cda150c779960d13bcdb0a71d610e8e84397208728cdb0eb1254749f18b13b474192a78d13cc4f8a79b6399a6b78ac863d6d4ec1a2a99230ef4ec7394e10d1de9ead62861a29daf20a54f4ac82e4e7246a18738d51b62b2698ef1a29d81f2434b934c34d3b5ad252ecc1))
(br 96
(br 192
(k 8 14 0x2b2c699d2da23a2761b69eacac38bd28eb693d0bd5e44c4dd172d28bc93a065b3a4eaea23a31a6d8c69ba274baad606132c32c4f18e10e10e13b27c9b1843e4b934c23234c284b711a7599e39cb50b53ac4c51d31eb696b4ec4c49d0934f4d30b59e66585789b93d4745945b49eb7ac393b2a45e89e92a1d44cb4a274dd09d9a6bc8699de187474e729c1b65dda50dd0db34a86aca19b43436c7cacade82ca549e6172738cb0d18a32c65499e3363364c9a60d7b12d198f1326db1a1ba3ac2bce71a61bd66c31edeb0e6dadaa781cc49834d1d18e659ce0931ce58cb999617e26c3e42a57126a4782351d2844f45dd352940f45097a678c79770cf4d49da1a13a4f45948e98b23411eb691d27a594a908d27686833c919365e9a67584e82a43d0bd2748693613a6584e9422c612613e4349b10e9d86989d1752a51d2b41525693d2e40d23e5bd09b47405b28d9b0cda6a9b973246c68b6aea274a536d25)
(k 9 18 0xd11592624e91d092ada4c48691d0a3af24e95224a4742ee92ada1aa4950d1251aa538ac9315e44756b159344bb0869d605096a2f2869d6b6892a3a2f298ade0b529e344f31961d6a1875a4609d94612a5c9aa33c276519a20d128cdd08732c29434d1d04a9a6344b915e798ac867a9e0cf68525095196bc9d61e8b58799a509966c9ba9e5e4db0a7262132b69590738d32e49d9a218e32c4fcd31a22bc6dad62b21a639db935e1d1704b3b36a786d88eae21b6b592326a0db3ac4bcef295251652b22dcbb979754374594db4349a8bcb820cb2857153c37437453cdb2656b04f9a63bc4745e89f09f4c4ac8b7374bc8bc9ce5385c8b89792ee5b423559294d117909d5c5256943bc5b84d44697e31c5b9e629e16e798d137414a688ef32c53c929d62a623a5653b13b5ac4c52334c5ac4d45b8d353c4ecd136d6f1cc36c9885bdcd1b31b363daf1cd695651cd34ab6836d6d5e409d8d8a9e6ea3a1a6b5aca5e44ec6854f19961c26c65af2b6823cdb2949904e9a61a6274f31de10e26212a3823684f8ba2dd1d5949e89d8a193b61c5c54f5b4dd0658d3474e716d5e4a704da762bc5949d972688b88758469a6196344a50f936d6d0918cb3ac234d31b6b2a4a5484ecd30b710d2e46bcb99873bcdb08e93b26c5c89535413159421d6d2b26e9791961a65649d9aa1a67394e1b61bcac817a4792243443a7610d4ec9b0b92bcd11770d2b42b68276869aa27656aca276528cc9795ad252ed8d))
(k 9 15 0xf305e97e29217a389425b8464a149416e7a91e2e4234868524b09f28e84997a16d4bcb891966c54c464a31e65f8525790b74c49eae66584bcbd12648ca998e2920a93e51d0f91524c85c56d11d2a49a849a4a6787588e8bb33cbd15331ce70988b6af2659610cb13d2dc9a91e2e4c91a52da464294988c726421ae699262ca48638bd0993e4af38c47465832ca905b47958423c99062d6d18454a4a7c85e4cb324eb16d0bf11e5e8ad2443ac9b0f92e411e33d1d3162641894f4a3a3a2644958b3ac1871c48f19608f33cad5242da9f8bca92918438a488733c19e3897a2464ca0e0996542653d11d6245dcad2e2635313d4d30e71c633215aa49a607d3ac474d33243ad350d34343ac7188e9a67c8a49191435c48e8b8a622625c87a88c8f525e5c4cf16d324274869967583d4d334434ca19aab793f28654c7184c54335419ea19ce1ce3549b6cc1ea23a1ce7a8b94fc23c5699e54db334c246a48eb1230d5624c7a62c385b8eb4bc5243acf91a28c8324eb4d4bb07a8508cb1ea7587a9c601849f2b4739ea4343d4eb147474d32d42ee9197d056a4641d6d07195a3d45aa621c63e89894a2bc5e45a89d3ac33c66469ada30e98a3a6481b6988cb2b47a9720db3d4d12a575)))))
(br 114
(k 8 15 0x163634624d2acaa78b28b2b3a6155927a126ba8b28c4a7647c23ea089dae6604b1a7639c8f89d9c658c39d731411a266b4a23e23e318b984ec7d2ec932c638d7b2dc2dcef0a518218d3045e9720a7634cd4656109d95913b64c4343e99a4d8c98cd3bc0916356113b17250563163282668c6a9e0f25d460ab25b9aa066a321732ec3fc9db4a1c6c08cd2dd6117b0c5ac28cac65252f01b6739d63347fac219b6354f0d10e719e29e6d9952a436c759312ecb785e99ab48c68d28bb39cba87d8bd6755919d19aa482dcac8b1ad65c82dc930bd1b6b59fe3ac694b18688ad2cccd0ff0eb39ca702d9632e4fb0cf16e36d4f59543)
(br 180
(br 102
(k 8 14 0x3548385b4d15d46345dcd6adab08689772caa182f4d505e98231e1072f56d5845b52f345bf0c11aa1de34ca3b3a23e5cd7503bc55b823559133ab285dd1f2b46099d1755dcd98ff594674f52c6a185a85e9a2b0ad616d3ccba8122b6a1a6aa821b634c1a2c6ad60c134d430d331a11f34d430499a26096111f5b4f318d2ca6aa9e2e6306a09771435acc78b18db2f62a4cb8ef1a6b285f85f9e616d1aa5e86a92655858cab36c2762f4b2ad623a165474f313b62c9318f30231e7a86049359463cbd36cd353c21a63c930c6a76688b689b23234cbd58525)
(k 9 13 0x5e8ef24a5cb02324638479727ca4a2b581079b02648b597a698654c0ac22b4605073746a86e8c70b936c34cc906d9ea23a5f9aa1aa29e9297ab786e8d51de092a76b09a60d55ad590eb2623d5432ec0b7a4a7a99e38c648d108f28623a7990707a88eb02928c09e6156838c26983446996149433c719461433d4ad20e5d82e4d323a1ce1a65b48ea761b339d4313b26c474bd2ecd52d4b5a766488e9ba286738b69b6a78ac8a1a621b65c8a516d4ecfb0ff3444ec53cdb1772c273a4a1e68e9072d439ca71613ec3bc6d8b55ac33c594d34942ee4ed610d31b6b58cd86ead62d679a9e0a536c73a4a39839cb518b2765acfb18b53c274b59b64946160430a5b4eb0be1ceb389dad61ce31a9d96549416558cb92b25b49d9a25d85ad590678ff5946d8439e6a785dc9105a9d6c096d14a564146678ab53c36cff2f41de7d8b6a9e34492a76b79820d31f61fe3d4d11b623eb5a861a2608718a09b69282f4db276838688ce9e616a56897afe1e6b5897aea1ea0b52826997a2826e8a09b6345070fb2d65b4ba982a3815aba9311ea1c6374698ca8f5345b705ea4a6da8647565023cd3302136609a6344294bf47d890db0d36ccbfaca312738c68a521a2e428c6d89d9a68e81c649a1a1b68f9e6b587a86daca5b473a861a63163acbd0699d6608c713b3447a8559c60b29824985c9ea0d32ce62dbd13a18f6bda516550cbd36d2553ca9))
(br 102
(k 9 16 0xb085659d01f4b11fc58460922b68a4858ada638b51615956b1650c13ccb0a9e18221a1f48c98b6b458434d0d28eb6851d6d59c434585ad58c1b62acc71825856514f5c52510d2923545647aa861775656d09358411f2dc79ac22926aa822ca1773cd1f1ea688ac8b28f925e33abba92292b89910d51f22f6699710d30b51226a897b02a48ee2f6504ac9722ca1aa3e94116a3e43550d33d6b0a096d09358d733021de1d64983ba862a450aca2da16eb186a543152b29ea92aea11a2b4b682fe6756d56411f355590f52c6524d15d411abd975595a31470b69820d34759d0b518e6a85dd432dabaab217725eb68b68c73541aa3b92f5d5490bd95a1a2608d512f079af6ce85585f9e6244ad0ad1e66382ac91354344c11845ec3cca1af6698ef2b4608489aa1aa638ee1223041f4d5235655ac2eab2a822da2da3d4bbaca0db1aa1263d4b7504b6ac692b322822da5cc9d8f5302928b69a20c12ea6888b0ff29c0d1664345a950d6b1993521dc5cc7a9fe36c2465cd6d24c0935cd430cf1562a50d14334563175332644b18db285255942e45b45e868a76595a3029dcd4347c85c9a21aa714b52e2b585945b58f24c24d810d2b5a16217eb689b16e868d11729da4a0910f2868698f33562dc5ca762da2765b8b69aa8f88688f3fc35434c8f16eb1a82b08b296115a11f68c9d8933042c22da6a8cd95ad196a08d2fe688d529c5fc5c88d1991aa2345c84888d19e2e48b0d3434182ce9815c5cd0f311f31e6a96a0b9594469a2b5ab21565fc24cc11652fe6a8b683c9652e221a489aa1ba36c7983b8d134cc15ac1b934d3b13b2ac2a45acd31a95ad6b24c5b9a6869670ab322508c15941b62ca79942b885956d3d42ca5490d2e2c0a4a1770db594d350c63c7c85f86a8f31dc5ca7628663cb69a559458c608d52f41e6698db47d6153d8d)
(k 9 15 0x16e53cac9610a49e607f9925b9195845b4b0a4a718799252c27387c88704cac21221c4bd1ea928a3a0e0f9584a7856a92564f334c1a28f8569ea0b69920b7324eb604688d50f523a3024745c95a6989e1a21a27a81a6639ea354689812b43445c86aa628686995947461069869ac2465632da05b83e9ced996d355590e72c21ceaca860fa3d42dc7a95aa49761ce5047a8b18799fe15a5c8f5286b381921bd58cd12b5435943241ea2d56b2b468a9254814113e5b9ea604584ac9ce5a8d50a92926493aba8c48a19ce47da5069ad69d8d2b1e1a14ecc798964c4ed6f5b41f6b896b16d1cea793d58c39c6d8b906d9a2b68eb26235e0ff3cc6d8698d10db2f4e0ad6d28d28374991a2798d7a86494a90519fe2ac798d29a611e21cdb1a52dd6f53d650d497b232b58f320e6742765941ba3997ab59070dd50c23eb5943345a51bf2762ce2cac29715ac2f4ea98553c2f49d8e73ec5ab260b941ca18698d109b37423a6eb0a354ccad65dab21f628c15a8f9652e416e9d94a1b61a69d87daca7586d9fe18b2e6758588b9b4a2e6cd9674ec374d58a31b67f81a63493a1a6569652e42e42f4eb05c9a62dc5899b4ec36cff5bc731250b39a22ce345734ec19e758a53ec1aa136518b94ec7fad65dac21f61ce2b4b690d16ab0847c7396aac843473ac29288f9735ac4c4ac91d5940933fcad2da68aea1f64940c717a17a4c9ba3bd5915933c564b29b6b582b42b4f962c26c4797a1b62f5670ad09b0911364797a374fb0759f6868758e70eb34ca703fcdd1e6c28d31b61721466d9f24356b07c90d34c5e87599e1a67396ab08146569b613a0db1ccbd0db0d34ec36d8f6346e86985b9ba86ac218f306d2ada0bd2ca6d96d09b3756b04c8db6346e8b2a1a1b6d296d3cd4f604c1))))))))))
(br 117
(br 156
(br 131
(br 102
(br 174
(k 7 11 0x34c5385b9821a64483bd7726c5dca90549deb984d959284538c311a2765b8bd13b2eeb986d9772fa509deee87f82ccff16e60975061aeeb19371a6bd85987687796e3fccb0698a92340b34fd732dd110a917332cc30cb15210e448a713f2cc5dcd31365e823d770ac986a993b07f3cca165c2cc2348708711a10e548a71365e85d46994e2ccdb1731772cc698bb96558cb70a912261854c8708d30c1fcdb2855f)
(k 9 15 0x998cea4a30c366ad836d570ed0cb295531a6c6af22c62f23b421cc355d7d0ed0db5a41daa996909b56d7917958c58c69afaa28a98645cd30c2c45b8a55e454cb50c79b62dc52a4aba9520768439b6295530db55d790c12f22056516505096536d5718156caca4a24a36c619592cace854d331b62ca618ed1731a655cb286d942bca8ae086d8778a130c3b48891a222588768bc8ea11230c7d05b94e3c8b51752ca4949105d4ef30ca11792c45e42f2b296e3b416eada4a5148d1644cc2dcb0a4a2d426ced08b2c424abc945234816b450cb997d17d55c2a54505fd3763432c3e8f50b115224457ca17357515f0790db1fe50a6eb28af8e6a8a2bec696a2b2186a1afad1abe21d3b1fe588b716a20428a28a7f94e46811ac694e5f4a50b11422ca468fa18d08d674be94a0810a554c7f9962a628c258a515b3fca12c42e6b295f2dc8b0c50fa1423c8598a70ff1e48d17b18a5884788d29428a4685b90e54986bc85d4be9121f408921cb515f16ca9057c5b5d4910af8cb5d455d7d204166ac83d4a95148d3b41deba8c097756c30c28cb70a136d651652a6b189d8c30c7af26daae0a130c204b70a519d2041026d8a52845f88d3145957b08d34d59495990af83b43fa86b18449a6be8978beabe0a157c2be45aca6f457dad58c234c116534d791792fa2f269b3a2f22dc564a99de15b6b45e4b2b3abd836cb7aa630c5b9a69281fc5bb561fea185084d1122862841424388d5e4653045e4998c334c3b53f634bd))
(br 110
(k 8 16 0x28426c36ca112a5d8b116330c5f85098a0c52fc504b115f0875bc2c4bf30c8b0629421424d84d932638a2828aa1afa999652c20696a4508990995141a4c5574624a1a82578b1b36c5ad260cbe97f2ee3121ce3eac6ae8f514a1464f5810bf15e2bab18d35142ee126c78ff5a4514abafa2c6aea66069ab6c295f145574b18a5504a90b728610e2dca10b71dc2345185789b96e1fe4996e2bce92542dc4593619b514a90a931430c6386391650aba03fd9d514675591421466a45b98aae93215f50c31c60cff1420d2142ac98aae94e0ceb7a11ad28bd9436355909918aae98115d2a450d453b46145ccae82659d5bd590cbabad498d1855a42b2c6b0231e5ccb48b4ac6a2a666084c8ac8b1a8a3d4951352c4634be94a28a50c2dd7b15957ca10b297f2fa3792f15e6282a6a2b022a6ce850d6963454d8514319d14aabafa16f16e176c7a8a332be8a1b1a615594cc79)
(br 109
(k 8 13 0x74811e4a986608186548d4af2125314a51b57d09a8b19832a6af87fb1216e618cd942608a90cd84d2444c85189b06d2441b4c7284336369521a52beb28c595966cc13155d16117357412654a820c531c31c9907f28c172ae8c495d34a92843986504a958c136358ae95b24c449a62e62cc316b29a630662d630c5ae634c34cb3028462b4a37837b12b1aba3161421a657cbf58cc324424c3782b24a9d218e5084d966ae84d8ae96528459a4a0a121c4d84c8fe24c52af26097a1363142be2c2a1a7e2be166aeac62940b0a7e2daba58c58c57cc4afe2bab79811bcc50cc95d19914e2d98a2dc52aea48858d5f11e19f57cb783f88f58c5b17f2fa62943312b185f56357c16eb1ade378604c4ac65f839d5d0caaba58d892825d53f2a426a4789a8b70fe264b914a1725485b88f2246241bd5326c23c58cb314a5f89a95d0991527389a95d5d4c5304ed)
(k 9 15 0x2b22f29a8129021522bc37acc8c08daab9595f42c2564910914d46044882046d694ce863d796f5650af5f4116bc9525e8489a51353023697d17d2c6548b50b50a708f26a4fcb324456c24d532a429c5a8cc95240aea76857c8b19f5d40ce488b995b22cbf0b517524454afe19556caf8caae65fc655894fc3065fcb70b5136768a958c1a41f59d0da33a2f6b0935244af15916e1164984ccb92b24685993217254982ae84d4b10b12842bc2ba578fa5b855c7d27a2be55d5d24c3040fa369361822be4988b284604b52f4c708d14a2a657c9e84bd6f1792dea995719f57c6bc6bd5d1bd07f25ed28abafabcac65e9523b433237a9a91a2f41732f2548b197a3b5575f42642f481126ae98a11a11a6298f665531bc336b79fe2fc584ada5e1816ad5f22c4f43e8f20c53b411276abe18aad876ababa84695d0813b43e8ba95d0faaf8af8a92cc574a117d1da62ac62bcb5016aa996613262a6a14522c114a10a995f5e4ce95217230aac8cea8a598b09652b26291a1529e84c85bcb30b322c222508b30b33fca90a157c8d0b3352142a296a1ce10e234349da132235593155d0afab20d2234126638e2bc81fcaf8c2ab2186b295d284284a5194564b32f4c132c122564c515f1e6152618b7093254c115f2222dcb50244de95d2345498a2c409b22c5dc2dc49a8a5485b9664684992a2ba2e982ce82dcc11722a416eb78b796a1ce30d572b2152af85a9d21ce22c5b89518b24c30c5bab22ccc10b31d25891ac697d04096a2dc2d4c31532be548e909511123457c933042d4619629e85a8254f53021572be498b507f2cc9154c1369f8af39c0c62d45f8af5dc50cac95b63c2cc5a89557cb70ac94624c5a8bb95e61865857d5326c599820bf54c3024397d57c55c17d5f27e2bc930b1abe5dcc30932dca92f4d3))))
(br 115
(br 136
(k 8 14 0x15d32c0b31963048d63460460a7a5f416eacaba5a8469620c1152c697d27a2d42cc46aba1f4b9196699222350d2ba1b43d4810488a7136868be902388599122be32aae83e95d58c136b18d30fac08af95310d56caeaea54820448ac6122ba858cb511a2dd5d17516e5497213211e5482e4a92ba2345b966609da06d4341023e92f1e43e8710a720424c34c9b56c4ca1a0b71f55d0be9121c4409da5a8614b52340c319595033d955745d044b2a768c091a14e32a618a79963e95233a2ba598ba8b73b4c13940da4c87f1760991b4af0a10932ec264c316e3c8564a10992dcc10ae9323e84c8d4850ab26091215e159264579822b25091a1ca604304b32c4dd)
(br 137
(k 8 15 0x366ae9632a6266366ae8b55645d4c11772c615d315592dc2fe33d5317f15d14e678af31418aac96ecb854d5d2962bab285bac6c485b8d989957460af60c71b65788f0478479265497b32c5ec998c4ab65f85a84597a31c6e96e05c91e578bd34c2f40792e5795f46745a84584797f2d45e4a7435950bf0b99896ccca8b72bc11e57afeae84c85a96523c5f86cc8f5755b3141775749e91e2ba57982ab8584b4a1a6142bc314752e4d495906d9592ee62942126bc8b73055d0b50d323c5b88b654c50b72f41ca4d86397ac2831d8537411634c991263043146989a982478b196eaeab60b72f216e4682a48d23cc10c134d8d0d308f3957d07d0c11322845c8c196aae8644a93754553c0bd58d410ada826289e88d6542d20c55ecc4ac6be98d53c0c522c6097a17ac697d5e52f)
(br 146
(k 9 17 0x27e7684d4acb020af1a4ac9bd13f5d429c5d49b1422bcb94345d47d17d05f4baa6eac97f04d4fc469020814fcad96626e2ccaf5dca7aba332332ba9da2a637a63d7565d5917f5745fd5717b2ae5f8695612d2574af1812ea16615e3dad25753f1811da5a42dd5b53d0d24434a2ae53d7d4342d25d50d6f42d286b3a0685a51774dc7d0bba7e59aba2ae564ed0bfab22b2ba8af17f0812bd57029c5bac2d29752ba9f856da12d22bd4f4349115427e284a791626c312ae8a72440fe5097613f244b30bb94f5742fac0aae578da628508302629432653f16608109b1025f5431774d47b2bc2cc60ca195d1669f8af2dc50c458a708106b244af1323689f83149953cd32f43144dc9f89f977315610c517d17a488be9722d24f4f555c27aabaa60c5352488b957419e33234c8f55d590baa1a1221a6ae8aeb322d2664c485bb029f9753143d5ad0d327e5e93d56cb50910b35644d4634b30c517726a59aba2c27c91a1593145748d1b42d53d0c0aea56429d3518114e5e46d13276850c564b72845784c8af2cc488a72f4c1)
(br 71
(k 8 15 0x15f19e18157cd32ea2fa5d416a655575845a42046d16a1bd5f422c5ab2aab836824d571a4a95e46542d5792be574baab634a302ba81b32d5636555719d2ae58d5d5fc5745f4aeafe6042ba2a6ca8d216a5c9815e457c2455d67454cac8afb3aba8ca97919b5dc5e58156d3715b0a70b5152ad854aba5f4d30c0ab65f4bc9162ba578c7ac6a798a2ea2fa1225a82c61eafade8afaea629622a631c698654655792ba0da2c6beb022b6ba952234bb983302539751365fc2feaf9662dc9131403d244c52643142342a9525c8638c50659322a9811752e42ee5d4d318a4896a76833c659522646547695b30213257c40ab21023e96a2ba53c6055f17955c1322e8638c31f57d2e4e5)
(k 9 16 0x2eeae8538dd2ba2ba62a7e15e5a9362845d85792618a53aae09129c5c85c8d624cc0abe27e2baafab22ae564588629422f457ca90b08d1abe629572459d0499522345a86286294e2f45489f9722b25d4ae863a7e59922768498af8dd2a41e56115d2845845d4ae98a48853829cc5245591fc23448845831d3f244b30b91ba3146d9361834fc4ddaf13f63cab8768dd16a30c62afe2f22d55f15f53c9356c0fe7285a8b930c1725797a2fc15f3b49b16e2f42dc3949b2e42f4ca9526384d88d1ca1ca22d590f21f4549ba17529e2c65d8de2c62865dd61173694c486558314e33a584bb2b6ba8bb97f3062a55d4fc3125485659d244bf1793822c25dc6a436ad1b42ba8bb95f57426eb19995f4910538b72eaca97d175564bc8f23f98a4c858c990995d43c82649316e2845385a97e11618a5a99eab86044c9413145c82645089b2e43b5592b61dac096a0811365a88d1590fe4c9caaf857c3f95b2ea09357d632e45e42e55d55c2d4abb0205fc6f3145faaeca952658574a9867ab66285f816626ca0ab63025ed596542b2c1aba62a7e05653f574ad98abb86595b09b15d16a678af17e2d25845f57929cc555c2c2564ae98a18e34d5b53c2bc604a9374f3)))))
(br 155
(br 119
(k 8 13 0x5bab2584a98b786086098ebb82dcbd142ce8a35dc5bd8b5945dcaf177316b9aba11a19d31454abaca8305810c70b733d6515e7d8518604c719ec9af20b7146468a10548aeb16678549b618f36caf0cf3162bc911bd0a12445941ac9b6041fc4488d06b2444c89b564c12f40ee5189309111a19e36942177574a915e1814fcbd3140ff1ec6d86388f24ca918b2f45645498f2ee5b86197711a5185186787b1263f8db1865085486782884530ca10cf0a130c870619424684d8b29425e8548bd2dcc133525)
(br 175
(k 8 14 0xed0beaae284c70c72f25e81a4bf18b33a394bd14eae8ff0fb19d574af05e94e30c3fd5d1ac7d99e2fc638508fb2bc2baba98a18155d793045940a64599e0cf30c930cf2ec2844998e17a5a85097e748574a10a160455d650b295733c538c7302498574db2bc7a91e1ca16a186ac95768c0dd2bd8b2ae12637466b3a2b26283e8d6835aee59453b16314bd15935250aba0e5594c09f60b958d792dc4ccce8999860cf2e4505a95cc5742bd7d2b2ab8998bcaaec082ba6d9821b6628504db1626386055333c2946d8cf334564ba9865086686682c4cd604504c51865b8c09b6182578478beb762dc5657f18167466d5731c54cc096317531a31c4dae62dccf24c0b33057916e4f430d591ab2c63357d2f50d)
(br 98
(k 8 14 0x181254be8c10c32ee1e64fc5652324c7a99a15d55c55d8f15d4fca7860ade6d8ab94f4bcb710d0be922368b19752a4574c1060aba2a4c097d3746044586d1225e86199a5f8529812bc59421c1e4564c11814fcdb66c5bcb70a11ea2bc5e8578f6bb858d5d197594baaa62c62e65f5590ed654588aeaee54d230abafa5d52f31c5e42f5bd14f15e29e55d795f4ce8beb2a1573b405d2a5812f26687cafa2c2b997d55c28d811bd5bc6053f13f2a4bd1a53026546cd7d0f92fac4ac606d5f463cc4965048946bb97a57a4a19555cb18b98abade2aeb1afa0af5f4a79632a6c0822d732c66845f5811810f2caab2868504cd0a12b6302c498f1595dcb1850aa686aea2ee19b316312b7aae58dbd03357958cb7aca17366ca0879aca1635e55309b18b3cd890bd5ddab189195594b98b29735dd3f0d29955ccbd98933aba8318a33361223125ba4657855cb98abab22b2b297766cc1574cf)
(br 91
(k 9 16 0x19a7c839457b6668cc5aca2ca97833d7963d572c60d597a3ae0e34fdb3594b9aee5f45dcb2b2aae85e9812ca0cd59497aea63d5b0f51811bf5ccb791a0992f42cccd1ca0dd264ba8bd2ba60aca1ba59419e608c719a4fc7297a2ca618669eabbab22fa2f25d513584adb1e25eca85052f59461855d2f6ccd383356515b63c508af3fc316ae8bc95d1656555748c5742bc6e8cd594c7857b022ba2eaad94f28456c395612ca57448caf1412bab197a2b653cf55dd7b1571570f648c55d2f2821232bd6531c2f45a8ab89f9222ee564c117d1da5756308d2ae3cb4215d4fcb195762c57452aea1732c6bb94f14131e5dd6115d282b2897aae5799e2e617a172b285eab2918594bea46ab9ca0b2aba4a8a51da2ca504bd36c5dc2855915d2b2468ac9864bc2b2ae8fb594dd694152498a10ba96a7a8af0b936c1b655caf27e31636d632f456cb286da9e574c11650ed17ab182f57756cab9c62ae56cb295d37589)
(k 9 18 0x2ba538608a7157305792b658cae97d12f5d41723ecc15949310d3422d418d33abcaa65dc2e5652ba60897aea3b85e4c121a5f4ae8c697d0c133ac599a182ba94227e1425bc5bca728c2841424d8a75e4c12f4cf0ae9572fa5d4cf1751fe4bcb7aca618304b197d33c33ccaa460bd58c17a2947699e60aa61652646785e8a130433cf30a123d7731c3fc31e498bb8f66792f2bc09136cbd1230db3fc5398210d3742bc509825f82444fc579465e822c8d0955745e4a515d3b42f28697a6099e0529812fc609ba17e304a705f85f97a4389f94e6d828cbd2ba0a321a5ea7e27e7688b0ad98d5e47694f2ca17aae9825d4cf04c97a374594a78deaba6095e54b122ba316234bf15d15d59448ce91a114f5f45945758948ca333c15e2fa5946757928cba8a78ed21a6099e11a48ccd63c674ae86089b146678c75dc334594cf4bc58cad95d18d2ba66848ccf26c2f5653fc3945dcb299a21a67986246179304be851977574305650c15d4342cd8bb9823b47b33c33d2f1812ba146b29fe0c6a9e594ae9821864c8978c1374af097932304c72a57b)))))
(br 171
(br 151
(k 6 9 0x728634bea9667867abe15f5f4618608cd17abc96e2bebc93618677b22284ce9792a457cb28d7afa5b8c531c29ea59792be5785154f17d3b4395951a530cbf)
(br 119
(k 7 14 0x5f916469a62fcc508d19a5199e15257429ccd1126d86683e8cd2a4c30cd0cd5dcb708d264122ae8cd2842ba489d22765dc2ca6d95e31e6986998f18f2bc9119d334bd050d7733ca983898617a6d8bb96e302bc8244d297ac786d8b7334c10469821621522655d3945f4a79790a13165e55d2f511)
(br 159
(k 8 14 0x27631456c56cdb34c38d5f0870876ec2f4ae81225eabace8b09dad28b2b1e24ab1a462b6798c086298d1622e6ae96548c16534d9b2e66d8bb9653ccc715f32a24a0b568c92b0216134d9531abb8af83b58d5dd591b35fc48d970f5634bd97731e9295f34ab28c0b122fe1a538c5fd230e55cd77574b71610ceaee66c62d8d6044f476829cd33365cc1a6b0869ad21da5f8bb8bf5ccb54359518d18d66c6546959b34d4f2ca0469a6b4848d815946ccbf80c534db35958166cb9858cbf1435ccd9aee928d98c5b12336bf8af99b1b333669aee1a55dd73574cf)
(br 95
(k 7 15 0x1e6123302af97b2e630457c57ccd861b164397b34c335772cac595f15d38c619230c59a6628c5a6a5edbb07695d304918e5ae61223163147695217a5a8608712344349534c11662d7d182d585e8b518b34c6187194a5cc65523395a503054f34c34cbe8a33b456d250c898b6c553046b2a91b1e11a54cc48c097d3229283950d10d2d595086b1e162bea9e0ed314c358ccf)
(k 9 18 0x498d387b23c578f366c34a798d35dc618bc8e518217aa789e97d17a334bc986302634bc8d7afa06f2a4e53b416cb9aba3026343343b88f2e428c3954315d304a72d419b3055d2fa508bb8b1862af2a98768769bd5f458d950cb11e304b550c624c795305ab12bc9e6182182bb8bc95322c5e4d5865aee10e5e5532d432ea9aba1795dd635cc1a56ac8714f32a17d2d4538d2916304c517d2e663c60b122db3615922c604af1ca2a62a6ae98216a302459da1795f56357d0d071b362f2a98bb8bbb1e16f63c30c65aeea58a99a532ecd85199b60459452d775e4c115319b1a55dcc0863ab260ae6286296b28186e7ae60c35cc71b6618a14ed98529824d54b5dcaf06dce5b4a16d772a663c3e463d650635dc2f26293554c2ee5f5a75cc6f58d2509299d0e518aca83058d32abc91a24a1ca315950e532a1b5795f458c302c68c0acabc85088d0b7244548c14942f26094e2f25f4b52f433a928c12c66684d5630cab1abc861854b12be9da1a532ab9979072b2abfaba91811e26ca910224a4499a60469304bc97d0715744594f24a102519365e85b829d791222244099a5c829d792c423c2f2409ea2ee3d43b89315e538609725a823c604b714e548b119b19d63c29d0d136c58588bd1722b8768c698119abc866abaaf8868e92bc8d03e50d2d46088697221a2e4690c30d2768bc8695742a45a8ee3d4146868e92bc2dcbd25426c1da4db5e1262bc5189b11a928c585789b6bd5d17d2ba0de92b2e12628c4d8af53c304304910f20ed654be9250c1574a90932d4578ee24a3b4be85a4d28f25e41e4a30931465a892982868bb9a55741e4cd29c14e304254a30791025a8a98336a7afa07abc8d254a1a102594cd0a91a566d5d23cc534ccf)))))
(br 99
(k 9 18 0xb28698c15e45e56948c34c6099e56c5b812a888bd1ea618b7050ab25e432d4b48d6f0c6ae6604ba8304a91622ea5090e0bd48ca58c0935222b7af22225e57f16f3d5530c30cf091932bc8b728217a61aee19a18d5e4bd6047aabe1e65dca985b8f336da724c6955f1592fa679771a40c14346e95e33657c931ec19e2dc711bb24cb116f0f35dcc184998d16eaf8cd5e436c2c55f58ca9b0219e2be66c0d6af9823d8af96216e19e69aee54c6597a2f223c5b9ea15358c2f430d635f41f6b19790af6f55d0dd2c6af8af89b16226454c930b126a4785e5772dce505cb422b258c5bb0a2babc8c0a6a60a22a78ac89a854b2e0fb5fcb758c2fe7797b2c6a582845baee1521e62ccb1aee658cbacaad865d5b0b3594b18bd9232dc222618bd14b2b2919de2961caac8564bd166c0830499152659114d56f19b1522dcb18e92f22c41367285dd5d2b213657579305110b728439460830cc119cb18b72f4304b1996a7832ca50c11cad48395a92f41166599a17aac8264498b32c43045eb365dc578bf8a7aee2dca10ed32d810a7aee5e41c4508b717f66c5dd794cc4ccb10d48cd1795d59b19b284930bcaeeb189e966888d48c12c62f45c98119ab2abe7f8af89189316660c48c8f0cbb065cc7b0ac98169cae8574931ed5f062b0679b3632a13d3ec68d7557ca796212533c11e6789297a2ba4ca4624a6d862b2a2ba2ba549e62b224ab18ae932654b759434c3cccf1fe36caf83d5952c65ba820c8abeb18bf8b70ef1cd730b738c2dcb308712a12a6788f34c334284c516e1da699e619a19a508ed0fa0bd142ae8ed674494e915d32a62a46bba7e2fa2b6bd858cc553c2fcbd93629e5b8a985f4bc96a33a332675750b55e4ed57c5ecb48c197957d4f4452f)
(br 187
(br 151
(k 5 8 0x6642f563504634bea9e2fc5b8ba96aad8d185b9c62cd5f0c115b33c66af22ca56cb198653d11)
(br 127
(k 9 15 0xcf15e17a296678204af32c2ca57923142065a963f97a618444e512a2465e946a18508af2fc30433cbb18628c478bf1af11e2fcada2217a204cb4d419a6186199e15e5f830ccd23c1fc434af11e65abe0c117a5785e9964d8618888bf39433cc10bd0bd304182889ca1420fe8899abc8bc84799e2d85e4a90712f4cb15f304579610e519aafb3a08d17aac9421e6304bc85e4bd16d650c317d53cbc9954442f4cb6ec0bd444e50bd060a1a2f51133c111264c317e132608a9374374a104497a65b4a1ca1326e88899a32cb313317e2666cc5954352c2a4678bf3cc17ab29611ba91b1e5381325782a59d14b0b55f4598bf444e50c1594c30444a92cc1e65994217950ca714328c234bf1de6683054313615e30c71b3614e0cd284c329ea58b18c31e65f99e07f30c578509822ba5189a96615e4d828cbd2a4dd0cd0a966428c5a8a199ab184d8cd5d4264af015e92952468bd09b286868869432642b692966609963b863c3053313356c17a72ade19a305632fc26630cc095e2f21e4cb0b52ba19a6bd792668885e94319630c608e20cb2d4aeac61966acc0866a2226cb357c374668cb0cb2ca57cae9636945957948cb7)
(k 9 17 0x5ea9664dbd336574af8658af0ce0af57cb76ac63c2fc2854b2be2bd8122231e2bc57d1166c2f4cb3042f4578b496f17914e718548a744cc984a88f30d113942bc2f45796e698718585b119abd8ae8cd31423c5bcf3023d5d21d3b1c629cd317b31234c2c2574c51d291ac611e19c6c4a708f3b55f07a87a95d57c50d8f2c60f21da5f966668ac87d29e29caf85655d264768afa826e87a95d0b2ae63b8dd3142c2564b50d198b2c65cce50e52cd5d0caac2575411612b2394c09da53cd32dcb298f494ba9591752d4494a70a73b4af857829ced2ba889a629e494ae94611134c654a0862a4a222aeb360c54943354f52c3d4ed3cc2be5e8af95e5947a9c605ea1a769412ba1b365cc797f30a2fc5ba4ab183787d15d6545748896a29c624294c798a6cc584ae96e50cc5a4a0a3574ed5cccf4fc2a43d84d86991e125304a133c30465a460cd1ca3d86691e179284479820d319a6294615223c508609ca1966295e61834c728c148c2f4578c10bd172564e530c9904d8bf0a3182284cb0ae9a65797a0c11963143eaf25885899a0a914614660a4a504cf1110e52f428cc50bd30412228c6097a222b9888a7632cb1069a2252c2de38cbd07930462a465785e9420bd1ea918609520c148ca1334c321c2c42865e8d49952b2728f511111e69986304244548791a63942f4c133c33cbe95d3141e4c781eca1162142518bd48c33c8f334a70b90c31722b6574a939432c5cd3f2f4244be95d31424a679821ea27e1e460a4a5e4cd2dcef)))
(br 91
(k 9 16 0x19a395731b63d4276ae8b28c3564564f52c22babca461655658f0e52b22ba628bd046ab2608cd0bd2ba3358b3022ea7aabe0bc9111c5a730634a9d8bc8aea22af871c6ac728579a6dbac214158469af2306ac87c97d31aafb1e2be34cf50f931234c0bf62457093234a08b163cafac6a7859aca578c1694bc857aeaa195d0889f62fc374aea46b18b1ac235ead87d8d7ac61255945955d2f22bab1a460e6394b197e1f659ade2c25bc2fd650fb58cadb1e0c113363cb197e1ba5e4c789dac25bcb19f6a78dd5f46682cccd634435791635d4c08728ae9822c65e8cb1ba31ac0b1231a6249e86eaba4685a8ad8a79bac087297224424ccd6b41ba7d86eabab28ae8af5042c62d4cb1652bcc357cff0be8d78bf694c483754f615631635e41daad9455d4b78a0aca58458cba8b50dbac6a797957d2f0b9aba564494a0aca2762deca8a0aba2bac18c198157c57d591232e61c3166e09735bcc195f595e70bf983574ac848d7f58460d5f0f9312b9860da30a72babf973595a50c0abe56c335593d458462d730d99a62e6d2ab6282af9590d353d8f1731251612f49e95d1bad294318b62468d5f15d15d3146558b31231292a46b1862433d9556c68cc0abe1a62c666995594a78b1857d63594d698957457458cb28b2a46306afb7eacb2e2ea222ae8ae8aeabe3d8c18c4ac653c58d5b2be0712f4b18669eaac8698af98f2f449ac2468b095f0c5654b116115f604f906eab62f66944ed63584ba8b7aba57d41062aba50436a605252ba698aeb4a57d6569d3f)
(br 83
(k 9 17 0x38834c2b9461ed231a757c438db1970b78dbb4ac0b362de575112a62de2de3051169c34c66d115e42de699ea05e98221a728af0f515e69ad21ca2bd6163c604312a1a22af8a58b2a861592ca334d328c28d731612ba32ab28dfab29182de62cd328c478aeae62b22b257424c8f34cb9b2ecd8a78304469a6ac95d0d3594a18acaf6d38888aea4638cb994357d3f33c4eccd83d9431430f53352311117948c4799e18a33448ca336d6f06184398216224cc548c1469f99e161296564aea466dafe07b14632667b36a7828ca799e1a69d89314f36d8f06722223c6685e8cd3055f1b71810cd5ec998ce67c574678d315d3144f4c11ea1ca5e857523123186ac99a1a66dade2c25bcac8c5aba57d3f062ac263cbc87aade57d4f69c564ae82a6628c133c3044ece50c53d4c35bc2b20c3285235bccd13b53c34c5bccd18a3055f0548c50a13353f0c339433cc12f5973bc276304ef0aca96bd860860ad231ebd860af2222126c793b3954f0b31ba2f565694a28ce9115e4ba89da9e12330cb2ab25845958f50c52c296b49650dd3ed430c597e52ca1a6a0cf196578a58a1ad260af61ca30466866a8677832d5d2b22c231eb2a862babca46b78b7828d6f3bca185194363c50d834fc374608609420acafe50cc12f419a312c7b52564cb08f19932c2c4c49829d833c65b52b289f94f6044cc71858b0650c5983d8b15e4c48d4aca88abe2762f69f8c789dabab79451455a41235bd650cb2fe5ed9b1653369f8b7986ac85a59b13f57466d6f53c4442fe6e87b30450c9f97a11e2764447b334334634ae9822bcba99615e67c489862de4fc48acaafb2e33618666d7f09d98f4fd6116153c5e49f93b5745eca5aca13228ca186e86eb763353b13b5e450c394712f2888b305eac2c787794f182508c78f3166305655bc304a08c31110b0b1a5ecae982352b2bb216638d3f06e8ed2f2335810dd4ec304bd48d5f69cff)
(k 8 15 0x234d319a284628a911130434cbd0cd1826584945499e1252ba6798a1961966997a12333448c5098a2f45498615f5e448cc32c56f04a8c50b528430447a963027998a548574a116a5e83d48d2943ecb133c18931eb18fb1592caa195d33c7993605098a5945e8b51735747699e4eca31669f8a583ed8f1e657d3f2bc2ba2f42caaf99a5986095e15f3342c4bd15e0ed56cae96315d1daaf98216f56cb18235af162af96a6582dea1aca56c5bd3f054b721256e56526ab182f258de531ac499b0c15955f0a1af25899e7f8b29531533bc3bd5b0cf57c7f8af8c52bd2f)))))))))
(br 159
(br 102
(br 136
(k 9 16 0x16a14e2fd575a433653ac233631e17eaf84d8b958466c8cab24bcb568c5cc20448ac258c585810b919d245590b8ab2509da1b618b5dccdab22b2b1855cb705b9a6ac8ab97eb88638bf2e22dd5f4cc47b3211ea48a110216e3e83e95217e17e5ba1a17e17e8c95f1a62dd8710d0ab95f10d5859b1615dd8729c2e434ca7166102274bf11915f674a13b427c2848c98e28e564a71361835ccbb96e16227cd304f9e62dcbf04f8c766c5b97757d335d4a78302d68b91a529d8b31a0816948f17734a34d0d05384d8a363c9f10719e20e4d84798ecd92f0a718e17333c9b5dc52cb310d1665fad2928538c72861812e29196e32e1a629e5b95f2c253b0e19e07714e3fc3243cca131ca965c60423c5cca7136cb8b32dc41c5985998e2fc5baf60a133c36cb70db5a543495651871630ed28ec5846966d68ce90d31614e2cd871332fd772ca07d1dc60c6757726c478b197229c2e61f48d2cc07b2d59b11a2965c96508d13e2c6b29420f35941926790713ecd93611a11a5b96619e0c73cc51b362cc675735dca965c1e627d7109f564316a3b5a20e17e316ab8a727d9b07990e2de468694bf1722e65996e11e2cc9f0b329c29ccf5dc29d6534c5bc1722463e93e285710c707b33d9b1712341663fc8d18ec18244bf07d3242fc21ccf09b13e5bb160872fc679421462dcb35dd191731736741a726c5989f2dc67b160c73762fc7b2ea69cce84fa0e23d9b19d0d0a925f848cbf62c16ec599d13e869755dc6756557d5d)
(br 146
(br 94
(k 7 13 0x1220b308d26c979652456d0c38bf18eb68ef2840c12856521a5483058b5845c81b4c10a12ca674a9172b88778548c116d68465cb6b02508b684dca16041a6c0ae25946a4c09a15dd9d060b06182b082dd836845b45b9615c41ded4aeec585b96d16d5dcb35742e433c439360f6538778bb99e29c678c71ec5f8918bf28c53b3a1fe36d071ac31c518649de33a538b98b2946838fa07b182b68d34342fc839660cf1fe675770db59462d2f50d69)
(br 122
(k 7 11 0x812dd751a903691ac081b4a17046057117106d604a9171302ba8778c72a48f14e3825b8b3064aeece85ba86ccaca2865d94316a2a49b0a9112c586783d976508918c39771235c5570b534c8f14f09191e2855729c2dcc39632ca08d2dcd32cd6d06489f41c11e7998e33d69)
(br 73
(k 8 14 0x16115b2c22c258c7b60451c316c0ac263d750c093eb885a902b98bf91213e5094709f302c184fa76ae8b08b18b8a6e2cd811631876043ccb35b48d1570634cf55ca730e31c5c4c728e3cd3713a2cc8d60429d83276ae82cd811472ae3daea1812ba628a3b162e6b8862a1ab0b3614e2ae6997330e52c3362fe79ae260cb98b9a76ae8a38c0ae263d7547455c58587296978699612e61635cd710d6ac2ba863ad2a08518a719214e4f830252d972845a4ba8c532218ac09520b918aab9a631a5cd6d33c28423cc93bc1873cd372cc2cc53858c8f2843145097214264836c9191e11e1ac114358228cba6e2e9423025ecb6966798479925498e11d26c26c8f1752e44dc8694e30e5984095d3022c611acc9811e4c52dd65)
(k 9 14 0x28c2ba8396611e0f259827479314b710716e4f8488a51922242cc629025f831ec38234f3146a385faee19e2464bcbf55c604ab94e09f56c55c8f31d6d0bf06397548c2da5fb1e14e41cb327c2e658cff18148c2a421cc563c5c4315815d4cf061d6d66461d9104dd4f2dac69635c458d7503d96d2a4778c5604db1072da5d4b8992b28519812760ba97e648c748c798b68b31472464f91a09b09b21d0716531c2e6838f629c5b48c93e6d8c0891aca1813cc3cd732c648d7133d5d28405f9e6c384fae658d6d0c919eae85485087b0bf3cc518a9324286ba992548649425f8b9192234a917e478c163c5399e19e182648c3a5e41c9f0b995231c56c649662e64f89b94613e539fe07d324c78ad966059ac6d98cb9e628d371431832eecc96311d2c6ba83fda95757308b16629cbf0f334cb759406333d9b023cd333c1a66797ec785cc69a8e474b296e10d38c38cb9a8e30e4cc575732c65baee0ae11e719634bd5705b89796616e7989f14ec388389f0b095d3141e4b32dc778ae96129d730598aea3a5b88713e29cd305b9612741ec4510e2ee648b0a5e2ee598ae9473cc2ba5b8c958cbf4ec77))))
(br 96
(k 8 15 0x2ca0792dc28d47246ab8ab9654ec2da594b48ca5e8ab9651fe4987988394212327c6790e1ec4f8509e62dc91916ab8b696109f41c65cf34ec0ee67855cb299e5384f91d2ca5b9260a108d2cd072c25eaba086aeeb09370c7849aca21a9d8bd584b709195b2fc5c4338798d30c51a6498ee678b89450c559465c49aba5baae1572ca3b8bd50c55c508b097a0d343434a63d231a534d5724c14a5084e98f34a5ea8653a9e1a61373ccb709f0732fc5ba8e10727c55c7b1712946d8f3284634ae84f98d2ba8397a18d2ea574b724d330a285eab214255d5d27c13e79ada17ab085f8f61262965091a5dced)
(k 9 18 0x1231f45749194e2ba2e28ea6612276831c5b863a822982dd331842dca09161f47685f8a90a92855d3cc5741735dcb299b5745b4a29693022caaeb0eab94602f58d2dd331daa18b6836cc1b32b28648d315f2841e6cb95f66c13e5091aae8468b71733365b49f4cc5b466c65ca1574ed41c57cc69414bc5dc3e85b49f1331332dc594b31f460c5993361c13e998c28385b5073b416d1ba26d07574a30514b74cd430cc9da9789202fd2f2d433c979da574a316507698750cf517703b94ec38595871f4122d18bb9a311d1a55dd331dcb50bf25e768a3abaab83e8afa660b129c4d9331874bcb51da5045955d24cb7157126284ab96a3d4b51361dcb70ed4dc14923cb531c5247695722c3b4bf0b51f5a303144798e1265b96a2fd87073597604b68b6ae65241f5650a16755d04996e34c6383b97e999413cc3cc5b92f05996a3369995d14e4f8aeaca2ba14e25e76858a66ce84f8b99de59461d430b98f6afb9a0ed1ec5898a508192d68a48c52becd9da05493ecd92f28e1225b96a1e6999ea83aea0ed246574b18d32dc2fc7695d28c14116a282c3aea594674478479f2c6863cf92ca395810a713a53d0d13b28e5055d2dc930b918a07914a678c711223c314b717b2e49317b21a33c9b1a51815b4bf3cc3b46055d41c1e65192f05c87c94e21a5a8b9a82ba96519d0914358d18d17761cc0aba5b82e4ed1432d428ca194e34cc3a0e3b84345b50760450c97ad207f96a838b4a8616e86b1a1de34c2e2c599d2dd5d2f561))))
(br 114
(br 136
(k 9 16 0xbd0bd564565616140b32f5bd21a13a2f43eb5a67569063a9eb28ac8ef0db16333c739361b639cb30cf18ecaaba0768599bad88bb99d565850609cec698102864894e2d476b1a6056109d14e1322444e87d2d419e5a9da305750588c7182a7acad4858829cc11667384c84d8b339c5898e14e574bd029d6939cd307395216621c639822f4db0bd16230a564baa662b24c87385898e5a8b28c753c34c34c9d1321a65ab2aea8538c69ce2dea48634e756434d751591492c21322755939c57cb131c53d656a45f09109d10d2d43e8ed5d4655890a71ba2d59519562c769635858d1a52eac285a82fcd30ceb2a5386e90d61d611da2c6a7b020dd1ce1babb8bb8ed0c113273b02c28739951da1765bc76aeec6876aeaac8ac8589ba0996c4bd1daa4816353cdd2541ba4c91a1f56506e9322545a84c88d304254328712a40a717e3d8e72a44cb2a13a18e8685391a304598234b32f4910b316a3025e84c9ba3e872430b4a39c0b32f57724439c5998234a34c8d1a559559574b715d14f1951816b4c4aba2ba5396e17e6d8574bf08d28c2ba14e5ab1215d2fc59aee2c4b734d3b)
(k 8 16 0x15d04eb160fa7683e9ba0e762cbbaba5b84c8b9982ce82bcb72765184995f09d0a7244294e307195e58869ae616218e34cb996a498499825b86085b95e478719731824c85f85b98234ca343433a91854a1a1821a338cb517329c768ba899189182a78c49814c49e94529254831a9199d604610992661c6539650b548cbb2dc48c5fc48c2b2d2aee6259d1872fe2feb29736bc57c73b1624634cb9aee39db10cbb2ab284e99719d57d8119d5646945cb128696eaeaae0ba96529216f48caf2dcd30b72f41765945496e6d85b8db14e6082f4b71da2ca2f4a733c2ec2dc2ca5b952698db19e304e750c0fa638b30b72fc608a09ba978674baa921f6b28ce8639ba4c8a496a16e16e699571a929e16ec097528218f53d652bd0d0d32ae132234af19eae826d651f63024c8b52f4e9))
(br 162
(k 8 16 0x19d06e95216d3245dcb29ba4cb0e2daa784e99d1baae8ed1751325a817e66ca30ce9469db4619251cb8ae658c28ec588f047b0254851d8b574d31732ba5d9822e22a5a55bcc89a572cd31821a6b998302a4af324ff0bb85985b94e549a62ece70a9172266608ed1326d85a8ed2de2eccf50c0bf6745995230e50c999822d4f30c90ab9922ae5ab0e9785d8af15b6042646489d1763058709d574a09d2099181152738b29590a963c575473042ba594c12dcd30a38c7274574c115d2d4e9050ced2a4504e90991970e75b439d433b4c136c0a72ec18f4ccca8ba0c7adaada82548b113a152aeb3a0812ba2342c4d32742bc16e3597e548498a131c99099058a66574a093a748c58ce8ceb1e5c56d1d215216eae9421b624ca39a617614276af62da2e2ac96550cc137507)
(br 96
(br 174
(br 142
(k 9 16 0x4cc16e6d8d36246285b9b634c5b86999e5cc2dc699ceb88498d3594c182ccc904e9923b8cf5dc0e72cd6d16e34d470a116533c142b29262ca46899051d7f1cc5fd650ff1b6d39ce0752844c8712dcc549460cc08af8c19b6b2824c594314e760c60d3b1bde50af99228c3249368c604b98e734c24c2764e8a1197254db63436cc195f0b1abe60d6531d070b517f16a738c1ae6595750bf0cf1972dc2dd89284284284cf26c1526d8b72cc3a4d308d5b416aad97717139c2dc2d4931812bc694c4942bf8c0ada2da9d865d7f30e0b316ed98ff624c188b17f3124caca1655fd73314f319b31a5dc32433c33cc713614239c4d87394ed98b70c909b14e23ccf57c9d926d18648b996e199312629ce136624b68c536d330498ad9b62fe6798a1a55fcb72e609b36c26e5cc9b33d970a15b4f305b99e1735b4c928c2ee628c59776ec28ec589b6bcd1829c67b76cb851c6797762c62d976943157308f34a3156d04e91e3a4c934d57)
(br 192
(k 9 18 0x5d0db0ba33c4cb124a8c50da18a3a824c4c8da1d4434652a4314c494219e10d614ad9a64889d8a10d32f44c8c90d333c1a6438993cc34ce081324d9ba34c5eb122467785e9521226787f8bf9b633cc5594450479b65dc6785faee43851cc724c13a479b633c598bd34c1b64c86d8bfa465e9de21a55c1668890769d5f06992624a6d9771323366798a091142498629521ba4c8d399e1525eaca0933b411e2852326461cab93716541cdb0c533c5eb123481375944dd8968caf84455f161314b689bb12b18a597319b2e6438b9a6e58ca30c50b54dcf333c2ae3cca11371424d84a97e24626ec491e5947486389b94255cc536c2f44e8b711e2fc62c951f63a4509923d8388a909515f2fcd308f1d25b9190a919e1264cc5cd2357c3756d232f3862423d972be13a5b9b62be0d2194a90752dcdd0dd4642a431d2333c0ea8885945b94e16e2547711e868fb1d269b762da3743751903a9ba5b8c588f34e699660e234c548bb8b314260d19059a0e44462cceaaeaf84c8a15b4c927c27626e55d232fc444579e60c1b162bc4cb5e21a132599371dcaf9612dc275470cb9e60b33cd890b7584ff0494abb46498bf8b0b16919731772dab18579e657ccf022c5bb4613768ca32c66785b9e66289d83b9e60fe5dcc397311157ccb95b15f4cc4996e1d22fc9f1de0ee2dccf0bf16662d4734c8d1372c612a698b194210770434d891072a4b305089d11ad9858cc1b1268c7996141cc518b1663068388389f2ea2d57357c28441c638f32cc61cc1846ad2dd9635b416e55d331a615f4cc698b32c6d38c49331a658cbba9e0c549583464e7)
(k 9 17 0x2fe614444ab97557c39c2d26db16c1862cc698339d7117153c39c68492a6624a58462a321a63a8a15dc6353b0d89fe694e087fae2b2883869859a4a2dd8b1895fc7996105bb121b631267b1635a625770738cf1a6c58f32b6b8a220b71335dd892e2ab87f9710ff5dd650739a630a5842758932e6da76306146d298948c698ab84999eaf848d8936c4cc598d339c0c4a0e2dc6f36d8362c1b62dd8922230673a9e0e760c445991073561b633d11625631850cbac66cdb12d21fec4aca0b7232738379631e6678798b734d77245e50235615c45d583064afebb8508bb83a93e5782662ccaf374679192359d067b1a199324639a15dc67571312ab8c488d2ee9d83fc8d13e5dc508929f62ee599892f434c374d2b3a18e598fb02d4b32445482e84d2642cc8d314124999422c28c9ceb68b29472be2ca9d8b69e635a4ecb28f618a34c51d7f1e6738314b69ce48c39c39d6d51c5ccc4abe30a62461ce74ecbb8d29970f3625651245944693b0c539c36c6785b9ce1ceaf9220b32c6738b7883ac6b2b12177494b09890b298958d070ef0b19b662946189314f31a42cc1bace9320ea5a87d97a62446ada7f87383c65baeeb995f0e7625330c5a465dcbf8315255943ec928d32f4594bb9e62ee2ee79ae61773cc3cd892c29d81ec36d7f314e70db1892be7f8c59ce4ed0766c39d196a4232bf975062d196344657732e246bf86757f0e762cbab36ab8ab85e91a2ae66c9f18316e306798ff0d31e6cdaca1636153b05bb4a57c60cbf98a18566cd339d070508b3332c18b8b161e527ac58b89777344f5976344645b999382bf8cd84685b93e28e5f8e762cbf9650d316e33c79aeece8c58e4b3aba8ba85d459abecd983049a32bf96505f9c957c34c79b4a34acc84ccbf1a63cdc15dc694e197558d8544559)))
(br 192
(br 90
(k 8 12 0xafb0a5c4b099223aac8474c95d42f664a7a136b68c50b70acae25a41f239ada1263689d1da2da3b575314e709114caf9722846341ac8d25413c790da0fb2351909510d1a3474931463ccc50b711a3082bc5e946162235231e63899e1ce3cc3e45e829cb11b44743692a0ee1ac39c6d2342f4738e21e85b93b0b724c738629e60932dc8f09541c4f14731688a463cc1dcb71474ec5e8478b724c29c598c539c39caf94741c7303e45c99e499070932dc88830aaf96d077264bf4ec4c4e7184d3)
(br 198
(k 8 15 0x2f4998508b339c538fb0e74947693227c8884fa4629e798494872342344ed4f2665b84692613a266599ce0934cc564e70918f31dc498e753c9509b16620e9997a06d13a2a44c94e2ccb88c28b7564ed34c5b45a5331570b73b5591f25944cc992c218b5842f5372ae39d4f0b8a7a5b4295611712c24e965494db048d652da56453cb2b465087685491a29e5e83092a5b85e88d3e43a463c4359b18f32e58d2355c284ed25e12a26c53ca13cc8b0594bba1aab8549613b48894e2c622c22d231a62847c9f60771fe1235944991e28424cb29724686503bad23bcb096d2952533c2c24c8a91425c4166c28a12e2ac82d2548b72da8682dd0d26c5398b2622854f057cc74447397f09f1ce235613ec2aeb495915746455d6d15721a69d5f4ccdd)
(k 9 20 0xd3a663ecdd1da43430e97897b1226683ada21ab088e8bd1f619e8688698ab284bc2cced6fcd488b1592c253a7a21a1a68e8c394f2c629e738c3aca51d6d0c552c294b68a94f466cd690d5852504c4628699f6b296137458469853a222be34d8516533d0d15b30a8e84348d18a23a2f565494494494ef069ac27da7a17a3743ec6288d5941f626e5b8c516129d651655a4cea1a055d335a4acb3a32e615654741f61849511a9e8b285397a03156533c8d434ce869a7a9287aea818ab09713b451cd698730a3e4af87ca46b6866cb995f33c314ed43575056d7167441c17b24da319b2ee51cd30ed3cd610b4a4aad94b0bbac2a7841c73b1e5dd63086ac2af857ced29eac892ae2c2857d9d1ad088ab2cea662be5850d0a930a434ed1613ec92aea2c22aec3873916047b2e6d8e714734d254f49d14b1752da4f424cb692327a6eaae1f22dc3e49317a17a73ac22da20ead8c783251d1bab2aae1f2ba823d852ca5b56108f48c9916d0468b706d27c3144699e15e2dcbd5950d09dac25b58553c434585852e21ce1523a8ab8f623497ada1110bd8d3444b30b72858556423c3683a9660da4686e97a19e86a7a7683d98714e5dc73b762cad3b7e6a4594d3a7a4ec5b4868b697a17a4356516308d34d8510d13a7cac22be5a4615612dace84f5616245843146eacabf87689d21aba85e9d216d2cc51a5e7d8ce82a51d31433a628919a62e24747c9b64e852cadb3a1a65997a2ee8689187d92363c48d470598c1b46629ce0ad8e653cc51366d86288d1474ec5e8599ce6981b41b4bd5c4c75b42b6a39835d414b2f4aba8e3d260ca90cf5dd3d07c91a132614ed034c9b3ecbd13d27416e9d97743561495a5)))
(br 180
(k 9 15 0x5991d2d4b882754f1ba4a85aa1a29e5e8f910715753c53ce722c2cc325772e260d251471ce2fe51cc73ec0b54744e9ce21a2749f17a1266e8a529c2867d87516553c3ec53a761070eab68b6b0a99855ca70db2be1feb1a6621a18f435572c650d4f63411a4758d4944957518521a474615250af9f630a99898a9e1b692b1a125474c2aea0bf18e988a76749d0fb073a9e9d8f918d21a2aeb6a8e50c7392f3edbf0c716d53da308698d1cea791617a1ba5b54f29c21aa791d6c44742ee246ab99e468b68ea1724e8b697a92b4a5482869995e16550c979f61c169464a9e14f5952508728e29d3b0a715e5a85f90d18d2741f6c6931375110ef10718e21cdd0a919e53853a4a25e5985396a5eade0ea1cea78a79f237e538c68e72ca1d4498f93ec29c639770c69722cce70bb99e31c34ce70c519e53a3a92a9620e16d31adf9ce5dc7c8bb88d13a1122dabb97a2ee36d832ca1b662a4a2ee1ba314e73ec0e64cca19ce2764f8bd29cbb)
(k 9 15 0x6a43ecbd0bd1724c433c5bcbd6a54f0d999931236c954743ec6a54f0cf4948d14f2de38e2fed9a3a2867d85fd4f6a4dd16f1570ed6944cd6329e98898a96b8833d252be9e8d08d0abe1e961caf9255c455c73a9e17153c7daca3120af53c73a8629e5e89799d286af9a52fc4d8a71713126e86e9a51da4cca115f14f684c4b6eab8928d29bab295206dabe33d4310758c36c284ed24a1ce998cf55cbb12f1651b60d3abe5397733d4310758c4ed4f5bd6d18b0e75b453d8917329eb88698b714e36d3b16d5942beb698b1231f65782bd6d10758d8f19d34a6a41fedda9eb283925eada6b4b198b5cc21a5b8db4ed6f0b914e5942e4990e73ec92876a765d87c8b919d1ce595a924aa5ac218e17aab839d8517a7d82f688b0a768ce8c2a223ed711612aea785858f09f0a718ecd8c5aee8893b0a797ab2ade16d2be6e97708d0db6645e9da3ec1ce7d99e5d85e831c1fecc9715dcfb346888665112c234cbd9ce5954b5641a6988678284cf6a49898a2b28e8a50c514e18a43533067b1e5cc739f61422945490d49428439c435571423996ab6816e868afb3a889611421992e298aae39c222ceab24e82ae2a436ca117f39d995b45b58504f8cf5b50d2e22e20d36745c5b54443362ed11615593b575))))
(br 90
(br 174
(k 9 15 0x2ae20e2da9297a4441bf46454a222e62e68896e12651c5b9610b74442a4ab8b8a4a5085b8a39525197a678302444b98f615ea08a12dc504af97a16e2be3893e7480bf2f486aae5b81d48f2760a65e89d94614e5b8b94445dcac82449f4442dd473a426413eac84f88f244e91362545c9e61d2839a61222e648d570c7050aae524c099e2dc579e60c49222a58124c5dcaf1420a35dcd6849b36b999e4ed2517341c5ccb08990ca9221662fc991835d46cc5b8b3624f3040a6624cb8b662e2c18f60ee999731ec2648110e2cc530931812646705c8adb1260c931b1332605473cc2643669b9221324e96e92846851d250924983d9613fc24c4a8ff2642fc538b33b41cc584811420ee2b6b1895244b741ce70af3a4c50cf1812dc3a5490799071713a47d172578b697a44415e6295f0af4659b05ba4a05b93657c7d1662e5110c088f2dd571d215f0fa4d8a91872e65b4af96e8393e18a0c50f62dd7307d2f5250b70b73146c492b16ab823cc516626cf30b73a46541f4b70950fac086397288aee3064ec2dc62d470b7315570c515f25507474c9)
(br 192
(k 9 15 0x9197725e5d443497ac228e17abba4a0f62e648c9f13d09d51c1cd7117756458d2f2dc6345e90d57c629d263824d2504693209924d612d22dab88475692ea152312498995b4b0a0e1692dac18baac624a59a5e62855d7323a43460d6d059274733142ae41cc502d98a928628ed21ab09260c555c31d254cc23ac49612ea31d632dc5b42d2498af63c2c2494c531c2da62a8e18aac82789514226c5f96e7982c276abe2dd1139c5d4524afa0e16eb0827d5718741c3ed2f0a4936b0ada0c2ac24d8c52741d241c9b09b1c45482cd075b4bd05790726c18e33683af619526cb744461c5842bd7b26ce94f413257d6d2ea04a98a26d572dc1324d97512a2da628b341d1d324346518c49372e657c91828d732be48cc48458a95d4711632be9796e10d18a5bac20911428c823c910f91f43096e1423882dc284a32f42e4932a4122b68a9315250499232dc3185f8a711e3882dced21aaf8b493d2a492a2216e2e4434bf1b13125842a575093494c50f91751da549427999e08e93229c43575071131264bf10d10d2fc0e28694eb08b091d1322c27c8ca97719eba91e18b5848693d2eac489e9d25b85e89199e19e49891a7639c2e2ab95b2c25b8518518e955c584b751d250cf16139c2fc39c4ecbf14e38aae2e256c244ed09f3246791e17a5849904897e17127ce90a929cb70bd19e17e4f87496e51a220f51dab795b0f561cbb85658d14915e9e9d22543a49b172021d8f1bc23c934745b48d13a3b4c51612ae33c24cc70c539c5645f96e869e60e70e721c5eb1e1ce2f421cb151c316a3828c4cada6288f24c56c585472dc2dd5f41cd3)
(k 9 18 0x33d8905496616d314cf0c52fc31439d8915950cd318e324f30c90bd6252f0b698a15217a69854992192638649475bc7141c21a5182dad289b17e869e61768388397ab089189318e0a334cbd1c61a54f41668e9526141072a58f1995dd6d0a309b1ecbd2e26487981ec48b6610256d1d177176b69ce23a6498a2324740f51eca710d2e447b160a329c5c95e0a95b4c533d250bd1850a90712f58d21a698c299288829255ce32dc11155cb996e538c516d1a60e28e869a1a13234c18a8696e769ce1ad0f56e45c440aae444275492dcc911118a2daa48ab9c65f8bb9472be56c0f56656d222368b68fa2223d4244e709116d665573b455d1d292638529410c53d486888a622623d46d0fa20e316314ed6647c8434936e5570ed18a2dc6394216e62483a9216e41c769ce1ce31cf55b44347695f6342e27a8b69928e95208898e434e90b907d2ae5256d10716e768498f5474c90628f610d50c99026c3ba1a6288916d2923e96e73850d250ed4442fca30f52dccf2ec2225b84351107996d2465889f16e57883823d1d2dcf534c63ca498a1312868e8ed12f1e6508b19612bc888889431e666d4933c47456caf9593d45857316d1daa49113256f0132628f330e8698d39c8e8e311124a18a798869d26384749298e64850d1d24a678678979c6444ed52d75)))
(br 84
(br 180
(k 9 17 0xa18870bd29c48c978bf2baab94608d13a5381ec1bc2fc81246ab8af0c4965434604abada14e23d8f24ccf17529414e9d85959706f19eab84e87b31c9336cc51ea1a60d296324c38d776cc29c3fcc52ee5198f33c1461026294313a538b287b21c2caab98e6d97a17e0e35dc678bf14661c771652ee55c314a31662fc8709b31c15e9781f4af07d23a6289d8af2748719e5c4978b2a3a27c7d15d17455cba94a0d36749d1dc12f275572ca246246578fa6381e9ea479929282ba1f59d32433c6983d92f31a1b692892aba4d86d9252fc36ca72f511033cbaa1a5c84956d05b5251755d14b0c3ab62b663a4a5945945cccf5745755715b2ba17e999ce8e856cae857aee282a395733c33cc709d11653c1bc45aba5d4e7434c518113b5b42eeae93a6489d8739162fcdd3cc1b61b6a086daba22cbd04d88b2f45c9a632a2f66f56d06d8de9ce2eb3a2745e8498675bf39c60cb9a76ae9753146246346fc9d8a08ca9416f499b1e31ec6b3a58c5d0ff0f31255d3746fc6fd3313313e3e93b32431431e60d1d0bf27c7992f3242f45c42f462b0663d1d0bd6242da62a8227cdb49507)
(br 186
(k 8 13 0x4e8f5083ada2ae664ce96549418e2962ca63a4a1463025c9952da799b61772ca2cac086f5816252533c68c799ceae8181284f30c08d256d89594b6a4a678b11322da6546044c9e673a1a62892850861c991b44bc7d1992bebbada1a3604ca85b8b6a4a2e2654c29814457719d07d65441d812da4f873465d810f36747d5955d16d30a0faaea3a6485dd571894445dd810625bd20ec29ce32e6045dda109d6559d15731e2fd992ba284afaee0bf41ca19ce1ce41c79b0215f30a648e719e97ada18ab882227397609f324b70c49b60eab697e16613a5b9a616e638798bf11e2dccf14325e62855c63a5e71a9216e16336c679422dab9949504ed)
(k 9 15 0xbb8bb8e22bece8ce90d0b9aee4f8699ce768474c91b64c8bb8e3142638c0867581264dd06ea6ec483e8a133a5e82e97231217e4c89daae31c9919d0ceb2a4c9ce2ee604cf0a39ce0de50afe33c932fe9ba461426d8918db19e5f8679fe12673b12628a49570d30c533d9d09f1a567459ada0a12fc5b82fe9baae604cf624ed1892e4314c085b8fa5b4c93cc0c562c0e762d836f4638dd1a6cb84f992ca93b0698ba39c5cc9f18357d810628ba18e3249f11a1a6125415b59d05097a18166c27c7d1a3474c91a63026c4474c093b704ca96d314710bd18a32436c6e8629a63247309b15f2da6e85b8c91f44793e4c8498d31722c634cbd0c09832fc60c60c9b1573cc9d98a31a26d630a306f58c4d97a136634799726d8b185f9e608727ca305f93e4c9bac4a0e1421776c47d1bd594b88cd8cbaee60c3ed650cf1fe29662c5b59d36d8907d88eb5ed298b1896042eeb6b3ab882ddb334a316674648fa19ec4829d8b2ca19e325773127db625e8cd847599302b28b2b065dcb898919b17f1bd604b6b12302b88c0817e31d5b60417ead9972fec4b7a6756536c674675652da5cc4dc7986da96366b2b02302a383cd895c4312b18f30ff604b9aee6798a92837ab288c85bae211e20e4db023d84d93e3e80bf1ad9d0cf3ec9114e19e50858cbb858c9b604cf1813247d2f428416ebb9652542cc5093b16e17365cc39195dc7d65434c14cb70b71b63e8929f6284b90b70ca84a922508b93022dccf0bb0a12e46386394e13e5b8142349e6634c0850b365f8634bf39c3022e4e72ccdb0750c72cc5b85dc692fcd33b511)))
(br 174
(br 78
(k 9 17 0x599ce5b8a1088abe26632ec09410a16243e96e0a11ecef36c11a5b9a616105fa76166604c496e88866cc0a8e5c42dd894946047384aabe839a61812be999d227606f2be83883b125083bca149447448850b025b888892a0e2c65b8a162c30631230651b027795f18923a50457d332dce910722249441cd309b2dcb336cbd0a39713129284ccbd276748264bf18e798498bd0a78da0f32fe8394b6f4918838c09bd4959b2d234811c0e6379428385085eb12928c496e3d9410691022fecc8518a160449569474db05caae2845849113203797e60cbf8911bc3e843477264b7166d98ba99d2c2d28498b7166c49e63162fec18910af24c24c999725cc664234912fe2e43422e8a11872e62cb025b8c193b29e3420fa5b9475dc3425c849942c08598b7624f319902ccb9245a10d3b66c09329283066247334e2e65ba4a33a34ec495f1246245d07326469d6141ce7314444749611810c25c8495332e648c246a39732dc28e5783796e24663b06778638b72ae4455f0b730266cc507f8b7445191070b94641f43b8c595f1ac28ce915f1264796e1232dcaf97e34c9f03e8c0ac233a584baa3215e7996e3a406297ad89692e47785ca322e64ec5eb5292808f2bc5b9de27c7d09db6231c4f8c58312dcb90d31c11872dcef2be33a8cb0288aee30212ad88748a10e93025bafe0d8aeeb983bda316e5dd3b494ba832abfa660e657d730b734c51aae8e9920205771ce246624c093eab96e0d30d497e2dc5998a798c487d0b73cd81264039db31f4b7312ca9810c098a1a5654b72656109f16e234e9065d832be352749593025b84698a5842dc5f8d318a4c8d388913ec4a0e0b317613e5dcb756446816e638bf565190c909957c65caf85f83e9924f8af9ce1324696ec08264bf1990590c2c096e6985d9810692fd890649a519718b6957706139cb70b762595444dd)
(k 9 13 0x8c8509d211e312748b32dc3a43b4b70fa3bc8c98e16e1c6748749e66786786048d2dcd304687d13eb082ee378fa3ec508518a399d5b428d8907d2dc2dc51942678674a33162ccd349427cab83d82b8b1b124d8d315757ccf07d1a62ccb71571362dc598a136c27c6998e8885b9471471b6358378fa0b71366d9661361723794212634cc741cbd17718923424c999ce2649b9ce18933ca31722ea624a10712bc264b33cc21a5786d8e73125b8c48af16e4ecbb88d28d612ecc18b318e1652e4434b324cd99662ee9989dae614e26c59b065b8508931332bc60c9b09b2dc7b0af0a12fc2056d2ee605472cc674c38bba6e2ccb70b3624f305b926165625230d9aca7987f92328c62c73a8e16328cb98f35dccf0a31e633cb28e734d2505796533ce903ccaf076ac62fe57d372dc6f4b339c2f4d30d311a0f32c634da762462426ec496d69ce70c427665458d893025b85a59d276132b198136cacaca093276284b99b634c34657cb989b0a716e2cd8317f3cd9d1a31e6c396139c7341cc5))
(k 8 11 0x24a23a648638bf37436c6e8bd18a25e50c479de2f42f4c54944950722264ade41c538bf1666986d822d0739ce72ae24c56c55d9d36d253141b6928a31a65e88388388f1465f99220e0ce888649466e8e61e64bc3ed110c750417abb8499832bc6d8b3314e70c52ee63a4a18e1b6738a30bd444a752c0810471431ac3b8f69298a4440bd3140f6bb9de50d250a33ecc9143056d1d33a62862b2a62525050d2529c999de6d828d6104bd4365511374bb))))))))
(br 153
(br 131
(br 102
(k 9 14 0x30e3cc634a51492dca98f23361e666c9f1452baa382cd6d54c8b1693365dd431523cc5ba8a634142cbaba4e8a284fad2061ab6a282f5471feb4b561493fc618b761c16e2d8619422fd5d1242042e82ea8e3cc5dcb718669b3a1876345ccc3a860f36345b8c334c2a6698588d69a62f56914961cb18a98d36056d0b70cf87f5dcb79a658c12269adaaea220b1aeeae8e0867434d6d2a41ec2fd6d2f569052b1ab88b68ab9a6aeaa605dd9d2755d1a6a3a4a2b22a60f311121c61ad25497107f9121665ccc393e5eada17a09f65c5e4ef05e8cb21c618cd93eb6aa62ae5a42f55950d8d07799727c2fd770bf07797e4faa63fc5b4f316e26e61aba0c31e6658c38cb27d453041427f98f18f27c575830f30b15a5471590ff524c18c1aba618ab8ab9862da2ae4f89b0c33bc69a9235a0f6a485b49f5754766c0b66bc2dd3765c336ae8c7a92b68a398a30ea184784796e2c4619a6bb8538bf05f98727c4389b98632cef0c317e62830d6d192698314870c334db354d75)
(br 162
(k 7 14 0x15327413a5b96a16d2d43a49d0b5574d304c96a2844e8b104093a549960a131c7384c44c4a92342d4b308d31e166bbada2da76830cef2742a4a132cc104c84cb3a5b8af0b728439cbb09928632c638bf1a6ad8c3ade15e2655d0c718f34d536746c5632a4284e90408d2899136ce8e92dc1d25da861323a4d327416d51cb7b7658c2544f8a963c2a65485baba50943304dd)
(br 174
(k 9 16 0xaf2de54c2dcceaee2ee5f4adaae14232c24ab2314dd0dd3a45e827d47324316a39a61472aed88748c25cb4aa49835bc57aee39c674c52ae19237465a8e28e69866d7f54c5cc9f65c1812f4d31532ae62b1204997a30264aa660c32c69a8e778ab8b70bc96e4d45796d32c1fe2fce71421755fccb0c30929027395e6285784f96f1712bd350af2ae628b993713e5b9920e72e6525990bb992b68c28c52da2559530217e2bc4a9726996a1352d454c17e5a8ff04eb3a67c51cff6f419d504ff69c2d4af39cc51a518a39c314c31472dcd30b7aa65dc7397a488196315ab2ea08f62cd32e42e56307d1da704c299d19707d19767499374698ce8af19655cb998aca858ca99960af5dc4f8cbaa64d4c90e715e28eb498a0e751ca99a616e32e4c8d3375810cb0cb09f2bcc90cd91607d2bc99374282c1ac615e314bb8dd19269ada548738ef02bc5f9ce1ceb689f66cbbaae18e1929b8bf9572fc26abb98b1772fcbfb5e0a13241924faae7786bcd4aee5646756d5bd531790bf1a65987398a1ce27c1964d9de2f21775e5814d45bcd36bc54c73a6e26a0bf1664f9920c55b4dd0bf34d9b51cc1)
(k 9 14 0x2c655c5bc39ca9aaeb685e4b6ade4dc5dab20b7aa6b69630abadaa395b069b0a1dea9834d536349aab21535c4ab81a6cd8e72a6ab834d53624b1ada56c13231ced03e9965e82bc7116e648c497d34c2f4e9524b56042944d45d85dada50ced0ed5bc332ac8a19762a6b793a0ed55c3b56d2b6192192b684d4c71963e8a493a2925b4ad96e19676ade18154c2fea9ada2a65b5490d79962de638bf1ce27d571cc314ad9432ae5d96a064aae56c7d2a64d96a648d319619654ccc98a19660ada2dace98d13117d5249d08f0a9ada6486497e0bf1426498631ced2a5750579ce2ea54ca19921255b48d0449ba5bc3bc4f861ade468bb0a1b1a4a9822da34c910ef0be9921866e861996b78658c11ba324730c892a2a6c2b0215739c50cc32ec9d0c10cb18631c458a395e2ec5a8915bcbd0ff17731e7387987996f11e27d7755c6755b09d2ea18a12660b3a2345dc60465b3a5e85e8d31921a515e6598a304ba8ba96ab68654c79a51eace8cc8c15b4dd51c0cb34c6486396a196635852f42f46082e8c79261ea63d116348d0c299d30460432d312f4628c927433ac69ba2de6fcc689f17e0dd6358f16f17e5a9755b5532a569))))
(br 155
(k 9 16 0x57c738bf0bc9cec68ef0a992617957c2bc2bc8f17e629ce0cd936302af97e15257cc709b2bc779b62be11d57cc711e2bc77986ae839c182c6abeac8afaea0e51822bc5f9ce32e44c65cbf886b1a8e9a10baab2ce989302afaba2b2304474cd11d5d58f2dc2dc628e508d18a0b736c18ec097a2be6e85b85b9b6374c50af12a302629924e8618bd16e728434b718a5aaba15f1dec686d8af857aee5b8bd0a116ec4973189674192af8b718654d5757416e6755d18aba982748c48c908cb1a6146356f30418e5b8c918aba8a917f18a2325f97531229c36c639262dc8e9892dc284bfa3a5b98218e618b517f29e548a7936060ae26297d09d136c48d19ab316624b72ea5f84e8dd29d570b552408f182cf85e4c153cba98a73aba0a9674608564c12fc55cb70b732eba99a7985b8be9993145e86045b8ef614474baae21de5e8cb8ef664c11711712ee1825eb02668a386685a8cd6ac488a903bd59674c12f41422fe2dcbd1e6638798b733434eb18a3afe624db60468c564db0b75dd730638c1152152304ef66c31a618bc97631cbf8bf54c5baae18e232608b507b16e06d93acf91e2ee56c5a9732fc09d65cd5b02624b8a9e29e2e25a95e08b62cc08378c75c4b997717153cc1314e757525)
(br 127
(k 9 16 0xb51ca2a45d4648e52dc6755f2e6c69452ea33ab49930af9695b4a91ce14e39c57a966080a594e50b1e142b9982668a595928a574282c68afaea28eae84ea8a5786394716e15d51caf312c08a28c6982312c09425242b2608a3aba5e9d216d53ca58bb94b19d5a4af03a54f31cc38af16d284c4b02524f30b70ce14eb486d8cd97731c29c5b9773358105399a5082d41ed6909d574c539c1ceb4a8617a18e284604bd0bd30419ac0b1ea782ba2ba60a9e629ceac86096f019dab12216d66cc12f4314e757433aae9520910de8e73149d0c52e4314b50c52a55d0a70c13bcd2ab22feb6b02181564ae99aa3a4a0deab6728648cd5d45bcbb9892da0cd27ca95741525bd490c7182b8853ada08f5b4cd0a90cd0c15b4a70be94e5b55f04e9792be63936b486e8618b73942dcaf8489ca6385b99a37a395791922f22dcb686697957c31c5b992624c10b70c739c61ac6aea9e2ee1a539430aae98157c60a9e5b5590c31820bd1cabe8728c1674668acb1a2f23355d57c0a531c5e4bd3945487296a37e0a75e5933053552c2c62eeac83054b2be58ccd63436c5bc2ccc13745f4b69922ee1825399ab4823c5394f16958c52d5930c5e4b498217d29c5b99a72a8605797a2da6089d3742c4739350e71794d55d2da2a4c716d3022beba8af854adaae9920c12a4182bfada50c2ba4f860ada24c638bf1eccd51d11)
(br 119
(k 8 13 0x5640a92ba1a6588ce99aa38cb9470a123a63abe658af982ba80671ec334c3126af8649932756909d18aba82b9a649ae2c693a232c793e668e554c12634c4f9522ea66a8e658564c303357915d2849f54cc108e8b88f93357515f574728c12dd570c0a8e36c126a3aae2dc5bd450f274816ec098250c36d6918357414e6d98f52c5a409d1a64385b487305970f519663ade2d2c3aa61a718233407327c479822a427ccd66cdb11d1755b4c6834ca95745d437a52d5d5e4c6862864b162f56927413e3258b1b9336b698234e17e3d98f17511e61c9f05fada658bc86194e6099aa9aae30a054d75675591755b4c11712ea2ae5d45bada66854832c638659a64e86995e244bd0cb1793165b55732431c5b8c597f52ccd09f183302a58a5aa613e4d4284ab93631d9b3055d51d25)
(br 115
(br 171
(k 9 16 0x49414f0e647a4a628cb1112c433230d4317e124dd09298a5e81f42ed8b4646982f54f2dc488bc8d79225c8578f313213223c9d09d2dc658928b702e57d17d5a5252e2264c493a5e54f3155d0d308b18a658af0cb2fc3148f0dd3cc0be0e2634dd17a2e93e0e2a799623ac48c78459965f88f5a45751105f85b9427685788f17e62aea548a79352be0e23d54b2227ab02478c092a24a1324e972698509762d25e88897530c5f85b4b491e3025f892ae256c664ed32c34c5e4cb57447457ca78bf57432c1ccb71c4b4867d6d17913aae9696245e4c78b497108b17d61d8153c604ae95e2d2604bf494296c792514b2bcaf8bf5d4c52d42f49a9750c50c497936e5493517a64d8d5b419b2beedb1a31e5d45d51d18d6754b5c45d4bc823db75b5990b907cb1aa588e9760bd52d250a593aba8dbada1436346e8c7a3a5b5935a46f42beb498f2c60d362d590bd2b2bcb1a31a9285caea0a951cb88cfaa6b68b68b698a675356042e23146257753c16e62b162e623a2d5af33e57cb690e14f6046056d31a5d45d58b6ec57c57cb50af14727c3148f67c3422dd7753d79574c10bb15e2645743e96e16e1ba29e61a225384c97208d152888c5aba5f86982dd5d2fc5c91e18d564ae9752f2608c495d18923cbe86248f15957d7932ce5)
(k 9 15 0x16d2f25d4729690bb152394565690c11ca1ca2865c9532a4d28a19532ec69d8102796a08f2ccc113e2745487f18ea5aea658b48a19755b4d28ac96d2ea2862fa6ead25d84e8b50cb634635a7604304564e50c11ba1cacead219d34e23d5b18d5e57552c0b333a5e45bb0256423d6d304244e50bc8b7304b90c097954cb557511169060ada182b4b2614e548bc860b12ae8a28c9ad215260a860c685eab2608234c5182b6b0234a63c468a1852cd32e46293a177634c79822965ead218212234c578b4982628284c116e2ee33ebe863ae22bcc52755d494374608304dd60416e4d4c72d4548af8b9465bb57c5b96330a6246ed6d0c75e4c105b98e5a8b1823d81304a95745e452c54ad20d291ed785fb165e55d3951153c0ed0a91fc182a58a927c5f9962be5baea2b25b416e53cc12dac086989d0bf09d53cc5060571314658d32d427c27daf1af2bca7982aea4a50c16eae8af93a2ba2e42da4d49f3045a83059d2da5482dc9916a2ba4e8a9394cb09aaba152b68a78bbaba5b83d8a92ba2e62ea5098332c2cc5749d2dd5f31c175274c116a16654859aba2e4d344547))
(br 163
(br 95
(k 9 14 0x304c78ae96903d91d2d47289d16d334304728cd1732750d5d4cb0afafe5d4e9057cc15c4b68af8a92dab48ac9ca181304cd19d2da2be5b4cb15f16d60c3cd8b6ec57c182b69922be4f8b6b4abfaba1e64d41ec674b157c2a476ada17f21c6584d8c12be34c9f16d3cccd5d460415266ada5d4604baab22be067694bbafe17f69433469b16b7aba5ba222da065aea4d56f304548d296d33460c34d850c55fc17a548b51922ea66888982b6aba928b895f15f5a46444757333aba86055f5745dc335752e25a421cae9a6322574ceabe30e644b76cc16a6e4ed5bc668cc8a9304a4aea38a49460975087335810c10cd2a463cb55a413e6cc62c6299222276892b3acd9695756d18b0c50a91dab785bd6d316608ceb02ba8c59af33aae8e54d408b494728f60ccaba5a46691a395bf16919b2feae86996a16e6693e15d0e34d462d6d0cd435110c919a928548a132c33418c359a615d62c9d2dc3ccc55dc5ccb6827ca932c2d4ae8cd2dd1d69557)
(k 8 14 0x16ab6b025c5570c107b44479ad20d35dd5d2ea888c11e62e665832d753145a431454c6f0bab2a4fb2e2d24daae2ea5b869d810af31470c674c09c33146f0caa227d88e8889f6504b757466c3345d57355c32c26c334a944479ad22221523784f86f3055d5b57f1730578d58deae9812ae1e6b4afe0b91ec26c26d572d25d46f28a6593e3cc3ccab98acb82ea3049f55c5dd5d4d457432c4d93e3ccd36bc3cc92866855d7f3042a466a4a32c61cf35b45cca583d8bbaae14e2ead7aa637a6a2ae27c54ccb0a73ccd30ab9755cc2ba889f661c6996eb782ba5b9692da888f315d6bc5a4b68c10c0a225b8bb9e6c385fcb79871bd251692dacd84d42dc60aba2bab684dad2889f634d4f1ab2da1823351d0cd5ccc083056d0b72da5e43057f4745fc66427d97474cb55c0c0a3abfaba7485a58516219a4357515957419abc85fd5d2aec08ab82d55d1ed5966c0f614e182bf95766c9f0cd2c56d4455f))
(k 8 11 0x1b6cd9821862eec396e132b697f2ae32cc10cd6c413a6284eaae5f868dbf3365dc5e55d34cf317f2ae748ac8d295f5e426ac096a5b426a37616edeadac09823026682f4bbada152799530be93e6943056d57d690911cabca321195e4c10bbb5630a6095234a122c18f6d5aee304fb2dc304304bcb36b684893e3245b979304342c0b765fcbc9836ac9d0b73955f19718330ca995f58d5d4445c40c152cc35dc2962fc9d19308ca96bb95e34c27d873cc2e2668ae95213a13ac38d35a42846489d3041ec47aee13a13a61d811693d4699e6cd8d59691695b46698d54d25)))))))
(br 162
(br 131
(br 102
(k 8 12 0x50ca98db16e13a22c22c8115311a22ca90a92f6508d357426d790ef0f22c45b8a91a661b3a1fe2dc1fe4591a2dc588dc89b27ca90b11b4284b6ae2bc83cc8d1b62ae2ae4598727d5d032db5234285431522dc2241dca95b4ed0b70750dd166468ee1662a47799617b3fc1fec39de33a194a928423cd330cc105b96a187284c30b717350ced0b70b73b4224509861c81deb9965336cc9d51a6bc8a986587d0ff1dc5f8a130c2dc7f8c30b761cb50db08b14ea38c35e41536d5490fa0892d42d9ea769521da16a26265b5a1da548cda92292bc9875b575)
(k 9 17 0x6d8a12ec39cc31752fc22c4e9752f26047114216e7a87a8b30b74c4509322a4cb08f0c35bc2a57516f264d32d433a46838854aea2649d2c40ed0fa54aea1a6274992e4274ae84a84d4af15324c2c62e62855d1f430ea4a7a5b96a0bbab658cb71de4e98e0c32d42d4931321264e8b785796a589a67484d45b8935746181cc4e818d195b9234a922c27454aba11a5a84e9da17926a15e26a1bd6f5748d0ed0732356d08d2ba30ca92cc4d44d45d9712341c422c8d2d45e4a913a988b889d8c3574234ef0ceaf211aae952509961de30c2a499054afe0de63cb90b71525f855cbf23c4d854942142b79da07730c30c51da51734d4b7837b2eae92a6d82cab789e1b62fc2dea997755c5bd471cc196b795d11e548274c33bc12611abc9522d58f34cc10399862de30cb71620b196e6194211a05dab6564b79022ee504e90408d61023e8184bf3a4992dc3a42bc9934c524398d3176a193a14905f4578d65fb1615ea193211634c16f34ca716f26595011a3597e4c953282c386584e93e36c61cb713231c5f8af1a6aeb3a548bf85b9422f634a5ec63c54ada2849ab3ac38565c11735c4ed04d9522dc58c09b2dd9d694698b9a6a11ab68d6ae82dce709d24c2dc6195e1525eca10d7aae2baa396f31e45b1613e24c5b82c65b97b254699867485bc5bc50916618285713b543304dd))
(br 151
(k 9 14 0x1da609752de2bc29e658ed39c4c818e73af231ec3818e5a9970c7275791873357d0cd1a519a0af22cc153d710711322e260ac613d3242ecdd1753341ba4c952b296e0b8952648cd61c5e4768c139c3345a8bc932638b797eab96908d16e2ea264a919ab1830466af21823a5712d2a7af61da2c64c8bcb3a1522c64c96a099374674674674992a4c919ac386385bcd196a648324b561c2a4ed0a3b362aec399aba84c832c8d0da5a81ceab952768c38cd8e718e61ca11872ae39c8f53cc15b4549751460fa5b8af1532ea4e9921653243026496e608b48b28a93241922dcd4aca5a4c1374152332609ba0af1772dd650b75bc19d2dd653225d42dd8161cc92640cd8b7132548fa36a3685d82658733258ca913a4a992bc85b87785bc952dcc916227450c50ccb9575c45c4b7304264c91262bc951662fc508e70c932ca930c19d5d4609866682f2d898104daae4c9693245a458cb73041362f25b9576d5752d51d)
(br 171
(k 9 15 0x6098616218234dbf0e9182b29773cc594db33623a2e635e658ae8b53a41a6d79824f827cd35bc34c32a5b85bb0e9898b0b70b6b0e2daae982508e92fc5740e924c69a3a6395ea386688d12a2862dca10c92c41c4b505a84a9420b72d4a768c254479a5574c10a105dd5d2ddb10e55e43359d0cd5d453c458b917e29c5dc63c9315d0cd2eabcaa63425e4c3284c10c319a29ca78b9866aea33a2966698219a69af2a185ccbaaee2f251826cc93cc7d464304e933c28430caf1762e42ea5c8cb0cb2861ba5b93216e7693a11e16e2bc5d93216e50c9d394604274990cb52c5d96214f32c2dc2743e9962fc479ca17e16e4c84c8a72ba659ba0b7174479721ba769520a92ba142638c317e5b8f3076aea2da4785397e31ea791d32cb52e519284658b714e2a4359323b44744c9962f23b48e94e2d49f0c22e430ca117629d872f25787697933c604548bb0a13b4bf05b8c214e1a6898e6099474a923c1e65f8bf92a2da2a424caca325088c8464a1694cf0cf142ce8898d323c2d467af2ae81b6bc977634046b7233d8f2a4bbada574b2852da731e36d7153cc139c1465cc1c4ba986bb83344689d0bbaba4aaf22ba33430cc9284c109d0c313abc94f177574cb0a117507932422c24cc91865489d0a71865896e19a19a619968e85749d3a4ef)
(k 9 16 0x5bcbf82bcc91423c84a9820ad96f2dd7f5ec2822d55b2e25bc3ec5aab22f626a34d9357547066cc194764cc702bcd364cb753c2ba254c93bc67451c5b8fa13e5b45f8768a396a179464b699a7f82a54733c13a5b476a8e738a39de15b2da7f8e728ebb85b5470cd3fd6f32c33a5b45e4cd3fc33a335792daa38ef3057502ca4ecc156c648cd2f60c756c16e4ed5b15e24c53b0ebf83047497533ad59875dc2ee5e51917963c23c53b0ea585b817ec39525d5490b31ba3a4af0b710e6585785999653ade7f82a45a857992388c59a618e4c82bcc73a42bcbb84e9ce326639820af1651d2499491ea638638d315b5fce761d4f1870992bc2fc739821821ce54aea0f51cead8658608b539d5d2dc56c39d5d0dd2ba3059d16d5d53551cf316918233c3264caca182b785b853aee778e196f16f5cc33aa58334c15943056f16563ca794e13b3ec23a30d6f5ccac8186b7ae61ba3942a4c10dd5bcfb594a796e04c95254ac6b78af2dcc90b78af324b50c93a4728649ba13a374c3076952394cf0af0b195eb982bcdd59419c52ca732cc1065a965d4b999abb86183994b15215264d7717963c5a54f304e73fd43))))
(br 114
(br 151
(k 7 16 0x282524166618598b9274232639da19a65aea1753b42cc69c65aeaceb02222778e715e304678c71966045c84799ab09416343eca0ad22c23bc2d56916960433ccd1bd2d2334a95f428c30ca908d2c4c086e9822f45c8468a933565)
(k 9 20 0x3124d8678c757c2bd1909b14f64c9b83349b11e67aae0a755ce7061aae778678294608a31526786094f23c30ca714f2bd5715f0b50c15d45499e2ba584af51c33c11e5c87695b2d46a4c0a1a5a89d172b08baafe264608c0975674c4abe26219726c4397f126bc83d89323c1522645cabe17247a1aab8bca9e73850461aea55cef32c674b08990cb0a70ed2f26599eab829cc10c339d4f0e70beaae39d4f2bc0772bcc10c328c2bca71ce7f832c60aee77a860d30b123c2f67f9361261b62f49b57cc726e18618e50cff2ae19d574a0a8e1869b95e0fa30423cb114a0fa578a7936678639de7485951914f14f5e5350af34c55c53c76abe4d82c57d1a52d2bb9650af1822d454aba12a26c26c9311e6385745747d0911521ec609da4d8618529da7185a8ed254186ac9690549dabe9652ea382ae83c8b1182bc94eab8768c985399aaea8e678548b518231c29c478c12bc29c549960a932c639360ed33c274c30af16a16a4789d34c3b4c106996a2ec9b06191a53c4d9baab85786997f574574cf51c2ec58823cc72d42ecdd0479a61622d57d176304a70634b51812a44c4a76fc33a548b55f4cb0be98131a5a8bb0a72c460b5217d574768a717917d3b41f55d1876a4b52cd5f39c5f457cc7057cc729c604bd08d33412a6396a13625446982bc8478b514631c5e43356129cb2b0e17916f2ee53a864d44d58715261862565187061aca538c76942ee5e84a93530c33cb509b2c429ca95f54f0dd17733c4d4c318e126254538c319e5a84d88907b2544788d3043025395208d57ccd574ff0589a614e638538604992f4be87d5e45f428ccf53c0fa304cf0a908929c5649906b24421c678fa5eaba2f22ae61c234ab9775e46a49d6343524eaea11ab28488baab22a55d0b11321223e8951592746f4a95f4c33bd11))
(br 102
(br 127
(k 8 15 0x8c84e8c68618a76757750c5dc5fc931426386393e1863b84990e18e21d6f0b107927c5e4a917f284a728e65aea1262f4508638a0979186ba99623d2f19d19d2746cc618508c5196bdaea03f8ee65a8611ec39e60ce0ce5088f08f15d5dc508ee1651dc30d3753c768464930a911927ccb09f09f5942eeb890d15265a8606550c50c892f4a730428461cb2a9e0a9232196af8fa23d5d04e9195dc2ea5098e196549861871422ea1ec508b1182bc95d46410d6955d2a4a7060b1a6646656509f17d1dc664b294e0a70ee27d796357750d11)
(br 119
(k 8 14 0x3622ee30d5d2f25057518750c978a18cb584584ba85dccb2ae618b097530eb285085e858523634a7186a7865861aaeae98233ca91b630c55c5493e3d430ca70cf15736c4f95d30230ca1033942528ac95d284870c32344f8a51022ea549460a12746997a1b31ead6848aba3025646055d284302ba8a90892f42eeae9424e86755917717525eab942175284aeb0206728497aca0a111a618509927ab323d8cc8ba86db32b28d68acb322ca548ee2a660cbb9472a66794714e24646829dc327c5dcab986186ba8872855d06d08729c44835aba14e186ae9425e98225e2f44bc2eabb9022f4870c097aa38d08c10a95d49f0bbb2e55cc332d25)
(k 9 17 0x61a9e157594a71570bd16528423c9353c584ed143152284c363411e5e429d692a4152b4a869284784888911a4d833892a8e4dc5ed57284464a711157d5d1570a94941e4a73142a41dcc50609da4947f1650a30c323c4d8a18e31863baee2f6a3a5e0ee51d6f0c0a5e4455f142a48a918222216a518c168c3e97909b18a3055d119043b16304a9286928464a111e3141c64395261aae1365bc304464182a1ae2548bfabaab94e10224a30224ab29492a42a4c165c54c5dca49712a5190c15ed375d450c65c26cc11e64454711e17224a53c9b0b509f4946191e08f15b2a5251e6136608eeab81523055724c55ca19772de51c770479522ae488b1444a734c16503faba629814953758ccf1751721f48c82744bc795e49b07f0b533cc507f16353c55cbaabe2ba5ec5d55f29e4f8a981e4b321c494a11360b558c508528f24984987d27d2f32c09333c528ab8a9054aae53d6565d252be25e6591e29e2d2a3865824d2f13e33c9b29ebd8658a713614eae8979750f25a8ae9871da5482c4b2ac65754f57c2f2a785e49b4bc5e4b3465110658fe0fea78a793e23c61c2a45889d14a2847f04992f61c53c9793a47865d7f11e19723ccf0bbb6697aea6284982ca92a5e3b84949319e628294b31522de3249d0932847f0cb27d7b3ccc7)))
(br 96
(br 174
(br 115
(k 7 12 0x28eb08a79e6bc8cb17229e6288897523c5d5a91574747515b2ae5844d462cd31ac8f1520ca538950752e579065a2634c1acf367455c578bb2c262b7e1961a629c6b0a715e6282a4c523c444fb64c2e45e49a91e1964684c83b8c7274538af315250c71962a42a4a70a927c57824cf33cc3998ebf8af31433ca94dc5fc474a90ad91e2bcc50a918a67aae24a19e3146591a22254a9e2ea2ea88abe5085782a57f13ea38ce91157cb3)
(br 127
(k 7 13 0x5dd116744448eafe04e996ba8605895845dd7317559409932cc51775cc2556509f234f36a460ca398919610d5ccceafe33a28e29caf09f13223451c8732cf319d1921464d8cb14e61d812b22e5790c18c35dcc391e435116fc53c30221a88b362f64f91d2ca6381de638c56048e8a761c2ec1e64f94e31c3a4bd1921e667aee15e11d24ccf4dc21a888a751d93)
(k 9 19 0xbb8ab9b618a172314af05fc9b494bd0cba4a674a10a932c64c50a2208d26c3b8469d21252345491e25411e5489505dca949477314684bc98909533abd8468928da2d51909b0ed21c4798a50aae125314508368c56048e84a8c524ac58cbaea0c52a48f0bc8ca31450a8e538c08618ac9812845e57555cd4abe0ee4943cd110a912a2f45e51129c1dc1dca113623c23c3388d3141c4a755d4f055c9b3140b5474d48b924c2ae8c9424a8508315811a40de628a11932551d15724a5c9521651fcc0851aae5e8499472ca186bb95e9b99e2f22845e55918a5dc2f4284b50a1314bcb7a0c5495750ab8abb36b88c50d23cc5089f186abab21793ccb0b0609f3cc3cccf18624657aee0e924a285812f413e799961812a4285191794d5110679423746c4de9527046a5a512534c3cc6d98ab2a9e2fe12664c16a24a674a124cb2b362ca55cc333c062942ab9262ae32ebfaa66d86186199ebb8539811571815d4cf05099ece9732ee18ab29e69b8b197f09555cbaabe13e35e5fc67aee2beac84d5af34e326678f319615232cbdafe57d810c092644c598f3196578bc95f0953a457d0d18a32e314af942ab8bb859b0226a34cafaf20b326cafafe88a8e6388c8bb99628e2e433a92aee14762c5c8ccaee888bb8db186abbca3360a754ccf26e08d444aba8e24a4644443255730c30c62996bb892892a222eeaba9ede8bb848ccd97a5dd9d1232bc18659463aee658a9ae6d484dd9d0dd97a33a65aee17a2eeb2b2637abf8495775cc57ca38bcaa628e14e6789f186cdaae1790f5110a10a10db44430ccb2757556428ec184dc67b365dc32c6da8e51855ccf2be193444ab8cb51cd305fcc944451d932ae13265aa62ee1ac508cf14e0c919e32c63af219e31cba942a38638a161d23604ef)))
(br 180
(k 8 15 0x63a5e23a7f8678ff0dd6944aa3a0ff4759d27a434c698631e11157ce716131ccb97716151cfb6fc2ea4e82ea6393a6fc5eb3a31ec690d5e46346e8bd1a50ff6350d30aa786395718518d2f45dcb50ff43579029c9535a2f429cdd63431d0d30aa78738889755dc17a73a5e7db261773bc2e46199e19e7d84e91d1f673833d571ce2f48696553cf90c70cf6344344f4234f917a6786798aab824455cbb91229cbd18a634196c697529423452a7a0f968434d8b2ea31465cdb274ef08d29e11a6284f94f2745e9ce15e21c678e70a51a53151d0638e76349d04d99e2bc8e8b31ce31cbd4bd25)
(br 192
(k 9 17 0x29c29d6527ac38bb89d5e44d4b2a9e17539c314c716676825e7d94f1bd55d650c2ae2c699d2f223a4357514f1da16a8e8bd0f323a7f8ef0468c555ce7564a118505e97131a979113ec1893756521a6354f2f21f63bd3d09ea225a816a7fa1a16a8eaea17a53c374629f62465389e9ad2d430e9e85aa3a4a85954f30e86ac2d486f47d8956a4e69c163565055c88ab2c697a17a39c6346eacab08a79655c40fb31c7f8a75945947fac28686f5592c2ce829d651652b21ceb09f62ae584b547414e37aa788696a888a7b12086b7a6354f55d3502d47da8e0da7698e33c51c2d476aae7387d9de9eb7e13a1ce5dc3149d5e42a4d691d5d44f4275590bd13a13ac3ac20e761d651795d4a711d21a4d44dc7f92f19e2aeb0b1a28e9e96a0a718d26a3155714267833d5739c7f92f3b429c638cf0c539c33c73a6e1ce979f637a35a584bc85eab2c690d1596145653553d930d289d5840cf55d61069ac273b1a5c4435750c79371de4c94f594f9175055cd31dec786b4ef2f434ad68659dea38c521ab08142778bbb3a06d31cbb8d099e36dbd2f42cc469ce04fa8ec28bd1ce4e866ccf2ee26a34c628b339ced0628c766431ca3b0a1ce5ea3aac867833c4f93632c538b351c33c6d9de26a73a7a13223413634c6d122195bd2ea19ec68c559525)
(k 9 16 0x15f0e94dc97864d3155c32c7f9420c794239d3153c7c9432aece8f96245dd93061ae250a3a2e4a784bcfb29ed48438cb19ebb9de31633d5718f19ea7849a6e1964446a52529e738658fb05f142619fe46830cff0c49420ff6a450986050a8664cff0e74bc1893fd2f24cfb4746a54f37417750c284d4a5e55cc301dcff18e8e9f623a11d3fd4329c6a54f2f56516f29e5c44dc978ff1ceb195f0cf142abaf22221795dcff26e39c2863b4ff14339c9b94f0e755c55c88af22f876867af21773ec5ed793fc465370a71f6778ab9771792ee5e8e72caa7b262ae1de50dcd1796742aee68a1b3ab88a1855d435c4dd15f2862e27f8ef2324a89b8fb1dacc98528559053cf963c18f2e4529f2ab8bcb3a1bab28d48739373ec769931371cebc87d9f25e87d9656b432c594c74345fc5fd930b98e764d371f214f39c778f955c53cb2a4af98c7ac60ff2f48686a4e70e735231cff1b62f8779f21b639cb2a4ac3ac21ce1ce27c5dcc72e45c4a506d8cf55c13ecc97151c33d3709aa4a26a6298eac8ff12f05c4cb1855ccab98eac867461525564889de1991716755930a3e4549ce4e85c8de9fe0c516a7fb524dd0d0ff0659321867f8a70cea2229cef274444fb07fa1a5aa6208696ad1853b0e1ce274fb0ac96a31c73a4a24a3a8c28f91425c4a547575))))
(br 90
(br 174
(k 8 16 0x125047a4aab8314509e6494af2220a93cc32d4707d0a124a62aae222afaea26eb199e15e0e262862aea23c0f327d810c318aa48a1126126285573cc6584ea22de891ac6a78c086298114230e5ea4a13527ce919632e6bc678af2c25fd1151c33c798a98f355c74a6e09f2ee54d1157cc70d304cb3229ec39e60c083788f32cc55fc3155f5d430e798659a6b0832d5f15219669a2219f31423c67823cc55fc6f54f56c13223cc514734d87494e702e454aea31221abab026586483e9728882bccb09326a314c73a4ff)
(k 9 17 0x31c88863863a225782f4cf29c2ee69857b1a1715f49e88ca4a27a474d333d571611613cc88a8e18e2c65e88e863c64aee2f4639574948895e9785f4c517a62458d610b197a889fe23a57c624f328623a37e79ac215e15e56cc515b34ca7a4a19613a62a5e444e71531e624a0a144424c2b250aae798cb3b455c7d1571528e99e1111961528e99e27c24abe8afa1a2b27691d31d470c91bd1ea4c57d31a089524314c73b455c7a85489295e658c74752f0a728e2e2658d18e69a6af8adafe2be618c70a918e9788e99e1472e256d7f15730e2e256d7f23c1f4cf009ed199686abe4bcc50af8cf1528886795932c979da738d4886ab21f48e8678ac8a3a1a6591d5cc1da1dabb99615e64b1e0acaf23b4548b932c979ce13531c64a227faea0af04d91923a57a5e6485dc771470870c691a7c8648c51dcaf4bccb1a60ff28e55cc927c3fca70af16613523c2bc4357513a53857966798599320951662ed1d2ea9789e8cbafe2e2c795f4348eaea2ea3389794f58c2cc509da21a4e99611a1c43e97a07129c584a7996172ba82a55723c11e659322b6564b483e44991e2f44f89955ca3a4a15221a264549da889a673818a9794624a798cb0954442ae478628a717229e479e614e889a61720a94448f1462226596109aa6e92ac61421b47c8314928da548af8fa12f68c92a3aba99e126a7a2223c54d7f14f24a658990cb232b08494c52329784d9d21324942faafa2210d57ce90438933149a9e6c383b51125e0e73152513d18a74b3217f39c4d4cb8cf25ebe95f04c8ce76854a3aba891849874abe2be7f9360f632c928994641d2498993149d049ac25d49289194725e4d8b8a3222258438d7509932c74abe095444928f34d4af09f0e948c3cccf14f5dc55d5f15722219e336a7a4a15e53d871755dc44432d6157ce712509b1722cd1113d3a42bccb51cd331d81))
(br 84
(k 9 19 0x27c274629ce2bc7786299e11d3141ce2cc6598a30c39c5098e4e824ce704933caf1811ce18a6794734c39c658d33746047f8cf32430ec48af2e4f30bf94f2ee639470c08a136cef11d1650692bdbd07995e368a7847aae6999e3021de658a395e15ec3851cef19e6989b89b99eb197a29e15e9b91d0b18fa678579de64a4a09b1f454c61ca38870c32bc7d3bc1f4b199e12a6386f438871b022e4af1471813bcd307d172c387f8c758cbd086a9e0f67383896333ced4442743cc60450b3a494674a50a124a2951d1490d0b3a03bc38c875dc54d474459d0ceb6292b7aae81fe3bc8744467581196be8aea3a3e9920e6b02928c59a10494cf1b581574988618c0aaea497933c738ff574f325e0a75fc3e97932c33cb281b133d8b55c26a678bf9b651c57b022f277aba92b7a17f1de3fdbd3422fa4947d67415d3cce70b9093604619961ce98a1a1a15741e639c65abac08a50204e70c93bc64cff575bd10d4c49d314274f511109939caf85f439a888509e6bb9250f324ac0aae678316284cf2ee79a6e1e67f8648cf1ce979daba853c53ccb5dc67815e7f996538b195f39c33c27c574e70c51cea78c31de33c31c6795e65aae08e90d30ca0996ba8a084697533c10d31db131218e53a9e14e504ae84ea9e15e6e9ce04e98e30cba98a2e4174a71ba7f9e60af3ec3ed7529e23a3245e986978618cf0d30c533c8714e18a18a778618cf10e64aee18a0bcaee918c33bcc705e8cf29c66cb298e18e32467aeea786385c99e05995e3e8cba3a2f4c919d3152f49417abe83d2ce97a19217a3eafa434fb1810d32f42f4af5742f54f0ae8fa12f2bc6797a29c63a4a17a11a9285f4bd53cf544569)
(k 9 15 0x18a32c2fa629e62be88826c62992192ab8dd11918a63a5e0d34445dcc3088986ab8c70bb986658408224cb18a5e8cb8bd36c29430c5eab214a2bc6f4bd5dc23cc7325253bc31c494c511124a32cbd29c196444a70628d331d4151c1c419629d436742f58925e0fb32465aea1ba0c3374c717d2f5113fc0f615734c8f2e46382f4a7a4a6584357533a29ebe8de821a478d256d571bd4bcba8244acaae6059d494c516207db3a88961374e7031d1161c33cc383e95e0a11f41f43795e6388d3a431c9b8749fe39d631a60fb0fb1c43ea2226433c9b9462cc1571b677a2231d87067a22b1855cb19360ef4949909b1de518b334cbd07f94e34c5d4124af142678ba88f19e2bca79ce06395e51ccf1267489b89b8a395e55c48d4f1a6302b199e17530e508d308f102538a397f29e3ccaf08f1875fc99166738679de9298a1922f61a665a465dc464f311130d4f0929b615e55cf331461cb18e957c0af32c4f9a61c43249283d8db17a748cb26c32caf8af3154731c27ca38d318e24a55c618cb314112698e919615936c3366db0218a224d308914265a4a5e82e426c1ecb911ec08c34442ee578a119d2e6ac8b9b5292815e1fd232a6bb848caf51c6184faae65992778768314cb3cc264dd1471e66486e8c914732c2be4998e74827c5799236c5d8c309b1192e4c70ef186624af88d2f431c6186194e6ea227f81b65c8bb186888f305c9360b33745e57557ccb04da4a5e82f4cb34c5fcaf85659d30223c578c4a9e798a7ac20a129c578cb132ab85dc204af67c1fcce83f9e62bc62455cb923c4cafe09924c61c604b48a156c8f18729c61caf53d25314e72755d))))))))))
(br 114
(br 153
(br 136
(br 137
(k 8 14 0x1492a4af8524af38c1865dd4f2ae6381527185dce357434ccd2fc1672acd331d4706754b5645599d296ac86595711eaeb7e1a69c857459b2a4c4a908f16662cceaba232ac98d6fc4914917552ca79396a431615a479852241f4dd14b56c4dcb35f417d6a5392b2272b487689d5d42d2c69521795a4ad8c11ba32a57cb30dd55d5d59c53c0fa688db2bc2b4c714e17953ccb1672cd9339c15d5dd4b0a59862fd4f14729e5245186555b15d53c166aea92c4952061a9219c2fcc75dc31d4b0c717ea7863b0e1775ad370b3326326549cebd8ba9590e3634be85784797e2cd5d14b2ec5dccd57c53cb19492b60faba86095b1472ccca85e8993755d4d4ff)
(k 9 15 0x1f4478dd55cae8b32bc2dcab99f2ceac9862f216e2a457b0a5a411a5a96715212a6143e8dd2bc3045796eae859ca189c95d152286579121e5625692b661afaa7824463585564bc8c985d94b63569055d8d235a50c98cab1ab49525d53113f28e262ad8af93129e332ad8ba982bc9852fa2755f6a4dd19a2cc3057916365432a9aab62c656d8506190d0bf3355b5d5391770b799551ca58a7afa3357b19d29e29ebe8bea96334655472a419aa7838d8d2fabb871a62af873858cde986bb81796f4c35dc30ce75f40eec699a2decaa86b481babdb0a16f6142a56b694ce85e99d624ca866aea0bb2de33465466952b58dd5f46f46159d0b72de2a57d19d5d466ab6a486e8568a70dd19a51aee2cc39c296618e75dd8d0de98d5ec31a61aee2ee14b5dd435f49b03f9662fc638bb136af86082acc10bbaf66185ecc33345f8bb6348d17b2de5ccce865d371a55ccb79860c72ac31d3914f30c2b4bb39c1c16657d17d6942cc60943634ba82053918227250c990bb57c1864cb4aceaee5bab20b32f426cc488d16e6085f856d8930c598b718e14f2fc86982f2830cbd13f0c35dc2f4dd7445b8fa18e1496949d0e717730c39cb30b32dca90a79865ab2a18e36c5e85a8c107d2f44e98617b2fc739930bd38c8d15b1ba73451cb30910912ee5eb3a9a83e8912ddbd0e71c130a5e57b0b705e89d2dc599bad282acdd1825ecce91a1772dc71abeac85dd7308d186166bb9522ee17e468b996ebd8bb8b357ccd574ff))
(k 9 15 0xab0b59aa5fa8e1312fc61aae29217f354355750d531d470c755c46455d5f4dcdb15316e15e2dd6b0870d524c6584fc609aa5bab2065ad62faae9752fa2dd8b2f2abab26186aa9e77852418657aae9b8ac9961de5385ac6aa8e11951cafaae3bcbf06590e30cc70a52dce30c714f17a5b89b94f2bcfb0db0db53c3355d0575452929f9590334d32deacaae2ba2b29f8d297d5254f2dc2929f83745acc144c5d53f2c65dd570b5a7e55caf13f2eeaf98e0af57430c564cb175334a50cb0c314aab86a8ab996a7ad218632c32c5755753c564cd304196a793f182a29de858ac95d16e50c52ca18c9aba2ee6756915f2865143356930451d6b06697d57cb195d4e427eae93917550cb72bc2f2182ac9d21796141775655b67417e675775745657d4e4bd0c318ea49fe44ca295234abb8b397615a988988b93541a611e59cbc93132d5f52c32c5a4af08f08f32d132623fd93059c6ab0a44832cbbabe2bc7f9664fd5d15f1aa5b80bf2b5672be51ccb0da3b4c10ae8dd2ee5a55917726a5a40fa2a5635d45a57d2ba5c8296b49792e417260abaa785d82dd5d2f25a460a9e578ac8564d303e58f34d7552c15ab49520ba8fa59c890af17957c5498219d304990891826a8579baaea260a95d4afa62ab8af8322c7ace4fcb4a8a31a5a55905f4af32ab49591935154f26216e0c98bb635590bc959635450bb5a4ad0acb1a5e85d45dab2768ac8af9f229e0f665ad22cd7d2e47fa86055d7d58cb90b31772b5590be9720ad2bcc153c26e5686a8c31892d25f4cb15e3e85687d55c614b18c2ad233a4dd7517726e2eeababa2161771f2a79a6be91e1821825c95b5e44dcad96618f1969a8c795219f4d44d58f23c2f29a854b0663caf17731e5f4578f908f2ccd359d134e4e7))
(br 159
(br 127
(k 9 16 0x15e2ec2ba4d96533c59cc715d08f0ad59c4dca333c59cc115d2ca2ba7699a1650af3ecef0bd2caaf98e9c8595591654e40b54e48d1395942659d5742ca4e4c16242ba57965292ba96e1822ea638c693d272524b286355930a1852ed492cab597a7483385245b2dc678b30b728c2dc1a25baca578594cf0cd19e558b295e2dd6750c38c304bb05b8cd1463045842cd4333d651dc3345b85cca333c344c485baf65d8604b72ca26cc703356533d4324c5746e8548ad132688c10d12dc14ea18a18b98ab584b71820b15045287d3a4574a333c4e4b08b0af616eaf98e57825e2b414e5ba86558979666882642cd5f09315f2ccb74e4c739d0d15d182c98fe21a549ce14e1fcb703996e58d5d15d1de579a22f424c5783d96e50ccf19a059ca914eb581142e952ae84e4ae8fe2a4b533c608c68b28ad31a5495d3441fccd2cc0921f464d5d16e2d40acae8b71525399e15d1f4cd28c64c25e4c8d12dc264539463265ac1acb714616a7493616b1c4264af95d26c344b72ccc707d14e2ce568ae8ae93653cc117a2862ca5499a2d6639b62d233c2cc2a47d5744c85696a13216a4a84c9632b426cb331c2a457c5998e5385399a0ad09362d8d2ba1695747d0c489baf63989343457cae9892ccd12ed11)
(br 119
(k 9 17 0x33a50caf05db0e19e69a3eba84782bc7d35411a5198207d28c6396eae85b868a46b28344ad1572ca2d268a7a24d751a267424cb294e668569f6172768498ed1ce55d950b28bd5ac6886899a3b424cfb63424c5c8d30cd344ca8569f64d834c639aa444748c105c98e5b85c946ae85e866aae52ab230239cb29570a331a3eca5039d11574246609f62dcaf0a510b2bce90b71611823558d3342f4305ad19a19a59452b1a123156bb8e718d2dc63473ac257a86a78608ab86a9ce09339caf25e2ac28e5796b2ddbb0b71c42dc28c6995e43864cd5147306609751d25ac9b15d1a61d22dcb592f31c9d12f05f2dc28c8733415e6a8cf0a315a668ac866aba53ca08605875acb71431462bcc142d4509d0564b729ca78678b73b4a32863ec28c5b84e9753549305298e274bb0d5087444d31c61aa66a621561472ac4385f9361562ba4983e93a5b82fc9116e304a70b4b1a4442ad61344730559265cc26d230fb1112ae3e87db1a6895e0bf16e4d99a093334345732ec62c2ba579aa14e669c60875ac9c8584aeb2631a4c56b44410ec996b3a40910de29c669262bc4db163a55734d3b)
(br 133
(k 9 16 0x26e678c70cf18eae8b29572dc2945b95d067867aba5189b9c634d6b29c15634caf3442ea68868aca23e594c0aba1652b54106d94108f165504d30af15734cd12dc2940de5b8fa1a647849ace2727d8bd31c2dc5acc747cb913915a286b38579aa1a25b8c139d630e32ce59413255cc72dc31cca831cb718b55cb3ad63ec930c10d31265b94e2ce0fe302b395a2ce6a8c08d12725b89e9827386395d0cf14e14e5b8ee66ab21461aa698b0b1abf96b4dc5386058d2baab9b60de38cd516134c3545699a578595570328528b65eb1a0e628caf0cd0b963c624aea3e19a5655729218d2e5650c0b0a1815858d0c0aae11eb596159461c68aba579a607d24c0b958581272172548912ba5e8b08ababa1615754916131a5758107d0e9574c0aca579c65b8c289c946152c685e83e9466684d86a866aae9185a58d2ca272334a3156a18ab8c09d21d2ae85395716e28d0d16550ce32bc29c55c5aca70ad0d61dcb72bcd333c0869a6ab860afe5785796531aa183e86b0af1825c85792226cb739d4f030eae9a216e574d518d334e30a716729216f30259d8d30ab08c69955642e455cc49412b4584d116729c3a58759417c6885849129d5d1ba122564b32dcd30ae9a20a71361365b8e62bcd504895d1725b93905c8b729c17caf55cd30b49aa599ce9d82ae6996e3040d32dd8d1ce1ce36c718d30399a65b95a16e39d3d2e46785d92f09eace608ab96e638304ba8498b755cc717528655c5599e16355c33c3985b976a19ce4d86d8ab98e0ee6785aca098e5b853cae8d52d6539a66685047dac60cdaeea48a498eb58c694353c644c68644ad11ace8978ce8ceb266a56b4f466836db73265bc66a86b28ce8e90ce9875acd55741af5eca7b022d6ae8ce9af18161d6516b30e6057518f2ea33463d81645572bd45)
(k 9 19 0x4642bd431462dc699410cd3020cbb26c0aae1a534cc705c9610d3604ad0ad334584951893526eb1ab2869853a86b485b8d30b7625851a730616e14655caf6255d0d2ac20a73545185f85794629d8906a95e62453b3eae8355671671413125bac2c682bc34ca74456905ad8d1665b8694b728c584a75953b0b5aae16659429ed28e62ca5196e16529c55d4f0b7504d34c41652dd732323362ea1e4d50992ca504e934c0ad29c5bacaa1a8a2860ce50d1107d354608c49832866d82ca24d93286569a60ab60c10d595832ba4d86b2dc3546d85b8d526c2c65b85b9aa5d81cd8d362539812ba5b853aae1593549b1810a755c55c9b272569a61a60d12dc2dcd3434358558bb1f4af12f1594e4b34ec3261692b25d856952a18286c995aba85d9432dc2f65d95d55c9b1752ae17563d432bd4505a95f15f29cbb1560b52a4b302d4ab99329d1134c2ac5385b9662862ae5b82b4b50a915a53a223266a9a64882cc50ca734c50c444d316a2dd9518950415688a9e57a621b62441526d8c716703fb26a193b34cad0994bc34d390a72ce34c9d8578c69768c89d8b326cd50a18932ba8c8b31526083f9630e613231cb313a091584ab12628a126244574538991ac29d1f09c9323b8b623eb189d0912ccd30488d11ec639365b9727382dd5d1571590991a2b296e2ae2fd5d4ec6682f466aee6384e4132b2aae9d84e4ab96eae95e1a615e34c30eae9771a30e2c083f8b395ec6937189694b755c0b92dd653a40d296e57aca5a5431571a65acc753ce30b58e913b0d336ca747c2bc9d9454bc58c3553b0748d54ec9896357c48c4992f5ec0af1ec468ab14a6085d9aa8c848c9b0d546426ca715913628a8c95d51c549462721391d29dad66997e1471aa5dcb59a657c3551931c17257828a6d95e569390d14bc2ce4c4bb0ab2444ec2ed9315d5149b18e6a8232ae9722c6578634b950cc139cfb))))
(br 156
(br 115
(k 9 19 0x1aa3121a1136cbaae2ce53d7b14f4d4cb44c7f85485f58955c61d3515943452ca790d2b2bd854ac6619160b357c2ba17d2d563276b489d9122cc6097205b9671fc4352f19e5695f1724ec5ecab95f564c306195a2fc5c8564368db2b419c9b17ead836cafb3a448ae9822ccff0ad1662e5452ec16a59c29ccf44c2c615a8899e2d22ae6791e618ab8ab97d15759c8f2865c8ab85ea9e7c833d13047abe5c9666984c8c1056a6a2dcc30b4972af842cb91f42be3bc990791de57cad1820ad96a858b707926c4c847966304b956415a6189b1ba16e60a9e15719e4da8a0ad1ec264dd15b0993749b0993041161f4274992dc9a8b18ed172af9667f85a8b11362e426cad04093613645893132bd8568b90b926c4c8fe0995fc55c8f166858a79a68998e07d21a3ecad11226a50caf9662fc2248f0f91ba0b48dac2885ac6b48618fa1b630d575f455d5d18ede8c28678dd5f4aeb520ad33c7cb2a040b2a5688934d4f05a96631c08952dbd5a41a42647d3746a4c13fc182a58678c2982182c98d353d8107dac62246086396653cb903557b1ba86a760db2161aa4d8dd15d305570b2aaeb38ab8aba161ba548b1a6aa785a54f2c61f2ab9a619555c574c10608b9574ca8aea6a2ae64c97afaa7af626e1bac38549351a6b38c7aae1791f4c31890679a6be93553d4b44c07617953c812b437a5945959d2b42cac3a7a6095d10b0ad33c60ad211e7c83e9ba0e230e5e48598227459cb9167264b3514af)
(br 127
(k 9 15 0x19a2de58cc31b62dca30ef07d172254b70afaf63049b0ef28cc719730e1350678cebdace15b48c6095f2dcbb0618b2976b386d96561d4b1810b14d4594b71de0ed6055f31c930b7a9e0ceade9a8b70b75ed5928613717b2dd5b15d5bc58cb7abe2ca5dc5ecc35642ca574529863346d95f61cbb19d1670ac97956d9d4d456cef09b0ad13661abe2beb28b731c0a70a531c51b3abc8c48bd8ef5e58527a0a34d46397b17916730c30d870ce93663a46be829d870c70a31b467861982bcacaa597a16e0db2a49a8872be17a538b72ec2ce5dac69d8918b2ac631cb48b0b0e0c48fa5e8691721875ec61d6f32e59d3b1771ba31c5eca35955d05946eaf657cb70a31652d6bdaee0d4aca3527d9795ed672c6a18ca95d50430c2d215a9aaceb48a318233c66aeebc8594cd0a733c352595792ee618b2b7ebd8bc8ef1814d44d98e31e604b52822262ca5dd7b15f0e32febda461865a8a361d4b16b0c361c2d6b394e33abc8c709b0c32a463b2e06eacec397916757535514af06f15657c30466aba0950cd57418677ab22caa1ade518578cd0a316a678519b615e5b82dd3730d6302dd595ecb18acabe61c5ec4c82acc3af66196918715f16e6796aad97605195a3bd4f14f15a2ccae96e0bdaee5e54f26c2cd5f31c28c28d370594af5ed870b3b0e6386196a2b25bc6396953c3025d5ad1691352be638a3674de81f4c095ab28cd031dbd2c45a9695f57952d11)
(br 119
(k 8 12 0xa1986bb9963345e8a78224c35dc28c5baeea18a19825cd6f2bc0ac98644aee14e2dcc10448c35dc22cc133417a6189b33cbb030d775145bcaf179334c70b998628c31c518368a29bd5e4c356c2e48932a618bd15d3540af224cb15d28ccd5a42b42fa61845ae6a2830c9b14e6683789b19aa799e28a2bc22ca298615a5c8619652ba66982ab81bd17abcb0a2d250c28c55cc72de67afa1465e55d15d2866146158b027460aeeb7b3aac9862ee186ab83e889143304af1a69da221961a6618768c331c5745bc498639960c7574bd2e457c31c675111961465eade2ca2f4af9a618ea5986ac8af07f2d22d269830aae8d35dd7b4ed23)
(k 9 14 0x36cd30db2229a8af9f655c30c5282febe8bc8bfafade823d7d2945ac2d55d564c302c57d35e37835ae60de4596b2bab985a9a61a65395e1795f41b457ae62fac8986a28518468afaba16e22c5b26c16c1dcc32b434ca73350b065ac62ac2acc70c75ec30ac497d13531d4b0a91792965f5350c72eebd8cd95e51815ac08a30ab63caf34c15a69871af6bb8b718531e10ec095a26c28a5198129caf0e30af146378951d22fa8688694e5785e87495e619a628630c51936ab8ab8518e928607d5f4aeaae57855ade65a16a799e2be2b24445b9c6091ac67d95e2de52c5782faa795d33d7b44c33c5ec44cbd2ec2f42cca9a2615aac98e14a0c15fc2e56f44c56444c8f30c0ee6199e074b66bea9e29c17f564c317a5baae18628c604ab9c62c25bc36c608be96b30c5f43798eab8678c72aeaea2615d38c63aee57a169b8375a530e58ccb87c94e0af654b59630a729ebd99e2767d8b71630e30cf30c0b52946199e32ca355c282514cf0cd55c2dccb2ec14633d570b9aae6594e0c38c35a433c5cccb5f5572ca0beae6ab8b195661c7da8a1624ec61d7757c654c39411f6b085a4bd96258432a718c35dcc38abac6a795e2ae19d322be95b15730e6556915715b675612ca8982ccce97d2d2b9a8a13217a15e6050d2b40ee8697221a0fa504a532c6bc8f58cc742d2f))))
(br 165
(br 127
(k 9 16 0x2f2b2986141145594c4986186305792bc304db18f2ca678568c11ac1dd6f30c1326195626c5e430c3395a718cf5dc17b1dcb7986518b28489821b68f8b286d8cf1868f97728ca709899d5a4e716913208f2ec39d7b15e053916af8af146388578c4986186639651a918eaf93618931e595730a360c594c33bc31a5a47394e59d433041655ed812860a52865658d17b6048d03043058f2c648b1a1de59581624ad584304678292478bd30c67aee0e32bc5fc478cf57c1166788f4d433d4359c59418657a6a3bd370991722b469c16ad3aea1475eca097764c1269a81f4bd30d7f26c07130c9b09b5fd5f19319348c594b099328c30d7f3bcc73a429c738af05a4af30c5195231c18e51831d692c230ab28a716561cc33bc0c38a922ce716929cc36242ee518374e706a56530d772bd434bc14e568a18cf2f433cdb09516516553cba95d5dc2ca50ca72bad38594bdaeec385d4c697733c6ea6e6183b96919e5a8478778ce1523bc7710e352538574a712a1525689b2ea678db30430c5388d0c32a4cd044ad22f6b28568daad25858d1612ca4d85fc6e8c139c33d4705fd7d30d7703e99e374e30cf32619e718bf98658d6708d3355d0538b533c294b49863442f45688d3043446099abc8ae8688689de36d8d09ab1a6189a9462d4306618e312628d7b326c395e14e5a44dc8f34e39c1b4bd96916517b564b4aee688678c32d42f633d3718d2f6594c118115f6345aaee0ef29d690989692b4609cebc86086084485194e618cf5dc5a4870951362d4e757431a9a8b098d3bc15a9a8ef28c182c6abe2ee18273af6152344b561cbb15d15d3745e4ad0baafe69c9a85fd5d51c5fc9aa9e14f5ed7726c0be6189b0b98be5185eb5209533d7d0991a215653b26778136d192658d5f31d11)
(br 119
(k 8 16 0x12f19d32c5e4ad1821865e4d505d8a7304568608fb0bd48c594ab1ce5c85dccb2ae334a517924645aaec695d354182c6ac2146658e928615d1575e4770a332d750a56d450da92c2c6862ced2d226ed1afab79732d25fcbb97d674275751750bb91a2746f47195ac697d5e45d4ababa88986ac876855c7497233c3eca556457b021aa18628d570be8beaba618738ab17748caf44418f5a4a34bc33c30d5718d0a348c55c6699e6a8918ab17d2ba6f4b4986295115e4584979f615d30ce9048caf5f415eb4aca6354353c3541966aa8e1aa153182ab93614715355d1f28c63ce919650ccf0cb19e9784d9ce196558749430bead2978658e72864bcc11352b2684be92f55c5d4abaee618738304d551caf51417f57d852ae62455d8d2d230634c32cc35d42eea18579822f25d4d516928e5d4cb0d531d230bd052ab2112768bc94e0bbaf261ad2c6815730d872757544531)
(br 115
(k 9 16 0xaf2ccbb8dd030d5f17653c8b0a2a3ea18c733cb49592ee53c988c391e4493115b2d2a78cf55c4c48f8cf15f55d7534c44c989430b1a8653d690d3604a289887ca26ba95e2f657c6994f28629eb4ac256859c8995219e4d88f9a61312d4262b483b5132d42d4c322d5f0b950c30c5c8ad96a5a5610286a2a3e57cb92ec5d42c6ba93157cc70b90f915f5a45d53111e1f211e989a631d1355ccb048a625642ea458b499626c2d4b344c5c83d8cf1722bcac82be5995e89af61692e457c58d1f2cc29c4d8af33c4353108955cd30b48d319e2cc24c5995e898b4a62c48b48baa62a19aa1aa31c3b4cb17650c54831d652c2312b48568a195f5d4245892d298986186374599812bc0be976b1a865c82b4b498632c638b90c32bd4f0a95152f169226312578b908b5143b45d53117228e27a498ed15715d2bc8d44c4bcab952af84988991a166234af0c315e54af615a9a861a86608608638cf182558b48b4aca1794d454aba0b531ade8bcad21822d5a912215a638b397734d6330c2b633d670b555c166538cf2b6af8688d09861a2c985599d12a2b4cf09916930cdd15d304af13517f2cc2fe4d88f33c6998e89816a2cd5f0ad33cd308f17733cc30cf53d59056af215ac6959069af2b48af8d30b52a5754c511)
(k 9 15 0xa196719321c10ec49230dec49361bad2aca5a54305f467b36579a6ab81dc4395e5182c2b298d464354b09a6638ae96930a2ae6785794a5384d86a86a8a746460aea0cf5e5570a715b0af65d572a433cb4a86a2864ce90d355c44459431ce964c69c1a6c4b26b084d8c496534d5753d8115715729c1d2a08578b4861aeab3b121752b4224d529cd30b4aea29c5d4c72aeafa6216a19d5e476a622bc2d25d5310c3a6257867ab2a38338635432bc2f2458af55c57c3a53531c18e8890ea79c628e0b78b797a2acd326a1aa2c4af0af26d470ab9a60bc8be8de5dc439a626d5722291a9e6386994e26a1854645d53528c5d42c24458b1355d4a3196ae82eaaea226986586096a16a11a6585a9823a46aaba2f26895e057ace31d6103eaf22fe638c98cb59c478bb96515d4d45e57d28d1106595e26a34d770d326a639d2a78bd85e58f5fc51c7b17623c1d2bf8c7aea31e578305792f6b08635191195949a8ba952889461750a33051911e1115dcba9534d4c74dccf44c186a78af95e51c2be57857d310529862c26d9826389884c4db31cd547c14f14f294be986579454bcfb))))
(br 171
(k 9 14 0xa33545d46a8b756c2dc2bcc33042dc60828c498c32b47d33c0ad1824586095e618549a60dd08733cad172264658d508d13224c0d629cc312657487172609767386a94ebb869aa64d8af64c458176d99a12ca5e5d530c2ee978c31470b634eb983b4d35dccf3340bb30c33ca30d895d224679a6bbafa0de5cc322b9aee5b8be83757d34c15a19e4c57934c5e54317eb2947173326a98579430af18250d930c334c0a72b4d3182668538af10e54b366da3e04793118ea386a9b66992f0dd15b1f23746585797b304a90cb17e172638608a92bd1909b1b629e6588c98ec986eaba34ce744c0cd874ae6304af32c5dcc30619ba63a5e1732dc304af173182186305870ad1326e98e05694e0d88f26195d1325b9ba2ee2bcae91269a3e1865cc3544ec5cc8b19a618578a32dcc10a308b175342c39862dd5b3bc1de638d305395e29e5c982374e70458a33020bb18c35eb7a86578de0e32bd9b0a993650ce719b1c6ae87199a17d2bc2b216ebeaf22bc8b2d62d426c578c1575730af16a2de2d4ad11f2f223e5795d29cd303a55d2f2698569734d45cc34c34cbb2b4244cd04486934ca95f45d45d4349a6ac85189b11e17d0be1ddc32e632d6f17d5742342bc5f56b2ce568a317d32ca91bcc333d0b)
(br 105
(k 7 11 0xcf8c717eb396f2d653c39d1f1de15a3bc36c264449761862245399a8f819a2b51f64d470ef15a51d6f0276a3ade5f8b390b33c77ad66a8ad82bc4c42655b31cdb0dd2dd1f0b115a6785756b15d09947d930af26233d6f51c33c619de7485b857ace5bc29cb485bca736c33467d7733c594b70cf04d9662e59317d5a4e747d43)
(br 99
(k 8 13 0xc094f4d4858b71de1933bcb794f1471732de58cb70574b4936738ef5ec5a426c3e99e33460a32bf9aa2ce17e2b6738b347c56d6f0e74c433419eb38bb39c674791ce19ac196e6846da3e1de2dd4711928e0f277ade6a845810e65956c98ed305750499fe16f30c5685bccb51c5254f17d2c5350b193a26a5685f864cad0ad26c5b9fead80dab9ab67786195d15d36cc10b19932bab999e1411865b9ba8f9d230e2e6b28c8832da1187594685811875f5670cd2fab98685672e6b78166cda9230eb98c3973302b3ad68582ce2cd871630af64d7342c2ac5958710b5cc59cff0b339d7b0b3a165cd6f2dd2f)
(k 9 15 0x5fc5496e7da3e15d4d4a185bb2e61cff0a3887216658db0b2a5e7d86582ad0b1dcef0bb98616936c6a89a98632ca70db3ec3a46a86e92f1aa7d8b99de5b8bf47c2fc30c5fa3e0db47cba982186a19feb78c08c0a265e4cf3023fc778a7a16b58c991f1933bc15ac09feb28c09770e71feb38c9a9e196355691475ac730b3a8619e182778ff5acc0b3ab496529e5ad131f618233c29ccb16e85a5e548a788f94f42c718a196b3bc50cff3341823fd6b042ccf2dc33d473a55d03a49786a935156a399e1670a765d2f0b3af6609fe89860c6f1433fc5f81bcdb2dc65a3e0d528c5ccc31567786092f05ba5e619433ec0cb5dd2f1b62ee6788f96e16e2ee2dccf53c5d4305432d62d6b49de85ade066a865b8678c594338d2f0cf0fb2dd1f0608dd4d4bd85ccc316ea19fe060a9e42c24c858cf2a54325e574e758caf01ba57a865fcad1322dc30ea197b304659ceb38cf05b87d95e29d0b10b1652dd871ce16b0c32dc61caf0af29d0b0b394e7f8e75ed2f0335775bc30c67a5e2dc5dccb1d230e5bcc13bc0c35bc3ed632dc1f642d9359c0db21d9361c09b5ec7d8db5fcd50ad07392615a6da3226a42c679d219e56cb70e719ebd830cad0ba608538b717b39ccb5d42c661d0b0bb8b759433c334ff59cb18e75ed2f0ef1b62e65382cc5a4bb98626d6339c182738db61d4347cbb))))))))
(br 153
(br 102
(br 119
(br 131
(k 9 15 0x2a6c68b58648bc96227d815d42e6ae8be96b19f57467427c2ecb15d451b02a48aead27f82bd5d0d30d35d55362c51c1863b85895e34c658bf3cc4f84f986ab81e6578cb51d695d4a9861c2d6cead2a99756353105e98b2e69c98109f97e18628cc12f47a8b89429b82f4c13458d13f1bd495a519d18127c61a6e5e4a10c317e5e8cb0bc982b98bc8d55255d10b1862757d031c61942142c0ae232c68862cbcaae142b98cb57460c3cc65cc30c328dd10392abbae61b363541425faa6a4aea18609b21cd50439aa79862d7515d5e4c89810b7986c6aa669ab20af19d2a6a498b0ed15d3544f9425f83fd5b31e1e62923d4c311a3e430cd505b2dc85ad617e30d5361c21c2d6c39860619e6b585acc354ca386a90e7a8bc8c7aa651ccb15d0c315a3556b2bcd30c30b72f2b58baab20bb3fd8f1712ba858658af1a6a3ae6a28588a19e631c4d84f94930c31e11628c4d85293e79aae2926182c45b8d55242eaa498642d6b2b6c381765a4b10c89626198d50c42c51caf14330d9d0c393e29c5e8a29472bd8b5cc22c578524355472bd3109fb3a5e851caf62c6297e31e51c5d4608609129897918a6583258f0c911a1825884d9aaa38568659623542c4af0a31522bc4091a798524c915754cc334d6d)
(br 146
(k 8 13 0xcb5d4b6853d9b63402f49b29ec0b42b68b6aea316342bc8a3937296478c504da8e1a151d4f284d7aba18151c53cc0aae5d4c39935c414232d7505d94207927c469962dc60436c5d4c328427ccb52c14727cc9887284284cb26d5d1812f55930433a53d432a618f14b564a98c98c553c8765c11e304c397a0f67a8a795e5385b5532b2196a798e0af23aaf8afaa62a64f986474ac85d55942c62d530775c4890ac96d57c62d5315f42ca511d05762cc0ad62a62a662c9f21636c57b1e15f30c5650b2d60ee27cdb305575a4604605831a655cb594708d1c12c410e58b1a354235a557c15ca788eabe2be31c519fe3cd690b115f5a5750b89a131aab98b060d5f5b4c5b3a16e306b68ff316b983cc1ecaf36c66c6f51d24c16e498af1424685f8a12f5815753f)
(k 9 13 0x153514ce9592f26342bebaada1471b663d7f5a414257c57cc716eba996438c113730c4dca395e07d2bc7b0c117921c3054728c28a5b4c10c31aa5186aaea508608a12b43043047cb165e4b70b70d351c30430547284cb5ac6741f41f56d14256854cad0ad30c7c87c95328d751690a12947c9962b25b43e4b8aea6a830d8d0a993e2dc61aba0ae936a38b7186b6982ab85b85faa60bf54cc726e2e65a55d0c08c099d564f315d354a1a7e0bf4e49b8b49792fec385c5452d25b431ec3b1a2dd4353c34e29ebf95d13f5acd50ad159305390c694e15e60a860baa6263996af818d5ac63571564564c59715d43825c4b718d1aaafada9f8b694a31e0c52bc619e62e657ccb053ab253cb69aab48bc9710b10f32e22c45088e2e65bada19626c35e4fb1a2dd593055742c28a7c8be862996b48a38f315950c1f21e42eae26055705888d152224cb5a59d0a115b5142f20f95e4448448af63d9d55c314cb5a4ad1691f2644508bca863c88111226e30ae2508a95c4568a9051a625082e9d52255715716917e34d7113151ccb0ad9e616951ccb6b4294568a91127cb3a055c935653f079b4a30d7155c578ab99618eafa623e5b55d419d0af1e53f2620f2b4816d9d31a1423c969225710892f456d5d3551d)))
(br 127
(k 9 15 0x2da0930f60f63b85093e6284fadac0868aea30ca18ba96eac8314db17eb4851cc114f61d6d17b0c15b45baba8885dd751754fc50d0752428ea196d2bc11e2ccad8548929462b42a4f35b42a5252d22ea9c892b5a3d94157c4fd430b32b62225d569314db0c741cf501ec6194250cc10c12dc16e2845d0a1304304af3cc2a4799432b4514be9432be2345b95d4e42b2508b195e15a17e162284ab14630d9d5242ac618c1272aea0e0935b49c8b699d0af50c628b1902b48a18a1a962da34559634302b683456d5a48d08d08d2dc2345b8b330415f2dc9d2055d444dd05e9712fa152a28564f55d46755d0f55b4302ce82a4b317eba850d752854941c0893d45e8a15b43d450aea272142baab2929da0af14e1ed2515a28c798a78bbabe27d1105e85a4bd5b451caf494634ae8a7857a8eb6a224687a88f15f2bc674ba9792da27e5e8ad93f1dc57a4a16229e5752528c2bc438578ee7982ccad8478fe2d2524a5946ba85688f0a726e3d8f20ee21c51ac614a57a225482ad3f2ea29c4584fcbaaee5182f2a595f5dcaf0b32ee222b4a8e15f0af51d6918d2cc8750ce3)
(br 131
(k 9 17 0x292196b484f858ccb2dc2dc4f986a28274ab18614330caf0c684094951430d6d1525693e1566585a4619795142a6b49596341f2524c35d413e6594917ab685e8b6a92639aa1692f42f4579aa08d15908d5256b23c354469472bc11a354af0b6a8e2b2ba96b1025a8acb22a28a2a725248f0ad0d15d49c8febb956068ab23247f0874fc31aab95e8582ac5382ac8708910e648feb78c6843aee58c2ae5156d2ea67439eb498130e2daba8d9b1a55b1e47aa613129c1e428aac9123248f047ad62eaa482eabb87923d7d2bcc334cf505d443ae62da5fa8e13a2fc4f96e1461422745dca39823f95654c2dc4f85bcb705b8a9274ab5dc3142ad6d54cc70a1061192244558a123c56cac85dd75574ab95327c14228d630a92744597e11e2dcb697709f26cc130ced0409560ab4449f0cb08b27e50d492dc2d2a1855854a86b6855a8e52450c3ea8a5784086593a2bcbf14317518e7a817e548b70feba8aca7e0fe234c14440fe558bf32cd117b2b2182b68ac942142ab8b6a9208b23c11e285871462ea4584d9824f8a489d2fcc30ad84fab2575112dc17eba83d57527c1ed3f1161524e98e18216e4e88b32ced0234af3e456451c524a3b1e578ac93e458cb17e116639aa05d4b4aee568d118a21c22ccb1fc0a31727a90e1fc21c5b8a188d26c774fc26cbb8be95a2de5dc60433ac78c95a4baaa631e31ea98a2ad628a2ad472fab38b597d2daa486a8c31a2ac9ea16d2a4408b691a08d2a440aee30d11022aee2eecf83d4a92342b4c318f5247723c0bb88718635952888b694920426ccb2fc28e4788d11211e57423c7c95d162235471752baab9021722044688908d2ba478559365489888928a5e4be981044952b695d524af34cf3)
(k 9 16 0x5686a9393e46086a9c62ea09f3045d4698af8f671a8e5f81814e4f94dc5fa161590c695aaba7e06595727ce31731564dcdb44cc70c515217b2045493a0a92d2b686aa622bd750a91a2608449770a9304d3056ada5d4498af0dd15e559490ab4441ac53cad2222bc184504ad18131ea7888aee2e414caf1dc1f24e87c90e479a61470a796727c93604102ae8ceace169674c095d51caf0c68bbaba5d4d3086aead28608d55b5571750d32d25d5770b3b1aac95d444262ba9a5524bf4fc2ba608bbaea302858ae855d5d53c204304d156455c55d5d059cdd55d591dc18618268ab2889492dd3717514a61c578e19874fc5689f94214f56c9b8f624c5dca78ee284558718bf5ec32421cbf156b6a7e27e222a7a6227e344444bf15e13a6594a54830e52a9e4dc2ac68a7e5b84f9811574744fd3113f5b45644fd1d13f4c4b690e17e0a4aea6053f3b5770b6a7e1a2b488b0a50f64ea9e2bcc50355574fd0b31cf3))))
(br 131
(br 156
(k 8 13 0xbe97a574618dd0ef0ae972738b395e31e39c33a2b5672bc2555d3a415d2dc59c549e6578274af30cdd51405eafaab9632ce5796f05f5572d259c55c2f5672bc27456a8a26aad9cec78dd44c274628b90c109d2e4f30e70c59732faab986778c7849aae1221de4e9ce74858cb49222742de619de5e85f861ade6eab22a61864456f0ad5d454cb7ad258c54d6717955c5e488aee18d0c33745eadeac8b1839d1126aab95e021cb554c2e5572b2c6932204564b908711e798578b924c558a918a4e85648f26a25411659c811567384792619d55caf2b46f454cac9de1852c6635690c6ad2ab873ab2478ab95e5e8dd63cf5)
(br 174
(k 7 12 0xc50559492aca3ade39d133a428a558b71ce28a2822dce951c67474aee578578b19674fda739c27462c74a265154716717d12a2bce716ebb9532e439ca482d4e755c55c88ade1a2145254e92bc55cbf30c2542dc9d0af26c30cc13742dea49570950ab92a4e972023cb967ce7302525450bb8952fc5153f26c32c1d2a2af62d45495e798548c11450c0a8a798abaa617d514e72e42d6a4813aac8c92255730c316a396d2bcef)
(k 9 16 0x5caa61ce2c54707c926374648c22921d256889874a924e83244c95a274f50e70af2b56d17a5a85a92215a09d18f1dea9b1a5c8dd2da6083e42b4e92d46e824cad2e41362bc5a86d3a46e962a28ab84fce756416ab682e4e71ea3bcad05c9f239c7793aba823c5f8a4a7e5a95b0b9565811630c7a7e2d4f518f2e4579772d631e1ea5643d4b915e9fa162ae61ad213f5644fcac96739c42d7d1671861ea4fd0b69c3a431a9f8c33d41d2579ba1ba13f21c619ea30257aceb58374f50b91692bce706a91e1ce5c8af0b93a46ea1615e374b763c61c11a5243d43b986478e767c39c274e91ba578bf5dd452ec4c48985ad5b17719130d53222564be9473d409d4445d4c695e7496d0ad0c9186ba8d6ad2056b02a48a3ad2be8b497a1750812b4c913228e5e8ba8bb2ac61ada0c35a4a1b1a7a96a09d5641cd0eec6ab210e8887797a618618e94c4899820ad16221cf307915e21c5241bca395e4e9aa03e43793a224e911a374af2dc1dc17b2b4791a22e45f4b53d42dc5f5772bcc30c78c7ac65acbe96d0a31aace95e1e66584e8ad1722d4f509d1ea0f2619ba1e856417d6b3d4578ce87a9495ac31a674f5564c305c8872d27a8568ee32c578e942c3a4b72ed455bc5d4292b5a620c930d5316d3145ea2615744c871de167634be9721752e4b6a7e30c2dab485e97d58caf39c2c6c68b1afa7c8b48beaea6342fc4685a92221d6d13608d55cb91692ae5b4af3cc3120de4942dea997759d7534ab699d149047a922b5811492757d0b6aa60c35d55763430e2eeb79110cb63d5328617abe856a8e0bd54ca38ad6740ab63c77aa61ce9f8234ab51d6d5a4f502b4af5a4dd0739820c33457d2da0ef08f39cc12341867795a1e611a5b8933742643457511a5f45f423ce71865689d099374f5514a9)))
(br 119
(k 8 15 0xa78274274bd2da2b2af9862e424457d8d2faab8c33555962d572f48928e4e85e8892a4f515f3361ce13a634f362c7d84e8928d5634f953d690c356c2bc7a8ba8c6a9e5495d4fc30a53c15d5e45d56931aacaae18557cab8a197953cbd1571ce2ae479435b4c33042743545bcf92b6798cb0fb2b439cc15149889f84ea6205f354495810a39f20a79f22193f0da7984eaea2b4316a7a4a548548ad15732cbb5a42de7c82a4e73029fa8a13f2741b4a95751d)
(br 115
(br 156
(k 7 10 0x575632e4b4ace2c6afb3a59c5d55f5dcf532d8d23c5e97d2ae8985eb1abb95b352bbaba1622e4614ae97ab485c9695f54f0c72c630ca28b485491ec6972172aea9e18723c2a5571592f42f49aaceabaf211eb4b1a2ad772d266d5d53d13304574b495e0e78bd23caf19689b1e11323c23d7d55caf8b488f08f14e15e6293a15e5ea9e7c844cc38479452bcacb1e0b521cac96357c09d444769ea2bc2bd8f5dcb3)
(br 174
(k 8 13 0x186444314f30c0a9e7485e85a8a932c5b8c308f08f5dc55d4f2e42d4619d2448bb85cace2b288996ba8b744c51d1d1591d261abe1135e42745dcb915f44c8e91eab859c47a2255c8e88e90e4f84a88b1e61d22dc6719b1796bc5e45baee2da314bcad211e59c5b972ab806131c9d23c2b6b8a3a2445a42758530d2553cc10e92bc2c610e8e8ba8a5a2289abe22211e6a9252bcb3062aae0acace6086094f49455d112e4172ab8b33a42ce0dec594f2e4b705b9672e4f305b9d2354888f32bd3f)
(k 9 18 0xe90f905c8c53ccab8cb5a45993a2440f51f2a79a749469ce903d49d15a47479162ba8988b1624234569722b63a455d691751753a5310e911d494f9184b50872ea13213e8882f95a7a84c8872d28e88884a95a474b917530c1967a8b91862be08955cd513f2b4a1ad22ae5793a0b74fc69cc7a86a2976095634b49450a195721c5ca62172172ab9772be8e8c306191d5a40b96351d186ac88e827d4729e898928ab92a12a4d4ad2e581184c11252222ec32c1327a8b91865dc3e45ca3aba8989692b656455d4905b96369c3145c8a755c79a7e13f4954f604b528ad2823aaf9570bd0f93154f4943151108f354336a7a8608e98a7c8893cc2e4599961770c5a4ac7ad21322b2929350f562cbb9590f947424a7cb02c799f5f40af1f2dfad2c6aae179634c2892b9aaf8564c797715e7a8bb823cd3ab632d5f2ae5a5130ad4c457d1d5d415a474be8f30bd1cf2ac3155b494a1ad2a796a30231a475712ea2ee5d55913108ea62ba8ba8d588eb02ce9995642ae89b1aaf82eec69855654f03e46152557c62d574745d4ab86591117955d5f44c37a92863d5718f4958d53d693040c13e58f33a31659cbbaeaa2a9613a23a274f509d2e418a5d53111d3e45d48913f18d53cc13cc59c3e498aea1722da57d754fc514bc9752da608be94f17a2eec6ad2a1844d6d11323a4fcb688ea622e57513f1f24c45b413a5390e608af172c082e47ab1a5f4b68608a7474226608608c5474b691e2da5f430462a3a798c789333a5b48e817d1d23cbe95ab4aae2625b427e262b6982c68af84789d11a7a89116d44c6186895e31a9fad2034eafa625b4c51b42cced27e27575444a9)))
(k 8 13 0x17709291126cbf02fd31444870b913121cb705f9825142fc5b4a94c47a9e62ae32c3546e9ea2625d46093e1523044d85a859a221962daab9822225490e2ae262439c65f82cc4897e5ba261221d25747c93a1d25a86e8f916e548549e65786047a82dd7755c18131a5e4c10c3ae2988d28c91b3564be860aeeb4aae7992531d4f0db0912de2ae22255cb957455c445672a4274302b396a16753d5d152579e61493cc3ccaf1d2858e315f0bd69c22243a8e27c2d67aa162a4718498ad12a7a96a17e6088697214f2bc13e5a85a91e7a8b699d51460ade2ee474514af29eae855d1d1674c41b4af16b2ce7a94f0ab8f515edf85a58159d772a4f331c15d11e579d22baab84391d0514ad2ba5a8a91ba579e61753cc1673ccaf514234a0aba38cb92dd3f)))))
(br 131
(br 122
(k 9 15 0xac87a2ea568ba8b39796f411a538c324a26a614910c32558d0254c31322c8814f4b9034859b1a538c30468c35a4c4a7a2f2629522be664234618a093d1b35e42dea995f7042a6c2b1a2c8349852a411e6192a5c93a1812ee2bce6892b7abc854c4c88b5e45e55f63427a2f2c698608d695255a43165dcac986031c8b132a9b0abc8c0b4ac5abe6f4c299d5a469463d8556454cc74949d063b0aa086f4ce8af98f605250ad8abb16929a531ab28d899d0c7b3ab49913122a6c2a824897a16e1325382de568f22bc2755f13261941374604ad963181054af262d5716950c63d670bbacea28c384d97708d2ac2eeab90ec784a99e13a23448cc35bd531c132211e2a64caf25eb1a0b785a56763d4518f2f2ad93a2de19e22248d6f2355309d2eaaf8448ab1322be4085ba8a2d24a84097912aad95a30a122c0856c815e4bd6b416f54cb3b020a235ab49993222d2c699563c5dd5f1696253d2d41d4468b79565e42a6bc828a40af2c795922c2f416ec3aea31abc8c78b19672dd452d416a224590b29127c8c697a1875d4bc9452a4c308d1650a936c61aae31e5955b06795f31ec5aa617a1e559494cd)
(k 9 16 0x2ae0619725045a8b2aba498c78b52bce9056abe0ad6142a53d2e4be8a08c32fa5e85c8bcabeae85e95e73827463b526e8c382a4b52f2574136888dd30c0bd10e9197930cef5dccd02f58b1e61e61e6c598a18a738b30bb9e6b387384aaae748cd5743145e8224bd0cf234cd4940ad17a334cf66cbd84eae6334bb8aeafa77867b7eab96705eb163a468cccaee1d2bd9730c50bd1773043049d55ce757c39d6305689297a31615762c21d9d23cc10bd3342f49d3bc6e8ce9d2b7986ac830c5f4ae99b31e579d211131217a2057d55cb182f43146085a97a47aae58cac89e9690b555d5b63c504ac95d15d58ccf39c2ae61941375130be89527432c5dc61cbc97d30c5e58f1967784095e668578ef2e42ee0db595872f22caae8cb3bc136bc84993a136ae8c30c3334f30a70ad5e45a8778c395a61877aba739820e722c4d4498e730c16e5a95e1c11e457a821992d53d04d12aae824c1147c95e5a8ab89322c67541274e9034858c7933c2743bade6182dc990b18f25dc4e9865784c96f09330c678bb95eae857a820a1857ace4c8a761d8f37545))
(br 119
(k 9 19 0x14618228c23caf30c2d6a194e2ba2ba31c5eade2ca2f473a7e19eab8b58c6985574c113a04884d9125ea4a29c14ec5aba668c684458b574668ed5dc1115edcf1232ee17d575110518ceb1a438c72f56f0be860b16b497755c5dc34a644bd0c115acead2af986ac8315a71ce2a65a42465787f574594b095d5ec38c574a72b6db843b56bb83e4608c524448c60b1a3260cd2c419ac6ab234eaea463e467460850c9d24466ad21823e4cb8cba462d94e2f65a4c68172c68b61822747f21c2e43f94e28631a31a5a4be9864394114329c910a733430c2d2919723342d6478c530a3a491575775bc24457d8d2e60c6b1618ad2ad65ec2bacb97b64c18a62c910910b918ad2ad65eda729c65463423d111115a55d15d18d6956b15d3b5771ce9f83e561161304cb87c86255d2ee9f82f5bd32a63463d9d05e91e35462abab48e695d0a718692982c58674c69955a59115d56c26c618cd5e5574ec09297ab48b913f28c8706f19eab83544493a13a5c8244d514613a4c8b48a31325497a3165dc538a33346b0c6ade5a4735776346396930e2debaaa62ee1855dd8752c61cbb9592d69f86398d13d33ab4abe0db4fc7c8c30bd3226797755c18d5656f18d57c2a44e8a75a42b45a4ac93a2f45d4ed5dc5946f4cead216b2f4f955c5649f853abe186bb844aae66b164785944956955c57d8718d34a186b294109e986b4aee1da3343357715abaa860658ed2a46a8b90a594e152bb95a10e31abb8a7275232aebc81f2ba8baaee57cac8c397714eb28bcad29198a7a9450d513a2c4574cd0a308955cbd15a2ae3347c99327e628c098515d31ab498219e19e5a4bd182334aca8613a2c4574af3a54f)
(br 115
(k 9 16 0xb28578bd5a42bc2045491ebb829c5a9632e42045a84897a7a8c30a7514cf11316a1d232a644cb8892d45384798a578cf3e42e4a286199e60858d5715744c3e455c55ca72b689856a8a30ab1b0e2c65dc56ca0a2609a916898bd3047f07988f18f50437a6047ab0eab9453e4bb844cae96328a479432ccaf0870769222ee5a9ea2ae61811e5caf23b423d5d0ba8c72b4ab986b182f4f52bca2829c63863aea15a3f91e2bd1333d6706ccb533c574c11863e42cc31a5c9821635745756933c19b32eae972bb85d57b56d590be9661227685e9591872cd692b631a31a9a85caba608f94ec2d42d5871da224ba8bb85e96a678548bd5a46745eccf05ab4e598bd8b332c5ecb756c2f4f93d55f0c296a11e5e95f0ad0478ad57cbd5a411e5e85eaee57af65dcc497918a1169a830ec69b6575850499b6314770c515d2e45698e30a54823cdb1325e98216a5a4748c28af95a3a413a5c8ad5e457466cc497262982ad857c748990af11e2649d0234b488123caf434b518d30458423d690af11e32a5a49d5f4c518515e15e5b97d2f4f914b11e6acb18488b51aa0e92047c91a2a42ce4897a11aa28ab2bc2d4ae8768b55f463cc9ad2116bd81bc911562a42ac812bc1dac09771935f45f55d1812fab1879af66381792d28694e5c88f18618e5786181e448972478ed15ebe8458812ba2449b55cc533d4f0635670a768c56d951af1411dc35ec98b75745756758cb901ac4996e5681acad63cae8749121672e4db0b39724c88694e15e2b42bce91324d82bc568f9654ae98aa785e8db18a15a2baac84687732a7685998a36c910ab8ad2047995e042c5f434ad1d20ee5982f8892bc654a72dc314634ae9661660fe5ba1a5ca760ad15b2dc2b4594b497a488a9081077264b52cc2741664c96a31a5c8a917a16e55cad1e6b38b296950c5d4c53d53f)
(br 159
(k 8 20 0x3365acf30a72cecd97b31e61c624bdade1fc548b515726cad9e62ce31424d0d1673ec749229d80ee609e61e67497205e92228d3b1727182d4f31773b4cd0bba762ee5c85194e1aa3cccd42c2f42ccb913d15a165264ba95227a5a9ea054aca7a95e1622765c8448bf18f2e4cd0cd0893745a8ba9527a84ecdd0b11ba604ae8cd53c5c8a19ea579e61d2057972c798117a5754f071ac2594ae8488b93a53b15d0ee24d590458bf3cccd18113d0cd112c5ab259462d75141674564b33d50b2dc12a42c5a9631112c67d8ab9c65c83ec568c7a1a374ae95e2f45a43a50b1b6574718858e32bd5753c2b218d53d810b55dcf31b62ee768ab87738ccd0d50a312a18a4d8af3cc087564ad8caaae2dcb518d18d2d46684a9852b4a716350462c29c47b1aa7a167a99e05ea161e62165b96a314f50b19f63a42f4e313d17a7a97215e6047a97753cc7)
(k 9 19 0x2262f46e879aae1527a84697b1f621a5746e863c952ba1d2468c79ba5b8c08dd29c66cc71810e930285aee11a2244099a5787187195e16e8997a16e36c5a4634b1a1614e2ee23d0b5bd8b286177204204cd05391a2b4795e462c2ee408cd11a15a234795e4af18a7a8355950b5254ae85a48703894e5785a4b92fabc82a4af0349722c44098a15e5748d6f41726a8c111a2c41a4a926d4f18651429e5c8c517e26c26c7715e6684a8b53d415e7a9c62f23a42244689522c748e315a5c8254c5172be8bd1955740e91acaf18a48a9e21a2555907495e2b5450459e615a7199a11a3347487995e3e4c30204b90ad25415a4a96a0d65eb160bd2d41e4ad5e429c5c8ad05e840a7ac596a478568a733a0ad20579334629ea85aae08d19a19a7a9e615d28a3663344aa9e798122538b53ccf50a930d5702ad8d0deb0a36c36d8d2b4629ea8987988699b04a9e6be977064cf544d6b05585596ec98ab9e6c7a9e31e7d95eb38c0862c4a87aac6564bb8e955d0b05a8a72b22f25c8cd55ce357ccf))))))))))))))))
(vacT 2)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c e0 e1 e2 e3 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
