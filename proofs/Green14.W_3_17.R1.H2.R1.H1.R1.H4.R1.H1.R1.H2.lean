import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2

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
theorem closed0 : ClosedP 2 [(276, true), (277, false), (278, false), (120, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 276
(brp 277
(vacF 277)
(brp 278
(vacF 278)
(brp 120
(vacF 120)
(up (br 144
(br 182
(br 162
(br 200
(k 8 16 0x284a18c99bd382a78a79a218f53da105a942704a7b9a27e684604b293b64cfb05996719325e7d9a23465a8799a12ae649321521921d668452952768838e711b3b4b50f323641c50cc91b434c5bcaf0dd2ec64846ced13b1da374692a40d327e1a9525bc5d9ea0da375810a9176688f726c374c30cf1ba578375813247a8921e61d4144648da0a21b43504c9da3245d2d4346ab8adb0e286a78b795b10761c55cc3b2668579334ad19b18f25ea784bdbf0f725e64d4f18f46da120e35a66d5b0c98db46c83aa642b8a1ba2b42b4c913210a1521a12a4a31f42dc4299a2343425188d264374ad3440f359cd103ccaf59cdd3ec2bc838db19235ac99bd057b1e6eb0e1e16857967430ee88abb4615a3242ae529da1a341cb7834e8f9673b469d79346c9b8a33659c64ced6f42de76864ced69dd11b3346bbaa630e27e6f4bb9a22ee76b1e3b631e715a368575)
(br 185
(k 7 12 0x2eee49756b42b5c106699f1bae09753926d4d68618d39c15ac3ba4fd6b2fa6eb3ac087d8dab0e1da5d86499a176b28eb724d9ad62ee5acc30e4ad6d199a085334ad8f70852ecd115b2fa63c72441d5b5ac1a2bbaa66eb3a16b192c099334e63d7516b2fe17714e1de68b0e0ebb6669ddd382b58ed3343a6c79653462d447cab9da2ca7d96b64cc16643a2c38fb1da6d43b662c7d87dbdada9ad1ad64c6b55d30571)
(br 195
(k 9 14 0x5dce08e2a015dc7cb6a2eec699a6f41d6838234d10eb1f266bb66f59d17731e6756f060aeeae8306b382e5e963db50fb6d4d9982734babba2fa63dc519d3d23d260b7a182182da9c57059317f13b2ca6089f9772b6ce8618c90ab9653443bc6e95b30c758ed30463cc596b18b5dcad87995ecebfe0db2d66687599220e2dc5a8c919a568ce9770a3594b598e18f2ca1da3cd5719b56c9b18f11f36c7f8abaeee987d9c15ac1425a9ce60b26cc8744a11521ba56864c7d15a374c9061aee3ac6895d050b826e9933340f35dc598b2a7e1a28395a2d61dd675992fa6ec023a2baa921b536c3a6e89c50569ea594305576d4cd1bd35aae8595bd08f8e731636cb2b7a609ad38ac9ae21920f366c46dad0f36ac2364bd932cc55c36d5b29463cb588f8e764cdd1d631e42cb58d5b061e6738668c74bd3f0e719a2e46ea0e04d9327981e65a8a934c5d19a374f97141f45ac9116b050ad6ee8aeb8a7445ad9b3743ccc967581)
(k 9 16 0x2366682dd1b1a666434c326d08d3334a90978f7374a11a13256b0dd3ec2a5790ed2e216ae099d0d333ac097971467c604f93323241eed08fa0f934c6d0b52a4528c08912e4604ed26459cad8c7aae1a6c997706191b56da31710ed604cc96a0d31a13b5671ba7d8e09a137a64cceaf25683759913b2cad19711773265bcd09f6332332b39571572ced09da0cd664ab96f326e08e0855cb3b1e595bd0a1073aae284b2b26cc8d08734a5142cc99a382b783cae19c52b4c9b3abc9823b629e7046d54cdb19a3b5b564cc794f3fc73acec99db1dd55da10bf9932aed0ade2ae4ed5d1d12ba3265758d3426d5710912ca2ae50863d532ee56cb3868aae5ad930eb2765dcb395b18f5ac8566447cbd92f21e2ee342eda3633d772ce3fd6725e8d9a153cfb21636d1f31c25ca796734c3b50f64c704d0ade3263d4b78b29a2838f72b420e29e57571634da8c79a30f723650c2b55753c59cfb1675ac37642abad08356c996a32656819aa7b1e5ac2b5576841a6ad9a1182beb82f68ae8ae9921f65acae9ba11b2de2f6ababa6fc41d8f2eec9869af619230466aae1827bad616f574fb684324ae8abad62ba5acd397f375810774a96843ac6682658f2ee59d931e15bcae982bc8d58cd2f61562ee55d7b5741eed0ade2ae182638b3a3618e46d791a6c99a2ce829eab8a99a746d9307b8d35ad0706391f20e69ab60bd9a2ab8fb0ed19ab3839d8f18f59caba9e2de55d5d0ce96733c7f8b3a1e2ce574af0d30dd30466a0e31a604c71eeb5b420cf1ced085ada131c39ceb0d307991634c8d98e43c758344d339d9315d1a1345075243ceed9811ab68459d7b2ba56c39c39c83b5629e758d394f0e359d1b10f23e59c69d4f34d930c70eb41c7badebcb8a2f21c5342bc9cd5bc685d133239a3327d8d0ad631e342e29bb0e2aa6da863d997357964c38a68c7daa632454ced0f75bcb58d08ed55d815d59b))))
(br 161
(br 102
(k 9 15 0x758688689ba30e75a0e38c7684fd5918731e47c146c7aeeab833d5770cef097ade20e645870c7abe61cc8a7e27ed0857d3f15f61c97ad21d646c998b4a7e524704e4b0ece90a1862ac41c1a66198729e8f9b62beb490a10a53d3f1a361c5e457d8747c68c5f58755c2de4cc9fabe31ea7b1a1a64fcc38c35dcef07ca9e6e8ab84f90b4fc63d771634bce30d31074ccc38c38618ee2ee1a44cc7719e186489a60f93bc2bc69a0e45aae18716a5dd572b217755ca49a29f9e65688f82f427ca7186838cf29e4bceb047cd330c41d330aba0e688ab99e79855caf14e2dc47c57a0e6e8b78678f34fc3ad2f1591575e51f3b41a1332afade4cc57c57b0e2beb4853d3327e5dd591872ee3325a5791a1332798678bb9795a44cd7330ece8c39330ed5dd7d55c57c9f868ad24cc53d87214ef304344d18c69da2be3da14af2b22e48325e931ae68b1afa3221b7785870688ed30ee4aae0ed30ec7ade634b4b3a27e2be5cc9fb9216e41d63183322b4b5a33e3ac27ce31f24bc23e3bd872d22d2cf96331a6187196a077b0e46d7733e58c55d9317317161d3f13f634ed1690bd2b25c58d17755d4f6d561)
(br 93
(br 186
(k 7 12 0xdb5a4ef1d618673a5ecead23bc314e73ecbfb6660c3ad8f0d35dd3315325e63d790eb2a6e686d8264fb39c68ae619e4fcb79671a355c2ee63da341d230ccae6684c8ad61de39c758678eb644ed0778e72ee508738f51d60db30c8e86d8c539db32dc39d6705fdb3684734d5b1216acc9f21d69785dcef1ce16e32ceb3b55f)
(k 9 18 0xe31d62d66e8d1644644ed0f73042ae5e8329da11f58c3ecdd0dd30455ced6257d0d10dd17a60ad21572a5c5076aae1d62343eb2207d2441f4c51ba34460ad2ce833c34cef30c144d119d31e7d89f8ef4cc322779da56855ccf0ed0ab97a3b5895f43ec608d1312b485e8ed0bd67591069af264430cd11f63b4ad0f43042a4dd08e86930432ced0509610d4dd2940ed6244c95213b3b47587d9732be30c459ba26657ce70c3266b4982182264b913b1ea6891a1b61866e8778c33b41e433ced3d417330cf52e430c9d9a2568b783accf25e47c3d5071332c673abe2be64c6856f70c2b4b08a9932c88468d11122043ec915a4bd6342f4b58b585498636c53b465ac39d332f452b1220e36ab08e73145acc919139217ac498d0bd07795233c38cbd624493440d11a463cbd14a548bc942e287a8f70c4b1a4bcbd1924c8918db1ee3bc678578db276688779c60cf20e618a7069344999ba568578564a117a7584bc679d639dcd0ab8ef23e33da31cd39cc311d1f634c31e739d636c1bcef4cc36c7b86193b3bd6b0d32641b6618c79d61de698629cebc87793b1ee6898236830c1c64887b9326985b8b19324fc4fd8f39c294ed62406d264e71c614a769697140f533c8f9a63dc2dc979c65684fc2dce76b44fcd1b6a39ac88ed584b50b79ee19d3ec5e4e70fb68c39d330e72d43bcce93b345690f70e725e41c8f88fa76b196713f3460e7374fb1da25e3bc5c9a2b0b2205b9593dcd10dd3ec1927d8b73ac344db0dd0c9b1e608b539c4bc779da5ad7308f8bb9de41d6f0689de39c608eb6643b441c5b9d61f633ce71a21726da7e16e16e3b46d9ce16e83ac61ba3bc6d8eb0d14ed6957c85))
(br 183
(k 8 13 0x61c61d4f1ea29e6e8a997229e658a99230f560cbb93b3443d436d4f33c724724704e491d62453da121447442b32276276798779da05b9f65786852f23e619ba7b99d27663c3bc7bb4e47c839b6c686355f18d5a4be99e1860b71ee7d94f26631a5f4c336c33ab09e627663c47c83986474be9baf69820c10609ee41cdd0c118a678608b0bda714c91b420e61c65865b3a5e83dd3b1966745e98214f1862f5890bd1426099d2c26e86099d33d8d0f7089584b720e6e8b30ed33c5c8578cf14e19e5b8999b6608978ef1ee65854d9d1ad1da675611ad153674d0b8a6490a758c38b915f0cf18a20e648cb63c675830c697ac48e89ad5dceb0af92f3ac688ed68575)
(br 201
(k 8 13 0x5c9c667833c53c7790723e6d94a2ae4fc336a7a6673836d574ec344ab8f69bd13327ec68d697d2d4e7042a666d972608e333c838ef1ce47c3bcc912337ecfa0e27e738628569727786d95347c2e43b4ad16a2ea53c76aee679ea13f0ed47c4fce73d4a793627e16a33d0717718d36cef0cd9a230eba8cd96a73a3a14e47cab8b70ef23e73a766986585dcdd1965b88f9b62462dd612ea264564c139c2b46096116aab86da3e2b2b99720d155c8f8418b71a61a67384d9b6a78b50a796e978366a79b629e2d4d361d3b1330b334434c6d85d4d10d31ce25cdb2f4679221c630e132e49a65a8df9791c51c65a933097b36a78cdaeabd9ea7b8698779920dfab25dcc19533dd7f1532ee6783ed7f30e738b48609ee2d26785b87ba76c88609ce0e76258753c2f461cc914f292678c54bc5e45393341ceb)
(br 219
(k 9 14 0x5d4bc82aece8c11eecd8abaea3da5d55f68438a1a6af9736858d19b0c116aab98d1a11773ac34c6da7eaf85dcd318d3045dcb518d3747c9070d5a9e59cb1b7a23a75b0ec4830d071572eabb8a7a7e3742ee54d750cf97ac49d6083986abb3ac8815916958caf39c2e46d8fb1e69f89d9de46cc109d9de2ee718cd8cd95e6e89f9b63225dce70b5afe5dc9fae60c938c738dd1b6c39ee1522cc61ca99691726d8578c79b618739c7ba7638c584608739b65b97a16623a5b8c88d097730657cb74bc8384c9de13b3ec57d872bcc90f70b74bc2dcef32ceb21431e18a7394e7c84cce7192b38629de29e9d861cab0b939ce3077a763251f099a7e53c8f96e698978ef3456939a2665a5ed0db16939c7790a0b75a46d8cd9cec68ac8b72ae3746d8ef57c36c688c311d37410e739a61427d8f31dec3827e739073442dcc79f23ecb530466ca78c8a760b51fc4edb313b4bc4ec5a8e73043d59d5a415e4993b14a3246db0e7b85dc979f65e45e55f1692be99897a9e0e757cce87ba7663d873ac97)
(k 9 17 0x1723ac57c15a69b22a78644d12c67b8af8afa9e60839da32d45fc5ed4f14f5dc2bd3f3ec5f49f97f29e1a631e60aae5dc182738eb57d3309d9a237a6284c8ad1ba31e629a62c25c85688532439cb5042a3a374c10ad19231460b3ac383045f433c67a9e7bb36312c8aae336ce8b199b1635fc645676ac58d3f1790c4ae25259b17968c4ec73b56091625910c1292ceb0e0cdb425c461d79714684c11576446859d5edbd17b34242861dc517b70427ec48be869b0ed385fd7968c312ab97b66dbd0e0b125c5b51c5644b506ad5f6245c40f966c345233dd8933aab8d0ac6342be82aed0b366757b19b1bd58cd58abb3e5ecceb22f68d099d3a233638a735a32ee38acf8afb4259d890b397b30c54ceb645750429da31a4c85f4d098d7146349934c3b46286e8ed1873d4d30c7b7a4fc83ac60768dd1a5bd55d8901d5bd1f2abb3a29e29255cb18c897753cd10d134c6785299d324342569727b87b8679ce2e2644c49a65a81da34b12214ce8af957684c1724a9))))))
(br 157
(br 121
(k 8 14 0x584af08592e4bc8b19d1a2332768b0abab7856caea3e3fc57b0e17726c2dc5fad615a584b51da2eeb981b6ad8b28d15259d15ac3a7e1ba0972fc86a5ede8de9ce16b2f2778bf3341ce4b96a0ceb3677abaab8574b717e29cab8ff179336284ef0db2ae2ba6e95eb785b9672de5cc68d6915b0db1a2ccb0e3325a8ac9ce9f982064c6695d5e5573bc16e16e869675ac434b3b0e3b459cfb4fc30e574c10adb0e30eaeb3a2bab08a98a99da5dcbc8bbaba2bac3b268f9a616f2ba7f98f2fe25e312aeb0e5dc2b6c3a7e39ceb15708f9962fd6b0a917eae8b9042af22ce5ccc385494e14e42aba1572ba234dd1b6b5854cdb11f34c993041820bf55d872ba6996a1a12eeae8d330a07d5956b0d32d4c90a3122634608f692e0c3ad6ab9492a461c9f90a5bc3045a4c39feae8ab8c8a7e316b495d2ce5a8ab863d4909f55c97848b0ec98bb9575749b344f7)
(br 151
(k 8 11 0xb18ad976176658fb0b496e9f976186ab8b98c313f64ccd0cb1572ecf73bc43c5194e2d2a78ce9a214f64cfb15729e658644b9ad654cbb3dcdd1366885498a584b31a25a8cb0af16a618c19669f9932a655cc10609722fa5e8509572dc5a4c99a27b86e862af25d9ce0cd5a459c73ac615e1ce5daae068ac29f97718d3746059b0d130253d693dc1baa78c08cd55c9fb0e7187b96118a648dd0c91ba608da0cb2f43ec3e8ed3743ec5b98718753cc921461ce28609f61f6c49790c91ba322604a930ece8c096918261cc56f41533ec2854f3742debc996c68429610e097921587076aee2dcc1334eb)
(k 9 18 0x5b9931ee322bd8c4ac60b9aba564f73122ee76858cc31ee6d869c594b72ee9f8f72f6778878ff1eec398210f34e6996317b2c62ece718f16953cf70614c553d5d0f75bc3ba3456917b1734fcb7bd214f1933ed732464fcd1634634ed16ae88cd8cdba236ebbaba5f4c28c78f0aee31a9f9d162458c6dc34e9f97f29ec98cd6346356f1a72deaeb9a0b9634c498572417766c5dd7374439c336b7aba34e66bd262474c48cbb99b57466bc21da5a9c96b4c105e8d10d30c13444fdcd64c64ced0bd7242e58163419334c739da3027196a1dab782d49f89f98ad196b2ec3ecd68dd19235a688ed18216a374644c9172305c921463c312b5a7e5dcb7b3a16b4fc4fc619da1693bd771ba1863b4eb334306a786b58917369cceade169674c4aeeae96eb08cc8778334ef6643b5632ec19ace87c9ce624234bf0ef5846e9a6152374698cc8d33345aa1e1613bcaf026d9d15e2942ec549a73361bac9b12de8684dd326ae8b53dc0c51da6d8cd1ba878e306694237a13666af23365dced05db7a3349fb467788796a1677b430217ac9a9e3242445e464d9d26cd16f464d870c92d4f72b40e706196339d0f6243b48795a0a916b72448b122f256864c9b61cf70f50f51bcbb8ed1ba69863c76861ad6c88c88e768c63cbbad21ee2bd87675bd1891696041eec4b0e0bb26c57b3aae89f89f8f534c878b38e73dc768e32d4056b3a4d8c9ac27799a5b87b8e718733634273aba18a1932ba66c9b19634c858c33743267b95d1da6d86197d39dbd0d19865ac1766193637a5e43155d34cef0629793b458418650936778dd3341da658739a63dcb530557)))
(br 159
(br 195
(k 9 14 0x2bc6d8c71a615e34cb716aab85a8c6ac26086da3609314f36c594ab9e6608e305d5933027185b92f39c344a49e6638b48ad0bab164346d1071c65a823cb53cc2a58d34d1d0ad161304ba9721a21f62c2738599e6608c90a938c3322e6b090a5bc2858d32643cdb1491493cc5bcef177085595930a136c4bce731cff07384297538c6343157536c5dc59dc53cc38c594db1673cc715832b4c70ab8c0a0eaf96517511f3cd771c55acd316b2b6326bb8b28baaee60cc7674f50d997a2c2674c911d1926085b9c62c20a7584e73126d82151b33a4bc7982843697a21462b120b957d7516508563cc4ac2c087998311b11b60441d891a34bd5f0c15945dd4f17533ea4863565306ce9523121b6369831753cc3045e8978f32c2648d68c4b8a6e90a34e53cb0b1ab79d61362dc858f31811d69780933cd8f56c1bf2343ccfaaeea48f95ac0fa29c234eb9a2cc842842a92e0868b22b285792342c5b92f0b725e638665dd5dd6b063ad67986d8bb9c6c783ccbb8af6656555d9d0adb8a5945c5571715fc5947ca361577152f0c0b8a594a49672ae7983cc7cb1e5dc345650d15259d2b457c2ee778f31daab8abad263456c3b43cc24d6b2eeabb32ce8595995c4c11d7047e051dac6a157445dcb29692d63a2c6bba604745913922be5acc698f165605cd18f1b71d763d9d34e166af86299d0f347d651c95c5b5584cd)
(br 175
(k 7 12 0x1570f51fe838c10f534c66824cbb1a62c26d8dd0a90d368ce734433460ceb0b719ab083ad8d19a608b99832ee8d87591b0eb236c68b562433c314eb5d4335573b46ccc118e5dc73ac271418d58473982d387591b624ba92f3ec1b65b8758db19a8d8b99573043ad894cc0db31c41c41c9916e698dd16ac087a97518125ee29892a45cc5cca92ae60855cd10b936c698ed1ba2b6714ba9ea2ae1feb99825d84bcc12163e4725613356b)
(k 9 16 0xb58b5b32685ed19a5d43158908fb6a594b29fe3343a2c7b66ce8768b519ad68e48fb5c46fc3fcfb1da2d58919f0ed335770608cd674e4ad6b082d4c687db6a1f6d6971585630b89830ff624c70ed1c71a2638688c72d4f310f1e63bc638ff38eb5819a68b3a302624d0999172724335c15ac334688b53150756c6243045a9750f925e3043e5993356b0778688ed3cccd0cd2d57755c0856fc5a9cd344344718689ced18e48bd5ac374649d61a22ca724cead65c4c78b5aee6687f8f5041cff5cc5e8599ea688ba8b51fe0ff302718d359c5d4674c720e59cf5161199594cd5ac5acc79894cd5b0738eb2d6978c596741d6318f18f2ee17768c2dc56a667999a10b2ca38c6e8db1653cccd3125d56b0cea5e5d4b29711335dcf555c5acc485bb1e36cbb85b8718e72d463c859772b466aae1b63ec66ac2a7b222ca5cc674634d116a36a392d6866b3a1d1594ce98f634c10b90ed3ac5dccd5cc434ceb22b08578ad17733a374f50a785498e578c79652ee66866b4616a3d4b717515a5c9c631263c63cc4a9e6d8669823b5570b0b4e3dc638b0aee2eeb296719d0cd1612fced06099ab58b555c68cb5977564f348c62cad97319131eab8f319d4bcc49610e3071aee7a8ac9ce2c26698910b0f52b21ead0aee39c39d8331268b462b22f6739833120db5651b067567564f3039cbb0c1335771810e32ec2fc7199ac786db12aba661fe1ee18273b1e2de6dd772b27d83058f0b73023058905a8c118f335ad5846051b53d69)))
(br 164
(br 195
(k 9 16 0xb59b53a22eed686f469cbca0e3926f448ccd5fc1b6b288db1e5dd931e61a238c6e8a7b26614dea5e5d6012b41e61924bceb0eb1e619a9791d64c3243cccd41d6f37a3742ba25c6e8bba0e48cc3064d990c91da48dd1382725770b72fa6e99a079a0e374bb86eb9266b1eab83348530203bc79aca66b32de9e11bd3ba5946f46e99ae088e9bd7256b67417736eb5beaf09230c93ac3ad930b5bc26682f55d19a0b733433475b2641d6f7442ba335e115d744dd674e48326e4b6abe8e88474a519d41c759236d5811c96156116314f2c625e1527aad66acdd10f1ce3ec3fc619c61ee6e8574b70ef1c69798e25e7585b9a62d63fc7686896a38c6e8eb05baba699e6bb83d4604b795d36c7397a3ea33ade9a20dfb7ace9ba8381bac098e0b5166549a63442641fe689522d4618509baae8c548c1e6156778e71f6688e31bd1ea474db0f523a6e87388d9b6374c50f534c584638dd0c534c46c8392f2f4eb64d89)
(k 9 19 0x1a2f6afe59859b120629d639d7f0c55bc76873a5ec28d08abb126e836c75992838b7868a5e41c63cc49ba12f624a50f33ad931575dc2c2e99c1316668c99332de14f46c15e34d773cc970cd1d697843c8f9935ac0eb5d59319319e3756b4bc25e2844297a1566e8cd46c64d616041936251b5754f0c99e632697ade2ea4bd7731c21e32675a5e738bb8ba8b52d62ea5acbd9a25dd790eb0db1a2bcade0bc9d65e8ad1ba2d5c10dd47c5bccd19317563c236c09932eabf97b1332eabb8ae8639a22ba5d4bd08119e6684cceb3756f675070e30db1ce37433a1c6578ed6f4a90e31ce5aa1e1ba41c38c6195218650b12312568678af675bd0314f56f5931995dc2942bac4981326679072d43148f99d2eeba98e20e29e41d810d9b02674dd0cea0eae85759d5dc3d593087986769a61070ed20e5fc33d816f4c9857aee3759d2c2664cd55d9b14f32667421e18e58d4f69ccb17b3cc3446e8cd3821fec785fd6b6750706ea9e1a63147b84d8f35e4f506399b38c6e98610f30ced18f3342f25799b0bf9e666b3aab82aeceb365ec55d755dd2306e8839d620e7385e5070bd264569a63685e5070cb25e5786ea362de46d9908db4241d632143027a8c4883aae604e72d458c55caf09934c41d892360c546cc49d63b55d0dd091b02b099aaf8af8698b537a1ba8d8f75ac374de91f31e5dd7b17b64c5dc5dd6b4cc16a62cf5039cb57044cd8b30c6f4699da6743b430c768c49eadeaf2ab8648ed1bab78b783da725576846eb3a2d655d613357d))
(k 9 13 0x1827398558c46c334bcac67583ac3accf0b196a718dd46c3acc08e72bd6736e63469cc0a3667c47c58c8db02c98374e31ceab98e1f617a1f664b020d08af214dd47c3ac67af27bb221ee63c3b463a362f4cf3dc648af3ac3acbc87c9ee71831c5e9ee2bce7604624d09b70ef334685810f764d5766c3dc6248d8634bd16a7bb2619363ceb07b9ce1ee192639c631217a429d6c08ab8eb0e723e55d933043bc304eb335690bb9a22d26383465b9ee30cdd061ba6126705a3306758778689ee0ab3dce70e73ad93051b2631c214eb0579ba3e45e4eb2a4e30639ce0c338ceb192c0838cad0c73bc3bcc10c13ac6d561335876047a8c9aae1e67599f2d233636c5c8eb66c65b26c78abaee2ce18f5a55739c2ae658bb8bbb1e326ab9ee5bd910668c30bf34c659e62de7a8c79bf13e09f166314bd2fc2fd7709f17ebf9d60eb63ce741c3055f0ff0284ff624a98c4abe6386b431d9b54c1b6cd8c99fec48cd8cdb4267d5f6043dc7faee1b63fc5f87f96e336336284ff0a12ceaf8668c11876257731dab0758e318736cf705098736c6586e8db2dd9319ac78bb8bb99b3dc474c499b1867790b1690c3ad25b97719319b574c139d5753d33))))))
(br 162
(br 133
(br 110
(k 7 13 0xab8a9ae212f335671810cd41c5096755ccf17e43c524c71570c5ae659d0f18b2cec38c59490cd59d7d29c41c5b8e5065afa6050f176302638fab58b88cd0d3196c0a9e09b304978c73ec43ca786099a5f55d08d1462b41071e46695a5acd30ab95a7283498e16e5ac8384b9ca1622b42dce560416f39451aae8788398e388112ab95a4bc839761a62ecd505dafa1075f4ceade23eae971304c3)
(br 114
(k 8 12 0x4e47d0f92722d656d750a72d4588c155c738dae699d5f44bc2ed6b0af0bb5ac33cb10b130c2ae2bd7916b2ae4e4c33059d14a4689c89cafa664ac856dcd5d47358d17d64430c166b593229c7db3a4e8bcb268f97727e4bca184bc5f5435dcb38d899d55c2aee098eb78d39432ce25e5a8fb29e1bd64cc08c9afaab92e23e14a5dcc33bc63830cbeaf267aae4fcba92f2ec1f62ae5f5793bc68d2f18153d392b414e2043e4459621723eaae17d79430444b3a2ae17955c9793f29c63b9a19d594e6887af25f47d5ac4e45e4b298104495abeaae1775952f035491112ce8ab8893056b30c2d6bc8bcb362d6c68c0aca2ae50d9153ccd)
(k 9 17 0x595cd16f674bc829d5719d2ae57aba0fa20e458578d09722b425ccb0ad33d571653229f99a2ee5acc98b3a5e14e5e461cad55c0fa66a7e638b59671913ec3ed9d167056ace0d65399eab86686690e30c3342fd792e424d8b19f23c19abc95e838c08ce8ce9825482ea5698d2ca5f4b964c102224ad04895a15a4498630e172bc916668ab8c31823355d47cd313f0ab8be93a608ce9aa13f29c30d5729e6682c68393f3347d3e4db14f0b9034cb10f322c5783baee6799aab86a85942ce97b02c38abb2266a7e2d619a4fd57032d673352f31c5741865a89c95d2bcd51672ca2ee4bcd51672b45dc56d6515e9c8bb8bb8b135456aae2ae6599a879c62ae2f2644ae8ab96561cb5841d5d5cc2bcaea1e6a88e8ad2ba2a44e86392e2bcc90679925d8b7861aae18d27415922c4eadece9aa15a2857d04a99d61c5797d5745f4cb1731792cac384e5572debe8ababa6d98230e19f1822bd7907caf2c5860ae6ab83e83e95b2860fa5958b7341f57908907d4fc608af16561d9d5ac09d15e8384eab63eaba2ca1872faad8639875cd6b16f30e09768425d931873e48111a26c30483142142568e36bd570e32de31d5b5e456c38228d5b61c61c2bd075cd5d22c17743d6b060ab25dc41c60aca2ca2cabbb0eb78be8b5b3233c5cd9110762c27d871793e4274c3aee2e65f4594aeb160468921a4835e4c155c056aaec396f22c23ec39772ae51ab6618bc8b89396446455707197718b28d5718f50d8753ccd3bc29e2aeae99d4742542865091a53caf04c8bb47455cb9aba19d574af0c71933042f6ab95e4e58713953cd50ae9aa5885f4c10b39532c6c697d0fabc94f2e430e53c9d17d2e23551d04a98264d5d2d4e7)))
(br 161
(br 188
(k 9 16 0xbf8cf0beaae738e68bbb7a6354f1de19e335075dc8395719f34c33cf714f3ac5f4970ef0ef20ecf9670971a139d7f23e5d867cb1aee59ccd76c684474972e65dc5cd075bc39c63cab99e0e353c978565bd1da5f4c69debb839ccf07399ebbacea58b386097d0f3334645bd33a19a768ef33ca792f0be95e73a9633a6f53919d5bd7712f29e75833cef1e63ac7385f56f30e6d85dd7d4e5077f452c6758f14b1ce578c333625e598cf6748e8de9dad0863d4f2b2758b38c7aaec98c796b41d7b0ef0cf1b61a63bc6d9863ad0707bb421de668cb1071ee6d8be99e0db41ceb0ef1d61ca7d99d5dd6f1570ceb42342be9ee1d67382faab96f3bd770abaa6342be873aee66ccf0be98f30463cd30ad33c54c3ad8f2ce58ccd41d390c102b4768cd3cd573366792f0ce8ed33ce714f3ac29e7392f0d31a115e608d519e77aeea58ee2ce64c15e608c9876a9658ccf39c0cf1823b54b14b2ecc38608d364ce72de4bc8f864cd30a515915e60a965bcef5dc34cb387999a16764cbb066ace9c857ade839560608dabe818236afa2fa4e9522fa2fa39c67aaec982ae4e9ce3bd4b0609b63946aade09910a674bb47430ca78be98f5bcb59770ef29c0c155cc39de5b87785a89f55c116ce9ea8383057d1ea214cf334f9)
(k 9 17 0x5bc186ceb465d8c89da322b79875dc4743463ed772b439c6d5773b5630d8aeeb3861cd8acecd9830f71ce68c6448eb0e0c9274274bb6c441c6791f1ee5686791f1ce1cebb8eb0eb2ded89daa985bcd0b3ab5aea1a15bc3bc374f72ee5d86ea0e1de6682d66e92f0bb3ed9d0af3222ecb79ee3621da15e6859d5ec2ecf730e7382ec578d09b152ce7236342c38bd869b0e83883ade2de7bb82b3876866b0e39a152684265913b4c39ce30e0c139cfb0bb2d4f70644e730cc396b41c18673a3eb18cd8cdae61ca2eee08cf62c41c738b399e5bc19e4faeece86787999a37591069a0e1ba7b8669de38c6d829cd318673b0e3820cf0ad5ddc1107645b12d466cb99490a50ad33c6eb2276aaebe832676876b46da86f483b9abe8b58cd1dd37439cb59832e65d5cd16b29215adab7a2ee39a7dafacc8da9bd39a1eeb59756841ce63cba96b7344fc8f8f768cb3b1a11f19ebb97d14b19a1de326838e75cc7b87bace0bb19abb99330619abf94b68cd105d5af4fc196698bb976cfad619e5d467c778af1cebb8578e7326b385d9934fcfb6755905d9ba3b43b459c294429da14a8e9820e23b4b50ed1822d4ad52c1828e8c599b19b3ecc7987374f687d8304dd53c56b1a0db47c5dc619de14b47ccf0c12ea739da548678ef20e66853c569ba1d62eced073976324324b55d4668d564571))
(br 119
(br 224
(k 9 15 0xc7860afa05f56f32656af28385f43b4c13cd7f076afec08bc93b2ee9c841d7d6755b0c3afa0cd0ad1821c962db130d7d1a2bb897822cd51827c9910e69e6d7bc61f23052f63c1f57707119a0cf30c9795a07999a4585395a30e664c30268ad22d933057d07d0bb99325e31661afa5682883c9aa305a16f41766885697d334334d54757955c6bcc39bd16f2721f26c49c8c133456c7c87123ac089cb0e33267cc9b42e6862c2e4668e564db1056ccd04d5e5572e660afa04499a39454afa177334c1674c6ad618d30e604d08d08ff674a58fe99d5cd7719d35e296d083cd9d61cc0a8e30239a20e3059d3026358719d5cd6b018b30d5713455cbf973342329821827687d5f55d13910a2b45bcae9aa14f1861c430c510ad9863495a354e516f29633aae8ad34401a4c355c4495a728851aa5882fa56aae1a29796b2721a2ce88e9f2548978b7a0e5ac5e4b5a7215a2e4548ae8568fa448664ae9129c8ee0931b45c9aa0a70c396e3e91204230e4495a18d7649f87d2e45d0bb02895a6895d0bcb1e5bc1fe6ccc59e6c38838cf27e5bd6b22c2b46c48930daf0851b15ac225391793540fa4483e952ce9f26685ac4d17f2e662ccc9792343621359d19d664bc99a08913436afa1f61b6ce87dafe53c5f58b18f0c315752d7d5e4ad30565)
(br 189
(k 8 14 0x15705d9da0ed55d910adb22619872d6575af0ad1913b4c395d1915d51f1911b55ccfb0ab99168c6d5871593ec5c54f2bac5856856b0215abe86d4ed2faba8d09aaa48b2820e1f55b5dc5956f1870d30c968d7755cc316516561cd10d11aa6041c64edaf68451cbb8e8a92c39735741e6648bb9a22ba609f60d11a639434cd5524c38c15ad9d1570de98264d650ed9bf1e630d570c151d4b6f429660a5e3262ae296c9b7a41d652b46ccd38b2b1e684ad96b7745ad8d1bf1bf30455ce70ab982979da1a2176568d547430e609e531a6f469d9d57579)
(br 231
(k 9 16 0x19ab594f2b61a717763d572d6bc8bcb3a302594da83cd1f5fc302b2b1616b605490a39831776055b0aeab6b2862d650eb64cadadece8ce94664c63d070b94e4bfab653cb885194f14f2e4bfaca0d31e628d771b35c468c5ddb363c5dd470a90a3186669f2ab8838bb9e630d6f5e5871652fe2f2b88bc8d5aba35676aee30219abc95d5ac5bc675812ba356bb96f5e55703055762d6b16b56cc3061ad6c18c384585748b62cc10ab9163ec22d872bc5fc2fccd4fc1165bd791796ac5fcd5ab61fe5fd930bbaae116b7987326a498e798c382baadb3a3ec55d8b5dcb885958b0d55256b13920e51c4e42b2c5aba33a2b45cb02ab8734cd5ad7934daf157272674674acaee0f318b30419a79afece9815741bd6658b0bba923326e58b6756517f316b88b28d50d330465839c2e45699e36c7c9a636661aae19a97869834cb9574304ed07f982ce82b5592bc2e45699a79819d335773cca38b2a5e0d0b16bb833c76bc6c78c5b46ab946bca9635a47c1ef61cbb98630e6c4d1674c587686a8c173430c304d1675591cd1cd6c45ac769dd4e4d699d604304bb9071776c4675ad5743b5711db30264c17755c182da993594dc8b5b6266bba0c155ced0609da1932b45950704588d63cc10509161f4469aa668c7a72e685dcc11d6182594db0db3e455d1d17719f564b2a0ece86c4c99822ee594d8a0eaeaf219d23eb296b635730ed06195a31e9c8d0b3a354685770cd4757929e0669e325ec7af231eb78768d0b3abbaae0ed55d711b10d11921e611a8399ace8c58c396f674335792b4234d68c9b3a634d559591)
(br 238
(k 9 15 0x11f2b22d659447d5911f574ab8ed2d6be9652ba635af73456497860ad65d49c9f60a3aeacc8ba9a15f447c5ad396055b29e2ca0f325e058b62aeaaebe9810d0aba342be9815acb2b9a1cd55cac8595cd6057562c2ca5ad990b9ad6c086bced0ed61d751991af7157d524564c79571772fab58b596517752d8717716b17712f2ee5956b3357d0c998119aabb0e0f32aebba96c583352f61c35ec9ad61a27d94b0668f91f47d94b6c4335395942d6beaae6042d6bb8eb32641d595cc5dc5ccd117d19f5dd6b0cf986c08665651395d4c0b0eadb3a15b0f955d8f07d1dac98bb8ae860ab65ad9317767c152335b11a133239acf8368d8aba4a98207d685390e509d3059d55d7d08799f5ac67d5b1470698c751d5b64c1cac983055d1bc76c34ecc99a36267d5d3546099933ccd1ca29434cb964c8b02ece576c62d5d30c33463ca918264ced55daf18f0e55dc14a638e5182c987c89c99330433ec7846b26839a628e7583056b302574f7066907095305b10cd2eeda86bcc9ad6182be9776643e43e5931ca2ee60b3aabae614f5945d4ce8595072e42e4335654e41075dda728e272c7863876aee30cf328d5b0a3b4e5f4bb815276a7219d56c2c4f90a7304cd0c15742c436c46982c9bae1071f26689d0cd3048e86aaba5caaec38b295b0799522c431e4e8cd354728678a51b60cf1e6458a117729ccd0f32bc33ebb98b30cc155c30419ab2aee14a1e633c4d8db305570abb1e658c7947355930bbafa68419e14666aaec78468ab977335654e41772c5990f91d6c3820d57316608be9655cd2f52d79)
(k 9 15 0x2ae1651e6355cd61c1524e5cd0852ed6b29e23a334d12ba2b252c61c6686c4c35f55715753c334c68c3afab585fc55daf15752dcd30eae8669930cd6444fc5f5573020d16bd935ac55cad855ddb5dcc30bb9a2a58bb9af2feaeb3a358688a5b0e1862cade8c3afaab8b2a9e2fab58838f92e62e6ad85488799a604c9ad652c52cc89752b268b3a2e662d5d0ba8e6aaed18ab9391571cd56d753b4594594c361c15b4e5cd1cd5d56b2ba1a13326056b19f37a186ba98168c6855d675af1f453c645872d60ad2ec60854aea7686056b16b0a93b4c5aea63455d917346055d05dd7355c5755b0cd1776e4c0ad6ce942034cf33443457f186b289f9935d45fcc99751daad8ceaba2ea5c4bf8cd0c30d15dd9d17117573461b0e19e61d7d17317d5dc186568a95d4ed17717767434ccf1733055d55d1f193067429caf52d7716561cf30b298e5acaeafe1525ad7507b8eb0b739460aca53d2f16b2fe53d393ec14730e5dcf3177674bfaba2e617d17d4e4ceaee33a5f466a5ea597f12f326a7aca02bd776754b2ea5fc83ab208eb5e34d4718f41c34c5dcc76ac31cbb869a0ecf8bba1e52d5b1c31a62ee31d93072aee2e4bfa1eb58668e50b707192e172698cd3cd770e52d6618f30b12b5e304b9b6335650a49861c65b8d30d33cd770d347425c2b4e50a1334d556c39c3344d8a520c64cdb065a5e39c6dae61aa6855d2e45285b88d334334831b6116579e615e6842fabb8d0b0e3b8ccab6332d789c9af2bac5986608608568c9a3a688608c735456451d7318f36ccd1391395f4c083b99a61a0e19a1da0ad5f4a709330cd318e1865d8608b11722a41722a59133426cbba960d31524d8ae9721522ecc30a9335af061982528d6045906c98304bb18e618e3284cf0be99a19a538c30b91aa3e83eb7a19a8e8588a908d32660973674f955d79)))))
(br 189
(br 105
(k 8 14 0x2a43ccceb021873cd5d19d3ac12e64c2dd8146c1dac09e63ed3f2ba674c0a36bc8f319d5ad4716b13953d770b31493227da7e0b53d5670691ea0c315ad097517cc586b55ccf1670ae9aa2f25759d14b29e574bc9821f265aae1575e419ebcace19e0cf59cc1574f30675792ba3b56729e9c9ce1ba27e2f24f85699e5d8136ceaba7982eece867ace5d86a9675756b0fb2f2ba9ee051caf574b38aeab65d4c08bb95b1da5e4366bcace2faaeb267985b8c98bcace2ca724970ed6041ba578c3972ae9e68d82fa5e59312e1773b58109b342366ce86e95eae9e6aba3e0bb8be9728fb460e74e5870beaee66c558cea8e1e651caf1ceae82e55d33c0d6574af19e61830c7a87a85d95d374af59d6b061ace19e8e89d08d23ac798d1930f351c3ccb70de96a678c32b46755d067b3a3d56b5e507)
(br 91
(k 9 16 0x2de51c8f8ed2ba33a3743740cf2ed9d6856b2ba18676ace16f5ac47c8392f0e55dda30e523e704aeaaea4859cfb37e2eed18b3af228e2ee7f8f320e1863b4eb56c0ed5d4bcb7a5f4342bcb3aab84bd8331e15eb89a135a3268ea9ec8b4268c68868aca3ecb5b32594ba97d0d16345f4c09753b5670b29832ee7d82ec5d5a159c715815acabb3a0e0b1a0ff6741e6ce95ed0aceae8304f323e1da2ec729fe27e75ab63026354f0759321caba8675772de1daabb463443cc9791f3065c4b79773ec46c8e8d53264bc9ca9ec8868d9d068b3a10a6e8d09aa64d5d0c9b822aed0afa2fa595990769ba0fb7157d2ba1ba3ac72b3ac08c9aeaa485d8c99ca25e5bcad95702b50776d656743b6469937746843446ab3aae84ed5925e63d8d05a8d538c2ecd147433c978c30da982738979d676af2d783b2d9aca63d9d3227041f23059d6e4395b531abc87b8d51ba3ada30c313f39c5d4ff1753ac39c75a927687f8e71654bcfb19d35aaeae63425e4758bc859579674b88a481fe6bc9b3dc6bcaf1d6ceb42ae86e8e34e587)
(k 9 17 0x5949daba2b4c787faca2bab58b59eac6b8214b664a4b7a1652d6c68ccbba149664b8b7aec8b298d07c8dd70581794304ec9c10ad14b3266ab7a0c16f4ed0bb0cf52d6523a574634d7993342326ae9bd77437a33e60a960c16f59919b6346f5b9795790de97637a64c6e9aa4e453ded6442cac09912bad6869c3049db423b26f4dcb06bc9871810bb5256b01c6c795e30d791815ad570f71ce176718cf0489766882bd6b1fe2ee619ca3ac16f30cc39fe0af3fcfb0ff3445e58f0bb5acc15941fe51cd0830da139c3fcd1304718759620815dccd875a8e33630d6b37428ebc851cb595e15e67b426aabace8c88bc9912fa678cb0979fe3744bc83831a7aaf2659ce5d8c69651a157415abcb3a07f91a2bcc6af233a0af675a1574575712fa73833cb8b6a7681f616673b425c4af374c10bb1fe33ce307390728e33aae94f32c33a1ceae9472fa6099e1ce7684bd7712f6743b5470ed2bac39921ce51c13e2055d41c979ba7595217e1574bd7919e2f22ae7699d15764d1f04b89f9e6689fe3743266aa0e2ee7d83548e97d0d5574574c93cc7687f9965a8e70ab8dd1da30ce710725e6591f16b06aaba738ed33c7d8ff2ec272738bf1961ce47ccf1f672872824d792d6724d50bc91653ccf14f0fb6045acbb3741571bc7fb5e2aec89c934416633cf30bf0f36bcb999b2fa6e8ce9822f21876859d3365ccd5574f70b10a79421665f9ba39432c979762f25c8a78ed0cb5743cc284ff20e1da97af26087f85f8aeb3aa38c3a5e6486748eaf229e182a3aba14251ced0c13eccf3ac9b)))
(br 224
(br 181
(k 8 11 0x6659b176ab8a4b0e19e43ccd0c5aaec9afa669393b5995f5e537a2ee41d8d0bb55c83b264e42ae87907335cd0cfa0e31a1e4cf3d5790be9762fac984499ace8474bb2fa634162674d509f9e6674c13343353959466cc38bb96763455c2bcb3b0e19e43c57b3a30ed7b420cf3042ae389babeaba0f92e433ca90b1152388474c69f231a7a8ed2642a41cc9b33d8b23a5486595e2347145793a389ba19e10f2a4dd4e40ba5483dcdd2c4374cd67581)
(k 9 15 0xbba36bc82b5076045dd9d0bb98143d391472fa2fa1bac38d16742fa392c58beb3ad8843cd7afa304668995f59d61c775a329e392605915dc1ea2659309d304684bb8bbafa14b5f45499e0f35f4c12b41f2a983ccee99e41d8f0c10692b57d056afabb99a0e764c334f93028eaf2ab8e28bb95a2eece8bb9570ed47c47cc39930c355cf30b518683afa11d2fa4c88d8eb3043b447ccd09d51cf31cd35421e76a7219a8383487351b3b41aad0b7a2ae64d7d067b2638d1d2b57956c264368dd0b90e21729c89977454cc7b1a30ece8618a58c0b0e798334f328e8d80e26e8c395a61a0ebe8c68cd0ad19a23e619a115e15ea38f546c31ebe9930c10c15f4cd55c63ccd9771322ee578bbb429c8568c69ea16e668edafa83af2b38b98ab86bd572ce60afa34e61c4ed9b0b38d7aae60afa0cd98226a8ebc8182668d55e5a10996045cc30c60847cf318251cb15f4dd06d93b5cca3b3a13233a6685f5e514b674c11473426a89c91b3b415e9c8c58c595b61ca599b684c08304ab9071c57d375775742ce5495d0aea3e6686049933a5741727999a069112669770cd5f42f279a961ed1b5812b423456863d790f35f4cd305570ce99a574d513f2fa27e47d8f18b31e0b55e43e58b55ccf0b510f5f4394c7a3ebb847ca7b1e59c2b46698123a575772dc53cc395715a4fcdb46c5ccbb8bb97d0ad5e45f5b131a668be98d33aae8194c11125743cc6d95ac384cb02838c09771af19abc856856b6636c6758f089335871871876755d4e565))
(br 188
(k 9 14 0x10f2b63ac7c87698228e2ce5d8674cd326b594b2ba6a8ae8c715e39c073b5ec985699352d4733c5dcc09ee12e5745dc30eaea8e28eadb268f9e61821812ba5f8af51c0936054733c2e6d394714756c25c56cf30f333d7747c23ebb95b33e63c3e4bba9e12653c54d652ba5dd8743d1b10f0468b93cc718a78a79aa7392e11f5742e59319a36c878ce85cb427b8ae9ce60876972304408ad1812a4cd1812ec26daf3cc3d45cace53c3b51f14729d93026cc11da355af57419a0de5c8d7aca0ad3d45796a798574d518273a9667843c7999a35e39c87b262faa59f2ab8738eb0d517715a7b8588c10b51367695d2fa33456aae67825d572bc3dc634c79ce31e68463d9131a67a9e0d559c2ce768e730417226ccf56c5dc2bd672cc334eb43d390b916a14e33ac08ce82dca92b4f51d66684691d08d23a5487aafa1b62a4ad0a9a3e4b8ceb021963d454cee840b3a36d1f335db03d48b15a1ea5a8cd33c36c5f4c69723341325689b0b52fa5c8a394e344f547c26c274e71d687b2609d31e608b50f515e6680f2679ea63cad4e507)
(k 9 15 0x14730e3ec61c56d7d09faae41c1da56ab61a356d756051f29e1a10cf685575ac23ebeb62ae8aeb1a2fab98c6aca5d416b6c4f311b26419eb5a0e2ae9c854d872ae51cad17d15abab02c58c58c3aca34614b28ec5a3655d71076aae62d810839871f656854d872aec58759daba864d9930e1392ae76b022aeb8876aeab3861c2b58b2aeb8a9eda85adaf1af61c66cbb98f3262eec0830daf2fa68d7517d2ca5d46ab0e8f8798b73ec23e798798beaae568ae9aa5d58b52459458c58c8d2b683863c3ec66a7eb294f09956d1b08d55c5dd391bd2fa2fa9cace23631a20ec08c98975f49917d1ba9c8d515431ad198716721e47c734553b41e68f93f3ed7511b17d264264beaae41c2ca8d8f3033cf355d671772ae3d50713f3ecad0a393f2b4c6846d1f08fb02ab9daba8678ab96743ca7a7254b222ce0bea0ed88e755c302b3a1e1db5dc59c645776043cc6c4dd5f415a728d55d51f0b98469e6362abaca19a5cd5915959c64d753446fca382ecf718151cbf33e08d60472a7e2ce2ce604c699a8784ec498cb16e87b260dd2a469cb2889334cf5ac3365ad8b2e61ba1babbb02193684c0aceae815e79a7e15d3cc57430d1b5dd1f3ed9d)))))))
(br 178
(br 189
(k 9 19 0x61c41c1eac3ac6bc8c3b3a12262c0ad41d630c597a7a8839b75dcc9b7a2ee3d57d1028be96adb8a918a34589362675bd0fb2d6f68978f72eec981deb5b5e2fabb8e0999362af9765bd1d5241896f4795b10bbb626245fcc38c56f51d068aeecea92ae95717d0ad18d6e5851bd2f237ac2a922f268db556417a7182f4bb30c38c738f50f56055706798639d1d19d3ac55d5d16f11d0bd0c3474629d6978bb85751d3ac73a0e18a7a8d5525370d1ab221ac29810c2ac6c68635852c2bb81f6c69991816f5592bc23e699871bd2f434d8d33a7a82d4b719e3943cc9790734458c345593043445a98a7f8798bb2d638c3cc16ea4ad6699874742c24e4979f675a7e0bc97a9c87286497d4dc30ce74bc4bd8712f30e575770e73cc6345c82e4c09ca1f667a721813169c8e328c658778779a218273a5e1d6316689e67f8c69870979d635468b7a1ce5a879877a461572b57d34cf513918b30a68d8d0d33ccab8ab864d572b5bd1575755907f92f12f33c659d618264c64d5718519319e7d8c59a261d2f39c71859ccf0fb2ce738659d62ae699e68ea960609725dcb78c4ace312c386887d674f30ce9ee3bc0f71de3cd9d6f47d0c297964cb93547045dcef19d745390c6ac264c2ced7ad630a6357f2deac831ae0972af831ab09a22c2d88b098523a634cead661d3f1b10cb5ac1862d4e711d32439cd1056b7a30ce54bc3448e97d33a324f303dcd13cd5d19d355491870ef1ce4fd1d2fa574ce81c69f8f359c61d7f18762c605796f46743bd7964c584ceaee0cc9a333a5fcb717e71815ebcb7a1aaae837a6a95ece9ee16733a5e4f73cd2317923a312ae90d11d6647057d0629b7326de95d674c155d3b)
(br 119
(br 142
(k 7 12 0x19d5bc75987063b0e97834cad32431cd12bac38ae98a16108f2b456c186adb7ace8c561ccd17733219ace9895bd49030ece863b362ec2ed8b30c6cc22c6199a62cf34dd570af1a60c099a5e45a58b22c5a4799772bc3126287cb16169172c99812babc9a6ab85c8c93dc75a761a232256cbf8c1b0e64c8f05698d17630e668c3aea68b3a33a6bc10a649c61926d8688a910a6385485c91e69834453885674c899ab586698a53d3f)
(br 102
(k 9 14 0x13930e0c3296c0af25744e455ca5af213936cbe95f1e6c3867aae4bd4b292c586659d18b2b69c8ada7e5256b3d470462c5e4c5a7225e4e58704b8a762d6152c30ea592f52429d3f3fc4e433a5ba923945ac674b5a9233aa595e4fc4bc5bc4d96b67469b0ea495712f1822d6524f32c29f9a220e34d872deb59610c594961d2f0beaf2ab83eb1ec9a9666426c67b3a5ad792ba9c8b58a485f9876dc57b3a47d3f29c52c524d525e1e66086657917962c5e59d2b69c961033a69b0ea4ad62f23163169cafa2f2b58c955cc35dc4e4c096b3262d6b78bb879ade64c64cce862cc15bd6b5741f44b82ee3eb3a33a31ab09a25b86756b29d3f17734632262cbb9a25dd5b19d644c5854b82c097d4e462cd518ab58ceaba1522c41ca1e6458af5a4bb8f62fe33236669b26366c597725c2b4c99f2bc84799d0c92b462982aba76316354bc8bc98d584244b09992f2628c68c50c930cad08d1793145698227e2d2c984fc7d664c681f53f18a64cabb7a3042924fc8d2c2122608ad3445dc5dd571575ac11ae7ade6183cd4b5e4aeb3aac8428b09b330e55cb892f354734da9822b44bc658458bb95b19e3e5572b44bc8504b8fa2c461d2f2d66a84bcad3047342e5b51dd2b5615e408119ed895a304174c38a59829787c8978da305613154f)
(k 9 16 0x5d43d5bd175272728ba8a93244e456cc113b3243245e4e55646d5f4344c085fc4dc8fb0ab58fb16b1f62de688b596f4dd615643ed5f0c3b0a0c11a27f8f562c30d810d5182aca9605bd6b3543556162c52c2c2a59f61f6b782e4fb64cc153c3941ca304629fe4ec910394609fea582d6dbaae2aec98bca729db7a18a354176b58b755cf50a58fb1a2176b5b1a292304a59396f4254bc8fb157344e519319355c3056f2966a84898aacb3a46811ace9a2046aae9d86153b5dc7f94f304588688c5087b7a3dc5a4bb95e9d864d07272758d88de9aaa78fa0bb9e632662d6f0d8b265bd6b1b155d3b29653cb90a5b2609d8af154d13fc759d109a0af6cc30c57b9e4684a8458bf234993042646098a09504d305d10af1f4c9674be86aca599330452c4c9921326282966091a5cb0a062d6b2fee68468716744dca797f254c117f33a6885fdd91d1614b9635591b118a624bab02ae847cd318e31431c524d330c37abb94917752d790ab97634c1e655cd352d8b0b78a5b7e1a26095e14b6f57917931a5c84e46356152c62d5718d5bcc3564292b7833d370aca6e608608bc9cabb8688bb9ca63a961726f463b0e2ee61c2bcd10fb5653f3fc4fc5d85fdbd2b2c98af9772b22b27b9f61b633a68ade33aab8304d11ee43c5d8deaaed18878608deb4634c72aae618ab86d89b17f3262aebba72de9815e53b0c518118a3021ab52cc0af2ab831c698c1315936f40f72f2ab8c7055cd562ce56f47d03dd934bcfb1591612e58d53cad)))
(br 133
(k 9 13 0x2bc30c83ac62de58d4f02f56339d1d05a4c3a9e7182dc604c8aaea78cd3952f2a631a5bc15a304a90e55bd4f05acb753d81063d5753c644c4afeb1991344b58fb1a337a615591a30fb58d8d15931abb8b5834d815841cac0aaea797217f53cb58c38bba5e29e5acb183eaee6a9c633a3225854f0d319153cd194e322689ca0b51a2ac9813cccd1930d3326c38c9b66c7aced9b0e334d13cca780c766c933456b0c136c61ce34753f1790abaf26687d97939455caf17930e56cc31ce27e13f334ae815a618a715e66aae718b59ca39d770f319d33427e55ccd38c7285c9ceaca721874fc2bd5713f1571a719333aaba1e659ca27e2b22b2539ca17e6492f58c9f90f30e55cb73545e4a78c39c631a27ec08bcb26b09a625e7d8ab8e33e42bc172c39a619a978668fb0bf1a32dcd10c90c93342bdb361d3f3cc1729c8728ae97632261d57062936c086894f24416669a3a18755cb92dc2f57d0b729e2e417f55cb72c28e98213933a9f9932ae0a7b1a4695d3055939d3b)
(br 175
(k 9 15 0x236a5a3e1b627e30ccd09f9766884e4c331c5a89c9671392dcbe89c89cb0e668cc8cd524d341c15a669392ea7f85b8c597a4dc9f8c098d276236a789d88f90726e618bcac6236a799a2c6be9b67c82e5393ec296334b198153c9d85bc5e5814ec6054f1770b095aa78322a79963e861af227e538d13350f0bea7246c9784e5632dcfb0c5a961863ec605794e45849f96e2ee182c28bb94f56ca493f46cff3942ee5e9071075742762dcbd0618fa5a89d95d314a785e8c53fd811630838c13fcff16e304c697d30da31631394ed8714b53c30e434e68c52f58124458c9f9771574ec5849f95717d322ab9963548393958db318d2762dca797d4bc4bc9c8b09392ba5d4d317d2d5870bf30a30a16ec689c98d3fc8d31e5f4c12e40a5aae4e4d32f409f96e5a97d2f4bb1672faba89f94b176c69ea05b86189f966d9a5e638aba0e296658ab89fa0e69858589161634be8abb3230e53ca5b6a27e634aeb0a60a3a738c091d083aee1853151d302335c121a296c586b5634e44e44e4a73348691d54c19a978bea729d862a920a730497a96bc8a491b2c230262c62d494bc304728cd18a324b0a7611e25e29cc11810c94bccb52cba85e8cd34619ac58d198a9c98617218223a4dcc90d3a3a628a5afa9788e96e2de58c9fa364e4fb0bc9894e46042f4c3a928397557410a66852c61ccd584ae9822c661c61c979896046dcc0b1a574b70c531a574584cd32c60462cbd31a5751b53ceb)
(br 196
(br 142
(k 8 15 0x292718cf3d41d65b816e9da1a674db3043043054b0b59829f818232ce72d47aa9e698698a58389a60ae92aa594f2ae7398236c7a9521f21a61b67d842a9e6095a1632dc52439d4b32c2dcc799e07b99646ca90eb224574549820e2224224c12dcdb0b50f911242848976574e309daae2d69f87182b4f736c304e753cd32f42dc2dcad15d16eab93f2ba52cf320e1ce7f8fb14b36cc10fb1af2765246f54b0369822d53f3cca91071f65d83268388699d3cd3f29e699a204c9ce608488839a613234c2a44c982738de9d62a855ce757420e64cb4855c97897326575b330452cff14b14b34d8f14f4fce72d4c5)
(k 9 16 0x2f430c758c28da5884ecc11a24689d94f2b40cf1a6608d51ca3448d0f71d61b4b10f71863fc64d4f2b49b0c10bd2c661856ce33fc27e7187195aa78568ff15b2ae5753b06d36aa79a21963ecce98b09b91a6085ea9e7595213b1070a938c6d912ae8798db0d11ce36ca91aa3146d0354688a9575cd2d41124d9ca0db52c2dc5695257416a29e3e4a938c53ce714f394c30b516225e718e71b6ab8f33441ee688f92a40f764c48d5d13f2ec9b3542ecc54ec15b32ca90f73cc16e31cbd152738196ad9526d839cd1314344e53fdbd02ba449521b63697a0db26c628628c716329e65952de8e53ac7d1a702d54b62cff31a3ac33ac58cea761874ed8d74431435ef2b1aa7834ebf9af36a59d3b0b5b9ac5846c4bc46dcd0c99366a8fa326f28978eb314bd03dcc7aaeda9932b54f05fd6329e62cbd15a071a5e3ccad34439cc552453d8514b0d52d636e61d57054b0e2aeb59a29d8eb675bd24456cda838ccf2462d6394c30e52d6698e705b8c32f4629b6a784fc5f4e71bd2d26d97a0b70912b5bd31a43455d7d39439cc54ec15b27e718911ee5e8b490739c26ce53fc39452c63d7f0c356c39a97a9e0c5245612f426e5eaba75b0218e3dc698a914b382152734568569aaa7b1a2d453cad86794f0e34bc52cad9fed9826dbd0d124453cd31bd2a4db0a793b1cd56c61d496f4b71bd15216633cf713b2b6524bb10734d6b1670d796e2a54f634bd18d05acbb55c55ca91874e4a5b7ace87b9370f92a46983ac69a762765a98156c5e45a9811bd62d4b0b53165bd495f4f5))
(br 105
(k 9 15 0xbcb1e30e878335070cf64c3ad0f5dc58d1f2960ac9775e41ce53b16316b399e1ce5791f55c52c1ced39820609cebcaae0b935433d5764c5b88e95732c31ebc98d30a34ec986db165dc3d58746cb5a9e14f3dc30433a7c8ae9827baae1ca2fa2b2bc8c5979334c099155d0f16147d3b0eb1ce1673165e5572bc1593dd6720e05c85395a2d4f519abc95d55ccf1593021c6668bb9d687a720cd5dc59c634993d42ceaba761573151d10d19d21aba8c89754742f46159d6f4728dc89dac2c68674a70a741c2e4f33356b1630c399a5acf50ad4ecac861cb332259cbd1af3228e96a30e2d6b18b5ab22b2bb85dc5b9593cccd0b72ea31a839ea32208d434f3474d118d32230452c2dcc6b26335612ae23e8da9e1d615a9c91b1593ccfb4fc3d4a593f23a2764fccd18729227653c798a79829fad60d9a7e43d871a719b19a6db4e63d871a762cb5a9e30ec089face06694b53ccf21e47cad95d5dd1b18727e3025255b2a683833d8b0c597952d7710f2ee2bac58c8b0e0e721ed3999322bca760c7b166457919161d4f1b32b633663cbc967322d8b02ab83358116719933668cc5aae7a89185b87a96a6698f0cd5ad7715715d30e2f262d573dc11a2b4690893350f16b4fd3b4e5c1)
(k 8 15 0x18e4e45691b132304c752c3055d053cf531c9715713f46c474c12a4878488c11325e46195d2ec29c2b410e53a3654825d4f20429c911826689d8d397f43c46d870c71322dcc3a5e30e4e44c8aeafe182978b08b1a725ba6e17a33418629d5319a0995e55b4dd071751321827da7e758839a214f13f2ec609b66a831d3b18e4b8c72ea4ba7ec98bab024e432c234c111d1554b0c71634e42e460aaeae8658c294f2e2272ae98254860957157574b50d51661592aeae87d94f0ab61caea3a6095e2ae58c2ae9d922276c08ff15753d0f13f0c11322d24fd9d4bc61d610bd4e436897953272ba830a9ba72ae9d60c12baab8bc95d4e4a493f0cb1aa304aea96097a7652c9fa3a4e4b5075a924fd752ece7)))))))
(br 174
(br 142
(k 9 16 0x36d1b0629aa3126d8739c6312b38304e72f67f859d61604afa960c139d730ef0d30c15ed4b1691891aaa58c58e08c508d18a26b825fce6b126854b304e755c53d53075850992335070f71e63bd731732bc30483883b02354bd06a8c4982b09070c13cce70618cf39c39cdb20e2e619a36d5b0ba986679933bc0fa342c48d519e6385b85fccf26cb0982316669e6aba6e17d342614cb05a59356cc585f4cb30abf9750c51deb09d60255b1614c90bd7346682364c8c2b62758db31461430e7798ab0b0217935416164c638af32c64cc39463362b6c996134c33d8b3bd570cb0c718b34c5d59335462c705931935ecc1a0e342614c10eb0679aa2dcd31821a677ac273a8e13730451c26e6d98226e51ceb06db1232cf718d0db0c12c673b121eec983058928e7596e0c52ec668648c53ac699deb085dc3147bb5a3bd610f71dec687b87b969336b0b0a0c130a5a4f7624d502ed930d5334ef0d5304354434f734c0c55a4d304a8c534cc118673aae2ae1463ad370bb9a677832c6d9822ee699ee79a760628cb61416e68b12b08678c997634c32ccd1ce17a7baae14717b2fe679c63dc0cd98aa3b6628ebd96f063b36af98705eafe18ab795f624eb46c1cec48c09a132456cbd9870ef1615f4c90bd57c36c3e8c92a4eb0a9193264649a62d46c4b099a0ef6bc31c31c995e4d130a838698c48d3254668a10d319a548be9621a2624b53cc7d4e28d98d78d799b5e5c51ab72466c588a133d851c5704d68714b598526450b121920f24a87798a13a314578e2345a135549)
(br 102
(k 9 15 0x8d82fc8d304659da29e32c5b8c136c46c61cb716130451d7f2727581da38d774e42769c8d50469e6355472fc43d670e306a9e638cbf55c52c1e6c0a8e02e4f352d570f351d771471aaa499e1794e4292bc9773028d96153c304674c98c0a8e5f4674a3aee1aaa49e68f84e577292839a605e51b33c659da17f3fd39179304699070314ed4e4db1472920cb276bc9733065f43058b4e451ca78d8b025251b11b272434434c15fceb1aaaf824da118752413b55dc15f442a18b685397047d2c21771bd64c839aa2ee4ed395e42de9ca765ad8d16b604be9491ad18b16b4eca7b1a316c0ac2182292839571570d6a763ea723ba6b5615e5e5023441ca15658d06353b29e60b6213b29ec6ac21393fc55d4f15b4ecac86ab7abc80629c8fa2a453cc104e88d3058b684c0b9a1a6659622fe508a90c31aa5f8998bf2dc26e4ccbf304316b096b13b0a133c5baae458d5ae6564c598248c116ab99e2aeb48a3afe29612e638d3292bb9e61b15dc1aabb97f5242753930217730ed09375ac69c5a55726e5dd3b70452cd32463cc771aa3054b0f355c525370c74e5770a7051aae30e638d30f32bd7751c2dc1168385bcc33cc679421aa2928386a9426486189d14b136469821493cd775642c2c998b0c15e4c189bade5cc336ab8d6aeeb4a76e7b3a0cdaae1165898230e2c4674c1584674b08b098218166d5715b182bf99616151d071591a14ec5659d4e4c53bc19334c2fa79ac215e5bcef18b33664c878dd1c6aba76079b16d08d08f35e438d7d31a36c38d9d1793163165fd59091b3a5cd771775f416eab94f61cef4e50b)
(br 92
(br 119
(k 8 14 0x60a9631c62d470c115726eabb263aaabb16e685adcd272b9b4239aba97d17963451c5d4147254f330434cd52727384e4bfb92b9b0aac851c614614c52655960457c18a2c242a0ea381f462b026594b0b9ab29c9d615e304638d30c2ac22b25dd396ac5e45e57755c196b0b02a78ad98512318634cbb98212e1a66096f3cc2dec998b060b9a2558d2fa3423423cd6f614bba723165dc1865dcc15e43056904a982be84bb02ab8e68cd8b4ad6c684eafa60431632b5a18223c274fb6146b4c55853b)
(k 9 14 0x17f19e17551cff30e43c9b9d611f36cc10eb1612c6658c985e56130a1e982075a8e65aea10f4ec33c60a9e16729ec297f564baa72738608b19766a8a5b165dc8f8d098b51c2cd7314761430a6853959d5909caee17918ac0a8e7588f8e71851934345ea722c265871a360e31ce735a155d4f15b16721e9c85e5a1302ab839c87a72355850b11aab58759ad2fa604c288fb1ab0a760bc98d4e54f1810eb53d4709929e304634d0a720e753d855dc18247cf30c2ad66a8bb9690c5684beaae3162d2a78c2ace1e6c38c2aee9ca76e09a60c12342bc4ecb71f4684950cf4345cc15eb5a76c2861d47296185354648b092e1ad234434d13042ce434bf1771828f9a69d9e626e55cc08798bb9a155d3b1b118d4ecd6ac23021a62d646a76c29c628e1bd342bc8c1069a8e3058503056761539564b1834d3909c97e609931475fcaba9e34e34eb08d51610c53041429cb0a5b8608c2ac26585d8419ee23e53cd364c23e12eb09ee0c147cd33cc5dcd0aae9d9ce3021e6a58314f284cb0ac08c29825d5470838c0afe65899362c2a8e187615752c253c2eea78e74e5ab1595cc53c15e5b8c5584584658c530451cc39613cd3b3ad7b06054718b2f2315391811755fc60579316614b9a362e6236659822e6356a98b9a72302a3a0e758d51c11635e4b49a11833145a58705e5473ac9c9855d41a4f28c53045a4ba819e698bb4e5a1182614d5060a6e51d070c5b423055739d5f))
(br 172
(k 9 18 0x1ce3dc33e7bad61ee798c58c5b3a1a1304ceaf2ab8ba9391821421429c86e89c879b5e7398235e5e8d10bcb56614d5634374605bd0628dd604ba8bab7ae68c082d5757444e4dd1752362ac4a9aa17b3745a8c918ae481c462b9260b0a1aa304615755e59b18d1cd0d561462a725d434441cbd17b3745d49cb0a17b2be4e5852d26a84e585315c50baaf21963cc838e4a72c2b7a2be10b3cd8518511a778c537a30abe8bfaf260b3e26ea49732ce5e4276e6b16ab8b39490dd55ccb033d85316a4973059cc162d57354316ab8ab9922f2609e63162f6a493741c1f46481f4d5264688e697a30462a362f257c18ac2b5e4dd750276c5ade5cdcd079182132304d5079375854e5a10f312308b1e68383ead26a82647d344234c102741c499354468bd04e8f26eb6669841cef0ab8d56cce707391a6098a0429923366a8c5524608305572fe5bd3942d9d2bc1072ec992361de2ecd50dd1852ec284c517a9c8738d52d418ac089bb0a09d2eda15d434423ec29aa20e4e46aabe1e63549c8dd42cc70838d13bc1326884e9cf3545250b31c5d8738ba8f262b3a2363cc4c8b38679de6a85e54933a838c28bbb3aba86a8ce98a0e73149916a2f53934c5cc1f69c8b39ce13739d0723626e47cf36140ef4dc9cbaa2ae9d89b91f27639d8562c4e4e6afa2de5f4b589c9ab27647d8563446c0ef735a155d7903cc9dade60cb59770a152c39ec5aae7787993942d9d304c30cb1393b439cc50cb1ce5e4c10608b5344679e61e65d49c9c61773b46146d98217f4e4e757c15e6887388397662847c9d0cb2342e65fc9cb3a4a8c516b2fe2766856f7345dc51d072febc982779fe095182674c90c28a9a8e0c732c5b8c15fc31d1b6ccc517721e3bca79a634e10a2fe524bd0993151b1a10c561575173236608d59a14e55f0c0af21c951c1829ca9e38ac0b0a5cc19b615394ec1923746297f0dd41dc51775d5495eceb)
(br 192
(k 9 13 0x30eb086e9a632c161374cb2bc16e578f706e95e718af9da8d81da678e311f2be2c2a796e5d42d4cb05ea9283986b184d85f8b11322bcd30dd30c26c579920db30e3dc69843d9d3755706eb3a3ccaf2dc162698588d316a2f439c6d98a5b83bcbb1ee1862c4578b734c42ca3325610ef0bb1a6738375573dc6183365cc6f28e2dd7b3dcdd16a314af32d3b0e310739c13241c5d4a939c678839de628719622c238cb505b8a49e67195f1de648638918b332c584bb067862952a594746ced3fc41c8d8838a9aea62854cc50c2a9e33a375490bd1baa3a362a63743754741c6ccbd8a39da7995218a30a2e851d8533a28e62aea33a1de30abd95f6ac1dcc519d18abf95326427462ac264841ca115f11b624dd19d0a7a362fe65857d472fa839ba14f28e8d9da5486751b1470d33cc4dd890f319651d61374b11a441c2f48d932236314a909918a2ea314af9526585491b18a588a39612fe5b8f320ebd8ce857a8e778bfabe2be5257532467451d073122ee51cc49e6584dd1f4eb)
(br 62
(k 9 16 0x63b122ee8da9e29e9c99d1772c6a484e43366cc2dd770c748d892e2ab8d099b46d4f33a5783143dc56cef55cb70ce8ef2f2878f732c374f30bd9ee0ef3dd790a316ac4847c9b2d25d9aa33a1ee5ecd518b2cec48b398b0e31891c69197767448cbbaf2ab86a9e61673162eece9ba354354684c539c354ef4e4af4ec6740a9524f719646c83b121892a5751070cb38c688db2f4674c90e7314196688c70c7324ef3fc0db41d892720d7b12a7856d895fccb1b10b1977524a593b29ec49ba1b15ec5ed9d32420ece9891475d462539314eb11b17718960c7798e34248caf0e75c439c918584839ce61ac614f27232c839ce16a0bb9eea4b1279841c5d975344629de27228e659c67f856c09b354689ee3cd230f33fc6db123123dc1baceaf6b083ccbdb3a375b1161272d683bd9d0bd0f7375390c93cda14ec132525a1312152ba88d86bc99735493cac48735a11e539a56ca94e4b89752c25e85498b2ee4ec4ecb70de93b2a4c56742721892ea674a932cbd2c420ece8f30e69521cd2f58933a9c858ac26e8d08d8a92079aeea48578b71dea393b674675c117b584c93add1)
(k 8 14 0x26e4e46146595723621a3445e8c10d561434cbd9ba57a9e2d21dabc9851576742f42f2a79969c8698cb28c2fc6986e9627982c4d30cea465e4624bcaee5a4f73546ccb48abafa3ccd51da3bc6daf21a6c28798ef1b6ce8674c2ad660c2ae61d895e4beb9a608698bd98233a1cd304ef55c34cf330c30448c589773546e86d848cf7374354e71a61aa77a72316674698ce9deb58508469823125ecb38bd8b3b12ce8a3989614dd3ccaf4ec67429e52cc1274296609ce1527683048d0f34ecd10609da39d7b09c9ce32c31c659da0bb234d13bcff0c4b9a30a2341472354f32c5e44e5cd2f43cd3b30434cbd834cc11de5ec9d06094b6243054713b5ec8d6740ca5e9620bdb0a5fdb1147196276bdaf21ce26eceb127685dc798cb6743cd8914741c4ec8389d9a6382bd9820e75fcce9852ee5f539374eb)))))))
(br 186
(br 156
(k 9 14 0x2c63b4bb814ad99773b4eb0c79fe1fe2c276b0258c31ac88c8ace7aabe2c21d65dc67ced3d4c598957cd09b32fa1cebb8758fb63c39d792d62be1ea9f87aaee76ac6a1842dbd0bd6b42f4af8e730c1a65c8f74342be739da21a6047d86ccbd2be998c09b30b9189097b1ec5b7a604bd5e46f4314c4862abec08c090f2942f4c0aee769d61ee20e31c6cce731412f6ccc53b46f5912e662dcd1372ce7683152f6d44bcc5af2c483b5672ee698c89a3060579285ad0c8b66c68bb8eb3b55f3d5530e31da17a60c15f2f57926615f2dcc49dac09d61d60eb2f47699d6057715f1ca1da3941cae6b125ecbd1891da302af8aface658bdb3a7f83bcd504e972bc8b50bb8ef2b4c4b7a1b638c75875af25dc18ae682a5895e42845b96757cc70c0abe6997a2ee30662b3a0c32dc2dccb0719526385babe18e18e30ca93bc3bcc50bb9362dc7784d8c7314cf17734ced3d55b10d1a315f6d45ad8530c68cb505ccc798d5acd50b5a8657cbd7341aa5697d15f2f53310d0af186569f60bb9326184cd432f59d0c30bb3bc2f45bd9d4ccb586d8639ce7d8264af9ce26e618af8afa665e9d66282d5b51d936a2b49113a19d3d45a93210f6d4a194a18d76456899143674bd0778f205b9d6489ce33a1a32be739373ac9931456c9f8ff18612231e2dcc53adcd3b559)
(br 164
(k 9 15 0x3025e45e4ad6f43246887649d354628739772865eb3a2de2ee9999d5f439460c9b96b2465e8878b719650ced17d0ef1ca3145eb0221e1b355c34d77604ed0bb90f3b439476afa5d82ed1f0bb55c50c5daee15a314768bd6059d2deac98612260465854cc50c55659d07d0ad8face959324192275590ef0fb395815f4584294deaee58c51c838c5605530c3ac2bb8bcab631e5dd636cc584b1af60ce932a18a1b9a286bc8deaf6ac83a6e694a302ad963624bd0f325e28e658ad96362439c33c3eaeea185e8c5286ac82865e8c930a315591d1584b1af6769d616e306ad8c7ac65ac176b597d181266ad8565732ee266ad82dd3f5ac60587774b79de15b15b3b5d10bb17756cb1b7a0b1b9ae8ade15a31437ab595b2f42de659dac0b120eb32c728e30e51c6336ac95a37a36e32ca50bb564ed1d167437aac9995f57b3fc39c6d85e4d5189286a9834d532d4346c996f31432c5dcd35f49d13f18a1595e4ef1775ec5e46b58750c4bc6f5b116f1fe998deaf21a6c3b121af316c4afa568c385acb731438d8b0cf1ad315932fa0cf25ea98beaee58c176838cf2eeb58678ff56c5f56f6241c62fa4db7a68c1c6deaee2f2c9af631262cbf99319366c9796f1ad33ec38c9aee312bea865e82ded78d78d798e97867aae19f2a5796242f2638a91af1965d9de1de3ac51c6cd2f64c5b98a09b55c978f32eebd8bb84bceb64cb78d19772ed433b4f5)
(br 172
(k 9 18 0x2be2be9f8c2af654c9b8778d30b716a23e61a862eebd90b0eb57c47d5315f4dda30d32f62fea191f075a8e6855f33a1da6755718f286a99375e41f44e8ad17d394674c51da28e3b451d331da3ed9b28e336d18739477342e57913f316998c790f54cd31070e70ed3ac66d3351c16e73a7e62b662667347d8614e71614fcd09da33e63ce29a15e55f13f0b73950b6041da286b096b6dc3b4ee9816d450caf8a1b1a42cc0af20f70c93ad43302ce90a19b1422c25ecbd11d1dd2665c9ce0e731cc511d6742fe1a6c2b5e0b59eed9b3a7aa7e1ce1e6bd8ef10719e0759cedcaf62f65b8d98568bd2f6679a637a1aa34463a3a063a3ad9b3a33a759debc8628c796e3723cc39cc73bd3351c2fe5dcfb2c23b63ad9d1772c263c4fc838f70f73ac7ab6a2eeceb460e73ac7793f3b434c3dccdafe28ecf98f5e5430a11ea39d3764c39c6a98d33a1aa868c2868b3a8e85b9da23a858da864db55f41a339cbd734c68758c31b51eabb9da36a2aebca3a1ce55c8fa1a1a21ea2ee6191d2f40911f4bd10a264d56754307b85ea3ea1aa61de2be16a6191d2dc6aa6e0619dea190b1aa28627e7d9ce0a19ce9f9da1aa41c739572be99953076abe9b98a5d82b6635cd063b9ab996157d6f)
(k 9 15 0x33a0c5326bc98751c9f82f2c98c998aa39fe1871933d54362c3ac68c999ea21a63591064d470d150cf5675770346bbb7a2f27aa861ea9fac601aaceb66998778f530a5cd6b0d30d36cc1aa3bc63b660cf6ccd364d7951cab869a7e8e81ea998fb2d6b198b0868f52e57715b1ea7f8999d60f5354718675574cc38cb547434667cf53161330b55dcafb467a836d0723e39cc31773edb5189644b586355f5e56350c23e31447d892be7a8eb23aa997605e98d4fcb917d2e263d4318b09798ad698d2fa17a5f46e4ed1cd0cb3b5432942eea193f0c697207d50cbd6c42f450c9718b5bd870bd192244ed744eb0fb018a76b669f85b9872f218a76abe33a35a18a39aaf97abc85295f3b5473ac61b0231e3bc302187314bcb26d9a8e1ce63cc9af607695a2dd3f0b75dc9babe7f8bd8ef0678e70e31de649f617a5bc5d85d8eb325b10718ef2ecc99a21ce5aa86075abea1855ddd63c19ea1aa6bc834cc91aa15f2865e8c99aa0ad34cb55e464c2b4d33454747561))))
(br 194
(br 156
(k 9 15 0xfb2761726056b1ad2d443c6998713b3d430e9db021cabb8608e53fc30c998deb0e14a1ca9d82d5ad3d45dc3d58931edeaf2568c08ff10f4ed0d07a9866eab60ef1ee5c85ad793d41ad5e4b9304172b498d030eadb5a625796f41ca2ee5cb5ac085a4c70d6ad2699ea4e83429d9721f96b58f0db0ef63d8136cb48c79aa394488c7972605bd1bd29434c6bd773127a95a2c21c63945e4d34ec6f463cbb972738b58d79cac081722bcd30b742cc4b1e5ad694341ea5ec185895a4c09baa7863c5ca9e1ce58c29e739a65f4bb8c7b02d98a783554f39a2b659d796f5890bbaf231239c9f9a67a87a87ab121febe9775ec1ca6f456cb4a9e1fec08eb63c56d771bd5f4ef52c1543685c83ecb39a642cc16344e84e98a1862e430c186b59733bc2e6698e7234c106e58d08d3bd6b35441c9f97f0e753d0b09d2d653c1ceb1b7a62b9a1ba1b9634c15ec2160e7435bd0698e71ea46b1a274d506aa1a11a5699d394610552ce061bba3ba4695a434e513b33a172738658d0b3a4686649d5f4c10e48e691ac69aa2ce1d68698a4c839c39cd30b713262a1a27e17253ce72fa43d0b2d559)
(br 164
(k 8 17 0xd51c93024c93a2d4c507393a132728d5674be82d6ce8ed2c26487695a4e85849d09d93a569bac0818626453d2f2b5813946a8821522b42b49109158dbd1b10e513a1ba2764eb02ce97d154584568c48de95a72856dbd5f418e658e50a78f256875b1213a18e7293219626432d895acb08f33b4a50bf9923141540618f25691a264e506aaf21aab593a13a648bc98ace85699d1cabe813ab0b9a33a734d53740eb186699e6584ed56431425e6293218ac497d04c8af9ce4e96a1c611b34c56d892be5a8de98a568ac834cf35ac18a638639522d52f3b41522c589097966569ba3162bed684c89d1ba5aded354f505dd6114b57cfb163236a788595f0a118ac4ade1073bc3bc62ac21f66c55f61c564e68c3ac633ab58b59cd6245adb1189314314b19875e5bd0628b11322454f0a596f53c28d87154d50c504bc2dd613ecc91967587d9a616e584bf9ce2f239c6d8d33d45e43bca30a33dcd52751d)
(br 172
(k 9 16 0x998ed29e0c139c6aaf229e4fc77853db331c5a98a0b5a762e42e4f54fca39a60c13729f84fcd33d43bca79965cc2dc2d47997f39c3cd474ed7b05aad61ea39d4f16b4ec39c634739aa0e751c15aa3b726586aae60e73553b5ec133674d516b2c28e87289f8c73558d1613b4ef1841ce308b52768587681a68d9da5684c9ca20e324768e88759ba619926988d98a4e8e8b7ad989fa163959d11b0c54cc878f73745cad607398a4eaf218a1a68e82ab1a4c85c86495a308569cae28734529ba1f61967295a0c72b4ed0eb3145c857cce8ed274628553256109f89f95f3b465ac21614345eced3ccb560453c635612be2fed188596a5a4b18a793b5ecbc827ed990b67431a8d97b69c5ec5a59d41d3317b0bfb1a34642d6305fda34ec32c5ba9ebdac241c53d1b0fb6743d4cea66e4834c648dd6748597b0629f6196a785caf2122768af96ab08cd8d393204e98a56b8a1dab08395476751b0c918a374bca0ec08b38ed16953c998628b199e53d79066db910739cb497d51c35e372d998339c1cea7b361a67aa7e1ce3dc6a8f33465e53b5ec4dc3b53f0f34cc6e46a96953cef13f0c74cd0b64c970bf85ed7959c3b55f15f68d6102bc8faf66a8ef2be1de61ad61ce46c0c139cdcac21ceaf9da19d1824690b19d4742bc2f67ba761727a9aa1b638c6a8e50d557c991771ea76ad61722be8d85edb9584b54fc634c099f2c60c15ac605613bd371af0d50b91aac686a95a37439d6941c36c63cc11aaaf883a6e9997627e2f21963d46f4bb9861aa304af674ef2f61961a65791f1a329e2f23b4326d99a753cd339c2745a98a1f613a0d56cd8d5e4182739da7786a8d3979346738768e5179634cb57d610f3076b3651cd3af657d7f0679b6047cc333c31cdb3b432ce51f6af88f95f28e2be63cbb99353cd346d4b)
(br 180
(k 8 13 0xc516b3024883558d2e45ad1d1ea9f8604a751c57c1ce609f6a586b4dcac231e30c71a5e5ac1224eb12a786048d871a5e1c54743bd8d64c32666cf75ad4f14f0db3bd8f3151d1731934ecb90ad07bade6a9ea0c56b5812744eca78d6b02728c0b7aa38584e553cbe90d15f634b197215a28e39cc11aade8275c56045f43551b3d42fa7ab3aa5af205b9ea5687a83893ac0841cc4b7a8e84bcad1b716f3dd891b5584a5046cd32b48685d2e40d31de5c8ea87793a8e95a3722be568ef294ce9921ea51c5ac29d471934cd1d11d52c3dcc38a394e30d3b024469a768e89d9720b9584b794b2bc4744bc9117273864d6b3d54f3546114f0d33d43267ab021825c82bdbd27627635abd95f2e4395810c99a6624f52b43fc738d514b2e447c73a9e29653cb094a2c2c0a1a2c61ce51cf5073b262ed3b5f4b5)
(k 9 18 0x19d1da75875abe15f3fc3acceb022e5870ef18719675ade0e761c315814742ec23e698e52c63dc56cef216c0851c3ccd31caa38b70ef3ddb3216c098964c34d5f31a5ec624afade9d8c38304728f74ed7b06b4e52b462cc918a758f71ce35a324d31ad3949d0b71ca8682d6bd95f2dc3625bace16e628cb37435abd96a16a31c698c93b5810dcaf60c497b3b4911727945ed1d0c7ac6cfb922f6c681ee9daf66259312f23e11d724e761c2745dd7b2160b734c8d8c3a46af86347292276b024b87785b875af63dc3047b8e53bd3b23e31a624cb216b7a9e31a73429e5686139431a9d9aa09d734c51c93b45a841c798b70eb3149d057a9e568e516a0e73146b4b51ca4885a8692c40d33149d325810a79ca15e1cac09ba3a23058d13b31a604ed0cf2d4a507385ba9e18a9d93a13a5a81829d98f234c0b1a5ca7e29e29429461c73b161cea79de0fb18ad997231e1d61d6c7b66c08a7839d4f2e4304659d6698e8873a9e5f4c0af61d619661c609ce0e753cd32f68e8738728c1053b1e75b161d6c08354354b90c134ce706194a34d1f0b932c34d8153c0c52742e4d539c65869b028eabe13a3945a8724e73b48e83151d7541da5e4cb0ed47ca56254b)))))
(br 190
(br 156
(k 9 14 0x1c616b644d30eea1639434cf35e43aa6f57917930cb59de3326455f0d31de1dece9da17221630cc58bb8dd645330b95ac33ced0c88a57942e438c73a16625bd5e433c25ebc9c641ccd58c38c5a4e737a698db3043bce51673741de1de698e31e6bc99a1ce5a85c87799a1ce3bdbd2c264461d671a137a61cbdb16618d798b1891debcad61a657c304ef3b53b0c7977584b39a315726c2e662d572f633639d67057a6668cbdaee69830d9d1f65fc6bc9998b55cb79772f6778768da8dab3e3022ced5b1a664c306d4cc9822d46d5336bc5fd6939cbbabe26639c5a8fb077a66668e542d5902feb1973624ac9ce33abb95703fc6ace31bd39d630ff6046f4bc9d6c4952199794ac8c3b161ced1839cff316b082ee769fe39d670b9177334758e75e55f1672ae698684b48c0ac27f85795f62c1cabc8ed037aeeaae57d79335770ce9612e609d674a130430466b16ac9dea58838e72d22eeb08678b08ef0f31793bc768bc99933d575dccd06f5331da738af87399e19e839861ee41ca51bd1ee1ce5b85e99e1ce8397220e66ac618715eb395f0eb2de17b585770ed1721775e4cd55cef1790c155cbb85cade2eeb59873dd3b0e71de0c139c33639cc13dcfb0b4b465a8698eb15f07289d674af39c15ece9773dc3ac2b4ce98233a669de1ce0e7305571ee2ae83b9a9986355f19d55c2ee618cd3bced56543)
(br 164
(k 8 15 0x23a604604e52b2050ab22a8c3a3a394dd04eab2474754e48698f515f1a6768b59cac0869ab24745adbd1c5c51865286d0eb0d356d1d0368aa275590b5a3af68e28911812947b5592f4714529593b41624e8f697a1c62be2be67d0734cb53d42aee28f6bca38aac9ca17a3944891d2b2ce9322761da1a636c2cca19ba4e9ea2765dcbcb7a0e361c6ea3a19213a6e9791bd3b5590ac95b2be2f650ce33d4b512f16f4ecac9ca5681daf2ab662c39ad78bb8f30bd41d5b2e61da3756f60433c638cb071ad618756cbbb021b6b795f2f43026f56b394ff15b1871a11cac096f5ad3b0ed0aa2b630e5acad9792a5bd0890779a635e639da18e588dd27456c698d79432f262d572be5a9ea1421b416a56d872d67aa3ac48a185ac604c3bba779436846648938230e5e446cce99334cac94317955cad2be6685a8724e506d3247683c9bac08224bd79407db0272b6a754e494a36ac38674da9928e8c085533561)
(br 172
(k 8 13 0x11b52c6fc296deaf2ab9331610bc8c34dd570cd326998bb8c355cf32c232d4b0d7aae62c0cd3cd9318f17767c5dd9355d79157326316c098d585dd0cd083b7e2d252ce714b5dcc1674ef1791b551c33ebc98b55c5e5c514b0ed55cc6afe18d5e50709d9b5604374739b552d6157c5bc55d7917964cd1a161a352c18b64cf318b46cab8d18fb585b55ec4ccb099d177266266132758a39a67387283053339c3bcd355c346a3860aae678b083053367433aa3af27b8698cf26683b260dd584de9991c9083ac2c99ed7745685e423ac9b6a12ae68726084e87289d30427569674bb11f0de9ce5e4778768bc98667aae2f233a5e4e70c12f215ece9debba96077bbab48bc8dd1dd6d433248b3a608b4b8a2b41da5e59d1076356133543)
(k 9 16 0x64ce099d0e33355761cd183043359d1a630e55d8956d6b0254c10609de568304ef216ceaaebc862ce72363ccb387797f0e755d333461571de56839cef0ef55cc10ef6757952c33abb981056af21794ecd30ef4743bd81704bd8bf97957d4715f30e26619d2b46f4c1334304e75dc266e08b533a3341c59f0a58e22be1b633d571ee56b161932d4cf85ab16c49ea2ae2ae304cd03dcad5e40ad3bd791ee608fb0f761d6f07799a3d59d0bca8ec9a7618925e39ddb29664c2b441ccd5e56350c2f6618624b758c4759f1876043b4bc8d598943cc98c490b346b18668e507799a60866b3a6246c439cbb1b1304728778bcabe669861895e4b50db19a1cac09daaba761d639c1ce6e8739d61d6c0863cc11ce1ce659233fd5f04db3e23ab198b0fb1da61d816240609ceaba3a6985e4769fe2e4c083fcc08aa669dea58cf89daae1dac088eb0e09d324608b91cd089674cd073b16afbbaa3813a759762f2c994b16313b13b5ec4ed9f2ee1c95dce520e5298d16ab1839cb513a634b92ec39c978739d6a58bb96306d99f31e3bd794ec4eced64de5097ac647c8393b0c9b62725770a72762164bc8f875a0eb199d19d3262aed89c930ebb8aa668608ce8c31f62a87db260699cec996a16a16ac49932ec1e72d46e9ce64d4b102b62634225d53351d50d61))))
(br 198
(br 172
(br 161
(k 9 16 0x3ad672f663c6bd7714b62c3ad7f0d31d6d18698af57ce714f1da3444c83ec769ced58d7b1e9f8354d347c37e5c453d776bcf713f1ee2963bc9f8e70db9ab39c679d63dd7f0f719e41c8f95f62c14b304e70e769c838f758c5fd837343dc1f6b898b4fc1f69f96763c3b51f03451f62d691bf2ce0f759cfb5fc1a27756935e52c16e9f8b4a0e1e6344f74cc52ccd9dabb86dcf70579692ec734b499a0ef3347bb367253f0c7b363dd335ad9d0ed0738f720edf88f8fb69ccdaf62be53c8fb0638e755a30f70dd15f0c99ce47d4b305710d1b3634652da75edd1083b06ce8e4869abeb583353f1ee41dcd58415e1ce7687687694a1d6429961b419e4a8cb474c10af186186528254e71ee47c24d4f1f6608609da6e85a433d772e2a7933073a3a6084c9ee6a81ce69a961d64fc83b260e752caf02cc538af39cbba960a739c838ed64cc10853dcbd6d464c8388399a48c5dc83abe075b2657c66cceaee73864ce70ad1ea3a66f59d5dc15abb99a7791f52d79)
(k 9 15 0x1f662cb18182ce9ee5856b4fc5851f18f5e44fca59395dc62cb088d96b5c4bb8b59935e54f16b0c9a763720f34edaf14f66dc55e4a586e8d51da9c835e9d94b15437e8fb360c588e98b6fda752c3459b19b356a7886b46e8ac20c0afe5846a88e8f564c60a7e36e66cc997f4ec0c16fcdd1ce2cecda721611ce3ccbb9a6a5b6abd81672fe7685e9d68db6a41c3ec5fda30f515ada8609d93b4155e54e434d6b0b789bad646c4e4b5a0ec588d89d94b272df86ea3a34641ce75fdcd0bba361d683af21373045b8e69070fb4fce714f1f62ccc1b9a5e4c117939c5989d17ae69722f2669d627e21ae49ca3366bc155e50699823ea56b9a7687d8d790d1f6e4868816e7d91a3cba26e8698bd0bd2bc2965e8ed3ac1ce9c8878e752c2cc8fb92609816d56157c41c6a8c109c9f6568bf83043dc48c9f9ea9c98162c4757f5ac1ee304798d08c14e419a7aa0ec5adee685bcbba7e4ec1da4cc3049d9e6b7a6e19b5ac5acc0a6e13f5ad6903356b4fd770f32eea5b6602bd3f6fc8e9775addd6741a74ed6b0b79aa2de79a6e0af5dcc7a9616b4dc1eabba96c9879afe33a5bcc0a0ebc84fce731e18634457cbf91e2beb5a7608d4ec2de9d95a11a739f61dac08b79810cb1cea5af20af1234ed6f0ee982a596b6743369f94b47d613bc674b58674674d516eb584cce741c4ccbf9e61072bc2e4e730211a66ac29f81ba739931cd2dd6116f3cd3b0a108d39c698f30fb13a6d85acc31074cca78bb9c6668c59613553913b5e50b))
(br 156
(k 9 16 0x16b50cc587ab6a7940a79aa568f215f374a50eb3041e42e972e08a98f56742b458861d9d3226d4cd0c0b825c8674550b90b957c66b825dc6056b14f625e5033c56b82154b91ba0951544897a172669ea228c094f0eb29e2dc33d432946f4d50690a5374ad041c7393a6e86a91a0ef18e6a8b72b4529ea1d63fc4354f1891221545296b794245810d196b0d353c8930e38ac899d3d4bd034c3ad0d0eb50cbd14f2944e857cef2b450c698698e28d24e8a515a7ab820eb50c30e7a4f52743acf4a1a2a9723085dc5ddbd3023d4ef0e71771ce7f87590735e638d51d534c5b87f8b7335773d430e7ab160b7aee778eb4ec5dd8157cb58c48c4aee2be1fe625773d467d43276b38668afb023160d341cc58509ceaf9ea1d638c3ace715f0993d4ed0771073d4c315f20e66aee0a1ade34cf72ee59c3ad5f0eb4bc6f45c8af9ea304e74ed530b48cf182568c3873aee286625672d6de8768af9d61d69d94a2d2304678a50ef1ee39c3667b8ef1ce699723ad8f038dab18f3acbd0bbb1e578c79961a63bc75a7666839c38ccd5a41da334d32165ec3b55f33c35e3355f3ac336668ed076bcad69f55dd8119b35e3fcd98624f7066ad669869abe67830e3fccd18e5c85c9a6b485e85eabe17a769d61892f657ceb063abe6d94a7aa9ebc87786691a0dd3acb58a99863b430c7a5791da66b020c09d65cd5f2d6c585c8a18738cd57d790afb02e69a30c08cd734734f75ac3bc9790f30c182af8d315f3022953f3b53b0bd9ce1d636ca50609ce27e9d8528bd9d6c7ba21e57746b48d334234235d10ad774b91f50afb9af48869cd7743e4c9ba26d58153d61)
(br 176
(k 9 16 0x2be25e2be69873a162be878bcb123dd3b0fb09bb66618ed30e0919823cc65b6635646d0f2ce62c62ccd24660abe12357d8105e8c1244604a5624bd9fe1670e726d8958c67464db10e72f661c9b1a60c139cc78759feafa3aa581f65cb1e1a266866ad61f6c485c46ccfb3acb5b161d6c08778b5867abe46862d5f3341f6af8ed6047342959f3021a2295d1624ff19d0d12942341a6469a23cab597216e3ed810f3173774b599a08d334c08a53b434e528b5b02c4a769f836ca50d394a6183b58f3343356b0e71a241cb59720a517217a669d65ad8b0ad1af2d235e36eb4a5e176af96779434e5acc78f735a625e55bc326bd85cadee885b963079a3e15e77ade59ccd4ec1872d63ecc11870fb63ceb4bc61cef05dacec98758d319a30e6cc6d98617a335790c996339cd10af1a6b5a0e8ea8616e3a2624ad08d0550ad235d11ce608ed039c8d11f3b5e515a688305d50e731ef29aa19311a2f61a21ce4da961893ad932de1cbca5e83acbd11a5c4182a59c91ee5c58f0758db2f45acd177452c5e863d4b734e4b1217a0ef52dab19332c4fc36cf947dd129415f52c34cad15f7348d193774b90cb39a374ee847877a8659c3ca4690b2f446c858ef2bd8f13f0bc8357948d4ec3b51f1d539a2a64ec8f8758e31de2bd8f7941de7258f5c45533434e5b92f0d7b1e3a2cd9ad5ec2c432ca51723b46698b3bc1da0b73ac63b061da69b5e1c725ef4ad216e91abe1f27d43bccd1da1932d2568952e46ebba1cd1f258b12c087f8608699bac7831cbd38c658699ee1829d86e9ce16e63c718ff1ee32c50c638f718f34ce70bd9ee9db260e73046e8609a6334f91d50dd625694754f)
(k 9 14 0xc58f546cc48605915ac6ccc382dd0757ccd1b36243d56b326b187156f2c6c58c9866b4248cb5aeea18c882d65e4bb5bc304eb0eb3d4b19930304ef57c5e52f335434ec16e6697913b6dc36c714d346c5ad931b91933023d5c16245acc49792ce6581ea5bc3d4cd70486ad6624d50858ef334d9866b263262b581181326c4a5e2663dc57ceb12f2eede89d91f2446259304ecad0cb3044ecd50e547db72e447c1a6bb8b73bc2dcf7177312c99ea2766242b4b907bb827aade0ef16b2ee5b9ea1de658304eb4ec5dd1f3354353c5bc3ad8f1ee53c73869a76276c495f0758a5366334c0abe9785dc669d635614e3dd1f1cea781a2528d99727b8e70e716f3dcc39b63353b14f0b3891344a79ee16b5dd070db39cf550d5309994f5dc4bce70bf94f46c46d8917929e97abe312312a79796cc19e366bb98f53c79836d4f47c739a60fb2f22ee669e61f62f26194f4bcef07aa9e0ef67430cf51a133d7723e2ee2e4758c48699aa3054f0db3d4e750d4b))))
(k 9 14 0xd117728660d871070fb3bc50d0b0fb62415ea1b0eb787d8bb983077a867db0ec98c798331231e624fb18961d4b75451ca9860a865e42f661cbd077a86648a19824ecfb1870fb5ec39d4352c8516f1572866894b08388394ea18ab853a8677b0e057b0ea193b2ae60461d4b30c0352348b14e21461c815e4cd061b6e5bc52cfb0ad93355c4cd5b2ec610910c918581077aae18a588589aa2f5791572fe25e7da96de8ab897aa626634d4b0c0af21de5ed872d6a38aa08393313331d3f30ead8193354ef5ac2c46aaf21aa99a8e54c2f699a96428a38ab8c1162998799021b314ea39575ac34c8589f9333bc34c858539deb588a28e1a615b4fc775473bd6b10b15728e77a6630808d55c409de9d87584581a48b2c4ef51d7933569079b0e14b61c30d6f56c0dd6bded06e8d12a5bd5ac5bc35ef68684ef33439ad09c96f56b1bd05530c61ccd56d8106258732630ebdb7a2f6b585acc7a0e18a08d41cd10b5a0e66b7a1a6335770cd35e67aae286b783bccd2157907d9123246a8dd36261c1f6b797706490ac3baa312224fa8aa1870ef34489335615242e62ee998fb7543269f977306326bf8abaf218a284648ad6043154b6f43cc5f8cf20e314cd17717955c2d633d5717964d371375bc37abca8e0f33bab5a7e27e1813169f99a27eada660dead69fad2778638ab9a60cdb7a334335695ad3f2de0608cd3cd3f4cd0b0e72f2060aae182c98b39760c164c8539d3319a2e25dcb5a7e1335dd4b50d59)))))))))
(br 114
(br 162
(br 133
(br 171
(br 167
(k 8 12 0x604c796501bac79a1735810c0aca6858d0c099a19ac798d5e5af0719777346bc6bdc1634ae8c0acacd8669811815dc734605772de366c6acac883a57906e9c13a5811c1644574574dd09d0f91f46e9521bac085199ad88bb8bb8cf6f462d814e418b58ca199ec8b22d79b105799ecf857b36b78ad8dd2eec08e08bbb2235e5ddb130266819eb7b225e5392b42a4b785dcad4e4668548cd15ad88c58ad375a105bc45b5ed886bd8f1bd35e39d9f5e444d8108f1cd2b46cd7968439cdd3057d)
(k 9 15 0x1772ce0cd59cc898b76c70d730c112f19eed97621e33c6692ebe819a4b8bb5dc67aea17d6746bd9117d6845f57717d5d466cc8acab78cd8d78e0ace6757d17d33abb8bbb22595810528b798212a5a86195212e5cb623a4528fa0a516a2c46d4e57d33a2de2deac86089b63cc084d86092e1621366099e2b235ebb98615e7cb3a0af4e432c779825291a3020a5605770a72ee564c788b64c56c6786794a3046842723898261b3a1862eec58d7b1e0c32a5910699166442bce715e458a56bc644a764c2ee61ade3229cb7a0c71b6c99390c71866085a8d793930ccf0cea7264ca50e0986b7afa56823e4b996126294ad11a2e625c3050f26c05d33c174a55dc175930b119e7c94e0c325c678fa04b9dead85b99e3e40d2778af23e6091666af22ce2b62b6678e91ba1d236d670af3057d1772f6ce86c57d17d3040cf5f5b17dd8b17d05e59f6c41aa112748c17759930216a3a465b1a6757706791f15e674359365ec89b262ee5f55b5cc674b3889b165e419ecdaf62f22f6cd982d0aba33a6bc6bc3b86a8b71960de302b98ee3e86bc26c772c40ee4582edaf1f4a53a419a578458a31f4a70c3336176d78d323c2d45485b99a32d6733c3345cc3025cd9d2bccb17330c62c3a4c5ae623c3345db5e186b399e9785c8c08c099e302618cb0b9136c989e16e17d2746047d32c294dd1825486746795e30d5d17914e15ec5861ace16e1962dd9d2ea2ee6a8fa66a1e17d38c5f59308b21e618bc8ad8ceb4264d7d70c2dc2dc608678c122c8798618257b5e0d79760a716e4db26eb857972b99de18118256d9b16f0c32ec26460b3a1a6adb5e0ceb263eae630234c1aa66b365cd671af2e63357931d6b))
(k 9 16 0xb19592ba09743c70434d1f19eb78ae9de165604c8a7ed384cc32c6997d2d42bd5d43c1322bcd32f22f26595d47c678ef5dc2f28785ba7e33d67057a7e2ce678679de2b616e69859d4133c2eeb18b7ab661a3e07d09708face5db3a1862bd6f2742ec31c5bade2669f8b7ace23e2ee9987391f3ec6657964cad05dd1f30c538b9a66669aa028cc35bc999de0ad2e5671630b3ade68c644605675dcc30529775bc644cd4cca08635675e50f163043da35dcc3153504b3866866ace5bc32667d5b0d354cb1856da72ceb795abca3e65aea1f616e2bd4f065ade1492ec6bcb998e15eb79debb8a48302a79965381ba65b4e302a796e0a90c13343a55d16553caf0d50cd16f19a6aaf22caa7833a3e94a30cef32c1de65a92bba1e0c30b932c0c329ccb3350f59c634674cd052b3a5d5491770cf176334698c116ece8a498e578578638af30434cb76053f5ac0bc8be9864baee8f8e713359c12e6446699e2bc18b5f49739c99a9e14f2dc61897061afa25c5b8bc94a2f260857ad2778b58b2a9e29e6196733d6f0b914f334a48bba3e1635d4ac9652d2578ba8baac659cb49ce9fa8616b0c332663832c304af31cd3868cc35dd6f3bc2ee2ee57b1e2f2191342b1afa2fab48b495d2bce717d2dec0a9e9c86046bd7d31c2debe8cd97d6745f4d7aeabb8bd96f19d5ac43d0f5f56b16f3ed9d31616b43c63b5e21eb98beb22bb8d1b1e16f21e618bd92663da759464419a5ccc5ad61867daeeb48a08a08c7644b582d4cf17d0cf69c19647d7d30c97030c9732cb708fae6132c898ed198b58c302326b998e33c2eccb063af60cb43c12687b562de638beac6d898605baf6619f6322a0ace09715eb198153d2f))
(br 140
(br 171
(k 9 15 0x6742b57929424ccd2ba47c5e4334bf0e318e0ad5e4cb2954727617e6588d1f20cd5ad812de35e5d85dd73574f71a61792ba322a7aee04cababbafa5945e58f3acb711335447cc316b0de18203e99a344a30d138d77097354b70ad1aa49860aa61464ec28c7196e1a22f256aa65285f57519d2a6758be94a2fa0a32dca91813341c55d296bb8bc852d7720cc130cef0ae8a99762f223ccb3dc6046e97909b1262ecc095a6346057d0c357421c5dd793351b07197d15a528af0f73358f0c69aa06d26cc115211a4885b8fa11e30c5e57d051aee3e95a2fa061b3abb856aa6bc94a03c95a3057933423c6687d63cef15d19d05bb3a11a62c8f2f2ae95229450c4795d2fa608674a92f2186ba8539826682959d0d7b1e5b866aea3e9d6678b28ba8b398d2ea15a6057d1912ecc36c4182ce84d95a2fa2eace95204b936568678cb2a43ac578ad3059318d19d2b5815e45945dcc7b0216330254afa3026346f4b29775e414e658c718215267afac9a9e1522646c4c69991470996bd932dc2dd9d043b16226b3857b3a09a2357919f264c1574e7)
(k 9 14 0x2242247d13f0ef47c674e727436c7798f1930fb2dd772ce176172c99671935dce70ef23e07964c5c9ce2b25a4af19a9f95a19d1667b82b414a6899a7b8a09debb82de569eebc873ad2d3ab658cb78b7aee5698d2fa0d12945b8db18666a3e65aea1810935943743e4cd11a579ee2ba2bcfb1aa28e1261ee579826785786199a177634d516f1821821aa30cbdaee57b3a7782bcf715d302266a3afe0933dd670f75bc1267ba9e4fc4fc7b828cd55bcef2dc3bc674f70a52742dc304f729e14a1de60a8e668778bc96f16f6bc302d79727b8c0a8e1de5dc5bcf76748f0cf2cccb5ac2ca4b98b2ee2922fac08b38b3b26b28beaee638be96b31e5b8b495d2fa1b6bc84b85e4db31c5b8bc996c0814a1f4db09762d8133d4714f0cf382bf99133a4788752cae8bb19abc9962fe33d7314b29e31e6755318129e2fed7ad62a65cccf31ebf99d322302bc8b5b16a38b198b18153d6724c5945957514f6045957d524f716b0d3b025ac2dd8324c5258f0cf5cd3f0344971aa5f57715d51c2d25dd9d2fa528b484b8b75dcc30b3a9e5e43265caba2f25296917d0a998359d6930cdb1793022ee2fa595632dc5a4db3dc5a46699e8fa360eb2dc5954f0bcb261632b46092e2d25f4b918f17d5dcaf64c36259d7d193594a953c2a4c9864d596742665d4c794f2c6c9b1a5a53f0af0acb065a53f09f8bd95e99b1e2cebf9767385dca799619a578bb8b31772de3357933c26c678af0b75bc2dccd5ac5ac53ccf24c19e5d8cd54c294578970af30432c5c856982a58579762e62d63e85694e53ccd36c17653dc939cf70b72f20b78cd5dcb48bbaca5b85bd6936cf713f14f2a4618b486194f58cbc92e2ece747d43))
(br 161
(k 8 15 0x7c8b29492666d93f2ee16eb385baae1ee5954f04b977594594b18322a7b1e668bb8669732a5791762ca5e4bba96ab8bb8a7aca5a53f14f17729e528bc99a7b99e1ba0bca96bb96730c53ccf14f2ee668b286dace5dd73036d4f5958f061ab2595493fc1862dda702a4cf1753351b2d215eb785d4bc97d179634c8986b1aee2f219e30c33d795945bc5ccc88c32f2b28344b70d330c30d7955d77028cff2fabbad27781913345db5e5b8ff5945dc0bb166d7aee5baea1652dcb7ad2688b4a9e0cb53d7d07faee52c66af27b82eacd8c355cb28b2a9e19ebc85bad26d8548c88c697d2a425d8f58c594bc869a9e0d325d6919d31a5d53f64c326bc8a7ad2a58b48c98c35942e45d4c358cbb39d1f)
(br 119
(k 9 13 0x578294a0aee30c2ee569ce15607d2ad771772dc61ad6658d39752de16e4ec73b262a65ad8f14115d19ab58579860cb15eb5b26bb9aa14659464d77126126c78bc8274cd31a9883f83f9c635e4d56f16f3024883555d29657aee61832d933462ee61861afe1d6326bb8c15e434d8b4ec29430cc1126a98698609812ba619ceab86389daae276302a795731e2bab596f2dc1a6558b718e32c1965cc418a32dc6a828ccb0ad31cab1f5773a41a70b73ed930b70c1179354b913a32658aba34e52cc33a415ab28b79862ca5dca396f32c56ca596f35451d690ad0569a2172326569da658c30fb18674aa6ba84b8bc9462e62ba344a32dc3b4d31792de0b76bd812fa34cb9887973574c31311915bcbfa621b91c4c8aee14a4e8c88d39776bd7930c1da295931865745e47699a67aa61731a152ca3177604be8d7aba19e62c579770cf574d351d5705ccf75945957b0bf98b5a54b1650f75cc31d9354c59428d772e65f5574bd1f)
(br 154
(k 8 13 0x5e469ce90c75ad4f0dd0970c117f2cc6e8bf99331e6586857d2b53939c5745f4ad17532c7496b33d6702bcc75fc69c53ce74e45246753934eb78674a788f4e42ccae89d9d2bf8578e964d673fc5bc2ba579d219e19b5bd6b16b64ccb09d1da1333264c4cb2b4b5aeaa3833ca90a918d59c64d770c6af25f56f2ba2cec099636262c5f591326bb9672ded08beb3216f5f45f56b67413abe8c995ac68f686198263468ca795a322be8dd8c3674304ed6041c44c8cd85bccb5cd9d575570be8fa0c32cc30ccf2ae15730661a62186362ab8a5a6668d772b45dd6b15917958cbb8c9ad65baea8782b6ceaea2f2c685fd635f43ec6985f57936d931932faae8c98568b398615abc8b79633b57532c14a7b854cb3b025ccba861afa574db026ccf2dc2dccb0b73dd7755d1f)
(br 189
(k 9 15 0x39d9d31a33d790973b412e3ec6e96e32c5042dca333c5dcd33a40c9af21a15e4d1b3a56aea33a64d8d2ba6a8a79670ff59431e5dd651691f6b783fcbb59c604b4a9e5b82ccff1ce548c88a9176b1a5e2eeab830cbf14713f3acb70c31812dcff0bf28e1476054f060b42524cf0bb96e16e33c9b47c684182ceb022cabc8bfa927f84d8b999e2ee66ceb0cf30d5757429ea48ff0b71fe33c69a3e23e65859cb29f65e47698f6b4979a12ee66cbea9ec08d195b2822faa78a4ab2e48b38bf91f316a38a7aee1d6678679863b27faba4b8979770b29fe498bea9e29e65a720b3a5e538688e31a632c6196e1c630cbf0ab94a5dccf0b2a5e2fc5754707d2ea67451d7933ceb02dc58ccf684baa3e302574baae60c369d492ca7f9528d8b58d3a5e2fe1822362d62a4af296618cf59c236b3830d674bc59cc129cff0b399e1655fcff31c17e97aae064c678f632d6717969cc78bcafe9c975035460b1ebc85f9da1aa3055d17d53d570d116953d2f39d13)
(br 224
(k 8 15 0x47d7d31e31eb796715d4ec23e23eae93223e5aa8e2fa2dc8f8fb5dc16f2ba354af0d532d47167067af25943359d177574d516f14f2debe84c8588dac085c89d0b115e6eaba74a1eb58604bc97d51c2f2c78ad39c66cb997d09937430d77664c8833d5d5e46746e8ad6042b57d0f4574b58aeafac98be89903896e6e86e8cb27439c679791865695214e3542b4c33350f06059b09d14f66d7d1655e4db0dd0b533c5f4c35dca3a3eab8594cf0cf5acc7863aee1a75ac5ad8f16509336c594c359c0cd32cb75dd0f16731e5242ce5dd8d16b6046058f5953f19b0c318eb5836c66a1ebe83356b2ba604b70b763c06191e2e55d19a5baee2ba29c5a8bb99a31e4d8c333d571792fa09331c2b4cf17ec08c0b1e2ee2fc3acb732d47059cad98609730c4c84e9725baee1a75942ce274dd30cdb1771b6c785ca8e8fa362f233c3027397753d39)
(k 9 15 0x10f10f59c9f82ad5d5dc2825e4ae96e2ce6d8cf47c5e5470d519d0bbaca668e9196196c0a1e3262ced38b72fa1b64e8b3866b4e50456c36d9354c2cec9b1e6a85b8c98c996e334d55dc4c439d772b612ea99968f84e8cd0cb19ace864d1f19656a8eba821e09129d3f674cd0cea7eae8bb862cce867a92bbaba18133a5750f59ca79473a40dd2dca78bbace87996b5831e354be91e29e569ce1aa5f8c697d15a5dc31a658ad5e4342c5874afa275773365ccbeb323622e6ceb1a32619ebbaf2ae8ce8cb0ed1ba1dac89672a45e4e90dd19e56b0219e2dc688678b70ad5e4a70adaee47829cb732c3322c4a7354cd43c0a733d5316519315d59581098aa6bc86eafa6d86182bd5d19a30cb75dca3a3eab82fccb19e17ec782ba5faf22fa3227698b2d61d619a5389b5e4618ae96a67aae0c75e4bb8b70bca9262ccf53c31e5b8bc85b996bb85dc6e8cf57423c498bc94e19ec599aaba1e2d619a5d4c895d55c5ad812d22d6605651575cc19d605575dd3f0ad9791575cd532fa2dc53cab8b2b165ccdb31e51c25c4e85999a0ee4d85b89730d7747d1b06795731e7385e4e753d39))))))))
(br 174
(br 172
(br 186
(k 7 14 0x1f4066b4afe8abb02f09d938a0fadeaf21021962f49904c97ae48e48bd3540f26a93a2320ff1e5a517a66b3a03c999342d293a0b239c991964645d0c3196268750878f24e8264593a44096a0d7b663b4ce9a5264694812f408d90f57d81272ee87f8ef26e5cc4e4e769432d192e5851bd1bd081132c299d7e50d)
(br 134
(k 6 10 0xb39ce52ca790f16934216962d9d0d5634c0a7e326bc9816f4222738c29aae29c90e968435e5cda14e57b09938a222c28c2ba2724d08344991aace8c289cb3a46abe2e629e4fd851d226eb597f13f55c1a2265576750b)
(br 69
(k 8 13 0x1491fe0cf3a50f19d354316b79673dc3fcc15ac1ee5b87591e1bac58d51a13a26bcaf44d7364c3558b06e932c0b3a1d6302ce9d23161de44c85b3a4f4c10f09bd3543ace91a5026b4a4a9bd304e28d0b3abcaae1e560cdd332794b4b161a55257d0955e4326bcb0235e5e5bd057de55e4b3b1a1131d6a38ff0b543c43c4cda553c4cd67615111491fe55ca794707f9575243fd4f0bf1aa66d475ec5e45e5470d51fe30c5cb0a336a78758cf0c36154957c51c7b99d14928e304cf4651b193075ae65a50b3165bc5cda164d9d2f633a57d8337a3066744d58b66455c57d9d69453c7789ba165eccf8d08d359d850b729e3bc859375f539)
(br 95
(k 8 17 0xe92224e408d43caf354674c288d0ce91a34874853a36bb88d13a30a539794441d6b4b3a0ab61459ca733a9c8c297933a308749f64097a3344449507f0c2a224096a11a0cd46c851992f28883b2309692345a9aa688bf91b0d28d22dd3d0c09ba8c83dc9991b464d289ca6ace826673a320889ce594eb11b3fcb71de4a8d289534216e3bcaf8d2a36ce87459d1f6604bca322661363fc578de3b47db0a4685b9190952343a96a6089f9691962dc36c5b86daae0b746c9511b5fc2ce9e85947516ec2ad66082693d30a748bc9a5354694c581345eb4ac29354e4b9)
(br 43
(k 9 14 0x765c91d14f4292e4b32302de86f5195f455c4f5af0f28e74444e53d62c6bc1326eb16a4b4a1aa4e44e5d9684354d098131a7642ae6a84a9d2445a55e41d6638cb09939217ad283c8992d51109b3545acb91993a4724d29a14e5851691391d24e89515e0e915f4e4dd2642eee48cb075a36b48605572647489aa725e8b48858e9099344af10b44c2eeab9c957cd50bd15f34ab584fcb70cf17aaf91946c1f4599aa2169c99ace8275af13713a748d0af21aa2926bd1b0b358cb589f966c2a221853557909daf2614e91491930f2bcaaed287259b1996f46f59f34268cd28abaf28585247257f664d098d1496943028d8b38b34446a8e96143c2d29e55e55f1794d476455cb58c0ace302c197f714de84cafa222d29790618444b3724445812645cb0a8cc2217a2f2888b497931a684445993449c89c972095634715811af27a62d990cb2364e5a11c55e4990bd1811961c92f511264265391a5165264b96146045a86913d264c282ee3e97a2344c956274604b90c2b4a42c953a5dd)
(k 9 17 0x3423028d874842c779a5254c155c694dea22bc8664d152409a608157694c15e59304dda53a24ecc1392c68749a314b35660b02665e510b316604de84cb320ef66421642b426085cd930e962c3b57b6953d1391a53a416ebd87597b1ce4687388d464254ef13927e8598211a2f616e4a919216608889025a8348812742be1ce9fa220c33fc0aa2087692a6387f9ee8d8778579ee4fd6b1c93429c9321d23043fc8795f46c1675dda14e4b96144e4749d94f4664eca92d29c9057aaef28a49a56f4665690992223a5812fa34a074ae662da54f5a108d95719321646c33c33cc13a5e5694d0af208c982694afa3617a4e4991a53a4304e88c5b928884447497a2d460a762be2f45a4af9823bcff10b0b5444234859d23322649c9aa37a6095e27216546cc113969443cd29aa18274972c282dc9906846e9329c89c9d22be464d2a365e8898308692bcd504695e26442c950af2d21327596e10b2544c9461324ec4ed5710b132c987596e4d82bcc71a15a47595729cc11570af3545e51b3459d060832660af2f285ccc5b263a53d694be89eb02060b269e89eb165e5a105dcc17942ee60bfacc8888b509c97a17a8d93234a33231cb53427484c89516b2365388886793f12a8d8691324e49b08591a74982047a364c8e9051d1b254c12e5857743d))))))
(br 102
(br 133
(k 7 11 0xab8b0a765045d5775dd8b29e1a69d9815853f1774cc2d258458a7e27e2cd3303495b55c67561224d505e456d614ecbaa1e504cb16b2c21333bc6796155cc10ce97317714eab99e2ae9b837abc8bcb4266557177674ef0ab99d204b18b131d39)
(br 140
(k 7 13 0x2ee7b87782e5773dd6102a4775dcaf8a0ac275857c2354755d492fe214bc8898b5a665faeece8ceac24785e4f75d43dcb31412968f99614f23e3aca90c09d69fa221834fc8985b87599ec5833d4708f19e7b8638ab4fc8f8a096ebb8b791f11f2fcafac62be362bb8d8afa31a5f5610a95e54f46c30c33c4ccef56ca987791608b3ac8d0999ee10a7589995654c134cf2fcc1)
(br 119
(k 7 11 0x12e8793f1d629e5d47d1da30c56cb75dc16e5c8790c32256132c4ec618499732662c46196e1772dca355cb497ebb9832eace86657756c0fabbaf21575d45f8ab8d2c594f35423eb5845ac255cc115b2e662c5dcba973276186c587d67539)
(k 9 17 0x306a793b14926653ca39411572d25853b1472c22ae5853b08353c55d751615042ad335dcf70ad8ab1a2bb8bb97233a548408c9ac233a54a761a22e454ac6878594c5a922d69d846a9e14f2b699986316a08674435614fc47d415dcff054a2217e2348d982182ab846c99aeece8c58ceaeeba85dca0902102468a093b2e5613ac1268d88da7e0eb3029f96e2360a74fceb18b11b5dc46d4f55ccf16718b2dca78b991b0d55d408f21c33a9219e9fa222466585255b2665baee1752dc5e4c593b444658d555d0f0bb8445772dc6a8a4aae878bba368f862c3753b5bc5948da7e53cb38cc93b5255b43c9994b1a14fd110a4a22d88d533abb89f89f89f9aa21e6789fa36bb8a0aceb589fa720bba1e2ee9fa224e45e4d5091aee4ecb2b3a3022b6bb94f33d577045aca38ab93b13f5dc5e54744447c87ac215727ec596b0cf51c4fca391f5dc5dd4f46c5049f86753f5dc43cb0a7633a62d4716153cb7014ebb9121a89d96b2ee869aad29a630246c9c81669fa224e48d8cb1aa0eb434c123eb9855d813326845b91b18d3426a8ab91b30466455da14e58b1b107f6642e5810a5b0260afe0cf14746db10589d61332c4c684097ab48bbb4233d11051db330267ceb342ba85dc693426a85f85fa36434c1067b422767fa72bc8ab89f97f304182ab9aa2963029f94f1aa3051b16718e18b3ad3f0b9a7e44d570c5a7e3b57713f4cc2eed0a9e18b2f287a76888cc8684eb19955d8b2fe342bc8b2b5a9cb822362eeab85893f058b323f8cd97768476a223554904ec4355743ccb075a1a60845867a1a31660cbc97f3fd391132d65dcd50eb0eb62c0ed5dccf1773fc16e87b02fba361961c63ad3918b2263fd1b1572365b8d52fc30275852da144c272bf9375dc26ed89a1225756755f))))
(br 92
(br 157
(k 8 12 0x7786d8fe5b8d31696256116b35474abe3fc7793f17b1a64fc5b0ef1ce1de4fcc296eb4a722f24fc5b8ef55c3549c8d32ae5a836d3f05dca3a7e7d97e0db1a69f96e1b67f95728c434518bc89ca7e5b8c10e732c749613ac2d26a82e851a1a5ecc110d55c1828699615736c65886a725486258d0955a4bd8d293948c758d99a555c5ac43557304b70919aa55c659de7b83125a4d32f2ab86186c50d34cc4ad61a6af86049916b30a6a85e5576246043eb4a6253f0d525c1b63e9d63025985e4eb0f62cc85584b70b739a47c47cadac22ae624c2af216e302aba1a2b6599961a12d6bb89b9de0f63ac598c087b166c996e2f2605573a50f)
(br 167
(k 8 13 0x36223e157134b2b4a604d6af22362f216ec99d20b7704d51792d257d3902465bb7ae088b624625191f41d155c51d1f0db16e3eb4a0db464c493560464c72589306d0ac2272316ab97d1772fa18b695a15842fab09c16342c28f9575e45e41dae0b7ac48c4979595fd15360451a366049916e15f296c09d21126a97a1aa3027495e0f723c5b97917b2be585811813a4cb0cd8b72be8daca1aa15264d3939d850cb10f3a42dc6da7e4e4584464b70e74e4749d616e6a82e8d5196918d58c123e55c46cabb020e96046088dacac28bca464588c8950cb5843ac9f9d213a1751b2723126a823e4a8ba6097e37a3424c88f873a1e21e65ac22c2624c0a360ef1e4d517931239d39073a3e11e16e8f89a60ab6e6816e34d9315f604e931224636c7385baca1ce48c6db12ab8bb8bf9832f232655c55cb7179694b4b121a62645bb0a5f4e74e50d)
(k 9 16 0xb789ca6e13f6ac51d1b2f42822c29f96e4dc61ae616e21e618c990f36ca3aae13728e1a69f8c12dce70ef15343c3dc73873a1e2ea61460abe3a54b0931b65942be8db062e6918584b739d3f10f4d418226a6daae3a53711b058a36c595b0cda36c28afafe585476042722145790a4fc3993314127269ae62f443ca39962e617e7185388f34cbcaae5b843ccb18235e614c58abaf29ca4604c89b31cbea720b734d57047a1a21a5f8ba97d57c55d0f32c2dcc139c39c27273abe55c4e4ef0cb2365850f30d770b39f62322fcdb1c617a2ca7d8af15f36c71a6e1891c69f91b2dc2f2b28b28c2a46c48658b28cb36c46cbd0b9a82594b74645dc5b8bfa46bd9ee2962fa34cbd8bcabe9c8b713f2ceb086253f3042d4d539c2dcaf85dcd38cb26ab08b0973354e7026d4b624bd82dd3f57c9ab02878a98699ce57c9186946996e246c48bb8d539d3f26a8fac623e5942825b84291f6249a88f946b08a59471652dc5e44fd6b165302c28c11815fd5f1de4d4e907f0c323c5b8c48c5b82b286396521458c705652bc31cbd4e447cb282cd896045cc30d650c3604a91391772e6a0861ade27ab393f2dc2e6c09790bcb028798b18559c4fc505852dd5f46cff0e31b608db026395751c4e4342ab8ab99660434cd551cbf0bca8e0b4abebc97f55cb38b398258428e699aa15b2fe1b6c9aae1a6be8548d359d3939c51c26a7491b52c1ce549354e4ff0126ab9963a49b15734c6046582eaae5493543d13)))
(br 192
(br 62
(k 8 18 0xe92ce878f728e55c4eca721628c4d48595656ccb0eb2cc0e7524a394f15731ceb0918ae39caf2dc55c53d1b06b27668d0f2b6618638c30cb1863886582dc88a1e618658a5a266793b1e4b511111b11b30c991d24a8b0873a221328d8638c31c41ee39c8593230cb70b73a45a93a14b33c26d0f044c9b2142bd3b57c57cb70879d64ecef06795e858738c327e56c57c9a9d62b630d3b0d89ad824f88738c303248c75bca0e9222d6af22763166bd897343a43acba996312adb3afa89e87f07f1863ac63b9a2eace8858759de39d5b684226428c713f18943d5b0450ae1a47f0e92bc28c578e26e9325e81baa495b43c1c66784c9ba0bb8e2292275893ac2dcad93b26442cada9e658a38db44c2962dc7113256cc355c1472be3bceb32d75087865a96e086f5e536c0db3ac2be75856ceb5dccf52c44d4719b0cb6854f7340cf55c8f8bb9de59c87a964ecc34442ee87887a262ae53caf85ea7e51ceb46ca9)
(br 52
(k 9 16 0x1894fc6249f857af63bd3b3045dd0f0db44c4353b08699e7585e986174a911a1d62bc9d0498b111a7585786da1a9d857a2630cc109b09b19448cad8c108f3ac9e99625430c59ccb18e2bcdd2641e430c608db2a44e86196225432c9928d5714730a19d3ac869852a5751891de4ec152df83a9853049d9d60dd30459ccf0c131cff0679961347790d0ef7342ac13275966132579ba25447c738ff27413632c6512a18686952a584e8b30cf1ce166759ba2547046993f434f28de9cd5e4265852c419631c619321774ed850c29524685492a1d630c12a618389570f645899374b143d110b30991562c4d31de42c31c678898ff1d6af8758eeaf6468638c30eb2c4679a632677a961a61a64288998e0d34348b1321a61664c9ba085276af8ef2165e86791a13b34c9543ce90cf21e0cb1a617ebda8e27e679d617e3a451ceb1ba1d64a8af8eb2f6c286795f26d4f0af98e33c2be5f57b51c5ed4f0dd33a6153f3fc3ac2ee4d9fe9e8bd8518b284a8dd53cc709b18557d0f52c4f55730d1b)
(br 32
(k 9 16 0x1363fc618e9027e699192f6758ff2dc2cc8c8af9fe44cc709d89d94b57ccb08d34c34d192bc0b755d0f11f46c46d5b30c991cd5d47491115f16e8d9fe3ac328ef3b58515b1d29e86590b16ece81e8c2b3a46846d854644641d2ce9192144fd5b3740779d24c9110eb32c46b0a08d216264e93746102b9361860ca578459ba15e2dcd30dd33a086478d19d26393233a3a48d0ce8c77d42bc639d24f43a42ee758ff1868db0a4e8e25e84c8759a630c60cbe9ad5843fc61ad61d6ba81c48597a0e203d264d31942266383287134c9d0c310f1d6c285b9ba4686990a748bc87795f73457d850dd51c0af614d30d37953f4446745f54927a1a60b497e69a8ed98ce83acd337442abe8d9621231ba9d8f707388d34c6e8af18627644c578ce9d66586986749e93627a579961966e85b9864caae0a59ce30ceb13f2dd75069a1e0b757c34d471472f45dccb15f36ceb1475ec47cc31472be7fa36548898ff0af9fe152739d61d68c8759573bc2ac4c86da322fe55d5f0dda225fcb09573bcc70df8af96e1ce36d193ac57d3b0ceabe7f857a169f8ab826c65af69d8b09fe1615eceb0ab9d68c9ee16644c3fd4711353c8c8c30c723228e5b9d60598bf3fd4718653d7b46cc1)
(k 8 13 0x55cdb19e56c5a8434a930c4ec8997a0c329e2d56114f0712c261aae5b82aece93d32cad93218526c6187792a3745e535444254698cf13227a2166e8428214dd2bc610cf0de588bb8b3264bd0499665a9d221e3a4264548578a91628886d8dd19e74830cfb0c33bc73982a78678af97728e1322a4e719e658704e715e51c794e084aaf267a222be34ce944c0b297726d935ec6f43048695b705113122f6136c4ac27fa961321627f855c7f90d53cc10b586e95e21a4d9821572a46089932d3b3dc3046e8af94f43c52d1f10f27a67867869cbb96228ebd89926c2fa51867a1e5486bd3d17d53cb7087952264374b118218e374b316353ca3abe7f83fd772ce55c2c4c70ff1ba3054f0ff51c43c5dd3d0b151ccf44d1b))))
(br 62
(br 232
(k 9 16 0x64c9fafe5ecbb8d5584524d88c35d45d5bd35a17757c33d35232cc866451199354ce889b42374950739ba05144ccb0dd30c3486753b10f44cd527433c524ba99634a32d610eb16111a678c34e411a65886986888444dd0c30af36c53cab0d26593a0d214f26c77956674d5161111624695393420ff1e54458909e892d0bba276ce84e48884d9aabd89a9111fec4839c9b232c19165d4bd224624665651572eaa4839ad08d0b620ae7358912416764cc1b4262c2ced0b129c9752f4292d09390a4a36cc85945ea72c48a78ccafe312a49962f6665113742769c9751232766a89d9bace9322ea3365dc24ac26b4276e68468e6bf230b126842dc3093b6741772dd9d1615d45eda1312e484a85d5bd0cf25430c9d869374491e533a44b621e50dd11b222d0b9a2eace8924c8ba9110990e719e4d888a328985b8b522233a4448d02cd5f4445b9327f857d1119d222c4a76cc9a20a499d33ceb13b30c35ec4a9e0e6a9e59d891b35242eea4b322ced086f5cd5d42ae51c67a26ce996077a46196316619bd3ac6f57717733d99055bda4346bcbf9677d418b5dc2aedfafee68bba92deb122ee3065ddcd2ce2e62f6e08cf435a144451c2f58b0b998b33c344b71762f4ff1490dd189734ff58c0e333c5bb1216e3ac734cf6854f0ab9b62ee6794744c58c33da11493ac50577067b122f6d0a9e61a3610d37a045445e51777343acdd624cc8658bd19e3745cc62cbd735a10eb2264ed9d4e4a9)
(k 9 16 0x13b2dd570b72262927fa3616e0e744d9d0e7276559aa0a330c2321fdaf2dc43c7f93f2ac4fc878e72cd1117d073b3abd8bb94729e3fc2f6bb8e74eca08c32dc44d0b1391c144535034986c48bb98923e2163bc2f63c96e9d8a795e1ce899aa4e8694d8a922eebc8465cd2f2282e4aea11a1964ecd114f2dd891753126a8748749b12f2858d8aea27abd821e8993b1fe68b1246565029667b9a9a8a3af214f0494fce716e1ce8789a99e38244b1214f33d19444b5034267471735c9292704bc828ecdb3a52414618b9a2ea177316cdb3a348d7af2d880af6745bb82146316e699d16e0aa57b42388388ef5e5390eb14966ca59a53065dcbeb821d6bc95e3826744fdb12f233a6c4bc99e4d86c4dd2ac1933bd7936267497184139625c10adb36d08e0b623cab488d91152446c46cff2721d24e53b674891b104d8e2e08724d0b4a1d24444eca7a72e096e0c5b9a5d4ceb62382675394d411a74911087a764449c96ebc8ab833caf53c2bd3b42c8c9025e88985e94617a19e30cb73ac1231c65b95e0e32465b8db3ac898c355c2ac246578e318915e8999e19e43c7584fcd139cb30bb9d63fc7397635e166204cf2dc55c5d8b736c62c5d4d0aee39ac483d9b6234bd0cfa965bc19ec5aae5ec52c778b33ac52ce694943cc344443c1562ccd102f6b1a9259887a2633a5199e7f843cff36c52488858c9b14e5e86796e17a6d9d614e59cbd90f10f2dc38c53852d115dccf0cf55c5dca7a3e61a360d219eab8ab88f8ef2aea58bc87396733d0f14f19d222878adaae3bd7730c2f4166879230bd3bd7710f2ae1dea798617918621eb199d5dccf1771de0e35dccf51c43ca395729e739d60625496bc6255b16b6750f14f4e41de9caf29d87390f1771892ee87aae51d1332ca9))
(k 9 16 0x27a44443ce714b47c9b83748685eb0a4485e89cb0a272869621c121a735890bd182bc860b0a46839ac4aae44428d392a447c478a310d4446a863a364e85dd572725a44e460afa2223a4dd0e92224e58518515732651d791390e744460b120c11957d434af53c29e146b59693dcbd8778f755c55c28d9d30a316b4a7e1852f25e8c2a222ae74a1e1b61a26a88698244443cab9793a43bc1468699d3dc73a72578ab9691ce13a32c3164e88d4450f30d3b0465115a4445892362fa7484e84ec9d3a57d7358930a674bf9572723a4dd0d31b34e50d2c44d47391a26a3bc1366158b18b6743dcb346c4e4ba99d32c2fabd94726a7497a1111370cf126a5af6468919471571233dd891de4d862d891576753530433cbc867a1a5d4a38c49822ca10d33c7b8e762417733d0d5e5390499863166797d1b633a5e54746c28ec284689fa1a21ae6b12889527585889d98233a62c8f96546c2c4186868c7275111391822225fc479d62ee6c51b0f7186166bb8bf28c59488a1e5484cc4354b444ce8bcaea28228ec299d11f53d1b086a222828d9462f219d2f48d3a57b09b97718e9c8e91cd444ef1111cd624705394d4ff))))))
(br 156
(br 190
(br 172
(k 8 13 0x204afa6e4d8ef2d2af89b39d9f17f26e366a7b2619e3046e96563c64c999a318253d0b6d43264c88586657750cbd95f68c3464c98213276a7a17342ca78b394f5ec77b0a099102304fb09bb02d19336741de9b8f0abe0dd15742db553c7f45dcd79b51baa798533adf83055f29e7d8216528da374c28e4aee6753319d35e584ed694204674ed07d2665e86192a18539c618811fe30a204cf2d4644368bd9a51dec299d0f72949903e98657d0d0d1a1ad9b22254b093d17b14f42cd28ef6146687f8e73b4b907790b6141327d8b51da9e8dd1a31f63b59d30455)
(br 192
(k 8 14 0x10b226ab8b7b4634a1de342858abb12e680cf434ed55c97b6ab98abb3a1d66cc6cc6bd7b5ac9ab222f6226abace1de55cd2ac20739910eb322869613b4ce98b55c584b39f6af8c495f1356446f4c4ade774735ad17b2be35ee6b8a60c6bda134a10d3cad2935306644e6ac22c626c694d196e34c778b398b4d437e7f8e71134bc9daf617b58d5f37ed28dbb422be6859f39637ac78c596b68c58cbd9891f1695af0af9d6c18de1ee07b952c48b596e34d0d0af3eca316314b13538d5733e1c634cee93579da71630b195e678739a60b15a557057ac67342bd7b3050b6d54f)
(br 222
(k 9 16 0xad5dcc7af20999a3734c88ed0889febcaee2ee73ac61f63fcb287baf2b78b18ff59c62cda8c8b5e226b38859430ef1233dd3b18b2ee7587b8e721618261ac667d3b1632bc4eca5077a7666833d6333e63ceb0cf216c583aca75dc67c33c858e758cc36cc31c304e744d7906190b58c2f2578bc96739d130d79cebba663222ee34c738ef5e433c73a86276b3869867a863bcc4b5e76aae16f1d61eecfa7631eb382dcb38da9913dd8958c2f218ec490b58c67d330eb33e60d9339c5e56911b1892f21a14d47d58c312bcade286b4a2235e073b4e64cdb98f58cb3b6a5a426ae69676846cc74885b5e50cc796764419e3dd8914339c698ef34a07d17273860a26d980fa21a528cd15a67867aeed9823ccf1963bc739a13050b5e55753c53c31ebc9ce36a0ab936e6b1639ac283ac89aae34254af219e39cd36245947b8cf08898f5e5770b48cf4454f14f1eeab858dcd2f273a861577340ab7347d53d3509baca2f2b4861aae0ad5e4c598517953d773bd4b)
(k 8 14 0x2ee7fabe2ee6199d3fc678f725ea585dc7ba8633aa595e14b4bccb29e2de1d63dd4f0d38c162497abe9d833c32c6446bdb51f1694cf53c63a164ec5dca79372664bcbc9d61b553cf70af0cea16ee89994f2f2d2897b1289aae1da2d27387f9771ee16958ce750cb085e9691632ee73a961331d644d912ce266c58c5b4a584b482b50b3126957955c322a1859c7db42a59611a12d62d6c8aae07395f2ce55c85b6ad08ecb0a07d36ad2ac214a31e55cb7aee3ad9153e0d2e4216216bc8859362dd571de17358c9d97719f33a664d0af2af8998b499d5e4e499950c55c8898f216216d0a9e25d6959c674f70f72c65b8c7899b3a2f27baee2d65e4cf50c6990b07599e17733d0b10b4bc7baae32234285a9e2ae18629c76aee342a79de2a87794f0ef1b56846750b55c6759914f1576cc42cbbabec88b58999631da31ea78d7aaec8a8629658c42d4f0c119e3ad5719d5dd792a4cd))))
(br 154
(k 7 11 0xed1911da5c81a5cd2ee7355b1f4734ed05e8fa59d9d6f42bece94a1a51e513b1ce56b5a1fe769721773fc5dd5f675790d1b3a15f674e1b3a3ace2aa61c359c2b5630ff57dad0cf1823b54f5e4abb0205ab5a604ce8fa2ee56c694bd056c450a2d68c12b47697233a52ac21810a7b024c96137416b0c759cbd14a2747d64459c5fcbb96f2ae618bd3fcb798f2ae57c55d732ce99b3a3b559)
(br 158
(k 8 13 0xd38bd3fc63aee16eb787fabe3022deac9de2be5ecb19590bbaf658cc5959595371652d21fec08b72b2738bb92f55c38c758b298115f5653725e0b2abe4bceb2dc2e455cafab22b25b9ce1725644dcbd18e2b22e4e7189604ff2d42862dca51722ee7f85dda558c2ae5484fceb2ae5b85b9ce2de584b39fe1d6698ef6041e450cbd95f2946085dda52e5593b44dc54cb2852abe75839d690afb16b28a5b027f8594bda7e5bcb38c797357c2f64c8af96a2c6609ceac9f60b955cb28da8d2ad22ae618ab8b959427e858ef2f6c28d29571ee0f6778c364461430a9f93718b55d0b0f718f4fc9b95769426ec78d2aaec895eac831d0b1572dc698abb4a2ae0db3ba5c98e9f8cf42c694d30abb6a6957b0c30d09d25c9deacb021891a5604bd1891de50d653fc2e6858ff26e1372bc35e8598e34a5faae2aebd8d344d6b)
(br 178
(k 9 14 0x2de70d592ae5a4c30c11f62c5bd1775e450427656cc322615f3ec52d790fb0c35e4693fd811a32822ee1f6c0b822c6705792e430d9d13b1fe26e5dd795a45e4b198e2c644d5730c2f27f9131725385c8e71432bc7f8b4a767d8b48bb9fea0b7a0ff26e2f655cef3ba618ce8b7a1650c674c2bba5a4bd9f6ac95a0bcad25c85683d2ad8fabc8774f4af2c2b021a53125c87f86d9231fe6195b4dca595f2aebc85a8ff30a18e3ead6c0b9a246ce87b8ff26e2265384dd230a59675e4ff12355cc3055d5b1572c6bc8e1889aaee68fa6156b1c12f2615416f455cb79bd2d6ac97a37a3027f86157b2ce57c33c978c09fe348918ff1325ac7d30c1fe608346bd8e7304c318130a6749956452c6b4da9cd57c34a5bab2312de82dc991f4fb1bd504dd0ab8abb9ac587790b6742d27fa863020ff16e588a90779621d654b7a0a7214b96d426eb1863aee18ede9690dea16ab95a1ad5a442c9b8f71fe2ee77b7a3e8b491327655d9d5e4604605b51b51b537aabaf237a0cf55d790d7aae1af6f5797347d07d6646ead613b2c6d682c66395acc8dd504cd)
(br 186
(k 9 16 0x2863bc3b43b4ef30c56d6b2824cc0bd4fc7696e0859f69f98e097a825e50b3349b84d8d296e2d6a19ee16b42cb393730c17d7b2d231ce68c4af22d50d16e2f4286bf97716716e9785a4b957cc3036cd08ed16e694b931d8139d631bd2820fa50c3a4a1ac60fac598173473533163153605790bcabe3bca199a2f22f266b3a14b63ca195313f62431c694b917960466abe16a30d7743439c1cd5dcb74bca985c8bc9cd13f38d8119d0a9604cd57c112294e6aee2e56112f1cd36a4fcb726e3022f43e8af9431525c9ceb19da75826cb397952c6f44d98156c4cc31d810bd19ab19612dc52c745612b60bcab673972bd85ad5b2c27783350d2f20cd6acbd0cf19f3358f1793a2738e885e99ace8869671f61dac8876ac239ab58ee852ddd3b4e6af214b1d6bcb3ac0abe19a19e30c6697a2ee73a867f87387fab668c52d7910b1feb584bd8954d13057db5434de87795f67418e1325783c8d19326189b95f2ee615332b468cb596a33a264bd0408fa6684c9bd3b43904cd852b43e81a4fb26619f2ee61857cad4cc9967466854c73b6a76bba19d2f4674ed69559)
(k 9 14 0x2d2578589d65dc624ff16b2ce5bd3b50431c7782bc75a9e58ce7071aee3bcff06b57718ee0ade2169b87398959d7916b16a2d635af486947790b30dcd04693b3044e8b13ec5aac235a7a421af4ad2a787b967066dcd10b4354f5ac39ace9a119b704fc99b56dad07fac667ddd5dc6f4a78a7b5ac78a78a7aee3bd4b0a79de42d535e5810ff17718e4354f1414fc4ec7f8d297953c312a7ad258c505612dc29ea083fd4110d2f2a7b125483467f97956c9b8b0a7e21a4ed410bba1aa7af615b4bc2762f4c31962de67a9e0b497aa7a7e31d0b2943ec2b69daf25041ce698db0e70b732c9d92e1324496753c18f31ead9532cec0af2ee856d7910b53c42d4170439cc09521bd5e5892b453c18ea797756c1f56054f2d629eb18638ef1ce4dd5b5e45ed6700c7274e92f23088969425c758aab08a08b3af2b497a0e734c31c7396a2dc39cb48e753cb49fe3dc53d6f17b15e9b8d795b59c42cc4aa614f34d4b5e40eb56d3b1690418af6cc31c64cd316ead869ace738cf96f10b5ec56da54ed4f0a798f62430d7b2767fa8286972053ce71fe4fd7b13f34c990a78b539c1a62bd3f19e5dc2e4c713f4dd0b0e73461feb5885a9ebda1a2160fb4fc53c9f9a6569a56f434c2bc9fa16ce84cc5ecfb2b4674bd3bd59))))))
(br 141
(br 178
(br 102
(k 7 11 0x2ee23ea7a7e17518b585cd50453d5707594f2a5491792ee5691f0ab59c6958b14b5e54f14f2966188f97931629e56a8269852c5dd575e452c56cbbb02a78bb9750b358cc5a824fd5f0b199e1770d33accf1eebc861855aee0a35e4a73fc29c10a6791f5dc5b8f75041a533db30ad6341b67f8cf3041ba6096e31a33cab53d43)
(k 9 16 0xcf15f25e5a96b0afb021896f4c68679a7605c11bd5e4b3a9e056d2f6f5a712f55cb384bda713d55caf85badeb1834d57296c089790f5dc614d286e95736e59c34d7716ec08b782b5693125e54b0ad312c085eb4a31217ad28a90a915ac08fadea9e0bba9633d4f17b43cb7ab261855cc32f254c4fc65a5e282678c711130c6d83749915262cb73023eba21cd60412f2f4618a91f4dd07d5f46158d53c4f458cc5a826042f4c097d53c910890a09ba6049e962302468b50a093d1a4a90a79432823497a1852f4ce93d24443c6186ea5e36c5e450d7d33c33c978c713d2dcb517f0f750c978c4a9e56cce97a3eb7a27a19ea193f2f21a52f54f564eb14329252c9f831656922a08af86186197aa194b13d122a0aee39a644c28c6b120bfb625e8a96954f0b71772f2a586dcb3a9ec98a5b0a296ad859cfb29e9f8ad86196e9eb0219d1f456ca593f08fb4e6146058b53c2c6a499d27a52cf714929629e5bb6e5e452c5bacec481bad29b75257b0bd0ad11615aa099e19e558b302accf16a2cc5b95a39a6092229e2444f46e83495a674baaee59cc305189714e5e85e9562cc3dc5fc4b95229c1b4c58d8aeabb99e0ee25cb38ba99e5a8558c32dc7d50dbd1751a552416ad28c12dc5dc6d8182bb8bd69453d4b30d43564ff0c0b5a5ac5a54f0daad236a1896d543232de8fa1b114f3624cb5a5a58518505d0d88bac29322a462c91141075b02a785ba7e3eb9a30a56c9f8f90a5aee1855a41b6b4b265bd4f1b158c5dc5e5695d453cb495b2a64fd816b4232b4836d196044fd851412dcbc8bcaf62c65e47fa86de95a36217b5ad810b70b73fda50c316e3dd434f40fb57c57d4f14f50585053c7f1feaf8a096e1777045b99150c0db53d3f34c23ea58a59593eca1941464ad634b9))
(br 158
(k 8 15 0x1a32b6c096f1a355cb998315b177584ff15b2ae5dcc318129251cabb161965cc3dc7fb1e5244bc2f57755d630811723446089919630d59076b021732a557153181136678c09575f5770bb96f56c1af3b4b9aeeab8a4b165b868d7725e30226d5744c56c584b4a962eeb985aca9524116a49610c756d810b7a92302ad96e15b605673fd89097a260bf4bc0a76044d9da504cf3ac292979670bb9522de0a958d8133d5730c51cc1868cbd28232d770d0b5e5cc7db021d62d659967316604b90eb5643022aeb1a5e6196ebd8b58ad957063b4aa3a2630c0c3604cf28e19e5a4ad957186bb85b8cf186ac8c0aa6759a60a99eeac8cf0c30cf27e55ceb5dc33c1eebbaae63d630618b79675ccc785eaeeb09590d10b52f5693fd43)
(br 186
(k 9 16 0x4fca194b1a2286c68c6af208ca965683fcbca96c683e97a5c83fc89a8e19e3ac344ff50c46417a7fa8634d4b6f431e8c866a8e0c596ea398f07d9a6bbb4a5ec28ec08a3a265dd5f0bc91351c3b57755c334af91954c62c0fb2f4ff1dabb87699a1f6645814fc58c33c6b4b919a23e61aee2be5f4344b118633a1da8faee334ff50d6115f0e6a3eb09430c89612dc57ccd0f70ad43c879665e4a199a33c3dc8794a65897ae6b1843c32ccd5dcc316362c3342c2e69912f432d8502f5cd584584cf2a6c785e82dcbd19e17a33dcd1192be50ccd63d6314762c3dd733ac584b19432be0b757ccd063d43584668b0aee19aafa3e7fa8234658431260c43cc311f21e5297a31e60c54c8f96b464a199ab18668cd98f2fa2ae8c8be8fb624eb60434c978a998e1a34bd570d551d131bd0a96dc141334b717a5f5a50b72fa2faadb1231e5f4b1a867fa922862920abb46daa8661430ca1af2de830db36743aaceabe1856344cd9d2f231e17951ccf1475dc32d5706a99a9f8c699d57cd315f13f5dcb70b51fe1a333d770d51865b8cf9773dd437e42c22d65e59b1aac99b75ec3ec6186157718551cd32f60ce86799d68cbd196bba8628e50c878f754ddd0ceb1619e3dd430d35e45f476af61daaf8a386685eb3ac585e8ed33aa18768fb5857719d065aee76b0a1362aea187fa92618c287d33a6ab4a0bcaa6ab852d9b2a65ac7b99e286bb87bade57c55cbb86d97731c16a7596e3553f46559)
(br 194
(k 9 15 0x17b15f51c3fc5ca7e15f53c29e3fd5f1634654b6345dc304ff089abea587f93f2e4624be83085e982e88b953c17ab78b9065a26a5a8ed287f871abe97876b5a1a6cda9e29ec78768ff1a553d770b3abe3dd4b14f54c29c1a6afa9e1667f8af85e9f634c675793ac34caf8cb3b54760453c30ca3af237a28ec986988fadea787f95f52c9114b27e1793dd4f15f17944c6954f51ca50af95a2c66f4bd2e41f6a38a385cabe54d790d285cabed8a9ec0ad219369419e69a965ec1963fc5e4a799e0e3604c752d5f07599f604302cd8d557c31ccf875860b3e265811934cda52d219e3fc604db87db4ade8cdafabda8e2f643c2b476a2219d57c698464af98e166678ce9a6bb86991a354bd4fd590bd31a1bd2f454d8d5bc584afb165cc5dca58d2af65bc2be7d98b5a45bcb486914a2be749962de2f6694a50c694a2456947d4f15b056ccf1662dc25cc75ec2456f0915a51f3fd410b199315f67419d57cbd5bdb11a519915f3ad8b0ccade2debda260e897a5497d53c33231cdd58c374be8ad724a509915f665590488489fead82f56f1892956b0ad122ac8c49b11ba2b5636f45ec6c451ce904bcafa9e30daf1632be584fb1d2e697a2a60991d252a9e2a62646dd5f34e6184c8cd8c35ec2dd5f3fcdd075abe5642f466cff2b2b58b78b596f6dc34cb7abe2d65bda730c234af8ad5e59d60549)
(br 190
(k 9 17 0xa1af229e8c95a1575e4c131229e1ad53ca3b263126754b24428e5e56f1792fea783eb4a07b8ff6cc3dcc150d4b6f412a794e0a9e1f615f6d54f52c346a5b3ac08d29470d28a7ad2a3a325ec55c33c659191a63b2d2a8e0ff57d4b15f11951d9d5dc5dc5e434abba9e1da53d5f33c0cf6959b3fd43069869aeea58a7aae17a53cb38888cf5dc58d5750cc356407b922c4a9669457c2c6695190d2ac65b8d353ccd39adbabe34cbd9896bcd199339663db553c1825a54f396b38daaee1af53d5b0c11c752da50e69b534a5dd4f55d8115f5643345b88996946444c63d4f14f16e62c32cc16942c4d36046c41a658b021f2d2abea38b197718d33a2a8a7b4a14a1572ce668f715762452b1a17a2f253ccd18f1f5a579430c15f33d771773fc53cab986d2ab2a1ac23120c21e4a504c87930d5906eb7a54852d612226686255f16f28e2f6af95744c55ccdab2cc88f84e86e8c30bd33cff0d7af631c8996616666ad63460997151f2c232647d8916118f71463cddb1212a625a56bc57c2c4d33a41b6c98d29c618669b16a7829e6398606196e132639ba7f8a38bdabe28eb78f73acfb60549)
(k 9 16 0xf763d4f3220c12a665af216eab8295770c15e43045e4a799e2ee7ba321ee3fc5e4a791933c9b05dd4f33cd352c1ee2f22ee5e50f18e3fd5f1a6a5b3a31618115766d8b6d4604668668ff235912fe19b46419acd99157d67075a321a2699670b71fe46b3a2d659c2f4b935416e5ed8b1f61feb38678b753cc8aee9f8bf96729e57c1d69f98f29ebb8bb8ab94f1575e55f2f6678888dfafe186b398f18f5dc5dc3057f674ff50c2be1913fda54fc56433ceb0d2aee564ff50c1feac93364c6d4704a51720cb2942451f1725659319363c47d6f53c3ec6254f2a6c08d18d19fe0ff23e688d19962d4c30bd1862be7f9f60b3b127f92f18118eaf8ec8624a5704c0aee1fe57c6db1ea7855d5f06795f6cd7711363c57cff5e54b5a4196af91f1b66055f19e63d4f0b3abe7f863c9b3dc2be32c58c61a3e0972dd8f19a17b312d795f6054f4bc30c69ab20f75640d333c5bb1e18f6bd89336a7aae1a657d53063ccf1893dc63cb753c47d6315f5643068f8c4ade57c19d22cbd2e6b38db96763cff50c1da63d810cf0cd1d6cdab219e0a5624db0c096ec7a9e0b75ac2d666ca557c53d8914f63cff4fd610af8c5ac228662d733fc4bc658bd16105b919584f70e69eeb9b1eb185ecbd2f217b1932956117b5ac36c7f8b75bd1f1a536e5e45e49717b2f258cf763c64cb79a55a54f0f2b122b419ab79b90af996d598f5e45e5735dd41))))))
(br 153
(br 186
(k 9 15 0x528c498514ade95f2d256c0b721aabb160e762d11196316669d61a634a558a496e1572dc5a5473ac7d865a1619a51c524ab1572925b9ee15237a889ce10f292668af9ce6186d5692b62b6a49433fd7707399619d57c66ad21475a432d5f16921e172af9ce2d27fa9626e14a878ff0b794a638cd5241d27f8e756c5a40ceb1e69a9673aae898bc87386ab4a2a62beab99ab489f85a4b939c7fa860ed1f46447f95a3226687f4cd15abc89f8cd17f5ddcd504694c498518b31e6242865e922de85d8a93b42861525e8cb73430a488ed6f43fcad2946943dd1928666a92b18634ad0445dd33442c39d192f6c687b83469f9772b4e750c3343ac50d933b5736d46f45dc24463c3a5932b4688c9977335bd1af0ef294599433b5b51431af664232bbb6a6957d524326da851d93342ee83bd0b0790d08f2569660b71e4eb13756dbd5e42b430979085b261dea59196342ec7d85d8cb2cced6142dc42cbb88c9692b5bd0e73ac1573bc7fb7a1932b4399cea189fb4e199122569d227e2d22cd1917a30ad283c84e92231e464ad0a19225eb7a2be30a8cb4e0f20f2de9a7334d5066aae354f707b90f2cc51c14aa5abec295b0858fa32663cd12eeb48eb32d9d5640cb6146595636c5b8f916230c2be879aace855c32d5f674adb9a4e8878f728e2ee5b8658a58e7354ab8bb57c2dd8915f28e69943073aae5495a43c7f9670ff52ca3af61ce7783bd932de5b9431d113639d0f1de34ce6a962ed5f1492b638e638a5b4e18eaf8ad94b39c50ca595f2b6bb8c6ace296abb121433fc738ef14732c29673aae5497a0ab5dca388788799631d5f0c33bca18a485dd0f4fca3887abe3dc7796e2a4cd0ad95769452ca3af61475cc31d11196162ab85baee30d5f1771fea186a8afa8655d8943531)
(br 194
(k 7 12 0x59c1febdab242c2dca39de2264c4c797316332c2263a4a51bd19967476a622f6694ff524216ce98f0e96945d949196acad629210b524af8ef1494c4e90cb5a57f1310916f444c758ff262cc88983fd371ba39d632ded28b387faf627e6189538c8794a768244732f462cbb9bad283ad3f2ee4dc7f976ac83265998b2ceacafa08789b982c6ab2bc8ac8c5ade1892ded2a9e0bd16f6b46eb4aa382dd4f1ce51d9302d53f39cbb5a511)
(k 9 17 0x15322229ec796b14f34450cff07f87b8e758d432ae28631e4296f53c2b45dd431aa0bb9fedaa22a59220ce8a1a967faee1fe8983dd4358c6254f2941132b442c6a8b743557073a9e5dc3dc73ac63fd432e42a6c58ff15758c55d4f1431436747142dd9d55c4fc57d0f444d10a196357ca994f0ef55d793341a50d5335771893ac3a4ff5e54101a6a5a221ee39d571de3361771825fd4b2de66cff0f760cb5a86b4a6213163c31ebd90b0778af196c7ad639d930609bab5a6e59c3a5771ee07795f304a99775acbd1ce2d66a8cb6745dc778bb99d46429ebb83bd0b62ccd0cd59c334748244bb9693359d69414a858858c13357911313f42c1935e50b19d5acef16739cbb9761ce464afa9618f3bcaf8b70b769442d195bd570af96e16e7b8a7983032d9d36ac7aee31ebd8a795f5e46dc5dd9359ce71fea18bd9770e70c995e5ec758d362c5a473b229f8688ad18257d790c7b2644d67030c57a325e4e71c61ceafa6e1912ee59cd32f23165b8bcabe8786454317b17750d8b15f17750d793fd1156434aa199919918d37425436a4c9ba5e5a54445dcc99992b41af55c88bb26d457c2b50b17750d7933260842c60b32182a1b3a28e14b3dccb0bb97652ce7042ccd08599a5bb620c334caf8ef1ce17618666a325681ee4d84d9de668b5305570a5b821960fa738a7aae2aea5bcac48bb87fa8609b50cac99ace83fc32d1351d6b0a59b55dcad8588c11362dc434bc98ea79571772be31252ca19fef287f99a15f53c52d7743c14352dbd39c18b6d47d19334a5aab288ad22220e22441f51115b2b5bd16b089b32ab94a143444ce85994311133aabb4aac830d11335495f41fe33ad294a37a2861d6664bbaaeceab21435dc0ff3a5931671d631e3fd7750c6d45dd9d55d59634674c6b121995acab8d282ccbb8ed2b63eb7a2aece8734ceb4a52b1214abca9205a8fa8888885ad772ae3fcb1b32f28b95f535)))
(br 135
(br 186
(br 160
(k 7 11 0x19613ac58af8af99662c2dd2f2f4584ed1b30ef1612dc6455f5dccd0bb95f3a42eeb095f2dcff0cd1bd2f2af90b34a668a5734c48cd644bc9dd1616b45e4d290b0cb1a52dc5e55f2f4c4b9a3e817a3e8739725b9da2ce322af87c8b914a3350b1bd5ec59c4bd8b2f2c495ab18326c4ac62f2af8c4ade52c34c2dc6995a3bc58ca5af6695bd1bd15f7742cae68322d3b9aafb4a668b198963531)
(k 9 15 0xc094b15f2eed28ef055d816cc14a4cb12a485dd574d44d42ee6683e8cd2a6ce8b19da0fa335bd15318958d81066ac698a920ed0bd1dab79d62de898b9062db334aa48ed33404895a9aade69466a623be6cc978bbb3a33a9a89a9da0ad4d531605571a5076b4a6242e55f3fc585811612be759314fdb105ec5ed7f6cd7b564c5aae4d9890b91d62b2618cd3bcaf1d630c668e69dd1c457da517f31e4db020c6ab2604cb4d54b0c30b7306d287e4ee95a8582b5bd5ec9aa6e0c30af93615a2f5350e73bccb0cd97a335110ef354c4a969886686cccd62c335630b298f32caba620c31e46699d56415a2c5bd1532b2ce8cd604604c49daa4af218b4d42b4cea6237a1864c5775bc6686753525e62433656a62c08724970ff0e74c43fced6942eeb0b262d20ed6956126229ccd1892c2595814fc4d55302aeb4b6619d5e53157c62c6353162432c17957ccb4c4604c5aae9a861830d5f1ce989dea5854cc314b06c5655edbd061b3a988618aba6a42cc4b0256862581189186988489810c36c4bcb7a186294c08bd9354c59d2f4624265813b46057d0d131e0ad30c688a994e6999aa4b461930da99d2dc35585695592165ec1912beb199a3fc29c57c8685eb3ac09930d30c099157c7d335310da90d62c354604e96744445e8ed615594fc55c5bd314d43bc9aaa63ba5642c4bc9b10fa2241f4910910e9604302699350c08c2c4a6214a4c56f73434c9a8c096f4c45bcc31fe122acb3a5e85b8658e944d7d05b9867686585dcd307c9a65bb660f925e48889694cd5256b))
(br 180
(br 181
(k 8 14 0x5e96f1416ddbd34d79694659730cb47c69511131584e0979262db8a786e9a2bb90a276564182e0a9e4c56f0dd2c26243745ea221861b753c85305814bc6088f0a747c2be888b09826893113129ebc8b08d550423e688c1374cd634634b9861a3e2c665866aae8682743bccd55cc28ab96e262334ac87f86099a6898506994ec0a7e54d9d0d519d2f40dd2b2578c68a74c42dcff6dc695772144c437486a9ec985e8c1982c089884354f704c289db3ab788685b9ba0a70fa344b7282d28276d296ece8244b70890fa6a8c13bc4fc5659d2828599ab28658dbab60c153cafade0f72ee9d99d6041de34cbba7636eaf99a18907d6743dd8b0cd5e53b55d7d)
(k 9 14 0x1810cb44c7f93129c5cabe5ed4b0668335a5326605650cd32614eb7866b02c6aae9d8668b7855cb73353b0979fe3354b17f56455ca599abb8d294b58c55ca5ab22221eeb09574ec27e52ca514b2765c8ab877a9666b460b90888b755ccd4ed796341772dd61039cbbb4ab0ac6362898bf9613269d89d873a26ab86aab29e9a20cb25e2be5856f3029e8cd9a31af5f45f58b10b6948599a19abe8d8ade19a5f57967431257da3177302356afaf22f2b7b1a16f16f624af8b7b4a2be4bb6215f2eeb786d86594a2dda568d3d55c584b297930aa98af8c597f2c213155caf936d1857cbfb46bd84c5a315f55cef0226ceabe5f557060abeb0898a225ed7952cc302dd5f3366242e4668c996e34ac08c49a53057d0beb4a42c345890c11962dd5f635611850c0afa335b50ef30ade87957d37ac485e57d6944ecc48778b75f5ad0dbb126944c4c5afe2fa6b5935951119318b1bad29810ad1bac486986db12869911610ef2b4bb8688ad62426252d8919ad98e0979179254d51a50c49b64d8989793bc6ccb1a1660b1a0e72045e4d31793bcc490b1b335e326326d999b70442c69b164dafaaba9e0c797221a658255a50a5172eab1a10d29585027465b4a5c8d299ad6ac230a2c213b684e2a7a276c28c2acaaf8b1a1634a17a4f4b31a54c460d773262c2c6864d3d15f6158b0989af3169eac631631abf985594b74bd41))
(br 171
(br 198
(k 9 14 0x77a96326b1a26fa9622d44dcc3172c081dac4972a78568ed1862f2674869622f25ca7613b34421a9d9da62c30c768d1a76c08302c49b63029da9e528c58c5af21794ecd11da186b18cd97d2f23b5811a12faa799ab093118f2c257cc48585a52de16e3369a9a11533362ced08e6afad8b02618b193b3453d191056b2259d4f04a98639a608b558464497861a96e086898118153ca5b7a0dd182a7853a1a2165699d14f31629eb384ecf9226ce9912c22fcc30b5986161234b7344cd0db1b12dcb58b519b35e6ccc88c8b4aa7a62b286885fcaf9a2ce87699d5843b5910df8af9f54eca99d65dc2bea59f90ad1e44ed8148c674568af8af1363bd4b08d2fc234cd30434a5b8d785ab2685a6e366296738bd94b6fcbba62bc84c57931634ac88c0b3a3165e46949ab22675931352be2f2675a511364c4f03bb3a2e46a85187914a6099ab5835e4cb022164d4790ef26a42cbd8c8ad6ef83c834d0d14ac984b84b9aad28bda96335b31610d3264ed0bc98639c694b70c31ce64cef0bbb6a59d3508b42cc153d59)
(br 178
(k 9 13 0x33a276296bd96f68c6756b2f22c662c62cd1864cad5e53b3345ad5910d37a3ad4b32215abc8c4a7a5a89e97926437abc8d1a263469894e1cd52cc886da7a6182626f567374375910c14346457d19ab5877877b223228583054b6254f6042265654b1bd604988de8468a9674be860a1a9d85dc609866686191317927a62d593445e42dd3107d07596e9e9312d4344cd08998b52c6686d9d725e0cd75cb74ec5dcde9814f40b72a53d19a98986d18b19130cd5642a4ac97930233214e608d53353b5ac2f2625bd3025f41f498860ab2604c89ba1aa2625ba1a2161825b8cb0db444304d53354f6946249d848d7f6745bd1302dd3b6757729e27a2f62765dd6f326ce9670e6b26bc859d89326a7b7a2f253c9e86bd3d30c53d676042b44eddf0ebaf259cc8b6627653cc10859862dc868a75fc64d794ec89b3a4bccd086b226741b6618b714e34a6042f59305b952868c995a18629ccd5e53b15f31e2f6624c09a530d3d1912f215a060952e697a375891916954f4c5b1)
(k 9 13 0x3b5a50d88dd53cc5931695491613b5893221ed1b16f4dd1613b417ade9616d5810ed1b116f0d11f452a7618614a75b02b085dcb5b0298b3a34a122304c0b3a0eb674ed04c8c12946e8ed664344674c12cedeab20769b14ec3b442d8b0c16755956cdf95918b2c2da9c11595e54f694cc86d54f0a598934a296609da36a6254f585810cc94a18b694bcab233253cbc8ed33444cac94f1d262c335796f43ac26c768d344c668d28cdaf62b6e08d7b12382694e9316a7b02a482b5b11b532236a6f5a7342304d89b353d355f45dc5bd590c133a69599052a26c488993b1610a9684605a5322302302b7b120c49a56bc59da16057d30db10bb86258f1a61829ab02644b50d296a16a5285a97234ac0ac231627662c2959d5844eca98d2b126844c45259d342bbb0261b46186186568d297d1a556434d8123c37a898758d35dd890b0afa644c482dcdb18934d812b2868b099937a2c29d85e86d9824ec305130ad18261b022be2b45ccc996eacb3a0c3605673b53d)))
(br 159
(k 9 16 0x2c63b4a495f322014ab9b4a624b73fc5dc10b34476ac65dd8f0b7624b91890b718216e5c9da63d815840b72eeb098133adfab21524c46dd412c213158c5054f0b9585930979595ac9e9610acad62d64356129c444182bd869abeb08afa5e7685859b085ac2b586990b5654f60416a16a52848a9e2d6c08b958427a5a8748bd53d490ce8615ad590bb9666740b72d49130213b244529821665cac24f4ed02e4ed25e5b8d89d210d1729d93135541695850bd9911bd2c653d8976c6445a84f4b55841d277860a166254f1af2d697b0218953d4b1611fe25ede9630ff6040e934dd153c5ac64499182ac8a78c494f6c53164c2c23056b3342f4b0aee504ff2763222fe9d8584559a2bb99a3225fd31191564c084ed412644ec4eccd2b2604a71bd3020fa25e98a7a564b503757f191604e90bf9ba8898917f2eeb0a9e0bd0bd5646eb7a1ba64486b020b733ab08565830895dc22591354888a78ceab260888b0266ad6d2aca1d22823261829886456b604322c09315fc4c5890d53354f5945955f27a193185604e917b322888578b29d21676d4c29914444446899a111695c918516730a88874b22c082bc6a9323459d1811a50cf234851310d1674cd3056b16b3b55907f8af5ac2cced13b3123fc3453d13b0b7312a793a15ac08c09da5c8b1876b022f616eb58c5abe6245ac76b027f847d6b53c34442cc11b69d94a08d2cc12a688c114a2e56b06046084da96bdb7e5a839cc13b43bc38d7b06ab4a6990b53d591730b734c33ab58b5b024683057328253c30458d1f33ab5981694cd5858d)
(br 165
(k 8 15 0x302be98d27a22229ec0aca0dd60429ec0afa5e4c68c78a79112945c89118d11f29453cf730432c3b4c131ec0ac25dc9b0c0b1a31a2f24bdbd5948d0eb2ee614989590bb92f594ac848959585a51770c30c34dcbc8dd59581062d1156459581262504304c7829e579826158118b30252ac2c68678768c59fe2acc11862ee5fc505a73a40c36056118d5645dc619795951126c4bc1d66052f594a95ec12f675492f2312b28a48cd5f4ac8be98518535a5f56101ad69d853056116133a979da5e58119d2b619e17f26cc72ee74868d7947ced0b339d855845853d161594c106eafa88861561354504a49613025f52f6942f253ca0afe19662c3054f17233a305591da3961a73b585605610bf96156511073ac297b1aaf8604b281d615a61af2ac9316351114f0b2a9e558c728274888b1218634a1ce30d8d1daac8af8e753d613bc6943369897739a6b5791795f535)
(br 183
(k 9 15 0x2be6a8d89d2196978262b585c9d2c6af21d20489aa3a5855ac56c65a5ed289782e58532d890e912f4c5cd6c42be6956b6046249795a37a1d2c09ba0a557c9d977226658c0b4ab5844d6b3a59d12f3b40b74bced18157c69469865b263fc34d135ac336e09a51936254f0ad0d3444d299abea9234a5e44c42be9d9a55e41934eda50a757d9d635591810bd14a19e2945f5776745dc53986a48a998231a1a237430cbb996ceab22fa302bca229a832c30c65afa199624196ccabe2bed2a921862b65bb02978d898d3a53d1813120911772e54f14901f4cb525b12b2cea6a0c315f0dd5ac76b02a485ed8153c2e5416145244346093529467433a48b0ae88275852e40e9504a5141196e88658e91825ca7a3340cb4f4d12d653cbcab21da33a9a8c2a9e1da0853b4c14f58169429e2f66243055f29c2acf70bd90b0c16954f2be5ba7621653cbda6e0b92b2afa7a0b9694c48c28d897234a66a76172172a78d299a8fa82c6ac23a254c694cc832cd16746c53119d1a2664cd0d1a5e345bd524305591a533a17a17a3e8dd0a94c4ac8549b133266a9254d6b17734a34ac58e693d19a6c4c299931ae88d898531a988c59856f5410b0ab2c08b198d302302634748e08bfb1ac59de156624d30cd1a632c2c25b8d8ad661861b128582ac98b9a3044a82dccd262868618a70c1131254538c09325b8a9375a553d65)
(k 8 15 0x4d444469d652a42fa54b12282b589d90b3121896154927a2f29a94164c1894c4deaca5e4e48b0a7a14939254b0a36642c63cd98c4a9e42d651794d5931935f5b11412b227a312a089da1613d42d590acad69ab26c68505772165f45f55f15914f57c4bd4108d5858d334564565791a75845644d5612caa989a9594dc306b08346be99336ab0a6aa78e6817ab5b0a658bb9d2a488586185b89a98276ac20d342ce94f5810ed2f22622cabc9850d6acac097d18913569c858c0ad6b0a9e2be1ba1854445e4beac230a1bab2ad62225aced2dd375643a48884c9650acacab59ba22237474b0a3354916116562c734b08e95fc17a979611aa3a5910e9524c48668a95e54117f17f5044345c8fa5645a8a494a2cc6bc6bd7f31e4885fd4162c2e5812dc0c25c8b53a42ee76982b082dc988d8b1eb28b2abe5f42442dca55840e92d4b76052f4f5a5)))))))
(br 159
(br 186
(k 9 20 0x3a433a614bd1933166745bb1ab58b51a21651ce1ce7d8738db18e47c7d9916f4d11657346f5b11612d22ca6ddb12b25aac60fa3ec859732caa095a0b75ac9d16918f584a08362b29f64c8c89612822ddcd14168cac8da98539ab597a0e7344354fb2b22b26382b4e734c5ba1a1855642c67d9cd2b486b021435645848f873ab25b9da5c8564ef0f71de0ab5950b1dad1856d5919d5a421a6755962c62d630245b55642ca355596954914307d1a55956364416e524c88bbb3aab8b2a5ec0ad62e62ce8585ba3e2eec5a82668c689799a1d22b239d0d0b70fa889432322b2ad863a5e504b518d0a913a2e42f47d161434b56c4292bb810a5bc912dc63cbb99ab082cc5cac24358119b1ce2862ee2e5a32dd593b431cfb3ac2d6c987d9410c75ace916b1da2b23b4b594131c504cd1633162d6ac9a25b88895211131c688b71c6334ef0605612dc5aca08e33a4162b58ed28266abe222434b3b1216a1723227456505b9ce595593445e82dd6b1da668db50cff05d97b0b39b66358947c7182f4a73fc0eb1fe38cbd15ad1826cc709b16e1ce698cf0e716e6a8e368d0d2d42f4c6836cb2b666aa82086b1257c698ef35497826cbb1a62ad433ed31)
(br 198
(br 172
(k 9 15 0x1822e439d570e750c30a738cd0c714e75a2216e59c09b39d8b0c59825a5b544439cd291164414b244609c95ec445a558450c264569611aa57b3a17b2bc5ecbb19aab9a21fe50d9315f2dce73364ec34d6516538c4ecd52162c65fcb08b497b55c2e41a65c87313658cb71934ece70c58c7a862ecff444d10ef1fe2fe58cbd95f39c50d9b3b5a30ce8af5dc5ece70e75fcb384dc7396707395a8c88d3056108d2ca42ce9143354fb0c8af63bca1911050ddd675650cd66c336ce8cd8c59de888bba862ae5b8c899d595a5077aee1825c87b99a8c83041366099a294ef1232dc678669ee3ec344678679c331e608cd3fc8d08d09264c6d8b72ce17e17e778d29ee2bd3b172334d50ef18e10a1a64996e11a12426e748429aa7186953d16a5b85b93a0a5344cd2bd0b5ac3bcbd9a518216531e39cb7191264644ad182a1961157302286695653a426c57866a1a234d5055d9b1575dc15ab09cec59671aa11a354fb0af17b2ee60da53561d6ab8326bd8d2aee73b1ea1a322ce1c631e698a35841469d8af3545857f0b095e15e585813a431636a66852b22db8c597b69458434c991d23058155c36c55cef0d295e6782dcaf39d4342d4f)
(br 176
(k 9 15 0x10b63ccd96b0888b726c5886d9829d82c58f16e7587d94f3fc768c48b1181193624db47c2ae71a1631e69ccd96b50d4f053d8964c7c8a7885b0271b3e23e3fc53d6b62c33c6d8469fe42c2ae47d4f2dd630c79892825b8f93ac16efc8db0469a242cc10b1182c0a765286d86d96e23e6045ea161aa304678b70a1b36594c79b63122f6724972de8588f9675ac63c63cb7604af0af96630262cb529e21aa0863829ced31653cb71b62f8c09c67582b45e8868b596e11f1ccb52226987d982c08c99a218234a4b877b264996f1b66a8ed08fa9e0bd47d411a223e768504d51a28696e445d14ec2d431c3045b85b9a2d2a1a7f9220b71aa8c8c725c5586aa324bcfb0fb2142244294e1222d240a8218e23e6985ba864bc6a8c21f642c1828fa763124ed811fe06da9631ec9885b02fca9e13b053a763dd8f3ec1b6c78c7b12a785b93b505192b49e82867388f98931e5b8858c9b12312a19b60b76042dd1f5ad4f0db4ec9d04bcc74641d647d8111f4ec47d4f2dced2e423234ad0a7634ac59653021a657c8596b16511a7f9a213b3024699b1814bced11916616e59462df94341b65b8f747d410a08d51b318216e538a51561a2304a31aa85b4a34a63d4306cd0b2dc6a8c12344ec47d6b11f5051953ccd)
(k 9 16 0x2d6ab80b94bd4157cb185ace953d851110b34ec3349daae10b1aa6044c45c98119a22ad63021b66d8d5182694c092e228cd55c3fc3fd772d6a1a9e2be0c117a48860972295430db2d64ecd50d54bcfb0624bb55c55d6b0c488894a2e5a50b92ed5f16b1a3222abb0234a35425d4313b5ac2624bb12068d572dd896054f1a322253d4b2d42dc5dd3b02dda553c5d82dc9db3a304cd55c704b59770e73fcb1a860af0b955d4f2766a86687f94a889a225ea0ad21cd38239ac4a9e29e9d8a79fe5045ac3a468cd785bad60ad3bc859d2625cd03fcad3a460b8217ec8a9ec0853c64ca1b9ad88a197f6243fd9d05a89a19334aa794143453d850eb1fec899d74461423ee68e69d24354f0e9645812446146a839a614c88d117d6330218e10a6987b8e72166aa9e16e7f855cd54ed0d19130a1ce2866d8a19892de85a9e14f1b6ab92f60455c97a763fcad2e4644704c086ab22a78ce8a1911644d10d5504cd0ff0d8a8606cdaf435c139ac48d29b32d6362a196e1a674a9e22250cb50a19823a4978db3ec5ad414c565)))
(br 158
(k 8 14 0x2d634268ad20d12d6d88304d12d6b487396b585a5035e63a1634d6b604768a18bb2de17b5840d12dcb0bae18e429823a50b5ada505dd6b1d2d29433ec16a16a60a160c1584fb604604d2836d0b3a5810bdac2d28d506db4a60ad60b0aca39c16eb2ad655da534476972ac84bd6916118b3226243454b1775bd6950c362b29890ce96eb485b8a55840af584d12ca9785956b3a5a50b525e3a45acef604ff1430e75847492f0b0b12564c28bb860ac24bd813b4304fb3ac57c2dd2f1821ce3b4cf0ff1c6b5850ce734c1f65ad6935531)
(br 194
(k 9 18 0xc9a9e1933a45052f10d282b584e9ad13b3b5612e421a3b43b436c60a768cac237a2f4b090d53c1111aae697a2d6cea9212f1fe53d6f11925ec986f53b355412444346747695f5243a5414c42d42d4a79d210b53d7f0dd21ab585ac15ebdb7a29e869d20d3434b594f4440b366c2cce7444ed16b6755915f4bc19337464d4f33a39a2166ead62d4e9524464465ad1ad434434ce8435a32d457db129c42c3a4dd085b5e869ad53c434af86085298e8588d1a61828c9f61a72dc31c34c738ef44410663871abe2f657c759a636cb71724887798276ac2c087685ecbb9da53cb58dd4446a86e9d21815ad9d10d17a2743ed5916a3b42cc8f84444d7444448d2f46a87693ae682f4fb29e0ff444b56b404d304bd11a3b46ab3a1a63550d24473473431c60a1aa78748e69827d8868c12d46049d91f0eb4444ecc13b4a506139a16e4e8ed2e561031ce93ec1226a8244d529c5acac932ce8888d51d2a787483a54f294ac9ba2762c2529812b25aa920a5434b585c97a07597a294768d68ed2e4b75844c52f10d2622e4d5505a50434604b7b3a53ad63126f4b58dbb5a086a9e6f4911bd21a9894e10d5acb91ad21a4bc5684ecb929e4c4d53edb1098a5e2622e4d55042ec978698c48d32b5110b914f445ad0c78ff2c66052f2d65842dca78244c73fc2eceb4450d2d569)
(k 9 16 0x1434341432b5cd1ba9884ec7354f3745c8b38c98c9b6a7346bd6f53dbd0a937a735310a914f4c40c17354f2e50d6244343447d1d63fc2ae64d3b6f418e55d6b4c59d07faf642c698bd1670dd1fee6859cbd6f438c859911a6868cd5ac59cb5886ac24bcfb0e90869821ba889bd16755d890569d27785ac73561336645b118f0d366cc88c155d0b53d811312b2344584fc9fd03ad8953c28648a92de8488c153cbb89a6f4135810d89611b325ec4ba21d2c08f91f5cd1bd674524ce94f322ac97a18e55c3542a51118223e53a9e2ae2b2644ce9575ac302a7ac23e867460b8655cd116116125e3ea82668625bd0cd344988668c11a2ac8578cd60415eb59321433ac50d592627d87486c4b096e6042dc678ab15e31ce91f4ac9311112c266839a5bb02564c4898961334c153cdd07f9d21d2a78c11894ec4ec55d4f16e6a89d89d9221827f82457f060b62c186ab12a78c986aa866242dd7f2e5d10b90558b73045ca9ec08326b0aee2c2bf98316364453d8133431e6a8c798918960cc0a9e50531435a50eeb621830a7a1ac4886afe98b4a05b972d286a99a1ab435dd7043126e8e095ade897943222d68434ab92f705811a32d637a29ed6b361a310d53d3114b14f6ddbd6243125ad4f605b502be5c9f63450d2b26046e86896b33591050ccd2be688bf8cd2d69d93116b0c11a2bfab22866f4fb67569)))))
(br 165
(br 186
(k 9 15 0xef565b50c3585111593362c6c4a862be1cea38ac97755c3acc723e2b2779961433ac232758ff5852f0e30a912218e2ee6794a19e4bc525636f4eb1632e41d63bca1aee668ff0cf14732caba2619625e59877b5e1fe8f8aba1ac0b9a11f097564d506aa1a9886aac226274829c2b286b32bb97d0beb3a6957f312a18c28ff0ceabe988b2aee262c08639d6e69f617a43451c9b8de97f39c39d8b44c3a4594b4b167f8af88cb163fccd11f2fe5bcafac631e1d6a38738b518e31eababe2ca8c8b29de1ad675356046842ae464ad634768cd21a1de0ef4ddaf1fe1376d4d09bd63c34c77a8e336afbf21856346143eb7a2746f47f95a31a668afa1a674791bd1dd3b4868cdb3ac0ab231e1ceaf8cd95f66ccf1865c99d26a34ce70c33bccb0cb336518638bd0b163457c5a9ce33459cc344459d430b909d774d28b48e26a85685e873873aae56952c4a62bc8c0b023e47799e62c779c6ab9372be1860cb465814bc6043b52f33475aca36c5fd690c3604688d396f302678c7181334ff0ff0f75bc9b8c7a3e1d64642e5894bc31c73abeb18669d63dcc799e19eb78e38bf9ee2a6ab9de23222277a6e0ab98677abe2be50c3bd1113566cff1572fe57cbe9ceac89a8c7867a6a5ec33cc74dc3fd6f1ce19e3fd5f0e72beaba260ef1fedb8659ee15f2c47c98955c5fcaf845aae73857c9794e2de23eaf92f31c3ac8f8af9de31297aae15f2b44bd0d0ab9165e9ce6184355f25e7d863c67aae3fc9791f0664e74341ce86a5eaf96a98b4625e30aaf98d069b66b38778e92867f8eb0cd58c3ac63ccd5dd41)
(br 198
(br 160
(k 6 11 0x18b69ccf95f2d2595431d27f87388ca5e25e7bac628619347c9798e16131d6511f0ff595a712f31219e33465ac2354f70488b94bc6585c9aa73a9e18e4bca19894c41653fc778f71cea183fd8b30a97874afe62577)
(br 167
(k 8 15 0x12355c182de9816246695a2463a497b026f46259368c34aab87fa5e30263d8919ad7b9a764c287048f867a326cc36c678d50cb39cd31deab8cd91f2be2be7382b5c15943fc678e71aabb82e5c162543073a866245fcc4abe0fb6ccc7a322bec2a5eb489198f0cb50c978a1aee98898a6a17926e2febb8afb4e7481aa264d339c354cf1b63662f28c93548d570f709939cb28739b563cbca86ac87f8af23e678ab63cc18c309b3427392f02e4d5196738ab11f36c5ecd299e698738c2b4e0cf69c30d1f1a739cc10e95fc33c60c69a3e658bf8b3996768186c08b939d2f57c2ca7b92f0cd23e7f8cf16917273a863265e4528608608ff34231ed78daad2488db9571ee52a3ec48ef15f0c34bc564564cd33c64ced056aca122389b60b91d6978af0a723e6d8ab0cb0eb226608d533d8f46561)
(br 125
(k 6 12 0x1891deb08b3a864bc1deb0b165942ce8f8f70b939c50cb09feb1858474ac67583fc97ad2bb8b496108cac608d584b39693fcc11613a58103fd7750d310c32be3bc39cf71aa3a42867393758559)
(k 9 15 0x19a33a15e445893fc55c0af294ff67cc586994358c294899721fe66ac219e2c250cff1136f43357718b58d6516f16f15f69cb0a2264c585432ae2c24343dc73a86bf839d571431cebf8b7ac2ceab228615733caf8bd95f39c7f8ef5fc0b939d6315726e89857c2e460b7e7382ccc74bc679d62f63bc4348f95f26ca19feb09da0ff2fe778bfabe0779821de889d644d571631112be1ce569fe19a19a778de9fe3dc73aeea1857c64d893fc2867f99a19a57d8b2c60e744c7f8afb165c8c78ab8e757c7a5ad605611770ef18158caf9677e45ca6a04d56763d112ae1dea98888a1aae22277aee1fe445894c455c4083dd2326408d16aab8ad33c0ab2f456a222ee919de1774444458f3fc33c50d7730a2ae989ce308bb8f70f71aa16a294cf1deab8658d539c2f67f852848cc32b4ef0ff4dc2b4989ce888f22221c62a677aae2229b8ab9ee0ad55c2b51139d810eb0cf55c63ce71112fe50cef0e714363cff0a531e7b87f9372ae2be739161de33c919de3ad7717b1de738759350cf3bd371572ee7b8468c7aee7fb260f726c77afa1d63fccd305595e4332b187f9112861d6abb160ef5fcaf88fb262fec4867cbf94e57c73a861861894c4b51530609d6afb16abad234e61439d691c11895a4594c355d811890b50e750d691656057d0bfad257cc4889aae6053d038cbe8979da2d58112f294eb18b2e433c7799a08f2be7388ca6e8984dc8d1de31ed2875866adea1897b1218231d5f3fd61143143674d3830da70c7b265f4e715f31d7f0639deb78a19ee0769d6679231b619e618bd9811935fc4c48b39c62cf755c4d419ec5a329bab216157c3fc39d5f67c1ceaf97d62c57d631ad2a6c08b18b94d463d310a9b261cb5856f0c726e54c7bafe37e50c9b9ce0f748c73aae15739c4d5371eec78305b70eb1deab8e757d595e5a3))))
(br 180
(k 8 14 0x1811e91222e5ad098a8231ea7a5e28253c2e5613544348891f06092ea188995718219aa182b5bd445791112f22225e55f02e4ad5e5432d4312889571611a52f288abe0c323e33c73aae69833cbca2277833c73aae15a254c4873a5e8f8ac9a51b56f4668558c15e51150d4f1611431de979f6be8be861943182354fb02fa609fecf8f2b024c4bbaf23459d089af26042f26a8ad62c1c12f2698ef2b4d28d553c64cbbb26d68bd2fa1772b46eb7a14f3dcab87faee6686897767429eda86fd776755950c02863e95ae0a9ede8dab02c481ba2b58b30a674bbb7a30a30ac998f53c53c5f58b33a668a7b029786954f0a795ade8bb862d5768c64c6dcd2b162eec0856b12a7b6a0afb6a6697d0cd6b45dcc79576f579445650c0ac257c48c57cbe9ce1732ca39c30cb917a33c5a8ce9a2569fea18afaae3bd3d)
(br 192
(k 8 14 0xd6a9eb299d0b95f42ce5c94f6142d45f54f1c4778734d6875b3a8c85950d07facad699d5ec39c674d38b96b4ceace3e58557c9e83fc3b4e71f6afafa2ca47cef3046741322b4acb3a23eb09da1da9e84995924636d650b393231e5f5892c21a15ec595892323bcad17b119594779824d54f1cd37abcaae07faee2fe57cbb98e2f6a395726c16530cff0a7af66791a1f633c15abe8618b131c55d6553c15e6d8c347cd31932fa4f4b294f3bce90ed0779895854f07f95a3343bc5ecff23e26eb79792ee59cc30898ff2b4b50c117d1bac48609bd2a459c6e8db1d68c8ab97d0fa77a9eb2856a6a8887343ad493b4232b0b462c2a78af8548ef5257d0c31191d61d631cff68c68cc79af2ee5f430593057afa679851d6a78cd5952f)
(k 9 14 0x6e8ed19a16f6246255f0fb5dd9d0ff262a085fd855644d5791574f458c5dcc2ab25e4444a1839d5744c44429450ccd5e47daee1da26ed1ab2a4844da32f29aafa1772b433c639461436f4b513d1896f56313717926e39d7b18e37aaba2633a1322a4ceba2758345a304bcb195762da330c3fd411a321a7582bd5710d4451324425e3bca198655c33c888d31de1d6a1af217750d4133468cab8fb565651112b21795643b5576742f2a186e9794458927a1fe21a62d132c6b08d397f14114157d2f34653ca097a674304ed0a79aa868304ff25e7f8c367c33c7fa2658c30486a9e528658e72e5610c70afb3ab08659daacb0a0c498b22653d492f2f28bc99a19a1f432c4bc658c13b428c748c13ec2942949d0fa30a5e8869823354f7956103a54f1f466874aae5e5bd05e54330455d9d0ed19a25453cdd4445e4f09d21d91ba888ec98532c57cc1585595f417a3e93d21a28618275877a5e0f762d61199282584910ef31c2eebcaae668918c11233ac3ac9199a34ec98c198958c39caba26312a78df9415ddd10c4ac644c28d4f17725e6383e9892d43a4888c133a624979d625e0fa374bc9fe44d7b0bbaf21ce898c48dd53d576f41d2da8ab8c16741f6bb8b7af66e86eafa1ba674ab97933559595a5)))))
(k 9 17 0x2ea6349e8a189e975434eb13d13d5943029eb4a26aba8659520872b44a976988c6860b029d97d27631eac93121a5d82b5312a45f4acade6042b2beb4a1d64c45d5596742dca993b1472a64599a0ceb4a60460ab226e5c8ce8ad4c415969416a91b26579810bb1525fa7628666aca2865dc0ad48c66a86ac931026d2364cd298119a9db1abc82c6ba9653340c5a6a4f4af3046a89a96e29266ab213d0ef595a30b762cb38305235e53b5ac292bb848cb75945a4b293d2e41232bca308695ec98bb8991822e4bb05b97950ccd5641670af67523332b28ceab218248d791895a53b3441b62dd690cb1692dc2d2a195a1436c4b49826688c85edbf585811b3119604718cd524232c0873b4aac838c658db6044645b8cda866688cab22a58d1a508c8c136a6e85ddb55f58115239a312de97d5bcc6a6a1a5374c48d2afa6f42dc77868d893043751960415ac88c98dd6c41824c4b769438c4bccb604634c099e36ca904ec8364c2fabba86b78778bb99b50ccd5954f)))))))))
(br 141
(br 156
(br 161
(k 9 16 0xb283b5592dc3b4c38928679da75aee17763463c5e5a715f06691158c3acc7abe5bda75f43ac6358f0eb31e5ed115dccf53c2f4658cd0d792e5cceb2f2bb8a98dd5fc2a45ea9e678bb95335433c9315909299e38d7727c2bcb78b78c68f553c282b999e61c2c65a52513261c32d4f6bd772dc2fec59451995644cd630f561c3347a8cd95e58d67061d533d54f36cf7177052aee3345bcb332c10e29cbb9962dcc105a8813b45485f5af10629eaf97a2b25845396514f11158c5dd652c24b86585992ed785e8c31965dc674a71795955f334eb0bb975182658468ed0be942594cd0ed16514266aee17d0bb96563d2525c53d5f2f4eb0bd14f25cf733c15e2ee5eb1e2eeb282ca5e9795dcc10851772d417ab3982659d217a0a96f47bafa1eeb28b49822ce5a45fcb3acaa28598a9334335613742f4669650beac619aaf8c7af256430d6569c5e431ea7925305671632ce2feb2866af25045056f0a91eaa79ee6d9fe2ee31eb19590ac98f2e654c5d46357957c146bbafa2f2b29d602ad9d3b4bd17718d57c5d5873d4b298617a6799a2e650457860af2748bb85798f5142dcc78b79862eeaf9d618f4cd5934c31eb19611616345f569061ace15eb4a8a1fe1d663541594dd15f18f3fc504b9ac62ea30d591670ed63d450c496961c635791892f258cac9da7a859cc31635056536d07)
(br 175
(br 174
(k 7 13 0x1730dd07197a314eb1aac58d59a153c2dc374ff6742f488bca3158b39a5fcbc86d9fe58c5e4d58758c12fd4f2e469c8397907596630c6d9fe05ba7e759070759a654cb999e1da60cff14137419e9f9c6bb96317d30e6354f334316c686954f2ce62dab2e639a1d2735736841b64e8c198b3a230cc10c1284628bf8ed1c666b3a33a1d66757366559)
(k 9 16 0x2f4c19772c633230c19676aee10730c1864cd9d5dcbd56452c3fc6642f59d56452d813b4cd0d79613226d5810604a93ac2ee549c61b6334644e32f51153c17a83883ad25f44cce6b021ad605790e0b166446ead27585c8889731c6674cd5e45e5815dc181375690bd584bc82059d504ff19d2662d4b58334bba0e18e7faf27a85c8d5967584be8a10585ab2f4af18f0d6af2bb8608cd59ccb0ed38daf16735e6e8719692f4d08d6aee2ee5a5c118f3e58102dcc71b35dd790cd1b67f9eaa78386e698b0f51dac8b321a53fac88684e30c720e5dce91dae687195a20e644c59673d4bd0ff0608569225e9da3ed9d5658d0b498f53c0ed36d4f1d234a2bcb19c6c085f4e90ed32c6d8678e92f4ff02e474b4a1823a469b3a34a674e32f559048ab2634c08bc9816b47199a1da6742456902b6668b56b5075e45a58d3d5250db0619961526d9fe14e3d4eb0c3075ae61daad8ad9c63325a59d0e35e4f531c56cb39910c341cbc831ceb3fccd0569d20ed33c6d8c72f438d5b2ce644ce97a7a82dc734ce97a7a99a0adb9a5e9d60638db3fcad18a2f26687195234c629ea1522b4629862ceda99d2f2734c7334ed0e69525f4ce86299a1a7335793ad990f519a7cb02063b9a719071331ea7f8504eb0cf26629c618699c66681f4911122a4cd2f4c09da05b9fe6686699f38c758d33d59d0e3266b38998c089299e18e618c19967f9d2bb8e68668e35e4604bc9fe2f2838754bb9dac897358c66419b186e6b32bf9612e61336659d1730bd675d55657502b55b3a42b6c09ba34e1a763466b1675859cc5856ccd5e4c6b023167f9ea0cf2fa444e31ea17a0c599ace9792b631ab996e444be9d60c71662f4e9141374ff5dc5e434e66b325cc61d8b58d65))
(br 189
(k 9 14 0xeb0c30dd133159574d35bc32c9f5dc1833accb1a6c7863d792b22ee5655d33c16ead85f85fab675876ade2ee604b298e61d5b163234e915b56c758ed5fc0b756d5d5dc1d2bbad61d23b56f33c51430c5fab61456045dd5d304282b18bb95d31216e2a56556cc7374ff0ff0bb8574c13fccb3b41f6514c761c59463ad616519d2bd45574ff3746a8e30a2986574d359c0b718e1d6698a099ebb8658ed0ed33c5dceb1ba7fab62e60dd5dc5fcce97331675ba2ae8598d30658ff5dc638cf0b298eb59d20cb494ae9d638d5943c5d41e6638dd1d6b085dcb70dd33aa0868c7ab5a5a9790cf1795d4ed56c2d6b38fb06eace798ed1d21da5e4eb1770c159ccb0bbac667a8a978ad85eaee19d5dd650bb85945ad85604dd17ab08bb99d2ca56cc73fc6347f87f81a657a7a7985b9c6b58b38c73ec5d434d8d3b5590564bb98e718d50c5aee699ea9f83427f8ed32c79830d773ac6282ee7f8bb94525c539821e65dc7d95e0c530ceb3742babb96b38c09f5dd0f34c3ac575c11a16bc336798e32bc25d8b0c7b16698c08be98a5e4a733c172605ad1112d6d292f2ee275810cf63d7d12f060b02b59771595f5850b39da2d2d68b1afa5e5450bb97a13a5098f0af0f930a5ad813ec34c5096b3d463cb5af21c634d676342b27f8615115dd5d2dc564528254584bd634bb9ad17735aa28c68c69a5584d08dfb226d57d05ace9634bb861977375856040eb3b57d1595751114517716ec68c68dd6142dca12f2314f531d4f)
(br 196
(k 9 19 0xc0854d812ea4fc17abaa5e0dd302bb97541cbcab620e2ea5e5535bc5dd6915359460c4fd7f0659da2dc2b687a225f5775741d6b797f0e34bc1814bcc70a59c641c69aee0eb4bcb756c61cb39792d25945b86ead67b9ea1d62f23755b0c3aa65e438d6b43c3ac3ad53030d8754cdd41c1c6ad8dd59c41cad97531aa094b1bd20e0b741cb9575130674d59babb9872fe2fe306bb8505850b343d7730e5fd5d3740c73757733c3026e9e63d43026782dd7732ced56c2f47683b4c599eae8db03eaba6eade1ba5756b0cb0c295d3755b59c62c18734e599673755b5942ca2a4b39ba14e6da967f8628bc97541c678ff1750c3b7ac885b9662b6614c51750ff3b56714162cbd0f716556ca994137431c7bafa30eaeac616f05caceb497a14a5a4dd09d3d479463d791791a67ab1a1676d5810b49676347358535a3b52509d06e8ed1672f58f0bd152615116f463ca50634f96d4e6b02be836ccf0dd3fc3b4cb0cf17e7b87b95e1725b82ee758dd1f47342dd7930a5c8614b931d115754f)
(br 105
(k 9 14 0xbb8bd17731c6043d45a54f2dc3545746a98e59559029cb72bace871b16bb99b322b598131e5cc5658b0a716a2c276aee53ccf4fc63c2b23ad8f54cc39730eb2eead93f41c60420ead8132c090e5655363c64454d732d6c39412f25743f9d63b41dc5a85aaf22b65d4ed33c21c2cc479d6a982bce91535e4ad95611e61aee1776acbca9e878b28f516b2d22a663cb59676345ac67af22d632c6058f17a3d5852baa78ae85b9d63d45a42b45e99e1692d67a98e5754f5dc5dca995b1133165c85dceb604226ae8b99d62e676aba1dace8ce85aab6b2aee2cac099a31a32c54cb5b02a78b996b16915d5cd7716b1735dd790ad1673b4b4b1e2ee59c15eb3b1e18d59d6b60456c604c39795acc786186e9b6b3acaa2a1e31e5943345e85057733c61ab602dec5aca6db36342bbaba1b659c5ccbcb1e31e758f50eb1eabbaa683b820f55dc678468ed0e316e6e85b97a5f58105e96e5dc5f4af63c1e64e8bd05797abb8ed1810cdb025dcaf53c2c2e799b29e6041c6bbb16302ad8c0ae6758bb82dd770ed17ab5ab2594f54fc2b29f85954561c61cc7ab60dd5ad4f05a95e604564b7062ccf5ad4515d17a5c94f05e8c13ac9f0ed0e9514a78b92ac53cc35dd0f05e95d5dcc398f06e99e63d5b41da5)
(k 9 16 0x11118e63d7d2f21111ea638b76141b65b8b98a73ac3d4674ae9655645754f31d3f0f30c7ab612ea99d60b73ac6eaca1e63ad7d4bc06e8c761c4b9b614e75aa61653ad5b183226ae94f43c3020feba8ac99ea9867ac60899b63d461aa6c386d843ceb54c3b4cf63c36d3f41c1411dac783b58f60d632b619e14561c5955b374ff01daacb1eb583ac24cdd1aac7ab68786bc7f90f3ac2cc7583b5af58c7999e10f0c32c2574b29fead96b382b98ff2ccd7ab62ba4cd9d3222cac5a8a6e8579c628a28aae863cf7564ad9aabb85e8b283756561c594b4aee19e35573514b08264ba97a16a718d51ba0bd5dced0769c6c0ab6978c18ff0dd1d6bb86e9ea1da17a2d4e30ed36c6aab29f83044eb1a1422c6c5830261cc75dc5ad2f38c504db2f42f41425eb0a18b5dd8d2f26a82c6c58db2f471afa17a564beaba18d254604a90a95f4604b097a12aae9da2d25746047d15d0fabb8a107d142be8c08c0ad67d9baa78b096906ead61ba69ccf61431c31d9b186be95d05b8c098e5c8a795e2fe5ccc19d61d67aa7e1632ca75875b022ca898de97d302a78f54bc4fc8995b0c0ad6a7a1e0ed58cae9590c356d07315a5))))))
(br 162
(br 161
(k 9 17 0x1a232425cbb057b9669aee029dcb34cb9aee75855d8f29e2ced39b631e15ebb82b2bb8c93ed651912da0eb25c10a6d8770773ad650eb32da70b69c60af5f4c7857b26325650cd1d6508a58eb0eb25ccb5dd4f06697963c6c4bcaee1dc549865e45d4325770f92eebc96aa5824ca734c344db0c319a6e8609d21822d45d4a91761715d4cd3b43b4ba861afa0a9177334c314e1af5d46bdb12d43a54f25c0a9694668b51dabb81dced19ac79a619ab99d6ab99e29e33655c2a6334dd5fc1f2d28cd14f10a6eaee1f2116ac9aa6786786e95353c930eb19b2fe16a3ed7733c9f034573066b7e578b995719613d6947d95e335af1b331634ac898753d772dc3345798309f0b4b06a59530af13371d9b2ca266b9afe19a2e6bc8cda96ab85a49f09f15766d7f61c54cbe85c9a519ab2a9e6d9ee1ba0950ad1ba2ee609a26a96e34e2ca54cc787bafe6e85c5573042aed0b0e19b16d63d4f2ca9f8a9b261eeb49b60ed55ca78a733d1f0cf876b1e58c2a55733c16a6a8d11d631e1ea8f83a499956579a60bb27c2b2294bb2bc538698749761753b4cd0669da54a3e6185ccac9573b45e4f70769767499ebb8ac9630c109f19ec78618a713e33ccd55c176cface2f2b2813ecface2f2c796330ed39b623e33c3b58f0cf1da30e6d8d79d6c982e6c89930ed5dd1f0eb63c2ee7699e61ccd54d070b30ba95252ccf059996648c30cb3a468822c5dca917752ccf0971672ca5b9ba1da5dc3456732c08e92e4a99e10e659d20ee41cdb30434452cc119b0c1196bb96717f29ebe9653743742157733cf70c9040aee65816ebb99236c53ccb214594564b496529e648619b61926792e33a63c10a7daca0fb1da42ae6608a7833d630cf5cc65aee182b2952758bb8bb8a733c5dcb316e2ee304ba99627e41cbb9ea3dc5f4b69672ee0d12b4344c116729ed8ae2156b29ba27e2b2bf8b1aee0a71dd650cb53ceb334ff)
(br 140
(br 110
(k 9 15 0xeb16936d3f04e97e3345d9ee19e5dc5ac67aae0f95fc36caf0cd33cf716d2d6575470604bf15d2bc1525799ea385ad572d21773ad5d4fcbf5ad5719e61cd7a6654cb59410cd3457f1af2d2c78c78ae95e33d773dc5a4b582bc6dae6ae96516b524ff6746b0a39f50c3715813326442ee30cc719ebe851d691470af0a95043dd775fc5dd7357463cbbaae1ee2dc524ab8f733c574a48d11525786793f2ed6b1575959d0668cf2dc1b69f97619e51caf0c90af334334cf1767bb163e81b153cdb31c60436cc72bc5ac2ee2d67a96e71a7e066a66344664ceaba1af604dc9b15acaf0cd1762bcf53dc5ccb58b9afa1a22eeae8c699d5acaf0bf63c322548c1594704ae965186c09feb38578cd18e07589b1fcb3b1e28e09911ab3ad61e6bb95e7b862c57a8e63ccf17d0d7b32b5993165604382b98ae87bad6b395b5dc56c15eb5ace645471670c0aceb594163c2345186db2259cb4b0e7f8b38bbad228eae8b6a822d2c78718cf5ad3f2cc5ecb28c096553c2c57d16550431c0c736cd3176c39ea294668594bb9822fa4e84a9b66181a2b496766c30c5b59b33431a6755d5041e414653952b28575651a7336c098234e59c19a5fb0ec7832ccd15e099304c35dcff0b497d66c5f4cd95d2c430457aca2e6a08604cd54c6642055d0b7345773dd1f)
(br 117
(k 8 12 0x468b51792a429c63d753342ea66979182618234af0da33a0da6088d2a45a86bd9b19d5dccd5743245a814e3688d2a4c11a717d0c95759b0bcb4eb28b68c0abaa98d88678c916e60aee638574c696d2f25f4c718266a9e15d5dc2babbac6192ae8bc99a2eec0afe12e08f5dccd63d5305dccd54d870678bcaa666854ccd61c5e5810bb99a3325a8798cf3055d55c2ca7995319a0cd54c334c133c2e4214cd18f304db53cf705b4b48c08d9ae6aeaee5645dcb9b1e5b86d8ad99a18e19a3259d575830c916a0a35dcc119d1415d4cd33d3f15d15229e6d8af09932c0c35d55b2c62fa63d4f1731065d5773343345dca799615933461d6d2bab99652d45f4604baab6564b286bd810fb5cc3ed7f5745759d324ff)
(k 9 15 0x13e3542d42ae4b99e29e6382159309530457a3e10a19ea585a95b16642859ace638b6952304ff0ae97e3162d4ae8a9182678ae98eab8a78f75242ea634b495a3dc16a42aba08d0da08d5e499574569822ba54a3e68817455c6d14f2922bcad33cb385c8bc87cb16ab8274f92bc7aa8e0c12a420468b26c9b3a31eba8c9ada5484b854aeee4864c9b06092a5c949192c095a192be8608d297219d26cc91862bd5d09735a5745dcc68aeab2136bc98235a182ae97d56c305692751f34cf302e51f17631d9314a0cf1653fd9328e0d164d1f30447c9986b4952baa78d11ea28e6aad22da33cf916d0c3a8e60cad2ba3053f0f90c899b59cb99752ba5641ea5b98d5ad3f33453c5f453c5e46758159c2bd630ceace29d75334122668b91323056d3e40a795a3798215a244ae9a2b49ee6d82ea5496a634be95d0d7b1e33a354ba98f5dc34d6b33431c488639461225b85b4c72ba5482fd6d2d42145f89f33431caf0ce99a1c4334d533d470574c709318e33ac099a302334ae95ea38639b60b51a2b688d0af574b70c58d355c5fc5758b51c55c3359d5dc34c578bb99ac799e9f85c82ba2dcaf196688c7192bb8b694a19d27ccd0b50cb345693dce3)))
(br 105
(br 210
(br 163
(k 8 13 0x18b322316b68ae89d19a3245b4d50853459d03c9aa33a66af21921f229c3acfb3043e4dd19a0d7af2ce847b1e33a5b58b2bc9304f8608b533d7906094e3459d15d33e608cd5e45e4d10c12d44797e15d093264688b52fc2d69f96e16a23ccf62c3163445a9791ac478359aa57aae33e63ca78cf97e1f2479960d12146687693a2d46a8548b917b3169f8598f92bc2f2579aa8382f24288f1aabb98e18e62cad93e2f2a79ea19e1e6bb97d0609dab68bb866867992156234c118b354f326c362bb88d13e354f50d51b65c84299d1ba29e574d52bd1f)
(br 143
(k 8 11 0xaf15d2ac1b44e93e29e5799e2acdd0369d2618ad8d516e7a836a25ccf26c7a8609573225b4ad9867684b8770549ba19a7699e1864f8bb956cd862c60aae19e31cc98a734ea782acf50c11dc668b961c66d7336c15b136b69dac781dab6aee2eec3864da731e0eec386088334225d7756c15e56d775cc64c334c9b0e19a3b4204a715e324beaee19a304274b918610a5796ea78648578c9274688578468e65a82746e8e25486a97233420c25c9b19a2e4c155cf3)
(k 9 14 0x5dc8f5f4c597b3361dabbaba1723b4668a95ac2546088f152334c308f29c1aa3596a0ae92a234c108d2e429cd50c12d579074aca2bc1561dd65302bb85ba921aa3161da479820da354768dd3a55719b19b5ecc9866d571af6056b04fb36c38b297d2d633635eb58b5ab6292c9af2d3856d7d13317d56cf30608d555ccf06eb623046a96e2ac3d4c0ad6bb98ea78b58bf0172df84a99e748f55accf833ce956d77015e5b9ba33c6dad6c785782bcf50af3a56b0bf19f5acdb08f316c78574e916a67aae83869d650ceafa36666d87067b36c5aae316c78a0ab631e34e6dae619e1ba65832cb755c33caf0cf27c266579561ba61aee13a18215e4e8b93a46686683a468b3a53caf05396e14e67b1630cdd1771527185e55731e2eeb99dab5a1e0f538c4785edb3674674770f52ca5982bd9d2ac53ca08b515731e1c6bb91e2cc504e90bd95e15e15eac9812e6bb9a73ec23c669da678c79651335dca08b28bd98e17eb98639722ae579770ed33ce90438775dc2e4c70bf61cfb0ce8cf5dcc78bbb0e2caad91e7985c57331e2e25958719b3165cd5736c5243355710f0c5a0e5c8878f92fcdb0db0853d44998e1f2266798839265783a50f19d1c127a748c09732e466a0e21ebb87694e55847871b8e14ed38578b2b3a6042d4b2ae6bb829c5988f5dccd18b0a767474aae678bb88eb5e31a63d4f0429af38c7cb161ea594a496614e10a6889d0f3334344f5674b75ad3f)))
(br 224
(br 143
(k 8 15 0x17718618213615b30cc12b415a4d96a0b29775e55d2e436c9d0c316abe8ab8cf2ce2fa59d470815dcaf3a42c428ec99823265a97d62d67634469933025b456972046aba5b4b92fa5482a49b06d172d993a2fa2dc5498628e0daae8dd1932d25dc9d06d15d2749709d1bac08ae9525784b8205770ad2dcb50b730c5dc5dd79344cd3cc30c16e66ab65b46046686da9634267d9959c7246655d0c133473581326bb8bb85494b5e45dcd08bcb26ae9911775b454d730c712ead936768b8855aee18653cc59775942fa30c2a56513e568d510a264bbb360af5c42fa64d670cd55cc0aee1bab28b88b8ace16ab2a7e2f24fcc382bd9359c971815a4f30bcaae2fab696914f64c64c344af296b3a8e16614e64cdd066af219a688c341c6057754cf5)
(br 135
(k 8 12 0xed56c5e55733c1a2b8b36316beaae34e60466d5761c5f4b2ae60af66c66d6559c1261aa2646895eb38b3aca1325e55763cdb06f2821961d66e84e95d2e4374af2dc3a49f08131e5586e9863b5770dd18d2f2669930db6045958f0b89652f25d84c8b96042e55d3a431e3782a48126455c3a447b0e2ae61ca724c214604c99326d9d618e59c5ccb38b3ab65dd813b55306095633c2ec2dca919a0e95f4b498d2742ca6eb027c82bc990e91aa4e8c11a230c574b90b91a2669b638c5e469d813b56b)
(br 131
(k 8 13 0x6084e9aa14e2146899a09329255cb28a395e358668c795e0af5acc3965264264c31a2b39ba0ad28242b0259c5056b3225e4be93a3e4bf21457b025e46043caca0b127456afa4c85d98130c2ec15ac990a5a8604ab1b65f4608c30b395e4c84e9722d55d3a42faa382bd472dc5cc63c851d22e4374990b2953264c1165334db18675855d6b16b59c605472ee0d10c9b5e60451c61b3eb5ace55c30c59ca396ebb95e32660419ab58d11326d82645aace594b74fcf5)
(k 9 15 0x2ee66cbe9af57423424cb52ee37e53af25ac3e454b1e1c616a668ad23c2b4e903cec5aca5e43a549193302c7b4e31a23ad886696b2bc5e5930af605770cd0e219a2e48f0cd3046a87195a18274aae0619e654d5b0975dc2b4428b51722a4cf04c9813b44e85a89d3a4eb05b97d2ce2b5650bea96ab8cb304c753c2ae1067585a9ea4f860856b021d67aa9e35e53c3a4dd0a959c5995e060ad21c52655b6042dca90b4b0257862d7d15b605570c115e30265862d7d55cceaba5f8b594f2ba0a73046e8ad0e92bc2bcb96042d45f55d55ccf51c61c798748a388d3044c89717615e132c09652a4f91c61a736c57857a8eb38204344933cccd04289d3acaba8e5dcb5b16316668ab9812e40e35dd652cc344594b307cad65a4bbb167a8568b5aae51caf0ad9e61db366c3ad61a22d27a8ce9a30e35ad652aebb8578f551c8f0e31993027a8579e669c62d471a75946043cd912e6bbace5b84e85785c8b513ac38bbae62ee674b9860acac6aba2ba525930970b39823746cc972743747904c9ba2c4568dac0859433ab2b0e33ac68c398d5cd5d09d1622ce608b913238c5b8bb9dac08578b8a925cc2d4688b93d59321461c5ccb6b262ae5ccceaee2e66745ccabaeeae85c4f564423ab59470e35dc7a87a9773b5810851ba15a7a8e3594a931c2da2dcc89522ee5d8bb98b5743047c8fb1dac08c08579521525c9c61362bc5ccb331e525930c114163c55c8f1663b4cd33d3f))))
(br 217
(br 143
(k 8 15 0x54cae8575772a62e4ab0b936c574cf1532b65dcc30c71732ae67826ccf16ebb8a99862e654cdb3b45045f4c30c3264274bb9da6e817533d9354c25c2bc25d9315d5f4ba99ebb85796e51cfb0a715d33c61d795745748506092ac089d2da5c83b83a97d29c504b72a42dabb8ac8c9936a38c98b956c2dcbeaae4b8594b6b26604549222b625cc38ae854afa2fac08b755cc302faae8a953c649595dc0b55cc634ceb5eae8bcb02186574a955c53c5b55d2f2a395e19e0b533c671572bc2d4b70c31dc30c7692e16e5e4322bc92e6899a798bb85c825cb95dc25c8d0991dc2cabb91e172374a73cc157234a7aee302a38d52dc2ad5315b0ad952bb98b30e53ca595330c186ab9591575945c54f10754c4fd7336cf5)
(k 9 14 0x18b07591e30da30cd5ac3a4ed17335e35e478649d20953258b5742a423c635813345d87cc5ab5e5cd5d0b514e3b54b5e417d525a731e1b1322322c987d8e932257acabb8644beb1617d574a5af231a056982a5af2644e955c4b982798ed5e45e4e30768f55e59314933664ccf16530579193644e90c31652dc578bb94933cfb31c3cc6d8b28548cd55ccf2fd4f05395e2f2a78578ea0f553c579c62ae33438c669261692c449b0215d1f2ab85888d37ec085a99a7997e0ce8d7926ab8cb2fc47823ccb53c5796e1af5745e58f07c8cd15e33abdaf215eb687db22c085e4ed1792d45388f55ccf51c2fc38c674c724c5745ec970af51c5755708f334ed12e5745746fd811d43ed930752a4c73cc55862d872ae0f962ca718e6d8a48504a72662d2688b49735759d1911ea55cce9492e62e65a58f6bc2b25b4b9302574b4b165b85cd5d0eb0eb23ca70e32d4768e90ed2cc2dab298b177165644af2925ccfb33d3f19d1bf5ac21c61aae61c37eb495ebc82bd796bd4733e0bb55cc3ad62ee644c5a8e54cf523c15b674f519d07ab3ac0a8e16ec583d5472cd3f05e4eb2d2a395363c132c7855d9d07c97e3357954cb5855d7967c3165ca7e6d855d4717730cb586184095a1b64e97215a099604bf54ce90b59d267a0e1f236c604ed0ad33c0cb5dcb709330c2f25c8a936c5918715b5dc718a99da2f22a6c398b36c8f021d8754c3b5771752a61da67ab65985ac2ecaeaae53cdb0b95dc574524ab0c090a574930c99570eec3847aee5daa62e63b4cf3a50f))
(k 9 16 0xaca7e51c8f8b8a9e2ee5f40ad5c59153ca90d11a32a4152bea9e12e76aae33ab5856cb298e15ea38b294931e6789faee16b16e9face31e5dc3442bd6b2f2a38cf41c31abc94953c51c678b484696e31a5c825d4726c59ca795e79a3ec98c68839476b4685490ac98f0dd27ab58b3aee2d663cbb9dad79696d43a4c69ad644474c6af237e51c55d9b31e36ab588e8ad5e42ceda8a92f276b8a1675ac5dd332f2ceb0217e1d21c6ce8ce8af51ccf2ce0c33a467a0e3425254f05cb166fc675472ee8faba1670ce91e5e56b67cd38abaa65dc3742dceb63c1815ac5ad930e31671f64f8c9b4ecd8bc96754d4f038d4f2a453d932ba2bcabaee638bc99f17953c0db5945e54953c59b4e1da12e55d4f63c2f223cceaaebb8478b32f28399e0cf5ac1c6b595d55c33ca92ba30cdd1532ee5ac4cd8f3343e4c11a2ce8d3826d8f54c63d870ed5dc2a63e5812baabaf22ee06da0ec7aa659833431ec39ba5dc1866ead67c8c09dab3a1e16e55c2ce1f667bc62ad7718f2ee34eb39e633a59cc59b616534e6758705b9ea7c82ceccb72bb8b99655056b4fc61ccf9a71871961f26059f0cb664c5b72196d5865b3a17e2a462c930658b52fc5b8cf3358f0d118119ebc8c3aba1da4785f4f92ee66d8b55c62c3349fa0e33e6394f3d41f22e5810d5ace336b58b5b166686759b316ae95ea38cd867aa65dc30ca997130435426cc10893343043424099a061b42668cd98254af2798548264af1c4dd0cd0b95e4db0b89da59828ecd99a5f4c99a719d2cacc83b599176a981863b599334c9aee1da19d5dd7d17766c5f46daca13ea38cd977326a99521c52d46d43cdc52a5713d43b43167999a2e58f47d6d))))
(br 189
(br 84
(k 9 18 0xa094f13f5ac14e1f4f514aa38b598614925c6499e1c6324528ab19b15e6786795a2662e26890a1a256856a82574b30ae90a5049316b266344a08a0abace8a095d28cff08fada59c718498e35f43365dcb59fec09652642bcb584da8e2ee4742ad650ab132a09fe13f594b199e282529f66e83e8368855b48e8f515d3245c855cd119e569e62b658cb384d8ad8b318359c519fe58d1f1791712b6e285b95a7a8838cd9bac0861aae12619b2eea79ea71864d1f2e655d753b433c5b4a518629223e568b690a57427ea49c6798b69f21c60bba7e51ce331c659ea0ad2ea6784f9ea30c33cc93b4b50694d09da0853b5710f311f6855d3443ec8388394223e302509791b41570da76857aba8f9e66782fc9791f3cc2bcc720e34a1a547cceb4228e5dc16657ad653d8108fa9eb885acbbb82694be8d0b3a302b8aba14e575653fcdd30430c5e4ab98133aa38bf0bc9fe4bca385e56d53ca087faba658594be99d61c618ab9da51c594fb17f1feae8ae8ed53cc905dd3f2dc30eb68ceaba1f6a7a8e2da5745757315d5245758133a2ee61d653fc55cb69630fb282b2a5e6e8324ae90a173214ed13d0d2abab68468a39575b5791a1142769822da64d75064aba5e59d33ceb)
(br 174
(k 9 15 0x1c63ac18e32cc13b45045acc137447d770b530c142608e33266785acc10af182678d16743fc6887f9962c4678b90b91da5a85c83c864dad34ab496a6a851c7f9ba33ceb0b313e28e5dccf07d8b933c2ae689672fc599e60cb3fc5fc758c341c1b48399e76851c8f9e66a8558579e630c5945dda13fc3dc7fad66e9824683ccdd1961fe1812154732433a648d08f21771863c9ba0ab214758d55a4c71690589666e86a98e142354cb0429421731562c479354cf1692e433c599a27b8324f319620e2da51cf31ee6a8ed1d611f3cc75ad25a8e0b4a62d7116530661d79326674c08ab98723e675a11770af3266054730e53c6751f5a43fcc18ceaee0f35dd5719d5adaf1575cc1940b33fd5b3166eafa6093633a0bbb3a578c39fe0c3264c737476851ceb33a2cad098115ebb941374674b11723b42ee4d8ff11f31c2ee6e95e6890a27a0e21864c9ba2c45c87f8af1d6ce8ed27447c15e4a94f19e2ee4f8838cf29e458a390711f33abb8b194f33c850b59362bcbb983274f73540a49e6429a207d16926cf735433ced1d65a835e5a48d47c47d9d2e609b2c42c4af0b13fc2bd770ff30c675653745cc2e47fa3e7687699e0ce91f26cb991d1727b9aa1873fca394f0bf55ceb304b7)
(br 75
(k 9 17 0x14a3b4618f331c182d28608ff64cd10f338c2f21c65098e18e7d99e1ba344f70b90dd284eb0cf149344b50ab0eb3243ccd106490a32ced07599232c3fcc73a408b3cc7c96a28e7d8558f33dcd51070e93fcc30dd0d5186688a513a196344ed0bc93a374951f26087581ba7a9fe6388f86495e79b2610a3a4324eb0f33dc474c10a10da768bb857a8e53d9333c5641ee68b461fe3cc354ab4cc25eb19da2c6a0875a9e26631c758a78529866e94116d29e768f21da504a793a1a21633dcd52443cc2ac6a9d2186658748eb324324ed1f21e66896ae48618c11473ec5dd4f1d618618ebc9d20da76b024d83d4d119e1e6638dd11f1a232c679da1674fce31f60e32442d56953c33c6a95e2ee51ceb06e86e8e32654f2661ba7d9791da1f6ceb0223eb188fab61e6ab84c9d62e22c6c696ad18bb9da5f4998be96d1af31e62d7153c1750f55b5772c660c55d7168c4fd3303b4855c468a9ec8847d6d2b6a0b923263027698202bcd138c7590a13213d33a3e90a6482caa493231e5c4bb965214dd0c90993749d0fb1592c653cb49ee07d3dcbc8f26a8475c509e9c64c83e87bada6a96a1aa15e55c4c9ba6085c5c51a20cb664689321a2609dad296e17f304564305652d2ec83dda71a7304d50c10b5354304304d519e38d7955c344608bcaaece859c6a85a4d1304f305b9f66e8cb0b533c28e679c629e75b2618217112a6099133a59cdd6048d)
(br 66
(k 9 19 0xdd0dd304678679c618e38c38caf1826882bc264bf3745c85a8b93542e46a99e16a68853ccb0cb3b428e598af37432c839a22b23442cd6529e7b982468648b58fb264528c916a3d422ced2d2344ff31c3fc7997e1fe3747c9961aa1aa6382ccd10bf3545946a98e28e5dccb664f70fb2ca3a40fa284d51a27b8ed33c31c32cb51721e65f85c99e16a18e7d8ac9da53cc93ac2d42742cc509ba13a3748b050a0e7688a165374748ed2f22846d09d0993749507b9e623e769a211a274f93049b1471922e25dcb29ba1ba7a85c8cf3cc5c4689da2ee23e7d9aa13d3246882c9da27e6a8c69f25a8cc8cc899a0e3e4d50ceaee7185b5992ca6e87c8b51723245acb29ba3c9ee1da16d3b45ccdd0dd2bcd11f2608ec8ed0ed3246e8768b49713244bcdd714ce8bc9712ca609d65b8a38a796e2ca1e617e1ee26cb3264c119229e75851c9b2ee6386485ad1d264bb9652dc7c9ba1d61d6a799629e18e53c6756b1f26e97933c29e29ed79ee0fb60cb5ace33cbb8678c918ea39c619e29453cb29ba33a5e4c11f274831c6d14f2eeb89dac08bb8dd1c633c6883b4678eb1e638d9b1653ec1fe33c7d9ba5598e14e51c838838cf0ab19633d473040ab5dd0717305cd333a45aca09663d4769567f84fcab1fe7d98e12f20c7d9d64d80b99e6539072d4a399e18241c6799638c3747195e19e53ceb23431c6084186397323e798b38c73ec578468b99da609a23543445dca38c09695acb896531cdd0d7a7e13f6bc7d98e718eb2dd93)
(k 8 12 0x1827d94f0da1ee147304fb29e18e27430cc168cdd07907d53c6e9961a337411abc982678e287b8c7122ce9c614f08a36a5e46d304ed12f18e2aeb5863b4e2d6838c8a8e2662ac7d9915dce902dcc317e6e85b89d3245dced23ea38bb95e1e63ac6594e14ebc8d12fc618cb55c30c5e4cb41c23e798eb2dcc103acc132c7482ee5791f3ccd51a205b9aa9f9c65a83a49d07fab641cc337468c759e61ba41ce90b73b4c10ff0b73ac7c99638d810d52ce37453879a3e1ba3ac59c5787594e659fe15683823e688eb1c63246a96a304b764c73)))))
(br 182
(br 84
(br 110
(k 8 16 0x34a66cbeb421f22dd810cb17ec88978c9a8254cc70979533b466d330c998159c66d1f53c18e7f8db11f17e79b0e18e3261fed39a12ccc58bfa3ea086394f25e16521c349fe2bcfb2b410a1f2c38f319e538684c73ec2ca66cdb1e6214af0af3e42152f3426043cd495ac59c2ceb298e7d8fa15b6446599b2a69984488511a2eec88c9aa666ca4864557684d1147067b42bb953574326ad95315b67c36d870c9987704e4abaa0b3a14f16633aaeb4e14750438d572cecd9711915f4334684c71c13426785fd7330ea0ad619d23e53d4163c63c43cc995764433ec88d599164d8154c63c53d9315367467567068b3aab8a48a790ad29874bc33c20ecea8253cc38fb3e5c51730b58ab0cb1dac799f66473476b7233eb8aee17f16b63cb99fe1da8f88f9b91676854f2ae332326c0aa61d623e79aee1da2ac59cff51d9b07994e1e6688ed1a53424c88f9f69785394f0ab3ec26c99594c1)
(k 9 18 0x27e5dcad8c3867a9e4fd4913f2ee33d570a504294a2644f89331c53c9f96e18e15a499474fc4fd752b64f8ba9862825d4a533421eab8a3829c5d31c674ab9655dc5e4a0aea6699e14a0cf2eaad85257531e9f8baaee6696a18151c498b71575d4429727185e55715724cc10b519e7c86881b45f45b95a7198e25e65831c4bc4993e7199a7a82cc14f28227c7d14129da133c282569754fc8399a15a16e31cf30cd5d4b906d107186684cd0b330e64ca795a1872b53f3d41e6669f215a4cc68832c4794a4c8c3304db063cab99e5a85a99619e2cc18e999423ec55c6e54708b18628e7d99e468186ab99e51c838a70cf31c6d3041b4469ea0b75042dd331862826845dca9a6619b6855d174528c7933186322bc897b0e30ebb9415d455ca982ba498aeaaece8d09420b9504979662e86859d16e30c4971420e51cbbaf2126c3867aba53c126c39774cc53c5f94e6099a758cd8cc9710db3d5bd0f5684b98688cf63c4bc7d9c10758ff0db33ca163c04730d071420a15e4db55c106798c79a12fe64ccd99e336638ab850869334a98a51866da3e604c11320f5684bc88f871ddd2aecd8bbb921eada8cdb9a16766c55ccf31edc8cd9535cd995d408541c5ccab8a130428459c852ae87854cc11868f9b60cdace54c59d5b2b44987a99b21414a2d8ab47cb98b38979535e4d0aae6381663a83aa3e6088f89219b1424bd8119b6845d33430e644cdaae1663d5730b30c73d4853441a4b9841d7318164454d8f2f2428d394f0b763c36d4728456c56ccdb1e5cc604c8aa62a664cd0afe8f8978b598654ccd98f55ccf714ed))
(br 91
(k 9 17 0x1f26a8ab8af344973020b191f3dc7d9aa1aa718f52ec344ed0619ba0653742ee5991aae876861aba6d80a126d5d15e244f7354234f918709a2bc674c58af1f6b99a26083b43b4db30425e7181f5a50fb2ecae88b1727b9aa0b5986f695d1760c326497b8a1f2332524a52ba594284c311a2b59d06d88b3dc284c71766a82355d304dd1e41b6608ed0cf0cf44c2ee504b9b927b85dd731ea5185245c8626396919d3164887b8f51f6578b99826882e252a82282688689412b4504991412343442cd8f33a15acc88114f30ea48d0932978ae982182b29ba1ea2ba25c678c11a22ba344b90d1244f70509ee2e423eae982244fb3548514917517508563ce313f1e6568f53447c8bc8659f2758714ba996768c10d11632ea4b8bb0bb0d138d8b1491d63b471b262825acbbaba67841c4b8af2d2d2825c4293e0852bc489a27189788f9ee5d841cb486391f5dcf75744bc8f9f66a96a15d1f26e9575245dd5d1862d67c9412242341fe11a758923e90210a688a48810f25286886b4ae8f2204146a09a24bc8571411f3b4bc96b664a483c9f218b2d48116708928c28c853457512f1ad5d43ac792e42141f23e941186344db11f3b4910448dd0c3245491021726895a10636c2e6288468f20b32345d0768ba448910ea4982cd732ee4286e8f32bcb28b997747cc109109114e22429e469362d6838244f92e45cc5ccf95dc22ccf3dc608f5354cd)
(br 63
(k 8 15 0x32c8104f12e639322cc1f452b3a30c25c768b30ed33c578c32b42ce7682b5a7294509766e84092232264c57863cad2ecd106d8d12643c8ad2e4326638f50c738c38cb39772bc36cbb0f51761a220e6586399e569da19e2b45f8978db2ec6382ecad20418e4094a1132ec638af0af18e529a233218e59581264dd0e31ea3acb921430c38cc98f90d12fcf30428ad344c719615a5d4cf1bd38a044a0e38d9917933d753b4b50cd8a393e4bca988f8ff5dccb17630c31cbb847a0e6784285757955c769e628e11a39865aba1323365cced19e429d6107142326428fb1763cc451531712cc10ab898e76861cd39672e2c098616b1fecd82acc75dc61aba2ae2ce6586195e19324c85344326cc8d399960459c8faba344993742666e89985f9322a62157935a369711793e46186946d1ba64cd106794221e598c0ace47ced047d933cd5d36cc1)
(br 77
(k 9 15 0xc5ac67c96918f29e678b9aee1694bd830c11f231e28cb999eb5832d3319a60d470f70f92fc326b48f92fc3e4af2d4489aa30c0af355932ba60857447c7d9165f4c133c1872cc609122e463c910f72ae6899a7987f8638b49ee6a9ea0b531c5d8244ad03c840922569766784884298e688838c71072ba17d41d7133c55cd130408fa0e22867aba3445998215728e2e61e6e6a3e5e59910f34575334ed0575792d4508cf0f9073171214ae94223c2f242842aba3b458c5dd733eccf30427c224bf14e13e6742e4cf2144bc6789798f54c665472eeba80f2b8949332428a4999282ba94a11623c33ced17929c33ca11331da59982669d60cf20433c799471471fe43c31c991ee598c58fa2a651c2ec638af64cfb1810d5664a1214334a48449f257460454d990cf1866694219a124b49a2ce833c7b9761aa578c30a99423544c8c331c15a678a994731c619f61332bace8ad1aa15331c990cd30cb31e4116ce8214c73ecae87f84995d186639421a1674c59a21262fc3fd0f18131c578ae9ee33230c4c971594b3304dd)
(k 9 14 0x32cd08790a10c31e4ad0910f2768b90c319e5a8569a23341673fccb0b399f1fe6593e23e41c3fc5fc9732cb31771712ba8399e382768c34cca399664d992ee3dc8528e335710a39fe3355d0850a1334ae8c5a8e679d61fe1ac30cbb12651c2646e4b5b321815ad5d1992baa39712ccdd07d99e334f90c79661bab38658f70b884b9265f9e6ab841ced21441c7bae6689820ae9d615d3ada10eb3e4cd19e1490a0aba3cb42147574891a2292488f938c3e43e4cd147574689823325741f2528f23445ac0ee61b321fe689820920b35ad811f208b0579663ead630d992821fe332604c3a8e2055d0ae916608609a2669bace86cc7b8fb4bc6183dd8f33c63cd39572ee31e7cb4a18369cbbaba25e1762e43cc5e4cf0ccaee7b8658f33e4cd63c2e55d17455c53cb19574bc43c8f8f760c3343e45c9ee29e6787992e1ee694af0cf15ec9858cf72ed8f25c9f95723e43c334a715e29e19abc95d33c374679a11791767c9ee17683b66498214b50f73043747c8c110721441cb32bc1e460857b32ae829cf71c62f25f87989f9c65999a2ce1267c87b95e3ec1dc2ccaf38c7a976b58ae82bd5d12e214b503e4b92fc694af19e60862da51a16b45759d06ad5d685410d997731ed2b32332c3855da51dd684e68d0b3abc8cc891644cd51cd5)))))
(k 9 15 0x18613a1332246199a28459466952758e316b1b107930d6517d3022ca6056b56c5acfb2d22ca69c56d7728eae9ba06e952ae9693440ae9a23e89d2a42545a49d1526e838c71af25a4c69a23b4b51ba1f22046586e9da4e89e85c4ae8aa1023e9ba2d42bab99573b42046593a54b62388c19790ed47cb9ababb85dd795ac292ae85a8d15e45dd59124335651652f25482ee9e9a2322648dd5a4564ae96b10216b574dd15d2d225eb99770cd11aac9a20458a72243c8f9335650cd3259d0adb02564b8864aca5a5ed033d93316a39830c7a9e12f63d912f2b8860d7930eae83454713d60d6918318f56cacae623a474f931ae088e8d1674a79410dd33a9788e92f5e44bced5adc521412a2a41523e9d6648a48399f2524975f55b56d81346c0ad6644a90c311aae87d98b594dd1793441263d4a93b4634524b998b5741ba6495929e23aad9776040fa688689dabc8c58eb1c636c7c8b9594850c91da11d3242a4ed11d3e4e32d42b62eeae8be98d302b59ba1ba6d86e9ea2d4374c906d9527693a4c84c8a7aba30c33455c8e84690a1b662cbba3e799a21716d436a838db5ccad88f94f11f2e6269570c32ae6daf22ba9e9da1f211a4a89e8db2ca6755d0ae89a3b45942a5710b53e44a8b98ff5748d33c29e4584592630c538ae90a669d615d1af2cc2ba68b3a25e7d8bb9a731e8fae609959459569302ad864cfb23ea7855ca7afa5a468847d77574b2b166e98212a12a3ecdd04fa3a3ec6747d11f15e53c67aba13612a31663c7d2bcdd063d692545a4b92f2459ee1ba25c15e6e87d254c7046aba09523a7b89a29e5cc5ccfb374c10c10c1674ae85dca79f644c51cbb88f9a2579ba2d2234f50dd33a3e8574bc9ee3051d2141345e47d06f4f77355d2d411a1ba3c84487928c254c118f18f5cc7aad27b8b596936c186ab95b3e447c47d733ec9d07d2f20c3224224db3d41962ba5ca0e2246783e9f2304f7334d5))))))
(br 102
(br 174
(br 175
(k 9 16 0x4284298e4cc17e9984298ece89998221e52c5058d055d8b2fc21424c4297eb684289f2bd3f0853742a49f98e13f29e5d4a093ebb855d710bc9816bd9d10f18e18162cbc8a3adaab94f6845b4cea7e3424fcba9415dc31cab93f13f5dd1933ce314134218e9f8dd36c70444cac8a0831d41266bfaeece8a08c0b3af28bf9813144fc33a9f9755dd67088aee6054f066d4733c8388899d5dd790baa8202859d635416841665b88798d16a428a098e0cf306ceaee9f89fa0e27e60ada768a382dd332fc60cb9a7e17ea48bb8cf30e19ea38bb98e30e60cb98cf2dd411832ee3320ff5057717762c53cc76c4282675b127e53d8d027cc7674bb8b9a82d08ba2ca664b9a8e2f44ccbf18b302458b999e1162fc678b1524a98c59772e65b54167462ca48504a396562cbbb3a29267579302dd85f9411416742822359d51d7f1810c0ada196bca8e54c66cc398b53c3029fae63165b54171485026c9f2fc166c58bf2e69f85f99e608a38bf98e3165b98714918b292b98c3a9e2b8d0ada0ae162a3af228e28e7f8a499e31618eb9a7e4584685e58131653c9f1ba5b4b29532fd110b10cb5b4d78d997f14760c51dab2a65cd9d04d8d98c1b02638b151d795d4eb)
(br 140
(k 8 12 0x60853cc733c51c55d610b75dc634b59532ee29e5dcc72144ccc113f0bf28c6348b0852c2a085dca30a3505b1028cc92741f4a931cff37419e0c733d4716d08731c6054f4fcdb0c7031d6d505750c528ed88bb8678b9a7e63b3a19e5dca78b99814fd8d3fced0bb8336aca925dd571590bcaee34ec5aaea599e0b697ead8dd0bd2b2192c08c715e9f8bf84f98ebb8ac8ac9815fc66d6d1411572d58b15b5dccf51ce3031d5916260c58c5f56f3fd491770664ceae6c39fe16e5dc524b99feb7a820cf18a638ae22c5f97966cd39772a6a78b9863827d8161c31cb99b62fd830b9ae214ec19fe18e18eb9aee14617723c5dc8934c5f8b89775cccf4fceb)
(br 182
(k 9 13 0x326b79831575ac2eec998d34ea785dcf32d6b8b06ce97a1e61e6bba3e19d60d490718b717518279aee62d57063863aee799aa9f86746385f9d6c18d39ad1112aed08799aac58d68304bf3ad7f0758f70973cc2a4c775c33c8f98b34c1e699956bba8e3025ac29299ade5dcb38bf8584cf33aa4aae31a64cbc8cf0f35dd4f1a11573743b4b5076952638bf9810b9304ce91a428dd0ed31ceb1752ae1fe2a469b3abba8ecd860c1d638d836b46aa7e3360f34fcd55ac2b64f8675810ff4442f2c193e7599b063a7e6aa8e18e1e6ab91114747c5e54f5dd870d0861c9f4fd8305fb0e524638f7354cd8798eb5dca9ae62e628e19ee49a761cc198b4fcbb84fd73685751ab13f6b4b99a15841e6598a13544fc598f713f2eed5b1a0c39a15d46b4c69a1584ed1aa3751f02490218a3c84ccf70dd16e7f87f9462ee60cad81e5776850f1471834fcbf9773ac891bd0c1a7e51cbb887942d0b920d39d69f83ad3f5dc392bf83acbd15e9f8cf51c61cbf9773fc3751f1871c95ac5dd832b632662da143ca967541)
(k 9 15 0xbb8c5a9253c62ca78dd1611612acce83e88935549177504f714914729ebb828cd14fc678c598d2ae4ccdd0bbaae4cca7ab61a253cc13cc2ee40860d492c2325871722f24fc6bcbca9e5cd710bf19e2c67f90f2ae5bc51d7727e1865dd4f56c23a9f8bf18b5cc61d4f304eb1612ee5e413e2c29f8cb266bb88fa8228eacb3a2c2a79da0675495fc3758729e1ba9f832cdd51cff0ff29e43cab9b62fe30ea38bf2ae2922e6ab99e30e5fc5957317360c5fa7e2a64fd0f3ac3069f91f0eb61c4fc4fcb2b0e2caa798e2f221ca785fa7e47c4fca798e17e53cb715eab82bc2fd8723458857a962ea62d4151cf30ce8b9ac22c26e8ba95223e688769827f8b28cd9da5aca38a096543cab99e2b22b2ba9252c2304a09b61fe27e5b89f94f31c524638b551c675330c5ab2182a7aae79819eaba8e2fe5cd3f08133a585490ba8bab0ea4957196548bf8bab0e55c9faca19b5854f1472ca609d6d298a18b5bca78b8aae17331659d9b29e6d9532d60b9a7e7581d68791f675411babb8bb93f19b53cb59c618b55cbb8ce94f2e65dcb3a7e2fa5dca098b47cf315915727e19eb59c60ed33c6da9e0cf38c43c27e679c61daa0933674e6aee3745dc29c5ba7e53c4fc62c27d9b2fca7a8e19b2e69f8cea9253c10acd99d2ee33a1a58b51ccf3ac2925f8af2ee53c1722fc4d99eab8b995929e9f8ac9470d11363757747cf36946bc3ccbba961d63ccb52f22f2ab98b33c538bc8bf0cf62cb70a495733c8f0f32bd4715731a19ec5866d813ac2dcc5b0e0b73ad730eb17333d774fc2fc316ab8bc977634cf53c2ee2aea786796a79a3e2ee5ccad95329253d0f6ccd3))))
(br 186
(br 161
(k 9 17 0x2a6559a62de354bc8c1a6661cc30ab28e2dcd141c20e33e5dd1f1632ee28cbd1075cc5c55733c23ebb8cf67cb79873563d4af8a11af0a757cb78cf55c344b695947d0730c2ee5a8a332c699da36662c2c6768b78b1b1ed1828cc316d3b58d14917ab0861aca838af0b289f0bb2ded184f9912cac6a0eab83b56151c29ccf8ed19b55c594d09b12f27a868ab28f8839652ce7f851d412c655c55c5c5593b4b299e6d829c26cd32f45054917f24a06b2d5af14e14e619790a306923cd355c64573023ced0a15e55757c2ca6bd6f1592c212eb2aee2c2524bba8e19616f32cb714e5dc5e56557c5bc57ca75ccff173069aee678538c79835cc4cd5f2dc57d874fc57c57cb514730657c9f0d6ac2588bca3a13e2d453aa61da27c2e53316abb8c197730e54c29d5f30c5e461aca839d61da33e5254709763cb285797733eaf812ebb8b8b1a928bb9da2ee494d318f5e4564bc98b52d5738c32c3e4b71592c60d124499b261a267d071633162dacf9f26d8cf96d24a55c6a8b533c33c65867936bb852d7f02d5592aebf8c3b3ea39c615336ca385c96e18751ccf97f14736c61d5327c2fe12ed9aca51cff0b796e1727f9535dc2a65089b1655dccf3acf7)
(br 140
(k 8 14 0xb09da5c4eb1f2c7b326a8f95b4bb8bb8d15653f14b47c7b8af9812c22be7594b4bc2d663c31671aeecc876875a7eb889f9a21874fcf955c36c75a6626647c978cf1d6a98ab95b0a513e2d667a7e23e6d8979ea3fc5bc244f919e7b854d2f0cf31eab8aca7e25e6b58715730e3fca715b17d336ab8ff30c60ca9a6675a921734fc658cf0c736c57c978b78c7a5eb18d695f2929f9d627e57cb19c615e33a1667f996bb82be6d9495b4bba3e0f90639b6a4ada16f1f26dac62de54c1b62dd6f2feb19d619638d773dd41)
(br 175
(k 8 15 0x186768db1f238c34c3b55906b4ed584bc9d61a633e6d8bc9d613e7685998eb69252f22bcab99f2d6678214cf3ac639c6a3871a5e2da99899aa62ca0599a67687598ab09732ce2ca2a59117725e1da342ceb5a302628c099159c4bc675772a46745c9a216b34cf916733accada9f8b18e30658b08c70bd33ce368415e71a7eb6852aee11317958da119d0d347d77047cbd6856d06b56d674b9a7e768659af2c219607f996bb9b35fc69c6b4cb1ad2856d6743aa2a4b8865b32ceb2233ab2831e6ada719d2a4cb19d595790a717931c284428b733d733ad41)
(br 182
(k 9 16 0xcd86785a8d13e58f3061f2b586d8abb3a33ab58c3af2838cd9631335ccb592f30ec988390f17919e43c8f9735244cc9b1071571576754923e698c9a5ea98d68f9062aded08878678b79d65b83b4b73fc4bcc71a318e26c26d8f12f2dcf758c3dc6f4c98cf5256b0c71e61a68787c8cf3dc5fceb54c21e2a469aa6bba821221d66f4d095b30ed6848a9215b3b5990eb1e67c8718c738c76b7a1b683831d532b6758a99413cc5acbc92f282d087585a9e67c829c29c833e433ced1e68f84b85ad9166c768b599b6643ccab28261d772a44cc678f71873cc28c6393330e6d8c796f17e61c6ccc398b306979d65b85f87c9aa19e7687699141c3543557719e7b8a98c3b5a1412fcc3b1e3862fd993ac9b05a9d63365e4a08ed1a15accf0224cf29c61cb53e43446798756c3542d4f941c1da679675dc5e4a08ed47cd351c34497876876ac2d68689f20b54bceb0c7ac26854109f1f2cc819ebb8d996b31e79aae28ead87687696730e798eb4bc5ace8a923e4a09520b933a2ee538c389789363cc53ac6a8a096b0b5a3ec79b625e3cc678db1aa59847dad0b91665e8b3952344ed0ff1b61a328c9716b5cc525871d67a96e04cdb351c525833ac5cccf0308c51422ccbf1490f52ee689572dc504cf23e7993609f55c2d4689670cf3b577079a662ee76ab231663c355911ad61c4cd7751c5dcb3ad618b51cbb8b3ad67c86cc2f5775854134d3f)
(k 9 19 0x5394909362cb58ed0a95e4cf1563162fcbc90e30e5986792e1771da678f323c2926794e0ed33cb705399e2ccaf51c11e7983ac7ab1611e1dd9d2dc674b58ed33c36c679669f867c36d3f2a63165dccfa8e7a8a994727e75a0e1594fc23c59858af238d49282878345591870d12b29f868a92504f313f28e7aa3e15b14747c56cff25e55c67868a7e798296cc8f95949989f8cf03ca1e47c9f89f9027ca92504db05a8d15845e4b0ac6332ac9da1412e6b195b2ae4fca39590a3b5a59451cf914732d610a39733fc35ea399e28ec382d4cf30eab8ad95743c61cad85aaae978c39414fd493acc513f0cf18ea49410ad9fe18e978598f92b6a38c08ff1995653f1652ae504cf3cc1f2a38a38409f216a978ab986a48b19495040c32d5495644bc9f8b7a82b29d63322c6a09da2ca1592d4b58799861b616b23cc319e838718449d687a922928f82b2ab99e5dd4b047d572ca5acdb0eb2aec788f93e5dc504768c5ad6316bb99e18123c6291f11f5dcf34fc3d46d8ab11e1d62b21c6b095b27c6a8931e65f87995e0f22e42e4c596a2a42d4810bbb3a4499e1ea5651f51cd30b2977584c595b1832c268c3b4689336743ad8b5645dc5dced159034cd13b4d8aee1f2c0ac22b2bc8bc96b25e2eec3b16a381665bcbbb22b198b05eaee5bc3b475ac6b0a821a63dc33c9f858ca51027c9b630e5947c8c328227e999e605a8b25486287a96a408de82ccc70b33cca90cf3247d0c1ade63ca393f19e316978f22ae25e6c58b18358c893ad492dda5)))))
(br 192
(br 182
(k 9 17 0xb38a90a115b1eebc8c53ac15a59ca92f271864d9b2ce1ba8787f80873dd8f64d9b0eb31ea9a9e2f259da116f31e838c7ab61ab59cad95357c63ca990755d3314f30e06da0e37453c489f2568857b46841a757da15e4c38aba663423e56b19b19b5acc3b7a2a6c9b3aa48928d30c13742145e4c124a7585e9992ae7689982f55f24a2fea7b5a1d62f2494c10c155c34cb595635aceb362f23ad2f68430430430579179675a13e453c0f93d4610a3374611c6a786d8e31f4c38a9af21c6928839da2a675b862f259c66d5319b674b5a66182336ce8e492f5ac66d3312f61c4bc608f95e466d250a9b1e33263d9b645576f41e633e758e353c6b4cf9a333a19d2a460b322beb89da2a63e433a51b5abc8718f961c31e61ccf93e92ab6a389995f1833b41d657d3314730676982584093142ad8718d31b6abb1e30ec195f4940b763d253061a664499a8e0b73ac4cce31b6af8a3b4613357cc195b28ec385e9d32ce34e18e4fabe584ed0798db16ec7a9ed6857cb094e1873fc6458f53c63cc19b30a9644634c7abe92aca1832d668ce30bd152214609613b52f0f515f1b62c27586dad653853b460f363d4f3e53f)
(k 8 17 0x15f0f728e928cc85c8a114766525694191735331da53c7a9b5634444ce8a3b32be87448cb6a076abe9f89995f51c2b4648c134d9d02bea3ab64fd9d695710c10b363429e695af5f457c6958d08ca9e2f4768d99cb694c99a61c68c876abe92a8e0e1a9e1e61a675a4aa3ab654c38c38cbd1eea580b313e7599151d252ee57c2f4c69da9fb5a35a13f1c62fa7597aafbd22be296be98d27e0bd33c57cdab1aa785ad7d694f95842be2d634c0ba2dceb57ca708b5e44bc57c9f075abeb79071a661b3a15b0ce95aaba660ad56c1d638d9d57d8715f382a7857de91a623a13a7cb4eb58e58a7b5a6d42a83ad5f314ee9b30c9695615f5490ad9912c2b587983ccbb98f47cb39a61e634cc553c31456c1bb3ad873141b6698e355dc149459c2cc7aa4aaf833d4f053d5f704c59790c1314eb4bc69d530dd0db3e47987a86d9f21ba71abe12214e30c929a733cd352d65))
(br 198
(br 160
(k 8 14 0x54c5e45e5771795cc69c344cc8f95e59d19d62d5f0c7977704c59910af96f2b46aaf2a78c79431b95e5630b1b225fc2ee2dd4f17f57dc114f47c3dc3754f0d9b22bba860d335492848a8630e5bb1628657d9d59443c7f88c98e2867b88f86e8b29d6c587ba3a53d6f0c3b161a647c63cb753d3f12f1af28606e9667ba32c7ac6b0863cff1ee2ccbc8af23e7c8d117a1a347ca9b7a37ab2ade2ca53ca9b2619334e3dd8f0d53e4286c7b42b18568d50ff6757714f14218f584bd0b35cc6ccb89a16742c26d8b58f93cd1f07923e6745988f9c13e56518b09111ece87259d6942e2b99420b723c50b1e0d997ace8d9b1e322715ab1c15942f5a72cd5f4fd6d)
(br 182
(k 8 14 0x5c430463ca12ce1ee6a866dc14bc8fb421e63acf90cda66c98b397107998f4cdc15dc1ee21ebb8cd99141d331a6a98d399b2ca54c6859b1dacd9a6ab8ababe5bccf0cf64c3dcb70cf0bc99e53ca531ebb829c768c336d1f19b2de5dc69c99abe2cab99633fc66c1127a9862d45c5331632665e85b98f0a736d870b197a09b2f4c13b4584b18bb95321455cad3450750dab31e3b468c6ad5f3ac62c3ad8f36c584ff1573cc30eab95f69c1da68d5960c2f4b88d39830b0b0ed994e332584b518f1935c52507a98f6645ead6b28c396b2ca7587699e3d433ce318e928689e61ea29e6e8e32b41a63cd4f2ca60aee02cd6b57c2d4f36643cc598b58f32857116b09124cbd1b616e14e724489b63ccf535415738cb0ad63a662c67475abe0eb2cc79ac2c38af8ceac276a5e069abe584b594e23e2eeb3a9e1d65a86d8ab9e63d4d13e53f)
(k 9 14 0xc78b71a64646745b98b32223e62cc8b4a1d64d85c5912d62d62b4b8a9e1915acb89776743d56734c1227685089138c1e5710e3345194fc62c33276abe2e2d185dc7ba32a783fd770f72ee8caf226c102bc91f0cf1e62f2bba9e69a961791a28383051f33a8398632c69855d0733ced0ab9075c4be97f2f22e258ccf36c6d47a855c5b8a72f4c11570cf57c3fd771912fe9fa2203cae2768b8a665e59d3ac53c53d571575e4e309f16e66c5fc759fe29e679532ee7ba8618b27e4955f0c12be7054f1912d668ca596731607a98f2ce9fb8247cc5a9e16b4fd9d14f2ce52d2534c3dc53dc10e0a9ed19cd17f0eb53c39a758db68c1b660971494771c310727e70db3644366cc9cd0d5644911770ff0ff5dd256743fc6d956a1aca2327699e8c87fb0e19e6386d9ee0a798736d196cc31cc385a9eed289b1a6a586e88f86991357c4d83e4d36cd4b14f1f28caae29634d53075b161c6ac85955936631ea796e1da18f2caa796b69453db31d61712d6d995f62cd30eb1ad1735c4ff171565194fc23ea788f97d41c679630c30c132cce8a79ba196374d116736cff0bd16327e53cb70b8aae5bcb996541c15f26cb9aae15f55ca733c1b69fb0e758cd80ced7a9e58d8f2f271829cdb16e336678c3b0654cf750d61)))
(k 9 15 0xd99d6ab8ab99f0abb3ebc87f9135ac5e51d5f45ac19d57d4b292be8bea861a35f45256b6955909fb3aa086957717158c2865cca587baeeab96f0b72ae5dcc58b9a9631e51c3ad7750da55652507fac6060adeafaf249420eafb0e0c32a67587b9361253acc78e35dc6e8568cf1b61b6608d541c3547b8cd8cdb0e5e4db47d570ceaf2056a5e6757955c54d6312f2fa57d870ab99e41c41d8735412f55cc39ba33cc986787ba0e6a99d5ad490eb1770d511f5dc5fc34d773b5a30c13b4718db68ca704f8db6743cd1134433a6a97d19d5dc3ccce8d28db35438d1162d6b55c0e1942ab9821776ccd39dd2dece85dd5744455c3dca1355790a99d60e325c3b4758a1aeecd8224cf34c31cbf55d2501b68f8eb0e34bc4bcdd6f43548fab6ab847d8b5dd8751c1e6bb85aab20d3aaea39b31474bc5246ccf51436755f12f1aac78c595f5dd870344f318f38c5dcf567434c6d8f30f3304f90f314231e718284e32cc1c636ca70a131cf53556b060abe15b63c5659d11f51caf93e2ae2aec795f4bc10657d9d5dced1ad075942136abb1e1e66a833c76aae28e33ceb1e6bba4a9fada2c61ee36c33ce3067aae63ceb5e447c33d5768c63cbba4a15f15b3fc5e50761c61d1f16b63d49030d9d3acd88d8a865ac9295912555d6f1792de2f2b696330ea98322af867af269419e7ba86b1a820db19e2ee71a8626c2ae6d8bb8cf1b6af95230e504dd0f90ff30e6e8f33140a75dccf34d4b1772da2da3ac57cff16d1b63fdb30ad0f35b47f96a15f2d57761c674695590e19a7366c38d299d6441fe55d9d63c29cc15b419e718f35dd6b0ab96b5b43fd430eb1c63cd774945cd414fd65)))))
(br 96
(br 180
(br 117
(k 9 16 0x28657cff5dc838a19ee16d53d5710725e9e84955705ea9e5b892a0e2ee60ca74fc31c4950725e0fb50cbc8a1ab2bb85b850cbd5dd4f05dcbd4fc5dc6da0e4bd3d2140698e65e9833ec1f2b68be93abca8e1470bc9a53e56d23451c4fda54746e8928a39f65c53d0529363747d8950fb1cc5997a1f662c29e30a6631e2eea78b31f69f8aba7a1572ee316a791a929796343ec28ec2a6631a6153f0953826145dd8d17d3154f18d5e431a4a8dd13f67423d7d05b8d623d850c71ee1ba34d4727e7d8c218d53d250a39f630c92a7a4e8928ada7e19d4cd712a61ba30eb8a9e2b614e4cc92a7e54c3ed4f2f42549e96d51c61c33c674b730e9f9473e4856041fea18a98dd07b90750cbd23a5b420ea1ab2bb92f02f4fb2dc1a65e8c735a5b57714e2da32c6e87d97a7b98753c56ca1a7a1855e45a9330dd53d4764c302704615891935b54f14f57c3365ddaf30e2aebfa7a17f5645fcce91d16e34c30261d8557cb30c2ab22f657d813ec604658bfaae628458b70b767462ada0c9b02302ce8c098a34846adabc8c98af19630eab972a38366a3867b1230a27d5f1c1594c1b021f61e6598b919ebb8ce8bbb16614bfab230e5fcb998b18318151cc3b0a8e857831d7728e57c62aae5cc3ec5997a60d6d4fd5d033c61ab20f72dc67aba4bc7da7a4cc1723743169996629d7704397e6048f16617ab694f18a62cb714ec382ccff30636d074fc1a619eaea7a5e4998c555c18699aa62662ba695792f62f2af86d8bd16e5ec5b55f2cc17e3585e96669853c6e95e1166598a16e60c16e5e9a67da8e17a0dd1165e8538c533dbd07c99622c2f4dd5b422cb90bd24a196be93d0bd5b4a550d6f)
(k 9 16 0x2f45796e048a9e358c9855d8b31ea78c9a8e31ea5a3a4d853d7b14f2dc9e82dc95474136ab84d95eb69722c617a15e9e99d5642bc5eadaa1831c51c5b51f1f616ea19ee0ad5b4c353c898a784d8bd4bcb73ec2f47b94e29e0952dcf72bc838bf19629628e7d96d2be314c712f30d1d0aea8e34aa194b18a1a216e7d8cd91615e689562864ccbd5bc3423154f266c982f54727eae85dc5dda550cae986b6857d4b0c5296c284cd4f2f42bea5aba1920d223585162119574bd09317a2f658afa1f62ba59adaa381a4c715d2cd3f6043ec1265e96753c99899a7e18e2cc65a8e8e9fe6e8d314f14f1a2574691332ba1a2a18558a353d6d14f59453d1d16d0b9286314be851ca55b42325695e14a4ea9e17d2daa7a262ca53ca59472668e9f21fe58cb68aca8e18151c8ca66147474b711f17a3743e4529654642f4b753c1a225cb79fe17f494494a5266ac84b94b53d433dc52c7c852a86619b60b30a71f62bab68b6916a394b3fc57415eb09b5254c296d53c3fcb698628e15d28ec09132da598c31a459c4fcbd92a12a628a59668e855d4727e2de6954f0b952c28e8988f9733fc61aba2daac8ab9594f4d1062aae28e53cb69722daac85985b5573151d0aeab2b28bc8b69662b28c89f8c7a9e29ea38aeab26295e6a82fa8ca9e17e2ce55d5d232998ac9a20c54cc59ca78f918455cd11475e428e428c55756d14f14f0af4753f16d51cb736c16755c5b51f186ac88f834a52d57634b6859d5714747d5d2e45745b8ad186b2a9e29e4fd1d34cf3))
(br 174
(br 159
(k 9 16 0x19e19e579d218534a5c96d3cc2e4af91905c93eb69b619e34a5b4f326c33c2e4db02fcd30b29a6638678b298e628d296e5c8c38d995eb68c38c3aee64c9b3cd4f0c49720b931c564c53a4678ac8afb02768c68348b331c518afa666e8348b30c72e4ac9b60a798e624dd19e30e798c49b6b69fe14730630eb2b6662469cb9abe0fb0db2cc9f5b4624b6a9e24a33c36c36c9f5b58b0d30b75b41f6b699ebb85e95709f5cd472da27cc48df8df93eaf8a3ba609f4958317f2be5b4c18af96ed3b0253c66cc3aca33a3a4b68b69e6bb8820cdacac098b19b0c5595b30d35dc62c34d7769434ec69770b32e6c0abe07facaa797707999ec0b122e62be625575b4b90b798b2eed286957719b5fd190d998362d5f1572eeb68315a5595593ac3fc628cf1a618557c638cf1731812e6c595b34c2e66798a1572e65dcd35b4eb08518a0c55fc30663ada16eb99d66d8c297f17f1872fe62aca59c30e59cc55cc61d6d0a11875b45b42857f3145b57318959d573cd1d)
(br 163
(k 9 17 0x614675790ab9a65e57d34a7585c462d7d5ecbc9fe15f36c798678bf31457b66a797f19e17e698bd8c519ed9b3617f6cd870e0af6be866d332f2674674c2b6660d5f3ac0d798a60db32be30abd8ad9615f4eb26c30e758599b157c3744946eabe5f53323234662c30af28374b31d230a62b82cd99d1bf5e46155f5ecff067a961a632c678679d6d98674ab9da36c6e93304f97e33ceb57c8ca26c0866c2fcf344c66c1bacdafe53c32c34d9b1b65f83159b33c2fe27ca78a166cc70bf0d327d871ad33613e6398357ceb17709f22c37433a6397b266f5823499bd675b3633636d2517b59cff5b41366a85b4d56745ec629d21aa7983166993e1a6bb85dd6d04f97e6986997f31c33cc566c316d2afa1b313e6984d8c7315af09f3362f2222c2a6633631db30cb063baacdb06af9d615f17e658c70eb2be2d4cf1aa18e2fcce95734c3acc095736c354f306298e74a262320ab6fd7b2da2be3148c96d22218e3b43a5330853ad9d66c5b4758c9af6bb9feac8695791da3ac5b42fcb091114f2eed8b0a5e4cb0eb08d2ee65b421d21a69989996d2be6d8a30d31b61b6af8ed31c6842fc33ced66d7b0678d33663159b30e16166d6d18b1bf336c28c52daaf9d6c085e5a52b20c56c46db022f6585a12da8f8565af30e2fe5859b0f31d6c58cdada2da3cc314469d6d0aae5c85b8658c2af6748db19934256c34c34ccd9875ed852c2758c286d87d99b3ada1332b68c28c2af618e6285897b18b30aaf9613ac62c6bceb2b6584d30cd966b68c596d36d81067b163dc6d8d0ab617d5fcd086db16749611a53326856d55d1d)
(k 9 15 0x18630217331d770d319b5ed592da758bd8cd855cdb69417226cd55ed590c4b5e66c66d7330e2e63cc604b75dc1e65bade2e661d533acf702decd9d6c48c3847aae59d6d0678b78cf30d9b5ec18330c30d6b18133d7b0b9302c4b5e1d65942f6b2869aaeac8bdac60b5b16abadad2a0e0af2b230c5c9e62ee2be768538c5aae2bcf31571e66d86d8ed0cf3ec18659d652e4d31652b260519165314bf9873145e57d142342b3aae798c08af116af98ea7830d4f15915931c5c86195e6d859cc358d1f0c4aee116af8c2ace1832ca62862b4a62460c24c45ac6af8624b298a1a28c9e6638bf8a72ee0e926cc728c1e6628629da5a81816743a4678dd6148b57c5cc6d87988b37519634ff11d11d3cc1ba7f8b91b115e2e429e3fd81172c69b68c9eea581b6b6afe16f5b5072be15f69c30d770dd2dc5dcc28d08bbb4ec08bbaa61da1b6b3879aee5e5891892e21febd869aee302302acaf22eeb685b4db16d3cd5766c69ccd8605591815b4c28e21b7222cd9672fd5f09b0bbb9a136e09676046ccafab24757d31c2aecd8bf19b1b6c083366db1209536c6eb02798604f35f4f753d33)))
(br 198
(br 158
(k 7 10 0x1861b6a18ab9a62f63ec5a85acbd695593a40579b668ab217aab96e54c658cf1b68e9ee0b71594753f1593dc302b58d78cf30c62cb39a2ab9e616d302a99432c63125dc24ac0afa3122e6beadeab82de605071ee4fda3564eb)
(br 172
(k 8 15 0x2ee64c2545e99e2e22f4c2b4aa7831cdb47c18e2eebc8c297753ce915718e795af1bf6d5711715dc342b097f2f46fd990bb99e17733d0f614ed57c6146da320bd36cf70cf0c33b42f2678b509730c32c64ccf17752ced3fc55c768284bca968f876a0e3fcdb0ff17729e4b8a72ce2dcfb0bf8b936c1726a99e7b8838f719e2eec99d6a18a1aa62862ee838ff16d36e1a21a21b64b9eec78a98f732c2eec2b02a787b8b6a9e08553cd343c1a6c087992eab96f14f0cdb8a302d598eafa660af9fe266558cf0fb50c50cdb11d34ce90cf0b736c09f36cd11852da6386899e5c85caee1a27f9da0ed1a21b56d067b2659cd309d23a5b9e62be21e2dc29d7734c27c6053329e594db0bd10736d6f06994353c674a19da3eccf3ad3f)
(k 9 16 0x4745c4c98e0b126954f02f5cd0ad704c2a9ec0834cc48e0b4aa7aae54c5cc16733a5e9d23e40fb4758518553cdd57c17a6d8dd4641b63cd4f14f31cd352c58c0f72f5bd53c2445e9d62ae4fc8381567d8b79866e8bb99e12a7345e9d224a6d9fe8e8235b12e5430f31761a62e2284f3694266758b5ae6c0859859983316166998b53ac1fe6e9f6312768f957c344684b397a0a10db47c7da7e2ae2144bd1f685a50d13448f868b1e2be694bd6847c8508fb1ee3b46dae24b863d3318f694c4b260d11f2c9af22cab78af850b362be658b895f17a678af9a61f66eb02a78c0887825d852ee7b875a0e99853d3364d530b914f29466c68c66d4f2be6e9fe0a796e2bc619ba34c679f617a0bd41cc31891935c4ff0cf0c341c32cb99fe689da1b35c4c195f05c4cb3fc6d8cf16e4289288b1a115f6646d5bc61c3ecb71425e8b9b2675a86b684282f4cf30a2dd810bd167614ed0cf09b31ce90e91f66e8768f71710b39fe658638ed2266787f9a21fe6e8db57c47436c366ab9653ccaf88eb1e0c336d1f53cd305c8c336c53cdd4654b063cb71eea782dd4f31e59c62d6f0db16f2959f0769a25c9fe07594e7f85bc759fe5b8748dd1a283a3a2de47c32c53cdb63c0ed41d8f2ae67ac60dd41c3dd930d11872f4c195f2dd6d50c57c3b433d5f1f6c08c38c096eb78c0b3e62c6048f86d9ab0f355cc0b36336b282e2ab9e61e6b2b6634a34ac0ad616e36c4b8c0aaec7a9e1852da1715b5653742dc3a4c733c2dc678a518e5e8a794336c16e16d24d733b46d8f3344ff4fd61)))
(br 158
(k 8 11 0x36d633dc7985e9573b4bd13e67947494538ad95730cb28fb3ac3b43dcf308f142678768c336c19ead9570a754c56cab9863eceb6241867d92f30cc38fb3ac798618d28cb10a759da1f649441ced1e667851d250b31d628e509da30cb39b6b68d19da4bc75b36a399633a3accf13f28e7d8a39ee1d679851ccb08e8929d630cbd0ed24a20e618da4d9d208e9e6b58eb1f630cdd5ec43c41c9f9471f68e85dd5b08f55ca3a262e427ecd883aa62de5ecc38469612b6928599daa382cced1863ed770a70951472345ea4a3b5573acd3)
(br 172
(k 8 13 0x2ae5dc7b85ea8e2e26943ad9b1a5664bb8af9991eea5b3a28e464a58af8f48f2ae23d2ce8d2b32a394b27c57cc30cea8e34aa7aeebe8ce8ceb4a085674e69b525421462da51b634cbd1b534ab8a3a12a2f56509faf62f6a38daabe1eee68a3b3a2ee3ac1d69f8f70e953cbd2d69f98f14b14b69d5f0cb5dc2ee758b95ec11af6a9e7689fa3a11a1a77745dd9d3b44951d51da510f17753c2eed29333361d6336699eb34abda8e52dbd0ed06393357c47432ced5ecff1a63cc5e476869a7e2be1a69fa6628ea98dea9e7586390723e0eb5fc5cabe18e5b8c536c464f727585)
(k 9 17 0x1d6be87d97a15a17d57ce91852ce36d1d17d17a474d30629fe312a78a798b69453c8790a30a59d1d3754b0748ad9d653dad09290a8e88eb4a2ce3fc7d8ad9d653cdd4fc31e10a759ee59c3ad070cf19b36c4bced1ba5e8c51da33c698c79ba2a8998e29872ca30e5eb2625e5c5a121461cb3854cdb1ba638da30a19e75b4aa783b4cf033663b42a7a66af81da3ad4f1ba99ab620e0f34bccda9eab8a98af9fe66c698c71e60a12ce898b31464cd9b3fc1427f93629e579530a71324cc7da3a6e857ca116e1dabe9250a99e67d8f71f267867d850b3b0a214dea665e466c4f95314f3e4990ff23a928de9da6d8628fb24a12f614ed0fb09795276b7a1e66f429ecd95f32c2fcd3234694694fb1422ccbd1a523a5f4dd07f8bf18a6d8a797924a678bc8c524a2ccc713329e3ecdd1b457c929531251536755b172429d6a385c8ed05e89b51c798a38d2b6634ad195f2e62e67999e12f2ca60da51a52f4c73ac51c1e6d293355c2aec79a553cdb0ff0d2694264b58c3b4a2ce57d33474694af96b594dd0c3abe075b0e23a999ba7f8af8eb3ec2b6594dd3cc33ced0eb2be2e4d3075abe594db05958763c595a553c854fd6d0af93a34a1d2af97a16e59ced0eb5947b44e8c7ab60c56b5a55f43ad6d08e8af9195f5ad075a4a4745f5a533a7c81b4d2ab6b6812ad28255a52748cafa062cd3694eb49456d6d2f437467c57c75b5a3683acbd19d0fb29e6991a1962e4529da375a502fcd318a75875abe1961da5ea262be8e93ac2a8e10a274d283755f1a65e861da513a23aa39671eec286d86da3a34cf952c6b4ce86e86e8db2f5a50f353c1b61f66e9fe29ed2aca06e97a7f8d314f3cc6dada2da17ab28b28594d32f424a36adad686956d0d32f4ce9f215f6b42f65e88395f12551c9f1251dabb85b97753da512516e4e965614eb4fd61))))))
(br 90
(br 180
(br 117
(k 8 13 0x2f57713f2ae5f814e65aee192a38c53fc18a5b8c94bc1eab894709f56c4aa0e6d5bd24a634ac8f511a28251c4fcf547431e25ebb9072f41f65e8d351c63ada10756c5052f28e9e90a1772be2be8394f1411f253d2f32c4bcc50bd31c1f44a83e9123e416e44a3a3145c99e1ad2eea189283d49525ebea9e24a9e91d324971c107f972172a798a2c24942c25898a8e8628a3b0aac8c496118771461d731a538a625575b42e42ae629476cc16e5853f0b753c6c4b0a8e315a52f61726155f3255d069a8e5dc5dcb70bca8e4f8a7aa61432ea5e547025ccb51cc533c28250c32ccf0f554d770cf30ea78a18c717a32c32ccf51cf71531b32e224c4fa8e838c394129e2ee3665ea86286a39fe1925942943e91d2da5e9114bd93)
(k 9 15 0x59a8e14357ca982eac9926326558c996ea385b8c594357cbb41ca584895d14750c26c31aa7a865c8a785cb262ecaeada19e12e34aae855ada52caf56452c5b89296d5745b42c64496e5ea3a6a89f8a7aca55c2b45995e0b92da4682dc8d3d42ee55ca398b3d53d15922247c3169e9473d5933441a263855d8b15e678c552c27eb29571732da1fe4fcb90b955c8f9a22da2bc8e8b933d5d13d2da11aa791d07aa8ec989f85f4f52da8f8e608f9652e54f0af27e2e55913f4755d11d1673d42b48e88e8af2eea799ea59a6798978978c88bd4fd1d065a8255d1318615e664898c313f28e8e8bd8c92ca2cabca9e14f66c4fc6cd575dc4fcababe51d6d57431c4fd7717932c5dc9785e9774bcb714a5e92f31dab53c4fcbb94f5940af32d7725e7b847846af2a3829457a5e12e10a578b688e92ea7a8e1594fc14a0fa8e96e1f6b6a9ebb8ac94f1727bb1e2c22da564ae95e28e27a97a262866181f53f16d51ca193d2e55769457cbb8bb857c5b89f4fc2ea42a8e63b4a28e7b9ea1412dca389f18f33c19e8e8bb94732cb2a9e165474b6a5e19e2822ee3cd4f2b27b866c2dcfb53d2f0b0b1e31ebd8d3232a3867a8657816ebe9750b74749e8d351cf564c56415e69a8e31e2f4cd94353c594a3abe14353c5658b55c33c2f5190618c494a5e957052a9e7aabe638f705cabe4752f52ce3))
(br 174
(br 142
(k 7 12 0xa48ff0c51fe6295b32d470cdaae18b5b4584c551ccf0c59a69fa8e62c9f94912a292629613244fc2ce9fabe59412aa395f27e1894fd6d524e317728e18316d2f4cc98751ceb3ec2a65245ec61d6d51ceb3dc4fca48a388396e33cf73542aea78312a7a92678166a49a29f81fe499a229255c69a7e27e55ccf05499e3fceb314f3)
(br 92
(k 8 16 0x14b27ac49a531a1aab68509110d55cd85069ada315610ab9472227583e8750ff22577222afaca3e8599da27455cb28e92542545d44c47c578269120eb57c7d53c3a4758cb05d0ff1fc76abe1d66982e8f31d63b4c52641d6b29020cf34c6295f0e91da7f82354f18a34d8b0af99e4f433d4720e89866d472be18a3253f3ac310e918e38c7b8af8e333c9e94158db118513e2fc658c31c60b298e748cb1a24d868a326243556d0aca7e28e759070e947c679a615931cb6859cc70a133d5723e32ced1840a79a6b0834df56c451d793a47b89f9c618a678634bc91a6a8af975179314ed0f71793b56d0ed2243dc8388899e2225088895e282565730d8a9eb2b0a3c851ccf055d892da688679a6798ab9c61795d488853cb691133d893b4a9)
(k 9 15 0xcf0e344c1c6678d530c41c6191f0c333ced0c49da2f4659fe0cf16120450499724157624bd0c532ca92e630657d49147664eb04fc679472bce31e620e6acb99da0ed44c9b0852ee14132c32d733b4ff0a705b9471665e95738c2cca49732ae69851cb332c55c65867a92629d60c8a785ba2629e1262e6678625113fcf33443147f8b714257cbd0bd2a5a533227e34a4fd6113f2becc8b091151c665491471575c4b2a9e64819e9f97a1fe9e867a92c49d60c49ee29e7195e44cd51470bc8b35dc5ba22524ab9a2798a48658c70c31793fd5b20ebd9d218655c5785483cd892dd4f38c52452462ca4a8e53d7b1b12fa62862949664314315475e43245dcc1a7e33d190bb9962fe56c6297733d893adbd04fcff344ab8f711315730ce30ab8c51472bea499e147314cb3ad6d1f4136638cb1a21863ccd50af186718524b29c615f11acc9d2c28a38a38e30d13dcaf18628e28e749fe5983545ccff3cc3147b95e30c09f55c6a94f0d551c4695e2321e4c338c3141c58528e4f4ed33c1f618a7f9d21851fed296d3cc30ad28d9a8e0f355daf38c3ec7f8d31aa4da7e18a366be84f5652e219b28e2ae19e62a92bc89e94f68c7942dc6992a19e6291962c18a408c99773564cadaf0b4a2e6c28524cdb4a0d7aeabb90f2fe336a78cd97757d850cd9776142e6c2992c58c57242148885e96526474b1a11a30a57cc59492e66987696e15f51c9f98a13228e4fcc55b5993ad59)))
(br 165
(k 7 11 0x679f62b633cff12f38c7bac630a1feb2aee0e93fc71874a1e1c667857ccf21e76a261ee6d4b0a3a18e3b4688af8c5a5e719ea19e2b4fb464465a318d5e46148f8bb919186d99da13f34c9b11d1711a676b4a0abaee678ff1eea18be8e90c71fe33ced3142e2664ed0c31f6c28c79854946357957d59)
(br 201
(k 8 12 0x3ad6d1ea2f25ccb6ac618ab295325e75867ad617a31eb6ac60e34bc839eaa483fd412ee59c292b6aa6b08a491f1fe22697ab610f525591491532b669869ac22c28e8628698bca3a3b5af5645acb09590bcab2768ada3ad286e5853225e4565495ed471610ad2ca2f476ab262c2b2b09672cabb8768bb9495656d23a2ca52434d5917b2da34c524b738cf54fc41c4fccf0af23a11d2c267876ab2758f551c27c54c2f4cf14732ceb159354f723e0b8ab2648564cf2e22f4629da14a3aca39671ee3d4cb0bd196748d13fd43)
(br 93
(k 6 13 0x11357ca1828297a2630ce30594b9a7eaf9fe1c63fc9fab20bd1429fa3a11d354f70b58a1abe8382ee17cb74fce33d45847a8c7adaaf96b0af9feb997716d58d412b655ca9833c7fa7eac833d0750ced)
(br 84
(k 8 15 0xb59131492c662d4916350c62ca1aca189734c28aade9d61d61d61d6b1a92528a18979c67a838d131ea698c29da1ea113186a49c65047695a1ea2ae0eb67cf55257d13f2f25044fcd3474282978174a10931424743129f8ba7c99e3d428e67a922864bc4fc7d850a5e62c645432b66797a0a133c3ecbd31c4fc50d7323e1425e8ccaae76851ca493f09f9f216e5eaae57ceb09fa0e1f2af8a49472dc51d1f3d433c9f9673b4d303cc6d3d4678ff1f63dcd10cf2be31e18b3aca187caf2ab8af92f3d54728225e31263ceb0f56154915f31e31c2ee639ea312a4a7e1494bcc338d6d)
(k 9 17 0x2ee0e34bc8fa92292b29610e31daaf87aab656441c5957710747d4308fa921c65f4b6a5e1a6524b5a0eab85c871ada0b73ac698b68c1ab27197a3fc16e71871ada344f51591c65b4699da1d63cd1d4fc47c5dc978d318a3245b9da3cc1927f8a716e31441cd309f1965f9d61a62fce30499e638cd10ac9e66aa8e3127243b45b55915f28e3b4eb087316759592f4568b69da488af8928579c63e5474741a25696d2e4524f534c2daa389f96d57c332a3ab61a34fd590ac8f56f4b6a921da3ad412dc5b438c75a7e63476a32068d772be51ceb32c6a87a8f738c1fe659da18741c8f9a6a183ac1f5b524a5e81f4bd24aac8cc9ea0e31771fea193f1e6688eb0d13d43cc718eb1eaa485dc33d1327e56ce31592927597a1c613f38c7a9a213f1f4d56647243d4bcb5a27ecc9dab687a84fcd51592f56d0bd5051d694851431330f719e28e33ce350c35ea3b0aac863d9111f1aaa98a3abe18b51c7c99955c3e471a86b682b5431435f45f57b23230eb6a922a657c1f56314a20e3e457dab2ee47c3e4bbb1eb686a8d1475411072be2fe17a474b6aae1d6af99e47c19e2f4eb3fc62c30a4f876aee1853acbd1aaac8daa3a19e66425e658768c5664eb1853323e4e30c79c66888e9aab6a8e0ed56438c768ff5b43b4f51650c73d479a3a9f8bb9631631617845dc63d637256d18f1c68e8d58c7ada2da8fabe595411590fa1aa4e8584639430c726ceb2f44bc678e30f33446aadaa4b4a28e2b6688b68f561433d3f1130e93fcac8f5063ada2da3e89d1593b4eb3143b451c3ac71a2658d49097a927a91d0768ccaf261d472beb68c79471daac87f8c5a3a9f8a38b6ac62daaf8ed23aa096e292282b69532b21ea9fa321960f54fce31073ac618689fe2ad436dc97)))))))
(br 174
(br 84
(br 142
(k 7 13 0x1bc998c715752c2ae6d8ab8a795731ccf3cc32c64d490d098151c31d3f0f28c76254928433ca39f62ae18336d3f2ee2ee69b161fe1fe28e6d93f31c55ca38494c98f66399e09361c3129faae3fcf33146f4524bd0c551cb13ac34a5dcaf8a12f49287d17f3144a82857762cada8e54c1c431c57c9b26442a92759920933ccd1)
(br 92
(k 8 14 0x5956329e0aba9e0fa6898e79833cf334c21e678d28614c491218e6797a5e54f10f0fb18759cbca9eb68504cf29eb19c6014c931060ba5098e6d8624b28ba336a394133c61860caf99b4fca7a7e36cb29832ee20e2dd5f066d77685476ec6242dca10b73ec51cc5189342615870c530aaf93a2da2b6a79570c2b12222d09654fc684614b695b5dd47694694c395f29eb185d5b11b3625412f4eb04fd8110f47d6d19b55c55d7930a0839b618a55ca399e758a08b68c527cc75d42ced089e97f29e27aad86d99b1a157d6d0bd505891895e43acc08a0ae6c285cd85075adac085056d23ed088f8cf31452d795d45d09f94f62453d6d16d27ac08b6b4227a31c9f86da9ec289e8c492a5b4cf444ed)
(br 182
(k 9 18 0x678a38a399e89831ccf29e618c5063a263fc629b61e61a7504cf0cf0c999e61cff6241b330ea4b1218ea09b628e1b467aa61e6618d09870d0abe69c61d8362453cc398654c31c9f9875dc64c57c5c4db18eaf9a72fed98afb423066ccd39a151c16e51cd098e19e7d8a15dd9d1c16142be5b9b319d36d89504222d083f86db0ed18a0867a8ece8deae210e19ec58ce94768434cfb21455c679471fe57ca783894263b361d13422be342a398ecd89fae22e26188897133abb85bcaf9476ac57c4fdb31b62b65c4e4a8ece899505a52f4eb05ccc729255cf315e17b33cbb8af3dc43c33cc30852bce334430c60ca989ea260c311333d9d50434c57ccf26d0f01c4bd4f447d4131c34c63a9e0a11f65e8878428bd33c599a619333c8798a11143cc31931c623ca78c99361774fca396632655cc531ceb0b998e5ec5cd0f10f2f443cc50a0b3a689fe7683365dc9933a5051319b14144d890c09497142cc63a8218750410ea098ece831d415dc56d890c4a925dd0f3fc3162fe34e9f95f049b4ec3b3a615411a50ed684504a387f902ce86294128e2a659932cd89f8e4a826842dd475dc29ecd95f14136cbb9530bf3cc61cbb95f2dd893acdd)
(br 192
(k 9 15 0x678679ba2eea79470cf0cf1a653c6e867a96879da3cc0c53cd4f1471572f6799633740fa678a3838a9e264b19ba7195e0bba1e34ced067a263ccdd26c2ae53cad97a19b17752caf95733c38d4f3b453cd31e620e1da599b6618af86798a312362132cd96515b27ac498e10a0b362cb38599772cead96362462a1e15f6753337429e878b997729669ca38e2a9e4f4cf3b437e66cbea92674769475ecff020abe51cd32fc2fa5f99e16e57ca39c632c2fa678a99a64d86d94230e5dcaf8d799b2be6794706794219eaf9b63e887867a9e1e63fc19e639b69f8a7aa61b354d4731419e3683ea8e29e4fca4888a7a51cbd2c44fc5245dccda7e8c8c3867aae54c5d54720e6289e977064d7f30a5dd9b51d7b05dccf6846fd8557cc90af8cf18a2bebf867af2a385cdd31772bec286299e9f8624c52f22554f17728e33c2cd892e67053d3b433acd9650995f44fc4f49f9fe29279b1227a53d532ee1a617f66d7b51c4fc53c5953f27a7f8bba8e54c9b14f1734fc26d4909b51d5f04fd9d16e685772ca2f6a3854db117711a54d9d57d85374eb)
(k 9 16 0x3b4614798db1baa7843cce8ce8b1b12639ba19e29e8f9da0cf3b443cdd31437476af67f8b28a097a1baab93f14127e1baa3aee58c33cb18abb125e4ed0dd53c1e66cd8930651cc53ac22628e53ccf14130cbd1131e653cd10cf2c60bd624629fe18a899b61e628e899631b10bb96731cbdb3a0f3525890adb123125249fb3a879fe6e8292658d2a8e2f626cc718a5e8524a398a6d8c49410b8a8e504675496944fca398a5e42f56333c5eca495717b5dc9f8588ce93d2b65fd7751c2fabd9a134aa799214929e196a09fe2ca504db1e6177674bd94951cdd3ac28e44c53cc338c0bd44ce333c53cf70cf11f18e689e614b2826398b0bba7e8785fcaf4cc62d7b6746849919d10f56d8914131233ac5a927f868499079a920cb3fc6da1e31d8953cdd06297709b53ca3996136638629b619b524af86855f50431cab897314a399e14918a67962316142cc99d0bdaeea385dd47684382d0a9e0c5684b297533aa4992141714594a4b6228e1922be5e8b762c2f5776742b657d491e636d89374eb7447d)))))
(br 142
(k 8 12 0x7b1aa798598a38c98aba662eeb996e6a9ee14f3ccd30ff20e14f26c1fd851e4ff56c524b327e55c3fcaf93f6048398a638a385995b2ee57cab8c0a7e638bea0e69815b604a49fe2be838a48a3b02c298ebd9d21961812924fcb7181181614b98d996e61c2dd8b57cc914704798e2dcc934cad97b302b092531669a8e54c2dcc4a7e39a27e30aa3b02af8a3850afe1a6c596155c6044a8c48b70fb57c69b0aa497a18e18ea49570c70639967f8c097e18e57a8e1fe2dcc48c74fc4fc625573cc51d61314eb)
(br 172
(k 8 14 0x1a61a69f9e609f2ee5b8618bb8b332c30cc757c57ca48af90728ec599d34c30c23d8b5cca15dc57d9d14929e6196e1852e4d31a518b61454cc293f2842859d4642bcba9af2a623254cafb3a4d99275851ceb0b736c14275992192099614b931c1665e9a619217a75b3a7689f8a7863a7e51c51c8d18654ceb09f18654cb49a66284f44695f7843367590731434af09a60b33fc5d8cd9b6366324d3069bba234eb0ab98e47c6755f11f54cc519b2ee6f57b604e901f4b73dc5dcd32be314898284f72be34c9b062af612e699e630cd5)
(br 92
(k 8 14 0x4fcff2bec091336c60431d7b15328e5ed130a398aa786d84cd7729e638bb57c25c599a67487f8c28cb15b53cc73b46244f5a10d7aee53c5ec4f59b1af624a097a16eafb62312316d0862cbb97f4fc5fcc597951c9eb62888d08c5b4a634699a1336bb8a7b12316afb62ab84fca09536c46c46c4c95dd7317728e3625058514755c3625dd855cc53cbb8c2a82c68a3af231655cc2b12308c98c588531229eb096e29e928bbae60d0992bb98918aabad218953c2fca797b17939a6155f0bf2be34c8d16106931cc551c1a6cd88cb065dcc484f98334e13e5d57357d3f18913f34d3d604eb)
(k 9 16 0x6840c361cbb84ab165b88c9422ee2bc9b324589d61ee31c62c53d893fc29e63aee0cea82bb85b98b51c62d5f1a553c2bea4977624eb10f14729e63a266e87b9133541ba658639d23146d81425e9961a6748a38db62c186598c707997e36c61b166e86c547314eb0bd17d49447cc5989374366d8876b12c28d89690db624be98aa7879826c5ed770b7464629d605b936759e664853c51d491895fcce830cb70af3158b3ac17b32d9d23e5245ed110b1624ff050b3a44458a266e83ac7b11327c32c5ecc726ce91131366a8fade863857cc31b60db2ee7b8f31d257a9e0cb17e2f6598464c90bd9928886490a1a438a328cace2cc57c71119292bd8b707b3149931c5ec5989e98ec49ba2be33637ebd860d773362c55f17b2be5dc9b31ce90dd0772d228cc536cff074a9e0e91b628e79a9e578a38af26c47c6e90730cd318b0be9a6588494d31a436ca105f4d32c4162614a989f31c3fccb17d34d5f3a4768a98a99320db60cafa7e0f635a468991b354d4714727e5098a045a8e5f85b97b2be7f8bd9ee16e0b736d8b0bf16e628af8f72924fcb326418a5986d98e132234be97e17e589d2126314af8c71862dca137457c524a785ba7e8c8e68afb0aee8c294927abd863853d5f13e5b86393609f2dd191f42dc61953314c93ad81)))))
(br 84
(k 9 15 0x614db1a631c3dceb0c19a223a698cf3121773b47186d8ce9c67a87d99133a75abe0d11c65dcc715f34d670769e62ee7187a9b617a1b6928c50c54cc5dcc49da758bb91d345574fc2ae6896e5e4a9a0e928f91a213f34c5e98e7a854cbd13f187614615533d42b4d10569727c9b61ea2e430e9799b1675dcc738c22669827c7f8b3b2263b0a664ed0498cda4a62862a6618ac389986299d19d61cc70c7aa67d856ca98c71f6dca4a5e84bc7c953315790cc98531c31cd31533144bcbb9532f2679da75a8e07b9726d8cf06d98a698c39d619336c6786cd632be61ceb17727e1f6679c65e8618af9633ac30cd33b42a657cf50db3dc7f93f0f733c3d577345430698db3d41c67a97a0e33eceb0ce9d636d1d11d17a1e615733cdb0db57c5e4e32b54b0ad23aa986796323a34c7183251d1770d1aae6787da7e1f67b97a75a86b28798b19c618a4e857ce30839b6b18e68a1883b1eb1b7ac8858cc5286bf98b15f61450c7255f674eb2f45cc34d13173049ac6639fe18f23e50cc88a9b3a678d35dc41c5dd5f0db19e31d633aced10718f3dc17a9785e8cb18ac79d631c1a218ec28d33b4718c78e498f322ce8c799675abe1ee1da6181f65e8d363cb98c50bd32c2f59d0bd20e769d6a9ada0a15b4bf854cafada36657d850c2abe5b59d3ac68a3aa08628bd2da1935b4d11a62da09799e5ea2671856c83afa27e38c6397a0e318e5eada34441cb78b2a7e699ea0f515b6046749d32419eb68ab8ff15733c36cc71f46f461ca0ada2e89f8abafa4e98a1a32ae6187dafa0fa2aebea661f6675b1061aae4bca996561c58d410ce87d69458cfb07d1af2a635eab96368c61cfb62455c63d6333aa1b9a25e69461c7db3631e625415b4bd3ad49)
(br 117
(k 9 16 0x1475d429e929576349e836d4117749436d4f1f628636cc318e14f5dcad8638a0a0eaf8a7aae2ee3eca7a8e6997a2f632cac8bea9e20e51c7a97306d97e43c97aae3998a1b61f41b6999ea1ea6186357130a529ba13f47455d7718b4cca38c50bba4aa1850ccb222618af84748551cfb08524aa79923665ed472a653ce28df97a37464a8e4bc192dfa7ece8ee99d13f28ed6863d472dd616140fb2dcbd0b73758d1850d3634f907dac21b135ab0a9e0e2e0afa0bbb1a5f54f13f3152518915730c674b09f60d32f5254f58105b9a617d32c5b98a31a314db0cb2c416e2ccdb0cb2faa186598618532c9298a0f92faa395717d24a83850c612824947d96e43cd32f42cc2fc21ccb2c46d85988b0f5254c298630a6282c47a92a5b9ba2a629e18653c998fb6948e9c12be5b865854d252f4c510f0c341cd317d172a1992b7841d8d27a1622dccb0a71961b641c7fa865e8c390707f9962bd4731451c5e95329e314c705394141ca78a094f43cd314330256ca095318d53c4cca79ea6e89994318553c50d2532593)
(k 8 12 0xc730a44c3dca50c730c1967b8648b36055b61547282302a794b18d27a204c294a639fe09b23a63da553caba3a5b94318519d694a1ab27b9aa2ee5acaf8ff0a3176b785b95e286a79aa0bd53ccb3dc2943dc9f94f354c73d429e7a8af18a29e6e9e627e504ac8695331e617ab5a9e18e3545ca8e28e29e62455db31baa587a92e23a2967a976628638f90c709998e9f892a9614aa78b70b91aa3e4af3d55f0ff0c917a2e452d2553c186cf9760bd3dca7ab2a19b61860c5185374f31b630d4f2260c6a9e799721e68e82bdbd0c69b65c8a78c6972c0831692a7e8e9f212e18a36d3f2a6079a9e9f8c352c644a7abe2661baa786aaf217a5ca8e24a5aca794328e5b8bc8a598630a2f54f47c33657cbbb0e186d881acd518a30d6b0b95e451c2fa3097a2de558c34cc2f40d56cc5eabe9f953495073d4d3)))))))))
(br 135
(br 162
(br 133
(br 116
(k 8 14 0xbb19e2ba6e87d2844cc1e55d3245686596a4d89e85a95a5c85d5532b255c55c6596a0c3aae5d8b5b322faba85db1a3c94a0992d66d8cf24414a6586d8264db55c4cd590dd39c5cd5d1732ba5ac5755732c17d2e4db196b39764e84c84e89104396a505930dd0bea925cc9d5ad3104290213a4a82ae4eafa634bc9813e4b934c1a6c38b9865ace5c53329e0b8aae6749d1bab582e4ad5e4c11870e75cc27a5e56518d15a99aee2ee61c5045ab260b55dc9992eb185e49caee61cb984eb3aae94f04e864dc15f577067aeeaead6173316be99d0b59a61a69c8bb9c625c6596a0f26045d8972641f23057d53c1b46086095abc82753f18b33c32d7316a64d5d55caf)
(k 9 14 0x528c304c8a72ae1763357714219ab3ad6658619aa19697869c27d67334176b389714f2dc5acaf3542dcc117d0b398629e5cb621864c85786599a2ce16ec597217261ad6172c3866af2ab861d7318762c61d5b29e55d3936c1ba548295573346380faab99d13254aee15229e19e6199a5e42bcb52b431c302c08cb2d4c91cc5ac6490a17d294294dd2ce548bc8850b590ab38b3b3a33aab85b5632ce55cad3352f18714905696ac08b39572e266a5e1992e26695732d7515b1775ac5dcad98b55c5dc57a9e1462b6b28c5ad62eeabb0e9c85a96b1932d62d6bb95e4e406d4e4af15b2d55719d0af55c5aaba18653cae96b14e10e29c2ccaf2d6c3957334d538c3266a8a097918666819a4398231c30d770a79965dc6d96e0cd18eb297331e2bc5745cca118b594316b295ec38594c79731f461aee6aad62ee3e461c618b713d3546598218234e2b6c38d633abb8538b70af61cbbb162b629ca116b2d233aae8b29f22eaad8fa66a722ba53c2e67c98638c11664c7918227432657946244272609866a8608890a70b294e8f8b6942c38c58c598618650ad61862854f2ba0f930d7909d0a31773e4af0a30619f2bbb0e0a33e4aeb2656c644cea7e5d47d335573bc2e42d5a50a72f24cc179665752d5930b90cf55c55d872ecae861ca78bcaba57a7219e2ecdd0b9aa62d2c395b29e1522d42d4951af2bd5709cb0e53c91304e7))
(br 154
(br 156
(k 8 14 0x1732fa18d254ce86d5e4099ace31ebc9cec69cd0bc9532ae739596748d0ef0ef5e4302b997d2f217329ec09871775e4be899b3ab39ce569823225ccbe96f039d7d17730d3330eb396b18719d266b98578bb9863fd8f342644ceb0eb3855d9d2ded194f18b2ceb58ceafac08342cd93b62c685872fe3a6b986fd7f1c95cd9d2faae9ba0a99ce2a69daf215319e5dd796442f2ba8b7ab2574b315d31e2a6c3977075aa62a6bb95d5e5730c38cdae63fc122c09864987fb1e1a12b430e63c7913a5d4b90a93745dc64db531e5e414e6186195a0d25cb1a609ce31a6455759ced)
(br 171
(k 8 15 0x19d5b49116a13a5c8b38cf16a344ed0508b10d32759d0b113a3885f8be95d3220e63c9864c86d8cf0a30ba5d8679a6549ba0eb324e71322a57753c4ec3aca957434c2bca95ac3e4c3374688ed0578c319d1dcdd1da33a6493a1ce3b4b50b69a23b4912dc33a3e47d0e72ee19eb59ba0c32ee3e473ada5a8b68b50f96748d0c919d0ee6eaba1861c6bb96b2bc73873b360b7675770af57422c7c98663cdd04d0fa5a8b91e40ee6e93a658718738db15219b36c73a9e274dd04e9ba6180d339c91674c69a226239cb50bb16730c30cdd0b513a24469b261522e68f8d0ace63ccf0c323e18669aee7695a2ce6345ad590619bac083743686eb9ac5861acebe86d5810c35f4ad17f0c6ace136b8b6a76859cc3afa34430c6eb0211ab5b3a0f918f2eda12e214241c61cb5a6259c68da16043027692e1d620e768db1a211a2d4f964c30cd08d11a13b56f5b4c1)
(k 9 14 0x7382eeceb625e4850f25683ad6f2eeb689d0e30d12949886189d2ee2a4dd0694a95dc7b99e0bb152284ce9ba1bab388516a7cad613a344b685cc9d0a51811b56d36c5e4b39773b42ce6db3a1862a4dd3042644e8a90992c45a821579152688b9857873952688b50852e4264c59ba15e2a466c2fd771775ccb59baceaba33a2eeb98344769755cd8f0b9982bc8ae97762c5ccbb863ced5e41a2bbb3ab58b58c15fc1cd5d4569da3743dc6e8c367431abc8758c3674c15bd590c31a215e302b59ba226302b586197366cc7861aee768c398f1ab0c133a31ed5af23565e5b119d61ddb3562e53316a2dabc8619ba2e6644ed1cb61d811790d99969985e4b998261c2acaf3443046786086d9765c9dac98d899d574e759c0a5186609b633c1792b4ef3442e429c5b4b530e60860986326152469a2738bc8b7ada75854aba18231c5acbf9912ea618cd88f99169c302d39755cc2e6604c15fc66cc8ace2ea1366cd79302644b3b0e6d8182c096f30c5486097226ccf3b4362ae8c58ccb3ab68c58609421865b567187675810a9644dd54d07)))
(br 119
(br 171
(k 9 16 0x136668749923542dec9a9e14626c1345d922136609a219a768508cb0b734469857466a3e5bc7189a1aa1aa564d31c62b2182bc99a1a6664ed6e41368f8609962bcc9187322524ad2ea175335073b4d986894933257559071181304a51990cb4f45c992e9986bb830c7cae218b3e57d0c31ab53c64aca1d60a330c669f21f25caf218b2f268b1e6d834cb90cb1a262c9b07c8ad62cc30c31f2b986acd32b61865d86a9c6bb85782b5ab1da274c30d11824686586098638d7f15b1c63821867c8c15f4ae8aeab25cb6614e344718609dac79ce17d17929c688ed64c35e3e4bbaf2322342bc8bbada595a305b5b9162609775bc3057f30c5dc63c30d6f0d11f2c9af231e3b4e90c31a2c58bb8d7b261aac5aba69a760b134c1f25c8a3136146579b61620a93e4b90b1334334d50b9146579262ee29e6cc930519760d128cf72b6b98bb851ab6182b7b265b8668578608b934ca70d538c17d30466b82162274d29a6b789c8508af3045b9761790fa31a19ace93a5b4f909d4c43463f866976bb94661ad61923543e46684f9d613e31e668d530438ca51925396b0f92ea2b45bc3e53915a4e8668838ba9f24e9aa159274c1052cc1354710cd0d516b3346d982bc86bcc1324c30244ad3346a85695233a4f44d8c795a1b6668b894a5b4c13440cd30d0717909b61cc696b2fe5cc6d571199604b698213930c5d8d30cd5d439c698c3305771770c341d913b553)
(br 156
(k 8 12 0x16516562cadb0e2842feb295e1655fccb0d79a561c30d9f34eb9ad629e2b65ccd3afe738538b28ed214604c333a302748b2af2c3841d795cc930ad19a5cc5383350730ca1182bc95b32253ccf830d075cc182638c35fce754c5045fcad9da31aae8bfad62ca5f4cf96b34ebca761d22e441c6095a26665826c7487493a13a5ca666d8bc8b995e6a83049b17234ced0f91dab58ad856c509b69987d153126538bc96e2f2768ad8d0b165e56b3358f0b58960cd575590f92dc1aaae8ad0c30c32dcc799aa082e4172ae93a2ba658ad3a41ce619822ba6a8de1961465c85b8ab1966a85b8e699d5cc5199a16e564b58b917d3e4c316b38c7d056cc71822f2699ce2b65753b3b577)
(br 116
(k 8 14 0x17215e61cdb16233a648588c9172b5aba1927682e4d315e324604c72b41da54ca7892392ae869ca499d7256b2e65dd772e6bf8449075ad5d2965bc2fe7394953c25c2e4f90b941c75aa6d88b8992c9864aee60c7d5fc54cbfa662ee60c5755b083abaa9b0e15d1f57907d19d2942bd5d5ac176b5916112294ed6649d061d832faad819634cb9192aeaee1723ac25cbb8e72ec2ba5c98ea985e4c697d64d4f0649762e43545cabab581da5acbb2945c8b7863ab65685cabae08f20d35f45646957d5ac2b24ea663327692215a1b654c73a662d64583024d8da5e4295713b4c1)
(k 9 15 0x73b662ad8f52cad96f0cd5dc2eece8c31536341997747d0b295b2a6eeb3a6686895a6a856cd50cb5dd6d5d43e42c47c8b70499f2c799a2745286982144e9a655864c832dc61aee09d4c4334f92eed385b97714a6382ac8d18636c21430cdb5b44ec9d17732c196469a21427685393b1532ca2ca54cf736c4ed77041aca28cb71872ee6199a608c685b5c116d5e4b784689d675a51a719d61cbbb260852e461caf5742bc30e578a62dc2dc4993b29c12632cb715e31c7d0518fabb824cb2b0e2dc63851aee6199a6aad60e74fc2fa564c796536c52463d650ab16e65aeeb785dcd599f30cc798b15d64c344b48ed2f22f2ac95d5cd3b0c319d5dc674d504299a17ece842842b3a688b6824d875ccd55745b9771b6668c709b2ee6586596234c2ea669862f218616e46b3a68a920c3334574669aa2c419a698c3304b784885b99a305935956b0cd1725d42e4d50b2ad6608d998f2b461c8f0549da304658d513b2d6669422e61a6b59755dc344738b98d14ec5cc2ec9999a24c69ad61a628d776755b0c316f2b4688674ba9a22ba6a82fc85334344334b919d27454af22c83048d13a2a4304b11aa31e594cd06d8a3334758668a92de61af227619ac78e762c6b0699ce18b1c42b4768a92babc8ae93a2ca66b0e292b791e14a28c6d8734ce99a2b4334a930c2e66d85ccc099a6198231c2ac5bcc3354a154d07))))
(br 105
(br 182
(k 8 14 0x1561a2738cc8ccb1e332bb8659f26a854cb297719a2f259ced1f26082ba9d866aca7b85c99638c2ba21499374d55ac24c1222e4ae9aa26c1226d8b70a75accd3dc30c19a2a4f92a630d9d0af59cdd0c30b7182bb861aa6758244214c11365a8598852641666091a186568174c111a2b4a90ba96a304b905990e35a5c8af1226a8ad9530c9b56b382dc538af2158f1932eabb9a273a0e1860c35bcae96e1aa648a99811cdc52ea1ce1ccd52d45743c9720b52a63995a2de2d476869599354911821962e42d4769321673b4ad0499121e45c89915a6a816b17436b326a8ad1a23b49109b0da39c7697106d11a7c9825d85e4795dce31d65a86aaba53c9f1b62ea2d429cd51827c8c3177182768304db1da6899a38a15d1a266b3a19e2ee13229ca79f25b9ba19e39cad0bc91f714ed026ca70cf16e469d61bf2ee2e8772ce7683797739c26d1f0b7374c12a557)
(br 217
(br 156
(k 8 15 0xbc8daad25d4c8883ae6a984ec29cdd15ec5ad62a61655e56b3222d616e658c0876b327383b4e76455b1072d656d735dc54c5d4acb225cc6055b0668ed56cba84aad25957963c1aab58539862dcae8334b509515254cc10c31ce838cf5e4574758e7186d08db1a556c39c6da0ebc99d3221163e58b23c332be8b58838ad5e48b1792b633d5d09b3b4e955c5ac645693165e54f15d0cd15a7185697d19d574679d20cf5acdd15d0af4cc2b4668af5043749936c35a5697d09993a5e59d2ba7385486699d3e4c317705495a618dd3b567)
(k 9 16 0xe70ad1761b633a7c99a6a8568568ed6042b453ca089617956cac94f2ce5c8259da15b5e42e5c157416aae8704ad1795748f09b09b23ced54c1ce4d99ec9859c9d0ee57467864d792baa9b3a7484e86899a3745e45dd673b49d8b3864cdd0dd2ec668b3aba19abcaca0cd3dd7318b33a3753b3540ed1bac0b8218ea98e096708754cbb1721da6782bc679762e4b70b9b0e1562dc26ccf5dc374ceaceae9d21c61f27b8a718e1bc4987c8749ba5b996b5854cad073b26468539ba16909359cadb2633a64d6b2741626e8b91532b58106885e4e91824eb3a0c9af25ccce91ac68578b737414e2bcd12b42dc6b4ce8e08da524ad6048516902e4e71865682e4be9ce4eace0569562bcad16a738c313ab3aee1b628215abc9ce5dd5b02e4e95f56b18d33a468679771866e9762b619d54cb8867579302b3856afa0ad6755b39c634be9f22ce6e9521aa2ee2d4b719e2ac1f2479b630ccd41c16a468589ba16e568ed1622dc619ba2445c8c917d2d42dc569dac085b87394e36c4991f1da56c9d05b8d52746488d08d1da5a8b96942d45e4c117d2f229c39c6a96a30c6895a0ee33ced16b182344768609866e8488489aa1ce354b51da0c339c76982468b5846a7636c7386eaa630c254b9274bb0b104692a6a82bc993742dc7485b8ee1161dcd511a0eb3a5531b12e49d15318639c6787583b9d233cb71aa5aaba1a23746583b4eb0b53e44c4dd0ed33cb707699e3743b4e72b411ab28678eb0e727447c1a9da2b5790569ce3b57d08d15a2ce76b02374c12a423447cce8ba0dd29c26c539da1366898216214e7caea10e30c6da0e16e658539aa1c636cad33557))
(br 224
(br 156
(k 8 12 0x2ce468b38f21824cb3215a2ee668dd0568dd56cb39da5aca9066b1e5ac11ab38265672a4dd3e42ee5488131e6696b0cd5dd8d18d274684ad0c118f2b44eb7a2e631ead8d3ad63babb96734276af219d334274c11ba2b453cb595eb48578ce9873265e4e717755c62c2ccbbaf29d8b389db16b58ce99b1675acbbae6ae84f4b518f354234c117731e6e8578c3152568bb8a0b1e24ccd0d50b3186574dd15a2ce548b3979334db0cd16a304468b38c10992a4dd5ad65)
(k 9 15 0xb897716763cbe8e699d50463c13b61d5b29ebe96f2a618f36ca9ace15d5f5772642ce5dca9b32768718b9ace5cc619773b49d8cb0cd5942746896567459c988c3374c119d1cd33a7b8b39ba196719aa0b517231e5749d1345746d05793ace83e4b109d2d46085a8dabe84d9da0af2142924386397726c574af274594c1374e95ac63cb28c78c79ce11363c669b6b38be8cd86889936c61acab785f55d2ca2fab3aee066ace604db0c35bcbb86e8b93023344db1ea98b996f1692ca0d1595730d15bd8f0adb0e59d7d0ab1862ce99854a823441bad0ababb8c098f068ad230e3355d3026daa6ce8cd856af25a4ae96f0569ce31e6dace17926cc58eb54c574b39535dd93036d65186b785f55d5dc36cbe8344db63cbb8cf0e72fa61861926b383357915d24c1bac7b0230e574688ae96f30cdb54da705249d36c26cc58af0c359cdd0b50bea924e8b909d1ba579d21ba46810a5b9ba36ccd5ad070c316213a2bc61830dbb2c4dd1a20f25c82dcb59d25a82dcae9ba0f26a83545b9ba618d10c32b4574b9182b78116d88be999264dd16a16a16a4c826b265746656b274b11727489e85ac618af57437571274d50c993a5687c874ad6c08bb89d15e30c3e4b504c8c3374b10b515e6a8b9153102568f23985f49d15a1d22ba6a87484993230cb50c30c32d4ad6641b5810d50c33745c86195a1722b42b4b50b506d2b4993a479179116136b58d10f930cc12ec13232c1943896e6e833c4e9d611e738dd3045695209d95327c2f24fb1e3e4a70d52d436cd133557))
(k 9 15 0x62c1ee60b3a182bc82e44893215d13a7393d17d31e565772d44f4ed0bb93a304dd1a718b292c389d8ae95ebb8cf09d2e56b0c109913a6eb3a748e684eb3a33419ace97357413a112aeb3a264609ba05193a748dd64cd504ca765ac30c6887687696a274274dd2641cc3e4769523745ac5a93a244712dc4f45d8498e723439c9d0bc952768549ba1a211a224269da374cd304734644950950c15e45e4f9674112ce8955746e9aa1712fa5dcbc87c85b916b585f8911762e4992747689d84a86d39c2ba7389ea764f8f92d413a7698274aae2de66cae8335653446194115d16a58cad822d9b28230d6f33c58c61d5b19d152ab9ce04cb0e0dd26466aca504db1912b61692746748d5ccab9cec783184e8b53a43ac3a4af3744c8e95742bd330e92d46895b72c56cab0b52826786e9862fa2e64689d3224f44cd9d19d56ce75dc264548911822d24e8618d13344685785786eb6ab2b161b6478668f75e433c5c9d2b5a0e2e6276b28ad8ae9da5f4b485baca19d664aeab2bb8b98b9b5e2eec5876af2b584cd732ca1333749e8b99daad96b316c7868d773222cac58bbb022b2b997d05c8cf3a436a6e85aabac5ad60c11d24e88d1773b57955c5e4be9692ba0953a4dd53d39))))
(br 182
(br 171
(k 9 15 0x1960619f2ce99a30428c619da1321a22e2768cd1ba60865aea6d844cb50ad30c5786e9762f22e2768d1304e70ae8d113e5a87685699ac68508990cd1a2569ba1a12fa3b4a793ebb8bb922718658d10a56745a8b59792ba30c6899a2922d44895a1763b432ce708b0da5c4dd0e73e43b4739a21863accd3042f21c6c38d163c1763358732663c63cd28cd326bc95d15d186d09260cd12628cf70cf1a22ece35acd52343442646496a1a21965a9ce3b42de14e5d9ee2d4244e735428c39c91186bb8658f9284619aa2b45c8674eb19e648ed1e43b4224ba9d61f26a99a1123445682d6988b5b1663dc50c398617629c3bad65759d0cd17630cad0579711f4619aa3c9ba08d2ec4b8dd0bb1b6b89821b63b51f2dc5745d427cc109736c23e5e5991991b66099a768769a20f70cd36c618f20ed186cc9711a24c4c137416a3045d8cb4bc325530ed33c3362eeccaea1da6099a182334db3ac6743b4ad1722d4489ce4d84bccb19239c1c6b597933c618b50b70cf41ced1670b75e4d10c90bf37430c524db3447182bcdd1796acb19964c830c7d1b616e33236c264e319eb58a999b342ae9ba19636c7595d0cb38c6199a0dd1c61c6678fa3345288d3459d0a799633c5d8c31720d136c1b66897d0e71b6c39ba5dce31a130e1ce458c327e7695a09b23e6d8bf1760ee47c2e4a133c2e4899ce1ce334f908989339cdd0e71b624c2854f04bc9332c6d8cf5e461833d793b4eb304a9)
(br 181
(k 8 12 0x324244d10f70f741ccd09909941c10a508e09317142a44cace658618bb18e3dc3e4a52ec2bca9186838deb3ee1afecc9776645db1e326b38a49812ba59cf732d9d3741a29f987187264dd31a30e63b3a5489f9ee978668b90b5324244d104299626432d9d0990af32cdd2a5670244d10a3334694694dcb3219a374af30e54b3abb9c6146192658c31760d13340d1214f726c2ec6189b09b344dd0dd2ce548b736cc113b18728431d79061b0231e97ace182704b70c11815e4b3a0e29259d753b43342e42142bd5d23436c33246996668235652a659cbb3dc2dcdd0d131e1a2b397738cd5)
(k 9 18 0xbb3458f07ca825a8c799a282cd8c795b60c50499aee16339c334f9355750ba96a335411c637416ea09aa30c3dcd10b51aa34225c33ca9344e71992d2306c98334c9b1e98b0e1ee0d1504678c330e73b160e74ed7958c6742a4ce99a0cd674eb0bbaf2192c39820c758cbb9a230e2fe33c608488ab4fcd139c68c14e6098b0e89b938254999674688c361cdd0b8a6233a9f8c7b4e1c6bb96f0b764cd55940c33ada30b49a27b8e71bd31e5a431e73b26bcaa618254cbb8991752a606796673b420e763ca9b32e9860b822a6bc8dea92768ed9932821713325d4cd1412a4e305a8ba99a31c13264952718f961c152578609ce32c7c9a22f239c63d873540c764c609ce604ed0ce8c10e762c578c361cdd59d2f0a51ba1b6668cf065982688264998bb953574529ba2e436cc10850b290a5b8669822b4294dd344f70524ad1e4489412fe2ced385cb3638aa99b634434e8f8d5b8a678499c523e6195209b31d75030ca92b4ba96a0bb953292baa3e668b38cd953276bc8a9b0227609f33454a3ecc8605535c4689827682ee5b9530b196ec785d9262a6559ee0c792eb19b66a84c8468ab2dc599a233c5fcb996732c6189b2d43443546896a568c08ae90a1e4b906896a16e6a9221722b4204dd0b7354bb0bb19636c5e42cd711a231e4b830c932ec344ed234344b730407933ced0c99b65c8dd167091392569a2067ace898b926623ead8d39862f2a998211311333c4ccb905999e344af11f30d670c99826ad531535cc2148f89b30eadb8a15a0db54cd10d123416763ca9a266eb3a549ce0b30a95e4ed19d0a496aba84f95329c54876982668ae972392618ae82dccd5e4cb0a495d1521824c8c3674dd3ad07)))
(k 9 16 0x5ac489a227a0cead64299a274f92721a23e4c11653e44689d33425eb59652a45a4ce9b126622cb189d32ca91c43eb6283aee2d23452f17757414e978548d167565068b1e689963e98b5ac32d7725e7c90a2662d6429ee125b1039ad6cc883b020f95aca926418e4a8f90992ba2d65747d2a4574a10b59322a47c93a9c8618b59a22b2186b5965264c13741123e89d0b595e6e84a82687c9791f4cd0c10d12443e4cd67453c28d572742665aca795e304dd0ab95e2e55d3dcd50b518216531aab8ababa1573048d0a913f0855a53d4bcd10b51392e49d05107d2a4508810d11521829c91a0a71f446932044d652d2979a22c69994f054a7258c57aba42830c8d15d2644d881274dd0af15d2d44e8c10852e4489aa7383246e8cd58c3245a8c10a91826eaca0db30433a4e84e95d1f4c90a915d1c45749914f14e608c337430c6099aab8618619820851524c81f577574304c3374334b916a83829e549ba2e45e4c14e4eb13d0990ae9732b6638ae9969e8284c72fa15d3acc915d1f2658638cb4f47d2d46e829eabae2332ad85dd9d5646b42044cccb5dc7394119d60c5dcbe97f3061ce5dd99264704d55742e4284d55e41baae8638d5704bc8ac8a0abace9491f2b593a16a374c13a42d4668c10c110a6882d5b115723e609396d42b655dc53622f2428e92723e8b88b890a1a26095d059b5e644575c10852848f9526e8b98548549cebe868aae6445dcc1aba2ee5bd814f4ed))))))
(br 156
(br 172
(br 118
(k 9 14 0x16a2ea5e96b06797a31d7717305999ebb8c3254ae8645770eb5ccb384a8ceaba15b5dcbd6944345dc6eace6185e8bb966669a618e3325d8e31a634a3224f5992ea332c6966332635670a5182608c71d62ce698698c12ea6189d2f41f44d97a2dc4692217a6099ace8638e30c72cc2cc6796a1d66985c8d316a274c34343329e85fcbd17f19a4eb3aaeabe08d08d03eb3a5e9226685e9860bd31cae8cd2e433419a30d9d2fe5e982778b09a533209d634cc8c69a6c883a4cc90d635b50c10b33ac684d29869e8d78c10c30bd3acd30dcb22ccafa0b9434b98bd5d45d55d5ec2e46956139a79431eb0b6a302bf85d4790c721431c9d0b334c15ab99ba26431cbd0bfaee60c1b6bf96f2cc31c31da50bb89b30c9d0c318e59ae61935fcc197723cc16742d44e8de869b3a2b49109d2e591039c69993244bb966322758cf1cd31a5a8dd09d1916f4ba9728685c85cb7a0deb027f98d3046986d581073b6ac6848b221561e42b491674c359d35)
(br 167
(k 8 15 0xc084ec34c8d0609aa31659cdd1cd3a5e9254794d2874b6627e62cd31debb97f2de57dcd2ce5e81836acaf57c5b8759a62be6d5b34358d05a5b32ee69860abe13a34c60af6182858748dd17ad2afa1d96340db62d8d3046f4d29ba0d3634b3b229a82eee6b165fc2f6c6b5e5a4de8de869b5ebe8c186a8d362da55740c139c638cb3a44dc5dc9d2d65087483056b2ce182bb8609bad99a613a2b438c4357717762c13a73ace5e8658e32d4142de89d375350e91c934273af62ba11e2846bcc591a5f4c10d30c10ef1c6b59772845dc6d8d562cbd0519821b41965c8a32742ee5eb561824684e8c134ce906d182356304e9375a505745695e6a8699721ce5a8748748a139cc142d85)
(br 153
(k 8 12 0x598c8abe2beb38af9675ecbd38c2a61c666966304d31a515f38cd508f18656c23c5ccc294262cc119118231ec297218f614b99aa17a62cad95d334ef0598af1222e585069aceae82d2ceabe166675770b30b70c74d4274d35dd850b495e2e46748d18d33a31ec8a6a31e644c699d34d672f42f46746ac46ae69a826a46b3a26a1a6bb97b2f5850c28898af5ed672be0598e263c2e50b615776346146156733abe9827384e8bb9910d362cb3b1a332ba839cd318e13a65aee59d8d09d09d2b59d6142dcbd95f057abe3bd9d2f42e434cb397339c6859d0b32d55d3a413a33aae97b69415e5dd7b614334619a62ce3220c15dd9d6645cd5d57c1323682659d3224e8b998b09d6442bc4eb0a50830cc2ace27427457ae662cc14d4dd)
(br 146
(k 9 16 0xd98aa21a342ae91a21a34230a7b91a5c85cb4a316142779861a51775d431c851912d433abba6a5ece30ab9c66989a8d336caf96656c6382849d30c618b357c9a8b724467430d912fe2cc9b0f72e42cc59d5b18669838ac097d59c5fcb309aace0d259cb36146f4d2b220b324426b3a579ce26a1774d455cd362c4357b05b9352459d0b516e34c4886d2cc2dca13ac1a61424eb3a62c34ceb0c58d21f4af3bcbd042d8511a15f30c5b97a11a2ce1662859d2f456a6a73826a5c8bd39cd305e9ce6a85789185eb1607130c4a89d6748f19d284ef0ff11e5f42ee4a97b4f45ec5997a7598233a31e64455d8b2be59cd315f2dc674aea163322fe5e98b0268590fa5e8796742355d062cbf97ace8ccaba644a13bccd15f0c75ec57c2eaadaf65a8ae9752fa15d5cda509d614b90af9fe664c286397726cc10b70b7304304ef3ac11a608b390d2fa342ae972698858658b75eca50e72d65dc182b99832dc63cb59a60c12f4ef08d13d2045f49517316aae98542c21ace95d34a0b9574304bd6855f2bce9)
(k 8 15 0xd3222c5982778cc9853a40d53045cb16332614e918b3dc8d03dcd3172c28e915f59c1d2c2b7a30a2ea7784d5912fe1dec29421de27e7186999e3058b0c8b4a614af9d2e697a0bab16645cd18d18b735991af332b299a0951993a436aafacec6859c60b1a5e8304284c32dc3a4d3614614b398b4d4dd0c8b1a0c36355f074b1a38d7b06a87496a30c5bb66c286ea6a868d083921ba88b1ac58d2b3268434cbd97f6bd3d069d5f336e89af13d684be99959c1aa3426ea7a1d2d2ae61d93a26cce4b4e3757f1d166cd7b1a1d216b2eee7b166bd990b2aee2eebab4a10d35e33474b32332c5866aea1d2beae62de1725bc66aae5dc32c3a59b5cda173434cd281e48d02a95e5085ec8d2e4d29aa1d23bc59c9d93a34cbd0e49a61d2859a52d46cc5eda5375851352be1a527431d5f1a621499075abe13a22d3528439c1a64e9325e84e830cef11a1de8594266834c1c5a1274e96755d)))))
(br 157
(br 174
(k 8 14 0x39a674c286249d1426e832cdd2a4374b119d3b434ce90c33542b6c498b073b12c28b7b3a0dab497d3142843b4a916217d39c768589d66283acc53a464c619aabc85e45bb7a5f43ac5f4e715b3a25b8ad851b16584bb1bd30cdd018abcb7a7385ccdd3dc7782f254b7a2d4eb32c1d6bc8dd3a43bc2ee77b7a1de7b9aa3e8614973bcc49ee15e2acaf2a45796662841c4c98a5d9ce3b47584fd85342748739861ee18a3bc7b8ff2741d24e95e2141fec28c52a4db0e907398a36c7793a13a7b8184bd614cb0e69852f2478bc85dd8523cef21a21a5e4e70a93ac30a7598a0cb13256c579ce1ce539661c164c275a53362f2d697d085684e934cb909f9d617756c14e59ae662c3ac5dced5e4d3018683af2674ed0d333267434d793ad5f216153664c68b4b161c156c2fc6d8b762d9d07d18a62d730ce96e1f4ad8629dabc85e5690d32e57d3bccd)
(br 178
(k 7 13 0x6e9893320e9182375a5674c6ba20a71b6c3839cd19861a66e8f71deb58db16b30d8b02b46d3145e85e9821b60fa75952bcaae5045045e4b586d8d361cbd1baadb7a2f22f2d685b97d39c68c2d4b5ab665818261cc32f2568e697935a614bd36c57cb58c3375810a714107598ae08a0abe43834cafa8259818a55db30d59992d55f3ac6daf242c5dcd18be8b72822ae61af22b63056b3bccd)
(k 9 16 0x2e4c0ac261c07496ead9a661d6f05e86949d10d2d4b90bd11661dbd56d790d685eb7aa0873af261c6ead20bd2ee61d5b15b3756b06047b9a639c6d9bd5e413ad586d9ee3664886d8d56f452a8218a3026d90b61d5301a6749724e8a085dcc495abcb7a1890916b569169073ab6deaf2162b7834c504db3dd6b16b17934d772f45846a8c48c536c244b5858972604d34345a4c0860561694dd53c3541b6b58d553c5dc838758cd96b302608b799a2eeafa9e1b61d6354738b795f36cb915f0c134d810839de42c3bc75abe66aa60eb10d34c6d982186769891a6758e70c336c322779dade8698568950ed434c12e45dc2e4c13545dc1a676b5e1dac3883abe66aaebc8b581a33e4c367430c704d330ec5aae3ca62d4102e4bd0bd17260aae0ef55ccd5e4624644c5b0e1861ee57cd51d639c6daf20cd2b4c599d0d36154154c2b4c08c114a0d51acb91791796d43bcad1ba6682b4db0529b66085c9aa1ee668609d647a9eb48af8619ba1826583e4a089f94eaf8618a734c14e60861b3a778b51da6682be6d8ed3041d14347684ab5a609a621a18221ad6b4a2ccdd0ed2d4744ee9ad335811ad0469aa36c9516619a768698d50e7275852e56163436c34c30cdb1ce6086295f3ac326614db1d620e31a6acc99ce5c8d68769663ac5a87597269aa61573046040dac098510d1bad2982a78ce9813143156b0d6982bc87396a16a16631467459b02698435a533a244c13b41b634dad2e5614d403497a73830ce72e412f2a460b7a7585c9b6bc8dd0b93a45e46199a0cd5e47396a1de64474877af2b58c89bd0e71a6bc834d91604644b0979334ed0739a630a31436d0d30469439cd33dc16ada8afb9a1d2859a5322c0836c6e9ee1b6608b4b022d2304d3794624624dd0ed30cbb8734c50c562485ade30ab48b483e8c532c60cdb16934d796f466c774ef2be42ccd53d7d)))
(br 127
(k 9 16 0x2d63743045e8ed2ca33c5d4cb1ba0e91d65e8bb9da32c594dd6055b0b09d22f2182b096939c584b49baa78738e9054b3a6e9655745e45dc73aba2d239c7595d53c18e18e22d1316673ab60eb53cb595b2ca608ae8638bd182ad9da0ce95b1f55d07d2ba30e59ad22bab29ba1ce3b465aba375772de111574658c10609b6b78ae9baa78608304db53c17a679da33aae8a79bab383ac6db16374c0aca0cf0db574bd076b02638739963040e71f55d30a6e8c08c15955b2a43ac304658eb19ead85d433d8156ced18116953cdd0e75946f47382a55b29e62cdd1723b55d2dd8905497567c1ce24a658cf5d5770af0c75d4b496b4fcb382bc639d232d4112513f0af635612fac08bb8c11ba1baad98b5942ce748e731a3743756517d16569c9b899aee4d8c297d0c15946e8ed2a54b0d29ad0bd26ce71da13f6058d1c63741ce608c69d2374cb0dd19661d7d53c1ba658718e91965cababd860848ccf3a45acc39ba1d66686acbd222594e30c30e72dced136638eb06197a718ba8c132c664a532c304e70c12f46789999d13663848aca748be9d137416a598c305492e15e3b8cb38c574dd0b73b4cd5dc5842a57d09b0c1584aeba216130e9e98d2ea152be94a0e71d2658479671866d8e32e45740eebc95266b3e1790c139c6ac6acc15a58d1110db19a4eaba0e73057d53c59c594c6af24cc21a6096530e664595cd01b6738e36ad2530ed68334c130ece85a8868ed31c3b5990d696a1ce3a4c72ce5e8718ed3357556c5946356b0cd1ce18e74a4a2ce584599da9f85a43057763470c719835f54f6055f0d5860b02bc98b0719723b56719d2ceba8758dd5bc5e40b93057957c3046e86d8b95e5670dd0cb1a5374684bc9ce60ac2a783e8b957535)
(br 137
(br 115
(k 9 18 0x2f62ba628b28c5312c7862aea2ea19d5dcc3aba5845dd571a553cb71614d40b4b665dd416142ee9989aaceba8315752d2a99571355842dc2f4d19876cd651335f46cc9a9890ab9a63157d17d5a54f2445e42ba4daf6187574a918934a2a6ba97d31463c615534d46b4356a08c79755e55b2fa2b6b4873da130e5fcb9aba3124d45e44d575614b48b9b1a575536cc6246855d0bd5f5570c715d26c5d4aeb666855b31e5a4b085eaae698574d35f45f4c117930a30a4e8c12a452d355dc59cd28c2af25845dc578ad9a661d5d0af0895dc75b1a18ab48c29821a63057d53cb915d15d59cba8548ab9a6305790bea9e56c56d5d4cc62453cad9a6a086294f2d230aad95309d55c61c55db30d3274c1aba14159c61cd2aba548de13a0bd5e4a9169304c30d98c4ace18a50569614312568bd59454c5dd5b5d47357d2445d42ee5baba0bfaae5745755b3156506cd793157d0d2aca5485497927a296ba82a4b7574244a7afac48a7a6a3eb7a2fe5dcc795b0b52e634a2d4baab6c38ba84d4bd54cc6af22ea322a985d55361d6715b2f2b48629790c518e56c54cdd61d6517913561d6118f1774cc594bdaf218abe815e3057959c68cbcaea9aa9618231a5dcc318d2d434c618c398a30e314b55942f5792faab8498db18d2dc6957d05dd7959d3553d81)
(k 9 15 0x264302ab9864cc4cccb0cb53c3045b9865ac69aae2aea78a78a11322a42dc3049b15256b022d2302b285689954ca798a29e2ae6199a1753354136c67834da50916244697b18a6a861c19e6056b37466aca17ac285eaf20b96255d0ab0575670bd5e5570bb91e5e4b584c95d55d5b48c56cb399e6985e5672ba2f217a2eabcb02a9a6a718ce8ceaf233a594b99672d62d6adaea16a53d7d0cf172ae82f45d4c096ead96116b53c1965b8bead6ab862aca2ae6f55d69434ac085dd4f2d618216a91af2ab85aaca56ca095d34c5f4679751c60cf5f4910a795763453dad2fa574b90ba94f5842d56574416aab85bad62f2ad85ba9ec0af6748ab9612a62ee594ab89aaa62ae10d55cb0afa26a315531752f4ad97214e17aa98658fa24654d4b2b6de8678b70a734ccd5e41bd32c678fa15734cba97215734ccd57462418234d772fa5b857b361b6c195353c14a2d4cf17215e628cb0a9867553315752b65945797a29e698658b71a65d4cd504eb))
(br 117
(br 167
(k 7 12 0x15e718cd17932d771790ce69862cdd0cb30c694bc9a660cb70b4b0234aab97d1892fa9b87baf260c55cb095d69cdb1810cb63430caf1a30c316ec19820cb2dcd357c24c9a8bd18d26a26a31ad597abc8aea22a98c696932262469aee60cbd98918aae85858d604c28304c505ca1a314d3306be8af85a4af30cc98aeb06126ad8629823365ecbb98134da51bd15d56c2b65c97a1a67685c97d3043e85dd8d26a315815e4e7)
(br 187
(k 8 13 0x3bc5795f2f45e5570cd9da304504504b519b2ea7692210d282489792ba5885e4e70c32ba5e9721c6a996ab095f3b413e2dcb556c3b49919d21a618b08b518d55cadaf2c09a60fa29656cb91572c25e416e8693d56cb50b916a2c256cc14942be11eb790d0fe6098611a2b62e4afa1a2be34cbd5040b934cbd574cb16104d48d2e4b50b917531e5285eb422dd4115b18b2c2172a9a6a2b65ba4a6bcc595b2f25f47d1d22d4444748b72fa5caba182302bc8609722f215229454cb912ac08974342dc5e89f9523e9da6782c4768a957443459b022c2528990de95b5747d0c0af621a609866e8678ad867b665a85b8b30b723ced18618609b21cb51c13b432d4117d0cb17f5954117d2d4674b9aba30cb31072c25f57957c12327d251792dc2dd5d12330c30d7d3bccd)
(k 9 14 0x18a2d26d8b299e9289b96930d3734cb524a63c4949a85eb12ba97318f5a553066a4a2bd610b0aa60d2ad23352563cc489785f9b6494c789299ab28cdafaab833c8d0fa35e34c36d572961f4bd0af17a2aebe87d314312ab84685d4bd6bc2f4aba1a315532c25c8a5888855cd36bd530a1314b099abc8698668c68cd55d7917917a61abe2c21752f5530ce97aaf8d9866abeb2a820b555c8885c8dd1f4be8312429572e45abca19b3661b35e55355c2f45ca221d237436cc5675bd062b8236677886869a824fd5f3355d0628bf92f21d531654dc5d4668c1196b08c693508b1a6b28735b93044bd3755c1cea586688698aa98c693527aab8335651114f46cd7556cb519d17a0b54345e98a3dc5953709a8d311a3b85d4bd31431e699350c157d0d54c1751b662aa65843145babe668594ba97a0b718aba8fa21a5a8cd56c7a42a46f565332668e68deaca694bd15343454d9d55d790ba9730c55e5531731792be5cce752c4bc18aba97941c5ec21a664c55d4699cead89a8434c124c5c8e75846642e6af953434336d2a7a37abc8cea6aab9da17b66c0bd34c629ce073b1e69b3631e36c17a629cec18628cd98f3065eb12ad85fdf72de0779827bb1e17a39c9abce2fa0b319673b1ee38312629b631267a6ea585ed231a51375959b26a0ed6944d5bb1915f4b28918629b639d4b63d5749581)))
(br 167
(k 9 16 0x34a574222c283e5575f4584be9691612d2609ce4885e8ab8c5a22be8d32f46e8f90fa17a1a6739223141de92982b48738d357430a608305112ac62af2de82f4c137a56b1a2f4be9822fa5a8c539c71826abc9827680a1434db3042fa5e9a62fa5a9f20a131c584509826eb0221a135585851855a4304748c99ce38c5a4d35f42746eafab58a0ace2ce326abaf230a3125ad251795f56908f189354c18be9d23146eaba30a10d2fa92873b0ab48314b499155d6b2442faabaee59d890619bab59912f20e318e5e8d51bab48fade86953530617f0d55dc6eb1260cd0aba635d110b05e8f9634d0abe0c15843e55f4d468438d355dc3265e85a4bd34d6b0b726a624bb859d8d5acdd0db0f764c778dd99339c74857cdd2d27186e9a6be85f4e704d4c12b45e90d1f26d8e360d812bc15e18d584e90579d23057d32c28cf71da157634196b4b0a5840c12de3dd9355c32caf5f42b46e834a608c230d0d17d2f4304c517d3a4694ed604db05790b63417a85afa17ac285ea6a1775f4659812a4e32942eec28b49610db59d8d15a1533dc71857836d693dc5a4d361425d792f417ac480f65e9b6778658c29b6093304d30c15f4e90bd31a4d4be9c627e30430456ca927e6d9dac08c295d1da15e2a4e344428c858859a630c31a4d4aeaee2eebe9c617d1de698be9c6b581693056b6345a464c86982be93513f574db55c18a578ae9ee2ba4e89aac215a504b08b0b0a1a625d5d0894357709d15d2a4434d356c13ab38bb8c49a660d5d3022bab0a7e0bd21a5785b98e0ad224d318ab481863dc9d15e4b834c8f21a13a34d672257d17d1a12fab09690c54d411e386b39795f4a909d152ad982739722c21c612e5e4ef1670e31b62f261aae445b30af1a6444604604e361d5f5f408a435690bbaf259ccb0db0e32ee8586d8d59c6af8608bbaf2284ef05c97a76b022f23e4bb8869dd216beaaec685b8ed2221b355d7d574cd)
(k 8 13 0xa08838b918e2ec182678b326c2045e4bd17e2bead95d48c678ab2ccd30574bcb1a5f4d32a430c2fcd32dced0b2986574dd179366bc9411dac68735c135a2cec6aca1694942a4ed246ce85fcbc99d1fc76987574675750579523b4c3854af2be8ba8ae9662fabc8ada662d6a08559532f221c888a317955ced34ce30c5aca1752ca5ab4616b1f58717d5e432c51aba33a56c5296b196146ab83587d2bd250bd30d0b15b15b15b674146ad96eae97d16b5d45757915316ea08575231532aeb58ab96e2d65857916b2ba509860b115d2f46cc60986b5861c9f1752f48118d15f59454d7519d2e6ae96148c5cc674a31865ba4a1752b6574bd0bd604674618b755c1c64f8ab96e30d793b4ef)))))))
(br 102
(br 119
(br 146
(k 8 15 0x186181574b09654fc59553054c5d4b293eabb1660c36c4f8c5acac7a962caa085d45d58d57cb79372ba282a98c58c5a826041824f8c5a462fe619735a43b5790bfaeaaea9601e55d2dcafb3a1752d25e8af62c5cca14fd7718b05eaeaaf8af8c38d32f42f58f5a461d8348c5b8b9ad65a5415d42dd8d6742358157c2dc5e8b9abebb8c0ac216eab9654fc2dc2dd5f4cc16f41cc7a665dd535b42eac78c797733a1860a1664688dfabaceafe5840bd5a43425e9226059d2ba6958b050b025757952c6bcba9791dd62c063b3230ca1164b8b3a31e0a5675991af5c5810c90f22f26743ad7330250aba9bab215d5c430657d6d12317eaeb022ca2e21b6b295f2d6575813142d2ab8b4aca35a5c452b021877755d62d4f)
(br 186
(k 8 14 0x2da0a499261aee11f57c9f88f8c1a82bb98b3025643469f973186ab830cd398f5842c56b08f98648d77524b70c79a630c31daf2c2ac8acb3a246246b58c3aa6153366d5986bb86196b26698854cc7162bc8989532ee5acbcadaa48ae9770b0b5e0c33b42a650a665759d050b4ac58a989f33630d79565370518af1d6c18b58d11da6da7e838c595b332142b88a597357456d79063ca99f2a09572b618729c29c1f4a30a32856b15d14262d33069abea0a7eb68ae89b94630c5ac23e5196ea0aee15e2c4644b89991f457ca72960d31b6afa8219d504b6986989aa1771422c55d17718618651ad615930c5fc61aeea585ac52ab2186bb94b3445acaf96d2b29987585baee52c68463cb718e186bbabe2f2b582ee224f9191089674bd0c5664b8abe2ee31d6b0c352d31504cb)
(br 171
(k 9 16 0x9fada3e4a481c12a6e4936b69713041467c8c39863b42a6b698216d30cbc95ace8a798f1da1f2beac20d50b59773553f13f1a230c26cbca7660ada19334630c9f82dc61aee42d6b17954d6d09fadab882dd7718654d49675990e313b29c4ec304a98d327e6898708598a5dd4f5b41a34ed6d16d53c3054b30d690d513f13b344324c367453d870811a2315791b50d1674629820c9af29d9772b4c785ad3f2965dcc58498d1986346689b10d5193674608c5053b2656af29db320da2a430cf90ad0b729c52cd789130cc10b1585815945c47c9b12c214634cc115a15f4fc42cb729e52c2f2c9863d7934cd185dad69d94e27e2da6d86da9e26e4f820cc11692a6568d34ec0ba584608ad20cb996e6882f27c84eb461a6b5b3a2b2d78b714a478a13045b5c91652b2a587ca9e2e23e43ba2296b2f260a6215a3e4316d7ab29b89d8bca6e5c56130c186ac8b72ee1534ec52c9d986604a79773044fc30cc15b4ed6345245dcb70b74ec1652dd5b09f16e5f8498bf2b66589b93f28c2a68389dab62765b84989d96e5f8bace826d771860b164d3b0b742c4ed9b2a6b082c25a4a7b1a17ece85a4db62c6cd791595dc6919317eb8849b0e29e5dd5b3555d)
(k 9 16 0x2765a4a78a798e29e7b8b4aee31a998a984c4c0aca16e3dc635775a54f1990d1266e6b165e44dc3cb6ac6827e5097a27eb88d1675590b296953d7d07c8c089b23e858c0aca31abba7eb6982123524524674b75dc674ada76ae818eaf94e28cad86dc9f9872eeb496f59415e4ed3f2a62d25954f1711332844fd995658d1372e627e16e30d415dc5042e651848caf14e28d9d4fd6d06758b34c675932b69daba6aad60c79814cc0d163d3b5a55315b59418b2142157919335413abb8919537dcafb3a2ee2f264cbe93aada76ae834d8f06196f061a66b5b1a0a997eceaba9b83555d4ed590bc9812da428699530adafeae9930afaee3265bd6d2fa605990c30c0ab6aeb0e16d5aca9a66ce84cd6d2b5490b99765942e65d8d55744d8c18d12e6634c3851aca2da7685d89b5acdb0851652ba5b42c53b2ec5cceb1465ba7e838b68a08699411ee9d8bca9ec68216b587caca5383456b17f19d1a2b5a7613b675650c9ad661d1f11f5cc3d2b5b02c6a7e0234659a2c6ab2302a7a960b59416753b29e3d2c086882bc9d9a29f8c599d50432d4f5b430d7d5a4292bb8a08d098b524b71070d562c2fc29cd567462864d9d13f3b4c195b2dd3b0c553c16ea088fae634a2dcc5a7616ea483c98a0c3a822bc32668cb996e9f85ba92448326a49122823c91aceada2b661c2e5076041862f29daee23e3154129653ccb57561))))
(br 113
(br 133
(k 7 12 0xa52bcd116553d3f15d2a616161c5955d0a714233a579655ad3f16b53c4fcbb8b4a9e57557354b896b2b6604aea6e17f31d631752ee58d532ae53d250b685698f58d411412e233ab48bbac21a24c4579635942ee59c59ca75ac604b29572c2c3863a82166156579673456d4fd2f0b4812663ac60c758d5f4c4a78ba9692bab3a8255ccb)
(br 105
(k 7 12 0xa75ad8f1872d6b28b5aba10ea981125e9655ac58c935045a54f0b296b4fca795d58429c5788f35457c59c47a464f8b28b08a716b53cd524d3f09319e2c44fa9219e51aae28230eaf95729e0abaca9185956d192316c79635ac61c27cb198b55d5f4fd250b29752ba2ea538ae9790b15d5570549da13eaeaeea48166438d3aeea985b5532ee4fa66888ab85dd6b2ac28229d5f2ae53c9f0aea9216253d5748ccb)
(k 9 15 0xb08a4aae181584a485e84f8ba585574bc4fc6656314f55c2ae5ead22d6ae9aa16b03749f55d990c358d491494cc64c2bcc3aba6054f4442ee5753f18b11eab8b493f58c998abaa60816954f4941815ac6055b4bcae89f98d2b41a410e6894f374bb86e861cdd2b41da9fb1a978a7996ab8ce9791656645042bc0cf55c775dcb29634fc5dc6050d53d8d0498bd15e9f95331d250cca9208f2bacc9335dcc6a2254859d632d615d18f5d56b524a78a48a4aee1234fc30c5d577524ad55c21a65ac216158c434b498118718d504ad16b5dd57181584584af674604854fc2eed19872d62c6a095b5d433a2625e5755ac30c674bcaee58557524a9a5e1ee504a98b2aee0c953ca995770459458d4114161c2ba9faee54c6054f0b283daee9faae86863c5ac5ac67aaebb9652b69f95367458ca9af292861d5d2ea4c45e430d3155cb38a984face9985a5792cea7a223f858d6b02bd4b1634fd5735432cab93f302196579875845b45b5570bd0b6a7ecc8498a55a59d03b53f674b0b025952f099b1a61c2cd6315e18729c68aca2e258c3b59930eaea2229633a9f89f88f165504a7b0e25c2cc4385291e0ee4fc9f08511e578888af25c5044b996bb8ce98b13f2bd5749458c5b4b298d16552cad19d5ac2daa48af0ce8ba2b54b17d15ab186485d15a9fa5e14115e55d77177594c08b298116355c57877634604c734ab6a7e30e4fd5d4941dc62c5b53158c524b296d31a574791492bd112a4ba8b08baaee0bb93e30d4b29eb38a72d613e18627d4b2c6ab84f84f8a713130cbcaae5683b429cc323c27c7b0bc93e6585797529230e30eb38a74fc854bc63cb68a78a4adac38c3aca0f2ae8988568cf5e5630cc96352d8d14b262ba8ab867aee53caf4445d4604ba89f09f1544447919617952caf5dc5dcc099131e9f823d412ee11e9f94f61c5e4bb82b447aee9f96355d251fd5f)))
(br 117
(br 175
(k 8 16 0x27e09da823b4c08c0b0e9f96e0c12ee9dad22ca6057519d0b718a768c3049ac22924d96a16524c525615b4be98d1362e44e8a997915324d0d3045e45b93f1ec2f5750c123ca755c5042eea0ad252c574049afe4b9ab69c2dd9d50469ca594e17f52d775d45d4bc89daba2c6304ba9862f233aaea92ab99631a5d45b4ed0bea62c38b68b35745a4b195d15d29d4f0c696a30e77453aba30ea7b1619614ed39615e51104b996166c382ccc12ea196b088f30c29209326d3f68c2d5872dc584584b50b5634baaf20b71812142cd11182b69752c2768674852c233a5a56d19d59419ece9655d42cc5dc9d2c66584ed8d18d2d2ce8ceaea2de33ab496308117abaaca5ba829786756d2ca604346dd8c0b625fcceaba2bab18c18c19731836755d0c3b1a5d460d5d2d45d41665eada2e6c68b9ac276a7e33a574c318154c29c68cc31734fc2f2b6ac6186b48a98ccae658d5d4ed07)
(br 182
(k 9 17 0x5e95303dc69ac2658bd2cab78595252d20c524ac7996b1a8255c2ee2a6539635e430444461af2ab8b51811772c6a99591791820db6659d55ced0838a728c498ed186608c797938288aae14eb4861ac6c38629571da1f2b4ac20b75a4979635053b0b0aae494694585570774458110d18ab4850992182bc96353c0a10b334d111776746047bac29d8b0a9e1114ed87111282b1aba07f9961f22842849898b2f58f58cae9772a6ba8769750d3126c78595231ad2ba9d83caee1da61c4ed4163d611411f25c4abac630e31e3b4b297755c6046355730e60c6357753cc10595615045dced0518b08a32d5a355c585874bc36c58c6d97a2ba11a768b54ec30653aca3062b676a5e83827d2302144996e4f8c50ceaba46b0615b20e2dc9f63c2b658d8f504302ad85bac6978126d19733164f8c7a5eab863d57091b4661cc7991604674868b0966c6aca09b13e2f42fca148c4bca315d60c59aee92a7e1772dc30c392baaee1da5dca98a718683b3a1775d46746757755ccb063ccdaeaaba5e17719d54d0725e428ba8c08bb98161d9d0cdb0e6b4c0966079604c50c90d330ecd9a157561076aea5e4a78664ed5bc17528599574664ae8b2b4ab1861861aea3325386b5775758744549)
(k 9 17 0xa718d53d6914f595573041cd5e4c5aba5f4b28ab823d772f262d5d2caa4a222ae336ad8a096553ca9a4a056d5d44416a888b71862ae538cb5d5490b515729d3b02ca6094eab8444ba94e5b90708d181595252ee9f858d2550416e5759d1654bc5042dd2f30e08f4bc1629f96eabaea2ea8381265f55729cc10c325e57460460453a9616326cb715729657537594574b4aa62caa0a4a62b662ca1250cb39a1772f5255d5631750c68c7aeab1996b0a82282ae85c44089297a9b95d5645d45d52f1654c5571650f75846645ead220e214b09115745742cd6158c434c14ec49462d77574ad95960c60d65157306ba96115d29e30eab96548c2ee62d6110d2ae9283eabab98c19660ed55c375111412cc504aeac24943e58b58c316b1862d635d456d8315b2cc5d45aaca9785c8851612cc24ad09362c216a4daea29e30eae9ba1752cd8324d3f04bc68d8f2d4bc8c3282ba8889755f432440ac2081444ba99d2c22a55d5241f216e65aea2ea30d07052450aea30c494bc2822344096e2fa978a79750b758ccb2cab082358f1375c49794149429c234b8a4a594c131459448c5c4b99612eacd8b09632b65658f0b52ba16ea7aca9f8336ab93e5941528898616ac7a92196495411111da196a085ba9e30d771650a767416aab8b28cb29c164a488121a5bac2159634b095d4453b34da5)))
(br 118
(k 9 17 0x2224bca095d0c09415d4be84ec30c68aea1775d46652558c5d5335645d4344bb9715853f0db55c6345c56153c495412dc27e4eca0844aea2eeb0b3a2762dcc5222aeb4a2ee5641a2ab89fa22c689fac209db3ab082343c8811951157430ca08bba22ba8a7941494d3061b3a2fe605e52f22cd5d19e1a6bb8bbafa88813f4eca796e52cab9816356111126616336d4b282ba82b258c30d77574c099d524c69750b09869da0e17533c664b0afa978c79612b20a952c9fb029284ecd11a51b52c2689990d1332ceab21792c2c6ae216152d7d3055f0a98295811825dca9a4a41d330b7111111574b09862c655cc106192e61c186ab96341c5b86184daae609b69d8b1855c33d6f2c65485591a1572c6679422c652b322ae57448c528b361c66467ac6de837a83ade61c61d5d1870cf6655767458d6152431c19e4bd9316e30ebb866d9d0648896749b19b5e5070224e493683a46a4aea0b199e5e8c698711f5d56114914933d2f50420e0852cc5e89323e5b84998a638182b08ad8c0abe928a4a5e7f9761772cc1ec302b39661662ad77494091584979632cc5d96e176608448c52c65dc8f8409421634bcbb9665199e05c8b341c5ccc7a4a31e2a5571993149f16e18d2ea5ba826da7e11f22467818aaba762ae27cbba7e609750688b32ee448910d1305610a915717e14e5248f18a59d2316f2ae60861d3b2c654cb3266888ad859a822d657cc79414fd2534d6d)
(br 123
(k 9 14 0x5742d6aea7655c29c5cab21222e541044a82658608aea76177574594d1584dd08915d2154908506097a6aa9e2b21655654928210a3442eab2a924cc0fa428bc9aa58541141495630b0aca5053b1831615046aa9e6d8658bb1592c20f95ad572a65385a4b1a7654c2dccea926885b865ac219d5249d95341d5d16b4cca782fd630bd0bd58c5ad4f18e5b85f8a118c29cac846a7e504ae9532ec31a9785ad4f2c65b855cae91a1692dd634eccb3545745044fd5d4944955715d276524a9a0e2ae54ca795a2ae53c9293330434458c63d6b29e55ccb16b41c53c999822b25944fc58d932d2a0850aae9293630220e20eae957674344504cb58429458cd1266608a98a0996ba8ba96929e55c504b28b2ad663d3f4947f1251632d6a49331491aaae8a4aae13f60d4f15716b354a79654ec1aab196b1694942d2c18b30cb58d61504b736d6d04f8b755ca9852557276688a493b5841622765b94e14ea4ad60b75ad330b58b5aee584b753cb195d2da5ac595250608b72cab5a9e9f8b296b04d8ad55cb59a29d84f841cd159549066549345530a9ad6998b384ecb75854136c13e2ea5c827cbf5dc2ac1dc930b923d6b0b291e27c3b95a0f90da4987724653a7e17ea982dac68c5aba18b5b5572d45645946356d55c63d692ba538b686956d33aaeac29d85e56b2ba1536757512553c4ecbb8b92d22456104f8a72242f5690cb1e45d4915b541354d3)
(k 9 15 0x4bc889610a7304ae8b08a7846a92315111112b44ec9f98229297ada12f196b6952166574c584098a292276b693f5845252f0bb8cb25ed28519332bab68c35acb70c3182292356b09961b631a6597d14f594aea22af8978bb8af1a62d24ecb694941c27eb69492d297b3a0b160441cb6b1a2ae1a29f94f2dd610b0b1a428ad09d8a5986ab8635652da2ceb0a9e33a2b45856d524cb1692fed2ad6b49574ec98855ca59415a58b0568c341c6656b2aeb18aba9e0a5986ab8ab8c15ac1f461ac2c08d699d504a79875841a2b493f2928389fad627e346d088fb322d2bc94f34aab8518b71532c22c2a49862ae35a6e56153d815b416b6054f161296ab85689152499afa16726e2be23ea796eb58cb141061ddd53cc0a1614b53d5f0c3969504a7adab089d93f41c2dc4eccb05ca165b54f15f2b45a4569612da68aaec68688628b70b7062b4ab19a2161344bcadaa48316b08b78b69312c6af9965b8af8c52dab3a822e62fe18a42d6732c524b74cd7536cf9))))))
(br 96
(br 180
(br 117
(k 8 13 0xb7aae54c1815853f1812f2ab95306593aa594e16f2c20c2aba7a2be2beaba9629631aabaa63023746745c92a9e91a2f42444f4b927452c4f5574c5b10afa7a54c57d6f61c8685bc9d26217b23477a96bc9862c2be8f92746944c49d254312c697a2fa694dd05f4952745eaf22ae6285e8989ba5e56516115f52c4456f0b714ec9b0a0db55cafa1a16f314bc90d5b54f034d8d4fc09d254ef52c3022deac8698ef23c951592ccbb85ed595c53d0c091a5f4c50a79536156d17729654c5b4a9aae53d0d1bd14b13a5990d2f525)
(k 9 15 0x13d09eb4ab189e94f5b4d114f52c2be83868aae9d814aaba7653ca59865ac998538be98d21a59cb68c553c3153316b1469f8618bb9362665855f18aa59ba15e2e425c5c8bd0f92dd6d09730252c3123e4a553c9b15727653c989a611e0b729d310d3069b4aab846a761265b9721721725b95e6a847cc0a762f63025b9fe11f4ec7fada14e4cd31374f713d13d0c332619b55c8f19d09d62cc2a969296b0bd15e9991f5641a2ab8af18a181634b2af21a6be96d53c5e4354a717918aa78ab8ab9b62f45ec6988b5bc2dcbb30c11a25452b1a37a0d22958d67458431abc88723cad08f09b55d3d0bb0c35bcc986e48323d6d16d314d14ec2ae538c2ad62ae2ae9e98616e55cdb0bd2faa786aa6614e09d29d6b2662ae4f4c304e8bd09d5f56b53cd34c4ef0bc94e2ae12a4596153c54c55c45a9e4f4c30ab98653d2506d17a13d32c8d09516e6e829e348ff15ec695a13d254b91842ae61c68a7605cb5a126c6898afa3096d53d9318d262172172a78598b71b67f89994f4c53f14f54c29c23c478b9112b69662b2c99653445b4bfa9e9d82e4ac859a26689254f48515315f4f41932c69db461725b4aca7a6882e55b17d55c55cc99772feb69315e42b2618c1a7e54d25153193565331852c25fcc69252ae1862ae2e563226d285b8c53ee31a98b26a792e2663fc9e853a7613a262ab98633a494494b91864ed592a65d86885c93a0539fe4e82445c93aa7afa3745943fcacaf64682754f14f0d13fc898b908b24a6291ad28a78b3172314998d162453c5e4b09fe2fa604aca2629e4cd311a50ff234c689d125564c315b2e55f0c598508b53c989863064ccaf1725ccef52ce7))
(br 198
(br 165
(k 8 15 0x29eb89632f223e67cb198158429e4cd712fa1d639d792a42c2a7aca17f0e72fea78dfb2673873b36bc8a797f615590eb4f41cea782bce75646b4c2b02b085c5312a4614bc8564e94c430c67aae4f42bcc591329e0d13dc48d5734eacac24d8316434c33acacacabd8a787494a29e0bc9f28987c986c08c09d63027fac20e71133e4758c7981615612e432c53cc5b4e6746745e57155cbf9990ed2ae0c3584bf95739cd114f2f234e53d7f6155957c1ceb08529d25e44cca78918a517223e39cc28cb30d611bb0c35e511161186ce835e61af264c30d5355c30c919535fd590604db49453855cdb53c4dcbb98675853d711331575e5594c4ef06046918f2e40ad5e5674c4e71de15930c39c6da9e2b25c53155c302bc9311b6262abafe2f216f17755ceb1da39d8149535)
(br 171
(br 183
(k 8 13 0x14f3a453cdb13b0d11da6d828cc99b6a794a2d64c432d3b1612da4f4d30db1961aa439b62dc859a6a78a7b465cc1a636d3b54cb9059d3516733ced1aa1353b4d308f1960e26989b9766d8c08c0a7a5845858b2ee33a53cbc95356422c85ada09e8e222cd32f232d313bcc30294d136c618234d33b51309e93b74c2f29da6208d53c76b720c32dadc8ed36c346cda6e1a6748a78a7a622e2ac96d0a13b4dd06f31e27c5e429d4f48c9795f32c28434c9aa4a5642856d0a74c4bc8ed33ceb)
(br 93
(k 7 14 0x7743e4871162ce9e86ea16294bc89aaa64bc26a5c8b39da5e426a768d3876a6ab593d30d5909a9722c25c4a532d53294c38a719d21a768c311e5e56d08f10d11e4d4ed0a54f45c4bba4a5e58117926aac9d627a898b28bfab2316b08a11870d56745086d86d942b5ada2b23545086aadabc8768a51722f23b4c3ada8687b86d8b5986778869613b42f44dcef1da688699961726a89b9d647a761ce264b884e9712ca619790e95ad31)
(k 9 17 0xa521a4f453c09f3ad2519b2162654f294294b198619d4d4ed36c36c5b90b3a416a659ce08b30c748db08d01d8e2234b508d30c929d60eb434ed33c5c44354f1da6e8778af0cb44c624b890d13b5e4679d60699361366da7609b3b4870a79b629e7795e14e4d45ecb693553ceb5641a65a92a3b4a7ac22d6ac96d0b3b1e688b6a1a2b29a97217929e7589a9ce3bc1365e9962d65e4db4c41de65858d2516d53cb58a7a3e42cdb0eb33ca514f0bd12a61a1a7c96e868f95b4afb6a7cb824c4cea6a262cdada21a4d49b2be49826d3f26a8f90b36c30c8594f3bc3266d8c30db1fc36c9321629ce709897a4342f53d2e21de3e54f32c16d4d4b90869da26c53886a6a26a929371595e4eb0b6a6a3acc30b89d69899e12a1945ecad0e921a126478a72f21c148cbba9e7584a8ad21a26d3b0a744c68cb594f1e5594bca6221a4d4b913518f68c928bd21a9e9a6c08c20a7b26b28a5068c4ddaf12562de52ceb2b023165c4b58b88b89ba1366d8b29ce34ac0a9e9886daf21720e730c2845dd253ad812629e87c85e88d1b6758899da1da2f23b4a79267381ac8d1721de39cad11f15a7696727a698928759da4c46199e346276769ba24a34439c4c9ba6194f2623743688a0a729e758ad1742b4ed09b2263ac29d311865e832c690ca5c8478499d6186678ef0b93b46894ae48a99da23ced34cb991308730dbf0cf2bed18678c31da9286e8db1deb5874da7336a79796dc48c3ad4f17b1f2cd91364c234a78a52620cb17a7585b9ce126768db0f2b02684dd0db2953b27ad2ada548a78378990a5344494e936c6a8dd0cb0db28c36d533bc19b276529b62da899da1da6784d4ed11f3446a8dd30c09332c42d632e442caf050846a62274930cb33c539863564c45385aa7a53d1339c97)))
(br 159
(k 9 15 0x7c8ef1ce34d3b25e3fc33c2cd073ac3fd255b42d439caf1da11a21a429d61ba16a31e929d62d657b021b63b436ceb2941ba4d87696e21ac48688db2945cc598b9a1a2462ccd11c9176c3ada1260dd5b4c0a4617659abe7f8d291f63c85ac657cb58694c4ac6cf98b0af9663456d0a512a1666886891a7f83448f0ed47c59a765cac20d291f0d318ec087b8c71a547cb39b6b59255b439e928c087fb465b4d2ad61b74c45ac91b02bf87798934a5b5935941b67f88693b2ca758868eb5b46045b5932bc2d647cdb2765282f6cd8c2b4a9d858d1f2cec4972b0a9e36e36a41d931935b4ce862cb18ff0b92cd7b2beb0835ed39931115ec3ac5ca0ec29672da2be1a664c5ed636fc5ecd12e2b08b6afe7682f42f4cf3a46886a8d11767785c8ff3b426c5d9ba2ca1a27b9b61654ec989a6b58c286d85cb26185604a313117269ad61461b649839ceb0d12e4d30d148d61193246bfa9e10a2ec2f6c99d216d3fc57b3a1de30abd8c1ada33a6056b41c1726995f15f59d114cd59)
(k 8 14 0x15e778294bb833642b425dc73ada9285ed590e8942b6b265fd4f030d8520e5dcc9ada0e730230d070d344430cc0ad6acaa60b5a6e1dab0b4a2d626ebcb0216a4ec85b264cc9a8b69a52e2494d89593266053d1611351354dcafb022b24f4b09723121723ad3564c41c918738d3b02dc9935b55312526216b4c4d2aca171494d39893261b6b5ada312b0a9eb187796b0ef5e417b345610bdb4e3dd79062cbd2f2d2ad69d83b59d2625e45e5070ed5fd3526617f1c1594e93121b632c6158115930a9d861aca6997718131c658dd1653a5315ac595250758ef0cd94e69847a6e1727ba7632d6153c5ad5f0eb19d276618c487cac25c87bab29e8678db2da302594444838db1073bd6d30c30c1866756b4d5591590479deb6844d0736c678e92941de565350889b634c6a8839de3dd6d1814f4b9135135382888bcb12222b6883b265fc7489aa4a4bceb54d6f))))
(br 90
(k 9 16 0xc55849a861aae2c63fd3f0b91429e8439571352765642653d26c489a615742c5593d2ae53d6d26a0aab08b09855651327616d32c564ab062a7e599fe15a254478a59530b08e2ac96617a5098616d57c594b693d56ca784f45e986aba622ca2547c95926a04fd5f61462ac27687c9355f44bc9d899aa653c4d445aae3e56d0a12f491057c27659963314ed6145846b4ad4d426ab0afa14b2342ae6992a2c69aa7a15327e56cb30c52166393514f3e4abada5c9ce07f94f1634ed612a618ea5b0a157584a5afa0489a67688d1852b4614738cb2f42f5255641965e9ad131382beaca131172698b71ce1722bccb4f4e914f0ed21ab0965062a76b6821ad2ac24c49b96d56c34c54d6d26a9e892ab20a798a1b56d0c523426a4a8678da9e89a9da1a31969a93d4340cf27d6d11a0da4d53d08f3b426a262b68765e857d6d0b94d49ea1a30aae09b4f42cc2ccc910ab68b69311574349e89eac22da4782cced56439cb934c2842daab96168c5c87698a21a3152533d3f0c290d26a4f47113d13d0f7434cb23432432d5b1ee29c9b0ed157434c552ceb)
(br 210
(k 9 16 0x16d1613124bd3d24aad89a8b09da05dccf3ad3d494bcab22c21bd614d68b5a1a9a9251315f42f4d68c1a1ab28b097f5b54f06ead616b6149a8adaca2b2b096d4ec16ebf863a5e69c68d6136261c2b25dceb1593a5254f430e3b43b5a70db3dc4c4dd4d436c618b8b4e5ac3dd834dc1da9a9cea7ac605eab2186b2a6e4c41ce758e71b61b6314ed0a937486bca1312b6308374616e43e4628e09ba5483756b68dbb5b4b08acaca9d853c6da1a0929d6869e567426c578a79d62c2619ba3b40eb23433ced0ed5ad9d565351250cf1b6374a10ef0679ce5098633a7685e9d21ba254c386d932988284ed07594292826c6d3a439d3112458c26cd312568c5386d88993e768254db1ce0a14d4ed17a6191e13524a468739252544d4ed2e41a6768769d63126da1a9eaae0ed1ce34c68d0d17721a53d6314f1da5acdd58429eb08c3aae4bc3e43fcdd5ac37e7945caae31eb0869ad64bced5b469c1d6698b5ac6768a70dd53d590e912f5b4585ad14f4342c2d696b375650979573acbb96d15b5942ee5cac621ab08c2ab29e8c2875a1a0c799e758db15f29e1a6c79ce0e7315835b463cbba7a92a7e1162f43bc27aab90d0cf4dceb0ab97a4f4e70e71365dcab9352be6e98617a3ac5850d10d374a71610dd4d43743fcc55945857d16116536c74a1aa7839c3bc758e72f5592c22c660cc78b1aee9e874a1a9286ec5dd9d0bd26aab9a7564b88ad9634f40c31cec2abe30a6283a858ce734e628856b5613b54b)
(br 222
(k 9 19 0x77861caca7624a5b4c49872b29eade27ab39651650c9b0aac85ec9a9d63b4c38c34f5631cd163163734c316506d9869eb622cabc8b1ad616d4ec66cb59874d4ed0768ef1ce61a66a983b46291f2f28897118349461469d6b0cd8e7306928ed2d6b6a6a1116142f5252faac87786d11a24a568e6b12374b6acaa7830e17636b9a7a4665e521adc8778379b6d18e69ba1de4da76b689db3a0db2ce0ad7954f6c429ef28c32b2e6836c9b0e71b6578549d61f26196d5e56503741a64797a4353b5b4ed030cdb4dd2516b1b153c59cce846ada61817268db91d36ed6d3ca1b530d6713b0db30d9d3b4ac819e75ada2ce1ce5097a434336b69da92a6a24a1862ec624ed0a5495990759ba0b93ac7398618923cb39da31e9295236233a768c386db3692a6a0ed6250d4f55707054f5941da54a7a29e27ad887394e2b2bc9330e94941d69e9dabd8b292531406daae5eaca3b45f424a5eb0a0e25688d185675590c34f4ef1110dd14f55db124a2e259ced09297f675594d54b)
(k 9 16 0xe761d6d14e2da619331335641d29996552c2ca74874a1a222564b09ba382444b0afa0dd444374e72c2b6a9e29614f36d0d0e75b5250839252faac9613b452c132b1b0e2c6928e0852b3a76a7a1595f417b495ad21ab08e0897b9a24a53c9db5ab281b9585ad38a6d54f2b2067ac2beaae9a8a79de618e71bb19e759674d5572b62f253c53ceb54c55c7585f5573bc738dd4ec9987788384daae1bab596161c5ad330db1ce9287f8758dd48d4f4fd6d0e7089b822ae44db53b41dab78769a355dcd0ed0ed55c990ab8cf24639c979773ad251c11b555c55c98ada1c155d652ce36aac96130d3d18536a61c3b53d1531614f4c3085a7a3b5cd09a96d54c76861a7ad196b09bab29289d8618c29da9e95924ab78be96d4cc5845844c86ead64cd6d0234ff3b431d33564264b5aca4f45b456cb69d692a7e0b5b0a5f55912559461cb59675b42fa309ce0872b631c9b9b614e758ac9652da73a222b2748594da98561c0db64cff1862bd6726eb0a9ef68da11a6ec9296b125684838a7b2699931073ab653d3b0eb20e6b525312af873a5e0ef57c6ead62d6495631b935ab08dc96b53d3f5b412f2c22c6b5ada9f94b0b5adaa79596d417a1874fdc113f29edaada27e53ca584953f2964ecbd1ba1d653ca98bca76b6b5a2be0d34fceb2a616b34d4f07fad66e89d9b62bea5a1ab282be30657d25189216b58c38ed5853f5b4a994b6741b676836c2b59b1b958d616b4e285c8eb2c2a98838685252d6a796119334254c73ac64ed6d14f564564b0b3a15967415a5cb5aa5a6a2c619d44c5eceb26a2c6da8b0ada768704bd9352da758daab2928769532b261ca74f485))))))
(br 174
(br 84
(br 136
(k 8 13 0x34234275ada09e9fe37aa79c62763fc619b65f4c5afabeaf6e0b7a37ad88e0ae215b26a705bd664664735811b458c5dd995b4eb1f42ee3e8b6ace292c38cc83eada618bb8cf1665785b46649f8b695e3ea760faa79de08d62cad97310e316b694f0b18ba2c65b47d097166469c65c89e87f9bd1c129e73410e7f8b36f4525636247d03e98653cadada2ee4fcad8b6a9e1cd27ad095b16d625632e4e734417734d3b08f9a66185786797730c1f4bb9673fc59cbb95b58ce3071b7ac586bd891fc1b6c4b0e29e62cc3b023026255b1bd5c47d16307d62c2fc45942187165850bb942ad9720cf34c30e2a942163624c38fab69d65e82a6b6ac60e31b633d630c4ac69fb0a3365dc688b94ec3125c834d85604b68cf3ac13b614624b3a7a5c84a859a7ac08468e09675ed6d30ced)
(br 131
(k 9 14 0x10a5d8cb05e963624db0c93bc2da604a09b676854d932c67381165e8b75b44d49d9413142f2b68a493b344629de1262dd6318114618ab68c1ac66d8c08c499918961d6d1811875b471062b12b19da6189d8678c539c10a5d8e71966e95e16d33c58d812c62746984594e30cbd0af0b33b4cf13b26a5fcc509a953292b68bb9351f4d139c60cde8a98c38c3b12769630ad8aa5e8d36042824ecc510a1ce6882a8d32f4ceada6d8a99370a14f49d9ba89827ad89a10e70fabc96d214928ed1671a62bcad96d09ba26ab89e96d60430e73a7616d50436c73a7e11f2b673a76b1b125c8284bd26a1ce4ecc513b5f45e4c49da06d32417a4d9b61775249d9ba1734ed3517717d4ec4ec9a8b196e6586e9b613e648c36f45043b843946628fa3129f97739c58cc317d1632fec49b668d8910a1dac697717b2c66ea760c94fd8313f2feaf869862abea98ce8c5a7a5cc3b5794d58109b0b18d3525791b61b63e8204625851bc33aa093614654d353145e44d4c52d467454c9b07d23c598ceaee314c904c9893143069f96336ced09d9533142a64d93b27e67d9d3756d06586d8fa302768c36241b6c0a4a34c06da7e5057f15ec49253141f4852e4eb)
(k 9 16 0x1ce6e8778dd2bc1a62f56d1890869d36ec9bb026e8b685097a678b68a1324af9232766e93515b5dc738b116a33c648fa7589183e96d3acc30d31b639c39c6043e9b6344234cf624b907d1811495b4e32761867789d853862a927f9ba1bd3126747d015ec9b621d630c3ad23625bd53c1896bc36cd09895e46759b1c12f2beb7a9d8718de9d62fe6ea2627637a37ace9d61ee0bc916de9d634cbd0898f71d65eb422b633cc51731a62767b89d9361233acaf29e13d1c513375811131713ac57c5799b0bd0bd4ec4ecc918a759130bb9d6a4b3a226342314eb15e33633657977135664dd26438c9197708b3acc315f07766c4d4de98a375895b5571571854eca084ecf716d089b7a4ed7955d8910a5c9961de2ae2f428452cce98ac4867867a96bc9d633a6886596519d332de8bb94f0deb826c5650c31b61c63acff674bd0c486d06d594eb3147d038cbd4fcb98ce8a998a758b88b89d6186ccaaeb681d6bcaae5c84b80da7f8821f46f456c592e42ae45986718719a6314314ef07f8699b6cd9230abb36d98bc8d9b16b28ce9af5c4be86584d4d366c4fcab99e6286f54f27ec18658cf5dceb60525)))
(br 78
(br 172
(k 9 17 0x34c2262669f98e332598eb0af1d62ccd33a40bc9d2d28c21e4b49721e117917941da527e74b4a5f45fd5f18d4f492854daf1751ced2bb26d89e9a532c694bcb7a39a3169e8c5b92d081b63892534ae48e961447c764d29a124ac58b31255e4b398534c6846581c5c928474b3a1252e44958533ab497a0d319d41c5b88f996778bb862c47aae13662d730ef16e50a4a10a5dc4d84d9776746653541c2ea508618a1674cb3ac2dcc29da2fa614ce9a115f13d2be2e677aee0eb3bc5dcb727c27cd304da7e85953664e93242540e2684bab165cc316d2b3212abcb9a19331657857af266525057ace1576858b4f43269f815e778e23c813d2bcef1c5c91bd6643bc64ad2ce831c11f1c4792bc509de39c0c2579d2c29aa1855cc5f577185292675933163365dcd98888f20b333ad2932132749a61c962cce8b5b0a30a675691571d21d232d9d19d41c62d110af355991c90eb6fcc68bb5fd5f0c342c55c27638a0e2646a8e918d4446357f1a130ab4af60b71961c59d0e4b3a684994d4dd)
(k 9 15 0x24a1235f4c499b55c8895e33a1429282fc5da22222619ba0bd5dccb1da19662826a619ba588629d275883865b3a2c40b31bcd308b32ce90cb10733ad891117d3a4dd0cb33a5a4c498a1866aa761ba18a18a73862a76748738c549456cc58e9444ff0cb132276648734e083bd77524b88a4aea24a50832c992c22ee9282fed8aee5bb3a649d62e2694392bdb3a9da0e2c2c48710b726427683946177674b88b0b12664cb06585896e2ed892f65851137417f2dc40aae29e9289da0e738579491071a4e90a49027598a09d9de7596218a1fe638cb1b61d22fa9d9de2b65fca48a4afa5c4125b10855a4664b49710208496c577674eb3243a428cbfb622ae3a5710629d2cc8839575a42845a4b162413b29e62cb7186c48c5a6a889bade84ec7b853d773bc4ecdd2bc1425b99d44c1ce5b9570af1de1772dcc4af242c62a762ee618e6891877aeebc8bcad2222b8a9ede9aa3e89a83251148c2546496e39c324c307387f52cb98a5aae56c9a94132c58413223cc539c17a738db0db13e64aae15736ce90d9a7e55c55ce72dc6cc3245bcd30c51162c36c15b3a4cb1612dc5ecaf89b1a64d460c9996e929ce34207d3ac3ac9f9d227e73b6219639c4d4db1e5111b30a366c1ce65b121b661861aee19626a6da461962dc749a6aba9e0c536c39ceb0db09fabeb987396e314e90a79ce2e6749960313ac2dc1e49b2f674a227f84cce709e862a82738ed41cb0856c314a795e166639ce282698498b32e6659d21ce36c69aae898314eb08f1420eb1863bd61315071610fa26a57c265cf3122fa5e4c48fa839b61ce16e39c41cdb3dccb073996584d317903e9b634cef1da8880d35ad3f0b71664fd6130ec28658d3187362c2af21b63141bcd303c9b6325b103c96656ccb684e94ecb9))
(br 92
(k 8 14 0x2da738e9085312254d31614d45b4c29893141d2638d11960e31fc1fce91daaf98919b2823129e82ea766987488f82e9d255c6593262838cd515f39c41ced0e70cb38c748fe39d632ee4f4a788112a1022344aa76698758cb1d21d22c66593f39cc50c5b10cb1a231a694a084fc7f0e9615b107f5e55f09b6241fd6d0eb13d38c354e7085093254e90739d2269a61ce3b5351845d42ea659571250a9af2ba9610ed50507222738f70cb38c41c1262e96618aaf8314598ba4d86591a1262ac2cc8d177324d33a41ce868458b30c2b626b4acaf61bd565790e730eaf91a21a1c646ada6a8f21734d48888d0cf1a60971a6889570d341c41cc5324eb1ee14f27e9295722209f9666289541ce71c6050b0a2ccc719227e4ec615531d627eaf98a37a30ab1af613f39c718bf2342d646855aa630a9d89f856c5d2cc2cc8d39cd33a581)
(br 62
(k 8 13 0x17524a2bc2249198628c3fcc917316e314ff2be638b1a264b90b10b56ccb0ff38ce9052d6532cab8a333c25cd10cb11314f08d44d651a52f2ac9c615eb69aa02ee5b9234ec34a5bab26a95e3fcf715b0b73445847498a2cc2acd50888d52bc4445ba7e56d4f0ab86aa4a4444fce92bd590888b33445d4cb0b7196628659d27f86a89b1610b718a748d556c15615644ac6658b3062aea584cf0d119624c4d85b98a18abe868a6a83a263122ee5d52513541c2ea3c8b3314c339c3020c327659a6a1fe24c4452326c6f42b6bb95f26c27d6d2dcc90b889b5ec64864ada2f29a850850af213b6bcc92dc2cc5eabe1a55dc5ecff08d4ecaf9d265862d352be14e2825096e324cf08392517f664bca4a27e83b7a408b28b133c2042ccb1b7a65822ccb1c52531653cab9732c25b49d949161196c09921bd2dce9314eb)
(k 9 13 0x4441a64c8cb06596641cc50c52c44942f4b7284e71130ff3b4cf1ee15b1926582f4cb30c579c61961962b669a7616e09939c5b98a3365dc9daf620eafa2617b56c57cb33fce911318668957524abaea34ab082ccff186929ce16e32c929a63dc0bd32cc31813fc494af38c33c69850996332264c519220e6245d4cb2c2a49d60c0a0e678579c61c67f826cb71071969d8cb1a2315070cb5842dd5744c085494d117532c32cc53fce7092859038996598892f427c658599121664d9921ce14932c81192629d60c8738e30224b739d131866aada1a228410a2ea4c9961662bd110cf081132598599a2928579aa738344c09653fc17a6598616624a6895e0af55cb28ab9866a9c60c3444ed09b96742c698718cb0b717557cff1b329ef08f0af2d28af9cd216cc8648a16f4af19934d770de89704b8e21b44ab8ac084a857942ccb0a1c631c39c132c09a52bc26d9934c31c5b9fe9f9d21814943169289b9666485b8d34445ec2dca99a657ce90e90d99bd0469021c4b31853a4bd1422985c4e9324cb3ad59)))))
(br 90
(br 192
(br 116
(k 8 16 0x2f627a0c388b4f47d12a0fa164308950e25e96e7587349b0b3172be85d8b73fd5f21607caca3e54b29e2969883ba92be8be8da30a4680ea5cb0a769ce15e1b4eb3145f853d7d17d4c42d68989eab218325c91a9e2929896e2ca1ce44c9b29e2265b8a789fab218aa59fe2fa98af612327e54c999362c60e2ac83d9fe59abe63825c262c394f27c2fa9898e2355f14929e30a5ca16718a485793353c6f45ecbd15943457d7d0e73154b02dda355d3d06957d4ec57d4f0e75249e8c284c8af4f42eec2a92bd87c98a1312f50b58c2949885ad4915b42cbd21aba99630a4fc4ed6508d1daa48578a993b2453d13d18d27ac290d1f25c8be83689d9667682553f6344fca7a1a24a9eab2171634ba8baafa15b5dd3d4c4d3)
(br 117
(k 9 16 0x9310d11a2ae5d4ad94933c34d612dc5d45d56d2c225ebc886ab60735a355d6d4ec55cbea922f2a799625e29e09dab65baae24aba8bc8b31224c507059ab6889a63dcf75b45b57913134c5e57555c5c55917557c34cbaab61ee4d45e55f52c1f452455c7ba7652da31112eabc863cd9888a76d1ab62ae928bca9eb199615f2b68889885b8710cb2dac485baead1898a22ab8988658fa2852f1c52ea16e979115e43169e93f12252c2dca1494cf2f414e698a118621ab086984fc9e92259a221722ae71a5e41ced061a0e076a9252c8f13f2a6b689a94b49431e2e854b061667696127654c1573b5534d4bea0e2ae3822dabfa922aea78499630e69f96e738b6818c4d49355c24c3bac25b85ba4a67866d6d0c334a5f5492e619e5256314957c2f2ab9614ec0b75b53b56c39c6180fab19ce55d7d52c56c2b6abadaa7996628d189b93b0cb222a585d5875247d0b18b74442dd5753c17532c7d12a0bb4c4214932b6176c593625e5997a16555c5252f2a60c54fca489793f2b6e2b0e30a4d4a4ac21874fca98a9a92ba8584c553d6d0b731661c9a855cb71a62ee61d354453d0b69072cc5d45252f077584c53b4c9)
(k 9 19 0x489614ec11e4891355c26aa994b11112f0b941d1358c2e55914a678ff00a14d50754ca494b33c88812a5689a97267aae6186785d5131a6488ff1072e4c506194941c8889e96d4bcc715725e41c4d8ff1862e4c902e4c924c262499862bc5f4b68ad21a2beb09751752ae1726789e986458bb93315f05dd0b29549186ba86785dc67ac619eba986ab97a6585296d1fe10b2aea495b2c657c2b685867d6b57d3f2969885d4b294b18516b5d54927a988ad95f2c655c525752c2b699213f5b4ed4bc4fc618346b199e48d570c5aca09118686adaa7855d5f13526469ab2929c63e452c9d94f14b29e988ab9750daa484bcaba9230ab082e87d12215236aca2622c2a4afa30a41c98a6a5689a91a2ea18f2e29885697568c5ba629aaae58455d531a318626a2e5532768395b0c1b0e4ec5c9070c7b46ab9611fe9f89fa4a27e4954f5b444c4d4ad02e461a96ba99614b56cab95327e979250489661229f8cf5850d01367f98e2dc67a5e2be5242c69884ba260e261aae1572c6c4942186174428610cf1c498aea1574c452575264cb14b29e19e2aebb98692832d130cb5f41366596e22634d35069a266789a867aae61a0e5e84b93f0598ff226628264c72e454cc311333d2f13f2b61726786293227e5baae30a30c6155929e888488b90b197216d54caba26628999572764f4a4986839da0c52b43149fada2f4be8c3024d6d16d30cc509a99e0a930c930c30931866297656aae1260c7aea568a998f27eb697d3152f0aba2630c9f94f2dc0bd132b689a93f1745257d41c41d6134c5b45f424cc31311315d49b1754d54b1752fa2c6284bc8995b5491610b1aae9a9724ec2f2ab96353ccb3e4e7)))
(br 165
(k 8 15 0x18b2f24c42625e9d60c72fe7f84955918644ce70d88ac93132cbd3ad7b1891927680fa568a486593a434eb6f455c19655d0d063d2f43433cad10d55db30ad624e74c44c45c5bd3a42e4ed31459cad9792c65dc30a3a4b095b7343a4ed1855e44cd995646c439da30c79895e4cc8ccb461964bc74b0ae68c797917f3ac5e4cc9ce86a62af830d0d0cb1b14c4bd0b92b44c55716326219e26da32fe57c58d794c4bb8e4972564cb068cad4c4bbaae30a929ce30a2be55c2f51168c62c62a4a31ebc857cabb46b89d63b535)
(br 201
(k 7 11 0x35a15ac68629da1a768c63dad5b42b27489a9c62b275a6e2c64dd612b616116b564b90e30e7322584b95b42b6434b69ce2d639d594c44445c98e7487398a172688cf18f38cff4fc5acbcab6624c556ce95f43a4e338c658d31d25ea623b41ce98ada1795b4648c50cf38c5ace917739d1305b8cb33c39d5b0d1ab6978e6aee75a921aa4448f8ac9892da4d4e708698a1493256d13533c1da61c8516d5dcd33ad53)
(br 93
(k 8 15 0xaf96d1610c539cb2a7e2caad817a73873aa61f2ab8738cf5256d073ada7198627e27e3b5a52da4d43b439d330ed34a2aeb6a7e5c833ce730d5905b98e38c2927499633c688504e934c6a8f908392f33c718ab9a676a2619615f4bcbd1491492f4a09d215f32cf90e32826a8ac9ee17709363da330e56cc68bd2da59d892e210b68cd2aca9f9410bbafa2f4ab96d5244fc17aa09573324d56d2faaf8d2ab273a6225e2ae658ad9575b427e34aa49362ae678c316d2b256ccb2dca985e9412f228298abe0b0ada5953f2822b655c192b6ac2a485056d57c4bc74aa662863cc397331631439cc4ada0e362d7755c24aabab20bd4c55f05ea4a315534d4eb)
(k 9 17 0x2be122a9ada1793b448a922823e85e90d1772a6244adada57c5b47d3ac3aca51412da5c85b55f3fc2be9f8b6a929885e8da9da634785791e12d6b69255644c4b6857d132620e757d6d5045dd4904d4c35b430ce317744d570e71072ae30d6d1352e55313156c524a995b135282af96d15717d314b695f4bceb0deaf2ac8739570a10c321c33d5714ab689a96d2e45049aaee26a2da629d62c27f8bc935564ed01d6c8868c2bed1ac6758e31a33b56d0e316318673b169aaae0ed2945dcb18fa17a989592daa489a8c31353b42f4eb0eb56441c3ad252924cd6d0929d65283f839c9b18a9a84d4e742cb954c2c6c88bf858ceb63cbbada2daa4854cbbadab08b697757c17ab18738f95b4a4a62a0b924b8c79133164c468d6d2fe31ec897931e839315b45b52518ab18ed16d5843b447d6d2ee4c55f50426e5e96d1daac83ad49266ad85e90d1613b439c6a8ed5b45b45b4ed5645b4434e74c53f13509a97a618a509a9d6c58b90b9186bb8bcab244c988a48ed5b55718b1612c60afba6e3ada47cb2a822ca989372b60ed4d5591611855643a4738e32445285ccff5b439c314ed2e43547c871a1a988629830b756c718918b91772dc889a675a7e2264c42b6979d60912f4ac97d39cb685e898a5e71a923983ac7d14a35a2c63ad411311d63229fabeb686456d56c122de8b5adaa486d4b697a4955905eada768c796d0ff5850d215a5)))))
(k 9 17 0xb916b0bea62999112ae32d4b2a64ecc30c753c4455937441cd30618d22446154f3540bb374638bd0dd32c9b1591966a82766a9335646955706a9b632d4f14f14f55cb09ba5b83746aa621aaac8b09252e4d33dc4ec9989d95730c3dcab85caf2a78998ab986315311572762e453cab9114c44443259d0c3494568b9564d318d30a30a09195ea5b3a63430d3d5642de1f4c316b2453b0ab98616f5ad8519d0c352d754c4d53bc276698cb13b30c7f925069b4a584aba9e1a5494c50d2afa614314ff1252e42e5130c34ede51110dd18a18aa595e2a61a6ab83157912f54cad9769d81866ea9653c52cbd3fc55cd2865a96898a594f2e5bd1750b90b31862e54b494674928c29226a8dd564e70a0a0e4bc9285b82e9726f44954b14b53ce70e72824c49d892a9e29e6199629e55c979f22c453c262a08c341c888a79594944941ccb731454c3d8af95341c282839462be61862a9e20eab892a2212553cb736c5bc538c31314f41724c55f50418a618aba62a595912553ccb2f44f45858517d222a79750c331453c9eb0e2ae54c1deab94b2a6bb94f0abb4a33aa5ab23152532415753c8894a56453d3113129ec38a78fa29e584a7374eb5a49d)))))))
(br 123
(br 156
(br 154
(k 9 15 0x1572a61d613abea9e15a1a64eac2c08ce90d0ad3020db4ec9d5f49116f2ae19b132be8612f2a7832d7d1535e4a79d624a6794a2ce5e54505accf3bc5989d15aac853c7f8af36c514d318b2f2758ac9ceae82facd9b615938c53cdb0e733caf05f54f2c21ceac834aba6d87398e33c59c2954f38cff02958915c15661c83b12348a99222c6738519c60971824892334d3b0a19631594cca99790a758577059ab25844954b0a554c58cac97d68d6f09289298ebb96319d5bc4ccb098b5f55718b18b5bcbcaba2ba18ebb9630dea1a1f4c0858d812ee63d8b5f46057953ceb2f430e5ad570fb266b185e8b70d2a78a7ac207dac6be8abad6312a794a3225845845ada553d811816d456852b0a30a4e99d1e4191734a136a17ac28da2fe0a533a5593a4c8b59821335dcb5b4aac813eacaee2cec38bbafa5bd4516f1595fc5fc564c597767462da10cf96f4eca7b12cd8bfb4a18b28a53caf1fec38c5afa5855d37459c5ad5916b0d2b9a6f5850bcacece8ce9bd30ac8989054d795bc5e5672d6c68634488e71424e852d8d2a5812f4f5)
(br 119
(k 9 15 0x17706daf2ab85e4db4ec2ca5c8c15140bd5e4eb093504c58a7604bd36c6385e99e156659ea2f22ae6da76a98bc8bca76b083ad5317d5dc2f53b5740bfaa66d94e14eb08678db55c5946d9572a6c389d8db13b2dca9aba13e9999a2ee614bf866ae617a1a6669a562c19a508c167431e5ea66ac82d2ac9573d42e66085eaae7586a8604595592f4eb15918155c55d8b3358f0c10a163c66a9e0b29ea2aec7b1629663c19ac78f555d812aec9b1e5bca197a2b46a8c78c7ae650ccd5640b115a5f4559a6c594353ccf0972f43d4bb0eb32caca860972865e8ac9ea519731431592eccd0668f51d6b9875b660fa3d43d4d52b21d666866996a185e87a9aa7196e0d29aa3d55918b53cab5dc38ca184e93d1572ee53cbd095156284cf3d40913d4bd182c086a85e88d30433cf556429ec68665595942ec67aee2b2ae99ab581572de549d615726c55cf52b22d250c17d5a48f62c9134c53cc795736cbd0bd04daae06f2b423cbd244c79a6056aaeb28abb1e6d9822ae5642bc5e5575743044e95d5a42742dcf5634634c2965177584ac9226a8665650bb8c15e5570abacaac8d6ac22ee2eebc89f9775cd5d17902f59b55cb985baeece855ca79777058d0bbaf2116c5aba3666758f5a4cd4ed250bd0bd2bc5bc4dd733544942d2575255fc5bca71655accd0d52ba2f45a452cac96149469871ad61c66755d0a12b224aa5936668ae8bd19a5caee07d867953235810b9574bb867ab26082f2a1aca5645e4c095952ca98605252b2b79770a117f62c54d772deae97a0bd316bf96f165574565811255cc2c2bfb1e0fa17a92aee669d63260fb7456f0b9a7e2d26356b31e3022e466adeb085b8b499f1692e56b0cd1723ad6f08f182316668d55dd5d0c693a31a172c2a7eaca760bb97a2a4c38b90cc891152a199ab28b2af217ab585e85e9a618b61cbb94e0a72f467af2a98b79772d62e41429298d335593d523)
(br 161
(br 162
(k 4 5 0x6d8dd19a2ee9985f59f2debc8cf)
(br 102
(k 7 12 0x61d3b16129d8d1755cd6b1692c27354f1691775d53309da9ea08c69775e42ae58d331615e4b594f5f4182b5aca17758cb48bbab20eb2ae2fe3cd670eb19ebbab21af774d08244bd177205590bd1a15dd3b282b4b3a040b4233a68577306b484ed4f504b5b1a2ee55d7906bd772de2f2bf8665af674eb1c10bd675691992f2ab87646bd9d66466577157060ace5bd3b3660b76bd777058d59525)
(k 9 19 0x19e2ee2822ee9297925c54d6f1feb19571535fc5f54f14f564cb09b0cf32cc1a962f2594aca462ee2ee5fccb39ceb09296b3fca79c626629c4880a9595251a4ff1692f20e75a49153c53c244838bca4634a761893fcab8b79874eca98c692553ca514f17f1255a4e72caac9b60db2467585bd3b1335dc4ed4f2444cd5934c0bd2ca488a54947d84f45e49994f5f4a532c2f40a162cbd33d591331222ca59c7d87d9229d89d8c59635f4a50b2a4a7f832c9dafaa7834a9297a17a9e81c4bd2b46649d564db0beaee1772f42bd672feac8c695953c489ce1233ac3ad7d1630b2ade9d97713b2ee5acc497d53c910bd29eac9a66082958d0bb96b6342646097a266ceab215963561058d332d6f28aca9e2fe5bc21ab1b9261cb58e4a9e2c6182a796b14f61daf1f2deafa1616347d941594dd048a4a31a31aa7965091af21f43044a8bd594af0c6ad22d6b29229d8a78af0af594ba88693b635593546b459411abc952c686f4c69b62757d0994f411ab48be9a62fa54cdb16927ac4a1a14f2666582ea5956332c4944ecb299639c853ac718c59532d65dc9d94f2b2698b28c3ac60c4ac6be953125594acaae1ce5f492a9e21a6b4b298d4ecdb2f42442f5ad08d6349e85ad4f18d564c48bbaea869aa5c8b29691ad2741764a93d04c84a9165d8da0da2f24a93ac686349513a5d433c6d2b4152b28d6aea04299e3557904a86d9529295a2758d0b5ad29e9722ca6e8b797f2ce35a5d5251694f436c2f2d2932625651791a535e7045fcd7b9a68c9926653d8d036d79634bab0e06bda5495690d0932c68c6af20d56bd752740d34959d31234a2ee6599d0db63433ab79a6bc9522a65942ca92b123120d51a6625256f4b29ad31a3425ad3d5a4912f4f5)))
(br 105
(br 196
(k 8 12 0x19e305791255a42d25eb0a21abe864cbbaae32c73aba1675745690d16f27e27e5bd852ce5e85e95d53c5f55758c28c5e4a79826149193f28cb91bd182b4886886aba060aba868d0af25caae10d2e58118d17a5f4914ec55c2158b18f1b6bc98105e95d0bd5e4693041576050d11a5885958b3026e8a092518248854d772de1793165eac61655bc6153f5742345750d10d2f5572e417a428c10ae982468be8bd2ba4a8635813754f3ac12510ab396b33c5acb18c59632eea5ade19e5e55716953cf5)
(br 217
(k 8 14 0x515572a61223d4564be845b16ab96349417255d5928aae8b29f60b91ea2f262c9b55d6b1670478b71fd3b1d62d22d2a08eb08f4cd6319104357923ceb12518d5e4bea7617908f5949da4a3363e57d62c11e62c2f4cf49486ab2ab8679670cf5e4b1a8ac782660cd434a72825e47f63c2f24cc2f45399a17a4c94163c7a91ebb8ae85a585244be860ab219e5845f5693225e421ab497d0bd5dc382abad6c68c397d2eeae99a2c2574be8c7af224a2f50d614be886aba21a60ad211239d770419ce4b8b48bc96b2ee575571575f420ce733cb928a2d219ec29eaa785395709299a594c295d58c59cc296b1f6ac8c5816e64d0d614e716b31e31abbaaea78b3848ae61912e43f8c69810b9614915ac316b5aae08f62c2f4c59222ba11ec697208f62ccd08f63d694ec08f604abb1e5cc644575851256056318f18f55d8b15d14ebb9d616531aab9592821696154f3d53f)
(k 9 15 0x5a42f453cdd604302608d517d3755708d1ba2f5590aba4a6142d62faab97ac58fb05eb16a784a8a797a4e87d9822c255d0d24411a5653f2ba173234bcaae11aa797717d14f5dc29ec0b1e86862cc7ac626617eaeaee19d5f4998bbb16316ae8c0af2ab85dd8b53cbd0c5a7e2fa182265595dcc78bbb0253cdd3ac62c6098f51412319e5eaae282316b5a7e17abb85e89d53c61ca796b3744fca796b2a4f505753b30217569c6056b31e31ec5ac62c64ed734fc5f4bc8c097a57463c4946796b2bacdb16ab82c2c798b55d8708d2d631e5ad8b16b1ce62c9d53c5749989998f62c4cca09660951aa5f855cbf2f4a7af2bb8ab93b0bb93f4ed5d1570d55ac50499aeeb182dcc2aee2d26056b181055ad2c2b1e17abea9e869721962baa08aea662f2575572ca05e972ae979042972172ab82e5572de574bd62c5dc5e565091aeeae99a1655bc2aeb485e54b5943055363c5e577604eb0a9b0e59cab98b1575ac13291aee7a8635790eb1870bf62cb999a1a15cc2fd770a31733ad6f2e55d03f99a0fe5cace18b494342668b93360cdb3266aceae8ae8cd0c12eec6af224ac08bc8b3b0e62d6555d3b1810c796b17a5c8f56145e4296bc9692e45a4cd9532ee182b5b023d58d0b58bd354d68f93364eca9ad25dca0b1a668cd82f466a76d0abaa784c96704daba608c793a2ca5c84cc53b1e5dccd515c1)))
(k 9 19 0x1ad1572b25958d0ae99e1ce1724285149f254db11a13b36d0d304304a50255573acf903ac5c982ab96508d5743054f2a45dc50465832cb957463ac656448d570bb99ea78a78a790a30e48cc70bb8de48c9138c27653ccb2ae58c4fc999832c6639ce0b4a9e5ac494aeac6a085a54f39c5fc6753f594ab9b65e8ae82bc9985e94655cb903e90d5844344a83e97ab4922a785743e9461122e55703e972b48b498d169614b29229d8494910a797ac28c10af274c6ab229e16953cab9227a9453543e41af5ad3b55c6041f5692c2a789d94f5747a8b28b997f5754505eaee04ca7ec6ad663cab94f564dd1750d527616931a9d86093b3ac304c2ac65caba2f212a4345f4bd060972aea7658d570a506f4b497a488c293a92848833c9113ac0afa18237abc891634374304b95754f0574ff30224422459d0705f19e508ab2e4434a98ae94216e5caea9daba5945e553296266ab94f32c1963787d142638c08349421425c9b6758a994f39c39c508504aea7653cab38cbd023424d5d17a758ff133294a799605c8bea9e21abc8de29e594ae9f67599e2ba266758ff05caba3ed3b29e6d9822821f459455d5d0ceaba5947d1469d9811572945940fa55d8b17d0fabfaba504eb18f36a34ac09851575754f374a917910a33c36c488852b41526d93a4f429e4895703ad7932c718db2a46797a16e6e85a54f2ae6a9ea1aa1bd06aa76c68f55e42fa6da66ab8bcaea2f258d73036d7d31aabad61d658c31aab9eab487a9633165ad65036d3b2f42f458c7d3ac2f2b198b17f2ee58ceb27639cb902d65dd3b1d6c596330a1d6bfb7a6e8316bb9571775e53b3555d06eb163d42fe919a731eb18495635dc7fa961ce18e6ad7727655cb19812d63161826150d0b11723055d5a40c1575bd1bd6357904e94a17a1b51f4dd6f42d6e69b51b558d810ad13a604b95f54f26d89)))))
(br 162
(br 131
(br 102
(br 119
(k 7 13 0x6598f1650cb5acb489d95abcae617933cd309f61c1b6a992f16e13b50c5b8a19b62b2295531a6bc8a1810e31ae654cdb0b134d6b29c2dc5cc8b2a6ae93b28e5dcc78eb1775746d818ca719622c36c5b976b5ae62ee36cb58bba86c38bb8ae94714e36cc7ae6418fa13e5cc204b5840a865b813ec3aa615a0831f49f05929d7315330e4b9b61735e45299615a21cd334410e2c54718f30e5fc9f17f2dc21c5e4b75ad33)
(br 161
(k 7 11 0x1b61b65d8b318714a14a19b55ca9b0e6d8c3842966b594e4ec599d65ac2c4d309b176564d516b33c5acb396f12f15ec396e458698b591633c598bb93e1a64082b4b75f4214a52d427c5ba661622b2162b596629c27cbb09711e29c67c9f15a6d81cc8f9665284fc4fd651655bc9790a11aa48b996f1635dd1f12f35e9d96e2bcd1)
(k 9 17 0x2e65983c86a916bc862d6f17951cbb8ceb0e14ebfaba1aa5a83a8b28b2ade5648534428eae8ae99d5dc5dcd54cc08b3161f4bc90a2cd7306e90a122689e618b3753307d30e2e699899b165e4d55ac2d66a842a661226c4d11820cb354b558c57461cbc9330eb1962ac59a8e28e6091a1d6be82ec2ec8b0579aa658489e63045991ab589995d1472cc08b3ccd55ac3556326c1e4608dd2941632cc1f49b5ac2e55d36c1666087986394a36c294b31fcd10792f22c65a83ca660d55c4a4ad61162e55d0d514a15e5c8b196a7c8a38b19735747c8b522429cc10b316a4cc5247cad648858dc928e33a4882698225e4ecbb8915a46745f9c330eb59a25bada28e9fa7ed7858aae2ae6799f5ac5e5670cf15723d8f16b61c54c558478559494fd6b13f2dca70ab1962a6a4a66156116798cf1622d25b8798b708533c812d42444b8ad0911f25b8b134463c4cc538d11165b8ab9692ca79822c658f52dc274f35ac6749f89fad65585988b33c8d18f2d60b35acb70c79791e4449b60811ea428558b72b4b52ba2ee63c2fc524ab31e23d6b2a699863c2b57d3cc63c6795618b63d530850f33542cccf0b30fe23cab5ac63c21c5947ab16b5843ade5b9160b15ac6d86d95a68b820ac9652c64296e2b216a21c5b9aaa38689b627e5dc6756f2ac5745a99e0b71b6689821b51eac58b2a921cd62cd51990a75242248b0c1112ae8539a25a467b3a2ee0f26a8c12debcad6d2822c26c8d3cc2d60f22e847a8e45956172224488b308d3443457716b3e4b70ba84b9822b4d105391e4fd6b0a75e4ae9b616a1162cd6b08b574cf5b4d3)))
(br 174
(k 8 14 0x18b1a633a9a87459d5ec2346984d8812dc8506395e1ed1024296b0af274b70359d62da34c5b90a5f83e9364c83026749b5ec2bd352842ccbc98b2ce26c8f9e6698699de04a97226cd309d3bc3364da6a2a666d6d36c5ac4d8d305b95e1424daf63164ec5791f14259d350ce9d626d6d3742544d8af33cc1059c9534cb518b2ce1721a6c5973173126579de31a61c2ae699332c6c58ceaf24d8998d32c6172b98c685dc5956b7358b16b61c34e3e9475e468cb9b3ad296e13618d4f4ce9493cc33ab3a665cc5ad631a733abcaf61321122d661ccd977264b19362d25c88f8af04d9e6ce8b93056d3542e65b8ef046b625c84296d15e37423e2ccf32342bc873041a65b4b92d4d1)
(br 93
(k 8 13 0xab1432ae9d8cf17734c4ec9316f2dcbb8b9b1e6a8979d619e6985c84c9aa6daf216506d972699322762762dc8b1b66a8ab86e8d51a6b294e0b71562ca286979266a8eb2d5870b99630234853d4488b995ebb99e2ca1ba57a5e0ad2e4db0ad05a4ef2f64891a2b29a8c884696a5a56d4ecd10b797768c122b6ae60c79aab68dd58c0b758d7734c70c6985fcb76cd6750433c33c931723442d4b704297211a689de09d3e41723e9a2294db021c479326d98234ab88a1b1a594c097b09d34cb690a2e62e65b4850a50f2a18d317f159234b493ace8c137415e27e499632dc2745a4dd1692eac393d31aa185f82358b5cc292c3a8658d6d0458b133c33cf908b2dc2e44889559cd33556b)
(k 9 15 0x5eca1ae2b197d1530ad345750a99a20b358d415b417166cd12fa5fd5904686d9724c89d0639320995ac9d3742dc5c8b68b1b0e1b6b992216e51cacaee2b22eeb493a18e2e44fcb70a11225f84e9432bd6b35459412a6ead65b4ac86a8b68d3196b583cc95374a70990dabc832c8d1ba6898234661c51d690a39a23746dafe2665e55912f12f354344609b6b192e0489aa2656d1713745b4d10d15e43626e85caf20d1182b8b1a1410db63cb718f4ed6d58c5dd9931eb58b5b1a62c15e6e9a264411a6884699f5dd9d0c15e5590c717e1ba17361ca7304a08c72dcc12866e8cf09b34d6b08d0af374234910911323e9aa0d3304304488488fa6a96a3623046a97217268aca42b4a16216d3e4db0b68b6a6a4c83bc9d4ccc108b33c27a2647c8951530995ad1d3042a65acc106744530499055dcd2e4ce9f24e81324e9825886087aa66569a609d31c2c4d304eab216e5dd670ce93aa9a6617e31c274d35ac264ac9650cf17719b5ad335ec54c31659c995acd304cad6b681f234d6b2ca5b84cadac390a16b2dacc8b3a6a1e62ac5b84aad6538a9967142999826e85b8a996715313c33c33d533d45b4f90f90f92e47aad66996ac086e8c797d0eb704d31534d4a186dada0baaee698609e62a63ccd50b936c1a6b28db2dca71350b70b72acd50af2fc5c86a98e1aa6083d4438b494e6a8b91826981e45c9aa6783e44e9720da609b6bc82fae097b2865c86943d58b34c34d7b19d50cd51c12fe50c34a7056562c5f5791351a6ce9820b72bca99630b750c674c59a66ead618d2e4b685791d0915b4d51baa085696d2ca0692b432c678b7234a507aada11ace8ab9492b4910cb146578374b688d2dc588b30b295a5b4b90bc95a6086856d2441824687795a37454d6d29458c598a32bc853456f))))
(br 143
(br 161
(k 8 13 0x5dc3cccd1aa2ec6583346d97755c2d459ac65a5870cd2ee3543542b5a119a608658db0cd14e698b55a57904fc52b3a2cc0b32459d66462d6904db3a1769d8a53048d09135eb78bb5dc5284b8bb2cc1b6b79820915bd6906d9821b659a965683042dd9956430457aca2762dd6937416e488890799535dc2dd3f044b3ab48a55d45e42cd651595dcb1953215a1332674734b4ab2059ad2ceaea2ca13ebbb1a2d2bc8ce94a2324895a1fe1e6ac82456536c122b296e29468579304cd34430435e688971925b8689ce0a5171274579ba304cb0af1832dc659aa0f3344cd0be8d097d19abb9e654c25cbe8c139cd30a31713045b4b7a7e33661d6936d4f)
(k 9 16 0x214ad08c9b6282b699a16d27e5dcd314b2a6778a585d96ebd9aaba86e82f25aa626a8bc9820a72ba344d314b16561da31315cca99b61823444d826460453a9e182689b6698cb66c5ccb70609a6354518bf19615d1766a8cb1ba17328cd10f519a1ea688b934cb75dd570d318713a0852bc2bcbb93aae9ba34a574d504fc9b574d10d29a2488b285cd671732ee342bd9361ba134af574254bb9531b659d790d098b574b39a260868aea26a1324d45b95a12246856ad2688c91a117d61c575350c1344dd11d34c6ab3ab785dcd10b68d12dd5d0971652f25a4d10d161c26c688c1574342ae8d1504d30689671795b4d35d4cd061cbc8db34a399820d3182336a7b025bcdd16f35418218252ade68834c2dc9b15e32cc11b60d3305770d31734fcbb97b354274609773755d0694d12f22d4d315d16ab699aab84385756723215a9a8136608b56bc26c5a85695d2157b16531a2b4912dcd10c3982574574d136c59c67caf053982c385bd67504304d1374574b79570db2bab699abf9e60b192e4c4d51a233419ab2868d712faa78a7ad26e86e89f0dd254599822de1462ec2b5310952f2609aa324354cb042b3210a124cc96e16e53c790ad5a43eca78d1304dd1791733741a2b9ad253c16ad28bb58ce75ec3042cc638bb1872825a4cd06d30461d9937454c578c715718e5b9aab6854d311870a355d770cd0cd54d693bd2f))
(br 140
(br 161
(k 8 13 0x3057d09904ab5e25cc13742ae39c659822d2564b59ba4e8c885fd656743758d214634be8ac8acb5e58d752fabb8345592fabf94f17554c977241babf8c6a7e30e6d8bc9ce2d259d8307cafe2ce374cf54cbb17f15a2ee5a4ac9650dd2bcf30f313ec186e8bfad22cab386586e8cb38d773fc199594bc9690d1564ad05a95abb8bb91a374cf52c1b66085295a1b65c8bc8ad13a6584e9921822e42e4ad34c3065dcb295a6b45dc46b1a6885f4bb96b6c4c896516b5a42d6579826eade266344674bc90a2de3065b85ac659b67c834cc396e34467aeeba868860d691834fcdb0db19ea9852aee5687c8d116929454ca7304cd)
(br 121
(k 8 15 0xb30479d64e8a507590a3e8ae8da08d52c4c96d604d312e2da7188515d324324cf2d452c64842aba588ad09502757d6c45f44c9750fa5b58110a7c8d8aba5c84882b2594912eea596f2d25684899d2de46865aba2da2b46d059c5995a2feae8baada09b2cd9d1f2bb8a5214d10cf0fa0c906b2fd8b15a4e85282fc2fc99274648d61f59d15d15d274b596613ab382cc3c9322de568da04d9a22d6344d897e3258b05f95eb385f8ff0bf2bcb7966132132658664810b3264bf14a102568bb9652d6648524ff14a68b3a429ba2ba0d1594ff1725bc3fc5b4b9604374af04a84a93617e32c26c7f9a24686d8ba12a1366895a23af214f59c2d6b28b295d6745957919d2cec090a1732cabf8ce98159c61d6b24c29c4c8574eb0991cc172b3a9649aae07329e5e55711d5fce71ac1672156b0852d6578bb9872ce2bab78ae9812deb584eaf24c8b5046ad65bcd12ccc1)
(k 9 15 0x2d4448b494a11d2141b634c8f334f919e1b65985cd7735e5bcdd0b493a2f25a85b8ff1632de7c9693342845fc2d4cd1636442dc599a2d78a096b05b99a68b3abbaea17617e2ce31eb9a7e1327f96f0469325796611a264d10a505299a7c8294cd63c3755307db023023ecaeae619ac78c78de8e8b498f1673756536c59c59463cdb21454c7c91d2ca498cb34c2145d8699733341c42fd9d302ae84a857aba235653bcc1053ccf0b55dc4f9a60cf34ccd0a9b0e6e8679a20dd2ece70ce8a985b4a12d4cf3ac1cc499a61a633cbb15d0e62ec2ecae9a67384c9670bf574dd19a12639cd130433a7585fcf92ee4799105a9f2bc8295770cd3e46ea8e1ba18e344c139c304284b533ccb05a9a61f22ba6e8d10d1244344c139c5e4c78d12bad38bc8e59d65758b29e5cc78d7907315d6043e4cd6ccd30d12ba5186e8399d634c3d4cd196d1868ac62ba71aee13a5e4ae8689223045a8bc99aa38498dd0d10ce93a6e94613a334d30b51f2244e30dd3056b2dd57)))
(k 9 16 0x26653c5a8b919a29e609e609f97322cd50c596935453cc119a6d8265652e2604668791aa304dd5ac132274c90524996c565374b190a2ca5a4b99632d4668c116b354374b1a9e9785c43046dad6574bcae6182798bc9aa1322e2a797958d570bc94f2c617929e67aae2f2ba8ab8b499ece85dad66a833cd532c53c284cb1660f2638b58793541f6978cead65d9ba33a19616b2159d0ad2ecdd234284ce97f2ce2fe9985957f33a7d94f1671766746aad6574c10cb0eb324694665af0b5932798b39656742652f1332d61f2664a48fa264793745c41e49516b33a5e4ba90a25cb79aa0b55c42d6c092a60860aba5baf63222e66586aaf213b19d5244ab16374674b98b29660e2478bf18b33ac79821a52f2a48c15bca7859996b58524478a4adec58b2a9e5cc594b986086056b2649994119abb86956b5bd9d0cc8f9674a796f5e4644bc98b5d4f30f90cd15d3546e8538990cd2459d164132b583e4c119a5385ac9f94e2658b0cd1aabc8354704ad334b50d5182ae85c8cd192354254c115aa78d61822ca5c4b597d0a7b1e5ad496bc1f227c4a94b304648cd15d2ea33cd514f2b58b16b182ce85c8d55e48f55cd3029ccd5cc29cad0eb15a648b58429921162ae162ce8ad2eabc8a1334cb0538fb29e64854cc933c2d2b981c6c3b16674bc97329c2854f3352f05c53f55c0b9146c5a7e674bcad62ae2aeb999e2f25acb795d5a467575354ef))))
(br 174
(br 102
(br 140
(k 8 14 0x18136c688ab8b094e4cc68867ad65f8674eb157304374525b12e6498853ac5a85dda555c3758105e9735058d17728e1772254167447c578bd5a5610ab8ce8b9505615d4b705897951c28ece96e1491632ae282b796e54ceb5d42e6c99772d20b6966a09bab58778b308919d2c4a99d6304675691773756132c66c91837ac09a51bf67436c1eccf0cf156c98c166d37564c18abad62e62d2199215730cf55d7116912366c24c2467593ec18c19fe1725d45099b36d8118d19b7143045bae62f466d9d2aeb5a7e0bf0e32f4b9a7e5d57705fd8336c2aeaca4624613e33d75156bba962da55c27e48c59b0232c32c9f92355c570cf22c2842a4e313367411a224e355cbf51d25)
(br 119
(k 9 15 0xcead28f88f9712d22eece9872dc47c5a59d69463461d8b0282b496e44b3ab6ac22c22e63265cd6133a5baae1d655c5dccb5d431a5d5cd1791f447c61d755b433c112538b11b439ac6b62246639335ac48c639336746741a4b8a7eab85ad9d5a4d50b6b025e4a38d2605491c15fc51d792da3f90a28e316e49aa1165f4c09832eed791e31ab69795842dac59612f2285710db16ec3826cd1ab260466d6d30e5dcc5aea28e0b722cbaab26049fb065ac2bd9b2a648cc38baae6b68d89495dc22cc19232e69d85b4bba8e4ec918cf0a3a665b97ecea0e2d65b42843ad232fc21c4fa66608c593b0c5a76594b990a1f4548b10685574ed791792b248cb996b1792e69d94213b29e5b94714f28e498234af0892dcd50bb16e4f8b58b7a4627ea38cf12330e5b9624582243e84f8bb16247849af22bc32c499792846916527651cb59770a15cc5dca3af23f862c5cd6d4fcbb850a9e35ea3ae20a9162cd89bad62ae34aa38cdad6c5858993246b78b592316eb98a5afe14b3ac9f97f60cbbb3a2b81c6bf9232ee4ecb58cf08924c6b0c197f4ccb593b19e24c26d232845dcbc96e5f85e4a91651f45c4b593a0a952d770bbb3a474674b8b16448a5827da324c33cc72ee50867577316604b15d525)
(br 105
(k 9 17 0x21a60b9a0c14eca3860aaebc8bb8a39775e45e53b6745e5750b5b3a1126aa9213b292799572d613f4357505f9e61126a86a9772665ad4767451cc162c5f4cd8a0ad627e10d4fcb528e5057713f27667ceb0bb96b3544ed9b62c5046aac6b082c22acf316e21a60b261b60c1274549e62dd570b8a1a21abb9aaa782c6b998b4fcac855cb5b166754714753c5bc5e59b0a3af2c982e56f19b5a58b30e5ac4fd734ed2509f9332ce608ce84cd9d5dcbc9815ccbc98b1a12d6bb84cd7767485141276b385dc8553c196a780febca766896b304f313b173276276c59675ac2ca5cc6599d17ab5aee53cd516b187302a495341c48ce497113f19e47c479672f22fa53c62d3b17d192bb86bd8b5ad0d30417466c9fb16392c093b6745e460860aee0893050d14921ac3971053aee62d9d355570cf29e4fc2ca6854f0c15e4594d0ade246685674ec53d7105386091e59d3b5ad257042ee2e82e51d162b096b05dd3f27653c345614342dcb597e608a785b97e47ccb0b38e6b16328baa3e2eabc8459336745ccba89f93315753cc12d214e25c36aee33d0d35410d33a9f96717e2ee8fa823260ab64c9b03049d10e204b9162235570bc933304a953c2e69f89faae59c15267a9e4585b8439522f258854a9e6885d4434852c29f92319e5a9e628e59c23c23d4767c3054f18109b28eab9732ce2e2a799e2c22c6c094f2ce27610eb585ba8e16b26c5999ec5a7e92b662ee24632561177354326d28b085baae34a79aee2ee62d690b75cd3f0f353c55cb9ae266c1c96fd730c6b7eab8b9aee60467d495ac61c48c4f96b63448c9f8b5aae6a85bd2366c342ab8abad6bb8d28b3a462aebb96a11a5dc5dcb53ac35ad08a796f66c325775a53b13354c2aec09671771a355d790eb19b55c1aacf99b4cc2acb562c2eece8ceaaeb4867d9d3165e58751c23eb08ce9e617216b634792d26a9755056d)
(br 182
(k 9 15 0x1a2798689820bf3cc344c11d683816aab97e504458499e66a82fd3b17738c24c4f9233546785f94f15e2ccf3169050b32bb8ce89368448d711735ad3f0a10429c64f8cf08f2bc354759961d6598599e6a38499630458f24ece32ad25123177694cd8bbb0e5c454ccdb8a2ea12e5d4db28e1ba55a0e34a66ccb0dd1573cc29ceb0f34ccc10f313b2f2bb86943cd875dcc0a8e302c18bb851c9f1475dda55c4366cc879ae236d73063a8e2eebc9572e24cca7b369285d4f3504a90a393b3048f8998b999666d6b0cb55cba85f88b09d9566d8b31472a636ceb0db28e54d7541c56466cc386da46a39732d60ab4fc33a5ea8ebb8b599b0eb5dc6da769299b2a42a4970a92fc57831c54aee2e6a99561a24f828ece8b32925491a149126689691525a8a38bc8921771f4998b521430ea394f2ee929420a92f268933166609e615636c2cc509e6a08fe0c141c0c2609e6112b080ea4f88d166798bd3443cccf0cf1230bd5dcc1a7e2b2a780f65ea4a17a838cb1e633d473ac14f4cd9b05c9e630e55c4cd9b3065cc64d3b49466cc19732762e6999824f9b617e2461426789211648c22ccf1e41b624ca3912b4848c8b2ae5a4c397228e04555cce8bd4944cd4f14e609aa2e63ccce8cb16b1b615279a3ea09362921526e84d9493ac1d69187585f8dd695771610bd5dd691ec23ed2949091aee9d89f93b5cc192524eb0eb4ec6d8ba1495bcab8758b89669fac22462fe60ceb0c15a54727c2d2798eb0b49a24ccc113f2761e6a38ab4948d0f30f3214112b4879172b097550433a32c4984497ab483c8b09122e6b496a58c3265a48330e33a305232e6ab8d296916b5cc27d774cc26cc7354b7)
(k 8 13 0x2fe5cc10a46a8e2c2a094931653c040aeeabac214f584c713b6345dd690aba7e29eb493b3045dd333743168e8aba92564a3941169125474ab9652829d8b19832caa7853c97156999b610a5ccb9a765bcbf9570b1afe62d3f175525af1492ee55c62d3f0815056109da4a5854f0b09794eca79822fe5c4b097916161cc5848c9987d5dcc3b3a0b9184c151ceb06d89f1f432c8b0cb43417abb97130e6745c557266448434a732426c434a73045e4c5993125634ab9332e4d5)))))
(br 96
(br 142
(br 121
(k 7 12 0x950cf5b4c285fccb2da8684a8a9296c58b304aa9e4aafa56537464093624a123e5489f93b5b44fcb309f94259cb739c55c16553c9552c2e41364fa760930e69d8b92551f0c4a760934eda113b14e5b8bb96f09db0a9fad62d63269fae60b553d7d434d313a698a916e3164d8cb0952847048502553b26e4d834cc4a1a47cb90b959c1894ecb7232508de08cafe53ca109559d3314f27eb69b609523e5c8b5a7635e284b098b23e5cc36d3b26cd5)
(k 9 17 0x2765b4b985b97313b5b5070c0a8ebf8254c92daab8464c916eb08a98494494951365e8cb2aea38c288f2ae5cc3ec5dcb7a1ab0a76698a58c0ac22ca9f8c9a8e14b26ec9823d8b34c5dd7355c2c28c96d54ccf05a8fb64c999572e623e2c2a396b17b17b614b69614ec5ec4cd6d55c19eb68b75cc9b017ab5b9ac59670b75842dc26d6b61453c2dd3b5b5891253264cca582e6d8ad6624bb8d7ac227c5845ed6b161624954ec1c44a97a2768f88f82fd8b2da47823d252da4d81cc95136868734952c25b4b955cd33543ac6145c8c58b92e6928928eb2ae5849534c7541a64abcac48c48b0b0a05eb165cc9b19692a3213b26c5cada1522d29d84d8aba66c482e69f8aba8e9286bc8f4ec4ed1f34c59c595250a992a1369f8c690ab5a3223e09b18442a7e51c9996e232634d69a113b624951121a42dcd50c7214b905ad8534c3ec9dac618b4957326c2149dada1ebba0b32e69285992a09317a4d93b23ec285ac26d3b694b09472dc47c6b5613821422965fc9530a585cd6242d64cd8518d1cd604b092a13f19f51d812b25ac215732ca92a3210a2c23064cc9b51c6042847db4a5ccb4a762665a4ab9aab68e228e0ab9369d8aba9ec48a78a789b2ae9d9a613b6946a96913b5cd6d434db0b691e1a64a8c59730d35b4bd8464b919623cb685c89534d931472dcc1a4a24a29c65afe16e28e69ac239a1aac296d12a2665b422451c9546469a4a023cd32745a9722da5fc99942172b9aae08d12a9284958b34c64cabada1a6b096309d92ab987aee82ce55cc5a6658cb0a32266548b72fce7))
(br 92
(k 9 18 0x14f14f36d570690a792a069a4aa78ff274e716354cc70db0692a62327391e24a6784eaf22c223cb7067aae19e23d2523433cfb3ac1892a66d8b7274a304a99e09915e4a9ce344b515709528c5a9aa2fe54d6b2761a24f8e7276509672f247d572546cc4cd7f5b4214b504fc9da4a2dcbf86989298eab9ce13b39c5649f13b54c7f9b64e827c5a8a34ecd50eb16659c6a8b50b699e50a7a0ac9ce49824c55ce71bc51cb713e4a869093157254a107392a4c8448e72d40a154cdb2144d04d153276b687588f4f46852505851924a7387393206f36c4c88a4a858424c25451494e70931a447c9927433c47ce72d42c64a9aa1e8928ef0a395733ceb0ef32c39cd11573548d7744ec27ceb09291a0cb4ccc18acaa658d1916e7385b9a628e2d45196b05b2dc2d6b69a51371255e48d564a785b84ab1216a4696d58cd52fc3541348c92a2da42825453c9d39c3ac5a88533c13e4a89d36c6a9421a60e74642fc39d4f34d8b1935b439cb708cab253c2156d59c29e7384a9b62746a94216e9d8d62b252ca393d2da16e9f9660cf25459c698d51ac3542a4cf2844ec4ec6b34428e75966468d298904a9a628c254274a35ec34cb54ec36c6aada8f9e60932145949d9a62dc2cca78b715734c24cd08bc9a29d8b98d35b48d13b32c2caa799e28e06f06f33c8d17d34cf30d319e14f27e67b1254c930ff1365b49914727c1a6469572dceb051a7613aa78851650b393a9d8abaa66984f96e2a6b69b627655cb589d9472d6bd824d570db11a9db121a52f26253b2ee5b89d9575b45b5633550d)
(br 127
(k 8 16 0x27636c5acd889aae210d39a674b3a76c486d8598cb235793cc0712f5b12f292829e86842a320f318e8c8a32549b16b312494a904fa4a9a8b362cb397b59cc5b12734c283f89d9465a5732ce16e3f8a326499b3a2c65ec1bdab1465a5610bda964cca7afe0919375ecb4a7651d6b37462c6250d0cb5e45982f57713e1a42dc9a9622d56109b196929d62f617a6d89533c1ba5f88c99673b0217966c66cf31691a51e60af694bf6742f5871256044959b51cb98a785eb365ccb5a661691565e8374bd48c2ee799611775ad734fc51c28e658a397e2cd25059a4a9f9ce1835845e4b197339c27cf335a1d6374b0b3630e66cb4b1217b3756b4ed6d0db17b2dab584686daca05ea325b4db19634473a4afb8614d29774949a873af624ab6bba036d194949b16e5ec9aafe1a25acbf06b2ce1a2bb91f13f2cc67459c8f9ba26abf93e19d215653cd59)
(br 117
(k 9 15 0x17e2c29f97712551c5fc4f5071d139ab084984d9b62ae5b9612fa86b120a393a215dd09d2fc734bc9251c4468b0b12778a588399d2fe2f292a8e2fe4f4a3aae0bf48d3710d4ec1e686a9ebd8c19531611e664855c9f1e69182ccf314f64cdb14f2dc60d2514f5f5190c5b3a14f6253b0a72fe3122fa54824c9d34c24c8d435571350872f44f8c49b68384e99d1472765dd790e717ab4a4a2ae265bf3264d8bf09d29c55c7d84f9e66e8a11b338a3264ecd30cf5ecbea1a0a113b704db0a9afec4869a8e13ebd8cd9874d4374e6afa83862cd999e08f1c4509b613f2aed98d9ae25f4b29a619b1c45fa6a1a639d7b495811a451c7394e2244689b2f2358539f61ce4ec8f13d10a17f2d5530854fc2154718b1125e4598a12f423c50a762f246bba13e2a454c4f9662843246796a14e2cc7d8a12f427c8d1c42344946e86eaae31c9f0b310a55cc9063a4a738cf2fc2d42ae498e72e63589f89f96a598a79420bf142cea767985dd3f0dfb4a196bb98751c3064f865aee9d98917354d0d5b41bd34af28c6b9a5b57908c93a2f423c4c97e09f2fc8d67433c73b160bf5b45b84f8c7464a10710ef29e18ed78a3a6ec9867ade2f6bb84d86389b5e4658c591e196d785a8678e250aae1475e455d8b1af5ccc18234cf5bd9d13b0c739c214cf16e5fa4a12527cce8db0c5aae1bd66d9d2e6b6839c678db46455d476cc51cb70db2ae32cef0e75ed7f0bb96f4d4594bb836c9d27c69cceaa6234ef0db16e54cd313b09f51d7b19b2ae5cd6d41c21416a26a4e93e358bd84ec9f5b407f54cbb98e27d19284594c999d17b5fcb33cd59)
(k 9 17 0x47c08d344369aa5f829d231a27782fa8697e6e86e9961255e4e68435890d7a1aab886af25a58b18b674d3023447cb1254548bb97b27cf324a5ac5e5570c4a7e2ae868c4a9e21a5f9ba23e65b0216e1a6798bd0d327c2f4ef11f32c2dc5f88f2c62ee61d0d1f66884fc5854f2eec68cdaae3662ae58d23336c48674c496b634ab8a166462c83af62f2b49aab68264bd1572544283696907955d6d1890fb13d624b28da2fa5b4b98fe5a406f274b19651fd8109d0c2594a31a455c868dd10a1a4b693e6d89b8b2a0e20e6e8b69072f66a8bd99f18b53d250509ba36c2dcb68c59792fcd517931669aae11f3442848f93e79ab21b16745a58b18b18b27ae09cd33a12636d0d6241a2bd8ef11abc84a83497a31a26a51957246d78d7ac666cb488fae655c9b8a35ecdd1573bc73b020db18d3552517b64cc488696f31ab0831abba3e284f305eaee5bc3446eaf6518bb9872f6b58bb86d8d548cc9987091936cdaae17ab482fcd51e65aada0bc989434f324a132136434851422543cc4ed6126a23e8c9ba3126786e8bf39c214ef60430ed58c498367c3cda118930630ebbb261e61e664d77306d2879b36b6a9e1a239c508850db0993546e86d8d5214738b50b510aee86a91a1e84f8509571652eeb585991a6e8ef0db0998c5a8eb6936142778494ab2ae5ac49af66a8e216b2ac2847796d3542648c9ce234bf099b3609927c599ba33c214e716a354f3564af)))))
(br 84
(br 110
(k 8 13 0x62c5090d0fa7581fc132c0ac61565983e9461662fcd299b5b45b5733fc2a67593b55ccb0c096d2fc658a307d2da0fac48b68b68c95ec3247d4ec66c4c88517b33a9d85ed3b625812bc694d88a36c4c6a8e53ca4af62f61a499266c08d883f9336747d07d07d1fc1f4a4af60fe33d81146c48498d2bd98d64c5ed7f26451c9fb3a1925189fb3e62499ada7f817e42b3a069274bf8599322924285dd192f61a634b3ac08648228c9674598c599d1a1434995b41dc5b4cb1f429e48c690b35b4be8c585fada698cb624eb3cc4fc5f8ce86d31a2461b47996331ac48bd99d5b448c2fcf355caf1891352f64ec6917d17b26ac08799536258b00e26d8f3624692843cc6054717333a9d879aee3e867ca384c87d32436c9b6756d3ad07)
(k 9 17 0x36c2ca196302429c633cf33fc60448c7d0bb83b9663e81f4a15b4f30a993a6583363d8fa07f1f49f0ceb365dd6d2a6839d619e28e7583ac9d0fa2541f4cb55c3ac428778fa2f64a838854ceb2658509db8ab685b5775d50747433c1a6c28ff1d615333c75ada2da5caea0919722da1f4eb2dc07d3accb0eb1a55d4c4ada1d64ca3aab85785c89fa3a48cd30bf0ce9832fd7935ea385faae2f2b794f296658ab85e58123aa385e51d4ecd33ac28e698b8851c5fcabb66cdb02302be8d9aca2fa58d7714f0b74fca5b122da34d9d3accf1791c13626756509fa3ab885c4bca3a5b4a78b91812da5c4bc9d6cd8c08ff2761f43acb906d13f6149d94b47466d6d6243ac8e8c2b025b43bd6513f6257536d25058d892a69d818764c9b17226e61d6319b0c38dec18c1a8e518b6aa66d8518b90bca8e5ac9b34d1d05ca8e24c2dc1fd770bf2f29d99619651d5315331c6746583e942648bf8a3a3a12e538891533020d2475892845e451c9b5b425c379633063e83e9726d9d68397a0fa1e6b68cb0c6b6219e41c92ac62ce58d89107276bc8ab90724ac585e483a765d492aee1ce4ec4ed895b43125b8d09e631292a9e5c82da9da4a2e43e8cb20e5785984ed6d1960b306933c8536d25018cb319e4281a4b6b7a2e82156d276368624b906d342b691a33a47c5ed491234ec33ccb1f4f33fcd1))
(br 90
(k 9 15 0xa12dc1465f8a11ce41ccf08720e1ce0e28e875ab2929a61711422cceb066ceb2d2b68a394f4951d14f1752662846c4c4933224234b339c7d05f9d6699960891421322252517132ceb1690b73ac2c6449963e85b9232bce305b89d89d9e62da224cb3fce315e059523362214f32ea1e6b090734c38d192e42eabb94f2fe1532ca8c8cb166798c5aae16627e69a0e1812762768e95738c23ccb2dceb3245dc9f99909193f3cc47ccb1f4b4853d6909f9231667993605a5894ecf31ce699192c62762d273ada5c8b484959926d5905cc5c87b2cce70599ceac811273ada34aac96e1262d2419751666585cd5908d2e4b6862d65165564b692619e2cccb17b2d20fac496d0b74fd3b13b26a8f9e67f85b5250b90e75b44f8ab87d2760fa564971125b85994632ce32bcd10bca765a41264ec4ed6b434d316910d34d4f0694bcaf66348d564276276869a6c482242ad3f4345a48d5b45ac366b6aee13eb997b027da51f4b4b162ee47c9f8cf15621d930695630bd21c8962453c43b0e1720ab2e4cf20e69a3a2da29e6888e9422345a420e30e2ad232d25b85dd1f5b53b0b48cf2dd4f1f43065a4c98688a166428585157634b75640a23c886ad25c95e12e0e23443ea462d217947cb48bc95ebd86f52327e5a58911f47c8388fa465a5872ae2d29fada11f0b76cd231854fcb4ab22da47cac89f2ad3b09f8fa1771e4cdada07d2b257ad2a785083b83b9562dab88b68a16253f161149664b69120ee1322256d41c0f2b096d0bd093434892f2b4a3a0a7ad211a1e8868f2d982bc8e9071e5870892acb926cd5)
(br 110
(k 8 13 0xb497e1762fc65b0216e3e85fab219667432c9b05f9e6264518d5196bd85cc798fa55c5196e11a46459d350518fa4cc31c869321c4b7079a3217e3cd3567426c5acb7355592bc0c93cc1e68f996578d553c1c41c47d19d5646049904085fc996046746b21a4c97f564bf16616e649e62fe51c1325faae1e6b794f32c316d28c5a6a316bd8bd97718b4d47d07d15362d890a096e50a0e0b32c432413e5dcc91022c4b71963eac2758bf8388d26044d45ec8cb024c85cc57a326489a859a321492cc10ac08599325643e9e6bd83e96b1676058932cff)
(k 9 16 0x1ec559572dc266266b4a3a2cc28e599fe2a624a7f8b317b07f2cd7f0bd8b75fca11355bca79d61fe1665b8a584654f4cc25c59932136309ce5c821ca11832dc2fe4b926779961321612dc29e9292e24a4492316641cb90a79ce1126590726c5845c8c082dc8d31239cb949424abc9962de1665e46059d51c2dd7741ceb34c23a5988912e03f8eb2242dcb32e56102251d0f65b92355c604142c0a760b71de9d97209f936c481bca13bc69a3a34a4d44cab2838c48284c09d631234d4f1a46053b04ece734c0621a4eb0eb185892e43bc34ce726aac8998999121d624c624a326627e599362dc69a3a929b611d5a410a5851d41c9a841d532761e64ed7723a698d78ba9426741f6a39734749f94f2761f44fc9d9a52325cac22fe2ee2ee4cb5e0fab085dd1d2c2c582fd59675572dc266bb83e93e4742eec186758351c998bbae62ee60cb099d4ecef09f1732dd7b1a62b2605350b91c12fd5341c4ec2fd9d08c9722bd8b0c09723e852c9b94f464a13cceb3243bcbd85196e3125e49e87348b6745783bc5793609b24c2d24d95748c26ca32dc7d6f45a4ab8c2af614211abd81e57b26c1f41463eaf224a1f58b063a46ce8b5a3e0fa11a83897284ef2bd590c5a4a6143e84cd252d257a9e0e232c494bf07126c4a8c284948930a4db1229e0f28f8d30fa1364aaf62f262414c448b99c11f628cab0af2542ac4b90761d850c292a5e56914718d2f65a53b13b28ebc8bcaae1a62ad8b13f5cd250ab0ab4fc3ed771462e6b48fa77814617d852d25cd3f13325c5ec1f56941c30a518c2a66448698bb93b5cc53c5cd3f4cd2509326634cc48a3254b7474d5))))))
(br 180
(br 102
(br 153
(k 9 17 0x2f4a088e9590d15dc5ccd551c92855cd553c304a795318f19d5dc2fd5355c2dd750c78b755c16e9f9535d4d50c7aa617aac8b70cb2e61d633a354bf1565e8799a2a3a0e0798ab5dc36c63d7735463d9b53caca4ab68ab8a5b820bca3aab8c79e6ce8bead62ee59c27c63cd99e64d8ad11e27cdb0d12dd5718f41c4fd6b6346445e54b5d455c27ec5b3a19d322c79775d5a505dd57674ba85f8a3a7e83ada14b0cb0d523a6da9ec78a7ab25ad2534c1b613e17a2fc57a8e8382c5075ad9d0ab99d474b69aa0a38d56751d2b262c51d6d5d42f2a395a2a627cc114f28e5b8a594f494ef1570beaae13e55d8d30455cd50d5182b985c55717f6b4b98579aaba82bc5baee262a382bd472fab6879b163fcb5b3a16e15e79a0e1e63fc15e79aee60c344b1ad692a861576742f433a5ead62bcab9825d43066d85fd4b08e91ea78b763cbb8a1ad6928b198115e35a7a8588a593eab95a15763cbf85b48f51c2c6bc97f5ac1c65e8f91a2bb8bb96628e53d4332d19)
(br 159
(k 9 17 0x18f2ee0b18933acb716d23e7987aa32ba84f8e32b42dcb685b58d584ab85ea866a83bd8d2864641772dd756942eaac8d2aeece8d098f0f32763d5775b441c67575182b29a211934aab96505e9820f95dcc5b3aa18798db2763d4304bd5b462cc68b6b1e695610d50f51aaa18b6ac25ab7e2ae22c7986759119d62cd516a0d33543543446ab16ab86996ac68598b98778d3564a73042aec58c58b717723a3bd9169434ac886ab166985ba32ba85dcbaa3e3d448c69b3aa182d51906a96ad2ac20d52eac88674d50bbb3aba8bb98258d435956b0f302f48f96e16ece8f35b5612ea1734bc5b5612ea6aa82182594322698c5965695571a55fcb094311f0d355c34cf31652ee585430ab07996e14a6d9a26082dcaba1a50cd563417a47d611e63423cc6daae50d6d53c3d42ee7a8db55c9d8b18b1a9e16658d612f42f4635411aa31697817a36cd526c5b8ab91a34255c5ba5e17a16eb1a82c78d58b099d4ecb9871aae3d5770b760d6d086b1a6445958116b2e263d8b2d63d4b798b2ae59d8d0d16445c4cd965605c113b3025ccc798b67462c3045cdbf0c13544759d63c33ac586a86798f62d4f14f474b0ad650423c5ac608ab62cceb3635e644b999d5c5a518b0ab93e504434a08bd3558f5b4d3066d6b2eeab9732da2d61627a93b16b24c52cbd62c644c0aca1a6a78684bbb16b09de04daae5acc197766424cd117f11d2c2c596d1a56f460db532231652d9d2f431a698b388eb3aabae28c8ab81bf2d6a7bca1bb705b31636f58d33a5dd6519d17755c60cc8aca5e8b599b14f2feb29831a15dcf550d25)
(br 165
(k 8 13 0x55c5d4d128228279814ebbaae5d57918118f58d61019e568c163cdb09303048762d573cc6343cda55854f09f179316c79232ce0f362c62d8f53c48d6f494344bc8a79813163065e85dc57b1663c62d7f48c2042fe9197a678c782f59b5fca79b6929de2fe5a92f12f64c2b59b2fe1e6c5a9e2b5591e64bc634ac9653fc595630db25ea79a21aa67541060a9e58d7912319d6fca086aa9e5e5771650cb0a52bc33c5d5232f5771773d4594bba9e25eb18cd8df8ccb5ebb8d2a9e2ee66d7f5652550c4bc14f2f2c7b1ab083458d3040489a2df9a36359d0978d1996688c7af2ba8674c58d14bc6d9590d160c1c632cd15dc674b18c5ab260c14a48ce35dcbd49519)
(k 9 14 0x3220c153cc3b1a5e45e59d2ea0db3045bb4a0d353cef0ce8c129c5aada0bb98f53d6d16346462ca99733bd2f07d02c59d19d35456869aea5f417a5cada45af21aa34a698bcada464b51a505e457b7ecc869b1e17a2dc685611822b4bcb462f2c3ada68a8e1791a2ce84f9820d16845e8718d16e5251252bc2f4b084f9b63cc7f0bf17d1796358f0c6b1ea78a78a72f234427c58859495c106fccd93e928928d1332568b55b4d30bc9aa0479125e9a615e2fc9782fd6d34d991792b44794f2f2698538bd3043463ba4ae0836d6d3449b05f8d35e4a7864c831c634ca716d05b106ce868cc9906c58bf18b08f2f4d30811936bc2c49317e34d794945dc5ad8d0b13d419d126cd92f4958f0835e4d13bc1a6b58b52f229eb68305c10b514e3165e49b2eecc891891936342b09772f5256942fc495c10bd18b35e5852569433a6992520464cef0ef3442f4bb92f5b4b74ec51c9d95316515324637e9db0e19f61d7729c5f41d6d18d19e62e2d8aea1c6568c697919e2bcd50b71e61c6568bb96d2ea6ab0e5a822caf1a61a131a34cb6aee1e6b296e4ec34ccf19b36d4f0c6b421bf2f2b6aa610e10e5858d1eacd8c6aee16d3ccb0b4a33a3cc5b86d8b72b5650bc9c5362a994716e3ccbbaea68826d590a52b213e12669b362c45b85b96f5953b0419760832dc3acb194ad78294eb33d771af1aa326cd96536c342bb97517f5952349543))))
(br 96
(br 165
(k 9 17 0x434b91fe4c4be81b6df9222ca31a4356327a5c8de886972bb8b19792946355934431eb182ae679067581366d9a27f8a1a62d18bc898b166043457718b10d5e4eb0ce9a2ac94e1aa1d6b09433ec3445a8bd1ba34a8685c926c98a51b60f331ec98a5344b883acc58db3fc24caf14a5e824c798db464f90ff11963d670698db50c50d6531e86b1a2ee5ec26cdb286be8584d36154f05aa8618f5fcc48738ff50c465576340ff5dcb3b1a5659d08c9e6c2a661e63264d9190c59e663c63cbeac26982ce8c8a79a6798c499d31aaba66086a9e6984d9aa5a810d5f4d353c53d1929c62436d191aa17a51cd30b99ba3552f3ed1d0569b643424c5c8172568bd63c4e9b6a783bd4f29418f34ce7047b1e9182fa4897a5dcc78bb85c88f63c8d33c3164e886b026d86798f2ee30663ccb294eb0d51ce09563cbe853d8f39cd302f48f2aec79b62ca5dc2f4568cb1a6c785cc3eceb1a6c797733d194744745fcc7b0a30a6657d1850711776944e97ace8d156525)
(br 153
(k 7 11 0x21a33a8e98529ebe8a530a3687391d33aac874d4f5b43ac7396a2b24948e8ac94f614d693a0ef54c6151d14f5f43cc41d535b436c2faa79ce928704c4a9e6746f56d55d81098b3aa78cb1ba0da73afa2ae53d1d036a9eb68c49532b235ea1b1a29e1ce635430db3bc9d14714f54c54d891af31a53d1913a1b677b023987f9430a506da4ac786d9ce1ce65a9e54c2e48e89294339c32d4f0bd3fdb7083aa651ca786d832d4f39d2560497)
(k 9 18 0xdd5645b4ac9a223e23e5b8c597f14e738c49614ed4f0eb12f4c45c8b096b4ecfb05cac253c5dce71614ed2518d2da30a0d363d8d53c31ec69f60c7a9e2cd8d34453cd1925274354678e72d43548387f9a20e70db50cb7276a78988a52767d853ce7069a9e9da4ad292e2c21ceb18bb9632ca928a71612c6b58498b6a763fcd10d10b71ba3449dad6ac97627634c09dac2758e768cb509d90d584b396b3ec6e5250b1b1a3742dd0d2da2da31a63cd321a92820d0d3422d66d9e6a7b020b586d9e68fa9e23e7d925159344123584a18b0a4a7594f2b224a8e86d94a5e8b59610c29e6a796d16b1a67d8474d54953b5bc564bc93b08d2b211a47847a3a11e368698db27417e9d9aa13a5c85dcb92764a8bba1a9285c9a22f24749893b0b927a5b4d10d32d616e9785ad0d16e31a4a8d13cc4bd7d09d17a474e70b736c9da9e2ee1221b65ca9e2eeb68b5891aee5f40da69b1615e5e8be9b69d8276c597a5c55916d13b18b5acb897d34c435732fe8ea4a3985c8b6a761a24eca713b2625b5870d1276b587c8d116d1a68691d10d5f54f16b1ce11d704b686aa863bd3b25e928a193d27628675ada4c4b28b6a1a2da8e869a7a5a89d93d5ac5649e9a21de23a3bd3b1c55b4a1a4a1656d44357d0e0afa8e8da9c534ab6a9e3084ecb92b227614ab69315e429cb6b0e07791e9d8b68b917756452a8692823d3b13d5648ead65db262da4f4bc85b46da1a21a1b6564d088a5e58d2faa78a78dd27a31abc8a7a1ab58d289d0ef05d9674ecd325411d17267a7e11e31e69a760a5274db3e453c4759d5c44fd0d4941724749e9a6434b684f1a511d3e4b88bd069b1e2dcbea1a7596ac08c69590758c9a76bc8bcb62262d194e23ab58c685ad8d434171184d31e68e8bcafa2eeb6a9e14a33c2dc2ec48d3b5b4a19aa27a5cca19d62864bc50d3b32c0bf6345891d0b72ed3b34d255bd57)))
(br 90
(br 165
(k 8 13 0x32c798d50ac9aa4752512511d171092b06979d66584c58f2b231ebb8c7b122624754715748cd518918962c29e5c9aa6893623a47ca784c575161474d508f9964755704883b9726a8649ea29e6588eac25689f86795766c33c39c55a9e11e75b1e15a08eb6673a9e18b4758f5f4ac8b395748d2508f0e725455829e499727581f2c58932ca32d4f474f334c17a758688cf1312ee53ccb23c6886895a32ca7b6673859c719a233cff0569a6324564d148c33c648ff0738cb2e457a9e1a2ac9e631a53c39d0d14f171564af2626a8172738e358c7582bcbea4a5943558d53c98a5ea183cd2513a1565684497a1e611e678c70494f96348e9967582f4c71432f2659c60cb3fc2bcbd05c9e65658d34519)
(k 9 15 0x34c31e699ce928cb28e56441d5319217d39c799472d61e6c49592a60d52325f5472da1cea188caa619215e6a8f51ce0d52ac73996a7b261ce24a24a738f353c53cd52821aa21abaa8ed28c20c995ec794f1672ee1d6bf94f08b17a6a9961aa50cc914307f29e659ce073a4aa79590a7a4a7f8f53449705c99e0e750c7a83ece75b4d109dada50cd52320d13cc2caa19252c27187999e10d4c45b49889d9224d85948d2e426c9d8bd474d56942322dccf05b5612dcc908e98e73823c7a88e90d17a30a4a10632462473a66474f3075ac2839a6c08c69a5175312b687f9a2739fe3ad6d14a2e438d812322da2e4d358416e4bd630f55ac73a860d996b50c7aac64ec9898123ab28738a19aa27650c5bad6ac9769f8b88464f932c3e4cf1921a52dc694d3312312868d29c10678d34954311d584585895f41a64a869b0e50c5b92f4f43ba25e6ab322c2625b50f97143e43e52f7056d0e0afa23a3e417a929a62fab0b4a16e9e98911d464434172698e33e56d604610c693d4ec24ce709b092a7e3444d92f18b4edb309d9aac3ada13d4743d44fc75b161aa8e93169418b23ad9a7e3456d05e9aa3443456d4ecb716d0839751b362d3f3d42d69fa3a30e15a4a9720d554c61d3b4c45ac9da7a698c387b13f0831ce6786796ed984f9874ec41c34d751aa19f3546795a5b52306a987634baaa6a1824633d8d2da7a91d1433ad192ed57))
(br 165
(k 7 15 0x2b424d8f53cc589b15a0f92b54336c12669849a9e2bc23ce73ccb9073a4a2c4c70929726583d48e94f15917d53cc484748923cdb18e928a385c91d1fe738bc93308ea5e929d60ff50c779b66597a1333cc658eb1de648156998a0899b0a388c2a9e6596115a6e8c284b84787daf662c6bcc5b124da3a1b328662cdb2467a82ea694d34749e99d4c417a25d25564d5)
(k 9 18 0xb908ead66a8c91a525c30aa0ade1a636d810b919236c50c3e9aaac81aac69414ed610dd05b8d34ed6115950c564d529c50cfb06997231a2f4eb4943026942dcc93cc17a3d4c085e8b7694d30bd36d250d331aa18bb89d8b762c4b82dcf50c5ad63cd1d5bcd553c5e42e486a4a3742f4698c76743e45e8c711f0b953cd319633a648dd5f461c4957d0ef5ac61d894f413d24a434d307c9a6c69720b0a4a6997a11d2f4494b932c31a7a9592621a62dd3d0d3474d514f0b0a9e6986588f16e699233d47584348936d255ac5b9470f54ec2e292ab253c988929792e28e9aa0f91263665e8b708f254d30d9a4a6d972d284eda50699a56354f3741a6b594f3247307a8b934c6d85689e9722c26494e31a434d2a9e1f22f5790634f921a5c818462cd0b3a5f49e9a636cbd495810f5172374474d517d3ac246b58fa0db2dc7784ed6b34ca194e1a54742866d86996e3cd8d53c3d45c8b105e9967582dc919a6246a18cb355255bc1ea698dd11d27a6a85e8d5286bc8c493b13134c9195305d11d27a6aad6276355791790d54ed4329c34c36c6a8b598b18b474d34fc2dd771230e75dd431431aaac85e8e711d1726d891862c4aad6699433553b494bb55c31c6d8cb0f31ce36cb90ad32436c2acbd0bd32c648578f514f1de8e9aa29e6e86150714f4946589297d2e4568dd0ad3258118439c1de659aa1aa5e83bcb916e6d8494db1252f58114337464824aa79ce29e5dc5b85ba8e33aac9aa17a1aa5b9b60db494b90989aa6486a9bad28e633a33a5dd430d30c93cc694d506aaf634d0717d50d471071aa3bd530d502dd8f34c23c5b9b69282f52532d4f25d33)))))
(br 102
(br 153
(k 9 15 0x1070c78c8996a994f1e610754c51ca9afe56ada6c409f55c3cd5329eb6959304d2852557107107083b22b588394766d531574fc41cb5a92b683088e9717a4a4ab2ce8468bb96b6941bf27c2f59b1c36b5472c635a51cd08e0b3633664d8f53d6d05990d694e09b51a128ed689b9670bf97351c5897755d9d5c5250a394967c6453f13f62c316acb1e28e50567055aee41d531572ee5ac2feab96e0d32f468ab22d6a4b4ad1ab2c79672ee3cd5727c63cbba9266cd68435572b2524d52822ee31e6450754d6d0162a3a625ac5baae0c1af25ccc5a8e23a354db2d6ac82c4ac98b41d530a997a344d6863a92b69de26215eab96b2c607f33a4fab2564f359c61ce31a6a3872cf35ac26cab96736d9f1473bc3ccb59834fc55cb69635fc5dcff50c2fe5dc5258f2dcb58659b60f918f2f2c9855aee65aa68caea15329e2f2779a55c45dc5c4f31b6a18bb99f2fe12627c69466cc7aa67985e96e27e6daae59cb18bb99b2c660cb5a861812e263dbf05baae63c6aaee2ae156c98509e650d9b2a6a7ada0e2852c77674790a18ef114c130218246ae22ae5d45dd072865e84f8b92ee182469a20912f42dc8d35455c778c58d341c3bcc7adaa9ab21635d46a96d05b57732d535058d)
(br 159
(br 198
(k 9 16 0x10d2765b56116158c15ab686aa86286b0aca16d63cb2aea1e62dca18ba96d2c66a9195642da608b69aa172ba86087785c96e6a85c9a6ac848d591a6a186e8ef1a60f95b57f172b0859434d592c27985b45b50d56434c678b9584b89aa5a8c08ab975091aae59cd55b434c678678a13540f26a91a21a5cab217a1de4646984d9aa3b86796a2e56122d6b16b0469226a82b4db55c3544696e16ebf88fa860699e656834cf350c5b88696d2ca584b89aa458b68594d32b4b087596e10d5645b5612e26a96aa785dc3056b55c1435ad772c65b56529e2ae594a7ae217253cb587cada2d6bfac206d2ae608f30c12e434a5c96d157464910a1aca3bc5ad77232bf85b84f8933048d564d108682ad1f2c6b699d5ac58d2f10d16613b434b713b29e8f82da868f22e4d558414f34d6511f5b423e698434915b5613cd411aa34c97ad61736657706ab42342bba9e1eac1834c355a134aabb1e07717372431e3bb4aabae2322372abace2e22e297ac629e2e2b6859d4f2c6152b6b2217f2da479de2e61eabb8dbb2214f78d71171322b18d79b6a1aca29e3bcb38e892f17325eb89655b41a6b2a1ac08ec858dd966450d911775b5751dd08696b1a2ee9a62e62d66b53b3025c5a50d0a1a5acb29715b4694d6a32b081b6b6a9e0d52e6c7ac62c62e24356d584055a9ed09830db14f2dd8f5b410d34c34cbf53d6b0d32dab1a7638221ab699d03cada5981b56d2a46f4b708f3bd6550525)
(k 9 16 0x316b084bc31d4916d5c43cd596745b4c119f5856b02a4ad182d1aca0c155c3cc34a60aaeb68695655854f18f2ce6447786994f0bd0705231a6c78d2ae24faae1a651dad25e322b2ada0c10c16b4bd060b4a86ac2928a48bbac22ee524372bbadac59a52da464bb943584b53060b70f517a69aee336688678b9355590d31b92dc548ac9313725a85dcd1644c0aca2ee1aa918ff1572dca70e4a926e42b2c7ada16555d912e216d41c6052f16d3cc77062db5564d0886b220d5564639571813e497ada5c8b292f1e61361f4d50f30b89a66a96a67ad62c22c2ce831eb6963584584eb2dc3bc698b696e6a834c5856d47cf3504316b694b0b68d2b5e59d4158c2eec8aae3161736856d0b19a61d625ec5897a1ab691963c2f477aeeb08ceae2063dad306b697a2da8697160458c0d32a5916cc50cef302b2a4aba84ed9d19d5dc18b70c855b4b88bb81a2698cf55d750d2aeab18df879aee3046a850cb696a28666cd2aeebaab217370cab8a18bbbba2e63556d2d56568c1dd2b23b83554933d7503bd1d06ea3a699432eeacb3a31e1e641c8d19e5598f1f5644b89733543ea19e559aaba847ca49562dc638f318b0d35d46aaaebb8bb9822925cd2f5b45b426cd50d309b2765dcb19aa5a82ac8509b14e6a92f286e18ce8c8aeaab82daab9a260acab58798ba9aa2d61a6799755954103d4508d35d56317559c58c51c304b89aa2d6df81826a936c78b992331e2ea7aaee1b320ce1a5eabada157644b98c89733bc19e3d57750c55c6dd735b56549599))
(br 171
(br 192
(k 9 15 0x1230bc9d6ba8c10ac9d6928dd09197548cc796b25ec38ba8ad2d4bca924941d6978db53c0c15aca79ba15211a928b730e75827d871f254c13e92a466da7613633a62c5cc919b638d25071a4a459870eb2d4bca8eb6823c2a45ea46928ad16e30451c6e9961492f2478cb12f53c29cc1052ae2929d68c8608a59b61829d85ccc14bc524b70b0a5e4ec584cf22c126ba9531c63056b09b9d62ca5b59308d152b989b8a3ae6b885c4a50eb2a4589c6928498b898b2ee92a9e7787c96d13b19e2dc63c5b9b6b28b74c4679b110d1f2b083e56115aa787c8ad5242b5070ad16e2da3aaea5a85683c8ad2d4ba8b2982bc8608525752d56b0870a915a3049309310e5889184c55330461d3b27c1de27ca795a2445c87591e6d843454a765b94e1e633c152658ba23c54c5d54741c33a9d85caea5b87c82e4b53cc52507584324838dd15348cbc879a9e5691608f33c2a4eb0bd30426d992e21b60b936c4f9d608f2f459cc595267a9616d51d2318f53c16e7585b93e2cac689b0b288d26cc12c22c53b494d3)
(br 204
(k 9 14 0x35436c4ecbb0ef1b619e6a96e1aa3e49195e2e648d755b45b5590b713b2a5651493160f95d56d1495649d85f8b115e19e778a496e6a87591d0e2b1a5d4c7a6215a9d82e87c8d32b56d1650b115a3c8a13557922c3162dd650b70c125e9d8ad13b049b1e9189d9b66aada16e17764d8f16d5f54918f0db5b436d650f909b59458a7613b2962eaee2ea594b6aa6bc82ea83a92292978a49752dc0db41c7c9a6292919aa1de609375aca70b88e3112da8f519b0cf5dd4334c2ca565a36948c85257714354cbc92f5b434c54ca38f925eb6ad6ba8798e319e568b2838c8d2e24bd6d098ada41c5b52326c2d6ac9652e219e47d6d34c5e4b8a866a96a052aea2355916b0930baafe5b8920895249d8ba2c624650ccd9264ec979821e626c62c838e8a92ce91a1075243cd3b17751c7c95ab68a99770c11de9d8838c115ab68608a995a5d54319d24641c8d594d10d310718248d3b13b50c34d1d2c629616e48d435dc66c1646352308d64c9193e4bd8f12f68448c2fca50c127d9b19331e0d563d2312f68430452b364da7616e1c63ae6ac914ed770c720e48c31da10d5050982d09070609aa9189799b3ac9b0eb17332c71aeea3ada2c65dc2463ac695a11b3356bba8eb6ae21af3161822fd9d1a32465ba8e13b26cd312318f26c1aa6fd9d31e4346858b0cb5dd475b433c6da6e17333c69a9614e27c27c91aee0b71644f94a0bb284cf0df93e354b2867b365dc9b021cd293e36c9b30448c6bd7752d4356525)
(k 9 18 0x1a65a8c10bbb5e868cf63cb3b62a798b14f3bc382a7ae204ed252a5c1098952d9b2218b29e6099169453c688c8a4a48c36c4ecd3b5e66cd99232eed8a86b288693709117f2ce1de528e6a866088c95a68856891182a788c96aac8b38a795a2fe60860ab2be8296d994334a5484599d15aac8ac8a99a260af20c15e463d1d3162fa6953b1a51e63669d8cf53c4946d92f2a61a24953b18b53cef0d28b92469d96e3563363ccb91794ec64d5324616a67a861ba24a2d4cf12f31e7c8b72468cac20295a1326a78cd92520cc39734bc1b6336799a61a6d385a8d154c54c4896124a918a9ae61ed36c91b0e0d17257750c29c6994f0c15e42eebc90761c41cb50ad33661cd108b16a61c68a46336594c786899b25ed09774953b5b463c5f97919e19e5e463d9d23e62d4918728e988c79872f208f33c91a4a2628fa9616a28e83848947091524d50930b53cccb1492a448ca3a4ad28246d1aee5e4b59472ce10d49468979177177745491493e58f25e2f2a9ada19e14733d8f23e316524525316942d6a4ada5b8172a396b0d333c8b14929c28e839a2054a8e5c4eb1592e61526997133c3ad4b14b5dd2514b04fa0e68aa6778d88a918715316abb8cf17719eb5a92344524f946454ca39651712ee19f29d5361c36666d8b1712a666d9114b5fc66c5fd710b95dca9b0e28ebc96a16d66c1b683aa651c16e5fcf318754d7734419d34aacaee1775659b05eadad08678c8a46b28c69635c52550d75)))
(k 8 14 0x2b268b4a53c47cd28224b513e2628f85a99eba9aa2ee584cb0bb8cf13e5a8b29593445bd41165302a79e618f564b798d0ceab2bc8605a558459c1d6d2b1e362b7aea16f33c302a79b648d654942fe6894f1772c26a8cb25e35a53cbb8678679023165dd231b6b28918694bd046b3acc9d6aca4a778c08bf8c11630933b20eb2d5af5852f2b2c685fccb0eb1965dd492b25e43aca08cb2f2b08658d12b57517f2ce5e4ac82f5ad585254645f42ee92ab22fa47cc596f2ce0f32825aaeeb283fcb195924459c488cd99d35eb2aee26247cb397f12f5dc7986a99e2ee7f96a2de1634bccf2ee2c6bf9873ad7514112f19e36d6333660cbb8cf53c0eb2eee0a9e7f9231cd33a53db317d1fe36d630b7892aeeccb16b28a797f14f5dcbcab22c65641dd4f17233d6163543))))
(br 96
(br 192
(br 159
(k 9 16 0x2f4868b096b0d69b63ad250d8b12a78a7b82b2892b3a0b09d658d252d69e8378739f624a16e738aca32638c48594b0b12a789d8e09feb589994f464dd052a4a48cef0aca66232a78fb16127a929b60aba9eb296b0cdad69e8798bd2d635eb8ab231e31ea796b2765c52509b18f24a758589f62e56134d8d18d0798db0d35ac7d9256343ed9d5853b2b25bc585770dd1a6b597316151c34d6712552c2b2bda9ec28c6ae22c25ac3ad254f49d1612e6059ad6b98abb72c6ada16e2c25953b16158c2e4b1ad660c306184b090636cf30d307f91d3756b29c2ca58463d6d0ab9ba9da9ed1823a6eaae594a78ce8b5b0aac93205c94f2d6469632c216d3acbd33c08f55d6d0b32765e97123a276869a61612f44e9b62c62ee0b351cbd3ad3d49451c6d8c28c6ada564585654ec978ac94207597a275612c6929f6d28b682da5ca764c4494b5a3a698c90e733c11a5b45b8b6a3a67848c48c9da4a51d6d157594ac84ed6d23a4f5890f927a2f486ac22c27990734c254c93acb5)
(br 153
(k 7 12 0xa7b1ac485cd8d55c3ac382435712faa7a6a19b20e37e63d8d66c34cb555cb3aa60db15230e869e619b36c2b4e74954f08eaa6b584756b24a16aaba8eb683749288c8ef674464bd9e65ad850ef2f6b883bd25157464bd8a9a0e23254d6b2f4634ce9674d559)
(k 9 17 0x594594eb0acb266254f09aab26742b5655e453c3e4758dd4643ac34ac799b2faa79a61d67783264da3a18f474568a511d2758521a7dac215953c34c658cf16153c232b0afe758e72d43ec185475654642ca549ce1d677a5e13539c2caa79a62b20fe2ca63a9e31a5fc63a3a6d81b68eaca0bd594ef0cb5ecb78b7886aca698c28d6aca4357908eb0ab98b2ac619d0cb235594d4246bd9634f434a4f4950699f28e833c9527ad688eb0a1de1966997a435613ad250be90d584ac85e8585a51a56d50d31a5f5350738ef2b468c31e75b4a8685797a1bd6242dda51366e86bcd28b7434db594346de99b12f342d2ada1b64d41f2698e72344a9a518747423c23c6d9362ce6582958d284bd0db0db61d3d05953161ca78b593d12a2f58d374474ac9792749909d07993d4742bc4da762ca4f44ed6d0799261e64f92316ed2b0e1d64e85dd0d16e1774c49d946a79ba3bc34a8e9ce0c695a3753113129e4e825441a1a2624e856ada9d88697230e9e8b589e93a8e9a65380f92e48e9a609d4745e996738548cb14f5c48d27a19e5285286791a9ab1a19e32cbd0b68e723432cbd048c8f1724691d17a67b4a11e18e7393a19e8682764d58d08f4f45659d2342a44aa3a34a5e84796114762cbc93a09d23a9da1a699d613611e434b90ad31a2f56d0a518d2b4ef0bd13b2b486a6a0cd98f23c509d61d64d89e9724749d0bd23a15226c1c4eb23a4e8b598f435a536d2505c9a614e32d1d07c90d2e44ec9ea3a39cf30f92e22f462d7d12512a8e93d1a34d48685e8b2a3a4344ecbc84fa6227686886a9eb686985097a4353d1612da9a8c223a4f44d84aa6a4342e48d13ceb2d557)))
(br 153
(k 7 12 0x32629e2f252a6a2e631e66c63ca18c3b12e48738c4b1ec9a9e33631e5acbb8c7b3654aae54d6d0bb8c49434c57152c2ee8389bad650c55cbd464779430a9a0e50c850855c439d3508526e10a579a2c982da9f9532ce798a99076745dd4325c464ab94352d59)
(br 159
(k 9 13 0x5b47385cc5c5251a21635cd930b5ae223c509b34752508d1aa3445eb42d2adaab94b15717139d6b5ad7147c5c4bfb1e1522a51d0db2957155c2f473a76d29b95b45b58953c14358cb9052d256cd1d07d9d62e56d16d4ec50c9291d2da7f93114310d6942b450cc4a1a5c8738cf1892fe6e8db4c439ac48a5b821ba735a5474b6a9eb286d8688a79b6528a79253ac2942952514e5ac354b502dca3294d105ccef1a6489f69d83161b67da762ca7fa460bd3ac2f4ff1d159463cd09654eda506a8dd434759711fe0cf3fcd15cd6d04ea9e2ce2d49296b2543e43bcad4ec53c56b0a2cab685ecc79652da1b6c495a68972b08b68799fe2764d8a50d195a5b42cc8d2e434c4ecd51a25a8234b90b926c528c287f97a1a230ab29724c859cd134a9d83fc9d9ba2766888e9aa5388e96ab58ab9610638db2f4678d35ac55cb59a25fc2f54302dd1f1af55da52c250d7153c6fcb5967069985694b7a762ce5ad9d13b64cbf9433ed59)
(br 165
(k 8 15 0xff2c653c1b67f86bd890a188d344ff24429e488f908d494eb0a795a1a65dd0d14358c29e7047f95ac497231e1a635ec4a9e2ce5384a96a31e7d88c9b30e75ed25475650bb96329e68cc5acabe8698c396a0b54bc799431b6a785a9f698862d1d2625c450d634f42e22ae86a622e5790fb24a3443bca5143232b18b19721835ec778d363cd697d0ef2945f452b4a326c4bca13a2ca868c197a1de5287d96763cc4ba21ce3121f28c8ef1a6569852e54f11f0c2b1e1f2b897d53c34c26d4f1831a67daf635a3e46986bcd32d58909d06da9e1b61b6c78cf4949506da4a1b6a79f21933ecbd4651d58435463cbfa11264c28bfa6a0b8aae1aac9af2346b08d1afe5a817aab9a617a2e26da86286508a1afe2864d4c2b26a7833c2f4db1ceb081a65eac2c99433ec1a6b0850cff15e53d933445c45e9435f559)
(k 9 17 0x2fa342b68cd8bd5645b5790cf92f1de9d8bcab24c416e698e753ca709b93d2e415a48caf56415e9190d4ec2766d94f294d10b6ad65f4b089d943594475711714d436c32d351de344a549434d652fa6fcf31b62da594bea5e2da9d8d9aee2ca382a796d2b24c8295591d51775c54f5e435415e6e94f1aa4c84c9b6b5852857a9e27a5c9a213227c7387397a1ce4a8b693b10d10d2e24f8bd4742b24c9234c45b9ba29e2da9d8b9354344a529c5e49e846ada5c48ea4ad280dd4754f59453cb8a62494be8b9a7a5e44941729e91d5f5c90d293b37416b5e5a526430e9d9a230e6954f17715a295255b447466c9b8e70d7b124c97d53c69453af21654ec53d6d086ada5c9a2143594bc8a52da23ab8a4ac995213735435579047ad66983756b09ba766a8e729c4dc5784ed8f21a5c9a21715844ed651735b5250bb89913d63c9dada584b88919350994f41b64cab2b58b685b53b15aac8b69726884756b161276be8a1ae292b9227a276b296109dad62656d025e6aa765c56d5e45b4bc886ac25c44f51d49418f23cbd17929d59159344294564994c5a52ec62c5653d1375e4b2891ada3162b24c5790b923a6a94e1a611d34c6586e8cb64d3b0519ba2fc10e4c8a734c5b8c719679850d770a93cccf1a31e619f4ed433266da9e2ee66c2caa79722465cca195e0af14a918b94ecd10698b5857a466a8cb4ec29413e9d9a631e66c50d7714a679d62e63551d4956f)))))
(br 90
(br 192
(k 9 16 0x1592c24942ca5b52553c152508b911e11d464c91e6a59330a5a5e2dcb188c8f327e41c5b9924ccc70c494219b285250b6a4a2e648cb73d42da8c8b6a4a5c8478b717d254c90928b712a0912dcbf33cbd0bea5e264928f31232dcc755c5dca392f19b5b4c887c91e6bcb9a4a4c45c44ed254355705b96d2ca54d5725e4d45ecb693558c4d5195e452c274b6a32a782dd770af2e2a394f2a62ea3cc5ba329999616e27e4ccaba4a23a2ca5857b26a29e9f865ac64cc0a91f44699610e33d350b919e54c54ada10e2445c976ab9f214b1572f253c59ac6658758a3a3a9997a0931524d54b0931669f85b8cb0c396e5f55726ab18ab89aa4a9998e7384954f16e2c253d3f09fa4a4bd63097a325ec9a9611e6a589985b95e5d44c85acf54fc51c5b52f2a675923262ab89d8af0bd1534342f5793ac5c84f4a53d49885fceb1194bc7f87c95e35ea7a9617d3e49888cb5e18f4644953552d630a50af2fe7a8a39d635ea78b94cccb04353f0eb55c4fd1d2dc10d4c55712310d5853f5b42ea52a6a05252f4754b2da2c29f8b68a555d19324e30eb0cf11e59c1cec7a9e9289295a0c5b1e59d2523eba84781f2c7972a795923a7981364f8bc85bb165f88f29e758b914927a2a629291891a0e27a6353167c8f85ba9e12a17d2b4790b70b292a569222e4cf3d44941675b53b21a5c886a6210e8e8b098b161434bc94f24a18d584b91612ea30e4c847a4a27651cb908d5e42654f5b4eb3e5571250a499e2e49d828ccf2f2192479d62f2918d7a62ab91f0928b963d4f20eb181264955712551c53cb71e6758564eb2ea5ad850f31f2bb86596b2cc5b455ccb4c41e6ab95341d3309f0f533c4342f87c92221c5c45ad6d27a2d6b29753d4b70254eb2f47cac21361f216e489d63162aeb6a3a2d61572ceb2b662cacd84a96d51cb89ea04c8c791e7cada59455ce72e52507aa8e8387589b0b29616cc53cab2e4f34fcd3)
(br 165
(k 7 12 0x6141f58b18b294434b917719634431655cb3a866782aec599e699ea19e4bca18cb2c27f8718bd4942f52f17f32ceb0cb0bd50c2f58d2fa7a832cbd2946a83666998923256972b189a8678d14944d4cb0cf1d64fcd317727e1965dd7f0bb8fe67839da35c5430869726a868856b1a8cab207c9aa5697d06a99626a738c91a686a620ee2c27386253135439c6795221a1e6c58999876d49287c8cf584d318b14133cbf96702e5b13e5614651d)
(k 9 17 0x2ce5ad4705e8869ceda96b564286b8869a32e99830f52b24c48eaca1723d46a8c90f523a564d31915b4c48a495946431eb085e9995645651d21ad28b68739fe1aa9891d1593d593214262b2816e6ab4633c664489a2ac92e9f87385b9d629434cb90f5262a18488b29ea4c54905b89b16d2e4d52322d65c4d291950d591231892e25dcc79aa1b350c9a9ce1722e26aab226e54d1d1870d35ac5dc648b28a1aee5ea461a6a984f9a239c679ea0e725e6589192f38c50c50d2525e5b4495352326788c9351872dcc93ad572ec10e6987f8ab38c7389b16e2461fc5b8ab0f526c8c98e1912dc6ccd33122d66cc97a862da8c86899907d1fe294ac97a2da8e90d6946d4c49a50ff50cc69191495b42dc638639ce34450ccf05cb6a6a8a19892dac692223accb26428a18988b93542dce70d533c972ae1ce28239c919aa1723d4739232621eaa494108f2acd316d0639362da508b5a3a18e568d14fc26c7a863942345412dc1f48e8ad1a68c898a6a1a62dc4fce72d62d697a865dac61bd31ab296d29228624a758a19c628669883925505630e71230918ad325770c909f2b4a4a462249f97a698d119639cf514716d48c7393126c27e4c4e329439c7a9312e44fca38e7474324284a193168c3e97d0b694361cbd16d4744c4c382a6c8ada61cbd43417ab298b1433d48e8cd98f5b5250b297a34e63ca9adabc9d6ab9520bd34451cac95332c2dcd51ce2a628698886ac631e6956d16d5242f45e51d0d2aee4fd6d564850f31632ce51ca99960b758c5b55315e17732cf5292718ac8c79967385649b0a393f474b73549716d11d51c32c738f550c1d63d4cb54c4c45acf52faa4830eb697a2a651cf51724c43ad1d16d39d572a533)))
(k 8 17 0xf5086972b2818f5047d9b6b1831aa1972604172a19813ac7a91d5943ad492f42b4302b6a4a27432c4e8e317234cf512516d2de698cb0a9ada538a49656057914316d434990d31f2c792f336b6943067aee63cc08c5b369a8ceae2929d62ca2caa19892a638c73848cbba86181494b8a7e698264bc9a6a48839967a869831ebc96b34ca9ada8e97aab82eeb696b48c29d0717d2da75834c994c44c4b5a3a16d0bd3d452ad64753f3245b45b4b29493fc1ce9f856acaab84956d3d4d1034cbd3ac32631e75ada658f50db2623d56716d2a62828393f58c1feb18b1a622c6b6a862da17aa9a920c09a63245c9d64745f4f50c79892ee9f85e9890c75dceb0f50c93ad0705ea3ad0ada1c628e698b91ce36d3155d330c709890d61c2b5333243251d10d0cb4c41b6998f52b4a097219e29486833c5c95a2ee869fe3d4d11410cb0e6a82316b2a4a758a19fe14361c59579211494f50a09964951d2f54b))))))))
(br 117
(br 159
(br 156
(br 174
(k 8 13 0x1621622f589029d8966c5898a1a5336bf97517f674374315c117ac2866c7398ac195215231c718bb95f08509b96e2f4a9624629ba15f3125e8a916a3166299e3e83bd733162e633a16e16e83ae6c5abe5d45cc16eb9abe0e31a6678ff16ec58c599d3bd770ef5fc62cd985996ec199a19b6145cc34ed9b0a30a66d770d9aeec59a61770599cec198219e5a8628bb862b0a62da12a466c66d7717762cd36944ecbb860b0a2eec59de05bb1ab98ab8b71c97445ccbbb425a58b57c2c64f5a33366d89199e38d7f09d98a33e58cc156c16e5e888982c585089509d98a3425e952c28c2886982308d798b38242819e91b664447f8ed2d5892e43065dc5dd9b19d30abfb6619d62c6acd099919b67577083b16c1abe1632eec299d033d115dc1a6bbaae6758b69559)
(k 9 16 0xd30a52d2366aca1a1a621a6b4c72dcbb86298e2867f99a17a314e70cd4bc314ac86455f3355b5d450c664af9c128666aca20e5ecac8acabe62429c498afab6698918d338d3d0b295f15f136ac98e31e62c29c498e756448ce334c2dc41c5b8c591eaf87f8b750c9799ac685657b0ceac2bb8434bf886abeb089dade5cc67577634c48374718ad8d2af65ccb715934c34aad94b1575cd894f433a5e860a1ab0b0216143443462b4614368c5fd59181585b506cd5b34c6348698157c435890f51cea18c48c4b1e19ac098ae685b8489a61a6668a5073ab221ac098a2b654b3aba9da21a0cd4ec5cc5eb16b085bd3b10d17216e4eca55841225e90d5a58515f0bd0e69da628c59a6b1aea30658c674c559541031cc0b1a5d55f18134e63c34d3b58427c18e4f827cc719ecd8b7a76d3ab21592be6e8c70c0abe584b18bab1e67a6e2be1826782ec60ab26e856575314e705fcdd604374664c29822e462ab2b29f60cf5d41da5bb06604c29891435dc33c6398f2c660463ce7060b42b48ce9736ccc78ed33c3bccd5dd4b0624bb99ea5ade06db06c0886816e73b026299d0c796e6744ecd3073b4a6285b8b5624bd19ab487f8d2989604cdaeaad816a31c302d298d304342ce8c12f5773361a6c78c518f0ef5dccd5a55705cb020db604c10d363431ead8cca8666860d990a9332c098a15b60466d7f30a63cbd0c097a18ade98d6241c1143665773346f4669892f462b3ab2821a6085b8cf1773bc4ecd32f4434c524417a635652ee086b4a16e4358d34d8f0d305b97b34a4897a5a85e9da34a62b022943162ccb711a12a0b3694bd34c694c52e44ecc782cdb359462977335614941a15ed612de5dc2b23d57b2c6c285ed8d6046346158f2eeb484356962431e5fcc2ac237ec0959039cb731286ad230a34cc1aeed28ad84eda51812f621a62b1e1c6335775841ce6142f577434304c7b1a3356905cad2315894954f))
(br 162
(k 9 16 0xdb17719e5182663b4a7aee699af2e639cc38bb8b885a9761ba2ed815d45a91d3246e965264a90a3aea66b0e2daa78ed06c57762cb99af33aaeaae5b82157f0ab8374b75949961c31c9993a0d334a4eaba504e90dd05959d374d315b4cca095d09996e668b52867983245aaca5a52f15b2662b21a668cceaba0a133abbae633ab29710aeaeeb6aae0bb9463cc574b8ae658d575fc34ce917f4bc61c8ca86608575710b716ab299b2b25ec2e66094304fa86ba8b68c396e50ca718f1423cc1735b56916ea3a661872dc595430b2a86ba96a13b5b42765f8ceae65baba668e71b305d89999ac7855d8f2a43356567451c63d9d2ca6081322a460b1ece8e713e51d5b2c65745bd591af1d2b896e0a76742fc990b71d260acad286081525fb0e31c9918729d7b03b5b32ecc38cd50cdd17f2e251cc38c7ae633a166768768a73345047694a1a72a4991721da61cc15b42cab99873bc61d4336c5cc5a54118157456c18163cb7932c38ad9652d45bd410a0ab65489999a30e67461d812e6ae9e61652ba538ae9320852e454a826d84285b96a1472d5810c394e608b19412b65485ccb3574e734d07)
(br 174
(br 96
(br 142
(k 8 12 0x302366b28b28315657042deb2b0a16e16eb2afec485bae616a61c508c0afe5cd6d1a53a439cc096560c60d891e658d8518ac499b30218ac18d3b0aad8b18b2b06bf8738b198334ec08d3a76b6834d8d5cd070c3a765cc5c4bfb662e64ecbfb363025b54706dada18a464e760c5fc8c8dd9735b57706297f6cd6549418b5dd3313356c136628c75b4434628c495f29c6289b5b45885baeec59af19b0cf336c498756cd31a505bb666286957f1810c55fd9b7042842e2c398ab68c09872fe66daf3cc36c4d8b11e666c6c5775cd57)
(br 102
(k 8 15 0x27cbf19e2dc61c2144dae213e5b827c4696ec18b69873165fc5b58151c5fd6508696e3fc605475dd25183232049916d39872ee1a65394762c30e5bab65cc62c2dd1919ebfa2217321c57cbd0bd1632dc7991a13629d6513b18b57c9f13b17ab6a0e1332fc53853b362be67851c1425f8f6cd8a395f1a60a166d2327c9b02fc9f14ecd8b73742b6c097f59433c4508729c998b6a8e33a768509925f8ef16ebb886846ada1332fca10cf11a628b73cc26e4688684346d2ca2349b08d3cccf24c1265b8a72c55716d16d19d5c55730221abb8ce8b32f466c2dd8d4ed61)
(br 92
(k 8 13 0x2743f8b32c624c9996e16ea390723449456cb31852dc494af24c5d8379652dc4945b95b2cc2ccf331416e6995227ce709316e1261665b8ab925314e708c92a2749f31c1d49283a98518ac48b98f32ae133624b714226e55ca38c496e5f8f612a2742544e96e4f84184c89f0c52746b0b191256cd39660f61fc31d5b2960732fc85284e70604751596944d18a1663145d08398ac4aca6d89289290a2465cc51cbba4a0c7624f316c159254a10f324a42851d25235a50c0b1249537111165495630c726e3cc445a728e13731657d8118b5b4b9aae4584d8931522842345d0ca11a42824c57d81235370b0981235632dccf)
(k 9 16 0x18557c34d4716528e166af8ea1d2778478b321ac486d869d0757ca10ab9e655dc131c538cf14741c20e6e86d84ca464d8d319ec48c597333a2c6d38cea462ae19e88a1aaf85388f1423a4679dedf82cc478e934c36cef0c28dd444838e933aafa761fe0ea6d94710d6fc53d3b2ca62867861d652e251cd30d30db19e918c297f595b3494584ab8f3063b3a3ec5a8f61ba868799661321ed89173057a1a2ccf327627616a59a0e21a21a6eaae4f818e429661a65a8599ba3ece70711360e25997a0751327398ab68ab90719d57c738f30d335e2bece847a323a8e6ac22bea38a382cce715e3a98a3061e630a27ad7a222eeb09662be34d0d1653a4594578468a713a1dce7314b716133a614869dd13709f1e548d9d10762c69cb29661cd3750d624444ce8889a721a3a58557c2ca839612ae39cc50478d3966888c5189246b0a32df89182358534e55cb099d6cc08d4458533aaf8b090d33ac48c49572c262a7618e3366d8e70e92dcb290d23217f36c6cce73152505dc4cb3a8685c4a393b306ce8428e711a59a0e0bf1ba5dc6389b674478a39774355705e85f91ace8739f64352507393b18769d070e8b3aabb121ad1a55c4785773122e6d090a225610990b3234c55b44106ccb69e6ce8ce8ceb1633a68cc1abe31633ac1ada33ab297f41c16e604b8b1634a2eeafb0a1e518d734cc86e9cd6958b0c59776953d0c5b3618ec18d2ac609931c6e977142afb0add8634c2a32bfa2208cafece84659d3465fd8d1c92feb68b6831d6d67474aee0629ceb482dc509ceb68699335dd8b55d59))))
(br 84
(br 131
(k 8 14 0xf31ceb89a728e1b60b956cff2b66759b3161b6bfb0213639c14961dd167c37a6db02c18c1862c36d7f6f4c298a8e8d3ac64ed8906059b2e66d82f44997336c5b8cd60c66d4727677858cbf8cfae63e8c18b962c2e53b08d2762764f99a1b634c648adb063345fcc298a18ab9a3ad281ceb8b06316d088e9490f35c47393b61c34e33adf9e660d891bf33a1a62f5a70d3b0e9d82f4db0e7315835041126859d074583675715cd6d1a318958c66d730d1ada6059d1810d5b0260d9d30a306b681266eae6c58b69732cc62cb99a6362b1bd22da2da629af09368c674d369d5f)
(k 9 17 0xbb99d276648bb9ba2ea36657cb9b5e7041f4dd21a1ba4359d6041f58b0e70c7292bb8ceae268448d895b42ee648d32e68e817e4347728e57cb293b6744999a3126c4b90c50c76744ec5b86499d0e7314baada2086e8c098a348bf97533a18ab68fa2da5cc2857f474214605752e46042fc508af0a131c474594b689badedf8ab9166793b09339cc50c50fa2dc5f8adb025b4dd624684734ce94909f282b6aea669e61852fe2eec5b666942ca5ddb367416e475a55c45c4bbada30e4dcbb8a31fe31c33a9b9af2dd8919d19d16ec682eebfb3a62cbd0bfb4a2da5dcc5b3ab99650cfa4661d231fe33c6db3637a7056518760c48d7716d3cca38b285eaee5bb021463ccbb8cd86d89f284bb94760433cbb94755c5dd3b2ca2ee23a499652dd99334332de85dd9d13b1260f650b326685c4cd59460ccca3a19d2e64ed995b4c90c09830cf17a0c76049d9b6c4b7a366366ad8c0b46664c499d59466cb287f94760431cc49b62fe33c624a32f40cf6246257f60456cbf8bfb66b28605b35ccb69e63698a92866d8509d97e30a638cf604316c4848c5b97a58ccf07b39c6fc5e83a96e6385b9a65c862ccf0cf6247d02846d1decc84ecef6042ee77b421de5ddbd1bd166684b7324604b89772e61716cd8b0b717e31cb886658b2eabba3219962c39ac5b022caa4abe2be39ac590d18b2eee0b4219b2e2382bba4a435a533511))
(br 90
(k 9 14 0x55cbd0839362ccc91e63165b82d2409ce624c517f0d1aae62c3157f2dc33cc285dcd31422dcbd18e8881a65d5853165fdb33a55912520e2be678928c75b457ce916d1993625c4b2a4a17f204cf09295e3885b9d26281ec9b1250c5b0e5b97127c60c5dd8b30e2da60d6d27c2dd7726c3a5656941668890757c5d4c08b88c092a3d8b13142c2bb8b695713e92859a228c9923e8999731a63122325b4c90c934d250d316d12a64a0e3cc6045cd5716d2b65ccc19e6316d888384c9e6bf8664c0b06332b28508b75c5250679420c7284b7624c547446418e4c89f3a45dc5dd1111120eaf84d9075b4181594c720e699923021321fec496141c74833651ce716533c7fb020cf5a47fb12928604f320e28e92833d81624366928a39e6738495b3595b1314b90b6aea10a6986048696d31610262aea5b8694931712ee2e2c59ad3025bac216d5d451cb6ac234cafa0e0b2902284c51922f42846493e16d61cb891a0cf224649a617733c55cc946422462cbd276204b29812dd2509b0752e44647d11a20429cb1027d99464a1444cd)
(br 102
(k 9 17 0xbb98b5a59d1652ee62cbab324485959d204116ce9922c42e25dd870ce8bd5dcb8b162e2c68c59692ee61da11776056116d0c51815b42e66296d695750b318a2da5084296e1a65b4c9162ce86286949d2dc468b9162b09e616d71435ab88b4b42276cdac217e08957d9b0bf16617a3cc5b9024684d992ce85659d59457c5cc4ec408c92dd9d2c22e60bd2fcaf9736745cd615b49f0b198319d5cd5f0f3314a116d1730bf2f450b4a594afaea8386757113629c598c55c49309368429d9b19d5dc5dc28e33a6797e4485f9923422eed98932dd57302187684cd983077992bb8d28bbada40a7616662c6959d19d30e2eeb4ada604bd0ef18a33ae0aca316302cd8c59816842eac096960c2da6856930246577169594b918733216d51c62cc3a463cc48c79b32b88b9b061a15b53b0798bf664779195dc1b677848d715b4c1861d6d51c30e60d2346451d77604a149462c11ec08bf13e2f45986794e2c4d30d3b163166991a11a20422c539622e6af96e04d3162ccb717309f14623cd305f93a2ee594b32dc2f49b204468b918b285a503d94218b2849f04f95f3249d027ca13165f864966bb88d1591815dcb097217717729d9908b634b146511)
(k 9 18 0x4445e829ec19731320b9b4229cbf93653d832e44748114f264b74941a32dd332e6ab8d38d38928e6265832665cd071871834744c94f17f56426c4cb02049583605b32b25c8234b7132c49e66285c84c8b729e62820cff16e7785e8b993e2845babe748779892be23a5642e4508604b32dd890d29b33a4c58cda4634a16e74b060a3474a10b90b9285893bc48d5f2f413b1bc6913228449424adeb622857f17f5643121ced08625c88e8a366430692892b12366bf83cccd94b624a3604474ac82e8692e569314db1071075645b859a3a24ac084c8bd24624c7393b0738c58e9235811774cc8c96e5c8ed0991723a43cd070b91ce3024ca4a6282dce9074a762be5bb0218e2dca3972589a63161d2ab90714703489931dbf15b4ecd31470b9b5eaf96e0d2628bba3222241c264f31072858907496218b302888338f310ac48c09d241c696f4464838c70b0aee62c4ec63b122ee316afb025b8276c0932628fa2ae1995c4b490762c694d399d5bc55c3cd9d5dc3157f564dd0b72ee2225dd1905ba324f8c50f309f41c675195640772dcef0fe21c7f85b85ba222149b0bb23c0ae2dd232bc49448cb731c7985dcb70ce87a19d12a5cd772dc5d5713bc48c33a5d577302584b74642ee5b98e302628af9230b99debb9192ec7b1250d2a465b95f27c7d016e5a5113bc7d085464b118b0ab8b16c5751b16840b16c573276c285b8b15a42dc704b1232c0848c951de2fe6947f095314af85dd810c298134abb96e8c8f613b56cc39813161d23ec7f0889612dc5dd254649f2e45cc5dc5dd7355c1b35dcb75fc465751571575dc9d8465775cd25474c9)))))
(br 102
(br 186
(k 9 18 0xc7965314cf30631e60cd6886aee5943b96e0a734c584c8abe8881dcb750c3fc0eeb296e838b29810c720ec1ab618a57d2f14915718a4bcb714635e2eec5a221462dcaba868c86455f16d18a6742dd8b21ab085cc6996e21a91aae21a34c34a4f9651625b91944427c2f4b750c1e6b68b69521ea28e5dcc7ada5b85dcd996e444839a60f2ab94e2fc5bb0648c434f326c15b3064d96e3188392f2225485b91120e6981e44096e62b4a31e2e2978c5aee60d19083a624444450d57c57cbb92f306a196ac38464af8565073159b2da2be1ad41d6d1612ae8c8b6a864f8674b72221872dd435dc6bcb68a488cadace8b08c38b35b4b719d57c628b0a86979da04dd8f10d57c62d1d0868eebb96e19d57cbb91eab80eeab96e0bd2925baeea187f98f3062c6d687fb3613e2c5470a397a6b56941c3164f85b94734c336c8abe1b657d19086b4a464af9495dd114cc33aa485dd6118f16eb1a5e3cd410ab97732231e52d8b5a42aec79712eeb195b0504d36cc336c58c7b5a246bbb4a1d35dd190812ae604c50c58f2b8863da518a86ac21730d698a635612fe1a6c8855cd318aceb66b28644b1aca2462caa5aeea1851c30ec193e63dad0c1b0e17a5fa5e0b763ca3a822c221a25e5e99955d775b525)
(br 198
(k 9 17 0x20e0f320eb69da20eac80bf5dd5716957cb716d3cd332ca50423c5cc93316ab96527629e61cbd09da823b59d2dc598f305b97aa18d2879b0e1730794ecc396ea084994130e5aa1a15f2f4a19710b568c17ab698b61d075845b41872d4302c5a9e173434c593b50476ac25b85cca72c261c61c5a8c3ae63b4b72caa18674b28b28b5585870b6abe584ed05eab299a0e30e2c2768b0a829790a2da1a65cd572862beb085957f2ae918b295724c24c23250c2cac799b1dccf1deab85f8cf5dc5853705e8c218b21ab095724cb714319e14a28691aae2dc66cb092653a9e29e16e6045a57755c286b6abe33a262ab96d5c450c5eab2998585633020bd18f6656d55cbb89796157c2be83957046966b0ae22be66c5c48d564ed3046d486886ac2564135651694642be2be53ad21bf25e66d8b584322bbacac38a18d6ac25c4ed19b18f0a198b55d775a43165b8bba86ac8acabe99a2214f1435dd691811eab88c1886aeeb182dd770ef2046446457114a1142c65b90247840b162e2a182dd7743412319d346e893e17e97b1e0bf33c9d89f05f8ee5b8678b730ec79231dd3d5775b5570a7830e50a9e2dd8f2e6b696950430e31ea7991704bf8b996d4342e65b8c7aae3326457750c4ecbb8c89875b4a586d8b750d9d05cd7750cb35941811a6464b36b42dc4eda11b35950d14f1a558c5cd6d5c430e41d7322255d8b58525)
(k 9 17 0xab8c795f675870c141ca705cd5f6745cc838f31773055719d30e57d2f3b56d282062cc3a8e2e632448da510d1425f8c59eabb84f89b2ee2fc97b1eab827cc397363d5b5b5250ce90a304346ceaae5048885dd112d4644b98c78abb0eb68b699d3bc5dc1debbae63065cca72aea18b98a1ac62b69d8b99875b4c5495650ed56415b4440a75847055730488a9e29e29e7351115764418a86ac2346314918ef5fd8759417155d336742663b557060cc3b3a57c9f2ca83857d9d4bc2ca5b8c58c518f434b51da53d61067aae2dc55c246ab85eac2c394e2ae13e839613b43cc83a6660ada04998a2dc7785b853a768c82cd4731618ac7b4a5ddad1ad4340cf16e645b334c2dc2dca907d3bc5c8c170411a24c7fb822dc19ecd98315763cc384998f5fdb3315650e0ab65fd7133a2c235a17aa38c3a9e19eab91a30e30e67cc5a8e28ed093b0a39572fc68d230cfb766b4d1b0e2aec5b1e20e53ca3b064f8d18c78d9b46346d698361c43454b22b28ad9572c660c55d871c159441a5eb6a4ac0863c18b2dd8f18f3cd336745a8b9a8209f41c79855d0d3043cd7702f4c155c61d0729c63d6112f18f1a35dd612d455c63d612ee50d4f05b85997ab0a82b688897f15728628688a9e15f444b5282b28bf85ea826045fce0b3662c41cab8629020d32dcbd63cc1814e7785e96ec585bb821733cd435dc5ccc78bb98b157474b7342504c1a1a064aee6792f33614ec78bb98e18f2dd5b0b76cc6498f5dc36ebb98148c26cbba3a2ee9d84ec699432f5a118b4bc1a65eb36abb3a2823564ecb999905eb762462dda503bb32704c955c7aaee1572ee8692f06289b55d990b711a33a978c38bf25ebb97a18b33a5ea82c7856cbd60d6d0c7ab65ccc88464b98b7246ab8c795b34c246ab98a50d9d5c4302e0850d73664c8869b3a14e17a7a8c93bc6f4276ad94366463d9d3156549569)))
(br 96
(br 180
(k 9 15 0xafb1a4f4868ac97a21a2f46dd3d1b75b42f50721420e9890d15762d8118121a6287ca960b698d584a190a13b374bb1313022c2c28bb27434c9891d08395f16d474d313d09b5b4c90e7315812d450cb0adec383e45b97750c2758b2545e9316346e82dd8f18f55c634bf98f30eb28c69a55dd0d0c51570f916e5fd8f4356d0c7a1ac2a9e12a4747c8bd21a21ab68c28b514f30a33a7cb1a30a2bec6a1a2ae16a5eadac084356d107286c688397a444445855bc31a6e91d0855b463c1dc612dc7c90d2ed3310d17ab096531e5fccf17f31c12648d612fec38c3a861814346956d0ea16d584f9276bb83d8a30f95fd471474bc0fe6e89d39cfb0690f9244c085b8b29222765c8a18c091e6791a13a52848d712ee13aad8c7863aee48852c9d2959d1812ca0c934267aee9e8bb8685771665e87396f10ac79835b4464b68d32ca09dab6699830c758c8f0d362c34a4e8c72cc31e69a960e716e59af61a55c45ed8f3062ae4d8c706958f39d4b2ca62a3a05bd435dccf0d32dcd08314cf302b298343525)
(br 198
(k 9 20 0x7693330e53c17a5b868d9d073b92a18488738b517a8390d62437467a5e3e55f24a14e2dc6243e4c494250cf31435dc36ec0a4a24a73a9e1b31261ce53ae257cd084995f132359311424cc3286d09329426624d8714e48cbd7245c45eb4a14234aa792533ca91231b61b6374ed0e74cc9297634269cc484bcf2b4ac7868d890cf63d231bf17148d732bec0aaeb68a58d2ada3665dc166839575b4a5b0e11a0cf1b6a1a3a2865c82d5995b5250b928612319ea1ada7d8b68445852da7d84696d495811811436bcc284349db4abf82e543494125235817047040951fec0a1a1bac7b9ac48dc8a1b4ab6a9eb2862557189604b894b1571f62d55f4f431e2dc6fd8953c7d85b9da1f62f435a91a9e30a7685b876abe5950d22c21a678db16a29cf90fb2ca4352504298112f2dccf14f36c9294a16e63c5a8a70c73ec434ed04985eade698cf22c63d2524433a2cc8682dd4f3758108f2947da7631629e25ec3a863ec2ca7db0a30e494b3068d5f34e19ec798927c2145eaca3e50d0dfb4a34a928494a5725715b41ce0e73eccf2349e8738931252dc494db2742cced2e5610bd95f1631075ecbba22675852ae584bf873ada10727c5e82cc50ae2738cf2eea1850d710d362c2225db0a2aeb6a661ce27c2e488a6633ca70c59432da9996a37e66c5b4bd9ce5bc0a7374ed28433c55cc718118e5096a1ce13e26c5388d2f42c69992a5b85b8bd5949db460638cf4449d96569c9b8bd8b897b50ce70cf5dc4dd610cf2eebf9f61bf3364ec2dd651ceb085ea861716055753d59)
(k 9 19 0x2b653c56ca7b82494ac8d6ac21232c29294f161266af8c49071bb34e246cf9a355c31cd1a4a58497b0eb68b68c4ac2246b2876ab65653d19b2766b463c3cd8763d61161624979075b44bd31083adab886e8ed56461d1d0bd23a13733d0d18ab284bcfb0a93b53d1ad15b4f41cec798316151d6d2c62daa7862961595257b414734cbda4a10d624a3841d731ad372928d6879b1260d8725ead827d871cea781da86ac21a648d871874bc99abeb68bf9610d3ada5fcfb069a1a3745856d53c35e8e90d1c15b5255945b4b28548d316e166c496d3b462422d6125e284fb17b0ada8e594d30dfb0e6856d4953d21423a16e86891a7a6982dc6293d55c4356128e6e88396510756c56c69cb2adaab93213b584ac85e834c584cf6fc60cb70ff3143153b435650b298f55c63c62ac260d6d53c2844f4b318a4c4ce8ac9115c4262838ad95f67497ada35a14ac2ac20cf4f50d3b41ce69d592da3461bac496d594bf86fcbd30a4ec7c86985e8a531c29c7c99e86ac24bcfb18f1da0a72f451cfb16631434c8d6b45c45c5b317148c2ae4f8aba461cebdb1e3325cc74c55d7b6cc62d2351c36ca7b06b6833cb6b1e60d0d0b9ab65dc56da10b097751d2317b17b5859b16360d3d495a5073486ac2d299d0928c799b4ec3b47dabeb08afa8e52cad892a9ec2816e76a0e475590919f617b56c56cb89a692833669a4aab9594f49d03b58518518e325ad21ab09590c9594594aca3a1920b71662bcc924a39d7b3129e814e398f9314314314732cc314a1172166136988b09f623cc95b4157276ad90e2463ccc71591574f42fd610c75b54709d96206155c9d93e24ca70628b955ce70e70c524caf824d2551c5ea0e2be10d29c4ab1627a2aeb69654c429c9e91e3a4b734c15e6285387110d25410a4697221a6291611d29c6296e2ca7c897853cd18c75b49eaae5085cd6d2ca11e14e23d6d1726991916d3152533cb5)))
(br 180
(k 9 19 0x4ccbd02c23da4a3cda50aba4a584b733a18141c97851d81585851255d441c6f460d0d33a929760f33065d4cea4a53c9794352cc50f918d4942be2c25ba824cca78c18ef31250d252f42822e88396118115b6f5251574cc730a748c16ec2a9e629b624a6141262dd252ea7c8445810929476050705f8c21164945c9810c24296e29e50c8890714f07355c2dc6dab692b4a1612dca190713b4956f2f42f42f52552c4941cea59e6628838c69612ea5c94b2c4d313330a47447450d5716e23a628c593b0c54747d1c137a4757713d2e52529e6485b8ce9472be564c4a0e14ab087da5e14f2fc2044bd112765d88398e2b253cb714f18e504712c2c693d37458c44497abe50c16e2ccc95b48c8929430c396e979c631a2b662d1d04aa86494c4a7a192b69070a18bf2dc8397a698475071615b49298a44413a434c52dc5eb6623ab88b691d18e2dd2f0c71254f428cbd09e8c597a25e5c47d26c5b4c52dc4951d3242dc2dc8e9927185dc8f2ae50c3165dce317e29cb71194442be4994741cd30b71364644444342f44ab165b8488f51724685b8e750c2dc488f523a7c99e1712345dd0d1254745b42dca1922474bd34c294177494bd0bd41c7d12f2b69e892a3a6490ad284344951d0d9ac24956d31426cbd0b70b73e49785ea222e4628488c50c51c52533c0cf465250494912f4b738c21a0e21cc4749eb625baae10d2f56118f28e838c795718f0a72dce70c7a1a16d24cc53cc2f53b0af31691a4a17a6151134c2dc38d2f0afb8a35ab0a0e444c96041365b82344aa0e12541c811ad11a13a3c83ca3a1362456d165204b73141ea5b9c609291e638c18dfabe83857d3d13a6b457d1d0b085d17a4dada5b88e98a6486cd251251723e54311d464254b733cbb04949e99e0d362cbf97a286494e35dc648c50c50c590d6ccc78cf494314a19a67394718d0c511e9297f0b909d314f318d4bcc752cb5)
(br 90
(br 186
(k 9 15 0xb0a221766042ec2eda53a4b711116e0f657c1f4b73a42fe74a965b49b2320772dca90b085bada31260525161274604799990b74c42dd611815650d39cc50ed09d4641364597a0fa8e8a918a2ca2868ea4a12541c664af1a5177494c712f60455cbb5b416d3d48f0bd159079332b6b4a6045649d19917a8e9361da25eb698a2da5496e64850cbd16528c2a42a56d1121022a42fe548932f47d2dc51c1496cd194bc4344bcc192311d284770adb0223ab285e90d55c7d2dcaf98e718ac883a8e1da564c497155c1c62e5575dc4455f11d5942dd5b165262434524cc8e707d9225eada17a3b486ab214628e92a3a1da5b4519ea2e4850bd2ca2ca7a85ba624341dd1d0839ce51caf9231e6b6849972548868e728e3a451d071072462dca307396662c749311612b286a223ec5b439d0d2e5810ad961146888e911e50c1726388f3cd4b34c38c508b718f4947c91d15f16e86825e98aae1e646497ada2da4bd5f18956c25e50d6d3b4b294106cd6d55c4355b494a915b15b4c4a488eaca564b295f2c2495b32da2da978c8ab6db85e92523a23a4c45ca1a286434ed6944343b4b731249456d6d1b157d81214444979252861dac691d52c2224bca18ad9411f4a108f1227c85b4a149450cb92eccf)
(k 9 16 0x30aa4838d5f18a1d231448cafb0a5bac218d26c8c8c50434e95dcb723aac8a392312515b30e7496e16e549894f41c65e89193662448ca90e357c62aca2464bc92ada638266ab8f32dc5c4c282ae57d0726431e798b196e41cb9b12b68346838f35b56531420e20eb698a0aca1a629e6b085c89b0b317e1525cabe8885cc9b0adaca434c50d9936312366b29a52e21e6c78b8ae634a61d833156d494e70bf8ada5ea49592c22b21365b888abe5e8838af85bac255c9f079947306c3a5eb685849b0afa0e5e85e85e8fa254b718ab283ccc725e41c2b6d18bda222f6b096e16eb6a7a2ca5b45b5c51576c51d3244ec4384f89da2248ca308711127c38d230e951d570abab651cf30e928e49455d230bba464784f4e91652e4928c53ccc7021a538e22e44c4868e2538991362e429c8b24a29a2209b314f339c2e2ab98928e57c55cb08584f929c5fb160ac92a718ab9612be564a74342929e98d21a748928c785b48d57cbbaae44413eab97723aac8928ada3a445651234f41da48ac24796e1e61e6b2879b1e31e3cc9316e1b3584ada8e57d0734c5b4d89891893143b453c5b5a316d3ccb293d62418ab293d6c5570b71f216d3e50d5843ecd1a5e10d16eb085b90d56422c316538bf2dc2dca94f41a69eaca8884655709118f2e56116d58cbb85b589073adac799b56c66cc49774f46946947051d284cd98b5c42a47daca18f5b4b88a599b594c5494cf))
(k 8 14 0x4ccbfa664bc64499aee177665251f6b688e93a6490d1f20fa10a8697218739ca092f1f22da5950d18115b2aeb6a4a274c51a325e2628894318a0c91f4e315f25e50cfb1570cf50c8894e0a141c50c2e5572dc36c69a229982c66d8d341cb2a8216e41c286d199b322675650694d199163d575b460cc497156d252f4189306b18fa29474c91b022462b64f8c3a5e1076e497a8e1494bd8310725eaf89790739d6d1cd18168cda9850a56747a819234d9918eab989292b6aee2e65b4a495f504ed))))))))
(br 153
(br 131
(br 102
(k 9 14 0xab95916951c5d5531fe2ae17ea99860bd1691ab17f6755d51cb195b00f640ae642a8a18f28e4f8c398330d49694b71491592ae56c2c5493cc17a1692bace91a5fa8e17e6182fc63d8d2ea5e8c7ade3cc574c9186a99a631e19619660aee1966185d5635245d4ceab21e62ea4faae0d321c5d42c6ab97521cbf069b7e3466b466db9163644875bc23c5faee17566c262c78c12ea5f97727c2fc5e4deaeabfaa610a32c5b855c42b3624a6758f0bf62cb991635a2ba4f86f57f2dea987986759b26d4919d5dd7518117a136ae85ead2608648f316e69a8eb696f63d6d2ea142ac8b1175182abb1e2aebf98727c2ea4f96d3242fc29c9f2943245d53714a61aa613956c56d450ce97d30ead97552452430cac942b99fe09f54d8300f6ba97a29432cab93edc82fc7b13e4d82f2ae936136b496d30426cb71452ea3225756d0a716e27d692145a4b151cef18f1635dc5c58d15916363d4518f2c6172bb861adeba84f9775b41755dcc355c2e65f5470c355cc386bd755dc51d835a543)
(br 105
(k 9 13 0xce959073ac62721ba79ab2d78c08605533cc2a4a48c65b8912dc9c97aa9a22ae9592927985f4bd15261aee5f8ef0baab65759f19b05a91e0b918247b36cf8548be97a15d152579390bd2fcc35dc2a4c093919b574272beb162fa30c5888d16d6fcbf3cc5e44d4bf1711395e4c0b1a1deba8bb8bab36ae8608ef5b42fc6491ea9aae12617a2ae778ab95ecd8c095d0beaba578be8af28a5d5af1450c9574ef62c5d43cc3cc499712ea57b16cf8be98114537ec58bc97d3161522fa5e90e5f85796ebba8e2862daa98a48b6a8e54d81181064ada0e755c61d532f4a95d418d24a605536dc51da51593024bad20579bad29811532b654a8a1ce2c639cbb8932f4798b48bd2dc5657d0ac95e6ea72c785a59b0b10c9274b6aa62ba2baa98315532ba548c11594e45f5772f462c0c6d195b316bb850dcb15d51da70b195978ce5b1e5b8ba9851814d4b684eab213a6482a48d1ba1923049d0a1afa5e84889d2dd7730c1b4382ae8ba1822a56d0c5ad25b4182b6aba5148d17d0992dc5f45b952222588af3745d4322c0ad2514ac8ababa32c9d3cd6f)
(br 110
(k 8 13 0x1390ac93ab4861479564b197d0abafa62a721471593149d5740c35f57f2b2b99692c6c7861ade0aeb3a3a4775dc674c5a8ea2858d452e22fa5c4b1a926045f45dd5d4e4a96942bc574a99825a4c396f2fe548ae9322fa5dcc10bb63c63d535142a40c151ca95741ce5f86096e2ec61a8ac585498ab68b88c5aee33a62d6d2fa5cc57431660aae182a9b0218f5cc5ccd299130a6057718b5f5390d28ae95e2fd7715b61c5ccc582ed9d5b58f09d31661c608af5bc304ae9713a5454d46342d2c69775640bd58c665594e4548ac85dd595a4c15f42d227cc15b431eac96951543)
(k 9 14 0x2744e4bd05ccb52dd5d694514ae85eaa6778a995d0c117ab79574d4292be8aca6a2ae51c645535b454c628a39534d45b94307d1ea9a94355ca993e4c4bd0a9943644bbada2aebe95228e5dcad9432b254c9d5d416a1f56d13a2da2742755316d2866097ab48d28604a48fa34a5a96d5d42d428e5a89f5c4af147147694bb93513554c9d059859aa6b68b6a6a2da4d5593055d324282b18b995d564c38d7aa61351bd26a4e8a918b2d55d0609662fd6904b96a57a8e1622da5d53513909d5f4ae84b9392da5a95e2ba2e69a9750b5152b689cafa5faae28616aab953153604ac8ab95b15b30ab1a7217d2d42f5395a42a65a455ca9b025aadac79ce1e60bf54cb516917f2d4b7098aa66085fc514aeaee56c2feae85ead2a38648bd5bcb76945dcae9631492ba2ba5d4b8aae9c99d2ea5f4aeab604eaf2c699d2baa98a995d305892a42a45d4a285e95230251431e5f96f54cc14c4182468a99471825e8e18af0bd2fcb55e430cc18b7a8e2fea985a8c1152c7966b6851d791531731f56f0b72ee51c5dca9b1e59a6a04f9822f42f421cc14c42f4574c12855302a5531533057f2de6182f4c098218242860a8a2a42bcb78d797964c2f4284c15fd5d51cef05b98f58c30c79ade1ceab8b49af04b9dec78b69392babfaa605796a4b8a99522de5fd5d18f1ceb68549695cd47314cb))))
(br 119
(k 9 17 0x5bca385fc2fea3b024e9735741622f49d0c73342a651c2f45899a63abe5bc28eaf8c30aeabe2be6694754da7051c8551428ec293a74aea2be51c2be51d5d3a4b706599a5654318209f274a9824cb6aa6668c08bcaa65f4b68a999a6084e8cd09d11a5b4668bfaa6659862be5b828e2fe658b7574314b4afa2ba2a674b1a5d49d0c9069cc92dd750c9aba2baa99965484f9750bcaea51cb70bf8bf996ba865ad2ce99a8eaae4e429c9b85a45713e0e0b024f98213eb6aae066ae2302b685ead2a79732863265bc66d7f2e6ae9fe16d53cb49430b8a9e29eb494b0cd2d24e4b6aae6db1e0c396ea7b063261ea05ea6e43b266394f2fe192b48b4ab22eaaeb165bcb88b7971644336aeafe36619ac5af2182b68b49752e216918226abab165c430464adacd93eab8182b497931a19a2a5750cd1693056d55d8f15719a5bcba97161d53060854adac08b88ab97f5b40feac9715d4cd0548af1966282b2cd8a99964746393a2bc6997a16d2a42a5573245b4bc98b05d4bd1ec65b3a152c08b733432c64c275bd13e32c6918b5645e4bf99a3022f56d3055d51d25)
(br 127
(k 9 13 0xcd06d97a31c5a4be95d3746042f4b73353929eb1a86be853d7d604b8866ada2e65b8c74e45b5471435dcc4ad2574c115d16d2b65086255b09d1825dcc38c3b12a7b0279857d3915b5d4a09712ba2bec09d228a0bd15ec98b7574af8324b515918f5fcb7a8a28a31aac98217a2b26099aa18ba85155b2da5658115e2feae9e68e8c085b99a2b20bd5653505b97a39d894e43142ee5e97f182335395744e456419d5d0c15a427c4696e5e8608c70cd2dc5a4b68c33149a85a49d6258105dcb731c574b498a73a9e2b232617a39c57b6617a18a73b4aae8c08ce85e982aeadaa38b18564b499abb8c7a9e51c53ce750d2513916330e5485e9890e94d45f42dd5d57cb698e10d13a1ceaf854935136ae873ada29ec398212e19c12ebf98657c29d432f4db17d15f5749a8af8c2ad229ebfb0231e6056f326b68a195f63451c5b9590b35b55d3045bc5f54317756456c695592dc31ac09592baafa726e8be8a3860a9eae8a782ba4d98e2baa3982b68574b68ee524b716d50cc908d2ee61c2ea5cc7b2fea3830ec0a9e54949169322574c685e55d0a95d4b6b361662fe638bf17529d7757c574b69592be34aa496e02d58d5dd6929234aac8af95915909758d7718d2dcb4afa11658c5ccc15b54333511)
(br 115
(br 167
(k 8 13 0x18ec993a315691895745a464d7d1935e4b69822fa3022e43126293a2d55d0c699631a5b95d0b72d5693268cad252d8d1196049a8c498b2b6d38c0b365dd19574c1064cc12a4aeadaab8ae85b8c55a463c575355e418262afa2ee182bc8aead218a5e57d625390af9da4d41da9c89a9821ba31260ad2be862cdd07d98b1935e4c2b02232ac9820b717d254c115e58c305852e55d05c4850a71b466cbcaba608284c12a4b4ada8882c69c8ab89c95e61cc11396957d060ad2c685dd69514b6a860bd0b717a286c693a5b430e6f49d3156918b0be82e5bd604b493a62aba1875f45f5810c556c5f5592e21811815f4c49713155d0bd09a86d60461da52e262864cc55756d2d41352eeae8c09875c42964649d5a4b691e16d464a10be83688d575812e23265756d3145a54330525)
(br 155
(k 6 11 0x15711931a6085f82751918a6097e35e57aae2dd5d0f35d42e216a2fc57973574ba98a1713142fd5d305250c7afa2e618aac8acaba5dcad96369455cae95b2c6c4a722720bcab2674c09393055d0b9aba4e4b71575d55f)
(k 9 21 0x16918d2da296b498216a5b4179304ce8beb5eac96d635430d3aa65b4bcaba0b90bd14b17a5c9521725a85a8bd5a42a55332c152768b5445750b99b5322be8c097d5e43b5751735753909c850aa66586989898213a6e8a99965382da5e4cb3045a46596e286698608549692726e8609a653b1e1ba2725488c9822326586d89c8bbad2152ba996a18549812ba4e44488334daf05f0629e63049c97729c0b4b265dd6d3225cddf6fc29c5b43049c94e6e8c563c3042ecc9ad22e6182bc85eb3a9c85caea1794e55d6bcaf061cba97218e238286c69825749c89d3746285b4bc85aaea2f996ef89c8c68c15a4ce8769592d22f260afa2d22d488aea575af0ba9962e25a85aa222ea5a4ae96e4e42f2cf96d23a6094eaf83e45f5392da5d4ae9721f231e56c52d750be9354958114b474b695d2726984e4549a676876876abe6396a15232cb10272ac97152cc0b1a4d49f12a31a5495d234574bc97d1b4604ae9da2965a4495811af5749a8731812a49d1693168e822d5f152b698224a2dc5b4ba892b025a89a97d3045b4a90de8cb67c23a549826bc2d460abeae8bca726291e0b72f44d4b90c5aba6e8ae98a26a16e494c51725a8b492216e1965e8dd18a548c686299d0c52fac595b2e62bebcaba18b4d454d6d604549822fa152ce85eaf2302629634e4bf55c5644456915705aa4aae8ae9e6444314c12bc4442d4608a963c1572a5752ba32c60b3eb685744d454aea6589a98218e34c4d4b6982888305352da1a65aa4a4f8604aea4a3cc694ab9692ba304b715718a548ba83058b575350b4aae0cdabaab98215730511055cc15752515d152baada5f863d7550c63cc18d5b3e2f25b430465ad22f2aeaae30219f5e4c2860b06ae876aea8894357d47)))
(br 155
(k 8 12 0x282bf9815fc7994f66c2926055d12553d472a6060981574f317f5d4564575772a692a3212536c60853d2554c0c15fd8129e79b122b21735f5392ea2ea2feae9d2af836d39036d7d4e4ba82e5395755f15d49436c4e58909caba56418e5a8c0a72ababe6095e16a0c32ae54c9d36ca3aba10e2b26199a92836d570a9919312312af9b651d5d3042ee6182e41b4c50a115326cc10bd2a5892be6da7215d15d624315596046957134a8eafa5655d0c92b28c9750474c15758955ca49e65f855c55ccd1932ae494674cd605590d295f565750b519aa484e828e4eb6657d7f16a0ceb4abf96f17753d250ac9811794755f1866255714f32611d305b355ca78c48c16057f2ee3125256f3cd5d058d416946957d15b29ec782faab95d1632f4db6242b6c0abe2be235594e4b7)
(br 163
(k 9 14 0x1e6444b6852c69b5eac86445a869b5ec094b1752a5570bbada18ad7aba0baa22495af27c674c09752e255c3356914915718544479ad207d832d1d2749715e5babad28cd95730e694192bab321bf2a64fb0216a334888c15a42227d83051166d5d5b57f0f32ae14e4f8a999634a4947998a03f8f68882a59b1a6ab8c39e619a14255cc115349461cf3196bfada3062eae18889a53ecc38c097528a565731a65b8ba8baada2daae9454d56f17124a1ab1f65b9355746989286ad8130ebfada51417966c3865bb4a3157f326b4a9e2fe4745ccb69ab0274bd16abf8c199a8e86696d23aab99616d5a4ae98217f574e9086aea564b498130a2c453d5d1bf376b68ac82d58529eae85d57f2aec083d86087b2f2bfadacda22af82f4b517f3346aca910d0b756477066abe574b90869793345aad221aa986993509f3343d854ced2d44d41ed712a41965a91d2a45a89134c3163d9b322cbfaba4d45884faea4749d2dc3345f5810b88a96056d0c0abe6856918e1b6cdada2a6bcaba4d4c155c302af8b5182514e905056d5742d45b8cd18ab49e605aad2c2822d690528856f455cb499a60ada18110d2a4bd2da2b207dada6995276854c7f07f52432cd31532a422cb70c8b36af99a0cd4349a93aba8c297926a3165e42d5856941ed9b19b302162bcabe0abb36c085bb4abf8d299b0bf982468dd17a3423048518331634cba8c13356d5751100bd335a5564336ab86f5573056d6046045bccd9575b419ad2ab2ba862831d5730a5e42ee31cc15fd9b2fa16d60cbb866afe17f5b55717716d2f59d6955d494bf)
(k 8 15 0x58b025ba222bac49391111864e458cc393909f30430ce904f9a64d55736c182b88274609b6ae8608d32c69cb12d38748142df9874442855707b0ae9284d469b7e748ae8c11d24e5a70c127261c23d2516d26a34c23cc155c9f36d9b1111114d46458d3029a9694949c8ad9795fc1eca90c316928a30d8718760c5a4695932fe7d96e0c12dd8919b22224a61cb70c33056d02dd5730cd35dc3a45b8ae99216e628d38628cd66c3158322c1928c88c8fe26a548aeb121891bcc516e4e8df85e51969c5b9770b13142fcbbada17946462b362fa5b4435792d2c49821713043056d0b718a669452d2c38cd87a95769c21abeaee699e62da2dac985e4b4ada17f35e5e519152336b6aba2f29aa223a431266d5d0f563525050b129caa63062f2d38e9196272bf89a9390c4ac6be8c2ad23023356d0c087949d66cc1860b12d58d39162bc69cc4ac62dd5d05b96d605874455f)))))))
(br 156
(br 167
(br 177
(k 8 17 0x36c57cc3143334ff03351104da225e8889b563d7d28a574cf1691ad6046958512f5f41bd5f58f24a6158930657c3745e961494c5afa9a9851263126db1e17a17a3757d4bcafb6e07fafa5eb4e15f5f4a299a2fa624d395f574b709a94563c0f91b56258f25e6789796e1a76249797ebeaae26a4bc64c498bd9522dc18a5ea5ebe9530be97f684c898917f5755f09ab0615d54d890589815f4aeabe34a6252f71c1352be6250d6046949a8bcb1235e57d5d445a706bd7d4bd5731c3025b833d7d3021fe9295d624bd8c0abe9b8b484d4bd5e460c67808f2a4ed17a679836f4314608434a918a2d45e9dac0afa5146845857d3121a56f4a2af21a52e585574e7)
(br 105
(k 8 13 0x2f2d38d39e654c2dd5f1ea19a77827cf317b4ec64d7d06d93ecd85e8cd63d5705b8f318663aee18b6dcaf84696e25c5ecc70429722d42e5770c7314af0c715f2dc2544bb1e2fabb97a6057718169cd0991177302302bdb4a2fabc86f5796245eb5e4ab1a694605250c09594346f4bd5f46694563c6946957d66d57047972314669ea6780c123c8d634be8608b55742be5aa1a18f16e8697a1822b6304bd1dabc8b08b497b69434ab095f2d2be86f57d5e408f56d0d2fac28d59932f62bd5d314e7)
(br 96
(k 9 18 0x17e1d23fc5f9963343123f96f19b44ca98a5a862de4199e2862864d54b0bea967f86797d26a5f867abe338799930b150c574cb1ba578302868ac96150cdd18f33426c52d350bba9620d4310d5eccf0d3b02628bc8c0a6a19f50cd19835f4aeabe0a119abe8be98f2f4629de53863ccf0c799ed78c098f1890dd2bad2b561113757b2de5f86e8acb1e7d8635430cd60d5f2dc36c1a15dc5f58f50c2f61dcf30bbb4a6bd772c2c797950c8309517a23c23cd38eea599e13e33d9b03160ced7b1e0eebb90617aa599b33caf0cd99e31e3cd4b29c5b86945f5793cc8997e19e634a2a5eab8c49a51596144d4d2afa2bab48508b71611babe8929da1612debe9a730686b0214214208326c50b5ec084d8b73a4bd10d16f2ba2ba9aa22bc8ae8bd32c17b694bc9e629616e69daf624978898c33466bd771252ba5f59b55c2f42dd83183444a9abe6382f5a50ed17abc831a50850ababd97923416ebcb1230a17abc95257c172bca6a16937411a5c959574c517d2b2584b498d50ce717910d37ac48b08c2af2d286fd572c2624b797b2bebe8585a52fa5ed25039d7d0db1cec4972356ac8cd57537)
(k 9 16 0x5ec37418f2be60cb731467a1ad28cd06eb0ad68769790c09ce6ea6a5141de668434b916a2dcab99e1ce618264b712e57c73996c68779a119362434ac29450dfb26be8d298919a1ce62ababc8c79570c566cc5ad21fe19b55ccf0aba6a3bcc70f52dc312604c2b82735a7054ccf6257919b4dd6f0bf1432be678629860cd4ecc182f2d392e3ec932be4bcb70c799e4bd5717b17b374c48bd98a604c186295d17abc95f39c1265b8cf2a69bb564585e8af8868bd5dccf0d28deafa6286d8c52f429c629ba738629590e75f46d8c34dc37a628cb1baae857cdd26a57460cbd0f3314c718516f16f66d7d00f2bea1a628bd584af86ad850bd5f57707d0852e55d05eb4a5743758915937ac6828d592ba26a6eb0a34a2bac498a14337433cc517abe8d2e483d45ea8664ccf1962fc6eaee1b61e6678c31935dcaf98e14357c63cfb2dc2b2cd864cac99ec78c9aee30d371fc34a9a8468cd99ec689b84d57726e2dccf18331cbd0b916abe82b267b56ae863c67cd0879b4abe95d3366798a17731cdd2545f45ed6117d5a42f46e961614afa5e1ce55c5a4b7514af))))
(br 155
(br 175
(k 8 14 0x66aba334b7b3a4bd8b172c599aae9652f25f5ab19d33e2bab995e05eaca19e3355d2fac59821575e4a08abaca066aaec5aba5f5b30c1123594635790ed5f43055d17924657aee19a2a6bb9d1066b3a7aaea19a574d09893221725757917f0ed644335795d41a5062af2769917945e4cd55d7d58c2ee868e70e70beb4616ebf8bfb7e5cd0d10d5dc39aba8bb99b674bd3b42f4868cc98b33a14233accb1a5f46750d17f5d5a330c2c67396f19d5d4c79f616f55c674ccafe33617abbb561ab5fc68d9d39c3746fd9b5cd5d564674868e08a9aea6347146bdcd34a19ad699d2ea314bd0d0aea86af25f581)
(br 119
(k 7 12 0x604acafa152ae98a2fa2ea5c8af0af574574a13a42ba5c8c52c462cad977302122ac87195e5e84a84a97a57405eb16b298108d54cab9932de5eab2928634494bd6045caf22ee33a595592ae5cd5d33c2deae86196f5f454cb9a4a1722a6c0af26d9820795e433ab295d2fa5e4c10bc942ba8298bd1592dc5d4c30a11572a45cd5d16e1425e982928b0a822ae56c7d15b0c31735755912f12563d5722ccd)
(k 9 16 0x17f1f618f664c0867d41615730c0b0ab085ccadb0a58c615bd19abc8a583566fd5919e73ac62fe1721cede92f19abc8a70ccaf2678cd8e7495575f456456d812fe0668fecc8c795ea585e5532b6d582bc67b16356bf8ccb02ab8979850cf665635942dc7396335616339d9f15717f564af0a997315ec58ccac619b5f4d099933aac99eae8574c998b31eac8575611ab17a3b4aeab20f2adaee2ee34630a5ccb2b7e37e618e715d1856fcd18ed5dd59061aeead869d7507d5754158c37ebe97f25e346c098f15d5955705f5a758cb28b99812f2302b2aae2ae2aec5963574594b1ab615d62c6658116361463cbaab61ba19b33d5d0cf3b573564c56942eaad963086aaebc84956350455d650bd21aba90d5d5630ed1632f5791756055b16352c2965e8dd595637357533a6344f4c121a37458ced54c17abc97d1daab9520c12ae5c8ab8ed03cc6d9ba60858ce73b5bd0c594e37416458ca12e4bd0618ff2f4374c719e3e952ae8579530a998133d732de24a2a6c2ac62f2ab828460b7a1725bcab857aee58ccf5748d0aeb7e0bf8faae97315d594dd0dd56c574ab95b30417926476aae52ca985e5ab58c574a71812ea58d5b36c50458c58d772baa99732ca163182bb98156c2f4538fb1daa583057955ccf26c2ba2ba5d45d59362c5d59f302a996f16552c316bc85c81bccf62c116548cd982deabaab8ba99f56c1bab28b99793b486837a6857955d7d0d59a12cabcaba16554d25153615633158909796e30c9182f2594b0857abad98ae9828985f5572b6c097712f2ee2fad986298218a61ac6738918ff1771fe5b9c634656c769410ce952ae9ba17955c5e55b1772c6a085dcb70b9146e88bb9653055d33d7b)))
(br 131
(br 174
(k 9 15 0x2e62c66e858c3e8a12e66e95e1633366e8b19fe6085c95b624c10a15ecba8312549fe35ebdac60fa1426095e17a18e509de65856c6315e32cd335656cbe9650b960d631633147785b9635ec44c5e56362458d535fc1e630caf07991a60860846972186bd8bd97a6982eebd9a61a66096e2f66285b8609fe54c304db3bc28a33aacae658433acd8bd62c515792fa9a86d85e4ff1e6cf8768bd0fa1965caee0c12e4cdb1658d895bc5f4bf8a982056f34c54d7f704cd0b50b53143cc5e4bda76312a98a296a4586e8c50c31babb93b0b51527395e2fa2ee62cb928a28a5a95934c196618db073afa564c50bb9533bcb79a619b62c28acd9595cc32c56cb7b36bba6a1593cc66d771794ed7b18b046b165e4b9624c116f04d9b67797d335570182d19734eccd0b999a5d42dcc11a6bb82fc4599ac5837667d793065fcd098b33563069822d6530466b165d46ad7f2c61632ead0ae61e53042de60aee376b18e6b3e315792e47345ecb79a65d41732de60b164f59917b5fc5d45ccc1674332b98d7afe62d635655f)
(br 160
(k 7 12 0x6291a2a657cc7aea59410248b3a6283e8598af8fa42839abaac6549962f24945fc39ab1abe09750cafadeba9b618f5bc5bd631913163165babe1752dcc69855dcd32f42ee634a2af25bcaf8a2ac617757c31e31d912fe5cc39a62af216a314cb58d7518d14318abaac2768ce856ca91a6c2852b1a514dd)
(br 146
(k 8 11 0x2f658c4d45c8be98ab78bd96f2f42f57f18f3345ec4d56f5dc2ee6097f32cbf8a939ce75fc5f98a5bcbb9da2c65fc58cc51635dc69830d9b1a6b797a36666ab63566f57931a0bd335691b75d58f0ac96963c565af64c0c13bd932eabf8c4ac61a61734d5595bd532fa3bcc78cd63c5eaca2fc26a6093e6d863d8b1595ccb78c6af258d530c7af2ce9790af64cc798a0cd3bd7f19b5f4bda762f22f6508cd5dc2e65fcbc8ccafa628b50af2f4bd8d339d57)
(br 118
(k 8 13 0xa99a51635ec67cc08d299d1811665e9820bd30433e5ea86c696358431a2ee5ed4318d694bd19d6642c2166b99433046f4c54d55909ab025bcbd9435146746757315758c58d430b197750c55d895bc664624b18d1991665e5302af8de85eac619d1e44cb32ac8334a19816ac50d635857d0f50cd2c257c7d15b2be26ab09533140fa5e8e750c2b2629436d45645655f0bbb3aad89a8f51813145fdb554ddb1591af18ab185dd3518157cc4aa63125fcbb8ceabead82f46ad5f2e6668af98aa1b9aba8ad8cf98f4ecbb9810afaa655cafaa65bc54d610afb02ab982c686298113b1e554c19aa9aeec6b32286de8c4866866b56af860ac2be86295f15f2dea1ac62a635a7355f1890c557ca1b3e2be326a9b02ba8bb98f05ca6ab797b09aadea995751579)
(k 9 16 0x69858d910cd66d6f1fe0c558cbf25e0c5564b08c6ad2332be823d5f0508bd57d4317d39cb99822be5f45bd5915f56c8b17d2beb185095918a1de668ceabe1eaa1aeacf854c639ab5dccf83348f17528462ab618b4bc62ac65fc3045e8cd33e5fcb1aae2ca2d2a18cea6a5f4374374c1514675751453356f6e4564c08c09422bebe8d32ea18d564ba97d1c460422cbe9825d4bd04992a126588458c12f45090e16528a6e88d1814f44bc5f97ab19d22b60e91baad9535dc58d7f1535bd85016e74a7a1d2be98e0a132cbd18a17d57c57cbd34c5d4978c7a8611e69855d652c633ebaabe286286b1afa6696a062aaede854cb915734c5a434d576f46f59d15716f2ee55ccb33a7a85a8ce8b799d34cc15141ea3c98a468be8be9a60e72bc69834d8d57db30db3022be529821a6304beb4a182b28c08a567457c508f5326d9aea18257d810d9b1217557dad58c0ef2659334c30dbd13512f2de628b1abe30258cc716f18f604c59a645aa61b61b65c8f517737a58cd314aa182948b1631165d4f517534ac08d2b7a0da29433ee69351a5614a906d30a5098614a34cc096aad97a2fa2b655dbd33a1651815d4595632f42f57d28a658605752be5f4a298e3e82eeb9862abe6bd991c17346bdbd1630ef66c136585ab57dad05bcc7aa669826dab16a1821b6b98d3186ababe04d99f22c5a8d987f98253abe2bebba86c68ab9530d5b3eaf8a1b325959d1652862c62e630cc0ab6af830c97b663565bd5f286a9aea16f64463d730619b62e6409de2dc2dc409a6a28d9858c315ab57cbb857c62b3eb7a861733bc698cf98f2dea185e8c133258d5f55d7d33579)))))
(br 151
(k 7 12 0x19616a3348f15b3224f4c29422aec5b4a6f4c28b10a50bd3d4b50bd2e42f4c12fa1992eac69652fa58c35ec69652fa4599abc8af8abb5e13d2b6d79c1604c68bf9cd0665cd312d7ab6ba86343c88133599060b1a5eabe624bd83345eabe2dd755e4ed14b3ec30456c56daf09b54cbd05eaa662862afa33455c35abcaf62ea2ca5e5572b6c486698a5a8be82f4cb1822fa62af23749917534a56c2f462858cdd5ed6550513)
(br 119
(k 9 15 0x1430cd18ea5830543594b095b2ba28a1b63356552c276d0ac2276ae97d0db19e3355915d0cd2ba19aacb3a165186ac866a766095b2dc296539431735658f6dc2e45e8c515315d5646d94e2c25645655d15d2f4d30db2b25b86199ad38698ff0608da1425e87d19a618acaa62dc54c3a4508b918aac8ae99a9198eb78698c50ba97a2fa6285e982538ac8f50bd604c70b917a3d4c09592dc668ac8ac8c7304564cd1732f2cf85bb16aeabe0f234c2f4c10e23c8951ea5f42e47a9455e4368bc8712b62865e4d315e39a3d5752f45d4bc8fa61833cc105e4b921464cc134c3e833c65982be85089517a1f4c71d2ae81e4508aeaea6187d334a086cca98a18af38c658c72f4302658234cb564564ae8438a752c52cc70c754cb999e608618ce9b3316186a18618f2ba8b705b9522f45f8106538f2c795d304cd495770951862ba304bd033d7d17f4eca98de98163c66d5d31424c30d5913b5945fcc5aa61422a4db05199e27d8f0b2b1e5b8ceaee668244d32a65dc1a537a489a6c78c599a5e8b299b0cf276ac8bf98b31aa985b84799ec086d85ea76be86746699e36c5a4b09652f450c62cbd5f45bb1e05d91a658ae8418c73165e88d33c31e5b99abb98292854c316c79a13346342dcc15dd250548c1334ceaca51454c3353b0cd5dcafaba05e8fa30462b7a3357d5e557)
(br 127
(k 9 17 0x15b2d259433e26d5b574165366aeac631258d5b2dc604594aeac6514246574b75642b2d386e9ce31d4b0cb1ba9daf60e73043746d8db99a14e334d3b16515652ea30619d434335750ba9ce29cbd6dc39d9934eac87d85b9792cad38e758d4312530a68ca083a4b5182ae9790a2b22346c2af6282514a90bd1ce282494ae92568465b5e35eba8598c339c31cb197ebdab61ab1250bd5842f579694c8ab61a533aadaba0e933ad299b316645594d42c62ea24a1cebcac6d28bab5e16e60ab62c6a09696241632f5352820cb1c6ad9daa58584dd0c32f43b4584bd3321c61c6d7ac62bccb1610d199d564b296317d584cb12539cc105eab218f58ced1635e43b561125594cf50c18b565751792eab19610675756dcc98bc9256645e563594cd5dc2ea3045d56356cb294b02a5bd3741725b97a0b72e4c1574296ce8c128a2b62f2ae9452a45845655d2b6514b75ec36c17a67b4e0a73b429d5d37452ccb17d0dd2ba9196e10a2a4614c1159374538cdb262465b8c899e5f5770cb159494ae865af2444c74d42bc608cd31a5d43342f4c128ab48d78fb092b5ebb8c58cc9415dcd194e69d651790cb19a5b8b28cb1a335e3baeeb1a86b786686e8cd5742b66796a11e7694118130c604bc8cf979304bd96f0bd27660523060bc21829d8bf8beb3ecc959302db8c0aea5387d8ed1865d4ae8c5a826042761ecb19816b44ec6689e95d58cc0962594a08c369c282594aea76564c0b6e5b8498619233065f466b3a2b65e581181336ac8c0ac6302b298e0c72445d42dcbd1824ecb915b6040f2264ed1723043b45a97a5755939c31c1c633d791a356c56c679825a860860af20c15e4cd29c5e46085bcbcafa5e8d199a6185b8c10c739c17abe86096638c1e4b70a5334cb3b4335410c5ab25fc62cb918238266860b3a5e55d5dd5f)
(br 115
(k 9 14 0xc517a4f410d37a62afa2d46946f57d0da2d46097a3662dc33c578d32f42f4c1634a2af211a1f4be8dd30c18aad8d28c55cc1b3314af5fc5fcbd07d0c5564a28af2d45fc508508b76bc5ccc53041f4a285fd593059d06097a0a91825c98abcaba10d1e423d6318211e6286586091e2ee2b2be94517b6049f17d315af0c518927c604304b1b124d48f67c5fc23c58d7f33abe85aac2302bcb1e1362fa4782fa47ac6304b902e4acafa6048f31450c6294e678608b19525f9da0f22f6332bf97d199604604be8d29bd11ebf85650d31e3024695e3c95d1791362fa574a115d2e65e4af1b4c506d08113218650c912bc6997a062afe3c88b0638c56ccaf17756c31eac9a615e34c4f55b18f2fa62b025a8368c09792ee5f46917d0da2f49106d17d314314cea6a18a2355d053a865eab226a5c9829284885fd8d2ba214dd2645a4cc98d3225a8768b52f5591631a5142ba85d4be97958c5d4c68f20971262785f17e5a99613b5e4852e41772e42e56317d12211a5c85c932ac8678d32a4ed1752f25f45fd3b0768cc96abe95d564c523c17a2e57903c91e0a923c8b08f14e9d8c6b7e32232d7d3b58108116a0d32e45aaee2ee488adb020912f4214dd07931463cb50b568c2cd5d564b717927a39a0bfab2e6aba5f41995655d4f4c1091175302302be8ba99133233236ab20bfac65caba5a8b18c8afa2fa645812a41b45f4a92ba609da1325f4564609f6182c08bf973574dd4455f)
(k 9 16 0x30230261abe0bd3055f605bf2a639a7557731212a19a6f4ea999312d9afa1530b55dc5dd7d6ccbd8bb8668c11531536cd810b519abbb1aaf8635bd6250d0c3181634434beaee625a50afb025dd9d0cd2fa1812f466b7a6756528a0b511a6f4c1012a3199b304b90b92a6628459991f58b1b308f16e21a60abe1b32be69aee6682bd7f1733045fcc5060b1a182d299962c57c608bd6755928aae8af9891630e35dd7d15f31e5dcc48de84aaeebe9455e45e55d05e8e6b325e57d1f4564be8bb98958d4309a982ce834cc7b0257c305892ba2be2bebb9895e45cc624b997b2be50c69aeebe86f4bc8605772c2dfafab18af85ccb51e5594341d5332bcafa5645f5812ba629da1a55cc5757f0a996531e5fc54d796ccbeb161c114b63cb9b66c08c797d17f3025f5a558c0c628c71aee6cc11ad2b1e5b8bc8beaca1a53046cc60ad218f674c6aca37a3057d0c10f52d466b32bb8b98ceb162cabe98f06d16a2fa6084ab32bbab22ee2eebe9792cab1a860a9ab2b997d1592e615ec895d2c2bb873d7762c62cc89612fac78b098b33ac0a6a19b02a5af5e4b4b666858b2ca5f419ac58c5afa5e58f18f33619b31eb4b16316b7831d9b5cd590e08a5b4a5e4c895b63c11e5e4c599163db31a51f22f4694a90b5664235c166d8134d25))))))))
(br 162
(br 131
(br 102
(k 8 12 0x1491521773bc5b866489152b6aba2b6524890bb234234b114315b61ca12ba2a4c31259d18f0ed0cdb325257930eb6827d53061ca156c3d44eaae5bcc308e94e2de61af277863d6f18f54c63d2f16f19163d572ee18f1dd8707f30e1874bcbb1775bdaf50d750b713e28e28e2c6c396e14a27c5b8b78b74bc5bc5ccef2daa3af24585b96f16f34c1b6b287794354d871872deae94e2a62deb18bb16e2eab69da10e0795b4a5044ae656d8f28e458811431635b4792dc31ea191a17e6996a428588589fe2b251c9f0a92945b851c9b30e3fc27c870ff2c45b94e08d17334a4f8a3ada45aba15236ab8826d7108d15726d5d1b92a56d16e7682246e8a516f2cc538ee28608f61cb98833bc538a91a41deb79961773bc5dca18a961ca130cc1)
(br 110
(k 9 15 0x4b8f263856cb72144d45b8c89a6b7856c850852dab797e2b6332b296d3041a6ad9530d35946756d26ac0833ac08b1afa33ab68d61f454d432a40e2c38b117105da86749421422959d1436c45a41c49717633a3622b2ceba6b793a2ee16ebf84a935292b796d0ad96ec084f8972dec38ab9592b6302564beade4e9320b75bcd181dc6b06b604508ab9262fead8e612a1592aeb993e56cbb304c304cade05d15721454adace869aa635855d9d0ba3e8c898b5bc3a6d296917762d7b17b50c54ca161ca702b26084f8c356ca10a158d7b26a5b42ec5f4b88b8ae660a86768264b690a0698af30eceada54a822da2dc3165b9a633a18b2644d8bf9872de4084287117f2657b2dc1325b9d22ae28e578408991b13a56f34c265352742ec6382dd6f15e4e9422f615730239cbf15e2ed8b1572de61c61d7309d1a62bd77181342bd85797b16ebfb3a19d5eca12a415e5956f2fe15e3fc594acade2dabfb3a0b7695af04ed81342ceaf60b770434c594b7694332b9a6a7482bcb797f5eca13055d)
(k 9 15 0x5e4b10b13044e89b17f25e5cc5cd771872eead8574c15bcb71570fa0956755d4d41522147d11a2e431a0ab9525bd9d2c48d5e430c4d440840adebc8619524e8bd96d15e5a82d5a30c9afe5cc3fcb7ada59828ebf96f574a106509b1de268674bda8e2ec4d466d5d5bc6e46e56f2c6574a90a928e2ecb79935b48d5e4c103c8992a6b697b4c4599630b35d4b500b24daf22dcb52944d49d0429755eca108d1795c40bb5c5311665bd6d0bcafe5b55d05b4b35cc5bcc9af29a982769962ea2044a82649d4d429ca090a1813a442aba1da09a9d2618f25282142f254d6f4d461c599795b4a19da5483bc3bb0e12abf96f17929455c69d732c630c5e53507f3bcb6aba24c5b99d3822f29a96d5755b61cc78aeade3783fcbf96f57433a9a93a13aa18c38c3aba2f2b2ada4c8b996305fada26d7f16d2c654d8f09b55c2856f18750ced304db042ade5d42749916a13d1792825890a1162f22e4992824e85785baba63cb53a434e6d8e716e1b6b78930f30852dc7389322c474738b11265382a454d872ba55cbf11e1962da575655bc990b70b71264796a0ee59455c4e9de24cc3304d3)))
(br 151
(k 8 13 0x17918361c324668a9594c7ac62c6b88b1ad20e0b0eb8874b0630ebc84a8a92e2b184aad2a7818ebe8cd5e43a460ae21523345aacaab8608dd0dd182c38bcad22fe12e5e5a71750996942a4c139c192c1b0eb18d583595216ec394f32439ccb17d31c931762fa5d4ed55c3b56f5ec2bc15260587264768a78549326e8ab8af132192265872d4e728e63cab8c998e324324ed0ab992c3aea2c655c16ebab0e668bc8e70f90da5a820ca93b439cc38a7b024c9821ba5e4a0b3ab685e4b1b4e2dc304e717955cbd828e668678cd2c454af2316648c122c2dcbc9321a750cab8678cd5e4b50c91ba54c17f5ece70ba8af3242bcb50c93742fcc15dd653ec5f4b182c88104c9ba54aca5c458d6f0c30dd31c594b48ce96e5fc5499231660af60c332430ccd3bc0c33756319a3254361d1d)
(br 171
(k 9 16 0x2ee4c4bc8e93cc5dcbe98616e6d879b362f215d0c99732dda56bc5393e23a5b4bdafe0d35e45b8ceabab7850850ada0ceb025ecd32da1bf305a517518266af204eb4a366275812dc7486d836d792fa5b4a93041826ccb69a628c7999ac38ce9791792da6746cc63953284c11d2ae97ea3866850cc10a1334c31432d45ec23cd31d2ae82ba4582bcf31f4c91720c7aeab68b6aba5a8699750bcaea5199a19a15e548a512a0a929c668da11e2bc23c6d08f2342ee366a992a0de46942ae85749511a2fa63ccd53c2342551d0a13345298623a52c2b22dca12da142bc88f574b53051933c5c45f5b1302186ce9751320578e26185fcc31524c82349d09d19613a4cb3aae82a44e9436c45fcd5932a79ba0dd2a4ed0b72ea1f24c8ba8f22321daba9525c82a44593a17e33c4c91a254358a126422c8f0992fc5db0e23a33c464a11af2fe23c9905099e19ed7916ae8c38a1b1e5fc6784eaf25381b324d7b5fc12a578bc8af0a90e6bf9422e465b5e0da274a707323cc316d2ba2a4ed035893574768dd1812f25c49d093234538cf53cc10b70c134c5f4cb04a98228438a3a1daba86382da37afe53ccb17e4c96a738274b70b70cf29cc10c917533420cc130c3058f0bc99618660a76060af2668a70c12f2674c5abaa984e8b7030d755e4ae85cca196e5399a8e819254d5d274294c33a4ef)
(k 9 17 0x1f61af61cff02e64cb5e6383e99e2f277a8e15e1a6324ef19e2baa38c15bc2925c4b28b8ade3c89d2ba28209d3255d1861e4ef0aea8e28251cae8ef2dc51d8719d0c32c67f8ef31d7b5fc13536c1f4cf64c1bac985aaba1a560c9d2dd4f0ce979464bd8ed2da2f61de52cbdaf23b4b6a8e1193fcb685087d3bd770a08332ce9912f2bd9fe0850fa2ddb32f6a3a3a28e4e9d217916d51ccb0cb3bd6f5d42de16525c2e659485196b7b4e0c14641925e51926a5b56f31c3b4bcb1e2326745fd4b15d5bc2f6a58a764cbaaee0c9192b295d674bc85997f2b65e4c10bf17f32461b5e8c85dcc91bab6864af62b65fcb696931c66b0e7f86396d14e2dc738c7af613a34cbb8ff0d32dc33caf0af18211e6994e17219e5a8dd0b934c4c4c139d9302bdaf2fe214608cd1d2638588dd18610a638c139d8753c2d2a0839d5b61c2bcceaba19617229e609cec98ba8991923165a8675872ea5486396f0e761cc15b457419ec9ade2a65bcb695d0c15e59d4d5473cc2dc538cd0c30bbb62b2874b0eb7873873ad2a78a78594c129e16e7dade4e8853065785b94f264c90679925a8ed1c630c2e6608c315e6e8a58a91a35ecb196f32c5d4428c1335770972c617352c3a460aca0fe33d635dc16eb183246e9f6b2ade2caa7b4e0c3374bb94f14f32ce73fd43))))
(br 174
(br 96
(br 115
(k 7 11 0x22237ec08ea18a4457d0a711ec99610d309d31423c9914e18a57a4a2c21c155c51cc1a4a628b0b0a8e8548af91e152494a71f62cc2a4a1092ab2604c517f0c50c5312bfaae2aeb99850c9b12b0a3aee8c089d26a478a92e4ce8a10c0a4a628698bf96108755cc547459ab61bf3142a4628fe18a2c45088e95207b0ca4a88529ccf0a118a578bf93e2f262c5e5350af3154f1372ccf3)
(k 9 16 0x1b65dc2f6bc8c29572c26743141c49f29d9f125326315af061559302bdafe21a21a5e4f319b2ee09d18a624696f5570c50d3232624b959469424c79aae4455921a24cc195b2ae6d8284712f243523183246bb8868e914234e6284fb0e1a6465773cd8153c2ee618c08c487f5fd5317f33aa383f9e61b6a7a6e28e2ae86abe6383cd8924a64c33ed99936bd811936754710e18b4442e488a8e21da70629473cca7026daf64c6757b19324a31250879a22a798e17746462831d9337ebdafe18e12a538e904d23c1a45791a0d2234bd9190cea32ac94237a07b25450ab2234c50bd9d23125081dcb50491bcc5152ad89b09b284bf98e18a53862c8d0a716a6291e8e84188f18a136314a11120774948d2e42b6478c515b464cd55c1fc18a3f97b5cc2b2b998e0f319b2a649a3219331d8926a11a5857b6046744945ed935dcb995e0cd98a928f35940b564cbc98b2e6d986486949511aaca324d435e5fd1d624bdaae9b85f4468604a10bd674628e2ab8cd222af99e2f65cc594c597962418adfb3a2f230e51ddd06b3cc23d5b17d435110868fb18a6388688f5dc9b888a8e1653143150d29d930b9afe18ac99d233418931c5f58717d4dca3b0217d4dcc19875cc66ac27f86384699e2bc7d89910e29c15eb09116fc444752fa0c0996a38c914736c6044684aab267a4a31618b51cc39371471f629c62b26284beb022aebb85952517f44429c54ccf17d2f25fd4755d5977428e2c2c38bb94708d13e5dd87494584cb60424abbae61b633c27c67ab2ab856428e4dcbb97ac086794755d256f471053cbba225c8bc8ab93226e51cab9b63158156c5cc51d2515b28e29d57334ef))
(br 84
(k 8 13 0x53c698478d329e738af1de18a67848cef17733c5dc77afe3025dc5fccd3fc5fc6057930a6754717933a1812e58507faf266abeba8605650c09a6cd8c5afa5dc5dc5d4bb99e2fe33c2f58936d37064a6e5786746bc9f2fe638ba8519a667a8e2ca306c08c0aee2cac4a9e18117748c55cdb2f434c604cd15e2f265a8e37a53c54d473145d46644799a649de92829c930539964e8658a75d45dcaf0b917305b32c9d15e61c33455c9d55cc38c4aca5c8d315ea798e2fe3fd470cd03e942335570a70c555c5c9a6175675470cb18a5799e11e29c0fa3b4cf07d32466aea2ae1b630c53b024ea6e0cf1895fc5fd4731413262a9e739e601dedeaeecc8dea8e2ead08b8857b0e0c5b12e6aea1feb197a3e8734648649de3e857963192fa8e6b4227a76b0213a342c3856cc5b9aba87fac65c862c8c95f55c1f46bd5f14e62c869fe1fea38c733511)
(br 78
(k 9 15 0x14766cbb8c30c308cafea981fcc53cc3124d4699b60bba32126c3a220ae27c49996918e9172326bb9a64d455c55da7314889e60cb161314c4b023a44651160d4f0cf86048e926bfaf62ae29cce83a9256bcd319f4d41d232cd32fe4fa8e2ea17f605112aeaf98e1364d45fd251e632c698798adaae33660c4c97b29c29c7f05c8de638b33cc3129291e32d7f14712555c55c8f2bcc50cb061d8318356cc549411e29c5798a34cf353c31c27c868cca226585fc5fd8532d7557ce7051cc0aea0fabba4628e4f8ab98617a0669866d8c097a508314bd2642ee19a2a660cbfab2bab3a2eeb999292804548d7712327c5d8fa0fa618265811425e86044f8c318156cba96117d2ead89921426d9721926f432c64b0258a221832a6658ac8c515954c5c9b628e2ee5c834d470c936d810c9172ac93e749de2be28c332ac9bd302bf85c90d5dc32c5c83e8c92bc1ba8c93560460457869d8132c2bd9d314f30ce8dd2345ccc51de57ce902e4ef0bb9de6395f3a40ee0ee5f4c9aee51c7d3026485386595e186588c099231cdd0b914e234cd444ff)
(k 8 15 0xcc99f5e58130a15734daf1351a64f857afe0c548c48d8718330e798b49810c32e4d30cb306b1a9e1d217951d1157c62c4d5811a6314891a61a65c8d78fa28462caf1592d21a6c098a192102284c5665571250851712bdbd2c669c34d7753c444b18bc985222baabe67823ca78b199e28e57a4a05099eba85c91d61cf34dc5945fcaf19215e584302bf97728eba996302748af8bd1591726385389533c58c57992302c3a227f82644345e9964949b1254d424aa79a619f0c712aab8c3a9e5fc8f0adb322bcc390215907d6057515f34c5856332c2b2ba8478c0afe9293215e33c9b9471591a6a79e6629ce2be2bebf8224d30285116642e4494a11462257546416a4098a1792e45395f125315472c6678222306b1a3257cc71a6a786782c4f312533cc54dc46430e798ba9621725198a14e1620fa5ca32889fe0bf8faba94718617531644817a64aea428c3975285253bccd))))
(br 102
(k 9 18 0xab9365e8bb9190b894e17a4d8a955c3b429d4f57d8d1432eeb18889250a707714e3b49b15214e62925305810a705ab46146304a718d18d29ced0c153c1028897d33a595790cead25e4ac8604bc98b2a5654955708884091ebc94f1e618629ca7a86bb817ab0a4aa39a62ee31a595111692b2595250c30c69421422a4c34445f4ed04f8d3102b49812f2286aca4a1362e250850af20a1152928ee30cc155c495371430d309b3048c9251b624a54aae53b320c524a28cc50bd4942046996a2a4538518d35bda551c29c478548894941b320454a4a62aae2ee19d5c4c597918b11ea48f91462de54aae8c85bd8b16f1dc3b4d198f0ccab25952555d431194dc1da8882d5115e4a1abeba99e28e32c23c58ccf49436c3cccf55c4954f092b02978bf94f2c64bc51c5e4ba8499667684f8a92d461d4f4455f06657929e8882eea499d5d4bc9611616345e461ad2978ba85dcbfa5eb49594951931c5d466430d7530e7992f1821964445e488aeaaf85855f2342ea674f325e30453d112a4634332bc987444222c3ac20c71622e431c5c9426585fccb52430e4f91e13e518bb9872f22f253a220a732ca95d460a321a70b794eb2b322c259488888888b3213e07f6dcbd1526094ec6830d5911d5bcafaea1116342140eebca22cc8658c358c2ca5245e9863b575027d6553c594a71da5e42ca538c6a9e3b982bba867f8608bb97525e2eaab8ab8cb584c3175504584286b09730bd5f458565304ab97529c5d45d56115706585d902cc975182bb8c78d28a9b3a63c9d1a633a6097ab486b4bd19d5a5811990ab9a66645d4c7a5ec58cc982097aea1b6ccb16c394f1870c136d8159420418b5a4bd0bf98b2eeee98f1732de5dca56659d04e8c12f462cb998f665a5065902196324bd0811e42f49103fb322f4a15d559494ef)
(br 96
(br 192
(br 146
(k 8 13 0x6151d09f2ae4f97f0f6a384993528e2ae32d6f48c4d5771654bcc714729c28e6da6e0b53149a92f0d2a8eb78a712f31ca78c799d08d63423a4a85491a2f4d31bd16a628bba6aab8b288d18a2a4235351792f53733c56456c25561474768665a52fa4e88eaca0f912a8e8ed04a98a468c30af11a5fcb35ec2c2c78a78b0b1e12a53aae2ae664c2ab20bd55d6516561c2ccc7a8e698aba6a7385dd692c25645856128e63cbb96f16155da526a0c1aee33aa3b4aac97a06d8a5675590a32c2444e0afa2b29a86d9775a49d1370db37a5eaca3062ee684cf2462aea38db4f4ef)
(k 9 19 0x4d41e65858567461d1d0675592f2abb1a2fe0a155ce70a74dc678ef4f437456d1d59416561c7d94f1dae09cd0c31f625e69cc4a9eda9a30e71ba2c217ada8ad9ba165434c510d2954f12f0dd53c4bc6d54f2f4244434ce92a375b11651574f4adb0e30e4356130c36ab2932095444b09f61892c2a78bb99e21aab8ff1ce4bced69462c62cfb2e617ab08435613b4584769b51ba2c286a9ec68b78c5abe51c61c76aae4dc704e6a9e14f39d610c54bc2ee8896130e53c7d9de4e8434c50c558433d890a795f31c9b9470c74bc9b0cf1ce0e729c39d5b18b33d5728e6989ea6a5aafa1652c27f95f161171119171625a718d69cbd9895f56153c584ef06198d3fca7afe57c5f48ea5e6385e5110be9354454f14f5842343ed1d4bce70c314e2bc30c9798e39d8715b3125e421a5f51153cce97f14f3cd7717b1ce3bc56cc59735f44bd1d26aa3856d6518a5848c8ef26a9b817a2348e98617aa797915f18a7699e29e17d6949a97a1a561d1d04d96a4d53d0a926a2f5bd1da29e8683a57d18a4349a861b3a4f49d0275c126aa785e94f33c4f5a31da5e58d31c0a744d5f1795ec27a9899d34c6293539d576fc56461d650e74bc2b25e98521a4d54f17929c4f4c396513d29c435791ad53c850c513553c29c63a8e18a7f8e725e7687f8fb0b09f64d4e71de1f6c384bd855e44c8624c71de39c9aa9e28e53c4d4629ce3bc5a4ff29c9d05657b26a5e90d1a72ae18e678d39231fe33ca705399e9b8e09795dc73a9e17b5e4991191de19ea792f26e7d8a78ab99e3fc979dac68a78a789f1fe1fe65831d8328e578e714ebd8658af1ce9a823d3523a678c691d46429e7384755733c33c53a8e69876847495166be93521a6296ac981a65a8990c31f68e861d1d29e274c539c1352347db1a30c2ae4696a5f42542c29b9f68e99e1f62f2658cf4bc26e55d8d26a594be8bd3bcf9))
(k 9 18 0x56cab82f486abe7f85f47393a29c0d2539312f45dc5dcff435790ef17d10d5e45e4ef5dc3bcc704c4bd23a678f955c5e45f5574bc594ab8a1afa5dcaf8f939cc317713a0dd29c2f486aee7f8b0a8e28e978166628c2ac28e9ce7d86e90d06386395f1a65eb6e15f44453b8e17a4357717928670486aaebe86e9ce1ce63d8553c16a23a4a91a2f417a63867aeea7829c9d0ab94a2aeac97a17a48ca998e37a2144f4be94a23432c9d5dcef11d11d55c2ae4e862a3abea5e18f2f68e8be9790d362cc794355c1f28e97b5fcbb8ad8bd53ce749426e1bd6751d316b289ba7a55c5c498a9e14f25e61c73a62bc86395729e29e73ad21653125c4d08738c39fec784a9b68e8aba1a3b45cac20a1afe39cff16553c53c33d7955c5fd375644d44f45a4b90b910d55d610b4aae3164bcc497a4358f584a514f595e510d1b521ab49656f42febb8e2daa8669579316ab8b2ac22c255c698d1a86e697a3742f250d57254ccab218f3bcc38c38c753c978e74c455cc58c79f6316c39651871f612ab29895845dcab9375cd1d5f42f44dc738ff584868ac95717f5dc5853725e76854cb19575e4990e711d17a2bc33cc70a739d570bf98e7f92f2d458433c7f92f5dc2ca9797739c3fcc726e7d82f57716919eab9630af30a30a9a8bd56414e4355717ab085e87fa1ab28e753d931570a7aae3faa197a6745ec68d431decc9851e914325e55da30aba627698713153d710738889de57ca197a17ace9850ab92a614564deb3ab8af226e55d3d2841f68e8b7a6e1373eca78468e72ae5c99e0fb5a52f1613bcf91772c613a0ef3e57721ab480d2738ef5a452afa077ad2bba7a12a1ce5c98f21a2956108d0b191a11abb886a9e5caca063d6533d572c22ae584e718b2c297833cc7aae31e8c92f5a51d4958d))
(br 180
(k 9 19 0x55c31ccb0c73242222fa7992f0bd21a6352530a63a9e1411e64bc8898ea38ba97d1921966e85f4dd44450c8897a7f818634cbd192888a7a5e30a30ccb0c3055ca72f4db09797a638ab99215932577494ef14f17924a53ccb25e0ac98f23c6f52f2fe53d2530a24aba86187055725e928fb5f4c5053d25314314b317618a53cc30c534cf90f31252f4f50dea822227d94f37458830ccb2e62fa11e6995b28618a56d4f2ee928fb25e5c9ce17f4443cd4f09d4642bca798a069a8e65abe0578c7b1a9297d34c4951d25450d7111d56c68d89092a3a8caae0bcaaebe98a17a1e64945e9a658d4f111171232ab87c8bd50d5f33c18a79911069b2666c5cccf0cb18b2b64785e4c5afa62b3e06991e62862996c78d1b12366a1aae2f219ea1aee1710f351cc53122eea1afe17134c13a79869a4aada9e2c250cb89110d1aeaadabe7385845e8868bd5d410d5d4c52326399621a23a408c93cc17a5c57d31a435113fc286928738a194f5ecc485eabe1023e4c55f42fa5eb5a28619e8cb1a1922ea5e8951613142fe4d87398a6bcb098b4951d4bcb5)
(br 90
(k 9 16 0x7485f4d311115b2c2928b095ea3853d1124abb95f09519612a88888b3223215e62a4a1793cc62862a4a19b11d63d2523cd355c36658d254dccf1531e624a1794445e4af24a3155733c2ae6789baeebf82bd7f1251251d24f9a627a5489298a1a6b093551c2f25f5111d2af8b185791948c798918f361c61c5f51157c26c1ecc52be4e8588c313e172798cf2be69a9e638a38ad96153c57ccb1592c2bf853cf36244749918b5949e93562465829cc51963886590d584624b095b23c5f48e932ab84d869587187594c50c5ac231e5654f2ca29ead8a7b0e11a4f44887c90d2e4388b2932ab9a64d5250d315e53c2fa76abe889ce09d2c22bccb0f362457c2350d3a40ce5e97d19e2be09d26ce931c4f4c90c961d113fc0af17ad6a4a1195858d0ed61418a61d615f42fa61d1d524474c388e95e18abe87196330e5eaca978262bdafe17f32c4351157c3b4889250a12fa6585e51124a5e91d0494f947424aa198b2f43e492b4631abc8ac9790a15dced55ccf06594e3cc4f8af04c4c0af2366c5865b46c7aae0d28d2a1aab98a1bd28eacaf6bf823c564ed10d10d3b4b90b954c3b4cf32c3b51157ce711911d0c53b45e99e11d3cd8f1ce19e2c2a395e9b8192c195e2aec48bd93131c474988e717b30a6795223a2fa2fe8ea62af859577065a3a73a861614742ee679da8c8be98a97815f565a32b661d0d0cb3b4678748d19965e8768748bb95f32c28e6598a868748a11311426597a1962851d75421a28e5e97732c17a639d21773b48e99e30e6484bced1022a417f39ccb434c564c286b08cc9b54c40fa5eb9a1d2346584cb0cb2b661a1a30e17f2862fead96139d0d3157d14314714e2fe338af32ce33fd75)
(k 7 13 0xd18da9f661c9289287a8c90c54959d2742e58d1770e75e454d470afa8ea087f95f7358715f3eca3a2219e32c3bd871b35e55715730ea18262e69863ed2f1411413121434bd6373459581494bd0979923622ae6598661c92873a828e847414e659fe4dc15f30ccb39cbd0a70cb132196264e75e47d8af93730c9298a868604674674a19255dd5733c33d371813fc73809b1c667aeea49634bced))))))))))
(br 153
(br 102
(br 119
(br 186
(k 9 15 0x7544dca39a2ac8a1ae25b4a497d3165acbc97a2b268aa62b2b8aae16d2f26455763cbf8b69c7068adaab9871794755f0d6af2a3ad219f34a5b4c3ade34e61d5f19d4dc5b55756c6745a58b28a2165056d29230e3165b85b85bb1aaf8ff19d29255cf315715f6742dd8b42c5b4c5a8ee982bc5eab230662cbfaba2b22da2dd6b55c5fcb6a8e525bd0b6943302af8b6aae51d9107a9aa03cd1d6755955ca4b4e9f8a48a396b60433ab88d3ad65a4ae9fe2d255caeb1619b5245258f0d50a366c4fa8e13e5a45e59131e314c5aa6b6863c5fc21db3186d798b18f5bc6cd8754c31e674c5aa65b5475146bc6bccb1a6a98ff0c799685b462ae618ababa508ae9963440bf694a15c46bc54da755ca98a366cc98a9b1ea497142c60cd514966cc78b8b1627caf3cc31672cd16e44fc3fcb6ade336ab8619532e6d398e0a51422865e8d1674345790911a2b6b1aaca0e2b6316a98b5aae2d64e58118157c605471872f22b65b834ec3ad65f4c7a0e2e6a39435146d46347985e54732d9d2868e9f205c4cb57cc704b996d38a1b0e15703cd5763c55cb750c3cd5b0c7196af863a8ece863cb8879b4aab863a8e18eafb6a8e8c194915951c2fa34ec399b5256b09f057b1e3e45c4d518f27cf30b128eb58d996b30d5741d31)
(br 156
(k 7 10 0x17ab4981674bc8c897929e5fc564c0854d075e58f1532d6c3a8a16b514838f915f31ed994f33ac08b5b162be7fad219141cb496b5658d0a79522f4d685a54f2be7cafa1535a55762cb5862d6f6746757f0ce98b565730ff5e429eab9735f55d)
(br 146
(k 8 14 0x41c6097114f15f634605071812ae54d9315705bb5a3555f4fc2e216e3555f28e55d3f326d2ada2be326d2ada604cd94f5c45ac675715fc51c5bb16306604d799d316d08b898b302b98b68b695967416d6754729e29663452d7955da11595cc4fcab94716ec098203cd93306ac98b2d6ce98114715766d6d0cd97e6bd7f05ba7eb9a0eae832d8f2de17933a8e9810cd98f37237269aa6b6aae1a330e2ae30468b1a18ea9ada6055f15733a192c5aba2de322abab2173564c5a9623a322b59831c7302af83555f5b43367fb169f8b88c395762c316695713143155f2a61a53158f53d69)
(br 174
(k 8 16 0x28ace95b0c514726ece973304174674850b7304f30b70d0a3a62c5d0bc98b18aa78cd95318642c79b3a35e315810a99475a4d0ada60842c6d8b130451842cc12dd3f2b6ab827eb996d292b59790b6b1a5e4c5aae6a8c59732f2674a48be8c59829b96f1375acc189b99b5e417e248468f2d2969674306cea92182b9ab22925e45a4bcb3a33a42d7317362d45031431579142ee99d1452a6e098219b794ce90ac0851c2a43c8b5912d28cd9a6ce8cd98b19b674d506a844b3a4dad22d6675731733062aea99472d666cc15b507)
(k 9 17 0x20eb68b68a489fadaab8a99472921535b5712b28395a2e220e2a670451c51d532fa5e97155cb5ada608988182a9aae51c41c32d6b27ea4ada182ac8658f34759d04fcc39e654ca385fccb16e2b43e5792e263d570bd3559d19d2fed68bf8a997f1473cdad3261965cc2b48150c2b416e85902ab84fca9a0e28e4fc6095f5fc51c568c150c30c4fd0b2a621626cc155cd10c119d19d51c51cc141c55ca38839226a8cea865eada28633a51cf30f310b23ace8ce8ceb0e3e4b755c2c46ac5d41c3cc3e4314e0a3aab85b5472b28395a1590bd5b5470c598f55cc994353cc15f5690c105b9373055916f09fb3a1829bab252ca79e6169050a7eb6ad653c2846089b82f59d4fd6b564d514f29654d7f0c389fadaa789fabe29eb485b95f31eaca860d0b3a6456b33a8e94f2f42e8d5564c7ad22d25685695960416f2d268ab26097d05d1af3547c8ad0216468ad34559305791591aa2b427e2b42e8a5182acb3ab88b49714c40b74fc2f4b89aa2b4244bc94314260a16b6aae18f4c431ed98b5b16605530a994211a9f8af1a634432c578a98b718627cbd30430250879072c3cb3a9b94319d62cda982b8830cbd3541432bcab9a256ab215763c3d4c89574fc6cc27d8b31e5fd535b50763416f31cd38adb0e51cf306389fb4e292c394735430e51ca130464c5796f32d6b03e58f2fe4fd712de5b4b596950c5fcc79932e60eeb623021867cb3a2da5e4d55256b0a10c79873cc5bcc36741fec7af23023025a59d18f5e56b56c2d6a48c109f2b4524d55642d231ec9b565fc6098718d1b363cc89a61a6c5861cd330d5341d45)))))
(br 127
(k 9 15 0xba8525752d26296d15f15b2a4b4a4a12ea184fcbba2205598e345691592b6ba8a48af574c50c50c731c4b94736c5511609f36d3f0d1304578152baa0ea4ada0c35d425c88ad212e6d8af50cf31250a295d5cc564bd2925b85f8b9aba5659d0b9aba564b3292315071491e6ba831c3d57753ca3a4ab686356d2d65d4166baa72af85dc5dcbaa0e61a86768579471871771774354f17727ea3a4a0ad96953d8714914961cbaaee11a61d4744415ec08ba97a1662da54854aea2c622c2cc23ca74fcbd0a388523caf4942eaad82a4a515e3257717723458a22af89f851858c7f1463b853a7e0b6222af8518a752c214ab2bc564b197515f2b2ce8ac9ea04095ec69692e28894925d7713f1792fa4bb4e1695d42d257aee64d4750ce30d2afa57424c5aca29592bc9c8d28bfaba888ae8d2afaa496e0ab694a918116b2ee51cc10548a3524558f507d2bcc58c3147315070bfaba5a44354f0791825b8c5a92315115b41b62d6619822725b86458d18a2c4b685b8579c6bba22af8c68be8889452e24b856511635a71115a409f15657888ac671860986bb858cc341c15ebea8e18a2d263511156524b750cdd)
(br 113
(k 6 10 0x66c9f8a7b0e79861d251874fd7712517551c34a325774fca9111464af861c699751773cd752ee5a4f32bc69adaa38494102ce8febb88d4fc5d55f2fc46537)
(br 121
(br 99
(k 7 11 0x3362d25894114f47428e658a78a4a7e688cd91d1492d2c08baa622bc5a54f315a5054aee098afe3fa8e08e2eea3afe4b88314f28455052a9e4584f87aaee5046aa7e13127e6d95eb685dd5926e2deab8af0ae9aa16d355574fd0b)
(k 9 18 0x6293a3045a454808ab4a1a1795a4bb9a260ada0dd152b695e2ba2eeba925125694d31812ea16b55c1aabab1e59ca38ab98f2ea6757703559d55ca794969423a354bbaae2ee888af292439a62ea13e63c6aaae31ec08a084d9aa579495b404face49b022bd0b0c3b4a63cce8c79872ce674d318f0bf0dd61c56ca796734d8124c5c423aceb1e5acbb8ad17e2d468b1ab48d299156431a6856933aae830e49a162bd6d55c2d2c6898aea18d27d59169575112925ba7e060aba5b9810ba8345772b63744753f2dd5905baaeaeb4a2b22b22b26eaae2fd0b4dc5dc7c8ac8b712e32d0b11123c42c15955d0b30c9f0b72fc196524bb96e3f8b895716e52442d5d08504f99685a8a4688585b93e1025f936065a8a8582850b574a917d0b8ab2ba95d0dd6049898a0c35bc344bf15d32c1a2b48a2afa6086882d2688a92fa5f8c3305570c319f2de659160bf34abaa922ea1eaa2b0e2922dd3f5b45746a8448a39520b922cd55b4a495e1872eaa485c46a94716b524ac9162da5495e0bb96d55ca48a4ab25793e15933e1575648b12e4f8a4ade2925c46a95e61a8616d3225f4ac9111531755242d545149149204548ba96a2256d63c8f0b1088902214444b929210e524a918b2ee5691e061292222618619924794619f3162f8c31924b8b69771775246596e18a2246582acd117928c2dc8f196bb99f1923fade1520a930c5748d4446585488d524292bb8a291a21c812fc63466d7119d167604b69495ac31a5d5576442ae4d8b6a92c385ad450c55b58f4fc314988ba8b4adaa385b54759c634ba846977205430b5081162152658bea722d42d48959d451772f25f45ad810815b5491495642a4204c5574af34d07))
(k 8 15 0x31a0a7a16bea729b82aebe8be95eb4861858d6732c2d258cb396e57943515071592fa16d55c0cb5f54f16951caf93f36c1754fcac95716957d0b354c70c30c75f431c1432b4c327d6d0aca1627c50c4782248f5b45bd751592d65dc5095e2ee5b49f30cd516710b13e2bcd532c5a4c094518b3554721c1f2a3afa17523cb78a2a16bb8514af0d50bba8e564a495b2f4875ac2da438c954c5dc5256b2b20d551c2d2a3b365f44e4695752b6bb85248f5ac2623257754d6f0a495917751c42aea5795616b52434559047a2211eb5959192b785dc439595d4524a2ad65798669a0e7a84f855c9f5dc574574d99535d41ec2eed299627c694c32dc09b604ae97551cb5813ea4b06638608c70c75d5770cb0c72ad5318128a292ba8b7aa661ada16f23c305770bb91eba8ba93ea1a0e36ced)))))
(br 131
(br 162
(k 9 14 0x5241c5cd12a16a428779a210a39c39c9530416d214548952e42da3bc4fce7214c10e91ce5b4b505caba6a8ba15e60473842861aba604f317539cb518f28e122b58b59326a8689521ce60ada1ce2d57d1b43625b417660b3a182ae93939c4fc2ccaf0af3bcd50af0e7634f90675696949c96f14957412a6a95e7982bc97664852cc5acbb16b244d527231a548d89392e45a9ea468738c08b52722689533a0cb3cc74c5a8bc96767ce73041ce3e59d12a0b7b3a575692a6779aa181524898911461264d99d59c9c8b38b7574162b38ee28cac95e14926d531590931322dd5d2e4e90b49793545ac4d4ccab21725ad676346c4baafa099272c089f9765a8c69527a93a047847ace5b4be972272898c30d52bce709b2de12e578ad89b15e59ca909b186c09e60b3a8e2cec78b719d5658109a972172c79772ec186a4ade0b7b1e18624d8159c5bcc0ab2578186779ce60416e63d67085564af4e4e9055aee2de60455a8e2ce4089f9472ce4993516f54c26a5cab207923c204a928615e5aafa7a95a079a7e4d82fcc79367494318f0bbaba16eac96b3a42d25dc95152a18574e951caf04296f079adec78c8b0215630c2c44e9e69c85b8428992ac46952578cb59c1562a4214b75ac2dd4718689818e2ad6f0c32745d943152ce98b0c71862a45dace0bb932274c30f35ac4982d637ace2a4112428a95dcab19d51caf3d4dd)
(k 9 16 0x63d694fce71751d25f5391750a95b5411852daa98739535747c85b88d17d15a13a4698a2ce5dcbd1ba09d18a7985e93918a17a274ad1a2738dd5a43365ece91774e4314f317b27273aba15d15d39c9d04a98504b8bb39c8d6345a56d2fa09d73430a7392a2355d3043cc24c5b93a2fa574e70c68b73a4ad04795b28659d8f0e73bcbd4e4b95645bc778494dfaae59d8d16d58c16ab6ad2172089304bd87396ab6aba4e40b55b4c8aae4e45b5496042ae39c674b49de4e873855cf35bc55cef3045bc5bcad13a18a578b996f3bc1de7397a9cab2618c083043495733eba8baa725a4911472d258c2f557292c0811a62a72ac8ad9631755045a54713955cb905c9472d55d23c5a459d5d2c652457559097152ab85cd592c615a2f5574e4af39c6042b57516718167c51d6f5740ab63cbbab25bc63d5b2ae2deaea7274a2628e12e7998d2fa34a0c559c28e5eaae18a79851d5713a7c8b896b28e77952ba8152b68b6b022f4e70e96345257d2d41e611a2f4ef5a41ceac873a8654c5dc9f9e616f54cef63427e798a99473bd6d1475f4c14c42ee4789f90a14717d5249f97a1495f4ad14731254cbbada5484785e9492a6549592742eecf93f17d2daa38548b59475b4be823cb504793f2d47116b0b696aa39225eaea2dea98ab8be85aaeaa49532b24eb0217d55cbb85cab254c604ba825d85674bea8e17924ab58a3b0a5f56f15716b4fcb55a42de5e55b2ce05e9de21cdf9676045d58b1115dd530bcaeeab85dc6e8bd2bc6744e9755bd594e4f5))
(br 119
(k 8 14 0x1f2a78494a193a3169c839c97565690bcb023e473a4a4e439d43091302abad256c57cb7b02634be97955c15a275572be7395b564c30aeafa55c13a5acc1564ba97213f57430c1925e4c355c30d4f3056d0af9f216b2f492b025f479afa54d8b06355362d6b0b95645ad47274b6ad22725b4a93d451cce82de4eb3a6a83e49f8cb2757509faea568b5982a29310302c29733169f8a78adaae54caf92e0f531eb589731208b354a7aae2de4fc2e54f15d314f309718b4fd2514f28e65ad24e84b869d3f157196988ab9f2ba8aeab65487c874a8e16b3a4674b59e650d3f5151d)
(br 115
(br 159
(k 8 14 0x5a8c16346f45a4a0b1a5b49128a0d5222488bd5d4634bbab2286b69822aec08548b55d4314f30c4b0218d3055908d5141dd7524415aab85b9aa3cc55cc55a51d1591255d4565431814442ae445751e65b4a90f3286a282ee50c9d354176a195a2ae5a84985f15a79ad27a8a188d1762d43a42d4f32ae16688b021aa0bd1ac689312dc6351102159b2eed2a8618a2b4f35a4514a92bc55c2dd5914f3cc18aab92516e15e748629e68e9455745d4ae8b715d2ce2b25b975444316b4a4a2ea262b496d14531ab38615753025b5591672eeae9e60c15b416a30260b1a6956916d0b50b5342acb1653d5d0bb15213aaeaeaab85a83045689d17ac6ab218d565451455b42756950cb9)
(br 167
(k 8 14 0xd1296574474a59822ba5483055d2d213a7c9316044c40e25c4bb8c24c581179262a5b1a5b4c10d52fa8e8ad179274474c152cb68704b518915ac696d6056916d2a45a4448898624b4b168e8274bc92a5c9822f234a6acd1aee23a23abe8e9302cdab6aeaae18d2965b435e7c94b5f4429a51a11af2d4684cd865b46a598509718b52d8d0890b719b23c976949d5a45c42da5c97160430a5f54b5a4c118b09d30c2b64398219b56c13acd92e5c8af575250928b50afa4a2e49769414b5c425d592d2c696d3043043058f2f22e2bb82a4c15f4b6969515430aeb1a0b3b1217ac7ad2c28769855f424a5e95d15a3665ec6cd670b49632ce5cb1e61cd3b0a26a2a463cbd2ba2bac2aee4b8b49452f213ac28cdaba30a3a48956c56c638a90c78c6a6a4e89a95a26abe85695211e2b4bd0ac98531245aba8985389a8d3b0230abe8a92ae568ed0a92345e986608b48f517d1255a45a5852745f4bd3e539)
(k 9 16 0x14b5a45dcb695d2247c85dd312a5752f25f4ac8beb021766056905dd8d2bc44d7d0af5653918116a2bc8eabad784c5a513130416a988888c12a64fb0215eae8b694b1792e25f43b55b2da5a8549a55d4274ba84597930444c8eab6ae91ecf82f5390305796345657d2ea5a42a56d2e452c6098d14b5d4b68bea72898d28b4b3a0c15a58b2f25d43056d4758f047a8a50c52cac82fab498d52cac96a1f29c9450b3575bf0f30bb8564874e4f528a28a565130f32bdaf27c2a6548c115913154d8117515ea28bbaba0b92a66082755d52c2e2a59532da2faac95d604604ae9415d41d2c08ae8a93cd4523d9f1691812da30252d8d05e952ba8aca725c82b57515e4e54514b1415d4a28659a728ac0872c559b332c5b9870c2ab215aa298d73c3e45995e9c8de8aca726055744d8f59c5dc5dd8128a286ba8be94362cae8ba87a95d55c5b4910aeaea304196ba82a5752baaba2647b3e2d21a15b4605590bcaaeb4a3a16955c167604a59572d455ca95d5130598f95d54563c3a4928f322211d3e452d315d411e4b8ba90a2ae4454b5a4444a90b4aeaa284b8d7966ae95ea3813a2d57d2da88830c5aa969286096d55c2b244c494c316d474c163435e59ca1aee2eea58f916d2fa52d310e9356444a98b96042868e82f88f1ab2da7a82dcb944ccb06d0c53b498a225488998115b5649d5d444c6185b844c9d32c475a70c2a26474c125c54c60b5e22232c748b69123057716323a3368985a95e59aba2ae494ad95d0478cb3d4366bca3a0b3675590beaaebb93a2fa2e455caea264746198216a495911911592da5aa86b48574b90bb9722bc674b32b6186574c156456c56d812c617ab483b58d26a6b4ceaee3e4f54e55f)))
(k 9 16 0xe90bd08f475250af90e0a34c4bf444a18888af88eb1e438c097528a4896e2ba5bc748b7aea1eab5843843aae19616b21d110b35d44c460aae768ab9b65f8888cb0dd3a42d4aeaae5785f88f31e2e42fc910dd2bcb744c2e4578658bb86ea8a5786097230a182b6a625f9e607a9311827982ba74aee0d2a62b48d98a92ceae97d1b3635a7342172d1874b36609e6ab832d771ea18955cf3177375390374b75dce31f663a9e21636c1314457728e2ba1311724e89125c54aae1594442d65caaeb383a95d16a59ca28a92bc63c8ea4a798e305ca8e057aae13eb3a62564a784c4b3a22bb8c085dd5d16d605574745bca29811812d45485a8a92cebb9ea7983d4628af1f623aae86052553c9d0f35143cc624b93043ec929526d8167514d53d45b4674ab9815642d455cad52418a57aba0acb0255c872ba5dd673cd0b1c66385d4ae9493a41d257aae1753a4b90608a921c2ea88aee2ae8e848a9e0be574548b494f28a564b695d6048897215a15753cac93a29e5b4b399d5145dc6eaba3022b4b52bcf32dd3f)))))
(br 131
(br 162
(k 9 16 0x11eac87a8f9382b2ade2deb18b509a85dd592ca378bb9912e6778b18932fcc355c12674b1e3361996757719d63c1d25c8ef13530c578595bd31a4d4f52b41527a8b38ef1533d58d077982ce91a09d152ab9632debe8409770b297d22cf30a736c54c29d8f2ee5bcef335790be93a2545bc2fab7aca1de738ad9731732f6186bbb3a62cbc84eafaab982061aae7496a2e63366856f2fa09d3a4beaee6e830d6f16f3bc3cc5f4cf1b6ab99a18615e15e5ed9b3cc3a467aee39d6757459cb185e4b19d2c78594b91ad3d56f16309d152b79baa084d84f4b53a45c8cd0a99ea0b7705650f54d4be89aaee2cac7ade0f516342c7496e66c498bb9560953a46e98609e96a74b1e1d25bca185c8dd59c669e62ca5e4b92d22344e97d27a4095d1f22a4e72bc0b526c5b8c315e7486d84e9866e86396719a15ebe9e65f8be8574b918f334a70bcb6645810a7495a2c4aea8209d36c9a84e92a24c2755d17726a5946fd532b42b57d0c1234091594db334c33bd87)
(k 9 17 0x37ab29850b54f430d7d0b5574e90bcb0233c57c594be93217557d7913d2d40915d4bd504b90af8b52e55d39c18ec09ba06e82bd233bcc30a75e45aaee6682f42f55739c39d850ad11a1ce3a45f49a89ab1a5684d9852742ae77846ade4a98209a93aab8ad2fa628b79ba33662cc8a4a5f56f2f639cbb96716f2f62ae5ecb7b46af97a618b78f31572f67395e1e639c748dd09eb4a1ced083cd8b634635671a55cc59c9fb0a5c87486e822d113045eb1661430455cc517ace863ace61aba0a762c1e43bc9130c0c355cef077b16aea4a66ab215d2c6564e918f56c1d2618db55c19eb38ae94135eb198718715b504505632b2c7820423cbe84796a17a4584794ec7b0e2fa2f5791595755739c57455c2448d30c2caab9f2b7a262d255c2eea195f3bc146c585198ab78ab89d19a4785b9b32be5dcb517717754c0a330cb1aa631abbade0cd2d4bd8bbb1aaf824d671632ee3356f2bead86ccaf854aeec68332b18c6b16a99773342a59d55d790bcabe2beb18c0a7e0d9af6af8c4aa6b382f2afb022f26356555c19ea993f19d2caafb161852e466ab29282ca1de61b02ad9770326c0ace17abcaca0c0932578b5624c58675653365e44f49ab02bbaae18631c4f43158b0bab025683e5812f41126199a778c29815dd5316513d2cab7ac618666c30ccd16e2f22eac88b4b3a2ce6eb0227a6456318d0bd5a4b2b16afb0e0c3aa6c58b2abe0815d4624c898b2f25e8dd58c2442dd695dc62d85504f5))
(br 119
(k 9 17 0x17ab58c589fb0aae96b5bc88862d6f2f45ece72b60e21252d65eaae6792334e0ad1d45e8b7afabb8738b4aae12219eab8c72f55f30c24a4b86756f19d57c2e4aeaee9195e0ed19d635772d25e45dc2d2bb8a329d8b05e99e30433d8f55c30c769870bd4958133469c2e4488575690b2a865ad231f22bac283f8ac8ac92291b4e53ade18b2e63166143345cb1a69d6b29cbd8e74fc604634b919a2ba286bd8fe2d6488ae9811722b4674cd5a5770c5b1a182bc97d0bd2c26442deac8628b117ab4b3a1433058d05a59d62cc698f33418b2b4c10e92757d030d81304304cd5e52513f0c35e4ad9773b46f42d666830cc15658b2c256c5cabaaba761652d2b78d395f15f61c3146395f56d810d38c75bd590a58cead2b7848d5f2d2c3b1618157cb293b16b5653f09e99d60419a67b1656431a1122d64897a2b466a4ab4867af2ab85e86a8cf17ab584caf230c2f4549da5d40995e55b0a71863b457d7963450d7b0cd17ab4a46bb9ea09f2f4304c50c505393a1225e8c555cc315718a2b42d6ab8c52f4af1873d462c2d2c5aba668564abafa1a35f43d58d5a466a8613a564ae9d2a7945)
(br 115
(br 159
(k 8 14 0xc68489255ec5ed8518559c66d5d53c614ae82f55d15d2d5595dc3a4ac8a798a2d58105babab185a8a0aea614ac85a8b3ab2ae8b1b0230a302615ad15963456c615591a130a15e36641b1a3665bad28681676cd0d624685775754f2e405bacaeb9852f4568c55a45a5a11b631a769221b63b46918126c5741252dca0966c68244b32ce5e8ae8c6b428697218d53caeab29d8ba98d15b18d59d651da17330eb29854ec614b2a82282b18b4a9e28659d770ed564f5)
(br 167
(k 9 15 0xb3857d7b1855dc5cac218943461c2f48695ec2ad20568b543438cbd1853d5692c2c6856cb4972ae831a694af5a4684c89721572d25e8ed6f57d1810bd1022fa548579a52fa86aee3122b22e42bd0d5dd5d1530f510d2e492ab66383155b1bd2b456c9d1c6c285883c8c71025c8ad17d0796145655d31410aad857a165ead235a5dcc9ace58cbdb0a624614315a56046442f58530217ab08c2acec68628ed17abe83262dd85434172868bd634bead2488bc97d2ba5a54525c7345e9850932b630a56cae9b62a4b908d1960d616a479722d23a436d6710b5f4ad0b92642b41ac4793a538c28aea6a09d2e57d31513049847ab65c8bd09a93a11ead8932b453986608b08ab85eb1a2d58105796a31416ec298d2f5690913020e32f462ad2be84ea8a7c8608be841b1a2d8970bb95f6345a56309764c9105cb1e5dc5f5932d4322b199351418a20c670418cec99435ec0a908520cb90bd1524d820c9f12e26c4085c9a11024795a13616a5c891315930b1b4e59caf97752c3cd7b31c17d2b57b0ae8b39594357b3ccd596317b50c2b23146245ecbeab2868beaf259db315966c5f45596916a5158f1352fabbb26578c6815a7482e5b32b286b1a514af08683c9d257afa1aa15a5e8c120c6941af31caf08116a08f6f4a91825cafa6282e5892ee1cd2e457b2666d5d55ccf)
(k 8 13 0x264644265a323c61c6094e28abca2617923c5a9252e42d42f65f5252ba5e53b1363025142f58f16a2b2aea264f84ecbd0f517abb8a28928996bc97046ac27c95e0b52bcae8929793d43d4c30c30ed3d57717911e30d630b90a92b4aea8a678c682f5651635f55728a28a58cacad22babb861d3b11315d16955d3b1635dcaf0adaf23b43429d95b494f50bda4aac85f5790af575456bc61c58c5a54b2b631a5f55744c2e5591b515b67456a8ac784785e9412e4ae8928b53262bd2512529c574b52e42d4568bd30d591572b258cbb9ea32616a5746191e11ea0a2615a33aaea8a67ace17d2e63125f5793225c8bc8c36045a45c8674af2cc17a9295d33c5d55b1820bd2e4628cf19d304c35642443b45f4b95dcb99672c224ad79225dc5c9823e4ad8b185baf661d694ec4ecc08c08adb0e564b19663022c6bc95933c59459d8d1355e57704897ab48f93d55f)))
(br 159
(k 9 13 0x16b0af2dc31a2eebaabe5ac17a2a4b71672d5653d42ee594f50b72765e85baba5c87a86a86aaba2d4af1a52e55915908f604ab9692ee6686a89eaca2ca668b78255655acaf05f82bcb533ccd5dc434314af1774346296a3b49299ac0866886b4a34a2ee61d6930216ec4aae0b4b1e928c09590b719ec7b1a2eeae95ea7859d6b0ed5642b2d996e2b2314c715e2d2a786fd675dcf50564f51575ece9ace5ccc397e30e16e74d672bc93051aba2bab48438b76242fc57af6b782fcb516555c34a5fad2ada7679815e6dac619b0ad16ab395eac85bd6718d30eb58b38c68b55ada718723c2445c9469d9f613d2ba6a8c998a2ee5646042b557074922604b7634aea9e2ae3a56315917759416a748e3604316564b2ad6ab85b98117a1e62b274aaea797214e071b16c6a9e2dc19e53aee2ea2fc629e66682b2c2946187614f307494116a172c3b0a5b8ac85a96e23c29e5b97719a16ec39c6c68669595753b18705dcb3644c2829d8d62d6b18550462d4f16b30a53c2d6ac8c2a9e5058b1416742b662d6b2ccb73d50b)
(k 9 16 0xc31da0951da495813160953cd793d421a38cb998b5ac5f5250578cd62cb9866b3aaeab258ca283d4618a74f4a711e2dcb795f6348685a87c90d29ccd2fa0f50954f4868cd2fac58c517d3a57314556c3d4718a70cd4343d48f1d2c88468bb99a30c33563066aca2f4ce83c82d58b2ee40b1a7aaf21720af23456ab233423c27c4786f26a674c6b165e4f549430c3a54519aaea160b3926ab830cf515b2dcb58ab84b9ea6da2616e718bc97d0cd17b17762daf6341b35a58d179624beb261892e4beb4a1a51262145ecbb95e868bb99ac08434b905ab1aab85a4c98c6aae869452bc159434af172be8be99ac78669ea2ce3a416e5a8409721355dcacb1a5149aace568c51ba2ee669ea0872d659c5b8af38c16ac297931a7a97a0c9ace74859caf3758f44c434749632ee18a312634b91792b25148d02bcb93cc7199a1862b26287199aae86681dc57b1a514e92b5570ab8c69d2468798e333426aab95ac08538ad1d2428c293517902d5575642dd792b58d0a2902668c53d405c96ec082dcb912214666aae718c29793d4bd42ccf05b97205ba1a2b4a282165b95ac799e5793b3ed4f))))))))))))))))
(vacT 276)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro c e0 e1 e2 e3 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2, e3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
