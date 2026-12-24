import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks and its soundness proof are adapted
from the merged `Green14.W_3_15` certificates by Michael Siebert, from 218 cells and 15 blue terms
to 279 cells and 17 blue terms. Helper names are shortened to fit the file size limit.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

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
theorem closed0 : ClosedP 2 [(1, true), (0, false), (123, false)] (rootT 2) :=
(pb 1
(up (k 0 0 0x0))
(brp 1
(brp 0
(vacF 0)
(brp 123
(vacF 123)
(up (br 135
(br 119
(br 117
(br 91
(k 8 14 0xc50bd18a484ba96914f5149d0c513a5785e90a2a455c5145153d07d5744f424d5d214574bd2a426442a420c24f4c109313e53c9d8e615b27c27d4f24d831491251364d4b08f6918a78a4aba29232c730a28aeb9aee09d926ae94f2c457ca78aea762c2276b49756144ed5730c9d3242ba7484e95d314428a904798609b4441eca1274429821835044e85197615cbd36c30c30d3d0650cb10a5c8a9574444ab8cb27415d2c44c9861965491a13a24c4297a35613b30c91ade56cc18a72fc234c139428cc184dc48c9b1f41f4935742ee06b26cbcac23087d272a78b98498674ec24d831463164e42da465386588f15f24cc3028cb990a9f95928231629d4f13f60c60c93494cd)
(br 171
(k 8 14 0x17309f0cb38c33629c9f34d5d0d313e38d870539623145d86297a24a668788a919a274c904c89d2ec3245e9a609d32434c992fc2ecc104e8fa61c6099a1c61826994e4faa6192334394670628cd19d391b33466585e49379c7189cb56338c90a9192334728c10e5182515796e426a322acbda4e85d8e34dd530d191e1ac32c570c915e5d8648cd38c304e55dcc30578cd0e532c932a62a624ca7037aba53c2ba499321821972f637962539a63463464e8d1b72372a98d198232e338d1a6e61a761460e93249f13619c64caf0bb13a09b2a4d305e92628c671532fc4e4af0bb27c9908f0c9b4e1822fda359424ccb93e0c524c5fcc39760bb6c58b2daa9a4a17e2bd4f1ab0c3b564f9730dc976c589b83593e08f24c2e49f15d9b0574ec27c2b85d85723c23d370b992665c6769c26419a4fa0e3055f30cdb)
(k 9 14 0x1813a4db153494bd09f24a2c4579922a65f8cd1251326085751130c4ec276bc90a0a115f24ccd17a2fa608234c508f334d34e41422ea5eaa630454cc54942a60b7b4e9d9ca61854cc11522745c9a68894e11e2e60675cc9369c2de23da31a75cca3050a721266da7223d250c328ccd5d428c5d9d206d9d2aeb0e39430cc154c34e6d821c928af36c49946c782de60ac264d3b4dc3043a53b1462bc2646685f8af32412a468a913a72a2228c509860c930c57a4a18615e9298a0b134c629d205791130d7d04e986335b109d14231499304875dc0992c45bc4997a698698c118a5386982f25e8c534c9317632d5f03d95d3342a4930bb0932bcc94ec5242a6668c157c29254d5d3249f057aba5bc5eccb13a5bc27cbb15e648b916f30462aee0c522c2646597527432cc157c57c20cbd2e612613a6288f54cd30c927617554ca294a3665cc5bd53564cd30c5bc909390911422a41f49d0af95b2a65e9361521924e8cd27d5d1392ba56460d3f4943142845482458b4e4bd50435624d871ab32e2ec49847b46af8d589f2be6fccbae610e31457ca109d3042848f5bcc336d07)))
(br 152
(br 96
(k 8 14 0x4f439c5baae5145dc4dab61751cea58c98669a6ab8aba8abc82bebd8acb4e5953f0c756c0e52ac6dacaa286d81bc53a7669aaeb58605650a76f429d691652b25c410ebb8c096531c6dad61a6132294db55d8d145222d683c421c53adeb59115f431aab8b58d31465399aa78468cd19641c335750c389157cbd8afade9e814eb7ad6ac85956930244418eb5865d6b29c65adea7865d751ce222bba962f2274515651715d40bb5acd306726c4a8b7394738b799646b1a3025e45959d0db3362d29d8d3ad6c68a5aea5e8ac82758d53c3256507b11a5ec3aaf2296ba99a16909b595b104dad2192c0b469e8324b5b2e2e2bcadaab9862f62eaaf95b0e752c6254f20e5ad33)
(k 9 16 0x64d570c341c17a889a617a324cb0c2a9630ad689f861a96ce8324c34f4d5088ada1c62ae83857d0734c518b70d332cbd11117d5ac5b861a0e64952b48a7861aea0ba8b59792bcc318d53d570a092653cc70a4aea5b9960498a72c44fc1f4bd24414eabadab4857c439775ac9994b1861872e25c85e97128458a82ba9aa13f56433a6189f55c30c61c30d6b5d45d5335250733410a658638b2a0e55c31c2ca61a0e55d6b18f2ea2ca8396e668bb86596b55cc9030d3d13abf8bfada2daba8bbaae2da3264ead61832dcbb90b18617732ca79655accd35424431c5ad5b14953cab93a74a8a0c355c1c6ab95e15e2826685e89d30d7515915961415e2be53a7a2b233aaf98f29ec2861aaeb482f430d9955d6d14f2da14e4e95762427ece8deada55ca2ad6332296504bd0ab29c2f4a30bd15752cc315f2b2275855d4d50cb14907d17455c30d6b2be27d753340b6ad655979266ac84f55730ca28508a757cd541c09189321d6b2ac4f8bf17610e314a30cb1762be192b598e29e4e93617d324a505d54928ab59592be53caf3a4f104e96224657cbd1231566981845486199a64cb755c2b655c4e96214a2acc704ea92564ab8ab9592eea598615f31c244a58a930cbd444156296578a72f428c559451864f49d14515928a234514ab95929c5dc5d0b728a3eb3a2b252d8535a67461ad2296ba8558a31f4bd1692be564b2861b122ee61d574f4910a59752f49e9623263269e8aba965c82441a6af92630d750538fab28b1334d50b592614f282528a90ab3557714129e24c9996e05e8de5488d0b58e214a5493a1525c8b730c2dc5e85b94a14a498529566385e830d572a4e732ce5))
(br 157
(br 105
(k 8 13 0x33e5bcc599318218a3153f44447843923354354479f21592be47982b583e4565234e44fd1116b305971590c948c30c565113043049fac219323c66cac8b148c9f8669f224d3969ca70af1360fe304b59561363782445c86f1824c8304b92ac8f0b90af156c98b7ad63541fcc116f23c6dccf8604b915647ab643aee05cab6514e91aa18d2d2b08c330430423d7715965c26d5b0574c564d3f4e4e709b1762a43a46296233453c47847ad626c244378c329c302b685398633419c9b5e46644a9d26085942f5892ee478479aa0de608c096131457456d6b1da7484c847982b6a7e13234413a5c94e2daa785e93d2da3a4910b928a1722a56d5e424ccd0930911aa4789c9322d6608b78c15e4c33e557)
(br 97
(k 9 14 0x32c8383d9ce3e40fa314d58a741c24d39334314e71aacc8ce16b2be839691570d515f22c49a0ecc9e21ce41cbb0ab95d41c1e2152ab8ab8b75bdab1cf16e399b609341ccb057cdb2ae839762ae1452b4ab95d41c2dd732d2564bea0e173574afa463e53912314a3e46ad07584cd0f103988b2f683aba5140bf55cbb9e2b49aa4e8ab8932d6abaae6a8cb2ee2ae5b868a222aeb5ad2222528d58bb2d670ccb84dccbaba5657b2fe1771aa0d66699774c3869a9ceaba0e2c25ac22c539691268387c9074e57305496e5741eca70a74e429d0748caf0b708b2f2ab8e705b96b74cbdaee11155d530b4a221615dc585692dc32cb4aae5285b82dd6f16f0735dd5d445233945ec66c584b6af65ad570bb2722aebdaee15329ed582dd4f5ec6ac5f4b6af6ab89b95722c2dc738af14e5db1611a2a4254c09763c439d3909b14e66af208d2dc11a5b8872542742746929d6f14513928a458bb93954c10d5719b16232d6f09c866aca22d572be14ea9976478ac8a9ac25ad1f0b7aca0bb5ad5905eca7ab2c69811655e49a87c9775b55706f54f18155d792b23353915716f19ab2822d576043353915732d45284c1)
(k 9 15 0xbf16e39414e5788f82d88529cb73341aa2a4728cd2949f8529824196e0b0b06418c185858322c732bc2ae688cd26c0f9354a70ae99a0a764c7b2dc931370c119a5b85b92616e5397e858a9883aba30457427e838ad0768f6609061021824196e0f61da60aa666857969083aba56d832a67381ed3f08393f2dc88b0616e23cc12a66880faab99a41c1da27ea099a5b9265d80af41c5b8a764cd51ca05383595e6a82bcbb1522c2608528c116e729a2c99062c21ca14a5b87885e4af57507344294788a90a28f13a4af32424c398b71e21ce2dc1e239a0e24caf3542ec5794f14a60b061923262de2a4b73443042bc5b84eababb9aa0c11165bb2e2d215eaea0e2de354a748cab0b71230b92a45293a15a1364e99a2ae60c3e5732465784182ba3eb122bc932a65d8578839060e62ecb712608f0bb41c9310e20e21cab1971ce578b296e19a2ac5b8274c1a0e2dc5b452aae5d906c98c199748c2dc2dd0732eb9a7e1652da9f94516954c2dd6f09b55c11f26c832462f2a99321061065b95353c1fc478e713920c919da609b614a13607b574a799a19a52866a464e828a5757760c17757466b0683845a4655caf022d5b14129422caea465b8e72ae728838e7304cb)))
(br 162
(br 82
(k 7 11 0x52c3455b0a318eb586585ac5399a3b4a1304186388389750e513abb99616e1da6d90a23e10a47c2ee8f9a25b86685b9a2ce94616e1f26d8a7a166056b16b684ac8b5ae2478af18147c508cb5dcc30618bea9982ab85d4db15a30c13e30d570db284c118e061a924785acaf62cce9a21a2284cb41c274274cb16b29e5785057739453cc10af16b3c42dd3309d2a67694136ce9)
(br 131
(k 8 13 0x2ac6089108f2a45749d34c34cbb39c1da55d8f36c34d6b04795734c6381d24e8a934c930c136d5318f2ae0c71a6b2ad6578639530508bf3b4609b616213a5c8c134c9b04e93e1823165c88f15a26c28ccb060aa6509b61362bcb73345745dca48bb996b78668af182176698cb0a91622e45dcc10cb274e71aa36d570a91772de6582bc659a23354906694234c498cb69c32d5702ee57976688d50bab6e61c6956f335655ac1825cc2e6bcb0e19a508e729c998ab835b0e39c3b46d942d58508dcaae5b56f0d31873549354cc3)
(k 9 16 0x2c4e90518ce6680fa3399a18e7495a08f95a498a307d2c4d50e70e55dc395570bb8fa177394ad0e52742ed6d5d431c5accb0cb146ab9362ae27c438c70ed1ca1465b8ab8cb275773343065b8bf98339cbb8ce96d0c9aee1772bd9d196177675735ac674cb8c5b065dc73afe6a87385ccbb99a4e9750e70cd14630c65aee27a2b4d52bd395a47b0b89da2bc2bd3318331e99ab259436d4b2de1a2bb876aa62a65dcc315b5b5750cd1b626c54c3356521c26cab17330c53c11a5586bd8732e5dcc31b6b295e32d6b0a79332a67389b2ca0db26ca10e729e5dccb0ed0a129ccd16b29e17331e5ad5929e9995e1975ac39d772e62ee508bb99661a7216b0db54c9b06d93629c2ea5e4b6aa676b16136bb836ca309b34d4f06d9773b43b4b72d616e36cd114e66842d6b09f5ccaf0910430e72458b09115e39d8b346bb846ada479790bbbc68f8b58274d55dc684cd196508ce97d09f34e5958b17708b2dc5f4bb8bb39c5bd535e459423ad615e26d3d6bcc355cc10b295e17516518b5fcb760c30638d7f07d2e4e70aeafe2dd7705b4af2eeb29735acd510b014ec988b42caf16e6a82bcd539c1765baee10b3165b85b8d11dabb94614f2dc858e7305571591831ceae8bbae61ceba8858db55c216192bb8bfb06ae8bfa8215d60cb8a9e578156c39572bc63ad60d339c588c99563240f6ae94f2dc9b3a53f04e9d2064c9d2ae699d21ce36cc12e455cd1055cb92343e99627a5b4d5055cb59d26d827cbb84596eab94b35422ca7933304354214c13441523e84685b8faab9965782741b64eaae608b285baee52ca996b354c31651655d45dc3546194eb581f58715314e4785acaf5dc56ca796e9c85b96b32c30c29c6186196e16e122618d128d8b0d116e53c2a44e986bc85b8489864782dca30b736c658c31f557334f9)))
(br 167
(k 9 15 0x4e4354f10a5246668ae9211573347c9392bc05ea72c2ab235a2723b4b5b0ac08a58a5b7ab286056b3264e4abb1a26631d6d30449435466aba2ae908929e22b69c84cd81242334ab8c28e72ae30ac08cd2daac8618ab8c333565305d309d1572946a986444be98105b9b655ca10bd5942e4e73042dc2945b98606196e52aae0e72e4d50e7222594c13943545c9a61ab15d494bd1610a13056515d52429442d3f1f2186284b2982ab99a31a3c49c8568b299a6095d0d11ca13a48cd509d0951aaae8da24a3544dd7104294a48d873343449c84285390621cb299a608d6121594b485a4b299a3c5250e51e2be8355694e45c461d23123136bb8e08725c155d695747d2bd8b1210e7139284ab9821ce55c9d1a630272852ce51234842223e8ab93ab4828cbd1612d656835afa5b4c116b2ae7883e8998c994660a7257854d612225acaba722bcbea72609612fe5ac6cd575a4274584b794b3022d655982bb857511196585230ab982296909f2618568ab830db32ee55caf2b63d8c085faae32c5697d14215ab296d30455c6a86595a2c255cc13e4cd5e43e414b3b5810c14846153913f574b901ceb4a964e8be86a8da9c8919e215632cb69821ce48c2449196e32d5d2bc2da3c4c10cb60432d2113a528928c094a2b4494b0830caf55c4e96e24624a5299630217d2e251aae2aeb6965304cd3144fc7282ace72fa32c34d5730418e9f8e55742b2998bf8bfa663060c542d5d28c6996b4fc39c66cb28c136cb5b261a6182182c1946bb84e469b1a7c95e157196c69852fa17a634be9e216e55ce5294e9)
(br 172
(br 97
(k 9 17 0xaf865db352c39c66d3d55c1aaab89297352cbaaee2eea996b15f32e99839cbd18b35466a722d219644455c5ad115dce51e215a0c95a525334a50668e52b488828caf1a734ca70f10a74e5970bcaea15e285250b7aba2de72a225ac23c1b45689d19a50a72638b79392dd230af0d15dc4dd8b15339c4e49b8cda7a5b462d5355c5b4b7aee66d576053d0ceaae9c8d9a6e2ae2ae4e53d57c2eeabaa616f4dcabad62c232ec2a962be5bcb58af1ce32d3314b2ae2222f4334af4e45bcab85d95e9b9331cec591e2ae1760d65bc5da961752f5391751734dccd4942e622c66a725ec55cbb2a61b69aad613727cd397b19626eb58b998b30a9ca66508ab8ab8e752d1f06bd7715319c438dd98e2f66f42ad7739d4b14b4d42aeb289f2e619755cc0b4e9baf2608ba86993717526e5dad6302af819a57aee57d7b1370bd39c5855f1b333abbaae066a92abaa63322ba4e93717326eba8bc9a62ee609535bc2bc5e8d31571766085bd571735749d0ae82ecbd5d4609a278a6a1921a61a6cd869953274bdaba16f604c10bd9aa78a7a0af19a9b97b191196b78c0aa699815a25499b3a608b90af9532de4797a17a5082be5bcbd34d8b19d18213a15e348c103eb3aba9421821a41f4bd244cd4e507)
(k 9 17 0x6a9a2296568ae83ea72344bd1733242ae3e88f4f42be9ca661aa484222df9ca2be5eaae3444384e4ab21663838cd55dd6b015cd516b57d0b1ce5384889911134474831d9309113ade83e92638cd5093324264d357457418eae9d299a7e2babba72638992ac7d31d3f0c752cd517a07d196495773241ca639211e2688648929a24383549d2421a2574e50d54e4b7043a7e36eaf94e918345572e627e39d832460aea6e68aee1ce998698699233444dcd55ad0716b1d21967286fcb59ca15a789a24949994a1072c29f8ab89baea928abaf21062ee51847cc748d4b047a7a5380d15dd234fc9bad60db52c65a6612a2664686d95a2665e8479330d64c85ead629d39036a662f439cad2ecc106997a18e7689f89f98e1aa39cbb87498b41cd311148d5d1332ba2bac5ad20e931c2fa5acc2a726d88393932c4cc1ce83888a46ae9a60e91844fc62c39ce934c65a722958d0e697a1076a4bcaba083a669cb0aba89c95d5a49d18d2da2b452c4e4a58d33555d0a59aa2b49114b2752113729626a5b56b0d529c15327c9c9b6768ab8a99765a4ba93d0ed1536354b344284a58bb1854e42b4af13932d333045e452cbb99655c63455d5d27a6a8659823024ccae9d2729721b61b6568919960c74fc4fca33545945e8934e42945189f96e13e2dc52aea08d52452996030891584b70b713e6595a27e55c5b85e8af4dcc13445d45d436c4fa0e2dc29231d0716e16e9cb3a1962bc284c716e6a8faae85850710713e146bbaea17a2445ba7216b28c4e49b93e13ea98a1304ed057b5e122c58cc8bd67426cbb8c728448c48d7752c33abb8c72942f455c43a96608638518bb41c5785d4a55dc2ec42c5d90628c569829ba4a15e31c4e55b16e2de2dcc5ad215e9f82bc5ad8d4dcc115341d330838b752441d3915f15f524b7a462162f660c4996e31a5855f05e96ec5a7e16b15a9f9792a64ccc129ccd))
(k 9 16 0x4956108faca5ccd15849296e0bfa4692892857975196b2986a58918c31610af4953f2d6ae8aeab627e0ed72cb70a530d5709296e58461a6e107574abaa62ea354ca97d0c38af0479f2b58c1142ab8b712352cc30b996e48c2dc594b9a465889193e5f455cc35746cc21d6b31e0b121c2c4c748c316a596b30c1769f8c12dd250698c316eab9da9c85d45cc57523584584c32dc2fc28cb705b946578bb02bd611535d46b0aeb3a142ba8abb665d8bdade618479a6838be8ab9a232aba85e4c35ac48c5ccb7186ae996a48698295251a64f84f9aa14a658b289296160cb716b0cb294c350441c2942945dccb5d467457d252c25dc2bebb996b48c3ab6a09570c70a555c5845d4f92465b8b592316f54c6993316b70436c26d531535dd7941d490a30bb60c29c1925785397a928639aa0a728cb748c644a096516e05c91eaf9aa60c9315f15f10e15e2b4d561c595a70b297a8385798b2dcdb0ae9462be538688a7584354ad0b730438c14653926aba169f883841d753c42eeb798218241c73a6605e8af57491041c912f465ad206997a2ba738cb41ca915f09341c32d6b2a62d6bb8a53c5410af9e29e85e8c10f103c49f1968598220e64a6aab8584ab85dd9d2c22b5073345ac3b45e8cd192838668bd18a48aba19655c1f4bc8cd0cd2a45acad07d11e64a0e90815abc97505e9a22a45d4ad11a3242f4568c911a668a5675073c54930d6d)))))))
(br 117
(br 115
(br 98
(br 96
(k 6 11 0x9306d2d44c9251390b32da928b69321e24fcb5234067a4aab8da19ea5afa0f10b722d6d53c22cdd092a9624ab494f2742cc53b0258d5308b55c16a584b314e132baa7e27e16d55d352a4a78b0a9616a29c4c8a94e4ed)
(br 101
(k 8 13 0x14b27615f2b645aba0c322c102ae9a6ab8a095d58c24c302ad81a5976548b0fa2ba2a98f0aa5e50d07d5f4bcaae2aeb295b29ede8dd1e42b65e50d5d539022d5d4ec2eaa4ac653ca5a421262cc53824caeb121e4a90baa822eaa48af8baac6ae94f22cf115708b58c9c840aea1724d4584204b94e423d630a58f2c0a1a1323c42c6a4aea0710f21f465c8b6045d4f155d6d05d0e61322048f06f22c102ba82e9163eaba09ab02ab94b2725748d2d41cc908a79415a416647a962d2504a91752ae58c655693c4154548810a705d11e458408a71523f8d21322047d0b711e2a4b95749d)
(k 9 16 0x594af1812962bcb51811e213a5f54b30c0c355c1b54f5f42e4b555c5a54f1695dc306beabe0d364c2d5ab306b08a98bcabeba85a82d58134cbaab68682cc1f4812bcba84096a1022c48b1772fe56ca90810d22d4468bb95269aba12217529c8115b1532ee409662e45f4af95b177574a93b53905c94f60453d6917d3022d24ea9629e102ab95b3c426a605570b35dcad95308b15e34d4f5741e4458b514236c29c6ccaf20456cb34e52518113f0811262fe9f9532444fc9d5740fa604a90aa1952a57d0ca952ae8cb8868f2ba876876b0221aca86950d584675650d0aae53d7d1b319932ad097f57491175126584ae85d4b31a95755b11a2ea7687c8ed5f4b54e49916117653c1662ee4ea7e29e1732cd3f1a758d6104a93a13a40aaeae84984882c4931635848107d22d5d15727e5747307d1622545089f88b2c64889911a0c60e6458e2c096a076a7e58c9d89d07313aa7ac2276aea420fa13216a23c3f8af204458aa08b30c53c9315b2ba898a708d2cc910b0b0a33ab48b0846ad2ca816646ad2c08c28b55e4b28c7979166be85e55b5d4794e4b703b4b52ba2ba1e2d5b0217b5743c5750ccada2a60d6cdaba19521c49843aa6c096aaba6a0ad96a0b568d5f5b42d41265ab02b083c5255a460c598c18d3b46498c1b36346af8c1ae62beb181bd832d55d0b5091575654fc13a5386f4bd93a2bccb8be9972a434eb0ac6ae86255d1762ba579e21523c42dc65cc315eae8399762ba2bab09665aa7634e2feb28a91831765745756d15258cb513f0bfabe54d752b658cf115d2ca27569504122c2935048aca2a656c36b022b6ba97a15b5e429c5fcaf92626cadaea2eab09da1866e860c3b57f2b6ca8deaae57ccf8cab2e1bd65c65d994ec2bc698a95dd5d0c322634c55d5d15758455d7318157d7d4e507)))
(br 110
(k 8 13 0x4c89c9620b122c55cb99522745994e1992647d2741324e9620faad957272cc8e52a4274a10b093a32e4596615228458ac6ae8a29390932dc6593a2845485995eae824cb761c204508a91061965995329cbb016ebd9522647d08b2855d41c58ccb25e1662ba9f94f15e9c97a14e13d28a28ab69da508468b753c16924d4f4c409d584a2897a964e4ed14e599821071825881fc9a97b304950c118d4e4a10839114d452cc12744e45b47f2641824983589c8c124ca11451824c8308932bc106578fe13253852c732d2514ae93a0a1304bb23408b2542555d2c43048d142067604ae9321112ae58458aba4e89089d2ec2cd392dcc3)
(br 105
(k 9 15 0x8d14f08b55cb713604e88d2dc4c94e042aae5b9393b43b48f2a44c41648f24a41c3b49888f26441c5844296e495752be399612dc23c76a224948386a5385642dc9128a62ca72622720e6538e523c712d40b52722c93141c21a48a4a5e836867c850910e25a91e11e28a5493a13d2153130430413d3043988685d0b723ca92ba1822c4768b5214a7132ab823cc11525745aa0e16a11e60a4a4a857c1228896a11ea98478b73945884784293957cc129c326444b5145272608a90a92742dcb156cb3024d5d55c66cb997b2be538499390b211e26c538f2214204711392ba5148d08d264b501fc8f126469821572a4538549824e8bc88696a5885d4ab93b272bc8c7a8227615b6cd57166ae8ada9e5e99617909d19613a4f4c12ba4782dca72cd610b5152166aea0e10d2140de4999641c29cbc93126410a5a8a90935744c8a713a4782d48f15260aae166888214bd2ba2b659a4a1661961594948529e8688f4e4b9)
(br 109
(k 7 13 0x17617324c2724990a478911612964e9da16e4c925304b30494950a92be5b4ed0a7ab25149d304a105745485493a83857a724d8ad8b32dc24a4e84d9523045d83d8731365b9425e89c8509313042be4fa0e2be4781225e8854e43b44ea0e2ba4e52526c62488939182548ae93906193a53cc12221752749ca4a9a8618298f61ac29e2655709d2bab0a262264d8549664e41ac5989b2142747284eb061fc732dcb9)
(k 9 17 0x173574c0972b0853aea09d2e454aae5b8a987693d58454829d8155c2cd4b30454c2a54b1570a75753544426c574a910a2f64d4625632342644293527414e408458e226c13d15c49ac65484082b89322c5391a2be584b18be9391f458ca2ada2c657c4c91a26a26d753e40fa458b3274b50a916a5d4b908d08b0b3234549261fc2a49d94526a458acb0a2648d5e455ca70142bd93e2965991a2ae9aa4a13a26a9290a11a11e2849314e11e4ea9e1660e2538469165a9823065cc598af94b29e2d2ac8a5b1a48444d571575749d16914b57c2cc5b52556c26a92ab216a29d5729e608ab8bfa960ae2823f8bb0a0afe53abe166adaea2ba1364284d96a3045d44d88316e4e8508839572ea2dd5b1310a91f4573061414bc7f22d632f420415f2d48d24c16a469321752f46088d29c3045c89e81e49311e3e83e94e5aa6a0b5172d284989960415f24c5384c91e5a84e972ae96e11e2262b85e88f0632dd5b0fe0b221a2144c97249853d131315cca726c57ca58478a0b5eb1858c5705aa6213abc84ca1a49aae2925742e498abe60c18c26493136ad8af8febf8ad96308f52d1113d282262a483eaba514a72a4e532c2d429c4d84d953244bd14209f0af8e2538d62f211a61a6204695f5e428abcada1452da2f89e94e76aae494a13040b19753b4bd1622d45c90a11a12a5c84f4a29421ac419da60a5e1da2c45085496a152608608a92e511057c4685055f2ba514a93945c92614e608ae8931822be5a89f14e8982d45cca924c8b0930790bd0ca458888fa54845846abe5098619722c55ccb888986548588a097a32e459360e52ba548af8f12d42d4b924d6332ccf)))))
(br 131
(br 109
(k 9 16 0x1261360a366c5e9362cd5326a43b7a26a1924d91e17628c3a47f0c517a4d8b19832a69d8498b0a7647b4e306624b709b19a2dc2f45b922b285d83f9722dc5484d9424f8608315215942f260b1a1353049f0bd4e43a427cc15141923749f06e8c57a55318908711e30649aa61ec2849f69c09154cc54e434c628dd0c52456557499149049ae69f89cab655c4fc2a4cbaae57d8f09360c58c6fd831ec30424c7f1462722be5c91e03c91e5c8ad95f2846693e09b4e4c509d2fc27caf966cd89f93d1355d43365488898169c2a49f13aae8b995b18157c2f55d4e58903f9222745e8284b92a45b4cd09f1420fe4e424c5093e4d98215d57cb31812ba5d4574baa726285484f9825faa6768b195b0314a309b34d9b55c26a88aa6064aba4e86484e939314136c0aba548528529362cc4a8a998a274c124c3356507b15b62455c6255b4e4272498b30fea985497e3125b866aca5e83053d2a63129c9429286085ca6a27613a4e55731424c54cc534c09d55d530c10931c4304a157c284a927c244b797e17e2844ecc50c8ade9a866c9305e98ab79a616624c5e89d04f4911c4a10a1093614a9176af90e0e65ccb185dabe27230488ade5b9860a92729d8529d22d21429c82455d594c5026c9cad237aae9521395a44e5651655d4911751315a49d2f541)
(br 105
(k 7 10 0xbd5e42f55d0a9272a08b514e13613a4f4ae9262cc29c29c314b52824396209b15d2726286292a438b32f5530bd19a5389559423c5392619a5e4ae8cb23432c3a4990952d577054abe5bc49a821655e42d57705997aa0b1e5b853862ade09329d5f09306293124d5f15e4a83156f2be5e85f8955dcc3)
(br 110
(k 8 12 0x1822a42f45a4a91422b2c1849abe1423045eaa618754cafb1619a6294e09d57c564b728a35e28a5b8fa139234485492a616ea28609394d59d15f15f55c4e4c0aa6c5836845aa62746698a61827c16e9e942c0862cc151430454c9d8b7604a917d1522fca51322b260b3a18226454b162f4186be98a9c9da17a30c30c5d9423143241f4bb9029d96e0a1254c319618b57c2ed772a64f93a0bb96e30c9d51415e9c94509f2bea4a4203d93a5b8a313e13e5099a14e32c0fac18c19422ee6589319d57cb70a11af624624b761c2dd3f13a2bc49b3a12662a7617e27d532a55d)
(k 9 15 0x12f2a44448d26a1662a4c30c124c23422c539866286294a28211a9c82d577276ae96e08d2ae4f4c11572749f15b2c6236304f15cc8b2725751b13a548bb1824f815249a823f85255d27216a2a5412dd5f0b493a22c5a9490b52f2ad8504b72b6b1a5e1265ccab9632de13a304a730c2b24e85aaae07f2a45aac632e2746bc62ac6ae8c14ecbd058d3f28a5245745eb065b85b98618a16e4085dcb72a53b08713928a564b29492dc2cd53186d98978304c329c4bc9f09d1961964f8c51592925985e94e2924d96ebd89794512f5245dcc305aa922922f4a7186a98b08bd0c12dc17a438a516e598a70b1a2254a76b684f97d0468a913654c9f29c5282c64daba5b84fc978a4aa610e9d96613f2924f93b29c26cb73b42cc54c9f94927c5b85b9960a929c1f4b72f4b50b31522c22a4a711e3145b986af99a0b55945893d09d0934fc3469f93eae93504eaba2c65a85ed635242c6ae85a95d5255b1594d42bd375dc32c5242dd5d1ec3340b758d5d24d6516aba9692ba2ae89850b065cc1f4cb05aa7e5745753d2cc9f57c2c660c7b166126cd84a9620c52ba5aaca9d85853f06585b9365a89f0b528da305aac216626d4961c5257916d060ada126b09496044fd753b52f0b50873041fca913b23c2a45d48f2ba1823f9261352643056d2fc4445e8aea6a2da6289328c5b430424d754d49f54c2d413a2d4952dc27aaf95327c16a5bcb31822742bc2d49f13aae86092a9a84a82553b5742c655cba91e3689d93a6282c649a760c14f55f17717758cafa922ee27c5f95f55c2cc498a154ca930cc9))))
(br 155
(br 154
(k 7 12 0x6299227a5d4c10b55742de16cb70cf214304af3942a45a8e51364393b0db23c21d530bb2de5f8a713b2dcc10479722c65b9860930b53058f17521a3155333d57038c9354c2bcb70ab9c66182d559062ae66055d175126a98ac8aeaa65e816a21a60aeaa98c355ccf0ab8869530bd69d7519b2e658c24da7604c10b8aae54ca90c39522bd5d36d25)
(br 98
(k 8 12 0x16505796eb085c9820cf43525594be95353cc16044bc3b4c124424a609520935f45bc0c15f45b926c099e5a874874a82788654b2851aae32ab099e0cf2bd770cf30c55c655610a353ca09651866d83046daf2366b286d849a1abaaa69c81265a8af0af1b648ac219e578b71463e8b293222c2bcb53a416e678d39532e66da72152177122518bb96e6785196336c6cd534955d0b2aa64bc09358c9fac225e9c96e059af65baea2a62ea769822c259436c6191e31e5ba4a157142928c128ccd)
(k 9 17 0x3365dc6054b494ad85a8c3067aba32461a4ab285952f3042bc4bc6da4a28c33cc111e19e6189d94eab82b62856519555cae99e37539062ccf2c62bc594c14bc6d8609ba0ed30461854c8b146304cf15d3753905c9b61da2e4cf15e0cf4e458cc0aba2ba6d97a9282446d97a19e13f36c578ff2f53904997a29458ced4bc29eab8bc99e09936d650db302b09822ba54cb282cd613042a660aae272979ba4db120609661664999a3243a4e313624a304c30c11fe32413664a5e1ba618619c6578594b09fe53849855cb11392e4e904725e578b18932a45382f5411633b49b0b09da30c2d4618ed15226d5714e6099ebd826cb50855d49084d88b1394945a8595592ae5399e17732455d3b1652765eaba166618e50e9186574ab8ada5e6e8548d3aba3e4619b6121584ad94f4e4ba89daba304648b09753349309e8bc99e375810cf5746684d9791d249ac625e14e668dd16529267850aba898b786e94229cc316115d3244bc64ab631666833561524b35ec3a4768a097a0b91932262cab997a9c84bcbd4844e45c85eaba548358c58af28422ca72d4cf0538bf28c2e42d4bf58c599ca2c25dc5dd5912f55cb28a71b66084ece51826182f4ab92f62cb08db0852c2a48c598216a10a16c911772e414e4298212220459926ba99a0c1674574e90d9a76ab84caee14f5dc1f5654e45842855730c14261a5e6eb4a1392e4272574ed2a41165396a1613b46d94f304484ba867a720cf26c598a73041fe58ccf276ae97a30c484214574a94e4604ab961304dd624b7)))
(br 171
(br 91
(br 151
(k 8 14 0x1423b46284a8bd0cd0c92f4b526c3148f64c3145f85084597e31862a7626ccb8585812da19233d7909f5d414565c4e93932c8b09b2ea31467818c9b334728bd1f43988f2be274cb2d4930679463352568c1ba518c50428cd2d433418c853b44597e08519a319360d618a335c714c13614cb524a65831818d5b3348f0c90c926c6e8c511e16a6685a85a97a494cb24d630930cd2f4524c50ba93d324a29da37411e7c8499022ea5e99689813e4786593965c930732fc4e4b18a90e5142b78d62ecc3)
(br 157
(k 8 13 0x519970c52f249851aeed18d316511e29d930992eeb184a993192326608d5847b262ed773662eeb18f609d37461cb78c9b2e146ad8ad9a62b8cb95b58d890e517a304628cb1231231233956f1961465d85bc8f34c68d5b15b2f2b1aeebc96f32e29c33432d7924c518538bf34c29cbd0a721c2645a8c519ab1aca468c394f2f22f2ae8c49792bab7865b2e29c6243348f08b32c3346294e13231411ccb6cc930c90a7314a30314b51cac08cd58c22c15c4c94e13222cb797e699623461ab22c6e45ab469a865c8b164126658b917e2f2539ca3461da508b90572fc5e4a72a45746acbd97932edc8b51ab14e2ec5e59716ad192a0cd0cb2a4459261962a59758cc3)
(k 9 17 0x6bccb8bf0c48334a73e49368c2c4630936cc5fd9302845e88512653b4611668cbf09306094e5a8ed64ca307694e5e43165388d12a868b91d26984f88f04a97e618c493609b58d6509b17962444c7b2c63e4375652142fc3122b9365e83053d07934a58d4532e4e4a10b28ae17e4f8f963cdb38e53c285a31ac5f85311e2b61423264d8c50852fc8994631878c6334c1ad7305313d18a6bc928c628abcac617f29e0851ac2b97e19e1ad7328c334d583199e32d630648cd6ac5da2634c29e26a5fb460d6c9adee585fc1924089553c5fd7317e518630bb14232d1304953d2f65249ab5eb18f619e12556c630e634c898398ed1325749286999e5f83d86f2edb30668a91f23942d4951ac68d6f0dd28415ccb08f2ecc35dc29c29d8d32e2ca6356f0bb99a1521872f5811112c266afa0a73342c4cf0cd13a2f4bb09d65d75095159392bd84ab663821ba5db0e18a53862b1214ece85899eaea92023db32f64d97635e5cc6fcc496d68c634334a4b4ad58bfaf635847b2e2fe65ccf0d31ba3345e8c529d3f032457aba2f4b517316f6bcce93a0cb19e8695d15d1462e49d17aba8a495d2a4574c39ca0d6136478bf14e314c14d45bcbb8655352ee2e6d9bce31a574668bd7442b2e8b2e33a23c7486098ad284695d17abca729187699709332eae81f269b6668cb9869b163465949329c2dad58ae864926d18499a658c8f0e50d9b0ec085a814e8899a625995b468cce8d198b62424432cb530c246c398b11e196374a71a365c9f575491752f20a733468d6561c61a6213134c768508cb30c394b50cb99d5642f5130d3196394b90a95b434c9107130d5d4f44c45b5a317530cc0816ad1986ae89892611e698b697709b3b468ca719733a33262abab984c58118ab1a6a0a734c2eeb9869b16ae8c0af20ce2d43357930c5dda34e55f)))
(br 67
(br 105
(k 8 17 0x5a811c8527c27c3689a5a84f95d2744c91e09f1265a92a15b2d44a9922bc17c419621da56c24cc906090a678cd060a1a2da2a433d8b494ae86d9232a6bc84ca625e86ad532d448c272574cf22c48c9904d17a5a9624d826c2f926106b789dab66e818c5a8af0572a457ca986f13930c930c099b4ecbbab64786d85a95d4ec15cc319e4182c5ab076b36ad8cf26cc50bd0992c4254af0c923ce30a905cd535bc6796a1532d42d54502c48b132b7a761822d45e8994e5790990b117a2a64c8cd93b24645ade56c67aba16f54c56cdb09f15218a5a99e92892862c594442a49c91e2b633cc13b42223883899e2de4c88f30cbf0619793b4444b10853742c4548434b1214cd1310e224a8696a1da27c244c323c13b18f54c930a908626c6928c4e44091e6284c49b2643362c49b0ed4ec23cc30c51874343348689d5e55304790a5a80cac5893434cf304a7)
(br 154
(k 7 13 0x5e8bb93a4d99213667aba153264bf0cf29c324b507699e17e2f4dd4e42d44786449c85f9522d5b34445198609b28cc502fcf115d2a43c454936648b50e32f41526d97731417a548bb99217e5a8c533c1391f4bd1922d462986928214499b61532ecb797e29c14e768538869da24c9b3742ea7698a30c5a86bced2622a61ac4d93129c5f8c533cc1)
(k 9 17 0xbf09e8e271b726185249e9da6d8618c09421421429e90d3b41da508fa13d2626094e6787695d37421a1429887d1b329ccf2d42a4176919532fc3b4c10a91824f8bd09917e13d304548bf272769b61ca0fa6049895d2f41e2769422f2146ae9622724f44f58126221a53982679360f92ca9185756536c4e4c30934bc59458d7d2ba9d864d3b0a72de918519b627261b3625e48c146b29b62c664c9199e31866d2f1260d29182656536c9b09caf221a5a8c30be99e5d4ed12357430463d5325e24c2852326c4e41523eaba272768c336d8912f0c918216a748992ec23c54c9330c304304dd2765382d2574bb4ed5b0929791da24cc115d3a4cf6ccc509f0c133c304669420f14f4a29c628a304dd010a6497e3348118625e6e8c10c489f3b47697e4944948f324324c30591426689291129c4bca99490ed514e30a29da6eb722d44bca992318617a2d41ac8511b2fc17cc12845fc7d17f0429165f9c6236444174c129ccf2a419e5dc49a7e3041269fa5e1793053b15d16a16a3352f13248d493140f26482d4c918a3055314914554ccd07699a1763b4458b53252f024c5ea7e9284fd2530413ea284fa9276860a4629cae8929792baa999e13e1822a4ed2ba1822ca9fa4a6d936b684f85e8dd2bc6487698217a304a70a994e14e4f85395e5a82725e99e2d4c30619c61026e821a6093129c3e99e0850a7304cf28408d963214cf284b50409923048f2a430c2f4e30b53342365a8bd1865382f97f33c8d09c97a19a4c4c10979922644786495d3a4324c1060a4666976132093304ed36c57471c7688b1395fcbd1532ec3b4c112312654ca733c9b0b517933c2d4990c129c2ec5397f11a768478e9574264c33155f)))
(br 51
(k 9 16 0x30ca309b1865c9b638c13215d264db2e41da9d8990a336cc50498499f215d3b2d42e42d49330cd305e99a2e40ed10a24c929366082949b4d4304cd36c1c6388668b90c13748d30c56c91136428ad92a1d22f2a99260af926478ad86d95324c9b304254dd06095b26ccd18609b17c54ce32f4254a99626993e1362f457c4d86d9722c457c5c97a69853cbd0b1574dd061d0d26c928cb893374c1069a7662835883142314c305e98616a2e57725e7195e22613e5e5730c10c14e4c30608c399324c304c334c718bc8bcada57ccd09332662aa618a1a6608136a98d33349f63c1364e4c10989822f29c9a627e32663cd32f611aaf82f50d26ccd48c39422249899179222589a630c444cd05884a8de698c30b10de334c53053b29c09b48c9d92f18618ccd0c1374304db0539ab26cad8e362431e35629c66aa64f93b0a730c56cdb34c27c36c54d870dd5dc305636fc62ce30c593ec7a6a15d36c5386dab66297e14a284142769821826182f8a994e20cb50bd172304304a29420c122c304b51da5757b04f90a284bf16d29c1d2418a115d1da30c5f14eaf91a0912f44e43345916253853a620c329c83095162748458b108b1025384592a5c84088d12217a9c82f43188b27c8511110a4e4b12fcd304297e1532044897a0812f48889129c494a51112c416a929720e232614aa9a1a11a5c8bf305350b50418932bce914e15e24a4984995329c24c8b1da6085f88b10617354ca72fe65ca3314cf)
(br 43
(br 103
(k 8 15 0x3c658c72c3dabe3c664c5189b4bc28c6d9361ec4f83d9161222d4832f434c22c2a47b38c4185748328c1ec594db26c8569c3a43b49b08522c51a4630d9704688508507d0f6719523a46291607d22c4a8711d24f85dc2155308522d5d11b2227693613657b5e1a60a528cbd22216d31234c853b42343886990a16a5187b494244c32fc32e5cdcb045b4665c1524f9bf312b9a4615e24651891916b182be54916619961a311157de30d3196e58c30c994644418a548b532c32d3148c46c46c710f60cd136bc89a97a314a354ca7)
(br 95
(k 7 12 0x1590b52045e5231b630c36c264c525e2464f82f4a30bb9226998613b34c8d10a5dd2513229c18adc986196214b52a429c56cdb25e4db4a0f63b42d5231b616a16f3b4ad9a64f81a52326434c21465a461ec68d3b29c122548479a661b1214934c8d8a493f48c32cb1a7615211a1965296a16a4f8548c54952f12536c26458c9130d6d1731771a6618d1a760915745a857a723952309d0b799238d751ca0c96fd8709f63d530e358d35)
(k 9 17 0x498978af9862f871871986d7871a9e246246a7848c9b0f6d7828c6b29e61b7e1c624a265231865d8f1864d2f064a5e315e324c4bc65b962966186197366c4bd8f0dd9961bac9a761366db2e111146264618a9374234cd0428fa649c62e438ce912332c186419a60851a62395b26ddf0649c62e438cc312332c196618dd6242ec659360b919a718cb0a930d7b0e919669b5e1b626a9189b53c57c09b3a55f32424a978ccae66582a4c916a1962a4b91ba9184e49b24632cd30718b92641f4cb30c0612149b36d9727c334698698cd132314930bcae613ed19962f23d828c629a631e668af8c55e42144c8d327d5303947114634d5330c1e2262294b513a658629861da13232cc534c574549ba2622344d8c51312a4cd48c2a4698619ba14a2c4cb0812f428c6596a22234c6599a19a2d4332d1996264c54eca715f0648e532d350c334c34c22ccb1b63026198a15210a152648649e2394cb17636c324d30cb1a62a43b55f33417d4e4ae8f132c668d31b6629021721f232c8d13b14e494768929b654830cb934c24a1f445891996548669a664858c6999a0a334ccc86195e9c8b184695e30cf112f5d4c56e4192698bb1962342747898a74827ca90a72da668af0b699a5d8719860af3246198a04d27c09148c2455327c8515e2a6498bc8ed4ec2e4c334c48c2b69dac657c38c18da34bc68c69d632be498b895f30ccb2d42ec64c64a5e22658ccb0275932ec6599748c698324bb54c2a6628af0d32e4db26c8f)))
(br 83
(k 9 18 0x17b3462da376d9959262cd89e9395944441a6889393346e8699732266085251332c9f07115f1a6bc8434c163c1322d4b6a1a214c116233462c5a91e698548cd38c10d26cc13749f0c0a72628c38c593e0bd63cdd18a3782a44d99a3daa608d34e6e82748d13569ccb0c119aaf89c84d9820a922c2049d1e22724d4c132c2924c4a907906b3049b33443416cc11934c41cc1a45b23c304989966993e0d31e2658588cb30410a6097a19613932c9894f2c45e98a0c134c62854cc12a49c9ba37a4611a69c658bcabe3265eccb85eccb5e4182658e20712f27c9531626986e8cd0c5146698315a332d8f0cb15318a5a8d357c930e50b13743946597a3041526098a1caa9865c4c9f20b096963cb797d6ec5e57b2c463d5334c6f4ec2f41f4cb175069aa6bc823cd31c423c628bf1235e448c48c6f1c45e4b6aa6df8608bf2ea276514baaf20d34ec34d531c5a71790e232c9f6e426265abe61818232d23114214498a99362a6468a99a612648cc516c2f41ac9189c9231f59d0a92465086086096954c54d6d4343c5310a4ada292a993f1814e49898a3883d8ae90a2ba65816a989962626098b68c34cc58ba98668dbb06299631654cc116c3042365e8c519610a608b55b413eb68c329457437e7695d6ec54d756043b5591a3222988e2af8548769814e4524851821965b46693922230260abe16a4e460aa619a5d53128abc868c5494524c6cce30f10c52d5231533169c84f96509a90aa993f4941c4b28b14444fc0279264f9655b5a31b362c9c8c596d54ca28a2af205493e2c5a34c4c163ccf)
(k 9 17 0x2ec2a4519922b62ea7c98a2a464862ac69789daee0a94bc7c8c957c2ea58aba0c529497a4a6583e49334c3142ba6292a12a3682d55f1a6729860d30c51d25d89b32ed3876abe126284c30a31923045dab66d8214c918232c304c30dd0dd30c2f41c4c338c30c9195f32c8d0c309d32c36c192929c61c66183b4669c6478dd0c324665b7224a2c4659022be30c23cc91425a9520e224a30d75111374514ba95d32c32cc14d42744a8b51ba20c54ce31966985d85d8b65e42265d8853240d6768609926d82ed2532c9b27c52c8993b0254c36cd2f1b613e374324db0dd30c324c51ac25e2a44f99234c628db0c51735755f0388c1374c324c11e918c32ec13e918728729526185a84698618654a5e08330cbd38caf0ed0ed274494c909a846aee928928d30429da6087693a4f818258d353b458d4f1ed2309aaee9d84e89f15313e2b64787b3b41ac76b4e6d8548cd01ad6d2a45b49b3b462a5e11e1cc2a47b08d14635846848952719862ee222358a316f23c10a38d5327c15ebba761362da2da619523152f2d4bf))))))
(br 91
(br 203
(br 156
(k 7 11 0x56ca31652be918d99732be4991313d31e49854aba18f24cb556c3a54504597aac889a9e6584598629e2be768b50bd2e415e478b93a42f25e85c9d26582155d0853b4b334c564182ac9452de7695b03c88518b305592b657cb48b4a8aa782cc990a14841f4a9574dd)
(k 9 19 0x5a44bd450a2ac656424c88a9e25e5246dab64d8b194f23c5387489f8b2a8a226a786e94e1f24798208f324698cb2d43a42544f49b3047cac61822f46ead22444bc4c99d4842c6a48a4abe222ac8658db59432d2f3945946592f1d258cad8a514e264cb0a74441633a47d07d31418a3e91e29c9307c9965096a1320b314c9311129c24c8f0ada8a53c6e94225e9d98211b25e3ca420db3045a9220a729e888599262224784984594a264cb3944f60423c4ec5e836cc12853d0dd1422f43a53b53c29c29ce50bd485490e95141864e92303f87b1864eac627653cb18979862eaa29161ca69823ce52c60748f6b18a6186b98eb8c611e6989d93d48cb532c196a293b2cd6f1790b51ca1ba34c7294e15f29d8d1490ed26d751871da5d4b314f5a51106589b5149f865a920c926c65a9e29257ca70b2abe2b6a29668d828a4d8a29965a8ad864a9276a5e0c95a49f94f13f0d353cc14948515b2d20cb2b62cd4504994e9fa361ca1ca9e87293a2f4768539baa48af93f0c31ba1da59a920c92cd5b4bc4fd252a46bc7f8678d327a27a24cb503e98a0955dcb55242d458c598a16253b06996a32c6e8c2116a286587b07b2e42ca4d87b0cb264bd13b23433cb13941fe57d4919d2f426c589775cc624a28af977524cb0614ec9d3a433a4fc4fc9326c24cc509b28414624d3f29c0bd4fd6515f24cb316512619211caf142a28bb8ceb061660e55dcc1b3a9e99613632d4f15f17533ab283755f6254946c5c4c588f2f217a2cc16a4d99213a6e86486496636c8f14f13e5c86994e9f830c2a4c907d374ff2b22e628c698b999630c56cb35dcb6a920cb1241965a8c20bd1f58105c99623ca905c87d2a42486710a59833cbd18634c914f423c23cd30b530c394498d30fe17a0fa4093a142549960c32a4b34ed110db29e30214e9fb0618abb8b1849b06306658d318636c13a648cb5dd3d4955d))
(br 187
(br 167
(k 7 12 0x1da4ab26648c599a3158d242315ab5a437466b020feae8aeb26918272d5a22284394cb30c3264784e5ab3a4d30c51420fe69888888bc632cc30d8b56918748a314234d935bc394f1ab614213a65a261421023045849c92a9d8574cd0dd2551115d28a658514cb3941ac518cb2bd83)
(br 95
(k 7 10 0x16330cb796330d4916d56c58458cc361c3a461861a7615230c72996ae84c866996a08b989fa22284274cb4944fcb0a7e57456d3944456c9c95d4ec4ed6309f0aea2254a920a933ca13b45144fd1111157423c3dac60c647996196398c556c32c6686689aa48359022444789515c34c9918a9d8244cd18242867963284b5)
(k 9 17 0x65834c871452ed6f0851365244ecc5090a925141624e84e942334428669022a55d3742dea49632ea2929a8b4a76352326c38af2c646cbaaba514c91ac292898a4b2634cb986294158ccf08996318c78d1116332c5749294109e892a725051b21c39b6624a4f4ba95d30e504a296360c1ccb98b32c634c65a76ad8574a33265cc91862ac6508d62e658c2855b0855249b0cd28251419242a925984d84aa7217b254ba8cd524284a90cd2cd1116318657864c322c994630c575232c6b7a760b31522647f0a91023d89b32c2f0c111115e748889720812bc888b085796a2ba9084eaeaa493509d16a9e9450b516244497a766482222ccc94ec57986222728215490850b3584346afa729d840939292888b51232222c2a49366680e568dbb5bc504b7b56176d9869ab62ba898a093b0b35bc1cd5b60c15d302749ca2a462ac66591e27a574a0869a8a059adeb09592baa48888584af0af5ec69a7a15e5253528a2c2a085d545161524335416ac26c1f46314212516a318d60c66599e2ba514658d295d50583141292b7ac6065ac6318292c08a09255eca297517b574b312f2eab1b66139282508aea92898318cb34c284b99111962caa09452c6c1ab60b51322ba65a4619a3145082758332c7306b2de6183f9a62e660cb302a47360c61cb30b330c6989a8d3ac24bd6323d3b6bc32c625490af4f4a28ae8aea921d2b19410af4e55f0b51456946285a941334314a0abe1526e8548e519a618658ed16350462854945272618658b6a9257ccd1fdab15d0de2ba5144fd7532423ce515d3745049d98a28a196a093f27666b06136125204cd142276628c30c1a7e3b4619ba2725a4ba854aba659760794e44957528a2fa5255d0c51a533465ac6ad8b9828da758c5051333d7f)))
(br 211
(k 9 15 0xbd8445835744985743758324d6d049af6b08126aeb06306bdaca1af5ec5cd350db2da13e594618619b632d5915d182b0a7a2c22c260ccb50434c748cb5156f09c8d1a7e1a61669faf6b081865388f24c6196d162888d331208734d390d29b119a72ac2b793f5745945841b68885aac261adeaca761794ec6046bced24a9f8c19650e94ec23c9d9812ca24d3f16127a5b56f0d78c54ec24c9db0e9aaba2ba186658c7a362ba32d7f5141feb28cb0c197e34a19666afec786bce51d23153b5056309d9635744ed390cf3565bd41058dad3125049324630c658359412cddf05bd614ec584930c0ac2658a08b1b56ba89da7216119a4689f4448f15d0bd0cb3347295d272a093b065aba3329ca7abf824d610851262f46cc5d57b32c334498cb585410aeb16888dfab24d4374728cb4f4374625612ca2c2699411869d85982c97a24c678ae9ba3022cac59a62853929d5f05958b15d2da595931231868886d99a57461a22222604a117ab18ae98132dbf1231a69d8242c0a4661c3a56332627624644cb1b02358bc95f4e5ab0668c51b6c984eda50a168cc305094634a5b4c358c38664c53a7669832d8135644430cb08b10e56253b48d6f17f13b0a0ac64c8c56ac4ecd5abe4985e8aea762c6575891814943746292616f1269dac215d695390ae94e3124788b0e619233493272888684574c55c4cb60d4f)
(br 219
(k 9 16 0x126d78bf0c961cd98c19651835057f2ea5aa262cd7b1da2f23b5390ed60cb683b5391815a53d17b0bd5a5414bc5045058f36d5b0272a0ac22caacafe574b985756160c2c4c78bfa82ad8574e911156d870b696956c56d611615ed2f4ec25e32c631b6292ac98972c32c51a760d62fd8f0b113b72cb318f36d731492762e6508b999617e32d2f30c29c0cb30d654bda309d97317362cb6aba0cb5b49aa8a2da4d55960c1daa08564a097e5258f0b0a765388f0d2aba659a61ca34a2cabd935186ac8ae8ae94e9da46b782da4998a29d6514e49a7648da315d2b224db31ab2cc584514aeaca2ca9dae62465ccb08a761c6ccb9b160935cc5f8b9966c78d785fc8893b1455cda5312ae897ada2caacb0614130e5cd3b31e35e18a2cc4760c25ec197e2e660c5992609796d1cc49b060c524c08e97966d98d323d5b4fc31632cc339664c4e47488f1a6326ad8cb0d35bc5bca71429d8c99b6312312d595d060ad2c585396561c2fa625a526ab78b09ab2d2c9a46a78d18cb15d196b98a089d9da599230cb1262ccc3024cb54bc3d889a820d6618378992ba3b4619661422ba628979da44c44d4115d32c3b4b30b78d62ccc311dc70b3059a5e7689eaba1b624cc1a820b35849c9862ba89824c574b54f49d94932d7f0918d624c32d5b226a786589784e52f282d19262fe444595a92da272659590b5605831a30b56acc31a62928991e0e505b22cbd0f22945484693a13a628c10e530c2e4214c134c09eb085914f44453d3933410a698bd18219a498c517532cb517527e304272595732824982349334c2928d97544ccf29d5f)
(br 195
(k 9 15 0x35616657c4792627624ca71491114ed6f0991250fa2b9650a29424f8b2a820d6312748444b923c3049b142918524a097ec78574c32ca1d2c4a7613227ca78a79f21ca2ba74a8230d5f36c3a414f2bec0972478bf08f2cc24c0b6b2a462928894e0bf524a094514ec78588c48b314e30c2b6ae8a72c5114ecd314f2e66cc5bc5885a49f2baa7a460b15745b458a7e236a2858a9ec18b1891a9e618ae8b49869d85e823c9f2fedf9ad57c2be8d9932fe07d514609d24944fca2aea2426056159427eaf8908b552458d454bcc913f18f514a48c30aeb3a2858314957c57d4f18b2c6ae8bb2bc2ed5f31e14927c4690a60c27ece926182b2ac20c9a9eb4859b020fa2055d1611815741e44ca9214ea79ca888a48ca84e93b1f4265815745754f28a304e91611692feaf9454bcdd1650cea5e2deb097518b1b6928928c5a5e13157d752f5410c794f11157c790a7b06306ae96536663c4455f24c396b2862dcb44449ac212697a7e1264bcbaa8a31e48caf83747d17e2c64d8d995f29d1b05b5614fcbd85fade978618b51611f4478979362de53aea0b22ba2fc6b09f1525945894e14e4786195d2cd1152410aa4847abe186186ae8a49624bd114eccd)
(k 9 14 0x1891415d5830ba85aa92ad8b1a82c98a0b161455945e8a919960caea82525631751cdb328224d693125d432abab6658d2f1b6282c1ab62c62f658d4116d5153b5fc2d29d8768768cb1d2a29250b0ada2ca6286695214516a678ba865ac266b4a0c52d593505631391323b4a484f8b551431459539139664b18b6a8aa085a5632f62f69c9814955b63c272768db058474ac611a2c4d34ed5d0919632762dac1aba9e8c192f12f2f458c5e8335635958f12f30630c699962c21e429c2cd9334c575634ed410e926a25ed296d514504768575113129d8ba981276b0859573282146d18b09867f868cc30c32cd2f5256f030a46aba4bc61a76186182b4939074b1267462c74afe4e55d1393b53d16f24258c67488867853a22c5867476af6c48695655fc74aba1ba3b4aeb02a482e458cba97ab48c696119d1654bd691315d4cd0c584d98d6751b09d3a55d1991656ac62cc3346166c19750b314e69a72a0abe0cd14ec98c98e934c132315631452224e850989132314c10cb0d657b062fe61860d3b2c606b60d6f36c1961cd831cb30651813ed1ade5ecc304994e60d933fc0f6658b48c1aba358bf94e31264c4449d1a62d2d583dac6b7a461a35a46157b3063063a5630e963446d5d0c330634d3957d4f))))))
(br 83
(br 203
(k 8 13 0x5bccf1860cf46c65a92b284442cccb16d2f433cc1a7e236494c53fd5d0678bd1ba3944d49298218669adeac8698c31965943742c5390dd16f394c30ccae662888872ae665aba9d84452308d072a2232c9ca6a24664c9b18a7f89c8d317932d3b53c2f46799e24c62a7e53c6185e8cc9ba3149f8a7a369c86291e1662b2604b494f2f29c98218a33c61afe2b246ca78c08691864e55d32c4fd750e50e51966e8b90cb13e60823c27cb33b4d309f0f6594cf4455f)
(br 211
(k 9 16 0x1355cc1fc214b79a63153b086aea2be9f92617527e5184f4b994f57c335793041621466289934c36657c8f3345e94f2f22f6b0a7619f4ed5f13b5cc5e565304690dd182234304a915d19e629420b53b4668bd0cd0d353cc11610d353cae9653742bea999e0ed34c33cc119a3757321415d2be6291e15f23cd315329e4fca30bd95f584bc8af98353c2be5cae6609269c81e2ce8e516f5946755d50418214a33ce518ab797513b5756132c1875cc19e34d3963c4d45d56d18a5eaa632c34c304cb28253ca9ade0bd1265eccd18a34c67a7e928c18acade17aa994f07d18a1feb2abe2be56457d5329e5089f84fca0abece94f0afb02a98b693f29e2bea9aca4985742daa0b3aaf96f29e14257c5bcbd54c5bc24d5f2fab2b8e2ea5b45bd5d27a53ca29962725144f4a2aba5645755f5cd1b09a96d16f34d3b0b6adeac8196b7a6a5745756d53c182c095d31234c5e53906eaba9a89aaeaa98678d34fc34c6584f57327c346498499c61c632c9f09327e69b3627e4c44fd3929e19634d3b62419a4f8cf29eb285d8c113b0ed4e4d31393355357d11)
(k 9 13 0x2bebc94f3047b07fa7218218234d5f24c4e4c30d32a660cc98bfa729d91e26a19e16f33d354e409326aa9a72628498614b9a7610a24d5329e9c9a65185085d57f2f4564a98d35bc19eb99834fc3fd4f4941355bc5fd5329e618cf2be2ea30411a47abe07b57ca99526682cd5319f57c2d4588c15bcd34441266185ccc1ade53cff0b796d18aa98a9ae65eccf0c334c0e25eb3a2821c57933c54cc10711826186685954927e504cf2a45e4499a62da126b098aafa361822f4cd9115743fd6f31e07f5bd730aeabe2be61af6a482f4ff2be18267a7a1a357c57c9c961574c78acafe9d86995f0fe18abf8d199b3041826193b5ed4f14f514cb028d3f334a98b0824d6123c126b09462a6c998236630c29269aa609f54d73069aa64989f95360c17a30c66a92186305650c319a3059d57d1b1492ba29253d6d0a91822f4304e508d3755f027661ade7295d4d44ec24c8dabe10e4ec7048f1cf326c597954cd344587)))
(br 187
(k 9 19 0x22238c186668619c619a6082e499186698a4830cd34ecc523c30c2f6508b313666822261ada4d4e30c119a05a9d2428c12542a6888c126c0aea225a8ad982a99666993e13e34c7486192f1d27284e4a51621862cc993742c4b907f92f2c45298a28a53c374c318a6095e1fe18a38d8912f30c2ba6e861975222494cd5b42726e89c91138d350ed1532b64f83f9866997e1622225c8c50d32544186086191a1fc629421425182c47d1d22be50871972186628978c30e91723d906578628ed10d2225a84bd6d146508509865f99e16f2cc284748f612533cc106993628454c8896619e57a360bb2d4748628b52a667832460a7a52d2506299ea0b261822d4b18af113324324e315b1c65989d8af0af33cc54bc3e43147195219e3149b06f166314309411da6985d84d95333c2ecb315338d6d28c12a4bd110b33045051b1466184d826ca133c5bc71a5e54cb30ed24a444bb0549922d4cf15e25e618a295b3056d0a91762d44bc8d98623638caf0c10889da668c918659abe24a192888c14d41863486789b28433caf3142f0c3061a6a26c7b1a731438c624c3136978d36bc13e2cc30ca10790852225d9362a41669d8c31426299a1662ba136978c115e4455f16d0509da2bd2f153494a90af24a628575112763053532406acb527ce921419274a762763b5390ad96a1c6598c1444578c334c8f0e30a133c6e8222a997625e54cb30b330c444e317311b54c7199e2ba30cdd5b42222ea5999216a23c2cc9b3345785745d9362bccf0284b54e4c357c4bc2cc74a762845783b4a315e6784798662afe1113b42d4e924a30c16a7484ecd34e42bd250d318688b76362362888609b11a69d85753b5f41d29dac627650b4e1321523152511130c5256d5fc19a5a858d893b4618768c35b52f2fc87)
(k 8 14 0x2a62fc264444ed1862ec2a65746055b14158c9b2f4609b62a67184d94905e8bb26d5d3744fc589661325f8af19230424c479232765a9d227a1632f55327e9285a8a989dab6598a49c62fd111732b616a2baa28a2af22de59aa68d9a627e17a3342d4bf15b28a60a3630c9d85853f13d56c58d4149419aa48a4ac6276ada2229258461864ac637471a5eb685993d0498e35fc10a5e96632469c27c6491e5fcb504996a6085757f2ece904691e5fc324d3aca0e323ca493e27a5fd534441762425985bcb32d4c905a8d9a8254cb309b23c7199a27a23cb0986978504cd14136c7184d9a61ba1325854130c605530b289b71cd98934fd1b57c5cc578b18b32be14634e64cb354c5fa221925bc54d6349535))))))))
(br 115
(br 97
(br 96
(br 165
(k 8 14 0x4f465d5725e2ce2cecba72594254c595729e0d64bcabaf20d6594abace05f22c4a9420bd1fc4988b0cf284cb1572ce548126ac91a59af60d111ece98532e15a16a47af259c8f865a621a9684494386b09396355905f2b24584b08b3b4634b29fe468598db06b2667f8569da394ad1ba23c4a89d13d284599262ee2aec697d0cf614ba9695641a332d752ae988e213155ca957c302b394f17b29e6e432ccf16aab8b98a7b0a5f4bc86f5595dd25032d6711e2cd7d2b22ceaf8674a919630a5988f5dc2bec08b9196bca723161bb5659705caf24c55f17b272b389c8b523c1fc4e99633a4c5575d535)
(k 9 14 0xbe97166c6588b049afad3ace28a13320c59c9311d5341c54cb8a8a5b4b4ace58cbda5e27a2a697abe0cf172b382dabdace53819c930b6a6a514cf28429cb28cb4c5570afa7a2f659c2753d0a74ed570ab88e5b4b2aa616d55c2ea5956d26ab38baaeea297653c2caa286e8a112a2765e57b55c55d5f050aca11c53aa63ce2c65653b0b72c6a78b1a7a20e54c2dd2f514538e22be5a8950715ec2d47f06e9163948d1632dd5713c5945653b25e276b08be96305396e4d51153c4d5751614f4a284c85b8d326a2f2bd92a16e4d42349a99e5085096aab8c210758c1da15a83ace54d4502f99e1065c84987f32c0da6997b0e253aae54b022ea26a2ceb69755145b4a9ad22da20ea297558c1424bca9ac65a4bd97557c11a659a71795d4bdab209932c26a5e94219646832c8d0a92857b13a0bd32cb555c11ab68b6a6a5ec5b42844ea6a29d5753cf11771572a62ae54cacae6508b9abe58428a508d09775643322ee50ab2af8604a155c1a6a995715957c8f67426abb9652a609314e4cd7332eaf8bb987584b30bb86eaf6509612fa116b4a9e2a617d55d3b2ee16930a4d5811852e54f0bbaa653caba8abc86354f18d1215f4bbab22be548a7b121250bd4f55f29ebd82f559133614b297718d53c22c67abe2265491a1776045c9ab6ccd098533630abd8cdb1a18ebbab22b233abe97751435611667a0ea98c085f5b353d574d408e14cad10655c4789d0a929cd359d39))
(br 131
(k 9 14 0xb7514908e617b16e68aba2ba5e85753b282628116b3a6a26a5e8ab98a2dd390b904e97a4684695a0ac9ba4e96e0b72be4e95726c1774ed5d09d55cc52ec0e64e89089d09b4e4bd0bd2c4122ae9a21a25682eea0aba2baa9939314d30c50a993b315812721e4488995b41f4a49455f44e89c95a7c85dc6296d54c4e55f0e659859822c558ed1e45c876922264c55743b46044ed5d314950ed1392ba9a97a5a84d45dd3d55ca0830ec08ed55d49067921266b6aa62ce2f244d574e44ec1b65ea7a27a2f432d6d5056915327a27615a312b6a8215a9ead2485631490bb23e9d95316336d490ce628bd4ec9e95362458c54cd14442766288b4e42f4990afada132a98bfac634eb39775055d03e856ba619c2b4cf0da234d117216713a54cb18e226a54cad04595ab69daa29521622d415aac97a09157c22cad16d2d4711890672cc2cc7114e1266583795a54855ca99621962be152ae9665a85385d5592846589d2f535033cbd142458bb15a2745a8b308b2a49b16d0b54d417b65d5d4ecb189cabe2c616d3b5750ed57457c5d56d2c6574935040e25d44ea6a4ec4ed3955cc50ad0ad2342b4af1321750b31ccc52be2da5153515f56455c2b5495ec9104599e0cf22c21c673b44682b8a71bca9344f1)
(br 103
(k 7 11 0x564b51e29285a45258128a28a5d82be989262beb1a9656a5e1222845a9b352c5fd5328a28a4d459ced5dcaf857c3b47131c598bd56457cd32b5390a103f95224d631bc5a8548fa2c426a5491a2b2509160b524c2a48b0b52347902c49b1632be509161fc2c479152788388568f222c11aab893098aae5148b2a4e532c05c47d4f4ab94958ca915d0ad1652a42557752cac9ca0a5b02b19590cb2eeae96a4e511)
(k 9 16 0x2444e97a04e9965e88d3c431c2bc1c48b1221224d88d3c42dcbb13a5681e256a5e4e4888658db2f4a90ab9522ecba97228a57ca58a5aea282574a5ac21e257454865a96ab854a227284bd450670b931d5d15d2962eaac89aace25eaf9ca0b92441226295e9c84e8ae9670ac95aaf88d13b3153916d2ba52d253c42b45b8928cb2d4444af0b71967284cd253c43b5352be234b50e22b53516e26cc70e32bc65c9987696a62a72bb8b395f2ba173574a595f4e4bb952242af95318e2bd810998e6728659250e54455d0e524a4bd4b0af04795e62a722be2ba54c4d5594e42bab6a4a7889c952c282964888893a2965695e15a296978a9a22548a597a2762be54ca5a5e152658aca22728af8468cb936276654c54e42daafa4a78ad259826c5ba222b44c89a8458ad2845dc991590aca6a5685096e2649d4e417b5751109d15a15a57ca108d26462a7228a978b18184954841ac4a93a5b95e1421594e42ce9ca8a56857cbb8f215f1e426d771694eca293a2c4b72ec2641325b82dc9915ab091160426c9a8b194f2ee276b0845aae5b80fe55c792745e996ae833a26d7b1814d51125ea59ca6e81c4e508b07911654824c469522d4e532c514789321670bd2ae57c314b32d422c5a879394cb5d422c2f4a904597a788469ca2ae58c2be58cb552c2d45f4bd3c47291e2be2e657d4b28a0e51e2282514a924d632b41695ccb18b1aae57ce51762a4b74bc31a3026e85494b2b4e517d18d394b5445310ab8bb0bb16aa28375576041f4a91455d4b70b1ac22844c85a8ad0b526416e4c9167281f4b50b552c790458fa2d45e952658314af03faee5485fcdb0ad4d53b17d2f418aab9612be54cb506e86295a2f4af15f2c25aa9e16e2d5454e4f9))))
(br 127
(br 110
(k 7 10 0x2722fe1e55d0b3aba3448513a2cc5b8cb5749781e4e9514ad9322b65993624c264b357c2844ccad4d410a4c89d03b9322ca508fa5ba72638538514b313668859cad15d17a4c84c9661665b8d28b31451c11f49d32d392a45742920854fcae9a259a221a2979ca29e2c24e4b7145515674e4b09da28a22ca70a7152688888ad95f4e5332cc2229993906293ea78599a26d84f8d114f163126af91629e4c8a732cc1)
(br 96
(k 8 14 0x931522dc56c28ab39614d41331ec9357c077214ed2dcb303f8a7a664786b1610d63c4c991a9f8a928a599a20ee15249823d4f296998c98f11525998a05491e285632660b7272388af9674d42148d15259916068a5e55855ac21522dd390af9665385985596e358b08f61674e4a79268982cd5b2c252cbb04e4af1662a55f09cabe3f84e4a5847952998d129ec48b08b3a4a15627c49a9e9a89f847a96274c504fc8549453d615b4db1671852be2f454ab60318aa24c5c96a0458d259c5cac62ce8982b45f0c526417cb524d7952c58d3b1791754d45d56d51427c444b0ac627253857c8d08b2b46289c9352749353ccb)
(k 9 16 0x5b88d0d109b31c5d95a15e2dc568689965484445b9a2728728e317636c659721361269c8e91132b497936638b10c72a41ca2749b12f24c5496a09b31cbb0ae8b5176749252221492ed750549564798a0ba96a1e29785a916394444a92ac26c9298e6884889b1961965489987182a4f158ccb2d431cb91331521ca5c8cb36c26ca2846858cb52dc2d49b122ae8ae833a5e22ca90ab1332dce515f24a4bcf13444cc718cb2ec7b56c03d906888788a914ebd897ada2ba2da979c66881ecad2ec1722b55f068a22549b604ca1a3a45dcd10ae9d26d97b2dac99360a70c74cc5d8f65b85484e8b5222558b704995a2ba4c8538b513a5b8ae9694ccbb3153f02f4f122c5d8b98d194157cb50c71693140e34fd5b062aeaa596a9785f4b51ca888af82ec65abe788c50ad0a596a5e85a98aba9453a53108d0aeab64d457456abe7884c846abe4d4b515213a13a5a81f4274b95741da4ea721ca2c25c90a1623996e16eb6824d3f17f0e52dc97ab608621c35abe1261264293a15f24cbb26c51459cafa729a82753925e5498e1723942749997a2ec549b6222222398ada5e2224bc8b13f0b14bc56c4bce322c5395211610a26c990b72445498e2222a49795e08d0a911a53a7e56cb515b0b515aaf85a53f234659e268813ab4878aeaa086545793b2fe748b717527665aba2ea09d09d122ba8af3a4b0abaa485a8e92c22da5745a8e964c64d110ad96a978ae96e9f85a53f222574a9314b3)))
(br 137
(br 105
(k 9 13 0x1665b84f56930432c1ca65a9215aa2aea2ba33c5a4c109128a5657535419552575055ac6c98c98c984e89156c5dd332cc67aba2b60ad4c47c84e8569da5987699ec9a8a042a8ac99610855d4c13a415b2d54913d0b527abb86793d14e4d55f5745a458cad952342316af8b5575410732b633a5a4b896d18f56c69d632a456d5d515070659ca16e5a899214d151432c23cb72d41725b94e7c9690868b760426c5b90aad82f8b72a45d49e8c7a8a8384ec8f14e4f43b4a90a728a1a2b68a29da28aa793d214c1053a0eaeaae08f26c26c469d21364e85a9622ce5e85a54f0548b523d5b31429e6294e1592ce998c988f0b92dd5b06aace539662b20bd2645a8d9b2e18a53aae0a755d730a08992c42f4ae88d2e46285e9452b5670b10812e42e44d97a17a16a568bbaba62ab6838ad8ada822ceae99e15b53c2b65994f26459ca70478b35dc5dcb4a9e0614616342f5b3332acace15a614614bb8b76745dd7556d330a717d53c2755b2ae2f57930539)
(br 84
(k 9 16 0x6e40e6264dd1825b89b36c1452645b95d3742ca37aad8da3744cc2ceae86ad7f56c8f2cc3749931407963c57a8267863d6914e54c6755b2ae13d604993053904ccdd514374b393a18a3745a49d52c39431272a6214e2d4f904d9ca6e81fcf96ac2645393aab89e8c7a8ab182e44cd4559c24d5714e6099617a14533ce518a2f25b4c10c528a0f932d572c65a85a96e0b31bca4837ada5142ccb73440ad314658cf0ad2e42b45b9a2b48629652ce9ca822925b437467a8a76a5e2c62c65c83395f2cc3b4ab16326c26c59aba2bc54cb696309b55c61456a721da1569a89a92633d991352ac1e44e93658c5d132ae98a2dc2ac6797a0b1062ab6558ce58c2ccaf3441f4628ae9266e86282749c899314599635745b89c97a2c6689b607d15a628dd35629213226abdaba4cca293a0f615a28a4c8c489963c931b60fe145264732dd6332c24c57d3d06792629c59aa61a231e769571671dab886ead2196b9863c9358c5b55351424d5b30507)
(br 96
(k 8 16 0x13a5c96e04f956a296329e9a858cab0b1a6a2daa294f24c55c8d27a17b27c9f10e1ac9f244478ab9266d8b09562cced09319653832d572c24c86e95f04a96e27cdb11a2c22c26da6a26a558af99630b021574ec55d4f14f2dc16ac68c38ed604345694f41a23b52f07056d63cb8aaea285156d5d4266b3963175326b0a6a42849859ada2bc36c55ccb1fc2664f8cb14e27a59861d3d24d5f13b29e629e226a1ec47827d3316a2647f15f0314ad13abaa66264768bc8ed58411ab0a9e2f22bca7aae4985a432d5f26aba9612cc5a42e5352ad4b18515917a5b8658c28bd2dcbea9e15e2dc5996a26463c5a57d18f56c5f4bca9e2d44c98a1692a66294e2fa5e4a28a2b1e1665d4285732f619d11430aceac85696a58453853aa60c25ec2ad772c25f43145caf229d4f4d539)
(br 114
(k 6 10 0x33c6d8a5926af9692ee5ec5ec7f32c32c32d6957c575355842ee2d4932d4ae9362642cc9d52c59d4532d7504d84d9720af9269896a658af0f905a9369894eab8344344cb57d2f)
(br 90
(k 8 19 0x1932fe74ab6262979360933a4979662dca494f14955c98b0252c41cab9e228254d5d1572ca5753915d06d31d5b15715720eba94b1073c42555d0f94e425e6393956c9b12f15b4e42725755b2ea8395628254c15b24d5d14b5f4b29d21da2921bd5b0ed54c54d075d4574366adaea5f4b2a722a62b69ca5e5998a12f56cbd1c60f92dc2ea7ca5e2cc5744694515b2ad073442cc2be49878ada0b356d592344c48396e6a810aba9450c54e52f0afaba0a2b56c08aeac64989a8934e457c6b0f62ad070af2be6a99e0c79f29c863cf9604ae8a296607915a428ab07d0c52e43c8408f955c9305b8fa14e60c498e65085b45e8fe2e42e4f92643e452c98abe17aab9852ee41c9b5d423c2ac478fe07b1fc5593613233247b060c54c4ae8c70f12042eaa58d392f306c09f241c9358c57cab95d15929657cb328a1023f985274cb)
(k 9 14 0x3745d4c5058c26d933745996e4d5450dd062862966488b70629661ba5b93a7484e8b309d1665b9aa09a9664e996ae84c93503e89926d7509b2b62cc5d4244baaba338ba8b395317556cb315d33c6e8f2628214b3059849af6ad8f25b8628dd04c9265b81f44c96e29656c379533144d9664ea7215a35431c6a8429a21a26e8bf95753cb726a16e29e6a86a8c718ab486a8c552c9d0e90c520e03498a499aa4e813b64c9d2c213aab9ba09360d072dc09b315071073543a4af99e1d259922ae85b8a095d33c27614eab98a83850456ad2a798a18a4d8b114f2dc5e8db3e429e4d8638bd4d40fa4e96e2ae53cc50bd264dd0ac89b5ec575350b3aba629669c95e1750ad16d41c41d751d25998a3540865997a15910726c2ea838ad57ccb0b314e17a2ac564a7234d507d05d5412ba658ad95683852cad95f4ccba82047d12620e1a46f196ae8a72ccc527424c24c8d05a49f2f64e5411070de20eb4aba53cc51391aa6d82b483ad220e599a25785e8ad2620bd5042b4be89caba3698a15d15d23cc51aa32c26cad2cc3556d31cf1))))))
(br 92
(br 162
(k 9 14 0x15e2146a8a78ed3041f49c98e18e4e86a8cb29e58c7b31c32c9d04e533136639661b65787698218241c3052f0c12141968395a0c12cd392a416613a58ccb1c65491acb85485697619e34442a5e152166978bb3042dc4d87c976ba8ba8ba9826586585d9821a2baaae0f22445b8bb08d304d55b4354b682b5930c1274e905a9823545b59314f5dc1965aab633d570cf13d13a598549829ca162c62da2b44ea661823b4c11222bc4ccbb13a1261969995ab395d0c154d0707c96e29e3b4c155c0c0b6ab383b5675e4c10c7182598568b38a9af27695d33d394d42b45d81e44c80ba59aba5ab2608f64c9d3a42b4d516d11a59c23460b260993a4608bb2741f26584e9d235460b4a27ac08538b52a423c74abaab82da2e89564c16a2659312a4e850499ace2eead84caae2ae5a9762ae54c9e8ad0c795a4ab020ba1824e8ad2a41d22d4951aa33657aba8382742753d11a598504e933c59c2349aaf22e69989995253cc14e4d3)
(br 157
(k 8 14 0x16a2a46084284f0fe6586295e548c50e532c152b191e196394b70b729c3542a4d12bc2a413a54996394689362720be57963306394db1cc20e6d8c154c16141cc5153354658539825d842cd518a0d51b69f8af0af484bb0db1964e86d93919615e6895214e302a782aca93b4658659a260853cb70b755c36c559820fe65865a5e7290632616ab68ed584585810b08d5634c0ab29f8ac8ed4e41826acc3a72a996905db0e0d998a5a8910c52753f0e920e354af09b39411e629072a55d04eaba2d432657cae96e728ae8cb2a457cb08c2aba9ca820a909ec98314b5182218b49392ed5b2cc157564ae9aa2ba16627456d5d584b7098aae5a4ae99629e0a923c53aae48411aab93d60453d693045f416e3789109115756d3f05d9665aaba304e90e90be2b226464d5d28228257d9708f16e539661852ba59ab626a15ac298215d13229cb32ae53d7d4e4d3)
(br 152
(k 7 13 0x9f9632960bd505072ae2da4f45f4bc935282658d51415b4568cbafaaf8b68af97927e34d0d56cacaea135196b6862862a6a34d7527aab8605631631c630269aae53cacb1a5a8568991632ae5a82d54b5e45b4a5a6615aa798218228215226ca7aae658ba8850bab4a2b2c99572dcd50a9058ccb24d5f4bce5)
(br 172
(k 9 15 0x32c2ec2ed5705d8db16676b02608ab9ca20e19e2cd25574604ae9691ca2164d45a56d17660869a0e9982144d593304aea9e12534cb19810d355c4e8aead215d5a45a4b33946043b468aae0b890a2ed2514eb49829e890841c6a8bd485a50b32ae34a6a9ca1a55d4b51950d53957b216c68584908b5635a52da32a5b486aeac981d29982ccd12146954f6342cd6d2ea6082d4a79a60ed584ba9ca31a3b4c160441cc996d2ea1824e9950d52d4769762225d4ab87287498e5b8af936157354888c28d98ab96ac09d21d24357534c5d56d5753f0399962e64d857a6627e7184885785791a5a89d1ca31a609660cb24c998fe11a15e5993f0579666782cd612ea55c768b1afa60824ad38c2afe584575112cc9b57c05995eaea4a0cb2cc60aea9aa9616633c5d84d84d96a16a768bd5d416a2ba599aa36d3f15d17a2166a89f9b62be1a4b32bc2f45993a13a16a5983c9da2b64fc3b4b32dc2dd352166381d25ed4f2ce9f859d5d33c15b2ec53a1a2b629c8d13a59833cb308f0cf59c136ad966928478b34cca797a6989e8ad0d34cc5b8229252343b46f5671851af2b476b1a9a84e88d26aa792130539)
(k 9 15 0x4e96915b16952c0c71b65f49d15ac2a722729a8215815b4c11850e56341a65853910b635412e20d34e42dc9d09d2b5692da1aa1b64d8749a111f36c499a6122274c50d32dd5d18119358416ebb9a62b6b4869ae260a7e0b492164ca5ac232c52c9a9692da6086d8b69a6ab9f218d27eb693d1ca2da1a221aaba7e0ab4bd3d5a433c83883b12a08b0907196274db3e43547b2dc2823e48532c32d5739427e13aa0aea5a828283ad25482d53f13f3b42d53d29e60b4a2da0e509b2d4304ed4fd6117556c4455313553c0ed09b63cb55d5410d525e0e6838c12ae54d6964c0cb26aba96a394548559352ea36c1969a926608548549a23546094f5a54b02aca79330a93b56d05596a12a394ed5853f0c71a626d530c4ac2a5853d112c20b696a60aae14b2d42d55733d350728a93b434c34c6598233c8396a9eb021b6136638d39a61266a85a8e933c0db56c9f9522bc64c679a62741569f8cf2d5110831261ec4d95b2dc2a41365a8e51523d9960db2a44cc4c84792a2dc9d0be9265a8af15f27a4d8a08a932d0757563)))))
(br 152
(br 72
(k 8 14 0x1652be25e41d6d4fc2e6be9632daa48c495f0e3136b1a961c6ab856c2ecad16d55cb51573944345f4abaeac083150d0d5222ad9592d4ad0f105a9e26aada9f8728d55a42d46aa8aca82d4e90b53c40ad444d33942ae5a87498e5d841cd32f45d4ab9852ca1573c56d10b16e0bb6b56d514d50b51452ae53982c3833abaabe5b4628b685698a3552f05b545354b70f116d3545d4c515f2d258cbd41d410ba8ba8d35142eab696a6a86a96e20e60852cac95a514e90ad069cb317662afa524b6a229985a9450f128a64cd51451aa5b872a220ad444c110d55d4f)
(k 9 17 0xad2ec638639ba25e062563504bd0ab94e0baa098ab49112a46045d54502b57558d4b13f2ea698c08a2afa27a65869aea1a65d9d20ba897ac634d8132cbd0569571e42b54b08682e9763c8be8ad52d7505daea508a597521a4c8a59572225498a12605132c5b89917aba84989916e2f4e9175444c72d40bc9412b5751572d41265395265860453c8514f52cad1622a51139415a4984998a022c22d754bcabaf265ae60979165684bc679165e8c50629d22829798e25e20ea08992a5630b689a886394459570a118f2e6388995d4cb18a5a8ba89916a18a2d5072ccf10af8afab257c88aea6989797a33c58cb6888abe14f296be96d604c505babe564d5042847b021264a9a6ab96a10750450488a962f2ab8ab9bab482d54b0838baa964f8ac96a9995719322255d4f30423434cb510b1a67485b86d9824bcad12f37410a2d4b72166a860952a2857cb309799e5489b1561aa2b4d33941752b25e8a0abe7487498a30457ca596315f36c5b5593541763999116a97871aae3121d2bf95753cf12bc2ec5a8214d517d3a4d30628af9634bc2cccf0c9afa698afa0e1a6ab862a225ab020558af9571cc4454b12f2ae5d98a2f42ae628bd1d2698d52d5750978db15f3742b48398a20eab9112a46aad204696288834d112a409b31d112b429cd53942f42daa098a0c757c5d4c50c52d4e90c555c26c67852cab3152f0db0b6966468c2975314d53c456c264af8d30d329c16d34ca7126abb0e28a14b2ad631a6166af95b2b24ec34d575e426a558499a655d4f15f0ad31a17abaa96564b69450d353d3330487))
(br 87
(br 162
(k 8 12 0xc10951826a8c19333445fcb19832662665d9ba0832ac20c83a6624d970cf0b386eacacb8599a29795706eb2e9c9520d12dc34507214508a7166234c110725e6e837468a5e5685d8b30ab2dcd55b430431c59ca79790b3374c119e9c83e8cf1332ec2d46096683a6a0b68ad5d42b49c9666a8999652c653cc10b32ee3046794f3a408b284c10a7106678e31b6aba160369a2838ad10711e2ea264b32ae6a82b4b316a9c88383689b15d254b10952ba4f4b504793a598e093d2b41bccf3a4d3)
(br 157
(k 7 12 0x3043146aa16060aae8586294e6eaba5dcbb29e1971fcd164c830d116e3043988f36c17c176ac84796e398b095905d96eae860a9e418564d11073141ec585072dcab04796e6db0606b36c16e6d8e61b64d8835cc36c2d45fc839a25e5592820bb4bd49053840a5ed9897976af87484cb2618a4e48f0b998a60d07159197234d5574b31930e93e4272748d513923cb308f14e2727c8aca7e2dd610f914f1f22d4e955cd3)
(k 9 15 0x1571610305932ccc28c99bd33d7b52c34d0726a163584215570b190a2ccc108548420e9f85b49eaae42ad25e40c12ea59abe4d54b0bc855d3d42cd520e789a20b54f43446a8b52d2ab8dd2ce05a9ca5684885696a1711e4b30a7264d50ad0ad59cb6842cad0f11072aeb48b55b47d091434d10d13753f65452c5e8166a5aea5a8499731814f452c9a9666086a85e99e18f4d4698d50c1ad24297a5dd5f0691aa5696609d354679d21665a8c18c1ace14236c53ae61aa31cb33053949419e57ce9374679a233d110cf16692a961665fc479aa2c65b90717329619e718d355c67459a1634c5b9aa62d573064896a6986aa16c98cf2fe748358d316a16aafa222da83a7e1423d90b284cf1ba2f62f6af9666a84e8b32ae1665a9d20b31a65a8599ba888354b30b32d52509d30683a7a0bd0cf0b3344b549483a6a1661364c83e8c98bfb6659869ae62be479832f42cc4e85e90a17a468913a408b244831c629c4783c9661ba4c9aa0b71a9342af9ba508718b330a34c6153f2d539574326c594b0d518257cb68d34441ec305934942d442d931ba304e906155f52c8f16e16d3042ba6993a838af82b4c11aa0b7614dd5dc1aa304b315f3746d8d35cc2f43546091a1aa2fa608e799f37447abe34d674e5330d51a211a2fa6284185f5394cd0b047a6611e1acad3066d86296d14e11e569266082b45581b4ab5f42ad6d3059313306288d2acc15dc3445841f4d542c55c5b97f0b72225598a067216628c115a498c196d36c2fe55c24db358c9b15916a2ae3a50b38c1320a7434629aaab8e916e69a7e2722725b8c10569826d8628bd16e0c54e5570c096a749a67c87193516e3144989b3754f)))
(k 9 17 0x56952b189d10716d3e4b51691f2729961d22b40ab8fa58ca9176ae94f32c5983b4539765b9ba15a29e21630e59ab60ed2ccc3ae626aa9a720f6272274dd3a45b52f31c272ae8549da3a416d2eced2b42a4749e204e4793b4ad1521da9798e2ae7299e2da2345f4b68ba1532cc18f56cb32d5390f932cab82ec1da42b26079705392b44e4704ad2742ae4fc63c49a0e9e84e8c9aba4a89c9072b4b53a4d30b18b116aab8d314b2b45b85b84294b2cd2f34416336c9786ea725489d16a1ba728274a9045af2142569162f44e9413c4624b0abab187c85ba0e5a8d285aaba55ce532c30e1664e95d14e0af9da204850ed2b553374bb0b703b5531e5391530ae8f2599631634fcb50838979665a8599734e48b02fa9ca5e102749071962dcbb2742b419cb30b323c54c5988f4bcab8ab996077574b482cd392baa9a0e548a98ab15d15d2a6838c988b2b6478ad2cc659e26289785b8598cb574e50b32a44bcf13442ba11e624564a297d64c4fd572d4e90ed02b96a74864ccb96662856cb323c2647c97a3e61666d95a9c89c996698599571630852cd2f02d4a72cd0707883a4f157423c5f4b52822c2574be9da9c856c45a72549662dcc503d96e2b22c65a9566a8344ab0ab2dc5998215d14e4195317f1392b42b4b4a5e55c2cc991aa0ad1da59a0e4d44fc4196e62854ced304bb0ad20e3544e4a91a220e394b70b331427e57c832a609921cb32ec2ec5987296e264a78d1304db0326ae9662c40672cd5d2d41365daae7485691e0b33a4b708f1d26082dd572b26a8ae97b0e915a18ac085b9669f82ccb75a460ac21d20a61da3385896e5985e85a9d24d85b8d529c19cad8a73147c81daad97715b65c539664782f4ad14e2fa628768a72ccc14e4d32453b)))))))
(br 113
(br 105
(k 9 14 0x429ca2f4514214b11326a8514e9085354214b50852f45d9220b1a92889572a408f53d0b1563742d4a7aae86aee4fc235570871aaa791e19617a9c8a79aab3a4613e2ad450ad16a2ce1aab5a8a58c2b50d0951622b4e933c14e5dc29c43abeac867945246b39661ca15ac08538b50b553c17a5a89f19eab86aa8a428bb0a4a2255ca94c4af0bba620a957c57d3127c2145e85dd7946c59caf0aea8a504e90b28b395eb5a726782bab389caeeac95f08f2d6ad85695d5242d4ae813e4c88f2f53955ca7a46898498bd12344465835427a6aaae6786797a26a2ba9c8c9a7a53d23164302ae85598f12355d3f3a4444468bd2cc32c196c0ad62f42da498bd19eab8ab952445312e414933c989a75ac1262bd3f27252465abe11163d53065a464c54f04795657c2bd0b13e2a64c49194f0850852cc2bd611baaf90e13e4c4858499315aca789f94948ca994ec38678514853542bd3913923c4e5112921532662a647876a728891b13329e6a90e05aaca5acd509993e33d110b346c7709f32d770dd24633a5d4244bd05889129d6512332cd50afa7eb082bc2a4932b4478bd12332d3909f46c5dc13ea9a664c51159c5146e8bc85f8a7146c594533c27d4f17919ea4821c5249f48c8f09312527c27ca709313e13e3b88694f08562c4f94e6a8869461923544989f23d3f16b2f2093354b512353d3155ccd)
(br 133
(k 9 20 0x1415d4bd1d235464cae83789353cac8ab9b615a2ba55d593446385dd6b0a329c2fa5885a935235575e49c95f0a362cbf85a85091aab8658f9aae3a57b0749375fc28557196d98102519b31f46cc8d07d145234a118136656ad61a23a4234d564d590ae9425e4514e90e91451f450aae31d6333c2ae5a8ab9a211a6a855cd529c55c65a9e13f0774e4a79aabba4617708515a63a5e18e29ccb1453542f4a94c4272574bdab204dd9d5749c8bf8a308d64ccf5657715957c5d497a8a5995e0d11d24286582ce5399672a9e15753cf115216a282282788af94e2b6524504ad85e96d525752d52f0bd0ee2d4e94c439432caf2ae14132ca91571493a42a4cb2d45acab94e1494bc6042b4af5acc75142f4658638b556455d454e4a50c08749232bce50a10499920ee65b025a853d450564af19658c770af29c2bd573025a8ac857a9e7290a17a27a2f5574e427a978ad1964e458c58c852f4c70504cb15ab192527215eab9452a4b90b19e21773c5451810c0acea28c0ac6478aea4a2ee4c8a28e505799e4889b96a6a8539960e558c27c6796a09195ebd8bd96aae8659e20b515eae916ab82ee55cd52bc5a8b497a31d390ad0ad58c58ccb2a4c30a116b09f5647d04f8faa786794e18b55cad9630bf0c724d6b09f344316ab8af29c14e2bcbb8345755b55718b2eeb08abab628a18ea08bcaaeb19469784fd6d2be56c4fc5056558c5dc29c61ace0a35956d16558d4516b29e0a52bc14a57942bb827caf31c0fab294e9c95a2ea604ab9770af96667455d8b051aaebba7258c58c0c7595635e45998b50462c57a9e928a782cd4563c2445f86794216a3b84894eb285187282158b4fca712628557029ca32142cc8d0b1262498790db284af35428228c4bc0ee52a824998e28a53863aee2eeab8bb857aae29d390af0e529d4f32ccd)
(br 154
(k 9 14 0xab94a619e219e5e8c09570b13c4af02ccf12bc0c25785784c986c097a18624633caf18b2e5572d5251750a58ab2d47716b0989775d5670aeaeeb09ca067952b58bc861aee1ba5dd6b0af1ca5accf59d450af1975d433cb5a8a5382c653cb59b6728af9772d45494531c1ca58ca91760cf58ca79452d4988b118f6244f99ed996b14628466c9f5dc1527289f08d33c58a461325ac5aca92c66d95e24627c514cf2e4344458528a73942621c4e51312f4b516b2c648c624c683f97a9885789f5dca930d5732c055ac6a5858d4b30ca9898aae14a2c26ea9e2c6549ca0675673fcb69520c3264589ba1fe59aba8885281f4af14555cb1056986768599721535d46ac5adbd2eaac8cd8b3aa657cab821cc316a33a63ab29185d5591592bc2d457a26678ac857ace5997a152152458b08bfabe57451454ad6302514574a955caf0cb0cb57444cbb1861622645dccf0a29964f8b590e2cc5d83395710e2ccc32bc09f132578a51c4514a931c7937539)
(br 84
(br 182
(k 9 15 0x928ee2822ba9f9452bc4fc908cb52446c6244c9960a333457a4aab82f4ad053967514b199613d32d570b1a8254c2bd3f03b96315e9faae32d256344f4575494441dcbb8a716928a538c91863b4688e2242c485799697827e5a5770ed6352f2b4624618872ee1455dd9d0b32b51b030cbba7aae8bba928885a2be58c3c490a92444b397729232cff172ae8918a52d22e5570b50f1524b4a6224a59c33ca726255c2ba5e9729f859cb954c08b6f4b19575ac33cb18694d15ac13e68b0e14a3448b14e2e45dcc396a14a33ced4bc14a4f8cf0a53b433d7746d45214634c089f886ac65e8af0bd30c494262b5ac6658a99771965185e8cb0afa4a5795a2d214961d450335655dd3f1452bc514668b3953604d08c0abe0cf594af196b1a5e2c6302af9690a499e5dd5d2b60cb17aaea82083674598ad4fc284598b596559cbb8990c319e2959d5151b066a9257c525630cd54cb4a226382baa48604d2845b3619ebbad6a29960cb5142ae4fccd1fe10a5794e10a5246585295e2ceb19a21c5514ed4bc14ea48b39572ca2d6594cf0a50b599e688ed4bd4546cdd)
(br 203
(k 8 12 0x1ecb931c186a58c5a921964954133c2ae524c32942b422224ccf2ee6193f1ba57815e18eb1996b585dcc30932bc30c528b595e2eec799e8d8b287d33c6e8a555c5dc528c359c1f4ce8498a521424cad2bd2f0679ba30d395141635accb17a25e1165ad453245745e8cf4e55b068a5e16359ccb51432d410cb5245709caba525370928cb5742caa29411495756b0c9a8a4e49face27eaf94e7f814a33d67514ad85055d16b514a59961960c31323c93e093374af55c28a6e8c705198e1dccf028ab5a826794e8d8b294b0cf56c2f5570679baaea7289857d3f2920dd59d4529630c5251113331c2faa496531e4456b0bd0b514e678b916b1b6578c355d31)
(k 9 14 0x6195e1ba33c870ee645251965ac5097f2f263823ca129511111524c708d93e6586795e668c35dc2bcb28b291e2ca605251395ac59c594a74444e42cc7717f2bd770a730258c58d7732cff0b48a4b0ab49850c929d9d06eb62675651692965257d17916a42a5e44418e9f9572c6b5a6204faae296578abac629ccb05d9655a4c08b297731aaba5e065aeea083755d0cf5954b46d131650c346c928c78ce56c9f18e8884f94955c9c91b09f494672bc27ccb17712626e292ab91b16732ccf12522255857c9311133cc758c2be4f92315f1395dccf09317733c33ccb272b589c8cb55d130bb8578cf55cb384f55729ccb0c327a1caa4a2298819ab284597a19a374af2b45245dcb3a960675dcb3aba8884c549282b589c8a58678dd4e56714e6582d2b1a8214eaf95d494ff5ec50459cc316726e19663d410a1524cf1674fc2ee434ab9372ce6795e374282b390d294061a7aab99627e27aab8aba9252c17a639630bbad265a820ab996528b198131cb50ad29661a5e31a395114c427e2ee17a9baba92892a8252c5754914115b524a5a5e16656c5745a4d152c59ce517714e2ba68a9288859c57819d5b61c33c53a7e5e86798115e444659720bd52c5955b2ba6ea727f82bc246a58c79774f55714958ccb0a49ca2aec0861d3d1a215ea0ad297831d5b0abad259ca50ae98e5dccf14b3751b0a506716b2bcdd1651ba1baaea369ca26c4945)))
(br 175
(br 56
(k 9 12 0x1571573549f855d3f3445985e91b1572ee2d6b39aa678e92bc36c5ac27d5933ca7813eae9ba6584a86d1572f4564ad30c33630cbd05a58d6054f31d390ff2620c34c455d7715926263a965989f14e2ae29ccb13131c31c6795e17a32cc36042bc89a36354a718e2466588993f55c46c48d5730d5d048cbd2bc7fa725a8635691632ee2265858d52cba8c49612ca2c667575079634624ab922578b5166aeba2063aca5a88896622653ca714910a53c9f95e2ce2f45a8439862cc2f46198ea5b522962962b45386196a898ff27e17a18e658c314ea7b021aa2ea604a518130c5d4122baa96604bd14b10a598c08d517a538ba9812d53139419ebc86749f11aae8c6ad614e2bc63a9e15e244a511c4795e11e5a8a155c2b42b4af14917a598488ad284870af07f634a7125272639860c929c16a8d9861862da689232bc2d4cb44c141675752ae15a5f56b0af2ae1572f57532c0e56746395a08b18631c53b3a5e858cba97a2b57d1752d52f4c4f1)
(k 9 16 0xbb334394668a506d3546e95e13e15e458cb33c3345286691327c2ecc30ac849a626a82d4d548c6e84999a30c3346e97927caf09f08b2bccf55c0d219e488728d519e4295e2ae2bc2ae2bccf5741322e4cb604b517617a0e924a5799e7884f8b90ff2cc5d827d772d45dcab8cb16b4bc7f8564d524a6795e023c435dc9f1262bd87334770cf16618710cab91e3c8c396613e5c85994a2841aa4f95e668578a58cd2cc2bc4c97a15a619ca0a117a55cc30af33c1665dd1b24a669e24385985c9812d4578678dd07fa4a0be8d8d54fc1764285da222224bc8d966332658f20852ccaf334634294acb4a0f221448b020f2668678dd30a4fd5d39416d46c9e90a26432c46cc32b4605251314bc4fc98aae7894e06e95e2e4a78579869c86486799619ec7832d8130cf10cb19e30ce512f0cf4446582eedd9964f832d4b63ccd17b3364c4c313eac96d0578c323d7705295e30c4f8bb44c2bc61ac6068ccb24cb505aa265d82ecdb0dd32c214cd1a22d4af05291e27c4c8bb96a6188eab85c85797a1ba2ec678c34e42b41662b4855d4b18292ab939214978a7ad6578508b315a3d99a1232625e8ad0cd15a344af0b395e5dccf07b1326184c4e915946c9c966788598cd17a15a4bc2b45e9d2264af0ad17a2bcab9861312bc599727290e17a17a3c4272748749e2678cb159374af0b91fe166678cb0cb2bcb50579b610a678cb1727289885aa2614a374af2ec2cc4946782cccf4bc226978af27c8508f15e33c4fa2213127ccb3347706e95e2442625e8b918632ce50cb15e2626485e8af0e532cc33c43945c87914125e196618bb5accd03d89f334988c91965a94e3f8c7))
(br 182
(k 9 16 0x85091922ae836c2952f13e2cc27ccf21410a678a5166489a2145184142a28993025a42655d214dd0d106e8ad514648f225e5acc39b91225a4850af28a13f5acff186909760855243fcbd15e1dc59450877292bb8cb06494a48c284cf12330c86aae2ee32c32c648c355d312d44fcc78af25e1634bc4bca490a58ca7a4a674ba94613f4bcad097a1ab0b0e15d4fca796517528a29214627c64aca9fa5ebb8bb8bb95d14ea48bb8a753d111a732c2b45dd750af27e2cac38a2aea2eaa08a0ac654d2f14f445670cb0cb5840bb27d2f1632842d4a514e25e1a2528cf2bc8504989794a29c2149f4fd250db14a27c494810b514e648b9085284a317926253d1155ccd16b0b3a9e344a52ee33c2f41c4a50712d4c30bd06796a578c316b0c355ccd32c36c6582d4cb30c9911b2b432c29557494f1033c4fd2317a48aba06e9961aa67a8a2e433cbd2141861424295d3745ca421fe30c1aa488ff0ab92261aba0ad3746586584f90a55cd1057b1e15eb59aaa29761a20d1214ab8bb2d66a8428cb48455c48c499aa2925e8a4996ae85e8991962e5812d427e1e42cca10691491963c93e1425e8cc89f90a68a5e13e15e678c317a0cf244618792cc27cd146c10c1e45e90a0f24bd771672ee1e4b33541a2358688675693023484f8f24789f897aae5058b0bba82bc8bb96692829c37461aae1a2575775246054f1535a5111491662922d6c395762c2bc5dc5396633a1e48f0a718f55c55d69302c5a7eb099a19e0cb99eb597730c15eb599618915e65aae12332c32cc326446cad0c31a229e32c21557335253c48d)
(k 8 12 0x8895913f15d52d231ba32c444928ab1230ab4946aad6668931232ee2f44842b4e519a338bba6e6182e489a462ba578f10670d548c5dd1123632ccd0f119a2d42d43352319c9b9864f85d86195d4443d9114dc4f84f8ce1662ac77334374494cd2d6578e90cd0af1dccb3fc15730c21455d4b2bd212d2674d51963a4354b50e94dc2d5575743fd412922eea58ce2961da428ee2ba30c604a5a62ab8bf96115d5acaba6e728ab91b1313a4f10ab8b5a6e142bb9aa11b2d485334cf0f12ae52415e6aa7e141292b595713d5a491a261964946a99a2ae9881ca658c095e55d6b53c125214cd3fca7)))))))
(br 120
(br 109
(br 154
(k 7 16 0x2852330ca9ac6142a7867852887052a9e30ca10bd2bcc10a292313127cb199748cc994534e4c56d16353cc126c2c6609312fd570618304c348c98aaeba82ae9895927609b28c58c8753c55caf2a615e09b55d4f15329e509866089299eb58548c107d1520fa6181f4a91329882a45095e6789e982ab8ab828d571826197a152304c7026caf02198698aae2ae6093a6585649d09d5f45d41669daba15e18259c5988718e61ab230a3054f2f539)
(k 9 16 0x7b55c678ad0bea7a0ed55d4530433d1b09f865a827fa4a0c13fc3fd2519644cab8658c12f46195719631c58c9195e27260a9e15e2b42f4a09d22ae6582f53929e55cc144c27ea486096953ca582f45698e4e49b8c1196ad9fe4d8574ab8aba7232c5a4c126d3b05d49b0cb16326d6b31cb38baaae98b122ce27e524a9a3608515e284c111e2fd5708715e55d2505795a6381ec578ae15b5acc715733ccb0cdb4e53c618218d127c48d5355c53c9f98e1a2ba9822d656ca784789f19eab8ab8c11dccb0c304f99a2bcaba7e54ca79414949b06096b29e1dc53d2561c54c0c130d5329e8d89f8b59824c8a78c315e9285993322648ccb59c14630c4fc6795e688a11a70d127c2854f1a723c5f98218924660834ec99823249f16954c304c3098923304a78c328c9b08517a334214c132d571fd6d08993e17a5ccc316b226244af08d93e23c65847b0e30630e53d1f19e578678a09961ab53c9f17616627d8704fb8630e899232bc7f14f1233a43353926c7714118513647cb31853043345fd6d30247c4dad2272918919334fc166304548a9976348a78cd1732bc5491327c3a5410b335410ca5986b390e13926c65826caca7a4e4c105e55930c31a6195d4ec65d6314907f32c5249b5b52309b2c69f85b4ba8b697526cc3065adab5a62262624a999eab815e4c51f0af1ac47c9f2b45ac4f8c315e19e4c57f2842bc618a523c0a110caf32c34665cd3a4618958c930e927a4fc9cae614aa089c8cd54c3045093930c9b0578cb3029295263abe1d24e417d31a7494f294668c30c311e6a861996b389f8514cb09914532caf186b58a083e95a3542823553126461aea0a2ad64c8b59866085782bd87514142b99869c98e18329e5acaf0c130c4e4564c13353716d05e5232d20fa6795e1a252827cd13055908311e48c23c9b14a6185295b19e2da30cc1514246304af18627d4f55d0b))
(br 103
(br 152
(k 8 13 0x29c838c10c7946146bb89355c6a8cb07d20e4bc6a89e96d09e946ab96a27e56ca285189195eab91aca8b98cb0659635dd450c4ac6a495909b0c535465a960e22a4518cb0cb3946a84d49f152608af8afaea31ac497aab986186312b19752963545dc619494bc6346699d0c519d2ea6256d5255710b0a95f458c54adaa2af21965b459d7316d196b182da46887304b18e50bd32c5b4a930c5b5894d5570e517d17d28c5f4629d2152674cb1f4394ab861862a5e42d750658c7615632f42fc4d8578bbaea22c6256332d6d175335490b6ac69fad62921526582cd670b52f608d30ccb57cadb86386518978b58ba9d2518539aa0c357d0709b16b14e61996d18b68634bd68432d6b0a319641d8f58d41)
(br 127
(k 7 12 0x15d2be2141ecb98af95e9f9410bd054a8a509490c12156b0aea4a5185145e94224630ca915d27a56428cba885524a294e15250459ca0aea3b8234775dccb18930d6b2e6a493d15d4fcac8a093f2e629261abe53827e5989b1dc26d730b332d7746c26a57ca705197a59828cbd1824d85e95928446c24cc1146c78538c10a72d45e9969c84695d028cb1122ae88d3141662f55d57c0fa2c65888b1975ad4926e1369fb1216214632cc5504e9)
(br 162
(k 8 12 0x28c28c65aae07d32cb1ad61862bccea0e14a27a6197d0c33b4c10a91670c355d710af3442a43459d2944d88d304c886096a19a294608b596abaa0e1361862356b05195e2d661aee658bb8b8b1e5acd55b42cc29cb11422d63021424e58d2343459d2fa2d65dd6d30415e558932e60a115ebb9462cc2aed28b303e96ab59861663565d4c313618660aa68385786747d2ce2c56b0c30c32842ce618618fa46858c618fa4daee65a6a2ea3a4978cb1862a6538618bf064d972bcb983e9961932bca129d6b0b58a13545cd3925e6386189790a1866a8e9196b38ae874857ad64d8304a12d432cc313f0c164ca755d0b)
(k 9 15 0x157574b681974e4a720e55c8d6fc12a5989303551b1d24e55d0cbb7eb591aaf8bd8abb7e57c196ab93915741d2327c2d41c43e96b344bc8688b52723a42da5ec8d35416a9a946aeaee29228cbe8354a71822da5a9792341226a8345572723a5954f45ac5ace90b35fcab84dcd528c29ccb0d54e55d42c304624b58e20e2bb828d231825dc870cb42c65cb397716b32d4104f85d4bd6ad410a1304356a0996af8c08c1142126ab85ac489ab5d53541c6a8c12ae5eaa617f5ccb3860abe15e2be5dca12ceaba7a15d2de83857aae2ae41d75029d975ac26d57038936afa36a48314548c1136498a5ae626a4f55704da0ea4851851aae17507d1c49b16d2fc504c541c314d5167304bd04953d6045fc60ae61714d4b6aae0ed2364bc60b02312b9a9605eaea2a507524a10b58b68b897aa48b3a7a8383eaae65ac607d344468a506a9665a8bc8af30408d93e33a4591a37a3e9aa08b2349e98209f304ed284354674bca0e30457483abe071182ab84f55f35426a67557292b5850850b3a9cb7e1754d48d8b3a723541af28535305532f422c4f4a11793045a8508a316a3043f97a65ab2618bd95f0c52be50841d5f10a20ebd8c126c858ab8c31391824684f86753930c2728396631a674d557c284518c10509aa3053742d590509762824946a857a7241cb30a116661855857507282354b309b58c284c35ec28426d6b13957461a161390a354d0718262aee2ee15e35a26c2cd71215250ba94e13612226c52b3a83a923544945e98217746d415b4cd))))
(br 127
(k 8 14 0x9291a304304c511b18a59860af614eaf84d92f4ecbb11a5d8c12ed2f2f42f49f06090e5584bcbb292538254bb13f14a8d92f0569766095e2365982bc1fc5bd6719c2bca294ece897ae6524c313d0469452d259857a465395b1825dccb34405989e95eb9a4a14b2bd2f29213e0fa4d8b99231663049932cd119a6384d9350598c12f4578a48a4af6979860a29366098e7280af2babd8369423125757309957c27aad95d24c5646255d2d657c9797a4d98e2fc060ace57477234634bbabe17a0bc96b5d4bd2ba1f49b31ccb06393f57431cba84fcc75745754f063aba99a9216631d41314e9)
(br 101
(k 9 15 0x3944ec4ec304bd68cb1a6217a4ed2323c3449f55c2164bd630c1246156b590b0bd4bc395774c448c9f31c2be9892329c83ad6858de3244689913a234d50c94c458ad23042c62c6305835dc30418ac190b4c4c72ac2ac2acd51634bd07083ae62e69893e07b5dc31c53a1659857c2b22feaeabea596d1592ba9e8af96d4ec2ad4f35441cab8bb94f15c6a8a793e20e559a29195e15e30483831c26cc107f41cab0ab1ed770609072ac5ec558f6b58838839564989e9492ce27ab19454bc4bc2cc4bd311f45786893625ec193e16716d55c394394ba92653a621574c49f0538690fe4985793e598498af14e1a24f9820a09a24fa0eaf82ec2ec9f57c57caf05e85723c53c9f31415ca90bb26c59c27d571ca3f8548ae94f314c713d29e53a468982f5070ba91e27c57aae04fab24e8a329c29cb395f2ee5984f846abe3148b02bd2355c538b305694e6089a81f45714e548218a7235073442a41825a8499462bc2d4578ae1322344e85a8388992f4234c123c7f05e8a94c4bf55c5141572a44eaf60e29a89eabe988988ab95215a60ad20fa274b329ce530c57c498ab9865ec5b49f02b91e22653841c9894e24d7b0b31025783555f1dc56430483af648c9f0b32365ac8386aaae282928c15b48d0b48c116648c4994e1fc30c538b32bc2ccab8a71dc1262c5451424e4c713e8581821ecbd07f30d5712312613e2f4498f66389195729c83936314cd)
(k 8 14 0x5146182bd454bc2b45199a4e454c4fc4f5752fe5dd3f1595b4a295f2bc5645acbd4c59d024ccd4fc3354547c4f4a298615930c2cd450c315f24d310b5a8a2fe4bd3d2bd733540baabe5acb1936355310c52922a62c66297a5ec6aa2609b2ac6a89f2bc13e898314ab0ab564af0af47cd10a496326c28a4dada14926d5f33455ca48b309f3145e82853d15d4ec14eaf8af9231975649f09d926598598a75ec8d0bd08b2f65a53b2ae629aa1162da5d45b44d49f514b18aca6e26a08b2c63e95231246a9218222c3048719758d3b1a45745753515a15a0bb1f5692a4af021cbb13e29c8d157163276ae85b5415d4c50aca922ea28cb6aae57c5d55315d4ed352f4d11452924ec9b30d07)))))
(br 118
(br 109
(br 97
(k 8 15 0xa90b739457c52c9f02944723d57049a6a2a5370a90a794547cad1451524e457d4b26cc704195208e2a42a55f2b40ca3f9724e44faae23ea28c395753c66d4b04357c9b21c23c8891f1365b84f4514a921c21c28d6b4d42ecaf91e2ae4d857d5704f53c55d3b2dca13043944dc57cb720c2dc4e85b9825096618e4e42b455caf96e5d84d9461261352848715727452c9c9360832744d98e13a3f8274a12dcc137444429288888a9e59c9290e13b2da8884ec8f28c4d44d89d91e1ba26c5c8a15b4c155c5242a51131c55c11eababe9ca462722dca282b5450bd4e4c70b90bb11c4d8710bb57c58cb72742dc2dc91136284cd16f05ba764f55f08713a17624c8f1462dc0c21a581173071604931764f81858116e16e5d89f2853513913955cb58ab93957c6056326cc10872de59ccb8ae9392c6af8b708715d58ca29421575b4b1856a8a3024455d2723c8ae8285535149f09d09f19cbf2a507)
(br 102
(k 8 16 0x54d8723c2a41dcc127c2225249f28243856c83a8a20ea48a299e5245c8c555c998d3883b1e60d3f0a50c53054f27c2a427e524a927c598a49672847b1490c99075149f26c0fe23c63c9b166838838609364f84789f59c26cc754c5d431d1b5056d060c7b11e3145983d93631653cc189b27d6d2dc18a0b321cd30f6cd855c4294f1834fd6d0b313618aab9a64f892a82060a8a53c9f15b13ec18b1a824ecb76942cc6393f20e30252c5b83054f4e42dd4908f16e9f89191355c5248984da728393e24630e3b82c64d8a511e9da0e0a523c8398ea984fd1b2ea4944ed395055f)
(k 9 15 0x6e89b31c244c51412dc57c1ed891570f6b68b6aa615f24c30ab0a3e302b6849aae4f9821820a1304ba8608ab90a54ada34e65c64c5c4c13a434c61d734e456c2da4380eecd98f34c9f2a660aae13a2da4e4c116b0c7adaa99572a4b1a0e4d84f98b29e58c69c4f9365ba8a09128a83883a721352bec38608bf55c5b45b49b16318130459abe83aa61222bab0939139294b74ec16eb693513518a2dc55d1b5744d49d0e916e0cf3a45ba8a13eab9a606784993e33833d5d1e46542b5452746256341c66ca294114554c5155746ca907b05b8f6a78b984396729ecda8a03da9ec0b122da83952a2ace584af95b27a53c9f13d0d2a8a62463d3d27d5708396b23626d8118d58c6355716730e4dc41d6f176ba85cc27d814d54554cc10ad2c22a6c495f15210e8d8c4aae72a2609f1e421c57d1313f4ec7f1393142dc59d350889363141e4b75741111e49b16e9c98e2722ba4e49b1392dc3f93a163444142b195762420e2ce46d1f2b4aba8a2f250424d454e4a910d29628a4e4a5936302614ba98a0c21269c9890cd90ea5a6a2725b45b5452a421c10e3f8c4aae9a8c489b9571844d53926c0a169d812725b8ab9132c6548f62b24fc4d54f15716d4fd8d13f5d4126a79574e44d41429aab2a58b68509524d4136cdaaea293e2f2604ba824d392964d85d4b184993a9a8fe2ea6283f8c09751845dada0c6ac69a96d05f8a1175452a4604605632ae52c58d75272afaa660855ca90a91612ea2d643a6a15326d5f3046241a54ed61504b7394b9)))
(br 105
(br 137
(k 6 9 0x5745155719e5b82eeb0a7611e9eb02186c6aae5d44ed453042f42cc67a82514aba362ae2ae9193e2be5994516e33d4917718216a16a598dd574505454ece9)
(k 9 16 0x4f8375a70c9b0e182bb95711b56c6e93ea989c8c116610a5dd1f19708515a1dd773a430474aae67829c21cc51d228247843aee11a504b74fc23c0a93148f1562ed7715a29c2c25391a918558518e90d891a8890e15a504b72cc1dc5dc1dc5991a438888c2aa65385996e6081ba9c8c129c19356c87139193574e90c15ad8709310e1232fc48cbb2342fc24d9b19b21d5b19b034b36439820dd24d5355c3321524ca462cc2ecc10c13244e4bf0444b32723047f13915733ac0ab63021d36056b3265d90e10e55aee4da760bd11f222548e21532ae5494612606759c910f25682f53927a23e30247827cad272b389c9361264eca754c29c4e493056b024e4bd16147d4f0a9b024ec8fa8a18126c11cb39761365484e94eab98208f23e60847cc10d123c5faae15d4f49d854a921529ca22bb8908b695313b58459d5918155cc104ea363054516709f21a608c517a9c9ba053a9e6081a48f96714e60aae4f457511054a22a49391612720a75745748744418a889790a7305574ed2330c2da29d3b13b1662462cc8f5dc18a91aae2462daab85494e26c548c517e91aee2ba5dcba9661572045499ea48478ab88f1525f8c50bb91e59827c8529d3f054c43966136678a98cf29c8546c5dc6284090a2fc2149b08529c2a610e9d96613e2f4408a948c8f4e411e9f8478bd09f2152309133c10a9f941153564b34941dc4d84da4610e5989c8cf09dad654ca7a462765994e19e23c5984ecb311126c2a4c521c2ac77272bb89f8b6a4618a67aae5185045853b13b234b304e88d2cc2a4bf5dc14e468b333cb7055d3b17b2ce27c166468695853f16153d8d13b5f42c25dc31454aae5ad3b13b05991ab08aba3e21458433d575dd3f2a6b685dc9f0c68b34ecaba422f45dca94e45dc19ebba7e1774e4b6aa6ba8598a713b2e62a5390a91a2b58d289f0352a468aae5d454cb597708f55c345755b545304cd))
(br 127
(k 9 13 0x1393742ac51422d3b2cc4eca3181272499822d42cc978c13945d4428c50a29752146298224a3148d1252a448cbb84298224c304b35b4cd0a71422be598a493b29c9b9492cc8d16e1ecb725e16ebb8a9085142b695f3242844bd3b292628598ada7648c4ed3f0b695b4ecac9453044bd49344bb0539822ce5985b8a2982b982dd813744f4a58a70a9334335371ba5e8668a5ae65083756b2c2a49860a933416e314cd4fc394a51351364bcc10c10b72ccaf8a598a7483c84298217b574a28b395f4e44f952132749ba2b652c3a4a32be4d428cb711b1ca2ba2c25b95f4fcac88d85baee4bd452cd2f14a28aad8c129614631459a7e16d3044bd45374574a59453a4935cc1823751b24a2ba4f4e90548b727c575891869c85b53d4bcbd0b318919a395612d609d17a3155d3a54931c31d8956cb195b2c652d892341d23058959c4e55f11b14615a314af8ce29cc314b14b5649a93d28427a5142ad6346c514c11452965189c93f2965143354113d2824e459d4b6249363c10a24c54ab652d891372964d8f610a2c23128d92614546cb323421446c5853f28a59aee2349f8aeaee564a290a18ea58c492651860986b989f8c329616730c5ed594e4bd0324851d25b8a3524cf)
(br 103
(br 137
(k 8 13 0x2a652cc115233458c9a9670c15b45ba8a25e13e4bd452d626aa995f312ae8c7a8a564af8a2a5e28a9a826a54a0e644304baabea9942066a36305770e959d4b6045d410e2198252c564a5836952514ae93628a52ccd0b510d304ba95d19a52ca30a588726c9b8a702a54528cb7214aeaea58c8d8851ca2a613ea288690a60841cbc967514a919a236a5926b9825eba91b2d420e4dd5315b4f4a598211b504cd1751223a45b8a98a0abe8daba2364bce52f40f258c2c6aeb024bca91070792c6438a52d41421e59d10a584cd06196d18a2dcb5083ada2dc6299aba85995f39549)
(k 9 19 0x2ed7724446c8896a1265ccc10bb2da30424460936a9826a3094b22c24c24cc131c3124455d15654855855aba604b558c15329283b021165d5571524841222a48b0f214124575054879091675412ae8d9115742f44885dc45b4e49a0e388a4b121af41d6b09eb028daba4945695211118e29224507574a30498a13028391b0ae972315111111265696a0a924c5e854a2217e26d57395630abb024dc4d54b11117a2853d04d89a97226a508a755c176285750a914eab8c09675bd535b4c101576049f2d6608e50ad2d42a65ea72142305774d4444284bbad62ee60af615715752cc10b546c305071732ae9c8a4aeeafab26185c8a095d3145055f0234b30c327d5f2a6ac8634df93e1826185d54918d2eaa0ac6bd862829247c9b18a13650abea984d8ab0c12848309b08dabad988384d84091a136ba90aaf8142bd8ce548204488ce6284884890a504a496e59860859af61115ec9b0a1314c30c5142504a35dc1522ae5bd110a709b41c5b8f2cc9632c20c325e0f2ab96f2c6dc86298b5cd75058cb72343d862cb31762d651a5e085292598a35dc1dc498a917a60a7e1735d55311f08533a4bc92b1a17a575751631525b8b0a92a0ada6685dd5b0c11d2b180a12a4a35dd5704daae978b18a31662e41f42acb90609422b48f9861395dc6196654817455d2f20e0fa2b659a722b6569632a4728bc8c094247cc126d9718f3264bc63cbbaae15330420e69d8f46cbf92f0a15ac5ad4904fa0eabc0225e0c59529790a2b424cb919a35610754c55c8546c9b0ad30c64c979731865aca9982e284d84884d98219a19a4d902cc8a997748468830d77525755b42ec4989c9662e62a68385ac934e428c3e8a98a32855726c1265dc176ba9428382d47108f982bb93955c2b4609395acc34d545))
(k 8 15 0x23e52852926152246ae84fab2514b904daee0bd09b5252f0a948c5dcab5b460cb1826c59a92bb96e09f26d5f09f314cd15717a13554cab93b05daaea298222208b2c6aea762ba8f88fa9216d15a34a8a5485dcb193617755cac93e29c5645391a05395258d3b0a95142344db328896109b1e4baa92b681363384691e9d94957c23ebb8166bdaeea495f16311f2a53b2dc2ae9c83c9634ecc5334142669811825d4c90638c54e41265689d95708b24c6b18147c564a1304222ac8a128a2b29c89c9453049d374c3)))))
(br 116
(br 105
(br 87
(k 9 15 0x44c504a495f4c44fd5916b1574ec8f8930b342c13e1b53f17d3e429ebea6220e9e8c2c0827c9893d16621a7cb02428a086486e9320da41c2acb518457c858b360559059a7a2d45baee5ac27d5f19e42d3f24452467a2615742c4388593e2dc6d8ab830aee57cdd53c1bc4a8db16b2ae2ac77036976438b705b8de264dd064aee59a76ae842c851632ce2d656a820bb1bad29814cc15c5d89d0dd06d1f2c090a2449903c95a27432685a7a0da2b4852d459c09a4289e8da2541bc3689f1664e8ac96b2d42d4b74fc5ad070428de6781263c93b2d613e3693209936c4f83896e4e8b13755d5146045c8a79815642d45c9f213216ea79ba2822ca6354f302988cf03f8ab5dc2ee5b9874ec4ec9307c96e302a7a16126302858c72ceb58e631a4f427a63563262a082c65ad656354f266266505750308912655706e9324f58121411a3085888d2441324e88d06f1262dcb137436c6e90b17c598a288996267aba728ae86d95d0952baa0ace19e375570af859ae64cd5d09d37457c6d95a13a3756b24a2ee5aab22e615d33c7cad655d130b295d1f2a083e50d2ba5a8379663753b0aba164ecb595f0c0b0a5746e86e96e27d77085aae59cc084eac257cf953d39)
(br 137
(k 8 12 0x4e54159408d13eaca722dccb0b98678b516e5ad654e55d139091996c086596ea78a789f1392dcaeaae1411650b755c9936c55c678558cf5956b196a2853c55ade7282ace55d453c72b0228a4295a19e4681f2b5a8a4e84f82dcb32c4314cf574043b02bea462fa0ee56956156ae84e8ad2ba5b96aa485a8c10b51870b753d390c116aab91e0dd2dcaba8a16a3942645aade16e2c41f2268772d4595414e41b461c5b9baa290e04096223d5b05185ab26439660b356cb75753b)
(k 9 13 0x1b4b110aae94133c4985ac7710e1662744998e15d5ad0719e55824c5dc6f2c421c990873242b456c608da1326e93e15d22ccf54c264264ad36c254b10c12dc7c96a21a5f54f0b715a16e22cbf0b52cce50caa9e29e2c57d058afa2b2654bea1a5aa7216a2b54504396216e12a5885b91e16262842cb12fd3f04396211a5b966ae849828a3b9921826d83b956478ab8ab96a39416ac982d4b155d451871562ae2d4b14e42cc5a86049cb0e58aba16a3945ad452723020da58ababb90e4da761752d45dd4518209313ea084293213e10a918932d5930ad95f2d42d5571772aea78b594f3042acb58db515811070b555c3256b2ec3943946953d1875f4b50baa92998b29490c99572d53d6044f46957d15aa28568a2aca16a5157d53c910b8aae5942ca46853d712925a84ca7ac085049d16509e916c096231a27ab29812d4e50b118216b5f4b5282ba833c524ab5dc36d9b0dd5ad4521d3110d08514f2b29f95363430246a7a10d32421caba7a24cc6821c58443aeec09072acb50ac8a0a624e90d5d42e2d683049d0b51763cb1a34a3e5572b659cbb15abe8cbb0216a9ea8a126276398ac90a0e65ba7e98aea514b98a2a7656891b022b28689dafa2c62c2c39812ae9e9ca0c3af25f53b4ecb59672be54d81086ab25f5730a0a764cd77095159434beaae1672744a8e095aa282dc950ab9268681dd3b4fc42d7d53d3905896e1630be9d90e12a17cdb0872ac16e888a9ae60bb21cad85d95b5dccb85887f2dd3b2cc28a4e8a292a12a24c6d95358d071730ab12a4884a8695570955cc850856054509158ccf574b9)))
(br 103
(k 8 13 0xbd9132be0b71363e85ed652be7f8910c52e4c715f2965042f6a0a265788580a542d73326578bd08590a5ca4aac81dc5785acaf22d0b08595a1b54151421644c5659304290b565732bc2f4ff05daae5c85b82c50b10a57a8a2be16ec497b13642c5ccb1ac620c49ab221651822cff2cc5243795f44c5dc859a5514af24428a3fcb709b5ec3fd5f07d3141735dcd51620933fc28c37a2662844cc51c40fa628a126c9131d5d04dd4b04dacab59fe2a631a4dca99792345ad0b5646353128a08d4e4b193d13d07f89b2964a836a7a468af97aaca4a6087f87f89b52ca2826c2b4af057b025e8c215a60415a2f49b5d485031d8152442d3722c21c9b9572a6b7857a8ab584284d8fa19726c2f4b31568984596217b3fc910b29656043ea265641f4612f411aac9222265895e216a2aba1665bc694c6ac62f61845789317b2c4ff0791750f29894a31a57545504e5)
(br 109
(k 9 17 0x1312765e8bf14a2e55716332e54c9f98eb585f8dd0b297a2e48716334e63a9e197185410b297a27a5944f4b916331c992822c655d4f61c0c23e8638bd1722cc9907d0c24e8274b92455d181181594c10dd053ca09723f9ca17226c309463263267295e05c959136c98c24e86a88981ecdd2765793a15e7284e89f9ca2ccb957429e6a96515e28a574c72443544e857a762761722455d1414c409b172c98c22c2595811221baaea9e72b1228a494c483da666083e86aaba18353cac9132760f91ba294af51455cae8a0a765d889aea13b504a793317331d392742544d86a8bd1f44cca094a3023020f6ae8fa5c87c9321aa292998992444ec3753109b1322544e97209a27491184e507b24a60b4a5b82644fc838fa4888994f0dd29e58c1ba639fe20e2dd3b57444c9caea4e89c925304c50838912e42765c85b8dd44cbb0ac94f3742758527e5787f8ac95e1769d857a9e9c84e4a59535d453d8d13317d31a1c1625656044c5751842b230886972b58a789cab22b2c085caa65952530417a4e8a51820af2ba5c8c109d0af2645297a3f8438af1411fcb30a598721417a2cac38b9264a7b0206595e6eaba4d82e4428a794152cae9362665798e1322baa08c0a9e29e9996e72abe1573944f5811330b716b266304af3942ae57a722aeaeab227217d4e45c8ab95e6089b88f0a496558cb72de2fa17291aae574e553c4cd310c10732ec326c394f08f29e1dd6b157157214c9b2e578a783993a15d4fc13a399f2294af07c89b14a579462ae5d857922304b70bb0772e5675150b)
(br 127
(k 9 16 0x990c49165b83026094509b2d4b73242745a8bb314182166ae95e28c2cc4d85289957c6296a2720af4e49d0af94f1754c4ad9162c64c4918ee5744c4bd2d4b715f09294f234c113916615f4e4a29824e86098a2ed6732c2f4578579260d62744996629e1ac65d3917657427c918508cb26448cbd0b32ad5b0cbae62f4264b357c262af94b0a5975272afab62bea792604c53f1845749105da7ec096a17a4e8524990604aeb2e302ad8c25e8a08aea9e34ea5926728bc94f27e60b124d84e44fd75282ad89f9335645bd490b31baae8ae89c996a785bcdd06e946374c92745eaba4e432c9183e93d4c42ed3f2d415ebb85aaca4bca09ca1654e45954f28a60b4a27a4fca783daba0e2132c08558c27289e95d2441ec5993a27e60b120f63944fcc10dd51413656c61126c981323c8bb89f0f64e9ba0570ee51a7e13a59aba1460ee32c7b2462465583b95d2cd6f0cb13f5942ea6582d4cb20d5b15b175594931652bc304bd4e59704c4b52726589c95d1ec2d5410790794e4488a093a5983e89113a5fcbb57cb704c54b5f4141274b30693741625992216628c28c3b8bb0b72cc914fd5d0ba93352cc1314c7)
(k 9 20 0x16b2b654cb196a1312c65ab0212627cbbaba4e41794e44e8931392f55b15d5249886086a8bb93aaeab21162f6ae8910a0a265aac65b8ba824d5b4e42f55315d58c9898a2e62c6172508af5dd4509cab260426d3157c0b91dcc114651429e6093a21613a5d8729632262942943f91a1f42a8b8827a16528b187f26c18c732d42d4628f20fa0fa7294614a3148593a0f22744f976bb8ee0a52f418a57d1313948cb505a9ca3c85e88589da1a2f4b558c13658cb522c16a898a52c614b2d49ca464e8918b18b542c6294616a2167c89d93913a91976ab82f53109344c12627c2ae4e8932955f18a3b982478ae92f0a786eabaaf85584684e5330fe5589ca76bd8978ab3141a558d3b57c2be9c8b5a8a13d394a2ac653c4e44ea66858648dd5745cca794527d771dc28c5d85289e9f25cd0b0bb216af865c294b544c8585150b302b1a5e2e642c9f55caf0a78574dd44caf0574dd2bc2eca551409f2bcdd1662261ba564af29e9c826cdd13929459a8a4e88987b1572765645e89c9165d409eb78ba8e6b194529428a3e88d27a136294505752f53103c94a26c4e47d16351453ca29392bc6348d3e4b509913a0996054f14f13313b5045dcb1957514a7ade07329e13d1cc27ac65ab0252869c7326c282b182e4610dd14a4cb024ccaf07b09d2b64d8bb95eae9ca5b83045589f0ad956bb85d4b1a62af85595f48c9b0b18e54c426c9d06eb065dd450c095d3941e49d2e45149c83e96a2661ec9c93a5796e302166ae8a7a72304c531ccb0394a50e50c08c11caab95d624304c726c5782d47716e85996314bf)))))
(br 114
(br 105
(br 136
(k 8 11 0xad14926c59cdd2ae0cf048b0a2b48f0cf2cd3f0d10c31664c859922a4ab20d1079234a70b7345592ca16e4cd774fc15730d5916254c16eacaca0d11665b84d8bf1c123cc319ebba926685dc2dc5d53357c29c33d652eab5857d7515a634b54fc5eb0accb0a54b126940c35ad6f674ca861858b3a335750b196f2b42b4dd34a5d56506698613abaaeea4a621ba2fc4382dc334dd674375871565385f8dd2bc6896e27e5389b01326e8a7574b730d1f02b64393615e568575572fd235e458c2c5793022d632e55d791575a58d1630bd57cacb0a9884385a456d5d21d870cd1225b8ac9692ba54ca72cd3b)
(k 9 16 0x23e23e2bc7c8dd53c5e4a7ab229e6189f8bd847a7ebb87ca9e15d5dc23d63504cd05ca3e3348699d0d11a750423457d413341a248aee2825c9660594995dcb356c30c599ba9d8b38d2aee2ee91823c991670934c4bd0334f95dc4c4c72ad6b09316b2aca71630b95dc3e4af2dc18e5e8578b39725585c96ec484c85995619a19a9d94f2dc5047c972b09962ca56429cbba762768986798616918764d3d2e431aa094f091594cd0618cd47cb98bba76ae8a996f2b6187514cd2ba28aac8bba621935149885699aa0858c575772e413a16e42abe989450a730e59cbb99a9faea2b2514504a293132c0a73353f193196a2b3a19a19a32d450cf574a9ae609330c5782b5413342eea78a74fc08753ca2ade15e21d9319a98aca26256c21a4c4a71310a72e4876dc196b7aee14ecba76b59aa11e15e4c87c92615d37468848d0d24419e374af5142c45790e06153c2c4af16a29c3164eca724531053ca2a3e6e8a711e3e4275310f92a4c308517a4f448d5d0b14340d4baa625c86e85f9861614eca28baa6210a42d4f29c2a44886e91a23cd1334b70990588912fd6f19d1629895912227a21d6f214a294e31a4f4b90214a72445cb4a09110d2e44c4858cf2bca294e2642bc4f4b92d5931790d096b2e45a8578c5a7653a7e28a67aba0911692f29d931048b3aa294e30ccd355571330b750467855d3f0678b329ccd0cd5dc33c9b564564c306d96618636c0855aca733d492ce14930d5744c5243346197747c525850a715f47d7d0dd23eb28ab9652ba60466af20db4fd6753c27414eb58cf2ee66833cad16ec98538b3986c08b5861aee59ca90ae9862a433c9b1c42cc1bab2aba64c26c374c32eec09320ab2a6c38b72ee166658c39262f2ab8136ae99e30d1f6cc2a42a4b70c333c5dc6796b575975151b))
(br 109
(br 154
(k 7 12 0x4ec3e46ea9e1baae85e848cb91ba4c82e52357429428d1f15e61aae5b86196b2662ae5e54f16b15730d7506eb4e1baa7ac26089d82a4ba97a9889895a13630c2bc6556729e1fc5bb02644c3264dd19e18653cc144423cb38a50568f22745acb91672a47d047cb39ba48cc716e4c85783c8730fe5b98608f16e6182625496730d630b9152ae84d83f986a78b596311e2dc9955ccb)
(k 9 14 0x172172265595742b2a49862c6998524c34c426e61d6350409144429455cc1584c31611866a8b797f264585414ec1ba918489863044ecd5052ac2a098353c5ac63c478cf55c33c55ccb574999411862821f2c793b504910532bc60cd55742bd6508dac62c6baa823e869d630d553d3316528253c9b11b15729e7c9322ca14f1fd5908f23e07b274cb5bc594a90830fe9d826c9d27627659aba6196ecb853c659a70c31326098e1820dd3045c9322966195d55c5841855761c1668d96309fa36b383fd6716730d110ae94944c4f4c6a6210e2fd3b55ca90a4af212226452852b4e2465c8574b095e295830f91824da9e2922b6a08b296953c2746354f55c504a94c41226a85c8d51523e86089d15216626c9130c304ab9322c2a0a765bb120a79822cc2262229d9660932a4ad07f1665c90e13d5849b61c3045c8669961c45aca7b0226615ea7a9607f2cc65865972ae8c598126244ca959c1365786595218232c58c375132bc9906595e26cc305793230cb955c1965284395a1961326e95e2b2282658b1ad6132889362d62820be419965c98e2c64c45645d5410489aa9d8fa2ba0feb1a9e0d553d3303314f3e49914911f0fe9d8baa6253c32d6314f4ccc32dd5f0999412dc2dcbc8b931c32d670b955c5244f5570cb2dcc30ad0d557432cb90c69792bcae9320b755c9e9862d632d335641aa11e65ace132304568304ad5d46a98e0af26461aae13256c23e26c4798658d57157354b75142bc32c58c8f55c2ce658ee16326e15ec3ac20cd3744d8c355cb753d0b))
(br 127
(k 9 15 0x14e6e8558244ac8ea599a210a604524182c0a9e5b88d8234912dd5d0c0a7a56c3445b97714ea488da8254b1218229e525114d426e97861ca796e0dd1825b8b346c9785245994f46c46d672e64bca724c14958c26e35ae65b85babe52cb5829c609521455ccb196e9795e0a94bc374608b346cbd09b2f62de9a84d4a71652a4594375631650dd5dc98ade5ba920c59623c93aa48992dcb39ba2cd5d03754958c2a56514f5853714f17716f18b2c65cd37694b7020cb75bc3755d65d591372cea5a22618ac94516516307f3265996e13f304af0b724c2d4538c115d4d4a358403e922116548b157410aa49a22d43162ad65126a096e0b3146428898b60a32157307d1665e82f6a4abe5fcc98bcae64994e34e09b1dc2823b966b2aee8d82ba61ace17952d3705393624c2ca5b89b2ac5745dcb29522c45382a5652ba689669f829ca909b1522dd650a7166574b10a35dc1634dc5395261a928899e07b4fc608574c096629c418528b324d1b16128a52c2642bac48d3ae657c9329215a2cc2ccb5594264bd46c061afebda9615d2cd3f15d296af898a9e8893627a2ba5e4282af966b28499655cc35ec395f09b0852ba59b2e2f2a7a92c39631655bc5ccbba7e30ebd89fabe53c695410c333a2de59a92b08b99612c6166b78a0ab6978b795d2f20dd5253116515d524ac8a4abe59898a9e8889797a5b8292b796e57429e358b7a62186b386eaba2cd114d4c7)
(br 103
(k 9 16 0x488af1562a45acad0d52822f6889663e88888889b5ecc30ab1522caa08bf0b71412ae3056b26c2364d826d492825b8bf5744d4a5a22638bd4d4b9a6e222b38a9863a928f8930c10bd17e548cd55c55ccb30c14b47c0ae3eaae61861b16186868a0ace5282bea58a91ba59c52c549672b4ab9862824d8cb2bd6308d29627a196a489e97aaf8a4a1616b305350852962d61865acad1664884d8b71962166aaba242216b4864cad2fa434610ce90a488429111aaae84da966884289e97910b26a568d659cc12bc216568b29532165383548d574618558568a75ac57cc30af8b76746745b89b29d5d24426cbc8c3304cd5641f457851b162bab18608b195e2ac4bcb598623e1f4a32a432c2a58f07d15ab59360ee29c5b96611a2ee5b8bb80fa4daee29461aae658468ad02a5571f4b3996b5a6a17515d2bcd50770a72ee5796716697830ca712a18b15e5394616e4daae0a92ba57855c539524d8608a91025299685a8a1755244bd4508696aab825e5dca532c58cab08718f2d44d97728da311128a22232cbba9613657c5a8a755c66af20cb52c52cabaf614b292c49650a55dc525112a45dc2ee658c155d350cb0c129c6a8a4a5e0ad196a5aeaaf98616e5d45fd5f1a72ee659890b7292166b2a5ea08b18ab865866936a4af60c2b5e5cd490cb504305452a432c674c357c32c15265aae13630465aea56431a65865b0228d451630cb524af9592b5355ad311971495dc57414e8d94965c52433a2cec6a8a58c52465abacb9375aca9065c2f4469962b4bead611a9794e5dc9b832c9b4f45dd4b5ec21429c930a72f454c514a9ad65e5751770c0851ade5dd495acb39969a833a2cd1b2624d432cb495d4f4a716529232d7714b2ba32d6757d13)
(br 101
(br 99
(k 7 11 0x16724ca512315e24d3104c5891e5412949eabe498adaee2ee2eacba464d8bb85bd3115f2c6102bb99aa08bf8bba924cd591832ee4c491a9e2ba5bd452dc16b294bbaea33a514b71262ee55a6a2c60b19775d4a52d626d4513d2c6574a295e16b0795d5453350b)
(br 83
(k 8 15 0x15f15f4c42d6af9651812f6305612d2166aea760fe10b1e44ec992cc295851750d1186bfad23055907cabe2be608bfa6242c15f5a5315ad4f18f0c7ad6574b7a6aa286094f14f14f57cc316f16657cae95929e89857ca7ade2deac98116b5753b061ade2ccae8b5952a2b2e1453341663c8c116f514c30b7a9259457d612d65645ad4544c564b08c2959604b314a5849a9590dd1665e5131867c98557c2cc5296eb78b5a8a0888519326e986aea7616b16f2951f1451355bcf91455e423c23cc33054f06156f2eaa48a489d8b5986b7aca16f57c5957b0c35d55928a53d3169c18130cb590b53c18619aba89994a85861a6aa28619454f567131057da329457c9b24c5180fe6e9322940ca4c98207f2649d07d28a13a989526182f42a4c34c41652a4bd19a31a469f2262234b494a18657cc144d57)
(br 91
(k 9 18 0x57448c5754f152618a505e5a52b6a094f2ba5c853d4927ac08ae848d1f2f2b1811652ade97a7615e5bc214b7afe5d55912f17525e6189795227ac095d5142e4d115e2d4214cd584b797519a408418f25288d13d08d5242354128a574a908116a4c8234af05791a48c6195228a28a5793213b60c5249eac62b6a08a09a3514a78c31454cca515c1232664294a12f234af04f4a5214ab0888f6294a902e47347c9914f11a4f4a2857aba10266888a66478c223e42cad9452ea48c29e4295b15b1cda50996043344287b5749b0c316618c558528b616a2c66187d0b62e4354d2a663d8558408a2932318c326657816d2326c23e53d8314f15d58c7d05714547cc30ba94a5a8b18409ba4c8c296616342d731a51aa998e64e82b4af141266574619522622d43e93a0aeaea5848f2e42b2918811724c8468813347f5dc57c564c30c35140fe6189d2ba3345753d175515770acabe5782f6d984e8a54cd770ad94a4c55f0aea2291a9e16132ab794508b5a45a54f0b99865dc6956116f2eec4aba3062cc97af69db6e2b25bc524ac8baa62af8af8b79772f63344daba19d694c68ceb0233aaeac29d8a0989175262d98d295d2ee48d7958c57429a9e04cacaba94f0b7aea5e56351407d524bc8cd58c19a91a7613d30c9dab219aa287c92353c3e4ba9612e458c5956f2be564a7a623fb4e07f5dc344af27653c53c1e44c96a2f253c850b91f23744c4a52a4344bc99ab182eea4ab258c9884c8b494a2bd4f0bbab665d3b48c1ba4c87c96a3345c84594a07b1262787f09922c9d0b48f64c422ca51453e4a930d57)
(k 8 12 0xa5052a464bc1f411c599328582c6858fa14a4c533133434ab2bc4f5632965142c691ad627aa0891a9e4cca5099a6a0c285858c7f2a4ab23c0b523c4ea162d64c85789919a469aa17229e52c264c30a54bcaf09d42c132578fe27a14128a5295e24c619520af0fe55857a5e1722bc5ad4f48c2e50b1dc50413a618931569a97eb382a4dd5ac5a86e9864c8810b387d21a4c91a09942c4e84c91a6a832eb5abe4d48589d08d26a42c8111323e30c8595252868d3113144c52c146bb9634d467458c7f14b22623abe618af5e4cb85a8a552414aa483058952c9b2645c8c094a2f460a6a149294a948c2be899634bc1862952318251456c578c153c53ca2b6618627a52852952b1a16478ae82e4389869a80ae4ecd129415c15c7130ca92fd57))))
(k 6 9 0x9f8604a4ac217260860ad627a5052f58c15a578b58ae95e6a8c99810cd59458caf0529935acb7a9297a8a2f227e578c3091aea2f257565334bc9322459d186bf84f4af5ccd5024d3f2bd6b0b2ac20852b56b30559))))))
(br 124
(br 109
(br 102
(k 8 15 0x34c658c3163107514d146cba9611964dd410775ac2c6514d10d117269aae17228a608810ad8429ba4e85ac852ae5c9a6e08ab8852720b196eb0831e6896eab9072d6d28fe27213f13f5d4b72d6d290726c30c699412a459420eba868aae1a2b08c1694c51631414c430c9988f8b7196a085bac618661d3b0b19a2abb1a27630ea09496941692ae619414ec505316745046094f068a0e0f25b95a15a5785992216e4e447d0726c55ca959415e9c8b5a9252cabafaaf832d670a293eab83b95e2722bd371412ae2fe58462d3953c13665957514b742c41c41c8f15e55c6a82bcd515715e6584d95a2dc56c52982a784386a861c7919d31eb4ac21366596e59d410ba862d615a4b905d29421c15eb496e5689d95724411e4eca515a26c489826882d2b08b096e528d50524b709b61c790d2244ad1412a451432d6729e55cc130d6d)
(k 9 15 0x9d88988989d98662a722da908344b706196b2ce6e8d14d41226aadaa2816e4e9720cb13a4c8a790a6e84287d21616e4e96d3542e41c42dcb90713549d5a446c514d52441f418653c71142274dd10b2645684e8ad2e5210b710b51414559ca78a294f55d3514f28a5b95f375392bc2542ec9110a15744c0d25f8873545789c89d8b5aae629861aa5989b27431463416e3ca8a214990c3276272a79310b7102a282cd4515e4c93a6e816e41d692742749113b29e9097210a689a615e196678c50c510715e61d452641369d9395044e42bc5ba8a998ab97d06048754ca595a1532aeb4ada6181f56928232c5051b2ae514b92a426c1814dc9b1728685c84d94a2757d06047729428487136b68b70a993d44c579654f44e8be93613abca8a302584b2a760d527a55c9f8595074ed875b40ee54d1305b5532fc44ca991e5289d8cb2e441c9b0a2afa57ad613a13ac68ab9392ca868b794504394ac0adaa79321692ea27653d3917552d0d28a10e47c9d833aae29e514b72745bca59632c24ecaba7a09b1b455d3d5b413926c870872ea9a85bd075b45a4b09394f46054f16352cad30c2aeb688690a1574f49ba2652c59415e428b90aba1a5289515ac68c6adaa782daab90e9d834c6d514d10a9ac60a1275450bea722dd4f4ccc1))
(k 8 15 0xb489da720b396b2bd350af2dd450a516e6686188507d18aa78ab94b17629661a42133294429391f4428991423029a96b16b5b4af5142ae2daa28aba425794609f15b2dd3309c897a8ab595e276539520b7234528ad1332a4294850c30c32665b8998c32bc524a794e3c897856d4529e5b8c346c2bc29e429612dc9985b92613661ac66699615210a6680a354ca944c4e42bc58ccb12628c26cb3a26548bb5140f629c9b10a2da518933356b0af3444e42725b4af514669866786194f2760ba584162a494f32c42855c852c25b99a15733414e66ad65488d8c08264b718698aae17609d30c57a0e1868d8cb59c29c9885f86a94eb38b399e26257ad619e59a8a19a0cb59c578b35143553b48404f8d24ca26276578c68658b76146057d53c4eca7831479604c31612ca29ebe99a16e2c433c13a38986b38274c3264276c38b72cd454e4d3))
(br 96
(k 8 10 0x2c22c2ad859c991674e54517714e27e514c715b28a5f8a298936d6b5acb09690b73341b69fada11111ac69695642342cd2f1675ad453442364984d5592965188d9452725982bc65c7b31c5b49f36d33050a2622c5842dd1b24c264638a716e51857c4c89359c988c532c5087b24c274bf1930f64d8509460934449f09b146b29b6a78af96b1852dc4e4c09364d4a709c93663850853a225ba9e2729b85393516b59c5ba8a15e13931d350c757c57c1ad7726c2c233ace37e4cd3752cc3)
(k 9 16 0x9fa361665dccb9674455d16752c27cb70b3859cbbaba65ada4bc4bc4bc852dd450db15933caf85385ecb159c5eccf17aae859d352fc1f4b71451b6c38afa6604eb625acbdace61c27c4a8b35dc9b8bd95f2dcc34e427e53c214314995245754b46c1c40d65b8551671c55d0c326c62a222969784d8a30f62c6619650b290a9781e4a508528421416642a5e5b88d932b69355140acb3a4caba30ec096515b2ba1322b2508b313abd84c8b2942434574b357c9b13329e1111e5871672b24449d0579671452cc9917aae8a29429a857456d3329e3c86103c93e0a315d770b330c5146126428457499061ab28893a5ba7263832e62a922ca31d451452c656d772ce2be312b6865a7a28cbd2cc3995e1dcb317328d650851836244c92628ca70a331c594b729c638b709b264b352457c65cb718e658a4a660b9965654c0b2e5b432ab29816253d574594b18ceaee0cb5dc5dd6719d14eb2ada15e1963b8bb96e0cb16628d7712663820cc71b133aaeaca2e65acb394ecba8a0418fa28c4998e22c6886255d59d4b46c1a26399529632a14e32e59ccb17eb58b586387f15e5989b345454bc146a28b2ab60ce98e4c8bf61c2b6659160cb166b294e0de22c2bc658bd1f49d89a8598b299e19e5b8c765d45574284578bd17e99a72548528c90d118422258844565284c5033d5d2d6345a52a414e6786889992653c5396e0d152413ecf9675745256b04f98aa79961661fc2dc3c93e2843145092616e1592dd110b332c594a10cb3448d30d7b14914530c32c61865946b58302a483448d1862dd450855759d0b72b4a7a360c38f2684575775242dd3b4442ba14e9f862a9e3c8b4862d69234d15856d11b1262225985495a15d2665996e16e6186d8549332cc2ccc31429c82dc54aba10a6894f0c35accb57ccd)))))))))))
(br 141
(br 131
(br 120
(br 105
(k 8 13 0x29c4a9aa2ae32c254af19a588a08a096b2c4bd0b5a262927a8a495e27e23ebb8b58b59a257ab214921cbbb1e1592bc2bc871228fa3ebb8870d51bc12a6a91f2bcf50a7335472ac14ea391f1d611f095336ac8b11d6a395e4980bd354f52b249abe16d57c5f82f58f0b11ea2f56f19a2daaf90ea986a81223b88929c4d99a678a19491ea2ae2a49319e2ce143345772bc19ebb86289915a52454abe3b82ae4386f1062b2b397e15f26ca18c533c5acaf2f4c3)
(br 117
(k 7 11 0x13f2ccaf857ca127c1166294e14927c9b15f18a5f96d23454c9b0bd57c674a916d204a39522a64d854abe4f8ae8a3af628e2baa993d2a428eae93957ca109910230c11ab696208d30423457ccd28426cb127c28e3e95d13a54af216f5645ed4709f54c23443851ced0bd5047f13eaf9660873fc57c51cff15f24c7f15e629961622cc32c50cafaa64383d8b12bc2cc579861865f8a38ae93f29230d5f27cc9)
(k 9 16 0x24c1369e8ac8b6aa64f8b5a8250c0de5eabe0bf5acb68f2abea48c6977286579aa618628a90a905489150ca71162822be2454927cc30bf28c50c30d492ac51c2f4a198606f30d492cc57c47c628a4ada57ca09fe5d8ae9472b24fc619490ff2d2a195e68815e9f9492ec0a750c57d592349c82d66a91a57d491573142fc4f9366199a2da16d13ea39561675b5530c530c0b5505132725655f15f1864d8ac833e898fe2d4574a351c2b45aa8216a9e9fe13e13a57cf509f30c4d8b50af986459aa2b213eb68549861473d5772c616d54c28c4f8bf152a38548b557d13027ca911aa482daa391a11a5a8fe07d1fc5aa827f9a207f91a11aa3af60d552421c538ab8c527c5fa8eb6853947292af8a493666851d771490a951cd117730caf32c3b455d6b2b22b22b2a4abe2a657d8115f2922beb782d4bd50c5f5575b432c57d575dc2ee16630cbb96d564565431bc5b4565432acb995e2344d9865cc2345897751c5dca48b79865cd5d0a958c5cc5ecc3126ad8b1846a8e2c6c48ae9865dd5f08d15f30d5905aabe5745ea720a495b2c654b2e9e85885a8c69a212648abe15d1265a98a2be1468f9490892bc1f4ae9965485a8af0548fa234cb15d2c6d48d196322c24d935b541046ab224c24d7305b54124c2cca1063c8d634a0916af81fd5f26c17aaf9862ee2ee63c61ab2524ab50cff0a30bf2e60b32acb9af6a484694913630ca9abe04d9632f55f2e65ed390c30bcab2c68ab05e982b685dc48abe55d7517731a5b4a98ab5cd43334cf)))
(br 117
(br 102
(k 8 13 0x5e9a69fa8e15228c1069f89f9a6539b62a6618c717317a2c2a48b9865ade51cc78be5b8548549961965b8c508714ea18598cb0b729d490b2a86509fe0bb9da1fe32cb521c1664391626c3b432d5d16a26cb7050ab650ca486596e618658bd0f51422f5390c328eab89caa60d23d53f0b7524a757c2a65286596e22c1ec2da5489b1ac14e1ad8b2dcbd15f30c2f4618b72cc628438c50f6153314c3284bf0ad98613f2ae41a8e0bf56c5cd3f28e5b85b94726c5e4ae8a760cb0a925cc598b98b9aba9f8659832ba5e459a7230230ea4aa615b4e4c357c17e62d4716617e2cc28c59b169f8af84db1624abc89f9667a863c998aba8e3e8cd8bf2bebc99614e32c54cbf16619f2ae57d9d30ebca92b6816161c9b2dc5093313f0b561c9996630c57c54c5d43dabe5e84694259416c4189b55ca750c9f)
(br 109
(k 8 13 0x12113a2e660850cff14327d93092a7e13e14ea38c38994fd2105faae54c4f84fa7e27eb29821322dc304d3515810b713a30c286618439321da3f9821865f8315210892425e94eb78274bd05eada3f85b84e8b731d5f0dd17a6989f812663a7e5e9572ca28e5098a0933fc5953f16e2fc4f89fabe608c48c505b97ab6824cc70c72f450abe48aba0a150c3d46eabe16f574204f53141a69f86984f9820b95ccc198e18a53abe4986995f18e10e7f8528a11662fe5196f1fc16f30c910fe5f857cb79631fcb70a329cbd4e41411fc2f4a713e2fd6928a2be9c8bf54cb18a384faae92827cc361c1b5790ab85faa65e94e03f97a5b5530bd58ca2a8205c93eab9dadc89e8a9a822a6b18a9a8a13ea48c3a860b917e53aaed182dd4115f1fc1fc574a094228e5b9460ba18a9c8b729c20c4c97e6e8a49572e654c2fcb68b6aae4f85cd574fc504b694927258d5f31ca9)
(br 105
(k 7 11 0x14917a09362c2725e96618757d430870bd2cc4994363cb70af0af574928b54748704ab022ae2bc499525881244cd7d15d15d62d2521cbd0bd1793d4598b787f32c50caf17924cb751c17a1fc32c324b31432f56f0ae97aaf90ea98538548548a192a37aee2fc29c3a4629262864a8bd57cc3)
(br 110
(k 8 15 0x4d98e2dc6183989f85b9fe5b8cb186af8bf06396e57aba0a4aba5b8459962fc2546155d30d6f0638cb5758d1851862be3141ecb715f30d5d60450c204b75149d0bf15e18a5383fca9916ae85093311611aae96e16e50caf98613f3fc594b70b730cc70538af16930c594b75bc5b4748a157457c5749b15f284594b7604bd30451caf830ab4a8e998a194916f54cc3060caf2f6a385eaa630cafaba908608498a32f42f45f9862864cca087faba5782fcb9ade5dcc795f2dc304af8bf049abe5b9530b717e6191616e2825755f2a609357cc331d3915d05055f29c31457ca131c5792617a132ae8a718a2ba608a319610e314bf51c3142be5385faba5e84998e17ea4865569282136314bdaba5782646489311aae94132c514a13fc28a1cd73139312474a09422b62b6a094913957c624c29412ee28240abace8af96905b5412f457abac585dd6316d57d432dca9)
(k 9 18 0x1fe1532f4504931822925a860c5e95327c498c34e55f1393142041326388116458816e27c793b4ae97213e272469820b6ade4684e8bd1533045aabe0f25b96618613a4f8b78b32dc16e5aabe14727c1bcb314a608bd2a409f184bd1322941252fa3787f15d3fcbd1af2e657cb72a4768908a92e42e49d08716f2dc7f8af2d47d15f0870a48c757d210871365a97a13651c4e55f30413a5e84e4bd2d4b7027d5d1795148d15f2ae5745d45fd5d47430ca0ac61854cc928bf947575812f4a928421c2d97307f57c57c5bd6915d1265483fd5d0e62a4b55040ed0fe29c9357c438af96e2bd39314cb09e96e4cc618638ce96e32c658a1196acb3a524b71d2d28224b7196cb8a385babebd85dd471614fcc50b71fe57c55d772a64daba0bb96e2febd95f29254d5d5d40bf0cb26d5f0a3af657cb714727e62abac086584a96e2bc15e4d8bd18457c4f85a49f2dc730b70b713e57c57ca3a924d89f98aae96a29213a99857d4930c2de5b85783f97b26d470c757d5d09d50d21037a8e2ee2fc2fd470b34fcb70b31791835754757ca198219d030cf550d7d23ab4857d496042d2be9815c455ca48b491d1daa395f2a6ba8a996916a9e827cff2ee292619570b74fc1875251d149604bbabe19d35e196cdaeea38c095f54d5d2a4c9)))))
(br 118
(br 99
(k 8 13 0x17f05cd5d24c24d811ea302575594fc2cc5a83fd812a460a7a0b91222ba5a8b99527f82e55d58d41054a7e13e5b89b3342c67f95f061ab2af96316e3149315f2a5810af8a91863359d0c195f56c66c57c9b16e3155916354d812f42e4b19775cc2ea57c57cc51730c357d7956cb184d89f0ea9635d4386755756055f54c2e462ab27aa722c656c33d771673022dcab8549792ce2ccf51672a62a6b1a3e2ee65b2e26c59c2ce549731967f859d7713e47cb719e5ad7b16b1d135ac39412ee54c47c47d532aecd88f99b2a65dd735b545)
(k 9 14 0xa1abe2b258c4fc5d543282af861aba55c63d4536c2a4648a13fcbb15d0c0abe9c9452ae1425742da30ca90af9feaea3e113113172baa822baa9ae62daab831e5494218624cad2a4a995d47c2e557514574a28bd4e4b533c57c2dab7a8256cab95328abaac65bc99860cff51c9e95716d514163504b90ff22630d6d57d5d0ae96357cbb08b0813d454cb318a9c96a658156898b78bb50ca98c0a7a4e456c27d772ae11f142c79770bb55c8d1432daa9a8a6784395315f58c54d1311f51414757c0fe2dd3f6349c889abaac8b997116e2ae47d6d5149f36c1565ecb685751315d2e59b51c2deaea7a2b29c8cd8a398f15d66c8d2a60ab5ed77136a28ae85ca72af9961fe11a658a295b28654cc393e15250d571572de2accf16f17104f156bb854b362eec3a8a8f82f5590b517a2daaba86574a9abe6198218a10e29c29c21c0b68fada4f952146a393e55ca993f09f10ea198a14e15212255cc527ca9abe6d84f84f95f17a47cdb2dc3044688fada26c5b828427cbd1592da8fb1a1fe2aeaf8bd0b547d7550c2eeafaa613e15261c16a54abe30e1362d55f224f54e4c30538872344d89c8b52dc998b68a3af64f9570b52ee27cc69472aeaf95309f2725b45b49b16ea299617347c2ad472ae226af9531534e417a17ac6abe17229c3049b55c5d4b9845a8a5088f9732ad4333ccd))
(br 122
(k 9 14 0x1870a195e6e8514d529250cab0909aa4e55f2ec2eccb1451774e447d53186050aca9cabe09d4e4b709b13f57c244b7354c70af0791364f8c70a72dca1863abe2ee136b695f0c9136a18b730c15a6185498e14330cb7061aca9c9ba6686689116d28a5483354928a16e27d432ec5a9a21720fa4f42b54527e548c516e292af829c61abe2dc62a722be0fe1a230d5f0c327d431394f457d3f0a90fe2dc50d752bea4861da70d163cb5a8a5d862d3f28e0ab95329c20ca998628e92ada548a39393145cc598b6a8e594a9854a9219d494bc9874e55f0b790e1865b86193ea199a6d81bf59d452ce998c54e533514564bb2ac4e49cab255855976a182ed432dd77133176314a18b763c5ecab837ad61431bd6914559c264a19ba16a2dc604990c09932eab3956bba8e578a49530a1aee5ac2a4a1aa610e29c68a8eb48618a19562dc2dc5a4ab51cb505b96550c2bd4933456c36d530bd565395bc4e4ceaeebca724e93919aac8b21471fcc503f96f51cb308755c61cbcaa61362ccc0a922f25bc2d47f16f2dc1fcd10db16e30d8750d5f0b714e2ce2cc870438af59c59cb718a16e5985a92526d4705b4af926b38578c7314264b35ac1ba438634874946882658b2dc10e5994e31cdb4fc2caa184c89f94e6d8bb8b52dc2dd5f2a62d22d46681e4ad11a2645489d0ab3342dcb55e4334be849aea68a8e28a28655d772be54cc347cd3)
(br 116
(k 9 14 0x18a13615e6285c87f8b93145d0c527c3fd7b31c156564af11360436cb902fa926051d34c30c0ff5742ad8131c9b05686795e4a8ae8731764c8574952e4264264730604991ccaf03b95e21cbb051cd52bc6d8b95749d34d450a19872ec30e292af89f98a63831cd50b92542bc9d0b957c629a6ae92219e1feaf8ac96357cbb98726cc318a1653fc594c30bcabe17215656aca4d8b291331422662861abe5e98e0c7314a30c31fe33caf02bd455042b257a661672bcaf98669a72156272618b595331c15e27cc716b28e69aba06198eaf8af0c32fd630c727218e4e55f1652f618eafaba176629fe0ff11f30c5f9362d651c9c89c9261565d85acab28e2d661aba69a8a5a8af8ff08d2d667833cd30c3976a18a288f9a6c08b2869a7a54d6f0b2a8634d3916f272176ababe618ac98d28a99834d3909c9a6a296a32e2d44f58909b17333d7b04d98e1fe9cabe06789331cab93657cc309319e2de33cc30c347cd3574c1)
(k 9 14 0x16e26d672ee5ac2eea2ab64fc5a5412be524a90b68b996e2745aca95143153f16b5258107103e96e314990b689b2654509b1892824981a549163504cb0a35eca957457c594af942142186574c38f218658d5f2dc33aad83eaba57cb39529c80c7595392d2ad82356d16728e348bbb02ae8a3a6611f2bab688f8b75cc30cb996b2ca5085b4d10b72daae97b0b730d6751416531c344aeace2ca5b9269f82bcb79862dd43304304196a2af65843055d29234451c4cd5b27e0ba2b5492721825ec9caba548548c757c1a2a28a295b30c5245248d574575391494cc9f96e28e628418ab0ab36d4333433c57cc30af94e1865b8524cf2ac5f85b8bf2be186438ab32ccd0cd27413667832d452726695216e51c334cf14530caf0c30930930af2dc438c0986b3a8a10e13a2c99a28230c4e89999a4e4c50b69860c34851d0a73354334c50cb195727e2c69c9490a50dd2a45b94351409f55cb29862c2475470c34e45b461a8a608ab8abada0a913aaba3a0eea286ea9202f9721cd1d092a3a4389c986499a60c6ac6af91f1430ab3145489f9a657ca709f84489157ca723e1864fb0e08f952539455e40b334c6294eb58ab8b1a862c6a4945344cd36cf9))))))
(br 127
(br 99
(br 84
(br 118
(k 7 13 0x978b3a8a30eae86ea9615b4e46253f57c56d3d15d1812eaa289e8c9a8ab6852d77282515711995055b0cda7eae92f12f106b185056d57c5156724c27e2155d041b4e2155b09359c9f5cc1723126e8a598a4f55d0c4a7e57428d475b42bec09674e4bd06ea722f259c5c4b696b2cc56cdd51428a5c55b1675b53f1671452eab6a8e28ab189ca9657cf50dd19a2baba830cb1aba20c51a9618359c56d731735b4a595d2c6a283748351d1f)
(k 9 21 0xa715f494998998c314729c4fd5f13f2be418f6296528418adada2da4994b09faba5b5110a28da7a8b689f5240c54fc6d14b2941acc136c29424c368a53446799a7984995b0fb266a394b1652c624c56c59567083132a593317751c2f54918732e9eb0228251c625631655dc1324d9963e82ce428578851b69e941594595490b390a2ce3892632c282bd8bb83ea8265932ca8c98bbaf62f6b385b996b6aba0cb1bd5f4ca8935ec65941614604d2ada2dac8a8e58c655651412daae83782dd411f468ab62823ec5955d0ae996b3a7a15610a2bcb31462bab385996e2ce49a7e1a232cb28bb98157420cfb52c16e146a3893282bda66b482e81f49d57429c930872b4cd05b4b3b4e16b2bc99af632c4746d9492662e865aba0ba36c68c455959d1692ba07164d9703db2eb38b76c420c1ea648f61f6438db0872dc3495a09b13a558931b60951ecb710e6087d8b297714e5051915d09329c6747d04514a7d832d693225c4d119d5059717f11d59cad83d8ab126228c998159415622aba2e6524aeae2bd834ab58fa3ec998d12ba5040ab2cc998831f4538fb64c1f45dca52dd6d2141a4ae9a32da604a48bd9a50cb2dacc99508e8be2dcb39776045b591214995142b65743ed676745e8b59ea2ce2eeadb0257c514675410142e0ab6558b717a59c7d15f29c2acfb595393741663ed3f2fe5dc4fd7b17305e92613e2ccbd95e44465a8eb4829c7da7e27ebda9222228a359491861425ccc392632e41ac61965049e85dc65d655cc498b99b317332ecd96617229c4d8c519a2dd834fc2d430d6319b2cc1bc935fc2e659b0e1665ec798bd92620c4f8b5196a3aba17720c1bcb317328e06f6cd7f06f2662feb9b5e34ec39262e620c1acc51732cc5f9e60c917a2ee65865939264831261962846296ac184988330d5b11d0992cc2dc66a7e30c334a38a3b229993904996e2ea508b28cb3354115d1965ed4957ceb))
(br 98
(k 8 18 0x3741ba5b5471323b4c12922ec5a85d88e9d63b5210dd06e9f63b4689653045952116a1da3443b4cf5d54b0d119e36c3024fc0ee55966748598db3cc2f4348af08324c17a419967581ec558b7124c081243ed812ac1dc930bd95632c59893264b48d26e93a0691d22dc7989f8dd36c2ee6e9964e8ed1e40b32c44389f3a417e2cce924c087144e933c6d8538af14f24ceb17a0a7906499da48869c4f9261462c42f6c089f24c344af51c17e66caf926a78af9961f629d6514729e2bd331633066140ed21c9360447d7315e1266584facaa5982093196768312a586d24c6584f81dd4b2ca49947304504b31730ee9f9d2093196b984893f594eb2d55d03ca7e0530da299622d44187d07d1a4574b924c13f5cc9329c2e49d0a094f24ca13ac04724c418b70931eceb2445b4f513f0932444f8a53441412ba3c8690692e49313e159161504ae94b2be49922768538a1374cd)
(br 140
(k 8 13 0x4c9825a4ae86085148529616a5044fabab98a2a92689e6083334f50a519d11f53d8144442871043b02614498c347c3e8c096634932ae857447d4f27eb681ecb351cb2aba4fc47c61a9ec09822ee0855dc26d65324604574b3981274990a51325dcae8568c0932619651e41142eeae94f15d5947b0bbb02594c33054502155d324145184d1294294458b89260a4aba514c327479334dd04c8950dd614ce8c92745e84884887929c68820c7b0b328cb91966688f8cb1660cb1e448885334b53b426c5759d15d60c162b990619a302428c88b55ccb31811962854f0b18af95b2c633aae8ad95f2cd733354109b19d15f2cccd0cd3754909b0c91326e84d93a284588b50930d63ec56cb316d13a509820a71422cc8507932ccd514eb)
(br 91
(k 9 18 0x30e53c4fc60a220b520c3f84193eb98418c116649853c85050a665958114f27a5249d0bb89e986624a093a0c30fa4e932ae83ec362c08c23024c84caba3c8c08ae8d16746051d1365a44996d3452f28219232656aca4285cd712ca12ac095d11d264c15142740c23ec95095514c11452842747d03c9425282c6584b395b30d812645ea720a522c498519920c31e49d0b893a3e83e8831266899a6e813f215450fb5dc1e55d19a6e8558fb53c2cd5f33c2cc5282e25dc8551466939374f505e4b902d972498998932846b17332c53c2858726c06b53d3313329ebb822d3357cfb05f07d1fc4d88b09cabe4983e88b334359667582eea2ab64f420cc3a7e28ab18bbab214a3754f2be16a0d1335412b24f45042e242aee4bd4514115f0f6bd8b5574214498cd2ce4fae615a26c24cdd0619ba3b89f92f2be1731ec9f93d2149c9663d58109f16630c978a28cd5051f08331227cbd07597324c13aa0966659da1952eeb095d0ca95d21457ccd50465c4ca8a16a9e87d8ad92f18959c2cc4ca7e27eaf9262bea7b022ce50459cfb08353c2cc558559062ee2be3f95b30c7717913f2be598b995f59c57d4f24d650b3a7209359d3f0ad5e44fcb3444624166a0983312c382cd3f5945cd2f1850c3574c496557c5e419ebcaba1ba7da9ea485757317b59c69ca2ab65245945ed4157c2c67d88316357d4f47c1064d8b92f4e5)
(br 77
(k 9 17 0x3a4dd0dd2b47686e93a25e5dc9f94730428e53c930935cd930c31932ca499ca0b993a4986e9ea30e3d46e856d8728e1d2ca92529e49b4a2e63eca30b49592ca2ca55a7e2b637e4bd7351464d471651caa49660ed2ac4bd7306e9467d8e5604850768eb1babf81ba55ab6a484986e8e51d6a4b0e1565cc3ac608dd2e667587514504adaee2922ac28cfb51c5dc4991353d5d0fb0fb53cbb8618704c35dc499562cac3a722ca13aa48a48a496557424ac091d2ba9f90a0cf5dcb2a7214a3b5411410b5214505392cae1847d412ca5dcbb07a8a133aad8b2a82272a7890a922f214ac29690c39ca3d474ab633c2845f5392ca6e81dc72aca3d57752cc3027448b522e54105aaba604575652ee9fae627e2f42ba748dd47452c9faeec1abe1821f62cc4c8a10a113a26456c56c996045947d14a9c9ba10a2446e99e1262e45e89e8aeab62ba9f96a1a715d61c61d652eea593f304e909f94b30453d213441ba3455b296524f51210836045a4609212144fc60c9329eae8418934e4eb15d1792fea788f8bf96552c5fab62b6b98292cf986af84889e9492265ead652cad8c1a9257d9d14f18628c59b0227a504a494b5cc2f41a4c35945f4d99830bc9af52cc1b2657c930c11412951f61c4e44e54f3022f221d5d65c4f4a48498deafe47cb2a961732c2575a91652e6c9a7e1765746a54b57dd7057ca5445773958902b48515d264dd1722d414728a508619f62ccdd304214ae9a23d43042647d9872e6a28b53b56d)
(k 9 17 0x24259c5cd450d15e436d1f06e8c1284344608a29ba3b4b30c11da8f8908b311f27e608156608993745ccd151593214050b3a5e459982758609da0a166c428b58d1a8e4cc59cb9a7e18647d4f304dd0eb0cf3b5216042ce4c8538d11962ccc10659d6588609721da5aaba30e5d8e52824286eaba19e9c8ed0ed2723d457452cb52727482f539394c30a5192292618a1272758b29b632c2ccbb0eb166264831812ba2ca0912b67496aa58a585c9d2a784ea820e91dc3a5651ea9c8a494e2ca30e16ab690a1252155b28e5243b54113f10a10ea3949272ae84e5772ecb36cc27252c5daf21413ac6e9422ca2caa7941185524e919747d630850853a42f430a749792e436ca71112d55d0930c92142796633a36c0ad705813a5390eb14136c6e9421d2394bb4cc5ac929330ed2da2f2a4b025040cf2d45ca82282595971654fcb382cd3f5dd5d5cc1da1dabea9627eb69650be8beb4a5954b3941caa593304296a5953f16d1caa0aea0368bd304eb1d215a29c599da2da6e86090a18230c9d05e99d524ba9ca07d9ba6089f9cab2b021ba51c728a390a3022cd3f2822fa594658b552d690428578c3254c10bf0af3445e922264264488429825981ecdb036b024c86d9820d25e86e9864e89986143e9d64184296629661876ada5aaba06193ad48d497a4443946e8bd5946749297d2942f5590c314a1d615a7298213a748728619d2594bd07497a17a659da1f617a394da9cd2c2be99d375810dd3d5391c55f))))))
(br 91
(br 117
(k 9 15 0xc59ab18b4ccc7a9e60cad89983d8c30d61cda316316330c1ed330a93cdb714927ac18a095b29e4f5a75bcbf04da8a15e548e509b27c538cb0f32cc1ec13e3da8228227cf30f334e9e8d784a8e51ed4315d16550c5754960d6f0a705e8b2aba18a5a936126538ae8b299259b2e2ba13629d655dd3f5cc09333d4f01ed4333d6f093314514a7828c45a9edb89995e4bc65c71d4913353ca1ade6482caa280d64aa8a57aee2865842da9eaba5256f03d8a310a4a8bd11624d4f374fb2865049990a11d214b30a130c19e32c8524c50c728bd0b314e668a1996c68ae8a0ade282998b69654fc58d4f3023025f5393742cc9b1213022849c8ba8a7aca5743356d2143599a282598668a750c678a1996284a7b1a14e6cc1ec4fc935ccc1ac2db97a5bcb494918357450cb30a912a618254c5a869c8b6a661521526e8cd504a7b8e1892da312c29ba29e19ea18b3196c68574a790a28653d8d5942ba9f9494744fc599360e5374a78c6a7261b2e1331f65484e46b26630c950c329c50c9b1410dd2848889b2cc4cc6195e1831cc4d87f32d7757c44424d49026c7d3162ba59a7e4cc1f4548ae9752745851d5245745aa7a2ca13a575490b8942306b98bbb3a1f6b290aa299208b1642a46b049b3a5e4a70a4b1644853d652923e862d3f035926a097227e27e4989fab65145bcb6a925746cc6189314eb28b0abe5999a0e518233431a220f31464a87d89b18c8509d145304669260b63165f8a79f64585245b2ca14e1928e8c597e42952126126a489f93d19a888548cd149215652cc234594b495d2a44bc8e9825e8bd8b2982604a137587)
(br 114
(k 8 13 0x5384597e2cc2d2a29412862941f6428234c10f649ae64442ec57d3f5242f64581649323e5481262389e4287f09eae639966688608791952f626c4913f32e5dcb492631a3997b61c5b1412929987f1490fb53ca30c097e335651972f6a29ba0a1b4e57d6f15f5eccb8b795f15f5a469d5b13d59c75c50d5f5dd651971812ca304ad8c0966c38c3ace2d256c609491813755f24c2de61c5fab65642ce6e987182a78b4a868886dd772ce0519f6a08cba923aea1ade2ce34ab797e302694c596916a2ed5f47cc30558f62be0ed1eca2ae62ac1e457c8d1492ac7f16f22cb30bb116b185042ee53a7eb985fac62aca30b30b31a72eeb98f622c524ab50c27e53d890b9a7e53ca1abe32e2f2af8dba9eb289f8c7a9e17362c5a56357d4124ccf)
(k 9 15 0x13d28a14f24cb799e28a528ba9592c2574b984d98a9f847d4518f29e4685cc59aba28a5748d4fcc115d0a2982428a29ea5249115b27e28a474c12a456c0ceadae653c11ad297b0bdab659a92112a08888419ea156b983588324c17cb32ce9f99a302154b092a594b69712ba2d26889997aa7853d8123e59423ac3ace2662ca7dae61361426051d2643061acb896d3ec2e25dcfb5ccaf5141735749929e4cc5ccd14fc18d5bcfb0af186a28bb98f2e612a2f58d475430619875145389f8a28a2a8657d670ab0b6c382daf6458c38a495f2cd3314305b5ec2bd3304690a305453442ba3e8b1859b0e53c8b28c61c4e5410469673443e88b14ea283e8c117b4e55d13928c2bd332a4cd3741a22dea183444fae69f93911f09b34426c6eae62854530411f3042d5731ec47cc08a2ae62c657ca92342ac45a821522265589b166bb829cb528ccf049abe0f6688bd2ec50cae9210b54e42ee5aa8a6582ceb98a0abe1723458715f08d5ccb324c25e15257541286db8af8ce1a250c59ade8f84e4890afa7250cb30b690659cb99874fcf517a0afa725042254556c5ec5dd452cccb334ed)))
(br 163
(br 117
(k 8 15 0x5e95d0888af574c915d36c3eccf06496620d5b19616613e29cc10d29bac18a31665397a1825782bc9b3243eccf0af30665af60fb07f2f4b319e16917ac094e12228cbf05e97b564a10bf96f2b6de94f0cf5ed490548bd11cbd95e1523365a5b332cc50bf09f1992ccaea222a4304549b611a28c6d8b31825e8162a499a6284cc43b3a574a28598ae97a2ba578bd94f604c10a7334dd0f333c11618a5e8a90872cd9b1832fccb5b411d29ccb04c8c917a32c474af099505b304c94e3863f8658af38643b3636cb31810b517ec18af19641817ac194e334578db19e32c931cf14e0a73346d90a0c097a538889812cc644af3753357c57c728b796d66420d9316115e1af564af996525752f613e17a33a11c53952304af08b1922c44f8bd32c2f5115a543)
(k 9 16 0x11a1524399a19a28cc515e11614e334a918a0574998ee60956bd8302bd9775745b56917b3266054508b10e6685757b2bcb33742da47c1568f9112d4608fe334d11691e60673cd5b08d1e260849916b48b4ade18a9989999a16d57426c57b02335451463025a49d0578cd3cc898579664cc519526e8af9d25f80fe59aba5145bc3f8bd2d4518af0af9662be2f659b0a2423045a859af6688a183f9a20a196655af6bb8608ac8c132a2ceb68fe2bd6907f56c574166b68b4a860a18fe55af66891278828c9f07f584bb8bbaba11aaf96a22c5185a99a5983459b19b57409f1fcc56bca585748d57c6bcbd8bd86957b5b45ed8166c5742cc8d57c27c45a96c29820c167d5b3b4302a794507f15e5bcd111314515e598598c528d5d054946669ba6586e9ca16a24c22c2cc51a3e2f450428c8d33422c5198223e2cc518cb5dced05195211a5ecaf943152459ba17a2beae9453a4156e1813c1bc7f15e598ad9412f6498a32a41267985f9462ccc50b4b661e617547c5a5812cdc30a32fd6d07b10a4748f8b6a82af8564b79560bea3e558bd5a45bd5f50cf10ab059af6588bda822eaa18c088d282af977394cf0a095e29c598a095a0fe5e86485a51d2cc5e8cb2be33ca90a30bd2a42a4ad5b45d41ec569415a5430c992628c64d1f15e10e2bc226658b696628c7f0472a4604c52860a11dc8f8a315e3db361691336056d0ae88e549434740feb693e60829d451465044883cd5d29628ab395218329c2bd33166af85193f0a1374244cf18227cc513350ccd0cd8ab50c525411750931ec5f88f94e5055f394db))
(br 83
(br 117
(k 9 14 0x1931f6b78d294116f5cd5d17356456466d832de9f8b79650bea8659449a7216f5ccb2a822ca17a99a7eaf8142d1ade2decd862b2662c5bd4318157d4f0b98c15f5110b61822a4af15f284cf18a11d28a4a8578a130c54860966142629ba16613f444b9a323145481eca957ccd054ae628630cc1abe65aee0c333c116a199615f2f4db0b508b33c57ca797a3959d2da2be9f94f08350c5b5452f66691a428a316624c678508b332c608951b68c84fd430668db50d6f0cd2825945dd390cf4fc3354957c17b5256f0db4fd5d2a4584ae95926619aaf93f28653c50ca79b60b66598adb80f627ed99831860832a4db50c0934fcc1515650a49735bc1826e8cf1653153f574284a182d98a1ca36c62906a786e9733063143ec30d651695e54313f1b6315331430bd30c67cdd4e42ba6ea9236ea7abecb8998930b697a17aaf8549726d8a2982132132548b103e981394bd15f2c22caa294f304508514c12ccdd11908d50459545179232a78cea9213f304a933587)
(k 9 18 0x444b9949344668cf0524a2976048a32214cd18a9f9b67a8c98a79770af1868cb0215ec98658feb38bb9695cd452c257c53d330f329e9c88e96d1865154327e059c8b5b48d14f0c359cbb842aba8c8b39522da11aa185fa321b6548c51b41566586088d0da61af62f6196a19392ba61c515730cb5dc5b0a918a99828a5251f0b22cd1915d292548c50c65eca3334dd0ab13d29ec285595f0bb946b999e2f432cc90c31a228a1dc2cd3907728a4e543146658b997733cc10cb2be5d8608bb08d1432cc448c132c146b999e176c38bb8cf57c604b9a7e669da141143564a78c2abe3362b2b995f5dccb0b5a924fc3155929e13f2cc5cd41186af830c4fd4357c5f849ae62f617eb7946d3857d4115f4fc5cd4329e156a4b2e2e626c2bcc31960ce558a35dccf05cc65adaa18598b49822ee67ab25742f647c5a4cb0cf5cd5f18b33a166b98cb575410b6aba2ba50d694f45ed490cf0cf524b9a7e6888f864830d5f15f4fcbd1fc186af8aea7a504a90a514927a9f8cf0dcaceb4a866d9e21726045a53f0b927e518618cf24433cb526607d5945c8cd33a9c830d655045ac6e9650916145cccf27ea48498b999ea285dca7b1214f292c48bb61c33d3f26c24c558548930a90fe5e9862ee61c9b0cf2cd7b061c1fd9d0cd2ccc318533c1fcbd9ba595491814e453d692ee1b7614bb86eaca10a598b98b49868f9490a9335410b30bb33467a7eaf80f63f97219a558bd07117719c59c33ad22221dc1dd7723e3f98607330cb30ab2e657ccf50ce5))
(br 179
(k 9 15 0x3f861d452966d8908b332c1fce90930afa7231aa18fe5140feae83fa7252c5c5433b430c9c94512550cdb06582bd5f30d4b15f0aa605390931565b53f047caf15d32c61af63021b630d5d4645ac5dd5d2e2b6a8a6e84c89f892a86286658c53a42da57ca195b32c5d9da15d4fc57d392861e65acaf1971b65589c82f54f50ca299628a22ca7846545264bf374873042fd6b29e57461ca927e1868c8c50ae95e2cc4e4c35ecdd17127e5b4344618578598c315ef5a3218d4513f314db14b0b34fd5f057a7e1866ea861875b422c6295f09f2eea199617b5149c94b2be50cc30872da5d9da6684fca196603fa721daa19662be52c565432da5a4c115265853ccb31457c57d5d27a5a4bd99215e19650cb303f8993d41fccb0b30b3182a1852a96579862d22be9f94b2ec4f4bf3444fc52cc30a5b125484fca965c2d22cd3f5b419c32c32cc116930c634b31fc2145e54b2bd4336cf10b32be29ea1819ca92be166444b78bbacaa191f0ad0ad97a5943fa72088a9e468b2a8abd8b4860a225dcb2a8628a4f45e9523b9860af8fec49761831c40adb0267d3d624a92fce5)
(br 187
(k 8 15 0x52c9e9523f89f3d4c308927e2bc8891f2ec30e619ca0a19ca618c53742bc22457986668358898579863d82a4c314b2be5d8fe11f3b47482f9e20d6729562965199e23e56c0ce7a8a1a3e28c2942b56f19a286af82545cabe25456ade33543594504a295215f5942e48f8ab1fc9b0afa72514a593d60415a0712b57d19aa189b296889ca618bd95f07f14b28a578a59462ac2b6a2861a72599823140a291a2bcc32cccd3741e213a3f8a32cc2cca198214616a5999a2ba166d5857b06143304528b55bce90cd374334a932c182a585ccdd1733c4122b99ca2e63f8b996a598599960658c32a4509e20f12d4850851ba66830ca19da3a43f9822ca06d11a3356550ce52ac1863f81863f9e25483f83fae67293618616530d430ab0950a632d631365cc314509862865cc2a448aba599e22963ecf30b3374af33c77)
(k 9 17 0x16f09356ceb0a090aaf8a48ae8992be3162653f3042a4cd37427e8c93d28a649660b6a8a1baa79823347885255b2be58c335333ac26c3355f394bf0e51925d8a085fa9252c19a2cca91722ec53c9984fa8a608bf5b42fc2e43acbf5045a49f9412ed5f0c90a333452cbb14b3051936c2bc5749c9ba14f3045155b18517a2ba5996a0b561430aa798216a2cca2ab67482dea797a272ae9ba658e51632b62922c650d930f15a4ad8658a31e6b78ae8f32ca3121cab2b6612626d8f4fd7314313f2d42cd6b196c489f93624c2cc7b13f4742a45ccb518aa09e23742fa6a4b30b322ce557c22cfb33c5a43f82cd3f0b4a9ea184ca8a608b295d132504a90678fa2cc4c9ca29e30aa48598ae93324a34a7e15eb2872a82af9b60a13245bc5bc5cd655753f324a485ccc950c3242ca64ae661d5b0ed11d3255f0b6aba4e43255f29250cbd2cc24c57943165524c505e89915f22d4915b2ba9e9450d9abea19961f61f63b4b1abe021952a1ae628c4744755f24c2ba9f9e6678418ae8aeabe264b336ceb65c87)))))))
(br 103
(br 163
(br 137
(k 9 15 0x2dab78292b7b0a292be8beab2728598c51528e8ed0fa296628a96942a4adb2e31e1a6c596f0e30b53e476952b6852d8f152af857c7d0c51a61a6b695f1565a8718af9d653831669ada282af9da668668bd15257ce55d42a4598b6af214b2bc7285bd6d5e459b1e1961965498a0a76f4c88548c132d9d0c52ea5b5115a46accb86757f2d65782dc6f152152334bf0cd15e558a79a61692a469a96c7a8a2fa2de65832cc55fc52c65865b5e2e232ca165cc58cb99331657834c52d53162505bd15f27c638a08bf9af2de57c9f2bc57c728b7977304cb674354b586aafe1aac985a8d562c46462cd327c232bf866af22d2b696234a27c2ddaf0d318b2d431d9752d7717f32e1aac5abe8885bcbf1972d65bcd31972debe86ccbab162eac98d6ade19ab5874afad7810a57b16afa92ae870c335791791bc1bcb36f44f84fabe32c1563e859abeb583946f0e52ac5f8748bc8c2698cf96b57d4f18b075b3e5ac728cfb16af8ab0669ca2be4445acbb95f215793162bc629a62be2ac668729a63ad6f29c3043aca91ca142668cb8c519aa58568bb9222a45e88d34c3ac3948d09f2455f3b581)
(br 117
(k 9 14 0x5091a3e4f30cb97a32ec7aa609b5d54314314654ca70f30b51421fd8f5fd4163ca154c2d58b1c6b682d479b1618f38c3ccaeb16b69536cc284538a3314bf0469e63662de2dac59e65f94375c6cc2342bce313624c32d531570e30a908e5bc6b2bc658b496f22c4da8637b5e08b78c3ce55d5d2c2c5818ef199d1ed7b0c72a419d5e51d0f15b4505691525b4cfa82282658a70852d476aeaa1867d7919d23abd84296162c930ba8c09695b42d466a3abc8c08c0a3aaeb66af85148506ccbd1624885b96aae8bd8b68bbabad995218a152c08a48cbb022d2c7adaa98b691105b4b797a524a95d5433ec24c2dc9508512a4f8499461622f49b09329c24c4289b2e419a2c4a716a0a724c27d1115e238588c126c334b95e41365c8ab9820de26cb13a42bc4a812c4390a2bca71722a64da8614e2bc26c933141bc33e62ca70fe16a37a922f42c5112fc29c3049f03049f152c08c08a92babd95324c10a548b55240c64a8b49812ba498bf0c0952316ae90e0cbaa6548c126cbd3ecd3)
(k 9 16 0x27c2ba7196a4842cc575210e32d4d30b695d3cc768a99b66083043cca5879aba2acb51d23c4d50f6052cb5354e30d35dc9f2bc2da34d8110a0f33043f857cdb31c5aaba28618a11f34d5d182182c09e61a65f4b69e216a3c415abc8789d2699c657a9e16e17518e718ba9e6548234549e66087c9570e93268f9a61a65b45b8a90d331cdb0a583a55d10a2a45a8b5966699c60d51bc16b1bc7716a29cd30b552cf32bc284498baaa610a62cf31ca0b93e43cc7699347cab9a60de57936a28514910a16045388733e16ac597e28aa5852ca114b2bd77464bd833ec0ada2ba16a55d6d2355f0bba962fcaf86e95f5b4a915750c0670890dc9f12609653b162862ccaf17b302a78146a795e22253aee1122f2538b32864385396b2863b9a615f2861dab68769a610a5393e15f2fe5bd6d33e2bec5a820baa825ad6d3e41a64396d54c2ac1dc2e48515a698c0abea79b60d9a9653cc52da10e2f253cb58ee0ee629a616a0b71525a8930b5234a0ada2ba514c0a9e26cbf0768ee53d7b3cccd15312519729ca79a631410a304f16942fc69ada1e25d429d5750c31c2f42f4af0604bd3c49157c16e0af3c55f0852fca5b1e2baa496a2865eccd0bd0911dc0de29c9121453c9317219318c29c9321c17b574e91b32cc5d5432bcd338c2dc608a18b31c64882f49128a698b495219f63cb53ed1d)))
(br 171
(br 117
(k 9 14 0xd62bc152a99261525749b0b732c68c0de22da363c22c28a43b1e31663cb738c5b45b519169232518c554c0f921c5b82dc8528cb513610a2546ccb55742846288529cf303351902c90e548c56ccc32fc1b60a1136bb8f6518931bf1752d4474605bf5742d4aea7a312d385baee2ba9f8ae8ed18b2ee5c8bf1d229d453cc366086548cd1e25389f1ec6444f93632d7750c0ed2f2a2952382b68bc95d33a8c84585e90e1523c49b14517a5bc284f119a1524294e15265a8616a524c554d73143061962304e90a19da19754d2529e4d85b8749265c87485e88528c3786190e26cbf09b314314bb979038a222ee42a862f250d5329cd30d299d2fabc82d4b9a3a18e61834c952e64faba03794ebe88e8475975bc23acb8b52fed28619e233416a788c117516d1f45d4b92a4294b6ade474284cd29d7916d061ab214227ccd1715b58d1892ee27c2da42996ba9daa18718cb871b16ae8bf14315d34c6741ed8b38ca74fd5f)
(k 9 16 0x2861d250cb928a08731ea199a698788ae9720a12a4c314516b142b699a152334d32fc5e4ad94325e34ca1aee286ac9896bcd1831ad5aeea783f9435fc29e30d430ed34d8b32e18653cacb4e2ee18b51428d4f1450409a6a795ef185c8cd1432bc53c8724d8f52c292488a916a0d562c5786a8c32f2a18214ae96b685490af04295ea1aee668574af0cd634a586a93e057a864fdb31495adbf0578b519aa194930c5742bc66a8630c0cb1fc5788730d4b5dd5905494930c1e2a195e08b50ccd58d5f0e32ca50c2dad194353c2bd630a594aa28549430c1624b28f916354c699720578eea18298a35cc14e63d25053a8662d4f34c17e34c871a22e653aa68e850c50ca769cb58b58b60872d634e5958b2a6539a60af1dc62a961c613eb69652a658d5f334db02848d08714e30cb508e9825b8d78d7aba4d85a95e0b76bcc709b04d92a579e215e30c8e9492a46f09f0b50f1344ae979474574b901dcc51365b5493344645a8af19a16e4d8c8919136548304ceaeeb685789b1af62c74af6a2ae61a22942954f0c53c421c5295218a21c214548a79e25296a11a2a40d63396a5c8548f114e4d81dcf130c3142d4548b7136b699a5f829ca797947461826d79334122324af09f186608b10d2aba5c9d21da2d45f4a709b53c16a29d4519a5784a8a909b334c30b719a5ca3e0be98647549021cc329ea499a629a606397217243a3216a0af3a4d307d1a65c8ac9422f84383357d31e574305a553cc50a298e2a4cb9c62ee2b25748b1773b40ae9166298234a668589a6a78386cb8595972f2d9a9e5fc6ccbc86ccc553d7730c7752cf3))
(br 167
(br 187
(k 8 15 0xd63f8a195e718c313644c36e6958d4e5692ba605ab181222bd9c650ca98c0a26af83b88718f2224f8594c31428983346391127ce3031cc50c52851328c0e9444c70c72849b08736630ccb01024389135ea186198e7195ea58638cd1d2394ab0c32ba2ba4885b9432a6428c0871a423022dd4531c38c38c7b1430af38c9f0ee1e6438ab14b30cb50c714303da96639862dcc13ec64c9c850ce352c5147d90e1dc6683b83246e8c16947290a6dc3045e5451ca4859306e8c521c5c8c31561ca4d8366d8a8a28ac99212bd4b0748e30853243ecb76cc395591bb0e92bd7d574296575792863145799ab287d95f1d23143ec5c89095a15a648cd0cd2fa574c52bd8106707895e3b85794e13e668749720774fc9b47cd3)
(br 99
(k 9 15 0x51b7ebd9e63025ac292b5af66987d8d35b413938c930a114e22d8131a302222bea72574e30c354c3ac4e42949cb02574e324c7109514e5ecd357c1822caae8a4965514f30cd2baa986055357d191810c9a9657d5d0755895f4ca9852ba9c98a2fa122a485c4c1604b28698b1926296574e3071a96618b287ad4b30d8157c0e52ba71abee586bd492be2fa0c53cc7d8dd1cab2a96d98604850429f630269a8a35eaeaa617d60457d534e464c89864c9c9367d9af2be29269ad6cb8c08c0aa647c2325b4c298915d2dabf85e88765d53087145272574b4aa6d99f610a0a2b3e4d8a48af0d64284d8d328a439f613634c88a722da34c3ed8170c66ad61a61a6b5b5e1453a430cfb25e558668908cd1a638d810cd3025ed8d1815a40bdac6beb02635390d49af356c49a11190fa605975755f71c2ca574214e91792a61d2b5b022726291f34c1ab3ad810cd38c302624bca725b4a48c0acab182cad99c654cb1abaaf80e357c915742dd2118209b1dc26c8516e09b54ca15142a6af8aea221ba444774e4fb1712fe58c36c6ac3a4930c30fe509c6af857466afa61457cb2b0262858c699f63949b52da7)
(k 9 15 0x304f305282f4e32bcf10e31362b4e516aaf8768b509b394788518af38c2845a8c53cd4b02ba514953a45acc52bc2e4930e328c2c45e93f26cd30619da22c2f4574a29392bc5749c9622ca2bcb534cfb0b59a616d302a28525455ac5ad3967c1d634c9cb3e5755f0d35bc12669a7e15e2ba3c49c818aa98e367d8157c594314a195e2a6c09a64fc18aa48af5bc1ca3c56b2ad970668eb0eb182629b316b2de8c97e0b598a54d810f12ba334bc8c0afaa48618cd2f68f9a608536c524d32ac4e410aaeaf62f2c08c523eafb6e538768eb1af38c6d8719430eb58d5f0d33cc31e5586acb197b3ad5f1460ae93938d5f1e65a8d371c1c67d8204fb3cc6987585b11f34c5583cc71b667daf61c66bc558fb58c1563ec850d31f66cc3ed634e43049c94514316a69b2607d3e4cd63c3ec1f64293963d6d2424e45a49cb1a2723058157c2149c9e60499c67d89c9e6c984e55f575972bc63c63cd34fc1e617e38cb51ca3f8cd116042abe2be718bf1e63f8933ac12c21c3ba7e24cd309c9e611617e5187b126758d319a33b4e2c6be9811635e4605610eb5ec3ad6d0c99c6b2a5e34c10a3ad210eb5143ac7698210a72836cab17e668b0828d61226bd95b0eb1b63ed634e58f05a9d62722d4af0bd94e2ba2ba6057b3ec8f9a6302575130af18215d214499d647c72ac6af819aae98d2722caa2b162ba4e4a2b2637e34d7b0cd0b0a72c68b6a8ac79e6db8624c08aea92594f35bcb7)))
(br 143
(k 7 10 0x638af1432dd590c7141286b6852cc758cc30af94e2a6242af8b996eb68b698e27e7999a13f13f34ccd1861f6ac866aa650d770bb9ba58c1755b4ed0608ad26cd354c0b954cd33a42e62dda716e16cb50fb304c119a2dc62c9b5cc26c619a62ba2cab99592bd773cc5cc43852d532e6638b736d45)
(k 9 18 0x1a610e2bcd38b2834cfb69c57a8a2ca355595ac0b562d1d1362bc5bccf9732f617a60488b1666abe06683d9416a48e92610a6982f47107b21457815238b4e499c6af9d61bf1b64398f0f116aaf81e6b993615e26c3ec9357c0c0b167191157c575732865241c6af911594a73ac63d4565c0db63c870f32bcc582fd7317365c3147189b63ceb0474a7136758d32862cc31a5a8af076b2e272c59d671abe1e626c50c6989317e126af8c53ac1d60eb214e30e324d5f62da72dc0e32bc22c2bce351466ad63ac2d6578bd8b71a6a286994b4745cccd17f3acf30e30539c62bacb83ecae9c6b68e39975cceb05393eac859a3aaf98e05a9220748ee698a92e434ccd0b9192af9c61a67585d54509b14e758773ec1461daa194e3a44d82dd6511d574f30a71b7514fb019ab5aca798eeb983165b8928ee29db357cb59c628c4659305954b38d432e62c206f2cc1dce95743a5410a75acd30b31d252c5945a94b314699e61a6574a1864d6b14a6e86994356405321cd33ac0d6d9868ab22baa29c615d34cac9e67d95e1731da152574fb0c59461a6a194e75834d59173334a59e688aee0bf35eb18b1ade2deb9844c62cb19d6a0875a725255f15f1652da0e347461abe0b9aa662c3397e282afa26d38d3a8a5382927996a3c42de5d4c0a9232aad8a0abe89844d5f2dc54c14938cb557d6d05b8a4af2af8af9f675815254d653ec39573296a2b2e0669c65fd6d1792d60ed38ceb2a6c08a9ac61413a4798a9113604b696319ab987581ac4dab619aa9a26136b1b5e1d25582a56328aa598e15b2ac5043a479a72b9832cb29632e6a0abe0cd1d6af8ab4fca2844461852a82718a28cd5e4334a29daa5830cb51820c15945da8a3acfb5dd2f)))))
(br 143
(br 125
(k 8 13 0x6e85bac631d490dd2c6a98594614b496a6388752cc30bb1a616e608a398e10ea586098609f982748d32bd590c105c9825b8438a5146728609a61a61931ba4389f54cc70c12b2294b4a96182ae8699ba6386390e0a5394bf0c71465b9860af92f2dc4bcaface1a6bb8af98e6e85a8bb9827495ea782dc5dc4d94e60829c5b9825c8af04d9a616a5b8b3947304d106097e32627cd31666a8638a50a730c30cbf030d5d176b484d85d91a608b32dce504f98e1a2136608c72dc31cc30c709f30c5dca716e699da026cc127cd3064aee5789f98e7485d8af0a7176548a9859cc32bcd318e2ca4bcbb8b19862ce34ca91672ec2eca518331cb737545)
(br 109
(br 162
(k 8 12 0x1da2ae61ae2608608c318365c2ccd359c34d5d0769833056d0c709f066a3253860ada5285296e2ce2e652c872cc1a6598c12bd9359cb68a997661967089334d30cd50c1412b4cd2a453c3f96734ca998653cf514a2a661a322a6504a931c30cbf03356553c6a8b39865b82a5670d35945c56d1673ccc18b996e2da505472bcdd0bf2865c8a93d4b962c2f9a6538326a78a92e4c70b69192e429d4321c50cb68b3952528b984f94114f594b909f294b75d4a75b4b98a7a322aea1829d1921c27cae853aca5484f94129e5b85b9733066399a0e9574689410c0b36a795e9f81ea1eaa78c334ca70619a65b830d6732e51caf061aea63811931cc314e56830ca72a42e4b708c8c32865694a728618d130569)
(k 9 15 0xab969304a083e58d2ba3b43e5472a66346d1532ca525210b99873e4a329c18b10e61cf929d5715f1492865398614928e30ea190e1da4fc2427c94ec589f85bb1aa087c94130c9f0ab9475ac6345aca350434c7c95f29c6195e31ccd028c9f89f3c4af05e8ad2da1a24f9e2b484f8b70a3aba57827ced21cc108714714e5785195718d18d27d9b18e1da5b8b59aa5953f04fced31a2ceae93e2bcc13344fc6889fb3618ea58ab86093ea19532940a196d27d5718e2dcc12d261ab20d3274604274bf0ad0ad57cc715d15a57cb739418d15a5b4712ba4f9820ad27e374d30a39a62dc66cc13cc2da608f164c0bd2fab496d3c457cc150caf09d06998e31e5b8cd96b29c5a489394634f90c710e798e9574634b70b72ba7688c95a15a2756919315ab28c98f95b4c12e457c57d43050d8d27cb69820c2182398c690a274b70c128c2f4b695e2d26342fd6d14357cf1057ce5604a5849b266394a0f961c9f8c3a4205b63431acfa8657c6289f9a65384f8d30a750d570a727e51829cd3286578d7863d3f182698ab2be5b8528b731ccd53c2ea29c50c31d8d66c59c3b57527d3f13f0c752c3c49d6142ec549470c328e28e7c99a19a31d4f1e228e1a62a4ed0c75acc38c38d353d3f5b4334a5853851a9e9f830e53853a9e2dd3f13f6144fcb3485650d30c5042a9e5c98e28e538448b91a25784fca70c70d32bc34ca753c34c5b9864e867d470c75ac688a198654815aa78a39a2578274d329cf15a4f5))
(k 9 15 0x5145384696ea2b1a16eae8ae97e688c50b30b32e4d50574ac9666a8c52bc2da6a98616d1a21a2ae97213e2dc574d5564354614ae85bacac09ba3263756d1d2a795e30c2ba29e6e95e26c5ec618d295d23430cbd9ba5b8234d10b713eae82dcd130c5786195d375190b30b3136ae8dd16eb6a8a6082947a89b344578c32a41aa0c1355592bcf114f15704a982538304a71dc56c574ac8254a7604c127c2eeab84eace5b85f81da3b982538b72a42fc51d3f0a922451cc10bebaebb8bb8a985f304a726d4505f11214f1dc274b71470952dd5d3045b43445498253972112181374a706e96729ca90b3912a393f145061a8aab8a295715244817c3baee27cb2a7e2d22d25aa9e5b9ea29e2d253d770b4a9ea29410b4a9e1860cda9ec099325416e4aabaa2859d5d2a4dd0a08bbaba59d4515d56466c3b8374952dc2aecd93ea7a7e579a60c55b44d85cd770d159cab8a79672ee09b1b55756c5d4504ad13630c8909b09b1863b982698bb89b18a598ab94f13f2ee2ba5155709b53d7b0574835ed471412ba2ce6a84bc2a5772e66eaae11a2ac6aa8eb680ee5057716a9f9670b551c6e9a657827e7691a26c6285dc628a914559c2ad475b4af21c2ee2baa786095d5b48314530ca08a0ae615d13e418c32ee15727e469775cc2a5413b41654fca79612924685ecb69baa08f92ac29e504ab0a2b4ab985ccc5a8a28a5595909b53c2ad775ecd1028c85126234d11021ba41817c8111227cad0c31dcd32dc26c548a396a1022b6448c31526986989b09f282314930c5234548b996716f53cc59592dcd12fccd)))
(br 151
(br 113
(br 91
(k 9 16 0x1da2daa797a30c5047d1f63b4a90cb18618632ca7a423c85d4c314f4847f0ab88529e648ab9863ec3ec6197ea2857cdd0852f5391221395a4ab86ea8a1774845498618607730ca921c44c3ed452444fd1d13911d514a52ec51ca78bb2c610a2ecb1a8a0c93ac5f8fb2a49c9461863ec1ba9cabe5781ba3cb0e09fb0e53c611769081a2c3a8a14aa790a2c659cad8684a553d391390b9272272c082f51d14ab4a9e27248842a8ad7830c6eb5e2d22aeb69492ca2f2b196761ca91631412da5d49c95253d5f31c59ca78c0842939302a7865aae52855c24d8b58c32d7730c2d2c08cb152a2830e49986152af94f17e10a2a4bd15f32ceb39410aa78c3aee56cb1939063c65a3ab497515b2842f5611612ea27250ac61894f45145a53d2a45daaed784e4a78f56bd5f1571691b758cab90a1521f47c834485295871872ec242a795b2d2c98bf0b6ad2af876a72bc8d78619521af53c6bd572140f95144fcabaea4287595229417cc361c55cbb17e2d24fd5f1654e58b05a58727227257a9e524a29473ecb5)
(k 9 16 0x177335410cd53c33453d5766c6183197610a2cc6696a16a3f8619f60d506ab265aa8a0b31ba4fd87059a8acd99a5a430e66b021491965a8fe538285211792d453c16b66cd11422e5451792d4850909722f58117928a5d98e12248430cb398714e668428b099a5a82d4851fcbf02f4eb17d53c1872f5753d4c714e33a59c294a70a798e568b303ec6054f214a52fce50758b394a2d2568a79ba6395e05298e3d54b0b298e9c83d53929cb504399232c2d4c308b27c30c27ca5169344af3c44fc2bc5a8ee0c32d657aae1773345f90e13f16a578d09e24f81229f99a29e4fd810bb99a5a8c6861b0a7894e4685795716929c728b38b395e1a2bb95714929cf10d79795a414aa79ca6380bd2bc8730c4f8bc8c39ea58c6046058d53cc714f29d391fd5f052593176ba8a0b1a52c5845854b018b57d8d2cc635674fc29c509672f2abada031d3f1d6c3ada52ca4b022c22aea4afa27e55c5ac32d4157cad8c5a920a531cbba96ba99a0c716a3345d83898617e438cb2942fc2fccd28c10a7596629ce546406696ab6a8e55cb38b194521c61c1fca28ee2d62d2888ce0c59d65b549043b129eaae618a39453ec5043c45e9862fc0ee3e84732c30c5f96b28252caf99a18627c27c55ca511cd11f65782ee2be9fada668af15730c28eb48f914157d130bb1870ad20c5f99a17e618fb0abb0e324618831f6cba8a5383e9792ca7a8a730e2d4c28ceb3e33a615812c60bb93e668ed1395f57957c30c6e85a9413aca114117d16b16a9e8fa0eb2c616c7d3b444c5f47d374186758dd2843b579624312b194513f57d6716b3361425f8bcb0e2f2af83b4eb16957cad875a7e3740ee238238fa528bf6742ae64cba8a2ad251d9b17e61cafaceb6861d6d17f2b62d2af9d660421d4515f2961ed7715f2bc524ad94b30cb331ca9))
(br 125
(k 7 11 0x6182e6a294f374b70b297216e2ca53a8a6049330ce50c1149474474b706a8b75b5452ec1825b93e2da344748bb14f14f30ce52fc183324598a28c529e498c30b4a8e272af8c3a9e6e96e0c31b351cb718754c873ac27e1d6a494b29e1d6a299210e74865ceb0eb5dc5256d049b264e54f053824cb75ccc1514474bb8b38b7514bb374af)
(br 117
(k 9 19 0x163306af8afb2e53c66c66d4f2beab8a785ed4f32444cc1996a38b68658528cd5bc6296a2de45854854c475bcc306f1412a6b78b79162de5a95761c0855b46596a10e45a8e5f81365e8514a78b544cc91af19728e8987319728ec199616f32cb30bb85a921272ad96f32cc31bc16162d470b356c62d4f15758c55cc30a09650c371c30c9eaaed18b35bc2c25e4508c52d41bd4707322d832fc514126ab96326c5e4b917e1462c649a9e18328c4994230624c0fa4998314158c5854729e4d8d99792fccd0a29da67451424d4162c24cc5a9e6e86696f2cc12a4996317e2ccb7986c38668b516d3b416676a722de24cad9863020fe6196353c4e44e8b29ca17a1362de59aca668c517716d60cb1996a0abe5b864cb49572c6eb849841b0658d5f0c9ab660caf862ac62ae56c7489c8e957c5982aecd95f24c5b98a5a82eaa995b2aece85995357c5b4a0939314ed15f16320cc371c55cb19532be4e44e46f1061261523264d88c9523349b16623811c932dd870c98d615326c4727c09356cabaf63148302f4cb2a45b8de292af96a15b2cc56cb195724c628a299614524c9b1892f6136b09062722c6a9abe768ad95f2c62c656ca117aa0824cb309e9522cd5b30daf14916d51cb295b16558c58d5f0a106f32c60ca9abe04292651d8726c2945ecb695f24cb318a5a82a4b315326c6284994157c18a5284996627424c9f136659da13957cc35fc2a4af963272272334548c52d420c61cb322cbf0932f616e0931ec9b27257d7d0b69824842dc604c15145f53909b334a10c92fa09332ced18d2be464cd08899ab68335132dd7918906189b6049cabe748584cd17d4e4c553cc7)
(k 8 13 0x3754f18a375571e2538a909310a23a789a21a22a41a2bcada314508e92d434426c24c6a94e17e4396a598508f11521525f8b530c344618688f11190c79aab68c52d4bf27c1825dcab96a28aa0af62d23054f053a9e1823e45996ab69aa1aa618608b531423a5154f28e6e95e04d9a2ab8ab89b09b08d5b5472bc284579522ae2daa38af31429e5054717e3b85f8c521c344498c50b32bc9f3342da5987a8528c10932cd1308314e619a22d22da608619693451907a9130f530ca78bc854966b69a23f85482ee2ccd15d4cd07a9da9c8c09820933445c8af5a4344a5314c7))))
(br 159
(br 99
(br 121
(k 8 14 0x5994a3d4d1038ca55dc5c868a3a2ee6687195e28217e6d90e1722ee2da20ccd2cc5b4bf3aca90eb0b910629e569b630e12610657b5e718b384186b5dc2ae3e96717cd10bb8be21c324379d65996e2ba274eb0eb5dcac858a3a146146578a391d1823b92a748d107495e5684ccad8be2663b82c487165162418a395e24d672e421c5786086089157455c5788527426466cc3abac09393a45497e0b3a66579f66987596d14b0f52b4b683aca916a8ead21d623a608494a95a430aa791d1252a49d6045dc1826a8369a657843841aae1dc2dcbb95e0932bd6553c0b753d8909315ec08abaee166a48498e916e36d654742445a845aae3064997315e75aba1655b411c418bf3ac5954f15e10e15e27c831561dd773343ac564af2ee302a78f5055aee5eccd4e4c5)
(k 9 18 0x15f055a662f832ec9ace418bf0cbace60c0fa7a96d5cd9f12514e28c57d332bc4cc232c996d59d4f1191b61832bcb72d62d22eaac857a3aaf94f0b715f0f52dd770b70f523aaf84faee1b6b595e1ea23a1eaafb3e1ea2dd770db23217727d5f3342a49c8bba8a5286bca396e36cb58668a957caf1f59d0db2d62f660c5941b49f57c2baaf96e2beb595e53c4cc9c857aba16e57cb5bae15ea5aeeb39c607b57c2be594b75dc5788e92659865c831464cc19a3d4832665ad4f3141ea0b936d4f0b921cbb87195eb387a98a69814f5751d2be6d8578a28b2a3a2ba4e4af09f0fea79b66989b3a430e06b11daf24c1f4e318a15d6044f91d09b12629c57424cc193e1ece31873744d8a724c998574c3926718d6ce8ae8d30b538ce90e326632e24c38daf1f4b70ae93924c6698a085474504ae8a918123a595971814e4324cd30e49966af865cb714e3a4628cb966bb85b88e95d57c1ca30660abe0998d64a96e13e4d85b99a0bf13e9985f83d8fa71952ce81c6aeabe74821d5d34c34c548cd3145242c5113362bc366c38cbabe66c6692659a8e37e1af20c7d1d22ca628af8538578930a929cdd674564e914f31466caf97e998b295f1d21813a57334c29c5f82a4a71a919a6292614757c5959720c5bb066d9d60b594a1464ccaf2ac3ac3562f4eb38cb9abe0b11520b55247b0e327c2becd9972fe5ec17e3dada5e9d61d6444b951cfb))
(br 91
(br 121
(k 8 14 0x8e8f51922f62dea78a085f6cccd0db2bc126136b999a374649d623a17e14622c9b33422c17c5f99ad9861ccd17e1872fcb99ba2ca648608b2992cb9d61733ac6882f99abb9661da5dc11cb326c795cc5f8ed3ac52455d3309d162ae8bf08519a549ba23a16d3b4ae99a36cc10b115d594c911d0735b4b992118f2e6ab97b26c17d773345dca9344698558c92bd9d17b0bdb7e6984ccd3173335770d31921454cc3e8bba9e6e8e32bd6711d0a30a353c9982fd8f55ccd05199a9c8668db2443749d0d11ea5a84985b17e75853cae9822d4574cd2bcc5)
(k 9 16 0x3060ac95d2ced7b065788e8f5068ab22ba8e95eaf85a85dabe5142f4ab8ac9ca5c854857cd32d4f5031eac8aeabe6896a2be6995ec58a282ccb38e51525caca1a657c57468ace578a1816965c7f13e2a43ba862cc3b56734c61cbb3d57707a9a630ea1869acea787a86986690a7c8a2a821ea8e8ab84e4345693d4d30b49a68e8e511d3042ceab8428be08e51851d570f5244a73341a67a95714761cb9a8ac589985a4b2b1e728c78a333420c20d8f2ce62cd353c34cc694313310a358b6ac20e64cc2f94f37462ce32bcdb055d8750cc588897314f2e6648a19730792cccd18a0e594e2cacba862ccd35dc53c53c998d794f1ac2645997e6db1e0b4a6624d871972821c60e6699b32fc1a6d98e361c05b2fcd31a52ba99b86c5869869926d78c382399734c62c6985058f2fc70d7b2ee31ec3b6609f34c5f9b624cb30bf31547166564c5b1a1736358930a30ab68c2aee33a166c58cb8a750c2cc9361c3b43b4a9272718698254539a6a18c90bf3346296a0b334c1666997a2de4e4dd0b32925945d5733345ccc55040c5181675692ea8e82fd8f56465cb983351129d770dd0a92f427cc108517a6685396a3156d4cc16a0c66986e8d324c32e9cae6c58698dd0dd126b986e9c60d638d77136ce82f4b2b661976ccb6b562caa48bb9975cc594db0c118b2e6668c924cb306692626cc55755f051cd3aba5f9af1975cc2fd5915d16a5055f05b54109b574b9bbe0bec38504dd066a824d8e36bc1bca085ea4a1169997e19a1ba4994e35e2e6db8b698157c29d7715d69d8b1ac574325970dd17c24c5e94e13609b1cc15d61c9b1624999236c654a29ba3021ba5e9c6d78325af06eabab98cb97757d8b1f411c24daf16529c26c5dca709b65d730bd2fcc502f8a494e61d6d0bbabe29d591735954360ceb))
(k 9 15 0x4444cd5713361c61cc93ac49847466ace1263ec2bd6729c2ba19a49b16ab9c6af8ab05c82155f3341c4af022d8b33457a3228a549c6172334578ac8e324cd30cd13e13e999831c617a2c2c5b662ccb10bd3ec10ac593e08e1d22d4870f929c2145e8733ed9b34c334316698b321c366698cd13e5eada11a17a4d8c90a938c7b0b10b55245781cc3db660a90f643ada60cbd314eb51c1cc5794517215227ceb29e1a60b334c62a3a14f55cb395e0853c42e643862aae60ada0c555c548a390a75a4a0d33c4528a91672bcd10a38b2ab2578b914521c34c57a9e26655c375473ac99043ace34c1a68e9452da57d8b0b39a61a672a9e0a928e60cafb167582a4489a66283595e539b61d653c10e7d9a60f116a302a795d2666988e9521f21825749915d2d42eac7981334c555c6042d4ac8cd315470d10cd2b22ca3354f15928e5798934c53c6698ab383e42bc3e4a916ad298a38c34424c63c9f314cd0cfad660d670439f619aab8438cd2cc34cabacec3818a75a922d61aa3344716a314af0f955d475b4f3)))
(br 163
(br 95
(br 182
(k 8 15 0x2cc2bcc12a45a45e8fe2d231c788689822e4578c7850aae30a2ceb495e6a84695b334f30f30f35a43cc62ab61625a4b30f115e10a599b6698b49f60b919a69868824cd13355715e19a2bcb79aa1a2264a28a936cf90cd0a909b1672bd45057a6655ccd3ccdd0b50d31572d4910d315e788579132a408b284b38b356c6e99a7184daba11a9999a3c4548db14537417a524cd2d4514608bd0b11822f59d05e88523416ac596e26ccd05e9526d85e98e35831c6596a1112345b85b9526682224f8b7334b906d19a234c15e40bd2a4608b50b12142d4b732c1823724693e2a64d8f33340fe5e9b650830ebf97a17ab78a08b11523046e85e96a1e62dccd63c3c4668b518f61d490dd19a8885e8db2bcb3057450b4e2ba495bd2a4788cd1822925a8a78b52bcc5057c244549a6ba8af8d3574b497a132628c13eceb)
(br 175
(k 8 14 0xe50db3045a47195e26c15e698e30699b638d5d53c302ad8639666682f46cc9d6042f4cead237433ab49523c4b78c58c0b863167184fa661871f6c0b06be82b24f99a5f4564bd5d45fc38c698dd1b6c58c733a5d4bf899b0aacb3619b4ccc384f9a6a78cd85bb16d98cd84f98e33ac5b061b361c27c1ec4389f3a431c4fb0acd86e8e362c27d836055d3ac14232c16a3d83db225e98307b0830c74cc65b064f82582659b21cd303da6662c34cc3b665b8a48af17a07f2f59b13e599d61e21e2b48b4b02302ae8c095d1a6669c68e85985e89b1921426583d99a13e2f4674c915d334850c919a2d25aac2758be8eb39417a2ba5b9d66e8ae8f10a733455cb50dd2a4579c61ba0dd182f2aba1823956136d13)
(k 9 16 0x9f13a13621c4e9622ba468853ac18a5386f44c3e455cb78beaba15d53d693ac5f45f55d44c690af0b48bd274728b896a7583ad5d2d2604c156461c674c5aae0f955cc38ae8aeaaeadaf22b60eb2f4abb0eb48b48f115b5756b47460438c57aba5c857856cc11ba2b67c84caae1f224caf1795a58115b16732c6bcbcaae6755d514113574ac9e61d2c08d799b16a1cc1cd750735a410eae85aad2549d615e3acf11751d6668ae8731e23346fc8897ac0875aaedfb0e5aca786059f56c61ca78eb28a5d4c095762c8715728a0dfaf2c395b604ac83acaf15d6fc7cb1653cf30f91873ac62c62ceb16461ca79f60cd61cb32dc604b88a2ab6179605570cd5842ae438f90b75643356130a16e584b35d416678843952b4b1e69b6617538c13e5d4b09d63cccd161614be8b585cac27c8728c114523a182c08cd3e431618233488b364f8990c11726d9d6bc8226b0b0e04c90ecdade132b58438730993ac1ccaf36cb30b91f210e758759827d81a2608f9145374a09e61727d8609b61727185c9ca2ae17d574bab163c66cd5b1ab1576ccad8d9ac24cd870bab6e63cb498760c19a998c095960d6f3acb708e9b60cd30289860a9e798a79ba0ad95d6f4a7899524142335592d25858109d15d2b65494f1e25e87995e31622c62caeb4eab8b53acc56945745f4c085f58132ab48798c11ba1b672aba898a7860b025c8a98db15d38c2d2c297d3955906e90a1c60d3274f90b9395810e50af234394ad1ba1f2be9520d31b6608ab9ba32c38caf57545015ea29662ae3d9c61c66e8f933519)))
(br 167
(k 8 13 0x13a374374de9823b424ce524a2d23d4284eb0b13957d074ab615e6e85b8e93ac24c6e8af305450dd0af3056d02fa499d6728c28eb4842da3ecdd0b72da75a8a1b63744442dd8138c604eb1f6b4834c3ac6b1795b41e66d8dd28434caf9d214226cfb604c11841691495e51d182394c0b4a1f61f6c0ada1ea5e434d710d29eab68f68b8ada15a182b6b5a1822b4ed17b3a5815148516716e26c628b68b72be7599a1963741d24f81ecc516e27cbd3ac59cfb057cb693e32ceb1f65086e87495f18a7595e1133741426e99a1263d87195e0c514227c579b63ecc117b0af12615ebc8fb34c2bc7b13e24d9b1c6af85e8b715f24c57ca10b12bcc51c519b7456d3ad810589e638c6e87b17f3562fead8cdaf61a6c983a59b61ceb5243ec5b46bc285871f65b84cc9f57ceb4455d)
(k 9 14 0x15b09b2f67582f2549d634c7d94e0fb60c539821c63ec36cc11a6b3838834ab62268c810a749d63ec9b07aa32bb81573ac83226699822b6304898c3869b26758608359d6bbb4ad782a4659412f66e8749821522d2cb85498a34ceb0a70d35ac29c75af61e65ac1ec34ceb55c3cd7703e9d62cd6965c44c598f31a6b3b7e23238c20ceb1361e60d671828271b2e4196e3142ba748b31ba69b5e578898cd0f61ea334dd1f61c63741b630e2c4eb5147f19a2d56d07f15ebd844c579ba3cc27d9d13e16abc8b61265b4bd8de32ceb0bd8b627ce30af0931e63796628a10e27ceb3eca915b16637429c579d63ec4f98a18713e758af26d7f054b6609f16a718dd67c56c27cc1166ac871a3a06e95227ce3166668c193609f3d47195e2d218317933a166bf8285af2fec2b36ae8cd56433a35655c3059d6956919d3343247a99d0c917a548cd5d42f466cd98bfb0a126c1a922feababa8e823a505692a419627ca91692d460b4a222222bc86dccc9523159d5d42d417a8eb2e5fc66ccb0cb60c33a3059b30e70c675833564fabab68c897b05389b15233483266d7b0619a718d327c2ba3d854874aba34c9f19117f27d6d0e317f4cc27c6d94e34e32d976159b05ecb717c1332dccb65c3062f93e0cd27ca713313e38d7f475813ad5f)))
(br 117
(k 8 15 0x69c30e69c9f28419a2fd79024d8727ca14641d2d389f34c0fe29cbf9656fccb9570aea72d398a0fb46429cd35dc66c302334a11690bf574285815e47da3209f24c3d9360a48f55e46593e136498499d26982fc6994e1a64998aa983d87d85087d8d6719131a61c661aee5b84293916d2842da608d304e94234cc90a12dd5d15d1f427c5f9d209115eae8c115d5a49c98a18a669e634a19a908b18508c55b45b4704853045f4e52ca3358109d09d5f4b296d5a45944f84f8e96043046047490a4985099a0a14ccbd9632dd8d07b07b4cc0f69989995e29c699b6356a98bf9b734ec4ac6266dd9872f61974cdab0a10fe26657b3630ab292617a0cb2ee9988634e4189998734c3565fd3324c2845a98719a7193eae8574614c16042922f450aba3e8305815e4574fb1490c1604e919a6185747d8aeaf2888bcb1a1ad69c71d8d17d17a284698c516e56db718d2a6bb8cd97d65d814e55f)
(k 9 16 0x55c6484e55f16e5e8b6859c7157c38cb73d41c4c511117a7d8574b58498c515d3027493919a284f31b434c0f552cb50e94e466abe71ab61791795254509c98a6684845f539296334c50e54643b47283958d2fab4abe30e57cb48ab0f364cb736c524524d13ec1a2a282fa498870fe728cd05e8e25f53957c61c21461d395dc5dcfb0c6a72af96e7194a0d64cc1862ac499d2698e50998b297232c5face2be358578c30bf16b55cd33a457cb70712843b457539314db0a598a18a7482e4d30d359c59cb71792bab6865ccd977172ae98aab85dd5d2e21b6575811815b4a111909f1aa628b72ee578ae8b704aaba6896d4440b934cad0fb47415b326172499a61a6c492a6155d1935b45b8c5594f33040832ced796e0a16bc3956719aaf82644eaee1561ea5acc359caf95334c46469cb70c0b4e21c698c6aa6615812fa15eae96557c1a69cb1219a574afada2be5bace15e1863f85785f90e0ee499a674861cb70bea720e2ae8cd57ca136c2726d98a0b738c2bcc0a661c64740e2438b730c4d8618e32bd5f2d6136a98ab3ecdd)))))))))
(br 144
(br 117
(br 131
(br 153
(k 8 15 0xaf5f4618be96e31a34d5306e854aeab1a925c42fe1a6c7aa62a62deceb2232c9f8a9a92b685dd7d18117d5dcb8b3a5d41e6ce8b7aa631ebcada3155b1935b4c4b1e31eb786f58519d6554704ea8eba8738af5dcb185bd6d56c54d3919d28e9f8a3a86b486986ea861ba3144eb0a286668284dd0a197a34c5bca9982c68e089d31450c6999ace86e89d31a3359517316f30c50ce71a61a6cd89c8cf8af50cceaeebe839c39ca997a6284e996325751770c164cc786e8205bd314524cd0c1a7e54cb797ace8deaea32d6d56439c578628af0af05798a738b99a69caee54c5cd6f0b72a6bf83257f1ba192bb8cd5245fcc58f30cb0c13259718b19d65c609ba15e6984f8628d32bd7751d5d)
(br 174
(k 9 16 0x7d0d331462cc29972cc32cc5926352508658b31e634caf19330611227caf19b5ec6bccd99615e69b3a18a18a57c5bb06306bd8bd9e618ac98d339c584798d58af2c2c18779bd64c2ee548ef1c3314afaea1de67c579a6c08ba89d1422ccad8b0b0e2542a4186cb93a28e60caf1a63065dd876747d1421bc2dd610b1b064d85b97b51c116d186257958cc3abe2e62f2b185b8cb60c6198e1666997a0b35845bc61d7728ece99a33e16f18351c61b3a248bd8d782ddaf5ec7d584dd52415b594c58e71a7362b996d304304bb8608af51c51ca96746746756f16f304dd17728e5ca8a2da34ca3aa632e57c22c22c739537a5ab0c536218ac499d59467458d896f431c31d9d0bd0bd2a4c90bd2e42f4604b999d69c65c3f8a9b3a738a9aca62aea16f172234a1173674234bd0af91a738c9a8e1a765cc4aa6608cd97718954d8707fac62cab995e0af3245dcc30c3374324c9a8ebda6e2fa2dc6d89316319ab286d8ff15954cbd17f16333e629ce18956cb19832a6658d319f0c11bab79632bc39cb28b18705593057357d39)
(k 9 17 0x65845834a7e66822ccb234528a9952274166589a60a1334334d32e42dea98c5ac26e89c813ab09ce9f83353954c5d4b08b493aa398a2b21a6335490c539c57a862da62c6fcc5ac254c33a66833561374674a997aa4860869aa6a286086096e2f41525e8b936c36c4f8b0a9266a86093304274db16d2e40c2b08d32da594bd0bd31c27cb089f89f97ab28b0a8611d2da3986d0d297a3089d152a49924c854cb10d3152608b90dd2fc1a6a997a31c286a999a45b0e07936c578a9161274314b901b467143274db15e5e84e89b98a638a38c517a274cb09d17a6084e8c10da2c4469a628e09f305530b79825ed5f15361c275610b134ccd19d143274b69650c52c434cb914318a1a69c97a11a1ce698bd3042f4c70c51651634e4bd09d17a609b617a04ea3ac0a8e272a982b64e9632c5490c1514cb26428e6282dd3928e5e85d4b096d2ca28eac85ea72629ce1ce608af9732be548f10cfabe5cd8151c5ec24d9f56c2e65eade2beb185b56f16d3c55309d1e2305450a291a54c628a997a9c99618157c2f462ade0d32f53931c28aad9590c150ca4863c52a72a989c89795350c65ac228a2f4b0a8e66916bc85bc2c6bb8a9b0e5bd6950cb28a18bb06495eb7ac204f97a2da7a85b9cea196557c61d5b05798a58c778b197557c594ba8af5bc57c5da8654d59049a5e2f20ff58d652ee5d55b0bcaea31a58d5357c56d6f046b3a11a3bd8b16f30a5d4c50cd2decaab233e17aba8baade053ae6cf8af1735bd7d50d390788b7952658d311d2ea50c2a63e89d6742864e87d0dab09922da3c428457cb7996549431a65e82de092508aa33a4e96e34cdd1431432b630e4bd7b2de142bbb3a66a921de5dc6996d31650c0c15bcef1a65b4a1ae61822eeac8bbab6bd9530dd2ee2dead8b78a954d9716f1532eecbac62f65bca9a5e2de54c295432da126b18bd836cbd94224d9d56d87514c3)))
(br 151
(br 125
(k 8 12 0x6e8c318227631e4ec5eac21a55ec5856f16518727cbd98157d490c12dea28cbb02286db9c661c30dc3032587694126584c91c6c0b0631a182b28215875b59353cb715f064abe64d650c9514192d9867b469f81bac697557cb682bd872eeb0a8613f33c6ccaf52c61d5321c19e36657ac20a35ec5e94f52438c3bc5bcb714b2bcc914b15e5bccf29eb28619b357c152428c154d370a593f24c24cb695e2725b8609432a65d8a18b709357c628a9176618a98428c10b72756111d32ab485d8a9952b69ba10a1da5e8296499422c428a23c932a4c133ce7)
(br 118
(k 8 16 0x1bd30a5eca918a3866bcb756c52cb78c2af661ccc979072b0ac08be8cb6255f05486bd9756ca1b7a0c754c5198a18e6242dd97286658d7af65bd750c105e9c632da51872cdb729217aba96e0a49365b89b96632c26ccf09b13a16e609cebd8bb85996f4ec52473b16276276c699a18519259b02af836ec685eaea61cb708513a17a5b8c139d4308b1460b739c9113b2ea608cd315610678c495f31c26c314a939d5309b1822a426c638bf31432c7a8c52dd5b14f0afaea31d5363457c598609360cb314afaea27e122305752dd611632bebea72073a8631c548c383d5756bc509792dd632a6a28af85f95f61c27e5f99b09f61d771851960a95dcbf0bf64419e9f8c12eaaf82926489326c66b0e5b84d854a921265985d4a93d43d4c51792f4524cb33a6386284293627e19eba9632a4608c9867982214a139d6d)
(k 9 18 0x13a31cb71472da71858cc52fc10a638e32f4085475472fa10224cc50c52dc4dc6294a18a548428bda8e2942045496e5e82dca397a5c99e17a39c33d6d30454c39d630499ceaf854ce769c39cb70314e754ccf97b65c1062ea304e75ecad9612a6a385b85e98e51d6f32c18a5ec77a6e26e5f8c386513716c61cbf2dc33c5fb4e2a64e45255f2c263842842ad2302b0a8e668ad8cf15b2de292af96e2fc142648c296ebb8b68b796e1895249cabe63858d430a91435f44784794265d4b08f54c5b9ce19d584b88a588f0a1305650c52e2a9854a922a6314a4aea0c558cb797516f524b74dc1de638ef182638cb0c72bd4b08f0ceaf8bf0cf65c0cb57c9321c2fcaf96e09c99acc851ac618aba8b715e305370b1af632ea18312b1b3e65d4b14362c304524609262dd5f0b698aa99cebc816eb097750ca486296152c5856f1372de5142dca4aee58c5bc3157718958ccba96b28c08c2a9217d52cbbaca2f69b93b2722c25d54357c2be49aa6d88bd9431451432dd632de08f39c52aa6ca877866952514b195f0549e623d4b0c71cea9823c8708f39d430c928613a7285bd432926e8cd2dc28a52ce72de2a6334234778cd52d653058730c1850c528a52ccb185325ad1852f2314c718110aca93a18e28c244b70b730eb085b90a3056517108515f58423cbc96e31430cc1594cd039d431af2dd71292644525892c25a4694c9b2a6e84dd8b1ce31c5b85f89f13614a2dccf19619a63b5e18257cb185bae2508334274c718261d5f2c62dc2c65e8cd38c5a5935e435e36eaf8cd16961c2bd711870cb6dd612dc2dce750c15e39d5f1653bcbb8af98e50c3942fccd1ba5b986c6815e61cbd143584604c9b125b8334b73045e4214af0e2b82c38c131c2c661c57b02304304850c764ce75b54f)))
(br 156
(br 115
(k 9 20 0xcb0bd2dc54ac617b5fd4b05ead2276172bb82e5776a57905e9a63b581169374306b08bd9f668cbfab21720552e5632ee0c11cad09af2ee37450b526042666e86085e932769691a95dd595f443426c8116e27c448912f4734990b30a750c264c530450ca93b4314768728264ed315593ec0c150ced18a2f450d914cc3525e9810f53b5795d42f2d98c131a2f2beaca1820d4aeaac9962b260c26da131a5b85e8c10b718218262972bc8d49593561ba57afeaeabe18530416365ca123cc785757764c2bd730995fc2eed59930c9ae6c78cbafe18ab196e177634bf8304bd0b70c5304ed5d4266d7afaaf836c57cc72641b65491e1722f25dd5f30418e4c88f182c483f8bf0a15fcc98ba95d15d2848f3155306095223c2f45d8cf26c23c23d6518262a969b860850cc15643062e6b09822a4ed0bf9612c67685bb4660d7519d59417253814eb0959434c505b97b091584c52c676b2a9f84d85e863996c68d305eb1a31a2f462ad2584314564991622d25c85b9bac2b920c50c52bc698bd7242f4b757431423460cbb98a5ec31cb75745e82e462ababc850d5915e57c286bdac2286b48468dd5dc0cf234b917a6f579634c109905baba6284f8ac95d18a53982768ae9775154f)
(br 155
(k 8 14 0x728bd0af15e5e85c97e13663abe15e548ef36c2a65e8b90ef394469860ed29c7798a18f2ee2bacb8b793f29c33caf3142f233aae97a2f48685eaba678af314574dd6242b6574a799e29e538918c30c32466295ebd82c4cf1ca2ba6d85088b29e574cd3bca31592a6674afaf22ba6757b1535d46757d2f421a678a71792fa5d4a10a32bd8f15f12303d9326d97e29c618509de14657ae62b21592f26791a2b25e8b18c33345dc3bcb79975655d594c101b68698a508ad8c6abe66811a608c515f334a163c33c669ea0c136c2c62848d0a11821825caba67858d5f09330ccd594574575232c6314af23c142678574c10ed19e548dd624f3076ac21ea594c08b295d5dc6055f16563d5b0851772847a8b18b19261eab79861ca3356513316f594bd56433457cd58b7aba5e89fb1e30a7aa9e173564b296129e29e5f5630bd33a5cd5d2bcb7)
(k 9 16 0x6094e6685b8564c129d7d0b705b996cbaba182116304cf1b639439432cc119e2b25743943eafa61b2e18a394668669825bade2ba19957ccd31c14529c334b75e43941ca5791a284628728fa1426698618234c34caf57577046ac2434594cd08d2caac82fc19eb094e31c13eb096ec6824c5e8f518a32a4f96e2b253833d5f152314c72eeba9da14e09f57cc70c133c1a653a767da7e0b19165e8af9821825e45e85e9da3eccf0b2abebb85143bc305975656f15957c2f43bd610cd57d3f0cf19a2857729c2de334ef0ef5fcbb8b18c127e5482658157cc715915d197142acade34e6bd5b0bf5dc9f8618bd0ed32c19ccd04aa4667abe5b9fe0519ea678af1fe2f20d3ab263d612ee575a50c78ff70c5f865d8f2766989d89d982bbad20cf3055f29c1854ec508bd0e530a57a1a193356c7869b26db86ad5f65d6917f19735ebdab209d982276668a197adb8bf8d5abed3ac25bc585830d899a3b46eaeec68c097751434c3bc2344f97a30665860942d589d95eae96e1723143026295f16e498a110d1ba32e57cbb96e578285812f416ec195318d57ccb31d4f)))
(br 121
(k 8 15 0x1612dc2dc3348d2ee59834c768bb9925b932171312ad9594cc324565332bc17765c65d532a42347c87cac25744ccb12dc34ca751c32456cb09da2929984e8ed11a62ce0826476aee19646b4aa382762daa49da9fade5f843420ccd5e411a11aceb5a54cbbaba11a54c524a93b49f99e2e6594658af0c95ccb719629d7b18f0cf5bcb2ada15218e07d2c2b796e6485b587335490334b761c2ca64b2e29d3b0a94cc2c2668b94fc5ed4b0b315e29c6785888d0bb952aeb2ea39fe14b32c608af0af37415d5d44e996bf8bf0bc91a0c15ed5d33c304565334fce7061d3b182ae86ea920c13742146099aac8b29491ceb083055d0deaba638a499e0c719e60850992b284746e8ed5641cebf8bbade5955d2dd9709f96215d594c10ae97e584dd0a9952304c762537)
(br 161
(k 9 16 0xa7b1e5385799629ebb86256f34e63cbb8cd042b0e53c5b4c1b4a334b7a9e58cbd02157153cb484c8bb9daac9ea31260cbb98752424636d870a763c5dd4917758d734fc58c192375331971da5b4c397a31e5784c9753d430eb6a929fabe5b8be8304ed1792de65aea1da19653b2a53d470177324c31a632c6290e172142628e529c990af0af34c23aba99618a53a8e15e61c658cf0ce2be16f29e58a7613e30c679422bca70c3afaa39821ed17d2049d09d5145dc32d6128a234275596742c4274e5182c68628cb5b45f45b4baabe53c7d0c9062976ac84a8c508561d6147405f5b4852922f229ca793f14961d61334b73bc34a99860afa1875f5690c789f2feac8cf5d4304564992d2a98578c5b4a132c981844293e2bd875841f6db8ac96d4cc2ed6316d34a375870bb1a52e462aea08136c61cdd2a41fc36eac96d2c6768a58c35e413e2755909f5b53307f1752d2db94e658be85e58d29658d5914b584564474b1996ba85c8ba97a0a95d4c55b4990c797631ab1899ada1722faac87d8a75b56911d61c69430db718727d7517d15938ec6a9660abe0a719e2ec4f9f61765b45b4a94cc176d48bd97513eac8aca8a19eb69da1761ba31460862976538304a70852cc4a8c53b45b4a49632a4b704d98a2c27c84d8a709b60cb716d2b2584539822fe314634b69722b25385e9366d9329f8c9834c6793e1b64d8c394e30e618564c132c4fcb763416219e60ae2a28c3832c850cf305a50a116278ada0b91ba33c850c79830c12858d52caf53ce7)
(br 176
(br 96
(k 9 16 0x1871de17930c7d88f1fe0d357d8f39c52c2e5750b926453b163348eb0e19639c21473aea61ced18330e15e3bd8b0cb6955d51c17357c564cb0cb315470b996557c6296d31c5bade2e6352ae8e75dc31473aa604e8c7b1aa59ce17a31d6505b9ce6255d2daa78ac8b995926c5cca50a733429e5ec9b1752deaf8ef15d0a52b22e4468cd5e4b71ac12628c890cf04990a5b96526c234b90afab2539f61232bc498469ce478ac8b7abe624bd9661935d4bd8d2a962eab98474a785b97273aba19a4756517b29e5798a9b85388f0992cc14eb6a1a2e634e73b162ca6689185b469a1a315650c594e5e8e753c29cb68b30c696e5b57304696629c628598cf5b4e73b448c26c26cc93fc2bccf1261662c6678a71632ece73ed3f09f90e2bc34eaf8c51a60cd394ef0e55dca70c316f11a7f8bdabe34e9f8ae93f5dcb71692de1de2f260db3575470af9650fb6256f1de30a628669a51a530a629895745e42bcb30cd3157b4dc13f5cc2cc62af6d287f94f64c4dc539832ee51d5d0ff2be4fcbb39d3b)
(k 9 20 0x14f14f57c7f98e17b57c5e44e97f1a6a584e8c55243b4274c518e2bad7a9e7385f98f1795cc28c5fcb787931c678a714b2bc4e85899a628c2859aea1a9175605b734a2faa5862ade2fa66af253d5f09929e0bf9326296f574ef51c09d5dcc384e90a648e516f3340e56dd5f1b763c604aeaee30635e71d735bc3ecd7ac60852de694c919a1ca5bd9d61cff05ece557cc39ce17b6bc6bcc4aba1ab315a50db9da7d83ed8507db12ae8aeada3343eda561d4f0ed32a5a4c387697908eaf2c382f5796cc3bd9d17535662b022fa35661d9533433c394648cd14f314ef17a39d930c38ed5d457d855bc36e61c5fdab6cc5dcd35742f45ccc98c291a31e11ab9993655ad0dd19a3565e8d315e4f85ccc093ec38669f21a65cd7718714f64c6985d4ed2f261d7339da551c57436e5ed5f0c9a8ed295d2ee15ea78bb39c6956f0e51631cabf98f2be5bc579fe2ba18523a4e8af32413a619ca2ba53c538c3334ef4ec067af62a992394394112a4b0e668ae8a3b0e5ecbd0d5aba186b78a3b0e578528b908b2ba4d8e32042ba3297215e31c9514e1f41f4992f4768408499722bebd963335790e30ed0af0af38d5d6ac3756f0bd1c6c9838caf0af524594c497ac38bbac60af5ecb7986d786182e4af2f43b42e4bd31c294bd95f0af1e4214529122c4dd0768dd21457c7d15f24c57cbd324fb1a53265d41f6c099319a5bcaeb562ee4ed7b17728e24d872cc58c62445aba2ba578b197b2de2bc7916f34a32a2f6b1857b12ae8aa1632f476aea12658ccd3153717f09113a628ceae610a668b99a35bc05397a3756d19a604335951235dd9d0cd17a86b0e0dd16f274c5091b4ab698d0cf1ba48c6989198a86824d0d18a66a9e0bf88699e5e912089674cd0bd33a4c87385519a6284f85b48513ebb985324ed4fcb7))
(k 7 14 0x618b78a70b9ade5b8b18c1ade639fe15273a9216d5bc77a8a2daaf8a985491d0a91f467c788acb0211d2ddb72740a76ccc791638d9f07f6dd6919b1b721422c4c9e2ac8acb025eaf22beb784283d85e9fe17a2cc6284d885284e70f127d590c554cb79da11d694af84748556457d812de9984d8850b11f4152c0af21828682b6cbb5e162cd9a56742745c8ed0fa39a0face97a63831d830bf98e60ce70550b71f4b117f54cc557547)))))))
(br 99
(br 119
(br 96
(k 8 12 0x4e8738af13aae83994b2942942bc8f8a12b40de1d44d57455c9c89c9ce4e98609912a1724e9ce1ce33c61aae1ce274569421ce3267d8a163430c5698d5954f2b2b286495e32c8f8619421222148f8cb3b415aa58a128ebe861d610e7196a3939161196a7aba19d4e49d3fc23e39c578b2a9e9f87394f4cc215575b428441c9b03d92a2c44d0c31a62ae738a5a9e10e6593a14a0d42944d3b464cc3832c853b455ca55b42bc0d2b291e15e7d87d90a32c8f8a12b545)
(br 131
(k 9 16 0xf556c61cab99a0cd06f2be33d1d55d370b98b73341361bd55cc333e458688c30ad1866aaea0c35bcaf4dc1e69b8b59865bd335643d42ae8e83eab22b41a27aada39857cd367c1ea6a9362ae1922dd6514626ccd02dcbb344499fe051b0634c1cd335645b5611fe57a7e1aa5744e87d15a33413a5681f55d2ca6a854869142174284d5335c10688c330e8e89d0b79862fa459333342b43551d13a1a2ba8be99a3e8474d51fe1aa2ac7d1613355d6bc2a47887d05ac6189195eb6861aee1222b5591f41f51d3448320cb72d630e9185acb13cc5085399233c5ac61d572de6186187995ebb99a19a4e83982755d3347a5593559d0f10a9132152264ae9751f42b4b6975294d10aea3a2b4d50f52742b40d2569622944cc459021746a99abca920c35bcae861aae2de2eeab95b15b34c8f0c9b5e1e66bd871a6b58378d59062ad730ad1222ba548b10658af2b4d10f116507d5dcae8acade0fab59222b44e8b13543446aae6ce859469869aee64d5b07d0b13346a8a555c5d4579875bc0fa39a5f4ad22c498a55cc30c588699723549d5e40690fa1871a4ad30c5299a073126b98ab9732de5acc307364cd528545)
(br 145
(k 7 13 0x29211e2ca52457b3a292509e627e3156114b2b69c8b7857a7ea396f1722d6669e61493cd932ba5e4b29493545bca15d415e3353f0af5bca5ac20a16742ba6a8b918a335650b799ab9a72139296b7996ac83345dd4b2de0fa9f8af1427985854b32c57ca5965142142668b79969c9fe2922b21773341a4334b161d492de798cb5b4634658314b7062af2658fb5854f)
(br 159
(k 9 18 0x8eb0a23a3342b45795734434ca716526476aee2d25ac4bd4911d55d9f0799892aec38d30d357d6d04c9aa08714a3588b052a92559e61452ad7312f1733cc1e6a497315eb58ed20c565330a915a2bc5b89938c67c67cf30f321c60c9b23daf1832d610e23aa38b72bc34c9b1870f35ac23a578f534476aee14e3c45787985399e4199a1265a43d55b173292b688532464cad19a17628cb11772ad65165296589a23b45487f9921735b432428aca669e628a4bc39c3fd5b5d44bc739875b426c7f8cd2ee0a279aca5a4b705ba3a1627a8af1c61872e6978419e6668344b71da177344990af2c4a355c5ac515490bab426f5592e215e3d569145594514cd354335391f423a588ed03d4915b428c5b87d1628e8af34405baca8e9a233c769522741652c4f32c266866a7235b3a10e1462dc5d8b593921cf511d15a23a5b8e60a33d4a50d32e42dc9c95e0bb2dc519fe2c224c5b85195a2d69c99a628a295719a1aaac96d2c25ad1f0e72e62e45145b47689d15a7f8b93ccfb05596b0b7584ab9393154f)
(k 9 17 0x9313628c4c8c91e224430c3b8fa6499a23e4295a15a4c8d593315738c27266986588c994b0b755cb916b28e30ca31472ac8b05c9860cd2b44d8b9099314a31964e824d1d1793d418aab946145344b91933fc55c6a98618699aea15628a5c87187694624c9999a3fc2acab986728524ab8a4957394b70ba993187395490bbaae2aeb98c9ad6a2872a9e9785bcc9a9252c52cf507d55cf316d1e628a3cc3cd6d2b43cc64ac266855c55d752dea494518552ccb294314584ab8bb94f4bd4b1574cc1cc5787f91d19a518ab9c62ea3d422d1d159133474af1fe6589984eb26a7a8e0e51652e4ff0c555c565770c553c63438cad3d4162bb853c7d1165b8c33353914f14b32c52d57295690518a72444a8669422944bc285392b455c0a16ccf3272cb8ab869dab33e79ade186af83b466aae0a1514a494f67c6aad61622ac52887052aaecf84bcb58a528c558fb53c4d8799fec99160b290a3d4f313716d214ae8ed55c628d50f32b430d3911f2b61e62d643ade4dc21c4da8e272514ff16b16b56451d5d191514a4aeec9aea1fe162618a50a790a29e4099a7281724e54b5dc5256b28e57ca7879aae0ad244d534ccf)))))
(br 133
(k 9 16 0xbf3346e8e70f31571ce3e8b19332b44e85e86bd570cf5b4cf8d7ac6838ababe1632ae67ade47cc305fc5dcaf55c3556f3cc718e72be8ea924bc1ceac8be90d0c157433cbb8e3177394cd15930d570868f155c30eab9c61653955f20e0cf1825c9ceb1a7218123eba8e716b594c28b5b1a5b45acdb1f62ce3ece3039cf3182b685b855d9330279a1a17647cad078939091aeace8c0b1a5683c4798fab68c09391f6868c08852724e95e3742da788e51ba21a5d5572955918d1575dcb88b28a71653456111f18d2bcab8344f31c6b2ab215738c2fc55c57b0e79ada668564af093136ab8bf817cb755c55cc139c26c5393336c2dcdd1c61771930e7675332d6ac8bbaca0ac85baca39851aee68aae03eb4a688bb96aa48b59572ca524af3cd1d4fc11e6983cc6a99e2ba2aec3857aee608dd39c30e292b59912ce6a87187196a16761ca719d182b5aae19d2ce2cd870d50fa2745683e95e15eb6ad615e7d83e8b5334f34fc2bc6782cd3f3946eade0be96eab8c118707d5d4619aa18213615aba9aac9a3e0569e2698b783995e1962bcb99875746682b2578fa0962b2bb95a16b244cd09b16a2e8568de788789262dcd51b63750713f1ccb197716627e2ccaf394678c10599c65e4cd0cd35439455872b0e2eeb99862ce55cf30b19672b4668cf0a495a529e217329cdd4bd45)
(br 105
(k 8 14 0xdd55c6096114716b4fc2dc65a9e71855d1d16aab8ba98a29e4a9932e42ae2544d9aa1723548f33c23a51c2baa397260ac209b14f2ee5a8a923c13a18a2e97260a723263264a8990831722c24a96e2ce60a7e14559c9f8aca7254c1ea2753923aaf88eac2599ce061a3e5acc116b06795e9fa727d823d4707aa8e11d254254a721aab99e21a1335dcad0ad172172b6a8a2ce13359ca58a92b42d64793a7a85c8d114b18764c24d6b2b647a3a9f9e62ce33e478a295e11e9f82bd4505795a6185689f95e5e9e236c6e83742ee5a8789865685493aa2823d9f27e33d6b0d51b6af8af8568bd23c5e4cf0cf2cd490cf32661ca495f54c30c23d5f0a991e5e46294e17a24c5b96a9c823cc31262ad333d507)
(br 98
(k 8 14 0x608cd1ea13f2925b8a30a5a3e6083c8a4ac628e608aea96658db3fc1c4979e237427e6d8375490a7a3e60ac229e2bd3904f94a2dc9c9da7d85956b16a2d62d229cdb16a9f9392663442f426eae95e27eb68ff19a788dd41c35465865849aaea5868a5e16e3542ad2f53c29eaba661725d44356309d2ba57a7223e3fc2ba8ea9632c296275932ea978aca721964e5332cc1b64e41363c899133244bb02a8e65996e16653c5d5333553f0b70bba662a51d07915ea79ba32612a2acd533c0b093255c24c795741324996d584ababa106508ba5c8ac82653f5b42be5b45b4a1174b91cc0ab9931741eaba5c85cada43813226ab253c574ff1da5b49114f0914e4564dd2bc30a30ab0a9614b312b09652da575930db55d1d304e7)
(br 91
(br 182
(k 7 13 0x17730e8385bcf33fc738738dd1c697873aae0ff4bc18264d2f39cb0a9e1ba9983fc294fb0fb2cced0429f64bcdd0a7a464bce30624a11526e86eaee73814ab78cf3fcab9e607f8c35bc579773cc6ea0ea484bcb31c61c6214af0faab8b91360e626cb30dd2ec3742ec9b1c617259ac2738739b61ba8385dcb505caae13ea482d4429feb2849a3a3d4d107f93e768b28b12ee668af08e8fa2d4e73cd3f)
(k 9 17 0xa396658c8f85bcff06a966304e75d430c15ea38b18af1862e2a79ba14f30cc139c2e52355c08eab25957f4dc1a27f8ba8bba6eacade2b24755708e8bb8ab9a24fab20ad23a68aca9f87395951cf3030d6f3540d14fd590ce9525bd49068a92ae9e62ee30cdd41c3ec5f453c57ab22ae53d690619babb8c1166739070ed3cc15e2f4e50c9ace58ca79ce0b117a56aca7fa722c62ca20e47d630ad96f3cc7392f0e755d1d0474769733456f2c60bd584e53fd491494cc3d433c729653fc3d5572ba9c873839db3594594b09fe1a22ae8eb2a0ed3fc6eb021613948e9361613fcaf0435612ce7faee1feb1a7e0c139c728dd0d10c13543fcf50e7182294e5093374ab19633c32673a3e099182739b648c15e9f85087d3742ae57a46718c186e9235bc6146e96958c48d931814e4b29f6a7b1215b5149b97712f2c23cd47073a5e2bab0860a72a78a2883ab614556c9c9fe0db48c292729233fc59424cdd0c1584e753d870b29590d55150702853756407d30cd1524f302da9221422ccb1ca3b4ff0c99f6a79475bc2ee3fd590b49cea79474cc79a3a2bc5c9811ea334b486ccf356c5a479aee5845dc2ee99b3a5243b5852c21e6ad8bbadeac8434e3272a78254ed0b09e62ea768e717226c7d0ed1ca1da738b09653348e96629e1321a2bb873b2a1a2b2ac2869fe9f8574b918615e1ea474dd0dd53c38c5c8af10d53c4da7e2661da2e46e9c6bb85cc4a977374c3095304e719e18653c6e93f123186719b628e8f86888e8a51f43d43451d5e45090d0529a25845c99a79aaed28ab89f96529e52432c619da7f89c9ea18624c58ca78c10b4aae0fa9ca663d8186be95d55ca78285af23eb1830d394ccdd1392cc2cc7a8b912626c59cbb4fce70d514936d070af0c107d374b98768dd604b2a720dd5bd493ed5f))
(br 84
(k 9 15 0x20e5fc2d6baace5285698233cf33fc73867aae16639c608598c13b4678769ba19e30e6e9c697815e689e23346d8f51ba83a8a0cf3cc48d571750a99a2798f11ba8387197517964c2cc83b0e97a920b31ce7687a859ae62ce39d450ad2e2b2836d6b33aa49e61733cc6da0e15b6843267dae2608167344a53cc608cf0f336c3cd070af1e671aae9f8678e71f63b46d8e31571ba1ba9b8a98e70ed2946ea5e47c54c374d10bea924e4db41cf5061d2f04f9a236c7aa0ea493f5b40c155ce72921653453f0f133c6e8304f336c7d80a5344f35250747430436d651960f31873b49f19e39c2f4db52452d330b19b656c73a721e615e524b39a215a6d8e74fcff6244e432c9c8c136c2967f9e22924fc14e30cdb3d50704f8db3d4dd1470dd18230d570b91fe31a7aa7216a23a598c31da979ce0739734e4b6982374fb57c39c58cff0ff16b514c1051c609960f532c58c9b37467850986738579c6ab87183b4b31451fe608cf39c6ea721491fe18616630cff514d102f54928a7899e28a1466e9ea0a49451f4524a29867a9b68382e65953f09f9a236d4928e7f83e8ed13a14a9f9073d4182a58b28ab9829b8594d14fc3449f8cf5251d3cd97)
(k 9 18 0x166768a79961863fcdb0851961935141cc5148555c64d3f304e70cd050a5e738ad38c524524508b361c5cc5cd534bc304284cf55c2fc2bc24c429a28682acd114a3e89186b2b45dc7a8af23c5dc2ee2bccd61c6ad232e659a7e0b5085305570b54fce73cc0ce85699a30ebca9232c5e5573cc1feceae66887f9b615614a1c4d11b67a81c43d49109f2a65289915a2e6579a278a0e0274579826d84789c982182ab98616a1824e8bb4bc58c23a9989cac609d58d692e47a8dd32ce70e51b639c132729651ea14273a720c158c918b332cff0cd0db3d46ea0e1730ab9394cc3054f39c6595e1aa32c8f9ea14b0b5166285390b31429789939cc30a716a344292292ac96d3c49c8dd30d070e71862d6b68b0a9e2b22ca39cc314a9c9f617532c1ce36d3f29e32c34456a96b087682b4be9327283057d39c59cf52ba1eab2a7215d19e7893f272839fe38abe0b3272b199615d1ecd50b34bd690cb61455d770689aa1aa508cb3742645992f4fc53c2cce72ae58d1f0978d539ccf2461874e44e56b16132cff13f0a12e639cb2a725acfb04e4a130c1eab199e2ae0f558d490f54fcd50a12726ea0e0afa3a5dc9f9aa1aa2854f1392643544c867986ab8688ed4bc374cb0a78a51824fcdb47c0cf284122679ea788dd1b6838435611692ca9c95d13927ea78c3a9219361c978a32c232c3b4c152cff0b094b2727f91d06791f584b293953cfb624292768609b60bd36c36ccd41c6e81b69fad67d82e45a8bd64c6596127e55ce75b49b)))))))
(br 105
(br 131
(br 122
(br 153
(k 7 11 0x2ee292b18bbaae2eea385e8cd112ac86189c9c95ec4cb1a9caeeac8be8e71393cd5708f1662fa548be976335490cf89e2d22acba952335472bc39c55866866ada2ec5d53950c14c55947314449a75dc57a72ac8cf866aee61d49033acdaee73aae177634b6aa62a661d6323d8f16d1572daa482ec5c9ce11261ab22d22fa5797551c5e55b3bc39cb48b6ad619d2f4468ba9aa66cb5ab21662eab495951d3f)
(br 156
(k 6 11 0x46acee79772f6c79631752f6af8a295e1a516a5e8c78db335571532bec6af2159274564b28c7af2668ab96aca85dd570c597a2b455ccd594b195318d16a31a6189304996abaabe2ae31a63d5329c3bc5e4b756d87)
(k 9 16 0x79ada5645658d19d5a4ba8af96515f14e6d8b72b6c38538b28b1ada738930af16a798b76543543145982c89b23cdb0c556c56cf35ac604ce98509d6543545ad850539aaca9a515264c66ad65e468b3ab48bd8adb262f2abafa15a5f5711771912b259d9505699d17a54993045a3aacaf23457551c326ba8bab2aa9862c625b51632eec6b0e0695f42acd55e45e56b1871875f4bbb3a1566341e2cf97761c61d9d19d5ad7517933aca8688ab96a32a38a5d5790d10bd5e59d1842ed6b0b52c61b630c5b8c22be49b0e2be09b30c26cb5132ab84d95f61c47c5acbb0b533d63734264624b516e2cc558af8792d6264619872b59918711f1322ec67aae57ada17133a33d7916e2ac3359516d31a5f4635952642d2cf9b719f5d4bd8ca8ca976ab9860bb264ce88d1261324a8ab2ea68ab2a185ad870caaae2bec3ada32a61ca98ab99f13f254559875ac5acca98758daf14706da7eb595317b5dc4fd8718757cb316d0b1b2ac4868aea2eabe82bd7b27eb582fad599732ac48a9aea2beb6b0ea183c4c09932b42a416ac98164b52dc990993542d4ad4742d42d4990af96a56ada3260cf22c9b16e5e8274c39322be56afa2fa66af2a48578b3b3e59436cbb86f55c30c3c42bc5d9326a84c93a33e0c3274bb34a2dac09722ce54cb195715e5481d42e9722b4408a918666854863dc52eab6854afa0ba6696abc85385caae1862ee6fc5a8a70b551c30d9767cb191e17237430ccd15a19f604b533c5dcbd9470951321860996bcbb67d6716770c23d572c65782e424c8f3cc594db4fd6b0b2b3a1972656d3621babe979057932b582a4dd11a3897534407f11ec98ab8d52cad29e6326344598c996a11a549ce1265f45dcf130c19ab28991866d87796719723c53ad60e759cc795b0ad5945f5770935ad812a62ce56cb761d45)))
(br 162
(k 9 17 0x186354498bb96b0d52d6ab829cdb19ec78ab97b51d791492d619eab89315e2ee5acc323c5dc19a588935ac30caf0a719e36d5750c26429c4e8af0af1652fc95574588ad06188b1cc53962c093916b2a42745484e986ae9ba15a39aae9721932bab381cc9caaea184589914e34a2f25495d26c2dcc347cc108f916102ae8951525a8c98b3a7e3268f88e88e8e62ae4388faee548bb95723eae88f88faba619a230e52461d1f07755c5484d8b90c116e2e51f11223e5688f91e4582445b4812b4b508f91659ccb05197e1fc244ad0659824388f3441869c8ad2bccd3cc2f223c1b6a185c8cd5e44794eab825467829cbf1a436c8f55cc30b909b29c354604dd30c9317914e6584780e267ace23cc32bc2ca3b84e92632c578d52642ca55c930b292655d6d08f2bcb53e44745c8304305875b42f2b1957474b505492a6883bc8f821c952ce67982ae8688a90ac957694c100fe689825c8a716a26d9309916a5d859c598acaca6099d574305392342e46184791d5742545f4c12d49d19f14e6945a84759361c2aebc9672ec1724a8cd9362bcb3aba6a9ce05acc32c42c4991524682ec264af14e30c8d35423e5384684c9aa578cf8cf9261261bcaf30cad0a70af33c29cab0a728e588d10ab9222722b57d0af5acc3334f1)
(br 142
(k 8 14 0xb5b6626d5724cbd8439962bcef1ba2d233a64cba98105498a2d5695e41b364d795846ac2d58b0c55ec13647b26ae9ce2ba2f42b4d119a1a2778c98c361cbb8b5b3e192345933bc2d65dd873ccb191e34a0a915a7799a03bd6b74cc9b0e15239d5723d9d52457c6d96314915e33ead9e61de2b257c931cec582c4ef1a22ae595953153f013d5f15e73868a7e59823d4954c2f4ab86d8ac87324c30c49ac228e57830d572ee186bd8bd95a17729d87524ef09f9575245782bd572b2d286799a798688b503faee4fc2bd472be3985384d96a30cbb16115f1cd8717d0c52be2d56d18f58ca939d43)
(k 9 15 0x17d266ab85d53354c31ec6849afa2662bd6d1b6a195d39c2ba738538ad3c4266468265436349512251c4c84aa66ae89995a6a83c4ad053b3a1e63bd5d274c909515a6884cc689ce27239d5d08d5acbd1ba2ca0b6a7e999ce15a39c2fa64ce70ef55d5d51c1cc39cbe976a18538629de1ce2f5334e42b42f4e736c28e47c3049d272ae8c095a5b4f32e55905dac230e292a1ad659c47ca49522927898161d5f15f574ad85c4c52922925a850cbd9e25e8a19baab8579494cc4cc8f95f54c0bd3c473a722faab8272af96d17d5dce71ba2ea5b45b5713c5430a19e21af3c48f04e8ad3c55f1ba47d4958c67c55cbb0bcaae788abb6e16b5742742f48b2fa2546eaaea4878ac60bb50c524ef14933cafaf60893bc5f8af0e75dd3313354c3164697d1ba2f4bb8dface12aafa72ac98615f1655ac2f4d111f2d53f1494cc14e6d8f31795246093355c64c99aa616e17a2e94919511f30e618539a25ac3ccaf58429c48cb119e47cb98bd3042be2c5492a656a862921741568f95a15a578a49aa2ae9ca92a4a3e29299965147133524af2ba15216d204ad2d4524479432ca17eab9a2798ab9f228e4e451caf17d524ae9ba14e14ea1853a8e186186a18678569862ba6a91ea49debb8292b6b3a5f4156b68c32b44cc9cb1a146204448bd96b1864ccad0a315a4881dcc326c32c30d1f27410227247a66579e611a15e6a84e55730cb28cb056aee15a619611aaa49deac83c53f0f14e42b54915f2d609b3c4cf16ea18db58ccd))))
(br 143
(br 121
(k 9 15 0x1822fc604c9860abaa38c4b0e2ee61ca70b139c2c455c5a88933a64d5b01cca764c1b451c8d69464c13ec9aae5dd5d3041dc5b5571ce9f8608be96212a1b4a91772b4cf5145e451444b0e374524ac8568dd514fb1812d42542554513b0b1354dd574af0ad94564c31a4690d15a5b53f04994e11ad28b70c989551461d652a65dc16ec9a76ae83b8e713b2dcb684994e5498202eaba1aa468ad514cf2e415d5853b07756c5b553073a76ac86e8548dd5b43754955c302a98b9aba56cb382a46e96d2fad28be83757d59d5d016e588e26e8cf605575145240c155da51ba1573758108b2ce5f4ceabaa28b3829cc1312ae9432b69db0e6180bf58455aee7685158730c2a4618bb96961d430a4aee30e9d85dd8750c3b55319c579ba3046795b2b254c22d930569a29f96159c15abd89d859d954fd610bdaee5a5430c7a8a59c594bba7e11e9db265b8ad8ce8bd9792ee60aba564b48c3ac215a34ab0afaa38ac8688b109f2b2a19495f419e37460aeeae8bbaca0b517454c5e5772b22f230d653046aa8a1490ed4fd6116130c3b4c15b5573340d1674ac82b5695d547066ace1865d55b05bab630eb3b26a28a297528ea9834a2eec99121862bcdd5142e4cf55c5dc2fa67aae19ab48b48dd2a5430990b72a45c84d9471ce15a5b96a2ca5d45a9a20cd2d4af4fcf5)
(k 8 14 0x524658aca7e0c395ac986a96ea282ba7397230cc104fcd539c2b41ccbd0ef5743bc739965c8679861963bcaf06a9de3b4cd14713b1b60991bc6891ac6864d47574b69ce5c8768a39b6668a585748f39cc330436c36ca394f09d4fc2ee53d3f394b918627e36caf2dd610cf1ca0449ca5399a30c2dcb90c33742bc6a829cd553c6182e55b26419a4d9826d828e4f99633c1471475e4cd09b5dd4506799ab68264db2e4c10575452da6098677aae18f24c558c318d186172ca97d5641aa2dc4c8c12e54f04a972a285c8b31829d86744c91228a598275454fc9b02cc9926c5e8c1172b68598b48b32dc1265b99b4fc5e44fd4f354f50b496d53c2bca70a7a8e19a2bca7057a7e5b95a0a72b45b98609b27c1dcc309f2dc738b930430461d6d0af2cc9936c3369f8156578b919a44aee19a678568cf2d2618ac85dd450ad5b4c30c34ec564635770bbaf261d6d334c13bd43))
(br 119
(br 161
(k 9 16 0x23a23a73849ae62b25acf504990e39caf14915e39ca7053ac227627e186609cec6833662d8d5654b091a9247419f5a58d3d58757c63c69d9330e2e25a42b56d3d46586a8990a73043c56d39d4f0af18204c9e6b0932a796b1da558fe2f61495ecbb30e0c12ed4b30c2ec4316b0bb3b4618ae3b83d42964395e4c9c60a59ea1da524a7af6292b58ee6787992305f59f30c6699352461d8f0be96d5ec9c8cfad22c2102b6b269d86193b1935257329c16d5644091d0ac912be93233c344f30cf35429c679820c3304ed39d771690be8c132aac9695ec5845dd6961c2b464d5923abaa8e2b23b40f9335792e65d4b88468ce99abb823d773b54509d1da2ee6688f0f5177334cf0669727c87c9961f23d4995f457c798b09f21f24c85daee14e2a45894f33d1d15f06d5dc15eb48a71725dcf30991727c86699e14f3e457996b68c795917919abb9712ea1452544e85e58f2b25dccd0bb16216229ccd4ed7d0c31331622a45399a33d6d04ea96254b930557)
(k 9 16 0x992c45c85399a14e2762ca3d5395ac29c51c67334324588a79872e429d6b64c292bb8a494e51ca309d0cf33429e5f8b119e8eaae09373448d9d574d515d0f90cd1f25f8449621465c81ccf929d570ca9a232a55ca7029d57654ed1575ac4ed5d14961d770cd1da5acae9472965dccf3cc0b964d611461e23356b0cd2d658858464d6b51c51d870cfad6bb88e1774ec5c8a28bea8e08b51ccd3e45dc51d4b33cf314b19333c6047aa9e132afa721ce0b15ec5494b15948d4732c13a196669f21f22c45c9aa08b2e4254469aa2a4cf0a916223aae1871ce61820c9f1322745149555cc15e44ec1cf5ad5d1451455ad9b3025155b67c51439d5d4e45ac33cf3525772662b60cd56d491454e44cd5f61c39c1724c8d10f330d7752c2be5782e5871563045acaf21c5ac438668f53b468aee0ab5dc62c9ca760439aa7a8931814ed6b09cb160d55dd6b2bca74fc192b58ad16b2e42b4334c90bbab25a4275752ba5c9e632c19ab59820b95dc64c64cb90953053b5842bab0865aea0a95d46056b2ba334f32bd470999121aa2723164499a618c915218619a6a8669f2578ae87c9aa33cb90a91f22e45799608d136a289c94530c62c26d450c35dccd09d12a2ec1bc9b06f2a453a762763344ec9b13b4fc99ada60aae478a393f1960d55dc2ee2bd5d5240a74ecc14fc5dd4f15d182a38a3996b585ecc12ba14f575492961762e4578cd4fc276608b915ea3860996b0823a5484589f334cb14618636839a7e2ba1ce2763797213e5dc5899a6088e8f518629e6699eab8bb85e57756c5dd5906693b32639d7715eae82046799a304334305595755705cd9d29c29ccd1773b53f02e5975742e46699ea7a726289c8ac95f29ca784fd3961c4fca58a58ae2765383b99ebb84ec67aee16b33e64caf8c34eca7304fb))
(br 115
(br 159
(k 8 12 0x1da3141e4769662cc5a8499367a8cd85a8ca98a49a3a11a394af06dac623a49972a185d55928a5b49c8b955cf5584bd272c69721724e96d0f53b415e5e8d129ec69773d41722fa3aa185385f23a1a25789c9728685c9430ed1ea9c9665b829c15753c733151d13923a514b308d0a585b92ac696d50c5b4c513a266599726081848d16a16a5650d1490be2d45993a23a2cc990ab8b7164868a38b72cc4754361c64cb38b08c99a555d0d1572ca3265398a15666c2c2c98e363d430309722ce23a8694e5ba9e18d2ea5d85d4b3976aba666a82a4558b13445a850d8d23a2ceb690d2e4434434d126cf3)
(k 9 14 0x468b513a14f634ab8184b9584bd07285a85b93a31a46972187434ce85a9ea5e91e9c85b55f0d1172b38a1a9e2ea32a4ccf50b0b3e9d85597153c8f32c28e2d4345673d4f30b515e30c588b697210d1ea5a8b109d1592342e8ae97d264b94e418676850cb513a7a8b92dc11e264b916d2d463cd13cd7714313330e2bdaf0af2c215ea1a8e13b2b29c8a5ac20ed4cc2b25b5336844cd6950c3d45c96e2722727ab0eaf96655d574745dd452c626d8f16d57c5b54f17d13317d26461ace13a2f4beabe30a18f23d8d53d390a7a7211e59ca7a8a2aea384758f2c62eeaf94f50cb70ab90e58c4d89f05e55751455d4b67c67c9d94551c2765b49926617a2c28e96d2d55f0b9296314a185954b55c6353953ccb0579720b491e584b927417223a2bca755c5848f2da5a9e67c864d4f27218a33e5848f2beae8bb05498a2ea0933154f12a1562ea4c91eae89996d0c518d50c7f14b27251cab91e0ab91e59d9f57424cb68254d491e11e1dcc55754f2342ba2cd5f30ac38b52ba2ee9991e29c2b25158f1bc09ac6858c8f2c2c28b088f2aeaea9e4e97228e2ea2c25b4574c508f29d5767c50c47850cb091ea5b1e2ae50cb0abe2ba2c2a58b08bd9572ee2c2c9aba06f5854b31414ed299350d4f47453c17c23a4a89d50c234ae8a1a964e48f2e457c1b54f13a53986608a58ab94e186a1852d7929e0a955d5d2e42c6b38618ed16abb82e56730423d4f07a8be8bd2e42f4c323d574e42445a9471450794747a8b95e42eaa388e84a9725142c49b55c2e56757430a50c23d9311d55d4b1573c455c2f4af4e42ae488488952e44d8ab95eaea9e6a8608b108d18651cb90af09555c2e5675742864a8a194e23cb53cccf))
(k 9 14 0x2bc5755719a2b65ac2c27cb160af2aec5aee2761baabb6617257426c8f15ee08668ab95948c514669f2bc85c89995e3341264edb315eaeace79814e19a858f15ac42ca335442c59c14e66a16b5859cbb9c647829d3b11e2bc519f69c8b59612920cd1dd5b10b1f62b299aee1262ca668f38c3a161e2438b68d11daada7626657ace1675145accd51cf30669a23b416a3b466926869470b399a9981166a88f38ca7a4636d5705985c82f4914e53b23a11e579c60e6ba94e9c9612e45944996733455caf0af2c64785c8bd19a599ca05a8b94ec29cbb8a196a7a8a18b52bce30e33442c27194353d230af36c0be5c8126b38be66824ccd23a438d99ea1731431fca39ea1dc55d335dc5945a4c391e36e61d670b0a1a5a8479673b53b0cd2b259c2e44793215a5a95e7996e9f8578605390b38912b45b9493b54f05ad3f56416e2e55955c14e6a8a395a2dcf50af02bd8d2b5430a755c574b753c14e53cad1392dcfb38c53cdb0b714e2722c6584b70a75ad4f2be15e0a72bd6b1f653d6505ba7e5e86aa920a314e668628dd30c5c82dce314e314af55d0b0be96a2b4a494519a2924d87c853936354931432ba5788e85c89b3d44742fccd0cd1724d822cb93d42e4955e41525f84f986272538354932e42e4f515eb384a88e96d2e4186bc93616d5e45e51d29c19a6185494eca817ccd2da5a8254c319a24c7a9daa182bd394355704391e4345ac2a56711e4584d8549592bcfb0cd3b53f3cccf)))))
(br 93
(br 131
(br 115
(k 8 15 0x16715f0d52cd4913730c2c25a8caab225e564c350c59c6195932a386aea8a16a3166d8c32720a169459cc332a2ba9cab21950c333c63cdb50d7d0af98623a5a93924c159186afb4664d370be9ea2bc5dcc30d51eac9a921aa5e422c5395d64c19ea196a2b233cbb986a2aae0931feb69652c22ca8e8d51431662d2c182dd1d1fe5a824cc51aa4cb2a9f86588e98a2d2b6867afa35450cb883f89f97227e8eb660c54fcb70b95f47fb461b616d374ac91a3465b89b0baa866285a87d18a274274dd654c31431aa5a8c318a2bea4b662beb882e4c330430c57cc54bc182aca6e2fa9c8635912fa5b5455e435ea48a48c31724e55f17d2eea2abab1863d5705c85c9aa3983156731e4384e9ba09f3146e8c117ebbab21ba1fc42cbf58c0a191a2dd591626a82f64e4791852ba608c198f5a5593742862dc574b698a1824e4272b399d2dab49baacaee578315672ee618b695d3fd33)
(k 9 16 0xab856cab9ea9c8608b6aaea29490a715721c61834691aae3165bccfabe7aa860b720c5587fb061eaa1a7e3123141fcb8abe189186af98f50c27e514993e5631610a513726c658bf0fa286538af5ac19eafac61eabda864dc56cb387aac6156b7a8a1772dea1a9242d7d1235b4a494509d57c9c8c155cc304596350c9b94516928a5793f34414313e618ab3d4b6a66574dd1450b795f0b32f2bd85eaeaa489b833d3726cafaae15f69455caf9495d4b88ba8abb4a655590af2be58d8d50c046ad66195e27d3315f4fc33c30c2ee61af6468bd9361773446196ea29ea6a84fca198a08d126458a18c336cb902846d986b2836c19eac94261aae2bcc107d1824cca189d27e2bcc91960a4986418d78585c352470d3917eb7861abe1162925bc5dcaf30d370c796f20c5dc30d615243055f50c28c5845e4c12be3869c8afa6e618418bb9862daafa86ab856c9d0c355c564c113728655caf0af5253307fad60bf5b5334fccd18f2be15e316abab207310c2ea589862de5fcaf08f584bba920c35d422d6f03eaeaab8ab9822ee57a8a1ea55c305771491eaaf85657b17b5ac3245bade31eab95ea18858db0acb06578b6abe09359460d49165306af8c195e7f8af95762d3f344ef1750998ce26e459fe2b22faab845975524c30568c32dabaa8a08f30ca2ac62da13e7aa7e15a2d22ee248ad2a42b4c512213e3284f92a15a4c8bd2bc1164fc5d05790617420d3917e2ba9b82ae61a72af9de0af30c514a52da2c4ad334514564af0628afa86ac8b184f96326d4915d55c11a57a8a619aa17a1423c83fc66a9251426d4307b30c8b0a492228651457d4919c3c8514a49fe0ee32c871392ea528564a117a3d4c322d6f1432925641a2a18c35ec30d5d2bc5b4ba83c9753d4669450cd1a257aae2920955255d2da2169c82850b0579062a57b5142545d4a10af3454319f19f0cd57cc793722cab8af26d6333cf1))
(br 115
(br 106
(k 8 12 0x26d1d10d2e424458459d452b29f89f8b32e4434a289bab22d28e96a244a7136434172538f633c6eaae27e24c6d89fab24cb2a2b24bca595f11f64c4745cad2166bb84d88e96a6785e8b90af4ecc15e45fc3425799f59d592922fea2859cb72be9daf611d1726285799e1ba4d80fa579ba5bac613b54cbb85b9c613ec9aaeae84f969062aea9f83155d2e42ba674ab97556455c6f16ebb89f8b917eb184f85b8abad29f8baabe50d1d05dcc50c2ab29c8f618b5a44690b55c55cb3859d8d564b191d50c09508d304dd564b72bd33)
(br 101
(k 8 14 0x9796660d4512f1652b2574b34ec272acabe2fe57d4912f076a76b38c797f26d4312f2fe548a11f23745d4c15144bcbf94554c5e4575670548a1304ff4e45e45753b57c33d490f908918f11d4bcaf9f21726796a3b54358c3d41f5450b1abe3d48e96a0f528abc9361673d4ed0b3862ac6609fe2ceaea9609d182a1867cc790e0feb19ea16315f3053917d2ce63d432e5330439ea67c9d96311d1432d4890a911227c2249d2e416a8e858d1d1635b4b916d18a439f210e67833d4313b54c1da67ac64d8a98999ea1eab18bf8bf4ec8e9ba09d5f450d1d30557)
(k 9 18 0x3ec5b545374bc86e9da3fc1b61772be629635b4a29f211d0f55b459d751612e4c515e0f92d49b4fc1b69f8baace18aaf8af2cc3e4c30b386dabe5982e4c505fd753d4ed4fc314f90e51673e4c34e499028a4e9867c85b55704d96d50d6307d95e26c4ec2754324430c9d9391e56931405126c4083fda504a9365a93214e1dc16129c27499145952440a2276b09227681323989155c5dcaf1fe9998a9f85a8db2244fc3b52f1592c255c50cfb09c8f22ae50a6657855d2f27e17b3ecab95ea28266aba862aeb18999672869f85b48557c3ed2f1572c6b0a3a07d163284ed3d42c24dcabaf647c0f22ae50af69782bc955dc2725088d57c2c2af91f1452c69793a619ba5b8c28b1aba1632f216e4cc2dd674e4ba98f57cd78992ee1691146297959c538c78ba98f57cb39f6a185e8dd11aabab206eace4bcfb5145ec59d832c216159d632aeae95e1f60b3ab2286b19f64689d0a1ac6998af862aae1de3158b30a5b43156713b5855d2e452c1663154b5840e6b38bd95e57c17d59c6355f5653313229d4314b5742ba5b42fc62ad22e5330b929d5747457c57411a59a7e18aa596358452d2f3fc4e42ba3fcb0a7234e4ed375ec2a4b6ace1ba276172a589d5855f0ef5d4514b395f0a1152b18b6aa69782245091a254b712f0cf59c1bab18b1ada2c6baabe12a2746eaee1122ee508dd0afab24aa962b20a133d670a29ba2d24a96d4bd7b50c0da2b2469de08d284dd14e2e40cf5646b1450ef5646d2555730cc1)))
(br 127
(k 8 15 0x2dc57c69cb75245ad671674eca582b29b8ef15f1de1deb289d9da9f8728ef5156b1b66081da344b70ad96e2bce31b61372347798216530469d5b3953b0e508d1da594d10594d168cca868a761a25e8fa2bce305297a7696e1c618a498a33bc6da7e16f1de3b4718668e50cf14a7687d9c6bd8718ed35e9f96ea4859c4dce51de60a96b087796f03b57b2cc394c1326b381775ece529426ebd966a48b6ac60b6ac6b394926ead8344718ed59c1123bcd135e1a25596e32638cfb1671f653a7e2f22b658c3bcbb8c15953752d2f06091a2b65dc9f89f94e7782de4cc8927e304ef0893d4b708d13f186af8f108f0c31ea76a6e1363c57713712677824ced1ea5b99e2be0b3abe49aca2be9d8af8cf14e2f657d3716e1de57c9b8b730caf02353716e568ac94e26cbd3942342dc59d5f3b4778a732c5dc5dc56c54a6e296b382857b2dcc314b32ce305ea6e15b1824fd373bc4dd5f36d39)
(br 119
(br 155
(k 7 11 0x618619422c24ccaf15d0c35f5575642f6ae97d55c2faabab2618b7957584574acb269d9822de4ec1ca9daae2bc2924ecabac25293f0ab9773342faab8ab95eac9825b833c27cb299a1c6bb867936ac8af0af06095b5bd592ae6186195f0cd5ac4fcdb19e7aa7209dad62d6bb97552452d6117757cad864d1d55d2f)
(k 9 17 0x30d692be2be7ca862be978ac8b795f0c628672a761435bcc9a8a608d38a1abe9f89789da862762c2a4abe4cc266af95e0579122c2528cf143305c70a19820c10e52948364d3b15b2862869d820d3b13b50d6130d6f0c18af14315e69d5f6cc1c6b086092f2be68a7626d3f2dc1c69c89c8b7982a29490acbae3ec5249dabea188f87197e3ecafa7e1da30c5145c98225e2bea1876a9628c15eaf94b30ccd05185796f3045bc294c14ec5e54b30c29c294c31da52ccd39452c3b53f38c770529ca13b50cc11432c2574af13b57c2765259314960c1ca9c9862d23942048e8c157c67a86b78a18568cd136b08a1abe29c3d4ed4fcb75dc2dc584a50cd3e464c9d8a29864cc64cbba866084d8284c130ccf0cd15e30ccd06f234c101b57d304a50c593667830c6898238c67aee0fa2c2669cad289d86199e1cabb8b694ac882dc658e31829d8728c168c9989d97750d6916117b326b69a32d634650cb5b224cd3f0509960a13344c8b915e718a32665f86d8a2a160c11bc64d2f62c20c9b0a1a165783946f16e1065b4c130c0a51cac98978bc96eb49061692dcc30e52d250c1cac9afa142619829d8bf70c25e4ec25e4586d9c6b589905ba7e5dc678c115e6882dcc119eae90619e15942c3058f27615e305773454306f4cc1bc5642fa418688e511d450674ecc11322ee2947c8c10de5b9861324ccbf6bc1f25dc5a4d11da33d4317d19a7289c8d19772dc679750b73945dc9930c5b43b5434fc254da96d16d16d3b4564b6afaa198223a30c7c93f18299abe159316b2815e19a608e519ebcafabb86d833a61982bb833c30cc15e52f51430d5d52d57))
(k 8 14 0xa2ade57d4309da86524a293f2dc2a657d4318232657cb755c0524ab95d2357b2bd3701aa3d86f3453b4fc9110e2ea6185fd591775b45753713f55caf2dce319633c4bc68858ce32dc5dc59c609862dccf0312b1ac23053716705bac62be9c860ad69b95e29228610a26e578af96ea48bba968e85f54917d59d454bc28a978b747cdd05bab21632f69b91f30c1674bd7b0b28af4bcb7514e53ec2ae1771baa29f61ba3ecb74bc5f82ae6d9e214529c58c6d9452dce515730c374fb47c514a18b70a4aee1863ec5ba8a9782d4a519a2dc57a7e2c65149face19a26c0ee5149b15e728729a211e3941bcd530c7c8db0c33755733d0b)))))
(br 114
(br 87
(br 119
(k 8 17 0x2eea59232b41125691a2ee52c9d05bcbdaee56a862fa2965694a32c5f55730c294294234b130cb717215a5f81772647d50c6585b92327e28620ca50a5584a595a688ac8ad0fa2665ad3f09fab218d564bbade51ca598748c286b78a1a7ea782ad6f514d50b2855cc352d9d1122b251463452ac2398850ff0fb5653916116f272186a5861aae12aa1afa2146d0288a5939234c32b4c11330b91331465ba7e1aa918890c6965354c113f14629e5b9771121166085ac8b48cb10b1023d774e450cad2241129ca4611a2b4c130c14530e56a8655c55c2b56b30422561294cd)
(k 9 15 0x53c61d5f16e286a28a389b50d3f13f50c9b344344b718211a214304b73741aa538b196e14f2f47c9320b950c5ba66272264c136c52c9c8a588d24cac8a592a29d43304304990d112a5b9862b22724d92f04698228a21a635593557b145059d3f654bcab21324e53309fab2a5a86599ce0a59a230c4d8b339c9199e0b35ac36c584c357c52c9b0a49865b8186bd963514ac94b0b72fa5955f14b26d390c30a48b7296618d15ed2f3fc53c5648d1fe19e10a177215570aca8655d7b48c9c96e718091a721674bcad30d7b0c2af65649c8acaca25e39d453048d03898614a2722b2b0965234c113f0c353d2f0c126d5f17b1375bc1ba60a721baa48bda8a042a9e4e4305455ed2f2dc4ec5a55914b5dc52c3053959c5a4bb8bba8a978b7863ca59822d297b1a5154f0c7a9e14b634baab25153f50cfb0851a236c21aa794514f36d870be8cd50c868688a74fc50cb196b2ee5bd45060aaeaf832ebd9635e45155716118155c6153943465caba86a799e2922c2a794314351453c19e6697d51461aae16e51455ca732d1f021a6aaae16b4fccd0cd58ce302dd4f5ec5bd772c655cc31492ae5142dcaba9e658ab8a795f5dc2d6bea8a0ee2dd631772accf4bc0ac969434d52e453c53cd52f41594fca29aa59826c6d9334fcb70ac9aa2765653f10d53c43557344564cf05991a2f4c139d0b))
(k 9 18 0x1824684995f13a65857c8f9964d9867382b44d98633c19e39d3957cff28614732c718608cf2ac7384385252f4dc658609ce619de0e714a2e4cb019a359827785285a9ce6587799e19e57c294ef23c4e4354ef2fc8f84e4e70cd304529231ba1ba7c96e618618a738c61c2dc609de17d3bc304cd11e47cc302f45b936295630b72caa785289b05b3354533c26ce742d5722c193286688b91930ac94526c64d0b2862f972558bf0b90a728a0c2559221724984d93a5b8a285cab2599aa1662e4c139c39cff0488b09362e450cab344276559822fc126594b7334ef0b70b72e42dcb30a79ce3ec8f93616e4388f09b3fc5f9b611f28658cb70d11360a736c5b972738b317e19a0ad2dcb938c53c4d8a799a39ccf0bf1432ac294cf3bc3bc7183e8cf0694c99a2b08bd2727196e1824d857ccf2cc6d9fe3fa7e23e5ec4fc14e61829e9ba7267af67f85bcbf0a7861a925156f061ade9c9f616147ca796336c53d570b282d53f584ff2c667858cff2ae7196e0872ca6685dc978ee47cc3048d871dcbb9731566085948523e6786194f32c14b3fca28cd5943554914928a8f861996b78c084e97211f5dcc58bbaca668678c13fc5254f4fc2f2be8c583d85396e3b452ccf06929252cc35dccd05f8c162c52c4d99e1a2354608528ed2fc52ccf5dc2e6ad8cf09c9811e2b989c8f161ca5aee61a8a0cf5e45e59107d5954f55cef0c38b91b632c61aae09b29c29c4d8a518648d5733c3345151f1574bc2e46d86754529ec38a799e9f96e2b231aa789f8b2b0ea2861cc30be8718c35158710666aae77a1651817e2b24e4baabe16ea79ce6182b2608b5ab62de53d69060afaab9867782aebe9ce3bc1de32c42d570d2aea4e4e75f42f25f4e72f413f50ce7635592e40c6986ac9de668ac8738ef0e72dd393fd33))
(br 120
(br 87
(br 131
(k 8 18 0x2d6b4a862921495dd6d55c2a55d16f2aeac937177514c30ab1435757b2ac7d5dcc685195a216668568cd0b7ab2c68146a4ade55c4e45299abb98626c4e4b10568a1334bf0d1314ef0c31322ea568bb8cd2b2779920d15acb38a48b69a21a2ac9395bc5ed470a28fa27266aae58ccb0a39ea52426ece879a7e196b797b31aac8778574b5196b787788d19aab83355714759c635590b599d1f44aababda8a0a4a162eea18c530c30c6297eb19aa2ce2f6ac8564565692ba3e9a22fc5b450d592f45b45b451d5d5ecc50d155c5f56313928a5245654316d0bd5f55730ce70508912c66293928a2542b2ae9630bcaae5ec12a5ecb19aaaea8a2862ce143564b59aaa2b1a2865256d23455cb18b59752c6a495914363450c63c919495e4246a4ad6b68b68ceab2ae97a0b52ba4081dc8d12427c5753922442c31a50a8626cd5334cf)
(k 9 17 0x4bc2964fc27ec381ecad5a54314355d1f26e6d848caf93f2868e96d1465742f48f94317c33aae942196be8428d53355714304a8d1355631662c651aee8599e0a70cf59c65d49059af6a38a2ac652ccb05a8bd94667a727f819ac393f17727eaba5e2cc918296469962ae5199e7189c8ab9c619aa18bf19234451c9c830cad50ca589c8ca861ad653ccb55c53c4e53b286062af66a8bea86a389c94352c35417730d5d4e45b543146ab8f6b48648ab18736c5645cd6b16b50ca79aa0d536d570cd4e53f0c90a5b1a292ae94335463430c5a58d0c35b5432b4564a18c55d4292574c39aa2b29bad618752c3355918a5753915d32d2302b4c361c345772ae529de0d12cc314264b319e9c8bf97715f16730a4eca295d5fd7b14561c116a58a59472ccb195718d166a1ad203daf6598ab8bd966a18b19562864999e14f50c171515436fc36caca7622c2cd674fcd50a799e34433ce3186979ce1521aa8f92f11f12f59d7b1670d7a8ab794333c59c2ccd539c11a13b3555d5ec5654351c196324669120bca868e8ae96d23a4681dcc3334474509ce6792355c33c3fc19ebda8a5657915761c2cc674c489533d5d52c55c36c6a8cd61c1666a8db0cd33d6b4fcf3))
(br 153
(k 8 13 0x538bf55d1d3542ccc2a7215f18a9c98613957c13aaf94f07b1fc30c8b5a4cb39c0ad30d4309d30cf51ce9c86a8518d530d570cd14f22c22cc309d29e449962d6272618a791d2daabab617e36d3f14a7783356d068a7e738c33cc08b5744eab22a6c697708b2de2d6c39770bf58cd104998a67c564ef39c2aca499d2fa0ef2758d09d5dc2fd630ef08b32d6d334344a50c5143634564be96d344116619de1a22cc156c298a1161fccb08b30ce73d50705a8559162fcd105488b344c31920c530ccd0689867982d2619de9c8334568ef4e4518a936cff)
(k 9 15 0xc395a6684f9c636c55866996778f30bb9864e4798cb1b67f813930c9d0658c2a723cc6193a5a8d15a4e70a90cd14330a5ab326787f8cf057d673fccb0cd09799e61c8709c9865753728e778a28a7ad22d2c2830c4d99e31539166738618b387f9452a4a199e79916a58798ff0ff32c51467a0e1fe41c5d48f99614941ccf5b433c2b29c94741cc51770a133c524a2a0e85836c6584dc8b33d390cb5d41627a9490bba926886199616d2b49c99a83857539177514a488ea8e13a61ca4a9e6a9de1964e4978bb97e4dc52430d4509cb2e272c49490a9514b699e83ac61fe3bc51c8399630c514a393713928ecc99e0a71aa32cef27426e31e17a9ba725dccf0c332c71ac6bd82d2978cb14f2b25dcc397d4e4ef1391b633c659fe1523fcf352c1892fcf307916306719a29c8314f48d0b17d2162857533c19e859b60cf42ce30b698633cb49770a796d56c2966199e3386a84499a4e86783457519a6194a7784e86185157d5d4b19a20b50bd5d4f50b6a8ab182f5752c66183399a67a0eab94611d39c4ec4d9e60f318a7387997e3244ec24c538bf474779aa334ab02da68a0e1592d4d539cb30b307397a9c8bf0a92da799b60a3956778474ab18a187354b31750ff5b45a52f344e70ff0b339cf30ef0cd2fc738f538c5ac5ac858e74bc29d430871fe1fe5989b3cc2f53933c8b041c5f9432ac5b4e70bf0bf5b4f30a296d23a4ecf32ccd116d0b69a25f8c917a4e4db0c90e73445f85a8b317e489c61da0b5474292599fe7987f91e2ea9c99e0e34bc2fd0714319d5ec2cc55c855b4569e64e4cd1fd3f)))
(br 96
(br 87
(br 119
(k 9 14 0x159061a8a564a59333559d1960c313b0688e6ac94abe85e430c955f5451b45ec628688e62a41a29f8b5a9e50c36d5721455ce711ab6865cd526608f145254d530c7d94f27639ca28cb2da4284c9a20d627c951341ce458fb0b99ce26826ab26286b11e1948f848945254d509530a3cc7d9ce5b4648cb8fb314266b69b636aba1521863ec51ade2c226e61a960a127c3d88707f8a1a9e0eea2b0e2c29b8ea2b23454736c41ccb2b408355c5a57b42c0ca5885e4b130e53c7528c4fc9b94731e62cb9a8aab851d790b113e2dd575f428ca28a2b1650d870b5a0e2862ca9fb0eb68b0850a4628c2dd4353c8b0675612d691845b06116b98a39e6ae86589b15714b2aea19b60891a455c9f28c30eb096b2d20d251851aae529a214e14e508750750d247834841c4d2daae8ab85685509a3b969324890b762d6d5f5570b0aaeaf9372d62aea78abaee17750c5a46b0f32857b06d5572866757726ea59060a58be5b489142469860c5a865cc52c634ad11a2259d18d5e5591730ff316ceaba18f6354f0c38cdaae0f355d9f50c50cc3b3a5ad6d4cccd)
(br 121
(k 8 16 0x1f69f9ba1ba9cab25b56b5649988e8fb5bcdd50c2fa5b4ac9baa284c8d28c36956d30c5396f514dd0a29ba9c8374a1a3a4eca2952ab85144ec4ec5b9775ed1f3755d0b49ba17b575452b2a38b588faba36c2f6a28db1fe5b45b5595bc998aea8e6586ea96276514a582154557430d591b66482dd1f07f15947cc3051d1f22d6b1672da2b2a1a6636ccd05651d2ae8588599a179514baa8628a20e85aba2c420e5c90b0aea8a41c8d24c3745bd1d11f21a4750b29c24c4e48f94e20eae82c55d51c9b3542ae59d4527e51c5e543246286a58db1f6678a28b396523459c27e1122553314ea1ab26e833e33d672ae2dd455745ec5495d4ec21450ca90b31613ec12a6793359d4b0a59572555d4742aed28266ab9ba5495d5b4e7)
(k 9 18 0xa589947c999f213757c52ca2a5e126a182de4ccb1abe2beb58b595d2a5372866d8a709b9b66482d62caaf9b69b9a21614dc2de4e5590a2af69789c96f53c53d1f374b719e7d84fcfb0cea3ac38978bda86b68a18fb16d475630db55c5145657529e0fb4fcc394f58428e33624cfb156bda861b6ab89d830d57514564b496151c2dcc1a9e2ee37eab94730e186af860c5389316e51d7b53d430c394e172358c51613ec61c7da8617b1b361cbb98306b1265ba8655d4f4fc7369425ea38b18167215a131e33d635b543068ad230d57061aaeb28b38bcac6186ab8dd514a900ff2cd475eca2a0e11a2a462c61a660c3515730dd36d5710758c16a16ebd9574ec2dd4f28eb0aba1832c63d86e986a7b52af8acb1e58cbb8acafa07b56449a3a17759d4517d0be59cab0a2b422f657d591695f43757730c1f6448b91426da8614347450cbd11a2a46299d312478629430b08ff28a499433ec1f249a9e1264584a8dd30d2f0af94718a565610beab2a19452cc28412aa18d623c6daaea583149f11636c33c2c4c51b4574ce8c316608b1332cd5d29e6291a5f41b63fcb32f430a1675ecaf9854cd590c78fb50c5a55f276be9770618fb5f56305085a55950c564fb6354f03ed4f6a42be2cc8d17b2dc62ab255d5d15d0b323409360d672e658cfb514dd4e4e7)))
(br 153
(k 8 15 0x2eaaca7e0cd5b4bf19608e96e799b61727d834427cdd30c5b4cb41c36c658a58cb30c316186bcaba18666d7d55c1e632c16e66cf355d7d0a1634cd02dc5199a2be61aae28463ccb5b44e4658ae8ae986aba9e778778146509b6c787697a7f9435649c94f0a913f15753d935b4564b6b0a326ba8a78cb27457d9f51caf9deac8cfaee55cb6855c77b3e64c5ba9eae8228db2c62d44a96d5f42ac1432ac8d0cf9b64eab22ba2ba55ac60f32344295718ab684e96d5f4670db17d4e464cab9392ea4286d8ab52c5f42a56d58c5642c65096732c559772daae8fe0dd50c57c8f1390509dea589c97d167634c28a597d50c4e57557d590ae9794e45dd852aea7866d4f15f2a56d30c51c2eab6aae33a5b4b485b48555db7073614bb97b2ea9f82dc731fc4789f9675b4b48c696d2d2a7b2604988732d8f29e57d4b0beaae16d2d2ab86da96c49931e6aea3a2b21de57d39147272ae96d3fce7)
(br 159
(k 9 16 0x2e4768d136c7f89d8b299e2fc53841936778dd0b912610624c6282d4b950cab19328658c7684c9726d9ce2cc2da6d8dd19e334b584389d90a16547421d3b2a433c9b05b8d616916e0564690a599fe34a6345656508d584595691071562dc2ac5bb0e30e5fada66873a966888f8a28abada668ff05fada2dd3b3b4f30fb05148e99e3fc24c26c7f90a5b8b38ff4ecd13cc6a867c5b44793662ccd0ab90a5bc66a8a11e3ecff15753c1e6668ab4ecef0cd3740a92c2599fe16652d1d39c8b08f8b68b3a762da46ace10a86aca19a2351f0b28b7aeeb68b293b624bf16d0932dc9f344f305497e29ca789b064d3b2ac5289b14e1da10a4696e689de05c956778bf3542da1a25b85ba76799ba18d4ecac9450ab9deb68ff0d11872e499161132a785b4995ac2fc19a8f93e768fb36c29c2c2629755646d8c386348d3443fcb485eab27d86153b3b416ec696518a50d4f2441f66281267d98a7f8b18931f6688314ff2d464d4f5b42cc64cd296d245450ac9562cc5b834a6891a36d6d0c69b618ac293a5c853cc5055aca1563cd592ea156b681562f91a2e493344093564b69a24f87997e2862aca71b62866c4b3474e71cc1a27786e93b1da14f314ef2dc0833356d0b713b624d11de5f85f8bb868a765b8ef42c345071fe1de7d8768334ed2768f876ad62ae3454f0ac94f2968f9323ecdb0ed1b6296778ff33ca3)
(br 81
(k 9 14 0x991da2ba2fa9c8c30b28b9afa6689b986ac8cd9770c999a30d6553c334c9ada18f5dc33c2952f62c36d872725095d16b0d561c6f06f5f4c312f28e2f26756b0d1142bb830d7747d730db64d453bc2726185f44e577159594ef33434a8f8c33162557917317364c62cbbb0e8f9dea28624bf25e14267a3a0dd0dd694bf4ec674bc91f05faf247ccd27633d6d3cc0873fc5b9da1b67d8dd58c3ec19611f2dccd09b083334cf04716b30e5099b2e64dcc33bc2dc142619de272679e6ab8839babd85b85b9ba11f2dcdb17e32c858cf20e2ae216276b697e2dc678a285f8d11166685b855a8a61a3e2b25b42fd3b1592768e94279814e658cf3b432d470db3ccff0ac8cb033ca1594565574dc4dd772da618bb85098651ca786194f2ee9b89b93913755c55d4f62cb699a2ca32c32d473fc334b283b4bf55cb98c3a3e16e33ca711f34459455850ae6618a3850a0e658fb514ef5bc55c314ff0ff3ec33c549e615a33419a6189c94f36c4dca79472ee679422c25651f145161564a79962b219ec58c792f53c514c30cd5dd573bd4b)
(k 9 15 0xcf9965b5730cb0b917d334cf50c5cc9b0548549dad285148d1da1dab697d5bc2d65cd4514562cb694f276ae8ae97d1da9c823c679060d23591f11f20e5099a619de14f2c65cccb08d0b10cf2855d27213a778b705b4cf284a930c4ec2849c986489ce23a0d647c3b8a106f13e5bc3751f41c739861ce2de19a77a762e45e473861a3ea289dada474b70509de4bc3bd1f0a2a0e4f8a70c339ccb00da9cab24dcc313716d20c20d8b33434473a3a0768de5d5791af59c50c8f96720c2fa41ada1066bc8fb160d673a8a679e60af94732c1b61b6a293e2ac5986d9868f89c99e768dd0931fe2ac598cb0ff30cf31470db61c51c9194732cab93e3cc51c26d5736c55ab25dc344658a19b6a2832d4353c23ec3866a6e5dcb9836abb99d2ca668112668eebeaae08d55ccb30cef1a932616a3fc30cab5641ba61aee0ff1a450d5958c30c5e4cf04a986d086193236d450c52442642f230ccb274ae9720d1132a195d14318a2865a8b0932558db19d12f2bea18a1ace618585433cd1d39c0ee33c2beb39967f8dd033a5e4c5a8aab91d50c7f8a28ff2a4f316529e18618650a6e51c19c27c6199e2fa18679a8a19aa7aae28e61cab030d4555ca799619e32e286ac986196a38a2b0e28e5590e77855c55d5f09d3bd590acabeb183988f0478e66286599e2ac57c47846942618b495f2cd1d0ab1660952a4c31dea2833d5f0509de234c30b3314910bc98532c32d613fce722d4b)))))
(br 87
(br 119
(k 9 15 0x1362c4a5aaeb49230a30fa2de5ac5bd4926e618649361596353341c352618cb50c51c6194309b57450d3308927e3e4bb899b1eab96e2660b75a44fd1f0e35dd430c39775ad9d16f1774fc99afe2b20b7986bba924cc4cd3f28e7984f8a39160c95ec45ad629c5bc2d6b7ab22f65dd49286618b698d4cd070bb9e6a595a2660b8a9e57cb713f0b748d8728e5dd4314f14619638c51ca3286b49770cb3e5570b6a6607c8fa4cd57157524bb9475ac30e51c7d574f32142dc2dc79aee3e42865b94726e91891a86458b89865649b94741c47441d490815b4a394f61cd14ed5d27c79a0e29c42c6556930c4dc9d9f253c28ca7aee08f2dc41cb4a86c3aae2ee41cab8344c54dc4ed7915761c5dcb4a9e2ee2d63cd0716d29e5dd6950d7b1691f2a58a1823cf3146b58a1a9e20e0ca5b9a29fac231a5742ba3294e09a458146bbaba5a414b6752314f2dd651f41949188f16147c11ac694550c48c8384991a26e234a5aca0ab8b6b994b514594839592d2328fa2ae5f97218620e2cabb8a6061aeeb2b0e14b20e5a59d12361d5d2e214e53d45324296ac8ceaba1432f65bd5929255c1955d41ca1354126ab8ab9461aa2c57b2f213f28c0fa51aae1436357b5ac5dc9b99d0f35bc22483aae2ae675875746cc224e353c21c9f89194e55c48c7989f41c48d3715730e5bcb722c28c1375dd5d1435f5e10bf5a441c2e658ad2285571073362b25757729e57c20c44ad24dd7b10711a2b45887991233a2b4bf61c5a4234bcaee2ee50a966185f4890ce98d5650710733aae8f94cd39)
(k 8 15 0x1b635450c16e8394315a2b29c98628a50c6d9aa7a84d8bd8bd9392c25b47d18a284dd14b47ccb0a48b314617b234c306aaf6a186aaae7a8618619aab18db33c858af9fe20e4fc2c4cd8f923a5dd7b056a0e0fa9fada0b15b42344294227254aba08f126284b50cf16f41ca39160b555c0ea2c4b508b2857b1071420da588fa4d841c8b16b28e5747d2864685a845aae0fa0a141c8b5ac41d5d42cd508fa862dc4bd7b0c93542a54b08d296679862ae3542b54928e3fc2ceac96d0429ba2fd572929fa6613f2aeb68b72666d9e619d0b55853f06748d4fd2f09790a25eb0aae1573cc2c24fd6159cff28e32c3cca32ae3548d16131a9baf60bd88728e7989fa5e5685dc1127face799571969c95225e28a28c29e868b0aee33d2f55c18755c29cb5ac2978f30b135429cad4fd0b16329614f52ccf12355c33d4750ce3))
(br 153
(k 8 13 0x2dcf30b718628c9c8ceada7786a8b3047986518b741c1ba8385eccb17e2dcf31fe28e15a382675690ad564565395f4d52725cc4499d16b56c28c79a0eae83d9871f229456507634ef27438c17e65a0eb187794320e0ab061d6d55cb719d2da5f90a34aa49e618d1815b4f30f3524ad0c59de1de3cc3d58d564a49aa9f852456a7e3fc658bf0618b73cc6aa0e1e68583ccff2da71828c850a39e656812642aae5accb0619492b451ccb41c2aeb48a730e56c9f8aea0e6a8a48a7a8615a83853c8555cb715d2b25f5393bc8b)
(br 159
(k 9 17 0x6d8a18a2965165634d12da1f4564b68b73b4f3068ad22be61d6d4bc2ac41cb30db0f30bd9e6599fe3bc292598bf0b310e27cdb41cd10f30f320c5f8ab1fe5b87f8ef0c3b266d94e1494bc5b4a49e676b3a16e29c4f8ff16d36c5888d24cb7344f316d16e5f85f8b73746787f82d467ada3565f97b0771265b9e67685f9de16d25e5585b4ff2cc2d4bf07f9e64f8a738d6117b2861f4a78ed1651de5382c2798db3b45ece31dec6a7204f8c997b2da5b9a22fcf319e3bc16a678bf0ab29c344a793e7195a161344769da674b0aee7994f20e3fcb71c635461cab8688ed0ab8bf3b438676b2a1feb583e8a49dac3b3a7986d8799a283855c4d85faee23e24cb73cc29ccf20e1e67f8c395714e71ac2b68718598214d10b33b4b707696e8f87699e41cf35ec3740834ecb73442fce303245e85e98f12c49b0e7194e18b29cdb42c36c9c8d511f2ae11e162c591f0b711d87012cb161d6b14948c26c5ac9cb162dcbb8ff5cca70a718a1f54f18b0ad36c33a4296e688584c53b431414e4289362ca78629da5f9de5182ae5b9b623e55d0b0478d136d070ed16a0bb9da17747d6115ab697e19d2fc2fd61156041a165dc5dda11b62eea490a1656749310b23eb096e093159051594852dcad344f30ad1da53c089234f31462c226c569a21068f8345872be498ce8ce9da3e849a9e5b84292308523e5182c91f26ca70f30d10d124c769465f9de398ab8b09fe25e27c2ae8599e1564e4ff38c8382cd671675b447ca394b2ce11a7693733c3b45593e41c0932b459485344584ed2dcf30a49622dc56853cb7126858628a796e5185b88515a47c519360c3a92918ab8d3a464195f2e6538146b594f2ae61cb108329ce30a318a1c625e5189362cbf3bc8b)
(br 81
(k 9 15 0x19ccf3cc6283b49d18b1fe4594f0f9246c383cc97b0e61811230cf325ec3aee7784f8ff19642c3750714514541cbb94f19d51ca59de1de6283fcb70c31fe2750710742c8f979316458d10b73b44e44e4b753cbb883850a725dcc33bdab2b29b94928e18631a292b291abd8979071aa4e4b71651490acb3ab29de2925bb8227262883885149355a51772768587994920eb6b320bf1493fcf31371fe36cb70a4ada2da6da0e10a41c2fc52461a0ece8a79492dab085f82b6839425b4c32b42c4509aa28a14530d652ba9c9de28a41c23e619de54c9d94f42d875bc33cbc96b3bc3bd070c336c7185d14b3b59d16b1232c4509aa1de18b3bc839862dc62891a169c863d3725e1b68f88fa1638c1426186d89c96130c5b8ad94f316339123e42dc5f94a7787784f9862fd0761c1e685823441ca130c2e45b8c31f42dc619da0f92dc6194e107574a598a7793a1960831365b9e6061af66e8ed33c0cf2fc83b1619e4bd4f14f2dc4e4838275612fc24cd5142619de16b0bf16b5a58b3bce309b0ef53c354c342c8b55c15a6d85b4ed3fc5dce30e30ab9c66790742d63)
(k 8 14 0xcf4bce3028a8594338ccf17e6a8b71960d53d4374cf0dd18665a0e0a2ae620cb70c397d2dd4304f86292616ea389b5cc2be7ca866585f4b0a0e272478564a119224c4d89f35457c9795b1f25b98635e41937152678a715b0a1354bf0cf30c65833c830d52fc61ad2719de0a51427792f23e18641c9f0f914a41c41c7f0c327c27c43a3e65810644ad21867c9370ef27c5251f2dc37416c9c9422725c8918d516e4d817cb689b2c45a8c31392945b90610a2ba5acbc8b598b26c619de9b99e7987988f0c30cf38c4bc38cad3fc33c7787f8ef30cf319c19627c5dc5dd5730cef2741675e4286ab96728e468c5939142549e611232c57cc3021db32c265a8e097a8e63d57186157162bc8c33cccf0c30cf3cd3706a9862b427cf361cef0f30f333c59ccb13714713e246c39c62b6658c33bcff22d4b0ff071a1619e838ff22d63))))))))))))
(br 120
(br 159
(br 131
(br 105
(k 9 13 0x1a926c2ec4d89c97a7a89e8a917a638314bd3ac10e1264d8bd4c4514ae86a88d564af0bd334ab06695615e2b4608218af2adb90498b3a82574af19a8f82f54115e0e615e47d8b3546f07315e3acb10ab0ab9aa3786e45b4f559c5ac8b2f4588468b13348751c26413215aa095e13658a8a10e10e5589b0872a426cad056a82234af4c42642bc8d162162499d6116344cd3cc2ac498ba97a28a1a2316aeab20751bc51430237ab2dfad60d15658f06f58caf0a70bf1665e8af33435427a2344e9aa334a70ac95f29c167704caad63789308b234ad06f23e4c98527a5a48f16620c31c8b0ee1fc63c4c95e5e9ea8585889511a282568b3169062b2aac8599595745642cd4759c42d632bc2cc69cc50b32f41bcad17329c15aa095e2824d85789b61d3109b0a3959354b304496608b3149b2b4126564d50932b4bb03795a314af09995a264a91a21672c631630ac7ad22d2b6a823442cd332f4f505e9362cc51c538933041264593324a29cc53ace7)
(br 117
(k 7 15 0x2f44d85eabe08b1694cc22ced2a4458b31262bc4dada33a2da7689d6542d45a48b5d42be4594e2da2aeb4a4a73816629c2cc9b60c56cf30adad257c931a35cc66c3cd4718b60d7f0bf15eb19ceae98a13e13e15f3d4b32342be7a94e0d2528539621825d42cd5d2f42f49b33424c5d87a8b682d5832e6af97a1a957c9327c1762be4d96a9785649f06f51c7992f2bc4f42d56d2c4c9)
(br 115
(k 8 14 0xb514310c2da22db908b306379660732ac2da489669d82f411649ada599ea1522ba858598389751f45a4b19592f5b92bc2ec58d5d0b1976b68ab1661660d9a8e5991626c2b4ba85685d5b4ac9767a82f5751bd5a42b595099b7ab68b18a726c12257cb1ada26cb54c41fc6145749d16a2c85a96224aba96d1255a456d5d09357c4ed6368cbb15d2be5a4a716d12650cb49361831bc588ae936599fe2ce564b1885aba2da1feae8b48a75649b1622765745a5593ccaf31450466d5d15d2cc24cb505584d9664584d8459265d8b68c508b2fc234a70449165684597a48824cbb15631e598499365aa620ceb06ae9474ec1162ce57c57c9f24c2da27d33564bb0a3ace57c2f699ab22be5649d2ccf509d8a2ada50d6909355c2d437ac615a326539bf5643cc37a27c9b5655d2bcd5)
(k 9 16 0x3fc5ac5d95d2ac4f83bd3d1e62b24c8b52ba5785a9661832ac598559de1fe5e8574ab16b3bcaf2be63863863aba4f4bf15d15d2c663831cbf88d5755917f0c72feaeaea628ae84685289b2927f8af2c460d3b3bc13677abe106978a493e5d8ab17e0fe175524b33cc3142c4ef13642cc73341265784ec9b0732764884d8a39625795602ccf524d5f0cd1364bcab0f515e30e0af60d5d0af5ac730bd0733d53315f1162fc37ac60c9a5e57c9b15e58c3d56724d0b31c22c9d84593618a524ab8b6a762762d44faba17b5ac255692da2daaea8a18f22cbd81bd0b18a27d5d564af05ad0b0935b4575592bcc73ccd50b483fd695b43fd5d13b5645b4af28a5585cca49565384987a8bd1260b496d234932c62185589f16d2f45eca29322c9fe2bc8f9762da2f4578cd2fc57c5b5b92cc2da4f824c2da575832ac59ab25783549310b2944f9ea0ab2bd450f50f52cc2e6ae8b3083166b695e2ba5b4933fc126578bb1feb198e19a2cc7f8624a508b1695b42455d2cd3b0a51665141fcff24c334524ff27c23e668a49fe55855ccd16d3fcc73ccd1))))
(br 133
(br 87
(k 9 17 0x1c62fc58c718b31566785a85a9d24e434d4f06761c53d4325e0cf1a6a78b8859abac39e63b8678e307199e5595f0f30cf354778e30f334c7765c1deac8e32be2b24c8cf30e5dcef2be1de5a52317e3266786796634cd5067ab2574a7a7228a246678c516b5ec5f9821c69794e11664cae856593166bf8a086145dd8b64cbfaba15d5fd4f3a457c30aae85a95d5fd5929e9c8b69632b20b55b436cb69775154f05a94f5b5870d129eb4a8627a28a2b2c2a9e14353d6d0a1a9eb48a797f0acafe62aba799ce11d3025256b17527216ab5ab219d3266a91d1822b2748cd57423ab595d53d3715f2c60d11b6b59231262ccc10af9c61c6166608db5acad17f24634cb185fc5d4d15659300e6bf8face8c55745dcbf95f23c0e64787b13622c22cc98cd48c64c935ac5ac4583d8ac93224d93069126669660e658d2f35417a7a8ac99a2d64f55f066b3aaea7215a4f40de34d9d17e604071654b318a23cb5564b48ce82543e8712d49c96619a62aba7998e0c399539a66aea1820a7304bd0a1982688c511e1931f453cbd2761430fa24c468d329ccd3540992049b1c679ada2b21a261cca99a18211a33479ad6264ca868b0eb684696d5159d0b4a9e5b45b5931712b229e2d56d50c23ca79a629e748749e68e82b2605910f31c65659d0e362d6b0e32d6b68b58ccada2b2b49a23263cc7196d6553d0d319a31439c47c629a62b218eb68cd48cd50c52466081bc5f326748749c62da53c53cc52fe13e38620ccf65cf357557)
(br 102
(k 7 13 0x778af95729c55ccf4bc22c59853ccf29c29cd317e116779aa15624c4c49b23e2f49b0a72ac4582624887926c9317e126599aa33a9c81eaad9592be58cc0aea5b4ad31c34434c5fa3e23e678c73cc19c9b83397e1a65382f48b33cc1)
(k 9 18 0x40aea152ce8568bf8b535418acc9e6b69ce17539c354a718e0b53556d5244bc2d2b685aaea6a97a1aa0f334c6aaba17eb68568799572723555d0ad5b4e74ec16d204e70c3aea5a412663ad617631c5ad6d55c64c6a8a4ad61823cd5757545022ccf51439cbf12f2d663ac63165b4ab839cb519d574ab86bcc75ad455642864ed6d116a78c38a707498a3cc654c394f354e71b618230e5ac5ad630c38e764c93354c74c49b0588ab3a4688db13b1a236c58ccf2ec344ad18e1ce33c09f1322f9ce2aebb89331cf30b315629c778498ef17629c8b0b533c1564a85a91e2ee5988b14e24cc735417667834453aae638568459673543557f0b555c564ae9562a4d10bf2b2568689662862ccb53cc2ece939c2fc688c79aa9d81b6ba9aa18eb59572f4911570c11e62d624c29d57354c71b62ae3cc6d8c727c3446d8539562ae639de16731ca182ea35967344a18b330412a36c59982748638b504e8de5984a97624c1bc50c9329c6d9aa738e60b50b5166798c12ae6882ec5988b39c5f8ef35422c5d8bd068b26ab99e0e630413ec9aae6d82d557039afe55c1cd6b01b5d71cec9926126599aa639368e8c28ba9630c153c9d97a06094e25e3ccc74c59d036cad67463a8a1a50c755cc2ab21d255d810db19ea28548af9672c631cbd11f344abaea1e6b4a3a0d11de2fc55ccf30436c6395a0c734431ccf3cd6d2940bb39d6d0cf16b30a5d4bd19d315390ba96339c56c38d5f31cac85d8db50cad057cb591e718b88d117a4989f071abe5384589b33d2f0db1de1872cc5385d4b322c55cd30a72665d9ce16b2c42d64d9762d6598698b329ccf0b312a0ba91e25445ad6568930bd1a22cc9b039abe0ea1bc61cb58e62d6bb9a612a214b318725e57c9329cc7354f5)))
(br 143
(k 9 16 0x2c4d35143156d04d9561365d4a196a30e59c63d932765d82d49318a638ae8a7a86699aa0698ab166a1a3a608bf8bb0aeb266998914550ce902623268eb1223a2ea19aae93669aae09b55c4cada608474c716b53c574b98d2aea23a55d8934c654ab8b58a2afe246ab936b69aa193574b594f04d85695ea0855caf2ba4c9a67485c5572b20ad5c4579572b2a285b54f5a54336c0cd2b2b59450a72bab6848d6b5d4c1055af609b1cc4ecab0af24d7f17f1a624c9198e0aca4663ad60d336c4d8588af24d573545fd1d574575732de5c4ba97b1475ac2b68e98e1235ad5904c9b6ab826d5d15e2ac52a8a748ab8538e72eeac96d053ab2b5a86778438cd1692a415a53ccd0ad05699a3b9575dc3041bc304991dcc7936698bb8d12cc274344a918a0e6b681ccb4aea0feb699a23a13a55ccd34cbf04385a9a2558b30872fc1666886897e166628589a64d9ce0870b153c8b0b31622a49b0a796721ca508f11626ccd33c10eb696909f10ea78438a7ad229eacb2e1a6514bd8b514529eb6867ad61a6b484c8b514353d595dc2825d57b0a789934cb68a951431418ab49a6aeace15219e334c516b08d3556d0a0aea574d351c2545145a8cd0b55b58715923a1b666ad611a17e8e8ca92a13e6289d1493354f0b68cd26c1324d9a62fc53cc514f1b348d89575572bcf3)
(br 146
(br 115
(k 9 16 0x2f6166698694c4ab6162274569a60ff56cc55c431437a7ab0ab38c28c5a3a6746142d51d6944ed8957d413021a256cb888e98111d33d5f5d40c790a498c74745ed5b1fe3ac67cccace16734d814f40c5abe50cb51aa2c4f50f55dc604eb08d3544ecd10b31624e9ea13a1a29db2a31ebb9810c10c1274eb0c11a27fb3a1432d47f856cc51853549d6f431e7a8698c5286a78244d13fcad09b1b61665a81b63e8bf9664d8ef354698699828ead23165dc2bd672e61473158116a1830f3204af0af36d4f0d312a1361de578bb1661666995f35434c34cb33045fcc58c5abe5aa3a03da8e2e61ec2457f24c5fc1e6bb8bf8f360db3204604c1314eb02cc136598f6d380f6bb91ac998a166122629a216a3bc2ced39933142cd5f31cff57409116a2ba5a48d2ccd115e2fc2d4d516212229e5784d9d64095d14e2cceb244c50d118a6087f8c11562fc5790a0af244d50234b3344b504095e3fcb17942bc11a62976162698628db3043144ccb33547908918234c16a469673442442fc26cb31b4ae85996a6a86085a4c1314344b53fc244688428d12d4589ea0810f32ccc53ac931671a210a304589660992ccd507f9365a85fc598af3ac24cff1366298e0c71a613631c64cd32cc3fcc556c614c084f90a1a6d385c4b496650cb51695d55f057a863154f2b56d)
(br 127
(k 8 12 0x2da2ac4d826cc71560e956c9f36c31ca715b2d228eb695f2cc3ac31cb30a928655831d6d26ccf04695d0c72ceb499a143304599d618a6395d0a73bccd13d2da2daba8b1ad216aae9a2b982d48eae650434eaeb122e6af8b9b1e6792615d2cc574d11b618959c59d5d1675b4bb4ec1a232423ccf2ec0c090a5dd5f2da6796616d32456827c7f3345d9b61b62cc4d85ccb19b619e59abe0678b121457c7b2cc6dada639ea0b8863b0aafa822be9e85988d152314a1ace16a3ac1c75ad5f2ce63ada32e0bb57d7715f16336d670bb966314c717750d690a918a0b331cc0abe2d63cd6d51c2c4344638c519a36c604b999ec98b98b998931c31cb9aeeb58668679362da2e6cb967314f3574af)
(k 9 14 0x234588aea9e678c70b496d0af55ccf0af31ccd27633a59cb895d2e62ba06298eae9672bd6d0d6869162b697b60419e57834c9356c2bcc706997e33c604678b33562da5a95eaea3a2da2e2306aeb02a7861c6cd8117762459c61c439a65dd690d50d510e5dd6916ab697e9d9e60b4a5e648b498a1526d8d30a526e15e4ec8716d18aa38628db08728e69aae5f8a3869aae4f85f94e3d5431262fc204c505dd3d2ba5a92a18a3049b1571361826993e1e651c205775742056d31455c5cd7750c48c9b936578a386993717eab82ee4d90ab984d87d18a579521b315750cb5024cb555cae9523046294e6782464d89191e1e659ada16615748c49936bd85a48f1da17760456d714f448c5dd9d5b43ccb318915eae9523023245984998269848c3daba2d258cc096d24c24ca5314c73ac5b45ec574bbad231caf0468b15b424c6dabac08678718cf5dc498db55c30251caf15f5cc316b98b995eae95f23cc597b1764bc26ccf057ae269cdb55d1d0bb94b48ca3973053aee66c5b457a8e4bd5712f15d51c933ac17136cbbaae2ad4f0afaea052abe639472aeb898109991e62c57d430af1762945886a9b6abada0af14ea78c71af0c7176ce943316af86d99b55c162638639923ac4d8bb5dd693d40d2bae70c69aae62c55cc51a557d6d05f96216255c4d95e1a55dcbb0912ad5d0bb0d316d38d5705d8ab5dd5d0ce21d694ecef)))
(br 145
(k 8 14 0x29e6295e2ee53c5b4a538c23c7989e9d2314eb0ad19d17515e629e626ccd31c0c14e4305433ac748b6855d4f1d6171574af27c13eb6b5a1d657413675ada15d53caf62414962466a9e18953c5aada589e60b595e2d5590af2daa79aa67823cdb11631c2d66988b19a538bb8ae36c7d17723c6785acaf31c9b14727653cab0af0af276b59821a62ac61c5dd6d29e578a78bbab22f4a494ea18ae82f55d3ac5a4f50af15d2f4674a75642ad3b4e44ece93bc3ac2ba2ce5d8ba99e2ce63ad606695e2356b063ad6679755b4c115d0f517a0af57d5d334564ae98e9c8648bb05889f2f422ca7a926385e8b591a679d215d4ec33468854816c830ee6298e2e65eccf52459caf3ccff)
(k 9 20 0x2be638d31892fc0bf4cc5a85faba2bd570d329cba98215e17a5295d2ae6781264d98e33c718bf4bca185f8bb1a629c2cc5e85797b5644994f2da5d4d30d336c5d4bd1332ecad026c7f15e6896a3421a25d58f3121a2b88689b61a22cc539a329eac982a185a84997519d2da33cabb264d829c2649b55c599a60d15b42bc2bd4f14e35699ab21a5332ac824da55b4b50af1714ccc394f17159d452eaa18598a7193312126bd857a864dafe6a831c718ad286354b51822f62f6a29a2978af9891b614f64ca19a62fc62426575133564b8855c4a9a657d5d3542862cc4d9aa2fc9d1412b257cba95d06d8b198e4db12266a197a14f34c15669a66609d27385e8db0c919e14e59cdb02b4ab1362ccd139d430b30bd15e678558af0e726cdb05e96b1a51665ed9326cc73a4324668738bb3452f3fc1a639c56453ce72b42bc2b4d3176af85daaea185f839c732765cc2627396b22ca19561b62fe64d3111e156a195e2d60c760d7f17f5cc19e63b262e6ab88f26c0bd33a4ed315ac13a5e8b115e29d570af19d2f429d57276478af94f0935ad4334cd515f15b1c62ae5dad60ad5c4ba9a2978458998ab1063542acad1626384ecbb11631c5789d8c1b025ccab32464cb999e10a1364e8b594f2bc5d9b61561ce568308992bc55c264af3244ecab962699d27785a8c118e276688ad86aad209339d5d0d115e2d5570ae99e282574db09daba68952c4855c53cb98ee678598599a21a2609ce16b2cc6898ebd8588ae98236c16a5f98e19e6a8694ad863aaece8baace6881265a8eb57439cc72cd6d0ff19e26615e33d4f1595b43456739c16a67aaea18ab8b984e89913eab8932fc2aea78992bc1622a55711e2b423cab95e638608ad136344e734cf3))))))
(br 153
(br 131
(br 105
(k 9 15 0xbd1862ce1913d461aae8585e8a29593d4a495618231451c9a97a738314e73cc2f40de628b339c524ab2ee73d5951ca298759c514c3ad62fa18a73ac6176315573d4524bb8bb8bb90ea399a18a2cceb0cd3cd8f23c54c355490d532c44c12ac78aba8e2a6b590e5e8488eb3cc2f44085e90e3cccd0a397a498a4845926157272a997a6197e1ea122c583d429c2f4b689d2c4eb24c66aa621cb58bc81bd6b16b69cb6a9207515a17c9305692644877146a98928bc97117aa989d2ba5b46684eafa2da19ac8ad6ab98610e10e7a824cb117a7585899aa39de3c619ab58608c966c5dcd516d1d651466962254bd15228c5386a85ea624e89a9770bd6349904e97a6686695d2da6485b4cd17a58aa61ea226a48ad8ce84d59d3d55901fccd5ec448cb2faa4aee19a1ea50c3d56b08f3348716b0de89a8e5586a8b697d196515132ae14944cbd08f0478be5e86a8de0be558568bd1fcf5055a8a17ea99573350b0cd08b15619a314eb28a65856a927986684389d112349390d519a2745dcad5242b4be89d2aec09730c92b22b2a984ea6a1492b57d06f10e0de5588313522c47ad67a89a95317b5acbd30d6f)
(br 177
(k 6 9 0x5bc5fada314cb06f11e1aa32c22ccd2fd0b1730ee04598a658de0bd67c8f0c4b9e5bd6d54c1bd0b0a9216bb97e6184c55936663cbe98a18ab6889a165f9ce19a176152739a23140e7504c52fc1266298e28cff)
(br 96
(k 8 13 0x778a39d628a639771fe5bc77a8a50c5bcbbab261821c514ac8bd9455c4cd2858f01dea2877aba66942c082b27f9762da1deac94330c1deac8ff31c50cad89f28e13ea984f98e7597a0e6b698aaea863998aac95656c5d859d5907f54c870c79870735dcff5145ec5f8b687351c0e6b996751416255ab61563fa260bf54c4985991a7587f88b11e619ce26233416f3ad855a4b6827d6709f51c4c4898cd63cb7ab22eead8779310d7aee63c2da43ade758d78bf3355309f1a25c4b599d234c7af62d6b6875a6a16f2346195216230cef514cb0858c73bc6d53504ea6ace84f96f03894277b1a618628c35f5590779862d56d04f986528628c908d0ef284629967582d56d18e31a658b6b3a988345592d214363465ae218650c85afa04fb1a77aba1b927d6d33557)
(br 195
(k 7 11 0x16d1aaa08e70c79aa2d6688688c30c3354f507799a59c5c4d52842d45d85a9a273a8a28a18d1aa619ea1352f4eb0f5145344e70ef335531450c35bd951aa3a469466afac7b3a60428a7797d5e41a2beb12ad96d05e98e0c72b4cd07f859afeb6849afa688b68bf16d3bcd55ad490899261de29ceb17728c3ac9f09f2ec738344b693e19a53850c9ab3e478738c5995262c696d3bcc311316d4c4758cd2fd57)
(br 204
(k 8 15 0x3ac3fc758bb1d228cc508d17627c27ca332c196758e931c2ec42cc73543ac1fe2ec3d4ac9560fe8985f45d3ace7073ace7498a11e3ac76986067c7f27c779ea30c988548ef169494eb32c42c7a8ef0bb564674a4a621593bc4f9866a93a0ad3bc61539326bbaba272ac8a1afa1d22fa56a8e54c1d6a9a4a1772ec61aae2ae2faac9710ceab2ae953284e731444c7a8c30f52b2226ae98a2621867a9de1562d45d8c75b4d516d0c744c0c75cc933fc2a4488bf09f2cc244c339c3122e89902eadace8b4a4a16a5257d3d4d119c39c314871aa2de09f5cca48b39ceac9862a61aa3455962c4c5810931962a6738b7986b68a50a9ade3bc18acf8c339c638cf8b7986659ea1662ec5f8ad9ce1ce619fe2a631432cb316a28e32ca997e2de618c73ac8b)
(k 9 14 0x17e5a4eb1865cc5585a4f52ae59c1531fcf55dc1fd131d6147177675690d2b0aac8ceaae1591863fd9d574c539c55ca49921a5614366c29ad26228e898c2986b4854cf56343bc899471a12b2bbaba6a85653918d5a43bd5d0ef524cd05f9a773cdf9b3030ce754d8b07a95618a7387397ecf9763bc56ce71532fc1cea9b160be6586585faa675832c628ff56c32d6b07a9ceb3b3ec7831ec6ab25742fd532f69b82b45e8c53d45f8ff0cb3ac32c5f8ab335470ff1d616b2a6618ff2f4c085e8778ad3626687f9a2a485d86898e1aa618eb3d42a675818a37b5e2fcc332d6f0b30ef2ec1aa524ef26a5f8c506a9ea604a49860c557451c2cc5faeeac875aa61693155b0b317644d6716730ce70e917a292499920fe27c28e419de0a99de7a9130b39ea3f9ce18644c9a97e18a28e779d66593ade8338d51d62261925a4eb131354bf0b30bf3accd14616739c3bc4faae17a52423d573342a65dc6f13e6a98610e28eb98e71731d61d644cbb8fe4f8779312165f9960bf5a417ea9ada574b98658eb16617162cb997ea3854ccb56c54c7985f9ce17e598398c332d6722c59cc70a48bfab654cab98e1fe30ce71460f31fccb04e9622cc32cad1863242348599a3549f1e5ab))))))
(br 127
(k 8 13 0x15f1de2e6a285e8a151c57c9d2be4d4b59b63246285e8509de4d457d6b17f314c705e863992779350bd18e62b26748182689ce1b6538eb0c91b639cb317314f39cc350c1b6166638e78b30b31a231d9339d5d0ae96630e304db1d6b68b886730473cc316d73cab31413e2fcdb61c284388c531ce70e71d619a5196963c1dec58e0ada7aa9e15f39c3aca70c136c16939cc12c629e6d9560e75a4b350d2505099a15a2ec66857ccd2842fa73937304db0e726a3bcc70e72f5390668bf18a3458f09a9b63145b4a1604f3)
(br 119
(k 8 13 0x2862be14ea78634f5316334b694f55c52ad2063abe53c57559142c68acafa2d2c096d55cc314f51429c2b2c697d0a75b557334c10a194e39c63a6214b18d0ceaaecaaa657d6915f614286af8c3aae186528a98a533454c23466aae51c334870c3294c15b42ba604c6814261b42b697d30418232ca11d2c28668304e730c30cc51572956953c5a49f635570c9574b8869ada13ec7860827d57274cb54c13ab89692ba182b694f14e6d8508ae8284c1196b693e182574a90c129d473ad250e915705e9d67498e1d26186a93e1862b468830d693541b6cf86aa621d21d29895730c18631c589aab486d8e92942f4eb61c6703a451ccb3ad5d0a30c29d256ccb0c92646a8ad5640cb07130d5717cbe851cd533428eb595a17e2ec618a799639d255a49d061a6e2d2928284c319232ce928e28ea19161d255c49455ca399623c749d617a32c748ac8cd2daab8548a750d3134d1d)
(br 115
(k 9 16 0x34d6744c305592b69c9353121ea92aee61ca38224ad842d59305132621a68eaae0a955c55cbb8b334ceb0ad952449963546286288934c1e6b3865aae9884955b0b697a3955730c15d2daaba3a2ae5b49ca2626a619820c3062902658929a6ab9d61392247984491d55c11d55d5b1ec564b68a3a26514c106956d55d310a39961963cc929a67593ecf8b3834cf50c13ad251673cc2b68991d02b26057d2da69a2660833265ada34ceb0a90c15b53155c344628339132cc6584398255c21c2ae6085ea72898558b49772ccf534c0c1169142549962da494c555ceb23c28616722416a44aae659ea18234c13ab395710e65a3a326062982b395b4e4087634c10ac982be860adaaba261a632c629d63fb1e0a3a4a0c144c61860ad24c55731454cb48a9a4a3cd6d0eb4d4122bba165f83ac2fa75af21d6b688991d1863ad7732c5b53105658d44c9897d042a26b68574b68be2da5097d47417a2759d0a15b45b57d30cc11691d211323a74aba5b4beb1226255c5658d19d23aae85dca15b4d50c3a621a50cb1a6b697d4c42fa658ac9a6bba3a17d4c4c317116d30458c6997a2b2619d65a5430b34e41ea6143047aad2b68b4b020c36ac34587182bb81a6c2aba2fabb863d8534665cb399d5a51d4955f06588f14e4e8628bf19c458c704587288b2d4cb0b496a688558b134c474bf08b0ad34cc322431c30c8d1874d4274638618f662831c13a9a9869289295623a658cf98a458618c512511247858aae69ab60712d45688d13a11a15732caf8658db42c730a734c21c21cab18729d430d30d32863785b4bea86615591b661a3a050a165f45f4ae8bd34c614be98a9c8ae95915d5b4704b4b0230214e42d592d25b58d55c18e62b268998228a5a4c38c38c7624c9829cd355d3106098a18a6583066093e2fc304a714217114eb6853aba102be969315253ad4f)
(k 8 12 0x51c32cd35ac9c808935427c43982698698d557c62a8eab8f306db0a5dc66a161e615d4954714757c4954f04289f304cb5e4988e934d470659a61b627ca9982af93518aab9d629e2ae304d309a8d318654d4f3ac14a32d4f0254d32daaba3a798524b32ae0ae93eab982858c089cab2216ab8859b638ca7abe05f96630427d5734c55c55cd32feb6818a698b68c530474aae1d2bf89f17e284658b35b462a4a758196929d60bf13e75aae718f351cc7)))))
(br 156
(br 99
(br 122
(k 7 13 0x3886d83695f39c9b1532b2bc87d1792855b20e2cd0b1070c30a122d5b3bc2042050734cad107040a0e4d82858d0a10cf2057902d481122d69995d50b093199244409de66810733d9933453d850ba95ace98a186ada0e61d5319d346af8b48cf2beb5867d9d504b3aea31aac8758459421d619e20507107295755e49a87f8c32d62d4a9859cc316ab194b1872ea34d412b218aa7b0a5e83fc23d592d411eb59592f53d)
(k 9 17 0x778af2b46689f1633b4bf8839131d6b7842d632ee2a6898c8a8a979670590ef2f45bcb3a6a7f85e9350bd6154f066a6e5bc216bb8b3ad2a289e8ad19aa58918eb57c4d430462833cc51f466abaac8306baab60c35d42957957c57d6915f57457c57d6f2fe20e57c4dd6f0d359d5d1daac841c574ef564cd0ba95d56ca094b17554cb395944cbd0668b7aba514216b797756416675aa68396703e8eb5dca29593bc3acacabe2ba334508c115a1592ba57d751825e9fe65b3a2262ee15d33ac9ab28582bcc50bb98a564cf3ac44c42c5297d1da19e4dac6978b195957c14261852876ab219e5797716f2ee75a6a28a58c5ea162ea0af2845756314e8599a013eae99eac95e0a1574ba8af3342de7997709354ceb3142b45e8cf2be69a0e15b2a657ceb05bcbd574b585083eb3a1d2569862ba07d674c333559093061ade8596b25e182bba8a77ae609b5fcaf8adaba59c6141f462abaa787f94f6545746097b30e1222d44c8a1182758ad8ad9667faee58c5746755f564a28c482bcbd3ac2d4569661d614f3ad5d1672cc6098a0bd18a75856966304710c50c556c7f15942c53c569a6899ce31a1136347694a33210b44c1daccaeec699a0ef1da07910266b1abc93d6543146685e4af15f1decc9870cd0af16228599182758674cd655771951b32bc728fa34c608579b3245892d61a6bb8cd44c36668476aeea7aba14a0e55e4294ed58c34d4f0a794a57513036662af218ab1b3261c7299a2162c43a4b50a5284ce97910b33422619abcb3219a3b5631a662b2abe8678ef26a34c195342508d0af2ae8574c16740e5295790adb0e294a13342f2608cd1912f25a8c894abea16a2830d070e711e20e304e909eabe50936182778ae8bd4d44f4749a60c33049aace2fa6d4d28aeb2a19a7698a0bd19964c394ccaee1cabfaba1caca8609dace826d6b182173574a10a167433a578c12fa628be94a30c0af6755d3350b56557))
(br 131
(br 105
(k 8 12 0x2b2c69451ceba95918716f2ad45204564a29862de759572342b56313508d205452c456444cb11ea4e8498589452b2578479ea4a8758b313a44ca28a295a2ae4a9822825a45e48993a5d430d591570e73acb1855a2611661aba2ae15d275595f4614898af186564ad3143d430cbc85599655cacb32196ae8ae95e1ea4099a1692be5f4c30beb0eb19590eb0c59327a84d8f558c22ccd5e426c898b38ab8af6755916f3ac564cd57457c898c78afaba5e563504bd)
(k 9 14 0x17d17b5743b430d572baac8978ae97eb18ab9ea5d81a11563057b4ed5d1952f22babeaae2ae17f55cb497b574574c3564af0a71021023e88b2bc24c65c8b28422d5b0af3055d1750a722c5d49b3b455cae9595f40676ad5f0675fc2feae95e59826c8b14e1fc30ab195d0b322c911412ba564af2f4eb0ff0b50e75ec2ccb7abe5d81fe7384097e5dac617aab8af1591665e42cced0a116f2cc22d5f10215d2cd352d41f44696316611abc96216a28c2b6bd8ba95957c8b16f15f284bc98217b17d57d7958cbd0c11852b21162055d6745757d0b316f2be459da1461591fc8b2f4c53accb0ab8ab8b79592f6619de519630c51593bc5ec30cef56c3bd430659da27633aac98616330e9dabaaf83326198f3bc3bd5f15f2465dc9f55cbb0ad8fea995d2d22f6ba97d31456cb993e0a522c30c9f09f26c27c6194e3b4bcb1a5f46ad5d2de59abe24a162458a994e1fe2baac986778538af9661ea284538ccae661a8607f50cae81f5750c129cef03f966346116c6860aba5084f93629d5f2f4eb0be8c355cb48aeab25799a19a31eac8458ff32c2ea669ea2b62eaac8ff2f432c7a8658f55ec30a5f4c52f432c63cbd42c22c9b58c1355754505f545574a1af618608d64c37e9aae6ae97b56430a9e8950c157428a4095d334564a097ab195e1fe514bb96907a986b387fabe2ba17a76ab22f642c28285b7214abb85e9620531ea06d2f43b986cf93615f2f43b58f50d630b1a8a56458d5d2bc2c65a863d452c6186ac95e2b631eb19592f42467f96328a6585e8c314317557cb53d56f2ec19a2f27ab320b116aa28beaba18aac828c810f3574cd17a5787a9450af2b2618c98af18650d772ec08d2bd45051ab2618508a315e2f4cd3042545e826ccd0a330c62caf5f56355ccf))
(br 115
(k 8 15 0x2faa78204b50cb18a305131fc59a9618a2265998a51467ace57cac85a4c316615f2cc514ac8a1304d50812fa30457cb30c117f2cc79aba62822c71a9e67af62ce574b48af9692ba60b0e17a22411e858c530467ac60b11aa2ba62ad20ceabaac9822ba3cc574629021067299e2d25eaae578ad9690c3abe5a4ad9674ec56cff0ff30ebb9452b2182b185f43d5692242bccf1453044ed5b55cbb0bd97d53cab94514f2be5ec3055756c186608a78c115eb3860aae57d690be89f14f3043058f44d770ae98a354608bd33c14e8989d95957cb334c32c23c698bb3142fa33aae98a578234af1625089b91627c2ba57cc52cc4c813e6591a2cc4284688b314c10b319e050afa5748131456c8b13e5a84c8b199630453cd32f4eb)
(br 127
(k 8 12 0xb12c6588fa4f44697715d1792d6588a713714e6197a27a1596748d0b15744dcb397a5785186197a7a82c45bcbd96313752cc32f42ee61ca597b674678bf2bce5061ade52c186568a10b30b31dc564ae94e2848d5ec11a30c29cbd2ee5d861d8d2965dcaf1d6af8438b395e3ac63ca750ccd16705da6a57d8714e2f4db0a30b32be2f4eb2f609a9464397b2c617a58c5bca73ad97135067c7f50d7d19f6242f55f18f15e4d56f2c604695e2ecc119ebdace0b31d65eca7051ade58c5ed4b1dc28cef5dccb)
(br 119
(k 8 14 0xad95f16f5143054f07a85e8c134d6f0628ad1752f4f552c578588af0b7aa657cac9820c354cac95d15e629d61693d58721c2b2918a1af61ea2bc26a578569ca334c328c564ae8569ea698658c30658c31a66a9ea33c33ccd52c4944f87a99e2763d4c32ec33464c48d4b0b7a466195e0fe48ccb1aa3356f1c61826794615d314574cd0ae996334c13ac334608b10b1264d321d7715f2b215e56424ceb63c2deac97a32a1973ad590eb5dca2ae61b6186668bb9761122b29195e17a6785e9d611e334d31852b210254d75314f529c14b3345daee05dab652d753d415d67c2bc61b1ab7ab20b989333460946175334ae9421865e8b10db2bceb4dc0c556c5e43957730ca30892ec56430c669ca678a79a610b2c45f4cd13e578342ae8aeb3a146be99a1ca575950bb186315590c517a7aad22ba2f234ccd0c35f4eb0c7ad219a53d590c699abc8186a28be28acb8f299aae8668c314f5657d30557)
(k 9 18 0x2de3acf315d2ae1775ecab8eb57ce30af0564c155c31a574af2ae1764789f5bc55ca342c2b257857ade58c75abe6d89b81ea5dc7f55c13e624af97755caf1a6718628b997554cbb96f2c62e6ae95f15d564574af0c6986186be85e97d5e45f4ed0c505dcc56745dd8d5e45dccaafa928284254c52bc5e8c1162aeaae758758758578eb2eec7afa61455d5d53c5ec6986994e2c61dc20cc319614213e6191e145574619361795142f450b1a0c116aaca7a53c4f8e51f44a8c51822f57d03157318217331460b3a33aafab22e664d4519d48d5d03e902354428539826695e0bd19a5747d0719630ae0fae18728de41a9e2b23343e8579ea11e5296a17a27cc305790632a9194e5185383154f14e5784f8bd30c29ccd34d5705cd5d186ac8564a33d4a787a8aea9ebd8ac8b79ea5d813d5acaf5643166742bd7f182acabaaba6e8599e1c60cf0e317d26e6789f55c1575f4cf58ca316317a2ee658a72ec0bd5e419aa299e14a304334cf5f4294ca8cd5a5570bb8ee1862f5571792ae67ac607192ac68bd05e8e555d7d17b6154f2bd0b0bf3ad2f))))))
(br 165
(br 143
(k 9 14 0xb50bd5d4548ba8b51da628b9979189326b18c7ad2b48b52822be18ebc97a61d7526c1d22c665936c686245d95f1362a56332d2f1a616a74afa0bd996176678ba8d534c598b48cf50c9b5142b6978cf17b2eca18a19a60bd9aa4c86a95a599ea1aa152558638979764d80e6d18c124c2ba548b4abe13663ac66584c4e90cf354609a60f2282575752cc2ec2eccf326a1a3a32e15e32ccd97d312ab8bc8cb14f18e29e578bc9754c45f49898123aab8639eac493617919e1da4f93633462413e57989264d5027541474579d269831caeaea2fe0af32c675415d53102feaca465798b55c1fc6a860aae668ab9ea53d5f02bec386894f5a4af21c2bc6594f2d214f2bca29822ed5709b39d4336c5d4b486a95715733451cab95e060aea57957575591750354bd0bd10e2bccb0d561d752643525e9750c7334c6a829884d8cf1822ae5284d8cb90e31ca39161a2116a399a3065fc33575504c3860c9b0a9982ababa1592ba5a5472bd453bc68d6924c5fc60abec198e1825a5630ed48c3bca31b3163246af90e0c7304d997b51cb38a399e1752ba17628d933bc193146bd85cd7b5fcc726c2f6ae85aaea53ca098a1ce2345d4ef17518e62b660bb05aaea58ccb24d5f14f28216218ab196757457463b4e18a31cb18a7979304e7055a4636cae86397a28c574c161d893a40c739c14756cc719a3457b2ac1ce31d5b2d228cb19961a232c519de2825a4b19769785596950cff)
(br 127
(k 9 17 0xcf18f0ce8a29426087295a618db59c1a2609ce0c117948c31a515712f2459691411695e4af59c2a468aee2463b47719ebb86290e10ed381fd7739c2ce548d998a3bc9a851af66383f8b397613559dab30623a67b1e0ee246438b495b1d673868c93306638ad9232ced58475671422bccf57c0fe31dab14633c1da9aaceb785a4afa265e4c1a8eba85ed471ce0d112333caf59c4c47598ebf9962ce31cc386393526c32c39cbd1ca36c30ccf05ea4663abe18e146c39de2fa186b395d31418a46853d7b26c31d351dec9856cc70af18eaf8658bd99e468bd8c731461d351debf8af9670b397ac38b18adafaa48b50ddafa6f54f08e986b88be9755e4474baa82181292b193757589055ace09d59c504bc916658b3865916618b395e196bba86748a3822ccb19e3b8508bd9a21776245a463857af6b3996548674bd98e177574af17b1a236663aea2f22ba5fca798e63c4e88726e0cb30263acec498a19e32c292c48b39961964f98e9a83b821ccb15eb3a86798a198917b5a52f)
(br 119
(k 8 15 0x5bc3d547075aeeae84c46695d5dcc31852ba2ea524aeb0e1592bc668af986638146c19472bc28cc30c32baba8ae98ebb9aa1d62fe5dc64cc753c6ec5d57714917a638bbafe619d22925e4ba9710d108734c10ea799610e29e3f9560fe21c2b4e330d7750c09195e60a46578cf0cb31c50abaceaee2d2c78bb8a10aeb52304cb5cc2ba5e5d1169295571690abaea1232bd9d31a2babc832c61b3233a6086195e15eba8ceabab4aee66891813a549855a4ba85dcb49829e827c284cf5dc31d4730e1b351d5709f18657aba75b022fa604bc856866cc7ade2bec58e765c638cd98f0c7b3a66cbeb16ab82bd8d0cd1232bd9d04eb7abeaeeb48568bb99d1775f569302ba9ea1772ae2eea198931ec6830cc1306189314cb17755c2ee9a9231b6c0aba0e70e731e57ad23d430e1822bdbb5758115d55d7d063d696354153d25)
(br 115
(br 142
(k 9 18 0x2ce16732d7525e17d32c6198f55c17ab485aaae2aeae836caf16331d4f0bf9672ba6583449309333cbe98f3cc2ea5a9711a297952c48b38609a219e2ce3e9960f3574a10d52ae14265830d694bc186679d24d8196548c733c5796619616a3a4cf0b334453c5152f0a11a2574a799e176c78b330459c4f92f29e4e868b0e1861426095e46af616623c575252ea0cb18f2f48f0c7b2e4f8af55c186ab85491e678ba8aeaaebb85e8c1060ab6748748c133cc58b49854c54f34c32c4d8af1662ec6886595734c1a6929aa30a608c316ab48cf9a3282c6867525604262a08d1ad2ba8608cf1255a55d1310cb59cc298b166b497518d2bac0a4a2ea32ce9023cd55a59d0c5ad2978c58c097565d576cc931712fe49459cc297f5d45d5570ce96716aba83546096611e698cb49468d5729eb4b1e04c4cb33ad1aea33a6a868d753a455c2bce90c7354ceafeac824aaeb025a4ab8366b4b0a56cbf859acebaa8e11624a1367498e33c0c35d4ad32c30c5687056949468c5d53132cb506595a2a45983f93a0e25a98217733c609a234d7d57c3ac1a2b3b1a0d88eb57c635a12ee1822d5574f57d0c302d4cbb56186bfa621973525a99e5dd5f0a155c2f6a0aceba8b8860aae0c1345670cf0d35f54f060b0ebaa8a16a16aaf8cf15f3440d12bc5597d33c0af33d8d3054f56543)
(k 8 13 0x14757cb32bc15e4d82bd5d315970af5ec2f6bf8bf83face658126278c29772d215a988fe658bf95eafaea0b3354618c7024c6f5fc3049f29e2ba16a4c57f2bcc50c318e32c32c619823f85686f089182a78598ad0ad5f499186699d211e1fc4f98f15e11e33e57857b1e32e1d6aeafe0af3054f31418a5787f5ecf303acf33146184c49b0a798a7998e15e26cd514f0ad962748c334c5f4378870b127d9729e23ceb2ee1ea448618ed16a9899612621c6381fd8f2be4f863c9f34c0feaf9862fa2b669a9e2be2846295e60aae0cf1822b633d890af18a305a157434219e30c60aeeaeb1a15a10236c4dabac28578d35f411634d7d0c6b422046d8deafa57ad213a11e4f8a10bc98e4d8c796614211e4a89d13612a2ba4094f2bc2bcb3314eb1851676f45f59931a15a59d890b16041666a84695e15e5a86d86a9664e84a96213a2be53d8d0d329ede95ab486f4ad2d2bc8bb8ccad2345753d525))
(k 9 18 0x2ba24abb8929b638c35420427ccb17a758a19c6978928186acaea34d570cb59c34d470ac94f32ca395e2ba15d32c76aea1da4745a8c35d45799617a17a619d218a2844784aaf219617a5a8ed197574873055715718697860a9e17f55ca0aee2f69b8c499f574ba97351c51d7f31e14251c7aaee152314cb1970ae8b55dcc7a6e578a3ade181196b4a5e2d25754f1771775f43b5752f217d50c628cc8c12ea54ad2152304334c098a15269abaaba4a7585a54f2b25bc2fa3f8a30439965e4688c35a434c574c795ea7aee0c5050a3a54aba3b468812a8e95d15d314af0c51353049f53c21c549860be65ca794618a2bc619a6ab88e8608cb14514326ac78a29352e2ab95d30257a9e2ae69ace0c505798a4a8ae94215e658b10c0aba549d6a383128e952152458ba98a9b9e667830ce90cb4942f4be92514f14f21ccb55c2eaaf85257d53c2a4628a793617d53c5a9d21a63049955c5e4ba97f29e658658478a930c4da5e2ea60435e27c575976054709f61c6bc23d575dc2d25d5575bc2f6a3afe0a15dc628aeb12093314c48aba6a5a97b4dc312b497b4bc18ab485086295eaea9e929d60c13ac618af0d119e2ae9ba3a05799a0cf3355d5dcac86f57d060d2318257abaa78baa626280fe568c515d5254f0eb18911d5a54f32c2bd5734c514062b12ae95e27c0fa4f94aa78a79d630d353cc0c4a46a79d232c5744985795d53c549e61a615d1676242f57d34c34cc548ca98574c52f679aae15e0992bc1fc32caf31455c9f65c15e35e4faae13eba96f34d4744cc7)))))
(br 171
(br 117
(br 146
(k 9 16 0x34cef0699de548778429525f8e708305098232ccf0ef24634cc391e1b610a32c6999e53811a9199e5dcaf0af0cf2d4609cea18738204cf1dea1a9e08d16ae08e098a1790cf50d7118714330431d23704704bf69439c628629de16a678628b52bc1425485798a6384f85494209f234ef18a142639821da3345a8c52fd9951c39c779932466086098ea38a389d9de2fc9d51cb897d2e6739b31c65cd7724657809331ca951c77b0e1de18131d4734c6646cd790ef4ecb6aa60c13bc304c50ef61c3057b15e9b8be9772e2a7aba07397918262d990ad8c1664d8863b4218ec0abaa3830c39667aa65dc73b32a18c0ae2ba8675770ef66c73836c35677aa639d9d274c680fa2fca965431c5498a19ec09da17e3245a8cd84288d63452b42065a86674c114333a64861c60b825a8778cf62c48c39ccb07391e3bd9b0cf1ce1ce6396a62b3215233a11a4798218639cc56056d033ca518133a608c52340409ce62b3a4e85f8a38cf6fc1f44e98604eb2a629cebe82a5950a9604ed0c919d3045a9c11813156d5c4063ab6199315735ddd11af18219e5cc6198ac08cd862b3a604305c130eb68cc97d336604305a11815d58b57535061cb50ad90a2d4c13162fd990c10769522da2a412a73a8626cb5182cc8608b56c57d05f99213630eb696ac8833c7051d2d44e8a11875b45f4d0982c6832448860adacc860b42ae8b184f8e71351526796a34c74873877a7613a4d433c9516abe831ca11d2a38bd9355dcc16053d0be98a0254b515219a608cb33d77029c8519667aa62fa314609cea1832c548a515e778d30659de62830cef1a65f8548619de315070c516a73a761820cf18654afa13e1435f4b55dc23a9d8305775b4474b6b364bcc94f569)
(br 131
(k 8 12 0xa995f0c327c2d427c93132186588bd4d42a64f93617d1024d45f5752da0f61bc1bcc30ae9425f4a75ece731430431c234a918a6184e86191abc8514b12642a462aba09b5e4bd8c32f4d316d0f313e30227d535741b45284489f1f44e8bf18a61854c9f13b17a5f9da12a27630c8f0953142bc9b057a6a2be4d93e5a9920bd0d330c27c26cbf3b59d077aee17e798af93e1de57cb7aa651d7503bca130cc117b2a651c608778a389b3049f29ccd05d5955f45c55d1da1522645d4b117a3344eb3a2ba1523bd4517d2baa4860a7a0fa2646186088d3b59d2841bd5f3565bcc30af13edf86193216a2f4a707d13aca830d6f2f657c17a6086099ab69893b53105a8c32bc2bca70a90812bc6f17a26a638378c33bcc516d1cd1da33eae8608cd5b54715d33a3b466866adaa48a39895f4284608b5152a286bcaf1ce10eaf8bf0af3bd3b5e4cb)
(k 9 16 0x36c1962ee2c4d32be31547054ada7997e0f353c65c5dc58ada32e4f8b684caba29cd351cc70408b10b52a458c538be8439424e97a658d306596a29c2d4af0f353c2848f314152588ba97a2fc638d326427451cbd09f04693e508bf09f29ced19f14e4dd5d08d26410e638bd13e234b50c553cc139c3142fccb0af11a2fc17a5793613d32ca90af0e72fcc52d426c62a9e1922be5f93e17d624548ba98a63a5e02c4cb11e9a96d18a13e7482f4e926c2de7488f15e57d3708f14f18ab789894e6086084a9a629c0bd29c1f49f32ca916f15e62a8e63854c2bc9f1622f4548c696d2fab184f83e8b8aba5482c643aa65eaea08d2a4628b1624cb0b50b5087315890ceb7e152c491a2ea2ba53c5256d624b13cc5f4618618438835d4bd3a42f45a97a7694f5b42b24c58d5e45b58116d67430d7528417b564a15745649a99d14f0b129d6d16d2b2aeb2614e14e4f99a1865b4162a1b7e6257d304cf48c3cc09f3045f9a628a1deb693233429c5b57b31d8717b15e39c1e6bd98e2fc538a293e3321625385f4992a4b884e8d30a75d4bd32d790779450baaf256d4732c2f454cc92ec2f4cf1961b6579de28e2f4bf057ca39267798e13b0bf51cb134ce90c70cf26ee69821de0c1285475b55d17b0578a53a4ef039ccf5ec0e95ecef31ca117b2863cca70d32fc2e277877aba1b45491208314e678bf05e9d22844c85e946778738539423bc5f9521422a4c769c54c4f464a5e2a62bc2a4a15149f0bd09f0bd5648d2860c9274579de09358c1ce469821264e8c92a4cb30c32c32c3242fc5792f32d5f1c439c5f8c75b42da17332c51a62ba8478a10c789323ce70b693d32cbf0cb31d632a410a6384f4e709931ccb26c17e14e5e85f92a31d5f136608304cf0cf10e1ce479960c11526794e2bd432d51d)))
(br 99
(br 131
(k 9 15 0x2b2182664b3869b26b68b6b3a18d26ced19a6541aacc86a8d164c27c17126cd56fda5089891a625eaea2ea7681226a8a526c33abb848c9b09b33d6d5d4186ba9de668ce82f4af5641f45e56d136898ba86891e5e4f5077aea6685e9a6be85e87786a97526ccd0c31a6ac8bb9230c35ac858619a68985ad9509b5dcc083e8cd17aac85aada57abaa486a8b50d52eeac885ad62d4f32bc2bd630a31960cf29cd33d424ca98418d333c2bd0b26c30e34c47a162fe4989f44c2c4608b696931a1425e8305592daae9aa2b258ce90539aa1b45e9a60a157c5ac749365a9869e81429e98627a7a813eaf9862ea33448c4f99e4d8284af27a6346685e4cd5d50b04f8bd2bc15e4f99a62ab22ba24c0a730c6f10b24c5749f10b0bf54cb59366a8629a2335134dc23c6996713614a6882f66794e27c618d13d433c2bd991a2294ba8344991752f450986186698618a53055903058116a9e861aea2ea17a2d53d63419eb59875b4304ed4c53508f8bf24c19130d871827783b4a901f4d130d3527c30cd309a8d50bd8fa6885ecd526c3bccd30c658d35dc2de0d14d4af1de34cc35ac17915e54ada1d29a8579a60c34d4548d3694f30779861de1e6bd82d4c30c35ec6f6bc182bb8af0a32f661ae60d520c60936136b185eca716230cd333c0af5ccc38931af1bcd505087b5cccf08f196254d342d45)
(k 9 20 0xcb0e515e39c2e66aa1658d3d11d4bca780c5302a3aba1aaa28bd0d55b49ea2638234a704c48d35747057d24a3025a53d0f35b51d11d27a5b4f50f50a296326d0b1631de42d1d1c63d84d8ef13742ccd17d23a4dca78ef61ccc8779d234d5d0a33d49a874a7a26a6256d0b5494136478991de3d986ad8564a793518a5d4579e63bc1933bd450beaea5150b1930c3a16a29c61deb4a5e528b589eaba2f479826c0933549b2d50b1da21c5b48594aa28bb84f53756429c47a8a618698f30a530d4f0db0f334c27ab68c30952a427cd339c14e9b8ad937284284b388f4f50b1368e8c08aeab264ca796d073ada2a439cd7a161ce69a8a08f34c5e42d4a15b5470538ac8acaba5088f42c69816a73942b6a7a30251cb68a382d54739d7d315133041427389a8af2ea34cf519a58c15e738a32c638c69a9e061af6ba94f0ef1521864d9ce0ce5182c4e909f23ca79a636c14e698a93cd1d09b0c129e6d828cef29e418a79a68f8718539e62bc4d85384894223cc30b19454bc6989b21434c9b94605095e37851869ab25387989b94611e69ad62d4142379863224d9aa15e14227cc309f26cc142ccf0b53263cc53c29c4a9e66987385a9965485a936146142618af04db26698cb0b49a6a79753bc20c1364192657cc382e6ba97a1aa32c26c2a4cb5e47d04d9aa5394f36c36c5394f34c182c49da8f8304548548bd0e7304cb5b42d69e89f17a29c619a61495b5892f616a2daa992f26c5b4c544d3101f465a9e1493541f45e98953cdb2bc26a749862ea17ac696d16d0c32f45b4ed36d310d51c66681934dcd52fa3e84794907d4dcc319a8583e84f8af4c42bc3125789f16d295350af2ba628d353c1066299a79866847862ade312798c99813055d0798c15758d16d18a34c34cae8cfada65c9f51c2f4574d516d1aaa395e2ba3263556d0d331a5b58917d3154f44d23))
(br 105
(br 131
(k 8 17 0x17e8984a9131232f4a295e13a17d27a38992226274c106d2c4468a493119317b3224aa7a1763bc8d089aba369aa5387a8a98b12545e8c3ace17a26a549365ea465ed930cb17eb3ada2daca830e5e9eabe864817a98b1a12a2a65ea7ab597d5642f415e5eab204daa6c6a62bc851c5fa26ae815e588bf2ba4a8b595d30426c254b117e2bca95149908d162668274a717e13a574c511a2ea1c42649195f01c48d1229199e4d8be98a27a2ce9a97e1460df8cd234cf26c41af65e833aa291a6342622f98d2b24e8bd97a19d564c0aba0f52644489d18abe85648d1362443249d0c92c4cd3bcc30c919a1521ea9a98692828cbd06d13513226a5391a28c28cbd30c89848c28d352f4af07395e0bd39d1351c17aa399a0bd3d44691308d30c1466199aa4857846986122234cd514d1)
(k 9 14 0x22427cc113219615d304ad98b27d7704c93e29cd505398258a2617927cb384f98a18aa785e91e29e1ea658bb08f30c890538344a923c29d4f12514723ca793e8e9a258a8a63c7f21c28e4f91e27d472d24f4a708f30c2c453a9e899820cb2f45d932af8608609da4f8474c118a538c30a753d3139c0d1494e714f5dc30c538448e751ca7a6248caf11d07495e13618a334af3cd4f1da30c13e798608b15f466898a46538e30254be8c553c5395e3d46683b85911e0b11dce90bea6a629868581ea4f85886093ea79ce2a46da4a678604c107a99e04698660ada112574cd68433467b261ea18615e7a98b50c1824e86195e186548b14ec50d4f5a42547497d16d23c30c548b10d528eae84797b29ca799e32661c2764e89930c2f54f19a29d31474ef04eb1a30e29d6d17a1827684f8be99e0933043b4cf17d2fc234648c10da538b13cd450bf15214564cc117a6d8a2844833d4529c27cc6a9e1aa3cc91aba4686043555948c9893a1325e95e17a29e6084c49929e36c9b0a2982688988c12fc2f4ae99e0f313e26cc129c29e2f65399e344af4740a72ec578ba97a53cd51467a827c6795e0a39126a88f19612651c9190a09f3bcc108936ca70224bf1824f8a73b410b224cb09f3cc28a4f8a7304d13351f))
(br 87
(br 131
(k 9 17 0x1792ba858b10858fa61861861aee27c2649daba0524a1986ba8a1982bb93b0a763ca3842cc327c4ed25334ef0a49453cc63c3a65ecc316f32d7728e24c4f9de18629c6289b17e5e84986299d31a2869e9e62ec9535413e2da59c1c4b6a762ee2657d30c276b49763e82d62da9d922276b498607d30c9d9765e8618a533408f2f428adf8fa14a315770c54ecc30a5334a306186197a9d9472fc13e07f28c991f46699668864c2d4186d788d5ecf32c627a28a858748a72054512a799470f316a10b27c3456b30cc9a6ae186589f14e4949b0890d11865aa86418b185148d16a28a0fa6898650c26d636bc1aa7987991a1e69e8b6885a7ab18689460a1514689862165646a854986aeb8609ab866197a37829c5a9e613e1ec41aee24c5ac5ad892ee658564b190617b20d490b514ea28a488d28a6584199a8584389f1a22f43444f90661ae62f25646746755d31a32a564f54d4c09630c9860b7eac85eccface2fa629862f65f466a92b686686188d4d5310a351c34461a862da2f42ea3e8bd56431a7a91a186a184685e986989475bd2317109f03ea1623426cd548c2f4c35642f49e95d186c08ac99a2d6b1a6e6785d41bcbdaba494c51622fc18aae98216d31424c812d426c5d97a0b526c6289e89909f2f61e637947126ae925254778366379362ba5d97a6a82fa778bda6a2d4c507d17b314a930c30c5b442d7d091132618fa17b30cbd344e7)
(br 145
(k 7 13 0x9f344cb1431951aa5398716d0872f466866afaa78a496d29eae85655d2fa19aca9a26d82b8468cd2ba1aaac84684fada1826cd5d53cf30acb3a26c7d13e0d517c8d07d284cb16d1795643554f50c2daa790a0ae4d4a31433050b33c1aaaf8c68c68c9aba53c6099e0c1574cd42d3715d08d08d32c6bd6b08d1e653dab0b6a9ec9898af6196a182c47d0b12152533ce3)
(k 9 17 0x25e36c1aa5e8b51861aa2f46fcbe93b1f4d109d9aa6286da4a7384ed772be1962ee92a8618a354e70cb51c4949f09f53cef0618334b493d4bccb42c47cdb0c30c914336c4f8509866588e8618a199abba4a19227c518648e530ce90b4992177494cd64cef0c91c65a410ab499a798618618929a23cd6939c890634748d110a16942ccd4bc928bf38c50c51a3e08d30c2ee9d8688e31b69a861ad29286d89a9864c8bb9467788f9e65284f41364a943474b69aa3341ca8587993e6583349ea5e28e65a262e62b25745f8aea9e898f315928a5b44f879a9e8f9b62da42c5f45755930210a2d56d0f35dd3d16d226564bd0c30ce9456bcae8c21aa3025e88516a9e8a18d15dcb4a3a23416a4698a7386d861d4314329c50d4f42c2ece713e1464dc4ec8329e39d9314716b13eac868a8ab98564b693557c14a6685149a88e4689aa7abb8e709b99a2349f30cef3040a7354a78b539c65829c71a5e17a3042f4539aa2be5a8c539d130d50274bf3ccaf8bc860ad6b994f36d1f053d4336c658c698628e30ca31c677a622d62f62d416a468254671f4539060812d436c5494f1f45b095106106a18a90b68e84748311d28c5f49b10223a3b846952379e657c9b8564bd04f9067986892649420c619762ba34492936738196be9a28e94531a5b4bea9e1965a82f48e85e868a3a418749af4f5c30b529e29e74afab185a94f1aa30429e418a750cae94214320ccd04f9360c15ecc89a21aa5ab7e5ac8307708620ccb060906106bd94eb98548a51221060833a45f2343a460afa1d220c6593e1826686094261826d73286c985ec830831423782954529e284214b508533481053a8a548418b50e753c20cc327cf314f14e29eb183e8be85f1423789ead228a5399370c2b25ad9314e3353728d0b14f07d07d0a76741f579177284830e73a5d708303e9ce748cb6bc2ba564e94dc10253c85494196428ae9d24955f38ccf)))
(br 93
(k 9 15 0x1dc68a7a2f2a1937474175344d53d42d4a509b3340ce5e88f08f2842f459c8f136354508ee6199e23a3d46689b0d12862624c9b629c294bf0a70a7334cb47c2fd130bb85d4a72a52f38c3d4244354f52244ed5b0f533c98867833d4305f8812d56313a658c99632866aa3a09513e1964c8a72ba8e98217a2a44d92530ce70a2a3a2a64d8cd1ca2744c4688294995e461a8631217aba8e31969784dc514d114e0cd61cc34bca30a10cf26c5285897717723a5295b30c4744c8a564c2b64e8e54ec5ad313a44ec4eca509d8d25b40ce67942618468a194e286136509866698219a19aba83349d1355d5770588a995f5b4bba861773349d09d0b11ed3b14361d6913b16d0c94ec6d99a6081866093b5b4ba8a189d1824bd69295253bc21c17548d770792eaaf8fe47c24cbf04990b44c142226bba9221c4d876a629193e14e0430afa764d9aa3a44dc2655f3443347723c4d45f4508509d23355f17b2b22be5b42848d524988b3a6a918919372be8593e6182d4929ea1da3c8989822ee2fccd04f9da28a609360a527c27c28454a46345990919362465098217b2f4830c14dcc30a19ea1ea4389b1435140f548cafafa2462f5670bd1525098626e0c35256d2be136a190b33575091ada0bf5b461a7a42c5f4928cd57c57c688ed0831425aa8635e3445fa8a0a157cc48cd4dd6333c0bbafa27c5f55f30cd109b2ee1060faba8419822b29b98667868a7632650c20c5256b16b4dc4dc9f0bab0e0ee60aee14926c52abe6199a778314778cf50c4d84387697e13667ac60a12d426cb1a8a262439261de0531125489b33cc339d07)
(k 9 16 0x3046684390b32c48c26c659b63cc2d2859c6538474254989aa19a29427cc126262847498b125486a91f5b4f326a5f8418548a1136b98b697e1063043042853117b4740beba82f9825286299a79a3e4dc0a14c4f31ea1e6668c348c5f44d8a106706770c14a5a8d10f507d75c29ebe94a3346758c83052a92918525230bd284c303794570c9194e0a153c1e4f50791828e88eb2618266a6e8580a79ea3350b20dd717e7199e13728a23a5b55b30cb498b08e97e30d772621860c356c989aa0a7a626d97a31424a669312fc4c4619964e82fcba8c333c5ace98de6193716b5cc1866ab0e25e4dab611d4f44bcc35a45ac5f98715330d310c3986a78ce0b6a4aa3866a9e1a22e666a8a4c45f411c50b0e66c565372e66198214a53c28ac393700fa37afaa7b866185dca71862f2a799a14e989ca77822652963276244d109f1de6686689f11e2fc42cbb9de0bd5f454c30ebea1630e42dbf2ee3396305eade27cc1344c31131862624d8c504389b304ba97a13e27430cef3345dc6091f3443456332c6247487aa4a1d26246697d24ab18619631e418aac96d1ea18652850a621a25b5450c32ee26ced0619de17ab68c521666aea0bd11a6696d2c619aac8870a117a5cc9193730c1a2a2861a6a5285a8ed173246618cd4c4c133d07))))))
(br 131
(br 105
(k 8 15 0x14e5acb10604992c42bd6b4f41ce60aba0af574d12542cc4c86189919633a8f8af2c4262658b31a230c4d91f3048d0a719d2cc1877a4bdad62b2c692a11a09364c6d2d65256d0bd98729c524c30f52e22e25b5495ad3d0539222bc2bc99073936524234af2555d3541ce24c911531491522057917926406f59cad95626449a821563bc47ad67a822c61d1f2fabc99311e4cab6126a9847ce758c23c77ad64d8a38bc96b11a0de51d413cc264e72bc126579a20bbab65641d5530f55acef06d2925f8292b5aee2fab195e06391e24d9f17eb38548aca921595dc448bb8de578225495ad6f30cad0a390e11a558408c11aa13633c871e614e5587995a45811e3488d2acd10a70b5922a487a9120893d4ad30c23e45845a8e204619621a21a22b4c32bccd)
(br 117
(k 7 13 0x49a6a5a877962054af2574c11635d4b188b18e7f8bda5e11ab789a95e5a8a08b50995e45e44c8fa5899616d1da6597e0ba9631162bcb796211a5bcc104591a2ea5496a658578ef3a4c3030caeb3ac382a6bc942142b884daba608a1ac61025c413e77a920a12944f8c35ec2041da5e5535256d5d4cd)
(br 99
(k 9 15 0x978ed1862e6679522ee4bcb5973045ae667a1619d1d21561e6cdafe4bcaf06191626a2a4af09795ee7ace33a35e2d6578cb59c9791f3040c319ea4b5e4bc5e46747aad63b5675d467c22cbb88f98255ab635e2926190b58c3562faceace5fc1dab3aea2fa3b52f17d10b5d4bf885b4eb1ae6bd83cc5189366c5acbb88face304831af0b6acecd8cdaee5784d45ad810cf3d485ace15ebf8b38f53022ce508baa92bb8bfab655841ac61fe4bcbb8b395e1672eeae86895a3b4c116725e5ad75067a165b5635cd930579e62e6344ff2a63265cc6099e15a2f6284cf0cf5b447ced2a42ee578ab0f62945896628cff17733c66cbb83e95e15eb58f530c52430caf3cc16a618f554d350c10f52b25acd50c366c658558bf3343540a533c8b30c12abeac6b9a160ab30c28cb985597330ce59fe15630d6b175182292c9aee2eea99deb7854c30c459627787f1360e21534d4b68ef24cce80e2b58ad13ea48b5ae62e6b39632bc59c335753d41fe55a3e688b58b597323e0de57a161de63442d5d2da4985ac9792627c9b3541863e85aaba2a60af5ad7b2c64d85097712657430c57ad654cef3a587)
(br 93
(k 8 15 0x83186678679aa1421866791f196608618a199ed58778ff13e2ac25e418ab33c5ac5dcd7a9261aea05256b2babb85accf63c978344c3059ad667ace418ba81f4e9182678469aa334ab2bc182618b396650ce70cf1860b15247a8689ab3fc8b10b1de50cb6aea0cd2daba8a188b3446a8338978ee6195619e30cc10ab1aa17950c64cb68c9a6a50c68906678234ac9562943bc548d15ac11ae1a6a6195e16644cbf10b0af2cc89996b784ed930a90e764c68b1e0a939c4dafe17e1ce67b4e0a92fd6b0af1ce459410e75745a99e1aa5f8679861162fccd08132d0b12f0f5196106508a908326c26ce733c7f85accf08b39c2a4c32ba344af5ec1425246184a9aa19e6886891e1a2579060ed33ce750d630b69fe07aab65acef0ee2bc4d98615608d2c64c89a9262265589f3fc68cbb84d4af1262359d07d132234f5276619a23a47384988584993650ce735587)
(k 9 15 0xc1010e4591a10e9a9da6582e67797b216669863a40f52925a9b122c22d9d1d217d1f46696d5d430c11a3fc439422948b0cb2a44a98267833c61aea04c8ce5d4c317533cf523e0c322ccb11f304d10979a232c2d42a428468aeae18e905f57519654ae61732a663c8b0a534426c95304cf0858cd14a67867c5099e4d97eb18bc8bb93d5244699e13d524d55ac2b4b49a21dd5d5490f3204558d130eb599a2d633c66cc39aa2d6688b5af2b686a8cb17933c4f45685dd3d33c66ad62ee61850cad3455905486aad6678cd0cf0cf4d4c30991961965683598633c32ccd3456706596a0cead6678e73041497145dc4c8bbad6ce8fa688678b5b3a6686746757717f30ea4ad61663cd473555d0468c38e742c4a9aa1d232a9798f2d6509160cd2049b2ba2d6504ae92a6785ac4099e42ccb0c108d32ca91430a933c65c67ada68ac60c698618717e61aee2c4cd0cb07d17332cab14a1352ee2647d19a0de5dcad0a4a6ab59866886182d50b15d5ed6b061a16ac8469962d610e619de1dea39aa0a0946c996b2861632eabe98d065a82b68cd0f35757306308d28c79854846973634618b115d4d4a195616214a2c50b1e6173575350d150c5ad7b20c50cbd8ae96342c798bdad651c5ac6a8b12822c685b1e37b860c350c5ed6b16716b2342eeceaba9a8ce9751824f4a91592c61496748d0b33350b6bccf5bcaf)))))
(br 117
(k 6 10 0x5dc5b54709b39d6329e19e32461b2e2a677a5e2f63bc6598228e2da51c6998e4bc2eaa394f39cf31632ee2f273873b0e2eeaca860c31fe5dc9790e0ef3fc9798e135095574b11423045aa8e53ce9)
(br 105
(k 8 12 0x5ac7998e19e5781aa2c56b0e91932cc2cd75175304c744c67a8e2ce182cf8d50a388b132182a7b26748a79e619ea19ce0b11aa63d6b2ea29ea19de1aa26232cad0d52bc29c29cd5334334c111d0c10679162649b0ad2bd933a419b5a5870f5136738cf04d9ce33d7750c14e3256728e0992b464aee33c19c578b12ee678bb993304a719f39c182ad853912c39360e756cbb8b3aea14f2bd934c43043057714f29c578cf47417e6889b11e0ee51cad19e2bccd3cd1f)
(br 99
(k 8 14 0x1130c158ccb17f3a4658ba9fe33d1f2d61cea7858ce74bc2b6a78608c35ac658a7a5e16673a261ce1ce2bc67ace51c8e91f28e38d750598c15d4e732c3fc60ad60d13047983b4c139c39ccf4bca95ec64c1cec39522e62bc9913123e39c1fe51ca93cd750b79673cd9d0b30cb29234450432cb323e54aea568a38c39feb587f8ce873b2679854aea47cc106da3e6aada1424c42ac2849309328c61ab61562c4b79962625797351cb798714764c2bd773541a2ba98230e64c61d4f2e654d2f0ce996b59de0cf32456c56d5d2c42ba7f9312d44c439cb31d25b5751753053516f16716347cb79960c300dec3946b5aee779670b51328f9aa2f61130d530d8719e29432cc159c294678c398214a30d695cc186b3ade09b304568bc88f2ea354569ea2e2508b9866af28f860996b1a5e0cb04789f64ce759cc396f3cd0b)
(k 9 16 0x17733c7f88f87994e26a5b42d265b2e7f8978ff33c1824386a94e778354ef51d6f0c796b3546094706697e36c77a3e4bc3346d9fec38366678d547c718a78ae8d519e798e35dc1ca1432cc529a21d232ccf59cff1de16717f25e3b9773251f3cc7f8ef61c25e0ad30cd13fc47cf31c62ee2ee8f80833556b53d0b1671675ccff33c30c216988c1354ef29c1d235451860cab2e6659de3cc08d16d5ccf347ccf1c6a38143284c11666a8166b394f50c979a214330459cb330c50c978c98b8a86a799e73861c5a432cc159cff29e0c790b305430499829793139c32cb99790d13fc73aee19719763c50d773fc354749ce1ce59d2f33c2babb8304ab08732cff47d630f30c11aa19b0f364d3509f2a4a19b64bcbba3e1e62344bc65d6b1e6549350559b630d431d27f82a4f333c326558a319650c619de1aa33c2c6978ee85ade578c98a70e750c5d4a196b5dc3048f87399633d670749ce5acff07face2ce5dcb494e2ce73a5e16736c67825e53af64d4ff06094e77ade19e3fc59c7fa3e0cb59c2fe6a8bcaea50d1f06095250c4da5e73ac628618250cef0ef1ce2fe6a94347c26a749fe08face7f8e71de42d2f61cbb))))))))))
(br 117
(br 156
(br 131
(br 102
(k 9 16 0x538b331e16e3cc6197e4fc36c5b8c32ae47861854816e9bb1e478b2a5e2ca2dcbaa7ed997d2ba6281e6d39771fc2b65a8ed4bc2e6ad95727c4dc4f9fe27653855c9f14e314c313717356c27d592ba5b84fc7f14e30cd35ec2b25a4c31530b78c354cc11531862d5ab0db34d790234c35e41360fed58469822a57954c9f86186188d665593b46bcce84bcbd2a633217ae6b3a33a35ee695233254cc53b430cc086ac5e8c758cb7aa6bcaea0c313e2dcad96a04097a2dc8b08b27c56c5096a18253af2b2855ced0c530d7d1571531a617d734bd043aa62ccb1a225958b3520db16e30c4889f724768c58dd18a60ae633e2c6356abbbe14227c5488d3046285c84f9022a4ed5e4bc97e32c3e8b30c726e306cf95211650854d3711a306cf94e11a5b8608538a967c5098634c34ca9936ceabaaf85b85e84f8ce2beba93f0db34ca70a91422b22ea5bd532765e85196e27d250d313b5cc8b15b0bd54c55c9f4cc0a25088d1622be2b632cff16e45808a2243e942ce8508bd62c285795d422427c439422e6538ab89b942479821ea2f4d330cef17d2b258cb285a8bba6629cd31632a6e182a5772ae34c32ab2adeb486982f5613b5af053b1e31e594c1853aa6b793f1830c15dc9f93eb985b85e94e1b614e5e8b70bb94e4f87f96abc8d69532ea2f25d49f2ee5f4ed09f0c5176508ba94e2a427c19ca72f4c357d43)
(br 110
(k 9 16 0xaf052abe10eb789a95e458508c561457c4f9b614a638538a10379425b8af1a616e2bcc525411653822d6f2dc5d86197f1fe6384d55728a28611a62ab25785b9532e61732dd5b2865a49f4cc04aabe5d94a32c254b718e2b2629da2ae6f455d6317d4f450d8d0bb2c62fd45050936c595ece98d18922c625851425f46917d19f4d431c659fe1af58cb71f55d14505793f1f4c58c5574990c584593f1f432c4ec7d3155d1ea6042f6aea8a5385096916954c2d2a9b1a2a6c285dd452aebe8a2aba998ce8c28c2ade58dbd31a2b652945504a909f17d50c4cca103c9525387395e13e22c3e8579d20fa4c83e9812fa548458af50c26c5d89f14e5097a0bd504b10bd0a713ec584fa8608b57ca19422ba50c584ae96f4d4af30c2bc4585895f3a4bf05f47d2f44a89906194157c549426382bc50aba5842ba498db59455c6acdeababe8768d297d4cc5f4cc985575590acaca4d4998ed1ab5f5813146d0af96f4d4234a104a9425b9430730469d23522649b1892a4264c515f2846917316e2de9a97b09509313e45824c8b234e915f2844d45b95f0bb2debd8a130c2e6359850df8d65bc49b164c85b88d14262ab22ee2eeb9850ade2dec58578a12decba8aae86a45ec62ab25145bcaf942ae94329c6a42e6cf96f0cea6acc8a1b1a5f5590d2a6a2865eac22e65ec234c557462cbea8a1572a462b027682bac59852e65f5351a61d25b82a4e711a24c574b7314152a294228a0955dcbeab25a5434ccc1)
(br 109
(k 9 13 0x6182be4a986608a70549860c549428c748b795f304c35f46d0af84caca54cc4857ca130cc104f8a12be30cc12e41b431c6094218b09b6a5652a639cac9321321a44ec6d1725485b834c9327639c990da30c5392262aba15f1fc28d3f0c513650d630810b18fe5089931c26cb18b333eba82998a50cc583fac6a082fd6330c910b285350450c611866983f95b286b19570bf5bc58d5f16356c4316315460c57d41183574315632869f8c08b78d22c66055b34ca91791422cc24c2847790e31cc30a99de2cc50a4a6097a2c62ea48848a7e08f57c1362dd8b2445985d867d5f1fd432e42be244bd29414acc8951754d42e69f9631530e70f5750ca1536649a8f24884d47928c14a3c847853afe4897d1463698a1ce106b18b18b60b1aa62197e1752fab185fb161535d58157c654c68cab126053f14318157c618295792fa35eba9722f22be39d752fa628f25482dc1a43a952294bf0a913ea184c9530b918154c9314639cc515f2de54cb315f17d55c0daafa222f49b304ed)
(br 105
(k 8 17 0x498e70931732c657c579ce628c30952dc04da6a204a72ba2cc910791ceacb3a628b917908b574598953042dc8896a0c1514ae9520f212a514b50b52cc24ce90749162cc4a847926608ab9452be28a608af96e2be499521d258b1a4685b8c31cebe839c5b96a30c16a499d21262225a895304304618b52a430cb14f458c314cdaae0b19432b29995ec789316e16e16e598548b530c4d85b8be98a49abe15721c638ef0ab90e5f818a489de498b18fe17e254598c30b35656f54cbd)
(k 9 17 0xaf67cac91613f5644099926a488ac982169135332abafa1222f254b7a3e8ab8da06908a29c57ae65ec8d2c6488468b52641f4053134b714e0b19162695e0a715ece82996e13f2dd5b1f49120427ece8692cc56c56c7d0d09691f59d2a42042057f07d0509162bc697241a49115256c6d04889922c24c6d057916468a93055d0c303890e5f8ae84cafa5385f91e14e498c089905f9865484994e45854c8b26c0c630c499521224d8da2ea2eeae93f09f922ac83055d584b30b515215d23c9f9660fe4d8bf17d17d55cb08cdaba5390276829c7f1161162ea4d4beb025f853a7e2c60de4595e0674bc3f8ba97e2fe186bd9832e650caf0ed2ba9f8734998ed5d4c285797f2b63064d95f09b3b55d58c910bc97554c4d55f1751422bc5d49b58c17534ad99bd205652ba13628448ab22ae5657d1b4bd0b90b11b415724d35048aba5b96a0da2d4254b728416eae98a0912e4508b117d0932fab9849aca126ab8574b713e24c55d352bcb51f43021263e8c09423024d861ab23685b8ac92a2be4189306926cc12f4c705f5631163e8bc91a0c096f54c8b125062b7a37ac097522d5b181276ab845aba15b67c6296f2ea2a85043eaea18534adeaf24f455d7d16f07d57d5d06f1533423f95d2fa62ac65e85e4ed0508715e4bd0ed1026285e8c29ad2fa574204ed5e43522a9422ba3b4c558c1ea768b32ae26a2dd6f063966af8be85caba6286294217d17a9782d9fe0bd5e45f1f48b2d418a5a95d2bc1722f22a6c29524682045ecaf9352ae5c899081295793b42a49a8ba8baa6a1535d4be902768614598816748d3143b53d1e40b54d4ed0ed5743525149f0266acb0a2ee2f6ababa4f85755f2f6459422f657c614b907f1ccb30528a9b0abc8a28889422cd5d2a48d073aba1594d44d57516f574ed073ababe98a0a91fc1a48711a10e2b27787f037ab67f82957957c55caf93609f54c9795f0d2639422ccbd304cb)))))
(br 155
(br 119
(k 7 10 0xba89317a6784fc5797a6d84fcbd0db2bce919b31e3fcbb86daa617728c28d731862ae2f55333cc109b0cf1464885e8b996e33a519121466082dd8f2ee5745d5532a417533d530c130c7f8c797536ca13345bcbb87dabece8c118ab28c119a428c5ae62845ccbd5745740ce5fb5619767ca30a164c175265812f55303694215e15eae98224a668669ea2ba24ab9830463a4ab78b996f30cbd56523)
(br 175
(k 9 16 0x2d4c71732665785e86794a11a509860db0af30d7f18e598618ae91a5f81eccf18907b624cf604618b998e29c9317d17d604a10c718130c598a71790f66797a14f1ab4cc7b2bcc10db19e1792ba67899b02608c09891ce638a755c2cc36cbf0c30db2e4598bf39c39c3394e31c2fc36c6285c97e7386094e1755ccc71ec58c6acce9731ecaf0b99862f415e6e97e0fe2fcc50ac8935ccc75fc1b6ae82e5632b2beaae4c8638cf18619a0cf31466b02498c08db2c66ccaf0db19e58d571570cf2e42c66797e126638509860a15646ccb1afa604c539c8f14f2ee1ce598d4af62bac589315d2b25f4c0b6631e18e7395768c56c578e730c18d5dcba972744669b31776a439d591772b2618ac8c324cc0ae65b85e46e8574dd6745097e2ec10e29cbd30c2842f4dd0ae9ba6195e1166282bc5eb762f2ab8a1157314c70ff0bd15e284670bf0bf284618a717a31c1ac508c52bc7b159302ab9820a12fc55ccf0a131ce91592ba18ebe8678cd2aeb28234ae99e2fc4f4b916a30c33cc518131c669423d4304728c72bc8f18b06ad7f5748d1f25e45741f630d8b2ee5659d2bc31a18abbaba30cbcae602547d2d44f4c16a4314910912841f44897a3165c8cd594c089f8c33d45e4ac95d16558d572dd23)
(br 98
(k 9 15 0xa78508c13744bc4bd8f334102669ea2f4b70db048b12b1848c48d3f116d28d2982334694a155c2444fca92f4bf15916e30c9795e0de21c5cc1132a6cd91e1f88736c6245894117d594a99e62825b8b78c497d2ca5bd5717a17ea98af48c53d2f05b9422bd7731c5645c85c982244197665812b23686091a11a15d234ac982ce8ce995302102bc97d17d5eccd18f2a62a6c08618b1aa6ac83e57d31254c54d5955d0d0aca260c6518c48beaae2caaca462ae5643055d6cc1bc304832e61f2518748a330d7725e578b985f45cdb3594a09e628222619ab9acac78b296318b32a5fd570c15ccc0886aeaa98a7a5e4983c8ed165334f505b11a29458c458c72843a4979021465886255d29e5042a6ae9411865189183e96e54c28c714943d9220b19221543e93f28ca92f4cf16314f132be84caba1325f57515e3666741f46cc6d12f2d57d23c5d4b18790910fa574af16a5b8378aca7e27eba8ac97e1a52ba548ba845aba5f49102ed5d245591fc5f4ac9752ee09fb66488d9ab20c6bbaba53c26c59ab65b8ca8cbab253ca98498bb9531fcce85dd3f6cd5d067b324fcbaab679822d793022b654d750b70c35d458c8b1852d5590ba9425fcc98618b72bc56d6317922d5d1b31ab5745e5570c28d5afed9ac6be91e868ae84345657d2cacc8d98bb9894fd5d17a48856c638869662045f4acaba4883397aba8ad8b28baab633d5931e332caae60adb2a9faf654c9117d53c8b0ae8bd102102478b70b763c912bc15b6040ce3d8cb9162bd59284366ac8ae9e64082847b0b319c1a4af24422c574be9422a656575049afe578beb02478da1025f43b46d11a2b62e6ac8cb847ab6bb8aca9e54d0d1e5250c095933c2a6285590a92e436cac82286916236922ae84c9ba3b430aac9651595748d304e7)
(br 91
(k 9 15 0xb19a70c33fcbe8aba46246b297525e29e1864fc30d4f39cba8335755945d4f55dc342b095b2ca5d58f0bb97f1feae94f2aec58505610c32460e36bc67b66ae8b28718cf1ced992f55c5dd4f14f63caf12517d53c18e458b2a7e58c608b510d5d55b03051332abc8c5854af237a86afa32a5e56555c2842bca91622d45c8678c712236cc10c71b65eabac485785795738c25e6fce72fe1ea3a460839d5d3949988695ebb8f324663863cbd0a7a7e2eeacb1631659497aaebb93f29e5cc5dd592c657411a91aaed089f9631732eeac95b5d4574ac95715d2b255d2329e29e978719635dcaf33c62c63d571952b2594c78d3aba4fd730a11254f4768919332f56316331ead9b607d57427eaeaca2ae58c3957731eac85dd5d2faa795b15d1f6b09bad282662cc619135dc498b79e62de9198e24615e618bd38c2e630d591575bc3523e860ab2ae8aeac656c44d653742faca8c798925ebc8bcb1656c495752ca58c62458c89aca2ca2bd775742aeaea9e1e61823953d0aea7a3957721a3b4284bd1130a35dc2f5232355933d97)
(k 9 13 0x123186578cd0598b095d29ccd1ba7f8264dd39c3d42145e8b298f2bce90b11633a42c4af10a2ba594c119a508434850af18f434c1060a464597233a33a9194e678214b91b631c2fc28ccf1734fc53cab95e14634e6d8e758c36ca98cf25e6397a1575e4498ed2b62ae17d55ced15729c7d8bca9e678b28bcaae31d5d3042f42fc5fcc726415eae90a2fa2aeae965304dd15d0ae97948c2ca91982050a9e60aee678c70769723742262ccdd2f4679ce1ce29e67a5e19e7faf64d8738ff1821fe39d6329618e182678609ce4bd570dd07f97a2c63056517739d5d0af2c6a5836d631ce316b99da6ad251465e99e16310cc70dd17331e17aba99e4585f85c98133c64cc73055305e8c136c31ce315d3743045f4ed18b574cf55d8902e4574c11632f58933c374e70bd2fc4bcc488f18263ab615d181304dd0e730c21c618aba463cc3b44797d39cc71653666843b5772fa654604435751775755b0c5847b66b296352c15eca8caa4658c63d8b55c18212686af236618291aca24a5e8ce9953b46555d54ccf65ca9)))))
(br 115
(br 137
(k 8 13 0xc68658a71a60d9a1a56cb5315950d9ae6624bd8305af5dc6ed6905faee0c55fc2bdaf6cc5dd9f69458465d7f5f55d0d9aba18abea660e532c26cc717e2dc5f4c109f17e2bcbd04691e29cd31931422dc1b42e4b55f4574c13157905c8bd26c434b710d34c50834d7d05ba1a5f5692ba18f5a4af3142c45f8b93945093531c5e44795e3c8ae97d244c50b918a698488851ca1326997a3482fc6388f58c264479ca2ba23cd3063ac65bab604d5635f4b48d30dd5edaf05a9cabca8a11e11e5b8574b72f2508ac8244c711a18e36aba15d264579ba62982a78678b50b517a4d8ba9521ba2f4b70b18dd17aa798a2b61ba315635052f)
(br 134
(br 167
(k 8 13 0x57c5f57f0d35745758917d61437423c578b713f264c55dc0f262834cb524429c5789b16e5c8bd5a42d2cb8cf15f18a49ac61322fc618508b12b25a4c79e6578812bc29c79186578a724422cb123c2fa48932628588bf39431423cd304798a578852e42145e4ac9852fa4c97a348479630bd36c2f45c84798a6785e8b118a16a479a60c52640e52644293613669972172588b1942638ab8c1a7e34cb756c18e5c858c9914e62826c912f42be478c50d326c23ca70639364c96a0c72fa5e4791ca1865a8d32dced)
(br 159
(k 8 13 0x24c2dca72d42d42dd5b2cc2a44d98e1ca5881362f8b731cb909b1a60b334cb72f460cbf05a94e2a45c8f333c264af84d98e2ec5b8bd15d2a4dd0b308126c2cc8d12614316e60caf0b726c548f61412bc14c379221224d9022c446aba0de548ad89b2d4458b998919563c605832b2499e60791665b87129c5dcc285c8c185bb0a5fc915745fd751751a51a52445ccbab66b0858cb98b714e5fdb35759505d88b16eba8bab0a30aae8c28bf2d559264c5)
(br 171
(k 9 18 0x5387284598a29c638bc9a64785f5791a55755f0c081ac91152ca8caaf2628629721a65e8dd09331caf06596a2f2588c097a2e4152388c08da1e4c533c5f4564b50c517d0c55fc5796a5a5950654c55cd5d01726994e2dc24cc723c32e54b2a57423cbcac25ccc517a14e698cb89331caf062af218afb85e5950c5494aeb2e2ee2e4c097929ccf0cf18e3742bcd28caafa574c515d32a72afed98a61bd5f42bc15ebc9162e4728996542fc50c498d31b62fcaf0d32f5250a91ba0a9654de98a18a69aba348c084584886989b0bbb665798f5a5251735744c85fd5d2a42a44caf2628bc98121413237a62af2122ae8852c4564dd0ae95229ce56745e41265b8459962ec27c4d8a911e678bf6ac17b5642a5810b5152b997924d990990b72e42d49b14e2a4e5013629d59302af96a2f42f2548a7314d30a91361362a4cf0992fa3140895f4cf2a48f17f2ec2a44c97eb19da2f613e5757712532ac08b18b0b2ac78ca8cab1227c62af20c758d7f069926179624bf869b02c98bc85c8b16544d4629892d56323d5b)
(k 8 17 0xc31962ba196ad9520c756cb71752c65a5430b4a961caad863ac616a65857457559264574b115d2a4dd5dc1961229dba20912a4508e896a2ea5f4c55dc1dabe82a55d2f2e8ac60d313632c32c990479a6488a10bb8f96cc7d2d4102348ba9791e411e4c8812d457423d7516e4898a0bf932ae97d3741545e4b190a1412dcb19225eb5217d2ea2ddb527a382ae844afa1121964c8916a4c88538bf31e13259b1a768d1ab65a85a57d0ed36a5a84cb3a16a0b55fc679da1327daea16a11e48aba6281162bd8d2642dc5097f574629ba186132244ed2f5590bc8ed2b65488d1753946e86295b1f20f27696a1da1da629222f25e8a16042fa628bc8d28a908f2d57d27a2fa6255d58c284264fb02f97d16e299a53b46a55d0b510abcaea11e2dcd305baf2574af0ea826dab5f4c091e14e574851a50b55f432c2147f5749907d085204b73944f468c605795d55b2e55f))))
(k 9 15 0xbe85e4b49652a6c69ead995b09f8b3234b913f2ea7682c24297527cbc8b34d4ed16a2ae9e8bc9431663684d4b90a78ac977302ab93e264cb14f2845991a6082854f17916953c599a65d42f229e33ca114eab98207d2f2ab8b331e2b22e65ed5750caf01b6aba8657afe29e29ea19fe2e61f434cb32869f97a2fa2ba5f57908b06d332be8cf9972e6ae85cc912f4af0de86d5f4204ed17ac785f57331e6541423689106d305810af182bb99e2f25f46546557d5ccbf1690305a55ecbb989574584ed04986094e2ba57b762ba305a51bd63d7d53c0f2768de8f90da53d7d0c18b72bcbd1751832bd5d5fc2fe1b330640aeeae8b09da0af15d60c59922264bd4fcc502d579196c681b4ad8af2be5a8ca9429e85dcd30cb15d2a42fc8b13f2cc8d08d17436836afa0a127e2eeafaba11a1b4b54f4c10ce91a2b25a846962181234a90a18da2a57d09b18625e2ba549963e9ca10257427e57cabb022fab18af95b1f6675750b913f2cd5d2a427aac8564c71963ed751591593ed7d15f1a6b194f5f453cafaee35e54d7517556c8f1632be2faac98931aa1831c6d1ca17234c815e44f44f4b9574b50ae91a2ba699430b32dc34ca7035172549827685788d0c12643e85f55f08b1c357d5d1360b25b9420a131c574469827d80db665592841ca14226599564c150c30a2be369321591da4ccc10992bc8d0998da508ac93d2ca4284c84c91a1f450aba598468ab87db02368be8aa312ae85988b1f4b137511)))
(br 171
(br 151
(k 6 9 0x33c62ccd0e362c5f9975f4ed16353c5f4b28548ef17eeb8bea966187687197a182be833c9b17e2be5f4b7335790c50be98a26cc70dd2dc16e5a8c52fd13)
(br 119
(k 7 11 0x5ea7e22c1b65e95e04894626c5e463d8b2a4bd34c22c579422fa5745b836caf2f4509d227654c4ec8b08b63c19ebba7e0c79523488518b224d333462c9d89f2fa998bb36c316a999e14ebb8468678a72f45f4db19ac78d78bbae65b86798e6082f219e4aaba2f2be93d3045e43043eaba728d18bea9e2fabc82fd8b2f21f55d2f511)
(br 159
(k 8 14 0xf31b62b65cc719a618a36c798d32e656c48ce32c6c48768c58bb57462ce357c0389c65cc9f18124d5f1813225eccb97348c56ccb9e6638af8acb1a6245dd0d19a14e479a633a3352317e24676891888aeeb9b2a1910c59a6b4b1e36663d7f2e619d315774945dc5f8b497b34d4f1770afaeec5891afe2be62d73574cf0c58e363457c71a7a069a7a5a90d05dcd3434e510d31448c5f973335951770bb9732be8699d60427c6557758427cbbb1a18b695893b42d231ec697e32a62cd353c19abb8c687a99a2f5230cd1a69d86996917ec7a4a31636631ca796107197ec5aee32a246bbafe05cb6231d771a565573574b7)
(br 103
(br 145
(k 7 13 0x1652fa0e512a3e8d984598112ab297a0d36046049563408f1af32e5eb1ac0982bc8c08235815e59d0b998f694304c097f564bd18f5e59d18133ab28b49653026685a866b02c683661a6cbb0258dbf1975957d49458c30d7d18917d67457d79604ed1af17f674bd8b998aae8595b32f6095204748b999ac68469351cace8618e519abe862862afeae8bc86657d2ba152235796fc32ca198617950c6daa6196629893b595)
(br 134
(k 9 15 0x62cc7977304f30a798b63cbbac638ea98b1837ebe9793127984d5632f62f2c994363c26a50ca78c6286798aeaf6bb85e59f6cdd720c2fc2fda517717e54d6905f8a729e312bc906bebd632650ccc92a26c6647290608720cc10cb3b42fc494832f2b18b188338d771893662ba16abe9890b55dc2bd4f20c5f41bd895e42eec597e7984796313624c26cf31433667c97715eb18d99776542863396353c624d9af2418469773b426ab197ec78508cb16309321c8f15d2f24d8bc97ea9b5e2b216234e53cd99f2be85a9810852e58905f4a72c42f24688d2d476b0211aa784694e14e58b7e0c519aca83052529ec09f26258f06f041a9e2fc4796a3b410a799b315e53aee191654bb9632de1dac082e45e92a2ba60ad2a99a637e0b53e43cc57b7e1f2d9b2a0cb0ed26daf0c51a65f97f5dc6fc334ae97d5dd591811691cb5e595624126e889295d09b34c728c121c32a2fcd35e5535cc6345cd81366302a996317d0c59c634ca75dc3a25dcd99722a65dccd0beae6acaba19627c62d89163302a98718cb31a5742a4658a193634d7d1cb2dd773b55f)
(k 9 14 0x20ca18b28a70c127c549a658c64c34d792860bd26a9a9a535e46b261955e5431796cc5fd636fc5a4ce98d065d816cc6758b52c50c1b4c10bd1a6d9afab2852ca1b6617a17ac09a63221916f4bd58cf963c1723e45493558c0fa3a5352bc2fab18af14b64c6183b5a539e15ed98cb5ccc5041ac60b75f49e95e17d58cc798d0a5665b319a18ace8ed50c52c418c60dabe8cb50c52d93186316b9847ac618663982bb829d592f233273c8b0a194a16a628a10cbaf2548654cc916b9b5e142a58b997e0de52c2f5910e215d17a4aad25bc314c5ae66986757731a31ab98cead21cf18d52d8b5e4c154c5a4be869aba1425e84198b14e0a116522c5399a2f57915f35e2bec5aba1722f4548a130db30332b9b2a9e97903e9cabe95d2541655eccd17a4f55b0ae89b5e45f826cbc9162d4a115d29c6186695d23c5f46685babaa79821436fc50d8f14357c31e2faaf9952bac5869a865e58917930c62c664254e55f4bc8bcb1a575773b511)))
(k 6 9 0x608b7b1209b625792c65bd35266d2afa2fa628b497d6259b0d33121a64d427cbcafadf8bd869afacd9e61a627d770d330c0c35dcd30af3ccb7)))))
(br 99
(br 151
(k 6 9 0x2c6093136bd8ba98a5f4b518905eafa62a9e2c65b8bc8b19da2f2bfafec08baaf22f2be9da11e6048b57c1dea99861635e42855f53d11)
(br 159
(k 8 15 0x645112ca1955bcba8aeb065ed9d1692de5941f6acaf62ca60d636145945eab615d3cd7301bcb760d7f1230ac95f604615231a6f18ca94f0db13eac8c8abe15d6256344436c60c5996378d650cdab25fcd1b3634ca5aca53c5955b2c61522dd83111302af9262be3ccc19ead38d38d19731eccd8b19b61667f8b182c63daf6b297348c34c2eab98af2ca628598ad98ac49e6336bfb8e24616e48c27d7360c2ea4f98157c2b25bcb9a4627c24c599833fc0b52ba69ab279b3629e19556d812c62c6b98b984955b605751bb16658d5d6241ca19e608b14f44f4a907487d2d4b70afac63fcacaba13e574dd18a09b3a4bd595971950f30ef2dd5d19d594162b29d22cc3b45ccb0a4a53d8112511e48c38cb198308f48cb72fe18a7995e16a1ba4355d0d33b43b4b70578b75748f0f32cc5cccd29e8883359d1663142a4f33d577)
(k 9 21 0x11e2846698619e0af142ac979179186a5a46b78b78c31110fa4f4b116f334604285592f5530a115b5dcb70ae8ae99e6085b9722a42dca1132172498c319a18667c5b9592f55f1532eebf8334f330654c1ba19e8698218a26a3947d0d33061863a44ccc157c33c4f8c13cce51822c4528cf0d33cd771a52dd0d1830c157cbb8b7374af18d0a53742beac9420a1374b721433660caf9772bc668ed5e45f46d8af58c36e312cb97f57c678c196e3cc27cc18f318d57d9b060abe60d7915f58c05c9823955f5f45858315f56458cafaf2d395324c16e6e8cd1da65b020af0c11ed9b0c68b4afa60abe2be5b8b18c11cac19531965e82bdaf2f230a628d33d45dcb485b85ba1a2843943050d57c57d631832c67dafa1362dc34a5b872abe868609f630ab18614c11cae0aba2a666cc195f2fa17a17aaf89a9832be172be9773050d15f3b46f55d19abca22a785795917b26a15d2a5970fb2dd63035ebca6abb824d7f5ec5fcef52c2a4c096516e26c3bc5b8bd8bda96106b19965957756c246ac8ac94559432d5b14129616e32d5b6242bc514c10c32465baf617a15e6185e94b48cef0678e5564564b18b36041822f44b32c88a6ab784985ec5b926608bd8ef2f22dca109b39460c1363ed5d2b25a4564a1304335790ef1362dce54441ba2dd1114216e49ac60b758c26cc132d4f0991822f43e85e922186504a519a0608cd284c35640a52bcdd1ca196608cd5dc294264cd97f1a45b8998f62ea5f5890538a116629e499821427484996e2bcc360414f6245bb063369985a8528bf936c18c196ebb8bc8bc8835dc5f49e942b18b344432c5b96318256d6557cff)))
(br 91
(br 159
(k 9 16 0x2be18a584afa460315235759d19d34caf09da4657dab0bf24657d8131e14333419a9198a346214c797e34d6506c55d32a6048517f1de57865492b4a0c56c55d58433462aca1d2b1ae62e61b3574d31592c6574b99da0990faae9ba1da574b199a306a7a221da2c657ccd17333c6e8c529e7a817aac860a9e17aae9ba1812baaf863c9b09b5dc574a75cc4952333c2545a450d65494598ac94e0b36cc4458b276162b99635743526055f072aeeac8b9aba768c498f3165dd4f34c5946e95d2be48cc565c62573594c78aeb0656d2505c90aa085e94126414650cbd29c504ed36c2ee63cbf0aeaeeb98932be17eb18ca83eaba9199e2762bc868930bf0de5e98a126346126b990e2be7a96308d2cc2d41e4a70c558d2315f2e663cb197e668b1829d3b246b78574c0b2eaf89d8c4b66594574c0abeb98d98e933a29c56cb328617228c5f8b314e14e49a1ac78b0989282564d9b163be62ca19630b35cca7aee69b6e2762f462cc114f1e660c2653b70c62863d8930638c598c19612ca56da52c65f821d3b2b21c35bd5b3022b6c794f14358c2c29daf61b6c5829d115dcd318d2765dcba868d7544462d5d1a35945858157c32a888c59ab17f222b199d5745dcb195f1855753b1592ee57cf548da7)
(k 9 15 0x17e0de628b1abe0c13cc319131e65f8fb0c597a69869926c78394bf1a6bb87196357db707db1e17a2c4469a65dc356719432c6af95e38e1ead39630d35dd6f0b91d20a930ce514333c628c119a1721812a4e508d1774f4c118a152133304670c52bcbd1b73355f060aba2f4668af53c34e6d81ca61ae664ca1a7618650d772be0bd19a22c7283357d2f2608668bd585430c119e33472aba12214e668619caaca46b79de2be2ea302af9770cb2bebd9790cd334afaf2654a08af9da30db756c2f2ad95f5a456ca08c5abeb18a0ac217e57d6f071913326b495f1af18a17edb8dbabeb187d95ea7a5e13b0c131226a624e55bc978395b7116116b7a9e1113943cc44583266594c15dc254458bd58cbf1c658c6597a16333d771773746685bda30e51ba718bbac6122998f61824ccb185a8af32c678cd23431a5bd3b1962bd4115d59456c374af14211665986af860850c7b5bc38cbf18615e72860860ade57c305630acb2e57cb195e6e9f61770951b73945e5771b72bd650955854315d2eeb186586089532e0c13466554321d6515d12a2f5610388cb0cb65dd119721d592f2135575635bc32c6087d9ba0cb2357919a179234bd17f33a5e45958b5755f48cff))
(br 83
(k 9 14 0x3cc4d44d84998a608e19ca3165f8305b71ea698b797b3260aca1a69b1e1a6bb95e18254c605b72f63865ece51a6af8698d3a865ec34e699432fed984455f286bb8b29612bab98519a72ba65c27d591629189183d98357c57d731c628c48cd30bd0db1a45798a5fa7e2ba5e43942f64cde73055f2fe11634c5886798211634c5f4c133419e6097a13b30c30ccf3956f12313b5bc678acb16919432de70c3345eb366d888abe9f8564564cf0bd36d6f16f28664cbda7614315e335231cabf85cd3b0bd19e5cd230a1ade246bf97336d3f0cf24636d8f0bd186304628cd19eafb6e03e97a7289187289f97aaf95333c182479a612233c6098acb830ce50cf05d394c10cf3143629197d19e66aee778c097967d5f1595ecae85e93b584276ae9612bea79ba33c394ef0ef29ee78888bca9ec483055d5ec1caa78c150c4ec50cbd222afade30a5fcafaca2be2863869dade2beba983091ac257d7b1835953f0728a1a2261830d5f17e59414aaf8c3444dd03055f444cf1113341526e867abe15f30457c548f2669422de2be5497b32d770b795e14650d3f2be15f33ced0c32222226788897e0fe5e9ca1752f4cb05ed6f33ca795f0bd50c246a195f15f2a4cb3040a9644b097f2f2af88d0bd07f20c5dc468338b55955f1750b5594a950c50c9d86097a5e45097d1267799adb830229e88986728b79590af2b2a18e1a9e0bd595231431433043052357ccf0bd1852b2b78a7ad217ab2854aba0c367d5f3745bc50d2308b10d1650d25e98214a5657557ccb65cff)
(k 9 15 0x18a23cb51230bd14b5944345eab6c7a4a09f564ed1735741111522f56f30c11e4f8c31621465e9a624a2de1465e98611e0bd494ae942608a99626786085e84685e94b10a508a993323cc10c12c56f32c564488488a92f433d7d16f574af98a7782b65bcbfaba598e30a1ade574ad9630bd0ad97a11a7696a166574c10bc8bd624a515d2bd5f32c2ba588659da08d48caf97909b3b4c115908311ac48ae96214348cafaca5e99e7f83bd4b2a657c56c5f5652de54c3b55f33c62a5e15d374418a516227d432be2fccf052d4323c5f99a314282286928b9aba286af99e374af0c5064c832bc31452caf1a657d8118116a30c578c53d450cafa2267a9e1861764a8bf09557cb2811e2fccf304668c30cf1762fc4d9ca8885f8a199a4f848c5ec3946d13ea595f30c2547297e04fa6630cdd30449420cafa1a394cf2bcff06791a30c3749b0a13152f15f19a07aa4a3b5430c126c5cd5f17e67833c9295e3d4c50f31411da679a62ba296314608aeae6928ed65c099234cb1861a6ae85748f2f230ccf65cbe982088986588234c330430c9939430c6798a24a362196be986669de07199eaf8ad95f2fc618c514b3bd2f21d77))))))))
(br 159
(br 162
(k 8 13 0x2158707d302c3b166e95d0d7aba674c90698e762cb99af2d4574c918ebf8aeaae1765057b09909d574d33a4346574b9aae1d2bd9822ae11ece833460b3a19a478609d2d2874af62ba599e60e32dc3249b0c59923357b16697816eb294e0dd654af2ae2b22dcc91a633c16ca7182b285baae5a8609ce16e36c53b0ea18bb8e70b9aba29e61cce9f2276d796e159304304db0e733c56458c655595d439cb999d32ab4839d592d2c196ea1a320a934c3026996f1522ecb51da0b796231c9d14a15e1652dcc72d4e90b70ae9ce2dc5754718711e499a6608504e90b926460862ca9175182b684c8c12dced36c0bf62c710d307d2a4990b68d62742a4bb09931c69b3a0b134c5d97b3a4099b1ece9655b474874af66082cab79821825485b8a72ed433741de1e66994317b2ba608d209f16a51c539335d4f533507)
(br 114
(br 136
(k 9 17 0x187604244b505992276858ccf18e528c08c096a34a29c304bf3b42ee768bba665dab26c4244979b11bd5bc29ca907914f6c4dd1daa486f4a790d29c316b785b97621a54a6635a19e39d0d11a5aad203c94a1a648ac22a4c28868d31ba132ce873ab2c09490d2ac2668b78bb067b7e2ee2945487b1ce5ba1a3356965418931eab8bbabe998abb0e05ba1aab8cd6542dc6a4b98b7b16c3818734d0d2d46e8cd132ca8638a719e14a29cb719a2fced5842ee13a1224696e17ecd8608b539c60cb79773353303348d29c16a539ce2fced05a9ce335955658d1771ce0fa2f42a4c38c1434a7053853b0e5e87d0b71360b739cd319e3050d2d42dc34ca916f63434d0d0c48b32dcbd4cc2dcbb86745894e2cd950bf14ec38998fa66834ca70b331c2a4ac97e18e1025f99a159091584a70fa25e478335612b25996e76aea05ba6253835e4c9bac08548538b73759504d90d16e6086e962a7836c19ca79952dc6743e8a933ca73345aaca08f31c7f8db195214468b115214e4886984db66caa1a12a4345f8c1b021224d84a8916558b04e8b5132c08c092a748698bb8f60f6c485aaca2345891e1322d4694749c133abb85aaca31623cc1564152678624dd2f47d2dc2ec748cf04c8b531c679361363127f9460ea47820cc71822f4ef06db065cca70c71ce6980fa48c6b25477848d630c15dcc18731232c6518594cf5cc9b0c5a461d2b187323c5cca704790d62c749a65bb7e0a90ed274bf09116e234594a9162538538c70a72dc244548fa2c49b3346fc73847875162638ca8428b1091625810635dc3055915917334c8d0c10de2b24caca1f4b719a5985985f94e2ae698ef0468b12fc3e88694e162598668539a665d77074b022443747d624b74ed5d)
(k 9 17 0x6e8cd0e757436ec69cec59952762be4ec302599ced38c6b2232a604bb8a70a53b59d0c0b4eae8aea9e31a3b4ae96a5b8498b111a2f657c7b1870dd1c64989b1871ce4ec39c932cc2147197e17e3b45a8bbaba0fa66ae613a14e488c08912c429c93093334d32dc1c62be498af1a65b91e16638c24d7304998e609320bf1475ccc396e2f663cd3099182c494686826c4c8a72624cd9d31617e14e67a1a0cf48c8f18d189066aeabbb162ea2c21cebab4e2b2c8b3a2be1b16342459d382bb82d491172c4aba15e19a5746c4ae8aeb12524ba8fad782644787d5759d48c33c608c09772ecac8c78bb5a42ec73aea1da18734c7194e2c25654f1754cc8503e8d194e428bb132b28738739315d45ec5a5956245a5811814f429ccaaca54824ca7266668d2869b0e31636248c69871ac2d2aee65c62d5f07d099162ca8b9624b9aba8696eab87f95714f1575a4266bbab22c22d463d4f0bb564af18d2f40fa718998ed2e45989b5d42f453caf08517a4c8b3594136ba8b5524b70524d319e2ea33d5f2ca60c3d90a2bc2bcff0b736c5e94e0a72ec698ba9b633c609cea18ac82dd81276b08c4a922f453c18e53da517f604dd16a0bd2dd870b796e5044ca1ab28b29331f6ce8578c49f69e8624a1aca2caaf94114356461d6105fa4633c4ccb755d8d0850992bc2cac38fb2f42466393aba8698698b0a7615e2c44cb3a5cc5dcc4846abe4ed570af0d3245652dc304cf574e905297e11e29255ca531c57852455c932d4cf0c139c6142a4a0b7a1cec88244ed13a1f4b52dd2f))
(br 174
(br 96
(br 131
(k 8 17 0x19231265d812da12a4d8b695f5659d3162be7482545a992334b327c348668b523414e24cc506f161314b316e1664f9ce23a16633ac1ada16d60d590d32d4891bf18b13ea3813ec5b7eac93b0498e90932cc9f1a658d5f0ff0b9abe4fb3615932e6042f55f2da4fb060c19baaf8c5ada1a657cb315f2c62bec5983152629ce19a34c378c516331c4d8f3475e908d14630659857c60d876049306993b604690d296d60c26d63066b1a26c3796623a27c469d25e86984e88d166cd8af93e166c4a223062e2312b198b2be60cc505bb06584b339da70b18936bc6bcd317319756460d3b6742dccb95f1a65986e89d88b254224b51221fe469d21fe16e16ec19ce0a31724c9b62c65bd5931565)
(br 171
(k 8 14 0x1463cc4dd330bf19e3029ba4626657c4cdb362c62c2dd236bc604c599b19d5dd7309f2762ee34cb713318956ccb98b36c2dc5d85b4bf18ece8a748c62c24d5f16d48ccf23c1a766c69d970e753c65d6560466ca7aee0e756cb68b6b4e53cb2b1234e57ca38af9472d4342a7aeec58bba462ee48cb8ae6628266af94709f34cbf09f2e648c7994731c29c5dcb284dada6e96e16524c2e624d5f27ccd1232d25d4c09734745a4c0b7e346c4abe18b57da728e346b282dcd35dccf4345c4605653124ecc58c0aee0bf56c4f8cf3462dc5dd8b474474605775cc2dcb918b564e9)
(k 9 16 0x1975949d85949339d8905b8b797e3024986795ec48d98638ff16ec4aca8686282dcc513613657a1a16d15e1892dab7a768697ece860c60d7324c16ec4a7611a27c5a95e18a739661661a760461cb724c302918f32c65c4604d999b30ea385b82dd231e6ceaee06796ebb8f35ccaf0cd1f65b45b97a34e2dca38c496d16e3bd774ec2dc2c65bb4e73ac2067b12b28dd8a31e61624744696e57834c8e96e9d8c48c488d2dcbd3a466c9198318107da4660cbd51c21d3b091aca66c9d98323c48c52cb88b8adace8cdb02246b2853b064edbb0cd1652766485799ebb88c829ebbb0616a53d8b314699ce13e48c33a4f84fb0223583173306738604af0e930230e5997a30260ce751c3a46290d0af6742bd810c516673aee0b9a3ad08e70e760c334629975dd3b0bbb663065dcd7b8233a3a4869af18160d97181063302bb859b0662aca5b84f9833361de65c678b18b33fc60c7f96eb28cb87dada04da8ec59833bc6045b9d229c694b69665e86cd7705389331436cb360c2ccd339c2fc739971a630677858d812dcbba76d3a4a2ee15f7a4918c38afb76d38c9604614c199b0ef5dcb7ab213666851851c8d15f27c589892dc16a5b9ce1462465baee302136668e71b616e6489199e0b16bd6369d8b0bb95b3fc79843b2e29c564bb9972e6638af89b19c51c5394630e62c62d730469a762d83039b162e2d3b664ec57c39d8332eac8c28318f327d7715f18160cb9977594b72cc18ed38a30ce29c2e44599e34e2a4e73ec29c60410a0b36bc8d604b737417e2ee598a72dcd304fb4e3cc5b98e2ca0b72e5892ee2ee14eaf99a67a1a32e324698bb99e34e5658532eaf96f306162b1867aee53cc70d329c2e4234292b21b634daf2dc56c61cbbb166686d8674db31c2c4b7058916678538b73349123d11)))
(br 102
(k 9 14 0x12313335e4798b15b4348517a064aee428b12cace862cceabe49816ebf98b2f426c4686904d97a136b693e2beb2b3a30e60cb9a768385ccb89fe17a9185ea0e66c5245e9811261a683a8e30220eb9a7633a2462cc48d8b173434855dd611a505d4ab98e2fcc51a443455cba96e42841c5fa7655cbaada08f16e0d25198a10a5f8b30c926c6cca9674282b68b08b2aea33ac198a34c933cc33a342abb162aebf8c3866d9d3162ddb36046bc62d9d0c6b3a61cc5ae61fecd94719b69c9316d2f58109997336c61d47246abae2342342ce851c9305992658cb760424c27cb720eb9b06086aae1dec5848d993425cd9d0ef604855dc0932fe62b6635e3145dd9d3bd6519f19d60ccd8c1ae61b32dcceb1a2dac38c38b697e29c77aee9da4a31614e8684091e3745c8319363065dcb996617a3cc55c28d4727c3cd070b911e2ccb71732ca2e6bb8ce962679a62ae16e20e69c9f1a766c69d771732eeabb1668c11e5f89b16e16e0bf14e46b164884e99208f62c5b952ce8c582a57767424454b42a4abe09f2fc1af48c9f162674c709b2ee3165c99e0fa23ca70b119e2d45dc6d89f26cb709f2ee2d4b346511)
(br 90
(k 9 16 0xd65b9c63ecbd0bd09d1320fa184ac92a15e4896e0b72b23893e13e3fc5b936749190b71c6548719232c223237e548b74444442dcbd28c624a38b88a93ed2510d3cccf0b3055cbf24a29c47b162c26050d2dc66c29c38aae14e478bd0e72cc564a308f2dc5ca221872e68888888896eaf8aba8e3022c53b3a42a417e489590479225b9d20b73a49513618e5c9e616e2b6a3a0e69891961049ac2738578e70e2588739572041ac4d9320af12667aea2b651c638af08f1972bccf0af2dc23c124cf15e2dc930ada8e564624ad96e13624c4dc8b06f0e65bb665c4e73cc03d9226788116e5786cc6cd6534e6793b30651c204b724c51c21c530f64982991a19db308b12a31cb70c716ead83e9710cdafe60cc5b66126b685baca408604c70730b324d7f2640de06f5fcf324c24c7b1025c9ce928b98458ad9322c2122c495f2547045c56d2be594810b31024ecb908b276549ce8389d8b13a4c507995e1733fc1529b9472ee6793b13e928af85c99e888628af1d227d5704d9771ecb285ca222cc55c0b957d814448f1e61e65dcaf9d26385e93b07d38262d5718b18b1f56115722228e3cc594588b993e888a395f2ca5655723ad785cc9f173116888889612f45cd571252c22ec4292ac593606b11e255571992d29284a969302b08b2902628d48888fa604e92dc28e4f82da4f9361d25b8c560c17ac187b126af82cc9f66c136c195f4744753b0b996e1d2c38498c565c254d318157d6541cc9)
(br 78
(br 110
(k 8 15 0x2be4f8ab8435771b3177465611f439c4cd7756427c39ca9162162b08ab923265810abb0221a1362c5231f58909908d2bce92dc5dcbf13e2ec2ece714e161464c769c48c998bb1623243a4c755c0ad97e4f8b155cd32fe09f2fca30811921c11f486b2a1620b13249b132c084f87d1815dc605893a413e4c9950fa5981a6c5983099605bf0b4b165fc4c9ce5dd592dd1105896e1ce13248cb7314698548b70bbade4cca39a613b1a47398a5f9e60cbb065b9892be15932ad28c51a9302af81f45493ecbbd203eb4a62c694e92dc2c6548e96243a4d31890d262b7a189444af85b92634c62824c6913ec08b0879892264e769d07)
(k 9 16 0x1fe02e9067f97a1734cc5994f2dc2dcf30b727c2f433a2eb06c5a0e29ebb97349462c2e5075d40d9b06499474957f10758429e6390726436641cd394f1329997355c2e65997f136092578ad97327611a5fc4ca4a5f84089353cf33142f40c74949b06f2f45844944646f0929196f47d5fc1cc8694f14f585692040de29c910915848d10d073234990930e60de2646b0732cc539726296e7385c8af9661525b85b9d211157c302c1b1216e55c838d28b1b1292b161465cc24ab1b120b62fcb72be7482fcb71365997a2ae1ce2e69da0e08e1ccb729e312918a5860d1d16960420cb92f466d57276246b981064d972264e7494c536c28c59851cbf26624a28eb09665b82cd471a757d071253ec23c674bd1852dc799da1b611a5b9d216617715e5b85f8c496e55d3b13b0b32dd473a4b10409b624c3126da0e0d23cc31c839264c862428d4727648d252f429e4c84c9e67398a698a3865d8304d96ea3a2235e5ccafa0e30657ce912517f28e88863aae2be26d0714f2bc2bca366c464749571870b704996e16e919de465830c182dd8b48cef32ea3a223ccb105a4b7119605611a54ec17e19d48cb99363a4b7276ab85c8c5816e408631f59d152579730af16e2fd3b4943145f8b996e7985482a4bf26c698af17f2ae17e439de1d26545c98e0e925454851d233bc1bc7497e5ba22bb8119584655112dcb90852225f85ca4a08f1332fcb741c28c6985b97769434d5f3a49f14713b1736c43e8d38c7265072ea2ee5fcb998b12a34e62aae17755c2eec2a765cd25474c9))
(br 84
(k 9 15 0xbb864b5e47973048aee57d9d11d0bf19e3757728e6258b08126e31c374d317233d0d02dc5b5892fcdd19215710ec48a489931d5719e31273b7e15e39c8b0e74ecc50e71a62763142dced2fc6386299ece9e618a3240faab84aa3a2ae7685b4bf18b21a26ec0aae26e2047d3745e96ebf8768868e73140c490a868e73b43e8b917a5baea1ba18a4984c8c1b3a34c264dd39c2fc1c4af1952dc5d8db0389ba638b90dd16e16e3e9924f81b6ce97a16e1c4dd22422c34d471893cc34c55cce9e668c68d8b6fc302df85e8e7675830ff0f351c1bace8ce97ac18a383eb06c096e1b623a6486259d189146629ba9db7a09996e2c69d97a1a64ec28c3489337427cc9674126d79872be2c69db021b618a9d83e96e306598d339da741c34c2f46f4b49712157708517a4f8fa1de2dd651832761f4b28b292a2f51d32451c6997212a1362bc7d19d18e14e3e8b682bc7d62c9b2f43163e9722ca599b62ca2542e6332b29712147d0c4b16674a387daca5e99e13b1476059b06f11d51c53b06246475710ce9b618e3cc7f84999ec08af27648d890b998e3cc9d9231921973cc639fe2c65fc6cd8109356cb999eb282fd3b03eaca33caf5dcc54942ca4a858b021de34e51cab93627c5984fa0e19e5b8fa0698c499e488678678b25cb161892966d8ce9363247d19b3127d97a1811774ec5e8b30a7166638245852dcd308f1660d25f9b61b618ec29721722dccf3b511)
(k 9 15 0x11116e11a31c3024696e27ce909d85847d2dce907496ec58b336c3cc1f45787190a13e469d2678718718778a3ada34a624b299e34d250bf1a683b3a2ae1a68384a8b713634cc1a4ac58698b68d351cfb017cb7494839660c499e7786d96e19e5f8c709f34c624699f60d32dcb3444bd02bcb73a41772dca39d22ae2dc2f4b34442dcf334c2f4cf2c4099b165dc51973246ab96e12333c73afe091aae24c5e84d9ce5b87491e1d24c85b946ba80c659a1a0739262f4b72ae4eda714619e91ac224618e2cc690cf24c23c678932dc2fd3b04d94f33caf177674c096d19d5cc99173302b08d9aea2eac185bafe16ec49ce7986985b8af1612cce705eb4e31269ce70c41a75fc2dd831a757ce72e655c9d8e60b71b6c48e90db2644ec36d952b2ceaca83863853c3fd65246578a733c4c87f867a8e5e81bccf08d24c48c5f97a5b849849aca2ca8382bc6760c31c5785fb063064d8f60810a6578bf1471264d8bf983126599e6306266c58d9afe0a76ccc4a6e1191ccb318e2fe2cc932dce7494c5))))))
(br 180
(br 96
(k 9 18 0x2dc5394307384294e458434852dc5e8f905b94e308435115bca599e0c72f4c9091b3a11eb08af91162c41d310b72c2868c78a31a6434b9866a46ab873983246a18c296120e306a19662da1a647486863adac085858123a648889072c250d6f2d5870cd1430abb164c439d4325455cbd6346e831267aae0cf246c498e63c63cb714334a18b2dd8d19abba1a17a1a555c2bd8f4356d06ea22c2a9e13a19ab685b55747456c2b2ce98d41c664c58852a4dd14e23c2dccd4759d18b11ec6aae1ba33ac6a22163635437a4374d696d53c2ae8e8abb0233a28e63d575b43cc2daaf8ab8a75dc5496e698ce8c6aae2aeb699a222c2a1a13a474868cd5d408534d8d17a3022dd0d30a0b71cedbada222b796a9986781f267ac250c50cdd29c3fcb092308b33cc704e90d2c23d8a325ea384bc9d2864f45e96d39cfb0bdb02123604b998f2ee674605651ce67863ccf0b339cd307397229e6d8a194a31e2ee36ca56746746746757139c3167c99d36c39c36d8f6158127431e52965171604bd0bd25e10a738f918a19e2a57702cd8f0cf5dc8d684c1ada2c61b6c18b28e7192bb8c199b19d5c433d7760436c55d775b53d06bd8f3064ed5b1c1594136ad84795b63c34d652f6ce84db160e75ecd287c95b2da5a8adaca6289d8e718e598638bb99e1832cce752d1d02dc6042fd6d316ab8ab94ec782ecb7a86bb99e2ee63a1a1af63412327cbf14e14e678db126228bb96613652c5ed772a429cab84296e10a1a4870bf16e52863c851735dccf126868ab860cc79122cc3296e2c22cd0716129cbd33525)
(br 102
(br 146
(k 9 15 0x244c72ec24cb307929c11a598a517731c2daad95727cc51de16e638b314b16d56cab93e0b72cc6294a48810a48aae538b25944696611e528ef0ab916678db05b9ea4f8a722417331d4b19555c4bd5b02dd7b56ca1aca6485cc628c9172638cd8cea464bd5715741c704d798b61c16e2fc9f16616e38216ea193e314598f22e464aeeb88918839ea31c48c7aaee3722ee5a96e0ba96e36c36cc73d56515706956d3b0ff0b723c4d90719e33a1666748f31c5f8a744408f56c4bd5731c438cd94e34c5954b16e08f25eab85996ec392654811eab92613e11e2cc25eab97e428a795724c2fc779074edc10a18d2aae2aec593616e3bc55cbf23c2dcb3066d2f55cc392620e3bc24cc51872cd3b17b17750d116645ccab8b28d2aaec68bb850d9518a5dd576742dccea22b890205f96ebb854aca17750c9f15718e282166b296e13e3d863cb72042cc4d8bf21c31e2ccb718e2fca50891726790a1a42dcb28b2b8e29cab9268685b8ef15b0ef1812dd576742dcc197162c282d085b99d63d6d0b29832dc33cd31415b50d1612ca2f65b58714e41cb316550cbd)
(k 8 15 0xb6831cb317e2dca3849a6622d9d0bb8b530e29c8550c50c4d8c52662fcb50fa2e65396e5041ea7996561d75021463a667985b4c72d45385f8b285e96a6542f4644f92ee99aea11932a5a8478bf5c59d3e4868bd29c0f253916c389190d53c5c47c85e8f931ece8c79470b55dd0d4cc852dd5705d4b690a2f4b54bc1a49989997a1ea2f46b42dcbd4cc6d4b68c38b73d4ca85ea665aaea83835ab690a2862dac397a0b757cc7b1a18a2159510d24c4ec2dd8f53c24c2ccbd1953cd41050cb73e430e5ba1a4ec4982e4b718741cbd29d6118d161322ca8cab3a2be6550d17709f10d5dd95162a185dd4323257da30a1b2a28654aca0a76d46d59511917a5c4634a93d429c2a5951f429c152479ea1ea59829d751f58715b2ee13ec3a1a5a8838c70598fa5b8434d30ff50c5dd5f29c2ee18eaf96616a57ca723c16a5b8f32be5fa6613650c50d6553d11))
(br 78
(k 9 18 0x2048394e10252cb3314266838a721a31ca9029692a1a629723020b33154b2d410252d2508331cbd09d98a1a32666298317750c5c8204c52f5252ecbf94f14e1fc9787c88b1662052510d0f960561314588c09721611254bcc52f45482869298a161314b526629cbb2dc067204204f305d1e6548c19333025b8929766297e20e2e450ce715205c9e650ce714e1e6578bf3e424c2fc1cce70e72a4f33142541ea538a19727c8a92dc2e4b10b91472fc4cc4586141c2149d9234943ec928b74442dd431250bf2dc839465e9a61f234a624c2865de914353d8d494161296c585b966928b0862dbd41d411254cc4954f14f24aa197a18541c675250838c71ce55d251252ddbd24628648ca712553cc536c5d458488b5a222ce93d05baee15e2ae7786297e2ee6394a27a5c84f977655251c116a33618aca983157316bba4a8e99216e2fc4cc29e4ccb7435570428f52dc53829cb739d430176caa1a294b758418a799464bc0c5614710c5b0aa096114e838102638bf1769985d9f62dc17614a5ba1a34d95444dd)
(br 90
(k 9 16 0x59a4a0bb2044584bc5d2a42ecc1a4a30a2a492b021763fc3024a9e614e2865d96e56d0d0d8a0e0e2c48c09892fe5b92f1332e6176ad8bfa9692a3a6282047cb4a125315810c52ec21a629522dcbf12f16e5e823d231ce2b60e631cc50c52fc1ea6391e7994302e89339c24a499972de8e98a50cf341c3cc3cc9313e518738b7b0e888498c786cd574349894329c44862c488b618d973d4499332b61ea4ed6f23c5f96e0a941c43483a4a50c1cc4a96e17e5197a6985e925010a7c91e5b89f12609f2dcbd55c16c54a860214548fa5b9252f4c738c21423c5cca72dc738978b71e649947053a1a2bc584930c59222e41264a87d2a5250b93cd8f05bcf30b792a5b87996f494a595e1814945b92607992547493125434a93145dc5dd4314624aba85dd432dc60423c8518b0bb50d2555c50c4a88e98a799ea10d2865b857c9194f0d62625f96eab821ad98fb2b6c79652e29287da5e5e82e25383d96e4bc4a97a8899e24a41c5b9ad1712b260cd6aea20e495650b135a12531c5dcb735a13e83b0e2be6b4bd0b156c55d2f5b416ea18b292f30666c6446656d09569577494585074f46c411e3144d96eab85b85badaba87196d4bc3364798b18b5dc5985798a60d25474c9)
(k 8 15 0x10ebd90d39cc51771ce6e9e631c5b9750434b906997355cdd2825b94e0ab865557374a72dc374f361c0e2d286e8c78c56745e86e9636f5410db18f2be29cdd192c38738db2be2c6a0b1a0b197aa0aea8386282fd9d51cca97715f31e988bbb166e84f9923cca196e19216e6e8c297a071375a50ce9bac697541c17a23a2fc5385b93e6e85e98e315570b750d0d4cc4cc64a221924bc4454312f28cfb0db0b718f29ccf09d9b60bdb4a18156dbd2ca1b6aba3a498de96d33c1266784998e8698a16e1b69e9ea18e1a625e6390a18e3d8a330e06db0e2c6ba98159431467b1e0c54757155c143594db15733ca719d0db62c62a0e11214334cb914e2fc6396e5e8b89831834f46f49eaca25eb68c89a503eb4ab680fab6aae52d9d5dc5dc2ca59a5e4eccd89db2a60d1d32525)))))
(br 102
(br 204
(k 9 15 0x1575b415f3d45fada838b2a8229c4bc838d787d2dc97850d2f41cb5316ca825e5a96e25e83b460652dca70a39a30ada1a7985ba5e5a8ab9da4987aa82ba85dd6d12f2e62aeba831eb9ada5d55b19d2aeb88b68c758c930a316e2da5ecc19730cf19b31c698629732dd5b30e52c93286b284bc4f85b8c75dd6d0cf2dab1850d575c42cd5b0c891e2da3bc31ca916ece8b69661752dc6d89f19ea1aca2ca33c5dd8b16e539ea92828cb6a4a1650abae621a5b9369292624a5398216d182524b2b0e05badac38b9acaa18655750465a314e5b8b696561d5708c96e61d4325e5a82dd572ea4bced0f350458c62d750bb8ef18e173246bb96e13e5dcb994e106978e099d2fd570ce97e70cc397356d6d0bf16e33a778a70539b6b684f863d7329d4308d0d311a5b8b694659aca9290a2e23161dad18598a765492aea0b3134478a18b30afa0e4d8fa136166a1a4a2fc6442e2b9b2a286d194e17e29c56cb321a67587594316ba99d07693e594a1b2a0b719534ca716626c134912ca204b556511)
(br 192
(k 9 18 0x16a62c869315d4c68428c39f2b684358716ab2862d871262f42142150d1262f4b51af3164354f1dab08d197732a32ab08ed1472be4dd3367409daaea783e56161d6d091a9e29e1da5b8b310d29d61266c685b44356118aa7aca09b96e2fd331dace8126c394e21a998cf5d4c10435611dad18ab8ed5b41a63156133a21a3b5756545b4b296161c2e2ad95918f5b5330b731a5945856d0499362fc62982a79e617b5240c55d4b696131caf8b097e2c25b96a2ea584b6b0e97836d572c233a2da5658d0b68b72f5610b718b5b462aea768ce853aeaca82e4caaea305330b6b5a5c45fcbd29218a2f469ac25aa0e05bb2a8682f45dd0d6948c85490d57d7518d5c47346d4305cd1332ccbd3821825c59d09f434bbab20a92e25a94f14f1a616e5a95f61d6544433a4bc584b35b42cc6298b03692259b5e0519264898a16613e3cb1611a27cb90d39266081b4609662e4bd58462d636b424c276d6a9e55dc116109185bb5e315612c6d6aea19b314bb84fada34c5b42e63caee5ba1a0c517ed28abae661d711571e618f246ab883b06126a393e17e979632a43bc1de1526987923dc1033d3724c2a43c9b62dcc5024c5b94b315b30d9ac256d7b2da598638678a96cc5b9874346cc2dd7b15b704598bd1525b4c159525)
(br 186
(k 9 16 0x2923fc4f8799070998833155731c49476862a925f865549146304a71495cc2c434c9f5942c2b98c3886ac24dd8f29259418a29255c5491e5a85b9573b52f0b918a0b5314ff1a62e634cb719e798b99022dd736bcc599d6b42c25b8c717b5950d10d55c654b2ae219d2aeb895292826e5c8ed2dc538b996533cc124c0892d5491da21a928638929652dd9518e598434b72e423c9b0aba4a538ca8ed282678f22ae0a755cb11252e2648929722e624a5c85c94e1da678f230e48c2dc79525c90989652da6745958f6b42e451a1a3e46946988696a3e55708cb3a2323e85a8a75b5492444cc2ca67a4a3b4c1214126152768639712d52f1e62da2a4b29714941361024796a2bea0848a4a24a2d4a92dc494a70b6b5a19b5fc66d9525ea48a48a7594b88c897112f336a4952839ea0b517e2cc2249f4941f4b709b41c16a5989b0fa5184082dced41ca0857ced4bc5b418362d6d32434a4ae485f87f9721722fc69a0e20e2da5ca5e0498632864d96a14134cb92dc19d504b2a4a67826c699163b4a32442fcc38ed26631aa184f97f1462c48ea0e16e978b68c8aca9295214e14e0ca4d99e2ccc12f4564c797735a1669785aaca31e32ab298b0cf6cc27c838a766c29c6796230e3b499aee698698b71a326c177584b305ba1a62c9b4942dced5ec5dc152435a32d4644cd9774cc584ed57c15234c4f8998549266391e26c5f8acb3a09b5245f8a90a95c58b05bac25644cd772cc564a746511)
(k 9 15 0xb1899aae0b74cd1129e0a32f455c9305ccb750c0f22c4bbb92ab92f2143b457caba6653cc10bb93b1774354f06099170423c5dd435c48692f55d255b4352645110a7ae26a4c11416746442a56d0b743452d9d0b714ea18ce8b9a86b885b9660b713e4297112660a4ab28392ab8c133a2862666558b445710b72ae13e68c5bd3344444460a0e5e850d4f1112d50d56450424a4e89290a5c8691412c42dc32a4285c5950bfb4a86a2241ca7053a1aa088385998e62c2cca718b10216662d712dc16e598c7435250f309b1348386790a08529cb70a198b14eb8853987435112d4790638bd38c1762dcef2242dcdd12512f24a4285b96a44416ea797a41c9b08890a444c3a8624d711f267434d0d17a538ab8ab96523c5e9432e46105b9110b541cbd0b7286111795a513b46441d8b6b4b68538cdaae31c2fc5396e8692217155cb28869651575c52517a16e2cc9314324a24a8699e16e24c92b0e1662f4ed0b917a1262f4b996533ca730561))))
(br 96
(br 198
(k 9 18 0x26cbd0bd2dc7382d44a9ce4444984bc9b16e5e8e630258439c999831e62f87789b22c9285996e4284f84a96e2be5eade0fb1ced489324aa58a9171055ca7214498bd5b429c2fd231e62622ccb29ce1575b4a79592c214e53d652dc14e57cb724db70b8a4a3b4a789d9712be15727c73ada29eac94e31e584b18478fb57c29c7d94f5c453d5924c126a78a794e14e7daca16555c5955f2b22be3cd7165da514f1634942644389f09f48c3b42154f2dc2c2b99ce538a79251f6498bb94f0b757c57c79ab299b0212531c4f8871dea589184fa222ca16557d1111148cb71232f4444f308708ea1a4c45996e9dade698b296d0b7b3aac8639071ceb088394e2be998af87393127aab8af98e2be53b4e2c29b8afaae3cc266ab8f329e73899a0ec089b8b096d61cc18b28bd10e538b6873ab21ceb09da14e60d4f0fb1612cc5390724da50ff0a750c799075bc8b16d1570a750d5f16d5842e68e8b0adab2855d5f28637e4c5710a35b4b09da14e14e739f62be13eab812ac0b4eaca661e6a78be0a71daab87dab21f6b2883ac214ea7a760a1adaaf829c5c5a5302b6aae59410ab884f97aac85956d14e5645d96f302b08d285fade29d4f1c914f1574356d4ccb73741f2b682de88ab22eaab9712da998b6a462dab282e56d049ada4f975073b3a2be1ce5b96d69ca1ab216650cb7ac248ced0478e95842dd57286a78b88a1aca1f253d6d0b32c65ccb296d316b0a4a6d88c87cabe10d584ab84290d2fcb705e8e729d432960b2977435a518f2ee26e798d18b731691b022ca2465eade2dea194b53c27c538b70738215571ce53ada14eb0959172459da09b97ab09110a750c7389325e0f61525bd431231a70f6af98e2c29b8e722c26eb092f3e4fb063c73a9e5dc31ece98b28643450d7755d6d086b1eb086988688d15252d972da16f2454314b5cd65494cf)
(br 186
(k 8 14 0x9b2f42ed6d5ec9190d2ca9286985e95e5a8a707cada494869722da998598691261525c8549ce768324bd05ea462464f97310d594c71260a71764e8bd2da739f61525c418e29c27d771ce698b73b413356c9d6b41f64d8b32b229cbd16509f2463ccc71652dcbba1a8883684489b14e5e850c854347345e869d6128e8691621a5b4f916f1813ec2bc3e48517210ac0a1a0855b51d0b72f4b510d19d56416e24d0d0892f473ada768d99231615cc4344342156d27c738c590d2868eb1e5dcb882a48518a2f565494cf)
(br 158
(k 7 11 0xe596aa38a38a394b2c25ab660c92d5830af14e9182dc83936648a71ce3166796ad182fc9f16619e4696d0bd2dc33c584b743441c695572c6549da1632e66796114714731c538a399e625231ce4bcfb1831a51662b674a8e5dc3065b9ce2e6694b89a70b55dccf0b723a66c918ad9612ae4f84e9ce6985e810ad79b633c8f0d33ec6ccb359525)
(k 9 18 0x9796329e0fb0d32ccbd062b4a5eced13b19e8689d98f13b1631f63a45997ad685b8d289d34c629da3163ecdd0bf14e2dc2765b977126698c719e86b0ab091d076aee0d9ac24cd8557c5854729604e9dab0ab655d9d0c710d2fc33ca716605c9c157d5715762533086ac27d8aba9e2e643434cb349421aad925051d1d24ae0aae15f31286ac219297b0e10a3746d8cf18a928488853b43ecdd0ef1ce08f4949f1664688a1f61da12f2152551c34e9298a5481a64683148d39d251473ec3147514a7c83157153c31e35a42ac20cf63d251870cf63d57306868ce8dd14718e39c979f614e3750d08525e5997ad28518b0848dc155c62a9e1571cea7b4631634e9893215762483a661a718e63cc3ac235aa39f60d308533c8f0c72cc51cfb0cf43436c678e7315251b41cc5786298e073314bf14e18a5c8838309363ec4799215721451c9198e3cc29cb71ce172839a624a1c4435610911732be5798a2fc494498f923c3e42348524a5c99e5aada17b33a2d46ea223a457c57ccd9ba222ceb4e58413e7689d41c2aed38b54740bd1a7374fb0374bb9a6166bda22222ce8f32c276b0a53da55643ec31446b5a18a374494c492a15f33c33cc52350d034c8d18a928469877051d07d9ba5b431413e33c950cf2350d1575b54f0aba9e3a4538539f65eb4a2c20cf1a686886ada31488a9e157222988b32646bc62848ccf435250519ba14e31cd3ac2246445bb073a969292f3ec6d14f23a06796e34d4f434694c3829d0d5856d0dd1a63a453d1125e7d83ecbd21a0cf435970bd0cf434d30fb30eb6a4a4282da649362da41cd30b72da33c8d1310c3ada1a859a4a8e8ad873b465b4c52d565))))
(br 186
(k 9 16 0x4c47d9110992cc57cbf17217663457caca1a2be1811c49b2f4e923216d0c0ada3b47308124a5d82dcc1b020812dc4c976176ada1a24aa59ce6288385d89795eb68b698e17f26cb706296e2965793a3328e810a17652c7d1249b15f25e50cb32f43b44649b0b74741f4bd111172af84bd5f09b51c62cb75b441c5798ac099203e93e2f4b7097a321ea0962fe3e90a5b98e11931d4b38c654868adada16e768578f510d4443cc8387997e17e5b85790728c222798204f52dc8f0af29c3d5bc17a31688ade39c3cc5b9262c2474b68bd1daa385c99556c39c20e39db351c23c932463cc23cb70c720e57c5bab6c08e6768e332e24c918f30bf14e1312dd6d51c4445c9ce10e23c5fab61ea4342dc73ada28628d1d1592da244bd6942fc538f505196eb6ade0b72f492892a3a21a3d4ed0e71e6b6b02428478869e639d4b34c1eaa18b78bb1a36056d14316e08522c5b91e7686985ba860912dcbf2f45b4c5838d432f47d12528623234d113ec1f21f45f96e5b4444bd4c43023e4332b69813b4ad8b921430253ade2ed0d14b0ed5bc5bd0d314cf0889326542225e8444bd2e4474c94cc2f4fb18a25e41c1a65ea2214e634ad87aa3a5b96a19e0b733cbd18e14662a1a19e2dc7d85f8c594e2cc22cc505bb5ead9da2b617755ced6743b4979c6a4812f62cb70c89b634d0758d410c1a4a4bc36d07051b060b72f48517314733c51cd39a661c930cab3a7aab61f228656cb739c2f4a190d19e33a978fb57c41d49028cbd34c6d8bb9920bf0a73e45c99e246628c910d30e48ce368c3247185a91d3e59517719e38c3125dd0d2dc9785b9ce768c797732a2e43150d4cc0cf34c6d9f24746292f18133219e868c551c694c8aee92aaeb68a18d78d7b022c67d9434941ea5a9b51b5192c38b99af4951d0c9051a3a5e8c56744758d05b8bd34c24a5e98e19d3669295b33d0d594a9)
(k 9 15 0x21cb31c55f08696e444929361116142e648c9f10e2b248ca395f2f49b086a222929e8c690d27a5781cc91936264bd2dce92322223cc5b84396654817313c932662fea4a3a2b6b28c4ada798b285fd6d7142beb6965624d8a0e2e2312b296d4bc0713b585056d953cd0d1071e6b6ac23825fcb09710d2922868c19710b8a8e1e6c78adb0611a4cb4ab6a4a7398a16544451c28ec395e27d2f13d1650954f4a923a1712c28892f1c4475192da6387995713d11e8889e88f0bd62cb691d15f13d4453126c61461d3d3a44744a98a5b84f8af13d2a45941f5612dc584c51615b43b55f41cc90594b72da9781f4b7584ab82bd0d15f1712da8c8a94bc48c57d0d55c2a451cb72469285795f3a4c738c38c2fd632e62daaf92310d1b11652e6c494b314f305fae648c79ac229657c2da71a3215257cb74bc22c29c5f96e172bd8768a916e5955f0c59da8ca2214e51c6285e8b9ada7c8b685bac25942a4c52443e454919054ada629729299e18e1575b4aca1a2ae34ab69653140f910e47861d312fc4f58b0c4a7a312b6a1aab96e09b19e868bf086aee47810a53a1a2fc4f48691e5b82b658a1a51ac221a28e9e9d22462dc08f2dd6d2ae55c5b9195b45b55b33d8f0c7aae2dab0a8e3369e8c79230cf55c56d4716eb886ccb70bf19ec78d78e948d650abb162dc868c539d2518d05b88f57cb18cd9b3376bbb0a0da2f4244768e9435610ed11a17e5eae216151c12276ab214e624b09575dc585870ac8e76ecc4ae219e2dc73ab69e85c53d0e756cc3aca8882da6296113d3a4f3131195314598bd39c5855f41cd3))))))))
(br 153
(br 131
(br 102
(k 8 14 0xba9690a157429261cc79770b9adea385ea6ed296e16f29279817a5f90e2dd4717730c0a921c6197e16a21c6191e29d5334c32c5d577021d8f34cbf8ce9825d4204d32c6ab9772fe1a658d8f2fd530bd19617e5985e8ff0f6538b984597e5b87a85d57f1fccf8ba8cf982ab93ea38d598722217e2ee598b70b72d41fc54cbf1662dc9f0bf13e65aea17e29c30c8f34d495b42f42fc658a721c528b117f0bf54c192a9b0e4f8a48c3b065b82debaa9254c574baa6e6185f8a71b927c20c2f4c108b32cb11732dd473bc56458d451631495dd750a717530d5716f0b715727d471115dc444b55a543)
(br 174
(k 9 15 0x2f43a4c70699d219651c39cb726a19662c599a65e8a38cbaa62a651d3504fa8e28ebb96e64851c9ab3a62c51ca11d215e1d25bb2e1d2699ba4e82f5472a6196ab8bb0e640873b4e2641591fc8132c66451d812859d1530e64a8a98b4a82ad8738578599a739c5087396e238bb9531265cc509571cc913145bc5bd351a616e748b95143245d4638af27c2eece8638b76acb184f95e6e85e9811733026485d8c539da71a71a767cd303eaee54c54ca38d7ac65e8a3837ade28e778af31435e4099f08b314694a1374cb2a432c5b5771af0cb1af4456f54c316799532ee27d5719f30a3bc1cec199b2a633ebbb2e37a35e738de9a626a65c77b3669c65c9f62c5e4598cd98ab6a8e0b737a69d971a731254cc51de9b9820ff5cc2ae3fc5f9ce2bcc503fc55cbf39c508124609ce5798a238a9857828e7395eab98a2ae31454986cb8b99771774dc51cc52dc0bd5bd351352bc55c9f0c55b45486296e64858c57afe28ad78314870c32bc5b9735bc5e4bf32c35ebb82fd4767c3cc5dc8f0bf6bc5c44a95eab8ab8c316e316a3888aa62f56f34cb5)
(k 9 15 0x17934d5356463d6d18b2ee5ccbe9792da2ec5b4bc8cb2a55716f58c2ee3756d16f5c434d5950c54c23c629532c617aad8dea8eb686142dd7d65c628619de63432e6998554c55d355641875c5532ae1ce2fe6255314718f54cd32c6b695b04596d714c49631574d42f4b718917a698bf9d2a496ac085e9111961da274274cb1875b473062aae54c2ae9a9da13531c6bc1bcc532c274ca8b6aa62f4d314328251cb75bc54c302ab865ade9a8abada50c3155b1ccb50ff0b196a5b8629ce5d85b8c314118a738738b950c0c9644f30c951c51c9f0be98a7387384f98963cbb8a3afe65aae1ce5e4bb8c556c1a65e864ada17e69cc50d32da638c68b197a5b4cb54ca95d43246e85e85e94e25429ccb5bc5b45eb0230216e2fa628fa2f42545eade11116e2f4304cb5bcc991a5a8699221ba19628ec28c29ba30a6486e8c918a4085e8c12d56f0b71ce2866e87794332473021cd318aa9b024e82244f9ce0e7204c293a2d4bb16d2c60b763cbd060b1a1262049d088b1a196c797a32418ac299d37432434cef0c92fc2f46085e98a3758f5b55304faae644bb8b796aa1865830432cc56146493a234614be97a17a34c2f4c509f3245d4c15b40f4b3ad2ada614609ba1755b4698be97a5aa8e54ad20b727411a5489d1da16d264ba96a1521522cd6d0c33bcc132c6042da5f44f2d411a6089d2a4d30ce94a2647487494214e2845bc7316f0e64a839b022ee5d8c38ad9764f9820c21cc3a4bb0c717e2ec32d692049d05d8bf61d5b2fe51c56d772de18e2fd5367458ca9b1650c674b1953284a937545)))
(br 127
(k 9 14 0x1450c55640af3158116f2f45dd7357458c778c50779262f43145b95eae85e82dd5d60472abebf8cb8284c121aaf8ae9de2969a8c55d456ca7949181575890a28b526419c439970c539c28e4f9b62ee618bb8baabe2e62bd692cc19ab695915f5a47394e6085a4bd1632bc58cb79695cca481cab795e28423ac69692f42f4cd57c7396ea185b96d15929e5b418ea5860a9e51c9360452cac8315470c95dd5d2bca49e617a3bc30434a4a96a6285b8ef33433431d5d05bb1eb4829ccd0cd2dc3a4c70638a716e4998a0639de66942c082746084e8b7574c539d4f0cd1692f42dcacae62b2578a79cea183042f4cd56456466b02182b68628c92fe1b63349304e9de2345b4c118a4d46397a0c1132629ceaea8e9285798917f0b52a4c70c31ce31c18664d7734e1735dcc7575350beb0214eb485a95930a6e8ca99216a614e55a46696e17916ac0a6a08511ec096f060a1a604cd5b4748b92f2638639820932fe63abe2f25386386094eb685a8bf0bf274728e70639226255f0fb18957c624bf304b75754f0488c92dc2dc2fcc38b1a6ade8c297d2baa79ca192548c38ba8a916eb699aa48324a9060a6a3265fcc7574304304e719d1ba34eae98e2f464abe0a930430575302152aeada09f18e2fc7b09f304af857c7b0a7304a9335470b79862f436c6e8bb8db634284b48b494eb79820bd36c649522d41732dc29d472eeb499a1825a41ce29d692bec6852cc319abe94917d0b518233577564e550d11)
(br 119
(k 9 16 0x61c9d36c1525754732430ce555c08eabe428a39a75d557334b706cd1d03157951d5d1692e628e498a393e28e5b8c32a408b67547186668c6823ccd34c2fe4eabaa98e555cb48bd31c5a46ad575cccf8a3b4e2e660ca5b2e28ea9851d5710e2dd8f15d19a55cd398f07292627ca3aa6bf821d535bc2dc346a98474c919a238b755ca38284bd18a1426698e3955f5d4cb057ade28e09355caf85f8d318e30665a8e4e86d9222be5baba74854c668afada33a634be8be99a2a6b69862dd573042a613a2a632c51d932f45d85eadeac98d1570db1961964fa8e2faa7b02608508658c5ae2ba82f5753045b99a0cb54c628235471860a16054f193196a998214755ca7851d7518ea98cd94f604cd5b429e6d8b78c7034ccd2a427cbd16d32456419ac8b2a62c9d18b2da60aaea98b75a42b2b7861a6e14e0ce336648cd27c2f46d8bcb4e32e5fc69d8b08f66cc317e31669ca705657969c62d9b27d5355c5b85bb0618334e62c2fad596e2b26ad930b698ebf97a3565bccb1b30b713ec59972fa5fc62d9b2daab82a4db18231c36cc516e27c658cd6054757525)
(br 155
(k 9 14 0x18d18167412a3957d46419a8caea2fa5d4c51971196cc468db0e719b2fc53caf31415e2faa7a3261839cbf14e2bc39cc7186c495308f1a7674628d3af21b686abeae8c695d3660c54745743757d3322f2c69915645758121aaf8c08e519a23abab1e5b8638618bd18914f31cab98215e5aaba15d31cc515d2fc177634c10c15d416a2bd770af1773054708eaaeaf82bcaf8a131c4685798a18a6d922ae8af9ca5b9d22322de5b8cd0b511d36c304bd0468c10c11b4e71b62f4c50db1712dccd6046d8c919a508b516619a538609522ae6247397e1b657829c2d4bf29e16a1224795e738a919a05a95e2ee5f8bb97d53ce7304c514f0304af53d770c0afe2ee578a7b165bd472dd5d4942fc648c708b16e2fccd06396e334434c55d45488e8e718e2ea5f829c5cb025d4c53043145a85fd751165b845952292478a70a729e73867cb504349131466aea2a4bf06054f2dc39cb798e119312508628a93127397e29cc1574f3)
(br 115
(br 163
(k 8 16 0xb990a6acdd94b2a6c78fe6bc214548a98fe152d78d5abe4f83f97e19d2f23155d67c2d413a22db312665854cb8952065b1e5495d2dc5a93e172374628472bc394bc8a10e513a5b85a98a5f8b888e97d13ab98b48cfb02b68ba96d62c2d2be9755e464cb68bcb2e17ec5aba60aae3cc182182698c556455c5aae20b955d6d062d3516e6085a98a302b6aea26a244698538b70a793a5f8af31415e628204c511a5f8cb16e1666996a0fe24416a5798a34cb90b517e3169a815e62b2ea782cc9f34c55d6d16e60aba9282a457865abe64d752d2a1827c598afaba608e516d19f574a91352be2ea2ea5b9da29e0b75e42d58557c5e5351852a55d15d0da3b56d31c2ba5a4c093a2da3162dace863b0aae9826e85b4c109f2ccae8cf98f2be658b934d11)
(br 171
(k 9 16 0x7057d0c50b92a665b8a18a4d42345cada928a493562431d110548b91121525382a48f32c638bf2d418e32cb50b52fc2a4b93b454c5497a302296578ed2be2a45f98aba8296a798a29c5f8cb032d7d50c5b8c53740c54957d1962dcb90dd1022da629b923a54811e4a84797224a274a734c5f89299614f1bd205252be2fcc51250ad91e65a3a18a10292ada5a8274428b74942864e9962a4bd5a418a5f95f047847a4a629a60a92f46e824a5f88f2d4a798a45857c5b97a15f20432ca931575018ad9a4a4444c96a0c52be5a96e5786385e99634c6e90a17a0bf1bd2bd251322b25f434c99312a78a796e6292219b2e65f84447997e32c4784c98a24a3ccaf6bc1ba314bf1e632c37a32cc523d9f06ea3234c2fa2eeb4971494c489919662a9e3166fc478d58af3146ccbf2dc18ab9abe4eaba0574852e4b70bf03e952be853cb10bf2d55d0de85dab2be8bb97d5742fa4e95d5a4dd4444c4a78bf0ae9521525a91e659ca07c88b2d4549a62fa53845ada2da6d8a99960cb214c08274d352c5a4cf9521528e832ca95b58f14b0d352d752e6ac8acb0211e11ec79975c40d363d4b302bc8cb9435a40cb142c086598d2a45db1eb68b697d1421a6d79795749f0b897d6fccd8df95d0b6b7edc91d6f40e26e93e18acf862d4b06b1064fb1e15d314b52bc374cf8a19796345e57d19f57427ccfada32c5d45cd7d179574b696a3565a51d57c2b2bc9250c75b42ba5b48f31616d54c5a98a9a97e382634bc9710e0b02b683149d1ba2f463c62a962fac996d5a435616ad79a35dccb8bc8be96ad382fcc566cb685f59b142314b697967d5d53cc1)
(k 9 16 0x9d1523943042da609ba11d304cb0dbab2728b563427c5a8629530a933e31cc10b494b2a65497a2d22f45c85cb3e2baa985c95331c9d0ed29654ca196a2864c4ac9ca65aea2d25d4604176ce8cb5d55b0b91ca1e327c234cb3057913119f09d32cd38b56046055d3522ba18e13a3b4cb6046e916179574a10a914215265adaa98c18e50b5182b497126a0c6a96394549822d57d1695b543444634b694519318ab486086093a09d315935740b7254b8857d816149a82f2c990ab69821595f4b49352d415e31c9d069c2859731c5e4b73263398b5f49a9632be5e422cb68952359f06396ec298215f26a6096aae8c9818247afa5e42c4c715e64c5baba16e61569395110728b5694182bbad21caa5a862da17d17a61434c5f5355c4629820c556cb886298261d6d6041435f46bcc298b2865c93a5b432e62c9d2865b4c1057afa15e4e98a31e5f4b697ab4816cc1064ccb98e67cc114262c9d0af1ab16e1ab5dcc195e4884885a93269867c57b766085dcb897d0bd132c498e2e2cf8c19772bc9d3155d4954f)))
(br 163
(br 95
(k 9 14 0xc513509f07b0a931d5f09f34c27c86a6a2de5b996ba82d95317516f4d4af8f616d5dcb797316f54c871a52be4d45a44e8c116d3359d04f96f564afaea29e57c6956f16f62d5d2dc2da0cd5b56f0ba8c966d5f1ec33e658cd5bcc798b30e5493e0a798b2b2d29695bc5d4b4b0e5bb760f627c274b719a18157ca902f4a95d44285499a15257adabfa22066b4aba8d985bb4a53d8105a8cd152baada18e34c32c638cdafeb68659834d43257716f1a55fcb7575251811351356055335e8898135667c6959d1255dc2dc69b1618abfaba33a54d5909d1a6315691250a915d30466b3a19611a31afe2a6304668a92822c5755b4f30bc98b5743057d18b2f2316ae89d5e4c116aae8a919a5a4c518f3165fcb76cc27cb723a17f2dd5d2745a81164f96e668469ca08123a3742d28e9165b8e52a4574989912e623abc8c534da517d0c766cae8c09730cb192b485b8c919a31d794755f19119d654c098b1ca5753516f2ba66432c92b0210e5e8ed1a6ba8ae91610d5746595e5485b9115a417a928da1962dd751a5574b497a32434aaeae21a62d4ed214444798db16e4884384293e10e2dc63916668458db0650e64f97d15d21a668c0865aea336ae8aea3a5486059b2ee302c396f31cc15b557)
(k 9 13 0x5645b4b8aae0b3444658f35a427c65abacb8a98ae8ae93eab8654c0aae574aea4a5d48355c79aa6c0aae55c9f5a42d24faea65b2e5483a5571773cc0e2658ae93155c9f34c3cc6598ad786589298a18a798798659a6182abb8215734c0de695af32ca91af2ba2e633ac097755d350f32aeb68888608d355c798b99965383d865b0661cb75bc16e14eb69794745b465cb727c5d42ea6093e1792d20a95a57565d1d32c474475753a456465d6d0c28b9b02d78ab85f66cb68b4871aea32caeb2e4f866cae85499a4f94e88abe2ae1ab55c9f15d70cc384f9693ec1963cd690988c0ad254aae1ab09f5d45795238637abacb8152ae8cd4442ea6ac378b4b0e54aae30e7985797532d6d0ba996196b6819aba95d27d111d20cb2dc74a3a0a70b566d111d223a65b02af832c3386593a2bd5d032cb88deba87495e5a8af99a09d32c79ad262afe2be1a5614605350fb26a16ecbaba13e1ab27d5d57c33461d695b5110af3cc6acbf8bbb029283cc8364d4f))
(k 8 15 0x15708f18217e285116fc304c389aaae4f83055d0c14d44d52518a09f494d369c2bc574c50af34ce90cd11eb6afecd9870a126aa5a2230457457525132304b6aae22255ce91a6bb813a888275111ac698c35dc55c10d5a4b6a22186abaeec396e1872dc604ae82c5870c48b1574fb2dc3ecaeaee88b061ea26a26a1f6c98d3b12ae8c9ada888395112da3157f09f32c24ce954c2f2ab84646493a304274c5157435690d30b73141bc8c9350b131454cd397724a13eab9a65a8509790d326a8689a96d314c16043054502aebca32608648c14d45b8c507495e1d23258105b93a65862a922323145baaede82a6c0b2e69cbb84988b55cd357461c5b8c5334f306d8b7604302305851775f4302be9a55a46256d0b4ada6686c5531535fc29cdd8cdafe6d9770e914217e6db120c48f64896e1962fe13acbb5616a6acaf27d5d4455f)))))))
(br 162
(br 131
(br 102
(k 8 12 0x274db14a34ca704f9122a42a65cc9f3bc27d7b1a62dd5d02c4ef19c4e8d330d9d26d6929ca71363c881040a924e86594a2e25c8538c39de30cbd85a8ed1b64d94221c892dc3c94e16e26cb50ef28429c509861431e47794a1c83fc2eead93e4bd7b0c32b614ea9861af277863d530b55245bcf50a72deaba86548988a18c59da7a80f2cc88132d7917952431ea4b0eb6aea14a3fc5b851c9f10e2dc1424f8b114a2dc8b0659164daf214e1424daba19626c5c54316e2a413126ccb5b4ed0ab8a90a950c5bcad95316f5ccab9773bca112f4ec29ccb30cc1)
(k 9 18 0x618b912a26450836cb91362049d0234619965884693254807d2a46f1634bc5799615e177186be9475bcd32d40a995722c265632d42045e4b9142ba85a93a658a905489f17e4c89a85b4a926abc8c7a86ba9b67685d89d0792ba5c81874f424d5b1872c6ae83fcbb8a1575732dc2a64986195d2bd352d42b65bcae96e3bc9d31c1262bc5bcb12745bc13a4f56f126186ae95e5a9a67485bc4a88b07327cc315e34c3a4508ed31c27c2645098e13531d6f1812de5b8b79a6c38136c08e25bc2fc62c710712855d08131650c9916f0b709f2fd5d3a49d030c9d6744d44e9d25d8388991b113216e638fa1a606b22c3eb0e04f8fa4083e936ae85b5875059d02bd5d2de2ba504bb674504c728429c4ca86549ba08b32c35e5cc5dcef55c2a5532c62fa1ba4d4af196b78b98658baae6b78b7aae1ba32c10eb78ef55c5db5ed198617131e5dd570469b52a4c9aa658cb7826c9d0698da26afa0c22ae5486991a15b32c4e96f4d59d0e71931762a4b791ab6af208d5e463d572da31eb484ec9f1ce548db12663d572c61fe13230ca956da50db6dc2d42bc6d8b989931c611af2a4ad86e94ec9813e54aae5ccb69692a656d810a10a13746d82ccb71de5b5655bc5b453824cdd30cbb61c2ae30213654942142b896d09f17d2a463cb7ae2a19ba30e55cc78c78c9ab61522fc4daae31ec393e18654d6f36c1422ae98b022ec26a45ade2da5bcb332ced073a6a5b4579972ee2f22bcc5a8e18b3757b13b0e755c2bccb83196ebb85798b51c3cc4d55317b2a665d7718b326a393ed78698cb1b677824c9db0e5cc69cbbac62ee64d473fc12a374af14211a06f2ccb532c1ba5796e36d6f574c1))
(br 151
(k 8 14 0x678ed18b30e17d17d12a5796ab185aad25c42d5651c110a30431a4aaf252418ec39d2a7832ce730e302b88a7ad208553d6565cb7031d8719e16e5783b4c139d631af1ce16e19ac38499ce35e6396aab8b88428c12843b433463b1abc8ab8b73a54f5ec0c92154f1da15230e3896a2f261c3342d49f06131d4f0a995255ced3045a451d9b16350455d870c9b1676aea6756d0b318732430e7798e09b61cb715716e5f8578cd9962dc5f8cf1ce5483258717e748cb8a90ef18e18e54b0e0a958c2a4608c3ac65bc5faca5b8a93465e57b03596ed785b8548be23d8717e1872a4669de2961bac3b2eab862cc1152739861925d4388d198236a0c91f438c952145247117e3045096e0e2192192bc90a58cba9522ee2bc2cad796e52c335870cf39d432d416a2ca6099e16e17732e61d652de5a4c13740932dca18a195e5ed6528e16eb78cb94754cc93ed1d)
(br 171
(k 9 17 0x30c64cbb8a58bf1a6df9e62ca6d99b0af18210a3345b56f0852de334d9af21b35e4c5aba698b69524d447465c136698cb6bc20cd79824f83cca95fc32d6f04dada0993a4d32fcc7079ade17932c34cc12fca7069a3a30e5cc9f2de3661b30bca3ad28dfada4283e49d285130cb1871a56c4855ccbf2dd4704587d2dc2e64599615215211e5b895214ba8459925a8bd8429a616ea199a05096a2fda31731a6538c588f574c10b908b3242345d56d2ba5a85b85a8a532ce505f8d32dccd1af17219d5cca717e066a9e498bc95d2daa991e14e32d430b508d0a73357917d2de0c624c61b5eae8c78cd53ca13051904d8c1574618bc94a7499e176186428995745dafe29c5f83c98613221430c7953cdd0a93b41c44c8a90a92fce50e515227436c6390a5c829cd318e5a96e16a1f23c86e9752a431c5dac609b2a45d8b53945e47693e16d356c78575ab186bf86cd7f31ecb863ce516a5395b23c3b45a8e52fc2d47288533c63cbd9432ee66cb1a9e65863885029d8b27453ccb1866e8638cb19e1a632ca717e5a81749d10a5c9e629e33c14f234cf5e4274c309529c19ebc85dcd995333ca10cf2a647aba14230c1b4a70be92aa78c39badc869850ada2fa2d54f17d1ba11a54d6d26416e5aaba15d2dc63ca93b434ca744c132508bf14e2e633cc31812e619ec5aba18633c53a868e98273827c67851d1d2e665af261c0fa64829d533046daba182a78539461825d427460a7615b30467aee0a919a65a3a6185f823a9db5e6183957717730ca3ae618130c192c98c751c6db0e35e6096e05790a39a254274c38fa22cb1574618a53a4ef)
(k 9 16 0x35e2ba5784fae6638c799ea387faee2ee0c75dc6993a302a39de0ff31c6782cca11de5b877a8eb78a386996ea7836d870c727418e4995e30c15d61d470c73fcb181ba7f93b6956f18753cb70af14729e6384e9472c64ec2756f29e5b8c386593a77af6bf8548a718e15229d7b2da8e9412da3b48e9524d4b6b6e33431ebca961792a57b51c2f23b4b6a8e73850547186778768c733a0c352cef28ebb85a94732e28eb687699e3bd6f0638b75ec19e13e33d9734c9a97b51c56cef0ef5bce95d417556c574c1192334c72ee0b331c304a764c2bc675af17e5b88caeab785b4dd304654b2992334870bf19233432466b2a5b82bcb308515e5f98e19d5bca72f6c388c8c71af15b2f6c397517b2745796e2de53afe7f82dc34ca733c3041825799e73839caf30ebf86481eac996a3884e8b6992428649323344c4c11873a4c753c13ace98115b5f4b88ce86099d39d5d1531daba85045788d2dc2e4264c11932d4e769417ec38ce8a916a57862c5f96a3257519d1ce60adaa39e60cb15e304668305652d273a9e05dcac9927d96e30c539873bc2bc65865ade05799233c5956f3ec35e30ca48ba8c31cab2ade186dbae653cb70cd29e5bc23ab798253829264864ae61f65796e0d796eb29733042d4cd0950fb06b5bcb733c2e66094e16e65aee18619630cc10c153ce73fd43))))
(br 115
(br 114
(k 7 15 0x11a55c1522b624c6191eab8cf098aea17d32ed9aeaab8c15e43b455c99186ce8abb122b223cc0ac215355d7f57ca799616632c32d83176a192f01f48703e97f2d4a78c124c4c9962c41f4234a193253caf0a1a5e5fc1da60821c8d13224cb557cb3057cb2b0e574b32a426454857d872ba5991e1522cc5d8b119718e2ae31c8f1fe14734caf08f53c5d8cf8c732cb526d11)
(br 174
(k 8 14 0x2ea19e23d7f1a632e51caf08f2742bc69a9e6283fc6142f4a957c0a11bc478a93157f10aba85a94f34c27c34c1723faea2ea4fabe21a7f85091e53c9d32c0d6629610ab8af314950c52e456ca116605898a2b62a4a155c8f031447b3eab95f29e6586755f5d42846294f0a114f314951521424f8b33ccc108d1a61962d416a4889d31c5d9361a6136bf9662840c71ac17c8f2e423c6399628e598a130413627cb115f30457cbb17f2cc176468448c14d44d95e6e85c858cc75fcaf8cf0cf05099e3267d972609528884e97509b34c34caf16632c2ea12a5797211e5d4810d32641fc32e67cb923c1ec4795e4e82e48f15e34d4f07b15e24cc19471ec3fafe07b1ac4d99e0f6a789909507b132638af1532045991e4898a0b911e9a854cc191e12a2a64799e2e660caf31465cad86299e51c32e47a9e698b330525)
(br 96
(k 9 15 0x328c530a6749d0c515725e4ea4a1222e45c4284c50b94d4c2ab276854ccb2f41527d9870cf4951d0b514216a59824c6396a32c11d314b523da31351856742ccbd5e42e42faaf9663145d4a13b411e5c8cb1420a94bcb31c111aaf9860b32c26285495f444fb0978b54743ec6d11a274930935ccc505787055b4bcc52cc5d42cd594d42e417233d57314599a692b022c20da2a51104f97213d5f47c91e13d50ca115f2ccb51570acabecb8bd9974bc57c9a8c39772be3fb7e2ec284cf30c1422cc284a1abeac859ac27682bea1ab2222b29750b358415e2cd652f25c4af9614bcfb0a1a5e584bb862cbc9a619ea193555d25634564b09650cf065af29a89a95e2fa47889abe08d23c274b934c1269287699e2bcc56054f0af07c94f23c5f4c52d45982f4cb12a2fa6e8af966618468c08b9275790978dd2a424ccb961314a19f616509d5f4c50b511a1f24e8274c52542bd4355c33d7714331aa78bd062b1e50cb349569)
(k 9 14 0x13a11e29e69b621656c434c2bcc553cc39e61631a6659321873cd89062862c8f18f53cd314f61d6526a12a43443436afa2bc2644e8af0916f4bd565250af1960cf53c66cc78cd98f55d5b2be1e632d4734cb1834d2561d610624c726caf85798a58c58d614bc2a427c4a8989ea6386397d23c27423cd32cc1364a97609b152639721526184a99e21a2cc5499688888856c6790e2744799624a18e9784f90d4443ecbd26c32c5c84799e9a85d99709794227ccf186a1856cb313613ea98b91972be478cf34c1fe2be54c21ca11323788f5fccb1e6868ad8478af63c67a4a4bc081284cb3b4c50af8d18c35fca08869411865c99618654c30cb93cc1f4618f333c978768b5444a95d41e621a0816f52f19753d251960f65d98a08698623cc51f65484354118618a23c29e6d856d4f34c1f2be98a9292f1963ec9d2e44bc6f49d12f3ec3154f17d30cdd0a0996196196a18494cb4bc494c312f3ec4bc65a9e4e97a1e62f29284794f2be63857ccf50c23ca9088abe5988e865abe0a913665aea2bc53c08f5f449aae929a61661a64784a92632cc33e432c32c928a39a64d8b32f44742043e88713abe94f1972fe53c10257afa928de8cb4bc2bc24c9513a25e598873cc2748e8d28ad94f4352510d1251f44a89292224a388b115224a3468e892957434810712757d23cc52d569))))
(br 99
(br 114
(k 8 11 0x18328e57877ae65947b26c871b633c61aae28e16526d4f24c55caf8ef5d41363bc991261231bd4f32c53c49857a8e28e3fc9b0cf1363fd890c08e21b633c9b2aeaf833c9b11e24c4ca6a1962f4ef3a412aab81eccf26c2d49a857c992fe4d9fe2ee15eae91908f4d41a433d7726c16a4dacaa784d85e9d223c20c2748f30c2c45649509b2f55d08315ea79de2cd1103b5812cc614a511e14ace85985989d14a1da498e223ca7abe1112ca6194f3bd2f)
(br 96
(br 186
(k 7 13 0x5e4ae8ed24aab8928c31f63b57733caf86289b1424d4b91662ae4d8419a615d2bcc50378ed27ccb6bc34c9aade32e32c5e5112aeafa8e17919e4d8fb1d22ee0beaf97212632cc50a3af261c26cfb284ff0c309293624a65af21da32cb31424c462a5e03797aae8a395325e19ebba4a2ba0fe5e9320a12f4c3037aba25e196a9a4a3ec55cc3274ef)
(k 9 15 0x15b5f45f54f2ae1f6474c287fa1ab084357933a55cc98a7afa18a5e4f34d419eb0977494be8ed2f2ab9f6e0a9e6d4bcb261f6b085f4c31dace8a3b0a1853ed1d16f14f65c53da70ceadecd834c9f51c27476aee0d351d1d49559125161042b82928fb2f4186679250850a12d5c10ff3ed1d13729e6e836c4455f53c54a1a2fa16f2d51d0fb434c559454c24aab99e1de1de92aee1e63ec92a6e0a109f17a748b349427ced09b3ec77a8e9e86987f92f26c5f4c50ef2ae4bcc30ef10d16a4d8cb18a5946e85f57909b434bd10d6154f15f19e5845dd9328e7d823ab297d4bcbb8614a527a25e5e9de21aa7a4ab48dd8c0a9e0779feddac22ca3025956169c2c2a79960cf17b312595612eea7b2626e0d32e54f16609d53ccb1427983bc67aee1961de50ade57d11050a9e29e1d232c50adedf893079b3648ca995f65c5f45a8bc94217aa78ed33d5716129e5e414a4d9192d476a5e1775a44dc77a7a1dea989796f19eb0836c49a3a435654958d0a79471fec999d0cb97b30eb28cb8cf0cf48c77b020af3bc30d8129ebb85784f977049b263db02a3a4a30e6a46249b8a78ff61ca3b02b089bae618151c51d6132c2bc32e15e32d7753cc38cba8e29e9bb0226e3123154f5945dd733cc25430ed78bcb2ea38285473bc6bca39730af65c264ef5dc70c86abe197306e18e1af22f27988f15f4354f44429e34e36c9f0c35dd5b04fa9e13ead9263bc5dc26c1c4548ef2847482a44892a1224291ec084d8e909b0e250ab211e5e456ca12e41525089b4743cc6049306f11d24ca11626299e09b17927daf15e2fa5e5972be3bd4755d5d))
(br 102
(k 8 13 0x4f97328ebdafe232b78a38ed57d7509f55c778b1a9e0cb67431a8c90a11e6045c8b32c6b082928c8d198a5e4b50bfac6675410930fe3bcc35d52f0ba9962cc41810667aea21c2a42a458aea284528fe2ea478ba93a629e61da5d4c38768cf0792c613e5aabe1a758d4f26c4bc7698709d5746195230e1667685a96a26c5989f1622858d5e417523c59a5e11eab8ac942618ba8ff5745e54f4651109f09f2464d83024d96613e2a4831720baaf2549962ca50a5e53c33c284a508f0b2b0297897afe2f6a79266285dd9905e5775a4b0a5e15d56433d774dc58d4f46413a284bd186159284a53bd25)
(br 174
(k 9 14 0x15701c49299e578993145880a12149b1731731f5350c33bcb907995e26416520caf0de5881f48e8de4998a0992144a87794f2c44f8cd8a7aee57ca395e2ccd33a451c2bc20c51cd33ed1118a0ce508578d3222ab97a17228423a64a4a58c2ca3145ea4a1e64286491e264af0679da136284b197a888ba8af17a65833c8f2ee57c27c79925222a39a65482be88a9e0833a4ff1e66797f1fe2fe749110e957c1febf996ba8928f3091445871472222644784993514757c5fcff3a451cf30930f61c47498a0c52c4cb2bc49424a488a112623cc522215e53c4d5471353fc3fc6158157c3fcc53a46709314f2226798714f196bb8bc827ce96047982e579166888cb996a3888abe6996a11148c618cb091a4a2466589a849abe27c4345088f48d111112fe23cb098609334c24cc53cd4f05c9923cc6e8c50f30f35fc889961de17a4d84c98a3cce93fc13e798ef0f324c3cd97176ab8578bb97f4941623e844d7f6a4ac8bba4a65864ce91135fc3bc34c9f4945fc579e6c0834c4f9356bc54d9709b18abf95f1deab834c1a62cdbf2bd972be1815e427cd32bed796115f5fc32c699233bd1151c9d)
(k 9 15 0x26a444af8afa5e09b5f4e91471654bc9a897a925849e8e24d58723212533cc52bc13d17a4d9d24d44643124f936de87998a3383fc2bcafa8e30e9793630a6f4c692546461d3518a4e8624e91114bc8c826d1125e2fa74abe4944f4769521da9a8748cf315990bba4a3fc60caf8ff44446424a6798a978434beabe314e958c3cc4f855cf333cc3856c67aaebb879923092aae67ade57c44455c8ea4a0de6588eac23cd4734c3cc65d2511113532eab88895e0931e6bdafe0f3314cf51c4d44646999755d6f0a9a320cf464f30f33144da6e0bd21a888cb57c2ee418a384d97b5fc5e99626a3144d9d213613657d0d232889fe18d1da8c97b1362322c64daf2136988c54bc674989790c51062ccf3071a5e478990bb9812ae678bba8e3bc2cab19814bd250cf1320a133cc316a434928ed4442febc88ea820bca5e5e85e9fe5a99654aea03bcc95dc3242bcbd4bd250bf9364342f525444658f31470c93bc4444456131a6154f14f55c374a0a5e1ba12f29e5e8c55043e9960bd18aa79531232a6b785ecc929ebb864a5e9293a17a2eaa394f0a911d314f308e98a23a2f4cb58443462823c62aae678abaee928d68a7898abe5e57d31a4351109d23a13615f58ccb2f48c88e89d3152f2d569)))))
(br 127
(k 8 12 0x4caba6084795b143394af0a11acc127cdd0479ca2ca5a9c66184e98a186061a228c871a864f99a10a0a7b1a509822ba304af14f2ba7299e0e34bc4bca30e307d36d111e643831593060b027492f1e61522eed98e315d2f2c199613518a3bd751d2196b0ae62ea2ea4d4b51f60ef2fe648e318316a27c548c132c27ccd0e317764ccf5751151c24c0fe608ae95267818a36c930fb2f4c116a3956102e55d24428c2f477986608b53a433c3a5471c65782a5750c3304668e54bd37)
(br 119
(k 9 15 0x50d6f1c628c2de9195e1826d86091130c28c61a5e1592743ecae85e9ca30454cae9962a661a2218632d2f0cb25e2a64bcc90d1865942b79821422bc274cb3152565c0a319e728d32c44bc6199a1255f45a45793a1972bc3e95230c57a22ae814254a4a6699224a2bcc5067c6798626d110c912533ca10c92bcc115d09924a13e314c3274698af09918650c54c61ade56c4946199e608619ca65aee4386d92f17d0e52be36c36c67aa6ae8fa2ba19e2ed531bc2fa38d690e357456c2bce33942944f88887b2a42a47295e33e4e8ae1966685d9820a119a57db30e3142a98ce61832465aa6152394339861766d932047aee1765bcaf0ce6ccc331e177177334c331e4f823c23c570de6198f2ee17a15d2d2c595217562ccd16f32e6093ea98a98cd0bc89f30428d8f0478a313ea999a338c5aee6785d463c67334316baad22d24e8334673052f495570548cb5d434c659ca0ac93a0deaa6ac97a0951bd2f5591595f45f56127ac09822b2142304b0b0266a4a0cd2a5410d33ec1595d46858749427ccd97755c28cab8bf8fe65862c24664aee9295e1623165e8c109f0918fa0fa3a58b2bcc909f162564cf44461c37e6d8c130e5189f0d793eab84f99e07f6cccb9961962f42466d9821963a4c918a57b02aea8e24a050992548bd1d2ae8ba85282a55308f30c1ec618a117a4bca35d436d87494cd0cd08f1866786197615d3346f4cf0c318f0a155ccf595530ac98629e28e2a6379422ee6199e518ab82f565302264a794630cdb304728728c12bd37)
(br 103
(br 155
(k 8 14 0x142255252bc314979892c2b18f3062a4a18a5482a4f3092952429da36c18f2bc979523a4bd5d42bc3141f45ccc098a54831451aee578508932e62bcb50af2f5250a111d24cf3011962daf54d7555d5d024d252f61b68caea07f12692ac666866973092ae6ae854aea4a8a916a33473d7324c5948516f0932e63f97a1464bcaf09292a2bc19ab295224a15eae97a3cd9d0930fe35e5784998a16a30c798af25e5084652518a26c2bcfb73c3cca392f5bc2de5089323d8105a98a1b65089b12515d07f1a753d8118d63c930a3126b98494ae94f2855710a4a8a395d0c34d455c9b2f4270a902a6aeaae508de2ca302468cd17a11e6285955726d2509b18a76831e5788f3145e96a4398214f3a4e5)
(br 163
(k 8 13 0x659525eaea4d458497afa5e8af19a17b3351119d1e6548e50ba8af2fa549960cbaae658314a13041425ca225a87986cccfb02659570e31425dd111bd5d0bb89a99754c979460bd44454888957304979360b91822a51125e32c9f3b45d411d5d4a932c74a82181574578c58c12fa0bc982aeb0216a17a3045ab1617a19660b02baa6a30212f2bcba96a126668574af2a42e64189b196152379826282f4a318a2e45784a9790ab9266296a2a45742393669a4a0498d32d454a4a302978b98d34445cc1ec9305c95324c67304fb)
(br 171
(k 9 17 0x23ccd0852225a820ca30cd26c3348f0c311e494a908f13e5a9a617619a2d49f0851961c6cb87b2a416a628cb28c18f65d252ba1a66693634623a335251772be65d5d09f30c8f5d432c2d45f13657829e3b49b15e1ed1111123c518ae8c33a42d45f4a532ce50d33462f2ba8c30b53942547c8c330431462cb50429f22a49e88d19a1b4c10a9346baa4a0c534c2d4e5085196284c15740bd0fa315751da5741da4d8c534ca90cb2bc314508d9b16509310a150c20cc50bd32d750950713146595e07a91e4a9a65a832d751652f217aac8468a92beae8aeaea2ba2a49b28426d311252ea57432cb53141b4468234a91bc5a824d1d3e46191e6089885189b1f4478cb395970f517a3344bc888668bd3042342f4b51ca6598608f2ea2ea658e52d460b4618a054d971c4c12ea508850548b52848f18b0c3604bb83e9368886085098a32cf3574284578bb8664c09424d462aea5a8604668af2847195219a2a465c8d1964d45d5430af1966298217923c2f4579c611e629a6928ac9612e218a334508b5152c08495811523359909b0a13055d0a913632ce50c593e13e152508e330c9787189b5dd753b5af0c50af19932cb511133438d5d07c9a12e218f2d5530e35dd1917757c68d431532462a65a98a1da15368d2526c3e4cb5d4232659cabf90e0d32e424a578a1314284bd0711a60e2508e31721f247812a92a3a3b4c518d1f2286be93d0e32f42048e98ab485c8c50ada4accaba0a11c676876925314474f90e32f5752d42228c892a8613e284495435d469851a9e23213eba8d324a142a191e093494c53341d25e8b514a10623cae962254e504198617a214469651129294f08d0710931da3e48d0712f45f0bd20ca1034c854940cd114302928c32349f2845a91e0e21bc604634a19429282d4ae9424782858d0a15754f25411a4f86693d3e42d49289291a4a972095494474b50af32e23ca7aba3b4c530467)
(k 7 11 0x1815245f45aaca182b482d84f9c620c51847986668e509296518163ca10ae92a88846862aba10657479982182a195e13e668d303348f444e553c444d7aca2d257a4a2f2659410cb2927685a9753ec4444f9862be5eaca498cb5d45d45aad20249061026596a578c08c31692ca5a8ed3042ea769cacb86185a8e532c5949369c87))))
(k 7 16 0x36c2a46da4a18239437411d5d597594a932465824a65b2e608408599963145a465862acacb96a05e8a92ccc91bac3837460b0e7290e19231432575182395374bc2f2b4824ac9864ccf982ce8ceafeaea6ea382d21ca71aee97a9e0951523cc2d264b2616965c5d99630e728494a938d2f12551d57))))))))))
(br 114
(br 153
(br 133
(k 8 13 0x3a4ac9a62f434d4905a54f34c524ae98b5dc15e334d356557057c9c866ad6ac89ca9e2b23355736c618ae82bcdb56453d571865ba6e0675774e46756b4dd592bc5e89fa9232c5f44fc578c1113375591595dc3356355cc70c10bb50c5d4c689f957574d50c9a865682e657cad3042be609669c85b9431820ad3053953c18d57d691820b75a53f04eb1a1752b59316955c9c86589d13932656afaac8b485f5694e460a9e5c8b3864d431432e53f5141592ba60aae32c3045a460aae15d23cb48be85695e60a9e2cd3915757d1339c0638cd4fcd52bc2ae3353f2dc2ea355571754fcb90a199a32ca504695e11a5b8a519a11a3345b86694aab8639966084e4af96f5a42ae57caf1966098617f5745e42ae57aba608658c3614634a50d50a7146608609861ce19a2955731e5b8cb5a54f0c71864fc5d4e730e19639d4f514ef)
(br 137
(k 9 13 0x147055a9e624588c32ee9a8a796b2ee0ab0ab5ad471b6b79a614734d570db0dd0d55a46d8598c14d40f66d8ae9aaaf8518b58b34445dccb1772623755734d472fc2b251caf15717e618a70a49660a957c564565111aa8c95e6d8c74dc46467c34a3fb1e658d295d0931aaa58ad57c64ca595d3042142bc65aba09d32c32d5d34c5d4be85aaba32d5f0b4996574a955c2a44c5752fa10aac96610a6e9691692a5a51590d35a45e457c69ab2c68344698cb57c274af5d54b0c1060ace578b39662d2564c709a956a7b2616757c59d4f16755c59c65869aae57d7d0c10b39ba578b3966c9aba8880d31fc28a3f996b3b1e08f32626a16669b1eb395e2fc196c78bf5dc32c564ae860af29a8638c995eb385a4ae97d15e449a6a786997d55d3939c18e19331ca397a29651cac95e9a838caf57c30c63a9231215928e578bd6745158f292b585dcd3985524b482bce315d1526189b96626e5d8c75ec28e4985f97d39c718db176af828e6e8bcb2618e2cd7f574af8ae97953c5242f5751775755b4d5110bab121ceae86684dd1117a067234e730c63af62ba5641792ba61aee29c63a2263c2b2639872bc2eead8bb91e182bc8b339d354e4ff)
(br 119
(k 6 9 0x33e2bcc12d2498b70fb39c2ae7395eba843ad617f15e6a96b5142d6ac860aae2b25bb1613715d06a93ab4aaeac9860cb5fd4f)
(br 127
(k 9 14 0x2d2a18ba96e19530aa09792ea74816ed49d22721d22dd5d1775a4af06185dd7d4e451d692bd4367450c9c89cad2c7861861a9237aac8bbb1a0af51c73aba2722ee1b630d97296b48be8be8cd5ec30d85524654655971473355d0caa72296ae8aea7e0bf166ae8d117a2eebea92c495210e14a3345f84697a718c7137152234bb063b0a166c695d2fa7386247b0ad39c4c4a936d5f0cd1b60ab16634461ab21a219a7185e54b1a919aac986bb830d7715957ca76342c461866813aa5ad258c16a3fab261857966bb8608ac96930c2bcb339d7d50c286b19492be0c157d790a48bb986cc89c8bbb2abcab62be13a6745eab6ba82f4bb9892241ba2f47d06191a2c5776f423cc11472cc30c910dd2b6caaba9a8564be95d3041ce4c895374634ab304b491a2d256ab22d21769f8719ba0fe598fa292529a235a0a72ec59aee2c4cd1892ee2ee58d4909f966ac839cb357c2ad4f31c176bc8b196f1752c6bba925a4524525772e6ae86e96950c0c5ac66eafa5dcad8d2aba146b4a9e34a17e37273aee2eeb98614dd182a78b98c59975dd37564c32dd11)
(k 8 16 0x13f26e28e53cbf17b0ad51464cb91961ba2ec58cb3a8a53c1825e54f2ea29ea2b2628e57cb194f5a40dd2acd116635469aee2ce6aaeec697d182ac831ec9ab2ba82ceacb1a5f4bbad22fa6354505656764cb4a9e5c85a54f2be2ecc350c5d42ecba9722ba0dd2bcbb19617737a2dc65969574c35645743125e4c130c574cb53d57060afa2fabc8559855a436c608dd5743445d860ad2a1af61f463d672acdd18f08f57c1babea861ba5b9b61472be8c8ae91a598478ad08d167614b334d590688ad1821826e8ce9191a631ec98c6a8659ab2bb850cad09c95759c5d85da866eac60d356458c2b2aeace2b20b73165dd59375572bc2dcbf0dd1bd0c3a72695770b39baaeafa27216eae9821772faae860af2ad84657d16eb48374b76154f30c05ab1a64c8d0a9143634ad0c3375691430d35dccb98518d674af9950abb1a12a768dd695591930ad635792ea98a22738e3)))))
(br 156
(br 127
(br 99
(k 8 14 0x2ba57c7d13a0fa4c8cd15f15b2be4c94a17f30d590b73269faba2ba52d670ef26ab0861860aee16f4d46956448c598a5986af95e0af5742f56111356c16657abe26a5dd5921430eb394b2b657c930498e227e1fc20cbd126ba8b48bfaf62b256d9719730eaf97726c4c94f1da30d671f615abc8ac9669a8ad9de35e2bcaf8aca462f4b76042dc2e4609262260e22dcb333a4e82e55f042966374b726421c5b86e89f96603eb12898b756c9907b16e5c936738ad95f2ce3bc2bc1725789f8ee5b92a2de1725b94624c56c2dc2dd5f2542967794629c498e20b72542dcb315624c538fe0fa2d45695f17b2be3c85983497a5c8ad9824daca1351652de264ef52c33c6098664cb1af22f23bd6b060a1ab4866abaa785ec9933aac84d97957c2faa795d14f14a5695f0c30c32b4b759c15d4fd5f2cd11)
(k 9 18 0x36c6790e0bd33c54a6e0e361c748fb2dc14e33d9713b0bf4445e96e11117a618cf14ebd8ac93b2229a8888c11232f4ef5bc50c3ed59143226186919871fc5dc5483354357c286619de2dd691592be186a196a1593bc5653528c574cb89aacea2850ce7039d5d374ac97a2d2b3a8a2ceac8538b75bc9b8aeaee57c1cebba862ee286286568ac9bab295f2ba919860ee1c62b45988d59c538b726e66857438c898ab5adaf15948c5055f26e67af617932e57c61d3521c2be48cc315628d770c317f25ebd8a2a6a6245054359c5944683f9529b83d8db1821062f4dd17e7389187d8c33746796eb195e2b624669d351355dc4d49196e3bc48c30c2b48d0c34d42b4b719e2cd670b4ace538558ada46bb826d5b2ee7385e4738bd2caad873aba2bd375ec2d6bd95d13713b2cab397748d5f0d3ab605e952bd93559caf8b495f26a438918cf2dc2b45f9ceb1833489166304a0860ac21110a52dc2dce7126618cd13536d5b1231232ee66abe14e4d54561cbb05ecc10af38c598b71466e81432d59514e146a78b4aba8889b96b282574af05b96633a71abe2ba62458859d6b5952333c31eba9411da1955ecaf94e059ad2af8a357450cbdaca6684d94336d3f1790cf1760ee61a2208738c6d8c361c5040b1b3e3b85f4775a4a2af26185147790e1865a97b61caf0cf1652fa778bd9460bcacabd95e9b82226186fda72862ad7b0ab2f62a4cf22c30c14abc9c65047d87188d0b2af2a182facf98633d351b4af057857a6abd8bdabe2a4bb04791119e2ac8b141060af2618609f6578549412ed690bd95ea2ace08b2ac3046d95e2ec5146ac6acaf5a4304bb169614356579ba1122ed7718756cc339d4b))
(br 137
(k 8 14 0x304528d395726cdb02f4abafe5bd0b4dc2f4d30bd90b38c1b69a8d315d42c36c9bade63863ace0db4dc1861bc6da6e14ec7a16ab95e1a65f8a58a70a72bc29cd30d78d35aca998e0a318153d0b15358ca5826d7331c2faa78bead62d6aeaf69b852d652f653c1365ed4f1a65751114b32d7703028898e0559a6c996b2bd4f05f56b53d7b59ccf03e99e29c33cbb1571865785ad450af53d7b18e0cb29c2ae658ab98629e6795e2ec1af294b999d55c0b6b585596aad8b296663a169780b5434aba9e30e2ae5a54f2ce478539f22cc53ccf34c5141ed5d186b38acafebd8a2b0e2ceb18698b518730d4b1632ce9789a84793558c33c6e86e93514e6189b5ec182b1a1621a1f2479a6a785c8c117e1866e8574dd26c3e4d355caf05e9022e42e453c9d1360c153cbb8b3ab60cf53d9323d350b542c2ae57855c9b56c608b326433cd331ce7)
(br 133
(br 102
(k 8 13 0xd30459c61772bcc34dc30e13f38c7d1665785b9869789b84dca31aca18caa1a1463e93613661aae2cc1122a47d16b18659aee0b71f426c578ee0fa4295a6782ec518af06096ec391619e2ec5785189f9362e4b71f4136608ad16e157224a330cef17909d1f43c8b30a2af2196116b28f2568b105e8b722c515412e4c717b18b176bb8afa5e2ee57cc726e2e62fa2ee57c7b0ce8fa50c893bc9b8608890f2214cf0bc8f263aae14a08918257ab255c584655431956756516533aae93b4fc5e48683057b11615e67860946ab93f53c5d4ae96513f08555ccf34ca7)
(br 97
(k 8 11 0x5796e15e5cc6755731c2ae57a9e9b8a294f0af5bc5d8bb8b758c2eca70cb0a52dc0c120caf2be4785194eab8ab8b9ac663a5e18755c55c304bd53c196b7ab216f1dc499160775dcab9761352c45ecad15f06d5f5575dc5145196e608b08b10c15dc5bad22ee4dd232bc28ab79572ee639de254548b509e9d25284591aab85898e2ae698a53a43888914a5388b12a6085388928c4dca795a14a4dc22d4f2ae4695e07d55c5284dd812aea797a08d14e5784195f2e61fd7732ccf)
(k 9 16 0x36c2f253d570abafa5e99e0a355ccb05e8cb53ca70cea5e6389f85b845873873976a28a294667aae19e3bcc726c1964fce714a0cb2947793f2dd3b0609aa1de5b8ab862d5714e65c56ad61aa2ae5aaba678ab8fb0c15ac182ababa17733cb54dc2d435423cc15747d9ce30634c11e34ac60e734c58c6999e15a658be9633058109b9b616e4dccf08919e7384187732c39cd36ac33c61cd9983614bd85a4b758c58d3516319e0c095a6798734d7d63c05296267a1a19e1463e99e5b8db0678fa658a19822f57d0679a611233ce3182aeaaea784dc5289ea7e7d8b504fcb795a7d86753f4342cc52ad64c819758d3f2be5bcbe9f66084c89533a0b31342ccbd957254c1574c7053d2f55c2dcab8b334c5e839d5916e6a85b9829d827a16a29d7d33cc383e867b3abc81ce3e99eae86798eab84486397708b55cc13bc2fa6785f4cf55c2b5810cf39d4f0b195732c678c717315762d6b0cf53c305871f697a8a5781dc2ae6da6e1b65395e0d30e958c34d591b69f853aae0568b4a1a2f42f4db6153f2ae3054f15914f55d372dc3544ed3f09e9aaab85197b32c5d9de15e1872ec8915f2cc2d45698227636c7f029c434af17c9d89d96a6a8a196e16e598c14fc57c2ae47a9e29e2dc59a7e699ce25e57c1f6b189e97d57ce7137049a5eb1ae605a96b58d3d0db13f2dcad17ab28434645635ac13f5650d6543057955c264294b516b565770e725e55d4531cb9)))
(k 9 16 0x24c4fc31c6186396ea78c0a5e5782fc69a7e9d81123495a2d457ca99522be4c855cd3152ba85a9a6624aea7e27ec289f8f61361a631c6d8be59c1363dafa11259cc35a41b63f89f9a6ad97213f1f65682a87f065af617d3ed5f26c13a24cc715e5b82aeca94e699720b72e42ea5f55f2b4c301aa4dabe50c27eca9a65c857c8930cb5057cb92d4ab826c3f8af57cc705dd5f58cc313f15e32c6e8498b3172638c35ec995645f4286448b517e33caf16e1320dd264af31c112578c72e416a2ae478c9ab6214274b72e40812d48919e57824c449720449722bdd50af605950cf5f4ad34d4f12f0bb55c56c7f0bd98636c264dd2bc3543549b4fc57c15a4d8b74fc4fcaf13f2ccd34ece7060aba2ba4c8b505b95615657c930c719e4da9e0ab53d430ad34c574609662ce2f618e67c57ace2f69794358c1baacaae13555c5b820d7b2d226a368569852d4af0b713663a9e6182f617d2b56f2ae6189d0af2ae5e9122ee30c990c31775f45dced0c3574c10a31c62ae18233ca31772bc28c368c29323021a4c15e4224518fa6182d2618cf5f54353c2bcb793f2ae16e5dcbd8b48c155cc316917d50c9f9a69d9de3351105745f97215d2dc59d5704c96eac95e334e303357738cc70af9862be57830d590c32dce34dc30c32ced0b92f608f2bcc71f606aaee578b709917263aba17a0faae99a19f1c10a365c28d3521c2544c98e18e4eade52c15a3ecc716e18e5785e93abd986ac85a4af1a615e186bd86997b0d31fd5d0b74fd774ecef0618b793719a574ef0812bd5933d23))))
(br 159
(br 127
(k 9 17 0x18931c9b0c13025a45dc9dbae5948315b2ded7b4a3ae6bd7b1811b32bd87099176344e70cf0b331c59d7b146b996e0b998131cb30d138d5f0af8cf5cc5d4bdacab581a214156cb331c718a30499a25d96e15e2ec2ecb7182334a94bc2be28ccf19305595e604b298e4d89d86795e5b8e30b72ece9024cc9857ca59c6b380ce71932bb95e1ce5585a4e729c1567387195e5b9a215e668579730b19935dcb395667a860cd38c5982cccf0cf2bd670678b3aba2ce6386255d2d2594bb5acc1016caf3445a96e16733c594c118eba830a66cce97aac8678419562ec5b83ec832be5e86396ab285b82ed6b30263a922920fb16a63aca33d753a52304d8a93445742142dd5d16a3f8378b52a4cf07f3345a4bd8c116a3981245387d14f2dc5a99e334a307793229c2dc6345b90a16e6685baba5984c84295f15f574b59664d98e1a20f65ac3126394726e18ecbb264d8a785748d3440e753c610931065a98e29c304639325b8598cd1652ba689522ce0c78fe68868b061a2539cea18638bd18209912a63aba31a2b4ae9a27795617a53c4c86694e2ba19a538678a75944c95234e59ca7853b2aa18538a796b26cc736c1935ad370a936c0f24d8ef31c1de2ccc726411e26cb52dc31ca70a733461c6c4ae975177634b49061061065889b91a2ac4dc634832dc2dc9360c3165b85ba6eb18bd95f2ccd12ed11)
(br 119
(k 9 21 0x674674b0a921c634d5728624628c69a3e2d21a2abb1a2d60835ad0b10b2865b9235942c2608d55742c2579570af594ba82b4af6342ee4f4ba98e18ec69372ae1a618e55aeec995e3261a65c8e36042bcbb5ac2b463414764cd514339cad07d2dcaf6541aa34cbd09190b1cec98bba86579f62ae768608bd1320c71f4688ba9322ea609aa07d31cab96e3a45caba06896b6756110b55c18e28c538af1f4d507d2b42dcab8a750ccd5641ceb08698a315eae851842ca31c6ae8d355c55d6b30a1aa1653056b3ec1aa33467aae444b28fa18e28c594ab0ab146578d33a439cab85585596eb2861cb70558b7635770acb1a7395ea1a9e0d51f61f59d15f2ea1c664d6b2b2604302d699d5a45ad65159634bd27a17a294694c13027688892f16e2ea6a8d327433c5b99a98838cb98bb5dc3342ba5b84999abf8b28acaeac985dd5d55cd5057547176ab98330433c1465baba74869a864bc156579575ac55c6081cd871f65ac5a55d14f2d6b79aa1365d84d99e2ea30eb5853a861871f453aae66a16a282ba1aa64d0b2dc1410c229c6896e0b7244b910e6a8b0982558888538919f66a97e3985b8738832e62e6498344a7956c9855a466a8bf2ae1566095e0429aa579c616e10b345572ec1762dd6116b3542ed2f0e3176ab99a28e14e21d6b16b2ba7485759308715d51c57ad623e1629894e8882f458a223555734d3b)
(br 133
(br 102
(k 7 12 0xd515a29caf0af1572c2c394697829caba3e2ca504ae88f8a326c61ca70ad2bcb736c2ca2d2bbb2ac597716559d4f17761c14e868b32cea0853abab096e14e17716761c6558b0771262d242a9e538b08c599d5a4ba9a207712653aba5baae698558a08d12dc584ad15d14e6a82dc7955cc71610a355c354518ad5ac5ac4495e1461592bd372be10a2bcab9a60c74dcaf8d3574a70af18228c2bc635652b426e518ab9a653a9e15a28cb192f504cf)
(br 157
(k 7 11 0x518af0b48b2952574d10aeaaec3857857aba6a96e71816a538ad051a1a568a71875756717c574e904c8a7584b31932c229e435572bc165435571576242b4594bd167635612e4b734c2c615e2ce538b3167166274b934cb701a6689221065c96e26d570a715720c4d8b31575642c6564731592cd7f354e7)
(k 9 16 0x15a2caa096e698344345652dce31b63025ac97827a434d12145aaae25e5d98e18d1a22b56108695e3ec5a9aa1a22dc6da862c24f4c139c18d3545689e982738568b9184b48429226a86787185399e122639aab58654489aa5a84f5bf1c6c69aa5d44c86a8912b4d10cf1b61934f4d130431a6396b2ea3a4a19f630a11a55d9d1d221a674308309d2344b484a8bfa1a19e31d9d24423cc13555d2bc4342b4869722645a413286b1a2f621ac6ac26541c350c612b431a435952c255cb934439c63b461222d44c84d8ce895344d50913a455cc1574b715703a4cf5ac6887d98209e923674c131cca95e01224190a688ad1d23044c95e5b94aac85c8a198139c6142f40e65e8a336d8d0e302647359420d8d11f28cdb0850c6ac2595810c6a1aab9a65c839cc08e64d96e30a1572158d33c38c47873a1a31ab586798207197733c6dafe1c6ae8b796530230eae831aae9c6bf96e1654dd6b3a434ab28c39ad60416ec3a1a16f61cc0b1a30eae8e75841d23058d21a34a60436cc088f8e921a698689b512a1c634d0d6958d2146fc6cce31b332e366c58d99231c6bb9872dc60abaab8b085b8868d497a6dc850db5bd650e705b8e3634850b75bd6950caf53c2ae5d86796e1761766a8678538bb355930bb2dc3555739c3543557516b2ae6098e1572dc2dc2b4d347c2dca185d9aa7386052f2ae2ecc72e42dc5d82aec0a5e12f6056b31c2d655cc730455c559c333ca505b855ce934c34c739aa31c9d0b79aa2dc5d8c11a64685d8c69912cac98b59571d2c08c885a965604b4b0e9e86d8cf0b1b26738b598e14e31ce314130e53cb72b46045dd5703046998ece98b5ad5d2bd45)))
(br 125
(k 7 16 0x578585193125f858cb939c2322e56116b0b1ac26d93663898839d19564a2aea1a64c4a28bbad65fd3b2ee51d3b146428bb89da8eae8bb10e0a3214439190bd0c4a76ae9365c82d6af93634c912fc57c2ed1913b3262ec2b2c98bb5d44649dafe4d9ce1761a657d3131cd5048cc726caf811e6d9722bcd33a4276738bb13b2fc4c438d5f2bca2a5e063c499453442ce68ab230424cdb39c718d32bc47898857ab25386a8b90e729c579452ed43)
(br 113
(k 6 11 0x15d05b99e2fd4f0a7ab2acaaeb595d15d5dcd52862ea2ca5dd5705758917721ad2aaea7853c5b50cb72bc3a45f8698bf0bf2ec5ec3457f29e354af55d3b0d53340a553c2c4af55cc7)
(k 9 16 0x1360c7ac2c695d2cac984db061462ca624aba465b8b086696e05b972b28cd55cd302ce6ab1a2dd61161624614634b75041462fd890d50a3504b706ab4a1462e58929d5d0519612dc5f8584b729d650a7222b4a7629e504769730a716529e5b85959355d8905ba9ecb8ab9522ae16555d4f16531a5d5411da69a620ad59ca78175354832dc54b2e55c55c336579d269a8a1b131ab28b72d214f5954550c0ad2a45d85d9aaa18286c995aba8a18bb2dcab8558c99a652c52d6918369434c2b4d10489a26a84a89110a5b8c0932ca82cc69b1a14310d34d93099605952d42c6232c98c99632dc64d67444bf82dcd355d5d30631c67a2221418364ca19366a8a198206b286c196e28613629d9314360cdb09916e19e5683550d29cd353c2cec98ac854aeea18ba9821a6aba8a5786e8b19763440a734a69a1a1a6599221a234caf0bf9362c25982dc9134c4345995e2fe5d9aa3042bc5da5e1061764d81aa8694e69aae9d82b4539762ac2a4b30524b529c6a9a616616e14e6db122ae0c495a5a8ab8abb0e53a226985d4b305aa2235429cad34d5f0bb9871da14ea79a6a19220b329c167444a715a698a18b50244d515a539a6ca8afa8218d2caa1a9e5785a8d89691762c45a429d75244d502ea5a9aa5daae1aa057aca1526257505b96ab4a1a37464cad65450c5ba9e889369886382c6ae8b34649798205756329e29e0fab1b262ccdb584b72ae1660ad53cdb09116336c99182a185985995e0e68c8514b195a16aa1976286af81935d50d1cca595d1764d816c851221265796e6a8868b72ba0a702554f12629c5f2dd1f0b72cd610931a210d2dc9e94e2962b253ca71a256864cad0d5564b5048b1a4f49950c24c53c8314e0c394e8695d16a6a89955cd32e4e7))))))
(br 165
(br 99
(k 9 18 0x25e1232bc48c488c30af3044eb52a7839c6d8e353d8108f949614bc897b021ce30c504db1f6baa621f638ca507b0af3a4265113fc14ac486798911f13153d110d557c44c61aae08f17547d31098a3e262af8f6262a799673824d5f0c3069d754c58928a8f9b617316ad38d38d7b0eb087494f2eec98a39774442b28899b5fc12317a6eb4e28d870bc9068f9d213114ad3a222ba2fa5a5115fc2ba88aeec488f81c4d1b4e48ce90934455f3fc03d9feb0989304bf86087b3a4fb26c29e2bc2bccf38c5bc1892ae379aa0de2bcb148c5bcab0acab66185dd4f33d131671474443555f04da6233d5713132ca79ce1d258cab81b46793655d450db28a33caf1721892ea55c4e9861b62ea739022c42bc5c92698a3e6985bd470ad0c31625e8bc8dd0b12d417a7f83e99e5cd5d05197f3fcc344c7d8624bd1895254f3a419e2ce738ae84c8b5604b78ce8bd5d54744c4dcc30ae9ce1cec08e353c11c5e4831a2574604dd0ceaba5e49b3fd110a51ceaba6a19615333c2ba67a8e0d351d6f15328ebf857415a889655dccf2c2a785fd4732c48ca3aae8991f0584c9aca0ad3554547cdb036d4f304fb4645d4bf8ab2ae29432d77051c73982295592bc4bc73860ab25c8ac8a98baa5e55dbd0b7a2255c97aca159594deb022ae37a1822957944577159302222bbaf66186787b0cf20ccd0c102d982518418b484aafe6185689928c0d6519821562ee6194a8884186095b2ee618a54bcff17f0c15d42eeac9692ea888ad9694bc1da30d7b55c17aa08a50c13b4cb4c464c0d6618c999e3a460d6128c30c718a35fc6592f0c30379466792f55d4f0c32f21fe5dc47cb797730d7507faf2c982f59353c15d0af5e5595d42f2baa62312a79aa2622f2ac94f32c2bc53c5656f30c0c3275754c51148cef)
(br 87
(k 9 15 0x20498af228655d4f15951c19363d670b5444658b11aaaea8e15d196a3abe898988a3aba28e0cb5156750451d871891a6ab8bea86df8cf10e60cafa9e8f8af9f615d29e29ebd8bc9472d4cf1f630c6da6e28a0a3564355451ec5053115917f2ae749571b95f44399f1c688aee4dcc306aaee262a39562ba2babf9430bca22438888b2a8618621d6953c33e6354f61c5d45655d51d233bc13114f2cabb85d4a51b35f58726e619453ec658cf4bc2cebd8b3abe3bc4c4376619ba17b30ca39822ce5eccf1311821866eb0e18233d930dd19e9b86197b5dce91670cf19317b33d6717b2ce6089aa8e28eb4af20ef30c09b5e58d2f6688b55dc374186448519babb8b38773042cec997f33c57c870cd0b133d47574294608a317f31a28cdd1674c4c9b0e8882ec4dcc32a52f03ec3b8ce1af19c182b48776fc6b01dd795bc5730c132224d128237a3457916a2e430ccd38c30ccf048ce35e46d8b48919652d2bc94530c594b09693eca0acea19fe175344598c3046ad22354315261824d6934456424d4f34c8995a0ac986bb8ac9ba4c86892f1432b5612ae1361132ced09592cc166acb26166c29770b315d44ca7ad212629e5c8914c4d5059abe15257d573041595f5691612b22b2b29695ec5841ad596341ba2f9932ee2cc98b0e16661cb49772625a8bd9692ee0fa565930dd0cf0993747d62c0d362ccb936868448c110d5dc8f15f19d564b30b359d5d0d10c09592b4c10ad05696a3e99e18626c634ad4c4304305592cd7906e9561262d233cab34411a558ad2ba608db077ad23749886ac6b5dc4d4cf30d4f444e7)
(br 127
(k 8 13 0x672c51116a1524d4678679de1a2262609ce5589b053c8f4444d42a49a95f6ed672ca2f4888ce2a473b4e1de5ed2f056c8f1314bce761c11e0f623d5b444d38ada5e9b9865e4ae88d15226d1125e061b1a1635e5350cf5ed114dc18d16a88888abec392f21c2c260ace182045986568339363051139cbb08888f1651794447730c1862f47719e71a86061a2233d7713728e1dc16f1dcc317733d1107709b15a889753053506194f5dc23ea399e1112c267a6ebd8c393725e58429e5dccf28e61d113bca3)
(k 9 19 0xc30c31da9889890e19aa38b3869aaea78a78569d208f5751117b2ec48c326334beaba196444b511119676a8e2ea1351895e54f445770bab2e4442ee88a325ed3728d1323e23e3b45054f1a628a5d9b61aa0d52ec4442ccbb33c6d8ab05684996aaf9962441968884451f2ec2ed5726d3104bc8d1670eea195a26a2a51111126c2a42fa624688f2b4548b357c57c9a8a293115f5d4a932c57cc1169196c48bd95f58433cc48c0a9e19f23c9b12f5ed1122c22c1ba4c48b08b33c9b55cc308f9524d4ab859c6f50c514b18a94bc16ab1abe5c811e8fa222862b68f97217931a8885a51f0868ad2d55f5d5310a18c357d590c993632c61867a86a286582fab49262ac67a86a782d46a8cb4c4618b955cd308891e32c33d670cf96a30d57056c4c91e888cb2ae30d5f0cf08f55d4f44ce705692f14a33ca788732c33d2309b39c32ce305655f55c1bc2faa7aae978af8a79314bd870a7a222625489d15b2b2569ce29e9b9860cf1ce98857d5713139cc30cf1ce2ae61a8a0bd8da5a4ab986bb9760e730c30c67a9e08b1dc438e74c4a29562ae2de3342b4668ab5dc244b917955d590a3957354748cb51455ca1a9e1aa50c748768c318d61d11061b0e53cbcaae989a614130e30d7513713730c3a4ba830579445770bc98654d570cd51d590c7b2e0cb5d57717755c47caba8e18730d2f51425e438c58c5aeaa3876aae25e1dc61c8730c186438888ee1da659575dd310cf1862ca2faaba5e0ab18621d870e90874457748d4f28cef))))
(br 171
(k 9 15 0x6696e2a4cf0b730428ca994a16e2f25ccc095d30457461cc11523889d30c33cc986698219ab79aa16e3542346e8b9304604274a90af1ba2ecc10dd09911a60aba6184e860aba2e4cb39c2ba6a85cccf15e32c334d35dc28c50c14e419462bd772dc2e651a5e2fa0d534c1d269afa05296e5d8d320c304aeb0e26a2bc69ae6bb9860832e6518679a62ec2747698119a61aa61320c121cb914a274548645732bc4d45193628e5b8c9a8615e099374c3172334549a66da3e04988d304304a939c0b939ca3a320db574d331c32c4c4d51825fa2602ba5794e2e4c11ba7385ccb70b732c0e90a7264dd30c669a61820a5302574668d316e65aee5785c8dd0b996e5286e98263a3e1aa32c1d2528c119a2ecaf0e32dc1872e6bb95e618ce8dd0c39912e652aee17d59cc131d2f0c714629461861c3a4bb1465ccc30bb146658669aa14a63aee2e62e6ae851b0e2e650c8b29e3862bac38578c7176d78bdae6619827781dc8b1432bc5182bc3bafa2fa659862de18658cbb0d5182668668589762d59114631619ab195e14a669161766183b83b9764d8a70a728c47c29ccd17d574c096f2bdc320c1aa668910d530cd307716b1860ee5297614a0ee45826d4f2dc5a90616e698c706696b20c1767488330c32cb51a657b5e0d526ce70a914a1165b8b50b71825385298e14e6185acae9063265389b2bc5bcae8a732d7333d0b)
(br 105
(k 7 15 0xa384ecb9a8e0cd42ccf3541125bcd53bc60433d47059a8e15e15e6da3e0af47cb719ec98ef3a432c354e71671aa2dc26c7394719e4d9aa16e33ca395ec9856b022a430c5399a13139ccb47c2bc29cc317e23e5b84c51f31c67ade0d547c335470cf5bc659deba82a4cf2de0b29b65396919e1863b467aee2de5b8e747d43)
(br 99
(k 8 14 0x5bc61c2bc8fade9a8b994133651d7b0cf3bc13520cdd182264a99f61fe51ca99de33c2b45b85e53526cdb47c20c518db28e14f66c58a6a0dd2dc7f9475ec779772bd9306d96e28e28e5b8cd9475ec15e44c2ec9b2b44e8cd1328cafe6a842c73a3e51c7788f88faf63bcbb9d26041f68f8cf09d05b95e569fe3bd930ef32e14a1b68f91332c85ade1932f642cb78659de5698215a09b16e5da3e216668a99de1dea38a38ef5bcd55d418153c53ccb4d4594ff06aaee304ef5ac2d254cef22633664c61d650b496b64c5956f5cc644b98c3a3eb18c98baa8230e47c182c3aca2ac604b7ae6618539963025cc24d875ad6742d2f)
(k 9 17 0x21651c32c30e618ee77864cfb0c32161f65b85b88736d6f47c0bf4d47785bac6749fe0fb65cbd85b96314e85a5e1472eec08ff0e311333c304e7196b384bd931de0609f633d9347c64cff59459ca397756429e50c979ce3fc29e609de25e618bb8ef32c7304f56b1ba608b39652d642cc34bc39ccf2b45b84d56750c5047796b23e51ccb2a447c0835dcc316e2e6a39de2d65dccf0b399e898e31fe668608b59aa0c164ce95741baa18182a19ce5ad4f030d7730e858e74bc3a4ff04bc5dc66a86619fe0b742ccf1f68fac60c13543a45dd430832dc30c20d773bd1f19633c17e8f9b61d2152978bf19616553c31e55a8e1732a52f33d130e904e96e5ed2f1de50cfb050cef5dc678354cb1f661d2f077aea14a305430619963052f0a0a5e50ccf2dd0b5bcaf14315e32c59c738b74bc16a35430d4325e7385d4cb15e12f30ce72dc2dcfb47c2dcff030d6b3a4ba828664caf59ce70d7aee44c538ca90b59c2eea49673ec73a5e14e7f85b819cb30c125eb19ce35e39ccf1de3fc2cc498b70b71ceb19f61cea1a3ebd82bc30d6742c2bcfb07daee2865b9de2863bc50cc30a736c5f88592f3ed1f08faf615e9a9feb78b594301fc2ccaf50c5bace7383bc57a1639d2f0c99ce4bc858979de1aa42cdb16350d1f0e902dd6718297af65acff61cbb))))))))
(br 153
(br 105
(br 131
(br 119
(k 8 13 0xa92d257432c272574b908d146668669622f82e429cf555c2e49319ac594652454b024995211a66ad22dea286aab22b29c85ecd511aae95e7985749318b4c430e499ea33553023c4c4479525c8be17611e5cb160bb2bac58cf89317c910a90a92aeb4818a2f58f4e455cbb5642faa3aba579ce15b63c19aa487a8ac95eb78b5aba0cd28acf96f56cf313116f63d53173066a7e6dc57ad662c604989592da514c5ade2b25155d51c87019aa49455acae95969c5adbf14917a21d5317d0bca72a996f19a09caa64997d5a4b68479535ac28a5481dd6b3354961c2744485b423c9d2255d1312a41ce1bca96442a62b99a0cd5653955cc3)
(br 116
(k 8 13 0xb5a92186ac8988bb1596058d13118d44c5245256f149604ad5d42de0b716ab79863025c8912b4292438439130952e5810b75bc9d09d040976ca8921e42ec9116ab781461e83b976b795a0ceaf64e8bd95a2d5812bd450c68468b90b92b4e763c2745696307c8dd15aa2b1e16e2342ee558e716e4eab25782bc4eab2aba7216e5ac12a61aee0c31ce60ab209c8ab1396749d30218448ab22d4af0354952bc6082bc952d416a5792215e5cc39c9f92a2f6c0972a28578618ab5bcd485596f0ab28e39caf59c51cb744d5d)
(br 122
(br 159
(k 7 9 0x16d2ea6043e4a91691672a49305496d21c2e58104391e6686687cad26045a4ab9672a4af3cc62cb4967047b1eb19b3152bab16614cead22ce355450af3356b0cd0d519aa29755650b0bb0c69764e8599471765a8578c68dfada3e58f2a4e7)
(k 9 16 0x1571671772aec08548a497ad28ab9772ed750bb0951352ecb91672a54518d156292565770bb8ab5d5471452b27999a0a29724e81849909524cb50992b4558bd09905f24c3682e4872745148d1492ac54cb49492f4a91771672ae858872ec5dc798645592ce61cab0bb8873cc5eaa66685e8e7ab22b262c54dcf30eb48628a997a335670bd02a5132eec6af2ab8614a997a335634e58f23c39c5ac73ace0b5aea6054909d5641aa2a5a51756045acbb5144d426473ab258d395dc32cb48b519a2ec5dc79a72ab8a28b596a2ee3544699a17564465952a386698116d19d5f45b58151ca0888a720cd0996045dd3959d450cd0a1af6a28334ab09530c73a72acb7e3922d6565a53022925142f5a50cb605751492d450c1022356b514ac84388d08d1aa55a8e66b3e0875f5692ce2ad472865245d8b50ab1632ce5a4a90a9286d2a8a0993e428e499ce132a2831aab9f24385497a0a959cab60429251cf91692341e4d521666839ca28930cd2ad6708117aac839c6f1bab1a72c795e0b5192a98a28cd3542a4b485a854ad22b29c97554c6058d2f45144e4cd2ea524a18ce9892eaad86695b28228a604baa92b5823c35487334548354cd15257a8e5586482ae5ea2658c2f4b51453546491e09123cab0bd1522ac5f0bd157334568b52ee33617cbb9561632d4c91fc524515632725045e44a99d55caf42c02f956bb8fe18a518a70668c52ac314a313929c5490e15963c2d8a49530cd272acaee2b2cf91e18f16a478a762c3545a4ab96a2444e9391520811f247846912668b49592726295e7985682d43890e4a859c4392a3789c8cd16a15a314a91dc19c4185a8a928a4e4df8de106234448b48a32557708d13216a4a8bb8de3b8cd96b21caf13916b2a66694e13a13aa98564d55141bc5ad57222324b50d10ceab2448c93348f30d6f))
(k 9 16 0xab3345b82dcb594759caf16928a2de9c9861573021392746085693913aa2855ca967cb72ce5f4c094533e17a9cac628a58d5d2e42a45c8bd1562f47c95716e59ca91811842faab95b10b58d3963c2e55d44c16aab8aeaee6191e2b2604322a094916951c5d5572a413ade97b5743445ecd55142c6628574c523458c59d592f4166ac8bd2b53915d062abab195715d1845745ea725a95e0bd1690ad58cb518d305310a9176a28568bd04a8ad58cb69762da18d2dd6328a5497214566c58da75753f39c3142a55d1573045a8a38a395e31e5bd530a317e11a28caf55c2bccb061c8f16b50d75302a485f8a304397e18a5187f4445bccb1435245bc19254a221dc4458f23c2da59d751755242a55d2720813155716929255d432bd77334182ae8ae93a0c1222b79862de2e53914309d57430a0e24093a2e5392bc16e30d110ab09d32d8f0a355c28c50c5dc8f2b5491392bccd56431e6046696f17c23c1fc478bf335770e762c2ce2ce9f9ce27e5bc5a99a2de6590e30c3542c4499522d4568cd0cd1522b45a85a9aa4786e8a90ad10266a8657a8a06495a2da6286091a5482e54514715eb49532b231aab93a29255c6585488109d1526588915a57830ca92fccd4c4f3))))
(br 119
(k 9 18 0x23a1d2a7821c5797318118b55cb99228e8738ab9813cd4f4fc4744744955d4fc7c851ccb4c4a90b59aa31653c61a4a0a79f211e7a8b115d314f31735acba845aae8e8f516f4c47c9aa0a3af69899650c62c628af0a798b4fc64a3a17aac848823cbd22423cbb15a7aa4a4e8438a198623a5783e51d2e455ca595f1574fca39433d43cd312a56916f0f90f9316b79315ac15e4c56f5d45ac51cd519d1ce79a7e50d450b49aa27e92857c5b45ad8d1532beba90e6a82bea79535a52514f13f21cf361c12657ccb14f2b61f2bc9e61b62da186a184fb1644a4a1b6262a996b09f57c18b5a48963cd555c08523caf10e3cc9885791253c5ac5e4d51e650d6917529e7ca8e668b794f09d04e99d2f4f504e9863542f4f519a286a7912b4a722865bc50c2ec8f55c11e50d5f09d14629c24a3b8bc8d24f8d7afaabab204797930d5706d847986ab9875b42864fa8e17d5b48733417a61866cc355d4f0cb5149885b5572e4c1)
(br 115
(br 159
(k 8 13 0x2e4b69312862e4988ab9433d58d0c1286b685c8539822ae928b31e68ead20ed2da494a7474b505a9f25c8d116d2f575143514053b66c5aae28ad38d383b96e55d770a18de286304771672dc55c8758c16e50d692bcbb0564b544429e2cd252dc2d415e2f8c12dca29d211d0952bce918d2da254b906749d5a4c53cc2344745ead216a274b909d20c274c509d18a1726094eabb022ea5b459d452d22da2da5a43445c96e8eaae2ae1f2ad9673cc5240d1634569eab4a225485b8bb87487496e14f2dd2569cb91772bc17753ce90d10833a4304c547456cb982f92516ec58acace5caae19b56c53d770b93146cd673cd5d)
(br 167
(k 8 13 0x1122f5692622e255c55d59056b826140cb5f4b511d36a60aae50c2f463d8d0b523c4e8ad11c11cc15f4172304b391e182c5b0a92ad22fa684bb98f5154b09d04ead22fa5c45f56926a5b4c155c55ce916d1865c4b482d57d17a18a2dc52c8f5f4c282e48f63569274f906191e3142da5c982ada4ac08b49251d21aa3122c4449d204496a618478e92445ca4aad8b38c504392a2ac2dcc7116748b88cba2614e61856c8f2f2315690c33362f2beaee0e917c23d7d2ce5e4b955c27423c65cc71812faab90e18a23c9109d0b710e11e4e92a0a593a4796731cb9494c157435ab48c398f2b658c2f567614ae85a89f5dc2f45cafa2d25ec3a58508f09a93ac689a95a30abe8638bbaaeae84797a898ae8ae8ad31cb930416ab487a8ab94e15e6293a0915f4bd3e539)
(br 175
(k 8 15 0x2cc9898907c95b52d2516d55c50cc39ea4745f51315e5985d8b690a17d7354b4c44c42dd1d3e44c48e91317229661ab635616e1965e8ad2e4a9813e2d5311b476a221f2a1952166302bb95b0c2aee196ada961665493aba85a8b917a16a6a8b708e8cb16aa596d49431a5aa2235e2dac889d0b552d5705c91332c29618a98a222228991d23c23a65aae2dca90ba97d564b1854ada5dd435a45dc30d671d215928e2dd1d1752228982d48f2bcb357410eb68a5afa0b30932ea4785f52cab843a868e8bd8ac91250c1d255ca1a96574b530c09f5d54b0ad1962cc2dd4744452d5744c44cbb96311315d58d8d15a03490e4e8ad5f452cad8c6a868e8c68611751694754b08713a2eabc9772c6ae8569763f82a44291eb68152b6aa6152a195d09d1262cc988ad9852868ea962f972608438598ed26abb8f9056aee3225e82f4af2ee3b42f4b92cc2cd5b15d059aba5c8bd3055917d0be972608f958d39)
(k 9 13 0x5dca596917544c5d45d45c8b495d35e898ba9692ba889435dcc591e3161ea8885b86acb9aea65a264942a54327c5d43547984e8b744569079ad2c08928f352c5dd5d2bc262549450a3952578a2b0210e2bca29134e451c57aba0f35143e452d47315112a49cad25143a55d16657b7e1311ea658f31312bc5d4182a9898a96c0830454aeaa285dc890b929660aba47b3e1522a6302ac94b3049c85984784795229679ad22c65dc7c8b34e4f50b95144445d58105dde33663f85d4c2ac66cc2cd4573d391e303fb66659a752d13079ad20bd564599434e42cc89a962864e5452bd8f59c3e417c5b54305e912478c55a423ab4a62044952bb93923a2ee9885a93918231a5d4a944c2d415244ad22d29c87caee23a3025aa62578579132b63055d6bc262d28c10f926226260b021f23029895e11330457aba1112a452cbc9752fa152b69822222e4d78f92ee0c15b4baa6256d810898c356c0952e55915b47489982ae91ecf823ca91f2292c0823cf918b2f25a83d4892a444c24a4748f62c44d6733aa5ad21130f5226c0ad2ad85c82f4f93d43e4c6a269c82555902555923c9d14b2721f24e44e567634baa260a92e56d0c5ad2316ba96d474c163d57))))
(k 9 15 0xba82f57521c10e5fa3a0b72fcb90af05d5772e4604cea8a16d2a53108715e6697e798888cb15d4448718233471ad60cb0cb5ad6f31c0e32fc66a224f8262768c11ba36cbf55c5386e82ccc715636d6b0cb5d41b663aae5786e84c4ed1b63745997e5ba2612505baeeab82ee60a269c83043058162498939048aba17d2e25b4bba3a23a66cbb97260830c2751d305691a53021713058d4c5573ccc753c21c1d2438444b911e6d98e0db23c5195e1812ba524e90ce99a2e43e4af55c5f87a96b2ae63a1638c2e42145495e09f5dccd16f2b633433577292438669872d6a38548d99472d65dd811772b288ace04fa62ad866b2210d214b88cd53c31a435915dc3356d16b59d570c123a5144342ba604bb93a2a5572225c82e5812ee63c16a428a92baab85c82a5315dd1124410e53d811b344431ea7aae22255d7733465c53d870605670c0ace47b662ba50c54b2ebb8a494f0cd2deb3af632eab8a28cd0cd55c334a298153d8f2bcb70f5222304a287a981043b0224c7a96a10e608c21ea1d2324af17223a3d56f11d0b53d45cb0215e3d4474bbb02a284c48eaae6090a2ee1ea5b48e9451b45b421cb9304a90af28a2b665c498af4742ee366cb96755d4f574c73cd3f))))
(br 119
(br 131
(k 9 16 0x2ba0c6ab2468ad8a4b0e2bc9f15b2c4ff18d1492c56b0b11470b12bcb719b21c62c5b93e06909c97a46ab227c2bd470cd88d674ba8a1524589fe5181ecbf54c514b98578b726e0b72bd6f05bd372bd8f06089f4dca10c75cd590a354c0a56347316216d63c5ac2855914ac695e31d5742c27c1fca116d142519490ac94908b13eabb366a89f2de2f22d2c8a8e1395e42859155c51d6d16b1aa2f6ba957524ae9062fa1125ad4961c1cc5197e5782ae50b662bc20cff31c61c5796e79816e67d6f31e51c3048720c146cf85b8e613a4388b2fc564b58d78bf162a38a38798d510eb5a9228e2b2858a3ad6ab95e28a1825d54731e0af51d831475ad7332c5740a327c15c67c9f20d9b17e5cd570beafead86385157f2bd6b15754c5ac564ab8df95e5aca497e2b22fa3022fd6b525af0a4ab617a525592aecd85d460ab2b9860aa6b78a48ba8b7851aae7982f4b9aea2b5cf0433045ac27d576345d4c716b18e57ab29b8ba850a8a5b452423c3baea5b429c5785791ea2ad65a42fa4faae09d2fd5361cc3)
(br 159
(k 7 11 0x2ec579730bf51c9ba8e57c8f2bc57c62d4729c42cc735421c5cca750c18e5d4bd29211e579432dc15e15e6d828d8b51caf9aa17362c6d89b98742c2bd5f2dc28c15e2dd8d29e62d0b14f36cc155c19b2dab8aae0c69b6b686356d16d604bb57c16e2daaf9761712dca39462fe5ccdb5752504986cd87106ab96e0932924195731c20ca386285b906ab95e33a2d6ab9492fcf3)
(k 9 21 0x7982ec528c75a4b8a4a0c310eb48c73542d2a18b496d55c53d252925b93904789f2b25298f18b27dd50c35c55710e2b25b8c70862f230eb6957052aae31d5957c2b547031d372a6524a528e2dd930f319f35405e94921cd530d870ff186639a716e55d5b0439573d4a38b718a10c55d8b3e42d2a398714b0c331d5f0a955d315d44946742c45e881152928c3865a8e5fcab973055cc35654311d3fc2ae61a9e1862161ea6194e2ae5bb1644816ee3ade18e2dd4f16b33654c66c9f55c31c618e3aeaaf86d8ba996a38f6b48799390a531c295872aead86a9451b163432d7d33a5d5310a78bb36c29ca30bd2922be53d5711d5ccb715716e619f24e82ae31cc35ac61c10b284a531c518529762165385296ec985ac858baabeab842d5715f30d8718721c3fc55d4f31c07b32d5f2e6216ab8ab849912c396e0cb112d994f51d6915715728e658c38c795f292ba96e33a514b68c3aea6aa621262ea6584f852986ab86188728c1dcbb15f29c10aab94f2b657c30caf8abb16ba9392dcf922c5d49c96b2ae09a5b426e52c611f25689b94b494a5030c5bade10a18a63abe53dc70c58afa86a7b0e0a796e654b118e21461c41b1e16e6a8f30c3a16b586a84298142d5f051a723559b17d2ea7c91d55c4743e4b597532c5e4b994f2da674d51e650d475a4634b69571472be10aabb3a2da6a8cd96f0ce96233a63a8e52c21663abebaa62578d38a1abe0af5642bc9cabe5b8858c30c995e5ba9e2be296142a990e15f2bc6186194ea78a78ee2864e4a295b2dd8709ca9e0bd2e2ba95d2fa33a6bd8d56537015eba9b6146b68c08a35752528610a2c56b0aea4a13eba9963cd470c085eaea30219636c4faeaa58579e628662cbcb1a3026755d5645c4c7a9e2161b614a27c574b894214a53a164284f94716e588cd9e6b6815e2dcf31628581b95a50b62c17285af22846296d53d7d55cc1)))
(br 127
(k 9 13 0x13f0929391eca0abe031d5b4e55f2a453c51d251462b56d28606d14a3044f98a1fc5faea3042ad4318e0ab5644fd5d1a52baa48932dc0ab524b710731d7b344126638db292838a494a2929faea53ca523c5fab611e9f90761c30c5b91628e5786d8af17e60ada798314c718615e5090730c41cbf30420eb695a2b218730d492dc2142dc4348395ebd8a490d1422bd6d0c10ae98257949314f314f1a5574acb0e2dca4863a8eb68b59862dd5d0b30bf51d6d2342ee59abe0b15a45098a8885658d10d57c2dd7d0b72be17b674af57456cae9529c8444b4ab222c22cc30b49594441fc57ae6524b728e0c34443057329253a866e82745d428cc15b428c5098a11a2dc8b0458c12ccbbabe5f8ca8b730e26e6083f949142bb8a485088d13ebd8ba96e3142c6bba868398618a2921ea5248d18a8395f0bd2dcbb0838929665495f0b32dc6298e7684f8929111fc2bc4948d51c1592352507b0b31471ec8d44427e2bd773cc770a7959494a70bd0c391e11ebb8ae8bb86453f29c7f2152509c91e1525695e16629c5788d2ee88abe09f94e14ec38bb93f51d251770a753c152b4846966a3a22b6853853a7e22c33e478850ab2be14aa58ee5785790e1752bd4750ce3)
(k 9 18 0x2843e4374af9c657a6e2ee51c3148c9b66383e4afa6e5b857455cae9814fc1dc9d0525774fd7515e0a51aa27d570ba96b5dcab95e0fe4c42d4af0b49a260854a7ea3ada5f8608608ae91608b564ae852aead2a6e08e93724c1ba8e8bf2ee5b48555c2d2bb85dc9b93eac8ceaba888baa929f80ab63c8337423d872bcb7038c774fc5780a117e8694aa782aec3aee9f8ba8498f52ae9f8af2a56d14f27e4dc4dc529a25b853ca514f2ba19b565750b129e475812da9f8baa620b48f534a9f8a526eba87913abb8af314c73cc0ae9baab96e1393e4af18e1821593746a817cf30a7b1e418d5020c853ccdd55cb705d5573cc2d27a9aa638bf4fd0b0c308d23c1426186191a5782bc6191a4f8ac98e07f5fc30c63aeeb788f16f18eb6a22063aee888bbafe4f827d1163c31c4786193e7a820c6193eab85b89f08b2f23f99613e2dc1627aada9f856511196073444b68b69966084fd6d524bf05790b22c116578cb17e468ac93e6a9e613e13e468c516e2d65785b41fd774445249f07d1061f4a4af6548ae98a11a11662ada2b22222dc7d27c564a49421062342ac418450fa4f85653915a45a86578518a195e15e4584f8af2dcc30731821fc4e8af2fcf31af2e62ac858b72da0fe1525783f97b27c15aa295d2725b85f8a295d2ae57adab383f8af28451c2ad5d2da6299618615e558b3ada639ba08d10e2ba08d13e55af6156b69531fccb1760f60cb5748d0cb27cb708d16e2ea18ad289f865982b69e65f85b89f2c608f2945b46293e18a2a4ab16f2dd7731c2a430ea186091a478235772da2ee0735dd8750c22cc52a64f84dd772dc3145b4a98b6aee548b72fcc33b507))))
(br 131
(br 122
(k 9 16 0xc29671c15e45a44fd67286548b387914518554c3bc9fab657c9d0a995b26a4e945235ad0910bca6a2a6c291a0ef54c30d571b330eaf9521322a657c9b1536149d050cb3986c38235572a69292ac68928b49521ad3022cb0e20432e31e33d8b5a4b298113218b57cc316531263461ace4aa7a19ea9b1e2f2b793f16550c50ca993a16f2755b0918a196e494ad04eaf2baabe16954c5156f0b2a86b195b0bbacaaf91a2a62a46ccc3abe2be4a8498c58952f2af93a1f2ab85dcc5aa618b2ac63c9530e30e57d7950c1b32a579316ab8332bcb1ea291ac6855c9516e26c2caa98c5ac62ee222c0aae2aeb485a58b57c8f1652cc19b5ec5edb1594c382a4b75a5434f4b50f90ab2f24583c986264a0829c8109b156458c29322a41c43c9862d4ad061b3a30aa086149d5e45a91a628b7957179594a08a985a58f0b55955715359c1364e8c34f569179634a08255692d46345a97b5955f62c3142eaaface24ac793d092abe9f8adaca08b132bc8598634995e4b554c5942444ea4a0c52a4c313d3165a8c698f2cabcaaec0826cafb0e0478b2c596749431659d752d2a0824a4dabebc8b4849567316ba8baaf22a69e8d98c3b1ec28929871432d462d572f2b28de2be1521a440af2314b398eb185998518f2ae4dab25e82749904c89d50c2742dd8719e13218e4e95eb3986177316c2a822a4dd0ab15765454826ccf18f2ac5b8a717a14e54af219e0b25b8a91652a64383c95b2ac594bd2f22a63160ab5dd9515f0d6aee67af2b2833d532f257d75204b505484d97aab84dac60cf5e44dab619e21c58cbd54c224224bd565250b78b23bc1655f0af8518af96eb29127c84d88f2f429c514ad9de2bca930ccd)
(k 9 15 0xe72ee55c122748569ce1bac08bd57c1a4bf0e95bc4fc18e49abe16ac795709e952152ae8c386cd7550454d5d1865e84096a73861823cb392255c990c33a4db2e42f4574619d23e45dcdd2bc2a4658af14e2222bc3b98624630cef05f4dd61ccaac66685797d0e70ab9ce5e8ab8ad8912f4b94941ceaf82f44e8be98213a32eaf9ce92833c579ce275bf55c2446744e97a3cc608e91bab79860f34946182258b2f4cd0e71222bc55c2bd730619e639d9d2746157731630cef033cc527e5c9e626cc10b2828d5730c8d0e72741226295e7486382756f30cdd0b7b1655c5c85c9ce27e55c4fd8b26c39caf2f42ee79855cf362c5bd673355d5642bc7388d04d8ad5e42b4a716a1563cc73aba15a0e761c2355709a91a275793bc55d6f30cc109a8950952bc2556f30ca08a093a0af1732ae4a972ae84a84a8a9a6a5683e55715abe8c7a7a0932bc2bd6f574b53a41a45bc7717e1432644e8a715257854a822ce30d5d0bf1432bcc79366e87785485e4ef1dcc30db05dd433bc7729c16e459960a930caf16a66a8a1861861866daae50458cab856c5a91e16ab185784794e2f25aaaec7823d8f0c359c11ec7ac6679ce0af1592b65698615b63c63d6350431eab8558af5bcb53a513))
(br 119
(k 9 15 0x2f63042f463ade12a5a4234388bd304604b493aab8af0ed15a14333c7c97a0bd3e49d1573042ba7495e1a52f4ae8c10c3274c553c31663c8918f33c136575572f6af8608cf5bca798733406962cc896f6f4275590e709d55cd518b2ba2a4cd018a53a9ebd8b12ec2ecc31361865399755c09130ca75bc32eb790e60853c585572743022d248aae5e9f20db0932bd570c52ae24c584ed244274cd1ce09129c29d692de31ad399721d3f4ec4eca198b16531617537a5e89d15a2ae66ad2614890931571bca589b27a2ae5488d0a18c598123cc297a5d49d3e40c591e5e8a314e2ac910479225682f489334cf3d41f6574b597b4fc33d5715d5dc316ae9822d214e1aa2445caba15d65c874fc23c2645397221c5f46755d30a2ba43922608628ae9aa18218a489dabba762bc5a45bd5d2b617a2de6785756f3055930e19e2fa608768c12b62753b18a5e55730c3b45396b1651655dcac9125e4c2854ad256c2445e84295a679ea88857caca7e07a8629a74ed6b4fcc78d393f5ec57d9729c71c9d828d4b62c31a61ab238e186c58628f5062b4e162a19972453b05898a5782c88f2866694eb78af9432f2296594a9b16c3830c8f156564574b913f26c3b43b4c5172146619ea1865e4ae95e27630aae9934ec8f0c33d423d9d057431b164796108f674cd1532b2276ae8b08b1334c50af2de3d5791591622d666a865385753b0c53d4768768aeb1a668538f519ab48d58608a19623356f30c875dc2ba9f96f15d5dc5bcc331d23)
(br 115
(br 159
(k 8 16 0x15d0244d514e2f456a1a15ab3a9e29e29e569d22cc2ba5a85659515a2f4c295d53cc515d0c2b1ea7ac617a614418af18ab4b1e58cba96514f5dc58c1875a54f43453cb397a30abba8219b53c59c1fc638b558d9316eae8868684912863154f65418aa78a7a1ac084346296a2ce32666d775741950b76357b2ee59cc0a1aa7ab25c8588bd18a326598588a916a159434bd08d3145995e1aa59cca89b046a1a5684d9d2314564564adb2a5988685f0bd38c20c569d230e0e942c7196e3b8c987196e56cb318aeb82f4b75a4910c298957429cb331a2f6504564a71b10fe634ababa868c295d1025a9729d8ba82b6b2b262b65b9592cc5ecb496518a564b1b0a53c2e44689d18a2b41225b97a1775d4ed59c5644956550cf5)
(k 9 14 0x22608f2d42d4e908f314af09916a2bc2c65e9eac787a87a9772264783d4810bd21ab48479f25787a91327c890bd16a4949b10d29c7a9721aa2ba628bd0bd3d4af0b90ed3d5770af2f2b182f48f30c23d4533c26429c5cb1e33cc105990e5dc265130a913b1ea5e9770b114131423cbd28a7c892966578488f92ae157495592ee1dab181f2a08fe29cad95744c3547c8c15158f0a72ae30c0b32e55d2445742b4c358c57421421525564af0409722f42b423cbd244629ea51423c5059344ccf59c16a678c30b93047c863ccf18d16365d5d1662ba608bdab6122304bd85e8c15a4bb85d57b56cc30bd2d20c533d5d16657ab210d1dabb9870af191091684b4b0e598b4ab61252442e587186608f94ec16a1862d4bd5a46045a4adaf62b6c39660b356cbd82f5b355c3b56333c23c3b4635871415ecb30ed33d771f27aabe15d2d4574b91ea32a564ad10d5f42165e833886aaed98ab0434b936d875a40ce61c916145a44358716a169435570f316e3a4659575ed5b10d042866d0d1567188f2165ead25789a8c52fa157574db1cf18f2fac98b49b6c28748c318a4582e49d04eab69a856cb911365d5d31c44c56cc32f4c10ab0912f4898871860b390256840aba32610abd82ad932d50d02990a5e95e18a2c4830932e44782bc851aa3149b64c0f527d9313623cad1930429362b5a758c3cd7b31c3b4ae831405331447b66be8f221416a215b32bd0d0831b32bc2149b2f55733c26c1d24e8ca9850af244c0a1a5a85384eb1a608578579572745a98a0b52742d44489103498a4e95e18a588ab982be86146f2fa2bc2d27197d2dcbd3e54f))
(br 159
(k 9 13 0x35418e4c97a27a5a85956b2b42cc4785b8bd2453b15915916e5e89daba5c830eb2977056aee5a96e1772dc9f0595672dc2865b96a578c585996e1dab394e7a85f8a733431c6a8ca8ab99a5a8ed0b2ad65bc615675743b45a8cbaba578ed56433c9b172bb85a4cf16e31ac08ab99a2ee1b3624bbaae0e91ba5bb1e312ae95ea785acb398724c55cb3ab630e312b3ade4e9d2588a90952d44787484696221a609220ae24cb90dd17223ccd2dd3b0b52ce16726450cb90a90b550c952dc59c59cac96e4785c82bcb51524798e0cd33cc53d4f30acace10e53cb909110e1593cd672fc16b2453b13b2bca703c9ba1b65c94f31cfb1870e919e5c871aae2ee55ccd03a56b5dc1aabb9463ccab95e15e36c38c5199a53838d4f18f302564ae9d23024782bc2ccbd38c2bc5a95d3a53b0b31e62b2504e92e422c5a8a71666696e0b9564c70bb98b18b2ee53cc533c55c32263ad6504a78bb94e478a08c68cd53c302ab8b4a9e2c6a091e2ccb73d50b)
(k 9 17 0x4eb1249972798bba260db0c35ad1337436cf51932d22f6b799721656431d6b17b2b242d772be1e6498798cd03b8f31b6374b70869933cd7706a8dd091314c99e65385b8ad3ecaf05c8ad1227499714e89b1e1da3745c8cd09505696a408c6972bc842cb516ec687f2de4685a4b196f44cad1773346391e2d2a18c298a7a8b5836c7f2162bcb718e5e85f85f9da17210d5accd1da2e615ec584399aaeab25143542b23c98a2c4574312b4959354bb8b12fa5c835458b665dcc799aa78a18b298a1023145caf27a84589f152618668bc9ea15e3358138c1467184283a47710d2dc950851c6538bd2e438c6288f1d2488628ae85c87753c629d20cd0ca92aa7a1a718868cd29caf03a48d08d3347717a61817a4a90627c25462cbd1862ee30ca784a9450bd6358b2d43164a9724785a8b917abc85e98a0c55e4cd3d50b55c2e46298b0d50cd27cb58c3564719452c611316305314ec98fb28ac78e318128a7995e2f4091615131795141b75dcb5a26226578e3634f50b90b92c46ccaf55d4f59ccf)))))))))))))))
(vacT 1)))

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c e0 e1 e2 hl hr h0 hne hav
  exact useT (by decide) closed0 (by simp [e0, e1, e2]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
