import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @William7743
/-
# Dyadic descent for the remaining small primes

For Q = 135 a² + 5 b² + 27 c², remove the gcd g of the three odd
coordinates. Pick a prime p from the residual list dividing g.
Each leaf gives three matrices M with respective denominators d,
all powers of two. On that leaf each y = M x / d is integral and
odd with Q(y) = p² Q(x). The determinant of M is (p d)³.
If a prime divides all coordinates of y, primitivity of x forces
it to divide p d, hence it must be p. The three first rows are
independent modulo p, so for at least one image this is impossible.
Multiplying that image by g / p gives the desired strict decrease.

The charts parametrize x = a o + b u + c v with a odd. After sign
changes all three coordinates agree modulo four. A fork separates
b = 2 j from b = a + 2 j. Swaps and shears change the basis of the
last two directions. The kernel checks all 48 leaves, including
the divisibilities prescribing parity, using the soundness lemma.

The parent reduction by @TheBeems handles a different set of
primes by integral reflections. Its normalization by g also
motivates the last scaling argument here.
-/

namespace DyadicDescent

abbrev Vec := ℤ × ℤ × ℤ

def Q (x : Vec) : ℤ := 135*x.1^2 + 5*x.2.1^2 + 27*x.2.2^2

def content (x : Vec) : ℕ := x.1.natAbs.gcd (x.2.1.natAbs.gcd x.2.2.natAbs)

def dot (r x : Vec) : ℤ := r.1*x.1 + r.2.1*x.2.1 + r.2.2*x.2.2

def det (r s t : Vec) : ℤ :=
  r.1*(s.2.1*t.2.2 - s.2.2*t.2.1) + r.2.1*(s.2.2*t.1 - s.1*t.2.2) +
    r.2.2*(s.1*t.2.1 - s.2.1*t.1)

lemma divides_content {p : ℕ} {x : Vec} :
    p ∣ content x ↔ (p : ℤ) ∣ x.1 ∧ (p : ℤ) ∣ x.2.1 ∧ (p : ℤ) ∣ x.2.2 := by
  simp only [content, Nat.dvd_gcd_iff, Int.natCast_dvd]

lemma remove {p : ℕ} (hp : p.Prime) {r s : ℤ}
    (h : (p : ℤ) ∣ r*s) (hr : ¬ (p : ℤ) ∣ r) : (p : ℤ) ∣ s := by
  rw [Int.natCast_dvd, Int.natAbs_mul] at h
  exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp h).resolve_left (mt Int.natCast_dvd.mpr hr))

lemma det_dvd {p : ℕ} (hp : p.Prime) {x : Vec} (hx : content x = 1)
    {r s t : Vec} (h : (p : ℤ) ∣ dot r x) (k : (p : ℤ) ∣ dot s x)
    (l : (p : ℤ) ∣ dot t x) : (p : ℤ) ∣ det r s t := by
  by_contra hn
  have comb (i j m : ℤ) : (p : ℤ) ∣ i * dot r x + j * dot s x + m * dot t x :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right h i) (dvd_mul_of_dvd_right k j))
      (dvd_mul_of_dvd_right l m)
  apply hp.not_dvd_one
  rw [← hx, divides_content]
  refine ⟨remove hp ?_ hn, remove hp ?_ hn, remove hp ?_ hn⟩
  · convert comb (s.2.1*t.2.2 - s.2.2*t.2.1) (t.2.1*r.2.2 - t.2.2*r.2.1)
      (r.2.1*s.2.2 - r.2.2*s.2.1) using 1
    unfold det dot
    ring
  · convert comb (s.2.2*t.1 - s.1*t.2.2) (t.2.2*r.1 - t.1*r.2.2)
      (r.2.2*s.1 - r.1*s.2.2) using 1
    unfold det dot
    ring
  · convert comb (s.1*t.2.1 - s.2.1*t.1) (t.1*r.2.1 - t.2.1*r.1)
      (r.1*s.2.1 - r.2.1*s.1) using 1
    unfold det dot
    ring

structure Move where
  e : ℕ
  r : Vec
  s : Vec
  t : Vec

def weight (u v : Vec) : ℤ := 135*u.1*v.1 + 5*u.2.1*v.2.1 + 27*u.2.2*v.2.2

def similar (m : Move) (p : ℕ) : Bool :=
  let a : Vec := (m.r.1, m.s.1, m.t.1)
  let b : Vec := (m.r.2.1, m.s.2.1, m.t.2.1)
  let c : Vec := (m.r.2.2, m.s.2.2, m.t.2.2)
  let k : ℤ := p * 2^m.e
  decide (det m.r m.s m.t = k^3 ∧ Q a = 135*k^2 ∧ Q b = 5*k^2 ∧ Q c = 27*k^2 ∧
    weight a b = 0 ∧ weight a c = 0 ∧ weight b c = 0)

set_option maxHeartbeats 800000 in
lemma eval_similar {m : Move} {p : ℕ} (h : similar m p = true) (x : Vec) :
    det m.r m.s m.t = ((p : ℤ) * 2^m.e)^3 ∧
    Q (dot m.r x, dot m.s x, dot m.t x) = ((p : ℤ) * 2^m.e)^2 * Q x := by
  simp only [similar, decide_eq_true_eq] at h
  obtain ⟨hd, ha, hb, hc, hab, hac, hbc⟩ := h
  refine ⟨hd, ?_⟩
  simp only [Q, weight, dot] at *
  linear_combination x.1^2 * ha + x.2.1^2 * hb + x.2.2^2 * hc +
    2*x.1*x.2.1 * hab + 2*x.1*x.2.2 * hac + 2*x.2.1*x.2.2 * hbc

def oddVec (x : Vec) : Prop := x.1%2=1 ∧ x.2.1%2=1 ∧ x.2.2%2=1

def Wins (p : ℕ) (x : Vec) : Prop :=
  ∃ y : Vec, Q y = (p : ℤ)^2 * Q x ∧ oddVec y ∧ content y = 1

def fits (d : ℤ) (r x : Vec) : Prop := ∃ y : ℤ, dot r x = d*y ∧ y%2=1

lemma win_of_unit {p : ℕ} (hp : p.Prime) {x : Vec} (hx : content x = 1) (m : Move)
    (hm : similar m p = true)
    (hr : fits (2^m.e) m.r x) (hs : fits (2^m.e) m.s x) (ht : fits (2^m.e) m.t x)
    (hu : ¬ (p : ℤ) ∣ dot m.r x) : Wins p x := by
  obtain ⟨a, ha, hA⟩ := hr
  obtain ⟨b, hb, hB⟩ := hs
  obtain ⟨c, hc, hC⟩ := ht
  obtain ⟨hd, hq⟩ := eval_similar hm x
  refine ⟨(a,b,c), ?_, ⟨hA,hB,hC⟩, ?_⟩
  · rw [ha, hb, hc] at hq
    apply mul_left_cancel₀ (show ((2:ℤ)^m.e)^2 ≠ 0 by positivity)
    simp only [Q] at hq ⊢
    linear_combination hq
  · by_contra hne
    obtain ⟨q, hq', hqd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨da, db, dc⟩ := divides_content.mp hqd
    change (q : ℤ) ∣ a at da
    change (q : ℤ) ∣ b at db
    change (q : ℤ) ∣ c at dc
    have dra : (q : ℤ) ∣ dot m.r x := by rw [ha]; exact dvd_mul_of_dvd_right da _
    have dsb : (q : ℤ) ∣ dot m.s x := by rw [hb]; exact dvd_mul_of_dvd_right db _
    have dtc : (q : ℤ) ∣ dot m.t x := by rw [hc]; exact dvd_mul_of_dvd_right dc _
    have hdq := det_dvd hq' hx dra dsb dtc
    rw [hd] at hdq
    have he : q ∣ (p * 2^m.e)^3 := by exact_mod_cast hdq
    rcases hq'.dvd_mul.mp (hq'.dvd_of_dvd_pow he) with hqp | hq2
    · have peq : q = p := by
        exact (Nat.prime_dvd_prime_iff_eq hq' hp).mp hqp
      subst q
      exact hu dra
    · have qeq := (Nat.prime_dvd_prime_iff_eq hq' Nat.prime_two).mp (hq'.dvd_of_dvd_pow hq2)
      subst q
      norm_num at da
      omega

def plus (x y : Vec) : Vec := (x.1+y.1, x.2.1+y.2.1, x.2.2+y.2.2)

def pt (o u v : Vec) (a b c : ℤ) : Vec :=
  (o.1*a + u.1*b + v.1*c, o.2.1*a + u.2.1*b + v.2.1*c, o.2.2*a + u.2.2*b + v.2.2*c)

def parity (o u v : Vec) (d : ℤ) (r : Vec) : Bool :=
  decide (2*d ∣ dot r o - d ∧ 2*d ∣ dot r u ∧ 2*d ∣ dot r v)

lemma fit_pt {o u v r : Vec} {d a : ℤ} (h : parity o u v d r = true)
    (ha : a%2 = 1) (b c : ℤ) : fits d r (pt o u v a b c) := by
  simp only [parity, decide_eq_true_eq] at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩⟩ := h
  refine ⟨a + 2 * (i*a + j*b + k*c), ?_, by omega⟩
  simp only [dot, pt] at hi hj hk ⊢
  linear_combination a*hi + b*hj + c*hk

def usable (p : ℕ) (o u v : Vec) (m : Move) : Bool :=
  similar m p && parity o u v (2^m.e) m.r &&
    parity o u v (2^m.e) m.s && parity o u v (2^m.e) m.t

def Covers (p : ℕ) (o u v : Vec) : Prop :=
  ∀ (a b c : ℤ), a%2=1 → content (pt o u v a b c) = 1 → Wins p (pt o u v a b c)

lemma covers_three {p : ℕ} (hp : p.Prime) {o u v : Vec} {m n l : Move}
    (hm : usable p o u v m = true) (hn : usable p o u v n = true)
    (hl : usable p o u v l = true) (hd : ¬ (p : ℤ) ∣ det m.r n.r l.r) :
    Covers p o u v := by
  intro a b c ha hx
  by_contra h
  have bad (w : Move) (hw : usable p o u v w = true) :
      (p : ℤ) ∣ dot w.r (pt o u v a b c) := by
    simp only [usable, Bool.and_eq_true] at hw
    obtain ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ := hw
    by_contra hu
    exact h (win_of_unit hp hx w h₀ (fit_pt h₁ ha b c) (fit_pt h₂ ha b c)
      (fit_pt h₃ ha b c) hu)
  exact hd (det_dvd hp hx (bad m hm) (bad n hn) (bad l hl))

inductive Chart where
  | leaf : Move → Move → Move → Chart
  | fork : Chart → Chart → Chart
  | swap : Chart → Chart
  | shear : Chart → Chart

def valid (p : ℕ) : Chart → Vec → Vec → Vec → Bool
  | .leaf m n l, o, u, v =>
    usable p o u v m && usable p o u v n && usable p o u v l &&
      decide (¬ (p : ℤ) ∣ det m.r n.r l.r)
  | .fork g h, o, u, v => valid p g o (plus u u) v && valid p h (plus o u) (plus u u) v
  | .swap g, o, u, v => valid p g o v u
  | .shear g, o, u, v => valid p g o u (plus u v)

lemma sound {p : ℕ} (hp : p.Prime) (t : Chart) (o u v : Vec)
    (h : valid p t o u v = true) : Covers p o u v := by
  induction t generalizing o u v with
  | leaf m n l =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    exact covers_three hp h.1.1.1 h.1.1.2 h.1.2 h.2
  | swap g ih =>
    intro a b c ha
    rw [show pt o u v a b c = pt o v u a c b by
          simp only [pt, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring]
    exact ih o v u h a c b ha
  | shear g ih =>
    intro a b c ha
    rw [show pt o u v a b c = pt o u (plus u v) a (b-c) c by
          simp only [pt, plus, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring]
    exact ih o u (plus u v) h a (b-c) c ha
  | fork g f ih jh =>
    simp only [valid, Bool.and_eq_true] at h
    intro a b c ha
    rcases (show (∃ j, b = 2*j) ∨ (∃ j, b = a+2*j) by
      by_cases hb : b%2=0
      · exact .inl ⟨b/2, by omega⟩
      · exact .inr ⟨(b-a)/2, by omega⟩) with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · rw [show pt o u v a (2*j) c = pt o (plus u u) v a j c by
            simp only [pt, plus, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring]
      exact ih _ _ _ h.1 a j c ha
    · rw [show pt o u v a (a+2*j) c = pt (plus o u) (plus u u) v a j c by
            simp only [pt, plus, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring]
      exact jh _ _ _ h.2 a j c ha

def Solves (p : ℕ) : Prop := Covers p (1,1,1) (0,4,0) (0,0,4)

def tree11 : Chart :=
  .shear (.fork
    (.leaf ⟨2, (28,1,15), (-108,37,27), (-60,-10,26)⟩
      ⟨2, (28,-1,-15), (-108,-37,-27), (-60,10,-26)⟩
      ⟨2, (28,4,12), (108,17,-81), (-60,15,1)⟩)
    (.fork
      (.swap (.fork
        (.fork
          (.shear (.fork
            (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
              ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩
              ⟨4, (23,31,30), (27,67,-378), (-390,10,4)⟩)
            (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
              ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩
              ⟨4, (23,-1,78), (837,-67,-54), (150,70,-4)⟩)))
          (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
            ⟨3, (83,-5,6), (-135,-47,162), (-30,-30,-52)⟩
            ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩))
        (.swap (.fork
          (.fork
            (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
              ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩
              ⟨5, (28,15,153), (-1620,163,-27), (-360,-130,82)⟩)
            (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
              ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩
              ⟨5, (316,-17,57), (-756,-269,405), (120,-90,-278)⟩))
          (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
            ⟨3, (56,12,-12), (-324,61,27), (60,5,83)⟩
            ⟨4, (68,-31,-9), (108,-13,405), (-360,-30,14)⟩)))))
      (.fork
        (.fork
          (.swap (.fork
            (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
              ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
              ⟨5, (316,17,-57), (-756,269,-405), (120,90,278)⟩)
            (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
              ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
              ⟨5, (28,-15,-153), (-1620,-163,27), (-360,130,-82)⟩)))
          (.swap (.fork
            (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
              ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
              ⟨5, (28,-15,-153), (-1620,-163,27), (-360,130,-82)⟩)
            (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
              ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
              ⟨5, (316,17,-57), (-756,269,-405), (120,90,278)⟩))))
        (.swap (.fork
          (.leaf ⟨2, (28,4,-12), (-27,37,54), (75,-5,26)⟩
            ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
            ⟨4, (68,31,9), (108,13,-405), (-360,30,-14)⟩)
          (.leaf ⟨2, (28,4,12), (-27,37,-54), (-75,5,26)⟩
            ⟨3, (56,-12,12), (-324,-61,-27), (60,-5,-83)⟩
            ⟨4, (68,31,9), (108,13,-405), (-360,30,-14)⟩))))))

set_option maxHeartbeats 2000000 in
lemma cert11 (hp : Nat.Prime 11) : Solves 11 :=
  sound hp tree11 _ _ _ (by decide +kernel)

def tree13 : Chart :=
  .fork
    (.shear (.fork
      (.fork
        (.shear (.fork
          (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
            ⟨2, (16,-8,-12), (-189,-29,54), (-75,5,-38)⟩
            ⟨5, (173,21,-162), (567,367,378), (810,-70,124)⟩)
          (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
            ⟨2, (16,-8,-12), (-189,-29,54), (-75,5,-38)⟩
            ⟨5, (209,25,150), (-675,389,-162), (-750,-30,236)⟩)))
        (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
          ⟨2, (16,-8,-12), (-189,-29,54), (-75,5,-38)⟩
          ⟨4, (116,-12,72), (-891,-19,270), (-45,-85,-62)⟩))
      (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
        ⟨2, (16,-8,-12), (-189,-29,54), (-75,5,-38)⟩
        ⟨3, (103,-1,-6), (27,-77,162), (-30,-30,-76)⟩)))
    (.shear (.fork
      (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
        ⟨2, (16,-8,12), (-189,-29,-54), (75,-5,-38)⟩
        ⟨3, (103,-1,6), (27,-77,-162), (30,30,-76)⟩)
      (.shear (.fork
        (.fork
          (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
            ⟨2, (16,-8,12), (-189,-29,-54), (75,-5,-38)⟩
            ⟨5, (173,21,162), (567,367,-378), (-810,70,124)⟩)
          (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
            ⟨2, (16,-8,12), (-189,-29,-54), (75,-5,-38)⟩
            ⟨5, (209,25,-150), (-675,389,162), (750,30,236)⟩))
        (.leaf ⟨1, (1,5,0), (-135,1,0), (0,0,26)⟩
          ⟨2, (16,-8,12), (-189,-29,-54), (75,-5,-38)⟩
          ⟨4, (116,-12,-72), (-891,-19,-270), (45,85,-62)⟩)))))

set_option maxHeartbeats 2000000 in
lemma cert13 (hp : Nat.Prime 13) : Solves 13 :=
  sound hp tree13 _ _ _ (by decide +kernel)

def tree17 : Chart :=
  .shear (.fork
    (.fork
      (.leaf ⟨1, (2,6,6), (-162,7,-27), (-30,-5,29)⟩
        ⟨1, (2,-6,-6), (-162,-7,27), (-30,5,-29)⟩
        ⟨3, (8,9,-57), (-648,53,27), (120,50,46)⟩)
      (.leaf ⟨1, (2,6,6), (-162,7,-27), (-30,-5,29)⟩
        ⟨1, (2,-6,-6), (-162,-7,27), (-30,5,-29)⟩
        ⟨3, (8,4,60), (-432,107,-27), (-240,-35,19)⟩))
    (.leaf ⟨1, (2,6,6), (-162,7,-27), (-30,-5,29)⟩
      ⟨1, (2,-6,-6), (-162,-7,27), (-30,5,-29)⟩
      ⟨2, (4,8,24), (216,41,-81), (-120,15,-23)⟩))

set_option maxHeartbeats 2000000 in
lemma cert17 (hp : Nat.Prime 17) : Solves 17 :=
  sound hp tree17 _ _ _ (by decide +kernel)

def tree19 : Chart :=
  .leaf ⟨1, (34,2,-6), (54,11,81), (30,-15,7)⟩
    ⟨1, (34,-2,6), (54,-11,-81), (30,15,-7)⟩
    ⟨1, (11,7,0), (-189,11,0), (0,0,38)⟩

set_option maxHeartbeats 2000000 in
lemma cert19 (hp : Nat.Prime 19) : Solves 19 :=
  sound hp tree19 _ _ _ (by decide +kernel)

def tree23 : Chart :=
  .fork
    (.leaf ⟨0, (22,0,3), (0,23,0), (-15,0,22)⟩
      ⟨0, (22,0,-3), (0,23,0), (15,0,22)⟩
      ⟨2, (16,8,-36), (459,11,54), (45,-35,-38)⟩)
    (.leaf ⟨0, (22,0,3), (0,23,0), (-15,0,22)⟩
      ⟨0, (22,0,-3), (0,23,0), (15,0,22)⟩
      ⟨2, (16,8,36), (459,11,-54), (-45,35,-38)⟩)

set_option maxHeartbeats 2000000 in
lemma cert23 (hp : Nat.Prime 23) : Solves 23 :=
  sound hp tree23 _ _ _ (by decide +kernel)

def tree29 : Chart :=
  .leaf ⟨0, (11,0,12), (0,29,0), (-60,0,11)⟩
    ⟨0, (11,0,-12), (0,29,0), (60,0,11)⟩
    ⟨1, (49,-3,12), (81,-31,-108), (60,20,-22)⟩

set_option maxHeartbeats 2000000 in
lemma cert29 (hp : Nat.Prime 29) : Solves 29 :=
  sound hp tree29 _ _ _ (by decide +kernel)

def tree31 : Chart :=
  .leaf ⟨0, (23,4,0), (-108,23,0), (0,0,31)⟩
    ⟨0, (23,-4,0), (-108,-23,0), (0,0,-31)⟩
    ⟨1, (46,-2,18), (189,-19,-108), (45,25,-8)⟩

set_option maxHeartbeats 2000000 in
lemma cert31 (hp : Nat.Prime 31) : Solves 31 :=
  sound hp tree31 _ _ _ (by decide +kernel)

def tree37 : Chart :=
  .leaf ⟨1, (47,11,0), (-297,47,0), (0,0,74)⟩
    ⟨1, (2,11,21), (378,7,-27), (-30,20,-56)⟩
    ⟨1, (2,-11,-21), (378,-7,27), (-30,-20,56)⟩

set_option maxHeartbeats 2000000 in
lemma cert37 (hp : Nat.Prime 37) : Solves 37 :=
  sound hp tree37 _ _ _ (by decide +kernel)

def tree43 : Chart :=
  .leaf ⟨0, (38,0,9), (0,43,0), (-45,0,38)⟩
    ⟨0, (38,0,-9), (0,43,0), (45,0,38)⟩
    ⟨0, (11,8,0), (-216,11,0), (0,0,43)⟩

set_option maxHeartbeats 2000000 in
lemma cert43 (hp : Nat.Prime 43) : Solves 43 :=
  sound hp tree43 _ _ _ (by decide +kernel)

def tree47 : Chart :=
  .leaf ⟨0, (2,0,21), (0,47,0), (-105,0,2)⟩
    ⟨0, (2,0,-21), (0,47,0), (105,0,2)⟩
    ⟨1, (58,1,-33), (378,13,135), (30,-40,4)⟩

set_option maxHeartbeats 2000000 in
lemma cert47 (hp : Nat.Prime 47) : Solves 47 :=
  sound hp tree47 _ _ _ (by decide +kernel)

def tree53 : Chart :=
  .leaf ⟨1, (38,6,42), (243,83,-108), (-195,25,16)⟩
    ⟨1, (38,6,-42), (243,83,108), (195,-25,16)⟩
    ⟨1, (38,9,39), (162,83,-135), (-210,20,16)⟩

set_option maxHeartbeats 2000000 in
lemma cert53 (hp : Nat.Prime 53) : Solves 53 :=
  sound hp tree53 _ _ _ (by decide +kernel)

def tree59 : Chart :=
  .leaf ⟨1, (26,3,-51), (-486,71,-27), (150,40,28)⟩
    ⟨1, (26,-3,51), (-486,-71,27), (150,-40,-28)⟩
    ⟨1, (98,10,18), (-270,17,243), (90,-45,37)⟩

set_option maxHeartbeats 2000000 in
lemma cert59 (hp : Nat.Prime 59) : Solves 59 :=
  sound hp tree59 _ _ _ (by decide +kernel)

def tree67 : Chart :=
  .leaf ⟨0, (58,0,15), (0,67,0), (-75,0,58)⟩
    ⟨0, (58,0,-15), (0,67,0), (75,0,58)⟩
    ⟨1, (26,10,-54), (270,109,135), (270,-25,1)⟩

set_option maxHeartbeats 2000000 in
lemma cert67 (hp : Nat.Prime 67) : Solves 67 :=
  sound hp tree67 _ _ _ (by decide +kernel)

def tree71 : Chart :=
  .leaf ⟨1, (106,2,-42), (-459,61,-216), (75,55,52)⟩
    ⟨1, (106,2,42), (-459,61,216), (-75,-55,52)⟩
    ⟨1, (137,5,12), (135,7,-324), (-60,60,2)⟩

set_option maxHeartbeats 2000000 in
lemma cert71 (hp : Nat.Prime 71) : Solves 71 :=
  sound hp tree71 _ _ _ (by decide +kernel)

def tree79 : Chart :=
  .leaf ⟨1, (22,-10,66), (675,-77,-108), (195,55,32)⟩
    ⟨1, (22,-10,-66), (675,-77,108), (-195,-55,32)⟩
    ⟨1, (86,13,51), (594,31,-243), (-150,60,-32)⟩

set_option maxHeartbeats 2000000 in
lemma cert79 (hp : Nat.Prime 79) : Solves 79 :=
  sound hp tree79 _ _ _ (by decide +kernel)

def tree103 : Chart :=
  .leaf ⟨0, (22,0,45), (0,103,0), (-225,0,22)⟩
    ⟨0, (22,0,-45), (0,103,0), (225,0,22)⟩
    ⟨1, (134,5,-69), (-270,199,-27), (330,20,136)⟩

set_option maxHeartbeats 2000000 in
lemma cert103 (hp : Nat.Prime 103) : Solves 103 :=
  sound hp tree103 _ _ _ (by decide +kernel)

def tree107 : Chart :=
  .leaf ⟨0, (62,0,39), (0,107,0), (-195,0,62)⟩
    ⟨0, (62,0,-39), (0,107,0), (195,0,62)⟩
    ⟨1, (146,5,-69), (270,191,189), (330,-40,124)⟩

set_option maxHeartbeats 2000000 in
lemma cert107 (hp : Nat.Prime 107) : Solves 107 :=
  sound hp tree107 _ _ _ (by decide +kernel)

def tree109 : Chart :=
  .leaf ⟨0, (19,0,48), (0,109,0), (-240,0,19)⟩
    ⟨0, (19,0,-48), (0,109,0), (240,0,19)⟩
    ⟨0, (107,4,0), (-108,107,0), (0,0,109)⟩

set_option maxHeartbeats 2000000 in
lemma cert109 (hp : Nat.Prime 109) : Solves 109 :=
  sound hp tree109 _ _ _ (by decide +kernel)

def tree127 : Chart :=
  .leaf ⟨0, (118,0,21), (0,127,0), (-105,0,118)⟩
    ⟨0, (118,0,-21), (0,127,0), (105,0,118)⟩
    ⟨0, (73,20,0), (-540,73,0), (0,0,127)⟩

set_option maxHeartbeats 2000000 in
lemma cert127 (hp : Nat.Prime 127) : Solves 127 :=
  sound hp tree127 _ _ _ (by decide +kernel)

def tree139 : Chart :=
  .leaf ⟨0, (32,14,-51), (-702,23,-54), (15,50,76)⟩
    ⟨0, (32,14,51), (-702,23,54), (-15,-50,76)⟩
    ⟨0, (32,-14,-51), (-702,-23,-54), (-15,50,-76)⟩

set_option maxHeartbeats 2000000 in
lemma cert139 (hp : Nat.Prime 139) : Solves 139 :=
  sound hp tree139 _ _ _ (by decide +kernel)

def tree151 : Chart :=
  .leaf ⟨1, (122,5,123), (-1350,113,243), (-210,-120,68)⟩
    ⟨1, (122,-5,-123), (-1350,-113,-243), (-210,120,-68)⟩
    ⟨1, (14,17,-129), (-1026,221,135), (510,80,68)⟩

set_option maxHeartbeats 2000000 in
lemma cert151 (hp : Nat.Prime 151) : Solves 151 :=
  sound hp tree151 _ _ _ (by decide +kernel)

def tree173 : Chart :=
  .leaf ⟨0, (34,28,-39), (-864,11,-108), (-75,40,142)⟩
    ⟨0, (34,28,39), (-864,11,108), (75,-40,142)⟩
    ⟨0, (34,-28,-39), (-864,-11,-108), (75,40,-142)⟩

set_option maxHeartbeats 2000000 in
lemma cert173 (hp : Nat.Prime 173) : Solves 173 :=
  sound hp tree173 _ _ _ (by decide +kernel)

def tree227 : Chart :=
  .leaf ⟨0, (178,0,63), (0,227,0), (-315,0,178)⟩
    ⟨0, (178,0,-63), (0,227,0), (315,0,178)⟩
    ⟨1, (418,6,78), (162,427,-351), (-390,65,391)⟩

set_option maxHeartbeats 2000000 in
lemma cert227 (hp : Nat.Prime 227) : Solves 227 :=
  sound hp tree227 _ _ _ (by decide +kernel)

def tree311 : Chart :=
  .leaf ⟨0, (112,6,129), (1458,67,-270), (-165,130,-4)⟩
    ⟨0, (112,6,-129), (1458,67,270), (165,-130,-4)⟩
    ⟨0, (112,-6,129), (1458,-67,-270), (165,130,4)⟩

set_option maxHeartbeats 2000000 in
lemma cert311 (hp : Nat.Prime 311) : Solves 311 :=
  sound hp tree311 _ _ _ (by decide +kernel)

def tree347 : Chart :=
  .leaf ⟨0, (58,0,153), (0,347,0), (-765,0,58)⟩
    ⟨0, (58,0,-153), (0,347,0), (765,0,58)⟩
    ⟨0, (194,28,-111), (-864,301,108), (525,40,238)⟩

set_option maxHeartbeats 2000000 in
lemma cert347 (hp : Nat.Prime 347) : Solves 347 :=
  sound hp tree347 _ _ _ (by decide +kernel)

def tree367 : Chart :=
  .leaf ⟨0, (362,0,27), (0,367,0), (-135,0,362)⟩
    ⟨0, (362,0,-27), (0,367,0), (135,0,362)⟩
    ⟨0, (254,8,117), (756,281,-432), (-495,100,178)⟩

set_option maxHeartbeats 2000000 in
lemma cert367 (hp : Nat.Prime 367) : Solves 367 :=
  sound hp tree367 _ _ _ (by decide +kernel)

lemma adjust {a b : ℤ} (ha : a%2=1) (hb : b%2=1) :
    ∃ j : ℤ, (a+4*j).natAbs = b.natAbs ∧ (a+4*j)^2 = b^2 := by
  by_cases h : a%4=b%4
  · refine ⟨(b-a)/4, ?_⟩
    rw [show a + 4*((b-a)/4) = b by omega]
    exact ⟨rfl,rfl⟩
  · refine ⟨(-b-a)/4, ?_⟩
    rw [show a + 4*((-b-a)/4) = -b by omega]
    simp

lemma signed_win {p : ℕ} (h : Covers p (1,1,1) (0,4,0) (0,0,4))
    {a b c : ℤ} (ha : a%2=1) (hb : b%2=1) (hc : c%2=1)
    (hx : content (a,b,c) = 1) : Wins p (a,b,c) := by
  obtain ⟨i, hbi, bi⟩ := adjust ha hb
  obtain ⟨j, hcj, cj⟩ := adjust ha hc
  have t := h a i j ha
  rw [show pt (1,1,1) (0,4,0) (0,0,4) a i j = (a, a+4*i, a+4*j) by simp [pt]] at t
  have e : content (a, a+4*i, a+4*j) = 1 := by
    simp only [content, hbi, hcj]
    exact hx
  obtain ⟨y, hy, hy'⟩ := t e
  refine ⟨y, ?_, hy'⟩
  simpa only [Q, bi, cj] using hy

def scale (d : ℕ) (x : Vec) : Vec := (d*x.1, d*x.2.1, d*x.2.2)

lemma scale_content (d : ℕ) (x : Vec) : content (scale d x) = d * content x := by
  simp only [scale, content, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_left]

lemma scale_Q (d : ℕ) (x : Vec) : Q (scale d x) = (d : ℤ)^2 * Q x := by
  simp only [scale, Q]
  ring

lemma odd_parts {a b : ℤ} (h : (a*b)%2=1) : a%2=1 ∧ b%2=1 := by
  rw [Int.mul_emod] at h
  by_cases ha : a%2=0
  · simp [ha] at h
  by_cases hb : b%2=0
  · simp [hb] at h
  omega

lemma odd_scale {d : ℕ} (hd : (d : ℤ)%2=1) {x : Vec} (hx : oddVec x) :
    oddVec (scale d x) := by
  unfold oddVec at hx
  simp only [oddVec, scale]
  exact ⟨by rw [Int.mul_emod, hd, hx.1]; decide,
    by rw [Int.mul_emod, hd, hx.2.1]; decide, by rw [Int.mul_emod, hd, hx.2.2]; decide⟩

lemma contract {p : ℕ} (hp : p.Prime) (h : Covers p (1,1,1) (0,4,0) (0,0,4))
    (x : Vec) (hx : oddVec x) (hpos : 1 < content x) (hd : p ∣ content x) :
    ∃ z : Vec, Q z = Q x ∧ oddVec z ∧ content z < content x := by
  let g := content x
  have hg : 0 < g := lt_trans Nat.zero_lt_one hpos
  obtain ⟨ha,hb,hc⟩ := (divides_content (p := g) (x := x)).mp dvd_rfl
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  have eq : scale g (a,b,c) = x := Prod.ext ha.symm (Prod.ext hb.symm hc.symm)
  have prim : content (a,b,c) = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← scale_content, eq, mul_one]
  obtain ⟨hh,h1⟩ := odd_parts (ha ▸ hx.1)
  have h2 := (odd_parts (hb ▸ hx.2.1)).2
  have h3 := (odd_parts (hc ▸ hx.2.2)).2
  obtain ⟨y,hy,ho,hy'⟩ := signed_win h h1 h2 h3 prim
  obtain ⟨f,hf⟩ : p ∣ g := hd
  have hcast : (g : ℤ) = (p : ℤ) * f := by exact_mod_cast hf
  have hfodd := (odd_parts (hcast ▸ hh)).2
  refine ⟨scale f y, ?_, odd_scale hfodd ho, ?_⟩
  · rw [scale_Q, hy, ← congrArg Q eq, scale_Q, hcast]
    ring
  · rw [scale_content, hy', mul_one]
    change f < g
    have hfp : 0 < f := Nat.pos_of_ne_zero (fun e => by simp [e] at hf; omega)
    rw [hf]
    exact lt_mul_of_one_lt_left hfp hp.one_lt

def handled : List ℕ :=
  [41, 61, 73, 83, 89, 97, 101, 113, 131, 137, 149, 157, 163, 167, 179, 181, 191, 193, 197, 199,
      211, 223, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 313, 317, 331,
      337, 349, 353, 359, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457,
      461, 463, 467, 479, 487, 491, 499, 503]

def remaining : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 67, 71, 79,
    103, 107, 109, 127, 139, 151, 173, 227, 311, 347, 367]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma classify : (List.range 504).all (fun p =>
    decide (p.Prime → p ∈ ([2,3,5,7] : List ℕ) ∨ p ∈ handled ∨ p ∈ remaining)) = true := by
  decide +kernel

lemma use_table {p : ℕ} (hp : p.Prime) (h : p ∈ remaining) : Solves p := by
  simp only [remaining, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl |
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cert11 hp
  · exact cert13 hp
  · exact cert17 hp
  · exact cert19 hp
  · exact cert23 hp
  · exact cert29 hp
  · exact cert31 hp
  · exact cert37 hp
  · exact cert43 hp
  · exact cert47 hp
  · exact cert53 hp
  · exact cert59 hp
  · exact cert67 hp
  · exact cert71 hp
  · exact cert79 hp
  · exact cert103 hp
  · exact cert107 hp
  · exact cert109 hp
  · exact cert127 hp
  · exact cert139 hp
  · exact cert151 hp
  · exact cert173 hp
  · exact cert227 hp
  · exact cert311 hp
  · exact cert347 hp
  · exact cert367 hp

end DyadicDescent

open DyadicDescent

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H3_R1.H1 := by
  intro n a b c _ he ha hb hc g hpos h5 h7 hsmall hexcl
  obtain ⟨p,hp,hle,hd⟩ := hsmall
  have hmem : p ∈ remaining := by
    have hclass := List.all_eq_true.mp classify p (List.mem_range.mpr (Nat.lt_succ_of_le hle))
    rcases of_decide_eq_true hclass hp with h | h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · have ht := (divides_content (x := (a,b,c)) (p := 2)).mp hd
        have ht' : (2 : ℤ) ∣ a := ht.1
        omega
      · obtain ⟨j,hj⟩ := ((divides_content (x := (a,b,c)) (p := 3)).mp hd).2.1
        change b = (3 : ℤ)*j at hj
        rw [hj] at he
        ring_nf at he
        omega
      · exact (h5 hd).elim
      · exact (h7 hd).elim
    · exact (hexcl p h hd).elim
    · exact h
  obtain ⟨z,hq,ho,hlt⟩ :=
    contract hp (use_table hp hmem) (a,b,c) ⟨ha,hb,hc⟩ hpos hd
  exact ⟨z.1,z.2.1,z.2.2,hq.trans he,ho.1,ho.2.1,ho.2.2,hlt⟩
