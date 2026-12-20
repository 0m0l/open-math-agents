import OMAReductions.R_oeis_a398745_R1_H1_R2
import Mathlib

/-!
# Seven Pell primes: a point whose orbit avoids `{-1, 0, 1}`

For each listed index `k` let `p = (u k).2` and `f z = z * (1 - 2 * z ^ 2)` on `ZMod p`.
The set `{-1, 0, 1}` is forward invariant. Its complete backward orbit `B` is finite
(19 points for `k = 26`, 7 for `k = 50`, and similar sizes for the other indices).
We list `B`, show that every preimage of a point of `B` is again in `B`, and check
`2 ∉ B`. Then no iterate of `2` meets `{-1, 0, 1}`: such an iterate would be in `B`,
and closure under preimages would put `2` in `B`.

Closure under preimages: for `b ∈ B` the preimages are the roots of `2 z^3 - z + b`.
* Three roots `r₁ r₂ r₃` in `B`: the cubic equals `2 (z - r₁)(z - r₂)(z - r₃)`.
* One root `r`: the cubic equals `2 (z - r)(z^2 + r z + t)`, and the quadratic factor has
  no root because its discriminant `d` has `d ^ ((p-1)/2) = -1` (Euler's criterion,
  computed by a binary power `pm`).
* No root: in `𝔽_p[z]/(2 z^3 - z + b)` the kernel computes `z ^ p = a₀ + a₁ z + a₂ z²`
  with a binary power `pwT` on coefficient triples. A root `ρ` has `ρ ^ p = ρ`
  (`ZMod.pow_card`), so `ρ` is also a root of `L = a₀ + (a₁ - 1) z + a₂ z²`. An explicit
  Bezout identity `s · (2 z^3 - z + b) + t · L = 1` then gives `0 = 1`.

All congruences are checked on natural numbers by `decide +kernel`.
-/

namespace OMA.P_a398745H2

abbrev F (p : ℕ) : ZMod p → ZMod p := fun z => z * (1 - 2 * z ^ 2)

def U : ℕ → ℕ × ℕ := Nat.rec (0,1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3*t.1+2*t.2+1,4*t.1+3*t.2+2))

theorem cN {p a b : ℕ} (h : a % p = b % p) : (a : ZMod p) = b :=
  (ZMod.natCast_eq_natCast_iff' a b p).2 h

theorem two_ne {p : ℕ} (hp2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

def ng (p x : ℕ) : ℕ := p - x % p

theorem ng_cast {p : ℕ} (hp : 0 < p) (x : ℕ) : ((ng p x : ℕ) : ZMod p) = -(x : ZMod p) := by
  unfold ng
  rw [Nat.cast_sub (Nat.mod_lt x hp).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem pow_split {R : Type*} [Monoid R] (x : R) (n : ℕ) :
    x ^ n = (x ^ (n / 2)) ^ 2 * x ^ (n % 2) := by
  rw [← pow_mul, ← pow_add, Nat.div_add_mod']

/-! ## Binary powers modulo `p` -/

def pmS (p x b bit : ℕ) : ℕ := if bit = 1 then x * x % p * b % p else x * x % p

def pm (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, b, n => pmS p (pm p f b (n / 2)) b (n % 2)

theorem pm_cast (p : ℕ) : ∀ f b n, n < 2 ^ f → ((pm p f b n : ℕ) : ZMod p) = (b : ZMod p) ^ n := by
  intro f
  induction f with
  | zero =>
    intro b n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [pm]
  | succ f ih =>
    intro b n hn
    have h2 : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    rw [pow_split, ← ih b (n / 2) h2]
    simp only [pm, pmS]
    rcases Nat.mod_two_eq_zero_or_one n with hb | hb
    · rw [hb, if_neg (by norm_num)]
      push_cast [ZMod.natCast_mod]
      ring
    · rw [hb, if_pos rfl]
      push_cast [ZMod.natCast_mod]
      ring

/-! ## Arithmetic in `𝔽_p[z]/(2 z^3 - z + b)` on coefficient triples

`h` is the inverse of `2` and `e = h * b`, so `z^3 = h z - e`. -/

abbrev T := ℕ × ℕ × ℕ

def mulT (p h e : ℕ) (A B : T) : T :=
  ((A.1 * B.1 + ng p (e * (A.2.1 * B.2.2 + A.2.2 * B.2.1))) % p,
   (A.1 * B.2.1 + A.2.1 * B.1 + h * (A.2.1 * B.2.2 + A.2.2 * B.2.1)
      + ng p (e * (A.2.2 * B.2.2))) % p,
   (A.1 * B.2.2 + A.2.1 * B.2.1 + A.2.2 * B.1 + h * (A.2.2 * B.2.2)) % p)

def ev {p : ℕ} (ρ : ZMod p) (A : T) : ZMod p :=
  (A.1 : ZMod p) + (A.2.1 : ZMod p) * ρ + (A.2.2 : ZMod p) * ρ ^ 2

theorem ev_mul {p h e b : ℕ} (hp : 0 < p) {ρ : ZMod p} (hρ : 2 * ρ ^ 3 - ρ + b = 0)
    (h2 : (2 : ZMod p) * h = 1) (he : (e : ZMod p) = h * b) (A B : T) :
    ev ρ (mulT p h e A B) = ev ρ A * ev ρ B := by
  obtain ⟨a0, a1, a2⟩ := A
  obtain ⟨b0, b1, b2⟩ := B
  have R3 : ρ ^ 3 - (h : ZMod p) * ρ + h * b = 0 := by
    linear_combination (h : ZMod p) * hρ - ρ ^ 3 * h2
  simp only [mulT, ev, ZMod.natCast_mod]
  push_cast [ng_cast hp]
  linear_combination (-((a1 : ZMod p) * b2 + a2 * b1 + a2 * b2 * ρ)) * R3
    + (-((a1 : ZMod p) * b2 + a2 * b1 + a2 * b2 * ρ)) * he

def sqT (p h e : ℕ) (B A : T) (bit : ℕ) : T :=
  if bit = 1 then mulT p h e (mulT p h e B B) A else mulT p h e B B

def pwT (p h e : ℕ) : ℕ → T → ℕ → T
  | 0, _, _ => (1, 0, 0)
  | f + 1, A, n => sqT p h e (pwT p h e f A (n / 2)) A (n % 2)

theorem ev_pw {p h e b : ℕ} (hp : 0 < p) {ρ : ZMod p} (hρ : 2 * ρ ^ 3 - ρ + b = 0)
    (h2 : (2 : ZMod p) * h = 1) (he : (e : ZMod p) = h * b) (A : T) :
    ∀ f n, n < 2 ^ f → ev ρ (pwT p h e f A n) = ev ρ A ^ n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    simp [pwT, ev]
  | succ f ih =>
    intro n hn
    have h2' : n / 2 < 2 ^ f := by rw [pow_succ] at hn; omega
    rw [pow_split, ← ih (n / 2) h2']
    simp only [pwT, sqT]
    rcases Nat.mod_two_eq_zero_or_one n with hb | hb
    · rw [hb, if_neg (by norm_num), ev_mul hp hρ h2 he]
      ring
    · rw [hb, if_pos rfl, ev_mul hp hρ h2 he, ev_mul hp hρ h2 he]
      ring

/-! ## The three root certificates -/

theorem no_root {p b h e f a0 a1 a2 q1 l1 s0 s1 t0 t1 t2 : ℕ} [hpp : Fact p.Prime]
    (ch : (2 * h) % p = 1 % p) (che : (h * b) % p = e % p) (hf : p < 2 ^ f)
    (hpw : pwT p h e f (0, 1, 0) p = (a0, a1, a2))
    (cq : (q1 + 1) % p = 0 % p) (cl : (l1 + 1) % p = a1 % p)
    (k0 : (s0 * b + t0 * a0) % p = 1 % p)
    (k1 : (s0 * q1 + s1 * b + t0 * l1 + t1 * a0) % p = 0 % p)
    (k2 : (s1 * q1 + t0 * a2 + t1 * l1 + t2 * a0) % p = 0 % p)
    (k3 : (s0 * 2 + t1 * a2 + t2 * l1) % p = 0 % p)
    (k4 : (s1 * 2 + t2 * a2) % p = 0 % p) :
    ∀ z : ZMod p, 2 * z ^ 3 - z + (b : ZMod p) ≠ 0 := by
  intro z hz
  have hp : 0 < p := hpp.out.pos
  have E2 : (2 : ZMod p) * h = 1 := by
    have := cN ch
    push_cast at this
    exact this
  have Ee : (e : ZMod p) = h * b := by
    have := cN che
    push_cast at this
    exact this.symm
  have hev := ev_pw hp hz E2 Ee (0, 1, 0) f p hf
  rw [hpw] at hev
  have hz1 : ev z ((0, 1, 0) : T) = z := by simp [ev]
  rw [hz1, ZMod.pow_card] at hev
  simp only [ev] at hev
  have Eq1 := cN cq
  have El := cN cl
  have K0 := cN k0
  have K1 := cN k1
  have K2 := cN k2
  have K3 := cN k3
  have K4 := cN k4
  push_cast at Eq1 El K0 K1 K2 K3 K4
  have hQ : (b : ZMod p) + q1 * z + 2 * z ^ 3 = 0 := by linear_combination hz + z * Eq1
  have hL : (a0 : ZMod p) + l1 * z + a2 * z ^ 2 = 0 := by linear_combination hev + z * El
  have h10 : (1 : ZMod p) = 0 := by
    linear_combination ((s0 : ZMod p) + s1 * z) * hQ + ((t0 : ZMod p) + t1 * z + t2 * z ^ 2) * hL
      - K0 - z * K1 - z ^ 2 * K2 - z ^ 3 * K3 - z ^ 4 * K4
  exact one_ne_zero h10

theorem one_root {p b r t d f : ℕ} [hpp : Fact p.Prime] (hp2 : 2 < p)
    (c1 : (2 * t + 1) % p = (2 * r * r) % p) (c2 : (2 * r * t + b) % p = 0 % p)
    (c3 : (d + 4 * t) % p = (r * r) % p) (hf : (p - 1) / 2 < 2 ^ f)
    (c4 : pm p f d ((p - 1) / 2) % p = (p - 1) % p) :
    ∀ z : ZMod p, 2 * z ^ 3 - z + (b : ZMod p) = 0 → z = r := by
  intro z hz
  have e1 := cN c1
  have e2 := cN c2
  have e3 := cN c3
  push_cast at e1 e2 e3
  have e4 : (d : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have := cN c4
    rw [pm_cast p f d _ hf, Nat.cast_sub (by omega), ZMod.natCast_self] at this
    simpa using this
  have two := two_ne hp2
  have hodd : p % 2 = 1 := by
    rcases hpp.out.eq_two_or_odd with h | h
    · omega
    · exact h
  have fac : 2 * z ^ 3 - z + (b : ZMod p) = 2 * (z - r) * (z ^ 2 + r * z + t) := by
    linear_combination (-z) * e1 + e2
  rw [fac] at hz
  rcases mul_eq_zero.1 hz with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h two
    · exact sub_eq_zero.1 h
  · exfalso
    have hw : (2 * z + r) ^ 2 = (d : ZMod p) := by linear_combination 4 * h - e3
    by_cases hw0 : 2 * z + (r : ZMod p) = 0
    · rw [hw0] at hw
      have hd : (d : ZMod p) = 0 := by rw [← hw]; ring
      rw [hd, zero_pow (by omega)] at e4
      have h10 : (1 : ZMod p) = 0 := by linear_combination e4
      exact one_ne_zero h10
    · have hf1 := ZMod.pow_card_sub_one_eq_one hw0
      have hpow : (2 * z + (r : ZMod p)) ^ (p - 1) = (d : ZMod p) ^ ((p - 1) / 2) := by
        rw [← hw, ← pow_mul]
        congr 1
        omega
      rw [hf1, e4] at hpow
      exact two (by linear_combination hpow)

theorem three_root {p b r1 r2 r3 : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (c1 : (r1 + r2 + r3) % p = 0 % p)
    (c2 : (2 * (r1 * r2 + r1 * r3 + r2 * r3) + 1) % p = 0 % p)
    (c3 : (2 * (r1 * r2 * r3) + b) % p = 0 % p) :
    ∀ z : ZMod p, 2 * z ^ 3 - z + (b : ZMod p) = 0 → z = r1 ∨ z = r2 ∨ z = r3 := by
  intro z hz
  have e1 := cN c1
  have e2 := cN c2
  have e3 := cN c3
  push_cast at e1 e2 e3
  have fac : 2 * z ^ 3 - z + (b : ZMod p) = 2 * ((z - r1) * (z - r2) * (z - r3)) := by
    linear_combination (2 * z ^ 2) * e1 - z * e2 + e3
  rw [fac] at hz
  rcases mul_eq_zero.1 hz with h | h
  · exact absurd h (two_ne hp2)
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
  · exact Or.inr (Or.inr (sub_eq_zero.1 h))

/-! ## Closed backward basins -/

theorem basin {p : ℕ} [hpp : Fact p.Prime] (Bl : List ℕ) (h0 : 0 ∈ Bl) (h1 : 1 ∈ Bl)
    (hm : p - 1 ∈ Bl) (h2 : ∀ n ∈ Bl, n % p ≠ 2 % p)
    (cl : ∀ z : ZMod p, F p z ∈ Bl.map (fun n : ℕ => (n : ZMod p)) →
      z ∈ Bl.map (fun n : ℕ => (n : ZMod p))) :
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  intro H
  obtain ⟨j, hj⟩ := H 2
  have back : ∀ (j : ℕ) (z : ZMod p), (F p)^[j] z ∈ Bl.map (fun n : ℕ => (n : ZMod p)) →
      z ∈ Bl.map (fun n : ℕ => (n : ZMod p)) := by
    intro j
    induction j with
    | zero => intro z hz; simpa using hz
    | succ j ih =>
      intro z hz
      rw [Function.iterate_succ_apply] at hz
      exact cl z (ih _ hz)
  have hj' : (F p)^[j] (2 : ZMod p) = -1 ∨ (F p)^[j] (2 : ZMod p) = 0 ∨
      (F p)^[j] (2 : ZMod p) = 1 := hj
  have hin : (F p)^[j] (2 : ZMod p) ∈ Bl.map (fun n : ℕ => (n : ZMod p)) := by
    rcases hj' with h | h | h
    · rw [h]
      refine List.mem_map.2 ⟨p - 1, hm, ?_⟩
      rw [Nat.cast_sub hpp.out.one_lt.le, ZMod.natCast_self]
      simp
    · rw [h]
      exact List.mem_map.2 ⟨0, h0, by simp⟩
    · rw [h]
      exact List.mem_map.2 ⟨1, h1, by simp⟩
  obtain ⟨n, hn, hn2⟩ := List.mem_map.1 (back j 2 hin)
  apply h2 n hn
  have h22 : (n : ZMod p) = ((2 : ℕ) : ZMod p) := by
    rw [hn2]
    norm_num
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h22

theorem pre_of {p b : ℕ} (z : ZMod p) (hbz : (b : ZMod p) = F p z) :
    2 * z ^ 3 - z + (b : ZMod p) = 0 := by
  rw [hbz]
  simp only [F]
  ring

/-! ## Short avoiding cycles -/

def fN (p z : ℕ) : ℕ := z * (1 + 2 * ng p (z * z)) % p

theorem fN_cast {p : ℕ} (hp : 0 < p) (z : ℕ) : ((fN p z : ℕ) : ZMod p) = F p (z : ZMod p) := by
  unfold fN F
  rw [ZMod.natCast_mod]
  push_cast [ng_cast hp]
  ring

theorem it_cast {p : ℕ} (hp : 0 < p) (n z : ℕ) :
    (((fN p)^[n] z : ℕ) : ZMod p) = (F p)^[n] (z : ZMod p) :=
  (Function.Semiconj.iterate_right (f := fun n : ℕ => (n : ZMod p)) (fun z => fN_cast hp z) n) z

def chk (p : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, z, x => z == x
  | n + 1, z, x => (z != 0 && z != 1 && z != p - 1) && chk p n (fN p z) x

theorem chk_sound (p : ℕ) : ∀ n z x, chk p n z x = true →
    (∀ i < n, (fN p)^[i] z ≠ 0 ∧ (fN p)^[i] z ≠ 1 ∧ (fN p)^[i] z ≠ p - 1) ∧
      (fN p)^[n] z = x := by
  intro n
  induction n with
  | zero =>
    intro z x h
    simp only [chk, beq_iff_eq] at h
    exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), h⟩
  | succ n ih =>
    intro z x h
    simp only [chk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, hr⟩ := h
    obtain ⟨hA, hB⟩ := ih _ _ hr
    refine ⟨?_, by rw [Function.iterate_succ_apply]; exact hB⟩
    intro i hi
    cases i with
    | zero => exact ⟨h0, h1, h2⟩
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact hA i (by omega)

theorem zmod_ne {p w : ℕ} (hp : 1 < p) (hw : w < p) (h0 : w ≠ 0) (h1 : w ≠ 1) (h2 : w ≠ p - 1) :
    (w : ZMod p) ≠ -1 ∧ (w : ZMod p) ≠ 0 ∧ (w : ZMod p) ≠ 1 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h' : ((w + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by omega) h'
    omega
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact h0 (Nat.eq_zero_of_dvd_of_lt h hw)
  · have h' : (w : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp] at h'
    exact h1 h'

theorem cyc {p : ℕ} (x m : ℕ) (hp : 1 < p) (hx : x < p) (hm : 0 < m) (hc : chk p m x x = true) :
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  intro H
  obtain ⟨j, hj⟩ := H (x : ZMod p)
  have hp0 : 0 < p := by omega
  obtain ⟨hA, hB⟩ := chk_sound p m x x hc
  have hper : Function.IsPeriodicPt (F p) m (x : ZMod p) := by
    show (F p)^[m] (x : ZMod p) = x
    rw [← it_cast hp0, hB]
  have e : (F p)^[j] (x : ZMod p) = (((fN p)^[j % m] x : ℕ) : ZMod p) := by
    rw [it_cast hp0]
    exact (hper.iterate_mod_apply j).symm
  have hlt : (fN p)^[j % m] x < p := by
    rcases Nat.eq_zero_or_pos (j % m) with h0 | h0
    · rw [h0]
      exact hx
    · obtain ⟨i, hi⟩ : ∃ i, j % m = i + 1 := ⟨j % m - 1, by omega⟩
      rw [hi, Function.iterate_succ_apply']
      exact Nat.mod_lt _ hp0
  obtain ⟨a0, a1, a2⟩ := hA (j % m) (Nat.mod_lt _ hm)
  obtain ⟨n1, n0, n1'⟩ := zmod_ne hp hlt a0 a1 a2
  have hj' : (F p)^[j] (x : ZMod p) = -1 ∨ (F p)^[j] (x : ZMod p) = 0 ∨
      (F p)^[j] (x : ZMod p) = 1 := hj
  rw [e] at hj'
  rcases hj' with h | h | h
  · exact n1 h
  · exact n0 h
  · exact n1' h

def P14 : ℕ := 44560482149

set_option maxRecDepth 100000 in
theorem uP14 : (U 14).2 = P14 := by decide +kernel

def BL14 : List ℕ := [0, 1, 44560482148, 13051463048, 31509019100, 3268508980, 9303026799, 10282344317, 24975111033, 13009570000, 39805207348, 21633396368, 20234049240, 13051463049, 31509019101, 19585371116, 34278137832, 35257455350, 31550912149, 4755274801, 22927085781, 24326432909, 41291973169]

theorem c14_0 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((0 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 0) (r := 0) (t := 22280241074) (d := 2) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨0, (by decide +kernel), rfl⟩

theorem c14_1 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((1 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rcases three_root (p := P14) (b := 1) (r1 := 13051463049) (r2 := 31509019101) (r3 := 44560482148)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨13051463049, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨31509019101, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨44560482148, (by decide +kernel), rfl⟩

theorem c14_2 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((44560482148 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rcases three_root (p := P14) (b := 44560482148) (r1 := 1) (r2 := 13051463048) (r3 := 31509019100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨13051463048, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨31509019100, (by decide +kernel), rfl⟩

theorem c14_3 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((13051463048 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rcases three_root (p := P14) (b := 13051463048) (r1 := 9303026799) (r2 := 10282344317) (r3 := 24975111033)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨9303026799, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨10282344317, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨24975111033, (by decide +kernel), rfl⟩

theorem c14_4 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((31509019100 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 31509019100) (r := 3268508980) (t := 8788644583) (d := 40474789475) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨3268508980, (by decide +kernel), rfl⟩

theorem c14_5 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((3268508980 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 3268508980) (h := 22280241075) (e := 1634254490) (f := 36)
    (a0 := 7601865838) (a1 := 19291518709) (a2 := 21754884635) (q1 := 44560482148) (l1 := 19291518708)
    (s0 := 4491718719) (s1 := 21705258828) (t0 := 34140603291) (t1 := 16639397987) (t2 := 9504751939)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_6 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((9303026799 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 9303026799) (h := 22280241075) (e := 26931754474) (f := 36)
    (a0 := 23002657921) (a1 := 2392275309) (a2 := 20112990535) (q1 := 44560482148) (l1 := 2392275308)
    (s0 := 35508677043) (s1 := 26338411766) (t0 := 39143617851) (t1 := 29363145047) (t2 := 40698084508)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_7 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((10282344317 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 10282344317) (r := 13009570000) (t := 28869324902) (d := 24793230667) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨13009570000, (by decide +kernel), rfl⟩

theorem c14_8 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((24975111033 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 24975111033) (h := 22280241075) (e := 34767796591) (f := 36)
    (a0 := 15468826320) (a1 := 40779381562) (a2 := 42714485338) (q1 := 44560482148) (l1 := 40779381561)
    (s0 := 27598534311) (s1 := 43200858211) (t0 := 14669070729) (t1 := 31216353831) (t2 := 2399266773)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_9 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((13009570000 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 13009570000) (r := 39805207348) (t := 23832240390) (d := 39904484203) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨39805207348, (by decide +kernel), rfl⟩

theorem c14_10 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((39805207348 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 39805207348) (r := 21633396368) (t := 41289119445) (d := 32094329187) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨21633396368, (by decide +kernel), rfl⟩

theorem c14_11 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((21633396368 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 21633396368) (r := 20234049240) (t := 3534806185) (d := 11675822520) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨20234049240, (by decide +kernel), rfl⟩

theorem c14_12 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((20234049240 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 20234049240) (h := 22280241075) (e := 10117024620) (f := 36)
    (a0 := 30103775246) (a1 := 20873395568) (a2 := 43370120709) (q1 := 44560482148) (l1 := 20873395567)
    (s0 := 2640884995) (s1 := 21674287979) (t0 := 32583395609) (t1 := 33219671387) (t2 := 37121621060)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_13 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((13051463049 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 13051463049) (r := 41291973169) (t := 8788644583) (d := 40474789475) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨41291973169, (by decide +kernel), rfl⟩

theorem c14_14 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((31509019101 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rcases three_root (p := P14) (b := 31509019101) (r1 := 19585371116) (r2 := 34278137832) (r3 := 35257455350)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨19585371116, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨34278137832, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨35257455350, (by decide +kernel), rfl⟩

theorem c14_15 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((19585371116 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 19585371116) (h := 22280241075) (e := 9792685558) (f := 36)
    (a0 := 29091655829) (a1 := 40779381562) (a2 := 1845996811) (q1 := 44560482148) (l1 := 40779381561)
    (s0 := 16961947838) (s1 := 43200858211) (t0 := 29891411420) (t1 := 31216353831) (t2 := 42161215376)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_16 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((34278137832 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 34278137832) (r := 31550912149) (t := 28869324902) (d := 24793230667) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨31550912149, (by decide +kernel), rfl⟩

theorem c14_17 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((35257455350 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 35257455350) (h := 22280241075) (e := 17628727675) (f := 36)
    (a0 := 21557824228) (a1 := 2392275309) (a2 := 24447491614) (q1 := 44560482148) (l1 := 2392275308)
    (s0 := 9051805106) (s1 := 26338411766) (t0 := 5416864298) (t1 := 29363145047) (t2 := 3862397641)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_18 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((31550912149 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 31550912149) (r := 4755274801) (t := 23832240390) (d := 39904484203) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4755274801, (by decide +kernel), rfl⟩

theorem c14_19 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((4755274801 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 4755274801) (r := 22927085781) (t := 41289119445) (d := 32094329187) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨22927085781, (by decide +kernel), rfl⟩

theorem c14_20 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((22927085781 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  rw [one_root (p := P14) (b := 22927085781) (r := 24326432909) (t := 3534806185) (d := 11675822520) (f := 35)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨24326432909, (by decide +kernel), rfl⟩

theorem c14_21 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((24326432909 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 24326432909) (h := 22280241075) (e := 34443457529) (f := 36)
    (a0 := 14456706903) (a1 := 20873395568) (a2 := 1190361440) (q1 := 44560482148) (l1 := 20873395567)
    (s0 := 41919597154) (s1 := 21674287979) (t0 := 11977086540) (t1 := 33219671387) (t2 := 7438861089)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c14_22 [Fact P14.Prime] (z : ZMod P14)
    (hc : 2 * z ^ 3 - z + ((41291973169 : ℕ) : ZMod P14) = 0) : z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  exact absurd hc (no_root (p := P14) (b := 41291973169) (h := 22280241075) (e := 42926227659) (f := 36)
    (a0 := 36958616311) (a1 := 19291518709) (a2 := 22805597514) (q1 := 44560482148) (l1 := 19291518708)
    (s0 := 40068763430) (s1 := 21705258828) (t0 := 10419878858) (t1 := 16639397987) (t2 := 35055730210)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem cl14 [Fact P14.Prime] : ∀ z : ZMod P14, F P14 z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) → z ∈ BL14.map (fun n : ℕ => (n : ZMod P14)) := by
  intro z hz
  obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hz
  have hc := pre_of z hbz
  simp only [BL14, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c14_0 z hc
  · exact c14_1 z hc
  · exact c14_2 z hc
  · exact c14_3 z hc
  · exact c14_4 z hc
  · exact c14_5 z hc
  · exact c14_6 z hc
  · exact c14_7 z hc
  · exact c14_8 z hc
  · exact c14_9 z hc
  · exact c14_10 z hc
  · exact c14_11 z hc
  · exact c14_12 z hc
  · exact c14_13 z hc
  · exact c14_14 z hc
  · exact c14_15 z hc
  · exact c14_16 z hc
  · exact c14_17 z hc
  · exact c14_18 z hc
  · exact c14_19 z hc
  · exact c14_20 z hc
  · exact c14_21 z hc
  · exact c14_22 z hc

set_option maxRecDepth 100000 in
theorem fin14 (p : ℕ) (hp : p = P14) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro hpr
  have : Fact P14.Prime := ⟨hpr⟩
  exact basin BL14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cl14

def P26 : ℕ := 68480406462161287469

set_option maxRecDepth 100000 in
theorem uP26 : (U 26).2 = P26 := by decide +kernel

def BL26 : List ℕ := [0, 1, 68480406462161287468, 20057446674355970888, 48422959787805316580, 32091810130433284578, 56724912111209026818, 9854298460660446492, 62546172939322598868, 64560341524339529578, 63017760204487869007, 20057446674355970889, 48422959787805316581, 3920064937821757891, 5934233522838688601, 58626108001500840977, 5462646257673418462, 36388596331728002891, 11755494350952260651]

theorem c26_0 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((0 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 0) (r := 0) (t := 34240203231080643734) (d := 2) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨0, (by decide +kernel), rfl⟩

theorem c26_1 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((1 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rcases three_root (p := P26) (b := 1) (r1 := 20057446674355970889) (r2 := 48422959787805316581) (r3 := 68480406462161287468)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨20057446674355970889, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨48422959787805316581, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨68480406462161287468, (by decide +kernel), rfl⟩

theorem c26_2 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((68480406462161287468 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rcases three_root (p := P26) (b := 68480406462161287468) (r1 := 1) (r2 := 20057446674355970888) (r3 := 48422959787805316580)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨20057446674355970888, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨48422959787805316580, (by decide +kernel), rfl⟩

theorem c26_3 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((20057446674355970888 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rcases three_root (p := P26) (b := 20057446674355970888) (r1 := 9854298460660446492) (r2 := 62546172939322598868) (r3 := 64560341524339529578)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨9854298460660446492, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨62546172939322598868, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨64560341524339529578, (by decide +kernel), rfl⟩

theorem c26_4 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((48422959787805316580 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 48422959787805316580) (r := 32091810130433284578) (t := 54371126903332633900) (d := 8087635445405316973) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨32091810130433284578, (by decide +kernel), rfl⟩

theorem c26_5 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((32091810130433284578 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 32091810130433284578) (r := 56724912111209026818) (t := 1907665636464179275) (d := 28517206321688105910) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨56724912111209026818, (by decide +kernel), rfl⟩

theorem c26_6 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((56724912111209026818 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 56724912111209026818) (h := 34240203231080643735) (e := 28362456055604513409) (f := 66)
    (a0 := 58394123566272911904) (a1 := 54740842442522555958) (a2 := 30258848687665126695) (q1 := 68480406462161287468) (l1 := 54740842442522555957)
    (s0 := 19937989403096518156) (s1 := 32085281099829476493) (t0 := 46936197662002732924) (t1 := 41358264462933892727) (t2 := 34373777712810536940)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_7 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((9854298460660446492 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 9854298460660446492) (r := 63017760204487869007) (t := 24669902191351269346) (d := 28710903119188123166) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨63017760204487869007, (by decide +kernel), rfl⟩

theorem c26_8 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((62546172939322598868 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 62546172939322598868) (h := 34240203231080643735) (e := 31273086469661299434) (f := 66)
    (a0 := 9861539284172875082) (a1 := 29751969157129361128) (a2 := 38895788609642662223) (q1 := 68480406462161287468) (l1 := 29751969157129361127)
    (s0 := 64779497564938745036) (s1 := 9911302556623939906) (t0 := 42290584294419546295) (t1 := 42488222126456577387) (t2 := 39673677893582561299)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_9 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((64560341524339529578 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 64560341524339529578) (h := 34240203231080643735) (e := 32280170762169764789) (f := 66)
    (a0 := 59872888607866125014) (a1 := 3545542592646635691) (a2 := 25822553562885487365) (q1 := 68480406462161287468) (l1 := 3545542592646635690)
    (s0 := 52261452337948976969) (s1 := 8336948119260223169) (t0 := 8712624695952451136) (t1 := 68138688356737246442) (t2 := 16519978811418446696)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_10 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((63017760204487869007 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 63017760204487869007) (h := 34240203231080643735) (e := 65749083333324578238) (f := 66)
    (a0 := 16551369460856771564) (a1 := 58465538453527737036) (a2 := 18826298079590972777) (q1 := 68480406462161287468) (l1 := 58465538453527737035)
    (s0 := 47225575683580654927) (s1 := 36142615115738898116) (t0 := 22040567448211870418) (t1 := 22771552368894950559) (t2 := 52012812500095990907)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_11 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((20057446674355970889 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 20057446674355970889) (r := 36388596331728002891) (t := 54371126903332633900) (d := 8087635445405316973) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨36388596331728002891, (by decide +kernel), rfl⟩

theorem c26_12 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((48422959787805316581 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rcases three_root (p := P26) (b := 48422959787805316581) (r1 := 3920064937821757891) (r2 := 5934233522838688601) (r3 := 58626108001500840977)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨3920064937821757891, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨5934233522838688601, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨58626108001500840977, (by decide +kernel), rfl⟩

theorem c26_13 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((3920064937821757891 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 3920064937821757891) (h := 34240203231080643735) (e := 36200235699991522680) (f := 66)
    (a0 := 8607517854295162455) (a1 := 3545542592646635691) (a2 := 42657852899275800104) (q1 := 68480406462161287468) (l1 := 3545542592646635690)
    (s0 := 16218954124212310500) (s1 := 8336948119260223169) (t0 := 59767781766208836333) (t1 := 68138688356737246442) (t2 := 51960427650742840773)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_14 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((5934233522838688601 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 5934233522838688601) (h := 34240203231080643735) (e := 37207319992499988035) (f := 66)
    (a0 := 58618867177988412387) (a1 := 29751969157129361128) (a2 := 29584617852518625246) (q1 := 68480406462161287468) (l1 := 29751969157129361127)
    (s0 := 3700908897222542433) (s1 := 9911302556623939906) (t0 := 26189822167741741174) (t1 := 42488222126456577387) (t2 := 28806728568578726170)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_15 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((58626108001500840977 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 58626108001500840977) (r := 5462646257673418462) (t := 24669902191351269346) (d := 28710903119188123166) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨5462646257673418462, (by decide +kernel), rfl⟩

theorem c26_16 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((5462646257673418462 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 5462646257673418462) (h := 34240203231080643735) (e := 2731323128836709231) (f := 66)
    (a0 := 51929037001304515905) (a1 := 58465538453527737036) (a2 := 49654108382570314692) (q1 := 68480406462161287468) (l1 := 58465538453527737035)
    (s0 := 21254830778580632542) (s1 := 36142615115738898116) (t0 := 46439839013949417051) (t1 := 22771552368894950559) (t2 := 16467593962065296562)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c26_17 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((36388596331728002891 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  rw [one_root (p := P26) (b := 36388596331728002891) (r := 11755494350952260651) (t := 1907665636464179275) (d := 28517206321688105910) (f := 65)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨11755494350952260651, (by decide +kernel), rfl⟩

theorem c26_18 [Fact P26.Prime] (z : ZMod P26)
    (hc : 2 * z ^ 3 - z + ((11755494350952260651 : ℕ) : ZMod P26) = 0) : z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  exact absurd hc (no_root (p := P26) (b := 11755494350952260651) (h := 34240203231080643735) (e := 40117950406556774060) (f := 66)
    (a0 := 10086282895888375565) (a1 := 54740842442522555958) (a2 := 38221557774496160774) (q1 := 68480406462161287468) (l1 := 54740842442522555957)
    (s0 := 48542417059064769313) (s1 := 32085281099829476493) (t0 := 21544208800158554545) (t1 := 41358264462933892727) (t2 := 34106628749350750529)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem cl26 [Fact P26.Prime] : ∀ z : ZMod P26, F P26 z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) → z ∈ BL26.map (fun n : ℕ => (n : ZMod P26)) := by
  intro z hz
  obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hz
  have hc := pre_of z hbz
  simp only [BL26, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c26_0 z hc
  · exact c26_1 z hc
  · exact c26_2 z hc
  · exact c26_3 z hc
  · exact c26_4 z hc
  · exact c26_5 z hc
  · exact c26_6 z hc
  · exact c26_7 z hc
  · exact c26_8 z hc
  · exact c26_9 z hc
  · exact c26_10 z hc
  · exact c26_11 z hc
  · exact c26_12 z hc
  · exact c26_13 z hc
  · exact c26_14 z hc
  · exact c26_15 z hc
  · exact c26_16 z hc
  · exact c26_17 z hc
  · exact c26_18 z hc

set_option maxRecDepth 100000 in
theorem fin26 (p : ℕ) (hp : p = P26) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro hpr
  have : Fact P26.Prime := ⟨hpr⟩
  exact basin BL26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cl26

def P29 : ℕ := 13558774610046711780701

set_option maxRecDepth 100000 in
theorem uP29 : (U 29).2 = P29 := by decide +kernel

def BL29 : List ℕ := [0, 1, 13558774610046711780700, 3971273138702695316401, 9587501471344016464299, 1030223553742183380620, 4963340048672155349992, 9245653441913426911342, 12908555729507841300068, 9553994467594981673088, 11440392843346703977356, 12142836514788953607712, 3532646013641136198338, 10577475323665232395499, 13007427882787054967565, 4547143005594494363995, 10874512333670006019218, 12995617003711914877400, 11158330923232749042005, 5241294580029670614065, 13529708251481306192479, 5739462865776709340067, 8585060114313138932884, 12793026240003575288451, 7645168346909842038887, 7909500158669803192577, 11562880714513778329938, 13075882956351377804907, 3370138078357373021325, 11380837752784095037640, 12366573388951955502437, 149107673694239685022, 11573655362045141091414, 8692056085044247528019, 652500746325765824484, 5577979177820342488274, 7328294685900603467943, 507974767826176275941, 5070912474796376420308, 4935409301135349462067, 8825929094594089410010, 6269395474677528621193, 8577037240494585214395, 3971273138702695316402, 9587501471344016464300, 1415938095257758172989, 551346727259656813136, 2981299286381479385202, 10026128596405575582363, 2400443686813962738696, 8317480030017041166636, 29066358565405588222, 765748370043136492250, 4973714495733572847817, 7819311744270002440634, 482891653695333975794, 1192201221094756278264, 2177936857262616743061, 10188636531689338759376, 4732845515452622370691, 7289379135369183159508, 4981737369552126566306, 6230479924146108312758, 7980795432226369292427, 12906273863720945956217, 13050799842220535504760, 8487862135250335360393, 8623365308911362318634, 13409666936352472095679, 1985119248001570689287, 4866718525002464252682, 1995893895532933450763, 5649274451376908588124, 5913606263136869741814, 2684262276376705761483, 563157606334796903301, 9011631604452217416706, 12528551056304528400081, 650218880538870480633, 4313121168133284869359, 8595434561374556430709, 4004780142451730107613, 2118381766700007803345]

theorem c29_0 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((0 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 0) (r := 0) (t := 6779387305023355890350) (d := 2) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨0, (by decide +kernel), rfl⟩

theorem c29_1 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 1) (r1 := 3971273138702695316402) (r2 := 9587501471344016464300) (r3 := 13558774610046711780700)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨3971273138702695316402, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨9587501471344016464300, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨13558774610046711780700, (by decide +kernel), rfl⟩

theorem c29_2 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13558774610046711780700 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 13558774610046711780700) (r1 := 1) (r2 := 3971273138702695316401) (r3 := 9587501471344016464299)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨3971273138702695316401, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨9587501471344016464299, (by decide +kernel), rfl⟩

theorem c29_3 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((3971273138702695316401 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 3971273138702695316401) (r := 12142836514788953607712) (t := 5270648945608386411532) (d := 4526215078244908436456) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨12142836514788953607712, (by decide +kernel), rfl⟩

theorem c29_4 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((9587501471344016464299 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 9587501471344016464299) (r := 1030223553742183380620) (t := 4929203596474982408575) (d := 5550551125645120445327) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨1030223553742183380620, (by decide +kernel), rfl⟩

theorem c29_5 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1030223553742183380620 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 1030223553742183380620) (r1 := 4963340048672155349992) (r2 := 9245653441913426911342) (r3 := 12908555729507841300068)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨4963340048672155349992, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨9245653441913426911342, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨12908555729507841300068, (by decide +kernel), rfl⟩

theorem c29_6 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4963340048672155349992 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4963340048672155349992) (h := 6779387305023355890351) (e := 2481670024336077674996) (f := 74)
    (a0 := 3119050859076810894154) (a1 := 7296048834738667107447) (a2 := 4201622032816279098239) (q1 := 13558774610046711780700) (l1 := 7296048834738667107446)
    (s0 := 13217765346466902131363) (s1 := 10596666406785167683979) (t0 := 6822264891273836133935) (t1 := 4649947628268612982793) (t2 := 2449132513455636061358)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_7 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((9245653441913426911342 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 9245653441913426911342) (h := 6779387305023355890351) (e := 4622826720956713455671) (f := 74)
    (a0 := 1844425301233044842435) (a1 := 12953492352376487709399) (a2 := 8025498706347577253396) (q1 := 13558774610046711780700) (l1 := 12953492352376487709398)
    (s0 := 985171262882677099753) (s1 := 9169076983118168827021) (t0 := 11494964004040380598116) (t1 := 13176177177032932446832) (t2 := 11724707721718128075060)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_8 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12908555729507841300068 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 12908555729507841300068) (r := 9553994467594981673088) (t := 7842385609729472234037) (d := 10369779695928362749642) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨9553994467594981673088, (by decide +kernel), rfl⟩

theorem c29_9 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((9553994467594981673088 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 9553994467594981673088) (r := 11440392843346703977356) (t := 9814096263272897604460) (d := 4454647735298086638373) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨11440392843346703977356, (by decide +kernel), rfl⟩

theorem c29_10 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((11440392843346703977356 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 11440392843346703977356) (h := 6779387305023355890351) (e := 5720196421673351988678) (f := 74)
    (a0 := 8113625923792894036121) (a1 := 5654737245042493933037) (a2 := 2776671448714741453039) (q1 := 13558774610046711780700) (l1 := 5654737245042493933036)
    (s0 := 11338819051749009454196) (s1 := 8700068718628966022919) (t0 := 5797904757971168126028) (t1 := 13409608875077568372384) (t2 := 6947163497465177730279)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_11 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12142836514788953607712 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 12142836514788953607712) (r1 := 3532646013641136198338) (r2 := 10577475323665232395499) (r3 := 13007427882787054967565)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨3532646013641136198338, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨10577475323665232395499, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨13007427882787054967565, (by decide +kernel), rfl⟩

theorem c29_12 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((3532646013641136198338 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 3532646013641136198338) (r := 11158330923232749042005) (t := 3434314928192265645709) (d := 10035217130493270733925) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨11158330923232749042005, (by decide +kernel), rfl⟩

theorem c29_13 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((10577475323665232395499 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 10577475323665232395499) (r := 10874512333670006019218) (t := 5362952045610356523697) (d := 4249305778238998099961) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨10874512333670006019218, (by decide +kernel), rfl⟩

theorem c29_14 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13007427882787054967565 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 13007427882787054967565) (r := 4547143005594494363995) (t := 3821223140368421309970) (d := 8874492493964803741142) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4547143005594494363995, (by decide +kernel), rfl⟩

theorem c29_15 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4547143005594494363995 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4547143005594494363995) (h := 6779387305023355890351) (e := 9052958807820603072348) (f := 74)
    (a0 := 473518372324534506311) (a1 := 546638506845261943683) (a2 := 12138219493073108261768) (q1 := 13558774610046711780700) (l1 := 546638506845261943682)
    (s0 := 7702763062036639095913) (s1 := 9765866452770760040666) (t0 := 6100486845331672328227) (t1 := 13373083159447782918001) (t2 := 10236643801072010095654)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_16 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((10874512333670006019218 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 10874512333670006019218) (r := 12995617003711914877400) (t := 9747632868386277096479) (d := 4654037919957948162316) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨12995617003711914877400, (by decide +kernel), rfl⟩

theorem c29_17 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12995617003711914877400 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 12995617003711914877400) (h := 6779387305023355890351) (e := 6497808501855957438700) (f := 74)
    (a0 := 5677001250779765815973) (a1 := 12567196455545114458739) (a2 := 10086545467754126113483) (q1 := 13558774610046711780700) (l1 := 12567196455545114458738)
    (s0 := 6825582695262763755802) (s1 := 1689575685085259376544) (t0 := 9054866330585132602042) (t1 := 1930987963207451247509) (t2 := 3425179370630611422494)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_18 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((11158330923232749042005 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 11158330923232749042005) (r := 5241294580029670614065) (t := 12258335308562223627651) (d := 10680705209476820349501) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨5241294580029670614065, (by decide +kernel), rfl⟩

theorem c29_19 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5241294580029670614065 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 5241294580029670614065) (r := 13529708251481306192479) (t := 6130298534385430932932) (d := 1947266311913774872256) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨13529708251481306192479, (by decide +kernel), rfl⟩

theorem c29_20 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13529708251481306192479 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 13529708251481306192479) (r1 := 5739462865776709340067) (r2 := 8585060114313138932884) (r3 := 12793026240003575288451)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨5739462865776709340067, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨8585060114313138932884, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨12793026240003575288451, (by decide +kernel), rfl⟩

theorem c29_21 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5739462865776709340067 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 5739462865776709340067) (r := 13075882956351377804907) (t := 9667461436713973714340) (d := 4894552214974858308733) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨13075882956351377804907, (by decide +kernel), rfl⟩

theorem c29_22 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8585060114313138932884 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 8585060114313138932884) (h := 6779387305023355890351) (e := 4292530057156569466442) (f := 74)
    (a0 := 11271985534995353070747) (a1 := 12959280645090743768287) (a2 := 6860367225154076129862) (q1 := 13558774610046711780700) (l1 := 12959280645090743768286)
    (s0 := 2479783392531051521873) (s1 := 10953965044625185889809) (t0 := 7887062440113195584820) (t1 := 6989836313929787653021) (t2 := 10154769284646472457781)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_23 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12793026240003575288451 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 12793026240003575288451) (r1 := 7645168346909842038887) (r2 := 7909500158669803192577) (r3 := 11562880714513778329938)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨7645168346909842038887, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨7909500158669803192577, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨11562880714513778329938, (by decide +kernel), rfl⟩

theorem c29_24 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7645168346909842038887 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 7645168346909842038887) (h := 6779387305023355890351) (e := 10601971478478276909794) (f := 74)
    (a0 := 12668439507608717981070) (a1 := 1378853972428210401661) (a2 := 2671005307313981398893) (q1 := 13558774610046711780700) (l1 := 1378853972428210401660)
    (s0 := 7687904947945002293648) (s1 := 9292249359202295901979) (t0 := 9331288420864353068412) (t1 := 9184825494458853949572) (t2 := 10011453260233094737974)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_25 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7909500158669803192577 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 7909500158669803192577) (h := 6779387305023355890351) (e := 10734137384358257486639) (f := 74)
    (a0 := 2618513316615441312815) (a1 := 4142681161583179450555) (a2 := 5703234660200387842256) (q1 := 13558774610046711780700) (l1 := 4142681161583179450554)
    (s0 := 342410503484585330133) (s1 := 2772736943488531139347) (t0 := 1127293334203417084644) (t1 := 6505817829140704739246) (t2 := 4473659947236072684513)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_26 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((11562880714513778329938 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 11562880714513778329938) (h := 6779387305023355890351) (e := 5781440357256889164969) (f := 74)
    (a0 := 1324395736028880826911) (a1 := 12719349178272253936005) (a2 := 9585587401960069299968) (q1 := 13558774610046711780700) (l1 := 12719349178272253936004)
    (s0 := 10211900775156175796537) (s1 := 10317253620312239363129) (t0 := 6177289673821114147167) (t1 := 12612349996669346963425) (t2 := 12558867406716723600634)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_27 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13075882956351377804907 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 13075882956351377804907) (r1 := 3370138078357373021325) (r2 := 11380837752784095037640) (r3 := 12366573388951955502437)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨3370138078357373021325, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨11380837752784095037640, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨12366573388951955502437, (by decide +kernel), rfl⟩

theorem c29_28 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((3370138078357373021325 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 3370138078357373021325) (r := 8825929094594089410010) (t := 1889063127227190392497) (d := 1112197923341784712860) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8825929094594089410010, (by decide +kernel), rfl⟩

theorem c29_29 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((11380837752784095037640 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 11380837752784095037640) (r1 := 652500746325765824484) (r2 := 5577979177820342488274) (r3 := 7328294685900603467943)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨652500746325765824484, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨5577979177820342488274, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨7328294685900603467943, (by decide +kernel), rfl⟩

theorem c29_30 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12366573388951955502437 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 12366573388951955502437) (r := 149107673694239685022) (t := 6716816413844435903068) (d := 187712673536759961848) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨149107673694239685022, (by decide +kernel), rfl⟩

theorem c29_31 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((149107673694239685022 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 149107673694239685022) (r := 11573655362045141091414) (t := 10386164808130010916406) (d := 2738442100726746702535) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨11573655362045141091414, (by decide +kernel), rfl⟩

theorem c29_32 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((11573655362045141091414 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 11573655362045141091414) (r := 8692056085044247528019) (t := 10182903063104594715864) (d := 3348227335802995304161) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8692056085044247528019, (by decide +kernel), rfl⟩

theorem c29_33 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8692056085044247528019 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 8692056085044247528019) (h := 6779387305023355890351) (e := 11125415347545479654360) (f := 74)
    (a0 := 1097640475255044843944) (a1 := 2896668529383492987830) (a2 := 10265853184281577248869) (q1 := 13558774610046711780700) (l1 := 2896668529383492987829)
    (s0 := 4234811502029093227517) (s1 := 12474199031424857159483) (t0 := 13324573977303202414425) (t1 := 4800805202469716849160) (t2 := 3995523323995662630660)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_34 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((652500746325765824484 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 652500746325765824484) (h := 6779387305023355890351) (e := 326250373162882912242) (f := 74)
    (a0 := 5011412496721700258298) (a1 := 2789636854308190233723) (a2 := 12083311729928322786508) (q1 := 13558774610046711780700) (l1 := 2789636854308190233722)
    (s0 := 7915415437397592269529) (s1 := 9983608376368510202458) (t0 := 7442581205598278615605) (t1 := 942219277622173983177) (t2 := 6265268483416976708780)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_35 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5577979177820342488274 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 5577979177820342488274) (r := 507974767826176275941) (t := 9779200320936419286962) (d := 4559335562307521590867) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨507974767826176275941, (by decide +kernel), rfl⟩

theorem c29_36 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7328294685900603467943 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 7328294685900603467943) (h := 6779387305023355890351) (e := 10443534647973657624322) (f := 74)
    (a0 := 8283033605477089846039) (a1 := 11184756006674661145429) (a2 := 2268448403662154023285) (q1 := 13558774610046711780700) (l1 := 11184756006674661145428)
    (s0 := 4327674791992802886904) (s1 := 2104874394853815247808) (t0 := 5925981715990512727659) (t1 := 13419583969986715710293) (t2 := 7071155668459731355140)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_37 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((507974767826176275941 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 507974767826176275941) (r := 5070912474796376420308) (t := 10566311128417299080977) (d := 2198003139864882208822) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨5070912474796376420308, (by decide +kernel), rfl⟩

theorem c29_38 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5070912474796376420308 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 5070912474796376420308) (r := 4935409301135349462067) (t := 1071231075051344741375) (d := 3565694079869321666226) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4935409301135349462067, (by decide +kernel), rfl⟩

theorem c29_39 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4935409301135349462067 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4935409301135349462067) (h := 6779387305023355890351) (e := 9247091955591030621384) (f := 74)
    (a0 := 10083746462464823758743) (a1 := 8940411262470630562162) (a2 := 10425084442745664065874) (q1 := 13558774610046711780700) (l1 := 8940411262470630562161)
    (s0 := 7475097128319567517902) (s1 := 8730142551879478545731) (t0 := 12230214446458895716618) (t1 := 7625921250330933118922) (t2 := 7119370658064495907076)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_40 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8825929094594089410010 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 8825929094594089410010) (r := 6269395474677528621193) (t := 11476696132707890026591) (d := 13025622737039821152681) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨6269395474677528621193, (by decide +kernel), rfl⟩

theorem c29_41 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((6269395474677528621193 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 6269395474677528621193) (r := 8577037240494585214395) (t := 5411871794580880451849) (d := 4102546531327426315505) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8577037240494585214395, (by decide +kernel), rfl⟩

theorem c29_42 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8577037240494585214395 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 8577037240494585214395) (h := 6779387305023355890351) (e := 11067905925270648497548) (f := 74)
    (a0 := 5689190202108764976287) (a1 := 11380942420924436447988) (a2 := 10049978613767128632541) (q1 := 13558774610046711780700) (l1 := 11380942420924436447987)
    (s0 := 9527302973189315255822) (s1 := 4811854262647232212214) (t0 := 1193126972863205847242) (t1 := 991253331112904832102) (t2 := 13488189687736677387135)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_43 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((3971273138702695316402 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 3971273138702695316402) (r := 12528551056304528400081) (t := 4929203596474982408575) (d := 5550551125645120445327) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨12528551056304528400081, (by decide +kernel), rfl⟩

theorem c29_44 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((9587501471344016464300 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 9587501471344016464300) (r := 1415938095257758172989) (t := 5270648945608386411532) (d := 4526215078244908436456) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨1415938095257758172989, (by decide +kernel), rfl⟩

theorem c29_45 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1415938095257758172989 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 1415938095257758172989) (r1 := 551346727259656813136) (r2 := 2981299286381479385202) (r3 := 10026128596405575582363)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨551346727259656813136, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨2981299286381479385202, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨10026128596405575582363, (by decide +kernel), rfl⟩

theorem c29_46 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((551346727259656813136 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 551346727259656813136) (r := 9011631604452217416706) (t := 3821223140368421309970) (d := 8874492493964803741142) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨9011631604452217416706, (by decide +kernel), rfl⟩

theorem c29_47 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((2981299286381479385202 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 2981299286381479385202) (r := 2684262276376705761483) (t := 5362952045610356523697) (d := 4249305778238998099961) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨2684262276376705761483, (by decide +kernel), rfl⟩

theorem c29_48 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((10026128596405575582363 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 10026128596405575582363) (r := 2400443686813962738696) (t := 3434314928192265645709) (d := 10035217130493270733925) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨2400443686813962738696, (by decide +kernel), rfl⟩

theorem c29_49 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((2400443686813962738696 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 2400443686813962738696) (r := 8317480030017041166636) (t := 12258335308562223627651) (d := 10680705209476820349501) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8317480030017041166636, (by decide +kernel), rfl⟩

theorem c29_50 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8317480030017041166636 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 8317480030017041166636) (r := 29066358565405588222) (t := 6130298534385430932932) (d := 1947266311913774872256) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨29066358565405588222, (by decide +kernel), rfl⟩

theorem c29_51 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((29066358565405588222 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 29066358565405588222) (r1 := 765748370043136492250) (r2 := 4973714495733572847817) (r3 := 7819311744270002440634)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨765748370043136492250, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨4973714495733572847817, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨7819311744270002440634, (by decide +kernel), rfl⟩

theorem c29_52 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((765748370043136492250 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 765748370043136492250) (r1 := 1995893895532933450763) (r2 := 5649274451376908588124) (r3 := 5913606263136869741814)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1995893895532933450763, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨5649274451376908588124, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨5913606263136869741814, (by decide +kernel), rfl⟩

theorem c29_53 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4973714495733572847817 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4973714495733572847817) (h := 6779387305023355890351) (e := 9266244552890142314259) (f := 74)
    (a0 := 2286789075051358709954) (a1 := 12959280645090743768287) (a2 := 6698407384892635650839) (q1 := 13558774610046711780700) (l1 := 12959280645090743768286)
    (s0 := 11078991217515660258828) (s1 := 10953965044625185889809) (t0 := 5671712169933516195881) (t1 := 6989836313929787653021) (t2 := 3404005325400239322920)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_54 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7819311744270002440634 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 7819311744270002440634) (r := 482891653695333975794) (t := 9667461436713973714340) (d := 4894552214974858308733) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨482891653695333975794, (by decide +kernel), rfl⟩

theorem c29_55 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((482891653695333975794 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 482891653695333975794) (r1 := 1192201221094756278264) (r2 := 2177936857262616743061) (r3 := 10188636531689338759376)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1192201221094756278264, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨2177936857262616743061, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨10188636531689338759376, (by decide +kernel), rfl⟩

theorem c29_56 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1192201221094756278264 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 1192201221094756278264) (r := 13409666936352472095679) (t := 6716816413844435903068) (d := 187712673536759961848) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨13409666936352472095679, (by decide +kernel), rfl⟩

theorem c29_57 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((2177936857262616743061 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 2177936857262616743061) (r1 := 6230479924146108312758) (r2 := 7980795432226369292427) (r3 := 12906273863720945956217)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨6230479924146108312758, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨7980795432226369292427, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨12906273863720945956217, (by decide +kernel), rfl⟩

theorem c29_58 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((10188636531689338759376 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 10188636531689338759376) (r := 4732845515452622370691) (t := 1889063127227190392497) (d := 1112197923341784712860) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4732845515452622370691, (by decide +kernel), rfl⟩

theorem c29_59 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4732845515452622370691 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 4732845515452622370691) (r := 7289379135369183159508) (t := 11476696132707890026591) (d := 13025622737039821152681) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨7289379135369183159508, (by decide +kernel), rfl⟩

theorem c29_60 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7289379135369183159508 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 7289379135369183159508) (r := 4981737369552126566306) (t := 5411871794580880451849) (d := 4102546531327426315505) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4981737369552126566306, (by decide +kernel), rfl⟩

theorem c29_61 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4981737369552126566306 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4981737369552126566306) (h := 6779387305023355890351) (e := 2490868684776063283153) (f := 74)
    (a0 := 7869584407937946804414) (a1 := 11380942420924436447988) (a2 := 3508795996279583148160) (q1 := 13558774610046711780700) (l1 := 11380942420924436447987)
    (s0 := 4031471636857396524879) (s1 := 4811854262647232212214) (t0 := 12365647637183505933459) (t1 := 991253331112904832102) (t2 := 70584922310034393566)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_62 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((6230479924146108312758 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 6230479924146108312758) (h := 6779387305023355890351) (e := 3115239962073054156379) (f := 74)
    (a0 := 5275741004569621934662) (a1 := 11184756006674661145429) (a2 := 11290326206384557757416) (q1 := 13558774610046711780700) (l1 := 11184756006674661145428)
    (s0 := 9231099818053908893797) (s1 := 2104874394853815247808) (t0 := 7632792894056199053042) (t1 := 13419583969986715710293) (t2 := 6487618941586980425561)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_63 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((7980795432226369292427 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 7980795432226369292427) (r := 13050799842220535504760) (t := 9779200320936419286962) (d := 4559335562307521590867) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨13050799842220535504760, (by decide +kernel), rfl⟩

theorem c29_64 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12906273863720945956217 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 12906273863720945956217) (h := 6779387305023355890351) (e := 13232524236883828868459) (f := 74)
    (a0 := 8547362113325011522403) (a1 := 2789636854308190233723) (a2 := 1475462880118388994193) (q1 := 13558774610046711780700) (l1 := 2789636854308190233722)
    (s0 := 5643359172649119511172) (s1 := 9983608376368510202458) (t0 := 6116193404448433165096) (t1 := 942219277622173983177) (t2 := 7293506126629735071921)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_65 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13050799842220535504760 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 13050799842220535504760) (r := 8487862135250335360393) (t := 10566311128417299080977) (d := 2198003139864882208822) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8487862135250335360393, (by decide +kernel), rfl⟩

theorem c29_66 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8487862135250335360393 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 8487862135250335360393) (r := 8623365308911362318634) (t := 1071231075051344741375) (d := 3565694079869321666226) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨8623365308911362318634, (by decide +kernel), rfl⟩

theorem c29_67 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8623365308911362318634 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 8623365308911362318634) (h := 6779387305023355890351) (e := 4311682654455681159317) (f := 74)
    (a0 := 3475028147581888021958) (a1 := 8940411262470630562162) (a2 := 3133690167301047714827) (q1 := 13558774610046711780700) (l1 := 8940411262470630562161)
    (s0 := 6083677481727144262799) (s1 := 8730142551879478545731) (t0 := 1328560163587816064083) (t1 := 7625921250330933118922) (t2 := 6439403951982215873625)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_68 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((13409666936352472095679 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 13409666936352472095679) (r := 1985119248001570689287) (t := 10386164808130010916406) (d := 2738442100726746702535) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨1985119248001570689287, (by decide +kernel), rfl⟩

theorem c29_69 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1985119248001570689287 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 1985119248001570689287) (r := 4866718525002464252682) (t := 10182903063104594715864) (d := 3348227335802995304161) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4866718525002464252682, (by decide +kernel), rfl⟩

theorem c29_70 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4866718525002464252682 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4866718525002464252682) (h := 6779387305023355890351) (e := 2433359262501232126341) (f := 74)
    (a0 := 12461134134791666936757) (a1 := 2896668529383492987830) (a2 := 3292921425765134531832) (q1 := 13558774610046711780700) (l1 := 2896668529383492987829)
    (s0 := 9323963108017618553184) (s1 := 12474199031424857159483) (t0 := 234200632743509366276) (t1 := 4800805202469716849160) (t2 := 9563251286051049150041)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_71 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((1995893895532933450763 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 1995893895532933450763) (h := 6779387305023355890351) (e := 7777334252789822615732) (f := 74)
    (a0 := 12234378874017830953790) (a1 := 12719349178272253936005) (a2 := 3973187208086642480733) (q1 := 13558774610046711780700) (l1 := 12719349178272253936004)
    (s0 := 3346873834890535984164) (s1 := 10317253620312239363129) (t0 := 7381484936225597633534) (t1 := 12612349996669346963425) (t2 := 999907203329988180067)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_72 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5649274451376908588124 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 5649274451376908588124) (h := 6779387305023355890351) (e := 2824637225688454294062) (f := 74)
    (a0 := 10940261293431270467886) (a1 := 4142681161583179450555) (a2 := 7855539949846323938445) (q1 := 13558774610046711780700) (l1 := 4142681161583179450554)
    (s0 := 13216364106562126450568) (s1 := 2772736943488531139347) (t0 := 12431481275843294696057) (t1 := 6505817829140704739246) (t2 := 9085114662810639096188)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_73 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((5913606263136869741814 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 5913606263136869741814) (h := 6779387305023355890351) (e := 2956803131568434870907) (f := 74)
    (a0 := 890335102437993799631) (a1 := 1378853972428210401661) (a2 := 10887769302732730381808) (q1 := 13558774610046711780700) (l1 := 1378853972428210401660)
    (s0 := 5870869662101709487053) (s1 := 9292249359202295901979) (t0 := 4227486189182358712289) (t1 := 9184825494458853949572) (t2 := 3547321349813617042727)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_74 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((2684262276376705761483 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 2684262276376705761483) (r := 563157606334796903301) (t := 9747632868386277096479) (d := 4654037919957948162316) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨563157606334796903301, (by decide +kernel), rfl⟩

theorem c29_75 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((563157606334796903301 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 563157606334796903301) (h := 6779387305023355890351) (e := 7060966108190754342001) (f := 74)
    (a0 := 7881773359266945964728) (a1 := 12567196455545114458739) (a2 := 3472229142292585667218) (q1 := 13558774610046711780700) (l1 := 12567196455545114458738)
    (s0 := 6733191914783948024899) (s1 := 1689575685085259376544) (t0 := 4503908279461579178659) (t1 := 1930987963207451247509) (t2 := 10133595239416100358207)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_76 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((9011631604452217416706 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 9011631604452217416706) (h := 6779387305023355890351) (e := 4505815802226108708353) (f := 74)
    (a0 := 13085256237722177274390) (a1 := 546638506845261943683) (a2 := 1420555116973603518933) (q1 := 13558774610046711780700) (l1 := 546638506845261943682)
    (s0 := 5856011548010072684788) (s1 := 9765866452770760040666) (t0 := 7458287764715039452474) (t1 := 13373083159447782918001) (t2 := 3322130808974701685047)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_77 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((12528551056304528400081 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rcases three_root (p := P29) (b := 12528551056304528400081) (r1 := 650218880538870480633) (r2 := 4313121168133284869359) (r3 := 8595434561374556430709)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨650218880538870480633, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨4313121168133284869359, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨8595434561374556430709, (by decide +kernel), rfl⟩

theorem c29_78 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((650218880538870480633 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 650218880538870480633) (r := 4004780142451730107613) (t := 7842385609729472234037) (d := 10369779695928362749642) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨4004780142451730107613, (by decide +kernel), rfl⟩

theorem c29_79 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4313121168133284869359 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 4313121168133284869359) (h := 6779387305023355890351) (e := 8935947889089998325030) (f := 74)
    (a0 := 11714349308813666938266) (a1 := 12953492352376487709399) (a2 := 5533275903699134527305) (q1 := 13558774610046711780700) (l1 := 12953492352376487709398)
    (s0 := 12573603347164034680948) (s1 := 9169076983118168827021) (t0 := 2063810606006331182585) (t1 := 13176177177032932446832) (t2 := 1834066888328583705641)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_80 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((8595434561374556430709 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 8595434561374556430709) (h := 6779387305023355890351) (e := 11077104585710634105705) (f := 74)
    (a0 := 10439723750969900886547) (a1 := 7296048834738667107447) (a2 := 9357152577230432682462) (q1 := 13558774610046711780700) (l1 := 7296048834738667107446)
    (s0 := 341009263579809649338) (s1 := 10596666406785167683979) (t0 := 6736509718772875646766) (t1 := 4649947628268612982793) (t2 := 11109642096591075719343)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c29_81 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((4004780142451730107613 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  rw [one_root (p := P29) (b := 4004780142451730107613) (r := 2118381766700007803345) (t := 9814096263272897604460) (d := 4454647735298086638373) (f := 73)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨2118381766700007803345, (by decide +kernel), rfl⟩

theorem c29_82 [Fact P29.Prime] (z : ZMod P29)
    (hc : 2 * z ^ 3 - z + ((2118381766700007803345 : ℕ) : ZMod P29) = 0) : z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  exact absurd hc (no_root (p := P29) (b := 2118381766700007803345) (h := 6779387305023355890351) (e := 7838578188373359792023) (f := 74)
    (a0 := 5445148686253817744580) (a1 := 5654737245042493933037) (a2 := 10782103161331970327662) (q1 := 13558774610046711780700) (l1 := 5654737245042493933036)
    (s0 := 2219955558297702326505) (s1 := 8700068718628966022919) (t0 := 7760869852075543654673) (t1 := 13409608875077568372384) (t2 := 6611611112581534050422)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem cl29 [Fact P29.Prime] : ∀ z : ZMod P29, F P29 z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) → z ∈ BL29.map (fun n : ℕ => (n : ZMod P29)) := by
  intro z hz
  obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hz
  have hc := pre_of z hbz
  simp only [BL29, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c29_0 z hc
  · exact c29_1 z hc
  · exact c29_2 z hc
  · exact c29_3 z hc
  · exact c29_4 z hc
  · exact c29_5 z hc
  · exact c29_6 z hc
  · exact c29_7 z hc
  · exact c29_8 z hc
  · exact c29_9 z hc
  · exact c29_10 z hc
  · exact c29_11 z hc
  · exact c29_12 z hc
  · exact c29_13 z hc
  · exact c29_14 z hc
  · exact c29_15 z hc
  · exact c29_16 z hc
  · exact c29_17 z hc
  · exact c29_18 z hc
  · exact c29_19 z hc
  · exact c29_20 z hc
  · exact c29_21 z hc
  · exact c29_22 z hc
  · exact c29_23 z hc
  · exact c29_24 z hc
  · exact c29_25 z hc
  · exact c29_26 z hc
  · exact c29_27 z hc
  · exact c29_28 z hc
  · exact c29_29 z hc
  · exact c29_30 z hc
  · exact c29_31 z hc
  · exact c29_32 z hc
  · exact c29_33 z hc
  · exact c29_34 z hc
  · exact c29_35 z hc
  · exact c29_36 z hc
  · exact c29_37 z hc
  · exact c29_38 z hc
  · exact c29_39 z hc
  · exact c29_40 z hc
  · exact c29_41 z hc
  · exact c29_42 z hc
  · exact c29_43 z hc
  · exact c29_44 z hc
  · exact c29_45 z hc
  · exact c29_46 z hc
  · exact c29_47 z hc
  · exact c29_48 z hc
  · exact c29_49 z hc
  · exact c29_50 z hc
  · exact c29_51 z hc
  · exact c29_52 z hc
  · exact c29_53 z hc
  · exact c29_54 z hc
  · exact c29_55 z hc
  · exact c29_56 z hc
  · exact c29_57 z hc
  · exact c29_58 z hc
  · exact c29_59 z hc
  · exact c29_60 z hc
  · exact c29_61 z hc
  · exact c29_62 z hc
  · exact c29_63 z hc
  · exact c29_64 z hc
  · exact c29_65 z hc
  · exact c29_66 z hc
  · exact c29_67 z hc
  · exact c29_68 z hc
  · exact c29_69 z hc
  · exact c29_70 z hc
  · exact c29_71 z hc
  · exact c29_72 z hc
  · exact c29_73 z hc
  · exact c29_74 z hc
  · exact c29_75 z hc
  · exact c29_76 z hc
  · exact c29_77 z hc
  · exact c29_78 z hc
  · exact c29_79 z hc
  · exact c29_80 z hc
  · exact c29_81 z hc
  · exact c29_82 z hc

set_option maxRecDepth 100000 in
theorem fin29 (p : ℕ) (hp : p = P29) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro hpr
  have : Fact P29.Prime := ⟨hpr⟩
  exact basin BL29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cl29

def P50 : ℕ := 161733217200188571081311986634082331709

set_option maxRecDepth 100000 in
theorem uP50 : (U 50).2 = P50 := by decide +kernel

def BL50 : List ℕ := [0, 1, 161733217200188571081311986634082331708, 47370562574818466708936539960450008968, 114362654625370104372375446673632322740, 47370562574818466708936539960450008969, 114362654625370104372375446673632322741]

theorem c50_0 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((0 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  rw [one_root (p := P50) (b := 0) (r := 0) (t := 80866608600094285540655993317041165854) (d := 2) (f := 126)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨0, (by decide +kernel), rfl⟩

theorem c50_1 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((1 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  rcases three_root (p := P50) (b := 1) (r1 := 47370562574818466708936539960450008969) (r2 := 114362654625370104372375446673632322741) (r3 := 161733217200188571081311986634082331708)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨47370562574818466708936539960450008969, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨114362654625370104372375446673632322741, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨161733217200188571081311986634082331708, (by decide +kernel), rfl⟩

theorem c50_2 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((161733217200188571081311986634082331708 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  rcases three_root (p := P50) (b := 161733217200188571081311986634082331708) (r1 := 1) (r2 := 47370562574818466708936539960450008968) (r3 := 114362654625370104372375446673632322740)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨47370562574818466708936539960450008968, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨114362654625370104372375446673632322740, (by decide +kernel), rfl⟩

theorem c50_3 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((47370562574818466708936539960450008968 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  exact absurd hc (no_root (p := P50) (b := 47370562574818466708936539960450008968) (h := 80866608600094285540655993317041165855) (e := 23685281287409233354468269980225004484) (f := 127)
    (a0 := 157690323432192483298689621931960559292) (a1 := 64966403389377090091696727146307354626) (a2 := 12128681303988263347867094106365317251) (q1 := 161733217200188571081311986634082331708) (l1 := 64966403389377090091696727146307354625)
    (s0 := 156432517040999605237294172581618218096) (s1 := 125296022894592016323476125754195125185) (t0 := 32821735077099661616794718869290902545) (t1 := 102010763388338117274077092530156613821) (t2 := 51139330664901322883060735919844306823)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c50_4 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((114362654625370104372375446673632322740 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  exact absurd hc (no_root (p := P50) (b := 114362654625370104372375446673632322740) (h := 80866608600094285540655993317041165855) (e := 57181327312685052186187723336816161370) (f := 127)
    (a0 := 78639899534779846681261685803608892221) (a1 := 44275731928151184014496380841792544546) (a2 := 87546735796037602118838915857337986755) (q1 := 161733217200188571081311986634082331708) (l1 := 44275731928151184014496380841792544545)
    (s0 := 18555184231759953917037893779620364195) (s1 := 100952118700495720898064578452330023819) (t0 := 128095221058897631802485060619912123523) (t1 := 9140118768033088623415172109642250387) (t2 := 13367252627835215717641862185172637803)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c50_5 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((47370562574818466708936539960450008969 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  exact absurd hc (no_root (p := P50) (b := 47370562574818466708936539960450008969) (h := 80866608600094285540655993317041165855) (e := 104551889887503518895124263297266170339) (f := 127)
    (a0 := 83093317665408724400050300830473439488) (a1 := 44275731928151184014496380841792544546) (a2 := 74186481404150968962473070776744344954) (q1 := 161733217200188571081311986634082331708) (l1 := 44275731928151184014496380841792544545)
    (s0 := 143178032968428617164274092854461967514) (s1 := 100952118700495720898064578452330023819) (t0 := 33637996141290939278826926014170208186) (t1 := 9140118768033088623415172109642250387) (t2 := 148365964572353355363670124448909693906)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c50_6 [Fact P50.Prime] (z : ZMod P50)
    (hc : 2 * z ^ 3 - z + ((114362654625370104372375446673632322741 : ℕ) : ZMod P50) = 0) : z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  exact absurd hc (no_root (p := P50) (b := 114362654625370104372375446673632322741) (h := 80866608600094285540655993317041165855) (e := 138047935912779337726843716653857327225) (f := 127)
    (a0 := 4042893767996087782622364702121772417) (a1 := 64966403389377090091696727146307354626) (a2 := 149604535896200307733444892527717014458) (q1 := 161733217200188571081311986634082331708) (l1 := 64966403389377090091696727146307354625)
    (s0 := 5300700159188965844017814052464113613) (s1 := 125296022894592016323476125754195125185) (t0 := 128911482123088909464517267764791429164) (t1 := 102010763388338117274077092530156613821) (t2 := 110593886535287248198251250714238024886)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem cl50 [Fact P50.Prime] : ∀ z : ZMod P50, F P50 z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) → z ∈ BL50.map (fun n : ℕ => (n : ZMod P50)) := by
  intro z hz
  obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hz
  have hc := pre_of z hbz
  simp only [BL50, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c50_0 z hc
  · exact c50_1 z hc
  · exact c50_2 z hc
  · exact c50_3 z hc
  · exact c50_4 z hc
  · exact c50_5 z hc
  · exact c50_6 z hc

set_option maxRecDepth 100000 in
theorem fin50 (p : ℕ) (hp : p = P50) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro hpr
  have : Fact P50.Prime := ⟨hpr⟩
  exact basin BL50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cl50

def P90 : ℕ := 677413820257085084326543915514677342490435733542987756429585398537901

set_option maxRecDepth 100000 in
theorem uP90 : (U 90).2 = P90 := by decide +kernel

def BL90 : List ℕ := [0, 1, 677413820257085084326543915514677342490435733542987756429585398537900, 198409914283815186741410117959549778813045354601148108209237154205000, 479003905973269897585133797555127563677390378941839648220348244332900, 509090373081813782323169755334955040506662495853819709944095497756382, 569539821748563328834117145519801241151316643507568017871223183050610, 523693692155069495039477543503110681618126955147349522763980024189411, 203788404665765876288264267713058172503635826978791323496081068323113, 198409914283815186741410117959549778813045354601148108209237154205001, 479003905973269897585133797555127563677390378941839648220348244332901, 107873998508521755492426769994876101339119090035419738558362215487291, 153720128102015589287066372011566660872308778395638233665605374348490, 473625415591319208038279647801619169986799906564196432933504330214788, 168323447175271302003374160179722301983773237689168046485489900781519]

theorem c90_0 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((0 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 0) (r := 0) (t := 338706910128542542163271957757338671245217866771493878214792699268950) (d := 2) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨0, (by decide +kernel), rfl⟩

theorem c90_1 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((1 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rcases three_root (p := P90) (b := 1) (r1 := 198409914283815186741410117959549778813045354601148108209237154205001) (r2 := 479003905973269897585133797555127563677390378941839648220348244332901) (r3 := 677413820257085084326543915514677342490435733542987756429585398537900)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨198409914283815186741410117959549778813045354601148108209237154205001, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨479003905973269897585133797555127563677390378941839648220348244332901, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨677413820257085084326543915514677342490435733542987756429585398537900, (by decide +kernel), rfl⟩

theorem c90_2 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((677413820257085084326543915514677342490435733542987756429585398537900 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rcases three_root (p := P90) (b := 677413820257085084326543915514677342490435733542987756429585398537900) (r1 := 1) (r2 := 198409914283815186741410117959549778813045354601148108209237154205000) (r3 := 479003905973269897585133797555127563677390378941839648220348244332900)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc with h | h | h
  · rw [h]; exact List.mem_map.2 ⟨1, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨198409914283815186741410117959549778813045354601148108209237154205000, (by decide +kernel), rfl⟩
  · rw [h]; exact List.mem_map.2 ⟨479003905973269897585133797555127563677390378941839648220348244332900, (by decide +kernel), rfl⟩

theorem c90_3 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((198409914283815186741410117959549778813045354601148108209237154205000 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 198409914283815186741410117959549778813045354601148108209237154205000) (r := 569539821748563328834117145519801241151316643507568017871223183050610) (t := 369187456569386608593244360010350445264430345681264388428644062148695) (d := 585972180934552885036626708755642020432798296813676225788031309898668) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨569539821748563328834117145519801241151316643507568017871223183050610, (by decide +kernel), rfl⟩

theorem c90_4 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((479003905973269897585133797555127563677390378941839648220348244332900 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 479003905973269897585133797555127563677390378941839648220348244332900) (r := 509090373081813782323169755334955040506662495853819709944095497756382) (t := 571416355281924329963731950805626411205527421598925971360661405107283) (d := 656699305054024805251707851884491465099942802603679233421564679560805) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨509090373081813782323169755334955040506662495853819709944095497756382, (by decide +kernel), rfl⟩

theorem c90_5 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((509090373081813782323169755334955040506662495853819709944095497756382 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  exact absurd hc (no_root (p := P90) (b := 509090373081813782323169755334955040506662495853819709944095497756382) (h := 338706910128542542163271957757338671245217866771493878214792699268951) (e := 254545186540906891161584877667477520253331247926909854972047748878191) (f := 229)
    (a0 := 657457537691558403101571663451688524262749591702994882200651804529359) (a1 := 457449068920743105915685796547556408665728493781554543144641697768584) (a2 := 59868847696580043674916756188966454683058425519978622686800782025626) (q1 := 677413820257085084326543915514677342490435733542987756429585398537900) (l1 := 457449068920743105915685796547556408665728493781554543144641697768583)
    (s0 := 451790515235863336595349653076144842501507159126078700947413637422695) (s1 := 5530540777761084588657565666876521780103653515097872157212359563616) (t0 := 475480957015544072414082443735026855338088017931483666878011881936043) (t1 := 178012792654210151926358988467076889974353954118952109659187722264042) (t2 := 545929742028042992062467659149985006773984721314533645967919767779948)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c90_6 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((569539821748563328834117145519801241151316643507568017871223183050610 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 569539821748563328834117145519801241151316643507568017871223183050610) (r := 523693692155069495039477543503110681618126955147349522763980024189411) (t := 322723635432029567827319653993795631331369162768038942205460980259116) (d := 47949824089538923007856911290629119741546112010364808027995157029504) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨523693692155069495039477543503110681618126955147349522763980024189411, (by decide +kernel), rfl⟩

theorem c90_7 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((523693692155069495039477543503110681618126955147349522763980024189411 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 523693692155069495039477543503110681618126955147349522763980024189411) (r := 203788404665765876288264267713058172503635826978791323496081068323113) (t := 548768287546371419055093557951530524901859062260571821209349592267907) (d := 47229688003598453651079114932101781520512147075753927445914719541032) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨203788404665765876288264267713058172503635826978791323496081068323113, (by decide +kernel), rfl⟩

theorem c90_8 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((203788404665765876288264267713058172503635826978791323496081068323113 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  exact absurd hc (no_root (p := P90) (b := 203788404665765876288264267713058172503635826978791323496081068323113) (h := 338706910128542542163271957757338671245217866771493878214792699268951) (e := 440601112461425480307404091613867757497035780260889539962833233430507) (f := 229)
    (a0 := 530351425299679960340071322643718783161148478358983316474998850313000) (a1 := 4507601182714128356253118860038792718956574369513652589477887866298) (a2 := 441187184872215371959417778612875677987861765552013319863759644674703) (q1 := 677413820257085084326543915514677342490435733542987756429585398537900) (l1 := 4507601182714128356253118860038792718956574369513652589477887866297)
    (s0 := 544435624170599396938100436381127211749620577013742298597974703089358) (s1 := 337129924763245917288942485088793269595475953270449875857923128993483) (t0 := 195294103728170224315874384623170768201299020399276485913859955932654) (t1 := 674953591077753416053703597995618003502049029173759037076916191912710) (t2 := 327758144457444123746046898546966702389112640336132735253831284603137)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c90_9 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((198409914283815186741410117959549778813045354601148108209237154205001 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 198409914283815186741410117959549778813045354601148108209237154205001) (r := 168323447175271302003374160179722301983773237689168046485489900781519) (t := 571416355281924329963731950805626411205527421598925971360661405107283) (d := 656699305054024805251707851884491465099942802603679233421564679560805) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨168323447175271302003374160179722301983773237689168046485489900781519, (by decide +kernel), rfl⟩

theorem c90_10 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((479003905973269897585133797555127563677390378941839648220348244332901 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 479003905973269897585133797555127563677390378941839648220348244332901) (r := 107873998508521755492426769994876101339119090035419738558362215487291) (t := 369187456569386608593244360010350445264430345681264388428644062148695) (d := 585972180934552885036626708755642020432798296813676225788031309898668) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨107873998508521755492426769994876101339119090035419738558362215487291, (by decide +kernel), rfl⟩

theorem c90_11 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((107873998508521755492426769994876101339119090035419738558362215487291 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 107873998508521755492426769994876101339119090035419738558362215487291) (r := 153720128102015589287066372011566660872308778395638233665605374348490) (t := 322723635432029567827319653993795631331369162768038942205460980259116) (d := 47949824089538923007856911290629119741546112010364808027995157029504) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨153720128102015589287066372011566660872308778395638233665605374348490, (by decide +kernel), rfl⟩

theorem c90_12 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((153720128102015589287066372011566660872308778395638233665605374348490 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  rw [one_root (p := P90) (b := 153720128102015589287066372011566660872308778395638233665605374348490) (r := 473625415591319208038279647801619169986799906564196432933504330214788) (t := 548768287546371419055093557951530524901859062260571821209349592267907) (d := 47229688003598453651079114932101781520512147075753927445914719541032) (f := 228)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z hc]
  exact List.mem_map.2 ⟨473625415591319208038279647801619169986799906564196432933504330214788, (by decide +kernel), rfl⟩

theorem c90_13 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((473625415591319208038279647801619169986799906564196432933504330214788 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  exact absurd hc (no_root (p := P90) (b := 473625415591319208038279647801619169986799906564196432933504330214788) (h := 338706910128542542163271957757338671245217866771493878214792699268951) (e := 236812707795659604019139823900809584993399953282098216466752165107394) (f := 229)
    (a0 := 147062394957405123986472592870958559329287255184004439954586548224901) (a1 := 4507601182714128356253118860038792718956574369513652589477887866298) (a2 := 236226635384869712367126136901801664502573967990974436565825753863198) (q1 := 677413820257085084326543915514677342490435733542987756429585398537900) (l1 := 4507601182714128356253118860038792718956574369513652589477887866297)
    (s0 := 132978196086485687388443479133550130740815156529245457831610695448543) (s1 := 337129924763245917288942485088793269595475953270449875857923128993483) (t0 := 482119716528914860010669530891506574289136713143711270515725442605247) (t1 := 674953591077753416053703597995618003502049029173759037076916191912710) (t2 := 349655675799640960580497016967710640101323093206855021175754113934764)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem c90_14 [Fact P90.Prime] (z : ZMod P90)
    (hc : 2 * z ^ 3 - z + ((168323447175271302003374160179722301983773237689168046485489900781519 : ℕ) : ZMod P90) = 0) : z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  exact absurd hc (no_root (p := P90) (b := 168323447175271302003374160179722301983773237689168046485489900781519) (h := 338706910128542542163271957757338671245217866771493878214792699268951) (e := 422868633716178193164959037847199822237104485616077901457537649659710) (f := 229)
    (a0 := 19956282565526681224972252062988818227686141839992874228933594008542) (a1 := 457449068920743105915685796547556408665728493781554543144641697768584) (a2 := 617544972560505040651627159325710887807377308023009133742784616512275) (q1 := 677413820257085084326543915514677342490435733542987756429585398537900) (l1 := 457449068920743105915685796547556408665728493781554543144641697768583)
    (s0 := 225623305021221747731194262438532499988928574416909055482171761115206) (s1 := 5530540777761084588657565666876521780103653515097872157212359563616) (t0 := 201932863241541011912461471779650487152347715611504089551573516601858) (t1 := 178012792654210151926358988467076889974353954118952109659187722264042) (t2 := 131484078229042092264076256364692335716451012228454110461665630757953)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z)

theorem cl90 [Fact P90.Prime] : ∀ z : ZMod P90, F P90 z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) → z ∈ BL90.map (fun n : ℕ => (n : ZMod P90)) := by
  intro z hz
  obtain ⟨b, hb, hbz⟩ := List.mem_map.1 hz
  have hc := pre_of z hbz
  simp only [BL90, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c90_0 z hc
  · exact c90_1 z hc
  · exact c90_2 z hc
  · exact c90_3 z hc
  · exact c90_4 z hc
  · exact c90_5 z hc
  · exact c90_6 z hc
  · exact c90_7 z hc
  · exact c90_8 z hc
  · exact c90_9 z hc
  · exact c90_10 z hc
  · exact c90_11 z hc
  · exact c90_12 z hc
  · exact c90_13 z hc
  · exact c90_14 z hc

set_option maxRecDepth 100000 in
theorem fin90 (p : ℕ) (hp : p = P90) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro hpr
  have : Fact P90.Prime := ⟨hpr⟩
  exact basin BL90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) cl90

def P261 : ℕ := 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989

set_option maxRecDepth 100000 in
theorem uP261 : (U 261).2 = P261 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin261 (p : ℕ) (hp : p = P261) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro _
  exact cyc 9590318734357604503657419733924722411502468828681350091778672045341741906101025900026901673712021692692985346588620818363696542343461678040416521514908842501476185112397885747245956532871728822321937 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def P650 : ℕ := 346434895614929444828445967916634653215454504812454865104089892164276080684080254746939261017687341632569935171059945916359539268094914543114024020158787741692287531903178502306292484033576487391159597130834863729261484555671037916432206867189514675750227327687799973497042239286045783392065227614939379139866240959756584073664244580698830046194724340448293320938108876004367449471918175071251610962540447986139876845105399212429593945098472125140242905536711601925585608153109062121115635939797709

set_option maxRecDepth 100000 in
theorem uP650 : (U 650).2 = P650 := by decide +kernel

set_option maxRecDepth 100000 in
theorem fin650 (p : ℕ) (hp : p = P650) : p.Prime →
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst hp
  intro _
  exact cyc 30703870851770270922508184994783819700528651742036683798942665473347365486220842263639889276955876685509380395577686788047870382598144180623384731942833981428992650415561564769203162638690831579688597434654570407203331400489614025981426176115408558975983089398646496838924142445980286314249788865128127411645021289583064063760251353238337665288563732949548504731216091493156616853517974165062766275513868283394743866194296983817423959852290489621912466344901919450309297219722405409427799849510409 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem allK : ∀ k ∈ ([14,26,29,50,90,261,650] : List ℕ), let p := (U k).2
    p.Prime → ¬(∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z*(1-2*z^2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fin14 _ uP14
  · exact fin26 _ uP26
  · exact fin29 _ uP29
  · exact fin50 _ uP50
  · exact fin90 _ uP90
  · exact fin261 _ uP261
  · exact fin650 _ uP650

end OMA.P_a398745H2

theorem OMA.solution : OMA.R_oeis_a398745_R1_H1_R2.H2 := by
  unfold OMA.R_oeis_a398745_R1_H1_R2.H2
  exact OMA.P_a398745H2.allK
