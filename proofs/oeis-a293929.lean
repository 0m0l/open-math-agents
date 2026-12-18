import OMAStatements.S_oeis_a293929
import Mathlib

-- Credit: @Cameron-Lyons
/-!
# A293929. The quadratic upper bound fails at 7.

The digital-root assertion is separate. We refute the conjunction by proving

* a(5) ≤ 3014173 and a(6) ≤ 3003344034004 by exhaustive search, including
  rounds with simultaneous cuts,
* a(7) > (3003344034004 - 1)^2 / 3 + 3014173 by a finite covering argument,
* existence at 7 by following seven unit digits at exponentially spaced positions.
  The idea of following separated digits is inspired by the more general
  result on existence by @i-qedaudit, recorded on the Left to Solve wiki.
  Here the digit sum stays below ten and the proof needs no carry estimates.

Write F(q,x) = x/q + x%q for a decimal cut. A number resisting n signs has
every F(q,x) resistant to n-1. Two adjacent cuts greatly reduce the search.
For x=(10a+b)D+c with 0 ≤ b < 10 and c < D, the two results u=10a+b+c and
v=a+bD+c determine x. In fact (10v-u)/9 = ((10D-1)/9)b+c.

For D=10^6, fix v and vary the quotient K in x=9999999K+v. For each
r=floor((v-K)/10^5), locations where the cuts at 5 and 6 places may fail
are translated arithmetic progressions of indices in two bit tables. A third
table interleaves the ten residue classes of K for the cut at 8 places.
The surviving bits receive either two further cuts or a place in a list.
Arbitrary simultaneous partitions further shorten that list. For D=10^12,
we can now check the pairs directly. All these tests only need supersets of
the obstructions. No premise that hard inputs are 1 mod 9 is required.

Large integers encode sets of possible indices. The bits are checked by
shift and mask operations in the kernel. Mathlib's eval% only supplies data.
Every needed property of these data is proved independently, including
coverage of the two proposed lists. No external files are needed.
-/

namespace Collapse7

open OMA.S_oeis_a293929

def hard (n x : ℕ) : Prop := ∀ m < n, ¬ CollapsesWith x m

theorem one_more {x y k s : ℕ} (hs : Step x y k) (hc : CollapsesWith y s) :
    CollapsesWith x (s + k) := by
  obtain ⟨r, z, w, hz, he, h, hw⟩ := hc
  refine ⟨r+1, (fun i => Nat.casesOn i x z), (fun i => Nat.casesOn i k w), rfl, he, ?_, ?_⟩
  · rintro (_|i) hi
    · change Step x (z 0) k
      rwa [hz]
    · exact h i (Nat.lt_of_succ_lt_succ hi)
  · rw [Finset.sum_range_succ']
    exact Nat.add_le_add_right hw k

theorem hard_fold_step {x y s k : ℕ} (hx : hard (s+k) x) (hs : Step x y k) : hard s y :=
  fun m hm hc => hx (m+k) (by omega) (one_more hs hc)

theorem hard_decr {x s t : ℕ} (hx : hard s x) (ht : t ≤ s) : hard t x :=
  fun m hm => hx m (lt_of_lt_of_le hm ht)

theorem hard_ten {x : ℕ} (hx : hard 1 x) : 10 ≤ x := by
  by_contra! h
  exact hx 0 (by decide) ⟨0, fun _ => x, fun _ => 0, rfl, h, by simp, by simp⟩

def foldD (q x : ℕ) := Nat.add (Nat.div x q) (Nat.mod x q)
def decimal (q : ℕ) : Prop := ∃ j : ℕ, 0 < j ∧ q = 10^j

theorem single_step {q x : ℕ} (hq : decimal q) (hqx : q ≤ x) :
    Step x (foldD q x) 1 := by
  obtain ⟨j,hj,rfl⟩ := hq
  have hv : 0 < x / 10^j := Nat.div_pos hqx (by positivity)
  have hc := Nat.mod_lt x (show 0 < 10^j by positivity)
  let u := Nat.digits 10 (x / 10^j)
  let v := Nat.digitsAppend 10 j (x % 10^j)
  have hu : u ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv.ne'
  have hv' : v.length = j := Nat.length_digitsAppend (by decide) j hc
  have hvn : v ≠ [] := by intro e; rw [e, List.length_nil] at hv'; omega
  refine ⟨le_rfl, [u.reverse,v.reverse], ?_, ?_, rfl, ?_⟩
  · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.reverse_append]
    have e : v ++ u = Nat.digits 10 x := by
      dsimp only [u, v, Nat.digitsAppend]
      rw [Nat.digits_append_zeroes_append_digits (by decide) hv,
        Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by decide) _).mpr hc), Nat.mod_add_div]
    rw [e]
  · simp [hu, hvn]
  · change x/10^j + x%10^j = _
    simp [u, v, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]

theorem hard_fold {x s q : ℕ} (hx : hard (s+1) x) (hq : decimal q) :
    hard s (foldD q x) := by
  by_cases h : q ≤ x
  · exact hard_fold_step hx (single_step hq h)
  · change hard s (x/q+x%q)
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), zero_add]
    exact hard_decr hx (by omega)

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def low (w : Nat) := Nat.sub (Nat.shiftLeft 1 w) 1
def tiles (q v : Nat) : Nat → Nat
| 0 => v
| i+1 => let a := tiles q v i; Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft q i))
def stripes (q n j : Nat) : Nat :=
  let d := Nat.shiftLeft q j
  tiles (Nat.add d d) (low d) (Nat.sub n (Nat.add j 1))
def go (q n : Nat) : Nat → Nat → Nat
| 0, s => s
| j+1, s =>
  let d := Nat.shiftLeft q j
  let e := stripes q n j
  let l := Nat.land s e
  let r := Nat.land (Nat.shiftLeft s (Nat.sub d (Nat.shiftLeft 1 j))) (Nat.shiftLeft e d)
  go q n j (Nat.lor l r)
def spread (q n s : Nat) := go q n n s
def waves (q n s : Nat) :=
  let z := spread q n s
  let a := Nat.div q 9
  let m := tiles q (low a) n
  let f := Nat.land z m
  let t := Nat.land z (Nat.shiftLeft m 1)
  Nat.lor (Nat.lor f (Nat.shiftLeft f a)) (Nat.shiftLeft (tiles a t 3) a)

/-- A one at position i retains i as a possible obstruction. -/
def hit (s i : ℕ) : Prop := Nat.testBit s i = true

theorem meet {u v i : ℕ} (hu : hit u i) (hv : hit v i) : hit (Nat.land u v) i := by
  simpa only [hit, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] using And.intro hu hv

theorem joinL {u i : ℕ} (hu : hit u i) (v : ℕ) : hit (Nat.lor u v) i := by
  simp only [hit, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]
  exact Or.inl hu

theorem joinR {v i : ℕ} (u : ℕ) (hv : hit v i) : hit (Nat.lor u v) i := by
  simp only [hit, Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true]
  exact Or.inr hv

theorem push {u i j : ℕ} (h : hit u i) (d : ℕ) (he : j = i + d) :
    hit (Nat.shiftLeft u d) j := by
  change (u <<< d).testBit j = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true]
  exact ⟨decide_eq_true (by omega), by rwa [show j-d=i by omega]⟩

theorem pull {u i j : ℕ} (h : hit u i) (d : ℕ) (he : i = j + d) :
    hit (Nat.shiftRight u d) j := by
  change (u >>> d).testBit j = true
  rwa [Nat.testBit_shiftRight, add_comm, ← he]

theorem low_iff {w i : ℕ} : hit (low w) i ↔ i < w := by
  change ((1 <<< w) - 1 : ℕ).testBit i = _ ↔ _
  simp [Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

theorem tiled {q v i a n : ℕ} (hi : hit v i) (ha : a < 2^n) :
    hit (tiles q v n) (q*a+i) := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simpa [this, tiles] using hi
  | succ n ih =>
    rw [tiles]
    by_cases h : a < 2^n
    · exact joinL (ih h) _
    · rw [pow_succ] at ha
      refine joinR _ (push (ih (show a-2^n < 2^n by omega)) _ ?_)
      change _ = _ + (q <<< n)
      rw [Nat.shiftLeft_eq, Nat.mul_sub]
      have := Nat.mul_le_mul_left q (show 2^n ≤ a by omega)
      omega

theorem striped {q n j a i : ℕ} (ha : a < 2^(n-(j+1))) (hi : i < q*2^j) :
    hit (stripes q n j) (q*2^j*(2*a)+i) := by
  have ht := tiled (q:=q*2^j+q*2^j) (low_iff.mpr hi) ha
  rw [show q*2^j*(2*a) = (q*2^j+q*2^j)*a by ring]
  unfold stripes
  change hit (tiles ((q <<< j)+(q <<< j)) (low (q <<< j)) (n-(j+1))) _
  rwa [Nat.shiftLeft_eq]

theorem within {q i b j : ℕ} (hq : 2 ≤ q) (hi : i < 2^j) (hb : b < q) : i+b < q*2^j := by
  nlinarith

theorem go_bit {q n j u a b s : ℕ} (hq : 2 ≤ q) (hj : j ≤ n) (hu : u < 2^(n-j))
    (ha : a < 2^j) (hb : b < q) (hs : hit s (q*2^j*u+(a+b))) :
    hit (go q n j s) (q*(2^j*u+a)+b) := by
  induction j generalizing s u a with
  | zero =>
    have : a = 0 := by simpa using ha
    simpa [this, go] using hs
  | succ j ih =>
    have hp : 2^(n-j) = 2^(n-(j+1))*2 := by
      rw [← pow_succ, show n-(j+1)+1 = n-j by omega]
    rw [pow_succ] at hs ha ⊢
    rw [go]
    by_cases h : a < 2^j
    · rw [show 2^j*2*u = 2^j*(2*u) by ring]
      refine ih (by omega) (by omega) h (joinL (meet ?_ (striped hu (within hq h hb))) _)
      rwa [show q*2^j*(2*u) = q*(2^j*2)*u by ring]
    · let c := a - 2^j
      have hc : c < 2^j := by unfold c; omega
      have he : a = c + 2^j := by unfold c; omega
      rw [show 2^j*2*u+a = 2^j*(2*u+1)+c by rw [he];ring]
      refine ih (by omega) (by omega) hc (joinR _ (meet (push hs _ ?_)
        (push (striped hu (within hq hc hb)) _ ?_)))
      · change _ = _ + ((q <<< j)-(1 <<< j))
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, he,
          show q*2^j*(2*u+1) = q*(2^j*2)*u+q*2^j by ring]
        have : 2^j ≤ q*2^j := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · change _ = _ + (q <<< j)
        rw [Nat.shiftLeft_eq]
        ring

theorem spread_bit {q n a b s : ℕ} (hq : 2 ≤ q) (ha : a < 2^n) (hb : b < q)
    (hs : hit s (a+b)) : hit (spread q n s) (q*a+b) := by
  simpa [spread] using go_bit (u:=0) hq (le_refl _) (by simp) ha hb
    (by simpa using hs : hit s (q*2^n*0+(a+b)))

theorem spread_keep {q n i s : ℕ} (hq : 2 ≤ q) (hi : i < q*2^n) (hs : hit s (foldD q i)) :
    hit (spread q n s) i := by
  have h : i/q < 2^n := (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by rwa [mul_comm])
  simpa only [Nat.div_add_mod] using spread_bit hq h (Nat.mod_lt i (by omega : 0<q)) hs

theorem wave_bit {s q n h b d : ℕ} (hq : 10 ≤ q) (hh : h < 2^n) (hb : b < q)
    (hd : d ≤ 8) (he : (d=0 ∧ b < q/9) ∨ (d=1 ∧ b=0) ∨ (0<d ∧ 1 ≤ b ∧ b ≤ q/9))
    (hs : hit s (h+b)) :
    hit (waves q n s) (q*h+(q/9*d+b)) := by
  let a := q/9
  let z := spread q n s
  let m := tiles q (low a) n
  have hz : hit z (q*h+b) := spread_bit (by omega) hh hb hs
  unfold waves
  rcases he with ⟨rfl,hb'⟩ | ⟨rfl,rfl⟩ | ⟨he,hb',hb''⟩
  · simp only [Nat.mul_zero, Nat.zero_add]
    exact joinL (joinL (meet hz (tiled (low_iff.mpr hb') hh)) _) _
  · have hp : hit m (q*h+0) := tiled (low_iff.mpr (by unfold a;omega : 0<a)) hh
    refine joinL (joinR _ (push (meet hz hp) _ ?_)) _
    change q*h+(a*1+0) = q*h+0+a
    ring
  · have hp : hit (Nat.shiftLeft m 1) (q*h+b) := by
      exact push (tiled (low_iff.mpr (by unfold a;omega : b-1 < a)) hh) 1 (by omega)
    refine joinR _ (push (tiled (q:=a) (meet hz hp) (by omega : d-1 < 2^3)) _ ?_)
    change q*h+(a*d+b) = a*(d-1)+(q*h+b)+a
    rw [Nat.mul_sub, Nat.mul_one]
    have : a ≤ a*d := Nat.le_mul_of_pos_right _ he
    omega

theorem waves_keep {s q n i : ℕ} (hq : 10 ≤ q) (hm : q % 9 = 1)
    (hi : i < q*2^n) (hs : hit s (foldD q (9*i+1)/9)) : hit (waves q n s) i := by
  let a := q/9
  let h := i/q
  let t := i%q
  let d := (9*t+1)/q
  have hh : h < 2^n := (Nat.div_lt_iff_lt_mul (show 0<q by omega)).mpr (by rwa [mul_comm])
  have ht : t < q := Nat.mod_lt _ (by omega)
  have hd : d < 9 := (Nat.div_lt_iff_lt_mul (show 0<q by omega)).mpr (by omega)
  have he : i = q*h+t := (Nat.div_add_mod i q).symm
  have ha : q = 9*a+1 := by unfold a; omega
  have h₁ : d*q ≤ 9*t+1 := Nat.div_mul_le_self _ _
  have h₂ : 9*t+1 < (d+1)*q := by rw [mul_comm (d+1)]; exact Nat.lt_mul_div_succ _ (by omega : 0 < q)
  have h₃ : 9*(a*d)+d ≤ 9*t+1 := by rw [ha] at h₁; nlinarith only [h₁]
  have h₄ : 9*t+1 < 9*(a*d)+d+9*a+1 := by rw [ha] at h₂; nlinarith only [h₂]
  clear_value d
  let b := t - a*d
  have hb : t = a*d + b := by unfold b; omega
  have hbb : b < q := by omega
  have hcases : (d=0 ∧ b < q/9) ∨ (d=1 ∧ b=0) ∨ (0<d ∧ 1 ≤ b ∧ b ≤ q/9) := by
    change (d=0 ∧ b < a) ∨ (d=1 ∧ b=0) ∨ (0<d ∧ 1 ≤ b ∧ b ≤ a)
    omega
  have hdiv : (9*i+1)/q = 9*h+d := by
    rw [Nat.div_eq_iff (by omega : 0<q)]
    constructor
    · rw [he]; nlinarith only [h₁]
    · have : 9*i+1 < (9*h+d)*q+q := by rw [he]; nlinarith only [h₂]
      omega
  have hv : foldD q (9*i+1) = 9*(h+b)+1 := by
    change (9*i+1)/q + (9*i+1)%q = _
    have hc := Nat.div_add_mod (9*i+1) q
    rw [hdiv] at hc ⊢
    have e : q*d = 9*(a*d)+d := by rw [ha]; ring
    rw [he, hb] at hc ⊢
    nlinarith only [hc,e]
  rw [hv, show (9*(h+b)+1)/9 = h+b by omega] at hs
  rw [he, hb]
  exact wave_bit (by omega) hh hbb (by omega) hcases hs

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def idx (r : Bool) (x : ℕ) := if r then x / 9 else x
def covers (r : Bool) (k w s : ℕ) : Prop :=
  ∀ x < w, (r = true → x % 9 = 1) → hard k x → hit s (idx r x)

theorem folded_nine {q x : ℕ} (hq : q % 9 = 1) : foldD q x % 9 = x % 9 := by
  change (x/q+x%q)%9 = _
  conv_rhs => lhs; rw [← Nat.div_add_mod x q]
  rw [Nat.add_mod (q*_ ), Nat.mul_mod, hq, one_mul, Nat.mod_mod, ← Nat.add_mod]

theorem cover_cut {r : Bool} {s k w m : ℕ} (hc : covers r k w s)
    (q j n : ℕ) (hp : 0 < j) (he : q = 10^j) (hq : 10 ≤ q) (hm : q%9=1)
    (ht : m/q + q ≤ w) (hb : idx r (m-1) < q*2^n) :
    covers r (k+1) m (if r then waves q n s else spread q n s) := by
  intro x hx hr hk
  have hu : foldD q x < w := by
    change x / q + x % q < w
    have hd : x/q ≤ m/q := Nat.div_le_div_right hx.le
    have := Nat.mod_lt x (by omega : 0<q)
    omega
  have hs := hc _ hu (fun h => (folded_nine hm).trans (hr h))
    (hard_fold hk ⟨j,hp,he⟩)
  cases r with
  | false => exact spread_keep (by omega) (show x < q*2^n by simp [idx] at hb;omega) hs
  | true =>
    have hh := hr rfl
    change hit s (foldD q x/9) at hs
    apply waves_keep hq hm (by simp [idx] at hb; simp [idx]; omega)
    change hit s (foldD q (9*(x/9)+1)/9)
    rwa [show 9*(x/9)+1 = x by omega]

theorem intersect {r : Bool} {s t k w : ℕ} (hs : covers r k w s) (ht : covers r k w t) :
    covers r k w (Nat.land s t) :=
  fun x hx hr hk => meet (hs x hx hr hk) (ht x hx hr hk)

def seed (r : Bool) (w : ℕ) :=
  let z := if r then 1 else 10
  Nat.shiftLeft (low w) z

theorem seed_ok (r : Bool) (w : ℕ) : covers r 1 w (seed r w) := by
  intro x hx hr hk
  have h := hard_ten hk
  cases r with
  | false => exact push (low_iff.mpr (show x-10 < w by omega)) 10 (by simp [idx];omega)
  | true => exact push (low_iff.mpr (show x/9-1 < w by omega)) 1 (by simp [idx];omega)

theorem adjust {r : Bool} {k w s t : ℕ} (h : covers r k w s) (e : Nat.beq s t = true) :
    covers r k w t := Nat.beq_eq.mp e ▸ h

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def raw1 : ℕ := eval% seed false 1200000
noncomputable def raw1_spec_p : PLift (covers false 1 1200000 raw1) := ⟨
  adjust (seed_ok false 1200000) (by decide +kernel)⟩

def raw2 : ℕ := eval% Nat.land (spread 10 17 raw1)
    (Nat.land (spread 100 14 raw1)
    (Nat.land (spread 1000 11 raw1)
    (Nat.land (spread 10000 7 raw1)
    (Nat.land (spread 100000 4 raw1)
    (spread 1000000 1 raw1)))))
set_option maxHeartbeats 50000000 in
noncomputable def raw2_spec_p : PLift (covers false 2 1200000 raw2) := ⟨
  adjust (intersect (cover_cut (m:=1200000) raw1_spec_p.down 10 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw1_spec_p.down 100 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw1_spec_p.down 1000 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw1_spec_p.down 10000 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw1_spec_p.down 100000 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=1200000) raw1_spec_p.down 1000000 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def raw3 : ℕ := eval% Nat.land (spread 10 17 raw2)
    (Nat.land (spread 100 14 raw2)
    (Nat.land (spread 1000 11 raw2)
    (Nat.land (spread 10000 7 raw2)
    (Nat.land (spread 100000 4 raw2)
    (spread 1000000 1 raw2)))))
set_option maxHeartbeats 50000000 in
noncomputable def raw3_spec_p : PLift (covers false 3 1200000 raw3) := ⟨
  adjust (intersect (cover_cut (m:=1200000) raw2_spec_p.down 10 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw2_spec_p.down 100 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw2_spec_p.down 1000 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw2_spec_p.down 10000 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw2_spec_p.down 100000 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=1200000) raw2_spec_p.down 1000000 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def raw4 : ℕ := eval% Nat.land (spread 10 17 raw3)
    (Nat.land (spread 100 14 raw3)
    (Nat.land (spread 1000 11 raw3)
    (Nat.land (spread 10000 7 raw3)
    (Nat.land (spread 100000 4 raw3)
    (spread 1000000 1 raw3)))))
set_option maxHeartbeats 50000000 in
noncomputable def raw4_spec_p : PLift (covers false 4 1200000 raw4) := ⟨
  adjust (intersect (cover_cut (m:=1200000) raw3_spec_p.down 10 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw3_spec_p.down 100 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw3_spec_p.down 1000 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw3_spec_p.down 10000 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) raw3_spec_p.down 100000 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=1200000) raw3_spec_p.down 1000000 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def raw5p0 : ℕ := eval% Nat.land (spread 10 21 raw4)
    (Nat.land (spread 100 17 raw4)
    (spread 1000 14 raw4))
set_option maxHeartbeats 50000000 in
noncomputable def raw5p0_spec_p : PLift (covers false 5 11500000 raw5p0) := ⟨
  adjust (intersect (cover_cut (m:=11500000) raw4_spec_p.down 10 1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=11500000) raw4_spec_p.down 100 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=11500000) raw4_spec_p.down 1000 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))) (by decide +kernel)⟩

def raw5p3 : ℕ := eval% Nat.land (spread 10000 11 raw4)
    (Nat.land (spread 100000 7 raw4)
    (spread 1000000 4 raw4))
set_option maxHeartbeats 50000000 in
noncomputable def raw5p3_spec_p : PLift (covers false 5 11500000 raw5p3) := ⟨
  adjust (intersect (cover_cut (m:=11500000) raw4_spec_p.down 10000 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=11500000) raw4_spec_p.down 100000 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=11500000) raw4_spec_p.down 1000000 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))) (by decide +kernel)⟩

def raw5 : ℕ := eval% Nat.land raw5p0 raw5p3
noncomputable def raw5_spec_p : PLift (covers false 5 11500000 raw5) := ⟨
  adjust (intersect raw5p0_spec_p.down raw5p3_spec_p.down) (by decide +kernel)⟩


end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def normed1 : ℕ := eval% seed true 1200000
noncomputable def normed1_spec_p : PLift (covers true 1 1200000 normed1) := ⟨
  adjust (seed_ok true 1200000) (by decide +kernel)⟩

def normed2 : ℕ := eval% Nat.land (waves 10 14 normed1)
    (Nat.land (waves 100 11 normed1)
    (Nat.land (waves 1000 8 normed1)
    (Nat.land (waves 10000 4 normed1)
    (Nat.land (waves 100000 1 normed1)
    (waves 1000000 0 normed1)))))
set_option maxHeartbeats 50000000 in
noncomputable def normed2_spec_p : PLift (covers true 2 1200000 normed2) := ⟨
  adjust (intersect (cover_cut (m:=1200000) normed1_spec_p.down 10 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed1_spec_p.down 100 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed1_spec_p.down 1000 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed1_spec_p.down 10000 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed1_spec_p.down 100000 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=1200000) normed1_spec_p.down 1000000 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def normed3 : ℕ := eval% Nat.land (waves 10 14 normed2)
    (Nat.land (waves 100 11 normed2)
    (Nat.land (waves 1000 8 normed2)
    (Nat.land (waves 10000 4 normed2)
    (Nat.land (waves 100000 1 normed2)
    (waves 1000000 0 normed2)))))
set_option maxHeartbeats 50000000 in
noncomputable def normed3_spec_p : PLift (covers true 3 1200000 normed3) := ⟨
  adjust (intersect (cover_cut (m:=1200000) normed2_spec_p.down 10 1 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed2_spec_p.down 100 2 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed2_spec_p.down 1000 3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed2_spec_p.down 10000 4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=1200000) normed2_spec_p.down 100000 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=1200000) normed2_spec_p.down 1000000 6 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def normed4 : ℕ := eval% Nat.land (waves 10 17 normed3)
    (Nat.land (waves 100 14 normed3)
    (Nat.land (waves 1000 11 normed3)
    (Nat.land (waves 10000 7 normed3)
    (Nat.land (waves 100000 4 normed3)
    (waves 1000000 1 normed3)))))
set_option maxHeartbeats 50000000 in
noncomputable def normed4_spec_p : PLift (covers true 4 10600000 normed4) := ⟨
  adjust (intersect (cover_cut (m:=10600000) normed3_spec_p.down 10 1 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=10600000) normed3_spec_p.down 100 2 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=10600000) normed3_spec_p.down 1000 3 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=10600000) normed3_spec_p.down 10000 4 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=10600000) normed3_spec_p.down 100000 5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=10600000) normed3_spec_p.down 1000000 6 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))) (by decide +kernel)⟩

def normed5p0 : ℕ := eval% Nat.land (waves 10 21 normed4)
    (Nat.land (waves 100 17 normed4)
    (waves 1000 14 normed4))
set_option maxHeartbeats 50000000 in
noncomputable def normed5p0_spec_p : PLift (covers true 5 104200000 normed5p0) := ⟨
  adjust (intersect (cover_cut (m:=104200000) normed4_spec_p.down 10 1 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=104200000) normed4_spec_p.down 100 2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=104200000) normed4_spec_p.down 1000 3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)))) (by decide +kernel)⟩

def normed5p3 : ℕ := eval% Nat.land (waves 10000 11 normed4)
    (Nat.land (waves 100000 7 normed4)
    (Nat.land (waves 1000000 4 normed4)
    (waves 10000000 1 normed4)))
set_option maxHeartbeats 50000000 in
noncomputable def normed5p3_spec_p : PLift (covers true 5 104200000 normed5p3) := ⟨
  adjust (intersect (cover_cut (m:=104200000) normed4_spec_p.down 10000 4 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=104200000) normed4_spec_p.down 100000 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (intersect (cover_cut (m:=104200000) normed4_spec_p.down 1000000 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (cover_cut (m:=104200000) normed4_spec_p.down 10000000 7 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))) (by decide +kernel)⟩

def normed5 : ℕ := eval% Nat.land normed5p0 normed5p3
noncomputable def normed5_spec_p : PLift (covers true 5 104200000 normed5) := ⟨
  adjust (intersect normed5p0_spec_p.down normed5p3_spec_p.down) (by decide +kernel)⟩


end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

/-- Compact every q-th bit, or reverse a whole block. Both permutations are
implemented by moving blocks of successively doubled sizes. -/
def pinch (q n s : ℕ) : ℕ → ℕ
| 0 => Nat.land s (tiles q 1 n)
| j+1 =>
  let z := pinch q n s j
  let d := Nat.shiftLeft q j
  let e := stripes q n j
  Nat.lor (Nat.land z e) (Nat.shiftRight (Nat.land z (Nat.shiftLeft e d))
    (Nat.sub d (Nat.shiftLeft 1 j)))

def mirror (n s : ℕ) : ℕ → ℕ
| 0 => s
| j+1 =>
  let z := mirror n s j
  let d := Nat.shiftLeft 1 j
  let e := stripes 1 n j
  Nat.lor (Nat.shiftLeft (Nat.land z e) d) (Nat.land (Nat.shiftRight z d) e)

theorem pinch_bit {q n s j u b : ℕ} (hq : 0 < q) (hj : j ≤ n) (hu : u < 2^(n-j))
    (hb : b < 2^j) (hs : hit s (q*(2^j*u+b))) : hit (pinch q n s j) (q*2^j*u+b) := by
  induction j generalizing b u with
  | zero =>
    have : b = 0 := by simpa using hb
    simp only [this, pow_zero, one_mul, mul_one, add_zero] at hs ⊢
    exact meet hs (by simpa using tiled (q:=q) (show hit 1 0 by rfl) hu)
  | succ j ih =>
    have hp : 2^(n-j) = 2^(n-(j+1))*2 := by
      rw [← pow_succ, show n-(j+1)+1 = n-j by omega]
    have hw : 2^j ≤ q*2^j := Nat.le_mul_of_pos_left _ hq
    rw [pow_succ] at hs hb ⊢
    rw [pinch]
    by_cases h : b < 2^j
    · rw [show 2^j*2*u = 2^j*(2*u) by ring] at hs
      rw [show q*(2^j*2)*u = q*2^j*(2*u) by ring]
      exact joinL (meet (ih (by omega) (by omega) h hs) (striped hu (by omega))) _
    · let c := b - 2^j
      have hc : c < 2^j := by unfold c;omega
      have he : b = c + 2^j := by unfold c;omega
      rw [show 2^j*2*u+b = 2^j*(2*u+1)+c by rw [he];ring] at hs
      refine joinR _ (pull (meet (ih (by omega) (by omega) hc hs)
        (push (striped (q:=q) hu (by omega : c < q*2^j)) _ ?_)) _ ?_)
      · change _ = _ + (q <<< j)
        rw [Nat.shiftLeft_eq]
        ring
      · change _ = _ + ((q <<< j)-(1 <<< j))
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul,
          show q*2^j*(2*u+1) = q*(2^j*2)*u+q*2^j by ring]
        omega

theorem compact_bit {q n s i : ℕ} (hq : 0 < q) (hi : i < 2^n) (hs : hit s (q*i)) :
    hit (pinch q n s n) i := by
  simpa using pinch_bit (u:=0) hq (le_refl _) (by simp) hi
    (by simpa using hs : hit s (q*(2^n*0+i)))

theorem mirror_bit {n s j u b : ℕ} (hj : j ≤ n) (hu : u < 2^(n-j))
    (hb : b < 2^j) (hs : hit s (2^j*u+b)) : hit (mirror n s j) (2^j*u+(2^j-1-b)) := by
  induction j generalizing b u with
  | zero =>
    have : b = 0 := by simpa using hb
    simpa [this, mirror] using hs
  | succ j ih =>
    have hp : 2^(n-j) = 2^(n-(j+1))*2 := by
      rw [← pow_succ, show n-(j+1)+1 = n-j by omega]
    have hm (i : ℕ) (hi : i < 2^j) : hit (stripes 1 n j) (2^j*(2*u)+i) := by
      simpa using striped (q:=1) hu (by simpa using hi : i < 1*2^j)
    rw [pow_succ] at hs hb ⊢
    rw [mirror]
    by_cases h : b < 2^j
    · rw [show 2^j*2*u = 2^j*(2*u) by ring] at hs ⊢
      refine joinL (push (meet (ih (by omega) (by omega) h hs) (hm _ (by omega))) _ ?_) _
      change _ = _ + (1 <<< j)
      rw [Nat.shiftLeft_eq, one_mul]
      omega
    · let c := b - 2^j
      have hc : c < 2^j := by unfold c;omega
      have he : b = c + 2^j := by unfold c;omega
      rw [show 2^j*2*u+b = 2^j*(2*u+1)+c by rw [he];ring] at hs
      rw [show 2^j*2*u = 2^j*(2*u) by ring]
      refine joinR _ (meet (pull (ih (by omega) (by omega) hc hs) _ ?_) (hm _ (by omega)))
      change _ = _ + (1 <<< j)
      rw [Nat.shiftLeft_eq, one_mul, mul_add, mul_one]
      omega

theorem mirror_all {n s i : ℕ} (hi : i < 2^n) (hs : hit s i) :
    hit (mirror n s n) (2^n-1-i) := by
  simpa using mirror_bit (u:=0) (le_refl _) (by simp) hi
    (by simpa using hs : hit s (2^n*0+i))

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

theorem land_left {s t i : ℕ} (h : hit (Nat.land s t) i) : hit s i := by
  rw [hit, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

theorem land_right {s t i : ℕ} (h : hit (Nat.land s t) i) : hit t i := by
  rw [hit, Nat.land_eq, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.2

theorem tiles_mod {v q n i : ℕ} (h : hit (tiles q v n) i) {a : ℕ}
    (hv : ∀ j, hit v j → j%q=a) : i%q=a := by
  induction n generalizing i with
  | zero => exact hv i h
  | succ n ih =>
    rw [tiles,hit,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · change ((tiles q v n) <<< (q <<< n)).testBit i = true at h
      rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      have he := ih h.2
      rwa [← Nat.sub_add_cancel h.1, Nat.add_mul_mod_self_left]

theorem residue {x : ℕ} (hx : x < 11500000) (hh : hard 5 x) : x%9=1 := by
  have hc := raw5_spec_p.down _ hx (by simp) hh
  let z := Nat.land raw5 (low 11500000)
  have hz : hit z x := meet hc (low_iff.mpr hx)
  have ht : Nat.beq z (Nat.land z (tiles 9 2 21)) = true := by
    unfold z
    decide +kernel
  rw [Nat.beq_eq.mp ht] at hz
  apply tiles_mod (land_right hz)
  intro j hj
  by_cases h : j < 2
  · interval_cases j <;> first | rfl | exact False.elim ((by decide : (2:ℕ).testBit 0 ≠ true) hj)
  · have ht : 2 < 2^j := lt_of_lt_of_le (by norm_num : 2 < (2:ℕ)^2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact False.elim (Bool.false_ne_true ((Nat.testBit_lt_two_pow ht).symm.trans hj))

def byEleven (d : ℕ) := pinch 11 20 (Nat.shiftRight normed5 d) 20

theorem byEleven_bit {x d i : ℕ} (hx : x < 104200000) (hr : x%9=1) (hh : hard 5 x)
    (hi : i < 1048576) (he : x/9 = 11*i + d) : hit (byEleven d) i :=
  compact_bit (by decide) hi (pull (normed5_spec_p.down x hx (fun _ => hr) hh) d he)

def backwards : ℕ := eval% mirror 24 normed5 24

noncomputable def backwards_eq_p : PLift (Nat.beq (mirror 24 normed5 24) backwards = true) := ⟨by decide +kernel⟩

def interleaved (d : ℕ) :=
  let z := Nat.shiftRight backwards (Nat.sub 16777215 (Nat.add 1226000 (Nat.mul 1111111 d)))
  Nat.shiftLeft (Nat.land (spread 10 21 z) (tiles 10 1 21)) d

theorem interleaved_bit {x d i : ℕ} (hx : x < 104200000) (hr : x%9=1) (hh : hard 5 x)
    (hd : d < 10) (hi : i < 2097152) (he : x/9 + i = 1226000 + 1111111*d) :
    hit (interleaved d) (10*i+d) := by
  have h := mirror_all (n:=24) (i:=x/9) (by omega) (normed5_spec_p.down x hx (fun _ => hr) hh)
  rw [Nat.beq_eq.mp backwards_eq_p.down] at h

  refine push (meet ?_ ?_) _ rfl
  · have h' := pull h (16777215-(1226000+1111111*d)) (j:=i) (by omega)
    simpa using spread_bit (q:=10) (by decide) hi (by decide : 0<10) (by simpa using h' :
      hit (Nat.shiftRight backwards (16777215-(1226000+1111111*d))) (i+0))
  · simpa using tiled (q:=10) (show hit 1 0 by rfl) hi

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def skip0 : ℕ := eval% byEleven 0
set_option maxHeartbeats 20000000 in
noncomputable def skip0_eq_p : PLift (Nat.beq (byEleven 0) skip0 = true) := ⟨by decide +kernel⟩
def skip1 : ℕ := eval% byEleven 1
set_option maxHeartbeats 20000000 in
noncomputable def skip1_eq_p : PLift (Nat.beq (byEleven 1) skip1 = true) := ⟨by decide +kernel⟩
def skip2 : ℕ := eval% byEleven 2
set_option maxHeartbeats 20000000 in
noncomputable def skip2_eq_p : PLift (Nat.beq (byEleven 2) skip2 = true) := ⟨by decide +kernel⟩
def skip3 : ℕ := eval% byEleven 3
set_option maxHeartbeats 20000000 in
noncomputable def skip3_eq_p : PLift (Nat.beq (byEleven 3) skip3 = true) := ⟨by decide +kernel⟩
def skip4 : ℕ := eval% byEleven 4
set_option maxHeartbeats 20000000 in
noncomputable def skip4_eq_p : PLift (Nat.beq (byEleven 4) skip4 = true) := ⟨by decide +kernel⟩
def skip5 : ℕ := eval% byEleven 5
set_option maxHeartbeats 20000000 in
noncomputable def skip5_eq_p : PLift (Nat.beq (byEleven 5) skip5 = true) := ⟨by decide +kernel⟩
def skip6 : ℕ := eval% byEleven 6
set_option maxHeartbeats 20000000 in
noncomputable def skip6_eq_p : PLift (Nat.beq (byEleven 6) skip6 = true) := ⟨by decide +kernel⟩
def skip7 : ℕ := eval% byEleven 7
set_option maxHeartbeats 20000000 in
noncomputable def skip7_eq_p : PLift (Nat.beq (byEleven 7) skip7 = true) := ⟨by decide +kernel⟩
def skip8 : ℕ := eval% byEleven 8
set_option maxHeartbeats 20000000 in
noncomputable def skip8_eq_p : PLift (Nat.beq (byEleven 8) skip8 = true) := ⟨by decide +kernel⟩
def skip9 : ℕ := eval% byEleven 9
set_option maxHeartbeats 20000000 in
noncomputable def skip9_eq_p : PLift (Nat.beq (byEleven 9) skip9 = true) := ⟨by decide +kernel⟩
def skip10 : ℕ := eval% byEleven 10
set_option maxHeartbeats 20000000 in
noncomputable def skip10_eq_p : PLift (Nat.beq (byEleven 10) skip10 = true) := ⟨by decide +kernel⟩
def band0 : ℕ := eval% interleaved 0
set_option maxHeartbeats 20000000 in
noncomputable def band0_eq_p : PLift (Nat.beq (interleaved 0) band0 = true) := ⟨by decide +kernel⟩
def band1 : ℕ := eval% interleaved 1
set_option maxHeartbeats 20000000 in
noncomputable def band1_eq_p : PLift (Nat.beq (interleaved 1) band1 = true) := ⟨by decide +kernel⟩
def band2 : ℕ := eval% interleaved 2
set_option maxHeartbeats 20000000 in
noncomputable def band2_eq_p : PLift (Nat.beq (interleaved 2) band2 = true) := ⟨by decide +kernel⟩
def band3 : ℕ := eval% interleaved 3
set_option maxHeartbeats 20000000 in
noncomputable def band3_eq_p : PLift (Nat.beq (interleaved 3) band3 = true) := ⟨by decide +kernel⟩
def band4 : ℕ := eval% interleaved 4
set_option maxHeartbeats 20000000 in
noncomputable def band4_eq_p : PLift (Nat.beq (interleaved 4) band4 = true) := ⟨by decide +kernel⟩
def band5 : ℕ := eval% interleaved 5
set_option maxHeartbeats 20000000 in
noncomputable def band5_eq_p : PLift (Nat.beq (interleaved 5) band5 = true) := ⟨by decide +kernel⟩
def band6 : ℕ := eval% interleaved 6
set_option maxHeartbeats 20000000 in
noncomputable def band6_eq_p : PLift (Nat.beq (interleaved 6) band6 = true) := ⟨by decide +kernel⟩
def band7 : ℕ := eval% interleaved 7
set_option maxHeartbeats 20000000 in
noncomputable def band7_eq_p : PLift (Nat.beq (interleaved 7) band7 = true) := ⟨by decide +kernel⟩
def band8 : ℕ := eval% interleaved 8
set_option maxHeartbeats 20000000 in
noncomputable def band8_eq_p : PLift (Nat.beq (interleaved 8) band8 = true) := ⟨by decide +kernel⟩
def band9 : ℕ := eval% interleaved 9
set_option maxHeartbeats 20000000 in
noncomputable def band9_eq_p : PLift (Nat.beq (interleaved 9) band9 = true) := ⟨by decide +kernel⟩

def lanes (i : ℕ) : ℕ :=
  if Nat.ble i 4 then (if Nat.ble i 1 then (if Nat.ble i 0 then (skip0) else (skip1)) else (if Nat.ble i 2 then (skip2) else (if Nat.ble i 3 then (skip3) else (skip4)))) else (if Nat.ble i 7 then (if Nat.ble i 5 then (skip5) else (if Nat.ble i 6 then (skip6) else (skip7))) else (if Nat.ble i 8 then (skip8) else (if Nat.ble i 9 then (skip9) else (skip10))))

theorem lanes_bit {x d i : ℕ} (hx : x < 104200000) (hr : x%9=1) (hh : hard 5 x)
    (hi : i < 1048576) (he : x/9 = 11*i+d) (hd : d < 11) : hit (lanes d) i := by
  have ht := byEleven_bit hx hr hh hi he
  have h : byEleven d = lanes d := by
    interval_cases d
    · exact Nat.beq_eq.mp skip0_eq_p.down
    · exact Nat.beq_eq.mp skip1_eq_p.down
    · exact Nat.beq_eq.mp skip2_eq_p.down
    · exact Nat.beq_eq.mp skip3_eq_p.down
    · exact Nat.beq_eq.mp skip4_eq_p.down
    · exact Nat.beq_eq.mp skip5_eq_p.down
    · exact Nat.beq_eq.mp skip6_eq_p.down
    · exact Nat.beq_eq.mp skip7_eq_p.down
    · exact Nat.beq_eq.mp skip8_eq_p.down
    · exact Nat.beq_eq.mp skip9_eq_p.down
    · exact Nat.beq_eq.mp skip10_eq_p.down
  rwa [← h]

def mixed : ℕ := eval% Nat.lor band0 (Nat.lor band1 (Nat.lor band2 (Nat.lor band3 (Nat.lor band4 (Nat.lor band5 (Nat.lor band6 (Nat.lor band7 (Nat.lor band8 (band9)))))))))
noncomputable def mixed_eq_p : PLift (Nat.beq (Nat.lor band0 (Nat.lor band1 (Nat.lor band2 (Nat.lor band3 (Nat.lor band4 (Nat.lor band5 (Nat.lor band6 (Nat.lor band7 (Nat.lor band8 (band9)))))))))) mixed = true) := ⟨by decide +kernel⟩

theorem mixed_bit {x d i : ℕ} (hx : x < 104200000) (hr : x%9=1) (hh : hard 5 x)
    (hd : d < 10) (hi : i < 2097152) (he : x/9+i = 1226000+1111111*d) :
    hit mixed (10*i+d) := by
  have ht := interleaved_bit hx hr hh hd hi he
  rw [← Nat.beq_eq.mp mixed_eq_p.down]
  interval_cases d
  · rw [Nat.beq_eq.mp band0_eq_p.down] at ht
    exact (joinL ht _)
  · rw [Nat.beq_eq.mp band1_eq_p.down] at ht
    exact (joinR _ (joinL ht _))
  · rw [Nat.beq_eq.mp band2_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinL ht _)))
  · rw [Nat.beq_eq.mp band3_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinL ht _))))
  · rw [Nat.beq_eq.mp band4_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinL ht _)))))
  · rw [Nat.beq_eq.mp band5_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinL ht _))))))
  · rw [Nat.beq_eq.mp band6_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinL ht _)))))))
  · rw [Nat.beq_eq.mp band7_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinL ht _))))))))
  · rw [Nat.beq_eq.mp band8_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinL ht _)))))))))
  · rw [Nat.beq_eq.mp band9_eq_p.down] at ht
    exact (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ (joinR _ ht)))))))))

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def uMask : ℕ := eval% Nat.land normed5 (low 1260000)
noncomputable def u_eq_p : PLift (Nat.beq (Nat.land normed5 (low 1260000)) uMask = true) := ⟨by decide +kernel⟩

def low100k : ℕ := eval% low 100000
noncomputable def low100k_eq_p : PLift (Nat.beq (low 100000) low100k = true) := ⟨by decide +kernel⟩

def mx0 : ℕ := eval% Nat.land (Nat.shiftRight mixed 0) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx0_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 0) (low 520000)) mx0 = true) := ⟨by decide +kernel⟩
def mx1 : ℕ := eval% Nat.land (Nat.shiftRight mixed 420000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx1_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 420000) (low 520000)) mx1 = true) := ⟨by decide +kernel⟩
def mx2 : ℕ := eval% Nat.land (Nat.shiftRight mixed 840000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx2_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 840000) (low 520000)) mx2 = true) := ⟨by decide +kernel⟩
def mx3 : ℕ := eval% Nat.land (Nat.shiftRight mixed 1260000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx3_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 1260000) (low 520000)) mx3 = true) := ⟨by decide +kernel⟩
def mx4 : ℕ := eval% Nat.land (Nat.shiftRight mixed 1680000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx4_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 1680000) (low 520000)) mx4 = true) := ⟨by decide +kernel⟩
def mx5 : ℕ := eval% Nat.land (Nat.shiftRight mixed 2100000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx5_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 2100000) (low 520000)) mx5 = true) := ⟨by decide +kernel⟩
def mx6 : ℕ := eval% Nat.land (Nat.shiftRight mixed 2520000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx6_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 2520000) (low 520000)) mx6 = true) := ⟨by decide +kernel⟩
def mx7 : ℕ := eval% Nat.land (Nat.shiftRight mixed 2940000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx7_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 2940000) (low 520000)) mx7 = true) := ⟨by decide +kernel⟩
def mx8 : ℕ := eval% Nat.land (Nat.shiftRight mixed 3360000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx8_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 3360000) (low 520000)) mx8 = true) := ⟨by decide +kernel⟩
def mx9 : ℕ := eval% Nat.land (Nat.shiftRight mixed 3780000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx9_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 3780000) (low 520000)) mx9 = true) := ⟨by decide +kernel⟩
def mx10 : ℕ := eval% Nat.land (Nat.shiftRight mixed 4200000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx10_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 4200000) (low 520000)) mx10 = true) := ⟨by decide +kernel⟩
def mx11 : ℕ := eval% Nat.land (Nat.shiftRight mixed 4620000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx11_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 4620000) (low 520000)) mx11 = true) := ⟨by decide +kernel⟩
def mx12 : ℕ := eval% Nat.land (Nat.shiftRight mixed 5040000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx12_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 5040000) (low 520000)) mx12 = true) := ⟨by decide +kernel⟩
def mx13 : ℕ := eval% Nat.land (Nat.shiftRight mixed 5460000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx13_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 5460000) (low 520000)) mx13 = true) := ⟨by decide +kernel⟩
def mx14 : ℕ := eval% Nat.land (Nat.shiftRight mixed 5880000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx14_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 5880000) (low 520000)) mx14 = true) := ⟨by decide +kernel⟩
def mx15 : ℕ := eval% Nat.land (Nat.shiftRight mixed 6300000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx15_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 6300000) (low 520000)) mx15 = true) := ⟨by decide +kernel⟩
def mx16 : ℕ := eval% Nat.land (Nat.shiftRight mixed 6720000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx16_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 6720000) (low 520000)) mx16 = true) := ⟨by decide +kernel⟩
def mx17 : ℕ := eval% Nat.land (Nat.shiftRight mixed 7140000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx17_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 7140000) (low 520000)) mx17 = true) := ⟨by decide +kernel⟩
def mx18 : ℕ := eval% Nat.land (Nat.shiftRight mixed 7560000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx18_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 7560000) (low 520000)) mx18 = true) := ⟨by decide +kernel⟩
def mx19 : ℕ := eval% Nat.land (Nat.shiftRight mixed 7980000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx19_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 7980000) (low 520000)) mx19 = true) := ⟨by decide +kernel⟩
def mx20 : ℕ := eval% Nat.land (Nat.shiftRight mixed 8400000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx20_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 8400000) (low 520000)) mx20 = true) := ⟨by decide +kernel⟩
def mx21 : ℕ := eval% Nat.land (Nat.shiftRight mixed 8820000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx21_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 8820000) (low 520000)) mx21 = true) := ⟨by decide +kernel⟩
def mx22 : ℕ := eval% Nat.land (Nat.shiftRight mixed 9240000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx22_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 9240000) (low 520000)) mx22 = true) := ⟨by decide +kernel⟩
def mx23 : ℕ := eval% Nat.land (Nat.shiftRight mixed 9660000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx23_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 9660000) (low 520000)) mx23 = true) := ⟨by decide +kernel⟩
def mx24 : ℕ := eval% Nat.land (Nat.shiftRight mixed 10080000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx24_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 10080000) (low 520000)) mx24 = true) := ⟨by decide +kernel⟩
def mx25 : ℕ := eval% Nat.land (Nat.shiftRight mixed 10500000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx25_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 10500000) (low 520000)) mx25 = true) := ⟨by decide +kernel⟩
def mx26 : ℕ := eval% Nat.land (Nat.shiftRight mixed 10920000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx26_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 10920000) (low 520000)) mx26 = true) := ⟨by decide +kernel⟩
def mx27 : ℕ := eval% Nat.land (Nat.shiftRight mixed 11340000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx27_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 11340000) (low 520000)) mx27 = true) := ⟨by decide +kernel⟩
def mx28 : ℕ := eval% Nat.land (Nat.shiftRight mixed 11760000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx28_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 11760000) (low 520000)) mx28 = true) := ⟨by decide +kernel⟩
def mx29 : ℕ := eval% Nat.land (Nat.shiftRight mixed 12180000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx29_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 12180000) (low 520000)) mx29 = true) := ⟨by decide +kernel⟩
def mx30 : ℕ := eval% Nat.land (Nat.shiftRight mixed 12600000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx30_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 12600000) (low 520000)) mx30 = true) := ⟨by decide +kernel⟩
def mx31 : ℕ := eval% Nat.land (Nat.shiftRight mixed 13020000) (low 520000)
set_option maxHeartbeats 20000000 in
noncomputable def mx31_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight mixed 13020000) (low 520000)) mx31 = true) := ⟨by decide +kernel⟩

def mxChunk (c : ℕ) : ℕ := (if Nat.ble c 15 then (if Nat.ble c 7 then (if Nat.ble c 3 then (if Nat.ble c 1 then (if Nat.ble c 0 then mx0 else mx1) else (if Nat.ble c 2 then mx2 else mx3)) else (if Nat.ble c 5 then (if Nat.ble c 4 then mx4 else mx5) else (if Nat.ble c 6 then mx6 else mx7))) else (if Nat.ble c 11 then (if Nat.ble c 9 then (if Nat.ble c 8 then mx8 else mx9) else (if Nat.ble c 10 then mx10 else mx11)) else (if Nat.ble c 13 then (if Nat.ble c 12 then mx12 else mx13) else (if Nat.ble c 14 then mx14 else mx15)))) else (if Nat.ble c 23 then (if Nat.ble c 19 then (if Nat.ble c 17 then (if Nat.ble c 16 then mx16 else mx17) else (if Nat.ble c 18 then mx18 else mx19)) else (if Nat.ble c 21 then (if Nat.ble c 20 then mx20 else mx21) else (if Nat.ble c 22 then mx22 else mx23))) else (if Nat.ble c 27 then (if Nat.ble c 25 then (if Nat.ble c 24 then mx24 else mx25) else (if Nat.ble c 26 then mx26 else mx27)) else (if Nat.ble c 29 then (if Nat.ble c 28 then mx28 else mx29) else (if Nat.ble c 30 then mx30 else mx31)))))

theorem mxChunk_eq {c : ℕ} (hc : c < 32) :
    Nat.land (Nat.shiftRight mixed (Nat.mul c 420000)) (low 520000) = mxChunk c := by
  interval_cases c
  · exact Nat.beq_eq.mp mx0_eq_p.down
  · exact Nat.beq_eq.mp mx1_eq_p.down
  · exact Nat.beq_eq.mp mx2_eq_p.down
  · exact Nat.beq_eq.mp mx3_eq_p.down
  · exact Nat.beq_eq.mp mx4_eq_p.down
  · exact Nat.beq_eq.mp mx5_eq_p.down
  · exact Nat.beq_eq.mp mx6_eq_p.down
  · exact Nat.beq_eq.mp mx7_eq_p.down
  · exact Nat.beq_eq.mp mx8_eq_p.down
  · exact Nat.beq_eq.mp mx9_eq_p.down
  · exact Nat.beq_eq.mp mx10_eq_p.down
  · exact Nat.beq_eq.mp mx11_eq_p.down
  · exact Nat.beq_eq.mp mx12_eq_p.down
  · exact Nat.beq_eq.mp mx13_eq_p.down
  · exact Nat.beq_eq.mp mx14_eq_p.down
  · exact Nat.beq_eq.mp mx15_eq_p.down
  · exact Nat.beq_eq.mp mx16_eq_p.down
  · exact Nat.beq_eq.mp mx17_eq_p.down
  · exact Nat.beq_eq.mp mx18_eq_p.down
  · exact Nat.beq_eq.mp mx19_eq_p.down
  · exact Nat.beq_eq.mp mx20_eq_p.down
  · exact Nat.beq_eq.mp mx21_eq_p.down
  · exact Nat.beq_eq.mp mx22_eq_p.down
  · exact Nat.beq_eq.mp mx23_eq_p.down
  · exact Nat.beq_eq.mp mx24_eq_p.down
  · exact Nat.beq_eq.mp mx25_eq_p.down
  · exact Nat.beq_eq.mp mx26_eq_p.down
  · exact Nat.beq_eq.mp mx27_eq_p.down
  · exact Nat.beq_eq.mp mx28_eq_p.down
  · exact Nat.beq_eq.mp mx29_eq_p.down
  · exact Nat.beq_eq.mp mx30_eq_p.down
  · exact Nat.beq_eq.mp mx31_eq_p.down

def um0 : ℕ := eval% Nat.land (Nat.shiftRight uMask 0) (low 260000)
noncomputable def um0_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 0) (low 260000)) um0 = true) := ⟨by decide +kernel⟩
def um1 : ℕ := eval% Nat.land (Nat.shiftRight uMask 160000) (low 260000)
noncomputable def um1_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 160000) (low 260000)) um1 = true) := ⟨by decide +kernel⟩
def um2 : ℕ := eval% Nat.land (Nat.shiftRight uMask 320000) (low 260000)
noncomputable def um2_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 320000) (low 260000)) um2 = true) := ⟨by decide +kernel⟩
def um3 : ℕ := eval% Nat.land (Nat.shiftRight uMask 480000) (low 260000)
noncomputable def um3_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 480000) (low 260000)) um3 = true) := ⟨by decide +kernel⟩
def um4 : ℕ := eval% Nat.land (Nat.shiftRight uMask 640000) (low 260000)
noncomputable def um4_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 640000) (low 260000)) um4 = true) := ⟨by decide +kernel⟩
def um5 : ℕ := eval% Nat.land (Nat.shiftRight uMask 800000) (low 260000)
noncomputable def um5_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 800000) (low 260000)) um5 = true) := ⟨by decide +kernel⟩
def um6 : ℕ := eval% Nat.land (Nat.shiftRight uMask 960000) (low 260000)
noncomputable def um6_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 960000) (low 260000)) um6 = true) := ⟨by decide +kernel⟩
def um7 : ℕ := eval% Nat.land (Nat.shiftRight uMask 1120000) (low 260000)
noncomputable def um7_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight uMask 1120000) (low 260000)) um7 = true) := ⟨by decide +kernel⟩

def umChunk (c : ℕ) : ℕ := (if Nat.ble c 3 then (if Nat.ble c 1 then (if Nat.ble c 0 then um0 else um1) else (if Nat.ble c 2 then um2 else um3)) else (if Nat.ble c 5 then (if Nat.ble c 4 then um4 else um5) else (if Nat.ble c 6 then um6 else um7)))

theorem umChunk_eq {c : ℕ} (hc : c < 8) :
    Nat.land (Nat.shiftRight uMask (Nat.mul c 160000)) (low 260000) = umChunk c := by
  interval_cases c
  · exact Nat.beq_eq.mp um0_eq_p.down
  · exact Nat.beq_eq.mp um1_eq_p.down
  · exact Nat.beq_eq.mp um2_eq_p.down
  · exact Nat.beq_eq.mp um3_eq_p.down
  · exact Nat.beq_eq.mp um4_eq_p.down
  · exact Nat.beq_eq.mp um5_eq_p.down
  · exact Nat.beq_eq.mp um6_eq_p.down
  · exact Nat.beq_eq.mp um7_eq_p.down

def skA0 : ℕ := eval% Nat.land skip0 (low 624288)
noncomputable def skA0_eq_p : PLift (Nat.beq (Nat.land skip0 (low 624288)) skA0 = true) := ⟨by decide +kernel⟩
def skB0 : ℕ := eval% Nat.shiftRight skip0 524288
noncomputable def skB0_eq_p : PLift (Nat.beq (Nat.shiftRight skip0 524288) skB0 = true) := ⟨by decide +kernel⟩
def skA1 : ℕ := eval% Nat.land skip1 (low 624288)
noncomputable def skA1_eq_p : PLift (Nat.beq (Nat.land skip1 (low 624288)) skA1 = true) := ⟨by decide +kernel⟩
def skB1 : ℕ := eval% Nat.shiftRight skip1 524288
noncomputable def skB1_eq_p : PLift (Nat.beq (Nat.shiftRight skip1 524288) skB1 = true) := ⟨by decide +kernel⟩
def skA2 : ℕ := eval% Nat.land skip2 (low 624288)
noncomputable def skA2_eq_p : PLift (Nat.beq (Nat.land skip2 (low 624288)) skA2 = true) := ⟨by decide +kernel⟩
def skB2 : ℕ := eval% Nat.shiftRight skip2 524288
noncomputable def skB2_eq_p : PLift (Nat.beq (Nat.shiftRight skip2 524288) skB2 = true) := ⟨by decide +kernel⟩
def skA3 : ℕ := eval% Nat.land skip3 (low 624288)
noncomputable def skA3_eq_p : PLift (Nat.beq (Nat.land skip3 (low 624288)) skA3 = true) := ⟨by decide +kernel⟩
def skB3 : ℕ := eval% Nat.shiftRight skip3 524288
noncomputable def skB3_eq_p : PLift (Nat.beq (Nat.shiftRight skip3 524288) skB3 = true) := ⟨by decide +kernel⟩
def skA4 : ℕ := eval% Nat.land skip4 (low 624288)
noncomputable def skA4_eq_p : PLift (Nat.beq (Nat.land skip4 (low 624288)) skA4 = true) := ⟨by decide +kernel⟩
def skB4 : ℕ := eval% Nat.shiftRight skip4 524288
noncomputable def skB4_eq_p : PLift (Nat.beq (Nat.shiftRight skip4 524288) skB4 = true) := ⟨by decide +kernel⟩
def skA5 : ℕ := eval% Nat.land skip5 (low 624288)
noncomputable def skA5_eq_p : PLift (Nat.beq (Nat.land skip5 (low 624288)) skA5 = true) := ⟨by decide +kernel⟩
def skB5 : ℕ := eval% Nat.shiftRight skip5 524288
noncomputable def skB5_eq_p : PLift (Nat.beq (Nat.shiftRight skip5 524288) skB5 = true) := ⟨by decide +kernel⟩
def skA6 : ℕ := eval% Nat.land skip6 (low 624288)
noncomputable def skA6_eq_p : PLift (Nat.beq (Nat.land skip6 (low 624288)) skA6 = true) := ⟨by decide +kernel⟩
def skB6 : ℕ := eval% Nat.shiftRight skip6 524288
noncomputable def skB6_eq_p : PLift (Nat.beq (Nat.shiftRight skip6 524288) skB6 = true) := ⟨by decide +kernel⟩
def skA7 : ℕ := eval% Nat.land skip7 (low 624288)
noncomputable def skA7_eq_p : PLift (Nat.beq (Nat.land skip7 (low 624288)) skA7 = true) := ⟨by decide +kernel⟩
def skB7 : ℕ := eval% Nat.shiftRight skip7 524288
noncomputable def skB7_eq_p : PLift (Nat.beq (Nat.shiftRight skip7 524288) skB7 = true) := ⟨by decide +kernel⟩
def skA8 : ℕ := eval% Nat.land skip8 (low 624288)
noncomputable def skA8_eq_p : PLift (Nat.beq (Nat.land skip8 (low 624288)) skA8 = true) := ⟨by decide +kernel⟩
def skB8 : ℕ := eval% Nat.shiftRight skip8 524288
noncomputable def skB8_eq_p : PLift (Nat.beq (Nat.shiftRight skip8 524288) skB8 = true) := ⟨by decide +kernel⟩
def skA9 : ℕ := eval% Nat.land skip9 (low 624288)
noncomputable def skA9_eq_p : PLift (Nat.beq (Nat.land skip9 (low 624288)) skA9 = true) := ⟨by decide +kernel⟩
def skB9 : ℕ := eval% Nat.shiftRight skip9 524288
noncomputable def skB9_eq_p : PLift (Nat.beq (Nat.shiftRight skip9 524288) skB9 = true) := ⟨by decide +kernel⟩
def skA10 : ℕ := eval% Nat.land skip10 (low 624288)
noncomputable def skA10_eq_p : PLift (Nat.beq (Nat.land skip10 (low 624288)) skA10 = true) := ⟨by decide +kernel⟩
def skB10 : ℕ := eval% Nat.shiftRight skip10 524288
noncomputable def skB10_eq_p : PLift (Nat.beq (Nat.shiftRight skip10 524288) skB10 = true) := ⟨by decide +kernel⟩

def lanesA (i : ℕ) : ℕ := (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then skA0 else skA1) else skA2) else (if Nat.ble i 4 then (if Nat.ble i 3 then skA3 else skA4) else skA5)) else (if Nat.ble i 8 then (if Nat.ble i 7 then (if Nat.ble i 6 then skA6 else skA7) else skA8) else (if Nat.ble i 9 then skA9 else skA10)))
def lanesB (i : ℕ) : ℕ := (if Nat.ble i 5 then (if Nat.ble i 2 then (if Nat.ble i 1 then (if Nat.ble i 0 then skB0 else skB1) else skB2) else (if Nat.ble i 4 then (if Nat.ble i 3 then skB3 else skB4) else skB5)) else (if Nat.ble i 8 then (if Nat.ble i 7 then (if Nat.ble i 6 then skB6 else skB7) else skB8) else (if Nat.ble i 9 then skB9 else skB10)))

theorem lanesA_eq {d : ℕ} (hd : d < 11) : Nat.land (lanes d) (low 624288) = lanesA d := by
  interval_cases d
  · exact Nat.beq_eq.mp skA0_eq_p.down
  · exact Nat.beq_eq.mp skA1_eq_p.down
  · exact Nat.beq_eq.mp skA2_eq_p.down
  · exact Nat.beq_eq.mp skA3_eq_p.down
  · exact Nat.beq_eq.mp skA4_eq_p.down
  · exact Nat.beq_eq.mp skA5_eq_p.down
  · exact Nat.beq_eq.mp skA6_eq_p.down
  · exact Nat.beq_eq.mp skA7_eq_p.down
  · exact Nat.beq_eq.mp skA8_eq_p.down
  · exact Nat.beq_eq.mp skA9_eq_p.down
  · exact Nat.beq_eq.mp skA10_eq_p.down

theorem lanesB_eq {d : ℕ} (hd : d < 11) : Nat.shiftRight (lanes d) 524288 = lanesB d := by
  interval_cases d
  · exact Nat.beq_eq.mp skB0_eq_p.down
  · exact Nat.beq_eq.mp skB1_eq_p.down
  · exact Nat.beq_eq.mp skB2_eq_p.down
  · exact Nat.beq_eq.mp skB3_eq_p.down
  · exact Nat.beq_eq.mp skB4_eq_p.down
  · exact Nat.beq_eq.mp skB5_eq_p.down
  · exact Nat.beq_eq.mp skB6_eq_p.down
  · exact Nat.beq_eq.mp skB7_eq_p.down
  · exact Nat.beq_eq.mp skB8_eq_p.down
  · exact Nat.beq_eq.mp skB9_eq_p.down
  · exact Nat.beq_eq.mp skB10_eq_p.down

def sliceM (sh : ℕ) : ℕ :=
  Nat.shiftRight (mxChunk (Nat.div sh 420000)) (Nat.mod sh 420000)

def sliceU (sh : ℕ) : ℕ :=
  Nat.shiftRight (umChunk (Nat.div sh 160000)) (Nat.mod sh 160000)

def sliceL (d sh : ℕ) : ℕ :=
  if Nat.ble sh 524287 then Nat.shiftRight (lanesA d) sh
  else Nat.shiftRight (lanesB d) (Nat.sub sh 524288)

def window (v sh8 r : ℕ) : ℕ :=
  let z := Nat.sub v (Nat.mul 100000 r)
  let lo := Nat.sub z 99999
  if Nat.ble 1031001 lo then 0 else
  let hi0 := Nat.add z 1
  let hi := if Nat.ble hi0 1031001 then hi0 else 1031001
  let w := Nat.sub hi lo
  let m := if Nat.beq w 100000 then low100k else low w
  let e := Nat.land (sliceM (Nat.add sh8 lo)) m
  if Nat.beq e 0 then 0 else
  let shu := Nat.add (Nat.div (Nat.sub v (Nat.mul 999999 (Nat.div r 10))) 9) lo
  let eu := Nat.land e (sliceU shu)
  if Nat.beq eu 0 then 0 else
  let s := Nat.add z r
  let shp := Nat.add (Nat.div s 99) lo
  let eup := Nat.land eu (sliceL (Nat.mod (Nat.div s 9) 11) shp)
  Nat.shiftLeft eup lo

def windows (v sh8 : ℕ) : ℕ → ℕ
| 0 => 0
| j+1 =>
  let r := Nat.sub (Nat.div v 100000) j
  Nat.lor (window v sh8 r) (windows v sh8 j)

def row (v : ℕ) := windows v (Nat.mul 10 (Nat.sub 1226000 (Nat.div v 9))) 12

/-- The two middle folds enforce the residue before the row tests. -/
theorem origin {x : ℕ} (hx : x ≤ 10310000000000) (hh : hard 6 x) :
    x%9 = 1 ∧ foldD 10000000 x < 11031000 ∧ hit raw5 (foldD 10000000 x) := by
  have ht : foldD 10000000 x < 11031000 := by change x/10000000+x%10000000 < _;omega
  have h := hard_fold hh (show decimal 10000000 from ⟨7, by decide, rfl⟩)
  have he := residue (lt_trans ht (by decide)) h
  rw [folded_nine (by decide : 10000000%9=1)] at he
  exact ⟨he, ht, raw5_spec_p.down _ (lt_trans ht (by decide)) (by simp) h⟩

theorem sliceM_hit {sh j : ℕ} (hsh : sh / 420000 < 32) (hj : j < 100000)
    (hm : hit mixed (sh + j)) : hit (sliceM sh) j := by
  change hit (Nat.shiftRight (mxChunk (sh / 420000)) (sh % 420000)) j
  rw [← mxChunk_eq hsh]
  refine pull (meet (pull hm _ ?_) (low_iff.mpr ?_)) _ rfl
  · change sh + j = (j + sh % 420000) + (sh / 420000) * 420000
    have := Nat.div_add_mod sh 420000
    omega
  · have := Nat.mod_lt sh (by decide : 0 < 420000)
    omega

theorem sliceU_hit {sh j : ℕ} (hsh : sh / 160000 < 8) (hj : j < 100000)
    (hu : hit uMask (sh + j)) : hit (sliceU sh) j := by
  change hit (Nat.shiftRight (umChunk (sh / 160000)) (sh % 160000)) j
  rw [← umChunk_eq hsh]
  refine pull (meet (pull hu _ ?_) (low_iff.mpr ?_)) _ rfl
  · change sh + j = (j + sh % 160000) + (sh / 160000) * 160000
    have := Nat.div_add_mod sh 160000
    omega
  · have := Nat.mod_lt sh (by decide : 0 < 160000)
    omega

theorem sliceL_hit {d sh j : ℕ} (hd : d < 11) (hj : j < 100000)
    (hl : hit (lanes d) (sh + j)) : hit (sliceL d sh) j := by
  unfold sliceL
  split
  · rename_i hle
    have hlt : sh ≤ 524287 := Nat.ble_eq.mp hle
    rw [← lanesA_eq hd]
    exact pull (meet hl (low_iff.mpr (by omega))) _ (by omega)
  · rename_i hgt
    have hge : 524288 ≤ sh := by
      have : ¬ (sh ≤ 524287) := fun h => hgt (Nat.ble_eq.mpr h)
      omega
    change hit (Nat.shiftRight (lanesB d) (sh - 524288)) j
    rw [← lanesB_eq hd]
    exact pull (pull hl 524288 (j := sh - 524288 + j) (by omega)) _ (by omega)

theorem hit_ne_zero {m j : ℕ} (h : hit m j) : Nat.beq m 0 = false := by
  cases hm : Nat.beq m 0 with
  | false => rfl
  | true =>
    have h0 := Nat.beq_eq.mp hm
    subst h0
    have : (0 : ℕ).testBit j = false := by simp
    exact absurd (this.symm.trans h) Bool.false_ne_true

theorem hit_nz_branch {e r k j : ℕ} (he : hit e j) (hr : hit r k) :
    hit (if Nat.beq e 0 then 0 else r) k := by
  rw [hit_ne_zero he]
  exact hr

theorem windows_ok {v sh8 r k j : ℕ} (hr : r ≤ v/100000) (hj : v/100000 < r+j)
    (hh : hit (window v sh8 r) k) : hit (windows v sh8 j) k := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [windows]
    by_cases h : r+j=v/100000
    · have ht : Nat.sub (Nat.div v 100000) j = r := by change v/100000-j=r;omega
      rw [ht]
      exact joinL hh _
    · exact joinR _ (ih (by omega))

theorem row_ok {x : ℕ} (hx : x ≤ 10310000000000) (hh : hard 6 x) :
    hit (row (foldD 10000000 x)) (x/10000000) := by
  obtain ⟨hr, hv, -⟩ := origin hx hh
  let v := foldD 10000000 x
  let r := (x % 10000000) / 100000
  let k := x / 10000000
  let z := v - 100000 * r
  let s := z + r
  let lo := z - 99999
  let sh8 := 10 * (1226000 - v / 9)
  have hv' : v = k + x % 10000000 := rfl
  have hk_lt : k < 1031001 := by dsimp only [k]; omega
  have hz : k ≤ z ∧ z < k + 100000 := by dsimp only [z, r, k] at *; omega
  have hr' : r ≤ v / 100000 ∧ v / 100000 < r + 12 := by dsimp only [r, k] at *; omega
  have hlo : lo ≤ k ∧ k - lo < 100000 := by dsimp only [lo]; omega
  have hlo_lt : lo < 1031001 := by omega
  apply windows_ok hr'.1 hr'.2
  have ht8 := hard_fold hh (show decimal 100000000 from ⟨8, by decide, rfl⟩)
  let i8 := 1226000 - v / 9 + k / 10
  have he8 : foldD 100000000 x / 9 + i8 = 1226000 + 1111111 * (k % 10) := by
    change (x / 100000000 + x % 100000000) / 9 +
      (1226000 - (x / 10000000 + x % 10000000) / 9 + (x / 10000000) / 10) =
      1226000 + 1111111 * ((x / 10000000) % 10)
    omega
  have hm8 : hit mixed (sh8 + lo + (k - lo)) := by
    have ht' := mixed_bit (show foldD 100000000 x < 104200000 by
        change x / 100000000 + x % 100000000 < _; omega)
      ((folded_nine (by decide : 100000000 % 9 = 1)).trans hr) ht8 (Nat.mod_lt _ (by decide : 0 < 10))
      (by unfold i8 k; omega : i8 < 2097152) he8
    rwa [show 10 * i8 + k % 10 = sh8 + lo + (k - lo) by unfold i8 sh8; omega] at ht'
  have hsm : hit (sliceM (sh8 + lo)) (k - lo) :=
    sliceM_hit (by dsimp only [sh8]; omega) hlo.2 hm8
  let g := foldD 1000000 x
  have he' : g = 9 * k + (v - 999999 * (r / 10)) := by
    change x / 1000000 + x % 1000000 = 9 * k + (v - 999999 * (r / 10))
    dsimp only [r, k] at *
    omega
  have hg : g < 11310000 := by change x / 1000000 + x % 1000000 < _; omega
  have hu := normed5_spec_p.down g (by omega) (fun _ => (folded_nine (by decide : 1000000 % 9 = 1)).trans hr)
    (hard_fold hh ⟨6, by decide, rfl⟩)
  have hu' : hit uMask (g / 9) := by
    rw [← Nat.beq_eq.mp u_eq_p.down]
    exact meet hu (low_iff.mpr (by omega))
  have hshu_eq : (v - 999999 * (r / 10)) / 9 + lo + (k - lo) = g / 9 := by omega
  have hsu : hit (sliceU ((v - 999999 * (r / 10)) / 9 + lo)) (k - lo) :=
    sliceU_hit (by omega) hlo.2 (hshu_eq.symm ▸ hu')
  let f := foldD 100000 x
  have he : f = 99 * k + s := by
    change x / 100000 + x % 100000 = 99 * k + s
    dsimp only [s, z, r, k] at *
    omega
  have hf : f < 104200000 := by change x / 100000 + x % 100000 < _; omega
  have hp := lanes_bit hf ((folded_nine (by decide : 100000 % 9 = 1)).trans hr)
    (hard_fold hh ⟨5, by decide, rfl⟩) (i := k + s / 99) (d := s / 9 % 11) (by omega) (by omega) (by omega)
  have hsl : hit (sliceL (s / 9 % 11) (s / 99 + lo)) (k - lo) :=
    sliceL_hit (Nat.mod_lt _ (by decide : 0 < 11)) hlo.2
      (by rwa [show k + s / 99 = s / 99 + lo + (k - lo) by omega] at hp)
  have hnot_out : Nat.ble 1031001 lo = false := by
    cases hb : Nat.ble 1031001 lo with
    | false => rfl
    | true => have := Nat.ble_eq.mp hb; omega
  let hi := if Nat.ble (z + 1) 1031001 = true then z + 1 else 1031001
  have hhi : k < hi := by
    dsimp only [hi]
    split
    · omega
    · exact hk_lt
  have hmask : hit (if Nat.beq (hi - lo) 100000 = true then low100k else low (hi - lo)) (k - lo) := by
    split
    · rename_i heq
      have h100 := Nat.beq_eq.mp heq
      rw [← Nat.beq_eq.mp low100k_eq_p.down]
      exact low_iff.mpr (by omega)
    · exact low_iff.mpr (by omega)
  have he_hit := meet hsm hmask
  have heu_hit := meet he_hit hsu
  have heup_hit := push (meet heu_hit hsl) lo (by omega : k = (k - lo) + lo)
  unfold window
  change hit (if Nat.ble 1031001 lo = true then 0 else _) k
  rw [hnot_out, if_neg Bool.false_ne_true]
  exact hit_nz_branch he_hit (hit_nz_branch heu_hit heup_hit)

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

/-- Proposed exceptions packed into 44-bit slots. The two halves of the proof
verify coverage, then exclude every relevant pair of entries. -/
def book : ℕ := eval% (([
  0x3085e54bde53085c5a23ca3085c59b23c3085c59ae553085c59a3033085c4df1873085c4a70603085c4a60c430855c127b730834a748c2308346a3fc63083460303a308345afd873082ea227df30822b9f3e630820ecae3430820bee8a030820bed9043081cc599863081cc090973081c1c3a953081afbd6243081af742473081af6d11c3081ace0f673081ac97cb33081ac97b8a3081ac90b883081ac90a5f3081ac907a13081ac906783081ac8fbec3081ac8fac33081a6a11f63081a636a9b3081a6366b43081a635aff3081a5ed2d73081a5e61ac3081a5e36bf3081a4ef8ca3081a2d66a23081a27e83e3081a27e5e33081a27e4573081a26619f3081a265db83081a2653f23081a2652663081a2652033081a2637153081a2636b23081a24b0763081a22df4f3081a22db683081a22d39a3081a21cb673081a21c9db3081a2158b03081a2154c93081a2149143081a2133363081a21320d3081a2131aa3081a212f4f3081a212e263081a212dc33081a2127813081a2126583081a2125f53076ddf486430767f8a9a43076750d53930755b81dda3075452484d30753ac212430753aa9a853072bb608df305c0dd3dd12fa3c56ca0a2f7d23d31892f7d20f6acc2f115ddd5e62f113e64bc72f113e2ca3d2f113e2bb042f0d1ee093b2f0d1ec829c2f0d1e9004c2f0cbf20e232f01f1c05672f01eda13172f00b7c7c9a2ef31168d2e2ee8446cb042ee8442ed672ee843c37fc2ee8042f8e12ee7e50edec2ee7e47dd9c2ee7e46305a2ee7dd15cca2ee7da93ca02ee7da78efb2ee7da3960d2ee7d9e7eab2e6ff9a510b2e318c81ec72e2c981ef922d7776019fc2d523875a002d523548b7d2ce64c3241d2cb997ca8a42c241971e272c24108e9302c18078b0002bd165dfd1e2bd1461efe72bd1461ec002bb87048e6e2bb473d35a72bb4573e7572bb454118d42bb44cab3b62bb449af1482ba84ce05bb2ba84bec37c,
  0x3f0dd26aca73f0dd2526083f00e4f1d0b3eed26b174a3eea21126983ee9cc4a8713ee9cc325b93ee9cb3e3dd3ee9c1ccc383ee9c1b49803ee9ad44b843ee9ac509453ee9abde05d3ee6129de723ee60807f813ee5938f2903ee5938e6db3ecbfec86833e2ed3ba0d83dc7f86aec03da2585151b3d9efe0012e3d9efcf38bc3d9e9ea4f033d9e9ea4b1c3d7a1b7da6d3d795cda2f53d795be5cd83d75a32d5183d7544c3e1d3d7543cf8003d753951fae3cbb00a021e3cb746f381f3c5b43656b43c4316bcffc3c3ef34fe383c04d677f8a3be05444ff13bdfea513e83bdfe95d1a93bdf94928953bbb1386bfb3bbab428f463bbab334d073bb759da25f3bb6fa7c5473bb64592d393bb63afce483bb61f23c003bb61c4766c3b308f5cea43b30889f9763b2c6bd72633af3c4b0cba3aa535a0af83aa52b232433a6262299c93a462cba7473a45cc65d033a4433910093a42730dd483a41b49af273a41b4828883a4194d92543a4193e77243a39068b3983a369136ddc3a36911e73d3a3686a0eeb3a366ab06c93a35963d37b3a354cdebf43965fb2d38a3965fa1e40938ac6e2f80436e8c3b91c636e8c31823a36e8c2c4f8736816298792366188ad9b436565ba889536552b6cf9b3653ea24b0f3653ea247283653e74806b3653e6542133653e63bbd73645f225b8f355debc869e355de14d4ef355b6fae892355a321bc9f354c863a90a34df592ce2634c4116a31434b8e4651f534b8d9cf6eb34b760886cb34b5ff63f953424d24afe2327ded3565e321f90ab4f0321f8dcef5c3128514622331184cc2b6a3117e2e7219310965c6e5f30aec00d15c30ab262243030ab260a17830ab1b8c53f30ab09864b530ab06a9df830ab06a9a1130ab069175930ab066075d30aa9faab6430a9cbaa0fe309ea26d814309e97effc2309093422bf308e76d6d6f308e1778da2308e144bf1f308d38fb954308ccf1845530897f97f4b,
  0x409aa288a0f409aa2889ac4094736f35240925b78180408fe938534408fdf5bdf1408c8ecedc0408c24bd925408bc55fc0d408bc55f82f408afe4463240872db720740839e19118408389f97ca408389dea88408388ed336408388ea849408377db104408377a9fdf408377a2eb4408374cda4b408374cd9e8408374c5b10408374c59844083742328e40837422ea7408374220974083740abef4083740a808408373d26e1408373d25b83ff9c45557b3fb59b972223fa5972c19c3f8b1a457ba3f8b1a457573f8b1a2aa153f8afaca5633f65e310e213f65e2f5cf83f65d9873c43f65d96ed883f657a296ac3f657a293283f657a292c53f657a0e5833f621fdaa283f621fda9c53f44505a1d13f40a24d7063f3ce8a608f3f3cdf03ff63f3cdf0175b3f3cde284563f3c206336b3f3c20633083f3c15fdd6e3f3c15e2fc93f3c15cd47a3f38c62ccc03f38c611f7e3f38c611f1b3f38c52044e3f38c50570c3f38bb96e323f38bb96dcf3f38bb7c08d3f3866d16ae3f3866b6d533f3866b6cf03f3866b696c3f3866b69093f38669bbc73f385c5136f3f385c3b7bd3f385c20e623f385c20a7b3f2625b01013f2624bbec23f1f7abc1313f1f1b25e453f1dd474e893f1dd4099813f1dd3686173f1b618f3103f179e433653f179d4f50d3f179d4f1263f16dfa4f753f16ddbf2693f13856e92d3f137ad8a3c3f1325f85763f132506e873f132506aa93f13241286a3f131b92fdc3f131997b053f12c5a8d913f12a6f39933f118bff0073f0f6c4bb773f0f6b5a0aa3f0f61d0a8e3f0f16922e63f0f0d213063f0f0c14a943f0f0bfc3923f0f027315d3f0f0272d763f0f027060d3f0ef6e08043f0ef084fa43f0ef03bbc73f0ef0346b53f0eed5f6333f0eed581213f0eed57f953f0eed5756c3f0eed574433f0eed573e03f0eed0ed443f0eecb6db73f0eec9e7183f0eec6db033f0eec65a3c3f0e912728c3f0e90ddac8,
  0x40d63d7036040d63d6d8d640d63d6d87340d63d6b03b40d63d5561e40d63d5529a40d63d5523740d63d52d8340d63d52b3140d63d529a540d63d5299c40d63d3a4f540d63c7c18440d63c7bda640d63c7969740d63c6105b40d63c5e95540d28d3229e40d2235694d40c9cc2662e40c9ba92c9d40c61279c2f40b529c122a40b528c7cc640b5201f19140b51f2afb540b4b64384040b4b56a3a640b1701488e40b1701482b40b16657a5040b16596e4440b16596bf240b16596a5d40b1657e5bf40b1657e5b640b1657bac940b164a2a1640b15bf4f4040b15ba1edf40b1109e4d740b10747ebe40b1072d11940b1072cd9540b1072cd3240b106fc82540b1063b5e940b10638f3d40b10638eda40b10638b5640b10638af340b106208a740b106204c040b10544cfe40b1054491740b0fcb1fcd40b0fcb1be640b0fcaf4e040b0fc9722840b0fc96ea440b0fc96e4140b0fc7efca40b0fc7c0ff40b0fc441c740b0fc43de940b0fc2b99c40b0fbd604640b0fbbdd8e40b0fbbd9b040b0fbbd9a740b0fbbb30440b0fbbb2a140b0fba304c40b0fba2c6e40b0fba2c6540ad4d9b4bf40ad4d8077d40ad4d8071a40ad4c8c53e40ad4c73ea840ad43055ce40ad4302d3340ad42ea88c40ad42ea82940ad429782b40ad429763c40ad427ef9d40ad41f664d40acee2510840acee0a3c640aced188f940aced1618740acec246ba40ace3bfb6e40ace3a4e2c40ace3a4dc940ace38f5fe40ace38f21740ace33973540ace2b0bed40ace29855740acd3ded6340acd3ded0040accdd32b240ac8efa4b040ac8dedc3e40ac84497b740ac84314ff40ac842ea7540ac8357cea40ac725d59940ac6f387dd40ac6f1da9b40ac6e7359c40ac6e72dce40ac6e729e740ac653f04240aac294a8d40a8d44123f40a8b5894e940a8b48fb44409db1cec24409da753ebf409da7035d0409d878a8fc409aac2a6c1409aac1202b409aa37cbeb,
  0x424ac3cd154424ac3cd0f1424ac3ccf65424ac3b4e9c424ac3b4ab5424a6fe3957424a6eef718424a654da66424a4fa9d5642311ae6fe04230b10b68f4229a78d9904229a6997514225ececd5242258e9b53142258da72f2422584e19a542258405640422583114014221c9ed79c42216b13d96410364cf289410364cf22641035b6056e41035b45bb041035b2d57441035a519d441035a515ed41035a393984102fbe7b144102f16a25f4102f151c2340ffab22c0e40ffab2282740ffa1b3f5640ffa19b97d40ffa19b91a40ffa19b8b740ffa19921440ffa1991b140ffa180bd840ffa180b7540ffa0a76db40ffa0a4fd540ffa0a4eac40ffa0a4bee40ffa08cd8040ffa08c99940ff971e06540ff970332340ff4255eba40ff42537b440ff423b4fc40ff423b11540ff37d866840ff37c002c40ff37bff6640ff37bd86040ff37a522440fb7e10d9b40dabf44bac40da6a7f62040da6a7f5bd40da6a6487b40da6a644f740da6a6449440da6a61d8540da60f5bc340da60f57dc40da60dd52440da60d85dd40da60c27e240da60019e740da600160040da5fe6e9440da5fe6ab640da5fe6aad40da5fe43a740da5fe41af40da0197eab40da0197b2740da0197ac440da017cd8240da00a3ccf40da00a38e840da008b2b540da0088ba640d9f73501740d9f71c97840d9f71a27240d9f701c3640d9f62609640d6b0b7e7c40d6b0b7a9540d6a7491c440d6a730beb40d6a730b8840d6a730b2540d6a715e4640d6a654fe840d6a63c9ac40d6a63a2a640d6a639ebf40d69da77c740d69cb333640d69cb0a9b40d69bbf15a40d6480625140d6480376440d647eb50f40d647eb4ac40d647eb12840d647eb0c540d647e8a2240d647d076a40d647d038340d646f99df40d646f72d040d646f6ef240d646f6ee940d646f47e340d646dec9d40d646de8b640d646dc58e40d646dc40240d646dc1b040d646dc1a740d646dc01b,
  0x4274282e5794274281383742742813450427427fb51c427427fb1354273d2574564273c9c46b94273c9c1fb34273c9a9cfb4273c9a99144273c8d047a4273c8cdd744273c8b822e4273c8b7e474273c8b5b1f4273c8b57414273c8b57384273bf46e674273bf46e044273bf2e7c84273bf2c0c24273be52c284273be37ee642700f0b82f42700f0b44842700f08d424270048dbf6426fa52fede425a154f2e84252a00b16e4251e33a5e3424ef1ede1f424ef1eddbc424ef1d307a424ef1d2cf6424ef1d2c93424ef1d0584424ef0dee9e424ef0deab7424ee8643c2424ee863fdb424ee84bd23424ee830fe1424ee770183424ee76fd9c424ee757b50424ee757b47424ee757769424ee755441424ee75505a424ee752d32424ee7529ae424ee75294b424ee73ce05424ee73a6f6424ee67bbc0424ee660e7e424edebfe75424eddce4d1424edcd79f7424e8906326424e89062c3424e88eb581424e88120e7424e8812084424e87f9a51424e87f73a5424e87f7342424e87f4c96424e87f4c33424e871dea8424e8703166424e7e703d2424e7e55690424e7c87fb7424b3841042424b382667b424b3826294424b37320c1424b2eb79c3424b2e9f324424b2dab151424b2dab148424b2da8a42424b2da86be424b2da865b424b2d907ed424b2d90406424b2421ad2424b2406d90424b232d8f6424ad8c8201424ad7d3fc2424acf72731424acf71f63424acf59d0e424acf59cab424acf59927424acf598c4424acf57221424acf3ef69424acf3eb82424ace65acf424ace656f1424ace656e8424ace62fe2424ace4d439424ace4d052424ace4ad8d424ace4ad2a424ace4a9af424ace4a9a6424ace4a94c424ace4a943424acd56770424ac4dc072424ac4c3e1d424ac4c3dba424ac4c3a36424ac4c39d3424ac4c1330424ac4c12cd424ac4a9078424ac4a8c91424ac3e7e96424ac3cfbde424ac3cf800424ac3cf7f7,
  0x498f8cb40c2498f8cb3ed3498f8c9be13498f8c9ba2c498f2d563aa498f2ccfb8a498f2782507498d7acb755498d7a75dff498d7a5db47498d7a5d7c3498d7a5d760498d1affaab498d0cb1ae9498d0bbd8aa497ef9ce268497cec5605b497b35a43f5497ad6462ff497291089cf496c52bfdef496bf3620d7496bf361cf9496aab54398496aab53fb1496a4bf6299496a4bf5ebb4969ed8c1ea4969ec7f978496839b7de74968399f7ab4967da416b54967cbf34fb4967caff8f549669cfcd0e4963b1f4e004958147f7b84957ab9804348eba6c91f148d77b9112148d72fc8ea748d6bc2bce148c6c56b60048c6660d50148c2ac5e45f48b2447f20d48b1e52111748b1e508a7848b1da8b226488ca44aa6047ccca1f41747ca4a1ca5747a7fbbc70747a5770acef4766c1ddf354718125ea0f4712c11904e4701c3df2d045d80a2f865458d4659463455b9af3d1f44f01b0ef2144eed2feadc44c992406dd43f3d2fe62843ec73ac28743ec73ac22443ec72b804843ec6a0a57243ec692e5eb43ec692bedc43ec6913c8743e8b9ffc0c43e8b9ff89143e8b9ff82543e8b90b65243e8b07621243e8b0761af43e8b05db7343e8af846e243e8af842fb43e8af81fd343e8af81eaa43e8af81bec43e8af69d7e43e8af6999743e8a5fb06343e8a5e032143e8511811343e85023f3743e85023ed443e8468222243e4967754143ce9bcbfb743ce9bc98a843c3794149243c3793ed8343c3784d25343c36fba52243c36fb7cea43c36ec62e343c36ec3aab43c36ea8e9243bfbf94a9343bf56ad38143bf55b914243bf55b901943bf4c321d242784105c334277ec3da884277ec3da254277eb497e64277eb2eaa44277e2b43af4277e29bd734277e1c01704277e1bd7404277e1a7b344277835631342778262137427487592344274329140d42743291026427429227554274290a0b642742907a13427429079b0427428ef374,
  0x4da06f528ac4da06f524c54da066d85954da066d81ae4da066bd4094da066a78ba4da065e43564da065e3f6f4da065cbd234da065cb93c4da065c96144da065c92364da065c922d4da064d7ae44da064d77064da064d76fd4da064d4ff74da05c426a44da05c3f7d04da05a4142e4da010eb4764da007621de4da00761e5a4da00761df74d9ec3373174d9d15fa88e4d9d0b7d03c4d9d0b622fa4d9d0a707674d9cac375dc4d9cac1f3244d9cac1ef3d4d9cab2ad074d9c4cbe79b4d9c4bb1ec64d9bf7f939b4d9bf7f8fb44d8e8e887614d8782335a14d865b978204d8648899404d7f52f58564d7bee295664d7b2fa30504d7b1a7726e4d7ac6a3a644d77d554b2e4d776c6d41c4d776b791dd4d77016cf354d76a31b7144c93820a2054c9381138b74c8f6a0c4264c8f69181e74c6e42400454c6e414be064c6a29359914c6a28417524c6a1eb80dc4c5d7cffc834c5a23a59464c59512df734c5538234e14c3000f16354c3000f124e4c3000d68904c2ff767fb64c2ff7650e24c2ff74d2114c2be7e6ba34c2be7e67bc4c2bde5d5244c2bde5a6504c0acb870574c0ab66084f4c0ab59caba4c0ab56c6104c09ceb83b74c0706868a34c0706868404c0706864bc4c06fcfd2244c02ee8829c4c02847bff44bfe4e19d634bec1fef1794be4380a3b54be15ce856b4bdda31bcf44bb858bbfc74b2ea8713284b2ea7957884b2ea77d14c4b2ea77d0e94b2ea6867a44b2caf148124b1e878cd524b1ad7142744b0c5a3c47e4b082d2aa554b07cdb45124b05bb7624f4b054dcccde4b041407b1c4b03b4a9a1d4af9b039a1d4af6004c9524af5965625c4af58ce46c74ab057467b84a9639b5da24a6867d62b04a643e10ae44a4b033fb5d4a4a861b3ee49b674c8555499346488094993464842249919368255499134200ef4991340a53d4991340a15f499125bece44990c551c0a498f8cb4698498f8cb42ba498f8cb42b1,
  0x4def0ab2b834def0037e1e4deeff463514dd978ec65f4dcdecbc0c04dcde3326634dcde0fb8fd4dcd8d606d04dcd83d70514dcd83d6c734dcd83d494b4dcd83d45644dcd83bbf284dcd7a324cb4dca32f9b7b4dca32f97944dca2985c644dca29704fc4dca296d6284dc9d3b3cd14dc9d398f8f4dc9d398ba84dc9d37de664dc9ca42cf14dc9ca2aa394dc9ca2a65b4dc9ca2a6524dc9ca2a2744dc9ca27faf4dc9ca27f4c4dc9ca27bc84dc9ca27b654dc9ca11c9b4dc9ca11c384dc9ca0fcf74dc9ca0f9194dc9ca0f9104dc9ca0f58c4dc9ca0f5324dc9ca0f5294dc9ca0d20a4dc9ca0ce234dc9c9f6ef64dc9c9f47e74dc9c93647f4dc9c91b73d4dc9c91b3564dc9c902d1a4dc9c829c0d4dc9c09e16b4dc9c0889a04dc9c08629a4dc9bface004dc9bf947c44dc9bf920be4dc9bf918f94dc9bf8f1ea4dc9bea058e4dc9b6086614dc96acc9a64dc96acc5bf4dc96ab1c014dc96ab181a4dc96ab14964dc96ab14334dc96a966f14dc969c01344dc969bfd4d4dc961433274dc96142f404dc9614083a4dc9612819b4dc9611264c4dc96036ab54dc960366ce4dc96033fc84dc95f277564dc956ad4364dc956aa5624dc5b11ffa74dc5b11fbc04dc5b1052654dc5b1052024dc5b104e7e4dc5b104e1b4dc5b104a974dc5b104a344dc5b0e9d554dc5b0e9cf24dc5b0137354dc5b01334e4dc5aff5b1f4dc5a6a236e4dc5a68a0b64dc5a689d324dc5a689ccf4dc5a68762c4dc5a6875c94dc5a595afc4dc5a57d45d4db365874cc4db306293cd4dafabd93634dafa24fce44da4f25132e4da4e76f5194da492f55604da492f51794da492f2e514da4896c6a64da4896c2bf4da489511964da4876bbf54da47fc77394da47de25764da47de218f4da47ddfa894da47dc9b654da47dc93974da47dc45794da47d96a934da429f5f6b4da3ca97e754da3c10e7f64da139653a64da12f0576a4da070499534da0704956c,
  0x4f278d7f52d4f27840e54d4f27831a3174f278301cdb4f257693a424f23d4026cf4f23d3ea0394f23d2dd7c74f1979a748e4f19656d3cb4f191957ca04f1910daabe4f1910c24284f1910c20414f1910bfd194f1910bf9324f190fcbb3d4f190fcb7564f190fc67b54f190750ffe4f19071dc804f190644bcd4f1906447e64f1906420e04f1905052924f18b1647074f18b1499c54f18a7d82204f18a7c2a554f18a6e3fe14f1762103e84f15bffaa8f4f15b670e9d4f15b65615b4f15b655f094f15b57ce564f15acccae54f15abdb3934f15abdb1a44f15abd88a64f15abc06514f15572e0bf4f155715a294f1557156424f15571356c4f15571337d4f15571331a4f15571318e4f1557131854f155712f964f155712f334f155712da74f1556373f64f15561f13e4f15561ed604f15561ed574f154d8c0264f154d712e44f154d6e9e64f154d5653f4f154cb04864f154c981ce4f154c97df04f154c97de74f154c959334f154c957444f154c956e14f154c9554c4f154c7d67b4f154c7d29d4f154c7d2944f154c7d0a54f154c7ceb64f154c7a80a4f154c7a7a74f1542f651c4f148ed05f64f148ddc3b74f14843a7054f1424f508c4f1193dfa0e4f115cefd3e4f113499fae4f11347f26c4f11347f2094f1133a5d6f4f11338d5444f11338b02d4f11338ae3e4f1132995604f11327e5cc4f112a040bd4f1129e937b4f1129e918c4f11290fe7e4f1128f513c4f10d523bf74f10d508eb54f10d42fa7e4f10cabe65d4f10c9b1d884f0315f6f604ef07597d654eeee5431214e6bcc5a71f4e07a0912e94e079f9d0aa4e03876e59f4e03867a3604df804da4e04df7452c8154df6e726a744df6dd9d3f54df32d7a0754df323f09f64df323d83ba4df323d5cb44df2c47a6ab4df2c47a2c44df2c461c884df2baf102c4df2b0733f34def0ae5f644def0acdcac4def0acd9284def0acd8c54def0acb2224def0ab5670,
  0x4f3a901526c4f3a8e603524f3a8e4abea4f3a8e4a8034f3a8e4a7a04f3a8e4809a4f3a8e47d164f3a8e47cb34f3a8e2fa5e4f3a8e2f9fb4f3a8d6ec004f3a8d6e8224f3a8d6c1764f3a8d6c1134f3a8d569484f3a8d565c44f3a8d5656a4f3a8d565614f3a8d561e64f3a8d561834f3a8d53ebe4f3a8d53e5b4f3a8d53b3a4f3a8d53ae04f3a8d53ad74f3a8d53a7d4f3a8d53a744f3a8d514344f3a8d513d14f3a8d3bc064f3a8d3b8824f3a8d3b8284f3a8d3b81f4f3a8d3b6934f3a8d3b4a44f3a8d3b4414f3a8d3b2b54f3a8d39f324f3a8d39f294f3a8d3917c4f3a8d391194f3a8d38f8d4f3a8d38d9e4f3a8d38d954f3a8d38d324f3a8d38baf4f3a8d38ba64f3a8d20add4f3a8d206ff4f3a8ce82544f3a8ccfdad4f3a8cbfe0e4f3a8c6238e4f3a8c61fb04f3a8c5f9044f3a8c5f8a14f3a8c483f94f3a8c4745d4f3a8c472654f3a8c470764f3a8c45cf34f3a8c44b5f4f3a8c449704f3a8bdbb6e4f3a83ccf4e4f3a83b220c4f3a83b21a94f3a8346b154f3a82d8d724f3a82d8d0f4f3a82bdfcd4f3a57580464f3a2df44d24f3a2df44c94f3a2d002934f39cfa459e4f39cf8edd34f39cf8e9ec4f39cf58ea24f39ceb2a6e4f39ce97d2c4f39ce97cc94f39c5293ef4f39c50e6ad4f39c50e64a4f39c4f8afb4f39c4f8a984f39c48a78b4f39c41cb7d4f3979ba28d4f3979b77a04f388b4b8764f388a576374f36d3a9bce4f36d38ee8c4f367ec6c7e4f36753d4734f36746416e4f36744beb64f36744bacf4f36744b9434f36744942c4f3674493c94f3674311744f367430d8d4f366d83c484f3669ce27d4f3669b353b4f36150606f4f360a8881d4f360a705654f360a7017e4f2ba68791c4f2b9c24e0c4f2b472981d4f27f78a6384f27f771fa24f27f6657304f27ecf5cc24f27ecf47474f27ecdc0b14f27ec01a8c4f27e36c64c4f27e27840d4f27b6fa1ce4f27971fcd04f278d97bcc4f278d96651,
  0x4f3df2200194f3df21fc954f3df21fc324f3df21d5864f3df207dbb4f3df207d584f3df204ef04f3df146b7f4f3df12be3d4f3df12bdda4f3df12ba564f3df12b9f34f3df1137a74f3df1133c04f3df1110984f3df110cb14f3de8b173f4f3de8b13584f3de8aec524f3de89699a4f3de8966164f3de8965b34f3de87b8714f3de8660a64f3de7bd5004f3de7bd1224f3de7baa134f3de7a4ecd4f3de7a4e6a4f3de7a4ae64f3de7a4a834f3de7a27be4f3de7a275b4f3de7a23e04f3de7a23d74f3de7a237d4f3de7a23744f3de79fcd14f3de78a1284f3de789da44f3de789d414f3de787a194f3de7876954f3de78763b4f3de7876324f3de771eca4f3de71e89c4f3de6b0c8e4f3de6b08b04f3de6ae1a14f3de695f4c4f3de695b6e4f3de695b654f3de69345f4f3ddf2805d4f3dde1b84e4f3dde00aa94f3ddde884b4f3ddd2760f4f3ddd0c8cd4f3ddc185024f3d92a9cc54f3d893b3eb4f3d89206464f3d89058a14f3d882eb164f3d7ea54974f3bc1478894f3affc48714f3af63b1f24f3aecb1bd64f3aecb1b734f3aec96e944f3aec96d084f3aa13ffea4f3aa13fc034f3aa04ba304f3a97e9daf4f3a97e99c84f3a97d3a384f3a97d17194f3a97d138c4f3a97d13324f3a97d119d4f3a97cfe1a4f3a97cf6554f3a97cf06d4f3a97cee7e4f3a97cec864f3a97ceaa04f3a97cea974f3a97b907a4f3a97b8cf64f3a97b8c934f3a97b696b4f3a97b664a4f3a97b65844f3a9755cff4f3a96f827f4f3a96dffc74f3a96dfbe94f3a96dfbe04f3a96df8024f3a96de2ea4f3a96dd53d4f3a96dd4da4f3a96dd34e4f3a96dd15f4f3a96dd1564f3a96dd0f34f3a96dcf674f3a96dbbe44f3a96daa504f3a96da8614f3a96c52854f3a96c4ea74f3a96c4e9e4f3a96c4ac04f3a96c4ab74f3a96c27fb4f3a96c27984f3a96c260c4f3a96c24144f3a96c23b14f3a96c22254f3a96a9d754f3a95e8f204f3a95ce1de,
  0x4f3e50a505c4f3e50a4c7e4f3e50a4c1b4f3e50a256f4f3e50a250c4f3e50a21884f3e50a21254f3e508c9c64f3e508c5e84f3e508c5df4f3e508c2014f3e508a31a4f3e508a2b74f3e5089f3c4f3e5089f334f3e5089ed94f3e5089ed04f3e5089b554f3e5089b4c4f3e5089af24f3e5089ae94f3e508976e4f3e508970b4f3e508782d4f3e50877ca4f3e50874464f3e50873e34f3e508705f4f3e5086ffc4f3e5071c844f3e50718a64f3e507189d4f3e50714bf4f3e50714b64f3e50710d84f3e506f5754f3e506f1974f3e506f18e4f3e506ee0a4f3e506edb04f3e506eda74f3e506e9c94f3e506c6a14f3e4f95cfd4f3e4f959164f3e4f7afbb4f3e4f7abd44f3e49c1c6b4f3e480cd514f3e47f6db84f3e47f4a994f3e47f46b24f3e47dc3fa4f3e47dc0764f3e47dc0134f3e47c12d14f3e471b5ff4f3e471b2214f3e471b2184f3e4718b124f3e47033474f3e4702f694f3e4702f604f3e4702bdc4f3e4702b824f3e4702b794f3e47008bd4f3e470085a4f3e47004df4f3e47004d64f3e470047c4f3e47004734f3e46fddd04f3e46fdd6d4f3e46ea5464f3e46e86054f3e46e82274f3e46e821e4f3e46e7e9a4f3e46e7e404f3e46e7e374f3e46e5d6a4f3e46e5b184f3e46e598c4f3e46e59834f3e46e573a4f3e46e57314f3e46e55ae4f3e46e55a54f3e46e559c4f3e46e30224f3e46e2e964f3e46cd0f54f3e4694de84f3e467c5b44f3e4626fe24f3e46248d34f3e460f16b4f3e460ed8d4f3e460ed844f3e460e9af4f3e460e9a64f3e460c67e4f3e460c2a04f3e460c2974f3e4609b914f3e45f3c5b4f3e45f3a6c4f3e45f193c4f3e45f174d4f3e45f155e4f3e45f15554f3e45f136f4f3e45f13664f3e45a0ba94f3e451ab4e4f3e412c4444f3e3d76a794f3e3d612ae4f3e3d5eba84f3e3d0b3824f3e3c8570e4f3dfb913d74f3df23adbe4f3df23a9d74f3df2386af4f3df2382c84f3df222afd,
  0x4f4214b412a4f4214b3d434f4213dac904f420b42d634f420b4297c4f420b2aaab4f420b2a7274f420b2a6cd4f420b2a6c44f420b2a2e64f420b120914f420b0f9824f420b0d2734f420a4eb244f420a368cf4f420a364e84f420a33c4d4f420a3386f4f420a1deb54f420a1b7a64f420188a124f4200af5784f4200ace724f4200948364f41a242fb24f41a14ed734f41a1340314f40c66c67d4f405fd08334f3f101efec4f3eba65c084f3eba6582a4f3eba658214f3eba654434f3eba6311b4f3eba62d344f3eba4aadf4f3eba4a6f84f3eb98c3904f3eb97164e4f3eb95690c4f3eb9565254f3eb0f44634f3eb0f407c4f3eb0decfb4f3eb0dc1ab4f3eb0dbdc44f3eb0dba404f3eb0db9dd4f3eb0c37eb4f3eb0c37884f3eb0c0eed4f3eb0c0cfe4f3eb0c0b0f4f3eb0be4004f3eb0a8a464f3eb0002244f3eafe7fcf4f3eafe7bf14f3eafe7be84f3eafe780a4f3eafe54e24f3eafe515e4f3eafe50fb4f3eafcf5ac4f3eafcf1ce4f3eafcd28d4f3eafcd09e4f3eafcceaf4f3eafccea64f3eafcccc04f3eafcccb74f3eafccabf4f3eafcc8d04f3ea65e5724f3ea645f364f3ea6438304f3ea64369b4f3ea56a3964f3e5b224d04f3e5b220e94f3e5b0778e4f3e5b0772b4f3e5b073a74f3e5b073444f3e5aec9e94f3e5aec6024f3e5a2e2914f3e5a1354f4f3e59f880d4f3e59f84264f3e51b14f04f3e51992384f3e5198e5a4f3e5198e514f3e5198a734f3e51967ae4f3e519674b4f3e51963c74f3e51963644f3e5195fe04f3e5195f7d4f3e5180ba24f3e51807bb4f3e51803d44f3e517e4f64f3e517e4934f3e517e1184f3e517e10f4f3e517e0b54f3e517e0ac4f3e517dd314f3e517dd284f3e517dcce4f3e517dcc54f3e517d94a4f3e517d8e74f3e517ba094f3e517b6224f3e517b29e4f3e517b23b4f3e5165a794f3e51656924f3e516336a4f3e5162fe64f3e5162f834f3e51608744f3e514a950,
  0x4f6329551774f632954d904f632954a0c4f6329549a94f6329522a34f632939c674f632939c044f632878e124f632860bbd4f632860b5a4f6328607d64f6328607734f63285e0d04f63285e06d4f6328489054f6328488a24f63284851e4f6328484bb4f63284819a4f6328481374f6328480d44f632845a314f6328459ce4f63276f08d4f63276c5a04f6327542e84f632753f014f63275185e4f6327517fb4f631ef22804f631ed9c444f631ed9be14f631ed753e4f631ed74db4f631ebee9f4f631ebee3c4f631dcac694f6126561e14f608da7ba74f5fd88f7284f5fd88d0224f5fd8749e64f5fd79b4f24f5fd782eb64f5fd7807b04f5fd0d36624f5fce149c34f5fce149604f5fce11ed64f5fce11e734f5fcdf9c1e4f5fcdf9bbb4f5fcdf71944f5fcdf71314f5fcdf6fa54f5fcd056014f5500503c64f54a0f22c74f52fd852314f52fd544fc4f52fd544f34f52fc602bd4f5151398b84f5150456824f51502d0464f5146bc0664f5146bc0034f50f1db7b94f50f1c31864f50f0e75834f50f0e60744f50f0cef504f50f0cef474f50e8521a64f50e7606764f50e75df674f50e75df044f50e7459344f50e7458d14f50e6516f54f4e005ae5e4f4d382dc924f4d373c1624f4d3739a5c4f4d3739a534f4d37214204f4d362d1e14f4d2db04374f4d2d97daa4f4d2d97da14f4d2ca62714f4d2ca3b6b4f4d2ca3b624f4cce5234a4f4cce523414f4ccd5e10b4f4ccd45acf4f4913b41f94f49091e3084f45ce765a04f45bb68f544f45bb32c3c4f42742a8bf4f42742a85c4f4274122294f4274122204f427411e424f42740fb1a4f42740f7334f4273f70f74f4273f49e84f427302f1b4f426aa0e624f426aa0a7b4f426a88baa4f426a887c34f426a883dc4f426a6d69a4f426a6af8b4f4269acc234f4269ac83c4f4269949ce4f4269945e74f4269942004f4269919654f42600af714f4214ceae84f4214cc7c0,
  0x4f63923e82d4f63923e7ca4f63923c4ab4f63923c11e4f63923c0c44f63923bd404f63923bcdd4f639239dff4f639239a214f639239a184f6392399be4f6392396314f639223e0c4f639223aeb4f639223a884f639223a254f6392216fd4f6392213dc4f6392213824f63922131f4f6392213164f639208d464f639208ce34f6391605244f6391482cf4f63914826c4f639147ef14f639147ee84f639147e854f639147b0a4f6391457e24f63914577f4f6391453fb4f6391453984f6391300174f63912fc304f63912f8ac4f63912f8494f63912f4ce4f63912d58d4f63912d52a4f63912d1af4f63912d1a64f63912d1434f63912cd5c4f639114b074f63905679f4f639053cb24f63903ba5d4f63903b6764f639038f704f638a800614f6388cdc344f6388cb0e44f6388b55954f6388b55324f6388b2e2c4f6388b2aa84f6388b2a454f6388b03a24f63889a7f04f63889a78d4f638897d034f6387efd124f6387d95b44f6387d6f084f6387d6ea54f6387c13b94f6387c13564f6387c0fdb4f6387c0f784f6387c0f154f6387bec504f6387bebed4f6387be8cc4f6387be8724f6387be8694f6387be80f4f6387be8064f6387bc1c64f6387bc1634f6387a69984f6387a66144f6387a65ba4f6387a65b14f6387a62364f6387a61d34f6387a3f0e4f6387a3eab4f6387a3b304f6387a3b274f6387a3acd4f6387a3ac44f6387a399b4f63878df7e4f63878b86f4f63878b4914f6386ccd424f6386ca6964f6386ca6334f6386b23de4f6386b20004f6386b1ff74f6386b1e6b4f6386b07014f6386af9544f6386af8f14f6386af7654f6386972b54f6381674c44f6381670e64f637e37d434f637e37ce04f637e1cf9e4f637e1cf3b4f637d43b044f637d28d5f4f6332de40f4f6332de0284f6332db9224f6332c366a4f6332c32834f6331d1b9d4f6331d17b64f6331cf0b04f63296d42f4f63296d0484f63296a942,
  0x4f67aa3785a4f67aa378514f67aa3514b4f67aa1f5fc4f67a95e7a74f67a943a654f67a0c93044f67a0b0cc84f67a0ae5c24f679fd51284f679fba3e64f6755725204f6755721394f67555777b4f6755573f74f6755573944f674c015404f674c011594f674be8eaa4f674be8ea14f674be8ac34f674be8aba4f674be86dc4f674be679b4f674be63b44f674be60304f674be5fcd4f674bd080b4f674bd04244f674bce0fc4f674bcdd784f674bcdd1e4f674bcdd154f674bb56e24f674af4cce4f674af4c6b4f674af48e74f674af48844f674adc62f4f674adc2484f674ad9f294f674ad9b424f674ad975b4f674ac15064f674a0319e4f6749e845c4f6749e80754f6749e596f4f674277ae34f674261bad4f674261b4a4f67425f82b4f67425f4444f67425cd3e4f67424718c4f674246e084f674246da54f67424469f4f67422c0634f6741838a44f67416b64f4f67416b5ec4f67416b2714f67416b2684f67416b20e4f67416b2054f674168b624f674168aff4f674152fb94f674152fb04f674152c2c4f674152bd24f674152bc94f6741508aa4f6741504cc4f6741504c34f67413a5964f674137e874f6740797414f6740770324f67405eddd4f67405e9ff4f67405e9f64f67405c2f04f6737e180b4f6737c993a4f6736d575e4f6736d4f994f66ec8aa274f66ec6fc824f66eb7e1b54f66e31720f4f66e3013a84f66e2e66034f66e20d1724f66e1f4eba4f66e1f4b364f66e1f4ad34f66e1f23cd4f66e1d9d914f66e1009004f66d86b83b4f6450ddd4e4f6447546cf4f63fb08a944f63f19a6044f63f19a21d4f63f1977304f63f17f4154f63f0a5f844f63f08c0524f63f08b2424f63f08b0b64f63f08ae5b4f63f072c064f63e71c9684f63e71c9054f63e701c264f63e701bc34f639baad7c4f639baa9954f63943a3a04f639254b414f6392547634f63925475a4f63925437c4f6392520544f639251c6d,
  0x508d2e52fae508d2d5ed6f5089de817325089759a7ee5089759a020508974a65af508974a5de150896b0412f508831eb1405085baf96345085b9ecdc25085b0637435085510564d5021b54b22c50070b540c24ff4a1d84924ff4a1520594faa893e5fd4f945f431be4f90af202254f90a5af2454f90a5aee5e4f90a596ba64f90a5968224f90a5967bf4f90a57e56a4f90a4a29d34f90a4a25ec4f909b193544f903c96df54f903bbb25e4f8cf5738264f8cec04faf4f8cec024c24f8cebea1a74f8ceaf5fd44f8ceaf5bed4f8ceadd9984f8ce18775d4f8ce1876fa4f8ce1876974f8ce16c9b84f8ce16c9554f8c8ca47b34f8c8c8c1144f8c8c73ad84f8c831d83a4f8c831b1344f8c8302a954f8c820e8c24f8c820e85f4f8c81f62234f88d2fa4ba4f88d2f7db44f88d2df7784f88c87cc684f88c87cc054f88c861f264f88c861ec34f726d61f614f6bcc9b0144f6b6e92b644f6b6e9277d4f6b6e7a4ce4f6b6e7a4c54f6b6e7a0e74f6b6e61e894f6b650b80d4f6b64f316e4f6b64f0e4f4f6b64f0a684f6b64d842c4f6b64d5d1d4f6b63ff3794f6b63e42504f6b05954b94f6b057a7144f6b0488c474f6afb17c044f6afaff5c84f695a3e0b24f695a3b5c54f67b4e88744f67b4d05bc4f67b4d05b34f67b4d01d54f67b4cdead4f67b4cdacf4f67b4cdac64f67b4cd6e84f67b4b58714f67b4b54934f67b4b548a4f67b3dc3e04f67b3c169e4f67b3c12b74f67ab5f1f54f67ab5ee0e4f67ab46f3d4f67ab46b564f67ab468354f67ab467d24f67ab4676f4f67ab444b34f67ab444504f67ab440cc4f67ab440694f67ab2e57d4f67ab2e51a4f67ab2be144f67ab2ba904f67ab2ba2d4f67ab2931e4f67ab137d84f67aa6b0194f67aa52d614f67aa529834f67aa5297a4f67aa5259c4f67aa502d74f67aa502744f67aa4fef04f67aa4fe8d4f67aa3a33e4f67aa39f604f67aa3801f4f67aa37c414f67aa37c38,
  0x50aeb65841650aeb6583b350aeb655d1050aeb63da5850aeb63d67150aeb5dcd8950aeb57f30050aeb57ef2250aeb57d3c850aeb57c87650aeb57c81350aeb56688350aeb5645be50aeb56455b50aeb5641e050aeb5641d750aeb56417d50aeb56417450aeb561d2350aeb561b3450aeb561ad150aeb56194550aeb56193c50aeb54bf2850aeb54bb4150aeb549a6b50aeb54987c50aeb54981950aeb54968d50aeb54968450aeb54949e50aeb54949550aeb54943b50aeb54943250aeb5492af50aeb5492a650aeb4e069c50aeb47037f50aeb4701f350aeb46ffa150aeb46fe1550aeb46d8f550aeb46d89250aeb46d70650aeb457f3b50aeb457b5d50aeb457b5450aeb45777650aeb45563d50aeb4554b150aeb45544e50aeb45525f50aeb45525650aeb4550d350aeb4550ca50aeb45507050aeb45506750aeaf77ef050aeaf1779450aeae8409850aeac7bda250aeac63aea50aeac6370350aeabdabc450aeabdab6150aeabd82c650aeabc290c50aeabc28a950aeabc252550aeabc24c250aeabc239950aeabc000e50aeabbfe1f50aeabbfdbc50aeabbfc3050aeabbfc2750aeaba778050aeab46e9850aeaae940f50aeaae903150aeaae6b7450aeaae698550aeaae692250aeaae679650aeaae408750aeaad0a5850aeaace8bc50aeaace6cd50aeaace4de50aeaace4d550aeaace2ef50aeaace2e650aeaace0f750aeaacbe3250aeaacbdcf50aeaacbc4350aeaacbbe050aeaacba5450aeaacba4b50aeaacb9f150aeaacb9e850aeaab3b7a50aeaab379c50aeaab379350aeaab35a450aeaab33b550aeaa62fd650aea9da48e50adecec13750aafac60f250aaf121b4250aaf03020150aa91de9e050aa91c3a4350aa3cfe51a50a02d01edc509c746445e509c7462f46509c744a8b0509c1504e505099fde9ba25097f164848508d982e8ff508d982e131508d973a6c0508d9739ef2508d8d98a0e508d8d98240,
  0x50b2c4ccfc050b2c3f3b2650b2c3d8d8150b2c3d64e650b2c3be60c50b2c3be22e50b279a6ac750b2798e43150b2798bd8550b2797655750b279736ef50b2789d12050b2789a1f250b27897b4650b2788231850b2787f4b050b2778b27150b2701fb5750b27004db250b26fea07050b26fd48a550b26f1328250b26f10bd650b26f10b7350b26ef854050b26ef84dd50b26ef5e9450b26ef5e3150b26ef397450b26ef372250b26ef359650b26ee066650b26eddfba50b26e0430150b26e01e4450b26e01c5550b26e01bf250b26e01a6650b26dff35750b26589c6650b2656eec150b2655417f50b2647ace550b2647ac8250b264783e750b2645ff4050b263f71aa50b2062984850b1bab7c5c50b1b12e5dd50b1a7a4fc150b1a69874f50af7e9b38c50af75128cb50af7407d3650af740549b50af28ae7e950af28ae40250af1f3fb3150af1f2787950af1f2749250af1f2516a50af1f24d8350af1e63f8850af1e4bb4450af1e4b8f250af1e4b76650af1e4b75d50af1e4924650af1e4905750af1e30bb050af1e307c950af1d3c7e550af15b64b250af159e1fa50af159de7650af159de1350af159dcea50af14db33250af14d884550af14c24c550af14c22d650af14c227350af14c20e750af14bf9d850af14aa01e50af14a9c4050af14a9c3750af14a759450af14a753150af14a739c50af14a71ad50af14a714a50af14a6fbe50af148eef550af143e3b450af13ce09750af13b816a50af13b5c5350af13b586c50af13b335550af13b316650af0c14a5250af0bc180250af0b230ae50af0b2087650af0b2062450af0b205c150af0b1dd2650af0b0587f50af0a2c5d450af0a2c3e550af0a29b4a50af0a29ae750aedec67e250aebffa0c850aebfe1a3250aebfdf38650aebfc6cf050aebeed7f350aebeeb14750aebed2d0350aebed2ab150aebed292550aebdde6e650aeb670a5250aeb6587fd50aeb65879a,
  0x50b32daf72850b32cbdc5b50b2e275f2a50b2e275b4350b2e25b1e850b2e25ae0150b2e181ceb50b2e166fa950b2e166bc250b2d904b6350b2d90477c50b2d8ec90e50b2d8ec8ab50b2d8ec53050b2d8ec52750b2d8ec4cd50b2d8ec4c450b2d8ec14950b2d8ec0e650b2d8e9e2150b2d8e9a3a50b2d8d427850b2d8d3e9150b2d8d1b6950b2d8d17e550b2d8d178250b2d8cf07350b2d81092450b2d7f86cf50b2d7f866c50b2d7f82f150b2d7f82e850b2d7f828e50b2d7f828550b2d7f7f0a50b2d7f7ea750b2d7f5be250b2d7f585e50b2d7f57fb50b2d7e003950b2d7dfc5250b2d7ddb7c50b2d7dd98d50b2d7dd92a50b2d7dd79e50b2d7dd79550b2d7dd5af50b2d7dd5a650b2d7dd54c50b2d7dd54350b2d7dd3c050b2d7dd3b750b2d7dd1c850b2d7db21b50b2d7db08f50b2d7dae3450b2d7dacb150b2d7daca850b2d70449050b2d7040b250b2d701a0650b2d7019a350b2d6e974e50b2d6e937050b2d6e936750b2d6e6c6150b2d20951450b2cf62eb150b2cf62aca50b2cf4abf950b2cf4a81250b2cf4586850b2cf2fad050b2ce7138150b2ce7137850b2ce70f9a50b2ce6ec7250b2ce6e8ee50b2ce6e88b50b2ce6c3d750b2ce6bff050b2ce58ce250b2ce56a1d50b2ce569ba50b2ce5663f50b2ce5663650b2ce565dc50b2ce565d350b2ce5625850b2ce561f550b2ce5411f50b2ce53f3050b2ce53ecd50b2ce53d4150b2ce53d3850b2ce53b4950b2ce53ae650b2ce5395a50b2ce51a1050b2ce5182150b2ce5168c50b2ce5163250b2ce5162950b2ce5143a50b2ce512ae50b2ce5124b50b2ce3bc7850b2ce3b89150b2ce393d450b2ce3918250b2ce38ff650b2cd7d14250b2cd7aa9650b2cd7aa3350b2cd627de50b2cd6240050b2cd623f750b2cd5ff4350b2cd5fd5450b2cd5fcf150b2cd5fb6550b2cd5fb5c50b2cd5d5e250b2cd5d45650b2cd4519e50b2cd44dc050b2cd44db750b2c882d69,
  0x50c1b42a9f750c1b414a7050c1b41236150c1ab7cf2150c1ab6488b50c1aaa3a8750c1aa8b3f150c1aa88d4550c1aa88ce250c15f31b2050c15e3d8e150c155c0b4050c155c0b3750c155a84aa50c155a84a150c154cf01050c154cc90150c154b697150c154b42ce50c154b42c550c154b426b50c154b426250c14c3c2d650c14c374c150c14c1ee2b50c14c1ee2250c14b4599150c14b4328250c14b2d2fb50c14b2d2f250c14b2ac4f50c14b2ac4650c14b2abec50c14b2abe350c14b125b050c08e87d2d50bf3ec063750be04fe33750bb860551650baab7057d50b6fb80a1f50b6fb8064150b6fb7df3250b6fb658f650b6fa89cf350b6fa71a9e50b6fa716b750b6fa6f38f50b6fa6efa850b6f1f6fc250b6f1f6bdb50b6f1d978a50b6f102d8350b6f102c5150b6f10299c50b6f0ea74750b6f0ea36950b6f0e804150b6f0e7c5a50b6f0e593250b6f0e554b50b6e7610d150b6e75c12750b69c3846650b69c2254250b692b117b50b69298f2650b69298ec350b69298ae550b6928089050b6927e18150b6927ba7250b691a4f3950b691a4ce750b691a4c8450b691a4b5b50b691a48a650b6918c65150b69189fa550b69189f4250b6918783350b69095d6650b688f4a3c50b6881b28a50b68802fd250b6880054850b688004e550b687fe02850b687fde3950b687e829050b687e5b8150b6870edf650b62996d2d50b628bd95950b4e3e6e8c50b396995ac50b341d402050b341d3c4250b341d153350b341b92de50b341b8ef750b341b67e850b340dd2f450b340c509f50b340c4cc150b340c4cb850b340c25b250b3384a5c350b3384a1dc50b3384794150b3382cfdd50b3382cbff50b3375638450b3375600050b33755f9d50b3373dd4850b3373d96a50b3373b64250b3373b4ad50b3373b25b50b33738f3350b33738b4c50b337389c050b336621a850b3364746650b32db46d250b32db1e3750b32daf78b,
  0x50d4554d29150d4548c49650d454741de50d45473e0050d45473df750d45473c6b50d4547175450d454716f150d4547156550d4547136d50d4547130a50d454590b550d44f9457a50d44f28ee650d44eb87e250d44aea9d350d44aea78150d44ae7ee650d44acfa3f50d400a020f50d4009fe2850d4009d72250d3ffabfd050d3ffabbe950d3ffa94e350d3ff9128e50d3ff90eb050d3ff90ea750d3fe9cc7150d3f8e414950d3f63b3e050d3f63ac1250d3f6229bd50d3f62295a50d3f6225d650d3f62257350d3f61fed050d3f61fe6d50d3f60a70550d3f60a6a250d3f60a31e50d3f60a2bb50d3f609f3750d3f609ed450d3f607c1850d3f607bb550d3f60783150d3f6077ce50d3f60769c50d3f5ef1f550d3f5ef19250d3f52e77e50d3f52e3a050d3f52e39750d3f52bc9150d3f5164c650d3f5160e850d3f5160df50d3f515d0150d3f515cf850d3f515b6c50d3f513a3c50d3f5139d950d3f51384d50d3f51365e50d3f51365550d3f5135fb50d3f5135f250d3f51346650d3f4fafb650d3f41f41f50d3f03647b50d3efe361250d3efcb35a50d3efcaf7350d3efcade750d3ef5d1d950d3ef5ab2d50d3ef5aaca50d3ef5a6ec50d3ef4248e50d3ec7e02650d3eba4d8450d3eba4d2150d3eba248650d3eb8ca6950d3eb8c8d450d3eb8c6e550d3eb8c68250d3eb8c4f650d3eb8a1ce50d3eb89fdf50d3eb89f7c50d3eb89e4a50d3eb89df050d3eb89de750d3eb71b9250d3eb7194050d3eb20fee50d3eab0b4550d3ea9aff650d3ea9ac1850d3ea984a650d3ea95da050c986ca98650c5d6a760650c5ce121c650c5cd1df8750c5783d74650c56ecd8fa50c56ecc76650c56ecb1eb50c56eb40c750c56eb2b5550c56dd853050c56dbfef450c56dbfe9150c5644eeb150c5643687550c5643681250c1bea825250c1be8fbbc50c1bd9b9e050c1b53997850c1b5212e250c1b51ebd350c1b508c4c50c1b50653d,
  0x50d7afb41cd50d7afb41c450d7af9bb9150d7af48d8250d7af489a450d7aedad9650d7aedad3350d7aec2ade50d7aec2a7b50d7aec270050d7aec26f750d7aec269450d7aec024350d7aec005450d7aebfff150d7aebff8e50d7aebfe6550d7aebfe5c50d7aea79b550d7aea795250d7ae54b4c50d7ae3c4ad50d7adce4c150d7adcbc2650d7a9e325850d7a9e2e7a50d7a9e2e7150d7a97797250d7a6b375350d7a6b356450d7a69b2ac50d7a64595650d7a6458f350d7a62d69e50d7a62d63b50d7a62d50950d7a62d2b750d7a62d25450d7a62d12b50d7a62abb150d7a62ab4e50d7a61257550d7a61251250d7a5bf70c50d7a5bf32e50d7a5bf32550d7a5a745450d7a5a707650d7a5a706d50d7a5a6c8f50d7a58e9d750d7a55420450d7a553e2650d7a553dc350d7a55171750d7a5516b450d7a54ee7c50d7a53b78750d7a53b72450d7a53945f50d7a5393fc50d7a5390db50d7a53908150d7a53907850d7a53901e50d7a53901550d7a53778b50d7a536bc450d7a5369d550d7a53697250d7a53690f50d7a5367e650d7a5367dd50d7a520dc950d7a5209e250d7a51e71d50d7a51e6ba50d7a51e33f50d7a51e33650d7a51e2dc50d7a51e2d350d7a505ca050d7a4cb4cd50d7a4cb2de50d7a4cb0ef50d7a4b321550d7a4b2e3750d7a4b2e2e50d7a4b2a5050d7a444e4250d7a42a10050d746e802550d746cd28050d746b72e750d5acd07a150d58f27c1e50d58f27bbb50d58ebc90e50d58e362dd50d58e339df50d5897199150d5897192e50d589596d950d58956bec50d4be67d2150d4be4ccbe50d45ffb82150d45f0a0cf50d45f09cf150d45f09ce850d45f075e250d45ef1a3950d45ef165250d45eef38d50d45eeefaf50d45eeefa650d45eeef4c50d45eeebbf50d45dfad7050d45841e6150d4558067250d4557ddd750d455683ba50d4556803650d45567fd350d4556593050d455658cd50d4554d2f4,
  0x50d8094115f50d80940f7050d80940d8150d80940b9250d808e023e50d808d587950d808d549b50d808651e150d8086517e50d8084cb4250d805a39f250d8058b73a50d8058b60850d8058b3b650d8058b35350d8058b22a50d80588cb050d80588c4d50d805730fe50d8057061150d8054e6d550d80535c4f50d8051d99750d8051d5b950d8051d5b050d8051d42450d8050516c50d80504d8e50d804b1ec250d804af81650d804af7b350d804acf7b50d8049982350d8049755e50d804974fb50d8049718050d8049717750d8049711d50d8049711450d8049588150d80494cc350d80494ad450d80494a7150d80494a0e50d804948e550d804948dc50d8047f2a650d8047eec850d8047eebf50d8047eae150d8047c7b950d8047c62450d8047c43550d8047c3db50d8047c3d250d8047c24650d8046417d50d80463d9f50d8045a87d50d80441a1050d8042975850d804295cc50d804293d450d8042937a50d8042937150d804291ee50d804291e550d8041131450d8041111c50d80410f3650d80410f2d50d80410d3e50d80410b4f50d803bdce650d803bb5d750d803a564750d803a331f50d803a2f9b50d803a2f4150d803a2f3850d803a089550d803a083250d803881f650d7e2b816050d7ba4cc0e50d7ba4c82750d7ba4a4ff50d7ba4a12150d7ba4a11850d7ba31e6950d7ba31a8250d7b9589cf50d7b9585e850d7b955ee250d7b93dc8d50d7b93dc2a50d7b93d8af50d7b93d8a650d7b93d84350d7b84967050d7b0db84750d7b0c358f50d7b0c31a850d7b0c0aa250d7b0a87ea50d7b0a840350d7afea0f550d7afe9d1750d7afe7ddf50d7afe760850d7afe56d050d7afd167850d7afcf3b350d7afcf35050d7afcefd550d7afcefcc50d7afcef7250d7afcef6950d7afcc8c650d7afcc86350d7afb6d1d50d7afb6cba50d7afb693650d7afb68d350d7afb460e50d7afb45ab50d7afb423050d7afb4227,
  0x50d80ebf0d650d80ebeee750d80ebecf850d80ea73f450d80ea720550d80ea701650d80ea700d50d80ea6e2750d80ea6e1e50d80ea6c3850d80ea6c2f50d80ea6c2650d80ea6a9a50d80ea6a4050d80ea6a3750d80ea685150d80ea684850d80ea66bc50d80ea665950d80e98fb850d80e968a950d80e8e78850d80e8e3a150d80e514c850d80e3b54150d80e3b53850d80e3b15a50d80e3921050d80e3908450d80e38e8c50d80e38e3250d80e38e2950d80e38ca650d80e38c9d50d80e38aae50d80e38a4b50d80e388bf50d80e3753c50d80e3678650d80e3672350d80e3659750d80e3639f50d80e3633c50d80e361b050d80e34e2d50d80e2328950d80e22ea250d80e22e9950d80e22d7050d80e22abb50d80e20fbb50d80e20f5850d80e20dcc50d80e20bdd50d80e20bd450d80e20b7a50d80e20b7150d80e209ee50d80e209e550d80e207ff50d80e207f650d80e207ed50d80e2079c50d80e2079350d80e2078a50d80e2060750d80e205fe50d80e2041850d80e2040f50d80e203b550d80e203ac50d80e2022050d80e1ef0050d80e1ee9d50d80e1e4ce50d80e1e46b50d80e1e34250d80e1e2df50d80e1e14a50d80e1e0f050d80e1e0e750d80e1e08d50d80e1e08450d80e1df6450d80e1df5b50d80e1df0150d80e1def850d80e1dd6350d80e1dd0950d80e1dd0050d80e1dca650d80e1dc9d50d80e1db1150d80e1c78e50d80e1b9e150d80e1b97e50d80e1b7f250d80e1b5fa50d80e1b59750d80e0892550d80e0853e50d80e0815750d80e0621650d80e05e3850d80e05e2f50d80e05aab50d80e05a5150d80e05a4850d80e0566a50d80e0334250d80e02fbe50d80e02f5b50d80ded41550d80dead0650d80dcb08f50d80db2dd750d80db29f950d80db29f050d80db286450d80db261250d80d9a1c550d80d44c5650d80d2c99e50d80d2c5c050d80d2c5b750d80d29f1450d80d29eb150d80d29d25,
  0x50d81880b9450d817c288f50d817c24b150d817c24a850d817c20ca50d817bfda250d817bf9bb50d817aa5d750d817aa1f950d817aa1f050d817a9e1250d817a9e0950d817a9a2b50d817a7b4d50d817a7aea50d817a795e50d817a776f50d817a776650d817a770c50d817a770350d817a757750d817a737f50d817a731c50d817a4c7950d8178f89550d8178f4ae50d8178f0c750d8178c5da50d816b353050d8127772350d811ee86050d811ee7fd50d810a735c50d8108f0a450d810398e350d8102162b50d8102124450d8101eba150d8101eb3e50d81008f8c50d81008c6b50d81008c0850d81008ba550d81008a7c50d8100650250d8100649f50d80fedec650d80fede6350d80fb2f2e50d80f9ac7650d80f9a89850d80f825e050d80f45e7250d80f45a9450d80f456a450d80f4338550d80f2d44f50d80f2d3ec50d80f2d07150d80f2d06850d80f2d00e50d80f2d00550d80f2cc8a50d80f2cc2750d80f2b77250d80f2abb450d80f2a96250d80f2a8ff50d80f2a7d650d80f2a7cd50d80f2a5de50d80f2a57b50d80f2a51850d80f2906350d80f280c750d80f1519750d80f1513450d80f14db950d80f14db050d80f14d5650d80f14d4d50d80f14a2c50d80f149d250d80f149c950d80f1496f50d80f1496650d80f1464e50d80f145eb50d80f1458850d80f130dc50d80f130d350d80f128fc50d80f1270d50d80f126aa50d80f1264750d80f1251e50d80f1251550d80f1232f50d80f1232650d80f122cc50d80f122c350d80f1226950d80f1226050d80f1214050d80f1213750d80f1212e50d80f11f3f50d80f11edc50d80f11e7950d80f11d5050d80f109c450d80f0fa2850d80f0f64150d80efc71a50d80efc39650d80efc33350d80efa06e50d80efa00b50d80ef9cea50d80ef9c9050d80ef9c8750d80ef9c2d50d80ef9c2450d80ee165450d80ee15f150d80ebf6ac50d80ebf2ce50d80ebf2c5,
  0x50d86d7e88950d86d7e6fd50d86d7e50e50d86d7e4ab50d86d7cf9350d86d7c1e650d86d7c18350d86d7bff750d86d7bdff50d86d7bd9c50d86d7bc1050d86d7a88d50d86d63b4750d86d6376950d86d6105a50d86d1070850d8683397850d864e970750d8647b6af50d863f527650d863f521350d863f29db50d863da4d150d863874d350d8638747050d8636f21b50d8630103750d842161fc50d8231957b50d8231920050d8231919450d82316a8550d8222572350d822253a850d8222533c50d82224fc150d82224f5550d8213116950d82130d8250d81ba8b9f50d819c334050d819c2f6250d819c2f5950d819c2b7b50d819c085350d819c046c50d819aacaa50d819aa8c350d819aa4dc50d819a85fe50d819a822050d819a821750d819a81bd50d819a7e3050d8199260b50d8199222450d8198fefc50d8198fb8150d8198fb1e50d8198fb1550d819774e250d8192eea950d818cf4f150d818cf10150d818ced2350d818ced1a50d818ce93c50d818ccde250d818cc61450d818cc22d50d818b6eac50d818b6ace50d818b6ac550d818b6a6b50d818b66f050d818b66e750d818b66de50d818b668450d818b630950d818b630050d818b629d50d818b43bf50d818b3fe150d818b3fd850d818b3f7e50d818b3bfa50d818b3bf150d818b3b9750d818b18d250d818b14eb50d8189e81650d8189e7b350d8189e43850d8189e42f50d8189e3cc50d8189e05150d8189e04850d8189dfe550d8189dc6a50d8189c75250d8189c16a50d8189c0a450d8189bf7b50d8189bd8c50d8189bd8350d8189bd2950d8189bcc650d8189bcbd50d8189bb9d50d8189bb9450d8189b9ae50d8189b9a550d8189b99c50d8189b94b50d8189b94250d8189b8df50d8189b8d650d8189b7b650d8189b7ad50d8189b55b50d8189929650d818991d050d81898eaf50d81898de950d818836ed50d8188368a50d8188330650d818832a3,
  0x50dbc7e53e750dbc7e2d3b50dbc7e2cd850dbc7cd57050dbc7cd1ec50dbc7cd19250dbc7cd18950dbc7cce0e50dbc7ccdab50dbc7cacd550dbc7caae650dbc7caa8350dbc7ca8f750dbc7ca8ee50dbc7ca70850dbc7ca6ff50dbc7ca6a550dbc7ca69c50dbc7c81e850dbc7c7ff950dbc7c7f9650dbc7b282e50dbc7b245050dbc7b244750dbc7b206950dbc7afd4150dbc7af95a50dbc6d8fb650dbbf37d5250dbbe43b1350dbbe291af50dbbe28dd150dbbd4f93750db73f922650db73f6b1750db73de48150db7304fe750db72ea2a550db72ea24250db6a881da50db6a6fba750db6a54e0250db697bd5850db697b96850db697964950db69632d250db6960fb350db6960c2650db6960bc350db694859050db686f0f650db686f09350db685435150db5ff49f850db5ff26d950db5fd9c5350db5fbef1150db5ee5a7750db5ee5a1450db5ecacd250da27fd3c550da24b5bde50da24b57f750d8cdce32c50d8827729350d8819de0250d8818343b50d881830c050d8818305450d8808ee8150d878edc1450d878ed82d50d878a28f650d878149d550d8781478350d8781439c50d87812e8450d87811cf050d8781077e50d8780ffb050d877fbd6050d877fbcfd50d877f9dbc50d877f9a4150d877f99de50d877f99d550d877f96b450d877f965a50d877f95f750d877f95ee50d877f927350d877f6ee850d877f6bc750d877e13a250d877e0fbb50d877de8ac50d8779608450d87707f1150d87707b2a50d8770661250d8770580250d8770567650d8770541b50d876ecddf50d8768981250d8724074b50d86e8b10450d86e72ac850d86e72a6550d86e703c250d86e7035f50d86e7022d50d86e7003e50d86e6ffdb50d86e6ff7850d86e6fe4f50d86e6d74050d86e57d8650d86e57d2350d86e1cfdd50d86e04d2550d86e04b3650d86e0494750d86e0475850d86dec4a050d86d96f2850d86d7e8ec50d86d7e892,
  0x50dc272608c50dc270dc4850dc26349a650dc1da1c1250dbdce0d1f50dbdce093850dbdcc5f7a50dbdcc5bf650dbdcc5b9350dbdcc348450dbdbecae050dbdbd1d9e50dbdbd1d3b50dbdbd19b750dbdbd195450dbd36f95850dbd36f57150dbd3576a050dbd3572c250dbd3572b950dbd356edb50dbd354bb350dbd35482f50dbd3547cc50dbd33f00a50dbd33ec2350dbd33c8fb50dbd33c57750dbd33c51d50dbd33c51450dbd323ee150dbd27b71950dbd2634c450dbd26346150dbd2630e650dbd2630dd50dbd26308350dbd26307a50dbd262cff50dbd262c9c50dbd2609d750dbd26097450dbd2605f050dbd26058d50dbd24ae2e50dbd24adcb50dbd24aa5050dbd24aa4750dbd24a9e450dbd24a66950dbd24871f50dbd2486bc50dbd24839b50dbd24834150dbd24833850dbd2482de50dbd2482d550dbd247f5a50dbd245c3250dbd245bcf50dbd24584b50dbd2457e850dbd23008950dbd22fd0550dbd22fca250dbd22d59350dbd16eea750dbd16ee4450dbd156bef50dbd15681150dbd15680850dbd15642a50dbd15416550dbd15410250dbd153d1b50dbd13bead50dbd13bac650dbc9e5efb50dbc9cdc4350dbc9cd85c50dbc9b598b50dbc9b55a450dbc9b2e9e50dbc99a86250dbc8f43cb50dbc8f1cbc50dbc8dbd2c50dbc8d9a6750dbc8d9a0450dbc8d968950dbc8d968050dbc8d962650dbc8d961d50dbc8d6f7a50dbc8d6f1750dbc8c17af50dbc8c174c50dbc8c13d150dbc8c13c850dbc8c136e50dbc8c136550dbc8c0fea50dbc8c0f8750dbc8becc250dbc8bec5f50dbc8be93e50dbc8be8db50dbc8be87850dbc8bc80550dbc8bc5b350dbc8bc42750dbc8bc41e50dbc8bc22f50dbc8bc1cc50dbc8bc04050dbc8a911950dbc8a8d3250dbc8a6a0a50dbc8a668650dbc8a662c50dbc8a662350dbc8a3f7750dbc88dff050dbc85305850dbc83ada050dbc7e7b5950dbc7e582850dbc7e544a,
  0x50dc3c3e9d450dc3c3c6ac50dc3c3c2ce50dc3c3c2c550dc3c3bee750dc3c3bb0050dc3c2407050dc3c23c9250dc3c23c8950dc3c2157a50dc3b4abdf50dc3b4ab7c50dc3b4846d50dc3b4808f50dc3b4808650dc3b47ca850dc3b2fe9d50dc3b2fe3a50dc3b2fe3150dc3b2fab650dc3b2fa5350dc3b2fa4a50dc3b2d34450dc3b177fe50dc3b1741750dc3b14d0850dc3a3bc5e50dc3a3b87750dc32cd9f450dc32cd60d50dc32b573c50dc32b535550dc32b4f6e50dc32b2cb250dc32b2c4f50dc32b28cb50dc32b286850dc32b24e450dc32b248150dc329cd7c50dc329a61350dc329a22c50dc3297d6f50dc3297b1d50dc329799150dc31d9ba550dc31d749650dc31c156050dc31c118250dc31c117950dc31c111f50dc31c0d9b50dc31c0d9250dc31c0d3850dc31c09b450dc31bea7350dc31bea1050dc31be68c50dc31be62950dc31be30850dc31be2a550dc31a8ada50dc31a86fc50dc31a681e50dc31a67bb50dc31a662f50dc31a644050dc31a643750dc31a63dd50dc31a63d450dc31a605950dc31a605050dc31a5ff650dc31a5fed50dc31a5c7250dc31a3cc550dc31a394a50dc31a38e750dc31a38de50dc31a375250dc31a356350dc31a337450dc318e17f50dc318dda150dc318dd9850dc318d9ba50dc318b68950dc318b2ab50dc30ccf4350dc30ccb5c50dc30ca83450dc30ca4b050dc30ca44d50dc30b491050dc30b48fe50dc30b452950dc30b452050dc30b25df50dc30b220150dc30b21f850dc30b1e1a50dc30b1e1150dc30afaf250dc30af70b50dc2bed0e750dc2837b0350dc283771c50dc281f46450dc281cdc150dc281cd5e50dc281c9da50dc281c97750dc281a51d50dc281a2cb50dc281a13f50dc2804b0050dc280472250dc274354050dc272b29150dc272b28850dc272aeaa50dc2728dd450dc2728b8250dc27289f650dc27289ed50dc272879b50dc272647350dc27262e7,
  0x50fd4edebec50fd4edeb9250fd4edeb8950fd4ede9fd50fd4ede80e50fd4ede7ab50fd4edc4e650fd4edc48350fd4edc2f750fd4edc0ff50fd4edc09c50fd4ec422e50fd4ec3e4750fd4993c7850fd499156950fd499118b50fd4925c8350fd49235d750fd492357450fd490b31f50fd45db9af50fd455557650fd455551350fd4552cdb50fd453aa2350fd453a7d150fd44e77d350fd44e777050fd44cf51b50fd44cf13d50fd446133750fcf08d36850fcf08ac6250fcf074d2c50fcf074cc950fcf0729aa50fcf0725c350fcf059f8750fcef7e3f050fce9c58bf50fce67d72450fce66546c50fce60fb1650fce60fab350fce5f747750fce5f741450fce5f4d7150fce5f4d0e50fce5f4bdc50fce5dc6d250fce5894e550fce57122d50f99fad34250f995321f650f935d40f750f935d19f150f93018ae250f92c481e650f92b568a550eed21e82c50eec76dbf950eaaf70f4b50e6ff6665150e6f5dcfd250e6f5c493c50e6f4eb4a250e6f4e8d9350e6f4d076050e6f4d06fd50e6f3dc52150e6eb470e150e6957266150e68be8feb50e68be8fe250e3a60e36c50e0540981350dff600f7c50dff600b9550dff5e8cc450dff5e88e650dff5e84ff50dff5d068850dff5cdf7950dff50cd3d50dff4f4a8550dff4f46a750dff4dc4ac50dff4dc44950dff4c3e1650dfec5f26750dfec5ee8050dfec46c2b50dfec4451c50dfeb6b02850dfeb52dd350dfeb52a4f50dfeb529ec50dfeb506c450dfeb5034050dfeb502dd50dfeb3a79750dfeb3a3b950dfeb3808850dfeb37caa50dfea5ebf750dfea5e81050dfe1c937650dfe0d519a50dfe0d2a8b50df96a2e1a50df96724cc50df8ce8f1350df8bf4d3750df8bf4cd450df8bdc6a150df8bd9f9250df835f7ce50df828601c50df826b2da50df826b27750df8268bcb50df825302250df817709b50df815c35950dde1a9dc450dc3c5707350dc3c3edbb50dc3c3edb2,
  0x510167e92a0510167e6f78510167e6b91510167cbe4f51016309ff051016309c125101629c05e5101629bc80510162159d351015e600085101141339051011412fb251011412fa951011412bc2510113fa9135101131ed735101131e98c51011306b1e51011306abb5101130674051011306737510113066d4510112ee47f510112ee09851011214fee51011214c075101121250151010c595f251010a8993351010a739fd51010a7399a51010a7129451010a58c5851010a58bf5510109b049951010997dfa51010997a1c51010995757510109956f4510109953705101099530d5101097f7be5101097f75b5101097f3e05101097f37d5101097d49f5101097d43c5101097d0c15101097d0b85101097d05e5101097d0555101097ccd15101097cc6e51010964e0051010964d9d51010964a7c51010964a2251010964a19510109649b65101094c3e65101088b5915101088b1aa510108890d451010888ee551010888e8251010888cf651010888ced51010888a9b51010870c2d51010870846510102cff735101000e7845100fff61485100fff60e55100fff3a425100fff39df5100ffdb3a35100ff1a5a85100ff1a5455100ff01f095100feff8665100feff8035100fee75ae5100fee71d05100fee71c75100ab465765100aa1efc25100a0b06e85100a0980495100a0959435100a07d3075100a07d2a451009f890d150fe89929b050fe899294d50fe88860db50fe83dc72350fe83c197e50fdb8b7a5050fdae3cc8850fdae3cafc50fd64082c850fd6407ee150fd62fba5650fd5a665b350fd5974a7a50fd597237450fd5971f8d50fd595c06050fd595a11f50fd5959d4150fd5959d3850fd595995150fd58685ef50fd586820850fd5865b0250fd53860e750fd52acbf350fd4feb40450fd4fd2e2b50fd4fd2dc850fd4fd2d6550fd4fd06c250fd4fd065f50fd4fd052d50fd4fb808650fd4fb802350fd4ef7228,
  0x52275f4bd4252275f49633522756cf1fc522756b9011522756b6776522755c55a0522755c4dd2522755c2ab3522755bfe28522755a79815226f664dfe5226f570bbf5226389cddc5223a69358252233cd297352233cb83ff52233cb7c3152233bc386652233330cc15223323a1e7522331f1bae51a90f04ab551a4ed64be351a4ed647fc51a48d98b525192788f7775190d4f19a3519075938ad5190757b20e518decb3c9c513c99c26d1510d0945e495108e5a2a3c5105368ea245105368ea1b5105359a8485105359a7e5510535821a951052d1da4451052d1d65d51052d1d27651052d053a551052d04fbe51052c2986851052c2980551052c2948151052c2941e51052c111d251052c111c951052c1116f51052c1116651052c10deb51052c10de251052c10d7f51052c0e6dc51052c0e67951052bf8b3351052bf8b2a51052bf874c51052bf603d51052b1cff651052287b5351052287af05105228776c510522877095105228505d5105226f4b451052193977510521935905104d7309885104cdbf5c15104cda73095104ccb30d35104cc9aa975104c44e57e5104c41dc275104c4055f45104c341d0c5104c329a545104c3296d05104c32966d5104c3114185104c3113b55104c23549a51045b3651551045a29ca35103226ac4451017ce202551017bee1cd51017bedde6510173737ae510173589a6510173585bf5101727f12e5101727ce695101727ca8251017266b5551017266af251017266a8f51017264b4e51017264a25510172647d3510172647705101726476751017264446510172643ec5101726438051017261d4051017261c7a510172619595101724c1345101724bd4d5101724963e510171705f75101717021051016cab4dd510168f5e96510168dd8bd510168dd85a510168dd7f7510168db154510168db0f1510168dadd0510168dad6d510168dad0a510168c2b18510168c2ab5510167e967e,
  0x524d09e5a92524d08f1853524d00729e5524d005c413524d005c02c524d00110f5524cff681d4524cff67ded524cff6629c524cff4d0ab524cff04883524cf5dcaf4524cf4ed088524caa87d7a524caa87993524caa85284524ca993b3b524ca993754524ca0fe6fb524ca0fe380524ca0fe31d524ca0fe314524ca024a9c524ca0223f0524ca00a4bc524ca00a141524ca00a0de524ca00a0d5524ca009d5a524ca0079cf524ca0075e8524c9fef393524c9f15f02524c9f15b1b524c9774d01524c9774c9e524c975c662524c96831d1524c9682dea524c9680ac2524c9680a5f524c968073e524c96806db524c9680678524c967de40524c966886d524c966880a524c9668486524c9668423524c9615236524c9614e58524c95a7628524c95a5564524c958ef92524c958ef89524c958ebab524c958c8e6524c958c883524c958c6f7524c958c4ff524c958c49c524c957462e524c9574247524c9571b41524c957175a524c8cf9b52524c8cdee10524c8c1bee5524c8c05913524c8c03078524c8beabd1524c8b97b70524c8b11737524c41b8917524c41a0281524c40c46d8524c40ac042524c3fb7e03524c3816c02524c373d768524c3722a26524c37229c3524c3720128524c3630e93524c362e7e7524c362e784524c3613a42524c2d80d11524c2cc068a524c2ca7877524c2ca7814524c2c8cad2524c2c21690524c2c212b2524c2b988f6524bce3b698524b795b1d25248ddc81d952487e6a4c152487e6a0da52487d7603052487d75fcd52487c81df152487c81c65524873ec888524872fae81524872f85e65239f04ebaf5235dc22a615235d38d6215235d29baf15235d2993e25232eb950e252328d438c1522eca0fc3a522be13de20522b81e0108522b81dfd2a522b7871450522b0f6f4b2522b0e7b273522ab105145522ab02bd71522ab00e9205227603ff815227603d87252275f66a8452275f4c510,
  0x527176d492e527176d45475271720fa0c527171a1c69527171a1a7a52716d4aed152716c56c92526f5647f3e526e271bb41526dbd401f0526db7872e1525f36f7de0525f35edc1a525f35eb50b525f35d0766525be6355e0525be61a89e525be61a83b525b1ce0e60525b13577e1525b1265cb152547d3ee8752547d3c77852547c4ac4852547c48539525473b542a525473b2d1b5254739d10f525472c11eb525472beadc525472a6887525472a64a9525471ccfac525471ca900525471b226a52540acdfd6525409d9e5d5253ab6fed752534c126635250c3aaac45250c39286f5250c3924915250c3924885250c38fd795250c2b68855250c29e6305250c29e2525250c29e2495250c29bb435250c1aa0135250ba08e125250ba08a2b5250ba0631c5250b916efb5250b914bd35250b9147ec5250b9124c45250b9120dd5250b8fc97e5250b8fc5975250b8f9e885250b8f9aaa5250b822cbc5250b8209945250b8206105250b8205ad5250b80873f5250b8083585250b805c525250b80586b5250af8dc635250af88cb95250af732ff5250af72f215250ae7f0c05250ae7ece25250ae7c5d35250643439252506431c83525063401535250633da445250624bf1452505ac2fcb52505aaad7652505aaad13525059d1879525059d149b525059ced8c525059b6b37525059b6ad4525059b404a525059b3fe75250599bd92525058c4fa4525058c28f8525058c2895525058c251a525058bfe0b525058a7b53525053e55925250510906152505047e1c5250502f7865250502d0da5250502d0775250502abba5250502aa2e5250502a9cb52505014e225250501277652504f3b98852504f3b5aa52504f3b54752504f38efe52504f38e9b52504f38e3852504f367ef52504f3678c52504f20be352504f1e53752504f1e15952504f1e0f652504f05ea152504e2ca07524ff0e7a61524ff0cf7a9524ff0cf3cb524fe745d4c,
  0x52759a7244052759a5cc7e52759a5c89752759a5a12552759998f4c52759980cf752759980c94527599809105275997e20a52759968a3f5275996865852759965f5252759965b6b527591dfa93527591c73f452759103b0c527590eb8b7527590eb854527590eb4d0527590eb46d527590e8bd2527590d35ff527590d359c527590d3221527590d3218527590d31b552759011fdc527590100a45275900f9305275900f8cd52758ff9d7e52758ff99a052758ff993d52758ff767852758ff761552758ff72f452758ff729a52758ff729152758ff722e52758ff4bee52758ff4b8b52758ff4b2852758ff499c52758fdf3c052758fdefe252758fdefd952758fdebfb52758fdc93652758fdc8d352758fdc54f52758fdc4ec52758fc429752758f0576a52758f030be52758f0305b52758eeaa1f52758ee831952758aac6fb52758aac31d52758749ba252758686a25527586702c75275866dc1b5275866dbb8527586559635275857c0eb52758579a3f527585799dc52753c3e3eb52753b16e37527531d91d5527531a855d527531a623e527531a5e605275318dba85275318d7b85275281c7e152752804529527527ebaa352752712609527526f7864527525eb0555273100cf7052730b3017d52724025e685271e1d4db25271e0e0b735271e0e078c5271e0c891e5271e0c85405271e0c85375271e0c81505271dfd43015271da1b3f25271d832f6b5271d73eec15271d73ee5e5271d7268225271d64d3915271d64cfaa5271d64ac825271d64aaf65271d64a8fe5271d64a89b5271d632a2d5271d6329ca5271d6326465271d6325e35271d63225f5271d6321fc5271d185bcb5271d16db0b5271d16d7245271d091d735271ccc3d125271ccc14775271ccc10905271cca8fd05271cc55b885271cbb4d915271cbb49aa5271816a81f5271816a438527177e0dc252717707928527176ef289527176ecbe6527176ecb83,
  0x5279b3978365279b37f9c85279b37f9655279b37f5ea5279b37f5e15279b37f57e5279b37f2035279b37cedb5279b37ce785279b37caf45279b3673325279b3673295279b366f4b5279b36483c5279b2a39de5279b28b7895279b28b3ab5279b28b3a25279b28afc45279b288c9c5279b2889185279b2888b55279b270a475279b2706605279a9f5f6b5279a9f5f085279a9f385c5279a9ddcb35279a901d2c5279a8ff6805279a8ff61d5279a8e73c85279a8e6fea5279a80db5052795ecfd8a52795e9f18752795daaf4852795cb6be0527955463f35279552ddc052795515b0852795439b81527954218c95279541eddc52795406b2452794bbd16452794b8c42652794b73df352794ac8f2552794ab08f252794a9825c52794a981e752794a97e6c52794a957c052794a7fbb452794a7d4a5527949a3c90527949a3c2d5279498ba3b52794988eeb527949733a55279410ebdd52793e19f505278f5cffeb527604508245276035c9cc5276035c6515276035c5e5527602684125275fac71a55275fac6dbe5275f9d334d5275f9d2fd25275f9d2f6f5275f9d2f665275f9d2beb5275f9d2b7f5275f9d28045275f9d04795275f9d01585275f9ba9335275f9ba54c5275f9b7e3d5275f8e14a25275f8e10bb5275f8e10b25275f8e0cd45275f8ded935275f8de9ac5275f8de6285275f8de5c55275f8c6b3e5275f8c67575275f8c63705275f8c3c6a5275f8c38835275f0499535275f0498f05275f04956c5275f0495095275f046cd15275f0312b45275ef57a3c5275ef557145275ef553905275ef5532d5275ef3d4bf5275ef3d0e15275ef3d0d85275ef3ccfa5275ef3a5eb5275ee638605275e5ce7a45275e5b3a6252759b817a852759b813c152759b6911252759a8fc6f52759a8f89152759a8d56952759a8d18b52759a8d18252759a8aa7c52759a7531452759a74f3652759a74f2d52759a74ed352759a72827,
  0x57f374a9acc57f373b318757f373b2da957f373b2da057f373b2bb157f373b29c257f3739aecf57f3739aaf157f3739aae857f3739a70a57f372bef4857f372beb6a57f372a8fb857f372a6c9057f372a690c57f372a68b257f372a68a957f372a671d57f372a652e57f372a64cb57f3728e27657f3728e08757f371b267357f3719a03757f1ca5c3e757f1ca43dab57f16ae609357f16ae5cb557f0fd39c4e57f0fd39a5f57f0f87511357efb9ee15557efb8f9f1657d25588e9957d25588abb57d2557080357d2557041c57d24af2fa857cefb3a21557ce9bc3e6757ce9bc3a8057ce9acfc2857ce3c6598a57ce32f4d8857ce32f49aa57ce32dc6f257ce31e851657ce31e84b357cc2a5a8b057cc2a4227457ca792fd5657ca783bb175784a1e71d9576470300c257647017a8f57646f238505762cdff4515762ccf2bdf5755fcc505e57502da15d957502c94d67574de0a2f3957434755588573f30662e0573f2f59a6e5680fc823895680fc81fab565bbbc3f935659aa7c42656580219ca356580217594565802171b65655f0cfe0e55b08ac3fc755ad501edc1558f0d212eb558790596d9541735560855417353ddcd54137b913ce54137a9d1fb54137a9ce1454137113b7c53ee3ad303b53ee39f9b3e53ee39dedfc53eddb8d9c253ea812663c53ea21c892453ea1765a9053ea1765a2d53ea174aceb53ea174ac8853ccbd4b35653c830f638153c4d79c04453c4d6a7e0553c1877f8f452a2ade7c6d52a2adcf5ce52a2a351d19529ef456013529ef43b2d1529ef43aeea529ef422bcf529ee9a53e0529e8b6e901529e2cccb75529b3a90bfa529acb6800d528190b46485280bee575e527d6d298d1527d6d1123b5279bdfd2235279bdfd21a5279bd090475279bd08fe45279bd08fdb5279bd068d55279bcf09a85279bcee2995279bc14e085279b48be5c5279b48ba755279b473ba45279b4737bd5279b397c1d,
  0x58b3ac4a9b8584925d25f858456c3e29858456c25bf95843bf16e455840056a44f58353e026455831ee316035824b32d77b5824b32d39d5821638f7335820909903a5820870fda258202b67866581eddb6b45581eddb6767581e7e58e2d581e7e58a4f581d36633a6581d364ad10581ce18252c581cd7052a7581cd7050b8581cd704ec9581cd704cda581cd6ecc11581cd6eca22581cd6ec833581cd1a1e8c581ccd7ba42581ccd6378a581ccc87e3c581ccc87a55581ccc6f7a6581ccc6f79d581ccc6f3bf581ccc57107581c77a71b1581c71d3506581c71d34a3581c71d3317581c71bae67581c6e1d943581c6d9750a581c6d112c0581c6d110d1581c6d10ee2581b240cc3c581b240a14f581ac4c46ef581ac4aeb3d581ac4ae75f581ac4ac437581ac4ac0b3581ac4ac059581ac4ac050581ac4abc72581ab6609ef581a654e39b581a5702adf581a57028f0581a55f620a581a523dfa458191d4066558191d4027e58191c4c42658191c4c03f581913b6fe6581912c2da75818bde217f5818bcedf405818b47119f5818b458ee75818b37cf605818b364d0b5818b364ca85818b3648ca5818b34c6755818b27068b5818b25843658170b1ceec58170b1a3ff58170b021aa5816aba40ab580be4c1168580be34806b57f7f5a4fa757f7f58c91157f7982f32657f7964729857f7964728f57f79646eba57f79646eb157f79646ad357f7962ec0257f7962ebf957f7962e81b57f7962e81257f7962e43457f78bb139e57f78bb0fc057f78b98d0857f736e919957f736e8dbb57f72c532a857f72c52eca57f5f490f2257f584066d757f583ee09b57f583edcbd57f575a25f057f524ad00657f5248ffa557f5248fbc757f516444f157f51537e6e57f3dc81e7f57f3db8dc4057f3d2f8be757f3d2049a857f37e3040357f37d2416757f37d23d8957f37d23d8057f37d23b9157f37d239a257f37c2ff2857f37c2fb4a,
  0x5990f57158c5990f57139d5990f5711a55990f558cfe5990f47fa5c5990f47d3b05990f47d34d5990f47d1c15990f47cfd25990f47cf6f5990f4650f85990f464d1a5990f464d115990f464b225990f4649335990f370adb5990ef9ffe7598f4c32e8b598f4c1ac36598f4c1a84f598f4c02213598eecbf246598eecbcb37598eecbc759598eeca44fb598eeca411d598ede6e7f1598ede56152598ede55f63598edd7a999598edd7a5b2598edd622fa598edd61f76598edd61f13598e7e0690a598d3bc4bf9598d3ad30c0598d3ad09ba598d3ad05d3598d3ab837e5982e08ebbc597d0748e45597ca8033e5597ca7ead4f597ca7ead46597ca6f6b73597ca6de4d4597c72e4a0c597c488cc50597c47803de597036bd655597036a539d597036a4fb6596dc5237aa596c7cf8a01596c7cf861a596c1db2fa1596c1d9ace9596c1d9a90b596c1d9a902596c1d9a524596c1ca66cc596c1429544596c141128c596c1410ea5596c131d0b0596c131d04d596c1304df8596c1304a11596bbe3c80c596bb4b318d596bb3a691b596a0b77960596a0b74e73596a0b5c837596a0b441fb5967fb067fa5967fb064135967fa150a85967fa125bb5967f9fa3665967f9f9f7f595da865489595d36e8cbb594746eb3045946dcdc50c5943232fb7059279c0cddc5921180888b59025b33c925901886b5f258fe424432958fe38bacaa58fe38a267758fe3836f8058fe37ae43858fa0fea4dc58edce474d658eb627c4ca58eb6263e8e58ea149aebe58e7a8cfacb58dd108e61158dd0f9a3d258dd0f81d3c58dcb13051b58dcb13051258dcb03c2dc58dca69a62a58dca5a63eb58d9018863958d8f7fefba58d8f7f402858d8f79e8c158d8f78622258d8f77b29058d8f1b257758d8ed089d058d4def433958c6221e64158c6221e63858c621a5a9858c47e809f958c473eab0858b7cfd05f958b770724fa58b3b6e08a958b3b6c820a,
  0x59b6fe74e1859b69f16d1959b6958d6a359b694b45f059b6949bf5159b694998ae59b694994c759b6949946459b694815f659b6948120f59b63fb900159b63a0009859b6362f98b59b6353da7459b6353b74c59b6353b36559b6352311059b6342eaf359b62ff05e059b48cdb35459b48cd886759b42d7ab4f59b41e3894e59b41e2031259b27b914bf59b27b7677d59a9c4e949059a7b86545f59a7b7f76bc59a60b3e00c59a601b37f959a5a26dd9959a5a148e8859a1e7b4f0f59a1b3a2e0b59a18856e1059993ba5cff5998dc47fe759971ecf5d15995d6c14ab59958c8f2545995777be325995777ba545995777ba4b5995777b66d59957765b1e5995776379c59957763793599577633b5599577633ac59957762fce599576bcbf459956ce86aa59956ce5b5a59956ccd8a25995181dd335995181d9555995180569d59951805508599518052b6599517ece72599516fb97b599516fb59459950e7e7ea59950e7be9259950e637f359950d8a99259950d8a5b459950d87e4259950d87a6459950d6fb8a59950d6f7ac59950d6f7a359950d6f3c55994b8a74125994af1dd9359937573787599365256c8599365252e1599365227f45993650cca5599305c9cd8599305c75c9599305c71eb599305c4b3f599305c4adc599305aef8d599305aebaf5992f66ca085992f6547505992981dcd45992981af95599298052575992970e912599296f62735991c867af95991bdb6a1959915e590e859915e58d0a59915e58d0159915e58b1259915e5892359915e5891a59915e5853c59915d64acb59915d646e4599154e7943599154cf68b599154cf49c599154cf2a4599153f3704599153ddb52599153db44c599153db0c8599153db065599153c2e10599153c2c215990ff130b25990fefafe95990fefac0b5990fefac025990fefaa135990fefa8245990fe069cc5990fe065ee5990f9294775990f5898445990f573aa3,
  0x5c0460ce80f5bb9e8c89c45b5839f86365b5839f824f5b57d01f44e5b55b9018485b45a3236785b3358983365b32f93a2375b32eea6b125b3299dec885b328f48ba85b30793a1d85b307921b395b3078434ac5b30782ae0d5b3019f47785b3010551cc5b2f494cad05b2f3fab1365b2f3f8d8a45b2f3f8d4bd5b2ee02f7a55b2ee02f3be5b2ed5b45f65b2ccdf3de05b2ccdf12f35b2c5f53b435b2c5f3b4a45b2abca9b645b16a410ddc5b15fce364f5b15fc9a39b5b09fecf4a55b099f73ef65b099f713a65b0994de0685b09944faa25b071f713475ae0a5066145ac52840fff5ac16e946635a9f0a29a005a9eb594fba5a9c8df793c5a9b50956fa5a9afcdc7f15a9ae6a419d5a9875361435a9869c984b5a87966ee755a87371347c5a852a90a205a704e520805a5f8a8cfb15a49c47973c59dff8dfbaa59df9981aab59df9436b3759df8f0425959df34500e859dd87435f959be71d08b059be675305e59bc5f8d5e959bc002f8d159bbf0d77a359bbf0bf10459bb177f8aa59bac2d288b59bab8217ab59bab8213cd59baada434059baada3f5959baad8bca159ba58dc13259ba58dbd5459ba58dbd4b59ba58c5e1e59ba58c3e7a59ba58c3c8b59ba58c3a9c59ba58c3a9359ba58c38a459ba58c36b559ba58c36ac59ba58c32ce59ba57b703259ba537892759ba537873859ba537854959ba4f21bf259ba4e489aa59ba4e4605259ba4e45e5a59ba4e2dd9a59ba4e2dba259ba4e2d9bc59ba4e2d9b359ba4e2d7c459ba49ef31459ba48fb0d559b9f3943f859b9efdeaea59b9eee7f5359b9eee7d6459b9eecf8bd59b8a5e5de659b8a5e32f959b846f33de59b846f31ef59b846f300059b846859c859b846855ea59b846855e159b8468520359b84682edb59b84682af459b8466cfa559b8381efe359b8381edf459b8372b18b59b8372ada459b7d8d958359b7d8c0ee459b7d7cccae59b7d7b467259b6fe751ff,
  0x5daa7d8a07b5daa7d89c945daa75e8d5a5daa7402d245daa14a50155daa14a4c2e5daa1489eec5da6c5c59da5da6c3f5d7e5da6c3f59975da6c2d0da75da6c2d09c05da6ba6e6405da6aeb18375da666986075da6647f2655da65b110f65da65b10d0f5da65b109285da651876995da651872b25da651871805da6516ec765da5f22959a5da5f2291b35da5f20e4715da592b32465da3caa493f5da30c011be5da300c20285da2a1646f75da2a1643105da2a163f295da2a1495ce5da2a1491e75da2a07013d5da2a06fd565da2a03cc965da2a03c8af5da297f56585da297dac9a5da297da9165da297da8b35da297c265e5da296e6abe5da296e66d75da296ce4825da296cbb8d5da296cb9955da296cb7a65da28d44e0c5da24b747705da241eb1545da240f73055da240f6f1e5da2387cfe55da2387cf825da2387cbfe5da2387cb9b5da2387c8175da2387c7b45da238645685da238641815da23861e595da23861a725da23788da65da237889bf5da2376dc7d5da2376d8965da22ef35885da22edaee95da22dff3495da22de6d0d5da1e28d05e5da1e198e1f5da1cf954895da1cea124a5da17006e7d5d9ee7b73a75d9edd2189d5d9e28e065f5d9e1e62e0d5d7d6a47c2f5d758358a0c5d57ad638f05d57ac6f6b15c968605cdf5c84efcfaef5c813856f825c5ef0862305c5ee6ff2b75c5ee6fcbb15c5ee6e45755c5ee5d7d035c5b36d98315c58586cc995c5714605285c56ab7919a5c52fb3d7de5c52f0bff8c5c52efce45c5c3a0f2d4b75c39c2dab925c39afc7e945c39afaf7fe5c39a54cce55c38e79adfa5c38883ccfb5c35f6365be5c35f61b87c5c35f61b4955c35ec945255c35ec797e35c358d368165c358d3642f5c358d1b6ed5c2e19f57965c2e18d0ba65c2dba7f0645c2d5b1e85f5c2d453719f5c298b8ab875c11156613b5c10a8ae12d5c0cf226f5b5c0ceff596d5c058a47bd75c04c105d9f,
  0x5dcb87c81da5dcb87afb9e5dcb45fa5655dcb45fa17e5dcb3c713f65dcb3c7100f5dcb3c70c285dcb3c589795dcb3c585925dcb3c5626a5dcb3c55e835dcb32e7d775dcb32e79995dcb32e79905dcb32e75b25dcb32e75a95dcb32e528a5dcb32e4ea35dcb32cf2fa5dcb32cef765dcb32cef135dcb32ccbeb5dcb32cc8675dcb32cc80d5dcb32cc8045dcb31f375a5dcb31f33735dcb31db5055dcb31db11e5dcb31dad375dcb31d8a185dcb31d86315dcb295e31a5dcb2945c7b5dcb286a0db5dcb2851e865dcb2851a9f5dcb284f3995dcad36e7715dcad358fa65dc90c6f6135dc90b961165dc90b7b3d45dc7eb9081b5dc7e2227725dc7e22238b5dc7e21f89e5dc7e2075835dc7e115ab65dc7e1133b05dc7e112fc95dc7d7a4e5a5dc7d7a4ad65dc7d7a4a735dc7d78c8815dc7d78c81e5dc7d789d945dc7d789d315dc7d789ba55dc7d6982645dc7cd0efcc5dc78c32b6f5dc782c428c5dc782abb935dc782a986b5dc782a94845dc781b79b75dc781b531d5dc781b4eca5dc779559585dc7793af9a5dc7793ac165dc7793abb35dc7792295e5dc779228fb5dc7791fe715dc778471a55dc778471425dc77846dbe5dc77846d5b5dc778469d75dc778469745dc7782e7825dc7782e7285dc7782e71f5dc7782e3415dc7782c07c5dc7782c0195dc7782bc955dc7782bc325dc7773a1655dc77737e465dc77737a5f5dc7717ef375dc76ebd7485dc76ea510c5dc76ea50a95dc76dc95095dc76db0ecd5dc76dae7c75dc76cbf39d5dc76cbf2115dc76880cfe5dc7225721e5dc719dd2e55dc719dcefe5dc719dcb175dc719c1d725dc718d0a105dc718d06295dc718d02425dc70f5f6495dc70f4700d5dc70f46faa5db59688a975db4cd6b30d5db2c1d8c805db0467fa145dae4a493915dae37366935dae371dffd5dae36424545dad0e9eaf35dad05156005dacf21afaa5daa909cd795daa909c9925daa7da4dbd,
  0x5dee708eb415ded8d7d5d55decc3826285decc3678e65decc275db65decb90515a5decb904dd65decb904d735decb8ecb815decb8ecb1e5decb8ecabb5decb8ea0945decb8ea0315decb7f85645decb7f85015decae6f2cc5decae6f2695dda76f4b615dd435bc9e55dd377f4a2f5dd377f4a265dd377007f05dd36e6b3b05dd36e6afc95dd36e52d745dd36d794995dd36d771715dd36d76d8a5dd36d5eb355dd36c39bca5dd163ce1c55dd00a62b465dcfc0467565dcfbe7b8525dcfbe60b105dcfbe607295dcfbe4840e5dcfbe480305dcfbe480275dcfb6a71505dcfb4f21dc5dcfb4f1df55dcfb4d93d25dcfb4d70b35dcfb4c117d5dcfb4c10b75dcfb4be9b15dcfb4be6905dcfb4be5ca5dcfb4bbf815dcfb4a63755dcfb475a305dcfb28d1cb5dcfb19649f5dcf5f051205dcf5f04d395dcf557baaa5dcf557baa15dcf557b6c35dcf557b6ba5dcf557b2dc5dcf557939b5dcf5578fb45dcf5578bcd5dcf55609785dcf4bf242b5dcf4bf20445dcf4bd9a085dcf49a5ab95dceffa48555dceffa446e5dcef6028825dceec792035dcd4ac36d05dcc038edbf5dcbfb2cdba5dcbfb2a6b45dcbfb120785dcbf8f8ece5dcbf0af5685dcbf0948265dcba558b085dcba5587215dcba55833a5dcba53d9df5dcba53d5f85dcba4614ee5dcb9bcf4895dcb9bcf0ab5dcb9bcf0a25dcb9bcecc45dcb9bcecbb5dcb9bce9405dcb9bce8dd5dcb9bcc99c5dcb9bcc5b55dcb9bcc1ce5dcb9bb66885dcb9bb43605dcb9bb3f825dcb9bb3f795dcb9adb2b65dcb9adaecf5dcb9adaae85dcb9ac24ac5dcb9ac018d5dcb9abfda65dcb9abf9bf5dcb92603ea5dcb925e0cb5dcb9245a2c5dcb92456a85dcb92456455dcb9242fa25dcb922d3f05dcb922a9035dcb9151c375dcb91518595dcb91518505dcb91514725dcb91514695dcb914f14a5dcb914ed635dcb91392145dcb9138e365dcb9136b0e5dcb91367305dcb9136727,
  0x5f1365817e55f13642cc525f130eb8f0d5f130eb8b265f130547d355f130547b465f130531bb65f13052f88e5f13052f4b05f13052f4a75f12fcb4fa15f12fbc0dc55f12fba891e5f12fab48ce5f12fab47425f0ee29de8c5ef9c26d3ed5eedbbdbd375eaae6917365e9698821c25e5bc57533f5e291c9c56a5e1eae7306e5e1a95b1d8e5e1a3653c985e1a3622f5a5e167ca72995dfc67c94e95df8b8cb4c45df8b89a7865df8af41e455df8af2bf0f5df8af294225df8af111075df8ae1ced15df8ae1caea5df8a386f7d5df8596d2ff5df84fcb32c5df84ed9b1d5df8464479a5df6a48c5c45df5bfc57815df5bfaa9dc5df4ff1eac55df4f597b4c5df4f5977da5df4f5954465df4f57ce0a5df4f57aaeb5df4f5623e95df4f4bbfb55df4f4a12735df4f4a0e8c5df4f4704d25df4eb1a2fa5df4eb17bf45df4eaff5b85df49fa83935df496373b35df49636fcc5df4962147d5df4962141a5df4961ed145df4961e9905df4961e92d5df496066d85df49545c6a5df495458835df4952ab415df48cb043a5df48cadd345df48c981825df48c956955df48bbc5eb5df48bbc2045df48ba3bc85df48ba14c25df48232f6c5df4821a9305df42d39d085df42d1ef635df206da3a55df20600f0b5df205e61665df13beae3e5df13beaddb5df0e5fb9945df0dc8d5045df0dc8d11d5df0dc8a6305df0dc723155df0db9926b5df0db98e845df0db808ab5df0db808485df0db7e1425df0db65b065df0da89f6f5df0d20fbec5df0d20f8685df0d20f8055df0d20d1625df0d1f76135df0d1f75b05df0d1f4b265df0d1f4ac35df0d11b6325df0d102ff65df0d1008f05df0c779d5e5df07d169885df07d142825df073a59a85df073a32a25df0738d6f05df0738ac035df072b1b595df072b17725df072994ba5df072991365df072990d35df07296a305df072969cd5df069284da5df0690fe9e5df0690fe3b5df014450dd,
  0x5f3ba03ea415f3ba03c7195f3ba03c3325f3b97c207e5f3b97c1c975f3b97bf5915f3b97a6ef25f3b96cde3f5f3b96cda615f3b96cb3525f3b96b57a95f3b96b54255f3b96b53c25f3b96b30fd5f3b96b309a5f3b96b2d1f5f3b96b2d165f3b96b2cbc5f3b96b2cb35f3b95beae05f3b8d2c18d5f3b8d2c12a5f3b8c37f4e5f38a5668d65f38a54bb945f3848c9f6c5f3846fca165f3846fc8275f3846fa1185f384608bbe5f3846087d75f3846061345f3845ede7c5f3845eda955f3845ed8a65f383f409505f383f408ed5f383f286985f383c7f1c45f383c7f1615f383c7efd55f383c66f0c5f383c66d1d5f383c6460e5f383c6441f5f383c642305f383b8af855f383b702435f383b700545f383b57d9c5f377dc33ad5f2d0e6b75d5f2a1df72965f2968c47205f295f3b0a15f2954c146d5f22bea4e925f1f64564605f1f05135bc5f1f04f887a5f1f04f87515f1f04f87485f1f04f84935f1f04f83735f1f04f836a5f1f04e00b25f1efb715235f1eefe50055f1e9c1342d5f1ddd57de45f1c268b8a15f1ae27f50e5f1ae27f1275f1ae18b2cf5f1ad8f5ab15f1ad8f56ca5f1ad8020405f1ad8018725f1ad7e6b305f1a79979b25f1a797cc705f1a7888a315f17f3abd625f1788304405f1788158f65f17881550f5f178812e005f177e8c2775f177d9809b5f1730408d55f1728d2b0f5f1728d27285f1727a899f5f171f490b25f171f48d2e5f171f48ccb5f171f464305f171f30a765f171f2e1785f171f2dd9a5f171e54ed65f171e39f9c5f171e219065f1714b32245f1714ae2175f16bfeb3fd5f16bfeb39a5f16bfeb0165f16bfeafb35f16bfd2d675f16bfd29805f16bfd06585f16bfd02715f16bef798c5f16bef71be5f16bedc28d5f16bedc2845f16bedbeaf5f16bedbea65f16b6619a05f16b6496e85f16b6493015f16b56df2f5f16b56d7615f16b5551255f16b479cf05f1657038a15f165610217,
  0x5f3c557199e5f3c556fa665f3c556ef145f3c556eeb15f3c5495a175f3c547d5d35f3c547acd55f3c547aae65f3c546282e5f3c2919ee75f3c29177d85f3c13a16235f3c13a123c5f3c0c30caa5f3c0a1806a5f3c0a17c835f3c08f5fc15f3c027696b5f3c00c1e2f5f3c00c1a485f3c00a97995f3c00a940c5f3c00a93b25f3c00a902e5f3c00a8fcb5f3c00a70ed5f3c00a6d065f3c00a6b0e5f3c00a691f5f3c0090d765f3c0090d135f3c008e9eb5f3c008e6705f3c008e60d5f3c008e6045f3bffcdbf05f3bffb599b5f3bffb55bd5f3bffb55b45f3bffb555a5f3bffb51d65f3bffb51735f3bffb2eae5f3bffb2cbf5f3bffb2ac75f3bffb28e15f3bffb28d85f3bffb24fa5f3bff9cf275f3bff9cb405f3bff9cb375f3bff9c7595f3bff9a8725f3bff9a8185f3bff9a48b5f3bff9a4315f3bff9a29c5f3bfec137e5f3bfea663c5f3bfea644d5f3bfea62555f3bfea606f5f3bfea60665f3bfe6006d5f3bf8ed34f5f3bf8ed2ec5f3bf8d4cb05f3bf72011a5f3bf71fd965f3bf71fd335f3bf71d6905f3bf707ade5f3bf707a7b5f3bf704ff15f3bf704ec85f3bf62bf3e5f3bf62bedb5f3bf62bb605f3bf62bb575f3bf62bafd5f3bf62baf45f3bf6294515f3bf6139025f3bf6138a85f3bf61389f5f3bf6135245f3bf6134c15f3bf6111fc5f3bf6111995f3bf6110045f3bf610e1e5f3bf610e155f3bf610dbb5f3bf610db25f3bf610c265f3bf5f8b5d5f3bf5f877f5f3bf537cff5f3bf5379215f3bf5352125f3bf5350865f3bf51f6c35f3bf51f4d45f3bf51f2e55f3bf51f0f65f3bf51cfbd5f3bf51cdce5f3bf51cbdf5f3bf51cbd65f3bf51ca4a5f3bf51c9f05f3bf51c9e75f3bf5047925f3bf5043b45f3bf4b3bee5f3bec8a28c5f3bec8a2295f3beb9604d5f3beaa1e0e5f3bc9b96e25f3ba14b6fd5f3ba14b3165f3ba148fee5f3ba148c075f3ba1309585f3ba1305715f3ba0574be5f3ba03ee28,
  0x5f400f1b84d5f400f035ef5f400f032115f400e423b35f400e29d775f400e278c35f400e276715f400e274e55f400e274dc5f400e0f2245f400e0ee465f3fcd7ed4e5f3fcb65b415f3fc3df80e5f3fc3df4275f3fc3c71785f3fc3c6d915f3fc3c4a695f3fc3c46825f3fc2eb5cf5f3fc2d2f395f3fc2d2b525f3fc2d082a5f3fc2d04435f3fba5618f5f3fba55db15f3fba55da85f3fba559ca5f3fba536a25f3fba532bb5f3fba3daf95f3fba3d7125f3fba3b3ea5f3fba3b0665f3fba3b00c5f3fba3b0035f3fb961f505f3fb961b725f3fb95f4635f3fb94991d5f3fb9498ba5f3fb9495365f3fb9494d35f3fb94720e5f3fb9471ab5f3fb946e305f3fb946e275f3fb946dcd5f3fb946dc45f3fb8556de5f3fb852bf15f3fb0cc7325f3fb0b447a5f3fb0b40f65f3fb0b40935f3fb0b198d5f3fb0b185b5f3fb0993515f3fafd84f35f3fafc029e5f3fafc023b5f3fafbfeb75f3fafbfe545f3fafbd7b15f3fafbd74e5f3fafa54f95f3fafa51755f3fafa51125f3faecc05f5f3faec97c45f3faec95725f3faec93e65f3faeb0f365f3f5adcf705f3f5ac77a55f3f5ac50965f3f59e8d315f3f59d35665f3f51538f15f3f513e1265f3f505f6b25f3f5049ee75f3d93045915f3d930452e5f3d92e9bca5f3d92e97ec5f3cc77ed7b5f3cbf62d0c5f3c698e6105f3c6975d825f3c6899e5e5f3c68825755f3c6881d9e5f3c68819c05f3c68819b75f3c681e5765f3c62c88565f3c62b06015f3c6004a1e5f3c5fec7035f3c5fa3edb5f3c5f2b9085f3c5f132cc5f3c5f132725f3c5f130dd5f3c5f12eee5f3c5f12e8b5f3c5f10bc65f3c5f109d75f3c5f107df5f3c5efac365f3c5efaa475f3c5ef90e55f3c5ef8ef65f3c5ef871f5f3c5ef858a5f3c5ef85305f3c5ef83415f3c5ef83385f3c5ef81495f3c5e976695f3c5e1f0965f3c5e041655f3c5debac65f3c5d886855f3c59273695f3c5589c565f3c5589bf3,
  0x5f40818c2515f40781dd045f40781d9805f40781d91d5f4078056c85f407802fc25f407802e2d5f407802bdb5f407802a4f5f4078004cc5f4078003405f4077ea7975f407729b285f4077114ec5f406d87e765f406d855db5f402cc73075f402cc6f205f402cc6b395f402cac0b55f402cabcd75f402cabcce5f402bd30c85f402bd2ce15f402bb7f9f5f402bb7bb85f402ac3c405f402ac38595f40233dc885f40233d8aa5f40233d8a15f40233d4c35f40233d4ba5f40233d0dc5f40233b19b5f40233adb45f40233a9cd5f402322b5f5f4023227815f4023227785f4023200695f402249a495f4022496ce5f40224966b5f4022496625f4022492e75f4022492845f4022310385f402230c515f40223086a5f40222e9295f40222e9205f40222e5425f40222e5395f40222e1645f40215548f5f40213a74d5f40213a3665f401c752555f4019cc4e35f4019cc0fc5f4019b422b5f4019b3e445f4019b3ac05f4019b3a5d5f4019b17a15f4019b173e5f4019b13ba5f4019b13575f40199b8085f4019991025f401998d7e5f401998d1b5f40199660c5f401980ac65f4018d82a45f4018c004f5f4018bffec5f4018bfc715f4018bfc685f4018bfc0e5f4018bfc055f4018bf88a5f4018bf8275f4018bd5625f4018bd4ff5f4018bd17b5f4018bd1185f4018a79b95f4018a762c5f4018a75d25f4018a75c95f4018a724e5f4018a71eb5f4018a530d5f4018a52aa5f4018a511e5f4018a51155f4018a4f2f5f4018a4f265f4018a4ecc5f4018a4ec35f4018a4d405f4018a4d375f4018a4d2e5f4018a4b3f5f4018a4adc5f4018a49505f4018a27b45f4018a26285f4018a23cd5f4018a22415f40188c8875f40188c4a95f40188a1785f4017cbe105f4017cba325f4017c93235f4017b10ce5f4017b0cf05f4017b0ce75f4012d39815f40100f95a5f400f365f25f400f1e33a5f400f1dfb65f400f1df535f400f1b8b0,
  0x5f5d7c310cc5f5d7c2e6425f5d7c2e5df5f53176ef865f52b9050c65f52b810e905f52b810e875f52af940e65f52ae9fea75f52ae878745f52ae878115f52ad936355f4f08e0bb25f4eff6fbd25f4eff6fbc95f4eff5753c5f4eff575335f4efe633605f4efe633575f4ef4d9ce15f4ef4d9cd85f4ea011adc5f4ea011ad35f4e9f0526a5f4e9f052615f4e957bbeb5f4e957bbe25f4e409c4d25f4e2ba142e5f4a7e746ee5f4a73de7fd5f48bd2b1e45f47ff6322e5f47ff632255f47fe6efef5f47fe6efe65f47f5d9baf5f47f5d97c85f47f5c15735f47f4e59705f47f4e55895f47f4cd3345f47a0050cc5f478cf23ce5f46c3b89905f4447b4f555f4445ea0515f4445cf30f5f4445cef285f4445b6c0d5f4445b682f5f4445b68265f4444dd7df5f4444c2a945f4444c26ad5f443c605f45f443c458b25f443c450e45f443c2d1b05f443c2cdc95f443c14b745f443b541605f443b53d825f443b53d795f443b516735f443b3941e5f443b390405f443b390375f4431ca7035f4431ca31c5f4431af9c15f43e67391f5f43e6735385f43e57f6e05f43dcea2a05f43dce9ec25f43dce9eb95f43dce9adb5f43dce77b35f43dce73cc5f43dccf1775f43dbf60615f43dbf5c835f43dbdda2e5f43dbdd6475f43dbdb31f5f43dbdaf415f43dbdaf385f43d3608435f43d36045c5f43d34571a5f43d34300b5f43d26c6045f43d2543af5f43d253fc85f43d2518c25f43d2514db5f43d24f1b35f43d24edcc5f4386fa63a5f4386f7f2b5f437d710815f437d70fbb5f437c7ce425f4373e7a025f4372f37c35f42318ffc55f40d760f2c5f408c229105f408c225295f408b30de05f408b1609e5f408b15cb75f40829b1d25f408298eb35f4082986e55f4082804905f40827fec35f40827dd815f40827db925f4081a77615f4081a73835f4081a737a5f4081a4c745f40818e9605f40818ca1f5f40818c6415f40818c638,
  0x5f619ec4df65f619ec26f05f619ec23095f6199097e15f61990977e5f6198f15295f619553e165f619553db35f61953bb5e5f6195390d45f6195390715f619538ee55f614af0a405f6149fcfcf5f6149fcbe85f6149e228d5f6149e1ea65f61416780b5f6141677a85f6141650a25f61414ca665f61408bfef5f61408bc085f614073d375f6140739595f6140739505f6140735cc5f6140735725f6140735695f6140731ee5f61407318b5f6140712ad5f61407124a5f614070ec65f614070e635f614070adf5f614070a7c5f61405af365f61405aed35f614058c0e5f61405888a5f6140588305f6140588275f6140587cd5f613f7f77d5f613f7f71a5f613f7f3965f613f7f3335f613f66cf75f613f669195f613f649d85f613f645f15f613a1bf725f6139c642d5f6139c3d1e5f6139abac95f6139ab6eb5f6139ab6e25f6136ea2da5f6136e9f565f6136e9ef35f6136e78505f6136d1d015f6136d1c9e5f6136d1c3b5f6136cf4035f6136cf2145f6136cf1b15f6136cf0255f6135f60fe5f6135f609b5f6135f5d205f6135f5d175f6135f5cbd5f6135f5cb45f6135f36115f6135ddac25f6135dda5f5f6135dd6e45f6135dd6815f6135db3595f6135dafd55f6135daf7b5f6135daf725f6135dade65f6135041f05f613501ae15f6134e94a55f613024b595f61302244a5f61300a1f55f613009e175f612c5444c5f612c543e95f612be8d555f612b6020d5f60e20970c5f60e1ee9675f60e1158bd5f60e1154d65f60e0fce375f60e0fab185f60e0fa7315f60d78c23e5f60d78be575f60d7897515f60d773c025f60d773b9f5f60d7711155f60d7710b25f60d697c215f60d67f9cc5f60d67f5e55f60d67f5825f60d67ce7c5f60d66732d5f60d58b3af5f60ccf634d5f60ccf62ea5f5e5b3f3d55f5d86c6bd65f5d86abe945f5d86abe315f5d7fff0ca5f5d7ffecec5f5d7d235c25f5d7c493845f5d7c49321,
  0x5f64fb1419e5f64fb13dc05f64fb11e7f5f64fb11aa15f64fb11a985f64fb116b15f64fafbb6b5f64fafbb085f64faf945c5f64faf94025f64fae0dc65f64fae0d635f64fa8d7985f64fa754e05f64fa2034f5f64fa1ff715f64fa1ff685f64fa1fb8a5f64fa1d8625f64fa1d47b5f64fa07cb95f64fa0792c5f64fa078d25f64fa078c95f64fa0754e5f64fa074eb5f64fa0560d5f64fa055aa5f64fa0522f5f64fa052265f64fa051cc5f64fa051c35f64fa04e3f5f64fa04ddc5f64f9ecf6e5f64f9ecf0b5f64f9ecb875f64f9ecb245f64f9995595f64f9812a15f64f92bd325f64f913a7a5f64f9136935f64f910ff05f64f910f8d5f64f3580e15f64f18ab285f64f1884225f64f1728705f64f16fd835f64f096cd05f64f0968f25f64f0968e95f64f0941e35f64f07e6945f64f07e63a5f64f07e6315f64f07e2b65f64f07e2535f64f07bf8e5f64f07bf2b5f64f07bbb05f64f07bba75f64f07bb4d5f64f07bb445f64f065f9b5f64f0638ef5f64f06388c5f64f0635115f64f0634ae5f64eff806c5f64eff7c8e5f64efa26b35f64ef8a3fb5f64ef8a0775f64ef8a0145f64ef879715f64ef8790e5f64ef877dc5f64ef6f6b95f64ef6f2d25f64ef5707d5f64ef03e2d5f64ef03a4f5f64ee935a65f64e6f501e5f64e6f4fbb5f64e600ddf5f64e600d7c5f64a557d635f64a448d1c5f649bce6e45f649aa71305f6492458335f649211ce75f6491201b75f64911dab15f6491054125f649099f6d5f649099b8f5f6490139455f648fa59505f648796f1f5f64857de3b5f62f7091015f62d49c1a55f62d3c2d0b5f62d3c292d5f62d3c021e5f62d3a7fc95f62d3a7f665f62d3a7beb5f62d3a7b885f62d38f9335f6214ebdd45f6214eb9ed5f620b627555f6209acb785f61a84bd6f5f61a36c2f15f61a292dfd5f619fd16685f619fcef625f619fcebde5f619fceb7b5f619fb69265f619fb67375f619edd432,
  0x5f65597bd3f5f65597b9615f65597b9585f65597b8fe5f65597b57a5f65597b5715f65597b5175f655978e6b5f655965a2b5f6559659c85f6559659655f65596363d5f65596331c5f6559632c25f65596325f5f6559632565f65596312d5f655962f3e5f655962edb5f655962e785f65596082f5f65594ac865f65594ac235f6558f76585f6558e9fb75f6558df3a05f6558a24645f65588a20f5f65588a1ac5f655889e315f655889e285f655889dce5f655889dc55f655889a4a5f6558899e75f6558877225f6558876bf5f65588733b5f6558872d85f655871b795f6558717ec5f6558717925f6558717895f6558715fd5f65587140e5f6558713ab5f65587121f5f65586fe9c5f65586fe935f65586f4cd5f65586f46a5f65586f2de5f65586f0ef5f65586f0e65f65586f08c5f65586f0835f65586ef005f65586eef75f65586ecff5f65586ec9c5f655856a475f6558566695f655853f5a5f6557db0365f6557983015f655795bf25f65577aeb05f6553268785f65532649a5f6552b617d5f65529db415f654ff4d6c5f654ff49e85f654ff49855f654ff22e25f654fdc7935f654fdc7305f654fdc6cd5f654fd9ca65f654fd9c435f654f00b905f654f00b2d5f654f007b25f654f007a95f654f0074f5f654f007465f654efe0a35f654ee85545f654ee84fa5f654ee84f15f654ee81765f654ee81135f654ee5e4e5f654ee5deb5f654ee5a705f654ee5a675f654ee5a0d5f654ee5a045f654ee58db5f654ecd7af5f654ecd6235f654ecd3d15f654ecd2455f654e61f2c5f654e61d3d5f654e61b4e5f654e0c5735f654df3f375f654df3dab5f654df18315f654dd93ed5f654dd90065f654d6dafe5f6549b58985f6549148a95f65455eede5f65455ee7b5f6544d8aa55f65446ac9f5f652d090fc5f65049b4fe5f65049b1175f65049ad305f650482a815f6503a99ce5f6503a95e75f65038ec295f65038e842,
  0x5f68be2f4775f68bd3dd2e5f68bd3d9475f68bd3b4f65f68bd3b2415f68bd3b10f5f68b4d91765f68b4a5df85f68b48d7625f68b3b46af5f68b3b42c85f68b3b1bc25f68b3b17db5f68b39990a5f68b3995865f68b3995235f68ab1ee885f68ab1cafd5f68ab1c7165f68ab040e35f68aa2b0305f68aa2ac495f68aa285435f68aa1028b5f68aa0ff075f68aa0fea45f68a905da45f683f72c7b5f67724e3c45f67602f51e5f67602f4bb5f6700d141f5f6700d13bc5f66b0b5b005f668e48ba45f668e487bd5f668d6f3235f668d549655f668d5457e5f65cbd40535f65cadfe805f65c3595da5f65c3591f35f65c33c8eb5f65c24a9d45f65c1715435f65c1568015f65bc916e75f65b9cff5b5f65b8d96705f65b8c13555f65b7e7ec45f65b7cd1825f65b7ccd9b5f65b7b58f35f65b7b49575f65b2f01fa5f65ae5e8a85f65ae5e8455f65ae43b665f65ae43b035f656f3ae365f656f3ae2d5f656d9dcd65f656d9d8f85f656d9d8ef5f656d9d5115f656d9d5085f656d9d12a5f656d6a1935f656c8e0805f656c7633b5f656c75f545f6564146575f6564142795f6563fbd035f6563fb91c5f6563fb5355f6563e0b145f6563e072d5f6563de01e5f6563201005f65631fd195f65631e4235f656307a6a5f6563076835f65630729c5f6563053be5f656304fd75f656304bf05f6562eec605f6562eebfd5f6562eccbc5f6562ec9415f6562ec8de5f6562ec8d55f6562ec4ee5f656270f275f65621388e5f65621382b5f6562134a75f6562134445f65621082e5f6561fb1f85f6561fae115f6561faa2a5f6561f8b4c5f6561f8ae95f6561f87655f6561f87025f6561f5c155f65610452f5f655d189095f655c3f7fc5f655a881d35f655a726845f655a7229d5f655a6f7b05f655a574955f655996a815f6559966a35f65599669a5f6559962bc5f65597e3eb5f65597e05e5f65597e0045f65597dc805f65597dc1d,
  0x5f6971944dc5f6971921b45f697191dcd5f69717c27e5f69717bea05f697179f5f5f697179b815f697179b785f6971797915f696c9c8125f69680b2445f6967f2c085f6967f05025f69600149c5f692716f705f692716b925f692716b895f69263dadf5f69263d6f85f6926383705f692622d3a5f6926229535f692546c8a5f69252e9d25f69252e5eb5f691da5bb25f691da57cb5f691da53e45f691d8d8f15f691d8d5135f691d8d50a5f691d8d12c5f691d8aa1d5f691cb44605f691cb40825f691cb40795f691cb3c9b5f691cb19735f691cb158c5f691c9bdca5f691c9b9e35f691c9b5fc5f691c9971e5f691c996bb5f691c993405f691c993375f691c992dd5f691c992d45f691c98f505f691c98eed5f691c8107f5f691c80c985f691bbfe435f691ba7bee5f691ba78075f691ba51015f69141e8525f69141c5335f69141c14c5f6914065fd5f69140659a5f691403e945f691403b105f691403aad5f6913eb8585f69132ade15f69132aa035f69132a9fa5f69132a61c5f6913282f45f691327f0d5f69131274b5f6913123be5f6913123645f69131235b5f691311fe05f691311f7d5f69131009f5f69131003c5f69130fcc15f69130fcb85f69130fc5e5f69130fc555f69130f8da5f69130f8d15f69130f8775f69130f86e5f69130d1cb5f69130d1685f6912f9d285f6912f7a005f6912f767c5f6912f76225f6912f76195f6912f723b5f6912f4b2c5f6912defe65f6912367c45f69121e56f5f69121e1885f69121ba825f69121b69b5f69120305f5f6909a13845f6909890cc5f690988d485f690988ce55f6909866425f6909865df5f690970a905f69096dfa35f6908ad1455f690894ef05f690894b095f6908924035f690879dc75f6907551745f68fef0b2f5f68c7ebe745f68c7d3af65f68c7d3aed5f68c7d370f5f68c7d13e75f68c7d10095f68c7d10005f68c6c4b755f68c6c478e5f68be627f5,
  0x5f6d36b06445f6d36afe765f6d3697f395f6d36955125f6d36951345f6d367f9065f6d35bc4055f6d35a3dd25f6d35a3dc95f6d35a39e25f6d358b6d05f6d358b6c75f6d358b2e95f6d3588bda5f6d2c350ae5f6d2c1a7535f6d2c1a36c5f6d2c17c5d5f6d2af577c5f6ce0f69065f6ce0c35885f6cdfd1a585f6cd76d2875f6cd739f095f6cd739b2b5f6cd739a655f6cd73741c5f6cd6483d95f6cd645cd35f6cd6458ec5f6cd62d6975f6ccdb04ac5f6cccbed5a5f6cccbc6545f6cccbc26d5f6ccca40185f6ccca152b5f6c817d9ff5f6c64c91155f6c6206d8c5f6a4733f805f6a47191db5f6986c0a205f6986c06425f69868d6a25f69868d2c45f69868d2bb5f69859bb7b5f69859bb725f69859b7945f69859946c5f6985990855f698580e305f698580a525f698580a495f6984a799f5f69848cc5d5f69848c8765f697d05fd95f697d05f645f697d05bf25f697d03c455f697d034775f697d00d715f697ced5535f697ceb2225f697ce92ea5f697ce8b135f697ce87355f697cd0be85f697c9d8195f697c2a7b45f697c2a3cd5f697c124fc5f697c121155f697c0fded5f697c0fa725f697c0fa0f5f697c0fa065f697c0f68b5f697c0f6285f697c0f2a45f697c0cf195f697bf97555f697bf96f25f697bf77b15f697bf73d35f697bf73ca5f697bf6fe35f697bdecd15f697bde9b05f697bde8ea5f697bdc2a15f697bdc1db5f697b1e3205f697b1df425f697b1df395f697b1db5b5f697b1b8335f697b1b44c5f697b035de5f697b032005f697b031f75f697aeae795f697aeaa925f697aea6ab5f69737c95a5f6973642bb5f69735fc6b5f6972a11355f6972a0d4e5f697288e7d5f697288a965f6972887125f6972886af5f6972863f35f6972863905f69728600c5f697285fa95f6972704bd5f69727045a5f69726dd545f69726d9d05f69726d96d5f69726b25e5f6972557185f6971acef65f6971948c3,
  0x5f8ebcb57665f8ebc9ae0b5f8ebbc15935f8ebbc11ac5f8eb6e179a5f8eb43ad505f8eb43aced5f8eb4080da5f8eb346eef5f8eb3444025f8eb32c1ad5f8eb32c0e75f8eb31178c5f8eb2c5cbb5f8eb237f145f8eb237b905f8eb237b2d5f8eb21f8d85f8ea8c963a5f8ea8c95d75f8ea8ae8f85f8ea8ae8955f8e5d6fd725f8e5d6f98b5f8e5d576d35f8e5c635005f8e54dd02f5f8e54da5425f8e53e66f35f8e53e630c5f8e53ce0545f8e53cdcd05f8e53cdc6d5f8e53b5a185f8e53b59b55f8e52d9e815f8e52d9e1e5f8e52d9a9a5f8e52c17e25f8e52c13fb5f8e52a91a65f8e4a5f77a5f8e4a5d0745f8e4a44a385f8e4a449d55f8e49508025f8e495079f5f8e49381635f8e44058e85f8dfeed7b05f8df5641315f8df54bb585f8df46ffc15f8deae69425f8deace2a35f8d9fa7ced5f8bce2b0135f8bce1297d5f8b04179d05f8aa3c33735f8aa3c2f8c5f8aa2b6b015f8a9a3c45d5f8a9a3c3fa5f8a9a39cf45f8a9a399705f8a9a3990d5f8a9a2171b5f8a9a216b85f8a992d4825f8a992d41f5f8a992d09b5f8a9914de35f8a93e25685f8a93e218a5f8a93745735f8a93598315f8a8fbeba85f8a8fbeb455f8a8fa3e665f8a8fa3e035f8a3bd259d5f8a3bb77f85f8a3adbc615f8a3ac35c25f8a3154ce85f8a31525e25f8a3139fa65f8a3139f435f8a3045d0d5f8a302d7345f8a2f542405f8a2a8d23f5f89dc71c6f5f8681319685f86812f2625f868116c265f868116bc35f8680250f65f8676b41165f8676b40b35f8676993d45f8676993715f8675a78415f779a7d61b5f779970da95f776c4c1405f75ca9933a5f7512d8a495f74b3622bd5f74a9f13375f748d03c5a5f748a953405f743f216fc5f743f216f35f73d72e2205f73d72e2175f73d545dab5f70ef355d95f70ee43aa95f6d4039cc35f6d4039cba5f6d4008f855f6d3f45a845f6d3f2d4485f6d3f14d465f6d36cb37d5f6d36c8c77,
  0x60b07ca3df860b07ca3c6c60b07c8b5c460b07c8b3d560b07c8b1e660b07c72f2e60b07c72b4760b073f864160b0731ce8860b073046b760b0730446560b027aab3160b01f155c860b01e23bc160b01e214b260b0149a79460b0149a54260ac648f86160ac6474927609601d39b3609600df7746093ebc4c5f60938c66f4760938c66c9260938c66b69609382f5f70609382dfd22609382dd4ea608b47597b2608b3be8108608b3bcfe50608855a7a746087ed089fe6087ec1482260871b211b7608717fc45e608717fc3fb603237b59ea603237b57fb603236c15bc6031ce604d2602e7e091e3602e7d14fa4602e1dcf544602e142d8926023870a9be602385fe14c601fcd5dfc8601fcc51756601f6dfff2c601f6de7896601f6cf36ba601f6cf3657601e344865d601dbfcc20d601bb453536600b29dbabc5ff539f5f615f9db0b9d3e5f9d876e9ec5f9d866217a5f9a4a0d7c95f99f438d525f99f4206b35f99eaaf6d35f998b38fa15f963a719955f9631028ed5f9630ffec65f96275ec975f9626850fe5f9281106895f927feb7e45f927755fb45f9277534c75f92767a8045f92767a41d5f9276621655f92765f2f45f9276497425f92756df925f92756dbab5f926cf11855f926cf0d9e5f926cd8ae65f926cd87625f926cd86ff5f926cc04aa5f926be49135f926be452c5f926bcbef05f92625b2945f926242c585f9261efc005f9217dfba35f9217040d25f920e6e8a25f920e565ea5f920d7aa535f920d7a66c5f920d623b45f920d620305f920d61fcd5f9204e55a75f9203f13d45f9203d8d355f91b89a1af5f91af10b305f91a5874b15f905a9a3135f905a9a2b05f8ffb3c2145f8ffb3c1b15f8f87d81115f8f87d79435f8f85be8c25f8eca07d105f8ec763c935f8ec730cfc5f8ec63ede55f8ec07ea785f8ebdc3fe85f8ebdc3f855f8ebdaa49d5f8ebda767d5f8ebd917595f8ebd5bc0f5f8ebcb582c,
  0x60b509ec39160b4ff6ef1d60b4b43301060b4b432c2960b4b41a8b460b4b41a4cd60b4aaabcb960b4aaab8db60b4aaa95b360b4aaa91cc60b4aa9135e60b4aa90f8060b4aa90f7760b4a9b7e6160b4a9b7a8360b4a9b5b4260b4a9b537460b4a99d11f60b4a99cd4160b4a99cd3860b4a12225c60b4a10790160b4a10751a60b4a104e0b60b4a02e40460b4a02c0e560b4a015dd160b4a0159ea60b4a0136c260b4a0132db60b4a010fb360b4a010e1e60b4a010bcc60b4a010a4060b49ff878860b49ff83aa60b49f1f4e660b4977e15960b4968c75260b44b32e8160b44a3ec4260b441c45a760b441c41c960b441c1aba60b441a980260b440ce43060b440b7cd260b440b562660b440b55c360b4383ab4a60b4382005a60b4372e6b660b4372e65360b4372bbc960b4372bb6660b4371391160b3d7ce29860b14fe17b060b14fdf0a160b14eeaa8460b146707d060b145dd6b360b145617ec60b0f0e458160b0e75af0260b0e75ab1b60b0e75828060b0e7126da60b0e70ffcb60b0e70fbe460b0e6fa03b60b0e6f792c60b0e66675060b0e66404160b0ddd17bd60b0dd8905b60b0dcdfdb660b0dcdd4b860b0dbe92dc60b0918686960b091867a360b0918648260b091863bc60b0909249e60b090920b760b088177ca60b08812ccd60b088128e660b087fd1ea60b087fce0c60b087fce0360b0872397260b087218a560b087214b560b087212c660b087210d760b08708e1f60b08708c3060b08708a4160b08708a3860b0861541160b08614c4360b0861486560b0813768260b07e73aa560b07e7378d60b07e736c760b07e736be60b07e128c660b07db04de60b07d9a35660b07d9a2f360b07d9822660b07d97fd460b07d97e4860b07d97a5860b07d81cc060b07d81cb760b07d81b2b60b07d818d960b07d7f7a060b07d7f5b160b07d7f3c260b07d7f3b960b07d7f1ca60b07d7efdb60b07cbeb3a60b07ca404a,
  0x60d6264bc2860d62630ee660d62630aff60d5cb7c9f160d5cb7c60a60d5caa34fd60d5c8d38a160d5c7e1d6860d5c7e198a60d5c7df66260d5c7df2de60d5c7df27b60d5c7c92eb60d5c7c740d60d5c7c702f60d5c7c702660d5c7c6fcc60d5c7c6c3f60d5c6edf1060d5c6edb3260d5c6eb48660d5c6eb42360d5c6d31ce60d5c6d2df060d5c6d2de760d5c20dcd660d5c119ee160d5c119e7e60d5c10184260d5c0fedb860d5c0e6b0060d5be3d9b060d5be3d94d60d5be3d7b860d5be2531160d5bd6451660d5bd644b360d5bd4be7760d5bd4ba9960d5bd4977160d5bd495dc60d5bd493ed60d5bd4938a60d5bd30f4660d5bc21fc560d5b79086260d5b77860d60d5b7785aa60d5b3c280160d5b3bff6660d5b3a7cae60d568815c660d5686930e60d56868f3060d56868f2760d56774cf160d55efa65660d55ee1fb760d55edf8b160d55ec75f960d55ec721260d55deb67260d5581a50e60d5581a13060d5546476560d5546470260d55461e6760d553557e460d2e2adbd460d2e2ad7ed60d20e1a63060d2076d4e260d1aebc53160d1a80f7ca60d1a80f3ec60d1a53310d60d1a532d2660d1a459a2160d19e85d6d60d19e6db1860d19ab54d460cd83dedd260c7408bef860c73f7f68660c735f600760c6f7ee7be60c37c484d760c330f12b260c327802d260c32767c3c60c32767c3360c32673a6060c31cea3e160c2bd8c2eb60bf654081e60bcdaa321e60bc8702dfe60bc86d1a2460bc7d6053460bc7d4827c60bc7d47fc760bc7d2fd7260bc7d2fd0f60bc7c53d8860bc7c3bb3360bbb30278860b8cf0b0b560b8cd2540c60b8cd2502e60b8cd2502560b8c39b9af60b8c39b5c860b8c38337360b86ddf62860b864586b860b864582da60b86455bcb60b8643d97660b8634973760b85acec5b60b85ab180a60b859c27c760b859bfcda60b859bd5cb60b804dfba160b803eba2860b7fa623a960b7f1ccea3,
  0x60d98c0991660d98c0952f60d98bf153560d98bf128060d98bf115760d98bf114e60d98b156d760d98afd04160d98a08e0260d98432e8060d9828029760d9827feb060d9827da5f60d9827d67860d98267c0160d9824f56260d9818eb4560d9818e76760d9818e38960d9818c05860d9818bc7a60d9818956b60d98175cea60d98173e0360d98173a2560d98173a1c60d981739c260d9817363e60d981735db60d9815b76d60d9815b70a60d9815b38660d9815b32360d98158c1460d98081e9260d9807f9d560d9807f7e660d9807f78360d9807f5f760d9806752e60d9806714760d97bba6d560d978de83760d978de58260d978de45960d978de45060d978c5ee360d978050e860d97804d0a60d978025fb60d977ecaac60d977eca4960d977ec8bd60d977ec6ce60d977ec66b60d977ec4df60d977ea3a660d977ea34360d977e9fbf60d977e9f5c60d977e76c160d977d20ee60d977d208b60d977d1d1060d977d1d0760d977d1cad60d977d1ca460d976f881360d976f635660d976f616760d976f610460d976f5f7860d976f5d8960d976f5d2660d976f5b9a60d976f386960d976f367a60d976f361760d976f348b60d976ddeaf60d976ddad160d976ddac860d976dd6ea60d976db3c260d976dafdb60d97124bc260d96f54dda60d96e4869160d96d6f44960d96d6f1f760d96d6f19460d96d6f06b60d96d5445260d96c6046560d96c6008760d96bf4b7f60d92217f6f60d9221592660d918bfa0c60d9188e8f060d9188c69760d9188c2a760d91873c1160d9179845860d9177f9d260d90ff6cdb60d90fc1a2560d90f0533760d90eea59260d90e0edd960d90df8ac560d90df635360d8ba3ada760d7ce9321f60d760e73b060d75fdad2d60d75b2e63660d75b163e160d75b1637e60d75afe12960d69c5a5d360d69c5a1ec60d69a7198760d692d0f5460d692d0b6d60d690cda1060d62ada70960d62724d3e,
  0x60da402fb5460da402f76d60da402ced260da3f3dca060da35b4a0860da35b216d60da083322b60d9f6a963560d9f6a962c60d9f50bd0760d9f4ee91960d9f4ee53260d9f4d899260d9f3e4b3a60d9f3e475360d9f2f07d260d9f2f03eb60d9eb8268860d9eb822aa60d9eb4f31360d9eb4ef2c60d9eb4ee6660d9eb4c81d60d9eb3743060d9ea75a9b60d9ea5b4bb60d9ea5b32f60d9ea5b14060d9ea5b0dd60d9ea5b0d460d9ea5aced60d9ea589c560d9ea585de60d9e981c4360d9e966f0160d9e4a1de760d9e1db77760d9e1c5c9460d9e1c58ad60d9e1c301260d9e17a97660d9e11b46b60d9e0ec41c60d9e0ea34660d9e0e9d7060d9e0d3de060d9e0d3d7d60d9e0d1e3c60d9e0d1cb060d9e0d1ac160d9e0d1a5e60d9e0d1a5560d9e0d173460d9e0d16da60d9e0d167760d9e0d166e60d9e0d14e260d9e0d12f360d9e0cef6860d9e0cedd360d9e0ce9f560d9e0b942260d9e0b909e60d9e0b903b60d9e0b692c60d9e0a153f60d9e06e10460d9dff85c460d9dff5f1860d9dfdff9160d9dfdfbaa60d9dfddad460d9dfdd8dc60d9dfdd88260d9dfdd6f660d9dfdd6ed60d9dfdd49b60d9dfc4e5f60d9dee96a660d9db187cb60d9db0051360d9dafda2660d9d83c54f60d9d74844260d9d7483df60d9d7480be60d9d74805b60d9d747ff860d9d7457c060d9d72fe0660d9d72fda360d9d66efa860d9d66ef4560d9d66c70d60d9d65696c60d9d65691260d9d65690960d9d65658e60d9d65652b60d9d65445560d9d65426660d9d65420360d9d65407760d9d65406e60d9d653e7f60d9d653e1c60d9d653c9060d9d65196860d9d65158160d9d63bbc760d9d63b9d860d9d63b7e960d9d6392c960d9d6390da60d9d638eeb60d9d56002760d9cccd29360d9ccb255160d9cbd90b760d9cbd681c60d9cbbe56460d9aaf098b60d9aaee27c60d9aad834f60d9957abb460d9957a7cd60d995780be60d993926d3,
  0x60dda4f921c60dda42287860dda42249a60dda41fd8b60dda409dfb60dda407eb160dda407b3660dda407ad360dda407aca60dda40774f60dda4076ec60dda4053c460dda404fdd60dda3ef87e60dda3ef49760dda315fa360dda3138f760dda31389460dda2fb63f60dda2fb25860dd9b8a94b60dd9b8a56460dd9b7269360dd9b722ac60dd9a991f960dd9a98e1b60dd9a9670c60dd9a8077c60dd9a7e4b760dd9a7e45460dd9a7e0d960dd9a7e0d060dd9a7e07660dd9a7e06d60dd9a7dcf260dd9a7dc8f60dd9a7bf9760dd9a7bbb060dd9a7b9ca60dd9a7b96760dd9a7b7d260dd9a7b5e360dd9a7b58060dd9a7b3f460dd9a661ff60dd9a65e2160dd9a65e1860dd9a65a3a60dd9a6332b60dd998c98760dd998c92460dd998a27860dd998a21560dd9989e9a60dd9989e3760dd998778b60dd998772860dd99742e860dd9971fc060dd9971be260dd9971bd960dd99717fb60dd996f4d360dd996f0ec60dd91e8eeb60dd910f79c60dd90f4a5a60dd90f49f760dd90f234b60dd90dc7a260dd900330860dd90032a560dd900081b60dd90007b860dd8ffe35e60dd8ffe10c60dd8ffdf8060dd8fe856360dd8fe60a660dd8fe5cc860dd8fe5a7660dd8fe58ea60dd459dc7660dd44dd19c60dd44a9e2760dd44a9a3760dd43b5be860dd3c145f760dd3bfbf6160dd3b53b1d60dd3b22ac760dd3b207a860dd3b203b860dd3b1ffda60dd3b1d8cb60dd3b07d2260dd3b0561360dd3a2c56960dd3a13b4660dd3a13ae360dd328af1560dd328adec60dd32728e260dd319944860dd319712960dd3196cd660dd319695b60dd317e6a360dd317bf9460dd30a2eea60dd30a064f60dd308a4c760dd308a46460dd30879da60dd308797760dcc96b92e60dcc8af9ab60db883fc1e60db883fbbb60db14c2d7d60dab26fc0a60da9f4293560da534285260da4c782b360da4aaa53560da4a49a5560da4a4734660da49b91d3,
  0x60e7ff3e91760e7fd564ab60e7f6da33e60e7f6a94d760e7f5b79a760e7f5b52a160e7f5b529860e7f3cce2c60e5944d0bd60e576a3dd860e1c7a84b960e1c77778460e1c69bc4760e1c69bc3e60e1c68354560e1c680e3660e1c5a7a0860e1be1e67560e1be0673860e1be03d1160e1bdee10560e1bd125c860e1bd124f960e1bd121e160e1bd11e0360e1bd0feb960e1bd0fad260e1bd0f6f460e1bcf9ecf60e1bcf9ec660e1bcf9ae860e1bcf77b760e1bcf73d960e1bc1e38960e1b388b6b60e1b38645c60e1b29492c60e1b29221d60e16831d8760e1673db4860e15ea870860e15ea832a60e15ea826460e15ea5c1b60e15db44c960e15db40eb60e15db402560e15db19dc60e15ca7c5760e1542aa6c60e1540fd2a60e1531e5d860e1531baeb60dfbcf2fb360de0dfbea160de0dfbac360de0dfbaba60de0d0788460de0d0517560de0cef62f60de0cef25160de0cef24860de0cecb3960de0bfb3f060de0bfb01260de0bfb00960de06fdd5c60de047244460de0471c7660de045bd5260de045731260de045712360de0456f3460de043f3e760de037e20560de0365fb060de0365bd260de0365bc960de03657e260de036540460de03634ba60de03630d360de0362cf560de034d4d060de034d0e960de034a9da60de0271d7160de027199360de027198a60de026f28460de025967860de025929160de0258eaa60ddfad2aba60ddf9f6eae60ddf9dc55360ddf9dc16c60ddf9d9caf60ddf9d9a5d60ddf9d98d160ddf90305660ddf8ea63c60ddf8e831460ddf8e7f2d60ddf8e5c0560ddf8e581e60ddf7f413860ddef613a460ddae9dcdc60ddae9d8fe60ddae9d8f560ddae9d51760ddae8576f60ddae8564660ddae8539160ddae8538860ddae8526860ddae8525f60ddad9153060ddad9115260ddad9114960ddac9cf1360dda513fca60dda513be360dda4fc0f060dda4fbd1260dda4fbd0960dda4fb92b,
  0x60fecbbb81e60fecbbb43760fecbb8c6260fecbb887b60fec24a45760fec24a07060fec2340e060fec23219f60fec231dc160fec231db860fec2319d160fec155e3a60fec13db8260febc5e16760febc5df1560febc5dd8960febb84c7360febb69b4a60feb8a874260feb8900a360feb7cf2a860feb7ceeca60feb7cc7bb60feb7b6c6c60feb7b6c0960feb7b688e60feb7b682b60feb7b450360feb7b436e60feb7b417f60feb7b411c60feb79c24b60feb79be6460feb79962c60feb6c265860feb2695e960feb26920b60feb1fb65760feb1fb5f460feb1e339f60feb1e2fc160fead393b760fead3935460fead36b1c60fead1e86460fead1e48660feacb2f7e60fe63fb2d960fe62d3c5f60fe594cdac60fe594cce660fe594a5e060fe4ecf4f760fc9beca3560fc9bd47e060fc9bd477d60fbdd185e260fbd18e51e60fb707890160fb66ef28260fb66eeefe60fb66eee9b60fb613637360fb611b63160fb089da6160fb08853c260fb07abf2860fb07a982260fb07a943b60fb079156a60fb079118360fb0790dff60fb02b177160fb01d865b60fb01d827d60fb01d827460fb01bd53260fafefc76c60fafefbbb760fafe07b0d60fafdef53460fafd2e6d660fafd1604060fafd1603760fafd15c5960fafd1399460fafd135ad60fafd1354a60fafcfb2f560faf84ec6160faf84ebfe60faf8369a960faf47e36560faf38c9c160faf371c7f60fa9ec481660fa9eac17760fa9e9143560fa98f0b6260fa952026660fa942e92560fa942e8c260fa9413b8060f6e408e9f60f6df4416c60f6ddbff1b60f6dda517660f2a09abac60ec81306dd60ec76980e660ec4b33ab860ec196e06860ec1754d9560ebb04cf9360e99a4724860e8c68fef260e8bd0687360e86731dfc60e86731df360e85dc0e1360e85da877d60e85da877460e85cb45a160e8551339760e8532af2260e8125161560e800639b460e7ff3e920,
  0x6102725507261027254d5161027254c8b6102723ce806102723caa26102723ca99610272244036102722433d610271ce729610271612e961027160b1b610271488636102714847c610271305ab610271301c4610271300fe610270da4ea610268b3423610267d9f89610267d7c6a610267bf1e4610226fdf1361021d7489461021c9901561021c80a4561021405f57610213eb215610212f73c6610212de94061020b0cb3c61020a29d2d610209700666102096d8916101285c0b06100c8fe0146100c8fdfb161005b5214261005a458d0610055998126100559942b610055993c86100558117c6100558117361005580d9561005580d3261005398cfe610050d48f060ff94dc7df60ff8b2281b60ff84a359a60ff7ff999060ff35c7dde60ff35c79f760ff35c761060ff2b31b7260ff2b3178b60ff2b313a460ff2a3d93360ff2a3d54c60ff2a256de60ff2a2530060ff2a252f760ff2a24f1060ff29310c160ff254549b60ff21a84f360ff21a810c60ff218fad060ff20b69ba60ff20b65dc60ff20b42b460ff20b3f3060ff20b3ecd60ff209dfa060ff209df3d60ff209c05f60ff209bc8160ff209bc7860ff209bc1e60ff209b8f460ff209b89a60ff209b89160ff209b4b360ff209918b60ff2098e0760ff2098da460ff20835e260ff20831fb60ff2080b4f60ff2080a8960ff1fa7a4260ff1fa765b60ff1bd6b6760ff1bbc26660ff1bbbe8860ff1b50b0c60ff1b5072e60ff1ae292860ff1aca6d360ff1ac803060ff1ac7c4960ff1aaf99160ff171260260ff171259f60ff171246d60ff171227e60ff171221b60ff17121b860ff16f9f6360ff16f9dd760ff163916860ff1620ac960ff16206eb60ff161e3c360ff161e03f60ff161dfdc60ff160329a60ff123567a60ff11c76e860ff115975660ff11596f360ff114143b60ff0c9745360ff0c94c1b60ff0c7c96360fed64eb5360fed64e76c60feccc9f0b,
  0x6102db3c46c6102db3c0e86102db3c0856102db39dc06102db399d96102db241b46102db23e306102db23dcd6102db216be6102da608cc6102da488666102da486776102da486146102da482996102da482906102da4822d6102da47eb26102da45b8a6102da45b276102da457a36102da457406102da303bf6102da3035c6102da2ffe16102da2ffd86102da2ff756102da2fbfa6102da2fbf16102da2fb8e6102da2f8136102da2d4eb6102da2d4886102da2d1046102d95405a6102d93bda26102d93b9bb6102d58355d6102d568a0a6102d56862c6102d2a72e16102d1cb48c6102d1b31d46102d1b2e506102d1b2ded6102d19ab986102d19ab356102d12c8286102d1145706102d0d9d3a6102d0d995c6102d0d724d6102d0c16fe6102d0c169b6102d0c13206102d0c12bd6102d0beff86102d0bef956102d0bec1a6102d0bec116102d0bebb76102d0bebae6102d0bc50b6102d0bc4a86102d0a6d406102d0a6cdd6102d0a69626102d0a69596102d0a68ff6102d0a68f66102d0a657b6102d0a65186102d0a3ecf6102d0a3e6c6102d0a3e096102d0385e96102d0203316102cfca9db6102cfca9786102cfb27236102cfb233c6102cfafc366102cf975fa6102cbe20706102cbe1c926102cb73d006102cb73c9d6102caeda536102c71d2e36102c643e496102c643de66102c6290a46102c5a2cce61028ffb55261028ffb16b61028fe5a0c61028fe56256102868d0cb6102868c8fd61028671ed361028671aec6102865c38d6102865bfaf6102865bfa661028567e3661028567d7061027d05d6b61027d0598d61027d03a4c61027d0327e61027cd2d0e61027cd293061027cd292761027bde7b761027bde6f161027bde3d061027bde30a61027bc64ff61027bc611861027aea9686102760a90b610273492b1610273491e261027330cd86102725783e61027257778610272574606102725739a61027255138,
  0x610345152c7610344fff58610344fb14c610344e7f4c610344ca40e610344ca027610344c7921610344c6d6c6103448d1576103445c419610344262f961034425f1261034425b2b61034423f656103442379761034421091610344210886103440960a61034408a556103433010d6103432fd926103432fd2f6103432fd266103432f9ab6103432f5c46103432d239610343176f3610343133076103423e2626103423de7b6103423bb536103423ba2a6103423b76c61033b768d961033a9c89361033a9a8e661033a9a4ff61033a97ad861033a97a1261033a7ff8b61033a13b5c610339c106e610339be9c2610339a8a32610339a89cf610339a6a8e610339a6713610339a66b0610339a66a7610339a6386610339a632c610339a62c9610339a62c0610339a5fa8610339a5f45610339a3bba610339a38996103398e0746103398dcf06103398dc8d6103398b57e6103398b203610338b24d4610338b20ed61033899ab1610331ed25a610331135fb6103301d0946103301d0316103301cd106103301ccad6103301cc4a61033004a58610330049f561032f966e861032f7e43061032f43bfa61032f2b55b61032f2b1e061032f2b17d61032f28eb861032f28e5561032f28d2c61032f28ad161032f28a6e61032f1081961032f1043b61032f0dd2c6103282b5a4610325a1ee5610325871a3610324add0961030e403a561030e3dc96610302b62756102ef747d46102ef743ed6102ed7381c6102ed5b5646102e5d4ac66102e5b9bf86102e4de5686102e4de18a6102e4de1816102e4ddda36102e4dba7b6102e4db6946102e4c5ed26102e4aad3d6102e3e9f4b6102e3e76b06102e3d1cf66102e3d1c936102e3b9a3e6102e3b96576102dc465096102dc307056102dba9c9c6102db54ee96102db54b0b6102db54b026102db547246102db523fc6102db520156102db3ebd56102db3eb726102db3c8536102db3c4c6,
  0x6106fdcda906106fdcda876106fdcd70c6106fdb58326106fdb54546106fcf49dd6106fcdc7886106fcdc7256106fcdc3aa6106fcdbfc36106fcd9c9b6106fcd9c386106fcd98b46106fcc40f26106fcc40e96106fcc3d026106fca8efa6106fbe816b6106f45f59d6106f45f1b66106f4472e56106f446efe6106f4444746106f4444116106f36b35e6106f3531096106f3530a66106f352d2b6106f352d226106f352cc86106f352cbf6106f3529446106f35061c6106f3505b96106f3502356106f33aa736106f33aa6a6106f33a68c6106f337f7d6106f25eaec6106e9c96ac6106e9c96496106e9c6f9d6106e9b13f46106e8d546d6106a7fbf4761069f4e3a261069e728c861069e724e161069e6fddb61069e6f9f461069e5a22961069e5a16361069e5773c61069e57676610695f5a58610695f5671610695dd41c610694e9249610694e8e6b610694e8e62610694e8a84610694e675c610694e6375610694d0bb3610694d0baa610694d07cc610694ce120610694ce0bd610693f4c2c610693dc974610693dc5f0610693dc58d610693d9eea610693d9e87610693d9b0361068c53da661068b5fb6761068b5f7ec61068b4753461068a6b5ad61068a532f561068a5086b61068a50808610649920246106489dd1f610640089a561063f146a06106367f3266106358ad0961062d0df5f61062cf5d0a61062cf5ca761062c0168a6105c131ef36104e208aaf610482aaa13610482aa9b061047fb648e61040f461426103abce0c76103a31bbba6103a22a08a6103a20f34861034eeab2861034eea74161034ed287061034ed249261034ed248961034ed20ab61034ed1cc461034ea905661034e9f4fb61034e9f43561034e8949361034dad5e461034cb978c61034cb941161034cb93a561034bc51d2610347ece90610347ec6c2610346e342c6103455071e610345499c861034548e1361034518c9c61034515e7c,
  0x625221ec86c625221d1b2a625220f8e04625220e03d8625220dd8eb6252176f7856251c28c4b16251c19a9816251b8113026251b7f655d6251ae87af76251643d2d06251501ddc3624e72bb01c624e71c94ec624e71c71c4624e71c6ddd624e68e9175624e683fe6d624e683d5d2624e682512b624e67dc903624e5da7ac8624e08e1dda624e08c7413624e030e126624dff5875b624dfe64cf3624dfe4c2c7624dfe497da624dfe495eb624df4db674624d9f06870624d957d1f1624aae2ff046230a57101b622c81d07c16228be9ab336220ebe318961cfb98ca6461cfb98c48561cfafeabba61cbffe006561cbffdfaf261bd44b721161a6bf216f361a6bf2131561a6b59807d6193ef145db618e983127e61553a5b1d76138f339229612ff838885612ff8201e6612ff820120612feeaf206612d66f345c612c493a791612c4257c22612c4257454612c41635fc612c3e737e7612c350286a612c2eab084612bd6cc10f612bccd9b026129aa9d78161288f904a161287f0e32c61281626ff861281626c1a61281532dc2612815329db61280c3209c61280bc44e8612806610cd6127ac663e9612596577c761245b863c36123f2b99f3611fd80ff6b6114ed1923d6113b27ae3361134c6fdde6112382853d61122e9eebe6110ea5f43b610f9039d20610ed17bfc8610ed087d89610e8eba246610e7ba7548610e7b8eeb2610e721dec9610e7205833610d9f5adb2610d9d7293d610d94c4ec1610ac1f8833610ac1c7af5610ab86e6c5610ab77a486610ab762231610ab761e53610ab6558f9610aaee5b35610aace497c610a580413b610a5804075610a4e7aabc6107da04a016107085ea9d6107085e6b66107078ac4961070759fe361070759fda61070665e0761070665da46107064d7686106fec1cc66106fe7376b6106fde8c1c6106fde88356106fdd09646106fdd095b6106fdd05746106fdd01966106fdcdaf3,
  0x627b25c5e75627b24ea782627b24d47e9627b24d1cfc627b1d63e70627b1c579dc627b1c57661627b1c57283627b1c54b74627b1c3cc9a627b1c3c8bc627b1b61103627b1b4b1cd627b1b4b16a627b1b4ad8c627b1b486e0627b1b4867d627b1b48302627b1b4829f627ac78d0d1627ac68085f627ac58ed2f627abcf71e0627abc056b0627ab388906627ab27c031627aa993bf3627aa8f2a15627a6724ed2627a5d9b853627a54121d4627a4a88b5562782a8a3b96277cc83ac66277cb91f966277cb8f8876277cb772546277c2064636277c114abf6277c0f9d7d62777986c0662776c1953c62776b256e462776b252fd627762aa884627762a8364627762a81d86277628febd627761b6a2c627761b43806277619e3f06277619e38d6277619c0656277619bcea6277619bc876277619bc7e6277619b903627760aa598627760a7aab6277582d4106277582d3ad6277582ab126277581285a6277581266b6277581260862775720f1962775720b3b6277571e42c627717517156277175164f62770dc809662770cd3a796277070259a6277034cfad6277034cb096277034a4c06277034a3fa62770256671627702565ab627702406d86277023dbeb627702259336276f9c35506276f9c348a6276f8cd1e16276f8ccff26276f8b70596276f8b6c7b6276f8b45cf6276f8b456c6276f89c2b46276a2fac1e6276997159f627691980e262768fe7f206273a8fdee86273a80a0906273a7ef2886273a7eeea162739935b00627349a01d0627348ac378627348a988b62733f2291b62733f0a27c62733e1399a627334747d5626f892b94a626f29cdc3262609ea87e6625ceea05f2625ce516f73625a08730e062564def63562564465fb662564465bd86255e5205c26255e42ea926255daa5413625572b1ed462528ad18d262528ab91d962528147e7e6252360c0f462522c67a1b62522b762c962522b75eeb62522b737dc,
  0x6442e06e9866442e06e59f643e541c375643df5caf32643df5cab4b643dec418b3643dec414cc643de94cc92643de91bf54643a9a6fd5d643a9a6d6b1643a9a6d2ca643a855ecbd64190608fa564154c5c5a66414fb47b016414ee0ad226414e374e9464147c58de864147c58a0a62ce590018762ce58ffda062c9ccadf5d62c9ccadb7662ad7aa7a2862a55e953f562a55e9500e62a47fa708462a47fa6c9d62a47f8edc362a47f8ecfd62a47f8e9e562a47f8e91f62a47eb2e4562a4761da0562a475297c662a4751150e62a4741cf5462a42ac6bbe62a4213d53f62a42048f2262a42030c0762a417b3ec062a416bf8a362a415b309462a0d34fe8762a0d34faa062a0d34f6b962a0d34f2d262a0d25b47a62a0d2431cb62a0d242de462a0c5e1fe662a0c3f9fbb62a0c3f9bd462a0bb7ce2a62a0bb64b0f62a0bb6479462a0ba7136562a0ba7093c62a0ba7055562a0b375b1562a0b0e72bd62a073d930262a0711a1bf62a067c3ba662a06790b4062a0669c90a62a0669c52362a05d1335162a05d12f6a62a05c1ed3462a05c06a7c62a05c0669562a05bee3dd62a052956b562a0527d3fd62a05188e4362a05188de0629d01d2b3a629cb788124629ca368c7a629ca27271c629ca272398629ca272335629ca25a0e0629ca165eaa629ca165ac3629c98eb428629c98eb3c5629c97dc82b629c3427a516298e8c80a86298e2f4bc2628fe0130c9628994482c662863ec4c78627f494e993627f3fdcec4627f3ee8c85627f3ddc7f1627f3ddc413627f3dc40f8627b8ec60ca627b8dd459a627b86304c5627b853ed73627b853e995627b853c286627b8524031627b8523c53627b8432501627b84301d9627b842fdf2627b842fa14627b84176f9627b833e6a9627b7ac14be627b7aa677c627b79b4c4c627b79b253d627b3076e86627b3076aa8627b2f4f8d2627b25e0ce0627b25c6319627b25c6253627b25c5f3b,
  0x681a7b9ae27681a7b9833a681a7b800e5681a7b80082681a7aa40fb681a7a8bea6681a7a8be43681806134276817a6b532868095dd790c67fd80f5fb567fd171aa4267fd1704b1567f967eb90a67f967eb90167f967eb52367f967eb51a67f967d326b67f967d2e8467f966f76cb67f966f76c267f966df02c67f95e7a92167f95e7a53a67f95e6228b67f95e61ea467f95d866e267f95d6e0a667f95d6e04c67f95d55a1067f9088dbe967f9088d80b67f9088d80267f9088d42467f907995cc67f8ff1c82267f8ff1c44467f8ff0418c67f8ff03da567f8fe1265c67f8fe0ffb067f8fe0ff4d67f8fdf7cf867f8fdf791a67f8fdf791167f755c7daa67f6f66a08967f6f66759c67f6f65167867f6f64f34767f6de784dd67f54557bd767f545577f967f545577f067f5455741267f5453f53867f5453f15a67f54465cc067f5446399867f544635ba67f544635b167f5444da0867f5444b30267f5444b2f967f5444af1b67f543570c367f53adca2867f33cbd31867f2dd5f5f767f2cef695667f2c84c23867f0c273ab967e48600c8267d4272d50b67d1a07db8967cdfbff2f767cd9c9eaf267a7df14fe867623354bf866ee396316266e351e96ba66e1f10d78866d53c11fb366affb53bb466aa809c4d466aa213dc1066aa17b43ab66a9b7622bf66a9accc7b566a80efd42d66a80efd04f66a79c8c89466a65cfbaee6690b7b6e51668aa81dd7c6684e07f81166811c3d6ef6680be0417d6680bdebae76680bcf78a86680bcf74ca6668a5c340a66606712e91665b7c394b266555b9e6a266315b508d66604a6038cf65e10b61bc965dfc3e4eda65dbd7021db65dbd701df465dbcd78b5c65dbcd7877565dbadb6aa265d81c6159d65d81c4685b65b2d2f572b65b25c8381f656c11f2d45656c08696c6656c053c71a6560db4b611656009949df64674f939dc64674f935f564674e9f79d6467460a35d646394d805c,
  0x684802727aa684802723cc6848025a1146847a3146ab6847998b22468479972bf16847989724068479896e596847987ebaa6847987eba16847987e9b268473de2ce86845f031be9684590d3ed16845817bda368451e65a3e6843e94fa696843e94fa606843e85b82a6843e85b8216843dfdea896843dfdea806843dfde6a26843dfc65d96843dfc63ea6843deea84a6843deea8416843deea4636843ded220e6843ded21ab6843ddddfcf6843d56122e6843d46cfef68438a8fc7468438080981684380123bf68437f7410f6843760312f684375eae77684375eac88684375eaa99684374f685a6835033c88e682e9e95d0b68267b6351368261c057fb68232bdbc2068232112c786822cc64cc66822c1b43ab6822c1b3fcd6822c19bd156822625669c682262562b568226255ece68226240766682258b47f2682257d8a5a682257c2f14682257c07a26821f87a9646821f8651fc6821f864e156821ede75c36820af73bd1681efd8d415681ea8a9cf7681ea8a9b08681ea8a9919681ea891661681ea891472681ea891283681ea7b56da681ea79d422681ea79d044681ea02f665681e9f38939681e9f20681681e9f20492681e9f202a3681e9f081da681e9f07feb681e9e446fa681e9e2eb51681e9e2c4a5681e9e2c442681e9e2c064681e9e145d4681e9e13e0f681e9e13dac681e9d1fbd0681e94a2e2f681e93aebf0681e494bc01681e40d1566681e3fdac21681e3fc2969681e3fc258b681e3fc2582681e3fc2393681e3fc21a4681e3fa9cfd681e3ed0674681e3ece34c681e3ecdf6e681e3ecdf65681e3eb5d10681e3638d1d681e3544d30681e352ca78681e352c889681e352c69a681e352c4ab681e3453200681e343af48681e343845b681c37280aa681c27b2f12681ae467bde681a8615bef681a85fd937681a85fd559681a85240bf681a85219b0681a850be07681a85096f8681a850931a681a84150db,
  0x69bc158a8ea69bc1587d9a69bc156fae269bbc19e27c69bbc19902669bbc198c3f69bbc0a4a0969bbc08c7b469bbc08c3cd69bbb61160569ba09dbafc69b9aa7d9fd69b9a98c4a369b9a973e0469b937034bd69b867320f369b8665904069b86658c5969b866409a169b8663deb469b806e24c469b806e019c69b806dfdb569b805ebb7f69b7fd714e469b7fd5922c69b7fc7fd9269b7fc6505069b7fc4cd9869b586f839269b44d35f0f69a73f0c4a6699b0d65491699b02cf603699af8396af699a8e45b0969981246e89699749204a46997492049b699749200bd69974907e0569974907a1e6997482c26569974813bc669973f96e2569973ea2be669973e8a5aa6996e9c27836996e9c23a56996e9c239c6996e9c1fbe6996e8ce1666996e03df7c6996e038d266996e02323a6996df5fc7c6996df5d56d6996df471f66996df44b4a6996df44ae76996df3170a6996df316a76996df2f0046996df2ec1d6996df2c8926996df2c4b46996df2c4ab6996d4b17a9699680f2edf69967fce3b5699676478e96996758432b6994d7a133b6993f68e3d56993268c3936993268bfac69932673cf46993259a85a69932598154699325825a26993257fe9c6993257fab56992c72e2946992c72dead6992c715bf56992c63c7646992c63a0556992c626c156992c6244ac6992c6240c56992c621d9d6992c6219bf6992c6219b66992bccbb6b6992bcb30e56992bba6c516990be968a969905f1de4669904fc361269904faaf7369904a0d18d698f0c77b10698a8a85909698a89c5279698a89941b76988cbbeb0d698861caf04697208620a5696b7dd8c6f696b7dd5d9b696b7dbdb466969cbb9af86969cbb9711693756b66a769283b6ff01692835b4e5669241caa3c46902ef72cf068fb92e812f68ed3420f1a68d71a8a2e668d6c4b3160685c83e4a006849a9c5f4968480d3bb4268480d0ae0468480272f78684802727b3,
  0x6b317b43bd96b317b155a16b30a7712fe6b30a7590466b30a758c5f6b305d298dc6b303d67c096b2dba57c176b2c8e4e5b46b2c8e4e1cd6b258f9a2746b2570218556b23f247a016b22bbc356a6b178a8c2836b0b669d7fa6b074d901b56ac74ff4dd46ac61706f076ac612116a06ac5b2b35a16ac4b4bd45b6ac4784ff406ac336ea3426ac336e2e156abbe9af40a6ab8529f22f6ab84930c136ab830039a76ab83002a0b6ab6ec2e3676ab6ec141da6ab6cf312d36ab6cf2ebc46ab6cf276976ab6cc525076ab68cd02686ab31f0b8a76aabe1748e06a9e5fb71316a9df53a7fa6a9df3f32ff6a9d17bf3826a9cc2de7006a9cb9550816a9cb848bed6a9cb84880f6a99d2a6ad06a92ef5d0926a92ef446156a8f3597c166a4733199c36a4733195dc6a057ca50b469e5e38ecae69e58430baf69e579b374469e579b335d69e5799b0a569e51f174a469e51a5525e69e3033a20b69e1ca845fa69e1c9903c469e1c98ffdd69e1c021aea69e1c006d4569e16b264fb69e160a909069e160a8ca969e160a8c4669e160909f169e15fb4a7369e15f9c3d469df49a5eab69df498dbf369cecb4e30069c0aca811769c0a2d08af69c04e25ff969c0438b23669c0438ae4f69c038f7aae69c038f4f5e69bfd9af4fe69bfd99724669bfd996e5f69bfd98175a69bfcf1c15d69bc94776c269bc9476ef469bc89de4b369bc89c61fb69bc89c5e1d69bc88d1bde69bc8054e3d69bc803cb8569bc7f7bd8a69bc7f636eb69bc7f60bfe69bc7f4894669bc2a80b8269bc2a807a469bc2a8079b69bc2a6810569bc2a67d1e69bc298c56569bc2973ec669bc2973adf69bc20fc37b69bc20f712569bc20f6d3e69bc20dea8669bc201b96c69bc200520e69bc2002ee669bc2002b0869bc2002aff69bc1fecf5669bc1feac2e69bc1fea8aa69bc1fea85069bc1fea84769bc1fea4cc69bc1fea46969bc1fd25f269bc1fd221469bc1eddfd5,
  0x6ddd1c6b6496dd890f4f5c6dd549b42246dd548bffe56dd5402aba56dd53f369666dd4d7434276dd48092db66dd42228ef66dd4211c6846dd4179300e6dd417930056dd17cf4a616dd11d96a286dd11d969626dcdc253fb86dcd774b29d6dcd7608bc06dcd63ea0f86dcd62f5ec26dcd62f5eb96dcd596c8436dcd0d3ebb46dcd048c0026dcd048bff96dcd0397dc36dccfb029836dccfa0e7446dc9a9493376dc95374aaf6dc94adf6036dc94adf53d6dc94061db16dc93f6d9e66dc8e1f7ef16dc8e103cb26db008f5e256daf40b05c36dac45bfe136dab1e1c4b26da88289ccf6da8363e8d76da8232bbd96da8232bbd06da46872a2e6da4682a2066da413aa8ef6da04f804a66d9ff1166b56cc37b33ea16cc311585506cc2f1974326cc035e0a8f6cbc7c4ef676cabf8f4d996ca7808c2116ca7808c1ae6ca77702b926ca77702b2f6ca3c6df8756c973b90b686c9739a86ea6c837d17a186c8241b615e6c6117d10da6c6117ce9cb6c60c245a256c60b8bc3a66c5cff0f9a76c58efa6b0a6c58e604f786c58868e8466c587d1d8036c55ce1c0276c54d69c0786c54cd129f96c54c27cb086c54b9ef4ec6c546cde4036c504d40f236c3b81876266c381db6c376c37daed9916c37befc4886c37be58b416c37be5875a6c37be516146c37bb2b8d76c37bb2909f6c37b4cf4c26c375ef35156c375137cce6c3403983406c339ac919b6c2fea8d8ae6c2f95de0606c2f95ddc796c2f95c576f6c2f8c3c0f06c2f8c3bd096c2f8b47d886c2b7349f4f6c2b7349b686c2b733165e6c2b723d2f66c2b69a7fdf6c2b68b3c776c2752d61916c127b61afe6c127a6d8bf6c0ec49181f6c06317f6c56bbbb0fe75c6baf4988e8a6b5a75aba976b59a1c65416b599748d526b55e81705e6b3cc4e5c0f6b3ca523f3c6b3594052f16b34c0662a46b34c063b9e6b3456726fe6b34567269b6b32f91da126b31e1059dd6b319ad4b6e,
  0x6f660dfca026f6604733836f65fae9d046f64a57f6356f64a57f5d26f6366f88666f630b6ae7d6f63088e9a66f63088e7b76f63079a7676f6301e18616f62fe110f16f62fe10f656f62a9308a76f62a2837626f629fa72316f629eb2ff26f629eb2e666f62535bdcd6f6249d274e6f5f4deddd46f5eef83eb16f5eee8fcd56f5ee8d6d6c6f5ee50665f6f5e85a85606f5b393024c6f51a3d9e486f50e51dc656f49d122a236f49c7993a46f489ff5a436f45b8304fe6f45b817e686f41eb70f336f41eb70b4c6f41ea7ccf46f41ea646c16f41e1cf0ec6f41e0db0426f419583d576f418bfa8016f418b065c26f4182711826f418270fed6f41817cf436f4135321e76f3f64c12366f3f64c11d36f3dc8c47836f3dc8c465a6f3dc7d05b06f3dc7d03b86f3d68724b16f39b1a1fec6f39aec592f6f39aec59266f20cd2e6126f206dd05136f1f9277fb36f1f3319eb46f187e7cc486f1465721b66f14647df776f1462963f06f1406140b76f1403379fa6f06c022ea96f06b69982a6eeb7490a376e378e33ad76e2735006e46e272b770656e2076d9f196e1fcb616886e1fc1d80096e1f6ade61e6e1f6154f9f6e1c07faa106e1c07fa9ad6e1c07fa8e76e1bfe713916e1bfe7132e6e1bfe712686e1bf4e7d126e1bf4e7caf6e1bf38843f6e1ae0062956e1ac3bad326e1844c49f56e171c2cd7d6e142da21f26e04573f0406e04572429b6e0253a03c96dfd7afd76a6dfa775f8b96dfa2b144c16dfa218ae426dfa18017c36df801a97736df6c660a056df6bcbed4a6df67198bde6df671987f76df6680f55f6df666ea2d36df65e54e8a6df65d60c546df65b2f46e6df653d75d56df2b7ebe016df2a3b42556df2a2c00826df29936a036df244561c26df23accb436df1ef7591e6df1e5ec29f6dee944af6e6dee8aa98266dee89b52096dee802bf716dee2b330f46dee21c20b16dedccfa1c46dedccf9ddd6dead3d9361,
  0x6f9072cce2f6f906ff07d56f9039dda286f9039c28ff6f9030543a96f902e22c926f9024996136f901b0ff946f9011869156f8fcfb8d6f6f8fc62f6f06f8fbd9a2a76f8fbca60716f8f714ef126f8f714eeaf6f8f67c58936f8f67c58306f8f5e3c2146f8f5e3c1b16f8f54ba0c26f8f54b2bb06f8f54b2b956f8f51d64f36f8ef3f780c6f8d9fea3c76f8c76a7a166f8c76a762f6f8c6b052b36f8c6b04ecc6f8c61635f86f8c5baa6f26f8c56e5d436f8c17499176f8c02f97386f8bfc4c5f36f8bf87be836f8bae49aa06f8bad24c5e6f8ba39b5df6f8b4549cef6f89e63d9d16f8927817d36f8852ee6706f884858b666f884858b036f8847649306f88429fbfd6f883ddb2b16f87f3a8e6b6f87e9eeca66f87e8faa706f87df713f16f84339afde6f84338029c6f842f4e0d46f842f4e0716f842f4df486f8427acdb36f8427acd506f8424d081f6f8424d06f66f83c5725f76f76db0ebc86f76da1a9896f76984ce466f76853a1486f767bb0ac96f75a8ed9b26f75a8ed9a96f6eb298be46f6eb282cc06f6eb18ea816f6ea8f96416f6ea8054026f6e9f6ffc26f6e9e7bd836f6e48a7a6e6f6ddfbfba06f6b74d06c86f6b587d7286f6b4ef40a96f6b4dcf2046f6b4cc29926f6b4b7d2af6f6b4445b856f6b43393136f6b39afc946f6aee58ad26f6aed648936f6ae4cf4536f6ae3db2146f6adb45dd46f6ada51b956f6a9883f296f6a8efa8aa6f6a7cdbf0b6f6a73528956f6a725e6566f6a3090b136f6a27074946f6a1d7de156f6a13f47966f6a113240d6f685f2c02b6f685f2bfc86f6735e96176f6735d0f816f672a2e8816f6721993d56f6720a52026f6720a506d6f67171bb836f67162781b6f66cbc49c16f66cad07826f66c23b3426f66c1471036f66b8b1cc36f66b7bda846f6676e411d6f6675efede6f6675efe186f666d5aa9e6f666c6685f6f6663d141f6f6663d14166f6662dd1e06f665953a9b,
  0x713800efd8d71343cde5c2712e7a58be0712e7a404e7712e70cf561712e70044bb712e1b2c74f712e1b13177712e1b125c2712e1adc247712e1a06905712e1a05d50712e1152bc8712e109685e712e108dbfd712e107d286712e107c6d1712e0f999be712dba8f5bb712db105f3c712d32714ea712bdb4faa77129fa3099b7129f880bc07129f837bc17129f771c3f7125df2d0cc7125caa79ee711d90c4c6b71115ec9f83710f24cf1a6710f1b45b27710f1a518f1710f0832e29710f073ebf371087ac5398710867b276071085e2b7f07105208646a710516d78c17104ae1e33a7104451e58971043a8b1227103dc21262710379e6bf37103705d5747100fdccdcc70f8af6496b70f49659e7670e9d0fe0b270e68142c1070dc1c6cacc70db543ce1370db4ab37f770dae1b646d70d3ea575a870b383dab0170af08f730b7093ba886b37088ece09ac7088ece09497088ea041c67088e96323a70860e8c5167084d3d5eb7707a0cdbfdc707a0352966707a025e72770732a8d92c6fff3a47aed6ffed0b489b6fe35fec47e6fb9f2ea3e16fb84cc6aa66fa1ce4f6836f9c114f7096f9bd90b2456f9bc5f85476f9bbc6eee36f9bbc6eec86f9bb2e58646f9bb2e58496f9565d58106f9451dbc486f9450b6da36f9448525c96f94472d7246f943da40a56f94341aa266f9433942696f93f158bde6f93e7cf55f6f93de45ee06f93d6a4d9c6f93cc274e76f9393e30236f938a599a46f9380d03256f937746ca66f936dbd6276f932aaae8d6f930b9ce246f930b9cdc16f930a9054f6f91c9d387b6f90993b7406f90982f2526f90982ee6b6f908fb305d6f908fb24a86f908fb20c16f908f709736f908f69c9b6f908f6920f6f908f691ac6f908f690e66f908ea5bd36f908c8cb526f9085e061c6f9085dfb906f9085dfb2d6f9085dfa676f9083034d36f907c565116f907c564ae6f907a6e0276f907979e546f9072cce92,
  0x90df55a469090df4c1b7df90deebc950490d84e960618e9ffad67d58e7ac3a1a558e7aba18ba48e7aba183d68e7ab9e7e6f8e7ab9e7e668e7ab05e7f08e7ab05e7e78e7641af8458e726b22d568e599bd5e398e55792c17f8e55792c1768e55792b9ba8e556fa2b008e51bf7f3a28e51b5f5d238e50040ce078e4e05d2d8a8e4d3dbdb3a8e4d3dbdad78e4d3d728258e48b120dc08e48af389548e44f5731548e30aaf69eb8e258bd96bd8e244352d458e239bc6e638e1fb7415558e0bac967cb8d791ad50498d791ad50408d75cb03bb48d75612864a8d00c8cdd368cd927e9abe8cd8b3471578cafa7b49bf8cab30404ae8cab2f4be918cab2d7c4908cab2d63dfa8cab2d63df18cab2d63a138cab26b75fd8cab25c33b58cab25c2bf98cab23f2e118cab23daf498cab23daf408cab23da77b8ca714719fe8ca7145935f8ca70ae837f8ca70acfce98c85ef820af8c85ef81cd18c85ee8da928c85eb808358c85e5047fa8c85e31c37c8c8235d56b98c8234e109c8c8232c845c8c8231d421d8c81cbf9d688c81ca118ea8c81c8ecb0b8c7dbc7894c8c60aec38d28c60abb66758c60a4463fb8c5cf5172ba8c5cf516edc8c5cf422c9d8c5cf23ad928c5cf20a05d8c5ce8b17138c5c8b3b9698c59388e39c8c59388dfb58c37b458add8c339aab24d8c2c2751e4f8becbbe49b18bdf53b742f8bdc03e63818bdc02d9b0f8bdbf9504908bdbf85c2b48bdb98fe5a58bdb8f74f268bb659343e58b39448cb188b3459aefe78b19ad560b28b0dd08b03c8b09b767f0b8ae476c21ab8ae476a9b0c8abf06703078a2d8e4d6ee899ca45f56b897409219ab8973a9f43f2896ff04a6d8895ef29607a765dc04e6517623f8ac24d75654800ce3756546f4471746f9fb8f2573f95c43d4473f952ba6c573f9493104672d1be9f0cd72d1be9c9c7719cb1d1a7d7180057639c71570bff7e67155cf91780713cecd5b9d713b969490e,
  0x9184eb69d1f9184eb543c89184eb518159184eb172a69184eb16ebf9184eafec079184eafe8209184e42d0759184e4149d69184e4145f89184e41220a9184e3f9f529184e3f9b749184e3f9b6b9184e3f978d9184e3f74c89184e3f70e19184e3df2109184e3dee299184e3059989184e3055b19184e2ed6e09184e2ed3029184e2ed2f99184e2ecf1b9184e2eafda9184e2eac569184e2eabf39184e2ea86f9184e2ea80c9184e2d299e9184e2d25b79184e1f91269184e1f8d3f9184e1e0e6e9184e1e0a879184e1755889184e1751a19184bcc5dac917d737d2e0917d737cf02917d141f1ea917d141f1e1917d141ee03917d1175806917871a5e62917871a5e599178718d7c3917870b1c239178709958d917870995849178672acb391781247d63917809cd6c8917809b5032917807ccbb491766eac63b91766ea9f359174b9083e49174b8142089174b7fbb72917463339649174633395b917459aa2e5917458b6112917458b61099174589da7391744f2ca9391744f143fd91744e388b791744e202219173f9580139173eec2122913ec9a5f1f913b242b82b913aa55a34a9131b4705929131b3619ef912ed93eb24912ed6191ce912d9e421bd912d9c0e901912d9c0e523912d9b63832912d9b1a6cb912d9b1a2e4912d9b0208f912d9a56f5d912d90e8a6a912d327ebaa9129825b82a912977ddfd891262a0d1c59125bfac3749125b622cf59125b5d98b59115cf5344591103701453911036e664b910e9a98a30910e9a98649910c7d51fca910c7d3992b910c6c313239109955b1b69108bd022459108b378bc69108b2849249108a4d7df591089a8d7299108646266191086449fc291086355d8c91085ac0943910859cc70d910503558469104a3ed28991048bcd3639100e99fe8390fd8d46ef090f9743eee890e3830236190e382e9cc290df55a523c90df55a4e5e90df55a4e5590df55a4a7790df55a4a6e,
  0x9184f05f9139184f05f8b99184f05f8b09184f05f5359184f05f52c9184f05f4d29184f05f4c99184f05f14e9184f05f0eb9184f05d20d9184f05d2049184f05ce269184f05ce1d9184f05ca3f9184f055c749184f0558969184f05588d9184f0554af9184f04727d9184f0472749184f046e969184f044b6e9184f044b659184f0447909184f0447879184f0443a99184ee0e44a9184edf5dab9184eddd70c9184edced939184edb66f49184edb3f289184edb3b419184ed9e0559184ed9b8929184ed9b8899184ed9b4ab9184ed9b4a29184ed9b0c49184ed991e69184ed991839184ed98dff9184ed98d9c9184ed98a189184ed989b59184ed859b69184ed858f09184ed855129184ed851349184ed831f39184ed831ea9184ed82e669184ed82e0c9184ed82e039184ed82a889184ed82a259184ed80b479184ed80ae49184ed807609184ed806fd9184ed803dc9184ed803799184ed803169184ed6abae9184ed6a9bf9184ed6a7d09184ed6a5e19184ed684a89184ed680c19184ed67ed29184ed527079184ed523299184ed4fc1a9184ed3a0719184ed379629184ed346b99184ecebe919184ece6e219184ece6a439184eca76b69184eca72cf9184ec8f0209184ec8f0179184ec8ec399184ec8ec309184ec8e8529184ec8c9119184ec8c52a9184ec8c1a69184ec8c1439184ec7907e9184ec78ca09184ec76b709184ec769819184ec769789184ec767929184ec767899184ec765f49184ec7659a9184ec765919184ec763ab9184ec763a29184ec761b39184ec742729184ec740839184ec73e8b9184ec73c9c9184ec73b079184ec73aa49184ec5e4d19184ec5e0f39184ec5e0ea9184ec5dd0c9184ec5b9e49184ec5b6609184ec5b5fd9184ec45e329184ec45a549184ec433a89184ec433459184ebf51c89184ebf2a569184ebf26789184eb9aa5d9184eb825539184eb823be9184eb6c80c9184eb69eb4,
  0x91854ce12e991854ce0f0b91854ce0f0291854ce0b2491854cdf02d91854cdefca91854cdec4691854cdebe391854cde85f91854cde7fc91854cde47891854cde41591854cc716591854cc698e91854cc65a791854cc61c091854cc4a5691854c4cfe791854bd469091854bd42b291854bd2f2691854bd237191854bd1f8a91854bd1ba391854bbc1e991854bb96fc91854ba3f3191854ba14449185464fc1e9185464fc159185464fc0c9185464fc039185464f4479185464d5729185464d5699185464d5609185464cd9b9185464aec69185464aebd9185464a6ef918546376459185463763c91854637633918546375e2918546375d9918546375d091854636e8991854636e2691854636aa291854636a3f918546366bb9185463665891854634f3691854634f2d91854634f2491854634ed391854634eca91854634ec19185463477a91854634717918546343939185463433091854633fac91854633f49918546328279185463281e9185463206b91854631c849185463189d9185462aadb9185462a6f49185462a30d9185461efa69185461ef9d9185461e7ea9185461e4039185461c8979185461c88e9185461c0db9185461bcfd9185461bcf49185461b9169185461a1889185461a17f918546199cc918546195ee918546195e59185461920791854357c6a9185435788c918543551e09185433cf28918542636b09185424b3f89185424b01a918542490d991854248cf29185424890b91851d180ea91851c265ba91851c23eab91850cc15719185038d6c59184f77c9349184f724b219184f70c4829184f70c0a49184f709d7c9184f7099f89184f7099959184f6182af9184f5ffc109184f5fd1239184f5e4c7c9184f077f4f9184f077b689184f0777819184f0758a39184f0754bc9184f0750d59184f0705d89184f0701f19184f06e2b09184f06df2c9184f06dec99184f06db459184f06dae29184f05f91c,
  0x9185a5ab6689185a5ab65f9185a5aae9a9185a5956d89185a5956cf9185a592fc99185a592fc091856c755ff918562eb7c49185624d3fd91856234d5e918561df70e9185598e8f9918559872e29185598727f9185595dbbb9185594551c9185592ce7d918558deb2c918558dc426918558dc41d918558c648d918558c3dea918558c3de1918558c3d87918558c3d7e918558addee918558ab74b918558ab742918558ab6e8918558ab6df9185587aa04918556dae11918556daa33918556c2772918556c239491855682c209185566a5819185566a1a391855668e7a91855668e179185566826291855667e7b91855667a9491855651cf3918556507db9185564e0d5918555d66669185555dea49185555dabd9185555c5a5918555458059185554541e918555429949185552d1669185552a6dc918554f2bf7918554f2810918554f24299185500798991855007980918550079269185500791d918550071bb918550071b2918550071589185500714f91855006dd491855006dcb91855006d7191855006d68918550069ed9185500698a9185500527a91855004aac918550046c5918550042de91855004152918550003729185500030f91854ffdcc691854ffdc6c91854ffdc6391854ffdc0991854ffdc0091854fd6bf191854fd6be891854fd6bdf91854fd641a91854fd454591854fd453c91854fd3d6e91854fbe5b591854fbe5ac91854fbe5a391854fbe55291854fbe54991854fbe54091854fbddf991854fbdd9691854fbda1291854fbd9af91854fbd62b91854fbd5c891854fbbea691854fbbe9d91854fbb6ea91854fbb30391854fbaf1c91854fb398c91854fa5f1691854fa5f0d91854fa575a91854fa537c91854fa537391854fa4f9591854fa380791854fa37fe91854fa304b91854fa2c6d91854fa2c6491854fa288691854cf9d6f91854cf998891854cf95a191854ce16d991854ce16d091854ce12f2,
  0x9186ef8d7e89186ef8d3f89186ef8d3959186ef8b0d99186ef8ace99186ef74d629186ef726539186ef0734c9186ee96e9a9186ee80b239186ee7e8679186ee7e8049186ee7e4779186ee7e4149186ee65de19186ee65bf29186ee1310d9186ed8a6289186ed8a5c59186e6041699186e57dccd9186e489a8e9186a4362369186a433b279186a4337499186a43103a91869d531c091869addc0d91869ac2ecb91869aacbb791869aaa4a891869aaa0ca91869aa79bb918699d139b918699b8d68918699b6659918699b627b918699b3b6c9186999dc369186999d8589186999b3389186999b1499186999af5a91869982ca2918699328cc918699324dc918699320fe918698c4b29918698c203c9186988ea63918693e4ad5918693e4508918693cc62e918692f0a979186912353891869120e299186910091e91869047d1c9186902f6e99186902cfda9186902cbfc918690145b791868fc18ec91868fc18e391868fc150591868fa924d91868f3b4b391868f3b4aa91868f3b0cc91868f38da491868f389bd91868f2076891868f2057991868f2038a91868f0a45491868f07af391868eb507a91868eb507191868eb4c9391868e9c9db91868e9c5eb918686a606a9186863826d9186861fbce918685b1e34918685b1e2b9186852b9fb9186852b9f29186851335c91862b61d6d91862b317fd91862a4b85c91862a331bd9186250f1ad918624f6b0e918624de46f918624d9663918621d86ee918621a79c291861b4fbfd918611c69659186053cb3f9186053c3719186050be0a9186050be019186050b6459185cbd36fe9185c2498c39185c1ab4fc9185c192e5d9185c13d80d9185b8e537e9185b821e7d9185b8097de9185b7d8b039185af5bd629185af5bcff9185af34ce79185af34cde9185af345199185af1c6489185af1c63f9185a5d26e39185a5d26809185a5add149185a5add0b9185a5add029185a5ad546,
  0x91875859d6e918758599ea91875859987918758576c2918758572db9187583f02c9187583ec4591875765b9291875765b2f918757657ab91875765748918757634839187574aded91874ee8de891874ed075291874ddc513918703ac968918703ac905918703aa259918703aa1f691870391bc39187039183f918703917dc9187038f4b49187038f1309187038f0cd9187038ed529187038c643918703791a991870376a9a9187037438b918702a00f6918702a00939187029d9e79187029d9849187029d6099187029aefa9187028535191870284f6a91870282c4291870282a53918702828649187028285b918702826759187028266c9187028247d9187028228e91870280344918702801559187027ff669187027ff5d918701911129187018e6259186fd2bb729186fd2b7949186fd2b78b9186fd2b3ad9186fd2b3a49186fccc2539186fccc0019186fcb14ae9186fcb12bf9186fa232e99186fa232869186fa20fca9186fa20bda9186fa207fc9186fa085449186fa081c09186fa0815d9186fa05ab19186f9efb2a9186f9ed41b9186f9ed22c9186f92cd8b9186f916e679186f916a779186f916a149186f9166999186f9147589186f9146f59186f9143689186f9143059186f913f8a9186f913f279186f9120499186f91187b9186f8fe3e19186f8fdffa9186f8fbcd29186f8fbae39186f8fb94e9186f8fb8f49186f8fb8eb9186f8fb6fc9186f8f95c39186f8f93d49186f8f923f9186f8f91e59186f8f91dc9186f8f8ff69186f8f8fed9186f8e32b89186f8e0ba99186f8e09ba9186f8909cb9186f8905db9186f89044f9186f8901fd9186f8205199186f8204b69186f80a1a29186f807af69186f807a939186f8077189186f8076b59186f7ef4609186f7ef0799186f7ecd519186f7ecb629186f79c78c9186f6fb2219186f3a4c029186f3a481b9186f342bd49186f32a72d9186f327e2f9186f099c6a,
  0x9188fbf56e89188fbdd0529188d461f7a9188cbe78df9188caf36a09188b344f0d9188b3427fe9188b3424209188b0b677b9188b0b63949188aa0c3129188aa0c2af9188aa0bf2b9188aa0bec89188aa09c039188aa0981c9188a9f3c739188a9f38959188a9f15649188a9f11869188a72f8659188a72f8029188a72f4879188a72f4249188a72d4e39188a72d0fc9188a72cd789188a72cd159188a7175ad9188a7171cf9188a714ac09188a622f909188a622bb29188a62088a9188a6204a39188a607ffc9188a5bf7d49188a5b770d9188a59f4559188a06a5f49188a067ee5918853e432191884aae21391884aade2c918847ea1ec918847d1b56918847d1b4d918847d176f918847cf06091883dc47419187630a61d91876308358918763082f591876307f7191876307f0e91876305c4991876305862918762efcc2918762efc5f918762ef8db918762ef878918762ef4f4918762ef491918762ed5b3918762ed1cc918762ece48918762ecde5918762ea739918762d47b2918762d20a3918762bc11c918762b9a0d918761fddab918761fdd48918761fbae6918761fba83918761fba20918761fb6ff918761fb69c918761fb639918761f93d7918761f9374918761f8ff0918761f8f8d918761e3450918761e33ed918761e3069918761e3006918761e2c82918761e2c1f918761e0d41918761e0cde918761e095a918761e08f7918761e0573918761e0510918761de632918761de24b918761c82c4918761c7edd918761c5bb5918760ef211918760ef1ae918760eee2a918760eedc7918760ecb02918760ec71b918760d408591875c8bf3691875c8bb4f91875c8988a91875c894a391875c711f491875c70e0d91875980f9e9187597ecd99187597e8f2918759666439187596625c9187587472c918758746c99187587246791875872404918758720809187587201d9187586fd589187586f97191875859dd1,
  0x9189727fcf69189727da319189727d64a91897267a3e918972653929189717386b91897173862918971734849189717347b9189717309d9189715b1cc9189715b1c39189715ade591897142b2d91896f72d5791896f7297091896f7258991896f5a6b891896f5a2da91896f5a2d191896f59ef391896f57bcb91896f577e491896e4d80d918968e0b31918965e96d8918965e92f1918965d1042918965d1039918965d0c5b91893e3d8cb918934cc8eb918933c00709189199db099189102d2f79189102cf109189102cb2991891014c589189101487a91891014871918910144939189101448a918910140ac9189101216b91891011d8491891011a009189101199d91890ffc5b991890ffc1db91890ffc1d291890ffbfe391890ffbdf491890ff9acc91890ff96e591890fe3d2b91890fe394d91890fe123e91890f202b791890f07c1891890f0512b91890eef70e91890eecc84918909b37d3918909b37ca918909b37c1918909b3770918909b3767918909b375e918909b33ec918909b33e3918909b3389918909b3380918909b3005918909b2fa2918909b10c4918909b10bb918909b0cdd918909b0cd4918909b08f6918909ae442918909ae05b91890982a32918909803869189096a4119189096a3ae9189096a02a91890969fc791890969c4391890969be091890967d029189096791b9189096753491890951d72918909519949189095198b918909515ad9189094f6639189094f2859189094f27c9189094ee9e918906a3c78918906a3891918906a34aa9189068b5e29189068b5d99189068b1fb9189068b1f29189068ae1491890688f3691890688b4f9189068876891890672f4391890672f3a91890672b5c91890670897918906704b0918906581f8918905974069189059701f91890596c389189057ed679189057e9899189057e9809189057e5a2918905666c8918905662ea9188ffc86f39188ffc5fe4,
  0x9199a409faf9199a3f197c9199a3f19739199a3f05f99199a2fd73d91999a682fd91999974121919999740be9199995ba8b9199986784c9199645306f91996448a8891995ff1cf091995fd9a3891995efde9891995efdab191995e0bfe49198ff56fa49197bc844329197bc81d2391975d2633391975c19ac1919532072da9191a1e4dd491914ea56dd919132359be919132080019190d2d78c8918eb759552918e56d65ae918d94f90c5918d8b8a7eb918d8a65880918d78893a6918d622724d918d6133071918d61182cc918d589b77d918d2c2c6f5918d2c2c6ec918d2c2c30e918d2c2a049918d2c29c62918d2c14056918d2c119aa918d2b1fe83918d2b1fe7a918d2b1fa9c918d2b077e4918d29041e3918d192d9b6918d192b30a918d192b2a7918d01d4f72918d01bc8dc918d01ba1cd918d00c869d918cf93d67e918ccc34876918ccbda3b7918ccbc1d21918ccbbf675918cc9a60e4918cc052996918c60dc201918b263df29918b2622e63918b2620754918b26080be918b252f00b918b1c9c2d1918b1c9c26e918b1c99bc2918b1c8152c918b1c8133d918b1c7ec2e918b1c7e850918b1c665fb918b1b8fa5f918b1b8f9fc918b1b8d350918b1b8d2ed918b1b8cf72918b1b74cba918b1b725ab918b1b723bc918b1a9911a918b1a80a7b918b132b22b918b1328b7f918b13108c7918b13104e9918b121ea1c918b11eb833918b11121aa918b1112147918b10f77e3918af659df0918ac6c514b918abd3e5b9918abc31d47918abc2f25a918ab65dea4918ab3b4f3a918ab2a86c8918ab2a82ea918ab2a5dca918ab2a5bdb918ab2a59ec918ab28d734918ab23cf6e918aa94fcc1918aa82ae1c918aa7bf725918a94ad189918a93a0917918a4355f07918a3536a57918a345a755918a3444f27918a342a1e59189d1c5b3d918979bcb8f918979743679189796e9af91897867af5918972800dd918972800d4,
  0x91aa96c74e391aa96bf41c91aa907969691aa86f278991aa86f272691aa86f23a291aa86f233f91aa86f007a91aa86efc9391aa86eae1291aa86da0f391aa86da0ea91aa86d9d0c91aa86d79e491aa86d79db91aa86d75fd91aa86d00d091aa8415c8291aa830941091aa312e9ce91aa3113c8c91aa2e598a191aa2e4120291aa2e28bc691aa2d4d02f91aa2d3499091aa2d1c8d091aa2d1c4e991aa2d1c10291aa2d0423191aa2d03e4a91aa2cebb9291aa24d06cf91aa24d02e891aa24cff0191aa24b803091aa24b7c4991aa24b7b8391aa249f99191aa23c35c991aa23ab31191aa229ea9f91a9cf13e4191a9cefb7a291a9ce075cf91a9cdeef3091a9c87f94d91a9c83659491a9c83658b91a9c8361ad91a9c833e8591a9c833e7c91a9c833a9e91a81631b9291a7b6b5e7d91a7ad4798a91a73f4bb2c91a6dff013c91a6dfeda2d91a6cd45d8a91a66de845991a66de7c9491a66de7c8b91a66de78ad91a60ec9a6b91a60ec9a0891a60e8a36391a60e8a35a91a60e89b9e91a60e89b9591a60e89b8c91a60e897b791a60e897ae91a60e893d091a5fa9b3bd91a5fa82d2791a5fa6ae4d91a5fa6a69191a5f940f3891a5f94077c91a5f93e82991a5f93e06d91a5f8829e191a5f88221391a5f869b7d91a5f831fb791a5f8317fb91a254f063091a2354a25491a13707c02919f68fc2ad919f68fc2a4919f68f9b9e919f680806e919f254a612919dbd14a41919dbcfc40e919dbcf9cff919dbce16cc919dbc081cf919dbbed48d919db695fd6919db372d8f919db35804d919db27ebb3919db27eb50919db26651d919db263e71919db263e0e919db24b7db919db1722de919db15759c919d7d5d912919d7d5b266919d7d5b203919d7822f6d919d6a34546919d5737f3a919d5320ab4919be9ab9a1919be009c8c919be00757d919bd4fb18f919b1119bd1919a034fa729199c9fd9c29199bf501739199bf4fd8c,
  0x91ae4081cd491ae4081ccb91ae40818ed91ae3dbff7291ae3da7cba91ae3cb370091ae3c9b44891adf3d069691adf3b805a91adf3b7ff791adf18ce2991adf17478a91adeae063591adeae024e91adeadfe6791adeac7f9f91adeac7f9691adeac7bb891adeac7baf91adeac77d191ade803f7891ade803b9191ade8037aa91ade7edbf891ade7ed81a91ade7eb8d991ade7eb4f291ade7eb16e91ade7eb10b91ade7d2eb691ade6f770691ade6f731f91ade6f6f3891ade6e138691ade6df06791ade6dec8091ade6de89991ade6c63f291ade6ae13a91ade65ff5a91ade159e1591ade14185791ade14183c91ade1417f491ade1417d991ade14108991ade14102691ade140ca291ade140c3f91ade13f14891ade13f0e591ade13e97a91ade13e91791ade13e59391ade13e53091ade13ca3991ade13c26b91ade13be8491ade1291b891ade1289f391ade1289ea91ade12860c91ade126aa991ade1262e491ade1262db91ade125efd91ade12439a91ade123bd591ade123bcc91ade1237ee91ad948d32a91ad948ac1b91ad880c15391ad81e2f8a91ad81e087b91ad6ed0a5a91ad6e4f31691ad6c33ac091ad6bf439d91ac977264691ac44685f591ac446820e91ac444ffc291ac444fbdb91ac444f7f491ac444d8b391ac444d4cc91ac444d0e591ac435bd8391ac435b99c91ac3de9b8a91ac3de97a391ac3ac694391ac3ac655c91ac3ac423491ac3ac3e4d91ac39d270491ac39d231d91ac39ba0d191ac39b9cea91ac39b9afb91ac39b79c291ac39b77d391ac39b75db91ac39b73ec91ac38c5e9291ac38c5aab91ac33e622e91ac313d2c491ac304908591ac3030a5291ac2f3c81391ac2f241e091abda40cba91abd48aa2d91abd0b531391abd0b4b4e91abcfde58891abcfc5ef291abcfc090f91abcfa833f91abc5e9df191abb3e396591aaf86f2d291aa9a4e7e691aa992987291aa99111d391aa96df79b,
  0x91b05b59fa391b05b59bbc91b056f461c91b056f423591b053e9a6b91b053e968491b053d13d591b053d0fee91b05398c6c91b052dd1f991b052dd19691b052dce1291b052dcdaf91b052c4b6391b052c477c91b052c245491b052c206d91b052a984b91b051d098791b051d092491b051d05a091b051d053d91b051b82f191b051b7f0a91b051b5be291b050c40b291b050c3ccb91b04953b7a91b0493b4e491b0484730891b048472a591b0482ec7291b0079e28c91affdfc5d191affdf9ae491affd0839b91affcd26bc91aff48b58e91aff472f5291aff37ed1c91aff3666e091aff3641c991aff363deb91aff363de291aff34bb3391aff34b74c91aff2724aa91afed92c2491af84171da91af83feb3b91af18ceebe91aeb34140a91aeb28c89491aeb23436791aeb21c49691aeb21bcc891aeb203df791aeaef356d91aea03d09791aea01601c91aea01601391aea01600a91aea01397091aea01396791ae9ffd9e091ae9ffd9d791ae9ffb2d191ae9ffb2c891ae8a6d94a91ae53fb9aa91ae53fb95091ae53fb94791ae53fb1dc91ae53fb18291ae53fb17991ae53fad9b91ae53cac6c91ae53cac1291ae53cac0991ae532e79591ae53160f691ae52d6a3691ae52d626891ae52be39791ae52a5cf891ae50d288991ae50ba1ea91ae503b8ab91ae4fadb0d91ae4fad72691ae4f9546e91ae4a6f4ba91ae4a6f0d391ae4a2609591ae4a25cae91ae47499d891ae47495f191ae474920a91ae473133991ae4730f5291ae463d16691ae463cd7f91ae463c99891ae4624ac791ae46246e091ae40b7f1491ae40b7f0b91ae40b586891ae409f93b91ae409f8d891ae409f18891ae409f12591ae409eda191ae409ed3e91ae409d22c91ae409d1c991ae409ca7991ae409ca1691ae409c69291ae409c62f91ae409a36a91ae4099f8391ae4086af291ae4086ae991ae408670b91ae40843e391ae40843da91ae4083ffc,
  0x924f5b8ee09924f5a9abca924bac786e2924383dc32b92431a009da924175710d69241756e9c7923f6ad1899923f69dfd69923f69dd65a923f6053fe492393495dbe922ae23b09b922a785f74a922a785f3639229c5f3c409229406d9dc92265af1017921f8d9366d921c34b30be921b90eed06921b90ee91f921a2a2e5c3921a2a15f2d921a2921d51921a202127d921a1f986d292187b1ed5e9213be4fea891fced0ebad91fc8dc914d91fc2e836ed91d73b07bf291d73b0742491d6dba9af391d6dba73e491d53409b4b91d3815aa2591d321fc92f91cfa67bffb91cb4f5b3c291cb4f4068091cb4d0f53f91c2c2f8cfc91c29cfca5491c2639abfd91be6fec73291be49663e291ba2c9dccf91b9df39cb791b9cd3fbd091b68e71f4091b68e598aa91b685dac2291b684ce34d91b684b5cae91b672f16ae91b626951c291b626949f491b6267cb2391b61395cbe91b6139361291b613935af91b61392e5691b61392df391b5c62a7ee91b5c61214f91b4208dbf591b416d138d91b415f7d0491b2d4c598b91b2d4ad2ec91b2767410791b2756788c91b26ce83dc91b26be08b991b26be04db91b26bdbb6a91b26bdb78391b26bc822391b26bc34cb91b269c29c091b269c25d991b269aa32191b2606ee8b91b2603934191b237cc73991b20a7cf6091b20a7cb7991b20a7c79291b20a648c191b20a644da91b20957a1691b2090f1ee91b203d26ad91b203d22c691b200f38e191b200f34fa91b200db24291b1a4745ae91b1a197b0a91b06a06b4c91b05d730ea91b05d7308791b05d72d0391b05d72ca091b05d5aa5491b05d5a66d91b05d5a28691b05d5834591b05d57f5e91b05d57bda91b05d57b7791b05d3f54491b05d3f35591b05d3ce3591b05d3cc4691b05d2461391b05c6687891b05c6681591b05c6649191b05c6642e91b05c4e1e291b05c4ddfb91b05c4da1491b05c4bad391b05c4b6ec91b05c4b305,
  0x92cb1cf387592cb1cf116692cb1cf0d8892cb1be48f492ca9f6d54692ca96c224592ca96bfa7092ca8d53d5292ca37974c492c7668500092c76684c1992c76590dc192c765909da92c76575c9892c6a52981f92c67ec3fc292c3aa398b292c3a0e0eab92c3a0b023392c34aaaa7e92bff08ceb392ad90c728a92ac083a03792ac081f2f592abfeae31592ab3331ba192a9f586ced92a9194fde892a7e58b1e492a70622d2b92a645f6c3a92a644e7cb992a5d1e8adc92a586aa2d192a55e96ab192a4f6d6e6392a225c6c0192a225c681a92a13187d0192a0d33647d929e6b2602f929e6b25c48929e0bc8317929244121c39291b2d1ef89291b2d1b119282f7b198a9282f7b15ac927d36d9611927d35ccf8e927d35b4cd6927d1b7b009927ce18dab7927cd77b8f9927cd6f77e8927cd66f276927cd66ee8f927cd57ac59927cd5629a1927cd5625ba927cd1aa543927ccd6e550927c833c233927c78a6342927c6f04690927c6e10451927928d4ebf927928bc82092791d4b1d092791722394927913c1f389278d318eb39278c921a9a9278c882fc29278bfd510e9278bee13109278bded0d19278bdeccf39278b463e9c9278b463e399278b463a5b9278b3f5cb892785f9b84d927855f9b9b9274fe87da29274fe87d3f9274fab74a69274a6e34d79274a5d681b92749b593a792714e64a2292714e649bf92708dd89e2926a4b571d89268aa4009c9266f120f779266324c6e39264a09bb59925ba0e9c8e9257972da0f925796bfc6c925738dc5d59253dd810109253dd1307e9253dc1f2269253d74e1a89253d303b9c925388d14a192537f2f7ef92537e3b5b092537e22f1a9253770898c925374998fe925373a56bf92536d7f37092531fd1ae0925314479b0924fc5831d7924fc47651b924fbe43905924fbd5bff0924fb9f90a7924fb4ba286924fb4ba097924fb4b9ea8924f9f8e894924f6624cfa924f6530abb,
  0x92f90afaf0c92f8fbd40e092f8fac780b92f8f9100b992f8f8f7a2392f76884ccb92f7686beca92f768697bb92f76790e7392f76790a8c92f7677845992f767783f692f7675cee692f75ee284b92f75deedda92f75dd5fd992f75dd5f7692f75ce256892f75ce250592f6fe908fd92f5b49809492f5b497cad92f55f0c5ef92f55be6b7092f5558373e92f5558335792f55582fd392f55582f7092f5554b0a492f5554acbd92f5554a8d692f5553a37c92f55539f9e92f55539f9592f55539bb792f55539bae92f555397d092f552eb5b092f552eb1d292f551696a292f551692bb92f5413350e92f5413312792f5411ae6f92f5411aa9192f53e56e5192f53e56a6a92f53e3e7b292f537a76ba92f07b5565e92f06738fc292f067387fd92f05daf94392e8eca244692e8eab9fc892e8e0248a592e8d58e9b492e8ab00f5892e880c67a692e87818d3392e0739373792dc1363c5192d8cc2d24292d8c288e8192d859b725292d856c73e392d856ac63e92d846a9fe492d8469194e92d843b529a92d8439cbfb92d830a1dce92d82f7d3cd92d7eddfc6e92d7e74beee92d7e74bee592d7e73384f92d7e45719b92d7e43eafc92d78e81f5692d55ecc02b92d4a00fef392d49efe81292d49d1b1b292d49d1a9e492d49d02b1392d48cfd20792d4343326f92d4340002392d42ac2a5492d42ac266d92d42aaa3be92d42aaa3b592d42aa9fd792d42a91d2892d42a91d1f92d42a9194192d429b5dfb92d3d4d555792d3cb4c2bf92d3cb33c2992d2e96f9f992d2e86318792d2e682b2d92d2e68235f92d2dbe7c9292d0d350be692d0d35080892d07a8687092d073f2af092d073f2ae792d073f270992d073da45192d01b28b5892d014c4bdd92d0109017a92d0008db8392cffea570e92cffea532792cffe8d07892cffe8d06f92cffe8cc9192cffe749d992ceb953b8192cc5b181de92cb278976692cb267a7e592cb1dffd09,
  0x92fd8de3e4892fd8de3a6a92fd8d07f2492fd8cd4c7592fd8736ef292fd87347e392fd317aaae92fd317a6c792fd316240f92fd2eb670392fd2e9e06492fd2e9e00192fd2e9dc8692fd2e9dc2392fd2e9b57792fd2e9b51492fd2e85d4992fd2e8596b92fd2e8325c92fd2d9178f92fd2d8eca292fd27d8df392fd27d66e492fd2514d6992fd24fc6d392fd24fa02792fd24084f792fcd2659ed92fccf589eb92fccf5898892fccf4034c92fccf402f292fccf402e992fccf3ff6e92fccf3ff0b92fccf3d85f92fcce4c11692fcce33a7792fcce30f8a92fcc87acf492fb8e2322292fb8b18e3f92fb8b18ddc92fb8afd8cc92fb8a0c56a92fb8a0c50792fb89f105a92fb89f0ff792fb818f7c092fb81742b092fb815bc1a92fb8082f4e92fb8082eeb92fb806a0ea92fb8067a3e92fb80679db92fb804f34592fb7f7667992fb7f7661692fb7f5b16992fb7f5b10692fb76f98cf92fb75ecffa92fb2124a7192fb179b3f292fb168eb1d92fa4029c2592fa3f3792792fa36a293192fa2d1969992fa2d017bf92f9d77556792f9d77518092f9d74483292f9d41efa292f9cdbbd6892f9cdbbd5f92f9cdbb59a92f9cdb8eee92f9cda372392f9cda36c992f9cda36c092f9cd8b08d92f9cd8a4f392f9cd8897e92f9cd87de492f977ce0af92f977cdcc892f974f166592f974f160292f974f128792f974f122492f974ef2e392f974eeefc92f974eeb7892f974eeb1592f974be41992f974a616192f973e4d9092f973e49b292f973e22a392f973c9dfc92f973b1b4492f9736125592f96a593f292f96a5900b92f918b8fee92f915abfec92f9159394d92f915938ea92f9159356f92f9159350c92f91590e6092f9148707892f9148458b92f90f3013d92f90f2fd5692f90f2f9d292f90f2f96f92f90ee6d7b92f90ee699492f90ee65ad92f90ece6dc92f90ece2fe92f90ece2f592f90ecdf1792f90afb6da92f90afb2f3,
  0x931e4f8c316931e4f89fee931e4f89fe5931e4f89c07931e4bd4434931e4bd404d931e4ac7bc2931e4ac77db931ca8367f5931ca836027931ca81aefe931c9da0904931c9da0136931af56c3b7931af56bfd0931af569d0b931af569924931af556493931af55648a931af5560ac931af551675931af55166c931af55128e931a9638207931a95f8b59931a95f839d931a95f8394931a95f838b931a95f7fb6931a95f7fad931a95f7bcf931a82fe4fa931a82fdd35931a82e569f931a820a2c4931a8209af6931a820744a931a81f1460931a81eedb4931a81d671e931a7ff11e0931a7ff0a129316c8d03b79315aa42e66931595178529315942361c93159423613931244684fe9312426a15c931239ed34f931239d260d931204c9a029311e5252079311e4f44d29311e30c05d9311da8f2509311da76c809311da745179311da5e5ea9311d9802d89311d88e80b9311d87616c9311d1f9e7c9311d0119fe9311cff936893117b18b8a9311729bd7d930e2b787ae930e20e28bd930dc1847c7930db6ee8d69305c2e8b3f930212c8a7a9301b3830239301b38301a9301b3828559301b36a9849301b36a97b9301a099aa6930154227b293015421fe493015330ce5930153305209301512f688930147c1195930147a63f09301478dd5a9300e84aa009300e82fc5b92ffa4083c192ffa2fbb4f92ffa2fbaec92fe0bf740292fe012b38e92fe00e2b6692fdf9d5e5692fdf04f33092fda2f283c92fd9aab1f592fd9aaae1792fd9983b2192fd979de1592fd978577692fd978539892fd97830d392fd9782cec92fd976aa3492fd974fa3d92fd970721592fd96915a392fd9678f0492fd965b67292fd912b7bb92fd912b75892fd912b6f592fd912b69292fd9121f6692fd9121f5d92fd9121b7f92fd90f123192fd90c050e92fd90c012792fd8e14b7d92fd8e1479692fd8dfc4e792fd8dfc4de92fd8dfc10092fd8de3e51,
  0x932268aaa6a932268aa683932268971f2932268971e993226896e0b93226894ae393226894ada932268946fc932268923d4932268923cb93226891fed932264c4184932264c3d9d9322099ab4b9322099a7649322098e7949322098e7319322098e6ce9322095178993220951726932209513a29322095133f9322094f07a9322094ec93932209390f3932209390ea93220938d0c932209369e4932209369db932209365fd9321f5bb4069321f5a2d679321f5636a79321f5635e19321f362b9c9321f34a4fd9321ec170459321295e6979320cee123a9320cbd71db9320cbd6a0d9320cbbbccb9320cbbbc689320cbbb8e49320cbbb8819320cba0f269320caca9699320caca9069320caca19b9320caca1389320caaf3f69320caaf00f9320c5583269320c557f3f9320c557b589320c24db5c9320c23264c9320c2322659320c1412ea9320c1412879320c140b1c9320c140ab99320c1284e99320c1281029320c125dda9320c125d779320c1259f39320c1259909320c10d7449320c091cc79320c034a789320c034a159320c0342aa9320c0342479320c0195059320b88e2289320b7b7c6b9320b7b749d9320b79ee6a9320b6ab3f99320b6ab3969320b6aac2b9320b6aabc89320b675144932061ca3ea932061c78fd93205840d6b9320582372b932057d373c932057d33559320574cf1c932056c6eca932056c6ae393204e4a0bd93204d3d84b93204d3d464932043b41cc931f1e2dc1b931f183357f931f17e7e95931f17e7aae931f0e60f25931f0e60ba1931f0e60b3e931f0e5e492931f0e488e9931f0e4850b931f0e461da931f0e45dfc931eac3e700931e59773e4931e5977381931e5651902931e555d6cc931e5545090931e4fee14c931e4fee0e9931e4fa4d93931e4fa4d8a931e4fa4d30931e4fa4d27931e4fa49ac931e4fa4949931e4fa2684931e4fa267b931e4fa229d931e4f8c6fd931e4f8c6f4,
  0x9322db20d729322db20d699322db201d89322db1fdf19322d8410259322d1e9bba9322d1e9b579322d1e9af49322d1e9a919322d1e9a2e9322d1dff759322d1dfb979322d1d94b99322d1d6e169322d1d6e0d9322d1d6db39322d1d6daa9322d1d3fa59322d1d3f429322d1d3edf9322d1ad6e69322d1acf189322d1950479322d1948949322d1944ad9322d1940c69322d17c9a89322d17c1fe9322d17c1f59322d17be179322d17be0e9322d17ba309322ceb81749322ceb7d8d9322ceb79a69322cdab9029322cdab51b9322cdab1349322cd92c8d9322cd7a9d59322c86053b9322c8604d89322c8604759322c8604129322c8267139322c82670a9322c8240679322c80e13a9322c80e0d79322c80d9249322c80d5a09322c80d53d9322c80ba2b9322c80b9c89322c80b2159322c80ae919322c80ae2e9322c8087829322c7f52e89322c7f4f0a9322c7f2bd99322c7f27fb9322c7f04ca9322c7f00ec9322c421e9c932278e2f26932277d66b49322728bd169322728bd0d9322728babb9322728ba589322728b9f59322728b9929322728b92f9322724ee349322724ea4d9322724e6669322724745a932272470739322723679e93227236795932272363b7932272363ae93227235fd09322721e0ff9322721e0f69322721dd219322721dd189322721d93a93226f7271493226f7232d93226f5c3f793226f5c39493226f5c01993226f5bfb693226f5a07593226f59c8e93226f5996d93226f5990a93226f598a793226f4165293226e65ea293226e65abb93226e656d493226e4fb8593226e4fb2293226e4f74493226e4d80393226e4d41c93226e4d09893226e4d03593226d432b0932268c8614932268c860b932268c5f68932268bc323932268b003b932268affd8932268af888932268af825932268af4a1932268af43e932268ad92c932268ad8c9932268ad179932268ad116932268acd92932268acd2f,
  0x9349c94bfcc9348091e9319348091e8ce9348091e86b9348091e808934808c92249347a96b12e9347a96b1259347a96ad4793474a0d02f93437c725c393437c59f2d933b3ed2ea9933b3eb8167933b3cb9dc5933725c8417932e66a84b6932afa5fead932aa16f668932aa156fc9932a9b01dae932a4211569932a41f8eca9327539c63b9327528fd669326f43e53c9326f13115c9326f130d759326ea8690c9326e7dd68a932695134fd93269510884932693ec20793269208bb09326920611d932691f0511932691eda7e932691eb6fc932691eb315932691eaf2e932691d305d932691d2c76932690de6bc93268b40eac93268b40ac593268b2881693268b2880d93268b2842f9326887f5289326887f14a9326887ce859326887ca9e932688647ef932688647e6932688644089326884c15093268772cb6932687728d893262be2dad93262bca717932629066f093262906309932629062a6932628ee051932627f9a349324e7ebccc9324e4e15029324e4e149f9324e4c675d9324e4c63d99324e4c63769324e4ab6349324e3d4c909324e3d4c2d9324e3d4bca9324e3b9eeb9324e3b9e889324e3b9b049324e3b9aa19324e39f1469324e39ed5f9324db57e839324da4b6119324da4b5ae9324da3086c9324d93ed3c9324d93ecd99324d923ffa9324d923f979324888dfb49324834f38b93247f04b2d93247f0474693247ad23f293247aba13a93246fd157593246647ef69323ad2010f9323a37c51c9323a37bd4e93239a0dbdf93233abe52893233a926fb93233a7ee7a93233a7ee7193233a7ee6893233a7a05c9323399fc2f9323398ac95932339725f693233134f0c93233134ea99323310b017932330daaa7932330d9f0d93232e185f59323278481b93232784812932327848099323276c1d693232769ac7932324e51cc9322db6a14f9322db6a1469322db6959a9322db604299322db394119322db39408,
  0x94b433fbd0c94b37fee10a94b375581b694b33ce077394b3208f83494afd1cac8694afc6288a794af0784da2949ffd893a2949f3f0c8c7949f028772d949be38a2ea949b844488a949b195c27d949b195c21a949b19414d8949b0fd2f82949af33681e949ab074b0894990be306894990be3005949902599e99499014d1149497aed82c694974f7a1c79496f6c81099496f6c80a69496f5bb8349496f01c0c89496f01b9159496f01b52e9496f0143e89496f0140019496ed3fa269496ed3f2589496ed3ee719496ed273879496ed26bb9948f1da42f7948e3ece54d948a25c3abb948a1c831749475a8d6c1a9475a8bc57d9475a8bbdaf94728129cf1947280381c1947220d79bc94721ed95b7946d964dc03946d964d81c9449266f6b49444880113d944488010da94448618c5c9443c7b29939443bda27799443b43179994433fcba3294433fcb64b9440ce5473e943b8ae983f943b2b8b749941e7cf54ec941ab9c6de5941ab9c6d1f941a6d74076941a640347d941a5a8138e9412e727f909411bdefa3193f15f5a5a193f1583d52693f0eb017dc93ed464faac93ed3f32a9493ece722ac993ecdd80e1793e8c47632293c8a0a32f493752607bc89374f28d1869374c6a9ac9936cea3f82f9367dfd1ff09367d56fca59367d55760f93505683d90934de256a5e934c9cd9aa0934c9350fd6934c9350808934c814ac10934c3d94040934c3d7c556934c3526830934c34ff80f934c34e7170934c340b576934c340ada8934c33f2ed7934c33f2709934c21ecb11934bd5c8731934bd5a1710934bd589071934bcc5494c934bcc548e9934bcc54886934bcc54823934bc2cb330934bc2cb2cd934bc2cb26a934bc2cb207934bc28ea12934bc2763f1934bc275c23934bc273ce2934bc273514934b6cf684d934b6cf67ea934b6cf6787934b6cf6724934b63182f2934b6317b24934b6315be3934b6315415934b03ba1f3,
  0x9600b7dfae095ff0feae4295e6803f8c895e13f918b395e122ed09195e1202b8a295e1202b83f95e0c09849395b84526b21958ac8e291d956d055075f95690f3d7e4953f2830d21953d32a79e4953d291e365953b75dc5a29519f208bfa9519e7729229512872e8ce95127b89e4395019d8171794ed7a23daf94ece75eac294e99f1239d94e032acfca94dd588a72f94dd5887c4294dd432bb5494dd38e186694dbe8369ad94d8ac9f7ca94d8a2fdeff94d8a209cc094d8393dabe94d4a7ce87f94c4bf57a8994c4bf3f7d194c4bf3f3f394c47b3e31594c44fc102a94c44fbe91b94c44cff6af94c44ce496d94c3eb8852f94c2669d25b94c2659098694c24a0396894c247ea8e794c125556c694c12554ef894c11bcc04794c11b9b3cf94c108b940f94c0c60fc6694c0c60f49894c0bc865e794c0bb616d694c0a95b31094c0a95a75b94c0a64cff794c0a634d3f94c05ca625294c05090f9a94c04a39acc94c04a39a6994c04a39a0694c049fd21194c049e442294c049e1d1394c0472ce9f94c0472ce3c94c04707d0294c045fb49094c01fbdbc394bfeadb9cd94bfeadb96a94bfeadb90794bfea8632394bfea83c1494bf8b2822494be4ca140494be4317d8594be420b51394be300508794bdcf142e694bdce227b694bdc58ac6794bca2f985c94bc908d0cd94bc908d06a94bc908d00794bc9037a2394bc30d992d94bc30d992494bc30d954694bbd17b82e94b9b517d2494b801c556c94b7397f58494b7394ee8894b7394e6cc94b7393603694b65d4d87294b44b0f79e94b44a1b5c294b44a1b55f94b44a02f2c94b44a0081d94b434eff4b
  ] : List ℕ).foldr (fun a b => Nat.lor a (Nat.shiftLeft b 5632)) 0)

def slot (i : ℕ) : ℕ := Nat.land (Nat.shiftRight book (Nat.mul i 44)) 17592186044415
def listed (x : ℕ) : Prop := ∃ i < 13421, slot i = x

def findSlot (x : ℕ) : ℕ :=
  let rec find : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | k+1,l,h =>
    let m := (l+h)/2
    if slot m < x then find k (m+1) h else find k l m
  find 15 0 13421

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

/-- Untrusted generation of witnesses. Only the checker's output is used in proofs. -/
def bitsBelow (s cap : Nat) : List Nat :=
  let rec go : Nat → Nat → List Nat → List Nat
  | 0, _, l => l
  | j+1, t, l =>
    if t==0 then l else
    let b := Nat.log2 t
    go j (t - (1 <<< b)) (b::l)
  go cap s []

def pCuts : List Nat := [3,8,2,9,1,10,0,11,4,5,6,7]
def qCuts : List Nat := [3,4,2,5,1,6,0,7,8,9,10,11]

def den (d : ℕ) := Nat.pow 10 (Nat.add d 1)
def short₄ : ℕ := eval% Nat.land normed4 (low 15000)
def consult (z : ℕ) : Bool :=
  let i := Nat.div z 9
  let w := if Nat.ble i 14999 then short₄ else normed4
  Nat.beq (Nat.land (Nat.shiftRight w i) 1) 0

def pairHint (x : ℕ) : ℕ := Id.run do
  for p in pCuts do
    let y := foldD (den p) x
    for q in qCuts do
      let z := foldD (den q) y
      if z < 10600000 && consult z then return p+16*q
  return 256 + findSlot x

def restored (v k : ℕ) := Nat.add (Nat.mul 9999999 k) v
def rowKs (v : ℕ) := bitsBelow (row v) 1031001
def seedsIn (l h : ℕ) :=
  (bitsBelow (Nat.land (Nat.shiftRight raw5 l) (low (h-l))) (h-l)).map (· + l)

def line (v : ℕ) : ℕ × ℕ × ℕ :=
  let l := rowKs v
  let p := l.foldl (fun a k => (a <<< 36) + (pairHint (restored v k) <<< 20) + k) 0
  (v, l.length, p)

def gen (l h : ℕ) := (seedsIn l h).map line

/-- Each record gives a position and either two further cuts or a table index. -/
def checked (v k code : ℕ) :=
  let x := restored v k
  if Nat.ble code 255 then
    let z := foldD (den (Nat.div code 16)) (foldD (den (Nat.mod code 16)) x)
    Nat.ble z 10599999 && consult z
  else
    let i := Nat.sub code 256
    Nat.ble i 13420 && Nat.beq (slot i) x

def rmask (v : ℕ) : ℕ → ℕ → ℕ
| 0, _ => 0
| j+1,c =>
  let k := Nat.land c 1048575
  let d := Nat.land (Nat.shiftRight c 20) 65535
  let s := rmask v j (Nat.shiftRight c 36)
  if checked v k d then Nat.lor (Nat.shiftLeft 1 k) s else s

def vmask (l : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
| [] => 0
| (v,n,c)::more =>
  let z := vmask l more
  if Nat.ble l v && Nat.beq (row v) (rmask v n c) then
    Nat.lor (Nat.shiftLeft 1 (Nat.sub v l)) z
  else z

def valid (l h : ℕ) (cert : List (ℕ × ℕ × ℕ)) :=
  Nat.beq (Nat.land (Nat.shiftRight raw5 l) (low (Nat.sub h l))) (vmask l cert)

theorem hit_nz {i m : ℕ} (hh : hit m i) :
    Nat.beq (Nat.land (Nat.shiftRight m i) 1) 0 ≠ true := by
  intro h
  have ht : hit (Nat.land (Nat.shiftRight m i) 1) 0 := meet (pull hh _ (by simp)) (by rfl)
  rw [Nat.beq_eq.mp h] at ht
  exact Bool.false_ne_true ht

noncomputable def short₄_eq_p : PLift (Nat.beq (Nat.land normed4 (low 15000)) short₄ = true) := ⟨by decide +kernel⟩

theorem consult_false {z : ℕ} (hz : z ≤ 10599999) (hr : z%9=1) (hh : hard 4 z) :
    consult z ≠ true := by
  have h : hit normed4 (z/9) := normed4_spec_p.down _ (by omega) (fun _ => hr) hh
  unfold consult
  dsimp only
  split
  · rename_i he
    apply hit_nz
    rw [← Nat.beq_eq.mp short₄_eq_p.down]
    exact meet h (low_iff.mpr (Nat.lt_succ_of_le (Nat.ble_eq.mp he)))
  · exact hit_nz h

theorem den_decimal (d : ℕ) : decimal (den d) := ⟨d+1, Nat.zero_lt_succ _, rfl⟩

theorem den_mod (d : ℕ) : den d % 9 = 1 := by
  change 10^(d+1)%9=1
  rw [Nat.pow_mod, show 10%9=1 by rfl, one_pow]
  rfl

theorem check_sound {v k c : ℕ} (h : checked v k c = true) (hr : restored v k%9 = 1)
    (hh : hard 6 (restored v k)) : listed (restored v k) := by
  unfold checked at h
  dsimp only at h
  split at h
  · rw [Bool.and_eq_true] at h
    have ht := hard_fold (hard_fold hh (den_decimal (Nat.mod c 16))) (den_decimal (Nat.div c 16))
    have he := (folded_nine (den_mod (Nat.mod c 16))).trans hr
    exact False.elim (consult_false (Nat.ble_eq.mp h.1)
      ((folded_nine (den_mod (Nat.div c 16))).trans he) ht h.2)
  · rw [Bool.and_eq_true] at h
    exact ⟨_, Nat.lt_succ_of_le (Nat.ble_eq.mp h.1), Nat.beq_eq.mp h.2⟩

theorem zero_bit {i : ℕ} (h : hit 0 i) : False :=
  Bool.false_ne_true ((Nat.testBit_lt_two_pow (show 0 < 2^i by positivity)).symm.trans h)

theorem one_bit {i k s : ℕ} (h : hit (Nat.lor (Nat.shiftLeft 1 k) s) i) : i=k ∨ hit s i := by
  rw [hit,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true] at h
  rcases h with h|h
  · change ((1 : ℕ) <<< k).testBit i = true at h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    left
    by_contra he
    have ht : 1 < 2^(i-k) := one_lt_pow₀ (by decide) (by omega)
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow ht).symm.trans h.2)
  · exact Or.inr h

theorem mask_sound {v k c n : ℕ} (h : hit (rmask v n c) k)
    (hr : restored v k % 9 = 1) (hh : hard 6 (restored v k)) : listed (restored v k) := by
  induction n generalizing c with
  | zero => exact (zero_bit h).elim
  | succ n ih =>
    rw [rmask] at h
    split at h
    · rename_i e
      rcases one_bit h with rfl | h
      · exact check_sound e hr hh
      · exact ih h
    · exact ih h

theorem vmask_sound {l v : ℕ} {t : List (ℕ × ℕ × ℕ)} (hl : l ≤ v)
    (h : hit (vmask l t) (v-l)) : ∃ n c, row v = rmask v n c := by
  induction t with
  | nil => exact (zero_bit h).elim
  | cons p t ih =>
    obtain ⟨w,n,c⟩ := p
    rw [vmask] at h
    split at h
    · rename_i e
      rw [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at e
      rcases one_bit h with ha|hb
      · change v-l=w-l at ha
        have : v=w := by omega
        exact ⟨n,c,this.symm ▸ e.2⟩
      · exact ih hb
    · exact ih h

def Region (l h : ℕ) : Prop := ∀ x ≤ 10310000000000, hard 6 x →
    l ≤ foldD 10000000 x → foldD 10000000 x < h → listed x

theorem region {l h : ℕ} {t : List (ℕ × ℕ × ℕ)} (hc : valid l h t = true) : Region l h := by
  intro x hx hh hl ht
  let v := foldD 10000000 x
  obtain ⟨hr,-,hv⟩ := origin hx hh
  have hs : hit (vmask l t) (v-l) := by
    rw [← Nat.beq_eq.mp hc]
    change hit (Nat.land (Nat.shiftRight raw5 l) (low (h-l))) (foldD 10000000 x-l)
    exact meet (pull hv _ (by omega)) (low_iff.mpr (by omega))
  obtain ⟨n,c,e⟩ := vmask_sound hl hs
  have hk := row_ok hx hh
  rw [e] at hk
  have he : restored (foldD 10000000 x) (x/10000000) = x := by
    change 9999999*(x/10000000)+(x/10000000+x%10000000)=x
    omega
  exact he ▸ mask_sound hk (by rwa [he]) (by rwa [he])

noncomputable def combineP {l m h : ℕ} (a : PLift (Region l m)) (b : PLift (Region m h)) : PLift (Region l h) :=
  ⟨fun x hx hh hl ht => if h : foldD 10000000 x < m then a.down x hx hh hl h else b.down x hx hh (Nat.le_of_not_lt h) ht⟩

theorem combine {l m h : ℕ} (a : Region l m) (b : Region m h) : Region l h := by
  intro x hx hh hl ht
  rcases lt_or_ge (foldD 10000000 x) m with h|h
  · exact a x hx hh hl h
  · exact b x hx hh h ht

theorem cover_book (h : Region 0 11031000) {x : ℕ} (hx : x ≤ 10310000000000)
    (hh : hard 6 x) : listed x := h _ hx hh (Nat.zero_le _) (origin hx hh).2.1

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

set_option maxHeartbeats 20000000 in
noncomputable def Band0 : PLift (Region 0 3028258) := ⟨region (t := eval% gen 0 3028258) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band1 : PLift (Region 3028258 3115270) := ⟨region (t := eval% gen 3028258 3115270) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band2 : PLift (Region 3115270 3128257) := ⟨region (t := eval% gen 3115270 3128257) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band3 : PLift (Region 3128257 3168019) := ⟨region (t := eval% gen 3128257 3168019) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band4 : PLift (Region 3168019 3235051) := ⟨region (t := eval% gen 3168019 3235051) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band5 : PLift (Region 3235051 3267019) := ⟨region (t := eval% gen 3235051 3267019) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band6 : PLift (Region 3267019 3334051) := ⟨region (t := eval% gen 3267019 3334051) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band7 : PLift (Region 3334051 3344239) := ⟨region (t := eval% gen 3334051 3344239) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band8 : PLift (Region 3344239 3367018) := ⟨region (t := eval% gen 3344239 3367018) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band9 : PLift (Region 3367018 3444040) := ⟨region (t := eval% gen 3367018 3444040) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band10 : PLift (Region 3444040 3468115) := ⟨region (t := eval% gen 3444040 3468115) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band11 : PLift (Region 3468115 3577204) := ⟨region (t := eval% gen 3468115 3577204) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band12 : PLift (Region 3577204 3718063) := ⟨region (t := eval% gen 3577204 3718063) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band13 : PLift (Region 3718063 3829744) := ⟨region (t := eval% gen 3718063 3829744) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band14 : PLift (Region 3829744 4016161) := ⟨region (t := eval% gen 3829744 4016161) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band15 : PLift (Region 4016161 4027150) := ⟨region (t := eval% gen 4016161 4027150) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band16 : PLift (Region 4027150 4037437) := ⟨region (t := eval% gen 4027150 4037437) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band17 : PLift (Region 4037437 4114072) := ⟨region (t := eval% gen 4037437 4114072) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band18 : PLift (Region 4114072 4117267) := ⟨region (t := eval% gen 4114072 4117267) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band19 : PLift (Region 4117267 4127158) := ⟨region (t := eval% gen 4117267 4127158) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band20 : PLift (Region 4127158 4138345) := ⟨region (t := eval% gen 4127158 4138345) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band21 : PLift (Region 4138345 4214161) := ⟨region (t := eval% gen 4138345 4214161) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band22 : PLift (Region 4214161 4226059) := ⟨region (t := eval% gen 4214161 4226059) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band23 : PLift (Region 4226059 4236247) := ⟨region (t := eval% gen 4226059 4236247) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band24 : PLift (Region 4236247 4256425) := ⟨region (t := eval% gen 4236247 4256425) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band25 : PLift (Region 4256425 4268404) := ⟨region (t := eval% gen 4256425 4268404) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band26 : PLift (Region 4268404 4328344) := ⟨region (t := eval% gen 4268404 4328344) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band27 : PLift (Region 4328344 4336831) := ⟨region (t := eval% gen 4328344 4336831) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band28 : PLift (Region 4336831 4355920) := ⟨region (t := eval% gen 4336831 4355920) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band29 : PLift (Region 4355920 4366018) := ⟨region (t := eval% gen 4355920 4366018) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band30 : PLift (Region 4366018 4377304) := ⟨region (t := eval% gen 4366018 4377304) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band31 : PLift (Region 4377304 4433743) := ⟨region (t := eval% gen 4377304 4433743) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band32 : PLift (Region 4433743 4437730) := ⟨region (t := eval% gen 4433743 4437730) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band33 : PLift (Region 4437730 4454029) := ⟨region (t := eval% gen 4437730 4454029) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band34 : PLift (Region 4454029 4457215) := ⟨region (t := eval% gen 4454029 4457215) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band35 : PLift (Region 4457215 4466314) := ⟨region (t := eval% gen 4457215 4466314) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band36 : PLift (Region 4466314 4476106) := ⟨region (t := eval% gen 4466314 4476106) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band37 : PLift (Region 4476106 4537729) := ⟨region (t := eval% gen 4476106 4537729) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band38 : PLift (Region 4537729 4557025) := ⟨region (t := eval% gen 4537729 4557025) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band39 : PLift (Region 4557025 4566115) := ⟨region (t := eval% gen 4557025 4566115) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band40 : PLift (Region 4566115 4576006) := ⟨region (t := eval% gen 4566115 4576006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band41 : PLift (Region 4576006 4657015) := ⟨region (t := eval% gen 4576006 4657015) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band42 : PLift (Region 4657015 4667005) := ⟨region (t := eval% gen 4657015 4667005) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band43 : PLift (Region 4667005 4676995) := ⟨region (t := eval% gen 4667005 4676995) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band44 : PLift (Region 4676995 4765708) := ⟨region (t := eval% gen 4676995 4765708) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band45 : PLift (Region 4765708 4776994) := ⟨region (t := eval% gen 4765708 4776994) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band46 : PLift (Region 4776994 4873393) := ⟨region (t := eval% gen 4776994 4873393) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band47 : PLift (Region 4873393 4939723) := ⟨region (t := eval% gen 4873393 4939723) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band48 : PLift (Region 4939723 5017150) := ⟨region (t := eval% gen 4939723 5017150) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band49 : PLift (Region 5017150 5027239) := ⟨region (t := eval% gen 5017150 5027239) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band50 : PLift (Region 5027239 5038129) := ⟨region (t := eval% gen 5027239 5038129) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band51 : PLift (Region 5038129 5069710) := ⟨region (t := eval% gen 5038129 5069710) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band52 : PLift (Region 5069710 5116069) := ⟨region (t := eval% gen 5069710 5116069) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band53 : PLift (Region 5116069 5118157) := ⟨region (t := eval% gen 5116069 5118157) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band54 : PLift (Region 5118157 5127247) := ⟨region (t := eval% gen 5118157 5127247) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band55 : PLift (Region 5127247 5146336) := ⟨region (t := eval% gen 5127247 5146336) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band56 : PLift (Region 5146336 5158117) := ⟨region (t := eval% gen 5146336 5158117) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band57 : PLift (Region 5158117 5216149) := ⟨region (t := eval% gen 5158117 5216149) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band58 : PLift (Region 5216149 5225338) := ⟨region (t := eval% gen 5216149 5225338) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band59 : PLift (Region 5225338 5236228) := ⟨region (t := eval% gen 5225338 5236228) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band60 : PLift (Region 5236228 5248117) := ⟨region (t := eval% gen 5236228 5248117) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band61 : PLift (Region 5248117 5258206) := ⟨region (t := eval% gen 5248117 5258206) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band62 : PLift (Region 5258206 5316841) := ⟨region (t := eval% gen 5258206 5316841) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band63 : PLift (Region 5316841 5327236) := ⟨region (t := eval% gen 5316841 5327236) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band64 : PLift (Region 5327236 5345227) := ⟨region (t := eval% gen 5327236 5345227) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band65 : PLift (Region 5345227 5347810) := ⟨region (t := eval% gen 5345227 5347810) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band66 : PLift (Region 5347810 5356909) := ⟨region (t := eval% gen 5347810 5356909) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band67 : PLift (Region 5356909 5358223) := ⟨region (t := eval% gen 5356909 5358223) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band68 : PLift (Region 5358223 5377204) := ⟨region (t := eval% gen 5358223 5377204) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band69 : PLift (Region 5377204 5427235) := ⟨region (t := eval% gen 5377204 5427235) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band70 : PLift (Region 5427235 5445028) := ⟨region (t := eval% gen 5427235 5445028) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band71 : PLift (Region 5445028 5446711) := ⟨region (t := eval% gen 5445028 5446711) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band72 : PLift (Region 5446711 5449708) := ⟨region (t := eval% gen 5446711 5449708) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band73 : PLift (Region 5449708 5456026) := ⟨region (t := eval% gen 5449708 5456026) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band74 : PLift (Region 5456026 5457115) := ⟨region (t := eval% gen 5456026 5457115) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band75 : PLift (Region 5457115 5465017) := ⟨region (t := eval% gen 5457115 5465017) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band76 : PLift (Region 5465017 5467006) := ⟨region (t := eval% gen 5465017 5467006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band77 : PLift (Region 5467006 5476303) := ⟨region (t := eval% gen 5467006 5476303) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band78 : PLift (Region 5476303 5533030) := ⟨region (t := eval% gen 5476303 5533030) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band79 : PLift (Region 5533030 5545225) := ⟨region (t := eval% gen 5533030 5545225) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band80 : PLift (Region 5545225 5547016) := ⟨region (t := eval% gen 5545225 5547016) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band81 : PLift (Region 5547016 5549716) := ⟨region (t := eval% gen 5547016 5549716) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band82 : PLift (Region 5549716 5555125) := ⟨region (t := eval% gen 5549716 5555125) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band83 : PLift (Region 5555125 5556106) := ⟨region (t := eval% gen 5555125 5556106) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band84 : PLift (Region 5556106 5557105) := ⟨region (t := eval% gen 5556106 5557105) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band85 : PLift (Region 5557105 5558221) := ⟨region (t := eval% gen 5557105 5558221) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band86 : PLift (Region 5558221 5565898) := ⟨region (t := eval% gen 5558221 5565898) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band87 : PLift (Region 5565898 5566906) := ⟨region (t := eval% gen 5565898 5566906) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band88 : PLift (Region 5566906 5568103) := ⟨region (t := eval% gen 5566906 5568103) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band89 : PLift (Region 5568103 5576986) := ⟨region (t := eval% gen 5568103 5576986) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band90 : PLift (Region 5576986 5646016) := ⟨region (t := eval% gen 5576986 5646016) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band91 : PLift (Region 5646016 5654620) := ⟨region (t := eval% gen 5646016 5654620) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band92 : PLift (Region 5654620 5656006) := ⟨region (t := eval% gen 5654620 5656006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band93 : PLift (Region 5656006 5657599) := ⟨region (t := eval% gen 5656006 5657599) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band94 : PLift (Region 5657599 5665105) := ⟨region (t := eval% gen 5657599 5665105) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band95 : PLift (Region 5665105 5666608) := ⟨region (t := eval% gen 5665105 5666608) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band96 : PLift (Region 5666608 5667994) := ⟨region (t := eval% gen 5666608 5667994) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band97 : PLift (Region 5667994 5676985) := ⟨region (t := eval% gen 5667994 5676985) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band98 : PLift (Region 5676985 5755006) := ⟨region (t := eval% gen 5676985 5755006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band99 : PLift (Region 5755006 5759704) := ⟨region (t := eval% gen 5755006 5759704) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band100 : PLift (Region 5759704 5767003) := ⟨region (t := eval% gen 5759704 5767003) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band101 : PLift (Region 5767003 5777002) := ⟨region (t := eval% gen 5767003 5777002) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band102 : PLift (Region 5777002 5865895) := ⟨region (t := eval% gen 5777002 5865895) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band103 : PLift (Region 5865895 5877676) := ⟨region (t := eval% gen 5865895 5877676) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band104 : PLift (Region 5877676 5962789) := ⟨region (t := eval% gen 5877676 5962789) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band105 : PLift (Region 5962789 6015565) := ⟨region (t := eval% gen 5962789 6015565) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band106 : PLift (Region 6015565 6019660) := ⟨region (t := eval% gen 6015565 6019660) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band107 : PLift (Region 6019660 6037237) := ⟨region (t := eval% gen 6019660 6037237) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band108 : PLift (Region 6037237 6049621) := ⟨region (t := eval% gen 6037237 6049621) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band109 : PLift (Region 6049621 6114259) := ⟨region (t := eval% gen 6049621 6114259) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band110 : PLift (Region 6114259 6116059) := ⟨region (t := eval% gen 6114259 6116059) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band111 : PLift (Region 6116059 6119533) := ⟨region (t := eval% gen 6116059 6119533) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band112 : PLift (Region 6119533 6135247) := ⟨region (t := eval% gen 6119533 6135247) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band113 : PLift (Region 6135247 6138118) := ⟨region (t := eval% gen 6135247 6138118) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band114 : PLift (Region 6138118 6148135) := ⟨region (t := eval% gen 6138118 6148135) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band115 : PLift (Region 6148135 6169600) := ⟨region (t := eval% gen 6148135 6169600) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band116 : PLift (Region 6169600 6216049) := ⟨region (t := eval% gen 6169600 6216049) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band117 : PLift (Region 6216049 6226228) := ⟨region (t := eval% gen 6216049 6226228) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band118 : PLift (Region 6226228 6237037) := ⟨region (t := eval% gen 6226228 6237037) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band119 : PLift (Region 6237037 6246136) := ⟨region (t := eval% gen 6237037 6246136) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band120 : PLift (Region 6246136 6248206) := ⟨region (t := eval% gen 6246136 6248206) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band121 : PLift (Region 6248206 6259510) := ⟨region (t := eval% gen 6248206 6259510) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band122 : PLift (Region 6259510 6317038) := ⟨region (t := eval% gen 6259510 6317038) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band123 : PLift (Region 6317038 6335146) := ⟨region (t := eval% gen 6317038 6335146) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band124 : PLift (Region 6335146 6338017) := ⟨region (t := eval% gen 6335146 6338017) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band125 : PLift (Region 6338017 6346135) := ⟨region (t := eval% gen 6338017 6346135) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band126 : PLift (Region 6346135 6348124) := ⟨region (t := eval% gen 6346135 6348124) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band127 : PLift (Region 6348124 6357907) := ⟨region (t := eval% gen 6348124 6357907) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band128 : PLift (Region 6357907 6368095) := ⟨region (t := eval% gen 6357907 6368095) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band129 : PLift (Region 6368095 6433741) := ⟨region (t := eval% gen 6368095 6433741) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band130 : PLift (Region 6433741 6436018) := ⟨region (t := eval% gen 6433741 6436018) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band131 : PLift (Region 6436018 6437809) := ⟨region (t := eval% gen 6436018 6437809) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band132 : PLift (Region 6437809 6445126) := ⟨region (t := eval% gen 6437809 6445126) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band133 : PLift (Region 6445126 6446728) := ⟨region (t := eval% gen 6445126 6446728) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band134 : PLift (Region 6446728 6448105) := ⟨region (t := eval% gen 6446728 6448105) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band135 : PLift (Region 6448105 6455917) := ⟨region (t := eval% gen 6448105 6455917) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band136 : PLift (Region 6455917 6457096) := ⟨region (t := eval% gen 6455917 6457096) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band137 : PLift (Region 6457096 6465115) := ⟨region (t := eval% gen 6457096 6465115) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band138 : PLift (Region 6465115 6467095) := ⟨region (t := eval% gen 6465115 6467095) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band139 : PLift (Region 6467095 6476203) := ⟨region (t := eval% gen 6467095 6476203) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band140 : PLift (Region 6476203 6534118) := ⟨region (t := eval% gen 6476203 6534118) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band141 : PLift (Region 6534118 6536116) := ⟨region (t := eval% gen 6534118 6536116) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band142 : PLift (Region 6536116 6538123) := ⟨region (t := eval% gen 6536116 6538123) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band143 : PLift (Region 6538123 6544720) := ⟨region (t := eval% gen 6538123 6544720) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band144 : PLift (Region 6544720 6545800) := ⟨region (t := eval% gen 6544720 6545800) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band145 : PLift (Region 6545800 6547006) := ⟨region (t := eval% gen 6545800 6547006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band146 : PLift (Region 6547006 6549607) := ⟨region (t := eval% gen 6547006 6549607) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band147 : PLift (Region 6549607 6554917) := ⟨region (t := eval% gen 6549607 6554917) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band148 : PLift (Region 6554917 6555916) := ⟨region (t := eval% gen 6554917 6555916) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band149 : PLift (Region 6555916 6556618) := ⟨region (t := eval% gen 6555916 6556618) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band150 : PLift (Region 6556618 6557896) := ⟨region (t := eval% gen 6556618 6557896) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band151 : PLift (Region 6557896 6564907) := ⟨region (t := eval% gen 6557896 6564907) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band152 : PLift (Region 6564907 6565996) := ⟨region (t := eval% gen 6564907 6565996) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band153 : PLift (Region 6565996 6566986) := ⟨region (t := eval% gen 6565996 6566986) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band154 : PLift (Region 6566986 6568003) := ⟨region (t := eval% gen 6566986 6568003) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band155 : PLift (Region 6568003 6598081) := ⟨region (t := eval% gen 6568003 6598081) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band156 : PLift (Region 6598081 6635719) := ⟨region (t := eval% gen 6598081 6635719) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band157 : PLift (Region 6635719 6639706) := ⟨region (t := eval% gen 6635719 6639706) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band158 : PLift (Region 6639706 6644701) := ⟨region (t := eval% gen 6639706 6644701) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band159 : PLift (Region 6644701 6645718) := ⟨region (t := eval% gen 6644701 6645718) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band160 : PLift (Region 6645718 6647014) := ⟨region (t := eval% gen 6645718 6647014) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band161 : PLift (Region 6647014 6649606) := ⟨region (t := eval% gen 6647014 6649606) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band162 : PLift (Region 6649606 6654601) := ⟨region (t := eval% gen 6649606 6654601) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band163 : PLift (Region 6654601 6655114) := ⟨region (t := eval% gen 6654601 6655114) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band164 : PLift (Region 6655114 6656014) := ⟨region (t := eval% gen 6655114 6656014) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band165 : PLift (Region 6656014 6657004) := ⟨region (t := eval% gen 6656014 6657004) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band166 : PLift (Region 6657004 6658093) := ⟨region (t := eval% gen 6657004 6658093) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band167 : PLift (Region 6658093 6664510) := ⟨region (t := eval% gen 6658093 6664510) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band168 : PLift (Region 6664510 6665500) := ⟨region (t := eval% gen 6664510 6665500) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band169 : PLift (Region 6665500 6666094) := ⟨region (t := eval% gen 6665500 6666094) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band170 : PLift (Region 6666094 6667003) := ⟨region (t := eval% gen 6666094 6667003) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band171 : PLift (Region 6667003 6668011) := ⟨region (t := eval% gen 6667003 6668011) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band172 : PLift (Region 6668011 6675004) := ⟨region (t := eval% gen 6668011 6675004) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band173 : PLift (Region 6675004 6697081) := ⟨region (t := eval% gen 6675004 6697081) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band174 : PLift (Region 6697081 6739705) := ⟨region (t := eval% gen 6697081 6739705) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band175 : PLift (Region 6739705 6746005) := ⟨region (t := eval% gen 6739705 6746005) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band176 : PLift (Region 6746005 6753610) := ⟨region (t := eval% gen 6746005 6753610) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band177 : PLift (Region 6753610 6755896) := ⟨region (t := eval% gen 6753610 6755896) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band178 : PLift (Region 6755896 6757597) := ⟨region (t := eval% gen 6755896 6757597) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band179 : PLift (Region 6757597 6764905) := ⟨region (t := eval% gen 6757597 6764905) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band180 : PLift (Region 6764905 6766003) := ⟨region (t := eval% gen 6764905 6766003) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band181 : PLift (Region 6766003 6767686) := ⟨region (t := eval% gen 6766003 6767686) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band182 : PLift (Region 6767686 6775003) := ⟨region (t := eval% gen 6767686 6775003) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band183 : PLift (Region 6775003 6845599) := ⟨region (t := eval% gen 6775003 6845599) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band184 : PLift (Region 6845599 6856597) := ⟨region (t := eval% gen 6845599 6856597) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band185 : PLift (Region 6856597 6865885) := ⟨region (t := eval% gen 6856597 6865885) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band186 : PLift (Region 6865885 6869485) := ⟨region (t := eval% gen 6865885 6869485) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band187 : PLift (Region 6869485 6916654) := ⟨region (t := eval% gen 6869485 6916654) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band188 : PLift (Region 6916654 6959782) := ⟨region (t := eval% gen 6916654 6959782) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band189 : PLift (Region 6959782 6973480) := ⟨region (t := eval% gen 6959782 6973480) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band190 : PLift (Region 6973480 7015456) := ⟨region (t := eval% gen 6973480 7015456) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band191 : PLift (Region 7015456 7026742) := ⟨region (t := eval% gen 7015456 7026742) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band192 : PLift (Region 7026742 7037740) := ⟨region (t := eval% gen 7026742 7037740) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band193 : PLift (Region 7037740 7059610) := ⟨region (t := eval% gen 7037740 7059610) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band194 : PLift (Region 7059610 7077565) := ⟨region (t := eval% gen 7059610 7077565) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band195 : PLift (Region 7077565 7115149) := ⟨region (t := eval% gen 7077565 7115149) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band196 : PLift (Region 7115149 7125148) := ⟨region (t := eval% gen 7115149 7125148) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band197 : PLift (Region 7125148 7128028) := ⟨region (t := eval% gen 7125148 7128028) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band198 : PLift (Region 7128028 7137127) := ⟨region (t := eval% gen 7128028 7137127) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band199 : PLift (Region 7137127 7147621) := ⟨region (t := eval% gen 7137127 7147621) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band200 : PLift (Region 7147621 7169401) := ⟨region (t := eval% gen 7147621 7169401) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band201 : PLift (Region 7169401 7216426) := ⟨region (t := eval% gen 7169401 7216426) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band202 : PLift (Region 7216426 7225543) := ⟨region (t := eval% gen 7216426 7225543) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band203 : PLift (Region 7225543 7228027) := ⟨region (t := eval% gen 7225543 7228027) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band204 : PLift (Region 7228027 7236442) := ⟨region (t := eval% gen 7228027 7236442) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band205 : PLift (Region 7236442 7246126) := ⟨region (t := eval% gen 7236442 7246126) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band206 : PLift (Region 7246126 7257025) := ⟨region (t := eval% gen 7246126 7257025) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band207 : PLift (Region 7257025 7269490) := ⟨region (t := eval% gen 7257025 7269490) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band208 : PLift (Region 7269490 7325038) := ⟨region (t := eval% gen 7269490 7325038) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band209 : PLift (Region 7325038 7327810) := ⟨region (t := eval% gen 7325038 7327810) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band210 : PLift (Region 7327810 7336027) := ⟨region (t := eval% gen 7327810 7336027) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band211 : PLift (Region 7336027 7338007) := ⟨region (t := eval% gen 7336027 7338007) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band212 : PLift (Region 7338007 7347025) := ⟨region (t := eval% gen 7338007 7347025) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band213 : PLift (Region 7347025 7357006) := ⟨region (t := eval% gen 7347025 7357006) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band214 : PLift (Region 7357006 7367410) := ⟨region (t := eval% gen 7357006 7367410) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band215 : PLift (Region 7367410 7425028) := ⟨region (t := eval% gen 7367410 7425028) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band216 : PLift (Region 7425028 7427728) := ⟨region (t := eval% gen 7425028 7427728) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band217 : PLift (Region 7427728 7435117) := ⟨region (t := eval% gen 7427728 7435117) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band218 : PLift (Region 7435117 7437034) := ⟨region (t := eval% gen 7435117 7437034) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band219 : PLift (Region 7437034 7445026) := ⟨region (t := eval% gen 7437034 7445026) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band220 : PLift (Region 7445026 7447096) := ⟨region (t := eval% gen 7445026 7447096) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band221 : PLift (Region 7447096 7456024) := ⟨region (t := eval% gen 7447096 7456024) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band222 : PLift (Region 7456024 7458004) := ⟨region (t := eval% gen 7456024 7458004) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band223 : PLift (Region 7458004 7467697) := ⟨region (t := eval% gen 7458004 7467697) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band224 : PLift (Region 7467697 7523722) := ⟨region (t := eval% gen 7467697 7523722) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band225 : PLift (Region 7523722 7527727) := ⟨region (t := eval% gen 7523722 7527727) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band226 : PLift (Region 7527727 7534729) := ⟨region (t := eval% gen 7527727 7534729) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band227 : PLift (Region 7534729 7536610) := ⟨region (t := eval% gen 7534729 7536610) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band228 : PLift (Region 7536610 7537906) := ⟨region (t := eval% gen 7536610 7537906) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band229 : PLift (Region 7537906 7544908) := ⟨region (t := eval% gen 7537906 7544908) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band230 : PLift (Region 7544908 7546600) := ⟨region (t := eval% gen 7544908 7546600) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band231 : PLift (Region 7546600 7548004) := ⟨region (t := eval% gen 7546600 7548004) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band232 : PLift (Region 7548004 7555024) := ⟨region (t := eval% gen 7548004 7555024) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band233 : PLift (Region 7555024 7556698) := ⟨region (t := eval% gen 7555024 7556698) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band234 : PLift (Region 7556698 7557895) := ⟨region (t := eval% gen 7556698 7557895) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band235 : PLift (Region 7557895 7565599) := ⟨region (t := eval% gen 7557895 7565599) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band236 : PLift (Region 7565599 7566895) := ⟨region (t := eval% gen 7565599 7566895) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band237 : PLift (Region 7566895 7568074) := ⟨region (t := eval% gen 7566895 7568074) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band238 : PLift (Region 7568074 7619554) := ⟨region (t := eval% gen 7568074 7619554) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band239 : PLift (Region 7619554 7626808) := ⟨region (t := eval% gen 7619554 7626808) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band240 : PLift (Region 7626808 7634602) := ⟨region (t := eval% gen 7626808 7634602) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band241 : PLift (Region 7634602 7636618) := ⟨region (t := eval% gen 7634602 7636618) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band242 : PLift (Region 7636618 7639714) := ⟨region (t := eval% gen 7636618 7639714) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band243 : PLift (Region 7639714 7644700) := ⟨region (t := eval% gen 7639714 7644700) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band244 : PLift (Region 7644700 7645897) := ⟨region (t := eval% gen 7644700 7645897) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band245 : PLift (Region 7645897 7647490) := ⟨region (t := eval% gen 7645897 7647490) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band246 : PLift (Region 7647490 7652719) := ⟨region (t := eval% gen 7647490 7652719) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band247 : PLift (Region 7652719 7654708) := ⟨region (t := eval% gen 7652719 7654708) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band248 : PLift (Region 7654708 7655698) := ⟨region (t := eval% gen 7654708 7655698) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band249 : PLift (Region 7655698 7656508) := ⟨region (t := eval% gen 7655698 7656508) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band250 : PLift (Region 7656508 7657498) := ⟨region (t := eval% gen 7656508 7657498) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band251 : PLift (Region 7657498 7659712) := ⟨region (t := eval% gen 7657498 7659712) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band252 : PLift (Region 7659712 7664896) := ⟨region (t := eval% gen 7659712 7664896) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band253 : PLift (Region 7664896 7665886) := ⟨region (t := eval% gen 7664896 7665886) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band254 : PLift (Region 7665886 7666696) := ⟨region (t := eval% gen 7665886 7666696) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band255 : PLift (Region 7666696 7667677) := ⟨region (t := eval% gen 7666696 7667677) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band256 : PLift (Region 7667677 7674004) := ⟨region (t := eval% gen 7667677 7674004) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band257 : PLift (Region 7674004 7707466) := ⟨region (t := eval% gen 7674004 7707466) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band258 : PLift (Region 7707466 7725808) := ⟨region (t := eval% gen 7707466 7725808) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band259 : PLift (Region 7725808 7733602) := ⟨region (t := eval% gen 7725808 7733602) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band260 : PLift (Region 7733602 7735906) := ⟨region (t := eval% gen 7733602 7735906) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band261 : PLift (Region 7735906 7739605) := ⟨region (t := eval% gen 7735906 7739605) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band262 : PLift (Region 7739605 7744510) := ⟨region (t := eval% gen 7739605 7744510) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band263 : PLift (Region 7744510 7745905) := ⟨region (t := eval% gen 7744510 7745905) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band264 : PLift (Region 7745905 7747786) := ⟨region (t := eval% gen 7745905 7747786) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band265 : PLift (Region 7747786 7753708) := ⟨region (t := eval% gen 7747786 7753708) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band266 : PLift (Region 7753708 7754896) := ⟨region (t := eval% gen 7753708 7754896) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band267 : PLift (Region 7754896 7755778) := ⟨region (t := eval% gen 7754896 7755778) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band268 : PLift (Region 7755778 7756696) := ⟨region (t := eval% gen 7755778 7756696) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band269 : PLift (Region 7756696 7757704) := ⟨region (t := eval% gen 7756696 7757704) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band270 : PLift (Region 7757704 7762906) := ⟨region (t := eval% gen 7757704 7762906) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band271 : PLift (Region 7762906 7764598) := ⟨region (t := eval% gen 7762906 7764598) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band272 : PLift (Region 7764598 7765579) := ⟨region (t := eval% gen 7764598 7765579) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band273 : PLift (Region 7765579 7766002) := ⟨region (t := eval% gen 7765579 7766002) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band274 : PLift (Region 7766002 7766974) := ⟨region (t := eval% gen 7766002 7766974) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band275 : PLift (Region 7766974 7767901) := ⟨region (t := eval% gen 7766974 7767901) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band276 : PLift (Region 7767901 7773895) := ⟨region (t := eval% gen 7767901 7773895) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band277 : PLift (Region 7773895 7776667) := ⟨region (t := eval% gen 7773895 7776667) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band278 : PLift (Region 7776667 7819345) := ⟨region (t := eval% gen 7776667 7819345) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band279 : PLift (Region 7819345 7836697) := ⟨region (t := eval% gen 7819345 7836697) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band280 : PLift (Region 7836697 7845787) := ⟨region (t := eval% gen 7836697 7845787) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band281 : PLift (Region 7845787 7853698) := ⟨region (t := eval% gen 7845787 7853698) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band282 : PLift (Region 7853698 7855777) := ⟨region (t := eval% gen 7853698 7855777) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band283 : PLift (Region 7855777 7857487) := ⟨region (t := eval% gen 7855777 7857487) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band284 : PLift (Region 7857487 7864399) := ⟨region (t := eval% gen 7857487 7864399) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band285 : PLift (Region 7864399 7865884) := ⟨region (t := eval% gen 7864399 7865884) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band286 : PLift (Region 7865884 7867387) := ⟨region (t := eval% gen 7865884 7867387) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band287 : PLift (Region 7867387 7869691) := ⟨region (t := eval% gen 7867387 7869691) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band288 : PLift (Region 7869691 7896475) := ⟨region (t := eval% gen 7869691 7896475) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band289 : PLift (Region 7896475 7945786) := ⟨region (t := eval% gen 7896475 7945786) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band290 : PLift (Region 7945786 7957486) := ⟨region (t := eval% gen 7945786 7957486) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band291 : PLift (Region 7957486 7966585) := ⟨region (t := eval% gen 7957486 7966585) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band292 : PLift (Region 7966585 7969672) := ⟨region (t := eval% gen 7966585 7969672) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band293 : PLift (Region 7969672 8016544) := ⟨region (t := eval% gen 7969672 8016544) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band294 : PLift (Region 8016544 8026543) := ⟨region (t := eval% gen 8016544 8026543) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band295 : PLift (Region 8026543 8039611) := ⟨region (t := eval% gen 8026543 8039611) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band296 : PLift (Region 8039611 8063074) := ⟨region (t := eval% gen 8039611 8063074) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band297 : PLift (Region 8063074 8069563) := ⟨region (t := eval% gen 8063074 8069563) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band298 : PLift (Region 8069563 8076664) := ⟨region (t := eval% gen 8069563 8076664) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band299 : PLift (Region 8076664 8114464) := ⟨region (t := eval% gen 8076664 8114464) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band300 : PLift (Region 8114464 8117425) := ⟨region (t := eval% gen 8114464 8117425) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band301 : PLift (Region 8117425 8125345) := ⟨region (t := eval% gen 8117425 8125345) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band302 : PLift (Region 8125345 8129503) := ⟨region (t := eval% gen 8125345 8129503) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band303 : PLift (Region 8129503 8139439) := ⟨region (t := eval% gen 8129503 8139439) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band304 : PLift (Region 8139439 8159410) := ⟨region (t := eval% gen 8139439 8159410) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band305 : PLift (Region 8159410 8173468) := ⟨region (t := eval% gen 8159410 8173468) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band306 : PLift (Region 8173468 8215039) := ⟨region (t := eval% gen 8173468 8215039) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band307 : PLift (Region 8215039 8219458) := ⟨region (t := eval% gen 8215039 8219458) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band308 : PLift (Region 8219458 8227333) := ⟨region (t := eval% gen 8219458 8227333) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band309 : PLift (Region 8227333 8237413) := ⟨region (t := eval% gen 8227333 8237413) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band310 : PLift (Region 8237413 8257411) := ⟨region (t := eval% gen 8237413 8257411) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band311 : PLift (Region 8257411 8315425) := ⟨region (t := eval% gen 8257411 8315425) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band312 : PLift (Region 8315425 8326342) := ⟨region (t := eval% gen 8315425 8326342) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band313 : PLift (Region 8326342 8337403) := ⟨region (t := eval% gen 8326342 8337403) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band314 : PLift (Region 8337403 8366311) := ⟨region (t := eval% gen 8337403 8366311) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band315 : PLift (Region 8366311 8433037) := ⟨region (t := eval% gen 8366311 8433037) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band316 : PLift (Region 8433037 8465014) := ⟨region (t := eval% gen 8433037 8465014) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band317 : PLift (Region 8465014 8663014) := ⟨region (t := eval% gen 8465014 8663014) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band318 : PLift (Region 8663014 9447697) := ⟨region (t := eval% gen 8663014 9447697) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band319 : PLift (Region 9447697 9515629) := ⟨region (t := eval% gen 9447697 9515629) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band320 : PLift (Region 9515629 9539677) := ⟨region (t := eval% gen 9515629 9539677) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band321 : PLift (Region 9539677 9547597) := ⟨region (t := eval% gen 9539677 9547597) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band322 : PLift (Region 9547597 9556705) := ⟨region (t := eval% gen 9547597 9556705) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band323 : PLift (Region 9556705 9567595) := ⟨region (t := eval% gen 9556705 9567595) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band324 : PLift (Region 9567595 9616600) := ⟨region (t := eval% gen 9567595 9616600) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band325 : PLift (Region 9616600 9629488) := ⟨region (t := eval% gen 9616600 9629488) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band326 : PLift (Region 9629488 9644617) := ⟨region (t := eval% gen 9629488 9644617) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band327 : PLift (Region 9644617 9647677) := ⟨region (t := eval% gen 9644617 9647677) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band328 : PLift (Region 9647677 9655606) := ⟨region (t := eval% gen 9647677 9655606) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band329 : PLift (Region 9655606 9657586) := ⟨region (t := eval% gen 9655606 9657586) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band330 : PLift (Region 9657586 9665596) := ⟨region (t := eval% gen 9657586 9665596) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band331 : PLift (Region 9665596 9669466) := ⟨region (t := eval% gen 9665596 9669466) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band332 : PLift (Region 9669466 9715600) := ⟨region (t := eval% gen 9669466 9715600) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band333 : PLift (Region 9715600 9725491) := ⟨region (t := eval% gen 9715600 9725491) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band334 : PLift (Region 9725491 9734707) := ⟨region (t := eval% gen 9725491 9734707) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band335 : PLift (Region 9734707 9739675) := ⟨region (t := eval% gen 9734707 9739675) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band336 : PLift (Region 9739675 9746704) := ⟨region (t := eval% gen 9739675 9746704) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band337 : PLift (Region 9746704 9754696) := ⟨region (t := eval% gen 9746704 9754696) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band338 : PLift (Region 9754696 9757468) := ⟨region (t := eval% gen 9754696 9757468) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band339 : PLift (Region 9757468 9763507) := ⟨region (t := eval% gen 9757468 9763507) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band340 : PLift (Region 9763507 9766396) := ⟨region (t := eval% gen 9763507 9766396) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band341 : PLift (Region 9766396 9767593) := ⟨region (t := eval% gen 9766396 9767593) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band342 : PLift (Region 9767593 9796474) := ⟨region (t := eval% gen 9767593 9796474) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band343 : PLift (Region 9796474 9816499) := ⟨region (t := eval% gen 9796474 9816499) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band344 : PLift (Region 9816499 9825400) := ⟨region (t := eval% gen 9816499 9825400) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band345 : PLift (Region 9825400 9833401) := ⟨region (t := eval% gen 9825400 9833401) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band346 : PLift (Region 9833401 9837289) := ⟨region (t := eval% gen 9833401 9837289) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band347 : PLift (Region 9837289 9846271) := ⟨region (t := eval% gen 9837289 9846271) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band348 : PLift (Region 9846271 9855496) := ⟨region (t := eval% gen 9846271 9855496) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band349 : PLift (Region 9855496 9869347) := ⟨region (t := eval% gen 9855496 9869347) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band350 : PLift (Region 9869347 10006453) := ⟨region (t := eval% gen 9869347 10006453) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band351 : PLift (Region 10006453 10015165) := ⟨region (t := eval% gen 10006453 10015165) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band352 : PLift (Region 10015165 10017640) := ⟨region (t := eval% gen 10015165 10017640) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band353 : PLift (Region 10017640 10027153) := ⟨region (t := eval% gen 10017640 10027153) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band354 : PLift (Region 10027153 10034380) := ⟨region (t := eval% gen 10027153 10034380) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band355 : PLift (Region 10034380 10039618) := ⟨region (t := eval% gen 10034380 10039618) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band356 : PLift (Region 10039618 10047169) := ⟨region (t := eval% gen 10039618 10047169) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band357 : PLift (Region 10047169 10054477) := ⟨region (t := eval% gen 10047169 10054477) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band358 : PLift (Region 10054477 10057159) := ⟨region (t := eval% gen 10054477 10057159) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band359 : PLift (Region 10057159 10064368) := ⟨region (t := eval% gen 10057159 10064368) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band360 : PLift (Region 10064368 10066546) := ⟨region (t := eval% gen 10064368 10066546) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band361 : PLift (Region 10066546 10069561) := ⟨region (t := eval% gen 10066546 10069561) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band362 : PLift (Region 10069561 10094473) := ⟨region (t := eval% gen 10069561 10094473) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band363 : PLift (Region 10094473 10097245) := ⟨region (t := eval% gen 10094473 10097245) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band364 : PLift (Region 10097245 10106155) := ⟨region (t := eval% gen 10097245 10106155) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band365 : PLift (Region 10106155 10107559) := ⟨region (t := eval% gen 10106155 10107559) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band366 : PLift (Region 10107559 10119133) := ⟨region (t := eval% gen 10107559 10119133) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band367 : PLift (Region 10119133 10127350) := ⟨region (t := eval% gen 10119133 10127350) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band368 : PLift (Region 10127350 10139329) := ⟨region (t := eval% gen 10127350 10139329) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band369 : PLift (Region 10139329 10155466) := ⟨region (t := eval% gen 10139329 10155466) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band370 : PLift (Region 10155466 10165465) := ⟨region (t := eval% gen 10155466 10165465) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band371 : PLift (Region 10165465 10174366) := ⟨region (t := eval% gen 10165465 10174366) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band372 : PLift (Region 10174366 10197253) := ⟨region (t := eval% gen 10174366 10197253) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band373 : PLift (Region 10197253 10207540) := ⟨region (t := eval% gen 10197253 10207540) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band374 : PLift (Region 10207540 10217143) := ⟨region (t := eval% gen 10207540 10217143) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band375 : PLift (Region 10217143 10219429) := ⟨region (t := eval% gen 10217143 10219429) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band376 : PLift (Region 10219429 10227412) := ⟨region (t := eval% gen 10219429 10227412) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band377 : PLift (Region 10227412 10237114) := ⟨region (t := eval% gen 10227412 10237114) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band378 : PLift (Region 10237114 10249228) := ⟨region (t := eval% gen 10237114 10249228) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band379 : PLift (Region 10249228 10263448) := ⟨region (t := eval% gen 10249228 10263448) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band380 : PLift (Region 10263448 10274437) := ⟨region (t := eval% gen 10263448 10274437) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band381 : PLift (Region 10274437 10312354) := ⟨region (t := eval% gen 10274437 10312354) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band382 : PLift (Region 10312354 10316422) := ⟨region (t := eval% gen 10312354 10316422) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band383 : PLift (Region 10316422 10322452) := ⟨region (t := eval% gen 10316422 10322452) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band384 : PLift (Region 10322452 10326421) := ⟨region (t := eval% gen 10322452 10326421) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band385 : PLift (Region 10326421 10329778) := ⟨region (t := eval% gen 10326421 10329778) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band386 : PLift (Region 10329778 10337302) := ⟨region (t := eval% gen 10329778 10337302) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band387 : PLift (Region 10337302 10346311) := ⟨region (t := eval% gen 10337302 10346311) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band388 : PLift (Region 10346311 10362151) := ⟨region (t := eval% gen 10346311 10362151) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band389 : PLift (Region 10362151 10374337) := ⟨region (t := eval% gen 10362151 10374337) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band390 : PLift (Region 10374337 10415125) := ⟨region (t := eval% gen 10374337 10415125) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band391 : PLift (Region 10415125 10419193) := ⟨region (t := eval% gen 10415125 10419193) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band392 : PLift (Region 10419193 10425124) := ⟨region (t := eval% gen 10419193 10425124) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band393 : PLift (Region 10425124 10427293) := ⟨region (t := eval% gen 10425124 10427293) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band394 : PLift (Region 10427293 10433242) := ⟨region (t := eval% gen 10427293 10433242) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band395 : PLift (Region 10433242 10436113) := ⟨region (t := eval% gen 10433242 10436113) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band396 : PLift (Region 10436113 10439173) := ⟨region (t := eval% gen 10436113 10439173) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band397 : PLift (Region 10439173 10445131) := ⟨region (t := eval% gen 10439173 10445131) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band398 : PLift (Region 10445131 10449073) := ⟨region (t := eval% gen 10445131 10449073) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band399 : PLift (Region 10449073 10456210) := ⟨region (t := eval% gen 10449073 10456210) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band400 : PLift (Region 10456210 10466695) := ⟨region (t := eval% gen 10456210 10466695) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band401 : PLift (Region 10466695 10513135) := ⟨region (t := eval% gen 10466695 10513135) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band402 : PLift (Region 10513135 10516105) := ⟨region (t := eval% gen 10513135 10516105) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band403 : PLift (Region 10516105 10522234) := ⟨region (t := eval% gen 10516105 10522234) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band404 : PLift (Region 10522234 10525726) := ⟨region (t := eval% gen 10522234 10525726) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band405 : PLift (Region 10525726 10529182) := ⟨region (t := eval% gen 10525726 10529182) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band406 : PLift (Region 10529182 10534627) := ⟨region (t := eval% gen 10529182 10534627) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band407 : PLift (Region 10534627 10536202) := ⟨region (t := eval% gen 10534627 10536202) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band408 : PLift (Region 10536202 10539073) := ⟨region (t := eval% gen 10536202 10539073) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band409 : PLift (Region 10539073 10544113) := ⟨region (t := eval% gen 10539073 10544113) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band410 : PLift (Region 10544113 10545715) := ⟨region (t := eval% gen 10544113 10545715) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band411 : PLift (Region 10545715 10547677) := ⟨region (t := eval% gen 10545715 10547677) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band412 : PLift (Region 10547677 10554112) := ⟨region (t := eval% gen 10547677 10554112) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band413 : PLift (Region 10554112 10556191) := ⟨region (t := eval% gen 10554112 10556191) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band414 : PLift (Region 10556191 10559071) := ⟨region (t := eval% gen 10556191 10559071) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band415 : PLift (Region 10559071 10566100) := ⟨region (t := eval% gen 10559071 10566100) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band416 : PLift (Region 10566100 10569574) := ⟨region (t := eval% gen 10566100 10569574) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band417 : PLift (Region 10569574 10615105) := ⟨region (t := eval% gen 10569574 10615105) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band418 : PLift (Region 10615105 10617094) := ⟨region (t := eval% gen 10615105 10617094) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band419 : PLift (Region 10617094 10624501) := ⟨region (t := eval% gen 10617094 10624501) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band420 : PLift (Region 10624501 10626490) := ⟨region (t := eval% gen 10624501 10626490) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band421 : PLift (Region 10626490 10629514) := ⟨region (t := eval% gen 10626490 10629514) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band422 : PLift (Region 10629514 10635112) := ⟨region (t := eval% gen 10629514 10635112) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band423 : PLift (Region 10635112 10636696) := ⟨region (t := eval% gen 10635112 10636696) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band424 : PLift (Region 10636696 10639711) := ⟨region (t := eval% gen 10636696 10639711) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band425 : PLift (Region 10639711 10644697) := ⟨region (t := eval% gen 10639711 10644697) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band426 : PLift (Region 10644697 10645714) := ⟨region (t := eval% gen 10644697 10645714) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band427 : PLift (Region 10645714 10647082) := ⟨region (t := eval% gen 10645714 10647082) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band428 : PLift (Region 10647082 10649566) := ⟨region (t := eval% gen 10647082 10649566) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band429 : PLift (Region 10649566 10654597) := ⟨region (t := eval% gen 10649566 10654597) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band430 : PLift (Region 10654597 10655695) := ⟨region (t := eval% gen 10654597 10655695) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band431 : PLift (Region 10655695 10656703) := ⟨region (t := eval% gen 10655695 10656703) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band432 : PLift (Region 10656703 10659466) := ⟨region (t := eval% gen 10656703 10659466) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band433 : PLift (Region 10659466 10664605) := ⟨region (t := eval% gen 10659466 10664605) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band434 : PLift (Region 10664605 10666576) := ⟨region (t := eval% gen 10664605 10666576) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band435 : PLift (Region 10666576 10667674) := ⟨region (t := eval% gen 10666576 10667674) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band436 : PLift (Region 10667674 10697671) := ⟨region (t := eval% gen 10667674 10697671) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band437 : PLift (Region 10697671 10715509) := ⟨region (t := eval% gen 10697671 10715509) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band438 : PLift (Region 10715509 10722412) := ⟨region (t := eval% gen 10715509 10722412) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band439 : PLift (Region 10722412 10725688) := ⟨region (t := eval% gen 10722412 10725688) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band440 : PLift (Region 10725688 10729378) := ⟨region (t := eval% gen 10725688 10729378) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band441 : PLift (Region 10729378 10735390) := ⟨region (t := eval% gen 10729378 10735390) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band442 : PLift (Region 10735390 10736767) := ⟨region (t := eval% gen 10735390 10736767) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band443 : PLift (Region 10736767 10743607) := ⟨region (t := eval% gen 10736767 10743607) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band444 : PLift (Region 10743607 10745704) := ⟨region (t := eval% gen 10743607 10745704) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band445 : PLift (Region 10745704 10747594) := ⟨region (t := eval% gen 10745704 10747594) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band446 : PLift (Region 10747594 10754398) := ⟨region (t := eval% gen 10747594 10754398) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band447 : PLift (Region 10754398 10755694) := ⟨region (t := eval% gen 10754398 10755694) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band448 : PLift (Region 10755694 10757404) := ⟨region (t := eval% gen 10755694 10757404) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band449 : PLift (Region 10757404 10759564) := ⟨region (t := eval% gen 10757404 10759564) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band450 : PLift (Region 10759564 10765387) := ⟨region (t := eval% gen 10759564 10765387) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band451 : PLift (Region 10765387 10766602) := ⟨region (t := eval% gen 10765387 10766602) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band452 : PLift (Region 10766602 10769365) := ⟨region (t := eval% gen 10766602 10769365) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band453 : PLift (Region 10769365 10796671) := ⟨region (t := eval% gen 10769365 10796671) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band454 : PLift (Region 10796671 10813591) := ⟨region (t := eval% gen 10796671 10813591) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band455 : PLift (Region 10813591 10817488) := ⟨region (t := eval% gen 10813591 10817488) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band456 : PLift (Region 10817488 10824400) := ⟨region (t := eval% gen 10817488 10824400) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band457 : PLift (Region 10824400 10826686) := ⟨region (t := eval% gen 10824400 10826686) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band458 : PLift (Region 10826686 10833400) := ⟨region (t := eval% gen 10826686 10833400) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band459 : PLift (Region 10833400 10835668) := ⟨region (t := eval% gen 10833400 10835668) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band460 : PLift (Region 10835668 10837594) := ⟨region (t := eval% gen 10835668 10837594) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band461 : PLift (Region 10837594 10844299) := ⟨region (t := eval% gen 10837594 10844299) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band462 : PLift (Region 10844299 10846270) := ⟨region (t := eval% gen 10844299 10846270) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band463 : PLift (Region 10846270 10847575) := ⟨region (t := eval% gen 10846270 10847575) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band464 : PLift (Region 10847575 10853695) := ⟨region (t := eval% gen 10847575 10853695) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band465 : PLift (Region 10853695 10855693) := ⟨region (t := eval% gen 10853695 10855693) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band466 : PLift (Region 10855693 10857475) := ⟨region (t := eval% gen 10855693 10857475) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band467 : PLift (Region 10857475 10862299) := ⟨region (t := eval% gen 10857475 10862299) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band468 : PLift (Region 10862299 10864693) := ⟨region (t := eval% gen 10862299 10864693) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band469 : PLift (Region 10864693 10866394) := ⟨region (t := eval% gen 10864693 10866394) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band470 : PLift (Region 10866394 10867492) := ⟨region (t := eval% gen 10866394 10867492) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band471 : PLift (Region 10867492 10869580) := ⟨region (t := eval% gen 10867492 10869580) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band472 : PLift (Region 10869580 10896553) := ⟨region (t := eval% gen 10869580 10896553) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band473 : PLift (Region 10896553 10906255) := ⟨region (t := eval% gen 10896553 10906255) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band474 : PLift (Region 10906255 10907650) := ⟨region (t := eval% gen 10906255 10907650) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band475 : PLift (Region 10907650 10916389) := ⟨region (t := eval% gen 10907650 10916389) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band476 : PLift (Region 10916389 10919242) := ⟨region (t := eval% gen 10916389 10919242) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band477 : PLift (Region 10919242 10923490) := ⟨region (t := eval% gen 10919242 10923490) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band478 : PLift (Region 10923490 10926478) := ⟨region (t := eval% gen 10923490 10926478) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band479 : PLift (Region 10926478 10929322) := ⟨region (t := eval% gen 10926478 10929322) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band480 : PLift (Region 10929322 10934272) := ⟨region (t := eval% gen 10929322 10934272) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band481 : PLift (Region 10934272 10936270) := ⟨region (t := eval% gen 10934272 10936270) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band482 : PLift (Region 10936270 10939231) := ⟨region (t := eval% gen 10936270 10939231) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band483 : PLift (Region 10939231 10943677) := ⟨region (t := eval% gen 10939231 10943677) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band484 : PLift (Region 10943677 10945567) := ⟨region (t := eval% gen 10943677 10945567) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band485 : PLift (Region 10945567 10946674) := ⟨region (t := eval% gen 10945567 10946674) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band486 : PLift (Region 10946674 10949284) := ⟨region (t := eval% gen 10946674 10949284) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band487 : PLift (Region 10949284 10954180) := ⟨region (t := eval% gen 10949284 10954180) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band488 : PLift (Region 10954180 10955566) := ⟨region (t := eval% gen 10954180 10955566) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band489 : PLift (Region 10955566 10956583) := ⟨region (t := eval% gen 10955566 10956583) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band490 : PLift (Region 10956583 10957672) := ⟨region (t := eval% gen 10956583 10957672) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band491 : PLift (Region 10957672 10963387) := ⟨region (t := eval% gen 10957672 10963387) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band492 : PLift (Region 10963387 10965358) := ⟨region (t := eval% gen 10963387 10965358) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band493 : PLift (Region 10965358 10966384) := ⟨region (t := eval% gen 10965358 10966384) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band494 : PLift (Region 10966384 10967437) := ⟨region (t := eval% gen 10966384 10967437) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band495 : PLift (Region 10967437 10969444) := ⟨region (t := eval% gen 10967437 10969444) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band496 : PLift (Region 10969444 11004562) := ⟨region (t := eval% gen 10969444 11004562) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band497 : PLift (Region 11004562 11006353) := ⟨region (t := eval% gen 11004562 11006353) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band498 : PLift (Region 11006353 11007451) := ⟨region (t := eval% gen 11006353 11007451) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band499 : PLift (Region 11007451 11016262) := ⟨region (t := eval% gen 11007451 11016262) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band500 : PLift (Region 11016262 11019142) := ⟨region (t := eval% gen 11016262 11019142) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band501 : PLift (Region 11019142 11025154) := ⟨region (t := eval% gen 11019142 11025154) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band502 : PLift (Region 11025154 11029132) := ⟨region (t := eval% gen 11025154 11029132) (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Band503 : PLift (Region 11029132 11031000) := ⟨region (t := eval% gen 11029132 11031000) (by decide +kernel)⟩

noncomputable def Bandall_p : PLift (Region 0 11031000) :=
  (combineP (combineP (combineP (combineP (combineP (combineP (combineP (combineP Band0 (combineP Band1 Band2)) (combineP (combineP Band3 Band4) (combineP Band5 Band6))) (combineP (combineP (combineP Band7 Band8) (combineP Band9 Band10)) (combineP (combineP Band11 Band12) (combineP Band13 Band14)))) (combineP (combineP (combineP (combineP Band15 Band16) (combineP Band17 Band18)) (combineP (combineP Band19 Band20) (combineP Band21 Band22))) (combineP (combineP (combineP Band23 Band24) (combineP Band25 Band26)) (combineP (combineP Band27 Band28) (combineP Band29 Band30))))) (combineP (combineP (combineP (combineP (combineP Band31 Band32) (combineP Band33 Band34)) (combineP (combineP Band35 Band36) (combineP Band37 Band38))) (combineP (combineP (combineP Band39 Band40) (combineP Band41 Band42)) (combineP (combineP Band43 Band44) (combineP Band45 Band46)))) (combineP (combineP (combineP (combineP Band47 Band48) (combineP Band49 Band50)) (combineP (combineP Band51 Band52) (combineP Band53 Band54))) (combineP (combineP (combineP Band55 Band56) (combineP Band57 Band58)) (combineP (combineP Band59 Band60) (combineP Band61 Band62)))))) (combineP (combineP (combineP (combineP (combineP Band63 (combineP Band64 Band65)) (combineP (combineP Band66 Band67) (combineP Band68 Band69))) (combineP (combineP (combineP Band70 Band71) (combineP Band72 Band73)) (combineP (combineP Band74 Band75) (combineP Band76 Band77)))) (combineP (combineP (combineP (combineP Band78 Band79) (combineP Band80 Band81)) (combineP (combineP Band82 Band83) (combineP Band84 Band85))) (combineP (combineP (combineP Band86 Band87) (combineP Band88 Band89)) (combineP (combineP Band90 Band91) (combineP Band92 Band93))))) (combineP (combineP (combineP (combineP (combineP Band94 Band95) (combineP Band96 Band97)) (combineP (combineP Band98 Band99) (combineP Band100 Band101))) (combineP (combineP (combineP Band102 Band103) (combineP Band104 Band105)) (combineP (combineP Band106 Band107) (combineP Band108 Band109)))) (combineP (combineP (combineP (combineP Band110 Band111) (combineP Band112 Band113)) (combineP (combineP Band114 Band115) (combineP Band116 Band117))) (combineP (combineP (combineP Band118 Band119) (combineP Band120 Band121)) (combineP (combineP Band122 Band123) (combineP Band124 Band125))))))) (combineP (combineP (combineP (combineP (combineP (combineP Band126 (combineP Band127 Band128)) (combineP (combineP Band129 Band130) (combineP Band131 Band132))) (combineP (combineP (combineP Band133 Band134) (combineP Band135 Band136)) (combineP (combineP Band137 Band138) (combineP Band139 Band140)))) (combineP (combineP (combineP (combineP Band141 Band142) (combineP Band143 Band144)) (combineP (combineP Band145 Band146) (combineP Band147 Band148))) (combineP (combineP (combineP Band149 Band150) (combineP Band151 Band152)) (combineP (combineP Band153 Band154) (combineP Band155 Band156))))) (combineP (combineP (combineP (combineP (combineP Band157 Band158) (combineP Band159 Band160)) (combineP (combineP Band161 Band162) (combineP Band163 Band164))) (combineP (combineP (combineP Band165 Band166) (combineP Band167 Band168)) (combineP (combineP Band169 Band170) (combineP Band171 Band172)))) (combineP (combineP (combineP (combineP Band173 Band174) (combineP Band175 Band176)) (combineP (combineP Band177 Band178) (combineP Band179 Band180))) (combineP (combineP (combineP Band181 Band182) (combineP Band183 Band184)) (combineP (combineP Band185 Band186) (combineP Band187 Band188)))))) (combineP (combineP (combineP (combineP (combineP Band189 (combineP Band190 Band191)) (combineP (combineP Band192 Band193) (combineP Band194 Band195))) (combineP (combineP (combineP Band196 Band197) (combineP Band198 Band199)) (combineP (combineP Band200 Band201) (combineP Band202 Band203)))) (combineP (combineP (combineP (combineP Band204 Band205) (combineP Band206 Band207)) (combineP (combineP Band208 Band209) (combineP Band210 Band211))) (combineP (combineP (combineP Band212 Band213) (combineP Band214 Band215)) (combineP (combineP Band216 Band217) (combineP Band218 Band219))))) (combineP (combineP (combineP (combineP (combineP Band220 Band221) (combineP Band222 Band223)) (combineP (combineP Band224 Band225) (combineP Band226 Band227))) (combineP (combineP (combineP Band228 Band229) (combineP Band230 Band231)) (combineP (combineP Band232 Band233) (combineP Band234 Band235)))) (combineP (combineP (combineP (combineP Band236 Band237) (combineP Band238 Band239)) (combineP (combineP Band240 Band241) (combineP Band242 Band243))) (combineP (combineP (combineP Band244 Band245) (combineP Band246 Band247)) (combineP (combineP Band248 Band249) (combineP Band250 Band251)))))))) (combineP (combineP (combineP (combineP (combineP (combineP (combineP Band252 (combineP Band253 Band254)) (combineP (combineP Band255 Band256) (combineP Band257 Band258))) (combineP (combineP (combineP Band259 Band260) (combineP Band261 Band262)) (combineP (combineP Band263 Band264) (combineP Band265 Band266)))) (combineP (combineP (combineP (combineP Band267 Band268) (combineP Band269 Band270)) (combineP (combineP Band271 Band272) (combineP Band273 Band274))) (combineP (combineP (combineP Band275 Band276) (combineP Band277 Band278)) (combineP (combineP Band279 Band280) (combineP Band281 Band282))))) (combineP (combineP (combineP (combineP (combineP Band283 Band284) (combineP Band285 Band286)) (combineP (combineP Band287 Band288) (combineP Band289 Band290))) (combineP (combineP (combineP Band291 Band292) (combineP Band293 Band294)) (combineP (combineP Band295 Band296) (combineP Band297 Band298)))) (combineP (combineP (combineP (combineP Band299 Band300) (combineP Band301 Band302)) (combineP (combineP Band303 Band304) (combineP Band305 Band306))) (combineP (combineP (combineP Band307 Band308) (combineP Band309 Band310)) (combineP (combineP Band311 Band312) (combineP Band313 Band314)))))) (combineP (combineP (combineP (combineP (combineP Band315 (combineP Band316 Band317)) (combineP (combineP Band318 Band319) (combineP Band320 Band321))) (combineP (combineP (combineP Band322 Band323) (combineP Band324 Band325)) (combineP (combineP Band326 Band327) (combineP Band328 Band329)))) (combineP (combineP (combineP (combineP Band330 Band331) (combineP Band332 Band333)) (combineP (combineP Band334 Band335) (combineP Band336 Band337))) (combineP (combineP (combineP Band338 Band339) (combineP Band340 Band341)) (combineP (combineP Band342 Band343) (combineP Band344 Band345))))) (combineP (combineP (combineP (combineP (combineP Band346 Band347) (combineP Band348 Band349)) (combineP (combineP Band350 Band351) (combineP Band352 Band353))) (combineP (combineP (combineP Band354 Band355) (combineP Band356 Band357)) (combineP (combineP Band358 Band359) (combineP Band360 Band361)))) (combineP (combineP (combineP (combineP Band362 Band363) (combineP Band364 Band365)) (combineP (combineP Band366 Band367) (combineP Band368 Band369))) (combineP (combineP (combineP Band370 Band371) (combineP Band372 Band373)) (combineP (combineP Band374 Band375) (combineP Band376 Band377))))))) (combineP (combineP (combineP (combineP (combineP (combineP Band378 (combineP Band379 Band380)) (combineP (combineP Band381 Band382) (combineP Band383 Band384))) (combineP (combineP (combineP Band385 Band386) (combineP Band387 Band388)) (combineP (combineP Band389 Band390) (combineP Band391 Band392)))) (combineP (combineP (combineP (combineP Band393 Band394) (combineP Band395 Band396)) (combineP (combineP Band397 Band398) (combineP Band399 Band400))) (combineP (combineP (combineP Band401 Band402) (combineP Band403 Band404)) (combineP (combineP Band405 Band406) (combineP Band407 Band408))))) (combineP (combineP (combineP (combineP (combineP Band409 Band410) (combineP Band411 Band412)) (combineP (combineP Band413 Band414) (combineP Band415 Band416))) (combineP (combineP (combineP Band417 Band418) (combineP Band419 Band420)) (combineP (combineP Band421 Band422) (combineP Band423 Band424)))) (combineP (combineP (combineP (combineP Band425 Band426) (combineP Band427 Band428)) (combineP (combineP Band429 Band430) (combineP Band431 Band432))) (combineP (combineP (combineP Band433 Band434) (combineP Band435 Band436)) (combineP (combineP Band437 Band438) (combineP Band439 Band440)))))) (combineP (combineP (combineP (combineP (combineP Band441 (combineP Band442 Band443)) (combineP (combineP Band444 Band445) (combineP Band446 Band447))) (combineP (combineP (combineP Band448 Band449) (combineP Band450 Band451)) (combineP (combineP Band452 Band453) (combineP Band454 Band455)))) (combineP (combineP (combineP (combineP Band456 Band457) (combineP Band458 Band459)) (combineP (combineP Band460 Band461) (combineP Band462 Band463))) (combineP (combineP (combineP Band464 Band465) (combineP Band466 Band467)) (combineP (combineP Band468 Band469) (combineP Band470 Band471))))) (combineP (combineP (combineP (combineP (combineP Band472 Band473) (combineP Band474 Band475)) (combineP (combineP Band476 Band477) (combineP Band478 Band479))) (combineP (combineP (combineP Band480 Band481) (combineP Band482 Band483)) (combineP (combineP Band484 Band485) (combineP Band486 Band487)))) (combineP (combineP (combineP (combineP Band488 Band489) (combineP Band490 Band491)) (combineP (combineP Band492 Band493) (combineP Band494 Band495))) (combineP (combineP (combineP Band496 Band497) (combineP Band498 Band499)) (combineP (combineP Band500 Band501) (combineP Band502 Band503)))))))))

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

/-- A round with k cuts, allowing the identity when k is zero. -/
def Pieces (x y k : ℕ) : Prop :=
  ∃ bs : List (List ℕ), bs.flatten = (Nat.digits 10 x).reverse ∧
    (∀ b ∈ bs, b ≠ []) ∧ bs.length = k+1 ∧
    y = (bs.map fun b => Nat.ofDigits 10 b.reverse).sum

theorem trivial_pieces {x : ℕ} (hx : 0 < x) : Pieces x x 0 := by
  have h : Nat.digits 10 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
  exact ⟨[(Nat.digits 10 x).reverse], by simp, by simp [h], rfl, by simp [Nat.ofDigits_digits]⟩

theorem pieces_zero {x y : ℕ} (h : Pieces x y 0) : y=x := by
  obtain ⟨_ | ⟨b, _ | ⟨c,l⟩⟩,hf,_,hl,he⟩ := h
  · simp at hl
  · simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hf
    simpa [hf,Nat.ofDigits_digits] using he
  · simp at hl

theorem decimal_blocks {j x : ℕ} (hx : 10^j ≤ x) :
    (Nat.digits 10 x).reverse = (Nat.digits 10 (x/10^j)).reverse ++
      (Nat.digitsAppend 10 j (x%10^j)).reverse := by
  have hv : 0 < x / 10^j := Nat.div_pos hx (by positivity)
  have hc := Nat.mod_lt x (show 0 < 10^j by positivity)
  rw [← List.reverse_append, Nat.digitsAppend,
    Nat.digits_append_zeroes_append_digits (by decide) hv,
    Nat.add_sub_cancel' ((Nat.digits_length_le_iff (by decide) _).mpr hc), Nat.mod_add_div]

theorem extend_pieces {q x y k : ℕ} (hq : decimal q) (hx : q ≤ x)
    (h : Pieces (x/q) y k) : Pieces x (y+x%q) (k+1) := by
  obtain ⟨j,hj,rfl⟩ := hq
  obtain ⟨bs,hf,hb,hl,he⟩ := h
  let b := (Nat.digitsAppend 10 j (x%10^j)).reverse
  have hlen : b.length = j := by
    unfold b
    rw [List.length_reverse, Nat.length_digitsAppend (by decide) j
      (Nat.mod_lt _ (by positivity))]
  have hb' : b ≠ [] := by intro e; rw [e,List.length_nil] at hlen; omega
  refine ⟨bs ++ [b], ?_, ?_, ?_, ?_⟩
  · rw [List.flatten_append, hf, decimal_blocks hx]
    simp [b]
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hb a h
    · exact List.mem_singleton.mp h ▸ hb'
  · simp [hl]
  · simp [he,b,Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits]

theorem enlarge {x m n : ℕ} (hc : CollapsesWith x m) (h : m ≤ n) : CollapsesWith x n := by
  obtain ⟨r,z,k,h0,he,hs,hk⟩ := hc
  exact ⟨r,z,k,h0,he,hs,hk.trans h⟩

def Pending (x b m : ℕ) := ∃ k y, k ≤ m ∧ Pieces x y k ∧ CollapsesWith (y+b) (m-k)

theorem start_round {x b m : ℕ} (hx : 0<x) (h : CollapsesWith (x+b) m) : Pending x b m :=
  ⟨0,x,by omega,trivial_pieces hx,by simpa using h⟩

theorem finish_round {x m : ℕ} (h : Pending x 0 m) : CollapsesWith x m := by
  obtain ⟨k,y,hk,hy,hc⟩ := h
  simp only [add_zero] at hc
  by_cases hz : k=0
  · subst k
    rwa [← pieces_zero hy]
  · exact enlarge (one_more (show Step x y k from ⟨by omega,hy⟩) hc) (by omega)

theorem take_piece {q x b m : ℕ} (hq : decimal q) (hx : q ≤ x)
    (h : Pending (x/q) (b+x%q) m) : Pending x b (m+1) := by
  obtain ⟨k,y,hk,hy,hc⟩ := h
  refine ⟨k+1,y+x%q,by omega,extend_pieces hq hx hy,?_⟩
  rwa [add_right_comm, Nat.succ_sub_succ_eq_sub,add_assoc]

def walk : ℕ → ℕ → ℕ → ℕ → Bool
| 0,x,b,_ => Nat.ble (Nat.add x b) 9
| j+1,x,b,t =>
  if Nat.ble (Nat.add x b) 9 then true else
  let q := den (Nat.land t 15)
  let a := Nat.div x q
  let c := Nat.add b (Nat.mod x q)
  let v := Nat.shiftRight t 5
  Nat.ble q x && (if Nat.beq (Nat.land t 16) 0 then walk j (Nat.add a c) 0 v else walk j a c v)

theorem small {x m : ℕ} (h : x ≤ 9) : CollapsesWith x m :=
  ⟨0,fun _ => x,fun _ => 0,rfl,show x<10 by omega,by simp,by simp⟩

theorem walk_ok {m x b t : ℕ} (hx : 0<x) (h : walk m x b t = true) : Pending x b m := by
  induction m generalizing x b t with
  | zero => exact start_round hx (small (Nat.ble_eq.mp h))
  | succ m ih =>
    rw [walk] at h
    split at h
    · rename_i he
      exact start_round hx (small (Nat.ble_eq.mp he))
    dsimp only at h
    rw [Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨h₁,h₂⟩ := h
    have ht : 0 < x / den (Nat.land t 15) := Nat.div_pos h₁ (by unfold den; change 0<10^(_+1);positivity)
    apply take_piece (den_decimal _) h₁
    split at h₂
    · exact start_round ht (finish_round (ih (Nat.add_pos_left ht _) h₂))
    · exact ih ht h₂

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

/-- 26-bit records. Values below 2^25 specify up to five cuts. The other values give positions in the shorter table. -/
def marks : ℕ := eval% (([
  0x800011c10406480001181082460844a0020906080001160000440410198108a48042292200004308430801082470422920110e800410198108a480843084210c21800010810406608430c42104e180001041082558000100108a480420950108c0308409842104e1042091e00003f0410194108247042091e00003e041019410824780000f410404680000f200003b80000e810825504120d200003980000e2000037042091e000036044402200003580000d010406680000ce00003280000c410406580000c200002f80000b8108255042095600002d041019a00002c80000ae00002a041019a0000290410196000028800009e0000268000096000024800008e0000228000086000020800007e00001e800007600001c800006c210821800006a00001980000620000178000058104065041019600001580000520000138000048210821084208421082104102120000110410212000010800003e00000e8000034108a4308440c4108246800003200000b042091c108a4804101941082470410198104066041019a00000a0420918108a8004103081082558000024108247041019010824780000201082470420956000007082402a0000068000016000004041019600000308102081040640843086000002084400410824404231481006260424180210c31041019a0000010423050108a48042305200000008430802108210420910108c14,
  0x803088200c2208030881082440845080010c3480001c4010c3480001c200006f04220cc10883304220ce00006e80001b410824480001b010807380001ac1080730420914108247042091c1082470443a08210403042091c200c2280001a8108833042091021142080001a4108833042091010824480001a200006708450802114200420910108244042091010824404220cc108833800019a0000658000192000063800018810824404101541082460410192000061042091a000060800017e00005e8000174104064040189810883304120d01048340420914110e8204220cc21142004220cc1088330420910108833800017200005b0843a8410824404220cc1040550420954108245042091c200c220845080200c2208030882114200420910110e8204220cc108a48042091010883304209101082440420914108245042091c211420042205410824404209101082440c620001088330420910108073042091c10824404201cc108245084300600005a042091010883304111cc10883304209101040460422054108c1404201cc108833800016410824404201cc108073042091200005800420d0108245800015c10824680001581082448000154110274042091c210c01800015200005380001482110108000146000050042305200004f800013a00004d800013200004b042091410825580001281082550420956000049042091a000048,
  0x42091e0000c20443a0a0000c1800030010824480002fe0000be80002f4100626042091e0000bc042091c1088330443a0a0000bb042091e0000ba042091c110e820443a0810824404209120000b980002e20000b780002da0000b580002d021128080002ce0000b2042091e0000b1042091010824480002c010824480002be0000ae80002b60000ac80002ac10062680002aa0000a980002a20000a78000298108c0880002960000a4800028e0000a280002860000a000430d200009f800027a00009d084508200009c800026e00009a04220cc1088338000266000098800025c10883304220cc108244042091010824404120d020c833800025821142004111cc210c208000254108c03042300c108c0304220cc1088150420912000094800024c108244800024a0000918000240108245042091600008f800023a00008d042095200008c042091411086004209101082470420954108245084100e00008b04209141082448000228211420042091200008980002220000870420910108244800021a0000850410196000084800020e00008280002041040558000200108a430410198100626040189810062680001fc110e80040189a00007e042091e00007d040189a00007c042091e00007b80001ea0000790410196000078042091e00007780001da0000750845080210403084100c21040304220cc10062680001d20000730422922000072,
  0x80004620001178000458110e61800045600011404120d021068008430860001138000448210e820843a0a000111042091c1082470844a02000110800043c1088150410194100635042091c108247042091c108a4804018d4400635042292010063504018d4108a48042295600010e040189a00010d800043200010b04018d600010a0422920108a48800042410063580004204006350422920108a48800041c108a48800041810062604229541006358000416000104800040c100635042292200010280004041006260401898108a558000400100635042091c108247042091e0000ff80003f8108a4880003f60000fc80003ec10824780003e810824780003e410062680003e010824780003de0000f680003d60000f480003ce0000f280003c60000f080003be0000ee042295410063580003b60000ec80003ae0000ea80003a60000e8800039e0000e680003960000e4800038e0000e28000384010c340401898100626040189a0000e0800037e0000de04229560000dd04229220000dc04229220000db800036a0000d98000360108a550422954108a55800035e0000d680003560000d4800034e0000d280003460000d0800033e0000ce80003360000cc800032e0000ca04209120000c980003220000c7800031a0000c5800031010825408400d01082540843a082106740843a08110e820443a08108244042091c108247800030c108c08,
  0x44398410063580005c200016f80005ba00016d04439841006350420954108255042091600016c0422920100635042091c1082470422920108247042292010824780005ac108a4804018d600016a0844a00108a5580005a410062680005a0100635800059c108a48800059a00016580005902106800422920110e80800058c100626042295410063504120d200016280005860001600422954108a55800057e00015e800057600015c800056e00015a8000566000158800055c108a55800055a0001550824180108247042095410062604018981082558000550100635042091c104065800054c108247042091e0001528000544108247042290c110e828000540110e82800053e00014e800053600014c800052e00014a8000524108a438000520111060800051e00014680005141082478000512000143042091c110e82800050a000141800050200013f042091200013e80004f600013c04209101082470420954100635042095600013b80004ea00013980004e200013780004da00013580004d200013380004c810881580004c410825504209541082450420914100626040189a00013080004be00012e042095600012d80004b200012b80004aa00012980004a20001270420954108255042095600012604209560001250420956000124800048e0001228000486000120800047e00011e044398600011d800047200011b800046a000119,
  0x443084110e820443084110c21042091c110c210443084200c220443084200c41800068c108a48042091c108a480843080210c210843084110e820843084200c22800068810406604419cc10406404220cc210ea108031041082478000684100834042091e0001a0800067c208e800420914108c52800067a00019d042205600019c042205600019b084005010824404209141082450844084210e8208440c4208e8004111cc104065800066a0001998000660108815800065e0001960422054200c228000656000194800064e00019280006460001900422054108815800063e00018e800063410881504220541088150422054108815800063200018b800062a0001890422056000188800061c108c52042205600018604111cc10824404209101082448000616000184800060c1088150422054108815042205600018204209102110000420910108815042091c1082458000606000180046114811845204a104a00017f80005fa00017d042205600017c0420910108815084088c200c22081015200017b04209181090600422054210e820420914210821041020c1040830824180100635042091c10063580005e8108a43042290c104065042095410063580005e410063504018d600017880005de000176042290c10063580005d4108a43041019600017480005cc10881504018d600017204018d60001710420954108a800824180100635,
  0x800071e0001c60401898108247040189a0001c5042091e0001c4042091c108247800070e0001c2042091e0001c180007020001bf0422920104473040189a0001be80006f60001bc80006ec10447304111ce0001ba80006e41006260401898100626040189a0001b8042091e0001b708450802114200803088200c220803088200c220803088200c220803088200c2204430860001b60803104210403084100c100626084100c100626084100e0001b5084100c210c010843004211420084100c210c010803088200c220803088200c220803088200c220803088200c220420918318022041019421140080006d021027504229201044730443a081006260401898108247084308410447308430841082440843084210c2104111cc10447380006ce0001b20443a0a0001b180006c20001af040189a0001ae80006b60001ac0803088200c220803088200c220443084200c220443084200c220443084110c210803088210c210843084200c220843084110c210803104111060084100c21040380006ac21040304230520001aa80006a60001a8800069c200c220803088200c220803088210c01800069821027508409d60001a504101943188000c620001082550420918110e820810208110c210410118200c220803088204082084300410824504209141110020444100108245042091010824504209101082450844a00108a48042091e0001a4,
  0x80008003180220c6008831802280007fe0001fe80007f4318021042091c21141004101941006260843a08210e82042091c108247042091c108247044218010404680007f20001fb80007e810824704631020001f980007e010824704220cc10824780007de0001f680007d60001f404022520001f3042091a0001f280007c410824604220cc100626041011810404604230220001f080007bc108c0804230220001ee80007b4108c08042091e0001ec042091e0001eb80007aa0001e980007a0210ea1800079e0001e680007960001e404230220001e3800078a0001e10423020108c0880007820001df800077a0001dd8000770108833800076c21040304220cc2104030410118121801040189a0001da80007660001d80c6000a0001d70c600083180210c60100200c220803088200c220803088200c22800075a0001d580007520001d3800074820906004209182114000410194108245042091010824504209160001d10844a00110e8204018981006260401898100626042091c100626040189a0001d0040189a0001cf04018981006260401898100626800073810062680007360001cc800072c110263040189a0001ca0843a08110e820401898110e820401898100626042091c104473040189810062604209181006268000724100626040189810824780007201006260401898100626040189810062604018981006260401898100626,
  0x80009a2000267800099a00026504229220002640422922000263800098a000261800098200025f800097a00025d8000970108245800096c108245800096a0002598000962000257800095810825504209541082558000956000254800094e000252800094410825504209181040460401898100626040189a000250800093e00024e800093600024c800092c10824680009281082468000926000248800091e0002468000916000244800090e000242800090600024080008fc10824680008fa00023d80008f200023b80008ea00023980008e0108c0880008de000236042302010824680008d600023480008ce00023280008c600023080008bc10824680008ba00022d80008b200022b80008aa00022980008a2000227800089a0002258000892000223800088a000221042091a000220042091a00021f800087a00021d800087200021b800086a000219800086021980004209160002170c60084100626040189a00021608439842104038000854210403084100e000214084100c111033084100e000213084100c2104600423020211009084402600021280008441006260423022000210800083e00020e042302200020d800083200020b800082a0002090803088200c2200430d2000208800081e000206800081410824680008101040460423020108c08800080c208c090823024108246042091810824680008081082450444026000201,
  0x8000b3a0002cd8000b320002cb8000b2a0002c9042091e0002c88000b1c1082478000b1a0002c58000b120002c38000b0a0002c18000b020002bf8000afa0002bd8000af20002bb8000ae81082468000ae60002b88000adc1108608000ad81082478000ad4108247042091c1082448000ad01082448000ace0002b28000ac60002b08000abe0002ae8000ab60002ac8000aae0002aa8000aa60002a8042091a0002a7042091c10824404111cc10447304220ce0002a604111ce0002a58000a901006260410118100626042091e0002a3040189a0002a2042091e0002a18000a8200029f8000a781082478000a741082478000a701082470443a08110e82042095600029b040189810404604018981006268000a6a0002998000a601088338000a5c108247042091e0002968000a560002948000a4e0002928000a460002908000a3c1082478000a3a00028d8000a3200028b8000a2a0002898000a220002878000a181088338000a160002848000a0e0002828000a0600028080009fe00027e0803088200c220803088200c220803088200c220c6200200027d80009f200027b084300600027a08320cc209012042091810824680009e410824680009e010824604209560002770420954100626040189a00027680009d600027480009cc108c0880009c810824580009c600027080009bc10824580009ba00026d80009b200026b80009aa000269,
  0x401898108247042091c1082478000c62000317042091010824704209560003160410118104046040189a0003158000c520003138000c4a0003118000c4200030f0402250110860044218200030e042091a00030d042091e00030c042091c1082478000c2c1082478000c2a0003098000c220003078000c1a000305042091a0003048000c0e0003028000c060003008000bfe0002fe8000bf4100626042091c1006260401898108247042091c108255042091c108244042091c1082558000bf01006260401898100626040189810062604018981006260401898100626041011810824704018981006268000bec1006260401898108247040189810824704018981082478000be81082478000be4108247042091c108247042091c100894042091e0002f88000bde0002f68000bd60002f48000bce0002f20420910108247042091c108247042091c108247042091e0002f10443a0a0002f00443a081040658000bbe0002ee8000bb41082478000bb20002eb8000ba81082478000ba60002e8042091e0002e7042091e0002e6042091e0002e5042091c1040650443a0a0002e40443a0a0002e30443a0810406504209560002e28000b860002e08000b7c1008948000b7a0002dd8000b701082558000b6c108246042091c1040468000b6a0002d98000b620002d78000b5a0002d58000b501082478000b4c1082478000b4a0002d18000b420002cf,
  0x4018981006268000d9a000365040189a0003648000d8e0003628000d860003608000d7e00035e8000d7600035c041019a00035b8000d6a0003598000d620003578000d5a0003558000d520003538000d4a0003518000d40108a550422954200c220803088200c220803088200c220803088200c22080308a00034f04229541006268000d3a00034d042292200034c042295600034b8000d2a0003498000d220003478000d1a0003458000d120003438000d0a0003418000d0200033f042091820d00a083402820d00a8000cf81082468000cf410824604209181006268000cf200033b04420ce00033a8000ce60003388000cde0003368000cd60003348000cce00033208241820003318000cc01082458000cbe00032e8000cb600032c8000cae00032a8000ca60003288000c9c1082458000c9810824504018d6000325080308a000324040189810063504101941006260843a081006260843a081040658000c8c108247042091e0003228000c84104473042091c108247042091c108247042091e000320042290c104065042091c10824704421801082470443a081006260843a08210e820443a0810062604111cc100626042091c210e82042091c210e820843a08108247042091e00031f042091c108247042091c1108600443a0a00031e8000c7600031c042091e00031b042091c1082478000c68108833042091a0003190401898108247,
  0x8000f3e0003ce8000f360003cc8000f2c200c2204101941040658000f28100626040189a0003c900418d60003c88000f1e0003c68000f160003c48000f0e0003c28000f060003c08000efc108a558000efa0003bd0401898100626040189810062604018980206358000ef20003bb040189a0003ba040189a0003b98000ee01006268000edc100626042091e0003b6040189a0003b58000ed20003b300418d60003b28000ec60003b000418d60003af04229201082478000eba0003ad04229220003ac8000eac108a488000ea81082478000ea41082478000ea20003a78000e9a0003a58000e90108a550422954108a558000e8e0003a28000e860003a00422920108a488000e7e00039e042295600039d040189810062604018981006260401898100626040189a00039c04018981006268000e6c1082468000e6a0003998000e620003978000e5a0003958000e520003938000e4a0003918000e4200038f8000e3a00038d8000e3200038b8000e2a0003898000e220003878000e1a0003858000e120003838000e0a0003818000e0200037f8000dfa00037d8000df200037b8000de8108a488000de60003788000dde0003768000dd4108a808000dd20003738000dca0003718000dc010083404020d200036f8000dba00036d8000db200036b8000da81006268000da41006260422956000368084508200036704229541006260401898100626,
  0x401898210e82042091c104473042091e00042504111cc108247042091c1082478001090108247042091c110e82042091e000423042091200042204018981006260401898100626040189a000421040189830063504018981082478001080108247041019600041f04018981006260401898100626800107a00041d8001070108247042091c1082470c018d600041b800106a0004198001062000417800105a000415042091e000414042091e000413042091e000412042091e000411042091e000410800103e00040e800103600040c800102e00040a8001026000408800101e0004068001016000404800100e0004028001004100626042091c108a55800100010824704018981006260401898100626040189a0003ff042091c100626040189a0003fe042091c1006268000ff41006268000ff01082478000fec108a488000fe81082478000fe41082478000fe20003f704229560003f68000fd60003f404229201040658000fcc108a55040189a0003f28000fc41006260401898108247040189a0003f08000fbe0003ee8000fb41082478000fb20003eb8000faa0003e9042091e0003e88000f9c1082478000f9a0003e58000f920003e38000f8a0003e18000f820003df8000f7a0003dd04229220003dc8000f6e0003da8000f660003d804111ce0003d78000f581044738000f560003d408450801006268000f4e0003d28000f460003d0,
  0x42095600046f042091600046e80011b600046c80011ae00046a042091600046980011a0108245800119e000466800119600046404209541082550420954108255800118c10824504018d410824580011881088150422054110e6104430220004610443022000460800117e00045e800117600045c800116e00045a8001166000458800115e0004568001156000454800114c108815800114a0004510c6000a000450800113c3180400c6200200044e0c6000a00044d0c60008318002800113200044b0c601003180020c6000a00044a80011243188000c620003188000c62000110e61044398431800280011203188000c6008431802108450020004470c60008210c20800111a00044504120d2000444800110c2090600824180108245800110a0004410410194108247044308410824704430860004400410194104065041011a00043f80010f8110c2180010f600043c0410118108c08042302031804080010ec2108310c60084108c0880010e810824510018d4100635040189830063504018d600043910018d600043880010de00043680010d600043480010cc1006350401898020635040189a00043280010c4108a4880010c200042f80010ba00042d00418d41006260401898108a48040189810062600418d600042c80010ac108a480401898100626040189a00042a80010a6000428800109e0004260844a0010062604111cc210e82,
  0x800131e0004c680013160004c404220cc1088150443a001082450443a020004c3042095410824404209160004c280013041082550420954104046041011a0004c004220ce0004bf80012fa0004bd80012f20004bb80012ea0004b980012e20004b7044218010883304439860004b680012d60004b480012ce0004b280012c60004b080012bc210ea180012ba0004ad0c620020004ac0c040820004ab0420914108a55042095421140080012a8108a4380012a60004a80422954108255041011a0004a7800129810825580012960004a404230220004a30420914108c0880012881082450420954100894042091410404680012860004a0800127e00049e0423020108a43042302200049d8001270108c08800126e00049a8001266000498800125e00049680012541008948001250210660800124c108815800124a0004910423022000490800123e00048e8001234110c0804220ce00048c800122e00048a80012241088158001222000487800121a000485042091810824504209160004840420954108245800120c108255042095410824504209141082450401898100626041011a0004828001204108255800120200047f00430d0108245042091600047e042091600047d80011f200047b80011ea000479042091600047880011de00047680011d410824580011d200047380011c8108255042095410825504209560004710420956000470,
  0x401898104046042091c108255800147e00051e042091c108255042095600051d0c209541040460410118108a438001470110860800146e00051a042290e0005198001462000517800145a0005158001452000513042290c108244800144a0005118001440110860800143e00050e042091410824504229541082550420914108a55042095410824504209141006260401898108247041011810824580014341082470420914108247042091e00050c800142c108255800142a0005098001420108245800141e000506042091e0005050420916000504042091c108a43042091c100894042091e000503800140810825504209541082550420956000501042095600050004209560004ff04209160004fe0402250110e6104439860004fd04439860004fc042091010824780013ec108247042095410825580013e8110e6104220560004f980013e20004f780013d811086080013d60004f480013ce0004f280013c60004f080013be0004ee042290e0004ed80013b20004eb80013aa0004e980013a20004e7800139a0004e580013920004e3800138a0004e180013820004df8001378108a4380013760004dc0442180104854800136e0004da0842180108a4380013660004d8800135e0004d604421820004d580013520004d3800134a0004d180013420004cf800133a0004cd80013320004cb800132a0004c90443984110e618001320108815,
  0x420956000572042095600057180015c200056f042095600056e80015b600056c80015ae00056a80015a6000568800159e00056608418ce0005658001592000563800158a000561800158200055f800157a00055d800157200055b800156a000559800156200055708418ce0005568001556000554800154e0005528001546000550800153e00054e800153600054c800152e00054a8001526000548800151e000546042091a0005458001510108246800150e00054204209141082450420914108c080423022000541042302200054080014fc108c0880014fa00053d042205600053c80014ec10063580014e8108245042091410824580014e410824580014e0108245042091600053704209141006350420916000536082418200053580014d200053380014ca00053180014c200052f04018d410063580014ba00052d80014b010406480014ac010c3404209501040650410194210e8280014a810824780014a4104065042091c104065042091c108247042091c108247042091e000528042290e0005270843a08108247042091c108247042091e00052604421801082450843a08104473042091c1040460843a08210e82042091c1082470423020108247042091c1082470843a08210e828001494108247042091e00052404018d4104473800148c10447304111cc11086004111ce0005220843a86000521042095410824704418ce000520,
  0x80017b20005eb80017aa0005e980017a20005e7800179a0005e580017920005e3800178a0005e180017820005df0421150108454800177a0005dd04211520005dc800176e0005da80017660005d8800175e0005d680017560005d4800174e0005d280017460005d0800173e0005ce80017360005cc800172e0005ca80017260005c8800171e0005c680017160005c4800170e0005c280017060005c080016fe0005be80016f60005bc80016ee0005ba80016e60005b880016de0005b680016d41040660420954210680042091410825404209120005b480016ce0005b280016c60005b00841a0021063380016be0005ae80016b60005ac80016ae0005aa80016a60005a8800169c10825504209560005a604209560005a504209560005a4800168e0005a280016860005a0800167e00059e800167600059c800166e00059a8001666000598800165c108a80800165a0005958001652000593800164a00059104220541088728001640108c08800163e00058e0422054100626800163410824500430d0010c340420914108255042095600058c04209541082550420914108245800162e00058a8001626000588800161c108245800161a0005858001612000583800160a0005810420954108255800160200057f80015fa00057d80015f200057b80015ea00057980015e200057780015da00057580015d20005730422a001082550420954108255,
  0x800199a0006650422054100834042205600066404221ca00066380019881088158001986000660800197e00065e800197600065c800196e00065a04220ce0006598001962000657800195a000655800195200065380019481088158001946000650800193e00064e800193600064c800192e00064a8001926000648800191e0006468001916000644800190e00064280019060006400841a0010881504220cc10881580018fe00063e80018f410881580018f010881504220cc108815042290e00063b80018ea00063980018e200063780018d810881580018d600063404220cc10881580018ce000632042205600063180018c200062f80018ba00062d80018b200062b80018aa00062980018a2000627040189a00062604018981082458001894108255800189200062380018881082450420954108255042095600062180018801082550401898100626800187c100626040189a00061e04120d200061d042091600061c042091600061b800186a0006198001862000617800185a0006158001852000613800184a000611800184200060f800183a00060d800183200060b800182a0006098001822000607800181a0006058001812000603800180a00060180018020005ff80017fa0005fd80017f20005fb80017ea0005f980017e20005f780017da0005f580017d20005f380017ca0005f180017c20005ef04439820005ee04211520005ed,
  0x8001be20006f78001bda0006f58001bd20006f38001bca0006f18001bc20006ef8001bba0006ed8001bb20006eb8001baa0006e98001ba20006e78001b9a0006e58001b920006e38001b8a0006e18001b820006df8001b7a0006dd8001b720006db8001b6a0006d98001b620006d7042290e0006d68001b560006d48001b4e0006d28001b460006d08001b3e0006ce8001b360006cc8001b2e0006ca8001b260006c88001b1e0006c68001b160006c48001b0e0006c28001b060006c0042290e0006bf8001afa0006bd8001af20006bb8001aea0006b98001ae0108a43042290c108a438001ade0006b68001ad60006b4042290c108a43042290e0006b38001aca0006b18001ac20006af8001aba0006ad8001ab20006ab8001aaa0006a98001aa20006a78001a9a0006a58001a920006a38001a8a0006a18001a8200069f8001a7a00069d8001a70108a438001a6e00069a8001a660006988001a5e0006968001a560006948001a4e0006928001a460006908001a3e00068e8001a3600068c8001a2e00068a8001a26000688042290e0006878001a1a0006858001a120006838001a0a000681042290c1040658001a0200067f041019600067e80019f600067c80019ee00067a80019e600067880019de00067680019d600067480019ce00067280019c600067080019bc108a4380019ba00066d80019b200066b80019aa00066980019a2000667,
  0x420914010c34042290c1082450420914108a438001dd20007738001dca0007718001dc200076f8001dba00076d8001db200076b8001daa0007698001da200076704209160007668001d94108a438001d920007638001d8a0007618001d8200075f8001d7a00075d8001d7200075b8001d6a000759041019410825504209541082558001d601082550420956000757042095600075604209560007558001d501082558001d4e0007528001d460007508001d3e00074e8001d3600074c8001d2e00074a8001d260007488001d1e0007468001d160007448001d0e000742042290e000741042290e0007408001cfe00073e8001cf600073c8001cec1082550420954108255042095600073a04209560007398001ce20007378001cda00073504101960007348001cce00073204209560007318001cc200072f044398200072e0401898100626040189a00072d8001cb01006268001cae00072a8001ca60007288001c9e0007268001c960007248001c8e0007228001c860007200410198108a438001c7c108a438001c7a00071d8001c7200071b8001c6a0007198001c60108a438001c5e0007168001c560007148001c4e0007128001c46000710042290e00070f8001c3a00070d8001c3200070b8001c2a0007098001c220007078001c1a0007058001c120007038001c0a0007018001c020006ff8001bfa0006fd8001bf20006fb8001bea0006f9,
  0x8001f860007e08001f7e0007de8001f760007dc8001f6e0007da8001f660007d88001f5e0007d68001f560007d404209560007d38001f4a0007d18001f420007cf8001f3a0007cd8001f320007cb8001f2a0007c98001f220007c7042091c108c148001f1a0007c58001f1010824704209541082558001f0c1082558001f0a0007c18001f00108c088001efc108a438001efa0007bd042290c108a438001ef20007bb8001eea0007b98001ee20007b78001eda0007b5042290e0007b48001ecc108a438001eca0007b18001ec20007af8001eba0007ad042290e0007ac8001eae0007aa042290e0007a98001ea01088158001e9e0007a68001e960007a48001e8e0007a28001e860007a0042290c108a43042290e00079f8001e7a00079d8001e7200079b8001e68108a4304220560007998001e620007978001e5a0007958001e50108a438001e4e0007928001e460007908001e3c108a43042290c108a438001e381088158001e34108a4304221ca00078c8001e2e00078a8001e2600078804220560007878001e181088338001e14108a4304209541082558001e120007838001e0a00078104209541082558001e0200077f042095600077e04018981082450401898108245042091410824504018981006268001df41006268001df0100626042091600077b040189a00077a040189a0007798001de20007778001dda0007750420914010c34,
  0x42290e000846800211600084404018981082470420956000843042091c108247042091c1040650420956000842042091c1006260410118100626040189a00084104101181006268002100108247040189a00083f040189a00083e042091e00083d80020f010824780020ee00083a80020e6000838042091e00083780020d810824780020d410824780020d010824780020ce0008320443a0a00083180020c0110e8280020be00082e80020b600082c80020ac10824780020aa00082980020a0108247800209c10824704101960008268002096000824800208c1082478002088110e828002084110e82800208200081f800207810406580020741044730401898104046040189a00081c800206e00081a042290c108a438002066000818800205c1044738002058108a438002054104473042290e000814800204e0008128002046000810800203e00080e800203600080c800202c100834800202a0008098002022000807800201a0008058002012000803044218200080280020060008008001ffe0007fe8001ff60007fc8001fee0007fa8001fe4108a438001fe0108a43042290c108a43042290e0007f78001fda0007f58001fd20007f38001fca0007f18001fc20007ef8001fba0007ed04111ce0007ec042290e0007eb8001fa8104473042290c1040658001fa60007e804020d20007e78001f9a0007e58001f920007e304220ce0007e2,
  0x42091c104065800221c1082470410194210e8204101941008340410196000886042290c108a43042290c104473800221410824780022101082470843a08104065800220c10447304111cc10447304111ce00088204111cc1044738002204108245040189810062604018981006260420914100626042290c108a430401898108247800220200087f0410194108247042091c108245042091c108a43041019410406580021fa00087d042091e00087c042091c104065042292200087b041019600087a0401898108a43040189810062680021e4108247042091c108247042290c108247042290e00087880021de00087604201ce00087504201cc108a43042290e000874042091e000873042091c108a4380021c8108a43042290c108247042091c108a43042290e000871042290e00087080021bc10406580021ba00086d80021b200086b042091e00086a80021a6000868042290e000867800219a0008658002190108a43800218e0008628002184108a430410196000860800217e00085e800217600085c042091c108a43042091c108a43042290c110e820420910110e82800216c104065800216a000859042290e000858800215c108a43042290e000856042290e00085580021520008538002148108a4380021460008500442180211280800213c108a43800213a00084d042290e00084c800212e00084a8002124108a438002122000847,
  0x80023e60008f880023de0008f604101960008f580023d20008f380023ca0008f180023c20008ef80023ba0008ed80023b20008eb80023aa0008e9041019a0008e8800239c010c34800239a0008e580023920008e3800238a0008e18002380108244044098c110263800237c210680800237a0008dd0422a001082450443a020008dc0401898010c34800236e0008da8002364108a5504229560008d8800235e0008d68002354108a5580023520008d3800234a0008d180023420008cf800233a0008cd80023320008cb800232a0008c980023220008c78002318108a8080023160008c4800230e0008c280023060008c080022fe0008be80022f60008bc80022ee0008ba80022e60008b880022dc21063380022da0008b580022d20008b308418ce0008b280022c60008b080022be0008ae80022b60008ac80022ae0008aa80022a4108a5580022a20008a704229560008a680022960008a4800228e0008a280022860008a0800227e00089e800227600089c800226e00089a04229560008998002260108a55800225e000896800225600089404231481080730420916000893800224a000891800224200088f800223a00088d800223200088b800222a0008890843a08104065042290c108a430401898210e820843a081082470410194108a438002220210e8204101941082470843a08108a43042290c108247042091c108a43042091c100834,
  0x800258410063504018d600096004018d4108a480401898300635042091c10063510018d600095f042091e00095e0c018d600095d800257010063504018d600095b8002568400635800256410824704229220009580422922000957041019600095604018d600095510018d6000954800254e0009528002546000950800253e00094e800253600094c04111cc100635800252c104473800252a00094980025220009478002518104473800251600094404209101006350422954100635040189810063510018d6000943800250a000941800250200093f08018d600093e80024f600093c04018d410063580024ee00093a10018d600093980024e20009370422920108a4880024da00093580024d200093380024ca00093180024c200092f80024b810063580024b600092c10018d600092b80024aa00092980024a2000927800249a000925041019810881504020d010083404220560009240401898100626040189a000923040189a0009228002484108a550422954108a55800248200091f800247a00091d800247200091b042295600091a040189a0009198002460100626800245e0009168002456000914800244e0009128002446000910800243e00090e800243600090c800242c104066800242a0009098002422000907800241a00090580024120009030841a02000902800240600090080023fe0008fe80023f60008fc80023ee0008fa,
  0x420954108255042290e0009a704220560009a68002694108a43042290e0009a4800268c108a4380026881082450420914110e610420914108245042095410825504209160009a1042290e0009a00420954108255042091600099f04221d4110e61042290c110e610420954108a43800267a00099d800267200099b800266a00099980026620009978002658108a4304441820009958002652000993800264a000991042290e000990042290e00098f8002638108a43800263600098c800262e00098a042290e0009898002620110e61800261e0009860422054108a43800261600098404220560009838002608110e8004209141082450420914108245800260600098080025fe00097e044305200097d80025f200097b084398600097a042290e00097980025e2000977084102010881580025d81082550422956000975042095600097404209541082450420954108245044418200097380025c8108815042091600097180025c200096f042091c110e6104018d600096e042095410824580025b410406504430841082450420914210e610420954110e6104209141040650420954110e61042290e00096c80025ac10406580025aa00096980025a0110e610410194110c21042091410825504209141040550420954108245800259e0009660843a860009658002592000963800258810881504220541088150422054108a43042290c108247,
  0x80027aa0009e980027a0108a43800279e0009e68002794108a438002790210680800278e0009e280027860009e0042205410881504220560009df800277a0009dd042290c108815042290c108815042290c10825580027720009db04120d0104834800276a0009d904439860009d8800275e0009d680027560009d4800274c1106330420954108255800274810807380027460009d0800273c209060082418020900304209160009ce800273410406504101941040650410194108247042091e0009cc042290c108a4304020d0100834042290c108a43042290c108247083085410824704209541082450410194108255800272e0009ca042091410406504209560009c90c2095410825580027220009c78002718108a438002714108a438002710108a4304101960009c3800270a0009c1042290e0009c0042290c108a4304101960009bf80026f8108a4380026f4108a4304220cc1088150844a0010881580026f01082450443984108245044398410824504209160009bb80026ea0009b9042290c108a4380026e20009b780026d8108a4304439860009b580026d20009b3042290c108a430443984208e8080026c8108a43042290e0009b1042290e0009b004020d20009af80026b810083480026b4108a43042290c100834042290c108a4380026b0108a4380026ae0009aa04020d0108a4304439860009a9042091410825504209160009a8,
  0x4018d41082550420954100635042095410063510018d6000a3980028e010063504018d4108a4310018d4108a43042290e000a3780028da000a3580028d2000a33042290e000a32042290e000a31042290c108a43042290c10406580028c2000a2f042290c108a4380028b8100635042290c108a430444182000a2d042290e000a2c042290c108a43041019410881580028ac108a43042290c108a4380028a8108815040189a000a29040189810483480028a2000a27042290e000a26042290e000a258002892000a23800288a000a218002880104065800287e000a1e042290e000a1d8002872000a1b042290c1040658002868110e6180028641006268002860108a43800285e000a168002856000a140444182000a130841a02000a128002846000a10042290c108a43042290c108a43800283e000a0e8002836000a0c800282e000a0a042290e000a098002822000a07042290c108a43042290e000a068002816000a04800280e000a028002806000a0080027fe0009fe042290c108a43042290e0009fd042290e0009fc80027ee0009fa042290c108a43042290c108a4380027e4108a43042290c108a4308440060009f808120d20009f7041019810824504209560009f680027d410406680027d20009f380027ca0009f180027c021068080027bc1082450420914108a43042095410825580027ba0009ed04209560009ec040189a0009eb,
  0x42091c10824480029c6000a7080029bc1082440420912000a6e80029b410824480029b2000a6b80029aa000a6980029a2000a670420914108815042091c10824704111ce000a668002996000a64040189a000a630841a0010062680029881082468002986000a60800297e000a5e8002976000a5c800296c1088158002968108815042091c118a410841a001082470845000108a430823026000a59042290c108a43042290c108a43042290c108a430443984108a430443984108a43042290c108a43042290c2090600420914108a43042290c1088150823024208c0908241802110018002962000a57800295a000a55800295021068008411c4108073042091c209060041019410083404018d4100635041019410063504018d410406504101941040650410194108a43042290c10063510018d4108a43042290e000a5304018d4108a438002948400635042290c108a43042290c108a430410196000a518002942000a4f042290e000a4e042290e000a4d042290c108a43042290c108a430410196000a4c042290c108a43042290e000a4b042290c108a43042290c104065042290c108a43042091e000a4a80029241082470844006000a48800291e000a468002916000a44800290c10062604018d6000a42042091e000a4108308541006358002902000a3f80028fa000a3d80028f2000a3b0410196000a3a04020d020c2150410194108245,
  0x422056000acc8002b2e000aca8002b26000ac88002b1c10824604209102108310843082000ac68002b16000ac48002b0c1044738002b0a000ac18002b02000abf8002afa000abd8002af2000abb8002aea000ab98002ae2000ab70422056000ab68002ad6000ab48002ace000ab2042091e000ab1042091e000ab08002abe000aae04220ce000aad8002ab2000aab8002aaa000aa9042292010881504220541082468002aa01088158002a9e000aa60422056000aa504220cc1088158002a90200c220803088200c220803106000aa38002a8a000aa18002a80108247042091c108a480422922000a9f042091e000a9e042091c1082470422920108247042292010824704220541088150422056000a9d8002a72000a9b0420912000a9a8002a66000a980420912000a978002a5a000a958002a52000a938002a4a000a918002a401082448002a3c1082478002a3a000a8d8002a32000a8b04101181082468002a281088150422056000a898002a2010447308030883188008002a1e000a86042091c1082478002a16000a840422922000a838002a08108a488002a04108a48042091e000a8080029fe000a7e80029f6000a7c042091e000a7b042091e000a7a80029e6000a78042091c108247042091e000a77042091e000a7680029d6000a74042091c10881580029cc108247042205410881580029c8108815042091c20c407042091c108247,
  0x8002c6e000b1a8002c66000b188002c5e000b168002c56000b148002c4e000b128002c46000b100422056000b0f8002c381082478002c341008348002c301082470422056000b0b8002c2a000b098002c22000b078002c1831802a0423148108c528002c16000b048002c0e000b028002c06000b008002bfc31802a0c600a831802a04020d031802a042091e000afe042091e000afd04020d2000afc0422054108245042205410881504220541088158002bec1082458002be8108815042095010825404209503184010c620003184010c62000318800042091e000af9042091e000af88002bdc1082470422056000af68002bd43100290c400a43100298002bd2000af38002bca000af18002bc2000aef8002bb81044738002bb6000aec8002bae000aea8002ba6000ae88002b9e000ae68002b96000ae48002b8e000ae28002b841082470422a0c31802a0c600aa000ae0042205410824504220541088158002b7e000ade042091e000add042091c1082470443a02000adc0420912000adb8002b68108a48042091010824404209181088330420910110c608002b641082440420912000ad88002b5e000ad68002b56000ad4042290c108a4304241481090528002b4c109052042290c108a438002b4a000ad18002b40108a438002b3c10881504221c8108a4304209102014600805180108c520423148108c52042290e000ace042290e000acd,
  0x4111cc108c148002d901082478002d8c1040678002d8a000b618002d80100834042091e000b5f04220ce000b5e8002d76000b5c8002d6e000b5a8002d64108c038002d62000b578002d5a000b558002d52000b530422056000b52042091e000b518002d42000b4f042091c1088158002d3810083404220541088158002d341082478002d32000b4b8002d281088150422056000b498002d201088158002d1c1088158002d1810883304230501088338002d141082540420910210680042091c10825404209501082540420952000b448002d0e000b428002d06000b40042091e000b3f04020d2000b3e04101981082478002cf6000b3c8002cec108a488002cea000b39042091c108a48042205410881504220ce000b380420950108254042091c10824704020d01088158002cdc10881504201cc10807304201cc3100290420912000b3604020d01040670423052000b350402252000b348002cce000b328002cc6000b308002cbe000b2e8002cb6000b2c8002cac2194010420910100834042091e000b2a8002ca6000b288002c9e000b268002c94108c520423148108a838002c90108a8304209101008348002c8c100834042091e000b220422a0c1008348002c86000b200423148108815042205410447304220541088158002c7c1088150423050108c148002c78108815042091e000b1d042091e000b1c04020d03188000c62000104067,
  0x8002e4e000b928002e46000b908002e3c21027508409d4108c14041011a000b8e041011a000b8d8002e32000b8b8002e281082468002e241082468002e201082558002e1c110c210420954100626040189810062604018981040468002e1811027504409d42114008002e14110c218002e12000b838002e082114000845000110c218002e0410825504209542114000443084210c0104209181082460843004210c01040189810824608430842114000422054108a48042091a000b808002dfc1082478002dfa000b7d042091c210275040189810062604409d6000b7c8002dec1082470410196000b7a041019410824704101941040650401898108247042091e000b798002de021027508409d42102758002ddc108a488002dda000b750802a02000b740422054210ea10845040210ea104220cc210c01042091c1082470423050111060044340010447304220cc108c1404230501108338002dcc108a8304020d010083404111cc108c148002dc8108c08042314a000b71042305011106004230501110608002dc010881504220ce000b6f042091e000b6e008115c2194018002db4108c148002db0108c140422a0c108c5204020d0108c1408409d41082470420918200c4104101181082460803106000b6b042091e000b6a04209182102088002da420901204231481088158002da2000b678002d9a000b65042305010883308420c4100834,
  0x8002f52000bd3040189810824704018981006268002f4821027508409d41006268002f441006260401898100626040189a000bd00401898100626040189a000bcf8002f381006268002f36000bcc8002f2e000bca8002f26000bc88002f1e000bc68002f16000bc404018981006268002f0e000bc28002f042114008002f02000bbf8002ef8209002082400801089404018981006260042252000bbd8002ef2000bbb00422501082468002ee81082468002ee6000bb88002ede000bb6042091a000bb58002ed01082558002ecc210275040189a000bb204409d41082550042250108c1404018981006260401898100626040189a000bb18002ec2000baf8002eba000bad8002eb2000bab8002ea81102758002ea41102758002ea2000ba78002e9a000ba58002e90110c218002e8c0106358002e8a000ba18002e80110c218002e7c110c218002e7a000b9d04020d010825504018981006268002e72000b9b08409d421027508409d4200c220803088200c2204018d41082460443084108073041019410406504101941040650420914104065041019410406504209541006260410194108247042091a000b9a08409d421027508409d4108255042091c1082470844a002102758002e6410883308008981082470410194100626041011a000b988002e5e000b968002e5410062604101182114008002e502090120823a001040460401898100626,
  0x800309a000c250422956000c24800308e000c228003086000c20800307e000c1e8003076000c1c800306e000c1a8003066000c1804018981006260401898100626040189a000c17800305a000c158003052000c13800304a000c118003042000c0f80030381006260420912000c0d040189810062604409d6000c0c800302e000c0a0845082000c098003022000c07800301a000c0504409d6000c04800300c1006350410196000c02042091e000c01042091c1044738003000104473042091c1044738002ffc108a480420918108833042091c100626041019410062604018981082478002ffa000bfd040189810062604101181082478002ff2000bfb8002fe81008348002fe6000bf88002fdc108a480422920108a4804018981082470401898100626040189a000bf604111cc10062604018981044738002fd4100626040189a000bf404229201006268002fcc1082478002fc810824608409d4100626042091a000bf108409d6000bf08002fbc100626040189a000bee040189a000bed04420cc1006260401898100626040189a000bec041011a000beb04018981006260c028d6000bea040189a000be98002fa01040658002f9e000be68002f96000be48002f8c01089404230501006260401898100626040189a000be2040189a000be18002f82000bdf8002f7a000bdd8002f72000bdb8002f6a000bd98002f62000bd78002f5a000bd5,
  0x42091e000c5c800316c21140008409d41006260422054100626041011a000c5a80031641044730410196000c58800315c1040460845002000c5608430a4104046042091821086008421801082460420918108815040189810404680031541040468003150104046042290e000c5380031480110e08003146000c500422056000c4f04209181006260401898104046041011811027504409d421140080031381040658003134108255800313010824504018d6000c4b0845002000c4a0845002000c4980031202104e1041011810406504209181088150420914108245800311c10824504230201082550420916000c46041011a000c450423020018c40042302031800204111cc10824608420c41098120422054104065042292010406504101941040660420918209060040189a000c44040189a000c43800310a000c418003102000c3f80030f810062604111cc10824780030f41082460420918108246040189810062604111cc10062604018981040650823a00108246042091c10447380030f2000c3b80030ea000c39040189810062604111ce000c3880030dc1006260402252000c3680030d4108247042091e000c340401898100626040189810062680030ce000c3280030c6000c3080030be000c2e80030b6000c2c0410198104066082400a000c2b04101181006260401898100626040189810062680030aa000c2980030a2000c27,
  0x80032fa000cbd80032f2000cbb80032ea000cb980032e2000cb780032da000cb580032d2000cb380032c810824580032c4108a4304409d411027580032c011027580032bc10825580032ba000cad80032b2000cab041015410825580032a810824504018d410883304209181006350422054100626040189810062680032a4100626040189a000ca800418d6000ca7800329a000ca58003290108246800328e000ca28003286000ca0800327e000c9e8003276000c9c800326e000c9a8003266000c98800325e000c968003256000c94800324e000c928003246000c90042091a000c8f800323a000c8d8003232000c8b800322a000c89800322001063504018d6000c8780032181088158003216000c84800320e000c8280032041044730401898104046040189a000c800420956000c7f80031f821027508409d410825580031f4100626041011810062680031f2000c7b80031ea000c7980031e2000c7780031da000c7580031d2000c7380031ca000c7180031c2000c6f0803088200c22080308810824680031b81082450401898108c0880031b6000c6c80031ae000c6a0410156000c6980031a02114000845040108815800319c108246042091a000c660423022000c658003190108246800318e000c6200418d41088158003186000c60082418010824504018d6000c5f0410196000c5e04101941040650420956000c5d042091c108245,
  0x8003420211400800341e000d068003416000d04800340c100635800340a000d0104220541082450420914100626041011821027508409d41082558003402000cff08409d42102750420956000cfe0401898100626041011810447304018981044730401898104046040189a000cfd80033f2000cfb80033ea000cf980033e2000cf780033da000cf580033d2000cf380033ca000cf180033c2000cef80033ba000ced80033b0100626040189a000ceb0410118211400084504021140080033aa000ce980033a2000ce7800339a000ce5800339021140004020d2000ce3800338a000ce18003380100635800337e000cde8003374110e618003372000cdb084500011103380033681110338003366000cd808240081088150422054108246800335e000cd600422501082450420954108245800335410883304220541088150402252000cd4800334c10824680033481082460423022000cd1042091a000cd0042091a000ccf8003338108c0804101941082468003336000ccc800332c10824680033281008948003326000cc804018d41088150845040108815800331c10824680033181040658003316000cc4800330c108c0880033081082460422054108246042091810824504209141082450420956000cc10841a001082450401898100626040189810404604018981040460410118100626040189a000cc0040225010404680032fc100626,
  0x4111cc21140004111cc1082450443984108247042091c108247800356a000d59042091810824604018981006268003560104055800355c10404604101181040460402250210860800355811086080035541082468003550108246800354e000d528003546000d50800353c1082468003538108a438003536000d4c800352e000d4a0842182000d4908421801088158003522000d4780035181082460410194100626800351410825504209141006350410196000d440420956000d43042091410824504018981006260401898100626800350810404604018981006260c028d41006268003506000d4080034fe000d3e80034f6000d3c80034ee000d3a80034e411027504409d41102750420956000d3880034de000d3604111ce000d350410156000d3404111cc10062604111cc1006260401898104046041011a000d33041011810447304111cc10404680034c810083480034c6000d3080034bc10824680034ba000d2d80034b2000d2b042091a000d2a04111cc108a4380034a410824604111cc108a4380034a2000d27800349a000d258003492000d23800348a000d218003482000d1f800347a000d1d8003472000d1b042091a000d1a80034641008348003460210860800345c110860800345821086080034541008348003452000d13800344a000d118003442000d0f80034381088150845002000d0d8003432000d0b800342a000d09,
  0x80036b6000dac80036ae000daa80036a6000da8800369e000da680036941082468003692000da3800368a000da18003682000d9f800367a000d9d8003672000d9b800366a000d998003662000d97800365a000d9508418cc1082548003652000d93800364a000d918003642000d8f800363a000d8d8003630108255800362e000d8a8003626000d88800361e000d868003616000d84800360e000d828003606000d8080035fe000d7e04409d4200c22080308821068080035f6000d7c80035ee000d7a042091a000d7980035e010824680035de000d7680035d410824680035d010824680035cc1082460420918108246042091810824680035ca000d7180035c2000d6f80035b810063504018d410063504018d410824580035b410824504018d410063504018d42040840c60088100626080308810406504101941082470410194108247042091c104473041019410824704111cc10406504018d410063580035b010824704101941040650401898100626042091e000d6b041019410406580035a8100626042091c10447380035a6000d68800359c104065042091e000d66042091c104065042091e000d658003590108a43800358c1040650410118104065040189810062604101181044730401898104473800358a000d61042091c1040658003580104065042091e000d5f040189810447304111cc211400800357a000d5d8003572000d5b,
  0x402252000e218003882000e1f800387a000e1d8003872000e1b800386a000e198003862000e178003858100635040189810062604018981006268003856000e14800384e000e128003846000e10800383e000e0e8003836000e0c800382e000e0a8003826000e08800381e000e068003816000e04800380e000e0280038041082448003802000dff80037fa000dfd80037f2000dfb80037ea000df980037e2000df780037da000df504018d6000df480037ce000df280037c4108245042091410062680037c010062680037be000dee80037b6000dec80037ac10824480037aa000de90803088200c2280037a0210680800379e000de680037942106330841a0010881504220542106808003792000de30841a00108a430420954108244042091a000de2042091a000de1042091a000de0800377c108246800377a000ddd80037701082460420918108815800376c108246800376a000dd98003760108246800375e000dd6800375410405580037501006260401898100626040189a000dd3800374a000dd18003742000dcf800373a000dcd8003732000dcb800372a000dc98003722000dc7800371a000dc58003712000dc3800370a000dc18003702000dbf80036fa000dbd80036f2000dbb80036ea000db980036e01102750410156000db780036d8108246042091a000db504018d6000db480036ce000db280036c6000db080036be000dae,
  0x8003a4a000e918003a4010824604111ce000e8f042290c1044738003a3a000e8d8003a32000e8b8003a2a000e898003a22000e878003a181008348003a16000e848003a0e000e828003a06000e8080039fe000e7e042091a000e7d80039f2000e7b80039e810824680039e4108a43042290e000e780420918108a43042290e000e7780039da000e7580039d0108a8080039ce000e720422a0010824680039c410405580039c2000e6f80039ba000e6d80039b2000e6b042091a000e6a80039a6000e68800399c100834800399a000e658003992000e63800398810083404221c81082460422056000e618003982000e5f800397a000e5d8003972000e5b800396a000e598003962000e57800395a000e55042091a000e54800394e000e528003946000e50800393e000e4e8003936000e4c800392e000e4a8003926000e48800391e000e468003916000e440422056000e4304020d0108815800390a000e410422a02000e40042205410881580038fc1008340422056000e3e80038f410083480038f01088330401898100626040225010062680038ee000e3a0420956000e3980038e01040460401898100626040189a000e3780038da000e3580038d010062680038ce000e32042091010824480038c6000e3080038bc10447380038b810447380038b6000e2c80038ae000e2a80038a6000e28800389e000e268003896000e24800388e000e22,
  0x4020d2000ee58003b92000ee38003b8810447300420d2000ee18003b82000edf8003b7a000edd8003b701088338003b6e000eda8003b66000ed88003b5e000ed604440cc211400042091410062604230201082470401898108245042091c10825504018d41006268003b56000ed48003b4e000ed28003b44100635040189a000ed08003b3e000ece8003b36000ecc04111ce000ecb8003b2a000ec98003b201006268003b1e000ec68003b16000ec48003b0c1006258003b0a000ec18003b00200c220420918108815042290c50003714000de000ebf0401896000ebe8003af41006258003af2000ebb0420954104046041011a000eba8003ae41082468003ae0108a43041011a000eb78003ad81082468003ad4108a4304220541088150422056000eb4042091a000eb38003ac8100625040189410062604209141006260420914100626042091410062604420cc1082558003ac410062604018981006260401898104046040189a000eb08003abe000eae8003ab41082458003ab2000eab8003aaa000ea98003aa2000ea78003a9a000ea58003a92000ea38003a8a000ea18003a801088338003a7e000e9e8003a76000e9c042290c11027504409d411027504101541040558003a6e000e9a042290c108255042091010824604018981006260401898100626040189a000e99042091a000e98042290e000e978003a5a000e958003a52000e93,
  0x8003cfa000f3d0410196000f3c8003cec2112800844a00108246042290e000f3a8003ce6000f38042091c1082468003cdc108a43042290c108a43042290e000f368003cd6000f348003cce000f328003cc6000f3004020d2000f2f8003cba000f2d04101941082478003cb0108a43042091c108a430410196000f2b8003ca82112808003ca6000f2804111ce000f270401894108246042290e000f268003c96000f248003c8e000f220420918108a43042290e000f218003c82000f1f04020d2000f1e8003c76000f1c042091a000f1b042290e000f1a042290e000f198003c601040658003c5e000f168003c541088158003c52000f138003c4810883304018981006268003c44104065042091c11083304101941082470420914108255042091c10062604111cc10447304018981006268003c42000f0f8003c3a000f0d042091e000f0c04111cc10824704111ce000f0b8003c2a000f090410196000f088003c1e000f06042091e000f050402252000f040410196000f03042091c1040658003c0a000f01041011810062604111ce000f008003bfc10062604020d2000efe8003bf6000efc8003bee000efa04111ce000ef904111ce000ef88003bde000ef68003bd6000ef48003bce000ef28003bc6000ef08003bbe000eee8003bb41044738003bb01044738003bac10447304111ce000eea0401896000ee98003ba2000ee704020d2000ee6,
  0x8003e3a000f8d8003e32000f8b8003e281044738003e26000f888003e1e000f868003e16000f848003e0e000f828003e06000f808003dfc100626040189a000f7e8003df6000f7c8003dec1006260410198104066040189a000f7a8003de4108a558003de2000f778003dda000f758003dd2000f738003dca000f718003dc2000f6f8003db810083404020d2000f6d0420912000f6c8003dae000f6a8003da4100626040189a000f688003d9e000f668003d96000f648003d8e000f628003d86000f6004101981006268003d7e000f5e8003d76000f5c8003d6e000f5a8003d66000f588003d5e000f560410210104084042091c110e60042091e000f5504018d6000f54042290e000f538003d4810063504018d4100635082418020906004101941006268003d441040650410196000f500401898100626040189810447304018d410062504111cc100625042091c1040658003d3c1006258003d381006258003d36000f4c04111ce000f4b04111cc1044738003d28100626042091c210e82040189a000f4904111cc10447304111ce000f48042091c10447304101941044738003d1e000f4604111cc10062504111ce000f458003d1010406404209181082460401898108245040189810062604018981040658003d0c108247041019410824704101941082478003d081040650410196000f4104111ce000f4004111cc1006268003cfc108a43,
  0x443084110c218003f52000fd304018d41088150422056000fd20443086000fd18003f401082458003f3e000fce8003f36000fcc8003f2c1082458003f28108247042091e000fc904209541082550420914108a438003f22000fc70420914210c210843084104065042290c2104e18003f1a000fc58003f101008348003f0e000fc28003f06000fc08003efe000fbe0c0302821082108420c6000fbd042314821083108420c6000fbc042314821082104220541088330410198108a4304439802118200443a0010062604018981006250401898100625082418020906004111cc21068004111cc100626042091e000fbb8003ee810824704111ce000fb904111ce000fb804101941044738003edc1044738003eda000fb58003ed2000fb38003ec810447300420d2000fb18003ec0210c010401896000faf8003eba000fad8003eb010447304018940108348003eac0106358003eaa000fa90401898100626040189850003714000dc50003714000de000fa88003e9e000fa6042091c1006260410196000fa58003e90100626040189a000fa304018941040650410196000fa28003e841040658003e82000f9f042091010062604018981006258003e7a000f9d8003e7001063504018941040668003e6e000f9a8003e66000f988003e5e000f968003e56000f948003e4c1044738003e48108a5504018981006268003e441044738003e42000f8f,
  0x420914104065042290c108073042290c1040650410194108a4304101960010050844a0010406504209160010040410118108a43800400c108245041011810447304111ce0010028004004104473084500200100004111cc10447304209141082450410194100626044218011086004209141082450420914108245041011810824504209141082450420954108255041011a000fff042091410824504209141082550420956000ffe041011a000ffd8003ff2000ffb8003fe8108a438003fe6000ff88003fde000ff68003fd41108608003fd021086004421802108608003fcc2114008003fc8108245042091410404604111cc10447304101181082458003fc6000ff08003fbc1044730845002000fee8003fb410447304111ce000fec08450001088158003fac1088150422054108a430843a84108255041011810881508421801088158003fa8210ea10422056000fe9042290c108a4300418d41088158003fa2000fe78003f981082450420914108245042091410824504209141082450420914108a4304209541082458003f941082450420916000fe48003f8c10824504209541082550420916000fe20443084108255042091410881508450001040468003f840106350422054108a438003f82000fdf0845000108245042290e000fde8003f76000fdc8003f6e000fda8003f66000fd88003f5e000fd68003f540110e00443084110c21,
  0x800414200104f800413a00104d800413200104b800412a00104904111cc108a43042290e00104804111cc108a43042290c100625800411e00104604020d200104580041101088150845002001043800410a001041800410200103f80040fa00103d042205600103c80040ee00103a00430d2001039042095600103880040dc10825580040d8211410084300600103580040d200103304020d20010320401898108815042091010825480040c4210633042205421068080040c200102f80040b821068008418ce00102d042091010089480040b200102b80040a8110e61042091010824504209160010290420914108245040225010824580040a01040550420956001027042091410089400430d010824580040981082450410154108255800409410824404018d600102404220542114000443986001023800408a001021800408200101f800407a00101d800407200101b80040681008348004064108815044398600101808418cc108815800405e00101604220541082450420954108245800405410824580040520010138004048110e61800404600101008418cc108815800403e00100e800403600100c0841a00210633042095600100b0420914108255042091410825580040281082450845040110e6100418d41106338004026001008800401c21141004018d41082450420914108245800401810824504018d4108245042290c210674,
  0x4011cc1082450420954108a43042290c10062680042a411086004220cc108a43042290e0010a8800429e0010a680042960010a4800428e0010a280042860010a004020d200109f042290e00109e800427600109c042290e00109b042290e00109a04020d20010998004260210680800425e0010968004256001094042290e001093800424a001091800424200108f042290c10083480042381088150422054108244040189a00108d8004230100834800422c108a43084218200108a8004226001088800421e0010868004216001084800420e001082042290e001081800420200107f80041fa00107d04020d0108a43042290e00107c042290e00107b042205410083480041e8100834042290e00107980041e010881580041de0010760422054108a43042290e001075042091410824504439841082450420914110e800420954108245042091410063504209141082450420914210e610401898104046040189a001074040189a00107380041ca00107104111ce00107004111cc10447380041be00106e80041b600106c80041ac10083480041aa00106980041a2001067800419a0010658004192001063800418a001061800418200105f8004178104473040189810062604018d600105d800417200105b04111cc104473800416a0010598004162001057800415a001055800415200105304020d200105208421801006250401896001051,
  0x80043820010df042290c108a43800437a0010dd80043720010db800436810083480043660010d8800435c104065800435a0010d580043520010d304101960010d204111cc10447304018981006258004344108a43042290e0010d0800433e0010ce04111cc100834042290c10062504111cc108a43040189410807304111cc108a430442180104473042290c21086004018960010cd040189410083404020d20010cc800432e0010ca8004324108a43042290c108a43042290c10062504018960010c80401894100834800431e0010c60401898108a4304111cc108a4304111cc10062580043160010c4042290c108a430442180108a4308421801006250845040110860042290c210860800430c010c3404209160010c204209160010c18004300010c3480042fc10406580042f810447304111ce0010bd80042f010406580042ee0010ba80042e60010b804018960010b780042da0010b504111cc10062508450020010b40845040100625040189410447304111cc1084540843a84100473042290c100625042205410881504209560010b380042ca0010b180042c20010af80042b8108a43042290c108a4380042b60010ac042290c10062504018941082450420914100473042091410824504209141082450420914100626042290c10062604011cc10047304011cc111033042290c108255042095410825504209160010ab04011ce0010aa,
  0x8004422001107800441a0011058004412001103800440810825504209101006260401898108c5204201cc10807300420d010062604201ce001101042091e00110080043fc10824580043fa0010fd80043f20010fb04018d410063504018d4108245040189810063504018d41082450401898100635042091c10063504018d410063508241801044730410194104065041019410406504101941040650410194108a4304018d4100834040189410406504018d4100834042290c1006250401894108a43041019410062580043e810062580043e4104065042290c108a43042290c108a43041019410406580043e010447304111cc10447380043dc10447304111cc104473041019410447304111cc10062504111cc10824404101941082450401898108245042091410406504209560010f680043d410406504209560010f404011cc100626042290e0010f304011cc10807380043c810406580043c410406580043c20010ef04011cc108a430401894100473042290c10881504011cc10047304101960010ee80043b60010ec0844a0010881504011ce0010eb042290e0010ea042290c108073042290c11086080043a4108a4380043a0108a430401894108a43800439e0010e604018981082458004394108245041019410825504209160010e404209160010e30410194108245800438810824504111cc10447304018981006268004384104046,
  0x42091200115b042290c10404500430d0108a438004568108a43042290e0011598004560104055800455e0011568004556001154042290c104045042290c108a43800454c108a43800454a001151800454021140a800453c108a43042290c108244044398200114e042290c108a4304220541082440420910108244800453600114c800452c100834042290c108a4380045281088158004526001148042290e001147042290c108a43042290c10825404020d20011468004514108815800451200114308418cc10824504011cc10047304101560011428004504100473800450200113f80044fa00113d80044f200113b80044e8108a4380044e41082440420910110e6080044e010824480044de00113680044d4108a43042290e00113480044ce00113280044c600113080044bc10404580044b821068080044b600112c042290c10083404020d200112b80044a8210633042205600112980044a200112708418cc1088158004498010c34800449600112400430d2001123800448a00112104418cc21068004418cc1088150420956001120800447c108a438004478108244042091600111d00430d0108245042290c104055800447200111b082095200111a80044660011180420912001117800445a0011158004452001113800444a001111042290e001110800443c108a43800443a00110d8004430210633800442e00110a0422056001109,
  0x8004684108a43800468200119f800467a00119d0442180100626042290e00119c04020d200119b800466a00119904209101082448004660108a43042290e001197800465a00119580046520011938004648108a438004644108a438004640108a43042290c1006250841a00100625800463c10062580046381008348004634010834800463200118b800462a001189042290c108a430401896001188042290c0108340410198108815800461c10083404220560011868004616001184800460c010834042091410824504209560011820420914211001040189a0011810401898100626800460200117f80045f8211001084400410062604111cc100626040189a00117d80045f200117b04018941006250401894100625041019600117a040189a00117980045e200117700430d200117680045d600117480045ce00117280045c4100625040189600117080045be00116e042091010406604111cc10062580045b421068080045b200116b80045aa00116980045a0104066800459e00116680045960011640420954010c34800458e001162040189410404604211520011618004580108a4304101145000370420910108244041019a00115f800457810062508418cc1088150422054100625042091200115d0841a00108244042290c10824508440042110010420914108a43042290c108245042290c104055042095600115c04011cc108255,
  0x800479c104065041019410062504101960011e680047960011e40860a060011e3042290c108a43042290e0011e28004784108a438004780104065800477e0011de80047760011dc800476c108a43042290c108a43800476a0011d98004760108a43800475e0011d6042290c100625042290e0011d58004750100834042290c100625042290c108a43042290e0011d3800474a0011d180047420011cf800473a0011cd042290c108a438004730108a43042290c108a43042290c10062504020d20011cb8004728108a438004724108a438004720100625042290e0011c78004718108a43042290c108a4380047160011c4042290c108815800470e0011c2042290c108a4380047060011c080046fc108a43042290e0011be042290c108a4380046f60011bc04220560011bb042290c108a43042290c1006260401898211020042095410047304011ce0011ba042290e0011b9042290c108a43042290e0011b804011cc108a43042290e0011b780046d810406580046d410062604020d20011b480046cc108a4380046c8108a43042290c108a4380046c60011b080046be0011ae040189410083480046b410062580046b010062504020d20011ab80046a8108a4380046a60011a8800469c108a430401894100625042290c108a43042290c108a43042290c10062504018960011a6040189410062504020d20011a58004690100834800468e0011a2,
  0x800480c1006250c2095421128004111cc10447300420d0104473082418021128004111cc10447304111cc1044730401894108a43042290c10824704101960012020410194104065041019410062504111cc108a43042290e00120180048001004730401894108a43042290c100625042290c10047304020d0108a4304101960011ff042290c108a43042290c108a43042290c104065040189410047304011cc108a43042290c108a4380047f8100625042290c108a43042290e0011fd80047f0108a430401894108a430401894108a43042290c108a43042290c10062504018941008340401894108a43042290c108a43042290c100625042290c10406504018960011fb040189410447304111cc10062504018960011fa80047e41006260c018d60011f880047dc104473040189410447304111cc104473040189410062504020d001083404018941044730401894010834040189410447304111cc104473040189a0011f604111cc10062504111cc10062504111cc104473042091c10824780047d60011f480047cc10447304111ce0011f280047c410447380047c0108a4304011cc10047304101960011ef0844a0010883304220cc1088330420914108a4304018981082450401898108a43042290e0011ee04101943082550841a020011ed041019410825580047b010825580047ae0011ea80047a4100626040189810062680047a0100625,
  0x42290c100625042290c108a430443984110e6104018941082450823a0200121d04018941006250401894110e6104439841006258004870110e6104020d01006250401894100625040189410083400420d01006250401894108245800486c1084548004868104045042290c108a43042290c10887204011ce001219042290c108a430845028108a4304020d01082440843984108073042091600121804211501040650401894108a4304020d01082450410196001217042290c108a4304111cc1082450420916001216042290c108a43042290c100834042290c100625042290c108a4304439841082458004854110e6104441801082450845000100473042290c108245042290c108833042290c108a4304011ce001214042205410404504439841082440401894108a4304018941008340444180108a4304209160012130422054108a430420914211400042091410845400243841084540401894100834084508010083404020d01008340423148108a43084300600121204111cc100625040189410447380048441006260401896001210800483e00120e800483600120c04111cc210ea1044098c1004730420910108244044398010824404209101008340410198108244800482e00120a04209120012090401898100834042091c110e600424380110e600410196001208040189a001207800481810824704018960012050401896001204,
  0x824180108a43042290c108a430401894108a4304018941006250824180100625040189420906004111cc1090e004243801090e0042290c108a430822a00208e8004011cc108a43042290c108a4304011cc108a430823a00108a43042290c110e61042290c208e8004011cc108a4304011cc10062504018941006250401894108a43040189410062504011cc108a430401894108a43042290c21047104011cc210471042290c108a43042290c100473042290c108a4308411c4210471042290c11106008411c41082440824080110e82044404c100626042290c108a4300420d0108a4304020d01006250410194108a4304011cc108a43042290c100473042290c1004730401894100473042290c1004730401894108a43042290c108a43042290c100473042091600122704020d01006250401894100834800489810404504018960012250c018d600122404020d0108a43042290c10062504020d0100625040189410062504020d00108340401894108a43042290c1082450443984108245040189420c215800488c20c21504211520012220420916001221800488200121f04220cc108a43042290c108a43042290c108a43042290c108a4304011cc1004738004878100473042290c10807304020d0100473042290c108a4304011cc1004730401894108a43042290c100473042290c100625042290c108a43042290c11106004201cc108a43,
  0x800492410824704020d2001248042091e0012478004918110c21044308410824404011cc108a83042091e001245800491010047304020d200124304020d20012428004906001240040189410083480048fc1008340401894108a8380048f8108a830c600a831802a0c600a810047380048f410062504011cc31802a0422a0e00123c80048ee00123a042091c1008340822a0c10447300411cc10447304111ce00123904111cc10824780048e010824704020d0208248042091c108247042091e001237042091c208248042091c208248042091c108247082092010883380048d8318800080308810824704020d20012350422056001234042091410062580048ce001232042091600123104111cc1044730401896001230042205600122f084184e00122e04209181008340410198100834042091200122d0420920108247042091c10824780048b0108c0804020d200122b0420914108c14084504010447380048a81090e00424380108a43042290c108a430081180020460042290c209060042091410404680048a421068080048a01090e00424380109060040189421068004439843094120822a001090e004243802110010824180210e6108241802106800822a00208e80042290c108a43042290c208a80042290c108a430c62904318a4104241801004730824180208e8004011cc110e610824180108a43042290c1004730824180100834,
  0x4220cc1004730420950211001042205600125e80049741006258004970200c22084410010047304011cc10047304011cc2082480822a0c1008340420918110e82042115010406404020d010047304220cc018c4000243841044730843984210821040189410883304020d010883304020d0210831800496e00125a040189401083404020d01082478004964108c1404220ce0012580420950100834800495c1082478004958108247040189410824704220cc104064042091c100625042091c10883304020d0108247042091c1008340843a80204084042091c204084042091c108247041019810824704020d0108247042091010083408430802108210803104100625084398410083404020d0100834040189410047308420c4108a830422a0c0108340422a0c108a8304011cc2106130822a0c208a830420918100625042091e00125504020d01082478004950100834044025010824704020d010824704020d0108247800494c10083404101901082470843a80108247042091c10824704020d010062504020d0108247042091c1008340843a82001252042091c1006250401896001251042091e00125004020d200124f800493831802a04220cc31802a042091e00124d042091c208248042091c1008340422054108247082092010824704220cc10825404018941082478004930108247042091c108247800492e00124a042091c108247,
  0x4220cc10083404020d02108310423050010834042091c108c1404220cc108c1404111cc21068004220cc110e6104020d0210e6104011cc10047308420cc1110600444180100473044418200126a0443400210680080314410083404020d010083404020d011106004020d010047304020d010083404020d0108c1404220cc10047304011cc21083104220cc10047380049a4108a8304011cc11106004020d0108c1404020d010047304220ce00126804020d0108c1400420d0100473042091c11106004020d0108a830423050108c140422a0c0108340422a0c208a8304011cc11106004220cc1004730444180108a8304111cc10447304209501082540841a001008340401894100834800499c10083404020d0108c14042091c10883304020d200126680049960012640820920108244800498c1084540803144210c20042091e001262042091010047304011cc10047304011cc10083404011cc10047304011cc10047308420cc108c1404011cc10047304011cc10047304020d01004738004984100625042305010047304011cc10047380049801008340422a0c2108330422a0c10047300420d200125f04441803181010c600a81006250423148200c4104011cc11106004020d010083404011cc108a83042305010083404011cc1110600422a0c1004730c60404208a83042091c108a8304230501004730422a0c1006250422a0c208a83,
  0x8004a50010635084500200129304101941082458004a4810824500418d4108245042091801063504220542106330420954010635042091401047304111cc108c1400411cc1082458004a46001290042091a00128f04209181040550420914108254042292200128e8004a341008340401898100625040189810062604018982102750401898108c520420914100626042091a00128c8004a2e00128a042091e00128904209560012888004a1c1044738004a1810447304111ce0012858004a1010881508409d4211410042091810824504209141082558004a0c1044730420918108245042091410825504209160012820420918219800084500010062504220542114108004a0410941204220cc21083104420cc11106008418cc10825404020d200128004420ce00127f80049fa00127d80049f0104473040189600127b0444180100473044418010062580049e810825404011cc11106080049e4108815042205410824504439841006250422a0e001278042091810881580049dc10062580049da00127580049d0108247042314a0012730410196001272040189810062680049c600127080049be00126e80049b420c813041021010404608430842114000420918100625042091a00126c042205600126b04209181082550420954108247042091c108a4304020d021082104011cc1110600423050111060044418010447304020d0108833,
  0x8004b081006258004b04010635042091810405504018d60012c08004afe0012be00418d60012bd00418d60012bc00418d60012bb8004ae801063504209160012b904101560012b8041015410824404101560012b70420914100625042091410406504018941082450420914108245040189410047304018960012b6040189821140004209141006268004ad41006258004ad02114000420914010635042091821140008450020012b38004aca0012b1042091410824500418d60012b0041011a0012af0410118108246042091810824600631020012ae8004ab410824404209101082450422a0c10063504018960012ac040189410062504018d4100625041015410404604018d410062504018941006258004aac104046084300421140004018941040558004aa810824604020d0110c14040189411083300418d4100626040189410062504220541006258004aa410062504018941006258004aa010062604018960012a78004a981082458004a960012a48004a8e0012a28004a8410062604018981108338004a801044738004a7c2102758004a78100626040189801063504018941006250410194104065040189410062504018941082450420914108245042091600129d040189a00129c8004a6e00129a0401894104055040189a0012998004a602114008004a5c1006268004a5a001295040189821140004209181040550401898100626,
  0x401894100625040189410062604011cc104045042290c108a4300411cc108a430401894108a430401894100625042290c10062604209181040550410114100635040189410405504018941006250401894100625040189410062504018960012e704018960012e6041011a0012e50401894100473040189410404504018941006258004b920012e3040189410062604018941006260401898100625040189410062504018941006268004b881006268004b841082448004b80100625042290c100625042290e0012df042091a0012de04018960012dd8004b720012db04018960012da0401894100625042091a0012d900411cc1040458004b60104055042091010404504018960012d704101160012d68004b560012d404101541040458004b4c1082460420918104055042091a0012d2040189410062504018d4100625040189410062504018941006250401898108247040189410062504018941006250401894108245042091410062504018941006250410154108a43040189410062504018960012d18004b401006250401894100625040189410824504018d60012cf040189a0012ce8004b3410062504018960012cc04101900106358004b2c21100104018941040558004b281006258004b260012c800418d60012c78004b1810062504018942114008004b141082450420914108245040189a0012c404018960012c30401894211410,
  0x8004c342112808004c3200130b08101502040548004c2810062608101520013098004c220013070844a020013068004c1600130408300d420405408300d600130304220541088158004c08211009082204e00130108221820013008004bfe0012fe8004bf42094408004bf02094400845080108c5210200de0012fb8004be81082458004be42110090401898108247082090c108247082090c1088150822980210c2000411cc108454084100c100625040189410062504011cc10047304011cc0104730843004104045084100c01047304011cc010834042290c108a43042290c100834042290c100625042290c21100108030d0108a43042290c108a4300411cc200c34042290c01047304011cc10047304111cc210680042290c108a438004be0108a438004bdc208254040189801047304209141006250420914100625040189410047304011cc10047304011ce0012f6042290c1004738004bd60012f404209141006258004bcc1006260420914100625042290e0012f2042290c2114008004bc60012f08004bbe0012ee04209160012ed8004bb20012eb8004ba810824504209160012e9042290c108a43042314801047304111cc010473040189410404500411cc10062504018d410062504018d4100625040189410062504220cc100625041011410062504018941006250401894210c0104018d410062504018941006268004ba0100626,
  0x180108060042018010806004201820080608020140110040046010011804004601001180400460104108200132f8004cba00132d8004cb0108c148004cac1088158004ca810062604608d20013298004ca0108c14042290e001327042205440880104018981006268004c9a0013258004c92001323042205600132204220560013218004c8030064208450803002240c00890300224042290c108a430c1010c3006420c019083002240c111843006420c111843002240841a002106800841a00210680042290c3084030c2100c020053046204c21046004018981082450c021801040650410194108815042290c10881504220541088158004c7e00131e0c2100c308403041019430840304101941088150c22900211420042290c3008410841a003084030c2100e00131d8004c7200131b8004c6a0013198004c620013178004c5810887208011c8300c2108011c820047208011c820047208011c820047208430802004720c030c420047208011c820047208011c820047208011c831466008011c83010310c040c430103108018902006240801890318100042091c30103108020cc2004720822180208860082204c210c2108250481090600c600882104608004c541040668004c501006260401898100626040189a0013138004c4810406604018981006260401898100626040189810062604018981006268004c460013108004c3e00130e,
  0x8004dd41284128004dd01284128004dcc1284128004dc812841204a10481284128004dc41284128004dc01284128004dbc1284128004db8128412042305200136d8004db0108c148004dac1284128004da812841204c00c41300318004da413003104c00c413003104c00c413003104c00c413003104c00c413003104a104813003104c00c413003104a104812841204a104a0013688004d9e0013668004d9413003104c00c60013648004d8e0013628004d8600136004c00c600135f8004d7a00135d8004d7200135b8004d6a0013598004d620013578004d5a0013558004d520013538004d4a0013518004d40108c140423050108c148004d3e00134e8004d3412841204a10481284128004d301284128004d2c12841204a104812841204a10481284128004d2a00134904a080c108c148004d20108c148004d1e0013468004d160013448004d0e0013428004d04108c1404230520013408004cfe00133e8004cf4108c14042305200133c8004cec108c148004cea0013390423050108c140423050108c148004ce20013378004cd812841204230520013358004cd0108c148004ccc108c1404230501282038004cca0013318004cc003842000e108003842018010806004201801080600420180108060042018010806004201801080600420180108060042018010806004201801080600420180108060042018010806004201801080600420,
  0x8004f0e0013c20423050108c148004f060013c08004efe0013be8004ef60013bc04230520013bb8004eea0013b98004ee20013b70423050108c148004ed81088158004ed60013b40423050108c148004ece0013b204811801204600481180120460048118012046004811801204608004ec60013b00481180108c1404811820013af04811820013ae8004eb60013ac048118012046004811820013ab8004eaa0013a98004ea01088158004e9c108c148004e9a0013a58004e920013a30423050108c140ce08043382010ce08043380110ce00443382010ce08043380110ce00443382010ce00443380118004e8a0013a18004e8200139f8004e7a00139d0410194104065042205410881504220541088158004e7200139b8004e6a0013998004e6200139704101941040658004e5a0013958004e520013938004e4a00139104101960013908004e3c1040658004e3a00138d8004e3200138b04101941088158004e2a00138904101941088158004e201088158004e1e00138604101960013858004e1200138308c00c60013828004e060013808004dfe00137e0422054108c148004df600137c8004dec1088158004de81284128004de600137804a104a00137704a104812841204a104812841204a104a00137604a1048108c1408e080423801108e004423801108e004423801104a104812841204a104812841204a104812841204a1048128412,
  0x800505200141304230520014128005044108c148005040108c140423050108c14800503e00140e041019600140d800503200140b800502810845480050260014080421152001407800501a0014058005010108245800500c12046004811820014028005006001400048118010406504101941204600481180330c00008408023006008c01803002278004ffc1040658004ffa0013fd8004ff01088158004fee0013fa04220541088150422054204027080089c1040658004fe60013f80422054108815088018022006008801803002270c1009c3002270c0089c22006008801820013f78004fda0013f504101960013f48004fce0013f204209160013f18004fc20013ef8004fba0013ed8004fb01082458004fae0013ea8004fa60013e88004f9e0013e68004f960013e48004f8e0013e28004f860013e004018981006268004f7e0013de048118012046004811801204600420914108c1404209141082458004f7412046004209160013dc04230520013db0420914108c148004f6a0013d90423050108c14048118012046004811820013d88004f5e0013d68004f54104065041019410406504101960013d48004f4e0013d28004f460013d08004f3e0013ce04101960013cd8004f320013cb04220541088158004f281088158004f241088158004f20204027081009c200227080089c204027080089c1040658004f1e0013c68004f160013c4,
  0x46114a001465042091c1082450420914108c148005190108c140423050108c14800518c118452042091c1082450461148108c140423050108c14042091c108c1404230501084540421152001462042091e00146180051801184520423050118452040189810062604211501006260401898100626800517e00145e800517600145c800516e00145a0410194108c148005166001458800515c108c1404230520014568005156001454042091c108c14800514e0014528005146001450800513e00144e800513600144c800512e00144a8005126001448800511e001446042091e0014458005112001443800510810406580051041204608005100108c14042305200143f80050fa00143d80050f200143b042305200143a0423050108c140410194108c14042115200143980050e010881580050dc100626042115200143680050d410845480050d200143380050ca00143104101960014300423050108c1480050be00142e80050b410881580050b0108c14042305010845480050ae00142a80050a6001428042091410824504611480108340421152001427800509a00142580050901082470423050108c140423050108c14800508e0014228005086001420042091c108c14800507e00141e8005074108c140423050108c148005070228060800506c118452800506a001419042115200141804211501084540421152001417800505a001415,
  0x410194108c140420914108247042091c108454042115010845404230501082450423050108c14042091c108247042305010824704230501184520423050108c14800529a0014a5042091c1082470423050108247042091c10824780052920014a3800528a0014a10461148108c14042091c108c14800528200149f800527a00149d800527022841204230501082470410194108c14800526c108247042091c1084540401898100626040189810062604018981006260401898108247042091c108247042091c108247042091c108247042091e00149a042091e0014998005262001497800525a00149504611481184528005250108247042091e001493042091c1082478005248108247800524410824704230501184528005240118452800523c1184520423050108c1480052381082478005234108247042305200148c042305200148b0423050108c14046114a00148a0461148108c148005224108c148005222001487800521a00148504211520014840401898100626040189a001483800520a001481042205600148080051fe00147e80051f600147c80051ee00147a80051e600147880051de00147680051d4108c1480051d200147380051ca00147180051c200146f042305200146e80051b600146c04018981006260401898010834040189a00146b042091c10062680051a8108247042091410824580051a6001468800519e001466,
  0x423050110c1404611481082470423050108c1404230520014c580053120014c3800530a0014c1042091c108c14800530021102004230520014bf80052fa0014bd0c530820014bc80052ee0014ba042205410406508430c4210c31046114a0014b90410194104065042091c104065042091c1040650410194104065041019410824780052e0108247041019410406580052dc1040650423050108247042091c108c1404230520014b6042091c108c14042091c108c14041019410406580052d4108c1404101960014b40420914108245042091c10824504230501082450420914108c14042305010824704209141082470420914108c1404209141082450420914108c1404230520014b380052c810824704230501082470423050108c140423050108245042091c1082450423050108c140410194104065041019410406504101960014b1042091e0014b0042091e0014af042091c1082470410194104065042091e0014ae042091c108247042091c2002270410194108c140423050108247042091c108247042091c108c14042091c108247042305011845280052b41184520423050108c1480052b010824704101941006260841380108c14041019410824780052ac1082470423050108247042091c108c1480052aa0014a904230520014a80423050108c14042091c1082470423050108c14800529c1082470423050108c140410194104065,
  0x422920108a4808101a20014f204229220014f180053c0108a4880053bc108a48041019810406680053b81040660401898100626040189810062608a118022846008a1180108c14042305030022780053b431980004230520014ec0423050108c1400420d0211001040189810062680053ae0014ea80053a4118452040189a0014e8800539e0014e680053960014e4800538e0014e280053860014e004648443198000c660001082450841a00118452800537e0014de042091c1082470422054118452040189a0014dd042305010824504018981006260401898108245042292010062680053720014db800536a0014d90c660001082450420914108c140423050108245042091421980080053620014d7800535811845204209160014d5041019410881508030d031901180053520014d304101942110010410194108815800534a0014d108320220014d008440042110010844004104065800533c104065041019410406504101960014ce0410194108c1404220560014cd80053320014cb0443050110c1404430520014ca04211501040650c53080314c200423050104065042091c11845204611481082450461148118452042091c108247042091c108247042091c1082478005324108c148005320118452800531c108247042091c108c140423050108c140423050108c1408440802110200401898108247042091c108c148005318118452,
  0x42091e00153a042305200153980054e20015370423052001536086308010845480054d410845480054d010406680054ce00153280054c410845404211501040660c210260015300c210241084540410198308409042115010406680054be00152e042115010406680054b600152c04211501040660c21024308409044508411142180054ae00152a80054a410845480054a0108815040189811027300420d001083404018981006260422920100626040189a0015270422920108a48800549a001525040189810062608440802110208005492001523800548a0015210422922001520800547e00151e800547600151c800546e00151a08440802110208005466001518800545c108a48042292010845408450020015160422920211410084504010406604230500106278005456001514004189e0015130423050108c1480054481040668005446001510800543c104066800543a00150d041019a00150c800542c104066800542a0015098005420211020800541c20022780054181006260401898210c31800541600150404230520015038005408108c148005404108c1410e108043842010e108043842010e108021102010e108200150080053fc108a480ca10481006260ca1048108a4880053fa0014fd80053f20014fb80053ea0014f980053e0108a4808a1180211410042115010845404211520014f780053da0014f580053d20014f3,
  0x423148108c52800561a001585040189810062604018981006260421152001584800560e001582800560600158080055fe00157e80055f600157c041019600157b80055ea00157904230520015780423050108c1480055de00157680055d600157480055ce001572042314a001571042091c108c52042305010062680055c200156f80055ba00156d042091e00156c042305200156b80055aa0015690c83004211001042314821140080055a0211001800559c0106278005598108c1404220543040270c0089c3002270c0089c3002278005596001564800558e001562084308421140008450002114000410194104065800558410824708450002114000845002001560800557c211001800557a00155d800557010824708430c600155b042305200155a042305010406580055641040658005560104065040189a001557040189a00155604230520015558005550108c14800554c3002270c0089c300227800554a0015510410194104066800554200154f800553a00154d0410194104066800553200154b041019600154a04101941040668005524104065041019a0015480410194104066800551c211020040189a0015468005516001544800550e00154204209141082470863080218c200863080108c14800550410824780055001082470410194100626040189a00153f80054f8100626040189a00153d80054f200153b0423050108247,
  0x42314a0015b204441020015b180056c010062680056be0015ae80056b60015ac80056ac108245041011a0015aa80056a410406580056a20015a7042305010824580056981006268005694108a4804230520015a4800568e0015a2042290c100626042091410824580056860015a00420914108247800567e00159e8005674109412042504810941204250481082450845084210c21800567200159b8005668108a43042290c1082470423148108c52042504810941204250481094408005664108245042290c218813086204c2188138005660104066800565c30840804229220015960c21024211420108008200159504230520015940423052001593084508421142104a700200159204a70001040650c83004211001041019a00159104a700010406604101942110010024384129c0004a70000090e100243842110010c830802114210845084108c520c8300410406504101941040650410194320c010c83004104065042091e0015900410194108c14042091c108c1404101941040650841a00108c14800563c2114310423050211431042305200158e041019410824704101941082478005634218c2008450c4208e80040189801083404018980108340401898100626042091c100626040189a00158c042091e00158b042091e00158a042091c108247041019410824780056241082470423148108c520423148108c148005622001587,
  0x845080108c520423148104066042115010062604018981006260443050108c5210103844040e104211501006260401898209412080418021067408419d021067408419d02106740c1038410941204121501040650401898108c1404101941006260410194108c1404230520015d8042418042042010810802044a3081128c2044a3081128c2044a30410194108a4308241801040650c0089c300227800575c108245042290c108a430410194108a43042290c108a430410194108a430410194108454042290c108c1404211501084540423050108c140423050108454042091410845404211501084540420914211040800575a0015d58005750110e610843a041084540401898108a43040189810881504018982044a30823024209003082400c108a43800574c0108348005748108a43040189a0015d100420d0108c14042091401083404211520015d0800573c010834042290c108a4304211501088150841a00108c1408111d4108492042290c108a430423050108c520843a060015ce8005734108c148005730108a43800572c108c14800572a0015c90843a04210e8180057220015c7042290c2006358005718108a43800571410824504209160015c4800570e0015c280057060015c080056fe0015be80056f60015bc80056ee0015ba80056e60015b880056dc10062680056da0015b580056d20015b304209142112800420914108245,
  0x42305020941208250482094120825048108c520825048108c140823a00108c1404230501082450423148108c520423050108c5204211520015fd0421150108c1404230520015fc80057ee0015fa04230501084540423148108c1404230501084540423050108c140421150108c140410194210c21080089c10406580057e60015f880057dc2002270423050309c100c27040301c110c070460015f680057d60015f480057cc10881580057ca0015f1042504810941280057c20015ef042504810941204060c4109412042504810941204230501040a380057b81094120425048108c1480057b60015ec04230520015eb0c2504810906004241820015ea04241803094120c25048108c140c250483040a380057a60015e8800579c3040a3800579a0015e50423050108c1480057920015e30410194108c14800578810845404211501006260401898108a43042290c108a4304439842110200443984110e61042290c430060042290c43006010c0180110e610443984108a43042290c108a43042091410824580057860015e0800577e0015de042290c108a43042290e0015dd042290e0015dc042290e0015db042290c3010210c04084108a43042290c108a43042290e0015da042290c320460082418020906008241001082450421150108c140423050108a43042290c108a430422054319800800576410845408440302114200423050108c14,
  0x422920108c14800586600161808440802110200423050108a4804439842110200c80180210680042290c20946008251802094600825180108a43800585c108a43082518020946008251803180030c6000c108a43800585a001615042290e001614042290e001613042290c21068008251802094600825180209460082518020946008251802094608005848210680040189a0016118005840108a43042290c108a43042290c2180e00844004100626800583e00160e8005834108a430422054108a43042290c108815042290c108a43042290e00160c0443984108a43042290c108a43042290c104065800582c10406680058281040658005826001608042205421142008450801082470423050108c520410194108c140423148108c5204231481082470423050108c520423050210c3108430c60016070410194108245800581810824504209141082458005814108c5204230501082450423052001604800580c108c520423148108c520423148108c520423148108c52041019410406580058081040650423148108c52041019410062604230501040650401898108c520423050108c5280058060016000423050108c140423148108c52042314810824580057fe0015fe0423148108c5204209141082450423050108c520423050108c520423148108c1404230503098200c260803098200c2608020941208250482094120423050209412,
  0x40189a00166580059920016638005988108245042305010824580059860016600423148104065042305200165f8005978108c520863080218c200863080108c52800597600165c041019600165b800596a00165980059603084090410194308409800595c308409041019430840904230520016568005954108c14800595200165304230503084090c21024108c14800594a0016518005940108c520423148108c52800593e00164e800593600164c800592e00164a04230520016498005920108c14800591e0016468005916001644800590e00164204018981006268005904108c520823a00108c14042091410824508440801082450844080108c140423148108c520423148108c520423148108c520443050110c14044305010845408440802110200423050108c14800590021102080058fe00163e80058f600163c80058ee00163a0423050108c520421150108c5280058e4108c520423050201060042115021102080058e0108c140841a0200163780058d820106080058d420106080058d0108454041019a001633042305010406580058c8104066041019a001631041019a00163080058be00162e80058b600162c80058ae00162a80058a600162804220560016278005898409c200841404218520800589430941204229220016240861482001623800588a001621800588200161f800587a00161d800587200161b042305200161a,
  0x423148208e8004018981006260401898111060042091e0016940423148108c520423148108c520423148108c520423148108c5204231481006268005a4e0016928005a44108c520423148108c140423148208e80042091c1084548005a4200168f042305200168e8005a3421902008450002110010845000108c52086308021140008450002114008005a3200168b8005a2a001689042205410881504101960016888005a1c1006260c1009c3040270c0089e0016868005a1410062608450002114000420914108c52084500021140008450002114000423148108c520420914108c520423148108c520423148108c528005a120016830423148108c528005a08108c528005a04108c520423148108c52080089c2002278005a00108c1480059fe00167e80059f41040650423050108c1480059f200167b042305010062680059e810406504230520016790423052001678042205410881504220541088150c1009c3002270c0089e00167780059d810406580059d600167480059ce001672041019600167180059c200166f0410194108815041019600166e041019600166d80059b01082450423148108c5280059ac108c520423148108c520423148108c520863080218c20086308010824504209141082450423050108c1480059a81082450410194108c140423148108c140423148108c14042091600166980059a20016678005998108c14,
  0xc214003098200c260803098200c26080309820088700021840304230501006268005a881084548005a84108c14042305010824504231481090600c25048108245042290c108a43042290c1006260841a002106800421150108245042290c210e8104209142110020841a001088150423050210680042290c108a430843a060016a0042290e00169f8005a78108a43042091600169d042091410824604803802104e100243843085000c041802044a3081128c1040650823a00010627084400421100108640041082470863080108c5208450002114008005a7200169b0863080218c2008640041200e008450002114000423148108c520423148108c5204608185082181420860508218086400410845404101981084540410198108c520423148108c5204231481084548005a681084548005a641084540823a00009501002540400950100254060016980c210244082e11020b86001697082402a0016960844004110e618005a54110e6104231481282c104018981006260480380100626040189810406504101941040650410194108c140423050104065042091c208e800c53080108c520420914108c52042091c10824504230501082450410194108c140423148108c14042091c108c520423050108c520843a04210e81041019410062604230501040650401898108c140843a04210e810863080108c520423050108247042091c108c14,
  0x108a4308620c41088158005ad81088158005ad40108340423050108a43042290c1006268005ad021027404101941082468005acc01083408409d010824600420d030106004650041040650843084108c14084508421142104230501006260443a00108245084500010881504211501006260843084210c210843084210c318005aca0016b10843a0411067304419cc111003042314a0016b08005abc3184090410194211400084500030022704650041194010845000218c200c650043002270843084210c218005ab810062608a7000229c0008a700030022704101941040650423148108c5204419cc110673044404c229c0008a7000229c008005ab60016ac8005aac108c520423050108c520841a020016aa8005aa60016a8042290c00950100254040095018005a9c3084091020b844082e18005a9a0016a5042418021068004430a4110c290443984110c600841a00108a430841a002106800841a00108a430824180209060042290c3180600841a00108a43042290c21068008450001088150401898108c140c53004108c520423148108c5204230501106730423148108c520423148108c14042314a0016a48005a8c1082450420914108c520c21024108c140c21024308500
  ] : List ℕ).foldr (fun a b => Nat.lor a (Nat.shiftLeft b 4160)) 0)

def tag (i : ℕ) := Nat.land (Nat.shiftRight marks (Nat.mul i 26)) 67108863

def reduceBook : ℕ := Id.run do
  let mut w := 0
  for i in [:13421] do
    let t := tag i
    if 33554432 ≤ t then
      w := w ||| (slot i <<< (44 * (t-33554432)))
  return w

def thin : ℕ := eval% reduceBook
def needle (i : ℕ) := Nat.land (Nat.shiftRight thin (Nat.mul i 44)) 17592186044415
def filed (x : ℕ) := ∃ j < 5815, needle j = x ∧ (x ≤ 4006691795527 → j < 90)

def prune (i : ℕ) : Bool :=
  let t := tag i
  let x := slot i
  if Nat.ble 33554432 t then
    let j := Nat.sub t 33554432
    Nat.ble j 5814 && Nat.beq (needle j) x && (Nat.ble 4006691795528 x || Nat.ble j 89)
  else walk 5 x 0 t

theorem prune_sound {i : ℕ} (ht : prune i = true) (hh : hard 6 (slot i)) : filed (slot i) := by
  unfold prune at ht
  dsimp only at ht
  split at ht
  · rw [Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true] at ht
    refine ⟨_, Nat.lt_succ_of_le (Nat.ble_eq.mp ht.1.1), Nat.beq_eq.mp ht.1.2, ?_⟩
    intro hx
    rcases ht.2 with h | h
    · have := Nat.ble_eq.mp h
      omega
    · exact Nat.lt_succ_of_le (Nat.ble_eq.mp h)
  · have hx := hard_ten (hard_decr hh (by decide))
    exact (hh 5 (by decide) (finish_round (walk_ok (by omega) ht))).elim

def allBetween (p : ℕ → Bool) (l : ℕ) : ℕ → Bool
| 0 => true
| k+1 => p (Nat.add l k) && allBetween p l k

theorem allBetween_ok {p : ℕ → Bool} {l k i : ℕ} (h : allBetween p l k = true)
    (hl : l ≤ i) (hu : i < l+k) : p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allBetween,Bool.and_eq_true] at h
    rcases eq_or_ne i (l+k) with e|e
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

def CheckedRange (p : ℕ → Bool) (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → p i = true

theorem checkedRange {p : ℕ → Bool} {l u : ℕ} (h : allBetween p l (u-l) = true) :
    CheckedRange p l u := fun _ hl hu => allBetween_ok h hl (by omega)

noncomputable def mergeRangeP {p : ℕ → Bool} {l m u : ℕ} (a : PLift (CheckedRange p l m)) (b : PLift (CheckedRange p m u)) : PLift (CheckedRange p l u) :=
  ⟨fun i hi hj => if h : i < m then a.down i hi h else b.down i (Nat.le_of_not_lt h) hj⟩

theorem mergeRange {p : ℕ → Bool} {l m u : ℕ}
    (a : CheckedRange p l m) (b : CheckedRange p m u) : CheckedRange p l u := by
  intro i hi hj
  rcases lt_or_ge i m with h|h
  · exact a _ hi h
  · exact b _ h hj

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

set_option maxHeartbeats 20000000 in
noncomputable def Shrink0 : PLift (CheckedRange prune 0 256) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink1 : PLift (CheckedRange prune 256 512) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink2 : PLift (CheckedRange prune 512 768) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink3 : PLift (CheckedRange prune 768 1024) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink4 : PLift (CheckedRange prune 1024 1280) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink5 : PLift (CheckedRange prune 1280 1536) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink6 : PLift (CheckedRange prune 1536 1792) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink7 : PLift (CheckedRange prune 1792 2048) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink8 : PLift (CheckedRange prune 2048 2304) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink9 : PLift (CheckedRange prune 2304 2560) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink10 : PLift (CheckedRange prune 2560 2816) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink11 : PLift (CheckedRange prune 2816 3072) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink12 : PLift (CheckedRange prune 3072 3328) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink13 : PLift (CheckedRange prune 3328 3584) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink14 : PLift (CheckedRange prune 3584 3840) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink15 : PLift (CheckedRange prune 3840 4096) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink16 : PLift (CheckedRange prune 4096 4352) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink17 : PLift (CheckedRange prune 4352 4608) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink18 : PLift (CheckedRange prune 4608 4864) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink19 : PLift (CheckedRange prune 4864 5120) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink20 : PLift (CheckedRange prune 5120 5376) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink21 : PLift (CheckedRange prune 5376 5632) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink22 : PLift (CheckedRange prune 5632 5888) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink23 : PLift (CheckedRange prune 5888 6144) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink24 : PLift (CheckedRange prune 6144 6400) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink25 : PLift (CheckedRange prune 6400 6656) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink26 : PLift (CheckedRange prune 6656 6912) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink27 : PLift (CheckedRange prune 6912 7168) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink28 : PLift (CheckedRange prune 7168 7424) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink29 : PLift (CheckedRange prune 7424 7680) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink30 : PLift (CheckedRange prune 7680 7936) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink31 : PLift (CheckedRange prune 7936 8192) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink32 : PLift (CheckedRange prune 8192 8448) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink33 : PLift (CheckedRange prune 8448 8704) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink34 : PLift (CheckedRange prune 8704 8960) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink35 : PLift (CheckedRange prune 8960 9216) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink36 : PLift (CheckedRange prune 9216 9472) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink37 : PLift (CheckedRange prune 9472 9728) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink38 : PLift (CheckedRange prune 9728 9984) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink39 : PLift (CheckedRange prune 9984 10240) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink40 : PLift (CheckedRange prune 10240 10496) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink41 : PLift (CheckedRange prune 10496 10752) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink42 : PLift (CheckedRange prune 10752 11008) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink43 : PLift (CheckedRange prune 11008 11264) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink44 : PLift (CheckedRange prune 11264 11520) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink45 : PLift (CheckedRange prune 11520 11776) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink46 : PLift (CheckedRange prune 11776 12032) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink47 : PLift (CheckedRange prune 12032 12288) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink48 : PLift (CheckedRange prune 12288 12544) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink49 : PLift (CheckedRange prune 12544 12800) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink50 : PLift (CheckedRange prune 12800 13056) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink51 : PLift (CheckedRange prune 13056 13312) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def Shrink52 : PLift (CheckedRange prune 13312 13421) := ⟨checkedRange (by decide +kernel)⟩

noncomputable def ShrinkAll_p : PLift (CheckedRange prune 0 13421) :=
  (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP Shrink0 (mergeRangeP Shrink1 Shrink2)) (mergeRangeP Shrink3 (mergeRangeP Shrink4 Shrink5))) (mergeRangeP (mergeRangeP Shrink6 (mergeRangeP Shrink7 Shrink8)) (mergeRangeP (mergeRangeP Shrink9 Shrink10) (mergeRangeP Shrink11 Shrink12)))) (mergeRangeP (mergeRangeP (mergeRangeP Shrink13 (mergeRangeP Shrink14 Shrink15)) (mergeRangeP Shrink16 (mergeRangeP Shrink17 Shrink18))) (mergeRangeP (mergeRangeP Shrink19 (mergeRangeP Shrink20 Shrink21)) (mergeRangeP (mergeRangeP Shrink22 Shrink23) (mergeRangeP Shrink24 Shrink25))))) (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP Shrink26 (mergeRangeP Shrink27 Shrink28)) (mergeRangeP Shrink29 (mergeRangeP Shrink30 Shrink31))) (mergeRangeP (mergeRangeP Shrink32 (mergeRangeP Shrink33 Shrink34)) (mergeRangeP (mergeRangeP Shrink35 Shrink36) (mergeRangeP Shrink37 Shrink38)))) (mergeRangeP (mergeRangeP (mergeRangeP Shrink39 (mergeRangeP Shrink40 Shrink41)) (mergeRangeP (mergeRangeP Shrink42 Shrink43) (mergeRangeP Shrink44 Shrink45))) (mergeRangeP (mergeRangeP Shrink46 (mergeRangeP Shrink47 Shrink48)) (mergeRangeP (mergeRangeP Shrink49 Shrink50) (mergeRangeP Shrink51 Shrink52))))))

theorem compact_filing {x : ℕ} (hx : x ≤ 10310000000000) (hh : hard 6 x) : filed x := by
  obtain ⟨i,hi,rfl⟩ := cover_book Bandall_p.down hx hh
  exact prune_sound (ShrinkAll_p.down i (Nat.zero_le _) hi) hh

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def B : ℕ := 3006691795527137743082176

def n5s0 : ℕ := eval% Nat.land (Nat.shiftRight normed5 0) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s0_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 0) (low 364000)) n5s0 = true) := ⟨by decide +kernel⟩
def n5s1 : ℕ := eval% Nat.land (Nat.shiftRight normed5 364000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s1_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 364000) (low 364000)) n5s1 = true) := ⟨by decide +kernel⟩
def n5s2 : ℕ := eval% Nat.land (Nat.shiftRight normed5 728000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s2_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 728000) (low 364000)) n5s2 = true) := ⟨by decide +kernel⟩
def n5s3 : ℕ := eval% Nat.land (Nat.shiftRight normed5 1092000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s3_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 1092000) (low 364000)) n5s3 = true) := ⟨by decide +kernel⟩
def n5s4 : ℕ := eval% Nat.land (Nat.shiftRight normed5 1456000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s4_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 1456000) (low 364000)) n5s4 = true) := ⟨by decide +kernel⟩
def n5s5 : ℕ := eval% Nat.land (Nat.shiftRight normed5 1820000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s5_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 1820000) (low 364000)) n5s5 = true) := ⟨by decide +kernel⟩
def n5s6 : ℕ := eval% Nat.land (Nat.shiftRight normed5 2184000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s6_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 2184000) (low 364000)) n5s6 = true) := ⟨by decide +kernel⟩
def n5s7 : ℕ := eval% Nat.land (Nat.shiftRight normed5 2548000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s7_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 2548000) (low 364000)) n5s7 = true) := ⟨by decide +kernel⟩
def n5s8 : ℕ := eval% Nat.land (Nat.shiftRight normed5 2912000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s8_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 2912000) (low 364000)) n5s8 = true) := ⟨by decide +kernel⟩
def n5s9 : ℕ := eval% Nat.land (Nat.shiftRight normed5 3276000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s9_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 3276000) (low 364000)) n5s9 = true) := ⟨by decide +kernel⟩
def n5s10 : ℕ := eval% Nat.land (Nat.shiftRight normed5 3640000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s10_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 3640000) (low 364000)) n5s10 = true) := ⟨by decide +kernel⟩
def n5s11 : ℕ := eval% Nat.land (Nat.shiftRight normed5 4004000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s11_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 4004000) (low 364000)) n5s11 = true) := ⟨by decide +kernel⟩
def n5s12 : ℕ := eval% Nat.land (Nat.shiftRight normed5 4368000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s12_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 4368000) (low 364000)) n5s12 = true) := ⟨by decide +kernel⟩
def n5s13 : ℕ := eval% Nat.land (Nat.shiftRight normed5 4732000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s13_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 4732000) (low 364000)) n5s13 = true) := ⟨by decide +kernel⟩
def n5s14 : ℕ := eval% Nat.land (Nat.shiftRight normed5 5096000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s14_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 5096000) (low 364000)) n5s14 = true) := ⟨by decide +kernel⟩
def n5s15 : ℕ := eval% Nat.land (Nat.shiftRight normed5 5460000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s15_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 5460000) (low 364000)) n5s15 = true) := ⟨by decide +kernel⟩
def n5s16 : ℕ := eval% Nat.land (Nat.shiftRight normed5 5824000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s16_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 5824000) (low 364000)) n5s16 = true) := ⟨by decide +kernel⟩
def n5s17 : ℕ := eval% Nat.land (Nat.shiftRight normed5 6188000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s17_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 6188000) (low 364000)) n5s17 = true) := ⟨by decide +kernel⟩
def n5s18 : ℕ := eval% Nat.land (Nat.shiftRight normed5 6552000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s18_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 6552000) (low 364000)) n5s18 = true) := ⟨by decide +kernel⟩
def n5s19 : ℕ := eval% Nat.land (Nat.shiftRight normed5 6916000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s19_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 6916000) (low 364000)) n5s19 = true) := ⟨by decide +kernel⟩
def n5s20 : ℕ := eval% Nat.land (Nat.shiftRight normed5 7280000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s20_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 7280000) (low 364000)) n5s20 = true) := ⟨by decide +kernel⟩
def n5s21 : ℕ := eval% Nat.land (Nat.shiftRight normed5 7644000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s21_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 7644000) (low 364000)) n5s21 = true) := ⟨by decide +kernel⟩
def n5s22 : ℕ := eval% Nat.land (Nat.shiftRight normed5 8008000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s22_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 8008000) (low 364000)) n5s22 = true) := ⟨by decide +kernel⟩
def n5s23 : ℕ := eval% Nat.land (Nat.shiftRight normed5 8372000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s23_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 8372000) (low 364000)) n5s23 = true) := ⟨by decide +kernel⟩
def n5s24 : ℕ := eval% Nat.land (Nat.shiftRight normed5 8736000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s24_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 8736000) (low 364000)) n5s24 = true) := ⟨by decide +kernel⟩
def n5s25 : ℕ := eval% Nat.land (Nat.shiftRight normed5 9100000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s25_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 9100000) (low 364000)) n5s25 = true) := ⟨by decide +kernel⟩
def n5s26 : ℕ := eval% Nat.land (Nat.shiftRight normed5 9464000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s26_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 9464000) (low 364000)) n5s26 = true) := ⟨by decide +kernel⟩
def n5s27 : ℕ := eval% Nat.land (Nat.shiftRight normed5 9828000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s27_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 9828000) (low 364000)) n5s27 = true) := ⟨by decide +kernel⟩
def n5s28 : ℕ := eval% Nat.land (Nat.shiftRight normed5 10192000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s28_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 10192000) (low 364000)) n5s28 = true) := ⟨by decide +kernel⟩
def n5s29 : ℕ := eval% Nat.land (Nat.shiftRight normed5 10556000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s29_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 10556000) (low 364000)) n5s29 = true) := ⟨by decide +kernel⟩
def n5s30 : ℕ := eval% Nat.land (Nat.shiftRight normed5 10920000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s30_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 10920000) (low 364000)) n5s30 = true) := ⟨by decide +kernel⟩
def n5s31 : ℕ := eval% Nat.land (Nat.shiftRight normed5 11284000) (low 364000)
set_option maxHeartbeats 20000000 in
noncomputable def n5s31_eq_p : PLift (Nat.beq (Nat.land (Nat.shiftRight normed5 11284000) (low 364000)) n5s31 = true) := ⟨by decide +kernel⟩

def n5Chunk (c : ℕ) : ℕ := (if Nat.ble c 15 then (if Nat.ble c 7 then (if Nat.ble c 3 then (if Nat.ble c 1 then (if Nat.ble c 0 then n5s0 else n5s1) else (if Nat.ble c 2 then n5s2 else n5s3)) else (if Nat.ble c 5 then (if Nat.ble c 4 then n5s4 else n5s5) else (if Nat.ble c 6 then n5s6 else n5s7))) else (if Nat.ble c 11 then (if Nat.ble c 9 then (if Nat.ble c 8 then n5s8 else n5s9) else (if Nat.ble c 10 then n5s10 else n5s11)) else (if Nat.ble c 13 then (if Nat.ble c 12 then n5s12 else n5s13) else (if Nat.ble c 14 then n5s14 else n5s15)))) else (if Nat.ble c 23 then (if Nat.ble c 19 then (if Nat.ble c 17 then (if Nat.ble c 16 then n5s16 else n5s17) else (if Nat.ble c 18 then n5s18 else n5s19)) else (if Nat.ble c 21 then (if Nat.ble c 20 then n5s20 else n5s21) else (if Nat.ble c 22 then n5s22 else n5s23))) else (if Nat.ble c 27 then (if Nat.ble c 25 then (if Nat.ble c 24 then n5s24 else n5s25) else (if Nat.ble c 26 then n5s26 else n5s27)) else (if Nat.ble c 29 then (if Nat.ble c 28 then n5s28 else n5s29) else (if Nat.ble c 30 then n5s30 else n5s31)))))

theorem n5Chunk_eq {c : ℕ} (hc : c < 32) :
    Nat.land (Nat.shiftRight normed5 (Nat.mul c 364000)) (low 364000) = n5Chunk c := by
  interval_cases c
  · exact Nat.beq_eq.mp n5s0_eq_p.down
  · exact Nat.beq_eq.mp n5s1_eq_p.down
  · exact Nat.beq_eq.mp n5s2_eq_p.down
  · exact Nat.beq_eq.mp n5s3_eq_p.down
  · exact Nat.beq_eq.mp n5s4_eq_p.down
  · exact Nat.beq_eq.mp n5s5_eq_p.down
  · exact Nat.beq_eq.mp n5s6_eq_p.down
  · exact Nat.beq_eq.mp n5s7_eq_p.down
  · exact Nat.beq_eq.mp n5s8_eq_p.down
  · exact Nat.beq_eq.mp n5s9_eq_p.down
  · exact Nat.beq_eq.mp n5s10_eq_p.down
  · exact Nat.beq_eq.mp n5s11_eq_p.down
  · exact Nat.beq_eq.mp n5s12_eq_p.down
  · exact Nat.beq_eq.mp n5s13_eq_p.down
  · exact Nat.beq_eq.mp n5s14_eq_p.down
  · exact Nat.beq_eq.mp n5s15_eq_p.down
  · exact Nat.beq_eq.mp n5s16_eq_p.down
  · exact Nat.beq_eq.mp n5s17_eq_p.down
  · exact Nat.beq_eq.mp n5s18_eq_p.down
  · exact Nat.beq_eq.mp n5s19_eq_p.down
  · exact Nat.beq_eq.mp n5s20_eq_p.down
  · exact Nat.beq_eq.mp n5s21_eq_p.down
  · exact Nat.beq_eq.mp n5s22_eq_p.down
  · exact Nat.beq_eq.mp n5s23_eq_p.down
  · exact Nat.beq_eq.mp n5s24_eq_p.down
  · exact Nat.beq_eq.mp n5s25_eq_p.down
  · exact Nat.beq_eq.mp n5s26_eq_p.down
  · exact Nat.beq_eq.mp n5s27_eq_p.down
  · exact Nat.beq_eq.mp n5s28_eq_p.down
  · exact Nat.beq_eq.mp n5s29_eq_p.down
  · exact Nat.beq_eq.mp n5s30_eq_p.down
  · exact Nat.beq_eq.mp n5s31_eq_p.down

def absentN5 (z : ℕ) : Bool :=
  let i := Nat.div z 9
  Nat.beq (Nat.land (Nat.shiftRight (n5Chunk (Nat.div i 364000)) (Nat.mod i 364000)) 1) 0

def eliminate (x : ℕ) : Bool :=
  let y := foldD 100000000000 x
  let z := foldD 100000000000000 x
  absentN5 (foldD 10000000 y) ||
  absentN5 (foldD 1000000 y) ||
  absentN5 (foldD 100000000 y) ||
  absentN5 (foldD 10000000 z) ||
  absentN5 (foldD 100000000 z) ||
  absentN5 (foldD 1000000 z)

def pairOK (u v : ℕ) : Bool :=
  let w := Nat.div (Nat.sub (Nat.mul 10 v) u) 9
  let c := Nat.mod w 1111111111111
  let x := Nat.add (Nat.mul (Nat.sub u c) 1000000000000) c
  Nat.ble 11111111111110 w || Nat.ble 1000000000000 c ||
    Nat.ble 3006691795527137743082177 x || eliminate x

def scan (u : ℕ) : ℕ → ℕ → Bool
| 0, s => pairOK u (Nat.land s 17592186044415)
| j+1, s =>
  if Nat.beq s 0 then true else
  let d := Nat.shiftLeft 44 j
  scan u j (Nat.land s (low d)) && scan u j (Nat.shiftRight s d)

def scanAt (i : ℕ) := scan (needle i) 13 thin

set_option maxHeartbeats 20000000 in
noncomputable def FinalRow0 : PLift (CheckedRange scanAt 0 1) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow1 : PLift (CheckedRange scanAt 1 2) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow2 : PLift (CheckedRange scanAt 2 3) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow3 : PLift (CheckedRange scanAt 3 4) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow4 : PLift (CheckedRange scanAt 4 5) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow5 : PLift (CheckedRange scanAt 5 6) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow6 : PLift (CheckedRange scanAt 6 7) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow7 : PLift (CheckedRange scanAt 7 8) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow8 : PLift (CheckedRange scanAt 8 9) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow9 : PLift (CheckedRange scanAt 9 10) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow10 : PLift (CheckedRange scanAt 10 11) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow11 : PLift (CheckedRange scanAt 11 12) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow12 : PLift (CheckedRange scanAt 12 13) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow13 : PLift (CheckedRange scanAt 13 14) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow14 : PLift (CheckedRange scanAt 14 15) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow15 : PLift (CheckedRange scanAt 15 16) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow16 : PLift (CheckedRange scanAt 16 17) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow17 : PLift (CheckedRange scanAt 17 18) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow18 : PLift (CheckedRange scanAt 18 19) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow19 : PLift (CheckedRange scanAt 19 20) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow20 : PLift (CheckedRange scanAt 20 21) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow21 : PLift (CheckedRange scanAt 21 22) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow22 : PLift (CheckedRange scanAt 22 23) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow23 : PLift (CheckedRange scanAt 23 24) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow24 : PLift (CheckedRange scanAt 24 25) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow25 : PLift (CheckedRange scanAt 25 26) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow26 : PLift (CheckedRange scanAt 26 27) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow27 : PLift (CheckedRange scanAt 27 28) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow28 : PLift (CheckedRange scanAt 28 29) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow29 : PLift (CheckedRange scanAt 29 30) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow30 : PLift (CheckedRange scanAt 30 31) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow31 : PLift (CheckedRange scanAt 31 32) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow32 : PLift (CheckedRange scanAt 32 33) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow33 : PLift (CheckedRange scanAt 33 34) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow34 : PLift (CheckedRange scanAt 34 35) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow35 : PLift (CheckedRange scanAt 35 36) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow36 : PLift (CheckedRange scanAt 36 37) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow37 : PLift (CheckedRange scanAt 37 38) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow38 : PLift (CheckedRange scanAt 38 39) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow39 : PLift (CheckedRange scanAt 39 40) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow40 : PLift (CheckedRange scanAt 40 41) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow41 : PLift (CheckedRange scanAt 41 42) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow42 : PLift (CheckedRange scanAt 42 43) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow43 : PLift (CheckedRange scanAt 43 44) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow44 : PLift (CheckedRange scanAt 44 45) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow45 : PLift (CheckedRange scanAt 45 46) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow46 : PLift (CheckedRange scanAt 46 47) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow47 : PLift (CheckedRange scanAt 47 48) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow48 : PLift (CheckedRange scanAt 48 49) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow49 : PLift (CheckedRange scanAt 49 50) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow50 : PLift (CheckedRange scanAt 50 51) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow51 : PLift (CheckedRange scanAt 51 52) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow52 : PLift (CheckedRange scanAt 52 53) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow53 : PLift (CheckedRange scanAt 53 54) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow54 : PLift (CheckedRange scanAt 54 55) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow55 : PLift (CheckedRange scanAt 55 56) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow56 : PLift (CheckedRange scanAt 56 57) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow57 : PLift (CheckedRange scanAt 57 58) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow58 : PLift (CheckedRange scanAt 58 59) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow59 : PLift (CheckedRange scanAt 59 60) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow60 : PLift (CheckedRange scanAt 60 61) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow61 : PLift (CheckedRange scanAt 61 62) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow62 : PLift (CheckedRange scanAt 62 63) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow63 : PLift (CheckedRange scanAt 63 64) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow64 : PLift (CheckedRange scanAt 64 65) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow65 : PLift (CheckedRange scanAt 65 66) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow66 : PLift (CheckedRange scanAt 66 67) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow67 : PLift (CheckedRange scanAt 67 68) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow68 : PLift (CheckedRange scanAt 68 69) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow69 : PLift (CheckedRange scanAt 69 70) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow70 : PLift (CheckedRange scanAt 70 71) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow71 : PLift (CheckedRange scanAt 71 72) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow72 : PLift (CheckedRange scanAt 72 73) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow73 : PLift (CheckedRange scanAt 73 74) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow74 : PLift (CheckedRange scanAt 74 75) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow75 : PLift (CheckedRange scanAt 75 76) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow76 : PLift (CheckedRange scanAt 76 77) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow77 : PLift (CheckedRange scanAt 77 78) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow78 : PLift (CheckedRange scanAt 78 79) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow79 : PLift (CheckedRange scanAt 79 80) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow80 : PLift (CheckedRange scanAt 80 81) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow81 : PLift (CheckedRange scanAt 81 82) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow82 : PLift (CheckedRange scanAt 82 83) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow83 : PLift (CheckedRange scanAt 83 84) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow84 : PLift (CheckedRange scanAt 84 85) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow85 : PLift (CheckedRange scanAt 85 86) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow86 : PLift (CheckedRange scanAt 86 87) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow87 : PLift (CheckedRange scanAt 87 88) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow88 : PLift (CheckedRange scanAt 88 89) := ⟨checkedRange (by decide +kernel)⟩
set_option maxHeartbeats 20000000 in
noncomputable def FinalRow89 : PLift (CheckedRange scanAt 89 90) := ⟨checkedRange (by decide +kernel)⟩

noncomputable def FinalRowAll_p : PLift (CheckedRange scanAt 0 90) :=
  (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP FinalRow0 FinalRow1) (mergeRangeP FinalRow2 (mergeRangeP FinalRow3 FinalRow4))) (mergeRangeP (mergeRangeP FinalRow5 (mergeRangeP FinalRow6 FinalRow7)) (mergeRangeP FinalRow8 (mergeRangeP FinalRow9 FinalRow10)))) (mergeRangeP (mergeRangeP (mergeRangeP FinalRow11 FinalRow12) (mergeRangeP FinalRow13 (mergeRangeP FinalRow14 FinalRow15))) (mergeRangeP (mergeRangeP FinalRow16 (mergeRangeP FinalRow17 FinalRow18)) (mergeRangeP FinalRow19 (mergeRangeP FinalRow20 FinalRow21))))) (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP FinalRow22 FinalRow23) (mergeRangeP FinalRow24 (mergeRangeP FinalRow25 FinalRow26))) (mergeRangeP (mergeRangeP FinalRow27 (mergeRangeP FinalRow28 FinalRow29)) (mergeRangeP FinalRow30 (mergeRangeP FinalRow31 FinalRow32)))) (mergeRangeP (mergeRangeP (mergeRangeP FinalRow33 (mergeRangeP FinalRow34 FinalRow35)) (mergeRangeP FinalRow36 (mergeRangeP FinalRow37 FinalRow38))) (mergeRangeP (mergeRangeP FinalRow39 (mergeRangeP FinalRow40 FinalRow41)) (mergeRangeP FinalRow42 (mergeRangeP FinalRow43 FinalRow44)))))) (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP FinalRow45 FinalRow46) (mergeRangeP FinalRow47 (mergeRangeP FinalRow48 FinalRow49))) (mergeRangeP (mergeRangeP FinalRow50 (mergeRangeP FinalRow51 FinalRow52)) (mergeRangeP FinalRow53 (mergeRangeP FinalRow54 FinalRow55)))) (mergeRangeP (mergeRangeP (mergeRangeP FinalRow56 FinalRow57) (mergeRangeP FinalRow58 (mergeRangeP FinalRow59 FinalRow60))) (mergeRangeP (mergeRangeP FinalRow61 (mergeRangeP FinalRow62 FinalRow63)) (mergeRangeP FinalRow64 (mergeRangeP FinalRow65 FinalRow66))))) (mergeRangeP (mergeRangeP (mergeRangeP (mergeRangeP FinalRow67 FinalRow68) (mergeRangeP FinalRow69 (mergeRangeP FinalRow70 FinalRow71))) (mergeRangeP (mergeRangeP FinalRow72 (mergeRangeP FinalRow73 FinalRow74)) (mergeRangeP FinalRow75 (mergeRangeP FinalRow76 FinalRow77)))) (mergeRangeP (mergeRangeP (mergeRangeP FinalRow78 (mergeRangeP FinalRow79 FinalRow80)) (mergeRangeP FinalRow81 (mergeRangeP FinalRow82 FinalRow83))) (mergeRangeP (mergeRangeP FinalRow84 (mergeRangeP FinalRow85 FinalRow86)) (mergeRangeP FinalRow87 (mergeRangeP FinalRow88 FinalRow89)))))))

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def at44 (s i : ℕ) := Nat.land (Nat.shiftRight s (Nat.mul i 44)) 17592186044415

theorem at44_left {i s j : ℕ} (hi : i < 2^j) :
    at44 (Nat.land s (low (Nat.shiftLeft 44 j))) i = at44 s i := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (((s &&& low (44 <<< j)) >>> (i*44)) &&& low 44).testBit k =
    ((s >>> (i*44)) &&& low 44).testBit k
  rw [Nat.testBit_and, Nat.testBit_and _ (low 44), Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hk : k < 44
  · have hz : hit (low (44 <<< j)) (i*44+k) := low_iff.mpr (by rw [Nat.shiftLeft_eq];omega)
    rw [show (low (44 <<< j)).testBit _ = true from hz, Bool.and_true]
  · have hz : (low 44).testBit k = false := Bool.eq_false_iff.mpr (mt low_iff.mp hk)
    rw [hz, Bool.and_false, Bool.and_false]

theorem at44_right {i s j : ℕ} (hi : 2^j ≤ i) :
    at44 (Nat.shiftRight s (Nat.shiftLeft 44 j)) (i-2^j) = at44 s i := by
  apply Nat.eq_of_testBit_eq
  intro k
  change (((s >>> (44 <<< j)) >>> ((i-2^j)*44)) &&& low 44).testBit k =
    ((s >>> (i*44)) &&& low 44).testBit k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.shiftLeft_eq]
  rw [show 44*2^j+((i-2^j)*44+k)=i*44+k by omega]

theorem scan_sound {i s u j : ℕ} (h : scan u j s = true) (hi : i < 2^j)
    (hp : 0 < at44 s i) : pairOK u (at44 s i) = true := by
  induction j generalizing s i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    change pairOK u (Nat.land (s >>> (0*44)) 17592186044415) = true
    rw [zero_mul,Nat.shiftRight_zero]
    exact h
  | succ j ih =>
    rw [scan] at h
    split at h
    · rename_i hs
      have he := Nat.beq_eq.mp hs
      subst s
      change 0 < ((0 >>> (i*44)) &&& (17592186044415:ℕ)) at hp
      simp at hp
    · obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
      rcases lt_or_ge i (2^j) with ht|ht
      · rw [← at44_left ht] at hp ⊢
        exact ih hl ht hp
      · rw [← at44_right ht] at hp ⊢
        rw [pow_succ] at hi
        exact ih hr (by omega) hp

theorem absentN5_false {w : ℕ} (hw : w < 104200000) (h : hit normed5 (w / 9)) :
    absentN5 w ≠ true := by
  have hc : (w / 9) / 364000 < 32 := by omega
  have hhit : hit (n5Chunk ((w / 9) / 364000)) ((w / 9) % 364000) := by
    rw [← n5Chunk_eq hc]
    refine meet (pull h _ ?_) (low_iff.mpr (Nat.mod_lt _ (by decide : 0 < 364000)))
    change w / 9 = (w / 9) % 364000 + ((w / 9) / 364000) * 364000
    have := Nat.div_add_mod (w / 9) 364000
    omega
  exact hit_nz hhit

theorem after_fold {q y : ℕ} (hy : hard 6 y) (hr : y%9=1) (hq : decimal q)
    (hb : foldD q y < 104200000) : hit normed5 (foldD q y/9) := by
  have hm : q%9=1 := by
    obtain ⟨j,hj,rfl⟩ := hq
    rw [Nat.pow_mod,show 10%9=1 by rfl,one_pow];rfl
  exact normed5_spec_p.down _ hb (fun _ => (folded_nine hm).trans hr) (hard_fold hy hq)

theorem not_eliminated {x : ℕ} (hx : x ≤ B) (hr : x%9=1) (hh : hard 7 x) :
    eliminate x ≠ true := by
  unfold B at hx
  let y := foldD 100000000000 x
  let z := foldD 100000000000000 x
  have hy : hard 6 y := hard_fold hh ⟨11,by decide,rfl⟩
  have hz : hard 6 z := hard_fold hh ⟨14,by decide,rfl⟩
  have hry : y%9=1 := (folded_nine (by decide : 100000000000%9=1)).trans hr
  have hrz : z%9=1 := (folded_nine (by decide : 100000000000000%9=1)).trans hr
  have by' : y ≤ 30166917955271 := by
    change x/100000000000+x%100000000000 ≤ _
    omega
  have bz' : z ≤ 100030066917955 := by
    change x/100000000000000+x%100000000000000 ≤ _
    omega
  intro e
  simp only [eliminate,Bool.or_eq_true] at e
  rcases e with ((((e|e)|e)|e)|e)|e
  · have hb : foldD 10000000 y < 104200000 := by change y/10000000+y%10000000 < _; omega
    exact absentN5_false hb (after_fold hy hry ⟨7,by decide,rfl⟩ hb) e
  · have hb : foldD 1000000 y < 104200000 := by change y/1000000+y%1000000 < _; omega
    exact absentN5_false hb (after_fold hy hry ⟨6,by decide,rfl⟩ hb) e
  · have hb : foldD 100000000 y < 104200000 := by change y/100000000+y%100000000 < _; omega
    exact absentN5_false hb (after_fold hy hry ⟨8,by decide,rfl⟩ hb) e
  · have hb : foldD 10000000 z < 104200000 := by change z/10000000+z%10000000 < _; omega
    exact absentN5_false hb (after_fold hz hrz ⟨7,by decide,rfl⟩ hb) e
  · have hb : foldD 100000000 z < 104200000 := by change z/100000000+z%100000000 < _; omega
    exact absentN5_false hb (after_fold hz hrz ⟨8,by decide,rfl⟩ hb) e
  · have hb : foldD 1000000 z < 104200000 := by change z/1000000+z%1000000 < _; omega
    exact absentN5_false hb (after_fold hz hrz ⟨6,by decide,rfl⟩ hb) e

theorem pair_fails {x : ℕ} (hx : x ≤ B) (hr : x%9=1) (hh : hard 7 x) :
    pairOK (foldD 1000000000000 x) (foldD 10000000000000 x) ≠ true := by
  let u := x/1000000000000+x%1000000000000
  let v := x/10000000000000+x%10000000000000
  let w := (10*v-u)/9
  let c := w%1111111111111
  have hc : c = x%1000000000000 := by
    let a := x/1000000000000-10*(x/10000000000000)
    have hu : w = x%1000000000000 + 1111111111111*a := by
      dsimp only [a,w,u,v]
      omega
    unfold c
    rw [hu,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have hw : w < 11111111111110 := by dsimp only [w,v,u]; omega
  have he : (u-c)*1000000000000+c=x := by rw [hc]; unfold u;omega
  intro e
  change (Nat.ble 11111111111110 w || Nat.ble 1000000000000 c ||
    Nat.ble 3006691795527137743082177 ((u-c)*1000000000000+c) ||
    eliminate ((u-c)*1000000000000+c)) = true at e
  simp only [Bool.or_eq_true, Nat.ble_eq, he] at e
  have hn := not_eliminated hx hr hh
  unfold B at hx
  rcases e with ((e|e)|e)|e
  · omega
  · rw [hc] at e;omega
  · omega
  · exact hn e

theorem cost_bound {x : ℕ} (hh : hard 7 x) : B < x := by
  by_contra! hx
  have hu : hard 6 (foldD 1000000000000 x) := hard_fold hh ⟨12,by decide,rfl⟩
  have hv : hard 6 (foldD 10000000000000 x) := hard_fold hh ⟨13,by decide,rfl⟩
  have b : foldD 1000000000000 x ≤ 4006691795527 := by
    change x/1000000000000+x%1000000000000 ≤ _
    unfold B at hx
    omega
  have d : foldD 10000000000000 x ≤ 10310000000000 := by
    change x/10000000000000+x%10000000000000 ≤ _
    unfold B at hx
    omega
  obtain ⟨i,_,hi,his⟩ := compact_filing (b.trans (by decide)) hu
  obtain ⟨j,hj,hv',_⟩ := compact_filing d hv
  have hr := (origin d hv).1
  rw [folded_nine (by decide : 10000000000000%9=1)] at hr
  apply pair_fails hx hr hh
  have hscan := FinalRowAll_p.down i (Nat.zero_le _) (his b)
  change scan (needle i) 13 thin = true at hscan
  rw [← hi,← hv']
  have hp : 0 < needle j := by
    rw [hv']
    have := hard_ten (hard_decr hv (by decide))
    omega
  exact scan_sound hscan (i:=j) (by omega) hp

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

theorem strip_last {x y k : ℕ} (h : Pieces x y (k+1)) :
    ∃ q u, decimal q ∧ q ≤ x ∧ Pieces (x/q) u k ∧ y = u+x%q := by
  obtain ⟨bs,hf,hb,hl,he⟩ := h
  obtain ⟨l,b,rfl⟩ : ∃ l b, bs = l ++ [b] := by
    induction bs using List.reverseRecOn with
    | nil => simp at hl
    | append_singleton l b _ => exact ⟨l,b,rfl⟩
  simp only [List.length_append,List.length_singleton] at hl
  have hl' : l.length = k+1 := by omega
  have hb' : b ≠ [] := hb b (by simp)
  have hn : l.flatten ≠ [] := by
    apply List.flatten_ne_nil_iff.mpr
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] by intro e; simp [e] at hl')
    exact ⟨z,hz,hb z (List.mem_append_left _ hz)⟩
  rw [List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil] at hf
  have hx : 10^b.length ≤ x := by
    by_contra! ha
    have hlen := (Nat.digits_length_le_iff (by decide : 1<10) x).mpr ha
    have ht := congrArg List.length hf
    rw [List.length_append,List.length_reverse] at ht
    have hp := List.length_pos_of_ne_nil hn
    omega
  rw [decimal_blocks hx] at hf
  have ht : b.length = (Nat.digitsAppend 10 b.length (x%10^b.length)).reverse.length := by
    rw [List.length_reverse,Nat.length_digitsAppend (by decide) _ (Nat.mod_lt _ (by positivity))]
  refine ⟨10^b.length,(l.map fun a => Nat.ofDigits 10 a.reverse).sum,
    ⟨_,List.length_pos_of_ne_nil hb',rfl⟩,hx,
    ⟨l,List.append_inj_left' hf ht,fun a ha => hb a (List.mem_append_left _ ha),hl',rfl⟩,?_⟩
  have hc : Nat.ofDigits 10 b.reverse = x%10^b.length := by
    have e := congrArg (fun z => Nat.ofDigits 10 z.reverse) (List.append_inj_right' hf ht)
    simpa [Nat.digitsAppend,Nat.ofDigits_append_replicate_zero,Nat.ofDigits_digits] using e
  simpa [hc] using he

theorem first_step {x n : ℕ} (hc : CollapsesWith x n) (hx : 10 ≤ x) :
    ∃ k y, k+1 ≤ n ∧ Pieces x y (k+1) ∧ CollapsesWith y (n-(k+1)) := by
  obtain ⟨_ | r,z,c,h0,he,hs,hk⟩ := hc
  · omega
  have hv := hs 0 (by omega)
  rw [h0] at hv
  rw [Finset.sum_range_succ'] at hk
  obtain ⟨k,ht⟩ : ∃ k, c 0 = k+1 := ⟨c 0-1, by have := hv.1; omega⟩
  rw [ht] at hk hv
  refine ⟨k,z 1,by omega,hv.2,r,fun i => z (i+1),fun i => c (i+1),rfl,he,?_,?_⟩
  · intro i hi
    exact hs (i+1) (by omega)
  · exact Nat.le_sub_of_add_le hk

theorem split_pending {x b n : ℕ} (hp : Pending x b n) (hg : 10 ≤ x+b) :
    0 < n ∧ ∃ y t q, ((y = x ∧ t = b) ∨ (y = x+b ∧ t = 0)) ∧
      decimal q ∧ q ≤ y ∧ Pending (y/q) (t+y%q) (n-1) := by
  obtain ⟨_ | k,a,hk,ha,hc⟩ := hp
  · rw [pieces_zero ha,Nat.sub_zero] at hc
    obtain ⟨k,y,hk,hy,hc⟩ := first_step hc hg
    obtain ⟨q,u,hq,hx,e,he⟩ := strip_last hy
    refine ⟨by omega,x+b,0,q,Or.inr ⟨rfl,rfl⟩,hq,hx,k,u,by omega,e,?_⟩
    rwa [zero_add,← he,show n-1-k=n-(k+1) by omega]
  · obtain ⟨q,u,hq,hx,e,he⟩ := strip_last ha
    refine ⟨by omega,x,b,q,Or.inl ⟨rfl,rfl⟩,hq,hx,k,u,by omega,e,?_⟩
    rwa [show u+(b+x%q)=a+b by omega,show n-1-k=n-(k+1) by omega]

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

def allEnds (f : ℕ → ℕ → Bool) (x b : ℕ) : ℕ → ℕ → Bool
| 0, _ => true
| j+1, q => if Nat.ble q x then
   f (Nat.div x q) (Nat.add b (Nat.mod x q)) && allEnds f x b j (Nat.mul q 10)
  else true

def resists : ℕ → ℕ → ℕ → Bool
| 0, x, b => Nat.ble 10 (Nat.add x b)
| j+1, x, b =>
  let s := Nat.add x b
  Nat.ble 10 s && allEnds (resists j) x b 13 10 &&
    (Nat.beq b 0 || allEnds (resists j) s 0 13 10)

theorem every_end {f : ℕ → ℕ → Bool} {x b q j k : ℕ} (h : allEnds f x b j q = true)
    (hk : k < j) (hx : q*10^k ≤ x) : f (x/(q*10^k)) (b+x%(q*10^k)) = true := by
  induction j generalizing q k with
  | zero => omega
  | succ j ih =>
    have hq : q ≤ x := le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hx
    rw [allEnds, if_pos (Nat.ble_eq.mpr hq),Bool.and_eq_true] at h
    cases k with
    | zero => rw [pow_zero,mul_one];exact h.1
    | succ k =>
      rw [pow_succ',← mul_assoc] at hx ⊢
      exact ih h.2 (by omega) hx

theorem no_pending {n x b : ℕ} (hw : x+b < 10^14) (h : resists n x b = true) :
    ¬ Pending x b n := by
  induction n generalizing x b with
  | zero =>
    intro hp
    exact Nat.not_lt_zero _ (split_pending hp (Nat.ble_eq.mp h)).1
  | succ n ih =>
    rw [resists] at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    intro hp
    obtain ⟨-,y,t,q,he,⟨j,hj,rfl⟩,hy,hp⟩ := split_pending hp h.1.1
    have h₁ : y+t=x+b := by rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>simp
    have h₂ : allEnds (resists n) y t 13 10 = true := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h.1.2
      · rcases h.2 with rfl|h₂
        · exact h.1.2
        · exact h₂
    obtain _ | j := j
    · omega
    rw [pow_succ'] at hp hy
    have hk : j < 13 := by
      by_contra! ha
      have e := Nat.pow_le_pow_right (by decide : 0 < 10) ha
      norm_num at e hw
      omega
    have hb := every_end h₂ hk hy
    have hd := Nat.div_add_mod y (10*10^j)
    have hn := Nat.le_mul_of_pos_left (y/(10*10^j)) (by positivity : 0 < 10*10^j)
    exact ih (by omega) hb hp

theorem hard_of_check {n x : ℕ} (hx : 0 < x) (hw : x < 10^14)
    (h : resists n x 0 = true) : hard (n+1) x :=
  fun _ hm hc => no_pending hw h (start_round hx (enlarge hc (by omega)))

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

noncomputable def witness5_p : PLift (hard 5 3014173) := ⟨
  hard_of_check (by decide) (by decide) (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
noncomputable def witness6_p : PLift (hard 6 3003344034004) := ⟨
  hard_of_check (by decide) (by decide) (by decide +kernel)⟩

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

open Finset

/-- Seven unit digits never generate a carry, even when all occupy one position. -/
def units (e : Fin 7 → ℕ) (s : Finset (Fin 7)) := ∑ i ∈ s, (10:ℕ)^e i

theorem remove_width {x b j : ℕ} {e : Fin 7 → ℕ} {s : Finset (Fin 7)}
    (hx : x = units e s) (ht : x+b = units e univ) (hj : 0 < j) :
    ∃ (f : Fin 7 → ℕ) (a : Finset (Fin 7)), x/10^j = units f a ∧
      x/10^j + (b + x%10^j) = units f univ ∧ ∀ i, e i = f i ∨ e i = f i + j := by
  let a := s.filter fun i => j ≤ e i
  let f := fun i => if i ∈ a then e i - j else e i
  have hsub : a ⊆ s := filter_subset _ _
  have h₁ : units e a = 10^j*units f a := by
    unfold units
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hji := (mem_filter.mp hi).2
    simp only [f,if_pos hi,← pow_add,Nat.add_sub_cancel' hji]
  have h₂ (t : Finset (Fin 7)) : units e (t \ a) = units f (t \ a) := by
    refine sum_congr rfl fun i hi => ?_
    rw [show f i = e i by simp [f,(mem_sdiff.mp hi).2]]
  have hsmall : units e (s \ a) < 10^j := by
    have he : (s \ a).card ≤ 7 := by simpa using card_le_univ (s \ a)
    have hle : units e (s \ a) ≤ ∑ _i ∈ s \ a, (10:ℕ)^(j-1) := by
      apply sum_le_sum
      intro i hi
      have ht : e i < j := lt_of_not_ge fun h => (mem_sdiff.mp hi).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [sum_const,nsmul_eq_mul] at hle
    refine lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_right _ he)) ?_
    have : 10^j = 10 * 10^(j-1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have hsplit (t : Finset (Fin 7)) (ha : a ⊆ t) : units e t = units e (t \ a) + 10^j * units f a := by
    rw [← h₁]
    exact (sum_sdiff ha).symm
  have hx' := hx.trans (hsplit s hsub)
  have hm : x%10^j=units e (s \ a) := by
    rw [hx',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]
  have hd : x/10^j=units f a := by
    rw [hx',Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt hsmall,zero_add]
  refine ⟨f,a,hd,?_,?_⟩
  · have hrest := ht.trans (hsplit univ (subset_univ a))
    have hc : units f (univ \ a)+units f a = units f univ := sum_sdiff (subset_univ a)
    rw [h₂] at hrest
    omega
  · intro i
    by_cases h : i ∈ a
    · have := (mem_filter.mp h).2
      right
      dsimp [f]
      rw [if_pos h]
      omega
    · exact Or.inl (by simp [f,h])

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

open Finset

/-- Each positive initial position is bounded by the budget times some width
no larger than the position itself. A round may contain several signs. -/
theorem large_cut {n x b : ℕ} {e : Fin 7 → ℕ} {s : Finset (Fin 7)}
    (h : Pending x b n) (hx : x = units e s) (ht : x+b = units e univ) :
    ∃ L : Finset ℕ, L.card ≤ n ∧
      ∀ i, e i ≠ 0 → ∃ j ∈ L, j ≤ e i ∧ e i ≤ n*j := by
  induction n using Nat.strong_induction_on generalizing x b e s with
  | h n ih =>
    by_cases hd : x+b < 10
    · refine ⟨∅,by simp,?_⟩
      intro i hi
      have he : (10:ℕ)^e i ≤ units e univ :=
        single_le_sum (f:=fun j => (10:ℕ)^e j) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have hu := Nat.pow_le_pow_right (n:=10) (by decide) (show 1 ≤ e i by omega)
      rw [pow_one] at hu
      omega
    obtain ⟨hn,y,t,q,hy,⟨j,hj,rfl⟩,-,hp⟩ := split_pending h (by omega)
    obtain ⟨f,a,hf,ha,hmove⟩ : ∃ (f : Fin 7 → ℕ) (a : Finset (Fin 7)), y/10^j = units f a ∧
        y/10^j+(t+y%10^j) = units f univ ∧ ∀ i, e i=f i ∨ e i=f i+j := by
      rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact remove_width hx ht hj
      · exact remove_width ht (by simpa using ht) hj
    obtain ⟨L,hL,hcover⟩ := ih (n-1) (by omega) hp hf ha
    refine ⟨insert j L,(card_insert_le _ _).trans (by omega),?_⟩
    intro i hi
    by_cases hz : f i = 0
    · have he : e i = j := by have := hmove i;omega
      exact ⟨j,mem_insert_self _ _,he.ge,by rw [he]; exact Nat.le_mul_of_pos_left _ hn⟩
    obtain ⟨w,hw,hwe,hbound⟩ := hcover i hz
    have he := hmove i
    by_cases hm : e i ≤ n*w
    · exact ⟨w,mem_insert_of_mem hw,by omega,hm⟩
    · have ha : n*w=(n-1)*w+w := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
      have hj' : w ≤ j := by omega
      have hm' := Nat.mul_le_mul_left (n-1) hj'
      have hb : n*j=(n-1)*j+j := by rw [← Nat.succ_mul,show (n-1).succ=n by omega]
      exact ⟨j,mem_insert_self _ _,by omega,by omega⟩

theorem separated_seven (e : Fin 7 → ℕ) (pos : ∀ i, 0 < e i)
    (sep : ∀ i j, i < j → 7*e i ≤ e j) : ∃ x, hard 7 x := by
  let x := units e univ
  have hx : 0 < x := by
    have he : (10:ℕ)^e 0 ≤ x :=
      single_le_sum (f:=fun j => (10:ℕ)^e j) (fun _ _ => Nat.zero_le _) (mem_univ 0)
    exact lt_of_lt_of_le (by positivity) he
  refine ⟨x,?_⟩
  intro m hm hc
  have hs : Pending x 0 6 := start_round (b:=0) hx (enlarge hc (Nat.le_of_lt_succ hm))
  obtain ⟨L,hL,h⟩ := large_cut hs (show x=units e univ by rfl) rfl
  have hh (i : Fin 7) := h i (pos i).ne'
  choose w hw he hb using hh
  have lt (i j : Fin 7) (hij : i < j) : w i < w j := by
    have ht := sep i j hij
    have hp := pos i
    have := he i
    have := hb j
    omega
  have hinj : Set.InjOn w ↑(univ : Finset (Fin 7)) := by
    intro i _ j _ hij
    rcases lt_trichotomy i j with h|h|h
    · exact (ne_of_lt (lt i j h) hij).elim
    · exact h
    · exact (ne_of_lt (lt j i h) hij.symm).elim
  have hc' := card_le_card_of_injOn (s:=univ) (t:=L) w (fun i _ => hw i) hinj
  simp at hc'
  omega

theorem exists_seven : ∃ x, hard 7 x := by
  apply separated_seven (fun i => 7^i.val) (by intro i; positivity)
  intro i j hij
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide) hij

end Collapse7

namespace Collapse7

open OMA.S_oeis_a293929

theorem sInf_upper {n x : ℕ} (h : hard n x) : a n ≤ x :=
  Nat.sInf_le (s := {y | hard n y}) h

theorem failed_inequality :
    ¬ (∀ n : ℕ, 2 ≤ n → (∃ x : ℕ, ∀ m < n, ¬ CollapsesWith x m) →
      (a n : ℚ) ≤ ((a (n-1) : ℚ) - 1)^2 / 3 + (a (n-2) : ℚ)) := by
  intro h
  have h₇ : hard 7 (a 7) := Nat.sInf_mem (s := {x | hard 7 x}) exists_seven
  have hB : 3006691795527137743082176 < a 7 := cost_bound h₇
  have hl : (3006691795527137743082176:ℚ) < (a 7:ℚ) := by exact_mod_cast hB
  have h₅ : (a 5:ℚ) ≤ 3014173 := by exact_mod_cast sInf_upper witness5_p.down
  have h₆ : (a 6:ℚ) ≤ 3003344034004 := by exact_mod_cast sInf_upper witness6_p.down
  have ha : (a 7:ℚ) ≤ ((a 6:ℚ)-1)^2 / 3 + (a 5:ℚ) := h 7 (by decide) exists_seven
  have hm : 0 ≤ (3003344034004-(a 6:ℚ)) * ((a 6:ℚ)+3003344034002) :=
    mul_nonneg (sub_nonneg.mpr h₆) (by positivity)
  nlinarith only [hl,h₅,ha,hm]

end Collapse7

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a293929.main) :=
  fun h => Collapse7.failed_inequality h.2
