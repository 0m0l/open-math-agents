import OMAStatements.S_oeis_a379643
import Mathlib

/-!
# A379643: a prime on the negative y-axis

The endpoint X = 5302221931939 is due to Leandro Hector Gallego
(OEIS A379643, 27 Nov 2026; DOI 10.5281/zenodo.24516893); the same example is
discussed in the project notes by titoreinaldo and MELBKIMT. We do not use the
tabulated prime counts as hypotheses or need to certify primality of X:
the last prime at or below X has the same position as the walk cut off at X.

Encode the four odd classes mod 8 by 1, λ, -1, -λ in ZMod (λ²-1), λ = 2^52.
This is multiplicative. The sum P over odd primes encodes -y + λx. We
recover both coordinates without any modular ambiguity from the length bound.

The computation is a weighted combinatorial prime count. F(n,p) is the sum of
weights on positive integers ≤ n free of prime factors below p. From the
sieve identity for F we telescope the large primes down to Y = 17437,
accounting for semiprimes (decomp). A truncated inclusion-exclusion at Y
then gives the ordinary leaves and a sum of special leaves (F_ie). For
small p we accumulate these using segmented rough-number sieves. For large p
a remaining divisor must itself be prime, and F reduces to a prime sum.

All tables are checked against these identities. The rank query in a
segmented sieve uses parallel nibble sums followed by cumulative 32-bit
words; both the lane bounds and absence of carries are proved below.
The sparse certificates cover consecutive segments and simultaneously
accumulate the semiprime correction. The dense certificates cover consecutive
ranges of prime indices within each of the nine short initial segments.
Only natural number operations and reduction by the Lean kernel are used to
verify the arithmetic certificates.
-/

namespace GridCounter

open Finset

def X0 : ℕ := 5302221931939
def Y0 : ℕ := 17437
def L0 : ℕ := 2302655
def Z0 : ℕ := 1517
def W : ℕ := 20282409603651670423947251286015
def lam : ℕ := 4503599627370496
abbrev R := ZMod W

def wt (m : ℕ) : R :=
  if m % 8 = 1 then 1
  else if m % 8 = 3 then (lam : R)
  else if m % 8 = 5 then -1
  else if m % 8 = 7 then -(lam : R) else 0

lemma lam_sq : (lam : R) * lam = 1 := by
  have e : lam * lam = 1 + W := by decide
  rw [← Nat.cast_mul, e, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero]

lemma wt_mul (a b : ℕ) : wt (a*b) = wt a * wt b := by
  unfold wt
  rw [Nat.mul_mod]
  have ha : a % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb : b % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize a % 8 = s at ha ⊢
  generalize b % 8 = t at hb ⊢
  interval_cases s <;> interval_cases t <;>
    norm_num [neg_mul, mul_neg, lam_sq]

def rough (p n : ℕ) : Prop := ∀ q < p, Nat.Prime q → ¬q ∣ n
instance (p n : ℕ) : Decidable (rough p n) := by unfold rough; infer_instance

def op (m : ℕ) : Prop := m.Prime ∧ 2 < m
instance (m : ℕ) : Decidable (op m) := by unfold op; infer_instance

def pw (m : ℕ) : R := if op m then wt m else 0
def pc (m : ℕ) : R := if op m then 1 else 0
def fw (p m : ℕ) : R := if rough p m then wt m else 0
def P (n : ℕ) : R := ∑ m ∈ Ioc 0 n, pw m
def F (n p : ℕ) : R := ∑ m ∈ Ioc 0 n, fw p m

lemma wt_sq {p : ℕ} (hp : op p) : wt p * wt p = 1 := by
  have e : ¬ 2 ∣ p := by
    intro h
    have := hp.1.eq_one_or_self_of_dvd 2 h
    have := hp.2
    omega
  have q : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases q with q|q|q|q <;> simp [wt, q, lam_sq]

lemma rough_succ (p n : ℕ) :
    rough (p+1) n ↔ rough p n ∧ (p.Prime → ¬p ∣ n) := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (by omega), h p (by omega)⟩
  · rintro ⟨h,r⟩ q hq
    by_cases e : q = p
    · subst q; exact r
    · exact h q (by omega)

lemma rough_mul {p : ℕ} (hp : p.Prime) (n : ℕ) :
    rough p (n*p) ↔ rough p n := by
  constructor
  · exact fun h q lt hq hdiv => h q lt hq (dvd_mul_of_dvd_left hdiv _)
  · intro h q lt hq hdiv
    rcases hq.dvd_mul.mp hdiv with hdiv | hdiv
    · exact h q lt hq hdiv
    · rcases hp.eq_one_or_self_of_dvd q hdiv with h1|h1
      · exact hq.ne_one h1
      · omega

lemma sum_multiple (n p : ℕ) (hp : 0 < p) (f : ℕ → R) :
    (∑ m ∈ (Ioc 0 n).filter (p ∣ ·), f m) = ∑ m ∈ Ioc 0 (n/p), f (m*p) := by
  symm
  apply sum_bij (fun m _ => m*p)
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos h1 hp, (Nat.le_div_iff_mul_le hp).mp h2⟩,
      dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h
  · intro m hm
    obtain ⟨hm,d⟩ := mem_filter.mp hm
    obtain ⟨t,rfl⟩ := d
    rw [mul_comm] at hm ⊢
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    exact ⟨t, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_right h1, (Nat.le_div_iff_mul_le hp).mpr h2⟩, rfl⟩
  · intros; rfl

lemma F_drop (n p : ℕ) (hp : p.Prime) :
    F n (p+1) = F n p - wt p * F (n/p) p := by
  have h : (∑ m ∈ (Ioc 0 n).filter (p ∣ ·), fw p m) = wt p * F (n/p) p := by
    rw [sum_multiple n p hp.pos, F, mul_sum]
    apply sum_congr rfl
    intro m _
    unfold fw
    simp only [rough_mul hp m, wt_mul]
    split <;> ring
  rw [← h, F, F, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  unfold fw
  simp only [rough_succ]
  by_cases d : p ∣ m <;> simp [d, hp]

lemma F_skip (n p : ℕ) (hp : ¬ p.Prime) : F n (p+1) = F n p := by
  unfold F
  apply sum_congr rfl
  intro m _
  simp [fw, rough_succ, hp]

lemma rough_small {n p : ℕ} (hn : 0 < n) (h : n < p^2) :
    rough p n ↔ n=1 ∨ (p ≤ n ∧ n.Prime) := by
  constructor
  · intro hr
    by_cases h1 : n=1
    · exact Or.inl h1
    right
    have le : p ≤ n.minFac := by
      by_contra! hlt
      exact hr _ hlt (Nat.minFac_prime h1) (Nat.minFac_dvd n)
    refine ⟨le.trans (Nat.le_of_dvd hn (Nat.minFac_dvd n)), ?_⟩
    by_contra hc
    exact h.not_ge ((Nat.pow_le_pow_left le 2).trans (Nat.minFac_sq_le_self hn hc))
  · rintro (rfl|⟨le,hp⟩) q hq pq d
    · exact pq.ne_one (Nat.eq_one_of_dvd_one d)
    · rcases hp.eq_one_or_self_of_dvd q d with e|e
      · exact pq.ne_one e
      · omega

lemma intervals {a b c : ℕ} (h : a ≤ b) (k : b ≤ c) (f : ℕ → R) :
    (∑ m ∈ Ioc a b, f m) + ∑ m ∈ Ioc b c, f m = ∑ m ∈ Ioc a c, f m := by
  rw [← sum_union]
  · congr 1
    ext m
    simp only [mem_union, mem_Ioc]
    omega
  · refine disjoint_left.mpr ?_
    intro m hm hn
    exact (mem_Ioc.mp hn).1.not_ge (mem_Ioc.mp hm).2

lemma F_final {n p : ℕ} (hp : 2 < p) (le : p-1 ≤ n) (h : n < p^2) :
    F n p = 1 + P n - P (p-1) := by
  have e : (∑ m ∈ Ioc 0 n, if m=1 then (1:R) else 0) = 1 := by
    rw [sum_ite_eq']
    simp [show 1 ≤ n by omega]
  have u : P n = P (p-1) + ∑ m ∈ Ioc (p-1) n, pw m :=
    (intervals (Nat.zero_le _) le pw).symm
  rw [u, add_left_comm, add_sub_cancel_left]
  rw [F, ← e]
  have v : Ioc (p-1) n = (Ioc 0 n).filter (p ≤ ·) := by
    ext m
    simp only [mem_Ioc, mem_filter]
    omega
  rw [v, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro m hm
  obtain ⟨hm,hn⟩ := mem_Ioc.mp hm
  simp only [fw, pw, op, rough_small hm (hn.trans_lt h)]
  by_cases h1 : m=1
  · subst m; simp [wt, show ¬ p ≤ 1 by omega]
  by_cases h2 : p ≤ m
  · simp [h1,h2,hp.trans_le h2]
  · simp [h1,h2]

end GridCounter

namespace GridCounter

open Finset

def largeP (i : ℕ) : R := pw i * P (X0 / i)
def J : R := ∑ i ∈ Ioc Y0 L0, pw i
def Nlarge (a b : ℕ) : R := ∑ i ∈ Ioc a b, pc i
def semis (a b : ℕ) : R := ∑ i ∈ Ioc a b, largeP i
def H (p : ℕ) : R := 2 * F X0 (p+1) + 2 * P p - P p ^ 2

set_option maxRecDepth 800 in
lemma P_prev (p : ℕ) (hp : 0 < p) : P p = P (p-1) + pw p := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact sum_Ioc_succ_top (Nat.zero_le _) pw

set_option maxRecDepth 800 in
lemma telescope {a b : ℕ} (f : ℕ → R) (h : a ≤ b) :
    (∑ p ∈ Ioc a b, (f p - f (p-1))) = f b - f a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ n hn ih => rw [sum_Ioc_succ_top hn, ih, Nat.add_sub_cancel]; ring

set_option maxRecDepth 800 in
lemma F_after {p : ℕ} (hp : p ∈ Ioc Y0 L0) :
    F (X0/p) p = 1 + P (X0/p) - P (p-1) := by
  obtain ⟨l,u⟩ := mem_Ioc.mp hp
  have nl : 2 < p := lt_trans (show 2 < Y0 by decide) l
  have np : 0 < p := by omega
  apply F_final nl
  · have h : p*p ≤ X0 := (Nat.mul_le_mul u u).trans (show L0 * L0 ≤ X0 by decide)
    exact (Nat.sub_le p _).trans ((Nat.le_div_iff_mul_le np).mpr h)
  · apply Nat.div_lt_iff_lt_mul np |>.mpr
    exact lt_of_lt_of_le (show X0 < (Y0+1)^2 * (Y0+1) by decide)
      (Nat.mul_le_mul (Nat.pow_le_pow_left l 2) l)

set_option maxRecDepth 800 in
lemma H_step {p : ℕ} (hp : p ∈ Ioc Y0 L0) :
    H p - H (p-1) = -(2 * largeP p) - pc p := by
  have l : 2 < p := lt_trans (show 2 < Y0 by decide) (mem_Ioc.mp hp).1
  have h : 0 < p := by omega
  unfold H largeP
  rw [Nat.sub_add_cancel h, P_prev p h]
  by_cases pr : p.Prime
  · have r : op p := ⟨pr,l⟩
    rw [F_drop X0 p pr, F_after hp]
    simp only [pw, pc, if_pos r]
    have hr := wt_sq r
    linear_combination -hr
  · have r : ¬ op p := fun h' => pr h'.1
    rw [F_skip X0 p pr]
    simp only [pw, pc, if_neg r]
    ring

set_option maxRecDepth 800 in
lemma finish (p q r s t j g h : R)
    (hs : 2*s + 2*r - r^2 - (2*t+2*q-q^2) = -(2*g) - h)
    (hf : s = 1+p-r) (hp : r=q+j) :
    2*p = 2*(q-1+t-g+j*q)+j^2-h := by
  rw [hf,hp] at hs
  linear_combination hs

set_option maxRecDepth 800 in
lemma H_sum (a b : ℕ) (l : a ≤ b)
    (f : ∀ p ∈ Ioc a b, H p - H (p-1) = -(2 * largeP p) - pc p) :
    H b - H a = -(2 * semis a b) - Nlarge a b := by
  unfold semis Nlarge
  rw [← telescope H l, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
  exact sum_congr rfl f

set_option maxRecDepth 800 in
lemma F_top (x l : ℕ) (h1 : 2 < l+1) (h2 : l ≤ x) (h3 : x < (l+1)^2) :
    F x (l+1) = 1 + P x - P l := by
  simpa only [Nat.add_sub_cancel] using
    (F_final (n:=x) (p:=l+1) h1 (by simpa only [Nat.add_sub_cancel]) h3)

set_option maxRecDepth 800 in
lemma P_sum (a b : ℕ) (h : a ≤ b) : P b = P a + ∑ i ∈ Ioc a b, pw i :=
  (intervals (Nat.zero_le _) h pw).symm

set_option maxRecDepth 800 in
lemma H_sum' : H L0 - H Y0 = -(2 * semis Y0 L0) - Nlarge Y0 L0 :=
   H_sum Y0 L0 (by decide) (@H_step)

set_option maxRecDepth 800 in
lemma F_top' : F X0 (L0+1) = 1 + P X0 - P L0 :=
   F_top X0 L0 (by decide) (by decide) (by decide)

set_option maxRecDepth 800 in
lemma P_sum' : P L0 = P Y0 + J := P_sum Y0 L0 (by decide)

set_option maxRecDepth 800 in
lemma decomp :
    2 * P X0 =
      2 * (P Y0 - 1 + F X0 (Y0+1) - semis Y0 L0 + J * P Y0) + J^2 - Nlarge Y0 L0 :=
  finish (P X0) (P Y0) (P L0) (F X0 (L0+1)) (F X0 (Y0+1)) J (semis Y0 L0) (Nlarge Y0 L0) H_sum' F_top' P_sum'

end GridCounter

namespace GridCounter
open Finset

def mass (p : ℕ) (c : ℕ → R) : R :=
  ∑ d ∈ Ioc 0 Y0, c d * F (X0 / d) p

def branch (p : ℕ) (c : ℕ → R) (d : ℕ) : R :=
  c d * F (X0/(d*p)) p

def loss (p : ℕ) (c : ℕ → R) : R :=
  - wt p * ∑ d ∈ Ioc (Y0/p) Y0, branch p c d

def link (p : ℕ) (c c' : ℕ → R) : Prop :=
  ∀ m ∈ Ioc 0 Y0, c m = c' m - if p ∣ m then wt p * c' (m/p) else 0

lemma mass_co {p : ℕ} {c c' : ℕ → R} (hp : 0 < p) (hc : link p c c') :
    mass p c = mass p c' - wt p * ∑ d ∈ Ioc 0 (Y0/p), branch p c' d := by
  let g (m : ℕ) := c' (m/p) * F (X0/m) p
  have v : (∑ m ∈ (Ioc 0 Y0).filter (p ∣ ·), g m) =
      ∑ d ∈ Ioc 0 (Y0/p), branch p c' d := by
    rw [sum_multiple Y0 p hp]
    exact sum_congr rfl (fun i _ => by simp [g,branch,Nat.mul_div_cancel i hp])
  rw [← v, sum_filter, mul_sum, mass, mass, ← sum_sub_distrib]
  apply sum_congr rfl
  intro m hm
  rw [hc m hm]
  unfold g
  split <;> ring

lemma mass_prime {p : ℕ} (hp : p.Prime) (c : ℕ → R) :
    mass (p+1) c = mass p c - wt p * ∑ d ∈ Ioc 0 Y0, branch p c d := by
  rw [mass,mass,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [F_drop _ p hp,Nat.div_div_eq_div_mul,branch]
  ring

lemma F_gap {p q : ℕ} (h : p ≤ q) (h0 : ∀ r, p ≤ r → r < q → ¬ r.Prime) (m : ℕ) :
    F m q = F m p := by
  induction q, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [F_skip m j (h0 j hj (by omega))]
    exact ih (fun r he hl => h0 r he (by omega))

def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ p < q ∧ (∀ r, p < r → r < q → ¬ r.Prime)

lemma mass_step {p q : ℕ} {c c' : ℕ → R} (hg : Consecutive p q)
    (hc : link p c c') :
    mass q c' - mass p c = loss p c' := by
  obtain ⟨hp,hlt,h0⟩ := hg
  have gap : mass q c' = mass (p+1) c' := by
    unfold mass
    exact sum_congr rfl fun d _ => congrArg (c' d * ·) (F_gap hlt h0 _)
  rw [gap,mass_co hp.pos hc,mass_prime hp,loss,
      ← intervals (Nat.zero_le _) (Nat.div_le_self Y0 p) (branch p c')]
  ring

lemma finishMass {p : ℕ} {c : ℕ → R}
    (hc : ∀ d ∈ Ioc 0 Y0, c d = if d=1 then 1 else 0) :
    mass p c = F X0 p := by
  have h : mass p c = ∑ d ∈ Ioc 0 Y0, if d=1 then F X0 p else 0 := by
    unfold mass
    apply sum_congr rfl
    intro d hd
    rw [hc _ hd]
    split
    · next he => simp [he]
    · simp
  rw [h,sum_ite_eq']
  simp [show 1 ≤ Y0 by decide]

lemma IE (k : ℕ) (u : ℕ → ℕ) (C : ℕ → ℕ → R)
    (first : u 0 = 3) (last : u k = Y0 + 1)
    (hseq : ∀ i < k, Consecutive (u i) (u (i+1)))
    (hc : ∀ i < k, link (u i) (C i) (C (i+1)))
    (hstop : ∀ d ∈ Ioc 0 Y0, C k d = if d=1 then 1 else 0) :
    F X0 (Y0 + 1) = mass 3 (C 0) + ∑ i ∈ range k, loss (u i) (C (i+1)) := by
  have h := sum_range_sub (fun i => mass (u i) (C i)) k
  have l : (∑ i ∈ range k, loss (u i) (C (i+1))) =
      mass (u k) (C k) - mass (u 0) (C 0) := by
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i hi
    exact (mass_step (hseq i (mem_range.mp hi)) (hc i (mem_range.mp hi))).symm
  rw [l,finishMass hstop,first,last]
  abel

lemma large_loss {p : ℕ} (hp : Z0 < p) (hy : p ≤ Y0) (d : ℕ)
    (hd : p < d) (hu : d ≤ Y0) :
    F (X0/(d*p)) p = 1 + P (X0/(d*p)) - P (p-1) := by
  have l : 2 < p := lt_trans (show 2 < Z0 by decide) hp
  have hpos : 0 < d*p := Nat.mul_pos (by omega) (by omega)
  apply F_final l
  · apply (Nat.le_div_iff_mul_le hpos).mpr
    refine le_trans ?_ (show Y0 * (Y0*Y0) ≤ X0 by decide)
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hu hy)
  · apply (Nat.div_lt_iff_lt_mul hpos).mpr
    exact lt_of_lt_of_le (show X0 < (Z0+1)^2 * ((Z0+1)*(Z0+1)) by decide)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hp 2) (Nat.mul_le_mul (by omega) hp))

end GridCounter

namespace GridCounter

open Finset

/- A geometric word is a string of k copies of the w-bit digit 1.
The digit lemmas below apply to the sieve, the population count and the
cumulative rank query. The computations use only natural arithmetic. -/
def slice (i w z : ℕ) := z / 2^i % 2^w

lemma slice_test (i w z j : ℕ) :
    (slice i w z).testBit j = (decide (j < w) && z.testBit (i+j)) := by
  rw [slice, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

lemma slice_mod {i w n z : ℕ} (h : i+w ≤ n) :
    slice i w (z % 2^n) = slice i w z := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have hij : i+j < n := by omega
    simp [slice_test, Nat.testBit_mod_two_pow, hj, hij]
  · simp [slice_test, hj]

lemma slice_first (w z : ℕ) : slice 0 w z = z % 2^w := by simp [slice]

lemma slice_low (i w u a z : ℕ) (ha : a < 2^i) :
    slice (i+u) w (a + 2^i*z) = slice u w z := by
  rw [slice, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ha, zero_add, slice]

lemma expand (i w x : ℕ) : x % 2^(i+w) = x % 2^i + 2^i * slice i w x := by
  rw [slice, pow_add, ← Nat.mod_mul_right_div_self]
  conv_lhs => rw [← Nat.mod_add_div (x % _) (2^i)]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

lemma slice_add (k w x y : ℕ)
    (h : ∀ j ≤ k, slice (w*j) w x + slice (w*j) w y < 2^w) :
    slice (w*k) w (x+y) = slice (w*k) w x + slice (w*k) w y := by
  suffices hh : ∀ n ≤ k+1, (x+y) % 2^(w*n) = x % 2^(w*n) + y % 2^(w*n) by
    have hu := hh (k+1) le_rfl
    rw [Nat.mul_succ, expand, expand, expand, hh k (by omega)] at hu
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(w*k) by positivity)
    rw [mul_add]
    omega
  intro n hn
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hl := Nat.mod_lt (x+y) (show 0 < 2^(w*n) by positivity)
    rw [ih (by omega)] at hl
    have ht := Nat.mul_le_mul_left (2^(w*n)) (h n (by omega))
    rw [Nat.mul_succ] at ht
    rw [Nat.mul_succ, Nat.add_mod, expand (w*n) w x, expand (w*n) w y]
    apply Nat.mod_eq_of_lt
    rw [pow_add]
    rw [mul_add] at ht
    omega

def grid (d k : ℕ) := ((1 <<< (d*k))-1)/((1<<<d)-1)

lemma grid_eq (d k : ℕ) (_hd : 0 < d) :
    grid d k * (2^d-1) = 2^(d*k)-1 := by
  have he : (2^d-1) ∣ 2^(d*k)-1 := by
    rw [pow_mul]
    exact Nat.sub_dvd_pow_sub_pow (2^d) 1 k |>.trans (by simp)
  simp only [grid, Nat.shiftLeft_eq, one_mul]
  exact Nat.div_mul_cancel he

lemma grid_succ (d k : ℕ) (hd : 0 < d) :
    grid d (k+1) = 1 + 2^d * grid d k := by
  have hd' := Nat.one_lt_two_pow hd.ne'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^d-1 by omega)
  rw [grid_eq _ _ hd, add_mul, one_mul, mul_assoc, grid_eq _ _ hd, Nat.mul_succ,
    pow_add, Nat.mul_sub, mul_one]
  have hk := Nat.two_pow_pos (d*k)
  have he := Nat.mul_le_mul_left (2^d) hk
  change 2^d * 1 ≤ _ at he
  rw [mul_one] at he
  rw [mul_comm (2^(d*k))]
  omega

lemma slice_grid (d k i a : ℕ) (hd : 0 < d) (hi : i < k) (ha : a < 2^d) :
    slice (d*i) d (a * grid d k) = a := by
  induction i generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [mul_zero, slice_first, grid_succ _ _ hd, mul_add, mul_one, mul_left_comm a (2^d),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [grid_succ _ _ hd, mul_add a, mul_one, mul_left_comm a (2^d), Nat.mul_succ,
        add_comm (d*i), slice_low _ _ _ _ _ ha]
      exact ih k (by omega)

lemma grid_bit (d k j : ℕ) (hd : 0 < d) (hj : j < d*k) :
    (grid d k).testBit j = true ↔ d ∣ j := by
  have h := slice_grid d k (j/d) 1 hd ((Nat.div_lt_iff_lt_mul hd).mpr
    (by simpa [mul_comm] using hj)) (Nat.one_lt_two_pow hd.ne')
  rw [one_mul] at h
  have hr := congrArg (fun u : ℕ => u.testBit (j%d)) h
  change (slice _ _ _).testBit _ = (2^0 : ℕ).testBit (j%d) at hr
  rw [slice_test, Nat.testBit_two_pow, Nat.div_add_mod] at hr
  simp only [Nat.mod_lt j hd, decide_true, Bool.true_and] at hr
  rw [hr, decide_eq_true_eq, eq_comm, Nat.dvd_iff_mod_eq_zero]

lemma shift_band (x n i w : ℕ) (h : i+w ≤ n) :
    slice i w (x * 2^n) = 0 := by
  rw [← slice_mod h, Nat.mul_mod_left]
  simp [slice]

end GridCounter

namespace GridCounter

open Finset

/- No-borrow subtraction, and the per-nibble 1+b₀−b₂. -/
lemma slice_sub (k w x y : ℕ) (hxy : y ≤ x)
    (h : ∀ j ≤ k, slice (w*j) w y ≤ slice (w*j) w x) :
    slice (w*k) w (x-y) = slice (w*k) w x - slice (w*k) w y := by
  have hl : ∀ n ≤ k+1, y % 2^(w*n) ≤ x % 2^(w*n) := by
    intro n hn
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [Nat.mul_succ, expand, expand]
      exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_left _ (h n (by omega)))
  have hh (n : ℕ) (hn : n ≤ k+1) : (x-y) % 2^(w*n) + y % 2^(w*n) = x % 2^(w*n) := by
    let d := 2^(w*n)
    have he : x-y ≡ (x%d - y%d) [MOD d] := by
      apply Nat.ModEq.add_left_cancel (show y ≡ y%d [MOD d] from (Nat.mod_mod _ _).symm)
      rw [Nat.add_sub_of_le hxy, Nat.add_sub_of_le (hl n hn)]
      exact (Nat.mod_mod _ _).symm
    have hx : x%d - y%d < d := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by unfold d; positivity))
    show (x-y)%d + y%d = x%d
    rw [he, Nat.mod_eq_of_lt hx, Nat.sub_add_cancel (hl n hn)]
  have hu := hh (k+1) le_rfl
  rw [Nat.mul_succ, expand, expand, expand] at hu
  apply (Nat.eq_sub_of_add_eq _)
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^(w*k) by positivity)
  rw [mul_add]
  have := hh k (by omega)
  omega

def bit (x i : ℕ) := if x.testBit i then 1 else 0

lemma bit_le (x i : ℕ) : bit x i ≤ 1 := by unfold bit; split <;> omega

lemma bit_shift (x i k : ℕ) : bit (x >>> i) k = bit x (i+k) := by
  simp [bit, Nat.testBit_shiftRight]

def oneRows (x i n : ℕ) := ∑ j ∈ range n, bit x (4*(i+j))
def adj (x i n : ℕ) := ∑ j ∈ range n, (1 + bit x (4*(i+j)) - bit x (4*(i+j)+2))

lemma one_le (x i n : ℕ) : oneRows x i n ≤ n := by
  unfold oneRows
  exact (sum_le_sum (g := fun _ => 1) (fun j _ => bit_le _ _)).trans (by simp)

lemma adj_le (x i n : ℕ) : adj x i n ≤ 2*n := by
  unfold adj
  apply le_trans (sum_le_sum (g := fun _ => 2) _)
  · simp [mul_comm]
  · intro j _
    have := bit_le x (4*(i+j))
    omega

lemma adj_split (x i u v : ℕ) : adj x i (u+v) = adj x i u + adj x (i+u) v := by
  simp [adj, sum_range_add, add_assoc]

lemma adj_eq (x n : ℕ) : adj x 0 n = n + oneRows x 0 n - oneRows (x >>> 2) 0 n := by
  apply (Nat.eq_sub_of_add_eq _)
  unfold adj oneRows
  rw [← sum_add_distrib]
  conv_rhs => lhs; rw [show n = ∑ _j ∈ range n, 1 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [bit_shift, add_comm 2, Nat.sub_add_cancel]
  have := bit_le x (4*(0+j)+2)
  omega

def nib (n x : ℕ) :=
  let q := grid 4 (n/4)
  q + (x &&& q) - ((x >>> 2) &&& q)

lemma nib_eq (n x j : ℕ) (hj : 4*(j+1) ≤ n) :
    slice (4*j) 4 (nib n x) = adj x j 1 := by
  let q := grid 4 (n/4)
  have hq (i : ℕ) (hi : i ≤ j) : slice (4*i) 4 q = 1 := by
    have h := slice_grid 4 (n/4) i 1 (by decide) (by omega) (by decide)
    simpa [q] using h
  have hx (a i : ℕ) (hi : i ≤ j) : slice (4*i) 4 (a &&& q) = bit a (4*i) := by
    have he : slice (4*i) 4 (a &&& q) = slice (4*i) 4 a &&& slice (4*i) 4 q := by
      apply Nat.eq_of_testBit_eq
      intro l
      simp [slice_test, Nat.testBit_and, Bool.and_left_comm, Bool.and_assoc]
    rw [he, hq i hi, show (1 : ℕ) = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    unfold bit slice
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ (2:ℕ)^4), pow_one, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]; split <;> omega
  have hy (i : ℕ) (hi : i ≤ j) :
      slice (4*i) 4 (q + (x &&& q)) = 1 + bit x (4*i) := by
    rw [slice_add, hq i hi, hx x i hi]
    intro k hk
    rw [hq k (by omega), hx x k (by omega)]
    have := bit_le x (4*k)
    omega
  change slice (4*j) 4 (q + (x &&& q) - ((x >>> 2) &&& q)) = _
  rw [slice_sub _ _ _ _ (Nat.and_le_right.trans (Nat.le_add_right _ _)),
      hy j le_rfl, hx (x >>> 2) j le_rfl, bit_shift, add_comm 2]
  · simp [adj]
  · intro i hi
    rw [hy i hi, hx _ i hi]
    exact (bit_le _ _).trans (Nat.le_add_right _ _)

end GridCounter

namespace GridCounter

open Finset

def stage (n w a : ℕ) : ℕ :=
  let m := ((1<<<n)-1)/((1<<<w)+1)
  (a &&& m) + ((a >>> w) &&& m)

lemma stage_mask (n w j : ℕ) (hw : 0 < w) (hn : 2*w ∣ n) (hj : (2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (((1<<<n)-1)/((1<<<w)+1)) = 2^w-1 := by
  obtain ⟨k, rfl⟩ := hn
  have hi : j < k := Nat.le_of_mul_le_mul_left hj (by positivity)
  have hw' := Nat.one_lt_two_pow hw.ne'
  have he : 2^(2*w)-1 = (2^w - 1) * (2^w + 1) := by
    rw [two_mul, pow_add, Nat.sub_mul, one_mul, mul_add, mul_one]
    omega
  have hh : ((1 <<< (2*w*k))-1)/((1<<<w)+1) = (2^w-1)*grid (2*w) k := by
    simp only [Nat.shiftLeft_eq, one_mul]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [mul_comm _ (grid _ _), mul_assoc (grid _ _), ← he, grid_eq _ _ (by positivity)]
  rw [hh]
  apply slice_grid _ _ _ _ (by positivity) hi
  rw [two_mul, pow_add]
  have hm := Nat.mul_le_mul_left (2^w) (Nat.one_le_of_lt hw')
  rw [mul_one] at hm
  omega

lemma stage_and (n w a j : ℕ) (hw : 0 < w) (hn : 2*w ∣ n) (hj : (2*w)*(j+1) ≤ n) :
    slice (2*w*j) (2*w) (a &&& (((1<<<n)-1)/((1<<<w)+1))) =
      slice (2*w*j) w a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun z : ℕ => z.testBit i) (stage_mask n w j hw hn hj)
  change (slice _ _ _).testBit i = (2^w - 1 : ℕ).testBit i at hi
  rw [slice_test, Nat.testBit_two_pow_sub_one] at hi
  rw [slice_test, Nat.testBit_and, slice_test]
  rw [Bool.and_left_comm, hi, Bool.and_comm]


def Rows (n d a x : ℕ) :=
  ∀ j : ℕ, 4*d*(j+1) ≤ n → slice (4*d*j) (4*d) a = adj x (d*j) d

lemma stage_rows (n d a x : ℕ) (hd : 0 < d) (hn : 2*(4*d) ∣ n) (ha : Rows n d a x) :
    Rows n (2*d) (stage n (4*d) a) x := by
  intro j hj
  let w := 4*d
  let m : ℕ := ((1<<<n)-1)/((1<<<w)+1)
  have hw : 0 < w := by unfold w; omega
  have ew : 4*(2*d) = 2*w := by unfold w; omega
  rw [ew] at hj ⊢
  have hsum (k : ℕ) (hk : k ≤ j) :
      slice (2*w*k) (2*w) (a &&& m) + slice (2*w*k) (2*w) ((a >>> w) &&& m) =
        adj x (2*d*k) (2*d) := by
    have h : 2*w*(k+1) ≤ n := le_trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk)) hj
    have hs : slice (2*w*k) w (a >>> w) = slice (2*w*k+w) w a := by
      rw [slice, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, slice, pow_add, mul_comm (2^w)]
    rw [stage_and n w a k hw hn h, stage_and n w (a >>> w) k hw hn h, hs]
    have e : 2*w*k = w*(2*k) := by ring
    have h1 : w*(2*k+1) ≤ n := by nlinarith
    have h2 : w*(2*k+1+1) ≤ n := by nlinarith
    rw [e, ← Nat.mul_succ, ha (2*k) h1, ha (2*k+1) h2]
    rw [Nat.mul_succ, ← adj_split, ← two_mul, mul_comm 2 d, mul_assoc]
  rw [stage, slice_add]
  · exact hsum j le_rfl
  · intro k hk
    rw [hsum k hk]
    exact lt_of_le_of_lt (le_trans (adj_le _ _ _) (show 2*(2*d) ≤ 2*w by unfold w; omega))
      Nat.lt_two_pow_self

def oct (n x : ℕ) := stage n 16 (stage n 8 (stage n 4 (nib n x)))

lemma oct_rows (n x : ℕ) (hn : 32 ∣ n) : Rows n 8 (oct n x) x := by
  have ha : Rows n 1 (nib n x) x := by
    intro j hj
    rw [one_mul]
    exact nib_eq _ _ _ hj
  exact stage_rows n 4 _ x (by decide) hn
    (stage_rows n 2 _ x (by decide) (dvd_trans (by decide : 16 ∣ 32) hn)
      (stage_rows n 1 _ x (by decide) (dvd_trans (by decide : 8 ∣ 32) hn) ha))

def block (x i k : ℕ) := adj x i k + 65536 * adj (x >>> 1) i k

lemma block_bound (x i k : ℕ) (hk : k < 32768) : block x i k < 2^32 := by
  have := adj_le x i k
  have := adj_le (x >>> 1) i k
  unfold block
  omega

def bulk (n x : ℕ) := oct n x + (oct n (x >>> 1) <<< 16)

lemma bulk_rows (n x j : ℕ) (hn : 32 ∣ n) (hj : 32*(j+1) ≤ n) :
    slice (32*j) 32 (bulk n x) = block x (8*j) 8 := by
  have hshift (i : ℕ) (hi : i ≤ j) :
      slice (32*i) 32 (oct n (x >>> 1) <<< 16) = 65536 * adj (x >>> 1) (8*i) 8 := by
    let a := oct n (x >>> 1)
    have he (k : ℕ) (hk : k ≤ i) : slice (32*k) 32 a = adj (x >>> 1) (8*k) 8 :=
      oct_rows n _ hn k (by omega)
    have hl : ∀ k ≤ i, a % 2^(32*k) * 65536 < 2^(32*k) := by
      intro k hk
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        rw [Nat.mul_succ 32 k, expand, he k (by omega), pow_add]
        have ha := ih (by omega)
        have hb := Nat.mul_le_mul_left (2^(32*k)) (adj_le (x >>> 1) (8*k) 8)
        rw [add_mul, mul_assoc (2^(32*k))]
        have hm := Nat.mul_le_mul_left (2^(32*k))
          (show 1 + adj (x >>> 1) (8*k) 8*65536 ≤ 2^32 by
            have := adj_le (x >>> 1) (8*k) 8
            omega)
        rw [mul_add, mul_one] at hm
        exact lt_of_lt_of_le (Nat.add_lt_add_right ha _) hm
    change slice (32*i) 32 (a <<< 16) = _
    have hh : a <<< 16 = a % 2^(32*i) * 65536 + 2^(32*i)*(65536*(a / 2^(32*i))) := by
      rw [Nat.shiftLeft_eq, show (2:ℕ)^16 = 65536 by decide]
      conv_lhs => lhs; rw [← Nat.mod_add_div a (2^(32*i))]
      ring
    rw [hh]
    exact (slice_low (32*i) 32 0 _ (65536*(a/2^(32*i))) (hl i le_rfl)).trans (by
      rw [slice_first]
      rw [Nat.mul_mod, Nat.mod_eq_of_lt (show (65536:ℕ) < 2^32 by decide),
      ← slice, he i le_rfl, Nat.mod_eq_of_lt]
      have := adj_le (x >>> 1) (8*i) 8
      omega)
  have h (i : ℕ) (hi : i ≤ j) :
      slice (32*i) 32 (oct n x) + slice (32*i) 32 (oct n (x >>> 1) <<< 16) = block x (8*i) 8 := by
    change slice (4*8*i) (4*8) _ + _ = _
    rw [oct_rows n x hn i (by omega), hshift i hi]
    rfl
  rw [bulk, slice_add]
  · exact h j le_rfl
  · intro i hi
    rw [h i hi]
    exact block_bound _ _ _ (by decide)

end GridCounter

namespace GridCounter

open Finset

def tab (n x : ℕ) :=
  Nat.shiftLeft (Nat.land (Nat.mul (bulk n x) (grid 32 (n/32))) (Nat.sub (Nat.shiftLeft 1 n) 1)) 32

lemma block_split (x i u v : ℕ) :
    block x i (u+v) = block x i u + block x (i+u) v := by
  unfold block
  rw [adj_split, adj_split]
  ring

lemma prefix_word (n a j : ℕ) (hn : 32 ∣ n) (hn' : n < 131072) (hj : 32*(j+1) ≤ n) :
    slice (32*j) 32 (bulk n a * grid 32 (n/32)) = block a 0 (8*(j+1)) := by
  let v := bulk n a
  let r := v * grid 32 (n/32)
  have he : v + r * 2^32 = r + v * 2^n := by
    have hh : r * (2^32-1) = v * (2^n-1) := by
      unfold r
      rw [mul_assoc, grid_eq 32 _ (by decide), Nat.mul_div_cancel' hn]
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at hh
    have h1 := Nat.mul_le_mul_left v (show 1 ≤ 2^n from Nat.one_le_two_pow)
    rw [mul_one] at h1
    omega
  change slice (32*j) 32 r = _
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have prev (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 (r * 2^32) = block a 0 (8*i) := by
      cases i with
      | zero => rw [mul_zero, shift_band _ _ _ _ (by decide)]; simp [block,adj]
      | succ i =>
        rw [mul_comm r (2^32), ← zero_add (2^32*r), Nat.mul_succ, add_comm _ 32,
          slice_low _ _ _ _ _ (by positivity)]
        exact ih i (by omega) (by omega)
    have step (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 v + slice (32*i) 32 (r * 2^32) = block a 0 (8*(i+1)) := by
      rw [bulk_rows n a i hn (by omega), prev i h, Nat.mul_succ, block_split, zero_add, add_comm]
    have hcarry (i : ℕ) (h : i ≤ j) :
        slice (32*i) 32 v + slice (32*i) 32 (r * 2^32) < 2^32 := by
      rw [step i h]
      exact block_bound _ _ _ (by omega)
    rw [← step j le_rfl, ← slice_add _ _ _ _ hcarry, he, ← slice_mod (n := n) (z := r + v * 2^n) (by omega),
      Nat.add_mul_mod_self_right, slice_mod (by omega)]

lemma tab_eq (n a j : ℕ) (hn : 32 ∣ n) (hn' : n < 131072) (hj : 32*j ≤ n) :
    slice (32*j) 32 (tab n a) = block a 0 (8*j) := by
  let v := bulk n a * grid 32 (n/32)
  change slice (32*j) 32 (((v &&& ((1 <<< n)-1))) <<< 32) = _
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  cases j with
  | zero => rw [mul_zero, shift_band _ _ _ _ (by decide)]; simp [block,adj]
  | succ j =>
    rw [mul_comm _ (2^32), ← zero_add (2^32*(v%2^n)), Nat.mul_succ 32, add_comm _ 32,
      slice_low _ _ _ _ _ (by positivity), slice_mod (by omega)]
    exact prefix_word n a j hn hn' hj

end GridCounter

namespace GridCounter

open Finset

def n1 (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def lane (x : Nat) := Nat.mod (Nat.land x 286331153) 15
def subcnt (x : Nat) := Nat.sub (Nat.add 8 (lane x)) (lane (Nat.shiftRight x 2))
def r (x b t : Nat) : Nat :=
  let k := Nat.mul (Nat.div t 32) 32
  let u := Nat.land (Nat.shiftRight x k) (n1 (Nat.mod t 32))
  let y := Nat.shiftRight b k
  let a := Nat.add (Nat.land y 65535) (subcnt u)
  let c := Nat.add (Nat.land (Nat.shiftRight y 16) 65535) (subcnt (Nat.shiftRight u 1))
  Nat.sub (Nat.add W (Nat.add a (Nat.mul lam c))) (Nat.mul (Nat.add lam 1) (Nat.add (Nat.div k 4) 8))

lemma lane_eq (x : ℕ) : lane x = oneRows x 0 8 := by
  let q := grid 4 8
  have hx (i : ℕ) (hi : i < 8) : slice (4*i) 4 (x &&& q) = bit x (4*i) := by
    have hq : slice (4*i) 4 q = 1 := by
      simpa [q] using slice_grid 4 8 i 1 (by decide) hi (by decide)
    have he : slice (4*i) 4 (x &&& q) = slice (4*i) 4 x &&& slice (4*i) 4 q := by
      apply Nat.eq_of_testBit_eq
      intro l
      simp [slice_test, Nat.testBit_and, Bool.and_left_comm, Bool.and_assoc]
    rw [he, hq, show (1 : ℕ) = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    unfold bit slice
    rw [Nat.mod_mod_of_dvd _ (by decide : 2^1 ∣ (2:ℕ)^4), pow_one, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]; split <;> omega
  have h (i : ℕ) (hi : i ≤ 8) : (x &&& q) % 2^(4*i) ≡ oneRows x 0 i [MOD 15] := by
    induction i with
    | zero => simp [Nat.ModEq, Nat.mod_one, oneRows]
    | succ i ih =>
      rw [Nat.mul_succ 4, expand, hx i (by omega), show oneRows x 0 (i+1) =
        oneRows x 0 i + bit x (4*i) by simp [oneRows, sum_range_succ]]
      apply (ih (by omega)).add
      have hh : (2:ℕ)^4 ≡ 1 [MOD 15] := by decide
      rw [pow_mul]
      simpa only [one_pow, one_mul] using (hh.pow i).mul_right (bit x (4*i))
  have hh := h 8 le_rfl
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (show q < 2^(4*8) by decide))] at hh
  unfold Nat.ModEq at hh
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (one_le x 0 8) (by decide : (8:ℕ) < 15))] at hh
  exact hh

lemma subcnt_eq (x : ℕ) : subcnt x = adj x 0 8 := by
  change 8 + lane x - lane (x >>> 2) = _
  rw [lane_eq, lane_eq, adj_eq]

def bitWt (x i : ℕ) : R := bit x i * wt (2*i+1)
def bitsum (x n : ℕ) : R := ∑ i ∈ range n, bitWt x i

lemma step_wt (x i : ℕ) : bitsum x (4*i+4) = bitsum x (4*i) +
    (bit x (4*i) : R) + lam * (bit x (4*i+1) : R) - bit x (4*i+2) - lam * (bit x (4*i+3) : R) := by
  have hh (j : ℕ) (hj : j < 4) : (2*(4*i+j)+1)%8 = 2*j+1 := by omega
  have h0 : (2*(4*i)+1)%8 = 1 := by omega
  unfold bitsum
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
  simp only [bitWt, wt, h0, hh 1 (by decide), hh 2 (by decide), hh 3 (by decide)]
  norm_num
  ring

lemma adj_wt (x n : ℕ) : (adj x 0 n : R) + lam * (adj (x >>> 1) 0 n : R) -
    (lam+1 : R) * n = bitsum x (4*n) := by
  induction n with
  | zero => simp [adj, bitsum]
  | succ n ih =>
    rw [Nat.mul_succ, step_wt, ← ih]
    simp only [adj, sum_range_succ, Nat.cast_add, Nat.cast_one, zero_add,
      bit_shift, add_comm 1 (4*n)]
    rw [Nat.cast_sub (le_trans (bit_le _ _) (Nat.le_add_right _ _)),
      Nat.cast_sub (le_trans (bit_le _ _) (Nat.le_add_right _ _))]
    push_cast
    ring_nf

end GridCounter

namespace GridCounter

open Finset

lemma bitwt_slice (x k w i : ℕ) (hk : 4 ∣ k) :
    bitWt (slice k w x) i = if i < w then bitWt x (k+i) else 0 := by
  have hw : (2*(k+i)+1)%8 = (2*i+1)%8 := by omega
  by_cases hl : i < w
  · simp only [bitWt, bit, slice_test, hl, decide_true, Bool.true_and, if_true, wt, hw]
  · simp [bitWt, bit, slice_test, hl]

lemma bitsum_slice (x k w : ℕ) (hk : 4 ∣ k) (hw : w < 32) :
    bitsum x k + bitsum (slice k w x) 32 = bitsum x (k+w) := by
  unfold bitsum
  rw [sum_range_add]
  apply congrArg (fun z : R => (∑ i ∈ range k, bitWt x i) + z)
  simp_rw [fun i => bitwt_slice x k w i hk, ← sum_filter]
  have h : (range 32).filter (fun i => i < w) = range w := by
    ext i; simp; omega
  rw [h]

lemma r_eq (x n t : ℕ) (hn : 32 ∣ n) (hn' : n < 131072) (ht : t ≤ n) :
    (r x (tab n x) t : R) = bitsum x t := by
  let j := t/32
  let k := 32*j
  let u := slice k (t%32) x
  let y := tab n x >>> k
  have hj : 32*j ≤ n := by unfold j; omega
  have h1 : 8*j < 32768 := by omega
  have h2 : y % 2^32 = block x 0 (8*j) := by
    rw [show y = tab n x / 2^(32*j) from Nat.shiftRight_eq_div_pow _ _]
    exact tab_eq n x j hn hn' hj
  have ha : y &&& 65535 = adj x 0 (8*j) := by
    rw [show (65535 : ℕ) = 2^16-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        ← Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^16 ∣ 2^32), h2, block]
    change (_ + 65536 * _) % 65536 = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have := adj_le x 0 (8*j)
    omega
  have hc : (y >>> 16) &&& 65535 = adj (x >>> 1) 0 (8*j) := by
    rw [show (65535 : ℕ) = 2^16-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add, h2, block]
    change (_ + 65536 * _) / 65536 = _
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt, zero_add]
    have := adj_le x 0 (8*j)
    omega
  have hu : ((x >>> (j*32)) &&& n1 (t%32)) = u := by
    change ((x >>> (j*32)) &&& ((1 <<< (t%32))-1)) = u
    rw [mul_comm j, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul,
      Nat.and_two_pow_sub_one_eq_mod]
    rfl
  have hy : (tab n x >>> (j*32)) = y := by rw [mul_comm j]
  change ((W + (((tab n x >>> (j*32)) &&& 65535) + subcnt ((x >>> (j*32)) &&& n1 (t%32)) +
    lam * ((((tab n x >>> (j*32)) >>> 16) &&& 65535) +
      subcnt (((x >>> (j*32)) &&& n1 (t%32)) >>> 1))) -
      (lam+1)*((j*32)/4+8) : ℕ) : R) = _
  rw [hu, hy, ha, hc, subcnt_eq, subcnt_eq, show j*32/4 = 8*j by omega, Nat.cast_sub]
  · push_cast
    rw [ZMod.natCast_self, zero_add]
    have hh := bitsum_slice x k (t%32) (by unfold k; omega) (by omega)
    rw [show k+t%32 = t by unfold k j; omega] at hh
    rw [← hh]
    change _ = bitsum x k + bitsum u (4*8)
    rw [← adj_wt u 8, show k = 4*(8*j) by unfold k; omega, ← adj_wt]
    push_cast
    ring
  · apply le_trans _ (Nat.le_add_right _ _)
    unfold lam W
    omega

end GridCounter

namespace GridCounter

def B0 : Nat := 0x1f900
def shr : Nat := 0x1f
def kZ : Nat := 0xef
def pTable : Nat := 0x441e4417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b000700050003
def piTable : Nat := 0x7d47d47d47d47d37d37d37d37d37d37d27d17d17d17d17d17d17d17d17d07d07d07d07cf7cf7ce7cd7cd7cc7cc7cc7cb7cb7cb7cb7cb7cb7cb7cb7cb7ca7ca7ca7ca7c97c97c97c97c97c87c87c87c87c77c77c77c67c67c67c57c57c47c47c47c47c47c47c47c47c47c37c37c37c27c17c17c17c17c17c17c17c17c17c17c17c17c17c17c17c17c17c07c07c07c07c07c07c07c07c07bf7bf7bf7bf7be7be7be7be7be7be7be7be7be7be7be7bd7bc7bc7bb7bb7bb7bb7bb7bb7ba7b97b97b97b87b87b87b87b87b87b87b87b77b77b77b77b67b67b67b67b67b67b67b67b67b67b67b57b57b57b57b57b57b57b47b47b47b37b37b37b37b37b27b27b27b27b17b17b17b07b07b07b07b07b07b07b07af7af7af7af7af7af7af7af7af7af7af7af7ae7ae7ae7ad7ad7ad7ac7ac7ac7ac7ab7ab7aa7a97a97a97a87a87a87a87a87a77a77a77a77a77a77a77a77a77a67a67a67a57a57a57a47a37a37a37a37a37a37a37a37a27a27a27a27a27a27a27a27a27a27a17a17a17a07a07a079f79f79e79e79e79d79d79d79d79d79d79d79d79d79c79b79b79b79b79b79b79a79a79a79979979879879879879779779779779779779779779779779779779779779679679679679679679579479479479379379379379379379279279279279279279279279279279279279179179179179179179179179179179179179079078f78f78f78f78f78f78e78e78e78d78d78d78d78d78d78c78c78c78c78c78c78c78c78c78c78c78c78c78b78b78a78a78a78978878878878878878878878878878778778778778778778678678578578578478378378378378378378378378278178178178178178178078078078078078077f77f77e77e77e77e77e77e77e77e77e77e77e77e77e77e77e77d77d77d77c77c77c77b77b77b77b77a77a77a77977977977977977977977977977877877877877877777777777777777777777777777777777777777677677677577577577477477377377377377377377377377377377377377277177177077077077077077077076f76f76f76e76e76e76d76d76c76c76c76b76b76b76b76b76b76b76b76b76b76b76b76b76b76b76a76a76a76a76a76a76976976976876776776776776776776676676676676676576576576476476476476476476476376376376376376376376376376276276276276276276276276276276276276276276176176176076076076076076076075f75f75e75e75e75e75e75e75e75e75e75d75c75c75c75b75b75b75a75a75a75a75a75a75a75a75a75a75a75a75975975875775775675675675675675675675675675675675675675675675675675675675675675575475475475475475475375375375375375375375375275275275275175175175075075074f74f74e74e74e74e74e74e74e74d74d74c74b74b74a74974974874874874874874874874874874874874874774774774774774774774774774774774774774674674674574574574574574474474474474474474474474474374274274274274274274174174174174174174174174174174174074074074074074074073f73f73e73e73e73d73d73d73c73c73c73b73b73b73b73b73b73a73973973973873873773773773773773773773773773673673673673673673673673673673673673673673673673673673573573573473473473473373373373273273273173173173073072f72f72f72f72f72f72f72e72e72e72d72d72d72c72c72c72c72c72c72b72b72b72b72b72a72972972872772772672672672672672672672672672672672672672672672672672672672672672672572572472472472472372372272272272172172172172172172071f71f71e71d71d71d71d71d71d71c71c71c71c71c71b71b71b71b71b71b71a71a71a71971971971971971971971971971871771771771771771771671671671671671571571571571471471471471471371371371371371371371271271271271271271271271171171171171171171171071070f70f70f70f70f70f70f70f70f70f70e70e70e70d70d70d70c70c70c70c70c70b70b70b70b70a70a7097097097097097097087087087087087087087077077077077077077067067067067067057057057057047047047037037027027027027027027017007007007007006ff6ff6ff6ff6ff6ff6ff6ff6ff6fe6fd6fd6fd6fd6fd6fc6fc6fc6fb6fb6fb6fa6fa6fa6fa6f96f96f96f96f96f86f76f76f76f76f76f66f66f66f56f46f46f46f36f36f26f26f26f26f26f26f26f26f26f16f16f16f16f06f06f06ef6ef6ef6ef6ef6ee6ee6ee6ee6ee6ee6ee6ee6ee6ed6ed6ed6ec6ec6ec6eb6eb6eb6eb6eb6eb6eb6ea6ea6ea6ea6ea6ea6e96e96e96e96e96e96e86e86e86e86e86e76e66e66e66e56e56e56e56e56e46e46e46e46e46e46e46e36e36e36e26e26e26e26e26e16e16e16e16e06e06e06df6df6de6de6de6de6de6de6dd6dd6dd6dd6dc6dc6dc6dc6dc6dc6dc6dc6dc6dc6dc6db6db6db6db6db6db6db6da6da6d96d96d96d96d96d96d96d96d96d96d96d96d96d96d96d86d86d86d86d86d86d86d76d76d76d76d76d76d66d66d66d56d56d46d46d46d46d36d36d36d36d36d26d26d26d16d16d16d16d16d16d16d16d16d16d16d16d16d06d06d06cf6cf6ce6ce6ce6ce6cd6cd6cd6cd6cd6cc6cb6cb6cb6cb6cb6cb6cb6cb6ca6ca6ca6ca6c96c96c96c96c96c96c86c86c76c76c76c66c66c66c66c56c56c56c56c56c56c56c56c46c46c46c46c46c46c46c36c36c26c26c26c26c16c16c06c06c06c06bf6bf6bf6be6be6be6bd6bd6bd6bc6bc6bb6bb6bb6ba6ba6ba6ba6b96b96b96b86b86b76b76b76b76b76b76b76b66b66b66b66b66b66b66b66b56b56b56b56b56b56b56b46b46b46b46b46b46b36b36b26b26b26b26b26b26b26b16b16b16b06b06af6ae6ae6ae6ad6ad6ad6ad6ad6ad6ad6ad6ad6ad6ad6ad6ad6ad6ac6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6ab6aa6a96a96a86a86a86a76a66a66a66a56a56a56a46a46a36a36a36a36a36a36a36a26a26a26a26a26a26a26a26a16a16a16a16a16a16a16a06a06a06a06a069f69f69f69f69f69f69f69f69f69e69e69e69e69e69e69d69c69c69c69c69c69b69b69b69a69a69a69a69969969869869869869769769669669669569569569569569569469369369369369369369369369369269269269269269269269269269269269169169169069069069069069069068f68f68e68d68d68d68d68d68d68d68d68d68c68c68c68c68c68b68b68b68b68b68b68a68a68a68a68a68a68a68a68a68a68a68a68a68a68a68968868868868768768768768768768768768768768768668668668668668668668568568568568568468468468468468468468468468468368368268268268268268268268168168168068067f67f67f67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67e67d67d67d67d67d67d67d67d67d67d67c67c67b67a67a67a67a67a67967967967967967967967867867867767767767767767767767767767667667567567567567567567567567567467367367367367367267167167167167167167167167167167167167167167167067066f66f66f66f66f66f66f66f66f66f66f66f66f66f66f66e66d66d66d66d66d66c66c66c66c66b66b66b66a66a66966866866866866866866866866866766766666566566466466466466466466466366366366366366366366366366266266266266266166066066066066066066066066066066065f65f65f65f65e65e65e65e65e65d65d65d65d65c65c65c65c65c65c65c65c65c65b65b65a65965965965865865865865865865865865865865865765765765665565565565565565465365365365365365365265265165065064f64f64f64e64d64d64d64d64d64c64c64c64c64c64c64c64c64c64c64b64b64b64b64b64b64b64b64a64a64a64964964964964864864864764764764764764764764764664664664564564564564564564564464464464464464364364364364364364364264264264264264264264264164164164164164164164064064064064063f63f63f63f63f63f63f63e63e63e63e63e63e63d63d63d63d63d63c63c63c63c63b63b63b63a63a63a63963963963863863863863863763763763763763763763763763763663663563563563463463463463463463363263263263263263263263263163163163163163163163063063063063063063063063063063063063063062f62e62e62e62d62d62c62c62c62c62c62c62c62b62b62a62a62a62a62a62a62962962962862862862862862862862862862862862862762762762762662662662662662562562562562462462462462462462362362362362362262162162162162162162162162162162162162162162162062061f61f61f61e61e61e61d61d61d61d61c61c61b61b61b61b61a61a61961961961961961961961961961961861861861761761761761761761661661661561561461461461361361361361361361361361361361361361361361361261261261261261261261161161161061061060f60f60e60e60e60e60e60e60e60e60e60e60e60e60d60c60c60b60a60a60a60a60a60a60a60a60a6096096086086086076076076066066066066056056056046046046046046046036036036036036036036036036026026016006006005ff5ff5fe5fe5fe5fe5fd5fd5fd5fc5fc5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fb5fa5fa5fa5fa5fa5fa5f95f95f95f95f95f95f85f85f85f75f65f65f65f65f65f65f55f55f55f55f55f45f45f45f45f35f35f35f35f35f25f25f25f25f25f25f25f25f25f15f15f15f05f05f05f05f05f05f05ef5ef5ee5ee5ee5ee5ee5ee5ee5ee5ee5ed5ed5ed5ed5ec5ec5ec5ec5ec5eb5eb5eb5ea5ea5ea5ea5e95e95e95e95e95e95e95e95e95e85e85e85e85e85e85e75e75e75e65e65e65e55e55e55e45e45e35e35e35e35e35e35e35e35e35e25e25e25e15e05e05e05e05e05df5df5df5df5df5df5de5de5de5dd5dd5dd5dc5dc5dc5dc5db5db5db5db5db5db5db5db5da5da5da5d95d95d95d85d75d75d75d75d75d75d65d65d65d65d65d55d55d55d45d45d45d45d35d35d35d25d25d25d15d15d05d05d05d05cf5cf5cf5ce5ce5ce5ce5ce5ce5ce5ce5cd5cd5cd5cc5cc5cc5cc5cc5cc5cc5cb5cb5ca5ca5ca5ca5ca5ca5c95c95c95c95c85c85c75c75c75c75c65c65c65c65c65c55c55c55c55c55c55c45c35c35c25c25c25c25c25c25c25c25c25c25c25c25c25c15c15c05c05c05c05c05c05c05bf5bf5bf5be5be5be5be5be5be5be5be5be5be5be5bd5bd5bd5bd5bd5bd5bc5bc5bc5bc5bb5bb5ba5ba5ba5ba5b95b95b95b85b85b85b85b85b75b65b65b65b65b65b55b45b45b45b45b45b45b35b35b35b35b35b35b35b35b25b25b25b25b15b15b15b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05b05af5ae5ae5ad5ad5ad5ad5ac5ac5ac5ab5ab5ab5ab5ab5ab5ab5ab5ab5ab5ab5ab5aa5aa5aa5a95a95a85a75a75a75a65a65a55a55a55a55a55a55a55a55a55a55a55a55a45a35a35a35a35a35a35a35a35a35a35a35a25a25a25a15a05a059f59f59f59f59f59f59f59f59f59f59f59f59f59e59e59d59d59d59d59d59d59d59d59d59d59c59c59c59b59b59b59b59b59a59959959959959959859859859759759759759759759659559559559459459459359359259259259259259259259159159159059059058f58f58f58f58f58e58e58e58e58e58e58e58e58e58e58d58d58c58c58c58c58c58c58c58c58c58c58c58c58b58b58b58a58958958858858858758758758758658658658558558558458458458458458458358358358258258158058058058058058058058058058058058058058058058058057f57f57f57f57f57f57e57e57e57e57e57e57d57c57c57c57c57c57c57c57c57b57a57a57a57a57a57957957957957857857757757757757757757757757757757657657657657657657657657657657657657557557557557557557457457357357357357357357357357357357257257157157157057057057056f56f56f56f56f56f56f56f56f56f56f56f56f56f56e56d56d56d56d56d56d56d56d56d56d56d56c56c56c56c56b56b56b56b56b56b56b56b56a56a56a56956956956856756756756656656656656656656556556456456456456456456456456456456356356256256256156156156156156156156056056056056056055f55f55f55f55f55f55e55e55e55d55d55d55d55d55c55c55c55c55c55c55c55b55b55b55b55b55b55b55b55a55955955955955955955955955955955955855855855855755755655655655555555555555555555455455455455455455355355355355255255255155155155155155155055054f54f54f54e54e54e54e54d54d54c54c54c54c54c54c54c54c54c54c54c54c54c54b54b54b54b54b54b54b54b54a54a54a54a54a54a54a54a54a54a54954954854754754754754754654554554554554554454454454454454454454454454354354354354354354254154154054054054054054054054054054053f53f53f53e53e53d53d53d53d53d53d53c53b53b53b53b53b53a53953953953953953853853853853853853853853853853753753753753753753753753753753753753653653653653653553553553453453453453353353353253253253253253253253253153153153153053053053053052f52e52e52e52e52e52e52e52e52e52e52e52e52e52e52d52d52d52c52c52c52c52c52c52b52a52a52a52952952952952952952952952852852852752652652652552552552452452452452452352352352252252252252252252252252252252252252252252252252152152152152152052052052051f51f51f51f51f51e51e51e51e51e51e51e51e51e51d51d51d51d51d51d51d51c51c51c51b51b51a51a51a51951951951951951951851751751751751751751751751751651651551551551551551551551551551551451451351351351251251251151151151151151151051051051050f50f50e50e50e50e50e50e50e50d50d50d50c50c50c50b50b50a50a50a50a5095095095095095095095095095095095085085085085075075075075075075075075075075075075075075065055055055055055055055055045045045045045045035025025025025025025015015015015015005005005005005005004ff4ff4fe4fd4fd4fc4fc4fc4fc4fc4fc4fc4fc4fc4fc4fb4fb4fa4f94f94f94f94f94f94f94f94f94f94f94f94f94f94f84f84f84f84f74f74f74f74f74f74f74f74f74f74f74f64f64f64f64f64f64f54f54f54f54f54f54f54f44f44f44f34f34f24f14f14f14f14f14f04f04f04f04ef4ef4ef4ef4ef4ee4ed4ed4ed4ed4ed4ed4ec4ec4ec4ec4ec4ec4ec4ec4eb4ea4ea4e94e94e94e94e84e84e84e74e74e74e64e64e54e54e54e54e54e54e54e54e54e54e44e44e44e44e44e44e34e34e34e34e34e34e34e34e34e24e24e24e24e24e24e14e14e04e04e04e04df4df4df4de4de4dd4dd4dd4dd4dc4dc4dc4dc4dc4db4da4da4da4d94d94d94d94d94d94d94d94d94d94d94d84d84d84d84d74d74d64d64d64d54d44d44d44d44d44d44d34d34d34d34d34d24d14d14d14d04d04d04d04d04d04d04d04d04d04d04cf4ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4ce4cd4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cc4cb4cb4cb4ca4ca4ca4ca4ca4ca4ca4ca4ca4c94c94c94c94c84c84c84c84c84c74c64c64c64c54c54c54c54c54c54c54c54c44c44c44c34c34c34c34c34c34c34c24c24c14c14c14c14c14c14c04c04c04c04c04c04bf4be4be4be4bd4bd4bd4bd4bd4bd4bc4bc4bc4bb4bb4ba4ba4ba4ba4ba4ba4b94b94b94b84b84b84b84b74b74b74b74b74b74b64b64b54b54b54b44b44b44b44b44b44b34b24b24b24b24b24b24b24b24b24b14b14b14b04b04af4af4af4ae4ae4ae4ae4ae4ae4ad4ac4ac4ac4ac4ac4ac4ac4ac4ac4ac4ac4ab4ab4ab4ab4aa4aa4aa4aa4aa4a94a84a84a84a84a84a84a84a84a74a74a74a74a74a74a64a64a64a54a54a54a54a54a54a44a34a34a34a24a24a14a14a14a04a04a04a04a04a049f49f49f49f49f49f49f49e49e49e49e49e49e49e49e49e49e49e49e49e49e49e49e49e49e49d49d49c49c49c49c49b49b49b49a49a49a49a49a49a49949949949949949849849849849849849849749749749649649649649649649549549549449449449349349249149149149149149149149149149149149048f48f48e48d48d48d48d48d48c48b48b48b48a48a48a48a48a48948948948848848848748748748748748748748648648648548548548548548548548548548548548448448448348248248148148148148148148148048047f47f47f47f47e47e47e47e47e47e47e47e47e47d47d47d47d47d47c47b47b47a47a47a47a47a47a47a47a47a47a47947947947947947947947947847747747747747747747647647647547547547547547547447447447347347247247247247247247147147147047047047046f46f46f46f46f46f46e46e46d46d46d46c46c46c46c46c46c46c46b46b46a46a46a46946946946946946946946946946846846846746746746746746746646646646646646646646646646646646646546546546546446446446446446346346346246146146146146146146046046046046046046046045f45e45e45d45d45d45c45b45b45b45b45b45b45b45b45b45b45b45b45b45b45a45945945945845845845845845845745745745745745645645645645545545445445445345345345345345345345345345345345345345345345245245245145145145145145145145145145145045044f44e44e44e44e44e44e44d44d44d44d44d44c44b44b44b44a44a44a44a44a44944844844844844844844744744644644644644644644644644644644544544444444444444444444444444444344344344344244244244144144144044043f43f43f43e43e43e43e43e43e43d43d43d43c43c43c43b43b43b43b43a43a43a43943943843843843843743743643643643643543543543443443443443443443443443343343343243243243243243243143043042f42f42f42f42f42f42f42e42e42e42e42e42d42c42c42c42c42c42c42c42c42b42b42b42b42a42a42a42a42a42942942942942942942942942942942842842742642642642642642542542542442442442442342342342342342342242242242242242242242242242242242242242242242242242142142142042042042042042042041f41f41e41e41e41e41e41e41d41c41c41c41b41b41a41a41a41a41a41a41a41a41a41a41a41a41a41a41a41941841841841841841741741741741641641641541541541541541441441441441441441441441441441441441341341341341341341241241241141141141141141141141041040f40e40e40d40d40d40d40d40d40d40c40c40b40b40b40a40a40a40a40a40a40a40a40a40a4094094094084084074064064064064064054044044044044044034034034034034034034034034024024024024024024014014014014004003ff3ff3ff3fe3fe3fe3fe3fe3fe3fe3fd3fd3fd3fd3fd3fd3fd3fd3fd3fd3fd3fd3fc3fc3fc3fb3fb3fb3fa3fa3fa3fa3fa3f93f93f93f93f83f83f73f63f63f63f53f53f53f53f53f53f43f43f43f43f43f33f33f33f23f23f23f23f23f23f23f13f13f13f13f13f13f13f13f13f13f13f03f03f03ef3ee3ee3ee3ee3ee3ee3ee3ee3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ed3ec3ec3ec3ec3ec3ec3eb3ea3ea3ea3ea3ea3ea3e93e93e83e83e83e73e73e73e73e63e63e63e63e63e63e53e53e53e43e43e43e43e43e43e43e43e43e33e33e23e13e13e03e03e03df3df3df3df3df3df3df3de3de3de3de3de3de3dd3dd3dd3dd3dd3dd3dc3dc3dc3db3db3db3da3da3da3da3da3da3da3da3da3da3da3da3d93d93d83d83d83d83d83d83d83d83d83d83d83d83d83d83d83d73d63d63d53d53d53d53d53d53d43d43d43d43d43d43d43d33d33d23d23d23d13d13d13d13d13d13d13d03d03cf3cf3cf3cf3ce3ce3cd3cd3cd3cc3cc3cc3cc3cb3cb3ca3ca3ca3ca3ca3ca3ca3ca3ca3ca3c93c93c93c83c83c73c73c73c73c73c73c73c73c73c63c63c63c63c63c63c63c53c53c43c43c43c43c43c43c33c23c23c23c13c13c13c03c03bf3bf3bf3bf3bf3bf3be3bd3bd3bd3bd3bd3bc3bb3bb3bb3ba3ba3b93b93b93b93b83b83b83b73b73b73b63b63b63b63b63b53b53b53b53b43b43b43b43b43b33b23b23b23b13b13b03b03b03b03b03b03b03b03b03af3ae3ae3ae3ad3ad3ad3ad3ad3ad3ad3ad3ad3ac3ac3ac3ac3ac3ac3ac3ac3ab3ab3ab3aa3aa3aa3aa3aa3aa3aa3aa3aa3a93a93a93a93a93a93a93a93a93a93a93a93a83a83a83a83a83a83a83a83a83a73a63a63a63a63a63a63a63a63a53a43a43a43a43a43a33a33a33a33a33a33a23a13a13a13a13a13a03a03a03a03a03a03a039f39f39f39f39f39f39f39f39f39f39f39f39f39f39f39e39e39e39d39d39c39c39c39b39b39b39b39a39a39a39a39a39939939939839739739639639639639639639639539539539439439439439439339339339339339339339339339239239239239139139139139139139139139139139139038f38f38f38e38e38e38e38e38e38d38d38d38c38c38c38c38c38c38c38c38c38c38c38c38b38b38b38b38b38a38a38a38a38a38a38938938938938938938938838838738738738738738738638638638638538538538438438438438438438338338238238238138138138138038038037f37f37f37e37e37d37d37d37c37b37b37b37b37b37a37937937937937937937937937937937937937937937937837837837737737637637637637537537537537537537537537437437437437437437337237237237137137137037037037037037037037036f36f36f36f36e36e36d36c36c36b36b36b36b36b36b36b36b36b36b36a36a36a36a36a36936836836836836836736636636636636636636636636536436436436436436436436436436436436436336336236236236236236236236136136136136136036036035f35e35e35e35e35e35d35c35c35c35c35c35b35b35b35a35a35a35a35a35a35935835835835735735735735735735735735635635635635635635635635635535535535535535535435435435435335335335335335335335335335235235135135135034f34f34f34e34e34e34e34e34d34c34c34b34b34b34b34b34b34b34b34b34a34a34a34a34934934934934934934934934934934934934934934934834834834834834734734734734634634534534534534534534534534534434334334334334334334334334334334334234234234134134134134134134134134134134134134034034034033f33f33f33f33f33e33e33e33d33d33d33c33c33c33b33a33a33a33933933933933933833833833733733733733633633633533533533433433433333333333333333233133133133133133133033033033033032f32f32f32e32d32d32d32c32c32c32b32b32b32b32b32a32a32a32a32a32a32a32a32a32932932932932832832732732732632632632632532532432332332332332332332332332332332332332232232232232232132132132132132132032032032031f31f31f31f31f31e31d31d31d31d31d31c31c31c31c31b31b31b31b31b31b31a31a31a31a31a31931831831831831831731731731631631631531531531531531531531431431431331331231231231131131131131031031031031031031031031030f30f30e30e30e30e30e30e30e30e30e30e30d30d30d30c30c30c30c30c30c30c30c30c30c30c30c30c30c30b30b30b30b30b30b30b30a30a30a30a30a30a3093093083083083083083083083083083083073073073063063063063063063063063053043043043043043033023023023013013003003002ff2fe2fe2fe2fd2fd2fc2fc2fc2fc2fc2fc2fb2fb2fb2fa2fa2fa2fa2f92f92f92f82f82f82f72f72f72f72f72f62f62f62f62f52f52f42f42f42f42f42f42f42f42f42f42f42f42f42f42f42f32f32f32f22f12f12f02f02f02f02f02f02f02f02f02f02ef2ef2ef2ee2ee2ee2ee2ee2ed2ed2ed2ed2ec2ec2eb2eb2eb2ea2ea2ea2ea2ea2ea2ea2e92e92e92e92e92e82e72e72e62e52e52e42e42e42e32e22e22e22e22e22e22e22e22e12e12e12e12e12e12e12e12e12e12e12e12e12e12e12e12e02e02e02e02e02df2df2df2df2de2de2dd2dd2dd2dc2dc2dc2db2db2db2db2db2db2db2db2db2db2db2db2db2da2da2d92d92d92d82d72d72d72d72d72d72d62d62d52d42d42d42d42d42d42d42d42d42d32d32d22d12d12d12d02d02d02d02d02d02d02d02d02d02d02cf2cf2cf2ce2cd2cd2cc2cc2cc2cb2cb2cb2cb2cb2cb2ca2c92c92c82c82c82c72c72c72c72c62c62c62c52c52c52c42c42c42c32c32c32c32c32c32c32c32c32c32c32c32c32c32c32c22c22c12c12c12c12c12c12c12c02c02c02c02c02bf2bf2bf2bf2bf2bf2bf2be2be2be2bd2bd2bd2bc2bc2bc2bc2bc2bc2bc2bc2bb2ba2ba2ba2b92b92b92b92b92b92b82b82b82b82b82b82b82b82b82b82b82b82b72b72b62b52b52b42b42b42b42b42b42b42b42b42b32b32b32b32b32b32b22b22b22b22b12b12b12b12b12b02b02b02b02af2af2ae2ae2ae2ae2ae2ae2ae2ad2ad2ad2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2ac2ab2ab2ab2aa2aa2aa2a92a92a92a82a72a72a72a72a72a72a62a62a62a52a52a42a42a42a42a42a42a42a42a42a32a32a32a32a22a22a22a22a22a22a12a12a12a12a12a12a12a12a029f29f29f29f29f29e29d29d29d29c29c29b29b29b29a29a29a29929929929929929929929829829729629629629629629529529529429429429429329329329229229129029029029029029028f28f28f28f28f28e28e28e28d28d28d28d28d28d28d28c28c28c28c28c28c28b28b28b28a28a28a28a28a28928928928928928928928928928928928928928928928828828828828828828828728728628628628628628628528428428428328328228128128028028028028028028028028028028028027f27f27f27f27e27e27e27e27e27e27e27e27e27d27d27c27c27c27b27a27a27a27a27a27a27a27a27a27927927927927927927827827827827827827727727727627627627627627527527527427427427327227227227127127026f26f26f26f26f26f26f26f26e26e26e26e26e26e26e26e26e26d26d26d26c26c26c26b26b26b26b26a26a26a26a26a26a26a26a26926926926826826826826826826726626626626626626626626626626626626626526526426326326226226226126126126126126126126026026026026025f25e25e25e25e25e25e25e25e25e25d25d25d25c25c25c25b25b25a25a25a25925925925925925925925925925825725725725725725725625625625625625625525525525425425425425425425425425425325325325325325225225225125125125125025025025025024f24e24e24e24e24e24d24d24d24d24d24d24d24d24d24d24d24d24d24d24d24c24c24c24c24b24b24b24a24a24a24a24a24924824824824824824724624624624524524524524524424324324324324324224124124124124124023f23f23f23e23e23e23e23e23d23d23d23d23d23d23d23d23d23d23d23d23c23c23c23c23c23c23c23c23c23b23a23a23923923923923923923923823823823723723623523523523523523523523523423423423423423423323323323223123123123123123123023023022f22f22f22f22f22f22f22f22e22e22e22d22c22c22c22c22c22c22c22c22c22c22c22b22b22b22a22922922922822822822722722622522522522522522522422422422422422422422422422422422322322322322322322322322322322222222122122122122122122021f21f21f21e21e21d21c21c21c21b21b21a21a21a21a21a21a21a21a21a21921921921921821821721721721721721721721621621621621621521421421321321321321321321321221221221221221121021021021021021021021021020f20f20f20e20e20d20d20d20d20d20d20d20c20c20c20c20c20b20a20a20a2092092092092092092092092092092092082082082072072072062062062062052052052052052042042042042032032022022022012012012012012012012002001ff1fe1fe1fe1fe1fe1fe1fd1fd1fd1fd1fd1fd1fd1fd1fc1fc1fc1fb1fb1fb1fa1fa1fa1fa1f91f91f91f81f81f71f71f71f61f61f61f61f61f61f61f51f51f51f51f51f41f31f31f31f31f31f21f21f21f21f21f21f11f01f01f01f01f01ef1ef1ef1ee1ed1ed1ed1ec1ec1eb1ea1ea1ea1ea1ea1e91e91e91e81e81e81e81e81e81e71e71e71e71e61e61e61e61e61e61e61e61e61e61e61e51e41e41e31e21e21e11e11e11e11e01e01e01e01e01e01e01e01df1df1df1df1df1df1df1df1df1df1de1de1de1dd1dd1dd1dd1dd1dd1dd1dd1dc1db1db1db1db1db1db1db1db1da1d91d91d91d91d91d81d71d71d71d71d71d71d61d61d51d51d51d51d51d51d41d31d31d31d21d21d11d11d11d01d01d01cf1cf1cf1ce1cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1cd1cc1cc1cc1cc1cc1cc1cb1ca1ca1c91c81c81c81c81c81c81c81c81c81c81c81c71c71c71c71c61c61c51c51c51c51c41c41c41c31c31c31c31c31c31c21c21c11c11c11c01c01c01c01c01c01bf1be1be1bd1bd1bd1bd1bd1bd1bd1bd1bd1bd1bd1bd1bd1bc1bc1bc1bc1bc1bc1bc1bc1bb1ba1ba1ba1ba1ba1b91b91b91b91b91b91b91b91b91b91b81b81b81b71b71b61b61b61b61b61b61b51b51b51b41b41b41b41b41b41b31b31b31b31b21b21b11b11b11b11b11b11b11b01b01af1af1af1af1ae1ae1ae1ae1ae1ad1ac1ac1ac1ac1ac1ac1ac1ac1ac1ac1ac1ac1ac1ac1ab1aa1aa1aa1a91a91a91a81a81a71a71a71a71a71a71a71a61a61a61a61a61a61a51a51a51a51a51a41a41a41a41a31a31a31a21a21a21a11a11a11a11a11a01a01a01a019f19f19f19f19f19f19f19f19f19e19e19d19d19d19c19c19c19c19b19b19b19a19a19919919919919919919919819819819819819819819819719619619519519519419319319319319319319219219219219219119119119119119119119019018f18f18f18f18e18e18e18e18e18d18c18c18c18c18c18b18b18b18a18918918818818818818718718718618618518418418318318318218218218118118118118018017f17e17e17e17e17e17d17d17d17d17d17d17d17c17c17c17c17c17c17b17b17a17a17a17a17917917917917917917917917817717717717717717717617617617617617617617617617617617517517517417317317317217217117117117117017017017017016f16f16f16f16f16f16f16f16f16e16e16e16e16e16e16e16e16e16e16e16e16e16d16d16c16c16c16b16b16b16b16a16a16a16a16a16a16916916916816816716716716716716716716616616616516516516416416416416416416316316316216216116116116015f15f15e15e15e15d15d15d15d15d15d15d15c15c15c15b15b15a15a15a15915815815815715715715715715715715715715715715615515515515515515515415415315315315215215215115115115115015014f14e14e14e14e14e14e14e14e14d14d14d14d14c14c14b14a14a14a14a14a14a14a14a14914914914914814814814714714614614614614614614614614614614614614514514514514514514514514514414414414414314314314314314214114114014014013f13e13e13e13e13e13e13e13e13d13c13c13c13c13c13c13b13b13b13b13b13a13913913813713713713713713713613613613513513513513513413413413413413413413313313313313313213113113113113113013013012f12f12f12f12e12e12d12c12c12b12b12b12a12a12a12a12912912912812812812812812812812812812812812712612612612612612612612612512412412412412412412412412412312312312212212212112112112112112112012012012012011f11e11e11d11c11c11b11b11b11a11a11a11a11a11a11a11911911911911911911911911811811811811711711711711711711611611611611611511511511511511511411311311211211211111111111111111111111111111011011010f10f10f10e10e10e10d10d10d10d10c10c10c10c10c10b10a10a10a10a10a10a1091091091091091081071071061061061061061061061061061061061061051041041031031031021021021021021021021021021021011011011011011001001000ff0fe0fe0fe0fd0fd0fc0fb0fb0fb0fa0fa0f90f90f90f90f90f90f90f80f80f70f70f70f70f60f60f50f50f50f50f40f40f40f30f30f20f20f20f10f10f10f10f10f10f00f00f00f00ef0ef0ef0ef0ef0ef0ee0ee0ee0ee0ee0ee0ed0ed0ed0ec0ec0eb0ea0ea0e90e80e80e80e80e80e70e70e70e70e70e70e60e60e60e50e40e40e30e30e30e30e20e20e20e10e10e00df0df0de0de0de0de0de0de0de0dd0dd0dd0dd0dd0dc0dc0dc0dc0dc0dc0dc0dc0dc0db0db0db0db0da0da0da0d90d90d90d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d80d70d70d70d60d50d50d50d50d50d50d40d40d30d20d20d10d10d10d00cf0cf0cf0ce0ce0cd0cc0cc0cc0cc0cc0cc0cc0cc0cc0cb0cb0cb0cb0cb0ca0ca0ca0ca0ca0ca0c90c90c90c80c70c70c70c60c60c60c50c50c40c40c40c40c40c40c30c30c30c30c20c20c20c10c10c10c00c00c00c00c00bf0bf0bf0bf0be0be0be0be0be0bd0bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0bb0bb0bb0ba0ba0ba0b90b90b90b90b80b80b80b70b70b70b60b60b50b40b40b30b30b30b30b30b30b30b30b30b20b20b20b10b00b00b00b00b00af0ae0ae0ae0ae0ae0ad0ad0ad0ac0ab0ab0ab0ab0ab0aa0a90a90a90a80a80a70a70a70a70a70a70a60a60a60a50a50a50a50a40a40a40a30a30a30a20a20a10a10a10a10a10a10a10a00a00a009f09f09f09e09e09d09d09d09d09c09c09c09c09c09b09b09b09b09a09a09909909909909909909909909909909809809709609609509509509509509509509409409309209209109109109109109109109009009009009008f08e08e08d08c08c08c08c08c08b08a08a08a08a08a08a08908908908908908808808808808808808808708708608608608608508508408408408308308308308208208108108108008008007f07f07f07f07e07e07e07e07e07d07d07d07d07c07c07c07c07c07b07b07b07b07a07a07a07907907807807807807807807707607607607507507507407407307207207207207207107107107107107107006f06f06e06e06e06d06d06d06c06b06b06b06a06a06a06906906906906906806806806706606606606506506506406406406406406306306306206206206206206206206206206106006006006006006005f05f05f05e05e05d05d05d05d05c05c05b05b05b05b05a05a05a05a05a05a05905905805705705605605605605505505505405405305305305205105105105105105004f04f04f04f04f04e04e04e04e04d04d04c04c04c04c04b04b04b04a04a04904904904804804804704704704704604604604504504404304304304304304204204204104104104104104104104004003f03e03e03d03d03d03d03d03d03d03c03c03c03c03c03b03a03a03903903903803703703703603603603503503503403403403403403303203203203103103002f02f02e02e02e02e02e02e02d02d02d02d02d02d02c02b02b02a02902902902902902802702702702602602602502502402402402302302302202102102102102102001f01f01f01e01e01d01d01d01d01d01d01d01c01c01b01a01a01901801801701701701701601601601501501401401401301201201101101101000f00f00f00e00e00e00d00d00c00b00b00a00a00a009008008008007007006005005004003003002001000
def pMask : Nat := 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
def chiTab : Nat := 0xffffffffffffeffffffffffffffffffffffffffffffffffffffe0000000000001000000000000000000000000000000000000001
def em (i : Nat) : Nat :=
  if Nat.beq i 0 then 0x406080032412822d00d96cb65064140344164301801a09b00a0910c80516520094100536c960105b4d30582cb6810186884c24d16c224a09a04369204b05848124a24868829161a6c928340049805225b0024520580036806d24490926cb0492420c944b44a0116124800196d145024040864b01225321044a2984014486926402012880090c00006c04c160920a48848a49908809840a2da65229044144a4110994400920d10500800884d94820820932c36180102936426582412410030d22982404d22496d84d22d30da2c00532d96d04420980d841b25169a08841240045a60b6112124132400180402d86c841a2522524cb0ca4c209244a68821b25124840a2c961844828869b0014506524910d165240a6004c10524130100834c82892120532492912026482c24820c80c82422c004324201044128820a0502d94080da0ca08008349149b6102836820026c26c80c941348064309069244905a20020049061a6492030c20da69848228845b2136116004c16412424506526c34c805861068905a29b25a0c12c100b6110106124d90c841b08821925805801300b6d109064a40961305944964000200b4532d02c80d30902d20db65060b0d008a2120c14104c348268204309344105109901a6836db0590980502c10584902010d00436102812c221b28940128941365009a45049040340200825a04320901361808a48349205021824821b2512d80c848b0404d001328964a25901a2000516814c848804900201364905a6122094d020869b6992410016980820cb6c924204825300204b4504094db0810824992c32c06c961940200349a00869068269a2c360b2912c10080ca05a2d14002020820904c20984da2c964a24b60a08b08b0d949128901a0c34534c26836912c24580122424010d201144901008a0514c20584ca20021024a0112c96436800c16ca2db4c02986d808b21920064209009300204920101b61961208a68044921108b45949368a4c14d26010080500920416db20321220048804161b2c320905a4034114116882402104922d120969248069b4006492894524d32090d00d94416104416022020822126122db6422000536426884d20d024041a25924360b05b0086080c040a61a49361808861b68a4830184084836c32094816590804c86d801049b41945800064205205861348b40224900320828345924021a6012090030194810082ca69341b0414500410c945809b2884d00412ca6812da45904a2c14c32d048a4d308245068848a0c801261828820140104061068a68245b01140b65b2884d224248200129009b61024809140a2812c96ca6002c14804822d104040941b41b09a49a20104364308b0416492884882c904b2980020d105205905240045101001a65b2026db40300041a4cb0022ca4114c36c128201921824200a25244a4802516d00d020201829960a25121129948a0902482004c04990c86914514024420ca28124204928168801248205960300121840a00a44108020001 else
  if Nat.beq i 1 then 0x406080032402020c00996c325064140340164301801a08b0080910c80514420094100526494010194d305824b4810186800c24514c220809204261204b01848124a2484882916122c820340049805225a0024420180032806524490906c30482420c94094420106124800196d105024040860901225221044a2984010486124402012800080400006804c120820a48848849108801840a29865229044144a4110910400120c10100800884594820800932c26180002916422582410410010d22982404c22096d00d22530ca2800532d86504420980d001a25148a08841200045a40b6112120122400080002d02c841a0422104c30ca44208240868021a2510484082c121844808869900105065248109165200a6004c10104130100034c82892120522490812006402c24020c80882422c004304201044128820a0402994000da04a08008149109a6100836800022c26480c94114802420104824090522002004806186412020420ca69848228845b0036116000c06410424106522c244804861068105a21b04a0812c100a6110006104d10c841b08821925005801300b69109024a40940301944124000200b4112d02c80530802900d325060b0c00882120c04104c348068204201344101109101a6034cb0190900502410484902010d00434002812c221a20940128941325001a44049040300200804a00120101261808a4814920502180482192512d804848b0004d001220944a2190122000514814884800480020036090522122094c02086932982410016980820ca64904200825300204b4404094d30800024892812c02c86194020014920086104826982c320a2110c10080c205a2514002000820904420884982c124a24b40a0890830d84110890180c30524424836912c20580120424010d20104490000880510c20584ca20021024a0110c96016800c064a0cb4802902d800b00920064209001300200920101a61940208868004821108b41949328a4414c26010000500120416992032122004880016132c220904a4014110106080402104922d02094824806930006490894104d32080500c940161004060200208021221225b4422000532426084c209024001a2590436090530086080c04086120926180886196820820184084816c32084014490804c02d801048b41945000064204201861308a4020490012002824590402186012080030094810002ca61340b0014500400494480992800d00410ca6812d205804a0c14812d008a45308241068008a04800261828020040104061068228245b00140965328845204248000129001b40020809100a2010c96886002c040048229104000841b40b0984922000434430890412482084882890432980020c101005105240044101001225a2024cb40100001a44b0022884110c264108201921024200a0424084802506500c020001029860a04121129108a0100482004c009804848141140204204a08120004128060800248005120200100840800204000000001 else
  if Nat.beq i 2 then 0x406080032400020400992c32506014034016420180120890080810c80504420014100126494010184d30502494810084800424510c220809204241204a0180812482084880916122c820340049804205a0024420100012806424490106c304024008940944201061208001969104004040860901225021044a0984000482124402012800080400002804c120820a48840849108001840a2884522104410424110910400120400100800884194820800122c22100002916420582400410010d02982404c22086d00d225108a28005325865004209809000a05140a08801200041a40b4112120122400080002c00c841a0422104c108a4420824086802122510084080c12184480806990010404524000912520086004c10104120100034c82892020522480812006402824020c80082422c004100200044120820a0402994000ca04a0000810910986100834800022c22400c941148004201048200105020020048061864120204008a68848220845b0036116000c04410424102522c040804841060005a2130480812c100a6100002104d108840b08821825005001100b68109024a40900301940124000200a4112d02c80130800900522502030c00882020c04104c308068000200344101009101260148b0090900502410404902010c00434002812c221820940108941225001244049040300200804a00120101260808a40049205021800820905125804808300049000200944a2190122000114814884000480020016090420122084c02006912982410016180820c264900200805300204b0404094930800024082812c02c86194020014120082104806982c300a2100c10000c001a2414002000820904400884880c124a24b0020890830c84110080180c30504024834912420580120404010c20104480000800510820484ca20021024201108960148004064a0c34802902c800b00820024209001300200920001a21140008868004821008b01149128a4414c26000000500100016890032122000800016132c200904a4010110106080400104122d02014804806830006480890104d12080400c940061004060000208001221225b0422000132424084420902400182190434090520082000c04086020926180882116800820084084006c32004014090804c025801008341941000044204201821308840204900120028205104021860100800200908100028a60340b0004500400494080890800500410c268129204804a0404812d008841308241060008a04000061828000040004021068028244b00140865328045000248000121001b00020809100a0010486882002c040048209104000801340909848200004244308104120820848820804329000008100005105240004101001224a00244a40100001840b0020884100c224108001920004200a0420004802106400c020001029060800120109100a01004020048008804840041100204000a08100004028020000048004100200000800000000000000001 else
  if Nat.beq i 3 then 0x402080022400020400892c32106014034012420180100890000810c80104420014100126484010184d30402494810084800420510c220809204240204a0180012480080880906102c820340049800205a0024420100002806424410006c30002400894090420106100800116810400004086090122502104480984000482124002012800080400002804c120020a48840841108001800a2884502104410424110910400120400100800884194820800122822100000912420582400410010c02982004422084d00d225008828005324865000201809000a05140a08801200040a40b4112120120400080002c00c841204221048100a4420820086802102510004080c12184480804990010404504000912420086004410104120100024c82892020422480812006400820020c80082422c004100200044120800a0402984000ca0420000810910186100830800022c02400c140148000201048200105020020048061064120200000a68848220845a0016116000c04410024102520c000804841060005220304808124100a4100002104d108840308821821005001100b28109024840900300940120000200a4112d02c80110800900422502030400880020c04104c108068000200340101009101220148a0090900502410404902010c00430002802c021820140108941225001244009040200000804200120101260808a4000920502180082010412580080030004900020084482190122000114814084000480020006090420122084c02006112980410016180800c264100200801300204b0400094920800024002812c02886194020010120082104806902c300a2100410000c001a2404002000820804400884080c104a24b0020890830c04010080180430504020834902400580120404010820104480000800500800484c22002102020110894010800406480c34802802c800b00820004209001200000920000a21140000868004821008a0114912824414c260000005001000168800121220008000161324200904a0010100106080400004122902014804802830006480890104c120800004940041004060000008001220225b0022000130420084420902400102090434090520080000c04086000926100882116800020084080006c22004014010804c021801008341901000044004201020308840204900100028205004021860100800200900100008a20340a0004500400494080890000500410c268029004804204048129000841308201060008804000060828000040004001028028244900140064328041000248000121001a00020809100a0010086082000c000048209104000000340909840200004204308004120820048820800321000008100005005040004100001220a00244a4010000184090020804000c220100001900004200a04000048020064008020001009020800020109100200004020040008804800041000004000208100000020020000008004000000000000000000000000001 else
  if Nat.beq i 4 then 0x402080022400020400892c12106014030010420180100890000810c00104400004100122484010184530002494810004800400500c220809204240204a0180012480000880906102c820300049800205a0024420000002806404400006c300004008940900201060008001168104000040820901225021040809840004021240020028000804000028044120020a48840041108001800a2880500104410424110910400120400100800884190820800122022100000812420582400400010c02980004422084900d224008028005124865000201809000a05140a08800200040a4094102120120400080002400884120422104810084420820082800102510004080c12084400804990000404500000912420086004410004120100004c82892020420480812006000820020c00082402c004100200044120800a0002984000c20420000800910182100830800022802400c140148000001048200105000020040061064120200000a68848220845a0014116000404010024002520c000804841060005200304800120100a4000002104d108840308821801005001100b28108024040900100840120000200a4112502880110800900422502020400880020c041044108068000200340101009001220108a0090900502010404802010c00410002802c021800140100941225000244009040000000804200100101260808a4000820502180082000412580080030004100020084482110122000104814080000480020006090420022004c02006102980410014180800426010020080130020490400094920800024002012802886094020010100082104802900c300a2100010000c001224040020008208004008840804100a24b0020810830c04000080180430504020034902400480120404010820104480000800500000084c22002102020110884010800404480c34002802c800b00020004009001200000900000a2114000086800402100880104912820414c260000001001000168000121020008000121304200904a0010100006000400004122902010804802830006080890004c120800004840041004040000000001220224b0022000110420084420900400102090034090420000000c04086000922100882116000020084080006c22004004010800c001801000341901000044004201020208840204900100020201004020860100800000800100008a00340a0004100400494000890000500410c228009004804200048128000041308001060008804000060820000040004001028028044800140024308041000248000120001200020809000a00100840820004000048208104000000140809840200004204300000120820048020800121000008100005005040000100000220200244840000001800900208040008220100001100004000a04000008000064000020001008020000020109000200004000040000800800040000004000008000000020000000000000000000000000000000000000001 else
  if Nat.beq i 5 then 0x402080022000000400892c12102014030000420180100890000810c00104000004100122404010184530002494010004800400400c220809204040204a0100012480000880906102c820300048800205a0024400000002806400400006c200004008940900200060008001168104000040020901225021040801840004001240020028000804000028044120020a48840041100001800a0880400104410024110910400120400100800884190020800120022000000812020582400400010c02980004422084100d224008028005124861000001809000205100a08800200040a4094100120020400080002400884120422100810084420820082800100510004080c12084400804990000400500000902420086004410004020100004882892020420400812006000820020400082400c004100200040120800a0002904000c20420000800110182100830800022802000c140148000001008200105000020040061044120200000a68848020845a0014112000404000024002520c000804841060001200104800120100a0000002104d100840308801800005001100b28108024040100100840120000200a4112500880010800900022502020400800020c04104400806000020034010000900122010880090900502010404802000c00410002800c020800140100941025000244009000000000804200100101240808a4000820102180082000412580080030004100020084480110022000104814080000480020002090420022004402006100980410014180800406010020000130020490400094120800024002012802886094000010100002100802900c200a2100010000c000224040020008008004008040804100a24a0020010830c04000080180430104000034902400480120404000820104480000800400000084822002102020110880010800404480434002800c800b00020000009001200000100000a2114000086000402100880004912820014c060000001001000168000021020008000101304200904a0010100006000400000122902000804002830004080890004c120800004840041004000000000001220224b0020000010420084020900400102010030090420000000404086000922000882116000000084080006c220040040008004001801000340901000040004001020208040204900100020201004020840100800000800100008a0034020000100400484000090000500410c228009000804000048128000001308001060000804000040820000040000001028028044000100024308041000248000100000200020809000800100840020004000048208104000000140808840200000204100000120020008020800021000008100005004040000100000020200244040000001800800200040008200100001100000000804000008000024000020001000020000000108000200000000040000800000000000004000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 6 then 0x402080022000000000892c12002014030000420180100890000810c00104000004100122004010184430000494010004000400400c220809204040204a0100012080000880806100c820300040800205a00244000000028064004000068200004008940900200060000001068104000000020101225021040801840004000240000028000804000028044120020a48040041100001800a0880400004410024110910400120400100800884110020800100022000000812020580400400010402980004422080100d224008028005120861000000809000205100a00800200040a4090100120020400080002000884120422100810084420020082800100510004000c12084400804990000400400000902420086004400004020100004802892020400400812006000820020400082400400400020004012080020002904000c20020000800010180100830800022802000c140108000001008200105000020040060044100200000a60848020845a0010112000404000004002120c000804841040001200104800020100a0000002104d100840108801800005000100b0810802404010000084012000020024112500880010800900022402020400800020404104400806000020034010000900122010880090800500010404802000c00410002800c020000140100941021000244008000000000804200100001240808a0000820102180082000012580080030004100020084480100022000100814000000480000002090420022004400006100980410004180800402010020000130000490000094120800024002012802086084000010100002100802900c000a2100010000c000204040020000008004008040804100224a0020010830804000080080430104000034102400480120400000820104480000800000000084822000102020110080000800404480434002800c800900020000009000200000100000a21140000860004021008000049128000148060000000001000168000021020008000101304200104a0010100006000400000022900000804002030004080890000c120000004840041000000000000001200224b0020000000420084020900400102010010090020000000404084000922000082106000000080080006c220040040008004001800000340901000040004001020208000204100100020001000020840100800000800100000a0024020000100400404000090000500010c228008000804000048120000001308001020000004000040820000040000000028008044000100024208041000208000100000200020809000800100840000004000040208004000000100808040200000004100000120020008000800021000008000005004000000100000020000240040000000800800200040000200000001100000000004000008000020000020000000000000000100000200000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 7 then 0x400080022000000000882c12002014030000420180000890000810800104000004100120004010184430000484010004000400400c220808204040204a0100012080000880804100c820300040800205a00044000000028064004000068200000008940900200060000001028104000000020101025021040801040004000240000028000804000028044100020a08040041100001800808804000044100240109104001200001000008841100208001000220000008020205804004000104029800044220801009224000028005120841000000809000205000a00800200040a4010100020020400080002000084120422100810080420020082800100510004000c12004400804990000400000000102420086004400000020100004802892000400400812006000820020400082000400400020004010080020002904000c200200008000101801008308000228020008140100000001008200105000020040060044100000000a60848020844a0010112000004000004002120c000804801040001200004800020100a0000002104c100840108801800005000100b0810802400010000084002000000024112500800010800900022402020400000020404104400802000020034000000900122010880010800400010404802000c00410002800c000000100100941021000244008000000000004200100001240808a0000020102180080000012580080030004100000084480100022000000814000000080000002090420020004400006100980400004180800402010020000030000490000094120000024002010802082084000010100002100802900c00022100010000c000200040020000008004008040804100224a0020010810804000080000430004000034102000480120400000820104480000800000000084802000102020110080000800404480034002000c80090000000000900020000000000082114000086000402000800004912800014006000000000100012800002102000800010130420010420010000006000400000022100000804000030000080890000c020000004840041000000000000001200220b0020000000420084020900400102010000090000000000404004000822000082106000000080080006c200040000008004001800000140901000040004000020208000200100100020001000000840100800000800000000800240200001004004040000900001000104228008000804000008120000001208001020000004000040820000040000000028000044000100004208001000208000000000000020809000000100840000004000040200004000000100808000200000004000000120020008000000020000008000001004000000100000000000200040000000800800000040000200000000100000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 8 then 0x80002000000000882c12002010030000420180000890000010800104000004100120004010184430000084010004000400400c220008204000204a0100012080000880004100c820300040800204a00044000000028064004000068200000008140900200060000001028004000000020101025021040801040004000240000028000804000028044100020208040001100001800808804000044100240109104001200000000008841100208001000020000008020205004004000104029800044220801001224000028005100841000000809000205000a00800000040a4010100020020400080002000084120422100010080420020080800100410004000c12004000804990000400000000102420082004400000020100004802092000400400810006000820020400082000000400000004010080020002904000c200200008000001801000308000228020008140100000001008200101000020040060044100000000a60808020844a0010102000004000004002120c00080480004000120000480002010080000002104c100040108801800005000100a0810802400010000084000000000024112500800010800900002402020400000020404100400802000020024000000100122010880010800400010404802000c00010002800c000000100100141021000244008000000000004200100001240808a0000020002180080000012180080010004100000084400100022000000814000000080000002090420020004400006000980400004180800402010020000030000410000090120000024002000802082084000010100000100802800c00022100010000c000000040020000008004008000804100224a0020010810004000080000430004000034102000480120000000800104480000800000000080802000102020100080000000404480034000000c80090000000000900020000000000082114000006000402000800004912800014006000000000100010800002002000800010130020010400010000006000400000022100000804000020000080090000c02000000484004000000000000000120022090020000000420004020900400102010000080000000000404004000820000082006000000080080006c200040000008004001000000100901000040004000020200000200100100000001000000840100800000800000000800240200001004004000000900001000004228000000804000008100000000208001020000000000040820000040000000028000004000100004208001000200000000000000000809000000100840000000000040000004000000100008000200000004000000020020000000000020000008000000004000000100000000000000040000000800000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 9 then 0x80002000000000880c12002010030000420180000890000010800100000004100120004010184410000084010004000400400c220008204000204a0100012080000880004100c820300000800204200044000000028064004000068200000008140900200040000001028004000000020001025021040801000004000240000028000804000028040100020208040000100001800808804000044100240109004001200000000008841100208001000020000008020201004004000104028800044200801001224000020005100841000000809000205000a00000000040a4010100020020000080002000084020422100010080420020080000100400004000c12004000804990000400000000102400082004000000020100004802092000400400810006000020020400082000000400000004010000020002904000c000200008000001801000308000228000008140100000001008200001000020040060004100000000a6080802084480010102000004000004002020c00080480004000120000480002000080000002104c10004010800180000500010080810802000010000084000000000024112500800010800100002402020400000020400100400802000020024000000100122010880010800400010404800000c000100028004000000000100141021000204008000000000004200100001240808a0000020002180080000010180080010004100000084400100022000000810000000000000002090420000004400006000980400004080800400010020000030000410000080120000024002000802082004000010100000100802800800022100010000c000000040020000008004000000804000224a0020010810004000000000430004000014102000080120000000800004480000800000000080802000102020100080000000400480034000000c80090000000000900020000000000082014000004000402000800004112800004006000000000100010800002002000800010110020010000010000006000400000020100000804000020000080080000c02000000480004000000000000000120002090020000000420004020800400100010000080000000000404004000820000082002000000000080006c200040000008000001000000100900000040004000020200000200100100000001000000840100800000000000000800240000001000004000000900000000004208000000804000000100000000208001020000000000040020000040000000028000000000100004208000000200000000000000000801000000000840000000000000000004000000100008000000000000000000020020000000000000000008000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 10 then 0x80002000000000800c12002010030000400180000880000010800100000000100120004010184410000084010004000400000c220008204000204a0100012000000880004100c820100000800204200044000000028024004000048200000008140900200040000001028004000000020000025021040001000004000240000028000804000028040100020208000000100001800808804000044100240109000001200000000008840100208001000020000008020201004004000004028800044200801001224000000005100841000000801000205000a00000000040a4010000020020000080002000084020402100010080420020080000100400004000c10004000804990000400000000102000082004000000020000004802012000400400810006000020020400082000000400000000010000020002904000c000200000000001801000308000228000008140100000001008200001000020040060004000000000a6080802080480010100000004000004002020400080480004000120000480002000080000002104c10004010800180000500000080810802000010000084000000000024112500800010000100002002020400000020400000400802000020024000000100102010880000800400010404800000c000100008004000000000100141021000200008000000000004200100001240008a0000020002180080000010180080010004100000080400100020000000810000000000000002090020000004400006000880400004000800400010020000010000410000080120000024002000802082004000010100000100802000800022100010000c00000004002000000800400000080400022480020010800004000000000430000000014100000080120000000800004480000800000000080802000002020100000000000400480034000000c800800000000009000200000000000800140000040004020000000041128000040060000000000000108000020020008000101100000100000000000060004000000201000008040000200000800800004020000000800040000000000000001200020100200000004200040008004001000100000800000000004040040008200000820020000000000800068200040000008000000000000100100000040004000020000000200000100000001000000800100800000000000000800240000001000000000000900000000004208000000004000000100000000008001020000000000040020000000000000008000000000100004200000000200000000000000000800000000000040000000000000000004000000000008000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 11 then 0x80002000000000800812002010010000400180000880000010800100000000100120004010184400000084010004000400000c220008204000204a00000120000008800041008820100000800204200044000000028024004000008200000008140900200040000001020004000000020000025001040001000004000240000028000800000028040100020208000000100001000808804000044100240109000001200000000000840100208001000020000008020200004004000004028800040200801001024000000005100841000000801000205000a00000000040a4000000020020000080002000084020400100010080420020080000100400004000c10004000804990000400000000102000082000000000020000004802002000400400010006000020020400080000000400000000010000020002904000c000200000000001801000308000228000008100100000001008200001000020040060004000000000a6080800080480010000000004000004002020000080480004000120000480002000000000002100c100040108001800005000000808100020000100000840000000000241124008000100001000020020204000000004000004008020000200240000001001020108800008004000004048000004000100008004000000000100141020000200008000000000000200100001040008a0000020002180000000010180080010004100000080400100020000000810000000000000000090020000004400006000880400004000800400010020000010000410000000120000020002000802082004000000100000100002000800022100010000c000000040020000008004000000800000224800000108000040000000004300000000101000000801200000008000044800000000000000808020000000201000000000004004800340000008800800000000009000200000000000000140000000004020000000041128000040060000000000000108000020000008000100100000100000000000060004000000001000008040000200000000800004020000000800040000000000000001200020100200000004200040008004000000100000800000000000040040008000000820020000000000000068200000000008000000000000000100000040004000020000000200000100000000000000800100800000000000000800040000001000000000000100000000004208000000004000000000000000000001020000000000040000000000000000008000000000100000200000000000000000000000000800000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 12 then 0x80002000000000800810002010010000400180000080000010800100000000100120004010184400000004010004000400000c220008204000200a00000120000008800040008820100000800204200044000000020024004000008200000008140900200000000001020004000000020000025001040001000000000240000028000800000028040100000208000000100001000800804000044000240109000001200000000000840100208001000020000008020000004004000004028800040200801000024000000005100841000000801000205000a00000000040a4000000020020000080002000004020400100010080420000080000100000004000c10004000804890000400000000102000082000000000020000004802002000400400010006000020020400000000000400000000010000020002904000c000200000000001800000308000208000008100100000001000200001000020040060004000000000a2080800080400010000000004000004002020000080080004000120000480002000000000000100c100040108001800005000000808000020000100000840000000000241124008000100001000020020004000000000000004008020000200240000001001000108800008004000004040000004000000008004000000000100101020000200008000000000000200100001040008a0000020002180000000010080080010004100000080400100020000000810000000000000000090020000000400006000800400004000800400010000000010000010000000120000020002000802082004000000100000100002000000022100000000c000000040020000008004000000000000224800000108000040000000000300000000101000000800200000008000044800000000000000800020000000201000000000004004800300000008800000000000009000200000000000000140000000004020000000040128000040040000000000000108000020000008000000100000100000000000020004000000001000008040000200000000800004020000000800040000000000000001200000100200000004200040000004000000000000800000000000040000008000000020020000000000000068000000000008000000000000000100000040004000000000000200000100000000000000800000800000000000000800000000001000000000000100000000004008000000000000000000000000000000020000000000040000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 13 then 0x800020000000008008000020100100004001800000800000108001000000001000200040101844000000040100040004000004220008204000200a00000100000008800000008820100000800204200044000000020024004000008200000008140100200000000001020004000000020000021001040001000000000240000028000800000028040100000208000000100001000800804000044000040109000001200000000000040100208000000020000008020000004000000004028800040200801000024000000005100841000000801000205000a00000000040a4000000000020000080002000004020400100010080420000080000100000004000810004000804090000400000000102000080000000000020000004802002000400400000006000020000400000000000400000000010000020002804000c000200000000001800000308000200000008100100000001000200001000020000060004000000000a2080800080400010000000004000004002020000000080004000020000480002000000000000100c100040100001800005000000808000000000100000800000000000241124008000000001000020020004000000000000004008020000200240000001001000108800008000000004040000004000000008004000000000100101020000200008000000000000200000001040008800000200021800000000100000800100040000000804001000200000008100000000000000000900200000004000040008004000000008004000100000000100000100000001000000200020008020820040000001000000000020000000221000000008000000040020000008004000000000000204800000108000040000000000300000000001000000800000000008000044800000000000000800020000000201000000000004000800300000000800000000000009000200000000000000100000000004020000000040028000040040000000000000108000020000008000000100000100000000000020004000000001000000040000200000000800004000000000800000000000000000001200000000200000004000040000004000000000000000000000000040000008000000020020000000000000060000000000008000000000000000100000000004000000000000200000000000000000000800000800000000000000000000000000000000000000100000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 14 then 0x800020000000008008000020100100004001800000800000108001000000001000200040100844000000040100040004000000220008204000000a00000100000008800000008020100000800204200044000000020024004000008200000008140100200000000001020004000000020000021000040001000000000240000028000800000028040100000208000000100001000800004000044000000109000001200000000000040000208000000020000008020000004000000004008800040200800000024000000005100841000000801000205000800000000040a4000000000020000080002000000020400100010080420000080000100000004000010004000804090000400000000102000080000000000020000004802002000400000000006000000000400000000000400000000010000020002800000c000200000000001800000208000200000000100100000001000200001000000000060004000000000a2080800080400010000000004000004002020000000080004000020000400002000000000000100c100040100001800005000000808000000000100000800000000000241104008000000000000020020004000000000000000008020000200040000001001000108800008000000004040000004000000008004000000000100001020000200000000000000000200000001040008800000200020800000000100000800100040000000804001000000000008100000000000000000100200000004000040008004000000008004000000000000100000100000001000000200020008000820040000000000000000020000000221000000008000000040020000008004000000000000204000000108000000000000000300000000001000000800000000000000044800000000000000800000000000201000000000004000800300000000800000000000009000200000000000000100000000004020000000000028000040040000000000000008000020000000000000100000100000000000000004000000000000000040000200000000800000000000000800000000000000000001200000000200000004000000000004000000000000000000000000040000000000000020020000000000000040000000000008000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 15 then 0x800020000000000008000020100100004001800000800000108001000000001000200040100844000000040000040004000000020008204000000a00000100000008000000008020100000800204200044000000020024000000008200000000140100200000000001020004000000020000021000000001000000000240000028000800000028040100000008000000100001000800004000044000000109000000200000000000040000208000000020000008020000004000000004008800040200800000004000000005100801000000801000205000800000000040a4000000000000000080002000000020400100010000420000080000000000004000010004000804090000000000000102000080000000000020000004802002000400000000006000000000400000000000400000000000000020002800000c000200000000001800000208000200000000100100000001000200001000000000060000000000000a2080000080400010000000004000004000020000000080000000020000400002000000000000100c100040100001800005000000808000000000100000000000000000240104008000000000000020020004000000000000000000020000200040000001001000108800008000000004000000004000000008004000000000000001020000200000000000000000200000001040008000000200020800000000100000800100040000000800001000000000000100000000000000000100200000004000040008004000000008004000000000000100000000000001000000000020008000820040000000000000000020000000220000000008000000040020000008000000000000000204000000108000000000000000300000000001000000800000000000000044800000000000000800000000000001000000000004000800300000000000000000000008000200000000000000100000000000020000000000020000040040000000000000008000000000000000000100000100000000000000004000000000000000040000000000000800000000000000800000000000000000000200000000200000004000000000000000000000000000000000000040000000000000020000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 16 then 0x800020000000000000000020100100000001800000800000108001000000000000200040100844000000040000040004000000020008004000000a0000000000000800000000802010000080020420004400000000002400000000820000000014010020000000000102000000000002000002100000000100000000024000002800000000002804010000000800000010000100080000400004400000010900000020000000000000000020800000000000000802000000400000000400880004020080000000000000000510080100000080100020400080000000004024000000000000000080002000000000400100010000420000080000000000004000010004000804090000000000000102000080000000000020000004002002000400000000006000000000400000000000400000000000000020002800000c000200000000001800000008000200000000000100000001000200001000000000020000000000000a0080000080400010000000004000004000020000000080000000020000400002000000000000000c100040100001000005000000808000000000100000000000000000240004008000000000000020020004000000000000000000000000200040000001001000108800000000000004000000004000000008004000000000000000020000200000000000000000200000001040008000000000020800000000000000800100040000000800001000000000000100000000000000000100200000004000040000004000000008000000000000000100000000000001000000000020008000020040000000000000000020000000020000000008000000040020000008000000000000000204000000108000000000000000300000000001000000800000000000000040800000000000000800000000000000000000000004000000300000000000000000000008000000000000000000000000000000020000000000020000000040000000000000008000000000000000000100000100000000000000000000000000000000040000000000000800000000000000000000000000000000000200000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 17 then 0x800020000000000000000000100100000001800000800000108001000000000000200040000844000000040000040004000000020008004000000a0000000000000800000000802010000080020400004400000000002000000000820000000014010020000000000102000000000000000002100000000100000000024000002000000000002804000000000800000010000100080000400000400000010900000020000000000000000020800000000000000802000000400000000400880004020080000000000000000410080100000080100020400080000000004024000000000000000080002000000000400100010000420000080000000000000000010004000804010000000000000102000080000000000000000004002002000000000000006000000000400000000000400000000000000020002800000c000200000000001800000000000200000000000000000001000200001000000000020000000000000a0080000000400010000000004000004000020000000080000000020000000002000000000000000c100040100000000005000000808000000000100000000000000000240004000000000000000020020004000000000000000000000000200000000001001000108000000000000004000000004000000008004000000000000000020000200000000000000000200000000040008000000000000800000000000000800100040000000800001000000000000000000000000000000100200000004000000000004000000008000000000000000100000000000001000000000020008000020040000000000000000020000000020000000008000000040000000008000000000000000204000000100000000000000000200000000001000000800000000000000000800000000000000000000000000000000000000004000000100000000000000000000008000000000000000000000000000000020000000000000000000040000000000000008000000000000000000100000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 18 then 0x800020000000000000000000100100000001000000800000108000000000000000200040000844000000040000040004000000020000004000000a0000000000000800000000800010000080020400000400000000002000000000820000000014000020000000000102000000000000000002100000000100000000024000002000000000002804000000000800000010000100080000000000400000010900000020000000000000000020800000000000000802000000400000000400880004020080000000000000000400080100000080100000400080000000004024000000000000000000002000000000400000010000420000080000000000000000010004000804010000000000000102000080000000000000000004000002000000000000002000000000400000000000400000000000000020002800000c000000000000001800000000000200000000000000000001000200000000000000020000000000000a0080000000000010000000004000004000020000000080000000020000000000000000000000000c100040100000000005000000808000000000000000000000000000040004000000000000000020020004000000000000000000000000200000000001001000108000000000000000000000004000000000004000000000000000020000200000000000000000200000000000008000000000000800000000000000800000040000000800001000000000000000000000000000000100200000004000000000004000000008000000000000000100000000000001000000000020000000020040000000000000000020000000000000000008000000000000000008000000000000000204000000000000000000000000000000000001000000800000000000000000000000000000000000000000000000000000000004000000100000000000000000000000000000000000000000000000000000020000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 19 then 0x800020000000000000000000100100000001000000800000008000000000000000200040000844000000000000040004000000000000004000000a0000000000000800000000000010000080020400000400000000002000000000820000000014000020000000000102000000000000000002100000000100000000004000002000000000002804000000000800000010000100080000000000400000010900000020000000000000000020800000000000000002000000400000000000880004020080000000000000000400080000000080100000400000000000004024000000000000000000002000000000400000010000420000080000000000000000010004000800010000000000000100000080000000000000000004000002000000000000002000000000000000000000400000000000000020002800000c000000000000001000000000000200000000000000000001000000000000000000020000000000000a00800000000000100000000000000040000200000000800000000200000000000000000000000004100040100000000001000000808000000000000000000000000000040004000000000000000020020004000000000000000000000000000000000001001000008000000000000000000000004000000000004000000000000000000000200000000000000000200000000000000000000000000800000000000000800000040000000800001000000000000000000000000000000100200000004000000000004000000008000000000000000000000000000001000000000020000000020000000000000000000000000000000000000008000000000000000000000000000000000200000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 20 then 0x800020000000000000000000100100000001000000800000008000000000000000200040000844000000000000000004000000000000004000000a0000000000000800000000000010000080020400000400000000002000000000820000000014000020000000000002000000000000000000100000000100000000004000002000000000002004000000000800000000000100080000000000400000010900000020000000000000000020800000000000000002000000400000000000880004000080000000000000000000080000000080100000400000000000004024000000000000000000000000000000400000010000420000080000000000000000010004000800000000000000000100000080000000000000000000000002000000000000002000000000000000000000400000000000000000002800000c000000000000001000000000000200000000000000000000000000000000000000000000000000000a00800000000000100000000000000040000200000000800000000200000000000000000000000004100000100000000001000000008000000000000000000000000000040004000000000000000020020000000000000000000000000000000000000001000000008000000000000000000000004000000000004000000000000000000000200000000000000000200000000000000000000000000800000000000000800000040000000000001000000000000000000000000000000100000000004000000000000000000008000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 21 then 0x800020000000000000000000100100000001000000800000008000000000000000200040000844000000000000000004000000000000000000000a0000000000000000000000000010000080020400000400000000000000000000820000000010000020000000000002000000000000000000100000000100000000004000002000000000002004000000000800000000000100000000000000400000010800000020000000000000000020800000000000000002000000400000000000080004000080000000000000000000080000000080100000400000000000000024000000000000000000000000000000400000000000420000080000000000000000010004000800000000000000000100000000000000000000000000000002000000000000002000000000000000000000000000000000000000002000000c000000000000001000000000000200000000000000000000000000000000000000000000000000000a00800000000000000000000000000040000000000000800000000200000000000000000000000004100000100000000000000000008000000000000000000000000000040000000000000000000020020000000000000000000000000000000000000001000000008000000000000000000000004000000000004000000000000000000000200000000000000000000000000000000000000000000800000000000000000000040000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 22 then 0x800020000000000000000000100000000001000000800000000000000000000000200040000844000000000000000004000000000000000000000a0000000000000000000000000010000080020400000000000000000000000000800000000010000020000000000002000000000000000000100000000100000000000000002000000000002004000000000800000000000100000000000000400000010000000020000000000000000020800000000000000000000000400000000000080004000080000000000000000000080000000080100000000000000000000024000000000000000000000000000000400000000000420000000000000000000000010000000800000000000000000100000000000000000000000000000002000000000000002000000000000000000000000000000000000000000000000c000000000000000000000000000200000000000000000000000000000000000000000000000000000800800000000000000000000000000040000000000000000000000200000000000000000000000004100000100000000000000000008000000000000000000000000000040000000000000000000020020000000000000000000000000000000000000000000000008000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 23 then 0x800000000000000000000000100000000001000000800000000000000000000000200040000840000000000000000004000000000000000000000a00000000000000000000000000100000000204000000000000000000000000008000000000100000000000000000020000000000000000001000000001000000000000000020000000000020000000000008000000000001000000000000004000000100000000200000000000000000200000000000000000000000000000000000000800040000800000000000000000000800000000801000000000000000000000240000000000000000000000000000004000000000004000000000000000000000000000000008000000000000000001000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000200000000000000000000000000000000000000000000000000000800800000000000000000000000000040000000000000000000000200000000000000000000000004100000000000000000000000008000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 24 then 0x800000000000000000000000100000000001000000800000000000000000000000000040000840000000000000000004000000000000000000000200000000000000000000000000100000000204000000000000000000000000008000000000000000000000000000020000000000000000001000000001000000000000000020000000000000000000000008000000000000000000000000004000000100000000200000000000000000200000000000000000000000000000000000000800040000800000000000000000000800000000001000000000000000000000200000000000000000000000000000004000000000004000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000200000000000000000000000000000000000000000000000000000800800000000000000000000000000000000000000000000000000200000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 25 then 0x800000000000000000000000000000000001000000800000000000000000000000000040000800000000000000000004000000000000000000000200000000000000000000000000100000000004000000000000000000000000008000000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000008000000000000000000000000004000000100000000200000000000000000200000000000000000000000000000000000000800000000800000000000000000000000000000001000000000000000000000200000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000200000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 26 then 0x800000000000000000000000000000000001000000800000000000000000000000000040000000000000000000000004000000000000000000000200000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000008000000000000000000000000004000000000000000200000000000000000000000000000000000000000000000000000000800000000800000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 27 then 0x800000000000000000000000000000000000000000800000000000000000000000000040000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 28 then 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 else
  if Nat.beq i 29 then 0x1 else
  if Nat.beq i 30 then 0x1 else
  0
def om (i : Nat) : Nat :=
  if Nat.beq i 0 then 0x68b0116d049a45940260001008a09a2d828a0982c32c14004d164a4136020896922cb6880120c860020068341001a6c105321820a01849164128804949068325240141305240a0c10124582c92436814806c82892816d005a0092906490102924194120900916ca04925b68200a28b49b2430906c148848929144125a29204909945a40329261b4db01321a0d24512532112426534402c140108144a29a2912c864229a64860a68b25b2532020594496484180436cb40809908341a48a6d060100349b20849000320840860140b68800200b0916034032c040a0416112c92d92810c00ca4c02c849b6c36984030122c14810892102112194492910534c040a01329141204329344304029228b08924a6080892d009b20a6890482cb6500134524c968840244a49909141925940361249141b6984992c921a4504d128b4022c320141145b65820a24004345801965901901360228025309864b0492806804da4cb24b0410820d06194010432594532004c80880d321a08a48828b0810182116830c905268004040161a41a0d00ca4cb0892006122406530024836836c868000a6420912d20c828029208a6c96d008840301360840b40960008b0506096110c921a2ca20824905169864809a6886400c005800048244328b41a48324b4da60b61804b41a4194c04122ca45224000b64128b2492c82d86c34816904d228804345101824968b44149348048a40261324069a2036084520914802c14ca68a05a0132532926d94c80926810c145220b49304000249a6ca0036116100124916814886d86902832d220025865904241841b0100422d16882406d204b0490414100d044a41a2d161168040a0db4d965924b2194432014120110100d161061060024a4426c16102880190480484192826c14992da6082ca2820c961168821960321141a4cb49164240209805361a0110002194430024104c24db09924b6484d928245a6c00420c861105b2924ca64028224005120a0090586d368244969a0004d80c94d30536980c04184526802982c82ca05348b4cb24140a0c204925904005a0904522892080d260b40220a0cb29a0584996184890c940008949b6800890532092094932c04824980d06802d30c30192d10c12480426530800512586c30c32180100d225a0826590130026cb2400c22832db0914096830c825021901268845345828248b4c10c24d26d86822406d34100482c069a28b29a61008364045120a41a41101a40128269140a2180032512086590880532506036c10c34530da25a49b08b0510192006ca2100804532094892496d244b6400c149164a2d044a0120110db01825b05840a61a2d22402c06012414da4880882106920924530534006904426d960a2896822092db08a68b6810804490000986db2c12106c94112422180124596c04c34986d148928125908a00b40b4086c344205148a48a44225164b08349b21324240304a2882d929861145a48961205a0434c92196820d864a4c32816d129a64b4cb6c else
  if Nat.beq i 1 then 0x48b0116d009a45940260001008a01a0c82880902c22414004916420126020896902c32880120c860020028241000a68105321820a0084916412880494806812520004130424080c10124580c92016810806480892816d005a0090806090102924194020900912ca04904b68000228a41b0430906c108840908140125229204908941840329261b4cb0112120d24510432112422524400c140108104a21a08128864229a64840a6892532522020494096400180434cb40809108241a48a69060100241b00849000320840840140968000200b0816014032c040a0416112c12d82010c00884c02c841b4c36984030122414810892102102194492910530c040a00329141204221344300029228a00904a6080812d001b00a6890402ca6500034104c128840244a49909101825940361049101a61848928921205045108b4002c320041144b61820224004344801965101801340228025309864b0492806800da44b04b0010820d06194010012510522004c80880d321a00a4882890810182114830890522800404016184120d004a4cb0892002122404430004832826484800086420902520c828029208a6494c008840301260840b40960008a0504096110c121a24a00820905129864808a6886400c005800048044328a41a4832094d220a61804b4184110c04120ca41024000a64108b2092c02d86434816904d228804344101824128a4414834804820026130406982032084520814802c10ca60a04a0112532926594c80906810c045200b49104000241a4ca0016112100124816814802d86100832902002586590424184130100420c16882402d204b0490014100d044a40a29161128040a0cb49965124a2194432014120100100c161061020024a4426816102880190480084112826414892986002ca2020c96116802186030014184c309064240209805321a0110002194430024104c249909124a6484c92804522c00420c861105329244a44028024005020a0090186d328244948a0004d00c84530436980c00184524802982c02ca05348b48924100a04204921904005a0104422892000d260b4022080c329a0584896184810c84000894996800880530092094932c04024880906802d20430092910c12480424430800512586430c32180100d225a08261901300264b0400802832da0114096810c025021900268845305820248b4810c20d26584822006d30100480c069828329a61008360045120a41a40101840128261140a2180032502084490880532506034c10814530da25a48b0890510182004ca2100800522094892096d204a6400c14916422d044a0020110d301825b0484086122d22400c06012410da40808821069209245304340069004265940a28968220825b08a6896810804490000986d32c02104c94112422180124496804c309865148928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb68 else
  if Nat.beq i 2 then 0x8301169008a45940260001008801a0c80880102c22414004916420126020892902c12880020c860020028241000a68105321820a0004916012880494006812520004130424080400120500c92016810806480892816d001a00908060801029241940208009124a04904368000228a41b0420902c108840908140125229204108941840309261a4cb01121009244104321024225244008140108104a21a08128860228a44840a6892532502020494096400180434c940808108241a48a29060100240b00841000320040840140948000200b0816014032c040a0406112c12d82010c00884402c80134c16984030122404810812102102094492100530c040800328141204221304300029228a00904a6080812d001b00a4890402ca2500014104c108840244a09109101824940361049101261848928901205045108340028320041144a61820224000344801965001801340028024309864a04928068009a44b04b0000820d06194010010510522000c008809320a00a4082890810182114830890522800404016184020d004a4cb0812002122404430004832826484800084420102520c028029208a44944008800301060840b40960008a0504096110c101a24a00820105129864808a6086400c005800048044320a41a08320949220a41804a4180110c04120ca41024000a2410892092c00d86424812904d02880434410182412824414834804820026130406982032084520004802c10c860a04a0112522922514c80906810c045200b09104000240a4ca0006112100104816814802586100832902002484590424180130100020c14882402d20430490014000d044a40a29161128040a0cb4186512422194032014120100100c161061020004a4426812102880190480084102822414892986000ca2020c92116802186030014184c309064040208805321a0110002194030024104424990912486084c90804522c00420c861104309244a44028024001020a0090186d328244948a0004d00484530436980800084524002982c02c801348b48924000a04204921904005a01044228120009260b4022080c32920584896084810484000814996800880530082090932c04024880906002d20430092910c10480424430800512186430c32180100d225808260901300264b0400802832ca0114086810c02502190024884520582024894810c20d26584822006d10100480c061828329261008360045120a41a00101840128241140a2180032502084490880522502034c10814430da25a48b0810510182004ca2100800522094892094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb60 else
  if Nat.beq i 3 then 0x8301169008845940260001008801a0c80880102c22414004916420126020092900c12880020c860020028241000a60105301820a0004916012800494006812520004130424080400120500c92016810006480892816d001800908060801029241940208009124a04904368000228a41b0420900c108840808140125228204108941840309221a4ca01121009244104321024225244008140008104a21208128860220a44840a2892522502020414096400180434c940808108241848a29060100240b00841000320040840140948000200b0816014030c000a0406112c12d02010c00884402c80130c16984010122404810812102102094492100520c040800328141200221304300029228a00904a6000812d001b00a4890402ca2500014104c108840240a01109101824940261049101260848928901205045108340028120041144a61820224000344801965001801340028024309864a04908028009a44904b0000820d06194010010510522000c008809320a00a4082090810182114820890522800404016184020d004a0cb0802002122404430004832026484800084420102520c028029208a44944008800301060840b40160008a0104096110c101a24a00820105128864808a6086400c005800048044320240a08320941220a41804a4180110c04120ca41020000a2410892092c00d86424812804d02880434410182412824414834804820026130406980032084520004802c10c860a00a0112520922514c80906810c044200b09104000240a0ca0006112100104816814802586100832902002484590424080130100020c14882402d20410490014000d040a40a29141128040a0c94186512422194032014120100100c061061020004a44268121028801904800841028224148929860004a2020c92116802186030014084c309064040208805321a0110002114030024104424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484530436980800084524002982c02c801348348924000a04204901904005a01044228120009260b4022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32180100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb40 else
  if Nat.beq i 4 then 0x8301169008844940260001008801a0c80880102c22414004916420126020092900c12880020c860020028241000a60105301820a0004912010800494006812520004130424080400120500c90016810006080892816d001800908060801029241940200009124a04904368000028a41b0420900c108840808140124228204108941840309221a4ca01121009244104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108241848a29060100240b00841000320040840140948000200b0812014030c000a0006112c12d02010c00884402c80130c16984010122404810812102102084492100520c040800328141200221304300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109101824940261049101260848928901205045108340028120041144861820224000344801965001801340028024309864a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810182114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c005800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812804d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032014120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb00 else
  if Nat.beq i 5 then 0x8301169008844940260001008801a0c80880102422414004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016810006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810812102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109101824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4ca00 else
  if Nat.beq i 6 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4c800 else
  if Nat.beq i 7 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4c000 else
  if Nat.beq i 8 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b48000 else
  if Nat.beq i 9 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b40000 else
  if Nat.beq i 10 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b00000 else
  if Nat.beq i 11 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64a00000 else
  if Nat.beq i 12 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64800000 else
  if Nat.beq i 13 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64000000 else
  if Nat.beq i 14 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a60000000 else
  if Nat.beq i 15 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a40000000 else
  if Nat.beq i 16 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a00000000 else
  if Nat.beq i 17 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129800000000 else
  if Nat.beq i 18 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129000000000 else
  if Nat.beq i 19 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d128000000000 else
  if Nat.beq i 20 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d120000000000 else
  if Nat.beq i 21 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d100000000000 else
  if Nat.beq i 22 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d000000000000 else
  if Nat.beq i 23 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816c000000000000 else
  if Nat.beq i 24 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c328168000000000000 else
  if Nat.beq i 25 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c328160000000000000 else
  if Nat.beq i 26 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c328140000000000000 else
  if Nat.beq i 27 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c328100000000000000 else
  if Nat.beq i 28 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c328000000000000000 else
  if Nat.beq i 29 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c320000000000000000 else
  if Nat.beq i 30 then 0x8301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c300000000000000000 else
  0
def em0 : Nat := 0x446289072653822d00d96cbe54e65403445e4703881e8bb12a0918e8171f5602d410057ec960185b4f7058acbea1118f8c4c24d17c626e09a147e9604b15cc8534a248ea83b1e1e6cd3a3c04c9c17235b8024728580077806d6c491926cb84d2621c9c6f46a011e12480019ef555024442864b812a7331054e29c421548696640205aa81099c00047e0cc160930a58848e59908c89c52a3de676390441c6e41189d4640b29d107408088c4dd4a20868972e3e1801029364665c261a450271f2b9c2404d224d6dc4f22d38fa3e01532dd6f054209c0f8c1f2717ba18cc12400c5e60b711a1643724001c8602d8fcc41a252356ceb1ea4c689256a68823f27134cc2a2e961cc482a879b805450652c911d1f52c2a7204c50524130108a34e8389a36053b4da9132264cac25a21c80ec2422c0063242014c6138830a8743d940c0da1ca9808a74b149b6303a36820027c2fcc8cd533580e43090696c4915a3042005b071ee6d3230c60fa6b8c8228c47bb176117204c5e45242550e726c35c807c63068907a39bb5e0c52c180be31130e12cfd0c851f088319a5c05c13380fed10b064ec0971385dc6974090682f453bd42c81d3190ad20dbf54e2b1f088a2320c1410cc7482786843093d4507519911e6877fb15d0bc150bc10784902050d0163f10a812c2a1baa942138941775089a474590c0342202825a0673098136180aa587492150b1c26823ba512dc1c858b0644d001328976a35983a2201516854c8d8886d02201764d05a612a295f0308ebb699b410017b89868cb6e924684837380286b57040dcff181182cbd3c3ac46ed7394060075ba008eb06a269a2e762b3912c10089ce85e3d15002220820944c2098cdaae976a34b60e0ab88f0dd4b138981e0e3d57ce2783e91ac6578912a424010d68114698140aa071dc285c5ca304a3024a811acd7436800e17ca2db4e02b86dc8af33920066609019382616920183f619e1208e780d4923518b55dcb378a5c1cd260110c8500929416db223312a004a8845e3f3c3a0d05e403415415688340230492bd52297924846bb500e49aa95724d3a291f08d9441610d45622202882a12712bdfe662209536467885d60d4260d1e25934370b05f02870c8e452a61e49771898c61f7aad870184284876c3209c81e5d0a04c86d801049f43d458904e6617215ce134ab502269003b0ca87479a4023a62130980311958102c2ca69343b141c508650e9d5c89b288cd48413eae852fe45994eae14e3ad448e4f31864506a858a8ec03261c28c301401044730e8a68657b81140f65bb8ccd2362c8280139009be3026889540e381acd6ce700ac1c805823d1860429d1bc1f1ba49e201163e470af1617492a85a83c984b3988020d117205985650055501401a75fa266fb50702441adcb0222eac11ce77c1a8601d238b4202a35244aca43516d08d032281ca9d62a3512352b9d8e090348204ce44999c8e95551c06c421ea385242069b85ea803258607d703901a1c52a80ec451a0b0481
def om0 : Nat := 0x6ab1116d0c9a479d06e2413018a09a3f838a0b83c33c14004d1e4e417602089e922ebf880361e8704a007a351001e6e1053a3c30a818491761a880694b0e83272421d1705640a1c18124583c9263681c846e8389385ef007a1092946699142b2519c16090091fce06d37be8200a28bd9ba470b07c548c4a9a91c6135aa968691b955a4072b261fcfb01321e8f6471a53a11262f534602c1c0188146ab9a2913c874229a74860e68b35b353222159d49668518147eef52899988351a58a6d0601003cbb328d90803308d0c60540be8c82210b095e234033c0c0a041e112ed3d93818e40ea5c0ac85bbfc369c523012ae55a1089214211b1944d291057cc040a8132955129432b75438442b23ab98926e60808d2d409bb0a6ad168bcf654113c564c97a840246e49989141d259c076125b1d1fe985b93c921e470cd528b422bc3a2543145f65820aa4484745891de7d019013622280a570bc76b8492a46a0cdacef24b0410820d0f19c01143259c733004c88ac0d3b1a0aa5a8a8f085138a116831c9152e8406040161a53a1d00ce4cb18d200732a40e77022583e836c878002e7429912d20e83802960aa6c96d01a8403037628c0f40962008b0546097158cd31abce2283698516bc76809ae886608c0878000482c432ab41ec8726bcdae2f61804f43e5395c44162cac56a6000b641a8b2693ccadc7c3d856904f238c867551818a6d6ab441c9758058ec02633a44e9a32370cc72091c842c55cae8e87a1332572927d9cc88b26819c545620bc9704410249eece003611630112d916a54887dc6942833d2200278e5904243841b810042bd16a8240fd604f1499454101d0c4ac3e3f16116a042a8db4dd779b4ba3d5633054160118148f1710710e0034ac466c171028801906814c4392826c54bd3faf082ea2821c9e1568821d623231c1a4cf5917464020b8157e1e031904a1d5439024104c25df89926be4c4d9282c5e6c01421cce3107b292cca640a82244071a0a02d178ed36a656969e0245d88cd4f71537980c0438452e803b8bc8aca17348f4cf36140a8c2069b5984407a194456289a0c0d660b506a0e0eb29a85c5b971c4ad0c940008959b6848a9073209a295932c0ca64b80d0ea03d38c30192d18c1a680626530a00512586e71c3b188341f235a0827599178267eba400c23a32db091409e830ec350a1d8167a845345838258fcc51c2cd26f86a2a44ed353094cac06ba38f29a71008366447130a43e41111ac0138269140e318103a71308e5988c153a546036c11c3c730fab5ecbb08b0558392007ca21018045322d48934d6f646bf400c559174aaf046a1120310fb11c27f078c0e61e3d22442e0601341cde488188210692896c53053c046b44626dde0e289f862292fb88aeab6a1880449100898edb3c1214ecd511346218032559ec05c3498ed54a93852590aa90f40f4086c3462151c8e48a542251e6f0a3d9b21336240304a2a83d92bc611c5a48d71205a0475c9a19e820f864e4c32817d129a64b4cb6e

def fill (p n : Nat) : Nat := Nat.div (n1 (Nat.mul p (Nat.add 2 (Nat.div n p)))) (n1 p)
def mask (p n off : Nat) : Nat :=
  Nat.shiftRight (fill p n) (Nat.mod (Nat.add off (Nat.div (Nat.add p 1) 2)) p)
def plus (x y : Nat) := Nat.mod (Nat.add x y) W
def diff (x y : Nat) := Nat.mod (Nat.sub (Nat.add x W) (Nat.mod y W)) W
def prod (x y : Nat) := Nat.mod (Nat.mul x y) W
def minN (x y : Nat) := if Nat.ble x y then x else y
def maxN (x y : Nat) := if Nat.ble x y then y else x
def oddIdx (x : Nat) := Nat.div (Nat.add x 1) 2
def primeAt (i : Nat) := Nat.land 65535 (Nat.shiftRight pTable (Nat.mul 16 i))
def primeCnt (x : Nat) := Nat.land 4095 (Nat.shiftRight piTable (Nat.mul 12 (Nat.sub (oddIdx x) 1)))
def chi (x : Nat) := Nat.land W (Nat.shiftRight chiTab (Nat.mul 104 (Nat.land (Nat.div x 2) 3)))
def wei (b t : Nat) := r b (tab 8736 b) (oddIdx t)
def btest (b i : Nat) := Nat.beq (Nat.land (Nat.shiftRight b i) 1) 1
def addP (n off x j : Nat) := Nat.lor x (mask (primeAt j) n off)
def sieve (x n off i k : Nat) : Nat :=
  Nat.rec x (fun j a => addP n off a (Nat.add i j)) k
def goodBits (x n : Nat) := Nat.xor (Nat.land (n1 n) x) (n1 n)

end GridCounter

namespace GridCounter
open Finset

def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i b => b && f i) n

lemma allN_get {n : ℕ} {f : ℕ → Bool} (h : allN n f = true) (i : ℕ) (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (allN n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact ih h.1 h'
    · exact h.2

lemma btest_eq (b i : ℕ) : btest b i = b.testBit i := by
  change Nat.beq ((b >>> i) &&& 1) 1 = _
  rw [show (1:ℕ) = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
      Nat.testBit_eq_decide_div_mod_eq]
  apply Bool.eq_iff_iff.mpr
  rw [Nat.beq_eq, decide_eq_true_eq]
  norm_num

lemma n1_eq (n : ℕ) : n1 n = 2^n-1 := by
  change (1 <<< n)-1 = _
  rw [Nat.shiftLeft_eq, one_mul]

lemma op_not_two {p : ℕ} (hp : op p) : ¬ 2 ∣ p := by
  intro h
  have := hp.1.eq_one_or_self_of_dvd 2 h
  have := hp.2
  omega

lemma mask_bit {p : ℕ} (hp : op p) (n off j : ℕ) (hj : j < n) :
    (mask p n off).testBit j = true ↔ p ∣ 2*(off+j)+1 := by
  let a := off + (p+1)/2
  have hp' := hp.2
  have h0 : 0 < p := by omega
  have hk : a%p + j < p*(2+n/p) := by
    have := Nat.mod_lt a h0
    have := Nat.mod_lt n h0
    have := Nat.div_add_mod n p
    rw [mul_add p 2]
    omega
  change (grid p (2+n/p) >>> (a%p)).testBit j = true ↔ _
  rw [Nat.testBit_shiftRight, grid_bit _ _ _ h0 hk]
  have he : p ∣ a%p+j ↔ p ∣ a+j := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hx : 2*(a+j) = p + (2*(off+j)+1) := by
    have := op_not_two hp
    unfold a
    omega
  have hn : ¬ p ∣ 2 := fun h => hp'.not_ge (Nat.le_of_dvd (by decide) h)
  have hm := hp.1.dvd_mul (m := 2) (n := a+j)
  rw [hx, Nat.dvd_add_right (dvd_refl p), or_iff_right hn] at hm
  exact he.trans hm.symm

lemma addP_bit (x n off i j : ℕ) (hp : op (primeAt i)) (hj : j < n) :
    (addP n off x i).testBit j = true ↔ x.testBit j = true ∨ primeAt i ∣ 2*(off+j)+1 := by
  change (x ||| mask (primeAt i) n off).testBit j = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, mask_bit hp n off j hj]

lemma sieve_bit (x n off i k j : ℕ) (hj : j < n)
    (hp : ∀ t, i ≤ t → t < i+k → op (primeAt t)) :
    (sieve x n off i k).testBit j = true ↔
      x.testBit j = true ∨ ∃ t, i ≤ t ∧ t < i+k ∧ primeAt t ∣ 2*(off+j)+1 := by
  induction k with
  | zero =>
    change x.testBit j = true ↔ _
    simp
    grind
  | succ k ih =>
    change (addP n off (sieve x n off i k) (i+k)).testBit j = true ↔ _
    rw [addP_bit _ _ _ _ _ (hp _ (by omega) (by omega)) hj,
      ih (fun t ht hu => hp t ht (by omega))]
    constructor
    · rintro ((h | ⟨t,ht,hu,hd⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨t,ht,by omega,hd⟩
      · exact Or.inr ⟨i+k,by omega,by omega,h⟩
    · rintro (h | ⟨t,ht,hu,hd⟩)
      · exact Or.inl (Or.inl h)
      by_cases he : t = i+k
      · subst t; exact Or.inr hd
      · exact Or.inl (Or.inr ⟨t,ht,by omega,hd⟩)

lemma good_bit (x n j : ℕ) (hj : j < n) :
    (goodBits x n).testBit j = true ↔ ¬ x.testBit j = true := by
  change (((n1 n &&& x) ^^^ n1 n)).testBit j = true ↔ _
  simp [Nat.testBit_xor, Nat.testBit_and, n1_eq, Nat.testBit_two_pow_sub_one, hj]

end GridCounter

namespace GridCounter

lemma ps133 : ∀ t : Fin 31, op (primeAt t.val) ∧ primeAt t.val ≤ 132 := by decide +kernel
lemma pq133 : ∀ q : Fin 133, op q.val → ∃ i : Fin 31, primeAt i.val = q.val := by decide +kernel
lemma pm133 : ∀ j : Fin 66, pMask.testBit j.val = decide (op (2*j.val+1)) := by decide +kernel
lemma pMask_check : pMask = (goodBits (sieve 1 8719 0 0 31) 8719 ||| (pMask &&& n1 66)) := by
  decide +kernel

lemma Y_eq : Y0 = 17437 := rfl

lemma prime_mask (j : ℕ) (hj : 2*j+1 ≤ Y0) : pMask.testBit j = true ↔ op (2*j+1) := by
  rw [Y_eq] at hj
  by_cases h : j < 66
  · have hh : pMask.testBit j = decide (op (2*j+1)) := pm133 ⟨j,h⟩
    rw [hh, decide_eq_true_eq]
  have hg : j < 8719 := by omega
  have hs : ¬ (1:ℕ).testBit j = true := by
    change ¬ ((2:ℕ)^0).testBit j = true
    rw [Nat.testBit_two_pow, decide_eq_true_eq]
    omega
  have hi (t : ℕ) (_ : 0 ≤ t) (ht : t < 0+31) : op (primeAt t) := (ps133 ⟨t,ht⟩).1
  conv_lhs => lhs; rw [pMask_check]
  rw [Nat.testBit_or, Nat.testBit_and, n1_eq, Nat.testBit_two_pow_sub_one]
  simp only [h, decide_false, Bool.and_false, Bool.or_false, good_bit _ _ _ hg,
    sieve_bit _ _ _ _ _ _ hg hi, hs, Bool.false_eq_true, false_or, zero_add]
  constructor
  · intro he
    refine ⟨?_,by omega⟩
    by_contra hp
    let q := (2*j+1).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ 2*j+1 := Nat.minFac_dvd _
    have hq' : 2 < q := by
      have := hq.two_le
      by_contra! h'
      rw [show q = 2 by omega] at hd
      omega
    have hq'' : q ≤ 132 := by
      have hs : q^2 ≤ 2*j+1 := Nat.minFac_sq_le_self (by omega) hp
      by_contra! h'
      nlinarith
    obtain ⟨i,hi⟩ := pq133 ⟨q,by omega⟩ ⟨hq,hq'⟩
    exact he ⟨i.val, Nat.zero_le _, i.isLt, by rw [hi]; exact hd⟩
  · rintro ⟨hp,_⟩ ⟨t,_,ht,hd⟩
    obtain ⟨⟨_,hl⟩,hu⟩ := ps133 ⟨t,ht⟩
    change 2 < primeAt t at hl
    change primeAt t ≤ 132 at hu
    have := hp.eq_one_or_self_of_dvd _ hd
    omega

end GridCounter

namespace GridCounter

def primeTest (i : ℕ) : Bool :=
  let p := primeAt i
  (Nat.ble p Y0 && Nat.blt p (primeAt (Nat.add i 1)) &&
    Nat.beq (Nat.mod p 2) 1 && btest pMask (Nat.div p 2))

def rankTest (j : ℕ) : Bool :=
  let x := Nat.add (Nat.mul 2 j) 1
  let k := primeCnt x
  (Nat.ble k 2004 &&
   (Nat.beq k 0 || Nat.ble (primeAt (Nat.sub k 1)) x) &&
   Nat.blt (minN Y0 (Nat.add x 1)) (primeAt k) &&
   (! btest pMask j || (Nat.blt 0 k && Nat.beq (primeAt (Nat.sub k 1)) x)))

lemma primeCheck : allN 2004 primeTest = true := by decide +kernel
lemma rankCheck : allN 69 (fun i => allN 128 (fun j =>
    let k := Nat.add (Nat.mul i 128) j
    Nat.ble 8719 k || rankTest k)) = true := by decide +kernel

lemma first : primeAt 0 = 3 := by decide +kernel
lemma last : primeAt 2004 = Y0 + 1 := by decide +kernel
lemma shr_eq : shr = 31 := rfl
lemma kZ_eq : kZ = 239 := rfl
lemma shrP : primeAt 31 = 137 := by decide +kernel
lemma kZP : primeAt 239 = 1523 := by decide +kernel

lemma minN_eq (a b : ℕ) : minN a b = min a b := by
  unfold minN
  simp only [Nat.ble_eq]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

lemma maxN_eq (a b : ℕ) : maxN a b = max a b := by
  unfold maxN
  simp only [Nat.ble_eq]
  split
  · exact (max_eq_right ‹_›).symm
  · exact (max_eq_left (le_of_not_ge ‹_›)).symm

lemma oddIdx_eq (x : ℕ) : oddIdx x = (x+1)/2 := rfl

lemma p_info (i : ℕ) (hi : i < 2004) :
    primeAt i ≤ Y0 ∧ primeAt i < primeAt (i+1) ∧ op (primeAt i) := by
  have h := allN_get primeCheck i hi
  change (Nat.ble (primeAt i) Y0 && Nat.blt (primeAt i) (primeAt (i+1)) &&
    Nat.beq (primeAt i%2) 1 && btest pMask (primeAt i/2)) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, btest_eq] at h
  obtain ⟨⟨⟨hu,hl⟩,ho⟩,hm⟩ := h
  refine ⟨hu,hl,?_⟩
  have hh := (prime_mask _ (by omega : 2*(primeAt i/2)+1 ≤ Y0)).mp hm
  rwa [show 2*(primeAt i/2)+1 = primeAt i by omega] at hh

lemma rank_info (j : ℕ) (hj : j < 8719) :
    let x := 2*j+1
    let k := primeCnt x
    k ≤ 2004 ∧ (k = 0 ∨ primeAt (k-1) ≤ x) ∧ min Y0 (x+1) < primeAt k ∧
    (op x → 0 < k ∧ primeAt (k-1) = x) := by
  have h := allN_get (allN_get rankCheck (j/128) (by omega)) (j%128) (by omega)
  change (Nat.ble 8719 (j/128*128+j%128) || rankTest (j/128*128+j%128)) = true at h
  rw [show j/128*128+j%128 = j by omega, Bool.or_eq_true, Nat.ble_eq, or_iff_right (by omega)] at h
  let x := 2*j+1
  let k := primeCnt x
  change (Nat.ble k 2004 && (Nat.beq k 0 || Nat.ble (primeAt (k-1)) x) &&
    Nat.blt (minN Y0 (x+1)) (primeAt k) &&
    (! btest pMask j || (Nat.blt 0 k && Nat.beq (primeAt (k-1)) x))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq,
    minN_eq, btest_eq, Bool.not_eq_true'] at h
  refine ⟨h.1.1.1,h.1.1.2,h.1.2,fun ho => h.2.resolve_left ?_⟩
  have hp := (prime_mask j (by rw [Y_eq];omega)).mpr ho
  simp [hp]

end GridCounter

namespace GridCounter

open Finset

lemma p_asc {i j : ℕ} (h : i < j) (hj : j ≤ 2004) : primeAt i < primeAt j := by
  induction j, h using Nat.le_induction with
  | base => exact (p_info i (by omega)).2.1
  | succ j h ih => exact lt_trans (ih (by omega)) (p_info j (by omega)).2.1

lemma p_le {i j : ℕ} (h : i ≤ j) (hj : j ≤ 2004) : primeAt i ≤ primeAt j := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact (p_asc h hj).le

lemma p_all {x : ℕ} (hx : x ≤ Y0) (ho : op x) :
    ∃ i < 2004, primeAt i = x := by
  have := op_not_two ho
  have he : 2*(x/2)+1 = x := by omega
  have h := rank_info (x/2) (by rw [Y_eq] at hx; omega)
  dsimp only at h
  rw [he] at h
  obtain ⟨hl,hr⟩ := h.2.2.2 ho
  exact ⟨primeCnt x-1,by have := h.1;omega,hr⟩

lemma consec (i : ℕ) (hi : i < 2004) : Consecutive (primeAt i) (primeAt (i+1)) := by
  obtain ⟨_,he,hp⟩ := p_info i hi
  refine ⟨hp.1,he,?_⟩
  intro q hq hh hprime
  have h := p_le (by omega : i+1 ≤ 2004) le_rfl
  rw [last] at h
  obtain ⟨j,hj,rfl⟩ := p_all (by omega : q ≤ Y0) ⟨hprime,lt_trans hp.2 hq⟩
  rcases le_or_gt j i with h|h
  · exact hq.not_ge (p_le h hi.le)
  · exact hh.not_ge (p_le h hj.le)

lemma p_rank (x : ℕ) (hx : x ≤ Y0) :
    let k := primeCnt x
    k ≤ 2004 ∧ (k = 0 ∨ primeAt (k-1) ≤ x) ∧ x < primeAt k := by
  by_cases he : x = 0
  · subst x; decide +kernel
  let j := (x-1)/2
  have h : primeCnt x = primeCnt (2*j+1) := by
    unfold primeCnt
    rw [show oddIdx x = oddIdx (2*j+1) by rw [oddIdx_eq,oddIdx_eq]; unfold j; omega]
  dsimp only
  rw [h]
  obtain ⟨h0,h1,h2,_⟩ := rank_info j (by unfold j;rw [Y_eq] at hx;omega)
  have h3 : 2*j+1 ≤ x ∧ x ≤ 2*j+1+1 := by unfold j; omega
  exact ⟨h0, h1.imp_right (fun u => u.trans h3.1), lt_of_le_of_lt (le_min hx h3.2) h2⟩

lemma rank_iff (x i : ℕ) (hx : x ≤ Y0) (hi : i < 2004) :
    i < primeCnt x ↔ primeAt i ≤ x := by
  obtain ⟨h1,h2,h3⟩ := p_rank x hx
  constructor
  · intro h
    exact (p_le (by omega : i ≤ primeCnt x-1) (by omega)).trans (h2.resolve_left (by omega))
  · intro h
    by_contra! he
    exact h3.not_ge ((p_le he hi.le).trans h)

lemma prime_range (u v : ℕ) (hu : u ≤ Y0) (hv : v ≤ Y0) (g : ℕ → R) :
    (∑ d ∈ Ioc u v, if op d then g d else 0) =
      ∑ j ∈ range (primeCnt v - primeCnt u), g (primeAt (primeCnt u+j)) := by
  rw [← sum_filter]
  symm
  apply sum_bij (fun j _ => primeAt (primeCnt u+j))
  · intro j hj
    rw [mem_range] at hj
    have hi : primeCnt u + j < 2004 := by have := (p_rank v hv).1;omega
    rw [mem_filter,mem_Ioc,← not_le,← rank_iff u _ hu hi,← rank_iff v _ hv hi]
    exact ⟨⟨by omega,by omega⟩,(p_info _ hi).2.2⟩
  · intro i hi j hj h
    rw [mem_range] at hi hj
    have := (p_rank v hv).1
    rcases lt_trichotomy i j with he|he|he
    · exact False.elim ((p_asc (by omega : primeCnt u+i < primeCnt u+j) (by omega)).ne h)
    · exact he
    · exact False.elim ((p_asc (by omega : primeCnt u+j < primeCnt u+i) (by omega)).ne h.symm)
  · intro d hd
    rw [mem_filter,mem_Ioc] at hd
    obtain ⟨i,hi,rfl⟩ := p_all (hd.1.2.trans hv) hd.2
    have he : ¬i < primeCnt u := fun h => hd.1.1.not_ge ((rank_iff _ _ hu hi).mp h)
    have hl := (rank_iff _ _ hv hi).mpr hd.1.2
    exact ⟨i-primeCnt u,mem_range.mpr (by omega),by rw [Nat.add_sub_of_le (by omega)]⟩
  · intro j _; rfl

end GridCounter

namespace GridCounter

open Finset

lemma Wpos : 0 < W := by decide
lemma wzero : (W : R) = 0 := ZMod.natCast_self W

lemma cast_mod (x : ℕ) : ((x % W : ℕ) : R) = (x:R) := by
  calc
    _ = ((x % W + W * (x/W) : ℕ) : R) := by push_cast;rw [wzero];ring
    _ = _ := by rw [Nat.mod_add_div]

lemma cast_diff (x y : ℕ) : (diff x y : R) = x - (y:R) := by
  change (((x + W - y%W) % W : ℕ) : R) = _
  rw [cast_mod, Nat.cast_sub ((Nat.mod_lt _ Wpos).le.trans (Nat.le_add_left _ _)), Nat.cast_add,
    wzero, add_zero, cast_mod]

lemma cast_prod (x y : ℕ) : (prod x y : R) = (x:R) * y := by
  change (((x*y)%W : ℕ) : R) = _
  rw [cast_mod,Nat.cast_mul]

lemma cast_plus (x y : ℕ) : (plus x y : R) = (x:R) + y := by
  change (((x+y)%W : ℕ) : R) = _
  rw [cast_mod,Nat.cast_add]

def chiAt (i : ℕ) := Nat.land W (Nat.shiftRight chiTab (Nat.mul 104 i))

lemma chi_info (x : ℕ) (hx : ¬ 2 ∣ x) : chi x < W ∧ (chi x : R) = wt x := by
  change chiAt (x/2 &&& 3) < W ∧ (chiAt (x/2 &&& 3) : R) = _
  rw [show (3:ℕ) = 2^2-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have e : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rcases e with e|e|e|e
  · rw [show x/2%(2^2) = 0 by omega, show chiAt 0 = 1 by decide +kernel]
    exact ⟨by decide, by simp [wt,e]⟩
  · rw [show x/2%(2^2) = 1 by omega, show chiAt 1 = lam by decide +kernel]
    exact ⟨by decide, by simp [wt,e]⟩
  · rw [show x/2%(2^2) = 2 by omega, show chiAt 2 = W-1 by decide +kernel]
    refine ⟨by decide,?_⟩
    rw [Nat.cast_sub (by decide : 1 ≤ W),wzero]; simp [wt,e]
  · rw [show x/2%(2^2) = 3 by omega, show chiAt 3 = W-lam by decide +kernel]
    refine ⟨by decide,?_⟩
    rw [Nat.cast_sub (by decide : lam ≤ W),wzero]; simp [wt,e]

lemma odds (u v : ℕ) (g : ℕ → R) (he : ∀ d ∈ Ioc u v, 2 ∣ d → g d = 0) :
    (∑ d ∈ Ioc u v, g d) =
      ∑ j ∈ range (oddIdx v - oddIdx u), g (2*(oddIdx u+j)+1) := by
  have h : (∑ d ∈ Ioc u v, g d) = ∑ d ∈ Ioc u v, if ¬2 ∣ d then g d else 0 := by
    apply sum_congr rfl
    intro d hd
    split
    · rfl
    · exact he d hd (not_not.mp ‹_›)
  rw [h, ← sum_filter]
  simp only [oddIdx_eq]
  symm
  apply sum_bij (fun j _ => 2*((u+1)/2+j)+1)
  · intro j hj
    rw [mem_range] at hj
    rw [mem_filter,mem_Ioc]
    omega
  · intro i _ j _ h; omega
  · intro d hd
    rw [mem_filter,mem_Ioc] at hd
    exact ⟨d/2-(u+1)/2,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

def word (b d : ℕ) : R := if 2 ∣ d then 0 else (bit b (d/2) : R) * wt d

lemma word_odd (b j : ℕ) : word b (2*j+1) = bitWt b j := by
  rw [word,if_neg (by omega),show (2*j+1)/2 = j by omega]
  rfl

lemma wei_eq (b t : ℕ) (ht : t ≤ Y0) :
    (wei b t : R) = ∑ d ∈ Ioc 0 t, word b d := by
  rw [wei,r_eq b 8736 _ (by decide) (by decide) (by rw [oddIdx_eq];rw [Y_eq] at ht;omega),
    odds _ _ _ (fun d _ he => by rw [word,if_pos he])]
  simp [bitsum, word_odd, show oddIdx 0 = 0 by rfl]

lemma wei_seg (b u v : ℕ) (hu : u ≤ v) (hv : v ≤ Y0) :
    (wei b v : R) - wei b u = ∑ d ∈ Ioc u v, word b d := by
  rw [wei_eq _ _ hv, wei_eq _ _ (hu.trans hv), ← intervals (Nat.zero_le u) hu, add_sub_cancel_left]

lemma pMask_val (d : ℕ) (hd : d ≤ Y0) : word pMask d = pw d := by
  by_cases he : 2 ∣ d
  · rw [word,if_pos he,pw,if_neg (fun h => op_not_two h he)]
  have h := prime_mask (d/2) (by omega)
  rw [show 2*(d/2)+1 = d by omega] at h
  simp [word,he,bit,h,pw]

lemma wei_prime (t : ℕ) (ht : t ≤ Y0) : (wei pMask t : R) = P t := by
  rw [wei_eq _ _ ht,P]
  exact sum_congr rfl (fun d hd => pMask_val d ((mem_Ioc.mp hd).2.trans ht))

end GridCounter

namespace GridCounter

open Finset

def eRow (i : ℕ) := if i = 0 then em0 else em (i-1)
def oRow (i : ℕ) := if i = 0 then om0 else om (i-1)
def mob (E O d : ℕ) : R := word E d - word O d

def moveCell (i j : ℕ) : Bool :=
  let p := primeAt i
  let t := Nat.div (Nat.mul p (Nat.add (Nat.mul 2 j) 1)) 2
  (! btest (em i) t && ! btest (om i) t &&
    (btest (eRow i) t == btest (om i) j) &&
    (btest (oRow i) t == btest (em i) j))

def moveTest (i : ℕ) : Bool :=
  let p := primeAt i
  let b := goodBits (mask p 8719 0) 8719
  (Nat.beq (Nat.land (em i) (om i)) 0 &&
    Nat.beq (Nat.land (eRow i) b) (Nat.land (em i) b) &&
    Nat.beq (Nat.land (oRow i) b) (Nat.land (om i) b) &&
    allN (oddIdx (Nat.div Y0 p)) (moveCell i))

lemma moveCheck : allN 31 moveTest = true := by decide +kernel

lemma move_info (i : ℕ) (hi : i < 31) :
    let b := goodBits (mask (primeAt i) 8719 0) 8719
    em i &&& om i = 0 ∧ eRow i &&& b = em i &&& b ∧ oRow i &&& b = om i &&& b ∧
      allN (oddIdx (Y0/primeAt i)) (moveCell i) = true := by
  have h := allN_get moveCheck i hi
  simp only [moveTest, Bool.and_eq_true,Nat.beq_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

lemma disjointEO (i : ℕ) (hi : i < 31) (j : ℕ) :
    ¬ ((em i).testBit j = true ∧ (om i).testBit j = true) := by
  have h := congrArg (fun a : ℕ => a.testBit j) (move_info i hi).1
  simp only [Nat.testBit_and] at h
  rintro ⟨h1,h2⟩
  simp [h1,h2] at h

lemma mob_even (E O d : ℕ) (he : 2 ∣ d) : mob E O d = 0 := by
  simp [mob,word,he]

lemma move_link (i : ℕ) (hi : i < 31) :
    link (primeAt i) (mob (eRow i) (oRow i)) (mob (em i) (om i)) := by
  intro m hm
  obtain ⟨_,hm⟩ := mem_Ioc.mp hm
  let p := primeAt i
  have hp : op p := (p_info i (by omega)).2.2
  have hp' := hp.2
  obtain ⟨_,h1,h2,h3⟩ := move_info i hi
  change mob _ _ m = _ - if p ∣ m then wt p * mob (em i) (om i) (m/p) else 0
  by_cases he : 2 ∣ m
  · rw [mob_even _ _ _ he,mob_even _ _ _ he]
    split
    · next h =>
      have hh := Nat.mul_div_cancel' h
      have hd : 2 ∣ m/p := (Nat.prime_two.dvd_mul.mp (show 2 ∣ p*(m/p) by rwa [hh])).resolve_left
        (op_not_two hp)
      rw [mob_even _ _ _ hd,mul_zero,sub_zero]
    · rw [sub_zero]
  by_cases hd : p ∣ m
  · have hx : p*(m/p) = m := Nat.mul_div_cancel' hd
    have he' : ¬2 ∣ m/p := fun h => he (by rw [← hx]; exact dvd_mul_of_dvd_right h _)
    have hu : m/p ≤ Y0/p := Nat.div_le_div_right hm
    have h := allN_get h3 (m/p/2) (by rw [oddIdx_eq];change _ < (Y0/p+1)/2;omega)
    let t := p*(2*(m/p/2)+1)/2
    change (!btest (em i) t && !btest (om i) t &&
      (btest (eRow i) t == btest (om i) (m/p/2)) &&
      (btest (oRow i) t == btest (em i) (m/p/2))) = true at h
    have ht : t = m/2 := by unfold t; rw [show 2*(m/p/2)+1 = m/p by omega,hx]
    simp only [Bool.and_eq_true,Bool.not_eq_true',btest_eq,beq_iff_eq,ht] at h
    have hw : wt m = wt p * wt (m/p) := by rw [← wt_mul,hx]
    simp only [mob,word,he,he',if_false,if_pos hd,bit,h.1.1.1,h.1.1.2,h.1.2,h.2,
       hw,Bool.false_eq_true]
    push_cast
    ring
  · have hj : m/2 < 8719 := by rw [Y_eq] at hm;omega
    have hb : (goodBits (mask (primeAt i) 8719 0) 8719).testBit (m/2) = true := by
      rw [good_bit _ _ _ hj, mask_bit hp _ _ _ hj,zero_add,show 2*(m/2)+1 = m by omega]
      exact hd
    have hx := congrArg (fun a : ℕ => a.testBit (m/2)) h1
    have hy := congrArg (fun a : ℕ => a.testBit (m/2)) h2
    simp only [Nat.testBit_and,hb,Bool.and_true] at hx hy
    simp [mob,word,bit,hx,hy,hd]

end GridCounter

namespace GridCounter

open Finset

def hiMob (i d : ℕ) : R :=
  if d = 1 then 1 else if primeAt i ≤ d then -pw d else 0

def coeff (i d : ℕ) : R :=
  if i < 31 then mob (eRow i) (oRow i) d else hiMob i d

lemma em_last : em 30 = 1 := by decide +kernel
lemma om_last : om 30 = pMask &&& goodBits (n1 68) 8719 := by decide +kernel

lemma terminal_masks (d : ℕ) (hd : d ≤ Y0) : mob (em 30) (om 30) d = hiMob 31 d := by
  by_cases he : 2 ∣ d
  · rw [mob_even _ _ d he,hiMob,if_neg (by omega)]
    simp [pw,show ¬ op d from fun h => op_not_two h he]
  have hm : (om 30).testBit (d/2) = true ↔ op d ∧ 137 ≤ d := by
    have h := prime_mask (d/2) (by omega)
    rw [show 2*(d/2)+1 = d by omega] at h
    rw [om_last,Nat.testBit_and,Bool.and_eq_true,h,
      good_bit _ _ _ (by rw [Y_eq] at hd;omega),n1_eq,Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq]
    exact and_congr_right (fun _ => by omega)
  have hh : (em 30).testBit (d/2) = true ↔ d = 1 := by
    rw [em_last,show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,decide_eq_true_eq]
    omega
  by_cases h : d = 1
  · simp only [mob,word,he,if_false,bit,hh,hm,hiMob]
    subst d; simp [wt]
  simp only [mob,word,he,if_false,bit,hh,hm,h,Nat.cast_zero,zero_mul,zero_sub,
    hiMob,shrP,pw]
  split_ifs <;> simp_all

lemma coeff_low (i : ℕ) (hi : i < 31) (d : ℕ) (hd : d ≤ Y0) :
    coeff (i+1) d = mob (em i) (om i) d := by
  rcases lt_or_eq_of_le (show i+1 ≤ 31 by omega) with h|h
  · simp [coeff,h,eRow,oRow]
  rw [show i = 30 by omega]
  exact (terminal_masks d hd).symm

lemma hi_succ (i : ℕ) (hi : i < 2004) (d : ℕ) :
    hiMob (i+1) d = if d=1 then 1 else if primeAt i < d then -pw d else 0 := by
  unfold hiMob
  have h := consec i hi
  by_cases he : d=1
  · simp [he]
  rw [if_neg he,if_neg he]
  by_cases hp : op d
  · have hiff : primeAt (i+1) ≤ d ↔ primeAt i < d := by
      refine ⟨fun hl => h.2.1.trans_le hl,fun hl => ?_⟩
      by_contra! he'
      exact h.2.2 d hl he' hp.1
    simp [hiff]
  simp [pw,hp]

lemma coeff_high (i : ℕ) (h : 31 ≤ i) (hi : i < 2004) (d : ℕ) :
    coeff (i+1) d = if d=1 then 1 else if primeAt i < d then -pw d else 0 := by
  rw [coeff,if_neg (by omega),hi_succ _ hi]

lemma coeff_link (i : ℕ) (hi : i < 2004) : link (primeAt i) (coeff i) (coeff (i+1)) := by
  intro d hd
  obtain ⟨hd0,hu⟩ := mem_Ioc.mp hd
  by_cases h : i < 31
  · rw [coeff_low i h d hu,coeff_low i h _ ((Nat.div_le_self d _).trans hu),coeff,if_pos h]
    exact move_link i h d hd
  have h31 : 31 ≤ i := by omega
  have h0 := p_le h31 hi.le
  rw [shrP] at h0
  have hp := (p_info _ hi).2.2
  rw [coeff_high i h31 hi d,coeff_high i h31 hi (d/primeAt i),coeff,if_neg h,hiMob]
  by_cases he : d = primeAt i
  · subst d
    simp [show primeAt i ≠ 1 by omega,pw,hp,Nat.div_self (by omega : 0 < primeAt i)]
  have hiff : primeAt i ≤ d ↔ primeAt i < d := by omega
  rw [if_congr hiff rfl rfl]
  by_cases hdv : primeAt i ∣ d
  · rw [if_pos hdv]
    have hx := Nat.mul_div_cancel' hdv
    have hne : d/primeAt i ≠ 1 := by
      intro ha
      rw [ha,mul_one] at hx
      exact he hx.symm
    have hlo : ¬ primeAt i < d/primeAt i := by
      rw [Y_eq] at hu
      intro hh
      nlinarith
    simp [hne,hlo]
  · rw [if_neg hdv,sub_zero]

lemma coeff_stop (d : ℕ) (hd : d ∈ Ioc 0 Y0) : coeff 2004 d = if d=1 then 1 else 0 := by
  have := (mem_Ioc.mp hd).2
  simp [coeff,hiMob,last,show ¬Y0+1 ≤ d by omega]

lemma F_ie : F X0 (Y0+1) = mass 3 (coeff 0) + ∑ i ∈ range 2004, loss (primeAt i) (coeff (i+1)) :=
  IE 2004 primeAt coeff first last consec coeff_link coeff_stop

end GridCounter

namespace GridCounter

open Finset

def per (s : ℕ) :=
  if s = 0 then 0 else if s ≤ 2 then 1 else if s ≤ 4 then lam+1 else if s ≤ 6 then lam else 0

lemma F3 (n : ℕ) : F n 3 = (per (n%8) : R) := by
  induction n with
  | zero => simp [F,per]
  | succ n ih =>
    have h : F (n+1) 3 = F n 3 + fw 3 (n+1) := by
      have q := intervals (Nat.zero_le n) (Nat.le_succ n) (fw 3)
      rw [show Ioc n (n+1) = {n+1} by ext; simp] at q
      simpa only [F,sum_singleton] using q.symm
    have e : fw 3 (n+1) = wt (n+1) := by
      unfold fw
      split
      · rfl
      next h =>
        have he : 2 ∣ n+1 := by
          by_contra he
          apply h
          intro q hq hp
          rw [show q = 2 by have := hp.two_le; omega]
          exact he
        have ee : (n+1)%8 ≠ 1 ∧ (n+1)%8 ≠ 3 ∧ (n+1)%8 ≠ 5 ∧ (n+1)%8 ≠ 7 := by omega
        simp [wt,ee]
    rw [h,e,ih,wt,show (n+1)%8 = (n%8+1)%8 by omega]
    have hm := Nat.mod_lt n (by decide : 0 < 8)
    generalize n%8 = t at hm ⊢
    interval_cases t <;> norm_num [per]
    ring

def sumN (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i z => Nat.add z (f i)) n

lemma sumN_eq (n : ℕ) (f : ℕ → ℕ) : sumN n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    change sumN n f + f n = _
    rw [ih,sum_range_succ]

lemma sumN_cast (n : ℕ) (f : ℕ → ℕ) : (sumN n f : R) = ∑ i ∈ range n, (f i : R) := by
  rw [sumN_eq,Nat.cast_sum]

def ordinary (j : ℕ) : ℕ :=
  let d := Nat.add (Nat.mul 2 j) 1
  let t := per (Nat.mod (Nat.div X0 d) 8)
  Nat.mul t (diff (if btest em0 j then chi d else 0) (if btest om0 j then chi d else 0))

lemma ordinary_eq (j : ℕ) :
    (ordinary j : R) = coeff 0 (2*j+1) * F (X0/(2*j+1)) 3 := by
  let d := 2*j+1
  change ((per (X0/d%8) * diff (if btest em0 j then chi d else 0)
    (if btest om0 j then chi d else 0) : ℕ) : R) = _
  have he : ¬ 2 ∣ d := by unfold d;omega
  change _ = coeff 0 d * F (X0/d) 3
  rw [Nat.cast_mul,cast_diff,F3,btest_eq,btest_eq,show coeff 0 d = mob em0 om0 d by rfl]
  simp only [mob,word,he,if_false,bit,show d/2 = j by unfold d;omega]
  split_ifs <;> simp [(chi_info d he).2] <;> ring

lemma mass3 : mass 3 (coeff 0) = (sumN 8719 ordinary : R) := by
  unfold mass
  rw [odds,sumN_cast]
  · change (∑ i ∈ range 8719, coeff 0 (2*(0+i)+1) * F (X0/(2*(0+i)+1)) 3) = _
    simp only [zero_add,ordinary_eq]
  intro d _ he
  rw [coeff,if_pos (by decide),mob_even _ _ _ he,zero_mul]

lemma ordinary_check : sumN 8719 ordinary % W = W+31-40*lam := by decide +kernel

lemma ordinary_value : mass 3 (coeff 0) = (31:R) - 40*lam := by
  rw [mass3, ← cast_mod, ordinary_check,Nat.cast_sub (by decide : 40*lam ≤ W+31)]
  push_cast
  rw [wzero,zero_add]

end GridCounter

namespace GridCounter
open Finset

lemma B_eq : B0 = 129280 := rfl

def segment (f : ℕ → R) (lo hi x : ℕ) := ∑ m ∈ Ioc lo (min hi x), f m
def Covers (b lo : ℕ) (f : ℕ → R) : Prop :=
  (∀ d, 2 ∣ d → f d = 0) ∧
  ∀ j < B0, bitWt b j = f (lo + 2*j+1)

lemma segment_full {f : ℕ → R} {lo hi x : ℕ} (h : hi ≤ x) :
    segment f lo hi x = ∑ m ∈ Ioc lo hi, f m := by
  rw [segment,min_eq_left h]

lemma segment_zero {f : ℕ → R} {lo hi x : ℕ} (h : x ≤ lo) :
    segment f lo hi x = 0 := by
  rw [segment,Ioc_eq_empty_of_le ((min_le_right _ _).trans h),sum_empty]

lemma segment_r {b lo hi : ℕ} {f : ℕ → R} (hb : Covers b lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (x : ℕ) (hx : x ≤ hi) :
    (r b (tab B0 b) (oddIdx (x-lo)) : R) = segment f lo hi x := by
  have hv : oddIdx (x-lo) ≤ B0 := by rw [oddIdx_eq];omega
  rw [r_eq _ _ _ (by decide) (by decide) hv, bitsum,segment,min_eq_right hx,
    odds _ _ _ (fun d _ => hb.1 d),show oddIdx x - oddIdx lo = oddIdx (x-lo)
      by simp only [oddIdx_eq];omega]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [hb.2 j (by omega),show 2*(oddIdx lo+j) = lo+2*j by rw [oddIdx_eq];omega]

lemma segment_B {b lo hi : ℕ} {f : ℕ → R} (hb : Covers b lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) :
    (r b (tab B0 b) B0 : R) = ∑ m ∈ Ioc lo hi, f m := by
  have h := segment_r hb he hw hi le_rfl
  rwa [segment_full le_rfl,show oddIdx (hi-lo) = B0 by rw [oddIdx_eq];omega] at h

def dLim (p lo : Nat) := minN Y0 (Nat.div X0 (Nat.mul p (Nat.add lo 1)))
def z (lo p d : Nat) := oddIdx (Nat.sub (Nat.div X0 (Nat.mul p d)) lo)

lemma dLim_iff (p lo d : ℕ) (hp : 0 < p) (hd : 0 < d) (hu : d ≤ Y0) :
    d ≤ dLim p lo ↔ lo < X0 / (p*d) := by
  change d ≤ minN Y0 (X0/(p*(lo+1))) ↔ _
  rw [minN_eq,le_min_iff,and_iff_right hu,Nat.le_div_iff_mul_le (by positivity),
    ← Nat.succ_le_iff,Nat.le_div_iff_mul_le (by positivity),show d*(p*(lo+1)) = (lo+1)*(p*d) by ring]

lemma dLim_le (p lo : ℕ) : dLim p lo ≤ Y0 := by rw [dLim,minN_eq]; exact min_le_left _ _

lemma split_seg (g f : ℕ → R) (lo hi p l : ℕ) (hl : l ≤ Y0) (hp : 0 < p) :
    let u := max l (dLim p hi)
    let v := dLim p lo
    (∑ d ∈ Ioc l Y0, g d * segment f lo hi (X0/(p*d))) =
      (∑ d ∈ Ioc l u, g d) * (∑ m ∈ Ioc lo hi, f m) +
      ∑ d ∈ Ioc u v, g d * segment f lo hi (X0/(p*d)) := by
  let u := max l (dLim p hi)
  let v := dLim p lo
  have hu : u ≤ Y0 := max_le hl (dLim_le _ _)
  have hv : v ≤ Y0 := dLim_le _ _
  have hu1 : l ≤ u := le_max_left _ _
  have sa : Ioc l u = (Ioc l Y0).filter (· ≤ u) := by
    ext; simp only [mem_Ioc,mem_filter]; omega
  have sb : Ioc u v = (Ioc l Y0).filter (fun d => u < d ∧ d ≤ v) := by
    ext; simp only [mem_Ioc,mem_filter]; omega
  dsimp only
  rw [sa,sb,sum_filter,sum_filter,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,hh⟩ := mem_Ioc.mp hd
  by_cases he : d ≤ u
  · have hd' : d ≤ dLim p hi := (le_max_iff.mp he).resolve_left hd.not_ge
    have hx := (dLim_iff p hi d (by omega) (by omega) hh).mp hd'
    rw [if_pos he,if_neg (fun h => he.not_gt h.1),add_zero,segment_full hx.le]
  · have hu' := Nat.lt_of_not_ge he
    by_cases he' : d ≤ v
    · rw [if_neg he,if_pos ⟨hu',he'⟩,zero_mul,zero_add]
    have hx := le_of_not_gt (mt (dLim_iff p lo d (by omega) (by omega) hh).mpr he')
    rw [if_neg he,if_neg (fun h => he' h.2),segment_zero hx,zero_mul,mul_zero,add_zero]

end GridCounter

namespace GridCounter

open Finset

def fullTerm (m t : Nat) := r m t B0
def qVal (m t lo p i : Nat) :=
  let d := primeAt i
  Nat.mul (chi d) (r m t (z lo p d))
def sumQ (m t lo p i k : Nat) : Nat :=
  Nat.rec 0 (fun j s => Nat.add s (qVal m t lo p (Nat.add i j))) k
def large (m t lo hi p : Nat) :=
  let u := maxN p (dLim p hi)
  let v := dLim p lo
  let i := primeCnt u
  let k := Nat.sub (primeCnt v) i
  let a := diff (wei pMask u) (wei pMask p)
  let b := Nat.mul a (fullTerm m t)
  prod (chi p) (Nat.add b (sumQ m t lo p i k))

def largeWork (f : ℕ → R) (lo hi p : ℕ) :=
  wt p * ∑ d ∈ Ioc p Y0, pw d * segment f lo hi (X0/(p*d))

lemma fullTerm_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) :
    (fullTerm m (tab B0 m) : R) = ∑ d ∈ Ioc lo hi, f d := segment_B hb he hw

lemma sumQ_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (p u v : ℕ) (hp : 0 < p)
    (hu : u ≤ Y0) (hv : v ≤ Y0) (hd : dLim p hi ≤ u) :
    (sumQ m (tab B0 m) lo p (primeCnt u) (primeCnt v-primeCnt u) : R) =
      ∑ d ∈ Ioc u v, pw d * segment f lo hi (X0/(p*d)) := by
  let F := fun j => qVal m (tab B0 m) lo p (primeCnt u+j)
  have hs : (∑ d ∈ Ioc u v, pw d * segment f lo hi (X0/(p*d))) =
      ∑ d ∈ Ioc u v, if op d then wt d * segment f lo hi (X0/(p*d)) else 0 := by
    apply sum_congr rfl
    intro d _
    simp [pw,ite_mul]
  change (sumN (primeCnt v-primeCnt u) F : R) = _
  rw [hs,sumN_cast,prime_range _ _ hu hv]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hbound : primeCnt u + j < 2004 := by have := (p_rank v hv).1;omega
  let d := primeAt (primeCnt u+j)
  obtain ⟨hdY,_,hdo⟩ := p_info (primeCnt u+j) hbound
  have hd0 : 0 < d := lt_trans (by decide : 0 < 2) hdo.2
  have hx : X0/(p*d) ≤ hi := by
    by_contra! h
    have h' := (dLim_iff p _ d hp hd0 hdY).mpr h
    have := (rank_iff u _ hu hbound).mpr (h'.trans hd)
    omega
  change ((chi d * r m (tab B0 m) (oddIdx (X0/(p*d)-lo)) : ℕ) : R) = _
  rw [Nat.cast_mul,segment_r hb he hw _ hx,(chi_info d (op_not_two hdo)).2]

lemma large_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (p : ℕ) (hp : op p) (hy : p ≤ Y0) :
    (large m (tab B0 m) lo hi p : R) = largeWork f lo hi p := by
  let u := max p (dLim p hi)
  let v := dLim p lo
  have hu : u ≤ Y0 := max_le hy (dLim_le _ _)
  have hdu : p ≤ u := le_max_left _ _
  have hp' := hp.2
  have h0 : 0 < p := by omega
  have h1 : P u - P p = ∑ d ∈ Ioc p u, pw d := by
    rw [P,P,←intervals (Nat.zero_le p) hdu,add_sub_cancel_left]
  unfold large
  rw [maxN_eq]
  change (prod (chi p) (diff (wei pMask u) (wei pMask p) * fullTerm m (tab B0 m) +
    sumQ m (tab B0 m) lo p (primeCnt u) (primeCnt v - primeCnt u)) : R) = _
  rw [cast_prod, (chi_info p (op_not_two hp)).2,Nat.cast_add,Nat.cast_mul,
      cast_diff,wei_prime _ hu,wei_prime _ hy,h1,fullTerm_eq hb he hw,
      sumQ_eq hb he hw _ _ _ h0 hu (dLim_le _ _) (le_max_right _ _),
      largeWork,split_seg pw f lo hi p p hy h0]

end GridCounter

namespace GridCounter

open Finset

def dVal (m t lo p E O j : Nat) :=
  let d := Nat.add (Nat.mul 2 j) 1
  if btest O j then Nat.mul (chi d) (r m t (z lo p d))
  else if btest E j then Nat.mul (Nat.sub W (chi d)) (r m t (z lo p d))
  else 0
def sumD (m t lo p E O i k : Nat) : Nat :=
  Nat.rec 0 (fun j s => Nat.add s (dVal m t lo p E O (Nat.add i j))) k
def small (m t lo hi p E O : Nat) :=
  let d0 := Nat.div Y0 p
  let u := maxN d0 (dLim p hi)
  let v := dLim p lo
  let i := oddIdx u
  let k := Nat.sub (oddIdx v) i
  let a := diff (diff (wei O u) (wei O d0)) (diff (wei E u) (wei E d0))
  let b := Nat.mul a (fullTerm m t)
  prod (chi p) (Nat.add b (sumD m t lo p E O i k))
def fieldAt (m lo hi i : Nat) :=
  let p := primeAt i
  let t := tab B0 m
  if Nat.blt i shr then small m t lo hi p (em i) (om i)
  else large m t lo hi p

lemma dVal_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (p i j : ℕ) (hi' : i < 31)
    (hx : X0/(p*(2*j+1)) ≤ hi) :
    (dVal m (tab B0 m) lo p (em i) (om i) j : R) =
      -mob (em i) (om i) (2*j+1) * segment f lo hi (X0/(p*(2*j+1))) := by
  let d := 2*j+1
  let t := r m (tab B0 m) (oddIdx (X0/(p*d)-lo))
  have ht : (t : R) = segment f lo hi (X0/(p*d)) := segment_r hb he hw _ hx
  have hdis := disjointEO i hi' j
  have hodd : ¬ 2 ∣ d := by unfold d;omega
  obtain ⟨hw',hc⟩ := chi_info d hodd
  have hh : ((W-chi d : ℕ) : R) = -wt d := by
    rw [Nat.cast_sub hw'.le,wzero,zero_sub,hc]
  change ((if btest (om i) j then chi d*t else if btest (em i) j then (W-chi d)*t else 0 : ℕ) : R) =
    -mob (em i) (om i) d * segment f lo hi (X0/(p*d))
  rw [btest_eq,btest_eq]
  simp only [mob,word,hodd,if_false,bit,show d/2 = j by unfold d;omega]
  by_cases ho : (om i).testBit j = true
  · have hn : ¬(em i).testBit j = true := fun h => hdis ⟨h,ho⟩
    simp only [if_pos ho,if_neg hn,hc,ht,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,one_mul,zero_mul,zero_sub,neg_neg]
  by_cases hn : (em i).testBit j = true
  · simp only [if_neg ho,if_pos hn,Nat.cast_mul,hh,ht,Nat.cast_one,one_mul,Nat.cast_zero,
      zero_mul,sub_zero]
  · simp only [if_neg ho,if_neg hn,Nat.cast_zero,zero_mul,sub_zero,neg_zero]

lemma sumD_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (p i u v : ℕ) (hp : 0 < p)
    (hi' : i < 31) (hv : v ≤ Y0) (hd : dLim p hi ≤ u) :
    (sumD m (tab B0 m) lo p (em i) (om i) (oddIdx u) (oddIdx v-oddIdx u) : R) =
      ∑ d ∈ Ioc u v, -mob (em i) (om i) d * segment f lo hi (X0/(p*d)) := by
  let F := fun j => dVal m (tab B0 m) lo p (em i) (om i) (oddIdx u+j)
  change (sumN (oddIdx v-oddIdx u) F : R) = _
  rw [sumN_cast,odds _ _ _ (fun d _ hd => by rw [mob_even _ _ _ hd,neg_zero,zero_mul])]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have hu : u < 2*(oddIdx u+j)+1 := by rw [oddIdx_eq];omega
  have hy : 2*(oddIdx u+j)+1 ≤ Y0 := by simp only [oddIdx_eq] at hj ⊢;omega
  apply dVal_eq hb he hw _ _ _ hi'
  by_contra! h
  have := (dLim_iff p _ _ hp (by omega) hy).mpr h
  omega

lemma small_eq {m lo hi : ℕ} {f : ℕ → R} (hb : Covers m lo f)
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (p i : ℕ) (hp : op p) (hi' : i < 31) :
    (small m (tab B0 m) lo hi p (em i) (om i) : R) =
      wt p * ∑ d ∈ Ioc (Y0/p) Y0, -mob (em i) (om i) d * segment f lo hi (X0/(p*d)) := by
  let l := Y0/p
  let u := max l (dLim p hi)
  let v := dLim p lo
  have hl : l ≤ Y0 := Nat.div_le_self _ _
  have hu : u ≤ Y0 := max_le hl (dLim_le _ _)
  have hdu : l ≤ u := le_max_left _ _
  have h0 : 0 < p := lt_trans (by decide) hp.2
  have h1 : ((wei (om i) u : R) - wei (om i) l) - (wei (em i) u - (wei (em i) l : R)) =
      ∑ d ∈ Ioc l u, -mob (em i) (om i) d := by
    rw [wei_seg _ _ _ hdu hu,wei_seg _ _ _ hdu hu,←sum_sub_distrib]
    simp [mob]
  simp only [small,maxN_eq]
  change (prod (chi p) (diff (diff (wei (om i) u) (wei (om i) l))
    (diff (wei (em i) u) (wei (em i) l)) * fullTerm m (tab B0 m) +
    sumD m (tab B0 m) lo p (em i) (om i) (oddIdx u) (oddIdx v - oddIdx u)) : R) = _
  rw [cast_prod, (chi_info p (op_not_two hp)).2,Nat.cast_add,Nat.cast_mul,
      cast_diff,cast_diff,cast_diff,h1,fullTerm_eq hb he hw,
      sumD_eq hb he hw _ _ _ _ h0 hi' (dLim_le _ _) (le_max_right _ _),
      split_seg (fun d => -mob (em i) (om i) d) f lo hi p (Y0/p) hl h0]

end GridCounter

namespace GridCounter
open Finset

def field (lo hi i : ℕ) :=
  let p := primeAt i
  wt p * ∑ d ∈ Ioc (Y0/p) Y0,
    -coeff (i+1) d * segment (fw p) lo hi (X0/(p*d))

lemma coeff_large (i : ℕ) (h : 31 ≤ i) (hi : i < 2004) (g : ℕ → R) :
    (∑ d ∈ Ioc (Y0/primeAt i) Y0, -coeff (i+1) d * g d) =
    (∑ d ∈ Ioc (primeAt i) Y0, pw d * g d) := by
  have hp := p_le h hi.le
  rw [shrP] at hp
  have h0 : 0 < primeAt i := by omega
  have h1 : 1 ≤ Y0/primeAt i := (Nat.le_div_iff_mul_le h0).mpr (by simpa using (p_info _ hi).1)
  have hu : Y0/primeAt i < primeAt i := by
    rw [Nat.div_lt_iff_lt_mul h0, Y_eq]; nlinarith
  have hh : Ioc (primeAt i) Y0 = (Ioc (Y0/primeAt i) Y0).filter (primeAt i < ·) := by
    ext; simp only [mem_filter,mem_Ioc]; omega
  rw [hh,sum_filter]
  apply sum_congr rfl
  intro d hd
  have := (mem_Ioc.mp hd).1
  rw [coeff_high _ h hi _,if_neg (by omega)]
  split <;> simp

lemma field_large (lo hi i : ℕ) (h : 31 ≤ i) (hi' : i < 2004) :
    field lo hi i = largeWork (fw (primeAt i)) lo hi (primeAt i) := by
  simp only [field, coeff_large i h hi', largeWork]

lemma field_eq (m lo hi i : ℕ) (hb : Covers m lo (fw (primeAt i)))
    (he : 2 ∣ lo) (hw : hi = lo + 2*B0) (hi' : i < 2004) :
    (fieldAt m lo hi i : R) = field lo hi i := by
  obtain ⟨hy,_,hp⟩ := p_info _ hi'
  simp only [fieldAt, Nat.blt_eq,shr_eq]
  split
  · next h =>
    rw [small_eq hb he hw _ _ hp h]
    unfold field
    apply congrArg (fun t : R => wt (primeAt i) * t)
    apply sum_congr rfl
    intro d hd
    rw [coeff_low _ h _ (mem_Ioc.mp hd).2]
  · next h => rw [field_large _ _ _ (le_of_not_gt h) hi',large_eq hb he hw _ hp hy]

lemma field_skip (lo hi i : ℕ) (h : 31 ≤ i) (hi' : i < 2004)
    (hx : X0 < (primeAt i)^2 * (lo+1)) : field lo hi i = 0 := by
  rw [field_large lo hi i h hi',largeWork]
  have hz : (∑ d ∈ Ioc (primeAt i) Y0, pw d * segment (fw (primeAt i)) lo hi (X0/(primeAt i*d))) = 0 := by
    apply sum_eq_zero
    intro d hd
    obtain ⟨hd,_⟩ := mem_Ioc.mp hd
    have hp := (p_info i hi').2.2.2
    have hd0 : 0 < primeAt i*d := Nat.mul_pos (by omega) (by omega)
    have hh : X0/(primeAt i*d) ≤ lo := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hd0).mpr
      rw [mul_comm (lo+1)]
      exact lt_of_lt_of_le hx (Nat.mul_le_mul_right _ (by rw [sq];exact Nat.mul_le_mul_left _ hd.le))
    rw [segment_zero hh,mul_zero]
  rw [hz,mul_zero]

lemma field_step (lo hi i : ℕ) (h : lo ≤ hi) : field 0 lo i + field lo hi i = field 0 hi i := by
  unfold field
  dsimp only
  rw [← mul_add, ← sum_add_distrib]
  apply congrArg
  apply sum_congr rfl
  intro d _
  rw [←mul_add]
  apply congrArg
  let x := X0/(primeAt i*d)
  change segment _ 0 lo x + segment _ lo hi x = segment _ 0 hi x
  by_cases he : x ≤ lo
  · rw [segment_zero he,add_zero,segment,segment,min_eq_right he,min_eq_right (he.trans h)]
  · rw [segment_full (le_of_not_ge he),segment,segment]
    exact intervals (Nat.zero_le _) (le_min h (le_of_not_ge he)) _

lemma field_done (t i : ℕ) (h : X0/(Y0+1) ≤ t) (hi : i < 2004) :
    field 0 t i = loss (primeAt i) (coeff (i+1)) := by
  unfold field loss
  dsimp only
  rw [neg_mul,←mul_neg,←sum_neg_distrib]
  apply congrArg
  apply sum_congr rfl
  intro d hd
  have hp : 0 < primeAt i := lt_trans (by decide) (p_info i hi).2.2.2
  have hu := (Nat.div_lt_iff_lt_mul hp).mp (mem_Ioc.mp hd).1
  have hx : X0/(d*primeAt i) ≤ t := le_trans (Nat.div_le_div_left (by omega : Y0+1 ≤ d*primeAt i) (by omega)) h
  rw [neg_mul,branch,mul_comm (primeAt i) d,segment,min_eq_right hx,F]

end GridCounter

namespace GridCounter

open Finset

def SState (n off i x : ℕ) : Prop :=
  ∀ j < n, (goodBits x n).testBit j = true ↔ rough (primeAt i) (2*(off+j)+1)

lemma initial (n off : ℕ) : SState n off 0 0 := by
  intro j hj
  rw [good_bit _ _ _ hj,first]
  simp only [Nat.zero_testBit,Bool.false_eq_true,not_false_eq_true,true_iff]
  intro q hq hp
  rw [show q = 2 by have := hp.two_le;omega]
  omega

lemma advance (n off i x : ℕ) (h : SState n off i x) (hi : i < 2004) :
    SState n off (i+1) (addP n off x i) := by
  intro j hj
  have hm := h j hj
  rw [good_bit _ _ _ hj] at hm
  rw [good_bit _ _ _ hj,addP_bit _ _ _ _ _ (p_info i hi).2.2 hj,not_or,hm]
  obtain ⟨hp,hl,hg⟩ := consec i hi
  constructor
  · rintro ⟨ha,hn⟩ q hq hqp
    rcases lt_trichotomy q (primeAt i) with eh|eh|eh
    · exact ha q eh hqp
    · subst q; exact hn
    · exact False.elim (hg q eh hq hqp)
  · intro ha
    exact ⟨fun q hq => ha q (hq.trans hl),ha _ hl hp⟩

lemma sieve_state (n off i x k : ℕ) (h : SState n off i x) (hi : i+k ≤ 2004) :
    SState n off (i+k) (sieve x n off i k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact advance n off (i+k) _ (ih (by omega)) (by omega)

lemma bitCover (b off : ℕ) (f : ℕ → R) (Q : ℕ → Prop) [DecidablePred Q] (ho : 4 ∣ off)
    (he : ∀ d, 2 ∣ d → f d = 0)
    (hf : ∀ d, f d = if Q d then wt d else 0)
    (hb : ∀ j < B0, b.testBit j = true ↔ Q (2*(off+j)+1)) :
    Covers b (2*off) f := by
  refine ⟨he,?_⟩
  intro j hj
  have hw : wt (2*(off+j)+1) = wt (2*j+1) := by
    unfold wt
    rw [show (2*(off+j)+1)%8 = (2*j+1)%8 by omega]
  rw [←mul_add,hf,hw,bitWt,bit]
  by_cases h : b.testBit j = true
  · rw [if_pos h,if_pos ((hb _ hj).mp h),Nat.cast_one,one_mul]
  · rw [if_neg h,if_neg (mt (hb _ hj).mpr h),Nat.cast_zero,zero_mul]

lemma p2 (i : ℕ) (hi : i ≤ 2004) : 2 < primeAt i := by
  have h := p_le (Nat.zero_le _) hi
  rwa [first] at h

lemma roughCover (off i x : ℕ) (ho : 4 ∣ off) (h : SState B0 off i x) (hi : i ≤ 2004) :
    Covers (goodBits x B0) (2*off) (fw (primeAt i)) := by
  refine bitCover _ _ _ (rough (primeAt i)) ho ?_ (fun _ => rfl) h
  intro d hd
  rw [fw,if_neg (fun he => he 2 (p2 i hi) Nat.prime_two hd)]

lemma pMask_all (j : ℕ) :
    pMask.testBit j = true ↔ op (2*j+1) ∧ 2*j+1 ≤ Y0 := by
  by_cases hj : 2*j+1 ≤ Y0
  · rw [prime_mask j hj,and_iff_left hj]
  have hm : pMask = pMask &&& n1 8719 := by decide +kernel
  conv_lhs => lhs; rw [hm]
  rw [Nat.testBit_and,n1_eq,Nat.testBit_two_pow_sub_one]
  simp [hj,show ¬j < 8719 by rw [Y_eq] at hj;omega]

def repair (off f : ℕ) := if Nat.beq off 0 then Nat.lor (Nat.xor f 1) pMask else f

lemma sieve_prime (n off i x j : ℕ) (h : SState n off i x) (hi : i ≤ 2004)
    (hj : j < n) (hb : 2*(off+j)+1 < (primeAt i)^2) (hl : Y0 < 2*(off+j)+1) :
    (goodBits x n).testBit j = true ↔ op (2*(off+j)+1) := by
  have ht := p_le hi le_rfl
  rw [last] at ht
  rw [h j hj,rough_small (by omega) hb,op]
  rw [Y_eq] at ht hl
  have ht1 : 2*(off+j)+1 ≠ 1 := by omega
  simp only [ht1,false_or,true_and,and_true,show primeAt i ≤ 2*(off+j)+1 by omega,show 2 < 2*(off+j)+1 by omega]

lemma primeCover (off i x : ℕ) (ho : 4 ∣ off) (h : SState B0 off i x) (hi : i ≤ 2004)
    (hb : 2*off + 2*B0 < (primeAt i)^2) (hl : off = 0 ∨ Y0 < 2*off) :
    Covers (repair off (goodBits x B0)) (2*off) pw := by
  refine bitCover _ _ _ op ho ?_ (fun _ => rfl) ?_
  · intro d hd
    rw [pw,if_neg (fun he => op_not_two he hd)]
  intro j hj
  simp only [repair,Nat.beq_eq]
  rcases hl with h0|h0
  · subst off
    rw [if_pos rfl]
    change (((goodBits x B0 ^^^ 1) ||| pMask).testBit j = true) ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,pMask_all,Nat.testBit_xor,
      show (1:ℕ) = 2^0 by decide,Nat.testBit_two_pow,zero_add]
    by_cases hz : j = 0
    · subst j
      have hs := h 0 hj
      have hg : (goodBits x B0).testBit 0 = true :=
        hs.mpr (fun q _ hq hd => hq.ne_one (Nat.eq_one_of_dvd_one hd))
      simp [hg,op]
    have hm := h j hj
    rw [zero_add,rough_small (by omega) (by omega)] at hm
    have ht := p_le hi le_rfl
    rw [last] at ht
    simp only [hz,eq_comm (a := 0) (b := j),decide_false,Bool.xor_false,hm,op]
    by_cases hp : (2*j+1).Prime <;> simp [hp] <;> omega
  · rw [if_neg (by omega : off ≠ 0)]
    exact sieve_prime B0 off i x j h hi hj (by omega) (by omega)

end GridCounter

namespace GridCounter

def pLim (lo : Nat) := maxN Y0 (minN L0 (Nat.div X0 (Nat.add lo 1)))
def count3 (u v : Nat) := Nat.sub (oddIdx v) (oddIdx u)
def atIndex (off j : Nat) := Nat.add 1 (Nat.mul 2 (Nat.add off j))
def pVal (m t lo off b i : Nat) :=
  if btest b i then
    let p := atIndex off i
    let w0 := chi p
    let z0 := oddIdx (Nat.sub (Nat.div X0 p) lo)
    Nat.add (Nat.shiftLeft 1 400) (Nat.add (Nat.shiftLeft w0 250) (Nat.mul w0 (r m t z0)))
  else 0
def sumPpart (m t lo off b i k : Nat) : Nat :=
  let start := Nat.mul i 256
  let q := Nat.shiftRight b start
  let a := Nat.add off start
  Nat.rec 0 (fun j s => Nat.add s (pVal m t lo a q j)) k
def sumP (m t lo off b k : Nat) : Nat :=
  let chunks := Nat.div k 256
  Nat.add (Nat.rec 0 (fun i s => Nat.add s (sumPpart m t lo off b i 256)) chunks)
    (sumPpart m t lo off b chunks (Nat.mod k 256))
def terminal (lo hi m : Nat) :=
  let t := tab B0 m
  let u := pLim hi
  let v := pLim lo
  let k := count3 u v
  let off := oddIdx u
  let b := goodBits (sieve 0 k off 0 kZ) k
  let h := sumP m t lo off b k
  let w0 := Nat.mod (Nat.land h (n1 250)) W
  let c := Nat.shiftRight h 400
  let g := Nat.mod (Nat.land (Nat.shiftRight h 250) (n1 150)) W
  let s := Nat.mod (fullTerm m t) W
  Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft (Nat.add (Nat.shiftLeft c 104) g) 104) s) 104) w0
def sweep (lo hi off endN : Nat) : Nat → Nat → Nat → Nat
  | 0, i, x =>
    let f := goodBits (sieve x B0 off i (Nat.sub endN i)) B0
    let m := repair off f
    terminal lo hi m
  | k+1, i, x =>
    let v := fieldAt (goodBits x B0) lo hi i
    let y := sweep lo hi off endN k (Nat.add i 1) (addP B0 off x i)
    Nat.add (Nat.shiftLeft v 350) y
def score (j a e : Nat) :=
  let off := Nat.mul B0 j
  let lo := Nat.mul 2 off
  let hi := Nat.add lo (Nat.mul 2 B0)
  sweep lo hi off e a 0 0

end GridCounter

namespace GridCounter

open Finset

lemma pl_eq (lo : ℕ) : pLim lo = max Y0 (min L0 (X0/(lo+1))) := by
  rw [pLim,maxN_eq,minN_eq];rfl

lemma pl_low (lo : ℕ) : Y0 ≤ pLim lo := by rw [pl_eq];exact le_max_left _ _
lemma pl_high (lo : ℕ) : pLim lo ≤ L0 := by
  rw [pl_eq]
  exact max_le (by decide) (min_le_left _ _)

lemma pl_anti {lo hi : ℕ} (h : lo ≤ hi) : pLim hi ≤ pLim lo := by
  rw [pl_eq,pl_eq]
  exact max_le_max le_rfl (min_le_min le_rfl (Nat.div_le_div_left (by omega) (by omega)))

lemma pl_iff (lo p : ℕ) (hp : Y0 < p) (hu : p ≤ L0) :
    p ≤ pLim lo ↔ lo < X0/p := by
  rw [pl_eq,le_max_iff,or_iff_right hp.not_ge,le_min_iff,and_iff_right hu,
    Nat.le_div_iff_mul_le (by omega),← Nat.succ_le_iff, Nat.le_div_iff_mul_le (by omega),
    mul_comm]

lemma count_eq (u v : ℕ) : count3 u v = oddIdx v - oddIdx u := rfl

lemma idx_eq (off i : ℕ) : atIndex off i = 2*(off+i)+1 := Nat.add_comm _ _

def pBits (u v : ℕ) :=
  let k := count3 u v
  goodBits (sieve 0 k (oddIdx u) 0 kZ) k

lemma pbits_eq (u v j : ℕ) (hu : Y0 ≤ u) (hv : v ≤ L0) (hj : j < count3 u v) :
    btest (pBits u v) j = true ↔ op (2*(oddIdx u+j)+1) := by
  rw [btest_eq]
  have hs := sieve_state _ _ 0 0 kZ (initial (count3 u v) (oddIdx u)) (by decide)
  apply sieve_prime _ _ _ _ j hs (by decide) hj
  · rw [zero_add,kZ_eq,kZP]
    rw [count_eq,oddIdx_eq,oddIdx_eq] at hj
    rw [oddIdx_eq]
    have h : L0 < 1523^2 := by decide
    omega
  · rw [oddIdx_eq]; omega

lemma pval_shift (m t lo off b i j : ℕ) :
    pVal m t lo (off+i) (b >>> i) j = pVal m t lo off b (i+j) := by
  simp only [pVal,btest_eq,Nat.testBit_shiftRight,idx_eq,add_assoc]

lemma sumPpart_eq (m t lo off b i k : ℕ) :
    sumPpart m t lo off b i k = ∑ j ∈ range k, pVal m t lo off b (i*256+j) := by
  change sumN k (fun j => pVal m t lo (off+i*256) (b >>> (i*256)) j) = _
  rw [sumN_eq]
  exact sum_congr rfl (fun _ _ => pval_shift _ _ _ _ _ _ _)

lemma sumP_eq (m t lo off b k : ℕ) :
    sumP m t lo off b k = ∑ j ∈ range k, pVal m t lo off b j := by
  have hh (a : ℕ) : (∑ i ∈ range a, sumPpart m t lo off b i 256) =
      ∑ j ∈ range (a*256), pVal m t lo off b j := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ,ih,sumPpart_eq,Nat.succ_mul,sum_range_add]
  change sumN (k/256) (fun i => sumPpart m t lo off b i 256) +
    sumPpart m t lo off b (k/256) (k%256) = _
  rw [sumN_eq,hh,sumPpart_eq,←sum_range_add,show k/256*256+k%256 = k by omega]

lemma r_bound (x t k : ℕ) : r x t k < 2^105 := by
  let l := k/32*32
  let u := (x >>> l) &&& n1 (k%32)
  let y := t >>> l
  have h (z : ℕ) : subcnt z ≤ 22 := by
    change 8 + lane z - lane (z >>> 2) ≤ 22
    have hh : lane z < 15 := Nat.mod_lt _ (by decide)
    omega
  change W + ((y &&& 65535) + subcnt u + lam * (((y >>> 16) &&& 65535) + subcnt (u >>> 1))) -
    (lam+1)*(l/4+8) < _
  have := h u
  have := h (u >>> 1)
  have h1 : y &&& 65535 ≤ 65535 := Nat.and_le_right
  have h2 : (y >>> 16) &&& 65535 ≤ 65535 := Nat.and_le_right
  unfold W lam
  omega

end GridCounter

namespace GridCounter

open Finset

def Packet (n h : ℕ) (c g v : R) : Prop :=
  ∃ C G V : ℕ, C ≤ n ∧ G ≤ n*2^104 ∧ V ≤ n*2^209 ∧
    h = C*2^400 + (G*2^250 + V) ∧ (C:R) = c ∧ (G:R) = g ∧ (V:R) = v

lemma packet_zero (n : ℕ) : Packet n 0 0 0 0 := by
  exact ⟨0,0,0,by simp⟩

lemma packet_add {n m x y : ℕ} {a b c d e f : R} (hx : Packet n x a b c) (hy : Packet m y d e f) :
    Packet (n+m) (x+y) (a+d) (b+e) (c+f) := by
  obtain ⟨C,G,V,hc,hg,hv,rfl,rfl,rfl,rfl⟩ := hx
  obtain ⟨C',G',V',hc',hg',hv',rfl,rfl,rfl,rfl⟩ := hy
  refine ⟨C+C',G+G',V+V',Nat.add_le_add hc hc',?_,?_,?_,Nat.cast_add _ _,Nat.cast_add _ _,Nat.cast_add _ _⟩
  · rw [add_mul];exact Nat.add_le_add hg hg'
  · rw [add_mul];exact Nat.add_le_add hv hv'
  · ring

lemma packet_sum (k : ℕ) (f : ℕ → ℕ) (a b c : ℕ → R)
    (h : ∀ j < k, Packet 1 (f j) (a j) (b j) (c j)) :
    Packet k (∑ j ∈ range k, f j) (∑ j ∈ range k, a j)
      (∑ j ∈ range k, b j) (∑ j ∈ range k, c j) := by
  induction k with
  | zero => simpa using packet_zero 0
  | succ k ih =>
    simp only [sum_range_succ]
    exact packet_add (ih (fun j hj => h _ (by omega))) (h k (by omega))

lemma pcell {m lo hi : ℕ} (hb : Covers m lo pw) (he : 2 ∣ lo) (hw : hi = lo + 2*B0)
    (j : ℕ) (hj : j < count3 (pLim hi) (pLim lo)) :
    let u := pLim hi
    let v := pLim lo
    let p := 2*(oddIdx u+j)+1
    Packet 1 (pVal m (tab B0 m) lo (oddIdx u) (pBits u v) j)
      (pc p) (pw p) (pw p * segment pw lo hi (X0/p)) := by
  let u := pLim hi
  let v := pLim lo
  let p := 2*(oddIdx u+j)+1
  have hu := pl_low hi
  have hv := pl_high lo
  change j < count3 u v at hj
  have hlo : u < p := by unfold p;rw [oddIdx_eq];omega
  have hhi : p ≤ v := by
    unfold p
    simp only [count_eq,oddIdx_eq] at hj ⊢
    omega
  have hz : X0/p ≤ hi := by
    by_contra! h
    exact hlo.not_ge ((pl_iff hi p (hu.trans_lt hlo) (hhi.trans hv)).mpr h)
  change Packet 1 (pVal m (tab B0 m) lo (oddIdx u) (pBits u v) j)
    (pc p) (pw p) (pw p * segment pw lo hi (X0/p))
  simp only [pVal,idx_eq,pbits_eq u v j hu hv hj]
  by_cases hp : op p
  · rw [if_pos hp,pc,pw,if_pos hp,if_pos hp]
    let z := r m (tab B0 m) (oddIdx (X0/p-lo))
    have hl : chi p ≤ 2^104 := (chi_info p (op_not_two hp)).1.le.trans (by decide)
    have ht : (z : R) = segment pw lo hi (X0/p) := segment_r hb he hw _ hz
    refine ⟨1,chi p,chi p*z,le_rfl,by simpa only [one_mul] using hl,?_,?_,Nat.cast_one,
      (chi_info p (op_not_two hp)).2,?_⟩
    · rw [one_mul,show (209:ℕ) = 104+105 by decide,pow_add]
      exact Nat.mul_le_mul hl (r_bound _ _ _).le
    · change (1 <<< 400) + ((chi p <<< 250) + chi p*z) = _
      simp only [Nat.shiftLeft_eq]
    · rw [Nat.cast_mul,(chi_info p (op_not_two hp)).2,ht]
  · rw [if_neg hp,pc,pw,if_neg hp,if_neg hp,zero_mul]
    exact packet_zero 1

end GridCounter

namespace GridCounter

open Finset
def partialP (lo hi p : ℕ) := pw p * segment pw lo hi (X0/p)
def Jseg (u v : ℕ) := ∑ p ∈ Ioc u v, pw p

lemma partial_eq (lo hi u v : ℕ) (hu : u = pLim hi) (hv : v = pLim lo) :
    (∑ p ∈ Ioc u v, partialP lo hi p) = semis u v - P lo * Jseg u v := by
  rw [semis,Jseg,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hh,hl⟩ := mem_Ioc.mp hp
  rw [hu] at hh
  rw [hv] at hl
  have hx := (pl_low hi).trans_lt hh
  have hy := hl.trans (pl_high lo)
  have hx' := (pl_iff lo p hx hy).mp hl
  have hy' : X0/p ≤ hi := le_of_not_gt (mt (pl_iff hi p hx hy).mpr hh.not_ge)
  rw [partialP,segment,min_eq_right hy',largeP,P_sum _ _ hx'.le]
  ring

def joinP (m lo u v : ℕ) :=
  sumP m (tab B0 m) lo (oddIdx u) (pBits u v) (count3 u v)

lemma packet_all {m lo hi : ℕ} (hb : Covers m lo pw) (he : 2 ∣ lo) (hw : hi = lo + 2*B0)
    (u v : ℕ) (hu : u = pLim hi) (hv : v = pLim lo) :
    Packet (count3 u v) (joinP m lo u v) (Nlarge u v) (Jseg u v)
      (semis u v - P lo * Jseg u v) := by
  rw [← partial_eq _ _ _ _ hu hv,joinP,sumP_eq,Nlarge,Jseg,
    odds _ _ pc (fun d _ h => by rw [pc,if_neg (fun ho => op_not_two ho h)]),
    odds _ _ pw (fun d _ h => by rw [pw,if_neg (fun ho => op_not_two ho h)]),
    odds _ _ (partialP lo hi) (fun d _ h => by
      rw [partialP,pw,if_neg (fun ho => op_not_two ho h),zero_mul])]
  apply packet_sum
  subst u v
  exact pcell hb he hw

lemma packet_read {k h : ℕ} {c g v : R} (hp : Packet k h c g v) (hk : k ≤ L0) :
    h >>> 400 ≤ L0 ∧ ((h >>> 400 : ℕ) : R) = c ∧
    ((((h >>> 250) &&& n1 150) % W : ℕ) : R) = g ∧
    (((h &&& n1 250) % W : ℕ) : R) = v := by
  obtain ⟨C,G,V,hc,hg,hv,rfl,rfl,rfl,rfl⟩ := hp
  have hG : G < 2^150 := lt_of_le_of_lt (hg.trans (Nat.mul_le_mul_right _ hk)) (by decide)
  have hV : V < 2^250 := lt_of_le_of_lt (hv.trans (Nat.mul_le_mul_right _ hk)) (by decide)
  have hr : C*2^400+(G*2^250+V) = (C*2^150+G)*2^250 + V := by
    rw [add_mul,mul_assoc,←pow_add,add_assoc]
  have hd : ((C*2^150+G)*2^250+V) / 2^250 = C*2^150+G := by
    rw [add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hV,zero_add]
  have hf : ((C*2^150+G)*2^250+V) / 2^400 = C := by
    rw [show (400:ℕ)=250+150 by decide,pow_add,←Nat.div_div_eq_div_mul,hd,add_comm,
      Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hG,zero_add]
  rw [hr,Nat.shiftRight_eq_div_pow,hf,Nat.shiftRight_eq_div_pow,hd,n1_eq,n1_eq,
      Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,
      cast_mod,cast_mod,add_comm (C*2^150),Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hG,
      add_comm _ V,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hV]
  exact ⟨hc.trans hk,rfl,rfl,rfl⟩

end GridCounter

namespace GridCounter

open Finset

def frame (c g a f : ℕ) := ((c*2^104+g)*2^104+a)*2^104+f

def Line (h lo hi : ℕ) : Prop :=
  ∃ c g a f : ℕ,
    c < 2^38 ∧ g < 2^104 ∧ a < 2^104 ∧ f < 2^104 ∧ h = frame c g a f ∧
    (c:R) = Nlarge (pLim hi) (pLim lo) ∧
    (g:R) = Jseg (pLim hi) (pLim lo) ∧
    (a:R) = Jseg lo hi ∧
    (f:R) = semis (pLim hi) (pLim lo) - P lo * Jseg (pLim hi) (pLim lo)

lemma terminal_eq {m lo hi : ℕ} (hb : Covers m lo pw) (he : 2 ∣ lo) (hw : hi = lo + 2*B0) :
    Line (terminal lo hi m) lo hi := by
  let u := pLim hi
  let v := pLim lo
  let h := joinP m lo u v
  have hh : count3 u v ≤ L0 := by
    have hv : v ≤ L0 := pl_high lo
    rw [count_eq,oddIdx_eq,oddIdx_eq];omega
  obtain ⟨hc,hco,hg,hf⟩ := packet_read (packet_all hb he hw u v rfl rfl) hh
  refine ⟨h >>> 400,((h >>> 250) &&& n1 150) % W,fullTerm m (tab B0 m) % W,
    (h &&& n1 250) % W,lt_of_le_of_lt hc (by decide),?_,?_,?_,?_,hco,hg,?_,hf⟩
  · exact lt_of_lt_of_le (Nat.mod_lt _ Wpos) (by decide)
  · exact lt_of_lt_of_le (Nat.mod_lt _ Wpos) (by decide)
  · exact lt_of_lt_of_le (Nat.mod_lt _ Wpos) (by decide)
  · let c := h >>> 400
    let g := ((h >>> 250) &&& n1 150) % W
    let a := fullTerm m (tab B0 m) % W
    let f := (h &&& n1 250) % W
    change ((((((c <<< 104) + g) <<< 104) + a) <<< 104) + f) = _
    simp only [Nat.shiftLeft_eq]
    rfl
  · rw [cast_mod]
    exact fullTerm_eq hb he hw

def Bands (j a e : ℕ) : Prop :=
  31 ≤ a ∧ a ≤ 239 ∧ a ≤ e ∧ e ≤ 2004 ∧
  2*(B0*j)+2*B0 < (primeAt e)^2 ∧
  (a = 239 ∨ X0 < (primeAt a)^2 * (2*(B0*j)+1))

def Sparse (lo hi : ℕ) := ∑ i ∈ range 239, field lo hi i

lemma sweep_eq (off endN k i x : ℕ) (h : SState B0 off i x)
    (ho : 4 ∣ off) (hl : off = 0 ∨ Y0 < 2*off)
    (hi : i+k ≤ endN) (he : endN ≤ 2004)
    (hb : 2*off + 2*B0 < (primeAt endN)^2) :
    let lo := 2*off
    let hi := lo+2*B0
    ∃ w z : ℕ, sweep lo hi off endN k i x = w*2^350+z ∧
      Line z lo hi ∧ (w:R) = ∑ t ∈ range k, field lo hi (i+t) := by
  let lo := 2*off
  let hi' := lo+2*B0
  dsimp only
  induction k generalizing i x with
  | zero =>
    have hs := sieve_state B0 off i x (endN-i) h (by omega)
    rw [Nat.add_sub_of_le (by omega : i ≤ endN)] at hs
    let y := goodBits (sieve x B0 off i (endN-i)) B0
    refine ⟨0,terminal lo hi' (repair off y),?_,terminal_eq (primeCover _ _ _ ho hs he hb hl)
       (dvd_mul_right _ _) rfl,by simp⟩
    rw [zero_mul,zero_add]
    rfl
  | succ k ih =>
    have hi'0 : i < 2004 := by omega
    obtain ⟨w,z,hw,hz,hs⟩ := ih (i+1) _ (advance _ _ _ _ h hi'0) (by omega)
    let v := fieldAt (goodBits x B0) lo hi' i
    have hv : (v:R) = field lo hi' i :=
      field_eq _ _ _ _ (roughCover _ _ _ ho h hi'0.le) (dvd_mul_right _ _) rfl hi'0
    refine ⟨v+w,z,?_,hz,?_⟩
    · change (v <<< 350) + sweep lo hi' off endN k (i+1) (addP B0 off x i) = _
      rw [Nat.shiftLeft_eq,hw,add_mul,add_assoc]
    · rw [Nat.cast_add,hv,hs,sum_range_succ',add_comm]
      simp only [add_zero,add_assoc,add_comm 1,lo,hi']

lemma score_eq (j a e : ℕ) (h : Bands j a e) :
    let lo := 2*(B0*j)
    let hi := lo+2*B0
    ∃ w z : ℕ, score j a e = w*2^350+z ∧ Line z lo hi ∧ (w:R) = Sparse lo hi := by
  obtain ⟨ha,hk,h1,h2,h3,h4⟩ := h
  have ho : 4 ∣ B0*j := dvd_mul_of_dvd_left (by decide) _
  have hl : B0*j = 0 ∨ Y0 < 2*(B0*j) := by rw [B_eq,Y_eq];omega
  obtain ⟨w,z,hz,hc,hw⟩ := sweep_eq (B0*j) e a 0 0 (initial _ _) ho hl (by omega) h2 h3
  dsimp only
  refine ⟨w,z,hz,hc,?_⟩
  rw [hw,Sparse]
  simp only [zero_add]
  apply sum_subset (range_mono hk)
  intro i hi ha'
  rw [mem_range] at hi
  rw [mem_range] at ha'
  have hp := p_le (by omega : a ≤ i) (by omega)
  exact field_skip _ _ _ (by omega) (by omega)
    ((h4.resolve_left (by omega)).trans_le (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)))

end GridCounter

namespace GridCounter

open Finset

structure Acc where
  a : ℕ
  b : ℕ
  c : ℕ
  g : ℕ
  s : ℕ
deriving DecidableEq

def readRow (x : ℕ) : Acc :=
  let g := x%2^104
  let u := x/2^104
  let v := u/2^104
  let w := v/2^104
  ⟨u%2^104,v%2^104,w%2^38,g,w/2^38⟩

lemma unpack (x y n : ℕ) (h : y < 2^n) :
    (x*2^n+y) / 2^n = x ∧ (x*2^n+y) % 2^n = y := by
  rw [add_comm, Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt h,
      zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

lemma read_frame (c b a g w : ℕ) (hc : c < 2^38) (hb : b < 2^104)
    (ha : a < 2^104) (hg : g < 2^104) :
    readRow (w*2^350 + frame c b a g) = ⟨a,b,c,g,w⟩ := by
  have hx : w*2^350 + frame c b a g =
      (((w*2^38+c)*2^104+b)*2^104+a)*2^104+g := by
    rw [show (350:ℕ) = 38+104+104+104 by decide,pow_add,pow_add,pow_add,frame]
    ring
  rw [hx]
  unfold readRow
  dsimp only
  rw [(unpack _ _ _ hg).1,(unpack _ _ _ hg).2,
    (unpack _ _ _ ha).1,(unpack _ _ _ ha).2,(unpack _ _ _ hb).1,
    (unpack _ _ _ hb).2,(unpack _ _ _ hc).1,(unpack _ _ _ hc).2]

def merge (x y : Acc) : Acc :=
  ⟨plus x.a y.a,plus x.b y.b,plus x.c y.c,plus (plus x.g y.g) (prod x.a y.b),plus x.s y.s⟩

def Good (x : Acc) (lo : ℕ) : Prop :=
  (x.a:R) = P lo ∧ (x.b:R) = Jseg (pLim lo) L0 ∧
  (x.c:R) = Nlarge (pLim lo) L0 ∧ (x.g:R) = semis (pLim lo) L0 ∧
  (x.s:R) = Sparse 0 lo

lemma sparse_step {lo hi : ℕ} (h : lo ≤ hi) :
    Sparse 0 lo + Sparse lo hi = Sparse 0 hi := by
  unfold Sparse
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun i _ => field_step lo hi i h)

lemma merge_step (x : Acc) (lo hi z : ℕ) (h : Good x lo) (h1 : lo ≤ hi)
    (hy : ∃ w y : ℕ, z = w*2^350+y ∧ Line y lo hi ∧ (w:R) = Sparse lo hi) :
    Good (merge x (readRow z)) hi := by
  obtain ⟨w,y,rfl,⟨c,b,a,g,hc,hb,ha,hg,rfl,hc',hb',ha',hg'⟩,hw⟩ := hy
  rw [read_frame _ _ _ _ _ hc hb ha hg]
  obtain ⟨hxa,hxb,hxc,hxg,hxs⟩ := h
  have hp := pl_anti h1
  have ht := pl_high lo
  simp only [Good,merge,cast_plus,cast_prod,hxa,hxb,hxc,hxg,hxs,ha',hb',hc',hg',hw]
  refine ⟨(P_sum _ _ h1).symm,?_,?_,?_,sparse_step h1⟩
  · rw [add_comm];exact intervals hp ht pw
  · rw [add_comm];exact intervals hp ht pc
  · rw [add_assoc,sub_add_cancel,add_comm];exact intervals hp ht largeP

def pos (j : ℕ) := 2*(B0*j)
lemma pos_succ (j : ℕ) : pos (j+1) = pos j + 2*B0 := by simp [pos,mul_add]

lemma score_step (x : Acc) (j a e : ℕ) (hx : Good x (pos j)) (h : Bands j a e) :
    Good (merge x (readRow (score j a e))) (pos (j+1)) := by
  rw [pos_succ]
  exact merge_step _ _ _ _ hx (Nat.le_add_right _ _) (score_eq _ _ _ h)

def start : Acc := ⟨0,0,0,0,0⟩

lemma good0 : Good start (pos 0) := by
  have h : Sparse 0 0 = 0 := by
    have e := sparse_step (le_refl 0)
    exact add_left_cancel (e.trans (add_zero _).symm)
  simp [Good,start,pos,show pLim 0 = L0 by decide,P,Jseg,Nlarge,semis,h]

end GridCounter

namespace GridCounter

def cell (table i : ℕ) :=
  Nat.land (Nat.shiftRight table (Nat.mul 464 i)) (n1 464)

instance (j a e : ℕ) : Decidable (Bands j a e) := by unfold Bands; infer_instance

def blockTest (table j cnt a e : ℕ) : Bool :=
  allN cnt (fun i => decide (Bands (Nat.add i j) a e) &&
    Nat.beq (score (Nat.add i j) a e) (cell table i))

structure Checked where
  table : ℕ
  j : ℕ
  cnt : ℕ
  a : ℕ
  e : ℕ
  ok : blockTest table j cnt a e = true

def runCells (table : ℕ) (x : Acc) (n : ℕ) : Acc :=
  Nat.rec x (fun i y => merge y (readRow (cell table i))) n

lemma runCells_eq (b : Checked) (x : Acc) (h : Good x (pos b.j)) (n : ℕ) (hn : n ≤ b.cnt) :
    Good (runCells b.table x n) (pos (n+b.j)) := by
  induction n with
  | zero => rw [zero_add];exact h
  | succ i ih =>
    have hi := allN_get b.ok i hn
    change (decide (Bands (i+b.j) b.a b.e) &&
      Nat.beq (score (i+b.j) b.a b.e) (cell b.table i)) = true at hi
    rw [Bool.and_eq_true,decide_eq_true_eq,Nat.beq_eq] at hi
    change Good (merge (runCells b.table x i) (readRow (cell b.table i))) _
    rw [← hi.2,Nat.succ_add]
    exact score_step _ _ _ _ (ih (by omega)) hi.1

def runRows (x : Acc) (i : ℕ) : List Checked → Option (ℕ × Acc)
  | [] => some (i,x)
  | b::bs => if i = b.j then runRows (runCells b.table x b.cnt) (b.cnt+i) bs else none

lemma runRows_eq (bs : List Checked) (x : Acc) (i j : ℕ) (y : Acc) (h : Good x (pos i))
    (hx : runRows x i bs = some (j,y)) : Good y (pos j) := by
  induction bs generalizing i x with
  | nil =>
    rw [runRows,Option.some.injEq,Prod.mk.injEq] at hx
    rw [←hx.1,←hx.2];exact h
  | cons b bs ih =>
    rw [runRows] at hx
    split at hx
    · next he =>
      subst i
      exact ih _ _ (runCells_eq _ x h _ le_rfl) hx
    · contradiction

end GridCounter

namespace GridCounter

open Finset

def densePsi (lo hi m t j : Nat) :=
  let p := primeAt j
  let raw := large m t lo hi p
  if Nat.beq lo 0 then
    let u := diff (wei pMask Y0) (wei pMask p)
    let d := diff 1 (wei pMask (Nat.sub p 1))
    plus raw (prod (chi p) (Nat.mul u d))
  else raw
def denseMask (off k : Nat) :=
  let f := goodBits (sieve 0 B0 off 0 k) B0
  repair off f
def dense (b i n k : Nat) : Nat :=
  let off := Nat.mul B0 b
  let lo := Nat.mul 2 off
  let hi := Nat.add lo (Nat.mul 2 B0)
  let m := denseMask off k
  let t := tab B0 m
  Nat.rec 0 (fun j v => Nat.add v (densePsi lo hi m t (Nat.add i j))) n


def addBase (i : ℕ) :=
  let p := primeAt i
  wt p * ((P Y0 - P p)*(1 - P (p-1)))

def piece (b i : ℕ) :=
  largeWork pw (pos b) (pos (b+1)) (primeAt i) +
    if b = 0 then addBase i else 0

lemma denseCover (b : ℕ) (h : b < 9) :
    Covers (denseMask (B0*b) 240) (pos b) pw := by
  have hs := sieve_state B0 (B0*b) 0 0 240 (initial _ _) (by decide)
  apply primeCover (B0*b) (0+240) _ (dvd_mul_of_dvd_left (by decide) _) hs (by decide)
  · have hp : 2*(B0*8)+2*B0 < (primeAt (0+240))^2 := by decide +kernel
    exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B0
      (show b ≤ 8 by omega))) _) hp
  · rw [B_eq,Y_eq];omega

lemma dense_cell (b i : ℕ) (h : b < 9) (hi : i < 2004) :
    let m := denseMask (B0*b) 240
    (densePsi (pos b) (pos (b+1)) m (tab B0 m) i : R) = piece b i := by
  obtain ⟨hy,_,hp⟩ := p_info _ hi
  have he : pos b = 0 ↔ b = 0 := by rw [pos,B_eq];omega
  simp only [densePsi, Nat.beq_eq,he,piece]
  split
  · rw [cast_plus,large_eq (denseCover b h) (dvd_mul_right _ _) (pos_succ b) _ hp hy,
      cast_prod,(chi_info _ (op_not_two hp)).2]
    change _ + _ * ((diff (wei pMask Y0) (wei pMask (primeAt i)) *
      diff 1 (wei pMask (primeAt i-1)) : ℕ) : R) = _
    rw [Nat.cast_mul,cast_diff,cast_diff,wei_prime _ le_rfl,wei_prime _ hy,wei_prime _ (by omega),
      Nat.cast_one]
    rfl
  · rw [large_eq (denseCover b h) (dvd_mul_right _ _) (pos_succ b) _ hp hy,add_zero]

lemma dense_range (b i n : ℕ) (hb : b < 9) (hi : i+n ≤ 2004) :
    (dense b i n 240 : R) = ∑ j ∈ range n, piece b (i+j) := by
  let m := denseMask (B0*b) 240
  change (sumN n (fun j =>
    densePsi (pos b) (pos b+2*B0) m (tab B0 m) (i+j)) : R) = _
  rw [sumN_cast,← pos_succ]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  exact dense_cell b (i+j) hb (by omega)

lemma addBase_eq (i : ℕ) (hi : i < 2004) :
    addBase i = wt (primeAt i) * ∑ d ∈ Ioc (primeAt i) Y0, pw d * (1 - P (primeAt i-1)) := by
  simp only [addBase, ←sum_mul]
  rw [P_sum _ _ (p_info i hi).1,add_sub_cancel_left]

lemma segment_step {lo hi : ℕ} (f : ℕ → R) (x : ℕ) (h : lo ≤ hi) :
    segment f 0 lo x + segment f lo hi x = segment f 0 hi x := by
  by_cases he : x ≤ lo
  · rw [segment_zero he,add_zero,segment,segment,min_eq_right he,min_eq_right (he.trans h)]
  · rw [segment_full (le_of_not_ge he),segment,segment]
    exact intervals (Nat.zero_le _) (le_min h (le_of_not_ge he)) _

lemma dense_cum (b i : ℕ) (hb : 0 < b) :
    (∑ j ∈ range b, piece j i) = largeWork pw 0 (pos b) (primeAt i) + addBase i := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : b=0
    · subst b
      rw [sum_range_one,piece,if_pos rfl,show pos 0 = 0 by rfl]
    rw [sum_range_succ,ih (by omega),piece,if_neg h,add_zero,add_right_comm _ (addBase _)]
    congr 1
    rw [largeWork,largeWork,largeWork,←mul_add,←sum_add_distrib]
    apply congrArg
    apply sum_congr rfl
    intro d _
    rw [←mul_add,segment_step _ _ (by rw [pos_succ];omega)]

lemma dense_done (i : ℕ) (hl : 239 ≤ i) (hi : i < 2004) :
    (∑ j ∈ range 9, piece j i) = loss (primeAt i) (coeff (i+1)) := by
  have hp : Z0 < primeAt i := lt_of_lt_of_le (by rw [kZP];decide) (p_le hl hi.le)
  have hy := (p_info i hi).1
  rw [dense_cum _ _ (by decide),addBase_eq _ hi,largeWork,←mul_add,←sum_add_distrib,
    loss,neg_mul,← mul_neg,←sum_neg_distrib]
  simp only [branch,←neg_mul]
  rw [coeff_large _ (by omega) hi (fun d => F (X0/(d*primeAt i)) (primeAt i))]
  apply congrArg
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,hu⟩ := mem_Ioc.mp hd
  have hX : X0/(d*primeAt i) ≤ pos 9 := by
    have he : (Z0+1)*(Z0+1) ≤ d*primeAt i := Nat.mul_le_mul (by omega) hp
    exact le_trans (Nat.div_le_div_left he (by decide)) (by decide)
  rw [large_loss hp hy _ hd hu,mul_comm (primeAt i) d,segment,min_eq_right hX]
  unfold P
  ring

end GridCounter

namespace GridCounter

open Finset

structure DenseJob where
  b : ℕ
  i : ℕ
  n : ℕ
  v : ℕ
  ok : dense b (239+i) n 240 % W = v

def dSum (b i : ℕ) : R := ∑ j ∈ range i, piece b (239+j)
def dcum (b i : ℕ) : R := (∑ t ∈ range b, dSum t 1765) + dSum b i

lemma dcum_step (x : DenseJob) (hb : x.b < 9) (hi : x.i+x.n ≤ 1765) :
    dcum x.b x.i + (x.v:R) = dcum x.b (x.i+x.n) := by
  rw [dcum,dcum,←x.ok,cast_mod,dense_range _ _ _ hb (by omega),add_assoc]
  simp only [dSum,sum_range_add,add_assoc]

lemma dcum_wrap (b : ℕ) : dcum b 1765 = dcum (b+1) 0 := by
  rw [dcum,dcum,sum_range_succ,show dSum (b+1) 0 = 0 by simp [dSum],add_zero]

def dRun (b i t : ℕ) : List DenseJob → Option (ℕ × ℕ × ℕ)
  | [] => some (b,i,t)
  | x::xs =>
    if b=x.b ∧ i=x.i ∧ b<9 ∧ i+x.n ≤ 1765 then
      if i+x.n = 1765 then dRun (b+1) 0 (plus t x.v) xs
      else dRun b (i+x.n) (plus t x.v) xs
    else none

lemma dRun_eq (xs : List DenseJob) (b i t a j y : ℕ) (ht : (t:R) = dcum b i)
    (he : dRun b i t xs = some (a,j,y)) : (y:R) = dcum a j := by
  induction xs generalizing b i t with
  | nil =>
    rw [dRun,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at he
    rw [←he.1,←he.2.1,←he.2.2];exact ht
  | cons x xs ih =>
    rw [dRun] at he
    split at he
    · next h =>
      obtain ⟨rfl,rfl,hb,hi⟩ := h
      have hh : (plus t x.v:R) = dcum x.b (x.i+x.n) := by
        rw [cast_plus,ht,dcum_step x hb hi]
      split at he
      · next h =>
        rw [h,dcum_wrap] at hh
        exact ih _ _ _ hh he
      · exact ih _ _ _ hh he
    · contradiction

lemma dense_final : dcum 9 0 =
    ∑ i ∈ range 1765, loss (primeAt (239+i)) (coeff (239+i+1)) := by
  rw [dcum,show dSum 9 0 = 0 by simp [dSum],add_zero]
  unfold dSum
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact dense_done _ (by omega) (by omega)

lemma sparse_final (t : ℕ) (h : X0/(Y0+1) ≤ t) :
    Sparse 0 t = ∑ i ∈ range 239, loss (primeAt i) (coeff (i+1)) := by
  unfold Sparse
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact field_done _ _ h (by omega)

lemma ie_final : F X0 (Y0+1) =
    mass 3 (coeff 0) + (Sparse 0 (pos 1176) + dcum 9 0) := by
  rw [F_ie,dense_final,sparse_final _ (by decide),
    show (2004:ℕ) = 239+1765 by decide,sum_range_add]

end GridCounter

namespace GridCounter

open Finset OMA.S_oeis_a379643

def dots (s : Finset ℕ) := ∑ i ∈ s, step i
def primesTo (n : ℕ) := (Icc 3 n).filter Nat.Prime

lemma step_info (i : ℕ) :
    -1 ≤ (step i).1 ∧ (step i).1 ≤ 1 ∧ -1 ≤ (step i).2 ∧ (step i).2 ≤ 1 ∧
    wt i = -(↑(step i).2 : R) + lam * (↑(step i).1 : R) := by
  have hi := Nat.mod_lt i (by decide : 0 < 8)
  unfold step wt
  generalize i%8 = t at hi ⊢
  interval_cases t <;> norm_num

lemma dot_info (s : Finset ℕ) :
    -(s.card:ℤ) ≤ (dots s).1 ∧ (dots s).1 ≤ (s.card:ℤ) ∧
    -(s.card:ℤ) ≤ (dots s).2 ∧ (dots s).2 ≤ (s.card:ℤ) ∧
    (∑ i ∈ s, wt i) = -(↑(dots s).2 : R) + lam * (↑(dots s).1 : R) := by
  induction s using Finset.induction with
  | empty => simp [dots]
  | @insert i s hi ih =>
    obtain ⟨h1,h2,h3,h4,h5⟩ := ih
    obtain ⟨a,b,c,d,e⟩ := step_info i
    rw [card_insert_of_notMem hi,sum_insert hi,e,h5,show dots (insert i s) = step i + dots s by
      rw [dots,sum_insert hi,dots]]
    simp only [Prod.fst_add,Prod.snd_add]
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    push_cast
    ring

lemma pos_info (n : ℕ) :
    -(n:ℤ) ≤ (position n).1 ∧ (position n).1 ≤ (n:ℤ) ∧
    -(n:ℤ) ≤ (position n).2 ∧ (position n).2 ≤ (n:ℤ) ∧
    P n = -(↑(position n).2 : R) + lam * (↑(position n).1 : R) := by
  have he : (Ioc 0 n).filter op = primesTo n := by
    ext i
    simp only [primesTo,mem_filter,mem_Ioc,mem_Icc,op]
    constructor
    · rintro ⟨⟨_,hl⟩,hp,hu⟩
      exact ⟨⟨by omega,hl⟩,hp⟩
    · rintro ⟨⟨hu,hl⟩,hp⟩
      exact ⟨⟨by omega,hl⟩,hp,by omega⟩
  have hc : (primesTo n).card ≤ n := by
    rw [←he]
    have := card_filter_le (Ioc 0 n) op
    simpa using this
  have hP : P n = ∑ i ∈ primesTo n, wt i := by
    rw [←he,sum_filter];rfl
  change _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [hP]
  obtain ⟨a,b,c,d,e⟩ := dot_info (primesTo n)
  have hp : position n = dots (primesTo n) := rfl
  rw [hp]
  exact ⟨by omega,by omega,by omega,by omega,e⟩

end GridCounter

namespace GridCounter

open Finset OMA.S_oeis_a379643

lemma nz_alternatives (k : ℤ) (h : k ≠ 0) : k ≤ -1 ∨ 1 ≤ k := by omega

lemma decode_position (x y : ℤ) (a : -(X0:ℤ) ≤ x) (b : x ≤ (X0:ℤ))
    (c : -(X0:ℤ) ≤ y) (d : y ≤ (X0:ℤ))
    (h : 2*(-(y:R)+lam*(x:R)) = 7274) : x = 0 ∧ y < 0 := by
  let z : ℤ := 2*(-y+(lam:ℤ)*x)-7274
  have hz : (z:R) = 0 := by unfold z;push_cast;exact sub_eq_zero.mpr h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  unfold z lam W at hd
  unfold X0 at a b c d
  obtain ⟨k,hk⟩ := hd
  norm_num at a b c d hk
  have hk0 : k = 0 := by
    by_contra ne
    rcases nz_alternatives _ ne with h0|h0 <;> linarith only [hk,a,b,c,d,h0]
  subst k
  have hx : x = 0 := by
    by_contra ne
    rcases nz_alternatives _ ne with h0|h0 <;> linarith only [hk,c,d,h0]
  exact ⟨hx,by linarith only [hk,hx]⟩

lemma counterexample' (n : ℕ) (hn : 3 ≤ n) (hu : n ≤ X0) (h : 2 * P n = 7274) :
    ¬ (∀ p : ℕ, p.Prime → ¬ ((position p).1 = 0 ∧ (position p).2 < 0)) := by
  have hs : (primesTo n).Nonempty :=
    ⟨3,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩,by decide⟩⟩
  let p := (primesTo n).max' hs
  have hp : p ∈ primesTo n := max'_mem _ hs
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  have he : primesTo p = primesTo n := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,pr⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hu.trans (mem_Icc.mp h1).2⟩,pr⟩
    · intro hi
      have hh : i ≤ p := le_max' _ _ hi
      obtain ⟨hi,pr⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hh⟩,pr⟩
  have hs' : position p = position n := congrArg dots he
  intro hq
  apply hq p h2
  rw [hs']
  obtain ⟨a,b,c,d,e⟩ := pos_info n
  rw [e] at h
  exact decode_position _ _ ((neg_le_neg (Int.ofNat_le.mpr hu)).trans a)
    (b.trans (Int.ofNat_le.mpr hu)) ((neg_le_neg (Int.ofNat_le.mpr hu)).trans c)
    (d.trans (Int.ofNat_le.mpr hu)) h

lemma counterexample (h : 2 * P X0 = 7274) :
    ¬ (∀ p : ℕ, p.Prime → ¬ ((position p).1 = 0 ∧ (position p).2 < 0)) :=
  counterexample' X0 (by decide) le_rfl h

end GridCounter

namespace GridCounter

open Finset
def observed : Acc := ⟨20282409603650846265215442483829, 20282409603651521805159548059537, 167697, 20282409603646802032750063760465, 20282409603648225170232312886659⟩

lemma PY : P Y0 = (-11:R) - 3*lam := by
  have hh : wei pMask Y0 % W = W-11-3*lam := by decide +kernel
  rw [← wei_prime _ le_rfl,← cast_mod,hh,Nat.cast_sub (by decide : 3*lam ≤ W-11),
      Nat.cast_sub (by decide : 11 ≤ W),wzero]
  push_cast
  ring

lemma final_count (h : Good observed (pos 1176))
    (hd : dcum 9 0 = (20282409603630971880059856516504:R)) : 2 * P X0 = 7274 := by
  obtain ⟨_,hb,hc,hg,hs⟩ := h
  have hp : pLim (pos 1176) = Y0 := by decide +kernel
  rw [hp] at hb hc hg
  change (observed.b:R) = J at hb
  rw [decomp,ie_final,ordinary_value,PY,hd,←hs,←hb,←hc,←hg]
  decide +kernel

end GridCounter

namespace GridCounter

private def c0 : Checked := ⟨0x1d3ffffffffff2340000000001d48000000000000000000000000000000000000000000000000fffffffffffd600000000000000000000000000, 0, 1, 239, 239, by decide +kernel⟩
private def c1 : Checked := ⟨0x1cffffffffffe1f000000000033f4000000000000000000000000000000000000000000000008fffffffffffee00000000000000000000000000, 1, 1, 239, 239, by decide +kernel⟩
private def c2 : Checked := ⟨0x1b80000000001f240000000001db000000000000000000000000000000000000fffffffffffebfffffffffffff00000000000000000000000000, 2, 1, 239, 239, by decide +kernel⟩
private def c3 : Checked := ⟨0x1e800000000001d000000000014c000000000000000000000000000000000000fffffffffffe6000000000000700000000000000000000000000, 3, 1, 239, 239, by decide +kernel⟩
private def c4 : Checked := ⟨0x1d7fffffffffd0680000000007f7c000000000000000000000000000000000000000000000030fffffffffffc900000000000000000000000000, 4, 1, 239, 239, by decide +kernel⟩
private def c5 : Checked := ⟨0x1e80000000000557fffffffffe38400000000000000000000000000000000000ffffffffffff1000000000000000000000000000000000000000, 5, 1, 239, 239, by decide +kernel⟩
private def c6 : Checked := ⟨0x1e0000000000285400000000053fc00000000000000000000000000000000000fffffffffffdefffffffffffca00000000000000000000000000, 6, 1, 239, 239, by decide +kernel⟩
private def c7 : Checked := ⟨0x203fffffffffe2240000000003a38000000000000000000000000000000000000000000000020fffffffffffed00000000000000000000000000, 7, 1, 239, 239, by decide +kernel⟩
private def c8 : Checked := ⟨0x1d4000000000311fffffffffffc7c00000065effffffffffff7ffffffffffffdfffffffffffe60000000000028ffffffffffedafffffffffff70, 8, 1, 239, 240, by decide +kernel⟩
private def c9 : Checked := ⟨0x1c3ffffffffff14bffffffffff0e0000003d19fffffffffffe30000000000045ffffffffffffefffffffffffe3ffffffffffd7affffffffffb2c, 9, 1, 238, 252, by decide +kernel⟩
private def c10 : Checked := ⟨0x1c40000000000c13fffffffffef640000032580000000000023fffffffffffe800000000000170000000000010ffffffffffce2ffffffffff2aa, 10, 1, 225, 262, by decide +kernel⟩
private def c11 : Checked := ⟨0x1e3fffffffffe9000000000000a44000002a23fffffffffffdcfffffffffffd7ffffffffffffeffffffffffffeffffffffffa2ffffffffffffb9, 11, 1, 217, 273, by decide +kernel⟩
private def c12 : Checked := ⟨0x19bfffffffffd08bfffffffffb6300000023d4ffffffffffffcffffffffffffe0000000000042000000000006b000000000056e00000000002e9, 12, 1, 213, 281, by decide +kernel⟩
private def c13 : Checked := ⟨0x18fffffffffff3a00000000001798000001ee3ffffffffffff0ffffffffffffd0000000000009fffffffffffdf00000000003e9ffffffffffdc0, 13, 1, 203, 290, by decide +kernel⟩
private def c14 : Checked := ⟨0x1600000000002e6c0000000000600000001b0200000000000060000000000008fffffffffffcdfffffffffffd3ffffffffff199000000000023b, 14, 1, 196, 296, by decide +kernel⟩
private def c15 : Checked := ⟨0x16c000000000147800000000011dc00000179bffffffffffffcfffffffffffdfffffffffffff1fffffffffffec000000000001bfffffffffff69, 15, 1, 191, 307, by decide +kernel⟩
private def c16 : Checked := ⟨0x16bfffffffffe5cc000000000285c0000012d2000000000000dfffffffffffec000000000004cfffffffffffefffffffffffffbffffffffff99917400000000008cc0000000000c240000014eb000000000000a0000000000005fffffffffffde0000000000008000000000018f00000000000a2, 16, 2, 188, 324, by decide +kernel⟩
private def c18 : Checked := ⟨0x14000000000039fc0000000002b34000000f09ffffffffffff8ffffffffffffffffffffffffaafffffffffffad00000000000b900000000000fb17ffffffffffcc5ffffffffffc8440000010ed000000000000ffffffffffffe30000000000002ffffffffffffc00000000003dd0000000000078, 18, 2, 178, 337, by decide +kernel⟩
private def c20 : Checked := ⟨0x14ffffffffffe363fffffffffd8a0000000c8c0000000000002000000000000000000000000390000000000022ffffffffffee8000000000010415bfffffffffe08bfffffffffe478000000dcdfffffffffffe6000000000000200000000000210000000000040ffffffffffc9cffffffffffa80, 20, 2, 168, 353, by decide +kernel⟩
private def c22 : Checked := ⟨0x14400000000013e800000000030e4000000aa9fffffffffffefffffffffffffaffffffffffff1fffffffffffad0000000000125000000000004813800000000016480000000000944000000b870000000000010fffffffffffecffffffffffff7000000000001afffffffffff9bffffffffffffb, 22, 2, 161, 366, by decide +kernel⟩
private def c24 : Checked := ⟨0x14ffffffffffe7b0000000000205800000090e000000000000a0000000000000000000000000cfffffffffffbf000000000009700000000001d513bfffffffffe107fffffffffc4a00000009c90000000000004000000000000b000000000001b000000000002800000000002b000000000001f8, 24, 2, 156, 376, by decide +kernel⟩
private def c26 : Checked := ⟨0x1040000000001018000000000004c0000007b4ffffffffffffe00000000000030000000000007fffffffffffdfffffffffffec4ffffffffffdd11100000000001d6ffffffffffff20000000884fffffffffffed0000000000020fffffffffffff0000000000000ffffffffffd210000000000111, 26, 2, 153, 390, by decide +kernel⟩
private def c28 : Checked := ⟨0x13bffffffffff047fffffffffed700000006e5ffffffffffff20000000000004ffffffffffff3000000000000d00000000000ce000000000002e12bfffffffffee640000000001a24000000757fffffffffffe8ffffffffffff1000000000001dfffffffffffda00000000001aaffffffffffd65, 28, 2, 146, 403, by decide +kernel⟩
private def c30 : Checked := ⟨0x113fffffffffe46bfffffffffec3400000060e000000000000e0000000000000000000000001e0000000000016000000000039d00000000001290f400000000026000000000002448000000665fffffffffffff0000000000007fffffffffffd0fffffffffffd4fffffffffffbdffffffffffd27, 30, 2, 142, 415, by decide +kernel⟩
private def c32 : Checked := ⟨0xf00000000002b6000000000009180000005620000000000004ffffffffffff9fffffffffffc0fffffffffffbaffffffffffb85ffffffffffd111280000000000283fffffffffe01000000058800000000000180000000000004fffffffffffc80000000000048fffffffffff53fffffffffff4d, 32, 2, 138, 426, by decide +kernel⟩
private def c34 : Checked := ⟨0xe00000000001eafffffffffff0340000004e10000000000004fffffffffffeefffffffffffd700000000000420000000000277ffffffffffca40e800000000020d00000000001228000000517ffffffffffff50000000000005fffffffffffbcfffffffffffd4ffffffffffc02ffffffffffb93, 34, 2, 136, 436, by decide +kernel⟩
private def c36 : Checked := ⟨0xfc00000000003280000000001ad00000003faffffffffffffb000000000001a0000000000020fffffffffffec00000000000bcffffffffffe4f1080000000000703fffffffffeaa4000000413ffffffffffff5ffffffffffff0000000000000b00000000000310000000000022ffffffffffe8a11bfffffffffbb93ffffffffffd34000000448fffffffffffffffffffffffff5000000000004c0000000000015ffffffffffb49ffffffffffc2510000000000007340000000000f40000000477000000000000effffffffffffcfffffffffffe6fffffffffffeffffffffffff9e00000000002ad, 36, 4, 132, 453, by decide +kernel⟩
private def c40 : Checked := ⟨0x113ffffffffff683fffffffffea2400000035600000000000000000000000010ffffffffffff00000000000021fffffffffff3200000000000830ec00000000023b40000000000f9000000035500000000000160000000000001fffffffffff99000000000004e000000000037cffffffffffd670e7ffffffffffdb4000000000221c00000039affffffffffffcffffffffffffefffffffffffe3fffffffffffe30000000000100fffffffffff530ec0000000001a37ffffffffffad00000003abfffffffffffeeffffffffffffdfffffffffffe5fffffffffffe70000000000113000000000041e, 40, 4, 126, 474, by decide +kernel⟩
private def c44 : Checked := ⟨0xebffffffffff7ec00000000008f80000002dd000000000000affffffffffffeffffffffffff1fffffffffff9bffffffffffd81ffffffffffe8a0ebfffffffffeb1400000000006640000002d9ffffffffffffbffffffffffffc0000000000061000000000002fffffffffffcc8ffffffffffcd70fbffffffffffa7800000000002d00000002e6ffffffffffffb000000000000a0000000000025fffffffffffda0000000000022ffffffffffdbd0f00000000000057fffffffffee50000000309000000000000bffffffffffff90000000000011ffffffffffff4ffffffffffee7000000000007f, 44, 4, 122, 490, by decide +kernel⟩
private def c48 : Checked := ⟨0xc3ffffffffffb0bffffffffff8f400000024a0000000000005ffffffffffff6fffffffffffe40000000000036000000000013cffffffffffcc60f7fffffffffef5800000000003ec000000263000000000000affffffffffffa000000000002bfffffffffffd0ffffffffffc35000000000025e0d400000000014c3ffffffffff22800000028bffffffffffffe0000000000014fffffffffffcefffffffffffeaffffffffffbb6ffffffffffe5e0f7ffffffffffb400000000001be000000029b000000000000b00000000000020000000000030fffffffffffe9000000000006300000000001ae, 48, 4, 118, 510, by decide +kernel⟩
private def c52 : Checked := ⟨0xdc0000000000d97ffffffffff2940000001f70000000000006fffffffffffeefffffffffffc9000000000002100000000000b8fffffffffff700d3ffffffffff70bffffffffffe1c00000021effffffffffffd000000000000e0000000000010fffffffffffb7000000000021fffffffffffe7c0d8000000000041fffffffffffc880000002280000000000000ffffffffffff7fffffffffffbc000000000004a000000000049bffffffffffd8c0d3ffffffffffec00000000000de4000000250fffffffffffec0000000000009000000000005bfffffffffffde000000000007effffffffffdb9, 52, 4, 113, 528, by decide +kernel⟩
private def c56 : Checked := ⟨0xd7ffffffffff0840000000000f040000001c7ffffffffffffd00000000000090000000000036ffffffffffff9fffffffffffe5ffffffffffdb50c400000000009e3fffffffffe8580000001d90000000000017fffffffffffe10000000000057000000000005bffffffffffdef00000000002fe0dfffffffffff40bffffffffffd940000001edffffffffffffeffffffffffffdfffffffffffdbfffffffffffde000000000014900000000000fd0d0000000000072c00000000006200000001e7ffffffffffffdffffffffffffcfffffffffffe8000000000001a00000000000defffffffffffdd, 56, 4, 109, 545, by decide +kernel⟩
private def c60 : Checked := ⟨0xb00000000000ba3fffffffffdc14000000191ffffffffffffefffffffffffef00000000000650000000000032ffffffffffec3ffffffffffef90cfffffffffffddbffffffffff3b00000001a30000000000004000000000000900000000000030000000000055000000000018900000000004390cfffffffffff96c000000000112c0000001a500000000000010000000000002fffffffffffd0fffffffffff61fffffffffffe9fffffffffff7d0e3ffffffffff79000000000017440000001b8ffffffffffff6000000000000300000000000250000000000003ffffffffffef6ffffffffffd20, 60, 4, 105, 559, by decide +kernel⟩
private def c64 : Checked := ⟨0xc0000000000033bfffffffffede40000001710000000000000000000000000f000000000000efffffffffffe00000000000014ffffffffffffb0bc000000000007800000000016740000001670000000000006ffffffffffffc0000000000019fffffffffffe30000000000114fffffffffffe60dbffffffffff317ffffffffff92000000017b0000000000002ffffffffffff8ffffffffffff30000000000000000000000016f00000000001380cfffffffffffcf3ffffffffffc7000000019effffffffffffe000000000000dfffffffffffbcfffffffffffd0ffffffffffebeffffffffffea9, 64, 4, 102, 573, by decide +kernel⟩
private def c68 : Checked := ⟨0xb7ffffffffff1b400000000003a4000000126fffffffffffff0000000000004fffffffffffecfffffffffffe6fffffffffff45fffffffffff540c7ffffffffff190000000000013c00000014fffffffffffff3ffffffffffff60000000000038fffffffffffe5fffffffffffc5fffffffffffe90b7ffffffffffabc0000000000048000000148ffffffffffffbffffffffffff5000000000001e0000000000022ffffffffffefbffffffffffe2b0c7ffffffffff467ffffffffff570000000152ffffffffffff6ffffffffffffc0000000000005000000000002affffffffffe810000000000170, 68, 4, 100, 589, by decide +kernel⟩
private def c72 : Checked := ⟨0xcbffffffffffd6ffffffffffe68000000011f0000000000006ffffffffffffcfffffffffffd1000000000005800000000001d5000000000000a0bfffffffffff6dfffffffffffe540000001270000000000004ffffffffffffa000000000000a0000000000014fffffffffff71ffffffffffee10b80000000000ae7ffffffffffc50000000128ffffffffffff70000000000006fffffffffffddfffffffffffeaffffffffffe6c00000000000910c000000000011ebfffffffffec9c000000141ffffffffffff4ffffffffffffd00000000000030000000000040fffffffffffc5fffffffffff3f, 72, 4, 98, 601, by decide +kernel⟩
private def c76 : Checked := ⟨0xbbffffffffffcec00000000013300000000fc000000000000cffffffffffffbffffffffffffafffffffffffdf0000000000006fffffffffffe709c0000000000a6ffffffffffe78c000000103ffffffffffffc0000000000006fffffffffffc9fffffffffffddffffffffffeb6ffffffffffeb30bfffffffffffd3c0000000001824000000115ffffffffffffbffffffffffffa0000000000026ffffffffffff9fffffffffffd4ffffffffffe690bbfffffffffff07ffffffffff84c000000125ffffffffffffcffffffffffff70000000000007fffffffffffd50000000000218ffffffffffebc, 76, 4, 96, 615, by decide +kernel⟩
private def c80 : Checked := ⟨0xb8000000000019c00000000005c40000000d1ffffffffffffa000000000000000000000000190000000000004ffffffffffff8fffffffffff560b8000000000078c000000000152c0000000d40000000000004ffffffffffff5fffffffffffd6ffffffffffff30000000000021000000000005809fffffffffffc5ffffffffffe5080000000e0fffffffffffff0000000000002fffffffffffd4000000000001efffffffffff6c00000000001c40bfffffffffff517ffffffffffc000000000e9ffffffffffff5ffffffffffffe0000000000010fffffffffffe900000000001f2fffffffffff4f0c3fffffffffe9ec0000000000c2c0000000f80000000000009000000000000500000000000700000000000004000000000004600000000000db0b40000000000a100000000000ef40000000fcfffffffffffffffffffffffffdfffffffffffeefffffffffffc7ffffffffffef6000000000006c0b3ffffffffffe1400000000001300000000eeffffffffffff80000000000007ffffffffffff20000000000020fffffffffff3d00000000001930a0000000000089000000000001fc00000010200000000000020000000000004ffffffffffff4fffffffffffd4fffffffffff4700000000000d3, 80, 8, 95, 640, by decide +kernel⟩
private def c88 : Checked := ⟨0xa4000000000090fffffffffff9e40000000b300000000000060000000000007ffffffffffffdfffffffffffe7ffffffffffffb00000000000d20c3ffffffffff63bfffffffffff9c0000000b60000000000001ffffffffffff80000000000058000000000001affffffffffceaffffffffffe9b0a3fffffffffffcc00000000009c40000000c300000000000010000000000006000000000001cfffffffffffb8000000000005dfffffffffff7c0afffffffffffa6bfffffffffef3c0000000c20000000000002ffffffffffff5ffffffffffff6fffffffffffb1000000000005b00000000000c10a00000000000c67ffffffffffd180000000cbffffffffffffe0000000000008fffffffffffe00000000000039fffffffffffaa000000000015a0bffffffffffe8f40000000000a8c0000000cafffffffffffff0000000000008000000000002100000000000440000000000010fffffffffff8709400000000009cbfffffffffee740000000e00000000000002ffffffffffffd000000000000afffffffffffd6fffffffffffffffffffffffffd09c00000000006d8000000000082c0000000c8ffffffffffffeffffffffffff8000000000001c000000000002e000000000006bfffffffffff91, 88, 8, 91, 665, by decide +kernel⟩
private def c96 : Checked := ⟨0xabffffffffff9bc00000000014ec0000000a3ffffffffffffefffffffffffff000000000000affffffffffffefffffffffff88000000000005b0a000000000000c000000000005d0000000098ffffffffffffe0000000000005ffffffffffff80000000000051000000000003800000000000a50b7ffffffffff7f3ffffffffff79c0000000a40000000000002000000000000000000000000120000000000022000000000005c00000000002000980000000000a9bffffffffff3e400000009d0000000000000ffffffffffffeffffffffffff30000000000080000000000016dfffffffffffd50a400000000008a3ffffffffffb580000000acffffffffffff5ffffffffffffdfffffffffffe8fffffffffffa60000000000180ffffffffffff109fffffffffff27c0000000000a940000000b400000000000050000000000007000000000003f0000000000022000000000011600000000001360a800000000000180000000000d200000000bdffffffffffffbffffffffffffeffffffffffff3fffffffffffbf00000000000b500000000000ee09c0000000000c63ffffffffff53c0000000aa000000000000cffffffffffffbfffffffffffb0ffffffffffffa0000000000175ffffffffffd88, 96, 8, 88, 689, by decide +kernel⟩
private def c104 : Checked := ⟨0x900000000000f3fffffffffff868000000087ffffffffffff20000000000000000000000001e000000000000bfffffffffffa7ffffffffffe3509800000000005cbfffffffffffbc0000000940000000000003ffffffffffffafffffffffffeaffffffffffff6fffffffffff5900000000000ad09400000000011afffffffffffccc0000000850000000000007ffffffffffffdfffffffffffe6fffffffffffbbfffffffffffacfffffffffffcc09fffffffffffd8ffffffffffec68000000096ffffffffffffbffffffffffffbfffffffffffce000000000003c000000000009fffffffffffff50c3ffffffffff7f80000000000b8800000008c0000000000004000000000000afffffffffffc00000000000001ffffffffffe7effffffffffffe0900000000000943ffffffffff8f000000009b0000000000001ffffffffffff9fffffffffffd9fffffffffffd8fffffffffff4b00000000001a608c000000000168400000000003c40000000940000000000000ffffffffffff5fffffffffffd1000000000002400000000001f5fffffffffff090bffffffffffec2bfffffffffed48000000096ffffffffffff9fffffffffffff000000000000affffffffffffffffffffffffe6fffffffffffbb, 104, 8, 85, 708, by decide +kernel⟩
private def c112 : Checked := ⟨0xa3ffffffffffcc3ffffffffff92c0000000750000000000008000000000000900000000000120000000000022fffffffffff59fffffffffffc80880000000000dfc00000000012a0000000079ffffffffffffcffffffffffffbfffffffffffe9fffffffffffb3000000000018700000000000a6084000000000077400000000004b0000000073fffffffffffffffffffffffff80000000000016fffffffffffc4000000000007e0000000000009098000000000054fffffffffff8fc00000008800000000000010000000000001fffffffffffb1fffffffffffdd000000000001400000000001290afffffffffff81fffffffffff9e0000000076ffffffffffff8ffffffffffffefffffffffffda0000000000041fffffffffff0c0000000000092097ffffffffffa67ffffffffffc6000000008effffffffffffc00000000000010000000000033000000000001200000000000c300000000000e908c0000000000cc8000000000016000000007a0000000000000ffffffffffffffffffffffffee0000000000010fffffffffff6100000000000290a3ffffffffff9c400000000011ec00000008e000000000000500000000000050000000000036fffffffffffdb00000000000710000000000024, 112, 8, 81, 734, by decide +kernel⟩
private def c120 : Checked := ⟨0x93ffffffffff54c00000000005c0000000066ffffffffffffeffffffffffff40000000000000fffffffffffe3000000000013e000000000010b08c00000000005640000000000ba800000006bffffffffffffb00000000000030000000000028fffffffffffec00000000000fefffffffffff43093ffffffffffd73ffffffffff51000000006c0000000000007ffffffffffff6fffffffffffc10000000000001fffffffffffaeffffffffffff50900000000000b0000000000012a0000000065ffffffffffffbffffffffffffc000000000005500000000000290000000000000000000000003f09bffffffffffc5bffffffffffcec00000006dffffffffffffcffffffffffffd0000000000008000000000004cfffffffffffa5fffffffffff79097ffffffffff5abffffffffff578000000073ffffffffffffcffffffffffff7ffffffffffff8000000000002e0000000000041fffffffffff34094000000000025bffffffffff9bc000000069ffffffffffffb000000000000ffffffffffffbe0000000000018ffffffffffd59000000000002e09000000000004cbffffffffff13c000000080ffffffffffffd0000000000002000000000002effffffffffff800000000000c9ffffffffffff8, 120, 8, 79, 756, by decide +kernel⟩
private def c128 : Checked := ⟨0x880000000000613ffffffffffd2c00000006800000000000040000000000002fffffffffffe0fffffffffffebfffffffffff60ffffffffffeb40980000000000008000000000027c00000005ffffffffffffff0000000000001ffffffffffffa00000000000000000000000066fffffffffffc2088000000000003c000000000014c00000005effffffffffff80000000000005ffffffffffffe000000000001b00000000000680000000000040093ffffffffff56fffffffffffb2400000005f00000000000030000000000000000000000001cfffffffffff91fffffffffff3f000000000014a088000000000082400000000008c40000000600000000000008ffffffffffffdfffffffffffe600000000000300000000000017000000000000208c000000000024c0000000000474000000067ffffffffffffeffffffffffffdffffffffffff2fffffffffffc900000000001570000000000111087ffffffffffc93ffffffffff33c000000060ffffffffffffd00000000000020000000000018ffffffffffff6000000000001c000000000005c09800000000000c3ffffffffff88400000006bffffffffffffc00000000000100000000000008fffffffffffe200000000001e6fffffffffff07, 128, 8, 77, 778, by decide +kernel⟩
private def c136 : Checked := ⟨0x83ffffffffffec400000000001c800000004a00000000000000000000000002fffffffffffc1000000000000d000000000003400000000000d707c00000000001100000000000490000000054ffffffffffff9ffffffffffffb000000000000cfffffffffffc7000000000015e000000000009709800000000000a00000000000550000000050fffffffffffffffffffffffffb0000000000067fffffffffffb5ffffffffffcf9000000000012909400000000005bfffffffffff28400000005dffffffffffffcffffffffffff9fffffffffffbe0000000000043fffffffffff20fffffffffff4408000000000004c7ffffffffffd440000000580000000000003000000000000500000000000090000000000037fffffffffff39fffffffffffe8093ffffffffffe63ffffffffff8a8000000055fffffffffffffffffffffffffa000000000001dfffffffffffe0fffffffffffec00000000000410940000000000134000000000053c00000006300000000000030000000000000fffffffffffdefffffffffffe600000000000520000000000051097ffffffffff9f000000000002e000000005d00000000000040000000000009000000000000cffffffffffff7fffffffffff6afffffffffff46, 136, 8, 75, 795, by decide +kernel⟩
private def c144 : Checked := ⟨0x68000000000080c0000000000664000000053ffffffffffff7ffffffffffffcfffffffffffdaffffffffffffffffffffffffeffffffffffff5007c00000000004f3ffffffffff9a0000000052ffffffffffffeffffffffffffcfffffffffffbeffffffffffff5fffffffffffe0fffffffffffad09fffffffffff860000000000016400000004dffffffffffffd00000000000030000000000003000000000001ffffffffffffc60000000000073080000000000049c00000000009a800000004e0000000000001ffffffffffffe000000000002cfffffffffffc5fffffffffffb5fffffffffffca0a3fffffffffeda0000000000071c00000004f000000000000400000000000030000000000054ffffffffffffafffffffffff7100000000000d3084000000000042bffffffffff1ec000000051ffffffffffffe0000000000000000000000002dffffffffffff20000000000061fffffffffffaf09bffffffffff93800000000009180000000530000000000002ffffffffffffafffffffffffe0fffffffffffaefffffffffffcd00000000000780780000000000893ffffffffffa7c000000055ffffffffffffb00000000000010000000000050000000000000200000000000b9fffffffffffbd, 144, 8, 73, 814, by decide +kernel⟩
private def c152 : Checked := ⟨0x8fffffffffff83bffffffffffa6800000004affffffffffffdffffffffffff70000000000021fffffffffffe8ffffffffffebf0000000000007097ffffffffff813ffffffffff6dc00000004900000000000030000000000004ffffffffffffb0000000000039000000000006600000000000ec07000000000009f400000000010a8000000044000000000000300000000000030000000000006000000000000a0000000000012000000000003a080000000000017ffffffffffeb24000000044000000000000100000000000030000000000069000000000004100000000001ab000000000021e09bffffffffffd87fffffffffffac000000046ffffffffffff90000000000000fffffffffffa0fffffffffffba000000000017300000000001580780000000000db800000000010a000000004d00000000000010000000000000fffffffffffeefffffffffffcd000000000002efffffffffff0a09bfffffffffec6bffffffffff6ec000000044ffffffffffff9ffffffffffffdffffffffffff0fffffffffffec00000000000dc00000000000ab09bffffffffff5e3ffffffffff7ac00000004900000000000010000000000004ffffffffffff8000000000005dfffffffffffc600000000001e6, 152, 8, 72, 835, by decide +kernel⟩
private def c160 : Checked := ⟨0x5c0000000000d08000000000010000000003e0000000000001ffffffffffffe000000000003d0000000000014fffffffffff4a00000000000d6078000000000076c000000000160c00000003f000000000000500000000000080000000000028000000000002400000000001ea00000000001a7083ffffffffffe3fffffffffff9b800000003ffffffffffffffffffffffffff8fffffffffffe90000000000030000000000005fffffffffffe7807c000000000049800000000002a0000000041ffffffffffffc0000000000002fffffffffffebffffffffffff6fffffffffffcf0000000000037097ffffffffffa37ffffffffffca4000000044ffffffffffffbffffffffffff7fffffffffffdcfffffffffffe5000000000011000000000000f8087ffffffffffb40000000000013c000000041ffffffffffffbffffffffffffcfffffffffffddfffffffffffff00000000000a5fffffffffff9c0600000000000e3000000000003c400000003d00000000000000000000000001fffffffffffcd000000000002ffffffffffff59000000000000d08bffffffffffa7c0000000000100000000043ffffffffffffdffffffffffffcfffffffffffe40000000000020000000000004effffffffffee3, 160, 8, 70, 851, by decide +kernel⟩
private def c168 : Checked := ⟨0x840000000000c2c0000000000710000000036fffffffffffff0000000000000fffffffffffbf00000000000520000000000026fffffffffffc40780000000000478000000000006800000003e000000000000800000000000040000000000041000000000001600000000000ee000000000008708fffffffffffbe3ffffffffff240000000036000000000000300000000000010000000000002000000000003100000000000b8000000000001708fffffffffffac400000000001d000000003a0000000000002ffffffffffffd0000000000008fffffffffffe4fffffffffff6c0000000000028087ffffffffffbc800000000005c000000003c00000000000060000000000002fffffffffffed000000000007600000000001fd000000000000a07bffffffffffbcfffffffffff29800000003afffffffffffff0000000000004fffffffffffeffffffffffffb5ffffffffffecbffffffffffee40780000000001d9000000000020900000000430000000000002ffffffffffffefffffffffffccfffffffffffcd0000000000046ffffffffffff5093fffffffffeb5bfffffffffedd00000000420000000000001ffffffffffffcfffffffffffd60000000000015fffffffffffef00000000000ce, 168, 8, 69, 868, by decide +kernel⟩
private def c176 : Checked := ⟨0x6c0000000000bac00000000008a8000000033ffffffffffffcffffffffffffbfffffffffffe8fffffffffffeefffffffffffa40000000000000083ffffffffffdb3ffffffffff724000000037ffffffffffffefffffffffffff000000000001b000000000002b0000000000002000000000002508fffffffffff5a3ffffffffff5d400000003affffffffffffdffffffffffffd000000000002afffffffffffeafffffffffffe1fffffffffffe306800000000002ec0000000000adc00000002f0000000000000ffffffffffffe0000000000007ffffffffffffffffffffffffe3000000000000f083ffffffffffa1800000000005ec00000003200000000000020000000000002fffffffffffb0ffffffffffff90000000000026fffffffffff7e087ffffffffffb3c0000000000200000000039000000000000100000000000020000000000004fffffffffffcdfffffffffff95fffffffffff54093ffffffffff7efffffffffffbe400000003cffffffffffffbffffffffffffb0000000000001000000000001bfffffffffff35ffffffffffec5080000000000022fffffffffffef00000000380000000000005ffffffffffffcffffffffffff7ffffffffffffdfffffffffffaf000000000006a, 176, 8, 67, 885, by decide +kernel⟩
private def c184 : Checked := ⟨0x8bffffffffffbb7ffffffffffbc000000002f0000000000005ffffffffffffdfffffffffffcbffffffffffffcfffffffffff75fffffffffff7a088000000000087ffffffffffff08000000029000000000000100000000000040000000000008000000000003b000000000002c0000000000036077ffffffffff787fffffffffffc8000000032ffffffffffffbffffffffffffffffffffffffadfffffffffffbe00000000000b0000000000012807bffffffffffefffffffffffff34000000034ffffffffffffeffffffffffffc000000000005affffffffffff8fffffffffff22000000000004a09fffffffffffb77ffffffffffe44000000036fffffffffffffffffffffffffdfffffffffffa8fffffffffffedfffffffffffc1fffffffffffb90640000000000d3c000000000080000000002cffffffffffffd0000000000006000000000004ffffffffffffc200000000002cdfffffffffffa309ffffffffffea27ffffffffff4180000000320000000000000ffffffffffffd000000000004f0000000000008ffffffffffef4000000000008a08fffffffffffc17ffffffffffdf4000000034ffffffffffffeffffffffffffa0000000000023ffffffffffff5fffffffffff8bfffffffffff80, 184, 8, 66, 905, by decide +kernel⟩
private def c192 : Checked := ⟨0x840000000001044000000000090800000002700000000000020000000000005ffffffffffff30000000000047000000000006ffffffffffffc507c000000000029bffffffffff620000000028fffffffffffff0000000000000fffffffffffc0000000000002b0000000000055fffffffffff3e08bffffffffffd0bffffffffff2a400000002e00000000000020000000000004fffffffffff910000000000002fffffffffff6afffffffffff5808000000000001480000000000f7c00000002dffffffffffffa00000000000060000000000044000000000003dfffffffffff8f00000000000b1083ffffffffff6d000000000002f000000002e0000000000001ffffffffffffe0000000000000ffffffffffffcfffffffffffd8000000000003306ffffffffffff97fffffffffff180000000330000000000002ffffffffffff60000000000058ffffffffffff2ffffffffffe38fffffffffffc307bffffffffffef7ffffffffff598000000029ffffffffffffe0000000000002ffffffffffff9fffffffffffd60000000000212fffffffffff3007fffffffffffcec0000000000b50000000038fffffffffffffffffffffffffd0000000000032fffffffffffc1fffffffffffbb0000000000064, 192, 8, 65, 917, by decide +kernel⟩
private def c200 : Checked := ⟨0x70000000000014800000000000bc00000002cfffffffffffff000000000000200000000000260000000000009fffffffffffe2000000000004608bfffffffffeda7ffffffffff43c000000028ffffffffffffd00000000000000000000000037fffffffffffd60000000000051000000000004a06fffffffffffd3bffffffffffed000000002c00000000000020000000000004fffffffffffbe000000000000ffffffffffff64fffffffffff3a0600000000000690000000000074000000002bffffffffffffeffffffffffffffffffffffffaafffffffffffb9fffffffffffae000000000004d087ffffffffff0e3ffffffffff088000000025ffffffffffffeffffffffffffd000000000001d0000000000000000000000003efffffffffffcd0740000000000d840000000000244000000030fffffffffffffffffffffffffdfffffffffffc4fffffffffffef0000000000072fffffffffffc30780000000000c6000000000014c80000000300000000000001ffffffffffffcfffffffffff94fffffffffffd60000000000165fffffffffffcd087fffffffffecc3fffffffffe63c00000002f0000000000000ffffffffffffc00000000000140000000000005fffffffffff720000000000008, 200, 8, 65, 934, by decide +kernel⟩
private def c208 : Checked := ⟨0x7800000000007d80000000000578000000029ffffffffffffb0000000000001fffffffffffd5fffffffffffd5000000000006c000000000001f08bffffffffff3bc000000000052800000002c0000000000008ffffffffffffd000000000000200000000000270000000000057fffffffffff8405c0000000000c2000000000007280000000250000000000002ffffffffffffe0000000000007fffffffffffe8fffffffffffc1ffffffffffff8077ffffffffffd07ffffffffff9d800000002300000000000020000000000003000000000001efffffffffffc0fffffffffff58ffffffffffee60700000000000778000000000076400000002c0000000000001ffffffffffffefffffffffffa8fffffffffffff00000000000fafffffffffff2606c000000000013000000000002180000000260000000000001ffffffffffffefffffffffffcf00000000000120000000000045fffffffffff43060000000000050400000000005dc000000023ffffffffffffe00000000000040000000000035fffffffffffae000000000010dfffffffffff7808c00000000001e7ffffffffffb240000000280000000000008ffffffffffffffffffffffffb8fffffffffffdf000000000004fffffffffffe21, 208, 8, 64, 944, by decide +kernel⟩
private def c216 : Checked := ⟨0x54000000000067000000000001c0000000020ffffffffffffbffffffffffffdffffffffffffbffffffffffffb0000000000060000000000009c073fffffffffff28000000000012000000002600000000000070000000000001fffffffffff9a0000000000043fffffffffff6cfffffffffff7d083ffffffffffeb3ffffffffffd0400000002bfffffffffffff00000000000010000000000069fffffffffffc40000000000082fffffffffff4e093ffffffffff87ffffffffffff30000000026fffffffffffff0000000000002fffffffffffe2fffffffffff9700000000000b9fffffffffff9108fffffffffff57fffffffffffca0000000028ffffffffffffe00000000000030000000000020ffffffffffff900000000000d5fffffffffff770540000000000d8fffffffffffcec00000002200000000000010000000000003fffffffffffccfffffffffffd6fffffffffffbbfffffffffffd8087ffffffffff7040000000000610000000025ffffffffffffcffffffffffffd0000000000015fffffffffffe9000000000004ffffffffffffb206c000000000058fffffffffffbe00000000270000000000001ffffffffffffffffffffffffcd000000000002a0000000000092fffffffffff54, 216, 8, 62, 966, by decide +kernel⟩
private def c224 : Checked := ⟨0x73fffffffffffa4000000000085000000001c00000000000040000000000000fffffffffffd700000000000140000000000038fffffffffffef06c0000000000137ffffffffffc3c00000002900000000000020000000000007fffffffffffd40000000000000ffffffffffee2fffffffffffe406fffffffffffba8000000000059c0000000220000000000001ffffffffffffc000000000008ffffffffffffa3ffffffffffe3b00000000001bc078000000000014bffffffffffb4400000002500000000000040000000000003000000000001600000000000360000000000095000000000005105c00000000003a00000000000490000000026ffffffffffffd0000000000004fffffffffffda0000000000004fffffffffffa6fffffffffffec087ffffffffff70c0000000000cfc000000023ffffffffffffe0000000000000fffffffffffbfffffffffffffaffffffffffff9000000000001807800000000005dfffffffffffb0c0000000210000000000002000000000000300000000000110000000000031000000000001cfffffffffffa4070000000000014ffffffffffff20000000025000000000000100000000000000000000000067fffffffffffd8ffffffffffff60000000000072, 224, 8, 61, 981, by decide +kernel⟩
private def c232 : Checked := ⟨0x7bffffffffff91800000000008d000000001f0000000000001ffffffffffff9000000000001b0000000000008fffffffffffd5000000000000406400000000005bbffffffffff44c00000001dfffffffffffffffffffffffffcfffffffffffe9ffffffffffff9000000000006dfffffffffff98077ffffffffffcb3fffffffffff4c000000025fffffffffffffffffffffffffafffffffffff73fffffffffffa3fffffffffffa2fffffffffff87064000000000040ffffffffffff2c00000001c0000000000001ffffffffffffc000000000002700000000000440000000000053000000000003807000000000000d800000000003180000000200000000000000fffffffffffff000000000004700000000000080000000000071fffffffffff7b083ffffffffff72800000000004800000000240000000000001ffffffffffffcfffffffffffe5fffffffffff99ffffffffffe61ffffffffffff905c00000000004dfffffffffffd70000000025ffffffffffffc0000000000002000000000000f000000000006dfffffffffffa000000000000dc070000000000019bffffffffff78c00000001600000000000020000000000000000000000002900000000000120000000000005fffffffffffc6, 232, 8, 61, 994, by decide +kernel⟩
private def c240 : Checked := ⟨0x7fffffffffff82bfffffffffffb800000001c00000000000040000000000000fffffffffffc500000000000060000000000062fffffffffff21083ffffffffff8ebffffffffff85000000001c0000000000001ffffffffffffe0000000000016fffffffffffc9fffffffffffaefffffffffff8a060000000000071fffffffffffc2000000001effffffffffffb00000000000020000000000010fffffffffffd60000000000057fffffffffff4806fffffffffffe8ffffffffffff3800000001900000000000000000000000003000000000000f000000000001f0000000000064fffffffffffd3073ffffffffffdb7ffffffffffd14000000020ffffffffffffeffffffffffffcfffffffffffd500000000000120000000000059fffffffffff9d0680000000000173ffffffffffeb0000000022ffffffffffffe0000000000001000000000002afffffffffff9500000000000e4fffffffffff520640000000000713fffffffffff1800000001b00000000000010000000000006fffffffffffc60000000000005ffffffffffeddfffffffffffaa06000000000003bfffffffffffb4000000001f0000000000000ffffffffffffe0000000000046000000000001bfffffffffffabfffffffffffaf, 240, 8, 60, 1006, by decide +kernel⟩
private def c248 : Checked := ⟨0x6ffffffffffffefffffffffffdb800000001effffffffffffbfffffffffffff0000000000017fffffffffffe700000000000aefffffffffffb5068000000000004c000000000044c00000001cfffffffffffff00000000000000000000000049000000000003c0000000000095fffffffffffc6068000000000049fffffffffff07400000002300000000000010000000000006ffffffffffff200000000000160000000000018ffffffffffff30680000000000504000000000025000000001d0000000000001ffffffffffffb0000000000031ffffffffffff6fffffffffff9a0000000000088058000000000055fffffffffff87000000001affffffffffffdfffffffffffff0000000000010fffffffffffed0000000000000fffffffffffa9068000000000057000000000003c8000000020ffffffffffffcffffffffffffe0000000000040000000000000efffffffffff6dfffffffffff8f07fffffffffff69c00000000006ac00000001e0000000000000ffffffffffffffffffffffffb3fffffffffffe80000000000073000000000001405c00000000005abffffffffffdf800000001d00000000000020000000000003fffffffffffca000000000003dfffffffffff9efffffffffffa3, 248, 8, 60, 1021, by decide +kernel⟩
private def c256 : Checked := ⟨0x6ffffffffffff3400000000001f000000001bffffffffffffe0000000000002fffffffffffd80000000000020fffffffffff40000000000010a07bffffffffffc3ffffffffffff2c00000001afffffffffffff0000000000004fffffffffffe4fffffffffffe9fffffffffff25000000000003a06800000000000980000000000460000000018fffffffffffffffffffffffffbfffffffffffeafffffffffffe200000000000cc00000000000d905c0000000000a63ffffffffff57000000001a00000000000010000000000005fffffffffffe70000000000020fffffffffff33000000000001b083ffffffffff7780000000001054000000018ffffffffffff9ffffffffffffd000000000001efffffffffff5d000000000010a00000000000b20740000000000d9bfffffffffeb2400000001d000000000000100000000000000000000000030000000000001dffffffffffff9fffffffffff8f07fffffffffff25c0000000000e7400000001900000000000020000000000001fffffffffffd7000000000000d0000000000013fffffffffffc30700000000000233ffffffffffe6000000001dfffffffffffffffffffffffffc0000000000004000000000006400000000000a8000000000004e, 256, 8, 60, 1034, by decide +kernel⟩
private def c264 : Checked := ⟨0x6800000000005d40000000000520000000019ffffffffffffeffffffffffffffffffffffffcffffffffffffc5000000000007a00000000000e906800000000001ffffffffffffc3c0000000180000000000001ffffffffffffe0000000000016000000000002dffffffffffff8fffffffffff83067ffffffffffbb400000000001b8000000018ffffffffffffcffffffffffffe00000000000010000000000005fffffffffffb4000000000003906800000000000f0000000000006c000000019ffffffffffffefffffffffffff000000000004afffffffffffcbfffffffffff8800000000000c3070000000000015fffffffffffecc00000001800000000000000000000000002fffffffffffcfffffffffffff0ffffffffffff40000000000036064000000000032c000000000056c000000018ffffffffffffd0000000000000fffffffffffe9ffffffffffff9fffffffffff95000000000005e07bffffffffffbcc000000000027400000001dffffffffffffeffffffffffffd000000000006afffffffffffd1fffffffffff5d00000000000620580000000000443ffffffffffddc00000001cffffffffffffd00000000000000000000000047000000000002700000000000e3fffffffffff12, 264, 8, 58, 1048, by decide +kernel⟩
private def c272 : Checked := ⟨0x8bffffffffff75c00000000000040000000160000000000004fffffffffffff000000000004c000000000000cfffffffffffc200000000000cb0640000000000107ffffffffffd8400000001a0000000000000fffffffffffff00000000000260000000000010000000000004b00000000000b3073ffffffffffedbfffffffffff700000000150000000000002000000000000100000000000260000000000004000000000008efffffffffffbf070000000000018fffffffffffea000000001affffffffffffcffffffffffffefffffffffffecfffffffffffee00000000000670000000000054064000000000012c000000000009800000001900000000000000000000000001fffffffffffab000000000001f0000000000037fffffffffffed0600000000000303ffffffffffb100000000180000000000003ffffffffffffe000000000002ffffffffffffe6fffffffffffae0000000000096074000000000007fffffffffffea80000000170000000000000ffffffffffffefffffffffffd20000000000058000000000000ffffffffffff9a073ffffffffff8a8000000000013800000001b00000000000000000000000003fffffffffffee0000000000014fffffffffffd90000000000057, 272, 8, 57, 1059, by decide +kernel⟩
private def c280 : Checked := ⟨0x5c0000000000810000000000002800000001c0000000000001ffffffffffffc000000000003cfffffffffffba00000000000adffffffffffec805fffffffffffc53ffffffffffc58000000014ffffffffffffb0000000000000fffffffffffec0000000000040fffffffffff4300000000000d3077ffffffffff6000000000000484000000019fffffffffffffffffffffffffc0000000000023fffffffffffc50000000000064000000000000705400000000008e3ffffffffff7d800000001700000000000010000000000000fffffffffffd4fffffffffffcffffffffffffc9fffffffffffbb07bffffffffffbdc0000000000600000000016ffffffffffffeffffffffffffa0000000000044fffffffffffedfffffffffff480000000000015063fffffffffff77ffffffffff7f0000000018ffffffffffffd0000000000000ffffffffffff90000000000002fffffffffff4c000000000006b07bffffffffffb08000000000049000000001afffffffffffffffffffffffffd0000000000014fffffffffffe5fffffffffffec000000000003907000000000000a000000000004dc000000012ffffffffffffeffffffffffff800000000000410000000000022ffffffffffecdffffffffffe8a, 280, 8, 56, 1074, by decide +kernel⟩
private def c288 : Checked := ⟨0x77ffffffffffa57ffffffffffc7800000001600000000000030000000000003000000000001f00000000000480000000000041000000000004b05c000000000051000000000002ac00000000c0000000000001ffffffffffffe0000000000018000000000001d0000000000006ffffffffffff804c0000000000163ffffffffffdc800000001300000000000020000000000001000000000002cfffffffffffb7fffffffffff92fffffffffffb7067ffffffffffa3400000000006a000000001bfffffffffffffffffffffffffe0000000000005fffffffffffc30000000000019ffffffffffee30600000000000073ffffffffffcc4000000016ffffffffffffe000000000000100000000000290000000000038fffffffffffe2ffffffffffffc0680000000000027ffffffffffd6c000000016ffffffffffffeffffffffffffefffffffffffed0000000000000000000000002afffffffffffc305800000000001400000000000094000000017ffffffffffffe00000000000020000000000041fffffffffffe4000000000013cfffffffffff7f06fffffffffffecbffffffffffce8000000016ffffffffffffd0000000000002fffffffffffe5000000000006cfffffffffff89000000000000e, 288, 8, 55, 1090, by decide +kernel⟩
private def c296 : Checked := ⟨0x7fffffffffffce8000000000036c00000001400000000000020000000000002ffffffffffffefffffffffff60fffffffffff43fffffffffff2a073ffffffffffc2000000000000cc0000000170000000000002ffffffffffffafffffffffffd3000000000007efffffffffffd2ffffffffffeef06000000000004bc0000000000158000000014fffffffffffff0000000000000fffffffffffb00000000000029000000000002afffffffffffd9060000000000012bfffffffffffd4000000010fffffffffffff0000000000000000000000002a00000000000610000000000082fffffffffffe106c000000000003fffffffffffe940000000140000000000002fffffffffffffffffffffffff0ffffffffffff70000000000041fffffffffffcc06bffffffffffed00000000000494000000014fffffffffffff000000000000000000000000040000000000032000000000001b000000000005105c00000000004c7ffffffffff95c00000001400000000000020000000000000fffffffffffd2fffffffffffac0000000000039fffffffffffbb077fffffffffffe3ffffffffffb78000000015ffffffffffffbffffffffffffefffffffffffee00000000000150000000000031ffffffffffffe, 296, 8, 55, 1104, by decide +kernel⟩
private def c304 : Checked := ⟨0x67ffffffffffe8c00000000000f000000001200000000000030000000000005fffffffffffe1fffffffffffd9fffffffffff77fffffffffffea06c00000000000cfffffffffffaf0000000012ffffffffffffeffffffffffffefffffffffffd5fffffffffffb600000000000e6000000000007a067ffffffffffd2c00000000003b000000000fffffffffffffcfffffffffffff0000000000001ffffffffffffbffffffffffff3ffffffffffff8067ffffffffffe500000000000310000000014000000000000300000000000010000000000072000000000001c000000000002d000000000005b0500000000000a5bffffffffff90400000001300000000000030000000000000fffffffffffcf000000000000efffffffffffa9fffffffffffe406fffffffffffcdc00000000003040000000130000000000001ffffffffffffffffffffffffdffffffffffffc5ffffffffffff2ffffffffffff305000000000003c3ffffffffffc8000000001800000000000020000000000002fffffffffffb0fffffffffffbefffffffffff0a0000000000017083ffffffffff8c800000000000e8000000014ffffffffffffdfffffffffffff000000000003afffffffffffb8000000000009cfffffffffff69, 304, 8, 54, 1115, by decide +kernel⟩
private def c312 : Checked := ⟨0x5c000000000065fffffffffffe58000000010fffffffffffffffffffffffffd0000000000035fffffffffffebfffffffffffa700000000000690640000000000044000000000037000000000effffffffffffdffffffffffffb000000000001c00000000000130000000000038000000000002d077ffffffffff4b800000000001e000000001200000000000000000000000004fffffffffffec0000000000046fffffffffff8e000000000015c068000000000022800000000001200000000100000000000000ffffffffffffd000000000001bfffffffffffddfffffffffff1cfffffffffff9c05c000000000058fffffffffffbcc000000012fffffffffffff00000000000000000000000004ffffffffffffcfffffffffffe5000000000003a0540000000000207ffffffffffe4c000000014fffffffffffffffffffffffffb00000000000200000000000043fffffffffffcafffffffffff3606bffffffffffe23fffffffffff84000000011ffffffffffffdffffffffffffe0000000000001fffffffffffef000000000000c000000000006605c0000000000317ffffffffffea400000001b000000000000000000000000010000000000062000000000000c000000000007a0000000000012, 312, 8, 53, 1127, by decide +kernel⟩
private def c320 : Checked := ⟨0x6fffffffffffc6fffffffffffcdc0000000110000000000002ffffffffffffc0000000000011000000000000ffffffffffffce000000000002405c00000000001cffffffffffff1400000001000000000000020000000000002000000000000a0000000000038000000000000f00000000000460700000000000143ffffffffffd5800000001100000000000010000000000002000000000000effffffffffffe000000000005bffffffffffff8070000000000003bffffffffffe9800000000dffffffffffffefffffffffffff0000000000004fffffffffffe3ffffffffffff7000000000000805c0000000000450000000000011c00000001700000000000000000000000003fffffffffffd1fffffffffffdafffffffffff58fffffffffffca05c00000000000580000000000058000000015ffffffffffffefffffffffffff000000000002b0000000000078fffffffffffa2fffffffffff3205bffffffffffad40000000000818000000016ffffffffffffa0000000000003fffffffffffe00000000000017fffffffffffbe000000000003405c00000000001dfffffffffff91c00000000f000000000000100000000000000000000000004fffffffffffe8fffffffffffca0000000000040, 320, 8, 53, 1141, by decide +kernel⟩
private def c328 : Checked := ⟨0x5000000000002c3ffffffffffeac00000000c000000000000400000000000040000000000027fffffffffffdbfffffffffffb1000000000003d05bffffffffffe74000000000030800000000f0000000000002ffffffffffffcfffffffffffedfffffffffffd200000000000130000000000073064000000000028400000000000c4000000012ffffffffffffd0000000000002fffffffffffc9000000000000cfffffffffffed00000000000c306400000000001cbfffffffffffc000000001400000000000010000000000001fffffffffffdefffffffffffe7ffffffffffff4fffffffffff5a073ffffffffff8d0000000000012800000000cffffffffffffeffffffffffff8000000000003effffffffffffffffffffffff7a000000000001c0600000000000334000000000016400000001500000000000000000000000003fffffffffffce0000000000009fffffffffff4900000000000b8060000000000034400000000002dc000000010ffffffffffffe0000000000001ffffffffffffe000000000000ffffffffffff81fffffffffffde067ffffffffffe9400000000000d800000000e0000000000002000000000000200000000000310000000000018fffffffffffe7fffffffffff43, 328, 8, 52, 1152, by decide +kernel⟩
private def c336 : Checked := ⟨0x6bfffffffffffac00000000000d40000000130000000000005fffffffffffff0000000000003fffffffffffd1fffffffffff99fffffffffffc706bffffffffffd67ffffffffffe7c00000000bffffffffffffb000000000000100000000000130000000000047ffffffffffef9000000000002406000000000000a3ffffffffffdfc0000000110000000000000ffffffffffffcfffffffffffcdfffffffffffe3fffffffffffc0000000000000b053fffffffffff0800000000003a000000000e00000000000000000000000004ffffffffffff7ffffffffffff0fffffffffffc1fffffffffffb7078000000000013fffffffffffc2c00000000d00000000000010000000000000fffffffffffbb0000000000008000000000001e0000000000010067ffffffffffe03ffffffffffe30000000012ffffffffffffdfffffffffffffffffffffffff0000000000000f000000000003d000000000005d05c0000000000044000000000041800000000fffffffffffffefffffffffffff0000000000016ffffffffffffa00000000000c1fffffffffffe0067ffffffffffc7fffffffffffef8000000012fffffffffffff000000000000200000000000270000000000032000000000005b0000000000027, 336, 8, 52, 1166, by decide +kernel⟩
private def c344 : Checked := ⟨0x540000000000494000000000096c00000000e00000000000010000000000005fffffffffff97fffffffffffe0fffffffffff01000000000006b058000000000071fffffffffffa1400000000effffffffffffeffffffffffffe0000000000026000000000001cffffffffffff2fffffffffffce05800000000000ac000000000062800000000fffffffffffffcffffffffffffb000000000002e0000000000038fffffffffff28fffffffffff0106fffffffffffae000000000001b400000000c00000000000030000000000001ffffffffffffcffffffffffff70000000000015ffffffffffff705ffffffffffff83ffffffffffb58000000013fffffffffffffffffffffffffa0000000000023fffffffffffc6fffffffffffaa00000000000850440000000000a3400000000003bc000000012ffffffffffffcffffffffffffefffffffffffa8fffffffffffb600000000000b8000000000007b06bffffffffffb6fffffffffff99000000000fffffffffffffe0000000000002fffffffffffb6fffffffffffd8fffffffffffea000000000004006fffffffffffd44000000000015400000001000000000000010000000000001fffffffffffd80000000000015fffffffffffa2fffffffffffed, 344, 8, 52, 1180, by decide +kernel⟩
private def c352 : Checked := ⟨0x400000000000463fffffffffffc400000000effffffffffffe0000000000001fffffffffffeafffffffffffeefffffffffffc0000000000002d064000000000006bffffffffffe500000000110000000000002ffffffffffffefffffffffffe7000000000002f0000000000031fffffffffff6505fffffffffffd1fffffffffffbc400000000e0000000000000ffffffffffffb000000000000dfffffffffffc3fffffffffff4300000000000710540000000000404000000000073000000000dfffffffffffff00000000000010000000000025000000000002f00000000000200000000000043073ffffffffffb77ffffffffff52c00000000fffffffffffffe0000000000002fffffffffffe9fffffffffffe8000000000002afffffffffff96060000000000076000000000005b80000000110000000000001ffffffffffffdfffffffffffeeffffffffffff70000000000000000000000003505bffffffffffa8bffffffffffb4400000000e00000000000010000000000001ffffffffffff4000000000000dfffffffffffe2ffffffffffffe073ffffffffffe43ffffffffffdc00000000130000000000000000000000000100000000000410000000000002ffffffffffff4fffffffffffb7, 352, 8, 52, 1190, by decide +kernel⟩
private def c360 : Checked := ⟨0x5ffffffffffff9800000000000c800000000ffffffffffffffffffffffffffefffffffffffeb000000000003dffffffffffffcfffffffffff9a063fffffffffff7bffffffffffeb800000000e00000000000000000000000000fffffffffffc3ffffffffffff00000000000024000000000002c073ffffffffffd07ffffffffffd6000000000f0000000000001ffffffffffffffffffffffffceffffffffffff4000000000001e00000000000230500000000000534000000000011800000000cffffffffffffdffffffffffffd000000000005d000000000007dfffffffffff1efffffffffff0307bffffffffff8bfffffffffffe6c000000010ffffffffffffe0000000000003ffffffffffff4fffffffffffee000000000005bfffffffffff7c05bfffffffffff5bffffffffffd9c00000000fffffffffffffbffffffffffffcfffffffffffc1ffffffffffffe00000000000d8000000000010106000000000000efffffffffffe8000000000fffffffffffffe0000000000000fffffffffffccfffffffffffebfffffffffffb1000000000007d07000000000000fffffffffffff14000000014000000000000200000000000000000000000013ffffffffffff3fffffffffffd2000000000001b, 360, 8, 50, 1202, by decide +kernel⟩
private def c368 : Checked := ⟨0x57ffffffffffce3ffffffffffbfc000000010ffffffffffffd0000000000000ffffffffffffeffffffffffffa000000000005dfffffffffff920740000000000120000000000009800000000bffffffffffffdffffffffffffe000000000000c00000000000040000000000040fffffffffff8e06fffffffffffc2bffffffffffd1800000000cfffffffffffffffffffffffffbfffffffffffa3fffffffffffb7000000000007c000000000000f04c000000000015800000000000ec00000000efffffffffffff00000000000000000000000060000000000000c0000000000088fffffffffffcd06fffffffffffed8000000000021c00000000d00000000000040000000000001000000000003ffffffffffffef000000000004b000000000009e05800000000001bbfffffffffff7c00000000c0000000000000fffffffffffff00000000000270000000000026ffffffffffff6000000000001c05fffffffffffda000000000002e800000000affffffffffffdfffffffffffff000000000005f000000000002b0000000000007fffffffffff7b054000000000007bffffffffffb7800000001300000000000010000000000002fffffffffffec00000000000570000000000086fffffffffffb9, 368, 8, 50, 1216, by decide +kernel⟩
private def c376 : Checked := ⟨0x6000000000001b8000000000061400000000affffffffffffeffffffffffffe0000000000007fffffffffffeafffffffffffa3000000000003906000000000005cbfffffffffefd0000000010ffffffffffffd0000000000002fffffffffff98000000000000ffffffffffff7c000000000010105bffffffffffa00000000000021400000000cffffffffffffeffffffffffffc0000000000045ffffffffffff8fffffffffffa2fffffffffffeb057ffffffffffe53ffffffffffac000000000ffffffffffffff00000000000010000000000008fffffffffffdd0000000000093fffffffffffdf06bffffffffffe7bffffffffffd9c00000000b00000000000050000000000000fffffffffffc300000000000430000000000034fffffffffffda05800000000004f0000000000061400000000900000000000000000000000001000000000000600000000000170000000000025000000000002804bfffffffffff43fffffffffff2000000000e0000000000000fffffffffffff00000000000420000000000040fffffffffff36fffffffffff9705000000000003a400000000002a80000000110000000000003fffffffffffff0000000000015fffffffffffb4fffffffffff010000000000078, 376, 8, 50, 1226, by decide +kernel⟩
private def c384 : Checked := ⟨0x6400000000003f8000000000014800000000800000000000020000000000004000000000000b0000000000005000000000010e000000000009f058000000000025bffffffffffd0000000000efffffffffffff000000000000000000000000240000000000029ffffffffffff4000000000001906fffffffffffb03ffffffffffa1000000000bfffffffffffff0000000000001fffffffffffc4fffffffffffeefffffffffff6c000000000002905bffffffffffdd3ffffffffffdd400000000bffffffffffffdffffffffffffe000000000004e0000000000007fffffffffff9cfffffffffff5906bffffffffffd8000000000003d400000000fffffffffffffdffffffffffffcffffffffffff8fffffffffffa00000000000025000000000009e0480000000000453ffffffffffee800000000dffffffffffffeffffffffffffdfffffffffffd0fffffffffffb10000000000047000000000006104bfffffffffff3c000000000005c00000000c000000000000000000000000000000000000029000000000003700000000000510000000000047067fffffffffff0bffffffffffe4800000000d000000000000000000000000010000000000006000000000000500000000000250000000000009, 384, 8, 49, 1234, by decide +kernel⟩
private def c392 : Checked := ⟨0x64000000000009bffffffffffcac00000000a000000000000000000000000000000000000023000000000000e000000000002c0000000000001077ffffffffff8a3fffffffffffe8000000012ffffffffffffaffffffffffffe000000000005b000000000000effffffffffec5fffffffffff2705bfffffffffff00000000000026800000000cffffffffffffcffffffffffffe00000000000170000000000001fffffffffffe5fffffffffffe306c000000000028bffffffffffd7800000000b00000000000000000000000003fffffffffffeb000000000000fffffffffffffd000000000006e0480000000000313ffffffffffbf400000000f0000000000003ffffffffffffd000000000003dfffffffffffcafffffffffff2c00000000000b8063fffffffffff1bffffffffff84400000000a0000000000000fffffffffffffffffffffffff10000000000032fffffffffffedfffffffffffda0400000000000570000000000002800000000c00000000000020000000000004fffffffffffed000000000000ffffffffffffc9000000000000406bffffffffffc48000000000029800000000e0000000000000fffffffffffff00000000000550000000000011fffffffffffa3fffffffffff3e, 392, 8, 48, 1248, by decide +kernel⟩
private def c400 : Checked := ⟨0x4c0000000000567ffffffffffedc00000000dffffffffffffd0000000000001fffffffffffad0000000000057fffffffffff3a00000000000be057ffffffffffe80000000000025000000000900000000000010000000000002000000000003d000000000003b000000000009600000000000f706000000000000ebffffffffffa1000000000cffffffffffffdfffffffffffffffffffffffffcfffffffffff5200000000000f1fffffffffffae054000000000000ffffffffffff6400000000800000000000020000000000000fffffffffffd000000000000180000000000011000000000003d064000000000000400000000002b000000000bfffffffffffff00000000000010000000000008ffffffffffff1000000000001cfffffffffffb3063ffffffffffebfffffffffffee400000000c00000000000020000000000000000000000000afffffffffffd1fffffffffffc7fffffffffffd005bffffffffffd50000000000009000000000afffffffffffffffffffffffffdfffffffffffcf0000000000057000000000001bfffffffffffb405bffffffffffef8000000000011400000000dffffffffffffd0000000000001fffffffffffd50000000000016000000000001f000000000003f, 400, 8, 47, 1258, by decide +kernel⟩
private def c408 : Checked := ⟨0x5fffffffffffb6000000000002ec00000000c00000000000030000000000003000000000001dfffffffffffc4fffffffffffceffffffffffff6057ffffffffffdd7ffffffffffda400000000c00000000000040000000000002ffffffffffff5ffffffffffff10000000000002fffffffffffc0067fffffffffff4800000000001a000000000a0000000000000fffffffffffff0000000000041fffffffffffc1fffffffffffedfffffffffffd705800000000001b4000000000014800000000bfffffffffffffffffffffffffeffffffffffffbfffffffffffd9fffffffffff9c000000000001d06c000000000009ffffffffffffb400000000dffffffffffffeffffffffffffd0000000000048000000000005efffffffffff6ffffffffffff14050000000000026000000000001c800000000affffffffffffc0000000000001000000000000bfffffffffffc30000000000046ffffffffffffa06fffffffffff9080000000000000000000010ffffffffffffdffffffffffffbfffffffffffef0000000000022fffffffffffd6fffffffffffd1057ffffffffffe4ffffffffffff18000000009ffffffffffffeffffffffffffffffffffffff99fffffffffffc9fffffffffffee0000000000006, 408, 8, 47, 1271, by decide +kernel⟩
private def c416 : Checked := ⟨0x540000000000037ffffffffffdd800000000bffffffffffffcffffffffffffffffffffffffebfffffffffffc800000000000380000000000041063ffffffffffe8c00000000003d400000000d000000000000300000000000000000000000023ffffffffffffafffffffffff920000000000074060000000000024fffffffffffc40000000009ffffffffffffeffffffffffffffffffffffffeefffffffffffb6fffffffffffe3ffffffffffff105400000000003e7ffffffffffdd800000000effffffffffffeffffffffffffefffffffffffed0000000000014fffffffffffec0000000000025063fffffffffffe3fffffffffffc800000000800000000000010000000000001fffffffffffd1000000000001f0000000000008ffffffffffffa057ffffffffffe5c00000000003d800000000d000000000000200000000000010000000000038fffffffffffe0fffffffffffd4000000000002904c0000000000317ffffffffff8d800000000b0000000000001fffffffffffff000000000000100000000000060000000000026000000000001d05800000000000fc00000000003d000000000bffffffffffffcffffffffffffffffffffffffecfffffffffffdefffffffffff9f0000000000017, 416, 8, 46, 1280, by decide +kernel⟩
private def c424 : Checked := ⟨0x5bffffffffffcbfffffffffffd5400000000b00000000000010000000000002fffffffffffbf00000000000200000000000011000000000005c05bffffffffffe1000000000004b000000000bffffffffffffcffffffffffffffffffffffffe30000000000031fffffffffff3d000000000002105400000000008d7ffffffffff90400000000cffffffffffffeffffffffffffefffffffffffb6fffffffffffd90000000000018000000000003304fffffffffffebc000000000010c00000000afffffffffffff0000000000000fffffffffffe1fffffffffffba0000000000014fffffffffffc10580000000000348000000000018c00000000b00000000000010000000000000000000000003f0000000000012fffffffffffe20000000000068063ffffffffffe97ffffffffffea000000000900000000000000000000000001ffffffffffff90000000000049ffffffffffff60000000000020060000000000017fffffffffffe6c0000000090000000000000ffffffffffffefffffffffffe4000000000004e000000000008bfffffffffff76067ffffffffffa6400000000005d800000000900000000000000000000000003ffffffffffff4fffffffffffd30000000000048fffffffffff89, 424, 8, 46, 1289, by decide +kernel⟩
private def c432 : Checked := ⟨0x4000000000008b7ffffffffff9d400000000bffffffffffffe00000000000020000000000056fffffffffffe400000000000bffffffffffff8506fffffffffff98800000000006d000000000b000000000000200000000000010000000000008000000000001900000000000290000000000042063ffffffffffe9c000000000005c000000009ffffffffffffeffffffffffffbffffffffffff9fffffffffffd6000000000007dfffffffffffd603ffffffffffff63fffffffffff78000000005fffffffffffffffffffffffffefffffffffffeffffffffffffe80000000000013000000000001905400000000000abffffffffffd9000000000b00000000000000000000000003fffffffffffe3000000000006bfffffffffffd7000000000003105800000000004b7ffffffffffdcc000000008ffffffffffffeffffffffffffcfffffffffffce00000000000200000000000005000000000000e04bfffffffffff5bfffffffffffec00000000cffffffffffffdffffffffffffdfffffffffffe9000000000000800000000000360000000000030064000000000005c00000000000ac00000000a00000000000020000000000000fffffffffffd00000000000003000000000003afffffffffff8d, 432, 8, 46, 1300, by decide +kernel⟩
private def c440 : Checked := ⟨0x4c0000000000077ffffffffffda400000000a00000000000000000000000000fffffffffffbd00000000000650000000000044000000000004405fffffffffffd9bfffffffffffa4000000008ffffffffffffeffffffffffffefffffffffffeb000000000000400000000000320000000000024054000000000023800000000000680000000070000000000001ffffffffffffffffffffffffecfffffffffffd3fffffffffffc6000000000000a04c000000000020bffffffffffe1c00000000b0000000000001ffffffffffffd0000000000021fffffffffffd3fffffffffff5a00000000000640580000000000147ffffffffffdd0000000009ffffffffffffeffffffffffffdfffffffffffb5fffffffffffef0000000000013000000000006305fffffffffffedc0000000000094000000008ffffffffffffeffffffffffffc0000000000035fffffffffffa5fffffffffff9900000000000a105fffffffffffef800000000001e400000000bfffffffffffff0000000000001ffffffffffff3000000000000e000000000000efffffffffffba0500000000000023ffffffffffc8c00000000affffffffffffdffffffffffffd00000000000600000000000034fffffffffff98fffffffffffa3, 440, 8, 46, 1310, by decide +kernel⟩
private def c448 : Checked := ⟨0x5bffffffffffdb00000000000150000000007fffffffffffffffffffffffffcffffffffffffb000000000005b000000000008dfffffffffffb6053ffffffffffd4bffffffffffe5800000000900000000000010000000000002fffffffffffeb00000000000140000000000019fffffffffffe805400000000000bbffffffffffbbc000000008ffffffffffffeffffffffffffefffffffffffe5fffffffffffe5000000000000d0000000000041053ffffffffffd5c00000000000c000000000bfffffffffffff0000000000001fffffffffffeb0000000000036fffffffffffff000000000001205bffffffffffee400000000004fc00000000700000000000010000000000000000000000001a0000000000021000000000003fffffffffffffe067ffffffffffd6bffffffffffcd800000000a00000000000010000000000001fffffffffffdb0000000000007fffffffffffcffffffffffffd50500000000000757ffffffffffc600000000080000000000000fffffffffffff0000000000004fffffffffffe4fffffffffffbbfffffffffffc705400000000000c000000000001d800000000a00000000000010000000000001fffffffffffe6fffffffffffff00000000000250000000000014, 448, 8, 46, 1318, by decide +kernel⟩
private def c456 : Checked := ⟨0x67ffffffffff904000000000025000000000cfffffffffffff0000000000002fffffffffffdefffffffffffa80000000000048fffffffffff8204c0000000000647ffffffffffe28000000006ffffffffffffeffffffffffffcfffffffffffd2fffffffffffc00000000000044000000000006005bfffffffffff3fffffffffffb24000000005000000000000100000000000000000000000011ffffffffffff9000000000000ffffffffffffde04bffffffffff884000000000044400000000c0000000000002fffffffffffff00000000000010000000000016ffffffffffffd0000000000038064000000000014fffffffffff9d000000000900000000000000000000000003fffffffffffd40000000000058fffffffffffe8000000000008e047fffffffffff24000000000006000000000a0000000000000fffffffffffff00000000000440000000000018fffffffffffedffffffffffffd05000000000005cc00000000001e800000000900000000000030000000000000ffffffffffff2fffffffffffd20000000000051000000000002c05c000000000007800000000004c800000000affffffffffffdffffffffffffdfffffffffffc6fffffffffff8e00000000001870000000000177, 456, 8, 46, 1329, by decide +kernel⟩
private def c464 : Checked := ⟨0x4c000000000004bffffffffffe880000000060000000000001000000000000100000000000020000000000001000000000002b000000000001a057ffffffffffe3400000000000e000000000bffffffffffffeffffffffffffd000000000000dfffffffffffd60000000000001000000000003d057ffffffffffe73ffffffffffd3c000000009000000000000100000000000000000000000065fffffffffffe100000000000370000000000041050000000000024bffffffffffb48000000009fffffffffffff0000000000001fffffffffffdb000000000002a0000000000022fffffffffffd805000000000001540000000000200000000004000000000000200000000000000000000000050fffffffffffbbfffffffffffca00000000000da05fffffffffffebfffffffffffe2c00000000bffffffffffffeffffffffffffffffffffffffc1fffffffffffcc000000000000c00000000000270580000000000253fffffffffff9000000000a0000000000000000000000000000000000000410000000000005fffffffffffa7000000000008005400000000001b000000000001cc00000000a0000000000000fffffffffffff0000000000012000000000006efffffffffffcffffffffffffca, 464, 8, 45, 1337, by decide +kernel⟩
private def c472 : Checked := ⟨0x5000000000001ec00000000002a4000000009ffffffffffffcffffffffffffffffffffffff88ffffffffffffaffffffffffff4000000000017d0580000000000433ffffffffffba8000000009fffffffffffffffffffffffffcfffffffffffdf000000000002cfffffffffffe4fffffffffffb4057fffffffffff4bffffffffffdd8000000009000000000000000000000000030000000000041fffffffffffad0000000000122fffffffffff2604c00000000002cc00000000001e00000000080000000000002fffffffffffff000000000002b0000000000014000000000000c0000000000026067fffffffffff2000000000000c4000000006ffffffffffffcffffffffffffcfffffffffffeafffffffffffe2000000000005f000000000004404400000000003b3ffffffffffdfc000000007ffffffffffffdffffffffffffe00000000000250000000000059fffffffffff6e000000000001705bffffffffffcb0000000000027400000000700000000000010000000000002fffffffffff9f000000000000bfffffffffff60fffffffffffcf04fffffffffffd400000000000118000000007000000000000100000000000000000000000027000000000005efffffffffff96fffffffffff80, 472, 8, 45, 1348, by decide +kernel⟩
private def c480 : Checked := ⟨0x580000000000143ffffffffffad800000000800000000000000000000000000fffffffffffb0000000000005affffffffffff4ffffffffffff8053fffffffffff77ffffffffffd9800000000800000000000040000000000000fffffffffff9f0000000000018fffffffffffc1fffffffffff6005400000000003c400000000005bc000000008fffffffffffff00000000000000000000000000fffffffffffdcfffffffffffd6ffffffffffff50540000000000153ffffffffffdec0000000090000000000003ffffffffffffffffffffffffe0fffffffffffc8fffffffffff40fffffffffffa8053ffffffffffa8000000000001b800000000c00000000000020000000000000ffffffffffff1000000000000000000000000060000000000023057fffffffffff93ffffffffffe440000000090000000000000ffffffffffffe0000000000037000000000000bffffffffffff5fffffffffffee05bfffffffffffc0000000000000c000000006000000000000200000000000000000000000018000000000000affffffffffff10000000000053057ffffffffffec3fffffffffff6c00000000c0000000000001000000000000100000000000130000000000012000000000004a000000000001b, 480, 8, 45, 1356, by decide +kernel⟩
private def c488 : Checked := ⟨0x680000000000093ffffffffffc9c000000008fffffffffffffffffffffffffb000000000000afffffffffffecfffffffffffee000000000003f05bfffffffffff07ffffffffffdd00000000060000000000002ffffffffffffffffffffffffc40000000000026000000000009ffffffffffffa405c0000000000017ffffffffffe7c00000000800000000000000000000000002fffffffffffe8fffffffffffe5000000000000c000000000000f054000000000009800000000000d800000000c000000000000400000000000000000000000083000000000002bffffffffffffc00000000000ba04bffffffffffe23fffffffffffa0000000007ffffffffffffd0000000000003000000000000000000000000300000000000030fffffffffffc404400000000003efffffffffffda8000000007000000000000200000000000030000000000005000000000004f000000000005f000000000005206bffffffffffe43ffffffffffd08000000009ffffffffffffafffffffffffff0000000000032000000000000bfffffffffffe000000000000ba0440000000000438000000000040400000000cffffffffffffeffffffffffffeffffffffffff9000000000004e0000000000044fffffffffffa4, 488, 8, 45, 1368, by decide +kernel⟩
private def c496 : Checked := ⟨0x5400000000003c7ffffffffffe1c0000000080000000000000fffffffffffffffffffffffff7fffffffffffb9fffffffffffc9000000000002a0480000000000303ffffffffffe9400000000a00000000000010000000000001000000000000e0000000000042000000000007dfffffffffffe405800000000001000000000000170000000007ffffffffffffefffffffffffff0000000000056000000000001dfffffffffffcd000000000001305bffffffffffcbbfffffffffffc80000000070000000000001fffffffffffff000000000002300000000000170000000000000000000000000b05bfffffffffffe000000000002f8000000008ffffffffffffe0000000000001000000000000ffffffffffff9800000000000a4fffffffffff6b057ffffffffffc7000000000002a800000000800000000000000000000000000fffffffffffd9fffffffffffef000000000000c0000000000004057ffffffffffbd7ffffffffffe9400000000c00000000000020000000000000ffffffffffffafffffffffff9afffffffffffab000000000000d040000000000080800000000002a0000000006fffffffffffffffffffffffffd000000000001e0000000000031fffffffffffc5fffffffffffbc, 496, 8, 45, 1376, by decide +kernel⟩
private def c504 : Checked := ⟨0x5fffffffffffd4bffffffffffcf4000000008ffffffffffffdfffffffffffff0000000000013fffffffffffe50000000000011fffffffffffa3067ffffffffffeac000000000004400000000700000000000000000000000003fffffffffffccffffffffffff90000000000044000000000009904800000000001ac00000000001f8000000007fffffffffffffffffffffffffc00000000000370000000000045fffffffffff87fffffffffff5b057ffffffffffee3ffffffffffdc4000000005ffffffffffffe00000000000000000000000044ffffffffffffc0000000000072fffffffffffca05fffffffffffa780000000000398000000005000000000000100000000000000000000000010ffffffffffffafffffffffffe9000000000000004400000000001fc00000000001d40000000080000000000000fffffffffffff000000000006a000000000001bffffffffffffd0000000000052053fffffffffff4400000000000fc000000008ffffffffffffd0000000000000ffffffffffff5fffffffffffeafffffffffffab0000000000062053ffffffffffc6c000000000019400000000400000000000000000000000000fffffffffffde000000000001efffffffffffcdfffffffffffea, 504, 8, 45, 1387, by decide +kernel⟩
private def c512 : Checked := ⟨0x48000000000000ffffffffffff50000000008fffffffffffffffffffffffffdfffffffffffdffffffffffffe900000000000070000000000035067ffffffffffdd7fffffffffff8800000000600000000000000000000000000000000000004efffffffffffccfffffffffffccfffffffffffb506800000000000a400000000001fc000000005ffffffffffffeffffffffffffffffffffffffeaffffffffffff70000000000020ffffffffffffc05000000000000f7ffffffffffcd8000000008ffffffffffffbffffffffffffdfffffffffffca0000000000000fffffffffffc9000000000002d0500000000000253ffffffffffee4000000006fffffffffffff0000000000000fffffffffff7efffffffffffa5fffffffffffd9000000000001f067ffffffffffd57ffffffffffda800000000cffffffffffffdffffffffffffd000000000000e0000000000021ffffffffffff5fffffffffff9b05ffffffffffff2800000000000cc000000005000000000000100000000000020000000000021fffffffffffcefffffffffffc8fffffffffffdd054000000000007bffffffffffe4c000000008ffffffffffffdffffffffffffd000000000004dfffffffffffdefffffffffffa4ffffffffffff4, 512, 8, 45, 1394, by decide +kernel⟩
private def c520 : Checked := ⟨0x4ffffffffffffffffffffffffe8800000000700000000000010000000000000fffffffffffe8fffffffffffd1fffffffffffb20000000000026054000000000032800000000000c400000000800000000000010000000000001fffffffffffe400000000000410000000000054fffffffffffe405bffffffffffc3fffffffffffe0000000000600000000000000000000000002fffffffffffd6fffffffffffdefffffffffffe7fffffffffffe5054000000000010c0000000000610000000008ffffffffffffe0000000000001fffffffffffe50000000000008fffffffffffe8000000000000c04fffffffffffa77ffffffffffdb000000000800000000000000000000000000fffffffffffe8fffffffffffc60000000000011000000000001c05c00000000000b4000000000016400000000700000000000010000000000002fffffffffffc5fffffffffffe8fffffffffffe5fffffffffffd40600000000000027ffffffffffcf8000000008ffffffffffffeffffffffffffc0000000000015000000000008ffffffffffffefffffffffffee506c0000000000123fffffffffff6c000000007fffffffffffffffffffffffffefffffffffffd6000000000003a000000000000afffffffffff8b, 520, 8, 44, 1401, by decide +kernel⟩
private def c528 : Checked := ⟨0x64000000000008ffffffffffff6000000000affffffffffffe0000000000001fffffffffffab000000000001efffffffffffd6000000000004005ffffffffffff90000000000021800000000500000000000000000000000001ffffffffffff3fffffffffffe1ffffffffffff1ffffffffffffa057ffffffffffca7fffffffffff84000000006ffffffffffffeffffffffffffe00000000000260000000000074fffffffffffa2ffffffffffff1048000000000044c0000000000084000000002ffffffffffffeffffffffffffe00000000000540000000000031fffffffffffe0ffffffffffff505fffffffffffe1bffffffffffed400000000800000000000010000000000003fffffffffffb4fffffffffffee000000000002d000000000002904fffffffffffd17ffffffffffd38000000007ffffffffffffeffffffffffffbffffffffffff3fffffffffff98000000000000d000000000005706000000000000dc000000000016c00000000a00000000000030000000000001fffffffffffd6fffffffffff8ffffffffffff6dfffffffffff91068000000000045bffffffffffeac000000006ffffffffffffdfffffffffffffffffffffffffafffffffffffba0000000000068fffffffffffc9, 528, 8, 44, 1408, by decide +kernel⟩
private def c536 : Checked := ⟨0x5000000000001a000000000001980000000030000000000001fffffffffffff00000000000280000000000000fffffffffff660000000000074053ffffffffffd47ffffffffffce8000000006ffffffffffffdffffffffffffd0000000000005fffffffffffd80000000000049000000000003304bffffffffffdbbfffffffffff94000000007ffffffffffffcfffffffffffff0000000000046fffffffffffeafffffffffff6dfffffffffff2d05bffffffffffbd40000000000098000000005fffffffffffffffffffffffffe000000000000c000000000001efffffffffffe5ffffffffffff604400000000002f7fffffffffff7400000000600000000000000000000000000fffffffffffc40000000000007000000000002b000000000000905400000000000300000000000064000000005fffffffffffffffffffffffffefffffffffffb8fffffffffffbd0000000000044000000000005205c00000000000abffffffffffdb8000000006ffffffffffffd0000000000000000000000001b000000000000e000000000001dfffffffffffa5053fffffffffff9bffffffffffe60000000007ffffffffffffeffffffffffffdffffffffffff3fffffffffffe4000000000000dffffffffffff5, 536, 8, 43, 1420, by decide +kernel⟩
private def c544 : Checked := ⟨0x5400000000001e40000000000084000000007ffffffffffffeffffffffffffffffffffffffb900000000000310000000000021000000000003f05000000000000240000000000074000000005fffffffffffffffffffffffffefffffffffffd6fffffffffffb4000000000009efffffffffffcd04800000000000ec00000000000ec00000000600000000000020000000000002fffffffffffd6fffffffffffeafffffffffff4dfffffffffff8b053ffffffffffe4bffffffffffef400000000700000000000020000000000001000000000002400000000000190000000000014000000000003104c000000000020bffffffffffea4000000006ffffffffffffe00000000000010000000000023fffffffffffdc000000000005affffffffffff505bffffffffffd0800000000003000000000090000000000000ffffffffffffefffffffffffa9000000000001200000000000e1fffffffffffed04bfffffffffff6bffffffffffdb4000000009fffffffffffffffffffffffffe0000000000036000000000000cfffffffffffec000000000007d038000000000022c00000000000f0000000007000000000000100000000000020000000000037000000000002200000000000c6000000000003c, 544, 8, 43, 1431, by decide +kernel⟩
private def c552 : Checked := ⟨0x5400000000001dc000000000000c0000000070000000000000ffffffffffffcffffffffffff900000000000240000000000049fffffffffffc305fffffffffffd2fffffffffffc9800000000700000000000020000000000001fffffffffffed000000000003d000000000003dfffffffffffe70500000000000400000000000037400000000800000000000000000000000002ffffffffffff5000000000002bffffffffffffc000000000005904fffffffffffe07ffffffffffd18000000006ffffffffffffdfffffffffffff0000000000051000000000003e0000000000043fffffffffff5a048000000000025000000000007e000000000a00000000000010000000000001fffffffffffd3fffffffffffd6ffffffffffff5fffffffffffe5054000000000008bffffffffffa780000000050000000000001ffffffffffffd000000000001e00000000000440000000000008fffffffffffc00500000000000034000000000007400000000600000000000000000000000000fffffffffffe4fffffffffffe8fffffffffffdd00000000000130400000000000220000000000008800000000500000000000010000000000000fffffffffffcf0000000000016fffffffffffba0000000000057, 552, 8, 42, 1439, by decide +kernel⟩
private def c560 : Checked := ⟨0x4000000000001500000000000134000000006000000000000100000000000010000000000017fffffffffffa5fffffffffff65000000000001f057ffffffffffc33ffffffffffc8400000000500000000000000000000000001fffffffffffd9ffffffffffff2000000000000b000000000002304c0000000000258000000000037c000000006fffffffffffffffffffffffffdffffffffffff3ffffffffffff3fffffffffffe4ffffffffffff205fffffffffffdd7ffffffffffd1c000000007000000000000000000000000010000000000013ffffffffffff2fffffffffffd6ffffffffffff604bfffffffffff1bffffffffffee8000000003ffffffffffffeffffffffffffd0000000000002fffffffffffe9ffffffffffffe000000000002c057ffffffffffd9c00000000001d400000000700000000000010000000000002fffffffffffbdffffffffffff3fffffffffffbdfffffffffffd9048000000000022400000000001cc000000007ffffffffffffefffffffffffff0000000000028fffffffffffb5000000000001afffffffffffec0540000000000067ffffffffffdb0000000007ffffffffffffefffffffffffff000000000001efffffffffffcf00000000000260000000000011, 560, 8, 42, 1450, by decide +kernel⟩
private def c568 : Checked := ⟨0x5bffffffffffc27ffffffffffd7c0000000020000000000001000000000000100000000000330000000000007000000000002f0000000000051048000000000021bffffffffffeec000000002ffffffffffffeffffffffffffe000000000001afffffffffffcdfffffffffffd9ffffffffffff405400000000000fbffffffffffbbc00000000600000000000020000000000002fffffffffffe4fffffffffffeffffffffffffdefffffffffffd904800000000000a40000000000290000000007ffffffffffffefffffffffffff000000000004efffffffffffa3fffffffffffe6000000000000405fffffffffff927ffffffffffcbc000000007ffffffffffffefffffffffffff0000000000036fffffffffffeffffffffffffa5fffffffffffb405000000000002dc000000000010400000000500000000000010000000000000fffffffffffc1fffffffffffba000000000002dfffffffffffcb04800000000001dbfffffffffffd4000000009ffffffffffffe0000000000000000000000000afffffffffffe4000000000005600000000000040500000000000037ffffffffffe0400000000500000000000020000000000001fffffffffffaa000000000003c0000000000042fffffffffff9e, 568, 8, 41, 1458, by decide +kernel⟩
private def c576 : Checked := ⟨0x4fffffffffffdcfffffffffffd0c000000007fffffffffffffffffffffffffefffffffffffd7fffffffffffb900000000000680000000000034050000000000002400000000000cc00000000300000000000010000000000000fffffffffffd4fffffffffffe4000000000001afffffffffffcb05fffffffffffdc800000000001f800000000600000000000020000000000002000000000005b0000000000062000000000008800000000000ba054000000000010800000000001e8000000006000000000000000000000000000000000000041fffffffffffd7fffffffffffe2ffffffffffffb0400000000000273ffffffffffc2800000000500000000000000000000000001fffffffffffd100000000000400000000000046fffffffffffd704c00000000001ebffffffffffe80000000006ffffffffffffeffffffffffffe00000000000230000000000016fffffffffffd7fffffffffffb305fffffffffffe60000000000000800000000800000000000020000000000000000000000003c00000000000240000000000008000000000007e05fffffffffffbbc0000000000144000000006ffffffffffffdfffffffffffff0000000000021fffffffffffef000000000003efffffffffffc1, 576, 8, 41, 1468, by decide +kernel⟩
private def c584 : Checked := ⟨0x67ffffffffffd2c000000000023800000000700000000000000000000000001000000000003d0000000000016000000000009b000000000001d04c000000000013fffffffffffc2800000000600000000000010000000000001fffffffffffdf00000000000a2fffffffffff62000000000007f06000000000000c400000000001bc000000004ffffffffffffeffffffffffffe000000000000bffffffffffff0fffffffffffe3ffffffffffff203bffffffffffffc000000000027400000000600000000000000000000000002fffffffffffff0000000000022000000000005d000000000005d04800000000001fc000000000021400000000500000000000000000000000001fffffffffffcbfffffffffffea000000000002cfffffffffffb304ffffffffffff07ffffffffffdc40000000050000000000001fffffffffffff000000000005fffffffffffff6fffffffffffdb000000000007305400000000001e000000000000800000000040000000000000ffffffffffffffffffffffffb5fffffffffffd8000000000001a0000000000012057fffffffffffabfffffffffff8400000000800000000000030000000000001000000000001d000000000001e00000000000a80000000000036, 584, 8, 41, 1474, by decide +kernel⟩
private def c592 : Checked := ⟨0x47fffffffffff6bffffffffffe7c000000005ffffffffffffeffffffffffffffffffffffffe0fffffffffffd10000000000008000000000003b04000000000002bbfffffffffffd80000000060000000000002fffffffffffff000000000002d0000000000037fffffffffff7a000000000008904fffffffffffea3ffffffffffe84000000007ffffffffffffd00000000000010000000000069fffffffffffe30000000000013fffffffffff3a0580000000000107fffffffffffec000000006fffffffffffff00000000000000000000000022000000000003bfffffffffffc3fffffffffffe003c000000000026c0000000000094000000004ffffffffffffeffffffffffffe000000000002a000000000000ffffffffffffb9fffffffffffbc057ffffffffffd0bffffffffffd74000000009ffffffffffffdffffffffffffefffffffffffddfffffffffffab0000000000037000000000005104c00000000003540000000000174000000003ffffffffffffefffffffffffff0000000000007000000000002bfffffffffffb8000000000001904bfffffffffff8400000000000b0000000007ffffffffffffcffffffffffffdfffffffffff93000000000000c000000000001a0000000000076, 592, 8, 41, 1485, by decide +kernel⟩
private def c600 : Checked := ⟨0x3ffffffffffff83ffffffffffe94000000007ffffffffffffeffffffffffffd00000000000240000000000010000000000004b0000000000041038000000000011800000000001bc0000000060000000000000ffffffffffffffffffffffff88000000000001c000000000007800000000000230500000000000043fffffffffff98000000006fffffffffffff00000000000000000000000002000000000000400000000000050000000000040043ffffffffffedfffffffffffee800000000500000000000010000000000000000000000004e00000000000180000000000058000000000002c053fffffffffff7ffffffffffff68000000003ffffffffffffefffffffffffffffffffffffff700000000000360000000000003000000000000f04400000000001fbfffffffffffc4000000006fffffffffffff0000000000000000000000001c0000000000025000000000000bfffffffffffe604c0000000000057fffffffffff1400000000000000000000000000000000000fffffffffffdaffffffffffffd0000000000000000000000000005fffffffffffff000000000000680000000080000000000000ffffffffffffffffffffffffbd0000000000058000000000002d0000000000000, 600, 8, 41, 1495, by decide +kernel⟩
private def c608 : Checked := ⟨0x4400000000000cfffffffffffe5c000000006ffffffffffffeffffffffffffefffffffffffedffffffffffff90000000000025ffffffffffffb057fffffffffff800000000000374000000006fffffffffffff0000000000000000000000000800000000000100000000000067fffffffffffdd04000000000002fbffffffffffc48000000004000000000000200000000000000000000000005fffffffffffe5fffffffffffef000000000004304000000000000d3ffffffffffe20000000007ffffffffffffcffffffffffffd0000000000055fffffffffffd60000000000002fffffffffffda057ffffffffffcf4000000000000c00000000400000000000010000000000001fffffffffff8e000000000001effffffffffffbfffffffffffeb043ffffffffffefc00000000000d800000000a00000000000010000000000001fffffffffffc5fffffffffffdefffffffffff9dfffffffffffe404c0000000000027ffffffffffe18000000006ffffffffffffeffffffffffffefffffffffffd3000000000004bfffffffffffebfffffffffff72053ffffffffffe500000000000068000000004ffffffffffffe0000000000001fffffffffffbdfffffffffffab000000000000b000000000008a, 608, 8, 41, 1507, by decide +kernel⟩
private def c616 : Checked := ⟨0x43fffffffffffabffffffffffcf0000000004ffffffffffffdffffffffffffd00000000000210000000000002fffffffffff89fffffffffff8605bfffffffffff5000000000004940000000060000000000000ffffffffffffd0000000000008ffffffffffff0ffffffffffff7000000000003f04c0000000000134000000000004c000000006000000000000000000000000000000000000008fffffffffffe5000000000002c000000000000404c0000000000037ffffffffffc34000000007ffffffffffffdffffffffffffe0000000000015000000000002cfffffffffffe8fffffffffffa7057fffffffffffe000000000001000000000050000000000002000000000000100000000000000000000000024000000000001f00000000000380300000000000663ffffffffffd40000000005fffffffffffffffffffffffffe0000000000016fffffffffffc00000000000009000000000004a04c00000000000c8000000000043c000000005ffffffffffffefffffffffffffffffffffffff5ffffffffffff5fffffffffffc8fffffffffffed05fffffffffffd53ffffffffffff8000000003ffffffffffffe0000000000000fffffffffffe1000000000007efffffffffff870000000000029, 616, 8, 41, 1515, by decide +kernel⟩
private def c624 : Checked := ⟨0x53ffffffffffd9c000000000008000000000400000000000010000000000001fffffffffffcc000000000001d0000000000014ffffffffffff8030000000000031c0000000000114000000005000000000000100000000000000000000000002000000000003f0000000000027fffffffffffd703c00000000004a00000000000268000000006000000000000300000000000010000000000015fffffffffffb9ffffffffffff6fffffffffffce057fffffffffffa7ffffffffffe6c000000007000000000000100000000000000000000000049fffffffffff8ffffffffffff7d0000000000048053ffffffffffd30000000000020c000000002ffffffffffffeffffffffffffefffffffffffd4000000000006afffffffffffd0fffffffffffe8057ffffffffffd67ffffffffffe3c000000005fffffffffffffffffffffffffeffffffffffff3ffffffffffff4fffffffffffdffffffffffffe7043fffffffffff6bffffffffffb3c0000000070000000000001fffffffffffff00000000000100000000000020fffffffffffcbffffffffffff005fffffffffffe3800000000001e8000000004fffffffffffff0000000000000000000000000d0000000000047fffffffffffce0000000000010, 624, 8, 41, 1523, by decide +kernel⟩
private def c632 : Checked := ⟨0x44000000000008c000000000009800000000800000000000020000000000000000000000001dfffffffffffb2fffffffffffd0000000000004a047ffffffffffda3ffffffffffde0000000004fffffffffffffffffffffffffd000000000003e0000000000018fffffffffffc7fffffffffffec037ffffffffffefc0000000000034000000006ffffffffffffbffffffffffffdffffffffffff20000000000027fffffffffff9bfffffffffffba03c000000000029c00000000000fc0000000040000000000000fffffffffffff000000000000cfffffffffffb2fffffffffff850000000000051047fffffffffffb7ffffffffffef8000000003000000000000100000000000000000000000058fffffffffffc2fffffffffffaf000000000004205bffffffffffb84000000000013c00000000800000000000000000000000000fffffffffffb70000000000016fffffffffffccfffffffffffef03c000000000027fffffffffffd48000000007000000000000100000000000020000000000022fffffffffffb3fffffffffffd3fffffffffff7604fffffffffffe7bfffffffffff50000000007000000000000100000000000000000000000037fffffffffffdf0000000000045000000000002a, 632, 8, 40, 1531, by decide +kernel⟩
private def c640 : Checked := ⟨0x4c0000000000067ffffffffffb54000000005fffffffffffff0000000000001000000000000bfffffffffffcc0000000000029fffffffffffd504bfffffffffff2ffffffffffffe400000000600000000000010000000000001000000000000c00000000000420000000000028000000000009204bffffffffffd7c000000000010800000000400000000000000000000000002000000000001d0000000000033000000000005c0000000000055047ffffffffffd8bfffffffffff90000000002fffffffffffff00000000000000000000000046fffffffffffe70000000000037fffffffffff9d047fffffffffff6fffffffffffc0400000000600000000000020000000000002000000000000600000000000000000000000038fffffffffffc304800000000003dc000000000025c000000001000000000000100000000000000000000000003000000000001affffffffffff3fffffffffffe404fffffffffffc3bffffffffffcf4000000005fffffffffffffffffffffffffcffffffffffff6000000000003b000000000004afffffffffff5803400000000001ac00000000001d800000000400000000000020000000000000000000000001a0000000000007ffffffffffffdfffffffffffe7, 640, 8, 40, 1540, by decide +kernel⟩
private def c648 : Checked := ⟨0x43fffffffffffa400000000000880000000040000000000000fffffffffffff0000000000012fffffffffff950000000000008000000000005f05c00000000001d40000000000208000000005ffffffffffffe0000000000000000000000001e0000000000038fffffffffff9afffffffffffe404fffffffffffe73fffffffffff8c0000000060000000000000fffffffffffff0000000000012fffffffffffa7fffffffffffd500000000000900480000000000250000000000020400000000000000000000000000000000000fffffffffffb6fffffffffffe300000000000000000000000000047ffffffffffe04000000000003800000000400000000000000000000000000000000000005a0000000000034fffffffffffbbfffffffffffc404400000000000c3ffffffffffd10000000007fffffffffffffffffffffffffefffffffffffc3000000000000efffffffffffc6000000000004c04c0000000000078000000000026c000000003ffffffffffffdffffffffffffe0000000000010fffffffffffe4fffffffffffa3fffffffffffa5048000000000005000000000000e400000000400000000000010000000000001ffffffffffff5000000000001a00000000000190000000000019, 648, 8, 39, 1550, by decide +kernel⟩
private def c656 : Checked := ⟨0x4400000000001cfffffffffffffc000000002ffffffffffffeffffffffffffe000000000003bfffffffffffaffffffffffffda000000000004204fffffffffffd17ffffffffffcf40000000050000000000001ffffffffffffffffffffffff91fffffffffffb2fffffffffffbdfffffffffff8f047fffffffffffe80000000000084000000004000000000000000000000000000000000000024000000000003efffffffffffbf000000000004d044000000000018bffffffffffc68000000005ffffffffffffefffffffffffff000000000000a000000000002b0000000000014ffffffffffff7053ffffffffffeebfffffffffffb8000000003000000000000000000000000010000000000000fffffffffffdb000000000002efffffffffffe703fffffffffffd0fffffffffffeb400000000700000000000010000000000002000000000002300000000000b500000000000fd000000000016c04fffffffffffd27ffffffffffebc000000005ffffffffffffefffffffffffff0000000000062fffffffffffe9000000000001cfffffffffff81040000000000023ffffffffffff34000000008ffffffffffffeffffffffffffefffffffffffe6000000000003dfffffffffffaafffffffffff99, 656, 8, 39, 1557, by decide +kernel⟩
private def c664 : Checked := ⟨0x4c00000000000e3fffffffffffe00000000060000000000000000000000000000000000000580000000000023000000000002f00000000000070380000000000053ffffffffffd8800000000200000000000000000000000002fffffffffff950000000000010fffffffffffb3ffffffffffff0047fffffffffff2800000000000e800000000400000000000000000000000000fffffffffffd400000000000020000000000037fffffffffffe804400000000001200000000000008000000005ffffffffffffeffffffffffffffffffffffffd1000000000001b0000000000055ffffffffffff3044000000000017ffffffffffff54000000004fffffffffffff0000000000000000000000001e00000000000170000000000017fffffffffffff04fffffffffffeb400000000001540000000040000000000000ffffffffffffdfffffffffffd0fffffffffffd90000000000075ffffffffffff4047ffffffffffffc000000000026c00000000400000000000010000000000001fffffffffffebfffffffffffcc0000000000009fffffffffffec044000000000036ffffffffffff580000000080000000000000000000000000000000000000000000000000005000000000000e000000000005b, 664, 8, 39, 1567, by decide +kernel⟩
private def c672 : Checked := ⟨0x3c000000000002c000000000002c00000000500000000000010000000000000fffffffffffe9fffffffffffe3fffffffffffbefffffffffffec04ffffffffffffafffffffffffe8800000000400000000000010000000000001000000000006affffffffffffb0000000000006000000000007c04bfffffffffffd40000000000018000000004fffffffffffffffffffffffffdfffffffffffcafffffffffffef00000000000c4fffffffffffa304c000000000007800000000001b000000000500000000000010000000000000000000000001e0000000000003000000000001c000000000005e047fffffffffffc000000000001dc000000003fffffffffffffffffffffffffefffffffffffce00000000000110000000000006fffffffffffed03fffffffffffff3ffffffffffd34000000003fffffffffffffffffffffffffe000000000001f0000000000004fffffffffffd6fffffffffffef04fffffffffffd94000000000004800000000500000000000010000000000000000000000001b0000000000001fffffffffffdb000000000002d047ffffffffffff3fffffffffff6c0000000040000000000000ffffffffffffffffffffffffe4000000000002dffffffffffff0ffffffffffff0, 672, 8, 39, 1575, by decide +kernel⟩
private def c680 : Checked := ⟨0x5000000000000d4000000000004000000000300000000000010000000000000fffffffffffd8fffffffffffcffffffffffffe7ffffffffffff1043fffffffffffabfffffffffff7800000000600000000000000000000000002fffffffffffdf0000000000006fffffffffffb6000000000003c043fffffffffff1bffffffffffefc000000003ffffffffffffefffffffffffff0000000000029fffffffffffc000000000000270000000000014047fffffffffff84000000000007800000000200000000000000000000000000fffffffffffecfffffffffffd3fffffffffffd8fffffffffffdc053ffffffffffdaffffffffffff5c000000004fffffffffffffffffffffffffdfffffffffff7bfffffffffffab0000000000148000000000006604400000000001440000000000120000000003fffffffffffffffffffffffffefffffffffffd6000000000009ffffffffffffedfffffffffff34047ffffffffffd2bffffffffffed0000000006fffffffffffff0000000000000ffffffffffffcfffffffffffbffffffffffffd8fffffffffff9504800000000001d8000000000007c000000005000000000000000000000000010000000000081fffffffffffde0000000000079fffffffffff8f, 680, 8, 39, 1583, by decide +kernel⟩
private def c688 : Checked := ⟨0x3fffffffffffe37ffffffffffe3c000000003000000000000100000000000000000000000073fffffffffff7ffffffffffffd6ffffffffffff4048000000000034c000000000031000000000300000000000000000000000001fffffffffffdaffffffffffff3fffffffffffbefffffffffffec04c00000000000cbffffffffffe58000000005fffffffffffffffffffffffffefffffffffffe3fffffffffffe7000000000001f000000000002005fffffffffffe84000000000005000000000400000000000000000000000000ffffffffffff4fffffffffffa8000000000002d000000000002105000000000000880000000000300000000004ffffffffffffdffffffffffffffffffffffffc00000000000065fffffffffff93000000000006203c0000000000103fffffffffff500000000020000000000000fffffffffffffffffffffffff6000000000005a0000000000033fffffffffffd4047ffffffffffe77ffffffffffcac00000000500000000000000000000000001ffffffffffff100000000000230000000000020fffffffffffa8043fffffffffffbc00000000000e00000000020000000000000fffffffffffff0000000000054000000000002affffffffffff3000000000001d, 688, 8, 38, 1589, by decide +kernel⟩
private def c696 : Checked := ⟨0x4ffffffffffff1c000000000000c00000000600000000000010000000000003ffffffffffff80000000000046000000000005800000000000b904400000000001980000000000210000000006fffffffffffff000000000000000000000000010000000000010fffffffffffeaffffffffffffb053ffffffffffd3c00000000000380000000040000000000000fffffffffffff000000000003f0000000000026fffffffffffc3fffffffffffe5063ffffffffffdebffffffffffce0000000002ffffffffffffeffffffffffffefffffffffffd800000000000560000000000011fffffffffffcd0380000000000373fffffffffff9c000000005ffffffffffffcffffffffffffffffffffffffd2fffffffffffa1000000000004e000000000004205000000000000dffffffffffffb400000000300000000000030000000000000fffffffffffe8000000000002e0000000000095fffffffffffa304c000000000001bffffffffffea800000000600000000000000000000000000ffffffffffff9fffffffffffe000000000000420000000000034057fffffffffffffffffffffffef4000000005fffffffffffffffffffffffffcfffffffffffdf000000000002f0000000000038fffffffffff9d, 696, 8, 38, 1598, by decide +kernel⟩
private def c704 : Checked := ⟨0x3c000000000019c00000000002f0000000004ffffffffffffeffffffffffffefffffffffffee000000000003dfffffffffffc000000000000190480000000000363ffffffffffef800000000500000000000010000000000000000000000003600000000000000000000000030000000000009704000000000000b400000000003c4000000003fffffffffffffffffffffffffe0000000000006fffffffffffc2fffffffffffdd000000000005205bffffffffffd580000000000040000000004ffffffffffffeffffffffffffe000000000003cffffffffffff900000000000070000000000059043fffffffffff63ffffffffffcac00000000100000000000010000000000000000000000006700000000000150000000000000000000000004b04bfffffffffffe7fffffffffffb800000000600000000000000000000000002fffffffffffe6fffffffffffa6fffffffffff85fffffffffffa904800000000001ebffffffffffec4000000003fffffffffffffffffffffffffe0000000000004fffffffffffabfffffffffffde000000000001c044000000000014bfffffffffffa40000000020000000000000fffffffffffff0000000000002ffffffffffff3ffffffffffff30000000000024, 704, 8, 38, 1604, by decide +kernel⟩
private def c712 : Checked := ⟨0x4fffffffffffe8bffffffffffed80000000040000000000000ffffffffffffffffffffffffc7ffffffffffffe000000000002dfffffffffffb803ffffffffffff33ffffffffffe5c000000005fffffffffffffffffffffffffe000000000001e000000000005a0000000000025ffffffffffff5038000000000033400000000001fc0000000050000000000000ffffffffffffe0000000000006fffffffffffbdfffffffffff9d000000000007d040000000000003800000000000200000000060000000000000fffffffffffff0000000000018000000000001a00000000000060000000000040047fffffffffff60000000000004800000000600000000000000000000000000000000000001dfffffffffffe5000000000000b000000000005704400000000000b00000000000004000000004ffffffffffffd0000000000000ffffffffffff30000000000000000000000003bffffffffffffa03400000000000fc0000000000020000000005fffffffffffff000000000000100000000000210000000000005ffffffffffffc000000000002d043ffffffffffc63ffffffffffc28000000003000000000000100000000000000000000000014fffffffffffdc00000000000020000000000026, 712, 8, 38, 1611, by decide +kernel⟩
private def c720 : Checked := ⟨0x47fffffffffffbc000000000000c000000003ffffffffffffefffffffffffff0000000000018fffffffffffec00000000000140000000000008044000000000002800000000000500000000030000000000001fffffffffffff0000000000007ffffffffffffffffffffffffb8000000000004d044000000000039000000000001f8000000003fffffffffffffffffffffffffe000000000001cfffffffffffcb0000000000000000000000001f044000000000018c000000000015c000000005000000000000000000000000010000000000034fffffffffffedffffffffffff50000000000030048000000000005c00000000000b4000000002ffffffffffffeffffffffffffefffffffffffe5fffffffffffb70000000000018000000000000f04000000000002e0000000000004800000000200000000000010000000000001fffffffffff9d0000000000072fffffffffffddfffffffffffe2057ffffffffffe27ffffffffffc3800000000600000000000010000000000001fffffffffffc70000000000058000000000007bfffffffffffc6043fffffffffffb40000000000030000000003ffffffffffffdffffffffffffefffffffffffdf0000000000015000000000000a0000000000043, 720, 8, 38, 1621, by decide +kernel⟩
private def c728 : Checked := ⟨0x53ffffffffffa57ffffffffffe240000000020000000000000fffffffffffff0000000000028000000000002afffffffffffecffffffffffff904400000000001c40000000000088000000003ffffffffffffeffffffffffffd0000000000010fffffffffffccffffffffffff00000000000052047fffffffffff83fffffffffff90000000006fffffffffffff00000000000000000000000012fffffffffffcafffffffffffe6000000000001e040000000000023c0000000000350000000003ffffffffffffeffffffffffffffffffffffffefffffffffffff00000000000009000000000001f053ffffffffffdabffffffffffaf0000000004000000000000200000000000000000000000001ffffffffffff7ffffffffffff7000000000000b0440000000000023fffffffffffe4000000004fffffffffffff0000000000000fffffffffffd0000000000001cfffffffffffe4fffffffffffd6044000000000017400000000000bc0000000050000000000001000000000000000000000000020000000000001fffffffffffd5fffffffffffbc053ffffffffffc2bffffffffffc5c000000002000000000000000000000000000000000000019000000000002b000000000001afffffffffffef, 728, 8, 38, 1630, by decide +kernel⟩
private def c736 : Checked := ⟨0x57ffffffffffe57ffffffffffdb8000000002ffffffffffffeffffffffffffe0000000000002fffffffffff880000000000054000000000004404800000000000e0000000000004400000000300000000000000000000000001fffffffffffc9fffffffffffe5fffffffffffcbfffffffffffa804400000000003c00000000000140000000003ffffffffffffefffffffffffff000000000003f0000000000028fffffffffffa8fffffffffff930480000000000078000000000019400000000400000000000010000000000001ffffffffffff0fffffffffffbffffffffffffb4fffffffffffce033fffffffffff9ffffffffffff24000000005fffffffffffffffffffffffffefffffffffffdb00000000000170000000000019fffffffffffd504400000000001240000000000008000000005fffffffffffffffffffffffffe0000000000063000000000002efffffffffffc6fffffffffffdd047fffffffffff63ffffffffffc70000000007ffffffffffffe0000000000002fffffffffffe2fffffffffffb60000000000075fffffffffffa203000000000001e800000000001a0000000003000000000000100000000000000000000000029fffffffffff8ffffffffffff9d0000000000031, 736, 8, 37, 1636, by decide +kernel⟩
private def c744 : Checked := ⟨0x4bffffffffffdc4000000000001800000000500000000000010000000000000ffffffffffff3fffffffffff5d000000000005e000000000005303c00000000002840000000000180000000002000000000000000000000000020000000000018fffffffffffba0000000000005ffffffffffff504c00000000001b8000000000004c000000002fffffffffffff0000000000000000000000002100000000000060000000000001ffffffffffffb047fffffffffff60000000000021c000000003ffffffffffffefffffffffffff00000000000220000000000024fffffffffffb8fffffffffffe20400000000000324000000000030c00000000400000000000000000000000000fffffffffff75fffffffffffbe00000000000270000000000014047ffffffffff76bffffffffff620000000004ffffffffffffe0000000000001fffffffffffdf0000000000088fffffffffffa4000000000006d053ffffffffffe6bfffffffffff2c000000001fffffffffffffffffffffffffe000000000000f000000000000700000000000080000000000008038000000000000800000000001a8000000005ffffffffffffefffffffffffff0000000000005fffffffffffe00000000000022fffffffffffce, 744, 8, 37, 1647, by decide +kernel⟩
private def c752 : Checked := ⟨0x43ffffffffffe33ffffffffffebc00000000400000000000020000000000002000000000002400000000000050000000000043000000000003403800000000002c800000000001f000000000200000000000000000000000000fffffffffff96fffffffffffdb0000000000030000000000002604fffffffffffee7ffffffffffe300000000050000000000001fffffffffffff0000000000018fffffffffffcdfffffffffffbc000000000000c0340000000000373ffffffffffec80000000040000000000000fffffffffffff000000000004b0000000000029000000000000f0000000000069047ffffffffff9c7ffffffffffccc000000002ffffffffffffdfffffffffffff0000000000005fffffffffffe20000000000047000000000000904400000000001280000000000090000000003fffffffffffffffffffffffffe0000000000069000000000008b000000000002b000000000003004bffffffffffca7ffffffffffbfc00000000100000000000010000000000000ffffffffffffd0000000000017fffffffffffecffffffffffff204c000000000017400000000001ec00000000400000000000000000000000000fffffffffffd5fffffffffffd20000000000023000000000002d, 752, 8, 37, 1653, by decide +kernel⟩
private def c760 : Checked := ⟨0x2c00000000003ebfffffffffff4000000000600000000000010000000000001000000000001b0000000000000fffffffffff8d000000000000d047ffffffffff967ffffffffffb60000000002fffffffffffff0000000000000fffffffffffafffffffffffff0fffffffffffba00000000000410440000000000508000000000059c000000003fffffffffffff0000000000001ffffffffffffdfffffffffffdbfffffffffffeffffffffffffe303bffffffffffff3ffffffffffd50000000004ffffffffffffeffffffffffffefffffffffffe0ffffffffffffd0000000000039000000000001204800000000000800000000000308000000003ffffffffffffefffffffffffffffffffffffff2fffffffffffeb00000000000160000000000016053fffffffffffdffffffffffff5c000000005ffffffffffffefffffffffffff000000000001d000000000001bfffffffffffad00000000000270400000000000373fffffffffff4c00000000300000000000000000000000001fffffffffffc5ffffffffffffefffffffffffd8000000000001f043ffffffffffa7fffffffffffd74000000004ffffffffffffdfffffffffffff0000000000004fffffffffffe70000000000014000000000002f, 760, 8, 37, 1661, by decide +kernel⟩
private def c768 : Checked := ⟨0x43ffffffffffd9ffffffffffffc8000000004000000000000000000000000000000000000021fffffffffffdc000000000005400000000000290440000000000023fffffffffff20000000002fffffffffffff0000000000000fffffffffffa10000000000003fffffffffffcd0000000000017034000000000008000000000000fc00000000300000000000000000000000001ffffffffffff8ffffffffffff2000000000002ffffffffffffd203fffffffffffd900000000000184000000003000000000000100000000000000000000000020fffffffffffe5ffffffffffff5000000000004504400000000002b00000000000404000000003ffffffffffffeffffffffffffdfffffffffff8600000000000420000000000044fffffffffffdd043fffffffffff2bffffffffffd1400000000100000000000010000000000000fffffffffffd30000000000002000000000001d000000000000d03c000000000019fffffffffffd9c000000003fffffffffffff0000000000001ffffffffffffc0000000000033fffffffffffac000000000006803c000000000007ffffffffffffa00000000070000000000000ffffffffffffefffffffffffd8000000000000d0000000000046fffffffffffff, 768, 8, 37, 1666, by decide +kernel⟩
private def c776 : Checked := ⟨0x380000000000183ffffffffffe58000000005000000000000000000000000010000000000003000000000000effffffffffffb0000000000003040000000000010bffffffffffd4800000000200000000000010000000000001000000000004d00000000000250000000000076000000000008f03c0000000000004000000000013800000000400000000000020000000000000000000000001dfffffffffffdbfffffffffff91000000000004a03400000000002dc000000000049c000000003fffffffffffffffffffffffffe000000000002e0000000000000ffffffffffff1fffffffffffe603fffffffffffbbbffffffffffd94000000005fffffffffffffffffffffffffeffffffffffff5ffffffffffffe000000000001cfffffffffffef03c00000000001fc00000000001b80000000030000000000001fffffffffffffffffffffffffefffffffffffeafffffffffffa9ffffffffffff702fffffffffffe2bffffffffffda800000000200000000000020000000000000000000000001bfffffffffffd2fffffffffffc40000000000015034000000000034c0000000000094000000005ffffffffffffd0000000000001000000000002a000000000000c00000000000080000000000004, 776, 8, 36, 1671, by decide +kernel⟩
private def c784 : Checked := ⟨0x3c00000000002abffffffffffeec000000003ffffffffffffe0000000000000fffffffffffe80000000000008fffffffffff8c0000000000064053ffffffffffc27ffffffffffd5c000000005fffffffffffffffffffffffffe0000000000004fffffffffffd4fffffffffffc0000000000000b044000000000008000000000000d800000000200000000000000000000000000ffffffffffffcfffffffffffeaffffffffffffb000000000000d043fffffffffffc7fffffffffffb8000000005fffffffffffffffffffffffffe000000000004300000000000130000000000000fffffffffffff04400000000000f80000000000024000000003fffffffffffffffffffffffffefffffffffffb7fffffffffffde0000000000002000000000001104c00000000000fc00000000002a800000000100000000000010000000000000fffffffffffeefffffffffffd5fffffffffffebffffffffffff803bffffffffffe27ffffffffffdbc000000005000000000000000000000000010000000000039000000000006000000000000480000000000019034000000000023400000000000dc000000002000000000000000000000000000000000000005000000000001d0000000000011ffffffffffff2, 784, 8, 36, 1677, by decide +kernel⟩
private def c792 : Checked := ⟨0x4400000000001affffffffffff04000000003000000000000000000000000010000000000012fffffffffffb40000000000026fffffffffffe503ffffffffffff6000000000003cc000000004000000000000000000000000000000000000025000000000001b0000000000064fffffffffffe3047ffffffffffe4c0000000000054000000002ffffffffffffeffffffffffffe0000000000012fffffffffffbe000000000000efffffffffffe403400000000002900000000000098000000004fffffffffffffffffffffffffdffffffffffff900000000000200000000000024fffffffffffb6040000000000013bffffffffffdb000000000300000000000020000000000001fffffffffff7dfffffffffffe1fffffffffffa4fffffffffff19043ffffffffffde8000000000001c00000000300000000000000000000000001000000000000afffffffffffe9000000000002dfffffffffffba04bfffffffffffb3fffffffffffd4000000003fffffffffffff000000000000100000000000060000000000039ffffffffffff40000000000030044000000000015c000000000028c000000003000000000000100000000000020000000000033fffffffffff74fffffffffffdefffffffffffe4, 792, 8, 36, 1683, by decide +kernel⟩
private def c800 : Checked := ⟨0x4fffffffffffd0c000000000043c00000000300000000000000000000000001fffffffffffbcfffffffffffdd0000000000017000000000002d03400000000000bfffffffffffd7c000000002ffffffffffffdfffffffffffff0000000000029ffffffffffff7ffffffffffff7fffffffffffc00440000000000240000000000010c000000006ffffffffffffcffffffffffffefffffffffffebfffffffffffbe0000000000045fffffffffffef037fffffffffff78000000000003000000000000000000000000000000000000ffffffffffff1000000000002500000000000000000000000000053fffffffffff70000000000008800000000200000000000010000000000001000000000000f000000000002c000000000001b000000000000a04fffffffffffdb000000000000dc00000000200000000000000000000000000fffffffffffde0000000000027fffffffffffe0fffffffffffd703ffffffffffffbffffffffffffe800000000500000000000000000000000001000000000001b0000000000000000000000000b000000000003b03fffffffffffdb3ffffffffffdec0000000040000000000001000000000000100000000000440000000000039000000000004a000000000007f, 800, 8, 36, 1694, by decide +kernel⟩
private def c808 : Checked := ⟨0x37fffffffffffe3ffffffffff9c800000000200000000000010000000000001fffffffffffbffffffffffffe3ffffffffffff2fffffffffffd804bfffffffffff90000000000012c00000000500000000000010000000000000fffffffffffb8ffffffffffff1fffffffffffb9fffffffffff42043ffffffffffdcffffffffffff0800000000100000000000010000000000000fffffffffffe4000000000000d0000000000023fffffffffffe403c0000000000178000000000018c000000005fffffffffffffffffffffffffcffffffffffff6fffffffffffb8fffffffffffd9000000000009f04bffffffffffde3fffffffffffbc000000001fffffffffffffffffffffffffe00000000000470000000000015fffffffffffb2000000000001a03800000000002700000000000054000000004fffffffffffffffffffffffffdfffffffffff8dffffffffffff1000000000001d000000000001d04400000000000afffffffffffe8400000000300000000000000000000000001000000000000efffffffffffea000000000000cffffffffffff003c00000000002dbffffffffffcd8000000004ffffffffffffeffffffffffffc00000000000230000000000033000000000002bfffffffffffbb, 808, 8, 36, 1699, by decide +kernel⟩
private def c816 : Checked := ⟨0x3bfffffffffff47fffffffffffe800000000300000000000010000000000000fffffffffffef0000000000013ffffffffffffa000000000001f043ffffffffffe8bffffffffffea0000000003ffffffffffffeffffffffffffffffffffffff8efffffffffffc60000000000034000000000001b043ffffffffffddbfffffffffff480000000040000000000000000000000000200000000000000000000000008fffffffffffe0fffffffffffe40340000000000117ffffffffffe4c0000000020000000000000fffffffffffff000000000002200000000000040000000000042000000000001103800000000001a80000000000148000000004ffffffffffffeffffffffffffeffffffffffffb0000000000004ffffffffffffc0000000000014043ffffffffffd70000000000020c00000000100000000000000000000000001000000000001cfffffffffffc60000000000015fffffffffffdc03c00000000000d3ffffffffffe3c000000003fffffffffffff0000000000001fffffffffffe6ffffffffffff0fffffffffffe5000000000002305000000000000ec00000000001e4000000004ffffffffffffdfffffffffffff00000000000440000000000000000000000000afffffffffffbc, 816, 8, 36, 1709, by decide +kernel⟩
private def c824 : Checked := ⟨0x3fffffffffffeaffffffffffffd4000000003fffffffffffffffffffffffffefffffffffffbcfffffffffffe40000000000015fffffffffffef03ffffffffffff83fffffffffff1400000000300000000000020000000000001fffffffffffccffffffffffffdfffffffffffc0fffffffffffbf04bffffffffffe980000000000044000000002fffffffffffffffffffffffffd00000000000450000000000017fffffffffff9ffffffffffffde040000000000016000000000003800000000020000000000000fffffffffffff00000000000610000000000026fffffffffffa700000000000120400000000000168000000000011c000000003ffffffffffffefffffffffffff000000000000c000000000000effffffffffffafffffffffffc7043ffffffffffd7fffffffffffdc8000000003ffffffffffffeffffffffffffffffffffffffcbfffffffffffd800000000000450000000000030037fffffffffffac000000000017c00000000300000000000000000000000001fffffffffffd9000000000004afffffffffffb400000000000300440000000000267fffffffffffa00000000020000000000000fffffffffffff0000000000047000000000003e0000000000032000000000000d, 824, 8, 36, 1716, by decide +kernel⟩
private def c832 : Checked := ⟨0x30000000000020fffffffffffed0000000004fffffffffffffffffffffffffd0000000000014ffffffffffff9fffffffffffc100000000000170340000000000187fffffffffff800000000020000000000000fffffffffffff00000000000360000000000020000000000000e000000000002d030000000000003400000000000140000000030000000000001000000000000200000000000250000000000016000000000002e000000000000b040000000000013c000000000004c000000003ffffffffffffeffffffffffffdfffffffffffbe00000000000220000000000067000000000001b037ffffffffffe3bffffffffffe90000000003fffffffffffffffffffffffffe000000000004c000000000001afffffffffffcfffffffffffffa043ffffffffffec4000000000012c00000000100000000000010000000000000ffffffffffff6000000000002dfffffffffffe5fffffffffffd8043fffffffffff43ffffffffffef800000000200000000000010000000000001000000000000effffffffffff5000000000002dffffffffffff80380000000000297fffffffffff98000000002ffffffffffffdfffffffffffffffffffffffff90000000000027fffffffffff9cfffffffffffe1, 832, 8, 35, 1724, by decide +kernel⟩
private def c840 : Checked := ⟨0x3bfffffffffffc800000000001280000000020000000000000ffffffffffffffffffffffffbf0000000000019000000000003ffffffffffffc703c000000000008400000000000d4000000003ffffffffffffdffffffffffffefffffffffffe9fffffffffffce0000000000022000000000000d0480000000000100000000000029c000000002000000000000000000000000000000000000003fffffffffffe90000000000007fffffffffffe8043fffffffffff2bffffffffffeb800000000100000000000000000000000001fffffffffffb2000000000001efffffffffffbc000000000000303bfffffffffff63ffffffffffec4000000001fffffffffffffffffffffffffe00000000000060000000000027ffffffffffff9fffffffffffdf038000000000004bfffffffffff2800000000200000000000000000000000002fffffffffffccfffffffffffd3fffffffffffa7fffffffffffcf043ffffffffffcefffffffffffc140000000040000000000000ffffffffffffffffffffffffe800000000000180000000000038fffffffffffe7028000000000011800000000000f0000000002ffffffffffffdfffffffffffff0000000000025ffffffffffff3ffffffffffffbfffffffffffa0, 840, 8, 35, 1733, by decide +kernel⟩
private def c848 : Checked := ⟨0x4fffffffffffe2000000000000780000000040000000000000fffffffffffff0000000000043000000000003efffffffffffc7fffffffffff9a040000000000001bffffffffffe1c000000003fffffffffffff00000000000010000000000017fffffffffffe1ffffffffffff4ffffffffffff304c00000000001180000000000328000000003fffffffffffffffffffffffffe0000000000018000000000001dfffffffffffddfffffffffffc003bfffffffffffdbffffffffffcbc00000000300000000000010000000000000ffffffffffffcfffffffffffeb0000000000003fffffffffffe604bfffffffffff03fffffffffff04000000005000000000000100000000000000000000000021fffffffffffe0ffffffffffff6000000000003e04400000000001ac00000000002b000000000500000000000000000000000001fffffffffffe8000000000001c000000000002100000000000160400000000000127fffffffffff2c000000003ffffffffffffefffffffffffff0000000000013fffffffffffcafffffffffffdf000000000001203c0000000000083ffffffffffea800000000300000000000010000000000000fffffffffffdafffffffffffcdfffffffffffc2fffffffffffd9, 848, 8, 35, 1741, by decide +kernel⟩
private def c856 : Checked := ⟨0x3fffffffffffedbfffffffffff9000000000500000000000000000000000001fffffffffffa40000000000007fffffffffffcdfffffffffffe604800000000001fc00000000001a0000000003ffffffffffffeffffffffffffd000000000001b0000000000017fffffffffffe0fffffffffffdb047ffffffffffee7ffffffffffee400000000200000000000000000000000000fffffffffffe000000000000170000000000010000000000002c03c0000000000027ffffffffffde400000000400000000000010000000000001fffffffffffd8000000000000dfffffffffffc6fffffffffffa9047fffffffffff6bfffffffffff0c000000002000000000000000000000000000000000000067000000000000e000000000000effffffffffff60480000000000153fffffffffffe8000000005ffffffffffffeffffffffffffffffffffffffd3000000000002dfffffffffff43000000000000b033fffffffffffefffffffffffef0000000003ffffffffffffeffffffffffffd00000000000380000000000008fffffffffffa7fffffffffffd704c00000000000a800000000001b400000000100000000000000000000000001fffffffffffc9000000000000afffffffffffbf000000000000d, 856, 8, 35, 1748, by decide +kernel⟩
private def c864 : Checked := ⟨0x38000000000007fffffffffffebc000000003000000000000200000000000010000000000008fffffffffffc3fffffffffffeafffffffffffc6034000000000041bffffffffffe78000000005fffffffffffffffffffffffffe0000000000035ffffffffffffafffffffffffed000000000004703bffffffffffe3ffffffffffffec00000000200000000000000000000000000fffffffffffe9fffffffffffc9ffffffffffffd000000000001e03c00000000000abffffffffffe10000000004fffffffffffff0000000000000fffffffffffda0000000000026fffffffffffdd000000000004004c000000000003400000000001f400000000300000000000010000000000000000000000004cfffffffffffeffffffffffffee000000000004e04bfffffffffffb40000000000148000000004ffffffffffffdffffffffffffdfffffffffffc200000000000150000000000011000000000002c038000000000024fffffffffffe68000000002fffffffffffff00000000000000000000000039ffffffffffff4000000000001ffffffffffffc304bffffffffffe27fffffffffff64000000001ffffffffffffeffffffffffffffffffffffffaf0000000000013fffffffffffc50000000000050, 864, 8, 35, 1754, by decide +kernel⟩
private def c872 : Checked := ⟨0x380000000000013ffffffffffe8c000000003ffffffffffffe0000000000000000000000001d000000000000500000000000110000000000006048000000000002000000000000040000000020000000000000ffffffffffffffffffffffffe9fffffffffffbbfffffffffffcb0000000000030043ffffffffffd77ffffffffffe680000000030000000000001000000000000000000000000730000000000028fffffffffff92ffffffffffff2038000000000006fffffffffffec4000000001ffffffffffffefffffffffffff00000000000960000000000033fffffffffffbefffffffffffa6053ffffffffffec800000000001b8000000002fffffffffffff0000000000000fffffffffffdcffffffffffff8000000000000fffffffffffff803c00000000001dbfffffffffff3c00000000200000000000000000000000000ffffffffffffbffffffffffffc0000000000018000000000000c03c00000000001f7fffffffffffa0000000001000000000000000000000000010000000000028000000000000a0000000000025ffffffffffffd047ffffffffffd4c000000000018400000000200000000000000000000000000ffffffffffff90000000000011fffffffffffc3000000000000c, 872, 8, 35, 1761, by decide +kernel⟩
private def c880 : Checked := ⟨0x4fffffffffffecbfffffffffffb00000000020000000000000ffffffffffffffffffffffffd900000000000040000000000027ffffffffffff5043ffffffffffe88000000000018c00000000200000000000000000000000000fffffffffffbbfffffffffffd8fffffffffffe7fffffffffffc803000000000001cc0000000000070000000002ffffffffffffdfffffffffffff0000000000015ffffffffffffe0000000000021ffffffffffff704c0000000000127fffffffffff94000000003fffffffffffffffffffffffffc0000000000032000000000003cfffffffffffd8fffffffffffa404bffffffffffecfffffffffffec400000000300000000000010000000000002fffffffffffbcfffffffffffe0fffffffffffcdfffffffffffc7038000000000035fffffffffffdec00000000100000000000010000000000000000000000000000000000000050000000000001fffffffffffe504bffffffffffdd800000000001a80000000020000000000000ffffffffffffffffffffffffb7000000000002b000000000000efffffffffffb80480000000000050000000000012c00000000400000000000000000000000000000000000000afffffffffffc6fffffffffffe5000000000000f, 880, 8, 35, 1769, by decide +kernel⟩
private def c888 : Checked := ⟨0x34000000000008c00000000001b00000000020000000000000fffffffffffff0000000000058ffffffffffffffffffffffffc300000000000340340000000000127fffffffffffb800000000200000000000000000000000002fffffffffffb8000000000001cfffffffffffd50000000000050053ffffffffffe5800000000002b800000000300000000000000000000000001fffffffffff9f000000000002ffffffffffffc9000000000005603000000000001bbfffffffffff2c000000001fffffffffffffffffffffffffefffffffffffebfffffffffffbc0000000000004000000000005c0280000000000107fffffffffff18000000003000000000000200000000000010000000000015fffffffffffaf000000000002efffffffffff6b04bffffffffffe9bffffffffffda000000000600000000000000000000000000000000000001b0000000000020fffffffffffe800000000000300300000000000123fffffffffff08000000004000000000000000000000000000000000000018000000000001afffffffffffeb000000000000a043fffffffffffb7fffffffffffd8000000003ffffffffffffe0000000000000ffffffffffff60000000000051fffffffffffb0000000000003f, 888, 8, 35, 1775, by decide +kernel⟩
private def c896 : Checked := ⟨0x43fffffffffff40000000000008000000000400000000000020000000000000fffffffffffd40000000000016fffffffffffc8fffffffffffcd04bffffffffffe7bfffffffffff00000000003ffffffffffffeffffffffffffffffffffffffcbffffffffffff10000000000013ffffffffffff2043fffffffffff2000000000000e0000000003fffffffffffffffffffffffffe000000000003bfffffffffffb9fffffffffffa3000000000003d02c0000000000057ffffffffffdec000000003fffffffffffff0000000000001fffffffffffda00000000000400000000000057000000000007f044000000000001bffffffffffed000000000200000000000000000000000000000000000002a0000000000033000000000002300000000000280440000000000030000000000013800000000200000000000010000000000001fffffffffffc0000000000000afffffffffffd9fffffffffffca043ffffffffffd8ffffffffffffdc0000000030000000000000ffffffffffffefffffffffffb9fffffffffffde0000000000015fffffffffffc704c000000000014ffffffffffff10000000002ffffffffffffeffffffffffffefffffffffffe6fffffffffffe800000000000080000000000004, 896, 8, 35, 1784, by decide +kernel⟩
private def c904 : Checked := ⟨0x480000000000187fffffffffff38000000001fffffffffffffffffffffffffefffffffffffccfffffffffffea0000000000011000000000000503ffffffffffff53ffffffffffe34000000002000000000000000000000000000000000000046fffffffffffde0000000000061fffffffffffec03bfffffffffffa00000000000204000000003ffffffffffffeffffffffffffdffffffffffff400000000000450000000000018fffffffffffa303bffffffffffedc00000000000c8000000003fffffffffffffffffffffffffe000000000000dfffffffffffddfffffffffffdaffffffffffff902c0000000000087ffffffffffe8c000000000000000000000000000000000000000000000057000000000000c0000000000000000000000000003c0000000000067fffffffffffdc0000000030000000000000ffffffffffffeffffffffffff3000000000003fffffffffffff5fffffffffffec037fffffffffffa3ffffffffffd500000000040000000000000fffffffffffff00000000000090000000000026fffffffffffefffffffffffff803bffffffffffef40000000000188000000002ffffffffffffeffffffffffffeffffffffffff9fffffffffffcf000000000001d000000000000b, 904, 8, 34, 1792, by decide +kernel⟩
private def c912 : Checked := ⟨0x47ffffffffffd67ffffffffffc2c00000000300000000000010000000000000000000000003e000000000001a0000000000016000000000005803800000000001bffffffffffff6400000000000000000000000000000000000000000000001a000000000000d0000000000000000000000000003800000000001e0000000000022c000000002ffffffffffffeffffffffffffe000000000000cfffffffffff9900000000000390000000000053043ffffffffffe17ffffffffffe9c000000003ffffffffffffefffffffffffff0000000000017fffffffffffe8000000000000dfffffffffffe602c00000000001affffffffffff48000000003ffffffffffffefffffffffffffffffffffffff2fffffffffffe0000000000001a0000000000021043fffffffffff9ffffffffffffb400000000100000000000000000000000001fffffffffffd6fffffffffffe5ffffffffffff3000000000003a033fffffffffffcc000000000007c000000003ffffffffffffeffffffffffffffffffffffffefffffffffffff900000000000420000000000009020000000000021ffffffffffffb000000000300000000000010000000000000000000000002ffffffffffffe6fffffffffffc3fffffffffffec, 912, 8, 34, 1800, by decide +kernel⟩
private def c920 : Checked := ⟨0x3fffffffffffda7ffffffffffef0000000002ffffffffffffeffffffffffffe000000000001f0000000000017ffffffffffff4000000000000603c00000000001cc000000000001000000000300000000000010000000000000fffffffffffd8fffffffffffb9fffffffffffa1fffffffffffcc0340000000000240000000000025000000000400000000000000000000000000ffffffffffffd000000000000efffffffffffe1fffffffffffa603fffffffffffe63ffffffffffe6400000000300000000000010000000000000000000000002fffffffffffff1fffffffffffea0000000000053040000000000000c000000000004c000000000000000000000000000000000000000000000022000000000001f0000000000000000000000000002ffffffffffffebffffffffffcf4000000001fffffffffffffffffffffffffefffffffffffeffffffffffffe200000000000110000000000008028000000000021c000000000037800000000200000000000000000000000000ffffffffffff4fffffffffffb20000000000018000000000001b04fffffffffffbec00000000001b0000000005ffffffffffffefffffffffffff0000000000059000000000000d0000000000049fffffffffffa7, 920, 8, 34, 1807, by decide +kernel⟩
private def c928 : Checked := ⟨0x3c000000000033800000000000b0000000002fffffffffffff0000000000000fffffffffffeffffffffffffa200000000000590000000000021043fffffffffffa7fffffffffff6c000000002fffffffffffff00000000000000000000000016fffffffffffcf0000000000028fffffffffffa00380000000000033ffffffffffee8000000002000000000000000000000000020000000000026ffffffffffffc0000000000035000000000000c047ffffffffffde7ffffffffffffc000000002ffffffffffffeffffffffffffefffffffffffe8fffffffffffe3fffffffffffe5ffffffffffff302c000000000040000000000000380000000020000000000000ffffffffffffffffffffffffea00000000000580000000000072fffffffffffac033fffffffffff2400000000001ac000000004ffffffffffffeffffffffffffe000000000003300000000000380000000000001fffffffffffd8047ffffffffffe17fffffffffff1400000000400000000000010000000000001000000000002a000000000005100000000000570000000000036024000000000014ffffffffffff78000000003fffffffffffffffffffffffffeffffffffffffd0000000000029fffffffffffe4fffffffffffee, 928, 8, 33, 1813, by decide +kernel⟩
private def c936 : Checked := ⟨0x3400000000001b3ffffffffffeec00000000300000000000000000000000001fffffffffffce000000000001cfffffffffffe3000000000006903bffffffffffefffffffffffff44000000003ffffffffffffdffffffffffffe000000000000cfffffffffffe7000000000000a000000000001604c000000000009400000000000300000000020000000000000fffffffffffff00000000000080000000000061000000000000afffffffffffa303bfffffffffff33ffffffffffd98000000002000000000000000000000000000000000000012fffffffffffeb000000000000afffffffffffe2033fffffffffff13ffffffffffec000000000200000000000000000000000000fffffffffffc4fffffffffffcc0000000000010fffffffffffea044000000000010c00000000001d400000000400000000000010000000000001fffffffffffe6fffffffffffdbfffffffffffb3000000000000003bfffffffffffcffffffffffffd4000000003ffffffffffffe000000000000000000000000070000000000006fffffffffffbcfffffffffffd2034000000000014c0000000000108000000001fffffffffffffffffffffffffe0000000000011fffffffffffe7ffffffffffff80000000000012, 936, 8, 33, 1820, by decide +kernel⟩
private def c944 : Checked := ⟨0x30000000000014bffffffffffeac000000003fffffffffffffffffffffffffe0000000000007000000000002700000000000180000000000007057ffffffffffb5c0000000000244000000002000000000000000000000000020000000000001fffffffffffe9ffffffffffff0fffffffffffc2043ffffffffffdd7ffffffffffe8800000000400000000000000000000000000fffffffffffe9000000000001c0000000000010fffffffffffe003800000000000dbfffffffffff0400000000300000000000010000000000000fffffffffffe2ffffffffffff9ffffffffffffffffffffffffcf04000000000000d7ffffffffffe6c000000002fffffffffffff0000000000000fffffffffffef0000000000027ffffffffffff7fffffffffffd1043ffffffffffcd400000000003a400000000200000000000000000000000000fffffffffffbc000000000001c0000000000037fffffffffffff038000000000005fffffffffffdc000000000100000000000010000000000000ffffffffffffffffffffffffc0fffffffffffcafffffffffffdc03c000000000016c0000000000140000000002000000000000000000000000000000000000017fffffffffffe9fffffffffffdd0000000000023, 944, 8, 33, 1830, by decide +kernel⟩
private def c952 : Checked := ⟨0x4bffffffffffed80000000000190000000003000000000000000000000000010000000000005fffffffffffc2ffffffffffffb0000000000006033fffffffffff6bffffffffffcf4000000003ffffffffffffefffffffffffff00000000000280000000000044fffffffffffadfffffffffffc903bffffffffffe9c000000000019800000000200000000000000000000000000fffffffffffec0000000000022fffffffffffd30000000000034048000000000013c000000000010800000000100000000000000000000000001fffffffffffe7fffffffffff82000000000000cfffffffffff940440000000000017ffffffffffe6000000000100000000000010000000000000000000000003ffffffffffffe2fffffffffffec000000000002903400000000000a3fffffffffffb000000000400000000000000000000000000000000000003c00000000000290000000000010fffffffffffec0480000000000103ffffffffffd94000000003fffffffffffffffffffffffffe00000000000030000000000021000000000000bfffffffffffd5040000000000003c00000000000c8000000003000000000000100000000000020000000000017fffffffffffcefffffffffffdcfffffffffffbb, 952, 8, 33, 1836, by decide +kernel⟩
private def c960 : Checked := ⟨0x4bffffffffffe6400000000000dc000000003000000000000000000000000010000000000032ffffffffffff8000000000000fffffffffffff40300000000000283ffffffffffe900000000030000000000001fffffffffffff000000000004a0000000000020fffffffffffde0000000000059047ffffffffffe97ffffffffffdf8000000001ffffffffffffeffffffffffffffffffffffffe500000000000380000000000006ffffffffffff0043ffffffffffed3fffffffffffe8000000001fffffffffffffffffffffffffeffffffffffff5000000000000b0000000000016fffffffffffe002c000000000020c00000000002a40000000020000000000000fffffffffffff0000000000009fffffffffff9efffffffffffe7000000000005104bfffffffffffcbffffffffffe800000000010000000000000000000000000100000000000760000000000029000000000001bfffffffffffe903000000000003180000000000068000000003fffffffffffffffffffffffffe000000000000efffffffffffd6ffffffffffff50000000000016038000000000007c00000000000380000000020000000000000ffffffffffffffffffffffffe0fffffffffffb7fffffffffffdd0000000000003, 960, 8, 33, 1845, by decide +kernel⟩
private def c968 : Checked := ⟨0x3000000000001affffffffffffa4000000005ffffffffffffefffffffffffff000000000004afffffffffffb5fffffffffffc4fffffffffffd104fffffffffffdf000000000000f800000000000000000000000000000000000fffffffffffb300000000000130000000000000000000000000004000000000001b7ffffffffffd780000000030000000000001ffffffffffffffffffffffffefffffffffffffb000000000001afffffffffffda03ffffffffffff18000000000012400000000100000000000000000000000001fffffffffffddfffffffffffa2fffffffffffe3fffffffffffbb053ffffffffffe8000000000000980000000020000000000000fffffffffffff000000000000c00000000000370000000000034000000000000903800000000000fbffffffffffbf800000000200000000000010000000000001fffffffffffc00000000000026fffffffffffd000000000000240400000000000057ffffffffffed8000000003ffffffffffffeffffffffffffdfffffffffffde000000000000a00000000000380000000000027043fffffffffff3fffffffffffe2400000000300000000000020000000000001000000000006affffffffffff9000000000005700000000000c7, 968, 8, 33, 1849, by decide +kernel⟩
private def c976 : Checked := ⟨0x400000000000157fffffffffff2c0000000020000000000000000000000000200000000000140000000000070000000000000200000000000540340000000000087fffffffffff3c000000002fffffffffffff0000000000000fffffffffffccfffffffffffc7fffffffffffebfffffffffffb50440000000000097ffffffffffe20000000004fffffffffffff00000000000000000000000028000000000002a0000000000021ffffffffffff5043fffffffffff9c00000000000b800000000100000000000000000000000001fffffffffffa9fffffffffffc80000000000000ffffffffffff203fffffffffffff3fffffffffff8c000000002000000000000100000000000010000000000013ffffffffffffc000000000004a000000000002403400000000001bfffffffffffea400000000300000000000010000000000000fffffffffffd2fffffffffffcefffffffffffdbfffffffffffe2047ffffffffffeabffffffffffea8000000002ffffffffffffeffffffffffffefffffffffffebfffffffffffed00000000000120000000000011043fffffffffff14000000000007c00000000200000000000010000000000001000000000000a000000000000a0000000000023fffffffffffe4, 976, 8, 33, 1857, by decide +kernel⟩
private def c984 : Checked := ⟨0x3c0000000000083ffffffffffe4000000000100000000000000000000000001fffffffffffd2000000000001afffffffffffde000000000003203ffffffffffffb3fffffffffffec0000000020000000000000fffffffffffff000000000002100000000000160000000000001fffffffffffd10480000000000143ffffffffffe84000000003fffffffffffffffffffffffffeffffffffffffeffffffffffffb0000000000038000000000001d03ffffffffffffd3fffffffffffd400000000400000000000000000000000000fffffffffffc500000000000570000000000009fffffffffffc104bffffffffffdf80000000000268000000003fffffffffffffffffffffffffefffffffffffeefffffffffffd70000000000007fffffffffffcf034000000000040fffffffffffe58000000001fffffffffffffffffffffffffe0000000000030000000000001dffffffffffffafffffffffffea053ffffffffffc240000000000130000000002fffffffffffff0000000000000fffffffffffc9000000000000d0000000000056fffffffffffde043fffffffffffebfffffffffffa800000000000000000000000000000000000ffffffffffffffffffffffffc500000000000000000000000000, 984, 8, 33, 1863, by decide +kernel⟩
private def c992 : Checked := ⟨0x280000000000158000000000005000000000300000000000010000000000000fffffffffffe4ffffffffffffa000000000000d0000000000010047fffffffffff2c0000000000064000000002ffffffffffffeffffffffffffefffffffffff99fffffffffffd40000000000034000000000000b03000000000001a7ffffffffffe1c000000003fffffffffffffffffffffffffe0000000000017000000000002f0000000000009fffffffffffc3037ffffffffffeb000000000000a800000000000000000000000000000000000000000000003e000000000005700000000000000000000000000033fffffffffff97fffffffffff2c000000002fffffffffffff00000000000000000000000038fffffffffffe40000000000062fffffffffffad03c00000000002d7fffffffffff0800000000200000000000020000000000000fffffffffffe8000000000001b000000000000bfffffffffffba043ffffffffffe880000000000230000000002fffffffffffff0000000000000fffffffffffacfffffffffffecfffffffffffc0000000000003b03fffffffffffff80000000000194000000001ffffffffffffefffffffffffff0000000000032fffffffffff98ffffffffffff0fffffffffffda, 992, 8, 33, 1870, by decide +kernel⟩
private def c1000 : Checked := ⟨0x380000000000157ffffffffffd8400000000400000000000000000000000000ffffffffffffd0000000000035ffffffffffff3fffffffffffca047fffffffffffb000000000000e000000000100000000000000000000000001000000000001fffffffffffffa000000000003bfffffffffffea02c0000000000077ffffffffffe60000000003ffffffffffffefffffffffffffffffffffffffcfffffffffffda000000000000c000000000002a03800000000000b800000000000bc00000000200000000000000000000000000fffffffffffcafffffffffffed000000000001c000000000001804000000000001e7fffffffffff6800000000300000000000000000000000001000000000005ffffffffffffca000000000000afffffffffffed033fffffffffff50000000000008000000000000000000000000000000000000fffffffffff71ffffffffffffc0000000000000000000000000003bffffffffffe48000000000001c000000003fffffffffffffffffffffffffe0000000000022fffffffffffeffffffffffffc9fffffffffffd3033fffffffffffefffffffffffebc00000000000000000000000000000000000ffffffffffff9fffffffffffed00000000000000000000000000, 1000, 8, 33, 1878, by decide +kernel⟩
private def c1008 : Checked := ⟨0x380000000000050000000000015400000000100000000000000000000000001fffffffffffe2fffffffffffc9000000000000bfffffffffffdb037fffffffffffa7ffffffffffe7800000000100000000000010000000000000000000000001dffffffffffff8fffffffffffdefffffffffffee03bfffffffffff5800000000001ac000000002fffffffffffff0000000000000000000000000d0000000000054fffffffffff6e0000000000067033fffffffffffbffffffffffff9c00000000200000000000000000000000000000000000000f0000000000009ffffffffffff700000000000350340000000000113ffffffffffe04000000001fffffffffffffffffffffffffefffffffffff8effffffffffff40000000000062fffffffffffd203fffffffffffeb80000000000254000000002fffffffffffff0000000000000fffffffffffe00000000000036fffffffffffd3000000000000903ffffffffffff9bffffffffffdfc00000000100000000000010000000000000000000000006100000000000080000000000000ffffffffffff602c0000000000013fffffffffffe8000000003ffffffffffffeffffffffffffdfffffffffffc3fffffffffffbf000000000007a0000000000086, 1008, 8, 33, 1882, by decide +kernel⟩
private def c1016 : Checked := ⟨0x3800000000001180000000000098000000001fffffffffffffffffffffffffefffffffffffebffffffffffff5000000000001e000000000001804800000000000340000000000070000000003ffffffffffffeffffffffffffffffffffffffe800000000000080000000000008fffffffffffee03fffffffffffefffffffffffffc0000000001ffffffffffffefffffffffffff000000000004c000000000002dfffffffffffbafffffffffffe403000000000000b000000000000c400000000200000000000000000000000000fffffffffffcefffffffffffb6fffffffffffccfffffffffffc2043fffffffffff44000000000006400000000400000000000020000000000000fffffffffffedfffffffffffbcfffffffffffc9fffffffffffe703bffffffffffe1c0000000000244000000002fffffffffffff0000000000000fffffffffff8c0000000000020fffffffffffa8000000000004302c00000000000afffffffffffd3400000000300000000000010000000000000fffffffffffc4fffffffffffec0000000000004fffffffffffea03c00000000000f7ffffffffffe6c000000003ffffffffffffefffffffffffff0000000000088000000000002fffffffffffffafffffffffffef, 1016, 8, 33, 1889, by decide +kernel⟩
private def c1024 : Checked := ⟨0x3400000000000cfffffffffffe9400000000100000000000000000000000001ffffffffffffefffffffffffb80000000000006ffffffffffff0038000000000009bfffffffffffc800000000100000000000010000000000000000000000000dffffffffffff4ffffffffffff7000000000000504bfffffffffff000000000000090000000003ffffffffffffe0000000000000fffffffffff9effffffffffff7fffffffffffb7000000000001603bfffffffffff1fffffffffffeb800000000100000000000000000000000001fffffffffffcb0000000000004fffffffffffc10000000000021028000000000021fffffffffffdf400000000300000000000010000000000000000000000001e0000000000034ffffffffffff5fffffffffffee037ffffffffffda800000000001fc0000000020000000000000ffffffffffffffffffffffffe000000000000080000000000009000000000000b043ffffffffffdcc00000000001dc000000003ffffffffffffefffffffffffff00000000000210000000000001fffffffffffdc000000000001a038000000000003ffffffffffff78000000003fffffffffffffffffffffffffefffffffffffe8fffffffffffdf000000000000a0000000000029, 1024, 8, 33, 1893, by decide +kernel⟩
private def c1032 : Checked := ⟨0x40000000000008bffffffffffd84000000001ffffffffffffefffffffffffffffffffffffffcfffffffffffbd00000000000310000000000014024000000000003bffffffffffeb0000000003000000000000000000000000010000000000010fffffffffffe0fffffffffffe4ffffffffffff803bfffffffffffe7ffffffffffff400000000200000000000000000000000000fffffffffffff000000000002bffffffffffff500000000000010400000000000050000000000004800000000200000000000000000000000002fffffffffffea00000000000060000000000001000000000002702fffffffffffed0000000000013c00000000200000000000000000000000000fffffffffff8bfffffffffffe4fffffffffffc40000000000002037fffffffffff94000000000009800000000100000000000010000000000000fffffffffffbaffffffffffff6000000000000cfffffffffff94034000000000016fffffffffffee80000000020000000000001000000000000100000000000010000000000037ffffffffffff7000000000000d02c0000000000247ffffffffffd5c0000000030000000000000ffffffffffffe00000000000570000000000037fffffffffff61fffffffffffb9, 1032, 8, 33, 1899, by decide +kernel⟩
private def c1040 : Checked := ⟨0x3c0000000000083fffffffffff44000000003000000000000000000000000010000000000022fffffffffffdb0000000000000ffffffffffff202c00000000001bbfffffffffff040000000020000000000000fffffffffffffffffffffffff6000000000000b000000000001bfffffffffffeb04ffffffffffff6fffffffffffeb800000000100000000000000000000000001fffffffffffa90000000000016fffffffffffbcfffffffffffee043ffffffffffccc00000000001c000000000000000000000000000000000000000000000000500000000000360000000000000000000000000003c000000000016bffffffffffe74000000001fffffffffffffffffffffffffe0000000000003fffffffffffacffffffffffff7000000000000d0300000000000157fffffffffff1400000000000000000000000000000000000fffffffffffc8fffffffffffcc000000000000000000000000000300000000000047ffffffffffea800000000400000000000000000000000002fffffffffffbc0000000000009fffffffffff99000000000001c03fffffffffffefc0000000000288000000002fffffffffffffffffffffffffd0000000000040fffffffffffc5fffffffffffd3000000000003e, 1040, 8, 33, 1907, by decide +kernel⟩
private def c1048 : Checked := ⟨0x3fffffffffffe83fffffffffffd4000000005fffffffffffffffffffffffffe000000000001bfffffffffffd1fffffffffffdd000000000006802c00000000001c40000000000010000000002fffffffffffff0000000000000fffffffffffee000000000001afffffffffffc7000000000002f053ffffffffffc100000000000140000000004ffffffffffffdffffffffffffffffffffffffdc000000000000f0000000000008000000000004d0400000000000253ffffffffffe6c00000000300000000000010000000000000000000000002a000000000001dffffffffffffcfffffffffffd703c000000000006bfffffffffffcc0000000020000000000000ffffffffffffffffffffffffb8fffffffffff990000000000039fffffffffffcb03fffffffffffdb400000000000fc000000000000000000000000000000000000000000000037fffffffffffcd00000000000000000000000000047fffffffffffa7fffffffffffb4000000003fffffffffffffffffffffffffe0000000000018000000000006c0000000000031000000000000c043fffffffffff8ffffffffffffd8000000002fffffffffffff0000000000000fffffffffffe7fffffffffff98fffffffffffe5fffffffffffc0, 1048, 8, 33, 1912, by decide +kernel⟩
private def c1056 : Checked := ⟨0x3bffffffffffdcbffffffffffce0000000001000000000000000000000000010000000000027fffffffffffd6000000000000afffffffffffea03bfffffffffff280000000000014000000002fffffffffffffffffffffffffd000000000003cfffffffffffdefffffffffffc9000000000001602c00000000001b40000000000090000000001ffffffffffffefffffffffffff00000000000370000000000058fffffffffffcafffffffffffe0030000000000011c0000000000030000000001fffffffffffffffffffffffffefffffffffffee0000000000083000000000001ffffffffffffbe04bffffffffffcf7ffffffffffd8c00000000000000000000000000000000000fffffffffffbcfffffffffffcd0000000000000000000000000003bffffffffffee800000000002100000000030000000000000ffffffffffffe0000000000006ffffffffffffbffffffffffff7000000000002403400000000000c4000000000023c00000000200000000000000000000000000ffffffffffffd000000000001ffffffffffffe7fffffffffffdc0380000000000037ffffffffffe80000000002000000000000100000000000010000000000001fffffffffff7efffffffffffa9fffffffffffc0, 1056, 8, 33, 1918, by decide +kernel⟩
private def c1064 : Checked := ⟨0x33ffffffffffebffffffffffffac0000000020000000000000fffffffffffff000000000000a000000000000efffffffffffd7000000000002003400000000002affffffffffff840000000020000000000000fffffffffffff00000000000100000000000007000000000000d000000000004b03bfffffffffffbc000000000007c000000002ffffffffffffeffffffffffffe0000000000026000000000006700000000000120000000000009038000000000014bffffffffffe1c00000000000000000000000000000000000fffffffffffbf00000000000330000000000000000000000000003bfffffffffff1800000000001300000000040000000000000ffffffffffffffffffffffffbe00000000000370000000000019000000000000d03800000000001abffffffffffd60000000002ffffffffffffeffffffffffffe0000000000025000000000002f0000000000007000000000000f037ffffffffffd7400000000003ac00000000100000000000000000000000001000000000000effffffffffffd0000000000010000000000000703c00000000001ffffffffffffe5400000000300000000000020000000000001000000000005dfffffffffffef00000000000110000000000039, 1064, 8, 32, 1923, by decide +kernel⟩
private def c1072 : Checked := ⟨0x30000000000022bfffffffffffb000000000100000000000000000000000001ffffffffffff3ffffffffffffafffffffffffefffffffffffffd02ffffffffffff5fffffffffffe8000000000200000000000000000000000000fffffffffffeffffffffffffe7ffffffffffffdfffffffffffcf0340000000000017fffffffffffc4000000002ffffffffffffeffffffffffffe000000000000bffffffffffffd0000000000008000000000001303800000000002c7ffffffffffcc0000000001000000000000100000000000000000000000015fffffffffffe000000000000020000000000003043ffffffffffe7800000000002e400000000200000000000000000000000000fffffffffffe9ffffffffffffefffffffffffe5000000000002203c00000000000680000000000024000000003ffffffffffffe0000000000000fffffffffffbefffffffffff860000000000040fffffffffffdd0300000000000007ffffffffffe6800000000000000000000000000000000000fffffffffffd1fffffffffffb10000000000000000000000000003c00000000000e3fffffffffff3000000000100000000000000000000000001000000000001afffffffffffb90000000000011fffffffffffd5, 1072, 8, 32, 1932, by decide +kernel⟩
private def c1080 : Checked := ⟨0x3bffffffffffe00000000000008800000000100000000000010000000000000fffffffffffb70000000000057000000000001dfffffffffffcf03400000000000fbfffffffffffd4000000001fffffffffffffffffffffffffe0000000000015fffffffffffc1fffffffffffe1000000000003d038000000000000bffffffffffe90000000001000000000000100000000000000000000000012ffffffffffffe000000000000a000000000000203ffffffffffff9400000000000ac000000003ffffffffffffeffffffffffffffffffffffffff0000000000057fffffffffffe4fffffffffffde03bfffffffffff1bfffffffffffc8000000001ffffffffffffefffffffffffff00000000000340000000000009ffffffffffff8fffffffffffc402c000000000004fffffffffffed8000000001000000000000100000000000000000000000012fffffffffffcefffffffffffd7000000000001c033fffffffffff1000000000002cc000000001ffffffffffffefffffffffffff0000000000016000000000002bfffffffffffe5fffffffffffec030000000000012bffffffffffd940000000020000000000000fffffffffffff00000000000280000000000002fffffffffffd9fffffffffffd5, 1080, 8, 32, 1937, by decide +kernel⟩
private def c1088 : Checked := ⟨0x3bfffffffffffc7ffffffffffd40000000002fffffffffffff0000000000000000000000003e00000000000210000000000007ffffffffffffc030000000000011400000000001e000000000200000000000000000000000000fffffffffffd0ffffffffffff5ffffffffffff7fffffffffffbb02fffffffffffeaffffffffffff2c000000002fffffffffffffffffffffffffd0000000000026fffffffffffb4ffffffffffff70000000000030037ffffffffffe3bffffffffffe1c000000001fffffffffffffffffffffffffe000000000001dfffffffffffe0ffffffffffffefffffffffffdd04000000000000b4000000000019800000000200000000000010000000000001fffffffffffccfffffffffffbefffffffffffedfffffffffffcc03000000000000b3fffffffffffd80000000020000000000000fffffffffffff000000000003d000000000000bfffffffffffdfffffffffffffc033fffffffffff40000000000005800000000000000000000000000000000000fffffffffffbf000000000003d00000000000000000000000000040000000000012bffffffffffe98000000001ffffffffffffeffffffffffffffffffffffffcd0000000000016000000000000d000000000001b, 1088, 8, 32, 1942, by decide +kernel⟩
private def c1096 : Checked := ⟨0x2c00000000001c8000000000031800000000200000000000000000000000000000000000003efffffffffffd3fffffffffffecfffffffffffe003400000000000c7ffffffffffff4000000001000000000000000000000000010000000000002fffffffffffde0000000000001fffffffffffd604bffffffffffdbfffffffffffdcc00000000100000000000000000000000001ffffffffffffcffffffffffffffffffffffffbffffffffffffee037fffffffffffe0000000000004c000000001fffffffffffffffffffffffffe0000000000059ffffffffffffcfffffffffffe8fffffffffffea033fffffffffffc4000000000001800000000000000000000000000000000000fffffffffffc1fffffffffff6b0000000000000000000000000004bfffffffffffcc0000000000038000000002ffffffffffffeffffffffffffe000000000003f000000000000ffffffffffff9effffffffffffe03ffffffffffff000000000000058000000002000000000000000000000000000000000000000fffffffffffdffffffffffffe7ffffffffffffb03400000000001d4000000000010c000000001fffffffffffffffffffffffffe0000000000042000000000004efffffffffffcdfffffffffffb1, 1096, 8, 31, 1947, by decide +kernel⟩
private def c1104 : Checked := ⟨0x2800000000000affffffffffff9c00000000300000000000020000000000001fffffffffffae00000000000240000000000040fffffffffffe3033ffffffffffe53fffffffffff44000000001fffffffffffffffffffffffffe0000000000045fffffffffffaefffffffffffc20000000000036034000000000017c00000000000d400000000100000000000000000000000001ffffffffffff70000000000056ffffffffffff300000000000290200000000000053ffffffffffea4000000002ffffffffffffeffffffffffffefffffffffffeafffffffffffe500000000000390000000000031033fffffffffff7c0000000000094000000003000000000000100000000000000000000000024000000000000c0000000000015ffffffffffff903bfffffffffffec00000000000840000000020000000000000fffffffffffff0000000000038fffffffffffe2000000000000cfffffffffffe802ffffffffffffb400000000000f000000000100000000000000000000000001fffffffffffd600000000000800000000000012000000000004902bfffffffffff1fffffffffffd6800000000000000000000000000000000000fffffffffffd5fffffffffffe300000000000000000000000000, 1104, 8, 31, 1954, by decide +kernel⟩
private def c1112 : Checked := ⟨0x3400000000000bc000000000002c000000002fffffffffffff0000000000000ffffffffffffd0000000000043fffffffffffd40000000000038033fffffffffff87fffffffffff4c000000002000000000000000000000000000000000000004ffffffffffffaffffffffffff7fffffffffffef030000000000008c000000000001c000000001000000000000000000000000010000000000005ffffffffffff80000000000006fffffffffffde02c000000000002c000000000001000000000200000000000000000000000000ffffffffffffb0000000000022ffffffffffff4000000000001c03ffffffffffff77fffffffffffe400000000100000000000010000000000000fffffffffffe6fffffffffffbcfffffffffffd1ffffffffffff10300000000000054000000000015c00000000200000000000000000000000000fffffffffffd8fffffffffffc20000000000005000000000000e043ffffffffffd13fffffffffff48000000001fffffffffffffffffffffffffe0000000000006000000000002d000000000004bfffffffffffe5034000000000015bfffffffffff0c00000000300000000000000000000000001ffffffffffff2fffffffffffeb0000000000027fffffffffffe0, 1112, 8, 31, 1960, by decide +kernel⟩
private def c1120 : Checked := ⟨0x38000000000002bffffffffffed4000000002ffffffffffffeffffffffffffe00000000000400000000000079fffffffffffc1fffffffffff7502bfffffffffff4fffffffffffec800000000200000000000000000000000000fffffffffff9e0000000000045ffffffffffff0000000000004503c000000000007800000000000c8000000002fffffffffffff00000000000000000000000014fffffffffffeefffffffffffeb000000000000f03ffffffffffff1bfffffffffffc8000000002000000000000000000000000000000000000004fffffffffffd9ffffffffffff4000000000000502c00000000000e8000000000007400000000300000000000010000000000000fffffffffffee000000000001dfffffffffffe0000000000003b037fffffffffffb80000000000068000000001fffffffffffffffffffffffffefffffffffffef0000000000033ffffffffffff90000000000003037fffffffffff9bffffffffffff8000000002fffffffffffff0000000000000fffffffffffa6fffffffffffb4000000000005cfffffffffffc003c0000000000007fffffffffff000000000020000000000000fffffffffffff0000000000003fffffffffffeefffffffffffcc0000000000033, 1120, 8, 31, 1968, by decide +kernel⟩
private def c1128 : Checked := ⟨0x240000000000127ffffffffffec80000000020000000000000ffffffffffffffffffffffffbdffffffffffff5fffffffffffe5000000000000b037fffffffffff6000000000000d4000000001fffffffffffffffffffffffffe000000000001dfffffffffffe4fffffffffffd3000000000001a03ffffffffffff30000000000002c000000002000000000000000000000000020000000000038fffffffffff990000000000054fffffffffff95033fffffffffffe0000000000007400000000000000000000000000000000000fffffffffffbb000000000000b0000000000000000000000000003bfffffffffff98000000000001c000000004fffffffffffff00000000000000000000000029fffffffffffe40000000000035fffffffffffdd02c00000000002b7fffffffffff68000000002ffffffffffffeffffffffffffe000000000000efffffffffffbcffffffffffffc000000000005103fffffffffffdfbffffffffffd84000000001fffffffffffffffffffffffffe000000000001500000000000860000000000001fffffffffffa203c00000000001d0000000000022c00000000100000000000000000000000001fffffffffffb8fffffffffffbcffffffffffff5fffffffffffbd, 1128, 8, 31, 1974, by decide +kernel⟩
private def c1136 : Checked := ⟨0x280000000000154000000000005400000000200000000000010000000000001fffffffffffe2fffffffffffc3fffffffffffe4fffffffffffb302fffffffffffe2bffffffffffde8000000000000000000000000000000000000000000000067fffffffffffaa0000000000000000000000000003400000000001480000000000090000000003fffffffffffffffffffffffffeffffffffffffffffffffffffe5fffffffffffed00000000000320380000000000020000000000013800000000300000000000010000000000000fffffffffffb300000000000170000000000002fffffffffffd8030000000000006c00000000000c4000000001fffffffffffffffffffffffffe000000000001100000000000320000000000002fffffffffffd1037fffffffffffb3fffffffffffa0000000001fffffffffffffffffffffffffefffffffffffbbfffffffffffe9000000000003f000000000000503bffffffffffe6bffffffffffeec00000000000000000000000000000000000fffffffffffd2fffffffffffe4000000000000000000000000000300000000000097fffffffffff940000000040000000000000000000000000200000000000250000000000000fffffffffffe6000000000004d, 1136, 8, 31, 1979, by decide +kernel⟩
private def c1144 : Checked := ⟨0x34000000000009bfffffffffff5c000000001ffffffffffffefffffffffffff000000000004a000000000000b000000000000dfffffffffffee02bfffffffffffd3fffffffffff88000000001000000000000100000000000000000000000011fffffffffffe2000000000000a000000000005103c000000000002fffffffffffff8000000002ffffffffffffeffffffffffffefffffffffffe9fffffffffffcc0000000000024000000000002c03bfffffffffff27fffffffffffd400000000200000000000000000000000000fffffffffffb8000000000002d000000000004dfffffffffffca037fffffffffffb3fffffffffffac00000000000000000000000000000000000ffffffffffff1fffffffffffd300000000000000000000000000030000000000007c00000000000f0000000002000000000000100000000000010000000000004fffffffffff8bfffffffffffbefffffffffff9702c000000000013c00000000000c8000000002ffffffffffffeffffffffffffefffffffffffe0000000000002700000000000390000000000025033ffffffffffec7ffffffffffe5c000000003000000000000000000000000010000000000000000000000004afffffffffff93fffffffffffeb, 1144, 8, 31, 1985, by decide +kernel⟩
private def c1152 : Checked := ⟨0x24000000000006ffffffffffffa000000000200000000000010000000000001ffffffffffffcfffffffffffe1fffffffffffebffffffffffff002ffffffffffff90000000000000c00000000100000000000010000000000000fffffffffffc0000000000004a000000000001600000000000000300000000000003ffffffffffef8000000001000000000000000000000000010000000000032ffffffffffffb000000000000b00000000000070300000000000060000000000004000000000200000000000000000000000002000000000008bfffffffffffdc000000000009affffffffffffc020000000000001400000000000400000000020000000000000ffffffffffffffffffffffffed000000000002e0000000000043fffffffffff9c03c0000000000043fffffffffffe40000000010000000000000000000000000100000000000110000000000064000000000001e000000000003a037ffffffffffea7ffffffffffe98000000001ffffffffffffeffffffffffffffffffffffffe4fffffffffffdf00000000000060000000000010033fffffffffff7c0000000000170000000002ffffffffffffeffffffffffffefffffffffffe80000000000036fffffffffffb9fffffffffffaf, 1152, 8, 31, 1989, by decide +kernel⟩
private def c1160 : Checked := ⟨0x180000000000068000000000004000000000100000000000000000000000001000000000000efffffffffffea0000000000006000000000002302bfffffffffffbbfffffffffffe40000000030000000000000ffffffffffffe0000000000020fffffffffffc1fffffffffff9e000000000007801ffffffffffff8000000000000dc000000002ffffffffffffeffffffffffffe000000000000effffffffffff8fffffffffffe9ffffffffffff502400000000000b7fffffffffffb800000000100000000000000000000000001fffffffffffb4fffffffffffe3fffffffffffc0fffffffffffbc02ffffffffffff4000000000000f80000000020000000000000000000000000000000000000130000000000032fffffffffffd6ffffffffffffd02ffffffffffff1ffffffffffff2000000000000000000000000000000000000fffffffffffe2fffffffffffff00000000000000000000000000024000000000009bfffffffffff100000000020000000000001000000000000100000000000080000000000050000000000005500000000000270280000000000008000000000000c000000001fffffffffffffffffffffffffefffffffffffb9000000000003200000000000240000000000030, 1160, 8, 31, 1996, by decide +kernel⟩
private def c1168 : Checked := ⟨0x40000000000017fffffffffffc800000000200000000000010000000000001ffffffffffff4000000000000c0000000000017000000000002d013fffffffffff8800000000000400000000010000000000001000000000000000000000000400000000000020ffffffffffff8ffffffffffffd00ffffffffffff74000000000005c000000002ffffffffffffeffffffffffffe0000000000029fffffffffffc80000000000025ffffffffffffc00c000000000016ffffffffffff3c000000004000000000000200000000000020000000000012000000000000fffffffffffff7000000000003500c000000000009ffffffffffff08000000001fffffffffffffffffffffffffefffffffffffd3000000000006a000000000000ffffffffffffd301800000000000240000000000050000000001ffffffffffffefffffffffffff000000000002c0000000000013fffffffffffecfffffffffffe1027ffffffffffe7800000000000f4000000001000000000000100000000000000000000000002fffffffffffc2fffffffffffe6ffffffffffff102000000000000cfffffffffffea4000000001ffffffffffffefffffffffffff00000000000280000000000045ffffffffffff50000000000006, 1168, 8, 31, 2004, by decide +kernel⟩

def allRows := [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c18, c20, c22, c24, c26, c28, c30, c32, c34, c36, c40, c44, c48, c52, c56, c60, c64, c68, c72, c76, c80, c88, c96, c104, c112, c120, c128, c136, c144, c152, c160, c168, c176, c184, c192, c200, c208, c216, c224, c232, c240, c248, c256, c264, c272, c280, c288, c296, c304, c312, c320, c328, c336, c344, c352, c360, c368, c376, c384, c392, c400, c408, c416, c424, c432, c440, c448, c456, c464, c472, c480, c488, c496, c504, c512, c520, c528, c536, c544, c552, c560, c568, c576, c584, c592, c600, c608, c616, c624, c632, c640, c648, c656, c664, c672, c680, c688, c696, c704, c712, c720, c728, c736, c744, c752, c760, c768, c776, c784, c792, c800, c808, c816, c824, c832, c840, c848, c856, c864, c872, c880, c888, c896, c904, c912, c920, c928, c936, c944, c952, c960, c968, c976, c984, c992, c1000, c1008, c1016, c1024, c1032, c1040, c1048, c1056, c1064, c1072, c1080, c1088, c1096, c1104, c1112, c1120, c1128, c1136, c1144, c1152, c1160, c1168]

set_option maxRecDepth 20000 in
lemma rows_compute : runRows start 0 allRows = some (1176,observed) := by decide +kernel

private def d0 : DenseJob := ⟨0, 0, 43, 20282409603646968665936276489116, by decide +kernel⟩
private def d1 : DenseJob := ⟨0, 43, 32, 20282409603651278610779670052930, by decide +kernel⟩
private def d2 : DenseJob := ⟨0, 75, 27, 1229482698272145765, by decide +kernel⟩
private def d3 : DenseJob := ⟨0, 102, 25, 20282409603648666522995795165878, by decide +kernel⟩
private def d4 : DenseJob := ⟨0, 127, 23, 2454461796916919718, by decide +kernel⟩
private def d5 : DenseJob := ⟨0, 150, 22, 1490691476659635374, by decide +kernel⟩
private def d6 : DenseJob := ⟨0, 172, 21, 20282409603650134696474317948624, by decide +kernel⟩
private def d7 : DenseJob := ⟨0, 193, 20, 5575456338684674062, by decide +kernel⟩
private def d8 : DenseJob := ⟨0, 213, 19, 6836464234348415809, by decide +kernel⟩
private def d9 : DenseJob := ⟨0, 232, 19, 20282409603646896608342238559775, by decide +kernel⟩
private def d10 : DenseJob := ⟨0, 251, 18, 20282409603647117284723979713730, by decide +kernel⟩
private def d11 : DenseJob := ⟨0, 269, 18, 855683929200394558, by decide +kernel⟩
private def d12 : DenseJob := ⟨0, 287, 18, 20282409603648004493850571702676, by decide +kernel⟩
private def d13 : DenseJob := ⟨0, 305, 17, 427841964600196976, by decide +kernel⟩
private def d14 : DenseJob := ⟨0, 322, 17, 2112188225236762612, by decide +kernel⟩
private def d15 : DenseJob := ⟨0, 339, 17, 1098878309078401231, by decide +kernel⟩
private def d16 : DenseJob := ⟨0, 356, 17, 20282409603649324048541391258001, by decide +kernel⟩
private def d17 : DenseJob := ⟨0, 373, 16, 846676729945653372, by decide +kernel⟩
private def d18 : DenseJob := ⟨0, 389, 17, 20282409603647153313520998680761, by decide +kernel⟩
private def d19 : DenseJob := ⟨0, 406, 17, 13510798882113262, by decide +kernel⟩
private def d20 : DenseJob := ⟨0, 423, 17, 20282409603651382193571099574776, by decide +kernel⟩
private def d21 : DenseJob := ⟨0, 440, 17, 445856363109679530, by decide +kernel⟩
private def d22 : DenseJob := ⟨0, 457, 18, 216172782113784809, by decide +kernel⟩
private def d23 : DenseJob := ⟨0, 475, 18, 531424756029718877, by decide +kernel⟩
private def d24 : DenseJob := ⟨0, 493, 18, 20282409603650859776014324596770, by decide +kernel⟩
private def d25 : DenseJob := ⟨0, 511, 18, 20282409603647180335118762900658, by decide +kernel⟩
private def d26 : DenseJob := ⟨0, 529, 19, 20282409603650463459247115993902, by decide +kernel⟩
private def d27 : DenseJob := ⟨0, 548, 19, 20282409603649963559688477868250, by decide +kernel⟩
private def d28 : DenseJob := ⟨0, 567, 19, 20282409603647986479452062220587, by decide +kernel⟩
private def d29 : DenseJob := ⟨0, 586, 20, 2215771016666284865, by decide +kernel⟩
private def d30 : DenseJob := ⟨0, 606, 20, 20282409603647040723530314416937, by decide +kernel⟩
private def d31 : DenseJob := ⟨0, 626, 20, 2945354156300304586, by decide +kernel⟩
private def d32 : DenseJob := ⟨0, 646, 21, 20282409603651003891202400452993, by decide +kernel⟩
private def d33 : DenseJob := ⟨0, 667, 21, 20282409603649450149330957631449, by decide +kernel⟩
private def d34 : DenseJob := ⟨0, 688, 22, 211669182486413800, by decide +kernel⟩
private def d35 : DenseJob := ⟨0, 710, 22, 20282409603648081055044237000443, by decide +kernel⟩
private def d36 : DenseJob := ⟨0, 732, 23, 1850979446849274465, by decide +kernel⟩
private def d37 : DenseJob := ⟨0, 755, 23, 1053842312804696074, by decide +kernel⟩
private def d38 : DenseJob := ⟨0, 778, 24, 20282409603650301329660530655703, by decide +kernel⟩
private def d39 : DenseJob := ⟨0, 802, 24, 1990591035297759185, by decide +kernel⟩
private def d40 : DenseJob := ⟨0, 826, 25, 20282409603648531415006974050833, by decide +kernel⟩
private def d41 : DenseJob := ⟨0, 851, 26, 20282409603648963760571201617582, by decide +kernel⟩
private def d42 : DenseJob := ⟨0, 877, 26, 20282409603648423328615917158438, by decide +kernel⟩
private def d43 : DenseJob := ⟨0, 903, 27, 20282409603651039919999419416559, by decide +kernel⟩
private def d44 : DenseJob := ⟨0, 930, 28, 1261007895663739256, by decide +kernel⟩
private def d45 : DenseJob := ⟨0, 958, 29, 20282409603650594063636309738262, by decide +kernel⟩
private def d46 : DenseJob := ⟨0, 987, 30, 1035827914295214894, by decide +kernel⟩
private def d47 : DenseJob := ⟨0, 1017, 32, 20282409603650449948448233882005, by decide +kernel⟩
private def d48 : DenseJob := ⟨0, 1049, 33, 20282409603650760696822522445504, by decide +kernel⟩
private def d49 : DenseJob := ⟨0, 1082, 35, 3161526938414088077, by decide +kernel⟩
private def d50 : DenseJob := ⟨0, 1117, 37, 20282409603649306034142881776394, by decide +kernel⟩
private def d51 : DenseJob := ⟨0, 1154, 39, 20282409603647860378662495846541, by decide +kernel⟩
private def d52 : DenseJob := ⟨0, 1193, 42, 477381560501273135, by decide +kernel⟩
private def d53 : DenseJob := ⟨0, 1235, 46, 301741175033823311, by decide +kernel⟩
private def d54 : DenseJob := ⟨0, 1281, 51, 20282409603649648307714561933426, by decide +kernel⟩
private def d55 : DenseJob := ⟨0, 1332, 58, 20282409603651238078383023718722, by decide +kernel⟩
private def d56 : DenseJob := ⟨0, 1390, 69, 20282409603651220063984514236798, by decide +kernel⟩
private def d57 : DenseJob := ⟨0, 1459, 90, 20282409603649481674528349225532, by decide +kernel⟩
private def d58 : DenseJob := ⟨0, 1549, 216, 20282409603648621486999521460180, by decide +kernel⟩
private def d59 : DenseJob := ⟨1, 0, 34, 1179943102371071018, by decide +kernel⟩
private def d60 : DenseJob := ⟨1, 34, 39, 20282409603648603472601011978443, by decide +kernel⟩
private def d61 : DenseJob := ⟨1, 73, 45, 20282409603645468967260362114102, by decide +kernel⟩
private def d62 : DenseJob := ⟨1, 118, 52, 2134706223373616233, by decide +kernel⟩
private def d63 : DenseJob := ⟨1, 170, 61, 9678235599219197350, by decide +kernel⟩
private def d64 : DenseJob := ⟨1, 231, 950, 2296835809958953674, by decide +kernel⟩
private def d65 : DenseJob := ⟨1, 1181, 584, 0, by decide +kernel⟩
private def d66 : DenseJob := ⟨2, 0, 111, 20282409603648693544593559389665, by decide +kernel⟩
private def d67 : DenseJob := ⟨2, 111, 950, 20282409603650868783213579338289, by decide +kernel⟩
private def d68 : DenseJob := ⟨2, 1061, 704, 0, by decide +kernel⟩
private def d69 : DenseJob := ⟨3, 0, 950, 9772811191393975828, by decide +kernel⟩
private def d70 : DenseJob := ⟨3, 950, 815, 0, by decide +kernel⟩
private def d71 : DenseJob := ⟨4, 0, 950, 20282409603650058135280652648766, by decide +kernel⟩
private def d72 : DenseJob := ⟨4, 950, 815, 0, by decide +kernel⟩
private def d73 : DenseJob := ⟨5, 0, 950, 5881701113345867063, by decide +kernel⟩
private def d74 : DenseJob := ⟨5, 950, 815, 0, by decide +kernel⟩
private def d75 : DenseJob := ⟨6, 0, 950, 2544533789464331177, by decide +kernel⟩
private def d76 : DenseJob := ⟨6, 950, 815, 0, by decide +kernel⟩
private def d77 : DenseJob := ⟨7, 0, 950, 436849163854938157, by decide +kernel⟩
private def d78 : DenseJob := ⟨7, 950, 815, 0, by decide +kernel⟩
private def d79 : DenseJob := ⟨8, 0, 950, 792633534417206971, by decide +kernel⟩
private def d80 : DenseJob := ⟨8, 950, 815, 0, by decide +kernel⟩

def dList := [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, d32, d33, d34, d35, d36, d37, d38, d39, d40, d41, d42, d43, d44, d45, d46, d47, d48, d49, d50, d51, d52, d53, d54, d55, d56, d57, d58, d59, d60, d61, d62, d63, d64, d65, d66, d67, d68, d69, d70, d71, d72, d73, d74, d75, d76, d77, d78, d79, d80]
set_option maxRecDepth 20000 in
lemma d_compute : dRun 0 0 0 dList = some (9,0,20282409603630971880059856516504) := by decide +kernel

lemma complete_count : 2 * P X0 = 7274 := by
  have h := runRows_eq _ _ _ _ _ good0 rows_compute
  have hd := dRun_eq _ _ _ _ _ _ _ (by simp [dcum,dSum]) d_compute
  exact final_count h hd.symm

end GridCounter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379643.main) := by
  exact GridCounter.counterexample GridCounter.complete_count
