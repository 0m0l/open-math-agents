import OMAStatements.S_oeis_a333456

-- Credit: @Cameron-Lyons
/-!
# An extension theorem for the Niven divisor count (OEIS A333456)

Marius A. Burtea asked whether every positive count occurs.
Source https://oeis.org/A333456, statement formalized by @timehub-uk.

We prove more. For **every** positive K relatively prime to 10 there
is a multiple of K relatively prime to 10 with exactly one more Niven
divisor. See `Niven.has_extension` and `Niven.add_exactly_one`.
Starting at K = 1 gives the conjecture.

## Strategy

Write s for decimal digit sum. For fixed K, take an arbitrarily large
prime p congruent to −1 modulo 10^(2K+2), using Dirichlet's theorem in
Mathlib. Then s(ap) > K for every a between 1 and K. Choose n with
n^60 ≤ p ≤ (2n)^60, and put Z = 2^(n^13), L = 2⌊p/9⌋ + 2 and X = 10^L.

We look for m = p r < X relatively prime to 30, with s(m) = p and
all prime factors of r greater than Z. Thus m is Niven. We also require
that for each d > 1 dividing m, **at most one** a dividing K makes ad
Niven. This allows a composite multiplier. Take the least d for which
such an a exists. All its proper factors above 1 contribute nothing,
so Kd has exactly one new Niven divisor.

To ensure uniqueness it suffices to avoid two types of exception.
Every digit sum s(ad) is less than 3p ≤ Z. If ad is Niven, then
s(ad) divides ap. Hence s(ad) ≤ K or s(ad) = p, since a is odd.
In the former case d must exceed Z and we can count these sparse
numbers directly. In the latter case p divides d and h = m/d divides r.
We must avoid s(ad) = s(bd) = p for distinct a,b dividing K.

## The counting estimates

1. An isolated pair of choices within a decimal block gives cancellation
   even with incoming carries. For distribution in progressions, use
   two powers of ten with the same digit sums after multiplication.
   For the joint distribution of two sums use blocks based on 10^e − 1
   and (10^e − 1)/a, with a > b and a dividing 10^e − 1. The resulting
   vectors of sums are independent modulo our auxiliary modulus.
   See `residue_bound`, `two_signal` and `ev_two`.
2. A truncated sieve with an explicit remainder handles all primes
   up to Z other than 2, 3 and 5. Its density δ satisfies δ² Z ≥ 1.
   The same δ occurs in the main count and in the upper bounds on ties.
3. Append two digits to strings whose sum is exactly central, obtaining
   s(m) = p and ensuring coprimality to 30. The central count follows
   from an exact variance and Cauchy–Schwarz on complementary halves.
   After sifting there are at least δ X / (p n^31) candidates.
4. For h ≤ 10^(n^38) the joint digit estimate saves a factor n^57.
   The harmonic sum of allowed h is at most 40 n^25, since the products
   hi with 1 ≤ i ≤ Z determine both factors. Larger h force a large
   deviation above the mean digit sum. Exponential moments handle
   these and the sparse case. In all, for each ordered pair of divisors
   the exceptions cost at most 802 δ X / (p n^32). This proves
   `ev_clean`, since the set of divisors of K is fixed.

## Background

On the LeftToSolve desk @csjune considered adding one divisor using
a prime multiplier. @DoyeonKim3604 gave a written argument for the
original question (note 2234348, related PR #245399), building on
@minimumnz's work on A333457 and a theorem about primes with prescribed
digit sums. The extension argument here uses a sieve over ordinary
integers and proves the digit estimates in this file.
-/

namespace Niven
noncomputable section
open Finset Filter
open scoped BigOperators

/-! ## Decimal blocks and complements -/

section

def s (x : ℕ) := (Nat.digits 10 x).sum

@[simp] lemma s_zero : s 0 = 0 := by simp [s]

lemma s_one {x : ℕ} (h : x < 10) : s x = x := by
  by_cases hx : x = 0
  · simp [hx]
  simp [s, Nat.digits_of_lt 10 x hx h]

lemma s_step (x y : ℕ) (hy : y < 10) : s (10*x+y) = s x+y := by
  by_cases hz : y ≠ 0 ∨ x ≠ 0
  · rw [Nat.add_comm]
    simp [s, Nat.digits_add 10 (by decide) y x hy hz, Nat.add_comm]
  push Not at hz
  simp [hz.1, hz.2]

lemma s_split (k x : ℕ) {y : ℕ} (hy : y < 10^k) : s (10^k*x+y) = s x+s y := by
  induction k generalizing y with
  | zero => simp only [pow_zero] at hy; simp [show y=0 by omega]
  | succ k ih =>
    have h1 : y/10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hy)
    have h2 := Nat.mod_lt y (by decide : 0<10)
    rw [show 10^(k+1)*x+y = 10*(10^k*x+y/10)+y%10 by
      rw [pow_succ]; nlinarith [Nat.div_add_mod y 10], s_step _ _ h2, ih h1, add_assoc]
    rw [←s_step _ _ h2, Nat.div_add_mod]

@[simp] lemma s_shift (k x : ℕ) : s (10^k*x) = s x := by
  simpa using s_split k x (y:=0) (by positivity)

lemma s_compl {k x y : ℕ} (h : x+y+1 = 10^k) : s x+s y = 9*k := by
  induction k generalizing x y with
  | zero =>
    simp only [pow_zero] at h
    simp [show x=0 by omega, show y=0 by omega]
  | succ k ih =>
    rw [pow_succ] at h
    have he := ih (x:=x/10) (y:=y/10) (by omega)
    have px : s x = s (x/10) + x%10 := by
      rw [←s_step _ _ (Nat.mod_lt x (by decide : 0<10)), Nat.div_add_mod]
    have py : s y = s (y/10) + y%10 := by
      rw [←s_step _ _ (Nat.mod_lt y (by decide : 0<10)), Nat.div_add_mod]
    omega

lemma s_pos {x : ℕ} (h : 0 < x) : 0 < s x := by
  by_contra! h0
  have hz : s x = 0 := by omega
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x (by decide : 1 < (10:ℕ))
  induction k generalizing x with
  | zero => simp at hk; omega
  | succ k ih =>
    have ha := s_step (x/10) (x%10) (Nat.mod_lt x (by decide))
    rw [Nat.div_add_mod] at ha
    rw [pow_succ] at hk
    exact ih (by omega : 0 < x/10) (by omega) (by omega) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hk)

lemma s_le {x k : ℕ} (h : x < 10^k) : s x ≤ 9*k :=
  (Nat.le_add_right _ _).trans_eq (s_compl (x:=x) (y:=10^k-1-x) (k:=k) (by omega))

lemma s_lt {x k : ℕ} (h : x+1 < 10^k) : s x < 9*k := by
  have := s_compl (x:=x) (y:=10^k-1-x) (k:=k) (by omega)
  have := s_pos (x:=10^k-1-x) (by omega)
  omega

lemma s_nines {k a : ℕ} (h : 0 < a) (ha : a ≤ 10^k) :
    s (a*(10^k-1)) = 9*k := by
  rw [show a*(10^k-1) = 10^k*(a-1)+(10^k-a) by
        rw [Nat.mul_sub, Nat.mul_sub]; simp only [mul_one]
        have : 10^k ≤ 10^k*a := Nat.le_mul_of_pos_right _ h
        rw [Nat.mul_comm a]; omega, s_split k _ (show 10^k-a < 10^k by omega)]
  exact s_compl (by omega)

lemma sum_radix {R : Type*} [AddCommMonoid R] (F : ℕ → R) (n : ℕ) {B : ℕ} (h : 0 < B) :
    ∑ i ∈ range (B*n), F i = ∑ v ∈ range B, ∑ x ∈ range n, F (B*x+v) := by
  rw [←sum_product']
  apply sum_bij' (fun i _ => (i%B,i/B)) (fun t _ => B*t.2+t.1)
  · intro i hi
    rw [mem_product, mem_range, mem_range]
    exact ⟨Nat.mod_lt _ h, (Nat.div_lt_iff_lt_mul h).mpr (by rw [Nat.mul_comm]; exact mem_range.mp hi)⟩
  · rintro ⟨v,x⟩ hvx
    simp only [mem_product,mem_range] at hvx
    exact mem_range.mpr ((Nat.add_lt_add_left hvx.1 _).trans_le (by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvx.2))
  · intro i _
    exact Nat.div_add_mod _ _
  · rintro ⟨v,x⟩ hvx
    have hv := mem_range.mp (mem_product.mp hvx).1
    simp [Nat.add_comm (B*x), Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv]
  · intro i _
    simp only [Nat.div_add_mod]

end

section

/-! ## Cancellation of two terms and of short strings of characters -/

lemma geometric_upper {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖z^n - 1‖ ≤ n*‖z-1‖ := by
  rw [←geom_sum_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sum_le ..).trans (by simp [norm_pow, hz])

lemma geometric_lower {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    (n:ℝ)*(1-n*‖z-1‖) ≤ ‖∑ i ∈ range n, z^i‖ := by
  have h : ‖(∑ _ ∈ range n, (1:ℂ)) - ∑ i ∈ range n, z^i‖ ≤ n*(n*‖z-1‖) := by
    rw [←sum_sub_distrib]
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _ ∈ range n, (n:ℝ)*‖z-1‖ := by
        apply sum_le_sum
        intro i hi
        rw [norm_sub_rev]
        exact (geometric_upper hz i).trans (by gcongr; exact (mem_range.mp hi).le)
      _ = _ := by simp
  have h' := (norm_sub_norm_le _ _).trans h
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast] at h'
  linarith

lemma separation {z : ℂ} (hz : ‖z‖ = 1) {d : ℕ} (hd : 0 < d)
    (h : z^d = 1) (hn : z ≠ 1) : 1/(d:ℝ) ≤ ‖z-1‖ := by
  have h1 := geom_sum_mul z d
  rw [h,sub_self] at h1
  have hl := geometric_lower hz d
  rw [(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hn),norm_zero] at hl
  have hp : (0:ℝ)<d := by exact_mod_cast hd
  rw [div_le_iff₀ hp]
  have := nonpos_of_mul_nonpos_right hl hp
  linarith

lemma amplified {z : ℂ} (hz : ‖z‖ = 1) {B : ℕ} (hb : 4 ≤ B)
    (hs : ‖z-1‖ ≤ 1/(2*(B:ℝ))) : 2*‖z-1‖ ≤ ‖z^B-1‖ := by
  have hb' : (4:ℝ) ≤ B := by exact_mod_cast hb
  have hb0 : (0:ℝ) < B := by linarith
  rw [le_div_iff₀ (by positivity)] at hs
  rw [←geom_sum_mul,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply le_trans _ (geometric_lower hz B)
  have h1 : (1:ℝ)/2 ≤ 1-B*‖z-1‖ := by linarith
  nlinarith

lemma pair_save {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1) {g : ℝ}
    (h : g ≤ ‖x-y‖) (hg : 0 ≤ g) :
    ‖x+y‖ ≤ 2-g^2/4 := by
  have he : ‖x+y‖^2 + ‖x-y‖^2 = 4 := by
    rw [Complex.sq_norm,Complex.sq_norm, Complex.normSq_add,Complex.normSq_sub,
      ← Complex.sq_norm x, ← Complex.sq_norm y,hx,hy]
    norm_num
  nlinarith [sq_nonneg (‖x+y‖-2)]

variable {D : ℕ} [NeZero D]

def ch (a : ZMod D) : ℂ := ZMod.stdAddChar a

@[simp] lemma ch_zero : ch (0 : ZMod D) = 1 := AddChar.map_zero_eq_one _

@[simp] lemma ch_norm (a : ZMod D) : ‖ch a‖=1 := AddChar.norm_apply _ _

@[simp] lemma ch_one (a : ZMod D) : ch a = 1 ↔ a=0 :=
  (ZMod.isPrimitive_stdAddChar D).zmod_char_eq_one_iff _ _

lemma ch_add (a b : ZMod D) : ch (a+b) = ch a*ch b := AddChar.map_add_eq_mul _ _ _

lemma ch_pow (a : ZMod D) (k : ℕ) : ch a ^ k = ch (a*(k:ZMod D)) := by
  rw [mul_comm, ←nsmul_eq_mul]
  exact (AddChar.map_nsmul_eq_pow _ _ _).symm

@[simp] lemma ch_period (a : ZMod D) : ch a ^ D = 1 := by simp [ch_pow]

lemma ch_pow_ne {a : ZMod D} (ha : a ≠ 0) {k : ℕ} (hk : k.Coprime D) :
    ch a ^ k ≠ 1 := by
  rw [ch_pow, ne_eq, ch_one]
  intro h
  exact ha (((ZMod.isUnit_iff_coprime _ _).mpr hk).mul_left_inj.mp
    (show a * (k:ZMod D) = 0 * (k:ZMod D) by simpa using h))

lemma orth (r : ZMod D) :
    ∑ a : ZMod D, ch (a*r) = if r=0 then (D:ℂ) else 0 := by
  have h := AddChar.sum_mulShift r (ZMod.isPrimitive_stdAddChar D)
  simpa only [ch, mul_comm, ZMod.card, Nat.cast_ite, Nat.cast_zero] using h

lemma gap_in_block {z : ℂ} (hz : ‖z‖=1) (hD : z^D = 1) (h1 : z ≠ 1)
    {B J : ℕ} (hb : 4 ≤ B) (hj : D < 2^J) :
    ∃ i < J, 1/(2*(B:ℝ)) ≤ ‖z^(B^i)-1‖ := by
  by_contra! hn
  have hh (i : ℕ) (hi : i ≤ J) : (2:ℝ)^i * ‖z-1‖ ≤ ‖z^(B^i)-1‖ := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, mul_right_comm, pow_succ B, pow_mul]
      exact (mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (by rw [mul_comm _ (2:ℝ)]; exact
          amplified (z:=z^(B^i)) (by simp [hz]) hb (hn i hi).le)
  have hd := NeZero.pos D
  have hj0 : 0 < J := Nat.pos_of_ne_zero (by intro h; simp [h] at hj; omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  have low : 1/(D:ℝ) ≤ ‖z-1‖ := separation hz hd hD h1
  have hu := (hh i (by omega)).trans_lt (hn i (by omega))
  have hp : (0:ℝ)<D := by exact_mod_cast hd
  have hb' : (4:ℝ) ≤ B := by exact_mod_cast hb
  have hq : (D:ℝ)<2^i*2 := by rw [pow_succ] at hj; exact_mod_cast hj
  have : (1:ℝ)/2 < 2^i * (1/(D:ℝ)) := by
    rw [←mul_div_assoc, mul_one, lt_div_iff₀ hp]; linarith
  have h3 := this.trans_le (mul_le_mul_of_nonneg_left low (by positivity : (0:ℝ) ≤ 2^i))
  have h4 : 1/(2*(B:ℝ)) ≤ 1/2 := by gcongr; linarith
  linarith

end

section

/-! ## Digit blocks with carries

The two special digits insulate the two adjacent blocks from any incoming
carry. On these digits the sums over the higher blocks therefore agree up
to a fixed unit scalar. This gives a contraction both for studying one
congruence and for studying two digit sums. -/

lemma save_two {B i j : ℕ} (hB : 2 ≤ B) (hi : i < B) (hj : j < B) (hne : i ≠ j)
    {f : ℕ → ℂ} {A g : ℝ} (h : ∀ v < B, ‖f v‖ ≤ A)
    (hp : ‖f i+f j‖ ≤ (2-g^2/4)*A) :
    ‖∑ v ∈ range B, f v‖ ≤ ((B:ℝ)-g^2/4)*A := by
  have hi' := mem_range.mpr hi
  have hj' : j ∈ (range B).erase i := mem_erase.mpr ⟨Ne.symm hne, mem_range.mpr hj⟩
  let t := ((range B).erase i).erase j
  have hc : (t.card:ℝ) = B-2 := by
    dsimp [t]
    rw [card_erase_of_mem hj', card_erase_of_mem hi',card_range,Nat.sub_sub]
    norm_cast
  have hu : ‖∑ v ∈ t, f v‖ ≤ ((B:ℝ)-2)*A := by
    rw [←hc]
    refine (norm_sum_le ..).trans ?_
    rw [←nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun v hv => h _ (mem_range.mp
      (mem_of_mem_erase (mem_of_mem_erase hv)))
  rw [←add_sum_erase _ f hi', ←add_sum_erase _ f hj', ←add_assoc]
  exact (norm_add_le ..).trans ((add_le_add hp hu).trans (by linarith))

def Bound (a b : ℕ) (F : ℕ → ℕ → ℂ) (z : ℂ) (n : ℕ) (t : ℝ) : Prop :=
  ∀ c d : ℕ, c < a → d < b → ∀ r q : ℕ,
  ‖∑ x ∈ range n, z^x * F (s (a*x+c)+r) (s (b*x+d)+q)‖ ≤ (n:ℝ)*t

variable {a b n e i j : ℕ} {F : ℕ → ℕ → ℂ} {z w : ℂ} {t g : ℝ}

lemma bound_one (hf : ∀ r q, ‖F r q‖ ≤ 1) (hz : ‖z‖=1) (n : ℕ) :
    Bound a b F z n 1 := by
  intro c d _ _ r q
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul, norm_pow, hz, one_pow, one_mul]
  simpa using sum_le_card_nsmul (range n) (fun x => ‖F (s (a*x+c)+r) (s (b*x+d)+q)‖)
    1 (fun _ _ => hf _ _)

def Free (a e v : ℕ) : Prop :=
  ∀ c < a, a*v+c < 10^e ∧ s (a*v+c) = s (a*v)+s c

lemma free_shift {k v : ℕ} (ha : a < 10^k) (hv : a*v < 10^(e-k)) (he : k ≤ e) :
    Free a e (10^k*v) := by
  intro c hc
  rw [show a*(10^k*v)=10^k*(a*v) by ring]
  have hc' := hc.trans ha
  refine ⟨?_,by rw [s_split k _ hc',s_shift]⟩
  apply (Nat.add_lt_add_left hc' (10^k*(a*v))).trans_le
  rw [←Nat.mul_succ]
  apply (Nat.mul_le_mul_left _ hv).trans_eq
  rw [←pow_add, Nat.add_sub_of_le he]

def Align (a b i j : ℕ) (F : ℕ → ℕ → ℂ) (w : ℂ) : Prop :=
  ∀ x y, F (s (a*j)+x) (s (b*j)+y) = w * F (s (a*i)+x) (s (b*i)+y)

lemma block_step (he : 0<e) (hi : i < 10^e) (hj : j < 10^e) (hne : i≠j)
    (hia : Free a e i) (hib : Free b e i) (hja : Free a e j) (hjb : Free b e j)
    (hal : Align a b i j F w) (hw : ‖w‖=1) (hz : ‖z‖=1)
    (hg : 0≤g) (hg' : g ≤ ‖z^i - z^j*w‖)
    (ht : 0≤t) (h : Bound a b F (z^(10^e)) n t) :
    Bound a b F z (10^e*n) (t*Real.exp (-g^2/(4*10^e))) := by
  intro c d hc hd r q
  let B : ℕ := 10^e
  have hp : 0<B := by unfold B; positivity
  have hb : 2 ≤ B := (show 2 ≤ 10^1 by decide).trans (Nat.pow_le_pow_right (by decide) he)
  let H (v : ℕ) := ∑ x ∈ range n,
    (z^B)^x * F (s (a*(B*x+v)+c)+r) (s (b*(B*x+v)+d)+q)
  let f (v : ℕ) := z^v * H v
  have heq : (∑ x ∈ range (B*n), z^x * F (s (a*x+c)+r) (s (b*x+d)+q)) =
      ∑ v ∈ range B, f v := by
    rw [sum_radix _ _ hp]
    simp only [f,H,pow_add,pow_mul,mul_sum]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro x _
    ring
  rw [heq]
  have hH (v : ℕ) (hv : v < B) : ‖H v‖ ≤ (n:ℝ)*t := by
    have carry (m l : ℕ) (hl : l < m) : (m*v+l)/B < m := by
      rw [Nat.div_lt_iff_lt_mul hp]
      exact (Nat.add_lt_add_left hl _).trans_le (by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ hv)
    have shift (m l x : ℕ) :
        s (m*(B*x+v)+l) = s (m*x+(m*v+l)/B)+s ((m*v+l)%B) := by
      rw [show m*(B*x+v)+l = B*(m*x+(m*v+l)/B)+(m*v+l)%B by
          linear_combination (Nat.div_add_mod (m*v+l) B).symm,
        s_split e _ (Nat.mod_lt _ hp)]
    unfold H
    simp only [shift,add_assoc]
    exact h _ _ (carry _ _ hc) (carry _ _ hd) _ _
  have hf (v : ℕ) (hv : v < B) : ‖f v‖ ≤ (n:ℝ)*t := by
    simpa [f,norm_mul,hz] using hH v hv
  have special {v l m : ℕ} (h : Free m e v) (hl : l < m) (x u : ℕ) :
      s (m*(B*x+v)+l)+u = s (m*v)+(s (m*x)+s l+u) := by
    rw [show m*(B*x+v)+l=B*(m*x)+(m*v+l) by ring, s_split e _ (h l hl).1,(h l hl).2]
    omega
  have hji : H j = w * H i := by
    unfold H
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [special hja hc, special hjb hd,special hia hc,special hib hd,hal]
    ring
  have pp : ‖f i + f j‖ ≤ (2-g^2/4)*((n:ℝ)*t) := by
    unfold f
    rw [hji, ←mul_assoc (z^j), ←add_mul,norm_mul]
    exact mul_le_mul (pair_save (by simp [hz]) (by simp [hz,hw]) hg' hg)
      (hH i hi) (norm_nonneg _) (le_trans (norm_nonneg _)
        (pair_save (by simp [hz]) (by simp [hz,hw]) hg' hg))
  refine (save_two hb hi hj hne hf pp).trans ?_
  have hp' : (0:ℝ)<B := by positivity
  have he' := Real.add_one_le_exp (-g^2/(4*(B:ℝ)))
  have H1 : (B:ℝ)-g^2/4 ≤ B * Real.exp (-g^2/(4*(B:ℝ))) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he' hp'.le)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right H1 (by positivity : 0≤(n:ℝ)*t)).trans_eq ?_
  dsimp [B]; push_cast; ring

end

section

structure Pair (a b e i j : ℕ) (F : ℕ → ℕ → ℂ) (w : ℂ) : Prop where
  he : 0 < e
  hi : i < 10^e
  hj : j < 10^e
  ne : i ≠ j
  ia : Free a e i
  ib : Free b e i
  ja : Free a e j
  jb : Free b e j
  eq : Align a b i j F w
  hw : ‖w‖ = 1

variable {a b n e i j k J : ℕ} {F : ℕ → ℕ → ℂ} {z w : ℂ} {t g : ℝ}

lemma Pair.step (P : Pair a b e i j F w) (hz : ‖z‖=1) (hg : 0≤g)
    (hg' : g ≤ ‖z^i - z^j*w‖) (ht : 0≤t) (h : Bound a b F (z^(10^e)) n t) :
    Bound a b F z (10^e*n) (t*Real.exp (-g^2/(4*10^e))) :=
  block_step P.he P.hi P.hj P.ne P.ia P.ib P.ja P.jb P.eq P.hw hz hg hg' ht h

lemma Pair.flat (P : Pair a b e i j F w) (hz : ‖z‖=1) (ht : 0≤t)
    (h : Bound a b F (z^(10^e)) n t) : Bound a b F z (10^e*n) t := by
  simpa using P.step hz le_rfl (norm_nonneg _) ht h

lemma Pair.pass (P : Pair a b e i j F w) (hz : ‖z‖=1) (ht : 0≤t)
    (h : Bound a b F (z^((10^e)^J)) n t) : Bound a b F z ((10^e)^J*n) t := by
  induction J generalizing z with
  | zero => simpa using h
  | succ J ih =>
    rw [pow_succ',pow_mul] at h
    rw [pow_succ', mul_assoc]
    exact P.flat hz ht (ih (by simp [hz]) h)

lemma Pair.gain (P : Pair a b e i j F w) (hz : ‖z‖=1) (hg : 0≤g) (ht : 0≤t)
    (gap : ∃ r < J, g ≤ ‖(z^((10^e)^r))^i - (z^((10^e)^r))^j*w‖)
    (h : Bound a b F (z^((10^e)^J)) n t) :
    Bound a b F z ((10^e)^J*n) (t*Real.exp (-g^2/(4*10^e))) := by
  induction J generalizing z with
  | zero => simp at gap
  | succ J ih =>
    rw [pow_succ', pow_mul] at h
    rw [pow_succ',mul_assoc]
    obtain ⟨r,hr,hr'⟩ := gap
    cases r with
    | zero =>
      simp only [pow_zero,pow_one] at hr'
      exact P.step hz hg hr' ht (P.pass (by simp [hz]) ht h)
    | succ r =>
      rw [pow_succ' _ r, pow_mul] at hr'
      exact P.flat hz (by positivity) (ih (by simp [hz])
        ⟨r, Nat.lt_of_succ_lt_succ hr,hr'⟩ h)

/-- Iterating contraction on disjoint groups of blocks. Extra leading
digits are unrestricted. -/
lemma Pair.repeat_gain (P : Pair a b e i j F w) (hz : ‖z‖=1) (hg : 0≤g)
    (hf : ∀ r q, ‖F r q‖ ≤ 1)
    (gap : ∀ u : ℕ, ∃ r < J,
      g ≤ ‖((z^((10^e)^u))^((10^e)^r))^i - ((z^((10^e)^u))^((10^e)^r))^j*w‖)
    {L : ℕ} (hs : e*J*k ≤ L) :
    Bound a b F z (10^L) (Real.exp (-(k:ℝ)*g^2/(4*10^e))) := by
  have aux (t u : ℕ) :
      Bound a b F (z^((10^e)^u)) (((10^e)^J)^t*10^(L-e*J*k))
        (Real.exp (-(t:ℝ)*g^2/(4*10^e))) := by
    induction t generalizing u with
    | zero =>
      simp only [pow_zero,one_mul,Nat.cast_zero,neg_zero,zero_mul,zero_div,Real.exp_zero]
      exact bound_one hf (by simp [hz]) _
    | succ t ih =>
      have hr := ih (u+J)
      rw [pow_add _ u J,pow_mul] at hr
      rw [pow_succ',mul_assoc,Nat.cast_succ,
        show -((t:ℝ)+1)*g^2/(4*10^e) = -(t:ℝ)*g^2/(4*10^e) + -g^2/(4*10^e) by ring,
        Real.exp_add]
      exact P.gain (by simp [hz]) hg (by positivity) (gap u) hr
  simpa only [pow_zero,pow_one,←pow_mul,←pow_add,Nat.add_sub_of_le hs] using aux k 0

lemma free_zero (ha : a ≤ 10^e) : Free a e 0 := by
  intro c hc
  simpa using hc.trans_le ha

lemma shift_lt (he : 0 < e) (hv : i ≤ 10^e) : 10^e*i < 10^(4*e) := by
  have he' : e+e < 4*e := by omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left _ hv)
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) he'

lemma free_digit (he : 0 < e) (ha : a < 10^e) (hv : i ≤ 10^e) :
    Free a (4*e) (10^e*i) := by
  apply free_shift ha _ (by omega)
  apply lt_of_le_of_lt (Nat.mul_le_mul ha.le hv)
  rw [← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma swap_pair (he : 0 < e) (ha : a < 10^e) (hb : b < 10^e) (F : ℕ → ℕ → ℂ) :
    Pair a b (4*e) (10^e*1) (10^e*10) F 1 := by
  have h1 : 1 ≤ 10^e := Nat.one_le_pow _ _ (by decide)
  have h2 : 10 ≤ 10^e := by simpa using Nat.pow_le_pow_right (by decide : 0<10) he
  refine ⟨by omega, shift_lt he h1,shift_lt he h2,by omega,free_digit he ha h1,
    free_digit he hb h1,free_digit he ha h2,free_digit he hb h2,?_,norm_one⟩
  intro x y
  have sp (m : ℕ) : s (m*(10^e*10)) = s (m*(10^e*1)) := by
    rw [show m*(10^e*10) = 10^1*(m*(10^e*1)) by ring, s_shift]
  rw [one_mul,sp,sp b]

lemma to_sum (pa : 0<a) (pb : 0<b) (h : Bound a b F z n t) :
    ‖∑ x ∈ range n, z^x * F (s (a*x)) (s (b*x))‖ ≤ (n:ℝ)*t := by
  simpa using h 0 0 pa pb 0 0

end

/-! ## Distribution of digit sums in arithmetic progressions -/

section

open scoped Classical
variable {D : ℕ} [NeZero D]

/-- Any nonzero frequency is detected in a string of J consecutive blocks.
The exchange of 1 and 10 in an insulated part of the block preserves both
digit sums. -/
lemma detect {r : ZMod D} (hr : r ≠ 0) (hd : Nat.Coprime 30 D)
    {e J : ℕ} (he : 0 < e) (hj : D < 2^J) (u : ℕ) :
    ∃ v < J, 1/(2*(10:ℝ)^(4*e)) ≤
      ‖((ch r^((10^(4*e))^u))^((10^(4*e))^v))^(10^e*1) -
        ((ch r^((10^(4*e))^u))^((10^(4*e))^v))^(10^e*10)*1‖ := by
  let B : ℕ := 10^(4*e)
  let d : ℕ := 10^e*9
  have h10 := Nat.Coprime.of_dvd_left (show 10 ∣ 30 by decide) hd
  have h3 := Nat.Coprime.of_dvd_left (show 3 ∣ 30 by decide) hd
  have hb : 4 ≤ B := by
    apply (show 4 ≤ 10^1 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : Nat.Coprime (B^u*d) D :=
    ((h10.pow_left _).pow_left _).mul_left ((h10.pow_left _).mul_left (h3.pow_left 2))
  have hp : (ch r^(B^u*d))^D = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,ch_period,one_pow]
  obtain ⟨v,hv,hs⟩ := gap_in_block (z:=ch r^(B^u*d)) (by simp) hp (ch_pow_ne hr hc) hb hj
  refine ⟨v,hv,?_⟩
  let x := (ch r^(B^u))^(B^v)
  have hz : ‖x‖ = 1 := by simp [x]
  have e1 : (ch r^(B^u*d))^(B^v) = x^d := by
    dsimp [x]; simp only [←pow_mul]; rw [mul_right_comm]
  rw [e1,norm_sub_rev] at hs
  have e2 : 10^e*10 = 10^e*1+d := by dsimp [d]; ring
  rw [e2, mul_one (_^(_+_))]
  change _ ≤ ‖x^(10^e*1) - x^(10^e*1+d)‖
  rw [pow_add,←mul_one_sub, norm_mul,norm_pow,hz,one_pow,one_mul]
  simpa [B] using hs

def rate (e : ℕ) : ℝ := (1/(2*(10:ℝ)^(4*e)))^2 / (4*10^(4*e))

lemma rate_pos (e : ℕ) : 0 < rate e := by unfold rate; positivity

lemma mod_signal {r : ZMod D} (hr : r ≠ 0) (hd : Nat.Coprime 30 D)
    {e J k L a b : ℕ} (he : 0 < e) (hj : D < 2^J) (hl : 4*e*J*k ≤ L)
    (ha : a < 10^e) (hb : b < 10^e) (pa : 0 < a) (pb : 0 < b)
    {F : ℕ → ℕ → ℂ} (hf : ∀ x y, ‖F x y‖≤1) :
    ‖∑ x ∈ range (10^L), ch r^x * F (s (a*x)) (s (b*x))‖ ≤
      (10:ℝ)^L * Real.exp (-rate e * k) := by
  have h := (swap_pair he ha hb F).repeat_gain (ch_norm r) (by positivity)
    hf (detect hr hd he hj) hl
  have h' := to_sum pa pb h
  push_cast at h'
  exact h'.trans_eq (by congr 2; unfold rate; ring)

def tick (p : Prop) : ℝ := if p then 1 else 0

lemma tick_pos (p : Prop) : 0 ≤ tick p := by unfold tick; split <;> norm_num
lemma tick_le (p : Prop) : tick p ≤ 1 := by unfold tick; split <;> norm_num
@[simp] lemma tick_yes {p : Prop} (h : p) : tick p = 1 := by simp [tick,h]
lemma tick_no {p : Prop} (h : ¬p) : tick p = 0 := by simp [tick,h]

def mass (n : ℕ) (p : ℕ → Prop) : ℝ := ∑ i ∈ range n, tick (p i)

lemma mass_pos (n : ℕ) (p : ℕ → Prop) : 0 ≤ mass n p := sum_nonneg fun _ _ => tick_pos _

lemma mass_le (n : ℕ) (p : ℕ → Prop) : mass n p ≤ n := by
  simpa [mass] using sum_le_card_nsmul (range n) (fun i => tick (p i)) (1:ℝ)
    (fun _ _ => tick_le _)

lemma mass_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    mass n p = ((range n).filter p).card := by
  calc
    _ = ∑ _i ∈ (range n).filter p, (1:ℝ) := by
      rw [sum_filter]; exact sum_congr rfl fun i _ => by by_cases h : p i <;> simp [tick,h]
    _ = _ := by simp

lemma mass_congr {n : ℕ} {p q : ℕ → Prop} (h : ∀ i<n, p i ↔ q i) :
    mass n p = mass n q := sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

lemma mass_mono {n : ℕ} {p q : ℕ → Prop} (h : ∀ i<n, p i → q i) :
    mass n p ≤ mass n q := by
  apply sum_le_sum
  intro i hi
  by_cases hp : p i
  · rw [tick_yes hp,tick_yes (h i (mem_range.mp hi) hp)]
  · rw [tick_no hp]; exact tick_pos _

lemma mass_filter {n : ℕ} {U : ℕ → ZMod D} {P : ℕ → Prop} {t : ℝ} (ht : 0≤t)
    (h : ∀ r : ZMod D, r≠0 →
      ‖∑ x ∈ range n, ch (r*U x)*(tick (P x):ℂ)‖ ≤ t) :
    |(D:ℝ)*mass n (fun x => P x ∧ U x=0) - mass n P| ≤ D*t := by
  let H (r : ZMod D) := ∑ x ∈ range n, ch (r*U x)*(tick (P x):ℂ)
  have he : ∑ r : ZMod D, H r = (D:ℂ)*(mass n (fun x => P x ∧ U x=0) : ℂ) := by
    unfold H mass
    rw [sum_comm,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [←sum_mul,orth]
    by_cases hu : U x = 0 <;> simp [hu,tick]
  have h0 : H 0 = (mass n P:ℂ) := by simp [H,mass]
  rw [←Real.norm_eq_abs, ←Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_natCast, ← he, ← h0,
    ←sum_erase_add _ H (mem_univ (0:ZMod D)), add_sub_cancel_right]
  refine (norm_sum_le ..).trans ?_
  have hb := sum_le_card_nsmul (univ.erase (0:ZMod D)) (fun r => ‖H r‖) t
    (fun r hr => h r (mem_erase.mp hr).1)
  rw [nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,ZMod.card] at hb
  exact hb.trans (by gcongr; omega)

end

section

open scoped Classical

/-- Decimal digit sums with a residue constraint, allowing an affine suffix. -/
lemma residue_bound {a b D e J k L : ℕ} (hD : 0 < D) (hd : Nat.Coprime 30 D)
    (he : 0 < e) (hj : D < 2^J) (hl : 4*e*J*k ≤ L)
    (ha : a < 10^e) (hb : b < 10^e) (pa : 0 < a) (pb : 0 < b)
    (P : ℕ → ℕ → Prop) {u : ℕ} (hu : u.Coprime D) (c : ℕ) :
    |(D:ℝ)*mass (10^L) (fun x => P (s (a*x)) (s (b*x)) ∧ D ∣ u*x+c) -
        mass (10^L) (fun x => P (s (a*x)) (s (b*x)))| ≤
      (D:ℝ)*((10:ℝ)^L * Real.exp (-rate e * k)) := by
  let : NeZero D := ⟨hD.ne'⟩
  let U (x : ℕ) := ((u*x+c:ℕ):ZMod D)
  have eq (x : ℕ) : D ∣ u*x+c ↔ U x = 0 := (ZMod.natCast_eq_zero_iff _ _).symm
  simp_rw [eq]
  apply mass_filter (by positivity)
  intro r hr
  have hn : r*(u:ZMod D) ≠ 0 := fun h => hr
    (((ZMod.isUnit_iff_coprime _ _).mpr hu).mul_left_inj.mp (by rw [h,zero_mul]))
  let F (x y : ℕ) : ℂ := ch (r*(c:ZMod D)) * (tick (P x y):ℂ)
  have hf (x y : ℕ) : ‖F x y‖ ≤ 1 := by
    unfold F
    rw [norm_mul,ch_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (tick_pos _)]
    exact tick_le _
  refine le_trans (le_of_eq ?_) (mod_signal hn hd he hj hl ha hb pa pb hf)
  congr 1
  refine sum_congr rfl fun x _ => ?_
  simp only [F,U,Nat.cast_add,Nat.cast_mul,mul_add,←mul_assoc,ch_add,ch_pow]

/-- We use an exponent e with a dividing 10^e-1. -/
lemma period_exists (a : ℕ) (pa : 0<a) (h : a.Coprime 10) :
    ∃ e : ℕ, 0 < e ∧ a < 10^e ∧ a ∣ 10^e-1 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt a (by decide : 1 < (10:ℕ))
  have hp : 0<k := by
    by_contra! h0
    rw [show k=0 by omega, pow_zero] at hk
    omega
  have ht := Nat.totient_pos.mpr pa
  have h1 : k ≤ a.totient*k := Nat.le_mul_of_pos_left _ ht
  refine ⟨a.totient*k, by positivity, hk.trans_le (Nat.pow_le_pow_right (by decide) h1),?_⟩
  rw [←Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide)),pow_mul]
  simpa using (Nat.ModEq.pow_totient h.symm).symm.pow k

end

/-! ## Simultaneous digit sums of two distinct multiples -/

section

variable {W : ℕ} [NeZero W]

def ph (r t : ZMod W) (x y : ℕ) : ℂ :=
  ch (r*(x:ZMod W)+t*(y:ZMod W))

@[simp] lemma ph_norm (r t : ZMod W) (x y : ℕ) : ‖ph r t x y‖=1 := ch_norm _

lemma nonzero_pair {r t : ZMod W} (h : r≠0 ∨ t≠0) {u v : ℕ} (hv : v < u)
    (hc : ∀ j, 0 < j → j ≤ u → Nat.Coprime j W) :
    ph r t u u ≠ 1 ∨ ph r t u v ≠ 1 := by
  simp only [ph, ne_eq, ch_one]
  by_contra! H
  have h1 : IsUnit (u:ZMod W) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hc _ (Nat.zero_le v |>.trans_lt hv) le_rfl)
  have h2 : IsUnit ((u-v:ℕ):ZMod W) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hc _ (by omega) (by omega))
  have ht : t=0 := by
    apply h2.mul_left_inj.mp
    rw [zero_mul,Nat.cast_sub hv.le,mul_sub]
    linear_combination H.1 - H.2
  have hr : r=0 := by
    apply h1.mul_left_inj.mp
    simpa [ht] using H.1
  tauto

/-- Two possible choices of isolated digits have independent effects on
the two sums. One uses a run of nines, the other its quotient by a. -/
lemma expose {a b e : ℕ} (hb : 0 < b) (hba : b < a) (_he : 0 < e)
    (ha : a < 10^e) (hd : a ∣ 10^e-1)
    {r t : ZMod W} (h : r≠0 ∨ t≠0)
    (hc : ∀ j, 0 < j → j ≤ 9*e → Nat.Coprime j W) :
    ∃ j : ℕ, 0 < j ∧ j ≤ 10^e ∧ ph r t (s (a*j)) (s (b*j)) ≠ 1 := by
  obtain ⟨v,hv⟩ := hd
  have hpa := hb.trans hba
  have h0 : 0 < 10^e-1 := by omega
  have hpv : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ h0 : 0<a*v)
  have hvle : v ≤ 10^e := by
    have := Nat.le_mul_of_pos_left v hpa
    omega
  have h1 : s (a*v) = 9*e := by
    rw [←hv]
    simpa using s_nines (k:=e) (a:=1) one_pos (by omega)
  have h2 : s (b*v) < 9*e := s_lt (by
    have := Nat.mul_lt_mul_of_pos_right hba hpv
    omega)
  rcases nonzero_pair h h2 hc with h|h
  · exact ⟨10^e-1,h0,by omega,by
      rw [s_nines hpa ha.le,s_nines hb (hba.trans ha).le]; exact h⟩
  · exact ⟨v,hpv,hvle,by rw [h1]; exact h⟩

lemma ph_pair {a b e v : ℕ} (he : 0 < e) (ha : a < 10^e) (hb : b < 10^e)
    (hv : 0 < v) (hv' : v ≤ 10^e) (r t : ZMod W) :
    Pair a b (4*e) 0 (10^e*v) (ph r t) (ph r t (s (a*v)) (s (b*v))) := by
  have hs : 10^e ≤ 10^(4*e) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega, by positivity,shift_lt he hv',ne_of_lt (by positivity),
    free_zero (ha.le.trans hs), free_zero (hb.le.trans hs),
    free_digit he ha hv', free_digit he hb hv',?_,ph_norm ..⟩
  intro x y
  simp only [mul_zero,s_zero,zero_add,show ∀ m : ℕ, m*(10^e*v)=10^e*(m*v) from
    fun m => by ring, s_shift,ph,Nat.cast_add,←ch_add]
  congr 1
  ring

lemma two_signal {a b e L k : ℕ} (hb : 0 < b) (hba : b < a) (he : 0 < e)
    (ha : a < 10^e) (hd : a ∣ 10^e-1) (hl : 4*e*k ≤ L)
    {r t : ZMod W} (h : r≠0 ∨ t≠0)
    (hc : ∀ j, 0 < j → j ≤ 9*e → Nat.Coprime j W) :
    ‖∑ x ∈ range (10^L), ph r t (s (a*x)) (s (b*x))‖ ≤
      (10:ℝ)^L * Real.exp (-(k:ℝ)*(1/(W:ℝ))^2/(4*10^(4*e))) := by
  obtain ⟨v,hv,hu,hn⟩ := expose hb hba he ha hd h hc
  have hgap := separation (ph_norm r t (s (a*v)) (s (b*v))) (NeZero.pos W)
    (by unfold ph; exact ch_period _) hn
  rw [norm_sub_rev] at hgap
  have hq := (ph_pair he ha (hba.trans ha) hv hu r t).repeat_gain (J:=1) (k:=k) (L:=L)
    (z:=1) (g:=1/(W:ℝ)) norm_one (by positivity)
    (fun _ _ => (ph_norm ..).le) (fun _ => ⟨0,by decide, by simpa using hgap⟩) (by simpa using hl)
  simpa using to_sum (hb.trans hba) hb hq

end

section

open scoped Classical
variable {W : ℕ} [NeZero W]

lemma ph_orth (i j p : ℕ) :
    ∑ rt : ZMod W × ZMod W, ph rt.1 rt.2 i j * ph (-rt.1) (-rt.2) p p =
      (W:ℂ)^2 * (tick ((i:ZMod W)=p ∧ (j:ZMod W)=p):ℂ) := by
  have he (r t : ZMod W) : ph r t i j * ph (-r) (-t) p p =
      ch (r*((i:ZMod W)-(p:ZMod W)))*ch (t*((j:ZMod W)-(p:ZMod W))) := by
    simp only [ph,←ch_add]
    congr 1
    ring
  rw [Fintype.sum_prod_type]
  simp only [he,←mul_sum,←sum_mul,orth,sub_eq_zero]
  by_cases h1 : (i:ZMod W)=p <;> by_cases h2 : (j:ZMod W)=p <;>
    simp [h1,h2,tick,sq]

lemma two_count {a b L : ℕ} {E : ℝ} (hE : 0≤E) (p : ℕ)
    (h : ∀ r t : ZMod W, r≠0 ∨ t≠0 →
      ‖∑ x ∈ range (10^L), ph r t (s (a*x)) (s (b*x))‖ ≤ (10:ℝ)^L * E) :
    mass (10^L) (fun x => s (a*x)=p ∧ s (b*x)=p) ≤
      (10:ℝ)^L * (1/(W:ℝ)^2 + E) := by
  let A := ZMod W × ZMod W
  let H (rt : A) := (∑ x ∈ range (10^L), ph rt.1 rt.2 (s (a*x)) (s (b*x))) *
      ph (-rt.1) (-rt.2) p p
  let P (x : ℕ) := (s (a*x):ZMod W) = p ∧ (s (b*x):ZMod W) = p
  have hh : ∑ rt : A, H rt = (W:ℂ)^2 * (mass (10^L) P : ℂ) := by
    simp only [H,sum_mul]
    rw [sum_comm]
    simp only [A,ph_orth, mass,P, Complex.ofReal_sum,mul_sum]
  have h0 : H 0 = (10:ℂ)^L := by simp [H,ph,A]
  have ha : ‖∑ rt ∈ (univ.erase (0 : A)), H rt‖ ≤
      (W:ℝ)^2*((10:ℝ)^L * E) := by
    refine (norm_sum_le ..).trans ?_
    have h1 := sum_le_card_nsmul (univ.erase (0:A)) (fun rt => ‖H rt‖) ((10:ℝ)^L * E) (by
      rintro ⟨r,t⟩ hr
      have hne : r ≠ 0 ∨ t ≠ 0 := by
        by_contra! hne
        exact (mem_erase.mp hr).1 (Prod.ext hne.1 hne.2)
      simpa [H] using h r t hne)
    rw [nsmul_eq_mul] at h1
    apply h1.trans
    have hc : (((univ.erase (0:A)).card:ℕ):ℝ) ≤ (W:ℝ)^2 := by
      rw [sq]
      exact_mod_cast (card_le_univ _).trans_eq (by simp [A,Fintype.card_prod,ZMod.card])
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hm : (W:ℝ)^2*mass (10^L) P ≤ (10:ℝ)^L + (W:ℝ)^2*((10:ℝ)^L * E) := by
    rw [←abs_of_nonneg (by have := mass_pos (10^L) P; positivity :
      0 ≤ (W:ℝ)^2*mass (10^L) P), ←Real.norm_eq_abs,←Complex.norm_real,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,←hh,
      ← add_sum_erase _ _ (mem_univ (0:A))]
    refine (norm_add_le ..).trans (add_le_add ?_ ha)
    rw [h0,norm_pow]
    simp
  apply le_trans (b:=mass (10^L) P)
  · exact mass_mono fun x _ h => ⟨by rw [h.1],by rw [h.2]⟩
  have hwp : (0:ℝ)<W := by exact_mod_cast NeZero.pos W
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<(W:ℝ)^2)).mp
  exact hm.trans_eq (by field_simp)

end

/-! ## Choice of parameters and uniform estimates -/

section

/-- The sifting limit. -/
def Z (n : ℕ) := 2^(n^13)

lemma Z_pos (n : ℕ) : 0 < Z n := by unfold Z; positivity

lemma ev_ge (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)

lemma ev_power (c i j : ℕ) (h : i < j) : ∀ᶠ n : ℕ in atTop, c*n^i ≤ n^j := by
  filter_upwards [eventually_ge_atTop c, eventually_ge_atTop 1] with n hn hp
  exact (Nat.mul_le_mul_right _ hn).trans (by
    rw [←pow_succ']; exact Nat.pow_le_pow_right hp h)

lemma ev_pow (c : ℝ) (i j : ℕ) (h : i < j) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^i ≤ (n:ℝ)^j := by
  filter_upwards [ev_ge c,ev_ge 1] with n hn hp
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)^i)).trans (by
    rw [←pow_succ']; exact pow_le_pow_right₀ hp h)

lemma ev_exp {c : ℝ} (hc : 0 < c) (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ Real.exp (c*n) := by
  let d := ((k+1).factorial:ℝ)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [ev_ge (C*d / c^(k+1))] with n hn
  refine le_trans ?_ (Real.pow_div_factorial_le_exp (c*n) (by positivity) (k+1))
  rw [le_div_iff₀ hd,mul_pow,pow_succ (n:ℝ)]
  change _ * d ≤ _
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hn)
    (by positivity : 0 ≤ (n:ℝ)^k)
  linarith only [hh]

lemma ev_Z (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ (Z n:ℝ) := by
  filter_upwards [ev_exp (Real.log_pos (by norm_num : (1:ℝ)<2)) C k,
    ev_ge 1] with n hn hp
  refine hn.trans ?_
  unfold Z
  push_cast
  rw [←Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow,mul_comm]
  push_cast
  have hn13 : (n:ℝ) ≤ (n:ℝ)^13 := by simpa using pow_le_pow_right₀ hp (by decide : 1 ≤ 13)
  exact mul_le_mul_of_nonneg_right hn13 (Real.log_pos (by norm_num : (1:ℝ)<2)).le

lemma ev_Z_nat (C k : ℕ) : ∀ᶠ n : ℕ in atTop, C*n^k ≤ Z n := by
  filter_upwards [ev_Z C k] with n hn
  exact_mod_cast hn

end

section

lemma ev_two_error {C R : ℝ} (hc : 1 ≤ C) (hr : 0<R) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℝ, (n:ℝ)^29 ≤ w → w ≤ C*n^29 →
      1/w^2 + Real.exp (-(n:ℝ)^59*(1/w)^2/R) ≤ 1/(n:ℝ)^57 := by
  have hc' : 0<C := by linarith
  filter_upwards [ev_ge 2, ev_exp (by positivity : 0 < 1/(C^2*R)) 2 57] with n hn he
  have hpn : 0<(n:ℝ) := by linarith
  intro w hw hu
  have hpw : 0<w := (by positivity : 0<(n:ℝ)^29).trans_le hw
  have ha : 2*(n:ℝ)^57 ≤ w^2 := by
    calc
      _ ≤ n*(n:ℝ)^57 := by gcongr
      _ = ((n:ℝ)^29)^2 := by ring
      _ ≤ w^2 := by gcongr
  have hb : 2*(n:ℝ)^57 ≤ Real.exp ((n:ℝ)^59*(1/w)^2/R) := by
    refine he.trans (Real.exp_le_exp.mpr ?_)
    field_simp
    have hh := pow_le_pow_left₀ hpw.le hu 2
    linarith only [hh]
  rw [neg_mul,neg_div,Real.exp_neg,←one_div]
  calc
    _ ≤ 1/(2*(n:ℝ)^57)+1/(2*(n:ℝ)^57) := by gcongr
    _ = _ := by ring

/-- Uniform anti-concentration for two different multipliers. -/
lemma ev_two {a b : ℕ} (hb : 0<b) (hba : b<a) (hc : a.Coprime 10) :
    ∀ᶠ n : ℕ in atTop, ∀ L p : ℕ, n^60 ≤ 10*L →
      mass (10^L) (fun x => s (a*x)=p ∧ s (b*x)=p) ≤ (10:ℝ)^L/(n:ℝ)^57 := by
  obtain ⟨e,he,ha,hd⟩ := period_exists a (hb.trans hba) hc
  let C := (9*e).factorial
  have hp : 1 ≤ C := Nat.factorial_pos _
  have hcp : (1:ℝ)≤C := by exact_mod_cast hp
  filter_upwards [ev_two_error (C:=(C:ℝ)+1) (by linarith)
      (by positivity : 0<(4*10^(4*e):ℝ)),
    ev_power (10*(4*e)) 59 60 (by decide),ev_ge 1] with n herr hn hpn
  intro L p hl
  let W := 1+n^29*C
  have : NeZero W := ⟨by unfold W; omega⟩
  have hcop (i : ℕ) (hi : 0 < i) (hu : i≤9*e) : Nat.Coprime i W := by
    apply Nat.Coprime.of_dvd_left (Nat.dvd_factorial hi hu)
    exact (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  have ht : 4*e*n^59 ≤ L := by rw [mul_assoc] at hn; omega
  have hu := two_count (W:=W) (a:=a) (b:=b) (L:=L) (by positivity :
      0 ≤ Real.exp (-((n^59:ℕ):ℝ)*(1/(W:ℝ))^2/(4*10^(4*e)))) p
    (fun _ _ h => two_signal hb hba he ha hd ht h hcop)
  refine hu.trans ?_
  push_cast
  rw [div_eq_mul_one_div ((10:ℝ)^L)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply herr
  · unfold W; push_cast
    nlinarith only [mul_le_mul_of_nonneg_left hcp (pow_nonneg (Nat.cast_nonneg n) 29)]
  · unfold W; push_cast
    linarith only [one_le_pow₀ hpn (n:=29)]

end

section

def depth (n : ℕ) := 10*n^13

lemma ev_small_modulus :
    ∀ᶠ n : ℕ in atTop, (Z n)^(depth n+1) < 2^(n^27) := by
  filter_upwards [ev_power 12 26 27 (by decide), eventually_ge_atTop 1] with n hn hp
  unfold Z depth
  rw [←pow_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have h1 : n^13 ≤ n^26 := Nat.pow_le_pow_right hp (by decide)
  have h2 : 0 < n^13 := by positivity
  linarith

lemma ev_res_error (e : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, D < 2^(n^27) →
    (D:ℝ)*Real.exp (-rate e*(n^30:ℕ)) ≤ 1/(Z n:ℝ)^15 := by
  have he := rate_pos e
  filter_upwards [ev_pow (16*Real.log 2/rate e) 27 30 (by decide),
    eventually_ge_atTop 1] with n hn hp D hd
  have hz : 0 < (Z n:ℝ) := by exact_mod_cast Z_pos n
  have h0 : (D:ℝ)*(Z n:ℝ)^15 ≤ (2:ℝ)^(16*n^27) := by
    norm_cast
    refine (Nat.mul_le_mul_right _ hd.le).trans ?_
    unfold Z
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by
      have : n^13 ≤ n^27 := Nat.pow_le_pow_right hp (by decide)
      omega)
  have h1 : (D:ℝ)*(Z n:ℝ)^15 ≤ Real.exp (rate e*(n:ℝ)^30) := by
    apply h0.trans
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_pow]
    push_cast
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at hn
    linarith only [hn]
  rw [neg_mul, Real.exp_neg]
  push_cast
  field_simp
  exact h1

/-- Distribution in progressions up to the required level, for arbitrary
restrictions on the digit sums. -/
lemma ev_res {a b : ℕ} (pa : 0<a) (pb : 0<b) :
    ∀ᶠ n : ℕ in atTop, ∀ L D u c : ℕ, n^60 ≤ 10*L → 0<D → Nat.Coprime 30 D →
      D ≤ (Z n)^(depth n+1) → Nat.Coprime u D → ∀ P : ℕ → ℕ → Prop,
      |(D:ℝ)*mass (10^L) (fun x => P (s (a*x)) (s (b*x)) ∧ D ∣ u*x+c) -
        mass (10^L) (fun x => P (s (a*x)) (s (b*x)))| ≤
          (10:ℝ)^L/(Z n:ℝ)^15 := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (max a b) (by decide : 1<(10:ℕ))
  have ha := (le_max_left _ _).trans_lt he
  have hb := (le_max_right _ _).trans_lt he
  have pe : 0 < e := Nat.pos_of_ne_zero fun h => by rw [h,pow_zero] at ha; omega
  filter_upwards [ev_power (10*(4*e)) 57 60 (by decide), ev_small_modulus, ev_res_error e]
    with n hn hm herr L D u c hl pd hd hm' hu P
  have hh := hm'.trans_lt hm
  have hlen : 4*e*n^27*n^30 ≤ L := by
    rw [mul_assoc,←pow_add]
    rw [mul_assoc] at hn
    norm_num
    omega
  refine (residue_bound pd hd pe hh hlen ha hb pa pb P hu c).trans ?_
  rw [mul_left_comm,div_eq_mul_one_div ((10:ℝ)^L)]
  exact mul_le_mul_of_nonneg_left (herr D hh) (by positivity)

end

/-! ## Sifting out small prime factors -/

section

/-- The primes to be sifted out. The factors 2, 3 and 5 will be
excluded separately by the suffix and the digit sum. -/
def primes (z : ℕ) := (range (z+1)).filter fun q => q.Prime ∧ Nat.Coprime 30 q

lemma mem_primes {q z : ℕ} : q ∈ primes z ↔ q ≤ z ∧ q.Prime ∧ Nat.Coprime 30 q := by
  simp [primes]

lemma prime_odd {q z : ℕ} (h : q ∈ primes z) : 3 ≤ q ∧ q%2=1 := by
  obtain ⟨_,hp,hc⟩ := mem_primes.mp h
  have hne : q ≠ 2 := by rintro rfl; exact (by decide : ¬Nat.Coprime 30 2) hc
  have := hp.two_le
  exact ⟨by omega, Nat.odd_iff.mp (hp.odd_of_ne_two hne)⟩

def density (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1-1/(q:ℝ))
def boost (S : Finset ℕ) : ℝ := ∏ q ∈ S, (1+2/(q:ℝ))

lemma density_bounds {S : Finset ℕ} {z : ℕ} (hs : S ⊆ primes z) :
    0 < density S ∧ density S ≤ 1 := by
  have h0 (q) (hq : q ∈ S) : 0 < 1-1/(q:ℝ) := by
    have hh : (3:ℝ) ≤ q := by exact_mod_cast (prime_odd (hs hq)).1
    rw [sub_pos,div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨prod_pos h0,prod_le_one (fun q hq => (h0 q hq).le)
    (fun q _ => sub_le_self _ (by positivity))⟩

lemma boost_one (S : Finset ℕ) : 1 ≤ boost S :=
  one_le_prod fun _ _ => le_add_of_nonneg_right (by positivity)

lemma boost_le {S : Finset ℕ} {z : ℕ} (hs : S ⊆ primes z) :
    boost S ≤ ((z:ℝ)+1)^2 := by
  induction S using Finset.induction_on_max generalizing z with
  | empty => simp only [boost, prod_empty]; exact one_le_pow₀ (by simp)
  | insert q S hq ih =>
    have hp := mem_primes.mp (hs (mem_insert_self ..))
    have hpos : 0 < (q:ℝ) := by exact_mod_cast hp.2.1.pos
    have hqs : q ∉ S := fun h => lt_irrefl _ (hq q h)
    have h1 : S ⊆ primes (q-1) := by
      intro r hr
      have hu := (mem_primes.mp (hs (mem_insert_of_mem hr))).2
      exact mem_primes.mpr ⟨by have := hq r hr; omega,hu⟩
    have hh := ih h1
    rw [Nat.cast_sub hp.2.1.pos,Nat.cast_one,sub_add_cancel] at hh
    rw [boost, prod_insert hqs]
    calc
      _ ≤ (1+2/(q:ℝ))*q^2 := mul_le_mul_of_nonneg_left hh (by positivity)
      _ ≤ ((q:ℝ)+1)^2 := by field_simp; nlinarith
      _ ≤ _ := by gcongr; exact hp.1

/-- The crude lower bound for the sieve density only uses the spacing of odd primes. -/
lemma density_lower {S : Finset ℕ} {z : ℕ} (hz : 1 ≤ z) (hs : S ⊆ primes z) :
    1 ≤ density S ^ 2 * z := by
  induction S using Finset.induction_on_max generalizing z with
  | empty => simpa [density] using (show (1:ℝ) ≤ z by exact_mod_cast hz)
  | insert q S hq ih =>
    have hm := hs (mem_insert_self q S)
    obtain ⟨hp,ho⟩ := prime_odd hm
    have hpos : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
    have hqs : q ∉ S := fun h => lt_irrefl _ (hq q h)
    have h1 : S ⊆ primes (q-2) := by
      intro r hr
      have hmem := hs (mem_insert_of_mem hr)
      have hr1 := (prime_odd hmem).2
      exact mem_primes.mpr ⟨by have := hq r hr; omega,(mem_primes.mp hmem).2⟩
    have hh := ih (by omega) h1
    rw [Nat.cast_sub (by omega : 2 ≤ q),Nat.cast_ofNat] at hh
    have h2 : (q:ℝ)-2 ≤ (1-1/(q:ℝ))^2 * z := by
      calc
        _ ≤ (1-1/(q:ℝ))^2 * q := by field_simp; nlinarith
        _ ≤ _ := by gcongr; exact (mem_primes.mp hm).1
    refine hh.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg (density S))).trans_eq ?_)
    rw [density,density,prod_insert hqs]
    ring

end

section

variable {S : Finset ℕ} {q y D z : ℕ}

def avoid (D y : ℕ) (S : Finset ℕ) := D ∣ y ∧ ∀ q ∈ S, ¬ D*q ∣ y

def sift (m : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) (D : ℕ) (S : Finset ℕ) :=
  mass m (fun i => P i ∧ avoid D (f i) S)

lemma avoid_insert :
    avoid D y (insert q S) ↔ avoid D y S ∧ ¬ D*q ∣ y := by
  simp [avoid,and_left_comm,and_comm]

lemma avoid_mul (hD : 0<D) (hq : q ∉ S) (hs : insert q S ⊆ primes z) :
    avoid (D*q) y S ↔ avoid D y S ∧ D*q ∣ y := by
  constructor
  · rintro ⟨hd,h⟩
    refine ⟨⟨dvd_trans (dvd_mul_right ..) hd,?_⟩,hd⟩
    intro r hr hd'
    have hcop : q.Coprime r :=
      (Nat.coprime_primes (mem_primes.mp (hs (mem_insert_self ..))).2.1
        (mem_primes.mp (hs (mem_insert_of_mem hr))).2.1).mpr (by rintro rfl; contradiction)
    apply h r hr
    obtain ⟨w,rfl⟩ := dvd_trans (dvd_mul_right D q) hd
    rw [mul_assoc,Nat.mul_dvd_mul_iff_left hD]
    exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mul_dvd_mul_left hD hd)
      (Nat.dvd_of_mul_dvd_mul_left hD hd')
  · rintro ⟨⟨_,h⟩,hd⟩
    refine ⟨hd,fun r hr he => h r hr ?_⟩
    rw [mul_right_comm] at he
    exact dvd_trans (dvd_mul_right ..) he

lemma sift_insert (m : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ)
    (hD : 0<D) (hq : q ∉ S) (hs : insert q S ⊆ primes z) :
    sift m P f D (insert q S) = sift m P f D S - sift m P f (D*q) S := by
  unfold sift mass
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [avoid_insert,avoid_mul hD hq hs]
  unfold tick
  split_ifs <;> first | norm_num1; done | tauto

lemma sift_empty (m : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) (D : ℕ) :
    sift m P f D ∅ = mass m (fun i => P i ∧ D ∣ f i) := by
  simp [sift,avoid]

lemma sift_le (m : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) (D : ℕ) (S : Finset ℕ) :
    sift m P f D S ≤ mass m (fun i => P i ∧ D ∣ f i) :=
  mass_mono fun _ _ h => ⟨h.1,h.2.1⟩

lemma sift_pos (m : ℕ) (P : ℕ → Prop) (f : ℕ → ℕ) (D : ℕ) (S : Finset ℕ) :
    0 ≤ sift m P f D S := mass_pos ..

/-- One step of the weighted error recursion. -/
lemma combine_errors {x y t a b E u : ℝ} (ha : 0≤a) (hb : 0<b) (hE : 0≤E)
    (hx : |x-t| ≤ (E+u)*a) (hy : |y-t| ≤ (E+2*u)*a) :
    |(x-y/b)-(1-1/b)*t| ≤ (E+u)*((1+2/b)*a) := by
  rw [show (x-y/b)-(1-1/b)*t = (x-t)-(y-t)/b by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_div,abs_of_pos hb]
  refine (add_le_add hx (div_le_div_of_nonneg_right hy hb.le)).trans ?_
  field_simp
  nlinarith only [mul_nonneg ha hE]

end

section

/-- A truncated inclusion-exclusion with a remainder controlled by
positivity. Here j is the number of further prime factors for which
distribution is available. -/
lemma sieve {m z M : ℕ} {E : ℝ} (P : ℕ → Prop) (f : ℕ → ℕ) (hz : 0<z) (hE : 0 ≤ E)
    (h : ∀ D : ℕ, 0<D → Nat.Coprime 30 D → D ≤ M →
      |(D:ℝ)*mass m (fun i => P i ∧ D ∣ f i) - mass m P| ≤ E)
    (S : Finset ℕ) (hs : S ⊆ primes z) (D j : ℕ) (hD : 0<D) (hc : Nat.Coprime 30 D)
    (hm : D*z^j ≤ M) :
    |(D:ℝ)*sift m P f D S - density S * mass m P| ≤
      (E+(m:ℝ)/2^j)*boost S := by
  induction S using Finset.induction_on generalizing D j with
  | empty =>
    have hd : D ≤ M := (Nat.le_mul_of_pos_right D (by positivity : 0 < z^j)).trans hm
    simpa [sift_empty,density,boost] using
      (h D hD hc hd).trans (le_add_of_nonneg_right (by positivity : 0 ≤ (m:ℝ)/2^j))
  | @insert q S hq ih =>
    have hs' : S ⊆ primes z := fun _ hr => hs (mem_insert_of_mem hr)
    obtain ⟨hqz,hp,hcop⟩ := mem_primes.mp (hs (mem_insert_self q S))
    have hqp : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hboost := boost_one (insert q S)
    cases j with
    | zero =>
      rw [pow_zero,mul_one] at hm
      rw [pow_zero,div_one]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hboost)
      have ht := mass_le m P
      have h0 := mass_pos m P
      have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) (sift_pos m P f D (insert q S))
      have hu := mul_le_mul_of_nonneg_left (sift_le m P f D (insert q S))
        (Nat.cast_nonneg (α:=ℝ) D)
      have hd := density_bounds hs
      have h1 := mul_nonneg hd.1.le h0
      have h2 := mul_le_of_le_one_left h0 hd.2
      have h3 := (abs_le.mp (h D hD hc hm)).2
      rw [abs_le]
      constructor <;> linarith
    | succ j =>
      have hx := ih hs' D (j+1) hD hc hm
      have hm' : D*q*z^j ≤ M := by
        rw [mul_assoc]
        refine (Nat.mul_le_mul_left D (Nat.mul_le_mul_right _ hqz)).trans ?_
        rw [←pow_succ']
        exact hm
      have hy := ih hs' (D*q) j (Nat.mul_pos hD hp.pos) (hc.mul_right hcop) hm'
      rw [show (m:ℝ)/2^j = 2*((m:ℝ)/2^(j+1)) by rw [pow_succ]; ring] at hy
      have hh := combine_errors (zero_le_one.trans (boost_one S)) hqp hE hx hy
      rw [sift_insert m P f hD hq hs]
      rw [density,prod_insert hq,boost,prod_insert hq]
      convert hh using 2
      push_cast
      unfold density
      field_simp
      rfl

end

section

def δ (n : ℕ) : ℝ := density (primes (Z n))

lemma delta_pos (n : ℕ) : 0 < δ n := (density_bounds (Subset.refl _)).1

lemma ev_gap (C : ℝ) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^k ≤ δ n * Z n := by
  filter_upwards [ev_Z (C^2) (k*2)] with n hn
  have hh : 1 ≤ δ n^2 * Z n := density_lower (Z_pos n) (Subset.refl _)
  have hr := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) (Z n))
  have hp := delta_pos n
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,←pow_mul]
  exact hn.trans (by nlinarith only [hr])

lemma sieve_error {x z b : ℝ} (hz : 4 ≤ z) (hx : 0 ≤ x) (hb : b ≤ (z+1)^2) :
    (x/z^15+x/z^10)*b ≤ x/z^6 := by
  have hp : 0 < z := by linarith
  have hh : z^10 ≤ z^15 := pow_le_pow_right₀ (by linarith) (by decide)
  have h1 : b ≤ 4*z^2 := by nlinarith [sq_nonneg (z-1)]
  have h2 : 8 ≤ z^2 := by nlinarith
  calc
    _ ≤ (x/z^15+x/z^10)*(4*z^2) := by gcongr
    _ ≤ (x/z^10+x/z^10)*(4*z^2) := by gcongr
    _ ≤ _ := by field_simp; nlinarith only [mul_le_mul_of_nonneg_left h2 hx]

/-- The same sifting density occurs both in the main count and in the
upper bound on exceptional coincidences. -/
lemma ev_sift {a b : ℕ} (pa : 0<a) (pb : 0<b) :
    ∀ᶠ n : ℕ in atTop, ∀ L p u c : ℕ, n^60 ≤ 10*L → 0<p → Nat.Coprime 30 p →
      p ≤ Z n → u ∣ 30^2 → ∀ P : ℕ → ℕ → Prop,
      |(p:ℝ)*sift (10^L) (fun x => P (s (a*x)) (s (b*x))) (fun x => u*x+c) p
        (primes (Z n)) - δ n * mass (10^L) (fun x => P (s (a*x)) (s (b*x)))| ≤
          δ n * (10:ℝ)^L/(n:ℝ)^57 := by
  filter_upwards [ev_res pa pb,ev_Z 4 0,ev_gap 1 57,eventually_ge_atTop 1]
    with n hres hz hg hn L p u c hl hp hc hm hu P
  simp only [pow_zero,mul_one] at hz
  rw [one_mul] at hg
  have hd := delta_pos n
  have hz' : (0:ℝ)<Z n := by linarith
  have he := sieve (m:=10^L) (z:=Z n) (M:=(Z n)^(depth n+1)) (E:=(10:ℝ)^L/(Z n:ℝ)^15)
    (fun x => P (s (a*x)) (s (b*x))) (fun x => u*x+c) (Z_pos n) (by positivity)
    (fun D hD hD' hM => hres L D u c hl hD hD' hM (Nat.Coprime.of_dvd_left hu (hD'.pow_left _)) P)
    (primes (Z n)) (Subset.refl _) p (depth n) hp hc
    (by rw [pow_succ']; exact Nat.mul_le_mul_right _ hm)
  have hi : (2:ℝ)^(depth n) = (Z n:ℝ)^10 := by
    unfold depth Z
    push_cast
    rw [←pow_mul,Nat.mul_comm]
  refine he.trans ?_
  push_cast
  rw [hi]
  refine (sieve_error hz (by positivity) (boost_le (Subset.refl _))).trans ?_
  have h1 : (Z n:ℝ) ≤ (Z n:ℝ)^6 := by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Z n) (by decide : 1 ≤ 6)
  have h2 := hg.trans (mul_le_mul_of_nonneg_left h1 hd.le)
  field_simp
  linarith only [h2]

end

/-! ## Counting the middle digit sum -/

section

lemma square_digits (x : ℝ) :
    ∑ d ∈ range 10, (x + 2*d-9)^2 = 10*x^2+330 := by
  norm_num [sum_range_succ]
  ring

lemma variance (l : ℕ) :
    ∑ x ∈ range (10^l), (2*(s x:ℝ)-9*l)^2 = 33*l*(10:ℝ)^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ' 10 l,sum_radix _ _ (by decide : (0:ℕ)<10),sum_comm]
    have hh (x : ℕ) :
        ∑ d ∈ range 10, (2*(s (10*x+d):ℝ)-9*(↑(l+1:ℕ):ℝ))^2 =
          10*(2*(s x:ℝ)-9*l)^2+330 := by
      rw [←square_digits]
      apply sum_congr rfl
      intro d hd
      rw [s_step _ _ (mem_range.mp hd)]
      push_cast
      ring
    simp only [hh,sum_add_distrib,←mul_sum,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

def window (l R : ℕ) := Icc (9*l/2-R) (9*l/2+R)

lemma window_card (l R : ℕ) : (window l R).card ≤ 2*R+1 := by
  rw [window,Nat.card_Icc]
  omega

lemma window_mass (l R : ℕ) (hp : 0<R) (hR : 66*l ≤ R^2) :
    (10:ℝ)^l/2 ≤ mass (10^l) (fun x => s x ∈ window l R) := by
  have hh (x : ℕ) :
      (R:ℝ)^2 ≤ (2*(s x:ℝ)-9*l)^2 + tick (s x ∈ window l R)*(R:ℝ)^2 := by
    by_cases hx : s x ∈ window l R
    · rw [tick_yes hx,one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    rw [tick_no hx,zero_mul,add_zero]
    rw [window,mem_Icc] at hx
    rcases show 2*s x+R ≤ 9*l ∨ 9*l+R ≤ 2*s x by omega with h|h
    · have h1 : 2*(s x:ℝ)+R ≤ 9*l := by exact_mod_cast h
      nlinarith
    · have h1 : 9*(l:ℝ)+R ≤ 2*s x := by exact_mod_cast h
      nlinarith
  have he := sum_le_sum (s:=range (10^l)) fun x _ => hh x
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,variance,←sum_mul] at he
  push_cast at he
  have h2 : 66*(l:ℝ) ≤ (R:ℝ)^2 := by exact_mod_cast hR
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (R:ℝ)^2)).mp
  unfold mass
  linarith only [he,mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ 10^l)]

lemma paired_mass (l : ℕ) (J : Finset ℕ) :
    ∑ j ∈ J, mass (10^l) (fun x => s x=j)^2 ≤
      mass (10^(2*l)) (fun x => s x=9*l) := by
  have hsq (j : ℕ) : mass (10^l) (fun x => s x=j)^2 =
      ∑ y ∈ range (10^l), tick (s y=j) * mass (10^l) (fun x => s x=j) := by
    rw [←sum_mul,sq]; rfl
  simp_rw [hsq]
  rw [sum_comm,two_mul,pow_add,mass,sum_radix _ _ (by positivity : 0<10^l),←sum_range_reflect
    (fun v => ∑ x ∈ range (10^l), tick (s (10^l*x+v)=9*l))]
  apply sum_le_sum
  intro y hy
  have h1 : 10^l-1-y < 10^l := by have := mem_range.mp hy; omega
  have h2 := s_compl (k:=l) (x:=y) (y:=10^l-1-y) (by have := mem_range.mp hy; omega)
  have h3 (x : ℕ) : s (10^l*x+(10^l-1-y))=9*l ↔ s x=s y := by
    rw [s_split _ _ h1]; omega
  simp only [h3]
  classical
  simp only [tick,ite_mul,one_mul,zero_mul,sum_ite_eq]
  split
  · rfl
  · exact mass_pos (10^l) (fun x => s x=s y)

end

section

/-- Pair complementary halves, using Cauchy-Schwarz only over a window
of order the square root of the length. -/
lemma central_mass (l R : ℕ) (hp : 0<R) (hR : 66*l ≤ R^2) :
    (10:ℝ)^(2*l) ≤ 4*(2*(R:ℝ)+1)*mass (10^(2*l)) (fun x => s x=9*l) := by
  let A (j : ℕ) := mass (10^l) (fun x => s x=j)
  let J := window l R
  have he : mass (10^l) (fun x => s x ∈ J) = ∑ j ∈ J, A j := by
    classical
    unfold A mass
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hh (j : ℕ) : tick (s i=j) = if s i=j then 1 else 0 := by
      by_cases h : s i=j <;> simp [tick,h]
    simp only [hh]
    rw [sum_ite_eq J (s i) (fun _ => (1:ℝ))]
    by_cases h : s i ∈ J <;> simp [tick,h]
  have h1 := window_mass l R hp hR
  rw [he] at h1
  have h2 : ((10:ℝ)^l/2)^2 ≤ (2*(R:ℝ)+1)*mass (10^(2*l)) (fun x => s x=9*l) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    exact mul_le_mul (by exact_mod_cast window_card l R) (paired_mass l J)
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  rw [show (10:ℝ)^(2*l)=((10:ℝ)^l)^2 by rw [mul_comm 2 l,pow_mul]]
  rw [div_pow] at h2
  linarith only [h2]

lemma ev_central :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, l ≤ (2*n)^60 →
      2*(10:ℝ)^(2*l+2)/(n:ℝ)^31 ≤ mass (10^(2*l)) (fun x => s x=9*l) := by
  filter_upwards [ev_power (800*(20*2^30+1)) 30 31 (by decide),
    eventually_ge_atTop 1] with n hn hp l hl
  let R := 10*(2*n)^30
  have hR : 66*l ≤ R^2 := by
    unfold R
    rw [mul_pow 10,←pow_mul]
    norm_num
    omega
  have hz : 0<R := by unfold R; positivity
  have h1 : 800*(2*R+1) ≤ n^31 := by
    unfold R
    rw [mul_pow]
    have : 1 ≤ n^30 := Nat.one_le_pow _ _ hp
    linarith only [this,hn]
  have h2 : 800*(2*(R:ℝ)+1) ≤ (n:ℝ)^31 := by exact_mod_cast h1
  rw [div_le_iff₀ (by positivity),pow_add]
  have hc := central_mass l R hz hR
  linarith only [hc,mul_le_mul_of_nonneg_right h2 (mass_pos (10^(2*l)) (fun x => s x=9*l))]

end

/-! ## The candidate set and the two main estimates -/

section

/-- Parameters for a block of candidate integers. -/
structure Spec (n p : ℕ) : Prop where
  prime : p.Prime
  min : n^60 ≤ p
  max : p ≤ (2*n)^60
  size : 30 < p
  small : p ≤ Z n

variable {n p : ℕ}

lemma Spec.cop (h : Spec n p) : Nat.Coprime 30 p :=
  (h.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h.size)).symm

lemma Spec.ndvd (h : Spec n p) : ¬ 3 ∣ p :=
  Nat.prime_three.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left (by decide : 3 ∣ 30) h.cop)

def width (p : ℕ) := 2*(p/9)+2
def suffix (p : ℕ) := 10*(p%9-1)+1
def scale (n p : ℕ) : ℝ := δ n * (10:ℝ)^(width p)/p

lemma scale_pos (h : Spec n p) : 0 < scale n p := by
  have := h.prime.pos
  have := delta_pos n
  unfold scale
  positivity

lemma suffix_lt (p : ℕ) : suffix p < 100 := by unfold suffix; omega

lemma suffix_sum (h : Spec n p) : s (suffix p) = p%9 := by
  have h3 := h.ndvd
  rw [suffix,s_step _ _ (by decide),s_one (by omega : p%9-1<10)]
  omega

def good (n p m : ℕ) := 0 < m ∧ Nat.Coprime 30 m ∧ s m=p ∧ avoid p m (primes (Z n))

lemma cop_suffix {m u : ℕ} (h : Spec n p) (he : m = 100*u+suffix p) (hs : s m=p) :
    Nat.Coprime 30 m := by
  have ht : m ≡ p [MOD 3] := hs ▸ Nat.modEq_digits_sum 3 10 (by decide) m
  have h3 := h.ndvd
  have h3' : Nat.Coprime 3 m := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    unfold Nat.ModEq at ht
    omega
  have h10 : Nat.Coprime 10 m := by
    rw [he,suffix, show 100*u+(10*(p%9-1)+1) = 1+(10*u+(p%9-1))*10 by ring]
    exact (Nat.coprime_add_mul_right_right ..).mpr (Nat.coprime_one_right _)
  exact h3'.mul_left h10

lemma mass_inj {m r : ℕ} {P Q : ℕ → Prop} (f : ℕ → ℕ)
    (h : ∀ i < m, P i → f i < r ∧ Q (f i))
    (hi : ∀ i < m, P i → ∀ j < m, P j → f i=f j → i=j) :
    mass m P ≤ mass r Q := by
  classical
  rw [mass_card,mass_card]
  norm_cast
  apply card_le_card_of_injOn f
  · intro i hi
    simp only [mem_coe,mem_filter,mem_range] at hi ⊢
    exact h i hi.1 hi.2
  · intro i hi' j hj
    simp only [mem_coe,mem_filter,mem_range] at hi' hj
    exact hi i hi'.1 hi'.2 j hj.1 hj.2

lemma good_of_suffix (h : Spec n p) :
    sift (10^(2*(p/9))) (fun u => s u=9*(p/9)) (fun u => 100*u+suffix p)
      p (primes (Z n)) ≤ mass (10^width p) (good n p) := by
  apply mass_inj (fun u => 100*u+suffix p)
  · intro u hu hv
    obtain ⟨hu',hd⟩ := hv
    have he : s (100*u+suffix p) = p := by
      rw [show 100 = 10^2 by decide, s_split 2 u (show suffix p < 10^2 from suffix_lt _),hu',suffix_sum h]
      omega
    refine ⟨?_,by unfold suffix; omega,cop_suffix h rfl he,he,hd⟩
    rw [width,pow_add]
    norm_num
    have := suffix_lt p
    omega
  · intro i _ _ j _ _
    omega

end

section

lemma ev_lower :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      scale n p / (n:ℝ)^31 ≤ mass (10^width p) (good n p) := by
  filter_upwards [ev_central, ev_sift (a:=1) (b:=1) one_pos one_pos,
    eventually_ge_atTop 1] with n hc hs hn p h
  have hp := h.prime.pos
  have ht : n^60 ≤ 10*(2*(p/9)) := by have := h.min; have := h.size; omega
  have h1 := hs (2*(p/9)) p 100 (suffix p) ht hp h.cop h.small
    (by decide) (fun x _ => x=9*(p/9))
  simp only [one_mul] at h1
  have hd := delta_pos n
  have hpn : (1:ℝ)≤n := by exact_mod_cast hn
  have h2 : δ n*(10:ℝ)^(2*(p/9))/(n:ℝ)^57 ≤ δ n*10^width p/(n:ℝ)^31 := by
    unfold width
    gcongr <;> norm_num
  have h3 := mul_le_mul_of_nonneg_left (hc (p/9) ((Nat.div_le_self ..).trans h.max)) hd.le
  refine le_trans ?_ (good_of_suffix h)
  rw [scale, div_right_comm,div_le_iff₀ (by positivity : (0:ℝ)<p)]
  unfold width at *
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h3,(abs_le.mp h1).1,h2]

def tied (n p a b y : ℕ) :=
  (s (a*y)=p ∧ s (b*y)=p) ∧ avoid p y (primes (Z n))

lemma ev_tied {a b : ℕ} (hb : 0<b) (hba : b<a) (ha : a.Coprime 10) :
    ∀ᶠ n : ℕ in atTop, ∀ p L : ℕ, Spec n p → n^60 ≤ 10*L →
      mass (10^L) (tied n p a b) ≤ 2*δ n*(10:ℝ)^L/p/(n:ℝ)^57 := by
  filter_upwards [ev_two hb hba ha, ev_sift (hb.trans hba) hb]
    with n ht hs p L h hl
  have hp := h.prime.pos
  have h1 := hs L p 1 0 hl hp h.cop h.small (one_dvd _) (fun x y => x=p ∧ y=p)
  simp only [one_mul,add_zero,sift] at h1
  have h2 := mul_le_mul_of_nonneg_left (ht L p hl) (delta_pos n).le
  rw [div_right_comm,le_div_iff₀ (by positivity : (0:ℝ)<p)]
  unfold tied
  simp only [div_eq_mul_inv] at h1 h2 ⊢
  linarith only [(abs_le.mp h1).2,h2]

end

/-! ## Counting complementary factors -/

section

def rough (z r : ℕ) := 0<r ∧ ∀ i, 0 < i → i ≤ z → Nat.Coprime i r

variable {z r d i n p h : ℕ}

lemma rough.cop (hr : rough z r) (hi : 0 < i) (hu : i≤z) : i.Coprime r := hr.2 i hi hu

lemma rough.of_dvd (hr : rough z r) (hd : d ∣ r) : rough z d :=
  ⟨Nat.pos_of_dvd_of_pos hd hr.1,fun _ hi hu => Nat.Coprime.of_dvd_right hd (hr.cop hi hu)⟩

lemma rough.large (hr : rough z r) (hu : 1<r) : z<r := by
  by_contra! h
  have h1 := hr.cop hr.1 h
  simp [Nat.coprime_self] at h1
  omega

lemma rough.of_good (hg : good n p (p*r)) : rough (Z n) r := by
  obtain ⟨hm,hc,_,_,ha⟩ := hg
  refine ⟨Nat.pos_of_mul_pos_left hm,fun i hi hu => Nat.coprime_of_dvd ?_⟩
  intro q hp hq hd
  have h1 : q ≤ Z n := (Nat.le_of_dvd hi hq).trans hu
  have h2 := Nat.Coprime.of_dvd_right (dvd_mul_of_dvd_right hd p) hc
  exact ha q (mem_primes.mpr ⟨h1,hp,h2⟩) (Nat.mul_dvd_mul_left p hd)

lemma rough.avoid (hr : rough z r) (hp : 0<p) : avoid p (p*r) (primes z) := by
  refine ⟨dvd_mul_right ..,?_⟩
  intro q hq hd
  obtain ⟨hu,hpr,_⟩ := mem_primes.mp hq
  exact hpr.coprime_iff_not_dvd.mp (hr.cop hpr.pos hu) (Nat.dvd_of_mul_dvd_mul_left hp hd)

open scoped Classical

def nearSet (n : ℕ) := (Icc 1 (10^(n^38))).filter (rough (Z n))

lemma mem_nearSet : h ∈ nearSet n ↔ h ≤ 10^(n^38) ∧ rough (Z n) h := by
  simp only [nearSet,mem_filter,mem_Icc]
  exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.1,a.1⟩,a.2⟩⟩

/-- Pair a number free of small prime factors with any small integer.
The product determines both factors. -/
lemma rough_injective {S : Finset ℕ} (hS : ∀ r ∈ S, rough z r) :
    Set.InjOn (fun t : ℕ × ℕ => t.1*t.2) ↑(S ×ˢ Icc 1 z) := by
  rintro ⟨r,i⟩ hx ⟨d,j⟩ hy he
  simp only [mem_coe,mem_product,mem_Icc] at hx hy
  change r*i=d*j at he
  have hr := hS r hx.1
  have hd := hS d hy.1
  have hi : i ∣ j := (hd.cop hx.2.1 hx.2.2).dvd_of_dvd_mul_left (he ▸ dvd_mul_left ..)
  have hj : j ∣ i := (hr.cop hy.2.1 hy.2.2).dvd_of_dvd_mul_left (he.symm ▸ dvd_mul_left ..)
  have hj' := Nat.dvd_antisymm hi hj
  subst j
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hx.2.1 he) rfl

end

section

def H (S : Finset ℕ) : ℝ := ∑ x ∈ S, (x:ℝ)⁻¹

lemma H_nonneg (S : Finset ℕ) : 0 ≤ H S := sum_nonneg fun _ _ => by positivity

lemma H_mono {S T : Finset ℕ} (h : S ⊆ T) : H S ≤ H T :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma H_Icc (u : ℕ) : H (Icc 1 u) = (harmonic u : ℝ) := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

lemma H_ten (L : ℕ) : H (Icc 1 (10^L)) ≤ 1+9*(L:ℝ) := by
  rw [H_Icc]
  refine (harmonic_le_one_add_log _).trans ?_
  push_cast
  rw [Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)
  nlinarith [Nat.cast_nonneg (α:=ℝ) L]

lemma H_Z (n : ℕ) : (n:ℝ)^13/2 ≤ H (Icc 1 (Z n)) := by
  rw [H_Icc]
  refine le_trans ?_ (log_add_one_le_harmonic _)
  have h : Real.log (Z n:ℝ) ≤ Real.log ((Z n + 1:ℕ):ℝ) := by
    apply Real.log_le_log (by exact_mod_cast Z_pos n)
    exact_mod_cast Nat.le_succ _
  refine le_trans ?_ h
  unfold Z
  push_cast
  rw [Real.log_pow]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (pow_nonneg (Nat.cast_nonneg n) 13)]

lemma H_rough {z u : ℕ} {S : Finset ℕ} (hs : ∀ r ∈ S, rough z r)
    (hu : ∀ r ∈ S, r ≤ u) :
    H S * H (Icc 1 z) ≤ H (Icc 1 (u*z)) := by
  let f (t : ℕ × ℕ) := t.1*t.2
  have hsub : (S ×ˢ Icc 1 z).image f ⊆ Icc 1 (u*z) := by
    intro x hx
    obtain ⟨⟨r,i⟩,hi,rfl⟩ := mem_image.mp hx
    simp only [mem_product,mem_Icc] at hi
    exact mem_Icc.mpr ⟨Nat.mul_pos (hs _ hi.1).1 hi.2.1, Nat.mul_le_mul (hu _ hi.1) hi.2.2⟩
  refine le_trans (le_of_eq ?_) (H_mono hsub)
  unfold H
  rw [sum_image (rough_injective hs),sum_product,sum_mul]
  simp only [Nat.cast_mul,mul_inv,mul_sum]

lemma H_near {n : ℕ} (hn : 1 ≤ n) : H (nearSet n) ≤ 40*(n:ℝ)^25 := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 := H_rough (S:=nearSet n)
    (fun _ h => (mem_nearSet.mp h).2) (fun _ h => (mem_nearSet.mp h).1)
  have h2 : 10^(n^38)*Z n ≤ 10^(2*n^38) := by
    rw [two_mul,pow_add]
    unfold Z
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by decide : 2≤10) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hn (by decide))))
  have h3 := h1.trans ((H_mono (Icc_subset_Icc_right h2)).trans (H_ten _))
  push_cast at h3
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n:ℝ)^13/2)).mp
  refine (mul_le_mul_of_nonneg_left (H_Z n) (H_nonneg _)).trans (h3.trans ?_)
  linarith only [one_le_pow₀ hp (n:=38)]

end

section

lemma mass_cover {ι : Type*} {m : ℕ} {A : ℕ → Prop} (S : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ x < m, A x → ∃ j ∈ S, P j x) :
    mass m A ≤ ∑ j ∈ S, mass m (P j) := by
  unfold mass
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  by_cases ha : A x
  · obtain ⟨j,hj,hjx⟩ := h x (mem_range.mp hx) ha
    rw [tick_yes ha,←tick_yes hjx]
    exact single_le_sum (f:=fun k => tick (P k x)) (fun _ _ => tick_pos _) hj
  · rw [tick_no ha]; exact sum_nonneg fun _ _ => tick_pos _

lemma mass_union {m : ℕ} (A B : ℕ → Prop) :
    mass m (fun x => A x ∨ B x) ≤ mass m A + mass m B := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases ha : A x <;> by_cases hb : B x <;> simp [tick,ha,hb]

def multiples (h : ℕ) (P : ℕ → Prop) (m : ℕ) := ∃ y, m=h*y ∧ P y
def via (S : Finset ℕ) (P : ℕ → Prop) (m : ℕ) := ∃ h ∈ S, multiples h P m

lemma mass_multiples {m h r : ℕ} (hp : 0<h) (hu : m ≤ h*r) (P : ℕ → Prop) :
    mass m (multiples h P) ≤ mass r P := by
  apply mass_inj (fun x => x/h)
  · rintro _ hx ⟨y,rfl,hy⟩
    rw [Nat.mul_div_cancel_left _ hp]
    exact ⟨lt_of_mul_lt_mul_left' (hx.trans_le hu),hy⟩
  · rintro _ _ ⟨y,rfl,_⟩ _ _ ⟨z,rfl,_⟩
    simp [Nat.mul_div_cancel_left _ hp,hp.ne']

def leftover (L h : ℕ) := L - Nat.log 10 h

lemma leftover_bounds {L h : ℕ} (hp : 0<h) (hu : h ≤ 10^L) :
    10^L ≤ h*10^leftover L h ∧ h*10^leftover L h ≤ 10*10^L := by
  have h1 := Nat.log_mono_right (b:=10) hu
  rw [Nat.log_pow (by decide)] at h1
  have he : Nat.log 10 h + leftover L h = L := Nat.add_sub_of_le h1
  have h2 := Nat.mul_le_mul_right (10^leftover L h) (Nat.pow_log_le_self 10 hp.ne')
  rw [←pow_add,he] at h2
  have h3 := Nat.mul_le_mul_right (10^leftover L h)
    (Nat.lt_pow_succ_log_self (by decide : 1<10) h).le
  rw [pow_succ',mul_assoc,←pow_add,he] at h3
  exact ⟨h2,h3⟩

lemma via_bound {S : Finset ℕ} {L : ℕ} {P : ℕ → Prop} {t : ℝ}
    (hs : S ⊆ Icc 1 (10^L)) (ht : 0 ≤ t)
    (hb : ∀ h ∈ S, mass (10^leftover L h) P ≤ t*(10:ℝ)^leftover L h) :
    mass (10^L) (via S P) ≤ t*(10*10^L)*H S := by
  refine (mass_cover S (fun h => multiples h P) (fun _ _ h => h)).trans ?_
  rw [H,mul_sum]
  apply sum_le_sum
  intro h hh
  obtain ⟨hp,hu⟩ := mem_Icc.mp (hs hh)
  obtain ⟨h1,h2⟩ := leftover_bounds hp hu
  refine (mass_multiples hp h1 P).trans ((hb h hh).trans ?_)
  rw [←div_eq_mul_inv,div_eq_mul_one_div,mul_assoc t (10*10^L:ℝ),←div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ ht
  rw [le_div_iff₀ (by positivity : (0:ℝ)<h),mul_comm]
  exact_mod_cast h2

end

section

/-- Contribution from simultaneous digit sums when the complementary
factor h is at most ten to the power n^38. -/
lemma ev_near {a b : ℕ} (hb : 0<b) (hba : b<a) (ha : a.Coprime 10) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      mass (10^width p) (via (nearSet n) (tied n p a b)) ≤
        800*scale n p/(n:ℝ)^32 := by
  filter_upwards [ev_tied hb hba ha, ev_power 20 38 60 (by decide),
    eventually_ge_atTop 1] with n ht hu hn p h
  have hp := h.prime.pos
  have hd := delta_pos n
  have hl : n^60+10*n^38 ≤ 10*width p := by
    unfold width
    have := h.min
    omega
  have hs : nearSet n ⊆ Icc 1 (10^width p) := by
    intro r hr
    obtain ⟨hm,hq⟩ := mem_nearSet.mp hr
    exact mem_Icc.mpr ⟨hq.1,hm.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
  refine (via_bound (t:=2*δ n/p/(n:ℝ)^57) hs (by positivity) ?_).trans ?_
  · intro r hr
    have hl' := Nat.log_mono_right (b:=10) (mem_nearSet.mp hr).1
    rw [Nat.log_pow (by decide)] at hl'
    exact (ht p _ h (show n^60 ≤ 10*leftover (width p) r by
      unfold leftover; omega)).trans_eq (by ring)
  · refine (mul_le_mul_of_nonneg_left (H_near hn) (by positivity :
      0 ≤ 2*δ n/p/(n:ℝ)^57*(10*10^width p))).trans_eq ?_
    unfold scale
    field_simp
    ring

end

/-! ## Upper and lower tails of the digit sum -/

section

/-- Exponential moments of the decimal digit sum are exact powers. -/
lemma digit_moment (q : ℝ) (L : ℕ) :
    ∑ x ∈ range (10^L), q^(s x) = (∑ d ∈ range 10, q^d)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ' 10 L,sum_radix _ _ (by decide : (0:ℕ)<10),pow_succ',sum_mul]
    apply sum_congr rfl
    intro d hd
    rw [←ih,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [s_step _ _ (mem_range.mp hd),pow_add,mul_comm]

lemma markov {q : ℝ} (hq : 0 ≤ q) (k L : ℕ) (P : ℕ → Prop)
    (h : ∀ x, P x → q^k ≤ q^(s x)) :
    mass (10^L) P * q^k ≤ (∑ d ∈ range 10, q^d)^L := by
  rw [mass,sum_mul,←digit_moment]
  apply sum_le_sum
  intro x _
  by_cases hx : P x
  · rw [tick_yes hx,one_mul]; exact h x hx
  · rw [tick_no hx,zero_mul]; positivity

lemma moment_sparse {q : ℝ} (hq : 0<q) (hu : q≤1) (K L : ℕ) :
    mass (10^L) (fun x => s x ≤ K) ≤ Real.exp (9*q*L)/q^K := by
  rw [le_div_iff₀ (by positivity)]
  refine (markov hq.le _ _ _ (fun _ h => pow_le_pow_of_le_one hq.le hu h)).trans ?_
  rw [mul_comm _ (L:ℝ),Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
  rw [show 10 = 9+1 by decide,sum_range_succ',pow_zero]
  refine le_trans ?_ (Real.add_one_le_exp _)
  apply add_le_add_left
  simpa using sum_le_card_nsmul (range 9) (fun d => q^(d+1)) q
    (fun d _ => by simpa using pow_le_pow_of_le_one hq.le hu (show 1 ≤ d+1 by omega))

lemma pow_small {r : ℝ} (hp : 0≤r) (hu : r≤1) (k : ℕ) :
    (1+r)^k ≤ 1+k*r+3^k*r^2 := by
  induction k with
  | zero => simp [sq_nonneg]
  | succ k ih =>
    have hk : (k:ℝ) ≤ 3^k := by
      have h := one_add_mul_le_pow (a:=(2:ℝ)) (by norm_num) k
      norm_num at h
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    rw [pow_succ,pow_succ]
    push_cast
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0≤1+r)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg r),
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3^k*r^2)]

lemma digit_tilt {r : ℝ} (hp : 0≤r) (hu : r≤1) :
    ∑ d ∈ range 10, ((1+r)^2)^d ≤ 10*(1+r)^9*Real.exp (3^18*r^2) := by
  have h0 : ∑ d ∈ range 10, ((1+r)^2)^d ≤
      ∑ d ∈ range 10, (1+2*(d:ℝ)*r+3^18*r^2) := by
    refine sum_le_sum fun d hd => ?_
    rw [←pow_mul]
    have hh := pow_small hp hu (2*d)
    push_cast at hh
    refine hh.trans ?_
    have := mem_range.mp hd
    gcongr <;> norm_num
    omega
  refine h0.trans ?_
  have h1 : 1+9*r ≤ (1+r)^9 := by
    simpa using one_add_mul_le_pow (a:=r) (by linarith) 9
  have h2 : (1:ℝ) ≤ (1+r)^9 := one_le_pow₀ (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  norm_num [sum_range_succ]
  linarith only [h1,mul_le_mul_of_nonneg_right h2 (sq_nonneg r)]

lemma exp_small {r : ℝ} (hp : 0 ≤ r) (hu : r ≤ 1) : Real.exp (r/2) ≤ 1+r := by
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end

section

lemma moment_tail {p L k : ℕ} {r z : ℝ} (hp : 0≤r) (hu : r≤1) (hz : 0<z)
    (hgap : 9*L+k ≤ 2*p)
    (he : Real.log z + L*(3^18*r^2) ≤ k*(r/2)) :
    mass (10^L) (fun x => s x=p) ≤ (10:ℝ)^L/z := by
  have hh := markov (q:=(1+r)^2) (by positivity) p L (fun x => s x=p)
    (fun x hx => le_of_eq (by rw [hx]))
  let A := mass (10^L) (fun x => s x=p)
  have ha : 0 ≤ A := mass_pos ..
  have h1 : A * ((1+r)^9)^L * (1+r)^k ≤
      (10:ℝ)^L*((1+r)^9)^L*(Real.exp (3^18*r^2))^L := by
    rw [←mul_pow (10:ℝ),←mul_pow (10*(1+r)^9),mul_assoc A,←pow_mul,←pow_add]
    refine le_trans ?_ (hh.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
      (digit_tilt hp hu) L))
    rw [←pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hgap) ha
  have h2 : z*(Real.exp (3^18*r^2))^L ≤ (1+r)^k := by
    have h2' := Real.exp_le_exp.mpr he
    rw [Real.exp_add, Real.exp_log hz,Real.exp_nat_mul,Real.exp_nat_mul] at h2'
    exact h2'.trans (pow_le_pow_left₀ (Real.exp_pos _).le (exp_small hp hu) _)
  rw [le_div_iff₀ hz]
  apply (mul_le_mul_iff_left₀ (by positivity :
    0 < ((1+r)^9)^L*(Real.exp (3^18*r^2))^L)).mp
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ A*((1+r)^9)^L)
  change A*z*_ ≤ _
  linarith only [h1,h3]

lemma ev_tail :
    ∀ᶠ n : ℕ in atTop, ∀ p L : ℕ, L ≤ (2*n)^60 → 9*L+n^38 ≤ 2*p →
      mass (10^L) (fun x => s x=p) ≤ (10:ℝ)^L/(Z n:ℝ) := by
  filter_upwards [ev_pow (4*3^18*2^60) 0 2 (by decide),ev_pow (4*Real.log 2) 13 14
    (by decide),ev_ge 1] with n h1 h2 hn p L hL hg
  have hp : 0 < (n:ℝ) := by linarith
  have hr : 1/(n:ℝ)^24 ≤ 1 := by simp [one_div,inv_le_one_of_one_le₀ (one_le_pow₀ hn)]
  apply moment_tail (by positivity) hr (by exact_mod_cast Z_pos n) hg
  have hl : (L:ℝ) ≤ (2*(n:ℝ))^60 := by exact_mod_cast hL
  have ha : (L:ℝ)*(3^18*(1/(n:ℝ)^24)^2) ≤ (n:ℝ)^14/4 := by
    refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
    field_simp
    linarith only [h1]
  have hb : Real.log (Z n:ℝ) ≤ (n:ℝ)^14/4 := by
    unfold Z
    push_cast
    rw [Real.log_pow]
    push_cast
    linarith only [h2]
  push_cast
  refine (add_le_add hb ha).trans_eq ?_
  field_simp
  ring

end

section

lemma ev_width (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p → width p + e ≤ (2*n)^60 := by
  filter_upwards [ev_power (2*e+4) 0 60 (by decide)] with n hn p h
  simp only [pow_zero,mul_one] at hn
  have := h.min
  have := h.max
  unfold width
  omega

lemma ev_scale {C : ℝ} (hC : 0 ≤ C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      C*(n:ℝ)^k * (10:ℝ)^width p / Z n ≤ scale n p / (n:ℝ)^32 := by
  filter_upwards [ev_gap (C*2^60) (k+60+32),eventually_ge_atTop 1] with n hg hn p h
  have hp := h.prime.pos
  have hz := Z_pos n
  have h1 : (p:ℝ) ≤ (2*(n:ℝ))^60 := by exact_mod_cast h.max
  have h2 : C*(n:ℝ)^k * p * (n:ℝ)^32 ≤ δ n * Z n := by
    refine le_trans ?_ hg
    rw [pow_add,pow_add]
    have hh := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C*(n:ℝ)^k * (n:ℝ)^32)
    linarith only [hh]
  unfold scale
  field_simp
  linarith only [h2]

lemma mass_scale {a L e : ℕ} (pa : 0<a) (ha : a<10^e) (P : ℕ → Prop) :
    mass (10^L) (fun y => P (a*y)) ≤ mass (10^(L+e)) P := by
  apply mass_inj (fun y => a*y)
  · intro y hy h
    rw [add_comm,pow_add]
    exact ⟨(Nat.mul_lt_mul_of_pos_left hy pa).trans_le (Nat.mul_le_mul_right _ ha.le),h⟩
  · intro i _ _ j _ _ h
    exact Nat.eq_of_mul_eq_mul_left pa h

lemma mass_dvd {z d M : ℕ} (hz : 0<z) (hd : z≤d) (hM : d<M) :
    mass M (fun m => d ∣ m) ≤ 2*(M:ℝ)/z := by
  have hp := hz.trans_le hd
  have hh : M ≤ d*(M/z+1) := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ hd)
    have := Nat.div_add_mod M z
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mod_lt M hz
    omega
  have h := mass_multiples hp hh (fun _ => True)
  have h1 : mass M (fun m => d ∣ m) ≤ mass M (multiples d (fun _ => True)) := by
    apply mass_mono
    rintro x _ ⟨r,hr⟩
    exact ⟨r,hr,trivial⟩
  refine h1.trans (h.trans ((mass_le ..).trans ?_))
  rw [le_div_iff₀ (by positivity)]
  norm_cast
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self M z
  omega

/-- Rare large factors with a prescribed property, counted with all their multiples. -/
def largeFactor (z : ℕ) (P : ℕ → Prop) (m : ℕ) :=
  0 < m ∧ ∃ d, d ∣ m ∧ z<d ∧ P d

lemma large_bound (M : ℕ) {z : ℕ} (hz : 0<z) (P : ℕ → Prop) :
    mass M (largeFactor z P) ≤ mass M P * (2*(M:ℝ)/z) := by
  classical
  let S := (range M).filter (fun d => z<d ∧ P d)
  refine (mass_cover S (fun d m => d ∣ m) ?_).trans ?_
  · rintro m hm ⟨hp,d,hd,hz',hP⟩
    exact ⟨d,mem_filter.mpr ⟨mem_range.mpr ((Nat.le_of_dvd hp hd).trans_lt hm),hz',hP⟩,hd⟩
  · have hh := sum_le_card_nsmul S (fun d => mass M (fun m => d ∣ m)) (2*(M:ℝ)/z)
      (fun d hd => mass_dvd hz (mem_filter.mp hd).2.1.le (mem_range.mp (mem_filter.mp hd).1))
    rw [nsmul_eq_mul] at hh
    refine hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [mass_card]
    norm_cast
    apply card_le_card
    intro d hd
    obtain ⟨hx,_,hp⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨hx,hp⟩

end

section

def sparse (n K a : ℕ) := largeFactor (Z n) (fun y => s (a*y) ≤ K)

lemma ev_sparse {a : ℕ} (pa : 0<a) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      mass (10^width p) (sparse n K a) ≤ scale n p/(n:ℝ)^32 := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt a (by decide : (1:ℕ)<10)
  let C := Real.exp (9*2^60)
  have hC : 0 < C := Real.exp_pos _
  filter_upwards [ev_width e, ev_scale (C:=2*C) (by positivity) (60*K),ev_ge 1]
    with n hw hs hn p h
  have hp : 0<(n:ℝ) := by linarith
  have hz := Z_pos n
  let L := width p + e
  have hl : (L:ℝ) ≤ (2*(n:ℝ))^60 := by exact_mod_cast hw p h
  have hq : 1/(n:ℝ)^60 ≤ 1 := by simp [one_div,inv_le_one_of_one_le₀ (one_le_pow₀ hn)]
  have hh : Real.exp (9*(1/(n:ℝ)^60)*L) ≤ C := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 9*(1/(n:ℝ)^60))).trans_eq
      (by field_simp)
  have he' := moment_sparse (by positivity) hq K L
  have hm : mass (10^width p) (fun y => s (a*y)≤K) ≤ C*(n:ℝ)^(60*K) := by
    refine (mass_scale pa he (fun x => s x ≤ K)).trans (he'.trans ?_)
    rw [div_pow,one_pow,one_div (((n:ℝ)^60)^K),div_inv_eq_mul,pow_mul]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  refine (large_bound _ hz _).trans ?_
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ 2*((10^width p:ℕ):ℝ)/Z n)).trans ?_
  push_cast
  exact le_trans (le_of_eq (by ring)) (hs p h)

def farSet (n p : ℕ) := Ioc (10^(n^38)) (10^width p)
def far (n p a : ℕ) := via (farSet n p) (fun y => s (a*y)=p)

lemma ev_far {a : ℕ} (pa : 0<a) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      mass (10^width p) (far n p a) ≤ scale n p/(n:ℝ)^32 := by
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt a (by decide : (1:ℕ)<10)
  filter_upwards [ev_width e,ev_power (18+9*e) 0 38 (by decide),ev_tail,
    ev_scale (C:=(10:ℝ)^e*10*10*2^60) (by positivity) 60,ev_ge 1]
    with n hw hg ht hs hn p h
  have hz := Z_pos n
  have hu := hw p h
  have hsub : farSet n p ⊆ Icc 1 (10^width p) := by
    intro r hr
    obtain ⟨hh,hh'⟩ := mem_Ioc.mp hr
    exact mem_Icc.mpr ⟨(Nat.zero_le _).trans_lt hh,hh'⟩
  have hH : H (farSet n p) ≤ 10*(2*(n:ℝ))^60 := by
    refine (H_mono hsub).trans ((H_ten _).trans ?_)
    have h1 : (width p:ℝ) ≤ (2*(n:ℝ))^60 := by exact_mod_cast (show width p ≤ (2*n)^60 by omega)
    have h2 : (1:ℝ) ≤ (2*(n:ℝ))^60 := one_le_pow₀ (by linarith)
    linarith
  refine (via_bound (P:=fun y => s (a*y)=p) (t:=(10:ℝ)^e/Z n) hsub (by positivity) ?_).trans ?_
  · intro r hr
    let L := leftover (width p) r
    have hr' := Nat.le_log_of_pow_le (by decide : 1<10) (mem_Ioc.mp hr).1.le
    have hr'' := Nat.log_mono_right (b:=10) (mem_Ioc.mp hr).2
    rw [Nat.log_pow (by decide)] at hr''
    have h1 : L + e ≤ (2*n)^60 := by unfold L leftover; omega
    have h2 : 9*(L+e)+n^38 ≤ 2*p := by
      simp only [pow_zero,mul_one] at hg
      unfold L leftover
      unfold width at *
      omega
    refine (mass_scale pa he (fun x => s x=p)).trans ((ht _ _ h1 h2).trans_eq ?_)
    unfold L
    rw [pow_add]
    ring
  · refine (mul_le_mul_of_nonneg_left hH (by positivity :
      0 ≤ (10:ℝ)^e/Z n*(10*10^width p))).trans ?_
    exact le_trans (le_of_eq (by ring)) (hs p h)

end

/-! ## Avoiding all exceptional sets at once -/

section

def bad (K n p a b m : ℕ) :=
  sparse n K a m ∨ far n p a m ∨ (b<a ∧ via (nearSet n) (tied n p a b) m)

def clean (K n p m : ℕ) :=
  good n p m ∧ ∀ a ∈ K.divisors, ∀ b ∈ K.divisors, ¬bad K n p a b m

lemma ev_bad {a b K : ℕ} (hc : K.Coprime 10) (ha : a ∈ K.divisors) (hb : b ∈ K.divisors) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      mass (10^width p) (bad K n p a b) ≤ 802*scale n p/(n:ℝ)^32 := by
  have pa := Nat.pos_of_mem_divisors ha
  have pb := Nat.pos_of_mem_divisors hb
  have ht : ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p →
      mass (10^width p) (fun m => b<a ∧ via (nearSet n) (tied n p a b) m) ≤
        800*scale n p/(n:ℝ)^32 := by
    by_cases h : b<a
    · simpa [h] using ev_near pb h (Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_divisors ha) hc)
    filter_upwards with n p hp
    have := scale_pos hp
    simp only [h,false_and,mass,tick,if_false,sum_const_zero]
    positivity
  filter_upwards [ev_sparse pa K, ev_far pa, ht] with n hs hf ht p h
  refine (mass_union (sparse n K a) _).trans ?_
  refine (add_le_add (hs p h)
    ((mass_union (far n p a) _).trans (add_le_add (hf p h) (ht p h)))).trans_eq ?_
  ring

/-- The exceptional cases do not exhaust the sifted set, even after
taking a union over all pairs of divisors of K. -/
lemma ev_clean {K : ℕ} (hc : K.Coprime 10) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Spec n p → ∃ m < 10^width p, clean K n p m := by
  let S := K.divisors ×ˢ K.divisors
  have he : ∀ᶠ n : ℕ in atTop, ∀ t ∈ S, ∀ p, Spec n p →
      mass (10^width p) (bad K n p t.1 t.2) ≤ 802*scale n p/(n:ℝ)^32 := by
    apply (eventually_all_finset S).mpr
    intro t ht
    exact ev_bad hc (mem_product.mp ht).1 (mem_product.mp ht).2
  filter_upwards [ev_lower,he,eventually_gt_atTop (S.card*802)] with n hl hb hn p h
  by_contra H
  have hcov : mass (10^width p) (good n p) ≤ ∑ t ∈ S, mass (10^width p) (bad K n p t.1 t.2) := by
    apply mass_cover S (fun t => bad K n p t.1 t.2)
    intro m hm hg
    by_contra! hnone
    exact H ⟨m,hm,hg,fun a ha b hb => hnone (a,b) (mem_product.mpr ⟨ha,hb⟩)⟩
  have h1 := (hl p h).trans (hcov.trans (sum_le_card_nsmul S _
    (802*scale n p/(n:ℝ)^32) (fun t ht => hb t ht p h)))
  rw [nsmul_eq_mul] at h1
  have h2 : (S.card:ℝ)*802 < (n:ℝ) := by exact_mod_cast hn
  have h3 : (0:ℝ)<n := lt_of_le_of_lt (by positivity) h2
  have h4 := scale_pos h
  have h5 : (S.card:ℝ)*(802*scale n p/(n:ℝ)^32) < scale n p/(n:ℝ)^31 := by
    field_simp
    exact h2
  exact h5.not_ge h1

end

/-! ## Arithmetic of the surviving candidate -/

section

open OMA.S_oeis_a333456
variable {K n p a b d m r : ℕ}

structure Ready (K n p : ℕ) : Prop extends Spec n p where
  room : 10*K+100 < p
  more : 3*p ≤ Z n
  primeDigits : ∀ a, 0<a → a ≤ K → K < s (a*p)

lemma Ready.coprime (h : Ready K n p) (hk : 0<K) (hg : good n p m) : K.Coprime m := by
  obtain ⟨r,rfl⟩ := hg.2.2.2.1
  have hh := h.room
  have hm := h.more
  exact (Nat.coprime_mul_iff_right.mpr
    ⟨(h.prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))).symm,
      (rough.of_good hg).cop hk (by omega)⟩)

lemma div_dichotomy (hp : p.Prime) (hr : rough (Z n) r) (hd : d ∣ p*r) (hu : 1<d) :
    d=p ∨ Z n<d := by
  obtain ⟨w,t,hw,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  have hrt := hr.of_dvd ht
  have hw' := Nat.pos_of_dvd_of_pos hw hp.pos
  rcases eq_or_lt_of_le (show 1≤t from hrt.1) with h|h
  · have := hp.eq_one_or_self_of_dvd w hw
    simp [←h] at hu ⊢
    omega
  exact Or.inr ((hrt.large h).trans_le (Nat.le_mul_of_pos_left _ hw'))

lemma small_divisor {w : ℕ} (hp : p.Prime) (hu : a<w) (hc : a.Coprime 10)
    (ha : 0<a) (hw : w ∣ a*p) (hlt : w<3*p) : w=p := by
  obtain ⟨v,t,hv,ht,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hw
  have hv1 := Nat.le_of_dvd ha hv
  have hv2 := Nat.pos_of_dvd_of_pos hv ha
  have ht' : t=p := (hp.eq_one_or_self_of_dvd t ht).resolve_left fun h => by
    rw [h,mul_one] at hu
    omega
  subst t
  have hv3 := (Nat.mul_lt_mul_right hp.pos).mp hlt
  have hv4 : v ≠ 2 := by
    intro h
    subst v
    exact (by decide : ¬Nat.Coprime 2 10) (Nat.Coprime.of_dvd_left hv hc)
  rw [show v=1 by omega,one_mul]

lemma classify (hr : Ready K n p) (hc : K.Coprime 10) (hm : m<10^width p)
    (hg : clean K n p m) (ha : a ∈ K.divisors) (hd : d ∣ m) (hu : 1<d)
    (hn : IsNiven (a*d)) : s (a*d)=p ∧ p ∣ d := by
  obtain ⟨r,rfl⟩ := hg.1.2.2.2.1
  have hp := hr.prime.pos
  have hv := rough.of_good hg.1
  have hh := hr.room
  have hmore := hr.more
  have ha' := Nat.dvd_of_mem_divisors ha
  have hk := Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2
  have haK := Nat.le_of_dvd hk ha'
  have pa := Nat.pos_of_mem_divisors ha
  have h1 : K<s (a*d) := by
    rcases div_dichotomy hr.prime hv hd hu with h|h
    · rw [h]
      exact hr.primeDigits a pa haK
    by_contra! h'
    exact hg.2 a ha a ha (Or.inl ⟨hg.1.1,d,hd,h,h'⟩)
  have h2 : s (a*d)<3*p := by
    have hlt : a*d < 10^(K+width p) := by
      rw [pow_add]
      have hlt1 : a < 10^K :=
        haK.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
      have hlt2 := (Nat.le_of_dvd hg.1.1 hd).trans_lt hm
      exact Nat.mul_lt_mul_of_lt_of_le hlt1 hlt2.le (by omega)
    have := s_le hlt
    unfold width at *
    omega
  have h3 : s (a*d) ∣ a*p := by
    apply (hv.cop (s_pos hn.1) (h2.le.trans hmore)).dvd_of_dvd_mul_right
    rw [mul_assoc]
    exact dvd_trans hn.2 (Nat.mul_dvd_mul_left a hd)
  have he := small_divisor hr.prime (haK.trans_lt h1) (Nat.Coprime.of_dvd_left ha' hc) pa h3 h2
  refine ⟨he,hr.prime.dvd_mul.mp (he ▸ (show s (a*d) ∣ a*d from hn.2)) |>.resolve_left ?_⟩
  exact Nat.not_dvd_of_pos_of_lt pa (by omega)

end

section

open OMA.S_oeis_a333456
variable {K n p a b d m : ℕ}

lemma no_tie (hr : Ready K n p) (hc : K.Coprime 10) (hm : m<10^width p)
    (hg : clean K n p m) (ha : a ∈ K.divisors) (hb : b ∈ K.divisors) (hba : b<a)
    (hd : d ∣ m) (hu : 1<d) (hna : IsNiven (a*d)) (hnb : IsNiven (b*d)) : False := by
  obtain ⟨ha',hdp⟩ := classify hr hc hm hg ha hd hu hna
  have hb' := (classify hr hc hm hg hb hd hu hnb).1
  have hbad := hg.2 a ha b hb
  obtain ⟨v,rfl⟩ := hdp
  obtain ⟨w,rfl⟩ := hd
  have hrw : rough (Z n) (v*w) := rough.of_good (by rw [←mul_assoc]; exact hg.1)
  apply hbad
  right
  rcases le_or_gt w (10^(n^38)) with hw|hw
  · right
    refine ⟨hba,w,mem_nearSet.mpr ⟨hw,hrw.of_dvd (dvd_mul_left ..)⟩,p*v,mul_comm ..,
      ⟨ha',hb'⟩,?_⟩
    exact (hrw.of_dvd (dvd_mul_right ..)).avoid hr.prime.pos
  · left
    have hw' := (Nat.le_of_dvd hg.1.1 (dvd_mul_left w (p*v))).trans hm.le
    exact ⟨w,mem_Ioc.mpr ⟨hw,hw'⟩,p*v,mul_comm ..,ha'⟩

def UniqueExtension (K m : ℕ) := 1 < m ∧ m.Coprime 10 ∧ K.Coprime m ∧ IsNiven m ∧
  ∀ d, d ∣ m → 1 < d → ∀ a ∈ K.divisors, ∀ b ∈ K.divisors,
    IsNiven (a*d) → IsNiven (b*d) → a=b

lemma unique_of_clean (hr : Ready K n p) (hk : 0<K) (hc : K.Coprime 10)
    (hm : m<10^width p) (hg : clean K n p m) : UniqueExtension K m := by
  obtain ⟨hp,ht,hs,hd,_⟩ := hg.1
  have hm1 := hr.prime.one_lt.trans_le (Nat.le_of_dvd hp hd)
  refine ⟨hm1, Nat.Coprime.of_dvd_right (by decide : 10 ∣ 30) ht.symm,
    hr.coprime hk hg.1, ⟨hp,show s m ∣ m by rw [hs]; exact hd⟩,?_⟩
  intro d hdm hu a ha b hb hna hnb
  rcases lt_trichotomy a b with h|h|h
  · exact (no_tie hr hc hm hg hb ha h hdm hu hnb hna).elim
  · exact h
  · exact (no_tie hr hc hm hg ha hb h hdm hu hna hnb).elim

end

/-! ## Choosing a prime and the associated scale -/

section

variable {K n p a : ℕ}

/-- A long suffix of nines on p keeps the digit sums of all small
multiples of p away from the sparse range. -/
lemma digits_prime (ha : 0<a) (hu : a≤K) (hd : 10^(2*K+2) ∣ p+1) : K < s (a*p) := by
  let k := 2*K+2
  have h1 : a < 10^K :=
    hu.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _))
  have h2 : a < 10^k := h1.trans_le (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  obtain ⟨t,ht⟩ := dvd_mul_of_dvd_right hd a
  change a*(p+1) = 10^k*t at ht
  have hp : 0<t := Nat.pos_of_mul_pos_left (ht ▸ (by positivity : 0<a*(p+1)))
  have he : a*p = 10^k*(t-1)+(10^k-a) := by
    rw [Nat.mul_sub,mul_one]
    have : 10^k ≤ 10^k*t := Nat.le_mul_of_pos_right _ hp
    rw [mul_add,mul_one] at ht
    omega
  rw [he,s_split k _ (show 10^k-a < 10^k by omega)]
  have hc := s_compl (k:=k) (x:=a-1) (y:=10^k-a) (by omega)
  have hs := s_le (show a-1 < 10^K by omega)
  unfold k at *
  omega

lemma choose_prime (K M : ℕ) :
    ∃ p > M, p.Prime ∧ ∀ a, 0<a → a ≤ K → K < s (a*p) := by
  let q := 10^(2*K+2)
  have hq : 0 < q := by unfold q; positivity
  have hc : Nat.Coprime (q-1) q :=
    (Nat.coprime_self_sub_left hq).mpr (Nat.coprime_one_left _)
  obtain ⟨p,hp,hp',hm⟩ := Nat.forall_exists_prime_gt_and_modEq M hq.ne' hc
  have hh : q ∣ p+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    have := hm.add_right 1
    rw [Nat.sub_add_cancel hq] at this
    exact this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  exact ⟨p,hp,hp',fun a ha hu => digits_prime ha hu hh⟩

lemma scale_parameter {M p : ℕ} (hM : 1≤M) (hp : M^60 < p) :
    ∃ n ≥ M, n^60 ≤ p ∧ p ≤ (2*n)^60 := by
  have hh : ∃ i : ℕ, p < i^60 := by
    refine ⟨p+1, (Nat.lt_succ_self _).trans_le ?_⟩
    simpa using Nat.pow_le_pow_right (show 1≤p+1 by omega) (by decide : 1≤60)
  have h1 := Nat.find_spec hh
  have h2 := (Nat.pow_lt_pow_iff_left (by decide : 60 ≠ 0)).mp (hp.trans h1)
  let n := Nat.find hh-1
  have he : Nat.find hh = n+1 := by unfold n; omega
  have h3 : n^60 ≤ p := le_of_not_gt (Nat.find_min hh (show n<Nat.find hh by omega))
  exact ⟨n,by omega,h3,h1.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma has_extension (K : ℕ) (hk : 0<K) (hc : K.Coprime 10) :
    ∃ m, UniqueExtension K m := by
  have hev : ∀ᶠ n : ℕ in atTop, 10*K+100 < n^60 ∧ 3*(2*n)^60 ≤ Z n ∧
      ∀ p, Spec n p → ∃ m < 10^width p, clean K n p m := by
    filter_upwards [ev_power (10*K+101) 0 60 (by decide), ev_Z_nat (3*2^60) 60,
      ev_clean hc] with n hn hz he
    simp only [pow_zero,mul_one] at hn
    exact ⟨by omega,by rw [mul_pow,←mul_assoc]; exact hz,he⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop 1))
  have hm : 1 ≤ M := (hM M le_rfl).2
  obtain ⟨p,hp,hpr,hs⟩ := choose_prime K (M^60)
  obtain ⟨n,hn,hu,hl⟩ := scale_parameter hm hp
  obtain ⟨h1,h2,h3⟩ := (hM n hn).1
  have hr : Ready K n p := ⟨⟨hpr,hu,hl,by omega,by omega⟩,by omega,by omega,hs⟩
  obtain ⟨m,hm,hg⟩ := h3 p hr.toSpec
  exact ⟨m,unique_of_clean hr hk hc hm hg⟩

end

/-! ## Increasing the divisor count by one -/

section

open OMA.S_oeis_a333456

/-- Take the *least* factor that adds a divisor. Its proper factors
add none, and the no-tie property makes its contribution exactly one. -/
lemma add_exactly_one {K m : ℕ} (hk : 0<K) (hc : K.Coprime 10) (he : UniqueExtension K m) :
    ∃ u, 0<u ∧ u.Coprime 10 ∧ nivenDivisorCount u = nivenDivisorCount K+1 := by
  classical
  obtain ⟨hm,hm10,hcop,hN,huniq⟩ := he
  let P (d : ℕ) := d ∣ m ∧ 1<d ∧ ∃ a ∈ K.divisors, IsNiven (a*d)
  have hP : ∃ d, P d :=
    ⟨m,dvd_refl _,hm,1,Nat.mem_divisors.mpr ⟨one_dvd _,hk.ne'⟩,by simpa using hN⟩
  let D := Nat.find hP
  obtain ⟨hd,hd1,a,ha,hna⟩ := (show P D from Nat.find_spec hP)
  have hD : 0<D := by omega
  have hpos := Nat.mul_pos hk hD
  have hnew : a*D ∉ K.divisors.filter IsNiven := by
    intro h
    have hdk : D ∣ K := dvd_trans (dvd_mul_left D a)
      (Nat.dvd_of_mem_divisors (mem_filter.mp h).1)
    have hdd := Nat.Coprime.of_dvd_left hdk (Nat.Coprime.of_dvd_right hd hcop)
    simp [Nat.coprime_self] at hdd
    omega
  have heq : (K*D).divisors.filter IsNiven =
      insert (a*D) (K.divisors.filter IsNiven) := by
    ext x
    rw [mem_filter,mem_insert,mem_filter]
    constructor
    · rintro ⟨hx,hn⟩
      obtain ⟨b,d,hb,hdd,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hx)
      have hb' := Nat.mem_divisors.mpr ⟨hb,hk.ne'⟩
      have hu := Nat.pos_of_dvd_of_pos hdd hD
      rcases eq_or_lt_of_le (show 1≤d from hu) with h|h
      · subst d
        rw [mul_one] at hn ⊢
        exact Or.inr ⟨hb',hn⟩
      have hmin : D ≤ d := Nat.find_min' hP ⟨dvd_trans hdd hd,h,b,hb',hn⟩
      have he := le_antisymm (Nat.le_of_dvd hD hdd) hmin
      subst d
      exact Or.inl (congrArg (· * D) (huniq D hd hd1 b hb' a ha hn hna))
    · rintro (rfl|⟨hx,hn⟩)
      · exact ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors ha) D,hpos.ne'⟩,hna⟩
      · exact ⟨Nat.mem_divisors.mpr
          ⟨dvd_mul_of_dvd_left (Nat.dvd_of_mem_divisors hx) D,hpos.ne'⟩,hn⟩
  refine ⟨K*D,hpos,hc.mul_left (Nat.Coprime.of_dvd_left hd hm10),?_⟩
  rw [nivenDivisorCount,heq,card_insert_of_notMem hnew]
  rfl

theorem attainable (j : ℕ) :
    ∃ K, 0<K ∧ K.Coprime 10 ∧ nivenDivisorCount K=j+1 := by
  induction j with
  | zero =>
    have hn : IsNiven 1 := ⟨one_pos,show s 1 ∣ 1 by rw [s_one (by decide)]⟩
    exact ⟨1,one_pos,Nat.coprime_one_left _,by simp [nivenDivisorCount,Finset.filter_singleton,hn]⟩
  | succ j ih =>
    obtain ⟨K,hk,hc,hj⟩ := ih
    obtain ⟨m,hm⟩ := has_extension K hk hc
    obtain ⟨u,hu,huc,h⟩ := add_exactly_one hk hc hm
    exact ⟨u,hu,huc,by rw [h,hj]⟩

end

end
end Niven

theorem OMA.solution : type_of% @OMA.S_oeis_a333456.main := by
  intro n hn
  obtain ⟨K,hk,_,he⟩ := Niven.attainable (n-1)
  exact ⟨K,hk,he.trans (Nat.sub_add_cancel hn)⟩
