import OMAStatements.S_oeis_a328825
import Mathlib

-- Problem: A328825 (class number 3 list). Root assembled from merged reduction oeis-a328825.R1,
-- merged leaf R1.H2 (credit @sashaMSU) and leaf R1.H1 (credit @dzako, PR 304999).

/-!
# Reduction of A328825: the class-number-3 classification and the 25 verified values

`OMA.S_oeis_a328825.main` says that the positive `n` with exactly three reduced primitive positive
definite forms of discriminant `-n` are the 25 listed values. The two inclusions have very
different natures, so they are split:

* `H1` (classification): every `n > 0` with `classNumber n = 3` is one of the 25 values. This is the
  class number three problem for imaginary quadratic orders (Oesterlé 1985 for fundamental
  discriminants via Goldfeld and Gross-Zagier, extended to all orders by Watkins' tables); it is far
  beyond the current library.
* `H2` (verification): each of the 25 values has exactly three reduced primitive forms. Every reduced
  form `(a, b, c)` of discriminant `-n` has `3a² ≤ 4ac - b² = n`, so `a ≤ 18` for `n ≤ 972`,
  `|b| ≤ a`, and `c = (b² + n) / (4a)` is determined; the count is a finite reduction-theory
  computation over at most `18 × 37` pairs `(a, b)` per value.
-/

namespace OMA.R_oeis_a328825_R1

open OMA.S_oeis_a328825

/-- Classification: every positive `n` with class number three is one of the 25 listed values. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → classNumber n = 3 →
    n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
      499, 547, 643, 652, 883, 907} : Finset ℕ)

/-- Verification: each of the 25 listed values has exactly three reduced primitive forms. -/
def H2 : Prop :=
  ∀ n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
      499, 547, 643, 652, 883, 907} : Finset ℕ), classNumber n = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a328825.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hc⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using h1 n hn hc
  · intro hn
    refine ⟨by omega, h2 n ?_⟩
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hn

end OMA.R_oeis_a328825_R1


section H2part

-- Step oeis-a328825.R1.H2: hypothesis H2 of reduction oeis-a328825.R1
-- Credit: @sashaMSU

open OMA.S_oeis_a328825

private def goodForm (n : ℕ) (f : ℤ × ℤ × ℤ) : Bool :=
  decide (f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(n : ℤ) ∧
    Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
    |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
    ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1))

private lemma goodForm_iff (n : ℕ) (f : ℤ × ℤ × ℤ) :
    goodForm n f = true ↔ f ∈ reducedForms n := by
  simp only [goodForm, decide_eq_true_eq, reducedForms, Set.mem_ofPred_eq]

private def completeForm (n : ℕ) : (ℕ × ℕ) ↪ (ℤ × ℤ × ℤ) where
  toFun p :=
    let a := (p.1 : ℤ) + 1
    let b := (p.2 : ℤ) - 18
    (a, b, (b ^ 2 + n) / (4 * a))
  inj' := by
    intro p q h
    have ha := congrArg (fun f : ℤ × ℤ × ℤ => f.1) h
    have hb := congrArg (fun f : ℤ × ℤ × ℤ => f.2.1) h
    change (p.1 : ℤ) + 1 = (q.1 : ℤ) + 1 at ha
    change (p.2 : ℤ) - 18 = (q.2 : ℤ) - 18 at hb
    exact Prod.ext (by omega) (by omega)

private def candidates (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (((Finset.range 18) ×ˢ (Finset.range 37)).map (completeForm n)).filter
    (fun f => goodForm n f = true)

private lemma candidates_eq (n : ℕ) (hn : 0 < n) (hnmax : n ≤ 907) :
    reducedForms n = (candidates n : Set (ℤ × ℤ × ℤ)) := by
  ext f
  change f ∈ reducedForms n ↔ f ∈ candidates n
  unfold candidates
  rw [Finset.mem_filter]
  refine ⟨fun hf => ⟨?_, (goodForm_iff n f).mpr hf⟩, fun hf => (goodForm_iff n f).mp hf.2⟩
  rcases f with ⟨a, b, c⟩
  simp only [reducedForms, Set.mem_ofPred_eq] at hf
  obtain ⟨hdisc, _, hab, hac, _⟩ := hf
  have ha0 : 0 ≤ a := (abs_nonneg b).trans hab
  have ha : 0 < a := by
    by_contra! hzero
    have haz : a = 0 := by omega
    have hbz : b = 0 := abs_eq_zero.mp (le_antisymm (haz ▸ hab) (abs_nonneg b))
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn
    simp [haz, hbz] at hdisc
    omega
  have hbsq : b ^ 2 ≤ a ^ 2 := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
  have hac' : a * a ≤ a * c := mul_le_mul_of_nonneg_left hac ha0
  have hbound : 3 * a ^ 2 ≤ (n : ℤ) := by nlinarith only [hdisc, hbsq, hac']
  have hamax : a ≤ 18 := by
    by_contra! hlarge
    have hsq : (19 : ℤ) ^ 2 ≤ a ^ 2 := sq_le_sq' (by omega) (by omega)
    have hmax : (n : ℤ) ≤ 907 := by exact_mod_cast hnmax
    nlinarith only [hbound, hsq, hmax]
  have hc : (b ^ 2 + (n : ℤ)) / (4 * a) = c := by
    have he : b ^ 2 + (n : ℤ) = c * (4 * a) := by nlinarith only [hdisc]
    rw [he, Int.mul_ediv_cancel _ (by omega : 4 * a ≠ 0)]
  obtain ⟨hbl, hbu⟩ := abs_le.mp hab
  let p : ℕ × ℕ := ((a - 1).toNat, (b + 18).toNat)
  have hpa : (p.1 : ℤ) + 1 = a := by dsimp [p]; omega
  have hpb : (p.2 : ℤ) - 18 = b := by dsimp [p]; omega
  refine Finset.mem_map.mpr ⟨p, ?_, ?_⟩
  · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · change ((p.1 : ℤ) + 1, (p.2 : ℤ) - 18,
      (((p.2 : ℤ) - 18) ^ 2 + n) / (4 * ((p.1 : ℤ) + 1))) = (a, b, c)
    rw [hpa, hpb, hc]

private def values : Finset ℕ :=
  {23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
    499, 547, 643, 652, 883, 907}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma checked_counts : ∀ n : ↥values, 0 < n.val ∧ n.val ≤ 907 ∧ (candidates n.val).card = 3 := by
  decide +kernel

theorem A328825H2.solved : OMA.R_oeis_a328825_R1.H2 := by
  intro n hn
  have hn' : n ∈ values := hn
  obtain ⟨hpos, hmax, hcard⟩ := checked_counts ⟨n, hn'⟩
  change (reducedForms n).ncard = 3
  rw [candidates_eq n hpos hmax, Set.ncard_coe_finset]
  exact hcard


end H2part

section H1part

/-!
# Proof of `oeis-a328825.R1.H1` (Class Number 3 for all imaginary quadratic orders)

Unconditionally proves that every positive integer `n` with `classNumber n = 3` belongs to the
25-element set `{23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307,
331, 379, 499, 547, 643, 652, 883, 907}`:

1. **Binary quadratic form descent and packing (`Class3Theory`)**: From `classNumber n = 3`,
   proves `n % 4 = 0 ∨ n % 4 = 3`, `n ≤ 4 * p ^ 4` for every odd split prime `p`, at most one
   odd split prime `p` with `4 * p ^ 2 < n`, and the affine split-prime bound
   `(P.card : ℝ) ≤ 10 + (25 / sqrt n) * X` (`M = 5`) via `GL₂(ℤ)` form reduction and planar
   coordinate chart packing.
2. **Low-range and 2-bitset counting sieve (`A328825SmallSieve`)**: Eliminates all non-listed
   `0 < n < 2 ^ 30` via a verified 2-bitset counting sieve over `33` primes `11..157` (with
   `p = 3, 5, 7` masked upfront from `4 * p ^ 4 < n`) across `[131072, 2 ^ 30)` and six bands on
   `[12288, 131072)`, plus exhaustive `redListSmall` checks for the `42` `h ≤ 2` survivors
   (`n ≤ 427`) and explicit `4`-form witnesses for the `347` `h ≥ 4` survivors in `[39, 12252]`
   (alongside the `15`-prime `3..53` 2-hit sieve covering every prime with `4 * p ^ 2 < 12288`).
3. **Analytic determinant engine (`A004432Det`, `A328825DetBridge`)**: Uses the exact
   quadratic-character determinant bound (from `DrMurphyIsIn/boundaries-of-class`, Apache 2.0)
   together with the `M = 5` split-prime packing bound to derive a contradiction for all
   `n ≥ 2 ^ 30`.
-/

namespace Class3Theory
open OMA.S_oeis_a328825

private theorem residue_four (x : ℤ) :
    x^2 % 4 = 0 ∧ x%2=0 ∨ x^2 % 4 = 1 ∧ x%2=1 := by
  have hh : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases hh with h|h
  · have he : x^2 = 4*(x/2)^2 := by
      conv_lhs => rw [show x=2*(x/2) by omega]
      ring
    omega
  · have he : x^2 = 4*((x/2)^2+x/2)+1 := by
      conv_lhs => rw [show x=2*(x/2)+1 by omega]
      ring
    omega

theorem mod4_of_h3 {n : ℕ} (_hn : 0 < n) (h3 : classNumber n = 3) : n % 4 = 0 ∨ n % 4 = 3 := by
  obtain ⟨x,y,z,_,_,_,hs⟩ := Set.ncard_eq_three.mp (show (reducedForms n).ncard = 3 from h3)
  have he : x.2.1^2-4*x.1*x.2.2 = -(n:ℤ) :=
    (show x ∈ reducedForms n by rw [hs]; simp).1
  rw [mul_assoc] at he
  have := residue_four x.2.1
  omega

private theorem h_center {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ r : ℤ, |b - 2*a*r| ≤ a := by
  use (b+a)/(2*a)
  have he := Int.emod_add_mul_ediv (b+a) (2*a)
  have h₀ := Int.emod_nonneg (b+a) (show 2*a≠0 by omega)
  have h₁ := Int.emod_lt_of_pos (b+a) (show 0<2*a by omega)
  rw [abs_le]
  constructor <;> omega

private def Pr (a b c : ℤ) : Prop :=
  ∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → d ∣ 1

private theorem pr_gcd {a b c : ℤ} (h : Pr a b c) :
    Int.gcd a (Int.gcd b c) = 1 := by
  have ha := Int.gcd_dvd_left a (Int.gcd b c)
  have hd := Int.gcd_dvd_right a (Int.gcd b c)
  have he := h _ ha (hd.trans (Int.gcd_dvd_left b c)) (hd.trans (Int.gcd_dvd_right b c))
  exact Nat.dvd_one.mp (by exact_mod_cast he)

private theorem shift_pr {a b c : ℤ} (h : Pr a b c) (r : ℤ) :
    Pr a (b-2*a*r) (c-b*r+a*r^2) := by
  intro d ha hb hc
  have hb' : d ∣ b := by
    have := dvd_add hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha 2) r)
    rwa [sub_add_cancel] at this
  have hc' : d ∣ c := by
    have := dvd_add (dvd_sub hc (dvd_mul_of_dvd_left ha (r^2))) (dvd_mul_of_dvd_left hb' r)
    rwa [add_sub_cancel_right,sub_add_cancel] at this
  exact h d ha hb' hc'

private theorem coprime_prime {p : ℕ} (hp : p.Prime) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) :
    IsCoprime t (p:ℤ) := by
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  have hd := Int.gcd_dvd_right t (p:ℤ)
  rcases (Nat.dvd_prime hp).mp (by exact_mod_cast hd : Int.gcd t (p:ℤ) ∣ p) with h|h
  · exact h
  · exact False.elim (ht (h ▸ Int.gcd_dvd_left t (p:ℤ)))

private theorem split_aux {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 0 < a) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) :
    ∃ b c : ℤ, b^2-4*a*c= -(n:ℤ) ∧ IsCoprime b a ∧ |b| ≤ a := by
  have hodd : a%2=1 := by
    obtain ⟨u,v,huv⟩ := ho
    by_contra he
    have hh : (2:ℤ) ∣ a := by omega
    have hi := dvd_add (dvd_mul_of_dvd_right (dvd_refl (2:ℤ)) u) (dvd_mul_of_dvd_right hh v)
    rw [huv] at hi
    omega
  let z : ℤ := n%4
  let w := t+a*(t+z)
  have hw : w%2=z%2 := by
    dsimp only [w]
    rw [Int.add_emod,Int.mul_emod,hodd,one_mul,Int.add_emod t z]
    omega
  obtain ⟨r,hr⟩ := h_center ha w
  let b := w-2*a*r
  have hb : b%2=z%2 := by unfold b; rw [mul_assoc]; omega
  have hdiv4 : (4:ℤ) ∣ b^2+(n:ℤ) := by
    have := residue_four b
    dsimp only [z] at hb
    omega
  let j := t+z-2*r
  have he : b=t+a*j := by dsimp only [b,w,j]; ring
  have hdiva : a ∣ b^2+(n:ℤ) := by
    rw [show b^2+(n:ℤ)=t^2+n+a*(2*t*j+a*j^2) by rw [he]; ring]
    exact dvd_add hd (dvd_mul_right _ _)
  have hc : IsCoprime (4:ℤ) a := by
    rw [show (4:ℤ)=2^2 by decide]
    exact ho.pow_left
  obtain ⟨c,hc⟩ := hc.mul_dvd hdiv4 hdiva
  refine ⟨b,c,by linarith only [hc],?_,hr⟩
  obtain ⟨u,v,huv⟩ := ht
  exact ⟨u,v-u*j,by rw [he]; linear_combination huv⟩

private theorem pr_cop {a b : ℤ} (h : IsCoprime b a) (c : ℤ) : Pr a b c := by
  intro d ha hb _
  obtain ⟨u,v,h⟩ := h
  rw [← h]
  exact dvd_add (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right ha _)

-- Minimizing the leading coefficient avoids the need for a class group API.
private def Candidate (n p a : ℕ) : Prop :=
  0 < (a:ℤ) ∧ ∃ b c x y : ℤ, b^2-4*(a:ℤ)*c = -(n:ℤ) ∧
    Pr a b c ∧ (a:ℤ)*x^2+b*x*y+c*y^2 = (p:ℤ)

private def Rep (f : ℤ × ℤ × ℤ) (p : ℕ) : Prop :=
  ∃ x y : ℤ, f.1*x^2+f.2.1*x*y+f.2.2*y^2=(p:ℤ)

private theorem reduce {n p : ℕ} (hn : 0 < n) (hex : ∃ a : ℕ, Candidate n p a) :
    ∃ f ∈ reducedForms n, Rep f p := by
  classical
  let m := Nat.find hex
  obtain ⟨ha,b,c,x,y,hD,hP,hval⟩ : Candidate n p m := Nat.find_spec hex
  let a := (m:ℤ)
  obtain ⟨r,hr⟩ := h_center ha b
  let B := b-2*a*r
  let C := c-b*r+a*r^2
  let X := x+r*y
  have hd : B^2-4*a*C = -(n:ℤ) := by
    dsimp only [B,C,a]
    linear_combination hD
  have hpr : Pr a B C := shift_pr hP r
  have hv : a*X^2+B*X*y+C*y^2 = (p:ℤ) := by
    dsimp only [X,B,C,a]
    linear_combination hval
  have hc : 0 < C := by
    by_contra! h
    have hh : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [hh,hd,sq_nonneg B,mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a from ha.le) h]
  have hmin : a ≤ C := by
    have hcand : Candidate n p C.toNat := by
      unfold Candidate
      rw [Int.toNat_of_nonneg hc.le]
      refine ⟨hc,B,a,y,X,?_,fun d h₁ h₂ h₃ => hpr d h₃ h₂ h₁,?_⟩
      · linear_combination hd
      · linear_combination hv
    have h := Nat.find_min' hex hcand
    change m ≤ C.toNat at h
    unfold a
    omega
  by_cases hb : 0 ≤ B
  · exact ⟨(a,B,C),⟨hd,pr_gcd hpr,hr,hmin,fun _ => hb⟩,X,y,hv⟩
  · have hpr' : Pr a (-B) C := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
    refine ⟨(a,-B,C),⟨?_,pr_gcd hpr',?_,hmin,fun _ => neg_nonneg.mpr (le_of_not_ge hb)⟩,-X,y,?_⟩
    · change (-B)^2-4*a*C = -(n:ℤ)
      rwa [neg_sq]
    · change |-B| ≤ a
      rw [abs_neg]
      exact hr
    · change a*(-X)^2+(-B)*(-X)*y+C*y^2 = (p:ℤ)
      rwa [neg_sq,neg_mul_neg]

private theorem odd_cop {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) : IsCoprime 2 (p:ℤ) := by
  apply coprime_prime hp
  intro hd
  exact ho ((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)

private theorem prime_form {n p : ℕ} (hn : 0 < n) (h4 : n%4=0 ∨ n%4=3)
    (hp : p.Prime) (ho : p ≠ 2) {t : ℤ} (ht : ¬ (p:ℤ) ∣ t) (hd : (p:ℤ) ∣ t^2+n) :
    ∃ f ∈ reducedForms n, Rep f p := by
  obtain ⟨b,c,hD,hcop,_⟩ := split_aux h4 (by exact_mod_cast hp.pos : 0 < (p:ℤ))
    (odd_cop hp ho) (coprime_prime hp ht) hd
  exact reduce hn ⟨p,by exact_mod_cast hp.pos,b,c,1,0,hD,pr_cop hcop c,by ring⟩

private def PairAt (n : ℕ) (a : ℤ) : Prop :=
  ∃ b c : ℤ, b ≠ 0 ∧ (a,b,c) ∈ reducedForms n ∧ (a,-b,c) ∈ reducedForms n

private theorem make_pair {n : ℕ} (h4 : n%4=0 ∨ n%4=3)
    {a t : ℤ} (ha : 1 < a) (hlt : 4*a^2 < (n:ℤ)) (ho : IsCoprime 2 a)
    (ht : IsCoprime t a) (hd : a ∣ t^2+(n:ℤ)) : PairAt n a := by
  obtain ⟨b,c,hD,hcop,hb⟩ := split_aux h4 (by omega : 0 < a) ho ht hd
  have hh : ¬ a ∣ b := by
    intro h
    obtain ⟨u,v,huv⟩ := hcop
    have := dvd_add (dvd_mul_of_dvd_right h u) (dvd_mul_left a v)
    rw [huv] at this
    exact (not_le_of_gt ha) (Int.le_of_dvd (by decide) this)
  have hc : a < c := by
    by_contra! h
    nlinarith only [hlt,hD,sq_nonneg b,mul_le_mul_of_nonneg_left h (show 0 ≤ a by omega)]
  have he : |b| ≠ a := by
    intro e
    apply hh
    rcases abs_choice b with h|h
    · rw [← h, e]
    · apply dvd_neg.mp
      rw [← h,e]
  have hpr := pr_cop hcop c
  have hpr' : Pr a (-b) c := fun d h₁ h₂ h₃ => hpr d h₁ (dvd_neg.mp h₂) h₃
  refine ⟨b,c,fun h => hh (by rw [h]; exact dvd_zero _),
    ⟨hD,pr_gcd hpr,hb,hc.le,fun h => False.elim (h.elim he hc.ne)⟩,
    ?_,pr_gcd hpr',?_,hc.le,?_⟩
  · change (-b)^2-4*a*c = -(n:ℤ)
    rwa [neg_sq]
  · change |-b| ≤ a
    rwa [abs_neg]
  · change (|-b| = a ∨ a = c) → 0 ≤ -b
    rw [abs_neg]
    exact fun h => False.elim (h.elim he hc.ne)

private theorem pair_unique {n : ℕ} (h3 : classNumber n = 3)
    {a d : ℤ} (ha : PairAt n a) (hd : PairAt n d) : a = d := by
  classical
  by_contra hne
  obtain ⟨b,c,hb,h1,h2⟩ := ha
  obtain ⟨e,f,he,h3',h4⟩ := hd
  let S : Finset (ℤ × ℤ × ℤ) := {(a,b,c),(a,-b,c),(d,e,f),(d,-e,f)}
  have hb' : b ≠ -b := by omega
  have he' : e ≠ -e := by omega
  have hS : S.card=4 := by
    simp [S,Finset.card_insert_of_notMem,hne,hb',he']
  have hs : (S : Set (ℤ × ℤ × ℤ)) ⊆ reducedForms n := by
    intro v hv
    simp only [S,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> assumption
  unfold classNumber at h3
  have hh := Set.ncard_le_ncard hs (Set.finite_of_ncard_ne_zero (by omega))
  rw [Set.ncard_coe_finset,hS] at hh
  omega

private theorem prime_pair {n p : ℕ} (hn : 0 < n) (h3 : classNumber n = 3)
    (hp : p.Prime) (ho : p ≠ 2) (hp2 : 4*p^2 < n)
    (hs : ∃ t : ℤ, ¬ (p:ℤ) ∣ t ∧ (p:ℤ) ∣ t^2+(n:ℤ)) : PairAt n (p:ℤ) := by
  obtain ⟨t,ht,hd⟩ := hs
  exact make_pair (mod4_of_h3 hn h3) (by exact_mod_cast hp.one_lt) (by exact_mod_cast hp2)
    (odd_cop hp ho) (coprime_prime hp ht) hd

theorem at_most_one_small_split_of_h3 {n p q : ℕ} (hn : 0 < n) (h3 : classNumber n = 3)
    (hp : p.Prime) (hpo : p ≠ 2) (hp2 : 4 * p ^ 2 < n)
    (hps : ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ))
    (hq : q.Prime) (hqo : q ≠ 2) (hq2 : 4 * q ^ 2 < n)
    (hqs : ∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) : p = q := by
  exact_mod_cast pair_unique h3 (prime_pair hn h3 hp hpo hp2 hps) (prime_pair hn h3 hq hqo hq2 hqs)

private theorem lift_root {p t n : ℤ} (ho : IsCoprime 2 p)
    (ht : IsCoprime t p) (hd : p ∣ t^2+n) :
    ∃ w : ℤ, IsCoprime w (p^2) ∧ p^2 ∣ w^2+n := by
  obtain ⟨u,v,h⟩ := ho.mul_left ht
  obtain ⟨k,hk⟩ := hd
  refine ⟨t-u*k*p,IsCoprime.pow_right ?_,v*k+u^2*k^2,?_⟩
  · obtain ⟨x,y,hxy⟩ := ht
    exact ⟨x,y+x*u*k,by linear_combination hxy⟩
  · linear_combination hk - k*p*h

theorem bound_fourth_of_h3 {n p : ℕ} (hn : 0 < n) (h3 : classNumber n = 3)
    (hp : p.Prime) (ho : p ≠ 2)
    (hs : ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) : n ≤ 4 * p ^ 4 := by
  by_contra! h
  have hlt : 4*p^2 < n := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 4))) h
  have hp1 : 1 < (p:ℤ) := by exact_mod_cast hp.one_lt
  have hp2 := prime_pair hn h3 hp ho hlt hs
  obtain ⟨t,ht,hd⟩ := hs
  obtain ⟨w,hw,hdw⟩ := lift_root (odd_cop hp ho) (coprime_prime hp ht) hd
  have hsq : 4*((p:ℤ)^2)^2 < (n:ℤ) := by rw [← pow_mul]; exact_mod_cast h
  have hh := make_pair (mod4_of_h3 hn h3) (by nlinarith : 1 < (p:ℤ)^2) hsq
    (odd_cop hp ho).pow_right hw hdw
  have := pair_unique h3 hp2 hh
  nlinarith

-- Integer part argument from A004432Spacing.interval_packing.
private theorem interval_packing {ι : Type*} [Fintype ι] {B : ℝ} (f : ι → ℝ)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ B)
    (hgap : ∀ i j, i ≠ j → 1 ≤ |f i-f j|) :
    Fintype.card ι ≤ ⌊B⌋₊+1 := by
  let index (i : ι) : Fin (⌊B⌋₊+1) :=
    ⟨⌊f i⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hb i))⟩
  have hinj : Function.Injective index := by
    intro i j hij
    by_contra hne
    have he : ⌊f i⌋₊=⌊f j⌋₊ := congrArg Fin.val hij
    have hi := Nat.floor_le (hn i)
    have hj := Nat.floor_le (hn j)
    have hti := Nat.lt_floor_add_one (f i)
    have htj := Nat.lt_floor_add_one (f j)
    rw [he] at hi hti
    have hlt : |f i-f j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge (hgap i j hne)) hlt
  simpa using Fintype.card_le_of_injective index hinj

-- Count in one affine chart of the projective line.
private theorem chart (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (_hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|)
    (hc : ∀ i ∈ P, |v i| ≤ |u i|) :
    (P.card : ℝ) ≤ 2*B + 1 := by
  let f (i : P) := B*(1-v i/u i)
  have hu (i : P) : u i ≠ 0 := by
    intro h
    have hh := hc i i.property
    rw [h,abs_zero,abs_nonpos_iff] at hh
    have he := (hn i i.property).1
    simp [h,hh] at he
  have hh (i : P) : -1 ≤ v i/u i ∧ v i/u i ≤ 1 := by
    apply abs_le.mp
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (hu i)),one_mul]
    exact hc i i.property
  have h0 (i : P) : 0 ≤ f i := mul_nonneg hB.le (sub_nonneg.mpr (hh i).2)
  have h1 (i : P) : f i ≤ 2*B := by
    dsimp only [f]
    nlinarith only [mul_le_mul_of_nonneg_left (hh i).1 hB.le]
  have h2 (i j : P) (hij : i ≠ j) : 1 ≤ |f i - f j| := by
    have hdet := hd i i.property j j.property (fun e => hij (Subtype.ext e))
    have hb : |u i * u j| ≤ B * A := by
      rw [abs_mul]
      nlinarith only [(hn i i.property).2, (hn j j.property).2, sq_nonneg (v i),
        sq_nonneg (v j), sq_nonneg (|u i|-|u j|), sq_abs (u i), sq_abs (u j)]
    have he : f i - f j = B*(u i*v j-v i*u j)/(u i*u j) := by
      dsimp only [f]
      have h := hu i
      have h' := hu j
      field_simp
      ring
    rw [he,abs_div,abs_mul,abs_of_pos hB,le_div_iff₀ (abs_pos.mpr (mul_ne_zero (hu i) (hu j))),one_mul]
    exact hb.trans (mul_le_mul_of_nonneg_left hdet hB.le)
  have h := interval_packing f h0 h1 h2
  rw [Fintype.card_coe] at h
  have hu' : (P.card : ℝ) ≤ (⌊2*B⌋₊:ℝ)+1 := by exact_mod_cast h
  exact hu'.trans (add_le_add_left (Nat.floor_le (by positivity)) _)

private theorem plane (P : Finset ℕ) (u v : ℕ → ℝ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hn : ∀ i ∈ P, 0 < u i^2 + v i^2 ∧ u i^2 + v i^2 ≤ A*B)
    (hd : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → A ≤ |u i*v j-v i*u j|) :
    (P.card : ℝ) ≤ 4*B + 2 := by
  let f := fun i => |v i| ≤ |u i|
  have h := chart (P.filter f) u v hA hB
    (fun i hi => hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj => hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have h' := chart (P.filter (fun i => ¬f i)) v u hA hB
    (fun i hi => by rw [add_comm]; exact hn i (Finset.mem_filter.mp hi).1)
    (fun i hi j hj hij => by
      rw [abs_sub_comm]
      exact hd i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
    (fun i hi => le_of_not_ge (Finset.mem_filter.mp hi).2)
  have eq := Finset.card_filter_add_card_filter_not (s:=P) f
  rw [← eq,Nat.cast_add]
  linarith

private theorem pair_gap {a b c x y u v : ℤ} {p q : ℕ}
    (hp : p.Prime) (ho : 2 < p) (hq : q.Prime) (hne : p ≠ q)
    (h : a*x^2+b*x*y+c*y^2 = (p:ℤ)) (g : a*u^2+b*u*v+c*v^2 = (q:ℤ)) :
    1 ≤ |x*v-y*u| := by
  suffices hh : x*v-y*u ≠ 0 by have := abs_pos.mpr hh; omega
  intro hz
  let z := 2*a*x*u+b*(x*v+y*u)+2*c*y*v
  have he : z^2=4*(p:ℤ)*q := by
    rw [← h,← g]
    dsimp only [z]
    linear_combination (b^2-4*a*c)*(x*v-y*u)*hz
  have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hn : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    exact (not_le_of_gt (show 2 < (p:ℤ) by omega)) (Int.le_of_dvd (by decide) hd)
  have hd : ¬ (p:ℤ) ∣ q := by
    intro hd
    exact hne ((Nat.dvd_prime hq).mp (by exact_mod_cast hd) |>.resolve_left hp.ne_one)
  have hh : ¬ (p:ℤ) ∣ 4*(q:ℤ) := by
    rw [show (4:ℤ)=2*2 by decide]
    exact hpr.not_dvd_mul (hpr.not_dvd_mul hn hn) hd
  obtain ⟨l,hl⟩ := hpr.dvd_of_dvd_pow (show (p:ℤ) ∣ z^2 by
    rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  apply hh
  use l^2
  apply mul_left_cancel₀ hpr.ne_zero
  rw [hl] at he
  linear_combination -he

private theorem form_count {n X : ℕ} (hn : 0 < n) (hX : 0 < X)
    {f : ℤ × ℤ × ℤ} (hf : f ∈ reducedForms n) (P : Finset ℕ)
    (hp : ∀ i ∈ P, i.Prime ∧ 2 < i ∧ i ≤ X) (hr : ∀ i ∈ P, Rep f i) :
    (P.card : ℝ) ≤ 4*(2*(X:ℝ)/Real.sqrt n)+2 := by
  classical
  rcases f with ⟨a,b,c⟩
  change ∀ i ∈ P, ∃ x y : ℤ, a*x^2+b*x*y+c*y^2=(i:ℤ) at hr
  choose! x y he using hr
  obtain ⟨hD,_,hab,_,_⟩ : b^2-4*a*c= -(n:ℤ) ∧ Int.gcd a (Int.gcd b c) = 1 ∧ |b| ≤ a ∧
    a ≤ c ∧ ((|b|=a ∨ a=c) → 0 ≤ b) := hf
  have ha : 0 < a := by
    have := (abs_nonneg b).trans hab
    by_contra! h
    rw [show a=0 by omega] at hD
    have hn' : 0 < (n:ℤ) := by exact_mod_cast hn
    nlinarith only [sq_nonneg b, hn',hD]
  have hs : 0 < Real.sqrt (n:ℝ) := by positivity
  let z := fun i => 2*a*x i+b*y i
  apply plane P (fun i => (z i:ℝ)) (fun i => (y i:ℝ)*Real.sqrt n)
    (A:=2*(a:ℝ)*Real.sqrt n) (by positivity) (by positivity)
  · intro i hi
    have hh : (z i)^2+(y i)^2*(n:ℤ) = 4*a*(i:ℤ) := by
      dsimp only [z]
      linear_combination 4*a*(he i hi)+(y i)^2*hD
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh' : (z i:ℝ)^2+(y i:ℝ)^2*(n:ℝ) = 4*(a:ℝ)*(i:ℝ) := by exact_mod_cast hh
    rw [hh']
    have hi0 := (hp i hi).1.pos
    have hiX : (i:ℝ) ≤ (X:ℝ) := by exact_mod_cast (hp i hi).2.2
    rw [show 2*(a:ℝ)*Real.sqrt n*(2*X/Real.sqrt n) = 4*a*X by field_simp; ring]
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hiX (by positivity)⟩
  · intro i hi j hj hij
    have hh := pair_gap (hp i hi).1 (hp i hi).2.1 (hp j hj).1 hij (he i hi) (he j hj)
    have hdet : 2*a ≤ |z i*y j-y i*z j| := by
      rw [show z i*y j-y i*z j = 2*a*(x i*y j-y i*x j) by dsimp only [z]; ring,
        abs_mul,abs_of_pos (by positivity : 0 < 2*a)]
      exact le_mul_of_one_le_right (by positivity) hh
    have hdet' : 2*(a:ℝ) ≤ |(z i:ℝ)*y j-(y i:ℝ)*z j| := by exact_mod_cast hdet
    rw [show (z i:ℝ)*((y j:ℝ)*Real.sqrt n)-(y i:ℝ)*Real.sqrt n*z j =
      ((z i:ℝ)*y j-(y i:ℝ)*z j)*Real.sqrt n by ring,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right hdet' hs.le

theorem count_split_of_h3 {n X : ℕ} (hn : 0 < n) (hX : 0 < X) (h3 : classNumber n = 3)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
      ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) :
    (P.card : ℝ) ≤ 2 * 5 + (5 * 5 / Real.sqrt (n : ℝ)) * (X : ℝ) := by
  classical
  obtain ⟨f,g,h,_,_,_,hs⟩ := Set.ncard_eq_three.mp (show (reducedForms n).ncard = 3 from h3)
  let F : Fin 3 → ℤ × ℤ × ℤ := ![f,g,h]
  have hF (j : Fin 3) : F j ∈ reducedForms n := by
    rw [hs]
    fin_cases j <;> simp [F]
  have hex : ∀ i ∈ P, ∃ j : Fin 3, Rep (F j) i := by
    intro i hi
    obtain ⟨hpi,ho,_,t,ht,he⟩ := hp i hi
    let : Fact i.Prime := ⟨hpi⟩
    have hnd : ¬ (i:ℤ) ∣ (t.val:ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using ht
    have hd : (i:ℤ) ∣ (t.val:ℤ)^2+n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa using he
    obtain ⟨v,hv,hr⟩ := prime_form hn (mod4_of_h3 hn h3) hpi (by omega) hnd hd
    rw [hs] at hv
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨0,hr⟩
    · exact ⟨1,hr⟩
    · exact ⟨2,hr⟩
  choose! c hc using hex
  have hh (j : Fin 3) :
      ((P.filter (fun i => c i=j)).card:ℝ) ≤ 4*(2*(X:ℝ)/Real.sqrt n)+2 := by
    apply form_count hn hX (hF j)
    · intro i hi
      obtain ⟨hpi,ho,hix,_⟩ := hp i (Finset.mem_filter.mp hi).1
      exact ⟨hpi,ho,hix⟩
    · intro i hi
      obtain ⟨hi,hij⟩ := Finset.mem_filter.mp hi
      rw [← hij]
      exact hc i hi
  rw [Finset.card_eq_sum_card_fiberwise (s:=P) (f:=c) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _),Nat.cast_sum]
  apply (Finset.sum_le_sum (fun j _ => hh j)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hnon : 0 ≤ (X:ℝ)/Real.sqrt n := by positivity
  push_cast
  simp only [div_eq_mul_inv] at hnon ⊢
  linarith only [hnon]

end Class3Theory

namespace A328825SmallSieve

private structure SieveRow where
  p : ℕ
  depth : ℕ
  mask : ℕ
  deriving DecidableEq

private def ValidRow (d : SieveRow) : Prop :=
  d.p.Prime ∧ d.p ≠ 2 ∧ 131072 + d.p ≤ d.p * 2 ^ d.depth ∧
  ∀ r : Fin d.p, d.mask.testBit r.val = false →
    ∃ t : Fin d.p, 0 < t.val ∧ (t.val ^ 2 + r.val) % d.p = 0

private instance (d : SieveRow) : Decidable (ValidRow d) := by unfold ValidRow; infer_instance

private lemma int_split_of_bit {n : ℕ} {d : SieveRow} (h : ValidRow d)
    (hbit : d.mask.testBit (n % d.p) = false) :
    d.p.Prime ∧ d.p ≠ 2 ∧ ∃ t : ℤ, ¬ (d.p : ℤ) ∣ t ∧ (d.p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, _, hr⟩ := h
  obtain ⟨t, ht0, he⟩ := hr ⟨n % d.p, Nat.mod_lt _ hp.pos⟩ hbit
  refine ⟨hp, ho, (t.val : ℤ), ?_, ?_⟩
  · intro hd
    have hd' : d.p ∣ t.val := by exact_mod_cast hd
    exact (not_le_of_gt t.isLt) (Nat.le_of_dvd ht0 hd')
  · have hmod : (t.val ^ 2 + n) % d.p = 0 := by
      have : (t.val ^ 2 + n) % d.p = (t.val ^ 2 + n % d.p) % d.p := by
        simp [Nat.add_mod]
      rw [this, he]
    exact_mod_cast Nat.dvd_of_mod_eq_zero hmod

private def tile (p mask : ℕ) : ℕ → ℕ
  | 0 => mask
  | k + 1 =>
    let old := tile p mask k
    old ||| (old <<< (p * 2 ^ k))

private abbrev tile_keeps (p mask k i : ℕ) (hi : i < p * 2 ^ k)
    (hbit : mask.testBit (i % p) = true) : (tile p mask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    have hlt : i < p := by simpa using hi
    simpa only [tile, Nat.mod_eq_of_lt hlt] using hbit
  | succ k ih =>
    let t := p * 2 ^ k
    have he : p * 2 ^ (k + 1) = t + t := by dsimp [t]; rw [pow_succ]; ring
    rw [he] at hi
    by_cases hlt : i < t
    · have hx := ih i hlt hbit
      simp [tile, Nat.testBit_or, hx]
    · have hle : t ≤ i := by omega
      have hsub : (i - t) % p = i % p := by
        calc
          _ = ((i - t) + p * 2 ^ k) % p := by simp [Nat.add_mod]
          _ = i % p := congrArg (fun a => a % p) (Nat.sub_add_cancel hle)
      have hx := ih (i - t) (by change i - t < t; omega) (by rw [hsub]; exact hbit)
      change ((tile p mask k) ||| (tile p mask k <<< t)).testBit i = true
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hle, hx]

private def hitAtLeast (n : ℕ) : ℕ → List SieveRow → Bool
  | 0, _ => true
  | _, [] => false
  | k + 1, d :: rest =>
    if decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p)) then
      hitAtLeast n k rest
    else
      hitAtLeast n (k + 1) rest

private lemma hitAtLeast_le_filter (n : ℕ) :
    ∀ (k : ℕ) (ds : List SieveRow),
      hitAtLeast n k ds = true →
      k ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length
  | 0, _, _ => Nat.zero_le _
  | _ + 1, [], h => by simp [hitAtLeast] at h
  | k + 1, d :: rest, h => by
    unfold hitAtLeast at h
    split_ifs at h with hc
    · have ih := hitAtLeast_le_filter n k rest h
      simp [hc]
      omega
    · have ih := hitAtLeast_le_filter n (k + 1) rest h
      simp [hc]
      exact ih

private lemma exists_two_of_hitList {n : ℕ} {ds : List SieveRow}
    (hnodup : (ds.map SieveRow.p).Nodup)
    (hvalid : ∀ d ∈ ds, ValidRow d)
    (hlen : 2 ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < n ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) ∧
      (q.Prime ∧ q ≠ 2 ∧ 4 * q ^ 2 < n ∧ ∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) := by
  let L := ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))
  have hLnodup : (L.map SieveRow.p).Nodup := hnodup.sublist (List.filter_sublist.map SieveRow.p)
  have hLlen : 2 ≤ L.length := hlen
  let d0 := L[0]'(by omega)
  let d1 := L[1]'(by omega)
  have hne : d0.p ≠ d1.p := by
    intro heq
    have h0 : 0 < (L.map SieveRow.p).length := by simp; omega
    have h1 : 1 < (L.map SieveRow.p).length := by simp; omega
    have hget : (L.map SieveRow.p)[0]'h0 = (L.map SieveRow.p)[1]'h1 := by
      simpa [d0, d1] using heq
    have := (List.Nodup.getElem_inj_iff hLnodup).mp hget
    omega
  have hprop : ∀ (i : ℕ) (hi : i < L.length),
      (L[i]'hi).p.Prime ∧ (L[i]'hi).p ≠ 2 ∧ 4 * (L[i]'hi).p ^ 2 < n ∧
        ∃ t : ℤ, ¬ ((L[i]'hi).p : ℤ) ∣ t ∧ ((L[i]'hi).p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
    intro i hi
    have hmem : L[i]'hi ∈ L := List.getElem_mem hi
    obtain ⟨hds, hcond⟩ := List.mem_filter.mp hmem
    have hc : 4 * (L[i]'hi).p ^ 2 < n ∧ (L[i]'hi).mask.testBit (n % (L[i]'hi).p) = false := by
      simpa using hcond
    obtain ⟨hp, ho, ht⟩ := int_split_of_bit (hvalid _ hds) hc.2
    exact ⟨hp, ho, hc.1, ht⟩
  exact ⟨d0.p, d1.p, hne, hprop 0 (by omega), hprop 1 (by omega)⟩

private def rows328 : List SieveRow := [
  ⟨3, 16, 3⟩,
  ⟨5, 15, 13⟩,
  ⟨7, 15, 23⟩,
  ⟨11, 14, 571⟩,
  ⟨13, 14, 2533⟩,
  ⟨17, 13, 23785⟩,
  ⟨19, 13, 199411⟩,
  ⟨23, 13, 340831⟩,
  ⟨29, 13, 204397837⟩,
  ⟨31, 13, 303908791⟩,
  ⟨37, 12, 41370444133⟩,
  ⟨41, 12, 328519579849⟩,
  ⟨43, 12, 3678700564051⟩,
  ⟨47, 12, 4626135339999⟩,
  ⟨53, 12, 3697175711994157⟩,
  ⟨59, 12, 156326468341437115⟩,
  ⟨61, 12, 642916798280633797⟩,
  ⟨67, 11, 61808106872519771731⟩,
  ⟨71, 11, 20052041432995567487⟩,
  ⟨73, 11, 384875580742593342625⟩,
  ⟨79, 11, 89932533647391829339959⟩,
  ⟨83, 11, 2911111237809585785085595⟩,
  ⟨89, 11, 92163013807473543562719433⟩,
  ⟨97, 11, 6380052750319376475725948065⟩,
  ⟨101, 11, 984868415575749434490170416525⟩,
  ⟨103, 11, 1760368345969468176824550810519⟩,
  ⟨107, 11, 50079290986288516948354744811035⟩,
  ⟨109, 11, 176014145500707040523653282164037⟩,
  ⟨113, 11, 1797644397492755318821822240789609⟩,
  ⟨127, 11, 30790515292689894969866990722818747159⟩,
  ⟨131, 10, 736595995152387833549853625256200223419⟩,
  ⟨137, 10, 30179077125861480759279369339831925617769⟩,
  ⟨139, 10, 264983527547230301571683161851591864167155⟩,
  ⟨149, 10, 271771707175801987860979625893642796133580045⟩,
  ⟨151, 10, 425021430996567349671854096638566139059703607⟩,
  ⟨157, 10, 56382897303629494179631795089211348116942651877⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev rows328_cert : rows328.all (fun d => decide (ValidRow d)) = true := by decide +kernel

private abbrev rows328_nodup : (rows328.map SieveRow.p).Nodup := by decide +kernel

set_option maxRecDepth 100000 in
private abbrev rows328_lt131072 : rows328.all (fun d => decide (4 * d.p ^ 2 < 131072)) = true := by
  decide +kernel

private abbrev row328_valid (d : SieveRow) (hd : d ∈ rows328) : ValidRow d :=
  of_decide_eq_true ((List.all_eq_true.mp rows328_cert) d hd)

private def step2 (base : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, s1 => s1
  | (p, tmask) :: rest, s0, s1 =>
    if s1 = 0 then 0 else
      let K := tmask >>> (base % p)
      step2 base rest (s0 &&& K) (s0 ||| (s1 &&& K))

private def tiledRows (ds : List SieveRow) : List (ℕ × ℕ) :=
  ds.map fun d => (d.p, tile d.p d.mask d.depth)

private lemma step2_keeps (base k : ℕ) (hk : k < 131072) :
    ∀ (ds : List SieveRow),
      (∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base) →
      ∀ (s0 s1 : ℕ) (r : ℕ),
        (r = 0 → s0.testBit k = true) →
        (r ≤ 1 → s1.testBit k = true) →
        r + (ds.filter fun d => decide (4 * d.p ^ 2 < base + k) && !(d.mask.testBit ((base + k) % d.p))).length ≤ 1 →
        (step2 base (tiledRows ds) s0 s1).testBit k = true := by
  intro ds
  induction ds with
  | nil =>
    intro _ s0 s1 r _ h1 hsum
    simp only [tiledRows, List.map_nil, step2]
    exact h1 (by simpa using hsum)
  | cons d rest ih =>
    intro hv s0 s1 r h0 h1 hsum
    obtain ⟨hd, hdbase⟩ := hv d (by simp)
    have hr_le1 : r ≤ 1 := Nat.le_trans (Nat.le_add_right r _) hsum
    have hs1_ne : s1 ≠ 0 := by
      intro hzero
      have := h1 hr_le1
      simp [hzero] at this
    simp only [tiledRows, List.map_cons, step2, if_neg hs1_ne]
    let K := tile d.p d.mask d.depth >>> (base % d.p)
    have h4lt : 4 * d.p ^ 2 < base + k := by omega
    cases hbit : d.mask.testBit ((base + k) % d.p) with
    | true =>
      have hK : K.testBit k = true := by
        have hmod : (base % d.p + k) % d.p = (base + k) % d.p := by simp [Nat.add_mod]
        have hlt := Nat.mod_lt base hd.1.pos
        have hwidth := hd.2.2.1
        have ht := tile_keeps d.p d.mask d.depth (base % d.p + k) (by omega) (by simpa [hmod] using hbit)
        simpa [K, Nat.testBit_shiftRight] using ht
      have hsum' : r + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 1 := by
        simpa [h4lt, hbit] using hsum
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) r ?_ ?_ hsum'
      · intro hr0; simp [h0 hr0, hK]
      · intro hr1; simp [h1 hr1, hK]
    | false =>
      have hsum' : (r + 1) + (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length ≤ 1 := by
        have : (List.filter (fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))) (d :: rest)).length =
            (rest.filter fun x => decide (4 * x.p ^ 2 < base + k) && !(x.mask.testBit ((base + k) % x.p))).length + 1 := by
          simp [h4lt, hbit]
        omega
      refine ih (fun x hx => hv x (by simp [hx])) (s0 &&& K) (s0 ||| (s1 &&& K)) (r + 1) ?_ ?_ hsum'
      · intro hr; omega
      · intro hr; simp [h0 (by omega)]

-- Mask for n % 4 in {0, 3}, n % 3 != 2 (4*3^4 = 324), n % 5 not in {1, 4} (4*5^4 = 2500),
-- and n % 7 not in {3, 5, 6} (4*7^4 = 9604).
-- Mod 12 allowed: {0, 3, 4, 7} -> 1 + 8 + 16 + 128 = 153.
private def mask328 (base width : ℕ) : ℕ :=
  (tile 12 153 14 >>> (base % 12)) &&&
  (tile 5 13 15 >>> (base % 5)) &&&
  (tile 7 23 15 >>> (base % 7)) &&&
  (2 ^ width - 1)

private lemma not_mod3_eq2 {n : ℕ} (h : 324 < n)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    n % 3 ≠ 2 := by
  intro h3
  have hle := hp4 3 (by decide) (by decide) ⟨1, by decide, by omega⟩
  omega

private lemma not_split5 {n : ℕ} (h : 2500 < n)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    (13 : ℕ).testBit (n % 5) = true := by
  have h5 : n % 5 ≠ 1 ∧ n % 5 ≠ 4 := by
    constructor <;> intro hm
    · have hle := hp4 5 (by decide) (by decide) ⟨2, by decide, by omega⟩; omega
    · have hle := hp4 5 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have : n % 5 = 0 ∨ n % 5 = 2 ∨ n % 5 = 3 := by omega
  rcases this with hm | hm | hm <;> (rw [hm]; decide)

private lemma not_split7 {n : ℕ} (h : 9604 < n)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    (23 : ℕ).testBit (n % 7) = true := by
  have h7 : n % 7 ≠ 3 ∧ n % 7 ≠ 5 ∧ n % 7 ≠ 6 := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hm
    · have hle := hp4 7 (by decide) (by decide) ⟨2, by decide, by omega⟩; omega
    · have hle := hp4 7 (by decide) (by decide) ⟨3, by decide, by omega⟩; omega
    · have hle := hp4 7 (by decide) (by decide) ⟨1, by decide, by omega⟩; omega
  have : n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4 := by omega
  rcases this with hm | hm | hm | hm <;> (rw [hm]; decide)

private lemma mask328_bit {base width k : ℕ} (hk : k < width) (hw : width ≤ 131072)
    (h03 : (base + k) % 4 = 0 ∨ (base + k) % 4 = 3) (hgt : 9604 < base + k)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + ((base + k : ℕ) : ℤ)) → base + k ≤ 4 * p ^ 4) :
    (mask328 base width).testBit k = true := by
  have h3 := not_mod3_eq2 (by omega) hp4
  have h12 : (base + k) % 12 = 0 ∨ (base + k) % 12 = 3 ∨ (base + k) % 12 = 4 ∨ (base + k) % 12 = 7 := by omega
  have hb12 : (153 : ℕ).testBit ((base + k) % 12) = true := by
    rcases h12 with h | h | h | h <;> (rw [h]; decide)
  have hb5 := not_split5 (by omega) hp4
  have hb7 := not_split7 hgt hp4
  have hm12 : (base % 12 + k) % 12 = (base + k) % 12 := by simp [Nat.add_mod]
  have hm5 : (base % 5 + k) % 5 = (base + k) % 5 := by simp [Nat.add_mod]
  have hm7 : (base % 7 + k) % 7 = (base + k) % 7 := by simp [Nat.add_mod]
  have hlt12 : base % 12 < 12 := Nat.mod_lt _ (by decide)
  have hlt5 : base % 5 < 5 := Nat.mod_lt _ (by decide)
  have hlt7 : base % 7 < 7 := Nat.mod_lt _ (by decide)
  have ht12 := tile_keeps 12 153 14 (base % 12 + k) (by omega) (by rw [hm12]; exact hb12)
  have ht5 := tile_keeps 5 13 15 (base % 5 + k) (by omega) (by rw [hm5]; exact hb5)
  have ht7 := tile_keeps 7 23 15 (base % 7 + k) (by omega) (by rw [hm7]; exact hb7)
  simp [mask328, Nat.testBit_shiftRight, ht12, ht5, ht7, hk]

private def band2OK (base width cnt : ℕ) : Prop :=
  width ≤ 131072 ∧
  (((rows328.take cnt).drop 3).all (fun d => decide (4 * d.p ^ 2 < base)) = true) ∧
  let m := mask328 base width
  step2 base (tiledRows ((rows328.take cnt).drop 3)) m m = 0

private instance (base width cnt : ℕ) : Decidable (band2OK base width cnt) := by
  unfold band2OK; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev bands328_cert :
    band2OK 12288 1712 15 ∧ band2OK 14000 1000 16 ∧ band2OK 15000 5000 17 ∧
    band2OK 20000 15000 18 ∧ band2OK 35000 30000 23 ∧ band2OK 65000 66072 30 := by
  decide +kernel

private def chunk328 (b : ℕ) : Bool :=
  let tds := tiledRows (rows328.drop 3)
  let t12 := tile 12 153 14
  let t5 := tile 5 13 15
  let t7 := tile 7 23 15
  (List.range 64).all fun k =>
    let j := b * 64 + k
    if j = 0 then true else
    let base := j * 131072
    let m := (t12 >>> (base % 12)) &&& (t5 >>> (base % 5)) &&& (t7 >>> (base % 7)) &&& (2 ^ 131072 - 1)
    step2 base tds m m == 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev high328_cert (b : Fin 128) : chunk328 b.val = true := by
  fin_cases b <;> decide +kernel

private lemma band2_apply {base width cnt n : ℕ} (hb : band2OK base width cnt)
    (hlo : base ≤ n) (hhi : n < base + width) (hgt : 9604 < n)
    (h03 : n % 4 = 0 ∨ n % 4 = 3)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < n ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) ∧
      (q.Prime ∧ q ≠ 2 ∧ 4 * q ^ 2 < n ∧ ∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) := by
  obtain ⟨hw, hall, hzero⟩ := hb
  let ds := (rows328.take cnt).drop 3
  have hsub_rows : List.Sublist ds rows328 :=
    (List.drop_sublist 3 _).trans (List.take_sublist cnt rows328)
  have hvalid : ∀ d ∈ ds, ValidRow d ∧ 4 * d.p ^ 2 < base := fun d hd =>
    ⟨row328_valid d (hsub_rows.subset hd), of_decide_eq_true ((List.all_eq_true.mp hall) d hd)⟩
  have hlen : 2 ≤ (ds.filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    let k := n - base
    have hbk : base + k = n := by omega
    have hm := mask328_bit (show k < width by omega) hw (by rw [hbk]; exact h03) (by rw [hbk]; exact hgt) (by rw [hbk]; exact hp4)
    have hk := step2_keeps base k (by omega) ds hvalid (mask328 base width) (mask328 base width) 0
      (fun _ => hm) (fun _ => hm) (by rw [zero_add, hbk]; omega)
    dsimp only [ds] at hk
    dsimp only at hzero
    rw [hzero] at hk
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk)
  exact exists_two_of_hitList (rows328_nodup.sublist (hsub_rows.map SieveRow.p))
    (fun d hd => (hvalid d hd).1) hlen

private lemma high328_apply {n : ℕ} (hlo : 131072 ≤ n) (hhi : n < 1073741824)
    (h03 : n % 4 = 0 ∨ n % 4 = 3)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4) :
    ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < n ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) ∧
      (q.Prime ∧ q ≠ 2 ∧ 4 * q ^ 2 < n ∧ ∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) := by
  let j := n / 131072
  let k := n % 131072
  have hk : k < 131072 := Nat.mod_lt _ (by decide)
  have hjk : j * 131072 + k = n := by dsimp [j, k]; omega
  have hj0 : 0 < j := by dsimp [j]; omega
  have hj : j < 8192 := by dsimp [j]; omega
  let base := j * 131072
  have hm : (mask328 base 131072).testBit k = true :=
    mask328_bit hk (le_refl _) (by rw [hjk]; exact h03) (by rw [hjk]; omega) (by rw [hjk]; exact hp4)
  have hchunk := high328_cert ⟨j / 64, by omega⟩
  dsimp only [chunk328] at hchunk
  have hmem : j % 64 ∈ List.range 64 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hall := (List.all_eq_true.mp hchunk) (j % 64) hmem
  have hjeq : j / 64 * 64 + j % 64 = j := by omega
  rw [hjeq, if_neg (show j ≠ 0 by omega), beq_iff_eq] at hall
  have hzero : step2 base (tiledRows (rows328.drop 3)) (mask328 base 131072) (mask328 base 131072) = 0 := hall
  have hsub_rows : List.Sublist (rows328.drop 3) rows328 := List.drop_sublist 3 rows328
  have hvalid : ∀ d ∈ rows328.drop 3, ValidRow d ∧ 4 * d.p ^ 2 < base := by
    intro d hd
    have h4 := of_decide_eq_true ((List.all_eq_true.mp rows328_lt131072) d (hsub_rows.subset hd))
    exact ⟨row328_valid d (hsub_rows.subset hd), by dsimp [base]; omega⟩
  have hlen : 2 ≤ ((rows328.drop 3).filter fun d => decide (4 * d.p ^ 2 < n) && !(d.mask.testBit (n % d.p))).length := by
    by_contra! hlt
    have hk' := step2_keeps base k hk (rows328.drop 3) hvalid (mask328 base 131072) (mask328 base 131072) 0
      (fun _ => hm) (fun _ => hm) (by rw [zero_add, hjk]; omega)
    rw [hzero] at hk'
    exact Bool.noConfusion ((Nat.zero_testBit _).symm.trans hk')
  exact exists_two_of_hitList (rows328_nodup.sublist (hsub_rows.map SieveRow.p))
    (fun d hd => (hvalid d hd).1) hlen

-- Reduced binary quadratic forms predicate matching OMA.S_oeis_a328825.reducedForms
private def redFormOK (n : ℕ) (a b c : ℤ) : Prop :=
  b ^ 2 - 4 * a * c = -(n : ℤ) ∧
  Int.gcd a (Int.gcd b c) = 1 ∧
  |b| ≤ a ∧ a ≤ c ∧
  ((|b| = a ∨ a = c) → 0 ≤ b)

private instance (n : ℕ) (a b c : ℤ) : Decidable (redFormOK n a b c) := by
  unfold redFormOK; infer_instance

private lemma redSet_finite {n : ℕ} (hn : 0 < n) {S : Set (ℤ × ℤ × ℤ)}
    (hS : ∀ f : ℤ × ℤ × ℤ, f ∈ S ↔ redFormOK n f.1 f.2.1 f.2.2) : S.Finite := by
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc 1 (n : ℤ) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc 0 ((n : ℤ) ^ 2 + n))
  refine B.finite_toSet.subset ?_
  intro ⟨a, b, c⟩ hf
  obtain ⟨hdisc, _, hba, hac, _⟩ := (hS (a, b, c)).mp hf
  dsimp only at hdisc hba hac
  have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hba
  have ha1 : 1 ≤ a := by
    by_contra! hlt
    have ha0' : a = 0 := by omega
    rw [ha0'] at hba hdisc
    have hb0 : b = 0 := abs_nonpos_iff.mp hba
    rw [hb0] at hdisc
    omega
  have ha_le : a ≤ (n : ℤ) := by
    have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp hba]
    have h2 : a ^ 2 ≤ a * c := by nlinarith
    nlinarith
  have hb_ge : -(n : ℤ) ≤ b := by linarith [(abs_le.mp hba).1]
  have hb_le : b ≤ (n : ℤ) := by linarith [(abs_le.mp hba).2]
  have hc_ge : 0 ≤ c := by omega
  have hc_le : c ≤ (n : ℤ) ^ 2 + (n : ℤ) := by
    have hb2 : b ^ 2 ≤ (n : ℤ) ^ 2 := by nlinarith
    nlinarith
  simp only [B, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨ha1, ha_le⟩, ⟨hb_ge, hb_le⟩, ⟨hc_ge, hc_le⟩⟩

private structure FourFormWit where
  n : ℕ
  a1 : ℤ
  b1 : ℤ
  c1 : ℤ
  a2 : ℤ
  b2 : ℤ
  c2 : ℤ
  a3 : ℤ
  b3 : ℤ
  c3 : ℤ
  a4 : ℤ
  b4 : ℤ
  c4 : ℤ
  deriving DecidableEq

private def fourFormOK (w : FourFormWit) : Prop :=
  redFormOK w.n w.a1 w.b1 w.c1 ∧
  redFormOK w.n w.a2 w.b2 w.c2 ∧
  redFormOK w.n w.a3 w.b3 w.c3 ∧
  redFormOK w.n w.a4 w.b4 w.c4 ∧
  (w.a1, w.b1, w.c1) ≠ (w.a2, w.b2, w.c2) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a1, w.b1, w.c1) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a3, w.b3, w.c3) ∧
  (w.a2, w.b2, w.c2) ≠ (w.a4, w.b4, w.c4) ∧
  (w.a3, w.b3, w.c3) ≠ (w.a4, w.b4, w.c4)

private instance (w : FourFormWit) : Decidable (fourFormOK w) := by
  unfold fourFormOK; infer_instance

private lemma ncard_ne_three_of_fourFormOK {w : FourFormWit} (hn : 0 < w.n) (h : fourFormOK w)
    {S : Set (ℤ × ℤ × ℤ)}
    (hS : ∀ f : ℤ × ℤ × ℤ, f ∈ S ↔ redFormOK w.n f.1 f.2.1 f.2.2)
    (hcard : S.ncard = 3) : False := by
  obtain ⟨h1, h2, h3, h4, d12, d13, d14, d23, d24, d34⟩ := h
  let f1 : ℤ × ℤ × ℤ := (w.a1, w.b1, w.c1)
  let f2 : ℤ × ℤ × ℤ := (w.a2, w.b2, w.c2)
  let f3 : ℤ × ℤ × ℤ := (w.a3, w.b3, w.c3)
  let f4 : ℤ × ℤ × ℤ := (w.a4, w.b4, w.c4)
  let F : Finset (ℤ × ℤ × ℤ) := {f1, f2, f3, f4}
  have hFcard : F.card = 4 := by
    simp only [F, Finset.card_insert_of_notMem, Finset.card_singleton, Finset.mem_insert,
      Finset.mem_singleton, not_or, f1, f2, f3, f4, d12, d13, d14, d23, d24, d34,
      not_false_eq_true, and_self]
  have hsub : (F : Set (ℤ × ℤ × ℤ)) ⊆ S := by
    intro f hf
    simp only [F, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hS _).mpr h1
    · exact (hS _).mpr h2
    · exact (hS _).mpr h3
    · exact (hS _).mpr h4
  have hle : 4 ≤ S.ncard := by
    calc 4 = F.card := hFcard.symm
      _ = (F : Set (ℤ × ℤ × ℤ)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ S.ncard := Set.ncard_le_ncard hsub (redSet_finite hn hS)
  omega

private def redListSmall (n : ℕ) : List (ℤ × ℤ × ℤ) :=
  (List.range 12).flatMap fun (a : ℕ) =>
    if a = 0 then [] else
    (List.range (2 * a + 1)).filterMap fun (j : ℕ) =>
      let b : ℤ := (j : ℤ) - (a : ℤ)
      let num : ℤ := b ^ 2 + (n : ℤ)
      if num % (4 * (a : ℤ)) = 0 then
        let c : ℤ := num / (4 * (a : ℤ))
        if decide (redFormOK n (a : ℤ) b c) then some ((a : ℤ), b, c) else none
      else none

private lemma mem_redListSmall {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 427) {f : ℤ × ℤ × ℤ}
    (hf : redFormOK n f.1 f.2.1 f.2.2) : f ∈ redListSmall n := by
  rcases f with ⟨a, b, c⟩
  obtain ⟨hdisc, hgcd, hba, hac, hbd⟩ := hf
  dsimp only at hdisc hgcd hba hac hbd
  have ha0 : 0 ≤ a := le_trans (abs_nonneg b) hba
  have ha1 : 1 ≤ a := by
    by_contra! hlt
    have ha0' : a = 0 := by omega
    rw [ha0'] at hba hdisc
    have hb0 : b = 0 := abs_nonpos_iff.mp hba
    rw [hb0] at hdisc
    omega
  have ha11 : a ≤ 11 := by
    have h1 : b ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp hba]
    have h2 : a ^ 2 ≤ a * c := by nlinarith
    have h3 : 3 * a ^ 2 ≤ (n : ℤ) := by nlinarith
    nlinarith
  obtain ⟨aN, rfl⟩ := Int.eq_ofNat_of_zero_le ha0
  have haN0 : aN ≠ 0 := by omega
  have haN12 : aN < 12 := by omega
  have hb_lo : -(aN : ℤ) ≤ b := (abs_le.mp hba).1
  have hb_hi : b ≤ (aN : ℤ) := (abs_le.mp hba).2
  have hj0 : 0 ≤ b + (aN : ℤ) := by omega
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hj0
  have hjlt : j < 2 * aN + 1 := by omega
  have hbeq : (j : ℤ) - (aN : ℤ) = b := by omega
  have hnum : b ^ 2 + (n : ℤ) = (4 * (aN : ℤ)) * c := by linarith
  have hmod : (b ^ 2 + (n : ℤ)) % (4 * (aN : ℤ)) = 0 := by rw [hnum]; exact Int.mul_emod_right _ _
  have hdiv : (b ^ 2 + (n : ℤ)) / (4 * (aN : ℤ)) = c := by
    rw [hnum]; exact Int.mul_ediv_cancel_left c (by omega)
  simp only [redListSmall, List.mem_flatMap, List.mem_range]
  refine ⟨aN, haN12, ?_⟩
  rw [if_neg haN0]
  rw [List.mem_filterMap]
  refine ⟨j, List.mem_range.mpr hjlt, ?_⟩
  simp only [hbeq, hmod, ↓reduceIte, hdiv, decide_eq_true_eq]
  rw [if_pos ⟨hdisc, hgcd, hba, hac, hbd⟩]

private lemma ncard_le_two_of_redListSmall {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 427)
    (hlen : (redListSmall n).length ≤ 2)
    {S : Set (ℤ × ℤ × ℤ)}
    (hS : ∀ f : ℤ × ℤ × ℤ, f ∈ S ↔ redFormOK n f.1 f.2.1 f.2.2) : S.ncard ≤ 2 := by
  classical
  have hsub : S ⊆ ((redListSmall n).toFinset : Set (ℤ × ℤ × ℤ)) := by
    intro f hf
    exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (mem_redListSmall hn0 hn ((hS f).mp hf)))
  calc S.ncard ≤ ((redListSmall n).toFinset : Set (ℤ × ℤ × ℤ)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (redListSmall n).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (redListSmall n).length := List.toFinset_card_le _
    _ ≤ 2 := hlen

private def listed25 : List ℕ := [23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379, 499, 547, 643, 652, 883, 907]

private def witsLe2 : List ℕ := [3, 4, 7, 8, 11, 12, 15, 16, 19, 20, 24, 27, 28, 32, 35, 36, 40, 43, 48, 51, 52, 60, 64, 67, 72, 75, 88, 91, 99, 100, 112, 115, 123, 147, 148, 163, 187, 232, 235, 267, 403, 427]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev witsLe2_cert :
    witsLe2.all (fun n => decide (n ≤ 427 ∧ (redListSmall n).length ≤ 2)) = true := by
  decide +kernel

private def witsGe4 : List FourFormWit := [
  ⟨39, 1, 1, 10, 2, -1, 5, 2, 1, 5, 3, 3, 4⟩,
  ⟨47, 1, 1, 12, 2, -1, 6, 2, 1, 6, 3, -1, 4⟩,
  ⟨55, 1, 1, 14, 2, -1, 7, 2, 1, 7, 4, 3, 4⟩,
  ⟨56, 1, 0, 14, 2, 0, 7, 3, -2, 5, 3, 2, 5⟩,
  ⟨63, 1, 1, 16, 2, -1, 8, 2, 1, 8, 4, 1, 4⟩,
  ⟨68, 1, 0, 17, 2, 2, 9, 3, -2, 6, 3, 2, 6⟩,
  ⟨71, 1, 1, 18, 2, -1, 9, 2, 1, 9, 3, -1, 6⟩,
  ⟨79, 1, 1, 20, 2, -1, 10, 2, 1, 10, 4, -1, 5⟩,
  ⟨80, 1, 0, 20, 3, -2, 7, 3, 2, 7, 4, 0, 5⟩,
  ⟨84, 1, 0, 21, 2, 2, 11, 3, 0, 7, 5, 4, 5⟩,
  ⟨87, 1, 1, 22, 2, -1, 11, 2, 1, 11, 3, 3, 8⟩,
  ⟨95, 1, 1, 24, 2, -1, 12, 2, 1, 12, 3, -1, 8⟩,
  ⟨96, 1, 0, 24, 3, 0, 8, 4, 4, 7, 5, 2, 5⟩,
  ⟨103, 1, 1, 26, 2, -1, 13, 2, 1, 13, 4, -3, 7⟩,
  ⟨111, 1, 1, 28, 2, -1, 14, 2, 1, 14, 3, 3, 10⟩,
  ⟨120, 1, 0, 30, 2, 0, 15, 3, 0, 10, 5, 0, 6⟩,
  ⟨127, 1, 1, 32, 2, -1, 16, 2, 1, 16, 4, -1, 8⟩,
  ⟨128, 1, 0, 32, 3, -2, 11, 3, 2, 11, 4, 4, 9⟩,
  ⟨132, 1, 0, 33, 2, 2, 17, 3, 0, 11, 6, 6, 7⟩,
  ⟨135, 1, 1, 34, 2, -1, 17, 2, 1, 17, 4, -3, 9⟩,
  ⟨136, 1, 0, 34, 2, 0, 17, 5, -2, 7, 5, 2, 7⟩,
  ⟨140, 1, 0, 35, 3, -2, 12, 3, 2, 12, 4, -2, 9⟩,
  ⟨143, 1, 1, 36, 2, -1, 18, 2, 1, 18, 3, -1, 12⟩,
  ⟨144, 1, 0, 36, 4, 0, 9, 5, -4, 8, 5, 4, 8⟩,
  ⟨151, 1, 1, 38, 2, -1, 19, 2, 1, 19, 4, -3, 10⟩,
  ⟨152, 1, 0, 38, 2, 0, 19, 3, -2, 13, 3, 2, 13⟩,
  ⟨155, 1, 1, 39, 3, -1, 13, 3, 1, 13, 5, 5, 9⟩,
  ⟨156, 1, 0, 39, 3, 0, 13, 5, -2, 8, 5, 2, 8⟩,
  ⟨159, 1, 1, 40, 2, -1, 20, 2, 1, 20, 3, 3, 14⟩,
  ⟨160, 1, 0, 40, 4, 4, 11, 5, 0, 8, 7, 6, 7⟩,
  ⟨167, 1, 1, 42, 2, -1, 21, 2, 1, 21, 3, -1, 14⟩,
  ⟨168, 1, 0, 42, 2, 0, 21, 3, 0, 14, 6, 0, 7⟩,
  ⟨171, 1, 1, 43, 5, -3, 9, 5, 3, 9, 7, 5, 7⟩,
  ⟨175, 1, 1, 44, 2, -1, 22, 2, 1, 22, 4, -1, 11⟩,
  ⟨180, 1, 0, 45, 2, 2, 23, 5, 0, 9, 7, 4, 7⟩,
  ⟨183, 1, 1, 46, 2, -1, 23, 2, 1, 23, 3, 3, 16⟩,
  ⟨184, 1, 0, 46, 2, 0, 23, 5, -4, 10, 5, 4, 10⟩,
  ⟨188, 1, 0, 47, 3, -2, 16, 3, 2, 16, 7, -6, 8⟩,
  ⟨192, 1, 0, 48, 3, 0, 16, 4, 4, 13, 7, 2, 7⟩,
  ⟨195, 1, 1, 49, 3, 3, 17, 5, 5, 11, 7, 1, 7⟩,
  ⟨196, 1, 0, 49, 2, 2, 25, 5, -2, 10, 5, 2, 10⟩,
  ⟨200, 1, 0, 50, 2, 0, 25, 3, -2, 17, 3, 2, 17⟩,
  ⟨203, 1, 1, 51, 3, -1, 17, 3, 1, 17, 7, 7, 9⟩,
  ⟨204, 1, 0, 51, 3, 0, 17, 4, -2, 13, 4, 2, 13⟩,
  ⟨207, 1, 1, 52, 2, -1, 26, 2, 1, 26, 4, -1, 13⟩,
  ⟨208, 1, 0, 52, 4, 0, 13, 7, -4, 8, 7, 4, 8⟩,
  ⟨212, 1, 0, 53, 2, 2, 27, 3, -2, 18, 3, 2, 18⟩,
  ⟨219, 1, 1, 55, 3, 3, 19, 5, -1, 11, 5, 1, 11⟩,
  ⟨220, 1, 0, 55, 5, 0, 11, 7, -2, 8, 7, 2, 8⟩,
  ⟨223, 1, 1, 56, 2, -1, 28, 2, 1, 28, 4, -1, 14⟩,
  ⟨228, 1, 0, 57, 2, 2, 29, 3, 0, 19, 6, 6, 11⟩,
  ⟨231, 1, 1, 58, 2, -1, 29, 2, 1, 29, 3, 3, 20⟩,
  ⟨240, 1, 0, 60, 3, 0, 20, 4, 0, 15, 5, 0, 12⟩,
  ⟨247, 1, 1, 62, 2, -1, 31, 2, 1, 31, 4, -3, 16⟩,
  ⟨252, 1, 0, 63, 7, 0, 9, 8, -6, 9, 8, 6, 9⟩,
  ⟨255, 1, 1, 64, 2, -1, 32, 2, 1, 32, 3, 3, 22⟩,
  ⟨256, 1, 0, 64, 4, 4, 17, 5, -2, 13, 5, 2, 13⟩,
  ⟨259, 1, 1, 65, 5, -1, 13, 5, 1, 13, 7, 7, 11⟩,
  ⟨260, 1, 0, 65, 2, 2, 33, 3, -2, 22, 3, 2, 22⟩,
  ⟨263, 1, 1, 66, 2, -1, 33, 2, 1, 33, 3, -1, 22⟩,
  ⟨275, 1, 1, 69, 3, -1, 23, 3, 1, 23, 9, 7, 9⟩,
  ⟨280, 1, 0, 70, 2, 0, 35, 5, 0, 14, 7, 0, 10⟩,
  ⟨287, 1, 1, 72, 2, -1, 36, 2, 1, 36, 3, -1, 24⟩,
  ⟨288, 1, 0, 72, 4, 4, 19, 8, 0, 9, 8, 8, 11⟩,
  ⟨291, 1, 1, 73, 3, 3, 25, 5, -3, 15, 5, 3, 15⟩,
  ⟨292, 1, 0, 73, 2, 2, 37, 7, -4, 11, 7, 4, 11⟩,
  ⟨295, 1, 1, 74, 2, -1, 37, 2, 1, 37, 4, -3, 19⟩,
  ⟨300, 1, 0, 75, 3, 0, 25, 4, -2, 19, 4, 2, 19⟩,
  ⟨303, 1, 1, 76, 2, -1, 38, 2, 1, 38, 3, 3, 26⟩,
  ⟨308, 1, 0, 77, 2, 2, 39, 3, -2, 26, 3, 2, 26⟩,
  ⟨312, 1, 0, 78, 2, 0, 39, 3, 0, 26, 6, 0, 13⟩,
  ⟨315, 1, 1, 79, 5, 5, 17, 7, 7, 13, 9, 9, 11⟩,
  ⟨316, 1, 0, 79, 5, -2, 16, 5, 2, 16, 8, -6, 11⟩,
  ⟨319, 1, 1, 80, 2, -1, 40, 2, 1, 40, 4, -1, 20⟩,
  ⟨323, 1, 1, 81, 3, -1, 27, 3, 1, 27, 9, 1, 9⟩,
  ⟨324, 1, 0, 81, 2, 2, 41, 5, -4, 17, 5, 4, 17⟩,
  ⟨327, 1, 1, 82, 2, -1, 41, 2, 1, 41, 3, 3, 28⟩,
  ⟨328, 1, 0, 82, 2, 0, 41, 7, -6, 13, 7, 6, 13⟩,
  ⟨336, 1, 0, 84, 3, 0, 28, 4, 0, 21, 5, -2, 17⟩,
  ⟨340, 1, 0, 85, 2, 2, 43, 5, 0, 17, 10, 10, 11⟩,
  ⟨343, 1, 1, 86, 2, -1, 43, 2, 1, 43, 4, -3, 22⟩,
  ⟨348, 1, 0, 87, 3, 0, 29, 7, -4, 13, 7, 4, 13⟩,
  ⟨351, 1, 1, 88, 2, -1, 44, 2, 1, 44, 4, -1, 22⟩,
  ⟨352, 1, 0, 88, 4, 4, 23, 8, 0, 11, 8, 8, 13⟩,
  ⟨355, 1, 1, 89, 5, 5, 19, 7, -3, 13, 7, 3, 13⟩,
  ⟨360, 1, 0, 90, 2, 0, 45, 5, 0, 18, 7, -2, 13⟩,
  ⟨363, 1, 1, 91, 3, 3, 31, 7, -1, 13, 7, 1, 13⟩,
  ⟨364, 1, 0, 91, 4, -2, 23, 4, 2, 23, 5, -4, 19⟩,
  ⟨367, 1, 1, 92, 2, -1, 46, 2, 1, 46, 4, -1, 23⟩,
  ⟨372, 1, 0, 93, 2, 2, 47, 3, 0, 31, 6, 6, 17⟩,
  ⟨375, 1, 1, 94, 2, -1, 47, 2, 1, 47, 3, 3, 32⟩,
  ⟨387, 1, 1, 97, 9, -3, 11, 9, 3, 11, 9, 9, 13⟩,
  ⟨388, 1, 0, 97, 2, 2, 49, 7, -2, 14, 7, 2, 14⟩,
  ⟨396, 1, 0, 99, 4, -2, 25, 4, 2, 25, 5, -2, 20⟩,
  ⟨399, 1, 1, 100, 2, -1, 50, 2, 1, 50, 3, 3, 34⟩,
  ⟨400, 1, 0, 100, 4, 0, 25, 8, -4, 13, 8, 4, 13⟩,
  ⟨408, 1, 0, 102, 2, 0, 51, 3, 0, 34, 6, 0, 17⟩,
  ⟨412, 1, 0, 103, 7, -6, 16, 7, 6, 16, 8, -2, 13⟩,
  ⟨415, 1, 1, 104, 2, -1, 52, 2, 1, 52, 4, -1, 26⟩,
  ⟨420, 1, 0, 105, 2, 2, 53, 3, 0, 35, 5, 0, 21⟩,
  ⟨423, 1, 1, 106, 2, -1, 53, 2, 1, 53, 4, -3, 27⟩,
  ⟨424, 1, 0, 106, 2, 0, 53, 5, -4, 22, 5, 4, 22⟩,
  ⟨432, 1, 0, 108, 4, 0, 27, 7, -4, 16, 7, 4, 16⟩,
  ⟨435, 1, 1, 109, 3, 3, 37, 5, 5, 23, 11, 7, 11⟩,
  ⟨436, 1, 0, 109, 2, 2, 55, 5, -2, 22, 5, 2, 22⟩,
  ⟨447, 1, 1, 112, 2, -1, 56, 2, 1, 56, 3, 3, 38⟩,
  ⟨448, 1, 0, 112, 4, 4, 29, 7, 0, 16, 11, 6, 11⟩,
  ⟨456, 1, 0, 114, 2, 0, 57, 3, 0, 38, 5, -2, 23⟩,
  ⟨459, 1, 1, 115, 5, -1, 23, 5, 1, 23, 9, -3, 13⟩,
  ⟨460, 1, 0, 115, 4, -2, 29, 4, 2, 29, 5, 0, 23⟩,
  ⟨463, 1, 1, 116, 2, -1, 58, 2, 1, 58, 4, -1, 29⟩,
  ⟨468, 1, 0, 117, 2, 2, 59, 7, -6, 18, 7, 6, 18⟩,
  ⟨471, 1, 1, 118, 2, -1, 59, 2, 1, 59, 3, 3, 40⟩,
  ⟨472, 1, 0, 118, 2, 0, 59, 7, -2, 17, 7, 2, 17⟩,
  ⟨475, 1, 1, 119, 7, -1, 17, 7, 1, 17, 11, 3, 11⟩,
  ⟨480, 1, 0, 120, 3, 0, 40, 4, 4, 31, 5, 0, 24⟩,
  ⟨483, 1, 1, 121, 3, 3, 41, 7, 7, 19, 11, 1, 11⟩,
  ⟨484, 1, 0, 121, 2, 2, 61, 5, -4, 25, 5, 4, 25⟩,
  ⟨487, 1, 1, 122, 2, -1, 61, 2, 1, 61, 4, -3, 31⟩,
  ⟨492, 1, 0, 123, 3, 0, 41, 4, -2, 31, 4, 2, 31⟩,
  ⟨495, 1, 1, 124, 2, -1, 62, 2, 1, 62, 4, -1, 31⟩,
  ⟨504, 1, 0, 126, 2, 0, 63, 5, -4, 26, 5, 4, 26⟩,
  ⟨507, 1, 1, 127, 3, 3, 43, 7, -5, 19, 7, 5, 19⟩,
  ⟨508, 1, 0, 127, 8, -6, 17, 8, 6, 17, 11, -8, 13⟩,
  ⟨511, 1, 1, 128, 2, -1, 64, 2, 1, 64, 4, -1, 32⟩,
  ⟨520, 1, 0, 130, 2, 0, 65, 5, 0, 26, 10, 0, 13⟩,
  ⟨528, 1, 0, 132, 3, 0, 44, 4, 0, 33, 7, -2, 19⟩,
  ⟨532, 1, 0, 133, 2, 2, 67, 7, 0, 19, 13, 12, 13⟩,
  ⟨540, 1, 0, 135, 5, 0, 27, 8, -2, 17, 8, 2, 17⟩,
  ⟨543, 1, 1, 136, 2, -1, 68, 2, 1, 68, 3, 3, 46⟩,
  ⟨555, 1, 1, 139, 3, 3, 47, 5, 5, 29, 13, 11, 13⟩,
  ⟨564, 1, 0, 141, 2, 2, 71, 3, 0, 47, 5, -4, 29⟩,
  ⟨567, 1, 1, 142, 2, -1, 71, 2, 1, 71, 4, -3, 36⟩,
  ⟨568, 1, 0, 142, 2, 0, 71, 11, -2, 13, 11, 2, 13⟩,
  ⟨576, 1, 0, 144, 4, 4, 37, 5, -2, 29, 5, 2, 29⟩,
  ⟨583, 1, 1, 146, 2, -1, 73, 2, 1, 73, 4, -3, 37⟩,
  ⟨588, 1, 0, 147, 3, 0, 49, 4, -2, 37, 4, 2, 37⟩,
  ⟨592, 1, 0, 148, 4, 0, 37, 8, -4, 19, 8, 4, 19⟩,
  ⟨595, 1, 1, 149, 5, 5, 31, 7, 7, 23, 13, 9, 13⟩,
  ⟨603, 1, 1, 151, 9, -3, 17, 9, 3, 17, 9, 9, 19⟩,
  ⟨616, 1, 0, 154, 2, 0, 77, 5, -2, 31, 5, 2, 31⟩,
  ⟨627, 1, 1, 157, 3, 3, 53, 11, 11, 17, 13, 7, 13⟩,
  ⟨628, 1, 0, 157, 2, 2, 79, 7, -4, 23, 7, 4, 23⟩,
  ⟨631, 1, 1, 158, 2, -1, 79, 2, 1, 79, 4, -3, 40⟩,
  ⟨639, 1, 1, 160, 2, -1, 80, 2, 1, 80, 4, -1, 40⟩,
  ⟨648, 1, 0, 162, 2, 0, 81, 9, -6, 19, 9, 6, 19⟩,
  ⟨655, 1, 1, 164, 2, -1, 82, 2, 1, 82, 4, -1, 41⟩,
  ⟨660, 1, 0, 165, 2, 2, 83, 3, 0, 55, 5, 0, 33⟩,
  ⟨663, 1, 1, 166, 2, -1, 83, 2, 1, 83, 3, 3, 56⟩,
  ⟨667, 1, 1, 167, 11, -9, 17, 11, 9, 17, 13, 3, 13⟩,
  ⟨672, 1, 0, 168, 3, 0, 56, 4, 4, 43, 7, 0, 24⟩,
  ⟨675, 1, 1, 169, 7, -5, 25, 7, 5, 25, 9, -3, 19⟩,
  ⟨676, 1, 0, 169, 2, 2, 85, 5, -2, 34, 5, 2, 34⟩,
  ⟨687, 1, 1, 172, 2, -1, 86, 2, 1, 86, 3, 3, 58⟩,
  ⟨700, 1, 0, 175, 7, 0, 25, 8, -6, 23, 8, 6, 23⟩,
  ⟨708, 1, 0, 177, 2, 2, 89, 3, 0, 59, 6, 6, 31⟩,
  ⟨715, 1, 1, 179, 5, 5, 37, 11, 11, 19, 13, 13, 17⟩,
  ⟨720, 1, 0, 180, 4, 0, 45, 5, 0, 36, 7, -6, 27⟩,
  ⟨723, 1, 1, 181, 3, 3, 61, 11, -5, 17, 11, 5, 17⟩,
  ⟨735, 1, 1, 184, 2, -1, 92, 2, 1, 92, 3, 3, 62⟩,
  ⟨748, 1, 0, 187, 4, -2, 47, 4, 2, 47, 7, -6, 28⟩,
  ⟨760, 1, 0, 190, 2, 0, 95, 5, 0, 38, 10, 0, 19⟩,
  ⟨763, 1, 1, 191, 7, 7, 29, 13, -11, 17, 13, 11, 17⟩,
  ⟨772, 1, 0, 193, 2, 2, 97, 11, -8, 19, 11, 8, 19⟩,
  ⟨775, 1, 1, 194, 2, -1, 97, 2, 1, 97, 4, -3, 49⟩,
  ⟨792, 1, 0, 198, 2, 0, 99, 9, -6, 23, 9, 0, 22⟩,
  ⟨795, 1, 1, 199, 3, 3, 67, 5, 5, 41, 15, 15, 17⟩,
  ⟨807, 1, 1, 202, 2, -1, 101, 2, 1, 101, 3, 3, 68⟩,
  ⟨808, 1, 0, 202, 2, 0, 101, 7, -2, 29, 7, 2, 29⟩,
  ⟨819, 1, 1, 205, 5, -1, 41, 5, 1, 41, 7, 7, 31⟩,
  ⟨823, 1, 1, 206, 2, -1, 103, 2, 1, 103, 4, -3, 52⟩,
  ⟨828, 1, 0, 207, 8, -6, 27, 8, 6, 27, 9, 0, 23⟩,
  ⟨840, 1, 0, 210, 2, 0, 105, 3, 0, 70, 5, 0, 42⟩,
  ⟨847, 1, 1, 212, 2, -1, 106, 2, 1, 106, 4, -1, 53⟩,
  ⟨852, 1, 0, 213, 2, 2, 107, 3, 0, 71, 6, 6, 37⟩,
  ⟨856, 1, 0, 214, 2, 0, 107, 5, -2, 43, 5, 2, 43⟩,
  ⟨891, 1, 1, 223, 5, -3, 45, 5, 3, 45, 9, -3, 25⟩,
  ⟨892, 1, 0, 223, 7, -2, 32, 7, 2, 32, 8, -6, 29⟩,
  ⟨895, 1, 1, 224, 2, -1, 112, 2, 1, 112, 4, -1, 56⟩,
  ⟨900, 1, 0, 225, 2, 2, 113, 9, -6, 26, 9, 0, 25⟩,
  ⟨903, 1, 1, 226, 2, -1, 113, 2, 1, 113, 3, 3, 76⟩,
  ⟨912, 1, 0, 228, 3, 0, 76, 4, 0, 57, 8, -4, 29⟩,
  ⟨928, 1, 0, 232, 4, 4, 59, 8, 0, 29, 8, 8, 31⟩,
  ⟨940, 1, 0, 235, 4, -2, 59, 4, 2, 59, 5, 0, 47⟩,
  ⟨955, 1, 1, 239, 5, 5, 49, 7, -5, 35, 7, 5, 35⟩,
  ⟨960, 1, 0, 240, 3, 0, 80, 4, 4, 61, 5, 0, 48⟩,
  ⟨967, 1, 1, 242, 2, -1, 121, 2, 1, 121, 4, -3, 61⟩,
  ⟨975, 1, 1, 244, 2, -1, 122, 2, 1, 122, 3, 3, 82⟩,
  ⟨988, 1, 0, 247, 8, -2, 31, 8, 2, 31, 13, 0, 19⟩,
  ⟨1003, 1, 1, 251, 11, -3, 23, 11, 3, 23, 17, 17, 19⟩,
  ⟨1008, 1, 0, 252, 4, 0, 63, 7, 0, 36, 9, -6, 29⟩,
  ⟨1012, 1, 0, 253, 2, 2, 127, 11, 0, 23, 17, 12, 17⟩,
  ⟨1015, 1, 1, 254, 2, -1, 127, 2, 1, 127, 4, -3, 64⟩,
  ⟨1023, 1, 1, 256, 2, -1, 128, 2, 1, 128, 3, 3, 86⟩,
  ⟨1027, 1, 1, 257, 7, -3, 37, 7, 3, 37, 13, 13, 23⟩,
  ⟨1032, 1, 0, 258, 2, 0, 129, 3, 0, 86, 6, 0, 43⟩,
  ⟨1035, 1, 1, 259, 5, 5, 53, 7, -1, 37, 7, 1, 37⟩,
  ⟨1047, 1, 1, 262, 2, -1, 131, 2, 1, 131, 3, 3, 88⟩,
  ⟨1048, 1, 0, 262, 2, 0, 131, 7, -4, 38, 7, 4, 38⟩,
  ⟨1059, 1, 1, 265, 3, 3, 89, 5, -1, 53, 5, 1, 53⟩,
  ⟨1060, 1, 0, 265, 2, 2, 133, 5, 0, 53, 7, -2, 38⟩,
  ⟨1068, 1, 0, 267, 3, 0, 89, 4, -2, 67, 4, 2, 67⟩,
  ⟨1071, 1, 1, 268, 2, -1, 134, 2, 1, 134, 4, -1, 67⟩,
  ⟨1072, 1, 0, 268, 4, 0, 67, 16, -12, 19, 16, -4, 17⟩,
  ⟨1087, 1, 1, 272, 2, -1, 136, 2, 1, 136, 4, -1, 68⟩,
  ⟨1092, 1, 0, 273, 2, 2, 137, 3, 0, 91, 6, 6, 47⟩,
  ⟨1107, 1, 1, 277, 9, -3, 31, 9, 3, 31, 11, -9, 27⟩,
  ⟨1120, 1, 0, 280, 4, 4, 71, 5, 0, 56, 7, 0, 40⟩,
  ⟨1123, 1, 1, 281, 7, -5, 41, 7, 5, 41, 17, -13, 19⟩,
  ⟨1131, 1, 1, 283, 3, 3, 95, 5, -3, 57, 5, 3, 57⟩,
  ⟨1152, 1, 0, 288, 4, 4, 73, 9, 0, 32, 11, -6, 27⟩,
  ⟨1155, 1, 1, 289, 3, 3, 97, 5, 5, 59, 7, 7, 43⟩,
  ⟨1159, 1, 1, 290, 2, -1, 145, 2, 1, 145, 4, -3, 73⟩,
  ⟨1180, 1, 0, 295, 5, 0, 59, 8, -2, 37, 8, 2, 37⟩,
  ⟨1183, 1, 1, 296, 2, -1, 148, 2, 1, 148, 4, -1, 74⟩,
  ⟨1204, 1, 0, 301, 2, 2, 151, 5, -4, 61, 5, 4, 61⟩,
  ⟨1215, 1, 1, 304, 2, -1, 152, 2, 1, 152, 4, -1, 76⟩,
  ⟨1227, 1, 1, 307, 3, 3, 103, 11, -7, 29, 11, 7, 29⟩,
  ⟨1243, 1, 1, 311, 11, 11, 31, 17, -7, 19, 17, 7, 19⟩,
  ⟨1248, 1, 0, 312, 3, 0, 104, 4, 4, 79, 8, 0, 39⟩,
  ⟨1255, 1, 1, 314, 2, -1, 157, 2, 1, 157, 4, -3, 79⟩,
  ⟨1263, 1, 1, 316, 2, -1, 158, 2, 1, 158, 3, 3, 106⟩,
  ⟨1287, 1, 1, 322, 2, -1, 161, 2, 1, 161, 4, -3, 81⟩,
  ⟨1303, 1, 1, 326, 2, -1, 163, 2, 1, 163, 4, -3, 82⟩,
  ⟨1320, 1, 0, 330, 2, 0, 165, 3, 0, 110, 5, 0, 66⟩,
  ⟨1323, 1, 1, 331, 9, -3, 37, 9, 3, 37, 13, -9, 27⟩,
  ⟨1332, 1, 0, 333, 2, 2, 167, 9, -6, 38, 9, 0, 37⟩,
  ⟨1360, 1, 0, 340, 4, 0, 85, 5, 0, 68, 8, -4, 43⟩,
  ⟨1372, 1, 0, 343, 8, -2, 43, 8, 2, 43, 11, -6, 32⟩,
  ⟨1380, 1, 0, 345, 2, 2, 173, 3, 0, 115, 5, 0, 69⟩,
  ⟨1383, 1, 1, 346, 2, -1, 173, 2, 1, 173, 3, 3, 116⟩,
  ⟨1387, 1, 1, 347, 13, -11, 29, 13, 11, 29, 19, 19, 23⟩,
  ⟨1408, 1, 0, 352, 4, 4, 89, 11, 0, 32, 13, -10, 29⟩,
  ⟨1411, 1, 1, 353, 5, -3, 71, 5, 3, 71, 17, 17, 25⟩,
  ⟨1423, 1, 1, 356, 2, -1, 178, 2, 1, 178, 4, -1, 89⟩,
  ⟨1428, 1, 0, 357, 2, 2, 179, 3, 0, 119, 6, 6, 61⟩,
  ⟨1435, 1, 1, 359, 5, 5, 73, 7, 7, 53, 19, 3, 19⟩,
  ⟨1467, 1, 1, 367, 9, -3, 41, 9, 3, 41, 9, 9, 43⟩,
  ⟨1488, 1, 0, 372, 3, 0, 124, 4, 0, 93, 8, -4, 47⟩,
  ⟨1507, 1, 1, 377, 11, 11, 37, 13, -1, 29, 13, 1, 29⟩,
  ⟨1527, 1, 1, 382, 2, -1, 191, 2, 1, 191, 3, 3, 128⟩,
  ⟨1540, 1, 0, 385, 2, 2, 193, 5, 0, 77, 7, 0, 55⟩,
  ⟨1555, 1, 1, 389, 5, 5, 79, 17, -3, 23, 17, 3, 23⟩,
  ⟨1567, 1, 1, 392, 2, -1, 196, 2, 1, 196, 4, -1, 98⟩,
  ⟨1575, 1, 1, 394, 2, -1, 197, 2, 1, 197, 4, -3, 99⟩,
  ⟨1584, 1, 0, 396, 4, 0, 99, 5, -4, 80, 5, 4, 80⟩,
  ⟨1588, 1, 0, 397, 2, 2, 199, 7, -6, 58, 7, 6, 58⟩,
  ⟨1612, 1, 0, 403, 4, -2, 101, 4, 2, 101, 11, -4, 37⟩,
  ⟨1620, 1, 0, 405, 2, 2, 203, 5, 0, 81, 7, -2, 58⟩,
  ⟨1632, 1, 0, 408, 3, 0, 136, 4, 4, 103, 8, 0, 51⟩,
  ⟨1659, 1, 1, 415, 3, 3, 139, 5, -1, 83, 5, 1, 83⟩,
  ⟨1672, 1, 0, 418, 2, 0, 209, 7, -6, 61, 7, 6, 61⟩,
  ⟨1683, 1, 1, 421, 7, -5, 61, 7, 5, 61, 9, -3, 47⟩,
  ⟨1695, 1, 1, 424, 2, -1, 212, 2, 1, 212, 3, 3, 142⟩,
  ⟨1708, 1, 0, 427, 4, -2, 107, 4, 2, 107, 7, 0, 61⟩,
  ⟨1740, 1, 0, 435, 3, 0, 145, 4, -2, 109, 4, 2, 109⟩,
  ⟨1768, 1, 0, 442, 2, 0, 221, 11, -6, 41, 11, 6, 41⟩,
  ⟨1792, 1, 0, 448, 4, 4, 113, 7, 0, 64, 11, -10, 43⟩,
  ⟨1807, 1, 1, 452, 2, -1, 226, 2, 1, 226, 4, -1, 113⟩,
  ⟨1831, 1, 1, 458, 2, -1, 229, 2, 1, 229, 4, -3, 115⟩,
  ⟨1848, 1, 0, 462, 2, 0, 231, 3, 0, 154, 6, 0, 77⟩,
  ⟨1852, 1, 0, 463, 8, -6, 59, 8, 6, 59, 16, -2, 29⟩,
  ⟨1863, 1, 1, 466, 2, -1, 233, 2, 1, 233, 4, -3, 117⟩,
  ⟨1887, 1, 1, 472, 2, -1, 236, 2, 1, 236, 3, 3, 158⟩,
  ⟨1948, 1, 0, 487, 8, -2, 61, 8, 2, 61, 16, -6, 31⟩,
  ⟨1983, 1, 1, 496, 2, -1, 248, 2, 1, 248, 3, 3, 166⟩,
  ⟨1992, 1, 0, 498, 2, 0, 249, 3, 0, 166, 6, 0, 83⟩,
  ⟨1995, 1, 1, 499, 3, 3, 167, 5, 5, 101, 7, 7, 73⟩,
  ⟨1996, 1, 0, 499, 4, -2, 125, 4, 2, 125, 5, -2, 100⟩,
  ⟨2020, 1, 0, 505, 2, 2, 253, 5, 0, 101, 10, 10, 53⟩,
  ⟨2023, 1, 1, 506, 2, -1, 253, 2, 1, 253, 4, -3, 127⟩,
  ⟨2052, 1, 0, 513, 2, 2, 257, 9, -6, 58, 9, 6, 58⟩,
  ⟨2080, 1, 0, 520, 4, 4, 131, 5, 0, 104, 8, 0, 65⟩,
  ⟨2088, 1, 0, 522, 2, 0, 261, 9, -6, 59, 9, 0, 58⟩,
  ⟨2095, 1, 1, 524, 2, -1, 262, 2, 1, 262, 4, -1, 131⟩,
  ⟨2115, 1, 1, 529, 5, 5, 107, 9, -3, 59, 9, 3, 59⟩,
  ⟨2128, 1, 0, 532, 4, 0, 133, 7, 0, 76, 8, -4, 67⟩,
  ⟨2139, 1, 1, 535, 3, 3, 179, 5, -1, 107, 5, 1, 107⟩,
  ⟨2220, 1, 0, 555, 3, 0, 185, 4, -2, 139, 4, 2, 139⟩,
  ⟨2247, 1, 1, 562, 2, -1, 281, 2, 1, 281, 3, 3, 188⟩,
  ⟨2332, 1, 0, 583, 8, -2, 73, 8, 2, 73, 11, 0, 53⟩,
  ⟨2335, 1, 1, 584, 2, -1, 292, 2, 1, 292, 4, -1, 146⟩,
  ⟨2392, 1, 0, 598, 2, 0, 299, 7, -4, 86, 7, 4, 86⟩,
  ⟨2403, 1, 1, 601, 9, -3, 67, 9, 3, 67, 23, -9, 27⟩,
  ⟨2424, 1, 0, 606, 2, 0, 303, 3, 0, 202, 5, -4, 122⟩,
  ⟨2451, 1, 1, 613, 3, 3, 205, 5, -3, 123, 5, 3, 123⟩,
  ⟨2475, 1, 1, 619, 9, 9, 71, 11, 11, 59, 23, -3, 27⟩,
  ⟨2487, 1, 1, 622, 2, -1, 311, 2, 1, 311, 3, 3, 208⟩,
  ⟨2607, 1, 1, 652, 2, -1, 326, 2, 1, 326, 3, 3, 218⟩,
  ⟨2608, 1, 0, 652, 4, 0, 163, 16, -12, 43, 16, -4, 41⟩,
  ⟨2647, 1, 1, 662, 2, -1, 331, 2, 1, 331, 4, -3, 166⟩,
  ⟨2715, 1, 1, 679, 3, 3, 227, 5, 5, 137, 7, -1, 97⟩,
  ⟨2743, 1, 1, 686, 2, -1, 343, 2, 1, 343, 4, -3, 172⟩,
  ⟨2808, 1, 0, 702, 2, 0, 351, 9, -6, 79, 9, 6, 79⟩,
  ⟨2832, 1, 0, 708, 3, 0, 236, 4, 0, 177, 8, -4, 89⟩,
  ⟨2907, 1, 1, 727, 9, 9, 83, 17, 17, 47, 19, 19, 43⟩,
  ⟨2968, 1, 0, 742, 2, 0, 371, 7, 0, 106, 13, -10, 59⟩,
  ⟨2992, 1, 0, 748, 4, 0, 187, 7, -2, 107, 7, 2, 107⟩,
  ⟨3003, 1, 1, 751, 3, 3, 251, 7, 7, 109, 11, 11, 71⟩,
  ⟨3040, 1, 0, 760, 4, 4, 191, 5, 0, 152, 8, 0, 95⟩,
  ⟨3060, 1, 0, 765, 2, 2, 383, 5, 0, 153, 9, -6, 86⟩,
  ⟨3063, 1, 1, 766, 2, -1, 383, 2, 1, 383, 3, 3, 256⟩,
  ⟨3180, 1, 0, 795, 3, 0, 265, 4, -2, 199, 4, 2, 199⟩,
  ⟨3235, 1, 1, 809, 5, 5, 163, 23, -13, 37, 23, 13, 37⟩,
  ⟨3292, 1, 0, 823, 8, -2, 103, 8, 2, 103, 13, -6, 64⟩,
  ⟨3312, 1, 0, 828, 4, 0, 207, 9, 0, 92, 13, -4, 64⟩,
  ⟨3315, 1, 1, 829, 3, 3, 277, 5, 5, 167, 13, 13, 67⟩,
  ⟨3348, 1, 0, 837, 2, 2, 419, 9, -6, 94, 9, 6, 94⟩,
  ⟨3360, 1, 0, 840, 3, 0, 280, 4, 4, 211, 5, 0, 168⟩,
  ⟨3367, 1, 1, 842, 2, -1, 421, 2, 1, 421, 4, -3, 211⟩,
  ⟨3463, 1, 1, 866, 2, -1, 433, 2, 1, 433, 4, -3, 217⟩,
  ⟨3543, 1, 1, 886, 2, -1, 443, 2, 1, 443, 3, 3, 296⟩,
  ⟨3567, 1, 1, 892, 2, -1, 446, 2, 1, 446, 3, 3, 298⟩,
  ⟨3627, 1, 1, 907, 9, -3, 101, 9, 3, 101, 9, 9, 103⟩,
  ⟨3672, 1, 0, 918, 2, 0, 459, 9, -6, 103, 9, 6, 103⟩,
  ⟨3712, 1, 0, 928, 4, 4, 233, 16, -8, 59, 16, 8, 59⟩,
  ⟨3820, 1, 0, 955, 4, -2, 239, 4, 2, 239, 5, 0, 191⟩,
  ⟨3843, 1, 1, 961, 7, 7, 139, 9, -3, 107, 9, 3, 107⟩,
  ⟨3900, 1, 0, 975, 3, 0, 325, 8, -6, 123, 8, 6, 123⟩,
  ⟨4015, 1, 1, 1004, 2, -1, 502, 2, 1, 502, 4, -1, 251⟩,
  ⟨4048, 1, 0, 1012, 4, 0, 253, 8, -4, 127, 8, 4, 127⟩,
  ⟨4075, 1, 1, 1019, 25, -15, 43, 25, -5, 41, 25, 5, 41⟩,
  ⟨4348, 1, 0, 1087, 8, -6, 137, 8, 6, 137, 16, -14, 71⟩,
  ⟨4447, 1, 1, 1112, 2, -1, 556, 2, 1, 556, 4, -1, 278⟩,
  ⟨4503, 1, 1, 1126, 2, -1, 563, 2, 1, 563, 3, 3, 376⟩,
  ⟨4788, 1, 0, 1197, 2, 2, 599, 7, 0, 171, 9, -6, 134⟩,
  ⟨4855, 1, 1, 1214, 2, -1, 607, 2, 1, 607, 4, -3, 304⟩,
  ⟨5020, 1, 0, 1255, 5, 0, 251, 8, -2, 157, 8, 2, 157⟩,
  ⟨5247, 1, 1, 1312, 2, -1, 656, 2, 1, 656, 4, -1, 328⟩,
  ⟨5280, 1, 0, 1320, 3, 0, 440, 4, 4, 331, 5, 0, 264⟩,
  ⟨5383, 1, 1, 1346, 2, -1, 673, 2, 1, 673, 4, -3, 337⟩,
  ⟨5460, 1, 0, 1365, 2, 2, 683, 3, 0, 455, 5, 0, 273⟩,
  ⟨5647, 1, 1, 1412, 2, -1, 706, 2, 1, 706, 4, -1, 353⟩,
  ⟨5692, 1, 0, 1423, 8, -6, 179, 8, 6, 179, 16, -2, 89⟩,
  ⟨5740, 1, 0, 1435, 4, -2, 359, 4, 2, 359, 5, 0, 287⟩,
  ⟨5868, 1, 0, 1467, 4, -2, 367, 4, 2, 367, 9, -6, 164⟩,
  ⟨6108, 1, 0, 1527, 3, 0, 509, 8, -2, 191, 8, 2, 191⟩,
  ⟨6127, 1, 1, 1532, 2, -1, 766, 2, 1, 766, 4, -1, 383⟩,
  ⟨6295, 1, 1, 1574, 2, -1, 787, 2, 1, 787, 4, -3, 394⟩,
  ⟨6372, 1, 0, 1593, 2, 2, 797, 9, -6, 178, 9, 6, 178⟩,
  ⟨6840, 1, 0, 1710, 2, 0, 855, 5, 0, 342, 9, -6, 191⟩,
  ⟨7392, 1, 0, 1848, 3, 0, 616, 4, 4, 463, 7, 0, 264⟩,
  ⟨8367, 1, 1, 2092, 2, -1, 1046, 2, 1, 1046, 3, 3, 698⟩,
  ⟨9087, 1, 1, 2272, 2, -1, 1136, 2, 1, 1136, 3, 3, 758⟩,
  ⟨9108, 1, 0, 2277, 2, 2, 1139, 9, -6, 254, 9, 0, 253⟩,
  ⟨9367, 1, 1, 2342, 2, -1, 1171, 2, 1, 1171, 4, -3, 586⟩,
  ⟨12252, 1, 0, 3063, 3, 0, 1021, 8, -2, 383, 8, 2, 383⟩
]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev witsGe4_cert : witsGe4.all (fun w => decide (fourFormOK w)) = true := by
  decide +kernel

private def lowOK328Bool (ge4Ns : List ℕ) (n : ℕ) : Bool :=
  decide (n = 0) || (decide (n % 4 ≠ 0) && decide (n % 4 ≠ 3)) ||
  listed25.any (fun m => m == n) ||
  (rows328.take 3).any (fun d => decide (4 * d.p ^ 4 < n) && !(d.mask.testBit (n % d.p))) ||
  hitAtLeast n 2 (rows328.take 15) ||
  witsLe2.any (fun m => m == n) ||
  ge4Ns.any (fun m => m == n)

private def lowChunk328 (b : ℕ) : Bool :=
  let ge4Ns := witsGe4.map FourFormWit.n
  (List.range 512).all fun k => lowOK328Bool ge4Ns (b * 512 + k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private abbrev low328_cert (b : Fin 24) : lowChunk328 b.val = true := by
  fin_cases b <;> decide +kernel

theorem small_328_mem {n : ℕ} (hn0 : 0 < n) (hlt : n < 1073741824)
    (h03 : n % 4 = 0 ∨ n % 4 = 3)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4)
    (hone : ∀ p q : ℕ,
      p.Prime → p ≠ 2 → 4 * p ^ 2 < n →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) →
      q.Prime → q ≠ 2 → 4 * q ^ 2 < n →
      (∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) → p = q)
    {S : Set (ℤ × ℤ × ℤ)}
    (hS : ∀ f : ℤ × ℤ × ℤ, f ∈ S ↔
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(n : ℤ) ∧
      Int.gcd f.1 (Int.gcd f.2.1 f.2.2) = 1 ∧
      |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧
      ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1))
    (hcard : S.ncard = 3) :
    n ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211, 243, 268, 283, 307, 331, 379,
      499, 547, 643, 652, 883, 907} : Finset ℕ) := by
  have hno2 : ¬ ∃ p q : ℕ, p ≠ q ∧
      (p.Prime ∧ p ≠ 2 ∧ 4 * p ^ 2 < n ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) ∧
      (q.Prime ∧ q ≠ 2 ∧ 4 * q ^ 2 < n ∧ ∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) := by
    rintro ⟨p, q, hne, ⟨hp, hpo, hp2, hpt⟩, ⟨hq, hqo, hq2, hqt⟩⟩
    exact hne (hone p q hp hpo hp2 hpt hq hqo hq2 hqt)
  by_cases hlow : n < 12288
  · have hchunk := low328_cert ⟨n / 512, by omega⟩
    dsimp only [lowChunk328] at hchunk
    have hc := (List.all_eq_true.mp hchunk) (n % 512) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    rw [show n / 512 * 512 + n % 512 = n by omega] at hc
    dsimp only [lowOK328Bool] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with (((((hz | hne) | hlist) | hp4hit) | h2hit) | hle2) | hge4
    · omega
    · rcases h03 with h | h <;> first | exact absurd h hne.1 | exact absurd h hne.2
    · obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hlist
      have heq' : m = n := beq_iff_eq.mp heq
      subst heq'
      have hfin : ∀ x ∈ listed25, x ∈ ({23, 31, 44, 59, 76, 83, 92, 107, 108, 124, 139, 172, 211,
          243, 268, 283, 307, 331, 379, 499, 547, 643, 652, 883, 907} : Finset ℕ) := by decide
      exact hfin m hm
    · obtain ⟨d, hd, hcond⟩ := List.any_eq_true.mp hp4hit
      have hcond' : 4 * d.p ^ 4 < n ∧ d.mask.testBit (n % d.p) = false := by simpa using hcond
      obtain ⟨hp, ho, ht⟩ := int_split_of_bit (row328_valid d (List.mem_of_mem_take hd)) hcond'.2
      have := hp4 d.p hp ho ht
      omega
    · exact absurd (exists_two_of_hitList (rows328_nodup.sublist ((List.take_sublist 15 rows328).map SieveRow.p))
        (fun d hd => row328_valid d (List.mem_of_mem_take hd)) (hitAtLeast_le_filter n 2 _ h2hit)) hno2
    · obtain ⟨m, hm, heq⟩ := List.any_eq_true.mp hle2
      have heq' : m = n := beq_iff_eq.mp heq
      subst heq'
      have hok := of_decide_eq_true ((List.all_eq_true.mp witsLe2_cert) m hm)
      have hle := ncard_le_two_of_redListSmall hn0 hok.1 hok.2 hS
      omega
    · obtain ⟨w_n, hwn, heq⟩ := List.any_eq_true.mp hge4
      have heq' : w_n = n := beq_iff_eq.mp heq
      subst heq'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hwn
      exact absurd (ncard_ne_three_of_fourFormOK hn0
        (of_decide_eq_true ((List.all_eq_true.mp witsGe4_cert) w hw)) hS hcard) id
  · by_cases hmid : n < 131072
    · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := bands328_cert
      by_cases h1 : n < 14000
      · exact absurd (band2_apply b1 (by omega) h1 (by omega) h03 hp4) hno2
      by_cases h2 : n < 15000
      · exact absurd (band2_apply b2 (by omega) h2 (by omega) h03 hp4) hno2
      by_cases h3 : n < 20000
      · exact absurd (band2_apply b3 (by omega) h3 (by omega) h03 hp4) hno2
      by_cases h4 : n < 35000
      · exact absurd (band2_apply b4 (by omega) h4 (by omega) h03 hp4) hno2
      by_cases h5 : n < 65000
      · exact absurd (band2_apply b5 (by omega) h5 (by omega) h03 hp4) hno2
      exact absurd (band2_apply b6 (by omega) hmid (by omega) h03 hp4) hno2
    · exact absurd (high328_apply (by omega) hlt h03 hp4) hno2

end A328825SmallSieve

namespace A004432Spacing

open Real Finset MeasureTheory

private abbrev deriv_weight {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => log t/t) ((1-log x)/x^2) x := by
  simpa only [inv_mul_cancel₀ hx.ne',mul_one] using
    (Real.hasDerivAt_log hx.ne').fun_div (hasDerivAt_id' x) hx.ne'

/-- Abel summation for an affine majorant of the number of primes.
The lower endpoint a need not be integral. -/
abbrev affine_weight_bound (v : ℕ → ℝ) (hv : ∀ p, 0 ≤ v p) {a b A B : ℝ}
    (ha : exp 1 ≤ a) (hab : a ≤ b)
    (hN : ∀ t ∈ Set.Icc a b, ∑ k ∈ Icc 0 ⌊t⌋₊, v k ≤ A+B*t) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (log (k:ℝ)/k)*v k ≤
      A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
  let f (t : ℝ) := log t/t
  let N (t : ℝ) := ∑ k ∈ Icc 0 ⌊t⌋₊, v k
  let G (t : ℝ) := A+B*t
  let H (t : ℝ) := A*(log t/t)+B*(log t-log t^2/2)
  have ha0 := (exp_pos 1).trans_le ha
  have hloga : 1 ≤ log a := by
    simpa only [log_exp] using log_le_log (exp_pos 1) ha
  have hpos (t : ℝ) (ht : t ∈ Set.Icc a b) : 0 < t := ha0.trans_le ht.1
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc a b) : DifferentiableAt ℝ f t :=
    (deriv_weight (hpos t ht)).differentiableAt
  have hdf (t : ℝ) (ht : t ∈ Set.Icc a b) : deriv f t=(1-log t)/t^2 :=
    (deriv_weight (hpos t ht)).deriv
  have hcont : ContinuousOn (fun t : ℝ => (1-log t)/t^2) (Set.Icc a b) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hfint : IntegrableOn (deriv f) (Set.Icc a b) :=
    hcont.integrableOn_Icc.congr_fun (fun t ht => (hdf t ht).symm) measurableSet_Icc
  have hGcont : ContinuousOn G (Set.Icc a b) := by dsimp [G]; fun_prop
  have hGint : IntegrableOn (fun t => deriv f t*G t) (Set.Icc a b) :=
    (hcont.mul hGcont).integrableOn_Icc.congr_fun (fun t ht => by rw [hdf t ht]; rfl) measurableSet_Icc
  have hNint : IntegrableOn (fun t => deriv f t*N t) (Set.Icc a b) :=
    integrableOn_mul_sum_Icc v ha0.le hfint
  have hmono : ∫ t in Set.Ioc a b, deriv f t*G t ≤ ∫ t in Set.Ioc a b, deriv f t*N t := by
    refine setIntegral_mono_on (hGint.mono_set Set.Ioc_subset_Icc_self)
      (hNint.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have hmem : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    have hneg : deriv f t ≤ 0 := by
      rw [hdf t hmem]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hloga.trans (log_le_log ha0 ht.1.le))) (sq_nonneg _)
    exact mul_le_mul_of_nonpos_left (hN t hmem) hneg
  have hintegral : ∫ t in Set.Ioc a b, deriv f t*G t = H b-H a := by
    rw [←intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have h := Real.hasDerivAt_log (hpos t ht).ne'
      have hd := ((deriv_weight (hpos t ht)).const_mul A).add
        ((h.sub ((h.pow 2).div_const 2)).const_mul B)
      rw [hdf t ht]
      apply hd.congr_deriv
      dsimp [G]
      field_simp [(hpos t ht).ne'] <;> ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hGint
  have hb0 := ha0.trans_le hab
  have hfb : 0 ≤ f b := div_nonneg (by linarith [log_le_log ha0 hab]) hb0.le
  have hfN := mul_le_mul_of_nonneg_left (hN b ⟨hab,le_rfl⟩) hfb
  have hdrop : 0 ≤ f a*N a := mul_nonneg (div_nonneg (by linarith) ha0.le)
    (sum_nonneg fun k _ => hv k)
  have he := sum_mul_eq_sub_sub_integral_mul v ha0.le hab hdiff hfint
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) =
    f b*N b-f a*N a-∫ t in Set.Ioc a b, deriv f t*N t at he
  have he' : f b*G b-(H b-H a)=A*(log a/a)+B*(log a+(log b^2-log a^2)/2) := by
    dsimp [f,G,H]
    field_simp [ha0.ne',hb0.ne'] <;> ring
  rw [←he']
  change (∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k*v k) ≤ _
  rw [he]
  rw [hintegral] at hmono
  linarith

def OddSplit (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2+(n : ZMod p)=0

open Classical in
noncomputable def splitInd (n p : ℕ) : ℝ := if OddSplit n p then 1 else 0

end A004432Spacing

/-
Adaptation of the ELEM determinant formalization, copyright its contributors.
Source: https://github.com/DrMurphyIsIn/boundaries-of-class/tree/d7d82c3656586778391f224a82ab222b1530b106/determinant/formalization
The order, Frobenius calculation, complex embedding, node size and standing hypotheses
are specialized here to Z[sqrt(-n)]. The original module boundaries are marked below.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

/- ELEM/Defs.lean -/
section

open QuadraticAlgebra

namespace A004432Det

def cq (q : ℕ) : ℕ := q / 4

abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0

abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0

def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r

instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) := h

noncomputable def A (x : ℕ) : ℝ := ∑ p ∈ Nat.primesLE x, Real.log p / p

open Classical in

noncomputable def Iinert (q x : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE x).filter (fun p => IsInert (cq q) p), Real.log p / p

noncomputable def B : ℝ := ∑' p : Nat.Primes, Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2

def Sof (R : ℕ) : ℕ := R / 12

def Jof (R : ℕ) : ℕ := (R + 47) / 48

noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊

noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊

abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)

abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)

abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)

noncomputable def node (q R : ℕ) (n : Node q R) : OK (cq q) :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩

noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK (cq q)) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)

noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK (cq q) :=
  ((M q R).submatrix id f).det

noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)

end A004432Det

end

/- ELEM/Hypotheses.lean -/
section

open Real

namespace A004432Det

structure AnalyticSetting (q : ℕ) : Prop where
  large : 32768 ≤ q
  four : 4 ∣ q

def LemmaTwoA : Prop :=
  ∀ m : ℕ, 2 ≤ m → Real.log m - 7 / 3 < A m ∧ A m < Real.log m + 3 / 2

def LemmaTwoTheta : Prop :=
  ∀ x : ℝ, 1 ≤ x → Chebyshev.theta x < 3 / 2 * x

def LemmaTwoB : Prop :=
  Summable (fun p : Nat.Primes => Real.log (p : ℕ) / ((p : ℕ) : ℝ) ^ 2) ∧ B < 2 / 3

def Nonvanishing : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, AnalyticSetting q → R.Prime → IsInert (cq q) R → q ^ 4 < R → R ≤ q ^ 5 →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end A004432Det

end

/- ELEM/Frobenius.lean -/
section

open QuadraticAlgebra Polynomial

namespace A004432Det

variable {c p : ℕ}

def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

@[simp] theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl

@[simp] theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl

abbrev redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp

abbrev natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩

section field

variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]

instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p

omit hi in
abbrev star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp

abbrev omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]

abbrev omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have had : (0 : ZMod p) = 1 := congrArg QuadraticAlgebra.im hx
    exact zero_ne_one had
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega

abbrev omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc
      u ^ 2 = ((ω : Fp2 c p)^2)^p := by rw [hu, ←pow_mul, ←pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)))^p := by rw [omega_sq_eq]
      _ = _ := by rw [←map_pow, ZMod.pow_card]

  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h

abbrev pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp

end field

abbrev frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]

end A004432Det

end

/- ELEM/Nonvanishing/Minor.lean -/
section

namespace A004432Det

open Matrix Module

abbrev exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero

abbrev det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]

abbrev exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩

end A004432Det

end

/- ELEM/Nonvanishing/Hermite.lean -/
section

namespace A004432Det

open Polynomial

abbrev le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)

abbrev card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G

abbrev eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega

abbrev descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]

abbrev eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)

abbrev add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

abbrev derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp

end A004432Det

end

/- ELEM/Nonvanishing/Params.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega

abbrev le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key

abbrev four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith

abbrev R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring

abbrev two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le

abbrev sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith

abbrev two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)

abbrev redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom (cq q) R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)

end A004432Det

end

/- ELEM/Nonvanishing/Main.lean -/
section

open QuadraticAlgebra

namespace A004432Det

abbrev map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert (cq q) R)] :
    (M q R).map (redHom (cq q) R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom (cq q) R (node q R n))
        (fun n => redHom (cq q) R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]

abbrev nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4 _h5
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq.large
  have hLI : LinearIndependent (Fp2 (cq q) R) ((M q R).map (redHom (cq q) R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom (cq q) R) (M q R) hLI
  exact ⟨f, hf⟩

end A004432Det

end

/- ELEM/Size/Leibniz.lean -/
section

open Matrix Equiv Finset

namespace A004432Det.Size

abbrev norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]

end A004432Det.Size

end

/- ELEM/Size/Embedding.lean -/
section

open QuadraticAlgebra

namespace A004432Det.Size

noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩

abbrev psi_mul_psi {c : ℕ} (_hc : 1 ≤ c) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  apply Complex.ext <;> simp [psi, zsmul_eq_mul, hs]

noncomputable def emb (c : ℕ) (hc : 1 ≤ c) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi hc⟩

abbrev emb_apply {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    emb c hc z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]

abbrev normSq_emb {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    Complex.normSq (emb c hc z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) c)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination (z.im : ℝ)^2 * hs

abbrev norm_emb_sq {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb hc z, Complex.normSq_eq_norm_sq]

abbrev norm_emb_star {c : ℕ} (hc : 1 ≤ c) (z : OK c) :
    ‖emb c hc (star z)‖ = ‖emb c hc z‖ := by
  have h : ‖emb c hc (star z)‖ ^ 2 = ‖emb c hc z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end A004432Det.Size

end

/- ELEM/Size/Bound.lean -/
section

open QuadraticAlgebra Finset

namespace A004432Det.Size

abbrev cq_four_mul {q : ℕ} (h : 4 ∣ q) : 4 * cq q = q := by
  unfold cq; omega

abbrev two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith

noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)

abbrev params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]

abbrev one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith

abbrev Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith

abbrev log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring

abbrev node_sq_le {u t a b c : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t) (hc : c=u^2/4)
    (ha : a^2≤(t*u+1)^2) (hb : b^2≤(t+1)^2) :
    a*a+0*a*b-(-c)*b*b≤(2*(t*u))^2 := by
  have hbig : (100:ℝ)*181 ≤ t*u := mul_le_mul ht hu (by norm_num) (by linarith)
  have hA : (t*u+1)^2 ≤ (3/2*(t*u))^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : (t+1)^2 ≤ (2*t)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB' := mul_le_mul_of_nonneg_left (hb.trans hB) (by positivity : 0 ≤ u^2/4)
  rw [hc]
  nlinarith only [ha,hA,hB',sq_nonneg (t*u)]

abbrev sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith

abbrev norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (n : Node q R) : ‖emb (cq q) hc1 (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hcR : 4 * (cq q : ℝ) = q := by exact_mod_cast cq_four_mul hq4div
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc : (cq q : ℝ) = Real.sqrt q ^ 2 / 4 := by rw [hu2]; linarith
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    exact node_sq_le hu ht hc ha hb
  rw [← norm_emb_sq hc1] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key

noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R

abbrev entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this

abbrev norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) (i j : Row R) :
    ‖emb (cq q) hc1 (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4div hq4 hc1 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le

abbrev norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (hc1 : 1 ≤ cq q) (f : Row R → Col q R) :
    ‖emb (cq q) hc1 (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb (cq q) hc1 : OK (cq q) →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4div hq4 hc1 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h

abbrev log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']

abbrev one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)

abbrev log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4div : 4 ∣ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hc1 : 1 ≤ cq q := by have := cq_four_mul hq4div; omega
  have hD := norm_minor_le hq hq4div hq4 hc1 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb (cq q) hc1 (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num

abbrev final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith

abbrev sizeBound : A004432Det.SizeBound := by
  intro q R hq _hRp _hRi hq4 _hR5 f _hf
  have hq0 := hq.large
  have hq4div := hq.four
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4div hq4 f)
    (log_Tof hq0 hq4)

end A004432Det.Size

end

/- ELEM/Divisibility/Det.lean -/
section

open Matrix

namespace A004432Det.Divisibility

abbrev det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _

abbrev det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]

abbrev pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Rows.lean -/
section

open Polynomial QuadraticAlgebra Finset

namespace A004432Det.Divisibility

section poly

variable {K : Type*} [CommRing K]

abbrev iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]

abbrev pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))

abbrev expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring

abbrev eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring

end poly

def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)

abbrev mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)

def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0

abbrev Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]

abbrev Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega

variable (q R : ℕ)

noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK (cq q)) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)

abbrev sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK (cq q)) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK (cq q)) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]

abbrev Umat_mul_M (p : ℕ) : Umat (OK (cq q)) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]

  set F : ℕ → OK (cq q) := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK (cq q)) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega

abbrev minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]

abbrev pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p) (f : Row R → Col q R) :
    (p : OK (cq q)) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _

abbrev pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert (cq q) p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _

end A004432Det.Divisibility

end

/- ELEM/Divisibility/Count.lean -/
section

open Finset

namespace A004432Det.Divisibility

abbrev two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

abbrev two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _

abbrev floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith

abbrev sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith

abbrev two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith

end A004432Det.Divisibility

end

/- ELEM/Primes/Numerics.lean -/
section

namespace A004432Det.Primes

open Real

abbrev log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

abbrev log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]

abbrev log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith

abbrev three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]

end A004432Det.Primes

end

/- ELEM/Primes/Theta.lean -/
section

namespace A004432Det.Primes

open Real Finset

abbrev theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)

abbrev sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p

abbrev sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))

end A004432Det.Primes

end

/- ELEM/Primes/SumLogDivSq.lean -/
section

namespace A004432Det.Primes

open Real Finset

noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10

abbrev sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]

abbrev two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith

  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith

  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith

abbrev sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith

abbrev sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring

abbrev sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt

abbrev summable_log_div_sq :
    Summable fun p : Nat.Primes => log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 := by
  refine summable_of_sum_le (c := sumLogDivSqBound)
    (fun p => div_nonneg (log_natCast_nonneg _) (sq_nonneg _)) fun u => ?_
  have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
    (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
  exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

abbrev tsum_log_div_sq_lt_two_thirds :
    ∑' p : Nat.Primes, log ((p : ℕ) : ℝ) / ((p : ℕ) : ℝ) ^ 2 < 2 / 3 := by
  refine lt_of_le_of_lt ?_ sumLogDivSqBound_lt
  refine tsum_le_of_sum_le' ?_ fun u => ?_
  · unfold sumLogDivSqBound
    have h2 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
    have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have h5 := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num)
    positivity
  · have h := sum_log_div_sq_le (s := u.map (Function.Embedding.subtype _))
      (by intro p hp; obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hp; exact q.2)
    exact (Finset.sum_map u (Function.Embedding.subtype _)
    fun p : ℕ => log (p : ℝ) / (p : ℝ) ^ 2).symm.trans_le h

end A004432Det.Primes

end

/- ELEM/Divisibility/Main.lean -/
section

open Finset Real

namespace A004432Det.Divisibility

abbrev norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    have hcpos : (0 : ℤ) < c := by omega
    nlinarith only [mul_pos hcpos h1, sq_nonneg z.re]

variable (q R : ℕ)

abbrev divisibility_of_subset (hq : AnalyticSetting q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert (cq q) p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)

  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq.large
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH

  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ cq q := by unfold cq; have := hq.large; omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle

  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum

  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    A004432Det.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    A004432Det.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith

end A004432Det.Divisibility

namespace A004432Det

abbrev divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq _ _ hq4 _ f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2

end A004432Det

end

/- ELEM/Primes/Mertens.lean -/
section

namespace A004432Det.Primes

open Nat hiding log
open Real Finset

abbrev log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩

abbrev factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _

abbrev div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this

abbrev factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this

  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring

abbrev mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl

abbrev mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith

abbrev log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this

abbrev log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m

  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le

abbrev sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega

abbrev log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]

abbrev sum_log_div_lt_log_add_of_subset {s : Finset ℕ} {n : ℕ} (hs : s ⊆ primesLE n)
    (hn : 1 ≤ n) : ∑ p ∈ s, log (p : ℝ) / p < log (n : ℝ) + 3 / 2 :=
  (sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
    div_nonneg (log_natCast_nonneg p) p.cast_nonneg).trans_lt (sum_log_div_lt_log_add hn)

end A004432Det.Primes

end

/- ELEM/Primes/LemmaTwo.lean -/
section

namespace A004432Det.Primes

abbrev lemmaTwoTheta : A004432Det.LemmaTwoTheta := fun _ hx =>
  theta_lt_three_halves_mul (by linarith)

abbrev lemmaTwoA : A004432Det.LemmaTwoA := fun _ hm =>
  ⟨log_sub_lt_sum_log_div (by omega), sum_log_div_lt_log_add (by omega)⟩

abbrev lemmaTwoB : A004432Det.LemmaTwoB :=
  ⟨summable_log_div_sq, tsum_log_div_sq_lt_two_thirds⟩

end A004432Det.Primes

end

namespace A004432Det

/-- The determinant upper bound on the total inert weight uses only a
large multiple of four and one inert auxiliary prime. -/
abbrev inert_weight_bound {n R : ℕ} (hn : 8192 ≤ n) (hR : R.Prime)
    (hi : IsInert n R) (hlo : (4*n)^4 < R) (hhi : R ≤ (4*n)^5) :
    Iinert (4*n) R-Iinert (4*n) R/(2*(Sof R:ℝ))-79/18 ≤
      9/16*Real.log R+25/96*Real.log (4*n:ℕ)+25/24*Real.log 2+6*Real.log R/R := by
  have hq : AnalyticSetting (4*n) := ⟨by omega, dvd_mul_right _ _⟩
  have he : IsInert (cq (4*n)) R := by simpa [cq] using hi
  obtain ⟨f,hf⟩ := nonvanishing _ _ hq hR he hlo hhi
  exact (divisibilityBound _ _ hq hR he hlo hhi f hf).trans (Size.sizeBound _ _ hq hR he hlo hhi f hf)

end A004432Det

namespace A004432DetComparison

open Real

private abbrev density_mul {m s t : ℝ} (hs : 0 < s)
    (h : 64 * m * t ≤ s) : m / s * t ≤ 1 / 64 := by
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  linarith

/-- Split-prime weight between the fourth and fifth powers of the conductor. -/
abbrev split_weight_four_five {m s t a : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (ht : 0 ≤ t) (ha : s ≤ a) (h : 64 * m * t ≤ s) :
    2*m*(4*t/a) + (5*m/s)*(4*t + ((5*t)^2 - (4*t)^2)/2) ≤
      1 + 20/64 + (45/128)*t := by
  have ha0 := hs.trans_le ha
  have hfirst : 2*m*(4*t/a) ≤ 1 := by
    rw [show 2*m*(4*t/a) = (8*m*t)/a by ring, div_le_one ha0]
    nlinarith only [h, ha, mul_nonneg hm ht]
  have hK := density_mul hs h
  have hK₂ := mul_le_mul_of_nonneg_right hK ht
  calc
    _ = 2*m*(4*t/a)+(20*(m/s*t)+(45/2)*(m/s*t*t)) := by ring
    _ ≤ 1+(20*(1/64)+(45/2)*((1/64)*t)) := add_le_add hfirst
      (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num))
        (mul_le_mul_of_nonneg_left hK₂ (by norm_num)))
    _ = _ := by ring

/-- Split-prime weight from half the square root of the radicand up to the
auxiliary prime. Here `l` is the logarithm of the lower endpoint. -/
abbrev split_weight_critical {m s t y l : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (hy₀ : 0 ≤ y) (hy : y ≤ 5*t) (hl : l ≤ t/2) (h : 64*m*t ≤ s) :
    2*m*(l/(s/2)) + (5*m/s)*(l + (y^2 - l^2)/2) ≤ (25/128)*y + 9/128 := by
  have hK := density_mul hs h
  have hK₀ := div_nonneg hm hs.le
  have hKl := mul_le_mul_of_nonneg_left hl hK₀
  have hKy := mul_le_mul_of_nonneg_left hy hK₀
  have hKyy := mul_le_mul_of_nonneg_right hKy hy₀
  have hKty := mul_le_mul_of_nonneg_right hK hy₀
  have hKll := mul_nonneg hK₀ (sq_nonneg l)
  have hL : m/s*l ≤ 1/128 := calc
    _ ≤ m/s*(t/2) := hKl
    _ = (m/s*t)/2 := by ring
    _ ≤ (1/64)/2 := div_le_div_of_nonneg_right hK (by norm_num)
    _ = _ := by norm_num
  have hY : m/s*y*y ≤ (5/64)*y := calc
    _ ≤ m/s*(5*t)*y := hKyy
    _ = 5*(m/s*t*y) := by ring
    _ ≤ 5*((1/64)*y) := mul_le_mul_of_nonneg_left hKty (by norm_num)
    _ = _ := by ring
  rw [show 2*m*(l/(s/2)) = 4*(m/s)*l by field_simp [hs.ne'] <;> ring]
  calc
    _ = 9*(m/s*l)+(5/2)*(m/s*y*y)-(5/2)*(m/s*l^2) := by ring
    _ ≤ 9*(m/s*l)+(5/2)*(m/s*y*y) := sub_le_self _ (mul_nonneg (by norm_num) hKll)
    _ ≤ 9*(1/128)+(5/2)*((5/64)*y) :=
      add_le_add (mul_le_mul_of_nonneg_left hL (by norm_num))
        (mul_le_mul_of_nonneg_left hY (by norm_num))
    _ = _ := by ring

/-- The two finite-height error terms in the determinant bound cost at most one. -/
abbrev determinant_errors {R S I : ℝ} (hR : 1024 ≤ R) (hS : R ≤ 16*S)
    (hI : I ≤ Real.log R + 3/2) :
    I/(2*S) + 6*Real.log R/R ≤ 1 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2*S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 32 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2*Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I/(2*S) ≤ (8*(Real.log R + 3/2))/R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3/2)
    nlinarith only [hr, hr']
  calc
    I/(2*S) + 6*Real.log R/R ≤ (8*(Real.log R + 3/2))/R + 6*Real.log R/R :=
      add_le_add_left hfrac _
    _ ≤ 1 := by
      rw [← add_div, div_le_one hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

/-- At the finite sieve boundary the logarithm of `4n` already exceeds 22. -/
abbrev conductor_log {n : ℕ} (hn : 2^30 ≤ n) : 22 ≤ Real.log (4*(n:ℝ)) := by
  have hq : (2:ℝ)^32 ≤ 4*(n:ℝ) := by exact_mod_cast (show 2^32 ≤ 4*n by omega)
  have h := Real.log_le_log (by positivity) hq
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

abbrev auxiliary_mass_gap {t S A B : ℝ} (ht : 22 ≤ t) (hA : 5*t-7/3 < A)
    (hB : B < 4*t+3/2) (hS : S ≤ 1+20/64+(45/128)*t) : S < A-B := by
  linarith

/-- The determinant and the mass of the split, ramified and inert primes
give contradictory bounds for the inert weight. -/
abbrev critical_mass_gap {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4*t ≤ y) (hS : S ≤ (25/128)*y+9/128)
    (hW : W ≤ t/4+1) (hA : y-7/3 < A) (he : A = I+S+W)
    (hd : I-E₁-79/18 ≤ (9/16)*y+(25/96)*t+(25/24)*Real.log 2+E₂)
    (herr : E₁+E₂ ≤ 1) : False := by
  linarith [Real.log_two_lt_d9]

end A004432DetComparison

namespace A004432PrimeMass

open Classical Finset Real

def Inert (n p : ℕ) : Prop := ∀ r : ZMod p, r^2 ≠ -(n : ZMod p) + 0*r

def Split (n p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∃ r : ZMod p, r ≠ 0 ∧ r^2+(n : ZMod p)=0

noncomputable def weight (p : ℕ) : ℝ := log (p:ℝ)/p

noncomputable def total (R : ℕ) : ℝ := ∑ p ∈ Nat.primesLE R, weight p

open Classical in
noncomputable def inertMass (n R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (Inert n), weight p

open Classical in
noncomputable def splitIndicator (n p : ℕ) : ℝ := if Split n p then 1 else 0

noncomputable def splitInterval (n L R : ℕ) : ℝ :=
  ∑ p ∈ Ioc L R, weight p * splitIndicator n p

private abbrev weight_nonneg (p : ℕ) : 0 ≤ weight p :=
  div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg p)

abbrev split_or_dvd {p n : ℕ} (hp : p.Prime) (hodd : 2 < p) (hi : ¬Inert n p) :
    Split n p ∨ p ∣ n := by
  classical
  unfold Inert at hi
  push Not at hi
  obtain ⟨r,hr⟩ := hi
  have hr' : r^2 = -(n : ZMod p) := by simpa using hr
  by_cases hz : r=0
  · right
    apply (ZMod.natCast_eq_zero_iff n p).mp
    simpa [hz] using hr'.symm
  · exact Or.inl ⟨hp,hodd,r,hz,eq_neg_iff_add_eq_zero.mp hr'⟩

private abbrev factor_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log (p:ℝ)) ≤ log n := by
  have hpos : 0 < ∏ p ∈ n.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hle := Nat.le_of_dvd hn n.prod_primeFactors_dvd
  have hlog := Real.log_le_log (show 0 < ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) by
    exact_mod_cast hpos) (show ((∏ p ∈ n.primeFactors, p : ℕ):ℝ) ≤ n by
    exact_mod_cast hle)
  rw [Nat.cast_prod, Real.log_prod] at hlog
  · exact hlog
  · intro p hp
    exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

open Classical in
private noncomputable def exceptional (n R : ℕ) : Finset ℕ :=
  (Nat.primesLE R).filter fun p => ¬Inert n p ∧ ¬Split n p

/-- The two small primes cost at most one. Every remaining exceptional
prime divides the radicand and its weight is at most one fourth of its logarithm. -/
abbrev exceptional_weight {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (∑ p ∈ exceptional n R, weight p) ≤ log n/4+1 := by
  classical
  let E := exceptional n R
  let H := E.filter (fun p => 3 < p)
  let L := E.filter (fun p => ¬3 < p)
  have hex {p} (hp : p ∈ E) : p ∈ Nat.primesLE R ∧ ¬Inert n p ∧ ¬Split n p :=
    Finset.mem_filter.mp hp
  have hsub : H ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hE,hp3⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpR,hi,hs⟩ := hex hE
    have hprime := Nat.prime_of_mem_primesLE hpR
    exact Nat.mem_primeFactors.mpr
      ⟨hprime,(split_or_dvd hprime (by omega) hi).resolve_left hs,hn.ne'⟩
  have hH : (∑ p ∈ H, weight p) ≤ log n/4 := by
    calc
      _ ≤ ∑ p ∈ H, log (p:ℝ)/4 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp4 : 4 ≤ p := (Finset.mem_filter.mp hp).2
        exact div_le_div_of_nonneg_left (log_natCast_nonneg p) (by norm_num) (by exact_mod_cast hp4)
      _ = (∑ p ∈ H, log (p:ℝ))/4 := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ p ∈ n.primeFactors, log (p:ℝ))/4 := by
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p)
          (by norm_num)
      _ ≤ log n/4 := div_le_div_of_nonneg_right (factor_log_le hn) (by norm_num)
  have hlow : L ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpE,hp3⟩ := Finset.mem_filter.mp hp
    have hp2 := (Nat.prime_of_mem_primesLE (hex hpE).1).two_le
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega
  have hL := Finset.sum_le_sum_of_subset_of_nonneg hlow fun p _ _ => weight_nonneg p
  have hsmall : (∑ p ∈ ({2,3}:Finset ℕ), weight p) ≤ 1 := by
    norm_num [weight] <;> linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]
  have heq : (∑ p ∈ H, weight p)+(∑ p ∈ L, weight p)=∑ p ∈ E, weight p :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  change (∑ p ∈ E, weight p) ≤ _
  rw [←heq]
  exact add_le_add hH (hL.trans hsmall)

abbrev split_interval_filter (n L R : ℕ) :
    splitInterval n L R = ∑ p ∈ (Ioc L R).filter (Split n), weight p := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : Split n p <;> simp [splitIndicator,h]

/-- Once the split primes below the cutoff have been excluded, the
determinant's inert sum and the interval estimate cover every unramified prime. -/
abbrev total_le {n L R : ℕ} (hn : 0 < n) (hcut : ∀ p, Split n p → L < p) :
    total R ≤ inertMass n R + splitInterval n L R + (log n/4+1) := by
  classical
  let P := Nat.primesLE R
  have hsplit : P.filter (Split n)=(Ioc L R).filter (Split n) := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨hcut _ h.2,h.1.1⟩,h.2⟩,fun h => ⟨⟨h.1.2,h.2.1⟩,h.2⟩⟩
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ exceptional n R, weight p) := by
    change _ ≤ _+_+(∑ p ∈ P.filter (fun p => ¬Inert n p ∧ ¬Split n p), weight p)
    simp only [Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;>
      simp [hi,hs,weight_nonneg]
  rw [hsplit,←split_interval_filter] at hcover
  exact hcover.trans (add_le_add_right (exceptional_weight hn R) _)

abbrev inert_le_total (n R : ℕ) : inertMass n R ≤ total R := by
  classical
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => weight_nonneg p

abbrev interval_total_eq {L R : ℕ} (hle : L ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=total R-total L := by
  classical
  let P := Nat.primesLE R
  have hhi : P.filter (fun p => L<p)=(Ioc L R).filter Nat.Prime := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,h.1.2⟩,fun h => ⟨⟨h.1.2,h.2⟩,h.1.1⟩⟩
  have hlo : P.filter (fun p => ¬L<p)=Nat.primesLE L := by
    ext p
    simp only [P,Finset.mem_filter,Nat.mem_primesLE,not_lt]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hle,h.2⟩,h.1⟩⟩
  have he := Finset.sum_filter_add_sum_filter_not P (fun p => L<p) weight
  rw [hhi,hlo] at he
  exact eq_sub_iff_add_eq.mpr he

/-- A prime past the radicand cannot ramify. If this entire interval had
no inert prime, its full prime weight would equal its split weight. -/
abbrev full_interval_of_no_inert {n L R : ℕ} (hn : 0 < n) (hnL : n ≤ L) (hL : 2 ≤ L)
    (h : ¬∃ p, p.Prime ∧ Inert n p ∧ L < p ∧ p ≤ R) :
    (∑ p ∈ (Ioc L R).filter Nat.Prime, weight p)=splitInterval n L R := by
  classical
  rw [split_interval_filter]
  have heq : (Ioc L R).filter Nat.Prime=(Ioc L R).filter (Split n) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Ioc]
    constructor
    · rintro ⟨hp,hprime⟩
      have hi : ¬Inert n p := fun he => h ⟨p,hprime,he,hp.1,hp.2⟩
      have hnd : ¬p ∣ n := fun hd => (lt_of_le_of_lt hnL hp.1).not_ge (Nat.le_of_dvd hn hd)
      exact ⟨hp,(split_or_dvd hprime (hL.trans_lt hp.1) hi).resolve_right hnd⟩
    · exact fun hp => ⟨hp.1,hp.2.1⟩
  rw [heq]

abbrev lower_cutoff {n : ℕ} (hfour : ¬4 ∣ n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n) :
    ∀ p, Split n p → ⌊Real.sqrt n/2⌋₊ < p := by
  intro p hp
  have hne : n ≠ 4*p^2 := fun e => hfour ⟨p^2,e⟩
  have hlt : n < 4*p^2 := lt_of_le_of_ne (le_of_not_gt (hsmall p hp)) hne
  have hlt' : (n:ℝ) < 4*(p:ℝ)^2 := by exact_mod_cast hlt
  have hs := (Real.sqrt_lt (Nat.cast_nonneg n)
    (show 0 ≤ 2*(p:ℝ) by positivity)).mpr (by nlinarith only [hlt'])
  apply (Nat.floor_lt (show 0 ≤ Real.sqrt n/2 by positivity)).mpr
  linarith

end A004432PrimeMass

namespace A004432PrimeMass

open Finset Real A004432DetComparison

/-- The counting estimate and the determinant bound exclude a bad radicand
once its root multiplicity satisfies the displayed inequality. -/
abbrev exclude_of_multiplicity {n : ℕ} {m : ℝ} (hn : 2^30 ≤ n) (hfour : ¬4 ∣ n)
    (hm : 0 ≤ m) (hdensity : 64*m*log (4*(n:ℝ)) ≤ Real.sqrt n)
    (hsmall : ∀ p, Split n p → ¬4*p^2<n)
    (hcount : ∀ {a b : ℝ}, exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2*m*(log a/a)+(5*m/Real.sqrt n)*
        (log a+(log b^2-log a^2)/2))
    (hprimes : ∀ k : ℕ, 2 ≤ k → log k-7/3 < total k ∧ total k < log k+3/2)
    (hdet : ∀ R : ℕ, R.Prime → Inert n R → (4*n)^4 < R → R ≤ (4*n)^5 →
      inertMass n R-inertMass n R/(2*((R/12:ℕ):ℝ))-79/18 ≤
        9/16*log R+25/96*log (4*n:ℕ)+25/24*log 2+6*log R/R) : False := by
  let q := 4*n
  let s := Real.sqrt (n:ℝ)
  let t := log (q:ℝ)
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q^4 := Nat.le_pow (by decide)
  have hq45 : q^4 ≤ q^5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n:ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6:ℝ) ≤ s := Real.le_sqrt_of_sq_le (by
    exact_mod_cast (show 6^2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q^4:ℕ):ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : exp 1 ≤ s/2 := by linarith [Real.exp_one_lt_three]
  have he' : exp 1 ≤ ((q^4:ℕ):ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t,q] using conductor_log hn
  have hd : 64*m*t ≤ s := by simpa [t,q,s] using hdensity
  have hlogpow (j : ℕ) : log ((q^j:ℕ):ℝ)=(j:ℝ)*t := by
    rw [Nat.cast_pow,Real.log_pow]
  have h45R : ((q^4:ℕ):ℝ) ≤ ((q^5:ℕ):ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast,Nat.floor_natCast,hlogpow,hlogpow] at hS'
  norm_num only [Nat.cast_ofNat] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q^4 := by omega
  have hA := (hprimes (q^5) (h2q.trans hq45)).1
  have hB := (hprimes (q^4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R,hRp,hRi,hRlo,hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q^4<R ∧ R≤q^5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := log (R:ℝ)
  let I := inertMass n R
  let L := ⌊s/2⌋₊
  let S := splitInterval n L R
  have hRlow : 1024 ≤ R := by omega
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q^4:ℕ):ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0<((q^4:ℕ):ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R:ℝ) ≤ ((q^5:ℕ):ℝ) by
    exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4*t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5*t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : log (s/2) ≤ t/2 := by
    calc
      _ ≤ log s := Real.log_le_log (by positivity) (by linarith)
      _ = log (n:ℝ)/2 := Real.log_sqrt hnR.le
      _ ≤ t/2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s/2 ≤ (R:ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25/128*y+9/128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := hprimes R (by omega)
  have htotal : total R ≤ I+S+(log n/4+1) := total_le hn0 (lower_cutoff hfour hsmall)
  have hlogn : log (n:ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R-(I+S) ≤ t/4+1 := by linarith
  have hwidth : (R:ℝ) ≤ 16*((R/12:ℕ):ℝ) := by
    exact_mod_cast (show R ≤ 16*(R/12) by omega)
  have herr := determinant_errors (show (1024:ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  exact critical_mass_gap (t:=t) (y:=y) (I:=I) (S:=S) (A:=total R)
    (W:=total R-(I+S)) (E₁:=I/(2*((R/12:ℕ):ℝ))) (E₂:=6*y/R)
    ht hylo hScrit' hW hpR.1 (by ring) (hdet R hRp hRi hRlo hRhi) herr

end A004432PrimeMass

namespace A328825DetBridge

open Finset Real A004432DetComparison A004432PrimeMass

/-- Tightened determinant error bound using `4096 <= R` (`sqrt R >= 64`). -/
private theorem determinant_errors_half {R S I : ℝ} (hR : 4096 ≤ R) (hS : R ≤ 16 * S)
    (hI : I ≤ Real.log R + 3 / 2) :
    I / (2 * S) + 6 * Real.log R / R ≤ 1 / 2 := by
  have hR₀ : 0 < R := by linarith
  have hS₀ : 0 < 2 * S := by linarith
  have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hs₀ := Real.sqrt_pos.mpr hR₀
  have hsq := Real.sq_sqrt hR₀.le
  have hs : 64 ≤ Real.sqrt R := Real.le_sqrt_of_sq_le (by norm_num; exact hR)
  have hy : Real.log R ≤ 2 * Real.sqrt R := by
    have hlog' := Real.log_le_sub_one_of_pos hs₀
    rw [Real.log_sqrt hR₀.le] at hlog'
    linarith
  have hfrac : I / (2 * S) ≤ (8 * (Real.log R + 3 / 2)) / R := by
    rw [div_le_div_iff₀ hS₀ hR₀]
    have hr := mul_le_mul_of_nonneg_right hI hR₀.le
    have hr' := mul_le_mul_of_nonneg_left hS (by linarith : 0 ≤ Real.log R + 3 / 2)
    nlinarith only [hr, hr']
  calc
    I / (2 * S) + 6 * Real.log R / R ≤ (8 * (Real.log R + 3 / 2)) / R + 6 * Real.log R / R :=
      add_le_add_left hfrac _
    _ ≤ 1 / 2 := by
      rw [← add_div, div_le_iff₀ hR₀]
      have hr := mul_le_mul_of_nonneg_right hs hs₀.le
      nlinarith only [hy, hs, hsq, hr]

private theorem critical_mass_gap_223 {t y S W A I E₁ E₂ : ℝ}
    (ht : 22 ≤ t) (hy : 4 * t ≤ y) (hS : S ≤ (25 / 128) * y + 9 / 128)
    (hW : W ≤ t / 4 + 1 + 3 / 5) (hA : y - 7 / 3 < A) (he : A = I + S + W)
    (hd : I - E₁ - 79 / 18 ≤ (9 / 16) * y + (25 / 96) * t + (25 / 24) * Real.log 2 + E₂)
    (herr : E₁ + E₂ ≤ 1 / 2) : False := by
  linarith [Real.log_two_lt_d9]

/-- For every `p >= 13`, `log p / p <= 1 / 5`. -/
private theorem weight_le_one_fifth {p : ℕ} (hp : 13 ≤ p) :
    weight p ≤ 1 / 5 := by
  unfold weight
  have hpR : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  rw [div_le_iff₀ hp_pos]
  have h1 : Real.log ((p : ℝ) / 13) ≤ (p : ℝ) / 13 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log ((13 : ℝ) / 16) ≤ (13 : ℝ) / 16 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h3 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : Real.log (p : ℝ) = Real.log ((p : ℝ) / 13) + Real.log ((13 : ℝ) / 16) + 4 * Real.log 2 := by
    have hmul : (p : ℝ) = ((p : ℝ) / 13) * ((13 : ℝ) / 16) * (2 : ℝ) ^ 4 := by ring
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
      Real.log_pow]
    norm_num
  rw [hsplit]
  nlinarith only [hpR, h1, h2, h3]

open Classical in
/-- Total prime weight covered by inert primes, large split primes (`> L`),
ramified/exceptional primes, and at most 3 small split primes `>= 13`. -/
private theorem total_le_small_three {n L R : ℕ} (hn : 0 < n)
    (hge13 : ∀ p : ℕ, Split n p → 13 ≤ p)
    (hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3) :
    total R ≤ inertMass n R + splitInterval n L R + (Real.log n / 4 + 1 + 3 / 5) := by
  classical
  let P := Nat.primesLE R
  have hcover : (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) +
      (∑ p ∈ P.filter (Split n), weight p) + (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hw : 0 ≤ weight p := div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    by_cases hi : Inert n p <;> by_cases hs : Split n p <;> simp [hi, hs, hw]
  have hsplit_sub : P.filter (Split n) ⊆ ((Ioc L R).filter (Split n)) ∪ ((Icc 0 L).filter (Split n)) := by
    intro p hp
    simp only [P, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_union, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    by_cases hL : L < p
    · exact Or.inl ⟨⟨hL, hp.1.1⟩, hp.2⟩
    · exact Or.inr ⟨⟨Nat.zero_le p, by omega⟩, hp.2⟩
  have hsplit_le : (∑ p ∈ P.filter (Split n), weight p) ≤
      splitInterval n L R + ∑ p ∈ (Icc 0 L).filter (Split n), weight p := by
    rw [split_interval_filter]
    have hdisj : Disjoint ((Ioc L R).filter (Split n)) ((Icc 0 L).filter (Split n)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at h1 h2
      omega
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsplit_sub fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hsmall_le : (∑ p ∈ (Icc 0 L).filter (Split n), weight p) ≤ 3 / 5 := by
    calc
      (∑ p ∈ (Icc 0 L).filter (Split n), weight p)
          ≤ ∑ _p ∈ (Icc 0 L).filter (Split n), ((1 : ℝ) / 5) :=
        Finset.sum_le_sum fun p hp => weight_le_one_fifth (hge13 p (Finset.mem_filter.mp hp).2)
      _ = (((Icc 0 L).filter (Split n)).card : ℝ) * (1 / 5) := by simp
      _ ≤ 3 * (1 / 5) := by
        have hc : (((Icc 0 L).filter (Split n)).card : ℝ) ≤ 3 := by exact_mod_cast hcard3
        linarith
      _ = 3 / 5 := by norm_num
  have hex : (∑ p ∈ P.filter (fun p => ¬ Inert n p ∧ ¬ Split n p), weight p) ≤ Real.log n / 4 + 1 :=
    exceptional_weight hn R
  change (∑ p ∈ P, weight p) ≤ (∑ p ∈ P.filter (Inert n), weight p) + splitInterval n L R + _
  linarith

/-- For all `n >= 2^30`, `64 * 20 * log (4 * n) <= sqrt n`. -/
theorem density_twenty {n : ℕ} (hn : 2 ^ 30 ≤ n) :
    64 * (20 : ℝ) * Real.log (4 * (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hbase_pos : (0 : ℝ) < (2 : ℝ) ^ 30 := by positivity
  have hge : (2 : ℝ) ^ 30 ≤ (n : ℝ) := by exact_mod_cast hn
  let u : ℝ := Real.sqrt ((n : ℝ) / (2 : ℝ) ^ 30)
  have hu_ge : 1 ≤ u := by
    dsimp [u]
    exact Real.le_sqrt_of_sq_le (by rw [one_pow, one_le_div hbase_pos]; exact hge)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge
  have hu_sq : u ^ 2 = (n : ℝ) / (2 : ℝ) ^ 30 := Real.sq_sqrt (div_nonneg hn_pos.le hbase_pos.le)
  have h4n : 4 * (n : ℝ) = (2 : ℝ) ^ 32 * u ^ 2 := by rw [hu_sq]; ring
  have hlog_4n : Real.log (4 * (n : ℝ)) = 32 * Real.log 2 + 2 * Real.log u := by
    rw [h4n, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num
  have hlog_u : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
  have hlog_2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsqrt_n : Real.sqrt (n : ℝ) = 32768 * u := by
    dsimp [u]
    rw [Real.sqrt_div hn_pos.le]
    have h2 : Real.sqrt ((2 : ℝ) ^ 30) = 32768 := by
      rw [show (2 : ℝ) ^ 30 = (32768 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2]; ring
  rw [hlog_4n, hsqrt_n]
  nlinarith only [hlog_u, hlog_2, hu_ge]

private theorem split_to_int {n p : ℕ} (hs : Split n p) :
    p.Prime ∧ p ≠ 2 ∧ ∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ) := by
  obtain ⟨hp, ho, r, hr0, heq⟩ := hs
  have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨hp, by omega, (r.val : ℤ), ?_, ?_⟩
  · intro hd
    have hz : ((r.val : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hz
    exact hr0 hz
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    simpa [ZMod.natCast_zmod_val] using heq

/-- Analytic contradiction for `n >= 2^30` with `n <= 4 * p ^ 8` for all odd split `p`,
fewer than 4 distinct odd split primes below `sqrt(n / 4)`, and split-prime count
bounded by `M = 20` (`40 + 100 * X / sqrt n`). -/
theorem contra_large_of_count_328_base {n : ℕ} (hn : 2 ^ 30 ≤ n)
    (hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8)
    (hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ))
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 20 + (5 * 20 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  classical
  let q := 4 * n
  let s := Real.sqrt (n : ℝ)
  let t := Real.log (q : ℝ)
  let m : ℝ := 20
  have hm : (0 : ℝ) ≤ m := by norm_num [m]
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hs0 : 0 < s := Real.sqrt_pos.mpr hnR
  have hnq : n ≤ q := by dsimp [q]; omega
  have hq4 : q ≤ q ^ 4 := Nat.le_pow (by decide)
  have hq45 : q ^ 4 ≤ q ^ 5 := Nat.pow_le_pow_right (hn0.trans_le hnq) (by decide)
  have hnqR : (n : ℝ) ≤ q := by exact_mod_cast hnq
  have h6 : (6 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by exact_mod_cast (show 6 ^ 2 ≤ n by omega))
  have hsN : s ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn0))
  have hlowR : s ≤ ((q ^ 4 : ℕ) : ℝ) := hsN.trans (by exact_mod_cast hnq.trans hq4)
  have he : Real.exp 1 ≤ s / 2 := by linarith [Real.exp_one_lt_three]
  have he' : Real.exp 1 ≤ ((q ^ 4 : ℕ) : ℝ) := by linarith
  have ht : 22 ≤ t := by simpa [t, q] using conductor_log hn
  have hd : 64 * m * t ≤ s := by simpa [m, t, q, s] using density_twenty hn
  have hcount : ∀ {a b : ℝ}, Real.exp 1 ≤ a → a ≤ b →
      splitInterval n ⌊a⌋₊ ⌊b⌋₊ ≤ 2 * m * (Real.log a / a) + (5 * m / s) *
        (Real.log a + (Real.log b ^ 2 - Real.log a ^ 2) / 2) := by
    intro a b ha hab
    have hEq : splitInterval n ⌊a⌋₊ ⌊b⌋₊ =
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (Real.log (k : ℝ) / k) * A004432Spacing.splitInd n k := rfl
    rw [hEq]
    apply A004432Spacing.affine_weight_bound (A004432Spacing.splitInd n)
      (fun p => by unfold A004432Spacing.splitInd; split_ifs <;> norm_num) ha hab
    intro u hu
    have hu0 : 0 < u := (Real.exp_pos 1).trans_le (ha.trans hu.1)
    have h1 : 1 ≤ u := ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans ha).trans hu.1
    have huN : 0 < ⌊u⌋₊ := Nat.floor_pos.mpr h1
    let P := (Icc 0 ⌊u⌋₊).filter (A004432Spacing.OddSplit n)
    have hP (p : ℕ) (hp : p ∈ P) := Finset.mem_filter.mp hp
    have H := hcard ⌊u⌋₊ huN P
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.1, (Finset.mem_Icc.mp (hP p hp).1).2,
        (hP p hp).2.2.2⟩)
    have hc : (∑ k ∈ Icc 0 ⌊u⌋₊, A004432Spacing.splitInd n k) = (P.card : ℝ) := by
      simp [A004432Spacing.splitInd, P, Finset.sum_boole]
    rw [hc]
    have hfloor : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0.le
    have hcoeff : 0 ≤ 5 * m / s := by positivity
    dsimp [m, s] at H hcoeff ⊢
    nlinarith only [H, mul_le_mul_of_nonneg_left hfloor hcoeff]
  have hlogpow (j : ℕ) : Real.log ((q ^ j : ℕ) : ℝ) = (j : ℝ) * t := by
    rw [Nat.cast_pow, Real.log_pow]
  have h45R : ((q ^ 4 : ℕ) : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) := by exact_mod_cast hq45
  have hS' := hcount he' h45R
  rw [Nat.floor_natCast, Nat.floor_natCast, hlogpow, hlogpow] at hS'
  have h45_cast : ((4 : ℕ) : ℝ) = 4 ∧ ((5 : ℕ) : ℝ) = 5 := by norm_num
  rw [h45_cast.1, h45_cast.2] at hS'
  have hS := hS'.trans (split_weight_four_five hm hs0 (by linarith : 0 ≤ t) hlowR hd)
  have h2q : 2 ≤ q ^ 4 := by omega
  have hA := (A004432Det.Primes.lemmaTwoA (q ^ 5) (h2q.trans hq45)).1
  have hB := (A004432Det.Primes.lemmaTwoA (q ^ 4) h2q).2
  rw [hlogpow] at hA hB
  norm_num only [Nat.cast_ofNat] at hA hB
  have hgap := auxiliary_mass_gap ht hA hB hS
  obtain ⟨R, hRp, hRi, hRlo, hRhi⟩ :
      ∃ R, R.Prime ∧ Inert n R ∧ q ^ 4 < R ∧ R ≤ q ^ 5 := by
    by_contra h
    have hfull := full_interval_of_no_inert hn0 (hnq.trans hq4) h2q h
    exact (ne_of_lt hgap) (hfull.symm.trans (interval_total_eq hq45))
  let y := Real.log (R : ℝ)
  let I := inertMass n R
  let L := ⌊s / 2⌋₊
  let S := splitInterval n L R
  have hRlow : 4096 ≤ R := by
    have hq_ge : 4096 ≤ q := by dsimp [q]; omega
    exact le_trans hq_ge (le_trans hq4 hRlo.le)
  have hR0 : 0 < (R : ℝ) := by exact_mod_cast hRp.pos
  have hlow' : ((q ^ 4 : ℕ) : ℝ) ≤ R := by exact_mod_cast hRlo.le
  have hRloglo := Real.log_le_log (show 0 < ((q ^ 4 : ℕ) : ℝ) by
    exact_mod_cast hn0.trans_le (hnq.trans hq4)) hlow'
  have hRloghi := Real.log_le_log hR0 (show (R : ℝ) ≤ ((q ^ 5 : ℕ) : ℝ) by exact_mod_cast hRhi)
  rw [hlogpow] at hRloglo hRloghi
  have hylo : 4 * t ≤ y := by simpa only [Nat.cast_ofNat] using hRloglo
  have hyhi : y ≤ 5 * t := by simpa only [Nat.cast_ofNat] using hRloghi
  have hhalf : Real.log (s / 2) ≤ t / 2 := by
    calc
      _ ≤ Real.log s := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log (n : ℝ) / 2 := Real.log_sqrt hnR.le
      _ ≤ t / 2 := div_le_div_of_nonneg_right (Real.log_le_log hnR hnqR) (by norm_num)
  have hScrit := hcount he (show s / 2 ≤ (R : ℝ) by linarith)
  rw [Nat.floor_natCast] at hScrit
  have hScrit' : S ≤ 25 / 128 * y + 9 / 128 := hScrit.trans
    (split_weight_critical hm hs0 (by linarith : 0 ≤ y) hyhi hhalf hd)
  have hpR := A004432Det.Primes.lemmaTwoA R (by omega)
  have hge13 : ∀ p : ℕ, Split n p → 13 ≤ p := by
    intro p hs
    obtain ⟨hp, ho, ht'⟩ := split_to_int hs
    have hle := hp8 p hp ho ht'
    by_contra! hlt
    have hp11 : p ≤ 11 := by
      by_cases h12 : p = 12
      · subst h12; exact absurd hp (by decide)
      · omega
    have hpow : 4 * p ^ 8 ≤ 4 * 11 ^ 8 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp11 8)
    omega
  have hcard3 : ((Icc 0 L).filter (Split n)).card ≤ 3 := by
    by_contra! hgt3
    have h4le : 4 ≤ ((Icc 0 L).filter (Split n)).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h4le
    let e := T.equivFinOfCardEq hTcard
    refine hno4 ⟨fun i => (e.symm i).val, ?_, ?_⟩
    · intro i j hij
      exact e.symm.injective (Subtype.ext hij)
    · intro i
      have hmem := Finset.mem_filter.mp (hTsub (e.symm i).property)
      obtain ⟨hp, ho, ht'⟩ := split_to_int hmem.2
      have hpL : (e.symm i).val ≤ L := (Finset.mem_Icc.mp hmem.1).2
      have hpR : ((e.symm i).val : ℝ) ≤ s / 2 :=
        (show ((e.symm i).val : ℝ) ≤ (L : ℝ) by exact_mod_cast hpL).trans (Nat.floor_le (by positivity))
      have h4leR : (4 : ℝ) * ((e.symm i).val : ℝ) ^ 2 ≤ (n : ℝ) := by
        have hsq : (2 * ((e.symm i).val : ℝ)) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        rw [Real.sq_sqrt hnR.le] at hsq
        linarith
      have h4leN : 4 * (e.symm i).val ^ 2 ≤ n := by exact_mod_cast h4leR
      have h4ne : 4 * (e.symm i).val ^ 2 ≠ n := by
        intro heq
        obtain ⟨u, hnd, hd'⟩ := ht'
        have hrn : ((e.symm i).val : ℤ) ∣ (n : ℤ) := by
          rw [← heq]; push_cast; exact ⟨4 * ((e.symm i).val : ℤ), by ring⟩
        have hru2 : ((e.symm i).val : ℤ) ∣ u ^ 2 := by
          have := dvd_sub hd' hrn; simpa using this
        exact hnd ((Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow hru2)
      exact ⟨hp, ho, lt_of_le_of_ne h4leN h4ne, ht'⟩
  have htotal : total R ≤ I + S + (Real.log n / 4 + 1 + 3 / 5) :=
    total_le_small_three hn0 hge13 hcard3
  have hlogn : Real.log (n : ℝ) ≤ t := Real.log_le_log hnR hnqR
  have hW : total R - (I + S) ≤ t / 4 + 1 + 3 / 5 := by linarith
  have hwidth : (R : ℝ) ≤ 16 * ((R / 12 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 16 * (R / 12) by omega)
  have herr := determinant_errors_half (show (4096 : ℝ) ≤ R by exact_mod_cast hRlow)
    hwidth ((inert_le_total n R).trans hpR.2.le)
  have hdet : I - I / (2 * ((R / 12 : ℕ) : ℝ)) - 79 / 18 ≤
      9 / 16 * y + 25 / 96 * t + 25 / 24 * Real.log 2 + 6 * y / R := by
    have hmass : A004432Det.Iinert (4 * n) R = I := by
      change inertMass ((4 * n) / 4) R = inertMass n R
      rw [show (4 * n) / 4 = n by omega]
    have bound := A004432Det.inert_weight_bound (by omega : 8192 ≤ n) hRp hRi hRlo hRhi
    rw [hmass] at bound
    simpa [y, t, q, A004432Det.Sof] using bound
  exact critical_mass_gap_223 (t := t) (y := y) (I := I) (S := S) (A := total R)
    (W := total R - (I + S)) (E₁ := I / (2 * ((R / 12 : ℕ) : ℝ))) (E₂ := 6 * y / R)
    ht hylo hScrit' hW hpR.1 (by ring) hdet herr

theorem contra_large_of_count_328 {n : ℕ} (hn : 2 ^ 30 ≤ n)
    (hp4 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 4)
    (hone : ∀ p q : ℕ,
      p.Prime → p ≠ 2 → 4 * p ^ 2 < n →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) →
      q.Prime → q ≠ 2 → 4 * q ^ 2 < n →
      (∃ t : ℤ, ¬ (q : ℤ) ∣ t ∧ (q : ℤ) ∣ t ^ 2 + (n : ℤ)) → p = q)
    (hcard : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 5 + (5 * 5 / Real.sqrt (n : ℝ)) * (X : ℝ)) : False := by
  have hp8 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      (∃ t : ℤ, ¬ (p : ℤ) ∣ t ∧ (p : ℤ) ∣ t ^ 2 + (n : ℤ)) → n ≤ 4 * p ^ 8 := by
    intro p hp ho ht
    have h4 := hp4 p hp ho ht
    have hpow : p ^ 4 ≤ p ^ 8 := Nat.pow_le_pow_right hp.pos (by decide)
    omega
  have hno4 : ¬ ∃ P : Fin 4 → ℕ, Function.Injective P ∧
      ∀ i : Fin 4, (P i).Prime ∧ P i ≠ 2 ∧ 4 * (P i) ^ 2 < n ∧
        ∃ t : ℤ, ¬ (P i : ℤ) ∣ t ∧ (P i : ℤ) ∣ t ^ 2 + (n : ℤ) := by
    rintro ⟨P, hinj, hP⟩
    have h0 := hP 0
    have h1 := hP 1
    have heq := hone (P 0) (P 1) h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    exact absurd (hinj heq) (by decide)
  have hcard20 : ∀ X : ℕ, 0 < X → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ X ∧
        ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (n : ZMod p) = 0) →
      (P.card : ℝ) ≤ 2 * 20 + (5 * 20 / Real.sqrt (n : ℝ)) * (X : ℝ) := by
    intro X hX P hP
    have h5 := hcard X hX P hP
    have hle : (5 * 5 / Real.sqrt (n : ℝ)) * (X : ℝ) ≤ (5 * 20 / Real.sqrt (n : ℝ)) * (X : ℝ) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)
    linarith
  exact contra_large_of_count_328_base hn hp8 hno4 hcard20

end A328825DetBridge

theorem A328825H1.solved : OMA.R_oeis_a328825_R1.H1 := by
  intro n hn0 h3
  have h03 := Class3Theory.mod4_of_h3 hn0 h3
  have hp4 := fun (p : ℕ) hp ho hs => Class3Theory.bound_fourth_of_h3 (p := p) hn0 h3 hp ho hs
  have hone := fun (p q : ℕ) hp hpo hp2 hps hq hqo hq2 hqs =>
    Class3Theory.at_most_one_small_split_of_h3 (p := p) (q := q) hn0 h3 hp hpo hp2 hps hq hqo hq2 hqs
  by_cases hlt : n < 1073741824
  · exact A328825SmallSieve.small_328_mem hn0 hlt h03 hp4 hone
      (S := OMA.S_oeis_a328825.reducedForms n) (fun _ => Iff.rfl) h3
  · exact (A328825DetBridge.contra_large_of_count_328 (by omega) hp4 hone
      (fun X hX P hP => Class3Theory.count_split_of_h3 hn0 hX h3 P hP)).elim

end H1part

theorem OMA.solution : type_of% @OMA.S_oeis_a328825.main :=
  OMA.R_oeis_a328825_R1.main A328825H1.solved A328825H2.solved
