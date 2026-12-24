import FormalConjectures.ErdosProblems.«409»
import Mathlib

/-!
# A logarithmic improvement for the divisor-sum iteration

For each fixed K and every sufficiently large n, consider any L
consecutive composite inputs starting from n, ending at y after L
steps. We prove

    L ≤ √y − √n − K log(y/n) + 2.

At a terminal prime P the additive error is only one. Moreover for
any u > 0 the count is eventually ≤ (1+u)(√P−√n), including at primes.
The answer uses this root displacement, defined without a prime test.

A slow block of fixed length must consist of products p q of distinct
odd primes p < q. The half sums have the form m+i+kᵢ, with m fixed and
kᵢ small on average. Two consecutive half differences cannot both be
small. Among the large ones, equal kᵢ force equal half differences by
the integer square gap. The lower prime then moves by the index
difference. Choosing the block length L with φ(L)/L small leaves too
few residues to accommodate these primes. This yields arbitrary excess
in the block displacement, which pays for the logarithmic correction.

The block estimate is unconditional. The stopping-time conclusion
uses the stated hypothesis. No claim of termination or bound on P
by a power of the input is made. The sharp one-step result at the
end concerns arbitrary composite inputs, with no condition on their
next terms.
-/

open Finset
open scoped ArithmeticFunction.sigma Nat

namespace DivisorDrift

def nextTerm (x : ℕ) := (∑ d ∈ x.divisors, d) - 1

lemma next_eq : nextTerm = fun x ↦ σ 1 x - 1 := by
  funext x
  rw [nextTerm,ArithmeticFunction.sigma_one_apply]

/-- An even input has a long next step. Give it a small credit so that
a prime square followed by its even successor can pay for both steps. -/
def height (x : ℕ) := if Even x then x + 2*x.sqrt else x

lemma height_ge (x : ℕ) : x ≤ height x := by unfold height; split <;> omega

lemma height_le {x : ℕ} (hx : 400 ≤ x) : 10 * height x ≤ 11 * x := by
  have hs : 20 ≤ x.sqrt := Nat.le_sqrt.mpr hx
  have h := (Nat.mul_le_mul_right x.sqrt hs).trans (Nat.sqrt_le x)
  unfold height
  split <;> omega

lemma grows {x : ℕ} (hx : 1 < x) : x ≤ nextTerm x := by
  have hs : ({x,1} : Finset ℕ) ⊆ x.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    rcases hd with rfl|rfl <;> exact Nat.mem_divisors.mpr ⟨by simp,by omega⟩
  have h := sum_le_sum_of_subset (f:=id) hs
  simp [ne_of_gt hx] at h
  unfold nextTerm
  omega

lemma divisor_jump {x q : ℕ} (hd : q ∣ x) (hq : 1 < q) (hx : q < x) :
    x + q ≤ nextTerm x := by
  have hs : ({q,x,1} : Finset ℕ) ⊆ x.divisors := by
    intro d he
    simp only [mem_insert,mem_singleton] at he
    apply Nat.mem_divisors.mpr
    exact ⟨by rcases he with rfl|rfl|rfl <;> simp_all only [one_dvd,dvd_refl],by omega⟩
  have h := sum_le_sum_of_subset (f:=id) hs
  simp [hx.ne,ne_of_gt hq,show x ≠ 1 by omega] at h
  unfold nextTerm
  omega

lemma large_even {x m : ℕ} (he : Even x) (hx : 400 ≤ x) (hm : 100 ≤ m)
    (hb : m^2 ≤ height x) : height x + 3*m ≤ height (nextTerm x) := by
  obtain ⟨d,hd⟩ := he
  have hu := divisor_jump (q:=d) (x:=x) (by rw [hd,← two_mul]; exact dvd_mul_left _ _)
    (by omega) (by omega)
  have hv := height_le hx
  have hw := height_ge (nextTerm x)
  have hn : 100*m ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hm
  omega

lemma prime_square {p : ℕ} (hp : p.Prime) :
    nextTerm (p*p) = p*p+p := by
  rw [nextTerm,← sq,Nat.divisors_prime_pow hp 2,sum_map]
  simp [sum_range_succ,sq,add_comm,add_left_comm]
  omega

lemma large_square {p m : ℕ} (hp : p.Prime) (he : ¬ Even (p*p))
    (hb : m^2 ≤ height (p*p)) :
    height (p*p) + 3*m ≤ height (nextTerm (p*p)) := by
  have hu := Nat.even_mul_succ_self p
  rw [mul_add,mul_one] at hu
  rw [prime_square hp,height,if_neg he,height,if_pos hu]
  rw [height,if_neg he,← sq] at hb
  have hm := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hb
  have hs : p ≤ (p*p+p).sqrt := Nat.le_sqrt.mpr (by omega)
  omega

lemma double_jump {x p q : ℕ} (he : x=p*q) (hp : 1 < p) (hq : p < q) :
    x+(p+q) ≤ nextTerm x := by
  have hqx : q < x := by nlinarith
  have hs : ({p,q,x,1} : Finset ℕ) ⊆ x.divisors := by
    intro d hd
    simp only [mem_insert,mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_,by omega⟩
    rcases hd with rfl|rfl|rfl|rfl
    · rw [he]; exact dvd_mul_right _ _
    · rw [he]; exact dvd_mul_left _ _
    · exact dvd_refl _
    · exact one_dvd _
  have h := sum_le_sum_of_subset (f:=id) hs
  simp [hq.ne,hqx.ne,show p≠x by omega,hp.ne',show q≠1 by omega,show x≠1 by omega] at h
  unfold nextTerm
  omega

lemma pair_exact {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p<q) :
    nextTerm (p*q) = p*q + (p+q) := by
  simp only [next_eq]
  have hc := (Nat.coprime_primes hp hq).mpr h.ne
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc,
    ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_one_apply,
    hp.sum_divisors,hq.sum_divisors]
  rw [show (p+1)*(q+1) = p*q+(p+q)+1 by ring,Nat.add_sub_cancel]

def middle (x : ℕ) := (x.minFac + x/x.minFac)/2
def gap (x : ℕ) := middle x - x.minFac

structure Shape (L x : ℕ) : Prop where
  prime : x.minFac.Prime
  lower : L < x.minFac
  positive : 1 ≤ gap x
  midpoint : x.minFac + gap x = middle x
  square : (middle x)^2 = height x + (gap x)^2
  advance : height (nextTerm x) = height x + 2*middle x

lemma pair_shape {L x p q : ℕ} (he : x=p*q) (hmin : x.minFac=p)
    (hp : p.Prime) (hq : q.Prime) (h : p<q) (hl : L<p) (hl' : 2<p) :
    Shape L x := by
  have ho := hp.odd_of_ne_two hl'.ne'
  have ho' := hq.odd_of_ne_two (hl'.trans h).ne'
  have hsum := ho.add_odd ho'
  have hn := ho.mul ho'
  have hn' := hn.add_even hsum
  have hhe : height x = x := by rw [he,height,if_neg (Nat.not_even_iff_odd.mpr hn)]
  have hh : height (nextTerm x) = x + (p+q) := by
    rw [he,pair_exact hp hq h,height,if_neg (Nat.not_even_iff_odd.mpr hn')]
  have hm : 2*middle x = p+q := by
    rw [middle,hmin,he,Nat.mul_div_cancel_left _ hp.pos]
    obtain ⟨_,e⟩ := hsum
    omega
  have hg : p + gap x = middle x := by rw [gap,hmin]; omega
  refine ⟨by rw [hmin]; exact hp,by rw [hmin]; exact hl,by omega,
    by rw [hmin,hg],?_,by omega⟩
  rw [hhe,← hg]
  have hq' : q = p + 2*gap x := by omega
  conv_rhs => lhs; rw [he,hq']
  ring

lemma force_primes {x p q m L : ℕ} (hx : x=p*q) (hmin : x.minFac=p)
    (hm : 100 ≤ m) (hl : 3*L < m) (hb : m^2 ≤ x)
    (hq : 1<q) (hu : q ≤ 3*m) : q.Prime ∧ L < p ∧ 2 < p := by
  have hp : m ≤ 3*p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < m)
    linarith only [hx,hb,Nat.mul_le_mul_left p hu]
  refine ⟨?_,by omega,by omega⟩
  by_contra hn
  have hv := Nat.minFac_prime (by omega : q ≠ 1)
  have hd : q.minFac ∣ x := dvd_trans (Nat.minFac_dvd q) (by rw [hx]; exact dvd_mul_left _ _)
  have hlp := Nat.minFac_le_of_dvd hv.two_le hd
  have hq' : p^2 ≤ q := (Nat.pow_le_pow_left (by omega : p ≤ q.minFac) 2).trans
    (Nat.minFac_sq_le_self (by omega) hn)
  have ht : 10*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- At a large height, a step barely above twice the square root must
come from two distinct odd primes. -/
lemma alternatives {L x m : ℕ} (hx : 400 ≤ x) (hn : ¬ x.Prime) (hm : 100 ≤ m)
    (hl : 3*L < m) (hb : m^2 ≤ height x) :
    height x + 2*m ≤ height (nextTerm x) ∧
    (height (nextTerm x) < height x + 3*m → Shape L x) := by
  by_cases he : Even x
  · have := large_even he hx hm hb
    exact ⟨by omega,fun h ↦ (by omega)⟩
  let p := x.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q,hq⟩ : p ∣ x := Nat.minFac_dvd x
  have ht : p^2 ≤ x := Nat.minFac_sq_le_self (by omega) hn
  have hpq : p ≤ q := Nat.le_of_mul_le_mul_left (by rw [← hq,← sq]; exact ht) hp.pos
  rcases hpq.eq_or_lt with rfl | hlt
  · have hv := large_square (m:=m) hp (by rwa [← hq]) (by rwa [← hq])
    rw [← hq] at hv
    exact ⟨by omega,fun h ↦ (by omega)⟩
  have hh : height x = x := by rw [height,if_neg he]
  have h₁ := (double_jump hq hp.one_lt hlt).trans (height_ge (nextTerm x))
  have h₂ : 2*m ≤ p+q := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [hh] at hb
    nlinarith only [hb,hq,Nat.mul_self_le_mul_self (show p ≤ q from hlt.le),
      Nat.mul_le_mul_left p hlt.le,sq_nonneg ((p:ℤ)-q)]
  refine ⟨by omega,?_⟩
  intro hcheap
  have hq' : 1 < q := hp.one_lt.trans hlt
  obtain ⟨h₃,h₄,h₅⟩ := force_primes hq rfl hm hl (by omega) hq' (by omega)
  exact pair_shape hq rfl hp h₃ hlt h₄ h₅

end DivisorDrift

/- The obstruction to a slow sequence of semiprime steps. -/

open Finset
open scoped Nat
namespace DivisorDrift

def excess (x : ℕ → ℕ) (m i : ℕ) := middle (x i) - (m+i)

/-- In a narrow stretch all heights stay within D of a common line.
The symbols m+i and gap give the baseline for the half sum and the
actual half difference of the two prime factors. -/
structure Narrow (x : ℕ → ℕ) (m L D : ℕ) : Prop where
  start : m^2 ≤ height (x 0)
  high : L^2+1 ≤ m
  bot : ∀ i ≤ L, height (x 0) + 2*m*i ≤ height (x i)
  top : ∀ i ≤ L, height (x i) ≤ height (x 0) + 2*m*i + D
  form : ∀ i < L, Shape L (x i)
  path : ∀ i < L, x (i+1) = nextTerm (x i)

variable {x : ℕ → ℕ} {m L D : ℕ}

lemma Narrow.mid (h : Narrow x m L D) {i : ℕ} (hi : i<L) :
    m+i ≤ middle (x i) := by
  have h₁ := h.bot i hi.le
  have h₂ := (h.form i hi).square
  have h₃ := Nat.pow_le_pow_left hi.le 2
  have h₄ := h.high
  have h₅ := h.start
  by_contra! ht
  have h₆ := Nat.pow_le_pow_left (show middle (x i)+1 ≤ m+i from ht) 2
  have h₇ : m ≤ middle (x i) := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by omega)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,Nat.zero_le ((gap (x i))^2),Nat.zero_le i]

lemma Narrow.mid_eq (h : Narrow x m L D) {i : ℕ} (hi : i<L) :
    middle (x i) = m+i+excess x m i :=
  (Nat.add_sub_of_le (h.mid hi)).symm

lemma Narrow.difference (h : Narrow x m L D) {i : ℕ} (hi : i<L) :
    height (x (i+1)) = height (x i) + 2*middle (x i) := by
  rw [h.path i hi,(h.form i hi).advance]

lemma Narrow.telescopes (h : Narrow x m L D) {i : ℕ} (hi : i ≤ L) :
    height (x i) + i = height (x 0) + 2*m*i + i^2 + 2*∑ j ∈ range i, excess x m j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h.difference hi,sum_range_succ,h.mid_eq hi]
    linarith only [ih (by omega)]

lemma gap_bound {a b T : ℕ} (hb : T ≤ b) (h : a^2 ≤ b^2 + T) : a ≤ b := by
  by_contra! h'
  have hh := Nat.pow_le_pow_left h' 2
  linarith only [hh,h,hb,Nat.zero_le b]

/-- Two small half differences in succession would force the two
midpoints to differ by exactly one, and the squares of the half
differences to differ by exactly one as well. -/
lemma Narrow.alternate (h : Narrow x m L D) {T i : ℕ}
    (ht : T^2 ≤ m) (hi : i+1 < L) : T ≤ gap (x i) ∨ T ≤ gap (x (i+1)) := by
  by_contra! hh
  have hi' : i < L := by omega
  have ha := Nat.pow_lt_pow_left hh.1 (by decide : 2 ≠ 0)
  have hb := Nat.pow_lt_pow_left hh.2 (by decide : 2 ≠ 0)
  have h₁ := (h.form i hi').square
  have h₂ := (h.form (i+1) hi).square
  have h₃ := h.difference hi'
  have h₄ := h.mid hi'
  have h₅ := h.mid hi
  have he : middle (x (i+1)) = middle (x i)+1 := by
    apply le_antisymm
    · apply gap_bound (T:=m) (by omega)
      linarith only [ha,hb,h₁,h₂,h₃,ht,Nat.zero_le ((gap (x i))^2)]
    · apply gap_bound (T:=m) (by omega)
      linarith only [ha,hb,h₁,h₂,h₃,ht,Nat.zero_le ((gap (x (i+1)))^2)]
  rw [he] at h₂
  have hn : gap (x (i+1)) ^ 2 = gap (x i) ^ 2 + 1 := by
    linarith only [h₁,h₂,h₃]
  have hle := gap_bound (h.form i hi').positive hn.le
  have := Nat.pow_le_pow_left hle 2
  omega

lemma Narrow.same_gap_le (h : Narrow x m L D) {K T i j : ℕ}
    (ht : (L+K)^2 + D ≤ T) (hi : i<L) (hj : j<L)
    (hk : excess x m i < K) (he : excess x m i = excess x m j)
    (hd : T ≤ gap (x i)) : gap (x j) ≤ gap (x i) := by
  have hi' := (h.form i hi).square
  have hj' := (h.form j hj).square
  rw [h.mid_eq hi] at hi'
  rw [h.mid_eq hj,← he] at hj'
  have hu := h.top i hi.le
  have hl := h.bot j hj.le
  have hsq := Nat.pow_le_pow_left (Nat.add_le_add hj.le hk.le) 2
  apply gap_bound hd
  linarith only [hi',hj',hu,hl,hsq,ht,Nat.zero_le ((i+excess x m i)^2)]

lemma Narrow.inject (h : Narrow x m L D) {K T i j : ℕ}
    (ht : (L+K)^2 + D ≤ T) (hi : i<L) (hj : j<L)
    (hk : excess x m i < K) (he : excess x m i = excess x m j)
    (hdi : T ≤ gap (x i)) (hdj : T ≤ gap (x j))
    (hp : (x i).minFac % L = (x j).minFac % L) : i=j := by
  have hd := le_antisymm (h.same_gap_le ht hj hi (he ▸ hk) he.symm hdj)
    (h.same_gap_le ht hi hj hk he hdi)
  have h₁ := h.mid_eq hi
  have h₂ := h.mid_eq hj
  have h₃ := (h.form i hi).midpoint
  have h₄ := (h.form j hj).midpoint
  have he' : (x i).minFac + j = (x j).minFac + i := by omega
  have hmod : (x i).minFac ≡ (x j).minFac [MOD L] := hp
  have hpp : (x i).minFac = (x j).minFac :=
    hmod.eq_of_abs_lt (abs_lt.mpr ⟨by omega,by omega⟩)
  omega

/-- Among large half differences, small excess values can occur at
most K φ(L) times, even though the primes themselves may be far
larger than the block length L. -/
lemma Narrow.sieve (h : Narrow x m L D) {K T : ℕ}
    (ht : (L+K)^2+D ≤ T) (hl : 0<L) :
    #({i ∈ range L | T ≤ gap (x i) ∧ excess x m i < K}) ≤ K*L.totient := by
  let R := (range L).filter fun r ↦ L.Coprime r
  have hR : #R = L.totient := (Nat.totient_eq_card_coprime L).symm
  conv_rhs => rw [← hR,← card_range K,← card_product]
  apply card_le_card_of_injOn (fun i ↦ (excess x m i,(x i).minFac % L))
  · intro i hi
    obtain ⟨hi,_,hk⟩ := mem_filter.mp hi
    have hp := h.form i (mem_range.mp hi)
    have hc : (x i).minFac.Coprime L :=
      hp.prime.coprime_iff_not_dvd.mpr (fun hd ↦ hp.lower.not_ge (Nat.le_of_dvd hl hd))
    refine mem_product.mpr ⟨mem_range.mpr hk,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hl),?_⟩⟩
    change L.gcd ((x i).minFac % L) = 1
    rw [Nat.gcd_comm,← Nat.gcd_rec L (x i).minFac]
    exact hc.symm
  · intro i hi j hj he
    obtain ⟨hi,hdi,hki⟩ := mem_filter.mp hi
    obtain ⟨hj,hdj,_⟩ := mem_filter.mp hj
    exact h.inject ht (mem_range.mp hi) (mem_range.mp hj) hki
      (Prod.mk.inj he).1 hdi hdj (Prod.mk.inj he).2

lemma Narrow.dense (h : Narrow x m L D) {T : ℕ} (ht : T^2 ≤ m) :
    L ≤ 2 * #({i ∈ range L | T ≤ gap (x i)}) + 1 := by
  let G := {i ∈ range L | T ≤ gap (x i)}
  have hs : range (L-1) ⊆ G ∪ G.image (·-1) := by
    intro i hi
    have hi' := mem_range.mp hi
    rcases h.alternate ht (i:=i) (by omega) with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hi⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i+1,mem_filter.mpr
        ⟨mem_range.mpr (by omega),hi⟩,Nat.add_sub_cancel ..⟩)
  have hh : #(range (L-1)) ≤ #G+#G := (card_le_card hs).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  rw [card_range] at hh
  change L ≤ 2*#G+1
  omega

theorem not_narrow {C K T : ℕ} (hK : K=8*(C+1))
    (hL : 8*K*L.totient<L) (hT : (L+K)^2+D ≤ T)
    (ht : T^2 ≤ m) (hD : D=L^2+C*L) (h : Narrow x m L D) : False := by
  have hl : 0<L := by omega
  have hφ := Nat.totient_pos.mpr hl
  let G := {i ∈ range L | T ≤ gap (x i)}
  let A := {i ∈ range L | T ≤ gap (x i) ∧ excess x m i < K}
  let B := {i ∈ range L | K ≤ excess x m i}
  have h₁ : L ≤ 2*#G+1 := h.dense ht
  have h₂ : #A ≤ K*L.totient := h.sieve hT hl
  have h₃ : G ⊆ A ∪ B := by
    intro i hi
    obtain ⟨hi,hd⟩ := mem_filter.mp hi
    by_cases hk : excess x m i < K
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hd,hk⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,le_of_not_gt hk⟩)
  have h₄ := (card_le_card h₃).trans (card_union_le ..)
  have h₅ : #B*K ≤ ∑ i ∈ range L, excess x m i := by
    have hh : ∑ _i ∈ B, K ≤ ∑ i ∈ B, excess x m i :=
      sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
    rw [sum_const,smul_eq_mul] at hh
    exact hh.trans (sum_le_sum_of_subset (filter_subset ..))
  have h₆ := h.telescopes (le_refl L)
  have h₇ := h.top L le_rfl
  have h₈ : 16*#B ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<C+1)
    rw [hK] at h₅
    linarith only [h₅,h₆,h₇,hD]
  have h₉ := Nat.mul_le_mul_left (8*K) (show 1 ≤ L.totient from hφ)
  rw [mul_one,mul_assoc] at h₉
  rw [mul_assoc] at hL
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/Erdos416.erdos_416.variants.Pillai.lean#L12-L66 (via LTS Wiki)
private theorem totientReal (n : ℕ) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  exact h

-- A finite set of primes outside any prescribed set can have arbitrarily small
-- product of the factors 1 - 1/p, by divergence of the prime reciprocal sum.
private theorem smallTotient (excluded : Finset ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ∉ excluded) ∧
      (q.totient : ℝ) < c * q := by
  classical
  let primeRecip (p : ℕ) : ℝ := if p.Prime then (p : ℝ)⁻¹ else 0
  let remaining (p : ℕ) : ℝ := if p.Prime ∧ p ∉ excluded then (p : ℝ)⁻¹ else 0
  let discarded (p : ℕ) : ℝ := if p ∈ excluded then primeRecip p else 0
  have hdiscard : Summable discarded :=
    summable_of_ne_finset_zero (s := excluded) fun p hp => by simp [discarded, hp]
  have hnot : ¬ Summable remaining := by
    intro h
    apply not_summable_one_div_on_primes
    convert h.add hdiscard using 1
    funext p
    by_cases hpr : p.Prime <;> by_cases hp : p ∈ excluded <;>
      simp [remaining, discarded, primeRecip, Set.indicator, hpr, hp, one_div]
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, -Real.log c < ∑ p ∈ s, remaining p := by
    by_contra! h
    exact hnot (summable_of_sum_le (fun p => by
      dsimp [remaining]
      split <;> positivity) h)
  let primes := s.filter fun p => p.Prime ∧ p ∉ excluded
  have hprime (p : ℕ) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2.1
  have hsum : -Real.log c < ∑ p ∈ primes, (p : ℝ)⁻¹ := by
    simpa only [primes, sum_filter, remaining] using hs
  let q := ∏ p ∈ primes, p
  have hq : 0 < q := prod_pos (fun p hp => (hprime p hp).pos)
  have hqf : q.primeFactors = primes := Nat.primeFactors_prod hprime
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hqf]
    exact fun p hp => (mem_filter.mp hp).2.2
  · have bound : ∏ p ∈ primes, (1 - (p : ℝ)⁻¹) < c := by
      calc
        _ ≤ ∏ p ∈ primes, Real.exp (-(p : ℝ)⁻¹) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).one_lt.le
            exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp')
          · intro p hp
            simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(p : ℝ)⁻¹)
        _ = Real.exp (-(∑ p ∈ primes, (p : ℝ)⁻¹)) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
        _ < c := by
          rw [← Real.exp_log hc]
          exact Real.exp_lt_exp.mpr (by linarith)
    rw [totientReal, hqf, mul_comm c]
    exact mul_lt_mul_of_pos_left bound (by exact_mod_cast hq)

lemma modulus (K : ℕ) : ∃ L, 8*K*L.totient < L := by
  obtain ⟨q,hq,_,hh⟩ := smallTotient ∅
    (by positivity : (0:ℝ) < 1/(8*(K:ℝ)+1))
  refine ⟨q,?_⟩
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity)] at hh
  have : (8:ℝ)*K*q.totient < q := by
    linarith only [hh,Nat.cast_nonneg (α:=ℝ) q.totient]
  exact_mod_cast this

end DivisorDrift

/- Uniform bounds on stretches of composite inputs. -/

namespace DivisorDrift

def Stretch (n r : ℕ) := ∀ i < r, ¬ (nextTerm^[i] n).Prime

lemma above {n : ℕ} (hn : 1 < n) (i : ℕ) : n ≤ nextTerm^[i] n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (grows (hn.trans_le ih))

lemma Stretch.shorten {n r : ℕ} (h : Stretch n r) {i : ℕ} (hi : i ≤ r) : Stretch n i :=
  fun k hk ↦ h k (hk.trans_le hi)

lemma Stretch.shift {n r : ℕ} (h : Stretch n r) (i : ℕ) :
    Stretch (nextTerm^[i] n) (r-i) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact h _ (by omega)

lemma fixed_slope {x : ℕ → ℕ} {m L : ℕ}
    (h : ∀ i < L, height (x i) + 2*m ≤ height (x (i+1)))
    {i j : ℕ} (hi : i ≤ j) (hj : j ≤ L) :
    height (x i) + 2*m*(j-i) ≤ height (x j) := by
  induction j,hi using Nat.le_induction with
  | base => simp
  | succ j hr ih =>
    rw [show j+1-i=j-i+1 by omega,mul_add,mul_one]
    have h₁ := ih (by omega)
    have h₂ := h j hj
    omega

lemma uniform_slope {n r m : ℕ} (hn : 400 ≤ n) (h : Stretch n r)
    (hm : 100 ≤ m) (hx : m^2 ≤ height n) :
    ∀ i < r, height (nextTerm^[i] n) + 2*m ≤ height (nextTerm^[i+1] n) := by
  intro i hi
  induction i with
  | zero =>
    simpa using (alternatives (L:=0) hn (h _ hi) hm (by omega) hx).1
  | succ i ih =>
    have h₁ := above (by omega : 1 < n) (i+1)
    have hs : m^2 ≤ height (nextTerm^[i+1] n) := by
      have h₂ := ih (by omega)
      have h₃ := above (by omega : 1 < n) i
      have h₄ := height_ge (nextTerm^[i] n)
      by_cases hb : m ≤ n.sqrt
      · have h₅ := Nat.le_sqrt.mp hb
        rw [← sq] at h₅
        omega
      · unfold height at hx
        split at hx <;> omega
    rw [Function.iterate_succ_apply' nextTerm (i+1)]
    exact (alternatives (L:=0) (hn.trans h₁) (h _ hi) hm (by omega) hs).1

/-- Arbitrarily large excess over the basic quadratic displacement
on a suitable *fixed* number of steps. -/
theorem fast_blocks (C : ℕ) : ∃ L > 0, ∃ N : ℕ, ∀ n ≥ N, Stretch n L →
    height n + 2*(height n).sqrt*L + L^2 + C*L < height (nextTerm^[L] n) := by
  let K := 8*(C+1)
  obtain ⟨L,hL⟩ := modulus K
  have hl : 0 < L := by omega
  let D := L^2+C*L
  let T := (L+K)^2+D
  let B := T^2+D+L^2+3*L+1000
  refine ⟨L,hl,B^2,?_⟩
  intro n hn h
  let m := (height n).sqrt
  have hB : B ≤ m := Nat.le_sqrt.mpr (by rw [← sq]; exact hn.trans (height_ge n))
  have h₁ : 400 ≤ n := by
    have := Nat.pow_le_pow_left (by unfold B; omega : 1000 ≤ B) 2
    omega
  have hm : 100 ≤ m := by unfold B at hB; omega
  have hbh : m^2 ≤ height n := by rw [sq]; exact Nat.sqrt_le _
  let x (i : ℕ) := nextTerm^[i] n
  have hs : ∀ i < L, height (x i) + 2*m ≤ height (x (i+1)) :=
    uniform_slope h₁ h hm hbh
  have hbot (i : ℕ) (hi : i ≤ L) : height (x 0) + 2*m*i ≤ height (x i) := by
    simpa only [Nat.sub_zero] using fixed_slope hs (Nat.zero_le i) hi
  by_contra! hf
  have hend : height (x L) ≤ height (x 0) + 2*m*L + D := by
    unfold D
    rw [← add_assoc]
    exact hf
  have htop (i : ℕ) (hi : i ≤ L) : height (x i) ≤ height (x 0)+2*m*i+D := by
    have ht := fixed_slope hs hi le_rfl
    have he := congrArg (fun a ↦ 2*m*a) (Nat.sub_add_cancel hi)
    rw [mul_add] at he
    omega
  apply not_narrow (x:=x) (C:=C) (K:=K) (m:=m) (D:=D) (T:=T) rfl hL le_rfl
    (by unfold B at hB; omega) rfl
  refine ⟨hbh,by unfold B at hB; omega,hbot,htop,?_,fun i _ ↦
    Function.iterate_succ_apply' nextTerm i n⟩
  intro i hi
  have hu := htop (i+1) hi
  rw [mul_add,mul_one] at hu
  have hb := hbot i hi.le
  have hd : 400 ≤ x i := h₁.trans (above (by omega) i)
  have h₀ : m^2 ≤ height (x 0) := hbh
  have hm' : m^2 ≤ height (x i) := by omega
  apply (alternatives hd (h _ hi) hm (by unfold B at hB; omega : 3*L < m) hm').2
  rw [show nextTerm (x i) = x (i+1) from (Function.iterate_succ_apply' nextTerm i n).symm]
  unfold B at hB
  omega

end DivisorDrift

/- Converting the additive block improvement to logarithmic savings. -/

open Real
namespace DivisorDrift

noncomputable def root (n : ℕ) := √(height n : ℝ)
noncomputable def credit (k a : ℝ) := a-k*Real.log a

lemma root_sq (x : ℕ) : root x ^ 2 = height x := Real.sq_sqrt (by positivity)

lemma root_bounds (n : ℕ) :
    ((height n).sqrt:ℝ) ≤ root n ∧ root n < (height n).sqrt+1 := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast (by rw [sq]; exact Nat.sqrt_le _ : (height n).sqrt^2 ≤ height n)
  · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    exact_mod_cast Nat.lt_succ_sqrt' (height n)

lemma ordinary_bounds (n : ℕ) : √(n:ℝ) ≤ root n ∧ root n ≤ √(n:ℝ)+1 := by
  have h₁ : ((n.sqrt):ℝ) ≤ √(n:ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le _ : n.sqrt^2 ≤ n))
  constructor
  · exact Real.sqrt_le_sqrt (by exact_mod_cast height_ge n)
  · apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    have h₂ : (height n:ℝ) ≤ n+2*(n.sqrt:ℝ) := by
      exact_mod_cast (by unfold height; split <;> omega : height n ≤ n+2*n.sqrt)
    linarith only [h₁,h₂,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]

lemma slope {a b k : ℝ} (ha : 0<a) (hb : a ≤ b) (hk : 0 ≤ k) :
    (b-a)*(1-k/a) ≤ credit k b - credit k a := by
  have hc : 0<b := ha.trans_le hb
  have hl := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at hl
  unfold credit
  have hh := mul_le_mul_of_nonneg_left hl hk
  field_simp at hh ⊢
  linarith only [hh]

lemma credit_mono {a b k : ℝ} (ha : 0<a) (hb : a ≤ b) (hk : 0 ≤ k) (hl : k≤a) :
    credit k a ≤ credit k b := by
  have hd := mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ((div_le_one ha).mpr hl))
  exact sub_nonneg.mp (hd.trans (slope ha hb hk))

lemma long_drift {a b k r : ℝ} (ha : 0<a) (hb : 0≤b) (hk : 0≤k) (hr : 0≤r)
    (hl : r≤a) (hka : 2*k ≤ a)
    (h : (a+r)^2+10*k*r ≤ b^2) : credit k a + r ≤ credit k b := by
  let z := 2*k*r/a
  have hz : 0 ≤ z := by unfold z; positivity
  have he : z*a = 2*k*r := div_mul_cancel₀ _ ha.ne'
  have hzr : z ≤ r := le_of_mul_le_mul_right (by
    rw [he,mul_comm r a]; exact mul_le_mul_of_nonneg_right hka hr) ha
  have hba : a+r+z ≤ b := by
    apply (pow_le_pow_iff_left₀ (by positivity) hb (by decide : 2 ≠ 0)).mp
    have ht : z*(2*r+z) ≤ z*(3*a) :=
      mul_le_mul_of_nonneg_left (by linarith) hz
    linarith only [h,ht,he]
  have hfac : 0 ≤ 1-k/a := sub_nonneg.mpr ((div_le_one ha).mpr (by linarith))
  have h₁ := mul_le_mul_of_nonneg_right (show r+z ≤ b-a by linarith) hfac
  have h₂ : r ≤ (r+z)*(1-k/a) := by
    field_simp
    linarith only [he,mul_le_mul_of_nonneg_left hzr hk]
  linarith only [h₂,h₁,slope ha (by linarith : a ≤ b) hk]

lemma short_drift {a b k r : ℝ} (ha : 0<a) (hb : 0≤b) (hk : 0≤k) (hr : 1≤r)
    (hl : (r+1)^2≤a) (hka : 2*k*r ≤ a)
    (h : a^2+2*(a-1)*r ≤ b^2) : credit k a + r ≤ credit k b + 1 := by
  have ha' : 0 ≤ a+r-1/2 := by linarith
  have hba : a+r-1/2 ≤ b := by
    apply (pow_le_pow_iff_left₀ ha' hb (by decide : 2 ≠ 0)).mp
    linarith only [h,hl,hr]
  have hfac : 0 ≤ 1-k/a := sub_nonneg.mpr ((div_le_one ha).mpr (by nlinarith))
  have h₁ := mul_le_mul_of_nonneg_right (show r-1/2 ≤ b-a by linarith) hfac
  have h₂ : r-1 ≤ (r-1/2)*(1-k/a) := by
    field_simp
    linarith only [hka,hk]
  linarith only [h₂,h₁,slope ha (by linarith : a ≤ b) hk]

lemma save_blocks (k : ℕ) : ∃ L > 0, ∃ N : ℕ, ∀ n ≥ N, Stretch n L →
    credit k (root n) + L ≤ credit k (root (nextTerm^[L] n)) := by
  obtain ⟨L,hL,N,H⟩ := fast_blocks (10*k+2)
  refine ⟨L,hL,max N ((2*k+L+1)^2),?_⟩
  intro n hn hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  have hh : (2:ℝ)*k+L+1 ≤ root n :=
    (Real.le_sqrt_of_sq_le (by exact_mod_cast h₂)).trans (ordinary_bounds n).1
  have h₃ : (height n:ℝ) + 2*(height n).sqrt*L + (L:ℝ)^2 + (10*(k:ℝ)+2)*L <
      (height (nextTerm^[L] n):ℝ) := by exact_mod_cast H n h₁ hs
  apply long_drift (by linarith) (by unfold root; positivity) (by positivity)
    (by positivity) (by linarith) (by linarith)
  have h₄ := mul_le_mul_of_nonneg_right (root_bounds n).2.le (Nat.cast_nonneg (α:=ℝ) L)
  rw [root_sq]
  linarith only [h₃,h₄,root_sq n]

lemma quadratic {n r : ℕ} (hn : 10000 ≤ n) (hs : Stretch n r) :
    height n + 2*(height n).sqrt*r ≤ height (nextTerm^[r] n) := by
  have hm : 100 ≤ (height n).sqrt := Nat.le_sqrt.mpr (hn.trans (height_ge _))
  have hu := uniform_slope (by omega : 400 ≤ n) hs hm
    (by rw [sq]; exact Nat.sqrt_le _)
  have hh := fixed_slope (x:=fun i ↦ nextTerm^[i] n) hu (Nat.zero_le r) le_rfl
  simpa only [Function.iterate_zero_apply,Nat.sub_zero] using hh

lemma incomplete (k L : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ r < L, Stretch n r →
    credit k (root n) + r ≤ credit k (root (nextTerm^[r] n)) + 1 := by
  let B := 100+(L+1)^2+2*k*L
  refine ⟨B^2,?_⟩
  intro n hn r hr hs
  rcases Nat.eq_zero_or_pos r with rfl|hr'
  · simp
  have hB : 100 ≤ B := by unfold B; omega
  have hn' : 10000 ≤ n := (Nat.pow_le_pow_left hB 2).trans hn
  have ha : (B:ℝ) ≤ root n :=
    (Real.le_sqrt_of_sq_le (by exact_mod_cast hn)).trans (ordinary_bounds n).1
  have hh : (height n:ℝ)+2*(height n).sqrt*r ≤ (height (nextTerm^[r] n):ℝ) :=
    by exact_mod_cast quadratic hn' hs
  have h₁ : (r+1:ℝ)^2 ≤ B := by
    exact_mod_cast ((Nat.pow_le_pow_left (Nat.add_le_add_right hr.le 1) 2).trans
      (by unfold B; omega : (L+1)^2 ≤ B))
  have h₂ : (2:ℝ)*k*r ≤ B := by
    exact_mod_cast ((Nat.mul_le_mul_left (2*k) hr.le).trans
      (by unfold B; omega : 2*k*L ≤ B))
  have hpos : 0 < root n := (by positivity : (0:ℝ) < B).trans_le ha
  apply short_drift hpos (by unfold root; positivity) (by positivity)
    (by exact_mod_cast hr') (h₁.trans ha) (h₂.trans ha)
  have h₃ := mul_le_mul_of_nonneg_right (root_bounds n).2.le (Nat.cast_nonneg (α:=ℝ) r)
  rw [root_sq,root_sq]
  linarith only [h₃,hh]

theorem save_all (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ r, Stretch n r →
    credit k (root n) + r ≤ credit k (root (nextTerm^[r] n)) + 1 := by
  obtain ⟨L,hL,N,h⟩ := save_blocks k
  obtain ⟨M,h'⟩ := incomplete k L
  refine ⟨N+M+2,?_⟩
  intro n hn r
  induction r using Nat.strong_induction_on generalizing n with
  | h r ih =>
    intro hs
    rcases lt_or_ge r L with hr | hr
    · exact h' n (by omega) r hr hs
    have hu := h n (by omega) (hs.shorten hr)
    have h₁ := above (by omega : 1<n) L
    have hv := ih (r-L) (by omega) (nextTerm^[L] n) (by omega) (hs.shift L)
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hr,Nat.cast_sub hr] at hv
    linarith only [hu,hv]

/-- Uniform in the number of steps and without a termination hypothesis.
The coefficient of log(y/n) can be arbitrarily large. The threshold
on the starting point may depend on this coefficient. -/
theorem log_saving (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N, ∀ r, Stretch n r →
    (r:ℝ) + √(n:ℝ) + k * Real.log ((nextTerm^[r] n:ℝ)/n) ≤
    √(nextTerm^[r] n:ℝ) + 2 := by
  obtain ⟨N,h⟩ := save_all (2*k)
  refine ⟨N+(2*k+2)^2,?_⟩
  intro n hn r hs
  let y := nextTerm^[r] n
  have hbig : (2*k+2)^2 ≤ n := by omega
  have h₁ : 1 < n := by nlinarith only [hbig,Nat.zero_le k]
  have hy : n ≤ y := above h₁ r
  have hk : (2:ℝ)*k+2 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hbig)
  have hn' : 0 < (n:ℝ) := by positivity
  have hy' : 0 < (y:ℝ) := hn'.trans_le (by exact_mod_cast hy)
  have h₀ := credit_mono (Real.sqrt_pos.mpr hn') (ordinary_bounds n).1
    (by positivity : 0 ≤ 2*(k:ℝ)) (by linarith)
  have h₂ := Real.log_le_log (Real.sqrt_pos.mpr hy') (ordinary_bounds y).1
  have h₃ := h n (by omega) r hs
  change credit _ _ + _ ≤ credit _ (root y) + 1 at h₃
  unfold credit at h₀ h₃
  push_cast at h₃
  change (r:ℝ) + √(n:ℝ) + k*Real.log ((y:ℝ)/n) ≤ √(y:ℝ)+2
  rw [Real.log_div hy'.ne' hn'.ne']
  rw [Real.log_sqrt hn'.le] at h₀
  rw [Real.log_sqrt hy'.le] at h₂
  linarith only [h₀,h₃,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k),
    (ordinary_bounds y).2]

end DivisorDrift

/- A bound with leading coefficient approaching one. -/

open Real Filter Finset
open scoped Asymptotics

namespace DivisorDrift

def Counts (c : ℕ → ℕ) :=
  ∀ n > 1, IsLeast {r | (nextTerm^[r] n).Prime} (c n)

/-- Sum the changes of square root. A terminating orbit gives
√P − √n with P its final value. The definition uses no test for
primality or minimization over times. -/
noncomputable def displacement (n : ℕ) : ℝ :=
  ∑' i : ℕ, (√(nextTerm^[i+1] n : ℝ) - √(nextTerm^[i] n : ℝ))

lemma displacement_eq {n r : ℕ} (h : (nextTerm^[r] n).Prime) :
    displacement n = √(nextTerm^[r] n:ℝ) - √(n:ℝ) := by
  have hf : nextTerm (nextTerm^[r] n) = nextTerm^[r] n := by
    rw [nextTerm,h.sum_divisors,Nat.add_sub_cancel]
  unfold displacement
  rw [tsum_eq_sum (s:=range r)]
  · exact sum_range_sub (fun i ↦ √(nextTerm^[i] n:ℝ)) r
  · intro i hi
    have hr : r ≤ i := le_of_not_gt (mt mem_range.mpr hi)
    have he : nextTerm^[i] n = nextTerm^[r] n := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
      rw [hj,add_comm,Function.iterate_add_apply,Function.iterate_fixed hf]
    rw [Function.iterate_succ_apply',he,hf,sub_self]

lemma before {c : ℕ → ℕ} (hc : Counts c) {n : ℕ} (hn : 1<n) :
    Stretch n (c n) := fun _ hi hp ↦ hi.not_ge ((hc n hn).2 hp)

lemma prime_height {n : ℕ} (hp : n.Prime) (hn : 2<n) : height n = n :=
  if_neg (Nat.not_even_iff_odd.mpr (hp.odd_of_ne_two hn.ne'))

lemma terminal_saving (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r : ℕ, Stretch n r → (nextTerm^[r] n).Prime →
      (r:ℝ) + k*Real.log ((nextTerm^[r] n:ℝ)/n) ≤ displacement n + 1 := by
  obtain ⟨N,h⟩ := save_all (2*k)
  refine ⟨N+(2*k+3)^2,?_⟩
  intro n hn r hs hp
  let y := nextTerm^[r] n
  have hbig : (2*k+3)^2 ≤ n := by omega
  have h₁ : 2 < n := by nlinarith only [hbig,Nat.zero_le k]
  have hy : n ≤ y := above (by omega) r
  have hk : (2:ℝ)*k+3 ≤ √(n:ℝ) := Real.le_sqrt_of_sq_le (by exact_mod_cast hbig)
  have hn' : 0 < (n:ℝ) := by positivity
  have hy' : 0 < (y:ℝ) := hn'.trans_le (by exact_mod_cast hy)
  have h₀ := credit_mono (Real.sqrt_pos.mpr hn') (ordinary_bounds n).1
    (by positivity : 0 ≤ 2*(k:ℝ)) (by linarith)
  have h₃ := h n (by omega) r hs
  have hr : root (nextTerm^[r] n) = √(y:ℝ) := by rw [root,prime_height hp (h₁.trans_le hy)]
  rw [hr] at h₃
  unfold credit at h₀ h₃
  push_cast at h₃
  rw [displacement_eq hp,Real.log_div hy'.ne' hn'.ne']
  rw [Real.log_sqrt hn'.le] at h₀
  rw [Real.log_sqrt hy'.le] at h₃
  change (r:ℝ) + k*(Real.log (y:ℝ) - Real.log (n:ℝ)) ≤ √(y:ℝ) - √(n:ℝ) + 1
  linarith only [h₀,h₃]

lemma short_ratio {n r : ℕ} {u : ℝ} (hn : 10000 ≤ n) (hu : 0 < u)
    (he : (r:ℝ) ≤ 1/u+1) (hl : 1+(1/u+1) ≤ u*(√(n:ℝ)-1))
    (hs : Stretch n r) (hp : (nextTerm^[r] n).Prime) :
    (r:ℝ) ≤ (1+u) * displacement n := by
  let y := nextTerm^[r] n
  have ht : (2:ℕ)<y := lt_of_lt_of_le (by omega : 2<n) (above (by omega) r)
  have hh := quadratic hn hs
  rw [prime_height hp ht] at hh
  have hh' : (n:ℝ) + 2*(height n).sqrt*r ≤ (y:ℝ) := by
    have hi := height_ge n
    exact_mod_cast (show n + 2*(height n).sqrt*r ≤ y by unfold y; omega)
  have hr := (ordinary_bounds n).1.trans_lt (root_bounds n).2
  have hsq : (√(n:ℝ)+r/(1+u))^2 ≤ (y:ℝ) := by
    let a := (r:ℝ)/(1+u)
    have ha : 0 ≤ a := by unfold a; positivity
    have h₁ : a*(1+u)=r := div_mul_cancel₀ _ (by positivity)
    have h₂ : a ≤ r := by nlinarith only [h₁,ha,hu]
    have h₃ : 2*√(n:ℝ) + a ≤ 2*(height n).sqrt*(1+u) := by
      have h₄ := mul_le_mul_of_nonneg_left hr.le hu.le
      linarith only [h₂,h₄,hr,he,hl,hu]
    have h₄ := mul_le_mul_of_nonneg_right h₃ ha
    change (√(n:ℝ)+a)^2 ≤ _
    linarith only [hh',h₄,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
      congrArg (fun t ↦ 2*((height n).sqrt:ℝ)*t) h₁]
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [displacement_eq hp,mul_comm]
  apply (div_le_iff₀ (by positivity : 0 < 1+u)).mp
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact hroot)

theorem leading {c : ℕ → ℕ} (hc : Counts c) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ n in atTop, (c n : ℝ) ≤ (1+u)*displacement n := by
  obtain ⟨N,h⟩ := terminal_saving 0
  have ht : Tendsto (fun n : ℕ ↦ √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000,eventually_ge_atTop N,
    ht.eventually_ge_atTop ((2+1/u)/u+1)] with n hn hn' hbig
  have h₁ := before hc (by omega : 1<n)
  have h₂ := (hc n (by omega)).1
  have h₃ := h n hn' _ h₁ h₂
  simp only [Nat.cast_zero,zero_mul,add_zero] at h₃
  by_cases h₄ : (c n:ℝ) ≤ 1/u+1
  · have he : 1+(1/u+1) ≤ u*(√(n:ℝ)-1) := by
      have h₅ := (div_le_iff₀ hu).mp (show (2+1/u)/u ≤ √(n:ℝ)-1 by linarith)
      linarith
    exact short_ratio hn hu h₄ he h₁ h₂
  · have h₅ := (div_le_iff₀ hu).mp (show 1/u ≤ displacement n by linarith)
    linarith


lemma close_primes {u : ℝ} (hu : 0<u) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ (q:ℝ) < (1+u)*p := by
  by_contra! h
  have sum {S : Finset ℕ} (hS : ∀ p ∈ S, N ≤ p ∧ p.Prime) :
      ∀ t : ℝ, 0<t → (∀ p ∈ S, t ≤ p) →
      ∑ p ∈ S, (1:ℝ)/p ≤ (1+u)/(u*t) := by
    induction S using Finset.induction_on_min with
    | empty =>
      intro t ht _
      rw [sum_empty]
      positivity
    | insert p S hp ih =>
      intro t ht hl
      have h₁ := hl p (mem_insert_self ..)
      obtain ⟨h₂,h₃⟩ := hS p (mem_insert_self ..)
      have hp' : 0 < (p:ℝ) := ht.trans_le h₁
      have hx := ih (fun q hq ↦ hS q (mem_insert_of_mem hq))
        ((1+u)*p) (by positivity) (fun q hq ↦ h p q h₂ (hp q hq) h₃
          (hS q (mem_insert_of_mem hq)).2)
      rw [sum_insert (fun h' ↦ (hp p h').false)]
      calc
        _ ≤ 1/(p:ℝ) + (1+u)/(u*((1+u)*p)) := by linarith
        _ = (1+u)/(u*p) := by field_simp; ring
        _ ≤ _ := by gcongr
  obtain ⟨b,hb⟩ := exists_nat_gt (2*(1+u)/u)
  let k := N+b+1
  let S := (4^(k.primesBelow.card+1)).succ.primesBelow \ k.primesBelow
  have h₁ (p : ℕ) (hp : p ∈ S) : k ≤ p ∧ p.Prime := by
    obtain ⟨h₂,h₃⟩ := Finset.mem_sdiff.mp hp
    have h₄ := Nat.prime_of_mem_primesBelow h₂
    exact ⟨le_of_not_gt fun hl ↦ h₃ (Nat.mem_primesBelow.mpr ⟨hl,h₄⟩),h₄⟩
  have hk : 0<(k:ℝ) := by unfold k; positivity
  have h₂ := sum (S:=S) (fun p hp ↦ ⟨(by unfold k; omega : N ≤ k).trans (h₁ p hp).1,
    (h₁ p hp).2⟩) k hk (fun p hp ↦ by exact_mod_cast (h₁ p hp).1)
  have h₃ := (one_half_le_sum_primes_ge_one_div k).trans h₂
  have hb' : (b:ℝ) ≤ k := by exact_mod_cast (by unfold k; omega : b ≤ k)
  have hh := (div_lt_iff₀ hu).mp (hb.trans_le hb')
  have ht := (le_div_iff₀ (by positivity : 0<u*(k:ℝ))).mp h₃
  linarith

/-- The one-step square-root velocity, with the small even correction,
becomes at least 1−ε uniformly on composite inputs. -/
theorem local_lower {u : ℝ} (hu : 0<u) :
    ∀ᶠ n : ℕ in atTop, ¬n.Prime → 1-u ≤ root (nextTerm n) - root n := by
  have ht : Tendsto (fun n : ℕ ↦ √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 10000,ht.eventually_ge_atTop (2/u)] with n hn hl
  intro hp
  have hm : 100 ≤ (height n).sqrt := Nat.le_sqrt.mpr (hn.trans (height_ge _))
  have h := (alternatives (L:=0) (by omega : 400 ≤ n) hp hm (by omega)
    (by rw [sq]; exact Nat.sqrt_le _)).1
  have h' : (height n:ℝ) + 2*(height n).sqrt ≤ (height (nextTerm n):ℝ) :=
    by exact_mod_cast h
  have hr := (root_bounds n).2
  have hs := (div_le_iff₀ hu).mp (hl.trans (ordinary_bounds n).1)
  by_cases h₁ : u ≤ 1
  · have h₂ : (1-u)^2 ≤ 1 := by nlinarith
    have h₃ : (root n+(1-u))^2 ≤ (height (nextTerm n):ℝ) := by
      linarith only [h',hs,h₂,hr,root_sq n]
    have h₄ : root n+(1-u) ≤ root (nextTerm n) := Real.le_sqrt_of_sq_le h₃
    linarith
  · have h₃ : root n ≤ root (nextTerm n) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- The constant one for individual adjusted steps cannot be increased.
This makes no assertion about primality of the following term. -/
theorem local_upper {u : ℝ} (hu : 0<u) (N : ℕ) :
    ∃ n ≥ N, ¬n.Prime ∧ root (nextTerm n) - root n < 1+u := by
  obtain ⟨p,q,hp,hq,h₁,h₂,h₃⟩ := close_primes hu (N+3)
  have ho := h₁.odd_of_ne_two (by omega)
  have ho' := h₂.odd_of_ne_two (by omega)
  have he := (ho.mul ho').add_even (ho.add_odd ho')
  have hmul := Nat.mul_le_mul_left p h₂.one_lt.le
  refine ⟨p*q,by omega,Nat.not_prime_mul h₁.ne_one h₂.ne_one,?_⟩
  have hh : height (nextTerm (p*q)) = p*q+(p+q) := by
    rw [pair_exact h₁ h₂ hq,height,if_neg (Nat.not_even_iff_odd.mpr he)]
  have h₄ : (p:ℝ) ≤ √(↑(p*q:ℕ):ℝ) := Real.le_sqrt_of_sq_le
    (by exact_mod_cast (show p^2 ≤ p*q by rw [sq]; exact Nat.mul_le_mul_left p hq.le))
  have h₅ := h₄.trans (ordinary_bounds (p*q)).1
  have ht : root (nextTerm (p*q)) < root (p*q)+(1+u) := by
    apply (Real.sqrt_lt' (by unfold root; positivity)).mpr
    rw [hh]
    have hsq : (↑(p*q:ℕ):ℝ) ≤ root (p*q)^2 := by rw [root_sq]; exact_mod_cast height_ge _
    push_cast at hsq ⊢
    linarith only [h₃,hsq,mul_le_mul_of_nonneg_right h₅ (by positivity : 0 ≤ 1+u),
      mul_nonneg hu.le (Nat.cast_nonneg (α:=ℝ) p),sq_nonneg (1+u)]
  linarith

end DivisorDrift

noncomputable def OMA.answer : ℕ → ℝ := DivisorDrift.displacement

theorem OMA.solution :
    Erdos409.erdos_409.variants.sigma_isBigO.answer = OMA.answer →
    type_of% @Erdos409.erdos_409.variants.sigma_isBigO := by
  intro h
  rw [h]
  intro c hc
  have h₁ : DivisorDrift.Counts c := by
    unfold DivisorDrift.Counts
    rw [DivisorDrift.next_eq]
    exact hc
  refine Asymptotics.isBigO_iff.mpr ⟨1+1,?_⟩
  filter_upwards [DivisorDrift.leading h₁ (by norm_num : (0:ℝ)<1)] with n hn
  simp only [Real.norm_eq_abs,Nat.abs_cast]
  exact hn.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
