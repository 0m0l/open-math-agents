import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1
import Mathlib

/-!
# Logarithmic sparsity of deficient repeated primes

The statement and the split at large prime squares are due to @Pixelstorm44, who
suggested a binomial-distribution estimate in the parent reduction. The proof
was developed by @RGerhardt-Pressmind with Codex (GPT-6), merged as #91016.
It uses disjoint blocks of base-p digits, each with twice as many positions
as the desired binary saving. The elementary square-divisor estimates are
from @yuka30240, and the injection from high digits to Kummer carries uses the
digit-remainder calculation of @pmaster in the polynomial-lift reduction.
@AlfredMelson independently checked the same digit-block strategy in the
project discussion.
-/

open Finset
open scoped Classical

namespace OMA.SparseRepeated

/-- A block contains a payment if doubling one of its digits starts a carry. -/
def low (p ℓ q : ℕ) : Prop := ∀ j < ℓ, 2 * ((q / p ^ j) % p) < p

/-- All low digits of a complete block have at most ceil(p/2) choices apiece. -/
theorem low_count (p ℓ M : ℕ) (_hp : 0 < p) :
    ((range (p^ℓ * M)).filter (low p ℓ)).card ≤ ((p+1)/2)^ℓ*M := by
  classical
  induction ℓ with
  | zero => simpa using card_filter_le (range M) (low p 0)
  | succ ℓ ih =>
    let short := (range (p^ℓ*M)).filter (low p ℓ)
    have sub : ((range (p^(ℓ+1)*M)).filter (low p (ℓ+1))).card ≤
        (short ×ˢ range ((p+1)/2)).card := by
      apply card_le_card_of_injOn (fun q => (q/p,q%p))
      · intro q hq
        obtain ⟨hb,hl⟩ := mem_filter.mp hq
        have hr := mem_range.mp hb
        apply mem_product.mpr
        constructor
        · refine mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul ?_), ?_⟩
          · simpa only [pow_succ', Nat.mul_assoc] using hr
          · intro j hj
            have hd := hl (j+1) (by omega)
            simpa only [Nat.div_div_eq_div_mul, pow_succ'] using hd
        · apply mem_range.mpr
          change q % p < (p + 1) / 2
          have hh := hl 0 (by omega)
          simp only [pow_zero, Nat.div_one] at hh
          omega
      · intro a _ b _ equ
        have hh : a/p = b/p := congrArg Prod.fst equ
        have hr : a%p = b%p := congrArg Prod.snd equ
        rw [← Nat.div_add_mod a p, hh, hr, Nat.div_add_mod]
    rw [card_product, card_range] at sub
    exact sub.trans (calc
      short.card * ((p+1)/2) ≤ (((p+1)/2)^ℓ*M) * ((p+1)/2) := Nat.mul_le_mul_right _ ih
      _ = ((p+1)/2)^(ℓ+1)*M := by rw [pow_succ]; ac_rfl)

/-- Locate an all-low block at offset 'a', allowing all choices for the digits below it. -/
theorem shifted_low_count (p ℓ a M : ℕ) (hp : 0 < p) :
    ((range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))).card ≤
      p^a * (((p+1)/2)^ℓ*M) := by
  classical
  let src := (range (p^a * (p^ℓ*M))).filter (fun n => low p ℓ (n/p^a))
  let dst := (range (p^ℓ*M)).filter (low p ℓ)
  have hi : src.card ≤ (range (p^a) ×ˢ dst).card := by
    apply card_le_card_of_injOn (fun n => (n % p^a, n / p^a))
    · intro n hn
      obtain ⟨hb, hl⟩ := mem_filter.mp hn
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp a)),
        mem_filter.mpr ⟨mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hb)), hl⟩⟩
    · intro n _ m _ hn
      have hq : n/p^a = m/p^a := congrArg Prod.snd hn
      have hr : n%p^a = m%p^a := congrArg Prod.fst hn
      rw [← Nat.div_add_mod n (p^a), hq, hr, Nat.div_add_mod]
  rw [card_product, card_range] at hi
  exact hi.trans (Nat.mul_le_mul_left _ (low_count p ℓ M hp))

theorem half_pair (p : ℕ) (hp : 2 ≤ p) : 2*((p+1)/2)^2 ≤ p^2 := by
  have h : 3*((p+1)/2) ≤ 2*p := by omega
  nlinarith [Nat.mul_self_le_mul_self h]

/-- A length-2t block costs at least 2^t, uniformly in the base. -/
theorem block_ratio (p t : ℕ) (hp : 2 ≤ p) :
    2^t * ((p+1)/2)^(2*t) ≤ p^(2*t) := by
  have h := Nat.pow_le_pow_left (half_pair p hp) t
  simpa only [mul_pow, pow_mul] using h

theorem shifted_low_prefix (p t a Y : ℕ) (hp : 2 ≤ p) (hY : p^(a+2*t) ≤ Y) :
    2^t * ((range Y).filter (fun n => low p (2*t) (n/p^a))).card ≤ 2*Y := by
  classical
  let Q := p^(a+2*t)
  let M := Y/Q+1
  have hQ : 0<Q := pow_pos (by omega) _
  have hupper : Y < Q*M := Nat.lt_mul_div_succ _ hQ
  have hd := Nat.mul_div_le Y Q
  have hwidth : Q*M ≤ 2*Y := by
    change Q*(Y/Q+1) ≤ _
    rw [Nat.mul_add, mul_one]
    change Q ≤ Y at hY
    omega
  have hsubset := filter_subset_filter (fun n : ℕ => low p (2*t) (n/p^a)) (range_mono hupper.le)
  have h := (card_le_card hsubset).trans (show ((range (Q*M)).filter _).card ≤ p^a * (((p+1)/2)^(2*t)*M) by
    dsimp [Q]
    rw [pow_add, Nat.mul_assoc]
    exact shifted_low_count p (2*t) a M (by omega))
  calc
    _ ≤ 2^t * (p^a * (((p + 1)/2)^(2*t)*M)) := Nat.mul_le_mul_left _ h
    _ = (p^a * (2^t * ((p+1)/2)^(2*t)))*M := by ac_rfl
    _ ≤ (p^a * p^(2*t))*M :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (block_ratio p t hp))
    _ = Q*M := by rw [← pow_add]
    _ ≤ _ := hwidth

/-- High digits in disjoint blocks force different Kummer carries. The digit-to-remainder
argument extends the public high-digits criterion of the R1.H2.R1.H3 polynomial-lift reduction. -/
theorem block_carries (p m s ℓ : ℕ) (hp : p.Prime)
    (h : ∀ i < s, ∃ j < ℓ, p ≤ 2*((m / p^(i*ℓ+j)) % p)) :
    s ≤ m.centralBinom.factorization p := by
  classical
  by_cases hs : s = 0
  · simp [hs]
  have hall : ∀ i : Fin s, ∃ j < ℓ, p ≤ 2*((m / p^(i.val*ℓ+j))%p) :=
    fun i => h i i.isLt
  choose dig dlt dhi using hall
  let j (i : Fin s) := i.val*ℓ + dig i
  let b := max (s*ℓ+1) (Nat.log p (m+m)+1)
  have hb : Nat.log p (m+m) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  rw [← Fintype.card_fin s, ← Finset.card_univ]
  apply card_le_card_of_injOn (fun i : Fin s => j i + 1)
  · intro i _
    apply mem_filter.mpr
    have hbound : j i < s*ℓ := by
      have hblock := Nat.mul_le_mul_right ℓ i.isLt
      change i.val*ℓ + dig i < _
      have hx := dlt i
      nlinarith [hblock]
    refine ⟨mem_Ico.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), (Nat.succ_lt_succ hbound).trans_le (le_max_left _ _)⟩, ?_⟩
    let q := p^(j i)
    have hh : p ≤ 2*((m/q)%p) := dhi i
    have hlow := Nat.div_mul_le_self (m % (q*p)) q
    rw [Nat.mod_mul_right_div_self] at hlow
    rw [pow_succ]
    change q*p ≤ m%(q*p) + m%(q*p)
    calc
      q*p ≤ q*(2*((m/q)%p)) := Nat.mul_le_mul_left q hh
      _ = 2*((m/q%p)*q) := by ring
      _ ≤ 2*(m%(q*p)) := Nat.mul_le_mul_left _ hlow
      _ = _ := two_mul _
  · intro i _ k _ eq
    apply Fin.ext
    have he : i.val*ℓ+dig i = k.val*ℓ+dig k := Nat.add_right_cancel eq
    rcases lt_trichotomy i.val k.val with hik | heq | hki
    · have hb := Nat.mul_le_mul_right ℓ hik
      nlinarith [dlt i, hb]
    · exact heq
    · have hb := Nat.mul_le_mul_right ℓ hki
      nlinarith [dlt k, hb]

end OMA.SparseRepeated

open Finset
open scoped Classical

namespace OMA.SparseRepeated

/- The three floor and multiple counts below are from @yuka30240, published in
Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4. -/
/-- One term of the square-divisor bound, with the floors kept throughout. -/
lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]


private def multiples (Y q : ℕ) : Finset ℕ :=
  (range Y).filter fun m => 0 < m ∧ q ∣ m

private theorem count_mult (Y q : ℕ) : (multiples Y q).card ≤ Y/q := by
  simpa [multiples] using shifted_multiples_bound Y 0 q

private theorem linear_saved (r : ℕ) (hr : 4 ≤ r) : 1 + 8*r ≤ 2^(2*r) := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [show 2*(r+1)=2*r+2 by ring, pow_add]
    norm_num
    omega

private theorem period_fits {p r i Y : ℕ} (hp : p ≤ 2^r)
    (hi : i < 4*r) (hY : 2^(32*r^3) ≤ Y) :
    p^(i*(8*r)+8*r) ≤ Y := by
  calc
    _ ≤ (2^r)^(i*(8*r)+8*r) := Nat.pow_le_pow_left hp _
    _ = 2^(r*(i*(8*r)+8*r)) := (pow_mul ..).symm
    _ ≤ 2^(32*r^3) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ = r*((i+1)*(8*r)) := by ring
        _ ≤ r*((4*r)*(8*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hi)
        _ = _ := by ring
    _ ≤ _ := hY

private noncomputable def localBad (Y r p : ℕ) : Finset ℕ :=
  (multiples Y (p^(4*r))) ∪ (range (4*r)).biUnion (fun i =>
    (range Y).filter (fun m => low p (8*r) (m/p^(i*(8*r)))))

private theorem local_count {Y r p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 2^r)
    (hY : 2^(32*r^3) ≤ Y) : 2^(4*r)*(localBad Y r p).card ≤ (1+8*r)*Y := by
  let W (i : ℕ) := (range Y).filter (fun m => low p (8*r) (m / p^(i*(8*r))))
  have high : 2^(4*r)*(multiples Y (p^(4*r))).card ≤ Y := calc
    _ ≤ p^(4*r)*(Y/p^(4*r)) := Nat.mul_le_mul (Nat.pow_le_pow_left hp _) (count_mult ..)
    _ ≤ _ := Nat.mul_div_le _ _
  have lone (i : ℕ) (hi : i ∈ range (4*r)) : 2^(4*r)*(W i).card ≤ 2*Y := by
    have ht : 2*(4*r) = 8*r := by ring
    simpa only [W, ht] using shifted_low_prefix p (4*r) (i*(8*r)) Y hp (ht ▸ period_fits hp' (mem_range.mp hi) hY)
  have bands : 2^(4*r)*((range (4*r)).biUnion W).card ≤ (4*r)*(2*Y) := calc
    _ ≤ 2^(4*r)*(∑ i ∈ range (4*r), (W i).card) := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ i ∈ range (4*r), 2^(4*r)*(W i).card := mul_sum ..
    _ ≤ ∑ _i ∈ range (4*r), 2*Y := sum_le_sum lone
    _ = _ := by simp
  calc
    _ ≤ 2^(4*r)*((multiples Y (p^(4*r))).card+((range (4*r)).biUnion W).card) :=
      Nat.mul_le_mul_left _ (card_union_le ..)
    _ = 2^(4*r)*(multiples Y (p^(4*r))).card+2^(4*r)*((range (4*r)).biUnion W).card := Nat.mul_add ..
    _ ≤ Y+(4*r)*(2*Y) := Nat.add_le_add high bands
    _ = _ := by ring

private theorem mem_local_bad {Y r p m : ℕ} (hp : p.Prime) (hm : m < Y) (hv : 2 ≤ m.factorization p)
    (bad : m.centralBinom.factorization p < m.factorization p) : m ∈ localBad Y r p := by
  have hpos : 0 < m := by
    cases m with
    | zero => simp at hv
    | succ m => exact Nat.zero_lt_succ m
  rw [localBad, mem_union]
  by_cases hmany : 4*r ≤ m.factorization p
  · left
    exact mem_filter.mpr ⟨mem_range.mpr hm, hpos, (hp.pow_dvd_iff_le_factorization hpos.ne').mpr hmany⟩
  · right
    by_contra hu
    have hl (i : ℕ) (hi : i < 4*r) : ¬ low p (8*r) (m / p^(i*(8*r))) := by
      intro l
      exact hu (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hm,l⟩⟩)
    have paid := block_carries p m (4*r) (8*r) hp (fun i hi => by
      have h0 := hl i hi
      unfold low at h0
      push Not at h0
      simpa only [Nat.div_div_eq_div_mul, ← pow_add] using h0)
    omega

/-- Uniform stretched-exponential saving for all integers with unpaid repeated prime factors. -/
theorem block_bound {r Y : ℕ} (hr : 4 ≤ r) (hY : 2^(32*r^3) ≤ Y) :
    ∃ b : Finset ℕ, (2^r)*b.card ≤ 2*Y ∧ ∀ m < Y, ∀ p : ℕ, p.Prime →
      2 ≤ m.factorization p → m.centralBinom.factorization p < m.factorization p → m ∈ b := by
  let P := 2^r
  let small := (Icc 2 P).biUnion (localBad Y r)
  let large := (range Y).biUnion (fun j => multiples Y ((P+j+1)^2))
  have hP : 0 < P := by dsimp [P]; positivity
  have hP4 : P^4 = 2^(4*r) := by dsimp [P]; rw [← pow_mul]; congr 1; omega
  have hP2 : 1+8*r ≤ P^2 := by
    dsimp [P]
    rw [← pow_mul, Nat.mul_comm r 2]
    exact linear_saved r hr
  have small_raw : P^4*small.card ≤ P*((1+8*r)*Y) := calc
    _ ≤ P^4* ∑ p ∈ Icc 2 P, (localBad Y r p).card := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ p ∈ Icc 2 P, P^4*(localBad Y r p).card := mul_sum ..
    _ ≤ ∑ _p ∈ Icc 2 P, (1+8*r)*Y := sum_le_sum (fun p hp => by
      rw [hP4]
      exact local_count (mem_Icc.mp hp).1 (mem_Icc.mp hp).2 hY)
    _ ≤ _ := by
      have hc : (Icc 2 P).card ≤ P := by rw [Nat.card_Icc]; omega
      simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Nat.mul_le_mul_right ((1+8*r)*Y) hc
  have small_pay : P*small.card ≤ Y := by
    apply Nat.le_of_mul_le_mul_left (c := P^3) _ (pow_pos hP _)
    calc
      _ = P^4*small.card := by ring
      _ ≤ _ := small_raw
      _ ≤ P*(P^2*Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP2)
      _ = _ := by ring
  have large_bound : large.card ≤ Y/P := calc
    _ ≤ ∑ j ∈ range Y, (multiples Y ((P+j+1)^2)).card := card_biUnion_le ..
    _ ≤ ∑ j ∈ range Y, Y/(P+j+1)^2 := sum_le_sum (fun i _ => count_mult ..)
    _ ≤ _ := (Nat.le_add_right _ _).trans (square_quotient_tail Y P Y hP)
  refine ⟨small ∪ large, ?_, ?_⟩
  · calc
      _ ≤ P*(small.card+large.card) := Nat.mul_le_mul_left _ (card_union_le ..)
      _ = P*small.card+P*large.card := Nat.mul_add ..
      _ ≤ Y+P*(Y/P) := Nat.add_le_add small_pay (Nat.mul_le_mul_left _ large_bound)
      _ ≤ 2*Y := by have := Nat.mul_div_le Y P; omega
  · intro m hm p hp hv hlow
    by_cases hc : p ≤ P
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨hp.two_le, hc⟩, mem_local_bad hp hm hv hlow⟩)
    · have hm0 : 0 < m := by
        cases m with
        | zero => simp at hv
        | succ m => exact Nat.zero_lt_succ m
      have hd := (hp.pow_dvd_iff_le_factorization hm0.ne').mpr hv
      have hlower : p ≤ m := Nat.le_of_dvd hm0 ((dvd_pow_self p (by decide : (2:ℕ) ≠ 0)).trans hd)
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨p-(P+1), mem_range.mpr (by omega), ?_⟩
      have he : P+(p-(P+1))+1 = p := by omega
      rw [he]
      exact mem_filter.mpr ⟨mem_range.mpr hm, hm0, hd⟩

end OMA.SparseRepeated

/- Logarithmic deletion estimate for the first-copy factorial reduction.
The intrinsic repeated-prime block bound is reproduced above from
Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R2.H2.R4.H2 with its original credits.
For the bounded primes, either one shifted term has a high valuation, or
the combined valuation is at most the number of disjoint digit blocks
tested at the common endpoint. An injective pullback counts the shifted
repeated-prime exceptions. The same scale controls both bounds.

Credit: @parton69, CurioSAI Lab. Codex (gpt-6.2-astra) led and reviewed the
research and submission. Codex (gpt-6.2-sol) developed and formalized the
finite-shift and bounded-prime estimates. -/

open Finset Filter Topology
open scoped Classical

namespace CurioSAI.FactorialBridge

open OMA.SparseRepeated

private theorem sub_count_of_add (X i L : ℕ) (hi : i ≤ L) (f : ℕ → Prop)
    [DecidablePred f] :
    ((range X).filter fun m => f (m + L - i)).card ≤ ((range (X+L)).filter f).card := by
  apply Finset.card_le_card_of_injOn (fun m => m + L - i)
  · intro m hm
    obtain ⟨hm, h⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by change m+L-i < X+L; have := mem_range.mp hm; omega), h⟩
  · intro a _ b _ h
    change a+L-i = b+L-i at h
    omega

private theorem trans_count_of_add (X i L : ℕ) (hi : i ≤ L) (E : Finset ℕ) :
    ((range X).filter fun m => m + L - i ∈ E).card ≤ E.card := by
  apply Finset.card_le_card_of_injOn (fun m => m + L - i)
  · intro m hm
    exact (mem_filter.mp hm).2
  · intro a _ b _ h
    change a+L-i = b+L-i at h
    omega

private theorem union_bound {b c : ℕ} {α : Type*} (S : Finset α) (F : α → Finset ℕ)
    (h : ∀ a ∈ S, b*(F a).card ≤ c) : b*(S.biUnion F).card ≤ S.card*c := by
  calc
    _ ≤ b * ∑ a ∈ S, (F a).card := Nat.mul_le_mul_left _ (card_biUnion_le ..)
    _ = ∑ a ∈ S, b*(F a).card := mul_sum ..
    _ ≤ ∑ _a ∈ S, c := sum_le_sum h
    _ = _ := by simp

set_option maxHeartbeats 2000000 in
private theorem block_small (L X r : ℕ) (hr : L + 4 ≤ r) (hLX : L ≤ X)
    (hscale : 2^(32*L*r^3) ≤ X) :
    ∃ E : Finset ℕ, 2^r * E.card ≤ (4 * L * L) * X ∧
      ∀ m < X, (∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
    (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p) → m ∈ E := by
  let s := 4*r*L
  let W (p j : ℕ) := (range X).filter (fun m => low p (8*r) ((m+L) / p^(j*(8*r))))
  let V (p i : ℕ) := (range X).filter (fun m => 0 < m+L-i ∧ p^(4*r) ∣ m+L-i)
  let Ew (p : ℕ) := (range s).biUnion (W p)
  let Ev (p : ℕ) := (range L).biUnion (V p)
  let E := (Icc 2 (2*L)).biUnion (fun p => Ev p ∪ Ew p)
  have hpbound (p : ℕ) (hp : p ∈ Icc 2 (2*L)) : p ≤ 2^r := by
    calc
      p ≤ 2*L := (mem_Icc.mp hp).2
      _ ≤ 2*2^L := Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := L)).le
      _ = 2^(L+1) := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have hW (p : ℕ) (hp : p ∈ Icc 2 (2*L)) (j : ℕ) (hj : j ∈ range s) :
      2^(4*r)*(W p j).card ≤ 2*(X+L) := by
    have hrj : p^(j*(8*r)+8*r) ≤ X+L := calc
      _ ≤ (2^r)^(j*(8*r)+8*r) := Nat.pow_le_pow_left (hpbound p hp) _
      _ = 2^(r*(j*(8*r)+8*r)) := (pow_mul ..).symm
      _ ≤ 2^(32*L*r^3) := by
        apply Nat.pow_le_pow_right (by decide)
        calc
          _ = r*((j+1)*(8*r)) := by ring
          _ ≤ r*(s*(8*r)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (mem_range.mp hj))
          _ = _ := by dsimp [s]; ring
      _ ≤ X+L := hscale.trans (Nat.le_add_right ..)
    have hn := sub_count_of_add X 0 L (Nat.zero_le _)
      (fun n => low p (8*r) (n / p^(j*(8*r))))
    have hb := shifted_low_prefix p (4*r) (j*(8*r)) (X+L) (mem_Icc.mp hp).1
      (show p^(j*(8*r)+2*(4*r)) ≤ X+L by convert hrj using 2; ring)
    have he : 2*(4*r) = 8*r := by ring
    rw [he] at hb
    exact (Nat.mul_le_mul_left _ (by simpa [W] using hn)).trans hb
  have hV (p : ℕ) (hp : p ∈ Icc 2 (2*L)) (i : ℕ) (hi : i ∈ range L) :
      2^(4*r)*(V p i).card ≤ X+L := by
    have hn := sub_count_of_add X i L (mem_range.mp hi).le
      (fun n => 0 < n ∧ p^(4*r) ∣ n)
    have hh := shifted_multiples_bound (X+L) 0 (p^(4*r))
    simp only [Nat.sub_zero] at hh
    calc
      _ ≤ p^(4*r)*((X+L)/p^(4*r)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (mem_Icc.mp hp).1 _) (hn.trans hh)
      _ ≤ X+L := Nat.mul_div_le _ _
  have hLocal (p : ℕ) (hp : p ∈ Icc 2 (2*L)) :
      2^(4*r)*(Ev p ∪ Ew p).card ≤ L*(X+L)+s*(2*(X+L)) := by
    have hVt : 2^(4*r)*(Ev p).card ≤ L*(X+L) := by
      simpa only [Ev, card_range] using union_bound (range L) (V p) (hV p hp)
    have hWt : 2^(4*r)*(Ew p).card ≤ s*(2*(X+L)) := by
      simpa only [Ew, card_range] using union_bound (range s) (W p) (hW p hp)
    calc
      _ ≤ 2^(4*r)*((Ev p).card+(Ew p).card) :=
        Nat.mul_le_mul_left (2^(4*r)) (card_union_le (Ev p) (Ew p))
      _ = 2^(4*r)*(Ev p).card+2^(4*r)*(Ew p).card := Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add hVt hWt
  have htotal : 2^(4*r)*E.card ≤ (2*L)*(L*(X+L)+s*(2*(X+L))) := by
    have houter := union_bound (Icc 2 (2*L)) (fun p => Ev p ∪ Ew p) hLocal
    exact houter.trans (Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega))
  refine ⟨E, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left (c := 2^(3*r)) _ (by positivity)
    calc
      _ = 2^(4*r)*E.card := by rw [← Nat.mul_assoc, ← pow_add, show 3*r+r=4*r by ring]
      _ ≤ _ := htotal
      _ = (2*L)*L*(1+8*r)*(X+L) := by dsimp [s]; ring
      _ ≤ (2*L)*L*2^(2*r)*(2*X) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (OMA.SparseRepeated.linear_saved r (by omega))) (by omega)
      _ ≤ (2*L)*L*2^(3*r)*(2*X) := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = _ := by ring
  · intro m hm ⟨p, prime, bound, bad⟩
    have hp : p ∈ Icc 2 (2*L) := mem_Icc.mpr ⟨prime.two_le, bound⟩
    apply mem_biUnion.mpr
    refine ⟨p, hp, ?_⟩
    by_cases high : ∃ i < L, 4*r ≤ (m+L-i).factorization p
    · obtain ⟨i, hi, hv⟩ := high
      have pos : 0 < m+L-i := by omega
      exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr
        ⟨mem_range.mpr hm, pos, (prime.pow_dvd_iff_le_factorization pos.ne').mpr hv⟩⟩)
    · apply mem_union_right
      by_contra out
      have le : ((m+L).descFactorial L).factorization p ≤ s := by
        rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply (fun i hi => by
          have := mem_range.mp hi
          omega)]
        calc
          _ ≤ ∑ _i ∈ range L, 4*r := sum_le_sum fun i hi =>
            Nat.le_of_not_gt (fun h => high ⟨i, mem_range.mp hi, h.le⟩)
          _ = _ := by simp [s, Nat.mul_comm]
      have reaches := block_carries p (m+L) s (8*r) prime (fun j hj => by
        have hlow : ¬ low p (8*r) ((m+L) / p^(j*(8*r))) := fun lowj =>
          out (mem_biUnion.mpr ⟨j, mem_range.mpr hj, mem_filter.mpr ⟨mem_range.mpr hm, lowj⟩⟩)
        unfold low at hlow
        push Not at hlow
        simpa only [Nat.div_div_eq_div_mul, ← pow_add] using hlow)
      omega


theorem deletion (L : ℕ) (hL : 6 ≤ L) (X r : ℕ)
    (hLX : L ≤ X) (hr : L+4 ≤ r) (hscale : 2^(32*L*r^3) ≤ X) :
    ∃ E : Finset ℕ, 2^r * E.card ≤ (4*L*L + 4*L)*X ∧
      ∀ m < X, (∃ p : ℕ, p.Prime ∧ p ≤ 2 * L ∧
    (m + L).centralBinom.factorization p < ((m + L).descFactorial L).factorization p) ∨ (∃ i < L, ∃ p : ℕ, p.Prime ∧ 2 * L < p ∧
    2 ≤ (m + L - i).factorization p ∧
    (m + L - i).centralBinom.factorization p < (m + L - i).factorization p) → m ∈ E := by
  let C := 4*L*L + 4*L
  obtain ⟨S, hS, small⟩ := block_small L X r hr hLX hscale
  have hY : 2^(32*r^3) ≤ X+L := calc
    _ ≤ 2^(32*L*r^3) := Nat.pow_le_pow_right (by decide)
      (by simpa using Nat.mul_le_mul_right (r^3) (show 32 ≤ 32*L by omega))
    _ ≤ X+L := hscale.trans (Nat.le_add_right ..)
  obtain ⟨Brep, hR, repeated⟩ := block_bound (show 4 ≤ r by omega) hY
  let R_i (i : ℕ) := (range X).filter (fun m => m+L-i ∈ Brep)
  let R := (range L).biUnion R_i
  have hRc : R.card ≤ L * Brep.card := calc
    _ ≤ ∑ i ∈ range L, (R_i i).card := card_biUnion_le ..
    _ ≤ ∑ _i ∈ range L, Brep.card := sum_le_sum (fun i hi =>
      trans_count_of_add X i L (mem_range.mp hi).le Brep)
    _ = _ := by simp
  have hE : 2^r * (S ∪ R).card ≤ C*X := calc
    _ ≤ 2^r * (S.card + R.card) := Nat.mul_le_mul_left _ (card_union_le ..)
    _ ≤ 2^r * S.card + L*(2^r*Brep.card) := by
      rw [Nat.mul_add, ← Nat.mul_left_comm (2^r)]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hRc) _
    _ ≤ (4*L*L)*X + L*(2*(X+L)) := Nat.add_le_add hS (Nat.mul_le_mul_left _ hR)
    _ ≤ C*X := by
      dsimp [C]
      rw [Nat.add_mul]
      apply Nat.add_le_add_left
      calc
        _ ≤ L*(4*X) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
  refine ⟨S ∪ R, hE, ?_⟩
  · intro m hm bad
    rcases bad with sm | ⟨i, hi, p, prime, _, hv, hb⟩
    · exact mem_union_left _ (small m hm sm)
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨i, mem_range.mpr hi, mem_filter.mpr ⟨mem_range.mpr hm, ?_⟩⟩
      exact repeated (m+L-i) (by omega) p prime hv hb

end CurioSAI.FactorialBridge

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2_H2_R1.H2 :=
  CurioSAI.FactorialBridge.deletion
