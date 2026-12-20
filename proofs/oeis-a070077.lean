import OMAStatements.S_oeis_a070077

/-!
# Equal ranks of the squarefree and cubefree sequences

Credit: @fallen-blossom

We prove a fixed-modulus product law for divisibility by a dictionary
of cubefree words and simultaneous concentration of the squarefree
correlations.  The reciprocal limiting density of pairs with a common
squarefree divisor k is the product of p²+p+1 over primes p dividing k.

For the moving-prime tail, use three estimates:
* At the smallest scales, short increments at a repeated prime reduce
  the question to a cubefree variance and a squarefree small-ball bound.
* In the middle, a repeated prime in a regular cell supplies the rational
  direction used to form a short interval of nonzero determinants.
  The exceptional exact lines are sparse by fraction separation.
* The largest common divisors also force sparse lines. Fixed denominators
  are treated uniformly by packing translated copies of a sifted set.

All bounds are on integer quantities, including those used to compare
the finite residue models and the actual ranked sequences.
-/

/- Finite sieve and reduction from reductions/oeis-a070077.R1.lean
   in lefttosolve2/open-math-agents, blob 02142bf764cf9841b60c45886d3fb2c37f21c713. -/

namespace FiniteSieve070077

open Finset OMA.S_oeis_a070077
open scoped Classical

/-- Local correlation of squarefree and cubefree multiples at equal rank.
The count runs over squarefree values x, with rank computed by counting below x. -/
def H1 : Prop :=
  let S := fun n : ℕ => 1≤n ∧ Squarefree n
  let E := fun d N : ℕ => ((range (Nat.nth S N)).filter
    (fun x => S x ∧ d∣x ∧ d∣Nat.nth IsCubefree (Nat.count S x))).card
  ∀ k : ℕ, 1≤k → Squarefree k → ∀ z M : ℕ, ∃ N ≥ M, 0<E k N ∧
    ∀ p : ℕ, p.Prime → p≤z → p^2 * E (k*p) N ≤ E k N

/-- Uniform large-prime tail at equal ranks. Among ranks where both values
are multiples of k, at most an eighth acquire any further common prime above z. -/
def H2 : Prop :=
  let X := Nat.nth (fun n : ℕ => 1≤n ∧ Squarefree n)
  let Y := Nat.nth IsCubefree
  ∀ k : ℕ, 1≤k → Squarefree k → ∃ z M : ℕ, ∀ N ≥ M,
    let F := (range N).filter (fun i => k∣X i ∧ k∣Y i)
    8 * (F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)).card ≤ F.card

lemma equal_rank_count (S : ℕ → Prop) [DecidablePred S] (hs : (Set.ofPred S).Infinite)
    (Y : ℕ → ℕ) (d N : ℕ) :
    ((range (Nat.nth S N)).filter (fun x => S x ∧ d∣x ∧ d∣Y (Nat.count S x))).card =
    ((range N).filter (fun i => d∣Nat.nth S i ∧ d∣Y i)).card := by
  classical
  let T := (range N).filter (fun i => d∣Nat.nth S i ∧ d∣Y i)
  have eq : (range (Nat.nth S N)).filter (fun x => S x ∧ d∣x ∧ d∣Y (Nat.count S x)) =
      T.image (Nat.nth S) := by
    ext x
    constructor
    · intro hx
      obtain ⟨lt,s,dx,dy⟩ := mem_filter.mp hx
      have ex := Nat.nth_count s
      apply mem_image.mpr
      refine ⟨Nat.count S x,mem_filter.mpr ⟨mem_range.mpr ?_,by simpa [ex] using dx,dy⟩,ex⟩
      apply (Nat.nth_lt_nth hs).mp
      simpa [ex] using mem_range.mp lt
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨lt,dx,dy⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_strictMono hs (mem_range.mp lt)),
        Nat.nth_mem_of_infinite hs i,dx,by simpa [Nat.count_nth_of_infinite hs] using dy⟩
  rw [eq,card_image_of_injective _ (Nat.nth_injective hs)]

/-- Keep the saving of 1/4 in the first term of the telescoping majorant
1/n² ≤ 1/(n-1) - 1/n. -/
lemma reciprocal_sum (m : ℕ) :
    ∑ i ∈ range (m+1), 1/((i:ℚ)+2)^2 ≤ 3/4-1/((m:ℚ)+2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ]
    push_cast
    have step : 1/((m:ℚ)+1+2)^2 ≤ 1/((m:ℚ)+2)-1/((m:ℚ)+1+2) := by
      field_simp
      nlinarith [show (0:ℚ) ≤ (m:ℚ) from Nat.cast_nonneg m]
    linarith

lemma small_budget (z B : ℕ) (f : ℕ → ℕ)
    (bounds : ∀ p : ℕ, p.Prime → p≤z → p^2*f p ≤ B) :
    4 * ∑ p ∈ (range (z+1)).filter Nat.Prime, f p ≤ 3*B := by
  let P := (range (z+1)).filter Nat.Prime
  have subset : P ⊆ (range (z+1)).image (fun i : ℕ => i+2) := by
    intro p hp
    obtain ⟨lt,pp⟩ := mem_filter.mp hp
    have := pp.two_le
    have := mem_range.mp lt
    exact mem_image.mpr ⟨p-2,mem_range.mpr (by omega),by omega⟩
  have mass : ∑ p ∈ P, 1/(p:ℚ)^2 ≤ 3/4 := by
    calc
      _ ≤ ∑ p ∈ (range (z+1)).image (fun i : ℕ => i+2), 1/(p:ℚ)^2 :=
        sum_le_sum_of_subset_of_nonneg subset (by intros; positivity)
      _ = ∑ i ∈ range (z+1), 1/((i:ℚ)+2)^2 := by
        rw [sum_image (by intro i _ j _ h; exact Nat.add_right_cancel h)]
        push_cast
        rfl
      _ ≤ _ := by linarith [reciprocal_sum z,show 0 ≤ 1/((z:ℚ)+2) by positivity]
  have total : (∑ p ∈ P, (f p:ℚ)) ≤ (B:ℚ)*(3/4) := calc
    _ ≤ ∑ p ∈ P, (B:ℚ)*(1/(p:ℚ)^2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨lt,pp⟩ := mem_filter.mp hp
      have h := bounds p pp (by have := mem_range.mp lt; omega)
      have hq : (p:ℚ)^2*(f p:ℚ) ≤ B := by exact_mod_cast h
      have pos : (0:ℚ) < p := by exact_mod_cast pp.pos
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      linarith
    _ = (B:ℚ)*(∑ p ∈ P, 1/(p:ℚ)^2) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (by positivity)
  have rat : 4*(∑ p ∈ P, (f p:ℚ)) ≤ 3*(B:ℚ) := by linarith
  exact_mod_cast rat

/-- A quantitative finite sieve, valid for any two sequences. -/
lemma exact_gcd_count (X Y : ℕ → ℕ) (k z N : ℕ)
    (localBound : ∀ p : ℕ, p.Prime → p≤z →
      p^2*((range N).filter (fun i => k*p∣X i ∧ k*p∣Y i)).card ≤
      ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card)
    (tailBound : let F := (range N).filter (fun i => k∣X i ∧ k∣Y i)
      8*(F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)).card ≤ F.card) :
    ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card ≤
      8*((range N).filter (fun i => Nat.gcd (X i) (Y i)=k)).card := by
  classical
  let F := fun d : ℕ => (range N).filter (fun i => d∣X i ∧ d∣Y i)
  let W := (range N).filter (fun i => Nat.gcd (X i) (Y i)=k)
  let P := (range (z+1)).filter Nat.Prime
  let L := (F k).filter (fun i => ∃ p : ℕ, p.Prime ∧ z<p ∧ k*p∣X i ∧ k*p∣Y i)
  have cover : F k ⊆ (W ∪ L) ∪ P.biUnion (fun p => F (k*p)) := by
    intro i hi
    obtain ⟨lt,dx,dy⟩ := mem_filter.mp hi
    by_cases heq : Nat.gcd (X i) (Y i)=k
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨lt,heq⟩))
    obtain ⟨u,hu⟩ := Nat.dvd_gcd dx dy
    have hne : u≠1 := by rintro rfl; simp_all
    obtain ⟨p,pp,dp⟩ := Nat.exists_prime_and_dvd hne
    have common : k*p ∣ Nat.gcd (X i) (Y i) := hu ▸ Nat.mul_dvd_mul_left k dp
    have px := common.trans (Nat.gcd_dvd_left _ _)
    have py := common.trans (Nat.gcd_dvd_right _ _)
    by_cases sp : p≤z
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩,
        mem_filter.mpr ⟨lt,px,py⟩⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,p,pp,by omega,px,py⟩))
  have count : (F k).card ≤ W.card + L.card + ∑ p ∈ P, (F (k*p)).card := calc
    _ ≤ _ := card_le_card cover
    _ ≤ (W ∪ L).card + (P.biUnion (fun p => F (k*p))).card := card_union_le ..
    _ ≤ _ := Nat.add_le_add (card_union_le ..) card_biUnion_le
  have small := small_budget z (F k).card (fun p => (F (k*p)).card) localBound
  change 4*(∑ p ∈ P, (F (k*p)).card) ≤ 3*(F k).card at small
  change 8*L.card ≤ (F k).card at tailBound
  change (F k).card ≤ 8*W.card
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070077.main := by
  classical
  intro corr tight k hk sf
  let S := fun n : ℕ => 1≤n ∧ Squarefree n
  let X := Nat.nth S
  let Y := Nat.nth IsCubefree
  have inf : (Set.ofPred S).Infinite := Nat.infinite_setOfPred_prime.mono (by
    intro p hp
    exact ⟨Nat.Prime.pos hp,(Nat.prime_iff.mp hp).squarefree⟩)
  obtain ⟨z,M,tail⟩ := tight k hk sf
  obtain ⟨N,hN,pos,est⟩ := corr k hk sf z M
  have eq := equal_rank_count S inf Y
  change 0 < ((range (Nat.nth S N)).filter (fun x => S x ∧ k∣x ∧ k∣Y (Nat.count S x))).card at pos
  rw [eq] at pos
  have localBound (p : ℕ) (pp : p.Prime) (hp : p≤z) :
      p^2*((range N).filter (fun i => k*p∣X i ∧ k*p∣Y i)).card ≤
      ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card := by
    rw [← eq (k*p) N,← eq k N]
    exact est p pp hp
  have h := exact_gcd_count X Y k z N localBound (tail N hN)
  change 0 < ((range N).filter (fun i => k∣X i ∧ k∣Y i)).card at pos
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < ((range N).filter (fun i => Nat.gcd (X i) (Y i)=k)).card by omega)
  exact ⟨i+1,by omega,by simpa [a,X,Y,S] using (mem_filter.mp hi).2⟩

end FiniteSieve070077

/- PairCount -/
namespace EqualRank070077

def residueRow (m L a : Nat) : Nat :=
  ((List.range L).filter fun j => decide (j % m = a)).length

def residuePairs (m L : Nat) : Nat :=
  ((List.range L).map fun i => residueRow m L (i % m)).sum

private theorem row_succ (m L a : Nat) :
    residueRow m (L+1) a = residueRow m L a + (if L % m = a then 1 else 0) := by
  by_cases h : L % m = a <;> simp [residueRow, List.range_succ, h]

private theorem next_divmod (m L : Nat) (hm : 0 < m) :
    ((L+1) % m = L % m + 1 ∧ (L+1) / m = L / m) ∨
    ((L+1) % m = 0 ∧ (L+1) / m = L / m + 1 ∧ L % m + 1 = m) := by
  have hr := Nat.mod_lt L hm
  have h : L+1 = (L%m+1) + m*(L/m) := by
    have := Nat.mod_add_div L m
    omega
  rw [h, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm]
  by_cases h' : L%m+1 < m
  · left
    simp [Nat.mod_eq_of_lt h', Nat.div_eq_of_lt h']
  · right
    have he : L%m+1 = m := by omega
    rw [he, Nat.mod_self, Nat.div_self hm]
    omega

theorem residueRow_eq (m L a : Nat) (hm : 0 < m) (ha : a < m) :
    residueRow m L a = L/m + (if a < L%m then 1 else 0) := by
  induction L with
  | zero => simp [residueRow]
  | succ L ih =>
    rw [row_succ, ih]
    rcases next_divmod m L hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂,h₃⟩
    · rw [h₁,h₂]
      split <;> split <;> split <;> omega
    · rw [h₁,h₂]
      split <;> split <;> split <;> omega

private theorem add_column (m L : Nat) (xs : List Nat) :
    (xs.map fun i => residueRow m (L+1) (i%m)).sum =
      (xs.map fun i => residueRow m L (i%m)).sum +
        (xs.filter fun i => decide (i%m = L%m)).length := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    by_cases h : L%m = i%m
    · simp only [List.map_cons, List.sum_cons, ih, row_succ m L (i%m), if_pos h]
      simp [h]
      <;> omega
    · have h' := Ne.symm h
      simp only [List.map_cons, List.sum_cons, ih, row_succ m L (i%m), if_neg h]
      simp [h']
      <;> omega

theorem residuePairs_succ (m L : Nat) (hm : 0 < m) :
    residuePairs m (L+1) = residuePairs m L + 2*(L/m) + 1 := by
  unfold residuePairs
  rw [List.range_succ, List.map_append, List.sum_append, add_column]
  change _ + residueRow m L (L%m) + ([residueRow m (L+1) (L%m)] : List Nat).sum = _
  rw [row_succ, residueRow_eq m L (L%m) hm (Nat.mod_lt L hm)]
  simp
  <;> omega

theorem residuePairs_exact (m L : Nat) (hm : 0 < m) :
    m * residuePairs m L + (L%m)*(L%m) = L*L + m*(L%m) := by
  induction L with
  | zero => simp [residuePairs]
  | succ L ih =>
    have hs : m * (2*(L/m)) = m*(L/m) + m*(L/m) := by
      rw [Nat.two_mul, Nat.mul_add]
    have h := Nat.mod_add_div L m
    rw [residuePairs_succ m L hm]
    rcases next_divmod m L hm with ⟨h₁,_⟩ | ⟨h₁,_,h₃⟩
    · rw [h₁]
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, hs]
      omega
    · rw [h₁]
      have hc := congrArg (fun n => n*(L%m)) h₃
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_zero,
        hs] at hc ⊢
      omega
end EqualRank070077

/- Variance -/
namespace EqualRank070077

private theorem dvd_diff (m i j : Nat) (hij : j ≤ i) :
    i % m = j % m ↔ m ∣ i - j := by
  constructor
  · intro h
    have h₁ := Nat.mod_add_div i m
    have h₂ := Nat.mod_add_div j m
    have hd := Nat.dvd_sub (Nat.dvd_mul_right m (i/m)) (Nat.dvd_mul_right m (j/m))
    have he : i-j = m*(i/m) - m*(j/m) := by omega
    exact he.symm ▸ hd
  · rintro ⟨k,h⟩
    have he : i = j + m*k := by omega
    rw [he, Nat.add_mul_mod_self_left]

private theorem agree_aux (m q i j : Nat) (hc : Nat.Coprime m q)
    (hm : i % m = j % m) (hq : i % q = j % q) (hij : j ≤ i) :
    i % (m*q) = j % (m*q) :=
  (dvd_diff _ _ _ hij).mpr
    (hc.mul_dvd_of_dvd_of_dvd ((dvd_diff _ _ _ hij).mp hm) ((dvd_diff _ _ _ hij).mp hq))

def agree (m i j : Nat) : Nat := if j % m = i % m then 1 else 0

theorem agree_mul (m q i j : Nat) (hc : Nat.Coprime m q) :
    agree (m*q) i j = agree m i j * agree q i j := by
  have he : j % (m*q) = i % (m*q) ↔ j % m = i % m ∧ j % q = i % q := by
    constructor
    · intro h
      constructor
      · simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m q)] using
          congrArg (fun x => x%m) h
      · simpa only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left q m)] using
          congrArg (fun x => x%q) h
    · rintro ⟨hm,hq⟩
      rcases Nat.le_total i j with h|h
      · exact agree_aux m q j i hc hm hq h
      · exact (agree_aux m q i j hc hm.symm hq.symm h).symm
  unfold agree
  simp only [he]
  split <;> split <;> split <;> omega

def period : List Nat → Nat
  | [] => 1
  | q::qs => q * period qs

def singleWays : List Nat → Nat
  | [] => 1
  | q::qs => (q-1) * singleWays qs

def jointWays : List Nat → Nat → Nat → Nat
  | [], _, _ => 1
  | q::qs, i, j => (q-2 + agree q i j) * jointWays qs i j

def boxSum (L : Nat) (f : Nat → Nat → Nat) : Nat :=
  ((List.range L).map fun i => ((List.range L).map (f i)).sum).sum

private theorem sumLin (xs : List Nat) (a : Nat) (f g : Nat → Nat) :
    (xs.map fun i => a * f i + g i).sum =
      a * (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega

private theorem boxLin (L a : Nat) (f g : Nat → Nat → Nat) :
    boxSum L (fun i j => a * f i j + g i j) = a * boxSum L f + boxSum L g := by
  unfold boxSum
  simp only [sumLin]

def gatedMoment (qs : List Nat) (m L : Nat) : Nat :=
  boxSum L fun i j => agree m i j * jointWays qs i j

private theorem agree_sum (m i : Nat) (xs : List Nat) :
    (xs.map fun j => agree m i j).sum =
      (xs.filter fun j => decide (j%m = i%m)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    by_cases h : x%m = i%m <;> simp [agree,h] <;> omega

theorem gated_nil (m L : Nat) : gatedMoment [] m L = residuePairs m L := by
  simp only [gatedMoment, boxSum, jointWays, Nat.mul_one, agree_sum, residuePairs, residueRow]

theorem gated_step (q m L : Nat) (qs : List Nat) (hc : Nat.Coprime m q) :
    gatedMoment (q::qs) m L =
      (q-2) * gatedMoment qs m L + gatedMoment qs (m*q) L := by
  unfold gatedMoment
  rw [← boxLin]
  congr 1
  funext i j
  rw [jointWays, agree_mul m q i j hc]
  grind

/-- Skip a modulus with weight q(q−2), or include with weight 1. -/
def expandMoment (f : Nat → Nat) : List Nat → Nat → Nat
  | [], m => f m
  | q::qs, m => q*(q-2) * expandMoment f qs m + expandMoment f qs (m*q)

def correction (L m : Nat) := (L%m) * (m - L%m)

private theorem algebra (q m L P S U V A B : Nat) (hq : 2 ≤ q)
    (h₁ : m*P*U = L*L*S*S + A)
    (h₂ : m*q*P*V = L*L*S*S + B) :
    m * (q*P) * ((q-2)*U + V) =
      L*L*((q-1)*S)*((q-1)*S) + (q*(q-2)*A + B) := by
  calc
    _ = q*(q-2) * (m*P*U) + m*q*P*V := by grind
    _ = _ := by
      rw [h₁,h₂]
      have he : q-1 = q-2+1 := by omega
      rw [he]
      generalize ha : q-2 = a
      have h : q = a+2 := by omega
      rw [h]
      grind

theorem gated_exact (qs : List Nat) (m L : Nat)
    (hp : qs.Pairwise Nat.Coprime) (hm : 0 < m)
    (hs : ∀ q ∈ qs, 2 ≤ q ∧ Nat.Coprime m q) :
    m * period qs * gatedMoment qs m L =
      L*L*singleWays qs*singleWays qs + expandMoment (correction L) qs m := by
  induction qs generalizing m with
  | nil =>
    simp only [period, singleWays, expandMoment, Nat.mul_one, correction, gated_nil]
    have h := residuePairs_exact m L hm
    have h' := congrArg (fun n => (L%m)*n) (Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt L hm)))
    simp only [Nat.mul_add, Nat.mul_comm (L%m) m] at h'
    omega
  | cons q qs ih =>
    obtain ⟨hq,hc⟩ := hs q (by simp)
    obtain ⟨hp₁,hp₂⟩ := List.pairwise_cons.mp hp
    have ht : ∀ r ∈ qs, 2 ≤ r ∧ Nat.Coprime m r :=
      fun r hr => hs r (by simp [hr])
    have ht' : ∀ r ∈ qs, 2 ≤ r ∧ Nat.Coprime (m*q) r :=
      fun r hr => ⟨(ht r hr).1, (ht r hr).2.mul_left (hp₁ r hr)⟩
    rw [period, singleWays, expandMoment, gated_step q m L qs hc]
    exact algebra q m L _ _ _ _ _ _ hq (ih m hp₂ hm ht)
      (ih (m*q) hp₂ (Nat.mul_pos hm (by omega)) ht')

theorem finite_variance_exact (qs : List Nat) (L : Nat)
    (hp : qs.Pairwise Nat.Coprime) (hs : ∀ q ∈ qs, 2 ≤ q) :
    period qs * boxSum L (jointWays qs) =
      L*L*singleWays qs*singleWays qs + expandMoment (correction L) qs 1 := by
  have h := gated_exact qs 1 L hp (by decide)
    (fun q h => ⟨hs q h, Nat.coprime_one_left q⟩)
  simpa [gatedMoment, agree, Nat.mod_one] using h

theorem expand_le (qs : List Nat) (m : Nat) (f g : Nat → Nat)
    (h : ∀ n, f n ≤ g n) : expandMoment f qs m ≤ expandMoment g qs m := by
  induction qs generalizing m with
  | nil => exact h _
  | cons q qs ih =>
    rw [expandMoment,expandMoment]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih m)) (ih (m*q))

theorem finite_variance_bound (qs : List Nat) (L : Nat)
    (hp : qs.Pairwise Nat.Coprime) (hs : ∀ q ∈ qs, 2 ≤ q) :
    period qs * boxSum L (jointWays qs) ≤
      L*L*singleWays qs*singleWays qs + expandMoment (fun m => m * min m L) qs 1 := by
  rw [finite_variance_exact qs L hp hs]
  apply Nat.add_le_add_left
  apply expand_le
  intro m
  unfold correction
  rw [Nat.mul_comm]
  by_cases hm : m = 0
  · simp [hm]
  · exact Nat.mul_le_mul (Nat.sub_le _ _)
      (Nat.le_min.mpr ⟨Nat.le_of_lt (Nat.mod_lt L (by omega)), Nat.mod_le L m⟩)
end EqualRank070077

/- Phases -/
namespace EqualRank070077

def total {α : Type} (xs : List α) (f : α → Nat) := (xs.map f).sum

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem total_const {α : Type} (xs : List α) (a : Nat) :
    total xs (fun _ => a) = xs.length * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem total_mul {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a * f x) = a * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem total_mul' {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => f x * a) = total xs f * a := by
  simp only [Nat.mul_comm _ a, total_mul]

private theorem swap_total {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun u => total ys (f u)) =
      total ys (fun y => f x y + total xs (fun u => f u y))
    rw [total_add,ih]

def phases : List Nat → List (List Nat)
  | [] => [[]]
  | q::qs => (List.range q).flatMap fun r => (phases qs).map fun rs => r::rs

theorem phases_count (qs : List Nat) : (phases qs).length = period qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [phases, List.length_flatMap, period]
    simp only [List.length_map, ih]
    exact (total_const (List.range q) (period qs)).trans (by rw [List.length_range])

private theorem branch_total (xs : List Nat) (ys : List (List Nat)) (f : List Nat → Nat) :
    total (xs.flatMap fun r => ys.map fun rs => r::rs) f =
      total xs (fun r => total ys (fun rs => f (r::rs))) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.flatMap_cons, List.map_append, List.map_map,
      List.sum_append, List.map_cons, List.sum_cons, ih]
    rfl

def keep (q r i : Nat) : Nat := if r = i%q then 0 else 1

def survives : List Nat → List Nat → Nat → Nat
  | [], _, _ => 1
  | _::_, [], _ => 0
  | q::qs, r::rs, i => keep q r i * survives qs rs i

private theorem pair_avoid (xs : List Nat) (q i j : Nat) :
    total xs (fun r => keep q r i * keep q r j) + xs.count (i%q) + xs.count (j%q) =
      xs.length + agree q i j * xs.count (i%q) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons, List.sum_cons, List.count_cons, List.length_cons, Nat.mul_add, beq_iff_eq]
    have he : keep q x i * keep q x j + (if x = i%q then 1 else 0) + (if x = j%q then 1 else 0) =
        1 + agree q i j * (if x = i%q then 1 else 0) := by
      unfold agree keep
      split <;> split <;> split <;> omega
    omega

theorem phase_local (q i j : Nat) (hq : 2 ≤ q) :
    total (List.range q) (fun r => keep q r i * keep q r j) = q-2 + agree q i j := by
  have h := pair_avoid (List.range q) q i j
  have h₀ : 0 < q := by omega
  simp only [List.length_range,List.count_range, if_pos (Nat.mod_lt i h₀),
    if_pos (Nat.mod_lt j h₀), Nat.mul_one] at h
  omega

theorem phase_joint (qs : List Nat) (i j : Nat) (hs : ∀ q ∈ qs, 2 ≤ q) :
    total (phases qs) (fun rs => survives qs rs i * survives qs rs j) =
      jointWays qs i j := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := hs q (by simp)
    have ht : ∀ r ∈ qs, 2 ≤ r := fun r hr => hs r (by simp [hr])
    rw [phases, branch_total, jointWays]
    have he (r : Nat) (rs : List Nat) :
        survives (q::qs) (r::rs) i * survives (q::qs) (r::rs) j =
        (keep q r i * keep q r j) * (survives qs rs i * survives qs rs j) := by
      simp only [survives]
      grind
    simp only [he,total_mul,ih ht]
    rw [total_mul', phase_local q i j hq]

theorem survives_idem (qs rs : List Nat) (i : Nat) :
    survives qs rs i * survives qs rs i = survives qs rs i := by
  induction qs generalizing rs with
  | nil => rfl
  | cons q qs ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      by_cases h : r = i%q <;> simp [survives, keep, h, ih]

theorem phase_single (qs : List Nat) (i : Nat) (hs : ∀ q ∈ qs, 2 ≤ q) :
    total (phases qs) (fun rs => survives qs rs i) = singleWays qs := by
  have h := phase_joint qs i i hs
  simp only [survives_idem] at h
  rw [h]
  clear h
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq := hs q (by simp)
    have ht : ∀ r ∈ qs, 2 ≤ r := fun r hr => hs r (by simp [hr])
    have he : q-2 + agree q i i = q-1 := by simp [agree]; omega
    rw [jointWays, he, singleWays]
    exact congrArg (fun n => (q-1)*n) (by apply ih <;> assumption)

def survivors (L : Nat) (qs rs : List Nat) :=
  total (List.range L) (fun i => survives qs rs i)

theorem phase_first (qs : List Nat) (L : Nat) (hs : ∀ q ∈ qs, 2 ≤ q) :
    total (phases qs) (survivors L qs) = L * singleWays qs := by
  unfold survivors
  rw [swap_total]
  simp only [fun i => phase_single qs i hs, total_const, List.length_range]

private theorem point_square (L : Nat) (qs rs : List Nat) :
    survivors L qs rs * survivors L qs rs =
      total (List.range L) (fun i => total (List.range L)
        (fun j => survives qs rs i * survives qs rs j)) := by
  simp only [total_mul, total_mul', survivors]

theorem phase_second (qs : List Nat) (L : Nat) (hs : ∀ q ∈ qs, 2 ≤ q) :
    total (phases qs) (fun rs => survivors L qs rs * survivors L qs rs)
      = boxSum L (jointWays qs) := by
  simp only [point_square]
  rw [swap_total]
  have h (i : Nat) : total (phases qs) (fun rs =>
      total (List.range L) (fun j => survives qs rs i * survives qs rs j)) =
      total (List.range L) (jointWays qs i) := by
    rw [swap_total]
    simp only [fun i j => phase_joint qs i j hs]
  simp only [h]
  rfl

theorem phase_variance_bound (qs : List Nat) (L : Nat) (hp : qs.Pairwise Nat.Coprime)
    (hs : ∀ q ∈ qs, 2 ≤ q) :
    (phases qs).length * total (phases qs) (fun rs => survivors L qs rs * survivors L qs rs) ≤
      (total (phases qs) (survivors L qs)) * (total (phases qs) (survivors L qs)) +
        expandMoment (fun m => m * min m L) qs 1 := by
  rw [phases_count, phase_first qs L hs, phase_second qs L hs]
  have h := finite_variance_bound qs L hp hs
  have he : L * singleWays qs * (L * singleWays qs) = L*L*singleWays qs*singleWays qs := by grind
  rw [he]
  exact h
end EqualRank070077

/- Tail -/
namespace EqualRank070077

def charge (D T d : Nat) := if d ≤ T then D else D*T*T / (d*d)

private def credit (D T d : Nat) :=
  if d ≤ T then D*(T-d) + D*T else D*T*T / d

theorem integer_tail_step (B n : Nat) (hn : 0 < n) :
    B / ((n+1)*(n+1)) + B / (n+1) ≤ B / n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
  have h₁ := Nat.div_mul_le_self B ((n+1)*(n+1))
  have h₂ := Nat.mul_le_mul_right n (Nat.div_mul_le_self B (n+1))
  have h₃ := Nat.mul_le_mul_left (B / ((n+1)*(n+1)))
    (Nat.mul_le_mul_right (n+1) (Nat.le_succ n))
  calc
    _ = B / ((n+1)*(n+1)) * (n*(n+1)) + (B/(n+1)*(n+1))*n := by grind
    _ ≤ B + B*n := Nat.add_le_add (Nat.le_trans h₃ h₁) h₂
    _ = _ := by grind

private theorem spend (D T n : Nat) :
    charge D T (n+1) + credit D T (n+1) ≤ credit D T n := by
  by_cases ht : n+1 ≤ T
  · have ht' : n ≤ T := by omega
    have he : T-n = 1 + (T-(n+1)) := by omega
    simp only [charge, credit, if_pos ht, if_pos ht', he, Nat.mul_add, Nat.mul_one]
    omega
  · have hnp : T ≤ n := by omega
    by_cases hn : n = 0
    · have : T = 0 := by omega
      simp [charge, credit, hn, this]
    · have he : credit D T n = D*T*T/n := by
        by_cases h : n ≤ T
        · have h' : T = n := by omega
          simp [credit, h', Nat.mul_div_cancel _ (show 0 < n by omega)]
        · simp only [credit, if_neg h]
      rw [he]
      simp only [charge, credit, if_neg ht]
      exact integer_tail_step _ n (by omega)

private theorem pay_all (D T n : Nat) :
    total (List.range' 1 n) (charge D T) + credit D T n ≤ D*(2*T) := by
  induction n with
  | zero => simp [total, credit, Nat.two_mul, Nat.mul_add]
  | succ n ih =>
    unfold total at *
    rw [List.range'_1_concat, List.map_append, List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Nat.add_comm 1 n]
    have h := spend D T n
    omega

private theorem perm_sum {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x hp ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem total_subset (xs ys : List Nat) (f : Nat → Nat)
    (hn : xs.Nodup) (hs : xs ⊆ ys) : total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
    have hmem : x ∈ ys := hs (by simp)
    have hs' : xs ⊆ ys.erase x := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact hx hy
      exact (List.mem_erase_of_ne hne).mpr (hs (by simp [hy]))
    have he := perm_sum ((List.perm_cons_erase hmem).map f)
    unfold total
    rw [he,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih _ hn' hs') _

private theorem member_le_sum {d : Nat} {xs : List Nat} (h : d ∈ xs) : d ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega

theorem charge_bound (xs : List Nat) (D T : Nat)
    (hn : xs.Nodup) (hp : ∀ d ∈ xs, 0 < d) :
    total xs (charge D T) ≤ D*(2*T) := by
  have hs : xs ⊆ List.range' 1 xs.sum := by
    intro d hd
    have h := hp d hd
    have hu := member_le_sum hd
    exact List.mem_range'.mpr ⟨d-1, by omega, by omega⟩
  have h₁ := total_subset _ _ (charge D T) hn hs
  have h₂ := pay_all D T xs.sum
  omega
end EqualRank070077

/- Uniform -/
namespace EqualRank070077

def subsets : List Nat → List Nat
  | [] => [1]
  | p::ps => subsets ps ++ (subsets ps).map fun d => p*d

private theorem subsets_pos (ps : List Nat) (hs : ∀ p ∈ ps, 2 ≤ p) :
    ∀ d ∈ subsets ps, 0 < d := by
  induction ps with
  | nil => simp [subsets]
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht : ∀ q ∈ ps, 2 ≤ q := fun q h => hs q (by simp [h])
    intro d hd
    rw [subsets, List.mem_append, List.mem_map] at hd
    rcases hd with h | ⟨d,hd,rfl⟩
    · exact ih ht d h
    · exact Nat.mul_pos (by omega) (ih ht d hd)

private theorem subsets_coprime (ps : List Nat) (p : Nat) (hc : ∀ q ∈ ps, Nat.Coprime p q) :
    ∀ d ∈ subsets ps, Nat.Coprime p d := by
  induction ps with
  | nil =>
    intro d hd
    have hd' : d = 1 := by simpa [subsets] using hd
    exact hd'.symm ▸ Nat.coprime_one_right p
  | cons q ps ih =>
    have hp := hc q (by simp)
    have ht : ∀ a ∈ ps, Nat.Coprime p a := fun a h => hc a (by simp [h])
    intro d hd
    rw [subsets, List.mem_append, List.mem_map] at hd
    rcases hd with h | ⟨d,hd,rfl⟩
    · exact ih ht d h
    · exact hp.mul_right (ih ht d hd)

theorem subsets_unique (ps : List Nat) (hc : ps.Pairwise Nat.Coprime)
    (hs : ∀ p ∈ ps, 2 ≤ p) : (subsets ps).Nodup := by
  induction ps with
  | nil => simp [subsets]
  | cons p ps ih =>
    have hp := hs p (by simp)
    have ht : ∀ q ∈ ps, 2 ≤ q := fun q h => hs q (by simp [h])
    obtain ⟨hh,hc'⟩ := List.pairwise_cons.mp hc
    have hn := ih hc' ht
    rw [subsets,List.nodup_append]
    refine ⟨hn, ?_, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab he =>
        hab (Nat.mul_left_cancel (show 0 < p by omega) he)) hn
    · intro a ha b hb hab
      obtain ⟨d,_,hd⟩ := List.mem_map.mp hb
      have hdv : p ∣ a := ⟨d,hab.trans hd.symm⟩
      have h₁ := (subsets_coprime ps p hh a ha).eq_one_of_dvd hdv
      omega

private theorem power_tail (T d L r : Nat) (hr : 2 ≤ r) (hL : L ≤ T^r) (ht : T ≤ d) :
    L * (d*d) ≤ d^r * (T*T) := by
  have he : T^r = T^(r-2) * (T*T) := by
    rw [← Nat.pow_two T, ← Nat.pow_add, Nat.sub_add_cancel hr]
  have he' : d^r = d^(r-2) * (d*d) := by
    rw [← Nat.pow_two d, ← Nat.pow_add, Nat.sub_add_cancel hr]
  rw [he] at hL
  rw [he']
  calc
    _ ≤ (d^(r-2)*(T*T)) * (d*d) :=
      Nat.mul_le_mul_right _ (Nat.le_trans hL (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)))
    _ = _ := by grind

theorem leaf_charge (D a T d L r : Nat) (hr : 2 ≤ r) (hL : L ≤ T^r)
    (ha : a*d^r*d^r ≤ D) :
    a * (d^r * min (d^r) L) ≤ charge D T d := by
  by_cases ht : d ≤ T
  · rw [charge, if_pos ht, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_left _ _)) ha
  · rw [charge, if_neg ht]
    have hd : 0 < d := by omega
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hd hd)).mpr
    have hh := Nat.le_trans (Nat.mul_le_mul_right (d*d) (Nat.min_le_right (d^r) L))
      (power_tail T d L r hr hL (by omega))
    calc
      _ = (a*d^r) * (min (d^r) L * (d*d)) := by grind
      _ ≤ (a*d^r) * (d^r * (T*T)) := Nat.mul_le_mul_left _ hh
      _ = a*d^r*d^r * T * T := by grind
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha)

def moduli (ps : List Nat) (r : Nat) := ps.map fun p => p^r

private theorem tree_charge (ps : List Nat) (D a T d L r : Nat)
    (hr : 2 ≤ r) (hL : L ≤ T^r)
    (ha : a*(d^r*period (moduli ps r))*(d^r*period (moduli ps r)) ≤ D) :
    a * expandMoment (fun m => m * min m L) (moduli ps r) (d^r) ≤
      total (subsets ps) (fun n => charge D T (d*n)) := by
  induction ps generalizing a d with
  | nil =>
    simp only [moduli,List.map_nil,period,Nat.mul_one] at ha
    simpa [moduli, expandMoment, subsets, total] using leaf_charge D a T d L r hr hL ha
  | cons p ps ih =>
    have hm : moduli (p::ps) r = p^r :: moduli ps r := rfl
    rw [hm,period] at ha
    have ha₁ :
        a*(p^r*(p^r-2))*(d^r*period (moduli ps r))*(d^r*period (moduli ps r)) ≤ D := by
      calc
        _ ≤ a*(p^r*p^r)*(d^r*period (moduli ps r))*(d^r*period (moduli ps r)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left _ (Nat.sub_le _ _))))
        _ = a*(d^r*(p^r*period (moduli ps r)))*(d^r*(p^r*period (moduli ps r))) := by grind
        _ ≤ D := ha
    have ha₂ : a*((d*p)^r*period (moduli ps r))*((d*p)^r*period (moduli ps r)) ≤ D := by
      simp only [Nat.mul_pow, Nat.mul_assoc] at ha ⊢
      exact ha
    have h₁ := ih _ _ ha₁
    have h₂ := ih _ _ ha₂
    rw [hm, expandMoment,Nat.mul_add,← Nat.mul_assoc,← Nat.mul_pow]
    rw [subsets,total,List.map_append,List.sum_append,List.map_map]
    simp only [Function.comp_def, ← Nat.mul_assoc d p]
    exact Nat.add_le_add h₁ h₂

theorem uniform_expansion (ps : List Nat) (T L r : Nat)
    (hc : ps.Pairwise Nat.Coprime) (hs : ∀ p ∈ ps, 2 ≤ p)
    (hr : 2 ≤ r) (hL : L ≤ T^r) :
    expandMoment (fun m => m * min m L) (moduli ps r) 1 ≤
      period (moduli ps r) * period (moduli ps r) * (2*T) := by
  let D := period (moduli ps r) * period (moduli ps r)
  have h := tree_charge ps D 1 T 1 L r hr hL (by simp [D])
  simp only [Nat.one_pow,Nat.one_mul] at h
  exact Nat.le_trans h (charge_bound _ D T (subsets_unique _ hc hs) (subsets_pos _ hs))

theorem uniform_phase_variance (ps : List Nat) (T L r : Nat)
    (hc : ps.Pairwise Nat.Coprime) (hs : ∀ p ∈ ps, 2 ≤ p)
    (hr : 2 ≤ r) (hL : L ≤ T^r) :
    let qs := moduli ps r
    let M := (phases qs).length
    let X := survivors L qs
    M * total (phases qs) (fun rs => X rs * X rs) ≤
      total (phases qs) X * total (phases qs) X + M*M*(2*T) := by
  have hm : (moduli ps r).Pairwise Nat.Coprime :=
    List.Pairwise.map _ (fun _ _ h => h.pow r r) hc
  have hs' : ∀ q ∈ moduli ps r, 2 ≤ q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have hp' := hs p hp
    have he := Nat.pow_le_pow_right (show 0 < p by omega) (show 1 ≤ r by omega)
    rw [Nat.pow_one] at he
    exact Nat.le_trans hp' he
  have h := uniform_expansion ps T L r hc hs hr hL
  rw [← phases_count] at h
  exact Nat.le_trans (phase_variance_bound _ L hm hs') (Nat.add_le_add_left h _)
end EqualRank070077

/- Natural -/
namespace EqualRank070077

def residues (qs : List Nat) (x : Nat) := qs.map fun q => x % q

def phaseCode (qs : List Nat) (b s i : Nat) := residues qs (b+s*(i+1))

def phaseHits (qs : List Nat) (b s N : Nat) (rs : List Nat) :=
  ((List.range N).filter fun i => decide (phaseCode qs b s i = rs)).length

theorem residues_mem (qs : List Nat) (x : Nat) (hp : ∀ q ∈ qs, 0 < q) :
    residues qs x ∈ phases qs := by
  induction qs with
  | nil => simp [residues, phases]
  | cons q qs ih =>
    have hq := hp q (by simp)
    have ht : ∀ r ∈ qs, 0 < r := fun r h => hp r (by simp [h])
    rw [phases, List.mem_flatMap]
    exact ⟨x%q, List.mem_range.mpr (Nat.mod_lt x hq),
      List.mem_map.mpr ⟨residues qs x, ih ht, rfl⟩⟩

theorem period_positive (qs : List Nat) (hp : ∀ q ∈ qs, 0 < q) : 0 < period qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q qs ih =>
    exact Nat.mul_pos (hp q (by simp)) (ih (fun r h => hp r (by simp [h])))

theorem coprime_period (p : Nat) (qs : List Nat) (hp : ∀ q ∈ qs, Nat.Coprime p q) :
    Nat.Coprime p (period qs) := by
  induction qs with
  | nil => exact Nat.coprime_one_right p
  | cons q qs ih =>
    exact (hp q (by simp)).mul_right (ih (fun r h => hp r (by simp [h])))

theorem residues_eq (qs : List Nat) (x y : Nat) (hc : qs.Pairwise Nat.Coprime) :
    residues qs x = residues qs y ↔ x % period qs = y % period qs := by
  induction qs with
  | nil => simp [residues, period, Nat.mod_one]
  | cons q qs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hc
    change x%q :: residues qs x = y%q :: residues qs y ↔
      x % (q * period qs) = y % (q * period qs)
    rw [List.cons.injEq, ih ht]
    have h := agree_mul q (period qs) y x (coprime_period _ _ hh)
    unfold agree at h
    split at h <;> split at h <;> split at h <;> omega

private theorem mod_diff (m i j : Nat) (hij : j ≤ i) :
    i % m = j % m ↔ m ∣ i - j := by
  constructor
  · intro h
    have h₁ := Nat.mod_add_div i m
    have h₂ := Nat.mod_add_div j m
    have hd := Nat.dvd_sub (Nat.dvd_mul_right m (i/m)) (Nat.dvd_mul_right m (j/m))
    have he : i-j = m*(i/m) - m*(j/m) := by omega
    exact he.symm ▸ hd
  · rintro ⟨k,h⟩
    have he : i = j + m*k := by omega
    rw [he, Nat.add_mul_mod_self_left]

private theorem prog_cancel (m b s i j : Nat) (hs : 0 < s)
    (hc : Nat.Coprime s m) (hij : j ≤ i) :
    (b+s*(i+1)) % m = (b+s*(j+1)) % m ↔ i % m = j % m := by
  have hle := Nat.add_le_add_left (Nat.mul_le_mul_left s (Nat.succ_le_succ hij)) b
  rw [mod_diff _ _ _ hle, mod_diff _ _ _ hij]
  have he : b+s*(i+1) - (b+s*(j+1)) = s*(i-j) := by
    rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add]
    omega
  rw [he]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_mul_right s (i-j)) h
    rw [Nat.mul_assoc] at hk
    exact ⟨k,Nat.mul_left_cancel hs hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨s*k,by rw [hk]; grind⟩

theorem phaseCode_eq (qs : List Nat) (b s i j : Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, Nat.Coprime s q) :
    phaseCode qs b s i = phaseCode qs b s j ↔ i % period qs = j % period qs := by
  unfold phaseCode
  rw [residues_eq qs _ _ hc]
  rcases Nat.le_total j i with h|h
  · exact prog_cancel _ _ _ _ _ hs (coprime_period s qs hp) h
  · exact eq_comm.trans ((prog_cancel _ _ _ _ _ hs (coprime_period s qs hp) h).trans eq_comm)

private theorem map_unique {α : Type} (xs : List Nat) (f : Nat → α) (hn : xs.Nodup)
    (hi : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih ht (fun i a j b => hi i (by simp [a]) j (by simp [b]))⟩
    intro h
    obtain ⟨i,hmem,he⟩ := List.mem_map.mp h
    have he' := hi i (by simp [hmem]) x (by simp) he
    exact hx (he' ▸ hmem)

private theorem full_perm {α : Type} [DecidableEq α] (xs ys : List α)
    (hn : xs.Nodup) (hs : xs ⊆ ys) (he : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := List.length_eq_zero_iff.mp he.symm
    simp [this]
  | cons x xs ih =>
    obtain ⟨hx,hn'⟩ := List.nodup_cons.mp hn
    have hmem : x ∈ ys := hs (by simp)
    have hs' : xs ⊆ ys.erase x := by
      intro y hy
      have hne : y ≠ x := by rintro rfl; exact hx hy
      exact (List.mem_erase_of_ne hne).mpr (hs (by simp [hy]))
    have he' : xs.length = (ys.erase x).length := by
      rw [List.length_erase_of_mem hmem,← he,List.length_cons]
      omega
    exact (List.Perm.cons x (ih _ hn' hs' he')).trans (List.perm_cons_erase hmem).symm

/-- A complete block is exactly a permutation of the phase sample space. -/
theorem phaseCode_perm (qs : List Nat) (b s : Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q) :
    ((List.range (period qs)).map (phaseCode qs b s)).Perm (phases qs) := by
  apply full_perm
  · apply map_unique _ _ List.nodup_range
    intro i hi j hj he
    have he' := (phaseCode_eq qs b s i j hs hc (fun q h => (hp q h).2)).mp he
    rwa [Nat.mod_eq_of_lt (List.mem_range.mp hi), Nat.mod_eq_of_lt (List.mem_range.mp hj)] at he'
  · intro rs h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact residues_mem qs _ (fun q h => (hp q h).1)
  · rw [List.length_map, List.length_range,phases_count]

theorem phaseHits_exact (qs : List Nat) (b s N : Nat) (rs : List Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q)
    (hr : rs ∈ phases qs) :
    ∃ k < period qs, phaseCode qs b s k = rs ∧
      phaseHits qs b s N rs = N / period qs + (if k < N % period qs then 1 else 0) := by
  have hm := period_positive qs (fun q h => (hp q h).1)
  have hv := (phaseCode_perm qs b s hs hc hp).mem_iff.mpr hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hv
  have ht := List.mem_range.mp hk
  refine ⟨k, ht, rfl, ?_⟩
  rw [← residueRow_eq _ _ _ hm ht]
  have he (i : Nat) : phaseCode qs b s i = phaseCode qs b s k ↔ i%period qs = k := by
    rw [phaseCode_eq qs b s i k hs hc (fun q h => (hp q h).2),Nat.mod_eq_of_lt ht]
  simp only [phaseHits, residueRow, he]

/-- Natural sum of any nonnegative integer weight of the phase vector. -/
def progressSum (qs : List Nat) (b s N : Nat) (F : List Nat → Nat) :=
  total (List.range N) (fun i => F (phaseCode qs b s i))

private theorem perm_total_nat {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x hp ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem progress_add (qs : List Nat) (b s N K : Nat) (F : List Nat → Nat) :
    progressSum qs b s (N+K) F =
      progressSum qs b s N F + progressSum qs (b+s*N) s K F := by
  have he (i : Nat) : phaseCode qs b s (N+i) = phaseCode qs (b+s*N) s i := by
    unfold phaseCode
    congr 1
    grind
  simp only [progressSum, total, List.range_add, List.map_append,
    List.map_map, Function.comp_def, he, List.sum_append]

theorem progress_period (qs : List Nat) (b s : Nat) (F : List Nat → Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q) :
    progressSum qs b s (period qs) F = total (phases qs) F := by
  have h := perm_total_nat ((phaseCode_perm qs b s hs hc hp).map F)
  rw [List.map_map] at h
  exact h

theorem progress_exact (qs : List Nat) (b s N : Nat) (F : List Nat → Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q) :
    progressSum qs b s N F =
      progressSum qs b s (N % period qs) F + (N / period qs) * total (phases qs) F := by
  have blocks (r k : Nat) : progressSum qs b s (r+period qs*k) F =
      progressSum qs b s r F + k * total (phases qs) F := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, progress_add, ih,
        progress_period _ _ _ _ hs hc hp, Nat.succ_mul]
      omega
  have h := blocks (N%period qs) (N/period qs)
  rw [Nat.mod_add_div] at h
  exact h

/-- For S the natural total and W the whole phase-space total, the difference
between S and NW/M is bounded by W.  This is particularly effective when F
is a squared centered count whose phase-space sum is already controlled. -/
theorem progress_discrepancy (qs : List Nat) (b s N : Nat) (F : List Nat → Nat) (hs : 0 < s)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q) :
    let S := progressSum qs b s N F
    let W := total (phases qs) F
    let M := period qs
    M*S ≤ N*W + M*W ∧ N*W ≤ M*S + M*W := by
  let M := period qs
  let W := total (phases qs) F
  have hr : N%M ≤ M :=
    Nat.le_of_lt (Nat.mod_lt N (period_positive qs (fun q h => (hp q h).1)))
  have h₁ : progressSum qs b s (N%M) F ≤ W := by
    have h := progress_add qs b s (N%M) (M-N%M) F
    rw [Nat.add_sub_of_le hr,progress_period _ _ _ _ hs hc hp] at h
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)
  have h₂ := Nat.mul_le_mul_left M h₁
  have h₃ := Nat.mul_le_mul_right W hr
  have h₄ := congrArg (fun n => n*W) (Nat.mod_add_div N M)
  simp only [Nat.add_mul] at h₄
  change M * progressSum qs b s N F ≤ N*W + M*W ∧ N*W ≤ M * progressSum qs b s N F + M*W
  rw [progress_exact _ _ _ _ _ hs hc hp]
  change M * (progressSum qs b s (N%M) F + (N/M)*W) ≤ N*W + M*W ∧
    N*W ≤ M * (progressSum qs b s (N%M) F + (N/M)*W) + M*W
  rw [Nat.mul_add, ← Nat.mul_assoc M (N/M) W]
  omega
end EqualRank070077

/- Truncation -/
namespace EqualRank070077

def divisorTerm (w : Nat → Int) (r x d : Nat) : Int :=
  if d^r ∣ x then w d else 0

def divisorSum (w : Nat → Int) (r U x : Nat) : Int :=
  ((List.range' 1 U).map (divisorTerm w r x)).sum

def cutError (w : Nat → Int) (r D U x : Nat) :=
  (divisorSum w r U x - divisorSum w r D x).natAbs

def hit (m x : Nat) : Nat := if m ∣ x then 1 else 0

/-- The count of multiples in an increasing progression cannot exceed
the count in the ambient positive interval. -/
theorem progression_hits (m b s N : Nat) (hm : 0 < m) (hs : 0 < s) :
    total (List.range N) (fun i => hit m (b+s*(i+1))) ≤ (b+s*N)/m := by
  induction N with
  | zero => simp [total]
  | succ N ih =>
    unfold total at *
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    have hlt : b+s*N < b+s*(N+1) := by rw [Nat.mul_succ]; omega
    by_cases h : m ∣ b+s*(N+1)
    · have hd : (b+s*N)/m < (b+s*(N+1))/m :=
        (Nat.div_lt_iff_lt_mul hm).mpr (by rw [Nat.div_mul_cancel h]; exact hlt)
      rw [hit, if_pos h]
      omega
    · rw [hit, if_neg h, Nat.add_zero]
      exact Nat.le_trans ih (Nat.div_le_div_right (Nat.le_of_lt hlt))

private theorem weighted_le (xs : List Nat) (f g h : Nat → Nat) (a b : Nat)
    (he : ∀ i ∈ xs, f i ≤ a * g i + b * h i) :
    total xs f ≤ a * total xs g + b * total xs h := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := he x (by simp)
    have ht := ih (fun i hi => he i (by simp [hi]))
    unfold total at *
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem divisorSum_succ (w : Nat → Int) (r U x : Nat) :
    divisorSum w r (U+1) x = divisorSum w r U x + divisorTerm w r x (U+1) := by
  simp only [divisorSum,List.range'_1_concat,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,Nat.add_comm 1 U]

private theorem cut_step (w : Nat → Int) (r D U x : Nat) (hw : ∀ d, (w d).natAbs ≤ 1) :
    cutError w r D (U+1) x ≤ cutError w r D U x + hit ((U+1)^r) x := by
  have h : (divisorTerm w r x (U+1)).natAbs ≤ hit ((U+1)^r) x := by
    by_cases hd : (U+1)^r ∣ x
    · simpa only [divisorTerm,hit,if_pos hd] using hw (U+1)
    · simp [divisorTerm,hit,hd]
  unfold cutError
  have shift (a b c : Int) : a+b-c = a-c+b := by omega
  rw [divisorSum_succ, shift]
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left h _)

private theorem scale_denominator (B D d r : Nat) (hr : 2 ≤ r) (hD : 0 < D) (hd : D ≤ d) :
    B / d^r ≤ (B / D^(r-2)) / (d*d) := by
  rw [Nat.div_div_eq_div_mul]
  apply Nat.div_le_div_left
  · have he : d^r = d^(r-2)*(d*d) := by
      rw [← Nat.pow_two,← Nat.pow_add,Nat.sub_add_cancel hr]
    rw [he]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd _)
  · have h : 0 < d := by omega
    exact Nat.mul_pos (Nat.pow_pos hD) (Nat.mul_pos h h)

/-- A finite denominator block (D,D+K] with a telescoping remainder.
The total error over the N actual starts is bounded regardless of K. -/
theorem signed_block (w : Nat → Int) (r D K b s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) :
    let B := (b+s*N) / D^(r-2)
    total (List.range N) (fun i => cutError w r D (D+K) (b+s*(i+1))) +
      B / (D+K) ≤ B / D := by
  induction K with
  | zero =>
    have hz (xs : List Nat) : total xs (fun _ => 0) = 0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih => unfold total at *; simp [ih]
    simp [cutError, hz]
  | succ K ih =>
    have hn : 0 < D+K := by omega
    have h₁ := weighted_le (List.range N)
      (fun i => cutError w r D (D+K+1) (b+s*(i+1)))
      (fun i => cutError w r D (D+K) (b+s*(i+1)))
      (fun i => hit ((D+K+1)^r) (b+s*(i+1))) 1 1
      (fun i _ => by simpa only [Nat.one_mul] using cut_step w r D (D+K) (b+s*(i+1)) hw)
    simp only [Nat.one_mul] at h₁
    have h₂ := progression_hits ((D+K+1)^r) b s N (Nat.pow_pos (by omega)) hs
    have h₃ := scale_denominator (b+s*N) D (D+K+1) r hr hD (by omega)
    have h₄ := integer_tail_step ((b+s*N) / D^(r-2)) (D+K) hn
    dsimp only at ih ⊢
    rw [← Nat.add_assoc D K 1]
    omega

theorem signed_truncation (w : Nat → Int) (r D U b s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hu : D ≤ U) (hs : 0 < s) :
    total (List.range N) (fun i => cutError w r D U (b+s*(i+1))) ≤
      (b+s*N) / D^(r-1) := by
  have h := signed_block w r D (U-D) b s N hw hr hD hs
  dsimp only at h
  rw [Nat.add_sub_of_le hu] at h
  have he : D^(r-1) = D^(r-2)*D := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  rw [Nat.div_div_eq_div_mul _ _ D,← he] at h
  exact Nat.le_trans (Nat.le_add_right _ _) h

/-- For a positive argument and exponent the sum through x already
contains every nonzero term. -/
def entireSum (w : Nat → Int) (r x : Nat) := divisorSum w r x x

theorem stabilizes (w : Nat → Int) (r U x : Nat) (hr : 0 < r) (hx : 0 < x)
    (hu : x ≤ U) : divisorSum w r U x = entireSum w r x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc x k 1,divisorSum_succ, ih]
    have h : ¬ (x+k+1)^r ∣ x := by
      intro hd
      have := Nat.le_trans (Nat.le_pow hr) (Nat.le_of_dvd hx hd)
      omega
    simp [divisorTerm,h]

def entireError (w : Nat → Int) (r D x : Nat) :=
  (entireSum w r x - divisorSum w r D x).natAbs

theorem entire_truncation (w : Nat → Int) (r D b s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) :
    total (List.range N) (fun i => entireError w r D (b+s*(i+1))) ≤
      (b+s*N) / D^(r-1) := by
  let U := D+(b+s*N)
  have h := signed_truncation w r D U b s N hw hr hD (Nat.le_add_right _ _) hs
  have he : total (List.range N) (fun i => entireError w r D (b+s*(i+1))) =
      total (List.range N) (fun i => cutError w r D U (b+s*(i+1))) := by
    unfold total
    congr 1
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    have hx : 0 < b+s*(i+1) := by
      have : 0 < s*(i+1) := Nat.mul_pos hs (Nat.succ_pos i)
      omega
    have hu : b+s*(i+1) ≤ U := by
      have := Nat.mul_le_mul_left s (show i+1 ≤ N by omega)
      unfold U
      omega
    unfold entireError cutError
    rw [stabilizes w r U _ (by omega) hx hu]
  exact he.symm ▸ h

def pairError (w : Nat → Int) (r D x y : Nat) :=
  (entireSum w r x * entireSum w r y -
    divisorSum w r D x * divisorSum w r D y).natAbs
end EqualRank070077

/- Shell -/
namespace EqualRank070077

theorem sum_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem sum_constant {α : Type} (xs : List α) (a : Nat) : total xs (fun _ => a) = xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem sum_scale {α : Type} (xs : List α) (a : Nat) (f : α → Nat) :
    total xs (fun x => a*f x) = a*total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem square_sum (B T U : Nat) (hT : 0 < T) :
    total (List.range' (T+1) U) (fun a => B/(a*a)) ≤ B/T := by
  suffices total (List.range' (T+1) U) (fun a => B/(a*a)) + B/(T+U) ≤ B/T from
    Nat.le_trans (Nat.le_add_right _ _) this
  induction U with
  | zero => simp [total]
  | succ U ih =>
    have he : T+1+U = T+U+1 := by omega
    have h := integer_tail_step B (T+U) (by omega)
    unfold total at *
    rw [List.range'_1_concat,List.map_append,List.sum_append,he]
    simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero]
    rw [← Nat.add_assoc T U 1]
    omega

theorem square_sum_all (B U : Nat) :
    total (List.range' 1 U) (fun a => B/(a*a)) ≤ 2*B := by
  cases U with
  | zero => simp [total]
  | succ U =>
    have h := square_sum B 1 U (by decide)
    unfold total at *
    rw [List.range'_succ,List.map_cons,List.sum_cons]
    simp only [Nat.one_mul,Nat.div_one] at *
    omega

def shell (B T U : Nat) :=
  total (List.range' (T+1) U) fun a =>
    total (List.range' (T+1) U) fun b => B/(a*a)/(b*b)

theorem shell_small (B T U : Nat) (ht : 0 < T) : shell B T U ≤ B/T/T := by
  apply Nat.le_trans _ (square_sum (B/T) T U ht)
  apply sum_mono
  intro a _
  have h := square_sum (B/(a*a)) T U ht
  rw [Nat.div_div_eq_div_mul B (a*a) T, Nat.mul_comm (a*a) T, ← Nat.div_div_eq_div_mul B T (a*a)] at h
  exact h

theorem shell_large (B U : Nat) : shell B 0 U ≤ 4*B := by
  have h := sum_mono (List.range' 1 U)
    (fun a => total (List.range' 1 U) (fun b => B/(a*a)/(b*b)))
    (fun a => 2*(B/(a*a))) (fun a _ => square_sum_all _ U)
  rw [sum_scale] at h
  have h' := square_sum_all B U
  simp only [shell,Nat.zero_add]
  omega

def shellCost (B D U g : Nat) := shell (B/(g*g)) (D/g) U

theorem shellCost_small (B D U g : Nat) (hg : 0 < g) (hd : g ≤ D) :
    shellCost B D U g ≤ (4*B)/(D*D) := by
  have ht := Nat.div_pos hd hg
  apply Nat.le_trans (shell_small _ _ _ ht)
  have h₁ := Nat.mod_add_div D g
  have h₂ := Nat.mod_lt D hg
  have h₃ := Nat.mul_le_mul_left g (show 1 ≤ D/g from ht)
  rw [Nat.mul_one] at h₃
  have h₄ : D ≤ 2*(g*(D/g)) := by omega
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.le_trans hg hd) (Nat.le_trans hg hd))).mpr
  let R := B/(g*g)/(D/g)/(D/g)
  have hR : R*((g*g*(D/g))*(D/g)) ≤ B := by
    unfold R
    rw [Nat.div_div_eq_div_mul B (g*g) (D/g),Nat.div_div_eq_div_mul B (g*g*(D/g)) (D/g)]
    exact Nat.div_mul_le_self _ _
  calc
    _ ≤ R * (2*(g*(D/g))*(2*(g*(D/g)))) := Nat.mul_le_mul_left R (Nat.mul_le_mul h₄ h₄)
    _ = 4 * (R*((g*g*(D/g))*(D/g))) := by grind
    _ ≤ 4*B := Nat.mul_le_mul_left 4 hR

theorem shell_total (B D U : Nat) (hD : 0 < D) :
    total (List.range' 1 (D+U)) (shellCost B D U) ≤ 8*B/D := by
  have h₁ := sum_mono (List.range' 1 D) (shellCost B D U) (fun _ => (4*B)/(D*D)) (by
    intro g hg
    obtain ⟨i,hi,hi'⟩ := List.mem_range'.mp hg
    exact shellCost_small B D U g (by omega) (by omega))
  rw [sum_constant,List.length_range'] at h₁
  have h₂ := sum_mono (List.range' (D+1) U) (shellCost B D U) (fun g => 4*(B/(g*g))) (by
    intro g hg
    obtain ⟨i,hi,hi'⟩ := List.mem_range'.mp hg
    unfold shellCost
    rw [Nat.div_eq_of_lt (show D < g by omega)]
    exact shell_large _ _)
  rw [sum_scale] at h₂
  have hs := square_sum B D U hD
  have h₃ := Nat.mul_le_mul_right D h₁
  have h₄ := Nat.mul_le_mul_right D (Nat.le_trans h₂ (Nat.mul_le_mul_left 4 hs))
  have he₁ : D * (4*B/(D*D)) * D ≤ 4*B := by
    rw [Nat.mul_comm D, Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  have he₂ : 4 * (B/D) * D ≤ 4*B := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)
  apply (Nat.le_div_iff_mul_le hD).mpr
  unfold total at *
  rw [← List.range'_append, Nat.one_mul, Nat.add_comm 1 D, List.map_append,List.sum_append,Nat.add_mul]
  omega
end EqualRank070077

/- LcmTail -/
namespace EqualRank070077

def rect {α β : Type} (xs : List α) (ys : α → List β) :=
  xs.flatMap fun x => (ys x).map (fun y => (x,y))

theorem mem_rect {α β : Type} (xs : List α) (ys : α → List β) (x : α) (y : β) :
    (x,y) ∈ rect xs ys ↔ x ∈ xs ∧ y ∈ ys x := by
  simp [rect]

theorem rect_nodup {α β : Type} (xs : List α) (ys : α → List β)
    (hx : xs.Nodup) (hy : ∀ x ∈ xs, (ys x).Nodup) : (rect xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x h
    exact List.Pairwise.map _ (fun i j h he => h (congrArg Prod.snd he)) (hy x h)
  · apply List.Pairwise.imp _ hx
    intro a b hab u hu v hv he
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
    exact hab (congrArg Prod.fst he)

theorem sum_rect {α β : Type} (xs : List α) (ys : α → List β) (f : α × β → Nat) :
    total (rect xs ys) f = total xs (fun x => total (ys x) (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold rect total at *
    simp only [List.flatMap_cons, List.map_append,List.map_map,List.sum_append,List.map_cons,
      List.sum_cons,Function.comp_def,ih]

private theorem perm_nat {xs ys : List Nat} (hp : xs.Perm ys) : xs.sum = ys.sum := by
  induction hp with
  | nil => rfl
  | cons x hp ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap x y xs => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem inject_total {α β : Type} [DecidableEq β] (xs : List α) (ys : List β)
    (f : α → Nat) (g : β → Nat) (a : α → β) (inv : β → α)
    (hn : xs.Nodup) (hm : ∀ x ∈ xs, a x ∈ ys)
    (hi : ∀ x ∈ xs, inv (a x) = x)
    (he : ∀ x ∈ xs, f x ≤ g (a x)) : total xs f ≤ total ys g := by
  induction xs generalizing ys with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have hy := hm x (by simp)
    have hr : ∀ y ∈ xs, a y ∈ ys.erase (a x) := by
      intro y h
      have hne : a y ≠ a x := by
        intro h'
        have heq := congrArg inv h'
        rw [hi y (by simp [h]),hi x (by simp)] at heq
        exact hx (heq ▸ h)
      exact (List.mem_erase_of_ne hne).mpr (hm y (by simp [h]))
    have hh := ih _ ht hr (fun y h => hi y (by simp [h])) (fun y h => he y (by simp [h]))
    unfold total
    rw [perm_nat ((List.perm_cons_erase hy).map g), List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (he x (by simp)) hh

def denominators (D U : Nat) := List.range' (D+1) U

theorem mem_denominators (D U d : Nat) :
    d ∈ denominators D U ↔ D < d ∧ d ≤ D+U := by
  unfold denominators
  rw [List.mem_range']
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · rintro ⟨h,h'⟩
    exact ⟨d-(D+1),by omega,by omega⟩

def factorPair (p : Nat × Nat) :=
  let g := p.1.gcd p.2
  (g,p.1/g,p.2/g)

def combinePair (t : Nat × Nat × Nat) := (t.1*t.2.1,t.1*t.2.2)

theorem factor_inverse (p : Nat × Nat) : combinePair (factorPair p) = p := by
  rcases p with ⟨d,e⟩
  exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e))
    (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e))

private theorem reduced_index (D U d g : Nat) (hd : d ∈ denominators D U)
    (hg : 0 < g) (hv : g ∣ d) : d/g ∈ denominators (D/g) (D+U) := by
  obtain ⟨h,h'⟩ := (mem_denominators D U d).mp hd
  apply (mem_denominators _ _ _).mpr
  refine ⟨(Nat.div_lt_iff_lt_mul hg).mpr (by rw [Nat.div_mul_cancel hv]; exact h),?_⟩
  have := Nat.div_le_self d g
  exact Nat.le_trans (Nat.le_trans this h') (Nat.le_add_left _ _)

def shellIndices (D U : Nat) :=
  let row := fun g => denominators (D/g) (D+U)
  rect (List.range' 1 (D+(D+U))) (fun g => rect (row g) (fun _ => row g))

theorem factor_mem (D U d e : Nat) (hd : d ∈ denominators D U) (he : e ∈ denominators D U) :
    factorPair (d,e) ∈ shellIndices D U := by
  have hh := (mem_denominators _ _ _).mp hd
  have h₀ : 0 < d := by omega
  have hg := Nat.gcd_pos_of_pos_left e h₀
  have hg' := Nat.gcd_le_left e h₀
  apply (mem_rect _ _ _ _).mpr
  constructor
  · apply List.mem_range'.mpr
    exact ⟨d.gcd e-1,by omega,by dsimp; omega⟩
  · exact (mem_rect _ _ _ _).mpr ⟨reduced_index _ _ _ _ hd hg (Nat.gcd_dvd_left d e),
        reduced_index _ _ _ _ he hg (Nat.gcd_dvd_right d e)⟩

def shellWeight (B : Nat) (t : Nat × Nat × Nat) :=
  B/(t.1*t.1)/(t.2.1*t.2.1)/(t.2.2*t.2.2)

theorem factor_lcm (B d e : Nat) (hd : 0 < d) :
    B/(d.lcm e * d.lcm e) = shellWeight B (factorPair (d,e)) := by
  let g := d.gcd e
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have he : d.lcm e = g*(d/g)*(e/g) := by
    apply Nat.mul_left_cancel hg
    calc
      _ = d*e := Nat.gcd_mul_lcm d e
      _ = (g*(d/g))*(g*(e/g)) := by
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e),Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
      _ = _ := by grind
  change _ = B/(g*g)/(d/g*(d/g))/(e/g*(e/g))
  rw [he,Nat.div_div_eq_div_mul B (g*g) _,Nat.div_div_eq_div_mul B _ _]
  congr 1
  grind

/-- Uniform joint-divisor tail, without any estimate on divisor growth. -/
theorem lcm_tail (B D U : Nat) (hD : 0 < D) :
    total (denominators D U) (fun d =>
      total (denominators D U) (fun e => B/(d.lcm e * d.lcm e))) ≤ 8*B/D := by
  let xs := denominators D U
  have h : total (rect xs (fun _ => xs)) (fun p => B/(p.1.lcm p.2 * p.1.lcm p.2)) ≤
      total (shellIndices D U) (shellWeight B) := by
    apply inject_total _ _ _ _ factorPair combinePair
    · exact rect_nodup _ _ (List.nodup_range') (fun _ _ => List.nodup_range')
    · rintro ⟨d,e⟩ h
      obtain ⟨hd,he⟩ := (mem_rect _ _ _ _).mp h
      exact factor_mem D U d e hd he
    · exact fun p _ => factor_inverse p
    · rintro ⟨d,e⟩ h
      obtain ⟨hd,_⟩ := (mem_rect _ _ _ _).mp h
      have h₀ := (mem_denominators D U d).mp hd
      exact Nat.le_of_eq (factor_lcm B d e (by omega))
  simp only [shellIndices,sum_rect] at h
  exact Nat.le_trans h (shell_total B D (D+U) hD)
end EqualRank070077

/- SecondTail -/
namespace EqualRank070077

theorem sum_plus {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = total ys (fun _ => 0)
    rw [sum_constant,Nat.mul_zero]
  | cons x xs ih =>
    change total ys (f x) + total xs (fun u => total ys (f u)) =
      total ys (fun y => f x y + total xs (fun u => f u y))
    rw [sum_plus,ih]

theorem sum_square (xs : List Nat) (f : Nat → Nat) :
    total xs f * total xs f =
      total xs (fun d => total xs (fun e => f d * f e)) := by
  simp only [sum_scale]
  have he (d : Nat) : f d * total xs f = total xs f * f d := Nat.mul_comm _ _
  simp only [he, sum_scale]

private theorem lcm_sq_dvd (d e x : Nat) (hd : 0 < d)
    (ha : d^2 ∣ x) (hb : e^2 ∣ x) : d.lcm e * d.lcm e ∣ x := by
  let g := d.gcd e
  let a := d/g
  let b := e/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have he : d.lcm e = g*a*b := by
    apply Nat.mul_left_cancel hg
    calc
      _ = d*e := Nat.gcd_mul_lcm d e
      _ = (g*a)*(g*b) := by
        unfold a b g
        rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left d e), Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)]
      _ = _ := by grind
  have hd' : g*a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have he' : g*b = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  rw [← hd',Nat.mul_pow] at ha
  rw [← he',Nat.mul_pow] at hb
  obtain ⟨k,hk⟩ := Nat.dvd_trans (Nat.dvd_mul_right _ _) ha
  rw [hk] at ha hb
  have hc : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hg' : 0 < g^2 := Nat.pow_pos hg
  have hh := (hc.pow 2 2).mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mul_dvd_mul_left hg' ha)
    (Nat.dvd_of_mul_dvd_mul_left hg' hb)
  rw [he,hk,← Nat.pow_two, Nat.mul_pow,Nat.mul_pow,Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ hh

private theorem joint_hit (r x d e : Nat) (hr : 2 ≤ r) (hd : 0 < d) :
    hit (d^r) x * hit (e^r) x ≤ hit (d.lcm e * d.lcm e) x := by
  by_cases ha : d^r ∣ x
  · by_cases hb : e^r ∣ x
    · have h := lcm_sq_dvd _ _ _ hd (Nat.dvd_trans (Nat.pow_dvd_pow d hr) ha)
        (Nat.dvd_trans (Nat.pow_dvd_pow e hr) hb)
      simp [hit,ha,hb,h]
    · simp [hit,hb]
  · simp [hit,ha]

private theorem sum_terms (w : Nat → Int) (r x : Nat) (ds : List Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) :
    ((ds.map (divisorTerm w r x)).sum).natAbs ≤ total ds (fun d => hit (d^r) x) := by
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    rw [List.map_cons,List.sum_cons]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    change _ ≤ hit (d^r) x + total ds (fun d => hit (d^r) x)
    apply Nat.add_le_add _ ih
    by_cases h : d^r ∣ x
    · simpa only [divisorTerm,hit,if_pos h] using hw d
    · simp [divisorTerm,hit,h]

theorem pointwise_square (w : Nat → Int) (r D U x : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r)
    (hx : 0 < x) (hu : x ≤ D+U) :
    entireError w r D x * entireError w r D x ≤
      total (denominators D U) (fun d => total (denominators D U)
        (fun e => hit (d.lcm e * d.lcm e) x)) := by
  have he : entireError w r D x ≤ total (denominators D U) (fun d => hit (d^r) x) := by
    unfold entireError
    rw [← stabilizes w r (D+U) x (by omega) hx hu]
    unfold divisorSum
    rw [← List.range'_append,Nat.one_mul,Nat.add_comm 1 D,List.map_append,List.sum_append]
    rw [Int.add_comm,Int.add_sub_cancel]
    exact sum_terms w r x _ hw
  have h := Nat.mul_self_le_mul_self he
  rw [sum_square] at h
  apply Nat.le_trans h
  apply sum_mono
  intro d hd
  apply sum_mono
  intro e _
  have hh := (mem_denominators D U d).mp hd
  exact joint_hit r x d e hr (by omega)

/-- No divisor growth bound and no sign assumptions beyond |w|≤1. -/
theorem entire_second_tail (w : Nat → Int) (r D b s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) :
    total (List.range N) (fun i =>
      entireError w r D (b+s*(i+1)) * entireError w r D (b+s*(i+1))) ≤
        8*(b+s*N)/D := by
  let U := b+s*N
  let ds := denominators D U
  have h := sum_mono (List.range N)
    (fun i => entireError w r D (b+s*(i+1)) * entireError w r D (b+s*(i+1)))
    (fun i => total ds (fun d => total ds (fun e => hit (d.lcm e * d.lcm e) (b+s*(i+1))))) (by
      intro i hi
      have h₀ : 0 < s*(i+1) := Nat.mul_pos hs (Nat.succ_pos i)
      have h₁ := Nat.mul_le_mul_left s (show i+1 ≤ N from List.mem_range.mp hi)
      apply pointwise_square w r D U _ hw hr (by omega)
      unfold U
      omega)
  rw [sum_swap] at h
  apply Nat.le_trans h
  apply Nat.le_trans _ (lcm_tail U D U hD)
  apply sum_mono
  intro d hd
  rw [sum_swap]
  apply sum_mono
  intro e he
  have hd' := (mem_denominators D U d).mp hd
  have he' := (mem_denominators D U e).mp he
  have hpos : 0 < d.lcm e := Nat.lcm_pos (by omega) (by omega)
  exact progression_hits _ b s N (Nat.mul_pos hpos hpos) hs

private theorem twice_cross (a b : Nat) : 2*(a*b) ≤ a*a+b*b := by
  have aux (u v : Nat) (h : u ≤ v) : 2*(u*v) ≤ u*u+v*v := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : u*u+(u+k)*(u+k) = 2*(u*(u+k)) + k*k := by grind
    rw [he]
    exact Nat.le_add_right _ _
  rcases Nat.le_total a b with h|h
  · exact aux a b h
  · rw [Nat.mul_comm a b,Nat.add_comm]
    exact aux b a h

def twiceBudget (w : Nat → Int) (r D x : Nat) :=
  let E := entireError w r D x
  2*E + E*E

private theorem pair_twice (w : Nat → Int) (r D x y : Nat)
    (hx : (entireSum w r x).natAbs ≤ 1) (hy : (entireSum w r y).natAbs ≤ 1) :
    2 * pairError w r D x y ≤ twiceBudget w r D x + twiceBudget w r D y := by
  have h (a b u v : Int) (ha : a.natAbs ≤ 1) (hb : b.natAbs ≤ 1) :
      (a*b-u*v).natAbs ≤ (a-u).natAbs + (b-v).natAbs + (a-u).natAbs*(b-v).natAbs := by
    have he : a*b-u*v = b*(a-u)+a*(b-v)-(a-u)*(b-v) := by grind
    rw [he]
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul]
    apply Nat.add_le_add_right
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    simpa only [Nat.one_mul] using Nat.add_le_add (Nat.mul_le_mul_right (a-u).natAbs hb)
      (Nat.mul_le_mul_right (b-v).natAbs ha)
  have h₁ : pairError w r D x y ≤ entireError w r D x + entireError w r D y +
      entireError w r D x * entireError w r D y :=
    h _ _ (divisorSum w r D x) (divisorSum w r D y) hx hy
  have h₂ := twice_cross (entireError w r D x) (entireError w r D y)
  simp only [twiceBudget]
  omega

theorem progression_budget (w : Nat → Int) (r D b s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) :
    total (List.range N) (fun i => twiceBudget w r D (b+s*(i+1))) * D ≤ 10*(b+s*N) := by
  have h₁ := entire_truncation w r D b s N hw hr hD hs
  have h₂ := entire_second_tail w r D b s N hw hr hD hs
  have he : D ≤ D^(r-1) := Nat.le_pow (by omega)
  have h₃ := (Nat.le_div_iff_mul_le hD).mp (Nat.le_trans h₁ (Nat.div_le_div_left he hD))
  have h₄ := (Nat.le_div_iff_mul_le hD).mp h₂
  unfold twiceBudget
  rw [sum_plus,sum_scale,Nat.add_mul,Nat.mul_assoc]
  omega

/-- Both full signed divisor sums have absolute value at most one.
No size hypothesis is required on either truncated sum. -/
theorem pair_tail_no_divisor_growth (w : Nat → Int) (r D b c s N : Nat)
    (hw : ∀ d, (w d).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s)
    (hb : ∀ i < N, (entireSum w r (b+s*(i+1))).natAbs ≤ 1)
    (hc : ∀ i < N, (entireSum w r (c+s*(i+1))).natAbs ≤ 1) :
    total (List.range N) (fun i => pairError w r D (b+s*(i+1)) (c+s*(i+1))) ≤
      5*((b+s*N)+(c+s*N))/D := by
  have h := sum_mono (List.range N)
    (fun i => 2 * pairError w r D (b+s*(i+1)) (c+s*(i+1)))
    (fun i => twiceBudget w r D (b+s*(i+1)) + twiceBudget w r D (c+s*(i+1)))
    (fun i hi => pair_twice _ _ _ _ _ (hb i (List.mem_range.mp hi)) (hc i (List.mem_range.mp hi)))
  rw [sum_scale,sum_plus] at h
  have he := Nat.mul_le_mul_right D h
  rw [Nat.mul_assoc,Nat.add_mul] at he
  have h₁ := progression_budget w r D b s N hw hr hD hs
  have h₂ := progression_budget w r D c s N hw hr hD hs
  apply (Nat.le_div_iff_mul_le hD).mpr
  omega
end EqualRank070077

/- ResidualAlgebra -/
namespace EqualRank070077

/-- The exact full, mixed (both orders), and short moments enter with
coefficients U², -UV, -UV, V², where V/U is the extra survival density. -/
def bilinear (U V : ℕ) (x y z w : ℤ) : ℤ :=
  (U : ℤ)^2*x - U*V*y - U*V*z + (V : ℤ)^2*w

private theorem upper_weight (a b e : ℕ) (x : ℤ) (hab : a ≤ b) (hx : x.natAbs ≤ e) :
    (a : ℤ)*x ≤ ↑(b*e) := by
  have h : ((a : ℤ)*x).natAbs ≤ b*e := by
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hab hx
  omega

private theorem transfer_le {x y a b : ℤ} (h : x ≤ y) (ha : a = x) (hb : b = y) : a ≤ b := by
  rw [ha,hb]; exact h

theorem combine_errors (U V D A : ℕ) (x y z w : ℤ)
    (hv : V ≤ U)
    (hx : x.natAbs*D ≤ 46*A) (hy : y.natAbs*D ≤ 8*A)
    (hz : z.natAbs*D ≤ 8*A) (hw : w.natAbs*D ≤ A) :
    (D : ℤ)*bilinear U V x y z w ≤ ↑(63*A*U^2 : ℕ) := by
  have huv : U*V ≤ U^2 := by rw [pow_two]; exact Nat.mul_le_mul_left U hv
  have h₁ := upper_weight (U^2) (U^2) (46*A) (x*D) (Nat.le_refl _)
    (by rw [Int.natAbs_mul,Int.natAbs_natCast]; exact hx)
  have h₂ := upper_weight (U*V) (U^2) (8*A) (-y*D) huv
    (by rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]; exact hy)
  have h₃ := upper_weight (U*V) (U^2) (8*A) (-z*D) huv
    (by rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]; exact hz)
  have h₄ := upper_weight (V^2) (U^2) A (w*D) (Nat.pow_le_pow_left hv _)
    (by rw [Int.natAbs_mul,Int.natAbs_natCast]; exact hw)
  have h := add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)
  simp only [Int.natCast_mul,Int.natCast_pow,Nat.cast_ofNat] at h ⊢
  unfold bilinear
  apply transfer_le h <;> ring

theorem model_residual (Q U V J K E : ℕ) (hj : J ≤ Q) (hk : U*K ≤ V*V + E) :
    bilinear U V (J*K : ℕ) (J*V : ℕ) (J*V : ℕ) (J*U : ℕ) ≤ ↑((Q*U)*E) := by
  have hu := Nat.mul_le_mul_left (J*U) hk
  rw [Nat.mul_add] at hu
  have h := Int.ofNat_le.mpr
    (hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right E (Nat.mul_le_mul_right U hj)) _))
  simp only [Int.natCast_mul,Int.natCast_add] at h ⊢
  have hw := sub_le_iff_le_add'.mpr h
  unfold bilinear
  apply transfer_le hw <;> ring

theorem residual_comparison (M U V D N p F G H E : ℕ) (x y z w : ℤ)
    (hv : V ≤ U) (hM : 0 < M)
    (he : bilinear U V F G G H ≤ ↑(M*E))
    (hx : ((M : ℤ)*x - (N : ℤ)*F).natAbs*D ≤ 46*p*N*M)
    (hy : ((M : ℤ)*y - (N : ℤ)*G).natAbs*D ≤ 8*p*N*M)
    (hz : ((M : ℤ)*z - (N : ℤ)*G).natAbs*D ≤ 8*p*N*M)
    (hw : ((M : ℤ)*w - (N : ℤ)*H).natAbs*D ≤ p*N*M) :
    (D : ℤ)*bilinear U V x y z w ≤ ↑(D*N*E + 63*p*N*U^2 : ℕ) := by
  rw [show 46*p*N*M=46*(p*N*M) by ring] at hx
  rw [show 8*p*N*M=8*(p*N*M) by ring] at hy hz
  have h₁ := combine_errors U V D (p*N*M) _ _ _ _ hv hx hy hz hw
  have h₂ := Int.mul_le_mul_of_nonneg_left he (Int.natCast_nonneg (D*N))
  have h := add_le_add h₁ h₂
  apply Int.le_of_mul_le_mul_left _ (show (0:ℤ) < M from Int.ofNat_lt.mpr hM)
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow,Nat.cast_ofNat,bilinear] at h ⊢
  apply transfer_le h <;> ring
end EqualRank070077

/- Official -/

/- MoebiusBridge -/
namespace EqualRank070077
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def PowerFree (r x : ℕ) : Prop := 1 ≤ x ∧ ∀ p : ℕ, p.Prime → ¬ p ^ r ∣ x
open scoped Classical in
noncomputable def flag (P : ℕ → Prop) (x : ℕ) : ℤ := if P x then 1 else 0

theorem moebius_weights (d : ℕ) : (μ d).natAbs ≤ 1 := by
  rcases moebius_eq_or d with h|h|h <;> rw [h] <;> decide

private theorem relevant_divisors (r x : ℕ) (hr : 0 < r) (hx : 0 < x) :
    (List.range' 1 x).toFinset.filter (fun d => d^r ∣ x) = (Nat.floorRoot r x).divisors := by
  have hn : Nat.floorRoot r x ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hr.ne',hx.ne'⟩
  ext d
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_range', Nat.mem_divisors,
    ← Nat.pow_dvd_iff_dvd_floorRoot]
  constructor
  · exact fun h => ⟨h.2,hn⟩
  · rintro ⟨hd,_⟩
    have hle := Nat.le_trans (Nat.le_pow hr) (Nat.le_of_dvd hx hd)
    have hpos : d ≠ 0 := by
      rintro rfl
      rw [zero_pow hr.ne',zero_dvd_iff] at hd
      exact hx.ne' hd
    exact ⟨⟨d-1,by omega,by omega⟩,hd⟩

theorem moebius_power_free (r x : ℕ) (hr : 0 < r) (hx : 0 < x) :
    entireSum μ r x = flag (PowerFree r) x := by
  have he : Nat.floorRoot r x = 1 ↔ PowerFree r x := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    simp only [PowerFree, ← Nat.pow_dvd_iff_dvd_floorRoot,
      show 1 ≤ x from hx, true_and]
  unfold entireSum divisorSum
  rw [← List.sum_toFinset _ (List.nodup_range')]
  change (∑ d ∈ (List.range' 1 x).toFinset, if d^r ∣ x then μ d else 0) = _
  rw [← Finset.sum_filter, relevant_divisors r x hr hx, ← coe_mul_zeta_apply,
    moebius_mul_coe_zeta, one_apply]
  unfold flag
  split <;> split <;> first | rfl | tauto
end EqualRank070077

/- OfficialBridge -/
namespace EqualRank070077
open scoped ArithmeticFunction.Moebius
open OMA.S_oeis_a070077

theorem powerFree_two : PowerFree 2 = (fun n => 1 ≤ n ∧ Squarefree n) := by
  funext n
  simp only [PowerFree, Nat.squarefree_iff_prime_squarefree, pow_two]

theorem powerFree_three : PowerFree 3 = IsCubefree := rfl
end EqualRank070077

/- OmitPrime -/
namespace EqualRank070077
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

def AwayFree (p r x : ℕ) : Prop :=
  1 ≤ x ∧ ∀ q : ℕ, q.Prime → q ≠ p → ¬ q^r ∣ x

def awayMu (p d : ℕ) : ℤ := if p ∣ d then 0 else μ d

theorem away_weights (p d : ℕ) : (awayMu p d).natAbs ≤ 1 := by
  unfold awayMu
  split
  · decide
  · exact moebius_weights d

private theorem away_dvd (p r x d : ℕ) (hp : p.Prime) (hr : 0 < r) (hx : 0 < x) :
    d ∣ ordCompl[p] (Nat.floorRoot r x) ↔ d^r ∣ x ∧ ¬ p ∣ d := by
  have hn : Nat.floorRoot r x ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hr.ne',hx.ne'⟩
  rw [Nat.pow_dvd_iff_dvd_floorRoot]
  constructor
  · intro h
    exact ⟨dvd_trans h (Nat.ordCompl_dvd _ _), fun hd =>
      Nat.not_dvd_ordCompl hp hn (dvd_trans hd h)⟩
  · exact fun h => Nat.dvd_ordCompl_of_dvd_not_dvd h.1 h.2

private theorem away_divisors (p r x : ℕ) (hp : p.Prime) (hr : 0 < r) (hx : 0 < x) :
    (List.range' 1 x).toFinset.filter (fun d => d^r ∣ x ∧ ¬p ∣ d) =
      (ordCompl[p] (Nat.floorRoot r x)).divisors := by
  have hn : Nat.floorRoot r x ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hr.ne',hx.ne'⟩
  ext d
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_range', Nat.mem_divisors,
    away_dvd _ _ _ _ hp hr hx]
  constructor
  · exact fun h => ⟨h.2,(Nat.ordCompl_pos p hn).ne'⟩
  · rintro ⟨⟨hd,he⟩,_⟩
    have hle := Nat.le_trans (Nat.le_pow hr) (Nat.le_of_dvd hx hd)
    have hpos : d ≠ 0 := by rintro rfl; exact he (dvd_zero p)
    exact ⟨⟨d-1,by omega,by omega⟩,hd,he⟩

theorem away_moebius (p r x : ℕ) (hp : p.Prime) (hr : 0 < r) (hx : 0 < x) :
    entireSum (awayMu p) r x = flag (AwayFree p r) x := by
  have he : ordCompl[p] (Nat.floorRoot r x) = 1 ↔ AwayFree p r x := by
    rw [Nat.eq_one_iff_not_exists_prime_dvd]
    constructor
    · intro h
      refine ⟨hx,fun q hq hne hd => h q hq ((away_dvd _ _ _ _ hp hr hx).mpr ⟨hd,?_⟩)⟩
      exact fun hdiv => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv).symm
    · intro h q hq hd
      obtain ⟨h₁,h₂⟩ := (away_dvd _ _ _ _ hp hr hx).mp hd
      exact h.2 q hq (by rintro rfl; exact h₂ dvd_rfl) h₁
  have ht : divisorTerm (awayMu p) r x = (fun d => if d^r ∣ x ∧ ¬p ∣ d then μ d else 0) := by
    funext d
    by_cases h : d^r ∣ x <;> by_cases h' : p ∣ d <;> simp [divisorTerm,awayMu,h,h']
  unfold entireSum divisorSum
  rw [ht, ← List.sum_toFinset _ (List.nodup_range')]
  rw [← Finset.sum_filter, away_divisors p r x hp hr hx, ← coe_mul_zeta_apply,
    moebius_mul_coe_zeta, one_apply]
  unfold flag
  split <;> split <;> first | rfl | tauto

private theorem one_multiple (m a L : ℕ) (hl : L < m) :
    total (List.range L) (fun i => hit m (a+(i+1))) ≤ 1 := by
  have hm : 0 < m := by omega
  have hc : [m].Pairwise Nat.Coprime := by simp
  have hp : ∀ q ∈ [m], 0 < q ∧ Nat.Coprime 1 q := by simp [hm]
  have hr : [0] ∈ phases [m] := by
    rw [phases,List.mem_flatMap]
    exact ⟨0,List.mem_range.mpr hm,List.mem_map.mpr ⟨[],by simp [phases],rfl⟩⟩
  obtain ⟨k,_,_,he⟩ := phaseHits_exact [m] a 1 L [0] (by decide) hc hp hr
  have hu : phaseHits [m] a 1 L [0] ≤ 1 := by
    rw [he]
    simp only [period, Nat.mul_one, Nat.div_eq_of_lt hl]
    split <;> omega
  have eq (xs : List ℕ) : total xs (fun i => hit m (a+(i+1))) =
      (xs.filter (fun i => decide (phaseCode [m] a 1 i = [0]))).length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      change hit m (a+(i+1)) + total xs (fun j => hit m (a+(j+1))) = _
      rw [ih,List.filter_cons]
      by_cases hd : m ∣ a+(i+1) <;>
        simp [hit,phaseCode,residues,Nat.dvd_iff_mod_eq_zero] at hd ⊢ <;> simp [hd,Nat.add_comm]
  rw [eq]
  exact hu

theorem omission_cost (p r a L : ℕ) (hr : 2 ≤ r) (hL : L < p^2) :
    total (List.range L) (fun i =>
      (flag (AwayFree p r) (a+(i+1)) - flag (PowerFree r) (a+(i+1))).natAbs) ≤ 1 := by
  have hp : 0 < p := by
    by_contra h
    have : p = 0 := by omega
    simp [this] at hL
  have hl := Nat.lt_of_lt_of_le hL (Nat.pow_le_pow_right hp hr)
  apply Nat.le_trans _ (one_multiple _ a L hl)
  apply sum_mono
  intro i _
  let x := a+(i+1)
  by_cases h : p^r ∣ x
  · change (flag (AwayFree p r) x - flag (PowerFree r) x).natAbs ≤ hit (p^r) x
    rw [hit, if_pos h]
    unfold flag
    split <;> split <;> decide
  · have he : AwayFree p r x ↔ PowerFree r x := by
      constructor
      · intro hf
        refine ⟨hf.1,fun q hq => ?_⟩
        by_cases he : q = p
        · exact he.symm ▸ h
        · exact hf.2 q hq he
      · exact fun hf => ⟨hf.1,fun q hq _ => hf.2 q hq⟩
    change (flag (AwayFree p r) x - flag (PowerFree r) x).natAbs ≤ hit (p^r) x
    unfold flag
    by_cases ha : AwayFree p r x
    · rw [if_pos ha, if_pos (he.mp ha)]; simp
    · rw [if_neg ha, if_neg (mt he.mpr ha)]; simp
end EqualRank070077

/- Centered -/
namespace EqualRank070077

noncomputable def win (P : ℕ → Prop) (a L : ℕ) : ℤ :=
  ((List.range L).map (fun i => flag P (a+(i+1)))).sum

theorem abs_sum_delta (xs : List ℕ) (f g : ℕ → ℤ) :
    ((xs.map f).sum - (xs.map g).sum).natAbs ≤
      total xs (fun i => (f i - g i).natAbs) := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_sub_add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

theorem win_omission (p r a L : ℕ) (hr : 2 ≤ r) (hl : L < p^2) :
    (win (PowerFree r) a L - win (AwayFree p r) a L).natAbs ≤ 1 := by
  rw [← Int.natAbs_neg, neg_sub]
  exact Nat.le_trans (abs_sum_delta _ _ _) (omission_cost p r a L hr hl)

def centered (A : ℕ) (C X : ℤ) := ((A : ℤ)*X-C).natAbs

theorem centered_perturb (A : ℕ) (C X Y : ℤ) (h : (X-Y).natAbs ≤ 1) :
    centered A C X ≤ centered A C Y + A := by
  have he : (A : ℤ)*X-C = (A*Y-C) + (A : ℤ)*(X-Y) := by ring
  unfold centered
  rw [he]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left A h).trans (Nat.le_of_eq (Nat.mul_one _))) _

theorem restore_centered_square (p r a L A : ℕ) (C : ℤ) (hr : 2 ≤ r) (hl : L < p^2) :
    centered A C (win (PowerFree r) a L)^2 ≤
      2 * centered A C (win (AwayFree p r) a L)^2 + 2*A^2 := by
  have h := centered_perturb A C _ _ (win_omission p r a L hr hl)
  apply Nat.le_trans (Nat.pow_le_pow_left h 2)
  generalize centered A C (win (AwayFree p r) a L) = u
  have he (v w : ℕ) (hv : v ≤ w) : (v+w)^2 ≤ 2*v^2+2*w^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
    have hh : 2*v^2+2*(v+k)^2 = (v+(v+k))^2 + k*k := by ring
    rw [hh]
    exact Nat.le_add_right _ _
  rcases Nat.le_total u A with h'|h'
  · exact he u A h'
  · rw [Nat.add_comm u A, Nat.add_comm (2*u^2)]
    exact he A u h'

theorem restore_mean_square (p r L A : ℕ) (C : ℤ) (starts : List ℕ)
    (hr : 2 ≤ r) (hl : L < p^2) :
    total starts (fun a => centered A C (win (PowerFree r) a L)^2) ≤
      2 * total starts (fun a => centered A C (win (AwayFree p r) a L)^2)
      + starts.length*(2*A^2) := by
  have h := sum_mono starts _ _ (fun a _ => restore_centered_square p r a L A C hr hl)
  rw [sum_plus, sum_scale, sum_constant] at h
  exact h

theorem restore_small_ball (p r a L A R : ℕ) (C : ℤ) (hr : 2 ≤ r) (hl : L < p^2)
    (h : centered A C (win (PowerFree r) a L) ≤ R) :
    centered A C (win (AwayFree p r) a L) ≤ R+A := by
  have hx := win_omission p r a L hr hl
  rw [← Int.natAbs_neg, neg_sub] at hx
  exact Nat.le_trans (centered_perturb A C _ _ hx) (Nat.add_le_add_right h _)
end EqualRank070077

/- Joint -/
namespace EqualRank070077

def joint (b c s d e i : ℕ) :=
  d ∣ b+s*(i+1) ∧ e ∣ c+s*(i+1)

instance (b c s d e i : ℕ) : Decidable (joint b c s d e i) := by unfold joint; infer_instance

def jointCount (b c s d e N : ℕ) :=
  ((List.range N).filter fun i => decide (joint b c s d e i)).length

def reducedPeriod (d e s : ℕ) := (d.lcm e) / ((d.lcm e).gcd s)

private theorem reduced_mod (m s i j : ℕ) (hm : 0 < m) :
    s*i ≡ s*j [MOD m] ↔ i ≡ j [MOD m/(m.gcd s)] := by
  constructor
  · intro h
    exact h.cancel_left_div_gcd hm
  · intro h
    have hc := (h.mul_left (s/(m.gcd s))).mul_left' (m.gcd s)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m s), ← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m s), ← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right m s)] at hc
    exact hc

theorem joint_class (b c s d e j : ℕ) (hd : 0 < d) (he : 0 < e)
    (hj : joint b c s d e j) (i : ℕ) :
    joint b c s d e i ↔ i % reducedPeriod d e s = j % reducedPeriod d e s := by
  have hm := Nat.lcm_pos hd he
  change _ ↔ i ≡ j [MOD (d.lcm e)/((d.lcm e).gcd s)]
  constructor
  · rintro ⟨hi,hk⟩
    have h₁ := Nat.ModEq.add_left_cancel' b
      (hi.modEq_zero_nat.trans hj.1.zero_modEq_nat)
    have h₂ := Nat.ModEq.add_left_cancel' c
      (hk.modEq_zero_nat.trans hj.2.zero_modEq_nat)
    exact Nat.ModEq.add_right_cancel' 1
      ((reduced_mod _ _ _ _ hm).mp (Nat.mod_lcm h₁ h₂))
  · intro h
    have hx := (reduced_mod _ _ _ _ hm).mpr (h.add_right 1)
    exact ⟨Nat.modEq_zero_iff_dvd.mp
      (((hx.of_dvd (Nat.dvd_lcm_left d e)).add_left b).trans hj.1.modEq_zero_nat),
      Nat.modEq_zero_iff_dvd.mp
      (((hx.of_dvd (Nat.dvd_lcm_right d e)).add_left c).trans hj.2.modEq_zero_nat)⟩

theorem joint_class_error (b c s d e j N : ℕ) (hd : 0 < d) (he : 0 < e)
    (hj : joint b c s d e j) :
    let k := reducedPeriod d e s
    k * jointCount b c s d e N < N + k ∧ N < k * jointCount b c s d e N + k := by
  let k := reducedPeriod d e s
  have hm := Nat.lcm_pos hd he
  have hk : 0 < k := Nat.div_pos (Nat.gcd_le_left s hm) (Nat.gcd_pos_of_pos_left s hm)
  have hc : jointCount b c s d e N = residueRow k N (j%k) := by
    simp only [jointCount,residueRow,joint_class b c s d e j hd he hj,k]
  have h := Nat.mod_add_div N k
  have hlt := Nat.mod_lt N hk
  change k * jointCount b c s d e N < N+k ∧ N < k * jointCount b c s d e N + k
  rw [hc,residueRow_eq _ _ _ hk (Nat.mod_lt j hk), Nat.mul_add]
  split <;> simp only [Nat.mul_one,Nat.mul_zero] <;> omega

private theorem cross_aux (k M N X Y : ℕ) (hk : 0 < k)
    (h : k*X < N+k) (h' : M < k*Y+k) : M*X ≤ N*Y+(M+N) := by
  apply Nat.le_of_mul_le_mul_left _ hk
  have h₁ := Nat.mul_le_mul_left M (Nat.le_of_lt h)
  have h₂ := Nat.mul_le_mul_left N (Nat.le_of_lt h')
  calc
    _ = M*(k*X) := by ring
    _ ≤ M*(N+k) := h₁
    _ = N*M+M*k := by ring
    _ ≤ N*(k*Y+k)+M*k := Nat.add_le_add_right h₂ _
    _ = _ := by ring

theorem joint_cross (b c s d e N M : ℕ) (hd : 0 < d) (he : 0 < e) :
    ((M : ℤ) * jointCount b c s d e N - (N : ℤ) * jointCount b c s d e M).natAbs ≤ M+N := by
  by_cases hj : ∃ j, joint b c s d e j
  · obtain ⟨j,hj⟩ := hj
    obtain ⟨h₁,h₂⟩ := joint_class_error b c s d e j N hd he hj
    obtain ⟨h₃,h₄⟩ := joint_class_error b c s d e j M hd he hj
    have hm := Nat.lcm_pos hd he
    have hk : 0 < reducedPeriod d e s :=
      Nat.div_pos (Nat.gcd_le_left s hm) (Nat.gcd_pos_of_pos_left s hm)
    have hx := cross_aux _ _ _ _ _ hk h₁ h₄
    have hy := cross_aux _ _ _ _ _ hk h₃ h₂
    rw [← Int.natCast_mul, ← Int.natCast_mul]
    omega
  · have hz (n : ℕ) : jointCount b c s d e n = 0 := by
      have hn (i : ℕ) : ¬ joint b c s d e i := fun h => hj ⟨i,h⟩
      simp [jointCount,hn]
    simp [hz]
end EqualRank070077

/- Weighted -/
namespace EqualRank070077

def stage (N : ℕ) (f : ℕ → ℤ) := ((List.range N).map f).sum

/-- After division by NM, the two empirical means differ by at most B/(NM). -/
def Cross (N M B : ℕ) (f : ℕ → ℤ) :=
  ((M : ℤ)*stage N f - (N : ℤ)*stage M f).natAbs ≤ B

theorem stage_add (N : ℕ) (f g : ℕ → ℤ) :
    stage N (fun i => f i + g i) = stage N f + stage N g := by
  unfold stage
  induction List.range N with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem cross_add (N M A B : ℕ) (f g : ℕ → ℤ) (hf : Cross N M A f) (hg : Cross N M B g) :
    Cross N M (A+B) (fun i => f i + g i) := by
  unfold Cross
  rw [stage_add,stage_add,mul_add,mul_add,add_sub_add_comm]
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hf hg)

theorem cross_sum (N M B : ℕ) (xs : List ℕ) (f : ℕ → ℕ → ℤ)
    (hf : ∀ x ∈ xs, Cross N M B (f x)) :
    Cross N M (xs.length * B) (fun i => (xs.map (fun x => f x i)).sum) := by
  induction xs with
  | nil =>
    simp [Cross,stage]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact cross_add _ _ _ _ _ _ (hf x (by simp)) (ih (fun y hy => hf y (by simp [hy])))

private theorem joint_total (xs : List ℕ) (b c s d e : ℕ) (z : ℤ) :
    (xs.map (fun i => if joint b c s d e i then z else 0)).sum =
      z * ((xs.filter (fun i => decide (joint b c s d e i))).length : ℤ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    by_cases h : joint b c s d e x <;> simp [h]
    ring

theorem term_cross (w : ℕ → ℤ) (r b c s d e N M : ℕ)
    (hw : ∀ n, (w n).natAbs ≤ 1) (hd : 0 < d) (he : 0 < e) :
    Cross N M (M+N) (fun i =>
      divisorTerm w r (b+s*(i+1)) d * divisorTerm w r (c+s*(i+1)) e) := by
  have heq (i : ℕ) :
      divisorTerm w r (b+s*(i+1)) d * divisorTerm w r (c+s*(i+1)) e =
      if joint b c s (d^r) (e^r) i then w d * w e else 0 := by
    by_cases h : d^r ∣ b+s*(i+1) <;> by_cases h' : e^r ∣ c+s*(i+1) <;>
      simp [divisorTerm,joint,h,h']
  have h₁ := joint_cross b c s (d^r) (e^r) N M (Nat.pow_pos hd) (Nat.pow_pos he)
  have h₂ : (w d*w e).natAbs ≤ 1 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hw d) (hw e)
  have aux (X Y A B Z : ℤ) : X*(Z*A) - Y*(Z*B) = Z*(X*A-Y*B) := by ring
  simp only [Cross,stage,heq,joint_total]
  rw [aux,Int.natAbs_mul]
  exact (Nat.mul_le_mul h₂ h₁).trans (Nat.le_of_eq (Nat.one_mul _))

private theorem zprod (xs : List ℕ) (f g : ℕ → ℤ) :
    (xs.map f).sum * (xs.map g).sum =
      (xs.map fun d => (xs.map fun e => f d * g e).sum).sum := by
  have one (ys : List ℕ) (a : ℤ) : (ys.map fun e => a * g e).sum = a * (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih => simp only [List.map_cons,List.sum_cons,ih,mul_add]
  simp only [one]
  generalize (xs.map g).sum = v
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,add_mul]

theorem truncated_cross (w : ℕ → ℤ) (r D b c s N M : ℕ)
    (hw : ∀ n, (w n).natAbs ≤ 1) :
    Cross N M (D*(D*(M+N))) (fun i =>
      divisorSum w r D (b+s*(i+1)) * divisorSum w r D (c+s*(i+1))) := by
  let xs := List.range' 1 D
  have h (d : ℕ) (hd : d ∈ xs) : 0 < d := by
    obtain ⟨i,_,he⟩ := List.mem_range'.mp hd
    omega
  have he := cross_sum N M (xs.length*(M+N)) xs
    (fun d i => (xs.map (fun e =>
      divisorTerm w r (b+s*(i+1)) d * divisorTerm w r (c+s*(i+1)) e)).sum)
    (fun d hd => cross_sum N M (M+N) xs
      (fun e i => divisorTerm w r (b+s*(i+1)) d * divisorTerm w r (c+s*(i+1)) e)
      (fun e he => term_cross w r b c s d e N M hw (h d hd) (h e he)))
  simp only [xs,List.length_range'] at he
  simp only [divisorSum,zprod]
  exact he

theorem move_cross (N M B R S : ℕ) (f g : ℕ → ℤ)
    (h : Cross N M B g)
    (hN : total (List.range N) (fun i => (f i-g i).natAbs) ≤ R)
    (hM : total (List.range M) (fun i => (f i-g i).natAbs) ≤ S) :
    Cross N M (B+M*R+N*S) f := by
  have h₁ := Nat.le_trans (abs_sum_delta _ f g) hN
  have h₂ := Nat.le_trans (abs_sum_delta _ f g) hM
  have he : (M : ℤ)*stage N f - (N : ℤ)*stage M f =
      ((M : ℤ)*stage N g - (N : ℤ)*stage M g) +
      (M : ℤ)*(stage N f-stage N g) - (N : ℤ)*(stage M f-stage M g) := by ring
  unfold Cross
  rw [he]
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ h₂)
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.add_le_add h (Nat.mul_le_mul_left M h₁)

def crossBudget (D b c s N M : ℕ) :=
  D*(D*(M+N)) + M*(5*((b+s*N)+(c+s*N))/D) + N*(5*((b+s*M)+(c+s*M))/D)

/-- A simultaneous two-point estimate, uniform in the two sample lengths.
Incompatible denominator pairs contribute zero; no gcd is discarded. -/
theorem full_cross (w : ℕ → ℤ) (r D b c s N M : ℕ)
    (hw : ∀ n, (w n).natAbs ≤ 1) (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s)
    (hu : ∀ x, 0 < x → (entireSum w r x).natAbs ≤ 1) :
    Cross N M (crossBudget D b c s N M) (fun i =>
      entireSum w r (b+s*(i+1)) * entireSum w r (c+s*(i+1))) := by
  have hp (u i : ℕ) : (entireSum w r (u+s*(i+1))).natAbs ≤ 1 :=
    hu _ (Nat.lt_of_lt_of_le (Nat.mul_pos hs (Nat.succ_pos i)) (Nat.le_add_left _ _))
  exact move_cross _ _ _ _ _ _ _ (truncated_cross w r D b c s N M hw)
    (pair_tail_no_divisor_growth w r D b c s N hw hr hD hs (fun i _ => hp b i) (fun i _ => hp c i))
    (pair_tail_no_divisor_growth w r D b c s M hw hr hD hs (fun i _ => hp b i) (fun i _ => hp c i))
end EqualRank070077

/- PhaseCost -/
namespace EqualRank070077

def GoodList (A : ℕ → Prop) (ps : List ℕ) (D : ℕ) :=
  (∀ q ∈ ps, A q) ∧ (∀ q, A q → q ≤ D → q ∈ ps)

def SieveLaw (A P : ℕ → Prop) (r : ℕ) :=
  ∀ x, 0 < x → (P x ↔ ∀ q, A q → ¬ q^r ∣ x)

def outside (r D x : ℕ) := entireError (fun _ => 1) r D x

private theorem term_lower (xs : List ℕ) (q r x : ℕ)
    (hq : q ∈ xs) (hd : q^r ∣ x) :
    1 ≤ (xs.map (divisorTerm (fun _ => 1) r x)).sum := by
  have h₀ (ys : List ℕ) : 0 ≤ (ys.map (divisorTerm (fun _ => 1) r x)).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.map_cons,List.sum_cons]
      exact add_nonneg (by simp [divisorTerm]; split <;> decide) ih
  induction xs with
  | nil => simp at hq
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hq with rfl|h
    · rw [divisorTerm,if_pos hd]
      exact le_add_of_nonneg_right (h₀ ys)
    · exact le_add_of_nonneg_of_le (by simp [divisorTerm]; split <;> decide) (ih h)

theorem outside_witness (q r D x : ℕ) (hr : 0 < r) (hx : 0 < x)
    (hq : D < q) (hd : q^r ∣ x) : 1 ≤ outside r D x := by
  have hle := Nat.le_trans (Nat.le_pow hr) (Nat.le_of_dvd hx hd)
  have hm := (mem_denominators D x q).mpr ⟨hq,by omega⟩
  have hh := term_lower _ _ _ _ hm hd
  unfold outside entireError
  rw [← stabilizes _ r (D+x) x hr hx (by omega)]
  unfold divisorSum
  rw [← List.range'_append,Nat.one_mul,Nat.add_comm 1 D,List.map_append,List.sum_append]
  rw [Int.add_comm,Int.add_sub_cancel]
  unfold denominators at hh
  omega

def finiteFree (ps : List ℕ) (r x : ℕ) := ∀ q ∈ ps, ¬ q^r ∣ x

theorem flag_cost (A P : ℕ → Prop) (ps : List ℕ) (r D x : ℕ)
    (hr : 0 < r) (hx : 0 < x) (ha : GoodList A ps D) (hf : SieveLaw A P r) :
    (flag P x - flag (finiteFree ps r) x).natAbs ≤ outside r D x := by
  by_cases h : P x
  · have he : finiteFree ps r x := fun q hq => (hf x hx).mp h q (ha.1 q hq)
    unfold flag
    rw [if_pos h,if_pos he]
    simp
  by_cases h' : finiteFree ps r x
  · have hn : ¬ ∀ q, A q → ¬ q^r ∣ x := mt (hf x hx).mpr h
    obtain ⟨q,hq⟩ := not_forall.mp hn
    have h₁ : A q := by by_contra hn; exact hq (fun h => (hn h).elim)
    have h₂ : q^r ∣ x := by by_contra hn; exact hq (fun _ => hn)
    have h₃ : D < q := Nat.lt_of_not_ge (fun h => h' q (ha.2 q h₁ h) h₂)
    unfold flag
    rw [if_neg h,if_pos h']
    exact outside_witness _ _ _ _ hr hx h₃ h₂
  · unfold flag
    rw [if_neg h,if_neg h']
    simp

theorem flag_pair_cost (A P : ℕ → Prop) (ps : List ℕ) (r D x y : ℕ)
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) (ha : GoodList A ps D) (hf : SieveLaw A P r) :
    (flag P x * flag P y - flag (finiteFree ps r) x * flag (finiteFree ps r) y).natAbs ≤
      outside r D x + outside r D y := by
  have hu (Q : ℕ → Prop) (n : ℕ) : (flag Q n).natAbs ≤ 1 := by unfold flag; split <;> decide
  have he (a b u v : ℤ) : a*b-u*v = b*(a-u)+u*(b-v) := by ring
  rw [he]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  simpa only [Nat.one_mul] using
    Nat.add_le_add (Nat.mul_le_mul (hu P y) (flag_cost A P ps r D x hr hx ha hf))
      (Nat.mul_le_mul (hu (finiteFree ps r) x) (flag_cost A P ps r D y hr hy ha hf))

noncomputable def pairStage (P : ℕ → Prop) (b c s N : ℕ) :=
  stage N (fun i => flag P (b+s*(i+1)) * flag P (c+s*(i+1)))

theorem period_tail_cost (A P : ℕ → Prop) (ps : List ℕ) (r D b c s M : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s)
    (ha : GoodList A ps D) (hf : SieveLaw A P r) :
    (pairStage P b c s M - pairStage (finiteFree ps r) b c s M).natAbs ≤
      (b+s*M)/D^(r-1) + (c+s*M)/D^(r-1) := by
  have hp (u i : ℕ) : 0 < u+s*(i+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hs (Nat.succ_pos i)) (Nat.le_add_left _ _)
  unfold pairStage stage
  apply Nat.le_trans (abs_sum_delta _ _ _)
  have h := sum_mono (List.range M) _ _
    (fun i _ => flag_pair_cost A P ps r D _ _ (by omega) (hp b i) (hp c i) ha hf)
  rw [sum_plus] at h
  exact Nat.le_trans h (Nat.add_le_add
    (entire_truncation (fun _ => 1) r D b s M (fun _ => by decide) hr hD hs)
    (entire_truncation (fun _ => 1) r D c s M (fun _ => by decide) hr hD hs))
end EqualRank070077

/- Transfer -/
namespace EqualRank070077

def powers (ps : List ℕ) (r : ℕ) := ps.map fun q => q^r

private theorem reverse_site (m t x L : ℕ) (ht : t ≤ L) :
    (L+x)%m = (L-t)%m ↔ m ∣ t+x := by
  rw [eq_comm]
  change L-t ≡ L+x [MOD m] ↔ _
  rw [Nat.modEq_iff_dvd' (by omega : L-t ≤ L+x)]
  rw [show L+x-(L-t) = t+x by omega]

theorem reversed_flag (ps : List ℕ) (r t x L : ℕ) (ht : t ≤ L) :
    flag (finiteFree ps r) (t+x) =
    (survives (powers ps r) (residues (powers ps r) (L+x)) (L-t) : ℤ) := by
  induction ps with
  | nil => simp [flag,finiteFree,powers,residues,survives]
  | cons p ps ih =>
    have hf : finiteFree (p::ps) r (t+x) ↔ ¬ p^r ∣ t+x ∧ finiteFree ps r (t+x) := by
      simp [finiteFree]
    change flag _ _ = (↑(keep (p^r) ((L+x)%(p^r)) (L-t) *
      survives (powers ps r) (residues (powers ps r) (L+x)) (L-t)) : ℤ)
    rw [Int.natCast_mul, ← ih]
    by_cases h : p^r ∣ t+x
    · have h' := (reverse_site (p^r) t x L ht).mpr h
      have hn := mt hf.mp (show ¬ (¬ p^r ∣ t+x ∧ finiteFree ps r (t+x)) by tauto)
      simp [keep,h',flag,hn]
    · have h' := mt (reverse_site (p^r) t x L ht).mp h
      simp only [keep, if_neg h',Int.natCast_one,one_mul]
      unfold flag
      split <;> split <;> first | rfl | tauto

def modelPair (ps : List ℕ) (r L b c : ℕ) :=
  let qs := powers ps r
  total (phases qs) (fun rs => survives qs rs (L-b) * survives qs rs (L-c))

theorem period_pair_exact (ps : List ℕ) (r L b c s : ℕ)
    (hb : b ≤ L) (hc : c ≤ L) (hs : 0 < s) (hp : ps.Pairwise Nat.Coprime)
    (hq : ∀ p ∈ ps, 0 < p ∧ Nat.Coprime s p) :
    pairStage (finiteFree ps r) b c s (period (powers ps r)) = (modelPair ps r L b c : ℤ) := by
  let qs := powers ps r
  let F := fun rs => survives qs rs (L-b)*survives qs rs (L-c)
  have h₁ : qs.Pairwise Nat.Coprime := List.Pairwise.map _ (fun _ _ h => h.pow r r) hp
  have h₂ : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.pow_pos (hq p hp).1,(hq p hp).2.pow_right r⟩
  have he (xs : List ℕ) :
      (xs.map fun i => flag (finiteFree ps r) (b+s*(i+1)) * flag (finiteFree ps r) (c+s*(i+1))).sum =
        (total xs (fun i => F (phaseCode qs L s i)) : ℤ) := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,ih,reversed_flag _ _ _ _ L hb,reversed_flag _ _ _ _ L hc]
      unfold total at *
      rw [List.map_cons,List.sum_cons,Int.natCast_add]
      unfold F
      rw [Int.natCast_mul]
      rfl
  unfold pairStage stage
  rw [he]
  exact congrArg (fun n : ℕ => (n : ℤ)) (progress_period qs L s F hs h₁ h₂)

def transferBudget (D r b c s N M : ℕ) :=
  crossBudget D b c s N M + N*((b+s*M)/D^(r-1) + (c+s*M)/D^(r-1))

theorem natural_to_model (A P : ℕ → Prop) (w : ℕ → ℤ) (ps : List ℕ) (r D L b c s N : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) (hb : b ≤ L) (hc : c ≤ L)
    (hp : ps.Pairwise Nat.Coprime) (hq : ∀ p ∈ ps, 0 < p ∧ Nat.Coprime s p)
    (ha : GoodList A ps D) (hf : SieveLaw A P r)
    (hw : ∀ n, (w n).natAbs ≤ 1) (hμ : ∀ x, 0 < x → entireSum w r x = flag P x) :
    let M := period (powers ps r)
    ((M : ℤ)*pairStage P b c s N - (N : ℤ)*modelPair ps r L b c).natAbs ≤
      transferBudget D r b c s N M := by
  let M := period (powers ps r)
  have hu (x : ℕ) (hx : 0 < x) : (entireSum w r x).natAbs ≤ 1 := by
    rw [hμ x hx]
    unfold flag
    split <;> decide
  have hx (u i : ℕ) : 0 < u+s*(i+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hs (Nat.succ_pos i)) (Nat.le_add_left _ _)
  have h₁ := full_cross w r D b c s N M hw hr hD hs hu
  simp only [Cross,fun i => hμ (b+s*(i+1)) (hx b i),
    fun i => hμ (c+s*(i+1)) (hx c i)] at h₁
  have h₂ := period_tail_cost A P ps r D b c s M hr hD hs ha hf
  rw [period_pair_exact ps r L b c s hb hc hs hp hq] at h₂
  have he : (M : ℤ)*pairStage P b c s N - (N : ℤ)*modelPair ps r L b c =
      ((M : ℤ)*pairStage P b c s N - (N : ℤ)*pairStage P b c s M) +
      (N : ℤ)*(pairStage P b c s M - modelPair ps r L b c) := by ring
  dsimp only
  rw [he]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.add_le_add h₁ (Nat.mul_le_mul_left N h₂)
end EqualRank070077

/- PrimeTransfer -/
namespace EqualRank070077
open scoped ArithmeticFunction.Moebius

def primeModel (A : ℕ → Prop) [DecidablePred A] (B : ℕ) :=
  (List.range (B+1)).filter (fun q => decide (A q))

theorem primeModel_good (A : ℕ → Prop) [DecidablePred A] (B D : ℕ) (h : D ≤ B) :
    GoodList A (primeModel A B) D := by
  constructor
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · intro q hq hd
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true hq⟩

private theorem prime_pairs (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p) :
    ps.Pairwise Nat.Coprime := by
  induction ps with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨hh,ht⟩ := List.nodup_cons.mp hn
    have hu : ∀ q ∈ ps, Nat.Prime q := fun q h => hp q (by simp [h])
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ht hu⟩
    intro q hq
    exact (Nat.coprime_primes (hp p (by simp)) (hu q hq)).mpr (by
      intro h
      exact hh (h.symm ▸ hq))

theorem all_prime_transfer (r D B L b c N : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hB : D ≤ B) (hb : b ≤ L) (hc : c ≤ L) :
    let ps := primeModel Nat.Prime B
    let M := period (powers ps r)
    ((M : ℤ)*pairStage (PowerFree r) b c 1 N - (N : ℤ)*modelPair ps r L b c).natAbs ≤
      transferBudget D r b c 1 N M := by
  let ps := primeModel Nat.Prime B
  have ha := primeModel_good Nat.Prime B D hB
  have hp := prime_pairs ps (List.Pairwise.filter _ List.nodup_range) ha.1
  have hq : ∀ p ∈ ps, 0 < p ∧ Nat.Coprime 1 p :=
    fun p h => ⟨(ha.1 p h).pos, Nat.coprime_one_left p⟩
  have hf : SieveLaw Nat.Prime (PowerFree r) r :=
    fun x hx => ⟨fun h => h.2,fun h => ⟨hx,h⟩⟩
  exact natural_to_model Nat.Prime (PowerFree r) μ ps r D L b c 1 N
    hr hD (by decide) hb hc hp hq ha hf moebius_weights
    (fun x hx => moebius_power_free r x (by omega) hx)

theorem away_prime_transfer (p r D B L b c N : ℕ) (hP : Nat.Prime p)
    (hr : 2 ≤ r) (hD : 0 < D) (hB : D ≤ B) (hb : b ≤ L) (hc : c ≤ L) :
    let ps := primeModel (fun q => Nat.Prime q ∧ q ≠ p) B
    let M := period (powers ps r)
    ((M : ℤ)*pairStage (AwayFree p r) b c p N - (N : ℤ)*modelPair ps r L b c).natAbs ≤
      transferBudget D r b c p N M := by
  let ps := primeModel (fun q => Nat.Prime q ∧ q ≠ p) B
  have ha := primeModel_good (fun q => Nat.Prime q ∧ q ≠ p) B D hB
  have hp := prime_pairs ps (List.Pairwise.filter _ List.nodup_range) (fun q h => (ha.1 q h).1)
  have hq : ∀ q ∈ ps, 0 < q ∧ Nat.Coprime p q := fun q h =>
    ⟨(ha.1 q h).1.pos, (Nat.coprime_primes hP (ha.1 q h).1).mpr (Ne.symm (ha.1 q h).2)⟩
  have hf : SieveLaw (fun q => Nat.Prime q ∧ q ≠ p) (AwayFree p r) r := by
    intro x hx
    exact ⟨fun h q hq => h.2 q hq.1 hq.2,fun h => ⟨hx,fun q hq he => h q ⟨hq,he⟩⟩⟩
  exact natural_to_model _ _ (awayMu p) ps r D L b c p N
    hr hD hP.pos hb hc hp hq ha hf (away_weights p)
    (fun x hx => away_moebius p r x hP (by omega) hx)
end EqualRank070077

/- WindowCross -/
namespace EqualRank070077

def zs {α : Type} (xs : List α) (f : α → ℤ) := (xs.map f).sum

theorem zsNat {α : Type} (xs : List α) (f : α → ℕ) :
    zs xs (fun x => (f x : ℤ)) = (total xs f : ℤ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold zs total at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.natCast_add,ih]

theorem zs_add {α : Type} (xs : List α) (f g : α → ℤ) :
    zs xs (fun x => f x+g x) = zs xs f + zs xs g := List.sum_map_add

theorem zs_one {α : Type} (xs : List α) (a : ℤ) :
    zs xs (fun _ => a) = (xs.length : ℤ) * a := by
  induction xs with
  | nil => simp [zs]
  | cons x xs ih =>
    unfold zs at *
    rw [List.map_cons,List.sum_cons,ih,List.length_cons]
    simp only [Int.natCast_add,Int.natCast_one]; ring

theorem zs_mul {α : Type} (xs : List α) (a : ℤ) (f : α → ℤ) :
    zs xs (fun x => a*f x) = a * zs xs f := List.sum_map_mul_left _ _ _

theorem zs_mul_right {α : Type} (xs : List α) (f : α → ℤ) (a : ℤ) :
    zs xs (fun x => f x*a) = zs xs f * a := List.sum_map_mul_right _ _ _

theorem zs_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℤ) :
    zs xs (fun x => zs ys (f x)) = zs ys (fun y => zs xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = zs ys (fun _ => 0)
    rw [zs_one,mul_zero]
  | cons x xs ih =>
    change zs ys (f x)+zs xs (fun u => zs ys (f u)) =
      zs ys (fun y => f x y + zs xs (fun u => f u y))
    rw [zs_add,ih]

def gap {α β : Type} (xs : List α) (ys : List β) (f : α → ℤ) (g : β → ℤ) :=
  ((ys.length : ℤ)*zs xs f - (xs.length : ℤ)*zs ys g).natAbs

theorem gap_sum {α β : Type} (xs : List α) (ys : List β) (is : List ℕ) (E : ℕ)
    (f : ℕ → α → ℤ) (g : ℕ → β → ℤ)
    (h : ∀ i ∈ is, gap xs ys (f i) (g i) ≤ E) :
    gap xs ys (fun x => zs is (fun i => f i x)) (fun y => zs is (fun i => g i y)) ≤
      is.length*E := by
  induction is with
  | nil => simp [gap,zs]
  | cons i is ih =>
    have hh := ih (fun j hj => h j (by simp [hj]))
    change gap xs ys (fun x => f i x + zs is (fun j => f j x))
      (fun y => g i y + zs is (fun j => g j y)) ≤ _
    unfold gap
    rw [zs_add,zs_add,mul_add,mul_add,add_sub_add_comm,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h i (by simp)) hh)

theorem gap_square {α β : Type} (xs : List α) (ys : List β) (is : List ℕ) (E : ℕ)
    (f : ℕ → α → ℤ) (g : ℕ → β → ℤ)
    (h : ∀ i ∈ is, ∀ j ∈ is,
      gap xs ys (fun x => f i x*f j x) (fun y => g i y*g j y) ≤ E) :
    gap xs ys (fun x => (zs is (fun i => f i x))^2)
      (fun y => (zs is (fun i => g i y))^2) ≤ is.length*(is.length*E) := by
  have he := gap_sum xs ys is (is.length*E)
    (fun i x => zs is (fun j => f i x*f j x))
    (fun i y => zs is (fun j => g i y*g j y))
    (fun i hi => gap_sum xs ys is E (fun j x => f i x*f j x) (fun j y => g i y*g j y) (h i hi))
  simp only [zs_mul,zs_mul_right] at he
  simp only [pow_two]
  exact he

theorem gap_first {α β : Type} (xs : List α) (ys : List β) (is : List ℕ) (E : ℕ)
    (f : ℕ → α → ℤ) (g : ℕ → β → ℤ)
    (hf : ∀ i x, f i x*f i x=f i x) (hg : ∀ i x, g i x*g i x=g i x)
    (h : ∀ i ∈ is, ∀ j ∈ is,
      gap xs ys (fun x => f i x*f j x) (fun y => g i y*g j y) ≤ E) :
    gap xs ys (fun x => zs is (fun i => f i x)) (fun y => zs is (fun i => g i y)) ≤
      is.length*E := by
  apply gap_sum
  intro i hi
  simpa only [hf,hg] using h i hi i hi

theorem reversed_total (L : ℕ) (qs rs : List ℕ) :
    zs (List.range L) (fun i => (survives qs rs (L-(i+1)) : ℤ)) =
      (survivors L qs rs : ℤ) := by
  have hr : (List.range L).reverse = (List.range L).map (fun i => L-(i+1)) := by
    rw [List.range_eq_range',List.reverse_range', ← List.range_eq_range']
    apply List.map_congr_left
    intro i _
    omega
  rw [zsNat]
  unfold survivors total
  rw [← List.sum_reverse ((List.range L).map (survives qs rs)),← List.map_reverse,
    hr,List.map_map]
  rfl

theorem budget_mono (D r L b c s N M : ℕ) (hb : b ≤ L) (hc : c ≤ L) :
    transferBudget D r b c s N M ≤ transferBudget D r L L s N M := by
  unfold transferBudget crossBudget
  repeat first | apply Nat.add_le_add | apply Nat.mul_le_mul_left |
    apply Nat.div_le_div_right | exact Nat.le_refl _ | exact hb | exact hc

theorem window_moment_gaps (P : ℕ → Prop) (ps : List ℕ) (r L s N E : ℕ)
    (h : ∀ b ≤ L, ∀ c ≤ L,
      (((period (powers ps r) : ℤ)*pairStage P b c s N -
        (N : ℤ)*modelPair ps r L b c).natAbs ≤ E)) :
    let qs := powers ps r
    let X := fun n => win P (s*(n+1)) L
    let Y := fun rs => (survivors L qs rs : ℤ)
    gap (List.range N) (phases qs) X Y ≤ L*E ∧
    gap (List.range N) (phases qs) (fun i => (X i)^2) (fun rs => (Y rs)^2) ≤ L*(L*E) := by
  let qs := powers ps r
  let f := fun i n => flag P (i+1+s*(n+1))
  let g := fun i rs => (survives qs rs (L-(i+1)) : ℤ)
  have hf (i n : ℕ) : f i n*f i n = f i n := by unfold f flag; split <;> decide
  have hg (i : ℕ) (rs : List ℕ) : g i rs*g i rs = g i rs := by
    unfold g
    rw [← Int.natCast_mul,survives_idem]
  have hx (n : ℕ) : zs (List.range L) (fun i => f i n) = win P (s*(n+1)) L := by
    unfold zs f win
    simp only [Nat.add_comm (s*(n+1))]
  have hy (rs : List ℕ) : zs (List.range L) (fun i => g i rs) = (survivors L qs rs : ℤ) :=
    reversed_total _ _ _
  have hp : ∀ i ∈ List.range L, ∀ j ∈ List.range L,
      gap (List.range N) (phases qs) (fun x => f i x*f j x) (fun y => g i y*g j y) ≤ E := by
    intro i hi j hj
    unfold gap g
    simp only [phases_count,List.length_range,← Int.natCast_mul, zsNat]
    exact h (i+1) (List.mem_range.mp hi) (j+1) (List.mem_range.mp hj)
  have h₁ := gap_first (List.range N) (phases qs) (List.range L) E f g hf hg hp
  have h₂ := gap_square (List.range N) (phases qs) (List.range L) E f g hp
  simp only [hx,hy,List.length_range] at h₁ h₂
  exact ⟨h₁,h₂⟩
end EqualRank070077

/- WindowEnergy -/
namespace EqualRank070077

theorem energy_identity {α : Type} (xs : List α) (X : α → ℤ) (M W : ℕ) :
    (total xs (fun x => centered M W (X x)^2) : ℤ) =
      (M : ℤ)^2*zs xs (fun x => (X x)^2) - 2*M*W*zs xs X + (xs.length : ℤ)*W^2 := by
  have he (x : α) : (↑(centered M W (X x)^2) : ℤ) =
      (M : ℤ)^2*(X x)^2 + (-(2*M*W))*X x + W^2 := by
    unfold centered
    rw [Int.natCast_pow,Int.natAbs_pow_two]
    ring
  rw [← zsNat]
  simp only [he,zs_add,zs_one,zs_mul]
  ring

private theorem energy_algebra (M N W V T L E : ℕ) (X Y : ℤ)
    (hfirst : ((M : ℤ)*X - (N : ℤ)*W).natAbs ≤ L*E)
    (hsecond : ((M : ℤ)*Y - (N : ℤ)*V).natAbs ≤ L*(L*E))
    (hvar : M*V ≤ W*W+M*M*(2*T)) :
    (M : ℤ)^2*Y - 2*M*W*X + (N : ℤ)*W^2 ≤
      (↑(N*M*M*(2*T) + M*(L*(L*E)) + 2*W*(L*E)) : ℤ) := by
  have h₁ : (N : ℤ)*W - (M : ℤ)*X ≤ ↑(L*E) := by omega
  have h₂ : (M : ℤ)*Y - (N : ℤ)*V ≤ ↑(L*(L*E)) := by omega
  have h₃ := Int.ofNat_le.mpr hvar
  simp only [Int.natCast_add,Int.natCast_mul,Nat.cast_ofNat] at h₃ ⊢
  have h₄ := Int.mul_le_mul_of_nonneg_left h₃ (Int.natCast_nonneg N)
  have h₅ := Int.mul_le_mul_of_nonneg_left h₂ (Int.natCast_nonneg M)
  have h₆ := Int.mul_le_mul_of_nonneg_left h₁ (Int.natCast_nonneg (2*W))
  simp only [Int.natCast_mul,Nat.cast_ofNat] at h₅ h₆
  calc
    _ = (N : ℤ)*(M*V) + (M : ℤ)*(M*Y - N*V) + 2*(W : ℤ)*(N*W - M*X) - N*(W:ℤ)^2 := by ring
    _ ≤ _ := sub_le_sub (add_le_add (add_le_add h₄ h₅) h₆) (le_refl _)
    _ = _ := by ring

theorem energy_transfer {α β : Type} (xs : List α) (ys : List β) (X : α → ℤ) (Y : β → ℕ)
    (T L E : ℕ)
    (hfirst : gap xs ys X (fun y => (Y y : ℤ)) ≤ L*E)
    (hsecond : gap xs ys (fun x => (X x)^2) (fun y => (Y y : ℤ)^2) ≤ L*(L*E))
    (hvar : ys.length*total ys (fun y => Y y*Y y) ≤
      total ys Y*total ys Y + ys.length*ys.length*(2*T)) :
    let M := ys.length
    let W := total ys Y
    total xs (fun x => centered M W (X x)^2) ≤
      xs.length*M*M*(2*T) + M*(L*(L*E)) + 2*W*(L*E) := by
  unfold gap at hfirst hsecond
  rw [zsNat] at hfirst
  have he (y : β) : (Y y : ℤ)^2 = ↑(Y y*Y y) := by rw [pow_two,Int.natCast_mul]
  simp only [he,zsNat] at hsecond
  dsimp only
  apply Int.ofNat_le.mp
  rw [energy_identity]
  exact energy_algebra _ _ _ _ _ _ _ _ _ hfirst hsecond hvar

theorem single_le_period (qs : List ℕ) : singleWays qs ≤ period qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih => exact Nat.mul_le_mul (Nat.sub_le q 1) ih

noncomputable def windowEnergy (P : ℕ → Prop) (s N L M W : ℕ) :=
  total (List.range N) (fun n => centered M W (win P (s*(n+1)) L)^2)

theorem energy_from_sites (P : ℕ → Prop) (ps : List ℕ) (r L s N E T : ℕ)
    (hr : 2 ≤ r) (hT : L ≤ T^r)
    (hp : ps.Pairwise Nat.Coprime) (hs : ∀ p ∈ ps, 2 ≤ p)
    (h : ∀ b ≤ L, ∀ c ≤ L,
      ((period (powers ps r) : ℤ)*pairStage P b c s N -
        (N : ℤ)*modelPair ps r L b c).natAbs ≤ E) :
    let M := period (powers ps r)
    let W := L * singleWays (powers ps r)
    windowEnergy P s N L M W ≤ N*M*M*(2*T) + 3*M*L*L*E := by
  have hs' : ∀ q ∈ powers ps r, 2 ≤ q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact Nat.le_trans (hs p hp) (Nat.le_pow (by omega))
  obtain ⟨h₁,h₂⟩ := window_moment_gaps P ps r L s N E h
  have hu := energy_transfer (List.range N) (phases (powers ps r))
    (fun n => win P (s*(n+1)) L) (survivors L (powers ps r))
    T L E h₁ h₂ (uniform_phase_variance ps T L r hp hs hr hT)
  dsimp only at hu ⊢
  rw [List.length_range,phases_count,phase_first _ _ hs'] at hu
  apply Nat.le_trans hu
  have h₃ := Nat.mul_le_mul_right (L*E)
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L (single_le_period (powers ps r))))
  apply Nat.le_trans (Nat.add_le_add_left h₃ _)
  exact Nat.le_of_eq (by ring)
end EqualRank070077

/- NaturalWindow -/
namespace EqualRank070077

private theorem tail_scale (D L s N : ℕ) (hl : L ≤ s*N) :
    (5*((L+s*N)+(L+s*N))/D)*D ≤ 20*(s*N) := by
  have h := Nat.div_mul_le_self (5*((L+s*N)+(L+s*N))) D
  omega

theorem budget_scale (D r L s N M : ℕ) (hr : 2 ≤ r) (_hD : 0 < D)
    (hM : N ≤ M) (hL : L ≤ s*N) (hc : D^3 ≤ s*N) :
    transferBudget D r L L s N M * D ≤ 46*s*N*M := by
  have hl := Nat.le_trans hL (Nat.mul_le_mul_left s hM)
  have hterm : ((L+s*M)/D^(r-1))*D ≤ 2*(s*M) := by
    have h : D ≤ D^(r-1) := Nat.le_pow (by omega)
    have hu := Nat.le_trans (Nat.mul_le_mul_left ((L+s*M)/D^(r-1)) h)
      (Nat.div_mul_le_self (L+s*M) (D^(r-1)))
    omega
  have h₀ : D*(D*(M+N))*D ≤ (s*N)*(2*M) := by
    rw [show D*(D*(M+N))*D = D^3*(M+N) by ring]
    exact Nat.mul_le_mul hc (by omega)
  have h₁ := Nat.mul_le_mul_left M (tail_scale D L s N hL)
  have h₂ := Nat.mul_le_mul_left N (tail_scale D L s M hl)
  have h₃ := Nat.mul_le_mul_left N (Nat.add_le_add hterm hterm)
  unfold transferBudget crossBudget
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc M _ D,
    Nat.mul_assoc N _ D,Nat.mul_assoc N _ D,Nat.add_mul _ _ D]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂) h₃)
  exact Nat.le_of_eq (by ring)

private theorem model_coprime (A : ℕ → Prop) [DecidablePred A] (B : ℕ)
    (h : ∀ q, A q → Nat.Prime q) :
    (primeModel A B).Pairwise Nat.Coprime ∧ (∀ q ∈ primeModel A B, 2 ≤ q) := by
  have hp (q : ℕ) (hq : q ∈ primeModel A B) : Nat.Prime q :=
    h q ((primeModel_good A B B (Nat.le_refl _)).1 q hq)
  have hn : (primeModel A B).Nodup := List.Pairwise.filter _ List.nodup_range
  exact ⟨List.Pairwise.imp_of_mem (fun ha hb hne =>
      (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr hne) hn, fun q hq => (hp q hq).two_le⟩

theorem explicit_energy (P : ℕ → Prop) (ps : List ℕ) (r D L s N T : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hT : L ≤ T^r)
    (hp : ps.Pairwise Nat.Coprime) (hs : ∀ p ∈ ps, 2 ≤ p)
    (hM : N ≤ period (powers ps r)) (hL : L ≤ s*N) (hc : D^3 ≤ s*N)
    (h : ∀ b ≤ L, ∀ c ≤ L,
      ((period (powers ps r) : ℤ)*pairStage P b c s N -
        (N : ℤ)*modelPair ps r L b c).natAbs ≤
      transferBudget D r b c s N (period (powers ps r))) :
    let M := period (powers ps r)
    let W := L * singleWays (powers ps r)
    windowEnergy P s N L M W * D ≤ N*M*M*(2*T*D + 138*s*L^2) := by
  let M := period (powers ps r)
  let E := transferBudget D r L L s N M
  have he := energy_from_sites P ps r L s N E T hr hT hp hs
    (fun b hb c hc => Nat.le_trans (h b hb c hc) (budget_mono _ _ _ _ _ _ _ _ hb hc))
  have hu := Nat.mul_le_mul_right D he
  rw [Nat.add_mul,Nat.mul_assoc (3*M*L*L) E D] at hu
  have hb := budget_scale D r L s N M hr hD hM hL hc
  apply Nat.le_trans hu
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (3*M*L*L) hb) _)
  dsimp only [M]
  exact Nat.le_of_eq (by ring)

theorem natural_window_variance (r D B L N T : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hB : D ≤ B) (hT : L ≤ T^r)
    (hM : N ≤ period (powers (primeModel Nat.Prime B) r))
    (hL : L ≤ N) (hc : D^3 ≤ N) :
    let qs := powers (primeModel Nat.Prime B) r
    let M := period qs
    let W := L * singleWays qs
    windowEnergy (PowerFree r) 1 N L M W * D ≤ N*M*M*(2*T*D + 138*L^2) := by
  obtain ⟨hp,hs⟩ := model_coprime Nat.Prime B (fun _ h => h)
  have he := explicit_energy (PowerFree r) (primeModel Nat.Prime B) r D L 1 N T
    hr hD hT hp hs hM (by simpa using hL) (by simpa using hc)
    (fun b hb c hc => all_prime_transfer r D B L b c N hr hD hB hb hc)
  simpa only [Nat.mul_one] using he

theorem multiples_window_variance (p r D B L N T : ℕ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hD : 0 < D) (hB : D ≤ B) (hT : L ≤ T^r)
    (hM : N ≤ period (powers (primeModel (fun q => Nat.Prime q ∧ q ≠ p) B) r))
    (hL : L ≤ p*N) (hc : D^3 ≤ p*N) (hl : L < p^2) :
    let qs := powers (primeModel (fun q => Nat.Prime q ∧ q ≠ p) B) r
    let M := period qs
    let W := L * singleWays qs
    windowEnergy (PowerFree r) p N L M W * D ≤
      N*M*M*((4*T+2)*D + 276*p*L^2) := by
  let ps := primeModel (fun q => Nat.Prime q ∧ q ≠ p) B
  let M := period (powers ps r)
  let W := L * singleWays (powers ps r)
  obtain ⟨hp,hs⟩ := model_coprime (fun q => Nat.Prime q ∧ q ≠ p) B (fun _ h => h.1)
  have he := explicit_energy (AwayFree p r) ps r D L p N T hr hD hT hp hs hM hL hc
    (fun b hb c hc => away_prime_transfer p r D B L b c N hP hr hD hB hb hc)
  have h := restore_mean_square p r L M W ((List.range N).map (fun i => p*(i+1))) hr hl
  simp only [total,List.map_map, Function.comp_def,List.length_map,List.length_range] at h
  have hu : windowEnergy (PowerFree r) p N L M W ≤
      2 * windowEnergy (AwayFree p r) p N L M W + N*(2*M^2) := h
  have hx := Nat.mul_le_mul_right D hu
  rw [Nat.add_mul,Nat.mul_assoc 2 _ D] at hx
  apply Nat.le_trans hx
  apply Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 he) _)
  dsimp only [M,ps]
  exact Nat.le_of_eq (by ring)

private theorem member_dvd_period (q : ℕ) (qs : List ℕ) (h : q ∈ qs) : q ∣ period qs := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rw [period]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

private theorem includes_prime (A : ℕ → Prop) [DecidablePred A] (B r q : ℕ)
    (ha : ∀ p, A p → Nat.Prime p) (hq : A q) (hB : q ≤ B) (hr : 0 < r) :
    q ≤ period (powers (primeModel A B) r) := by
  have hh := primeModel_good A B B (Nat.le_refl _)
  have hm : q^r ∈ powers (primeModel A B) r := List.mem_map.mpr ⟨q,hh.2 q hq hB,rfl⟩
  have hp : 0 < period (powers (primeModel A B) r) := by
    apply period_positive
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    exact Nat.pow_pos (ha p (hh.1 p hp)).pos
  exact Nat.le_trans (Nat.le_pow hr) (Nat.le_of_dvd hp (member_dvd_period _ _ hm))

/-- Both period lower bounds hold for all sufficiently large prime cutoffs. -/
theorem eventual_periods (N p r D : ℕ) (hr : 0 < r) :
    ∃ B₀ ≥ D, ∀ B ≥ B₀,
      N ≤ period (powers (primeModel Nat.Prime B) r) ∧
      N ≤ period (powers (primeModel (fun q => Nat.Prime q ∧ q ≠ p) B) r) := by
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (N+p+D+1)
  refine ⟨q, by omega, fun B hB => ⟨?_,?_⟩⟩
  · exact Nat.le_trans (by omega : N ≤ q)
      (includes_prime Nat.Prime B r q (fun _ h => h) hprime hB hr)
  · exact Nat.le_trans (by omega : N ≤ q)
      (includes_prime (fun a => Nat.Prime a ∧ a ≠ p) B r q (fun _ h => h.1)
        ⟨hprime,by omega⟩ hB hr)
end EqualRank070077

/- MixedCross -/
namespace EqualRank070077

private theorem phase_equation (c s Q i j : ℕ) (hj : j < Q) :
    Q ∣ (Q-j+c) + s*(i+1) ↔ j = (c+s*(i+1))%Q := by
  have he : Q-j+c+s*(i+1) = Q+(c+s*(i+1))-j := by omega
  rw [he,← Nat.modEq_iff_dvd' (by omega : j ≤ Q+(c+s*(i+1)))]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hj,Nat.add_mod_left]

private theorem residue_cross (b c s d Q j N M : ℕ) (a : ℤ)
    (hd : 0 < d) (hj : j < Q) (ha : a.natAbs ≤ 1) :
    Cross N M (M+N) (fun i =>
      if d ∣ b+s*(i+1) ∧ j = (c+s*(i+1))%Q then a else 0) := by
  let f := fun i => if d ∣ b+s*(i+1) ∧ j = (c+s*(i+1))%Q then a else 0
  have h (xs : List ℕ) : (xs.map f).sum =
      a*((xs.filter fun i => decide (joint b (Q-j+c) s d Q i)).length : ℤ) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
      have he : joint b (Q-j+c) s d Q x ↔ d ∣ b+s*(x+1) ∧ j = (c+s*(x+1))%Q := by
        unfold joint
        rw [phase_equation _ _ _ _ _ hj]
      by_cases hx : joint b (Q-j+c) s d Q x
      · rw [if_pos (decide_eq_true hx),List.length_cons,Int.natCast_add,Int.natCast_one]
        unfold f
        rw [if_pos (he.mp hx)]
        ring
      · rw [if_neg (by simp [hx] : ¬decide (joint b (Q-j+c) s d Q x) = true)]
        change f x + _ = _
        rw [show f x = 0 by unfold f; rw [if_neg (mt he.mpr hx)], zero_add]
  have ht (n : ℕ) : stage n f = a * jointCount b (Q-j+c) s d Q n := h (List.range n)
  change Cross N M (M+N) f
  unfold Cross
  rw [ht,ht]
  have he (x y u v : ℤ) : x*(a*u)-y*(a*v)=a*(x*u-y*v) := by ring
  rw [he,Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul ha
    (joint_cross _ _ _ _ _ _ _ hd (by omega))) (Nat.le_of_eq (Nat.one_mul _))

private theorem mixed_term (w g : ℕ → ℤ) (r b c s d Q N M : ℕ)
    (hd : 0 < d) (hQ : 0 < Q) (hw : ∀ n, (w n).natAbs ≤ 1) (hg : ∀ n, (g n).natAbs ≤ 1) :
    Cross N M (Q*(M+N))
      (fun i => divisorTerm w r (b+s*(i+1)) d * g ((c+s*(i+1))%Q)) := by
  let f := fun j i =>
    if d^r ∣ b+s*(i+1) ∧ j = (c+s*(i+1))%Q then w d * g j else 0
  have he (i : ℕ) : ((List.range Q).map (fun j => f j i)).sum =
      divisorTerm w r (b+s*(i+1)) d * g ((c+s*(i+1))%Q) := by
    by_cases h : d^r ∣ b+s*(i+1)
    · simp only [f,h,true_and, divisorTerm,if_true]
      rw [← List.sum_toFinset _ List.nodup_range,Finset.sum_ite_eq',
        if_pos (List.mem_toFinset.mpr (List.mem_range.mpr (Nat.mod_lt _ hQ)))]
    · simp [f,h,divisorTerm]
  have hx := cross_sum N M (M+N) (List.range Q) f
    (fun j hj => residue_cross b c s (d^r) Q j N M (w d*g j) (Nat.pow_pos hd)
      (List.mem_range.mp hj) (by rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hw d) (hg j)))
  simp only [he,List.length_range] at hx
  exact hx

def mixedBudget (D r Q b s N M : ℕ) :=
  D*(Q*(M+N)) + M*((b+s*N)/D^(r-1)) + N*((b+s*M)/D^(r-1))

theorem mixed_cross (w g : ℕ → ℤ) (r D b c s Q N M : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) (hQ : 0 < Q)
    (hw : ∀ n, (w n).natAbs ≤ 1) (hg : ∀ n, (g n).natAbs ≤ 1) :
    Cross N M (mixedBudget D r Q b s N M)
      (fun i => entireSum w r (b+s*(i+1)) * g ((c+s*(i+1))%Q)) := by
  let f := fun i => entireSum w r (b+s*(i+1)) * g ((c+s*(i+1))%Q)
  let t := fun i => divisorSum w r D (b+s*(i+1)) * g ((c+s*(i+1))%Q)
  have ht := cross_sum N M (Q*(M+N)) (List.range' 1 D)
    (fun d i => divisorTerm w r (b+s*(i+1)) d * g ((c+s*(i+1))%Q))
    (fun d hd => mixed_term w g r b c s d Q N M
      (by obtain ⟨k,_,hk⟩ := List.mem_range'.mp hd; omega) hQ hw hg)
  simp only [List.length_range', List.sum_map_mul_right] at ht
  have h (K : ℕ) : total (List.range K) (fun i => (f i-t i).natAbs) ≤ (b+s*K)/D^(r-1) := by
    apply Nat.le_trans _ (entire_truncation w r D b s K hw hr hD hs)
    apply sum_mono
    intro i _
    unfold f t entireError
    rw [← Int.sub_mul,Int.natAbs_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (hg _)) (Nat.le_of_eq (Nat.mul_one _))
  exact move_cross N M (D*(Q*(M+N))) _ _ f t ht (h N) (h M)
end EqualRank070077

/- MixedPeriod -/
namespace EqualRank070077

private theorem base_dvd (q : ℕ) (qs : List ℕ) (h : q ∈ qs) : q ∣ period qs := by
  induction qs with
  | nil => simp at h
  | cons t ts ih =>
    rw [period]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

theorem finite_flag_period (ps : List ℕ) (r x : ℕ) :
    flag (finiteFree ps r) (x % period (powers ps r)) = flag (finiteFree ps r) x := by
  let Q := period (powers ps r)
  have ht : x % Q ≡ x [MOD Q] := by unfold Nat.ModEq; rw [Nat.mod_mod]
  have he (q : ℕ) (hq : q ∈ ps) : q^r ∣ x % Q ↔ q^r ∣ x :=
    ht.dvd_iff (base_dvd _ _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
  have hf : finiteFree ps r (x % Q) ↔ finiteFree ps r x :=
    ⟨fun h q hq hd => h q hq ((he q hq).mpr hd),
      fun h q hq hd => h q hq ((he q hq).mp hd)⟩
  change flag _ (x%Q) = _
  unfold flag
  split <;> split <;> first | rfl | tauto

noncomputable def mixedStage (P : ℕ → Prop) (small : List ℕ) (r b c s N : ℕ) :=
  stage N (fun i => flag P (b+s*(i+1)) * flag (finiteFree small r) (c+s*(i+1)))

def mixedModel (small large : List ℕ) (r L b c : ℕ) :=
  let qs := powers (small++large) r
  let ts := powers small r
  total (phases qs) (fun rs =>
    survives qs rs (L-b) * survives ts (rs.take ts.length) (L-c))

theorem mixed_period_exact (small large : List ℕ) (r L b c s : ℕ)
    (hb : b ≤ L) (hc : c ≤ L) (hs : 0 < s) (hp : (small++large).Pairwise Nat.Coprime)
    (hq : ∀ p ∈ small++large, 0 < p ∧ Nat.Coprime s p) :
    let ps := small++large
    mixedStage (finiteFree ps r) small r b c s (period (powers ps r)) =
      (mixedModel small large r L b c : ℤ) := by
  let ps := small++large
  let qs := powers ps r
  let ts := powers small r
  let F := fun rs => survives qs rs (L-b) * survives ts (rs.take ts.length) (L-c)
  have h₁ : qs.Pairwise Nat.Coprime := List.Pairwise.map _ (fun _ _ h => h.pow r r) hp
  have h₂ : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime s q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.pow_pos (hq p hp).1,(hq p hp).2.pow_right r⟩
  have ht (x : ℕ) : (residues qs x).take ts.length = residues ts x := by
    have he : residues qs x = residues ts x ++ residues (powers large r) x := by
      simp only [residues,qs,ps,ts,powers,List.map_append]
    rw [he,← show (residues ts x).length = ts.length by simp [residues],List.take_left]
  have he (i : ℕ) :
      flag (finiteFree ps r) (b+s*(i+1)) * flag (finiteFree small r) (c+s*(i+1)) =
        (F (phaseCode qs L s i) : ℤ) := by
    rw [reversed_flag ps r b _ L hb,reversed_flag small r c _ L hc]
    unfold F phaseCode
    rw [ht,Int.natCast_mul]
  dsimp only
  change zs (List.range (period qs)) (fun i => flag (finiteFree ps r) (b+s*(i+1)) * flag (finiteFree small r) (c+s*(i+1))) = _
  simp only [he,zsNat]
  exact congrArg (fun n : ℕ => (n : ℤ)) (progress_period qs L s F hs h₁ h₂)

def mixedTransferBudget (D r Q b s N M : ℕ) :=
  mixedBudget D r Q b s N M + N*((b+s*M)/D^(r-1))

theorem mixed_to_model (A P : ℕ → Prop) (w : ℕ → ℤ) (small large : List ℕ) (r D L b c s N : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hs : 0 < s) (hb : b ≤ L) (hc : c ≤ L)
    (hp : (small++large).Pairwise Nat.Coprime)
    (hq : ∀ p ∈ small++large, 0 < p ∧ Nat.Coprime s p)
    (ha : GoodList A (small++large) D) (hf : SieveLaw A P r)
    (hw : ∀ n, (w n).natAbs ≤ 1) (hμ : ∀ x, 0 < x → entireSum w r x = flag P x) :
    let Q := period (powers small r)
    let M := period (powers (small++large) r)
    ((M : ℤ)*mixedStage P small r b c s N - (N : ℤ)*mixedModel small large r L b c).natAbs ≤
      mixedTransferBudget D r Q b s N M := by
  let Q := period (powers small r)
  let M := period (powers (small++large) r)
  have hQ : 0 < Q := by
    apply period_positive
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos (hq p (by simp [hp])).1
  have hg (n : ℕ) : (flag (finiteFree small r) n).natAbs ≤ 1 := by
    unfold flag
    split <;> decide
  have hpos (i : ℕ) : 0 < b+s*(i+1) :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hs (Nat.succ_pos i)) (Nat.le_add_left _ _)
  have h₁ := mixed_cross w (flag (finiteFree small r)) r D b c s Q N M hr hD hs hQ hw hg
  simp only [Cross,fun i => hμ (b+s*(i+1)) (hpos i),Q,finite_flag_period] at h₁
  have h₂ : (mixedStage P small r b c s M -
      mixedStage (finiteFree (small++large) r) small r b c s M).natAbs ≤ (b+s*M)/D^(r-1) := by
    unfold mixedStage stage
    apply Nat.le_trans (abs_sum_delta _ _ _)
    apply Nat.le_trans _ (entire_truncation (fun _ => 1) r D b s M (fun _ => by decide) hr hD hs)
    apply sum_mono
    intro i _
    rw [← Int.sub_mul,Int.natAbs_mul]
    have h := Nat.mul_le_mul (flag_cost A P (small++large) r D _ (by omega) (hpos i) ha hf)
      (hg (c+s*(i+1)))
    rw [Nat.mul_one] at h
    exact h
  have he := mixed_period_exact small large r L b c s hb hc hs hp hq
  dsimp only at he ⊢
  rw [he] at h₂
  have ht : (M : ℤ)*mixedStage P small r b c s N - (N : ℤ)*mixedModel small large r L b c =
      ((M : ℤ)*mixedStage P small r b c s N - (N : ℤ)*mixedStage P small r b c s M) +
      (N : ℤ)*(mixedStage P small r b c s M - mixedModel small large r L b c) := by ring
  rw [ht]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul]
  exact Nat.add_le_add h₁ (by rw [Int.natAbs_natCast]; exact Nat.mul_le_mul_left N h₂)
end EqualRank070077

/- MixedCutoff -/
namespace EqualRank070077

private theorem short_division (r D b s N : ℕ) (hr : 2 ≤ r) (hb : b ≤ s*N) :
    ((b+s*N)/D^(r-1))*D ≤ 2*(s*N) := by
  have he : D ≤ D^(r-1) := Nat.le_pow (by omega)
  have h := Nat.le_trans (Nat.mul_le_mul_left ((b+s*N)/D^(r-1)) he)
    (Nat.div_mul_le_self (b+s*N) (D^(r-1)))
  omega

theorem mixed_cutoff_scale (r D Q b s N M : ℕ) (hr : 2 ≤ r) (hb : b ≤ s*N)
    (hM : N ≤ M) (hQ : D^2*Q ≤ s*N) :
    mixedTransferBudget D r Q b s N M * D ≤ 8*s*N*M := by
  have h₀ : D*(Q*(M+N))*D ≤ (s*N)*(2*M) := by
    rw [show D*(Q*(M+N))*D = D^2*Q*(M+N) by ring]
    exact Nat.mul_le_mul hQ (by omega)
  have h₁ := Nat.mul_le_mul_left M (short_division r D b s N hr hb)
  have h₂ := Nat.mul_le_mul_left N
    (short_division r D b s M hr (Nat.le_trans hb (Nat.mul_le_mul_left s hM)))
  unfold mixedTransferBudget mixedBudget
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc M _ D,Nat.mul_assoc N _ D]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂) h₂)
  exact Nat.le_of_eq (by ring)

theorem mixed_away_cutoff (small large : List ℕ) (p r D L b c N : ℕ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hD : 0 < D) (hb : b ≤ L) (hc : c ≤ L)
    (hn : (small++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (small++large) D)
    (hL : L ≤ p*N) (hM : N ≤ period (powers (small++large) r))
    (hQ : D^2 * period (powers small r) ≤ p*N) :
    let M := period (powers (small++large) r)
    ((M : ℤ)*mixedStage (AwayFree p r) small r b c p N -
      (N : ℤ)*mixedModel small large r L b c).natAbs * D ≤ 8*p*N*M := by
  have hp : (small++large).Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h =>
      (Nat.coprime_primes (ha.1 _ hx).1 (ha.1 _ hy).1).mpr h) hn
  have hq : ∀ q ∈ small++large, 0 < q ∧ Nat.Coprime p q := fun q h =>
    ⟨(ha.1 q h).1.pos,(Nat.coprime_primes hP (ha.1 q h).1).mpr (Ne.symm (ha.1 q h).2)⟩
  have hf : SieveLaw (fun q => Nat.Prime q ∧ q ≠ p) (AwayFree p r) r := by
    intro x hx
    exact ⟨fun h q hq => h.2 q hq.1 hq.2,fun h => ⟨hx,fun q hq he => h q ⟨hq,he⟩⟩⟩
  have he := mixed_to_model _ _ (awayMu p) small large r D L b c p N hr hD hP.pos hb hc
    hp hq ha hf (away_weights p) (fun x hx => away_moebius _ _ _ hP (by omega) hx)
  exact Nat.le_trans (Nat.mul_le_mul_right D he)
    (mixed_cutoff_scale _ _ _ _ _ _ _ hr (Nat.le_trans hb hL) hM hQ)
end EqualRank070077

/- NegativePhase -/
namespace EqualRank070077

theorem local_deficit (q i j : ℕ) (hq : 2 ≤ q) (hi : i < q) (hj : j < q) (hn : i ≠ j) :
    q * (q-2 + agree q i j) + 1 = (q-1)*(q-1) := by
  simp only [agree,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,if_neg (Ne.symm hn),Nat.add_zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [show 2+k-2=k by omega,show 2+k-1=1+k by omega]
  ring

theorem negative_joint (qs : List ℕ) (i j : ℕ) (hn : i ≠ j)
    (hs : ∀ q ∈ qs, 2 ≤ q ∧ i < q ∧ j < q) :
    period qs * jointWays qs i j ≤ singleWays qs * singleWays qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    obtain ⟨hq,hi,hj⟩ := hs q (by simp)
    have hh := local_deficit q i j hq hi hj hn
    have he : q * (q-2 + agree q i j) ≤ (q-1)*(q-1) := by omega
    simpa only [period,jointWays,singleWays,mul_mul_mul_comm q (period qs),
      mul_mul_mul_comm (q-1) (singleWays qs)] using
      Nat.mul_le_mul he (ih (fun t ht => hs t (by simp [ht])))

theorem joint_diag (qs : List ℕ) (i : ℕ) (hs : ∀ q ∈ qs, 2 ≤ q) :
    jointWays qs i i = singleWays qs := by
  rw [← phase_joint qs i i hs]
  simp only [survives_idem, phase_single qs i hs]

theorem joint_le_period (qs : List ℕ) (i j : ℕ) (hs : ∀ q ∈ qs, 2 ≤ q) :
    jointWays qs i j ≤ period qs := by
  induction qs with
  | nil => exact Nat.le_refl _
  | cons q qs ih =>
    have hq := hs q (by simp)
    have h : q-2 + agree q i j ≤ q := by unfold agree; split <;> omega
    exact Nat.mul_le_mul h (ih (fun t ht => hs t (by simp [ht])))

theorem joint_symm (qs : List ℕ) (i j : ℕ) :
    jointWays qs i j = jointWays qs j i := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have ha : agree q i j = agree q j i := by unfold agree; split <;> split <;> omega
    rw [jointWays,jointWays,ha,ih]

theorem period_join (ts qs : List ℕ) : period (ts++qs) = period ts * period qs := by
  induction ts with
  | nil => simp [period]
  | cons t ts ih => simp [period,ih,Nat.mul_assoc]

theorem joint_join (ts qs : List ℕ) (i j : ℕ) :
    jointWays (ts++qs) i j = jointWays ts i j * jointWays qs i j := by
  induction ts with
  | nil => simp [jointWays]
  | cons t ts ih => simp [jointWays,ih,Nat.mul_assoc]

private theorem split_phase (xs : List ℕ) (ys : List (List ℕ)) (f : List ℕ → ℕ) :
    total (xs.flatMap fun x => ys.map fun y => x::y) f =
      total xs (fun x => total ys (fun y => f (x::y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold total at *
    simp only [List.flatMap_cons,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.sum_cons,ih]
    rfl

theorem mixed_factor (ts qs : List ℕ) (i j : ℕ)
    (ht : ∀ t ∈ ts, 2 ≤ t) (hq : ∀ q ∈ qs, 2 ≤ q) :
    total (phases (ts++qs)) (fun rs =>
      survives (ts++qs) rs i * survives ts (rs.take ts.length) j) =
      jointWays ts i j * singleWays qs := by
  induction ts with
  | nil => simp only [List.nil_append,survives,jointWays,Nat.mul_one,Nat.one_mul,phase_single qs i hq]
  | cons t ts ih =>
    have hh := ht t (by simp)
    have hu := ih (fun u h => ht u (by simp [h]))
    rw [List.cons_append, phases,split_phase,jointWays]
    have he (a : ℕ) (bs : List ℕ) :
        survives (t::(ts++qs)) (a::bs) i * survives (t::ts) ((a::bs).take (t::ts).length) j =
          (keep t a i*keep t a j) *
            (survives (ts++qs) bs i * survives ts (bs.take ts.length) j) := by
      simp only [survives,List.length_cons,List.take_succ_cons]
      ring
    simp only [he,sum_scale,hu]
    unfold total
    rw [List.sum_map_mul_right]
    change total (List.range t) _ * _ = _
    rw [phase_local t i j hh,Nat.mul_assoc]
end EqualRank070077

/- ExtraLoss -/
namespace EqualRank070077

/-- Union bound on extra deletion mass, with no real division. -/
private theorem charge_extra (ps : List ℕ) (r A : ℕ) (hr : 2 ≤ r)
    (hp : ∀ p ∈ ps, 2 ≤ p) :
    let U := period (powers ps r)
    let V := singleWays (powers ps r)
    A*U ≤ A*V + total ps (fun p => A*U/(p*p)) := by
  induction ps generalizing A with
  | nil => simp [total,powers,period,singleWays]
  | cons p ps ih =>
    let U := period (powers ps r)
    let V := singleWays (powers ps r)
    have h := ih (A*p^r) (fun q h => hp q (by simp [h]))
    have h₁ : 0 < p := Nat.lt_of_lt_of_le (by decide) (hp p (by simp))
    have h₂ : p*p ≤ p^r := by rw [← pow_two]; exact Nat.pow_le_pow_right h₁ hr
    have h₃ : A*U ≤ A*(p^r*U)/(p*p) := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos h₁ h₁)).mpr
      exact (Nat.mul_le_mul_left _ h₂).trans (Nat.le_of_eq (by ring))
    have h₄ : A*V ≤ A*(p^r*U)/(p*p) :=
      (Nat.mul_le_mul_left A (single_le_period _)).trans h₃
    have h₅ : A*p^r*V = A*((p^r-1)*V) + A*V := by
      have he : p^r-1+1 = p^r := Nat.sub_add_cancel (Nat.pow_pos h₁)
      calc
        _ = A*((p^r-1+1)*V) := by rw [he,Nat.mul_assoc]
        _ = _ := by ring
    change A*(p^r*U) ≤ A*((p^r-1)*V) + (A*(p^r*U)/(p*p) + total ps (fun t => A*(p^r*U)/(t*t)))
    change A*p^r*U ≤ A*p^r*V + total ps (fun t => A*p^r*U/(t*t)) at h
    rw [Nat.mul_assoc A _ U,h₅] at h
    exact h.trans (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right (Nat.add_le_add_left h₄ _) _)

theorem extra_loss (ps : List ℕ) (r B : ℕ) (hr : 2 ≤ r) (hB : 0 < B)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, B < p) :
    let U := period (powers ps r)
    let V := singleWays (powers ps r)
    U-V ≤ U/B := by
  let U := period (powers ps r)
  let V := singleWays (powers ps r)
  have h := charge_extra ps r 1 hr (fun p h => by have := hp p h; omega)
  simp only [Nat.one_mul] at h
  have hs : ps ⊆ List.range' (B+1) ps.sum := by
    intro d hd
    have he := hp d hd
    have hu : d ≤ ps.sum := by
      have hh := (List.perm_cons_erase hd).sum_eq
      rw [hh,List.sum_cons]
      omega
    exact List.mem_range'.mpr ⟨d-(B+1),by omega,by omega⟩
  have ht := (total_subset _ _ (fun p => U/(p*p)) hn hs).trans (square_sum U B ps.sum hB)
  change U ≤ V + total ps (fun p => U/(p*p)) at h
  change U-V ≤ U/B
  omega

theorem diagonal_budget (ps : List ℕ) (r B L i j : ℕ) (hr : 2 ≤ r) (hB : 0 < B)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, B < p)
    (hL : L ≤ B^r) (hi : i < L) (hj : j < L) :
    let qs := powers ps r
    let U := period qs
    let V := singleWays qs
    U * jointWays qs i j ≤ V*V + (if i=j then U*(U/B) else 0) := by
  let qs := powers ps r
  let U := period qs
  let V := singleWays qs
  have hq : ∀ q ∈ qs, 2 ≤ q ∧ i < q ∧ j < q := by
    intro q h
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
    have ha := hp p hp'
    have h₁ : B^r ≤ p^r := Nat.pow_le_pow_left (by omega) _
    have h₂ : p ≤ p^r := Nat.le_pow (by omega)
    omega
  dsimp only
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,joint_diag _ _ (fun q h => (hq q h).1)]
    have hs : V ≤ U := single_le_period qs
    have he : U = V+(U-V) := by omega
    calc
      U*V = V*V + V*(U-V) := by rw [← Nat.mul_add,← he,Nat.mul_comm]
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul hs (extra_loss ps r B hr hB hn hp)) _
  · rw [if_neg h,Nat.add_zero]
    exact negative_joint qs i j h hq
end EqualRank070077

/- ResidualInputs -/
namespace EqualRank070077

theorem short_pair_error (ps : List ℕ) (r b c L s N : ℕ)
    (hb : b ≤ L) (hc : c ≤ L) (hs : 0 < s) (hp : ps.Pairwise Nat.Coprime)
    (hq : ∀ p ∈ ps, 2 ≤ p^r ∧ Nat.Coprime s p) :
    let ts := powers ps r
    let Q := period ts
    ((Q : ℤ)*pairStage (finiteFree ps r) b c s N -
      (N : ℤ)*jointWays ts (L-b) (L-c)).natAbs ≤ Q*Q := by
  let ts := powers ps r
  let Q := period ts
  let F := fun rs => survives ts rs (L-b)*survives ts rs (L-c)
  let W := jointWays ts (L-b) (L-c)
  have h₁ : ts.Pairwise Nat.Coprime := List.Pairwise.map _ (fun _ _ h => h.pow r r) hp
  have h₂ : ∀ q ∈ ts, 2 ≤ q ∧ Nat.Coprime s q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨(hq p hp).1,(hq p hp).2.pow_right r⟩
  have h₃ : ∀ q ∈ ts, 2 ≤ q := fun q h => (h₂ q h).1
  have h₄ : total (phases ts) F = W := phase_joint _ _ _ h₃
  have h₅ : Q*W ≤ Q*Q := Nat.mul_le_mul_left Q (joint_le_period _ _ _ h₃)
  have h := progress_discrepancy ts L s N F hs h₁
    (fun q h => ⟨Nat.lt_of_lt_of_le (by decide) (h₃ q h),(h₂ q h).2⟩)
  dsimp only at h
  rw [h₄] at h
  have he : pairStage (finiteFree ps r) b c s N = (progressSum ts L s N F : ℤ) := by
    change zs (List.range N) (fun i => flag (finiteFree ps r) (b+s*(i+1)) *
      flag (finiteFree ps r) (c+s*(i+1))) = _
    simp only [fun i => reversed_flag ps r b (s*(i+1)) L hb,
      fun i => reversed_flag ps r c (s*(i+1)) L hc,← Int.natCast_mul,zsNat]
    rfl
  change ((Q : ℤ)*pairStage (finiteFree ps r) b c s N - (N : ℤ)*W).natAbs ≤ Q*Q
  rw [he,← Int.natCast_mul,← Int.natCast_mul]
  change Q*progressSum ts L s N F ≤ N*W + Q*W ∧ N*W ≤ Q*progressSum ts L s N F + Q*W at h
  omega

theorem lift_short (Q U N D p W : ℕ) (X : ℤ)
    (h : ((Q : ℤ)*X - (N : ℤ)*W).natAbs ≤ Q*Q)
    (hQ : D^2*Q ≤ p*N) :
    ((↑(Q*U) : ℤ)*X - (N : ℤ)*(↑(W*U) : ℤ)).natAbs * D ≤ p*N*(Q*U) := by
  have he : (↑(Q*U) : ℤ)*X - (N : ℤ)*(↑(W*U) : ℤ) = (U : ℤ)*(Q*X-N*W) := by
    simp only [Int.natCast_mul]; ring
  have ht := Nat.le_trans (Nat.mul_le_mul_right Q (show D ≤ D^2 from Nat.le_pow (by decide))) hQ
  rw [he,Int.natAbs_mul,Int.natAbs_natCast]
  apply Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul_left U h))
  rw [show U*(Q*Q)*D = D*Q*(Q*U) by ring]
  exact Nat.mul_le_mul_right _ ht

theorem full_away_cutoff (ps : List ℕ) (p r D L b c N : ℕ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hD : 0 < D) (hb : b ≤ L) (hc : c ≤ L)
    (hn : ps.Nodup) (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) ps D)
    (hL : L ≤ p*N) (hM : N ≤ period (powers ps r)) (hT : D^3 ≤ p*N) :
    let M := period (powers ps r)
    ((M : ℤ)*pairStage (AwayFree p r) b c p N -
      (N : ℤ)*modelPair ps r L b c).natAbs * D ≤ 46*p*N*M := by
  have hp : ps.Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h =>
      (Nat.coprime_primes (ha.1 _ hx).1 (ha.1 _ hy).1).mpr h) hn
  have hq : ∀ q ∈ ps, 0 < q ∧ Nat.Coprime p q := fun q h =>
    ⟨(ha.1 q h).1.pos,(Nat.coprime_primes hP (ha.1 q h).1).mpr (Ne.symm (ha.1 q h).2)⟩
  have hf : SieveLaw (fun q => Nat.Prime q ∧ q ≠ p) (AwayFree p r) r :=
    fun x hx => ⟨fun h q hq => h.2 q hq.1 hq.2,fun h => ⟨hx,fun q hq he => h q ⟨hq,he⟩⟩⟩
  have he := natural_to_model _ _ (awayMu p) ps r D L b c p N hr hD hP.pos hb hc
    hp hq ha hf (away_weights p) (fun x hx => away_moebius _ _ _ hP (by omega) hx)
  exact Nat.le_trans (Nat.mul_le_mul_right D (he.trans (budget_mono _ _ _ _ _ _ _ _ hb hc)))
    (budget_scale D r L p N _ hr hD hM hL hT)
end EqualRank070077

/- ResidualSite -/
namespace EqualRank070077

theorem powers_join (small large : List ℕ) (r : ℕ) :
    powers (small++large) r = powers small r ++ powers large r := List.map_append

/-- Two actual sites in the same window, with the correction from the common
short sieve. Off the diagonal only the transfer errors remain. -/
theorem residual_site (small large : List ℕ) (p r B D L b c N : ℕ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hB : 0 < B) (hD : 0 < D)
    (hb : 1 ≤ b) (hb' : b ≤ L) (hc : 1 ≤ c) (hc' : c ≤ L)
    (hn : (small++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (small++large) D)
    (hx : ∀ q ∈ large, B < q) (hl : L ≤ B^r) (hL : L ≤ p*N)
    (hM : N ≤ period (powers (small++large) r)) (hT : D^3 ≤ p*N)
    (hQ : D^2*period (powers small r) ≤ p*N) :
    let U := period (powers large r)
    let V := singleWays (powers large r)
    let P := AwayFree p r
    (D : ℤ)*bilinear U V (pairStage P b c p N)
      (mixedStage P small r b c p N) (mixedStage P small r c b p N)
      (pairStage (finiteFree small r) b c p N) ≤
      ↑(D*N*(if b=c then U*(U/B) else 0) + 63*p*N*U^2 : ℕ) := by
  let ts := powers small r
  let qs := powers large r
  let Q := period ts
  let U := period qs
  let V := singleWays qs
  let J := jointWays ts (L-b) (L-c)
  let K := jointWays qs (L-b) (L-c)
  have hp : (small++large).Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h =>
      (Nat.coprime_primes (ha.1 _ hx).1 (ha.1 _ hy).1).mpr h) hn
  have ht : ∀ q ∈ small, 2 ≤ q^r ∧ Nat.Coprime p q := by
    intro q h
    obtain ⟨h₁,h₂⟩ := ha.1 q (by simp [h])
    exact ⟨h₁.two_le.trans (Nat.le_pow (by omega)),(Nat.coprime_primes hP h₁).mpr (Ne.symm h₂)⟩
  have hf : ∀ q ∈ ts++qs, 2 ≤ q := by
    intro q h
    rw [show ts++qs = powers (small++large) r from (powers_join _ _ _).symm] at h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact (ha.1 u hu).1.two_le.trans (Nat.le_pow (by omega))
  have hs : ∀ t ∈ ts, 2 ≤ t := fun t h => hf t (by simp [h])
  have hg : ∀ q ∈ qs, 2 ≤ q := fun q h => hf q (by simp [h])
  have hm : 0 < Q*U := by
    unfold Q U
    rw [← period_join]
    exact period_positive _ (fun q h => Nat.lt_of_lt_of_le (by decide) (hf q h))
  have hd := diagonal_budget large r B L (L-b) (L-c) hr hB
    (List.pairwise_append.mp hn).2.1 hx hl (by omega) (by omega)
  simp only [show L-b=L-c ↔ b=c by omega] at hd
  have he := model_residual Q U V J K _ (joint_le_period _ _ _ hs) hd
  have h₁ := full_away_cutoff (small++large) p r D L b c N hP hr hD hb' hc' hn ha hL hM hT
  have h₂ := mixed_away_cutoff small large p r D L b c N hP hr hD hb' hc' hn ha hL hM hQ
  have h₃ := mixed_away_cutoff small large p r D L c b N hP hr hD hc' hb' hn ha hL hM hQ
  have h₄ := lift_short Q U N D p J _
    (short_pair_error small r b c L p N hb' hc' hP.pos (List.pairwise_append.mp hp).1 ht) hQ
  have hF : modelPair (small++large) r L b c = J*K := by
    unfold modelPair
    simp only [powers_join]
    exact (phase_joint (ts++qs) _ _ hf).trans (joint_join ts qs _ _)
  have hG (a d : ℕ) :
      mixedModel small large r L a d = jointWays ts (L-a) (L-d)*V := by
    unfold mixedModel
    simp only [powers_join]
    exact mixed_factor ts qs _ _ hs hg
  have hU : period (powers (small++large) r) = Q*U := by
    rw [powers_join,period_join]
  simp only [hU,hF,hG,joint_symm ts (L-c) (L-b)] at h₁ h₂ h₃
  exact residual_comparison (Q*U) U V D N p (J*K) (J*V) (J*U) _ _ _ _ _
    (single_le_period qs) hm he h₁ h₂ h₃ h₄
end EqualRank070077

/- ResidualWindow -/
namespace EqualRank070077

theorem zs_sub {α : Type} (xs : List α) (f g : α → ℤ) :
    zs xs (fun x => f x - g x) = zs xs f - zs xs g := by
  induction xs with
  | nil => simp [zs]
  | cons x xs ih =>
    unfold zs at *
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih]
    ring

theorem zs_mono {α : Type} (xs : List α) (f g : α → ℤ) (h : ∀ x ∈ xs, f x ≤ g x) :
    zs xs f ≤ zs xs g := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    exact add_le_add (h x (by simp)) (ih (fun t ht => h t (by simp [ht])))

/-- Discard nonpositive off-diagonal terms before summing. -/
theorem summed_diagonal (N L D A C : ℕ) (f : ℕ → ℕ → ℤ)
    (h : ∀ i < L, ∀ j < L, (D : ℤ)*zs (List.range N) (fun n => f i n * f j n) ≤
      ↑(D*N*(if i=j then A else 0) + C : ℕ)) :
    (D : ℤ)*zs (List.range N) (fun n => (zs (List.range L) (fun i => f i n))^2) ≤
      ↑(L*(D*N*A + L*C) : ℕ) := by
  let xs := List.range N
  let is := List.range L
  have he (i : ℕ) (hi : i ∈ is) :
      zs is (fun j => (↑(D*N*(if i=j then A else 0) + C : ℕ) : ℤ)) = ↑(D*N*A + L*C : ℕ) := by
    have hd : total is (fun j => if i=j then A else 0) = A := by
      unfold total
      rw [← List.sum_toFinset _ (show is.Nodup from List.nodup_range),Finset.sum_ite_eq,
        if_pos (List.mem_toFinset.mpr hi)]
    rw [zsNat,sum_plus,sum_scale,hd,sum_constant,List.length_range]
  have hb : zs is (fun i => zs is (fun j => (D : ℤ)*zs xs (fun n => f i n * f j n))) ≤
      zs is (fun _ => (↑(D*N*A + L*C : ℕ) : ℤ)) := by
    apply zs_mono
    intro i hi
    rw [← he i hi]
    exact zs_mono _ _ _ (fun j hj => h i (List.mem_range.mp hi) j (List.mem_range.mp hj))
  have hs (i : ℕ) : zs is (fun j => zs xs (fun n => f i n * f j n)) =
      zs xs (fun n => f i n * zs is (fun j => f j n)) := by
    rw [zs_swap]
    simp only [zs_mul]
  simp only [zs_mul,hs,zs_one] at hb
  rw [zs_swap is xs] at hb
  simp only [zs_mul_right,is,xs,List.length_range] at hb
  rw [Int.natCast_mul]
  simp only [pow_two]
  exact hb

noncomputable def residueSite (P G : ℕ → Prop) (U V p i n : ℕ) :=
  (U : ℤ)*flag P (i+1+p*(n+1)) - V*flag G (i+1+p*(n+1))

theorem residue_pair (P : ℕ → Prop) (small : List ℕ) (r U V p i j N : ℕ) :
    let G := finiteFree small r
    let f := residueSite P G U V p
    zs (List.range N) (fun n => f i n * f j n) =
      bilinear U V (pairStage P (i+1) (j+1) p N)
        (mixedStage P small r (i+1) (j+1) p N) (mixedStage P small r (j+1) (i+1) p N)
        (pairStage G (i+1) (j+1) p N) := by
  let a := fun i n => flag P (i+1+p*(n+1))
  let b := fun i n => flag (finiteFree small r) (i+1+p*(n+1))
  let f := residueSite P (finiteFree small r) U V p
  have he (n : ℕ) : f i n * f j n =
      bilinear U V (a i n*a j n) (a i n*b j n) (a j n*b i n) (b i n*b j n) := by
    unfold f residueSite bilinear a b
    ring
  change zs (List.range N) (fun n => f i n*f j n) = _
  simp only [he,bilinear,zs_add,zs_sub,zs_mul]
  rfl

theorem residue_sum (P G : ℕ → Prop) (U V p n L : ℕ) :
    zs (List.range L) (fun i => residueSite P G U V p i n) =
      (U : ℤ)*win P (p*(n+1)) L - V*win G (p*(n+1)) L := by
  unfold residueSite
  rw [zs_sub,zs_mul,zs_mul]
  simp only [zs,win,Nat.add_comm (p*(n+1))]

noncomputable def residualEnergy (P G : ℕ → Prop) (p N L U V : ℕ) :=
  total (List.range N) (fun n =>
    centered U ((V : ℤ)*win G (p*(n+1)) L) (win P (p*(n+1)) L)^2)

theorem residual_window (small large : List ℕ) (p r B D L N : ℕ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hB : 0 < B) (hD : 0 < D)
    (hn : (small++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (small++large) D)
    (hx : ∀ q ∈ large, B < q) (hl : L ≤ B^r) (hL : L ≤ p*N)
    (hM : N ≤ period (powers (small++large) r)) (hT : D^3 ≤ p*N)
    (hQ : D^2*period (powers small r) ≤ p*N) :
    let U := period (powers large r)
    let V := singleWays (powers large r)
    D * residualEnergy (AwayFree p r) (finiteFree small r) p N L U V ≤
      L*(D*N*(U*(U/B)) + L*(63*p*N*U^2)) := by
  let U := period (powers large r)
  let V := singleWays (powers large r)
  let f := residueSite (AwayFree p r) (finiteFree small r) U V p
  have h (i : ℕ) (hi : i < L) (j : ℕ) (hj : j < L) :
      (D : ℤ)*zs (List.range N) (fun n => f i n * f j n) ≤
        ↑(D*N*(if i=j then U*(U/B) else 0) + 63*p*N*U^2 : ℕ) := by
    have he := residual_site small large p r B D L (i+1) (j+1) N
      hP hr hB hD (by omega) hi (by omega) hj hn ha hx hl hL hM hT hQ
    unfold f
    rw [residue_pair]
    simpa only [Nat.add_right_cancel_iff] using he
  have hu := summed_diagonal N L D (U*(U/B)) (63*p*N*U^2) f h
  simp only [f,residue_sum] at hu
  dsimp only
  apply Int.ofNat_le.mp
  unfold residualEnergy centered
  rw [Int.natCast_mul,← zsNat]
  simp only [Int.natCast_pow,Int.natAbs_pow_two]
  exact hu
end EqualRank070077

/- ResidualBall -/
namespace EqualRank070077

def inBall (A : ℕ) (C : ℤ) (R : ℕ) (x : ℤ) : ℕ := if centered A C x ≤ R then 1 else 0

theorem residual_event (p r a L U V R T : ℕ) (C Z : ℤ) (hr : 2 ≤ r) (hl : L < p^2) :
    (U*T)^2 * inBall 1 C R (win (PowerFree r) a L) ≤
      (U*T)^2 * inBall V (U*C) (U*(R+1+T)) Z +
        centered U ((V : ℤ)*Z) (win (AwayFree p r) a L)^2 := by
  unfold inBall
  split
  next h =>
    rw [Nat.mul_one]
    split
    · rw [Nat.mul_one]; exact Nat.le_add_right _ _
    next hbad =>
      rw [Nat.mul_zero,Nat.zero_add]
      apply Nat.pow_le_pow_left
      apply Nat.le_of_not_gt
      intro hh
      have hs := restore_small_ball p r a L 1 R C hr hl h
      apply hbad
      let Y := win (AwayFree p r) a L
      have hi : (V : ℤ)*Z - U*C = (U : ℤ)*(1*Y-C) - (U*Y-V*Z) := by ring
      unfold centered
      rw [hi]
      apply Nat.le_trans (Int.natAbs_sub_le _ _)
      rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_add U (R+1) T]
      exact Nat.add_le_add (Nat.mul_le_mul_left U hs) (Nat.le_of_lt hh)
  · rw [Nat.mul_zero]; exact Nat.zero_le _

theorem short_distribution (ps : List ℕ) (r L p N : ℕ) (F : ℤ → ℕ)
    (hs : 0 < p) (hp : ps.Pairwise Nat.Coprime)
    (hq : ∀ q ∈ ps, 0 < q ∧ Nat.Coprime p q) :
    let ts := powers ps r
    let Q := period ts
    Q * total (List.range N) (fun n => F (win (finiteFree ps r) (p*(n+1)) L)) ≤
      (N+Q)*total (phases ts) (fun rs => F (survivors L ts rs)) := by
  let ts := powers ps r
  let G := fun rs => F (survivors L ts rs)
  have h₁ : ts.Pairwise Nat.Coprime := List.Pairwise.map _ (fun _ _ h => h.pow r r) hp
  have h₂ : ∀ q ∈ ts, 0 < q ∧ Nat.Coprime p q := by
    intro q h
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.pow_pos (hq q hq').1,(hq q hq').2.pow_right r⟩
  have he (n : ℕ) : win (finiteFree ps r) (p*(n+1)) L =
      (survivors L ts (phaseCode ts L p n) : ℤ) := by
    rw [← reversed_total]
    unfold win zs
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    rw [Nat.add_comm,reversed_flag _ _ _ _ L (List.mem_range.mp hi)]
    rfl
  have hd := (progress_discrepancy ts L p N G hs h₁ h₂).1
  simp only [he]
  rw [Nat.add_mul]
  exact hd

noncomputable def ballCount (p r L N R : ℕ) (C : ℤ) :=
  total (List.range N) (fun n => inBall 1 C R (win (PowerFree r) (p*(n+1)) L))

def modelCount (ts : List ℕ) (L V R : ℕ) (C : ℤ) :=
  total (phases ts) (fun rs => inBall V C R (survivors L ts rs))

/-- A small ball for the original count is controlled by a finite event
for the short sieve and a completely explicit mean-square error. -/
theorem residual_ball (small large : List ℕ) (p r B D L N R T : ℕ) (C : ℤ)
    (hP : Nat.Prime p) (hr : 2 ≤ r) (hB : 0 < B) (hD : 0 < D)
    (hn : (small++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (small++large) D)
    (hx : ∀ q ∈ large, B < q) (hl : L ≤ B^r) (hL : L ≤ p*N)
    (hM : N ≤ period (powers (small++large) r)) (hT : D^3 ≤ p*N)
    (hQ : D^2*period (powers small r) ≤ p*N) (hW : L < p^2) :
    let ts := powers small r
    let Q := period ts
    let U := period (powers large r)
    let V := singleWays (powers large r)
    Q*D*(U*T)^2*ballCount p r L N R C ≤
      (N+Q)*D*(U*T)^2*modelCount ts L V (U*(R+1+T)) (U*C) +
        Q*(L*(D*N*(U*(U/B)) + L*(63*p*N*U^2))) := by
  let ts := powers small r
  let Q := period ts
  let U := period (powers large r)
  let V := singleWays (powers large r)
  let G := finiteFree small r
  let F := inBall V (U*C) (U*(R+1+T))
  let W := total (List.range N) (fun n => F (win G (p*(n+1)) L))
  let H := modelCount ts L V (U*(R+1+T)) (U*C)
  let E := residualEnergy (AwayFree p r) G p N L U V
  have hs : (U*T)^2 * ballCount p r L N R C ≤ (U*T)^2 * W + E := by
    have h := sum_mono (List.range N) _ _ (fun n _ =>
      residual_event p r (p*(n+1)) L U V R T C (win G (p*(n+1)) L) hr hW)
    rw [sum_scale,sum_plus,sum_scale] at h
    exact h
  have hp : (small++large).Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h =>
      (Nat.coprime_primes (ha.1 _ hx).1 (ha.1 _ hy).1).mpr h) hn
  have hq : ∀ q ∈ small, 0 < q ∧ Nat.Coprime p q := by
    intro q h
    obtain ⟨h₁,h₂⟩ := ha.1 q (by simp [h])
    exact ⟨h₁.pos,(Nat.coprime_primes hP h₁).mpr (Ne.symm h₂)⟩
  have hd : Q*W ≤ (N+Q)*H := short_distribution small r L p N F hP.pos
    (List.pairwise_append.mp hp).1 hq
  have hu : D*E ≤ L*(D*N*(U*(U/B)) + L*(63*p*N*U^2)) :=
    residual_window small large p r B D L N hP hr hB hD hn ha hx hl hL hM hT hQ
  calc
    Q*D*(U*T)^2*ballCount p r L N R C =
        Q*D*((U*T)^2 * ballCount p r L N R C) := by ring
    _ ≤ Q*D*((U*T)^2 * W + E) := Nat.mul_le_mul_left _ hs
    _ = D*(U*T)^2*(Q*W) + Q*(D*E) := by ring
    _ ≤ _ := Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left (D*(U*T)^2) hd)
      (Nat.mul_le_mul_left Q hu)) (Nat.le_of_eq (by
        change _ = (N+Q)*D*(U*T)^2*H + Q*(L*(D*N*(U*(U/B)) + L*(63*p*N*U^2)))
        ring))
end EqualRank070077

/- FairAtom -/
namespace EqualRank070077

theorem central_next (n : ℕ) :
    (2*(n+1)).choose (n+1) = 2 * (2*n+1).choose n := by
  rw [show 2*(n+1)=2*n+1+1 by omega,Nat.choose_succ_succ',Nat.choose_symm_half]
  omega

private theorem even_bound (n : ℕ) :
    (2*n+1) * ((2*n).choose n)^2 ≤ (2^(2*n))^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.add_one_mul_choose_eq (2*n) n
    rw [Nat.choose_symm_half] at h
    have h₁ : (2*(n+1)).choose (n+1)*(n+1) = 2*((2*n+1)*(2*n).choose n) := by
      rw [central_next,Nat.mul_assoc,← h]
    have h₂ : (2*(n+1)+1)*(2*n+1) ≤ 4*(n+1)^2 := by
      rw [show 4*(n+1)^2 = (2*(n+1)+1)*(2*n+1)+1 by ring]
      exact Nat.le_succ _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (n+1)^2 from Nat.pow_pos (Nat.succ_pos n))
    calc
      _ = (2*(n+1)+1)*((2*(n+1)).choose (n+1)*(n+1))^2 := by ring
      _ = 4*((2*(n+1)+1)*(2*n+1))*((2*n+1)*((2*n).choose n)^2) := by rw [h₁]; ring
      _ ≤ 4*(4*(n+1)^2)*(2^(2*n))^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) ih
      _ = _ := by rw [show 2*(n+1) = 2*n+2 by omega,pow_add]; ring

theorem fair_bound (t k : ℕ) : (t+1)*(t.choose k)^2 ≤ (2^t)^2 := by
  apply Nat.le_trans (Nat.mul_le_mul_left (t+1) (Nat.pow_le_pow_left (Nat.choose_le_middle k t) 2))
  let n := t/2
  change (t+1)*(t.choose n)^2 ≤ _
  have he : t=2*n ∨ t=2*n+1 := by unfold n; omega
  rcases he with h|h
  · rw [h]
    exact even_bound n
  · have ht := even_bound (n+1)
    rw [central_next, show 2*(n+1)=2*n+1+1 by omega,pow_succ] at ht
    rw [h]
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 4)
    calc
      _ = (2*n+1+1)*(2*(2*n+1).choose n)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ _ := ht
      _ = _ := by ring

def fairMass (t : ℕ) (k : ℤ) := if k < 0 then 0 else t.choose k.toNat

theorem fair_step (t : ℕ) (k : ℤ) :
    fairMass (t+1) k = fairMass t (k-1) + fairMass t k := by
  unfold fairMass
  by_cases h : k < 0
  · simp [h, show k-1<0 by omega]
  by_cases hz : k=0
  · simp [hz]
  rw [if_neg h,if_neg h,if_neg (by omega : ¬ k-1 < 0)]
  rw [Nat.choose_succ_left t _ (by omega),show k.toNat-1 = (k-1).toNat by omega]
end EqualRank070077

/- CoinMixture -/
namespace EqualRank070077

private theorem cross_nonneg (x y : ℕ) : 2*x*y ≤ x^2+y^2 := by
  have h (a b : ℕ) (hab : a ≤ b) : 2*a*b ≤ a^2+b^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [show a^2+(a+k)^2 = 2*a*(a+k)+k^2 by ring]
    exact Nat.le_add_right _ _
  rcases Nat.le_total x y with he|he
  · exact h x y he
  · rw [show 2*x*y=2*y*x by ring,Nat.add_comm]
    exact h y x he

theorem convex_square (a b c x y z : ℕ) :
    (a*x+b*y+c*z)^2 ≤ (a+b+c)*(a*x^2+b*y^2+c*z^2) := by
  let d := a^2*x^2 + b^2*y^2 + c^2*z^2
  calc
    _ = d + (a*b*(2*x*y)+a*c*(2*x*z)+b*c*(2*y*z)) := by unfold d; ring
    _ ≤ d + (a*b*(x^2+y^2)+a*c*(x^2+z^2)+b*c*(y^2+z^2)) :=
      Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (cross_nonneg x y)) (Nat.mul_le_mul_left _ (cross_nonneg x z)))
        (Nat.mul_le_mul_left _ (cross_nonneg y z))) _
    _ = _ := by unfold d; ring

/-- Clear denominators in the convex decomposition: one quarter of
the new distribution is smoothed by one extra fair coin. -/
theorem coin_combine (a b d W X Y : ℕ) (ha : a+b ≤ 8*a) (hb : a+b ≤ 8*b) (hd : 8 ≤ d)
    (hx : d*X^2 ≤ 8*W^2) (hy : d*Y^2 ≤ 8*W^2)
    (hz : (d+8)*(X+Y)^2 ≤ 8*(2*W)^2) :
    (d+1)*(a*X+b*Y)^2 ≤ 8*((a+b)*W)^2 := by
  let n := a+b
  let u := 8*a-n
  let v := 8*b-n
  have hu : n+u=8*a := Nat.add_sub_of_le ha
  have hv : n+v=8*b := Nat.add_sub_of_le hb
  have huv : u+v=6*n := by unfold n at *; omega
  have hc := convex_square (2*n) u v (X+Y) (2*X) (2*Y)
  have he : 2*n*(X+Y) + u*(2*X) + v*(2*Y) = 16*(a*X+b*Y) := by
    calc
      _ = 2*((n+u)*X+(n+v)*Y) := by ring
      _ = _ := by rw [hu,hv]; ring
  rw [he,show 2*n+u+v=8*n by omega] at hc
  have h₁ : d*(d+8)*(X+Y)^2 ≤ 32*W^2*d := by
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left d hz).trans (Nat.le_of_eq (by ring))
  have h₂ (Z : ℕ) (h : d*Z^2 ≤ 8*W^2) :
      d*(d+8)*(2*Z)^2 ≤ 32*W^2*(d+8) := by
    rw [show d*(d+8)*(2*Z)^2 = 4*(d+8)*(d*Z^2) by ring]
    exact (Nat.mul_le_mul_left _ h).trans (Nat.le_of_eq (by ring))
  have h₃ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (2*n) h₁)
    (Nat.mul_le_mul_left u (h₂ X hx))) (Nat.mul_le_mul_left v (h₂ Y hy))
  have hi : d*(d+8)*(a*X+b*Y)^2 ≤ 8*(n*W)^2*(d+6) := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 256)
    calc
      _ = d*(d+8)*(16*(a*X+b*Y))^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
      _ = 8*n*(2*n*(d*(d+8)*(X+Y)^2)+u*(d*(d+8)*(2*X)^2)+v*(d*(d+8)*(2*Y)^2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
      _ = 8*n*(2*n*(32*W^2*d)+(u+v)*(32*W^2*(d+8))) := by ring
      _ = _ := by rw [huv]; ring
  have h₄ : (d+1)*(d+6) ≤ d*(d+8) := by
    rw [show (d+1)*(d+6)=d*d+7*d+6 by ring, show d*(d+8)=d*d+8*d by ring]
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < d*(d+8) by exact Nat.mul_pos (by omega) (by omega))
  calc
    _ = (d+1)*(d*(d+8)*(a*X+b*Y)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hi
    _ = (d+1)*(d+6)*(8*(n*W)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₄
end EqualRank070077

/- HitHistogram -/
namespace EqualRank070077

def hitHistogram (M : ℕ) : List ℕ → ℕ → ℤ → ℕ
  | [], t, k => fairMass t k
  | q::qs, t, k => M * hitHistogram M qs t (k-1) + (q-M)*hitHistogram M qs t k

theorem hit_fair (M : ℕ) (qs : List ℕ) (t : ℕ) (k : ℤ) :
    hitHistogram M qs (t+1) k =
      hitHistogram M qs t (k-1) + hitHistogram M qs t k := by
  induction qs generalizing k with
  | nil => exact fair_step t k
  | cons q qs ih => simp only [hitHistogram,ih]; ring

def BalancedHits (M : ℕ) (qs : List ℕ) :=
  ∀ q ∈ qs, q ≤ 8*M ∧ 8*M ≤ 7*q

theorem atom_bound (M : ℕ) (qs : List ℕ) (t : ℕ) (k : ℤ)
    (hb : BalancedHits M qs) :
    (8*(t+1)+qs.length)*(hitHistogram M qs t k)^2 ≤ 8*(period qs * 2^t)^2 := by
  induction qs generalizing t k with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,hitHistogram,period,Nat.one_mul,fairMass]
    split
    · simp
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (fair_bound t k.toNat)
  | cons q qs ih =>
    obtain ⟨h₁,h₂⟩ := hb q (by simp)
    have ht : BalancedHits M qs := fun u hu => hb u (by simp [hu])
    have h := ih (t+1) k ht
    rw [show 8*(t+1+1)+qs.length = 8*(t+1)+qs.length+8 by omega,
      hit_fair,pow_succ 2 t,show period qs*(2^t*2)=2*(period qs*2^t) by ring] at h
    have he := coin_combine M (q-M) _ _ _ _ (by omega) (by omega) (by omega)
      (ih t (k-1) ht) (ih t k ht) h
    rw [show M+(q-M)=q by omega] at he
    rw [hitHistogram,period,List.length_cons,← Nat.add_assoc,Nat.mul_assoc q]
    exact he

theorem hit_atom (M : ℕ) (qs : List ℕ) (k : ℤ) (hb : BalancedHits M qs) :
    (8+qs.length)*(hitHistogram M qs 0 k)^2 ≤ 8*(period qs)^2 := by
  simpa only [pow_zero,Nat.mul_one] using atom_bound M qs 0 k hb
end EqualRank070077

/- HitLaw -/
namespace EqualRank070077

def markSite (ys : List ℕ) (r : ℕ) := if r ∈ ys then 1 else 0

def hitCount (ys rs : List ℕ) := total rs (markSite ys)

def atom (k : ℤ) (a : ℕ) : ℕ := if (a : ℤ)=k then 1 else 0

theorem phase_sum_cons (q : ℕ) (qs : List ℕ) (f : List ℕ → ℕ) :
    total (phases (q::qs)) f =
      total (List.range q) (fun r => total (phases qs) (fun rs => f (r::rs))) := by
  rw [phases]
  generalize List.range q = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    unfold total at *
    simp only [List.flatMap_cons,List.map_append,List.map_map,List.sum_append,
      List.map_cons,List.sum_cons,ih]
    rfl

theorem mark_total (ys : List ℕ) (q : ℕ) (hn : ys.Nodup) (hy : ∀ y ∈ ys, y < q) :
    total (List.range q) (markSite ys) = ys.length := by
  have he (r : ℕ) : markSite ys r = total ys (fun y => if y=r then 1 else 0) := by
    unfold markSite total
    rw [← List.sum_toFinset _ hn,Finset.sum_ite_eq']
    simp only [List.mem_toFinset]
  have hh (y : ℕ) (h : y ∈ ys) :
      total (List.range q) (fun r => if y=r then 1 else 0) = 1 := by
    unfold total
    rw [← List.sum_toFinset _ List.nodup_range,Finset.sum_ite_eq,
      if_pos (List.mem_toFinset.mpr (List.mem_range.mpr (hy y h)))]
  rw [show markSite ys = _ from funext he,sum_swap]
  have h : total ys (fun y => total (List.range q) (fun r => if y=r then 1 else 0)) =
      total ys (fun _ => 1) := congrArg List.sum (List.map_congr_left hh)
  rw [h,sum_constant,Nat.mul_one]

theorem mark_branch (ys : List ℕ) (q x y : ℕ) (hn : ys.Nodup) (hy : ∀ t ∈ ys, t < q) :
    total (List.range q) (fun r => if r ∈ ys then x else y) = ys.length*x + (q-ys.length)*y := by
  have h := mark_total ys q hn hy
  have hu : ys.length ≤ q := by
    have hs : total (List.range q) (markSite ys) ≤ total (List.range q) (fun _ => 1) :=
      sum_mono _ _ _ (fun r _ => by unfold markSite; split <;> decide)
    rw [h,sum_constant,List.length_range,Nat.mul_one] at hs
    exact hs
  have he (r : ℕ) : (if r ∈ ys then x else y) + y*markSite ys r = x*markSite ys r+y := by
    unfold markSite
    split <;> simp
  have hg := congrArg (total (List.range q)) (funext he)
  rw [sum_plus,sum_plus,sum_scale,sum_scale,h,sum_constant,List.length_range] at hg
  apply Nat.add_right_cancel (m:=y*ys.length)
  rw [hg, Nat.add_assoc, Nat.mul_comm y,← Nat.add_mul,Nat.sub_add_cancel hu,Nat.mul_comm x]

theorem phase_hit_law (ys qs : List ℕ) (k : ℤ)
    (hn : ys.Nodup) (hy : ∀ q ∈ qs, ∀ y ∈ ys, y < q) :
    total (phases qs) (fun rs => atom k (hitCount ys rs)) =
      hitHistogram ys.length qs 0 k := by
  induction qs generalizing k with
  | nil =>
    change atom k 0 + 0 = fairMass 0 k
    unfold atom fairMass
    by_cases hz : k=0
    · simp [hz]
    by_cases h : k<0
    · simp [h,Ne.symm hz]
    simp [h,Ne.symm hz,Nat.choose_eq_zero_of_lt (show 0 < k.toNat by omega)]
  | cons q qs ih =>
    have ht : ∀ t ∈ qs, ∀ y ∈ ys, y < t := fun t h => hy t (by simp [h])
    have he (r : ℕ) :
        total (phases qs) (fun rs => atom k (hitCount ys (r::rs))) =
          if r ∈ ys then hitHistogram ys.length qs 0 (k-1) else hitHistogram ys.length qs 0 k := by
      have hc (rs : List ℕ) : hitCount ys (r::rs) = markSite ys r + hitCount ys rs := rfl
      by_cases h : r ∈ ys
      · have hd (a : ℕ) : atom k (1+a) = atom (k-1) a := by
          unfold atom
          split <;> split <;> omega
        simp only [hc,markSite,if_pos h,hd,ih (k-1) ht]
      · simp only [hc,markSite,if_neg h,Nat.zero_add,ih k ht]
    rw [phase_sum_cons,hitHistogram]
    simp only [he]
    exact mark_branch ys q _ _ hn (hy q (by simp))

theorem phase_hit_atom (ys qs : List ℕ) (k : ℤ)
    (hn : ys.Nodup) (hy : ∀ q ∈ qs, ∀ y ∈ ys, y < q)
    (hb : BalancedHits ys.length qs) :
    (8+qs.length)*(total (phases qs) (fun rs => atom k (hitCount ys rs)))^2 ≤
      8*(period qs)^2 := by
  rw [phase_hit_law ys qs k hn hy]
  exact hit_atom _ _ _ hb
end EqualRank070077

/- RepeatedHits -/
namespace EqualRank070077

def repeats : List ℕ → ℕ
  | [] => 0
  | r::rs => markSite rs r + repeats rs

def leftCount (ys rs : List ℕ) := total ys (fun y => if y ∈ rs then 0 else 1)

theorem left_step (ys rs : List ℕ) (r : ℕ) (hn : ys.Nodup) :
    leftCount ys rs = leftCount ys (r::rs) + (if r ∈ rs then 0 else markSite ys r) := by
  by_cases h : r ∈ rs
  · simp [leftCount,h,List.mem_cons,show ∀ y, y=r ∨ y ∈ rs ↔ y ∈ rs from
      fun y => ⟨fun z => z.elim (fun e => e.symm ▸ h) id,Or.inr⟩]
  have he (y : ℕ) : (if y ∈ rs then 0 else 1) =
      (if y ∈ r::rs then 0 else 1) + (if y=r then 1 else 0) := by
    by_cases e : y=r
    · simp [e,h]
    · simp [e]
  have ht := congrArg (total ys) (funext he)
  change total ys (fun y => if y ∈ rs then 0 else 1) = _
  rw [ht,sum_plus,if_neg h]
  have hu : total ys (fun y => if y=r then 1 else 0) = markSite ys r := by
    unfold total markSite
    rw [← List.sum_toFinset _ hn,Finset.sum_ite_eq']
    simp only [List.mem_toFinset]
  rw [hu]
  rfl

theorem hits_vs_left (ys rs : List ℕ) (hn : ys.Nodup) :
    ys.length ≤ hitCount ys rs + leftCount ys rs ∧
      hitCount ys rs + leftCount ys rs ≤ ys.length + repeats rs := by
  induction rs with
  | nil =>
    have he : leftCount ys [] = ys.length := by
      simp only [leftCount,List.not_mem_nil,if_false,sum_constant,Nat.mul_one]
    simp [he,hitCount,total,repeats]
  | cons r rs ih =>
    have hh := left_step ys rs r hn
    rw [show hitCount ys (r::rs) = markSite ys r + hitCount ys rs from rfl,repeats]
    unfold markSite at *
    by_cases h : r ∈ rs <;> by_cases g : r ∈ ys <;> simp only [h,g,if_true,if_false] at hh ⊢ <;> omega

theorem phase_length (qs rs : List ℕ) (h : rs ∈ phases qs) : rs.length = qs.length := by
  induction qs generalizing rs with
  | nil => simp [phases] at h; simp [h]
  | cons q qs ih =>
    obtain ⟨r,_,hg⟩ := List.mem_flatMap.mp h
    obtain ⟨ts,ht,rfl⟩ := List.mem_map.mp hg
    simp [ih ts ht]

private theorem mark_upper (q : ℕ) (rs : List ℕ) :
    total (List.range q) (markSite rs) ≤ rs.length := by
  induction rs with
  | nil => unfold markSite; simp [sum_constant]
  | cons r rs ih =>
    have he : total (List.range q) (fun a => if a=r then 1 else 0) ≤ 1 := by
      unfold total
      rw [← List.sum_toFinset _ List.nodup_range,Finset.sum_ite_eq']
      split <;> decide
    have ht : total (List.range q) (markSite (r::rs)) ≤
        total (List.range q) (fun a => markSite rs a + if a=r then 1 else 0) := by
      apply sum_mono
      intro a _
      by_cases h : a=r <;> simp [markSite,h]
    rw [sum_plus] at ht
    exact ht.trans (Nat.add_le_add ih he)

theorem repeats_budget (qs : List ℕ) (L : ℕ) (hq : ∀ q ∈ qs, L ≤ q) :
    L * total (phases qs) repeats ≤ qs.length^2 * period qs := by
  induction qs with
  | nil => simp [phases,repeats,total]
  | cons q qs ih =>
    have hh := hq q (by simp)
    have hu := ih (fun t h => hq t (by simp [h]))
    have hb : total (phases qs) (fun rs => total (List.range q) (markSite rs)) ≤
        total (phases qs) (fun _ => qs.length) :=
      sum_mono _ _ _ (fun rs h => (mark_upper q rs).trans (Nat.le_of_eq (phase_length qs rs h)))
    rw [sum_constant,phases_count] at hb
    rw [phase_sum_cons,sum_swap]
    simp only [repeats,sum_plus,sum_constant,List.length_range,sum_scale]
    rw [Nat.mul_add,List.length_cons,period]
    calc
      _ ≤ q*(period qs*qs.length) + L*(q*total (phases qs) repeats) :=
        Nat.add_le_add_right (Nat.mul_le_mul hh hb) _
      _ = q*(period qs*qs.length)+q*(L*total (phases qs) repeats) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left q hu) _
      _ = (qs.length + qs.length^2)*(q*period qs) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by rw [show (qs.length+1)^2=qs.length^2+2*qs.length+1 by ring]; omega)
end EqualRank070077

/- SurvivalBall -/
namespace EqualRank070077

theorem hit_interval (ys qs ks : List ℕ) (d : ℕ)
    (hn : ys.Nodup) (hy : ∀ q ∈ qs, ∀ y ∈ ys, y < q)
    (hb : BalancedHits ys.length qs) (hd : 8*d^2 ≤ 8+qs.length) :
    d*total (phases qs) (fun rs => total ks (fun k => atom k (hitCount ys rs))) ≤
      ks.length*period qs := by
  rw [sum_swap,← sum_scale,← sum_constant ks]
  apply sum_mono
  intro k _
  have h := phase_hit_atom ys qs k hn hy hb
  have hh := Nat.le_trans (Nat.mul_le_mul_right _ hd) h
  rw [Nat.mul_assoc,← Nat.mul_pow] at hh
  have hu := Nat.le_of_mul_le_mul_left hh (by decide)
  apply Nat.le_of_not_gt
  intro hgt
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_left hgt (by decide)) hu

def Narrow (f : ℕ → ℕ) (S : ℕ) :=
  (∀ n, f n ≤ 1) ∧ ∀ i j, f i ≠ 0 → f j ≠ 0 → i ≤ j+S

theorem narrow_center (f : ℕ → ℕ) (S : ℕ) (hf : Narrow f S) :
    ∃ z : ℕ, ∀ i, f i ≠ 0 → z ≤ i ∧ i ≤ z+S := by
  by_cases h : ∃ i, f i ≠ 0
  · exact ⟨Nat.find h,fun i hi => ⟨Nat.find_min' h hi,hf.2 i _ hi (Nat.find_spec h)⟩⟩
  · exact ⟨0,fun i hi => (h ⟨i,hi⟩).elim⟩

/-- The actual number of distinct surviving positions, not the
multiplicity-weighted approximation. S is the diameter, not cardinality. -/
theorem survival_interval (ys qs : List ℕ) (L S T d : ℕ) (f : ℕ → ℕ)
    (hn : ys.Nodup) (hy : ∀ y ∈ ys, y < L) (hq : ∀ q ∈ qs, L ≤ q)
    (hb : BalancedHits ys.length qs) (hd : 8*d^2 ≤ 8+qs.length)
    (hf : Narrow f S) :
    L*T*d*total (phases qs) (fun rs => f (leftCount ys rs)) ≤
      (L*T*(S+T+1) + d*qs.length^2)*period qs := by
  obtain ⟨z,hz⟩ := narrow_center f S hf
  let ks := List.range' (ys.length-(z+S)) (S+T+1)
  let F := fun rs => total ks (fun k => atom k (hitCount ys rs))
  have h₀ (rs : List ℕ) : T*f (leftCount ys rs) ≤ T*F rs + repeats rs := by
    have hm := (Nat.mul_le_mul_left T (hf.1 (leftCount ys rs))).trans (Nat.le_of_eq (Nat.mul_one T))
    by_cases he : f (leftCount ys rs) = 0
    · rw [he,Nat.mul_zero]; exact Nat.zero_le _
    by_cases hr : T ≤ repeats rs
    · exact hm.trans (hr.trans (Nat.le_add_left _ _))
    have hg := hz _ he
    have hh := hits_vs_left ys rs hn
    have hk : hitCount ys rs ∈ ks := List.mem_range'.mpr
      ⟨hitCount ys rs - (ys.length-(z+S)),by omega,by omega⟩
    have hF : F rs = 1 := by
      unfold F total atom
      simp only [Int.ofNat_inj]
      rw [← List.sum_toFinset _ (show ks.Nodup from List.nodup_range'),Finset.sum_ite_eq,
        if_pos (List.mem_toFinset.mpr hk)]
    rw [hF,Nat.mul_one]
    exact hm.trans (Nat.le_add_right _ _)
  have h₁ := sum_mono (phases qs) _ _ (fun rs _ => h₀ rs)
  rw [sum_scale,sum_plus,sum_scale] at h₁
  have h₂ : d*total (phases qs) F ≤ (S+T+1)*period qs := by
    have ht := hit_interval ys qs ks d hn (fun q h y he => (hy y he).trans_le (hq q h)) hb hd
    rw [show ks.length=S+T+1 from List.length_range'] at ht
    exact ht
  calc
    _ = L*d*(T*total (phases qs) (fun rs => f (leftCount ys rs))) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ = L*T*(d*total (phases qs) F)+d*(L*total (phases qs) repeats) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ (repeats_budget qs L hq))
    _ = _ := by ring
end EqualRank070077

/- BaseDensity -/
namespace EqualRank070077

theorem phase_products (qs : List ℕ) :
    period qs = qs.prod ∧ singleWays qs = (qs.map (fun q => q-1)).prod := by
  induction qs with
  | nil => exact ⟨rfl,rfl⟩
  | cons q qs ih => simp only [period,singleWays,ih.1,ih.2,List.prod_cons,List.map_cons,and_self]

theorem factor_at (ps : List ℕ) (p : ℕ) (h : p ∈ ps) :
    period (moduli ps 2) = p^2 * period (moduli (ps.erase p) 2) ∧
    singleWays (moduli ps 2) = (p^2-1)*singleWays (moduli (ps.erase p) 2) := by
  have hp := (List.perm_cons_erase h).map (fun q => q^2)
  simp only [(phase_products _).1,(phase_products _).2]
  exact ⟨hp.prod_eq,(hp.map (fun q => q-1)).prod_eq⟩

theorem capped_density (n : ℕ) (ps : List ℕ) (hn : 0 < n) (hd : ps.Nodup)
    (hp : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ n) :
    (n+1)*period (moduli ps 2) ≤ 2*n*singleWays (moduli ps 2) := by
  induction n generalizing ps with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · have he : ps=[] := by
        cases ps with
        | nil => rfl
        | cons p ps => have := hp p (by simp); omega
      subst n ps; decide
    by_cases h : n+1 ∈ ps
    · have ht : ∀ p ∈ ps.erase (n+1), 2 ≤ p ∧ p ≤ n := by
        intro p he
        have hh := hp p (List.mem_of_mem_erase he)
        have hx : p ≠ n+1 := fun e => hd.not_mem_erase (e ▸ he)
        omega
      have hi := ih _ (by omega) (hd.erase _) ht
      obtain ⟨h₁,h₂⟩ := factor_at ps (n+1) h
      rw [h₁,h₂,show (n+1)^2-1 = n*(n+2) by
        rw [show (n+1)^2=n*(n+2)+1 by ring,Nat.add_sub_cancel]]
      calc
        _ = (n+2)*(n+1)*((n+1)*period (moduli (ps.erase (n+1)) 2)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hi
        _ = _ := by ring
    · have ht : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ n := by
        intro p he
        have hh := hp p he
        have hx : p ≠ n+1 := fun e => h (e ▸ he)
        omega
      have hi := ih ps (by omega) hd ht
      have hu := Nat.mul_le_mul_left (n+2) hi
      apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
      rw [Nat.mul_left_comm _ (n.succ+1)]
      apply hu.trans
      rw [← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc]
      apply Nat.mul_le_mul_right
      change (n+2)*2*n ≤ (n+1)*(2*(n+1))
      rw [show (n+2)*2*n = 2*n*n+4*n by ring,
        show (n+1)*(2*(n+1))=2*n*n+4*n+2 by ring]
      omega

theorem base_density (ps : List ℕ) (hd : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let M := period (moduli ps 2)
    let V := singleWays (moduli ps 2)
    8*M ≤ 15*V ∧ 4*V ≤ 3*M := by
  have lo : ∀ p ∈ 4::ps, 2 ≤ p ∧ p ≤ ps.sum+4 := by
    intro p h
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have hh := (List.perm_cons_erase h).sum_eq
      rw [List.sum_cons] at hh
      exact ⟨hp p h,by omega⟩
  have hl := capped_density (ps.sum+4) (4::ps) (by omega) (List.nodup_cons.mpr ⟨h₄,hd⟩) lo
  change (ps.sum+4+1)*(16*period (moduli ps 2)) ≤
      2*(ps.sum+4)*(15*singleWays (moduli ps 2)) at hl
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm 2,Nat.mul_assoc (ps.sum+4) 2] at hl
  have hh := Nat.le_of_mul_le_mul_left ((Nat.le_add_right _ _).trans hl)
    (by omega : 0 < ps.sum+4)
  dsimp only
  constructor
  · omega
  · obtain ⟨h₁,h₂⟩ := factor_at ps 2 h₂
    rw [h₁,h₂]
    have hu (qs : List ℕ) : singleWays qs ≤ period qs := by
      induction qs with
      | nil => exact Nat.le_refl _
      | cons q qs ih => exact Nat.mul_le_mul (Nat.sub_le _ _) ih
    have h := hu (moduli (ps.erase 2) 2)
    change 4*(3*singleWays _) ≤ 3*(4*period _)
    omega
end EqualRank070077

/- BaseCrowd -/
namespace EqualRank070077

def sparse (L X : ℕ) := if L ≤ 2*X ∧ 8*X ≤ 7*L then 0 else 1

private theorem separated_square (a b h : ℕ) (he : h+a ≤ b ∨ h+b ≤ a) :
    h^2 + 2*a*b ≤ a^2+b^2 := by
  have aux (x y : ℕ) (hxy : h+x ≤ y) : h^2+2*x*y ≤ x^2+y^2 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [show x^2+(h+x+k)^2=h^2+2*x*(h+x+k)+(2*h*k+k^2) by ring]
    exact Nat.le_add_right _ _
  rcases he with e|e
  · exact aux a b e
  · rw [show 2*a*b=2*b*a by ring,Nat.add_comm (a^2)]
    exact aux b a e

theorem bad_site (L M V X : ℕ) (h₁ : 8*M ≤ 15*V) (h₂ : 4*V ≤ 3*M) :
    (L*M)^2*sparse L X + 2*(30*(L*V))*(30*M)*X ≤
      (30*(L*V))^2 + (30*M)^2*(X*X) := by
  rw [Nat.mul_assoc (2*(30*(L*V))) (30*M),← pow_two,← Nat.mul_pow]
  unfold sparse
  split
  · rw [Nat.mul_zero]
    apply separated_square _ _ 0
    omega
  next h =>
    rw [Nat.mul_one]
    apply separated_square
    have hu := Nat.mul_le_mul_left L h₁
    have hv := Nat.mul_le_mul_left L h₂
    rw [Nat.mul_left_comm L 8,Nat.mul_left_comm L 15] at hu
    rw [Nat.mul_left_comm L 4,Nat.mul_left_comm L 3] at hv
    rw [Nat.mul_assoc 30 M X]
    by_cases hl : 2*X < L
    · have hs := Nat.mul_le_mul_right M (Nat.le_of_lt hl)
      rw [Nat.mul_assoc,Nat.mul_comm X] at hs
      omega
    · have hs := Nat.mul_le_mul_right M (by omega : 7*L ≤ 8*X)
      rw [Nat.mul_assoc,Nat.mul_assoc 8,Nat.mul_comm X] at hs
      omega

theorem sparse_budget (ps : List ℕ) (L T : ℕ) (hL : L ≤ T^2)
    (hd : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) (hc : ps.Pairwise Nat.Coprime)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let qs := moduli ps 2
    L^2 * total (phases qs) (fun rs => sparse L (survivors L qs rs)) ≤
      1800*T*period qs := by
  let qs := moduli ps 2
  let M := period qs
  let V := singleWays qs
  let X := survivors L qs
  let B := total (phases qs) (fun rs => sparse L (X rs))
  let Y := total (phases qs) (fun rs => X rs * X rs)
  have hh : ∀ q ∈ qs, 2 ≤ q := by
    intro q h
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
    exact (hp p hp').trans (Nat.le_pow (by decide))
  have hm : 0 < M := period_positive qs (fun q h => Nat.lt_of_lt_of_le (by decide) (hh q h))
  obtain ⟨ha,hb⟩ := base_density ps hd hp h₂ h₄
  have ht := sum_mono (phases qs) _ _ (fun rs _ => bad_site L M V (X rs) ha hb)
  rw [sum_plus,sum_plus,sum_scale,sum_scale,sum_constant,sum_scale,phases_count] at ht
  have he : total (phases qs) X = L*V := phase_first qs L hh
  rw [he] at ht
  have hv := uniform_phase_variance ps T L 2 hc hp (by decide) hL
  dsimp only at hv ⊢
  rw [phases_count,phase_first qs L hh] at hv
  change M*Y ≤ (L*V)*(L*V)+M*M*(2*T) at hv
  change (L*M)^2*B + 2*(30*(L*V))*(30*M)*(L*V) ≤ M*(30*(L*V))^2 + (30*M)^2*Y at ht
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hm (n:=2))
  apply Nat.le_of_add_le_add_right (b:=2*(30*(L*V))*(30*M)*(L*V))
  calc
    _ = (L*M)^2*B + 2*(30*(L*V))*(30*M)*(L*V) := by change M^2*(L^2*B)+_= _; ring
    _ ≤ _ := ht
    _ = M*(30*(L*V))^2 + 900*M*(M*Y) := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left (900*M) hv) _
    _ = _ := by change _ = M^2*(1800*T*M)+_; ring
end EqualRank070077

/- MaskedPhase -/
namespace EqualRank070077

theorem phase_join_sum (ts qs : List ℕ) (f : List ℕ → ℕ) :
    total (phases (ts++qs)) f =
      total (phases ts) (fun a => total (phases qs) (fun b => f (a++b))) := by
  induction ts generalizing f with
  | nil => simp [phases,total]
  | cons t ts ih =>
    rw [List.cons_append,phase_sum_cons,phase_sum_cons]
    simp only [ih,List.cons_append]

def liveSites (L : ℕ) (ts a : List ℕ) :=
  (List.range L).filter (fun i => decide (survives ts a i = 1))

theorem live_sum (L : ℕ) (ts a : List ℕ) (f : ℕ → ℕ) :
    total (liveSites L ts a) f = total (List.range L) (fun i => survives ts a i*f i) := by
  unfold liveSites
  generalize List.range L = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have h : survives ts a i = 0 ∨ survives ts a i = 1 := by
      have hu := survives_idem ts a i
      cases he : survives ts a i with
      | zero => exact Or.inl rfl
      | succ k => rw [he,Nat.succ_mul] at hu; right; simp only [Nat.mul_succ] at hu; omega
    unfold total at *
    rcases h with h|h <;> simp [h,ih]

theorem live_length (L : ℕ) (ts a : List ℕ) :
    (liveSites L ts a).length = survivors L ts a := by
  have h := live_sum L ts a (fun _ => 1)
  simpa only [sum_constant,Nat.mul_one,survivors] using h

theorem survives_join (ts qs a b : List ℕ) (i : ℕ) (ha : a.length = ts.length) :
    survives (ts++qs) (a++b) i = survives ts a i * survives qs b i := by
  induction ts generalizing a with
  | nil => simp [show a=[] by simpa using ha,survives]
  | cons t ts ih =>
    cases a with
    | nil => simp at ha
    | cons r a =>
      simp only [List.length_cons,Nat.succ.injEq] at ha
      simp only [List.cons_append,survives,ih _ ha,Nat.mul_assoc]

theorem survives_large (qs b : List ℕ) (i : ℕ) (hb : b.length = qs.length)
    (hq : ∀ q ∈ qs, i < q) :
    survives qs b i = if i ∈ b then 0 else 1 := by
  induction qs generalizing b with
  | nil => simp [show b=[] by simpa using hb,survives]
  | cons q qs ih =>
    cases b with
    | nil => simp at hb
    | cons r b =>
      simp only [List.length_cons,Nat.succ.injEq] at hb
      rw [survives,ih b hb (fun t h => hq t (by simp [h]))]
      unfold keep
      rw [Nat.mod_eq_of_lt (hq q (by simp))]
      by_cases h : r=i
      · simp [h]
      · simp [h,Ne.symm h]

theorem live_left (ts qs a b : List ℕ) (L : ℕ) (ha : a ∈ phases ts) (hb : b ∈ phases qs)
    (hq : ∀ q ∈ qs, L ≤ q) :
    survivors L (ts++qs) (a++b) = leftCount (liveSites L ts a) b := by
  unfold leftCount
  rw [live_sum]
  unfold survivors total
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [survives_join _ _ _ _ _ (phase_length _ _ ha),survives_large _ _ _ (phase_length _ _ hb)
    (fun q h => (List.mem_range.mp hi).trans_le (hq q h))]

theorem conditional_ball (ts qs a : List ℕ) (L S T d : ℕ) (f : ℕ → ℕ)
    (ha : a ∈ phases ts) (hq : ∀ q ∈ qs, L ≤ q ∧ q ≤ 4*L)
    (hd : 8*d^2 ≤ 8+qs.length) (hf : Narrow f S) :
    L*T*d * total (phases qs) (fun b => f (survivors L (ts++qs) (a++b))) ≤
      (L*T*(S+T+1)+d*qs.length^2)*period qs +
        (L*T*d*period qs)*sparse L (survivors L ts a) := by
  unfold sparse
  split
  next h =>
    rw [Nat.mul_zero,Nat.add_zero]
    let ys := liveSites L ts a
    have hn : ys.Nodup := List.Nodup.filter _ List.nodup_range
    have hy : ∀ y ∈ ys, y < L := fun _ h => List.mem_range.mp (List.mem_filter.mp h).1
    have hb : BalancedHits ys.length qs := by
      intro q hh
      unfold ys
      rw [live_length]
      have := hq q hh
      omega
    apply Nat.le_trans _ (survival_interval ys qs L S T d f hn hy
      (fun q h => (hq q h).1) hb hd hf)
    apply Nat.mul_le_mul_left
    apply sum_mono
    intro b hh
    rw [live_left _ _ _ _ L ha hh (fun q h => (hq q h).1)]
  · have ht := sum_mono (phases qs) (fun b => f (survivors L (ts++qs) (a++b)))
      (fun _ => 1) (fun b _ => hf.1 _)
    rw [sum_constant,phases_count,Nat.mul_one] at ht
    rw [Nat.mul_one]
    exact (Nat.mul_le_mul_left _ ht).trans (Nat.le_add_left _ _)
end EqualRank070077

/- ShortModel -/
namespace EqualRank070077

def shortScale (L T d : ℕ) := L^2*(L*T*d)

def shortError (L T d m S A : ℕ) :=
  L^2*(L*T*(S+T+1) + d*m^2) + L*T*d*(1800*A)

theorem phase_period_join (ts qs : List ℕ) : period (ts++qs) = period ts * period qs := by
  induction ts with
  | nil => simp [period]
  | cons t ts ih => simp [period,ih,Nat.mul_assoc]

/-- Anti-concentration for the genuine independent-phase square sieve.
ps = base prime factors, qs = the extra moduli, already squared. -/
theorem short_model (ps qs : List ℕ) (L S T d A : ℕ) (f : ℕ → ℕ)
    (hL : L ≤ A^2) (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hc : ps.Pairwise Nat.Coprime) (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps)
    (hq : ∀ q ∈ qs, L ≤ q ∧ q ≤ 4*L)
    (hd : 8*d^2 ≤ 8+qs.length) (hf : Narrow f S) :
    let us := moduli ps 2 ++ qs
    shortScale L T d * total (phases us) (fun rs => f (survivors L us rs)) ≤
      shortError L T d qs.length S A * period us := by
  let ts := moduli ps 2
  let H := fun a b => f (survivors L (ts++qs) (a++b))
  let B := total (phases ts) (fun a => sparse L (survivors L ts a))
  let E := L*T*(S+T+1) + d*qs.length^2
  have hs := sum_mono (phases ts) _ _
    (fun a h => conditional_ball ts qs a L S T d f h hq hd hf)
  rw [sum_scale,sum_plus,sum_constant,phases_count,sum_scale] at hs
  have hu : L^2*B ≤ 1800*A*period ts := sparse_budget ps L A hL hn hp hc h₂ h₄
  dsimp only
  rw [phase_join_sum,phase_period_join]
  change shortScale L T d * total (phases ts) (fun a => total (phases qs) (H a)) ≤
    shortError L T d qs.length S A * (period ts * period qs)
  unfold shortScale shortError
  rw [Nat.mul_assoc (L^2)]
  apply Nat.le_trans (Nat.mul_le_mul_left (L^2) hs)
  calc
    _ = L^2*period ts*(E*period qs) + L*T*d*period qs*(L^2*B) := by unfold B E; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left (L*T*d*period qs) hu) _
    _ = _ := by unfold E; ring
end EqualRank070077

/- ActualBall -/
namespace EqualRank070077

theorem enlarged_narrow (U V W : ℕ) (C : ℤ) (hu : 0 < U) (hv : U ≤ 2*V) :
    Narrow (fun n => inBall V C (U*W) n) (4*W) := by
  constructor
  · intro n; simp only [inBall]; split <;> decide
  intro i j hi hj
  have h (n : ℕ) (hn : inBall V C (U*W) n ≠ 0) :
      ((↑(V*n) : ℤ)-C).natAbs ≤ U*W := by
    unfold inBall centered at hn
    rw [Int.natCast_mul]
    split at hn
    · assumption
    · contradiction
  have h₁ := h i hi
  have h₂ := h j hj
  have hh : V*i ≤ V*j + 2*(U*W) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < V)
  apply hh.trans
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right W hv)).trans (Nat.le_of_eq (by ring))

theorem cancel_ball (Q U B D N L p T K E X Y : ℕ) (hq : 0 < Q) (hu : 0 < U)
    (h : Q*D*(U*T)^2*X ≤ (N+Q)*D*(U*T)^2*Y +
        Q*(L*(D*N*(U*(U/B))+L*(63*p*N*U^2))))
    (he : K*Y ≤ E*Q) :
    B*D*T^2*K*X ≤ (N+Q)*B*D*T^2*E + N*K*(L*D+63*p*L^2*B) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q*U^2 from Nat.mul_pos hq (Nat.pow_pos hu))
  calc
    _ = B*K*(Q*D*(U*T)^2*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h
    _ = B*(N+Q)*D*(U*T)^2*(K*Y) +
        (K*Q*L*D*N*U*((U/B)*B) + K*Q*L^2*B*(63*p*N*U^2)) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ he) (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.div_mul_le_self U B)) _)
    _ = _ := by ring

/-- Explicit anti-concentration on positive multiples of p for the
original squarefree count. No model probabilities on the right. -/
theorem actual_ball (base band large : List ℕ) (p B D L N R T J d A : ℕ) (C : ℤ)
    (hP : Nat.Prime p) (hB : 2 ≤ B) (hD : 0 < D)
    (hn : (base++band++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (base++band++large) D)
    (h₂ : 2 ∈ base) (hband : ∀ q ∈ band, L ≤ q^2 ∧ q^2 ≤ 4*L)
    (hx : ∀ q ∈ large, B < q) (hl : L ≤ B^2) (hL : L ≤ p*N)
    (hM : N ≤ period (powers (base++band++large) 2)) (hT : D^3 ≤ p*N)
    (hQ : D^2*period (powers (base++band) 2) ≤ p*N) (hW : L < p^2)
    (hd : 8*d^2 ≤ 8+band.length) (hA : L ≤ A^2) :
    let Q := period (powers (base++band) 2)
    let K := shortScale L J d
    let E := shortError L J d band.length (4*(R+1+T)) A
    B*D*T^2*K*ballCount p 2 L N R C ≤
      (N+Q)*B*D*T^2*E + N*K*(L*D+63*p*L^2*B) := by
  let U := period (powers large 2)
  let V := singleWays (powers large 2)
  let Q := period (powers (base++band) 2)
  have hpos : 0 < Q*U := by
    unfold Q U
    rw [← period_join,← powers_join]
    exact Nat.lt_of_lt_of_le (Nat.pos_of_mul_pos_left ((Nat.pow_pos hD).trans_le hT)) hM
  have hu : 0 < U := Nat.pos_of_mul_pos_left hpos
  have hq : 0 < Q := Nat.pos_of_mul_pos_right hpos
  have hg : large.Nodup := (List.pairwise_append.mp hn).2.1
  have hv : U ≤ 2*V := by
    have he : U-V ≤ U/B := extra_loss large 2 B (by decide) (by omega) hg hx
    have ht := (Nat.mul_le_mul_left (U/B) hB).trans (Nat.div_mul_le_self U B)
    omega
  have hb : base.Nodup := (List.pairwise_append.mp (List.pairwise_append.mp hn).1).1
  have hp : ∀ q ∈ base, Nat.Prime q := fun q h => (ha.1 q (by simp [h])).1
  have hc : base.Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun h₁ h₂ h => (Nat.coprime_primes (hp _ h₁) (hp _ h₂)).mpr h) hb
  have h₄ : 4 ∉ base := fun h => (by decide : ¬ Nat.Prime 4) (hp 4 h)
  have hqs : ∀ q ∈ powers band 2, L ≤ q ∧ q ≤ 4*L := by
    intro q h
    obtain ⟨q,h',rfl⟩ := List.mem_map.mp h
    exact hband q h'
  have hd' : 8*d^2 ≤ 8+(powers band 2).length := by simpa [powers] using hd
  have h := residual_ball (base++band) large p 2 B D L N R T C hP (by decide) (by omega) hD
    hn ha hx hl hL hM hT hQ hW
  have hh := short_model base (powers band 2) L _ J d A _ hA hb
    (fun q h => (hp q h).two_le) hc h₂ h₄ hqs hd' (enlarged_narrow U V (R+1+T) (U*C) hu hv)
  dsimp only at h hh ⊢
  apply cancel_ball Q U B D N L p T _ _ _ _ hq hu h
  unfold modelCount Q
  rw [powers_join]
  rw [show (powers band 2).length = band.length by simp [powers]] at hh
  exact hh
end EqualRank070077

/- CutoffParameters -/
namespace EqualRank070077

theorem scaled_short (L J d m S A z C₁ C₂ C₃ : ℕ)
    (h₁ : z*(S+J+1) ≤ C₁*d) (h₂ : z*m^2 ≤ C₂*(L*J))
    (h₃ : z*(1800*A) ≤ C₃*L^2) :
    z*shortError L J d m S A ≤ (C₁+C₂+C₃)*shortScale L J d := by
  have h := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (L^2*(L*J)) h₁)
    (Nat.mul_le_mul_left (L^2*d) h₂)) (Nat.mul_le_mul_left (L*J*d) h₃)
  unfold shortError shortScale
  apply Nat.le_trans _ (Nat.le_trans h _)
  · exact Nat.le_of_eq (by ring)
  · exact Nat.le_of_eq (by ring)

theorem scaled_ball (B D T X N Q K E z C₁ C₂ H : ℕ)
    (hB : 0 < B) (hD : 0 < D) (hT : 0 < T) (hK : 0 < K)
    (hu : B*D*T^2*K*X ≤ (N+Q)*B*D*T^2*E + N*K*H)
    (h₁ : z*E ≤ C₁*K) (h₂ : z*H ≤ C₂*(B*D*T^2)) (hq : Q ≤ N) :
    z*X ≤ (2*C₁+C₂)*N := by
  apply Nat.le_of_mul_le_mul_left _
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB hD) (Nat.pow_pos hT (n:=2))) hK)
  calc
    _ = z*(B*D*T^2*K*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left z hu
    _ = (N+Q)*(B*D*T^2)*(z*E) + N*K*(z*H) := by ring
    _ ≤ _ := Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_right (B*D*T^2) (by omega : N+Q ≤ 2*N)) h₁)
      (Nat.mul_le_mul_left (N*K) h₂)
    _ = _ := by ring
end EqualRank070077

/- PowerScales -/
namespace EqualRank070077

theorem short_scales (u m L R : ℕ) (hu : 2 ≤ u) (h₀ : u^200 ≤ L)
    (hm : m^2 ≤ L) (hR : R ≤ 10*u^42) :
    u^6 * shortError L (u^42) (u^48) m (4*(R+1+u^42)) L ≤
      52 * shortScale L (u^42) (u^48) := by
  have h : 0 < u := by omega
  have hp : 0 < u^42 := Nat.pow_pos h
  apply scaled_short L (u^42) (u^48) m _ L (u^6) 50 1 1
  · apply Nat.le_trans (Nat.mul_le_mul_left (u^6) (by omega : 4*(R+1+u^42)+u^42+1 ≤ 50*u^42))
    exact Nat.le_of_eq (by ring)
  · rw [Nat.one_mul,Nat.mul_comm]
    exact Nat.mul_le_mul hm (Nat.pow_le_pow_right h (by decide))
  · have h₁ : 1800*u^6 ≤ L := by
      calc
        _ ≤ u^11*u^6 := Nat.mul_le_mul_right _ ((by decide : 1800 ≤ 2^11).trans
          (Nat.pow_le_pow_left hu 11))
        _ = u^17 := by ring
        _ ≤ _ := (Nat.pow_le_pow_right h (by decide : 17 ≤ 200)).trans h₀
    rw [Nat.one_mul,pow_two,Nat.mul_left_comm (u^6),← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h₁

theorem residual_scales (u p L : ℕ) (hu : 2 ≤ u) (hL : L ≤ u^202) (hp : p ≤ u^201) :
    u^6*(L*u^528+63*p*L^2*u^124) ≤ 64*(u^124*u^528*(u^42)^2) := by
  have h : 0 < u := by omega
  have ha : u^6*(L*u^528) ≤ u^736 :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)).trans (Nat.le_of_eq (by ring))
  have hb : u^6*(63*p*L^2*u^124) ≤ 63*u^736 := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left 63 hp) (Nat.pow_le_pow_left hL 2))))
    rw [show u^6*(63*u^201*(u^202)^2*u^124) = 63*u^735 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
  rw [Nat.mul_add]
  exact (Nat.add_le_add ha hb).trans (Nat.le_of_eq (by ring))

theorem actual_scales (base band large : List ℕ) (p u L N R : ℕ) (C : ℤ)
    (hP : Nat.Prime p) (hu : 2 ≤ u) (h₀ : u^200 ≤ L) (h₁ : L ≤ u^202)
    (hp : p ≤ u^201) (hW : L < p^2) (hR : R ≤ 10*u^42)
    (hn : (base++band++large).Nodup)
    (ha : GoodList (fun q => Nat.Prime q ∧ q ≠ p) (base++band++large) (u^528))
    (h₂ : 2 ∈ base) (hband : ∀ q ∈ band, L ≤ q^2 ∧ q^2 ≤ 4*L)
    (hx : ∀ q ∈ large, u^124 < q)
    (hM : N ≤ period (powers (base++band++large) 2))
    (hN : (u^528)^3 ≤ N) (hQ : (u^528)^2*period (powers (base++band) 2) ≤ N)
    (hd : 8*(u^48)^2 ≤ 8+band.length) (hm : band.length^2 ≤ L) :
    u^6 * ballCount p 2 L N R C ≤ 168*N := by
  have h : 0 < u := by omega
  have hB : 2 ≤ u^124 := hu.trans (Nat.le_pow (by decide))
  have hD : 0 < u^528 := Nat.pow_pos h
  have hT : 0 < u^42 := Nat.pow_pos h
  have hLp : 0 < L := (Nat.pow_pos h).trans_le h₀
  have hK : 0 < shortScale L (u^42) (u^48) :=
    Nat.mul_pos (Nat.pow_pos hLp) (Nat.mul_pos (Nat.mul_pos hLp hT) (Nat.pow_pos h))
  have hL : L ≤ (u^124)^2 := by
    rw [← pow_mul]; exact h₁.trans (Nat.pow_le_pow_right h (by decide))
  have hpN : N ≤ p*N := Nat.le_mul_of_pos_left N hP.pos
  have hLN : L ≤ p*N := by
    apply Nat.le_trans _ (hN.trans hpN)
    rw [← pow_mul]
    exact h₁.trans (Nat.pow_le_pow_right h (by decide))
  have hq := (Nat.le_mul_of_pos_left _ (show 0 < (u^528)^2 from Nat.pow_pos hD)).trans hQ
  have he := actual_ball base band large p (u^124) (u^528) L N R (u^42) (u^42) (u^48) L C
    hP hB hD hn ha h₂ hband hx hL hLN hM (hN.trans hpN) (hQ.trans hpN) hW hd
    (Nat.le_pow (by decide))
  exact scaled_ball _ _ _ _ _ _ _ _ _ 52 64 _ (by omega : 0 < u^124) hD hT hK
    he (short_scales _ _ _ _ hu h₀ hm hR) (residual_scales _ _ _ hu h₁ hp) hq
end EqualRank070077

/- PrimeProduct -/
namespace EqualRank070077
open Nat Finset

def primeProduct (n : ℕ) := ∏ p ∈ (Finset.range (n+1)).filter Nat.Prime, p

private theorem no_factorial (p n : ℕ) (hp : p.Prime) (hn : n < p) : ¬ p ∣ n.factorial := by
  induction n with
  | zero => exact hp.not_dvd_one
  | succ n ih =>
    rw [factorial_succ,hp.dvd_mul]
    exact fun h => h.elim (fun e => Nat.not_le_of_gt hn (Nat.le_of_dvd (Nat.succ_pos _) e))
      (ih (by omega))

theorem prime_step (a b : ℕ) (hle : b ≤ a) :
    primeProduct (a+b) ≤ primeProduct a * (a+b).choose b := by
  let S := (Finset.range (a+b+1)).filter Nat.Prime
  have hs : S.filter (· ≤ a) = (Finset.range (a+1)).filter Nat.Prime := by
    ext p
    simp only [S,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,h⟩; exact ⟨by omega,hp⟩
    · rintro ⟨h,hp⟩; exact ⟨⟨by omega,hp⟩,by omega⟩
  have hd : (∏ p ∈ S.filter (fun p => ¬ p ≤ a), p) ∣ (a+b).choose b := by
    apply Finset.prod_primes_dvd _ (fun p h => (mem_filter.mp (mem_filter.mp h).1).2.prime)
    intro p h
    obtain ⟨hh,he⟩ := mem_filter.mp h
    obtain ⟨hx,hp⟩ := mem_filter.mp hh
    rw [Finset.mem_range] at hx
    have hf := Nat.dvd_factorial hp.pos (by omega : p ≤ a+b)
    rw [← Nat.add_choose_mul_factorial_mul_factorial,hp.dvd_mul,hp.dvd_mul] at hf
    exact (hf.resolve_right (no_factorial p b hp (by omega))).resolve_right
      (no_factorial p a hp (by omega))
  change (∏ p ∈ S,p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ a),hs]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.choose_pos (by omega)) hd)

theorem primeProduct_le_four_pow (n : ℕ) : primeProduct n ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 1
    · have : n=0 ∨ n=1 := by omega
      rcases this with rfl|rfl <;> decide
    let a := n-n/2
    let b := n/2
    have hab : a+b=n := by unfold a b; omega
    have hle : b ≤ a := by unfold a b; omega
    have hm : a=b ∨ a=b+1 := by unfold a b; omega
    have hc : (a+b).choose b ≤ 4^b := by
      rcases hm with he|he
      · rw [he,← two_mul]
        exact Nat.centralBinom_le_four_pow b
      · rw [he,show b+1+b=2*b+1 by omega]
        exact Nat.choose_middle_le_pow b
    have hi := ih a (by unfold a; omega)
    have ht := (prime_step a b hle).trans (Nat.mul_le_mul hi hc)
    rw [← pow_add,hab] at ht
    exact ht
end EqualRank070077

/- PrimeBand -/
namespace EqualRank070077
open Nat Finset

def bandSet (n : ℕ) := ((range (2*n+1)).filter Nat.Prime).filter (fun p => n < p)

theorem mem_band (n p : ℕ) : p ∈ bandSet n ↔ p.Prime ∧ n < p ∧ p ≤ 2*n := by
  simp only [bandSet,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨⟨h,hp⟩,hu⟩; exact ⟨hp,hu,by omega⟩
  · rintro ⟨hp,hu,h⟩; exact ⟨⟨by omega,hp⟩,hu⟩

theorem central_band (n : ℕ) (hn : 4 ≤ n) :
    n.centralBinom ≤ (2*n)^((bandSet n).card+Nat.sqrt (2*n))*4^(2*n/3) := by
  let S := (range (2*n+1)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  let A := S.filter (fun p => ¬ n < p)
  let R := Nat.sqrt (2*n)
  have hp (p : ℕ) (h : p ∈ A) : p.Prime ∧ p ≤ n := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp h₁).2,Nat.le_of_not_gt h₂⟩
  have hsmall : (∏ p ∈ A.filter (· ≤ R), f p) ≤ (2*n)^R := by
    have hcard : (A.filter (· ≤ R)).card ≤ R := by
      have he : (Finset.Icc 1 R).card = R := by rw [Nat.card_Icc,Nat.add_sub_cancel]
      apply Nat.le_trans _ (Nat.le_of_eq he)
      apply Finset.card_le_card
      intro p h
      obtain ⟨hx,hy⟩ := mem_filter.mp h
      exact mem_Icc.mpr ⟨(hp p hx).1.pos,hy⟩
    apply Nat.le_trans (Finset.prod_le_prod' (g:=fun _ => 2*n)
      (fun p _ => show f p ≤ 2*n from Nat.pow_factorization_choose_le (by omega)))
    rw [Finset.prod_const]
    exact Nat.pow_le_pow_right (by omega) hcard
  have hmid : (∏ p ∈ A.filter (fun p => ¬ p ≤ R), f p) ≤ 4^(2*n/3) := by
    let H := A.filter (fun p => ¬ p ≤ R)
    have hred : (∏ p ∈ H.filter (· ≤ 2*n/3), f p) = ∏ p ∈ H, f p := by
      apply Finset.prod_filter_of_ne
      intro p h hh
      by_contra he
      apply hh
      unfold f
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega) (hp p (mem_filter.mp h).1).2 (by omega),pow_zero]
    rw [← hred]
    apply Nat.le_trans _ (primeProduct_le_four_pow (2*n/3))
    apply Nat.le_trans (Finset.prod_le_prod' (g:=fun p => p) (fun p h => ?_))
    · unfold primeProduct
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p h
        obtain ⟨hx,hy⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(hp p (mem_filter.mp hx).1).1⟩
      · intro p h _
        exact (mem_filter.mp h).2.pos
    · obtain ⟨hx,hy⟩ := mem_filter.mp (mem_filter.mp h).1
      have hu : 2*n < p^2 := Nat.sqrt_lt'.mp (Nat.lt_of_not_ge hy)
      apply Nat.le_trans _ (Nat.le_of_eq (pow_one p))
      exact Nat.pow_le_pow_right (hp p hx).1.pos (Nat.factorization_choose_le_one hu)
  have htop : (∏ p ∈ S.filter (fun p => n < p), f p) ≤ (2*n)^(bandSet n).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p _ => show f p ≤ 2*n from
      Nat.pow_factorization_choose_le (by omega))
  have he : (∏ p ∈ S, f p) = n.centralBinom := by
    apply Eq.trans _ n.prod_pow_factorization_centralBinom
    apply Finset.prod_filter_of_ne
    intro p _ hh
    by_contra h
    apply hh
    unfold f
    rw [Nat.factorization_eq_zero_of_not_prime _ h,pow_zero]
  rw [← he,← Finset.prod_filter_mul_prod_filter_not S (fun p => n < p),
    ← Finset.prod_filter_mul_prod_filter_not A (· ≤ R),pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul htop (Nat.mul_le_mul hsmall hmid)

theorem band_size (n t : ℕ) (hn : 4 ≤ n) (ht : 2*n ≤ 2^t) :
    2*n < 3*t*((bandSet n).card + Nat.sqrt (2*n) + 1) := by
  let r := (bandSet n).card + Nat.sqrt (2*n)
  have hu : 2^(2*n) < 2^(t*(r+1)+2*(2*n/3)) := by
    rw [pow_add,pow_mul 2 t,pow_mul 2 2,pow_mul 2 2,show (2:ℕ)^2=4 by decide]
    apply Nat.lt_of_lt_of_le (Nat.four_pow_lt_mul_centralBinom n hn)
    apply Nat.le_trans (Nat.mul_le_mul_left n (central_band n hn))
    rw [← Nat.mul_assoc,Nat.mul_comm n,pow_succ (2^t)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_left ht _) (by omega))
  have he : 2*n < t*(r+1)+2*(2*n/3) := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le_of_gt hu (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.mul_assoc]
  change 2*n < 3*(t*(r+1))
  omega
end EqualRank070077

/- BandScales -/
namespace EqualRank070077

noncomputable def primeBand (L : ℕ) := (bandSet (Nat.sqrt L)).toList

theorem band_member (L p : ℕ) :
    p ∈ primeBand L ↔ p.Prime ∧ Nat.sqrt L < p ∧ p ≤ 2*Nat.sqrt L := by
  rw [primeBand,Finset.mem_toList,mem_band]

theorem band_square (L p : ℕ) (hp : p ∈ primeBand L) : L ≤ p^2 ∧ p^2 ≤ 4*L := by
  obtain ⟨_,h₁,h₂⟩ := (band_member _ _).mp hp
  refine ⟨(Nat.sqrt_lt'.mp h₁).le,?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left h₂ 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le' _)

theorem band_upper (L : ℕ) : (primeBand L).length^2 ≤ L := by
  let n := Nat.sqrt L
  have he : primeBand L ⊆ List.range' (n+1) n := by
    intro p h
    obtain ⟨_,hl,hu⟩ := (band_member _ _).mp h
    exact List.mem_range'.mpr ⟨p-(n+1),by omega,by omega⟩
  have h := (show (primeBand L).Nodup from Finset.nodup_toList _).length_le_of_subset he
  rw [List.length_range'] at h
  exact (Nat.pow_le_pow_left h 2).trans (Nat.sqrt_le' _)

theorem two_root (u L : ℕ) (hu : 30 ≤ u) (hL : L ≤ u^202) :
    2*Nat.sqrt L ≤ u^102 := by
  have h₁ : Nat.sqrt L ≤ u^101 := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge hL (by rw [show u^202=(u^101)^2 by ring]; exact (Nat.pow_lt_pow_left e (by decide : 2 ≠ 0)).trans_le (Nat.sqrt_le' _))
  rw [show u^102 = u*u^101 by ring]
  exact Nat.mul_le_mul (by omega) h₁

theorem band_lower (u L : ℕ) (hu : 30 ≤ u) (h₀ : u^200 ≤ L) (h₁ : L ≤ u^202) :
    8*(u^48)^2 ≤ (primeBand L).length := by
  let n := Nat.sqrt L
  have hup : 0 < u := by omega
  have hn : u^100 ≤ n := Nat.le_sqrt'.mpr (by rw [← pow_mul]; exact h₀)
  have h₄ : 4 ≤ n := (show 4 ≤ u by omega).trans ((Nat.le_pow (by decide)).trans hn)
  have hx : 2*n ≤ u^102 := two_root u L hu h₁
  have he : 2*n ≤ 2^(u^3) := by
    have hu₂ : 102 ≤ u^2 := (by decide : 102 ≤ 30^2).trans (Nat.pow_le_pow_left hu 2)
    apply Nat.le_trans hx
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 102)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show u^3=u*u^2 by ring]
    exact Nat.mul_le_mul_left _ hu₂
  have hs := band_size n (u^3) h₄ he
  have hr : Nat.sqrt (2*n) ≤ u^96 := by
    apply Nat.le_of_not_gt
    intro h
    have ht : (u^96)^2 < 2*n := (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le (Nat.sqrt_le' _)
    rw [← pow_mul] at ht
    exact Nat.not_lt_of_ge (hx.trans (Nat.pow_le_pow_right hup (by decide))) ht
  rw [primeBand,Finset.length_toList,← pow_mul]
  change 8*u^96 ≤ (bandSet n).card
  apply Nat.le_of_not_gt
  intro hm
  have hp : 0 < u^96 := Nat.pow_pos hup
  have hw : (bandSet n).card + Nat.sqrt (2*n) + 1 ≤ 10*u^96 := by omega
  apply Nat.not_le_of_gt hs
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = 30*u^99 := by ring
    _ ≤ u*u^99 := Nat.mul_le_mul_right _ hu
    _ = u^100 := by ring
    _ ≤ _ := hn.trans (by omega)
end EqualRank070077

/- SievePack -/
namespace EqualRank070077

theorem short_period_cap (ps : List ℕ) (B : ℕ) (hn : ps.Nodup)
    (hp : ∀ q ∈ ps, Nat.Prime q ∧ q ≤ B) :
    period (powers ps 2) ≤ 2^(4*B) := by
  rw [(phase_products _).1,powers,← List.prod_toFinset _ hn,Finset.prod_pow]
  have he : (∏ q ∈ ps.toFinset, q) ≤ primeProduct B := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro q h
      have hh := hp q (List.mem_toFinset.mp h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh.1⟩
    · intro q h _
      exact (Finset.mem_filter.mp h).2.pos
  apply Nat.le_trans (Nat.pow_le_pow_left (he.trans (primeProduct_le_four_pow B)) 2)
  rw [show (4 : ℕ) = 2^2 by decide,← pow_mul,← pow_mul,show 2*(B*2)=2^2*B by ring]

theorem auxiliary_pack (p L B D N : ℕ) (hroot : 2 ≤ Nat.sqrt L)
    (hB : 2*Nat.sqrt L ≤ B) (hp : 2*Nat.sqrt L < p) :
    ∃ base large : List ℕ,
      (base++primeBand L++large).Nodup ∧
      GoodList (fun q => Nat.Prime q ∧ q ≠ p) (base++primeBand L++large) D ∧
      2 ∈ base ∧ (∀ q ∈ large, B < q) ∧
      N ≤ period (powers (base++primeBand L++large) 2) ∧
      period (powers (base++primeBand L) 2) ≤ 2^(4*B) := by
  let A := fun q => Nat.Prime q ∧ q ≠ p
  obtain ⟨K,hK,hPrime⟩ := Nat.exists_infinite_primes (N+D+p+B+1)
  let base := (primeModel A B).filter (fun q => decide (q ≤ Nat.sqrt L ∨ 2*Nat.sqrt L < q))
  let large := (primeModel A K).filter (fun q => decide (B < q))
  let small := base++primeBand L
  let ps := small++large
  have hm (q Y : ℕ) : q ∈ primeModel A Y ↔ A q ∧ q ≤ Y := by
    simp only [primeModel,List.mem_filter,List.mem_range,decide_eq_true_eq,Nat.lt_succ_iff,and_comm]
  have hbase (q : ℕ) : q ∈ base ↔
      (A q ∧ q ≤ B) ∧ (q ≤ Nat.sqrt L ∨ 2*Nat.sqrt L < q) := by
    simp only [base,List.mem_filter,hm,decide_eq_true_eq]
  have hlarge (q : ℕ) : q ∈ large ↔ (A q ∧ q ≤ K) ∧ B < q := by
    simp only [large,List.mem_filter,hm,decide_eq_true_eq]
  have hsmall (q : ℕ) : q ∈ small ↔ A q ∧ q ≤ B := by
    rw [show small=base++primeBand L from rfl,List.mem_append,hbase,band_member]
    constructor
    · rintro (⟨h,_⟩|⟨h,h₁,h₂⟩)
      · exact h
      · exact ⟨⟨h,by omega⟩,by omega⟩
    · rintro ⟨h,h₁⟩
      by_cases h₂ : q ≤ Nat.sqrt L ∨ 2*Nat.sqrt L < q
      · exact Or.inl ⟨⟨h,h₁⟩,h₂⟩
      · exact Or.inr ⟨h.1,by omega,by omega⟩
  have hs : small.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range),
      Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    have := (hbase a).mp ha
    have := (band_member _ _).mp hb
    omega
  have hn : ps.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hs,List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range),?_⟩
    intro a ha b hb he
    have hu := ((hsmall a).mp ha).2
    have hv := ((hlarge b).mp hb).2
    omega
  have hps (q : ℕ) : q ∈ ps ↔ A q ∧ q ≤ K := by
    rw [show ps=small++large from rfl,List.mem_append,hsmall,hlarge]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩)
      · exact ⟨h,by omega⟩
      · exact h
    · intro h
      by_cases he : q ≤ B
      · exact Or.inl ⟨h.1,he⟩
      · exact Or.inr ⟨h,by omega⟩
  have hg : GoodList A ps D := ⟨fun q h => ((hps q).mp h).1,
    fun q h ht => (hps q).mpr ⟨h,by omega⟩⟩
  have hk : K ∈ ps := (hps K).mpr ⟨⟨hPrime,by omega⟩,by omega⟩
  refine ⟨base,large,hn,hg,(hbase 2).mpr ⟨⟨⟨Nat.prime_two,by omega⟩,by omega⟩,Or.inl hroot⟩,
    fun q h => ((hlarge q).mp h).2,?_,short_period_cap small B hs
      (fun q h => ⟨((hsmall q).mp h).1.1,((hsmall q).mp h).2⟩)⟩
  have hpos : 0 < period (powers ps 2) := by
    apply period_positive
    intro q h
    obtain ⟨q,h',rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos (hg.1 q h').1.pos
  have hdiv : K^2 ∣ period (powers ps 2) := by
    change K^2 ∣ period (moduli ps 2)
    rw [(factor_at ps K hk).1]
    exact Nat.dvd_mul_right _ _
  exact (show N ≤ K by omega).trans ((Nat.le_pow (by decide)).trans (Nat.le_of_dvd hpos hdiv))
end EqualRank070077

/- WindowSmallBall -/
namespace EqualRank070077

theorem true_square_ball (u p L N R : ℕ) (C : ℤ)
    (hu : 30 ≤ u) (hP : Nat.Prime p)
    (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (h₀ : u^200 ≤ L) (h₁ : L ≤ u^202)
    (hR : R ≤ 10*u^42) (hN : 2^(5*u^124) ≤ N) :
    u^6 * ballCount p 2 L N R C ≤ 168*N := by
  have hup : 0 < u := by omega
  have hroot : 2 ≤ Nat.sqrt L :=
    (show 2 ≤ u by omega).trans (Nat.le_sqrt'.mpr
      ((Nat.pow_le_pow_right hup (by decide : 2 ≤ 200)).trans h₀))
  have hupper := two_root u L hu h₁
  have hB := hupper.trans (Nat.pow_le_pow_right hup (by decide : 102 ≤ 124))
  have hp : 2*Nat.sqrt L < p := hupper.trans_lt
    ((Nat.pow_lt_pow_right (by omega : 1 < u) (by decide : 102 < 200)).trans_le hp₁)
  have hW : L < p^2 := h₁.trans_lt
    ((Nat.pow_lt_pow_right (by omega : 1 < u) (by decide : 202 < 200*2)).trans_le
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hp₁ 2))
  obtain ⟨base,large,hn,ha,h₂,hx,hm,hq⟩ := auxiliary_pack p L (u^124) (u^528) N hroot hB hp
  have hD : (u^528)^3 ≤ 2^(u^124) := by
    apply Nat.le_trans (Nat.pow_le_pow_left
      (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 528) 3)
    rw [← pow_mul,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show u^124=u*u^123 by ring]
    apply Nat.mul_le_mul_left
    exact (by decide : 528*3 ≤ 30^3).trans ((Nat.pow_le_pow_left hu 3).trans
      (Nat.pow_le_pow_right hup (by decide)))
  have hN₁ := hD.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    u^124 ≤ 5*u^124)).trans hN)
  have hd := (Nat.pow_le_pow_right (Nat.pow_pos hup (n:=528)) (by decide : 2 ≤ 3)).trans hD
  have hN₂ := (Nat.mul_le_mul hd hq).trans (show 2^(u^124)*2^(4*u^124) ≤ N by
    rw [← pow_add,show u^124+4*u^124=5*u^124 by omega]
    exact hN)
  have hband := band_lower u L hu h₀ h₁
  exact actual_scales base (primeBand L) large p u L N R C hP (by omega) h₀ h₁ hp₂ hW hR
    hn ha h₂ (band_square L) hx hm hN₁ hN₂ (by omega) (band_upper L)
end EqualRank070077

/- RankAnchor -/
namespace EqualRank070077
open scoped Classical

noncomputable def atRank (r : ℕ) := Nat.nth (PowerFree r)

theorem official_rank (i : ℕ) :
    OMA.S_oeis_a070077.a (i+1) = Nat.gcd (atRank 2 i) (atRank 3 i) := by
  unfold OMA.S_oeis_a070077.a atRank
  rw [powerFree_two,powerFree_three,Nat.add_sub_cancel]

theorem count_window (P : ℕ → Prop) (a L : ℕ) :
    win P a L + (Nat.count P (a+1) : ℤ) = Nat.count P (a+L+1) := by
  induction L with
  | zero => simp [win]
  | succ L ih =>
    unfold win at *
    rw [List.range_succ,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,show a+(L+1)=a+L+1 by omega,Nat.count_succ P (a+L+1)]
    rw [add_right_comm,ih,Int.natCast_add]
    unfold flag
    split <;> simp

theorem count_initial (r N : ℕ) :
    Nat.count (PowerFree r) (N+1) =
      total (List.range N) (fun i => if PowerFree r (i+1) then 1 else 0) := by
  induction N with
  | zero => simp [Nat.count_one,PowerFree,total]
  | succ n ih =>
    unfold total at *
    rw [Nat.count_succ _ (n+1),List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ih]
    simp only [Nat.add_zero]

theorem free_quarter (r N : ℕ) (hr : 2 ≤ r) :
    N ≤ 4*Nat.count (PowerFree r) (N+1) := by
  let f := fun i => if PowerFree r (i+1) then 1 else 0
  have he (i : ℕ) : 1 ≤ f i + (hit 4 (i+1)+outside r 2 (i+1)) := by
    by_cases h : PowerFree r (i+1)
    · unfold f; rw [if_pos h]; omega
    have hu : ¬ ∀ p : ℕ, p.Prime → ¬ p^r ∣ i+1 :=
      fun g => h ⟨by omega,g⟩
    obtain ⟨p,hp⟩ := not_forall.mp hu
    obtain ⟨h₁,h₂⟩ := Classical.not_imp.mp hp
    have hd := not_not.mp h₂
    by_cases hv : p=2
    · subst p
      have hh : 4 ∣ i+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hr) hd
      rw [hit,if_pos hh]; omega
    · have ht := h₁.two_le
      have := outside_witness p r 2 (i+1) (by omega) (by omega) (by omega) hd
      omega
  have hv := sum_mono (List.range N) _ _ (fun i _ => he i)
  rw [sum_constant,List.length_range,Nat.mul_one,sum_plus,sum_plus] at hv
  have h₁ := progression_hits 4 0 1 N (by decide) (by decide)
  have h₂ := entire_truncation (fun _ => 1) r 2 0 1 N (fun _ => by decide) hr (by decide) (by decide)
  simp only [Nat.one_mul,Nat.zero_add] at h₁ h₂
  have ht : N/2^(r-1) ≤ N/2 :=
    Nat.div_le_div_left (Nat.le_pow (by omega)) (by decide)
  rw [count_initial]
  unfold outside f at *
  omega

theorem free_infinite (r : ℕ) (hr : 2 ≤ r) : (Set.ofPred (PowerFree r)).Infinite := by
  intro hf
  have h := free_quarter r (4*hf.toFinset.card+1) hr
  have hu := Nat.count_le_card hf (4*hf.toFinset.card+1+1)
  omega

theorem atRank_bounds (r i : ℕ) (hr : 2 ≤ r) :
    1 ≤ atRank r i ∧ atRank r i ≤ 4*(i+1) := by
  have h := free_quarter r (4*(i+1)) hr
  have hx : i < Nat.count (PowerFree r) (4*(i+1)+1) := by omega
  exact ⟨(Nat.nth_mem_of_infinite (free_infinite r hr) i).1,
    Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count hx)⟩

theorem atRank_count (r i : ℕ) (hr : 2 ≤ r) :
    Nat.count (PowerFree r) (atRank r i + 1) = i+1 :=
  Nat.count_nth_succ_of_infinite (free_infinite r hr) i

theorem atRank_window (r i j L : ℕ) (hr : 2 ≤ r) (h : atRank r i+L=atRank r j) :
    win (PowerFree r) (atRank r i) L = (j : ℤ)-i := by
  have ht := count_window (PowerFree r) (atRank r i) L
  rw [h,atRank_count _ _ hr,atRank_count _ _ hr] at ht
  omega
end EqualRank070077

/- RankTransfer -/
namespace EqualRank070077
open OMA.S_oeis_a070077
open scoped Classical

/-- Distinct ranks give distinct starting multiples. No random-start
assumption and no independence assumption between the two lists. -/
theorem rank_transfer (r p N M : ℕ) (is : List ℕ) (f : ℕ → ℕ)
    (hr : 2 ≤ r) (hp : 0 < p) (hM : 4*N/p ≤ M)
    (hn : is.Nodup) (hi : ∀ i ∈ is, i < N)
    (hd : ∀ i ∈ is, p ∣ atRank r i) :
    total is (fun i => f (atRank r i)) ≤ total (List.range M) (fun n => f (p*(n+1))) := by
  let g := fun i => atRank r i / p - 1
  have he (i : ℕ) (h : i ∈ is) : p*(g i+1) = atRank r i := by
    have h₁ := (atRank_bounds r i hr).1
    have h₂ := Nat.le_of_dvd h₁ (hd i h)
    unfold g
    rw [Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hp).mpr (by omega)),Nat.mul_div_cancel' (hd i h)]
  apply inject_total _ _ _ _ g (fun n => Nat.count (PowerFree r) (p*(n+1))) hn
  · intro i h
    have h₁ := Nat.le_trans (atRank_bounds r i hr).2 (Nat.mul_le_mul_left 4 (hi i h))
    have h₂ := (Nat.div_le_div_right h₁).trans hM
    have ht : 1 ≤ atRank r i / p := by
      have hv := Nat.le_of_dvd (atRank_bounds r i hr).1 (hd i h)
      exact (Nat.le_div_iff_mul_le hp).mpr (by omega)
    exact List.mem_range.mpr (by unfold g; omega)
  · intro i h
    rw [he i h]
    exact Nat.count_nth_of_infinite (free_infinite r hr) i
  · intro i h
    rw [he i h]

theorem rank_initial_transfer (r N : ℕ) (f : ℕ → ℕ) (hr : 2 ≤ r) :
    total (List.range N) (fun i => f (atRank r i)) ≤
      total (List.range (4*N)) (fun n => f (n+1)) := by
  simpa only [Nat.one_mul] using rank_transfer r 1 N (4*N) (List.range N) f hr
    (by decide) (by simp) List.nodup_range (fun i h => List.mem_range.mp h)
    (fun _ _ => Nat.one_dvd _)

theorem hit_sites (p i : ℕ) :
    p ∣ a (i+1) ↔ p ∣ atRank 2 i ∧ p ∣ atRank 3 i := by
  rw [official_rank,Nat.dvd_gcd_iff]

theorem ranked_square_ball (u p L N M R : ℕ) (C : ℤ) (is : List ℕ)
    (hu : 30 ≤ u) (hP : Nat.Prime p) (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (h₀ : u^200 ≤ L) (h₁ : L ≤ u^202)
    (hR : R ≤ 10*u^42) (hM : 2^(5*u^124) ≤ M) (hc : 4*N/p ≤ M)
    (hn : is.Nodup) (hi : ∀ i ∈ is, i < N)
    (hd : ∀ i ∈ is, p ∣ atRank 2 i) :
    u^6 * total is (fun i => inBall 1 C R (win (PowerFree 2) (atRank 2 i) L)) ≤
      168*M := by
  have ht := rank_transfer 2 p N M is (fun x => inBall 1 C R (win (PowerFree 2) x L))
    (by decide) hP.pos hc hn hi hd
  exact (Nat.mul_le_mul_left (u^6) ht).trans (true_square_ball u p L M R C hu hP hp₁ hp₂ h₀ h₁ hR hM)

/-- A hit counted on the real OEIS sequence with a prescribed squarefree
increment and a narrow rank increment. The partner need not be fixed. -/
theorem ranked_hit_bound (u p L N M R : ℕ) (C : ℤ) (is : List ℕ)
    (hu : 30 ≤ u) (hP : Nat.Prime p) (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (h₀ : u^200 ≤ L) (h₁ : L ≤ u^202)
    (hR : R ≤ 10*u^42) (hM : 2^(5*u^124) ≤ M) (hc : 4*N/p ≤ M)
    (hn : is.Nodup) (hi : ∀ i ∈ is, i < N)
    (hd : ∀ i ∈ is, p ∣ a (i+1))
    (hg : ∀ i ∈ is, ∃ j, atRank 2 i+L=atRank 2 j ∧ ((j:ℤ)-i-C).natAbs ≤ R) :
    u^6 * is.length ≤ 168*M := by
  have he (i : ℕ) (h : i ∈ is) :
      inBall 1 C R (win (PowerFree 2) (atRank 2 i) L) = 1 := by
    obtain ⟨j,hj,hk⟩ := hg i h
    rw [atRank_window _ _ _ _ (by decide) hj]
    simp [inBall,centered,hk]
  have ht := ranked_square_ball u p L N M R C is hu hP hp₁ hp₂ h₀ h₁ hR hM hc hn hi
    (fun i h => ((hit_sites p i).mp (hd i h)).1)
  unfold total at ht
  rw [List.map_congr_left he] at ht
  change u^6 * total is (fun _ => 1) ≤ 168*M at ht
  simpa only [sum_constant,Nat.mul_one] using ht
end EqualRank070077

/- MarkedWord -/
namespace EqualRank070077
open scoped Classical

abbrev MarkWord := List (ℤ × ℕ)

noncomputable def markedWord (P : ℕ → Prop) (d H x : ℕ) : MarkWord :=
  (List.range H).map (fun t => (flag P (t+x),hit d (t+x)))

noncomputable def phaseMark (qs rs : List ℕ) (d j : ℕ) : ℕ :=
  if ∃ y, residues qs y = rs ∧ y%d=j%d then 1 else 0

noncomputable def phaseWord (qs rs : List ℕ) (d H : ℕ) : MarkWord :=
  (List.range H).map (fun t => ((survives qs rs (H-t) : ℤ),phaseMark qs rs d (H-t)))

theorem phase_mark_exact (qs : List ℕ) (x H t d : ℕ)
    (hc : qs.Pairwise Nat.Coprime) (hd : d ∣ period qs) (ht : t ≤ H) :
    phaseMark qs (residues qs (H+x)) d (H-t) = hit d (t+x) := by
  have he : (H+x)%d=(H-t)%d ↔ d ∣ t+x := by
    rw [eq_comm]
    change H-t ≡ H+x [MOD d] ↔ _
    rw [Nat.modEq_iff_dvd' (by omega : H-t ≤ H+x)]
    rw [show H+x-(H-t)=t+x by omega]
  have hs : (∃ y, residues qs y = residues qs (H+x) ∧ y%d=(H-t)%d) ↔ d ∣ t+x := by
    constructor
    · rintro ⟨y,hy,h⟩
      have hm := (residues_eq qs y (H+x) hc).mp hy
      rw [← Nat.mod_mod_of_dvd y hd,hm,Nat.mod_mod_of_dvd (H+x) hd] at h
      exact he.mp h
    · intro h; exact ⟨H+x,rfl,he.mpr h⟩
  simp only [phaseMark,hit,hs]

theorem phase_word_exact (ps : List ℕ) (r d H x : ℕ)
    (hc : (powers ps r).Pairwise Nat.Coprime) (hd : d ∣ period (powers ps r)) :
    markedWord (finiteFree ps r) d H x =
      phaseWord (powers ps r) (residues (powers ps r) (H+x)) d H := by
  unfold markedWord phaseWord
  apply List.map_congr_left
  intro t ht
  have hu := (List.mem_range.mp ht).le
  rw [reversed_flag _ _ _ _ H hu,phase_mark_exact _ x H t d hc hd hu]

def wordLoss (r D H x : ℕ) := total (List.range H) (fun t => outside r D (t+x))

private theorem zero_term (xs : List ℕ) (f : ℕ → ℕ) (h : total xs f = 0) :
    ∀ i ∈ xs, f i = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change f x + total xs f = 0 at h
    intro i hi
    rcases List.mem_cons.mp hi with rfl|he
    · omega
    · exact ih (by omega) i he

theorem word_discrepancy (ps : List ℕ) (r d H x D : ℕ)
    (hr : 2 ≤ r) (hx : 0 < x) (ha : GoodList Nat.Prime ps D)
    (F : MarkWord → ℕ) (hf : ∀ w, F w ≤ 1) :
    F (markedWord (PowerFree r) d H x) ≤
      F (markedWord (finiteFree ps r) d H x) + wordLoss r D H x := by
  by_cases hz : wordLoss r D H x = 0
  · have he : markedWord (PowerFree r) d H x = markedWord (finiteFree ps r) d H x := by
      apply List.map_congr_left
      intro t ht
      have hs : SieveLaw Nat.Prime (PowerFree r) r :=
        fun y hy => ⟨fun h => h.2,fun h => ⟨hy,h⟩⟩
      have hu := flag_cost _ _ ps r D (t+x) (by omega) (by omega) ha hs
      have ht' := zero_term _ (fun j => outside r D (j+x)) hz t ht
      have hh : flag (PowerFree r) (t+x) = flag (finiteFree ps r) (t+x) := by omega
      rw [hh]
    rw [he,hz,Nat.add_zero]
  · exact (hf _).trans (by omega)

theorem word_loss_total (r H N D : ℕ) (hr : 2 ≤ r) (hD : 0 < D) :
    total (List.range N) (fun n => wordLoss r D H (n+1)) ≤ H*((H+N)/D^(r-1)) := by
  unfold wordLoss
  rw [sum_swap]
  apply Nat.le_trans _ (Nat.le_of_eq (show
    total (List.range H) (fun _ => (H+N)/D^(r-1)) = _ by rw [sum_constant,List.length_range]))
  apply sum_mono
  intro t ht
  have hu := entire_truncation (fun _ => 1) r D t 1 N (fun _ => by decide) hr hD (by decide)
  simp only [Nat.one_mul] at hu
  exact hu.trans (Nat.div_le_div_right (Nat.add_le_add_right (List.mem_range.mp ht).le _))
end EqualRank070077

/- RankWordTransfer -/
namespace EqualRank070077

theorem mark_period (ps : List ℕ) (r d D : ℕ) (hr : 2 ≤ r)
    (ha : GoodList Nat.Prime ps D) (hd : Squarefree d) (hD : d ≤ D) :
    d ∣ period (powers ps r) := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply Finset.prod_primes_dvd _ (fun q h => (Nat.prime_of_mem_primeFactors h).prime)
  intro q h
  have hq := ha.2 q (Nat.prime_of_mem_primeFactors h)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) (Nat.dvd_of_mem_primeFactors h)).trans hD)
  apply Nat.dvd_trans (dvd_pow_self q (by omega : r ≠ 0))
  have ht : q^r ∈ powers ps r := List.mem_map.mpr ⟨q,hq,rfl⟩
  rw [(phase_products _).1]
  exact List.dvd_prod ht

/-- An event on length-H marked words, read from the TRUE starting
rank atRank r i. The phase-space event can use the very same function F.
This is an upper bound, not an assertion of equidistribution of rank starts. -/
theorem ranked_word (ps : List ℕ) (r d D H N : ℕ)
    (hr : 2 ≤ r) (hD : 0 < D) (hd : Squarefree d) (hdD : d ≤ D)
    (ha : GoodList Nat.Prime ps D) (hn : ps.Nodup)
    (F : MarkWord → ℕ) (hf : ∀ w, F w ≤ 1) :
    let qs := powers ps r
    let M := period qs
    M * total (List.range N)
      (fun i => F (markedWord (PowerFree r) d H (atRank r i))) ≤
      (4*N+M)*total (phases qs) (fun rs => F (phaseWord qs rs d H)) +
        M*(H*((H+4*N)/D^(r-1))) := by
  let qs := powers ps r
  let M := period qs
  let G := fun rs => F (phaseWord qs rs d H)
  have hp : ps.Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h => (Nat.coprime_primes (ha.1 _ hx) (ha.1 _ hy)).mpr h) hn
  have hc : qs.Pairwise Nat.Coprime := List.Pairwise.map _ (fun _ _ h => h.pow r r) hp
  have hq : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime 1 q := by
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨Nat.pow_pos (ha.1 p hp).pos,Nat.coprime_one_left _⟩
  have ht : total (List.range N) (fun i => F (markedWord (PowerFree r) d H (atRank r i))) ≤
      progressSum qs H 1 (4*N) G + H*((H+4*N)/D^(r-1)) := by
    apply Nat.le_trans (rank_initial_transfer r N
      (fun x => F (markedWord (PowerFree r) d H x)) hr)
    have he (n : ℕ) : F (markedWord (PowerFree r) d H (n+1)) ≤
        G (phaseCode qs H 1 n) + wordLoss r D H (n+1) := by
      have hw := word_discrepancy ps r d H (n+1) D hr (Nat.succ_pos _) ha F hf
      rw [phase_word_exact _ _ _ _ _ hc (mark_period _ _ _ _ hr ha hd hdD)] at hw
      unfold phaseCode
      rw [Nat.one_mul]
      exact hw
    have hh := sum_mono (List.range (4*N)) _ _ (fun i _ => he i)
    rw [sum_plus] at hh
    exact hh.trans (Nat.add_le_add_left (word_loss_total r H (4*N) D hr hD) _)
  have hu := (progress_discrepancy qs H 1 (4*N) G (by decide) hc hq).1
  dsimp only
  apply Nat.le_trans (Nat.mul_le_mul_left M ht)
  rw [Nat.mul_add,Nat.add_mul]
  exact Nat.add_le_add_right hu _
end EqualRank070077

/- DeletionCodes -/
namespace EqualRank070077

def deletionCodes (H : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k+1 => (List.range (H+1)).flatMap (fun t => (deletionCodes H k).map (fun ys => t::ys))

theorem code_length (H B : ℕ) : (deletionCodes H B).length = (H+1)^B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [deletionCodes,List.length_flatMap]
    simp only [List.length_map,ih]
    change total (List.range (H+1)) (fun _ => (H+1)^B) = _
    rw [sum_constant,List.length_range,pow_succ,Nat.mul_comm]

theorem code_exists (H B : ℕ) (xs : List ℕ) (hx : xs.length ≤ B)
    (hh : ∀ x ∈ xs, x < H) :
    ∃ code ∈ deletionCodes H B, ∀ i < H, i ∈ code ↔ i ∈ xs := by
  induction B generalizing xs with
  | zero =>
    have he : xs=[] := by simpa using hx
    exact ⟨[],by simp [deletionCodes],by simp [he]⟩
  | succ B ih =>
    cases xs with
    | nil =>
      obtain ⟨c,hc,he⟩ := ih [] (by simp) (by simp)
      refine ⟨H::c,List.mem_flatMap.mpr ⟨H,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨c,hc,rfl⟩⟩,?_⟩
      intro i hi
      simpa only [List.mem_cons,show i ≠ H by omega,false_or] using he i hi
    | cons x xs =>
      have hx' := hh x (by simp)
      rw [List.length_cons] at hx
      obtain ⟨c,hc,he⟩ := ih xs (by omega) (fun y h => hh y (by simp [h]))
      refine ⟨x::c,List.mem_flatMap.mpr ⟨x,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨c,hc,rfl⟩⟩,?_⟩
      intro i hi
      simp only [List.mem_cons,he i hi]

noncomputable def codedWord (qs rs code : List ℕ) (d H : ℕ) : MarkWord :=
  (List.range H).map (fun t =>
    ((if t ∈ code then 0 else (survives qs rs (H-t) : ℤ)),phaseMark qs rs d (H-t)))

noncomputable def wordFamily (qs : List ℕ) (d H B : ℕ) : List MarkWord :=
  (rect (phases qs) (fun _ => deletionCodes H B)).map
    (fun p => codedWord qs p.1 p.2 d H)

theorem family_length (qs : List ℕ) (d H B : ℕ) :
    (wordFamily qs d H B).length = period qs * (H+1)^B := by
  rw [wordFamily,List.length_map,rect,List.length_flatMap]
  simp only [List.length_map,code_length]
  change total (phases qs) (fun _ => (H+1)^B) = _
  rw [sum_constant,phases_count]

theorem cube_period (D : ℕ) :
    period (powers (primeModel Nat.Prime D) 3) ≤ 2^(6*D) := by
  let ps := primeModel Nat.Prime D
  have hn : ps.Nodup := List.Nodup.filter _ List.nodup_range
  have hp : ps.toFinset = (Finset.range (D+1)).filter Nat.Prime := by
    ext q
    simp [ps,primeModel]
  rw [(phase_products _).1,powers,← List.prod_toFinset _ hn,Finset.prod_pow,hp]
  apply Nat.le_trans (Nat.pow_le_pow_left (primeProduct_le_four_pow D) 3)
  rw [show (4 : ℕ)=2^2 by decide,← pow_mul,← pow_mul,show 2*(D*3)=6*D by ring]

noncomputable def cubeFamily (d D H B : ℕ) :=
  wordFamily (powers (primeModel Nat.Prime D) 3) d H B

theorem cube_family_length (d D H B : ℕ) :
    (cubeFamily d D H B).length ≤ 2^(6*D)*(H+1)^B := by
  rw [cubeFamily,family_length]
  exact Nat.mul_le_mul_right _ (cube_period D)
end EqualRank070077

/- CubicEncoding -/
namespace EqualRank070077
open scoped Classical

def cubeBase (D : ℕ) := primeModel Nat.Prime D

def CubeSandwich (P : ℕ → Prop) (D : ℕ) :=
  ∀ y, 0 < y → (PowerFree 3 y → P y) ∧ (P y → finiteFree (cubeBase D) 3 y)

theorem cube_sandwich (D : ℕ) : CubeSandwich (PowerFree 3) D := by
  intro y _
  exact ⟨id,fun h p hp => h.2 p ((primeModel_good Nat.Prime D D (Nat.le_refl _)).1 p hp)⟩

theorem cube_crt (D : ℕ) :
    (powers (cubeBase D) 3).Pairwise Nat.Coprime ∧
      (∀ q ∈ powers (cubeBase D) 3, 0 < q ∧ Nat.Coprime 1 q) := by
  have hp := (primeModel_good Nat.Prime D D (Nat.le_refl _)).1
  have hn : (cubeBase D).Nodup := List.Nodup.filter _ List.nodup_range
  have hc : (cubeBase D).Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h => (Nat.coprime_primes (hp _ hx) (hp _ hy)).mpr h) hn
  refine ⟨List.Pairwise.map _ (fun _ _ h => h.pow 3 3) hc,?_⟩
  intro q hq
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hq
  exact ⟨Nat.pow_pos (hp p hp').pos,Nat.coprime_one_left _⟩

private theorem count_filter (P : ℕ → Prop) [DecidablePred P] (xs : List ℕ) :
    (xs.filter (fun i => decide (P i))).length = total xs (fun i => if P i then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold total at *
    by_cases h : P x <;> simp [h,ih,Nat.add_comm]

/-- Every additional deletion consumes a truncation error unit. This holds
both for the full integer sieve and for any larger finite prime cutoff. -/
theorem cube_code_of_loss (P : ℕ → Prop) (d D H B x : ℕ)
    (hp : CubeSandwich P D) (hd : Squarefree d) (hdD : d ≤ D) (hx : 0 < x)
    (hb : wordLoss 3 D H x ≤ B) :
    markedWord P d H x ∈ cubeFamily d D H B := by
  let ps := cubeBase D
  let qs := powers ps 3
  let bad := fun i => finiteFree ps 3 (i+x) ∧ ¬P (i+x)
  let xs := (List.range H).filter (fun i => decide (bad i))
  have hs : xs.length ≤ B := by
    unfold xs
    rw [count_filter bad (List.range H)]
    apply Nat.le_trans _ hb
    apply sum_mono
    intro i _
    split
    next h =>
      have ht : ¬ PowerFree 3 (i+x) := fun e => h.2 ((hp _ (by omega)).1 e)
      have hl : SieveLaw Nat.Prime (PowerFree 3) 3 :=
        fun y hy => ⟨fun hu => hu.2,fun hu => ⟨hy,hu⟩⟩
      have hu := flag_cost Nat.Prime _ ps 3 D (i+x) (by decide) (by omega)
        (primeModel_good Nat.Prime D D (Nat.le_refl _)) hl
      unfold flag at hu
      rw [if_neg ht,if_pos h.1] at hu
      exact hu
    · exact Nat.zero_le _
  obtain ⟨c,hc,he⟩ := code_exists H B xs hs
    (fun y h => List.mem_range.mp (List.mem_filter.mp h).1)
  let rs := residues qs (H+x)
  obtain ⟨hq,hq'⟩ := cube_crt D
  have hr : rs ∈ phases qs := residues_mem qs _ (fun q h => (hq' q h).1)
  have hm : d ∣ period qs := mark_period ps 3 d D (by decide)
    (primeModel_good Nat.Prime D D (Nat.le_refl _)) hd hdD
  apply List.mem_map.mpr
  refine ⟨(rs,c),(mem_rect _ _ _ _).mpr ⟨hr,hc⟩,?_⟩
  change codedWord qs rs c d H = markedWord P d H x
  unfold codedWord markedWord rs
  apply List.map_congr_left
  intro i hi
  have h := (List.mem_range.mp hi).le
  have hbad : i ∈ c ↔ bad i := by
    rw [he _ (List.mem_range.mp hi)]
    simp [xs,hi]
  rw [phase_mark_exact _ x H i d hq hm h,← reversed_flag ps 3 i x H h]
  by_cases hgood : P (i+x)
  · have hf : finiteFree ps 3 (i+x) := (hp _ (by omega)).2 hgood
    have hh : i ∉ c := fun h => (hbad.mp h).2 hgood
    simp only [if_neg hh,flag,if_pos hf,if_pos hgood]
  · by_cases hf : finiteFree ps 3 (i+x)
    · rw [if_pos (hbad.mpr ⟨hf,hgood⟩)]
      simp [flag,hgood]
    · unfold flag
      rw [if_neg hf,if_neg hgood,ite_self]
end EqualRank070077

/- CubeCoverage -/
namespace EqualRank070077
open scoped Classical

theorem window_hits (x m H : ℕ) (hx : 0 < x) (hm : 0 < m) :
    total (List.range H) (fun i => hit m (i+x)) ≤ H/m+1 := by
  let b := (x-1)%m
  have hb : b ≤ m := (Nat.mod_lt _ hm).le
  have he (i : ℕ) : hit m (i+x) = hit m (b+1*(i+1)) := by
    have hz : i+x ≡ b+1*(i+1) [MOD m] := by
      have hl : x-1 ≡ b [MOD m] := by unfold Nat.ModEq b; rw [Nat.mod_mod]
      rw [show i+x=x-1+1*(i+1) by omega]
      exact hl.add_right _
    simp only [hit,hz.dvd_iff (Nat.dvd_refl m)]
  simp only [he]
  apply (progression_hits m b 1 H hm (by decide)).trans
  rw [Nat.one_mul]
  apply Nat.le_trans (Nat.div_le_div_right (Nat.add_le_add_right hb H))
  rw [Nat.add_comm m,Nat.add_div_right _ hm]

private theorem small_cubes (x D H : ℕ) (hx : 0 < x) :
    total (List.range H) (fun i =>
      total (List.range' 2 D) (fun q => hit (q^3) (i+x))) ≤ H/2+D := by
  rw [sum_swap]
  have he (q : ℕ) (h : q ∈ List.range' 2 D) :
      total (List.range H) (fun i => hit (q^3) (i+x)) ≤ H/2/(q*q)+1 := by
    obtain ⟨k,_,hk⟩ := List.mem_range'.mp h
    have hq : 2 ≤ q := by omega
    apply Nat.le_trans (window_hits _ _ _ hx (Nat.pow_pos (by omega)))
    apply Nat.add_le_add_right
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_left (by rw [show q^3=q*(q*q) by ring]; exact Nat.mul_le_mul_right _ hq)
      (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
  have ht := sum_mono _ _ _ he
  rw [sum_plus,sum_constant,List.length_range',Nat.mul_one] at ht
  exact ht.trans (Nat.add_le_add_right
    ((square_sum (H/2) 1 D (by decide)).trans (Nat.le_of_eq (Nat.div_one _))) _)

def inWindow (P : ℕ → Prop) [DecidablePred P] (x H : ℕ) :=
  Nat.count P (x+H) - Nat.count P x

theorem inWindow_total (P : ℕ → Prop) [DecidablePred P] (x H : ℕ) :
    inWindow P x H = total (List.range H) (fun i => if P (i+x) then 1 else 0) := by
  induction H with
  | zero => simp [inWindow,total]
  | succ H ih =>
    have hh : Nat.count P x ≤ Nat.count P (x+H) := Nat.count_monotone P (by omega)
    unfold inWindow total at *
    rw [← Nat.add_assoc,Nat.count_succ,List.range_succ,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_comm H x]
    omega

private theorem one_hit (xs : List ℕ) (q n : ℕ) (h : q ∈ xs) (hd : q^3 ∣ n) :
    1 ≤ total xs (fun a => hit (a^3) n) := by
  induction xs with
  | nil => simp at h
  | cons r rs ih =>
    change 1 ≤ hit (r^3) n + total rs _
    rcases List.mem_cons.mp h with h|h
    · subst r
      rw [hit,if_pos hd]
      omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem cube_coverage (P : ℕ → Prop) (x D H : ℕ) (hx : 0 < x) (hp : CubeSandwich P D) :
    H ≤ inWindow P x H + (H/2+D+wordLoss 3 D H x) := by
  have ht (i : ℕ) : 1 ≤ (if P (i+x) then 1 else 0) +
      (total (List.range' 2 D) (fun q => hit (q^3) (i+x)) + outside 3 D (i+x)) := by
    by_cases h : P (i+x)
    · rw [if_pos h]; omega
    have hu : ¬ ∀ p : ℕ, p.Prime → ¬ p^3 ∣ i+x :=
      fun e => h ((hp _ (by omega)).1 ⟨by omega,e⟩)
    obtain ⟨q,hq⟩ := not_forall.mp hu
    obtain ⟨h₁,h₂⟩ := Classical.not_imp.mp hq
    have hd := not_not.mp h₂
    by_cases he : q ≤ D
    · have hm := h₁.two_le
      have hh := one_hit (List.range' 2 D) q (i+x) (List.mem_range'.mpr
        ⟨q-2,by omega,by omega⟩) hd
      omega
    · have hh := outside_witness _ 3 D (i+x) (by decide) (by omega) (by omega) hd
      omega
  have hh := sum_mono (List.range H) _ _ (fun i _ => ht i)
  rw [sum_constant,List.length_range,Nat.mul_one,sum_plus,sum_plus] at hh
  rw [inWindow_total]
  exact hh.trans (Nat.add_le_add_left (Nat.add_le_add_right (small_cubes x D H hx) _) _)
end EqualRank070077

/- CubePrefix -/
namespace EqualRank070077
open scoped Classical

def survivorMarks (w : MarkWord) : List ℕ :=
  (w.filter (fun z => decide (z.1 = 1))).map Prod.snd

noncomputable def rankMarks (r d i J : ℕ) :=
  (List.range J).map (fun j => hit d (atRank r (i+j)))

theorem survivor_marks_formula (P : ℕ → Prop) (d x H : ℕ) :
    survivorMarks (markedWord P d H x) =
      (List.range (inWindow P x H)).map
        (fun j => hit d (Nat.nth P (Nat.count P x+j))) := by
  induction H with
  | zero => simp [inWindow,survivorMarks,markedWord]
  | succ H ih =>
    have hle : Nat.count P x ≤ Nat.count P (x+H) := Nat.count_monotone P (by omega)
    unfold survivorMarks markedWord at ih ⊢
    rw [List.range_succ,List.map_append,List.filter_append,List.map_append,ih]
    unfold inWindow
    rw [← Nat.add_assoc,Nat.count_succ,List.map_cons,Nat.add_comm H x]
    by_cases h : P (x+H)
    · rw [if_pos h,show Nat.count P (x+H)+1-Nat.count P x =
        Nat.count P (x+H)-Nat.count P x+1 by omega,List.range_succ,List.map_append]
      simp [flag,h,Nat.add_sub_of_le hle,Nat.nth_count h]
    · simp [flag,h]

theorem survivor_marks_length (P : ℕ → Prop) (d x H : ℕ) :
    (survivorMarks (markedWord P d H x)).length = inWindow P x H := by
  rw [survivor_marks_formula,List.length_map,List.length_range]

theorem true_rank_prefix (r d i H J : ℕ) (hr : 2 ≤ r)
    (hj : J ≤ inWindow (PowerFree r) (atRank r i) H) :
    (survivorMarks (markedWord (PowerFree r) d H (atRank r i))).take J =
      rankMarks r d i J := by
  rw [survivor_marks_formula,← List.map_take,List.take_range,Nat.min_eq_left hj]
  unfold rankMarks atRank
  rw [Nat.count_nth_of_infinite (free_infinite r hr)]

noncomputable def cubePrefixes (d D H B J : ℕ) :=
  (cubeFamily d D H B).map (fun w => (survivorMarks w).take J)

theorem prefix_size (d D H B J : ℕ) :
    (cubePrefixes d D H B J).length ≤ 2^(6*D)*(H+1)^B := by
  rw [cubePrefixes,List.length_map]
  exact cube_family_length d D H B

noncomputable def cubeFailure (d D H B J : ℕ) (w : MarkWord) : ℕ :=
  if J ≤ (survivorMarks w).length ∧
      (survivorMarks w).take J ∈ cubePrefixes d D H B J then 0 else 1

theorem cube_failure_loss (P : ℕ → Prop) (d D H B J x : ℕ)
    (hp : CubeSandwich P D) (hd : Squarefree d) (hdD : d ≤ D) (hx : 0 < x)
    (hj : J+D+B ≤ H-H/2) :
    (B+1)*cubeFailure d D H B J (markedWord P d H x) ≤ wordLoss 3 D H x := by
  by_cases hb : wordLoss 3 D H x ≤ B
  · have hw := cube_code_of_loss P d D H B x hp hd hdD hx hb
    have h₁ : J ≤ (survivorMarks (markedWord P d H x)).length := by
      rw [survivor_marks_length]
      have := cube_coverage P x D H hx hp
      omega
    have h₂ : (survivorMarks (markedWord P d H x)).take J ∈ cubePrefixes d D H B J :=
      List.mem_map.mpr ⟨_,hw,rfl⟩
    rw [cubeFailure,if_pos ⟨h₁,h₂⟩,Nat.mul_zero]
    exact Nat.zero_le _
  · unfold cubeFailure
    split <;> simp; omega
end EqualRank070077

/- CubeComplexity -/
namespace EqualRank070077

noncomputable def missedPrefix (F : List (List ℕ)) (ys : List ℕ) : ℕ :=
  if ys ∈ F then 0 else 1

/-- A ranked list is covered by the actual J-entry prefixes, not by
zero-padded approximations from undersized natural windows. -/
theorem cube_rank_complexity (d D H B J N : ℕ)
    (hd : Squarefree d) (hdD : d ≤ D) (hj : J+D+B ≤ H-H/2) :
    (B+1)*total (List.range N) (fun i =>
      missedPrefix (cubePrefixes d D H B J) (rankMarks 3 d i J)) ≤
        H*((H+4*N)/D^2) := by
  have h (i : ℕ) : missedPrefix (cubePrefixes d D H B J) (rankMarks 3 d i J) ≤
      cubeFailure d D H B J (markedWord (PowerFree 3) d H (atRank 3 i)) := by
    unfold cubeFailure
    split
    next hyes =>
      obtain ⟨h₁,h₂⟩ := hyes
      rw [survivor_marks_length] at h₁
      rw [true_rank_prefix _ _ _ _ _ (by decide) h₁] at h₂
      rw [missedPrefix,if_pos h₂]
    next =>
      unfold missedPrefix
      split <;> decide
  have ht := (sum_mono (List.range N) _ _ (fun i _ => h i)).trans
    (rank_initial_transfer 3 N (fun x =>
      cubeFailure d D H B J (markedWord (PowerFree 3) d H x)) (by decide))
  apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
  rw [← sum_scale]
  apply Nat.le_trans _ (word_loss_total 3 H (4*N) D (by decide)
    ((Nat.pos_of_ne_zero hd.ne_zero).trans_le hdD))
  exact sum_mono _ _ _ (fun n _ => cube_failure_loss _ d D H B J _ (cube_sandwich D) hd hdD
    (Nat.succ_pos n) hj)
end EqualRank070077

/- CubePeriod -/
namespace EqualRank070077

theorem complete_periods (qs : List ℕ) (F : List ℕ → ℕ) (K H : ℕ)
    (hc : qs.Pairwise Nat.Coprime) (hp : ∀ q ∈ qs, 0 < q ∧ Nat.Coprime 1 q) :
    progressSum qs H 1 (K*period qs) F = K * total (phases qs) F := by
  induction K with
  | zero => simp [progressSum,total]
  | succ K ih =>
    rw [Nat.succ_mul,progress_add,ih,progress_period _ _ _ _ (by decide) hc hp,Nat.succ_mul]
end EqualRank070077

/- CubePower -/
namespace EqualRank070077

noncomputable def cubicDictionary (d u : ℕ) :=
  cubePrefixes d (u^100) (u^300) (u^108) (u^300/4)

theorem cube_quota (u : ℕ) (hu : 2 ≤ u) :
    u^300/4 + u^100 + u^108 ≤ u^300-u^300/2 := by
  have h : 0 < u := by omega
  have h₁ : u^100 ≤ u^108 := Nat.pow_le_pow_right h (by decide)
  have h₂ : 8*u^108 ≤ u^300 := by
    calc
      _ ≤ u^3*u^108 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu 3)
      _ = u^111 := by ring
      _ ≤ _ := Nat.pow_le_pow_right h (by decide)
  omega

theorem dictionary_size (d u : ℕ) (hu : 2 ≤ u) :
    (cubicDictionary d u).length ≤ 2^(307*u^109) := by
  have h : 0 < u := by omega
  have h₁ : 6*u^100 ≤ 6*u^109 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
  have h₂ : u^300+1 ≤ 2^(301*u) := by
    have hp : 0 < u^300 := Nat.pow_pos h
    have he : u^300+1 ≤ u^301 := by
      rw [show u^301 = u^300*u by ring]
      exact Nat.le_trans (by omega : u^300+1 ≤ u^300*2) (Nat.mul_le_mul_left _ hu)
    rw [Nat.mul_comm 301,pow_mul]
    exact he.trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 301)
  apply Nat.le_trans (prefix_size _ _ _ _ _)
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)
    (Nat.pow_le_pow_left h₂ _))
  rw [← pow_mul,← pow_add,show 6*u^109+301*u*u^108=307*u^109 by ring]

private theorem scale_down (u X Z : ℕ) (hu : 2 ≤ u)
    (h : (u^100)^2*(u^108+1)*X ≤ u^300*Z) :
    u^8*X ≤ Z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < u^300 from Nat.pow_pos (by omega))
  calc
    _ = (u^100)^2*u^108*X := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    _ ≤ _ := h

theorem dictionary_rank (u d N : ℕ) (hu : 2 ≤ u) (hd : Squarefree d)
    (hdD : d ≤ u^100) (hN : u^300 ≤ N) :
    u^8 * total (List.range N) (fun i =>
      missedPrefix (cubicDictionary d u) (rankMarks 3 d i (u^300/4))) ≤ 5*N := by
  have ht := cube_rank_complexity d (u^100) (u^300) (u^108) (u^300/4) N hd hdD (cube_quota u hu)
  apply scale_down _ _ _ hu
  rw [Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_left_comm, Nat.mul_comm ((u^100)^2)]
  exact Nat.mul_le_mul_left _ ((Nat.div_mul_le_self _ _).trans (by omega))
end EqualRank070077

/- BinaryDictionary -/
namespace EqualRank070077
open scoped Classical

def isBitWord (J : ℕ) (ys : List ℕ) := ys.length = J ∧ ∀ y ∈ ys, y ≤ 1

noncomputable def exactDictionary (d u : ℕ) :=
  (cubicDictionary d u).filter (fun ys => decide (isBitWord (u^300/4) ys))

theorem dict_exact (d u : ℕ) (ys : List ℕ) :
    ys ∈ exactDictionary d u ↔ ys ∈ cubicDictionary d u ∧ isBitWord (u^300/4) ys := by
  simp only [exactDictionary,List.mem_filter,decide_eq_true_eq]

theorem dict_size (d u : ℕ) (hu : 2 ≤ u) :
    (exactDictionary d u).length ≤ 2^(307*u^109) :=
  (List.length_filter_le _ _).trans (dictionary_size d u hu)

theorem dict_rank (u d N : ℕ) (hu : 2 ≤ u) (hd : Squarefree d) (hdD : d ≤ u^100)
    (hN : u^300 ≤ N) :
    u^8 * total (List.range N) (fun i =>
      missedPrefix (exactDictionary d u) (rankMarks 3 d i (u^300/4))) ≤ 5*N := by
  apply Nat.le_trans _ (dictionary_rank u d N hu hd hdD hN)
  apply Nat.mul_le_mul_left
  apply sum_mono
  intro i _
  have hb : isBitWord (u^300/4) (rankMarks 3 d i (u^300/4)) := by
    refine ⟨by simp [rankMarks],?_⟩
    intro y hy
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    unfold hit
    split <;> decide
  simp only [missedPrefix,dict_exact,hb,and_true,Nat.le_refl]
end EqualRank070077

/- MaskLaw -/
namespace EqualRank070077

def knocked (S : Finset ℕ) (rs : List ℕ) := S ∩ rs.toFinset

def maskWays (M : ℕ) : List ℕ → ℕ → ℕ
  | [], d => if d=0 then 1 else 0
  | q::qs, d => (q-M+d)*maskWays M qs d + d*maskWays M qs (d-1)

private theorem knock_step (S A : Finset ℕ) (r : ℕ) (haS : A ⊆ S) (rs : List ℕ) :
    (if knocked S (r::rs) = A then 1 else 0) +
      (if r ∈ S then (if knocked S rs = A then 1 else 0) else 0) =
    (if knocked S rs = A then 1 else 0) +
      (if r ∈ A then (if knocked S rs = A then 1 else 0) +
          (if knocked S rs = A.erase r then 1 else 0) else 0) := by
  by_cases hr : r ∈ S
  · have he : knocked S (r::rs) = insert r (knocked S rs) := by
      ext x
      by_cases h : x=r <;> simp [knocked,h,hr]
    rw [he,if_pos hr]
    by_cases ha : r ∈ A
    · rw [if_pos ha]
      by_cases hk : r ∈ knocked S rs
      · have hn : knocked S rs ≠ A.erase r := by
          intro e; rw [e] at hk; simp at hk
        rw [Finset.insert_eq_of_mem hk,if_neg hn,Nat.add_zero]
      have hn : knocked S rs ≠ A := fun e => hk (e.symm ▸ ha)
      have hh : insert r (knocked S rs) = A ↔ knocked S rs = A.erase r := by
        constructor
        · intro e
          rw [← e,Finset.erase_insert hk]
        · intro e
          rw [e,Finset.insert_erase ha]
      simp only [hh,if_neg hn,Nat.zero_add,Nat.add_zero]
    · have hn : insert r (knocked S rs) ≠ A :=
        fun e => ha (e ▸ Finset.mem_insert_self r (knocked S rs))
      simp [ha,hn]
  · have he : knocked S (r::rs) = knocked S rs := by
      ext x
      by_cases h : x=r <;> simp [knocked,h,hr]
    simp [he,hr, show r ∉ A from fun h => hr (haS h)]

private theorem mask_sum (A : Finset ℕ) (q c : ℕ) (ha : A ⊆ Finset.range q) :
    total (List.range q) (fun r => if r ∈ A then c else 0) = A.card*c := by
  unfold total
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_ite_mem _ _ (fun _ => c),
    Finset.inter_eq_right.mpr ha,Finset.sum_const,smul_eq_mul]

theorem mask_law (S A : Finset ℕ) (qs : List ℕ)
    (ha : A ⊆ S) (hs : ∀ q ∈ qs, S ⊆ Finset.range q) :
    total (phases qs) (fun rs => if knocked S rs = A then 1 else 0) =
      maskWays S.card qs A.card := by
  induction qs generalizing A with
  | nil => simp [phases,maskWays,knocked,total,Finset.card_eq_zero,eq_comm]
  | cons q qs ih =>
    have hq := hs q (by simp)
    have hq' := Finset.card_le_card hq
    rw [Finset.card_range] at hq'
    have ht : ∀ p ∈ qs, S ⊆ Finset.range p := fun p hp => hs p (by simp [hp])
    let w := maskWays S.card qs A.card
    let v := maskWays S.card qs (A.card-1)
    have he (r : ℕ) :
        total (phases qs) (fun rs => if knocked S (r::rs) = A then 1 else 0) +
            (if r ∈ S then w else 0) = w + (if r ∈ A then w+v else 0) := by
      have h := congrArg (total (phases qs)) (funext (knock_step S A r ha))
      have hw := ih A ha ht
      by_cases hr : r ∈ A
      · have hv := ih (A.erase r) ((Finset.erase_subset _ _).trans ha) ht
        rw [Finset.card_erase_of_mem hr] at hv
        simp only [if_pos hr,if_pos (ha hr),sum_plus,hw,hv] at h ⊢
        exact h
      · by_cases h' : r ∈ S <;> simp only [if_neg hr,h',if_true,if_false,Nat.add_zero,
          sum_plus,hw] at h ⊢ <;> exact h
    have h := congrArg (total (List.range q)) (funext he)
    rw [sum_plus,sum_plus,mask_sum _ _ _ hq,mask_sum _ _ _ (ha.trans hq),sum_constant,
      List.length_range] at h
    rw [phase_sum_cons,maskWays]
    change _ = (q-S.card+A.card)*w+A.card*v
    apply Nat.add_right_cancel (m:=S.card*w)
    rw [h,Nat.add_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right w hq'
    rw [Nat.mul_add]
    omega
end EqualRank070077

/- ModalMass -/
namespace EqualRank070077

def trialWeight (M d k : ℕ) := d^k*(M-d)^(M-k)
def trialMass (M d k : ℕ) := trialWeight M d k * M.choose k

private theorem mass_shift (M d k : ℕ) (hk : k < M) :
    trialMass M d (k+1) * ((k+1)*(M-d)) = trialMass M d k * ((M-k)*d) := by
  unfold trialMass trialWeight
  rw [show M-k=M-(k+1)+1 by omega,pow_succ d k,pow_succ (M-d) (M-(k+1))]
  calc
    _ = d^k*(M-d)^(M-(k+1))*(M-d)*d*(M.choose (k+1)*(k+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq,show M-k=M-(k+1)+1 by omega]; ring

theorem mode_max (M d k : ℕ) (hd : d < M) (hk : k ≤ M) :
    trialMass M d k ≤ trialMass M d d := by
  rcases le_total k d with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact Nat.le_refl _
    | of_succ i hi ih =>
      apply Nat.le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) (by omega : 0 < M-d))
      rw [mass_shift _ _ _ (by omega),Nat.mul_comm (M-i)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hi (by omega))
  · induction k, h using Nat.le_induction with
    | base => exact Nat.le_refl _
    | succ i hi ih =>
      apply Nat.le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos i) (by omega : 0 < M-d))
      rw [mass_shift _ _ _ (by omega),Nat.mul_comm (M-i)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))

theorem mode_budget (M d : ℕ) (hd : d < M) :
    M^M ≤ (M+1)*trialMass M d d := by
  have h := add_pow d (M-d) M
  rw [Nat.add_sub_of_le hd.le] at h
  simp only [Nat.cast_id] at h
  rw [h]
  apply le_trans (b:=∑ _ ∈ Finset.range (M+1), trialMass M d d)
  · exact Finset.sum_le_sum (fun k hk => mode_max M d k hd (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
end EqualRank070077

/- MaskCondition -/
namespace EqualRank070077

theorem total_fin_swap {α β : Type} (xs : List α) (s : Finset β) (f : α → β → ℕ) :
    total xs (fun x => ∑ y ∈ s, f x y) = ∑ y ∈ s, total xs (fun x => f x y) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons,ih,Finset.sum_add_distrib]

def sliceTest (d : ℕ) (F : Finset ℕ → ℕ) (A : Finset ℕ) :=
  if A.card=d then F A else 0

theorem mask_slice (S : Finset ℕ) (qs : List ℕ) (d : ℕ) (F : Finset ℕ → ℕ)
    (hs : ∀ q ∈ qs, S ⊆ Finset.range q) :
    total (phases qs) (fun rs => sliceTest d F (knocked S rs)) =
      maskWays S.card qs d * ∑ A ∈ S.powersetCard d, F A := by
  have he (rs : List ℕ) : sliceTest d F (knocked S rs) =
      ∑ A ∈ S.powersetCard d, F A * (if knocked S rs = A then 1 else 0) := by
    have hh : knocked S rs ⊆ S := Finset.inter_subset_left
    simp only [mul_ite,Nat.mul_one,Nat.mul_zero,Finset.sum_ite_eq,Finset.mem_powersetCard,
      hh,true_and,sliceTest]
  simp only [he]
  rw [total_fin_swap,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  obtain ⟨ha,hc⟩ := Finset.mem_powersetCard.mp hA
  rw [sum_scale,mask_law S A qs ha hs,hc,Nat.mul_comm]

def bernMass (S : Finset ℕ) (d : ℕ) (F : Finset ℕ → ℕ) :=
  ∑ A ∈ S.powerset, trialWeight S.card d A.card * F A

theorem slice_cost (S : Finset ℕ) (d : ℕ) (F : Finset ℕ → ℕ)
    (hd : d < S.card) :
    S.card^S.card * (∑ A ∈ S.powersetCard d, F A) ≤
      (S.card+1)*bernMass S d F * S.card.choose d := by
  have he : trialWeight S.card d d * (∑ A ∈ S.powersetCard d, F A) ≤ bernMass S d F := by
    rw [Finset.mul_sum]
    apply le_trans (b:=∑ A ∈ S.powersetCard d, trialWeight S.card d A.card * F A)
    · apply Finset.sum_le_sum
      intro A ha
      rw [(Finset.mem_powersetCard.mp ha).2]
    · apply Finset.sum_le_sum_of_subset
      exact fun A ha => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ha).1
  apply le_trans (Nat.mul_le_mul_right _ (mode_budget S.card d hd))
  unfold trialMass
  rw [show (S.card+1)*(trialWeight S.card d d*S.card.choose d)*(∑ A ∈ S.powersetCard d, F A) =
    (S.card+1)*(trialWeight S.card d d*(∑ A ∈ S.powersetCard d, F A))*S.card.choose d by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)

theorem conditioned_cost (S : Finset ℕ) (qs : List ℕ) (d a b : ℕ) (F : Finset ℕ → ℕ)
    (hs : ∀ q ∈ qs, S ⊆ Finset.range q) (hd : d < S.card)
    (hF : a*((S.card+1)*bernMass S d F) ≤ b*S.card^S.card) :
    a * total (phases qs) (fun rs => sliceTest d F (knocked S rs)) ≤
      b * total (phases qs) (fun rs => sliceTest d (fun _ => 1) (knocked S rs)) := by
  have ht := (Nat.mul_le_mul_left a (slice_cost S d F hd))
  rw [← Nat.mul_assoc a ((S.card+1)*bernMass S d F)] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ hF)
  rw [Nat.mul_left_comm a,Nat.mul_comm b, Nat.mul_assoc] at hh
  have hk := Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by omega))
  rw [mask_slice _ _ _ _ hs,mask_slice _ _ _ _ hs,Finset.sum_const,smul_eq_mul,
    Nat.mul_one,Finset.card_powersetCard,Nat.mul_left_comm a,Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ hk
end EqualRank070077

/- MaskMixture -/
namespace EqualRank070077

def maskPass (G : ℕ → Bool) (F : Finset ℕ → ℕ) (A : Finset ℕ) :=
  if G A.card then F A else 0

private theorem slice_decomp (S : Finset ℕ) (qs : List ℕ) (F : Finset ℕ → ℕ) :
    total (phases qs) (fun rs => F (knocked S rs)) =
      ∑ d ∈ Finset.range (S.card+1),
        total (phases qs) (fun rs => sliceTest d F (knocked S rs)) := by
  rw [← total_fin_swap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro rs _
  have hh : (knocked S rs).card < S.card+1 :=
    Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_left)
  simp only [sliceTest,Finset.sum_ite_eq _ _ (fun _ => F (knocked S rs)),
    Finset.mem_range,if_pos hh]

theorem mask_mixture (S : Finset ℕ) (qs : List ℕ) (a b : ℕ) (G : ℕ → Bool)
    (F : Finset ℕ → ℕ) (hs : ∀ q ∈ qs, S ⊆ Finset.range q)
    (hg : ∀ d, d ≤ S.card → G d → d < S.card)
    (hf : ∀ d, d < S.card → G d → a*((S.card+1)*bernMass S d F) ≤ b*S.card^S.card) :
    a * total (phases qs) (fun rs => maskPass G F (knocked S rs)) ≤ b * period qs := by
  have hc : period qs = total (phases qs) (fun rs => (fun _ : Finset ℕ => 1) (knocked S rs)) :=
    by rw [sum_constant,phases_count,Nat.mul_one]
  rw [hc,slice_decomp S qs (maskPass G F),slice_decomp S qs (fun _ => 1),
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  by_cases hh : G d
  · have hl := hg d (Nat.le_of_lt_succ (Finset.mem_range.mp hd)) hh
    have he : sliceTest d (maskPass G F) = sliceTest d F := by
      funext A
      unfold sliceTest maskPass
      split
      next h => rw [h,if_pos hh]
      · rfl
    rw [he]
    exact conditioned_cost S qs d a b F hs hl (hf d hl hh)
  · have he : sliceTest d (maskPass G F) = (fun _ => 0) := by
      funext A
      unfold sliceTest maskPass
      split
      next h => rw [h,if_neg hh]
      · rfl
    rw [he,sum_constant,Nat.mul_zero,Nat.mul_zero]
    exact Nat.zero_le _

theorem bern_union {α : Type} (S : Finset ℕ) (d t : ℕ) (ys : List α)
    (F : α → Finset ℕ → ℕ) (h : ∀ y ∈ ys, t * bernMass S d (F y) ≤ S.card^S.card) :
    t * bernMass S d (fun A => total ys (fun y => F y A)) ≤ ys.length * S.card^S.card := by
  have he : bernMass S d (fun A => total ys (fun y => F y A)) =
      total ys (fun y => bernMass S d (F y)) := by
    unfold bernMass
    rw [total_fin_swap]
    simp only [sum_scale]
  rw [he,← sum_scale]
  exact (sum_mono _ _ (fun _ => S.card^S.card) h).trans (sum_constant _ _).le

theorem family_mixture {α : Type} (S : Finset ℕ) (qs : List ℕ) (a t : ℕ)
    (ys : List α) (G : ℕ → Bool) (F : α → Finset ℕ → ℕ)
    (hs : ∀ q ∈ qs, S ⊆ Finset.range q)
    (hg : ∀ d, d ≤ S.card → G d → d < S.card)
    (ht : a*(S.card+1)*ys.length ≤ t) (hp : 0 < t)
    (hf : ∀ d, d < S.card → G d → ∀ y ∈ ys, t * bernMass S d (F y) ≤ S.card^S.card) :
    a * total (phases qs)
      (fun rs => maskPass G (fun A => total ys (fun y => F y A)) (knocked S rs)) ≤
      period qs := by
  apply le_trans _ (Nat.one_mul (period qs)).le
  apply mask_mixture S qs a 1 G _ hs hg
  intro d hd hgd
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.one_mul,← Nat.mul_assoc a,Nat.mul_left_comm t]
  have hu := Nat.mul_le_mul_left (a*(S.card+1)) (bern_union S d t ys F (hf d hd hgd))
  rw [← Nat.mul_assoc _ ys.length] at hu
  exact hu.trans (Nat.mul_le_mul_right _ ht)
end EqualRank070077

/- MarkedMask -/
namespace EqualRank070077

def orderedLive (ts a : List ℕ) (H : ℕ) :=
  ((List.range H).map (fun t => H-t)).filter (fun j => decide (survives ts a j = 1))

theorem ordered_nodup (ts a : List ℕ) (H : ℕ) : (orderedLive ts a H).Nodup := by
  apply List.Nodup.filter
  apply List.Nodup.map_on _ List.nodup_range
  intro x hx y hy e
  simp only [List.mem_range] at hx hy
  omega

theorem ordered_le (ts a : List ℕ) (H : ℕ) :
    (orderedLive ts a H).toFinset.card ≤ H := by
  rw [List.toFinset_card_of_nodup (ordered_nodup _ _ _)]
  exact (List.length_filter_le _ _).trans (by simp)

theorem ordered_range (ts a : List ℕ) (H q : ℕ) (hq : H < q) :
    (orderedLive ts a H).toFinset ⊆ Finset.range q := by
  intro j hj
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).1
  exact Finset.mem_range.mpr (by omega)

theorem phase_word_project (ts a : List ℕ) (d H : ℕ) :
    survivorMarks (phaseWord ts a d H) = (orderedLive ts a H).map (phaseMark ts a d) := by
  simp only [survivorMarks,phaseWord,orderedLive,List.filter_map,List.map_map,Function.comp_def,
    Nat.cast_eq_one]

theorem ordered_join (ts qs a b : List ℕ) (H : ℕ) (ha : a ∈ phases ts) (hb : b ∈ phases qs)
    (hq : ∀ q ∈ qs, H < q) :
    orderedLive (ts++qs) (a++b) H =
      (orderedLive ts a H).filter (fun j => decide (j ∉ knocked (orderedLive ts a H).toFinset b)) := by
  unfold orderedLive
  rw [List.filter_filter]
  apply List.filter_congr
  intro j hj
  have hle : j ≤ H := by
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
    omega
  rw [survives_join _ _ _ _ _ (phase_length _ _ ha),
    survives_large _ _ _ (phase_length _ _ hb) (fun q h => hle.trans_lt (hq q h))]
  by_cases hs : survives ts a j = 1 <;> by_cases he : j ∈ b <;>
    simp [knocked,hs,he,hj]

theorem phase_append_mem (ts qs a b : List ℕ) (ha : a ∈ phases ts) (hb : b ∈ phases qs) :
    a++b ∈ phases (ts++qs) := by
  induction ts generalizing a with
  | nil => simp [phases] at ha; simp [ha,hb]
  | cons t ts ih =>
    obtain ⟨r,hr,hg⟩ := List.mem_flatMap.mp ha
    obtain ⟨as,hh,rfl⟩ := List.mem_map.mp hg
    exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨as++b,ih _ hh,rfl⟩⟩

theorem mark_unmoved (ts qs a b : List ℕ) (d H j : ℕ)
    (ha : a ∈ phases ts) (hb : b ∈ phases qs)
    (hc : (ts++qs).Pairwise Nat.Coprime) (hp : ∀ q ∈ ts++qs, 0 < q)
    (hd : d ∣ period ts) (hj : j ≤ H) :
    phaseMark (ts++qs) (a++b) d j = phaseMark ts a d j := by
  have hu := (phaseCode_perm (ts++qs) H 1 (by decide) hc
    (fun q h => ⟨hp q h,Nat.coprime_one_left _⟩)).mem_iff.mpr (phase_append_mem ts qs a b ha hb)
  obtain ⟨i,_,he⟩ := List.mem_map.mp hu
  simp only [phaseCode,Nat.one_mul] at he
  have hts := (List.pairwise_append.mp hc).1
  have ht : residues ts (H+(i+1)) = a := by
    simp only [residues,List.map_append] at he
    exact List.append_inj_left he (by rw [residues,List.length_map,phase_length _ _ ha])
  have hv : d ∣ period (ts++qs) := by
    have e : period (ts++qs) = period ts * period qs := by
      clear * - ts qs
      induction ts with
      | nil => simp [period]
      | cons t ts ih => simp [period,ih,Nat.mul_assoc]
    rw [e]
    exact dvd_mul_of_dvd_left hd _
  have h₁ := phase_mark_exact (ts++qs) (i+1) H (H-j) d hc hv (by omega)
  have h₂ := phase_mark_exact ts (i+1) H (H-j) d hts hd (by omega)
  rw [he,show H-(H-j)=j by omega] at h₁
  rw [ht,show H-(H-j)=j by omega] at h₂
  exact h₁.trans h₂.symm

noncomputable def afterMask (ts a : List ℕ) (d H : ℕ) (A : Finset ℕ) :=
  ((orderedLive ts a H).filter (fun j => decide (j ∉ A))).map (phaseMark ts a d)

theorem phase_word_mask (ts qs a b : List ℕ) (d H : ℕ)
    (ha : a ∈ phases ts) (hb : b ∈ phases qs)
    (hc : (ts++qs).Pairwise Nat.Coprime) (hp : ∀ q ∈ ts++qs, 0 < q)
    (hd : d ∣ period ts) (hq : ∀ q ∈ qs, H < q) :
    survivorMarks (phaseWord (ts++qs) (a++b) d H) =
      afterMask ts a d H (knocked (orderedLive ts a H).toFinset b) := by
  rw [phase_word_project,ordered_join ts qs a b H ha hb hq]
  apply List.map_congr_left
  intro j hj
  have hj' := List.mem_toFinset.mpr (List.mem_filter.mp hj).1
  exact mark_unmoved ts qs a b d H j ha hb hc hp hd
    (Nat.le_of_lt_succ (Finset.mem_range.mp (ordered_range ts a H _ (Nat.lt_succ_self H) hj')))
end EqualRank070077

/- MarkedFamily -/
namespace EqualRank070077

theorem dict_overhead (u e M : ℕ) (hu : 3 ≤ u) (hm : M ≤ u^300) :
    u^8*(M+1)*(exactDictionary e u).length ≤ 2^(u^115) := by
  have hp : 0 < u := by omega
  have hm' : M+1 ≤ u^301 := by
    have hh : 0 < u^300 := Nat.pow_pos hp
    calc
      _ ≤ u^300*2 := by omega
      _ ≤ u^300*u := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hh : u^8*(M+1) ≤ 2^(309*u) := by
    rw [Nat.mul_comm 309,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 309)
    exact (Nat.mul_le_mul_left _ hm').trans (by rw [show u^8*u^301=u^309 by ring])
  apply le_trans (Nat.mul_le_mul hh (dict_size e u (by omega)))
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hl : u ≤ u^109 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ 616*u^109 := by omega
    _ ≤ u^6*u^109 :=
      Nat.mul_le_mul_right _ ((by decide : 616 ≤ 3^6).trans (Nat.pow_le_pow_left hu 6))
    _ = _ := by ring

noncomputable def familyBad (u e : ℕ) (E : List ℕ → List ℕ → ℕ) (z : List ℕ) :=
  min 1 (total (exactDictionary e u) (fun y => E y z))

/-- The per-target independent tail is the input. The output is a single
exceptional event covering the whole dictionary in the original phase model,
without any extra factor for the number of different deletion counts. -/
theorem marked_family (ts qs a : List ℕ) (d e u : ℕ) (G : ℕ → Bool)
    (E : List ℕ → List ℕ → ℕ)
    (hu : 3 ≤ u) (ha : a ∈ phases ts) (hc : (ts++qs).Pairwise Nat.Coprime)
    (hp : ∀ q ∈ ts++qs, 0 < q) (hd : d ∣ period ts) (hq : ∀ q ∈ qs, u^300 < q) :
    let S := (orderedLive ts a (u^300)).toFinset
    (∀ k, k ≤ S.card → G k → k < S.card) →
    (∀ k, k < S.card → G k → ∀ y, isBitWord (u^300/4) y →
      2^(u^115)*bernMass S k (fun A => E y (afterMask ts a d (u^300) A)) ≤ S.card^S.card) →
    u^8 * total (phases qs) (fun b => familyBad u e E
      (survivorMarks (phaseWord (ts++qs) (a++b) d (u^300)))) ≤
    period qs + u^8 * total (phases qs) (fun b => if G (knocked S b).card then 0 else 1) := by
  intro S hg hf
  let F := fun y A => E y (afterMask ts a d (u^300) A)
  have hh := family_mixture S qs (u^8) (2^(u^115)) (exactDictionary e u) G F
    (fun q h => ordered_range ts a _ q (hq q h)) hg
    (dict_overhead u e S.card hu (ordered_le _ _ _)) (Nat.pow_pos (by decide))
    (fun k hk hkg y hy => hf k hk hkg y ((dict_exact e u y).mp hy).2)
  apply le_trans _ (Nat.add_le_add_right hh _)
  rw [← Nat.mul_add,← sum_plus]
  apply Nat.mul_le_mul_left
  apply sum_mono
  intro b hb
  rw [phase_word_mask ts qs a b d _ ha hb hc hp hd hq]
  unfold maskPass familyBad
  by_cases h : G (knocked S b).card
  · rw [if_pos h,if_pos h,Nat.add_zero]
    exact min_le_right _ _
  · rw [if_neg h,if_neg h,Nat.zero_add]
    exact min_le_left _ _
end EqualRank070077

/- MaskMoment -/
namespace EqualRank070077

def missFactor (S : Finset ℕ) (b : List ℕ) :=
  2^(b.length - (knocked S b).card)

theorem knocked_le (S : Finset ℕ) (b : List ℕ) : (knocked S b).card ≤ b.length :=
  (Finset.card_le_card Finset.inter_subset_right).trans (List.toFinset_card_le b)

private theorem factor_step (S : Finset ℕ) (b : List ℕ) (r : ℕ) :
    missFactor S (r::b) + (if r ∈ S \ knocked S b then missFactor S b else 0) =
      2*missFactor S b := by
  by_cases h : r ∈ S \ knocked S b
  · obtain ⟨hr,hk⟩ := Finset.mem_sdiff.mp h
    have he : knocked S (r::b) = insert r (knocked S b) := by
      ext x
      by_cases ha : x=r <;> simp [knocked,ha,hr]
    rw [if_pos h,missFactor,he,Finset.card_insert_of_notMem hk,List.length_cons,
      Nat.add_sub_add_right,Nat.two_mul]
    rfl
  · have he : knocked S (r::b) = knocked S b := by
      ext x
      by_cases ha : x=r
      · subst x
        by_cases hr : r ∈ S
        · have hk : r ∈ knocked S b := by
            by_contra hx
            exact h (Finset.mem_sdiff.mpr ⟨hr,hx⟩)
          simp [knocked,hr,(Finset.mem_inter.mp hk).2]
        · simp [knocked,hr]
      simp [knocked,ha]
    have hk := knocked_le S b
    rw [if_neg h,Nat.add_zero,missFactor,he,List.length_cons,
      show b.length+1-(knocked S b).card=b.length-(knocked S b).card+1 by omega,
      pow_succ,Nat.mul_comm]
    rfl

private theorem factor_branch (S : Finset ℕ) (b : List ℕ) (q : ℕ)
    (hs : S ⊆ Finset.range q) (hq : q+16*b.length ≤ 16*S.card) :
    16 * total (List.range q) (fun r => missFactor S (r::b)) ≤
      31*q*missFactor S b := by
  have he := congrArg (total (List.range q)) (funext (factor_step S b))
  have hu : S \ knocked S b ⊆ Finset.range q := Finset.sdiff_subset.trans hs
  have hh : total (List.range q) (fun r => if r ∈ S \ knocked S b then missFactor S b else 0) =
      (S \ knocked S b).card*missFactor S b := by
    unfold total
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
      Finset.sum_ite_mem _ _ (fun _ => missFactor S b),Finset.inter_eq_right.mpr hu,
      Finset.sum_const,smul_eq_mul]
  rw [sum_plus,hh,sum_constant,List.length_range] at he
  have hk : q ≤ 16*(S \ knocked S b).card := by
    rw [Finset.card_sdiff_of_subset (show knocked S b ⊆ S from Finset.inter_subset_left)]
    have := knocked_le S b
    omega
  have hv := Nat.mul_le_mul_right (missFactor S b) hk
  rw [Nat.mul_assoc 16 _ _] at hv
  rw [show q*(2*missFactor S b)=2*(q*missFactor S b) by ring] at he
  rw [Nat.mul_assoc 31]
  omega

/-- Exponential moment of the number of ineffective deletions, including
misses AND collisions, without independence of the distinct-hit events. -/
theorem mask_moment (S : Finset ℕ) (qs : List ℕ)
    (hs : ∀ q ∈ qs, S ⊆ Finset.range q) (hq : ∀ q ∈ qs, q+16*qs.length ≤ 16*S.card) :
    16^qs.length * total (phases qs) (missFactor S) ≤ 31^qs.length * period qs := by
  induction qs with
  | nil => simp [phases,period,total,missFactor]
  | cons q qs ih =>
    have hh := ih (fun p hp => hs p (by simp [hp])) (by
      intro p hp
      have := hq p (by simp [hp])
      simp only [List.length_cons] at this
      omega)
    have he : 16*total (phases (q::qs)) (missFactor S) ≤
        31*q*total (phases qs) (missFactor S) := by
      rw [phase_sum_cons,sum_swap,← sum_scale,← sum_scale]
      apply sum_mono
      intro b hb
      apply factor_branch S b q (hs q (by simp))
      have := hq q (by simp)
      rw [phase_length _ _ hb]
      simp only [List.length_cons] at this
      omega
    rw [List.length_cons,pow_succ,Nat.mul_assoc,period]
    apply le_trans (Nat.mul_le_mul_left _ he)
    rw [Nat.mul_left_comm,pow_succ,show 31^qs.length*31*(q*period qs) =
        31*q*(31^qs.length*period qs) by ring]
    exact Nat.mul_le_mul_left _ hh
end EqualRank070077

/- MaskTail -/
namespace EqualRank070077

theorem mask_power (m K : ℕ) (hm : 64*K ≤ m) :
    2^K * (2^K * 31^m) ≤ 32^m := by
  have hd : 2*(2*31^64) ≤ 32^64 := by decide
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add 32,pow_mul,pow_mul]
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hd K)
    (Nat.pow_le_pow_left (by decide : 31 ≤ 32) n)
  rw [mul_pow,mul_pow] at h
  simpa only [Nat.mul_assoc] using h

def typical (K m d : ℕ) := decide (K ≤ d ∧ d ≤ m)

theorem mask_tail (S : Finset ℕ) (qs : List ℕ) (K : ℕ)
    (hs : ∀ q ∈ qs, S ⊆ Finset.range q) (hq : ∀ q ∈ qs, q+16*qs.length ≤ 16*S.card)
    (hm : 64*K ≤ qs.length) :
    2^K*total (phases qs)
        (fun b => if typical K qs.length (knocked S b).card then 0 else 1) ≤ period qs := by
  let F := fun b => if typical K qs.length (knocked S b).card then 0 else 1
  have he : 2^qs.length * total (phases qs) F ≤
      2^K * total (phases qs) (missFactor S) := by
    rw [← sum_scale,← sum_scale]
    apply sum_mono
    intro b hb
    have hk := knocked_le S b
    have hh := phase_length _ _ hb
    unfold F typical
    simp only [decide_eq_true_eq]
    split
    · rw [Nat.mul_zero]; exact Nat.zero_le _
    next h =>
      rw [Nat.mul_one,missFactor,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
  let m := qs.length
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 32) (n:=m))
  change 32^m * (2^K * total (phases qs) F) ≤ _
  calc
    _ = 2^K*(16^m*(2^m*total (phases qs) F)) := by
      rw [show 32^m=16^m*2^m by rw [← mul_pow]; rfl]; ring
    _ ≤ 2^K*(16^m*(2^K*total (phases qs) (missFactor S))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)
    _ = 2^K*(2^K*(16^m*total (phases qs) (missFactor S))) := by ring
    _ ≤ 2^K*(2^K*(31^m*period qs)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (mask_moment S qs hs hq))
    _ = 2^K*(2^K*31^m)*period qs := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (mask_power m K hm)
end EqualRank070077

/- SquareBand -/
namespace EqualRank070077

noncomputable def squareBand (u : ℕ) := powers (primeBand (u^300)) 2

theorem square_limits (u q : ℕ) (hq : q ∈ squareBand u) :
    u^300 < q ∧ q ≤ 4*u^300 := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact ⟨Nat.sqrt_lt'.mp ((band_member _ _).mp hp).2.1,(band_square _ _ hp).2⟩

theorem square_root_eq (u : ℕ) : Nat.sqrt (u^300) = u^150 := by
  apply le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have he := (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).trans_le (Nat.sqrt_le' _)
    rw [← pow_mul] at he
    exact (Nat.lt_irrefl _) he
  · exact Nat.le_sqrt'.mpr (by rw [← pow_mul])

theorem square_sizes (u : ℕ) (hu : 30 ≤ u) :
    64*u^146 ≤ (squareBand u).length ∧ (squareBand u).length ≤ u^150 := by
  rw [squareBand,powers,List.length_map]
  refine ⟨?_,by rw [← square_root_eq]; exact Nat.le_sqrt'.mpr (band_upper _)⟩
  rw [primeBand,Finset.length_toList,square_root_eq]
  have hup : 0 < u := by omega
  have hr : 4 ≤ u^150 := (show 4 ≤ u by omega).trans (Nat.le_pow (by decide))
  have hx : 2*u^150 ≤ u^151 := by
    rw [show u^151=u*u^150 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have he : 2*u^150 ≤ 2^(u*151) := by
    rw [pow_mul]
    exact hx.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  have h := band_size (u^150) (u*151) hr he
  have hb : Nat.sqrt (2*u^150) ≤ u^146 := by
    apply Nat.le_of_not_gt
    intro h'
    have ht := (Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)).trans_le (Nat.sqrt_le' _)
    rw [← pow_mul] at ht
    exact Nat.not_lt_of_ge (hx.trans (Nat.pow_le_pow_right hup (by decide))) ht
  apply Nat.le_of_not_gt
  intro h'
  have hp : 0 < u^146 := Nat.pow_pos hup
  have hw : (bandSet (u^150)).card + Nat.sqrt (2*u^150) + 1 ≤ 66*u^146 := by omega
  apply Nat.not_le_of_gt h
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ hw
    _ = 29898*u^147 := by ring
    _ ≤ (2*u^3)*u^147 :=
      Nat.mul_le_mul_right _ ((by decide : 29898 ≤ 2*30^3).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 3)))
    _ = 2*u^150 := by ring

theorem reversed_overlap (ts a : List ℕ) (H : ℕ) :
    survivors H ts a ≤ (orderedLive ts a H).toFinset.card+1 := by
  have hh : (liveSites H ts a).toFinset ⊆ insert 0 (orderedLive ts a H).toFinset := by
    intro x hx
    obtain ⟨hx,hy⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    have hl := List.mem_range.mp hx
    by_cases he : x = 0
    · simp [he]
    apply Finset.mem_insert.mpr
    refine Or.inr (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨?_,hy⟩))
    exact List.mem_map.mpr ⟨H-x,List.mem_range.mpr (by omega),by omega⟩
  have hd : (liveSites H ts a).Nodup := List.Nodup.filter _ List.nodup_range
  have ht := (Finset.card_le_card hh).trans (Finset.card_insert_le _ _)
  rwa [List.toFinset_card_of_nodup hd,live_length] at ht
end EqualRank070077

/- SquareBranch -/
namespace EqualRank070077

def FixedTail (ts a : List ℕ) (d u : ℕ) (E : List ℕ → List ℕ → ℕ) :=
  let S := (orderedLive ts a (u^300)).toFinset
  ∀ k, u^146 ≤ k → k ≤ u^150 → ∀ y, isBitWord (u^300/4) y →
    2^(u^115)*bernMass S k (fun A => E y (afterMask ts a d (u^300) A)) ≤ S.card^S.card

theorem square_crowd (ts a : List ℕ) (u : ℕ) (hu : 30 ≤ u)
    (hl : u^300 ≤ 2*survivors (u^300) ts a) :
    let M := (orderedLive ts a (u^300)).toFinset.card
    u^300 ≤ 3*M ∧ u^150 < M ∧ 4*u^300+16*u^150 ≤ 16*M := by
  intro M
  have hh : survivors (u^300) ts a ≤ M+1 := reversed_overlap _ _ _
  have ht : 30 ≤ u^150 := hu.trans (Nat.le_pow (by decide))
  have hm : 30*u^150 ≤ u^300 := by
    rw [show u^300=u^150*u^150 by ring]
    exact Nat.mul_le_mul_right _ ht
  omega

theorem square_branch (ts a : List ℕ) (d e u : ℕ) (E : List ℕ → List ℕ → ℕ)
    (hu : 30 ≤ u) (ha : a ∈ phases ts) (hc : (ts++squareBand u).Pairwise Nat.Coprime)
    (hp : ∀ q ∈ ts++squareBand u, 0 < q) (hd : d ∣ period ts)
    (hl : u^300 ≤ 2*survivors (u^300) ts a) (hf : FixedTail ts a d u E) :
    u^8 * total (phases (squareBand u)) (fun b => familyBad u e E
      (survivorMarks (phaseWord (ts++squareBand u) (a++b) d (u^300)))) ≤
    2*period (squareBand u) := by
  let S := (orderedLive ts a (u^300)).toFinset
  let qs := squareBand u
  obtain ⟨hm,hb⟩ := square_sizes u hu
  obtain ⟨_,hl₁,hl₂⟩ := square_crowd ts a u hu hl
  have hq : ∀ q ∈ qs, u^300 < q := fun q h => (square_limits u q h).1
  have hg : ∀ k, k ≤ S.card → typical (u^146) qs.length k → k < S.card := by
    intro k _ h
    exact ((of_decide_eq_true h).2.trans hb).trans_lt hl₁
  have he := marked_family ts qs a d e u (typical (u^146) qs.length) E
    (by omega) ha hc hp hd hq hg (fun k _ h =>
      hf k (of_decide_eq_true h).1 ((of_decide_eq_true h).2.trans hb))
  have ht := mask_tail S qs (u^146) (fun q h => ordered_range ts a _ q (hq q h)) (by
    intro q h
    exact (Nat.add_le_add (square_limits u q h).2 (Nat.mul_le_mul_left 16 hb)).trans hl₂) hm
  have hpow : u^8 ≤ 2^(u^146) := by
    apply le_trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 8)
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show u^146=u*u^145 by ring]
    exact Nat.mul_le_mul_left _ ((by omega : 8 ≤ u).trans (Nat.le_pow (by decide)))
  rw [Nat.two_mul]
  exact he.trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hpow).trans ht) _)
end EqualRank070077

/- SquareUniform -/
namespace EqualRank070077

theorem square_sparse (ps : List ℕ) (u : ℕ)
    (hu : 30 ≤ u) (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p)
    (hc : ps.Pairwise Nat.Coprime) (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let ts := powers ps 2
    u^8*total (phases ts) (fun a => sparse (u^300) (survivors (u^300) ts a)) ≤ period ts := by
  intro ts
  have he := sparse_budget ps (u^300) (u^150) (by rw [← pow_mul]) hn hp hc h₂ h₄
  have h : 1800 ≤ u^442 := by
    apply le_trans (b:=u^3) ((by decide : 1800 ≤ 30^3).trans (Nat.pow_le_pow_left hu 3))
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hh : 1800*u^150 ≤ u^592 := by
    apply le_trans (Nat.mul_le_mul_right _ h)
    rw [show u^442*u^150=u^592 by ring]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=592) (by omega : 0 < u))
  rw [← Nat.mul_assoc,show u^592*u^8=(u^300)^2 by ring]
  exact he.trans (Nat.mul_le_mul_right _ hh)

/-- An arbitrary deterministic base exception can be charged once, outside
the union over the family. Only the single-word Bernoulli estimate remains
as a probabilistic input. -/
theorem square_uniform (ps : List ℕ) (d e u : ℕ) (E : List ℕ → List ℕ → ℕ)
    (baseBad : List ℕ → ℕ) (hu : 30 ≤ u)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) (hc : ps.Pairwise Nat.Coprime)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let ts := powers ps 2
    let qs := squareBand u
    (ts++qs).Pairwise Nat.Coprime →
    d ∣ period ts →
    (∀ a ∈ phases ts, u^300 ≤ 2*survivors (u^300) ts a →
      baseBad a = 0 → FixedTail ts a d u E) →
    u^8 * total (phases (ts++qs)) (fun rs =>
      familyBad u e E (survivorMarks (phaseWord (ts++qs) rs d (u^300)))) ≤
    3*period (ts++qs) + u^8*period qs*total (phases ts) baseBad := by
  intro ts qs hct hd hf
  let F := fun rs => familyBad u e E (survivorMarks (phaseWord (ts++qs) rs d (u^300)))
  let g := fun a => sparse (u^300) (survivors (u^300) ts a)
  have hpos : ∀ q ∈ ts++qs, 0 < q := by
    intro q h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨p,hp',rfl⟩ := List.mem_map.mp h
      exact Nat.pow_pos (by have := hp p hp'; omega)
    · exact (Nat.zero_le _).trans_lt (square_limits u q h).1
  have he (a : List ℕ) (ha : a ∈ phases ts) :
      u^8*total (phases qs) (fun b => F (a++b)) ≤
        2*period qs + u^8*period qs*(g a + baseBad a) := by
    by_cases h : g a + baseBad a = 0
    · have hl : u^300 ≤ 2*survivors (u^300) ts a := by
        unfold g sparse at h
        split at h <;> omega
      rw [h,Nat.mul_zero,Nat.add_zero]
      exact square_branch ts a d e u E hu ha hct hpos hd hl (hf a ha hl (by omega))
    · have ht : total (phases qs) (fun b => F (a++b)) ≤ period qs := by
        apply le_trans (sum_mono _ _ (fun _ => 1) (fun _ _ => min_le_left _ _))
        rw [sum_constant,phases_count,Nat.mul_one]
      apply le_trans (Nat.mul_le_mul_left _ ht)
      exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
  have hv := sum_mono (phases ts) _ _ he
  rw [sum_scale,sum_plus,sum_constant,phases_count,sum_scale,sum_plus] at hv
  have hg : u^8*total (phases ts) g ≤ period ts := square_sparse ps u hu hn hp hc h₂ h₄
  rw [phase_join_sum,phase_period_join]
  apply le_trans hv
  calc
    _ = 2*(period ts*period qs) + period qs*(u^8*total (phases ts) g) +
        u^8*period qs*total (phases ts) baseBad := by ring
    _ ≤ _ := Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _) _
    _ = _ := by ring
end EqualRank070077

/- BetPowers -/
namespace EqualRank070077

theorem bet_sandwich (T c n : ℕ) :
    (T+n*c)*T^n ≤ T*(T+c)^n ∧ T*(T+c)^n ≤ T*T^n + n*c*(T+c)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ T,pow_succ (T+c)]
    constructor
    · calc
        _ ≤ (T+n*c)*T^n*(T+c) := by
          rw [show (T+n*c)*T^n*(T+c)=(T+(n+1)*c)*(T^n*T)+n*c*c*T^n by ring]
          exact Nat.le_add_right _ _
        _ ≤ _ := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (T+c) ih.1
    · calc
        _ = T*(T+c)^n*T+T*(T+c)^n*c := by ring
        _ ≤ (T*T^n+n*c*(T+c)^n)*T+T*(T+c)^n*c :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih.2) _
        _ ≤ _ := by
          rw [show T*(T^n*T)+(n+1)*c*((T+c)^n*(T+c)) =
            (T*T^n+n*c*(T+c)^n)*T+T*(T+c)^n*c+(n+1)*c*c*(T+c)^n by ring]
          exact Nat.le_add_right _ _

theorem bet_double (T c n : ℕ) (ht : 0 < T) (h : 2*n*c ≤ T) :
    (T+c)^n ≤ 2*T^n := by
  have hh := Nat.mul_le_mul_right ((T+c)^n) h
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at hh
  have he := (bet_sandwich T c n).2
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [Nat.mul_left_comm T 2]
  omega

def bet (T H x : ℕ) := (T+1)^x*T^(2*H-x)

theorem bet_linear (H t x : ℕ) (hh : 0 < H) (ht : 4 ≤ t) (hx : x ≤ 2*H) :
    H*t^2*bet (H*t) H x ≤ (H*t^2 + (t+4)*x)*(H*t)^(2*H) := by
  let T := H*t
  have hu : t*(T+1)^(2*H) ≤ (t+4)*T^(2*H) := by
    have h := (bet_sandwich T 1 (2*H)).2
    have he := bet_double T 1 (2*H) (Nat.mul_pos hh (by omega))
      (by unfold T; simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.mul_le_mul_left H ht)
    apply Nat.le_of_mul_le_mul_left _ hh
    calc
      _ = T*(T+1)^(2*H) := by unfold T; ring
      _ ≤ _ := h
      _ ≤ T*T^(2*H) + 2*H*1*(2*T^(2*H)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _
      _ = _ := by unfold T; ring
  have hv : bet T H x ≤ (T+1)^(2*H) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ T) (2*H-x)))
    rw [← pow_add,Nat.add_sub_of_le hx]
  have h := Nat.mul_le_mul_right (T^(2*H-x)) (bet_sandwich T 1 x).2
  rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc T (T^x),← pow_add,Nat.add_sub_of_le hx,
    Nat.mul_one,Nat.mul_assoc x] at h
  change T*bet T H x ≤ T*T^(2*H) + x*bet T H x at h
  calc
    _ = t*(T*bet T H x) := by unfold T; ring
    _ ≤ t*(T*T^(2*H) + x*bet T H x) := Nat.mul_le_mul_left _ h
    _ = H*t^2*T^(2*H) + x*(t*bet T H x) := by unfold T; ring
    _ ≤ H*t^2*T^(2*H) + x*((t+4)*T^(2*H)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hv).trans hu)) _
    _ = _ := by unfold T; ring
end EqualRank070077

/- BetMean -/
namespace EqualRank070077

theorem bet_mean {α : Type} (xs : List α) (x w : α → ℕ) (H t : ℕ)
    (hh : 0 < H) (ht : 4 ≤ t)
    (hx : ∀ i ∈ xs, x i ≤ 2*H)
    (hw : total xs (fun i => x i*w i) ≤ H * total xs w) :
    t^2 * total xs (fun i => bet (H*t) H (x i)*w i) ≤
      (t^2+4) * bet (H*t) H H * total xs w := by
  let T := H*t
  have hb : (t+1)*T^(2*H) ≤ t*bet T H H := by
    apply Nat.le_of_mul_le_mul_left _ hh
    have hh' := Nat.mul_le_mul_right (T^H) (bet_sandwich T 1 H).1
    rw [bet,show 2*H-H=H by omega,show 2*H=H+H by omega,pow_add]
    rw [Nat.mul_one,Nat.mul_assoc,Nat.mul_assoc T] at hh'
    rw [← Nat.mul_assoc H t]
    change _ ≤ T * _
    rw [← Nat.mul_assoc H (t+1),Nat.mul_add,Nat.mul_one]
    exact hh'
  have he := sum_mono xs _ _ (fun i hi =>
    show H*t^2*(bet T H (x i)*w i) ≤
        T^(2*H)*(H*t^2*w i + (t+4)*(x i*w i)) from by
      rw [← Nat.mul_assoc]
      apply le_trans (Nat.mul_le_mul_right _ (bet_linear H t (x i) hh ht (hx i hi)))
      change (H*t^2+(t+4)*x i)*T^(2*H)*w i ≤ _
      exact le_of_eq (by ring))
  rw [sum_scale,sum_scale,sum_plus,sum_scale,sum_scale] at he
  apply Nat.le_of_mul_le_mul_left _ hh
  rw [← Nat.mul_assoc H (t^2)]
  apply le_trans he
  calc
    _ ≤ T^(2*H)*(H*t^2*total xs w+(t+4)*(H*total xs w)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
    _ = (H*t*((t+1)*T^(2*H)) + 4*H*T^(2*H))*total xs w := by ring
    _ ≤ (H*t*(t*bet T H H) + 4*H*bet T H H)*total xs w := by
      have hl : T^(2*H) ≤ bet T H H := by
        rw [bet,← Nat.add_sub_of_le (show H ≤ 2*H by omega),pow_add,Nat.add_sub_cancel_left]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ hb)
        (Nat.mul_le_mul_left _ hl))
    _ = _ := by unfold T; ring
end EqualRank070077

/- BlockWalk -/
namespace EqualRank070077

abbrev NatLaw := (ℕ → ℕ) → ℕ

def mass (L : NatLaw) := L (fun _ => 1)

/-- All weights are integers. At each branch the remaining subtree's
total mass is the weight of that branch. No independence is assumed. -/
inductive Walk (H : ℕ) : ℕ → NatLaw → Prop where
  | endStep (w : ℕ) : Walk H 0 (fun f => w*f 0)
  | step {n : ℕ} {α : Type} (xs : List α) (x : α → ℕ) (L : α → NatLaw)
      (sub : ∀ i ∈ xs, Walk H n (L i))
      (bounded : ∀ i ∈ xs, x i ≤ 2*H)
      (mean : total xs (fun i => x i*mass (L i)) ≤ H*total xs (fun i => mass (L i))) :
      Walk H (n+1) (fun f => total xs (fun i => L i (fun y => f (x i+y))))

theorem bet_join (T H K x y : ℕ) (hx : x ≤ 2*H) (hy : y ≤ 2*K) :
    bet T (H+K) (x+y) = bet T H x * bet T K y := by
  unfold bet
  rw [show 2*(H+K)-(x+y)=2*H-x+(2*K-y) by omega,pow_add,pow_add]
  ring

theorem walk_potential (H t n : ℕ) (L : NatLaw) (hw : Walk H n L)
    (hh : 0 < H) (ht : 4 ≤ t) (a b : ℕ) (f : ℕ → ℕ)
    (hf : ∀ z ≤ 2*(H*n), a*f z ≤ b*bet (H*t) (H*n) z) :
    a*(t^2)^n*L f ≤ b*((t^2+4)*bet (H*t) H H)^n * mass L := by
  induction hw generalizing b f with
  | endStep w =>
    have h := hf 0 (by omega)
    simp only [Nat.mul_zero,bet,Nat.sub_zero,pow_zero,Nat.mul_one] at h
    simp only [mass,pow_zero,Nat.mul_one]
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left w h).trans (Nat.mul_comm _ _).le
  | @step n α xs x L sub bounded mean ih =>
    let T := H*t
    let C := (t^2+4)*bet T H H
    have he (i : α) (hi : i ∈ xs) :
        a*(t^2)^n*L i (fun y => f (x i+y)) ≤
          b*C^n*(bet T H (x i)*mass (L i)) := by
      rw [show b*C^n*(bet T H (x i)*mass (L i)) =
        (b*bet T H (x i))*C^n*mass (L i) by ring]
      apply ih i hi
      intro y hy
      rw [Nat.mul_succ,Nat.add_comm (H*n)] at hf
      have h := hf (x i+y) (by have := bounded i hi; omega)
      rw [bet_join _ _ _ _ _ (bounded i hi) hy,← Nat.mul_assoc] at h
      exact h
    have hv := sum_mono xs _ _ he
    rw [sum_scale,sum_scale] at hv
    have hm := bet_mean xs x (fun i => mass (L i)) H t hh ht bounded mean
    let V := total xs (fun i => L i (fun y => f (x i+y)))
    let W := total xs (fun i => mass (L i))
    change a*(t^2)^(n+1)*V ≤ b*C^(n+1)*W
    rw [pow_succ,pow_succ]
    calc
      _ = t^2*(a*(t^2)^n*V) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hv
      _ = b*C^n*(t^2*total xs (fun i => bet T H (x i)*mass (L i))) := by ring
      _ ≤ b*C^n*(C*W) := Nat.mul_le_mul_left _ hm
      _ = _ := by ring
end EqualRank070077

/- WalkTail -/
namespace EqualRank070077

private theorem power_ratio (T k n : ℕ) (ht : 0 < T) (hn : T*k ≤ n) :
    2^k*T^n ≤ (T+1)^n := by
  have h := (bet_sandwich T 1 T).1
  rw [Nat.mul_one,← Nat.two_mul,Nat.mul_comm 2 T,Nat.mul_assoc] at h
  have he := Nat.le_of_mul_le_mul_left h ht
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add,pow_add (T+1),pow_mul,pow_mul,← Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left he k) (Nat.pow_le_pow_left (Nat.le_succ _) r)

theorem bet_gain (T K z k : ℕ) (ht : 0 < T) (hz : z ≤ 2*K) (hk : K+T*k ≤ z) :
    2^k*bet T K K ≤ bet T K z := by
  have he := power_ratio T k (z-K) ht (by omega)
  unfold bet
  calc
    _ = (T+1)^K*(2^k*T^(z-K))*T^(2*K-z) := by
      rw [show 2*K-K=(z-K)+(2*K-z) by omega,pow_add]
      ring
    _ ≤ (T+1)^K*(T+1)^(z-K)*T^(2*K-z) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega : K ≤ z)]

theorem walk_tail (H t n k : ℕ) (L : NatLaw) (hw : Walk H n L)
    (hh : 0 < H) (ht : 4 ≤ t) (f : ℕ → ℕ)
    (hf : ∀ z, f z ≤ 1) (hz : ∀ z, z < H*n+H*t*k → f z = 0) :
    2^k*(t^2)^n*L f ≤ (t^2+4)^n * mass L := by
  let T := H*t
  have hp : 0 < T := Nat.mul_pos hh (by omega)
  have he := walk_potential H t n L hw hh ht (2^k*bet T (H*n) (H*n)) 1 f (by
    intro z h
    rw [Nat.one_mul]
    by_cases h' : z < H*n+H*t*k
    · rw [hz z h',Nat.mul_zero]; exact Nat.zero_le _
    · exact (Nat.mul_le_mul_left _ (hf z)).trans
        ((Nat.mul_one _).le.trans (bet_gain T _ z k hp h (by unfold T; omega))))
  have hb : bet T (H*n) (H*n) = (bet T H H)^n := by
    unfold bet
    rw [show 2*(H*n)-H*n=H*n by omega,show 2*H-H=H by omega,mul_pow ((T+1)^H),pow_mul (T+1) H n,pow_mul T H n]
  have hu : 0 < bet T H H := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos hp)
  rw [hb,Nat.one_mul,mul_pow (t^2+4)] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hu (n:=n))
  rw [show (bet T H H)^n*(2^k*(t^2)^n*L f) = 2^k*(bet T H H)^n*(t^2)^n*L f by ring,
    show (bet T H H)^n*((t^2+4)^n*mass L) = (t^2+4)^n*(bet T H H)^n*mass L by ring]
  exact he
end EqualRank070077

/- WalkScale -/
namespace EqualRank070077

private theorem loss_rate (u n : ℕ) (hu : 8 ≤ u) (hn : n ≤ u^120) :
    ((u^2)^2+4)^n ≤ 2^(u^117)*((u^2)^2)^n := by
  let A := (u^2)^2
  have ha : 0 < A := Nat.pow_pos (Nat.pow_pos (by omega))
  have he : (A+4)^(u^3) ≤ 2*A^(u^3) := by
    apply bet_double _ _ _ ha
    rw [show 2*u^3*4=8*u^3 by ring,show A=u*u^3 by unfold A; ring]
    exact Nat.mul_le_mul_right _ hu
  have h : (A+4)^(u^120) ≤ 2^(u^117)*A^(u^120) := by
    rw [show u^120=u^3*u^117 by ring,pow_mul (A+4),pow_mul A,← mul_pow 2]
    exact Nat.pow_le_pow_left he _
  let r := u^120-n
  have hr : n+r=u^120 := Nat.add_sub_of_le hn
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos ha (n:=r))
  change (A+4)^n*A^r ≤ 2^(u^117)*A^n*A^r
  calc
    _ ≤ (A+4)^n*(A+4)^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) r)
    _ = (A+4)^(u^120) := by rw [← pow_add,hr]
    _ ≤ _ := h
    _ = _ := by rw [Nat.mul_assoc,← pow_add,hr]

/-- An integer Azuma bound at the exact block scale: n ≤ u^120 blocks,
scores in [0,2H], conditional means at most H, excess 2H u^119.
The one-sided tail is less than 2^(-u^117), before union costs. -/
theorem block_azuma (H n u : ℕ) (L : NatLaw) (hw : Walk H n L)
    (hh : 0 < H) (hu : 8 ≤ u) (hn : n ≤ u^120) (f : ℕ → ℕ)
    (hf : ∀ z, f z ≤ 1) (hz : ∀ z, z < H*n+2*H*u^119 → f z = 0) :
    2^(u^117)*L f ≤ mass L := by
  have ht : 4 ≤ u^2 := (by omega : 4 ≤ u).trans (Nat.le_pow (by decide))
  have he := walk_tail H (u^2) n (2*u^117) L hw hh ht f hf (by
    rw [show H*u^2*(2*u^117)=2*H*u^119 by ring]; exact hz)
  have hm := he.trans (Nat.mul_le_mul_right _ (loss_rate u n hu hn))
  rw [Nat.two_mul,pow_add] at hm
  have hp : 0 < 2^(u^117)*((u^2)^2)^n :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.pow_pos (Nat.pow_pos (by omega))))
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [show 2^(u^117)*((u^2)^2)^n*(2^(u^117)*L f) =
    2^(u^117)*2^(u^117)*((u^2)^2)^n*L f by ring]
  exact hm
end EqualRank070077

/- BernoulliWord -/
namespace EqualRank070077

/-- Delete with weight k or keep with weight r, independently and in order. -/
def thin (k r : ℕ) : List ℕ → (List ℕ → ℕ) → ℕ
  | [], f => f []
  | x::xs, f => k*thin k r xs f + r*thin k r xs (fun ys => f (x::ys))

theorem thin_const (k r c : ℕ) (xs : List ℕ) :
    thin k r xs (fun _ => c) = (k+r)^xs.length*c := by
  induction xs with
  | nil => simp [thin]
  | cons x xs ih => rw [thin,ih,List.length_cons,pow_succ]; ring

private theorem insert_sum (S : Finset ℕ) (x : ℕ) (hx : x ∉ S) (F : Finset ℕ → ℕ) :
    ∑ A ∈ (insert x S).powerset, F A =
      (∑ A ∈ S.powerset, F A) + (∑ A ∈ S.powerset, F (insert x A)) := by
  have hd : Disjoint S.powerset (S.powerset.image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro A hA hi
    obtain ⟨B,_,rfl⟩ := Finset.mem_image.mp hi
    exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self _ _))
  rw [Finset.powerset_insert,Finset.sum_union hd,Finset.sum_image]
  intro A ha B hb e
  have ha' : x ∉ A := fun h => hx (Finset.mem_powerset.mp ha h)
  have hb' : x ∉ B := fun h => hx (Finset.mem_powerset.mp hb h)
  exact (Finset.erase_insert ha').symm.trans
    ((congrArg (fun s : Finset ℕ => s.erase x) e).trans (Finset.erase_insert hb'))

def maskRead (xs : List ℕ) (g : ℕ → ℕ) (A : Finset ℕ) :=
  (xs.filter (fun j => decide (j ∉ A))).map g

theorem thin_exact (xs : List ℕ) (g : ℕ → ℕ) (k r : ℕ) (hn : xs.Nodup)
    (f : List ℕ → ℕ) :
    (∑ A ∈ xs.toFinset.powerset,
      k^A.card*r^(xs.toFinset.card-A.card)*f (maskRead xs g A)) =
        thin k r (xs.map g) f := by
  induction xs generalizing f with
  | nil => simp [thin,maskRead]
  | cons x xs ih =>
    obtain ⟨hx,hd⟩ := List.nodup_cons.mp hn
    have hx' : x ∉ xs.toFinset := by simpa using hx
    rw [List.toFinset_cons,insert_sum _ _ hx',List.map_cons,thin,← ih hd,← ih hd,
      Finset.mul_sum,Finset.mul_sum,Nat.add_comm]
    apply congrArg₂ (· + ·)
    · apply Finset.sum_congr rfl
      intro A ha
      have hA : A ⊆ xs.toFinset := Finset.mem_powerset.mp ha
      have h : x ∉ A := fun h => hx' (hA h)
      have he : maskRead (x::xs) g (insert x A) = maskRead xs g A := by
        simp only [maskRead,List.filter_cons,Finset.mem_insert_self,not_true_eq_false,
          decide_false,Bool.false_eq_true,if_false]
        apply congrArg (List.map g)
        apply List.filter_congr
        intro y hy
        have hne : y ≠ x := by rintro rfl; exact hx hy
        simp [hne]
      rw [he,Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem hx',
        Nat.add_sub_add_right,pow_succ]
      ring
    · apply Finset.sum_congr rfl
      intro A ha
      have hA := Finset.mem_powerset.mp ha
      have h : x ∉ A := fun h => hx' (hA h)
      have hl := Finset.card_le_card hA
      have he : maskRead (x::xs) g A = g x :: maskRead xs g A := by
        simp [maskRead,h]
      rw [he,Finset.card_insert_of_notMem hx',
        show xs.toFinset.card+1-A.card=xs.toFinset.card-A.card+1 by omega,pow_succ]
      ring

theorem thin_mask (ts a : List ℕ) (d H k : ℕ) (f : List ℕ → ℕ) :
    let S := (orderedLive ts a H).toFinset
    bernMass S k (fun A => f (afterMask ts a d H A)) =
      thin k (S.card-k) (survivorMarks (phaseWord ts a d H)) f := by
  intro S
  rw [phase_word_project]
  exact thin_exact _ _ _ _ (ordered_nodup ts a H) f
end EqualRank070077

/- CutBlock -/
namespace EqualRank070077

structure Draw where
  out : List ℕ
  rest : List ℕ
  mult : ℕ

/-- Read up to h retained symbols, or stop at the end of the input.
All continuations start at the first unread symbol, not a fixed input slot. -/
def draw (k r : ℕ) : List ℕ → ℕ → List Draw
  | [], _ => [⟨[],[],1⟩]
  | x::xs, 0 => [⟨[],x::xs,1⟩]
  | x::xs, h+1 =>
    (draw k r xs (h+1)).map (fun b => ⟨b.out,b.rest,k*b.mult⟩) ++
    (draw k r xs h).map (fun b => ⟨x::b.out,b.rest,r*b.mult⟩)

theorem draw_spec (k r : ℕ) (xs : List ℕ) (h : ℕ) (b : Draw) (hb : b ∈ draw k r xs h) :
    (b.out++b.rest).Sublist xs ∧ b.out.length ≤ h ∧ (b.out.length=h ∨ b.rest=[]) := by
  induction xs generalizing h b with
  | nil => simp [draw] at hb; simp [hb]
  | cons x xs ih =>
    cases h with
    | zero => simp [draw] at hb; simp [hb]
    | succ h =>
      rw [draw] at hb
      rcases List.mem_append.mp hb with h'|h'
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h'
        obtain ⟨he,hl,hr⟩ := ih _ _ hc
        exact ⟨he.cons x,hl,hr⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h'
        obtain ⟨he,hl,hr⟩ := ih _ _ hc
        exact ⟨he.cons_cons x,Nat.succ_le_succ hl,hr.imp_left (congrArg Nat.succ)⟩

theorem draw_eq (k r : ℕ) (xs : List ℕ) (h : ℕ) (f : List ℕ → ℕ) :
    thin k r xs f = total (draw k r xs h) (fun b =>
      b.mult*thin k r b.rest (fun ys => f (b.out++ys))) := by
  induction xs generalizing h f with
  | nil => simp [draw,total,thin]
  | cons x xs ih =>
    cases h with
    | zero => simp [draw,total]
    | succ h =>
      rw [draw,thin,ih (h+1),ih h,← sum_scale,← sum_scale]
      simp only [total,List.map_append,List.sum_append,List.map_map,Function.comp_def,
        List.cons_append,Nat.mul_assoc]

def drawWeight (k r : ℕ) (b : Draw) := b.mult*(k+r)^b.rest.length

theorem draw_total (k r : ℕ) (xs : List ℕ) (h : ℕ) :
    total (draw k r xs h) (drawWeight k r) = (k+r)^xs.length := by
  have he := draw_eq k r xs h (fun _ => 1)
  unfold drawWeight
  simpa only [thin_const,Nat.mul_one] using he.symm

theorem thin_mono (k r : ℕ) (xs : List ℕ) (f g : List ℕ → ℕ)
    (h : ∀ ys, ys.Sublist xs → f ys ≤ g ys) :
    thin k r xs f ≤ thin k r xs g := by
  induction xs generalizing f g with
  | nil => exact h [] (List.Sublist.refl _)
  | cons x xs ih =>
    rw [thin,thin]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih _ _ (fun ys hy => h _ (hy.cons x))))
      (Nat.mul_le_mul_left _ (ih _ _ (fun ys hy => h _ (hy.cons_cons x))))
end EqualRank070077

/- BlockPlan -/
namespace EqualRank070077

/-- Deterministic certificate on the unread suffix. A valid conditional
mean budget may depend on that suffix but not on its fresh random bits. -/
inductive Plan (k r h H : ℕ) : ℕ → List ℕ → (List ℕ → ℤ) → Prop where
  | done (xs : List ℕ) (f : List ℕ → ℤ) (hz : ∀ ys, ys.Sublist xs → f ys ≤ 0) :
      Plan k r h H 0 xs f
  | step {n : ℕ} (xs : List ℕ) (f : List ℕ → ℤ) (score : Draw → ℕ)
      (tail : Draw → List ℕ → ℤ)
      (sub : ∀ b ∈ draw k r xs h, Plan k r h H n b.rest (tail b))
      (bounded : ∀ b ∈ draw k r xs h, score b ≤ 2*H)
      (mean : total (draw k r xs h) (fun b => score b * drawWeight k r b) ≤ H*(k+r)^xs.length)
      (cover : ∀ b ∈ draw k r xs h, ∀ ys, ys.Sublist b.rest →
        f (b.out++ys) ≤ (score b : ℤ) + tail b ys) :
      Plan k r h H (n+1) xs f

def Realizes (k r H n w : ℕ) (xs : List ℕ) (f : List ℕ → ℤ) (L : NatLaw) :=
  Walk H n L ∧ mass L = w*(k+r)^xs.length ∧
  ∀ (g : List ℕ → ℕ) (test : ℕ → ℕ),
    (∀ ys, ys.Sublist xs → ∀ z : ℕ, f ys ≤ z → g ys ≤ test z) →
    w*thin k r xs g ≤ L test

theorem plan_walk (k r h H n w : ℕ) (xs : List ℕ) (f : List ℕ → ℤ)
    (hp : Plan k r h H n xs f) : ∃ L, Realizes k r H n w xs f L := by
  induction hp generalizing w with
  | done xs f hz =>
    refine ⟨_,Walk.endStep (H:=H) (w*(k+r)^xs.length),Nat.mul_one _,?_⟩
    intro g test hg
    have he := thin_mono k r xs g (fun _ => test 0) (fun ys h => hg ys h 0 (hz ys h))
    rw [thin_const] at he
    exact (Nat.mul_le_mul_left _ he).trans (Nat.mul_assoc _ _ _).symm.le
  | @step n xs f score tail sub bounded mean cover ih =>
    let bs := draw k r xs h
    have he (b : Draw) : ∃ L, b ∈ bs → Realizes k r H n (w*b.mult) b.rest (tail b) L := by
      by_cases hb : b ∈ bs
      · obtain ⟨L,hL⟩ := ih b hb (w*b.mult)
        exact ⟨L,fun _ => hL⟩
      · exact ⟨fun _ => 0,fun h => (hb h).elim⟩
    let L := fun b => Classical.choose (he b)
    have hh (b : Draw) (hb : b ∈ bs) :
        Realizes k r H n (w*b.mult) b.rest (tail b) (L b) :=
      Classical.choose_spec (he b) hb
    have hm (b : Draw) (hb : b ∈ bs) : mass (L b) = w*drawWeight k r b :=
      (hh b hb).2.1.trans (Nat.mul_assoc _ _ _)
    have hw : total bs (fun b => mass (L b)) = w*(k+r)^xs.length := by
      rw [← draw_total k r xs h,← sum_scale]
      exact congrArg List.sum (List.map_congr_left hm)
    have hc : total bs (fun b => score b*mass (L b)) ≤ H*total bs (fun b => mass (L b)) := by
      rw [hw,Nat.mul_left_comm H w]
      apply le_trans _ (Nat.mul_le_mul_left w mean)
      rw [← sum_scale]
      apply sum_mono
      intro b hb
      rw [hm b hb,Nat.mul_left_comm]
    refine ⟨_,Walk.step bs score L (fun b hb => (hh b hb).1) bounded hc,hw,?_⟩
    intro g test hg
    rw [draw_eq k r xs h,← sum_scale]
    apply sum_mono
    intro b hb
    rw [← Nat.mul_assoc]
    apply (hh b hb).2.2
    intro ys hy z hz
    have hs := ((List.Sublist.refl b.out).append hy).trans (draw_spec k r xs h b hb).1
    apply hg _ hs (score b+z)
    have := cover b hb ys hy
    omega
end EqualRank070077

/- PlanTail -/
namespace EqualRank070077

def goesAboveA070077 (a : ℕ) (z : ℤ) := if (a : ℤ) ≤ z then 1 else 0

theorem plan_tail (k r h H n u : ℕ) (xs : List ℕ) (f : List ℕ → ℤ)
    (hp : Plan k r h H n xs f) (hu : 8 ≤ u) (hh : 0 < H) (hn : n ≤ u^120) :
    2^(u^117) * thin k r xs (fun ys => goesAboveA070077 (H*n+2*H*u^119) (f ys)) ≤ (k+r)^xs.length := by
  obtain ⟨L,hw,hm,he⟩ := plan_walk k r h H n 1 xs f hp
  let A := H*n+2*H*u^119
  have ht := he (fun ys => goesAboveA070077 A (f ys)) (fun z => goesAboveA070077 A z) (by
    intro ys _ z hz
    unfold goesAboveA070077
    split <;> split <;> omega)
  rw [Nat.one_mul] at ht hm
  apply le_trans (Nat.mul_le_mul_left _ ht)
  rw [← hm]
  apply block_azuma H n u L hw hh hu hn
  · intro z; unfold goesAboveA070077; split <;> decide
  · intro z hz; exact if_neg (by unfold A; omega)

theorem thin_add (k r : ℕ) (xs : List ℕ) (f g : List ℕ → ℕ) :
    thin k r xs (fun ys => f ys+g ys) = thin k r xs f + thin k r xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons x xs ih => rw [thin,thin,thin,ih,ih (fun ys => f (x::ys)) (fun ys => g (x::ys))]; ring

def Controlled (k r u : ℕ) (xs : List ℕ) (E : List ℕ → ℕ) :=
  ∃ h H n : ℕ, 0 < H ∧ n ≤ u^120 ∧ ∃ f g : List ℕ → ℤ,
    Plan k r h H n xs f ∧ Plan k r h H n xs g ∧
    ∀ ys, ys.Sublist xs → E ys ≤
      goesAboveA070077 (H*n+2*H*u^119) (f ys) + goesAboveA070077 (H*n+2*H*u^119) (g ys)

theorem control_tail (k r u : ℕ) (xs : List ℕ) (E : List ℕ → ℕ)
    (hu : 8 ≤ u) (he : Controlled k r u xs E) :
    2^(u^115)*thin k r xs E ≤ (k+r)^xs.length := by
  obtain ⟨h,H,n,hh,hn,f,g,hf,hg,he'⟩ := he
  have hp := Nat.add_le_add (plan_tail k r h H n u xs f hf hu hh hn)
    (plan_tail k r h H n u xs g hg hu hh hn)
  rw [← Nat.mul_add,← thin_add,← Nat.two_mul] at hp
  have hb : 2*2^(u^115) ≤ 2^(u^117) := by
    rw [Nat.mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have hh' : 0 < u^115 := Nat.pow_pos (by omega)
    rw [show u^117 = u^115*u^2 by ring]
    exact (by omega : u^115+1 ≤ u^115*2).trans
      (Nat.mul_le_mul_left _ ((by omega : 2 ≤ u).trans (Nat.le_pow (by decide))))
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul hb (thin_mono _ _ _ _ _ he')).trans hp

theorem fixed_of_control (ts a : List ℕ) (d u : ℕ) (E : List ℕ → List ℕ → ℕ)
    (hu : 30 ≤ u) (hl : u^300 ≤ 2*survivors (u^300) ts a) :
    let xs := survivorMarks (phaseWord ts a d (u^300))
    (∀ k, u^146 ≤ k → k ≤ u^150 → ∀ y, isBitWord (u^300/4) y →
      Controlled k (xs.length-k) u xs (E y)) → FixedTail ts a d u E := by
  intro xs hc
  let S := (orderedLive ts a (u^300)).toFinset
  have he : xs.length = S.card := by
    unfold xs S
    rw [phase_word_project,List.length_map,List.toFinset_card_of_nodup (ordered_nodup _ _ _)]
  intro k hk hk' y hy
  have ht := control_tail _ _ _ _ _ (by omega) (hc k hk hk' y hy)
  have hv := (square_crowd ts a u hu hl).2.1
  rw [he,Nat.add_sub_of_le (hk'.trans hv.le)] at ht
  rw [thin_mask]
  exact ht
end EqualRank070077

/- SignedBlock -/
namespace EqualRank070077

/-- A target bit is one precisely when this entry of the centered source
contributes. Shorter words are implicitly extended with zero contribution. -/
def dotMarks (C : ℕ → ℤ) : List ℕ → List ℕ → ℤ
  | [], _ => 0
  | _::_, [] => 0
  | b::bs, x::xs => (if b=1 then C x else 0) + dotMarks C bs xs

theorem dot_empty (C : ℕ → ℤ) (y : List ℕ) : dotMarks C y [] = 0 := by
  cases y <;> rfl

theorem dot_append (C : ℕ → ℤ) (y xs ys : List ℕ) :
    dotMarks C y (xs++ys) = dotMarks C y xs + dotMarks C (y.drop xs.length) ys := by
  induction xs generalizing y with
  | nil => simp [dot_empty]
  | cons x xs ih =>
    cases y with
    | nil => simp [dotMarks]
    | cons b bs => simp [dotMarks,ih,add_assoc]

theorem dot_neg (C : ℕ → ℤ) (y xs : List ℕ) :
    dotMarks (fun x => -C x) y xs = -dotMarks C y xs := by
  induction xs generalizing y with
  | nil => simp [dot_empty]
  | cons x xs ih =>
    cases y with
    | nil => simp [dotMarks]
    | cons b bs => simp only [dotMarks,ih]; split <;> ring

theorem dot_bound (C : ℕ → ℤ) (R : ℕ) (y xs : List ℕ) (hc : ∀ x, (C x).natAbs ≤ R) :
    (dotMarks C y xs).natAbs ≤ xs.length*R := by
  induction xs generalizing y with
  | nil => simp [dot_empty]
  | cons x xs ih =>
    cases y with
    | nil => simp [dotMarks]
    | cons b bs =>
      rw [dotMarks,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply le_trans (Int.natAbs_add_le _ _)
      exact Nat.add_le_add (by split; exact hc _; simp) (ih _)

theorem draw_suffix (k r : ℕ) (xs : List ℕ) (h : ℕ) (b : Draw) (hb : b ∈ draw k r xs h) :
    b.rest.IsSuffix xs := by
  induction xs generalizing h b with
  | nil => simp [draw] at hb; simp [hb]
  | cons x xs ih =>
    cases h with
    | zero => simp [draw] at hb; simp [hb]
    | succ h =>
      rw [draw] at hb
      rcases List.mem_append.mp hb with h'|h' <;>
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h' <;>
        exact (ih _ _ hc).trans (List.suffix_cons x xs)

def blockMoment (k r h : ℕ) (C : ℕ → ℤ) (xs y : List ℕ) :=
  zs (draw k r xs h) (fun b => dotMarks C y b.out * (drawWeight k r b : ℤ))

theorem moment_neg (k r h : ℕ) (C : ℕ → ℤ) (xs y : List ℕ) :
    blockMoment k r h (fun x => -C x) xs y = -blockMoment k r h C xs y := by
  unfold blockMoment
  simp only [dot_neg,neg_mul]
  have hz := zs_mul (draw k r xs h) (-1) (fun b => dotMarks C y b.out * (drawWeight k r b : ℤ))
  simpa only [neg_one_mul] using hz

def blockScore (C : ℕ → ℤ) (H cost : ℕ) (y : List ℕ) (b : Draw) :=
  ((H : ℤ) + dotMarks C y b.out - cost).toNat

theorem block_score (k r h R H cost : ℕ) (C : ℕ → ℤ) (xs y : List ℕ)
    (hc : ∀ x, (C x).natAbs ≤ R) (hh : h*R + cost ≤ H) (b : Draw)
    (hb : b ∈ draw k r xs h) :
    blockScore C H cost y b ≤ 2*H ∧
    (blockScore C H cost y b : ℤ) = (H : ℤ) + dotMarks C y b.out - cost := by
  have he := (dot_bound C R y b.out hc).trans
    (Nat.mul_le_mul_right _ (draw_spec k r xs h b hb).2.1)
  unfold blockScore
  omega
end EqualRank070077

/- DotPlan -/
namespace EqualRank070077

theorem block_mean (k r h R H cost : ℕ) (C : ℕ → ℤ) (xs y : List ℕ)
    (hc : ∀ x, (C x).natAbs ≤ R) (hh : h*R + cost ≤ H)
    (hm : blockMoment k r h C xs y ≤ (↑(cost*(k+r)^xs.length : ℕ) : ℤ)) :
    total (draw k r xs h) (fun b => blockScore C H cost y b * drawWeight k r b) ≤
      H*(k+r)^xs.length := by
  let bs := draw k r xs h
  let w := drawWeight k r
  let s := blockScore C H cost y
  have he (b : Draw) (hb : b ∈ bs) :
      (↑(s b*w b : ℕ) : ℤ) = H*(w b : ℤ) + dotMarks C y b.out * (w b : ℤ) - cost*(w b : ℤ) := by
    unfold s
    rw [Int.natCast_mul,(block_score k r h R H cost C xs y hc hh b hb).2]
    ring
  have hv := congrArg List.sum (List.map_congr_left he)
  change zs bs (fun b => (↑(s b*w b : ℕ) : ℤ)) =
    zs bs (fun b => H*(w b : ℤ) + dotMarks C y b.out * (w b : ℤ) - cost*(w b : ℤ)) at hv
  rw [zsNat,zs_sub,zs_add,zs_mul,zs_mul bs (cost : ℤ),zsNat] at hv
  have hw : total bs w = (k+r)^xs.length := draw_total _ _ _ _
  rw [hw,← Int.natCast_mul,← Int.natCast_mul] at hv
  change zs bs (fun b => dotMarks C y b.out * (w b : ℤ)) ≤ _ at hm
  apply Int.ofNat_le.mp
  rw [hv]
  omega

def chargedDot (C : ℕ → ℤ) (H n stash : ℕ) (y ys : List ℕ) : ℤ :=
  (↑(H*n : ℕ) : ℤ) + dotMarks C y ys - stash

structure BlockBudget (k r h H R : ℕ) (base : List ℕ) (C : ℕ → ℤ)
    (cost : List ℕ → ℕ) (stash : ℕ → List ℕ → ℕ) : Prop where
  amp : ∀ x, (C x).natAbs ≤ R
  bound : ∀ xs, xs.IsSuffix base → h*R + cost xs ≤ H
  mean : ∀ xs, xs.IsSuffix base → ∀ y,
    (blockMoment k r h C xs y).natAbs ≤ cost xs*(k+r)^xs.length
  pay : ∀ xs, xs.IsSuffix base → ∀ n, ∀ b ∈ draw k r xs h,
    cost xs + stash n b.rest ≤ stash (n+1) xs

theorem signed_plan (k r h H R : ℕ) (base : List ℕ) (C : ℕ → ℤ)
    (cost : List ℕ → ℕ) (stash : ℕ → List ℕ → ℕ)
    (hb : BlockBudget k r h H R base C cost stash)
    (n : ℕ) (xs y : List ℕ) (hs : xs.IsSuffix base) (hy : y.length ≤ n*h) :
    Plan k r h H n xs (chargedDot C H n (stash n xs) y) := by
  induction n generalizing xs y with
  | zero =>
    have he : y = [] := List.length_eq_zero_iff.mp (by omega)
    apply Plan.done
    intro ys _
    simp [chargedDot,he,dotMarks]
  | succ n ih =>
    apply Plan.step xs _ (blockScore C H (cost xs) y)
      (fun b => chargedDot C H n (stash n b.rest) (y.drop h))
    · intro b hh
      apply ih _ _ ((draw_suffix k r xs h b hh).trans hs)
      rw [List.length_drop]
      rw [Nat.succ_mul] at hy
      omega
    · intro b hh
      exact (block_score k r h R H _ C xs y hb.amp (hb.bound xs hs) b hh).1
    · apply block_mean k r h R H _ C xs y hb.amp (hb.bound xs hs)
      have := hb.mean xs hs y
      omega
    · intro b hh ys hys
      have he : dotMarks C y (b.out++ys) = dotMarks C y b.out + dotMarks C (y.drop h) ys := by
        rw [dot_append]
        rcases (draw_spec k r xs h b hh).2.2 with h'|h'
        · rw [h']
        · rw [h'] at hys
          rw [List.sublist_nil.mp hys,dot_empty,dot_empty]
      have := hb.pay xs hs n b hh
      unfold chargedDot
      rw [he,(block_score k r h R H _ C xs y hb.amp (hb.bound xs hs) b hh).2,Nat.mul_succ]
      omega
end EqualRank070077

/- DotFamily -/
namespace EqualRank070077

def dotBad (C : ℕ → ℤ) (B : ℕ) (y ys : List ℕ) :=
  if B ≤ (dotMarks C y ys).natAbs then 1 else 0

theorem dot_control (k r h H R u n B : ℕ) (xs y : List ℕ) (C : ℕ → ℤ)
    (cost : List ℕ → ℕ) (stash : ℕ → List ℕ → ℕ)
    (hb : BlockBudget k r h H R xs C cost stash)
    (hh : 0 < H) (hn : n ≤ u^120) (hy : y.length ≤ n*h)
    (ht : stash n xs + 2*H*u^119 ≤ B) :
    Controlled k r u xs (dotBad C B y) := by
  have hneg : BlockBudget k r h H R xs (fun x => -C x) cost stash := by
    refine ⟨fun x => by rw [Int.natAbs_neg]; exact hb.amp x,hb.bound,?_,hb.pay⟩
    intro zs hs z
    rw [moment_neg,Int.natAbs_neg]
    exact hb.mean zs hs z
  refine ⟨h,H,n,hh,hn,_,_,
    signed_plan _ _ _ _ _ _ _ _ _ hb n xs y (List.suffix_refl _) hy,
    signed_plan _ _ _ _ _ _ _ _ _ hneg n xs y (List.suffix_refl _) hy,?_⟩
  intro ys _
  unfold dotBad goesAboveA070077 chargedDot
  rw [dot_neg]
  split <;> split <;> split <;> omega

def DotBudget (u R H B : ℕ) (C : ℕ → ℤ) (xs : List ℕ) :=
  ∀ k, u^146 ≤ k → k ≤ u^150 →
    ∃ cost stash,
      BlockBudget k (xs.length-k) (u^180) H R xs C cost stash ∧
      stash (u^120) xs + 2*H*u^119 ≤ B

theorem fixed_dot (ts a : List ℕ) (d u R H B : ℕ) (C : ℕ → ℤ)
    (hu : 30 ≤ u) (hh : 0 < H) (hl : u^300 ≤ 2*survivors (u^300) ts a)
    (hb : DotBudget u R H B C (survivorMarks (phaseWord ts a d (u^300)))) :
    FixedTail ts a d u (dotBad C B) := by
  apply fixed_of_control ts a d u _ hu hl
  intro k hk hk' y hy
  obtain ⟨cost,stash,hd,ht⟩ := hb k hk hk'
  apply dot_control _ _ _ _ _ _ _ _ _ _ _ _ _ hd hh (Nat.le_refl _) _ ht
  rw [hy.1,show u^120*u^180=u^300 by ring]
  exact Nat.div_le_self _ _

theorem dot_family (ps : List ℕ) (d e u R H B : ℕ) (C : ℕ → ℤ)
    (baseBad : List ℕ → ℕ) (hu : 30 ≤ u) (hh : 0 < H)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) (hc : ps.Pairwise Nat.Coprime)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let ts := powers ps 2
    let qs := squareBand u
    (ts++qs).Pairwise Nat.Coprime →
    d ∣ period ts →
    (∀ a ∈ phases ts, u^300 ≤ 2*survivors (u^300) ts a →
      baseBad a = 0 → DotBudget u R H B C (survivorMarks (phaseWord ts a d (u^300)))) →
    u^8 * total (phases (ts++qs)) (fun rs =>
      familyBad u e (dotBad C B) (survivorMarks (phaseWord (ts++qs) rs d (u^300)))) ≤
    3*period (ts++qs) + u^8*period qs*total (phases ts) baseBad := by
  intro ts qs hct hd hb
  exact square_uniform ps d e u _ baseBad hu hn hp hc h₂ h₄ hct hd
    (fun a ha hl h => fixed_dot _ _ _ _ _ _ _ _ hu hh hl (hb a ha hl h))
end EqualRank070077

/- OverlapPay -/
namespace EqualRank070077

def reserve (A : List ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => A (x::xs) + reserve A xs

theorem reserve_drop (A : List ℕ → ℕ) (xs : List ℕ) (i j : ℕ) (h : i ≤ j) :
    reserve A (xs.drop j) ≤ reserve A (xs.drop i) := by
  induction xs generalizing i j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp [show i=0 by omega]
    | succ j =>
      cases i with
      | zero =>
        simpa [reserve] using (ih 0 j (by omega)).trans
          (Nat.le_add_left (reserve A (xs.drop 0)) (A (x::xs)))
      | succ i => exact ih i j (by omega)

theorem reserve_cap (A : List ℕ → ℕ) (R : ℕ) (ha : ∀ xs, A xs ≤ R)
    (xs : List ℕ) (i : ℕ) :
    reserve A xs ≤ i*R + reserve A (xs.drop i) := by
  induction xs generalizing i with
  | nil => simp [reserve]
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [reserve,Nat.succ_mul,List.drop_succ_cons]
      have := ha (x::xs)
      have := ih i
      omega

def blockCharge (A : List ℕ → ℕ) (h e : ℕ) (xs : List ℕ) :=
  e + (reserve A xs - reserve A (xs.drop (2*h)))

def blockStash (A : List ℕ → ℕ) (h e n : ℕ) (xs : List ℕ) :=
  n*e + reserve A xs + reserve A (xs.drop h)

theorem draw_credit (A : List ℕ → ℕ) (k r h i : ℕ) (xs : List ℕ)
    (b : Draw) (hb : b ∈ draw k r xs h) :
    reserve A (b.rest.drop i) ≤ reserve A (xs.drop (h+i)) := by
  rcases (draw_spec k r xs h b hb).2.2 with hh|he
  · have hl := (draw_spec k r xs h b hb).1.length_le
    obtain ⟨pre,hp⟩ := draw_suffix k r xs h b hb
    rw [← hp,List.length_append,List.length_append] at hl
    rw [← hp]
    have hd : (pre++b.rest).drop (pre.length+i) = b.rest.drop i := by
      rw [List.drop_append,List.drop_eq_nil_of_le (by omega : pre.length ≤ pre.length+i),
        Nat.add_sub_cancel_left,List.nil_append]
    rw [← hd]
    exact reserve_drop A _ _ _ (by omega)
  · simp [he,reserve]

theorem overlap_pay (A : List ℕ → ℕ) (k r h e n : ℕ) (xs : List ℕ)
    (b : Draw) (hb : b ∈ draw k r xs h) :
    blockCharge A h e xs + blockStash A h e n b.rest ≤ blockStash A h e (n+1) xs := by
  have h₁ := draw_credit A k r h 0 xs b hb
  have h₂ := draw_credit A k r h h xs b hb
  have h₃ := reserve_drop A xs 0 (2*h) (by omega)
  rw [List.drop_zero,Nat.add_zero] at h₁
  rw [← Nat.two_mul] at h₂
  rw [List.drop_zero] at h₃
  unfold blockStash blockCharge
  rw [Nat.succ_mul n]
  omega
end EqualRank070077

/- ChargeScale -/
namespace EqualRank070077

/-- The remaining single-block mean condition. A suffix is charged its first
2u^180 local-average costs, plus R u^179 for the smoothing error. -/
def MeanBound (u R : ℕ) (C : ℕ → ℤ) (A : List ℕ → ℕ) (base : List ℕ) :=
  ∀ k, u^146 ≤ k → k ≤ u^150 → ∀ xs, xs.IsSuffix base → ∀ y,
    (blockMoment k (base.length-k) (u^180) C xs y).natAbs ≤
      blockCharge A (u^180) (R*u^179) xs * (k+(base.length-k))^xs.length

theorem mean_budget (u R B : ℕ) (C : ℕ → ℤ) (A : List ℕ → ℕ) (base : List ℕ)
    (hu : 1 ≤ u) (hc : ∀ x, (C x).natAbs ≤ R) (ha : ∀ xs, A xs ≤ R)
    (hm : MeanBound u R C A base)
    (hb : 9*R*u^299 + 2*reserve A base ≤ B) :
    DotBudget u R (4*R*u^180) B C base := by
  intro k hk hq
  refine ⟨blockCharge A (u^180) (R*u^179),blockStash A (u^180) (R*u^179),
    ⟨hc,?_,hm k hk hq,?_⟩,?_⟩
  · intro xs _
    have hh := reserve_cap A R ha xs (2*u^180)
    have he := Nat.mul_le_mul_left R (Nat.pow_le_pow_right hu (by decide : 179 ≤ 180))
    rw [Nat.mul_assoc 2,Nat.mul_comm (u^180)] at hh
    unfold blockCharge
    rw [Nat.mul_comm (u^180) R,Nat.mul_assoc 4]
    omega
  · intro xs _ n b h
    exact overlap_pay A _ _ _ _ n xs b h
  · have h := reserve_drop A base 0 (u^180) (by omega)
    rw [List.drop_zero] at h
    unfold blockStash
    rw [show u^120*(R*u^179)=R*u^299 by ring,
      show 2*(4*R*u^180)*u^119=8*(R*u^299) by ring]
    rw [Nat.mul_assoc 9] at hb
    omega

theorem mean_family (ps : List ℕ) (d e u R B : ℕ) (C : ℕ → ℤ)
    (A : List ℕ → ℕ) (baseBad : List ℕ → ℕ) (hu : 30 ≤ u)
    (hr : 0 < R) (hC : ∀ x, (C x).natAbs ≤ R) (hA : ∀ xs, A xs ≤ R)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) (hc : ps.Pairwise Nat.Coprime)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let ts := powers ps 2
    let qs := squareBand u
    (ts++qs).Pairwise Nat.Coprime →
    d ∣ period ts →
    (∀ a ∈ phases ts, u^300 ≤ 2*survivors (u^300) ts a → baseBad a = 0 →
      let xs := survivorMarks (phaseWord ts a d (u^300))
      MeanBound u R C A xs ∧ 9*R*u^299 + 2*reserve A xs ≤ B) →
    u^8 * total (phases (ts++qs)) (fun rs =>
      familyBad u e (dotBad C B) (survivorMarks (phaseWord (ts++qs) rs d (u^300)))) ≤
    3*period (ts++qs) + u^8*period qs*total (phases ts) baseBad := by
  intro ts qs hct hd hb
  have hh : 0 < 4*R*u^180 := Nat.mul_pos (Nat.mul_pos (by decide) hr) (Nat.pow_pos (by omega))
  apply dot_family ps d e u R _ B C baseBad hu hh hn hp hc h₂ h₄ hct hd
  intro a ha hl hg
  obtain ⟨hm,hb'⟩ := hb a ha hl hg
  exact mean_budget u R B C A _ (by omega) hC hA hm hb'
end EqualRank070077

/- BinomialScore -/
namespace EqualRank070077

/-- Unnormalized binomial expectation; r is the retain weight. -/
def binAvg (k r : ℤ) : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => k*binAvg k r n f + r*binAvg k r n (fun j => f (j+1))

theorem bin_add (k r : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    binAvg k r n (fun j => f j + g j) = binAvg k r n f + binAvg k r n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [binAvg,binAvg,binAvg,ih,ih (fun j => f (j+1)) (fun j => g (j+1))]
    ring

theorem bin_scale (k r c : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    binAvg k r n (fun j => c*f j) = c*binAvg k r n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [binAvg,binAvg,ih,ih (fun j => f (j+1))]
    ring

theorem bin_sub (k r : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    binAvg k r n (fun j => f j - g j) = binAvg k r n f - binAvg k r n g := by
  simpa only [sub_eq_add_neg,neg_one_mul] using
    (bin_add k r n f (fun j => -1*g j)).trans
      (congrArg (binAvg k r n f + ·) (bin_scale k r (-1) n g))

theorem bin_mono (k r : ℤ) (n : ℕ) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (f g : ℕ → ℤ) (h : ∀ j, f j ≤ g j) : binAvg k r n f ≤ binAvg k r n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih =>
    rw [binAvg,binAvg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ h) hk)
      (mul_le_mul_of_nonneg_left (ih _ _ (fun j => h (j+1))) hr)

theorem bin_const (k r c : ℤ) (n : ℕ) :
    binAvg k r n (fun _ => c) = (k+r)^n*c := by
  induction n with
  | zero => simp [binAvg]
  | succ n ih => rw [binAvg,ih,pow_succ]; ring

def imbalance (k r : ℤ) (n j : ℕ) := (k+r)*j - r*n

theorem imbalance_left (k r : ℤ) (n j : ℕ) :
    imbalance k r (n+1) j = imbalance k r n j - r := by
  unfold imbalance
  rw [Int.natCast_add,Int.natCast_one]
  ring

theorem imbalance_right (k r : ℤ) (n j : ℕ) :
    imbalance k r (n+1) (j+1) = imbalance k r n j + k := by
  unfold imbalance
  simp only [Int.natCast_add,Int.natCast_one]
  ring

theorem score_shift (k r : ℤ) (n : ℕ) (f : ℕ → ℤ) :
    binAvg k r (n+1) (fun j => imbalance k r (n+1) j * f j) =
      ((n:ℤ)+1)*k*r * binAvg k r n (fun j => f (j+1)-f j) := by
  induction n generalizing f with
  | zero =>
    simp only [binAvg,imbalance,Int.natCast_zero,Int.natCast_one,Int.natCast_add]
    ring
  | succ n ih =>
    rw [binAvg]
    simp only [imbalance_right k r (n+1),imbalance_left k r (n+1),sub_mul,add_mul,bin_sub,bin_add]
    rw [ih f,ih (fun j => f (j+1))]
    simp only [bin_scale,bin_sub,binAvg,Int.natCast_add,Int.natCast_one]
    ring

theorem score_variance (k r : ℤ) (n : ℕ) :
    binAvg k r (n+1) (fun j => (imbalance k r (n+1) j)^2) =
      ((n:ℤ)+1)*k*r * (k+r)^(n+1) := by
  have hh (j : ℕ) : imbalance k r (n+1) (j+1) - imbalance k r (n+1) j = k+r := by
    rw [imbalance_right,imbalance_left]
    ring
  simp only [pow_two,score_shift k r n (imbalance k r (n+1)),hh,bin_const,pow_succ (k+r) n]
end EqualRank070077

/- BinomialSmooth -/
namespace EqualRank070077

private theorem score_point (a z v D : ℤ) (ha : a^2 ≤ D) (hv : -1 ≤ v ∧ v ≤ 1) :
    2*a*(z*v) ≤ z^2+D := by
  have hh : 0 ≤ (z-a*v)^2 := sq_nonneg _
  have he : (a*v)^2 ≤ D := by
    have ht : v = -1 ∨ v = 0 ∨ v = 1 := by omega
    rcases ht with rfl|rfl|rfl <;> simp <;> first | exact ha | exact (sq_nonneg a).trans ha
  rw [show (z-a*v)^2=z^2+(a*v)^2-2*a*(z*v) by ring] at hh
  omega

theorem bin_upper (k r L : ℤ) (n : ℕ) (f : ℕ → ℤ)
    (hk : 0 < k) (hr : 0 < r)
    (ha : (L*(k+r))^2 ≤ ((n:ℤ)+1)*k*r)
    (hf : ∀ j, -1 ≤ f j ∧ f j ≤ 1) :
    L*binAvg k r n (fun j => f (j+1)-f j) ≤ (k+r)^n := by
  let D := ((n:ℤ)+1)*k*r
  let a := L*(k+r)
  have hd : 0 < D := Int.mul_pos (Int.mul_pos (by omega) hk) hr
  have hu := bin_mono k r (n+1) hk.le hr.le _ _
    (fun j => score_point a (imbalance k r (n+1) j) (f j) D ha (hf j))
  rw [bin_scale,score_shift,bin_add,score_variance,bin_const,pow_succ] at hu
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.mul_pos (by decide : (0:ℤ) < 2) hd)
    (Int.add_pos hk hr))
  calc
    _ = 2*a*(((n:ℤ)+1)*k*r*binAvg k r n (fun j => f (j+1)-f j)) := by unfold a D; ring
    _ ≤ _ := hu
    _ = _ := by unfold D; ring

theorem bin_smooth (k r L n : ℕ) (f : ℕ → ℤ)
    (hk : 0 < k) (hr : 0 < r) (ha : (L*(k+r))^2 ≤ (n+1)*k*r)
    (hf : ∀ j, -1 ≤ f j ∧ f j ≤ 1) :
    L*(binAvg k r n (fun j => f (j+1)-f j)).natAbs ≤ (k+r)^n := by
  have hc : ((L:ℤ)*(k+r))^2 ≤ ((n:ℤ)+1)*k*r := by
    simpa only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul,Int.natCast_one] using
      Int.ofNat_le.mpr ha
  have hu := bin_upper k r L n f (by omega) (by omega) hc hf
  have hl := bin_upper k r L n (fun j => -f j) (by omega) (by omega) hc
    (fun j => by have := hf j; omega)
  have he (j : ℕ) : -f (j+1) - -f j = -1*(f (j+1)-f j) := by ring
  simp only [he,bin_scale] at hl
  rw [neg_one_mul,mul_neg] at hl
  have h : (L:ℤ)*(binAvg k r n (fun j => f (j+1)-f j)).natAbs ≤ ((k:ℤ)+r)^n := by
    by_cases hb : 0 ≤ binAvg k r n (fun j => f (j+1)-f j)
    · rwa [Int.natAbs_of_nonneg hb]
    · rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (by omega),mul_neg]
      exact hl
  exact Int.ofNat_le.mp (by simpa only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul] using h)
end EqualRank070077

/- RowSmooth -/
namespace EqualRank070077

def row (k r N i : ℕ) (f : ℕ → ℤ) :=
  (r : ℤ)*((k:ℤ)+r)^(N-1-i)*binAvg k r i f

theorem row_change (k r N i : ℕ) (f : ℕ → ℤ) (hi : i+1 < N) :
    row k r N (i+1) f - row k r N i f =
      (r:ℤ)^2*((k:ℤ)+r)^(N-1-(i+1))*binAvg k r i (fun j => f (j+1)-f j) := by
  rw [row,row,binAvg,bin_sub,show N-1-i=N-1-(i+1)+1 by omega,pow_succ]
  ring

theorem row_lip (k r N i L : ℕ) (f : ℕ → ℤ) (hi : i+1 < N)
    (hk : 0 < k) (hr : 0 < r) (ha : (L*(k+r))^2 ≤ (i+1)*k*r)
    (hf : ∀ j, -1 ≤ f j ∧ f j ≤ 1) :
    L*(row k r N (i+1) f - row k r N i f).natAbs ≤ (k+r)^N := by
  rw [row_change _ _ _ _ _ hi,Int.natAbs_mul,Int.natAbs_mul]
  simp only [← Int.natCast_add,← Int.natCast_pow,Int.natAbs_natCast]
  rw [Nat.mul_left_comm]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left r k) 2))
    (bin_smooth k r L i f hk hr ha hf))
  rw [← pow_add,← pow_add,show 2+(N-1-(i+1))+i=N by omega]

theorem smoothing_scale (u M k i : ℕ) (hu : 30 ≤ u)
    (hm : u^300 ≤ 3*M) (hm' : M ≤ u^300)
    (hk : u^146 ≤ k) (hk' : k ≤ u^150) (hi : u^171 ≤ i) :
    0 < k ∧ 0 < M-k ∧ (u^6*(k+(M-k)))^2 ≤ (i+1)*k*(M-k) := by
  have hp : 0 < u := by omega
  have hh : 30*u^150 ≤ u^300 := by
    rw [show u^300=u^150*u^150 by ring]
    exact Nat.mul_le_mul_right _ (hu.trans (Nat.le_pow (by decide)))
  have he : 0 < u^146 := Nat.pow_pos hp
  have hr : M ≤ 2*(M-k) := by omega
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : k ≤ M)]
  calc
    _ = u^12*M*M := by ring
    _ ≤ u^12*u^300*(2*(M-k)) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm') hr
    _ = 2*u^312*(M-k) := by ring
    _ ≤ u^5*u^312*(M-k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((by omega : 2 ≤ u).trans (Nat.le_pow (by decide))))
    _ = u^171*u^146*(M-k) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hk)
end EqualRank070077

/- RowExpansion -/
namespace EqualRank070077

def tape (h : ℕ) (y : List ℕ) (j : ℕ) : ℤ :=
  if j < h ∧ y[j]? = some 1 then 1 else 0

def symbol (C : ℕ → ℤ) (xs : List ℕ) (i : ℕ) := (xs[i]?.map C).getD 0

theorem tape_tail (h : ℕ) (y : List ℕ) (j : ℕ) :
    tape (h+1) y (j+1) = tape h y.tail j := by
  cases y <;> simp [tape] <;> split <;> first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm

theorem dot_cons (C : ℕ → ℤ) (x h : ℕ) (xs y : List ℕ) :
    dotMarks C y (x::xs) = tape (h+1) y 0*C x + dotMarks C y.tail xs := by
  cases y with
  | nil => simp [dotMarks,tape]
  | cons z zs =>
    by_cases hz : z=1 <;> simp [dotMarks,tape,hz]

theorem moment_step (k r h x : ℕ) (C : ℕ → ℤ) (xs y : List ℕ) :
    blockMoment k r (h+1) C (x::xs) y =
      k*blockMoment k r (h+1) C xs y +
      r*(tape (h+1) y 0*C x*((k:ℤ)+r)^xs.length + blockMoment k r h C xs y.tail) := by
  let L := draw k r xs (h+1)
  let R := draw k r xs h
  have hw : zs R (fun b => (drawWeight k r b : ℤ)) = ((k:ℤ)+r)^xs.length := by
    rw [zsNat,draw_total,Int.natCast_pow,Int.natCast_add]
  let F := fun b : Draw => dotMarks C y b.out * (drawWeight k r b : ℤ)
  let l := fun b : Draw => Draw.mk b.out b.rest (k*b.mult)
  let p := fun b : Draw => Draw.mk (x::b.out) b.rest (r*b.mult)
  have he (b : Draw) : F (l b) = k * F b := by
    simp only [F,l,drawWeight,Int.natCast_mul]
    ring
  have hf (b : Draw) : F (p b) = (r:ℤ)*(tape (h+1) y 0*C x*(drawWeight k r b : ℤ) +
      dotMarks C y.tail b.out*(drawWeight k r b : ℤ)) := by
    simp only [F,p,drawWeight,Int.natCast_mul]
    rw [dot_cons C x h]
    ring
  have ha : blockMoment k r (h+1) C (x::xs) y = zs L (fun b => F (l b)) +
      zs R (fun b => F (p b)) := by
    change zs (draw k r (x::xs) (h+1)) F = _
    rw [draw,zs,List.map_append,List.sum_append,List.map_map,List.map_map]
    rfl
  rw [ha]
  simp only [he,hf,zs_mul,zs_add,hw]
  rfl

theorem row_step (k r N i h : ℕ) (y : List ℕ) :
    row k r (N+1) (i+1) (tape (h+1) y) =
      k*row k r N i (tape (h+1) y) + r*row k r N i (tape h y.tail) := by
  unfold row
  rw [binAvg,show N+1-1-(i+1)=N-1-i by omega]
  simp only [tape_tail]
  ring

theorem moment_rows (k r h : ℕ) (C : ℕ → ℤ) (xs y : List ℕ) :
    blockMoment k r h C xs y = zs (List.range xs.length)
      (fun i => row k r xs.length i (tape h y) * symbol C xs i) := by
  induction xs generalizing h y with
  | nil => simp [blockMoment,draw,dot_empty,zs]
  | cons x xs ih =>
    cases h with
    | zero =>
      have hz : tape 0 y = (fun _ => 0) := by funext j; simp [tape]
      simp only [hz,row,bin_const,mul_zero,zero_mul,zs_one,blockMoment,draw]
      simp [zs,dot_empty]
    | succ h =>
      rw [moment_step,ih,ih,List.length_cons,List.range_succ_eq_map]
      have hz (n : ℕ) (g : ℕ → ℤ) :
          zs (0::(List.range n).map Nat.succ) g =
            g 0 + zs (List.range n) (fun i => g (i+1)) := by
        rw [zs,List.map_cons,List.sum_cons,List.map_map]; rfl
      rw [hz]
      have he (i : ℕ) : symbol C (x::xs) (i+1) = symbol C xs i := by simp [symbol]
      simp only [row_step,he,add_mul,mul_assoc,zs_add,zs_mul]
      rw [show row k r (xs.length+1) 0 (tape (h+1) y) = (r:ℤ)*((k:ℤ)+r)^(xs.length+1-1-0)*tape (h+1) y 0 by rfl,show xs.length+1-1-0=xs.length by omega,
        show symbol C (x::xs) 0=C x by simp [symbol]]
      ring
end EqualRank070077

/- RowTail -/
namespace EqualRank070077

theorem bin_finite_mono (k r : ℤ) (n : ℕ) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (f g : ℕ → ℤ) (h : ∀ j ≤ n, f j ≤ g j) : binAvg k r n f ≤ binAvg k r n g := by
  induction n generalizing f g with
  | zero => exact h 0 (by omega)
  | succ n ih =>
    rw [binAvg,binAvg]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _ (fun j hj => h j (by omega))) hk)
      (mul_le_mul_of_nonneg_left (ih _ _ (fun j hj => h (j+1) (by omega))) hr)

theorem imbalance_zero (k r : ℤ) (n : ℕ) :
    binAvg k r n (imbalance k r n) = 0 := by
  cases n with
  | zero => simp [binAvg,imbalance]
  | succ n =>
    have h := score_shift k r n (fun _ => 1)
    simpa only [mul_one,sub_self,bin_const,mul_zero] using h

theorem tape_tail_bound (k r i h : ℕ) (y : List ℕ) (hi : 2*h ≤ i) (hi' : 0 < i) :
    ((k:ℤ)+r) * binAvg k r i (tape h y) ≤ 2*k*((k:ℤ)+r)^i := by
  let Q := (k:ℤ)+r
  have he (j : ℕ) (hj : j ≤ i) :
      (i:ℤ)*Q*tape h y j ≤ 2*((i:ℤ)*k-imbalance k r i j) := by
    rw [show 2*((i:ℤ)*k-imbalance k r i j) = (2*((i:ℤ)-j))*Q by unfold imbalance Q; ring]
    unfold tape
    split
    next h' =>
      rw [mul_one]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (by unfold Q; omega)
    · rw [mul_zero]
      exact Int.mul_nonneg (by omega) (by unfold Q; omega)
  have hu := bin_finite_mono k r i (by omega) (by omega) _ _ he
  rw [bin_scale,bin_scale,bin_sub,imbalance_zero,bin_const,sub_zero] at hu
  apply Int.le_of_mul_le_mul_left _ (show 0 < (i:ℤ) by omega)
  rw [← mul_assoc]
  exact hu.trans (le_of_eq (by ring))

theorem row_bounds (k r N i h : ℕ) (y : List ℕ) (hi : i < N) :
    0 ≤ row k r N i (tape h y) ∧ (row k r N i (tape h y)).natAbs ≤ (k+r)^N := by
  have h₁ := bin_mono k r i (by omega) (by omega) (fun _ => 0) (tape h y)
    (fun j => by unfold tape; split <;> decide)
  have h₂ := bin_mono k r i (by omega) (by omega) (tape h y) (fun _ => 1)
    (fun j => by unfold tape; split <;> decide)
  rw [bin_const,mul_zero] at h₁
  rw [bin_const,mul_one] at h₂
  have hp : 0 ≤ (k:ℤ)+r := by omega
  have hr : 0 ≤ (r:ℤ)*((k:ℤ)+r)^(N-1-i) := Int.mul_nonneg (by omega) (Int.pow_nonneg hp)
  have hl : 0 ≤ row k r N i (tape h y) := Int.mul_nonneg hr h₁
  refine ⟨hl,Int.ofNat_le.mp ?_⟩
  rw [Int.natAbs_of_nonneg hl,Int.natCast_pow,Int.natCast_add,row]
  apply le_trans (Int.mul_le_mul_of_nonneg_left h₂ hr)
  rw [mul_assoc,← pow_add]
  apply le_trans (Int.mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ k+r by omega) (Int.pow_nonneg hp))
  rw [← pow_succ',show N-1-i+i+1=N by omega]

theorem row_tail (k r N i h : ℕ) (y : List ℕ) (hi : i < N) (hh : 2*h ≤ i) (hi' : 0 < i) :
    (k+r)*(row k r N i (tape h y)).natAbs ≤ 2*k*(k+r)^N := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul,Int.natAbs_of_nonneg (row_bounds _ _ _ _ _ _ hi).1]
  simp only [Int.natCast_mul,Int.natCast_pow,Int.natCast_add]
  have hp : 0 ≤ (k:ℤ)+r := by omega
  have hr : 0 ≤ (r:ℤ)*((k:ℤ)+r)^(N-1-i) := Int.mul_nonneg (by omega) (Int.pow_nonneg hp)
  rw [row,mul_left_comm]
  apply le_trans (Int.mul_le_mul_of_nonneg_left (tape_tail_bound k r i h y hh hi') hr)
  rw [mul_left_comm, mul_assoc (r:ℤ),← pow_add]
  apply Int.mul_le_mul_of_nonneg_left _ (Int.mul_nonneg (by decide) (by omega))
  apply le_trans (Int.mul_le_mul_of_nonneg_right (show (r:ℤ) ≤ k+r by omega) (Int.pow_nonneg hp))
  rw [← pow_succ',show N-1-i+i+1=N by omega]
end EqualRank070077

/- AbelShift -/
namespace EqualRank070077

theorem natabs_zs {α : Type} (xs : List α) (f : α → ℤ) :
    (zs xs f).natAbs ≤ total xs (fun i => (f i).natAbs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact (Int.natAbs_add_le (f x) (zs xs f)).trans (Nat.add_le_add_left ih _)

theorem zs_cap {α : Type} (xs : List α) (f : α → ℤ) (B : ℕ)
    (h : ∀ i ∈ xs, (f i).natAbs ≤ B) :
    (zs xs f).natAbs ≤ xs.length*B :=
  (natabs_zs xs f).trans ((sum_mono xs _ (fun _ => B) h).trans (sum_constant xs B).le)

def coeffCost (n : ℕ) (w : ℕ → ℤ) :=
  total (List.range (n-1)) (fun i => (w (i+1)-w i).natAbs)

def shifted (n : ℕ) (w a : ℕ → ℤ) (s : ℕ) :=
  zs (List.range n) (fun i => w i*a (i+s))

theorem abel_shift (n P R s : ℕ) (w a : ℕ → ℤ)
    (hw : ∀ i < n, (w i).natAbs ≤ P) (ha : ∀ i, (a i).natAbs ≤ R) :
    (shifted n w a s - shifted n w a (s+1)).natAbs ≤ (2*P+coeffCost n w)*R := by
  cases n with
  | zero => simp [shifted,zs]
  | succ n =>
    have he : shifted (n+1) w a s - shifted (n+1) w a (s+1) =
        (w 0*a s + -(w n*a (n+(s+1)))) +
          zs (List.range n) (fun i => (w (i+1)-w i)*a (i+(s+1))) := by
      have h₁ : shifted (n+1) w a s = w 0*a s +
          zs (List.range n) (fun i => w (i+1)*a (i+(s+1))) := by
        rw [shifted,List.range_succ_eq_map,zs,List.map_cons,List.sum_cons,List.map_map]
        simp only [Nat.zero_add,Function.comp_def,Nat.succ_add,Nat.add_succ,zs]
      have h₂ : shifted (n+1) w a (s+1) =
          zs (List.range n) (fun i => w i*a (i+(s+1))) + w n*a (n+(s+1)) := by
        simp only [shifted,zs,List.range_succ,List.map_append,List.sum_append,List.map_cons,
          List.map_nil,List.sum_cons,List.sum_nil,add_zero]
      rw [h₁,h₂]
      simp only [sub_mul,zs_sub]
      ring
    rw [he,Nat.add_mul,Nat.two_mul,Nat.add_mul]
    apply le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add
    · apply le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_mul]
      exact Nat.add_le_add (Nat.mul_le_mul (hw _ (by omega)) (ha _))
        (Nat.mul_le_mul (hw _ (by omega)) (ha _))
    · apply le_trans (natabs_zs _ _)
      rw [coeffCost,Nat.add_sub_cancel,Nat.mul_comm,← sum_scale]
      apply sum_mono
      intro i _
      rw [Int.natAbs_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (ha _)

theorem abel_iter (n P R s : ℕ) (w a : ℕ → ℤ)
    (hw : ∀ i < n, (w i).natAbs ≤ P) (ha : ∀ i, (a i).natAbs ≤ R) :
    (shifted n w a 0 - shifted n w a s).natAbs ≤ s*((2*P+coeffCost n w)*R) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show shifted n w a 0 - shifted n w a (s+1) =
      shifted n w a 0 - shifted n w a s + (shifted n w a s - shifted n w a (s+1)) by ring,
      Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih (abel_shift _ _ _ _ _ _ hw ha))
end EqualRank070077

/- AbelLocal -/
namespace EqualRank070077

def localCost (m : ℕ) (a : ℕ → ℤ) (i : ℕ) :=
  (zs (List.range m) (fun j => a (i+j))).natAbs

theorem abel_local (n P R m : ℕ) (w a : ℕ → ℤ)
    (hw : ∀ i < n, (w i).natAbs ≤ P) (ha : ∀ i, (a i).natAbs ≤ R) :
    m*(shifted n w a 0).natAbs ≤ P*total (List.range n) (localCost m a) +
      m*(m*((2*P+coeffCost n w)*R)) := by
  have h : (zs (List.range m) (fun s => shifted n w a 0 - shifted n w a s)).natAbs ≤
      m*(m*((2*P+coeffCost n w)*R)) := by
    apply le_trans (zs_cap _ _ (m*((2*P+coeffCost n w)*R)) (fun s hs =>
      (abel_iter _ _ _ _ _ _ hw ha).trans
        (Nat.mul_le_mul_right _ (List.mem_range.mp hs).le)))
    rw [List.length_range]
  have hg : (zs (List.range m) (shifted n w a)).natAbs ≤
      P*total (List.range n) (localCost m a) := by
    unfold shifted
    rw [zs_swap]
    simp only [zs_mul]
    apply le_trans (natabs_zs _ _)
    rw [← sum_scale]
    apply sum_mono
    intro i hi
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_right _ (hw i (List.mem_range.mp hi))
  rw [zs_sub,zs_one,List.length_range] at h
  have he := (Int.natAbs_add_le _ _).trans (Nat.add_le_add hg h)
  rw [add_sub_cancel,Int.natAbs_mul,Int.natAbs_natCast] at he
  exact he

def forwardCost (m : ℕ) (C : ℕ → ℤ) (xs : List ℕ) :=
  (zs (List.range m) (symbol C xs)).natAbs

theorem forward_bound (m R : ℕ) (C : ℕ → ℤ) (hc : ∀ x, (C x).natAbs ≤ R) (xs : List ℕ) :
    forwardCost m C xs ≤ m*R := by
  apply le_trans (zs_cap _ _ R _)
  · rw [List.length_range]
  · intro i _
    unfold symbol
    cases xs[i]? with
    | none => exact Nat.zero_le _
    | some x => exact hc x

theorem local_reserve (n m : ℕ) (C : ℕ → ℤ) (xs : List ℕ) (hn : n ≤ xs.length) :
    total (List.range n) (localCost m (symbol C xs)) + reserve (forwardCost m C) (xs.drop n) =
      reserve (forwardCost m C) xs := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have he : localCost m (symbol C xs) n = forwardCost m C (xs.drop n) := by
      unfold localCost forwardCost symbol
      simp only [List.getElem?_drop]
    have hc : reserve (forwardCost m C) (xs.drop n) =
        forwardCost m C (xs.drop n) + reserve (forwardCost m C) (xs.drop (n+1)) := by
      rw [← List.drop_drop (j:=n) (i:=1)]
      have hl : 0 < (xs.drop n).length := by rw [List.length_drop]; omega
      cases hd : xs.drop n with
      | nil => rw [hd] at hl; simp at hl
      | cons x ys => rfl
    rw [← ih (by omega),hc,List.range_succ]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_assoc,he]
end EqualRank070077

/- RowVariation -/
namespace EqualRank070077

theorem point_total (n a P : ℕ) :
    total (List.range n) (fun i => if i<a then P else 0) ≤ a*P := by
  have h : total (List.range n) (fun i => if i<a then P else 0) =
      ∑ i ∈ Finset.range n, if i ∈ Finset.range a then P else 0 := by
    unfold total
    rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    simp only [Finset.mem_range]
  rw [h,Finset.sum_ite_mem _ _ (fun _ => P),Finset.sum_const,smul_eq_mul]
  have hh : (Finset.range n ∩ Finset.range a).card ≤ (Finset.range a).card :=
    Finset.card_le_card Finset.inter_subset_right
  rw [Finset.card_range] at hh
  exact Nat.mul_le_mul_right _ hh

theorem row_variation (k M u N n h : ℕ) (y : List ℕ) (hu : 30 ≤ u)
    (hm : u^300 ≤ 3*M) (hm' : M ≤ u^300)
    (hk : u^146 ≤ k) (hk' : k ≤ u^150)
    (hn : n ≤ N) (hh : n ≤ 2*u^180) :
    let P := (k+(M-k))^N
    let w := fun i => row k (M-k) N i (tape h y)
    2*P + coeffCost n w ≤ 6*u^174*P := by
  intro P w
  let L := u^6
  have hp : 0 < u := by omega
  have hl : 0 < L := Nat.pow_pos hp
  have he : coeffCost n w ≤ u^171*(2*P) + 2*u^180*(P/L) := by
    have hv : coeffCost n w ≤ total (List.range (n-1))
        (fun i => (if i<u^171 then 2*P else 0)+P/L) := by
      apply sum_mono
      intro i hi
      have hi' := List.mem_range.mp hi
      by_cases ht : i<u^171
      · rw [if_pos ht,sub_eq_add_neg]
        apply le_trans (Int.natAbs_add_le _ _)
        rw [Int.natAbs_neg,Nat.two_mul]
        exact le_trans (Nat.add_le_add (row_bounds _ _ N (i+1) _ _ (by omega)).2
          (row_bounds _ _ N i _ _ (by omega)).2) (Nat.le_add_right _ _)
      · rw [if_neg ht,Nat.zero_add]
        obtain ⟨ha,hb,hc⟩ := smoothing_scale u M k i hu hm hm' hk hk' (by omega)
        apply (Nat.le_div_iff_mul_le hl).mpr
        rw [Nat.mul_comm]
        exact row_lip _ _ _ _ _ _ (by omega) ha hb hc
          (fun j => by unfold tape; split <;> decide)
    rw [sum_plus,sum_constant,List.length_range] at hv
    exact hv.trans (Nat.add_le_add (point_total _ _ _)
      (Nat.mul_le_mul_right _ (by omega)))
  have ht : 2*u^180*(P/L) ≤ 2*u^174*P := by
    rw [show 2*u^180*(P/L)=2*u^174*(P/L*L) by unfold L; ring]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have ha : u^171*(2*P) ≤ 2*u^174*P := by
    rw [← Nat.mul_assoc,Nat.mul_comm (u^171)]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide)))
  have hb := Nat.mul_le_mul_right P (by have := Nat.pow_pos hp (n:=174); omega : 2 ≤ 2*u^174)
  rw [show 6*u^174*P=3*(2*u^174*P) by ring]
  omega
end EqualRank070077

/- RowTruncate -/
namespace EqualRank070077

theorem symbol_bound (C : ℕ → ℤ) (R : ℕ) (xs : List ℕ)
    (hc : ∀ x, (C x).natAbs ≤ R) (i : ℕ) :
    (symbol C xs i).natAbs ≤ R := by
  unfold symbol
  cases xs[i]? with
  | none => exact Nat.zero_le _
  | some x => exact hc x

theorem row_truncate (k r N h R : ℕ) (y : List ℕ) (a : ℕ → ℤ)
    (hh : 0 < h) (hn : N ≤ k+r) (ha : ∀ i, (a i).natAbs ≤ R) :
    let w := fun i => row k r N i (tape h y)
    (shifted N w a 0).natAbs ≤ (shifted (min N (2*h)) w a 0).natAbs + 2*k*(k+r)^N*R := by
  intro w
  by_cases he : N ≤ 2*h
  · rw [Nat.min_eq_left he]; exact Nat.le_add_right _ _
  rw [Nat.min_eq_right (by omega : 2*h ≤ N)]
  let n := N-2*h
  let g := fun j => w (2*h+j)*a (2*h+j)
  have hs : shifted N w a 0 = shifted (2*h) w a 0 + zs (List.range n) g := by
    have e : List.range N = List.range (2*h) ++ (List.range n).map (fun x => 2*h+x) := by
      rw [← List.range_add,Nat.add_sub_of_le (by omega : 2*h ≤ N)]
    unfold shifted zs
    rw [e,List.map_append,List.sum_append,List.map_map]
    rfl
  rw [hs]
  apply le_trans (Int.natAbs_add_le _ _)
  apply Nat.add_le_add_left
  have hv : (k+r)*(zs (List.range n) g).natAbs ≤ n*(2*k*(k+r)^N*R) := by
    apply le_trans (Nat.mul_le_mul_left _ (natabs_zs _ _))
    rw [← sum_scale]
    apply le_trans (sum_mono _ _ (fun _ => 2*k*(k+r)^N*R) _)
    · rw [sum_constant,List.length_range]
    intro j hj
    have hl := List.mem_range.mp hj
    unfold g
    rw [Int.natAbs_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul (row_tail _ _ _ _ _ _ (by unfold n at hl; omega)
      (by omega) (by omega)) (ha _)
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k+r)
  exact hv.trans (Nat.mul_le_mul_right _ (by unfold n; omega))

theorem moment_truncate (k r h R : ℕ) (y xs : List ℕ) (C : ℕ → ℤ)
    (hh : 0 < h) (hn : xs.length ≤ k+r) (hc : ∀ x, (C x).natAbs ≤ R) :
    let w := fun i => row k r xs.length i (tape h y)
    (blockMoment k r h C xs y).natAbs ≤
      (shifted (min xs.length (2*h)) w (symbol C xs) 0).natAbs + 2*k*(k+r)^xs.length*R := by
  rw [moment_rows]
  exact row_truncate _ _ _ _ _ _ _ hh hn (symbol_bound C R xs hc)
end EqualRank070077

/- SmoothMean -/
namespace EqualRank070077

def magnify (m : ℕ) (C : ℕ → ℤ) (x : ℕ) := m*C x

theorem moment_scale (k r h m : ℕ) (C : ℕ → ℤ) (xs y : List ℕ) :
    blockMoment k r h (magnify m C) xs y = m*blockMoment k r h C xs y := by
  have he (i : ℕ) : symbol (magnify m C) xs i = m*symbol C xs i := by
    unfold symbol
    cases xs[i]? <;> simp [magnify]
  rw [moment_rows,moment_rows,← zs_mul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [he]
  ring

private theorem reserve_prefix (xs : List ℕ) (h m : ℕ) (C : ℕ → ℤ) :
    total (List.range (min xs.length (2*h))) (localCost m (symbol C xs)) =
      reserve (forwardCost m C) xs - reserve (forwardCost m C) (xs.drop (2*h)) := by
  have ht := local_reserve _ m C xs (Nat.min_le_left xs.length (2*h))
  have he : xs.drop (min xs.length (2*h)) = xs.drop (2*h) := by
    rcases le_total xs.length (2*h) with h'|h'
    · rw [Nat.min_eq_left h',List.drop_eq_nil_of_le h',List.drop_eq_nil_of_le (Nat.le_refl _)]
    · rw [Nat.min_eq_right h']
  rw [he] at ht
  omega

private theorem smooth_error (u R k P V : ℕ)
    (hu : 30 ≤ u) (hk : k ≤ u^150) (hv : V ≤ 6*u^174*P) :
    u^3*(u^3*(V*R)) + u^3*(2*k*P*R) ≤ u^3*R*u^179*P := by
  have h₁ : 6*u^177 + 2*k ≤ u^179 := by
    have ha := Nat.pow_le_pow_right (by omega : 0 < u) (by decide : 150 ≤ 177)
    have hb := Nat.mul_le_mul_right (u^177) (hu.trans (Nat.le_pow (by decide : 0 < 2)))
    rw [← pow_add,show 2+177=179 by decide] at hb
    omega
  calc
    _ ≤ u^3*(u^3*(6*u^174*P*R)) + u^3*(2*k*P*R) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ hv))) _
    _ = u^3*R*(6*u^177+2*k)*P := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)

theorem smooth_mean (u R : ℕ) (C : ℕ → ℤ) (base : List ℕ)
    (hu : 30 ≤ u) (hc : ∀ x, (C x).natAbs ≤ R)
    (hm : u^300 ≤ 3*base.length) (hm' : base.length ≤ u^300) :
    MeanBound u (u^3*R) (magnify (u^3) C) (forwardCost (u^3) C) base := by
  intro k hk hk' xs hs y
  let N := xs.length
  let r := base.length-k
  let n := min N (2*u^180)
  let w := fun i => row k r N i (tape (u^180) y)
  let P := (k+r)^N
  have hh : 0 < u^180 := Nat.pow_pos (by omega)
  have hN : N ≤ k+r := hs.length_le.trans (by unfold r; omega)
  have hw : ∀ i < n, (w i).natAbs ≤ P :=
    fun i hi => (row_bounds _ _ _ _ _ _ (hi.trans_le (Nat.min_le_left _ _))).2
  have hv : 2*P + coeffCost n w ≤ 6*u^174*P :=
    row_variation k base.length u N n _ y hu hm hm' hk hk'
      (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  have ha := abel_local n P R (u^3) w (symbol C xs) hw (symbol_bound C R xs hc)
  have he := smooth_error u R k P _ hu hk' hv
  have ht := moment_truncate k r (u^180) R y xs C hh hN hc
  rw [moment_scale,Int.natAbs_mul,Int.natAbs_natCast]
  apply le_trans (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_add]
  apply le_trans (Nat.add_le_add_right ha _)
  rw [Nat.add_assoc]
  apply le_trans (Nat.add_le_add_left he _)
  rw [blockCharge,← reserve_prefix,Nat.add_mul,Nat.add_comm,Nat.mul_comm P]
end EqualRank070077

/- SquareConcentration -/
namespace EqualRank070077

def localBad (u R B : ℕ) (C : ℕ → ℤ) (xs : List ℕ) :=
  if 9*(u^3*R)*u^299 + 2*reserve (forwardCost (u^3) C) xs ≤ u^3*B then 0 else 1

theorem dot_scale (m : ℕ) (C : ℕ → ℤ) (y xs : List ℕ) :
    dotMarks (magnify m C) y xs = m * dotMarks C y xs := by
  induction xs generalizing y with
  | nil => simp [dot_empty]
  | cons x xs ih =>
    cases y with
    | nil => simp [dotMarks]
    | cons b bs =>
      simp only [dotMarks,ih,magnify]
      split <;> ring

theorem dot_bad_scale (m B : ℕ) (C : ℕ → ℤ) (hm : 0 < m) :
    dotBad (magnify m C) (m*B) = dotBad C B := by
  funext y xs
  simp only [dotBad,dot_scale,Int.natAbs_mul,Int.natAbs_natCast,Nat.mul_le_mul_left_iff hm]

/-- Entire-family scalar-product concentration on the genuine marked
squarefree phase space. The sole error beyond 3/u^8 is the frequency of
a concrete local-average test on the base word. No tail or mean hypothesis. -/
theorem square_concentration (ps : List ℕ) (d e u R B : ℕ) (C : ℕ → ℤ)
    (hu : 30 ≤ u) (hr : 0 < R) (hC : ∀ x, (C x).natAbs ≤ R)
    (hn : ps.Nodup) (hp : ∀ p ∈ ps, 2 ≤ p) (hc : ps.Pairwise Nat.Coprime)
    (h₂ : 2 ∈ ps) (h₄ : 4 ∉ ps) :
    let ts := powers ps 2
    let qs := squareBand u
    (ts++qs).Pairwise Nat.Coprime →
    d ∣ period ts →
    u^8 * total (phases (ts++qs)) (fun rs =>
      familyBad u e (dotBad C B) (survivorMarks (phaseWord (ts++qs) rs d (u^300)))) ≤
    3*period (ts++qs) + u^8*period qs*total (phases ts)
      (fun a => localBad u R B C (survivorMarks (phaseWord ts a d (u^300)))) := by
  intro ts qs hct hd
  have hm : 0 < u^3 := Nat.pow_pos (by omega)
  rw [← dot_bad_scale (u^3) B C hm]
  have hh : ∀ x, (magnify (u^3) C x).natAbs ≤ u^3*R := by
    intro x
    rw [magnify,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (hC x)
  apply mean_family ps d e u _ _ _ (forwardCost (u^3) C) _ hu
    (Nat.mul_pos hm hr) hh (forward_bound _ _ _ hC) hn hp hc h₂ h₄ hct hd
  intro a ha hl hb
  constructor
  · apply smooth_mean u R C _ hu hC
    · rw [phase_word_project,List.length_map,← List.toFinset_card_of_nodup (ordered_nodup _ _ _)]
      exact (square_crowd ts a u hu hl).1
    · rw [phase_word_project,List.length_map,← List.toFinset_card_of_nodup (ordered_nodup _ _ _)]
      exact ordered_le _ _ _
  · unfold localBad at hb
    split at hb
    · assumption
    · contradiction
end EqualRank070077

/- ReserveEdit -/
namespace EqualRank070077

theorem fwd_eq (m : ℕ) (C : ℕ → ℤ) (xs : List ℕ) :
    forwardCost m C xs = (zs (xs.take m) C).natAbs := by
  have h : zs (List.range m) (symbol C xs) = zs (xs.take m) C := by
    induction m with
    | zero => simp [zs]
    | succ m ih =>
      unfold zs at *
      rw [List.range_succ,List.take_add_one,List.map_append,List.sum_append,ih,
        List.map_append,List.sum_append]
      unfold symbol
      cases hx : xs[m]? <;> simp [hx]
  exact congrArg Int.natAbs h

theorem zs_append_eq {α : Type} (xs ys : List α) (f : α → ℤ) :
    zs (xs++ys) f = zs xs f + zs ys f := by simp [zs]

theorem fwd_erase (m R x : ℕ) (C : ℕ → ℤ) (hc : ∀ j, (C j).natAbs ≤ R)
    (pre ys : List ℕ) :
    forwardCost m C (pre++ys) ≤ forwardCost m C (pre++x::ys) + 2*R := by
  rw [fwd_eq,fwd_eq,List.take_append,List.take_append,zs_append_eq,zs_append_eq]
  cases m-pre.length with
  | zero => simp
  | succ i =>
    rw [List.take_succ_cons,List.take_add_one (l:=ys),zs_append_eq]
    have he : (zs (ys[i]?.toList) C).natAbs ≤ R := by
      cases ys[i]? <;> simp [zs,hc]
    have hh : zs (x::ys.take i) C = C x + zs (ys.take i) C := rfl
    rw [hh]
    have := hc x
    omega

theorem reserve_erase (m R x : ℕ) (C : ℕ → ℤ) (hc : ∀ j, (C j).natAbs ≤ R)
    (pre ys : List ℕ) :
    let W := forwardCost m C
    reserve W (pre++ys) ≤ reserve W (pre++x::ys) + min m pre.length*(2*R) := by
  intro W
  induction pre with
  | nil => simp [reserve]
  | cons p ps ih =>
    rw [List.cons_append,List.cons_append,reserve,reserve,List.length_cons]
    by_cases h : m ≤ ps.length
    · have he : W (p::(ps++ys)) = W (p::(ps++x::ys)) := by
        change forwardCost m C ((p::ps)++ys) = forwardCost m C ((p::ps)++x::ys)
        have hl : m ≤ (p::ps).length := by simp; omega
        rw [fwd_eq,fwd_eq,List.take_append_of_le_length hl,List.take_append_of_le_length hl]
      rw [he,Nat.min_eq_left (by omega : m ≤ ps.length+1)]
      rw [Nat.min_eq_left h] at ih
      omega
    · have he : W (p::(ps++ys)) ≤ W (p::(ps++x::ys)) + 2*R :=
        fwd_erase m R x C hc (p::ps) ys
      rw [Nat.min_eq_right (by omega : ps.length+1 ≤ m),Nat.succ_mul] 
      rw [Nat.min_eq_right (by omega : ps.length ≤ m)] at ih
      omega

theorem reserve_edit (m R : ℕ) (C : ℕ → ℤ) (hc : ∀ j, (C j).natAbs ≤ R)
    (xs ys : List ℕ) (hs : xs.Sublist ys) (pre : List ℕ) :
    let W := forwardCost m C
    reserve W (pre++xs) ≤ reserve W (pre++ys) + (ys.length-xs.length)*(m*(2*R)) := by
  intro W
  induction hs generalizing pre with
  | slnil => simp
  | @cons xs ys x hs ih =>
    have he : reserve W (pre++ys) ≤ reserve W (pre++x::ys) + m*(2*R) :=
      (reserve_erase m R x C hc pre ys).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) _)
    have := hs.length_le
    rw [List.length_cons,show ys.length+1-xs.length=ys.length-xs.length+1 by omega,Nat.succ_mul]
    exact (ih pre).trans (by omega)
  | @cons_cons xs ys x hs ih =>
    simpa using ih (pre++[x])
end EqualRank070077

/- MarkRun -/
namespace EqualRank070077
open scoped Classical

noncomputable def marks (P : ℕ → Prop) (d x H : ℕ) :=
  survivorMarks (markedWord P d H x)

theorem marks_zero (P : ℕ → Prop) (d x : ℕ) : marks P d x 0 = [] := by
  simp [marks,survivorMarks,markedWord]

theorem marks_length (P : ℕ → Prop) (d x H : ℕ) : (marks P d x H).length ≤ H := by
  unfold marks survivorMarks
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [markedWord])

theorem marks_add (P : ℕ → Prop) (d x H K : ℕ) :
    marks P d x (H+K) = marks P d x H ++ marks P d (x+H) K := by
  have he (j : ℕ) : H+j+x = j+(x+H) := by omega
  unfold marks survivorMarks markedWord
  rw [List.range_add,List.map_append,List.map_map,List.filter_append,List.map_append]
  simp only [Function.comp_def,he]

theorem marks_one (P : ℕ → Prop) (d x : ℕ) :
    marks P d x 1 = if P x then [hit d x] else [] := by
  by_cases h : P x <;> simp [marks,survivorMarks,markedWord,flag,h,List.range_succ]

theorem marks_take (P : ℕ → Prop) (d x H j : ℕ) :
    ∃ K, (marks P d x H).take j = marks P d x K := by
  induction H with
  | zero => exact ⟨0,by simp [marks_zero]⟩
  | succ H ih =>
    by_cases hj : j ≤ (marks P d x H).length
    · rw [marks_add,List.take_append_of_le_length hj]; exact ih
    · refine ⟨H+1,List.take_of_length_le ?_⟩
      rw [marks_add,List.length_append]
      have := marks_length P d (x+H) 1
      omega

def ZeroPeriod (P : ℕ → Prop) (d T : ℕ) (C : ℕ → ℤ) :=
  ∀ x, zs (marks P d x T) C = 0

theorem marks_bounded (P : ℕ → Prop) (d T R H x : ℕ) (C : ℕ → ℤ)
    (ht : 0 < T) (hc : ∀ j, (C j).natAbs ≤ R) (hp : ZeroPeriod P d T C) :
    (zs (marks P d x H) C).natAbs ≤ T*R := by
  induction H using Nat.strong_induction_on generalizing x with
  | h H ih =>
    by_cases h : H ≤ T
    · exact (zs_cap _ _ R (fun j _ => hc j)).trans
        (Nat.mul_le_mul_right _ ((marks_length _ _ _ _).trans h))
    · have he : marks P d x H = marks P d x T ++ marks P d (x+T) (H-T) :=
        by rw [← marks_add,Nat.add_sub_of_le (by omega)]
      rw [he,zs_append_eq,hp x,zero_add]
      exact ih _ (by omega) _

theorem marks_reserve (P : ℕ → Prop) (d T R H x m : ℕ) (C : ℕ → ℤ)
    (ht : 0 < T) (hc : ∀ j, (C j).natAbs ≤ R) (hp : ZeroPeriod P d T C) :
    reserve (forwardCost m C) (marks P d x H) ≤ H*(T*R) := by
  induction H generalizing x with
  | zero => simp [marks_zero,reserve]
  | succ H ih =>
    obtain ⟨K,hK⟩ := marks_take P d x (H+1) m
    have he : forwardCost m C (marks P d x (H+1)) ≤ T*R := by
      rw [fwd_eq,hK]
      exact marks_bounded _ _ _ _ _ _ _ ht hc hp
    rw [Nat.add_comm H,marks_add,marks_one] at he ⊢
    rw [Nat.add_comm 1 H,Nat.succ_mul]
    by_cases h : P x <;> simp only [h,if_true,if_false] at he ⊢
    · simp only [List.cons_append,List.nil_append,reserve] at he ⊢
      exact (Nat.add_le_add he (ih (x+1))).trans (Nat.add_comm _ _).le
    · exact (ih _).trans (Nat.le_add_right _ _)
end EqualRank070077

/- RunEdit -/
namespace EqualRank070077
open scoped Classical

theorem marks_subset (P Q : ℕ → Prop) (d x H : ℕ) (hx : 0 < x)
    (h : ∀ j, 0 < j → P j → Q j) :
    (marks P d x H).Sublist (marks Q d x H) := by
  induction H generalizing x with
  | zero => simp [marks_zero]
  | succ H ih =>
    rw [Nat.add_comm H,marks_add,marks_add Q,marks_one,marks_one]
    have hh := ih (x+1) (by omega)
    by_cases hp : P x
    · rw [if_pos hp,if_pos (h x hx hp)]
      exact hh.append_left _
    rw [if_neg hp]
    split
    · exact hh.cons _
    · exact hh

theorem run_loss (P : ℕ → Prop) (r d D H x : ℕ) (hr : 2 ≤ r) (hx : 0 < x)
    (h : ∀ j, 0 < j → PowerFree r j → P j) :
    (marks (finiteFree (cubeBase D) r) d x H).length ≤
      (marks P d x H).length + wordLoss r D H x := by
  unfold marks wordLoss
  rw [survivor_marks_length,survivor_marks_length,inWindow_total,inWindow_total,← sum_plus]
  apply sum_mono
  intro i _
  split
  next hyes =>
    split
    · omega
    next hno =>
      have hnot : ¬PowerFree r (i+x) := fun g => hno (h _ (by omega) g)
      have hl : SieveLaw Nat.Prime (PowerFree r) r :=
        fun y hy => ⟨fun hu => hu.2,fun hu => ⟨hy,hu⟩⟩
      have hu := flag_cost Nat.Prime _ (cubeBase D) r D (i+x) (by omega) (by omega)
        (primeModel_good Nat.Prime D D (Nat.le_refl _)) hl
      rw [flag,flag,if_neg hnot,if_pos hyes] at hu
      omega
  · exact Nat.zero_le _

theorem reserve_loss (ps : List ℕ) (r d D T H x m R : ℕ) (C : ℕ → ℤ)
    (hr : 2 ≤ r) (hx : 0 < x) (ht : 0 < T) (hc : ∀ j, (C j).natAbs ≤ R)
    (hp : ZeroPeriod (finiteFree (cubeBase D) r) d T C)
    (hg : GoodList Nat.Prime ps D) :
    reserve (forwardCost m C) (marks (finiteFree ps r) d x H) ≤
      H*(T*R) + m*(2*R)*wordLoss r D H x := by
  have hs := marks_subset (finiteFree ps r) (finiteFree (cubeBase D) r) d x H hx (by
    intro j _ h q hq
    exact h q (hg.2 q ((primeModel_good Nat.Prime D D (Nat.le_refl _)).1 q hq)
      (Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hq).1))))
  have he := run_loss (finiteFree ps r) r d D H x hr hx
    (fun _ _ h p hh => h.2 p (hg.1 _ hh))
  have hu := reserve_edit m R C hc _ _ hs []
  simp only [List.nil_append] at hu
  apply le_trans hu
  rw [Nat.mul_comm (m*(2*R))]
  exact Nat.add_le_add (marks_reserve _ _ _ _ _ _ _ _ ht hc hp)
    (Nat.mul_le_mul_right _ (by omega))
end EqualRank070077

/- ReserveRate -/
namespace EqualRank070077

private theorem reserve_limit (u T z R B w A : ℕ) (hz : 0 < z) (hu : z ≤ u)
    (ht : z*T ≤ u^3) (hb : 15*R*u^300 ≤ z*B)
    (hw : z*w ≤ u^300) (ha : A ≤ u^300*(T*R) + u^3*(2*R)*w) :
    9*(u^3*R)*u^299 + 2*A ≤ u^3*B := by
  apply Nat.le_of_mul_le_mul_left _ hz
  calc
    _ ≤ z*(9*(u^3*R)*u^299 + 2*(u^300*(T*R) + u^3*(2*R)*w)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) _)
    _ = 9*(u^3*R)*u^299*z + (2*u^300*R*(z*T) + 4*u^3*R*(z*w)) := by ring
    _ ≤ 9*(u^3*R)*u^299*u + (2*u^300*R*u^3 + 4*u^3*R*u^300) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hu)
          (Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ hw))
    _ = u^3*(15*R*u^300) := by ring
    _ ≤ u^3*(z*B) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

theorem prime_crt_data (ps : List ℕ) (r D : ℕ) (hn : ps.Nodup)
    (hg : GoodList Nat.Prime ps D) :
    (powers ps r).Pairwise Nat.Coprime ∧
    ∀ q ∈ powers ps r, 0 < q ∧ Nat.Coprime 1 q := by
  have hc : ps.Pairwise Nat.Coprime :=
    List.Pairwise.imp_of_mem (fun hx hy h => (Nat.coprime_primes (hg.1 _ hx) (hg.1 _ hy)).mpr h) hn
  refine ⟨List.Pairwise.map _ (fun _ _ h => h.pow r r) hc,?_⟩
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact ⟨Nat.pow_pos (hg.1 p hp).pos,Nat.coprime_one_left _⟩

theorem reserve_bad_rate (ps : List ℕ) (d D T z u R B : ℕ) (C : ℕ → ℤ)
    (hz : 0 < z) (hu : z ≤ u) (hD : z^2 ≤ D) (ht : 0 < T) (ht' : z*T ≤ u^3)
    (hb : 15*R*u^300 ≤ z*B) (hd : Squarefree d) (hdD : d ≤ D)
    (hc : ∀ j, (C j).natAbs ≤ R) (hp : ZeroPeriod (finiteFree (cubeBase D) 2) d T C)
    (hg : GoodList Nat.Prime ps D) (hn : ps.Nodup) :
    let qs := powers ps 2
    z*total (phases qs) (fun a =>
      localBad u R B C (survivorMarks (phaseWord qs a d (u^300)))) ≤ 2*period qs := by
  intro qs
  let H := u^300
  let M := period qs
  let F := fun a => localBad u R B C (survivorMarks (phaseWord qs a d H))
  have hH : 0 < H := Nat.pow_pos (hz.trans_le hu)
  obtain ⟨hct,hq⟩ := prime_crt_data ps 2 D hn hg
  have hM : 0 < M := period_positive qs (fun q h => (hq q h).1)
  have hm := mark_period ps 2 d D (by decide) hg hd hdD
  have hf (i : ℕ) : H*F (phaseCode qs H 1 i) ≤ z*wordLoss 2 D H (i+1) := by
    by_cases hw : z*wordLoss 2 D H (i+1) ≤ H
    · have hl := reserve_loss ps 2 d D T H (i+1) (u^3) R C (by decide) (by omega) ht hc hp hg
      have hh := reserve_limit u T z R B _ _ hz hu ht' hb hw hl
      unfold marks at hh
      unfold F phaseCode
      rw [Nat.one_mul,← phase_word_exact ps 2 d H (i+1) hct hm,localBad,if_pos hh,Nat.mul_zero]
      exact Nat.zero_le _
    · unfold F localBad
      split <;> omega
  have hv := sum_mono (List.range (H*M)) _ _ (fun i _ => hf i)
  rw [sum_scale,sum_scale] at hv
  have he := hv.trans (Nat.mul_le_mul_left z (word_loss_total 2 H (H*M) D (by decide)
    ((Nat.pow_pos hz).trans_le hD)))
  rw [show 2-1=1 by decide,pow_one] at he
  change H*progressSum qs H 1 (H*M) F ≤ z*(H*((H+H*M)/D)) at he
  rw [complete_periods _ _ _ _ hct hq,Nat.mul_left_comm z] at he
  have hs := Nat.le_of_mul_le_mul_left he hH
  apply Nat.le_of_mul_le_mul_left _ hH
  change H*(z*total (phases qs) F) ≤ H*(2*M)
  rw [Nat.mul_left_comm H z]
  calc
    _ ≤ z*(z*((H+H*M)/D)) := Nat.mul_le_mul_left _ hs
    _ = ((H+H*M)/D)*z^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hD
    _ ≤ _ := Nat.div_mul_le_self _ _
    _ ≤ H*M+H*M := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hM) _
    _ = _ := by ring
end EqualRank070077

/- MarkCenter -/
namespace EqualRank070077
open scoped Classical

def tally (xs : List ℕ) := total xs (fun i => if i=1 then 1 else 0)

def drift (R A i : ℕ) : ℤ := (if i=1 then (R : ℤ) else 0) - A

theorem tally_le (xs : List ℕ) : tally xs ≤ xs.length := by
  apply le_trans (sum_mono _ _ (fun _ => 1) (fun _ _ => by split <;> decide))
  rw [sum_constant,Nat.mul_one]

theorem drift_bound (R A i : ℕ) (ha : A ≤ R) : (drift R A i).natAbs ≤ R := by
  unfold drift
  split <;> omega

theorem drift_sum (R A : ℕ) (xs : List ℕ) :
    zs xs (drift R A) = (R : ℤ)*tally xs - (xs.length : ℤ)*A := by
  have he (i : ℕ) : drift R A i = (R : ℤ)*(↑(if i=1 then 1 else 0 : ℕ) : ℤ)-A := by
    by_cases h : i=1 <;> simp [h,drift]
  rw [show drift R A = _ from funext he,zs_sub,zs_mul,zsNat,zs_one]
  rfl

noncomputable def rootWord (r d : ℕ) :=
  marks (finiteFree (cubeBase d) r) d 1 (period (powers (cubeBase d) r))

noncomputable def center (r d : ℕ) := drift (rootWord r d).length (tally (rootWord r d))

theorem center_amp (r d j : ℕ) : (center r d j).natAbs ≤ (rootWord r d).length :=
  drift_bound _ _ j (tally_le _)

theorem center_zero (r d : ℕ) : zs (rootWord r d) (center r d) = 0 := by
  rw [center,drift_sum,sub_self]

theorem center_pos (r d : ℕ) (hr : 2 ≤ r) : 0 < (rootWord r d).length := by
  let ps := cubeBase d
  let T := period (powers ps r)
  have hg := primeModel_good Nat.Prime d d (Nat.le_refl _)
  have ht : 0 < T := by
    apply period_positive
    intro q h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact Nat.pow_pos (hg.1 p hp).pos
  have he : finiteFree ps r 1 := by
    intro p hp h
    have := (hg.1 p hp).two_le.trans (Nat.le_pow (by omega : 0 < r))
    have := Nat.le_of_dvd (by decide : 0 < 1) h
    omega
  change 0 < (marks (finiteFree ps r) d 1 T).length
  obtain ⟨K,hK⟩ := Nat.exists_eq_add_of_le ht
  rw [hK,marks_add,marks_one,if_pos he]
  simp

noncomputable def pointPay (qs : List ℕ) (d : ℕ) (C : ℕ → ℤ) (rs : List ℕ) :=
  (survives qs rs 1 : ℤ) * C (phaseMark qs rs d 1)

theorem point_period (ps : List ℕ) (r d x : ℕ) (C : ℕ → ℤ)
    (hc : (powers ps r).Pairwise Nat.Coprime)
    (hq : ∀ q ∈ powers ps r, 0 < q ∧ Nat.Coprime 1 q)
    (hd : d ∣ period (powers ps r)) :
    let qs := powers ps r
    zs (marks (finiteFree ps r) d x (period qs)) C = zs (phases qs) (pointPay qs d C) := by
  intro qs
  have hh (i : ℕ) :
      zs (marks (finiteFree ps r) d (i+x) 1) C =
        pointPay qs d C (phaseCode qs x 1 i) := by
    rw [marks_one,pointPay,phaseCode,Nat.one_mul,show x+(i+1)=1+(i+x) by omega]
    have he := reversed_flag ps r 0 (i+x) 1 (by decide)
    have hm := phase_mark_exact qs (i+x) 1 0 d hc hd (by decide)
    simp only [Nat.zero_add,Nat.sub_zero] at he hm
    rw [hm]
    unfold qs
    rw [← he]
    by_cases h : finiteFree ps r (i+x) <;> simp [zs,h,flag]
  have h (H : ℕ) : zs (marks (finiteFree ps r) d x H) C =
      zs (List.range H) (fun i => pointPay qs d C (phaseCode qs x 1 i)) := by
    induction H with
    | zero => simp [marks_zero,zs]
    | succ H ih =>
      rw [marks_add,zs_append_eq,ih,Nat.add_comm x,hh,List.range_succ,zs_append_eq]
      simp [zs]
  rw [h]
  have he := ((phaseCode_perm qs x 1 (by decide) hc hq).map (pointPay qs d C)).sum_eq
  rw [List.map_map] at he
  exact he
end EqualRank070077

/- CenterLift -/
namespace EqualRank070077

private theorem phase_cons_zs (q : ℕ) (qs : List ℕ) (f : List ℕ → ℤ) :
    zs (phases (q::qs)) f =
    zs (List.range q) (fun r => zs (phases qs) (fun rs => f (r::rs))) := by
  rw [phases]
  generalize List.range q = xs
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    rw [List.flatMap_cons,zs_append_eq,ih]
    simp [zs,Function.comp_def]

theorem phase_join_zs (ts qs : List ℕ) (f : List ℕ → ℤ) :
    zs (phases (ts++qs)) f =
    zs (phases ts) (fun a => zs (phases qs) (fun b => f (a++b))) := by
  induction ts generalizing f with
  | nil => simp [phases,zs]
  | cons t ts ih =>
    rw [List.cons_append,phase_cons_zs,phase_cons_zs]
    simp only [ih,List.cons_append]

theorem zero_more (ts qs : List ℕ) (d : ℕ) (C : ℕ → ℤ)
    (hc : (ts++qs).Pairwise Nat.Coprime)
    (hp : ∀ q ∈ ts++qs, 0 < q) (hd : d ∣ period ts)
    (hz : zs (phases ts) (pointPay ts d C) = 0) :
    zs (phases (ts++qs)) (pointPay (ts++qs) d C) = 0 := by
  rw [phase_join_zs,zs_swap]
  have he (b : List ℕ) (hb : b ∈ phases qs) :
      zs (phases ts) (fun a => pointPay (ts++qs) d C (a++b)) = 0 := by
    rw [← mul_zero (survives qs b 1 : ℤ),← hz,← zs_mul]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a ha
    rw [pointPay,pointPay,mark_unmoved ts qs a b d 1 1 ha hb hc hp hd (Nat.le_refl _),
      survives_join _ _ _ _ _ (phase_length _ _ ha),Int.natCast_mul]
    ring
  exact (congrArg List.sum (List.map_congr_left he)).trans
    ((zs_one (phases qs) 0).trans (mul_zero _))

def markPeriod (r D : ℕ) := period (powers (cubeBase D) r)

theorem cutoff_crt (r D : ℕ) :
    (powers (cubeBase D) r).Pairwise Nat.Coprime ∧
      ∀ q ∈ powers (cubeBase D) r, 0 < q ∧ Nat.Coprime 1 q :=
  prime_crt_data _ _ D (List.Nodup.filter _ List.nodup_range)
    (primeModel_good Nat.Prime D D (Nat.le_refl _))

theorem markPeriod_pos (r D : ℕ) : 0 < markPeriod r D :=
  period_positive _ (fun q h => ((cutoff_crt r D).2 q h).1)

/-- The same center computed once at cutoff d is exact at *every*
larger cutoff; adjoining primes does not change the marked fraction. -/
theorem center_all (r d D : ℕ) (hr : 2 ≤ r) (hd : Squarefree d) (hdD : d ≤ D) :
    ZeroPeriod (finiteFree (cubeBase D) r) d (markPeriod r D) (center r d) := by
  intro x
  have hh (Y : ℕ) (hy : d ≤ Y) := mark_period (cubeBase Y) r d Y hr
    (primeModel_good Nat.Prime Y Y (Nat.le_refl _)) hd hy
  have hv := center_zero r d
  rw [rootWord,point_period _ _ _ _ _ (cutoff_crt r d).1 (cutoff_crt r d).2
    (hh d (Nat.le_refl _))] at hv
  rw [markPeriod,point_period _ _ _ _ _ (cutoff_crt r D).1 (cutoff_crt r D).2 (hh D hdD)]
  have he : ∃ qs, powers (cubeBase D) r = powers (cubeBase d) r ++ qs := by
    have h : D+1=d+1+(D-d) := by omega
    unfold cubeBase primeModel powers
    rw [h,List.range_add,List.filter_append,List.map_append]
    exact ⟨_,rfl⟩
  obtain ⟨qs,he⟩ := he
  have hc := cutoff_crt r D
  rw [he] at hc ⊢
  exact zero_more _ _ _ _ hc.1 (fun q h => (hc.2 q h).1) (hh d (Nat.le_refl _)) hv
end EqualRank070077

/- SquarePack -/
namespace EqualRank070077

noncomputable def midBase (u z : ℕ) :=
  (cubeBase (z*u^300)).filter (fun p => decide (p ∉ primeBand (u^300)))

noncomputable def packed (u z : ℕ) :=
  midBase u z ++ primeBand (u^300)

theorem square_pack (u z D : ℕ) (hu : 30 ≤ u) (hz : 0 < z) (hD : D ≤ u^150) :
    (packed u z).Nodup ∧ GoodList Nat.Prime (packed u z) (z*u^300) ∧
    GoodList Nat.Prime (midBase u z) D ∧ 2 ∈ midBase u z := by
  have hh : u^150 ≤ z*u^300 := (Nat.pow_le_pow_right (by omega : 0 < u)
    (by decide : 150 ≤ 300)).trans (Nat.le_mul_of_pos_left _ hz)
  have hg := primeModel_good Nat.Prime (z*u^300) (z*u^300) (Nat.le_refl _)
  have he (p : ℕ) (hp : p.Prime) (hl : p ≤ u^150) : p ∈ midBase u z := by
    refine List.mem_filter.mpr ⟨hg.2 _ hp (hl.trans hh),decide_eq_true ?_⟩
    intro hn
    have := ((band_member _ _).mp hn).2.1
    rw [square_root_eq] at this
    omega
  have hn : (packed u z).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Nodup.filter _ (List.Nodup.filter _ List.nodup_range),Finset.nodup_toList _,?_⟩
    intro x hx y hy h
    exact (of_decide_eq_true (List.mem_filter.mp hx).2) (h.symm ▸ hy)
  refine ⟨hn,⟨?_,?_⟩,⟨fun p h => hg.1 p (List.mem_filter.mp h).1,fun p h hl =>
    he p h (hl.trans hD)⟩,he 2 Nat.prime_two ((by omega : 2 ≤ u).trans (Nat.le_pow (by decide)))⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact hg.1 p (List.mem_filter.mp h).1
    · exact ((band_member _ _).mp h).1
  · intro p hp hl
    apply List.mem_append.mpr
    by_cases h : p ∈ primeBand (u^300)
    · exact Or.inr h
    exact Or.inl (List.mem_filter.mpr ⟨hg.2 p hp hl,decide_eq_true h⟩)

theorem sieve_pairs (ps : List ℕ) (D : ℕ) (hn : ps.Nodup) (hg : GoodList Nat.Prime ps D) :
    ps.Pairwise Nat.Coprime :=
  List.Pairwise.imp_of_mem (fun hx hy h => (Nat.coprime_primes (hg.1 _ hx) (hg.1 _ hy)).mpr h) hn

noncomputable def squareEvent (u d e B : ℕ) (w : MarkWord) :=
  if u^300/4 ≤ (survivorMarks w).length then
    familyBad u e (dotBad (center 2 d) B) (survivorMarks w) else 1

theorem event_one (u d e B : ℕ) (w : MarkWord) : squareEvent u d e B w ≤ 1 := by
  unfold squareEvent
  split
  · exact min_le_left _ _
  · exact Nat.le_refl _

theorem event_cost (u d e B : ℕ) (qs a : List ℕ) (hu : 30 ≤ u) :
    squareEvent u d e B (phaseWord qs a d (u^300)) ≤
    familyBad u e (dotBad (center 2 d) B) (survivorMarks (phaseWord qs a d (u^300))) +
    sparse (u^300) (survivors (u^300) qs a) := by
  unfold squareEvent
  split
  · exact Nat.le_add_right _ _
  next h =>
    rw [phase_word_project,List.length_map,← List.toFinset_card_of_nodup (ordered_nodup _ _ _)] at h
    unfold sparse
    split
    next h' =>
      have := (square_crowd qs a u hu h'.1).1
      omega
    · omega
end EqualRank070077

/- PackedPeriod -/
namespace EqualRank070077

private theorem pay_base (a z F V U S P : ℕ) (hz : z ≤ a) (hz' : 0 < z)
    (hf : a*F ≤ 3*(U*P) + a*P*V) (hb : z*V ≤ 2*U) (hs : a*S ≤ U*P) :
    z*(F+S) ≤ 6*(U*P) := by
  have ht : z*F ≤ 3*(U*P)+2*(U*P) := by
    apply Nat.le_of_mul_le_mul_left _ (hz'.trans_le hz)
    rw [Nat.mul_left_comm a z]
    apply le_trans (Nat.mul_le_mul_left _ hf)
    rw [Nat.mul_add z,Nat.mul_left_comm z (a*P),Nat.mul_add a]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ hz)
    apply le_trans (Nat.mul_le_mul_left _ hb)
    exact le_of_eq (by ring)
  rw [Nat.mul_add]
  have := (Nat.mul_le_mul_right S hz).trans hs
  omega

theorem packed_period (u z d e D B : ℕ) (hu : 30 ≤ u) (hz : 0 < z) (hzu : z ≤ u)
    (hD : z^2 ≤ D) (hD' : D ≤ u^150) (hd : Squarefree d) (hdD : d ≤ D)
    (ht : z*markPeriod 2 D ≤ u^3)
    (hb : 15*(rootWord 2 d).length*u^300 ≤ z*B) :
    let us := powers (packed u z) 2
    z*total (phases us) (fun rs => squareEvent u d e B (phaseWord us rs d (u^300))) ≤
      6*period us := by
  intro us
  let ps := midBase u z
  let ts := powers ps 2
  let qs := squareBand u
  obtain ⟨hn,hg,hg',h₂⟩ := square_pack u z D hu hz hD'
  have hn' : ps.Nodup := (List.nodup_append.mp hn).1
  have hu' : us = ts++qs := by unfold us packed ts ps qs squareBand powers; rw [List.map_append]
  have hct := (prime_crt_data _ 2 _ hn hg).1
  have hc : (ts++qs).Pairwise Nat.Coprime := hu' ▸ (show us.Pairwise Nat.Coprime from hct)
  have h₄ : 4 ∉ ps := fun h => (by decide : ¬ Nat.Prime 4) (hg'.1 4 h)
  have hm := mark_period ps 2 d D (by decide) hg' hd hdD
  have hf := square_concentration ps d e u _ B (center 2 d) hu (center_pos 2 d (by decide))
    (center_amp 2 d) hn' (fun p h => (hg'.1 p h).two_le)
    (sieve_pairs ps D hn' hg') h₂ h₄ hc hm
  have hv := reserve_bad_rate ps d D (markPeriod 2 D) z u _ B (center 2 d)
    hz hzu hD (markPeriod_pos _ _) ht hb hd hdD (center_amp _ _)
    (center_all 2 d D (by decide) hd hdD) hg' hn'
  have hs := square_sparse (packed u z) u hu hn (fun p h => (hg.1 p h).two_le)
    (sieve_pairs _ _ hn hg) (List.mem_append.mpr (Or.inl h₂))
    (fun h => (by decide : ¬ Nat.Prime 4) (hg.1 4 h))
  dsimp only at hf hv hs
  change u^8 * total (phases us) (fun a => sparse (u^300) (survivors (u^300) us a)) ≤ period us at hs
  rw [hu'] at hs ⊢
  rw [period_join] at hf hs ⊢
  have he := sum_mono (phases (ts++qs)) _ _ (fun a _ => event_cost u d e B (ts++qs) a hu)
  rw [sum_plus] at he
  exact (Nat.mul_le_mul_left z he).trans
    (pay_base _ _ _ _ _ _ _ (hzu.trans (Nat.le_pow (by decide))) hz hf hv hs)
end EqualRank070077

/- RankedFamily -/
namespace EqualRank070077

private theorem scale_rank (z M N H F G : ℕ) (hm : 0 < M) (hn : M ≤ N) (hH : H ≤ N)
    (hf : z*F ≤ 6*M)
    (hg : M*G ≤ (4*N+M)*F + M*(H*((H+4*N)/(z*H)))) :
    z*G ≤ 35*N := by
  have hh : z*(H*((H+4*N)/(z*H))) ≤ 5*N := by
    rw [← Nat.mul_assoc,Nat.mul_comm (z*H)]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ hm
  rw [Nat.mul_left_comm M z]
  apply le_trans (Nat.mul_le_mul_left z hg)
  rw [Nat.mul_add,Nat.mul_left_comm z (4*N+M),Nat.mul_left_comm z M]
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul (by omega : 4*N+M ≤ 5*N) hf)
    (Nat.mul_le_mul_left M hh))
  exact le_of_eq (by ring)

noncomputable def rankPeriod (u z : ℕ) := period (powers (packed u z) 2)

theorem ranked_family (u z d e D B N : ℕ) (hu : 30 ≤ u) (hz : 0 < z) (hzu : z ≤ u)
    (hD : z^2 ≤ D) (hD' : D ≤ u^150) (hd : Squarefree d) (hdD : d ≤ D)
    (ht : z*markPeriod 2 D ≤ u^3)
    (hb : 15*(rootWord 2 d).length*u^300 ≤ z*B)
    (hn : rankPeriod u z ≤ N) (hN : u^300 ≤ N) :
    z*total (List.range N) (fun i =>
      squareEvent u d e B (markedWord (PowerFree 2) d (u^300) (atRank 2 i))) ≤ 35*N := by
  obtain ⟨hp,hg,_⟩ := square_pack u z D hu hz hD'
  have hm : 0 < rankPeriod u z :=
    period_positive _ (fun q h => ((prime_crt_data _ _ _ hp hg).2 q h).1)
  have hl : d ≤ z*u^300 := hdD.trans (hD'.trans
    ((Nat.pow_le_pow_right (hz.trans_le hzu) (by decide : 150 ≤ 300)).trans
      (Nat.le_mul_of_pos_left _ hz)))
  have he := ranked_word _ 2 d (z*u^300) (u^300) N (by decide)
    (Nat.mul_pos hz (Nat.pow_pos (hz.trans_le hzu))) hd hl hg hp
    (squareEvent u d e B) (event_one _ _ _ _)
  dsimp only at he
  rw [show 2-1=1 by decide,pow_one] at he
  exact scale_rank _ _ _ _ _ _ hm hn hN
    (packed_period u z d e D B hu hz hzu hD hD' hd hdD ht hb) he

theorem dot_rank_take (C : ℕ → ℤ) (xs ys : List ℕ) :
    dotMarks C ys (xs.take ys.length) = dotMarks C ys xs := by
  induction ys generalizing xs with
  | nil => rfl
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons x xs => rw [List.length_cons,List.take_succ_cons,dotMarks,dotMarks,ih]

theorem member_le_total {α : Type} (xs : List α) (f : α → ℕ) (x : α) (hx : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change _ ≤ f y + total ys f
    rcases List.mem_cons.mp hx with h|h
    · rw [h]; exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)
end EqualRank070077

/- EqualWindow -/
namespace EqualRank070077

noncomputable def equalDot (d e i J : ℕ) :=
  dotMarks (center 2 d) (rankMarks 3 e i J) (rankMarks 2 d i J)

theorem equal_event (u d e B i : ℕ) :
    (if B ≤ (equalDot d e i (u^300/4)).natAbs then 1 else 0) ≤
      squareEvent u d e B (markedWord (PowerFree 2) d (u^300) (atRank 2 i)) +
      missedPrefix (exactDictionary e u) (rankMarks 3 e i (u^300/4)) := by
  let y := rankMarks 3 e i (u^300/4)
  let w := markedWord (PowerFree 2) d (u^300) (atRank 2 i)
  have he : dotBad (center 2 d) B y (rankMarks 2 d i (u^300/4)) ≤
      squareEvent u d e B w + missedPrefix (exactDictionary e u) y := by
    have ht : dotBad (center 2 d) B y (rankMarks 2 d i (u^300/4)) ≤ 1 :=
      by unfold dotBad; split <;> decide
    unfold missedPrefix squareEvent
    by_cases hy : y ∈ exactDictionary e u
    · rw [if_pos hy,Nat.add_zero]
      split
      next h =>
        have hl := ((dict_exact _ _ _).mp hy).2.1
        unfold w at h
        rw [survivor_marks_length] at h
        have hp : (survivorMarks w).take y.length = rankMarks 2 d i (u^300/4) :=
          by rw [hl]; exact true_rank_prefix _ _ _ _ _ (by decide) h
        apply le_min ht
        rw [← hp,dotBad,dot_rank_take]
        exact member_le_total _ (fun t => dotBad (center 2 d) B t (survivorMarks w)) _ hy
      · exact ht
    · rw [if_neg hy]
      exact ht.trans (Nat.le_add_left _ _)
  exact he

/-- Quantitative, true equal-rank windows. The index i of the two words
is the SAME natural rank, with no independence assumption on starts. -/
theorem equal_window (u z d e D B N : ℕ) (hu : 30 ≤ u) (hz : 0 < z) (hzu : z ≤ u)
    (hD : z^2 ≤ D) (hD' : D ≤ u^150) (hd : Squarefree d) (hdD : d ≤ D)
    (he : Squarefree e) (he' : e ≤ u^100)
    (ht : z*markPeriod 2 D ≤ u^3)
    (hb : 15*(rootWord 2 d).length*u^300 ≤ z*B)
    (hn : rankPeriod u z ≤ N) (hN : u^300 ≤ N) :
    z*total (List.range N)
       (fun i => if B ≤ (equalDot d e i (u^300/4)).natAbs then 1 else 0) ≤ 40*N := by
  have hs := ranked_family u z d e D B N hu hz hzu hD hD' hd hdD ht hb hn hN
  have hc := dict_rank u e N (by omega) he he' hN
  have ht := sum_mono (List.range N) _ _ (fun i _ => equal_event u d e B i)
  rw [sum_plus] at ht
  apply le_trans (Nat.mul_le_mul_left _ ht)
  rw [Nat.mul_add]
  have hh : z ≤ u^8 := hzu.trans (Nat.le_pow (by decide))
  exact (Nat.add_le_add hs ((Nat.mul_le_mul_right _ hh).trans hc)).trans (by omega)
end EqualRank070077

/- WindowRate -/
namespace EqualRank070077

noncomputable def exceptional (d e t J i : ℕ) :=
  if (rootWord 2 d).length*J ≤ t*(equalDot d e i J).natAbs then 1 else 0

/-- All auxiliary cutoffs eliminated. For any demanded tolerance 1/t
and any minimum output word length L one can fix a common window J;
for all sufficiently large N the exceptional fraction is at most 1/t. -/
theorem window_rate (d e t L : ℕ) (hd : Squarefree d) (he : Squarefree e) (ht : 0 < t) :
    ∃ J > L, ∃ N₀, ∀ N ≥ N₀,
      t * total (List.range N) (exceptional d e t J) ≤ N := by
  let z := 240*t
  let D := z^2+d
  let u := 30+z+D+e+z*markPeriod 2 D+8*(L+t)
  let H := u^300
  let J := H/4
  let R := (rootWord 2 d).length
  let B := R*J/t
  have hu : 30 ≤ u := by unfold u; omega
  have hzu : z ≤ u := by unfold u; omega
  have huH : u ≤ H := Nat.le_pow (by decide)
  have hL : 8*(L+t) ≤ H := by unfold u at *; omega
  have hJ : L < J ∧ t ≤ J ∧ H ≤ 8*J := by unfold J; omega
  have hr : 0 < R := center_pos 2 d (by decide)
  have hm : t ≤ R*J := hJ.2.1.trans (Nat.le_mul_of_pos_left _ hr)
  have hh : R*J ≤ 2*(t*B) := by
    have hf := Nat.mod_add_div (R*J) t
    have hl := Nat.mod_lt (R*J) ht
    have hg : 1 ≤ B := (Nat.le_div_iff_mul_le ht).mpr (by omega)
    have hp : t ≤ t*B := Nat.le_mul_of_pos_right _ hg
    unfold B at *
    omega
  have hb : 15*R*H ≤ z*B := by
    calc
      _ ≤ 15*R*(8*J) := Nat.mul_le_mul_left _ hJ.2.2
      _ = 120*(R*J) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 120 hh
      _ = _ := by unfold z; ring
  refine ⟨J,hJ.1,rankPeriod u z+H,?_⟩
  intro N hN
  have hf := equal_window u z d e D B N hu (by unfold z; omega) hzu
    (by unfold D; omega)
    ((by unfold u; omega : D ≤ u).trans (Nat.le_pow (by decide))) hd (by unfold D; omega)
    he ((by unfold u; omega : e ≤ u).trans (Nat.le_pow (by decide)))
    ((by unfold u; omega : z*markPeriod 2 D ≤ u).trans (Nat.le_pow (by decide)))
    hb (by omega) (by change H ≤ N; omega)
  have hs : total (List.range N) (exceptional d e t J) ≤
      total (List.range N) (fun i => if B ≤ (equalDot d e i J).natAbs then 1 else 0) := by
    apply sum_mono
    intro i _
    unfold exceptional
    split
    next hy =>
      have h := (Nat.div_le_div_right (c:=t) hy).trans (Nat.mul_div_cancel_left _ ht).le
      rw [if_pos h]
    · exact Nat.zero_le _
  have hv := (Nat.mul_le_mul_left z hs).trans hf
  unfold z at hv
  rw [Nat.mul_assoc] at hv
  omega
end EqualRank070077

/- SlideSum -/
namespace EqualRank070077

def zstart (f : ℕ → ℤ) (i J : ℕ) := zs (List.range J) (fun j => f (i+j))

theorem zsplit (f : ℕ → ℤ) (i J : ℕ) :
    zstart f 0 (i+J) = zstart f 0 i + zstart f i J := by
  rw [zstart,List.range_add,zs_append_eq]
  simp [zstart,zs,Function.comp_def]

theorem start_amp (R : ℕ) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ R) (i J : ℕ) :
    (zstart f i J).natAbs ≤ J*R :=
  (zs_cap _ _ R (fun j _ => hf (i+j))).trans (by rw [List.length_range])

theorem slide_sum (N J R : ℕ) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ R) :
    J*(zstart f 0 N).natAbs ≤
      total (List.range N) (fun i => (zstart f i J).natAbs) + J*(2*J*R) := by
  have he (j : ℕ) (hj : j ∈ List.range J) :
      (zstart f 0 N - zs (List.range N) (fun i => f (i+j))).natAbs ≤ 2*J*R := by
    have h := zsplit f N j
    rw [Nat.add_comm N j,zsplit] at h
    have hw : zs (List.range N) (fun i => f (i+j)) = zstart f j N := by
      simp only [zstart,Nat.add_comm _ j]
    rw [hw]
    have hl := Nat.mul_le_mul_right R (List.mem_range.mp hj).le
    have h₁ := (start_amp R f hf N j).trans hl
    have h₂ := (start_amp R f hf 0 j).trans hl
    rw [Nat.mul_assoc]
    omega
  have hu := zs_cap _ _ _ he
  rw [zs_sub,zs_one,List.length_range,zs_swap] at hu
  have hs := (Int.natAbs_add_le _ _).trans (Nat.add_le_add (natabs_zs (List.range N)
    (fun i => zstart f i J)) hu)
  change ((zs (List.range N) (fun i => zstart f i J)) +
    ((J:ℤ) * zstart f 0 N - zs (List.range N) (fun i => zstart f i J))).natAbs ≤ _ at hs
  rwa [add_sub_cancel,Int.natAbs_mul,Int.natAbs_natCast] at hs

theorem slide_rate (t J R N : ℕ) (f : ℕ → ℤ) (bad : ℕ → ℕ)
    (hf : ∀ i, (f i).natAbs ≤ R)
    (hb : ∀ i, t*(zstart f i J).natAbs ≤ R*J + (R*J)*(t*bad i))
    (hh : t*total (List.range N) bad ≤ N)
    (hn : t*J ≤ N) (hj : 0 < J) :
    t*(zstart f 0 N).natAbs ≤ 4*R*N := by
  have he := sum_mono (List.range N) _ _ (fun i _ => hb i)
  rw [sum_scale,sum_plus,sum_constant,List.length_range,sum_scale,sum_scale] at he
  apply Nat.le_of_mul_le_mul_left _ hj
  rw [Nat.mul_left_comm J t]
  apply le_trans (Nat.mul_le_mul_left _ (slide_sum N J R f hf))
  rw [Nat.mul_add]
  apply le_trans (Nat.add_le_add_right he _)
  calc
    _ = N*(R*J)+(R*J)*(t*total (List.range N) bad)+(t*J)*(2*J*R) := by ring
    _ ≤ N*(R*J)+(R*J)*N+N*(2*J*R) := Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hh) _) (Nat.mul_le_mul_right _ hn)
    _ = _ := by ring
end EqualRank070077

/- PointRate -/
namespace EqualRank070077

noncomputable def baseSize (r d : ℕ) := (rootWord r d).length
noncomputable def baseMass (r d : ℕ) := tally (rootWord r d)
noncomputable def rankCount (r d N : ℕ) := total (List.range N) (fun i => hit d (atRank r i))
noncomputable def pairCount (d e N : ℕ) :=
  total (List.range N) (fun i => hit d (atRank 2 i) * hit e (atRank 3 i))

noncomputable def pairScore (d e i : ℕ) :=
  if hit e (atRank 3 i)=1 then center 2 d (hit d (atRank 2 i)) else 0

theorem pair_amp (d e i : ℕ) : (pairScore d e i).natAbs ≤ baseSize 2 d := by
  unfold pairScore
  split
  · exact center_amp _ _ _
  · exact Nat.zero_le _

theorem paired_sum (d e i J : ℕ) :
    equalDot d e i J = zstart (pairScore d e) i J := by
  unfold equalDot rankMarks zstart
  induction List.range J with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.map_cons,dotMarks,ih]
    rfl

theorem pair_pointwise (d e t J i : ℕ) :
    t*(zstart (pairScore d e) i J).natAbs ≤
      baseSize 2 d*J + baseSize 2 d*J*(t*exceptional d e t J i) := by
  have he := start_amp _ _ (pair_amp d e) i J
  rw [Nat.mul_comm J] at he
  unfold exceptional
  rw [paired_sum]
  split
  · rw [Nat.mul_one,Nat.mul_comm _ t]
    exact (Nat.mul_le_mul_left _ he).trans (Nat.le_add_left _ _)
  · unfold baseSize; omega

theorem score_pair_count (d e N : ℕ) :
    zstart (pairScore d e) 0 N =
      (↑(baseSize 2 d*pairCount d e N : ℕ) : ℤ) - ↑(baseMass 2 d*rankCount 3 e N : ℕ) := by
  have hh (i : ℕ) :
      pairScore d e i =
        (↑(baseSize 2 d*(hit d (atRank 2 i)*hit e (atRank 3 i)) : ℕ) : ℤ) -
        ↑(baseMass 2 d*hit e (atRank 3 i) : ℕ) := by
    by_cases hd : d ∣ atRank 2 i <;> by_cases he : e ∣ atRank 3 i <;>
      simp [pairScore,center,drift,baseMass,baseSize,hit,hd,he]
  simp only [zstart,Nat.zero_add,hh,zs_sub,zsNat,sum_scale,pairCount,rankCount]

theorem paired_rate (d e t : ℕ) (hd : Squarefree d) (he : Squarefree e) (ht : 0 < t) :
    ∃ N₀, ∀ N ≥ N₀,
      t * ((↑(baseSize 2 d*pairCount d e N : ℕ) : ℤ) -
        ↑(baseMass 2 d*rankCount 3 e N : ℕ)).natAbs ≤ 4*baseSize 2 d*N := by
  obtain ⟨J,hj,N₀,h⟩ := window_rate d e t 0 hd he ht
  refine ⟨N₀+t*J,?_⟩
  intro N hn
  rw [← score_pair_count]
  exact slide_rate t J _ N (pairScore d e) (exceptional d e t J) (pair_amp _ _)
    (pair_pointwise _ _ _ _) (h N (by omega)) (by omega) hj
end EqualRank070077

/- SingleRate -/
namespace EqualRank070077
open scoped Classical

theorem short_zs (xs ys : List ℕ) (C : ℕ → ℤ) (R : ℕ) (hc : ∀ x, (C x).natAbs ≤ R)
    (hs : xs.Sublist ys) :
    (zs xs C - zs ys C).natAbs ≤ (ys.length-xs.length)*R := by
  induction hs with
  | slnil => simp [zs]
  | @cons xs ys x hs ih =>
    have := hs.length_le
    rw [List.length_cons,show ys.length+1-xs.length=ys.length-xs.length+1 by omega,Nat.succ_mul]
    have he : zs (x::ys) C = C x + zs ys C := rfl
    rw [he]
    have := hc x
    omega
  | @cons_cons xs ys x hs ih =>
    change (C x + zs xs C - (C x + zs ys C)).natAbs ≤ _
    rwa [add_sub_add_left_eq_sub,List.length_cons,List.length_cons,Nat.add_sub_add_right]

theorem initial_marks (r d N : ℕ) (hr : 2 ≤ r) :
    marks (PowerFree r) d 1 (atRank r N-1) =
      (List.range N).map (fun j => hit d (atRank r j)) := by
  have h := (atRank_bounds r N hr).1
  have hz : Nat.count (PowerFree r) 1 = 0 := by simp [Nat.count_one,PowerFree]
  rw [marks,survivor_marks_formula,inWindow,hz,Nat.add_sub_of_le h,atRank,
    Nat.count_nth_of_infinite (free_infinite r hr)]
  simp [atRank]

theorem initial_drift (r d N : ℕ) (hr : 2 ≤ r) :
    zs (marks (PowerFree r) d 1 (atRank r N-1)) (center r d) =
      (↑(baseSize r d*rankCount r d N : ℕ) : ℤ) - ↑(baseMass r d*N : ℕ) := by
  have he (j : ℕ) : (if hit d (atRank r j)=1 then 1 else 0) = hit d (atRank r j) :=
    by unfold hit; split <;> simp
  rw [initial_marks r d N hr,center,drift_sum,List.length_map,List.length_range]
  simp only [tally,total,List.map_map,Function.comp_def,he,baseSize,baseMass,rankCount,
    Int.natCast_mul,mul_comm (N:ℤ)]

theorem single_rate (r d t : ℕ) (hr : 2 ≤ r) (hd : Squarefree d) (ht : 0 < t) :
    ∃ N₀, ∀ N ≥ N₀,
      t * ((↑(baseSize r d*rankCount r d N : ℕ) : ℤ) -
        ↑(baseMass r d*N : ℕ)).natAbs ≤ 9*baseSize r d*N := by
  let D := d+t
  let T := markPeriod r D
  let R := baseSize r d
  let C := center r d
  refine ⟨t*T+1,?_⟩
  intro N hn
  let H := atRank r N-1
  have hh : H ≤ 8*N := by
    have := (atRank_bounds r N hr).2
    unfold H; omega
  let xs := marks (PowerFree r) d 1 H
  let ys := marks (finiteFree (cubeBase D) r) d 1 H
  have hs : xs.Sublist ys := marks_subset _ _ _ _ _ (by decide)
    (fun _ _ h q hq => h.2 _ ((primeModel_good Nat.Prime D D (Nat.le_refl _)).1 q hq))
  have he := run_loss (PowerFree r) r d D H 1 hr (by decide) (fun _ _ => id)
  have hb := entire_truncation (fun _ => 1) r D 0 1 H (fun _ => by decide) hr
    (by unfold D; omega) (by decide)
  simp only [Nat.zero_add,Nat.one_mul] at hb
  have hu : t*(ys.length-xs.length) ≤ 8*N := by
    have hv : wordLoss r D H 1 ≤ H/D^(r-1) := hb
    have hd' : t ≤ D^(r-1) := (by unfold D; omega : t ≤ D).trans (Nat.le_pow (by omega))
    change ys.length ≤ xs.length + _ at he
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul (by omega : ys.length-xs.length ≤ H/D^(r-1)) hd').trans
      ((Nat.div_mul_le_self _ _).trans hh)
  have hc : (zs ys C).natAbs ≤ T*R :=
    marks_bounded _ _ _ _ H 1 _ (markPeriod_pos r D) (center_amp r d)
      (center_all r d D hr hd (by unfold D; omega))
  have hl := short_zs xs ys C R (center_amp r d) hs
  rw [← initial_drift _ _ _ hr]
  change t*(zs xs C).natAbs ≤ 9*R*N
  apply le_trans (Nat.mul_le_mul_left _ (show (zs xs C).natAbs ≤
    (ys.length-xs.length)*R + T*R by omega))
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc]
  exact (Nat.add_le_add (Nat.mul_le_mul_right R hu)
    (Nat.mul_le_mul_right R (by omega : t*T ≤ N))).trans (le_of_eq (by ring))
end EqualRank070077

/- ProductRate -/
namespace EqualRank070077

noncomputable def denom (d e : ℕ) := baseSize 2 d * baseSize 3 e
noncomputable def numer (d e : ℕ) := baseMass 2 d * baseMass 3 e

private theorem combine_rates (P Y N t R S A B : ℕ)
    (ha : A ≤ R)
    (hf : t*((↑(R*P : ℕ) : ℤ) - ↑(A*Y : ℕ)).natAbs ≤ 4*R*N)
    (hg : t*((↑(S*Y : ℕ) : ℤ) - ↑(B*N : ℕ)).natAbs ≤ 9*S*N) :
    t*((↑(R*S*P : ℕ) : ℤ) - ↑(A*B*N : ℕ)).natAbs ≤ 13*(R*S)*N := by
  have he : (↑(R*S*P : ℕ) : ℤ) - ↑(A*B*N : ℕ) =
      S*((↑(R*P : ℕ) : ℤ) - ↑(A*Y : ℕ)) + A*((↑(S*Y : ℕ) : ℤ) - ↑(B*N : ℕ)) := by
    simp only [Int.natCast_mul]
    ring
  rw [he]
  apply le_trans (Nat.mul_le_mul_left _ (Int.natAbs_add_le _ _))
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    Nat.mul_add,Nat.mul_left_comm t S,Nat.mul_left_comm t A]
  exact (Nat.add_le_add (Nat.mul_le_mul_left S hf) (Nat.mul_le_mul ha hg)).trans (le_of_eq (by ring))

theorem denom_pos (d e : ℕ) : 0 < denom d e :=
  Nat.mul_pos (center_pos _ _ (by decide)) (center_pos _ _ (by decide))

/-- Fixed-modulus independence, expressed without filters or division.
The threshold is joint in the chosen rank horizon and the one-point window. -/
theorem product_rate (d e t : ℕ) (hd : Squarefree d) (he : Squarefree e) (ht : 0 < t) :
    ∃ N₀, ∀ N ≥ N₀,
      t * ((↑(denom d e*pairCount d e N : ℕ) : ℤ) -
        ↑(numer d e*N : ℕ)).natAbs ≤ denom d e*N := by
  obtain ⟨N₁,h₁⟩ := paired_rate d e (13*t) hd he (by omega)
  obtain ⟨N₂,h₂⟩ := single_rate 3 e (13*t) (by decide) he (by omega)
  refine ⟨N₁+N₂,?_⟩
  intro N hn
  have h := combine_rates _ _ N _ _ _ _ _ (tally_le (rootWord 2 d))
    (h₁ N (by omega)) (h₂ N (by omega))
  rw [Nat.mul_assoc 13 t,Nat.mul_assoc 13] at h
  exact Nat.le_of_mul_le_mul_left h (by decide : 0 < 13)
end EqualRank070077

/- MarkFactors -/
namespace EqualRank070077

def slot (p d b : ℕ) := if b ≠ 0 ∧ (p ∣ d → p ∣ b) then 1 else 0

def ways (r d p : ℕ) := (if p ∣ d then p^(r-1) else p^r)-1

def countMask (d : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 1
  | _::_, [] => 0
  | p::ps, b::bs => slot p d b * countMask d ps bs

theorem initial_hits (p H : ℕ) :
    total (List.range H) (fun i => hit p (i+1)) = H/p := by
  induction H with
  | zero => simp [total]
  | succ H ih =>
    unfold total at *
    rw [List.range_succ,List.map_append,List.sum_append,ih,Nat.succ_div]
    simp [hit]

theorem slot_total (r d p : ℕ) (hp : p.Prime) (hr : 2 ≤ r) :
    total (List.range (p^r)) (slot p d) = ways r d p := by
  have hh : 0 < p^r := Nat.pow_pos hp.pos
  obtain ⟨H,he⟩ := Nat.exists_eq_add_of_le hh
  rw [Nat.add_comm] at he
  rw [he,List.range_succ_eq_map,total,List.map_cons,List.sum_cons,List.map_map]
  have hz : slot p d 0 = 0 := by simp [slot]
  rw [hz,Nat.zero_add]
  by_cases h : p ∣ d
  · have hx : slot p d ∘ Nat.succ = fun i => hit p (i+1) := by
      funext i; simp [slot,h,hit]
    rw [hx]
    change total (List.range H) (fun i => hit p (i+1)) = _
    rw [initial_hits]
    have hn : p ∣ H+1 := he ▸ dvd_pow_self _ (by omega : r ≠ 0)
    have hv : (H+1)/p = p^(r-1) := by
      rw [← he,← Nat.mul_div_cancel (p^(r-1)) hp.pos,← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [Nat.succ_div,if_pos hn] at hv
    rw [ways,if_pos h,← hv,Nat.add_sub_cancel]
  · have hx : slot p d ∘ Nat.succ = fun _ => 1 := by funext i; simp [slot,h]
    rw [hx]
    change total (List.range H) (fun _ => 1) = _
    rw [sum_constant,List.length_range,Nat.mul_one,ways,if_neg h,he,Nat.add_sub_cancel]

theorem ways_product (ps : List ℕ) (r d : ℕ) (hp : ∀ p ∈ ps, p.Prime) (hr : 2 ≤ r) :
    total (phases (powers ps r)) (countMask d ps) = (ps.map (ways r d)).prod := by
  induction ps with
  | nil => simp [total,phases,powers,countMask]
  | cons p ps ih =>
    rw [show powers (p::ps) r=p^r::powers ps r from rfl,phase_sum_cons]
    have he := ih (fun q h => hp q (by simp [h]))
    simp only [countMask,sum_scale,he,List.map_cons,List.prod_cons]
    rw [show (fun b => slot p d b*(ps.map (ways r d)).prod) =
      (fun b => (ps.map (ways r d)).prod*slot p d b) by funext b; exact Nat.mul_comm _ _,
      sum_scale,slot_total r d p (hp p (by simp)) hr,Nat.mul_comm]
end EqualRank070077

/- MarkMass -/
namespace EqualRank070077
open scoped Classical

theorem mask_flags (ps : List ℕ) (r d x : ℕ) (hr : 2 ≤ r) :
    countMask d ps (residues (powers ps r) x) =
      if ∀ p ∈ ps, ¬ p^r ∣ x ∧ (p ∣ d → p ∣ x) then 1 else 0 := by
  induction ps with
  | nil => simp [countMask]
  | cons p ps ih =>
    rw [show residues (powers (p::ps) r) x = x%p^r :: residues (powers ps r) x from rfl,
      countMask,ih,slot]
    have he : p ∣ x%p^r ↔ p ∣ x := Nat.dvd_mod_iff (dvd_pow_self _ (by omega : r ≠ 0))
    have hv : x%p^r ≠ 0 ↔ ¬ p^r ∣ x := not_congr Nat.dvd_iff_mod_eq_zero.symm
    simp only [he,hv,List.forall_mem_cons]
    split <;> split <;> simp_all

theorem mask_eval (ps : List ℕ) (r d D x : ℕ) (hr : 2 ≤ r) (hd : Squarefree d)
    (hdD : d ≤ D) (hg : GoodList Nat.Prime ps D) :
    countMask d ps (residues (powers ps r) x) =
      if finiteFree ps r x ∧ d ∣ x then 1 else 0 := by
  have he : (∀ p ∈ ps, ¬ p^r ∣ x ∧ (p ∣ d → p ∣ x)) ↔ finiteFree ps r x ∧ d ∣ x := by
    constructor
    · intro h
      refine ⟨fun p hp => (h p hp).1,?_⟩
      rw [← Nat.prod_primeFactors_of_squarefree hd]
      apply Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
      intro p hp
      have hh := Nat.dvd_of_mem_primeFactors hp
      exact (h p (hg.2 _ (Nat.prime_of_mem_primeFactors hp)
        ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) hh).trans hdD))).2 hh
    · exact fun h p hp => ⟨h.1 _ hp,fun e => Nat.dvd_trans e h.2⟩
  simp only [mask_flags _ _ _ _ hr,he]

theorem mark_tally (P : ℕ → Prop) (d H : ℕ) :
    tally (marks P d 1 H) = total (List.range H) (fun i => if P (i+1) ∧ d ∣ i+1 then 1 else 0) := by
  induction H with
  | zero => simp [tally,total,marks_zero]
  | succ H ih =>
    unfold tally total at *
    rw [marks_add,marks_one,List.map_append,List.sum_append,ih,List.range_succ,
      List.map_append,List.sum_append,Nat.add_comm 1 H]
    by_cases h : P (H+1) <;> by_cases hd : d ∣ H+1 <;> simp [h,hd,hit]

theorem marked_product (r d D : ℕ) (hr : 2 ≤ r) (hd : Squarefree d) (hdD : d ≤ D) :
    tally (marks (finiteFree (cubeBase D) r) d 1 (markPeriod r D)) =
      ((cubeBase D).map (ways r d)).prod := by
  obtain ⟨hc,hq⟩ := cutoff_crt r D
  have hg : GoodList Nat.Prime (cubeBase D) D := primeModel_good _ D D (Nat.le_refl _)
  rw [mark_tally,← ways_product _ _ _ hg.1 hr]
  have he := ((phaseCode_perm _ 0 1 (by decide) hc hq).map (countMask d (cubeBase D))).sum_eq
  rw [List.map_map] at he
  simp only [Function.comp_def,phaseCode,Nat.one_mul,Nat.zero_add,
    mask_eval _ _ _ _ _ hr hd hdD hg] at he
  exact he

theorem sizes_product (r d : ℕ) (hr : 2 ≤ r) (hd : Squarefree d) :
    baseMass r d = ((cubeBase d).map (ways r d)).prod ∧
    baseSize r d = ((cubeBase d).map (ways r 1)).prod := by
  refine ⟨marked_product _ _ _ hr hd (Nat.le_refl _),?_⟩
  rw [baseSize,rootWord,marks,survivor_marks_length,inWindow_total,
    ← marked_product r 1 d hr squarefree_one (Nat.pos_of_ne_zero hd.ne_zero),mark_tally]
  simp [markPeriod]
end EqualRank070077

/- JointWeight -/
namespace EqualRank070077

def jointWeight (d : ℕ) := ∏ p ∈ d.primeFactors, (p^2+p+1)

theorem ways_cancel (d p : ℕ) (hp : p.Prime) :
    ways 2 1 p * ways 3 1 p =
      ways 2 d p * ways 3 d p * (if p ∣ d then p^2+p+1 else 1) := by
  have h : p^3-1 = (p-1)*(p^2+p+1) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hp.pos
    rw [hm,Nat.add_sub_cancel_left,
      show (1+m)^3=m*((1+m)^2+(1+m)+1)+1 by ring,Nat.add_sub_cancel]
  unfold ways
  by_cases hd : p ∣ d
  · rw [if_neg hp.not_dvd_one,if_neg hp.not_dvd_one,if_pos hd,if_pos hd,if_pos hd,h,
      show 2-1=1 by decide,pow_one,show 3-1=2 by decide]
    ring
  · simp [hp.not_dvd_one,hd]

theorem weight_exact (d : ℕ) (hd : Squarefree d) :
    denom d d = numer d d * jointWeight d := by
  let ps := cubeBase d
  have hn : ps.Nodup := List.Nodup.filter _ List.nodup_range
  have hg : GoodList Nat.Prime ps d := primeModel_good _ d d (Nat.le_refl _)
  have he : ps.toFinset.filter (fun p => p ∣ d) = d.primeFactors := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset,Nat.mem_primeFactors_of_ne_zero hd.ne_zero]
    exact ⟨fun h => ⟨hg.1 _ h.1,h.2⟩,
      fun h => ⟨hg.2 _ h.1 (Nat.le_of_dvd (Nat.pos_of_ne_zero hd.ne_zero) h.2),h.2⟩⟩
  have hw : (ps.map (fun p => if p ∣ d then p^2+p+1 else 1)).prod = jointWeight d := by
    rw [← List.prod_toFinset _ hn,← Finset.prod_filter (fun p => p ∣ d) (fun p => p^2+p+1),
      he,jointWeight]
  obtain ⟨h₂,s₂⟩ := sizes_product 2 d (by decide) hd
  obtain ⟨h₃,s₃⟩ := sizes_product 3 d (by decide) hd
  rw [denom,numer,s₂,s₃,h₂,h₃,← hw,← List.prod_map_mul,← List.prod_map_mul]
  unfold ps
  rw [← List.prod_map_mul]
  exact congrArg List.prod (List.map_congr_left (fun p h => ways_cancel d p (hg.1 _ h)))

theorem fixed_density (d t : ℕ) (hd : Squarefree d) (ht : 0 < t) :
    ∃ N₀, ∀ N ≥ N₀,
      t*((↑(jointWeight d * pairCount d d N : ℕ) : ℤ) - N).natAbs ≤ jointWeight d * N := by
  obtain ⟨N₀,h⟩ := product_rate d d t hd hd ht
  have hp : 0 < numer d d := by
    have := denom_pos d d
    rw [weight_exact d hd] at this
    exact Nat.pos_of_mul_pos_right this
  refine ⟨N₀,?_⟩
  intro N hn
  have he := h N hn
  rw [weight_exact d hd,Nat.mul_assoc,Nat.mul_assoc (numer d d),
    Int.natCast_mul,Int.natCast_mul (numer d d),← mul_sub,Int.natAbs_mul,
    Int.natAbs_natCast,Nat.mul_left_comm t] at he
  exact Nat.le_of_mul_le_mul_left he hp
end EqualRank070077

/- LocalRatio -/
namespace EqualRank070077

theorem weight_pos (d : ℕ) (hd : Squarefree d) : 0 < jointWeight d := by
  have h := denom_pos d d
  rw [weight_exact d hd] at h
  exact Nat.pos_of_mul_pos_left h

theorem relative_rate (d a : ℕ) (hd : Squarefree d) (ha : 0 < a) :
    ∃ N₀, ∀ N ≥ N₀,
      a*(jointWeight d*pairCount d d N) ≤ a*N+N ∧
      a*N ≤ a*(jointWeight d*pairCount d d N)+N := by
  let W := jointWeight d
  have hw : 0 < W := weight_pos d hd
  obtain ⟨N₀,h⟩ := fixed_density d (W*a) hd (Nat.mul_pos hw ha)
  refine ⟨N₀,?_⟩
  intro N hn
  have he := h N hn
  rw [Nat.mul_assoc] at he
  have hc := Nat.le_of_mul_le_mul_left he hw
  let X := W*pairCount d d N
  let G := ((X:ℤ)-N).natAbs
  change a*G ≤ N at hc
  change a*X ≤ a*N+N ∧ a*N ≤ a*X+N
  have hx : X ≤ N+G := by unfold G; omega
  have hy : N ≤ X+G := by unfold G; omega
  have hv (U V : ℕ) (hu : U ≤ V+G) : a*U ≤ a*V+N := by
    apply le_trans (Nat.mul_le_mul_left _ hu)
    rw [Nat.mul_add]
    exact Nat.add_le_add_left hc _
  exact ⟨hv _ _ hx,hv _ _ hy⟩

theorem pair_positive (d : ℕ) (hd : Squarefree d) :
    ∃ N₀, ∀ N ≥ N₀, 0 < pairCount d d N := by
  obtain ⟨N₀,h⟩ := relative_rate d 2 hd (by decide)
  refine ⟨N₀+1,?_⟩
  intro N hn
  have he := (h N (by omega)).2
  by_contra hh
  rw [Nat.eq_zero_of_not_pos hh,Nat.mul_zero] at he
  omega

theorem pair_nonsquare (d N : ℕ) (hd : ¬Squarefree d) : pairCount d d N = 0 := by
  have h (i : ℕ) : ¬d ∣ atRank 2 i := by
    have hs : PowerFree 2 (atRank 2 i) := Nat.nth_mem_of_infinite (free_infinite 2 (by decide)) i
    rw [powerFree_two] at hs
    exact fun hg => hd (hs.2.squarefree_of_dvd hg)
  have he (i : ℕ) : hit d (atRank 2 i) = 0 := if_neg (h i)
  simp only [pairCount,he,Nat.zero_mul,sum_constant,Nat.mul_zero]

private theorem squeezing (X Y P Q W N : ℕ) (hp : 0 < P) (hw : 0 < W)
    (hq : Q+1 ≤ P)
    (hx : 2*P*N ≤ 2*P*(W*X)+N)
    (hy : 2*P*(W*P*Y) ≤ 2*P*N+N) :
    Q*Y ≤ X := by
  have he := Nat.mul_le_mul_right N hq
  rw [Nat.add_mul,Nat.one_mul] at he
  have h₁ := Nat.mul_le_mul_left Q hy
  have h₂ := Nat.mul_le_mul_left P hx
  rw [Nat.mul_left_comm Q (2*P),Nat.mul_add,
    Nat.mul_left_comm Q (2*P)] at h₁
  rw [Nat.mul_add P,Nat.mul_left_comm P (2*P),Nat.mul_left_comm P (2*P)] at h₂
  have h₃ := Nat.mul_le_mul_left (2*P) he
  rw [Nat.mul_add] at h₃
  have h₄ : 2*P*N = 2*(P*N) := Nat.mul_assoc _ _ _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hp)
    (Nat.mul_pos hp hw))
  rw [show 2*P*(P*W)*(Q*Y)=2*P*(Q*(W*P*Y)) by ring,
      show 2*P*(P*W)*X=2*P*(P*(W*X)) by ring]
  omega

theorem prime_ratio (k p : ℕ) (hk : Squarefree k) (hp : Nat.Prime p) :
    ∃ N₀, ∀ N ≥ N₀, p^2*pairCount (k*p) (k*p) N ≤ pairCount k k N := by
  by_cases hs : Squarefree (k*p)
  · have nd : ¬p ∣ k := fun h =>
      Nat.squarefree_iff_prime_squarefree.mp hs p hp (Nat.mul_dvd_mul_right h p)
    have cop := (hp.coprime_iff_not_dvd.mpr nd).symm
    have he : jointWeight (k*p) = jointWeight k*(p^2+p+1) := by
      unfold jointWeight
      rw [Nat.primeFactors_mul hk.ne_zero hp.ne_zero,Finset.prod_union cop.disjoint_primeFactors,
        hp.primeFactors,Finset.prod_singleton]
    let P := p^2+p+1
    have hP : 0 < 2*P := by unfold P; omega
    obtain ⟨n,hn⟩ := relative_rate k _ hk hP
    obtain ⟨m,hm⟩ := relative_rate (k*p) _ hs hP
    refine ⟨n+m,?_⟩
    intro N hN
    have hh := (hm N (by omega)).1
    rw [he] at hh
    exact squeezing _ _ P _ _ _ (by omega) (weight_pos _ hk) (by unfold P; omega)
      (hn N (by omega)).2 hh
  · exact ⟨0,fun N _ => by rw [pair_nonsquare _ _ hs,Nat.mul_zero]; exact Nat.zero_le _⟩
end EqualRank070077

/- H1Exact -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077 FiniteSieve070077
open scoped Classical

theorem simultaneous (k z : ℕ) (hk : Squarefree k) :
    ∃ m, ∀ N ≥ m, ∀ p : ℕ, p.Prime → p ≤ z →
      p^2*pairCount (k*p) (k*p) N ≤ pairCount k k N := by
  induction z with
  | zero => exact ⟨0,fun _ _ p hp h => by have := hp.pos; omega⟩
  | succ z ih =>
    obtain ⟨m,hm⟩ := ih
    by_cases hp : (z+1).Prime
    · obtain ⟨n,hn⟩ := prime_ratio k (z+1) hk hp
      refine ⟨m+n,?_⟩
      intro N hN p h h'
      by_cases e : p=z+1
      · subst p; exact hn N (by omega)
      · exact hm N (by omega) p h (by omega)
    · exact ⟨m,fun N hN p h h' => hm N hN p h (by
        have hn : p ≠ z+1 := fun e => hp (e ▸ h)
        omega)⟩

theorem pair_card (d N : ℕ) :
    pairCount d d N =
      ((range N).filter (fun i => d ∣ atRank 2 i ∧ d ∣ atRank 3 i)).card := by
  have he (i : ℕ) : hit d (atRank 2 i)*hit d (atRank 3 i) =
      if d ∣ atRank 2 i ∧ d ∣ atRank 3 i then 1 else 0 := by
    unfold hit
    split <;> split <;> simp_all
  simp only [pairCount,he,total]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,← Finset.sum_filter]
  simp

theorem pair_official (d N : ℕ) :
    let S := fun n : ℕ => 1≤n ∧ Squarefree n
    ((range (Nat.nth S N)).filter
      (fun x => S x ∧ d∣x ∧ d∣Nat.nth IsCubefree (Nat.count S x))).card = pairCount d d N := by
  intro S
  have hs : (Set.ofPred S).Infinite := by
    unfold S
    rw [← powerFree_two]
    exact free_infinite _ (by decide)
  rw [equal_rank_count S hs (Nat.nth IsCubefree),pair_card,atRank,atRank,powerFree_two,powerFree_three]

theorem official_H1 : FiniteSieve070077.H1 := by
  intro k _ hk z M
  obtain ⟨m,hm⟩ := pair_positive k hk
  obtain ⟨n,hn⟩ := simultaneous k z hk
  refine ⟨M+m+n,by omega,?_,?_⟩
  · dsimp only
    rw [pair_official k (M+m+n)]
    exact hm _ (by omega)
  · intro p hp hz
    dsimp only
    rw [pair_official (k*p) (M+m+n),pair_official k (M+m+n)]
    exact hn _ (by omega) p hp hz
end EqualRank070077

/- LineHarmonic -/
namespace EqualRank070077
open Finset

def lineKey (Z j : ℕ) := 1+Z*j

theorem lineKey_le (Z j J : ℕ) (hZ : 0 < Z) (hj : j < J) :
    lineKey Z j ≤ Z*J := by
  have h := Nat.mul_le_mul_left Z hj
  rw [Nat.mul_succ] at h
  unfold lineKey; omega

theorem line_harmonic (n Z D : ℕ) (hZ : 0 < Z)
    (hd : ∀ j < 2^n, lineKey Z j ∣ D) :
    n*D ≤ 2*Z*∑ j ∈ range (2^n), D/lineKey Z j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht : 2^(n+1) = 2^n+2^n := by rw [pow_succ,Nat.mul_two]
    rw [ht] at hd ⊢
    rw [Nat.succ_mul,sum_range_add,Nat.mul_add]
    refine Nat.add_le_add (ih (fun j h => hd j (by omega))) ?_
    let J := 2^n
    have ha (i : ℕ) (hi : i ∈ range J) :
        D ≤ J*(2*Z*(D/lineKey Z (J+i))) := by
      have hi' : J+i < J+J := Nat.add_lt_add_left (mem_range.mp hi) _
      have hk := lineKey_le Z (J+i) (J+J) hZ hi'
      rw [← Nat.mul_assoc,show J*(2*Z)=Z*(J+J) by ring]
      exact (Nat.mul_div_cancel' (hd _ hi')).ge.trans (Nat.mul_le_mul_right _ hk)
    have hh := sum_le_sum ha
    rw [sum_const,card_range,smul_eq_mul,← Finset.mul_sum,← Finset.mul_sum] at hh
    exact Nat.le_of_mul_le_mul_left hh (Nat.pow_pos (by decide : 0 < 2))

theorem line_coprime (z B j M x r : ℕ) (hk : lineKey z.factorial j ≤ B)
    (hm : B.factorial ∣ M)
    (hx : ∀ p : ℕ, p.Prime → z < p → p ≤ B → ¬p ∣ x) :
    (lineKey z.factorial j).Coprime (x+M*r) := by
  apply Nat.coprime_of_dvd
  intro p hp hd he
  have h₁ : z < p := by
    by_contra! h
    have hz := Nat.dvd_factorial hp.pos h
    have h' := Nat.dvd_sub hd (dvd_mul_of_dvd_left hz j)
    rw [lineKey,Nat.add_sub_cancel] at h'
    exact hp.not_dvd_one h'
  have h₂ := (Nat.le_of_dvd (show 0 < lineKey z.factorial j by unfold lineKey; omega) hd).trans hk
  have hpM := (Nat.dvd_factorial hp.pos h₂).trans hm
  have h := Nat.dvd_sub he (dvd_mul_of_dvd_left hpM r)
  rw [Nat.add_sub_cancel] at h
  exact hx p hp h₁ h₂ h
end EqualRank070077

/- LinePack -/
namespace EqualRank070077
open Finset

/-- Packing by a variable number of translates. If the first coordinate
avoids all primes of the band, it and the encoded multiplier are coprime
even after translation by a multiple of the full period. -/
theorem line_pack (A : Finset ℕ) (X : ℕ → ℕ) (z B J M : ℕ)
    (hinj : Function.Injective X) (hm : B.factorial ∣ M)
    (hM : 0 < M) (hB : z.factorial * J ≤ B)
    (hx : ∀ i ∈ A, X i < M)
    (ha : ∀ i ∈ A, ∀ p : ℕ, p.Prime → z < p → p ≤ B → ¬p ∣ X i) :
    A.card * (∑ j ∈ range J, B.factorial / lineKey z.factorial j) ≤ M * B.factorial := by
  let K := lineKey z.factorial
  let D := B.factorial
  let T : Finset (Σ _ : ℕ, ℕ) := (range J).sigma fun j => range (D/K j)
  let S : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) := A.sigma fun _ => T
  let F : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun ⟨i,j,r⟩ => K j * (X i + M*r)
  have hk (j : ℕ) (h : j ∈ range J) : K j ≤ B :=
    (lineKey_le z.factorial _ _ (Nat.factorial_pos z) (mem_range.mp h)).trans hB
  have hkp (j : ℕ) : 0 < K j := by unfold K lineKey; omega
  have hc (i j r : ℕ) (hi : i ∈ A) (hj : j ∈ range J) :
      (K j).Coprime (X i + M*r) :=
    line_coprime z B j M _ _ (hk j hj) hm (ha i hi)
  have hf : Set.MapsTo F (↑S) (↑(range (M*D))) := by
    rintro ⟨i,j,r⟩ h
    obtain ⟨hi,hjr⟩ := Finset.mem_sigma.mp h
    obtain ⟨hj,hr⟩ := Finset.mem_sigma.mp hjr
    apply mem_range.mpr
    change K j * (X i + M*r) < M*D
    have ht : X i + M*r < M*(D/K j) := by
      have h' : M*(r+1) ≤ M*(D/K j) := Nat.mul_le_mul_left M (mem_range.mp hr)
      rw [Nat.mul_succ] at h'
      have : X i < M := hx i hi
      omega
    have he := Nat.mul_lt_mul_of_pos_left ht (hkp j)
    rw [Nat.mul_left_comm,Nat.mul_div_cancel' (Nat.dvd_factorial (hkp j) (hk j hj))] at he
    exact he
  have hi : Set.InjOn F (↑S) := by
    rintro ⟨i,j,r⟩ h ⟨i',j',r'⟩ h' he
    obtain ⟨hi,hjr⟩ := Finset.mem_sigma.mp h
    obtain ⟨hj,hr⟩ := Finset.mem_sigma.mp hjr
    obtain ⟨hi',hjr'⟩ := Finset.mem_sigma.mp h'
    obtain ⟨hj',hr'⟩ := Finset.mem_sigma.mp hjr'
    change K j * (X i + M*r) = K j' * (X i' + M*r') at he
    have hab : K j ∣ K j' := by
      have hh : K j ∣ K j' * (X i' + M*r') := he ▸ Nat.dvd_mul_right _ _
      -- When j differs from j', X i' still avoids every multiplier prime.
      exact (hc i' j r' hi' hj).dvd_of_dvd_mul_right hh
    have hba : K j' ∣ K j := by
      have hh : K j' ∣ K j * (X i + M*r) := he.symm ▸ Nat.dvd_mul_right _ _
      exact (hc i j' r hi hj').dvd_of_dvd_mul_right hh
    have hjj := Nat.dvd_antisymm hab hba
    have hje : j = j' := Nat.mul_left_cancel (Nat.factorial_pos z) (Nat.add_left_cancel hjj)
    subst j'
    have hxx := Nat.mul_left_cancel (hkp j) he
    have hm' := congrArg (· % M) hxx
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hx _ hi),
      Nat.mod_eq_of_lt (hx _ hi')] at hm'
    have hii : i = i' := hinj hm'
    subst i'
    have hrr := Nat.mul_left_cancel hM (Nat.add_left_cancel hxx)
    subst r'
    rfl
  have h := Finset.card_le_card_of_injOn F hf hi
  simp only [S,T,card_sigma,card_range,sum_const,smul_eq_mul] at h
  exact h
end EqualRank070077

/- RoughLine -/
namespace EqualRank070077
open Finset

/-- For an arbitrary positive integer tolerance t and any lower cutoff z,
pick one finite upper cutoff B that works for every sufficiently large N.
No distributional assertion about the avoidance set is required. -/
theorem avoiding_band (z t : ℕ) :
    ∃ B : ℕ, ∀ N ≥ B.factorial, ∀ A : Finset ℕ, A ⊆ range N →
      (∀ i ∈ A, ∀ p : ℕ, p.Prime → z < p → p ≤ B → ¬p ∣ atRank 2 i) →
      t * A.card ≤ N := by
  let Z := z.factorial
  let n := 10*Z*t
  let J := 2^n
  let B := Z * J
  let D := B.factorial
  have hZ : 0 < Z := Nat.factorial_pos z
  have hD : 0 < D := Nat.factorial_pos B
  have hd (j : ℕ) (hj : j < J) : lineKey Z j ∣ D :=
    Nat.dvd_factorial (by unfold lineKey; omega) (lineKey_le Z j J hZ hj)
  have hh := line_harmonic n Z D hZ hd
  refine ⟨B,?_⟩
  intro N hN A hA ha
  change D ≤ N at hN
  let M := D*(4*N / D + 1)
  have hm : D ∣ M := Nat.dvd_mul_right _ _
  have hm₁ : 4*N < M := by
    have h := Nat.mod_add_div (4*N) D
    have h' := Nat.mod_lt (4*N) hD
    unfold M; rw [Nat.mul_succ]; omega
  have hm₂ : M ≤ 5*N := by
    have h := Nat.mod_add_div (4*N) D
    unfold M; rw [Nat.mul_succ]; omega
  have hx (i : ℕ) (hi : i ∈ A) : atRank 2 i < M := by
    have h := (atRank_bounds 2 i (by decide)).2
    have hi' := mem_range.mp (hA hi)
    omega
  have h := line_pack A (atRank 2) z B J M
    (Nat.nth_injective (free_infinite 2 (by decide))) hm (by omega) (Nat.le_refl _) hx ha
  let L := ∑ j ∈ range J, D / lineKey Z j
  change A.card * L ≤ M*D at h
  change n * D ≤ 2*Z*L at hh
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 10) hZ) hD)
  calc
    10*Z*D*(t*A.card) = A.card*(n*D) := by unfold n; ring
    _ ≤ A.card*(2*Z*L) := Nat.mul_le_mul_left _ hh
    _ = 2*Z*(A.card*L) := by ring
    _ ≤ 2*Z*(M*D) := Nat.mul_le_mul_left _ h
    _ ≤ 2*Z*(5*N*D) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm₂)
    _ = 10*Z*D*N := by ring
end EqualRank070077

/- LineBand -/
namespace EqualRank070077
open Finset
open scoped Classical

private theorem band_telescoping (z N : ℕ) (hz : 0 < z) (f : ℕ → ℕ) (n : ℕ)
    (h : ∀ j < n, (z+j+1)^2 * f j ≤ N) :
    z*(z+n)*(∑ j ∈ range n, f j) ≤ n*N := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := ih (fun j hj => h j (by omega))
    have hx := h n (by omega)
    let q := z+n
    let S := ∑ j ∈ range n, f j
    have hc : q*(q+1)*f n ≤ N := by
      rw [pow_two] at hx
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ q))).trans hx
    rw [sum_range_succ]
    change z*(q+1)*(S+f n) ≤ (n+1)*N
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q by unfold q; omega)
    calc
      q*(z*(q+1)*(S+f n)) = (q+1)*(z*q*S) + z*(q*(q+1)*f n) := by ring
      _ ≤ (q+1)*(n*N)+z*N := Nat.add_le_add (Nat.mul_le_mul_left _ hh)
          (Nat.mul_le_mul_left _ hc)
      _ = q*((n+1)*N) := by unfold q; ring

/-- Finite simultaneous-prime budget. The upper cutoff B is fixed before
N: this is *not* a bound for moving prime tails. -/
theorem finite_joint_band (z B : ℕ) (hz : 0 < z) :
    ∃ M, ∀ N ≥ M,
      z*((range N).filter (fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ≤ B ∧
        p ∣ atRank 2 i ∧ p ∣ atRank 3 i)).card ≤ N := by
  obtain ⟨M,hM⟩ := simultaneous 1 (z+B) squarefree_one
  refine ⟨M,?_⟩
  intro N hN
  let T := fun j => (range N).filter (fun i => (z+j+1).Prime ∧
    z+j+1 ∣ atRank 2 i ∧ z+j+1 ∣ atRank 3 i)
  have hb (j : ℕ) (hj : j < B) : (z+j+1)^2 * (T j).card ≤ N := by
    by_cases hp : (z+j+1).Prime
    · have h := hM N hN _ hp (by omega)
      simp only [Nat.one_mul,pair_card,one_dvd,true_and,Finset.filter_true,card_range] at h
      simpa only [T,hp,true_and] using h
    · simp [T,hp]
  have hs := band_telescoping z N hz (fun j => (T j).card) B hb
  have hS : ((range N).filter (fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ≤ B ∧
      p ∣ atRank 2 i ∧ p ∣ atRank 3 i)) ⊆ (range B).biUnion T := by
    intro i hi
    obtain ⟨hi,p,hp,hz',hB,h₁,h₂⟩ := mem_filter.mp hi
    refine mem_biUnion.mpr ⟨p-z-1,mem_range.mpr (by omega),mem_filter.mpr ⟨hi,?_⟩⟩
    rw [show z+(p-z-1)+1=p by omega]
    exact ⟨hp,h₁,h₂⟩
  apply (Nat.mul_le_mul_left z ((card_le_card hS).trans card_biUnion_le)).trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < z+B by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (z+B) z]
  exact hs.trans (Nat.mul_le_mul_right _ (by omega))
end EqualRank070077

/- FixedLines -/
namespace EqualRank070077
open Finset
open scoped Classical

/-- All rational lines of bounded denominator at once, with no
restriction on their numerators. There is no irrationality assumption
on the ratio of the two power-free densities. -/
theorem fixed_lines (K t : ℕ) :
    ∃ M, ∀ N ≥ M, t * ((range N).filter (fun i =>
      ∃ b : ℕ, 0 < b ∧ b ≤ K ∧ atRank 2 i ∣ b * atRank 3 i)).card ≤ N := by
  let z := K+2*t+1
  obtain ⟨B,hB⟩ := avoiding_band z z
  obtain ⟨M,hM⟩ := finite_joint_band z B (by unfold z; omega)
  refine ⟨B.factorial+M,?_⟩
  intro N hN
  let T := (range N).filter (fun i =>
    ∃ b : ℕ, 0 < b ∧ b ≤ K ∧ atRank 2 i ∣ b * atRank 3 i)
  let U := (range N).filter (fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧ p ≤ B ∧
      p ∣ atRank 2 i ∧ p ∣ atRank 3 i)
  have hU : z * U.card ≤ N := hM N (by omega)
  have hT : T ⊆ range N := filter_subset _ _
  have ha (i : ℕ) (hi : i ∈ T \ U) (p : ℕ) (hp : p.Prime) (hz : z < p)
      (hbp : p ≤ B) (hd : p ∣ atRank 2 i) : False := by
    obtain ⟨hi,hu⟩ := mem_sdiff.mp hi
    obtain ⟨hir,b,hb,hk,hxy⟩ := mem_filter.mp hi
    have hnot : ¬p ∣ b := fun h => by
      have := Nat.le_of_dvd hb h
      unfold z at hz
      omega
    have hy := (hp.dvd_mul.mp (hd.trans hxy)).resolve_left hnot
    exact hu (mem_filter.mpr ⟨hir,p,hp,hz,hbp,hd,hy⟩)
  have hA := hB N (by omega) (T \ U) (sdiff_subset.trans hT) ha
  have hs : T ⊆ (T \ U) ∪ U := by
    intro i hi
    by_cases h : i ∈ U
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have hl := (card_le_card hs).trans (card_union_le _ _)
  have hm := Nat.mul_le_mul (show 2*t ≤ z by unfold z; omega) hl
  rw [Nat.mul_add,Nat.mul_assoc] at hm
  change t * T.card ≤ N
  omega
end EqualRank070077

/- SparseDenominator -/
namespace EqualRank070077
open Finset
open scoped Classical

noncomputable def rankGcd (i : ℕ) := Nat.gcd (atRank 2 i) (atRank 3 i)
noncomputable def rankDen (i : ℕ) := atRank 2 i / rankGcd i
noncomputable def rankNum (i : ℕ) := atRank 3 i / rankGcd i

theorem rank_reduced (i : ℕ) :
    0 < rankGcd i ∧ 0 < rankDen i ∧ rankDen i ∣ atRank 2 i ∧
    rankGcd i * rankDen i = atRank 2 i ∧ rankGcd i * rankNum i = atRank 3 i ∧
    (rankDen i).Coprime (rankNum i) := by
  have hx := (atRank_bounds 2 i (by decide)).1
  have hg : 0 < rankGcd i := Nat.gcd_pos_of_pos_left _ hx
  have hd : rankGcd i ∣ atRank 2 i := Nat.gcd_dvd_left _ _
  exact ⟨hg,Nat.div_pos (Nat.le_of_dvd hx hd) hg,Nat.div_dvd_of_dvd hd,
    Nat.mul_div_cancel' hd,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
    Nat.coprime_div_gcd_div_gcd hg⟩

theorem rankDen_common (i j : ℕ)
    (h : rankDen i * rankNum j = rankDen j * rankNum i) : rankDen i = rankDen j := by
  apply Nat.dvd_antisymm
  · apply (rank_reduced i).2.2.2.2.2.dvd_of_dvd_mul_right
    rw [← h]; exact dvd_mul_right _ _
  · apply (rank_reduced j).2.2.2.2.2.dvd_of_dvd_mul_right
    rw [h]; exact dvd_mul_right _ _

theorem denominator_count (s : Finset ℕ) (b N : ℕ) (hb : 0 < b)
    (hs : s ⊆ range N) (hd : ∀ i ∈ s, b ∣ atRank 2 i) :
    b*s.card ≤ 4*N := by
  let F := fun i => atRank 2 i / b - 1
  have hp (i : ℕ) (h : i ∈ s) : 1 ≤ atRank 2 i / b :=
    Nat.div_pos (Nat.le_of_dvd (atRank_bounds 2 i (by decide)).1 (hd i h)) hb
  have hm : Set.MapsTo F ↑s (↑(range (4*N/b))) := by
    intro i hi
    have h := (atRank_bounds 2 i (by decide)).2
    have hh := Nat.div_le_div_right (c:=b)
      (h.trans (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi))))
    have he := hp i hi
    apply mem_range.mpr
    unfold F; omega
  have hj : Set.InjOn F ↑s := by
    intro i hi j hj he
    have h₁ := hp i hi
    have h₂ := hp j hj
    unfold F at he
    have eq : atRank 2 i / b = atRank 2 j / b := by omega
    have h := congrArg (b * ·) eq
    rw [Nat.mul_div_cancel' (hd i hi),Nat.mul_div_cancel' (hd j hj)] at h
    exact Nat.nth_injective (free_infinite 2 (by decide)) h
  have he := Finset.card_le_card_of_injOn F hm hj
  rw [card_range] at he
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hb).mp he

def OnePerBand (K : ℕ) (s : Finset ℕ) : Prop :=
  ∀ B ≥ K, ∀ i ∈ s, B ≤ rankDen i → rankDen i < 2*B →
    ∀ j ∈ s, B ≤ rankDen j → rankDen j < 2*B → rankDen i = rankDen j

theorem separated_count (N K : ℕ) (s : Finset ℕ) (hK : 0 < K)
    (hs : s ⊆ range N) (hd : OnePerBand K s)
    (hl : ∀ i ∈ s, K ≤ rankDen i) : K*s.card ≤ 8*N := by
  suffices ∀ n B : ℕ, K ≤ B → ∀ A : Finset ℕ, A ⊆ s →
      (∀ i ∈ A, B ≤ rankDen i ∧ rankDen i < 2^n*B) → B*A.card ≤ 8*N by
    refine this (4*N) K le_rfl s (by exact fun _ h => h) (fun i hi => ⟨hl _ hi,?_⟩)
    have h₁ := Nat.div_le_self (atRank 2 i) (rankGcd i)
    have h₂ := (atRank_bounds 2 i (by decide)).2.trans
      (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
    exact (h₁.trans h₂).trans_lt (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hK))
  intro n
  induction n with
  | zero =>
    intro B hB A ha hb
    have he : A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨h,h'⟩ := hb i hi
      simp only [pow_zero,one_mul] at h'
      omega
    simp [he]
  | succ n ih =>
    intro B hB A ha hb
    let S := A.filter fun i => rankDen i < 2*B
    let T := A \ S
    have hS : S ⊆ A := filter_subset _ _
    have hT : T ⊆ A := sdiff_subset
    have ht := ih (2*B) (by omega) T (hT.trans ha) (by
      intro i hi
      obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
      have hh := (hb _ hi).2
      rw [pow_succ,Nat.mul_assoc] at hh
      exact ⟨Nat.le_of_not_gt (fun h => hnot (mem_filter.mpr ⟨hi,h⟩)),hh⟩)
    have hsc : B*S.card ≤ 4*N := by
      by_cases e : S.Nonempty
      · obtain ⟨i,hi⟩ := e
        obtain ⟨hia,hii⟩ := mem_filter.mp hi
        have hbi := (hb i hia).1
        apply (Nat.mul_le_mul_right _ hbi).trans
        apply denominator_count S (rankDen i) N (by omega) (hS.trans (ha.trans hs))
        intro j hj
        obtain ⟨hja,hjj⟩ := mem_filter.mp hj
        rw [hd B hB i (ha hia) hbi hii j (ha hja) (hb j hja).1 hjj]
        exact (rank_reduced _).2.2.1
      · simp [not_nonempty_iff_eq_empty.mp e]
    have he : S.card + T.card = A.card := by
      have hh := card_sdiff_add_card_eq_card hS
      unfold T; omega
    rw [← he,Nat.mul_add]
    rw [Nat.mul_assoc] at ht
    omega
end EqualRank070077

/- SparseLines -/
namespace EqualRank070077
open Finset
open scoped Classical

/-- Uniform over all families of rational lines, even families depending
on N. A single cutoff K₀ for dyadic separation is the only requirement. -/
theorem sparse_lines (K₀ t : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ s : Finset ℕ, s ⊆ range N →
      OnePerBand K₀ s → t*s.card ≤ N := by
  let K := K₀+16*t+1
  obtain ⟨M,hM⟩ := fixed_lines K (2*t)
  refine ⟨M,?_⟩
  intro N hN s hs hd
  let S := s.filter fun i => rankDen i < K
  let T := s \ S
  have hS : S ⊆ s := filter_subset _ _
  have hT : T ⊆ s := sdiff_subset
  have hb : 2*t*S.card ≤ N := by
    apply (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (hM _ hN)
    intro i hi
    obtain ⟨hi,hki⟩ := mem_filter.mp hi
    obtain ⟨_,hp,_,hx,hy,_⟩ := rank_reduced i
    refine mem_filter.mpr ⟨hs hi,rankDen i,hp,hki.le,rankNum i,?_⟩
    rw [← hy,← hx]
    ring
  have ht : K*T.card ≤ 8*N := by
    apply separated_count _ _ _ (by unfold K; omega) (hT.trans hs)
    · exact fun B h i hi hi₁ hi₂ j hj => hd B (by unfold K at h; omega)
        i (hT hi) hi₁ hi₂ j (hT hj)
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact Nat.le_of_not_gt (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
  have ht' := (Nat.mul_le_mul_right _ (show 16*t ≤ K by unfold K; omega)).trans ht
  rw [Nat.mul_assoc] at ht' hb
  have he : T.card + S.card = s.card := card_sdiff_add_card_eq_card hS
  rw [← he,Nat.mul_add]
  omega

/-- Strict closeness to one common rational centre forces separation
by the elementary determinant inequality. The centre is allowed to vary. -/
theorem band_of_close (K D A : ℕ) (s : Finset ℕ)
    (hc : ∀ i ∈ s, K ≤ rankDen i →
      4*rankDen i*((↑(D*rankNum i : ℕ) : ℤ) - ↑(A*rankDen i : ℕ)).natAbs < D) :
    OnePerBand K s := by
  intro B hB i hi hi₁ hi₂ j hj hj₁ hj₂
  have hci := hc i hi (hB.trans hi₁)
  have hcj := hc j hj (hB.trans hj₁)
  let E := fun i => (↑(D*rankNum i : ℕ) : ℤ) - ↑(A*rankDen i : ℕ)
  have he : (D : ℤ)*(↑(rankDen i*rankNum j : ℕ)-↑(rankDen j*rankNum i : ℕ)) =
      rankDen i * E j - rankDen j * E i := by
    unfold E
    simp only [Int.natCast_mul]
    ring
  have hh := Int.natAbs_sub_le (rankDen i * E j) (rankDen j * E i)
  rw [← he,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast] at hh
  have h₁ := (Nat.mul_le_mul_right (E j).natAbs
    (show 2*rankDen i ≤ 4*rankDen j by omega)).trans_lt hcj
  have h₂ := (Nat.mul_le_mul_right (E i).natAbs
    (show 2*rankDen j ≤ 4*rankDen i by omega)).trans_lt hci
  rw [Nat.mul_assoc] at h₁ h₂
  apply rankDen_common
  by_contra h
  have hpos : 0 < ((↑(rankDen i*rankNum j : ℕ) : ℤ)-↑(rankDen j*rankNum i : ℕ)).natAbs := by omega
  have := (Nat.le_mul_of_pos_right D hpos).trans hh
  omega

theorem close_lines (K t : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ D A : ℕ, ∀ s : Finset ℕ, s ⊆ range N →
      (∀ i ∈ s, K ≤ rankDen i →
        4*rankDen i*((↑(D*rankNum i : ℕ) : ℤ) - ↑(A*rankDen i : ℕ)).natAbs < D) →
      t*s.card ≤ N := by
  obtain ⟨M,hM⟩ := sparse_lines K t
  exact ⟨M,fun N hn D A s hs hc => hM N hn s hs (band_of_close K D A s hc)⟩
end EqualRank070077

/- PrefixCross -/
namespace EqualRank070077
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius Classical

noncomputable def prefixCount (r x : ℕ) := Nat.count (PowerFree r) (x+1)

theorem prefix_mu (r x : ℕ) (hr : 2 ≤ r) :
    stage x (fun i => entireSum μ r (i+1)) = (prefixCount r x : ℤ) := by
  rw [prefixCount,count_initial,← zsNat]
  unfold stage zs
  congr 1
  apply List.map_congr_left
  intro i _
  rw [moebius_power_free r _ (by omega) (by omega),flag]
  split <;> simp

/-- Each prefix count has a common reference density, with a uniform
square-root error simultaneously over all prefixes up to T². -/
theorem prefix_cross (r T x : ℕ) (hr : 2 ≤ r) (ht : 0 < T) (hx : x ≤ T^2) :
    ((↑(T^2 : ℕ) : ℤ)*(prefixCount r x) - (x:ℤ)*prefixCount r (T^2)).natAbs ≤ 4*T^3 := by
  let M := T^2
  let f := fun i => entireSum μ r (i+1)
  let g := fun i => divisorSum μ r T (i+1)
  have hc : Cross x M (T*(M+x)) g := by
    have h := cross_sum x M (M+x) (List.range' 1 T) (fun d i => divisorTerm μ r (i+1) d)
      (by
        intro d hd
        obtain ⟨j,_,he⟩ := List.mem_range'.mp hd
        have h := term_cross μ r 0 0 1 d 1 x M moebius_weights (by omega) (by decide)
        have hu (n : ℕ) : divisorTerm μ r n 1 = 1 := by simp [divisorTerm]
        simpa only [one_mul,zero_add,hu,mul_one] using h)
    rw [List.length_range'] at h
    exact h
  have hh (y : ℕ) (hy : y ≤ M) :
      total (List.range y) (fun i => (f i - g i).natAbs) ≤ T := by
    have h := entire_truncation μ r T 0 1 y moebius_weights hr ht (by decide)
    simp only [Nat.one_mul,Nat.zero_add] at h
    apply h.trans
    apply (Nat.div_le_div_left (Nat.le_pow (by omega)) ht).trans
    apply (Nat.div_le_div_right hy).trans
    rw [show M = T*T by rw [← pow_two],Nat.mul_div_cancel _ ht]
  have h := move_cross _ _ _ _ _ f g hc (hh x hx) (hh M le_rfl)
  unfold Cross at h
  rw [← prefix_mu r x hr,← prefix_mu r _ hr]
  apply h.trans
  calc
    _ ≤ T*(M+M)+M*T+M*T := Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _)
      (Nat.mul_le_mul_right _ hx)
    _ = 4*T^3 := by unfold M; ring
end EqualRank070077

/- RankSlope -/
namespace EqualRank070077

/-- A common rational centre works for every rank whose two values
are at most T², without either asymptotic density as an input. -/
theorem rank_slope (i T : ℕ) (ht : 0 < T) (hi : 4*(i+1) ≤ T^2) :
    rankGcd i * ((↑(prefixCount 3 (T^2)*rankNum i : ℕ) : ℤ) -
      ↑(prefixCount 2 (T^2)*rankDen i : ℕ)).natAbs ≤ 8*T^3 := by
  let D := prefixCount 3 (T^2)
  let A := prefixCount 2 (T^2)
  let C : ℤ := (↑(T^2 : ℕ) : ℤ)*↑(i+1 : ℕ)
  have hc (r : ℕ) (hr : 2 ≤ r) :
      (C - (atRank r i:ℤ) * prefixCount r (T^2)).natAbs ≤ 4*T^3 := by
    have h := prefix_cross r T (atRank r i) hr ht
      ((atRank_bounds _ _ hr).2.trans hi)
    rw [show prefixCount r (atRank r i) = i+1 from atRank_count _ _ hr] at h
    exact h
  obtain ⟨_,_,_,hx,hy,_⟩ := rank_reduced i
  have he : (rankGcd i:ℤ) * (↑(D*rankNum i : ℕ) - ↑(A*rankDen i : ℕ)) =
      (C-(atRank 2 i:ℤ)*A) - (C-(atRank 3 i:ℤ)*D) := by
    rw [← hx,← hy]
    simp only [Int.natCast_mul]
    ring
  have hh := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hh
  change rankGcd i * ((↑(D*rankNum i : ℕ) : ℤ)-↑(A*rankDen i : ℕ)).natAbs ≤ _
  rw [hh]
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add (hc 2 (by decide))
    (hc 3 (by decide))).trans (by omega))

theorem high_gcd_close (i T : ℕ) (ht : 0 < T) (hi : 4*(i+1) ≤ T^2)
    (hg : 128*T^3 < rankGcd i ^ 2) :
    4*rankDen i * ((↑(prefixCount 3 (T^2)*rankNum i : ℕ) : ℤ) -
      ↑(prefixCount 2 (T^2)*rankDen i : ℕ)).natAbs < prefixCount 3 (T^2) := by
  let D := prefixCount 3 (T^2)
  let E := ((↑(D*rankNum i : ℕ) : ℤ) - ↑(prefixCount 2 (T^2)*rankDen i : ℕ)).natAbs
  have hD : T^2 ≤ 4*D := free_quarter 3 _ (by decide)
  have hD' : 0 < D := by omega
  obtain ⟨_,_,_,hx,_,_⟩ := rank_reduced i
  have hx' := ((atRank_bounds 2 i (by decide)).2.trans hi).trans hD
  apply Nat.lt_of_mul_lt_mul_right (a := rankGcd i ^ 2)
  change 4 * rankDen i * E * rankGcd i ^ 2 < D * rankGcd i ^ 2
  calc
    _ = 4*(rankGcd i*rankDen i)*(rankGcd i*E) := by ring
    _ ≤ 4*(4*D)*(8*T^3) := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (hx.le.trans hx')) (rank_slope i T ht hi)
    _ = D*(128*T^3) := by ring
    _ < D*rankGcd i^2 := Nat.mul_lt_mul_of_pos_left hg hD'
end EqualRank070077

/- VeryLargePrime -/
namespace EqualRank070077
open Finset
open scoped Classical

theorem high_gcd_sparse (t : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ T : ℕ, 0 < T → 4*N ≤ T^2 →
      t*((range N).filter (fun i => 128*T^3 < rankGcd i ^ 2)).card ≤ N := by
  obtain ⟨M,hM⟩ := close_lines 0 t
  refine ⟨M,?_⟩
  intro N hN T ht hT
  apply hM N hN (prefixCount 3 (T^2)) (prefixCount 2 (T^2)) _ (filter_subset _ _)
  intro i hi _
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact high_gcd_close i T ht ((Nat.mul_le_mul_left 4 (mem_range.mp hi)).trans hT) hg

private theorem big_power (N T g : ℕ) (hN : 128^5 * 16^8 ≤ T) (ht : T^2 ≤ 16*N)
    (hg : N^4 < g^5) : 128*T^3 < g^2 := by
  apply (Nat.pow_lt_pow_iff_left (n := 5) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_right (a:=16^8)
  calc
    (128*T^3)^5*16^8 = T^15*(128^5*16^8) := by ring
    _ ≤ T^15*T := Nat.mul_le_mul_left _ hN
    _ = (T^2)^8 := by ring
    _ ≤ (16*N)^8 := Nat.pow_le_pow_left ht _
    _ = (N^4)^2*16^8 := by ring
    _ < (g^5)^2*16^8 := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_left hg (by decide)) (by decide)
    _ = (g^2)^5*16^8 := by ring

/-- More than a prime bound: all gcd values larger than N^(4/5)
have zero density, counting the initial segment directly. -/
theorem very_large_gcd (t : ℕ) :
    ∃ M, ∀ N ≥ M,
      t*((range N).filter (fun i => N^4 < rankGcd i ^ 5)).card ≤ N := by
  let W := 128^5 * 16^8
  obtain ⟨M,hM⟩ := high_gcd_sparse t
  refine ⟨M+W*W+1,?_⟩
  intro N hN
  let T := 2*(N.sqrt+1)
  have hn : W ≤ N.sqrt := Nat.le_sqrt.mpr ((Nat.le_add_left _ M).trans (Nat.le_of_succ_le hN))
  have hpos := Nat.sqrt_pos.mpr (show 0 < N by omega)
  have ht₁ : 4*N ≤ T^2 := by
    calc
      _ ≤ 4*(N.sqrt.succ*N.sqrt.succ) := Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt N).le
      _ = T^2 := by unfold T; rw [Nat.succ_eq_add_one]; ring
  have ht₂ : T^2 ≤ 16*N := by
    calc
      _ ≤ (4*N.sqrt)^2 := Nat.pow_le_pow_left (by unfold T; omega) _
      _ = 16*(N.sqrt*N.sqrt) := by ring
      _ ≤ 16*N := Nat.mul_le_mul_left _ (Nat.sqrt_le N)
  apply (Nat.mul_le_mul_left _ (card_le_card ?_)).trans
    (hM N (by omega) T (by unfold T; omega) ht₁)
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,big_power _ T _ (hn.trans (show N.sqrt ≤ T by unfold T; omega)) ht₂ hg⟩

theorem very_large_prime (t : ℕ) :
    ∃ M, ∀ N ≥ M, t*((range N).filter (fun i => ∃ p : ℕ, p.Prime ∧
      N^4 < p^5 ∧ p ∣ atRank 2 i ∧ p ∣ atRank 3 i)).card ≤ N := by
  obtain ⟨M,hM⟩ := very_large_gcd t
  refine ⟨M,fun N hN => (Nat.mul_le_mul_left t (card_le_card ?_)).trans (hM N hN)⟩
  intro i hi
  obtain ⟨hi,p,_,h,hx,hy⟩ := mem_filter.mp hi
  have hd : p ∣ rankGcd i := Nat.dvd_gcd hx hy
  exact mem_filter.mpr ⟨hi,h.trans_le (Nat.pow_le_pow_left
    (Nat.le_of_dvd (rank_reduced i).1 hd) _)⟩
end EqualRank070077

/- CubeMoving -/
namespace EqualRank070077

theorem moving_budget (u : ℕ) (hu : 30 ≤ u) :
    (u^605)^3 ≤ 2^(5*u^124) := by
  apply Nat.le_trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 605) 3)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.le_trans _ (show u^124 ≤ 5*u^124 by omega)
  rw [show u^124=u*u^123 by ring]
  apply Nat.mul_le_mul_left
  exact (by decide : 605*3 ≤ 30^3).trans ((Nat.pow_le_pow_left hu 3).trans
    (Nat.pow_le_pow_right (by omega) (by decide)))

theorem cube_moving_energy (u p L M : ℕ) (hu : 30 ≤ u) (hp : p.Prime)
    (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (hL : L ≤ u^202) (hM : 2^(5*u^124) ≤ M) :
    ∃ Q W : ℕ, 0 < Q ∧ u^6 * windowEnergy (PowerFree 3) p M L Q W ≤
      282*M*(Q*u^42)^2 := by
  have hu₀ : 0 < u := by omega
  let D := u^605
  have hd : D^3 ≤ M := (moving_budget u hu).trans hM
  have hd₀ : 0 < D := Nat.pow_pos hu₀
  have hm : 0 < M := (Nat.pow_pos hd₀).trans_le hd
  have hl : L ≤ p*M :=
    ((hL.trans (Nat.pow_le_pow_right hu₀ (by decide : 202 ≤ 605))).trans
      ((Nat.le_pow (by decide : 0 < 3)).trans hd)).trans (Nat.le_mul_of_pos_left _ hp.pos)
  have hlt : L < p^2 := hL.trans_lt
    ((Nat.pow_lt_pow_right (by omega : 1 < u) (by decide : 202 < 200*2)).trans_le
      (by rw [pow_mul]; exact Nat.pow_le_pow_left hp₁ 2))
  have hT : L ≤ (u^68)^3 := by
    rw [← pow_mul]
    exact hL.trans (Nat.pow_le_pow_right hu₀ (by decide))
  obtain ⟨B,hB,he⟩ := eventual_periods M p 3 D (by decide)
  let qs := powers (primeModel (fun q => Nat.Prime q ∧ q ≠ p) B) 3
  let Q := period qs
  let W := L * singleWays qs
  have hQ : M ≤ Q := (he B le_rfl).2
  have hh := multiples_window_variance p 3 D B L M (u^68) hp (by decide) hd₀ hB hT hQ
    hl (hd.trans (Nat.le_mul_of_pos_left _ hp.pos)) hlt
  have hw : p*L^2 ≤ D := by
    apply (Nat.mul_le_mul hp₂ (Nat.pow_le_pow_left hL 2)).trans
    rw [← pow_mul,← pow_add]
  have hb : ((4*u^68+2)*D + 276*p*L^2) ≤ 282*u^68*D := by
    rw [Nat.mul_assoc 276 p]
    have hv := Nat.mul_le_mul_left 276 hw
    have hc : 1 ≤ u^68 := Nat.pow_pos hu₀
    apply (Nat.add_le_add_left hv _).trans
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Q,W,hm.trans_le hQ,?_⟩
  apply Nat.le_of_mul_le_mul_right _ hd₀
  let E := windowEnergy (PowerFree 3) p M L Q W
  calc
    u^6*E*D = u^6*(E*D) := Nat.mul_assoc _ _ _
    _ ≤ u^6*(M*Q*Q*(282*u^68*D)) :=
      Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _ hb))
    _ = 282*M*Q^2*u^74*D := by ring
    _ ≤ 282*M*Q^2*u^84*D := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hu₀ (by decide)))
    _ = 282*M*(Q*u^42)^2*D := by ring
end EqualRank070077

/- MovingIncrements -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

private theorem in_common_ball (Q W R : ℕ) (X Y : ℤ) (hQ : 0 < Q)
    (hx : centered Q W X ≤ Q*R) (hy : centered Q W Y ≤ Q*R) :
    (X-Y).natAbs ≤ 2*R := by
  apply Nat.le_of_mul_le_mul_left _ hQ
  rw [← Int.natAbs_natCast Q,← Int.natAbs_mul,
    show (Q:ℤ)*(X-Y)=(Q*X-W)-(Q*Y-W) by ring,Int.natAbs_natCast]
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add hx hy).trans (by rw [Nat.mul_left_comm];omega))

/-- Prescribing both increments costs u² when all h,j ≤ u are summed.
This saves the uniqueness-of-j and squarefree deviation arguments. -/
theorem moving_increments (u p L K N M : ℕ) (s : Finset ℕ)
    (hu : 30 ≤ u) (hp : p.Prime) (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (hl₁ : u^200 ≤ L) (hl₂ : L ≤ u^202) (hk : K ≤ u^202)
    (hM : 2^(5*u^124) ≤ M) (hc : 4*N/p ≤ M)
    (hs : s ⊆ range N) (hd : ∀ i ∈ s, p ∣ a (i+1))
    (hi : ∀ i ∈ s, ∃ j, atRank 2 i + L = atRank 2 j ∧ atRank 3 i + K = atRank 3 j) :
    u^6 * s.card ≤ 450*M := by
  obtain ⟨Q,W,hQ,hE⟩ := cube_moving_energy u p K M hu hp hp₁ hp₂ hk hM
  let F := fun x => centered Q W (win (PowerFree 3) x K)
  let R := u^42
  let S := s.filter fun i => F (atRank 3 i) ≤ Q*R
  let T := s \ S
  have hS : S ⊆ s := filter_subset _ _
  have hT : T ⊆ s := sdiff_subset
  have ht : u^6 * T.card ≤ 282*M := by
    have hh := rank_transfer 3 p N M T.toList (fun x => F x ^ 2)
      (by decide) hp.pos hc T.nodup_toList
      (fun i h => mem_range.mp (hs (hT (mem_toList.mp h))))
      (fun i h => ((hit_sites p i).mp (hd i (hT (mem_toList.mp h)))).2)
    have hh' : T.card * (Q*R)^2 ≤ windowEnergy (PowerFree 3) p M K Q W := by
      rw [← length_toList,← sum_constant]
      apply Nat.le_trans _ hh
      apply sum_mono
      intro i h
      obtain ⟨h,hnot⟩ := mem_sdiff.mp (mem_toList.mp h)
      exact Nat.pow_le_pow_left (Nat.le_of_not_ge (fun le => hnot (mem_filter.mpr ⟨h,le⟩))) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.mul_pos hQ
      (show 0 < R from Nat.pow_pos (show 0 < u by omega))) (n:=2))
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hh').trans hE
  have hu' : u^6 * S.card ≤ 168*M := by
    by_cases he : S.Nonempty
    · obtain ⟨i₀,h₀⟩ := he
      let C := win (PowerFree 3) (atRank 3 i₀) K
      have hg (i : ℕ) (h : i ∈ S.toList) :
          ∃ j, atRank 2 i + L = atRank 2 j ∧ ((j:ℤ)-i-C).natAbs ≤ 2*R := by
        have hh := mem_toList.mp h
        obtain ⟨j,hj,hk'⟩ := hi i (hS hh)
        refine ⟨j,hj,?_⟩
        rw [← atRank_window 3 i j K (by decide) hk']
        exact in_common_ball Q W R _ _ hQ (mem_filter.mp hh).2 (mem_filter.mp h₀).2
      have hh := ranked_hit_bound u p L N M (2*R) C S.toList hu hp hp₁ hp₂
        hl₁ hl₂ (by unfold R; omega) hM hc S.nodup_toList
        (fun i h => mem_range.mp (hs (hS (mem_toList.mp h))))
        (fun i h => hd i (hS (mem_toList.mp h))) hg
      rw [length_toList] at hh
      exact hh
    · simp [not_nonempty_iff_eq_empty.mp he]
  have he : T.card + S.card = s.card := card_sdiff_add_card_eq_card hS
  rw [← he,Nat.mul_add]
  omega
end EqualRank070077

/- MovingCells -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

private theorem same_cell (x y p u : ℕ) (hp : 0 < p) (hu : 0 < u) (hxy : x < y)
    (hx : p ∣ x) (hy : p ∣ y) (he : x/(p*u) = y/(p*u)) :
    ∃ h < u, x + p*(h+1) = y := by
  have h₁ := Nat.lt_div_mul_add (a:=y) (Nat.mul_pos hp hu)
  rw [← he] at h₁
  have h₂ := Nat.div_mul_le_self x (p*u)
  obtain ⟨k,hk⟩ := Nat.dvd_sub hy hx
  have h₃ : k < u := Nat.lt_of_mul_lt_mul_left (by
    show p*k < p*u
    omega)
  cases k with
  | zero => simp at hk; omega
  | succ k => exact ⟨k,by omega,by omega⟩

/-- If no hit has a second hit within u multiples of p in both
coordinates, each rank is distinguished by the sum of two cell indices. -/
theorem scattered_hits (u p M N : ℕ) (s : Finset ℕ)
    (hu : 0 < u) (hp : 0 < p) (hc : 4*N/p ≤ M)
    (hs : s ⊆ range N) (hd : ∀ i ∈ s, p ∣ a (i+1))
    (hn : ∀ i ∈ s, ∀ j ∈ s, ∀ h < u, ∀ k < u,
      atRank 2 i + p*(h+1) = atRank 2 j →
      atRank 3 i + p*(k+1) = atRank 3 j → False) :
    u*s.card ≤ 2*M+u := by
  let X := fun r i => atRank r i / (p*u)
  let F := fun i => X 2 i + X 3 i
  have hm (r i : ℕ) (hr : 2 ≤ r) (hi : i ∈ s) : X r i ≤ M/u := by
    unfold X
    rw [← Nat.div_div_eq_div_mul]
    have hl := (atRank_bounds r i hr).2.trans (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
    exact Nat.div_le_div_right ((Nat.div_le_div_right hl).trans hc)
  have hF : Set.MapsTo F ↑s (↑(range (2*(M/u)+1))) := by
    intro i hi
    apply mem_range.mpr
    have := hm 2 i (by decide) hi
    have := hm 3 i (by decide) hi
    unfold F; omega
  have ht (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) (he : F i = F j) (hij : i < j) : False := by
    have h₂ : atRank 2 i < atRank 2 j := Nat.nth_strictMono (free_infinite 2 (by decide)) hij
    have h₃ : atRank 3 i < atRank 3 j := Nat.nth_strictMono (free_infinite 3 (by decide)) hij
    have hx : X 2 i ≤ X 2 j := Nat.div_le_div_right h₂.le
    have hy : X 3 i ≤ X 3 j := Nat.div_le_div_right h₃.le
    unfold F at he
    obtain ⟨hx₁,hy₁⟩ := (hit_sites p i).mp (hd i hi)
    obtain ⟨hx₂,hy₂⟩ := (hit_sites p j).mp (hd j hj)
    obtain ⟨h,hh,eh⟩ := same_cell _ _ p u hp hu h₂ hx₁ hx₂ (show X 2 i = X 2 j by omega)
    obtain ⟨k,hk,ek⟩ := same_cell _ _ p u hp hu h₃ hy₁ hy₂ (show X 3 i = X 3 j by omega)
    exact hn i hi j hj h hh k hk eh ek
  have he : Set.InjOn F ↑s := by
    intro i hi j hj h
    exact le_antisymm (Nat.le_of_not_gt (ht j i hj hi h.symm)) (Nat.le_of_not_gt (ht i j hi hj h))
  have h := Finset.card_le_card_of_injOn F hF he
  rw [card_range] at h
  apply (Nat.mul_le_mul_left u h).trans
  rw [Nat.mul_succ,Nat.mul_left_comm,Nat.mul_comm u]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)) _
end EqualRank070077

/- MovingPrime -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

theorem scaled_cover (s : Finset ℕ) (F : ℕ → Finset ℕ) (c B : ℕ)
    (h : ∀ j ∈ s, c * (F j).card ≤ B) :
    c * (s.biUnion F).card ≤ s.card * B := by
  apply (Nat.mul_le_mul_left c card_biUnion_le).trans
  rw [Finset.mul_sum]
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

theorem moving_prime (u p N M : ℕ) (hu : 30 ≤ u) (hp : p.Prime)
    (hp₁ : u^200 ≤ p) (hp₂ : p ≤ u^201)
    (hM : 2^(5*u^124) ≤ M) (hc : 4*N/p ≤ M) :
    u*((range N).filter (fun i => p ∣ a (i+1))).card ≤ 4*M := by
  let S := (range N).filter (fun i => p ∣ a (i+1))
  let F := fun h k => S.filter (fun i => ∃ j,
    atRank 2 i + p*(h+1) = atRank 2 j ∧ atRank 3 i + p*(k+1) = atRank 3 j)
  let G := fun h => (range u).biUnion (F h)
  let T := (range u).biUnion G
  let U := S \ T
  have hu₀ : 0 < u := by omega
  have hb (h : ℕ) (hh : h ∈ range u) : p*(h+1) ≤ u^202 := by
    apply (Nat.mul_le_mul hp₂ (mem_range.mp hh)).trans
    exact (pow_succ u 201).ge
  have hf (h : ℕ) (hh : h ∈ range u) (k : ℕ) (hk : k ∈ range u) :
      u^6 * (F h k).card ≤ 450*M := by
    exact moving_increments u p _ _ N M _ hu hp hp₁ hp₂
      (hp₁.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos h))) (hb h hh) (hb k hk) hM hc
      (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).1)
      (fun _ hi => (mem_filter.mp (mem_filter.mp hi).1).2)
      (fun _ hi => (mem_filter.mp hi).2)
  have hg (h : ℕ) (hh : h ∈ range u) : u^6 * (G h).card ≤ u*(450*M) := by
    simpa only [card_range] using scaled_cover _ _ _ _ (hf h hh)
  have ht : u^6*T.card ≤ u*(u*(450*M)) := by
    simpa only [card_range] using scaled_cover _ _ _ _ hg
  have hT : u*T.card ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hu₀ (n:=5))
    rw [← Nat.mul_assoc,← pow_succ]
    apply ht.trans
    rw [show u*(u*(450*M))=u^2*450*M by ring]
    apply Nat.mul_le_mul_right
    rw [show u^5=u^2*u^3 by ring]
    exact Nat.mul_le_mul_left _ ((by decide : 450 ≤ 30^3).trans (Nat.pow_le_pow_left hu _))
  have hU : u*U.card ≤ 2*M+u := by
    apply scattered_hits u p M N U hu₀ hp.pos hc
      (fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).1)
      (fun i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2)
    intro i hi j _ h hh k hk eh ek
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact hn (mem_biUnion.mpr ⟨h,mem_range.mpr hh,mem_biUnion.mpr
      ⟨k,mem_range.mpr hk,mem_filter.mpr ⟨hi,j,eh,ek⟩⟩⟩)
  have hs : S ⊆ U ∪ T := fun i hi => by
    by_cases ht : i ∈ T
    · exact mem_union_right _ ht
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,ht⟩)
  have hm : u ≤ M :=
    (Nat.le_pow (by decide : 0 < 605)).trans ((Nat.le_pow (by decide : 0 < 3)).trans
      ((moving_budget u hu).trans hM))
  apply (Nat.mul_le_mul_left u ((card_le_card hs).trans (card_union_le _ _))).trans
  rw [Nat.mul_add]
  omega
end EqualRank070077

/- MovingStripe -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

/-- A Bernoulli inequality for the discrete change of parameter. -/
theorem stripe_width (u k : ℕ) (hu : 2*k ≤ u) (hu₀ : 0 < u) :
    (u+1)^k ≤ 2*u^k ∧ u*((u+1)^k-u^k) ≤ 2*k*u^k := by
  have h : u*(u+1)^k ≤ u*u^k+k*(u+1)^k := by
    clear hu
    induction k with
    | zero => simp
    | succ k ih =>
      have he := Nat.mul_le_mul_right (u+1) ih
      rw [Nat.add_mul,Nat.mul_assoc u ((u+1)^k),Nat.mul_assoc k,
        ← pow_succ] at he
      apply he.trans
      rw [pow_succ u k,Nat.mul_add (u*u^k),Nat.mul_one,Nat.succ_mul]
      have hv : u*u^k ≤ (u+1)^(k+1) := by
        rw [Nat.mul_comm,← pow_succ]
        exact Nat.pow_le_pow_left (by omega) _
      rw [Nat.mul_assoc u (u^k)]
      omega
  have hh := Nat.mul_le_mul_right ((u+1)^k) hu
  rw [Nat.mul_assoc] at hh
  have ht : (u+1)^k ≤ 2*u^k := by
    apply Nat.le_of_mul_le_mul_left _ hu₀
    rw [Nat.mul_left_comm]; omega
  refine ⟨ht,?_⟩
  have hk := Nat.mul_le_mul_left k ht
  rw [Nat.mul_left_comm k] at hk
  rw [Nat.mul_sub,Nat.mul_assoc 2]
  omega

noncomputable def stripe (u N : ℕ) := (range N).filter fun i =>
  ∃ p : ℕ, p.Prime ∧ u^200 ≤ p ∧ p < (u+1)^200 ∧ p ∣ a (i+1)

theorem moving_stripe (u N : ℕ) (hu : 400 ≤ u) (hN : 2^(6*u^124) ≤ N) :
    u^2*(stripe u N).card ≤ 6400*N := by
  let P := u^200
  let D := (u+1)^200 - P
  let M := 4*N/P
  have hu₀ : 0 < u := by omega
  have hP : 0 < P := Nat.pow_pos hu₀
  have hM : 2^(5*u^124) ≤ M := by
    apply (Nat.le_div_iff_mul_le hP).mpr
    have hh : P ≤ 2^(u^124) := by
      apply (Nat.pow_le_pow_right hu₀ (by decide : 200 ≤ 605)).trans
      apply (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 605).trans
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [show u^124=u*u^123 by ring]
      apply Nat.mul_le_mul_left
      exact (by decide : 605 ≤ 400^2).trans ((Nat.pow_le_pow_left hu 2).trans
        (Nat.pow_le_pow_right hu₀ (by decide)))
    apply (Nat.mul_le_mul_left _ hh).trans
    rw [← pow_add,show 5*u^124+u^124=6*u^124 by omega]
    omega
  obtain ⟨h₁,h₂⟩ := stripe_width u 200 (by omega) hu₀
  let F := fun j => (range N).filter (fun i => (P+j).Prime ∧ P+j ∣ a (i+1))
  have hf (j : ℕ) (hj : j ∈ range D) : u*(F j).card ≤ 4*M := by
    by_cases hp : (P+j).Prime
    · have hj' := mem_range.mp hj
      have hh : P+j ≤ u^201 := by
        apply Nat.le_trans _ (show 2*P ≤ u^201 by
          rw [pow_succ u 200,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega))
        change (u+1)^200 ≤ 2*P at h₁
        unfold D at hj'; omega
      have h := moving_prime u (P+j) N M (by omega) hp (Nat.le_add_right _ _) hh hM
        (Nat.div_le_div_left (by omega) hP)
      simpa only [F,hp,true_and] using h
    · simp [F,hp]
  have hs : stripe u N ⊆ (range D).biUnion F := by
    intro i hi
    obtain ⟨hi,p,hp,h,h',hd⟩ := mem_filter.mp hi
    change P ≤ p at h
    refine mem_biUnion.mpr ⟨p-P,mem_range.mpr (by unfold D;omega),mem_filter.mpr ⟨hi,?_⟩⟩
    rw [Nat.add_sub_of_le h]
    exact ⟨hp,hd⟩
  have he := (Nat.mul_le_mul_left u (card_le_card hs)).trans (scaled_cover _ _ _ _ hf)
  rw [card_range] at he
  calc
    u^2*(stripe u N).card = u*(u*(stripe u N).card) := by ring
    _ ≤ u*(D*(4*M)) := Nat.mul_le_mul_left _ he
    _ = 4*(u*D)*M := by ring
    _ ≤ 4*(400*P)*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₂)
    _ = 1600*(M*P) := by ring
    _ ≤ 1600*(4*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = 6400*N := by ring
end EqualRank070077

/- SmallMoving -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

theorem floor_power_block (p k : ℕ) (hk : 0 < k) :
    ∃ u : ℕ, u^k ≤ p ∧ p < (u+1)^k := by
  have h : ∃ v : ℕ, p < v^k := ⟨p+1,(Nat.lt_succ_self _).trans_le (Nat.le_pow hk)⟩
  have h₁ := Nat.find_spec h
  have h₂ : 0 < Nat.find h := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',zero_pow hk.ne'] at h₁
    omega
  exact ⟨Nat.find h - 1, Nat.le_of_not_gt (Nat.find_min h (by omega)), by
    rw [Nat.sub_add_cancel h₂]; exact h₁⟩

def SmallPrimeRange (p N : ℕ) := 6^50 * p^31 ≤ N.log2 ^ 50

noncomputable def smallMovingHits (z N : ℕ) :=
  (range N).filter fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧ SmallPrimeRange p N ∧ p ∣ a (i+1)

private theorem reciprocal_cover (z B n : ℕ) (F : ℕ → Finset ℕ) (hz : 0 < z)
    (hb : ∀ j, (z+j+1)^2 * (F j).card ≤ B) :
    ((range n).biUnion F).card ≤ B/z := by
  apply card_biUnion_le.trans
  suffices ∑ j ∈ range n, (F j).card + B/(z+n) ≤ B/z by exact le_trans (Nat.le_add_right _ _) this
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← Nat.add_assoc z n]
    have h := hb n
    rw [pow_two,Nat.mul_comm] at h
    have he : (F n).card ≤ B/((z+n+1)*(z+n+1)) := (Nat.le_div_iff_mul_le
      (Nat.mul_pos (Nat.succ_pos (z+n)) (Nat.succ_pos (z+n)))).mpr h
    have hh := integer_tail_step B (z+n) (by omega)
    omega

/-- Complete small moving range, with an explicit summable bound.
The threshold 6*p^(31/50) ≤ log₂ N is written using only naturals. -/
theorem small_moving (z N : ℕ) (hz : 400 ≤ z) :
    z * (smallMovingHits ((z+1)^200) N).card ≤ 6400*N := by
  let F := fun j => if 2^(6*(z+j+1)^124) ≤ N then stripe (z+j+1) N else ∅
  have hf (j : ℕ) : (z+j+1)^2*(F j).card ≤ 6400*N := by
    unfold F
    split
    next h => exact moving_stripe _ _ (by omega) h
    next => simp
  have hs : smallMovingHits ((z+1)^200) N ⊆ (range (N.log2+1)).biUnion F := by
    intro i hi
    obtain ⟨hi,p,hp,hz',hb,ha⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hp'⟩ := floor_power_block p 200 (by decide)
    have hzu := (Nat.pow_lt_pow_iff_left (n:=200) (by decide)).mp (hz'.trans hp')
    have hn : N ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt (mem_range.mp hi))
    have he : 6*u^124 ≤ N.log2 := by
      apply (Nat.pow_le_pow_iff_left (n:=50) (by decide)).mp
      rw [mul_pow,← pow_mul,show 124*50 = 200*31 by decide,pow_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)).trans hb
    have hle := (Nat.le_pow (a:=u) (by decide : 0 < 124))
    refine mem_biUnion.mpr ⟨u-z-1,mem_range.mpr (by omega),?_⟩
    unfold F
    rw [show z+(u-z-1)+1=u by omega,if_pos ((Nat.le_log2 hn).mp he)]
    exact mem_filter.mpr ⟨hi,p,hp,hu,hp',ha⟩
  rw [Nat.mul_comm z]
  exact (Nat.le_div_iff_mul_le (by omega : 0 < z)).mp
    ((card_le_card hs).trans (reciprocal_cover _ _ _ F (by omega) hf))
end EqualRank070077

/- MediumSlope -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

def slopeError (A D x y : ℕ) : ℤ := (D:ℤ)*y - (A:ℤ)*x
noncomputable def rankError (A D i : ℕ) :=
  slopeError A D (atRank 2 i) (atRank 3 i)
def Captured (A D x y : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < b ∧ b*y = a*x ∧ 4*b * (slopeError A D b a).natAbs < D

/-- Removing all exactly resonant lines costs zero density even if
the centre A/D varies with N. -/
theorem captured_sparse (t : ℕ) :
    ∃ M, ∀ N ≥ M, ∀ A D : ℕ,
      t*((range N).filter (fun i => Captured A D (atRank 2 i) (atRank 3 i))).card ≤ N := by
  obtain ⟨M,hM⟩ := close_lines 0 t
  refine ⟨M,?_⟩
  intro N hN A D
  apply hM _ hN D A _ (filter_subset _ _)
  intro i hi _
  obtain ⟨_,a,b,hb,he,h⟩ := mem_filter.mp hi
  obtain ⟨hg,_,_,hx,hy,hcop⟩ := rank_reduced i
  have hs : b * rankNum i = a * rankDen i := by
    rw [← hy,← hx,Nat.mul_left_comm b,Nat.mul_left_comm a] at he
    exact Nat.mul_left_cancel hg he
  have hd := hcop.dvd_of_dvd_mul_right (show rankDen i ∣ b * rankNum i by
    rw [hs]; exact dvd_mul_left _ _)
  have hle := Nat.le_of_dvd hb hd
  have hh : (b:ℤ)*(↑(D*rankNum i : ℕ)-↑(A*rankDen i : ℕ)) =
      (rankDen i : ℤ)*slopeError A D b a := by
    have hh' := congrArg (fun x : ℕ => (x:ℤ)) hs
    simp only [Int.natCast_mul] at hh' ⊢
    unfold slopeError
    rw [mul_sub, mul_left_comm (b:ℤ),hh']
    ring
  have hl := congrArg Int.natAbs hh
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at hl
  apply Nat.lt_of_le_of_lt _ h
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hle)
  exact Nat.le_of_mul_le_mul_left (hl.le.trans (Nat.mul_le_mul_right _ hle)) hb

theorem slope_increment (A D i j p a b : ℕ)
    (hx : atRank 2 i + p*b = atRank 2 j)
    (hy : atRank 3 i + p*a = atRank 3 j) :
    rankError A D j - rankError A D i = (p:ℤ) * slopeError A D b a := by
  unfold rankError slopeError
  rw [← hx,← hy]
  simp only [Int.natCast_add,Int.natCast_mul]
  ring

/-- An observed pair supplies its own small rational approximation.
There is no Dirichlet approximation or choice of denominators here. -/
theorem slope_approx (A D i j p a b P J T : ℕ)
    (hp : P ≤ p) (hD : 0 < D) (hb : b ≤ J) (hr : 8*J*T < P)
    (hx : atRank 2 i + p*b = atRank 2 j)
    (hy : atRank 3 i + p*a = atRank 3 j)
    (hd : (rankError A D j - rankError A D i).natAbs ≤ 2*D*T) :
    4*b*(slopeError A D b a).natAbs < D := by
  rw [slope_increment A D i j p a b hx hy,Int.natAbs_mul,Int.natAbs_natCast] at hd
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  calc
    _ = 4*b*(p*(slopeError A D b a).natAbs) := by ring
    _ ≤ 4*J*(2*D*T) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hd
    _ = 8*J*T*D := by ring
    _ < p*D := Nat.mul_lt_mul_of_pos_right (hr.trans_le hp) hD
end EqualRank070077

/- MediumWidth -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

noncomputable def determinant (a b i : ℕ) : ℤ :=
  (b:ℤ)*atRank 3 i - (a:ℤ)*atRank 2 i

theorem det_width (A D P J T p a b i j x y : ℕ) (hp : P ≤ p) (hP : 0 < P) (hD : 0 < D)
    (hx : atRank 2 i + p*b = atRank 2 j)
    (hy : atRank 3 i + p*a = atRank 3 j)
    (h₁ : (rankError A D j - rankError A D i).natAbs ≤ 2*D*T)
    (h₂ : (rankError A D x - rankError A D y).natAbs ≤ 2*D*T)
    (h₃ : ((atRank 2 x:ℤ) - atRank 2 y).natAbs ≤ P*J)
    (h₄ : p*b ≤ P*J) :
    (determinant a b x - determinant a b y).natAbs ≤ 4*J*T := by
  have he : ((D:ℤ)*p)*(determinant a b x - determinant a b y) =
      (↑(p*b : ℕ):ℤ) * (rankError A D x - rankError A D y) -
      ((atRank 2 x:ℤ)-atRank 2 y)*(rankError A D j - rankError A D i) := by
    rw [slope_increment A D i j p a b hx hy,Int.natCast_mul]
    unfold determinant rankError slopeError
    ring
  have hu := Int.natAbs_sub_le
    ((↑(p*b : ℕ):ℤ) * (rankError A D x - rankError A D y))
    (((atRank 2 x:ℤ)-atRank 2 y)*(rankError A D j - rankError A D i))
  rw [← he,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,
    Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast] at hu
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hD (hP.trans_le hp))
  apply hu.trans
  calc
    _ ≤ P*J*(2*D*T)+P*J*(2*D*T) :=
      Nat.add_le_add (Nat.mul_le_mul h₄ h₂) (Nat.mul_le_mul h₃ h₁)
    _ = D*P*(4*J*T) := by ring
    _ ≤ D*p*(4*J*T) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)

theorem prime_count_le (w N : ℕ) (hn : 0 < N) (hw : w ≤ 32*N^2) :
    w.primeFactors.card ≤ 2*N.log2+7 := by
  by_cases h : w = 0
  · simp [h]
  have hp := Finset.pow_card_le_prod w.primeFactors (fun p => p) 2
    (fun p h => (Nat.mem_primeFactors.mp h).1.two_le)
  have hh := hp.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _))
  have ht : N < 2^(N.log2+1) := (Nat.log2_lt hn.ne').mp (by omega)
  have hu : 32*N^2 ≤ 2^(2*N.log2+7) := by
    apply (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left ht.le 2)).trans
    rw [show 32=2^5 by decide,← pow_mul,← pow_add,show 5+(N.log2+1)*2=2*N.log2+7 by omega]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hh.trans (hw.trans hu))

theorem hit_divides_det (p a b i : ℕ) (hp : p ∣ OMA.S_oeis_a070077.a (i+1)) :
    p ∣ (determinant a b i).natAbs := by
  obtain ⟨hx,hy⟩ := (hit_sites p i).mp hp
  have h : (p:ℤ) ∣ determinant a b i :=
    dvd_sub (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hy) _)
      (dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hx) _)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
end EqualRank070077

/- MediumFibres -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

theorem narrow_image (s : Finset ℕ) (F : ℕ → ℕ) (B : ℕ)
    (h : ∀ i ∈ s, ∀ j ∈ s, F i ≤ F j+B) :
    (s.image F).card ≤ B+1 := by
  by_cases hn : (s.image F).Nonempty
  · let m := (s.image F).min' hn
    obtain ⟨j,hj,hj'⟩ := mem_image.mp (min'_mem _ hn)
    have hp : s.image F ⊆ (range (B+1)).image (fun x => m+x) := by
      intro x hx
      have h₀ : m ≤ x := min'_le _ _ hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have h₁ : F i ≤ m+B := by rw [← show F j = m from hj']; exact h _ hi _ hj
      exact mem_image.mpr ⟨F i-m,mem_range.mpr (by omega),Nat.add_sub_of_le h₀⟩
    exact ((card_le_card hp).trans card_image_le).trans (card_range _).le
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem block_fibre (s : Finset ℕ) (P J p : ℕ) (hP : 0 < P) (hp : P ≤ p)
    (hx : ∀ i ∈ s, ∀ j ∈ s, atRank 2 i ≤ atRank 2 j + P*J)
    (hd : ∀ i ∈ s, p ∣ atRank 2 i) :
    s.card ≤ J+1 := by
  let F := fun i => atRank 2 i / p
  have he (i : ℕ) (hi : i ∈ s) : p*F i = atRank 2 i := Nat.mul_div_cancel' (hd i hi)
  have hi : Set.InjOn F ↑s := by
    intro i hi j hj h
    apply Nat.nth_injective (free_infinite 2 (by decide))
    change atRank 2 i = atRank 2 j
    rw [← he i hi,← he j hj,h]
  rw [← card_image_of_injOn hi]
  apply narrow_image
  intro i hi j hj
  apply Nat.le_of_mul_le_mul_left _ (hP.trans_le hp)
  rw [Nat.mul_add,he i hi,he j hj]
  exact (hx i hi j hj).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) _)

theorem determinant_count (N P J T a b : ℕ) (s : Finset ℕ)
    (hn : 0 < N) (hP : 0 < P) (ha : a ≤ 4*N) (hb : b ≤ 4*N)
    (hs : s ⊆ range N) (hh : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p ∣ OMA.S_oeis_a070077.a (i+1))
    (hx : ∀ i ∈ s, ∀ j ∈ s, atRank 2 i ≤ atRank 2 j + P*J)
    (hz : ∀ i ∈ s, determinant a b i ≠ 0)
    (hw : ∀ i ∈ s, ∀ j ∈ s, (determinant a b i - determinant a b j).natAbs ≤ 4*J*T) :
    s.card ≤ (4*J*T+1)*((2*N.log2+7)*(J+1)) := by
  let W := fun i => (determinant a b i).natAbs
  let F := fun p => s.filter fun i => P ≤ p ∧ p ∣ OMA.S_oeis_a070077.a (i+1)
  let G := fun w : ℕ => w.primeFactors.biUnion F
  have hF (p : ℕ) : (F p).card ≤ J+1 := by
    by_cases hp : P ≤ p
    · apply block_fibre _ _ _ p hP hp
      · exact fun i hi j hj => hx i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
      exact fun i hi => ((hit_sites p i).mp (mem_filter.mp hi).2.2).1
    · simp [F,hp]
  have hG (w : ℕ) (hw : w ∈ s.image W) : (G w).card ≤ (2*N.log2+7)*(J+1) := by
    have h : w.primeFactors.card ≤ 2*N.log2+7 := by
      apply prime_count_le w N hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      have h₁ := (atRank_bounds 2 i (by decide)).2.trans
        (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
      have h₂ := (atRank_bounds 3 i (by decide)).2.trans
        (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
      unfold W determinant
      apply (Int.natAbs_sub_le _ _).trans
      simp only [Int.natAbs_mul,Int.natAbs_natCast]
      exact (Nat.add_le_add (Nat.mul_le_mul hb h₂) (Nat.mul_le_mul ha h₁)).trans (by ring_nf;exact le_rfl)
    have ht := scaled_cover w.primeFactors F 1 (J+1) (by simpa only [one_mul] using
      (fun p (_ : p ∈ w.primeFactors) => hF p))
    rw [one_mul] at ht
    exact ht.trans (Nat.mul_le_mul_right _ h)
  have hW : (s.image W).card ≤ 4*J*T+1 := by
    apply narrow_image
    intro i hi j hj
    have h := hw i hi j hj
    unfold W
    omega
  have hc : s ⊆ (s.image W).biUnion G := by
    intro i hi
    obtain ⟨p,hp,hp',hd⟩ := hh _ hi
    have hn' : W i ≠ 0 := by unfold W; exact Int.natAbs_ne_zero.mpr (hz i hi)
    exact mem_biUnion.mpr ⟨W i,mem_image_of_mem _ hi,mem_biUnion.mpr
      ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hit_divides_det _ _ _ _ hd,hn'⟩,
       mem_filter.mpr ⟨hi,hp',hd⟩⟩⟩
  have ht := scaled_cover (s.image W) G 1 _ (by simpa only [one_mul] using hG)
  rw [one_mul] at ht
  exact ((card_le_card hc).trans ht).trans (Nat.mul_le_mul_right _ hW)
end EqualRank070077

/- MediumBlock -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

/-- Deterministic rank block dichotomy. A repeated prime itself
produces the rational approximation, so no Diophantine approximation
theorem is required. The only removed lines are uniformly sparse. -/
theorem regular_block_count (N A D P J T : ℕ) (s : Finset ℕ)
    (hn : 0 < N) (hP : 0 < P) (hD : 0 < D) (hr : 8*J*T < P)
    (hs : s ⊆ range N)
    (hh : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p < 2*P ∧ p ∣ a (i+1))
    (hx : ∀ i ∈ s, ∀ j ∈ s, atRank 2 i ≤ atRank 2 j + P*J)
    (he : ∀ i ∈ s, ∀ j ∈ s, (rankError A D i - rankError A D j).natAbs ≤ 2*D*T)
    (hc : ∀ i ∈ s, ¬Captured A D (atRank 2 i) (atRank 3 i)) :
    s.card ≤ 2*P + (4*J*T+1)*((2*N.log2+7)*(J+1)) := by
  choose! f hf using hh
  by_cases h : Set.InjOn f ↑s
  · have hm : Set.MapsTo f ↑s (↑(range (2*P))) :=
      fun i hi => mem_range.mpr (hf i hi).2.2.1
    exact (card_le_card_of_injOn f hm h).trans ((card_range _).le.trans (Nat.le_add_right _ _))
  have hex : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ f i = f j := by
    by_contra! ht
    exact h (fun i hi j hj heq => le_antisymm
      (Nat.le_of_not_gt (fun hji => ht j hj i hi hji heq.symm))
      (Nat.le_of_not_gt (fun hij => ht i hi j hj hij heq)))
  obtain ⟨i,hi,j,hj,hij,heq⟩ := hex
  let p := f i
  obtain ⟨hpp,hp,_,hid⟩ := hf i hi
  obtain ⟨hxi,hyi⟩ := (hit_sites p i).mp hid
  have hjd : p ∣ a (j+1) := by unfold p;rw [heq];exact (hf j hj).2.2.2
  obtain ⟨hxj,hyj⟩ := (hit_sites p j).mp hjd
  have h₂ : atRank 2 i < atRank 2 j := Nat.nth_strictMono (free_infinite 2 (by decide)) hij
  have h₃ : atRank 3 i < atRank 3 j := Nat.nth_strictMono (free_infinite 3 (by decide)) hij
  obtain ⟨b,hb⟩ := Nat.dvd_sub hxj hxi
  obtain ⟨c,ha⟩ := Nat.dvd_sub hyj hyi
  have hb₀ : 0 < b := Nat.pos_of_mul_pos_left (hb ▸ Nat.sub_pos_of_lt h₂)
  have hx' : atRank 2 i + p*b = atRank 2 j := by omega
  have hy' : atRank 3 i + p*c = atRank 3 j := by omega
  have hh' : p*b ≤ P*J := by have := hx j hj i hi;omega
  have hbj : b ≤ J := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right b (show P ≤ p from hp)).trans hh') hP
  have h₀ := slope_approx A D i j p c b P J T hp hD hbj hr hx' hy' (he j hj i hi)
  have hsize (r v : ℕ) (hr : 2 ≤ r) (hv : p*v ≤ atRank r j) : v ≤ 4*N :=
    ((Nat.le_mul_of_pos_left v hpp.pos).trans hv).trans
      (((atRank_bounds r j hr).2).trans (Nat.mul_le_mul_left 4 (mem_range.mp (hs hj))))
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply determinant_count N P J T c b s hn hP
    (hsize 3 c (by decide) (by omega)) (hsize 2 b (by decide) (by omega)) hs
    (fun i hi => ⟨f i,(hf i hi).1,(hf i hi).2.1,(hf i hi).2.2.2⟩) hx
  · intro x hx he
    apply hc x hx
    refine ⟨c,b,hb₀,?_,h₀⟩
    unfold determinant at he
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,Int.natCast_mul]
    omega
  · intro x hxs y hys
    apply det_width A D P J T p c b i j x y hp hP hD hx' hy'
      (he j hj i hi) (he x hxs y hys) _ hh'
    have := hx x hxs y hys
    have := hx y hys x hxs
    omega
end EqualRank070077

/- PrefixPhase -/
namespace EqualRank070077
open Finset
open scoped Classical

theorem prefix_phase (r D B X : ℕ) (hr : 2 ≤ r) (hD : 0 < D)
    (hB : D ≤ B) (hx : D^3 ≤ X)
    (hm : X ≤ period (powers (primeModel Nat.Prime B) r)) :
    let qs := powers (primeModel Nat.Prime B) r
    let M := period qs
    ((M:ℤ)*prefixCount r X - (X:ℤ)*singleWays qs).natAbs * D ≤ 46*X*M := by
  let ps := primeModel Nat.Prime B
  let qs := powers ps r
  let M := period qs
  have hp (q : ℕ) (hq : q ∈ qs) : 2 ≤ q := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact ((primeModel_good Nat.Prime B D hB).1 p hp).two_le.trans (Nat.le_pow (by omega))
  have he : modelPair ps r 0 0 0 = singleWays qs := by
    unfold modelPair
    simp only [survives_idem]
    exact phase_single qs 0 hp
  have hs : pairStage (PowerFree r) 0 0 1 X = (prefixCount r X:ℤ) := by
    rw [prefixCount,count_initial,← zsNat]
    unfold pairStage stage zs
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Nat.one_mul,Nat.zero_add,flag]
    split <;> simp
  have hc := all_prime_transfer r D B 0 0 0 X hr hD hB le_rfl le_rfl
  dsimp only at hc
  rw [hs,he] at hc
  apply (Nat.mul_le_mul_right D hc).trans
  simpa only [Nat.mul_one] using budget_scale D r 0 1 X M hr hD hm
    (Nat.zero_le _) (by simpa using hx)

theorem biased_to_actual (X M A W Q D L : ℕ) (Y : ℤ)
    (hx : 0 < X) (hd : 0 < D) (hb : 46*L ≤ D*Q)
    (he : ((M:ℤ)*A-(X:ℤ)*W).natAbs * D ≤ 46*X*M)
    (h : 2*Q*X < centered X (L*A) Y) :
    M*Q ≤ centered M (L*W) Y := by
  by_contra! hh
  have hm : 0 < M := Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt hh)
  have hb' : L*((M:ℤ)*A-(X:ℤ)*W).natAbs ≤ X*(M*Q) := by
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ he).trans
    calc
      L*(46*X*M) = X*M*(46*L) := by ring
      _ ≤ X*M*(D*Q) := Nat.mul_le_mul_left _ hb
      _ = X*(M*Q)*D := by ring
  have hh' := Nat.mul_lt_mul_of_pos_left hh hx
  have ht := Nat.mul_lt_mul_of_pos_left h hm
  unfold centered at ht hh'
  rw [← Int.natAbs_natCast M,← Int.natAbs_mul,
    show (M:ℤ)*((X:ℤ)*Y-L*A)=(X:ℤ)*((M:ℤ)*Y-L*W)-L*((M:ℤ)*A-X*W) by ring,
    Int.natAbs_natCast] at ht
  have hu := ht.trans_le (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    show M*(2*Q*X)=2*(X*(M*Q)) by ring] at hu
  omega
end EqualRank070077

/- BadSites -/
namespace EqualRank070077
open Finset
open scoped Classical

noncomputable def badSites (r X L Q : ℕ) :=
  (range X).filter fun n =>
    2*Q*X < centered X ((L:ℤ)*prefixCount r X) (win (PowerFree r) (n+1) L)

theorem bad_sites_energy (r X L Q D T : ℕ) (hr : 2 ≤ r) (hD : 0 < D)
    (hX : D^3 ≤ X) (hL : L ≤ X) (ht : L ≤ T^r) (hb : 46*L ≤ D*Q) :
    Q^2 * (badSites r X L Q).card * D ≤ X*(2*T*D+138*L^2) := by
  obtain ⟨B,hB,he⟩ := eventual_periods X 1 r D (by omega)
  let qs := powers (primeModel Nat.Prime B) r
  let M := period qs
  let W := singleWays qs
  let F := fun n => centered M ((L:ℤ)*W) (win (PowerFree r) (n+1) L)^2
  let s := badSites r X L Q
  have hm : X ≤ M := (he B le_rfl).1
  have hx := (Nat.pow_pos hD).trans_le hX
  have hM := hx.trans_le hm
  have h := prefix_phase r D B X hr hD hB hX hm
  have ht₁ : s.card * (M*Q)^2 ≤ windowEnergy (PowerFree r) 1 X L M (L*W) := by
    rw [← length_toList,← sum_constant]
    have hs : s.toList ⊆ List.range X := by
      intro n hn; exact List.mem_range.mpr (mem_range.mp (mem_filter.mp (mem_toList.mp hn)).1)
    apply Nat.le_trans _ (show total (List.range X) F ≤ _ by
      unfold windowEnergy; simp only [one_mul,Int.natCast_mul]; exact le_rfl)
    apply Nat.le_trans _ (total_subset _ _ F s.nodup_toList hs)
    apply sum_mono
    intro n hn
    have hh := (mem_filter.mp (mem_toList.mp hn)).2
    exact Nat.pow_le_pow_left (biased_to_actual _ _ _ _ _ _ _ _ hx hD hb h hh) _
  have hv := natural_window_variance r D B L X T hr hD hB ht hm hL hX
  have h' := (Nat.mul_le_mul_right D ht₁).trans hv
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hM hM)
  calc
    M*M*(Q^2*s.card*D) = s.card*(M*Q)^2*D := by ring
    _ ≤ X*M*M*(2*T*D+138*L^2) := h'
    _ = M*M*(X*(2*T*D+138*L^2)) := by ring

theorem uniform_bad_sites (r X H L Q D T J : ℕ) (hr : 2 ≤ r)
    (hD : 0 < D) (hQ : 0 < Q)
    (hX : D^3 ≤ X) (hH : H ≤ X) (hL : L ≤ H) (ht : H ≤ T^2)
    (ht₀ : 0 < T) (hb : 46*H ≤ D*Q)
    (h₁ : J^2*T ≤ Q^2) (h₂ : J^2*H^2 ≤ Q^2*D) :
    J^2 * (badSites r X L Q).card ≤ 140*X := by
  have h := bad_sites_energy r X L Q D T hr hD hX (hL.trans hH)
    ((hL.trans ht).trans (Nat.pow_le_pow_right ht₀ hr)) ((Nat.mul_le_mul_left _ hL).trans hb)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos hQ (n:=2)) hD)
  let S := (badSites r X L Q).card
  calc
    Q^2*D*(J^2*S) = J^2*(Q^2*S*D) := by ring
    _ ≤ J^2*(X*(2*T*D+138*L^2)) := Nat.mul_le_mul_left _ h
    _ = X*(2*(J^2*T)*D+138*(J^2*L^2)) := by ring
    _ ≤ X*(2*Q^2*D+138*(Q^2*D)) := Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)) (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)).trans h₂)))
    _ = Q^2*D*(140*X) := by ring
end EqualRank070077

/- BadPairs -/
namespace EqualRank070077
open Finset
open scoped Classical

noncomputable def orderedBad (r N H Q : ℕ) :=
  ((range N) ×ˢ (range N)).filter fun z =>
    z.1 < z.2 ∧ atRank r z.2 ≤ atRank r z.1+H ∧
    atRank r z.1-1 ∈ badSites r (4*N) (atRank r z.2-atRank r z.1) Q

theorem order_bad_count (r N H Q J : ℕ) (hr : 2 ≤ r) (hH : 0 < H)
    (hb : ∀ L ≤ H, J^2*(badSites r (4*N) L Q).card ≤ 140*(4*N)) :
    J^2 * (orderedBad r N H Q).card ≤ 1120*N*H := by
  let F : ℕ × ℕ → (Σ _ : ℕ, ℕ) :=
    fun z => ⟨atRank r z.2 - atRank r z.1,atRank r z.1-1⟩
  let S := orderedBad r N H Q
  let T : Finset (Σ _ : ℕ, ℕ) := (range (H+1)).sigma (fun L => badSites r (4*N) L Q)
  have hm : Set.MapsTo F ↑S ↑T := by
    rintro ⟨i,j⟩ hi
    obtain ⟨_,_,h₁,h₂⟩ := mem_filter.mp hi
    exact mem_sigma.mpr ⟨mem_range.mpr (show atRank r j - atRank r i < H+1 by
      change atRank r j ≤ atRank r i+H at h₁;omega),h₂⟩
  have hj : Set.InjOn F ↑S := by
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk he
    have hij : atRank r i < atRank r j :=
      Nat.nth_strictMono (free_infinite _ hr) (mem_filter.mp hi).2.1
    have hkl : atRank r k < atRank r l :=
      Nat.nth_strictMono (free_infinite _ hr) (mem_filter.mp hk).2.1
    have h₁ : atRank r j - atRank r i = atRank r l - atRank r k := congrArg Sigma.fst he
    have h₂ : atRank r i - 1 = atRank r k - 1 := congrArg (fun z => z.2) he
    have := (atRank_bounds r i hr).1
    have := (atRank_bounds r k hr).1
    have ht : Function.Injective (atRank r) := Nat.nth_injective (free_infinite r hr)
    exact Prod.ext (ht (show atRank r i = atRank r k by omega))
      (ht (show atRank r j = atRank r l by omega))
  apply (Nat.mul_le_mul_left _ (card_le_card_of_injOn F hm hj)).trans
  unfold T
  rw [card_sigma,mul_sum]
  apply (sum_le_sum (fun i hi => hb i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  rw [sum_const,card_range,smul_eq_mul]
  calc
    _ ≤ (2*H)*(140*(4*N)) := Nat.mul_le_mul_right _ (by omega)
    _ = 1120*N*H := by ring

theorem good_increment (r i j H N Q : ℕ) (hr : 2 ≤ r)
    (hij : i < j) (hj : j < N) (hw : atRank r j ≤ atRank r i+H)
    (hg : (i,j) ∉ orderedBad r N H Q) :
    centered (4*N) (((atRank r j:ℤ)-atRank r i)*prefixCount r (4*N)) ((j:ℤ)-i) ≤ 2*Q*(4*N) := by
  have hi : i < N := hij.trans hj
  let x := atRank r i
  let L := atRank r j - x
  have h₀ : x < atRank r j := Nat.nth_strictMono (free_infinite _ hr) hij
  have h₁ : 1 ≤ x := (atRank_bounds _ _ hr).1
  have h₂ : x ≤ 4*N := (atRank_bounds _ _ hr).2.trans (Nat.mul_le_mul_left _ hi)
  have hn : x-1 ∉ badSites r (4*N) L Q := fun h =>
    hg (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩,hij,hw,h⟩)
  have hh : centered (4*N) ((L:ℤ)*prefixCount r (4*N)) (win (PowerFree r) (x-1+1) L) ≤ 2*Q*(4*N) :=
    Nat.le_of_not_gt (fun h => hn (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩))
  rw [Nat.sub_add_cancel h₁,show x = atRank r i from rfl,
    atRank_window r i j L hr (Nat.add_sub_of_le h₀.le),
    show (L:ℤ) = (atRank r j:ℤ)-atRank r i from Int.natCast_sub h₀.le] at hh
  exact hh
end EqualRank070077

/- RegularPairs -/
namespace EqualRank070077
open Finset
open scoped Classical

noncomputable def rankCell (H i : ℕ) :=
  atRank 2 i/H + atRank 3 i/H

theorem same_rank_cell (i j H : ℕ) (hH : 0 < H)
    (he : rankCell H i = rankCell H j) :
    atRank 2 j ≤ atRank 2 i + H ∧ atRank 3 j ≤ atRank 3 i + H := by
  rcases Nat.le_total j i with h|h
  · exact ⟨(Nat.nth_strictMono (free_infinite 2 (by decide))).monotone h |>.trans
      (Nat.le_add_right _ _), (Nat.nth_strictMono (free_infinite 3 (by decide))).monotone h
      |>.trans (Nat.le_add_right _ _)⟩
  have hx : atRank 2 i/H ≤ atRank 2 j/H := Nat.div_le_div_right
    ((Nat.nth_strictMono (free_infinite 2 (by decide))).monotone h)
  have hy : atRank 3 i/H ≤ atRank 3 j/H := Nat.div_le_div_right
    ((Nat.nth_strictMono (free_infinite 3 (by decide))).monotone h)
  unfold rankCell at he
  have h₁ := Nat.lt_div_mul_add (a:=atRank 2 j) hH
  have h₂ := Nat.lt_div_mul_add (a:=atRank 3 j) hH
  rw [show atRank 2 j/H = atRank 2 i/H by omega] at h₁
  rw [show atRank 3 j/H = atRank 3 i/H by omega] at h₂
  have := Nat.div_mul_le_self (atRank 2 i) H
  have := Nat.div_mul_le_self (atRank 3 i) H
  omega

noncomputable def exceptionalPairs (N H Q : ℕ) :=
  let S := orderedBad 2 N H Q ∪ orderedBad 3 N H Q
  S ∪ S.image Prod.swap

theorem exceptional_count (N H Q J : ℕ) (hH : 0 < H)
    (hb : ∀ r ≥ 2, ∀ L ≤ H, J^2*(badSites r (4*N) L Q).card ≤ 140*(4*N)) :
    J^2 * (exceptionalPairs N H Q).card ≤ 4480*N*H := by
  let S := orderedBad 2 N H Q ∪ orderedBad 3 N H Q
  have ht := Nat.mul_le_mul_left (J^2)
    (card_union_le (orderedBad 2 N H Q) (orderedBad 3 N H Q))
  rw [Nat.mul_add] at ht
  have hs : J^2 * S.card ≤ 2240*N*H := by
    have := order_bad_count 2 N H Q J (by decide) hH (hb 2 (by decide))
    have := order_bad_count 3 N H Q J (by decide) hH (hb 3 (by decide))
    rw [Nat.mul_assoc 2240]
    unfold S
    apply ht.trans
    apply Nat.le_trans (Nat.add_le_add (order_bad_count 2 N H Q J (by decide) hH (hb 2 (by decide)))
      (order_bad_count 3 N H Q J (by decide) hH (hb 3 (by decide))))
    exact Nat.le_of_eq (by ring)
  have h := Nat.mul_le_mul_left (J^2) ((card_union_le S (S.image Prod.swap)).trans
    (Nat.add_le_add_left card_image_le S.card))
  apply h.trans
  rw [Nat.mul_add]
  exact (Nat.add_le_add hs hs).trans (Nat.le_of_eq (by ring))

theorem regular_error (N H Q i j : ℕ) (hH : 0 < H) (hi : i < N) (hj : j < N)
    (hc : rankCell H i = rankCell H j) (hg : (i,j) ∉ exceptionalPairs N H Q) :
    let A := prefixCount 2 (4*N)
    let D := prefixCount 3 (4*N)
    (rankError A D i - rankError A D j).natAbs ≤ D*(16*Q) := by
  let A := prefixCount 2 (4*N)
  let D := prefixCount 3 (4*N)
  have hD : N ≤ D := by have : 4*N ≤ 4*D := free_quarter 3 (4*N) (by decide);omega
  have aux (i j : ℕ) (hij : i < j) (hj : j < N) (hc : rankCell H i = rankCell H j)
      (hg : (i,j) ∉ orderedBad 2 N H Q ∪ orderedBad 3 N H Q) :
      (rankError A D i - rankError A D j).natAbs ≤ D*(16*Q) := by
    obtain ⟨hx,hy⟩ := same_rank_cell _ _ _ hH hc
    have h₁ := good_increment 2 i j H N Q (by decide) hij hj hx
      (fun h => hg (mem_union_left _ h))
    have h₂ := good_increment 3 i j H N Q (by decide) hij hj hy
      (fun h => hg (mem_union_right _ h))
    let C := (↑(4*N : ℕ):ℤ)*((j:ℤ)-i)
    have he : rankError A D i - rankError A D j =
        (C-((atRank 3 j:ℤ)-atRank 3 i)*D) - (C-((atRank 2 j:ℤ)-atRank 2 i)*A) := by
      unfold rankError slopeError
      ring
    rw [he]
    apply (Int.natAbs_sub_le _ _).trans
    apply (Nat.add_le_add h₂ h₁).trans
    rw [show 2*Q*(4*N)+2*Q*(4*N)=N*(16*Q) by ring]
    exact Nat.mul_le_mul_right _ hD
  rcases lt_trichotomy i j with h|h|h
  · exact aux i j h hj hc (fun ht => hg (mem_union_left _ ht))
  · subst j; simp
  · have hh := aux j i h hi hc.symm
      (fun ht => hg (mem_union_right _ (mem_image.mpr ⟨(j,i),ht,rfl⟩)))
    change (rankError A D i - rankError A D j).natAbs ≤ D*(16*Q)
    omega
end EqualRank070077

/- CellAveraging -/
namespace EqualRank070077
open Finset
open scoped Classical

private theorem square_averaging (P B s e : ℕ) (h : s*s ≤ s*B + e) :
    P*s ≤ P*(P+B)+e := by
  rcases Nat.le_total s (P+B) with h'|h'
  · exact (Nat.mul_le_mul_left _ h').trans (Nat.le_add_right _ _)
  have hh := (Nat.mul_le_mul_left s h').trans h
  rw [Nat.mul_add,Nat.mul_comm s P] at hh
  omega

/-- Averaging without selecting a special anchor. Each regular
neighbourhood has size ≤ B; all exceptional pairs are charged once. -/
theorem average_cells (P B L : ℕ) (s : Finset ℕ) (E : Finset (ℕ × ℕ)) (f : ℕ → ℕ)
    (hl : ∀ i ∈ s, f i < L)
    (hb : ∀ i ∈ s, (s.filter (fun j => f j = f i ∧ (i,j) ∉ E)).card ≤ B) :
    P*s.card ≤ L*(P*(P+B))+E.card := by
  let R := fun i => (E.filter (fun z => z.1 = i)).card
  let S := fun c => s.filter fun i => f i = c
  have hh (c i : ℕ) (hi : i ∈ S c) : (S c).card ≤ B+R i := by
    let U := (S c).filter (fun j => (i,j) ∈ E)
    let V := s.filter (fun j => f j = f i ∧ (i,j) ∉ E)
    have hp : S c ⊆ V ∪ U := by
      intro j hj
      by_cases h : (i,j) ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨hj,h⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hj).1,
        (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm,h⟩)
    have he : U.card ≤ R i := by
      apply card_le_card_of_injOn (fun j => (i,j))
      · exact fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩
      · exact fun _ _ _ _ he => congrArg Prod.snd he
    exact ((card_le_card hp).trans (card_union_le _ _)).trans
      (Nat.add_le_add (hb i (mem_filter.mp hi).1) he)
  have hcell (c : ℕ) :
      P*(S c).card ≤ P*(P+B) + (E.filter (fun z => f z.1 = c)).card := by
    apply square_averaging
    have ht := sum_le_sum (hh c)
    rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul] at ht
    apply ht.trans
    apply Nat.add_le_add_left
    unfold R
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_le_card (fun z hz =>
      mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp (mem_filter.mp hz).2).2⟩)
  have h := sum_le_sum (s := range L) (fun c _ => hcell c)
  unfold S at h
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,card_range,
    ← card_eq_sum_card_fiberwise (show Set.MapsTo f ↑s ↑(range L)
      from fun i hi => mem_range.mpr (hl i hi)),
    sum_card_fiberwise_eq_card_filter E (range L) (fun z => f z.1)] at h
  exact h.trans (Nat.add_le_add_left (card_filter_le _ _) _)
end EqualRank070077

/- MediumBand -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

noncomputable def resonance (N i : ℕ) :=
  Captured (prefixCount 2 (4*N)) (prefixCount 3 (4*N)) (atRank 2 i) (atRank 3 i)

private theorem sum_cell_budget (N H J P s e : ℕ)
    (hp : 0 < P) (hj : 0 < J) (hh : H=P*J) (hn : H ≤ N)
    (he : J^2*e ≤ 4480*N*H) (hc : P*s ≤ (8*N/H+1)*(P*(P+3*P))+e) :
    J*s ≤ 4516*N := by
  have hL : (8*N/H+1)*H ≤ 9*N := by
    rw [Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self (8*N) H
    omega
  have hH : 0 < H := hh.symm ▸ Nat.mul_pos hp hj
  apply Nat.le_of_mul_le_mul_left _ hH
  calc
    H*(J*s) = J^2*(P*s) := by rw [hh];ring
    _ ≤ J^2*((8*N/H+1)*(P*(P+3*P))+e) := Nat.mul_le_mul_left _ hc
    _ = 4*((8*N/H+1)*H)*H + J^2*e := by rw [hh];ring
    _ ≤ 4*(9*N)*H + 4480*N*H :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)) he
    _ = H*(4516*N) := by ring

/-- True moving-prime band, with no block regularity assumption.
The resonances removed are independent of every band parameter. -/
theorem medium_band_count (N P J Q : ℕ) (s : Finset ℕ)
    (hp : 0 < P) (hj : 0 < J) (hn : P*J ≤ N)
    (hr : 8*J*(16*Q) < P)
    (hw : (4*J*(16*Q)+1)*((2*N.log2+7)*(J+1)) ≤ P)
    (hb : ∀ r ≥ 2, ∀ L ≤ P*J, J^2*(badSites r (4*N) L Q).card ≤ 140*(4*N))
    (hs : s ⊆ range N) (ha : ∀ i ∈ s, ¬resonance N i)
    (hh : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p < 2*P ∧ p ∣ a (i+1)) :
    J*s.card ≤ 4516*N := by
  let H := P*J
  let A := prefixCount 2 (4*N)
  let D := prefixCount 3 (4*N)
  have hH : 0 < H := Nat.mul_pos hp hj
  have hN := hH.trans_le hn
  have hD : 0 < D := by have : 4*N ≤ 4*D := free_quarter 3 (4*N) (by decide);omega
  let E := exceptionalPairs N H Q
  have he : J^2 * E.card ≤ 4480*N*H := exceptional_count N H Q J hH hb
  apply sum_cell_budget N H J P _ _ hp hj rfl hn he
  apply average_cells P (3*P) _ s E (rankCell H)
  · intro i hi
    have hx := (atRank_bounds 2 i (by decide)).2.trans
      (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
    have hy := (atRank_bounds 3 i (by decide)).2.trans
      (Nat.mul_le_mul_left 4 (mem_range.mp (hs hi)))
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le hH).mpr
    rw [rankCell,Nat.add_mul]
    have := Nat.div_mul_le_self (atRank 2 i) H
    have := Nat.div_mul_le_self (atRank 3 i) H
    omega
  intro i hi
  let U := s.filter (fun j => rankCell H j = rankCell H i ∧ (i,j) ∉ E)
  have hU : U ⊆ s := filter_subset _ _
  have hg (j : ℕ) (hj : j ∈ U) :
      (rankError A D i - rankError A D j).natAbs ≤ D*(16*Q) :=
    regular_error N H Q i j hH (mem_range.mp (hs hi)) (mem_range.mp (hs (hU hj)))
      (mem_filter.mp hj).2.1.symm (mem_filter.mp hj).2.2
  apply Nat.le_trans _ (show 2*P+(4*J*(16*Q)+1)*((2*N.log2+7)*(J+1)) ≤ 3*P by omega)
  apply regular_block_count N A D P J (16*Q) U hN hp hD hr (hU.trans hs)
    (fun j hj => hh j (hU hj)) _ _ (fun j hj => ha j (hU hj))
  · intro j hj k hk
    exact (same_rank_cell k j H hH
      ((mem_filter.mp hk).2.1.trans (mem_filter.mp hj).2.1.symm)).1
  · intro j hj k hk
    have := hg j hj
    have := hg k hk
    rw [Nat.mul_assoc 2]; omega
end EqualRank070077

/- MediumScale -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

private theorem absorb_const (u a b : ℕ) (hu : 400 ≤ u) (h : 0 < a) (hb : b ≤ 399) :
    b*a+1 ≤ u*a := by
  have := Nat.mul_le_mul_right a (show b+1 ≤ u by omega)
  rw [Nat.succ_mul] at this
  omega

theorem medium_scale (N P u d q l : ℕ) (s : Finset ℕ)
    (hu : 400 ≤ u) (hp : u^200 ≤ P) (hp' : P ≤ u^201)
    (hn : u^250 ≤ N) (hd : (u^d)^3 ≤ N) (hl : N.log2 ≤ u^l)
    (h₁ : 204 ≤ d+q) (h₂ : 106 ≤ q*2) (h₃ : 410 ≤ q*2+d) (h₄ : q+l+7 ≤ 200)
    (hs : s ⊆ range N) (ha : ∀ i ∈ s, ¬resonance N i)
    (hh : ∀ i ∈ s, ∃ p : ℕ, p.Prime ∧ P ≤ p ∧ p < 2*P ∧ p ∣ a (i+1)) :
    u^2*s.card ≤ 4516*N := by
  have hu₀ : 0 < u := by omega
  have hH : P*u^2 ≤ u^203 :=
    (Nat.mul_le_mul_right _ hp').trans ((pow_add u 201 2).ge)
  have hN := hH.trans ((Nat.pow_le_pow_right hu₀ (by decide : 203 ≤ 250)).trans hn)
  have hJ : 0 < u^2 := Nat.pow_pos hu₀
  have hQ : 0 < u^q := Nat.pow_pos hu₀
  have hD : 0 < u^d := Nat.pow_pos hu₀
  have hA : 4*u^2*(16*u^q)+1 ≤ u^(1+(2+q)) := by
    rw [pow_add u 1,pow_one,pow_add u 2,show 4*u^2*(16*u^q)=64*(u^2*u^q) by ring]
    exact absorb_const _ _ _ hu (Nat.mul_pos hJ hQ) (by decide)
  have hB : 2*N.log2+7 ≤ u^(1+l) := by
    have hh := Nat.mul_le_mul_right (u^l) hu
    have hp : 0 < u^l := Nat.pow_pos hu₀
    rw [pow_add,pow_one]; omega
  have hC : u^2+1 ≤ u^3 := by
    have he := absorb_const u (u^2) 1 hu hJ (by decide)
    rw [Nat.one_mul,Nat.mul_comm u,← pow_succ] at he
    exact he
  have hw := Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
  rw [← pow_add,← pow_add] at hw
  apply medium_band_count N P _ (u^q) s ((Nat.pow_pos hu₀).trans_le hp) hJ hN _ _ _ hs ha hh
  · calc
      8*u^2*(16*u^q) = 128*(u^2*u^q) := by ring
      _ ≤ u*(u^2*u^q) := Nat.mul_le_mul_right _ (by omega)
      _ = u^(1+(2+q)) := by rw [pow_add,pow_one,pow_add]
      _ < P := (Nat.pow_lt_pow_right (by omega : 1 < u) (by omega : 1+(2+q) < 200)).trans_le hp
  · exact hw.trans ((Nat.pow_le_pow_right hu₀ (by omega : 1+(2+q)+(1+l+3) ≤ 200)).trans hp)
  intro r hr L hL
  apply uniform_bad_sites r (4*N) (P*u^2) L _ (u^d) (u^102) _ hr hD hQ
    (hd.trans (by omega)) (hN.trans (by omega)) hL ?_ (Nat.pow_pos hu₀) ?_ ?_ ?_
  · rw [← pow_mul]
    exact hH.trans (Nat.pow_le_pow_right hu₀ (by decide))
  · calc
      46*(P*u^2) ≤ u*u^203 := Nat.mul_le_mul (by omega) hH
      _ = u^204 := by rw [Nat.mul_comm,← pow_succ]
      _ ≤ u^d*u^q := by rw [← pow_add];exact Nat.pow_le_pow_right hu₀ h₁
  · rw [← pow_mul,← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right hu₀ h₂
  · apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2)).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hu₀ h₃
end EqualRank070077

/- MediumDyadic -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

private theorem dyadic_root (k : ℕ) (hk : 40000 ≤ k) :
    ∃ u : ℕ, 3000 ≤ u ∧ k ≤ u ∧ u^200 ≤ 2^k ∧ 2^k ≤ u^201 := by
  let n := k/200
  have hn : 200 ≤ n := by unfold n;omega
  have h : ∀ j ≥ 200, 200*(j+1) ≤ 2^j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ];omega
  have ht := h n hn
  have hl : n*200 ≤ k := Nat.div_mul_le_self _ _
  have hu : k ≤ 200*(n+1) := (Nat.lt_mul_div_succ k (by decide : 0 < 200)).le
  refine ⟨2^n,by omega,hu.trans ht,?_,?_⟩
  · rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hl
  · rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)

def MediumPrimeRange (p N : ℕ) := ¬ SmallPrimeRange p N ∧ p^5 ≤ N^4

noncomputable def mediumDyadic (k N : ℕ) :=
  (range N).filter fun i => ¬resonance N i ∧
    ∃ p : ℕ, p.Prime ∧ 2^k ≤ p ∧ p < 2*2^k ∧ p ∣ a (i+1) ∧ MediumPrimeRange p N

theorem medium_dyadic (k N : ℕ) (hk : 40000 ≤ k) :
    k^2 * (mediumDyadic k N).card ≤ 4516*N := by
  let s := mediumDyadic k N
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    obtain ⟨hni,_,p,hp,hp₁,hp₂,_,hlog,hp₅⟩ := mem_filter.mp hi
    obtain ⟨u,hu,hku,h₁,h₂⟩ := dyadic_root k hk
    have hn : 0 < N := Nat.zero_lt_of_lt (mem_range.mp hni)
    have hu₀ : 0 < u := by omega
    have hn' : u^250 ≤ N := by
      apply (Nat.pow_le_pow_iff_left (n:=4) (by decide)).mp
      rw [← pow_mul,show 250*4 = 200*5 by decide,pow_mul]
      exact (Nat.pow_le_pow_left (h₁.trans hp₁) _).trans hp₅
    have hh (j : ℕ) (hj : j ∈ s) :
        ∃ p : ℕ, p.Prime ∧ 2^k ≤ p ∧ p < 2*2^k ∧ p ∣ a (j+1) := by
      obtain ⟨_,_,p,hp,h₁,h₂,hd,_⟩ := mem_filter.mp hj
      exact ⟨p,hp,h₁,h₂,hd⟩
    have ha (j : ℕ) (hj : j ∈ s) : ¬resonance N j := (mem_filter.mp hj).2.1
    have hsub : s ⊆ range N := filter_subset _ _
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hku 2)).trans
    by_cases h : u^3000 ≤ N
    · have hl : N.log2 ≤ u^127 := by
        apply (Nat.pow_le_pow_iff_left (n:=50) (by decide)).mp
        have ht : p ≤ u^202 := by
          rw [pow_succ u 201,Nat.mul_comm]
          exact hp₂.le.trans (Nat.mul_le_mul (by omega) h₂)
        apply (Nat.le_of_not_ge hlog).trans
        apply (Nat.mul_le_mul (Nat.pow_le_pow_left (show 6 ≤ u by omega) 50)
          (Nat.pow_le_pow_left ht 31)).trans
        rw [← pow_mul,← pow_add,← pow_mul]
        exact Nat.pow_le_pow_right hu₀ (by decide)
      have hd : (u^410)^3 ≤ N := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right hu₀ (by decide : 410*3 ≤ 3000)).trans h
      exact medium_scale N (2^k) u 410 56 127 s (by omega) h₁ h₂ hn' hd hl
        (by decide) (by decide) (by decide) (by decide) hsub ha hh
    · have hl : N.log2 ≤ u^2 := by
        apply Nat.le_of_lt
        apply (Nat.log2_lt hn.ne').mpr
        apply (Nat.lt_of_not_ge h).trans_le
        apply (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) 3000).trans
        rw [← pow_mul,pow_two]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hu)
      have hd : (u^80)^3 ≤ N := by
        rw [← pow_mul]
        exact (Nat.pow_le_pow_right hu₀ (by decide : 80*3 ≤ 250)).trans hn'
      exact medium_scale N (2^k) u 80 180 2 s (by omega) h₁ h₂ hn' hd hl
        (by decide) (by decide) (by decide) (by decide) hsub ha hh
  · change k^2*s.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hs]
end EqualRank070077

/- MediumSum -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

noncomputable def mediumHits (z N : ℕ) :=
  (range N).filter fun i => ¬resonance N i ∧
    ∃ p : ℕ, p.Prime ∧ 2^(z+1) ≤ p ∧ p ∣ a (i+1) ∧ MediumPrimeRange p N

theorem medium_sum (z N : ℕ) (hz : 40000 ≤ z) :
    z*(mediumHits z N).card ≤ 4516*N := by
  let F := fun j => mediumDyadic (z+j+1) N
  have hs : mediumHits z N ⊆ (range (4*N+1)).biUnion F := by
    intro i hi
    obtain ⟨hi,hc,p,hp,hp₁,ha,hr⟩ := mem_filter.mp hi
    have hd := ((hit_sites p i).mp ha).1
    have hle := (Nat.le_of_dvd (atRank_bounds 2 i (by decide)).1 hd).trans
      ((atRank_bounds 2 i (by decide)).2.trans (Nat.mul_le_mul_left _ (mem_range.mp hi)))
    let k := p.log2
    have hk : z+1 ≤ k := (Nat.le_log2 hp.ne_zero).mpr hp₁
    have h₁ : 2^k ≤ p := Nat.log2_self_le hp.ne_zero
    have h₂ : p < 2*2^k := by
      rw [Nat.mul_comm,← pow_succ]
      exact (Nat.log2_lt hp.ne_zero).mp (Nat.lt_succ_self _)
    have : k ≤ 4*N := (Nat.lt_two_pow_self.le.trans h₁).trans hle
    refine mem_biUnion.mpr ⟨k-z-1,mem_range.mpr (by omega),?_⟩
    unfold F
    rw [show z+(k-z-1)+1=k by omega]
    exact mem_filter.mpr ⟨hi,hc,p,hp,h₁,h₂,ha,hr⟩
  have hsum (n : ℕ) : (∑ j ∈ range n, (F j).card) + 4516*N/(z+n) ≤ 4516*N/z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,← Nat.add_assoc z n]
      have h := medium_dyadic (z+n+1) N (by omega)
      rw [pow_two,Nat.mul_comm] at h
      have he : (F n).card ≤ 4516*N/((z+n+1)*(z+n+1)) :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.succ_pos (z+n)) (Nat.succ_pos (z+n)))).mpr h
      have hh := integer_tail_step (4516*N) (z+n) (by omega)
      omega
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < z)).mp
  exact ((card_le_card hs).trans card_biUnion_le).trans
    ((Nat.le_add_right _ _).trans (hsum (4*N+1)))
end EqualRank070077

/- MovingTail -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

noncomputable def tailHits (Z N : ℕ) :=
  (range N).filter fun i => ∃ p : ℕ, p.Prime ∧ Z < p ∧ p ∣ a (i+1)

/-- The full moving-prime tail at equal rank tends to zero in upper density.
The cutoff Z is chosen before N. -/
theorem moving_tail (t : ℕ) :
    ∃ Z M : ℕ, ∀ N ≥ M, t*(tailHits Z N).card ≤ N := by
  let z := 40000*(t+1)
  let Z := (z+1)^200 + 2^(z+1)
  have hz : 40000 ≤ z := by unfold z;omega
  obtain ⟨M₁,h₁⟩ := very_large_prime z
  obtain ⟨M₂,h₂⟩ := captured_sparse z
  refine ⟨Z,M₁+M₂,?_⟩
  intro N hN
  let S := smallMovingHits ((z+1)^200) N
  let T := mediumHits z N
  let U := (range N).filter fun i => resonance N i
  let V := (range N).filter fun i => ∃ p : ℕ, p.Prime ∧ N^4 < p^5 ∧
    p ∣ atRank 2 i ∧ p ∣ atRank 3 i
  have hs : z*S.card ≤ 6400*N := small_moving z N (by omega)
  have ht : z*T.card ≤ 4516*N := medium_sum z N hz
  have hu : z*U.card ≤ N := h₂ N (by omega) _ _
  have hv : z*V.card ≤ N := h₁ N (by omega)
  have hsub : tailHits Z N ⊆ (S ∪ T) ∪ (U ∪ V) := by
    intro i hi
    obtain ⟨hi,p,hp,h,ha⟩ := mem_filter.mp hi
    by_cases hc : resonance N i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hi,hc⟩))
    by_cases hb : SmallPrimeRange p N
    · have hp₀ : (z+1)^200 < p := (Nat.le_add_right _ _).trans_lt h
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,p,hp,hp₀,hb,ha⟩))
    rcases le_or_gt (p^5) (N^4) with h₅|h₅
    · have hp₀ : 2^(z+1) ≤ p := (Nat.le_add_left _ _).trans h.le
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,hc,p,hp,hp₀,ha,hb,h₅⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨hi,p,hp,h₅,(hit_sites p i).mp ha⟩))
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    (card_union_le S T) (card_union_le U V)))
  have h' := Nat.mul_le_mul (show 40000*t ≤ z by unfold z;omega) h
  rw [Nat.mul_assoc 40000,Nat.mul_add z,Nat.mul_add z,Nat.mul_add z] at h'
  omega
end EqualRank070077

/- H2Exact -/
namespace EqualRank070077
open Finset OMA.S_oeis_a070077
open scoped Classical

theorem h2_ranked (k : ℕ) (hk : Squarefree k) :
    ∃ z M : ℕ, ∀ N ≥ M,
      let F := (range N).filter (fun i => k ∣ atRank 2 i ∧ k ∣ atRank 3 i)
      8*(F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧
        k*p ∣ atRank 2 i ∧ k*p ∣ atRank 3 i)).card ≤ F.card := by
  let W := jointWeight k
  have hw : 0 < W := weight_pos k hk
  obtain ⟨z,M,h⟩ := moving_tail (16*W)
  obtain ⟨m,hm⟩ := relative_rate k 2 hk (by decide)
  refine ⟨z,M+m,?_⟩
  intro N hN
  let F := (range N).filter (fun i => k ∣ atRank 2 i ∧ k ∣ atRank 3 i)
  let G := F.filter (fun i => ∃ p : ℕ, p.Prime ∧ z < p ∧
    k*p ∣ atRank 2 i ∧ k*p ∣ atRank 3 i)
  have hs : G ⊆ tailHits z N := by
    intro i hi
    obtain ⟨hi,p,hp,hz,hx,hy⟩ := mem_filter.mp hi
    have hd : p ∣ k*p := dvd_mul_left _ _
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1,p,hp,hz,
      (hit_sites _ _).mpr ⟨hd.trans hx,hd.trans hy⟩⟩
  have h₁ := (Nat.mul_le_mul_left _ (card_le_card hs)).trans (h N (by omega))
  have h₂ := (hm N (by omega)).2
  rw [pair_card] at h₂
  change 2*N ≤ 2*(W*F.card)+N at h₂
  change 8*G.card ≤ F.card
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0 < 2 by decide) hw)
  rw [show 2*W*(8*G.card)=16*W*G.card by ring,Nat.mul_assoc 2]
  omega

theorem official_H2 : FiniteSieve070077.H2 := by
  intro k _ hk
  have h := h2_ranked k hk
  simp only [atRank,powerFree_two,powerFree_three] at h
  exact h
end EqualRank070077

theorem OMA.solution : type_of% @OMA.S_oeis_a070077.main :=
  FiniteSieve070077.main EqualRank070077.official_H1 EqualRank070077.official_H2
