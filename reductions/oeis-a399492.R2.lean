import OMAStatements.S_oeis_a399492

/-!
# Second moments for the A399492 recurrence

Write F(n,D) for occurrences of a gap D among the first n gaps.
Write B(n,D) for nonadjacent pairs of vertices at distance D among
the first n+1 vertices. The echo at a query of gap D has cost at most
1+F(n,D)+B(n,D) through this prefix. Group by D and use
F(n,D)*B(n,D) ≤ F(n,D)^2+B(n,D)^2.

H1 bounds collisions between query gaps. The unconditional first part of
energyBounds shows that H1 follows asymptotically from the conjecture.
H2 bounds collisions among nonadjacent representations at the distinct
queried lengths.

The array recurrence and adjacent-pair splitting follow Yu Masumoto's
formalization in https://github.com/lefttosolve2/open-math-agents/pull/124713.
-/

open Finset Filter OMA.S_oeis_a399492
open scoped Asymptotics

namespace OMA.R_oeis_a399492_R2

section
/-- Second moment of the query-gap multiplicities. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    (∑ D ∈ (range n).image (fun i => a (i+1) - a i),
      ((range n).filter fun i => a (i+1) - a i = D).card ^ 2) ≤
      C * n * (n.sqrt + 1)

/-- Second moment of the counts of longer representations at queried lengths. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ,
    (∑ D ∈ (range n).image (fun i => a (i+1) - a i),
      (((range (n+1) ×ˢ range (n+1)).filter fun z : ℕ × ℕ =>
        z.1 < z.2 ∧ a z.2 - a z.1 = D).filter fun z => ¬z.2 = z.1 + 1).card ^ 2) ≤
      C * n * (n.sqrt + 1)

end

set_option maxHeartbeats 1500000 in
theorem energyBounds :
    (∀ n : ℕ,
      (∑ D ∈ (range n).image (fun i => a (i+1)-a i),
        ((range n).filter fun i => a (i+1)-a i=D).card^2) ≤ 2*a (n+1)) ∧
    (H1 → H2 → type_of% @OMA.S_oeis_a399492.main) := by
  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  let frequency (N D : ℕ) : ℕ := ((range N).filter fun i => gap i=D).card

  let longPairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    (pairs N D).filter fun z => ¬z.2=z.1+1

  have echo_split (N D : ℕ) :
      (pairs N D).card=frequency N D+(longPairs N D).card := by
    have bij : ((pairs N D).filter fun z => z.2=z.1+1).card=frequency N D := by
      apply card_bij (fun z _ => z.1)
      · intro z hz
        obtain ⟨base,eq⟩ := mem_filter.mp hz
        obtain ⟨bounds,lt,dx⟩ := mem_filter.mp base
        have j := mem_range.mp (mem_product.mp bounds).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [gap,eq] using dx⟩
      · intro z hz w hw eq
        have l := (mem_filter.mp hz).2
        have r := (mem_filter.mp hw).2
        exact Prod.ext eq (by omega)
      · intro i hi
        obtain ⟨mem,eq⟩ := mem_filter.mp hi
        have h := mem_range.mp mem
        refine ⟨(i,i+1),mem_filter.mpr ⟨mem_filter.mpr ⟨?_,by omega,eq⟩,rfl⟩,rfl⟩
        exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    exact (card_filter_add_card_filter_not (s:=pairs N D) (fun z => z.2=z.1+1)).symm.trans (by rw [bij])


  let support (n : ℕ) := (range n).image gap

  have frequency_step (n D : ℕ) :
      frequency (n+1) D = frequency n D + if gap n=D then 1 else 0 := by
    simp only [frequency, range_add_one, filter_insert]
    by_cases eq : gap n=D
    · simp [eq, mem_filter]
    · simp [eq]

  let energy (n : ℕ) := ∑ D ∈ support n, (frequency n D)^2

  have energy_step (n : ℕ) :
      energy (n+1) = energy n + 2*frequency n (gap n)+1 := by
    let D := gap n
    let other := (support n).erase D
    have hnot : D ∉ other := by simp [other]
    have hinsert : insert D other = support (n+1) := by
      rw [show support (n+1) = insert D (support n) by
        simp [support, D, range_add_one]]
      ext e
      simp [other]
      tauto
    have hsame : (∑ e ∈ other, (frequency (n+1) e)^2) =
        ∑ e ∈ other, (frequency n e)^2 := by
      apply sum_congr rfl
      intro e he
      have ne := (mem_erase.mp he).1
      rw [frequency_step, if_neg (Ne.symm ne), add_zero]
    have hold : energy n = (frequency n D)^2 +
        ∑ e ∈ other, (frequency n e)^2 := by
      by_cases hD : D ∈ support n
      · change (∑ e ∈ support n, (frequency n e)^2) = _
        conv_lhs => rw [← insert_erase hD]
        exact sum_insert hnot
      · have hz : frequency n D = 0 := by
          apply card_eq_zero.mpr
          apply eq_empty_iff_forall_notMem.mpr
          intro i hi
          obtain ⟨hRange, eq⟩ := mem_filter.mp hi
          exact hD (mem_image.mpr ⟨i, hRange, eq⟩)
        simp [energy, hz, other, erase_eq_of_notMem hD]
    change (∑ e ∈ support (n+1), (frequency (n+1) e)^2) = _
    rw [← hinsert, sum_insert hnot, hsame, frequency_step, if_pos rfl, hold]
    ring

  refine ⟨?_, ?_⟩
  · change ∀ n, energy n ≤ 2*a (n+1)
    intro n
    induction n with
    | zero => simp [energy, support]
    | succ n ih =>
      change energy (n+1) ≤ 2*a (n+2)
      rw [energy_step]
      have h := next_eq n
      rw [echo_split, frequency_step, if_pos rfl] at h
      omega
  rintro ⟨A, hA⟩ ⟨B, hB⟩

  have telescope (n : ℕ) : 1 + ∑ i ∈ range n, gap (i+1) = a (n+1) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [sum_range_succ, ← Nat.add_assoc, ih]
      have h := advance (n+1)
      change a (n+1)+(a (n+1+1)-a (n+1))=a (n+1+1)
      omega

  have grouped (n : ℕ) :
      (∑ i ∈ range n, gap (i+1)) ≤
        ∑ D ∈ support n, (frequency n D + 2 * (frequency n D)^2 + (longPairs n D).card^2) := by
    rw [← sum_fiberwise_of_maps_to (g := gap) (t := support n)
      (fun i hi => mem_image_of_mem gap hi)]
    apply sum_le_sum
    intro D _
    let row := (range n).filter (fun i => gap i = D)
    change (∑ i ∈ row, gap (i+1)) ≤ _
    have row_bound (i : ℕ) (hi : i ∈ row) :
        gap (i+1) ≤ 1+frequency n D+(longPairs n D).card := by
      obtain ⟨hil, hD⟩ := mem_filter.mp hi
      have h : i+1 ≤ n := mem_range.mp hil
      have sub : pairs (i+1) D ⊆ pairs n D := by
        apply filter_subset_filter
        exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
      rw [step, hD, Nat.add_assoc, ← echo_split]
      exact Nat.add_le_add_left (card_le_card sub) 1
    calc
      _ ≤ ∑ _i ∈ row, (1+frequency n D+(longPairs n D).card) :=
        sum_le_sum row_bound
      _ = frequency n D * (1+frequency n D+(longPairs n D).card) := by
        simp only [sum_const, smul_eq_mul, row, frequency]
      _ ≤ _ := by nlinarith only [sq_nonneg ((frequency n D : ℤ) - (longPairs n D).card)]

  have frequencies (n : ℕ) : (∑ D ∈ support n, frequency n D) = n := by
    simp only [frequency, card_eq_sum_ones]
    rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem gap hi)]
    simp

  have bound (n : ℕ) : a n ≤ 1+n+(2*A+B)*n*(n.sqrt+1) := by
    have f := hA n
    have b := hB n
    change (∑ D ∈ support n, (frequency n D)^2) ≤ A * n * (n.sqrt+1) at f
    change (∑ D ∈ support n, (longPairs n D).card^2) ≤ B * n * (n.sqrt+1) at b
    have g := grouped n
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, frequencies] at g
    calc
      a n ≤ a (n+1) := (advance n).le
      _ = 1 + ∑ i ∈ range n, gap (i+1) := (telescope n).symm
      _ ≤ 1+(n+2*(∑ D ∈ support n, (frequency n D)^2)
        +(∑ D ∈ support n, (longPairs n D).card^2)) := Nat.add_le_add_left g 1
      _ ≤ 1+(n+2*(A*n*(n.sqrt+1))+B*n*(n.sqrt+1)) :=
        Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 f) n) b) 1
      _ = _ := by ring

  refine Asymptotics.IsBigO.of_bound (2+2*(2*(A:ℝ)+(B:ℝ))) ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) ≤ n := by positivity
  have hr : (n:ℝ) ^ (3/2:ℝ) = (n:ℝ)*Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hn0] <;> norm_num
  have hs : (1:ℝ) ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hnR
  have hNS : (n.sqrt : ℝ) ≤ Real.sqrt n := by
    have h : ((n.sqrt : ℝ)^2) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
    simpa [Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) n.sqrt)] using Real.sqrt_le_sqrt h
  have hps : (n:ℝ) ≤ (n:ℝ)*Real.sqrt n := by
    simpa using mul_le_mul_of_nonneg_left hs hn0
  have ht : (a n:ℝ) ≤ 1+(n:ℝ)+(2*(A:ℝ)+(B:ℝ))*n*((n.sqrt:ℝ)+1) := by
    exact_mod_cast bound n
  have hm : (2*(A:ℝ)+(B:ℝ))*n*((n.sqrt:ℝ)+1) ≤
      (2*(A:ℝ)+(B:ℝ))*n*(2*Real.sqrt n) := by
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hr]
  nlinarith only [ht, hm, hnR, hps]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399492.main := energyBounds.2

end OMA.R_oeis_a399492_R2
