import OMAStatements.S_oeis_a399492

/-!
# Short differences and repeated queries in the step-echo sequence

Paul Agyemang defined A399492 and proved its lower three-halves bound.
The conjectured upper bound concerns the sum of the echo counts at the
queried lengths. Put d(i)=a(i+1)-a(i) and write F(N,D) for the number of
occurrences of D in the first N gaps.

If a query length recurs, its successor strictly increases. In particular
ordered consecutive-gap pairs never repeat. A window of 2r+1 gaps of total
length at most D contains at least r adjacent-gap pairs of width O(D/r).
Over the whole prefix there are only O((D/r)^2) such pairs, each in at
most 2r windows. Summing the resulting inverse-square tail gives at most
130 b L² pairs within distance bL among the first L² vertices. Thus
every selection of one representative query per length already contributes
O(N^(3/2)), including the first or the last query at each length.

The remaining tests concern multiplicities, rather than echo counts.
For D≤L we ask for F(L²,D)=O(L). For D≥L we ask for
D² F(L²,D)=O(L³). In the j-th band j²L≤D<(j+1)²L the short-distance
estimate and the second test bound the echo sum by O(L²+L³/j²).
Its sum gives the requested growth rate. Neither multiplicity estimate
is assumed in the counting theorems.

Source: Paul Agyemang, OEIS A399492 and "The step-echo sequence",
https://oeis.org/A399492, DOI 10.13140/RG.2.2.26536.33288.
Credit: @masmt555. Agent: codex. Model: gpt-6.2-astra.
-/

open Filter Finset OMA.S_oeis_a399492
open scoped Asymptotics
namespace OMA.R_oeis_a399492_R1

/-- Multiplicity of a gap up to the square root of the prefix length. -/
def H1 : Prop := ∃ C : ℕ, ∀ L : ℕ, 0<L → ∀ D≤L,
  ((range (L^2)).filter fun i => a (i+1)-a i=D).card ≤ C*L

/-- Quadratic decay of the multiplicities above that scale. -/
def H2 : Prop := ∃ C : ℕ, ∀ L : ℕ, 0<L → ∀ D, L≤D →
  D^2*((range (L^2)).filter fun i => a (i+1)-a i=D).card ≤ C*L^3

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 4200 in
theorem counting :
    (∀ N D L b : ℕ, 0<b → N≤L^2 → D≤L*b →
      (((range N) ×ˢ (range N)).filter fun z : ℕ×ℕ =>
        z.1<z.2 ∧ a z.2≤a z.1+D).card ≤ 130*b*L^2) ∧
    (∀ N L : ℕ, 0<L → N≤L^2 → ∀ I : Finset ℕ, (∀ i∈I, i+1<N) →
      Set.InjOn (fun i : ℕ => a (i+1)-a i) (I:Set ℕ) →
        ∑ i ∈ I, (a (i+2)-a (i+1)) ≤ N+130*L^3) ∧
    (∀ D : ℕ, (∀ k, ∃ n, k≤((range n).filter fun i => a (i+1)-a i=D).card) →
      ∃ B : ℕ, ∀ y≥B, ∃ i, a (i+1)-a i=D ∧ a (i+2)-a (i+1)=y) ∧
    (H1 → H2 → (fun n : ℕ => (a n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(3/2:ℝ))) := by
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

  have mono : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  have add_gap (i : ℕ) : a i+gap i=a (i+1) := by
    have := advance i
    unfold gap
    omega

  have sum_width (i m : ℕ) :
      (∑ t ∈ Ico i (i+m), (gap t+gap (t+1)))+a i+a (i+1)=a (i+m)+a (i+m+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega)]
      simp only [Nat.succ_eq_add_one] at *
      have h := add_gap (i+m)
      have h' := add_gap (i+m+1)
      omega

  let windows (N D r : ℕ) : Finset ℕ :=
    (range N).filter fun i => i+2*r+1<N ∧ a (i+2*r+1)≤a i+D

  /- A window of 2r+1 steps and length at most D contains at least r
  starting points of consecutive-gap pairs of total width at most H. -/
  have many_small {i r H D : ℕ} (large : 2*D<r*H) (short : a (i+2*r+1)≤a i+D) :
      r ≤ ((Ico i (i+2*r)).filter fun t => gap t+gap (t+1)≤H).card := by
    let S := Ico i (i+2*r)
    let bad := S.filter fun t => ¬gap t+gap (t+1)≤H
    have smallSum : (∑ t ∈ S, (gap t+gap (t+1)))≤2*D := by
      have tot := sum_width i (2*r)
      have mid := (advance (i+2*r)).le
      have start := (advance i).le
      dsimp [S]
      omega
    have total : bad.card*H ≤ ∑ t ∈ S, (gap t+gap (t+1)) := by
      calc
        _ = ∑ _t ∈ bad, H := by simp
        _ ≤ ∑ t ∈ bad, (gap t+gap (t+1)) := by
          apply sum_le_sum
          intro t ht
          exact Nat.le_of_lt (Nat.lt_of_not_ge (mem_filter.mp ht).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    have br : bad.card<r := by
      by_contra! h
      exact (not_lt_of_ge (by exact (Nat.mul_le_mul_right H h).trans (total.trans smallSum))) large
    have split := card_filter_add_card_filter_not (s:=S) (fun t => gap t+gap (t+1)≤H)
    change _+bad.card=S.card at split
    change r ≤ (S.filter fun t => gap t+gap (t+1)≤H).card
    have cardS : S.card=2*r := by simp [S]
    omega

  /- Each ordered adjacent-gap pair occurs at most once, so there are only
  quadratically many possible short pairs in the entire prefix. -/
  have small_pair_count (N H : ℕ) :
      ((range N).filter fun t => gap t+gap (t+1)≤H).card ≤ (H+1)^2 := by
    let box := range (H+1) ×ˢ range (H+1)
    have ho : box.card=(H+1)^2 := by simp [box,pow_two]
    rw [←ho]
    apply card_le_card_of_injOn (fun i => (gap i,gap (i+1))) _ no_repeat.injOn
    intro i hi
    have := (mem_filter.mp hi).2
    change (gap i,gap (i+1)) ∈ range (H+1) ×ˢ range (H+1)
    simpa only [mem_product,mem_range] using (show gap i<H+1 ∧ gap (i+1)<H+1 by omega)

  /- Count short spans of a given index length over all start positions.
  A fixed adjacent gap pair lies in at most 2r of the windows. -/
  have window_count {N D r H : ℕ} (rp : 0<r) (large : 2*D<r*H) :
      (windows N D r).card ≤ 2*(H+1)^2 := by
    let S := windows N D r
    let B := (range N).filter fun t => gap t+gap (t+1)≤H
    let rel (i t : ℕ) : Prop := i≤t ∧ t < i+2*r
    let : DecidableRel rel := fun i t => inferInstanceAs (Decidable (i≤t ∧ t < i+2*r))
    have low (i : ℕ) (hi : i∈S) : r ≤ (B.bipartiteAbove rel i).card := by
      obtain ⟨endpt,dist⟩ := (mem_filter.mp hi).2
      apply (many_small large dist).trans
      apply card_le_card
      intro t ht
      obtain ⟨hm,hs⟩ := mem_filter.mp ht
      obtain ⟨lo,up⟩ := mem_Ico.mp hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩,lo,up⟩
    have high (t : ℕ) (_ht : t∈B) : (S.bipartiteBelow rel t).card ≤2*r := by
      apply (card_le_card (t:=Ico (t+1-2*r) (t+1)) ?_).trans
      · rw [Nat.card_Ico]; omega
      · intro i hi
        obtain ⟨lo,up⟩ := (mem_filter.mp hi).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    have q := Finset.card_nsmul_le_card_nsmul (R:=ℕ) (s:=S) (t:=B) (m:=r) (n:=2*r) rel low high
    change S.card*r≤B.card*(2*r) at q
    have bd := small_pair_count N H
    change B.card≤(H+1)^2 at bd
    apply Nat.le_of_mul_le_mul_right (c:=r) _ rp
    calc
      _ ≤ B.card*(2*r) := q
      _ ≤ (H+1)^2*(2*r) := Nat.mul_le_mul_right _ bd
      _ = _ := by ring

  have window_moment (N D r : ℕ) (rp : 0<r) :
      (windows N D r).card*r^2 ≤ 32*D^2 := by
    by_cases non : (windows N D r).Nonempty
    · obtain ⟨i,hi⟩ := non
      have short : a (i+2*r+1)≤a i+D := (mem_filter.mp hi).2.2
      have dist : ∀ m : ℕ, a i+m≤a (i+m) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have p := advance (i+m)
          change a i+m+1 ≤ a (i+m+1)
          omega
      have small : r≤D := by have h := dist (2*r+1); simp only [←Nat.add_assoc] at h; omega
      let H := 2*D/r+1
      have lb : 2*D<r*H := Nat.lt_mul_div_succ _ rp
      have c := window_count (N:=N) rp lb
      have ub : (H+1)*r≤4*D := by
        have hr := Nat.div_mul_le_self (2*D) r
        dsimp [H]
        nlinarith
      calc
        _ ≤ 2*(H+1)^2*r^2 := Nat.mul_le_mul_right _ c
        _ = 2*((H+1)*r)^2 := by ring
        _ ≤ 2*(4*D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ub _)
        _ = _ := by ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp non]
      simp

  /- Summing the inverse-square bound by telescoping at an arbitrary cutoff.
  This avoids taking a maximum over the spans of individual windows. -/
  have window_tail (N D b m : ℕ) (bp : 0<b) :
      (∑ r ∈ Ico b (b+m), ((windows N D r).card:ℝ)) ≤
        64*(D:ℝ)^2*(1/b-1/(b+m:ℕ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      let r := b+m
      have rp : 0<r := by dsimp [r]; omega
      have rpos : (0:ℝ)<r := by exact_mod_cast rp
      have one : (1:ℝ)≤r := by exact_mod_cast rp
      have moment : ((windows N D r).card:ℝ)*(r:ℝ)^2 ≤32*(D:ℝ)^2 := by exact_mod_cast window_moment N D r rp
      have num : ((windows N D r).card:ℝ)*((r:ℝ)*(r+1)) ≤64*(D:ℝ)^2 := by
        have bb : (r:ℝ)*(r+1)≤2*(r:ℝ)^2 := by nlinarith [mul_nonneg rpos.le (sub_nonneg.mpr one)]
        nlinarith [mul_le_mul_of_nonneg_left bb (Nat.cast_nonneg (windows N D r).card)]
      have inv : 1/(r:ℝ)-1/((r:ℝ)+1) = 1/((r:ℝ)*(r+1)) := by field_simp; ring
      have add : ((windows N D r).card:ℝ) ≤64*(D:ℝ)^2*(1/(r:ℝ)-1/((r:ℝ)+1)) := by
        rw [inv,←div_eq_mul_one_div,le_div_iff₀ (by positivity)]
        exact num
      rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega),Nat.cast_succ]
      change _ + ((windows N D r).card:ℝ) ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/((r:ℝ)+1))
      change _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)-1/(r:ℝ)) at ih
      linarith

  let closePairs (N D : ℕ) : Finset (ℕ×ℕ) :=
    ((range N) ×ˢ (range N)).filter fun z => z.1<z.2 ∧ a z.2≤a z.1+D

  have all_short (N D : ℕ) :
      (closePairs N D).card ≤ 2 * ∑ r ∈ range N, (windows N D r).card := by
    let target := (range N).sigma (fun r => windows N D r ×ˢ range 2)
    let encode (z : ℕ×ℕ) : Σ _ : ℕ, ℕ×ℕ :=
      ⟨(z.2-z.1-1)/2,z.1,(z.2-z.1-1)%2⟩
    have tc : target.card=2*∑ r ∈ range N, (windows N D r).card := by
      simp [target,Finset.mul_sum,mul_comm]
    rw [←tc]
    apply card_le_card_of_injOn encode
    · rintro ⟨i,j⟩ h
      obtain ⟨hm,ij,short⟩ := mem_filter.mp h
      obtain ⟨ii,jj⟩ := mem_product.mp hm
      have iN := mem_range.mp ii
      have jN := mem_range.mp jj
      change i<j at ij
      change a j≤a i+D at short
      change i<N at iN
      change j<N at jN
      have si : i+2*((j-i-1)/2)+1≤j := by omega
      apply mem_sigma.mpr
      refine ⟨mem_range.mpr (show (j-i-1)/2<N by omega),mem_product.mpr ⟨?_,?_⟩⟩
      · exact mem_filter.mpr ⟨ii,si.trans_lt jN,(mono.monotone si).trans short⟩
      · exact mem_range.mpr (Nat.mod_lt _ (by decide : 0<2))
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' eq
      have s1 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.1) eq
      have s2 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.1) eq
      have s3 := congrArg (fun z : Σ _ : ℕ, ℕ×ℕ => z.2.2) eq
      change (j-i-1)/2=(j'-i'-1)/2 at s1
      change i=i' at s2
      change (j-i-1)%2=(j'-i'-1)%2 at s3
      have lt : i<j := (mem_filter.mp h).2.1
      have lt' : i'<j' := (mem_filter.mp h').2.1
      congr 1
      omega

  /- Among the first L² vertices there are at most 130 b L² pairs at
  distance at most bL. This counts all positions, including nonconsecutive
  ones, and uses only the uniqueness of ordered consecutive-gap pairs. -/
  have short_distance_bound {N D L b : ℕ} (bp : 0<b) (smallN : N≤L^2)
      (smallD : D≤L*b) : (closePairs N D).card≤130*b*L^2 := by
    have head : ∑ r ∈ range b, ((windows N D r).card:ℝ) ≤ (b:ℝ)*N := by
      calc
        _ ≤ ∑ _r ∈ range b, (N:ℝ) := by
          apply sum_le_sum
          intro r _
          exact_mod_cast ((card_le_card (filter_subset _ _)).trans_eq (card_range N) :
            (windows N D r).card≤N)
        _ = _ := by simp
    have tail := window_tail N D b N bp
    have bpR : (0:ℝ)<b := by exact_mod_cast bp
    have d : (D:ℝ)≤L*b := by exact_mod_cast smallD
    have n : (N:ℝ)≤(L:ℝ)^2 := by exact_mod_cast smallN
    have top : 64*(D:ℝ)^2*(1/(b:ℝ)-1/(b+N:ℕ)) ≤ 64*(b:ℝ)*(L:ℝ)^2 := by
      calc
        _ ≤ 64*(D:ℝ)^2*(1/(b:ℝ)) := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ 64*((L:ℝ)*b)^2*(1/(b:ℝ)) := by gcongr
        _ = _ := by field_simp
    have all : ∑ r ∈ range N, ((windows N D r).card:ℝ) ≤65*(b:ℝ)*(L:ℝ)^2 := by
      have sub := sum_le_sum_of_subset_of_nonneg (f:=fun r => ((windows N D r).card:ℝ))
        (range_mono (show N≤b+N by omega)) (by intros; positivity)
      rw [←sum_range_add_sum_Ico (f:=fun r => ((windows N D r).card:ℝ)) (by omega : b≤b+N)] at sub
      linarith [tail.trans top,mul_le_mul_of_nonneg_left n bpR.le]
    have ac : ((closePairs N D).card:ℝ) ≤2*∑ r ∈ range N, ((windows N D r).card:ℝ) :=
      by exact_mod_cast all_short N D
    exact_mod_cast (show ((closePairs N D).card:ℝ) ≤130*(b:ℝ)*(L:ℝ)^2 by linarith)

  /- The echo count summed over any set of query times. Each pair of
  vertices is charged at most as many times as its distance is queried. -/
  have weighted_bound {N D M : ℕ} (I : Finset ℕ)
      (early : ∀ i∈I, i+1<N) (small : ∀ i∈I, gap i≤D)
      (multiplicity : ∀ d, ((I.filter fun i => gap i=d).card) ≤ M) :
      ∑ i ∈ I, gap (i+1) ≤ I.card+M*(closePairs N D).card := by
    let R (i : ℕ) (z : ℕ×ℕ) := z∈pairs (i+1) (gap i)
    let : DecidableRel R := fun i z => inferInstanceAs (Decidable (z∈pairs (i+1) (gap i)))
    let B := closePairs N D
    have row (i : ℕ) (hi : i∈I) : B.bipartiteAbove R i=pairs (i+1) (gap i) := by
      ext z
      constructor
      · exact fun h => (mem_filter.mp h).2
      intro hz
      obtain ⟨mem,lt,eq⟩ := mem_filter.mp hz
      obtain ⟨fi,se⟩ := mem_product.mp mem
      have ii := mem_range.mp fi
      have jj := mem_range.mp se
      have k := early i hi
      have d := small i hi
      have ha := (mono lt).le
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,lt,by omega⟩,hz⟩
    have col (z : ℕ×ℕ) : (I.bipartiteBelow R z).card≤M := by
      apply (card_le_card (t:=I.filter fun i => gap i=a z.2-a z.1) ?_).trans (multiplicity _)
      intro i hi
      obtain ⟨mem,hR⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem,(mem_filter.mp hR).2.2.symm⟩
    calc
      _ = ∑ i ∈ I, (1+(B.bipartiteAbove R i).card) := by
        apply sum_congr rfl
        intro i hi
        rw [row _ hi,step]
      _ = I.card + ∑ z ∈ B, (I.bipartiteBelow R z).card := by
        rw [sum_add_distrib,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
        simp
      _ ≤ I.card + ∑ _z ∈ B, M := Nat.add_le_add_left (sum_le_sum (fun z _ => col z)) _
      _ = _ := by simp [B,mul_comm]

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

  /- All representations of D by at least two consecutive steps have
  distinct initial adjacent gap pairs, each lying in the box [0,D]². -/
  have long_bound (N D : ℕ) : (longPairs N D).card≤(D+1)^2 := by
    have box : (range (D+1) ×ˢ range (D+1)).card=(D+1)^2 := by simp [pow_two]
    rw [←box]
    apply card_le_card_of_injOn (fun z => (gap z.1,gap (z.1+1)))
    · intro z hz
      obtain ⟨base,far⟩ := mem_filter.mp hz
      obtain ⟨_,lt,dx⟩ := mem_filter.mp base
      have lo : z.1+2≤z.2 := by omega
      have le := mono.monotone lo
      have l0 := add_gap z.1
      have l1 := add_gap (z.1+1)
      change a (z.1+1)+gap (z.1+1)=a (z.1+2) at l1
      change (gap z.1,gap (z.1+1))∈range (D+1) ×ˢ range (D+1)
      simpa only [mem_product,mem_range] using (show gap z.1 < D+1 ∧ gap (z.1+1)<D+1 by omega)
    · intro z hz w hw eq
      have first : z.1=w.1 := no_repeat eq
      have lb := mem_filter.mp (mem_filter.mp hz).1
      have rb := mem_filter.mp (mem_filter.mp hw).1
      have le := (mono lb.2.1).le
      have re := (mono rb.2.1).le
      have dx := lb.2.2
      have dy := rb.2.2
      rw [first] at dx le
      exact Prod.ext first (mono.injective (by omega))

  have eventually_fixed_long (D : ℕ) : ∃ N e : ℕ, e≤(D+1)^2 ∧
      ∀ n≥N, (pairs n D).card=frequency n D+e := by
    classical
    let P (j : ℕ) := ∃ n, (longPairs n D).card=j
    let e := Nat.findGreatest P ((D+1)^2)
    have start : P ((longPairs 0 D).card) := ⟨0,rfl⟩
    obtain ⟨N,atN⟩ : P e := Nat.findGreatest_spec (long_bound 0 D) start
    refine ⟨N,e,atN ▸ long_bound N D,?_⟩
    intro n hn
    have ub : (longPairs n D).card≤e := Nat.le_findGreatest (P:=P) (long_bound n D) ⟨n,rfl⟩
    have sub : longPairs N D ⊆ longPairs n D := by
      apply filter_subset_filter
      apply filter_subset_filter
      exact product_subset_product (range_mono (by omega)) (range_mono (by omega))
    have lb := card_le_card sub
    rw [atN] at lb
    rw [echo_split,le_antisymm ub lb]

  have gap_bound (i : ℕ) : gap i ≤ i+1 := by
    cases i with
    | zero => decide
    | succ i =>
      have le : (pairs (i+1) (gap i)).card≤(range (i+1)).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro z hz
          obtain ⟨hm,lt,_⟩ := mem_filter.mp hz
          have endpt := mem_range.mp (mem_product.mp hm).2
          exact mem_range.mpr (by omega)
        · intro z hz w hw equal
          obtain ⟨_,lz,dz⟩ := mem_filter.mp hz
          obtain ⟨_,lw,dw⟩ := mem_filter.mp hw
          have az := (mono lz).le
          have aw := (mono lw).le
          change z.1=w.1 at equal
          rw [equal] at dz az
          exact Prod.ext equal (mono.injective (by omega))
      rw [card_range] at le
      rw [step]
      omega

  let band (L j : ℕ) : Finset ℕ :=
    (range (L^2-1)).filter fun i => (gap i/L).sqrt=j

  have band_limits {L j i : ℕ} (lp : 0<L) (hi : i∈band L j) :
      i+1<L^2 ∧ j^2*L≤gap i ∧ gap i<(j+1)^2*L := by
    obtain ⟨hm,eq⟩ := mem_filter.mp hi
    have im := mem_range.mp hm
    have lo := Nat.sqrt_le' (gap i/L)
    have high := Nat.lt_succ_sqrt' (gap i/L)
    rw [eq] at lo high
    refine ⟨by omega, (Nat.le_div_iff_mul_le lp).mp lo, (Nat.div_lt_iff_lt_mul lp).mp high⟩

  have band_zero {L A : ℕ} (lp : 0<L)
      (freq : ∀ D≤L, frequency (L^2) D≤A*L) :
      ∑ i ∈ band L 0, gap (i+1) ≤ L^2+130*A*L^3 := by
    have m (D : ℕ) : ((band L 0).filter fun i => gap i=D).card≤A*L := by
      by_cases hd : D≤L
      · apply (card_le_card (t:=(range (L^2)).filter fun i => gap i=D) ?_).trans (freq D hd)
        apply filter_subset_filter
        exact (filter_subset _ _).trans (range_mono (by omega))
      · suffices e : ((band L 0).filter fun i => gap i=D)=∅ by simp [e]
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hm,eq⟩ := mem_filter.mp hi
        have h := (band_limits lp hm).2.2
        simp only [zero_add,one_pow,one_mul] at h
        omega
    have b := weighted_bound (N:=L^2) (D:=L) (band L 0)
      (fun i hi => (band_limits lp hi).1) (fun i hi => by simpa using (band_limits lp hi).2.2.le) m
    have le := short_distance_bound (N:=L^2) (D:=L) (L:=L) (b:=1) (by decide) le_rfl (by simp)
    have nt : (band L 0).card≤L^2 := (card_le_card (filter_subset _ _)).trans (by simp)
    calc
      _ ≤ _ := b
      _ ≤ L^2+(A*L)*(130*1*L^2) := Nat.add_le_add nt (Nat.mul_le_mul_left _ le)
      _ = _ := by ring

  have band_large {L j A : ℕ} (lp : 0<L) (jp : 0<j)
      (tail : ∀ D, L≤D → D^2*frequency (L^2) D≤A*L^3) :
      ((∑ i ∈ band L j, gap (i+1)):ℝ) ≤ (L:ℝ)^2 + 520*(A:ℝ)*(L:ℝ)^3/(j:ℝ)^2 := by
    let M := A*L/j^4
    have m (D : ℕ) : ((band L j).filter fun i => gap i=D).card ≤ M := by
      let s := (band L j).filter fun i => gap i=D
      by_cases non : s.Nonempty
      · obtain ⟨i,hi⟩ := non
        obtain ⟨hm,eq⟩ := mem_filter.mp hi
        have d := (band_limits lp hm).2.1
        rw [eq] at d
        have j1 : 1≤j^2 := pow_pos jp 2
        have LD : L≤D := by nlinarith [Nat.mul_le_mul_right L j1]
        have st : s.card≤frequency (L^2) D := by
          apply card_le_card
          apply filter_subset_filter
          exact (filter_subset _ _).trans (range_mono (by omega))
        apply (Nat.le_div_iff_mul_le (pow_pos jp _)).mpr
        apply Nat.le_of_mul_le_mul_right (c:=L^2) _ (pow_pos lp _)
        calc
          _ = (j^2*L)^2*s.card := by ring
          _ ≤ D^2*frequency (L^2) D := Nat.mul_le_mul (Nat.pow_le_pow_left d _) st
          _ ≤ A*L^3 := tail D LD
          _ = _ := by ring
      · change s.card≤M
        rw [Finset.not_nonempty_iff_eq_empty.mp non]
        simp
    have b := weighted_bound (N:=L^2) (D:=(j+1)^2*L) (band L j)
      (fun i hi => (band_limits lp hi).1) (fun i hi => (band_limits lp hi).2.2.le) m
    have le := short_distance_bound (N:=L^2) (D:=(j+1)^2*L) (L:=L) (b:=(j+1)^2)
      (by positivity) le_rfl (by rw [mul_comm])
    have nt : (band L j).card≤L^2 := (card_le_card (filter_subset _ _)).trans (by simp)
    have eN := b.trans (Nat.add_le_add nt (Nat.mul_le_mul_left _ le))
    have e : ((∑ i ∈ band L j, gap (i+1)):ℝ) ≤ (L:ℝ)^2+(M:ℝ)*(130*((j:ℝ)+1)^2*(L:ℝ)^2) :=
      by exact_mod_cast eN
    have mg : (M:ℝ)*(j:ℝ)^4≤(A:ℝ)*L := by exact_mod_cast Nat.div_mul_le_self (A*L) (j^4)
    have one : (1:ℝ)≤j := by exact_mod_cast jp
    have jpR : (0:ℝ)<j := by exact_mod_cast jp
    have jj : ((j:ℝ)+1)^2≤4*(j:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr one) (show 0≤3*(j:ℝ)+1 by positivity)]
    apply e.trans
    apply add_le_add le_rfl
    apply (le_div_iff₀ (sq_pos_of_pos jpR)).mpr
    calc
      _ ≤ (M:ℝ)*(130*(4*(j:ℝ)^2)*(L:ℝ)^2)*(j:ℝ)^2 := by gcongr
      _ = ((M:ℝ)*(j:ℝ)^4)*(520*(L:ℝ)^2) := by ring
      _ ≤ ((A:ℝ)*L)*(520*(L:ℝ)^2) := mul_le_mul_of_nonneg_right mg (by positivity)
      _ = _ := by ring

  /- The first query of each gap length (or any choice of one query per
  length) already has total cost of order L³ on a prefix of size at most L². -/
  have distinct_queries {N L : ℕ} (lp : 0<L) (sn : N≤L^2) (I : Finset ℕ)
      (early : ∀ i∈I, i+1<N) (inj : Set.InjOn gap (I:Set ℕ)) :
      ∑ i ∈ I, gap (i+1) ≤ N+130*L^3 := by
    have m (D : ℕ) : ((I.filter fun i => gap i=D).card) ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      obtain ⟨im,ie⟩ := mem_filter.mp hi
      obtain ⟨jm,je⟩ := mem_filter.mp hj
      exact inj im jm (ie.trans je.symm)
    have h := weighted_bound (N:=N) (D:=L^2) I early
      (fun i hi => (gap_bound i).trans ((early i hi).le.trans sn)) m
    have sh := short_distance_bound (N:=N) (D:=L^2) (L:=L) (b:=L) lp sn (by rw [pow_two])
    have card : I.card≤N := by
      rw [←card_range N]
      apply card_le_card
      intro i hi
      exact mem_range.mpr (by have := early i hi; omega)
    calc
      _ ≤ _ := h
      _ ≤ N+1*(130*L*L^2) := Nat.add_le_add card (Nat.mul_le_mul_left 1 sh)
      _ = _ := by ring

  have square_upper {L A B : ℕ} (lp : 0<L)
      (freq : ∀ D≤L, frequency (L^2) D≤A*L)
      (tail : ∀ D, L≤D → D^2*frequency (L^2) D≤B*L^3) :
      (a (L^2):ℝ) ≤ (3+130*(A:ℝ)+1040*(B:ℝ))*(L:ℝ)^3 := by
    let f (j : ℕ) := ∑ i ∈ band L j, gap (i+1)
    have bybands : ∑ j ∈ range (L+1), f j=∑ i ∈ range (L^2-1), gap (i+1) := by
      apply sum_fiberwise_of_maps_to
      intro i hi
      have k : i<L^2-1 := mem_range.mp hi
      have b := gap_bound i
      have p : gap i/L≤L := (Nat.div_le_div_right (show gap i≤L*L by rw [←pow_two]; omega)).trans_eq
        (Nat.mul_div_cancel _ lp)
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sqrt_le_self _).trans p))
    have telesc (n : ℕ) : 1+∑ i ∈ range n, gap (i+1)=a (n+1) := by
      induction n with
      | zero => decide
      | succ n ih => rw [sum_range_succ,←Nat.add_assoc,ih,add_gap]
    have eql : L^2-1+1=L^2 := by have := pow_pos lp 2; omega
    have sumrel := telesc (L^2-1)
    rw [eql,←bybands] at sumrel
    have lpR : (1:ℝ)≤L := by exact_mod_cast lp
    have part (n : ℕ) : ∑ t ∈ range n, (f (t+1):ℝ)≤
        (n:ℝ)*(L:ℝ)^2+1040*(B:ℝ)*(L:ℝ)^3*(1-1/((n:ℝ)+1)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,Nat.cast_succ]
        have term := band_large (L:=L) (j:=n+1) lp (by omega) tail
        rw [←Nat.cast_sum] at term
        change (f (n+1):ℝ)≤_ at term
        push_cast at term
        let x : ℝ := (n:ℝ)+1
        have px : 0<x := by dsimp [x]; positivity
        have xs : 1≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) n]
        have est : 520*(B:ℝ)*(L:ℝ)^3/x^2 ≤
            1040*(B:ℝ)*(L:ℝ)^3*(1/x-1/(x+1)) := by
          rw [show 1/x-1/(x+1)=1/(x*(x+1)) by field_simp; ring,←div_eq_mul_one_div]
          apply (div_le_div_iff₀ (sq_pos_of_pos px) (by positivity)).mpr
          have z : x*(x+1)≤2*x^2 := by nlinarith [mul_nonneg px.le (sub_nonneg.mpr xs)]
          nlinarith only [mul_le_mul_of_nonneg_left z (by positivity : 0≤520*(B:ℝ)*(L:ℝ)^3)]
        change (f (n+1):ℝ)≤(L:ℝ)^2+520*(B:ℝ)*(L:ℝ)^3/x^2 at term
        change _ ≤(n:ℝ)*(L:ℝ)^2+1040*(B:ℝ)*(L:ℝ)^3*(1-1/x) at ih
        change _+(f (n+1):ℝ)≤((n:ℝ)+1)*(L:ℝ)^2+1040*(B:ℝ)*(L:ℝ)^3*(1-1/(x+1))
        linarith
    have endsum := part L
    have head : (f 0:ℝ)≤(L:ℝ)^2+130*(A:ℝ)*(L:ℝ)^3 := by exact_mod_cast band_zero lp freq
    have total : 1+∑ j ∈ range (L+1), (f j:ℝ) = (a (L^2):ℝ) := by exact_mod_cast sumrel
    rw [sum_range_succ'] at total
    have er : 1040*(B:ℝ)*(L:ℝ)^3*(1-1/((L:ℝ)+1))≤1040*(B:ℝ)*(L:ℝ)^3 := by
      calc
        _ ≤ 1040*(B:ℝ)*(L:ℝ)^3*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ = _ := mul_one _
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) lpR 3,
      mul_le_mul_of_nonneg_left lpR (by positivity : 0≤(L:ℝ)^2)]

  have isBigO_of_histograms {A B : ℕ}
      (freq : ∀ L : ℕ, 0<L → ∀ D≤L, frequency (L^2) D≤A*L)
      (tail : ∀ L : ℕ, 0<L → ∀ D, L≤D → D^2*frequency (L^2) D≤B*L^3) :
      (fun n : ℕ => (a n:ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^(3/2:ℝ)) := by
    let C : ℝ := 3+130*A+1040*B
    have cp : 0≤C := by dsimp [C]; positivity
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨8*C,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n pn
    let L := n.sqrt+1
    have lp : 0<L := Nat.succ_pos _
    have hi : n≤L^2 := (Nat.lt_succ_sqrt' n).le
    have rt : (n.sqrt:ℝ)≤Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      exact_mod_cast Nat.sqrt_le' n
    have one : (1:ℝ)≤Real.sqrt n := by
      apply (Real.le_sqrt (by positivity) (by positivity)).mpr
      norm_cast
    have bound : (L:ℝ)≤2*Real.sqrt n := by
      change ((n.sqrt+1:ℕ):ℝ)≤_
      push_cast
      linarith
    have sm : (a n:ℝ)≤(a (L^2):ℝ) := by exact_mod_cast mono.monotone hi
    have sq := square_upper lp (freq L lp) (tail L lp)
    have cube := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) L) bound 3
    simp only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (a n)),
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    rw [Real.rpow_div_two_eq_sqrt _ (Nat.cast_nonneg _)]
    norm_num only [Real.rpow_ofNat]
    change (a (L^2):ℝ) ≤ C*(L:ℝ)^3 at sq
    nlinarith only [sm,sq,mul_le_mul_of_nonneg_left cube cp]

  have frequency_step (n D : ℕ) :
      frequency (n+1) D=frequency n D + if gap n=D then 1 else 0 := by
    simp only [frequency,range_add_one,filter_insert]
    by_cases eq : gap n=D
    · simp [eq,mem_filter]
    · simp [eq]

  have frequency_mono (D : ℕ) : Monotone (fun n => frequency n D) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [frequency_step]
    omega

  /- If a gap D keeps recurring, its successors contain all sufficiently
  large integers. Once the last longer representation of D is present, those
  successors run through a consecutive tail, one per occurrence. -/
  have cofinite_successors {D : ℕ} (visits : ∀ k, ∃ n, k≤frequency n D) :
      ∃ B : ℕ, ∀ y≥B, ∃ i, gap i=D ∧ gap (i+1)=y := by
    classical
    obtain ⟨N,e,_,late⟩ := eventually_fixed_long D
    refine ⟨frequency N D+e+2,?_⟩
    intro y hy
    let q := y-e-1
    have high : frequency N D<q := by dsimp [q]; omega
    obtain ⟨m,hm⟩ := visits q
    let t := Nat.find (visits q)
    have reach : q≤frequency t D := Nat.find_spec (visits q)
    have pos : N<t := by
      by_contra! le
      exact (not_le_of_gt high) (reach.trans (frequency_mono D le))
    obtain ⟨i,eq⟩ : ∃ i, t=i+1 := ⟨t-1,by omega⟩
    have notYet : ¬q≤frequency i D := Nat.find_min (visits q) (show i<t by omega)
    rw [eq,frequency_step] at reach
    by_cases same : gap i=D
    · have atI : frequency (i+1) D=q := by rw [frequency_step,if_pos same]; simp [same] at reach; omega
      refine ⟨i,same,?_⟩
      rw [step,same,late (i+1) (by omega),atI]
      dsimp [q]
      omega
    · simp [same] at reach
      exact False.elim (notYet reach)

  refine ⟨fun _ _ _ _ hp hn hd => short_distance_bound hp hn hd,
    fun _ _ hp hn I old inj => distinct_queries hp hn I old inj,
    fun _ visits => cofinite_successors visits,?_⟩
  rintro ⟨A,small⟩ ⟨B,large⟩
  exact isBigO_of_histograms small large

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399492.main := counting.2.2.2

end OMA.R_oeis_a399492_R1
