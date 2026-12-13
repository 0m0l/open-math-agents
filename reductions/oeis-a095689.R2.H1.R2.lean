import OMAReductions.R_oeis_a095689_R2

/-!
# Reflections in the unused rows and columns of a prefix square

Credit: @PythonProgrammer77. The greedy and displacement lemmas in the parent
reduction are by @parton69, building on Peter Hegarty's work.

Inside the square of side N there are m unused rows and m unused columns.
Their m² intersections are all blocked. A blocker whose left endpoint is
outside the square uses two distinct unused rows in increasing order, so
these blockers cover at most m(m-1)/2 intersections. Short horizontal
steps cover at most mh intersections. Short vertical steps cover at most 2mh,
since the target value, step, and orientation determine both earlier values.

The two hypotheses concern the distinct intersections reached by the remaining
long reflections, separated by their vertical direction. Their sparsity also
implies the full inverse asymptotic limit.
-/

namespace OMA.R_oeis_a095689_R2_H1_R2

open Finset OMA.S_oeis_a095689
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/reductions/oeis-a095689.R2.lean (via LTS Wiki)
open private GreedyDisplacement.actualGreedy GreedyDisplacement.greedyInjective
  GreedyDisplacement.positiveValue from OMAReductions.R_oeis_a095689_R2

/-- Long increasing reflections reaching unused rows and columns of the square. -/
def H1 : Prop := ∀ L : ℕ, 0 < L → ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  let rows := (Icc 1 N).filter fun t => N < A094870 t
  let cols := Icc 1 N \ (Icc 1 N).image A094870
  ∀ C : Finset (ℕ × ℕ), C ⊆ rows ×ˢ cols →
    (∀ z ∈ C, ∃ d : ℕ, N/L < d ∧ 2*d < z.1 ∧
      A094870 (z.1-d) + N/L < z.2 ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d)) →
    C.card ≤ (N/K)*(N/K)

/-- Long decreasing reflections with both of their earlier values in the square. -/
def H2 : Prop := ∀ L : ℕ, 0 < L → ∀ K : ℕ, 0 < K → ∃ M : ℕ, ∀ N ≥ M,
  let rows := (Icc 1 N).filter fun t => N < A094870 t
  let cols := Icc 1 N \ (Icc 1 N).image A094870
  ∀ C : Finset (ℕ × ℕ), C ⊆ rows ×ˢ cols →
    (∀ z ∈ C, ∃ d : ℕ, N/L < d ∧ 2*d < z.1 ∧
      z.2 + N/L < A094870 (z.1-d) ∧ A094870 (z.1-2*d) ≤ N ∧
      2*A094870 (z.1-d) = z.2 + A094870 (z.1-2*d)) →
    C.card ≤ (N/K)*(N/K)

private theorem earlier_pairs (X : Finset ℕ) :
    2 * ((X ×ˢ X).filter fun z => z.1 < z.2).card ≤ X.card*X.card-X.card := by
  let P := (X ×ˢ X).filter fun z => z.1 < z.2
  let Q := P.image Prod.swap
  have disj : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    exact lt_asymm (mem_filter.mp hw).2 (mem_filter.mp hz).2
  have sub : P ∪ Q ⊆ X.offDiag := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨hm, hlt⟩ := mem_filter.mp hz
      exact mem_offDiag.mpr ⟨(mem_product.mp hm).1,(mem_product.mp hm).2,hlt.ne⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      obtain ⟨hm,hlt⟩ := mem_filter.mp hw
      exact mem_offDiag.mpr ⟨(mem_product.mp hm).2,(mem_product.mp hm).1,hlt.ne.symm⟩
  have count := card_le_card sub
  rw [card_union_of_disjoint disj, offDiag_card] at count
  have eqcard : Q.card = P.card := card_image_of_injective P Prod.swap_injective
  change 2 * P.card ≤ _
  omega

/-- Finite bound with arbitrary horizontal and vertical cutoff h. -/
theorem square_bound (N h : ℕ) (X Y : Finset ℕ)
    (hX : X = (Icc 1 N).filter fun t => N < A094870 t)
    (hY : Y = Icc 1 N \ (Icc 1 N).image A094870)
    (equal : Y.card = X.card) (R F : Finset (ℕ × ℕ))
    (rise : ∀ t ∈ X, ∀ v ∈ Y, ∀ d : ℕ, h < d → 2*d < t →
      A094870 (t-d)+h < v → 2*A094870 (t-d) = v+A094870 (t-2*d) → (t,v) ∈ R)
    (fall : ∀ t ∈ X, ∀ v ∈ Y, ∀ d : ℕ, h < d → 2*d < t →
      v+h < A094870 (t-d) → A094870 (t-2*d) ≤ N →
      2*A094870 (t-d) = v+A094870 (t-2*d) → (t,v) ∈ F) :
    X.card*X.card + X.card ≤ 2*(R.card + F.card + 3*(X.card*h)) := by
  classical
  let b := A094870
  let inv := Function.invFun b
  have hinv (i : ℕ) : inv (b i) = i :=
    Function.leftInverse_invFun GreedyDisplacement.greedyInjective i
  let P := (X ×ˢ X).filter fun z => z.1 < z.2
  let outside := P.image (fun z => (z.2, 2*b ((z.1+z.2)/2) - b z.1))
  let shortTime := (X ×ˢ Icc 1 h).image (fun z => (z.1, 2*b (z.1-z.2)-b (z.1-2*z.2)))
  let shortUp := (Y ×ˢ Icc 1 h).image (fun z => (2*inv (z.1-z.2)-inv (z.1-2*z.2), z.1))
  let shortDown := (Y ×ˢ Icc 1 h).image (fun z => (2*inv (z.1+z.2)-inv (z.1+2*z.2), z.1))
  have cover : X ×ˢ Y ⊆ ((((outside ∪ shortTime) ∪ shortUp) ∪ shortDown) ∪ R) ∪ F := by
    rintro ⟨t,v⟩ hz
    obtain ⟨ht,hv⟩ := mem_product.mp hz
    have ht' := ht
    have hv' := hv
    rw [hX, mem_filter, mem_Icc] at ht'
    rw [hY, mem_sdiff, mem_Icc] at hv'
    have unused {i : ℕ} (hi : i ∈ Icc 1 N) : b i ≠ v := by
      rintro rfl
      exact hv'.2 (mem_image_of_mem b hi)
    rcases GreedyDisplacement.actualGreedy t v ht'.1.1 hv'.1.1
      (lt_of_le_of_lt hv'.1.2 ht'.2) with ⟨j,hj,he⟩ | ⟨d,hd,hdt,he⟩
    · exact (unused (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩) he).elim
    change 2*b (t-d) = v+b (t-2*d) at he
    have hp : t-2*d ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
    have hne : b (t-2*d) ≠ v := unused hp
    simp only [mem_union]
    by_cases out : N < b (t-2*d)
    · have hpair : (t-2*d,t) ∈ P := by
        apply mem_filter.mpr
        refine ⟨mem_product.mpr ⟨?_,ht⟩, by dsimp; omega⟩
        rw [hX]
        exact mem_filter.mpr ⟨hp,out⟩
      have hm : (t-2*d+t)/2 = t-d := by omega
      have hmem : (t,v) ∈ outside := by
        apply mem_image.mpr
        refine ⟨(t-2*d,t),hpair,?_⟩
        dsimp
        rw [hm]
        exact Prod.ext rfl (by omega)
      tauto
    by_cases htshort : d ≤ h
    · have hmem : (t,v) ∈ shortTime := by
        apply mem_image.mpr
        refine ⟨(t,d),mem_product.mpr ⟨ht,mem_Icc.mpr ⟨hd,htshort⟩⟩,?_⟩
        exact Prod.ext rfl (by dsimp; omega)
      tauto
    by_cases up : b (t-d) < v
    · by_cases long : b (t-d)+h < v
      · have hmem := rise t ht v hv d (by omega) hdt long he
        tauto
      · let k := v-b (t-d)
        have hk : k ∈ Icc 1 h := mem_Icc.mpr ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩
        have hm : v-k = b (t-d) := by dsimp [k]; omega
        have hl : v-2*k = b (t-2*d) := by dsimp [k]; omega
        have hmem : (t,v) ∈ shortUp := by
          apply mem_image.mpr
          refine ⟨(v,k),mem_product.mpr ⟨hv,hk⟩,?_⟩
          change (2*inv (v-k)-inv (v-2*k), v) = (t,v)
          rw [hm,hl,hinv,hinv]
          exact Prod.ext (by dsimp; omega) rfl
        tauto
    · by_cases long : v+h < b (t-d)
      · exact Or.inr (fall t ht v hv d (by omega) hdt long (Nat.le_of_not_gt out) he)
      · let k := b (t-d)-v
        have hk : k ∈ Icc 1 h := mem_Icc.mpr ⟨by dsimp [k]; omega, by dsimp [k]; omega⟩
        have hm : v+k = b (t-d) := by dsimp [k]; omega
        have hl : v+2*k = b (t-2*d) := by dsimp [k]; omega
        have hmem : (t,v) ∈ shortDown := by
          apply mem_image.mpr
          refine ⟨(v,k),mem_product.mpr ⟨hv,hk⟩,?_⟩
          change (2*inv (v+k)-inv (v+2*k), v) = (t,v)
          rw [hm,hl,hinv,hinv]
          exact Prod.ext (by dsimp; omega) rfl
        tauto
  have total := card_le_card cover
  rw [card_product,equal] at total
  have union1 := card_union_le outside shortTime
  have union2 := card_union_le (outside ∪ shortTime) shortUp
  have union3 := card_union_le ((outside ∪ shortTime) ∪ shortUp) shortDown
  have union4 := card_union_le (((outside ∪ shortTime) ∪ shortUp) ∪ shortDown) R
  have union5 := card_union_le ((((outside ∪ shortTime) ∪ shortUp) ∪ shortDown) ∪ R) F
  have outCard : outside.card ≤ P.card := card_image_le
  have ordCard : 2*P.card ≤ X.card*X.card-X.card := earlier_pairs X
  have short1 : shortTime.card ≤ X.card*h := card_image_le.trans_eq (by simp [Nat.card_Icc])
  have short2 : shortUp.card ≤ X.card*h := card_image_le.trans_eq (by simp [Nat.card_Icc,equal])
  have short3 : shortDown.card ≤ X.card*h := card_image_le.trans_eq (by simp [Nat.card_Icc,equal])
  have self_le : X.card ≤ X.card*X.card := Nat.le_mul_self _
  omega

theorem holes_eq_crossings {b : ℕ → ℕ} (hinj : Function.Injective b)
    (hpos : ∀ i, 0 < i → 0 < b i) (k : ℕ) :
    ((Icc 1 k) \ (Icc 1 k).image b).card = ((Icc 1 k).filter fun i => k < b i).card := by
  let low := (Icc 1 k).filter fun i => ¬ k < b i
  have inter_eq : Icc 1 k ∩ (Icc 1 k).image b = low.image b := by
    ext v
    constructor
    · intro hv
      obtain ⟨hcut, hearly⟩ := mem_inter.mp hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hearly
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, not_lt.mpr (mem_Icc.mp hcut).2⟩, rfl⟩
    · intro hv
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      obtain ⟨hi, hbi⟩ := mem_filter.mp hi
      exact mem_inter.mpr ⟨mem_Icc.mpr ⟨hpos i (mem_Icc.mp hi).1, le_of_not_gt hbi⟩,
        mem_image_of_mem b hi⟩
  have balance := card_sdiff_add_card_inter (Icc 1 k) ((Icc 1 k).image b)
  rw [inter_eq, card_image_of_injective _ hinj] at balance
  have partition := card_filter_add_card_filter_not (s := Icc 1 k) (fun i => k < b i)
  change ((Icc 1 k).filter fun i => k < b i).card + low.card = _ at partition
  omega

/-- Distinct later indices below the cut inject into its missing labels. -/
theorem late_low_card {b : ℕ → ℕ} (hinj : Function.Injective b)
    (hpos : ∀ i, 0 < i → 0 < b i) {k : ℕ} {S : Finset ℕ}
    (hs : ∀ i ∈ S, k < i ∧ b i ≤ k) : S.card ≤ ((Icc 1 k).filter fun i => k < b i).card := by
  rw [← holes_eq_crossings hinj hpos, ← card_image_of_injective S hinj]
  apply card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
  obtain ⟨hki, hbi⟩ := hs i hi
  refine mem_sdiff.mpr ⟨mem_Icc.mpr ⟨hpos i (by omega), hbi⟩, ?_⟩
  intro hm
  obtain ⟨j, hj, hji⟩ := mem_image.mp hm
  exact (Nat.not_le_of_lt hki) (hinj hji ▸ (mem_Icc.mp hj).2)

/-- Partition the indices into blocks of width h. Every upper outlier crosses
the right end of its block and every lower outlier crosses the left end. -/
theorem outliers_on_grid {b : ℕ → ℕ} (hinj : Function.Injective b)
    (hpos : ∀ i, 0 < i → 0 < b i) {N h J B : ℕ} (hh : 0 < h)
    (hcover : N ≤ J * h) (hcuts : ∀ j ≤ J, ((Icc 1 (j*h)).filter fun i => j*h < b i).card ≤ B) :
    ((Icc 1 N).filter fun i => i+h < b i).card ≤ B*J ∧
    ((Icc 1 N).filter fun i => b i+h < i).card ≤ B*J := by
  let block := fun i : ℕ => (i-1)/h
  have bounds {i : ℕ} (hi : i ∈ Icc 1 N) :
      block i * h < i ∧ i ≤ (block i+1)*h ∧ block i ∈ range J := by
    obtain ⟨hi, hiN⟩ := mem_Icc.mp hi
    have left := Nat.div_mul_le_self (i-1) h
    have right : i-1 < (block i+1)*h :=
      (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self (block i))
    have hJ : (i-1)/h < J := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
    exact ⟨by dsimp [block]; omega, by omega, mem_range.mpr hJ⟩
  constructor
  · let S := (Icc 1 N).filter fun i => i+h < b i
    have maps : ∀ i ∈ S, block i ∈ range J := fun i hi => (bounds (mem_filter.mp hi).1).2.2
    have fibers (j : ℕ) (hj : j ∈ range J) :
        (S.filter fun i => block i = j).card ≤ B := by
      apply le_trans _ (hcuts (j+1) (mem_range.mp hj))
      apply card_le_card
      intro i hi
      obtain ⟨hs, hij⟩ := mem_filter.mp hi
      obtain ⟨hiN, hbi⟩ := mem_filter.mp hs
      obtain ⟨hl, hr, _⟩ := bounds hiN
      rw [hij] at hl hr
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hiN).1,hr⟩, ?_⟩
      rw [Nat.add_mul, Nat.one_mul]
      omega
    simpa only [card_range] using card_le_mul_card_image_of_maps_to maps B fibers
  · let S := (Icc 1 N).filter fun i => b i+h < i
    have maps : ∀ i ∈ S, block i ∈ range J := fun i hi => (bounds (mem_filter.mp hi).1).2.2
    have fibers (j : ℕ) (hj : j ∈ range J) :
        (S.filter fun i => block i = j).card ≤ B := by
      apply le_trans _ (hcuts j (Nat.le_of_lt (mem_range.mp hj)))
      apply late_low_card hinj hpos
      intro i hi
      obtain ⟨hs, hij⟩ := mem_filter.mp hi
      obtain ⟨hiN, hbi⟩ := mem_filter.mp hs
      obtain ⟨hl, hr, _⟩ := bounds hiN
      rw [hij] at hl hr
      rw [Nat.add_mul, Nat.one_mul] at hr
      exact ⟨hl, by omega⟩
    simpa only [card_range] using card_le_mul_card_image_of_maps_to maps B fibers

theorem both_tails_of_sparse {b : ℕ → ℕ} (hinj : Function.Injective b)
    (hpos : ∀ i, 0 < i → 0 < b i) (hc : ∀ V : ℕ, 0 < V → ∃ M : ℕ, ∀ n ≥ M,
      ((Icc 1 n).filter fun i => n < b i).card ≤ n/V) (K : ℕ) (hK : 0 < K) :
    ∃ M : ℕ, ∀ N ≥ M,
      ((Icc 1 N).filter fun i => i+N/K < b i).card ≤ N/K ∧
      ((Icc 1 N).filter fun i => b i+N/K < i).card ≤ N/K := by
  let J := K+1
  have hJ : 0 < J := Nat.succ_pos K
  obtain ⟨M,hM⟩ := hc (J*J) (Nat.mul_pos hJ hJ)
  refine ⟨max M K * K, ?_⟩
  intro N hN
  let h := N/K
  have hbase : max M K ≤ h := (Nat.le_div_iff_mul_le hK).mpr hN
  have hwidth : K ≤ h := (le_max_right _ _).trans hbase
  have hh : 0 < h := hK.trans_le hwidth
  have hcover : N ≤ J*h := by
    have hceil : N < (h+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self h)
    dsimp [J]
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h K] at hceil
    omega
  have hcuts (j : ℕ) (hj : j ≤ J) : ((Icc 1 (j*h)).filter fun i => j*h < b i).card ≤ h/J := by
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    have hsmall := hM (j*h) ((le_max_left M K).trans (hbase.trans (Nat.le_mul_of_pos_left h hjpos)))
    have hprod := (Nat.le_div_iff_mul_le (Nat.mul_pos hJ hJ)).mp hsmall
    apply (Nat.le_div_iff_mul_le hJ).mpr
    apply Nat.le_of_mul_le_mul_right _ hJ
    calc
      ((Icc 1 (j*h)).filter fun i => j*h < b i).card * J * J ≤ j*h := by simpa only [Nat.mul_assoc] using hprod
      _ ≤ J*h := Nat.mul_le_mul_right h hj
      _ = h*J := Nat.mul_comm _ _
  obtain ⟨upper, lower⟩ := outliers_on_grid hinj hpos hh hcover hcuts
  exact ⟨upper.trans (Nat.div_mul_le_self h J), lower.trans (Nat.div_mul_le_self h J)⟩


theorem sparse_cuts (rising : H1) (falling : H2) (K : ℕ) (hK : 0 < K) :
    ∃ M : ℕ, ∀ N ≥ M, ((Icc 1 N).filter fun t => N < A094870 t).card ≤ N/K := by
  classical
  let L := K*8
  have hL : 0 < L := Nat.mul_pos hK (by decide)
  obtain ⟨M₁,h₁⟩ := rising L hL L hL
  obtain ⟨M₂,h₂⟩ := falling L hL L hL
  refine ⟨max M₁ M₂, fun N hN => ?_⟩
  let X := (Icc 1 N).filter fun t => N < A094870 t
  let Y := Icc 1 N \ (Icc 1 N).image A094870
  let h := N/L
  let R := (X ×ˢ Y).filter fun z => ∃ d : ℕ, h < d ∧ 2*d < z.1 ∧
    A094870 (z.1-d)+h < z.2 ∧ 2*A094870 (z.1-d) = z.2+A094870 (z.1-2*d)
  let F := (X ×ˢ Y).filter fun z => ∃ d : ℕ, h < d ∧ 2*d < z.1 ∧
    z.2+h < A094870 (z.1-d) ∧ A094870 (z.1-2*d) ≤ N ∧
    2*A094870 (z.1-d) = z.2+A094870 (z.1-2*d)
  have eqcard : Y.card = X.card := holes_eq_crossings GreedyDisplacement.greedyInjective
    (fun _ hi => GreedyDisplacement.positiveValue hi) N
  have bound := square_bound N h X Y rfl rfl eqcard R F
    (fun t ht v hv d hd hdt hu he => mem_filter.mpr
      ⟨mem_product.mpr ⟨ht,hv⟩,d,hd,hdt,hu,he⟩)
    (fun t ht v hv d hd hdt hl hp he => mem_filter.mpr
      ⟨mem_product.mpr ⟨ht,hv⟩,d,hd,hdt,hl,hp,he⟩)
  have hr : R.card ≤ h*h := h₁ N ((le_max_left _ _).trans hN) R
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have hf : F.card ≤ h*h := h₂ N ((le_max_right _ _).trans hN) F
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have hh : h = N/K/8 := (Nat.div_div_eq_div_mul N K 8).symm
  have hwidth : h*8 ≤ N/K := hh ▸ Nat.div_mul_le_self (N/K) 8
  change X.card ≤ N/K
  by_contra! more
  have large : 8*h < X.card := by omega
  have pos : 0 < X.card := by omega
  have lt_sq := Nat.mul_lt_mul_of_pos_right large pos
  have le_prod := Nat.mul_le_mul_left h (show 2*h ≤ X.card by omega)
  nlinarith only [bound,hr,hf,lt_sq,le_prod]

theorem both_tails (rising : H1) (falling : H2) :
    OMA.R_oeis_a095689_R2.H1 ∧ OMA.R_oeis_a095689_R2.H2 := by
  have tails := both_tails_of_sparse GreedyDisplacement.greedyInjective
    (fun _ hi => GreedyDisplacement.positiveValue hi) (sparse_cuts rising falling)
  constructor
  · intro K hK
    obtain ⟨M,hM⟩ := tails K hK
    exact ⟨M, fun N hN => (hM N hN).1⟩
  · intro K hK
    obtain ⟨M,hM⟩ := tails K hK
    exact ⟨M, fun N hN => (hM N hN).2⟩

theorem inverse_limit (rising : H1) (falling : H2) : type_of% @OMA.S_oeis_a095689.main := by
  obtain ⟨hu,hl⟩ := both_tails rising falling
  exact OMA.R_oeis_a095689_R2.main hu hl

theorem main : H1 → H2 → OMA.R_oeis_a095689_R2.H1 := by
  exact fun rising falling => (both_tails rising falling).1

end OMA.R_oeis_a095689_R2_H1_R2
