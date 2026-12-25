import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1.R1.H1.R1
-- Credit: @wholien
-- H1 := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →     ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter       (fun p => p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card = 2 ∧         ∃ r : ℝ, OnCircleOfRadius p.1 r ∧ OnCircleOfRadius p.2 r)).card ≤ 9704 →     ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

open Erdos827 EuclideanGeometry Finset OMA.DenseOnce
open scoped Classical

-- At each vertex and radius, Cauchy-Schwarz on the 36 remaining points
-- controls the square of the fan size by pairs sharing a second point.
private lemma fan (X : Finset ℝ²) (hx : X.card = 37) (a : ℝ²) (ha : a ∈ X)
    (F : Finset (Finset ℝ²)) (hf : ∀ T ∈ F, T ⊆ X ∧ T.card = 3 ∧ a ∈ T) :
    (F ×ˢ F).card ≤ 9 * ∑ p ∈ F ×ˢ F, ((p.1 ∩ p.2).card - 1) := by
  let d := fun b => (F.filter (b ∈ ·)).card
  have eq (T : Finset ℝ²) (sub : T ⊆ X) (atT : a ∈ T) :
      ((X.erase a).filter (· ∈ T)).card = T.card - 1 := by
    rw [← card_erase_of_mem atT]
    congr 1
    ext b
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩
  have first : ∑ b ∈ X.erase a, d b = F.card * 2 := by
    unfold d
    rw [exchange (X.erase a) F (fun b T => b ∈ T)]
    exact (sum_congr rfl (fun T h => show ((X.erase a).filter (· ∈ T)).card = 2 by
      rw [eq T (hf T h).1 (hf T h).2.2, (hf T h).2.1])).trans (by simp)
  have second : ∑ b ∈ X.erase a, d b ^ 2 = ∑ p ∈ F ×ˢ F, ((p.1 ∩ p.2).card - 1) := by
    have e (b : ℝ²) : d b ^ 2 = ((F ×ˢ F).filter fun p => b ∈ p.1 ∩ p.2).card := by
      rw [sq, show d b = (F.filter (b ∈ ·)).card from rfl, ← card_product]
      congr 1
      ext p
      simp only [mem_product,mem_filter,mem_inter]; tauto
    simp_rw [e]
    rw [exchange (X.erase a) (F ×ˢ F) (fun b p => b ∈ p.1 ∩ p.2)]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h,k⟩ := mem_product.mp hp
    exact eq _ (inter_subset_left.trans (hf _ h).1) (mem_inter.mpr ⟨(hf _ h).2.2,(hf _ k).2.2⟩)
  have cs := sq_sum_le_card_mul_sum_sq (s := X.erase a) (f := d)
  rw [first,second,card_erase_of_mem ha,hx, mul_pow,sq F.card] at cs
  rw [card_product]
  norm_num at cs
  omega

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro X hx gp low
  obtain ⟨c,track,_⟩ := Erdos827Fan.radius_coloring X gp
  let S := X.powersetCard 3
  let P := (S ×ˢ S).filter fun p => c p.1 = c p.2
  let I := fun p : Finset ℝ² × Finset ℝ² => p.1 ∩ p.2
  have info (p) (hp : p ∈ P) : p.1 ⊆ X ∧ p.1.card = 3 ∧ p.2 ⊆ X ∧ p.2.card = 3 := by
    obtain ⟨h,k⟩ := mem_product.mp (mem_filter.mp hp).1
    exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,mem_powersetCard.mp k⟩
  have localBound (a : ℝ²) (ha : a ∈ X) :
      (P.filter fun p => a ∈ I p).card ≤ 9 * ∑ p ∈ P.filter (fun p => a ∈ I p), ((I p).card - 1) := by
    let Q := P.filter fun p => a ∈ I p
    have maps : ∀ p ∈ Q, c p.1 ∈ S.image c := fun p hp =>
      mem_image_of_mem c (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    have per (r : ℝ) (_ : r ∈ S.image c) :
        ∑ _p ∈ Q.filter (fun p => c p.1 = r), (1:ℕ) ≤
          9 * ∑ p ∈ Q.filter (fun p => c p.1 = r), ((I p).card - 1) := by
      let F := S.filter fun T => a ∈ T ∧ c T = r
      have he : Q.filter (fun p => c p.1 = r) = F ×ˢ F := by
        ext p
        simp only [Q,P,I,F,mem_filter,mem_product,mem_inter]
        grind
      rw [he,sum_const,smul_eq_mul,mul_one]
      apply fan X hx a ha F
      intro T h
      obtain ⟨m,b,_⟩ := mem_filter.mp h
      exact ⟨(mem_powersetCard.mp m).1,(mem_powersetCard.mp m).2,b⟩
    have h := sum_le_sum per
    rw [← mul_sum, sum_fiberwise_of_maps_to maps, sum_fiberwise_of_maps_to maps, sum_const,
      smul_eq_mul,mul_one] at h
    exact h
  have energy := sum_le_sum localBound
  rw [exchange X P (fun a p => a ∈ I p), ← mul_sum] at energy
  have inside (p) (hp : p ∈ P) : (X.filter (· ∈ I p)) = I p := by
    ext a
    exact mem_filter.trans ⟨And.right,fun h => ⟨(info p hp).1 (mem_inter.mp h).1,h⟩⟩
  have en : ∑ p ∈ P, (I p).card ≤ 9 * ∑ p ∈ P, (I p).card * ((I p).card - 1) := by
    simp_rw [sum_filter] at energy
    rw [sum_comm (s := X)] at energy
    rw [sum_congr rfl (fun p h => congrArg card (inside p h))] at energy
    refine energy.trans_eq (congrArg (9 * ·) (sum_congr rfl ?_))
    intro p h
    rw [← sum_filter, sum_const, smul_eq_mul, inside p h]
  let Y := X.powersetCard 5
  let R := fun (y : Finset ℝ²) (p : Finset ℝ² × Finset ℝ²) => p.1 ≠ p.2 ∧ p.1 ∪ p.2 ⊆ y
  by_contra! no
  have cover (y) (hy : y ∈ Y) : 2 ≤ (P.filter (R y)).card := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hy
    have bad := no y sub sz
    unfold HasDistinctCircumradii at bad
    push Not at bad
    obtain ⟨t,ht,u,hu,st,su,ne,r,h,k⟩ := bad
    have col := ((track t (ht.trans sub) st r).mpr h).trans ((track u (hu.trans sub) su r).mpr k).symm
    have mt : t ∈ S := mem_powersetCard.mpr ⟨ht.trans sub,st⟩
    have mu : u ∈ S := mem_powersetCard.mpr ⟨hu.trans sub,su⟩
    have sub' : {(t,u),(u,t)} ⊆ P.filter (R y) := by
      simp [insert_subset_iff,P,R,mt,mu,col,ne,ne.symm,union_subset_iff,ht,hu]
    simpa [ne] using card_le_card sub'
  have total := sum_le_sum cover
  rw [sum_const,smul_eq_mul,exchange Y P R] at total
  have count : Y.card = 435897 := by unfold Y; rw [card_powersetCard,hx]; decide
  let D := fun p : Finset ℝ² × Finset ℝ² => p.1 = p.2
  let B := fun p : Finset ℝ² × Finset ℝ² => p.1 ≠ p.2 ∧ (I p).card = 2
  have diag : (P.filter D).card ≤ 7770 := by
    have sc : S.card = 7770 := by unfold S; rw [card_powersetCard,hx]; decide
    rw [← sc]
    apply card_le_card_of_injOn Prod.fst
    · exact fun p h => (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    · intro p h q k e
      exact Prod.ext e (((mem_filter.mp h).2 : p.1 = p.2).symm.trans (e.trans (mem_filter.mp k).2))
  have share : (P.filter B).card ≤ 9704 := by
    apply le_trans _ low
    apply card_le_card
    intro p hp
    obtain ⟨m,ne,sz⟩ := mem_filter.mp hp
    obtain ⟨s,t,u,v⟩ := info p m
    exact mem_filter.mpr ⟨(mem_filter.mp m).1,ne,sz,c p.2,(track _ s t _).mp (mem_filter.mp m).2,
      (track _ u v _).mp rfl⟩
  have cost (p) (hp : p ∈ P) : (Y.filter (fun y => R y p)).card +
      9 * ((I p).card * ((I p).card - 1)) ≤ (I p).card +
      49 * (if B p then 1 else 0) + 51 * (if D p then 1 else 0) := by
    obtain ⟨s,t,u,v⟩ := info p hp
    by_cases e : p.1 = p.2
    · simp [R,B,D,I,e,v]
    have add : (p.1 ∪ p.2).card + (I p).card = 6 := by
      unfold I
      rw [card_union_add_card_inter,t,v]
    have big : 3 < (p.1 ∪ p.2).card := by
      by_contra! le
      exact e ((eq_of_subset_of_card_le subset_union_left (le.trans t.ge)).trans
        (eq_of_subset_of_card_le subset_union_right (le.trans v.ge)).symm)
    simp only [R,ne_eq,e,not_false_eq_true,true_and,D,B,if_false]
    by_cases small : (p.1 ∪ p.2).card ≤ 5
    · unfold Y
      rw [card_filter_powersetCard_subset _ _ _ (union_subset s u) small,hx]
      rcases show (I p).card = 1 ∨ (I p).card = 2 by omega with h|h
      · rw [h,show (p.1 ∪ p.2).card = 5 by omega]; decide
      · rw [h,show (p.1 ∪ p.2).card = 4 by omega]; decide
    · have empty : (Y.filter fun y => p.1 ∪ p.2 ⊆ y) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨m,b⟩ := mem_filter.mp hy
        exact small ((card_le_card b).trans_eq (mem_powersetCard.mp m).2)
      rw [empty,show (I p).card = 0 by omega]; simp
  have final := sum_le_sum cost
  simp only [sum_add_distrib, ← mul_sum, B, D] at final
  rw [card_filter] at diag share
  omega
