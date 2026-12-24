import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1

/-!
# A uniform lower bound on the modulus of a valid nine-set

We prove `422 ≤ N`, using neither the normalization of the smallest odd gcd nor
any restriction on the differences. Work with eight distinct doubles of points
of A. Their translates of restricted two- and three-sums give repeated four-
and five-sums. Combine the two second moment inequalities *before* estimating
the intersection terms. For any two centers, the same system of disjoint set
pairs controls both intersections after the common summands are removed.
Bollobás's inequality on that system bounds twice the first intersection plus
the second by 49, except for at most two ordered pairs of centers where 70
suffices. This forces at least 296 repeated sums across the two lengths. The
126 restricted four-sums occupy disjoint space after reflecting the five-sums.

Credit: @para1lel for this step. The reduction is by @manolosake. The master
multiset lemma, restricted-sum injectivity, the two double counts and the
Bonferroni inequalities below are from @ACabrejas's merged reduction
`reductions/Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R1.lean`. The weighted
set-pair argument, its application to simultaneous overlaps, and the resulting
uniform bound here are independent of the computer search for nine residues.
-/

namespace MinModulusPairs
open Finset Arxiv.«2607.08366»

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Distinct `k`-subset sums of a valid set `A`. -/
private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]

/-- Double-counting first moment: `∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, deg(g)`. -/
private lemma sum_card_eq_sum_deg {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) := by
  classical
  have h1 : ∀ z ∈ A, #(F z) = ∑ g ∈ A.biUnion F, (if g ∈ F z then (1 : ℕ) else 0) := by
    intro z hz
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun hg => ⟨⟨z, hz, hg⟩, hg⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

/-- Double-counting second moment over `A.offDiag`. -/
private lemma sum_offDiag_inter_eq_sum_deg_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, #(A.filter fun z => g ∈ F z) * (#(A.filter fun z => g ∈ F z) - 1) := by
  classical
  have h1 : ∀ p ∈ A.offDiag, #(F p.1 ∩ F p.2) =
      ∑ g ∈ A.biUnion F, (if g ∈ F p.1 ∧ g ∈ F p.2 then (1 : ℕ) else 0) := by
    intro p hp
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext g
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hg1, hg2⟩ => ⟨⟨p.1, (Finset.mem_offDiag.1 hp).1, hg1⟩, hg1, hg2⟩, fun h => h.2⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  let B := A.filter fun z => g ∈ F z
  have hcard : #(B.offDiag) = #B * (#B - 1) := by
    have := Finset.offDiag_card (s := B)
    have hmul : #B * #B - #B = #B * (#B - 1) := by
      cases hb : #B with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [← hcard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_offDiag, B]
  tauto

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {2, 3}`. -/
private lemma bonferroni_23 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    4 * ∑ z ∈ A, #(F z) ≤ 6 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h6U : 6 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 6 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h6U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]; nlinarith

/-- Second-moment Bonferroni inequality tight at multiplicities `m ∈ {3, 4}`. -/
private lemma bonferroni_34 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : α → Finset β) :
    6 * ∑ z ∈ A, #(F z) ≤ 12 * #(A.biUnion F) + ∑ p ∈ A.offDiag, #(F p.1 ∩ F p.2) := by
  classical
  rw [sum_card_eq_sum_deg, sum_offDiag_inter_eq_sum_deg_mul, Finset.mul_sum]
  have h12U : 12 * #(A.biUnion F) = ∑ _g ∈ A.biUnion F, 12 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h12U, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  set m := #(A.filter fun z => g ∈ F z)
  rcases m with _ | m
  · simp
  · rcases m with _ | m
    · simp
    · rcases m with _ | m
      · simp
      · rcases m with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; nlinarith

/-- Sixty times the chance of seeing all the left points before all the right
points, used only for sides of cardinality at most three. -/
private def weight (a b : ℕ) := 60 / (a+b).choose a

private lemma weight_step (a b : ℕ) (ha : a ≤ 3) (ha0 : 0 < a) (hb : b ≤ 3) :
    a * weight (a-1) b = (a+b) * weight a b := by
  interval_cases a <;> interval_cases b <;> decide

private lemma weight_sum {α : Type*} [DecidableEq α] (U S T : Finset α)
    (hS : S ⊆ U) (hT : T ⊆ U) (hd : Disjoint S T) (hpos : 0 < #S) (hs : #S ≤ 3) (ht : #T ≤ 3) :
    (∑ x ∈ U, if x ∈ T then 0 else weight #(S.erase x) #T) = #U * weight #S #T := by
  have hstu := Finset.union_subset hS hT
  let f (x : α) := if x ∈ T then 0 else weight #(S.erase x) #T
  have h1 : ∑ x ∈ S, f x = #S * weight (#S-1) #T := by
    refine sum_const_nat fun x hx => ?_
    simp only [f, if_neg (disjoint_left.mp hd hx), card_erase_of_mem hx]
  have h2 : ∑ x ∈ T, f x = 0 := by
    exact sum_eq_zero fun x hx => if_pos hx
  have h3 : ∑ x ∈ U \ (S ∪ T), f x = #(U \ (S ∪ T)) * weight #S #T := by
    refine sum_const_nat fun x hx => ?_
    obtain ⟨hs', ht'⟩ := not_or.mp (mt mem_union.mpr (mem_sdiff.mp hx).2)
    simp only [f, if_neg ht', erase_eq_of_notMem hs']
  change ∑ x ∈ U, f x = _
  have hcard := card_sdiff_add_card_eq_card hstu
  rw [card_union_of_disjoint hd] at hcard
  rw [← sum_sdiff hstu, sum_union hd, h1, h2, h3, add_zero, weight_step _ _ hs hpos ht,
    ← Nat.add_mul, hcard]

/-- Bollobás's set-pairs inequality, by induction conditioning on a first point.
The surviving pairs are precisely those whose right side avoids the point. -/
private lemma set_pairs {α ι : Type*} [DecidableEq α] (U : Finset α) (I : Finset ι)
    (S T : ι → Finset α) (hb : ∀ i ∈ I, S i ⊆ U ∧ T i ⊆ U ∧ #(S i) ≤ 3 ∧ #(T i) ≤ 3)
    (hc : ∀ i ∈ I, ∀ j ∈ I, Disjoint (S i) (T j) ↔ i = j) :
    ∑ i ∈ I, weight #(S i) #(T i) ≤ 60 := by
  classical
  induction U using Finset.strongInductionOn generalizing I S T with
  | _ U ih =>
    by_cases hsmall : #I ≤ 1
    · have W (i : ι) (_ : i ∈ I) : weight #(S i) #(T i) ≤ 60 := Nat.div_le_self _ _
      have h := sum_le_card_nsmul I _ 60 W
      rw [smul_eq_mul] at h
      omega
    have pos (i : ι) (hi : i ∈ I) : 0 < #(S i) := by
      by_contra! h
      have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      have uniq (j : ι) (hj : j ∈ I) := (hc i hi j hj).mp (by rw [he]; simp)
      exact hsmall (card_le_one.mpr fun j hj k hk => (uniq j hj).symm.trans (uniq k hk))
    have hu : 0 < #U := by
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #I by omega)
      exact (pos i hi).trans_le (card_le_card (hb i hi).1)
    have step (x : α) (hx : x ∈ U) :
        ∑ i ∈ I, (if x ∈ T i then 0 else weight #((S i).erase x) #(T i)) ≤ 60 := by
      rw [show (fun i => if x ∈ T i then 0 else weight #((S i).erase x) #(T i)) =
          (fun i => if x ∉ T i then weight #((S i).erase x) #(T i) else 0) by
            funext i; by_cases h : x ∈ T i <;> simp [h], ← sum_filter]
      refine ih _ (erase_ssubset hx) _ (fun i => (S i).erase x) T ?_ ?_
      · intro i hi
        obtain ⟨hi, hxi⟩ := mem_filter.mp hi
        obtain ⟨hS,hT,hs,ht⟩ := hb i hi
        exact ⟨erase_subset_erase x hS, subset_erase.mpr ⟨hT,hxi⟩,
          (card_le_card (erase_subset _ _)).trans hs, ht⟩
      · intro i hi j hj
        obtain ⟨hj,hxj⟩ := mem_filter.mp hj
        rw [← hc i (mem_filter.mp hi).1 j hj, disjoint_left, disjoint_left]
        exact ⟨fun h y hy hyt => h (mem_erase.mpr ⟨by rintro rfl; exact hxj hyt, hy⟩) hyt,
          fun h _ hy => h (mem_of_mem_erase hy)⟩
    have bound := sum_le_card_nsmul U _ 60 step
    rw [sum_comm, smul_eq_mul] at bound
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [Finset.mul_sum]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) bound
    intro i hi
    obtain ⟨hS,hT,hs,ht⟩ := hb i hi
    exact (weight_sum U (S i) (T i) hS hT ((hc i hi i hi).mpr rfl) (pos i hi) hs ht).symm


section Differences
variable {N : ℕ} {A : Finset (ZMod N)}

private lemma same_difference (hv : IsValidMod A) {S T P Q : Finset (ZMod N)}
    (hs : S ⊆ A) (ht : T ⊆ A) (hp : P ⊆ A) (hq : Q ⊆ A)
    (hd : Disjoint S T) (hd' : Disjoint P Q) (h1 : #S = #T) (h2 : #P = #Q)
    (he : ∑ x ∈ S, x - ∑ x ∈ T, x = ∑ x ∈ P, x - ∑ x ∈ Q, x)
    (hc : Disjoint S Q) : S = P ∧ T = Q := by
  have hm := multiset_eq_of_valid hv (P.val + T.val)
    (fun x hx => (Multiset.mem_add.mp hx).elim (fun h => hp h) (fun h => ht h))
    (S ∪ Q) (union_subset hs hq) (by rw [Multiset.card_add,card_val,card_val,card_union_of_disjoint hc]; omega)
    (by rw [Multiset.sum_add,Finset.sum_val,Finset.sum_val,sum_union hc]; simp only [id_eq]; linear_combination -he)
  have hmem (x : ZMod N) : x ∈ P ∨ x ∈ T ↔ x ∈ S ∨ x ∈ Q := by
    rw [← mem_union, ← mem_union]
    change x ∈ P ∪ T ↔ x ∈ (S ∪ Q).val
    rw [← hm, Multiset.mem_add, mem_union]; rfl
  refine ⟨?_, ?_⟩
  · ext x
    have a : x ∈ S → x ∉ T := fun h => disjoint_left.mp hd h
    have b : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hd' h
    exact ⟨fun h => ((hmem x).mpr (.inl h)).resolve_right (a h),
      fun h => ((hmem x).mp (.inl h)).resolve_right (b h)⟩
  · ext x
    exact ⟨fun h => ((hmem x).mp (.inr h)).resolve_left (disjoint_left.mp hd.symm h),
      fun h => ((hmem x).mpr (.inr h)).resolve_left (disjoint_left.mp hd'.symm h)⟩

private lemma diff_unique (hv : IsValidMod A) {x y u v : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hvv : v ∈ A)
    (hxy : x ≠ y) (huv : u ≠ v) (he : x - y = u - v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  by_cases h : x = v
  · by_cases h' : y = u
    · exact .inr ⟨h,h'⟩
    have H := same_difference hv (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hvv)
      (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy) (by simpa) (by simpa)
      (by simp) (by simp) (by simpa using he.symm) (by simpa using Ne.symm h')
    simp at H
    exact .inl ⟨H.1.symm,H.2.symm⟩
  have H := same_difference hv (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr hu) (singleton_subset_iff.mpr hvv) (by simpa) (by simpa)
    (by simp) (by simp) (by simpa using he) (by simpa)
  exact .inl (by simpa using H)

private def shifts (A : Finset (ZMod N)) (k : ℕ) (z : ZMod N) : Finset (ZMod N) :=
  (A.powersetCard k).image fun S => z + ∑ x ∈ S, x

private def reps (A : Finset (ZMod N)) (d : ZMod N) :=
  (A.powerset ×ˢ A.powerset).filter fun p => Disjoint p.1 p.2 ∧ #p.1 = #p.2 ∧ #p.1 ≤ 3 ∧
    (∑ x ∈ p.1, x) - ∑ x ∈ p.2, x = d

private lemma mem_reps {d : ZMod N} {p : Finset (ZMod N) × Finset (ZMod N)} :
    p ∈ reps A d ↔ (p.1 ⊆ A ∧ p.2 ⊆ A) ∧ Disjoint p.1 p.2 ∧ #p.1 = #p.2 ∧ #p.1 ≤ 3 ∧
      (∑ x ∈ p.1, x) - ∑ x ∈ p.2, x = d := by
  simp only [reps,mem_filter,mem_product,mem_powerset]

private lemma reps_cross (hv : IsValidMod A) {d : ZMod N}
    {p q : Finset (ZMod N) × Finset (ZMod N)} (hp : p ∈ reps A d) (hq : q ∈ reps A d) :
    Disjoint p.1 q.2 ↔ p = q := by
  obtain ⟨⟨hs,ht⟩,hd,hst,_,he⟩ := mem_reps.mp hp
  obtain ⟨⟨hu,hv'⟩,hd',huv,_,he'⟩ := mem_reps.mp hq
  refine ⟨fun h => ?_, by rintro rfl; exact hd⟩
  exact Prod.ext_iff.mpr (same_difference hv hs ht hu hv' hd hd' hst huv (he.trans he'.symm) h)

private lemma reps_pos {d : ZMod N} (hd : d ≠ 0)
    {p : Finset (ZMod N) × Finset (ZMod N)} (hp : p ∈ reps A d) : 0 < #p.1 := by
  obtain ⟨_,_,he,_,hs⟩ := mem_reps.mp hp
  by_contra! ht
  rw [card_eq_zero.mp (by omega : #p.1 = 0), card_eq_zero.mp (by omega : #p.2 = 0),
    sum_empty, sub_self] at hs
  exact hd hs.symm

/-- Ways to restore common points to disjoint representatives to get two k-sets. -/
private def restoreCount (k j : ℕ) := if j ≤ k then (9 - (j+j)).choose (k-j) else 0

private lemma inter_bound (ha : #A = 9) (k : ℕ) (hk : k ≤ 3) (z w : ZMod N) :
    #(shifts A k z ∩ shifts A k w) ≤ ∑ p ∈ reps A (w-z), restoreCount k #p.1 := by
  let f (p : Finset (ZMod N) × Finset (ZMod N)) :=
    if #p.1 ≤ k then ((A \ (p.1 ∪ p.2)).powersetCard (k - #p.1)).image
      (fun R => z + ∑ x ∈ p.1 ∪ R, x) else ∅
  have sub : shifts A k z ∩ shifts A k w ⊆ (reps A (w-z)).biUnion f := by
    intro g hg
    obtain ⟨hg,hg'⟩ := mem_inter.mp hg
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hg
    obtain ⟨T,ht,hst⟩ := mem_image.mp hg'
    obtain ⟨hS,hks⟩ := mem_powersetCard.mp hs
    obtain ⟨hT,hkt⟩ := mem_powersetCard.mp ht
    let R := S ∩ T
    have hsr : R ⊆ S := inter_subset_left
    have htr : R ⊆ T := inter_subset_right
    have hsc := card_sdiff_add_card_eq_card hsr
    have htc := card_sdiff_add_card_eq_card htr
    refine mem_biUnion.mpr ⟨(S \ R,T \ R), mem_reps.mpr ?_, ?_⟩
    · dsimp only
      refine ⟨⟨(sdiff_subset.trans hS), (sdiff_subset.trans hT)⟩, ?_, by omega, by omega, ?_⟩
      · exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hx).2
          (mem_inter.mpr ⟨(mem_sdiff.mp hx).1, (mem_sdiff.mp hy).1⟩)
      · rw [← sum_sdiff hsr, ← sum_sdiff htr] at hst
        linear_combination -hst
    · simp only [f, if_pos (show #(S \ R) ≤ k by omega)]
      refine mem_image.mpr ⟨R, mem_powersetCard.mpr ⟨?_, by omega⟩, ?_⟩
      · intro x hx
        refine mem_sdiff.mpr ⟨hS (hsr hx), fun h => ?_⟩
        exact (mem_union.mp h).elim (fun h => (mem_sdiff.mp h).2 hx)
          (fun h => (mem_sdiff.mp h).2 hx)
      · rw [sdiff_union_of_subset hsr]
  refine (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ?_))
  intro p hp
  obtain ⟨⟨hs,ht⟩,hd,he,_,_⟩ := mem_reps.mp hp
  simp only [f,restoreCount]
  split_ifs
  · apply card_image_le.trans
    rw [card_powersetCard,card_sdiff_of_subset (union_subset hs ht),ha,
      card_union_of_disjoint hd,he]
  · simp

private def gain (j : ℕ) := 2 * restoreCount 2 j + restoreCount 3 j

/-- A singleton difference forces the opposite endpoints in all the other
representatives. Deleting them preserves the cross intersections and makes the
weights of the residual pairs much larger. -/
private lemma gains_bound (hv : IsValidMod A) {d : ZMod N} (hd : d ≠ 0) :
    ∑ p ∈ reps A d, gain #p.1 ≤ 49 + if d = -d then 21 else 0 := by
  have B := set_pairs A (reps A d) Prod.fst Prod.snd
    (by
      intro p hp
      obtain ⟨⟨hs,ht⟩,_,he,hk,_⟩ := mem_reps.mp hp
      exact ⟨hs,ht,hk,he ▸ hk⟩)
    (fun _ hp _ hq => reps_cross hv hp hq)
  by_cases h : d = -d ∨ ¬ ∃ p ∈ reps A d, #p.1 = 1
  · have step : ∑ p ∈ reps A d, 60 * gain #p.1 ≤
        ∑ p ∈ reps A d, (49 + if d = -d then 21 else 0) * weight #p.1 #p.2 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨_,_,he,hk,_⟩ := mem_reps.mp hp
      have pos := reps_pos hd hp
      rw [← he]
      split_ifs with hs
      · interval_cases j : #p.1 <;> decide
      · have aux : #p.1 ≠ 1 := fun heq => h.elim hs fun H => H ⟨p,hp,heq⟩
        have h2 : 2 ≤ #p.1 := by omega
        interval_cases j : #p.1 <;> decide
    rw [← Finset.mul_sum, ← Finset.mul_sum] at step
    split_ifs at * <;> omega
  push Not at h
  obtain ⟨hn,p,hp,hp1⟩ := h
  obtain ⟨_,_,he,_,hdp⟩ := mem_reps.mp hp
  obtain ⟨x,hx⟩ := card_eq_one.mp hp1
  obtain ⟨y,hy⟩ := card_eq_one.mp (he.symm.trans hp1)
  rw [hx,hy,sum_singleton,sum_singleton] at hdp
  let J := (reps A d).erase p
  have props (q) (hq : q ∈ J) : y ∈ q.1 ∧ x ∈ q.2 ∧ 2 ≤ #q.1 := by
    obtain ⟨hne,hq⟩ := mem_erase.mp hq
    have hsy : y ∈ q.1 := by
      have h := mt (reps_cross hv hq hp).mp hne
      simpa [hy] using h
    have htx : x ∈ q.2 := by
      have h := mt (reps_cross hv hp hq).mp (Ne.symm hne)
      simpa [hx] using h
    refine ⟨hsy,htx,?_⟩
    obtain ⟨_,_,heq,_,hdq⟩ := mem_reps.mp hq
    by_contra! hsize
    have eq1 : q.1 = {y} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hsy)
      (by rw [card_singleton]; omega) |>.symm
    have eq2 : q.2 = {x} := eq_of_subset_of_card_le (singleton_subset_iff.mpr htx)
      (by rw [card_singleton]; omega) |>.symm
    rw [eq1,eq2,sum_singleton,sum_singleton] at hdq
    exact hn (by linear_combination -hdp - hdq)
  have reduced := set_pairs A J (fun q => q.1.erase y) (fun q => q.2.erase x)
    (by
      intro q hq
      obtain ⟨⟨hs,ht⟩,_,he,hk,_⟩ := mem_reps.mp (mem_of_mem_erase hq)
      exact ⟨(erase_subset _ _).trans hs, (erase_subset _ _).trans ht,
        (card_le_card (erase_subset _ _)).trans hk,
        (card_le_card (erase_subset _ _)).trans (he ▸ hk)⟩)
    (by
      intro q hq r hr
      have q0 := mem_of_mem_erase hq
      have r0 := mem_of_mem_erase hr
      refine ⟨fun h => (reps_cross hv q0 r0).mp ?_, fun heq => ?_⟩
      · refine disjoint_left.mpr fun a ha hb => ?_
        exact disjoint_left.mp h (mem_erase.mpr ⟨fun E => disjoint_left.mp ((reps_cross hv r0 r0).mpr rfl)
          (E.symm ▸ (props r hr).1) hb,ha⟩) (mem_erase.mpr ⟨fun E =>
            disjoint_left.mp ((reps_cross hv q0 q0).mpr rfl) ha (E.symm ▸ (props q hq).2.1),hb⟩)
      · exact ((reps_cross hv q0 r0).mpr heq).mono (erase_subset _ _) (erase_subset _ _))
  have small : ∑ q ∈ J, 60 * gain #q.1 ≤
      ∑ q ∈ J, 14 * weight #(q.1.erase y) #(q.2.erase x) := by
    refine sum_le_sum fun q hq => ?_
    obtain ⟨_,_,he,hk,_⟩ := mem_reps.mp (mem_of_mem_erase hq)
    obtain ⟨hy,hx,h2⟩ := props q hq
    rw [card_erase_of_mem hy,card_erase_of_mem hx,← he]
    interval_cases j : #q.1 <;> decide
  rw [← Finset.mul_sum, ← Finset.mul_sum] at small
  rw [← add_sum_erase _ _ hp, hp1, if_neg hn]
  have g1 : gain 1 = 35 := by decide
  change gain 1 + ∑ q ∈ J, gain #q.1 ≤ _
  omega

variable [NeZero N]

private lemma order_two {x y : ZMod N} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : x = -x) (he' : y = -y) : x = y := by
  have : NeZero x := ⟨hx⟩
  have : NeZero y := ⟨hy⟩
  apply ZMod.val_injective N
  have h1 := congrArg ZMod.val he
  have h2 := congrArg ZMod.val he'
  rw [ZMod.val_neg_of_ne_zero] at h1 h2
  have := x.val_lt
  have := y.val_lt
  omega

private lemma eight_centers (ha : #A = 9) (hv : IsValidMod A) :
    8 ≤ #(A.image fun a => 2*a) := by
  by_contra! h
  have maps : Set.MapsTo (fun a => 2*a) (A : Set (ZMod N))
      (↑(A.image fun a => 2*a) : Set (ZMod N)) := fun x hx => mem_image_of_mem _ hx
  obtain ⟨x,hx,y,hy,hxy,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(A.image fun a => 2*a) < #A by omega) maps
  obtain ⟨u,hu,v,hv',huv,huv'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show #(A.image fun a => 2*a) < #(A.erase x) by rw [card_erase_of_mem hx]; omega)
    (fun a ha => maps (mem_of_mem_erase ha))
  have eqd := order_two (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr huv) (by linear_combination he)
    (by linear_combination huv')
  exact (diff_unique hv hx hy (mem_of_mem_erase hu) (mem_of_mem_erase hv') hxy huv eqd).elim
    (fun e => (mem_erase.mp hu).1 e.1.symm) (fun e => (mem_erase.mp hv').1 e.1.symm)

private lemma unique_exception (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) :
    #(C.offDiag.filter (fun p => p.2-p.1 = -(p.2-p.1))) ≤ 2 := by
  let E := C.offDiag.filter (fun p => p.2-p.1 = -(p.2-p.1))
  by_cases h : E.Nonempty
  · obtain ⟨⟨x,y⟩,hp⟩ := h
    have ss : E ⊆ {(x,y),(y,x)} := by
      rintro ⟨u,v⟩ hq
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hq,he'⟩ := mem_filter.mp hq
      obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hp
      obtain ⟨hu,hv',huv⟩ := mem_offDiag.mp hq
      dsimp only at hx hy hu hv' hxy huv he he'
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (hc hx)
      obtain ⟨b,hb,rfl⟩ := mem_image.mp (hc hy)
      obtain ⟨c,hc',rfl⟩ := mem_image.mp (hc hu)
      obtain ⟨d,hd,rfl⟩ := mem_image.mp (hc hv')
      have hab : b ≠ a := by rintro rfl; exact hxy rfl
      have hcd : d ≠ c := by rintro rfl; exact huv rfl
      have e1 := sub_ne_zero.mpr (Ne.symm hxy)
      have e2 := sub_ne_zero.mpr (Ne.symm huv)
      have eqd := order_two e1 e2 he he'
      have cases : b-a = d-c ∨ b-a = c-d := by
        by_cases hh : b-a = d-c
        · exact .inl hh
        have e := order_two (sub_ne_zero.mpr hh) e1 (by linear_combination eqd) he
        exact .inr (by linear_combination -e)
      rcases cases with h | h
      · rcases diff_unique hv hb ha hd hc' hab hcd h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
      · rcases diff_unique hv hb ha hc' hd hab hcd.symm h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    exact (card_le_card ss).trans card_le_two
  · change #E ≤ 2
    rw [not_nonempty_iff_eq_empty.mp h]; simp

omit [NeZero N] in
private lemma count_shifts (hv : IsValidMod A) (k : ℕ) (z : ZMod N) :
    #(shifts A k z) = (#A).choose k := by
  unfold shifts
  refine (card_image_of_injOn ?_).trans (card_powersetCard k A)
  intro S hs T ht h
  exact subset_sum_inj hv k hs ht (add_left_cancel h)

/-- Use the second moment at multiplicities 2,3 for the pairs and 3,4 for the
triples. Their error terms admit a *joint* bound by the weighted inequality. -/
private lemma repeated_sums (ha : #A = 9) (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) (h8 : #C = 8) :
    296 ≤ #(C.biUnion (shifts A 2)) + #(C.biUnion (shifts A 3)) := by
  let overlap (k : ℕ) (p : ZMod N × ZMod N) := #(shifts A k p.1 ∩ shifts A k p.2)
  have joint : ∑ p ∈ C.offDiag, (2 * overlap 2 p + overlap 3 p) ≤
      ∑ p ∈ C.offDiag, (49 + if p.2 - p.1 = -(p.2 - p.1) then 21 else 0) := by
    refine sum_le_sum fun p hp => ?_
    have hd : p.2 - p.1 ≠ 0 := sub_ne_zero.mpr (mem_offDiag.mp hp).2.2.symm
    have h := gains_bound hv hd
    simp only [gain, sum_add_distrib, ← Finset.mul_sum] at h
    exact (Nat.add_le_add (Nat.mul_le_mul_left 2 (inter_bound ha 2 (by decide) p.1 p.2))
      (inter_bound ha 3 (by decide) p.1 p.2)).trans h
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, ← sum_filter,
      sum_const, smul_eq_mul, offDiag_card, h8, sum_const, smul_eq_mul] at joint
  have e := unique_exception hv hc
  have j : 2 * ∑ p ∈ C.offDiag, overlap 2 p + ∑ p ∈ C.offDiag, overlap 3 p ≤ 2786 := by omega
  dsimp only [overlap] at j
  have s2 := bonferroni_23 C (shifts A 2)
  have s3 := bonferroni_34 C (shifts A 3)
  rw [sum_const_nat (fun z _ => count_shifts hv 2 z), h8, ha, show (9 : ℕ).choose 2 = 36 by decide] at s2
  rw [sum_const_nat (fun z _ => count_shifts hv 3 z), h8, ha, show (9 : ℕ).choose 3 = 84 by decide] at s3
  omega

omit [NeZero N] in
/-- Every repeated sum has a non-squarefree witness supported on A. -/
private lemma repeated_witness {k : ℕ} {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) {z : ZMod N} (hz : z ∈ C.biUnion (shifts A k)) :
    ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧ P.card = k + 2 ∧ P.sum = z ∧ ¬P.Nodup := by
  obtain ⟨c,hc',hz⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hc hc')
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hz
  obtain ⟨hS,hk⟩ := mem_powersetCard.mp hs
  refine ⟨x ::ₘ x ::ₘ S.val, ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp only [Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | h
    · exact hx
    · exact hx
    · exact hS h
  · simp [hk]
  · simp only [Multiset.sum_cons,Finset.sum_val,id_eq,two_mul,add_assoc]
  · simp

/-- Pack restricted four-sums, repeated four-sums, and the complements of
repeated five-sums disjointly in the cyclic group. -/
private lemma packing (ha : #A = 9) (hv : IsValidMod A) {C : Finset (ZMod N)}
    (hc : C ⊆ A.image (fun a => 2*a)) :
    126 + #(C.biUnion (shifts A 2)) + #(C.biUnion (shifts A 3)) ≤ N := by
  let S := (A.powersetCard 4).image fun P => ∑ x ∈ P, x
  let R := C.biUnion (shifts A 2)
  let T := C.biUnion (shifts A 3)
  let f (y : ZMod N) := (∑ x ∈ A, x) - y
  have hs : #S = 126 := by
    unfold S
    rw [card_powersetCard_sum hv 4, ha]; decide
  have ds : Disjoint S R := by
    refine disjoint_left.mpr fun g hg hr => ?_
    obtain ⟨D,hD,rfl⟩ := mem_image.mp hg
    obtain ⟨hd,h4⟩ := mem_powersetCard.mp hD
    obtain ⟨P,hP,hk,hsum,hnd⟩ := repeated_witness hc hr
    exact hnd ((multiset_eq_of_valid hv P hP D hd (by omega) hsum).symm ▸ D.nodup)
  have dt : Disjoint (S ∪ R) (T.image f) := by
    refine disjoint_left.mpr fun g hg ht => ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨Q,hQ,h5,he,hnd⟩ := repeated_witness hc hy
    have h : ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ A) ∧ P.card = 4 ∧ P.sum = f y := by
      rcases mem_union.mp hg with h | h
      · obtain ⟨D,hD,hd⟩ := mem_image.mp h
        obtain ⟨hs,h4⟩ := mem_powersetCard.mp hD
        exact ⟨D.val, fun _ hx => hs hx, (card_val _).trans h4, by simpa using hd⟩
      · obtain ⟨P,hP,hk,hp,_⟩ := repeated_witness hc h
        exact ⟨P,hP,hk,hp⟩
    obtain ⟨P,hP,h4,hp⟩ := h
    have eq := multiset_eq_of_valid hv (P + Q)
      (fun x hx => (Multiset.mem_add.mp hx).elim (fun h => hP x h) (fun h => hQ x h))
      A (Subset.rfl) (by rw [Multiset.card_add]; omega)
      (by rw [Multiset.sum_add,hp,he,show f y = (∑ x ∈ A, x) - y from rfl,sub_add_cancel])
    exact hnd (Multiset.nodup_add.mp (eq.symm ▸ A.nodup)).2.1
  have hc' : #(S ∪ R ∪ T.image f) ≤ Fintype.card (ZMod N) := card_le_univ _
  have hf : Function.Injective f := fun _ _ h => sub_right_inj.mp h
  rw [card_union_of_disjoint dt,card_union_of_disjoint ds,hs,card_image_of_injective _ hf,ZMod.card] at hc'
  exact hc'

/-- Uniform lower bound, independent of the normalized difference and closure conditions. -/
theorem modulus_ge_422 (ha : #A = 9) (hv : IsValidMod A) : 422 ≤ N := by
  obtain ⟨C,hc,h8⟩ := exists_subset_card_eq (eight_centers ha hv)
  have := repeated_sums ha hv hc h8
  have := packing ha hv hc
  omega

end Differences
end MinModulusPairs

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R1.H3 := by
  intro _ B _ _ _ hB _ _ _ _ _ hvalid
  exact (by decide : ¬422 ≤ 420) (MinModulusPairs.modulus_ge_422 hB hvalid)

