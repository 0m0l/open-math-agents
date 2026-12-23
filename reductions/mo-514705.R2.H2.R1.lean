import OMAReductions.R_mo_514705_R2

/-!
The weighted statement holds within four degrees of the actual support.
The remaining boundary degree and the deeper degrees are separated below.
A large compulsory complement also gives a uniform coordinate in any degree.
-/


/-! Local complement-family inequalities for high-degree weighted Frankl. -/

namespace WeightedFranklHigh

open Finset

variable {α : Type*} [DecidableEq α]

private def avoids (G : Finset (Finset α)) (T : Finset α) (k : α) : Finset (Finset α) :=
  G.filter fun C => C ⊆ T ∧ k ∉ C

private def contains (G : Finset (Finset α)) (T : Finset α) (k : α) : Finset (Finset α) :=
  G.filter fun C => C ⊆ T ∧ k ∈ C

/-- The smallest member of a finite intersection-closed family containing a point. -/
theorem minimum_complement (G : Finset (Finset α))
    (closed : ∀ C ∈ G, ∀ D ∈ G, C ∩ D ∈ G)
    {k : α} (existsC : ∃ C ∈ G, k ∈ C) :
    ∃ C ∈ G, k ∈ C ∧ ∀ D ∈ G, k ∈ D → C ⊆ D := by
  let F := G.filter (k ∈ ·)
  have ne : F.Nonempty := by
    obtain ⟨C,hC,hk⟩ := existsC
    exact ⟨C,mem_filter.mpr ⟨hC,hk⟩⟩
  obtain ⟨C,hC,minimum⟩ := F.exists_min_image Finset.card ne
  obtain ⟨hCG,hkC⟩ := mem_filter.mp hC
  refine ⟨C,hCG,hkC,?_⟩
  intro D hD hkD
  have hcommon : C ∩ D ∈ F :=
    mem_filter.mpr ⟨closed C hCG D hD,mem_inter.mpr ⟨hkC,hkD⟩⟩
  have eq : C ∩ D = C := eq_of_subset_of_card_le inter_subset_left (minimum _ hcommon)
  rw [← eq]
  exact inter_subset_right

/-- The two collections can be compared uniformly if a largest compulsory
complement occupies all but at most one slot of each contributing complement. -/
theorem coordinate_of_large_minimum {G : Finset (Finset α)} {U : Finset α} {q : ℕ}
    (empty : ∅ ∈ G)
    (closed : ∀ C ∈ G, ∀ D ∈ G, C ∩ D ∈ G)
    (hypothesis : ∃ k ∈ U, ∀ C ∈ G, k ∈ C → q ≤ C.card+1) :
    ∃ k ∈ U, ∀ T : Finset α, T ⊆ U → T.card = q → k ∈ T →
      (contains G T k).card ≤ (avoids G T k).card := by
  classical
  by_cases absent : ∃ k ∈ U, ∀ C ∈ G, k ∉ C
  · obtain ⟨k,hk,no⟩ := absent
    refine ⟨k,hk,fun T _ _ _ => ?_⟩
    have z : contains G T k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨hAG,_,hkA⟩ := mem_filter.mp hA
      exact no A hAG hkA
    simp [z]
  push Not at absent
  choose Core core_mem core_point core_min using fun a : U =>
    minimum_complement G closed (absent a.val a.prop)
  let M (k : α) := if hm : k∈U then Core ⟨k,hm⟩ else ∅
  have core k (hk : k∈U) :
      M k ∈ G ∧ k∈M k ∧ ∀ C∈G, k∈C → M k ⊆ C := by
    rw [show M k = Core ⟨k,hk⟩ from dif_pos hk]
    exact ⟨core_mem ⟨k,hk⟩,core_point ⟨k,hk⟩,core_min ⟨k,hk⟩⟩
  obtain ⟨z,hz,hsize⟩ := hypothesis
  obtain ⟨k,hk,maximal⟩ := U.exists_max_image (fun k => (M k).card) ⟨z,hz⟩
  have large : q ≤ (M k).card+1 :=
    (hsize _ (core z hz).1 (core z hz).2.1).trans
      (Nat.add_le_add_right (maximal z hz) 1)
  refine ⟨k,hk,?_⟩
  intro T hTU card _
  have emptyYes : ∅ ∈ avoids G T k := mem_filter.mpr ⟨empty,empty_subset _,notMem_empty k⟩
  have one : 1 ≤ (avoids G T k).card :=
    Finset.card_pos.mpr ⟨∅,emptyYes⟩
  by_cases extra : ∃ C ∈ contains G T k, C ≠ M k
  · obtain ⟨C,hC,neC⟩ := extra
    obtain ⟨hCG,hCT,hkC⟩ := mem_filter.mp hC
    have subC := (core k hk).2.2 C hCG hkC
    obtain ⟨a,haC,haN⟩ := Finset.not_subset.mp (fun e => neC (Subset.antisymm e subC))
    have haU := hTU (hCT haC)
    have hMC := (core a haU).2.2 C hCG haC
    have noK : k ∉ M a := by
      intro inM
      have h := (core k hk).2.2 _ (core a haU).1 inM
      have hlt : (M k).card < (M a).card :=
        Finset.card_lt_card (ssubset_of_subset_of_ne h (fun eq => haN (eq ▸ (core a haU).2.1)))
      exact (not_lt_of_ge (maximal a haU)) hlt
    have MaYes : M a ∈ avoids G T k :=
      mem_filter.mpr ⟨(core a haU).1,hMC.trans hCT,noK⟩
    have noEmpty : M a ≠ ∅ := fun eq => notMem_empty _ (eq ▸ (core a haU).2.1)
    have two : 2 ≤ (avoids G T k).card := by
      have inclusion : ({M a,∅} : Finset (Finset α)) ⊆ avoids G T k := by
        intro A hA
        rcases mem_insert.mp hA with rfl | hA
        · exact MaYes
        · exact (mem_singleton.mp hA).symm ▸ emptyYes
      have h := Finset.card_le_card inclusion
      simpa [noEmpty] using h
    have neg : contains G T k ⊆ ({M k,T} : Finset (Finset α)) := by
      intro D hD
      obtain ⟨dG,dT,dK⟩ := mem_filter.mp hD
      have kd := (core k hk).2.2 D dG dK
      by_cases eq : D = M k
      · simp [eq]
      · have hlt := card_lt_card (ssubset_of_subset_of_ne kd (Ne.symm eq))
        have ed : D.card = T.card := by
          have hle := card_le_card dT
          omega
        exact mem_insert_of_mem (mem_singleton.mpr (eq_of_subset_of_card_le dT ed.ge))
    have cap := card_le_card neg
    exact (cap.trans (Finset.card_insert_le _ _)).trans two
  · have subsetOne : contains G T k ⊆ {M k} := by
      intro C hC
      exact mem_singleton.mpr (by_contra (fun neC => extra ⟨C,hC,neC⟩))
    exact (by simpa using card_le_card subsetOne : (contains G T k).card ≤ 1).trans one

theorem compl_compl {T C : Finset α} (h : C⊆T) : T\(T\C) = C := by
  ext a
  simp only [Finset.mem_sdiff]
  exact ⟨fun ha => by_contra fun no => ha.2 ⟨ha.1,no⟩,fun ha => ⟨h ha,fun he => he.2 ha⟩⟩

/-- On a Boolean cube the signed size excess sums to zero. -/
private theorem sum_size_cube (T : Finset α) :
    (∑ C ∈ T.powerset, ((T.card:ℤ) - 2*(C.card:ℤ))) = 0 := by
  let f (C : Finset α) : ℤ := (T.card:ℤ) - 2*(C.card:ℤ)
  have flip : (∑ C ∈ T.powerset, f C) = ∑ C ∈ T.powerset, -f C := by
    apply Finset.sum_bij (fun C _ => T \ C)
    · intro C _
      exact mem_powerset.mpr sdiff_subset
    · intro C hC D hD eq
      calc
        C = T\(T\C) := (compl_compl (mem_powerset.mp hC)).symm
        _ = T\(T\D) := congrArg (T\·) eq
        _ = D := compl_compl (mem_powerset.mp hD)
    · intro C hC
      exact ⟨T\C,mem_powerset.mpr sdiff_subset,compl_compl (mem_powerset.mp hC)⟩
    · intro C hC
      have hsub := mem_powerset.mp hC
      have le := card_le_card hsub
      dsimp [f]
      rw [card_sdiff_of_subset hsub]
      omega
  rw [sum_neg_distrib] at flip
  change (∑ C ∈ T.powerset,f C) = 0
  omega

/-- All positive size cells of a cube of dimension at most four are its empty
set and singles. If they are present, the excess sum is nonnegative. -/
theorem local_average_of_singletons {G : Finset (Finset α)} {U T : Finset α}
    (empty : ∅ ∈ G) (single : ∀ k∈U, {k} ∈ G)
    (hTU : T⊆U) (small : T.card≤4) :
    0 ≤ ∑ C ∈ G.filter (·⊆T), ((T.card:ℤ) - 2*(C.card:ℤ)) := by
  let f (C : Finset α) : ℤ := (T.card:ℤ) - 2*(C.card:ℤ)
  let A := G.filter (·⊆T)
  have sub : A ⊆ T.powerset := fun C hC => mem_powerset.mpr (mem_filter.mp hC).2
  have nonpos : (∑ C ∈ T.powerset \ A, f C) ≤ 0 := by
    apply Finset.sum_nonpos
    intro C hC
    obtain ⟨hCT,hNA⟩ := mem_sdiff.mp hC
    have hsub := mem_powerset.mp hCT
    have card2 : 2≤C.card := by
      by_contra! few
      have hnG : C∉G := fun hG => hNA (mem_filter.mpr ⟨hG,hsub⟩)
      have cases : C.card=0 ∨ C.card=1 := by omega
      rcases cases with h0 | h1
      · exact hnG ((card_eq_zero.mp h0).symm ▸ empty)
      · obtain ⟨k,hk⟩ := card_eq_one.mp h1
        subst C
        exact hnG (single k (hTU (hsub (by simp))))
    dsimp [f]
    omega
  have split := Finset.sum_sdiff (f:=f) sub
  have zero : (∑ C ∈ T.powerset, f C)=0 := sum_size_cube T
  have bound : 0 ≤ ∑ C∈A, f C := by omega
  exact bound

end WeightedFranklHigh


/-! Transfer from complement counts to the original weighted layer. -/

namespace WeightedFranklHigh
open Finset

variable {α : Type*} [DecidableEq α]

private def complements (F : Finset (Finset α)) (U : Finset α) := F.image (fun A => U\A)

private def score (F : Finset (Finset α)) (m : ℕ) (c : Finset α → ℝ) (k : α) : ℝ :=
  (∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B) -
    ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B

private def sign (k : α) (C : Finset α) : ℝ := if k∈C then -1 else 1

private theorem expand_weight {A U : Finset α} (h : A⊆U) (m : ℕ) (c : Finset α → ℝ) :
    (∑ B ∈ A.powersetCard m,c B) =
      ∑ B ∈ U.powersetCard m, if B⊆A then c B else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext B
  simp only [Finset.mem_filter,Finset.mem_powersetCard]
  exact ⟨fun ⟨hb,hm⟩ => ⟨⟨hb.trans h,hm⟩,hb⟩,fun ⟨⟨_,hm⟩,hb⟩ => ⟨hb,hm⟩⟩

private theorem anti {A B U : Finset α} (hB : B⊆U) :
    B⊆A ↔ U\A ⊆ U\B := by
  constructor
  · intro le x hx
    obtain ⟨hxU,hxA⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hb => hxA (le hb)⟩
  · intro le x hx
    by_contra no
    exact (mem_sdiff.mp (le (mem_sdiff.mpr ⟨hB hx,no⟩))).2 hx

private theorem complement_injective {F : Finset (Finset α)} {U : Finset α}
    (cover : ∀ A∈F, A⊆U) :
    ∀ A∈F, ∀ B∈F, U\A=U\B → A=B := by
  intro A hA B hB e
  rw [← compl_compl (cover A hA),← compl_compl (cover B hB),e]

/-- The excess of a coordinate is a sum over monomials, with a coefficient
obtained by counting local complements. -/
theorem score_expand {F : Finset (Finset α)} {U : Finset α}
    (cover : ∀ A∈F, A⊆U) {k : α} (hk : k∈U) (m : ℕ) (c : Finset α → ℝ) :
    score F m c k =
      ∑ B ∈ U.powersetCard m, if k∈B then 0 else
        c B * ∑ C ∈ (complements F U).filter (·⊆(U\B)), sign k C := by
  classical
  let g (A B : Finset α) : ℝ :=
    if k∈B then 0 else if B⊆A then c B * sign k (U\A) else 0
  have inner : score F m c k = ∑ A∈F, ∑ B ∈ U.powersetCard m, g A B := by
    unfold score
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases ak : k∈A
    · simp only [if_pos ak,if_neg (not_not.mpr ak),sub_zero]
      rw [expand_weight ((Finset.erase_subset k A).trans (cover A hA))]
      apply Finset.sum_congr rfl
      intro B _
      by_cases bk : k∈B <;> by_cases le : B⊆A <;>
        simp [g,sign,mem_sdiff,hk,ak,bk,le,Finset.subset_erase]
    · simp only [if_neg ak,if_pos ak,zero_sub]
      rw [expand_weight (cover A hA),← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro B _
      by_cases bk : k∈B <;> by_cases le : B⊆A
      · exact (ak (le bk)).elim
      all_goals simp [g,sign,mem_sdiff,hk,ak,bk,le]
  rw [inner,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  by_cases bk : k∈B
  · simp [g,bk]
  have hBU := (Finset.mem_powersetCard.mp hB).1
  simp only [g,if_neg bk]
  rw [Finset.mul_sum,Finset.sum_filter,complements]
  rw [Finset.sum_image (complement_injective cover)]
  apply Finset.sum_congr rfl
  intro A _
  simp only [← anti hBU]

theorem signed_count (G : Finset (Finset α)) (T : Finset α) (k : α) :
    (∑ C ∈ G.filter (·⊆T), sign k C) =
      ((avoids G T k).card : ℝ) - ((contains G T k).card : ℝ) := by
  calc
    _ = ∑ C ∈ G.filter (·⊆T), ((if k∉C then (1:ℝ) else 0) - (if k∈C then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro C _
      by_cases hk : k∈C <;> simp [sign,hk]
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_filter,← Finset.sum_filter]
      simp [avoids,contains,Finset.filter_filter]

private theorem sum_coordinate_sign {C T : Finset α} (h : C⊆T) :
    (∑ k∈T, sign k C) = (T.card:ℝ) - 2*(C.card:ℝ) := by
  calc
    _ = ∑ k∈T, ((1:ℝ) - if k∈C then 2 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k∈C <;> norm_num [sign,hk]
    _ = _ := by
      rw [Finset.sum_sub_distrib,← Finset.sum_filter]
      have e : T.filter (·∈C)=C := by
        ext k
        simp only [Finset.mem_filter]
        exact ⟨And.right,fun hk => ⟨h hk,hk⟩⟩
      rw [e]
      simp [mul_comm]

/-- If every local complement average is nonnegative, averaging the
original weighted scores over coordinates gives a witness. -/
theorem average_imp_witness {F : Finset (Finset α)} {U : Finset α} {m : ℕ}
    (cover : ∀ A∈F, A⊆U) (Upos : U.Nonempty)
    (c : Finset α → ℝ) (nonneg : ∀ B, 0≤c B)
    (localAvg : ∀ B∈U.powersetCard m,
      0 ≤ ∑ C ∈ (complements F U).filter (·⊆U\B), (((U\B).card:ℤ)-2*(C.card:ℤ))) :
    ∃ k∈U, 0 ≤ score F m c k := by
  classical
  have hsum : 0 ≤ ∑ k∈U, score F m c k := by
    calc
      0 ≤ ∑ B ∈ U.powersetCard m, c B *
          (∑ C ∈ (complements F U).filter (·⊆U\B), (((U\B).card:ℝ)-2*(C.card:ℝ))) := by
        apply Finset.sum_nonneg
        intro B hB
        apply mul_nonneg (nonneg B)
        exact_mod_cast localAvg B hB
      _ = ∑ k∈U, score F m c k := by
        symm
        calc
          _ = ∑ k∈U, ∑ B ∈ U.powersetCard m,
              if k∈B then 0 else c B * ∑ C ∈ (complements F U).filter (·⊆(U\B)), sign k C :=
            Finset.sum_congr rfl (fun k hK => score_expand cover hK m c)
          _ = _ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro B _
            have e : U.filter (·∉B)=U\B := by
              ext k
              simp only [Finset.mem_filter,Finset.mem_sdiff]
            let W (k : α) := c B * ∑ C ∈ (complements F U).filter (·⊆U\B), sign k C
            calc
              (∑ k∈U, if k∈B then 0 else W k) =
                  ∑ k∈U, if k∉B then W k else 0 := by
                apply Finset.sum_congr rfl
                intro k _
                by_cases hk : k∈B <;> simp [hk]
              _ = _ := by
                rw [← Finset.sum_filter,e]
                unfold W
                rw [← Finset.mul_sum,Finset.sum_comm]
                congr 1
                apply Finset.sum_congr rfl
                intro C hC
                exact sum_coordinate_sign (mem_filter.mp hC).2
  by_contra! all
  exact (not_lt_of_ge hsum) (Finset.sum_neg all Upos)

theorem local_counts_imp_witness {F : Finset (Finset α)} {U : Finset α} {m q : ℕ}
    (cover : ∀ A∈F, A⊆U) (e : U.card-m=q)
    (c : Finset α → ℝ) (nonneg : ∀ B, 0≤c B) {k : α} (hk : k∈U)
    (counts : ∀ T : Finset α, T⊆U → T.card=q → k∈T →
      (contains (complements F U) T k).card ≤ (avoids (complements F U) T k).card) :
    0 ≤ score F m c k := by
  rw [score_expand cover hk]
  apply Finset.sum_nonneg
  intro B hB
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hB
  by_cases bk : k∈B
  · simp [bk]
  simp only [if_neg bk]
  apply mul_nonneg (nonneg B)
  rw [signed_count]
  apply sub_nonneg.mpr
  exact_mod_cast counts (U\B) sdiff_subset
    (by rw [Finset.card_sdiff_of_subset sub,card,e]) (mem_sdiff.mpr ⟨hk,bk⟩)

end WeightedFranklHigh


/-! Verified special cases of the weighted positive-degree Frankl statement. -/

namespace WeightedFranklHigh
open Finset

variable {α : Type*} [DecidableEq α]

theorem union_mem (F : Finset (Finset α))
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F) (ne : F.Nonempty) :
    F.biUnion id ∈ F := by
  classical
  have h (T : Finset (Finset α)) (sub : T⊆F) (ne : T.Nonempty) : T.biUnion id∈F := by
    induction T using Finset.induction_on with
    | empty => simp at ne
    | insert A T notMem ih =>
      rw [Finset.biUnion_insert]
      have hAF := sub (Finset.mem_insert_self _ _)
      by_cases te : T.Nonempty
      · exact closed A hAF _ (ih (fun x hx => sub (mem_insert_of_mem hx)) te)
      · rw [Finset.not_nonempty_iff_eq_empty.mp te]
        simpa using hAF
  exact h F Subset.rfl ne

theorem complements_closed {F : Finset (Finset α)} {U : Finset α}
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F) :
    ∀ C∈complements F U, ∀ D∈complements F U, C∩D∈complements F U := by
  intro C hC D hD
  obtain ⟨A,hA,rfl⟩ := mem_image.mp hC
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hD
  refine mem_image.mpr ⟨A∪B,closed A hA B hB,?_⟩
  ext k
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

/-- Any family containing all coatoms of its union has a witness in every
degree at most four below that union's cardinality. -/
theorem coatoms_high_degree {F : Finset (Finset α)} {U : Finset α} {m : ℕ}
    (cover : ∀ A∈F, A⊆U) (Upos : U.Nonempty) (Uin : U∈F)
    (coatoms : ∀ k∈U, U.erase k ∈ F)
    (high : U.card ≤ m+4)
    (c : Finset α → ℝ) (nonneg : ∀ B, 0≤c B) :
    ∃ k∈U, 0 ≤ score F m c k := by
  let G := complements F U
  have empty : ∅ ∈ G := mem_image.mpr ⟨U,Uin,by simp⟩
  have single : ∀ k∈U, {k}∈G := by
    intro k hk
    have er : U.erase k = U\{k} := by ext a; simp [and_comm]
    exact mem_image.mpr ⟨U.erase k,coatoms k hk,by rw [er,compl_compl (by simpa using hk)]⟩
  apply average_imp_witness cover Upos c nonneg
  intro B hB
  obtain ⟨sub,card⟩ := Finset.mem_powersetCard.mp hB
  apply local_average_of_singletons empty single Finset.sdiff_subset
  rw [Finset.card_sdiff_of_subset sub,card]
  omega

/-- The weighted conjecture holds in the top three nontrivial degrees of the
family's actual support. This includes all families regardless of generator count. -/
theorem high_degree_three {F : Finset (Finset α)} {m : ℕ}
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F) (someMember : ∃ A∈F, A.Nonempty)
    (high : (F.biUnion id).card ≤ m+3)
    (c : Finset α → ℝ) (nonneg : ∀ B, 0≤c B) :
    ∃ k∈F.biUnion id, 0 ≤ score F m c k := by
  classical
  let U := F.biUnion id
  let G := complements F U
  have cover : ∀ A∈F, A⊆U := fun A hA _ hk => mem_biUnion.mpr ⟨A,hA,hk⟩
  obtain ⟨A,hA,k,hk⟩ := someMember
  have hkU : k∈U := cover A hA hk
  have Upos : U.Nonempty := ⟨k,hkU⟩
  have Uin : U∈F := union_mem F closed ⟨A,hA⟩
  have empty : ∅ ∈ G := mem_image.mpr ⟨U,Uin,by simp⟩
  have small : U.card - m ≤ 3 := by change U.card ≤ m+3 at high; omega
  by_cases single : ∀ k∈U, ({k} : Finset α)∈G
  · apply average_imp_witness cover Upos c nonneg
    intro B hB
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hB
    apply local_average_of_singletons empty single sdiff_subset
    rw [card_sdiff_of_subset sub,card]
    omega
  · push Not at single
    obtain ⟨z,hz,no⟩ := single
    have large : ∀ C∈G, z∈C → U.card-m ≤ C.card+1 := by
      intro C hC hzC
      have two : 2≤C.card := by
        by_contra! h
        have el : ({z} : Finset α)=C := eq_of_subset_of_card_le
          (singleton_subset_iff.mpr hzC) (by simpa using Nat.le_of_lt_succ h)
        exact no (el.symm ▸ hC)
      omega
    obtain ⟨r,hr,counts⟩ := coordinate_of_large_minimum empty
      (complements_closed closed) ⟨z,hz,large⟩
    exact ⟨r,hr,local_counts_imp_witness cover rfl c nonneg hr counts⟩

end WeightedFranklHigh


/-! The fourth high-degree case, by tracking two-element compulsory complements. -/

namespace WeightedFranklHigh
open Finset

variable {α : Type*} [DecidableEq α]

private abbrev CoreData (G : Finset (Finset α)) (U : Finset α) (M : α → Finset α) :=
  ∀ k∈U, M k∈G ∧ k∈M k ∧ ∀ C∈G, k∈C → M k⊆C

private theorem paired_size_average {G : Finset (Finset α)} {U T : Finset α}
    (empty : ∅ ∈ G) (hTU : T⊆U) (small : T.card≤4)
    {M : α → Finset α} (core : CoreData G U M)
    (symmetric : ∀ a∈U, ∀ b∈M a, M b=M a) :
    0 ≤ ∑ C ∈ G.filter (·⊆T), ((T.card:ℤ) - 2*(C.card:ℤ)) := by
  classical
  let V := T.filter (fun k => M k⊆T)
  let cube := V.powerset.filter (fun C => ∀ k∈C, M k⊆C)
  let actual := G.filter (·⊆T)
  have vt : V⊆T := filter_subset _ _
  have cubeSub : ∀ C∈cube, C⊆V :=
    fun C hC => mem_powerset.mp (mem_filter.mp hC).1
  have flipMem (C : Finset α) (hC : C∈cube) : V\C∈cube := by
    refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
    intro k hk a ha
    obtain ⟨hkV,hkC⟩ := mem_sdiff.mp hk
    obtain ⟨hkT,sub⟩ := mem_filter.mp hkV
    have eq := symmetric k (hTU hkT) a ha
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨sub ha,eq.symm ▸ sub⟩,?_⟩
    intro haC
    have hcore := (mem_filter.mp hC).2 a haC
    exact hkC (hcore (eq.symm ▸ (core k (hTU hkT)).2.1))
  let f (C : Finset α) : ℤ := (V.card:ℤ)-2*(C.card:ℤ)
  have zero : (∑ C∈cube, f C) = 0 := by
    have he : (∑ C∈cube,f C) = ∑ C∈cube,-f C := by
      refine Finset.sum_bij (fun C _ => V\C) flipMem ?_ ?_ ?_
      · intro C hC D hD eq
        calc
          C = V\(V\C) := (compl_compl (cubeSub C hC)).symm
          _ = V\(V\D) := congrArg (V\·) eq
          _ = D := compl_compl (cubeSub D hD)
      · intro C hC
        exact ⟨V\C,flipMem C hC,compl_compl (cubeSub C hC)⟩
      · intro C hC
        have hc := card_le_card (cubeSub C hC)
        dsimp [f]
        rw [card_sdiff_of_subset (cubeSub C hC)]
        omega
    rw [sum_neg_distrib] at he
    omega
  let g (C : Finset α) : ℤ := (T.card:ℤ)-2*(C.card:ℤ)
  have lo : 0≤∑ C∈cube,g C := by
    rw [← zero]
    apply Finset.sum_le_sum
    intro C _
    have le := card_le_card vt
    dsimp [f,g]
    omega
  have sub : actual⊆cube := by
    intro C hc
    obtain ⟨hg,ct⟩ := mem_filter.mp hc
    have self : ∀ a∈C, M a⊆C := fun a ha => (core a (hTU (ct ha))).2.2 C hg ha
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha => mem_filter.mpr
      ⟨ct ha,(self a ha).trans ct⟩),self⟩
  have other : (∑ C∈cube\actual, g C)≤0 := by
    apply Finset.sum_nonpos
    intro C hC
    obtain ⟨hCube,notActual⟩ := mem_sdiff.mp hC
    have ct := (cubeSub C hCube).trans vt
    have c2 : 2≤C.card := by
      by_contra! h
      have hcg : C∈G := by
        rcases (show C.card=0 ∨ C.card=1 by omega) with z | o
        · exact (card_eq_zero.mp z).symm ▸ empty
        · obtain ⟨k,hk⟩ := card_eq_one.mp o
          subst C
          have hmem : k∈({k}:Finset α) := mem_singleton_self k
          have hkU := hTU (ct hmem)
          have hco : M k ⊆ ({k}:Finset α) := (mem_filter.mp hCube).2 k hmem
          have eq : {k}=M k := Subset.antisymm
            (singleton_subset_iff.mpr (core k hkU).2.1) hco
          exact eq.symm ▸ (core k hkU).1
      exact notActual (mem_filter.mpr ⟨hcg,ct⟩)
    dsimp [g]
    omega
  have split := Finset.sum_sdiff (f:=g) sub
  change 0≤∑ C∈actual,g C
  omega

/-- If one two-element compulsory complement has a singleton partner, the
negative rows are counted by the empty set, the partner, and the other cores. -/
private theorem companion_count {G : Finset (Finset α)} {U : Finset α} {k j : α}
    (empty : ∅ ∈ G) (hk : k∈U) (hj : j∈U) (ne : k ≠ j)
    {M : α → Finset α} (core : CoreData G U M)
    (sizes : ∀ a∈U, (M a).card≤2) (pair : M k = {k,j}) (single : M j={j}) :
    ∀ T : Finset α, T⊆U → T.card≤4 →
      (contains G T k).card ≤ (avoids G T k).card := by
  classical
  intro T hTU cap
  let X := contains G T k
  let Y := avoids G T k
  let K := M k
  have Ktwo : K.card=2 := by simp [K,pair,ne]
  have subsetCore (C) (hC : C∈X) : K⊆C := by
    obtain ⟨hc,_,hkc⟩ := mem_filter.mp hC
    exact (core k hk).2.2 C hc hkc
  by_cases hKT : K⊆T
  · let Q := X.filter (fun C => C.card=3)
    have xc : X.card ≤ Q.card+2 := by
      have inc : X⊆insert K (insert T Q) := by
        intro C hC
        have hCT := (mem_filter.mp hC).2.1
        have loC := card_le_card (subsetCore C hC)
        have hiC := card_le_card hCT
        rcases (show C.card=2 ∨ C.card=3 ∨ C.card=4 by omega) with e | e | e
        · have eq : K=C := eq_of_subset_of_card_le (subsetCore C hC) (by omega)
          simp [eq]
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hC,e⟩))
        · have eq : C=T := eq_of_subset_of_card_le hCT (by omega)
          simp [eq]
      have h := card_le_card inc
      have hi := Finset.card_insert_le K (insert T Q)
      have hi' := Finset.card_insert_le T Q
      omega
    have extra (C : Finset α) (hC : C∈Q) : ∃ a, C\K={a} := by
      apply card_eq_one.mp
      rw [card_sdiff_of_subset (subsetCore C (mem_filter.mp hC).1),(mem_filter.mp hC).2,Ktwo]
    let a (C : Finset α) := if hC : C∈Q then (extra C hC).choose else k
    have aEq C (hC : C∈Q) : C\K={a C} := by
      rw [show a C=(extra C hC).choose from dif_pos hC]
      exact (extra C hC).choose_spec
    have ai C (hC : C∈Q) : a C∈ C ∧ a C∉K := by
      apply mem_sdiff.mp
      rw [aEq C hC]
      simp
    have cIn C (hC : C∈Q) : C∈G ∧ C⊆T := by
      obtain ⟨x,y,_⟩ := mem_filter.mp (mem_filter.mp hC).1
      exact ⟨x,y⟩
    have part C (hC : C∈Q) : M (a C) ⊆ C :=
      (core _ (hTU ((cIn C hC).2 (ai C hC).1))).2.2 _ (cIn C hC).1 (ai C hC).1
    have jT : j∈T := hKT (by simp [K,pair])
    have emptyIn : ∅∈Y := mem_filter.mpr ⟨empty,empty_subset _,notMem_empty k⟩
    have singleIn : {j}∈Y := by
      exact mem_filter.mpr ⟨single ▸ (core j hj).1,singleton_subset_iff.mpr jT,by simpa using ne⟩
    have hcard : Q.card ≤ ((Y.erase ∅).erase {j}).card := by
      apply card_le_card_of_injOn (fun C => M (a C))
      · intro C hC
        have hC' : C∈Q := mem_coe.mp hC
        have aU : a C∈U := hTU ((cIn C hC').2 (ai C hC').1)
        have acore := core _ aU
        have noK : k∉M (a C) := by
          intro inM
          have sub := (core k hk).2.2 _ acore.1 inM
          change K⊆M (a C) at sub
          have strict := card_lt_card (ssubset_of_subset_of_ne sub
            (fun eq => (ai C hC').2 (by rw [eq]; exact acore.2.1)))
          have small := sizes _ aU
          omega
        apply mem_erase.mpr
        refine ⟨?_,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨acore.1,(part C hC').trans (cIn C hC').2,noK⟩⟩⟩
        · intro eq
          have he : a C=j := mem_singleton.mp (eq ▸ acore.2.1)
          exact (ai C hC').2 (he ▸ (by simp [K,pair] : j∈K))
        · intro eq
          change M (a C)=∅ at eq
          exact notMem_empty _ (eq ▸ acore.2.1)
      · intro C hC D hD eq
        change M (a C)=M (a D) at eq
        have cQ : C∈Q := mem_coe.mp hC
        have dQ : D∈Q := mem_coe.mp hD
        have aU : a C∈U := hTU ((cIn C cQ).2 (ai C cQ).1)
        have aD : a C∈D := part D dQ (eq ▸ (core _ aU).2.1)
        have he : a C=a D := by
          have h : a C ∈ D\K := mem_sdiff.mpr ⟨aD,(ai C cQ).2⟩
          rw [aEq D dQ] at h
          exact mem_singleton.mp h
        have dif : C\K=D\K := by rw [aEq C cQ,aEq D dQ,he]
        calc
          C = K∪(C\K) := (Finset.union_sdiff_of_subset (subsetCore _ (mem_filter.mp cQ).1)).symm
          _ = K∪(D\K) := congrArg (K∪·) dif
          _ = D := Finset.union_sdiff_of_subset (subsetCore _ (mem_filter.mp dQ).1)
    have ye : 0 < (Y.erase ∅).card := Finset.card_pos.mpr
      ⟨{j},mem_erase.mpr ⟨by simp,singleIn⟩⟩
    rw [card_erase_of_mem emptyIn] at ye
    rw [card_erase_of_mem (mem_erase.mpr ⟨by simp,singleIn⟩),card_erase_of_mem emptyIn] at hcard
    change X.card≤Y.card
    omega
  · have z : X=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact hKT ((subsetCore C hC).trans (mem_filter.mp hC).2.1)
    simp [X,z]

theorem four_way {G : Finset (Finset α)} {U : Finset α} {q : ℕ}
    (empty : ∅∈G) (cover : ∀ C∈G, C⊆U)
    (closed : ∀ C∈G, ∀ D∈G, C∩D∈G) (cap : q≤4) :
    (∃ k∈U, ∀ T : Finset α, T⊆U → T.card=q → k∈T →
      (contains G T k).card ≤ (avoids G T k).card) ∨
    (∀ T : Finset α, T⊆U → T.card=q →
      0 ≤ ∑ C ∈ G.filter (·⊆T), ((T.card:ℤ) - 2*(C.card:ℤ))) := by
  classical
  by_cases absent : ∃ k∈U, ∀ C∈G, k∉C
  · obtain ⟨k,hk,no⟩ := absent
    exact Or.inl (coordinate_of_large_minimum empty closed
      ⟨k,hk,fun C hC hkC => (no C hC hkC).elim⟩)
  push Not at absent
  choose Core core_mem core_point core_min using fun a : U =>
    minimum_complement G closed (absent a.val a.prop)
  let M (k : α) := if hm : k∈U then Core ⟨k,hm⟩ else ∅
  have core : CoreData G U M := by
    intro k hk
    rw [show M k = Core ⟨k,hk⟩ from dif_pos hk]
    exact ⟨core_mem ⟨k,hk⟩,core_point ⟨k,hk⟩,core_min ⟨k,hk⟩⟩
  by_cases big : ∃ a∈U, 3≤(M a).card
  · obtain ⟨k,hk,large⟩ := big
    refine Or.inl (coordinate_of_large_minimum empty closed ⟨k,hk,?_⟩)
    intro C hC hkC
    have lo := card_le_card ((core k hk).2.2 C hC hkC)
    omega
  have sizes : ∀ a∈U, (M a).card≤2 := fun a ha => by
    have h : ¬3≤(M a).card := fun e => big ⟨a,ha,e⟩
    omega
  by_cases partner : ∃ k∈U, ∃ j∈U, k≠j ∧ M k={k,j} ∧ M j={j}
  · obtain ⟨k,hk,j,hj,ne,pair,single⟩ := partner
    exact Or.inl ⟨k,hk,fun T hTU eq _ => companion_count empty hk hj ne
      core sizes pair single T hTU (eq ▸ cap)⟩
  have symmetry : ∀ a∈U, ∀ b∈M a, M b=M a := by
    intro a ha b hb
    by_cases eq : a=b
    · rw [eq]
    have bU := cover _ (core a ha).1 hb
    have hsub : M b⊆M a := (core b bU).2.2 _ (core a ha).1 hb
    have both : ({a,b} : Finset α)⊆M a := by
      intro x hx
      rcases mem_insert.mp hx with e | hx
      · exact e.symm ▸ (core a ha).2.1
      · exact (mem_singleton.mp hx).symm ▸ hb
    have aPair : M a={a,b} := (eq_of_subset_of_card_le both (by simpa [eq] using sizes a ha)).symm
    have small : 2≤(M b).card := by
      by_contra! hs
      have bSingle : {b}=M b :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr (core b bU).2.1)
          (by simpa using Nat.le_of_lt_succ hs)
      exact partner ⟨a,ha,b,bU,eq,aPair,bSingle.symm⟩
    exact eq_of_subset_of_card_le hsub ((sizes a ha).trans small)
  exact Or.inr (fun T hTU eq => paired_size_average empty hTU (eq ▸ cap) core symmetry)

/-- Weighted Frankl holds in the top four nontrivial degrees of the actual support. -/
theorem high_degree_four {F : Finset (Finset α)} {m : ℕ}
    (closed : ∀ A∈F, ∀ B∈F, A∪B∈F) (someMember : ∃ A∈F, A.Nonempty)
    (high : (F.biUnion id).card ≤ m+4)
    (c : Finset α → ℝ) (nonneg : ∀ B, 0≤c B) :
    ∃ k∈F.biUnion id, 0 ≤ score F m c k := by
  classical
  let U := F.biUnion id
  let G := complements F U
  have cover : ∀ A∈F, A⊆U := fun A hA _ hk => mem_biUnion.mpr ⟨A,hA,hk⟩
  obtain ⟨A,hA,k,hk⟩ := someMember
  have hkU : k∈U := cover A hA hk
  have Upos : U.Nonempty := ⟨k,hkU⟩
  have Uin : U∈F := union_mem F closed ⟨A,hA⟩
  have empty : ∅∈G := mem_image.mpr ⟨U,Uin,by simp⟩
  have gcover : ∀ C∈G, C⊆U := by
    intro C hC
    obtain ⟨_,_,rfl⟩ := mem_image.mp hC
    exact sdiff_subset
  have small : U.card-m≤4 := by change U.card ≤ m+4 at high; omega
  rcases four_way empty gcover (complements_closed closed) small with per | avg
  · obtain ⟨r,hr,compare⟩ := per
    exact ⟨r,hr,local_counts_imp_witness cover rfl c nonneg hr compare⟩
  · apply average_imp_witness cover Upos c nonneg
    intro B hB
    have ⟨sub,card⟩ := mem_powersetCard.mp hB
    exact avg (U\B) sdiff_subset (by rw [card_sdiff_of_subset sub,card])

end WeightedFranklHigh


namespace OMA.R_mo_514705_R2_H2_R1

open Finset WeightedFranklHigh

/-- The single remaining boundary degree, five below the true support.
Every coordinate has a compulsory complement of at most three points. -/
def H1 : Prop := ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
  0 < m → m < n → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
  (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
    ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
  (∀ i, 0 ≤ x i) →
  let U := F.biUnion id
  U.card-m=5 →
  (∀ k ∈ U, ∃ A ∈ F, k ∉ A ∧ (U\A).card+1 < U.card-m) →
  ∃ k : Fin n, 0 ≤ score F m (fun B => ∏ i ∈ B, x i) k

/-- Degrees at least six below the true support, with small compulsory
complements at each coordinate. Product coefficients matter in this range. -/
def H2 : Prop := ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
  0 < m → m < n → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∃ A ∈ F, A.Nonempty) →
  (∀ G : Fin 5 → Finset (Fin n), (∀ i, G i ∈ F) →
    ∃ A ∈ F, ∀ I : Finset (Fin 5), A ≠ I.biUnion G) →
  (∀ i, 0 ≤ x i) →
  let U := F.biUnion id
  6 ≤ U.card-m →
  (∀ k ∈ U, ∃ A ∈ F, k ∉ A ∧ (U\A).card+1 < U.card-m) →
  ∃ k : Fin n, 0 ≤ score F m (fun B => ∏ i ∈ B, x i) k

theorem main : H1 → H2 → OMA.R_mo_514705_R2.H2 := by
  intro boundary lower n m F x pos low closed someMember generators weights
  let U := F.biUnion id
  let G := complements F U
  let c (B : Finset (Fin n)) := ∏ i ∈ B,x i
  have nonneg (B : Finset (Fin n)) : 0≤c B := Finset.prod_nonneg fun i _ => weights i
  have cover : ∀ A∈F, A⊆U := fun A hA _ hi => mem_biUnion.mpr ⟨A,hA,hi⟩
  have fPos : F.Nonempty := by obtain ⟨A,hA,_⟩ := someMember; exact ⟨A,hA⟩
  have empty : ∅∈G := mem_image.mpr ⟨U,union_mem F closed fPos,by simp⟩
  suffices result : ∃ k : Fin n, 0 ≤ score F m c k by
    obtain ⟨k,hk⟩ := result
    exact ⟨k,sub_nonneg.mp hk⟩
  by_cases high : U.card ≤ m+4
  · obtain ⟨k,_,hk⟩ := high_degree_four closed someMember high c nonneg
    exact ⟨k,hk⟩
  by_cases compulsory : ∃ k∈U, ∀ C∈G, k∈C → U.card-m ≤ C.card+1
  · obtain ⟨k,hk,count⟩ := coordinate_of_large_minimum empty (complements_closed closed) compulsory
    exact ⟨k,local_counts_imp_witness cover rfl c nonneg hk count⟩
  push Not at compulsory
  have small : ∀ k∈U, ∃ A∈F, k∉A ∧ (U\A).card+1 < U.card-m := by
    intro k hk
    obtain ⟨C,hC,hkC,hsmall⟩ := compulsory k hk
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hC
    exact ⟨A,hA,(mem_sdiff.mp hkC).2,hsmall⟩
  by_cases fifth : U.card-m=5
  · exact boundary n m F x pos low closed someMember generators weights fifth small
  · have below : 6≤U.card-m := by omega
    exact lower n m F x pos low closed someMember generators weights below small

end OMA.R_mo_514705_R2_H2_R1
