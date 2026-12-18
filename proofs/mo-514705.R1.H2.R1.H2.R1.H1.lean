import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1

open OMA.R_mo_514705_R1_H2_R1 (coordinate_of_extension_counts)

namespace OMA.Mo514705Codim4

/-- Every nonempty union-closed finite family of finsets has a greatest member. -/
private lemma exists_greatest {α : Type*} [DecidableEq α] (G : Finset (Finset α))
    (hne : G.Nonempty) (huc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) :
    ∃ V ∈ G, ∀ A ∈ G, A ⊆ V := by
  obtain ⟨V, hVG, hmax⟩ := G.exists_max_image Finset.card hne
  refine ⟨V, hVG, fun A hAG => ?_⟩
  have heq := Finset.eq_of_subset_of_card_le (Finset.subset_union_right (s₁ := A) (s₂ := V))
    (hmax (A ∪ V) (huc A hAG V hVG))
  exact heq.symm ▸ Finset.subset_union_left

/-- Union closure restricts to the subfamily omitting a fixed coordinate `k`. -/
private lemma filter_notMem_uc {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (k : α) :
    ∀ A ∈ F.filter (k ∉ ·), ∀ B ∈ F.filter (k ∉ ·), A ∪ B ∈ F.filter (k ∉ ·) := by
  intro A hA B hB
  obtain ⟨hAF, hkA⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBF, hkB⟩ := Finset.mem_filter.mp hB
  exact Finset.mem_filter.mpr ⟨huc A hAF B hBF, by simp [hkA, hkB]⟩

/-- Restricting a sum on `A.powersetCard m` to `U.powersetCard m`. -/
private lemma layer_restrict {α : Type*} [DecidableEq α] {A U : Finset α} (h : A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) :
    ∑ B ∈ A.powersetCard m, c B =
      ∑ B ∈ U.powersetCard m, if B ⊆ A then c B else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨hB, hm⟩ => ⟨⟨hB.trans h, hm⟩, hB⟩, fun ⟨⟨_, hm⟩, hB⟩ => ⟨hB, hm⟩⟩

/-- If every `m`-subset fiber has nonnegative total signed excess, then the sum of excesses
    over all coordinates `k ∈ U` is nonnegative for any nonnegative weights `c`. -/
private lemma total_excess_of_fibers {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hsub : ∀ A ∈ F, A ⊆ U) (m : ℕ)
    (hfiber : ∀ B ∈ U.powersetCard m,
      (0 : ℤ) ≤ ∑ A ∈ F.filter (B ⊆ ·), (((A \ B).card : ℤ) - (U \ A).card))
    (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    (∑ k ∈ U, ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k ∈ U, ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  let sgn (B A : Finset α) (k : α) : ℝ :=
    if B ⊆ A ∧ k ∉ B then (if k ∈ A then 1 else -1) else 0
  have count (B A : Finset α) (hBA : B ⊆ A) (hAU : A ⊆ U) :
      ∑ k ∈ U, sgn B A k = ((A \ B).card : ℝ) - (U \ A).card := by
    calc
      _ = ∑ k ∈ U, ((if k ∈ A \ B then (1 : ℝ) else 0) -
          (if k ∈ U \ A then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;>
          first | exact False.elim (ha (hBA hb)) | simp [sgn, hBA, ha, hb, hk]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        have hi : U ∩ (A \ B) = A \ B := Finset.inter_eq_right.mpr
          (Finset.sdiff_subset.trans hAU)
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.filter_mem_eq_inter, hi, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        simp
  have fiber_real (B : Finset α) (hB : B ∈ U.powersetCard m) :
      0 ≤ ∑ A ∈ F, ∑ k ∈ U, sgn B A k := by
    have h1 : ∑ A ∈ F, ∑ k ∈ U, sgn B A k =
        ∑ A ∈ F.filter (B ⊆ ·), (((A \ B).card : ℝ) - (U \ A).card) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A hA
      by_cases hBA : B ⊆ A
      · simp only [hBA, ↓reduceIte]
        exact count B A hBA (hsub A hA)
      · simp [sgn, hBA]
    rw [h1]
    have hcast : ((∑ A ∈ F.filter (B ⊆ ·), (((A \ B).card : ℤ) - (U \ A).card) : ℤ) : ℝ) =
        ∑ A ∈ F.filter (B ⊆ ·), (((A \ B).card : ℝ) - (U \ A).card) := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hfiber B hB
  have total : 0 ≤ ∑ k ∈ U, ∑ A ∈ F, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
    calc
      0 ≤ ∑ B ∈ U.powersetCard m, c B * ∑ A ∈ F, ∑ k ∈ U, sgn B A k :=
        Finset.sum_nonneg fun B hB => mul_nonneg (hc B) (fiber_real B hB)
      _ = ∑ A ∈ F, ∑ B ∈ U.powersetCard m, ∑ k ∈ U, c B * sgn B A k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ A ∈ F, ∑ k ∈ U, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  apply le_of_le_of_eq total
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hAU := hsub A hA
  by_cases hkA : k ∈ A
  · simp only [hkA, not_true_eq_false, if_false, if_true, sub_zero]
    rw [layer_restrict ((Finset.erase_subset k A).trans hAU) m c]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A ∧ k ∉ B <;> simp [sgn, hkA, Finset.subset_erase, h]
  · simp only [hkA, not_false_eq_true, if_true, if_false, zero_sub]
    rw [layer_restrict hAU m c, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A
    · have hkB : k ∉ B := fun hb => hkA (h hb)
      simp [sgn, h, hkB, hkA]
    · simp [sgn, h]

/-- Rank of coordinate `k`: `0` if every member of `F` contains `k`, otherwise `|V_k| + 1`
    where `V_k` is the greatest member omitting `k`. -/
private noncomputable def coordRank {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (k : α) : ℕ := by
  classical
  exact if h : (F.filter (k ∉ ·)).Nonempty then
    ((F.filter (k ∉ ·)).sup Finset.card) + 1
  else 0

private lemma coordRank_eq_of_greatest {α : Type*} [DecidableEq α]
    {F : Finset (Finset α)} {k : α} {V : Finset α}
    (hVG : V ∈ F.filter (k ∉ ·)) (hmax : ∀ A ∈ F.filter (k ∉ ·), A ⊆ V) :
    coordRank F k = V.card + 1 := by
  classical
  have hne : (F.filter (k ∉ ·)).Nonempty := ⟨V, hVG⟩
  simp only [coordRank, hne, ↓reduceDIte]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun A hA => Finset.card_le_card (hmax A hA)
  · exact Finset.le_sup (f := Finset.card) hVG

/-- Case 1: if the minimum coordinate rank over `U` is at most `m + 2` (meaning some `k ∈ U`
    has empty `k`-omitting subfamily or greatest omitting member of size `≤ m + 1`),
    then that minimizing coordinate `k` works uniformly on every `m`-subset. -/
private lemma uniform_of_min_rank_le {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hU : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (m : ℕ)
    {k : α} (hkU : k ∈ U) (hmin : ∀ i ∈ U, coordRank F k ≤ coordRank F i)
    (hle : coordRank F k ≤ m + 2) :
    ∀ B ∈ U.powersetCard m, k ∉ B →
      (F.filter (fun A => B ⊆ A ∧ k ∉ A)).card ≤
        (F.filter (fun A => B ⊆ A ∧ k ∈ A)).card := by
  classical
  intro B hB hkB
  obtain ⟨hBU, hBm⟩ := Finset.mem_powersetCard.mp hB
  let N := F.filter (fun A => B ⊆ A ∧ k ∉ A)
  let P := F.filter (fun A => B ⊆ A ∧ k ∈ A)
  change N.card ≤ P.card
  have hUP : U ∈ P := Finset.mem_filter.mpr ⟨hU, hBU, hkU⟩
  by_cases hg : (F.filter (k ∉ ·)).Nonempty
  · obtain ⟨Vk, hVkG, hVkmax⟩ := exists_greatest _ hg (filter_notMem_uc huc k)
    obtain ⟨hVkF, hkVk⟩ := Finset.mem_filter.mp hVkG
    have hrk : coordRank F k = Vk.card + 1 := coordRank_eq_of_greatest hVkG hVkmax
    have hVkcard : Vk.card ≤ m + 1 := by omega
    have hNsub : N ⊆ {B, Vk} := by
      intro A hA
      obtain ⟨hAF, hBA, hkA⟩ := Finset.mem_filter.mp hA
      have hAVk : A ⊆ Vk := hVkmax A (Finset.mem_filter.mpr ⟨hAF, hkA⟩)
      by_cases hBAeq : B = A
      · simp [hBAeq]
      · have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBAeq⟩)
        have hAVkeq := Finset.eq_of_subset_of_card_le hAVk (by omega)
        simp [hAVkeq]
    by_cases hN1 : N.card ≤ 1
    · exact hN1.trans (Finset.card_pos.mpr ⟨U, hUP⟩)
    · have hN2 : N = {B, Vk} := Finset.eq_of_subset_of_card_le hNsub (by
        have := Finset.card_le_two (a := B) (b := Vk); omega)
      have hBN : B ∈ N := hN2 ▸ Finset.mem_insert_self _ _
      have hVkN : Vk ∈ N := hN2 ▸ (by simp)
      have hBF : B ∈ F := (Finset.mem_filter.mp hBN).1
      have hBVk : B ⊆ Vk := (Finset.mem_filter.mp hVkN).2.1
      have hneBVk : B ≠ Vk := by
        rintro rfl
        simp [hN2] at hN1
      have hVkcard_eq : Vk.card = m + 1 := by
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBVk, hneBVk⟩)
        omega
      obtain ⟨j, hjVk, hjB⟩ := Finset.not_subset.mp fun h =>
        hneBVk (Finset.Subset.antisymm hBVk h)
      have hjU : j ∈ U := hsub Vk hVkF hjVk
      have hBGj : B ∈ F.filter (j ∉ ·) := Finset.mem_filter.mpr ⟨hBF, hjB⟩
      obtain ⟨Vj, hVjG, hVjmax⟩ := exists_greatest _ ⟨B, hBGj⟩ (filter_notMem_uc huc j)
      obtain ⟨hVjF, hjVj⟩ := Finset.mem_filter.mp hVjG
      have hrj : coordRank F j = Vj.card + 1 := coordRank_eq_of_greatest hVjG hVjmax
      have hVj_ge : m + 1 ≤ Vj.card := by
        have := hmin j hjU
        omega
      have hkVj : k ∈ Vj := by
        by_contra hkVj'
        have hVjVk : Vj ⊆ Vk := hVkmax Vj (Finset.mem_filter.mpr ⟨hVjF, hkVj'⟩)
        have hVjErase : Vj ⊆ Vk.erase j := Finset.subset_erase.mpr ⟨hVjVk, hjVj⟩
        have hcard := Finset.card_le_card hVjErase
        rw [Finset.card_erase_of_mem hjVk] at hcard
        omega
      have hBVj : B ⊆ Vj := hVjmax B hBGj
      have hVjU : Vj ≠ U := fun heq => hjVj (heq ▸ hjU)
      have hVjP : Vj ∈ P := Finset.mem_filter.mpr ⟨hVjF, hBVj, hkVj⟩
      have hP2 : 2 ≤ P.card := by
        have hsubP : ({Vj, U} : Finset (Finset α)) ⊆ P := by
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl <;> assumption
        have hpair : ({Vj, U} : Finset (Finset α)).card = 2 := Finset.card_pair hVjU
        exact hpair ▸ Finset.card_le_card hsubP
      exact (Finset.card_le_card hNsub).trans (Finset.card_le_two.trans hP2)
  · have hNempty : N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA =>
      hg ⟨A, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, (Finset.mem_filter.mp hA).2.2⟩⟩
    simp [hNempty]

/-- Union of `insert y B` over a nonempty subset `T` of `U \ B` belongs to a union-closed
    family whenever every `insert y B` (`y ∈ T`) belongs to `F`, and equals `B ∪ T`. -/
private lemma biUnion_insert_mem {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (B : Finset α) :
    ∀ T : Finset α, T.Nonempty → (∀ y ∈ T, insert y B ∈ F) → B ∪ T ∈ F := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro hne; simp at hne
  | @insert x s hxs ih =>
    intro _ hall
    by_cases hs : s.Nonempty
    · have hx : insert x B ∈ F := hall x (Finset.mem_insert_self _ _)
      have hsF : B ∪ s ∈ F := ih hs fun y hy => hall y (Finset.mem_insert_of_mem hy)
      have heq : (insert x B) ∪ (B ∪ s) = B ∪ insert x s := by
        ext z; simp [or_comm]
      rw [← heq]
      exact huc _ hx _ hsF
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      have hx : insert x B ∈ F := hall x (Finset.mem_insert_self _ _)
      have heq : B ∪ insert x ∅ = insert x B := by ext z; simp
      rw [heq]
      exact hx

/-- If every coordinate omits a member of size at least `m + 2` and some `m`-subset `B₀` has
    strictly negative fiber sum, then there are distinct `a, d ∈ U` with `U.erase d ∈ F` and
    greatest `a`-omitting member `V_a = (U.erase a).erase d`. -/
private lemma partner_of_neg_fiber {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hU : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (m : ℕ) (hUcard : U.card = m + 4)
    (hge : ∀ i ∈ U, m + 3 ≤ coordRank F i)
    {B₀ : Finset α} (hB₀ : B₀ ∈ U.powersetCard m)
    (hneg : ∑ A ∈ F.filter (B₀ ⊆ ·), (((A \ B₀).card : ℤ) - (U \ A).card) < 0) :
    ∃ a ∈ U, ∃ d ∈ U, a ≠ d ∧ U.erase d ∈ F ∧
      ∀ A ∈ F, a ∉ A → A ⊆ (U.erase a).erase d := by
  classical
  obtain ⟨hB₀U, hB₀m⟩ := Finset.mem_powersetCard.mp hB₀
  let Q := U \ B₀
  have hQcard : Q.card = 4 := by
    rw [Finset.card_sdiff_of_subset hB₀U]; omega
  let S1 := Q.filter (fun x => insert x B₀ ∈ F)
  let S3 := Q.filter (fun x => U.erase x ∈ F)
  let E := F.filter (B₀ ⊆ ·)
  -- Express the fiber sum in terms of `B₀ ∈ F`, `S1.card`, and `S3.card`.
  have hwt (A : Finset α) (hA : A ∈ E) :
      ((A \ B₀).card : ℤ) - (U \ A).card = 2 * (A.card : ℤ) - 2 * m - 4 := by
    obtain ⟨hAF, hBA⟩ := Finset.mem_filter.mp hA
    have hAU := hsub A hAF
    rw [Finset.card_sdiff_of_subset hBA, Finset.card_sdiff_of_subset hAU]
    have h1 := Finset.card_le_card hBA
    have h2 := Finset.card_le_card hAU
    omega
  have hcard_range (A : Finset α) (hA : A ∈ E) :
      A.card = m ∨ A.card = m + 1 ∨ A.card = m + 2 ∨ A.card = m + 3 ∨ A.card = m + 4 := by
    obtain ⟨hAF, hBA⟩ := Finset.mem_filter.mp hA
    have h1 := Finset.card_le_card hBA
    have h2 := Finset.card_le_card (hsub A hAF)
    omega
  let E0 := E.filter (·.card = m)
  let E1 := E.filter (·.card = m + 1)
  let E2 := E.filter (·.card = m + 2)
  let E3 := E.filter (·.card = m + 3)
  let E4 := E.filter (·.card = m + 4)
  have hsum_split :
      ∑ A ∈ E, (((A \ B₀).card : ℤ) - (U \ A).card) =
        (-4 : ℤ) * E0.card + (-2 : ℤ) * E1.card + 2 * E3.card + 4 * E4.card := by
    have hterm : ∀ A ∈ E, (((A \ B₀).card : ℤ) - (U \ A).card) =
        (if A.card = m then (-4 : ℤ) else 0) +
        (if A.card = m + 1 then (-2 : ℤ) else 0) +
        (if A.card = m + 3 then (2 : ℤ) else 0) +
        (if A.card = m + 4 then (4 : ℤ) else 0) := by
      intro A hA
      rw [hwt A hA]
      rcases hcard_range A hA with h | h | h | h | h <;> simp [h] <;> omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
    dsimp only [E0, E1, E3, E4]
    ring
  have hE4 : E4.card = 1 := by
    have hEq : E4 = {U} := by
      ext A
      simp only [E4, E, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hAF, _⟩, hc⟩
        exact Finset.eq_of_subset_of_card_le (hsub A hAF) (by omega)
      · rintro rfl
        exact ⟨⟨hU, hB₀U⟩, hUcard⟩
    rw [hEq, Finset.card_singleton]
  have hE0 : E0.card = if B₀ ∈ F then 1 else 0 := by
    by_cases hBF : B₀ ∈ F
    · have hEq : E0 = {B₀} := by
        ext A
        simp only [E0, E, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hBA⟩, hc⟩
          exact (Finset.eq_of_subset_of_card_le hBA (by omega)).symm
        · rintro rfl
          exact ⟨⟨hBF, Finset.Subset.rfl⟩, hB₀m⟩
      simp [hBF, hEq]
    · have hEq : E0 = ∅ := by
        ext A
        simp only [E0, E, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hAF, hBA⟩, hc⟩
        have := Finset.eq_of_subset_of_card_le hBA (by omega)
        exact hBF (this ▸ hAF)
      simp [hBF, hEq]
  have hE1 : E1.card = S1.card := by
    symm
    refine Finset.card_bij (fun x _ => insert x B₀) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxQ, hxF⟩ := Finset.mem_filter.mp hx
      have hxB : x ∉ B₀ := (Finset.mem_sdiff.mp hxQ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, Finset.subset_insert _ _⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hxB, hB₀m]
    · intro x hx y hy heq
      have hxB : x ∉ B₀ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
      have hxin : x ∈ insert y B₀ := heq ▸ Finset.mem_insert_self x B₀
      rcases Finset.mem_insert.mp hxin with rfl | hx'
      · rfl
      · exact False.elim (hxB hx')
    · intro A hA
      obtain ⟨hAE, hAc⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAF, hBA⟩ := Finset.mem_filter.mp hAE
      have hne : B₀ ≠ A := fun e => by rw [← e, hB₀m] at hAc; omega
      obtain ⟨x, hxA, hxB⟩ := Finset.not_subset.mp fun h =>
        hne (Finset.Subset.antisymm hBA h)
      have hxQ : x ∈ Q := Finset.mem_sdiff.mpr ⟨hsub A hAF hxA, hxB⟩
      have hAeq : insert x B₀ = A := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hxA hBA) (by rw [Finset.card_insert_of_notMem hxB, hB₀m]; omega)
      exact ⟨x, Finset.mem_filter.mpr ⟨hxQ, hAeq.symm ▸ hAF⟩, hAeq⟩
  have hE3 : E3.card = S3.card := by
    symm
    refine Finset.card_bij (fun x _ => U.erase x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxQ, hxF⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxU, hxB⟩ := Finset.mem_sdiff.mp hxQ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxF, Finset.subset_erase.mpr ⟨hB₀U, hxB⟩⟩, ?_⟩
      rw [Finset.card_erase_of_mem hxU, hUcard]
      omega
    · intro x hx y hy heq
      have hxU : x ∈ U := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
      have hxn : x ∉ U.erase y := heq ▸ Finset.notMem_erase x U
      by_contra hxy
      exact hxn (Finset.mem_erase.mpr ⟨hxy, hxU⟩)
    · intro A hA
      obtain ⟨hAE, hAc⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAF, hBA⟩ := Finset.mem_filter.mp hAE
      have hAU := hsub A hAF
      have hne : A ≠ U := fun e => by rw [e, hUcard] at hAc; omega
      obtain ⟨x, hxU, hxA⟩ := Finset.not_subset.mp fun h =>
        hne (Finset.Subset.antisymm hAU h)
      have hxB : x ∉ B₀ := fun h => hxA (hBA h)
      have hxQ : x ∈ Q := Finset.mem_sdiff.mpr ⟨hxU, hxB⟩
      have hAeq : U.erase x = A := (Finset.eq_of_subset_of_card_le
        (Finset.subset_erase.mpr ⟨hAU, hxA⟩) (by rw [Finset.card_erase_of_mem hxU, hUcard]; omega)).symm
      exact ⟨x, Finset.mem_filter.mpr ⟨hxQ, hAeq.symm ▸ hAF⟩, hAeq⟩
  have hS1_le : S1.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans hQcard.le
  have hS1_4 : S1.card = 4 → S3.card = 4 := by
    intro h4
    have hS1Q : S1 = Q := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hS3Q : S3 = Q := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      have hsubQ : Q ⊆ S3 := by
        intro x hxQ
        refine Finset.mem_filter.mpr ⟨hxQ, ?_⟩
        have hne : (Q.erase x).Nonempty := by
          rw [← Finset.card_pos, Finset.card_erase_of_mem hxQ, hQcard]; decide
        have hmem := biUnion_insert_mem huc B₀ (Q.erase x) hne fun y hy => by
          have hyS1 : y ∈ S1 := hS1Q.symm ▸ Finset.mem_of_mem_erase hy
          exact (Finset.mem_filter.mp hyS1).2
        have heq : B₀ ∪ Q.erase x = U.erase x := by
          ext z
          simp only [Q, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
          by_cases hzB : z ∈ B₀
          · have hzx : z ≠ x := fun e => (Finset.mem_sdiff.mp hxQ).2 (e ▸ hzB)
            simp [hzB, hzx, hB₀U hzB]
          · simp [hzB]
        exact heq ▸ hmem
      exact Finset.card_le_card hsubQ
    rw [hS3Q, hQcard]
  have hS1_3 : S1.card = 3 → 1 ≤ S3.card := by
    intro h3
    have hdiff : (Q \ S1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQcard, h3]
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
    have hxQS : x ∈ Q \ S1 := hx ▸ Finset.mem_singleton_self x
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxQS).1
    have hS1eq : S1 = Q.erase x := by
      ext y
      simp only [Finset.mem_erase]
      constructor
      · intro hy
        refine ⟨fun e => (Finset.mem_sdiff.mp hxQS).2 (e ▸ hy), (Finset.filter_subset _ _) hy⟩
      · rintro ⟨hyx, hyQ⟩
        by_contra hyS
        have hyin : y ∈ Q \ S1 := Finset.mem_sdiff.mpr ⟨hyQ, hyS⟩
        rw [hx, Finset.mem_singleton] at hyin
        exact hyx hyin
    have hne : S1.Nonempty := Finset.card_pos.mp (by omega)
    have hmem := biUnion_insert_mem huc B₀ S1 hne fun y hy => (Finset.mem_filter.mp hy).2
    have heq : B₀ ∪ S1 = U.erase x := by
      rw [hS1eq]
      ext z
      simp only [Q, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
      by_cases hzB : z ∈ B₀
      · have hzx : z ≠ x := fun e => (Finset.mem_sdiff.mp hxQ).2 (e ▸ hzB)
        simp [hzB, hzx, hB₀U hzB]
      · simp [hzB]
    have hxS3 : x ∈ S3 := Finset.mem_filter.mpr ⟨hxQ, heq ▸ hmem⟩
    exact Finset.card_pos.mpr ⟨x, hxS3⟩
  rw [hsum_split, hE0, hE1, hE3, hE4] at hneg
  have hB₀F : B₀ ∈ F := by
    by_contra hnot
    simp only [hnot, ↓reduceIte, Nat.cast_zero, mul_zero, zero_add] at hneg
    have hgt : S3.card + 3 ≤ S1.card := by omega
    have h34 : S1.card = 3 ∨ S1.card = 4 := by omega
    rcases h34 with h3 | h4
    · have := hS1_3 h3; omega
    · have := hS1_4 h4; omega
  simp only [hB₀F, ↓reduceIte, Nat.cast_one, mul_one] at hneg
  have hS3_lt : S3.card < S1.card := by omega
  have hnot_sub : ¬ S1 ⊆ S3 := fun h => by
    have := Finset.card_le_card h; omega
  obtain ⟨a, haS1, haS3⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨haQ, haB₀F⟩ := Finset.mem_filter.mp haS1
  obtain ⟨haU, haB₀⟩ := Finset.mem_sdiff.mp haQ
  have haCoatom : U.erase a ∉ F := fun h => haS3 (Finset.mem_filter.mpr ⟨haQ, h⟩)
  -- Examine the greatest `a`-omitting member `Va`.
  have hB₀Ga : B₀ ∈ F.filter (a ∉ ·) := Finset.mem_filter.mpr ⟨hB₀F, haB₀⟩
  obtain ⟨Va, hVaG, hVamax⟩ := exists_greatest _ ⟨B₀, hB₀Ga⟩ (filter_notMem_uc huc a)
  obtain ⟨hVaF, haVa⟩ := Finset.mem_filter.mp hVaG
  have hrVa : coordRank F a = Va.card + 1 := coordRank_eq_of_greatest hVaG hVamax
  have hVa_ge : m + 2 ≤ Va.card := by
    have := hge a haU; omega
  have hVa_sub : Va ⊆ U.erase a := Finset.subset_erase.mpr ⟨hsub Va hVaF, haVa⟩
  have hVa_ne : Va ≠ U.erase a := fun e => haCoatom (e ▸ hVaF)
  have hVa_card : Va.card = m + 2 := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hVa_sub, hVa_ne⟩)
    rw [Finset.card_erase_of_mem haU, hUcard] at hlt
    omega
  have hdiff1 : (U.erase a \ Va).card = 1 := by
    rw [Finset.card_sdiff_of_subset hVa_sub, Finset.card_erase_of_mem haU, hUcard, hVa_card]
    omega
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hdmem : d ∈ U.erase a \ Va := hd_eq ▸ Finset.mem_singleton_self d
  obtain ⟨hdEa, hdVa⟩ := Finset.mem_sdiff.mp hdmem
  obtain ⟨hda, hdU⟩ := Finset.mem_erase.mp hdEa
  have hVa_eq : Va = (U.erase a).erase d := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hVa_sub, hdVa⟩)
    rw [Finset.card_erase_of_mem hdEa, Finset.card_erase_of_mem haU, hUcard, hVa_card]
    omega
  have hB₀Va : B₀ ⊆ Va := hVamax B₀ hB₀Ga
  have hdB₀ : d ∉ B₀ := fun h => hdVa (hB₀Va h)
  have hUd_eq : Va ∪ insert a B₀ = U.erase d := by
    rw [hVa_eq]
    ext z
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hza : z = a
    · subst hza; simp [hda.symm, haU]
    · by_cases hzd : z = d
      · subst hzd; simp [hdB₀, hda]
      · constructor
        · rintro (⟨_, _, hzU⟩ | (rfl | hzB))
          · exact ⟨hzd, hzU⟩
          · exact False.elim (hza rfl)
          · exact ⟨hzd, hB₀U hzB⟩
        · rintro ⟨_, hzU⟩
          exact Or.inl ⟨hzd, hza, hzU⟩
  have hUdF : U.erase d ∈ F := hUd_eq ▸ huc Va hVaF (insert a B₀) haB₀F
  refine ⟨a, haU, d, hdU, hda.symm, hUdF, fun A hAF haA => ?_⟩
  rw [← hVa_eq]
  exact hVamax A (Finset.mem_filter.mpr ⟨hAF, haA⟩)

/-- Case 2b: once `a ≠ d` satisfy `U.erase d ∈ F` and every `a`-omitting member lies in
    `(U.erase a).erase d`, coordinate `a` works uniformly on every `m`-subset. -/
private lemma uniform_of_partner {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hU : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (m : ℕ) (hUcard : U.card = m + 4)
    (hge : ∀ i ∈ U, m + 3 ≤ coordRank F i)
    {a d : α} (haU : a ∈ U) (hdU : d ∈ U) (had : a ≠ d) (hUdF : U.erase d ∈ F)
    (hVa : ∀ A ∈ F, a ∉ A → A ⊆ (U.erase a).erase d) :
    ∀ B ∈ U.powersetCard m, a ∉ B →
      (F.filter (fun A => B ⊆ A ∧ a ∉ A)).card ≤
        (F.filter (fun A => B ⊆ A ∧ a ∈ A)).card := by
  classical
  let Va := (U.erase a).erase d
  have hdEa : d ∈ U.erase a := Finset.mem_erase.mpr ⟨had.symm, hdU⟩
  have hVa_card : Va.card = m + 2 := by
    dsimp [Va]
    rw [Finset.card_erase_of_mem hdEa, Finset.card_erase_of_mem haU, hUcard]
    omega
  intro B hB haB
  obtain ⟨hBU, hBm⟩ := Finset.mem_powersetCard.mp hB
  let N := F.filter (fun A => B ⊆ A ∧ a ∉ A)
  let P := F.filter (fun A => B ⊆ A ∧ a ∈ A)
  change N.card ≤ P.card
  by_cases hBVa : B ⊆ Va
  · have hUP : U ∈ P := Finset.mem_filter.mpr ⟨hU, hBU, haU⟩
    have hBUd : B ⊆ U.erase d := by
      intro x hx
      have hxVa := hBVa hx
      simp only [Va, Finset.mem_erase] at hxVa
      exact Finset.mem_erase.mpr ⟨hxVa.1, hxVa.2.2⟩
    have hUdP : U.erase d ∈ P :=
      Finset.mem_filter.mpr ⟨hUdF, hBUd, Finset.mem_erase.mpr ⟨had, haU⟩⟩
    have hUd_ne_U : U.erase d ≠ U := fun e => Finset.notMem_erase d U (e.symm ▸ hdU)
    have hdiff2 : (Va \ B).card = 2 := by
      rw [Finset.card_sdiff_of_subset hBVa, hVa_card, hBm]
      omega
    obtain ⟨u, v, huv, hVaB⟩ := Finset.card_eq_two.mp hdiff2
    have hu_mem : u ∈ Va \ B := hVaB ▸ Finset.mem_insert_self u {v}
    have hv_mem : v ∈ Va \ B := hVaB ▸ (by simp)
    obtain ⟨huVa, huB⟩ := Finset.mem_sdiff.mp hu_mem
    obtain ⟨hvVa, hvB⟩ := Finset.mem_sdiff.mp hv_mem
    have huU : u ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp huVa).2).2
    have hvU : v ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hvVa).2).2
    have hud : u ≠ d := (Finset.mem_erase.mp huVa).1
    have hvd : v ≠ d := (Finset.mem_erase.mp hvVa).1
    have hNsub : N ⊆ {B, insert u B, insert v B, Va} := by
      intro A hA
      obtain ⟨hAF, hBA, haA⟩ := Finset.mem_filter.mp hA
      have hAVa : A ⊆ Va := hVa A hAF haA
      have hsub_uv : A \ B ⊆ {u, v} := hVaB ▸ Finset.sdiff_subset_sdiff hAVa Finset.Subset.rfl
      by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
      · have hEq : A = Va := by
          apply Finset.Subset.antisymm hAVa
          intro x hxVa
          by_cases hxB : x ∈ B
          · exact hBA hxB
          · have hxin : x ∈ ({u, v} : Finset α) := hVaB ▸ Finset.mem_sdiff.mpr ⟨hxVa, hxB⟩
            rcases Finset.mem_insert.mp hxin with rfl | hx'
            · exact huA
            · rw [Finset.mem_singleton.mp hx']; exact hvA
        simp [hEq]
      · have hEq : A = insert u B := by
          apply Finset.Subset.antisymm
          · intro x hxA
            by_cases hxB : x ∈ B
            · exact Finset.mem_insert_of_mem hxB
            · have hxin : x ∈ ({u, v} : Finset α) := hsub_uv (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
              rcases Finset.mem_insert.mp hxin with rfl | hx'
              · exact Finset.mem_insert_self _ _
              · exact False.elim (hvA (Finset.mem_singleton.mp hx' ▸ hxA))
          · exact Finset.insert_subset huA hBA
        simp [hEq]
      · have hEq : A = insert v B := by
          apply Finset.Subset.antisymm
          · intro x hxA
            by_cases hxB : x ∈ B
            · exact Finset.mem_insert_of_mem hxB
            · have hxin : x ∈ ({u, v} : Finset α) := hsub_uv (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
              rcases Finset.mem_insert.mp hxin with rfl | hx'
              · exact False.elim (huA (hxA))
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_insert_self _ _
          · exact Finset.insert_subset hvA hBA
        simp [hEq]
      · have hEq : A = B := by
          apply Finset.Subset.antisymm _ hBA
          intro x hxA
          by_contra hxB
          have hxin : x ∈ ({u, v} : Finset α) := hsub_uv (Finset.mem_sdiff.mpr ⟨hxA, hxB⟩)
          rcases Finset.mem_insert.mp hxin with rfl | hx'
          · exact huA hxA
          · exact hvA (Finset.mem_singleton.mp hx' ▸ hxA)
        simp [hEq]
    -- Helper: any member of `F` containing `B` and omitting `x ∈ {u, v}` produces a witness `Vx ∈ P`
    -- omitting `x` (hence distinct from both `U` and `U.erase d`).
    have mkWitness : ∀ (x : α), x ∈ Va → x ∉ B →
        (∃ A₀ ∈ F, B ⊆ A₀ ∧ x ∉ A₀) →
        ∃ Vx ∈ P, x ∉ Vx ∧ Vx ≠ U ∧ Vx ≠ U.erase d ∧ ∀ A₀ ∈ F, x ∉ A₀ → A₀ ⊆ Vx := by
      intro x hxVa hxB ⟨A₀, hA₀F, hBA₀, hxA₀⟩
      have hxU : x ∈ U := (Finset.mem_erase.mp (Finset.mem_erase.mp hxVa).2).2
      have hxd : x ≠ d := (Finset.mem_erase.mp hxVa).1
      have hA₀G : A₀ ∈ F.filter (x ∉ ·) := Finset.mem_filter.mpr ⟨hA₀F, hxA₀⟩
      obtain ⟨Vx, hVxG, hVxmax⟩ := exists_greatest _ ⟨A₀, hA₀G⟩ (filter_notMem_uc huc x)
      obtain ⟨hVxF, hxVx⟩ := Finset.mem_filter.mp hVxG
      have hrVx : coordRank F x = Vx.card + 1 := coordRank_eq_of_greatest hVxG hVxmax
      have hVx_ge : m + 2 ≤ Vx.card := by
        have := hge x hxU; omega
      have haVx : a ∈ Vx := by
        by_contra haVx'
        have hVxVa : Vx ⊆ Va := hVa Vx hVxF haVx'
        have hVxEr : Vx ⊆ Va.erase x := Finset.subset_erase.mpr ⟨hVxVa, hxVx⟩
        have hcard := Finset.card_le_card hVxEr
        rw [Finset.card_erase_of_mem hxVa, hVa_card] at hcard
        omega
      have hBVx : B ⊆ Vx := hBA₀.trans (hVxmax A₀ hA₀G)
      refine ⟨Vx, Finset.mem_filter.mpr ⟨hVxF, hBVx, haVx⟩, hxVx,
        fun e => hxVx (e ▸ hxU),
        fun e => hxVx (e ▸ Finset.mem_erase.mpr ⟨hxd, hxU⟩),
        fun A₁ hA₁F hxA₁ => hVxmax A₁ (Finset.mem_filter.mpr ⟨hA₁F, hxA₁⟩)⟩
    have hP2 : 2 ≤ P.card := by
      have hsub2 : ({U, U.erase d} : Finset (Finset α)) ⊆ P := by
        intro X hX
        simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> assumption
      have hcard2 : ({U, U.erase d} : Finset (Finset α)).card = 2 := Finset.card_pair hUd_ne_U.symm
      exact hcard2 ▸ Finset.card_le_card hsub2
    have hN_le4 : N.card ≤ 4 := (Finset.card_le_card hNsub).trans (by
      have := Finset.card_le_card (Finset.Subset.rfl : ({B, insert u B, insert v B, Va} : Finset _ ) ⊆ _)
      calc
        ({B, insert u B, insert v B, Va} : Finset (Finset α)).card
            ≤ ({insert u B, insert v B, Va} : Finset (Finset α)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({insert v B, Va} : Finset (Finset α)).card + 1 + 1 := by
              have := Finset.card_insert_le (insert u B) {insert v B, Va}; omega
        _ ≤ ({Va} : Finset (Finset α)).card + 1 + 1 + 1 := by
              have := Finset.card_insert_le (insert v B) {Va}; omega
        _ = 4 := by simp)
    by_cases hN2 : N.card ≤ 2
    · exact hN2.trans hP2
    · by_cases hN3 : N.card ≤ 3
      · -- At least one of `B`, `insert u B`, `insert v B` is in `N`.
        have hex : B ∈ N ∨ insert u B ∈ N ∨ insert v B ∈ N := by
          by_contra hnone
          push Not at hnone
          have hsub1 : N ⊆ {Va} := by
            intro A hA
            have := hNsub hA
            simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl | rfl
            · exact False.elim (hnone.1 hA)
            · exact False.elim (hnone.2.1 hA)
            · exact False.elim (hnone.2.2 hA)
            · rfl
          have := Finset.card_le_card hsub1
          simp at this
          omega
        have h3 : ∃ W ∈ P, W ≠ U ∧ W ≠ U.erase d := by
          rcases hex with hBN | huN | hvN
          · obtain ⟨W, hWP, _, hWU, hWUd, _⟩ := mkWitness u huVa huB
              ⟨B, (Finset.mem_filter.mp hBN).1, Finset.Subset.rfl, huB⟩
            exact ⟨W, hWP, hWU, hWUd⟩
          · obtain ⟨W, hWP, _, hWU, hWUd, _⟩ := mkWitness v hvVa hvB
              ⟨insert u B, (Finset.mem_filter.mp huN).1, Finset.subset_insert _ _,
                by simp [huv.symm, hvB]⟩
            exact ⟨W, hWP, hWU, hWUd⟩
          · obtain ⟨W, hWP, _, hWU, hWUd, _⟩ := mkWitness u huVa huB
              ⟨insert v B, (Finset.mem_filter.mp hvN).1, Finset.subset_insert _ _,
                by simp [huv, huB]⟩
            exact ⟨W, hWP, hWU, hWUd⟩
        obtain ⟨W, hWP, hWU, hWUd⟩ := h3
        have hsub3 : ({W, U, U.erase d} : Finset (Finset α)) ⊆ P := by
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl <;> assumption
        have hcard3 : ({W, U, U.erase d} : Finset (Finset α)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hWU, hWUd]),
            Finset.card_pair hUd_ne_U.symm]
        exact hN3.trans (hcard3 ▸ Finset.card_le_card hsub3)
      · -- `N.card = 4`: both `insert u B` and `insert v B` belong to `N` (hence `F`).
        have hN4 : N.card = 4 := by omega
        have hNeq : N = {B, insert u B, insert v B, Va} := by
          apply Finset.eq_of_subset_of_card_le hNsub
          calc
            ({B, insert u B, insert v B, Va} : Finset (Finset α)).card
                ≤ ({insert u B, insert v B, Va} : Finset (Finset α)).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({insert v B, Va} : Finset (Finset α)).card + 1 + 1 := by
                  have := Finset.card_insert_le (insert u B) {insert v B, Va}; omega
            _ ≤ ({Va} : Finset (Finset α)).card + 1 + 1 + 1 := by
                  have := Finset.card_insert_le (insert v B) {Va}; omega
            _ = N.card := by simp [hN4]
        have huBF : insert u B ∈ F :=
          (Finset.mem_filter.mp (hNeq ▸ (by simp : insert u B ∈ ({B, insert u B, insert v B, Va} : Finset _)))).1
        have hvBF : insert v B ∈ F :=
          (Finset.mem_filter.mp (hNeq ▸ (by simp : insert v B ∈ ({B, insert u B, insert v B, Va} : Finset _)))).1
        obtain ⟨Vv, hVvP, _, hVvU, hVvUd, hVvmax⟩ := mkWitness v hvVa hvB
          ⟨insert u B, huBF, Finset.subset_insert _ _, by simp [huv.symm, hvB]⟩
        obtain ⟨Vu, hVuP, huVu, hVuU, hVuUd, _⟩ := mkWitness u huVa huB
          ⟨insert v B, hvBF, Finset.subset_insert _ _, by simp [huv, huB]⟩
        have huVv : u ∈ Vv :=
          hVvmax (insert u B) huBF (by simp [huv.symm, hvB]) (Finset.mem_insert_self u B)
        have hVuVv : Vu ≠ Vv := fun e => huVu (e ▸ huVv)
        have hsub4 : ({Vu, Vv, U, U.erase d} : Finset (Finset α)) ⊆ P := by
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({Vu, Vv, U, U.erase d} : Finset (Finset α)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hVuVv, hVuU, hVuUd]),
            Finset.card_insert_of_notMem (by simp [hVvU, hVvUd]),
            Finset.card_pair hUd_ne_U.symm]
        exact hN4.le.trans (hcard4 ▸ Finset.card_le_card hsub4)
  · have hNempty : N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA => by
      obtain ⟨hAF, hBA, haA⟩ := Finset.mem_filter.mp hA
      exact hBVa (hBA.trans (hVa A hAF haA))
    simp [hNempty]

end OMA.Mo514705Codim4

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n m F x hm ⟨U, hUF, hUcard, hsub⟩ huc hx
  let c (B : Finset (Fin n)) : ℝ := ∏ i ∈ B, x i
  have hc (B : Finset (Fin n)) : 0 ≤ c B := Finset.prod_nonneg fun i _ => hx i
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨k₀, hk₀U, hk₀min⟩ := U.exists_min_image (OMA.Mo514705Codim4.coordRank F) hUne
  by_cases hlow : OMA.Mo514705Codim4.coordRank F k₀ ≤ m + 2
  · refine ⟨k₀, coordinate_of_extension_counts F hsub m k₀ ?_ c hc⟩
    exact OMA.Mo514705Codim4.uniform_of_min_rank_le F hUF hsub huc m hk₀U hk₀min hlow
  · have hge : ∀ i ∈ U, m + 3 ≤ OMA.Mo514705Codim4.coordRank F i := fun i hi => by
      have := hk₀min i hi; omega
    by_cases hfib : ∀ B ∈ U.powersetCard m,
        (0 : ℤ) ≤ ∑ A ∈ F.filter (B ⊆ ·), (((A \ B).card : ℤ) - (U \ A).card)
    · have htot := OMA.Mo514705Codim4.total_excess_of_fibers F hsub m hfib c hc
      obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le hUne htot
      exact ⟨k, hk⟩
    · push Not at hfib
      obtain ⟨B₀, hB₀, hneg⟩ := hfib
      obtain ⟨a, haU, d, hdU, had, hUdF, hVa⟩ :=
        OMA.Mo514705Codim4.partner_of_neg_fiber F hUF hsub huc m hUcard hge hB₀ hneg
      refine ⟨a, coordinate_of_extension_counts F hsub m a ?_ c hc⟩
      exact OMA.Mo514705Codim4.uniform_of_partner F hUF hsub huc m hUcard hge haU hdU had hUdF hVa
