import OMAStatements.S_wp_rota_s_basis_conjecture

-- Credit: @yuka30240
/-!
# Rota's basis conjecture via a weighted exchange argument

Use a vacancy in the sense of Stefan G. Creadore, Transversal bases in
matroids with small proper flats (2026), doi:10.5281/zenodo.25288935.
Here a sequence of weighted assignments gives a different repair criterion.
It allows up to 2n - O(sqrt(n log n)) inputs in every proper flat.

H1 is a local exchange construction. Add requested positions one by one.
At the first failure use the initial placement with that one position
omitted. Record z in E t x i if a vacancy with the original token in row i
of column x can send it to untouched z after at most t+1 swaps. Take the
union of arcs over witnesses, with no multiplicity. At z, K j consists
of alternate circuit rows after a row-j arrival. A row k in K j can pay
for the arrivals from rows i other than k with j outside K i. All such
arrivals lie in the closure after deleting j from the original z. The same
closure blocks the unusable tokens of row k. Count previously visited
columns as losses. Two initial circuit rows give the starting bound.

The weighted Hall lemma and the iteration below rule out these arrays
under the falling factorial test. H2 retains only instances with a large
proper flat for every admissible test.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R2

/-- Extract local exchange data from an obstruction with small flats. -/
def H1 : Prop :=
  ∀ (M : Matroid ℕ) (n d L : ℕ), 2 ≤ n → d + L + 2 ≤ n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (∀ F, M.IsFlat F → F ≠ M.E → (F ∩ ⋃ i, B i).ncard ≤ n - 1 + d) →
    (¬ ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)) →
    ∃ E : ℕ → Fin n → Fin n → Finset (Fin n),
      (n - (d+1)/2)*(n-d-1) ≤ ∑ x, ∑ i, (E 0 x i).card ∧
      ∀ t ≤ L, ∀ z : Fin n, ∃ K : Fin n → Finset (Fin n),
        (∀ j, j ∉ K j) ∧
        (∀ j x, z ∈ E t x j → (K j).Nonempty) ∧
        ∀ j, ∀ k ∈ K j, ∀ S : Finset (Fin n), k ∉ S → (∀ i ∈ S, j ∉ K i) →
          let m := ∑ i ∈ S, (Finset.univ.filter fun x => z ∈ E t x i).card
          m ≤ d ∧ n + m ≤ (E (t+1) z k).card + d + t + 3

/-- The remaining case has a proper flat exceeding each tested bound. -/
def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (∀ d L : ℕ, d + L + 2 ≤ n →
      n^2 * d^(L+1) < (n - (d+1)/2)*(n-d-1)*(n-3).descFactorial L →
      ∃ F, M.IsFlat F ∧ F ≠ M.E ∧ n - 1 + d < (F ∩ ⋃ i, B i).ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)

open Finset

variable {α : Type*} [DecidableEq α]

/-- Match every member of A into a specified pool T. -/
lemma pool_matching (A T : Finset α) (K : α → Finset α)
    (h : ∀ C ⊆ A, C.card ≤ ((C.biUnion K) ∩ T).card) :
    ∃ f : A → α, Function.Injective f ∧ ∀ j : A, f j ∈ K j.val ∩ T := by
  apply (all_card_le_biUnion_card_iff_exists_injective (fun j : A => K j ∩ T)).mp
  intro U
  have hU : U.image Subtype.val ⊆ A := by
    exact image_subset_iff.mpr fun j _ => j.property
  have hle := h _ hU
  rw [card_image_of_injective _ Subtype.val_injective, image_biUnion] at hle
  refine hle.trans (card_le_card ?_)
  intro k hk
  obtain ⟨hk, ht⟩ := mem_inter.mp hk
  obtain ⟨j, hj, hk⟩ := mem_biUnion.mp hk
  exact mem_biUnion.mpr ⟨j, hj, mem_inter.mpr ⟨hk, ht⟩⟩

/-- Outside a largest deficient block (possibly empty), the unused targets
satisfy Hall's condition. -/
lemma deficient_block (J : Finset α) (K : α → Finset α) :
    ∃ B ⊆ J, (B = ∅ ∨ (B.biUnion K).card < B.card) ∧
      ∀ C ⊆ J \ B, C.card ≤ ((C.biUnion K) ∩ (J.biUnion K \ B.biUnion K)).card := by
  let F := J.powerset.filter (fun B => B = ∅ ∨ (B.biUnion K).card < B.card)
  obtain ⟨B, hb, hmax⟩ := exists_max_image F Finset.card ⟨∅, by simp [F]⟩
  obtain ⟨hb, hd⟩ := mem_filter.mp hb
  have hb := mem_powerset.mp hb
  refine ⟨B, hb, hd, ?_⟩
  intro C hc
  by_cases hz : C = ∅
  · simp [hz]
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
  have hc' : C ⊆ J := hc.trans sdiff_subset
  have hdj : Disjoint B C := disjoint_left.mpr fun _ hmem h =>
    (mem_sdiff.mp (hc h)).2 hmem
  have hbc : (B ∪ C).card = B.card + C.card := card_union_of_disjoint hdj
  have hlarge : (B ∪ C).card ≤ ((B ∪ C).biUnion K).card := by
    by_contra! hlt
    have hbad := hmax (B ∪ C) (mem_filter.mpr
      ⟨mem_powerset.mpr (union_subset hb hc'), Or.inr hlt⟩)
    omega
  have hsmall : (B.biUnion K).card ≤ B.card := by
    rcases hd with rfl | hd
    · simp
    · exact hd.le
  have hsub : (B ∪ C).biUnion K ⊆
      B.biUnion K ∪ ((C.biUnion K) ∩ (J.biUnion K \ B.biUnion K)) := by
    rw [union_biUnion]
    intro k hk
    by_cases hkB : k ∈ B.biUnion K
    · exact mem_union_left _ hkB
    have hkC := (mem_union.mp hk).resolve_left hkB
    obtain ⟨i, hi, hk'⟩ := mem_biUnion.mp hkC
    exact mem_union_right _ (mem_inter.mpr ⟨hkC,
      mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i, hc' hi, hk'⟩, hkB⟩⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- A weighted assignment bound for a loopless directed graph. A source j
can use k in its neighbourhood to pay for all rows whose neighbourhood
avoids j, except k itself. -/
lemma weighted_assignment (J : Finset α) (K : α → Finset α)
    (w P : α → ℕ) (hn : ∀ j ∈ J, (K j).Nonempty) (hloop : ∀ j ∈ J, j ∉ K j)
    (hpay : ∀ j ∈ J, ∀ k ∈ K j, ∀ S ⊆ J, k ∉ S → (∀ i ∈ S, j ∉ K i) →
       ∑ i ∈ S, w i ≤ P k) :
    ∑ i ∈ J, w i ≤ ∑ k ∈ J.biUnion K, P k := by
  have single (j : α) (hj : j ∈ J) (k : α) (hk : k ∈ K j) : w j ≤ P k := by
    have hne : k ≠ j := fun h => hloop j hj (h ▸ hk)
    simpa using hpay j hj k hk {j} (singleton_subset_iff.mpr hj) (by simpa)
      (by simpa using hloop j hj)
  obtain ⟨B, hB, hd, hhall⟩ := deficient_block J K
  have hN : B.biUnion K ⊆ J.biUnion K := biUnion_subset.mpr
    fun _ hx => subset_biUnion_of_mem K (hB hx)
  rw [← sum_sdiff hB, ← sum_sdiff hN]
  apply Nat.add_le_add
  · obtain ⟨f, hf, hm⟩ := pool_matching (J \ B) _ K hhall
    have him : (J \ B).attach.image f ⊆ J.biUnion K \ B.biUnion K :=
      image_subset_iff.mpr fun i _ => (mem_inter.mp (hm i)).2
    apply le_trans _ (sum_le_sum_of_subset (f := P) him)
    rw [sum_image hf.injOn, ← sum_attach]
    exact sum_le_sum fun i _ => single i.val (mem_sdiff.mp i.property).1 _ (mem_inter.mp (hm i)).1
  · rcases hd with rfl | hd
    · simp
    obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card hd
    obtain ⟨k, hk⟩ := hn j (hB hj)
    have hkn : k ∈ B.biUnion K := mem_biUnion.mpr ⟨_, hj, hk⟩
    have havoid (i : α) (hi : i ∈ B) : j ∉ K i :=
      fun h => hj' (mem_biUnion.mpr ⟨_, hi, h⟩)
    by_cases hkb : k ∈ B
    · rw [← sum_erase_add B w hkb, ← sum_erase_add _ P hkn, Nat.add_comm _ (P k)]
      apply Nat.add_le_add
      · exact hpay j (hB hj) k hk _ ((erase_subset _ _).trans hB) (notMem_erase _ _)
          fun _ hi => havoid _ (mem_of_mem_erase hi)
      · obtain ⟨a, ha⟩ := hn k (hB hkb)
        have hak : a ≠ k := fun e => hloop k (hB hkb) (e ▸ ha)
        have ham : a ∈ (B.biUnion K).erase k :=
          mem_erase.mpr ⟨hak, mem_biUnion.mpr ⟨_, hkb, ha⟩⟩
        exact (single k (hB hkb) a ha).trans
          (single_le_sum (f := P) (fun _ _ => Nat.zero_le _) ham)
    · exact (hpay j (hB hj) k hk B hB hkb havoid).trans
        (single_le_sum (f := P) (fun _ _ => Nat.zero_le _) hkn)


/-- Growth of the total number of distinct arcs. Each source has weight
equal to the number of incoming cells in its row. -/
lemma growth {n d L : ℕ} (hsize : d+L+2 ≤ n)
    (hc :
    ∃ E : ℕ → Fin n → Fin n → Finset (Fin n),
      (n - (d+1)/2)*(n-d-1) ≤ ∑ x, ∑ i, (E 0 x i).card ∧
      ∀ t ≤ L, ∀ z : Fin n, ∃ K : Fin n → Finset (Fin n),
        (∀ j, j ∉ K j) ∧
        (∀ j x, z ∈ E t x j → (K j).Nonempty) ∧
        ∀ j, ∀ k ∈ K j, ∀ S : Finset (Fin n), k ∉ S → (∀ i ∈ S, j ∉ K i) →
          let m := ∑ i ∈ S, (Finset.univ.filter fun x => z ∈ E t x i).card
          m ≤ d ∧ n + m ≤ (E (t+1) z k).card + d + t + 3
    ) :
    (n - (d+1)/2)*(n-d-1)*(n-3).descFactorial L ≤ n^2 * d^(L+1) := by
  obtain ⟨E, seed, charts⟩ := hc
  let I (t : ℕ) (z i : Fin n) := (univ.filter fun x => z ∈ E t x i).card
  let a (t : ℕ) := ∑ x, ∑ i, (E t x i).card
  have flip (t : ℕ) : (∑ z, ∑ i, I t z i) = a t := by
    simp only [I, a, card_filter]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    simp
  have step (t : ℕ) (ht : t < L) (z : Fin n) :
      (n-3-t) * (∑ i, I t z i) ≤ d * (∑ k, (E (t+1) z k).card) := by
    obtain ⟨K, hloop, hedge, hpay⟩ := charts t ht.le z
    let J := univ.filter fun j => I t z j ≠ 0
    let P := fun k => d * (E (t+1) z k).card
    have hn (j : Fin n) (hj : j ∈ J) : (K j).Nonempty := by
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp hj).2)
      exact hedge j x (mem_filter.mp hx).2
    have hsum : (∑ i ∈ J, I t z i) = ∑ i, I t z i := sum_filter_of_ne fun _ _ h => h
    rw [← hsum, mul_sum, mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (f := P) (subset_univ (J.biUnion K)))
    apply weighted_assignment J K _ P hn (fun j _ => hloop j)
    intro j _ k hk S _ hout havoid
    rw [← mul_sum]
    let m := ∑ i ∈ S, I t z i
    have hh : m ≤ d ∧ n + m ≤ (E (t+1) z k).card + d + t + 3 :=
      hpay j k hk S hout havoid
    change (n-3-t) * m ≤ d * (E (t+1) z k).card
    have hd : d ≤ n-3-t := by omega
    calc
      _ = d*m + (n-3-t-d)*m := by rw [← add_mul, Nat.add_sub_of_le hd]
      _ ≤ d*m + (n-3-t-d)*d := Nat.add_le_add_left (Nat.mul_le_mul_left _ hh.1) _
      _ = d*(m + (n-3-t-d)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d (by omega)
  have grow (t : ℕ) (ht : t < L) : (n-3-t)*a t ≤ d*a (t+1) := by
    have hs := sum_le_sum (s := univ) fun z _ => step t ht z
    rw [← mul_sum, flip t, ← mul_sum] at hs
    exact hs
  have endcap (z i : Fin n) : I L z i ≤ d := by
    by_cases hi : I L z i = 0
    · exact hi.le.trans (Nat.zero_le _)
    obtain ⟨K, hloop, hedge, hpay⟩ := charts L le_rfl z
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hi)
    obtain ⟨k,hk⟩ := hedge i x (mem_filter.mp hx).2
    have hki : k ≠ i := fun h => hloop i (h ▸ hk)
    have pay := (hpay i k hk {i} (by simpa using hki) (by simpa using hloop i)).1
    rw [sum_singleton] at pay
    exact pay
  have bound : a L ≤ n^2*d := by
    rw [← flip]
    calc
      _ ≤ ∑ _z : Fin n, ∑ _i : Fin n, d :=
        sum_le_sum fun z _ => sum_le_sum fun i _ => endcap z i
      _ = _ := by simp [sq, Nat.mul_assoc]
  have iterate (t : ℕ) (ht : t ≤ L) :
      (n - (d+1)/2)*(n-d-1)*(n-3).descFactorial t ≤ a t * d^t := by
    induction t with
    | zero => simpa [a] using seed
    | succ t ih =>
      have hs := grow t ht
      have h := Nat.mul_le_mul_left (n-3-t) (ih (Nat.le_of_succ_le ht))
      rw [Nat.descFactorial_succ, pow_succ]
      calc
        _ = (n-3-t)*((n - (d+1)/2)*(n-d-1)*(n-3).descFactorial t) := by ring
        _ ≤ _ := h
        _ = (n-3-t)*a t * d^t := by ring
        _ ≤ (d*a (t+1))*d^t := Nat.mul_le_mul_right _ hs
        _ = _ := by ring
  apply (iterate L le_rfl).trans
  rw [pow_succ]
  exact (Nat.mul_le_mul_right _ bound).trans_eq (by ring)

-- The transfer lemma is by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-rota-s-basis-conjecture.R1.lean
/-- Moving the statement from matroids on `ℕ` to matroids on any type. -/
lemma transfer {β : Type*} (P : ℕ → Prop)
    (H : ∀ (N : Matroid ℕ) (n : ℕ), P n → N.eRank = n →
      ∀ C : Fin n → Set ℕ, (∀ i, N.IsBase (C i)) → Pairwise (Function.onFun Disjoint C) →
        ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = C i) ∧
          ∀ j, N.IsBase (Set.range fun i => A i j))
    (M : Matroid β) (n : ℕ) (hp : P n) (hn : M.eRank = n) (B : Fin n → Set β)
    (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B)) :
    ∃ A : Fin n → Fin n → β, (∀ i, Set.range (A i) = B i) ∧
      ∀ j, M.IsBase (Set.range fun i => A i j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  set X : Set β := ⋃ i, B i with hXdef
  have hXE : X ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
  have hfin : X.Finite :=
    Set.finite_iUnion fun i => Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hn)
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hfin.countable
  have hBX : ∀ i, B i ⊆ X := fun i => Set.subset_iUnion B i
  have hsp : M.Spanning X := (hB ⟨0, hpos⟩).spanning_of_superset (hBX _) hXE
  have hf' : Set.InjOn f (M.restrict X).E := hf
  have hNr : ((M.restrict X).map f hf').eRank = n := by
    rw [Matroid.eRank_map, hsp.eRank_restrict, hn]
  have hNB : ∀ i, ((M.restrict X).map f hf').IsBase (f '' B i) := fun i =>
    Matroid.IsBase.map ((hsp.isBase_restrict_iff).2 ⟨hB i, hBX i⟩) hf'
  have hND : Pairwise (Function.onFun Disjoint fun i => f '' B i) := by
    intro i k hik
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hf (hBX k hy) (hBX i hx) hxy
    subst this
    exact Set.disjoint_left.1 (hD hik) hx hy
  obtain ⟨A', hrow, hcol⟩ := H _ n hp hNr _ hNB hND
  have hex : ∀ i j, ∃ x ∈ B i, f x = A' i j := by
    intro i j
    have : A' i j ∈ f '' B i := hrow i ▸ Set.mem_range_self j
    exact this
  choose g hg hgf using hex
  refine ⟨g, fun i => ?_, fun j => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact hg i j
    · intro x hx
      have : f x ∈ Set.range (A' i) := by
        rw [hrow i]
        exact Set.mem_image_of_mem f hx
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hf (hBX i (hg i j)) (hBX i hx) ((hgf i j).trans hj)⟩
  · have hD' := hcol j
    rw [Matroid.map_isBase_iff] at hD'
    obtain ⟨D0, hD0, hD0eq⟩ := hD'
    have hD0X : D0 ⊆ X := hD0.subset_ground
    have hD0M : M.IsBase D0 := (hsp.isBase_restrict_iff.1 hD0).1
    convert hD0M using 1
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      have : A' i j ∈ f '' D0 := by
        rw [← hD0eq]
        exact ⟨i, rfl⟩
      obtain ⟨y, hy, hyf⟩ := this
      have := hf (hD0X hy) (hBX i (hg i j)) (hyf.trans (hgf i j).symm)
      show g i j ∈ D0
      rw [← this]
      exact hy
    · intro y hy
      have : f y ∈ Set.range fun i => A' i j := by
        rw [hD0eq]
        exact Set.mem_image_of_mem f hy
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hf (hBX i (hg i j)) (hD0X hy) ((hgf i j).trans hi)⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_rota_s_basis_conjecture.main := by
  intro h1 h2 α M n hn B hB hD
  refine transfer (fun _ => True) ?_ M n trivial hn B hB hD
  intro N r _ hr C hC hd
  by_contra fail
  apply fail
  apply h2 N r hr C hC hd
  intro d L hs htest
  by_contra! small
  exact htest.not_ge (growth hs (h1 N r d L (by omega) hs hr C hC hd small fail))

end OMA.R_wp_rota_s_basis_conjecture_R2
