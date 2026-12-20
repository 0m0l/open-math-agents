import OMAReductions.R_oeis_a079104_R1

-- Reduction oeis-a079104.R1.H2.R1 of step oeis-a079104.R1.H2
-- Credit: @NotAnonymous33

namespace OMA.R_oeis_a079104_R1_H2_R1

open OMA.S_oeis_a079104 Finset

/-- The increment in the four-count of a balanced three-block permutation. -/
lemma increment (k : ℕ) :
    (k/3).choose 4 + ((k+1)/3).choose 4 + ((k+2)/3).choose 4 + (k/3).choose 3 =
      ((k+1)/3).choose 4 + ((k+2)/3).choose 4 + ((k+3)/3).choose 4 := by
  rw [show (k+3)/3 = k/3+1 by omega, Nat.choose_succ_succ' (k/3) 3, show 3+1 = (4 : ℕ) from rfl]
  ac_rfl

/-- Reverse each of three consecutive intervals separately. Ascending
subsequences have at most three entries. Every descending four lies in a
single interval. This supplies the constrained competitor explicitly. -/
lemma blocks (n : ℕ) (hn : 17 ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), Constr σ ∧
      mono4 σ ≤ (n/3).choose 4 + ((n+1)/3).choose 4 + ((n+2)/3).choose 4 := by
  let x : Fin n := ⟨n/3, by omega⟩
  let y : Fin n := ⟨n/3 + (n+1)/3, by omega⟩
  have hxy : x < y := by change n/3 < n/3 + (n+1)/3; omega
  let c (i : Fin n) : ℕ := if i < x then 0 else if i < y then 1 else 2
  let f (i : Fin n) : Fin n :=
    ⟨if i < x then x.val-1-i.val else if i < y then x.val+y.val-1-i.val
      else y.val+n-1-i.val, by split_ifs <;> omega⟩
  have fv (i : Fin n) : (f i).val =
      if i < x then x.val-1-i.val else if i < y then x.val+y.val-1-i.val
        else y.val+n-1-i.val := rfl
  have fi : Function.Involutive f := by
    intro i
    apply Fin.ext
    rw [fv (f i)]
    have e := fv i
    split_ifs at e ⊢ <;> omega
  let σ : Equiv.Perm (Fin n) := fi.toPerm f
  have pair : ∀ i j : Fin n, i < j → (σ j < σ i ↔ c i = c j) := by
    intro i j hij
    change (f j).val < (f i).val ↔ _
    have a := fv i
    have b := fv j
    unfold c
    split_ifs at a b ⊢ <;> simp_all only [iff_true, iff_false, not_lt] <;> omega
  have hi : inc4 σ = 0 := by
    apply card_filter_eq_zero_iff.mpr
    intro S hS h
    have inj : Set.InjOn c (S : Set (Fin n)) := by
      intro i hi' j hj' he
      rcases lt_trichotomy i j with hl | hl | hl
      · exact (not_lt.mpr (h i hi' j hj' hl).le ((pair i j hl).mpr he)).elim
      · exact hl
      · exact (not_lt.mpr (h j hj' i hi' hl).le ((pair j i hl).mpr he.symm)).elim
    have hsub : S.image c ⊆ range 3 := by
      intro k hk
      obtain ⟨i,_,rfl⟩ := mem_image.mp hk
      apply mem_range.mpr
      unfold c
      split_ifs <;> omega
    have hd := card_le_card hsub
    rw [card_image_of_injOn inj, (mem_powersetCard.mp hS).2, card_range] at hd
    omega
  refine ⟨σ, Or.inl hi, ?_⟩
  rw [mono4, hi, zero_add]
  let A := (Iio x).powersetCard 4
  let B := (Ico x y).powersetCard 4
  let C := (Ici y).powersetCard 4
  have bound : dec4 σ ≤ (A ∪ B ∪ C).card := by
    apply card_le_card
    intro S hS
    obtain ⟨hmem,h⟩ := mem_filter.mp hS
    have size := (mem_powersetCard.mp hmem).2
    obtain ⟨i,hi'⟩ := card_pos.mp (show 0 < S.card by omega)
    have constant : ∀ j ∈ S, c i = c j := by
      intro j hj
      rcases lt_trichotomy i j with hl | hl | hl
      · exact (pair i j hl).mp (h i hi' j hj hl)
      · rw [hl]
      · exact ((pair j i hl).mp (h j hj i hi' hl)).symm
    simp only [A,B,C,mem_union,mem_powersetCard]
    by_cases l : i < x
    · left; left
      refine ⟨?_,size⟩
      intro j hj
      have e := constant j hj
      apply mem_Iio.mpr
      unfold c at e
      split_ifs at e <;> omega
    by_cases u : i < y
    · left; right
      refine ⟨?_,size⟩
      intro j hj
      have e := constant j hj
      apply mem_Ico.mpr
      unfold c at e
      split_ifs at e <;> omega
    right
    refine ⟨?_,size⟩
    intro j hj
    have e := constant j hj
    apply mem_Ici.mpr
    unfold c at e
    split_ifs at e <;> omega
  have ca : A.card = (n/3).choose 4 := by unfold A; rw [card_powersetCard, Fin.card_Iio]
  have cb : B.card = ((n+1)/3).choose 4 := by
    unfold B
    rw [card_powersetCard, Fin.card_Ico, show y.val-x.val = (n+1)/3 by dsimp [x,y]; omega]
  have cc : C.card = ((n+2)/3).choose 4 := by
    unfold C
    rw [card_powersetCard, Fin.card_Ici, show n-y.val = (n+2)/3 by dsimp [y]; omega]
  have hab := card_union_le A B
  have habc := card_union_le (A ∪ B) C
  omega

/-- A finite Erdős–Szekeres argument in the ambient order. Rank a position
by the longest increasing chain ending strictly before and below it. -/
lemma other_direction {n : ℕ} {α : Type} [LinearOrder α]
    (s : Finset (Fin n)) (f : Fin n → α) (hf : Function.Injective f)
    (q : ℕ) (hs : 3*q < s.card)
    (bound : ∀ T ⊆ s, (∀ i ∈ T, ∀ j ∈ T, i < j → f i < f j) → T.card ≤ q) :
    ∃ T ⊆ s, 4 ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → f j < f i := by
  let P (x : Fin n) := s.powerset.filter fun T =>
    (∀ i ∈ T, i < x ∧ f i < f x) ∧ (∀ i ∈ T, ∀ j ∈ T, i < j → f i < f j)
  let r (x : Fin n) := (P x).sup card
  have extend (x : Fin n) (hx : x ∈ s) :
      ∃ T ⊆ s, T.card = r x + 1 ∧
        (∀ i ∈ T, i ≤ x ∧ f i ≤ f x) ∧ (∀ i ∈ T, ∀ j ∈ T, i < j → f i < f j) := by
    have he : (P x).Nonempty := ⟨∅, by simp [P]⟩
    obtain ⟨U,hU,hu⟩ := exists_mem_eq_sup (P x) he card
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp hU
    have hnx : x ∉ U := fun h => (lt_irrefl x) (ha x h).1
    refine ⟨insert x U,insert_subset hx (mem_powerset.mp hm), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hnx, show r x = U.card from hu]
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨le_rfl,le_rfl⟩
      · exact ⟨(ha i hi).1.le, (ha i hi).2.le⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hiU
      · rcases mem_insert.mp hj with rfl | hjU
        · exact (lt_irrefl _ hij).elim
        · exact (not_lt.mpr (ha j hjU).1.le hij).elim
      · rcases mem_insert.mp hj with rfl | hjU
        · exact (ha i hiU).2
        · exact hb i hiU j hjU hij
  have maps : ∀ x ∈ s, r x ∈ range q := by
    intro x hx
    obtain ⟨T,ht,he,_,hm⟩ := extend x hx
    exact mem_range.mpr (by have := bound T ht hm; omega)
  have rise (i j : Fin n) (hi : i ∈ s) (hij : i < j) (h : f i < f j) : r i < r j := by
    obtain ⟨T,ht,he,ha,hb⟩ := extend i hi
    have hT : T ∈ P j := mem_filter.mpr ⟨mem_powerset.mpr ht, fun k hk =>
      ⟨lt_of_le_of_lt (ha k hk).1 hij,lt_of_le_of_lt (ha k hk).2 h⟩,hb⟩
    have hle : T.card ≤ r j := Finset.le_sup (f := card) hT
    omega
  by_contra h
  have hle : s.card ≤ 3 * (range q).card := by
    apply card_le_mul_card_image_of_maps_to maps
    intro b _
    by_contra! hlarge
    apply h
    refine ⟨s.filter (fun x => r x = b),filter_subset _ _,hlarge,?_⟩
    intro i hi j hj hij
    obtain ⟨hi,ei⟩ := mem_filter.mp hi
    obtain ⟨_,ej⟩ := mem_filter.mp hj
    exact lt_of_not_ge fun he =>
      (ne_of_lt (rise i j hi hij (lt_of_le_of_ne he (hf.ne hij.ne)))) (ei.trans ej.symm)
  rw [card_range] at hle
  omega


/-- Small residual patterns. Only the relative orders on the selected
positions matter, so this is a finite check on orders 13 through 17. -/
def H1 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
    13 ≤ s.card → s.card ≤ 17 →
    let q := (s.card-1)/3
    let M := (s.powersetCard 4).filter fun T =>
      (∀ i ∈ T, ∀ j ∈ T, i < j → σ i < σ j) ∨ (∀ i ∈ T, ∀ j ∈ T, i < j → σ j < σ i)
    (∀ x ∈ s, (M.filter fun T => x ∈ T).card < q.choose 3) →
    (∀ T ⊆ s, ((∀ i ∈ T, ∀ j ∈ T, i < j → σ i < σ j) ∨
      (∀ i ∈ T, ∀ j ∈ T, i < j → σ j < σ i)) → T.card ≤ q) →
    (∃ A ⊆ s, 4 ≤ A.card ∧ ∀ i ∈ A, ∀ j ∈ A, i < j → σ i < σ j) →
    (∃ B ⊆ s, 4 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → σ j < σ i) →
    (s.card/3).choose 4 + ((s.card+1)/3).choose 4 + ((s.card+2)/3).choose 4 ≤ M.card

/-- Larger residual patterns. Each position lies in strictly fewer fours
than the balanced marginal cost, both orientations occur and neither
orientation has a chain of length q+1. -/
def H2 : Prop :=
  ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)),
    18 ≤ s.card →
    let q := (s.card-1)/3
    let M := (s.powersetCard 4).filter fun T =>
      (∀ i ∈ T, ∀ j ∈ T, i < j → σ i < σ j) ∨ (∀ i ∈ T, ∀ j ∈ T, i < j → σ j < σ i)
    (∀ x ∈ s, (M.filter fun T => x ∈ T).card < q.choose 3) →
    (∀ T ⊆ s, ((∀ i ∈ T, ∀ j ∈ T, i < j → σ i < σ j) ∨
      (∀ i ∈ T, ∀ j ∈ T, i < j → σ j < σ i)) → T.card ≤ q) →
    (∃ A ⊆ s, 4 ≤ A.card ∧ ∀ i ∈ A, ∀ j ∈ A, i < j → σ i < σ j) →
    (∃ B ⊆ s, 4 ≤ B.card ∧ ∀ i ∈ B, ∀ j ∈ B, i < j → σ j < σ i) →
    (s.card/3).choose 4 + ((s.card+1)/3).choose 4 + ((s.card+2)/3).choose 4 ≤ M.card

/-- Work with restrictions of one permutation to avoid reindexing after
each deletion. If some position has high incidence, delete it. If not,
every monotone chain is short by counting the triples accompanying one
of its entries. Hence both directions occur by the rank argument. -/
lemma lower (h₁ : H1) (h₂ : H2) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (n/3).choose 4 + ((n+1)/3).choose 4 + ((n+2)/3).choose 4 ≤ mono4 σ := by
  let P (T : Finset (Fin n)) :=
    (∀ i ∈ T, ∀ j ∈ T, i < j → σ i < σ j) ∨ (∀ i ∈ T, ∀ j ∈ T, i < j → σ j < σ i)
  let M (s : Finset (Fin n)) := (s.powersetCard 4).filter P
  let F (k : ℕ) := (k/3).choose 4 + ((k+1)/3).choose 4 + ((k+2)/3).choose 4
  have bound (s : Finset (Fin n)) : F s.card ≤ (M s).card := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hz : s = ∅
      · subst s
        simp [F]
      have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr hz)
      let q := (s.card-1)/3
      by_cases small : ∀ x ∈ s, ((M s).filter fun T => x ∈ T).card < q.choose 3
      · have short : ∀ T ⊆ s, P T → T.card ≤ q := by
          intro T hT hp
          by_contra! ht
          obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
          have hdeg := small x (hT hx)
          have sub : ((T.powersetCard 4).filter fun U => ({x} : Finset _) ⊆ U) ⊆
              ((M s).filter fun U => x ∈ U) := by
            intro U hu
            obtain ⟨hu,hxU⟩ := mem_filter.mp hu
            have hUT := (mem_powersetCard.mp hu).1
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨powersetCard_mono hT hu,?_⟩,
              singleton_subset_iff.mp hxU⟩
            rcases hp with hi | hd
            · exact Or.inl fun i a j b => hi i (hUT a) j (hUT b)
            · exact Or.inr fun i a j b => hd i (hUT a) j (hUT b)
          have hle := card_le_card sub
          rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx)
            (by simp),card_singleton] at hle
          exact (not_le.mpr hdeg) ((Nat.choose_le_choose 3 (show q ≤ T.card-1 by omega)).trans hle)
        have hsq : 3*q < s.card := by unfold q; omega
        have dec := other_direction s σ σ.injective q hsq
          (fun T ht h => short T ht (.inl h))
        have inc := other_direction s (fun i => OrderDual.toDual (σ i))
          (fun _ _ e => σ.injective e) q hsq (fun T ht h => short T ht (.inr h))
        have hq : 4 ≤ q := by
          obtain ⟨T,ht,hl,h⟩ := dec
          exact hl.trans (short T ht (.inr h))
        by_cases h : s.card ≤ 17
        · exact h₁ n σ s (by unfold q at hq; omega) h small short inc dec
        · exact h₂ n σ s (by omega) small short inc dec
      · push Not at small
        obtain ⟨x,hx,large⟩ := small
        have prev := ih (s.erase x) (erase_ssubset hx)
        rw [card_erase_of_mem hx] at prev
        have sub : M (s.erase x) ⊆ (M s).filter fun T => x ∉ T := by
          intro T hT
          obtain ⟨ht,hp⟩ := mem_filter.mp hT
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨powersetCard_mono (erase_subset x s) ht,hp⟩,
            fun h => (notMem_erase x s) ((mem_powersetCard.mp ht).1 h)⟩
        have hsum := card_filter_add_card_filter_not (s := M s) (fun T => x ∈ T)
        have hstep : F (s.card-1) + q.choose 3 = F s.card := by
          have e : F (s.card-1) + q.choose 3 = F (s.card-1+1) := increment (s.card-1)
          rwa [Nat.sub_add_cancel pos] at e
        rw [← hstep, Nat.add_comm]
        exact (Nat.add_le_add large (prev.trans (card_le_card sub))).trans hsum.le
  have hu := bound univ
  rw [card_univ,Fintype.card_fin] at hu
  apply hu.trans
  unfold mono4 inc4 dec4
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro T hT
  obtain ⟨h,hp⟩ := mem_filter.mp hT
  rcases hp with hi | hd
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨h,hi⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨h,hd⟩))

theorem main : H1 → H2 → OMA.R_oeis_a079104_R1.H2 := by
  intro h₁ h₂ n hn
  obtain ⟨σ,hc,hs⟩ := blocks n hn
  apply card_le_card
  intro τ hτ
  obtain ⟨ht,_,hm⟩ := mem_filter.mp hτ
  exact mem_filter.mpr ⟨ht,fun π => (hm σ hc).trans (hs.trans (lower h₁ h₂ n π))⟩

end OMA.R_oeis_a079104_R1_H2_R1
