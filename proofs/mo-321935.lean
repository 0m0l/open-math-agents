import OMAStatements.S_mo_321935

namespace BalancedPartitionProof

open Finset OMA.S_mo_321935

variable {α : Type*} [DecidableEq α]

private noncomputable def mass (x : α → ℝ) (s : Finset α) : ℝ := ∑ i ∈ s, x i

private noncomputable def peak (x : α → ℝ) (s : Finset α) : ℝ := by
  classical
  exact if hs : s.Nonempty then s.sup' hs x else 0

private theorem peak_le {x : α → ℝ} {s : Finset α} {w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ j ∈ s, x j ≤ w) : peak x s ≤ w := by
  classical
  unfold peak
  split
  · exact Finset.sup'_le _ _ hs
  · exact hw

private theorem peak_insert {x : α → ℝ} {s : Finset α} {i : α}
    (hs : ∀ j ∈ s, x j ≤ x i) : peak x (insert i s) = x i := by
  classical
  rw [peak, dif_pos (insert_nonempty i s)]
  refine le_antisymm ?_ (Finset.le_sup' x (mem_insert_self i s))
  apply Finset.sup'_le
  intro j hj
  rcases mem_insert.mp hj with rfl | hj
  · exact le_rfl
  · exact hs _ hj

private def gap (a b : ℕ) : ℕ := a - b + (b - a)

private theorem gap_swap (a b : ℕ) : gap a b = gap b a := by
  unfold gap
  omega

private def Within (x : α → ℝ) (p q : Finset α) (t : ℝ) : Prop :=
  mass x p ≤ mass x q + peak x p + t ∧ mass x q ≤ mass x p + peak x q + t

private theorem within_swap {x : α → ℝ} {p q : Finset α} {t : ℝ}
    (h : Within x p q t) : Within x q p t := ⟨h.2, h.1⟩

private theorem within_mono {x : α → ℝ} {p q : Finset α} {t u : ℝ}
    (h : Within x p q t) (htu : t ≤ u) : Within x p q u :=
  ⟨h.1.trans (add_le_add le_rfl htu), h.2.trans (add_le_add le_rfl htu)⟩

-- The side receiving the new weight is p. The corresponding input side
-- previously had a elements, and the opposite input side had b elements.
private theorem place {x : α → ℝ} {p q : Finset α} {i : α} {a b : ℕ}
    (hi : i ∉ p) (hw : 0 ≤ x i) (hmax : ∀ j ∈ p, x j ≤ x i)
    (h : Within x p q ((gap a b : ℝ) * x i))
    (halign : a < b → mass x p ≤ mass x q) :
    Within x (insert i p) q ((gap (a + 1) b : ℝ) * x i) := by
  have hmass : mass x (insert i p) = x i + mass x p := by
    simp only [mass, sum_insert hi]
  obtain ⟨hp, hq⟩ := h
  unfold Within
  rw [hmass, peak_insert hmax]
  constructor
  · by_cases hab : a < b
    · have hm := halign hab
      have ht : 0 ≤ (gap (a + 1) b : ℝ) * x i := mul_nonneg (by positivity) hw
      linarith
    · have hd : gap (a + 1) b = gap a b + 1 := by unfold gap; omega
      have hpeak := peak_le hw hmax
      rw [hd, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  · have hd : gap a b ≤ gap (a + 1) b + 1 := by unfold gap; omega
    have hd' : (gap a b : ℝ) ≤ (gap (a + 1) b : ℝ) + 1 := by exact_mod_cast hd
    have hmul := mul_le_mul_of_nonneg_right hd' hw
    rw [add_mul, one_mul] at hmul
    linarith

-- The extra input bit is either preserved or flipped. Erasing it recovers
-- the old output in both cases.
private noncomputable def extendMap (i : α) (F : Finset α → Finset α)
    (keep : Finset α → Prop) (A : Finset α) : Finset α := by
  classical
  exact if (i ∈ A ↔ keep (A.erase i)) then insert i (F (A.erase i)) else F (A.erase i)

private theorem extend_cube {s : Finset α} {i : α} (hi : i ∉ s)
    {F : Finset α → Finset α} (keep : Finset α → Prop)
    (hsub : ∀ A ⊆ s, F A ⊆ s)
    (hinj : ∀ A ⊆ s, ∀ B ⊆ s, F A = F B → A = B) :
    (∀ A ⊆ insert i s, extendMap i F keep A ⊆ insert i s) ∧
    (∀ A ⊆ insert i s, ∀ B ⊆ insert i s,
      extendMap i F keep A = extendMap i F keep B → A = B) := by
  classical
  have sub {A : Finset α} (hA : A ⊆ insert i s) : F (A.erase i) ⊆ s :=
    hsub _ (subset_insert_iff.mp hA)
  have fresh {A : Finset α} (hA : A ⊆ insert i s) : i ∉ F (A.erase i) :=
    fun h => hi (sub hA h)
  have recover {A : Finset α} (hA : A ⊆ insert i s) :
      (extendMap i F keep A).erase i = F (A.erase i) := by
    unfold extendMap
    split
    · exact erase_insert (fresh hA)
    · exact erase_eq_of_notMem (fresh hA)
  have bit {A : Finset α} (hA : A ⊆ insert i s) :
      i ∈ extendMap i F keep A ↔ (i ∈ A ↔ keep (A.erase i)) := by
    by_cases hc : i ∈ A ↔ keep (A.erase i)
    · rw [extendMap, if_pos hc]
      exact ⟨fun _ => hc, fun _ => mem_insert_self _ _⟩
    · rw [extendMap, if_neg hc]
      exact ⟨fun h => False.elim (fresh hA h), fun h => False.elim (hc h)⟩
  constructor
  · intro A hA
    unfold extendMap
    split
    · exact insert_subset_insert _ (sub hA)
    · exact (sub hA).trans (subset_insert _ _)
  · intro A hA B hB hab
    have hf : F (A.erase i) = F (B.erase i) := by
      rw [← recover hA, hab, recover hB]
    have he := hinj _ (subset_insert_iff.mp hA) _ (subset_insert_iff.mp hB) hf
    have hb : (i ∈ A ↔ keep (A.erase i)) ↔ (i ∈ B ↔ keep (B.erase i)) := by
      rw [← bit hA, hab, bit hB]
    rw [he] at hb
    ext j
    by_cases hj : j = i
    · subst j
      by_cases hk : keep (B.erase i) <;> simpa [hk, not_iff_not] using hb
    · simpa [mem_erase, hj] using (Finset.ext_iff.mp he j)

private def Fits (x : α → ℝ) (s A P : Finset α) : Prop :=
  Within x P (s \ P) ((gap A.card (s \ A).card : ℝ) * peak x s)

private theorem cube {x : α → ℝ} (hx : ∀ i, 0 < x i) (s : Finset α) :
    ∃ F : Finset α → Finset α,
      (∀ A ⊆ s, F A ⊆ s) ∧
      (∀ A ⊆ s, ∀ B ⊆ s, F A = F B → A = B) ∧
      (∀ A ⊆ s, Fits x s A (F A)) := by
  classical
  induction s using Finset.induction_on_max_value x with
  | empty =>
    refine ⟨id, fun _ h => h, fun _ _ _ _ h => h, ?_⟩
    intro A hA
    have h := subset_empty.mp hA
    subst A
    simp [Fits, Within, mass, peak, gap]
  | insert i s hi hmax ih =>
    obtain ⟨F, hsub, hinj, hfit⟩ := ih
    let keep (B : Finset α) : Prop :=
      (B.card ≤ (s \ B).card ↔ mass x (F B) ≤ mass x (s \ F B))
    let G := extendMap i F keep
    obtain ⟨hGs, hGi⟩ := extend_cube hi keep hsub hinj
    refine ⟨G, hGs, hGi, ?_⟩
    have work (B : Finset α) (hB : B ⊆ s) :
        Fits x (insert i s) (insert i B) (G (insert i B)) ∧
        Fits x (insert i s) B (G B) := by
      let P := F B
      let Q := s \ P
      let a := B.card
      let b := (s \ B).card
      have hP : P ⊆ s := hsub B hB
      have hQ : Q ⊆ s := sdiff_subset
      have fiB : i ∉ B := fun h => hi (hB h)
      have fiP : i ∉ P := fun h => hi (hP h)
      have fiQ : i ∉ Q := fun h => hi (hQ h)
      have fiC : i ∉ s \ B := fun h => hi (mem_sdiff.mp h).1
      have hw := (hx i).le
      have maxP : ∀ j ∈ P, x j ≤ x i := fun j h => hmax j (hP h)
      have maxQ : ∀ j ∈ Q, x j ≤ x i := fun j h => hmax j (hQ h)
      have old : Within x P Q ((gap a b : ℝ) * x i) :=
        within_mono (hfit B hB) (mul_le_mul_of_nonneg_left (peak_le hw hmax) (by positivity))
      have rev : Within x P Q ((gap b a : ℝ) * x i) := by
        rw [gap_swap b a]
        exact old
      have split₁ (T : Finset α) : insert i s \ insert i T = s \ T :=
        (insert_sdiff_insert s T i).trans (sdiff_insert_of_notMem hi T)
      have split₂ (T : Finset α) (ht : i ∉ T) : insert i s \ T = insert i (s \ T) :=
        insert_sdiff_of_notMem s ht
      have isame : keep B ↔ (a ≤ b ↔ mass x P ≤ mass x Q) := Iff.rfl
      by_cases hk : keep B
      · have hs := isame.mp hk
        have g₁ : G (insert i B) = insert i P := by
          simp [G, extendMap, erase_insert fiB, hk, P]
        have g₂ : G B = P := by
          simp [G, extendMap, erase_eq_of_notMem fiB, fiB, hk, P]
        constructor
        · unfold Fits
          simp only [g₁, split₁, card_insert_of_notMem fiB, peak_insert hmax]
          exact place fiP hw maxP old (fun hab => hs.mp hab.le)
        · unfold Fits
          simp only [g₂, split₂ P fiP, split₂ B fiB, card_insert_of_notMem fiC, peak_insert hmax]
          have align : b < a → mass x Q ≤ mass x P := by
            intro hba
            exact le_of_not_ge (fun h => (not_le_of_gt hba) (hs.mpr h))
          have h := within_swap (place fiQ hw maxQ (within_swap rev) align)
          rw [gap_swap (b + 1) a] at h
          exact h
      · have hs : ¬ (a ≤ b ↔ mass x P ≤ mass x Q) := fun h => hk (isame.mpr h)
        have g₁ : G (insert i B) = P := by
          simp [G, extendMap, erase_insert fiB, hk, P]
        have g₂ : G B = insert i P := by
          simp [G, extendMap, erase_eq_of_notMem fiB, fiB, hk, P]
        constructor
        · unfold Fits
          simp only [g₁, split₂ P fiP, split₁, card_insert_of_notMem fiB, peak_insert hmax]
          have align : a < b → mass x Q ≤ mass x P := by
            intro hab
            exact le_of_not_ge (fun h => hs ⟨fun _ => h, fun _ => hab.le⟩)
          exact within_swap (place fiQ hw maxQ (within_swap old) align)
        · unfold Fits
          simp only [g₂, split₁, split₂ B fiB, card_insert_of_notMem fiC, peak_insert hmax]
          have align : b < a → mass x P ≤ mass x Q := by
            intro hba
            by_contra h
            exact hs ⟨fun hab => False.elim ((not_le_of_gt hba) hab),
              fun hle => False.elim (h hle)⟩
          have h := place fiP hw maxP rev align
          rw [gap_swap (b + 1) a] at h
          exact h
    intro A hA
    have h := work (A.erase i) (subset_insert_iff.mp hA)
    by_cases ha : i ∈ A
    · simpa only [insert_erase ha] using h.1
    · simpa only [erase_eq_of_notMem ha] using h.2

private theorem peak_lt_mass {x : α → ℝ} (hx : ∀ i, 0 < x i)
    {s : Finset α} (hs : 1 < s.card) : peak x s < mass x s := by
  classical
  have hn : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hn x
  obtain ⟨j, hj⟩ := (Finset.one_lt_card_iff_nontrivial.mp hs).erase_nonempty (a := i)
  rw [peak, dif_pos hn, he]
  exact Finset.single_lt_sum (mem_erase.mp hj).1 hi (mem_erase.mp hj).2 (hx j)
    (fun k _ _ => (hx k).le)

private theorem side_nonempty {m : ℕ} (hm : 1 < m) {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) {A : Finset (Fin m)} (h : Within x A Aᶜ 0) : A.Nonempty := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · have hlt := peak_lt_mass (s := (univ : Finset (Fin m))) hx (by simpa using hm)
    have hle : mass x univ ≤ peak x univ := by
      simpa [mass, Finset.compl_eq_univ_sdiff] using h.2
    exact False.elim ((not_le_of_gt hlt) hle)
  · exact hA

private theorem balanced_of_within {m : ℕ} (hm : 1 < m) {x : Fin m → ℝ}
    (hx : ∀ i, 0 < x i) {A : Finset (Fin m)} (h : Within x A Aᶜ 0) :
    IsBalanced x A := by
  classical
  have hA := side_nonempty hm hx h
  have hB := side_nonempty hm hx (A := Aᶜ) (by simpa only [compl_compl] using within_swap h)
  obtain ⟨h₁, h₂⟩ := h
  simp only [mass, peak, dif_pos hA, dif_pos hB, add_zero] at h₁ h₂
  exact ⟨hA, hB, by linarith, by linarith⟩

private noncomputable def sides {m : ℕ} (x : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact univ.filter (IsBalanced x)

private theorem mem_sides {m : ℕ} {x : Fin m → ℝ} {A : Finset (Fin m)} :
    A ∈ sides x ↔ IsBalanced x A := by classical simp [sides]

private theorem ordered_lower {n : ℕ} (hn : 1 ≤ n) {x : Fin (2 * n) → ℝ}
    (hx : ∀ i, 0 < x i) : (2 * n).choose n ≤ (sides x).card := by
  classical
  let u := (univ : Finset (Fin (2 * n)))
  obtain ⟨F, _, hinj, hfit⟩ := cube hx u
  have maps : Set.MapsTo F (u.powersetCard n : Set _) (sides x) := by
    intro A hA
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
    have hc : (u \ A).card = n := by
      rw [card_sdiff_of_subset hsub, hcard]
      simp [u] <;> omega
    have h := hfit A hsub
    unfold Fits at h
    rw [hcard, hc] at h
    apply mem_sides.mpr
    apply balanced_of_within (by omega) hx
    simpa [gap, u, Finset.compl_eq_univ_sdiff] using h
  have inj : Set.InjOn F (u.powersetCard n : Set _) :=
    fun A hA B hB h => hinj A (mem_powersetCard.mp hA).1 B (mem_powersetCard.mp hB).1 h
  simpa [u] using Finset.card_le_card_of_injOn F maps inj

private theorem balanced_compl {m : ℕ} {x : Fin m → ℝ} {A : Finset (Fin m)}
    (h : IsBalanced x A) : IsBalanced x Aᶜ := by
  classical
  rcases h with ⟨hA, hB, h₁, h₂⟩
  unfold IsBalanced
  simp only [compl_compl]
  exact ⟨hB, hA, h₂, h₁⟩

private theorem ordered_twice {m : ℕ} (x : Fin m → ℝ) :
    (sides x).card = 2 * (balancedPartitions x).card := by
  classical
  let part (A : Finset (Fin m)) : Finset (Finset (Fin m)) := {A, Aᶜ}
  have eqpart (A B : Finset (Fin m)) : part A = part B ↔ A = B ∨ A = Bᶜ := by
    constructor
    · intro h
      have ha : A ∈ part A := by simp [part]
      rw [h] at ha
      simpa [part] using ha
    · rintro (rfl | rfl)
      · rfl
      · simp only [part, compl_compl]
        exact Finset.pair_comm _ _
  have fiber (T : Finset (Finset (Fin m))) (hT : T ∈ (sides x).image part) :
      ((sides x).filter (fun B => part B = T)).card = 2 := by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hT
    have hbal := mem_sides.mp hA
    have hC := mem_sides.mpr (balanced_compl hbal)
    have hne : A ≠ Aᶜ := by
      obtain ⟨⟨i, hi⟩, _⟩ := hbal
      intro h
      have hic : i ∈ Aᶜ := (Finset.ext_iff.mp h i).mp hi
      exact (mem_compl.mp hic) hi
    have he : (sides x).filter (fun B => part B = part A) = {A, Aᶜ} := by
      ext B
      simp only [mem_filter, eqpart, mem_insert, mem_singleton]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_, h⟩
        rcases h with rfl | rfl
        · exact hA
        · exact hC
    rw [he, card_pair hne]
  change (sides x).card = 2 * ((sides x).image part).card
  calc
    (sides x).card = ∑ t ∈ (sides x).image part,
        ((sides x).filter (fun A => part A = t)).card := card_eq_sum_card_image part (sides x)
    _ = ∑ _t ∈ (sides x).image part, (2 : ℕ) := Finset.sum_congr rfl fiber
    _ = 2 * ((sides x).image part).card := by simp [Nat.mul_comm]

private theorem ones_upper (n : ℕ) :
    (sides (fun _ : Fin (2 * n) => (1 : ℝ))).card ≤ (2 * n).choose n := by
  classical
  have sub : sides (fun _ : Fin (2 * n) => (1 : ℝ)) ⊆
      (univ : Finset (Fin (2 * n))).powersetCard n := by
    intro A hA
    obtain ⟨ha, hb, h₁, h₂⟩ := mem_sides.mp hA
    have h₁' : (Aᶜ.card : ℝ) - 1 ≤ (A.card : ℝ) := by simpa using h₁
    have h₂' : (A.card : ℝ) - 1 ≤ (Aᶜ.card : ℝ) := by simpa using h₂
    have h₃ : (Aᶜ.card : ℝ) ≤ (A.card : ℝ) + 1 := by linarith
    have h₄ : (A.card : ℝ) ≤ (Aᶜ.card : ℝ) + 1 := by linarith
    have h₅ : Aᶜ.card ≤ A.card + 1 := by exact_mod_cast h₃
    have h₆ : A.card ≤ Aᶜ.card + 1 := by exact_mod_cast h₄
    have htotal : A.card + Aᶜ.card = 2 * n := by simpa using card_add_card_compl A
    exact mem_powersetCard.mpr ⟨subset_univ _, by omega⟩
  simpa using Finset.card_le_card sub

end BalancedPartitionProof

open BalancedPartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_321935.main := by
  classical
  intro n hn
  constructor
  · let x := fun _ : Fin (2 * n) => (1 : ℝ)
    have hx : ∀ i, 0 < x i := fun _ => zero_lt_one
    refine ⟨x, hx, ?_⟩
    have ht := ordered_twice x
    have hl := ordered_lower hn hx
    have hu : (sides x).card ≤ (2 * n).choose n := ones_upper n
    omega
  · rintro k ⟨x, hx, rfl⟩
    have ht := ordered_twice x
    have hl := ordered_lower hn hx
    omega
