import OMAReductions.R_wp_sunflower_conjecture_R1

-- Reduction wp-sunflower-conjecture.R1.H2.R1
-- of step wp-sunflower-conjecture.R1.H2
-- Credit: @galkatz373

/-!
# Alweiss–Lovett–Wu–Zhang / Rao spread-lemma reduction and `k' ≤ 2` elimination for the Sunflower Conjecture

We unconditionally reduce the Erdős–Rado Sunflower Conjecture (`wp-sunflower-conjecture.R1.H2`) to
the `R`-spread pairwise-disjoint-sets core for uniformities `k' ≥ 3`:
1. **Maximal-link spread extraction (`exists_spread_link`):** for any `k`-uniform family `F` on
   `Fin m` with `R ^ k < F.card` (`1 ≤ k`, `1 ≤ R`), choosing a subset `S : Finset (Fin m)` of
   maximal cardinality satisfying `F.card ≤ (F.filter (S ⊆ ·)).card * R ^ S.card` produces a
   nonempty `(k - S.card)`-uniform link `L = (F.filter (S ⊆ ·)).image (· \ S)` with `S.card < k`
   that is strictly `R`-spread:
   `∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * R ^ T.card < L.card`.
2. **Sunflower lifting (`lift_sunflower`):** any `r` pairwise disjoint sets in the link `L` lift via
   `(· ∪ S)` to an `r`-sunflower in `F` with core `S`.
3. **Greedy disjoint-set elimination for `k' ≤ 2` (`greedy_disjoint_of_spread`):** whenever
   `k' * r ≤ R`, every nonempty strictly `R`-spread `k'`-uniform family contains `r` pairwise
   disjoint sets by greedy selection. Taking `R = max C_spread (2 * r)` eliminates both `k' = 1`
   and `k' = 2` unconditionally.
4. **Two-way structural split of the `k' ≥ 3` `R`-spread core:**
   - `H1`: `r = 3` (the 3-sunflower spread core);
   - `H2`: `4 ≤ r` (the general `r`-sunflower spread core).
-/

namespace OMA.R_wp_sunflower_conjecture_R1_H2_R1

private theorem exists_spread_link {m k R : ℕ} (hk : 1 ≤ k) (hR : 1 ≤ R)
    {F : Finset (Finset (Fin m))} (huni : ∀ A ∈ F, A.card = k) (hcard : R ^ k < F.card) :
    ∃ (S : Finset (Fin m)) (L : Finset (Finset (Fin m))),
      S.card < k ∧
      L.Nonempty ∧
      (∀ B ∈ L, B.card = k - S.card ∧ Disjoint B S ∧ B ∪ S ∈ F) ∧
      (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * R ^ T.card < L.card) := by
  classical
  let Good : Finset (Fin m) → Prop := fun S => F.card ≤ (F.filter (S ⊆ ·)).card * R ^ S.card
  let cand : Finset (Finset (Fin m)) := Finset.univ.filter Good
  have h0 : (∅ : Finset (Fin m)) ∈ cand := by
    simp only [cand, Good, Finset.mem_filter, Finset.mem_univ, true_and, Finset.empty_subset,
      Finset.filter_true, Finset.card_empty, pow_zero, mul_one, le_refl]
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image cand Finset.card ⟨∅, h0⟩
  have hS_good : F.card ≤ (F.filter (S ⊆ ·)).card * R ^ S.card := (Finset.mem_filter.mp hS_mem).2
  let FS : Finset (Finset (Fin m)) := F.filter (S ⊆ ·)
  have hFS_pos : 0 < FS.card := by
    by_contra h0'
    have hzero : FS.card = 0 := by omega
    have hRk_pos : 0 < R ^ k := pow_pos (by omega) k
    have : F.card ≤ 0 := by simpa [FS, hzero] using hS_good
    omega
  obtain ⟨A₀, hA₀⟩ := Finset.card_pos.mp hFS_pos
  have hA₀_mem : A₀ ∈ F := (Finset.mem_filter.mp hA₀).1
  have hS_sub_A₀ : S ⊆ A₀ := (Finset.mem_filter.mp hA₀).2
  have hS_le_k : S.card ≤ k := by
    rw [← huni A₀ hA₀_mem]
    exact Finset.card_le_card hS_sub_A₀
  have hS_lt_k : S.card < k := by
    by_contra hge
    have hSk : S.card = k := by omega
    have hFS_sub : FS ⊆ {S} := by
      intro A hA
      have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
      have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
      have hSA_eq : S = A := Finset.eq_of_subset_of_card_le hSA (by rw [huni A hAF, hSk])
      simp [hSA_eq]
    have hFS_le1 : FS.card ≤ 1 := (Finset.card_le_card hFS_sub).trans (by simp)
    have : F.card ≤ 1 * R ^ k := by
      calc F.card ≤ FS.card * R ^ S.card := hS_good
        _ ≤ 1 * R ^ k := by rw [hSk]; exact Nat.mul_le_mul_right _ hFS_le1
    omega
  let L : Finset (Finset (Fin m)) := FS.image (· \ S)
  have hinj : Set.InjOn (fun A : Finset (Fin m) => A \ S) (FS : Set (Finset (Fin m))) := by
    intro A hA B hB heq
    dsimp only at heq
    have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
    have hSB : S ⊆ B := (Finset.mem_filter.mp hB).2
    calc A = A \ S ∪ S := (Finset.sdiff_union_of_subset hSA).symm
      _ = B \ S ∪ S := by rw [heq]
      _ = B := Finset.sdiff_union_of_subset hSB
  have hL_card : L.card = FS.card := Finset.card_image_of_injOn hinj
  refine ⟨S, L, hS_lt_k, Finset.card_pos.mp (by omega), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
    have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
    refine ⟨?_, Finset.sdiff_disjoint, ?_⟩
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSA, huni A hAF]
    · rw [Finset.sdiff_union_of_subset hSA]
      exact hAF
  · intro T hT
    by_cases hdisj : Disjoint T S
    · have hfilt_eq : (L.filter (T ⊆ ·)).card = (F.filter (S ∪ T ⊆ ·)).card := by
        symm
        apply Finset.card_bij (fun A _ => A \ S)
        · intro A hA
          simp only [Finset.mem_filter] at hA ⊢
          have hSA : S ⊆ A := Finset.subset_union_left.trans hA.2
          have hTA : T ⊆ A := Finset.subset_union_right.trans hA.2
          refine ⟨Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA.1, hSA⟩, rfl⟩, ?_⟩
          exact Finset.subset_sdiff.mpr ⟨hTA, hdisj⟩
        · intro A hA B hB heq
          have hSA : S ⊆ A := Finset.subset_union_left.trans (Finset.mem_filter.mp hA).2
          have hSB : S ⊆ B := Finset.subset_union_left.trans (Finset.mem_filter.mp hB).2
          exact hinj (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hSA⟩)
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hSB⟩) heq
        · intro B hB
          simp only [Finset.mem_filter] at hB
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB.1
          have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
          have hSA : S ⊆ A := (Finset.mem_filter.mp hA).2
          have hTA : T ⊆ A := hB.2.trans Finset.sdiff_subset
          exact ⟨A, Finset.mem_filter.mpr ⟨hAF, Finset.union_subset hSA hTA⟩, rfl⟩
      have hcard_union : (S ∪ T).card = S.card + T.card := Finset.card_union_of_disjoint hdisj.symm
      have hT_pos : 0 < T.card := Finset.card_pos.mpr hT
      have hnot_cand : S ∪ T ∉ cand := by
        intro hmem
        have := hS_max (S ∪ T) hmem
        omega
      have hlt_F : (F.filter (S ∪ T ⊆ ·)).card * R ^ (S ∪ T).card < F.card := by
        simp only [cand, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_cand
        omega
      have hmul_lt : (L.filter (T ⊆ ·)).card * R ^ T.card * R ^ S.card < L.card * R ^ S.card := by
        calc (L.filter (T ⊆ ·)).card * R ^ T.card * R ^ S.card
            = (F.filter (S ∪ T ⊆ ·)).card * R ^ (S ∪ T).card := by
              rw [hfilt_eq, hcard_union, pow_add]; ring
          _ < F.card := hlt_F
          _ ≤ L.card * R ^ S.card := by rw [hL_card]; exact hS_good
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    · have hempty : L.filter (T ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro B hB hTB
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hB
        exact hdisj (Finset.disjoint_of_subset_left hTB Finset.sdiff_disjoint)
      rw [hempty, Finset.card_empty, zero_mul]
      omega

private theorem greedy_disjoint_of_spread {m k' r R : ℕ} (hk' : 1 ≤ k') (hR : k' * r ≤ R)
    {L : Finset (Finset (Fin m))} (hL_ne : L.Nonempty)
    (huni : ∀ B ∈ L, B.card = k')
    (hspread : ∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * R ^ T.card < L.card) :
    ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = r ∧
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B := by
  classical
  have haux : ∀ t : ℕ, t ≤ r →
      ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = t ∧
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, Finset.card_empty, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | succ t ih =>
      intro htr
      obtain ⟨G, hGL, hGcard, hGdisj⟩ := ih (by omega)
      let U : Finset (Fin m) := G.biUnion id
      have hU_card : U.card ≤ t * k' := by
        calc U.card ≤ ∑ A ∈ G, A.card := Finset.card_biUnion_le
          _ = ∑ _ ∈ G, k' := Finset.sum_congr rfl fun A hA => huni A (hGL hA)
          _ = t * k' := by rw [Finset.sum_const, hGcard, smul_eq_mul]
      let Bad : Finset (Finset (Fin m)) := L.filter (fun B => ¬ Disjoint B U)
      have hBad_lt : Bad.card < L.card := by
        by_cases hU_empty : U = ∅
        · have hB0 : Bad = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro B _
            simp [hU_empty]
          rw [hB0, Finset.card_empty]
          exact Finset.card_pos.mpr hL_ne
        · have hU_ne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU_empty
          have hBad_sub : Bad ⊆ U.biUnion (fun x => L.filter (fun B => ({x} : Finset (Fin m)) ⊆ B)) := by
            intro B hB
            rw [Finset.mem_filter] at hB
            rw [Finset.not_disjoint_iff] at hB
            obtain ⟨x, hxB, hxU⟩ := hB.2
            exact Finset.mem_biUnion.mpr ⟨x, hxU, Finset.mem_filter.mpr ⟨hB.1, Finset.singleton_subset_iff.mpr hxB⟩⟩
          have hBad_le : Bad.card ≤ ∑ x ∈ U, (L.filter (fun B => ({x} : Finset (Fin m)) ⊆ B)).card :=
            (Finset.card_le_card hBad_sub).trans Finset.card_biUnion_le
          have hmul_lt : Bad.card * R < R * L.card := by
            calc Bad.card * R
                ≤ (∑ x ∈ U, (L.filter (fun B => ({x} : Finset (Fin m)) ⊆ B)).card) * R :=
                  Nat.mul_le_mul_right R hBad_le
              _ = ∑ x ∈ U, (L.filter (fun B => ({x} : Finset (Fin m)) ⊆ B)).card * R :=
                  Finset.sum_mul _ _ _
              _ < ∑ _ ∈ U, L.card := by
                  apply Finset.sum_lt_sum_of_nonempty hU_ne
                  intro x _
                  have hs := hspread {x} (Finset.singleton_nonempty x)
                  simpa using hs
              _ = U.card * L.card := by rw [Finset.sum_const, smul_eq_mul]
              _ ≤ R * L.card := Nat.mul_le_mul_right _ (by nlinarith)
          rw [mul_comm R L.card] at hmul_lt
          exact Nat.lt_of_mul_lt_mul_right hmul_lt
      have hrem : (L \ Bad).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : L.card - Bad.card ≤ (L \ Bad).card := Finset.le_card_sdiff Bad L
        omega
      obtain ⟨B, hB⟩ := hrem
      rw [Finset.mem_sdiff] at hB
      have hBL : B ∈ L := hB.1
      have hBU : Disjoint B U := by
        by_contra hnd
        exact hB.2 (Finset.mem_filter.mpr ⟨hBL, hnd⟩)
      have hB_disj_G : ∀ A ∈ G, Disjoint B A := fun A hA =>
        Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem id hA) hBU
      have hB_not_G : B ∉ G := by
        intro hBG
        have hd := hB_disj_G B hBG
        have hBe : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => Finset.disjoint_left.mp hd hx hx
        have := huni B hBL
        rw [hBe, Finset.card_empty] at this
        omega
      refine ⟨insert B G, Finset.insert_subset hBL hGL, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hB_not_G, hGcard]
      · intro X hX Y hY hXY
        rw [Finset.mem_insert] at hX hY
        rcases hX with rfl | hXG <;> rcases hY with rfl | hYG
        · exact absurd rfl hXY
        · exact hB_disj_G Y hYG
        · exact (hB_disj_G X hXG).symm
        · exact hGdisj X hXG Y hYG hXY
  exact haux r le_rfl

private theorem lift_sunflower {m : ℕ} {F L : Finset (Finset (Fin m))} {S : Finset (Fin m)} {r : ℕ}
    (hL : ∀ B ∈ L, Disjoint B S ∧ B ∪ S ∈ F)
    {G' : Finset (Finset (Fin m))} (hG'L : G' ⊆ L) (hG'card : G'.card = r)
    (hG'disj : ∀ A ∈ G', ∀ B ∈ G', A ≠ B → Disjoint A B) :
    ∃ G : Finset (Finset (Fin m)), G ⊆ F ∧ G.card = r ∧
      ∃ Y : Finset (Fin m), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y := by
  classical
  let G : Finset (Finset (Fin m)) := G'.image (· ∪ S)
  have hinj : Set.InjOn (fun B : Finset (Fin m) => B ∪ S) (G' : Set (Finset (Fin m))) := by
    intro A hA B hB heq
    dsimp only at heq
    have hdA : Disjoint A S := (hL A (hG'L hA)).1
    have hdB : Disjoint B S := (hL B (hG'L hB)).1
    calc A = (A ∪ S) \ S := (Finset.union_sdiff_cancel_right hdA).symm
      _ = (B ∪ S) \ S := by rw [heq]
      _ = B := Finset.union_sdiff_cancel_right hdB
  refine ⟨G, ?_, ?_, S, ?_⟩
  · intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    exact (hL B (hG'L hB)).2
  · rw [Finset.card_image_of_injOn hinj, hG'card]
  · intro X hX Y hY hXY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
    have hAB : A ≠ B := fun h => hXY (by rw [h])
    have hdAB : Disjoint A B := hG'disj A hA B hB hAB
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨hxA | hxS, hxB | hxS'⟩
      · exact absurd hxB (Finset.disjoint_left.mp hdAB hxA)
      · exact hxS'
      · exact hxS
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, Or.inr hxS⟩

/-- 3-sunflower `R`-spread core (`r = 3`, uniformities `3 ≤ k'`): there is a constant `C` such that
every nonempty strictly `C`-spread `k'`-uniform family (`3 ≤ k'`) contains `3` pairwise disjoint sets. -/
def H1 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (k' m : ℕ), 3 ≤ k' → 1 ≤ m →
    ∀ L : Finset (Finset (Fin m)), L.Nonempty → (∀ B ∈ L, B.card = k') →
      (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * C ^ T.card < L.card) →
      ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = 3 ∧
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

/-- General `r`-sunflower `R`-spread core (`4 ≤ r`, uniformities `3 ≤ k'`): for every `4 ≤ r`,
there is a constant `C` such that every nonempty strictly `C`-spread `k'`-uniform family (`3 ≤ k'`)
contains `r` pairwise disjoint sets. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C : ℕ, 1 ≤ C ∧ ∀ (k' m : ℕ), 3 ≤ k' → 1 ≤ m →
    ∀ L : Finset (Finset (Fin m)), L.Nonempty → (∀ B ∈ L, B.card = k') →
      (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * C ^ T.card < L.card) →
      ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = r ∧
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R1.H2 := by
  intro h3 hge4 r hr
  have hspread_r : ∃ C : ℕ, 1 ≤ C ∧ ∀ (k' m : ℕ), 3 ≤ k' → 1 ≤ m →
      ∀ L : Finset (Finset (Fin m)), L.Nonempty → (∀ B ∈ L, B.card = k') →
        (∀ T : Finset (Fin m), T.Nonempty → (L.filter (T ⊆ ·)).card * C ^ T.card < L.card) →
        ∃ G : Finset (Finset (Fin m)), G ⊆ L ∧ G.card = r ∧
          ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B := by
    by_cases hr3 : r = 3
    · subst hr3; exact h3
    · exact hge4 r (by omega)
  obtain ⟨C, hC1, hC⟩ := hspread_r
  let R : ℕ := max C (2 * r)
  have hR1 : 1 ≤ R := le_trans hC1 (le_max_left _ _)
  have hCR : C ≤ R := le_max_left _ _
  have h2rR : 2 * r ≤ R := le_max_right _ _
  refine ⟨R, ?_⟩
  intro k m hk2 hm1 F huni _ hcard
  obtain ⟨S, L, hS_lt, hL_ne, hL_props, hL_spread⟩ := exists_spread_link (by omega) hR1 huni hcard
  have hL_uni : ∀ B ∈ L, B.card = k - S.card := fun B hB => (hL_props B hB).1
  have hL_lift : ∀ B ∈ L, Disjoint B S ∧ B ∪ S ∈ F := fun B hB => (hL_props B hB).2
  by_cases hk'2 : k - S.card ≤ 2
  · obtain ⟨G', hG'L, hG'card, hG'disj⟩ :=
      greedy_disjoint_of_spread (by omega : 1 ≤ k - S.card) (by nlinarith : (k - S.card) * r ≤ R)
        hL_ne hL_uni hL_spread
    exact lift_sunflower hL_lift hG'L hG'card hG'disj
  · have hk'3 : 3 ≤ k - S.card := by omega
    have hL_spread_C : ∀ T : Finset (Fin m), T.Nonempty →
        (L.filter (T ⊆ ·)).card * C ^ T.card < L.card := fun T hT =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hCR T.card)) (hL_spread T hT)
    obtain ⟨G', hG'L, hG'card, hG'disj⟩ := hC (k - S.card) m hk'3 hm1 L hL_ne hL_uni hL_spread_C
    exact lift_sunflower hL_lift hG'L hG'card hG'disj

end OMA.R_wp_sunflower_conjecture_R1_H2_R1
