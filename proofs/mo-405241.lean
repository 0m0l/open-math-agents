import OMAStatements.S_mo_405241

/-!
# Proof of bounded gaps for sums of real powers

For every real exponent `l > 1`, we show that there exists `d : ℕ` such that
`W l d = { x_1^l + ... + x_d^l : x_i ∈ ℕ }` has bounded gaps on `[0, ∞)`.

The proof reduces the problem via Schnirelmann density and a Cauchy-Schwarz
mean-value bound on exponential sums `∑_{1 ≤ x ≤ P} e(t x^l)`, then bounds
the `L^{2h}` moment using van der Corput's derivative tests for non-integral `l`
and Weyl's inequality with major/minor arcs for integral `l`.
-/

namespace MO405241Proof

open scoped BigOperators Classical
open OMA.S_mo_405241

/-! ## Part 1: Schnirelmann's Theorem and Additive Reduction -/

def SetAdd (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, n = a + b}

def iterAdd (A : Set ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | m + 1 => SetAdd (iterAdd A m) A

lemma zero_mem_iterAdd {A : Set ℕ} (h0 : 0 ∈ A) : ∀ m : ℕ, 0 ∈ iterAdd A m
  | 0 => rfl
  | m + 1 => ⟨0, zero_mem_iterAdd h0 m, 0, h0, rfl⟩

lemma iterAdd_add {A : Set ℕ} : ∀ m k : ℕ,
    SetAdd (iterAdd A m) (iterAdd A k) ⊆ iterAdd A (m + k) := by
  intro m k
  induction k generalizing m with
  | zero =>
    rintro n ⟨a, ha, b, hb, rfl⟩
    obtain rfl : b = 0 := hb
    simpa using ha
  | succ k ih =>
    rintro n ⟨a, ha, c, ⟨b, hb, x, hx, rfl⟩, rfl⟩
    have h1 : a + b ∈ iterAdd A (m + k) := ih m ⟨a, ha, b, hb, rfl⟩
    refine ⟨a + b, h1, x, hx, ?_⟩
    ring

lemma mem_iterAdd_iff_sum {A : Set ℕ} : ∀ m : ℕ, ∀ n : ℕ,
    n ∈ iterAdd A m ↔ ∃ x : Fin m → ℕ, (∀ i, x i ∈ A) ∧ n = ∑ i, x i := by
  intro m
  induction m with
  | zero =>
    intro n
    simp [iterAdd]
  | succ m ih =>
    intro n
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (ih a).mp ha
      refine ⟨Fin.snoc x b, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hb
        · simpa [Fin.snoc_castSucc] using hx j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ i : Fin m, x i.castSucc, (ih _).mpr ⟨fun i => x i.castSucc, fun i => hx _, rfl⟩,
        x (Fin.last m), hx _, ?_⟩
      simp [Fin.sum_univ_castSucc]

noncomputable def countPos (A : Set ℕ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k => k ∈ A)).card

def HasPosDensity (A : Set ℕ) (α : ℝ) : Prop :=
  0 ∈ A ∧ 0 < α ∧ α ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → α * (n : ℝ) ≤ (countPos A n : ℝ)

lemma countPos_le (A : Set ℕ) (n : ℕ) : countPos A n ≤ n := by
  calc countPos A n
      ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma countPos_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) : countPos A n ≤ countPos B n := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨hx.1, hAB hx.2⟩

/-- Schnirelmann's inequality for positive density sets containing `0`. -/
lemma schnirelmann_ineq {A B : Set ℕ} {α β : ℝ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hA : ∀ n : ℕ, 1 ≤ n → α * (n : ℝ) ≤ (countPos A n : ℝ))
    (hB : ∀ n : ℕ, 1 ≤ n → β * (n : ℝ) ≤ (countPos B n : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → (α + β - α * β) * (n : ℝ) ≤ (countPos (SetAdd A B) n : ℝ) := by
  classical
  intro n hn
  let S_A : Finset ℕ := (Finset.Icc 1 n).filter (fun k => k ∈ A)
  let S_B : Finset ℕ := (Finset.Icc 1 n).filter (fun k => k ∈ B)
  let S_C : Finset ℕ := (Finset.Icc 1 n).filter (fun k => k ∈ SetAdd A B)
  change (α + β - α * β) * (n : ℝ) ≤ (S_C.card : ℝ)
  have hSA_sub : S_A ⊆ S_C := by
    intro a ha
    simp only [S_A, S_C, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨ha.1, a, ha.2, 0, hB0, (Nat.add_zero a).symm⟩
  -- Sorted elements of S_A
  let L := S_A.sort (· ≤ ·)
  have hL_len : L.length = S_A.card := Finset.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := S_A.pairwise_sort (· ≤ ·)
    have h2 : L.Nodup := S_A.sort_nodup (· ≤ ·)
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hle := List.pairwise_iff_getElem.mp h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq => absurd (List.Nodup.getElem_inj_iff h2 |>.mp heq) (Nat.ne_of_lt hij)
      omega)
  -- Define a_seq : ℕ → ℕ on 0..r+1
  let r := S_A.card
  let a : ℕ → ℕ := fun i =>
    if i = 0 then 0
    else if hi : i - 1 < L.length then L[i - 1]
    else n + 1
  have ha0 : a 0 = 0 := rfl
  have ha_succ : a (r + 1) = n + 1 := by
    simp [a, r, hL_len]
  have ha_mem : ∀ i, 1 ≤ i → i ≤ r → a i ∈ S_A := by
    intro i hi1 hir
    have hi' : i - 1 < L.length := by omega
    simp only [a, show i ≠ 0 by omega, ↓reduceIte, hi']
    rw [← Finset.mem_sort (r := (· ≤ ·))]
    exact List.getElem_mem hi'
  have ha_lt : ∀ i, i ≤ r → a i < a (i + 1) := by
    intro i hir
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hr0 : r = 0
      · simp [a, r, hr0, hL_len]
      · have h1 := ha_mem 1 (by omega) (by omega)
        simp only [S_A, Finset.mem_filter, Finset.mem_Icc] at h1
        rw [ha0]
        exact h1.1.1
    · by_cases hir_eq : i = r
      · subst hir_eq
        have hmem := ha_mem r (by omega) le_rfl
        simp only [S_A, Finset.mem_filter, Finset.mem_Icc] at hmem
        rw [ha_succ]
        omega
      · have h1 : i - 1 < L.length := by omega
        have h2 : i < L.length := by omega
        have hL_pair := List.pairwise_iff_getElem.mp hL_sorted (i - 1) i h1 h2 (by omega)
        simp only [a, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, Nat.add_sub_cancel, ↓reduceIte,
          h1, h2]
        exact hL_pair
  -- For each i < r + 1, define the gap set T i ⊆ S_C \ S_A
  let T : ℕ → Finset ℕ := fun i =>
    ((Finset.Icc 1 (a (i + 1) - a i - 1)).filter (fun b => b ∈ B)).image (fun b => a i + b)
  have hT_sub_Ioo : ∀ i, i ≤ r → ∀ x ∈ T i, a i < x ∧ x < a (i + 1) := by
    intro i hir x hx
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨b, ⟨⟨hb1, hb2⟩, _⟩, rfl⟩
    have hlt := ha_lt i hir
    omega
  have hT_sub_SC : ∀ i, i ≤ r → T i ⊆ S_C := by
    intro i hir x hx
    have hIoo := hT_sub_Ioo i hir x hx
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hx
    rcases hx with ⟨b, ⟨⟨hb1, hb2⟩, hbB⟩, rfl⟩
    simp only [S_C, Finset.mem_filter, Finset.mem_Icc]
    have ha_ge : 0 ≤ a i := Nat.zero_le _
    have ha_le : a (i + 1) ≤ n + 1 := by
      by_cases h : i = r
      · rw [h, ha_succ]
      · have hm := ha_mem (i + 1) (by omega) (by omega)
        simp only [S_A, Finset.mem_filter, Finset.mem_Icc] at hm
        omega
    refine ⟨⟨by omega, by omega⟩, a i, ?_, b, hbB, rfl⟩
    by_cases hi0 : i = 0
    · rw [hi0, ha0]; exact hA0
    · have hm := ha_mem i (by omega) hir
      simp only [S_A, Finset.mem_filter, Finset.mem_Icc] at hm
      exact hm.2
  have hT_disj_SA : ∀ i, i ≤ r → Disjoint (T i) S_A := by
    intro i hir
    rw [Finset.disjoint_left]
    intro x hxT hxSA
    have hIoo := hT_sub_Ioo i hir x hxT
    -- x ∈ S_A implies x = a j for some 1 ≤ j ≤ r, which contradicts a i < x < a (i + 1)
    have hxL : x ∈ L := (Finset.mem_sort (r := (· ≤ ·))).mpr hxSA
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hxL
    have hj_ge : 1 ≤ idx + 1 := by omega
    have hj_le : idx + 1 ≤ r := by omega
    have ha_eq : a (idx + 1) = L[idx] := by
      simp [a, hidx]
    rw [← ha_eq] at hIoo
    have hmono : ∀ u v, u < v → v ≤ r + 1 → a u < a v := by
      intro u v huv hv
      induction huv with
      | refl => exact ha_lt u (by omega)
      | @step m hm ih => exact lt_trans (ih (by omega)) (ha_lt m (by omega))
    rcases lt_trichotomy (idx + 1) i with h | h | h
    · exact absurd hIoo.1 (not_lt_of_gt (hmono (idx + 1) i h (by omega)))
    · rw [h] at hIoo; exact lt_irrefl _ hIoo.1
    · have : i + 1 ≤ idx + 1 := h
      rcases eq_or_lt_of_le this with h' | h'
      · rw [h'] at hIoo; exact lt_irrefl _ hIoo.2
      · exact absurd hIoo.2 (not_lt_of_gt (hmono (i + 1) (idx + 1) h' (by omega)))
  have hT_disj : (Finset.range (r + 1) : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hi_oo := hT_sub_Ioo i (by omega) x hxi
    have hj_oo := hT_sub_Ioo j (by omega) x hxj
    have hmono : ∀ u v, u ≤ v → v ≤ r + 1 → a u ≤ a v := by
      intro u v huv hv
      induction huv with
      | refl => exact le_rfl
      | @step m hm ih => exact le_trans (ih (by omega)) (le_of_lt (ha_lt m (by omega)))
    rcases lt_trichotomy i j with h | h | h
    · have := hmono (i + 1) j h (by omega); omega
    · exact hij h
    · have := hmono (j + 1) i h (by omega); omega
  let U := S_A ∪ (Finset.range (r + 1)).biUnion T
  have hU_sub : U ⊆ S_C := Finset.union_subset hSA_sub (Finset.biUnion_subset.mpr fun i hi =>
    hT_sub_SC i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have h_disj_SA_U : Disjoint S_A ((Finset.range (r + 1)).biUnion T) := by
    rw [Finset.disjoint_biUnion_right]
    intro i hi
    exact (hT_disj_SA i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
  have hcard_SC : S_C.card ≥ r + ∑ i ∈ Finset.range (r + 1), (T i).card := by
    calc S_C.card ≥ U.card := Finset.card_le_card hU_sub
      _ = S_A.card + ((Finset.range (r + 1)).biUnion T).card := Finset.card_union_of_disjoint h_disj_SA_U
      _ = r + ∑ i ∈ Finset.range (r + 1), (T i).card := by
          rw [Finset.card_biUnion hT_disj]
  have hT_card : ∀ i, i ≤ r → β * ((a (i + 1) - a i - 1 : ℕ) : ℝ) ≤ ((T i).card : ℝ) := by
    intro i hir
    have hcard_eq : (T i).card = ((Finset.Icc 1 (a (i + 1) - a i - 1)).filter (fun b => b ∈ B)).card :=
      Finset.card_image_of_injective _ (fun x y hxy => by omega)
    rw [hcard_eq]
    by_cases hgap : 1 ≤ a (i + 1) - a i - 1
    · exact hB _ hgap
    · have hg0 : a (i + 1) - a i - 1 = 0 := by omega
      simp [hg0]
  have hsum_gaps : ∑ i ∈ Finset.range (r + 1), (a (i + 1) - a i - 1 : ℕ) = n - r := by
    have h_step : ∀ i ∈ Finset.range (r + 1),
        ((a (i + 1) - a i - 1 : ℕ) : ℤ) = (a (i + 1) : ℤ) - (a i : ℤ) - 1 := by
      intro i hi
      have hlt := ha_lt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      omega
    have hr_le : r ≤ n := countPos_le A n
    zify [hr_le]
    calc ∑ i ∈ Finset.range (r + 1), ((a (i + 1) - a i - 1 : ℕ) : ℤ)
        = ∑ i ∈ Finset.range (r + 1), ((a (i + 1) : ℤ) - (a i : ℤ) - 1) :=
          Finset.sum_congr rfl h_step
      _ = (∑ i ∈ Finset.range (r + 1), ((a (i + 1) : ℤ) - (a i : ℤ))) - (r + 1 : ℤ) := by
          simp [Finset.sum_sub_distrib]
      _ = ((a (r + 1) : ℤ) - (a 0 : ℤ)) - (r + 1 : ℤ) := by
          rw [Finset.sum_range_sub (fun i => (a i : ℤ))]
      _ = (n : ℤ) - (r : ℤ) := by
          rw [ha_succ, ha0]
          push_cast
          ring
  have hSC_real : (r : ℝ) + β * ((n - r : ℕ) : ℝ) ≤ (S_C.card : ℝ) := by
    calc (r : ℝ) + β * ((n - r : ℕ) : ℝ)
        = (r : ℝ) + ∑ i ∈ Finset.range (r + 1), β * ((a (i + 1) - a i - 1 : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, hsum_gaps]
      _ ≤ (r : ℝ) + ∑ i ∈ Finset.range (r + 1), ((T i).card : ℝ) := by
          gcongr with i hi
          exact hT_card i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ ≤ (S_C.card : ℝ) := by exact_mod_cast hcard_SC
  have hr_le : r ≤ n := countPos_le A n
  have h_sub_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := Nat.cast_sub hr_le
  have hr_ge : α * (n : ℝ) ≤ (r : ℝ) := hA n hn
  calc (α + β - α * β) * (n : ℝ)
      = (1 - β) * (α * (n : ℝ)) + β * (n : ℝ) := by ring
    _ ≤ (1 - β) * (r : ℝ) + β * (n : ℝ) := by
        have : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
        gcongr
    _ = (r : ℝ) + β * ((n : ℝ) - (r : ℝ)) := by ring
    _ = (r : ℝ) + β * ((n - r : ℕ) : ℝ) := by rw [← h_sub_cast]
    _ ≤ (S_C.card : ℝ) := hSC_real

lemma schnirelmann_half {C : Set ℕ} (hC0 : 0 ∈ C)
    (hC : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / 2 < (countPos C n : ℝ)) :
    ∀ n : ℕ, n ∈ SetAdd C C := by
  classical
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, hC0, 0, hC0, rfl⟩
  · let S : Finset ℕ := (Finset.Icc 0 n).filter (fun k => k ∈ C)
    let T : Finset ℕ := S.image (fun c => n - c)
    have hS_sub : S ⊆ Finset.Icc 0 n := Finset.filter_subset _ _
    have hT_sub : T ⊆ Finset.Icc 0 n := by
      intro y hy
      simp only [T, Finset.mem_image] at hy
      rcases hy with ⟨c, hc, rfl⟩
      have hc_le : c ≤ n := (Finset.mem_Icc.mp (hS_sub hc)).2
      simp only [Finset.mem_Icc, zero_le, tsub_le_iff_right, true_and]
      omega
    have hS_inj : Set.InjOn (fun c => n - c) S := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx_le : x ≤ n := (Finset.mem_Icc.mp (hS_sub hx)).2
      have hy_le : y ≤ n := (Finset.mem_Icc.mp (hS_sub hy)).2
      omega
    have hT_card : T.card = S.card := Finset.card_image_of_injOn hS_inj
    have hS_eq : S = insert 0 ((Finset.Icc 1 n).filter (fun k => k ∈ C)) := by
      ext x
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨_, hx2⟩, hxC⟩
        rcases Nat.eq_zero_or_pos x with rfl | hxpos
        · left; rfl
        · right; exact ⟨⟨hxpos, hx2⟩, hxC⟩
      · rintro (rfl | ⟨⟨_, hx2⟩, hxC⟩)
        · exact ⟨⟨le_rfl, Nat.zero_le _⟩, hC0⟩
        · exact ⟨⟨Nat.zero_le _, hx2⟩, hxC⟩
    have h0_notin : (0 : ℕ) ∉ (Finset.Icc 1 n).filter (fun k => k ∈ C) := by
      simp
    have hS_card : (S.card : ℝ) = 1 + (countPos C n : ℝ) := by
      rw [hS_eq, Finset.card_insert_of_notMem h0_notin]
      simp [countPos]
      ring
    have h_gt : (n : ℝ) + 1 < (S.card : ℝ) + (T.card : ℝ) := by
      have := hC n hn
      linarith [show (T.card : ℝ) = (S.card : ℝ) from by exact_mod_cast hT_card]
    have h_gt_nat : (Finset.Icc 0 n).card < S.card + T.card := by
      have : (Finset.Icc 0 n).card = n + 1 := by simp
      rw [this]
      exact_mod_cast h_gt
    have hinter : (S ∩ T).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hempty
      have hunion := Finset.card_le_card (Finset.union_subset hS_sub hT_sub)
      rw [Finset.card_union_of_disjoint hdisj] at hunion
      omega
    obtain ⟨c1, hc1⟩ := hinter
    have hc1S : c1 ∈ S := (Finset.mem_inter.mp hc1).1
    have hc1T : c1 ∈ T := (Finset.mem_inter.mp hc1).2
    simp only [T, Finset.mem_image] at hc1T
    rcases hc1T with ⟨c2, hc2S, hc2_eq⟩
    have hc2_le : c2 ≤ n := (Finset.mem_Icc.mp (hS_sub hc2S)).2
    have hc1C : c1 ∈ C := (Finset.mem_filter.mp hc1S).2
    have hc2C : c2 ∈ C := (Finset.mem_filter.mp hc2S).2
    exact ⟨c1, hc1C, c2, hc2C, by omega⟩

lemma iterAdd_density {A : Set ℕ} {α : ℝ} (hA : HasPosDensity A α) :
    ∀ m : ℕ, 1 ≤ m → HasPosDensity (iterAdd A m) (1 - (1 - α) ^ m) := by
  intro m hm
  rcases hA with ⟨hA0, hα0, hα1, hAd⟩
  induction m, hm using Nat.le_induction with
  | base =>
    simpa [iterAdd, SetAdd] using
      ⟨hA0, hα0, hα1, fun n hn => by simpa using hAd n hn⟩
  | succ k hk ih =>
    rcases ih with ⟨hk0, hkα0, hkα1, hkd⟩
    refine ⟨zero_mem_iterAdd hA0 (k + 1), ?_, ?_, ?_⟩
    · have : (1 - α) ^ (k + 1) < 1 := by
        have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
        have h2 : 1 - α < 1 := sub_lt_self 1 hα0
        exact pow_lt_one₀ h1 h2 (Nat.succ_ne_zero k)
      linarith
    · have : 0 ≤ (1 - α) ^ (k + 1) := pow_nonneg (sub_nonneg.mpr hα1) _
      linarith
    · intro n hn
      have h_ineq := schnirelmann_ineq hk0 hA0 (le_of_lt hkα0) hkα1 (le_of_lt hα0) hα1 hkd hAd n hn
      have h_eq : (1 - (1 - α) ^ k) + α - (1 - (1 - α) ^ k) * α = 1 - (1 - α) ^ (k + 1) := by
        ring
      rwa [h_eq] at h_ineq

lemma hasPosDensity_of_asymptotic {A : Set ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : 1 ≤ N0)
    (hA : ∀ n : ℕ, N0 ≤ n → c * (n : ℝ) ≤ (countPos A n : ℝ)) :
    HasPosDensity A (min (min c (1 / (N0 : ℝ))) 1) := by
  let α := min (min c (1 / (N0 : ℝ))) 1
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0
  refine ⟨h0, lt_min (lt_min hc (one_div_pos.mpr hN0_pos)) one_pos, min_le_right _ _, ?_⟩
  intro n hn
  by_cases hn_ge : N0 ≤ n
  · calc α * (n : ℝ) ≤ c * (n : ℝ) := by
          gcongr
          exact le_trans (min_le_left _ _) (min_le_left _ _)
      _ ≤ (countPos A n : ℝ) := hA n hn_ge
  · have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 n).filter (fun k => k ∈ A) := by
      simp [hn, h1]
    have hcount_ge1 : (1 : ℝ) ≤ (countPos A n : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hn_le : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hn_ge)
    calc α * (n : ℝ) ≤ (1 / (N0 : ℝ)) * (n : ℝ) := by
          gcongr
          exact le_trans (min_le_left _ _) (min_le_right _ _)
      _ ≤ (1 / (N0 : ℝ)) * (N0 : ℝ) := by gcongr
      _ = 1 := by field_simp
      _ ≤ (countPos A n : ℝ) := hcount_ge1

theorem schnirelmann_basis {A : Set ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : 1 ≤ N0)
    (hA : ∀ n : ℕ, N0 ≤ n → c * (n : ℝ) ≤ (countPos A n : ℝ)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, n ∈ iterAdd A M := by
  obtain ⟨hA0, hα0, hα1, hAd⟩ := hasPosDensity_of_asymptotic h0 h1 hc hN0 hA
  set α := min (min c (1 / (N0 : ℝ))) 1
  have h_lt : 1 - α < 1 := sub_lt_self 1 hα0
  have h_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) h_lt
  let m' := max m 1
  have hm'_ge1 : 1 ≤ m' := le_max_right _ _
  have hm' : (1 - α) ^ m' < 1 / 2 := by
    calc (1 - α) ^ m' ≤ (1 - α) ^ m :=
          pow_le_pow_of_le_one h_nn (le_of_lt h_lt) (le_max_left _ _)
      _ < 1 / 2 := hm
  have hd := iterAdd_density ⟨hA0, hα0, hα1, hAd⟩ m' hm'_ge1
  refine ⟨2 * m', by omega, fun n => ?_⟩
  have h_all : n ∈ SetAdd (iterAdd A m') (iterAdd A m') := by
    refine schnirelmann_half (zero_mem_iterAdd hA0 m') ?_ n
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have := hd.2.2.2 k hk
    nlinarith
  simpa [two_mul] using iterAdd_add m' m' h_all

/-! ## Part 1b: Exponential Sums, Box-Convolution Reduction, and Weyl-van der Corput -/

noncomputable def e (θ : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

lemma norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

lemma e_sub (a b : ℝ) : e (a - b) = e a * star (e b) := by
  unfold e
  have hstar : star (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ))) =
      Complex.exp (- (2 * Real.pi * Complex.I * (b : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast; ring

lemma e_neg (a : ℝ) : e (-a) = star (e a) := by
  have := e_sub 0 a
  simpa [e] using this

lemma e_int_add (a : ℝ) (m : ℤ) : e (a + m) = e a := by
  rw [e_add]
  have hm : e (m : ℝ) = 1 := by
    unfold e
    rw [show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hm, mul_one]

lemma e_periodic (a : ℝ) : e (a + 1) = e a := by
  simpa using e_int_add a 1

noncomputable def expSum (l : ℝ) (P : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ Finset.Icc 1 P, e (t * (x : ℝ) ^ l)

lemma expSum_neg (l : ℝ) (P : ℕ) (t : ℝ) : expSum l P (-t) = star (expSum l P t) := by
  simp only [expSum, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [neg_mul, e_neg]

lemma norm_expSum_neg (l : ℝ) (P : ℕ) (t : ℝ) : ‖expSum l P (-t)‖ = ‖expSum l P t‖ := by
  rw [expSum_neg, norm_star]

lemma expSum_continuous (l : ℝ) (P : ℕ) : Continuous (expSum l P) := by
  unfold expSum e
  fun_prop

lemma fejer_kernel_lower_bound {a u : ℝ} (ha : 0 < a) (hau : |2 * Real.pi * a * u| ≤ Real.pi / 4) :
    a ≤ ‖∫ s in (-a)..a, e (s * u)‖ := by
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, e, Complex.ofReal_zero, Complex.exp_zero]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul,
      Complex.norm_mul, Complex.norm_real, norm_one, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  · have hderiv : ∀ s ∈ Set.uIcc (-a) a,
        HasDerivAt (fun x : ℝ => e (x * u) / (2 * Real.pi * Complex.I * (u : ℂ))) (e (s * u)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * ((x * u : ℝ) : ℂ))
          (2 * Real.pi * Complex.I * (u : ℂ)) s := by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * (u : ℂ)) (u : ℂ) s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (u : ℂ)
        simpa [mul_assoc] using hlin.const_mul (2 * Real.pi * Complex.I)
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * (u : ℂ))
      have hne : (2 * Real.pi * Complex.I * (u : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hu]
      simpa [e, mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun s : ℝ => e (s * u)) MeasureTheory.volume (-a) a :=
      (by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * u))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    set θ := 2 * Real.pi * a * u
    have hdiff : e (a * u) - e (-a * u) = 2 * Complex.I * (Real.sin θ : ℂ) := by
      unfold e
      have heq1 : (2 * Real.pi * Complex.I * ((a * u : ℝ) : ℂ)) = (θ : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      have heq2 : (2 * Real.pi * Complex.I * ((-a * u : ℝ) : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [heq1, heq2, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    rw [← sub_div, hdiff, norm_div]
    have hnum : ‖2 * Complex.I * (Real.sin θ : ℂ)‖ = 2 * |Real.sin θ| := by
      rw [norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    have hden : ‖2 * Real.pi * Complex.I * (u : ℂ)‖ = 2 * Real.pi * |u| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hnum, hden]
    -- Show |sin θ| ≥ |θ| / 2 for |θ| ≤ π / 4
    have hau' : |θ| ≤ Real.pi / 4 := hau
    have hsin_lower : |θ| / 2 ≤ |Real.sin θ| := by
      have h_abs_sin : |Real.sin θ| = Real.sin |θ| := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
              (by linarith [abs_of_nonneg h, hau', Real.pi_pos]))]
        · rw [abs_of_nonpos h, ← abs_neg (Real.sin θ), ← Real.sin_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h)
              (by linarith [abs_of_nonpos h, hau', Real.pi_pos]))]
      rw [h_abs_sin]
      have h_int : Real.sin |θ| = ∫ x in (0 : ℝ)..|θ|, Real.cos x := by
        have hfc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 |θ|)
        rw [hfc, Real.sin_zero, sub_zero]
      rw [h_int]
      have h_mono : ∀ x ∈ Set.Icc (0 : ℝ) |θ|, (1 / 2 : ℝ) ≤ Real.cos x := by
        intro x hx
        have hx_le : x ≤ Real.pi / 4 := hx.2.trans hau'
        have hcos_anti : Real.cos (Real.pi / 4) ≤ Real.cos x :=
          Real.strictAntiOn_cos.antitoneOn ⟨hx.1, by linarith [Real.pi_pos]⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le
        have hcos_val : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 4) := by
          rw [Real.cos_pi_div_four]
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact hcos_val.trans hcos_anti
      have h_lb := intervalIntegral.integral_mono_on (abs_nonneg θ)
        (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 |θ|)
        (Real.continuous_cos.intervalIntegrable 0 |θ|) h_mono
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_lb
      linarith
    have hden_pos : 0 < 2 * Real.pi * |u| := by positivity
    rw [le_div_iff₀ hden_pos]
    have hθ_abs : |θ| = 2 * Real.pi * a * |u| := by
      simp only [θ, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]

lemma box_convolution_bound (l : ℝ) (P h : ℕ) (hh : 1 ≤ h) :
    (((Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 P)) ×ˢ
        (Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 P))).filter
        (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))).card ≤
      16 * (h : ℝ) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
  set S_P := Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 P)
  set F := (S_P ×ˢ S_P).filter
    (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))
  let a : ℝ := 1 / (8 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have ha_pos : 0 < a := by positivity
  -- Expand ‖expSum l P (s - t)‖^(2h) = ∑_{x, y ∈ S_P} e(s * (sx - sy)) * e(-t * (sx - sy))
  let sx : (Fin h → ℕ) → ℝ := fun x => ∑ i, ((x i : ℕ) : ℝ) ^ l
  have hexpand : ∀ ξ : ℝ, (‖expSum l P ξ‖ ^ (2 * h) : ℂ) =
      ∑ x ∈ S_P, ∑ y ∈ S_P, e (ξ * (sx x - sx y)) := by
    intro ξ
    have hnorm_sq : ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) = expSum l P ξ * star (expSum l P ξ) := by
      change ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) = expSum l P ξ * starRingEnd ℂ (expSum l P ξ)
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hpow : (‖expSum l P ξ‖ ^ (2 * h) : ℂ) = (expSum l P ξ) ^ h * (star (expSum l P ξ)) ^ h := by
      calc (‖expSum l P ξ‖ ^ (2 * h) : ℂ)
          = ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) ^ h := by push_cast; rw [← pow_mul, mul_comm 2 h]
        _ = (expSum l P ξ * star (expSum l P ξ)) ^ h := by rw [hnorm_sq]
        _ = (expSum l P ξ) ^ h * (star (expSum l P ξ)) ^ h := mul_pow _ _ _
    rw [hpow]
    have hsum1 : (expSum l P ξ) ^ h = ∑ x ∈ S_P, e (ξ * sx x) := by
      unfold expSum
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [sx, Finset.mul_sum]
      clear hpow hnorm_sq
      induction (Finset.univ : Finset (Fin h)) using Finset.induction with
      | empty => simp [e]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, e_add, ih]
    have hsum2 : (star (expSum l P ξ)) ^ h = ∑ y ∈ S_P, star (e (ξ * sx y)) := by
      rw [← star_pow, hsum1, star_sum]
    rw [hsum1, hsum2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_sub, e_sub]
  -- Integrate over s in (-a)..a and t in (-a)..a
  have hint_t : ∀ s : ℝ, IntervalIntegrable (fun t : ℝ => ‖expSum l P (s - t)‖ ^ (2 * h))
      MeasureTheory.volume (-a) a := fun s =>
    (((expSum_continuous l P).comp (continuous_const.sub continuous_id)).norm.pow (2 * h)).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun s : ℝ => ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h)) MeasureTheory.volume (-a) a := by
    have hcont : Continuous (fun s : ℝ => ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-a) a
      exact (((expSum_continuous l P).comp (continuous_fst.sub continuous_snd)).norm.pow (2 * h))
    exact hcont.intervalIntegrable _ _
  -- Upper bound on double integral: 2 * a * ∫_{-1/2}^{1/2} ‖expSum‖^(2h)
  have h_upper : ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) ≤
      (2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have h_inner : ∀ s ∈ Set.Icc (-a) a,
        ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) ≤
          ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
      intro s hs
      have h_sub_eq : ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) =
          ∫ ξ in (s - a)..(s + a), ‖expSum l P ξ‖ ^ (2 * h) := by
        have := intervalIntegral.integral_comp_sub_left (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) s
          (a := -a) (b := a)
        simpa [sub_neg_eq_add] using this
      rw [h_sub_eq]
      have h2a_le : 2 * a ≤ 1 / 2 := by
        simp only [a]
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have h8h : (4 : ℝ) ≤ 8 * (h : ℝ) := by linarith
        have : 2 * (1 / (8 * (h : ℝ))) = 1 / (4 * (h : ℝ)) := by ring
        rw [this, one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      have hsa_ge : (-1 / 2 : ℝ) ≤ s - a := by linarith [hs.1]
      have hsa_le : s + a ≤ 1 / 2 := by linarith [hs.2]
      have hcont_pow : Continuous (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) :=
        ((expSum_continuous l P).norm.pow (2 * h))
      have hint1 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) MeasureTheory.volume (-1/2) (s - a) :=
        hcont_pow.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) MeasureTheory.volume (s - a) (s + a) :=
        hcont_pow.intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) MeasureTheory.volume (s + a) (1/2) :=
        hcont_pow.intervalIntegrable _ _
      have hnn1 : 0 ≤ ∫ ξ in (-1 / 2 : ℝ)..(s - a), ‖expSum l P ξ‖ ^ (2 * h) :=
        intervalIntegral.integral_nonneg hsa_ge (fun _ _ => by positivity)
      have hnn3 : 0 ≤ ∫ ξ in (s + a)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
        intervalIntegral.integral_nonneg hsa_le (fun _ _ => by positivity)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3).symm
      linarith
    have h_const_int := intervalIntegral.integral_mono_on (by linarith : -a ≤ a) hint_s
      (continuous_const.intervalIntegrable (-a) a) h_inner
    simpa [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul] using h_const_int
  -- Lower bound on double integral via complex expansion
  have h_lower : a ^ 2 * (F.card : ℝ) ≤
      ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) := by
    have h_eq_re : ((∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
        ∑ x ∈ S_P, ∑ y ∈ S_P,
          (∫ s in (-a)..a, e (s * (sx x - sx y))) * (∫ t in (-a)..a, e (-t * (sx x - sx y))) := by
      have h_int_complex :
          ((∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
          ∫ s in (-a)..a, ∫ t in (-a)..a, ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        congr 1; ext s
        rw [← intervalIntegral.integral_ofReal]
      rw [h_int_complex]
      have h_swap : ∀ s : ℝ, ∫ t in (-a)..a, ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
          ∑ x ∈ S_P, ∑ y ∈ S_P, e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y)) := by
        intro s
        have hfun : (fun t : ℝ => ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ)) =
            (fun t : ℝ => ∑ x ∈ S_P, ∑ y ∈ S_P, e (s * (sx x - sx y)) * e (-t * (sx x - sx y))) := by
          ext t
          have h1 := hexpand (s - t)
          push_cast at h1 ⊢
          rw [h1]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [sub_eq_add_neg, add_mul, e_add]
        rw [hfun, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun x _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine Finset.sum_congr rfl fun y _ => ?_
            exact intervalIntegral.integral_const_mul _ _
          · intro y _
            exact ((by unfold e; fun_prop : Continuous (fun t : ℝ => e (s * (sx x - sx y)) * e (-t * (sx x - sx y))))).intervalIntegrable _ _
        · intro x _
          exact (continuous_finsetSum _ fun y _ =>
            (by unfold e; fun_prop : Continuous (fun t : ℝ => e (s * (sx x - sx y)) * e (-t * (sx x - sx y))))).intervalIntegrable _ _
      simp_rw [h_swap]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun y _ => ?_
          exact intervalIntegral.integral_mul_const _ _
        · intro y _
          exact ((by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y))))).intervalIntegrable _ _
      · intro x _
        exact (continuous_finsetSum _ fun y _ =>
          (by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y))))).intervalIntegrable _ _
    have h_term : ∀ u : ℝ,
        (∫ s in (-a)..a, e (s * u)) * (∫ t in (-a)..a, e (-t * u)) =
          ((‖∫ s in (-a)..a, e (s * u)‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      have hconj : ∫ t in (-a)..a, e (-t * u) = starRingEnd ℂ (∫ s in (-a)..a, e (s * u)) := by
        have h1 : (fun t : ℝ => e (-t * u)) = (fun t : ℝ => Complex.conjCLE (e (t * u))) := by
          ext t; rw [neg_mul, e_neg]; rfl
        rw [h1]
        exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
          ((by unfold e; fun_prop : Continuous (fun t : ℝ => e (t * u))).intervalIntegrable _ _)
      rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h_real_eq : ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) =
        ∑ x ∈ S_P, ∑ y ∈ S_P, ‖∫ s in (-a)..a, e (s * (sx x - sx y))‖ ^ 2 := by
      have := congr_arg Complex.re h_eq_re
      simp only [Complex.ofReal_re] at this
      rw [this]
      simp_rw [h_term, Complex.re_sum, Complex.ofReal_re]
    rw [h_real_eq, ← Finset.sum_product']
    have hF_sub : F ⊆ S_P ×ˢ S_P := Finset.filter_subset _ _
    calc a ^ 2 * (F.card : ℝ)
        = ∑ _xy ∈ F, a ^ 2 := by simp [mul_comm]
      _ ≤ ∑ xy ∈ F, ‖∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2))‖ ^ 2 := by
          gcongr with xy hxy
          have hbound : |sx xy.1 - sx xy.2| ≤ (h : ℝ) := (Finset.mem_filter.mp hxy).2
          have hau : |2 * Real.pi * a * (sx xy.1 - sx xy.2)| ≤ Real.pi / 4 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos Real.pi_pos, abs_of_pos ha_pos]
            have h1 : 2 * Real.pi * a = Real.pi / (4 * (h : ℝ)) := by
              simp only [a]; field_simp; ring
            rw [h1]
            calc (Real.pi / (4 * (h : ℝ))) * |sx xy.1 - sx xy.2|
                ≤ (Real.pi / (4 * (h : ℝ))) * (h : ℝ) := by gcongr
              _ = Real.pi / 4 := by field_simp
          have hfejer := fejer_kernel_lower_bound ha_pos hau
          nlinarith [norm_nonneg (∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2)))]
      _ ≤ ∑ xy ∈ S_P ×ˢ S_P, ‖∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => sq_nonneg _)
  -- Combine h_lower and h_upper
  have h_comb : a ^ 2 * (F.card : ℝ) ≤
      (2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
    h_lower.trans h_upper
  have h16 : (16 * (h : ℝ)) * a ^ 2 = 2 * a := by
    simp only [a]; field_simp; ring
  have h_div : (F.card : ℝ) ≤ (2 / a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    rw [← le_div_iff₀' (by positivity : 0 < a ^ 2)] at h_comb
    calc (F.card : ℝ) ≤ ((2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) / a ^ 2 := h_comb
      _ = (2 / a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
          field_simp
  have h2a : 2 / a = 16 * (h : ℝ) := by simp only [a]; field_simp; ring
  rwa [h2a] at h_div

lemma iterAdd_mul {A : Set ℕ} (h : ℕ) : ∀ m : ℕ, iterAdd (iterAdd A h) m ⊆ iterAdd A (m * h)
  | 0 => by simp [iterAdd]
  | m + 1 => by
    rintro n ⟨a, ha, b, hb, rfl⟩
    have ha' := iterAdd_mul h m ha
    have h_eq : m * h + h = (m + 1) * h := by ring
    rw [← h_eq]
    exact iterAdd_add (m * h) h ⟨a, ha', b, hb, rfl⟩

def floorPowSet (l : ℝ) : Set ℕ := {m | ∃ x : ℕ, m = Nat.floor ((x : ℝ) ^ l)}

lemma zero_mem_floorPowSet {l : ℝ} (hl : 1 < l) : 0 ∈ floorPowSet l :=
  ⟨0, by simp [Real.zero_rpow (by linarith : l ≠ 0)]⟩

lemma one_mem_floorPowSet (l : ℝ) : 1 ∈ floorPowSet l :=
  ⟨1, by simp⟩

lemma boundedGaps_of_meanValue {l : ℝ} (hl : 1 < l) {h : ℕ} (hh : 1 ≤ h)
    {C : ℝ} (hC : 0 < C) {P0 : ℕ}
    (hmean : ∀ P : ℕ, P0 ≤ P →
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤ C * (P : ℝ) ^ (2 * h - l)) :
    ∃ d : ℕ, BoundedGaps (W l d) := by
  let A := floorPowSet l
  have hA0 : 0 ∈ A := zero_mem_floorPowSet hl
  have hA1 : 1 ∈ A := one_mem_floorPowSet l
  let B := iterAdd A h
  have hB0 : 0 ∈ B := zero_mem_iterAdd hA0 h
  have hB1 : 1 ∈ B := by
    rw [mem_iterAdd_iff_sum]
    refine ⟨fun i => if i = ⟨0, hh⟩ then 1 else 0, fun i => by dsimp only; split_ifs <;> assumption, ?_⟩
    simp [Finset.sum_ite_eq']
  have hl_pos : 0 < l := by linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  -- Choose X0 large enough
  let X0_real : ℝ := (h : ℝ) * ((max (max P0 1 : ℝ) 2) ^ l)
  obtain ⟨X0, hX0⟩ := exists_nat_gt (max X0_real 1)
  have hX0_ge1 : 1 ≤ X0 := by
    have : (1 : ℝ) < X0 := (le_max_right _ _).trans_lt hX0
    exact_mod_cast this.le
  let c_dens : ℝ := (2 : ℝ) ^ (-l) / ((h : ℝ) * (16 * (h : ℝ) * C))
  have hc_dens : 0 < c_dens := by positivity
  have h_dens : ∀ X : ℕ, X0 ≤ X → c_dens * (X : ℝ) ≤ (countPos B X : ℝ) := by
    intro X hX
    have hX_gt : X0_real < (X : ℝ) := by
      have h1 : X0_real ≤ max X0_real 1 := le_max_left _ _
      have h2 : (X0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    let P_real : ℝ := ((X : ℝ) / (h : ℝ)) ^ (1 / l)
    have hP_real_ge2 : 2 ≤ P_real := by
      have h_pow : (2 : ℝ) ^ l ≤ (X : ℝ) / (h : ℝ) := by
        have h_le : (2 : ℝ) ≤ max (max (P0 : ℝ) 1) 2 := le_max_right _ _
        have h_le_pow : (2 : ℝ) ^ l ≤ (max (max (P0 : ℝ) 1) 2) ^ l :=
          Real.rpow_le_rpow (by norm_num) h_le hl_pos.le
        have h1 : (max (max (P0 : ℝ) 1) 2) ^ l < (X : ℝ) / (h : ℝ) := by
          rw [lt_div_iff₀ hh_pos]
          linarith [show X0_real = (h : ℝ) * (max (max (P0 : ℝ) 1) 2) ^ l from rfl]
        exact h_le_pow.trans h1.le
      have := Real.rpow_le_rpow (by positivity) h_pow (one_div_pos.mpr hl_pos).le
      rwa [← Real.rpow_mul (by norm_num), mul_one_div_cancel hl_pos.ne', Real.rpow_one] at this
    have hP_real_geP0 : (max (P0 : ℝ) 1) ≤ P_real := by
      have h_pow : (max (P0 : ℝ) 1) ^ l ≤ (X : ℝ) / (h : ℝ) := by
        have h_le : max (P0 : ℝ) 1 ≤ max (max (P0 : ℝ) 1) 2 := le_max_left _ _
        have h_le_pow : (max (P0 : ℝ) 1) ^ l ≤ (max (max (P0 : ℝ) 1) 2) ^ l :=
          Real.rpow_le_rpow (by positivity) h_le hl_pos.le
        have h1 : (max (max (P0 : ℝ) 1) 2) ^ l < (X : ℝ) / (h : ℝ) := by
          rw [lt_div_iff₀ hh_pos]
          linarith [show X0_real = (h : ℝ) * (max (max (P0 : ℝ) 1) 2) ^ l from rfl]
        exact h_le_pow.trans h1.le
      have := Real.rpow_le_rpow (by positivity) h_pow (one_div_pos.mpr hl_pos).le
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hl_pos.ne', Real.rpow_one] at this
    let P := Nat.floor P_real
    have hP_ge1 : 1 ≤ P := by
      rw [Nat.le_floor_iff (by positivity)]
      norm_num
      linarith
    have hP_geP0 : P0 ≤ P := by
      rw [Nat.le_floor_iff (by positivity)]
      exact (le_max_left _ _).trans hP_real_geP0
    have hP_ge_half : P_real / 2 ≤ (P : ℝ) := by
      have hlt : P_real - 1 < (P : ℝ) := Nat.sub_one_lt_floor P_real
      linarith
    have hP_le : (P : ℝ) ≤ P_real := Nat.floor_le (by positivity)
    -- Map S_P into B_X
    let S_P := Fintype.piFinset (fun _ : Fin h => Finset.Icc 1 P)
    let B_X := (Finset.Icc 1 X).filter (fun n => n ∈ B)
    let s : (Fin h → ℕ) → ℕ := fun x => ∑ i, Nat.floor (((x i : ℕ) : ℝ) ^ l)
    have hs_mem : ∀ x ∈ S_P, s x ∈ B_X := by
      intro x hx
      have hx_bounds : ∀ i, 1 ≤ x i ∧ x i ≤ P := fun i =>
        Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
      simp only [B_X, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hi0 := hx_bounds ⟨0, hh⟩
        have h1 : (1 : ℝ) ≤ ((x ⟨0, hh⟩ : ℕ) : ℝ) ^ l :=
          Real.one_le_rpow (by exact_mod_cast hi0.1) hl_pos.le
        have hf1 : 1 ≤ Nat.floor (((x ⟨0, hh⟩ : ℕ) : ℝ) ^ l) :=
          Nat.le_floor (by exact_mod_cast h1)
        exact le_trans hf1 (Finset.single_le_sum (f := fun i => Nat.floor (((x i : ℕ) : ℝ) ^ l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, hh⟩ : Fin h)))
      · have hle_real : ((s x : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast [s]
          calc ∑ i : Fin h, (Nat.floor (((x i : ℕ) : ℝ) ^ l) : ℝ)
              ≤ ∑ i : Fin h, ((x i : ℕ) : ℝ) ^ l := by
                gcongr with i
                exact Nat.floor_le (by positivity)
            _ ≤ ∑ _i : Fin h, (P : ℝ) ^ l := by
                gcongr with i
                exact_mod_cast (hx_bounds i).2
            _ = (h : ℝ) * (P : ℝ) ^ l := by simp
            _ ≤ (h : ℝ) * P_real ^ l := by gcongr
            _ = (X : ℝ) := by
                have : P_real ^ l = (X : ℝ) / (h : ℝ) := by
                  simp only [P_real]
                  rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hl_pos.ne', Real.rpow_one]
                rw [this]; field_simp
        exact_mod_cast hle_real
      · rw [mem_iterAdd_iff_sum]
        exact ⟨fun i => Nat.floor (((x i : ℕ) : ℝ) ^ l), fun i => ⟨x i, rfl⟩, rfl⟩
    let r : ℕ → ℕ := fun n => (S_P.filter (fun x => s x = n)).card
    have hsum_r : (S_P.card : ℝ) = ∑ n ∈ B_X, (r n : ℝ) := by
      have hnat := Finset.card_eq_sum_card_fiberwise (f := s) (s := S_P) (t := B_X) hs_mem
      exact_mod_cast hnat
    have hcs : (S_P.card : ℝ) ^ 2 ≤ (B_X.card : ℝ) * ∑ n ∈ B_X, (r n : ℝ) ^ 2 := by
      rw [hsum_r]
      have := Finset.sum_mul_sq_le_sq_mul_sq B_X (fun _ => (1 : ℝ)) (fun n => (r n : ℝ))
      simpa using this
    -- Compare ∑ r(n)^2 with F.card from box_convolution_bound
    let F := (S_P ×ˢ S_P).filter
      (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))
    let fiberProd : ℕ → Finset ((Fin h → ℕ) × (Fin h → ℕ)) := fun n =>
      (S_P.filter (fun x => s x = n)) ×ˢ (S_P.filter (fun y => s y = n))
    have hfiber_sub : ∀ n ∈ B_X, fiberProd n ⊆ F := by
      intro n _ xy hxy
      simp only [fiberProd, Finset.mem_product, Finset.mem_filter] at hxy
      rcases hxy with ⟨⟨hxSP, hxs⟩, ⟨hySP, hys⟩⟩
      simp only [F, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨hxSP, hySP⟩, ?_⟩
      have hbx : (n : ℝ) ≤ ∑ i, ((xy.1 i : ℕ) : ℝ) ^ l ∧
          ∑ i, ((xy.1 i : ℕ) : ℝ) ^ l < (n : ℝ) + (h : ℝ) := by
        have h1 : ∀ i, (Nat.floor (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) ≤ ((xy.1 i : ℕ) : ℝ) ^ l :=
          fun i => Nat.floor_le (by positivity)
        have h2 : ∀ i, ((xy.1 i : ℕ) : ℝ) ^ l < (Nat.floor (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
          fun i => Nat.lt_floor_add_one _
        have hsx_r : (n : ℝ) = ∑ i, (Nat.floor (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) := by
          exact_mod_cast hxs.symm
        constructor
        · rw [hsx_r]; exact Finset.sum_le_sum fun i _ => h1 i
        · have hlt : ∑ i : Fin h, ((xy.1 i : ℕ) : ℝ) ^ l <
              ∑ i : Fin h, ((Nat.floor (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, Finset.mem_univ _⟩ (fun i _ => h2 i)
          simpa [Finset.sum_add_distrib, ← hsx_r] using hlt
      have hby : (n : ℝ) ≤ ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l ∧
          ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l < (n : ℝ) + (h : ℝ) := by
        have h1 : ∀ i, (Nat.floor (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) ≤ ((xy.2 i : ℕ) : ℝ) ^ l :=
          fun i => Nat.floor_le (by positivity)
        have h2 : ∀ i, ((xy.2 i : ℕ) : ℝ) ^ l < (Nat.floor (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
          fun i => Nat.lt_floor_add_one _
        have hsy_r : (n : ℝ) = ∑ i, (Nat.floor (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) := by
          exact_mod_cast hys.symm
        constructor
        · rw [hsy_r]; exact Finset.sum_le_sum fun i _ => h1 i
        · have hlt : ∑ i : Fin h, ((xy.2 i : ℕ) : ℝ) ^ l <
              ∑ i : Fin h, ((Nat.floor (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, Finset.mem_univ _⟩ (fun i _ => h2 i)
          simpa [Finset.sum_add_distrib, ← hsy_r] using hlt
      rw [abs_le]
      constructor <;> linarith
    have hfiber_disj : (B_X : Set ℕ).PairwiseDisjoint fiberProd := by
      intro m _ n _ hmn
      change Disjoint (fiberProd m) (fiberProd n)
      rw [Finset.disjoint_left]
      intro xy hxm hxn
      simp only [fiberProd, Finset.mem_product, Finset.mem_filter] at hxm hxn
      exact hmn (hxm.1.2.symm.trans hxn.1.2)
    have hsum_r2_le : ∑ n ∈ B_X, (r n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
      have h_nat : ∑ n ∈ B_X, r n ^ 2 ≤ F.card := by
        calc ∑ n ∈ B_X, r n ^ 2
            = ∑ n ∈ B_X, (fiberProd n).card := by
              refine Finset.sum_congr rfl fun n _ => ?_
              simp [fiberProd, r, sq]
          _ = (B_X.biUnion fiberProd).card := (Finset.card_biUnion hfiber_disj).symm
          _ ≤ F.card := Finset.card_le_card (Finset.biUnion_subset.mpr hfiber_sub)
      exact_mod_cast h_nat
    have hF_le : (F.card : ℝ) ≤ 16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l) := by
      calc (F.card : ℝ)
          ≤ 16 * (h : ℝ) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
            box_convolution_bound l P h hh
        _ ≤ 16 * (h : ℝ) * (C * (P : ℝ) ^ (2 * h - l)) := by
            gcongr; exact hmean P hP_geP0
        _ = 16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l) := by ring
    have hSP_card : (S_P.card : ℝ) ^ 2 = (P : ℝ) ^ (2 * h) := by
      have hcard : S_P.card = P ^ h := by
        simp [S_P, Fintype.card_piFinset]
      rw [hcard]
      push_cast
      rw [← pow_mul, mul_comm h 2]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_ge1
    have hpow_split : (P : ℝ) ^ (2 * h) = (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) := by
      rw [← Real.rpow_natCast (P : ℝ) (2 * h), ← Real.rpow_add hP_pos]
      congr 1; push_cast; ring
    have h_ineq : (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) ≤
        (B_X.card : ℝ) * (16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l)) := by
      calc (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l)
          = (S_P.card : ℝ) ^ 2 := hpow_split.symm.trans hSP_card.symm
        _ ≤ (B_X.card : ℝ) * ∑ n ∈ B_X, (r n : ℝ) ^ 2 := hcs
        _ ≤ (B_X.card : ℝ) * (F.card : ℝ) := by gcongr
        _ ≤ (B_X.card : ℝ) * (16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l)) := by gcongr
    have h_pos_pow : 0 < (P : ℝ) ^ (2 * h - l) := Real.rpow_pos_of_pos hP_pos _
    have h_Pl_le : (P : ℝ) ^ l ≤ (B_X.card : ℝ) * (16 * (h : ℝ) * C) := by
      nlinarith [show (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) ≤
          ((B_X.card : ℝ) * (16 * (h : ℝ) * C)) * (P : ℝ) ^ (2 * h - l) by linarith]
    have h_Pl_ge : (2 : ℝ) ^ (-l) / (h : ℝ) * (X : ℝ) ≤ (P : ℝ) ^ l := by
      have h1 : (P_real / 2) ^ l ≤ (P : ℝ) ^ l :=
        Real.rpow_le_rpow (by positivity) hP_ge_half hl_pos.le
      have h2 : (P_real / 2) ^ l = (2 : ℝ) ^ (-l) / (h : ℝ) * (X : ℝ) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
        have hPr : P_real ^ l = (X : ℝ) / (h : ℝ) := by
          simp only [P_real]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hl_pos.ne', Real.rpow_one]
        have h2inv : (2⁻¹ : ℝ) ^ l = (2 : ℝ) ^ (-l) := by
          rw [Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num)]
        rw [hPr, h2inv]; ring
      linarith
    have h16_pos : 0 < 16 * (h : ℝ) * C := by positivity
    change c_dens * (X : ℝ) ≤ (B_X.card : ℝ)
    rw [show c_dens = ((2 : ℝ) ^ (-l) / (h : ℝ)) / (16 * (h : ℝ) * C) by
      simp only [c_dens]; ring]
    rw [div_mul_eq_mul_div, div_le_iff₀ h16_pos]
    linarith
  obtain ⟨M, hM1, hM_all⟩ := schnirelmann_basis hB0 hB1 hc_dens hX0_ge1 h_dens
  let d := M * h
  refine ⟨d, d + 1, fun t ht => ?_⟩
  let n := Nat.ceil t
  have hn_mem : n ∈ iterAdd A d := iterAdd_mul h M (hM_all n)
  obtain ⟨x, hxA, hsum_n⟩ := (mem_iterAdd_iff_sum d n).mp hn_mem
  choose y hy using fun i => hxA i
  let s : ℝ := ∑ i : Fin d, ((y i : ℕ) : ℝ) ^ l
  refine ⟨s, ⟨y, rfl⟩, ?_, ?_⟩
  · calc t ≤ (n : ℝ) := Nat.le_ceil t
      _ = ∑ i : Fin d, (Nat.floor (((y i : ℕ) : ℝ) ^ l) : ℝ) := by
          have : n = ∑ i : Fin d, Nat.floor (((y i : ℕ) : ℝ) ^ l) := by
            rw [hsum_n]; exact Finset.sum_congr rfl fun i _ => hy i
          exact_mod_cast this
      _ ≤ s := by
          apply Finset.sum_le_sum
          intro i _
          exact Nat.floor_le (by positivity)
  · have h_lt_sum : s ≤ (n : ℝ) + (d : ℝ) := by
      have h1 : ∀ i : Fin d, ((y i : ℕ) : ℝ) ^ l ≤ (Nat.floor (((y i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
        fun i => (Nat.lt_floor_add_one _).le
      calc s ≤ ∑ i : Fin d, ((Nat.floor (((y i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = (∑ i : Fin d, (Nat.floor (((y i : ℕ) : ℝ) ^ l) : ℝ)) + (d : ℝ) := by
            simp [Finset.sum_add_distrib]
        _ = (n : ℝ) + (d : ℝ) := by
            congr 1
            have : n = ∑ i : Fin d, Nat.floor (((y i : ℕ) : ℝ) ^ l) := by
              rw [hsum_n]; exact Finset.sum_congr rfl fun i _ => hy i
            exact_mod_cast this.symm
    have hn_lt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
    linarith

/-- Weyl-van der Corput A-process inequality. -/
lemma weyl_vdC_ineq (f : ℤ → ℝ) (A B : ℤ) (hAB : A ≤ B) (H : ℕ)
    (hH1 : 1 ≤ H) (hHN : (H : ℤ) ≤ B - A + 1) :
    ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2 ≤
      2 * ((B - A + 1 : ℤ) : ℝ) ^ 2 / (H : ℝ) +
        4 * ((B - A + 1 : ℤ) : ℝ) / (H : ℝ) *
          ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ n ∈ Finset.Icc A (B - r), e (f (n + r) - f n)‖ := by
  let N_int : ℤ := B - A + 1
  have hN_pos : (0 : ℝ) < (N_int : ℝ) := by
    have : 1 ≤ N_int := by dsimp [N_int]; omega
    exact_mod_cast this
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  let a : ℤ → ℂ := fun n => if n ∈ Finset.Icc A B then e (f n) else 0
  let I_shift : Finset ℤ := Finset.Icc (A - ((H : ℤ) - 1)) B
  let I_H : Finset ℤ := Finset.Icc 0 ((H : ℤ) - 1)
  -- Identity: H * ∑_{n ∈ Icc A B} e(f n) = ∑_{n ∈ I_shift} ∑_{h ∈ I_H} a(n + h)
  have h_shift_id : (H : ℂ) * ∑ n ∈ Finset.Icc A B, e (f n) =
      ∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h) := by
    rw [Finset.sum_comm]
    have h_inner : ∀ h ∈ I_H, ∑ n ∈ I_shift, a (n + h) = ∑ m ∈ Finset.Icc A B, e (f m) := by
      intro h hh
      simp only [I_H, Finset.mem_Icc] at hh
      have h_bij : ∑ n ∈ I_shift, a (n + h) = ∑ m ∈ I_shift.image (· + h), a m :=
        (Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)).symm
      rw [h_bij]
      have hsub : Finset.Icc A B ⊆ I_shift.image (· + h) := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_image, I_shift, Finset.mem_Icc]
        exact ⟨m - h, ⟨by omega, by omega⟩, by omega⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        simp only [a, if_pos hm]
      · intro m _ hm_not
        simp only [a, if_neg hm_not]
    rw [Finset.sum_congr rfl h_inner, Finset.sum_const]
    have hcard : I_H.card = H := by
      simp only [I_H, Int.card_Icc]
      omega
    rw [hcard, nsmul_eq_mul]
  -- Norm & Cauchy-Schwarz on I_shift
  have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.Icc A B, e (f n)‖ =
      ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ := by
    rw [← h_shift_id, norm_mul, Complex.norm_natCast]
  have hI_shift_card : (I_shift.card : ℝ) ≤ 2 * (N_int : ℝ) := by
    have hcard : I_shift.card = (B + 1 - (A - ((H : ℤ) - 1))).toNat := Int.card_Icc _ _
    have hle : B + 1 - (A - ((H : ℤ) - 1)) ≤ 2 * N_int := by
      dsimp [N_int]; omega
    have hnn : 0 ≤ B + 1 - (A - ((H : ℤ) - 1)) := by omega
    have : (I_shift.card : ℤ) ≤ 2 * N_int := by
      rw [hcard, Int.toNat_of_nonneg hnn]
      exact hle
    exact_mod_cast this
  have hCS : ((H : ℝ) * ‖∑ n ∈ Finset.Icc A B, e (f n)‖) ^ 2 ≤
      2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
    rw [hnorm_eq]
    have htri : ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ≤
        ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ := norm_sum_le _ _
    have hsq1 : ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ^ 2 ≤
        (∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖) ^ 2 := by
      gcongr
    have hsq2 : (∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖) ^ 2 ≤
        (I_shift.card : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq I_shift (fun _ => (1 : ℝ))
        (fun n => ‖∑ h ∈ I_H, a (n + h)‖)
      simpa using this
    calc ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ^ 2
        ≤ (I_shift.card : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := hsq1.trans hsq2
      _ ≤ 2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
          gcongr
  -- Expand ∑_{n ∈ I_shift} ‖∑_{h ∈ I_H} a(n+h)‖^2
  have hexpand : ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 =
      ((∑ h1 ∈ I_H, ∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re) := by
    have h_complex : ((∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2)) := by
      have hterm : ∀ n : ℤ, ((‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, a (n + h1) * star (a (n + h2)) := by
        intro n
        have h1 : ((‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
            (∑ h ∈ I_H, a (n + h)) * starRingEnd ℂ (∑ h ∈ I_H, a (n + h)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h1 _ => ?_
        rw [Finset.mul_sum]
        rfl
      rw [Complex.ofReal_sum]
      rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_comm]
      refine Finset.sum_congr rfl fun h1 _ => Finset.sum_comm
    have := congr_arg Complex.re h_complex
    simpa only [Complex.ofReal_re] using this
  -- Helper for off-diagonal shift sum
  have h_off_diag : ∀ h_lo : ℤ, ∀ r : ℤ,
      h_lo ∈ I_H → 0 < r → h_lo + r ∈ I_H →
      ∑ n ∈ I_shift, a (n + (h_lo + r)) * star (a (n + h_lo)) =
        ∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m) := by
    intro h_lo r hh_lo hr hh_hi
    simp only [I_H, Finset.mem_Icc] at hh_lo hh_hi
    have h_bij : ∑ n ∈ I_shift, a (n + (h_lo + r)) * star (a (n + h_lo)) =
        ∑ m ∈ I_shift.image (· + h_lo), a (m + r) * star (a m) := by
      rw [Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [show n + h_lo + r = n + (h_lo + r) by ring]
    rw [h_bij]
    have hsub : Finset.Icc A (B - r) ⊆ I_shift.image (· + h_lo) := by
      intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [Finset.mem_image, I_shift, Finset.mem_Icc]
      exact ⟨m - h_lo, ⟨by omega, by omega⟩, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have hm1 : m ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      have hm2 : m + r ∈ Finset.Icc A B := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [a, if_pos hm1, if_pos hm2]
      exact (e_sub (f (m + r)) (f m)).symm
    · intro m _ hm_not
      simp only [Finset.mem_Icc, not_and, not_le] at hm_not
      by_cases hm1 : m ∈ Finset.Icc A B
      · have hm1' := Finset.mem_Icc.mp hm1
        have hm2_not : m + r ∉ Finset.Icc A B := by
          simp only [Finset.mem_Icc, not_and, not_le]
          intro _; have := hm_not hm1'.1; omega
        simp only [a, if_pos hm1, if_neg hm2_not, zero_mul]
      · simp only [a, if_neg hm1, star_zero, mul_zero]
  -- Bound each pair (h1, h2) ∈ I_H × I_H
  have h_pair_bound : ∀ h1 h2 : ℤ, h1 ∈ I_H → h2 ∈ I_H →
      (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re ≤
        if h1 = h2 then (N_int : ℝ)
        else ‖∑ m ∈ Finset.Icc A (B - |h1 - h2|), e (f (m + |h1 - h2|) - f m)‖ := by
    intro h1 h2 hh1 hh2
    have hh1' := Finset.mem_Icc.mp hh1
    have hh2' := Finset.mem_Icc.mp hh2
    by_cases heq : h1 = h2
    · subst heq
      simp only [↓reduceIte]
      have hsum_norm : ∑ n ∈ I_shift, a (n + h1) * star (a (n + h1)) =
          ((∑ n ∈ I_shift, ‖a (n + h1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show star (a (n + h1)) = starRingEnd ℂ (a (n + h1)) from rfl,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hsum_norm, Complex.ofReal_re]
      have h_bij : ∑ n ∈ I_shift, ‖a (n + h1)‖ ^ 2 = ∑ m ∈ I_shift.image (· + h1), ‖a m‖ ^ 2 :=
        (Finset.sum_image (f := fun m => ‖a m‖ ^ 2)
          (fun x _ y _ hxy => add_right_cancel hxy)).symm
      rw [h_bij]
      have hsub : Finset.Icc A B ⊆ I_shift.image (· + h1) := by
        intro m hm
        simp only [Finset.mem_Icc] at hm
        simp only [Finset.mem_image, I_shift, Finset.mem_Icc]
        exact ⟨m - h1, ⟨by omega, by omega⟩, by omega⟩
      have h_eq : ∑ m ∈ I_shift.image (· + h1), ‖a m‖ ^ 2 = ∑ _m ∈ Finset.Icc A B, (1 : ℝ) := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun m hm => ?_
          simp only [a, if_pos hm, norm_e, one_pow]
        · intro m _ hm_not
          simp only [a, if_neg hm_not, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
      rw [h_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.Icc A B).card = N_int.toNat := by
        dsimp [N_int]; rw [Int.card_Icc]; ring_nf
      have hnn : 0 ≤ N_int := by dsimp [N_int]; omega
      rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg hnn]
    · simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · set r := h2 - h1
        have hr_abs : |h1 - h2| = r := by rw [abs_of_neg (by omega)]; ring
        rw [hr_abs]
        have hconj_re : (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re =
            (∑ n ∈ I_shift, a (n + h2) * star (a (n + h1))).re := by
          have h1c : star (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))) =
              ∑ n ∈ I_shift, a (n + h2) * star (a (n + h1)) := by
            rw [star_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [star_mul, star_star, mul_comm]
          rw [← h1c]
          change _ = (starRingEnd ℂ _).re
          rw [Complex.conj_re]
        rw [hconj_re, show h2 = h1 + r by ring, h_off_diag h1 r hh1 (by omega) (by simpa [r] using hh2)]
        exact Complex.re_le_norm _
      · set r := h1 - h2
        have hr_abs : |h1 - h2| = r := abs_of_pos (by omega)
        rw [hr_abs, show h1 = h2 + r by ring, h_off_diag h2 r hh2 (by omega) (by simpa [r] using hh1)]
        exact Complex.re_le_norm _
  -- Sum h_pair_bound over (h1, h2) ∈ I_H × I_H
  have hsum_bound : ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 ≤
      (H : ℝ) * (N_int : ℝ) +
        2 * (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
          ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖ := by
    rw [hexpand, Complex.re_sum]
    calc ∑ h1 ∈ I_H, (∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re
        = ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re := by
          refine Finset.sum_congr rfl fun h1 _ => Complex.re_sum _ _
      _ ≤ ∑ h1 ∈ I_H, ∑ h2 ∈ I_H,
            (if h1 = h2 then (N_int : ℝ)
             else ‖∑ m ∈ Finset.Icc A (B - |h1 - h2|), e (f (m + |h1 - h2|) - f m)‖) := by
          gcongr with h1 hh1 h2 hh2
          exact h_pair_bound h1 h2 hh1 hh2
      _ = ∑ p ∈ I_H ×ˢ I_H,
            (if p.1 = p.2 then (N_int : ℝ)
             else ‖∑ m ∈ Finset.Icc A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖) := by
          rw [← Finset.sum_product']
      _ = ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 = p.2), (N_int : ℝ) +
          ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2),
            ‖∑ m ∈ Finset.Icc A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖ := by
          rw [← Finset.sum_filter_add_sum_filter_not (I_H ×ˢ I_H) (fun p => p.1 = p.2)]
          congr 1
          · refine Finset.sum_congr rfl fun p hp => ?_
            simp [(Finset.mem_filter.mp hp).2]
          · refine Finset.sum_congr rfl fun p hp => ?_
            simp [(Finset.mem_filter.mp hp).2]
      _ ≤ (H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖ := by
          gcongr
          · have hdiag : ((I_H ×ˢ I_H).filter (fun p => p.1 = p.2)).card = H := by
              have : (I_H ×ˢ I_H).filter (fun p => p.1 = p.2) = I_H.image (fun h => (h, h)) := by
                ext ⟨x, y⟩
                simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
                constructor
                · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
                · rintro ⟨h, hh, hxy⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨hh, hh⟩, rfl⟩
              rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1)]
              simp only [I_H, Int.card_Icc]; omega
            rw [Finset.sum_const, hdiag, nsmul_eq_mul]
          · have hmap : ∀ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2),
                |p.1 - p.2| ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1) := by
              intro p hp
              simp only [Finset.mem_filter, Finset.mem_product, I_H, Finset.mem_Icc] at hp
              simp only [Finset.mem_Icc]
              have h1 : 1 ≤ |p.1 - p.2| := Int.one_le_abs (sub_ne_zero.mpr hp.2)
              have h2 : |p.1 - p.2| ≤ (H : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
              exact ⟨h1, h2⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmap
              (fun p => ‖∑ m ∈ Finset.Icc A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖)]
            rw [Finset.mul_sum]
            gcongr with r hr
            have hfiber_sum : ∑ p ∈ ((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r),
                ‖∑ m ∈ Finset.Icc A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖ =
                ((((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                  (fun p => |p.1 - p.2| = r)).card : ℝ) *
                  ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖ := by
              rw [← nsmul_eq_mul, ← Finset.sum_const]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2]
            rw [hfiber_sum]
            have hfiber_card : (((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r)).card ≤ 2 * H := by
              let F1 := I_H.image (fun h2 => (h2 + r, h2))
              let F2 := I_H.image (fun h1 => (h1, h1 + r))
              have hsub : ((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                  (fun p => |p.1 - p.2| = r) ⊆ F1 ∪ F2 := by
                intro ⟨x, y⟩ hp
                simp only [Finset.mem_filter, Finset.mem_product] at hp
                simp only [Finset.mem_union, F1, F2, Finset.mem_image]
                rcases lt_or_gt_of_ne hp.1.2 with hlt | hgt
                · right; refine ⟨x, hp.1.1.1, ?_⟩
                  have : y - x = r := by rw [← hp.2, abs_of_neg (by omega)]; ring
                  ext <;> dsimp <;> omega
                · left; refine ⟨y, hp.1.1.2, ?_⟩
                  have : x - y = r := by rw [← hp.2, abs_of_pos (by omega)]
                  ext <;> dsimp <;> omega
              calc (((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                    (fun p => |p.1 - p.2| = r)).card
                  ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
                _ ≤ F1.card + F2.card := Finset.card_union_le _ _
                _ ≤ I_H.card + I_H.card := add_le_add Finset.card_image_le Finset.card_image_le
                _ = 2 * H := by
                    have : I_H.card = H := by simp only [I_H, Int.card_Icc]; omega
                    omega
            have hcard_r : ((((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r)).card : ℝ) ≤ 2 * (H : ℝ) := by
              exact_mod_cast hfiber_card
            gcongr
  -- Combine hCS and hsum_bound and divide by H^2
  have h_comb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2 ≤
      2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
        2 * (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
          ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Icc A B, e (f n)‖) ^ 2 := by ring
      _ ≤ 2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := hCS
      _ ≤ 2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖) := by gcongr
  rw [← le_div_iff₀' (by positivity : 0 < (H : ℝ) ^ 2)] at h_comb
  calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2
      ≤ (2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ Finset.Icc A (B - r), e (f (m + r) - f m)‖)) / (H : ℝ) ^ 2 := h_comb
    _ = 2 * ((B - A + 1 : ℤ) : ℝ) ^ 2 / (H : ℝ) +
          4 * ((B - A + 1 : ℤ) : ℝ) / (H : ℝ) *
            ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
              ‖∑ n ∈ Finset.Icc A (B - r), e (f (n + r) - f n)‖ := by
        dsimp [N_int]; field_simp; ring

/-! ## Part 2: Non-Integer Exponents via Van der Corput Derivative Tests -/

lemma sin_ge_half_mul {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi / 2) : φ / 2 ≤ Real.sin φ := by
  by_cases h1 : φ ≤ Real.pi / 3
  · have h_int : Real.sin φ = ∫ x in (0 : ℝ)..φ, Real.cos x := by
      have hfc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 φ)
      rw [hfc, Real.sin_zero, sub_zero]
    rw [h_int]
    have h_mono : ∀ x ∈ Set.Icc (0 : ℝ) φ, (1 / 2 : ℝ) ≤ Real.cos x := by
      intro x hx
      have hx_le : x ≤ Real.pi / 3 := hx.2.trans h1
      have hcos_anti : Real.cos (Real.pi / 3) ≤ Real.cos x :=
        Real.strictAntiOn_cos.antitoneOn ⟨hx.1, by linarith [Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩ hx_le
      simpa [Real.cos_pi_div_three] using hcos_anti
    have h_lb := intervalIntegral.integral_mono_on h0
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 φ)
      (Real.continuous_cos.intervalIntegrable 0 φ) h_mono
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_lb
    linarith
  · push Not at h1
    have hsin_mono : Real.sin (Real.pi / 3) ≤ Real.sin φ :=
      Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], hpi⟩ h1.le
    rw [Real.sin_pi_div_three] at hsin_mono
    have h_pi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have h_sqrt : (1.7 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith

lemma e_sub_one_inv {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    e θ - 1 ≠ 0 ∧
      1 / (e θ - 1) = -1 / 2 - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ) := by
  have hpi0 : 0 < Real.pi * θ := mul_pos Real.pi_pos h0
  have hpi1 : Real.pi * θ < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := Real.sin_pos_of_pos_of_lt_pi hpi0 hpi1
  have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := hsin_pos.ne'
  have h_prod : (e θ - 1) * (-1 / 2 - (Complex.I / 2) *
      ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)) = 1 := by
    have he_eq : e θ = (Real.cos (2 * (Real.pi * θ)) : ℂ) + (Real.sin (2 * (Real.pi * θ)) : ℂ) * Complex.I := by
      unfold e
      rw [show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * (Real.pi * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hsin_sq : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi * θ)
    have hsin_ne_c : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin_ne
    have hsin_sq_c : ((Real.cos (Real.pi * θ) : ℝ) : ℂ) ^ 2 + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hsin_sq
    set c : ℂ := ((Real.cos (Real.pi * θ) : ℝ) : ℂ)
    set s : ℂ := ((Real.sin (Real.pi * θ) : ℝ) : ℂ)
    have h1_cs : e θ - 1 = 2 * s * (-s + c * Complex.I) := by
      rw [he_eq, Real.cos_two_mul, Real.sin_two_mul]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      change (2 * c ^ 2 - 1 + 2 * s * c * Complex.I) - 1 = 2 * s * (-s + c * Complex.I)
      linear_combination (2 : ℂ) * hsin_sq_c
    have h2_cs : (-1 / 2 - Complex.I / 2 * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)) =
        (-s - c * Complex.I) / (2 * s) := by
      rw [Complex.ofReal_div]
      change -1 / 2 - Complex.I / 2 * (c / s) = (-s - c * Complex.I) / (2 * s)
      field_simp [hsin_ne_c]
    rw [h1_cs, h2_cs]
    calc 2 * s * (-s + c * Complex.I) * ((-s - c * Complex.I) / (2 * s))
        = (-s + c * Complex.I) * (-s - c * Complex.I) := by field_simp [hsin_ne_c]
      _ = s ^ 2 - c ^ 2 * Complex.I ^ 2 := by ring
      _ = c ^ 2 + s ^ 2 := by simp only [Complex.I_sq]; ring
      _ = 1 := hsin_sq_c
  have hne : e θ - 1 ≠ 0 := by
    intro h0'; rw [h0', zero_mul] at h_prod; exact zero_ne_one h_prod
  refine ⟨hne, ?_⟩
  rw [one_div]
  exact inv_eq_of_mul_eq_one_right h_prod

lemma norm_e_sub_one_inv {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ‖1 / (e θ - 1)‖ = 1 / (2 * Real.sin (Real.pi * θ)) := by
  have hpi0 : 0 < Real.pi * θ := mul_pos Real.pi_pos h0
  have hpi1 : Real.pi * θ < Real.pi := by nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := Real.sin_pos_of_pos_of_lt_pi hpi0 hpi1
  rw [(e_sub_one_inv h0 h1).2]
  have hnorm_sq : ‖-1 / 2 - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.sin (Real.pi * θ))) ^ 2 := by
    have hz : -1 / 2 - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ) =
        ((-1 / 2 : ℝ) : ℂ) + ((-(Real.cos (Real.pi * θ) / (2 * Real.sin (Real.pi * θ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_add_mul_I]
    have hsin_sq : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (Real.pi * θ)
    have hsin_ne : Real.sin (Real.pi * θ) ≠ 0 := hsin_pos.ne'
    field_simp
    nlinarith [hsin_sq]
  have h_pos : 0 ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by positivity
  exact sq_eq_sq₀ (norm_nonneg _) h_pos |>.mp hnorm_sq

lemma cot_pi_sub_nonneg {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    0 ≤ Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
      Real.cos (Real.pi * y) / Real.sin (Real.pi * y) := by
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0) (by nlinarith [Real.pi_pos])
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (hx0.trans_le hxy)) (by nlinarith [Real.pi_pos])
  rw [div_sub_div _ _ hsx.ne' hsy.ne']
  apply div_nonneg _ (mul_pos hsx hsy).le
  have hsub : Real.sin (Real.pi * y - Real.pi * x) =
      Real.sin (Real.pi * y) * Real.cos (Real.pi * x) -
        Real.cos (Real.pi * y) * Real.sin (Real.pi * x) := by
    rw [Real.sin_sub]
  have h_eq : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.sin (Real.pi * x) * Real.cos (Real.pi * y) =
      Real.sin (Real.pi * y - Real.pi * x) := by
    linarith [hsub]
  rw [h_eq]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- Kusmin-Landau first derivative test for exponential sums. -/
lemma kusmin_landau (f : ℤ → ℝ) (A B : ℤ) (hAB : A ≤ B) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hdiff : ∀ n ∈ Finset.Icc A (B - 1), lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (hmono : ∀ n m : ℤ, A ≤ n → n ≤ m → m ≤ B - 1 → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤ 3 / lam := by
  by_cases hAB_eq : A = B
  · subst hAB_eq
    simp only [Finset.Icc_self, Finset.sum_singleton, norm_e]
    rw [le_div_iff₀ hlam0]
    linarith
  · have hAB_lt : A < B := lt_of_le_of_ne hAB hAB_eq
    set C : ℤ := B - 1
    have hAC : A ≤ C := by omega
    have hsplit : ∑ n ∈ Finset.Icc A B, e (f n) =
        (∑ n ∈ Finset.Icc A C, e (f n)) + e (f B) := by
      have h_eq : Finset.Icc A B = insert B (Finset.Icc A C) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc, C]; omega
      rw [h_eq, Finset.sum_insert (by simp [C])]
      ring
    let g : ℤ → ℂ := fun n => 1 / (e (f (n + 1) - f n) - 1)
    have hg_id : ∀ n ∈ Finset.Icc A C, e (f n) = (e (f (n + 1)) - e (f n)) * g n := by
      intro n hn
      have hdn := hdiff n hn
      have h0 : 0 < f (n + 1) - f n := lt_of_lt_of_le hlam0 hdn.1
      have h1 : f (n + 1) - f n < 1 := lt_of_le_of_lt hdn.2 (by linarith)
      have hne := (e_sub_one_inv h0 h1).1
      have hexp : e (f (n + 1)) - e (f n) = e (f n) * (e (f (n + 1) - f n) - 1) := by
        rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
      rw [hexp, mul_assoc, mul_one_div_cancel hne, mul_one]
    -- Summation by parts on Icc A C
    have hsbp : ∑ n ∈ Finset.Icc A C, (e (f (n + 1)) - e (f n)) * g n =
        e (f B) * g C - e (f A) * g A +
          ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
      have h_sub_sum : ∑ n ∈ Finset.Icc A C, (e (f (n + 1)) - e (f n)) * g n =
          ∑ n ∈ Finset.Icc A C, e (f (n + 1)) * g n - ∑ n ∈ Finset.Icc A C, e (f n) * g n := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        ring
      rw [h_sub_sum]
      have h1 : ∑ n ∈ Finset.Icc A C, e (f (n + 1)) * g n =
          e (f B) * g C + ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g n := by
        have h_eq : Finset.Icc A C = insert C (Finset.Icc A (C - 1)) := by
          ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h_eq, Finset.sum_insert (by simp), show C + 1 = B by dsimp [C]; omega]
      have h2 : ∑ n ∈ Finset.Icc A C, e (f n) * g n =
          e (f A) * g A + ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g (n + 1) := by
        have h_eq : Finset.Icc A C = insert A (Finset.Icc (A + 1) C) := by
          ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [h_eq, Finset.sum_insert (by simp)]
        congr 1
        have himg : Finset.Icc (A + 1) C = (Finset.Icc A (C - 1)).image (· + 1) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_image]
          constructor
          · intro hm; exact ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨n, hn, rfl⟩; omega
        rw [himg, Finset.sum_image (fun x _ y _ hxy => add_right_cancel hxy)]
      rw [h1, h2]
      have h_diff_sum : ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g n -
          ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g (n + 1) =
          ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_; ring
      calc e (f B) * g C + ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g n -
            (e (f A) * g A + ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g (n + 1))
          = e (f B) * g C - e (f A) * g A +
              (∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g n -
               ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * g (n + 1)) := by ring
        _ = e (f B) * g C - e (f A) * g A +
              ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
            rw [h_diff_sum]
    have hsum_eq : ∑ n ∈ Finset.Icc A C, e (f n) =
        e (f B) * g C - e (f A) * g A +
          ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
      rw [Finset.sum_congr rfl hg_id, hsbp]
    have hpi_sin : lam ≤ Real.sin (Real.pi * lam) := by
      have h_le_pi2 : Real.pi * lam ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
      have h1 := sin_ge_half_mul (mul_pos Real.pi_pos hlam0).le h_le_pi2
      have hpi_gt : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hg_bound : ∀ n ∈ Finset.Icc A C, ‖g n‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
      intro n hn
      have hdn := hdiff n hn
      have h0 : 0 < f (n + 1) - f n := lt_of_lt_of_le hlam0 hdn.1
      have h1 : f (n + 1) - f n < 1 := lt_of_le_of_lt hdn.2 (by linarith)
      have hsin_lam_pos : 0 < Real.sin (Real.pi * lam) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam0) (by nlinarith [Real.pi_pos])
      rw [show ‖g n‖ = ‖1 / (e (f (n + 1) - f n) - 1)‖ from rfl, norm_e_sub_one_inv h0 h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hsin_pos : Real.sin (Real.pi * lam) ≤ Real.sin (Real.pi * (f (n + 1) - f n)) := by
        rcases le_total (f (n + 1) - f n) (1 / 2) with hle | hge
        · exact Real.strictMonoOn_sin.monotoneOn
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            (by nlinarith [Real.pi_pos])
        · have hsymm : Real.sin (Real.pi * (f (n + 1) - f n)) =
              Real.sin (Real.pi * (1 - (f (n + 1) - f n))) := by
            rw [← Real.sin_pi_sub]; congr 1; ring
          rw [hsymm]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            (by nlinarith [Real.pi_pos, hdn.2])
      linarith
    have hdiff_bound : ∑ n ∈ Finset.Icc A (C - 1), ‖g n - g (n + 1)‖ ≤
        Real.cos (Real.pi * lam) / Real.sin (Real.pi * lam) := by
      have h_cot_term : ∀ n ∈ Finset.Icc A (C - 1), ‖g n - g (n + 1)‖ =
          (1 / 2 : ℝ) * (Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n)) -
            Real.cos (Real.pi * (f (n + 2) - f (n + 1))) / Real.sin (Real.pi * (f (n + 2) - f (n + 1)))) := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        have hn1 : n ∈ Finset.Icc A C := Finset.mem_Icc.mpr ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ Finset.Icc A C := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hdn1 := hdiff n hn1
        have hdn2 := hdiff (n + 1) hn2
        have hg1 := (e_sub_one_inv (lt_of_lt_of_le hlam0 hdn1.1) (lt_of_le_of_lt hdn1.2 (by linarith))).2
        have hg2 := (e_sub_one_inv (lt_of_lt_of_le hlam0 hdn2.1) (lt_of_le_of_lt hdn2.2 (by linarith))).2
        have hd_sub : g n - g (n + 1) = (Complex.I / 2) *
            (((Real.cos (Real.pi * (f (n + 2) - f (n + 1))) / Real.sin (Real.pi * (f (n + 2) - f (n + 1))) -
              Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n)) : ℝ) : ℂ)) := by
          dsimp [g]
          rw [hg1, hg2]
          push_cast; ring
        rw [hd_sub, norm_mul, norm_div, Complex.norm_I, Complex.norm_two, Complex.norm_real,
          Real.norm_eq_abs]
        have h_nonpos : Real.cos (Real.pi * (f (n + 2) - f (n + 1))) / Real.sin (Real.pi * (f (n + 2) - f (n + 1))) -
            Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n)) ≤ 0 := by
          have hm := hmono n (n + 1) hn.1 (by omega) (by dsimp [C] at hn ⊢; omega)
          have hnn := cot_pi_sub_nonneg (lt_of_lt_of_le hlam0 hdn1.1) (by linarith)
            (lt_of_le_of_lt hdn2.2 (by linarith))
          rw [show (n + 1 + 1 : ℤ) = n + 2 by ring] at hnn
          linarith
        rw [abs_of_nonpos h_nonpos]
        ring
      rw [Finset.sum_congr rfl h_cot_term, ← Finset.mul_sum]
      let cot_seq : ℤ → ℝ := fun n =>
        Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n))
      by_cases hA_le : A ≤ C - 1
      · have h_tele : ∑ n ∈ Finset.Icc A (C - 1), (cot_seq n - cot_seq (n + 1)) =
            cot_seq A - cot_seq C := by
          have hcard : Finset.Icc A (C - 1) = Finset.image (fun k : ℕ => A + (k : ℤ))
              (Finset.range ((C - 1 - A + 1).toNat)) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro hm; refine ⟨(m - A).toNat, ?_, ?_⟩ <;> omega
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hcard, Finset.sum_image (fun x _ y _ hxy => by omega)]
          have h_sum := Finset.sum_range_sub' (fun k : ℕ => cot_seq (A + (k : ℤ)))
            ((C - 1 - A + 1).toNat)
          simp only [Nat.cast_zero, add_zero] at h_sum
          convert h_sum using 2
          · simp; ring
          · have : A + (((C - 1 - A + 1).toNat : ℕ) : ℤ) = C := by omega
            rw [this]
        have h_eq_tele : ∑ n ∈ Finset.Icc A (C - 1),
            (Real.cos (Real.pi * (f (n + 1) - f n)) / Real.sin (Real.pi * (f (n + 1) - f n)) -
              Real.cos (Real.pi * (f (n + 2) - f (n + 1))) / Real.sin (Real.pi * (f (n + 2) - f (n + 1)))) =
            cot_seq A - cot_seq C := by
          convert h_tele using 2 with n
          dsimp [cot_seq]; rw [show (n + 1 + 1 : ℤ) = n + 2 by ring]
        rw [h_eq_tele]
        have hA_mem : A ∈ Finset.Icc A C := Finset.mem_Icc.mpr ⟨le_rfl, hAC⟩
        have hC_mem : C ∈ Finset.Icc A C := Finset.mem_Icc.mpr ⟨hAC, le_rfl⟩
        have hdA := hdiff A hA_mem
        have hdC := hdiff C hC_mem
        have h_cot_A : cot_seq A ≤ Real.cos (Real.pi * lam) / Real.sin (Real.pi * lam) := by
          have := cot_pi_sub_nonneg hlam0 hdA.1 (lt_of_le_of_lt hdA.2 (by linarith))
          linarith [show cot_seq A = Real.cos (Real.pi * (f (A + 1) - f A)) / Real.sin (Real.pi * (f (A + 1) - f A)) from rfl]
        have h_cot_C : - (Real.cos (Real.pi * lam) / Real.sin (Real.pi * lam)) ≤ cot_seq C := by
          have h1 := cot_pi_sub_nonneg (lt_of_lt_of_le hlam0 hdC.1) hdC.2 (by linarith)
          have hsymm : Real.cos (Real.pi * (1 - lam)) / Real.sin (Real.pi * (1 - lam)) =
              -(Real.cos (Real.pi * lam) / Real.sin (Real.pi * lam)) := by
            rw [mul_sub, mul_one, Real.cos_pi_sub, Real.sin_pi_sub]; ring
          linarith [hsymm, show cot_seq C = Real.cos (Real.pi * (f (C + 1) - f C)) / Real.sin (Real.pi * (f (C + 1) - f C)) from rfl]
        linarith
      · have hempty : Finset.Icc A (C - 1) = ∅ := by
          rw [Finset.Icc_eq_empty_iff]; omega
        rw [hempty, Finset.sum_empty, mul_zero]
        apply div_nonneg
        · exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        · exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam0)
            (by nlinarith [Real.pi_pos])).le
    -- Final triangle inequality
    have htri : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
        ‖e (f B) * g C‖ + ‖e (f A) * g A‖ +
          ∑ n ∈ Finset.Icc A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
      rw [hsplit, hsum_eq]
      calc ‖e (f B) * g C - e (f A) * g A +
              ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) + e (f B)‖
          ≤ ‖e (f B) * g C - e (f A) * g A +
              ∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := norm_add_le _ _
        _ ≤ ‖e (f B) * g C - e (f A) * g A‖ +
              ‖∑ n ∈ Finset.Icc A (C - 1), e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖e (f B) * g C‖ + ‖e (f A) * g A‖) +
              ∑ n ∈ Finset.Icc A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
            gcongr; exact norm_sub_le _ _
            exact norm_sum_le _ _
    have hgC_le := hg_bound C (Finset.mem_Icc.mpr ⟨hAC, le_rfl⟩)
    have hgA_le := hg_bound A (Finset.mem_Icc.mpr ⟨le_rfl, hAC⟩)
    have hsin_pi_lam_pos : 0 < Real.sin (Real.pi * lam) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hlam0) (by nlinarith [Real.pi_pos])
    have hcos_le1 : Real.cos (Real.pi * lam) / Real.sin (Real.pi * lam) ≤ 1 / Real.sin (Real.pi * lam) := by
      gcongr; exact Real.cos_le_one _
    have hsum_norms : ∑ n ∈ Finset.Icc A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ =
        ∑ n ∈ Finset.Icc A (C - 1), ‖g n - g (n + 1)‖ := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, norm_e, one_mul]
    rw [norm_mul, norm_e, one_mul, norm_mul, norm_e, one_mul, hsum_norms] at htri
    calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
        ≤ 1 / (2 * Real.sin (Real.pi * lam)) + 1 / (2 * Real.sin (Real.pi * lam)) +
            1 / Real.sin (Real.pi * lam) + 1 := by linarith
      _ = 2 / Real.sin (Real.pi * lam) + 1 := by ring
      _ ≤ 2 / lam + 1 := by
          gcongr
      _ ≤ 2 / lam + 1 / (2 * lam) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ ≤ 3 / lam := by
          have h_eq : 2 / lam + 1 / (2 * lam) = (5 / 2) / lam := by ring
          rw [h_eq, div_le_div_iff_of_pos_right hlam0]
          norm_num

/-! ### Van der Corput j-th derivative test -/

lemma contDiffAt_comp_add_const {n : ℕ} {f : ℝ → ℝ} {x r : ℝ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f (x + r)) : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => f (y + r)) x :=
  hf.comp x (contDiffAt_id.add contDiffAt_const)

lemma iteratedDeriv_comp_add_const (n : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun y => f (y + r)) x = iteratedDeriv n f (x + r) := by
  induction n with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y => f (y + r)) = fun y => iteratedDeriv n f (y + r) := by
      ext y; exact ih y
    rw [hfun]
    have h_comp : (fun y => iteratedDeriv n f (y + r)) = (iteratedDeriv n f) ∘ (fun y => y + r) := rfl
    rw [deriv_comp_add_const]

lemma iteratedDeriv_sub_of_contDiffAt {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x) (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g x) :
    iteratedDeriv n (fun y => f y - g y) x = iteratedDeriv n f x - iteratedDeriv n g x :=
  iteratedDeriv_fun_sub (𝕜 := ℝ) hf hg

lemma contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) x := by
  rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt] at hf
  rcases hf with ⟨f', ⟨u, hu, huf⟩, hf'⟩
  have heq : deriv f =ᶠ[nhds x] fun y => (f' y) 1 := by
    filter_upwards [hu] with y hy
    exact (huf y hy).hasDerivAt.deriv
  have hcont : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => (f' y) 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hf'
  exact hcont.congr_of_eventuallyEq heq

lemma contDiffAt_iteratedDeriv {k : ℕ} :
    ∀ {n : ℕ} {f : ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) f x →
      ContDiffAt ℝ (k : WithTop ℕ∞) (iteratedDeriv n f) x
  | 0, f, x, hf => by simpa [iteratedDeriv_zero] using hf
  | n + 1, f, x, hf => by
    rw [iteratedDeriv_succ']
    apply contDiffAt_iteratedDeriv
    apply contDiffAt_deriv_of_succ
    rwa [show n + 1 + k = n + k + 1 by ring] at hf

lemma differentiableAt_iteratedDeriv_of_contDiffAt {j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f x) :
    DifferentiableAt ℝ (iteratedDeriv j f) x := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv j f) x :=
    contDiffAt_iteratedDeriv (k := 1) hf
  exact h1.differentiableAt (by simp)

lemma continuousAt_iteratedDeriv_of_contDiffAt {j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (j : WithTop ℕ∞) f x) :
    ContinuousAt (iteratedDeriv j f) x := by
  have h0 : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) (iteratedDeriv j f) x := by
    apply contDiffAt_iteratedDeriv (k := 0)
    simpa using hf
  exact h0.continuousAt

lemma iteratedDeriv_diff_eq_integral {j : ℕ} {f : ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f x)
    {x : ℝ} (hxa : a ≤ x) (hxb : x + r ≤ b) :
    iteratedDeriv j (fun y => f (y + r) - f y) x =
      ∫ u in (0 : ℝ)..r, iteratedDeriv (j + 1) f (x + u) := by
  have h_sub : iteratedDeriv j (fun y => f (y + r) - f y) x =
      iteratedDeriv j f (x + r) - iteratedDeriv j f x := by
    have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y => f (y + r)) x :=
      contDiffAt_comp_add_const ((hf (x + r) ⟨by linarith, hxb⟩).of_le (by norm_cast; omega))
    have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) f x :=
      (hf x ⟨hxa, by linarith⟩).of_le (by norm_cast; omega)
    rw [iteratedDeriv_sub_of_contDiffAt h1 h2, iteratedDeriv_comp_add_const]
  rw [h_sub]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun v => iteratedDeriv j f (x + v)) (iteratedDeriv (j + 1) f (x + u)) u := by
    intro u hu
    rw [Set.uIcc_of_le hr] at hu
    have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (x + u) :=
      hf (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdiff_it : DifferentiableAt ℝ (iteratedDeriv j f) (x + u) :=
      differentiableAt_iteratedDeriv_of_contDiffAt hcd
    have hcomp : HasDerivAt (fun v => iteratedDeriv j f (x + v)) (deriv (iteratedDeriv j f) (x + u)) u := by
      have h1 : HasDerivAt (fun v : ℝ => x + v) 1 u := (hasDerivAt_id u).const_add x
      simpa only [Function.comp_def, mul_one] using hdiff_it.hasDerivAt.comp u h1
    rwa [← iteratedDeriv_succ] at hcomp
  have hint : IntervalIntegrable (fun u => iteratedDeriv (j + 1) f (x + u)) MeasureTheory.volume 0 r := by
    have hcont : ContinuousOn (fun u => iteratedDeriv (j + 1) f (x + u)) (Set.Icc 0 r) := by
      intro u hu
      have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (x + u) :=
        hf (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hca := continuousAt_iteratedDeriv_of_contDiffAt hcd
      exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hr
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [add_zero] at hint_eq
  exact hint_eq.symm

/-- Van der Corput second derivative test. -/
lemma vdC_second_deriv (α : ℝ) (hα : 1 ≤ α) :
    ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam →
      ∀ (f : ℝ → ℝ),
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (2 : WithTop ℕ∞) f x) →
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ α * lam) →
        ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
          10 * α * ((B - A + 1 : ℤ) : ℝ) * Real.sqrt lam + 20 / Real.sqrt lam := by
  intro A B hAB lam hlam f hf_cd hf_bd
  set N : ℝ := ((B - A + 1 : ℤ) : ℝ)
  have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : (1 : ℤ) ≤ B - A + 1)
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsqrt_ge : 1 / 2 ≤ Real.sqrt lam := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Real.sqrt_le_sqrt
      norm_num; linarith
    have htri : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
          ≤ ∑ _n ∈ Finset.Icc A B, ‖e (f _n)‖ := norm_sum_le _ _
        _ = ((Finset.Icc A B).card : ℝ) := by simp [norm_e]
        _ = N := by
            have hcard : (Finset.Icc A B).card = (B - A + 1).toNat := by
              rw [Int.card_Icc]; ring_nf
            rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤ N := htri
      _ ≤ 2 * N * Real.sqrt lam := by nlinarith
      _ ≤ 10 * α * N * Real.sqrt lam + 20 / Real.sqrt lam := by
          have hnn : 0 ≤ 20 / Real.sqrt lam := by positivity
          have h1 : N * Real.sqrt lam ≤ α * N * Real.sqrt lam := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (by positivity) hα
          nlinarith
  · push Not at hlam_big
    have hsqrt_lt : Real.sqrt lam < 1 / 2 := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
      rw [← this]
      exact Real.sqrt_lt_sqrt hlam.le hlam_big
    by_cases hAB_eq : A = B
    · subst hAB_eq
      simp only [Finset.Icc_self, Finset.sum_singleton, norm_e]
      have h1_le : 1 ≤ 20 / Real.sqrt lam := by
        rw [le_div_iff₀ hsqrt_pos]; linarith
      have hnn : 0 ≤ 10 * α * N * Real.sqrt lam := by positivity
      linarith
    · have hAB_lt : A < B := lt_of_le_of_ne hAB hAB_eq
      set C : ℤ := B - 1
      have hAC : A ≤ C := by omega
      let df : ℤ → ℝ := fun n => f ((n + 1 : ℤ) : ℝ) - f (n : ℝ)
      have hdf_step : ∀ n ∈ Finset.Icc A (C - 1), lam ≤ df (n + 1) - df n ∧ df (n + 1) - df n ≤ α * lam := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        let g : ℝ → ℝ := fun y => f (y + 1) - f y
        have h_g_eq : df (n + 1) - df n = g ((n : ℝ) + 1) - g (n : ℝ) := by
          dsimp [df, g]; push_cast; ring
        have hg_cd : ∀ y ∈ Set.Icc (A : ℝ) (B - 1 : ℝ),
            ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g y := by
          intro y hy
          have h1 : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z => f (z + 1)) y :=
            contDiffAt_comp_add_const (hf_cd (y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) f y :=
            hf_cd y ⟨hy.1, by linarith [hy.2]⟩
          exact h1.sub h2
        have h_eq_int := iteratedDeriv_diff_eq_integral (j := 0) (f := g) (a := (A : ℝ)) (b := (B : ℝ) - 1)
          (r := 1) zero_le_one (fun y hy => (hg_cd y hy).of_le (by norm_cast))
          (by exact_mod_cast hn.1 : (A : ℝ) ≤ (n : ℝ))
          (by have : n + 1 ≤ B - 1 := by dsimp [C] at hn; omega
              have hcast : ((n + 1 : ℤ) : ℝ) ≤ ((B - 1 : ℤ) : ℝ) := by exact_mod_cast this
              push_cast at hcast; exact hcast)
        simp only [iteratedDeriv_zero] at h_eq_int
        have h_g_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            lam ≤ deriv g ((n : ℝ) + u) ∧ deriv g ((n : ℝ) + u) ≤ α * lam := by
          intro u hu
          have hnA : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hval : deriv g ((n : ℝ) + u) =
              ∫ v in (0 : ℝ)..1, iteratedDeriv 2 f ((n : ℝ) + u + v) := by
            have := iteratedDeriv_diff_eq_integral (j := 1) (f := f) (a := (A : ℝ)) (b := (B : ℝ))
              (r := 1) (x := (n : ℝ) + u) zero_le_one hf_cd (by linarith [hnA, hu.1])
              (by have hle : (n : ℝ) ≤ (B : ℝ) - 2 := by
                    have : n ≤ B - 2 := by dsimp [C] at hn; omega
                    have hcast : (n : ℝ) ≤ ((B - 2 : ℤ) : ℝ) := by exact_mod_cast this
                    push_cast at hcast; exact hcast
                  linarith [hu.2])
            simpa [iteratedDeriv_one] using this
          rw [hval]
          have hint_v : IntervalIntegrable (fun v => iteratedDeriv 2 f ((n : ℝ) + u + v))
              MeasureTheory.volume 0 1 := by
            have hcont : ContinuousOn (fun v => iteratedDeriv 2 f ((n : ℝ) + u + v)) (Set.Icc 0 1) := by
              intro v hv
              have hmem : (n : ℝ) + u + v ∈ Set.Icc (A : ℝ) (B : ℝ) := by
                have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                have hn2 : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
              have hca := continuousAt_iteratedDeriv_of_contDiffAt (hf_cd _ hmem)
              exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          constructor
          · have hlb := intervalIntegral.integral_mono_on zero_le_one
              (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hint_v
              (fun v hv => (hf_bd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1, hv.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2, hv.2]⟩).1)
            simpa using hlb
          · have hub := intervalIntegral.integral_mono_on zero_le_one hint_v
              (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
              (fun v hv => (hf_bd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1, hv.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2, hv.2]⟩).2)
            simpa using hub
        have hint_u : IntervalIntegrable (fun u => deriv g ((n : ℝ) + u)) MeasureTheory.volume 0 1 := by
          have hcont : ContinuousOn (fun u => deriv g ((n : ℝ) + u)) (Set.Icc 0 1) := by
            intro u hu
            have hcd : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g ((n : ℝ) + u) :=
              hg_cd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2]⟩
            have hca : ContinuousAt (deriv g) ((n : ℝ) + u) :=
              (contDiffAt_deriv_of_succ hcd).continuousAt
            exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
          exact hcont.intervalIntegrable_of_Icc zero_le_one
        rw [h_g_eq, h_eq_int]
        constructor
        · have hlb := intervalIntegral.integral_mono_on zero_le_one
            (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) hint_u
            (fun u hu => (h_g_deriv u hu).1)
          simpa using hlb
        · have hub := intervalIntegral.integral_mono_on zero_le_one hint_u
            (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
            (fun u hu => (h_g_deriv u hu).2)
          simpa using hub
      have hdf_mono : ∀ m n : ℤ, A ≤ m → m ≤ n → n ≤ C →
          ((n - m : ℤ) : ℝ) * lam ≤ df n - df m ∧ df n - df m ≤ ((n - m : ℤ) : ℝ) * (α * lam) := by
        intro m n hm hmn hnC
        have h_diff_eq : df n - df m = ∑ k ∈ Finset.range (n - m).toNat,
            (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) := by
          have htele := Finset.sum_range_sub' (fun k : ℕ => df (m + (k : ℤ))) (n - m).toNat
          have hm0 : df (m + ((0 : ℕ) : ℤ)) = df m := by simp
          have hmn1 : df (m + (((n - m).toNat : ℕ) : ℤ)) = df n := by
            congr 1; omega
          rw [hm0, hmn1] at htele
          have hneg : ∑ k ∈ Finset.range (n - m).toNat,
              (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) =
              - ∑ k ∈ Finset.range (n - m).toNat, (df (m + (k : ℤ)) - df (m + ((k + 1 : ℕ) : ℤ))) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            push_cast; ring
          rw [hneg, htele]; ring
        rw [h_diff_eq]
        have hbounds : ∀ k ∈ Finset.range (n - m).toNat,
            lam ≤ df (m + (k : ℤ) + 1) - df (m + (k : ℤ)) ∧
              df (m + (k : ℤ) + 1) - df (m + (k : ℤ)) ≤ α * lam := by
          intro k hk
          rw [Finset.mem_range] at hk
          exact hdf_step (m + (k : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hnm_cast : ((n - m : ℤ) : ℝ) = ((n - m).toNat : ℝ) := by
          exact_mod_cast (by omega : n - m = ((n - m).toNat : ℤ))
        constructor
        · calc ((n - m : ℤ) : ℝ) * lam
              = ∑ _k ∈ Finset.range (n - m).toNat, lam := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hnm_cast]
            _ ≤ ∑ k ∈ Finset.range (n - m).toNat, (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) :=
                Finset.sum_le_sum fun k hk => (hbounds k hk).1
        · calc ∑ k ∈ Finset.range (n - m).toNat, (df (m + (k : ℤ) + 1) - df (m + (k : ℤ)))
              ≤ ∑ _k ∈ Finset.range (n - m).toNat, (α * lam) :=
                Finset.sum_le_sum fun k hk => (hbounds k hk).2
            _ = ((n - m : ℤ) : ℝ) * (α * lam) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hnm_cast]
      -- Partition Icc A C by m = Int.floor (df n) ∈ Icc m0 m1
      set m0 : ℤ := Int.floor (df A)
      set m1 : ℤ := Int.floor (df C)
      have hm01 : m0 ≤ m1 := Int.floor_mono (by
        have := (hdf_mono A C le_rfl hAC le_rfl).1
        have hnn : 0 ≤ ((C - A : ℤ) : ℝ) * lam := by
          have : (0 : ℝ) ≤ ((C - A : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ C - A)
          positivity
        linarith)
      have hm_range : ∀ n ∈ Finset.Icc A C, Int.floor (df n) ∈ Finset.Icc m0 m1 := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        constructor
        · apply Int.floor_mono
          have := (hdf_mono A n le_rfl hn.1 hn.2).1
          have hnn : 0 ≤ ((n - A : ℤ) : ℝ) * lam := by
            have : (0 : ℝ) ≤ ((n - A : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - A)
            positivity
          linarith
        · apply Int.floor_mono
          have := (hdf_mono n C hn.1 hn.2 le_rfl).1
          have hnn : 0 ≤ ((C - n : ℤ) : ℝ) * lam := by
            have : (0 : ℝ) ≤ ((C - n : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ C - n)
            positivity
          linarith
      let δ : ℝ := Real.sqrt lam / 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
      have hm_bound : ∀ m ∈ Finset.Icc m0 m1,
          ‖∑ n ∈ (Finset.Icc A C).filter (fun n => Int.floor (df n) = m), e (f n)‖ ≤
            9 / Real.sqrt lam := by
        intro m _
        let S_m := (Finset.Icc A C).filter (fun n => Int.floor (df n) = m)
        let S1 := S_m.filter (fun n => df n < (m : ℝ) + δ)
        let S2 := S_m.filter (fun n => (m : ℝ) + 1 - δ < df n)
        let S3 := S_m.filter (fun n => (m : ℝ) + δ ≤ df n ∧ df n ≤ (m : ℝ) + 1 - δ)
        have h_part : S_m ⊆ S1 ∪ (S2 ∪ S3) := by
          intro n hn
          simp only [Finset.mem_union, S1, S2, S3, Finset.mem_filter]
          rcases lt_or_ge (df n) ((m : ℝ) + δ) with h1 | h1
          · left; exact ⟨hn, h1⟩
          · right
            rcases lt_or_ge ((m : ℝ) + 1 - δ) (df n) with h2 | h2
            · left; exact ⟨hn, h2⟩
            · right; exact ⟨hn, h1, h2⟩
        have h_disj12 : Disjoint S1 (S2 ∪ S3) := by
          rw [Finset.disjoint_left]
          intro n hn1 hn23
          simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter] at hn1 hn23
          rcases hn23 with h2 | h3
          · linarith [hn1.2, h2.2, hδ_lt]
          · linarith [hn1.2, h3.2.1]
        have h_disj23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro n hn2 hn3
          simp only [S2, S3, Finset.mem_filter] at hn2 hn3
          linarith [hn2.2, hn3.2.2]
        have h_eq_union : S_m = S1 ∪ (S2 ∪ S3) := by
          refine Finset.Subset.antisymm h_part ?_
          exact Finset.union_subset (Finset.filter_subset _ _)
            (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        have hsum_split : ∑ n ∈ S_m, e (f n) =
            ∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n) + ∑ n ∈ S3, e (f n) := by
          rw [h_eq_union, Finset.sum_union h_disj12, Finset.sum_union h_disj23, add_assoc]
        -- Helper to bound |S| when |df b - df a| < δ for a, b ∈ S ⊆ Icc A C
        have h_gap_card : ∀ S : Finset ℤ, S ⊆ S_m →
            (∀ a ∈ S, ∀ b ∈ S, df b - df a < δ) → (S.card : ℝ) ≤ δ / lam + 1 := by
          intro S hS_sub hS_gap
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · simp; positivity
          · let a0 := S.min' hSne
            let a1 := S.max' hSne
            have ha0_mem : a0 ∈ S := Finset.min'_mem S hSne
            have ha1_mem : a1 ∈ S := Finset.max'_mem S hSne
            have ha0_AC := Finset.mem_Icc.mp (Finset.filter_subset _ _ (hS_sub ha0_mem))
            have ha1_AC := Finset.mem_Icc.mp (Finset.filter_subset _ _ (hS_sub ha1_mem))
            have ha01 : a0 ≤ a1 := Finset.min'_le S a1 ha1_mem
            have h_sub_Icc : S ⊆ Finset.Icc a0 a1 := fun x hx =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩
            have hcard_le : S.card ≤ (a1 - a0 + 1).toNat := by
              calc S.card ≤ (Finset.Icc a0 a1).card := Finset.card_le_card h_sub_Icc
                _ = (a1 - a0 + 1).toNat := by rw [Int.card_Icc]; ring_nf
            have h_mono := (hdf_mono a0 a1 ha0_AC.1 ha01 ha1_AC.2).1
            have h_gap := hS_gap a0 ha0_mem a1 ha1_mem
            have h_diff_le : ((a1 - a0 : ℤ) : ℝ) ≤ δ / lam := by
              rw [le_div_iff₀ hlam]
              linarith
            have hcard_real : (S.card : ℝ) ≤ ((a1 - a0 : ℤ) : ℝ) + 1 := by
              have : (S.card : ℤ) ≤ a1 - a0 + 1 := by
                have := (Int.ofNat_le.mpr hcard_le)
                rwa [Int.toNat_of_nonneg (by omega)] at this
              exact_mod_cast this
            linarith
        have hS1_bound : ‖∑ n ∈ S1, e (f n)‖ ≤ δ / lam + 1 := by
          calc ‖∑ n ∈ S1, e (f n)‖ ≤ ∑ _n ∈ S1, ‖e (f _n)‖ := norm_sum_le _ _
            _ = (S1.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := by
                apply h_gap_card S1 (Finset.filter_subset _ _)
                intro a ha b hb
                simp only [S1, S_m, Finset.mem_filter] at ha hb
                have ha_ge : (m : ℝ) ≤ df a := by
                  rw [← ha.1.2]; exact Int.floor_le (df a)
                linarith [hb.2]
        have hS2_bound : ‖∑ n ∈ S2, e (f n)‖ ≤ δ / lam + 1 := by
          calc ‖∑ n ∈ S2, e (f n)‖ ≤ ∑ _n ∈ S2, ‖e (f _n)‖ := norm_sum_le _ _
            _ = (S2.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := by
                apply h_gap_card S2 (Finset.filter_subset _ _)
                intro a ha b hb
                simp only [S2, S_m, Finset.mem_filter] at ha hb
                have hb_lt : df b < (m : ℝ) + 1 := by
                  rw [← hb.1.2]; exact Int.lt_floor_add_one (df b)
                linarith [ha.2]
        have hS3_bound : ‖∑ n ∈ S3, e (f n)‖ ≤ 3 / δ + 1 := by
          rcases S3.eq_empty_or_nonempty with hS3e | hS3ne
          · rw [hS3e, Finset.sum_empty, norm_zero]; positivity
          · let A' := S3.min' hS3ne
            let B' := S3.max' hS3ne
            have hA'_mem : A' ∈ S3 := Finset.min'_mem S3 hS3ne
            have hB'_mem : B' ∈ S3 := Finset.max'_mem S3 hS3ne
            have hAB' : A' ≤ B' := Finset.min'_le S3 B' hB'_mem
            have hA'_AC := Finset.mem_Icc.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hA'_mem))
            have hB'_AC := Finset.mem_Icc.mp (Finset.filter_subset _ _ (Finset.filter_subset _ _ hB'_mem))
            have hS3_eq : S3 = Finset.Icc A' B' := by
              ext n
              simp only [Finset.mem_Icc]
              constructor
              · intro hn; exact ⟨Finset.min'_le S3 n hn, Finset.le_max' S3 n hn⟩
              · rintro ⟨hn1, hn2⟩
                simp only [S3, S_m, Finset.mem_filter, Finset.mem_Icc] at hA'_mem hB'_mem ⊢
                have h_df_ge : (m : ℝ) + δ ≤ df n := by
                  have h1 := (hdf_mono A' n hA'_AC.1 hn1 (by omega)).1
                  have hnn : 0 ≤ ((n - A' : ℤ) : ℝ) * lam := by
                    have : (0 : ℝ) ≤ ((n - A' : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - A')
                    positivity
                  linarith [hA'_mem.2.1]
                have h_df_le : df n ≤ (m : ℝ) + 1 - δ := by
                  have h1 := (hdf_mono n B' (by omega) hn2 hB'_AC.2).1
                  have hnn : 0 ≤ ((B' - n : ℤ) : ℝ) * lam := by
                    have : (0 : ℝ) ≤ ((B' - n : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ B' - n)
                    positivity
                  linarith [hB'_mem.2.2]
                have h_floor : Int.floor (df n) = m := by
                  rw [Int.floor_eq_iff]
                  exact ⟨by linarith, by linarith⟩
                exact ⟨⟨⟨by omega, by omega⟩, h_floor⟩, h_df_ge, h_df_le⟩
            rw [hS3_eq]
            let f' : ℤ → ℝ := fun n => f (n : ℝ) - (m : ℝ) * (n : ℝ)
            have he_shift : ∀ n : ℤ, e (f (n : ℝ)) = e (f' n) := by
              intro n
              have : f (n : ℝ) = f' n + ((m * n : ℤ) : ℝ) := by
                dsimp [f']; push_cast; ring
              rw [this, e_int_add]
            have hsum_shift : ∑ n ∈ Finset.Icc A' B', e (f (n : ℝ)) =
                (∑ n ∈ Finset.Icc A' (B' + 1), e (f' n)) - e (f' (B' + 1)) := by
              have h_eq : Finset.Icc A' (B' + 1) = insert (B' + 1) (Finset.Icc A' B') := by
                ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
              rw [h_eq, Finset.sum_insert (by simp)]
              have hcongr : ∑ n ∈ Finset.Icc A' B', e (f (n : ℝ)) = ∑ n ∈ Finset.Icc A' B', e (f' n) :=
                Finset.sum_congr rfl fun n _ => he_shift n
              rw [hcongr]; ring
            rw [hsum_shift]
            have hkl : ‖∑ n ∈ Finset.Icc A' (B' + 1), e (f' n)‖ ≤ 3 / δ := by
              apply kusmin_landau f' A' (B' + 1) (by omega) hδ_pos (by linarith)
              · intro n hn
                simp only [Finset.mem_Icc, add_sub_cancel_right] at hn
                have hn_S3 : n ∈ S3 := by rw [hS3_eq]; exact Finset.mem_Icc.mpr hn
                simp only [S3, Finset.mem_filter] at hn_S3
                have hdf_eq : f' (n + 1) - f' n = df n - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                rw [hdf_eq]
                exact ⟨by linarith [hn_S3.2.1], by linarith [hn_S3.2.2]⟩
              · intro n1 n2 hn1 hn12 hn2
                simp only [add_sub_cancel_right] at hn2
                have hn1_AC : A ≤ n1 := by omega
                have hn2_AC : n2 ≤ C := by omega
                have h_eq1 : f' (n1 + 1) - f' n1 = df n1 - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                have h_eq2 : f' (n2 + 1) - f' n2 = df n2 - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                rw [h_eq1, h_eq2]
                have := (hdf_mono n1 n2 hn1_AC hn12 hn2_AC).1
                have hnn : 0 ≤ ((n2 - n1 : ℤ) : ℝ) * lam := by
                  have : (0 : ℝ) ≤ ((n2 - n1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n2 - n1)
                  positivity
                linarith
            calc ‖(∑ n ∈ Finset.Icc A' (B' + 1), e (f' n)) - e (f' (B' + 1))‖
                ≤ ‖∑ n ∈ Finset.Icc A' (B' + 1), e (f' n)‖ + ‖e (f' (B' + 1))‖ := norm_sub_le _ _
              _ ≤ 3 / δ + 1 := by rw [norm_e]; linarith
        have h_tri : ‖∑ n ∈ S_m, e (f n)‖ ≤ (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) := by
          rw [hsum_split]
          calc ‖∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n) + ∑ n ∈ S3, e (f n)‖
              ≤ ‖∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n)‖ + ‖∑ n ∈ S3, e (f n)‖ := norm_add_le _ _
            _ ≤ ‖∑ n ∈ S1, e (f n)‖ + ‖∑ n ∈ S2, e (f n)‖ + ‖∑ n ∈ S3, e (f n)‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) := by gcongr
        have h_alg : (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) ≤ 9 / Real.sqrt lam := by
          have hlam_eq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          have h1 : δ / lam = 1 / (2 * Real.sqrt lam) := by
            calc δ / lam = (Real.sqrt lam / 2) / (Real.sqrt lam * Real.sqrt lam) := by rw [hlam_eq]
              _ = 1 / (2 * Real.sqrt lam) := by field_simp [hsqrt_pos.ne']
          have h2 : 3 / δ = 6 / Real.sqrt lam := by
            dsimp [δ]; field_simp [hsqrt_pos.ne']; norm_num
          have h3 : (3 : ℝ) ≤ 2 / Real.sqrt lam := by
            rw [le_div_iff₀ hsqrt_pos]; linarith
          have h4 : 1 / (2 * Real.sqrt lam) + 1 / (2 * Real.sqrt lam) + 6 / Real.sqrt lam = 7 / Real.sqrt lam := by
            field_simp [hsqrt_pos.ne']; norm_num
          have h5 : 7 / Real.sqrt lam + 2 / Real.sqrt lam = 9 / Real.sqrt lam := by ring
          linarith [h1, h2, h3, h4, h5]
        exact h_tri.trans h_alg
      -- Combine over m ∈ Icc m0 m1 plus e(f B)
      have hsplit_B : Finset.Icc A B = insert B (Finset.Icc A C) := by
        ext n; simp only [Finset.mem_insert, Finset.mem_Icc, C]; omega
      have h_sum_B : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
          1 + ∑ m ∈ Finset.Icc m0 m1,
            ‖∑ n ∈ (Finset.Icc A C).filter (fun n => Int.floor (df n) = m), e (f n)‖ := by
        rw [hsplit_B, Finset.sum_insert (by simp [C])]
        calc ‖e (f B) + ∑ n ∈ Finset.Icc A C, e (f n)‖
            ≤ ‖e (f B)‖ + ‖∑ n ∈ Finset.Icc A C, e (f n)‖ := norm_add_le _ _
          _ = 1 + ‖∑ n ∈ Finset.Icc A C, e (f n)‖ := by rw [norm_e]
          _ = 1 + ‖∑ m ∈ Finset.Icc m0 m1,
                ∑ n ∈ (Finset.Icc A C).filter (fun n => Int.floor (df n) = m), e (f n)‖ := by
              congr 2
              exact (Finset.sum_fiberwise_of_maps_to hm_range (fun n => e (f n))).symm
          _ ≤ 1 + ∑ m ∈ Finset.Icc m0 m1,
                ‖∑ n ∈ (Finset.Icc A C).filter (fun n => Int.floor (df n) = m), e (f n)‖ := by
              gcongr; exact norm_sum_le _ _
      have hm_card : ((Finset.Icc m0 m1).card : ℝ) ≤ α * lam * N + 2 := by
        have hcard : (Finset.Icc m0 m1).card = (m1 - m0 + 1).toNat := by
          rw [Int.card_Icc]; ring_nf
        have h_df_CA : df C - df A ≤ ((C - A : ℤ) : ℝ) * (α * lam) :=
          (hdf_mono A C le_rfl hAC le_rfl).2
        have h_m1_le : (m1 : ℝ) ≤ df C := Int.floor_le (df C)
        have h_dfA_lt : df A < (m0 : ℝ) + 1 := Int.lt_floor_add_one (df A)
        have h_CA_le : ((C - A : ℤ) : ℝ) ≤ N := by
          dsimp [N, C]; exact_mod_cast (by omega : B - 1 - A ≤ B - A + 1)
        have h_m_diff : (m1 : ℝ) - (m0 : ℝ) + 1 ≤ α * lam * N + 2 := by
          have : ((C - A : ℤ) : ℝ) * (α * lam) ≤ N * (α * lam) := by gcongr
          linarith
        have h_eq : ((Finset.Icc m0 m1).card : ℤ) = m1 - m0 + 1 := by
          rw [hcard, Int.toNat_of_nonneg (by omega)]
        have h_eq_r : ((Finset.Icc m0 m1).card : ℝ) = (m1 : ℝ) - (m0 : ℝ) + 1 := by
          exact_mod_cast h_eq
        linarith
      calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
          ≤ 1 + ∑ m ∈ Finset.Icc m0 m1,
              ‖∑ n ∈ (Finset.Icc A C).filter (fun n => Int.floor (df n) = m), e (f n)‖ := h_sum_B
        _ ≤ 1 + ∑ _m ∈ Finset.Icc m0 m1, (9 / Real.sqrt lam) := by
            gcongr with m hm
            exact hm_bound m hm
        _ = 1 + ((Finset.Icc m0 m1).card : ℝ) * (9 / Real.sqrt lam) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 + (α * lam * N + 2) * (9 / Real.sqrt lam) := by
            gcongr
        _ = 1 + 9 * α * N * (lam / Real.sqrt lam) + 18 / Real.sqrt lam := by ring
        _ = 1 + 9 * α * N * Real.sqrt lam + 18 / Real.sqrt lam := by
            congr 2; congr 1
            calc lam / Real.sqrt lam
                = (Real.sqrt lam * Real.sqrt lam) / Real.sqrt lam := by rw [Real.mul_self_sqrt hlam.le]
              _ = Real.sqrt lam := by field_simp [hsqrt_pos.ne']
        _ ≤ 10 * α * N * Real.sqrt lam + 20 / Real.sqrt lam := by
            have h1_le : (1 : ℝ) ≤ 2 / Real.sqrt lam := by
              rw [le_div_iff₀ hsqrt_pos]; linarith
            have h_main : 9 * α * N * Real.sqrt lam ≤ 10 * α * N * Real.sqrt lam := by
              have hnn : 0 ≤ α * N * Real.sqrt lam := by positivity
              linarith
            have h20 : 18 / Real.sqrt lam + 2 / Real.sqrt lam = 20 / Real.sqrt lam := by ring
            linarith [h1_le, h_main, h20]

lemma sum_Icc_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (H : ℕ) (hH : 2 ≤ H) :
    ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p) ≤ 3 * (H : ℝ) ^ (1 - p) := by
  have hsplit : Finset.Icc (1 : ℤ) ((H : ℤ) - 1) = insert 1 (Finset.Icc (2 : ℤ) ((H : ℤ) - 1)) := by
    ext r; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h1_le : ((1 : ℤ) : ℝ) ^ (-p) ≤ (H : ℝ) ^ (1 - p) := by
    simp only [Int.cast_one, Real.one_rpow]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ H)) (by linarith)
  have hint_step : ∀ r ∈ Finset.Icc (2 : ℤ) ((H : ℤ) - 1),
      (r : ℝ) ^ (-p) ≤ ∫ u in ((r : ℝ) - 1)..(r : ℝ), u ^ (-p) := by
    intro r hr
    simp only [Finset.mem_Icc] at hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      linarith
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc ((r : ℝ) - 1) (r : ℝ)) := by
      intro u hu
      exact (Real.continuousAt_rpow_const u (-p) (Or.inl (lt_of_lt_of_le hr1_pos hu.1).ne')).continuousWithinAt
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume ((r : ℝ) - 1) (r : ℝ) :=
      hcont.intervalIntegrable_of_Icc (by linarith)
    have hmono : ∀ u ∈ Set.Icc ((r : ℝ) - 1) (r : ℝ), (r : ℝ) ^ (-p) ≤ u ^ (-p) := by
      intro u hu
      exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hr1_pos hu.1) hu.2 (by linarith)
    have hlb := intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) ((r : ℝ) - 1) (r : ℝ)) hint hmono
    simpa using hlb
  have hsum_int : ∑ r ∈ Finset.Icc (2 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p) ≤
      ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) := by
    calc ∑ r ∈ Finset.Icc (2 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p)
        ≤ ∑ r ∈ Finset.Icc (2 : ℤ) ((H : ℤ) - 1), ∫ u in ((r : ℝ) - 1)..(r : ℝ), u ^ (-p) :=
          Finset.sum_le_sum hint_step
      _ = ∫ u in (1 : ℝ)..((H : ℤ) - 1 : ℝ), u ^ (-p) := by
          have hcard : Finset.Icc (2 : ℤ) ((H : ℤ) - 1) =
              Finset.image (fun k : ℕ => 2 + (k : ℤ)) (Finset.range (H - 2)) := by
            ext m
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            constructor
            · intro hm; refine ⟨(m - 2).toNat, ?_, ?_⟩ <;> omega
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hcard, Finset.sum_image (fun x _ y _ hxy => by omega)]
          have h_sum_adj : ∀ m : ℕ, m ≤ H - 2 →
              ∑ k ∈ Finset.range m, ∫ u in (1 + (k : ℝ))..(2 + (k : ℝ)), u ^ (-p) =
                ∫ u in (1 : ℝ)..(1 + (m : ℝ)), u ^ (-p) := by
            intro m _
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [Finset.sum_range_succ, ihm (by omega)]
              have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume 1 (1 + (m : ℝ)) := by
                have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 (1 + (m : ℝ))) := fun u hu =>
                  (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
                exact hcont.intervalIntegrable_of_Icc (by linarith)
              have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume (1 + (m : ℝ)) (2 + (m : ℝ)) := by
                have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc (1 + (m : ℝ)) (2 + (m : ℝ))) := fun u hu =>
                  (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
                exact hcont.intervalIntegrable_of_Icc (by linarith)
              have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
              rw [hadj]
              congr 1; push_cast; ring
          have heq_sub : ∑ k ∈ Finset.range (H - 2), ∫ u in (((2 + (k : ℤ) : ℤ) : ℝ) - 1)..((2 + (k : ℤ) : ℤ) : ℝ), u ^ (-p) =
              ∑ k ∈ Finset.range (H - 2), ∫ u in (1 + (k : ℝ))..(2 + (k : ℝ)), u ^ (-p) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1 <;> (push_cast; ring)
          rw [heq_sub, h_sum_adj (H - 2) le_rfl]
          congr 1
          have : ((H : ℤ) - 1 : ℝ) = (H : ℝ) - 1 := by push_cast; rfl
          have h1H : (H : ℝ) - 1 = 1 + ((H - 2 : ℕ) : ℝ) := by
            have hnat : (H : ℤ) - 1 = 1 + ((H - 2 : ℕ) : ℤ) := by omega
            exact_mod_cast hnat
          push_cast; linarith
      _ ≤ ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) := by
          have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume 1 ((H : ℝ) - 1) := by
            have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 ((H : ℝ) - 1)) := fun u hu =>
              (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc (by linarith)
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume ((H : ℝ) - 1) (H : ℝ) := by
            have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc ((H : ℝ) - 1) (H : ℝ)) := fun u hu =>
              (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc (by linarith)
          have hnn : 0 ≤ ∫ u in ((H : ℝ) - 1)..(H : ℝ), u ^ (-p) :=
            intervalIntegral.integral_nonneg (by linarith) (fun u hu => Real.rpow_nonneg (by linarith [hu.1]) _)
          have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hcast : ((H : ℤ) : ℝ) - 1 = (H : ℝ) - 1 := by push_cast; rfl
          rw [hcast]
          linarith
  have hint_eval : ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) ≤ 2 * (H : ℝ) ^ (1 - p) := by
    have h1p : -p + 1 ≠ 0 := by linarith
    have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) (H : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (-p + 1) / (-p + 1)) (u ^ (-p)) u := by
      intro u hu
      rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ H))] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hd := Real.hasDerivAt_rpow_const (p := -p + 1) (Or.inl hu0)
      have hd' := hd.div_const (-p + 1)
      simpa [add_sub_cancel_right, mul_div_cancel_left₀ _ h1p] using hd'
    have hint_all : IntervalIntegrable (fun u : ℝ => u ^ (-p)) MeasureTheory.volume 1 (H : ℝ) := by
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 (H : ℝ)) := fun u hu =>
        (Real.continuousAt_rpow_const u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : 1 ≤ H))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_all]
    have h_eq : -p + 1 = 1 - p := by ring
    rw [h_eq, Real.one_rpow]
    have h1p_ge : 1 / 2 ≤ 1 - p := by linarith
    have hH_pos : 0 ≤ (H : ℝ) ^ (1 - p) := by positivity
    calc ((H : ℝ) ^ (1 - p) / (1 - p) - 1 / (1 - p))
        ≤ (H : ℝ) ^ (1 - p) / (1 - p) := sub_le_self _ (by positivity)
      _ ≤ (H : ℝ) ^ (1 - p) / (1 / 2) := div_le_div_of_nonneg_left hH_pos (by norm_num) h1p_ge
      _ = 2 * (H : ℝ) ^ (1 - p) := by ring
  linarith

/-- Van der Corput j-th derivative test for j ≥ 2. -/
lemma vdC_deriv_test : ∀ j : ℕ, 2 ≤ j → ∀ α : ℝ, 1 ≤ α →
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam →
      ∀ (f : ℝ → ℝ),
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) f x) →
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ α * lam) →
        ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
          C * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
            ((B - A + 1 : ℤ) : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              lam ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ))) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro α hα
    refine ⟨20 * α, by positivity, ?_⟩
    intro A B hAB lam hlam f hf_cd hf_bd
    have h2 := vdC_second_deriv α hα A B hAB lam hlam f hf_cd hf_bd
    have hpow2 : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
    have hpow0 : ((2 ^ (2 - 2) : ℕ) : ℝ) = 1 := by norm_num
    rw [hpow2, hpow0, div_self (by norm_num), sub_self, Real.rpow_zero, one_mul,
      Real.sqrt_eq_rpow] at *
    have hneg_half : lam ^ (-1 / (2 : ℝ)) = 1 / lam ^ (1 / (2 : ℝ)) := by
      rw [neg_div, Real.rpow_neg hlam.le, ← one_div]
    rw [hneg_half]
    have h_α_le : 20 ≤ 20 * α := by linarith
    have h1 : 10 * α * ((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ)) ≤
        20 * α * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ))) := by
      have hnn : 0 ≤ ((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ)) := by positivity
      nlinarith
    have h2' : 20 / lam ^ (1 / (2 : ℝ)) ≤ 20 * α * (1 / lam ^ (1 / (2 : ℝ))) := by
      rw [div_eq_mul_one_div]
      have hnn : 0 ≤ 1 / lam ^ (1 / (2 : ℝ)) := by positivity
      nlinarith
    linarith
  | succ j hj ih =>
    intro α hα
    obtain ⟨Cj, hCj_pos, hCj⟩ := ih α hα
    let C : ℝ := max 2 (2 + 2 * Real.sqrt Cj + Real.sqrt (24 * Cj))
    have hC_ge2 : 2 ≤ C := le_max_left _ _
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, ?_⟩
    intro A B hAB lam hlam f hf_cd hf_bd
    set N : ℝ := ((B - A + 1 : ℤ) : ℝ)
    have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : (1 : ℤ) ≤ B - A + 1)
    have hN_pos : 0 < N := by linarith
    let D : ℝ := ((2 ^ j - 2 : ℕ) : ℝ)
    have h2j_ge4 : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have hD_ge2 : 2 ≤ D := by
      dsimp [D]
      exact_mod_cast (by omega : 2 ≤ 2 ^ j - 2)
    have hD_pos : 0 < D := by linarith
    have hD1_eq : ((2 ^ (j + 1) - 2 : ℕ) : ℝ) = 2 * (D + 1) := by
      have hnat : 2 ^ (j + 1) - 2 = 2 * (2 ^ j - 2 + 1) := by
        rw [pow_succ]; omega
      dsimp [D]
      exact_mod_cast hnat
    have h2jm1_eq : ((2 ^ (j + 1 - 2) : ℕ) : ℝ) = 2 * ((2 ^ (j - 2) : ℕ) : ℝ) := by
      have hnat : 2 ^ (j + 1 - 2) = 2 * 2 ^ (j - 2) := by
        rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]; ring
      exact_mod_cast hnat
    have htri : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
          ≤ ∑ _n ∈ Finset.Icc A B, ‖e (f _n)‖ := norm_sum_le _ _
        _ = ((Finset.Icc A B).card : ℝ) := by simp [norm_e]
        _ = N := by
            have hcard : (Finset.Icc A B).card = (B - A + 1).toNat := by
              rw [Int.card_Icc]; ring_nf
            rw [hcard, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [hD1_eq]
    let H0 : ℝ := lam ^ (-1 / (D + 1))
    have hH0_pos : 0 < H0 := Real.rpow_pos_of_pos hlam _
    have h_rhs_nonneg1 : 0 ≤ N * lam ^ (1 / (2 * (D + 1))) := by positivity
    have h_rhs_nonneg2 : 0 ≤ N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) := by
      positivity
    by_cases hH0_lt2 : H0 < 2
    · -- Case 1: H0 < 2 => lam^(-1/(D+1)) < 2 => 1 ≤ 2 * lam^(1/(2*(D+1)))
      have h_lam_inv : lam ^ (-1 / (D + 1)) < 2 := hH0_lt2
      have h_pow_half : (lam ^ (-1 / (D + 1))) ^ (1 / (2 : ℝ)) ≤ 2 ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow hH0_pos.le h_lam_inv.le (by norm_num)
      have h_eq_pow : (lam ^ (-1 / (D + 1))) ^ (1 / (2 : ℝ)) = lam ^ (-1 / (2 * (D + 1))) := by
        rw [← Real.rpow_mul hlam.le]
        congr 1; field_simp
      rw [h_eq_pow] at h_pow_half
      have h_inv_le : 1 ≤ 2 * lam ^ (1 / (2 * (D + 1))) := by
        have h2_le : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow]
          nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have hpos_p : 0 < lam ^ (1 / (2 * (D + 1))) := by positivity
        have hneg_eq : lam ^ (-1 / (2 * (D + 1))) = 1 / lam ^ (1 / (2 * (D + 1))) := by
          rw [neg_div, Real.rpow_neg hlam.le, ← one_div]
        rw [hneg_eq, one_div_le hpos_p (by positivity)] at h_pow_half
        rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
        calc 1 / (2 : ℝ) ≤ 1 / (2 : ℝ) ^ (1 / (2 : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) h2_le
          _ ≤ lam ^ (1 / (2 * (D + 1))) := h_pow_half
      calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
          ≤ N := htri
        _ ≤ N * (2 * lam ^ (1 / (2 * (D + 1)))) := le_mul_of_one_le_right hN_pos.le h_inv_le
        _ = 2 * (N * lam ^ (1 / (2 * (D + 1)))) := by ring
        _ ≤ C * (N * lam ^ (1 / (2 * (D + 1))) +
              N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
            have h1 : 2 * (N * lam ^ (1 / (2 * (D + 1)))) ≤ C * (N * lam ^ (1 / (2 * (D + 1)))) := by
              gcongr
            linarith [mul_nonneg hC_pos.le h_rhs_nonneg2]
    · push Not at hH0_lt2
      by_cases hN_lt_H0 : N < H0
      · -- Case 2: N < H0 => N^(1/2^(j-1)) ≤ N^(1/2) ≤ H0^(1/2) = lam^(-1/(2*(D+1)))
        have h2jm1_ge2 : (2 : ℝ) ≤ ((2 ^ (j + 1 - 2) : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ (j + 1 - 2) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1 - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hexp_le : 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2jm1_ge2
        have hN_pow_le : N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) ≤ N ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN_ge1 hexp_le
        have hNH0 : N ^ (1 / (2 : ℝ)) ≤ H0 ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow hN_pos.le hN_lt_H0.le (by norm_num)
        have hH0_half : H0 ^ (1 / (2 : ℝ)) = lam ^ (-1 / (2 * (D + 1))) := by
          dsimp [H0]
          rw [← Real.rpow_mul hlam.le]
          congr 1; field_simp
        have hN_split : N = N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
            N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) := by
          rw [← Real.rpow_add hN_pos]
          simp
        calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
            ≤ N := htri
          _ = N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) := hN_split
          _ ≤ N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) := by
              gcongr
              exact hN_pow_le.trans (hNH0.trans_eq hH0_half)
          _ ≤ C * (N * lam ^ (1 / (2 * (D + 1))) +
                N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
              have h1 : 1 ≤ C := by linarith
              have h2 : N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) ≤
                  C * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) :=
                le_mul_of_one_le_left h_rhs_nonneg2 h1
              linarith [mul_nonneg hC_pos.le h_rhs_nonneg1]
      · -- Case 3: 2 ≤ H0 ≤ N
        push Not at hN_lt_H0
        let H := Nat.floor H0
        have hH_ge2 : 2 ≤ H := Nat.le_floor hH0_lt2
        have hH_ge1 : 1 ≤ H := by omega
        have hH_le_H0 : (H : ℝ) ≤ H0 := Nat.floor_le hH0_pos.le
        have hH_ge_half : H0 / 2 ≤ (H : ℝ) := by
          have := Nat.sub_one_lt_floor H0
          linarith
        have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
        have hH_le_N : (H : ℤ) ≤ B - A + 1 := by
          have : ((H : ℤ) : ℝ) ≤ ((B - A + 1 : ℤ) : ℝ) := hH_le_H0.trans hN_lt_H0
          exact_mod_cast this
        have h_vdC := weyl_vdC_ineq (fun n => f (n : ℝ)) A B hAB H hH_ge1 hH_le_N
        have hr_bound : ∀ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ n ∈ Finset.Icc A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ ≤
              Cj * (N * ((r : ℝ) * lam) ^ (1 / D) +
                N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D)) := by
          intro r hr
          simp only [Finset.mem_Icc] at hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
          have hABr : A ≤ B - r := by omega
          let g_r : ℝ → ℝ := fun y => f (y + (r : ℝ)) - f y
          have hg_eq : ∑ n ∈ Finset.Icc A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ)) =
              ∑ n ∈ Finset.Icc A (B - r), e (g_r (n : ℝ)) := by
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp [g_r]; push_cast; rfl
          rw [hg_eq]
          have hg_cd : ∀ x ∈ Set.Icc (A : ℝ) ((B - r : ℤ) : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) g_r x := by
            intro x hx
            have hx2 : x ≤ (B : ℝ) - (r : ℝ) := by
              have h2 := hx.2
              push_cast at h2
              exact h2
            have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y => f (y + (r : ℝ))) x := by
              apply contDiffAt_comp_add_const
              have hmem : x + (r : ℝ) ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨by linarith [hx.1], by linarith⟩
              exact (hf_cd _ hmem).of_le (by norm_cast; omega)
            have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) f x := by
              have hmem : x ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨hx.1, by linarith⟩
              exact (hf_cd _ hmem).of_le (by norm_cast; omega)
            exact h1.sub h2
          have hg_bd : ∀ x ∈ Set.Icc (A : ℝ) ((B - r : ℤ) : ℝ),
              (r : ℝ) * lam ≤ iteratedDeriv j g_r x ∧ iteratedDeriv j g_r x ≤ α * ((r : ℝ) * lam) := by
            intro x hx
            have hx2 : x + (r : ℝ) ≤ (B : ℝ) := by
              have : x ≤ ((B - r : ℤ) : ℝ) := hx.2
              push_cast at this; linarith
            have hint_eq := iteratedDeriv_diff_eq_integral (j := j) (f := f) (a := (A : ℝ)) (b := (B : ℝ))
              hr_pos.le hf_cd hx.1 hx2
            change iteratedDeriv j g_r x = ∫ u in (0 : ℝ)..(r : ℝ), iteratedDeriv (j + 1) f (x + u) at hint_eq
            rw [hint_eq]
            have hint_u : IntervalIntegrable (fun u => iteratedDeriv (j + 1) f (x + u))
                MeasureTheory.volume 0 (r : ℝ) := by
              have hcont : ContinuousOn (fun u => iteratedDeriv (j + 1) f (x + u))
                  (Set.Icc 0 (r : ℝ)) := by
                intro u hu
                have hmem : x + u ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩
                have hca := continuousAt_iteratedDeriv_of_contDiffAt (hf_cd _ hmem)
                exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
              exact hcont.intervalIntegrable_of_Icc hr_pos.le
            constructor
            · have hlb := intervalIntegral.integral_mono_on hr_pos.le
                (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (r : ℝ)) hint_u
                (fun u hu => (hf_bd _ ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩).1)
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlb
              exact hlb
            · have hub := intervalIntegral.integral_mono_on hr_pos.le hint_u
                (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 (r : ℝ))
                (fun u hu => (hf_bd _ ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩).2)
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
              linarith
          have h_ih := hCj A (B - r) hABr ((r : ℝ) * lam) (mul_pos hr_pos hlam) g_r hg_cd hg_bd
          set Nr : ℝ := (((B - r) - A + 1 : ℤ) : ℝ)
          have hNr_ge1 : 1 ≤ Nr := by dsimp [Nr]; exact_mod_cast (by omega : (1 : ℤ) ≤ (B - r) - A + 1)
          have hNr_le : Nr ≤ N := by dsimp [Nr, N]; exact_mod_cast (by omega : (B - r) - A + 1 ≤ B - A + 1)
          have h_mon : Nr * ((r : ℝ) * lam) ^ (1 / D) +
              Nr ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D) ≤
              N * ((r : ℝ) * lam) ^ (1 / D) +
              N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D) := by
            have h2jm2_ge1 : (1 : ℝ) ≤ ((2 ^ (j - 2) : ℕ) : ℝ) := by
              exact_mod_cast Nat.one_le_pow (j - 2) 2 (by norm_num)
            have hexp_nn : 0 ≤ 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) := by
              have : 1 / ((2 ^ (j - 2) : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h2jm2_ge1 (by positivity)
              linarith
            have hNr_pow : Nr ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) ≤
                N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hNr_le hexp_nn
            gcongr
          exact h_ih.trans (by gcongr)
        -- Sum over r ∈ Icc 1 (H - 1)
        have hsum_pos_pow : ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) ≤
            (H : ℝ) * (H : ℝ) ^ (1 / D) := by
          have hterm : ∀ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) ≤ (H : ℝ) ^ (1 / D) := by
            intro r hr
            simp only [Finset.mem_Icc] at hr
            exact Real.rpow_le_rpow (by exact_mod_cast (by omega : 0 ≤ r))
              (by exact_mod_cast (by omega : r ≤ (H : ℤ))) (by positivity)
          calc ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D)
              ≤ ∑ _r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (H : ℝ) ^ (1 / D) := Finset.sum_le_sum hterm
            _ = ((Finset.Icc (1 : ℤ) ((H : ℤ) - 1)).card : ℝ) * (H : ℝ) ^ (1 / D) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (H : ℝ) * (H : ℝ) ^ (1 / D) := by
                gcongr
                have hcard : (Finset.Icc (1 : ℤ) ((H : ℤ) - 1)).card = H - 1 := by
                  rw [Int.card_Icc]; omega
                rw [hcard]
                exact_mod_cast (Nat.sub_le H 1)
        have hsum_neg_pow : ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-1 / D) ≤
            3 * (H : ℝ) ^ (1 - 1 / D) := by
          simpa [neg_div] using sum_Icc_rpow_neg_le (one_div_pos.mpr hD_pos)
            (one_div_le_one_div_of_le (by norm_num) hD_ge2 |>.trans (by norm_num)) H hH_ge2
        have h_sum_r_le : ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
              ‖∑ n ∈ Finset.Icc A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ ≤
            Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
              3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)) := by
          calc ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
                ‖∑ n ∈ Finset.Icc A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖
              ≤ ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
                  Cj * (N * ((r : ℝ) * lam) ^ (1 / D) +
                    N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D)) :=
                Finset.sum_le_sum hr_bound
            _ = Cj * (N * lam ^ (1 / D) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) +
                  N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) *
                    ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-1 / D)) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib]
                congr 1; congr 1
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by linarith [(Finset.mem_Icc.mp hr).1] : 0 ≤ r)
                  rw [Real.mul_rpow hr_nn hlam.le]; ring
                · rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by linarith [(Finset.mem_Icc.mp hr).1] : 0 ≤ r)
                  rw [Real.mul_rpow hr_nn hlam.le]; ring
            _ ≤ Cj * (N * lam ^ (1 / D) * ((H : ℝ) * (H : ℝ) ^ (1 / D)) +
                  N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (3 * (H : ℝ) ^ (1 - 1 / D))) := by
                gcongr
            _ = Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
                  3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)) := by
                ring
        -- Simplify H powers using H0 / 2 ≤ H ≤ H0 and H0 = lam^(-1/(D+1))
        have hD1_ne : 1 + (-1 / (D + 1)) ≠ 0 := by
          have h1 : 1 + (-1 / (D + 1)) = D / (D + 1) := by
            have : 0 < D + 1 := by linarith
            field_simp; ring
          rw [h1]; positivity
        have hlam_H0 : (lam * H0) ^ (1 / D) = lam ^ (1 / (D + 1)) := by
          dsimp [H0]
          rw [← Real.rpow_one_add' hlam.le hD1_ne, ← Real.rpow_mul hlam.le]
          congr 1; field_simp; ring
        have hlam_H0_neg : (lam * H0) ^ (-1 / D) = lam ^ (-1 / (D + 1)) := by
          dsimp [H0]
          rw [← Real.rpow_one_add' hlam.le hD1_ne, ← Real.rpow_mul hlam.le]
          congr 1; field_simp; ring
        have h_term1 : 2 * N ^ 2 / (H : ℝ) ≤ 4 * N ^ 2 * lam ^ (1 / (D + 1)) := by
          have h1 : 1 / (H : ℝ) ≤ 2 / H0 := by
            rw [div_le_div_iff₀ hH_pos hH0_pos]; linarith
          have h2 : 1 / H0 = lam ^ (1 / (D + 1)) := by
            dsimp [H0]; rw [neg_div, Real.rpow_neg hlam.le, one_div, inv_inv]
          calc 2 * N ^ 2 / (H : ℝ) = 2 * N ^ 2 * (1 / (H : ℝ)) := by ring
            _ ≤ 2 * N ^ 2 * (2 / H0) := by gcongr
            _ = 4 * N ^ 2 * lam ^ (1 / (D + 1)) := by rw [← h2]; ring
        have h_term2 : (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) ≤
            4 * Cj * N ^ 2 * lam ^ (1 / (D + 1)) := by
          have h_eq : (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) =
              4 * Cj * N ^ 2 * (lam * (H : ℝ)) ^ (1 / D) := by
            rw [Real.mul_rpow hlam.le hH_pos.le]
            field_simp [hH_pos.ne']
          have h_le : (lam * (H : ℝ)) ^ (1 / D) ≤ (lam * H0) ^ (1 / D) := by
            apply Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
          rw [h_eq, ← hlam_H0]
          gcongr
        have h_term3 : (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) ≤
            24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
          have hH_split : (H : ℝ) ^ (1 - 1 / D) / (H : ℝ) = (H : ℝ) ^ (-1 / D) := by
            rw [sub_eq_add_neg, Real.rpow_add hH_pos, Real.rpow_one]
            field_simp [hH_pos.ne']
          have hN_pow : N * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) =
              N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
            conv_lhs => congr; rw [← Real.rpow_one N]
            rw [← Real.rpow_add hN_pos]
            congr 1; ring
          have h_eq : (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) =
              12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (lam * (H : ℝ)) ^ (-1 / D) := by
            rw [Real.mul_rpow hlam.le hH_pos.le]
            calc (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)))
                = 12 * Cj * (N * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ))) *
                    (lam ^ (-1 / D) * ((H : ℝ) ^ (1 - 1 / D) / (H : ℝ))) := by ring
              _ = 12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    (lam ^ (-1 / D) * (H : ℝ) ^ (-1 / D)) := by rw [hN_pow, hH_split]
          have h_le : (lam * (H : ℝ)) ^ (-1 / D) ≤ 2 * (lam * H0) ^ (-1 / D) := by
            have h_half : (lam * (H0 / 2)) ^ (-1 / D) = (2 : ℝ) ^ (1 / D) * (lam * H0) ^ (-1 / D) := by
              rw [show lam * (H0 / 2) = (2 : ℝ)⁻¹ * (lam * H0) by ring,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]
              ring_nf
            have h_mon : (lam * (H : ℝ)) ^ (-1 / D) ≤ (lam * (H0 / 2)) ^ (-1 / D) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have h2D_le2 : (2 : ℝ) ^ (1 / D) ≤ 2 := by
              calc (2 : ℝ) ^ (1 / D) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                      have : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD_ge2
                      linarith)
                _ = 2 := Real.rpow_one 2
            calc (lam * (H : ℝ)) ^ (-1 / D) ≤ (2 : ℝ) ^ (1 / D) * (lam * H0) ^ (-1 / D) :=
                  h_mon.trans_eq h_half
              _ ≤ 2 * (lam * H0) ^ (-1 / D) := by gcongr
          rw [h_eq, ← hlam_H0_neg]
          have h_mul : 12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (lam * (H : ℝ)) ^ (-1 / D) ≤
              12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (2 * (lam * H0) ^ (-1 / D)) := by
            gcongr
          linarith
        have h_sq_bound : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2 ≤
            (4 + 4 * Cj) * N ^ 2 * lam ^ (1 / (D + 1)) +
              24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
          calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2
              ≤ 2 * N ^ 2 / (H : ℝ) +
                  4 * N / (H : ℝ) * ∑ r ∈ Finset.Icc (1 : ℤ) ((H : ℤ) - 1),
                    ‖∑ n ∈ Finset.Icc A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ := h_vdC
            _ ≤ 2 * N ^ 2 / (H : ℝ) +
                  (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
                    3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) := by
                gcongr
            _ = 2 * N ^ 2 / (H : ℝ) +
                  (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) +
                  (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) := by ring
            _ ≤ 4 * N ^ 2 * lam ^ (1 / (D + 1)) +
                  4 * Cj * N ^ 2 * lam ^ (1 / (D + 1)) +
                  24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
                gcongr
            _ = (4 + 4 * Cj) * N ^ 2 * lam ^ (1 / (D + 1)) +
                  24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by ring
        -- Take square root
        have h_sqrt_main : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
            (2 + 2 * Real.sqrt Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
              Real.sqrt (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                lam ^ (-1 / (2 * (D + 1)))) := by
          have h_rhs1_sq : (N * lam ^ (1 / (2 * (D + 1)))) ^ 2 = N ^ 2 * lam ^ (1 / (D + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]
            congr 1; congr 1; push_cast; field_simp
          have h_rhs2_sq : (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) ^ 2 =
              N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast (N ^ _), ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul hlam.le]
            congr 1
            · congr 1; rw [h2jm1_eq]; push_cast; field_simp
            · congr 1; push_cast; field_simp
          have h_sum_sq : ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2 ≤
              ((2 + 2 * Real.sqrt Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
                Real.sqrt (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                  lam ^ (-1 / (2 * (D + 1))))) ^ 2 := by
            have h_ab : (4 + 4 * Cj : ℝ) ≤ (2 + 2 * Real.sqrt Cj) ^ 2 := by
              have hsq : Real.sqrt Cj ^ 2 = Cj := Real.sq_sqrt hCj_pos.le
              have hnn : 0 ≤ Real.sqrt Cj := Real.sqrt_nonneg Cj
              nlinarith only [hsq, hnn]
            have h_cd : (24 * Cj : ℝ) = (Real.sqrt (24 * Cj)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
            set U1 := N * lam ^ (1 / (2 * (D + 1)))
            set U2 := N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))
            set A_c := (2 + 2 * Real.sqrt Cj) * U1
            set B_c := Real.sqrt (24 * Cj) * U2
            have hnn1 : 0 ≤ A_c := by positivity
            have hnn2 : 0 ≤ B_c := by positivity
            calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ^ 2
                ≤ (4 + 4 * Cj) * U1 ^ 2 + 24 * Cj * U2 ^ 2 := by
                  rw [h_rhs1_sq, h_rhs2_sq]; simpa only [mul_assoc] using h_sq_bound
              _ ≤ (2 + 2 * Real.sqrt Cj) ^ 2 * U1 ^ 2 + (Real.sqrt (24 * Cj)) ^ 2 * U2 ^ 2 := by
                  rw [← h_cd]; gcongr
              _ = A_c ^ 2 + B_c ^ 2 := by ring
              _ ≤ (A_c + B_c) ^ 2 := by nlinarith only [hnn1, hnn2]
          exact le_of_sq_le_sq h_sum_sq (by positivity)
        have hC_ge : 2 + 2 * Real.sqrt Cj + Real.sqrt (24 * Cj) ≤ C := le_max_right _ _
        calc ‖∑ n ∈ Finset.Icc A B, e (f n)‖
            ≤ (2 + 2 * Real.sqrt Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
                Real.sqrt (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                  lam ^ (-1 / (2 * (D + 1)))) := h_sqrt_main
          _ ≤ C * (N * lam ^ (1 / (2 * (D + 1)))) +
                C * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
              have h1 : 2 + 2 * Real.sqrt Cj ≤ C := by
                have : 0 ≤ Real.sqrt (24 * Cj) := Real.sqrt_nonneg _
                linarith
              have h2 : Real.sqrt (24 * Cj) ≤ C := by
                have : 0 ≤ 2 + 2 * Real.sqrt Cj := by positivity
                linarith
              gcongr
          _ = C * (N * lam ^ (1 / (2 * (D + 1))) +
                N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by ring

/-! ### Part 2b: Mean-value bound for non-integer exponents `l > 1` -/

lemma contDiffAt_rpow_const_pos {l : ℝ} {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y ^ l) x :=
  Real.contDiffAt_rpow_const_of_ne hx.ne'

lemma iteratedDeriv_rpow_const_pos (l : ℝ) : ∀ (j : ℕ) (x : ℝ), 0 < x →
    iteratedDeriv j (fun y : ℝ => y ^ l) x =
      (∏ i ∈ Finset.range j, (l - (i : ℝ))) * x ^ (l - (j : ℝ))
  | 0, x, _ => by simp [iteratedDeriv_zero]
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => y ^ l) =ᶠ[nhds x]
        fun y : ℝ => (∏ i ∈ Finset.range j, (l - (i : ℝ))) * y ^ (l - (j : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact iteratedDeriv_rpow_const_pos l j y hy
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => (∏ i ∈ Finset.range j, (l - (i : ℝ))) * y ^ (l - (j : ℝ)))
        ((∏ i ∈ Finset.range j, (l - (i : ℝ))) * ((l - (j : ℝ)) * x ^ (l - (j : ℝ) - 1))) x :=
      (Real.hasDerivAt_rpow_const (p := l - (j : ℝ)) (Or.inl hx.ne')).const_mul _
    rw [hd.deriv, Finset.prod_range_succ, mul_assoc]
    congr 2
    push_cast; ring

lemma iteratedDeriv_const_mul_rpow_pos (t l : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ => t * y ^ l) x =
      t * (∏ i ∈ Finset.range j, (l - (i : ℝ))) * x ^ (l - (j : ℝ)) := by
  have h1 : iteratedDeriv j (fun y : ℝ => t * y ^ l) x = t * iteratedDeriv j (fun y : ℝ => y ^ l) x := by
    have hcd : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y : ℝ => y ^ l) x := contDiffAt_rpow_const_pos hx j
    simpa [smul_eq_mul] using iteratedDeriv_const_smul (𝕜 := ℝ) t hcd
  rw [h1, iteratedDeriv_rpow_const_pos l j x hx]
  ring

lemma nonint_medium_t_bound {l : ℝ} (hl : 1 < l) {P : ℕ} (hP : 1 ≤ P) {t : ℝ}
    (ht1 : (P : ℝ) ^ (-l) ≤ t) (ht2 : t ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))) :
    ‖expSum l P t‖ ≤ (1 + 3 / l) * t ^ (-1 / l) := by
  have hl_pos : 0 < l := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) ht1
  have hP_pow_le1 : (P : ℝ) ^ (-(l - 1)) ≤ 1 := by
    rw [Real.rpow_neg hP_pos.le]
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (l - 1) := Real.one_le_rpow (by exact_mod_cast hP) (by linarith)
    exact inv_le_one_of_one_le₀ h1
  have ht_le_4l : t ≤ 1 / (4 * l) := by
    calc t ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) := ht2
      _ ≤ (1 / (4 * l)) * 1 := by gcongr
      _ = 1 / (4 * l) := mul_one _
  have ht_lt1 : t < 1 := by
    have : 1 / (4 * l) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  let M : ℕ := Nat.floor (t ^ (-1 / l))
  have h_tinv_gt1 : 1 < t ^ (-1 / l) := by
    rw [neg_div, Real.rpow_neg ht_pos.le, one_lt_inv_iff₀]
    exact ⟨Real.rpow_pos_of_pos ht_pos _, Real.rpow_lt_one ht_pos.le ht_lt1 (by positivity)⟩
  have hM_ge1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast h_tinv_gt1.le)
  have hM_le : (M : ℝ) ≤ t ^ (-1 / l) := Nat.floor_le (by positivity)
  have htinv_lt_M1 : t ^ (-1 / l) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  -- Split Icc 1 P at min M P
  let M' := min M P
  have hM'_ge1 : 1 ≤ M' := le_min hM_ge1 hP
  have h_part : Finset.Icc 1 P = Finset.Icc 1 M' ∪ Finset.Icc (M' + 1) P := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  have h_disj : Disjoint (Finset.Icc 1 M') (Finset.Icc (M' + 1) P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hsum_split : expSum l P t =
      (∑ x ∈ Finset.Icc 1 M', e (t * (x : ℝ) ^ l)) +
        ∑ x ∈ Finset.Icc (M' + 1) P, e (t * (x : ℝ) ^ l) := by
    unfold expSum
    rw [h_part, Finset.sum_union h_disj]
  have h_head : ‖∑ x ∈ Finset.Icc 1 M', e (t * (x : ℝ) ^ l)‖ ≤ t ^ (-1 / l) := by
    calc ‖∑ x ∈ Finset.Icc 1 M', e (t * (x : ℝ) ^ l)‖
        ≤ ∑ _x ∈ Finset.Icc 1 M', ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
      _ = (M' : ℝ) := by simp [norm_e]
      _ ≤ (M : ℝ) := by exact_mod_cast min_le_left M P
      _ ≤ t ^ (-1 / l) := hM_le
  have h_tail : ‖∑ x ∈ Finset.Icc (M' + 1) P, e (t * (x : ℝ) ^ l)‖ ≤ (3 / l) * t ^ (-1 / l) := by
    by_cases hMP : P ≤ M
    · have hM'_eq : M' = P := min_eq_right hMP
      have hempty : Finset.Icc (M' + 1) P = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty, norm_zero]
      positivity
    · push Not at hMP
      have hM'_eq : M' = M := min_eq_left hMP.le
      rw [hM'_eq]
      let f : ℤ → ℝ := fun n => t * ((n : ℝ) ^ l)
      have hsum_cast : ∑ x ∈ Finset.Icc (M + 1) P, e (t * (x : ℝ) ^ l) =
          ∑ n ∈ Finset.Icc ((M + 1 : ℕ) : ℤ) (P : ℤ), e (f n) := by
        refine Finset.sum_nbij' (fun x : ℕ => (x : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
        · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
        · intro x _; simp
        · intro n hn; simp only [Finset.mem_Icc] at hn; omega
        · intro x _; dsimp [f]; simp
      rw [hsum_cast]
      let lam : ℝ := l * t ^ (1 / l)
      have hlam_pos : 0 < lam := by positivity
      have h_upper_P : t * l * (P : ℝ) ^ (l - 1) ≤ 1 / 4 := by
        have hPl1 : (P : ℝ) ^ (-(l - 1)) * (P : ℝ) ^ (l - 1) = 1 := by
          rw [← Real.rpow_add hP_pos]; simp
        calc t * l * (P : ℝ) ^ (l - 1)
            ≤ ((1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))) * l * (P : ℝ) ^ (l - 1) := by
              gcongr
          _ = (1 / 4) * ((P : ℝ) ^ (-(l - 1)) * (P : ℝ) ^ (l - 1)) := by
              field_simp
          _ = 1 / 4 := by rw [hPl1, mul_one]
      have hlam_le_quarter : lam ≤ 1 / 4 := by
        have hMP_r : t ^ (-1 / l) < (P : ℝ) := by
          have : ((M : ℝ) + 1) ≤ (P : ℝ) := by exact_mod_cast hMP
          linarith
        have hP_l1 : (t ^ (-1 / l)) ^ (l - 1) ≤ (P : ℝ) ^ (l - 1) :=
          Real.rpow_le_rpow (by positivity) hMP_r.le (by linarith)
        have hpow_eq : t * l * (t ^ (-1 / l)) ^ (l - 1) = lam := by
          rw [← Real.rpow_mul ht_pos.le]
          have h1 : t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
          conv_lhs => congr; congr; rw [h1]
          rw [mul_comm (t ^ (1 : ℝ)) l, mul_assoc, ← Real.rpow_add ht_pos]
          congr 2; field_simp; ring
        calc lam = t * l * (t ^ (-1 / l)) ^ (l - 1) := hpow_eq.symm
          _ ≤ t * l * (P : ℝ) ^ (l - 1) := by gcongr
          _ ≤ 1 / 4 := h_upper_P
      have hlam_half : lam ≤ 1 / 2 := by linarith
      have hderiv_step : ∀ n : ℤ, ((M + 1 : ℕ) : ℤ) ≤ n → n ≤ (P : ℤ) - 1 →
          f (n + 1) - f n = ∫ u in (0 : ℝ)..1, t * l * ((n : ℝ) + u) ^ (l - 1) := by
        intro n hnM hnP
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun v : ℝ => t * ((n : ℝ) + v) ^ l) (t * l * ((n : ℝ) + u) ^ (l - 1)) u := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          have hne : (n : ℝ) + u ≠ 0 := by linarith [hu.1]
          have hd := (Real.hasDerivAt_rpow_const (p := l) (Or.inl hne)).comp u ((hasDerivAt_id u).const_add (n : ℝ))
          have hdm := hd.const_mul t
          simpa [mul_assoc] using hdm
        have hint : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) MeasureTheory.volume 0 1 := by
          have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := by
            intro u hu
            have hne : (n : ℝ) + u ≠ 0 := by linarith [hu.1]
            exact ((Real.continuousAt_rpow_const ((n : ℝ) + u) (l - 1) (Or.inl hne)).comp
              (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
          exact hcont.intervalIntegrable_of_Icc zero_le_one
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        simp only [add_zero] at hint_eq
        dsimp [f]
        have heq1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [heq1, ← hint_eq]
      have hkl := kusmin_landau f ((M + 1 : ℕ) : ℤ) (P : ℤ) (by omega) hlam_pos hlam_half
        (by
          intro n hn
          simp only [Finset.mem_Icc] at hn
          rw [hderiv_step n hn.1 hn.2]
          have hn_ge_tinv : t ^ (-1 / l) ≤ (n : ℝ) := by
            have : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
            linarith
          have hn1_le_P : (n : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ (P : ℤ))
          have h_integrable : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1))
              MeasureTheory.volume 0 1 := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := by
              intro u hu
              exact ((Real.continuousAt_rpow_const ((n : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          constructor
          · have h_lb : ∀ u ∈ Set.Icc (0 : ℝ) 1, lam ≤ t * l * ((n : ℝ) + u) ^ (l - 1) := by
              intro u hu
              have h1 : t ^ (-1 / l) ≤ (n : ℝ) + u := by linarith [hu.1]
              have h2 : (t ^ (-1 / l)) ^ (l - 1) ≤ ((n : ℝ) + u) ^ (l - 1) :=
                Real.rpow_le_rpow (by positivity) h1 (by linarith)
              have hpow_eq : t * l * (t ^ (-1 / l)) ^ (l - 1) = lam := by
                rw [← Real.rpow_mul ht_pos.le]
                conv_lhs => congr; congr; rw [← Real.rpow_one t]
                rw [mul_comm (t ^ (1 : ℝ)) l, mul_assoc, ← Real.rpow_add ht_pos]
                congr 2; field_simp; ring
              calc lam = t * l * (t ^ (-1 / l)) ^ (l - 1) := hpow_eq.symm
                _ ≤ t * l * ((n : ℝ) + u) ^ (l - 1) := by gcongr
            simpa using intervalIntegral.integral_mono_on zero_le_one
              (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) h_integrable h_lb
          · have h_ub : ∀ u ∈ Set.Icc (0 : ℝ) 1, t * l * ((n : ℝ) + u) ^ (l - 1) ≤ 1 - lam := by
              intro u hu
              have h1 : (n : ℝ) + u ≤ (P : ℝ) := by linarith [hu.2]
              have h2 : ((n : ℝ) + u) ^ (l - 1) ≤ (P : ℝ) ^ (l - 1) :=
                Real.rpow_le_rpow (by
                  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
                  exact add_nonneg hn_nn hu.1) h1 (by linarith)
              calc t * l * ((n : ℝ) + u) ^ (l - 1)
                  ≤ t * l * (P : ℝ) ^ (l - 1) := by gcongr
                _ ≤ 1 / 4 := h_upper_P
                _ ≤ 1 - lam := by linarith
            simpa using intervalIntegral.integral_mono_on zero_le_one
              h_integrable (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1) h_ub)
        (by
          intro n m hnM hnm hmP
          rw [hderiv_step n hnM (hnm.trans hmP), hderiv_step m (hnM.trans hnm) hmP]
          have h_int_n : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1))
              MeasureTheory.volume 0 1 := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := fun u hu =>
              ((Real.continuousAt_rpow_const ((n : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          have h_int_m : IntervalIntegrable (fun u : ℝ => t * l * ((m : ℝ) + u) ^ (l - 1))
              MeasureTheory.volume 0 1 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((m : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := fun u hu =>
              ((Real.continuousAt_rpow_const ((m : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          apply intervalIntegral.integral_mono_on zero_le_one h_int_n h_int_m
          intro u hu
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) + u := by
            have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
            linarith [hu.1]
          have hnm_r : (n : ℝ) + u ≤ (m : ℝ) + u := by
            have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
            linarith
          gcongr)
      have h_inv_eq : 3 / lam = (3 / l) * t ^ (-1 / l) := by
        dsimp [lam]
        rw [neg_div, Real.rpow_neg ht_pos.le]
        field_simp
      linarith
  calc ‖expSum l P t‖
      ≤ ‖∑ x ∈ Finset.Icc 1 M', e (t * (x : ℝ) ^ l)‖ +
          ‖∑ x ∈ Finset.Icc (M' + 1) P, e (t * (x : ℝ) ^ l)‖ := by
        rw [hsum_split]; exact norm_add_le _ _
    _ ≤ t ^ (-1 / l) + (3 / l) * t ^ (-1 / l) := add_le_add h_head h_tail
    _ = (1 + 3 / l) * t ^ (-1 / l) := by ring

lemma dyadic_split {M0 P : ℕ} (h1 : 1 ≤ M0) (hMP : M0 ≤ P) (g : ℕ → ℂ) :
    ∑ x ∈ Finset.Icc 1 P, g x =
      (∑ x ∈ Finset.Icc 1 (M0 - 1), g x) +
        ∑ m ∈ Finset.range (Nat.log 2 P + 1),
          ∑ x ∈ Finset.Icc (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), g x := by
  have hpart : Finset.Icc 1 P = Finset.Icc 1 (M0 - 1) ∪ Finset.Icc M0 P := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (M0 - 1)) (Finset.Icc M0 P) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  let B : ℕ → Finset ℕ := fun m => Finset.Icc (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1))
  have hbi : Finset.Icc M0 P = (Finset.range (Nat.log 2 P + 1)).biUnion B := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, B]
    constructor
    · rintro ⟨hxM0, hxP⟩
      have hx1 : 1 ≤ x := h1.trans hxM0
      refine ⟨Nat.log 2 x, Nat.lt_succ_of_le (Nat.log_mono_right hxP), ?_, ?_⟩
      · exact max_le hxM0 (Nat.pow_log_le_self 2 (by omega))
      · refine le_min hxP ?_
        have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
        omega
    · rintro ⟨m, _, hx1, hx2⟩
      exact ⟨(le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩
  have hpw : (Finset.range (Nat.log 2 P + 1) : Set ℕ).PairwiseDisjoint B := by
    intro m _ n _ hmn
    change Disjoint (B m) (B n)
    rw [Finset.disjoint_left]
    intro x hxm hxn
    simp only [B, Finset.mem_Icc] at hxm hxn
    have hm1 : 2 ^ m ≤ x := (le_max_right _ _).trans hxm.1
    have hm2 : x < 2 ^ (m + 1) := by
      have : x ≤ 2 ^ (m + 1) - 1 := hxm.2.trans (min_le_right _ _)
      have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hn1 : 2 ^ n ≤ x := (le_max_right _ _).trans hxn.1
    have hn2 : x < 2 ^ (n + 1) := by
      have : x ≤ 2 ^ (n + 1) - 1 := hxn.2.trans (min_le_right _ _)
      have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : 2 ^ (m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (n + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  rw [hbi, Finset.sum_biUnion hpw]

lemma choose_vdC_order {l : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hl_hi : l < (k : ℝ))
    {γ θ : ℝ} (hγ : γ ≤ 1 / 4) (hγ_k : γ ≤ ((k : ℝ) - l) / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ ≤ l - 1 / 2) :
    ∃ j ∈ Finset.Icc 2 k, l - (j : ℝ) + γ ≤ θ ∧ θ ≤ l - (j : ℝ) + 3 / 2 := by
  let S : Finset ℕ := (Finset.Icc 2 k).filter (fun j : ℕ => l - (j : ℝ) + γ ≤ θ)
  have hk_mem : k ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk2, le_rfl⟩, ?_⟩
    linarith
  have hSne : S.Nonempty := ⟨k, hk_mem⟩
  let j := S.min' hSne
  have hj_mem : j ∈ S := Finset.min'_mem S hSne
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hj_mem
  refine ⟨j, Finset.mem_Icc.mpr hj_mem.1, hj_mem.2, ?_⟩
  by_cases hj2 : j = 2
  · rw [hj2]; norm_num; linarith
  · have hj_gt2 : 2 < j := lt_of_le_of_ne hj_mem.1.1 (Ne.symm hj2)
    have hjm1_mem : j - 1 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hjm1_notin : j - 1 ∉ S := by
      intro hmem
      have := Finset.min'_le S (j - 1) hmem
      omega
    simp only [S, Finset.mem_filter, hjm1_mem, true_and, not_le] at hjm1_notin
    have hcast' : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have hsub := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ j)
      simpa using hsub
    rw [hcast'] at hjm1_notin
    linarith

lemma min_rpow_bounds {P A_nat k j : ℕ} {l η : ℝ}
    (hP2 : (2 : ℝ) ≤ (P : ℝ)) (hA_pos : (0 : ℝ) < (A_nat : ℝ)) (hA_le_P : (A_nat : ℝ) ≤ (P : ℝ))
    (hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ)) (hη_pos : 0 < η)
    (h_abs_lj : |l - (j : ℝ)| ≤ (k : ℝ)) :
    (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤
      min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) ∧
    min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) ≤
      (2 : ℝ) ^ k * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have h2_neg_le1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by norm_num)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hk_nn)
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have h_abs1 : -(k : ℝ) ≤ l - (j : ℝ) := (abs_le.mp h_abs_lj).1
  have h_abs2 : l - (j : ℝ) ≤ (k : ℝ) := (abs_le.mp h_abs_lj).2
  constructor
  · apply le_min
    · by_cases hlj : 0 ≤ l - (j : ℝ)
      · have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith only [h_abs2, hη_pos])
        have h2 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) = ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) := by
          rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
        have h3 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hA_ge_Peta hlj
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans (h2.symm ▸ h3))
      · push Not at hlj
        have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
        have h2 : (P : ℝ) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hA_pos hA_le_P hlj.le
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans h2)
    · by_cases hlj : 0 ≤ l - (j : ℝ)
      · have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith only [h_abs2, hη_pos])
        have h2 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) = ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) := by
          rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
        have h3 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hA_ge_Peta hlj
        have h4 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow hA_pos.le (by linarith) hlj
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans (h2.symm ▸ (h3.trans h4)))
      · push Not at hlj
        have h2_ge : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h_abs1
        have hP_le : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
        have hmul : (2 : ℝ) ^ (l - (j : ℝ)) * (P : ℝ) ^ (l - (j : ℝ)) = (2 * (P : ℝ)) ^ (l - (j : ℝ)) :=
          (Real.mul_rpow (by norm_num) hP_pos.le).symm
        have h2PA : (2 * (P : ℝ)) ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hlj.le
        exact (mul_le_mul h2_ge hP_le (by positivity) (by positivity)).trans (hmul.symm ▸ h2PA)
  · by_cases hlj : 0 ≤ l - (j : ℝ)
    · have h1 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
        Real.rpow_le_rpow hA_pos.le hA_le_P hlj
      have h2 : (P : ℝ) ^ (l - (j : ℝ)) ≤ (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
      exact (min_le_left _ _).trans ((h1.trans h2).trans (le_mul_of_one_le_left (by positivity) h2_ge1))
    · push Not at hlj
      have h1 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hA_ge_Peta hlj.le
      have h2 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) = (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) := by
        rw [← Real.rpow_mul hP_pos.le]; congr 1; ring
      have h3 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith only [h_abs1, hη_pos])
      exact (min_le_left _ _).trans ((h1.trans (h2 ▸ h3)).trans (le_mul_of_one_le_left (by positivity) h2_ge1))

lemma nonint_block_bound {l t : ℝ} {k j P A_nat B_nat : ℕ}
    (hl_lo : (k : ℝ) - 1 < l) (hl_hi : l < (k : ℝ)) (hj2 : 2 ≤ j) (hjk : j ≤ k) (hk2 : 2 ≤ k)
    (hP2 : (2 : ℝ) ≤ (P : ℝ)) (hAB : A_nat ≤ B_nat) (hB_le_P : B_nat ≤ P)
    (hB_le_2A : B_nat ≤ 2 * A_nat)
    {γ η δ_raw Cj : ℝ} (hγ_pos : 0 < γ) (hγ_le_quarter : γ ≤ 1 / 4)
    (hη_pos : 0 < η) (hkη : (k : ℝ) * η = γ / 4)
    (hδ_le_eta : δ_raw ≤ η)
    (hδ_le_gamma : δ_raw ≤ γ / (2 * ((2 ^ k - 2 : ℕ) : ℝ)))
    (hδ_le_two : δ_raw ≤ 1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ)))
    (hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ))
    (ht_lo_j : (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) ≤ t)
    (ht_hi_j : t ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)))
    (hCj_pos : 0 < Cj)
    (hCj_bd : ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam → ∀ (f : ℝ → ℝ),
      (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) f x) →
      (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ ((2 ^ k : ℕ) : ℝ) * lam) →
      ‖∑ n ∈ Finset.Icc A B, e (f n)‖ ≤
        Cj * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
          ((B - A + 1 : ℤ) : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
            lam ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) :
    ‖∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l)‖ ≤
      max 1 (Cj * (((∏ i ∈ Finset.range j, (l - (i : ℝ))) * (2 : ℝ) ^ k) ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
        ((∏ i ∈ Finset.range j, (l - (i : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) *
        (P : ℝ) ^ (1 - δ_raw) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA_ge_1 : 1 ≤ A_nat := by
    have hη_le : η ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : (k : ℝ) * η ≤ 1 / 16 := by linarith
      nlinarith only [this, hk1, hη_pos]
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
    exact_mod_cast h1.trans hA_ge_Peta
  have hA_pos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA_ge_1
  have hA_le_P : (A_nat : ℝ) ≤ (P : ℝ) := by exact_mod_cast hAB.trans hB_le_P
  let N_nat := B_nat - A_nat + 1
  by_cases hN_small : (N_nat : ℝ) ≤ (P : ℝ) ^ (1 - η)
  · have htri : ‖∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l)‖ ≤ (N_nat : ℝ) := by
      calc ‖∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l)‖
          ≤ ∑ _x ∈ Finset.Icc A_nat B_nat, ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
        _ = ((Finset.Icc A_nat B_nat).card : ℝ) := by simp [norm_e]
        _ = (N_nat : ℝ) := by
            have : (Finset.Icc A_nat B_nat).card = N_nat := by simp [N_nat, Nat.card_Icc]; omega
            rw [this]
    have h_pow_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 - δ_raw) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ‖∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l)‖
        ≤ (N_nat : ℝ) := htri
      _ ≤ (P : ℝ) ^ (1 - η) := hN_small
      _ ≤ (P : ℝ) ^ (1 - δ_raw) := h_pow_le
      _ ≤ max 1 _ * (P : ℝ) ^ (1 - δ_raw) := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · push Not at hN_small
    let f : ℝ → ℝ := fun y => t * y ^ l
    have hsum_cast : ∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l) =
        ∑ n ∈ Finset.Icc (A_nat : ℤ) (B_nat : ℤ), e (f (n : ℝ)) := by
      refine Finset.sum_nbij' (fun x : ℕ => (x : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro x _; simp
      · intro n hn; simp only [Finset.mem_Icc] at hn; omega
      · intro x _; dsimp [f]; simp
    rw [hsum_cast]
    let cj : ℝ := ∏ i ∈ Finset.range j, (l - (i : ℝ))
    have hcj_pos : 0 < cj := Finset.prod_pos fun i hi => by
      rw [Finset.mem_range] at hi
      have h1 : i + 1 ≤ k := by omega
      have h2 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) ht_lo_j
    let lam : ℝ := t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ)))
    have hlam_pos : 0 < lam := by positivity
    have h_bd := hCj_bd (A_nat : ℤ) (B_nat : ℤ) (by exact_mod_cast hAB) lam hlam_pos f
      (by
        intro x hx
        have hAx : (A_nat : ℝ) ≤ x := by exact_mod_cast hx.1
        have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hAx
        exact contDiffAt_const.mul (contDiffAt_rpow_const_pos hx_pos j))
      (by
        intro x hx
        have hAx : (A_nat : ℝ) ≤ x := by exact_mod_cast hx.1
        have hBx : x ≤ (B_nat : ℝ) := by exact_mod_cast hx.2
        have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hAx
        have hx_le_2A : x ≤ 2 * (A_nat : ℝ) := by
          have : (B_nat : ℝ) ≤ 2 * (A_nat : ℝ) := by exact_mod_cast hB_le_2A
          linarith
        rw [iteratedDeriv_const_mul_rpow_pos t l j hx_pos]
        change lam ≤ t * cj * x ^ (l - (j : ℝ)) ∧ t * cj * x ^ (l - (j : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) * lam
        by_cases hlj : 0 ≤ l - (j : ℝ)
        · have hmin : min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) =
              (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            min_eq_left (Real.rpow_le_rpow hA_pos.le (by linarith) hlj)
          have h_hi : x ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
            Real.rpow_le_rpow hx_pos.le hx_le_2A hlj
          have h2lj : (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) = (2 : ℝ) ^ (l - (j : ℝ)) * (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            Real.mul_rpow (by norm_num) hA_pos.le
          have h2lj_le : (2 : ℝ) ^ (l - (j : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
            have hle : l - (j : ℝ) ≤ (k : ℝ) := by
              have : (0 : ℝ) ≤ (j : ℝ) := by positivity
              linarith
            calc (2 : ℝ) ^ (l - (j : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
              _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast
          constructor
          · dsimp [lam]; rw [hmin]; gcongr
          · dsimp [lam]; rw [hmin]
            calc t * cj * x ^ (l - (j : ℝ))
                ≤ t * cj * ((2 : ℝ) ^ (l - (j : ℝ)) * (A_nat : ℝ) ^ (l - (j : ℝ))) := by
                  gcongr; exact h_hi.trans_eq h2lj
              _ ≤ t * cj * (((2 ^ k : ℕ) : ℝ) * (A_nat : ℝ) ^ (l - (j : ℝ))) := by gcongr
              _ = ((2 ^ k : ℕ) : ℝ) * (t * cj * (A_nat : ℝ) ^ (l - (j : ℝ))) := by ring
        · push Not at hlj
          have hmin : min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) =
              (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
            min_eq_right (Real.rpow_le_rpow_of_nonpos hA_pos (by linarith) hlj.le)
          have h_lo : (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) ≤ x ^ (l - (j : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hx_pos hx_le_2A hlj.le
          have h_hi : x ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hA_pos hAx hlj.le
          have h2lj : (A_nat : ℝ) ^ (l - (j : ℝ)) = (2 : ℝ) ^ ((j : ℝ) - l) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) hA_pos.le, ← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          have h2lj_le : (2 : ℝ) ^ ((j : ℝ) - l) ≤ ((2 ^ k : ℕ) : ℝ) := by
            have hle : (j : ℝ) - l ≤ (k : ℝ) := by
              have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
              have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              linarith
            calc (2 : ℝ) ^ ((j : ℝ) - l) ≤ (2 : ℝ) ^ (k : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
              _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast
          constructor
          · dsimp [lam]; rw [hmin]; gcongr
          · dsimp [lam]; rw [hmin]
            calc t * cj * x ^ (l - (j : ℝ))
                ≤ t * cj * ((2 : ℝ) ^ ((j : ℝ) - l) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by
                  gcongr; exact h_hi.trans_eq h2lj
              _ ≤ t * cj * (((2 ^ k : ℕ) : ℝ) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by gcongr
              _ = ((2 ^ k : ℕ) : ℝ) * (t * cj * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by ring)
    -- Bounds on lam in terms of P
    have h_abs_lj : |l - (j : ℝ)| ≤ (k : ℝ) := by
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [abs_le]; constructor <;> linarith
    have h_min_bds := min_rpow_bounds hP2 hA_pos hA_le_P hA_ge_Peta hη_pos h_abs_lj
    have hlam_ub : lam ≤ cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2) := by
      calc lam = t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := rfl
        _ ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)) * cj * ((2 : ℝ) ^ k * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η)) := by
            exact mul_le_mul (mul_le_mul ht_hi_j le_rfl (by positivity) (by positivity))
              h_min_bds.2 (by positivity) (by positivity)
        _ = cj * (2 : ℝ) ^ k * ((P : ℝ) ^ (-(l - (j : ℝ) + γ)) * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η)) := by
            ring
        _ = cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ + (k : ℝ) * η) := by
            rw [← Real.rpow_add hP_pos]; congr 2; ring
        _ ≤ cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith [hP2] : (1 : ℝ) ≤ P) (by linarith))
              (by positivity)
    have hlam_lb : cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ)) ≤ lam := by
      have h_pow_r : (P : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h_pow_split : (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) =
          (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) := by
        rw [← Real.rpow_add hP_pos]; congr 1; ring
      calc cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))
          ≤ cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) :=
            mul_le_mul_of_nonneg_left h_pow_r (by positivity)
        _ = (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) * cj *
              ((2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η)) := by
            rw [h_pow_split]; ring
        _ ≤ t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) :=
            mul_le_mul (mul_le_mul ht_lo_j le_rfl (by positivity) ht_pos.le)
              h_min_bds.1 (by positivity) (by positivity)
    -- Bound the two terms from h_bd
    let Dj : ℝ := ((2 ^ j - 2 : ℕ) : ℝ)
    let Dk : ℝ := ((2 ^ k - 2 : ℕ) : ℝ)
    have hDj_ge2 : 2 ≤ Dj := by
      dsimp [Dj]
      have : 4 ≤ 2 ^ j := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj2
      exact_mod_cast (by omega : 2 ≤ 2 ^ j - 2)
    have hDj_le_Dk : Dj ≤ Dk := by
      dsimp [Dj, Dk]
      exact_mod_cast Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) hjk) 2
    have hDk_pos : 0 < Dk := by linarith
    let N_blk : ℝ := (((B_nat : ℤ) - (A_nat : ℤ) + 1 : ℤ) : ℝ)
    have hN_blk_le_P : N_blk ≤ (P : ℝ) := by
      dsimp [N_blk]; exact_mod_cast (by omega : (B_nat : ℤ) - (A_nat : ℤ) + 1 ≤ (P : ℤ))
    have hN_blk_pos : 0 < N_blk := by
      dsimp [N_blk]; exact_mod_cast (by omega : (0 : ℤ) < (B_nat : ℤ) - (A_nat : ℤ) + 1)
    have h_term1 : N_blk * lam ^ (1 / Dj) ≤ (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by
      have h1 : lam ^ (1 / Dj) ≤ (cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2)) ^ (1 / Dj) :=
        Real.rpow_le_rpow hlam_pos.le hlam_ub (by positivity)
      have h2 : (cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2)) ^ (1 / Dj) =
          (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ ((-γ / 2) / Dj) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hP_pos.le]
        congr 2; ring
      have h3 : (-γ / 2) / Dj ≤ -γ / (2 * Dk) := by
        rw [neg_div, neg_div, neg_div, neg_le_neg_iff, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h4 : (P : ℝ) ^ ((-γ / 2) / Dj) ≤ (P : ℝ) ^ (-γ / (2 * Dk)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) h3
      have h5 : N_blk * (P : ℝ) ^ (-γ / (2 * Dk)) ≤ (P : ℝ) ^ (1 - γ / (2 * Dk)) := by
        calc N_blk * (P : ℝ) ^ (-γ / (2 * Dk))
            ≤ (P : ℝ) * (P : ℝ) ^ (-γ / (2 * Dk)) := by gcongr
          _ = (P : ℝ) ^ (1 - γ / (2 * Dk)) := by
              conv_lhs => congr; rw [← Real.rpow_one (P : ℝ)]
              rw [← Real.rpow_add hP_pos]; congr 1; ring
      have h6 : (P : ℝ) ^ (1 - γ / (2 * Dk)) ≤ (P : ℝ) ^ (1 - δ_raw) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      calc N_blk * lam ^ (1 / Dj)
          ≤ N_blk * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (-γ / (2 * Dk))) := by
            gcongr; exact h1.trans (h2.symm ▸ by gcongr)
        _ = (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (N_blk * (P : ℝ) ^ (-γ / (2 * Dk))) := by ring
        _ ≤ (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) :=
            mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
    have h_term2 : N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj) ≤
        (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by
      have h1 : lam ^ (-1 / Dj) ≤ (cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))) ^ (-1 / Dj) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlam_lb (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : (cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))) ^ (-1 / Dj) =
          (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hP_pos.le]
        congr 2; ring
      have h2jm2_pos : (0 : ℝ) < ((2 ^ (j - 2) : ℕ) : ℝ) := by positivity
      have hexp_nn : 0 ≤ 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((2 ^ (j - 2) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow (j - 2) 2 (by norm_num)
        have : 1 / ((2 ^ (j - 2) : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
      have hN_pow : N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) ≤
          (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hN_blk_pos.le hN_blk_le_P hexp_nn
      have h_exp_bound : 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) + (7 / 4 : ℝ) / Dj ≤ 1 - δ_raw := by
        have h_key : 7 / (4 * Dj) ≤ (7 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          have h_rel : 2 * ((2 ^ (j - 2) : ℕ) : ℝ) ≤ Dj := by
            have hnat : 2 * 2 ^ (j - 2) ≤ 2 ^ j - 2 := by
              have h4 : 2 ^ j = 4 * 2 ^ (j - 2) := by
                conv_lhs => rw [show j = (j - 2) + 2 by omega, pow_add]
                ring
              have h1 : 1 ≤ 2 ^ (j - 2) := Nat.one_le_pow (j - 2) 2 (by norm_num)
              omega
            calc 2 * ((2 ^ (j - 2) : ℕ) : ℝ)
                = ((2 * 2 ^ (j - 2) : ℕ) : ℝ) := by push_cast; rfl
              _ ≤ Dj := by dsimp [Dj]; exact_mod_cast hnat
          rw [div_le_iff₀ (by positivity)]
          have hmul : (7 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (4 * Dj) =
              (7 / 2 : ℝ) * (Dj / ((2 ^ (j - 2) : ℕ) : ℝ)) := by ring
          rw [hmul]
          have h2_le : 2 ≤ Dj / ((2 ^ (j - 2) : ℕ) : ℝ) := by
            rw [le_div_iff₀ h2jm2_pos]; linarith
          linarith
        have h_k_le : 1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ)) ≤ 1 / (8 * ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : 2 ^ (j - 2) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have : ((2 ^ (j - 2) : ℕ) : ℝ) ≤ ((2 ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have : (7 / 4 : ℝ) / Dj = 7 / (4 * Dj) := by ring
        have h18 : 1 / (8 * ((2 ^ (j - 2) : ℕ) : ℝ)) = (1 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by ring
        linarith
      have hP_comb : (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj) ≤
          (P : ℝ) ^ (1 - δ_raw) := by
        rw [← Real.rpow_add hP_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) h_exp_bound
      calc N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj)
          ≤ (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              ((cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj)) := by
            gcongr; exact h1.trans_eq h2
        _ = (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) *
              ((P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj)) := by ring
        _ ≤ (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by gcongr
    calc ‖∑ n ∈ Finset.Icc (A_nat : ℤ) (B_nat : ℤ), e (f (n : ℝ))‖
        ≤ Cj * (N_blk * lam ^ (1 / Dj) + N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj)) := h_bd
      _ ≤ Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) +
            (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw)) := by gcongr
      _ = Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj)) *
            (P : ℝ) ^ (1 - δ_raw) := by ring
      _ ≤ max 1 (Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj))) *
            (P : ℝ) ^ (1 - δ_raw) := by
          gcongr; exact le_max_right _ _

noncomputable def blockConst (l : ℝ) (k j : ℕ) : ℝ :=
  if hj : 2 ≤ j then
    let Cj := (vdC_deriv_test j hj ((2 ^ k : ℕ) : ℝ) (by
      exact_mod_cast Nat.one_le_pow k 2 (by norm_num))).choose
    let cj := ∏ i ∈ Finset.range j, (l - (i : ℝ))
    let Dj := ((2 ^ j - 2 : ℕ) : ℝ)
    max 1 (Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj)))
  else 0

lemma blockConst_nonneg (l : ℝ) (k j : ℕ) : 0 ≤ blockConst l k j := by
  unfold blockConst
  split_ifs
  · exact le_trans zero_le_one (le_max_left _ _)
  · exact le_rfl

lemma nonint_large_t_bound {l : ℝ} (hl : 1 < l) (hnot_int : ∀ k : ℕ, l ≠ (k : ℝ)) :
    ∃ (δ0 C0 : ℝ) (P0 : ℕ), 0 < δ0 ∧ 0 < C0 ∧ 2 ≤ P0 ∧
      ∀ P : ℕ, P0 ≤ P → ∀ t : ℝ,
        (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) ≤ t → t ≤ 1 / 2 →
          ‖expSum l P t‖ ≤ C0 * (P : ℝ) ^ (1 - δ0) := by
  let k : ℕ := Nat.floor l + 1
  have hk2 : 2 ≤ k := by
    have : 1 ≤ Nat.floor l := Nat.floor_pos.mpr hl.le
    omega
  have hl_lo : (k : ℝ) - 1 < l := by
    have h1 : (Nat.floor l : ℝ) ≤ l := Nat.floor_le (by linarith)
    have hne : l ≠ (Nat.floor l : ℝ) := hnot_int (Nat.floor l)
    have hlt : (Nat.floor l : ℝ) < l := lt_of_le_of_ne h1 hne.symm
    have : (k : ℝ) - 1 = (Nat.floor l : ℝ) := by dsimp [k]; push_cast; ring
    linarith
  have hl_hi : l < (k : ℝ) := by
    have := Nat.lt_floor_add_one l
    dsimp [k]; push_cast at *; linarith
  let γ : ℝ := min (1 / 4) (((k : ℝ) - l) / 2)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ_le_quarter : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_le_k : γ ≤ ((k : ℝ) - l) / 2 := min_le_right _ _
  let η : ℝ := γ / (4 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη_pos : 0 < η := by positivity
  have hkη : (k : ℝ) * η = γ / 4 := by dsimp [η]; field_simp [hk_pos.ne']
  have hη_lt1 : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  let Dk : ℝ := ((2 ^ k - 2 : ℕ) : ℝ)
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
  have hDk_pos : 0 < Dk := by dsimp [Dk]; exact_mod_cast (by omega : 0 < 2 ^ k - 2)
  let δ_raw : ℝ := min η (min (γ / (2 * Dk)) (1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ))))
  have hδ_raw_pos : 0 < δ_raw := by positivity
  let δ0 : ℝ := δ_raw / 2
  have hδ0_pos : 0 < δ0 := by positivity
  let C_block : ℝ := 1 + ∑ j ∈ Finset.Icc 2 k, blockConst l k j
  have hC_block_ge1 : 1 ≤ C_block := by
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc 2 k, blockConst l k j :=
      Finset.sum_nonneg fun j _ => blockConst_nonneg l k j
    dsimp [C_block]; linarith
  let C0 : ℝ := C_block * (1 / (Real.log 2 * δ0) + 2)
  have hC0_pos : 0 < C0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  let P0_real : ℝ := max 2 (max ((4 * l) ^ 2) ((2 : ℝ) ^ (1 / (1 - η))))
  obtain ⟨P0, hP0⟩ := exists_nat_gt P0_real
  have hP0_ge2 : 2 ≤ P0 := by
    have : (2 : ℝ) < P0 := lt_of_le_of_lt (le_max_left _ _) hP0
    exact_mod_cast this.le
  refine ⟨δ0, C0, P0, hδ0_pos, hC0_pos, hP0_ge2, ?_⟩
  intro P hP t ht_lo ht_hi
  have hP_gt : P0_real < (P : ℝ) := lt_of_lt_of_le hP0 (by exact_mod_cast hP)
  have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hP0_ge2.trans hP)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have h_logP_pos : 0 < Real.log (P : ℝ) := Real.log_pos (by linarith)
  have ht_ge_Pl : (P : ℝ) ^ (-(l - 1 / 2)) ≤ t := by
    have h4l_le : 4 * l ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (4 * l) ^ 2 < (P : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hP_gt
      have h2 := Real.sqrt_lt_sqrt (by positivity) h1
      rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at h2
      exact h2.le
    have h1 : (P : ℝ) ^ (-(l - 1 / 2)) = (P : ℝ) ^ (-1 / 2 : ℝ) * (P : ℝ) ^ (-(l - 1)) := by
      rw [← Real.rpow_add hP_pos]; congr 1; ring
    have h2 : (P : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 / (4 * l) := by
      rw [neg_div, Real.rpow_neg hP_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h4l_le
    calc (P : ℝ) ^ (-(l - 1 / 2)) = (P : ℝ) ^ (-1 / 2 : ℝ) * (P : ℝ) ^ (-(l - 1)) := h1
      _ ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) := by gcongr
      _ ≤ t := ht_lo
  have ht_pos : 0 < t := lt_of_lt_of_le (Real.rpow_pos_of_pos hP_pos _) ht_ge_Pl
  let θ : ℝ := -Real.log t / Real.log (P : ℝ)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos ht_pos.le (by linarith))) h_logP_pos.le
  have hθ_hi : θ ≤ l - 1 / 2 := by
    dsimp [θ]
    rw [div_le_iff₀ h_logP_pos, neg_le]
    have h1 : Real.log ((P : ℝ) ^ (-(l - 1 / 2))) ≤ Real.log t := Real.log_le_log (by positivity) ht_ge_Pl
    rw [Real.log_rpow hP_pos] at h1
    linarith
  obtain ⟨j, hj_mem, hθ_lo_j, hθ_hi_j⟩ := choose_vdC_order hk2 hl_hi hγ_le_quarter hγ_le_k hθ0 hθ_hi
  have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj_mem).1
  have hjk : j ≤ k := (Finset.mem_Icc.mp hj_mem).2
  have ht_lo_j : (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) ≤ t := by
    have h1 : -(l - (j : ℝ) + 3 / 2) * Real.log (P : ℝ) ≤ Real.log t := by
      have : θ ≤ l - (j : ℝ) + 3 / 2 := hθ_hi_j
      dsimp [θ] at this; rw [div_le_iff₀ h_logP_pos] at this; linarith
    have h2 : Real.log ((P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2))) ≤ Real.log t := by
      rwa [Real.log_rpow hP_pos]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hP_pos _) ht_pos).mp h2
  have ht_hi_j : t ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)) := by
    have h1 : Real.log t ≤ -(l - (j : ℝ) + γ) * Real.log (P : ℝ) := by
      have : l - (j : ℝ) + γ ≤ θ := hθ_lo_j
      dsimp [θ] at this; rw [le_div_iff₀ h_logP_pos] at this; linarith
    have h2 : Real.log t ≤ Real.log ((P : ℝ) ^ (-(l - (j : ℝ) + γ))) := by
      rwa [Real.log_rpow hP_pos]
    exact (Real.log_le_log_iff ht_pos (Real.rpow_pos_of_pos hP_pos _)).mp h2
  let M0 : ℕ := Nat.ceil ((P : ℝ) ^ (1 - η))
  have h_P1eta_ge2 : 2 ≤ (P : ℝ) ^ (1 - η) := by
    have h1 : (2 : ℝ) ^ (1 / (1 - η)) < (P : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hP_gt
    have h2 := Real.rpow_le_rpow (by positivity) h1.le (by linarith : 0 ≤ 1 - η)
    rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith : 1 - η ≠ 0), Real.rpow_one] at h2
    exact h2
  have hM0_ge2 : 2 ≤ M0 := by exact_mod_cast h_P1eta_ge2.trans (Nat.le_ceil _)
  have hM0_ge1 : 1 ≤ M0 := by omega
  have hM0_le_P : M0 ≤ P := by
    have h_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) := by
      calc (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (P : ℝ) := Real.rpow_one _
    exact Nat.ceil_le.mpr h_le
  have hM0_ge_rpow : (P : ℝ) ^ (1 - η) ≤ (M0 : ℝ) := Nat.le_ceil _
  have hblockConst_le : blockConst l k j ≤ C_block := by
    have h1 := Finset.single_le_sum (f := blockConst l k) (fun j' _ => blockConst_nonneg l k j') hj_mem
    dsimp [C_block]; linarith
  have h_block_bound : ∀ m ∈ Finset.range (Nat.log 2 P + 1),
      ‖∑ x ∈ Finset.Icc (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ ≤
        C_block * (P : ℝ) ^ (1 - δ_raw) := by
    intro m _
    let A_nat := max M0 (2 ^ m)
    let B_nat := min P (2 ^ (m + 1) - 1)
    by_cases hAB_empty : B_nat < A_nat
    · have hempty : Finset.Icc A_nat B_nat = ∅ := by rw [Finset.Icc_eq_empty_iff]; omega
      rw [hempty, Finset.sum_empty, norm_zero]
      have : 0 ≤ C_block := by linarith
      positivity
    · push Not at hAB_empty
      have hB_le_2A : B_nat ≤ 2 * A_nat := by
        have h1 : B_nat ≤ 2 ^ (m + 1) - 1 := min_le_right _ _
        have h2 : 2 ^ m ≤ A_nat := le_max_right _ _
        rw [pow_succ'] at h1
        omega
      have hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ) :=
        hM0_ge_rpow.trans (by exact_mod_cast le_max_left M0 (2 ^ m))
      have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k 2 (by norm_num)
      have hCj_spec := (vdC_deriv_test j hj2 ((2 ^ k : ℕ) : ℝ) h2k_ge1).choose_spec
      have hblk := nonint_block_bound hl_lo hl_hi hj2 hjk hk2 hP_ge2 hAB_empty (min_le_left _ _) hB_le_2A
        hγ_pos hγ_le_quarter hη_pos hkη (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) hA_ge_Peta ht_lo_j ht_hi_j
        hCj_spec.1 hCj_spec.2
      have hbc_eq : max 1 ((vdC_deriv_test j hj2 ((2 ^ k : ℕ) : ℝ) h2k_ge1).choose *
          (((∏ i ∈ Finset.range j, (l - (i : ℝ))) * (2 : ℝ) ^ k) ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
           ((∏ i ∈ Finset.range j, (l - (i : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) =
          blockConst l k j := by
        unfold blockConst; rw [dif_pos hj2]
      rw [hbc_eq] at hblk
      calc ‖∑ x ∈ Finset.Icc A_nat B_nat, e (t * (x : ℝ) ^ l)‖
          ≤ blockConst l k j * (P : ℝ) ^ (1 - δ_raw) := hblk
        _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := by gcongr
  have hhead_le : ‖∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := by
    have htri : ‖∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ ≤ ((M0 - 1 : ℕ) : ℝ) := by
      calc ‖∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)‖
          ≤ ∑ _x ∈ Finset.Icc 1 (M0 - 1), ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
        _ = ((Finset.Icc 1 (M0 - 1)).card : ℝ) := by simp [norm_e]
        _ = ((M0 - 1 : ℕ) : ℝ) := by simp
    have hM0_sub_le : ((M0 - 1 : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 - η) := by
      have h1 : (M0 : ℝ) < (P : ℝ) ^ (1 - η) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : ((M0 - 1 : ℕ) : ℝ) = (M0 : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM0_ge1
      linarith
    have h_pow_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 - δ_raw) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left η (min (γ / (2 * Dk)) (1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ))))])
    calc ‖∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)‖
        ≤ ((M0 - 1 : ℕ) : ℝ) := htri
      _ ≤ (P : ℝ) ^ (1 - η) := hM0_sub_le
      _ ≤ (P : ℝ) ^ (1 - δ_raw) := h_pow_le
      _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := le_mul_of_one_le_left (by positivity) hC_block_ge1
  have hlog_bound : ((Nat.log 2 P + 2 : ℕ) : ℝ) ≤ (1 / (Real.log 2 * δ0) + 2) * (P : ℝ) ^ δ0 := by
    have h_log_nat : (2 : ℝ) ^ (Nat.log 2 P : ℝ) ≤ (P : ℝ) := by
      have : 2 ^ Nat.log 2 P ≤ P := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast this
    have h_log_le : (Nat.log 2 P : ℝ) ≤ Real.log (P : ℝ) / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have := Real.log_le_log (by positivity) h_log_nat
      rwa [Real.log_rpow (by norm_num)] at this
    have h_rpow_log : Real.log (P : ℝ) ≤ (P : ℝ) ^ δ0 / δ0 := Real.log_le_rpow_div hP_pos.le hδ0_pos
    have h_Pδ_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ δ0 := Real.one_le_rpow (by linarith) hδ0_pos.le
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast
    calc (Nat.log 2 P : ℝ) + 2
        ≤ Real.log (P : ℝ) / Real.log 2 + 2 := by linarith
      _ ≤ ((P : ℝ) ^ δ0 / δ0) / Real.log 2 + 2 * (P : ℝ) ^ δ0 := by
          gcongr; exact le_mul_of_one_le_right (by norm_num) h_Pδ_ge1
      _ = (1 / (Real.log 2 * δ0) + 2) * (P : ℝ) ^ δ0 := by ring
  calc ‖expSum l P t‖
      = ‖(∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)) +
          ∑ m ∈ Finset.range (Nat.log 2 P + 1),
            ∑ x ∈ Finset.Icc (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ := by
        unfold expSum; rw [dyadic_split hM0_ge1 hM0_le_P]
    _ ≤ ‖∑ x ∈ Finset.Icc 1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ +
          ∑ m ∈ Finset.range (Nat.log 2 P + 1),
            ‖∑ x ∈ Finset.Icc (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ := by
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ _ + ∑ m ∈ Finset.range (Nat.log 2 P + 1), ‖_‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) +
          ∑ _m ∈ Finset.range (Nat.log 2 P + 1), (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        gcongr with m hm
        exact h_block_bound m hm
    _ = ((Nat.log 2 P + 2 : ℕ) : ℝ) * (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((1 / (Real.log 2 * δ0) + 2) * (P : ℝ) ^ δ0) * (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        gcongr
    _ = C0 * ((P : ℝ) ^ δ0 * (P : ℝ) ^ (1 - δ_raw)) := by dsimp [C0]; ring
    _ = C0 * (P : ℝ) ^ (1 - δ0) := by
        rw [← Real.rpow_add hP_pos]
        congr 2; dsimp [δ0]; ring

lemma nonint_meanValue {l : ℝ} (hl : 1 < l) (hnot_int : ∀ k : ℕ, l ≠ (k : ℝ)) :
    ∃ (h : ℕ) (C : ℝ) (P0 : ℕ), 1 ≤ h ∧ 0 < C ∧
      ∀ P : ℕ, P0 ≤ P →
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤ C * (P : ℝ) ^ (2 * h - l) := by
  obtain ⟨δ0, C0, P0_lg, hδ0_pos, hC0_pos, hP0_lg, h_large⟩ := nonint_large_t_bound hl hnot_int
  obtain ⟨h_raw, hh_raw⟩ := exists_nat_gt (max (l / 2) (l / (2 * δ0)))
  let h : ℕ := max h_raw 1
  have hh1 : 1 ≤ h := le_max_right _ _
  have hh_gt : l / 2 < (h : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hh_raw (by exact_mod_cast le_max_left h_raw 1))
  have hh_δ0 : l / (2 * δ0) < (h : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hh_raw (by exact_mod_cast le_max_left h_raw 1))
  have h2h_gt_l : l < 2 * (h : ℝ) := by linarith
  have h2hδ_ge_l : l ≤ 2 * (h : ℝ) * δ0 := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ0)).mp hh_δ0
    linarith
  let C1 : ℝ := (1 + 3 / l) ^ (2 * h) / (2 * (h : ℝ) / l - 1)
  have hC1_pos : 0 < C1 := by
    have : 1 < 2 * (h : ℝ) / l := (one_lt_div (by linarith)).mpr h2h_gt_l
    positivity
  let C_tot : ℝ := 2 * (1 + C1 + C0 ^ (2 * h))
  have hC_tot_pos : 0 < C_tot := by positivity
  -- Ensure P0 ≥ max P0_lg 2 and t1 ≤ t2 ≤ 1/2
  obtain ⟨P0_extra, hP0_extra⟩ := exists_nat_gt (max (4 * l) 2)
  let P0 : ℕ := max P0_lg P0_extra
  refine ⟨h, C_tot, P0, hh1, hC_tot_pos, ?_⟩
  intro P hP
  have hP_lg : P0_lg ≤ P := (le_max_left _ _).trans hP
  have hP_ge2 : 2 ≤ P := by
    have : (2 : ℝ) < P0_extra := lt_of_le_of_lt (le_max_right _ _) hP0_extra
    have : (2 : ℝ) < (P : ℝ) := lt_of_lt_of_le this (by exact_mod_cast (le_max_right P0_lg P0_extra).trans hP)
    exact_mod_cast this.le
  have hP_gt_4l : 4 * l < (P : ℝ) := by
    have : 4 * l < P0_extra := lt_of_le_of_lt (le_max_left _ _) hP0_extra
    exact lt_of_lt_of_le this (by exact_mod_cast (le_max_right P0_lg P0_extra).trans hP)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  let t1 : ℝ := (P : ℝ) ^ (-l)
  let t2 : ℝ := (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))
  have ht1_pos : 0 < t1 := Real.rpow_pos_of_pos hP_pos _
  have ht1_le_t2 : t1 ≤ t2 := by
    dsimp [t1, t2]
    have h1 : (P : ℝ) ^ (-l) = (P : ℝ) ^ (-1 : ℝ) * (P : ℝ) ^ (-(l - 1)) := by
      rw [← Real.rpow_add hP_pos]; congr 1; ring
    have h2 : (P : ℝ) ^ (-1 : ℝ) ≤ 1 / (4 * l) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) hP_gt_4l.le
    rw [h1]; gcongr
  have ht2_le_half : t2 ≤ 1 / 2 := by
    dsimp [t2]
    have h1 : (P : ℝ) ^ (-(l - 1)) ≤ 1 := by
      rw [Real.rpow_neg hP_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ P)) (by linarith))
    have h2 : 1 / (4 * l) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) ≤ (1 / (4 * l)) * 1 := by gcongr
      _ = 1 / (4 * l) := mul_one _
      _ ≤ 1 / 2 := h2
  have hcont : Continuous (fun ξ : ℝ => ‖expSum l P ξ‖ ^ (2 * h)) :=
    (expSum_continuous l P).norm.pow (2 * h)
  -- Split [-1/2, 1/2] into [-1/2, 0] + [0, 1/2], both equal
  have hsymm : ∫ ξ in (-1 / 2 : ℝ)..(0 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have := intervalIntegral.integral_comp_neg (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) (a := (0 : ℝ)) (b := 1 / 2)
    simp only [neg_zero] at this
    have heq : (fun ξ : ℝ => ‖expSum l P (-ξ)‖ ^ (2 * h)) = (fun ξ : ℝ => ‖expSum l P ξ‖ ^ (2 * h)) := by
      ext ξ; rw [norm_expSum_neg]
    rw [heq] at this
    simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using this.symm
  have hsplit_sym : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      2 * ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-1 / 2) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))).symm
    linarith [hsymm, hadj]
  -- Split [0, 1/2] at t1 and t2
  have hsplit1 : ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      (∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t1 t2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t1).trans
        (hcont.intervalIntegrable (μ := MeasureTheory.volume) t1 t2))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t2 (1 / 2))
    linarith
  have hint_0_t1 : ∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h) ≤ (P : ℝ) ^ (2 * h - l) := by
    have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) t1, ‖expSum l P ξ‖ ^ (2 * h) ≤ (P : ℝ) ^ (2 * h) := by
      intro ξ _
      have h1 : ‖expSum l P ξ‖ ≤ (P : ℝ) := by
        calc ‖expSum l P ξ‖ ≤ ∑ _x ∈ Finset.Icc 1 P, ‖e (ξ * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
          _ = (P : ℝ) := by simp [norm_e]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 (2 * h)
    have hub := intervalIntegral.integral_mono_on ht1_pos.le (hcont.intervalIntegrable 0 t1)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t1) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
    calc ∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)
        ≤ t1 * (P : ℝ) ^ (2 * h) := hub
      _ = (P : ℝ) ^ (-l) * (P : ℝ) ^ ((2 * h : ℕ) : ℝ) := by
          dsimp [t1]; rw [Real.rpow_natCast]
      _ = (P : ℝ) ^ (2 * h - l) := by
          rw [← Real.rpow_add hP_pos]; congr 1; push_cast; ring
  have hint_t1_t2 : ∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h) ≤ C1 * (P : ℝ) ^ (2 * h - l) := by
    let K : ℝ := (1 + 3 / l) ^ (2 * h)
    let q : ℝ := (2 * (h : ℝ)) / l
    have hq_gt1 : 1 < q := (one_lt_div (by linarith)).mpr h2h_gt_l
    have hpt : ∀ ξ ∈ Set.Icc t1 t2, ‖expSum l P ξ‖ ^ (2 * h) ≤ K * ξ ^ (-q) := by
      intro ξ hξ
      have hξ_pos : 0 < ξ := lt_of_lt_of_le ht1_pos hξ.1
      have hmed := nonint_medium_t_bound hl (by omega) hξ.1 hξ.2
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hmed (2 * h)
      have hrhs : ((1 + 3 / l) * ξ ^ (-1 / l)) ^ (2 * h) = K * ξ ^ (-q) := by
        rw [mul_pow, ← Real.rpow_natCast (ξ ^ _), ← Real.rpow_mul hξ_pos.le]
        dsimp [K, q]; congr 2; push_cast; ring
      exact hpow.trans_eq hrhs
    have hcont_rhs : ContinuousOn (fun ξ : ℝ => K * ξ ^ (-q)) (Set.Icc t1 t2) := fun ξ hξ =>
      ((Real.continuousAt_rpow_const ξ (-q) (Or.inl (lt_of_lt_of_le ht1_pos hξ.1).ne')).const_mul K).continuousWithinAt
    have hint_rhs := intervalIntegral.integral_mono_on ht1_le_t2
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t1 t2)
      (hcont_rhs.intervalIntegrable_of_Icc ht1_le_t2) hpt
    have hderiv_rhs : ∀ ξ ∈ Set.uIcc t1 t2,
        HasDerivAt (fun x : ℝ => K * (x ^ (1 - q) / (1 - q))) (K * ξ ^ (-q)) ξ := by
      intro ξ hξ
      rw [Set.uIcc_of_le ht1_le_t2] at hξ
      have hξ_ne : ξ ≠ 0 := (lt_of_lt_of_le ht1_pos hξ.1).ne'
      have h1q : 1 - q ≠ 0 := by linarith
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hξ_ne)).div_const (1 - q)
      have hd' := hd.const_mul K
      simpa [show (1 - q) - 1 = -q by ring, mul_div_cancel_left₀ _ h1q] using hd'
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs
      (hcont_rhs.intervalIntegrable_of_Icc ht1_le_t2)
    have h_eval_le : K * (t2 ^ (1 - q) / (1 - q)) - K * (t1 ^ (1 - q) / (1 - q)) ≤
        (K / (q - 1)) * t1 ^ (1 - q) := by
      have h1q_neg : 1 - q < 0 := by linarith
      have ht2_neg : K * (t2 ^ (1 - q) / (1 - q)) ≤ 0 := by
        have hK : 0 ≤ K := by positivity
        have ht2_nn : 0 ≤ t2 ^ (1 - q) := Real.rpow_nonneg (ht1_pos.trans_le ht1_le_t2).le _
        exact mul_nonpos_of_nonneg_of_nonpos hK (div_nonpos_of_nonneg_of_nonpos ht2_nn h1q_neg.le)
      have h_eq : - (K * (t1 ^ (1 - q) / (1 - q))) = (K / (q - 1)) * t1 ^ (1 - q) := by
        have : q - 1 ≠ 0 := by linarith
        have : 1 - q = -(q - 1) := by ring
        rw [this, div_neg]; ring
      linarith
    have ht1_pow_eq : t1 ^ (1 - q) = (P : ℝ) ^ (2 * h - l) := by
      dsimp [t1, q]
      rw [← Real.rpow_mul hP_pos.le]
      congr 1; field_simp [show l ≠ 0 by linarith]; ring
    have hC1_eq : K / (q - 1) = C1 := rfl
    rw [ht1_pow_eq] at h_eval h_eval_le
    rw [hC1_eq] at h_eval_le
    linarith [hint_rhs, h_eval, h_eval_le]
  have hint_t2_half : ∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤
      C0 ^ (2 * h) * (P : ℝ) ^ (2 * h - l) := by
    have hpt : ∀ ξ ∈ Set.Icc t2 (1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤
        (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := by
      intro ξ hξ
      exact pow_le_pow_left₀ (norm_nonneg _) (h_large P hP_lg ξ hξ.1 hξ.2) (2 * h)
    have hub := intervalIntegral.integral_mono_on ht2_le_half
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t2 (1 / 2))
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) t2 (1 / 2)) hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hub
    have hlen : 1 / 2 - t2 ≤ 1 := by linarith [ht1_pos.trans_le ht1_le_t2]
    have hpow_le : (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) ≤ (P : ℝ) ^ (2 * (h : ℝ) - l) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ P)) (by linarith)
    have hrhs_eq : (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) =
        C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) := by
      rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le]
      congr 2; push_cast; ring
    calc ∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)
        ≤ (1 / 2 - t2) * (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := hub
      _ ≤ 1 * (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := by gcongr
      _ = C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) := by rw [one_mul, hrhs_eq]
      _ ≤ C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) - l) := by gcongr
      _ = C0 ^ (2 * h) * (P : ℝ) ^ (2 * h - l) := by congr 2
  rw [hsplit_sym, hsplit1]
  have hsum_half : (∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) ≤
      (1 + C1 + C0 ^ (2 * h)) * (P : ℝ) ^ (2 * h - l) := by
    linarith [hint_0_t1, hint_t1_t2, hint_t2_half]
  calc 2 * ((∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
        (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
        (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)))
      ≤ 2 * ((1 + C1 + C0 ^ (2 * h)) * (P : ℝ) ^ (2 * h - l)) := by gcongr
    _ = C_tot * (P : ℝ) ^ (2 * h - l) := by dsimp [C_tot]; ring

/-! ### Part 3: Integer Exponents (Weyl's Inequality and Major/Minor Arcs) -/

/-- Split a natural number `n ≥ 1` at a prime `p` into `p ^ v * a` with `p ∤ a`. -/
lemma nat_split_prime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ v a : ℕ, 1 ≤ a ∧ ¬ p ∣ a ∧ n = p ^ v * a := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp at hn
        · exact hm
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm1 hp.one_lt
      obtain ⟨v, a, ha1, hpa, hEq⟩ := ih m hm_lt hm1
      refine ⟨v + 1, a, ha1, hpa, ?_⟩
      rw [hEq, pow_succ']; ring
    · exact ⟨0, n, hn, hd, by simp⟩

/-- Elementary bound `(v + 1 : ℝ) ≤ M * (p ^ v : ℝ) ^ (1 / (M : ℝ))` for `p ≥ 2`,
and without `M` when `p ≥ 2 ^ M`. -/
lemma prime_power_divisor_weight {M p v : ℕ} (hM : 1 ≤ M) (hp : 2 ≤ p) :
    (v + 1 : ℝ) ≤ (if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h2pow : ∀ q : ℕ, (q + 1 : ℝ) ≤ (2 : ℝ) ^ q := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast Nat.one_le_pow q 2 (by norm_num)
      calc ((q + 1 : ℕ) : ℝ) + 1 = (q : ℝ) + 1 + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ q + 1 := by linarith
        _ ≤ (2 : ℝ) ^ q + (2 : ℝ) ^ q := by linarith
        _ = (2 : ℝ) ^ (q + 1) := by ring
  have hrpow_ge2 : (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) ≤ ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
    have h2v_le : (2 : ℝ) ^ v ≤ ((p ^ v : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hp v
    calc (2 : ℝ) ^ ((v : ℝ) / (M : ℝ))
        = ((2 : ℝ) ^ (v : ℝ)) ^ (1 / (M : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ = ((2 : ℝ) ^ v) ^ (1 / (M : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_le_rpow (by positivity) h2v_le (by positivity)
  split_ifs with hlt
  · set q := v / M
    have hq_le : v ≤ M * q + (M - 1) := by
      have : v = M * q + v % M := (Nat.div_add_mod v M).symm
      have hmod : v % M ≤ M - 1 := Nat.le_pred_of_lt (Nat.mod_lt v hM)
      omega
    have hv1 : (v + 1 : ℝ) ≤ (M : ℝ) * (q + 1 : ℝ) := by
      have hnat : v + 1 ≤ M * (q + 1) := by
        have hm_exp : M * (q + 1) = M * q + M := by ring
        omega
      exact_mod_cast hnat
    have hq_div : (q : ℝ) ≤ (v : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have hqm : q * M ≤ v := by dsimp [q]; rw [mul_comm]; exact Nat.mul_div_le v M
      exact_mod_cast hqm
    have h2q : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) q]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_div
    calc (v + 1 : ℝ)
        ≤ (M : ℝ) * (q + 1 : ℝ) := hv1
      _ ≤ (M : ℝ) * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left (h2pow q) hM_pos.le
      _ ≤ (M : ℝ) * (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h2q hM_pos.le
      _ ≤ (M : ℝ) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hrpow_ge2 hM_pos.le
  · push Not at hlt
    have h2M_le_p : (2 : ℝ) ^ M ≤ (p : ℝ) := by exact_mod_cast hlt
    have h2_le_pM : (2 : ℝ) ≤ (p : ℝ) ^ (1 / (M : ℝ)) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (M : ℝ)) ^ (1 / (M : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hM_pos.ne', Real.rpow_one]
        _ = ((2 : ℝ) ^ M) ^ (1 / (M : ℝ)) := by rw [Real.rpow_natCast]
        _ ≤ (p : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_le_rpow (by positivity) h2M_le_p (by positivity)
    calc (v + 1 : ℝ) ≤ (2 : ℝ) ^ v := h2pow v
      _ ≤ ((p : ℝ) ^ (1 / (M : ℝ))) ^ v := pow_le_pow_left₀ (by norm_num) h2_le_pM v
      _ = ((p : ℝ) ^ (1 / (M : ℝ))) ^ (v : ℝ) := (Real.rpow_natCast _ v).symm
      _ = (p : ℝ) ^ ((v : ℝ) * (1 / (M : ℝ))) := by
          rw [← Real.rpow_mul hp_pos.le]; congr 1; ring
      _ = ((p : ℝ) ^ (v : ℝ)) ^ (1 / (M : ℝ)) := Real.rpow_mul hp_pos.le _ _
      _ = 1 * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
          rw [Real.rpow_natCast, one_mul]; norm_cast

/-- Divisor function bound: for any `M ≥ 1`, `d(n) ≤ M^(2^M) * n^(1/M)` for all `n ≥ 1`. -/
lemma card_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ (M : ℝ) ^ (2 ^ M) * (n : ℝ) ^ (1 / (M : ℝ)) := by
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤
        (∏ q ∈ Finset.range (2 ^ M), if q ∣ n then (M : ℝ) else 1) * (n : ℝ) ^ (1 / (M : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
        have h1_eq : (1 : ℝ) = ∏ _q ∈ Finset.range (2 ^ M), (1 : ℝ) := by simp only [Finset.prod_const_one]
        conv_lhs => rw [h1_eq]
        exact Finset.prod_le_prod (fun _ _ => by norm_num)
          (fun q _ => by
            split_ifs
            · exact_mod_cast hM
            · exact le_rfl)
      · set p := n.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨v, a, ha1, hpa, hEq⟩ := nat_split_prime hp_prime n hn
        have ha_lt : a < n := by
          have hv1 : 1 ≤ v := by
            rcases Nat.eq_zero_or_pos v with rfl | hv
            · simp only [pow_zero, one_mul] at hEq
              exact absurd (hEq ▸ hp_dvd) hpa
            · exact hv
          have hpv_gt1 : 1 < p ^ v := one_lt_pow₀ hp_prime.one_lt (by omega)
          calc a = 1 * a := (one_mul a).symm
            _ < p ^ v * a := Nat.mul_lt_mul_of_pos_right hpv_gt1 ha1
            _ = n := hEq.symm
        have hih := ih a ha_lt ha1
        have hpv_card : (p ^ v).divisors.card ≤ v + 1 := by
          have hsub : (p ^ v).divisors ⊆ (Finset.range (v + 1)).image (p ^ ·) := by
            intro d hd
            rw [Nat.mem_divisors] at hd
            obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp hd.1
            exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
          exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
        -- Actually let's check `div_card_mul` from `hEq` and `hcop`
        have hdiv_le : n.divisors.card ≤ (v + 1) * a.divisors.card := by
          have hsub : n.divisors ⊆ ((p ^ v).divisors ×ˢ a.divisors).image (fun x => x.1 * x.2) := by
            intro d hd
            rw [Nat.mem_divisors] at hd
            have hd' : d ∣ p ^ v * a := hEq ▸ hd.1
            obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd'
            refine Finset.mem_image.mpr ⟨(d1, d2), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
            · exact Nat.mem_divisors.mpr ⟨hd1, (pow_pos hp_prime.pos v).ne'⟩
            · exact Nat.mem_divisors.mpr ⟨hd2, (by omega : a ≠ 0)⟩
          calc n.divisors.card
              ≤ (((p ^ v).divisors ×ˢ a.divisors).image (fun x => x.1 * x.2)).card := Finset.card_le_card hsub
            _ ≤ ((p ^ v).divisors ×ˢ a.divisors).card := Finset.card_image_le
            _ = (p ^ v).divisors.card * a.divisors.card := Finset.card_product _ _
            _ ≤ (v + 1) * a.divisors.card := Nat.mul_le_mul_right _ hpv_card
        have h_pv_wt := prime_power_divisor_weight hM hp_prime.two_le (v := v)
        have hprod_mul : (if p < 2 ^ M then (M : ℝ) else 1) *
            (∏ q ∈ Finset.range (2 ^ M), if q ∣ a then (M : ℝ) else 1) ≤
            ∏ q ∈ Finset.range (2 ^ M), if q ∣ n then (M : ℝ) else 1 := by
          have h_term : ∀ q ∈ Finset.range (2 ^ M),
              (if q ∣ a then (M : ℝ) else 1) ≤ if q ∣ n then (M : ℝ) else 1 := by
            intro q _
            by_cases hqa : q ∣ a
            · have hqn : q ∣ n := hEq ▸ dvd_mul_of_dvd_right hqa _
              simp [hqa, hqn]
            · simp only [hqa, ↓reduceIte]
              split_ifs <;> [exact_mod_cast hM; exact le_rfl]
          split_ifs with hp_lt
          · rw [← Finset.mul_prod_erase (Finset.range (2 ^ M)) (fun q => if q ∣ a then (M : ℝ) else 1)
              (Finset.mem_range.mpr hp_lt)]
            rw [← Finset.mul_prod_erase (Finset.range (2 ^ M)) (fun q => if q ∣ n then (M : ℝ) else 1)
              (Finset.mem_range.mpr hp_lt)]
            simp only [hpa, ↓reduceIte, hp_dvd, one_mul]
            exact mul_le_mul_of_nonneg_left
              (Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity)
                (fun q hq => h_term q (Finset.mem_of_mem_erase hq)))
              (by positivity)
          · rw [one_mul]
            exact Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity) h_term
        have hrpow_mul : ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) * (a : ℝ) ^ (1 / (M : ℝ)) =
            (n : ℝ) ^ (1 / (M : ℝ)) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; exact_mod_cast hEq.symm
        have ha_prod_nn : 0 ≤ ∏ q ∈ Finset.range (2 ^ M), if q ∣ a then (M : ℝ) else 1 :=
          Finset.prod_nonneg (fun _ _ => by split_ifs <;> positivity)
        have h_rhs_nn : 0 ≤ (if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
          split_ifs <;> positivity
        calc (n.divisors.card : ℝ)
            ≤ (v + 1 : ℝ) * (a.divisors.card : ℝ) := by exact_mod_cast hdiv_le
          _ ≤ ((if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ))) *
              ((∏ q ∈ Finset.range (2 ^ M), if q ∣ a then (M : ℝ) else 1) * (a : ℝ) ^ (1 / (M : ℝ))) :=
              mul_le_mul h_pv_wt hih (Nat.cast_nonneg _) h_rhs_nn
          _ = ((if p < 2 ^ M then (M : ℝ) else 1) *
              (∏ q ∈ Finset.range (2 ^ M), if q ∣ a then (M : ℝ) else 1)) *
              (((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) * (a : ℝ) ^ (1 / (M : ℝ))) := by ring
          _ ≤ (∏ q ∈ Finset.range (2 ^ M), if q ∣ n then (M : ℝ) else 1) * (n : ℝ) ^ (1 / (M : ℝ)) := by
              rw [hrpow_mul]
              exact mul_le_mul_of_nonneg_right hprod_mul (by positivity)
  intro n hn
  have hprod_le : (∏ q ∈ Finset.range (2 ^ M), if q ∣ n then (M : ℝ) else 1) ≤ (M : ℝ) ^ (2 ^ M) := by
    calc ∏ q ∈ Finset.range (2 ^ M), (if q ∣ n then (M : ℝ) else 1)
        ≤ ∏ _q ∈ Finset.range (2 ^ M), (M : ℝ) :=
          Finset.prod_le_prod (fun _ _ => by split_ifs <;> positivity)
            (fun _ _ => by split_ifs <;> [exact le_rfl; exact_mod_cast hM])
      _ = (M : ℝ) ^ (2 ^ M) := by simp
  exact (hmain n hn).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-- Dirichlet's approximation theorem: for any `t : ℝ` and `R ≥ 1`, there exist `a : ℤ`, `q : ℕ`
with `1 ≤ q`, `(q : ℝ) ≤ R`, `Int.gcd a q = 1`, and `|t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)`. -/
lemma dirichlet_approx (t : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ R ∧ Int.gcd a q = 1 ∧ |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * R) := by
  set Q : ℕ := Nat.floor R
  have hQ1 : 1 ≤ Q := Nat.floor_pos.mpr hR
  have hQR : (Q : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRlt : R < (Q : ℝ) + 1 := Nat.lt_floor_add_one R
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hraw : ∃ (a0 : ℤ) (q0 : ℕ), 1 ≤ q0 ∧ q0 ≤ Q ∧ |(q0 : ℝ) * t - (a0 : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
    by_cases h_end : ∃ n ∈ Finset.Icc 1 Q,
        Int.fract ((n : ℝ) * t) < 1 / ((Q : ℝ) + 1) ∨
        ((Q : ℝ) / ((Q : ℝ) + 1) ≤ Int.fract ((n : ℝ) * t))
    · obtain ⟨n, hn, hcase⟩ := h_end
      rw [Finset.mem_Icc] at hn
      rcases hcase with hlt | hge
      · refine ⟨⌊(n : ℝ) * t⌋, n, hn.1, hn.2, ?_⟩
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact hlt.le
      · refine ⟨⌊(n : ℝ) * t⌋ + 1, n, hn.1, hn.2, ?_⟩
        have hfrac : (n : ℝ) * t - ((⌊(n : ℝ) * t⌋ + 1 : ℤ) : ℝ) = Int.fract ((n : ℝ) * t) - 1 := by
          push_cast; unfold Int.fract; ring
        have hlt1 : Int.fract ((n : ℝ) * t) < 1 := Int.fract_lt_one _
        rw [hfrac, abs_of_nonpos (by linarith)]
        have hqeq : 1 - (Q : ℝ) / ((Q : ℝ) + 1) = 1 / ((Q : ℝ) + 1) := by
          field_simp [hQ1_pos.ne']; ring
        linarith
    · push Not at h_end
      have hQ2 : 2 ≤ Q := by
        by_contra hlt
        have hQeq : Q = 1 := by omega
        have h1 := h_end 1 (Finset.mem_Icc.mpr ⟨le_rfl, hQ1⟩)
        simp only [hQeq, Nat.cast_one] at h1
        linarith
      let box : ℕ → ℕ := fun n => Nat.floor (((Q : ℝ) + 1) * Int.fract ((n : ℝ) * t))
      have hmaps : ∀ n ∈ Finset.Icc 1 Q, box n ∈ Finset.Icc 1 (Q - 1) := by
        intro n hn
        have hbd := h_end n hn
        have hlo : (1 : ℝ) ≤ ((Q : ℝ) + 1) * Int.fract ((n : ℝ) * t) := by
          have := hbd.1
          rw [div_le_iff₀ hQ1_pos] at this
          linarith
        have hhi : ((Q : ℝ) + 1) * Int.fract ((n : ℝ) * t) < (Q : ℝ) := by
          have := hbd.2
          rw [lt_div_iff₀ hQ1_pos] at this
          linarith
        rw [Finset.mem_Icc]
        refine ⟨Nat.floor_pos.mpr hlo, ?_⟩
        have hltQ : box n < Q := (Nat.floor_lt (by positivity)).mpr hhi
        omega
      have hcard : (Finset.Icc 1 (Q - 1)).card < (Finset.Icc 1 Q).card := by
        simp only [Nat.card_Icc]; omega
      obtain ⟨m0, hm0, n0, hn0, hne0, heq0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
      have hpair : ∀ m n : ℕ, m ∈ Finset.Icc 1 Q → n ∈ Finset.Icc 1 Q → box m = box n → m < n →
          ∃ (a0 : ℤ) (q0 : ℕ), 1 ≤ q0 ∧ q0 ≤ Q ∧ |(q0 : ℝ) * t - (a0 : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
        intro m n hm hn heq hmn
        rw [Finset.mem_Icc] at hm hn
        have hm_floor : (box m : ℝ) ≤ ((Q : ℝ) + 1) * Int.fract ((m : ℝ) * t) ∧
            ((Q : ℝ) + 1) * Int.fract ((m : ℝ) * t) < (box m : ℝ) + 1 :=
          ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
        have hn_floor : (box n : ℝ) ≤ ((Q : ℝ) + 1) * Int.fract ((n : ℝ) * t) ∧
            ((Q : ℝ) + 1) * Int.fract ((n : ℝ) * t) < (box n : ℝ) + 1 :=
          ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
        rw [heq] at hm_floor
        have hdiff_abs : |Int.fract ((n : ℝ) * t) - Int.fract ((m : ℝ) * t)| ≤ 1 / ((Q : ℝ) + 1) := by
          rw [abs_le]
          constructor
          · rw [← neg_div, div_le_iff₀ hQ1_pos]
            nlinarith
          · rw [le_div_iff₀ hQ1_pos]
            nlinarith
        refine ⟨⌊(n : ℝ) * t⌋ - ⌊(m : ℝ) * t⌋, n - m, by omega, by omega, ?_⟩
        have h_eq : ((n - m : ℕ) : ℝ) * t - ((⌊(n : ℝ) * t⌋ - ⌊(m : ℝ) * t⌋ : ℤ) : ℝ) =
            Int.fract ((n : ℝ) * t) - Int.fract ((m : ℝ) * t) := by
          rw [Nat.cast_sub hmn.le]; push_cast; unfold Int.fract; ring
        rwa [h_eq]
      rcases Nat.lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hpair m0 n0 hm0 hn0 heq0 hlt
      · exact hpair n0 m0 hn0 hm0 heq0.symm hgt
  obtain ⟨a0, q0, hq0_ge1, hq0_le, happrox⟩ := hraw
  set g : ℕ := Int.gcd a0 q0
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun hg0 => by
    have : (q0 : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    omega)
  have hg_dvd_q : g ∣ q0 := by exact_mod_cast Int.gcd_dvd_right a0 q0
  have hg_dvd_a : (g : ℤ) ∣ a0 := Int.gcd_dvd_left a0 q0
  set q : ℕ := q0 / g
  set a : ℤ := a0 / g
  have hq_eq : q * g = q0 := Nat.div_mul_cancel hg_dvd_q
  have ha_eq : a * (g : ℤ) = a0 := Int.ediv_mul_cancel hg_dvd_a
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := Nat.eq_zero_of_not_pos (by omega)
    have h0 : 0 = q0 := by rw [← hq_eq, hqz, zero_mul]
    omega
  have hq_le_R : (q : ℝ) ≤ R := by
    have hq_le_q0 : q ≤ q0 := Nat.div_le_self q0 g
    exact (by exact_mod_cast hq_le_q0 : (q : ℝ) ≤ q0).trans ((by exact_mod_cast hq0_le : (q0 : ℝ) ≤ Q).trans hQR)
  have hcop : Int.gcd a q = 1 := by
    have ha_nat : a.natAbs * g = a0.natAbs := by
      have h1 : (a * (g : ℤ)).natAbs = a0.natAbs := congrArg Int.natAbs ha_eq
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
    have hmul : Nat.gcd a0.natAbs q0 = Nat.gcd a.natAbs q * g := by
      rw [← ha_nat, ← hq_eq, Nat.gcd_mul_right]
    change g = Nat.gcd a.natAbs q * g at hmul
    exact (Nat.eq_of_mul_eq_mul_right hg_pos (hmul.symm.trans (one_mul g).symm))
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_ge1
  have h_rat_eq : (a : ℝ) / (q : ℝ) = (a0 : ℝ) / (q0 : ℝ) := by
    have hqg_r : (q : ℝ) * (g : ℝ) = (q0 : ℝ) := by exact_mod_cast hq_eq
    have hag_r : (a : ℝ) * (g : ℝ) = (a0 : ℝ) := by exact_mod_cast ha_eq
    have hq_ne : (q : ℝ) ≠ 0 := (by exact_mod_cast hq1 : (0 : ℝ) < q).ne'
    have hg_ne : (g : ℝ) ≠ 0 := (by exact_mod_cast hg_pos : (0 : ℝ) < g).ne'
    calc (a : ℝ) / (q : ℝ) = ((a : ℝ) * (g : ℝ)) / ((q : ℝ) * (g : ℝ)) := by
          field_simp [hq_ne, hg_ne]
      _ = (a0 : ℝ) / (q0 : ℝ) := by rw [hag_r, hqg_r]
  refine ⟨a, q, hq1, hq_le_R, hcop, ?_⟩
  rw [h_rat_eq]
  have h_abs_div : |t - (a0 : ℝ) / (q0 : ℝ)| = |(q0 : ℝ) * t - (a0 : ℝ)| / (q0 : ℝ) := by
    have : t - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * t - (a0 : ℝ)) / (q0 : ℝ) := by
      field_simp [hq0_pos.ne']
    rw [this, abs_div, abs_of_pos hq0_pos]
  rw [h_abs_div]
  have h1_le : 1 / ((Q : ℝ) + 1) ≤ 1 / R := one_div_le_one_div_of_le (by linarith) hRlt.le
  have hq_pos' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_le_q0 : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast Nat.div_le_self q0 g
  calc |(q0 : ℝ) * t - (a0 : ℝ)| / (q0 : ℝ)
      ≤ (1 / ((Q : ℝ) + 1)) / (q0 : ℝ) := div_le_div_of_nonneg_right happrox hq0_pos.le
    _ ≤ (1 / R) / (q0 : ℝ) := div_le_div_of_nonneg_right h1_le hq0_pos.le
    _ ≤ (1 / R) / (q : ℝ) := div_le_div_of_nonneg_left (by positivity) hq_pos' hq_le_q0
    _ = 1 / ((q : ℝ) * R) := by rw [div_div, mul_comm]

/-- Distance from `x : ℝ` to the nearest integer, in `[0, 1/2]`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  simpa [distToInt] using abs_sub_round x

lemma distToInt_le_abs_sub (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  simpa [distToInt] using round_le x n

lemma distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ n : ℤ, x = n := by
  unfold distToInt
  rw [abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => ⟨round x, h⟩, fun ⟨n, hn⟩ => by rw [hn, round_intCast]⟩

/-- Lower bound on `distToInt (u / q + ε)` when `q ≥ 1` and `ε` is small. -/
lemma distToInt_add_div_ge (u : ℤ) {q : ℕ} {ε : ℝ} :
    distToInt (((u : ℝ) / (q : ℝ)) + ε) ≥ distToInt ((u : ℝ) / (q : ℝ)) - |ε| := by
  unfold distToInt
  set n := round (((u : ℝ) / (q : ℝ)) + ε)
  have h1 : |((u : ℝ) / (q : ℝ)) - (round ((u : ℝ) / (q : ℝ)) : ℝ)| ≤ |((u : ℝ) / (q : ℝ)) - (n : ℝ)| :=
    round_le _ n
  have h2 : |((u : ℝ) / (q : ℝ)) - (n : ℝ)| - |ε| ≤ |((u : ℝ) / (q : ℝ)) + ε - (n : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (((u : ℝ) / (q : ℝ)) - (n : ℝ)) (-ε)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  linarith

/-- Safe reciprocal truncation `min P (1 / distToInt α)`, returning `P` when `distToInt α = 0`. -/
noncomputable def recDist (P : ℕ) (α : ℝ) : ℝ :=
  if distToInt α = 0 then (P : ℝ) else min (P : ℝ) (1 / distToInt α)

lemma recDist_nonneg (P : ℕ) (α : ℝ) : 0 ≤ recDist P α := by
  unfold recDist
  split_ifs
  · exact Nat.cast_nonneg P
  · exact le_min (Nat.cast_nonneg P) (one_div_nonneg.mpr (distToInt_nonneg α))

lemma recDist_le_P (P : ℕ) (α : ℝ) : recDist P α ≤ (P : ℝ) := by
  unfold recDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma recDist_le_inv {P : ℕ} {α d : ℝ} (hd_pos : 0 < d) (hd : d ≤ distToInt α) :
    recDist P α ≤ 1 / d := by
  unfold recDist
  split_ifs with h0
  · linarith [h0 ▸ hd]
  · exact (min_le_right _ _).trans (one_div_le_one_div_of_le hd_pos hd)

lemma norm_e_geom_sum_recDist (θ : ℝ) (A B : ℤ) (hAB : A ≤ B) :
    ‖∑ n ∈ Finset.Icc A B, e (θ * (n : ℝ))‖ ≤ recDist (Int.toNat (B - A + 1)) θ := by
  set N : ℕ := Int.toNat (B - A + 1)
  have hN_eq : (N : ℤ) = B - A + 1 := by omega
  have htriv : ‖∑ n ∈ Finset.Icc A B, e (θ * (n : ℝ))‖ ≤ (N : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc A B, e (θ * (n : ℝ))‖
        ≤ ∑ _n ∈ Finset.Icc A B, ‖e (θ * (_n : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ Finset.Icc A B, (1 : ℝ) := by simp [norm_e]
      _ = ((Finset.Icc A B).card : ℝ) := by simp
      _ = (N : ℝ) := by
          rw [Int.card_Icc]; congr 1; omega
  unfold recDist
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hdist_pos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    -- Use `m = round θ`, `δ = θ - m` so `|δ| = distToInt θ ∈ (0, 1/2]`
    set m : ℤ := round θ
    set δ : ℝ := θ - (m : ℝ)
    have hδ_abs : |δ| = distToInt θ := rfl
    have hδ_ne : δ ≠ 0 := by intro h; exact h0 (by rw [← hδ_abs, h, abs_zero])
    have hδ_pos_abs : 0 < |δ| := abs_pos.mpr hδ_ne
    have hδ_le : |δ| ≤ 1 / 2 := distToInt_le_half θ
    have he_eq : ∀ n : ℤ, e (θ * (n : ℝ)) = e (δ * (n : ℝ)) := by
      intro n
      have : θ * (n : ℝ) = δ * (n : ℝ) + ((m * n : ℤ) : ℝ) := by
        push_cast; dsimp [δ]; ring
      rw [this, e_int_add]
    have he_mul_nat : ∀ j : ℕ, e ((j : ℝ) * δ) = e δ ^ j := by
      intro j
      induction j with
      | zero => simp [e]
      | succ j ih =>
        have : ((j + 1 : ℕ) : ℝ) * δ = (j : ℝ) * δ + δ := by push_cast; ring
        rw [this, e_add, ih, pow_succ]
    have hshift : ∑ n ∈ Finset.Icc A B, e (θ * (n : ℝ)) =
        e (δ * (A : ℝ)) * ∑ j ∈ Finset.range N, e (δ) ^ j := by
      calc ∑ n ∈ Finset.Icc A B, e (θ * (n : ℝ))
          = ∑ n ∈ Finset.Icc A B, e (δ * (n : ℝ)) := Finset.sum_congr rfl (fun n _ => he_eq n)
        _ = ∑ j ∈ Finset.range N, e (δ * ((A + (j : ℤ) : ℤ) : ℝ)) := by
            refine Finset.sum_bij (fun n _ => Int.toNat (n - A)) ?_ ?_ ?_ ?_
            · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
            · intro n1 hn1 n2 hn2 heq
              rw [Finset.mem_Icc] at hn1 hn2; omega
            · intro j hj; rw [Finset.mem_range] at hj
              refine ⟨A + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [Finset.mem_Icc] at hn
              have h_idx : A + (Int.toNat (n - A) : ℤ) = n := by omega
              rw [h_idx]
        _ = ∑ j ∈ Finset.range N, e (δ * (A : ℝ)) * (e δ) ^ j := by
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have : δ * ((A + (j : ℤ) : ℤ) : ℝ) = δ * (A : ℝ) + (j : ℝ) * δ := by push_cast; ring
            rw [this, e_add, he_mul_nat]
        _ = e (δ * (A : ℝ)) * ∑ j ∈ Finset.range N, (e δ) ^ j := (Finset.mul_sum _ _ _).symm
    -- Represent `e δ` as `e θ'` with `0 < θ' < 1` and `sin(π θ') = sin(π |δ|)`
    obtain ⟨θ', hθ0, hθ1, heθ', hsinθ'⟩ : ∃ θ' : ℝ,
        0 < θ' ∧ θ' < 1 ∧ e δ = e θ' ∧ Real.sin (Real.pi * θ') = Real.sin (Real.pi * |δ|) := by
      have hδ_abs_bds := abs_le.mp hδ_le
      rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
      · refine ⟨δ + 1, by linarith [hδ_abs_bds.1], by linarith, (e_periodic δ).symm, ?_⟩
        rw [mul_add, mul_one, Real.sin_add_pi, abs_of_neg hneg, mul_neg, Real.sin_neg]
      · exact ⟨δ, hpos, by linarith [hδ_abs_bds.2], rfl, by rw [abs_of_pos hpos]⟩
    have heδ_sub_ne : e δ - 1 ≠ 0 := by rw [heθ']; exact (e_sub_one_inv hθ0 hθ1).1
    have heδ_ne : e δ ≠ 1 := sub_ne_zero.mp heδ_sub_ne
    rw [hshift, norm_mul, norm_e, one_mul, geom_sum_eq heδ_ne, div_eq_mul_inv, norm_mul]
    have hnum : ‖e δ ^ N - 1‖ ≤ 2 := by
      calc ‖e δ ^ N - 1‖ ≤ ‖e δ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖e δ‖ ^ N + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [norm_e, one_pow]; norm_num
    have hinv_norm : ‖(e δ - 1)⁻¹‖ ≤ 1 / (2 * distToInt θ) := by
      rw [← one_div, heθ', norm_e_sub_one_inv hθ0 hθ1, hsinθ']
      have h_sin := sin_ge_half_mul (φ := Real.pi * |δ|) (by positivity)
        (by nlinarith [Real.pi_pos, Real.pi_gt_three, hδ_le])
      have h_sin_ge : distToInt θ ≤ Real.sin (Real.pi * |δ|) := by
        rw [← hδ_abs]
        nlinarith [Real.pi_gt_three]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc ‖e δ ^ N - 1‖ * ‖(e δ - 1)⁻¹‖
        ≤ 2 * (1 / (2 * distToInt θ)) := mul_le_mul hnum hinv_norm (norm_nonneg _) (by norm_num)
      _ = 1 / distToInt θ := by ring

/-- Harmonic sum bound `∑_{j=1}^q 1/j ≤ 1 + Nat.log 2 q`. -/
lemma harmonic_le_log2 (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, (1 / (j : ℝ)) ≤ 1 + (Nat.log 2 q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  set L := Nat.log 2 q
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℕ => Nat.log 2 j) (t := Finset.range (L + 1))
    (fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hj.2)))]
  calc ∑ i ∈ Finset.range (L + 1),
        ∑ j ∈ (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℝ))
      ≤ ∑ i ∈ Finset.range (L + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hfib_sub : (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i) ⊆
            Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)) := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rw [Finset.mem_Ico, ← hj.2]
          exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) j⟩
        calc ∑ j ∈ (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℝ))
            ≤ ∑ j ∈ Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (j : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => by positivity)
          _ ≤ ∑ _j ∈ Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / ((2 ^ i : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Finset.mem_Ico] at hj
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj.1)
          _ = ((Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1))).card : ℝ) * (1 / ((2 ^ i : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 ^ (i + 1) - 2 ^ i : ℕ) : ℝ) * (1 / ((2 ^ i : ℕ) : ℝ)) := by rw [Nat.card_Ico]
          _ = 1 := by
              have : 2 ^ (i + 1) - 2 ^ i = 2 ^ i := by rw [pow_succ]; omega
              rw [this]
              have h2i_ne : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h2i_ne]
    _ = 1 + (L : ℝ) := by simp [add_comm]

/-- Sum of `recDist P (m * t)` over a single block `[B+1, B+q]` of length `q`. -/
lemma sum_recDist_block {P q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {t : ℝ} (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (B : ℤ) :
    ∑ r ∈ Finset.Icc 1 q, recDist P ((B + (r : ℤ) : ℤ) * t) ≤
      3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Write `B * t = c / q + θ` with `|θ| ≤ 1 / (2 q)`
  set c : ℤ := round ((q : ℝ) * ((B : ℝ) * t))
  set θ : ℝ := (B : ℝ) * t - (c : ℝ) / (q : ℝ)
  have hθ_bd : |θ| ≤ 1 / (2 * (q : ℝ)) := by
    have hc := abs_sub_round ((q : ℝ) * ((B : ℝ) * t))
    have hmul : (q : ℝ) * θ = (q : ℝ) * ((B : ℝ) * t) - (c : ℝ) := by
      dsimp [θ]; field_simp [hq_pos.ne']
    have hdiv : |θ| = |(q : ℝ) * θ| / (q : ℝ) := by
      rw [abs_mul, abs_of_pos hq_pos, mul_div_cancel_left₀ _ hq_pos.ne']
    rw [hdiv, hmul]
    calc |(q : ℝ) * ((B : ℝ) * t) - (c : ℝ)| / (q : ℝ)
        ≤ (1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right hc hq_pos.le
      _ = 1 / (2 * (q : ℝ)) := by ring
  -- Define symmetric residue `symRes (u : ℤ) : ℤ` in `(-q/2, q/2]`
  let symRes : ℤ → ℤ := fun u =>
    let r0 := u % (q : ℤ)
    if 2 * r0 ≤ (q : ℤ) then r0 else r0 - (q : ℤ)
  have hsym_cong : ∀ u : ℤ, ∃ k : ℤ, u = k * (q : ℤ) + symRes u := by
    intro u
    dsimp [symRes]
    have he : (u / (q : ℤ)) * (q : ℤ) + u % (q : ℤ) = u := by
      rw [mul_comm]; exact Int.mul_ediv_add_emod u (q : ℤ)
    split_ifs
    · exact ⟨u / (q : ℤ), by linarith⟩
    · exact ⟨u / (q : ℤ) + 1, by linarith⟩
  have hsym_inj : ∀ r1 r2 : ℕ, r1 ∈ Finset.Icc 1 q → r2 ∈ Finset.Icc 1 q →
      symRes (c + (r1 : ℤ) * a) = symRes (c + (r2 : ℤ) * a) → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    rw [Finset.mem_Icc] at hr1 hr2
    have hmod : (c + (r1 : ℤ) * a) % (q : ℤ) = (c + (r2 : ℤ) * a) % (q : ℤ) := by
      dsimp [symRes] at heq
      have h0 : 0 ≤ (c + (r1 : ℤ) * a) % (q : ℤ) ∧ (c + (r1 : ℤ) * a) % (q : ℤ) < q :=
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      have h1 : 0 ≤ (c + (r2 : ℤ) * a) % (q : ℤ) ∧ (c + (r2 : ℤ) * a) % (q : ℤ) < q :=
        ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
      split_ifs at heq <;> omega
    have hdvd : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * a := by
      have hsub_mod : ((c + (r1 : ℤ) * a) - (c + (r2 : ℤ) * a)) % (q : ℤ) = 0 := by
        rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
      have h_eq_sub : (c + (r1 : ℤ) * a) - (c + (r2 : ℤ) * a) = ((r1 : ℤ) - (r2 : ℤ)) * a := by ring
      rw [← h_eq_sub]
      exact Int.dvd_of_emod_eq_zero hsub_mod
    have hcop_sym : Nat.Coprime q a.natAbs := Nat.Coprime.symm hcop
    have hdvd_nat : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs * a.natAbs := by
      have : ((q : ℤ)).natAbs ∣ (((r1 : ℤ) - (r2 : ℤ)) * a).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [Int.natAbs_natCast, Int.natAbs_mul] at this
    have hdvd_r : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs := hcop_sym.dvd_of_dvd_mul_right hdvd_nat
    by_contra hne
    have hpos : 0 < ((r1 : ℤ) - (r2 : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
    have hle := Nat.le_of_dvd hpos hdvd_r
    omega
  -- Map `r ∈ Icc 1 q` to `u = symRes (c + r * a)`, whose abs is in `{0, ..., q/2}`, at most 2 hits per j ≥ 1
  let idx : ℕ → ℕ := fun r => (symRes (c + (r : ℤ) * a)).natAbs
  have hterm_bd : ∀ r ∈ Finset.Icc 1 q,
      recDist P ((B + (r : ℤ) : ℤ) * t) ≤
        if idx r ≤ 1 then (P : ℝ) else 4 * (q : ℝ) / (idx r : ℝ) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    split_ifs with hle1
    · exact recDist_le_P P _
    · push Not at hle1
      have hidx_pos : (0 : ℝ) < (idx r : ℝ) := by exact_mod_cast (by omega : 0 < idx r)
      obtain ⟨k, hk⟩ := hsym_cong (c + (r : ℤ) * a)
      set u := symRes (c + (r : ℤ) * a)
      have hu_abs : u.natAbs = idx r := rfl
      have h_dist_u : distToInt ((u : ℝ) / (q : ℝ)) = (idx r : ℝ) / (q : ℝ) := by
        have hu_bd : 2 * |u| ≤ (q : ℤ) := by
          dsimp [u, symRes]
          have hrem : 0 ≤ (c + (r : ℤ) * a) % (q : ℤ) ∧ (c + (r : ℤ) * a) % (q : ℤ) < q :=
            ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
          split_ifs with h2 <;> [rw [abs_of_nonneg hrem.1]; rw [abs_of_nonpos (by omega)]] <;> omega
        have h_half' : |(u : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_div_iff₀ hq_pos (by norm_num)]
          exact_mod_cast (by linarith : |u| * 2 ≤ 1 * (q : ℤ))
        have hmin : |(u : ℝ) / (q : ℝ)| ≤ distToInt ((u : ℝ) / (q : ℝ)) := by
          unfold distToInt
          set z := round ((u : ℝ) / (q : ℝ))
          rcases eq_or_ne z 0 with hz | hz
          · simp [hz]
          · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
            have : |(u : ℝ) / (q : ℝ) - (z : ℝ)| ≥ |(z : ℝ)| - |(u : ℝ) / (q : ℝ)| := by
              have := abs_sub_abs_le_abs_sub ((z : ℝ)) ((u : ℝ) / (q : ℝ))
              rw [abs_sub_comm] at this
              linarith
            linarith
        have hmax : distToInt ((u : ℝ) / (q : ℝ)) ≤ |(u : ℝ) / (q : ℝ)| := distToInt_le_abs_sub _ 0 |>.trans (by simp)
        have heq_u : |(u : ℝ) / (q : ℝ)| = (idx r : ℝ) / (q : ℝ) := by
          rw [abs_div, abs_of_pos hq_pos]
          congr 1
          rcases le_total 0 u with hu0 | hu0
          · have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu0
            have h2 : (idx r : ℝ) = (u : ℝ) := by
              change ((u.natAbs : ℤ) : ℝ) = (u : ℝ)
              rw [h1]
            rw [abs_of_nonneg (by exact_mod_cast hu0), h2]
          · have h1 : (u.natAbs : ℤ) = -u := Int.ofNat_natAbs_of_nonpos hu0
            have h2 : (idx r : ℝ) = -(u : ℝ) := by
              change ((u.natAbs : ℤ) : ℝ) = -(u : ℝ)
              rw [h1, Int.cast_neg]
            rw [abs_of_nonpos (by exact_mod_cast hu0), h2]
        linarith
      -- Relate `(B + r) * t` to `u / q + θ + r * (t - a / q)` modulo integer `k + B * a?`
      have h_split_t : ((B + (r : ℤ) : ℤ) : ℝ) * t =
          (c + (r : ℤ) * a : ℤ) / (q : ℝ) + (θ + (r : ℝ) * (t - (a : ℝ) / (q : ℝ))) := by
        dsimp [θ]; push_cast; ring
      have h_int_u : ((c + (r : ℤ) * a : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) + (u : ℝ) / (q : ℝ) := by
        have hk_r : ((c + (r : ℤ) * a : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) + (u : ℝ) := by exact_mod_cast hk
        rw [hk_r]; field_simp [hq_pos.ne']
      set ε := θ + (r : ℝ) * (t - (a : ℝ) / (q : ℝ))
      have hε_bd : |ε| ≤ 3 / (2 * (q : ℝ)) := by
        have hr_le_q : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.2
        have hrt : |(r : ℝ) * (t - (a : ℝ) / (q : ℝ))| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          calc (r : ℝ) * |t - (a : ℝ) / (q : ℝ)|
              ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) := mul_le_mul hr_le_q ht (abs_nonneg _) hq_pos.le
            _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
        calc |ε| ≤ |θ| + |(r : ℝ) * (t - (a : ℝ) / (q : ℝ))| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hθ_bd hrt
          _ = 3 / (2 * (q : ℝ)) := by ring
      have hdist_eq : distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) = distToInt ((u : ℝ) / (q : ℝ) + ε) := by
        rw [h_split_t, h_int_u, add_assoc]
        unfold distToInt
        have hround : round ((k : ℝ) + ((u : ℝ) / (q : ℝ) + ε)) = k + round ((u : ℝ) / (q : ℝ) + ε) := by
          rw [add_comm (k : ℝ), round_add_intCast]; ring
        rw [hround]; push_cast; ring_nf
      have hdist_ge : (idx r : ℝ) / (4 * (q : ℝ)) ≤ distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) := by
        have h_step := distToInt_add_div_ge u (q := q) (ε := ε)
        rw [← hdist_eq, h_dist_u] at h_step
        have hidx_ge2 : (2 : ℝ) ≤ (idx r : ℝ) := by exact_mod_cast hle1
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        calc (idx r : ℝ) / (4 * (q : ℝ))
            ≤ (idx r : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
              rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ ≤ (idx r : ℝ) / (q : ℝ) - |ε| := by linarith
          _ ≤ distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) := h_step
      calc recDist P (((B + (r : ℤ) : ℤ) : ℝ) * t)
          ≤ 1 / ((idx r : ℝ) / (4 * (q : ℝ))) := recDist_le_inv (by positivity) hdist_ge
        _ = 4 * (q : ℝ) / (idx r : ℝ) := by field_simp [hq_pos.ne', hidx_pos.ne']
  -- Count hits per `j`: for any `j`, `{r ∈ Icc 1 q | idx r = j}.card ≤ 2`
  have hfiber_card : ∀ j : ℕ, ((Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => idx r = j)).card ≤ 2 := by
    intro j
    have hsub : (Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => idx r = j) ⊆
        (Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = (j : ℤ)) ∪
        (Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = -(j : ℤ)) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      set z := symRes (c + (r : ℤ) * a)
      have hz_nat : z.natAbs = j := hr.2
      have hz_abs : z = (j : ℤ) ∨ z = -(j : ℤ) := by omega
      rcases hz_abs with hpos | hneg
      · exact Or.inl ⟨hr.1, hpos⟩
      · exact Or.inr ⟨hr.1, hneg⟩
    have hcard1 : ((Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = (j : ℤ))).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun r1 hr1 r2 hr2 => ?_)
      rw [Finset.mem_filter] at hr1 hr2
      exact hsym_inj r1 r2 hr1.1 hr2.1 (hr1.2.trans hr2.2.symm)
    have hcard2 : ((Finset.Icc (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = -(j : ℤ))).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun r1 hr1 r2 hr2 => ?_)
      rw [Finset.mem_filter] at hr1 hr2
      exact hsym_inj r1 r2 hr1.1 hr2.1 (hr1.2.trans hr2.2.symm)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) |>.trans (by omega)
  have hfiber0 : ((Finset.Icc 1 q).filter (fun r => idx r = 0)).card ≤ 1 := by
    refine Finset.card_le_one.mpr (fun r1 hr1 r2 hr2 => ?_)
    rw [Finset.mem_filter] at hr1 hr2
    have hz1 : symRes (c + (r1 : ℤ) * a) = 0 := Int.natAbs_eq_zero.mp hr1.2
    have hz2 : symRes (c + (r2 : ℤ) * a) = 0 := Int.natAbs_eq_zero.mp hr2.2
    exact hsym_inj r1 r2 hr1.1 hr2.1 (hz1.trans hz2.symm)
  -- Split sum into `idx r ≤ 1` (card ≤ 3) and `2 ≤ idx r ≤ q`
  have hle1_card : ((Finset.Icc 1 q).filter (fun r => idx r ≤ 1)).card ≤ 3 := by
    have hsub : (Finset.Icc 1 q).filter (fun r => idx r ≤ 1) ⊆
        (Finset.Icc 1 q).filter (fun r => idx r = 0) ∪ (Finset.Icc 1 q).filter (fun r => idx r = 1) := by
      intro r hr; rw [Finset.mem_filter] at hr; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr.2 with h0 | h1
      · exact Or.inl ⟨hr.1, h0⟩
      · exact Or.inr ⟨hr.1, h1⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _) |>.trans (by linarith [hfiber0, hfiber_card 1])
  have hidx_le_q : ∀ r ∈ Finset.Icc 1 q, idx r ≤ q := by
    intro r _
    dsimp [idx, symRes]
    have hrem : 0 ≤ (c + (r : ℤ) * a) % (q : ℤ) ∧ (c + (r : ℤ) * a) % (q : ℤ) < q :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    split_ifs <;> omega
  calc ∑ r ∈ Finset.Icc 1 q, recDist P ((B + (r : ℤ) : ℤ) * t)
      ≤ ∑ r ∈ Finset.Icc 1 q, (if idx r ≤ 1 then (P : ℝ) else 4 * (q : ℝ) / (idx r : ℝ)) :=
        Finset.sum_le_sum hterm_bd
    _ = ∑ r ∈ (Finset.Icc 1 q).filter (fun r => idx r ≤ 1), (P : ℝ) +
        ∑ r ∈ (Finset.Icc 1 q).filter (fun r => ¬ idx r ≤ 1), 4 * (q : ℝ) / (idx r : ℝ) := by
        rw [Finset.sum_ite]
    _ ≤ 3 * (P : ℝ) + ∑ j ∈ Finset.Icc 2 q,
          ∑ r ∈ ((Finset.Icc (1 : ℕ) q).filter (fun r => ¬ idx r ≤ 1)).filter (fun r => idx r = j),
            4 * (q : ℝ) / (j : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle1_card) (Nat.cast_nonneg P)
        · rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.Icc 2 q)]
          · refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun r hr => ?_))
            rw [Finset.mem_filter] at hr
            rw [hr.2]
          · intro r hr; rw [Finset.mem_filter] at hr
            exact Finset.mem_Icc.mpr ⟨by omega, hidx_le_q r hr.1⟩
    _ ≤ 3 * (P : ℝ) + ∑ j ∈ Finset.Icc 2 q, 2 * (4 * (q : ℝ) / (j : ℝ)) := by
        refine add_le_add le_rfl (Finset.sum_le_sum (fun j hj => ?_))
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcf : (((Finset.Icc 1 q).filter (fun r => ¬ idx r ≤ 1)).filter (fun r => idx r = j)).card ≤ 2 :=
          (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hfiber_card j)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcf) (by positivity)
    _ = 3 * (P : ℝ) + 8 * (q : ℝ) * ∑ j ∈ Finset.Icc 2 q, (1 / (j : ℝ)) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ 3 * (P : ℝ) + 8 * (q : ℝ) * ∑ j ∈ Finset.Icc (1 : ℕ) q, (1 / (j : ℝ)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by norm_num : (1 : ℕ) ≤ 2))
          (fun _ _ _ => by positivity)
    _ ≤ 3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ)) := by
        gcongr; exact harmonic_le_log2 q

/-- Sum of `recDist P (m * t)` over `m ∈ [1, M]` bounded via block decomposition of length `q`. -/
lemma sum_recDist_bound {P M q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {t : ℝ} (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ m ∈ Finset.Icc 1 M, recDist P ((m : ℝ) * t) ≤
      12 * (1 + (Nat.log 2 q : ℝ)) * ((M : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M : ℝ) + (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := (M + q - 1) / q
  have hMK : M ≤ K * q := by
    have h1 : M + q - 1 < K * q + q := by
      have hdiv : K * q + (M + q - 1) % q = M + q - 1 := Nat.div_add_mod' _ _
      have hmod : (M + q - 1) % q < q := Nat.mod_lt _ hq
      omega
    omega
  have hK_le : (K : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
    have hnat : K * q ≤ M + q - 1 := Nat.div_mul_le_self (M + q - 1) q
    rw [← mul_le_mul_iff_left₀ hq_pos]
    have hreal : (K : ℝ) * (q : ℝ) ≤ (M : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : K * q ≤ M + q)
    calc (K : ℝ) * (q : ℝ) ≤ (M : ℝ) + (q : ℝ) := hreal
      _ = ((M : ℝ) / (q : ℝ) + 1) * (q : ℝ) := by field_simp [hq_pos.ne']
  have hsum_blocks : ∑ m ∈ Finset.Icc 1 M, recDist P ((m : ℝ) * t) ≤
      (K : ℝ) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m : ℕ => (m - 1) / q) (t := Finset.range K)
      (fun m hm => by
        rw [Finset.mem_Icc] at hm
        rw [Finset.mem_range]
        have hm_lt : m - 1 < q * K := by
          have : q * K = K * q := mul_comm q K
          omega
        exact Nat.div_lt_of_lt_mul hm_lt)]
    calc ∑ s ∈ Finset.range K,
          ∑ m ∈ (Finset.Icc 1 M).filter (fun m => (m - 1) / q = s), recDist P ((m : ℝ) * t)
        ≤ ∑ s ∈ Finset.range K, ∑ m ∈ Finset.Icc (s * q + 1) (s * q + q), recDist P ((m : ℝ) * t) := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => recDist_nonneg _ _)
          rw [Finset.mem_filter, Finset.mem_Icc] at hm
          rw [Finset.mem_Icc]
          have hdiv : s * q + (m - 1) % q = m - 1 := by
            have h := Nat.div_add_mod (m - 1) q
            rw [hm.2, mul_comm] at h
            exact h
          have hmod := Nat.mod_lt (m - 1) hq
          omega
      _ = ∑ s ∈ Finset.range K, ∑ r ∈ Finset.Icc 1 q,
            recDist P ((((s * q : ℕ) : ℤ) + (r : ℤ) : ℤ) * t) := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          refine Finset.sum_bij (fun m _ => m - s * q) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
          · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_Icc] at hm1 hm2; omega
          · intro r hr; rw [Finset.mem_Icc] at hr
            refine ⟨s * q + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            rw [Finset.mem_Icc] at hm
            have hm_eq : s * q + (m - s * q) = m := by omega
            congr 1
            have hsum_r : ((s * q : ℕ) : ℝ) + ((m - s * q : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
            calc (m : ℝ) * t = (((s * q : ℕ) : ℝ) + ((m - s * q : ℕ) : ℝ)) * t := by rw [hsum_r]
              _ = (((((s * q : ℕ) : ℤ) + ((m - s * q : ℕ) : ℤ) : ℤ) : ℝ)) * t := by push_cast; ring
      _ ≤ ∑ _s ∈ Finset.range K, (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) :=
          Finset.sum_le_sum (fun s _ => sum_recDist_block hq hcop ht ((s * q : ℕ) : ℤ))
      _ = (K : ℝ) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hL_ge1 : (1 : ℝ) ≤ 1 + (Nat.log 2 q : ℝ) := by linarith [show (0 : ℝ) ≤ (Nat.log 2 q : ℝ) by positivity]
  calc ∑ m ∈ Finset.Icc 1 M, recDist P ((m : ℝ) * t)
      ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) :=
        hsum_blocks.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (P : ℝ) * (1 + (Nat.log 2 q : ℝ)) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        calc 3 * (P : ℝ) = 3 * (P : ℝ) * 1 := (mul_one _).symm
          _ ≤ 3 * (P : ℝ) * (1 + (Nat.log 2 q : ℝ)) := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
    _ = (1 + (Nat.log 2 q : ℝ)) * (3 * ((M : ℝ) * (P : ℝ) / (q : ℝ)) + 3 * (P : ℝ) + 8 * (M : ℝ) + 8 * (q : ℝ)) := by
        field_simp [hq_pos.ne']; ring
    _ ≤ 12 * (1 + (Nat.log 2 q : ℝ)) * ((M : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M : ℝ) + (q : ℝ)) := by
        have h_nn1 : 0 ≤ (M : ℝ) * (P : ℝ) / (q : ℝ) := by positivity
        have h_nn2 : 0 ≤ (P : ℝ) := by positivity
        have h_nn3 : 0 ≤ (M : ℝ) := by positivity
        have h_nn4 : 0 ≤ (q : ℝ) := by positivity
        nlinarith

/-! ### Part 3b: Weyl Differencing, Complete Weyl Sums, and Minor Arcs -/

lemma recDist_mono_P {P1 P2 : ℕ} (hP : P1 ≤ P2) (α : ℝ) : recDist P1 α ≤ recDist P2 α := by
  unfold recDist
  split_ifs
  · exact_mod_cast hP
  · exact le_min ((min_le_left _ _).trans (by exact_mod_cast hP)) (min_le_right _ _)

/-- Single Weyl differencing step on `Icc 1 B` (`B ≤ P`). -/
lemma weyl_diff_step (g : ℝ → ℝ) (B : ℤ) (P : ℕ) (hBP : B ≤ (P : ℤ)) :
    ‖∑ n ∈ Finset.Icc (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2 ≤
      (P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 P,
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
  by_cases hB1 : B < 1
  · have hemp : Finset.Icc (1 : ℤ) B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero, sq, zero_mul]
    have hnn : 0 ≤ ∑ h ∈ Finset.Icc 1 P,
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ :=
      Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    linarith
  · push Not at hB1
    have hBP_nat : (B : ℤ) - 1 + 1 ≤ (P : ℤ) := by omega
    have h1P : (1 : ℤ) ≤ B - 1 + 1 := by omega
    have hvd := weyl_vdC_ineq (fun n : ℤ => g (n : ℝ)) 1 B hB1 1 le_rfl h1P
    -- Actually prove directly without `H = 1` restriction, via `normSq` / `conj` expansion!
    -- Wait: `‖∑_{n=1}^B e(g n)‖^2 = Re(∑_{n=1}^B ∑_{m=1}^B e(g n - g m))`:
    have hexp : ‖∑ n ∈ Finset.Icc (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2 =
        ∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc (1 : ℤ) B,
          (e (g (n : ℝ) - g (m : ℝ))).re := by
      set S : ℂ := ∑ n ∈ Finset.Icc (1 : ℤ) B, e (g (n : ℝ))
      have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj]
      have hre : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
        have := congrArg Complex.re hsq
        rw [Complex.ofReal_re] at this
        exact this
      rw [hre]
      have hconj : starRingEnd ℂ S = ∑ m ∈ Finset.Icc (1 : ℤ) B, e (-g (m : ℝ)) := by
        dsimp [S]
        rw [map_sum]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        exact (e_neg (g (m : ℝ))).symm
      rw [hconj, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
      rw [← e_add, sub_eq_add_neg]
    -- Group pairs `(m, n) ∈ [1, B]^2` by `d = n - m ∈ [-(B-1), B-1]`:
    -- Separate `d = 0` (`B` terms of `1`), `d ≥ 1` (`m ∈ [1, B-d]`), `d ≤ -1` (`n ∈ [1, B+d]`, same Re by cos(-θ)=cos θ)
    have hsplit_pairs : ∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc (1 : ℤ) B,
          (e (g (n : ℝ) - g (m : ℝ))).re =
        (B : ℝ) +
          ∑ h ∈ Finset.Icc 1 P,
            ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re +
          ∑ h ∈ Finset.Icc 1 P,
            ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re := by
      -- Split inner sum `[1, B]` at `n = m`, `m < n`, `n < m`
      have hdiag : ∀ m ∈ Finset.Icc (1 : ℤ) B,
          ∑ n ∈ Finset.Icc (1 : ℤ) B, (e (g (n : ℝ) - g (m : ℝ))).re =
            1 + ∑ n ∈ Finset.Icc (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re +
              ∑ n ∈ Finset.Icc 1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hpart : Finset.Icc (1 : ℤ) B =
            insert m (Finset.Icc (m + 1) B ∪ Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
        have hdisj1 : Disjoint (Finset.Icc (m + 1) B) (Finset.Icc (1 : ℤ) (m - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
        have hnot : m ∉ Finset.Icc (m + 1) B ∪ Finset.Icc (1 : ℤ) (m - 1) := by
          simp only [Finset.mem_union, Finset.mem_Icc]; omega
        rw [hpart, Finset.sum_insert hnot, Finset.sum_union hdisj1, sub_self]
        have he0 : (e 0).re = 1 := by simp [e]
        rw [he0, add_assoc]
      calc ∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc (1 : ℤ) B, (e (g (n : ℝ) - g (m : ℝ))).re
          = ∑ m ∈ Finset.Icc (1 : ℤ) B,
              (1 + ∑ n ∈ Finset.Icc (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re +
                ∑ n ∈ Finset.Icc 1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re) :=
            Finset.sum_congr rfl hdiag
        _ = (B : ℝ) +
              (∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re) +
              (∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc 1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re) := by
            simp_rw [Finset.sum_add_distrib]
            have hb : ∑ _m ∈ Finset.Icc (1 : ℤ) B, (1 : ℝ) = (B : ℝ) := by
              rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
              have hB_toNat : ((B + 1 - 1).toNat : ℤ) = B := by omega
              exact_mod_cast hB_toNat
            rw [hb]
        _ = (B : ℝ) +
              (∑ h ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re) +
              (∑ h ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re) := by
            congr 1
            · congr 1
              -- Both equal `∑ (m, n) ∈ (Icc 1 B ×ˢ Icc 1 B).filter (m < n), ...`
              have hL : ∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re =
                  ∑ p ∈ (Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (1 : ℤ) B).filter (fun p => p.1 < p.2),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                symm
                rw [Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl (fun m hm => ?_)
                rw [Finset.mem_Icc] at hm
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega) (fun _ _ => rfl)
              have hR : ∑ h ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re =
                  ∑ p ∈ (Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (1 : ℤ) B).filter (fun p => p.1 < p.2),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                rw [Finset.sum_sigma']
                refine Finset.sum_bij (fun x _ => (x.2, x.2 + (x.1 : ℤ))) ?_ ?_ ?_ ?_
                · rintro ⟨h, n⟩ hx
                  rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
                  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
                  exact ⟨⟨⟨hx.2.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
                · rintro ⟨h1, n1⟩ _ ⟨h2, n2⟩ _ heq
                  have heq1 := congrArg Prod.fst heq
                  have heq2 := congrArg Prod.snd heq
                  dsimp at heq1 heq2
                  subst heq1
                  have : h1 = h2 := by omega
                  subst this; rfl
                · rintro ⟨m, n⟩ hmn
                  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hmn
                  obtain ⟨⟨⟨hm1, hmB⟩, ⟨hn1, hnB⟩⟩, hlt⟩ := hmn
                  have hnm_pos : 0 < n - m := by omega
                  have htoNat_eq : (Int.toNat (n - m) : ℤ) = n - m := Int.toNat_of_nonneg hnm_pos.le
                  have hk1 : 1 ≤ Int.toNat (n - m) := by
                    have : (1 : ℤ) ≤ (Int.toNat (n - m) : ℤ) := by omega
                    exact_mod_cast this
                  have hkP : Int.toNat (n - m) ≤ P := by
                    have : (Int.toNat (n - m) : ℤ) ≤ (P : ℤ) := by omega
                    exact_mod_cast this
                  have hm_le : m ≤ B - (Int.toNat (n - m) : ℤ) := by omega
                  refine ⟨⟨Int.toNat (n - m), m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkP⟩,
                    Finset.mem_Icc.mpr ⟨hm1, hm_le⟩⟩, ?_⟩
                  ext <;> dsimp <;> omega
                · rintro ⟨h, n⟩ _; dsimp; push_cast; rfl
              exact hL.trans hR.symm
            · have hL : ∑ m ∈ Finset.Icc (1 : ℤ) B, ∑ n ∈ Finset.Icc 1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re =
                  ∑ p ∈ (Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (1 : ℤ) B).filter (fun p => p.2 < p.1),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                symm
                rw [Finset.sum_filter, Finset.sum_product]
                refine Finset.sum_congr rfl (fun m hm => ?_)
                rw [Finset.mem_Icc] at hm
                rw [← Finset.sum_filter]
                refine Finset.sum_congr (by ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega) (fun _ _ => rfl)
              have hR : ∑ h ∈ Finset.Icc 1 P, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re =
                  ∑ p ∈ (Finset.Icc (1 : ℤ) B ×ˢ Finset.Icc (1 : ℤ) B).filter (fun p => p.2 < p.1),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                rw [Finset.sum_sigma']
                refine Finset.sum_bij (fun x _ => (x.2 + (x.1 : ℤ), x.2)) ?_ ?_ ?_ ?_
                · rintro ⟨h, n⟩ hx
                  rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hx
                  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
                  exact ⟨⟨⟨by omega, by omega⟩, ⟨hx.2.1, by omega⟩⟩, by omega⟩
                · rintro ⟨h1, n1⟩ _ ⟨h2, n2⟩ _ heq
                  have heq1 := congrArg Prod.fst heq
                  have heq2 := congrArg Prod.snd heq
                  dsimp at heq1 heq2
                  subst heq2
                  have : h1 = h2 := by omega
                  subst this; rfl
                · rintro ⟨m, n⟩ hmn
                  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hmn
                  obtain ⟨⟨⟨hm1, hmB⟩, ⟨hn1, hnB⟩⟩, hlt⟩ := hmn
                  have hmn_pos : 0 < m - n := by omega
                  have htoNat_eq : (Int.toNat (m - n) : ℤ) = m - n := Int.toNat_of_nonneg hmn_pos.le
                  have hk1 : 1 ≤ Int.toNat (m - n) := by
                    have : (1 : ℤ) ≤ (Int.toNat (m - n) : ℤ) := by omega
                    exact_mod_cast this
                  have hkP : Int.toNat (m - n) ≤ P := by
                    have : (Int.toNat (m - n) : ℤ) ≤ (P : ℤ) := by omega
                    exact_mod_cast this
                  have hn_le : n ≤ B - (Int.toNat (m - n) : ℤ) := by omega
                  refine ⟨⟨Int.toNat (m - n), n⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkP⟩,
                    Finset.mem_Icc.mpr ⟨hn1, hn_le⟩⟩, ?_⟩
                  ext <;> dsimp <;> omega
                · rintro ⟨h, n⟩ _; dsimp; push_cast; rfl
              exact hL.trans hR.symm
    have hre1 : ∀ h : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re ≤
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
      intro h
      rw [← Complex.re_sum]
      exact Complex.re_le_norm _
    have hre2 : ∀ h : ℕ, ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re ≤
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
      intro h
      have h_eq : ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re =
          ∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        have := congrArg Complex.re (e_neg (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ)))
        simp only [Complex.star_def, Complex.conj_re, neg_sub] at this
        exact this
      rw [h_eq]
      exact hre1 h
    have hB_le_P : (B : ℝ) ≤ (P : ℝ) := by exact_mod_cast hBP
    calc ‖∑ n ∈ Finset.Icc (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2
        = (B : ℝ) + _ + _ := hexp.trans hsplit_pairs
      _ ≤ (P : ℝ) + ∑ h ∈ Finset.Icc 1 P, ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ +
            ∑ h ∈ Finset.Icc 1 P, ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
          exact add_le_add (add_le_add hB_le_P (Finset.sum_le_sum (fun h _ => hre1 h))) (Finset.sum_le_sum (fun h _ => hre2 h))
      _ = (P : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 P,
            ‖∑ n ∈ Finset.Icc (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by ring

/-- Iterative forward difference on `ℝ → ℝ` indexed by `Fin r → ℕ`. -/
def diffAt (f : ℝ → ℝ) : ∀ r : ℕ, (Fin r → ℕ) → ℝ → ℝ
  | 0, _, x => f x
  | r + 1, h, x => diffAt f r (fun i => h i.castSucc) (x + (h (Fin.last r) : ℝ)) -
                     diffAt f r (fun i => h i.castSucc) x

def hiSum : ∀ r : ℕ, (Fin r → ℕ) → ℤ
  | 0, _ => 0
  | r + 1, h => hiSum r (fun i => h i.castSucc) + (h (Fin.last r) : ℤ)

lemma hiSum_nonneg : ∀ (r : ℕ) (h : Fin r → ℕ), 0 ≤ hiSum r h
  | 0, _ => le_rfl
  | r + 1, h => by
    unfold hiSum
    have := hiSum_nonneg r (fun i => h i.castSucc)
    omega

/-- `J P f r` sums the `r`-th differenced exponential sum norm over `h ∈ [1, P]^r`. -/
noncomputable def weylJ (P : ℕ) (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  ∑ h ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 P),
    ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖

lemma weylJ_nonneg (P : ℕ) (f : ℝ → ℝ) (r : ℕ) : 0 ≤ weylJ P f r :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

lemma weylJ_step (P : ℕ) (hP : 1 ≤ P) (f : ℝ → ℝ) (r : ℕ) :
    (weylJ P f r) ^ 2 ≤ (P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1) := by
  set S := Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 P)
  have hS_card : (S.card : ℝ) = (P : ℝ) ^ r := by
    have hnat : S.card = P ^ r := by
      simp [S, Fintype.card_piFinset, Nat.card_Icc]
    exact_mod_cast hnat
  have hCS : (weylJ P f r) ^ 2 ≤ (P : ℝ) ^ r * ∑ h ∈ S,
      ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun h => ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖)
    rwa [hS_card] at h1
  have h_each : ∀ h ∈ S,
      ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖ ^ 2 ≤
        (P : ℝ) + 2 * ∑ h' ∈ Finset.Icc 1 P,
          ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
            e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖ := by
    intro h hh
    have hhi_nn : 0 ≤ hiSum r h := hiSum_nonneg r h
    have hB_le : (P : ℤ) - hiSum r h ≤ (P : ℤ) := by omega
    have hstep := weyl_diff_step (diffAt f r h) ((P : ℤ) - hiSum r h) P hB_le
    refine hstep.trans_eq ?_
    congr 2
    refine Finset.sum_congr rfl (fun h' _ => ?_)
    have : (P : ℤ) - hiSum r h - (h' : ℤ) = (P : ℤ) - (hiSum r h + (h' : ℤ)) := by ring
    rw [this]
  have hJ1_eq : weylJ P f (r + 1) =
      ∑ h ∈ S, ∑ h' ∈ Finset.Icc 1 P,
        ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
          e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖ := by
    unfold weylJ
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun (p : (Fin (r + 1) → ℕ)) _ => ((fun i => p i.castSucc), p (Fin.last r)))
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [Fintype.mem_piFinset] at hp
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hp _), hp _⟩
    · intro p1 _ p2 _ heq
      ext i
      refine Fin.lastCases ?_ ?_ i
      · exact congrArg Prod.snd heq
      · intro j; exact congrFun (congrArg Prod.fst heq) j
    · rintro ⟨h, h'⟩ hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      let p : Fin (r + 1) → ℕ := Fin.snoc h h'
      refine ⟨p, Fintype.mem_piFinset.mpr (fun i => ?_), ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa [p] using hp.2
        · intro j; simpa [p] using hp.1 j
      · refine Prod.ext (funext fun i => ?_) ?_ <;> simp [p, Fin.snoc_castSucc, Fin.snoc_last]
    · intro p _; rfl
  calc (weylJ P f r) ^ 2
      ≤ (P : ℝ) ^ r * ∑ h ∈ S,
          ((P : ℝ) + 2 * ∑ h' ∈ Finset.Icc 1 P,
            ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
              e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h_each) (by positivity))
    _ = (P : ℝ) ^ r * ((S.card : ℝ) * (P : ℝ) + 2 * weylJ P f (r + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hJ1_eq]
    _ = (P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1) := by
        rw [hS_card]; ring

lemma weyl_diff_iter :
    ∀ r : ℕ, ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (f : ℝ → ℝ),
        ‖∑ n ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ r) ≤
          C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r
  | 0 => by
    refine ⟨0, 1, le_rfl, zero_lt_one, fun P _ f => ?_⟩
    simp only [pow_zero, pow_one, Nat.sub_self, zero_mul, zero_add, one_mul]
    unfold weylJ
    simp [hiSum, diffAt]
  | r + 1 => by
    obtain ⟨C, D, hC, hD, hr⟩ := weyl_diff_iter r
    have hr_le : r + 1 ≤ 2 ^ r := by
      clear hr
      induction r with
      | zero => norm_num
      | succ r ih =>
        have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
        rw [pow_succ]; omega
    have h2r_1 : (2 ^ r - 1) * 2 ≤ 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
      rw [pow_succ]; omega
    refine ⟨2 * C ^ 2 + 2 * D ^ 2, 4 * D ^ 2, by positivity, by positivity, fun P hP f => ?_⟩
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hrPf := hr P hP f
    have hsq : ‖∑ n ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ (r + 1)) ≤
        (C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r) ^ 2 := by
      have h_eq : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      rw [h_eq, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hrPf 2
    have h2ab : (C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r) ^ 2 ≤
        2 * C ^ 2 * ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 +
          2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (weylJ P f r) ^ 2 := by
      nlinarith [sq_nonneg (C * (P : ℝ) ^ (2 ^ r - 1) - D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r)]
    have h_step := weylJ_step P hP f r
    have hP_pow1 : ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 ≤ (P : ℝ) ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hP1 h2r_1
    have hP_pow2a : ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ (2 * r + 1) =
        (P : ℝ) ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1; rw [pow_succ]; omega
    have hP_pow2b : ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ r =
        (P : ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1; rw [pow_succ]; omega
    calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ (r + 1))
        ≤ 2 * C ^ 2 * ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 +
            2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (weylJ P f r) ^ 2 := hsq.trans h2ab
      _ ≤ 2 * C ^ 2 * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 *
              ((P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1)) := by
          gcongr
      _ = 2 * C ^ 2 * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            2 * D ^ 2 * (((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ (2 * r + 1)) +
            4 * D ^ 2 * (((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ r) * weylJ P f (r + 1) := by ring
      _ = (2 * C ^ 2 + 2 * D ^ 2) * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            (4 * D ^ 2) * (P : ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * weylJ P f (r + 1) := by
          rw [hP_pow2a, hP_pow2b]; ring

def polyEval (c : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (d + 1), c j * x ^ j

lemma polyEval_diff_step (c : ℕ → ℝ) (d : ℕ) (h : ℝ) :
    ∃ c' : ℕ → ℝ,
      (∀ x : ℝ, polyEval c (d + 1) (x + h) - polyEval c (d + 1) x = polyEval c' d x) ∧
      c' d = c (d + 1) * ((d + 1 : ℕ) : ℝ) * h := by
  let c' : ℕ → ℝ := fun i =>
    ∑ j ∈ Finset.Icc (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)
  refine ⟨c', ?_, ?_⟩
  · intro x
    have hdiff_each : ∀ j ∈ Finset.range (d + 2),
        c j * (x + h) ^ j - c j * x ^ j =
          ∑ i ∈ Finset.range j, (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i := by
      intro j _
      rw [← mul_sub, add_pow]
      have hsplit : ∑ i ∈ Finset.range (j + 1), x ^ i * h ^ (j - i) * (j.choose i : ℝ) =
          x ^ j + ∑ i ∈ Finset.range j, x ^ i * h ^ (j - i) * (j.choose i : ℝ) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one, add_comm]
      rw [hsplit, add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    calc polyEval c (d + 1) (x + h) - polyEval c (d + 1) x
        = ∑ j ∈ Finset.range (d + 2), (c j * (x + h) ^ j - c j * x ^ j) := by
          unfold polyEval; rw [← Finset.sum_sub_distrib]
      _ = ∑ j ∈ Finset.range (d + 2),
            ∑ i ∈ Finset.range j, (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i :=
          Finset.sum_congr rfl hdiff_each
      _ = ∑ i ∈ Finset.range (d + 1),
            (∑ j ∈ Finset.Icc (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i := by
          -- Swap `(j, i)` where `j < d + 2, i < j` to `i < d + 1, i + 1 ≤ j ≤ d + 1`
          have hL : ∑ j ∈ Finset.range (d + 2), ∑ i ∈ Finset.range j,
                (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i =
              ∑ p ∈ (Finset.range (d + 2) ×ˢ Finset.range (d + 1)).filter (fun p => p.2 < p.1),
                (c p.1 * ((p.1.choose p.2 : ℕ) : ℝ) * h ^ (p.1 - p.2)) * x ^ p.2 := by
            symm
            rw [Finset.sum_filter, Finset.sum_product]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [Finset.mem_range] at hj
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega) (fun _ _ => rfl)
          have hR : ∑ i ∈ Finset.range (d + 1),
                (∑ j ∈ Finset.Icc (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i =
              ∑ p ∈ (Finset.range (d + 2) ×ˢ Finset.range (d + 1)).filter (fun p => p.2 < p.1),
                (c p.1 * ((p.1.choose p.2 : ℕ) : ℝ) * h ^ (p.1 - p.2)) * x ^ p.2 := by
            simp_rw [Finset.sum_mul]
            symm
            rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
            refine Finset.sum_congr rfl (fun i hi => ?_)
            rw [Finset.mem_range] at hi
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega) (fun _ _ => rfl)
          exact hL.trans hR.symm
      _ = polyEval c' d x := rfl
  · dsimp [c']
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]

lemma diffAt_pow_deg (k : ℕ) : ∀ r : ℕ, r ≤ k → ∀ h : Fin r → ℕ,
    ∃ c : ℕ → ℝ,
      (∀ x : ℝ, diffAt (fun y : ℝ => y ^ k) r h x = polyEval c (k - r) x) ∧
      c (k - r) = ((Nat.descFactorial k r : ℕ) : ℝ) * ∏ i : Fin r, (h i : ℝ)
  | 0, _, h => by
    refine ⟨fun j => if j = k then 1 else 0, fun x => ?_, by simp⟩
    unfold diffAt polyEval
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exfalso; exact hk (Finset.mem_range.mpr (Nat.lt_succ_self k))
  | r + 1, hrk, h => by
    obtain ⟨c0, hc0_eq, hc0_lead⟩ := diffAt_pow_deg k r (by omega) (fun i => h i.castSucc)
    have hsub_eq : k - r = (k - (r + 1)) + 1 := by omega
    rw [hsub_eq] at hc0_eq hc0_lead
    obtain ⟨c1, hc1_eq, hc1_lead⟩ := polyEval_diff_step c0 (k - (r + 1)) (h (Fin.last r) : ℝ)
    refine ⟨c1, fun x => ?_, ?_⟩
    · unfold diffAt
      rw [hc0_eq (x + (h (Fin.last r) : ℝ)), hc0_eq x]
      exact hc1_eq x
    · rw [hc1_lead, hc0_lead]
      rw [Nat.descFactorial_succ, hsub_eq, Fin.prod_univ_castSucc]
      push_cast; ring

lemma diffAt_const_mul {t : ℝ} (f : ℝ → ℝ) :
    ∀ r : ℕ, ∀ h : Fin r → ℕ, ∀ x : ℝ, diffAt (fun y => t * f y) r h x = t * diffAt f r h x
  | 0, _, _ => rfl
  | r + 1, h, x => by
    unfold diffAt
    rw [diffAt_const_mul f r _ _, diffAt_const_mul f r _ _, mul_sub]

/-- Weyl's inequality for `expSum (k : ℝ) P t`: for any `k ≥ 2`, `M ≥ 1`, `P ≥ 1`, and
`1 ≤ q`, `Int.gcd a q = 1` with `|t - a/q| ≤ 1/q^2`,
`‖expSum k P t‖^(2^(k-1)) ≤ C * P^(2^(k-1) + k/M) * (1/q + 1/P + q/P^k)`. -/
lemma weyl_ineq {k : ℕ} (hk : 2 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (t : ℝ) (a : ℤ) (q : ℕ),
        1 ≤ q → Int.gcd a q = 1 → |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
          ‖expSum (k : ℝ) P t‖ ^ (2 ^ (k - 1)) ≤
            C * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨C0, D0, hC0_nn, hD0_pos, hiter⟩ := weyl_diff_iter (k - 1)
  set K_div : ℝ := ((M : ℝ) ^ (2 ^ M)) ^ (k - 1)
  set K_fac : ℝ := ((Nat.factorial k : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ))
  set C_J : ℝ := K_div * K_fac * (12 * (M : ℝ) * ((Nat.factorial k : ℝ) + 3))
  set C_tot : ℝ := max 1 (C0 + D0 * C_J)
  refine ⟨C_tot, by positivity, fun P hP t a q hq hcop ht => ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hq_big : P ^ k < q
  · have htriv_sum : ‖expSum (k : ℝ) P t‖ ≤ (P : ℝ) := by
      unfold expSum
      calc ‖∑ x ∈ Finset.Icc 1 P, e (t * (x : ℝ) ^ (k : ℝ))‖
          ≤ ∑ _x ∈ Finset.Icc 1 P, ‖e (t * (_x : ℝ) ^ (k : ℝ))‖ := norm_sum_le _ _
        _ = (P : ℝ) := by simp [norm_e]
    have hq_div_ge1 : (1 : ℝ) ≤ (q : ℝ) / (P : ℝ) ^ k := by
      rw [one_le_div (pow_pos hP_pos k)]
      exact_mod_cast hq_big.le
    have hP_rpow : (P : ℝ) ^ (2 ^ (k - 1)) ≤
        (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← Real.rpow_natCast (P : ℝ) (2 ^ (k - 1))]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; linarith [show 0 ≤ ((k : ℝ) ^ 2) / (M : ℝ) by positivity])
    have h1_le_brack : (1 : ℝ) ≤ 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k := by
      linarith [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ 1 / (P : ℝ) by positivity]
    calc ‖expSum (k : ℝ) P t‖ ^ (2 ^ (k - 1))
        ≤ (P : ℝ) ^ (2 ^ (k - 1)) := pow_le_pow_left₀ (norm_nonneg _) htriv_sum _
      _ ≤ 1 * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * 1 := by simpa using hP_rpow
      _ ≤ C_tot * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          gcongr; exact le_max_left _ _
  push Not at hq_big
  have hsum_cast : expSum (k : ℝ) P t =
      ∑ n ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (t * ((n : ℝ) ^ k)) := by
    unfold expSum
    refine Finset.sum_bij (fun (x : ℕ) _ => (x : ℤ)) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
    · intro x1 _ x2 _ heq; omega
    · intro n hn; rw [Finset.mem_Icc] at hn
      exact ⟨Int.toNat n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx; rw [Finset.mem_Icc] at hx
      rw [Real.rpow_natCast]; congr 1
  rw [hsum_cast]
  have h_it := hiter P hP (fun x : ℝ => t * x ^ k)
  set M_max : ℕ := Nat.factorial k * P ^ (k - 1)
  have hMmax_pos : 1 ≤ M_max :=
    Nat.mul_pos (Nat.factorial_pos k) (Nat.one_le_pow (k - 1) P hP)
  let mOf : (Fin (k - 1) → ℕ) → ℕ := fun h => Nat.factorial k * ∏ i : Fin (k - 1), h i
  let S_h := Fintype.piFinset (fun _ : Fin (k - 1) => Finset.Icc 1 P)
  have hm_maps : ∀ h ∈ S_h, mOf h ∈ Finset.Icc 1 M_max := by
    intro h hh
    rw [Fintype.mem_piFinset] at hh
    rw [Finset.mem_Icc]
    have hprod_ge1 : 1 ≤ ∏ i : Fin (k - 1), h i :=
      Finset.one_le_prod' (fun i _ => (Finset.mem_Icc.mp (hh i)).1)
    have hprod_le : ∏ i : Fin (k - 1), h i ≤ P ^ (k - 1) := by
      calc ∏ i : Fin (k - 1), h i
          ≤ ∏ _i : Fin (k - 1), P :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => (Finset.mem_Icc.mp (hh i)).2)
        _ = P ^ (k - 1) := by simp
    exact ⟨Nat.mul_pos (Nat.factorial_pos k) hprod_ge1, Nat.mul_le_mul_left _ hprod_le⟩
  have h_term_bd : ∀ h ∈ S_h,
      ‖∑ n ∈ Finset.Icc (1 : ℤ) ((P : ℤ) - hiSum (k - 1) h),
        e (diffAt (fun x => t * x ^ k) (k - 1) h (n : ℝ))‖ ≤
        recDist P ((mOf h : ℝ) * t) := by
    intro h _
    obtain ⟨c, hc_eq, hc_lead⟩ := diffAt_pow_deg k (k - 1) (Nat.sub_le k 1) h
    have hk_sub : k - (k - 1) = 1 := by omega
    rw [hk_sub] at hc_eq hc_lead
    have hdesc_eq : Nat.descFactorial k (k - 1) = Nat.factorial k := by
      have h1 : k.descFactorial k = (k - (k - 1)) * k.descFactorial (k - 1) := by
        rw [show k.descFactorial k = k.descFactorial ((k - 1) + 1) by congr 1; omega]
        exact Nat.descFactorial_succ k (k - 1)
      rw [Nat.descFactorial_self, hk_sub, one_mul] at h1
      exact h1.symm
    have he_line : ∀ n : ℤ,
        e (diffAt (fun x => t * x ^ k) (k - 1) h (n : ℝ)) =
          e (t * c 0) * e (((mOf h : ℝ) * t) * (n : ℝ)) := by
      intro n
      rw [diffAt_const_mul, hc_eq]
      have hpoly1 : polyEval c 1 (n : ℝ) = c 0 + c 1 * (n : ℝ) := by
        unfold polyEval; rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
      rw [hpoly1, hc_lead, hdesc_eq]
      have hm_r : (mOf h : ℝ) = (Nat.factorial k : ℝ) * ∏ i : Fin (k - 1), (h i : ℝ) := by
        dsimp [mOf]; push_cast; rfl
      rw [mul_add, e_add]; congr 2; rw [hm_r]; ring
    simp_rw [he_line, ← Finset.mul_sum, norm_mul, norm_e, one_mul]
    by_cases hB : (1 : ℤ) ≤ (P : ℤ) - hiSum (k - 1) h
    · have hrec := norm_e_geom_sum_recDist ((mOf h : ℝ) * t) 1 ((P : ℤ) - hiSum (k - 1) h) hB
      have h_le_P : Int.toNat ((P : ℤ) - hiSum (k - 1) h - 1 + 1) ≤ P := by
        have hhi_nn : 0 ≤ hiSum (k - 1) h := hiSum_nonneg (k - 1) h
        omega
      exact hrec.trans (recDist_mono_P h_le_P _)
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
      exact recDist_nonneg _ _
  have hfib_card : ∀ m ∈ Finset.Icc 1 M_max,
      ((S_h.filter (fun h => mOf h = m)).card : ℝ) ≤
        K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hsub : S_h.filter (fun h => mOf h = m) ⊆
        Fintype.piFinset (fun _ : Fin (k - 1) => m.divisors) := by
      intro h hh
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hh
      rw [Fintype.mem_piFinset]
      intro i
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      have hdvd_prod : h i ∣ ∏ j : Fin (k - 1), h j := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rw [← hh.2]
      exact dvd_mul_of_dvd_right hdvd_prod _
    have hcard_le : (S_h.filter (fun h => mOf h = m)).card ≤ (m.divisors.card) ^ (k - 1) := by
      calc (S_h.filter (fun h => mOf h = m)).card
          ≤ (Fintype.piFinset (fun _ : Fin (k - 1) => m.divisors)).card := Finset.card_le_card hsub
        _ = (m.divisors.card) ^ (k - 1) := by simp [Fintype.card_piFinset]
    have hdiv_bd := card_divisors_le hM m hm.1
    calc ((S_h.filter (fun h => mOf h = m)).card : ℝ)
        ≤ (m.divisors.card : ℝ) ^ (k - 1) := by exact_mod_cast hcard_le
      _ ≤ ((M : ℝ) ^ (2 ^ M) * (m : ℝ) ^ (1 / (M : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv_bd _
      _ = K_div * ((m : ℝ) ^ (1 / (M : ℝ))) ^ (k - 1) := by rw [mul_pow]
      _ = K_div * (m : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
          rw [← Real.rpow_natCast ((m : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg m)]
          congr 2; ring
      _ ≤ K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
          gcongr; exact_mod_cast hm.2
  have hJ_bd : weylJ P (fun x => t * x ^ k) (k - 1) ≤
      K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
        ∑ m ∈ Finset.Icc 1 M_max, recDist P ((m : ℝ) * t) := by
    calc weylJ P (fun x => t * x ^ k) (k - 1)
        ≤ ∑ h ∈ S_h, recDist P ((mOf h : ℝ) * t) := Finset.sum_le_sum h_term_bd
      _ = ∑ m ∈ Finset.Icc 1 M_max,
            ∑ h ∈ S_h.filter (fun h => mOf h = m), recDist P ((mOf h : ℝ) * t) := by
          rw [Finset.sum_fiberwise_of_maps_to hm_maps]
      _ = ∑ m ∈ Finset.Icc 1 M_max, ((S_h.filter (fun h => mOf h = m)).card : ℝ) * recDist P ((m : ℝ) * t) := by
          refine Finset.sum_congr rfl (fun m _ => ?_)
          calc ∑ h ∈ S_h.filter (fun h => mOf h = m), recDist P ((mOf h : ℝ) * t)
              = ∑ _h ∈ S_h.filter (fun h => mOf h = m), recDist P ((m : ℝ) * t) :=
                Finset.sum_congr rfl (fun h hh => by rw [(Finset.mem_filter.mp hh).2])
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.Icc 1 M_max,
            (K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ))) * recDist P ((m : ℝ) * t) :=
          Finset.sum_le_sum (fun m hm => mul_le_mul_of_nonneg_right (hfib_card m hm) (recDist_nonneg _ _))
      _ = K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
            ∑ m ∈ Finset.Icc 1 M_max, recDist P ((m : ℝ) * t) := (Finset.mul_sum _ _ _).symm
  have hlog_q : 1 + (Nat.log 2 q : ℝ) ≤ (M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) := by
    have h_l1 : (1 + (Nat.log 2 q : ℝ)) ≤ (M : ℝ) * ((2 ^ (Nat.log 2 q) : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
      have h_wt := prime_power_divisor_weight hM (p := 2) (v := Nat.log 2 q) le_rfl
      split_ifs at h_wt
      · simpa [add_comm] using h_wt
      · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hrnn : 0 ≤ ((2 ^ Nat.log 2 q : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by positivity
        linarith [mul_le_mul_of_nonneg_right hM1 hrnn]
    have h2log_le_q : ((2 ^ Nat.log 2 q : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hq_le_Pk : (q : ℝ) ≤ (P : ℝ) ^ k := by exact_mod_cast hq_big
    calc 1 + (Nat.log 2 q : ℝ)
        ≤ (M : ℝ) * ((2 ^ Nat.log 2 q : ℕ) : ℝ) ^ (1 / (M : ℝ)) := h_l1
      _ ≤ (M : ℝ) * ((P : ℝ) ^ k) ^ (1 / (M : ℝ)) := by
          gcongr; exact h2log_le_q.trans hq_le_Pk
      _ = (M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) := by
          rw [← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_mul hP_pos.le]
          congr 2; ring
  have hMmax_rpow : (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      K_fac * (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) := by
    have hMeq : (M_max : ℝ) = (Nat.factorial k : ℝ) * (P : ℝ) ^ (k - 1) := by
      dsimp [M_max]; push_cast; rfl
    rw [hMeq, Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast (P : ℝ) (k - 1), ← Real.rpow_mul hP_pos.le]
    refine le_of_eq (by congr 2; ring)
  have hsum_rec := sum_recDist_bound (P := P) (M := M_max) hq hcop ht
  have h_rec_part : (M_max : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ) ≤
      ((Nat.factorial k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have hk_fac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hPk_eq : (P : ℝ) ^ k = (P : ℝ) ^ (k - 1) * (P : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h_Mmax_P : (M_max : ℝ) * (P : ℝ) = (Nat.factorial k : ℝ) * (P : ℝ) ^ k := by
      dsimp [M_max]; push_cast; rw [hPk_eq]; ring
    have h_Mmax_eq : (M_max : ℝ) = (Nat.factorial k : ℝ) * (P : ℝ) ^ k * (1 / (P : ℝ)) := by
      rw [← h_Mmax_P]; field_simp [hP_pos.ne']
    have h_P_le : (P : ℝ) ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by
      have : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ k := pow_le_pow_right₀ hP1 hk
      calc (P : ℝ) = (P : ℝ) ^ 2 * (1 / (P : ℝ)) := by field_simp [hP_pos.ne']
        _ ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by gcongr
    rw [h_Mmax_P]
    calc (Nat.factorial k : ℝ) * (P : ℝ) ^ k / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ)
        ≤ (Nat.factorial k : ℝ) * ((P : ℝ) ^ k * (1 / (q : ℝ))) + (P : ℝ) ^ k * (1 / (P : ℝ)) +
            (Nat.factorial k : ℝ) * (P : ℝ) ^ k * (1 / (P : ℝ)) + (P : ℝ) ^ k * ((q : ℝ) / (P : ℝ) ^ k) := by
          gcongr
          · exact le_of_eq (by ring)
          · exact le_of_eq h_Mmax_eq
          · rw [mul_div_cancel₀ _ (pow_pos hP_pos k).ne']
      _ ≤ ((Nat.factorial k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          have h1 : 0 ≤ (P : ℝ) ^ k * (1 / (q : ℝ)) := by positivity
          have h2 : 0 ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by positivity
          have h3 : 0 ≤ (P : ℝ) ^ k * ((q : ℝ) / (P : ℝ) ^ k) := by positivity
          nlinarith [hk_fac1]
  have hJ_comb : weylJ P (fun x => t * x ^ k) (k - 1) ≤
      C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have hexp_le : (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) + ((k : ℝ) / (M : ℝ)) ≤ ((k : ℝ) ^ 2) / (M : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hM_pos]
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
        linarith
      rw [hkm1]; nlinarith
    have hrpow_comb : (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) * (P : ℝ) ^ k ≤
        (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← Real.rpow_add hP_pos, ← Real.rpow_natCast (P : ℝ) k, ← Real.rpow_add hP_pos]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    calc weylJ P (fun x => t * x ^ k) (k - 1)
        ≤ K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
            (12 * (1 + (Nat.log 2 q : ℝ)) *
              ((M_max : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ))) :=
          hJ_bd.trans (mul_le_mul_of_nonneg_left hsum_rec (by positivity))
      _ ≤ K_div * (K_fac * (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ))) *
            (12 * ((M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ))) *
              (((Nat.factorial k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k))) := by
          gcongr
      _ = C_J * ((P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) * (P : ℝ) ^ k) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          dsimp [C_J]; ring
      _ ≤ C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          gcongr
  have h2k_ge_k : k ≤ 2 ^ (k - 1) := by
    have : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; norm_num
        · have := ih (by omega); rw [pow_succ]; omega
    have := this (k - 1) hk1
    omega
  have h_const_term : (P : ℝ) ^ (2 ^ (k - 1) - 1) ≤
      (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have h1_P : (P : ℝ) ^ (2 ^ (k - 1) - 1) = (P : ℝ) ^ (2 ^ (k - 1)) * (1 / (P : ℝ)) := by
      have h2k1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow (k - 1) 2 (by norm_num)
      rw [one_div, eq_mul_inv_iff_mul_eq₀ hP_pos.ne', ← pow_succ,
        show 2 ^ (k - 1) - 1 + 1 = 2 ^ (k - 1) by omega]
    have hP_exp : (P : ℝ) ^ (2 ^ (k - 1)) ≤ (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← Real.rpow_natCast (P : ℝ) (2 ^ (k - 1))]
      exact Real.rpow_le_rpow_of_exponent_le hP1 (by push_cast; linarith [show 0 ≤ ((k : ℝ) ^ 2) / (M : ℝ) by positivity])
    have hbr_ge : 1 / (P : ℝ) ≤ 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k := by
      linarith [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ (q : ℝ) / (P : ℝ) ^ k by positivity]
    rw [h1_P]
    exact mul_le_mul hP_exp hbr_ge (by positivity) (by positivity)
  have h_J_pref : (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) =
      (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
    have hnat_sub : 2 ^ (k - 1) - (k - 1) - 1 = 2 ^ (k - 1) - k := by omega
    rw [hnat_sub, ← Real.rpow_natCast (P : ℝ) (2 ^ (k - 1) - k), ← Real.rpow_add hP_pos]
    congr 1
    have : ((2 ^ (k - 1) - k : ℕ) : ℝ) = (2 ^ (k - 1) : ℝ) - (k : ℝ) := by
      have h1 : ((2 ^ (k - 1) - k : ℕ) : ℝ) + (k : ℝ) = (2 ^ (k - 1) : ℝ) := by
        exact_mod_cast (by omega : (2 ^ (k - 1) - k) + k = 2 ^ (k - 1))
      linarith
    rw [this]; ring
  calc ‖∑ n ∈ Finset.Icc (1 : ℤ) (P : ℤ), e (t * (n : ℝ) ^ k)‖ ^ (2 ^ (k - 1))
      ≤ C0 * (P : ℝ) ^ (2 ^ (k - 1) - 1) +
          D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) * weylJ P (fun x => t * x ^ k) (k - 1) := h_it
    _ ≤ C0 * ((P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) +
          D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
            (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) := by gcongr
    _ = (C0 + D0 * C_J) * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
        have hre : D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
            (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) =
            D0 * C_J * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          calc D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
                (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k))
              = D0 * C_J * ((P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
                  (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ))) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by ring
            _ = D0 * C_J * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by rw [h_J_pref]
        rw [hre]; ring
    _ ≤ C_tot * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
        gcongr; exact le_max_right _ _

/-- Complete Weyl sum bound: `‖∑_{r=1}^q e((a/q) r^k)‖ ≤ C * q^(1 - ν)` with `ν = 1 / (8 * 2^(k-1))`. -/
lemma complete_weyl_sum_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Int.gcd a q = 1 →
        ‖∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)‖ ≤
          C * (q : ℝ) ^ (1 - 1 / (8 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by
  set M : ℕ := 8 * k ^ 2
  have hM : 1 ≤ M := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨Cw, hCw_pos, hweyl⟩ := weyl_ineq hk hM
  set K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : (0 : ℝ) < (K2 : ℝ) := by positivity
  set C := max 1 ((3 * Cw) ^ (1 / (K2 : ℝ)))
  refine ⟨C, by positivity, fun q a hq hcop => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hw := hweyl q hq ((a : ℝ) / (q : ℝ)) a q hq hcop (by simp)
  have hsum_eq : expSum (k : ℝ) q ((a : ℝ) / (q : ℝ)) =
      ∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k) := by
    unfold expSum
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Real.rpow_natCast]
  rw [← hsum_eq]
  have hbr : 1 / (q : ℝ) + 1 / (q : ℝ) + (q : ℝ) / (q : ℝ) ^ k ≤ 3 / (q : ℝ) := by
    have hq_pow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq1 hk
    have hdiv : (q : ℝ) / (q : ℝ) ^ k ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hq_pos k) hq_pos]
      calc (q : ℝ) * (q : ℝ) = (q : ℝ) ^ 2 := (sq _).symm
        _ ≤ (q : ℝ) ^ k := hq_pow
        _ = 1 * (q : ℝ) ^ k := (one_mul _).symm
    have h3 : 1 / (q : ℝ) + 1 / (q : ℝ) + 1 / (q : ℝ) = 3 / (q : ℝ) := by ring
    linarith
  have hexp_le : (K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) - 1 ≤ (K2 : ℝ) - 1 / 8 := by
    have hM_eq : (M : ℝ) = 8 * (k : ℝ) ^ 2 := by dsimp [M]; push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : ((k : ℝ) ^ 2) / (M : ℝ) = 1 / 8 := by rw [hM_eq]; field_simp [hk_ne]
    linarith
  have hpow_bd : ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2 ≤
      (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
    have hK2_eq : ((2 : ℝ) ^ (k - 1)) = (K2 : ℝ) := by dsimp [K2]; push_cast; rfl
    rw [hK2_eq] at hw
    calc ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2
        ≤ Cw * (q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (3 / (q : ℝ)) :=
          hw.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (3 * Cw) * ((q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (q : ℝ) ^ (-1 : ℝ)) := by
          rw [Real.rpow_neg_one]; ring
      _ = (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) - 1) := by
          rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
      _ ≤ (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
          gcongr
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_bd (by positivity : 0 ≤ 1 / (K2 : ℝ))
  have hlhs : (‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2) ^ (1 / (K2 : ℝ)) =
      ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ := by
    rw [← Real.rpow_natCast (‖_‖) K2, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hK2_pos.ne', Real.rpow_one]
  have hrhs : ((3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8)) ^ (1 / (K2 : ℝ)) =
      (3 * Cw) ^ (1 / (K2 : ℝ)) * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq_pos.le]
    congr 2; field_simp [hK2_pos.ne']
  rw [hlhs, hrhs] at hrpow
  calc ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖
      ≤ (3 * Cw) ^ (1 / (K2 : ℝ)) * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := hrpow
    _ ≤ C * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by gcongr; exact le_max_right _ _

/-- Minor arc bound: if `|t - a/q| ≤ 1/(q^2)` with `Int.gcd a q = 1` and `P^(1/4) < q ≤ P^(k - 1/4)`,
then `‖expSum k P t‖ ≤ C * P^(1 - 1/(8 * 2^(k-1)))`. -/
lemma minor_arc_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 2 ≤ P → ∀ (t : ℝ) (a : ℤ) (q : ℕ),
        1 ≤ q → Int.gcd a q = 1 → |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
        (P : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 4) →
          ‖expSum (k : ℝ) P t‖ ≤ C * (P : ℝ) ^ (1 - 1 / (8 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by
  set M : ℕ := 8 * k ^ 2
  have hM : 1 ≤ M := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨Cw, hCw_pos, hweyl⟩ := weyl_ineq hk hM
  set K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : (0 : ℝ) < (K2 : ℝ) := by positivity
  set C := max 1 ((3 * Cw) ^ (1 / (K2 : ℝ)))
  refine ⟨C, by positivity, fun P hP t a q hq hcop ht hq_lo hq_hi => ?_⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hw := hweyl P (by omega) t a q hq hcop ht
  have hK2_eq : ((2 : ℝ) ^ (k - 1)) = (K2 : ℝ) := by dsimp [K2]; push_cast; rfl
  rw [hK2_eq] at hw
  have h_inv_q : 1 / (q : ℝ) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, Real.rpow_neg hP_pos.le]
    exact inv_anti₀ (by positivity) hq_lo
  have h_inv_P : 1 / (P : ℝ) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one (P : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have h_q_Pk : (q : ℝ) / (P : ℝ) ^ k ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_le_iff₀ (pow_pos hP_pos k)]
    calc (q : ℝ) ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 4) := hq_hi
      _ = (P : ℝ) ^ (-(1 / 4 : ℝ)) * (P : ℝ) ^ (k : ℝ) := by
          rw [← Real.rpow_add hP_pos]; congr 1; ring
      _ = (P : ℝ) ^ (-(1 / 4 : ℝ)) * (P : ℝ) ^ k := by rw [Real.rpow_natCast]
  have hbr : 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k ≤ 3 * (P : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
  have hexp_le : (K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) + (-(1 / 4 : ℝ)) = (K2 : ℝ) - 1 / 8 := by
    have hM_eq : (M : ℝ) = 8 * (k : ℝ) ^ 2 := by dsimp [M]; push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : ((k : ℝ) ^ 2) / (M : ℝ) = 1 / 8 := by rw [hM_eq]; field_simp [hk_ne]
    linarith
  have hpow_bd : ‖expSum (k : ℝ) P t‖ ^ K2 ≤ (3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
    calc ‖expSum (k : ℝ) P t‖ ^ K2
        ≤ Cw * (P : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (3 * (P : ℝ) ^ (-(1 / 4 : ℝ))) :=
          hw.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (3 * Cw) * ((P : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (P : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = (3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
          rw [← Real.rpow_add hP_pos, hexp_le]
  have hrpow := Real.rpow_le_rpow (by positivity) hpow_bd (by positivity : 0 ≤ 1 / (K2 : ℝ))
  have hlhs : (‖expSum (k : ℝ) P t‖ ^ K2) ^ (1 / (K2 : ℝ)) = ‖expSum (k : ℝ) P t‖ := by
    rw [← Real.rpow_natCast (‖_‖) K2, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hK2_pos.ne', Real.rpow_one]
  have hrhs : ((3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8)) ^ (1 / (K2 : ℝ)) =
      (3 * Cw) ^ (1 / (K2 : ℝ)) * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hP_pos.le]
    congr 2; field_simp [hK2_pos.ne']
  rw [hlhs, hrhs] at hrpow
  calc ‖expSum (k : ℝ) P t‖
      ≤ (3 * Cw) ^ (1 / (K2 : ℝ)) * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := hrpow
    _ ≤ C * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by gcongr; exact le_max_right _ _

/-! ### Part 3c: Major Arcs and Mean-Value Bound for Integer Exponents -/

lemma norm_e_sub_one_le (θ : ℝ) : ‖e θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have he_eq : e θ = ↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I := by
    unfold e
    rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hnorm_sq : ‖e θ - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * θ)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, he_eq]
    have hre : (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I - 1).re =
        Real.cos (2 * Real.pi * θ) - 1 := by
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, sub_zero, add_zero]
      ring
    have him : (↑(Real.cos (2 * Real.pi * θ)) + ↑(Real.sin (2 * Real.pi * θ)) * Complex.I - 1).im =
        Real.sin (2 * Real.pi * θ) := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_one, mul_zero, add_zero,
        zero_add]
      ring
    rw [hre, him]
    have hcs : Real.cos (2 * Real.pi * θ) ^ 2 + Real.sin (2 * Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hcos2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this
      linarith [Real.cos_sq_add_sin_sq (Real.pi * θ)]
    have hsq_abs : |Real.sin (Real.pi * θ)| ^ 2 = Real.sin (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hcs, hcos2, hsq_abs]
  have hnorm_eq : ‖e θ - 1‖ = 2 * |Real.sin (Real.pi * θ)| := by
    have h1 : 0 ≤ ‖e θ - 1‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |Real.sin (Real.pi * θ)| := by positivity
    nlinarith [sq_nonneg (‖e θ - 1‖ - 2 * |Real.sin (Real.pi * θ)|)]
  rw [hnorm_eq]
  calc 2 * |Real.sin (Real.pi * θ)|
      ≤ 2 * |Real.pi * θ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = 2 * Real.pi * |θ| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; ring

lemma e_pow_periodic {k q : ℕ} (hq : 1 ≤ q) (a : ℤ) (x m : ℕ) :
    e (((a : ℝ) / (q : ℝ)) * ((x + m * q : ℕ) : ℝ) ^ k) =
      e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) := by
  have hdvd_sub : ((x + m * q : ℕ) : ℤ) - (x : ℤ) = (q : ℤ) * (m : ℤ) := by
    push_cast; ring
  have hdvd_pow : (q : ℤ) ∣ (((x + m * q : ℕ) : ℤ) ^ k - (x : ℤ) ^ k) := by
    have h1 := sub_dvd_pow_sub_pow ((x + m * q : ℕ) : ℤ) (x : ℤ) k
    rw [hdvd_sub] at h1
    exact dvd_trans (dvd_mul_right (q : ℤ) (m : ℤ)) h1
  obtain ⟨d, hd⟩ := hdvd_pow
  have hd_real : ((x + m * q : ℕ) : ℝ) ^ k - (x : ℝ) ^ k = (q : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h_eq : ((a : ℝ) / (q : ℝ)) * ((x + m * q : ℕ) : ℝ) ^ k =
      ((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k + ((a * d : ℤ) : ℝ) := by
    have hpow : ((x + m * q : ℕ) : ℝ) ^ k = (x : ℝ) ^ k + (q : ℝ) * (d : ℝ) := by linarith
    rw [hpow, mul_add]
    congr 1
    push_cast
    field_simp [hq_ne]
  rw [h_eq, e_int_add]

lemma complete_partial_sum_error {k q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ∀ n : ℕ,
      ‖(∑ x ∈ Finset.Icc 1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)) -
        ((n : ℂ) / (q : ℂ)) * (∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k))‖ ≤
          2 * (q : ℝ) := by
  let S : ℂ := ∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  let A : ℕ → ℂ := fun n => ∑ x ∈ Finset.Icc 1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)
  have hS_norm : ‖S‖ ≤ (q : ℝ) := by
    calc ‖S‖ ≤ ∑ _r ∈ Finset.Icc 1 q, ‖e (((a : ℝ) / (q : ℝ)) * (_r : ℝ) ^ k)‖ := norm_sum_le _ _
      _ = (q : ℝ) := by simp [norm_e]
  have hA_mul : ∀ m : ℕ, A (m * q) = (m : ℂ) * S := by
    intro m
    induction m with
    | zero => simp [A]
    | succ m ih =>
      have hpart : Finset.Icc 1 ((m + 1) * q) = Finset.Icc 1 (m * q) ∪ Finset.Icc (m * q + 1) (m * q + q) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Icc]
        rw [add_mul, one_mul]; omega
      have hdisj : Disjoint (Finset.Icc 1 (m * q)) (Finset.Icc (m * q + 1) (m * q + q)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
      have hshift : ∑ x ∈ Finset.Icc (m * q + 1) (m * q + q), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) = S := by
        refine Finset.sum_bij (fun x _ => x - m * q) ?_ ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_Icc] at hx1 hx2; omega
        · intro r hr; rw [Finset.mem_Icc] at hr
          exact ⟨r + m * q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; rw [Finset.mem_Icc] at hx
          have hxm : (x - m * q) + m * q = x := by omega
          conv_lhs => rw [← hxm]
          exact e_pow_periodic hq a (x - m * q) m
      dsimp only [A]
      rw [hpart, Finset.sum_union hdisj]
      change A (m * q) + ∑ x ∈ Finset.Icc (m * q + 1) (m * q + q), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) =
        ((m + 1 : ℕ) : ℂ) * S
      rw [ih, hshift]
      push_cast; ring
  have hA_split : ∀ m r : ℕ, A (m * q + r) = (m : ℂ) * S + A r := by
    intro m r
    have hpart : Finset.Icc 1 (m * q + r) = Finset.Icc 1 (m * q) ∪ Finset.Icc (m * q + 1) (m * q + r) := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m * q)) (Finset.Icc (m * q + 1) (m * q + r)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
    have hshift : ∑ x ∈ Finset.Icc (m * q + 1) (m * q + r), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) = A r := by
      refine Finset.sum_bij (fun x _ => x - m * q) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_Icc] at hx1 hx2; omega
      · intro y hy; rw [Finset.mem_Icc] at hy
        exact ⟨y + m * q, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; rw [Finset.mem_Icc] at hx
        have hxm : (x - m * q) + m * q = x := by omega
        conv_lhs => rw [← hxm]
        exact e_pow_periodic hq a (x - m * q) m
    dsimp only [A]
    rw [hpart, Finset.sum_union hdisj]
    change A (m * q) + ∑ x ∈ Finset.Icc (m * q + 1) (m * q + r), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) =
      (m : ℂ) * S + A r
    rw [hA_mul m, hshift]
  intro n
  set m := n / q
  set r := n % q
  have hn_eq : n = m * q + r := by
    dsimp [m, r]
    rw [mul_comm, Nat.div_add_mod]
  have hr_lt : r < q := Nat.mod_lt n hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hdiff : A n - ((n : ℂ) / (q : ℂ)) * S = A r - ((r : ℂ) / (q : ℂ)) * S := by
    conv_lhs => rw [hn_eq, hA_split]
    push_cast
    field_simp [hq_ne]
    ring
  change ‖A n - ((n : ℂ) / (q : ℂ)) * S‖ ≤ 2 * (q : ℝ)
  rw [hdiff]
  have hAr : ‖A r‖ ≤ (r : ℝ) := by
    calc ‖A r‖ ≤ ∑ _x ∈ Finset.Icc 1 r, ‖e (((a : ℝ) / (q : ℝ)) * (_x : ℝ) ^ k)‖ := norm_sum_le _ _
      _ = (r : ℝ) := by simp [norm_e]
  have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrq_norm : ‖((r : ℂ) / (q : ℂ)) * S‖ ≤ (q : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hdiv1 : (r : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hrq
    calc ((r : ℝ) / (q : ℝ)) * ‖S‖ ≤ 1 * (q : ℝ) := mul_le_mul hdiv1 hS_norm (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := one_mul _
  calc ‖A r - ((r : ℂ) / (q : ℂ)) * S‖
      ≤ ‖A r‖ + ‖((r : ℂ) / (q : ℂ)) * S‖ := norm_sub_le _ _
    _ ≤ (r : ℝ) + (q : ℝ) := add_le_add hAr hrq_norm
    _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hrq le_rfl
    _ = 2 * (q : ℝ) := by ring

lemma summation_by_parts (E b : ℕ → ℂ) (hE0 : E 0 = 0) :
    ∀ P : ℕ, ∑ x ∈ Finset.Icc 1 P, (E x - E (x - 1)) * b x =
      E P * b P + ∑ x ∈ Finset.Icc 1 (P - 1), E x * (b x - b (x + 1)) := by
  intro P
  induction P with
  | zero => simp [hE0]
  | succ P ih =>
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · simp [hE0]
    · have hpart1 : Finset.Icc 1 (P + 1) = insert (P + 1) (Finset.Icc 1 P) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot1 : P + 1 ∉ Finset.Icc 1 P := by simp [Finset.mem_Icc]
      have hpart2 : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot2 : P ∉ Finset.Icc 1 (P - 1) := by simp [Finset.mem_Icc]; omega
      rw [hpart1, Finset.sum_insert hnot1, Nat.add_sub_cancel, ih]
      rw [hpart2, Finset.sum_insert hnot2]
      ring

lemma major_arc_approx {k P q : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    ‖expSum (k : ℝ) P ((a : ℝ) / (q : ℝ) + β) -
      ((∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)) / (q : ℂ)) *
        expSum (k : ℝ) P β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
  let S : ℂ := ∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  let A : ℕ → ℂ := fun n => ∑ x ∈ Finset.Icc 1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)
  let E : ℕ → ℂ := fun n => A n - ((n : ℂ) / (q : ℂ)) * S
  let b : ℕ → ℂ := fun x => e (β * (x : ℝ) ^ k)
  have hE0 : E 0 = 0 := by simp [E, A]
  have hE_bd : ∀ n : ℕ, ‖E n‖ ≤ 2 * (q : ℝ) := complete_partial_sum_error hq a
  have hdiff_id : expSum (k : ℝ) P ((a : ℝ) / (q : ℝ) + β) - (S / (q : ℂ)) * expSum (k : ℝ) P β =
      ∑ x ∈ Finset.Icc 1 P, (E x - E (x - 1)) * b x := by
    unfold expSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_Icc] at hx
    rw [Real.rpow_natCast, add_mul, e_add]
    have hAx : A x - A (x - 1) = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) := by
      have hpart : Finset.Icc 1 x = insert x (Finset.Icc 1 (x - 1)) := by
        ext y; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnot : x ∉ Finset.Icc 1 (x - 1) := by simp [Finset.mem_Icc]; omega
      dsimp only [A]
      rw [hpart, Finset.sum_insert hnot, add_sub_cancel_right]
    have hEx : E x - E (x - 1) = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) - S / (q : ℂ) := by
      dsimp only [E]
      have hx_cast : ((x : ℂ) - ((x - 1 : ℕ) : ℂ)) = 1 := by
        have hsub1 : (x - 1 : ℕ) + 1 = x := by omega
        have h1 : (((x - 1 : ℕ) : ℂ) + 1) = (x : ℂ) := by exact_mod_cast hsub1
        rw [← h1]; ring
      calc (A x - (x : ℂ) / (q : ℂ) * S) - (A (x - 1) - ((x - 1 : ℕ) : ℂ) / (q : ℂ) * S)
          = (A x - A (x - 1)) - (((x : ℂ) - ((x - 1 : ℕ) : ℂ)) / (q : ℂ)) * S := by ring
        _ = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) - S / (q : ℂ) := by rw [hAx, hx_cast, one_div]; ring
    rw [hEx]
    dsimp only [b]
    ring
  rw [hdiff_id, summation_by_parts E b hE0 P]
  have h1 : ‖E P * b P‖ ≤ 2 * (q : ℝ) := by
    rw [norm_mul]
    have hb1 : ‖b P‖ = 1 := norm_e _
    rw [hb1, mul_one]
    exact hE_bd P
  have hb_diff : ∀ x : ℕ, ‖b x - b (x + 1)‖ ≤ 2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
    intro x
    have hfact : b x - b (x + 1) = -b x * (e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) - 1) := by
      have he_diff : e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) =
          e (β * ((x + 1 : ℕ) : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) := by
        rw [mul_sub, e_sub]
      have h_cancel : e (β * (x : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) = 1 := by
        rw [← e_neg, ← e_add, add_neg_cancel]
        simp [e]
      dsimp only [b]
      rw [he_diff]
      calc e (β * (x : ℝ) ^ k) - e (β * ((x + 1 : ℕ) : ℝ) ^ k)
          = e (β * (x : ℝ) ^ k) - e (β * ((x + 1 : ℕ) : ℝ) ^ k) * (e (β * (x : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k))) := by
            rw [h_cancel, mul_one]
        _ = -e (β * (x : ℝ) ^ k) * (e (β * ((x + 1 : ℕ) : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) - 1) := by
            ring
    rw [hfact, norm_mul, norm_neg]
    have hb_norm : ‖b x‖ = 1 := norm_e _
    rw [hb_norm, one_mul]
    calc ‖e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) - 1‖
        ≤ 2 * Real.pi * |β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)| := norm_e_sub_one_le _
      _ = 2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
          have hnonneg : 0 ≤ (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
            have hle : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x
            have hpow : (x : ℝ) ^ k ≤ ((x + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg x) hle k
            linarith
          rw [abs_mul, abs_of_nonneg hnonneg]; ring
  have hsum_tel : ∑ x ∈ Finset.Icc 1 (P - 1), (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) ≤ (P : ℝ) ^ k := by
    have h_tel : ∀ M : ℕ, ∑ x ∈ Finset.Icc 1 M, (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) =
        ((M + 1 : ℕ) : ℝ) ^ k - 1 := by
      intro M
      induction M with
      | zero => simp [one_pow]
      | succ M ih =>
        have hpart : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot : M + 1 ∉ Finset.Icc 1 M := by simp [Finset.mem_Icc]
        rw [hpart, Finset.sum_insert hnot, ih]
        ring
    rw [h_tel (P - 1), show (P - 1) + 1 = P by omega]
    linarith
  have h2 : ‖∑ x ∈ Finset.Icc 1 (P - 1), E x * (b x - b (x + 1))‖ ≤
      4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
    calc ‖∑ x ∈ Finset.Icc 1 (P - 1), E x * (b x - b (x + 1))‖
        ≤ ∑ x ∈ Finset.Icc 1 (P - 1), ‖E x * (b x - b (x + 1))‖ := norm_sum_le _ _
      _ = ∑ x ∈ Finset.Icc 1 (P - 1), ‖E x‖ * ‖b x - b (x + 1)‖ := by
          refine Finset.sum_congr rfl (fun x _ => norm_mul _ _)
      _ ≤ ∑ x ∈ Finset.Icc 1 (P - 1), (2 * (q : ℝ)) * (2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) := by
          refine Finset.sum_le_sum (fun x _ => mul_le_mul (hE_bd x) (hb_diff x) (norm_nonneg _) (by positivity))
      _ = (4 * Real.pi * (q : ℝ) * |β|) * ∑ x ∈ Finset.Icc 1 (P - 1), (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ (4 * Real.pi * (q : ℝ) * |β|) * (P : ℝ) ^ k := by
          gcongr
  calc ‖E P * b P + ∑ x ∈ Finset.Icc 1 (P - 1), E x * (b x - b (x + 1))‖
      ≤ ‖E P * b P‖ + ‖∑ x ∈ Finset.Icc 1 (P - 1), E x * (b x - b (x + 1))‖ := norm_add_le _ _
    _ ≤ 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := add_le_add h1 h2

lemma sum_inv_sq_le_two : ∀ N : ℕ, ∑ q ∈ Finset.Icc 1 N, 1 / (q : ℝ) ^ 2 ≤ 2 := by
  have h_strong : ∀ N : ℕ, 1 ≤ N → ∑ q ∈ Finset.Icc 1 N, 1 / (q : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases Nat.eq_zero_or_pos N with rfl | hN_pos
      · norm_num
      · have hpart : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hnot : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
        rw [hpart, Finset.sum_insert hnot]
        have ihN := ih hN_pos
        have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        have hN1_pos_r : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
          have : 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) = 1 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hN_pos_r.ne', hN1_pos_r.ne']; ring
          rw [this]
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast; nlinarith
        linarith
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · norm_num
  · have h1 := h_strong N hN_pos
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h2 : (x + y) ^ n ≤ (2 * max x y) ^ n := pow_le_pow_left₀ (by linarith) h1 n
  have h3 : (max x y) ^ n ≤ x ^ n + y ^ n := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [pow_nonneg hx n]
    · rw [max_eq_left hyx]; linarith [pow_nonneg hy n]
  calc (x + y) ^ n ≤ (2 * max x y) ^ n := h2
    _ = 2 ^ n * (max x y) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (x ^ n + y ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)

noncomputable def majorV (k P : ℕ) (β : ℝ) : ℝ :=
  4 * (max |β| ((P : ℝ) ^ (-(k : ℝ)))) ^ (-1 / (k : ℝ))

lemma majorV_nonneg (k P : ℕ) (β : ℝ) : 0 ≤ majorV k P β := by
  unfold majorV; positivity

lemma majorV_continuous {k P : ℕ} (hP : 1 ≤ P) : Continuous (majorV k P) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have ht1_pos : (0 : ℝ) < (P : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos hP_pos _
  unfold majorV
  refine Continuous.const_mul ?_ 4
  refine Continuous.rpow_const ((continuous_abs).max continuous_const) ?_
  intro x
  left
  exact (lt_of_lt_of_le ht1_pos (le_max_right _ _)).ne'

lemma norm_expSum_le_majorV {k P : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) {β : ℝ}
    (hβ : |β| ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1))) :
    ‖expSum (k : ℝ) P β‖ ≤ majorV k P β := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold majorV
  by_cases h_small : |β| ≤ (P : ℝ) ^ (-(k : ℝ))
  · rw [max_eq_right h_small, ← Real.rpow_mul hP_pos.le]
    have hexp : -(k : ℝ) * (-1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
    rw [hexp, Real.rpow_one]
    have htriv : ‖expSum (k : ℝ) P β‖ ≤ (P : ℝ) := by
      unfold expSum
      calc ‖∑ x ∈ Finset.Icc 1 P, e (β * (x : ℝ) ^ (k : ℝ))‖
          ≤ ∑ _x ∈ Finset.Icc 1 P, ‖e (β * (_x : ℝ) ^ (k : ℝ))‖ := norm_sum_le _ _
        _ = (P : ℝ) := by simp [norm_e]
    linarith [hP_pos]
  · push Not at h_small
    rw [max_eq_left h_small.le]
    have hnorm_abs : ‖expSum (k : ℝ) P β‖ = ‖expSum (k : ℝ) P |β|‖ := by
      rcases le_total 0 β with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, norm_expSum_neg]
    rw [hnorm_abs]
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hmed := nonint_medium_t_bound hk1 hP h_small.le hβ
    have hconst : 1 + 3 / (k : ℝ) ≤ 4 := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hdiv : 3 / (k : ℝ) ≤ 3 := div_le_self (by norm_num) hk_ge1
      linarith
    exact hmed.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

lemma integral_majorV_pow {k P h : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hh : k < 2 * h)
    {δ : ℝ} (hδ : (P : ℝ) ^ (-(k : ℝ)) ≤ δ) :
    ∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h) ≤
      2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let t1 : ℝ := (P : ℝ) ^ (-(k : ℝ))
  have ht1_pos : 0 < t1 := Real.rpow_pos_of_pos hP_pos _
  have hδ_pos : 0 < δ := lt_of_lt_of_le ht1_pos hδ
  have hcont : Continuous (fun β : ℝ => (majorV k P β) ^ (2 * h)) :=
    (majorV_continuous hP).pow (2 * h)
  have hsymm : ∫ β in (-δ)..(0 : ℝ), (majorV k P β) ^ (2 * h) =
      ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) := by
    have := intervalIntegral.integral_comp_neg (fun β => (majorV k P β) ^ (2 * h)) (a := (0 : ℝ)) (b := δ)
    simp only [neg_zero] at this
    have heq : (fun β : ℝ => (majorV k P (-β)) ^ (2 * h)) = (fun β : ℝ => (majorV k P β) ^ (2 * h)) := by
      ext β; unfold majorV; rw [abs_neg]
    rw [heq] at this
    exact this.symm
  have hsplit_sym : ∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h) =
      2 * ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (-δ) 0)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 δ)).symm
    linarith [hsymm, hadj]
  have hsplit_0 : ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) =
      (∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
      (∫ β in t1..δ, (majorV k P β) ^ (2 * h)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t1 δ)).symm
  have hint_0_t1 : ∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h) ≤
      (4 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have hpt : ∀ β ∈ Set.Icc (0 : ℝ) t1, (majorV k P β) ^ (2 * h) ≤ ((4 : ℝ) * (P : ℝ)) ^ (2 * h) := by
      intro β hβ
      have habs : |β| ≤ t1 := abs_le.mpr ⟨by linarith [hβ.1, ht1_pos], hβ.2⟩
      have hv : majorV k P β = 4 * (P : ℝ) := by
        unfold majorV
        rw [max_eq_right habs, ← Real.rpow_mul hP_pos.le]
        have hexp : -(k : ℝ) * (-1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
        rw [hexp, Real.rpow_one]
      rw [hv]
    have hub := intervalIntegral.integral_mono_on ht1_pos.le
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t1)
      (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 t1) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
    calc ∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)
        ≤ t1 * ((4 : ℝ) * (P : ℝ)) ^ (2 * h) := hub
      _ = (4 : ℝ) ^ (2 * h) * ((P : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ ((2 * h : ℕ) : ℝ)) := by
          rw [mul_pow, ← Real.rpow_natCast (P : ℝ) (2 * h)]; dsimp [t1]; ring
      _ = (4 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
          rw [← Real.rpow_add hP_pos]; congr 2; push_cast; ring
  have hint_t1_δ : ∫ β in t1..δ, (majorV k P β) ^ (2 * h) ≤
      ((4 : ℝ) ^ (2 * h) / (2 * (h : ℝ) / (k : ℝ) - 1)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    let K : ℝ := (4 : ℝ) ^ (2 * h)
    let q : ℝ := (2 * (h : ℝ)) / (k : ℝ)
    have h2h_gt_k : (k : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hh
    have hq_gt1 : 1 < q := (one_lt_div hk_pos).mpr h2h_gt_k
    have hpt : ∀ β ∈ Set.Icc t1 δ, (majorV k P β) ^ (2 * h) ≤ K * β ^ (-q) := by
      intro β hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le ht1_pos hβ.1
      have habs : t1 ≤ |β| := by rw [abs_of_pos hβ_pos]; exact hβ.1
      have hv : majorV k P β = 4 * β ^ (-1 / (k : ℝ)) := by
        unfold majorV
        rw [max_eq_left habs, abs_of_pos hβ_pos]
      rw [hv, mul_pow, ← Real.rpow_natCast (β ^ _), ← Real.rpow_mul hβ_pos.le]
      refine le_of_eq ?_
      dsimp [K, q]; congr 2; push_cast; ring
    have hcont_rhs : ContinuousOn (fun β : ℝ => K * β ^ (-q)) (Set.Icc t1 δ) := fun β hβ =>
      ((Real.continuousAt_rpow_const β (-q) (Or.inl (lt_of_lt_of_le ht1_pos hβ.1).ne')).const_mul K).continuousWithinAt
    have hint_rhs := intervalIntegral.integral_mono_on hδ
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) t1 δ)
      (hcont_rhs.intervalIntegrable_of_Icc hδ) hpt
    have hderiv_rhs : ∀ β ∈ Set.uIcc t1 δ,
        HasDerivAt (fun x : ℝ => K * (x ^ (1 - q) / (1 - q))) (K * β ^ (-q)) β := by
      intro β hβ
      rw [Set.uIcc_of_le hδ] at hβ
      have hβ_ne : β ≠ 0 := (lt_of_lt_of_le ht1_pos hβ.1).ne'
      have h1q : 1 - q ≠ 0 := by linarith
      have hd := (Real.hasDerivAt_rpow_const (p := 1 - q) (Or.inl hβ_ne)).div_const (1 - q)
      have hd' := hd.const_mul K
      simpa [show (1 - q) - 1 = -q by ring, mul_div_cancel_left₀ _ h1q] using hd'
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs
      (hcont_rhs.intervalIntegrable_of_Icc hδ)
    have h_eval_le : K * (δ ^ (1 - q) / (1 - q)) - K * (t1 ^ (1 - q) / (1 - q)) ≤
        (K / (q - 1)) * t1 ^ (1 - q) := by
      have h1q_neg : 1 - q < 0 := by linarith
      have hδ_neg : K * (δ ^ (1 - q) / (1 - q)) ≤ 0 := by
        have hK : 0 ≤ K := by positivity
        have hδ_nn : 0 ≤ δ ^ (1 - q) := Real.rpow_nonneg hδ_pos.le _
        exact mul_nonpos_of_nonneg_of_nonpos hK (div_nonpos_of_nonneg_of_nonpos hδ_nn h1q_neg.le)
      have h_eq : -(K * (t1 ^ (1 - q) / (1 - q))) = (K / (q - 1)) * t1 ^ (1 - q) := by
        have hqm1 : q - 1 ≠ 0 := by linarith
        have h1q : 1 - q = -(q - 1) := by ring
        rw [h1q, div_neg]; ring
      linarith
    have ht1_pow_eq : t1 ^ (1 - q) = (P : ℝ) ^ (2 * h - (k : ℝ)) := by
      dsimp [t1, q]
      rw [← Real.rpow_mul hP_pos.le]
      congr 1; field_simp [hk_pos.ne']; ring
    rw [ht1_pow_eq] at h_eval h_eval_le
    linarith [hint_rhs, h_eval, h_eval_le]
  rw [hsplit_sym, hsplit_0]
  have hsum : (∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
      (∫ β in t1..δ, (majorV k P β) ^ (2 * h)) ≤
      (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have h1 := add_le_add hint_0_t1 hint_t1_δ
    refine h1.trans_eq ?_
    ring
  calc 2 * ((∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
        (∫ β in t1..δ, (majorV k P β) ^ (2 * h)))
      ≤ 2 * ((4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
          (P : ℝ) ^ (2 * h - (k : ℝ))) := by gcongr
    _ = 2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
          (P : ℝ) ^ (2 * h - (k : ℝ)) := by ring

lemma major_arc_pt_bound {k P h q : ℕ} {a : ℤ} {C_S ν ξ : ℝ}
    (hk : 2 ≤ k) (hP : 1 ≤ P) (h4k : 4 * (k : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
    (hCS_pos : 0 < C_S)
    (hS_bd : ‖∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)‖ ≤ C_S * (q : ℝ) ^ (1 - ν))
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))) :
    ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤
      (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) *
        (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) +
      (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR_pos : 0 < (P : ℝ) ^ ((k : ℝ) - 1 / 4) := Real.rpow_pos_of_pos hP_pos _
  let β : ℝ := ξ - (a : ℝ) / (q : ℝ)
  have hβ_bd : |β| ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by
    have h1 : |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := by
      refine happrox.trans ?_
      rw [one_div, Real.rpow_neg hP_pos.le]
      refine inv_anti₀ hR_pos ?_
      calc (P : ℝ) ^ ((k : ℝ) - 1 / 4) = 1 * (P : ℝ) ^ ((k : ℝ) - 1 / 4) := (one_mul _).symm
        _ ≤ (q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq1) hR_pos.le
    have h2 : (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) = (P : ℝ) ^ (-(3 / 4 : ℝ)) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by
      rw [← Real.rpow_add hP_pos]; congr 1; ring
    have h3 : (P : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / (4 * (k : ℝ)) := by
      rw [Real.rpow_neg hP_pos.le, one_div]
      refine inv_anti₀ (by exact_mod_cast (by omega : 0 < 4 * k)) ?_
      have hP14_34 : (P : ℝ) ^ (1 / 4 : ℝ) ≤ (P : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      linarith
    calc |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := h1
      _ = (P : ℝ) ^ (-(3 / 4 : ℝ)) * (P : ℝ) ^ (-((k : ℝ) - 1)) := h2
      _ ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by gcongr
  let S_comp : ℂ := ∑ r ∈ Finset.Icc 1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  have hmaj : ‖expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
    have hm := major_arc_approx hk hP hq1 a β
    rw [show (a : ℝ) / (q : ℝ) + β = ξ by dsimp [β]; ring] at hm
    exact hm
  have hV_bd : ‖expSum (k : ℝ) P β‖ ≤ majorV k P β := norm_expSum_le_majorV hk hP hβ_bd
  have hmain_term : ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ ≤
      C_S * (q : ℝ) ^ (-ν) * majorV k P β := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hSq : ‖S_comp‖ / (q : ℝ) ≤ C_S * (q : ℝ) ^ (-ν) := by
      rw [div_le_iff₀ hq_pos]
      have hpow_q : (q : ℝ) ^ (1 - ν) = (q : ℝ) ^ (-ν) * (q : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one, mul_comm]
      calc ‖S_comp‖ ≤ C_S * (q : ℝ) ^ (1 - ν) := hS_bd
        _ = C_S * (q : ℝ) ^ (-ν) * (q : ℝ) := by rw [hpow_q]; ring
    exact mul_le_mul hSq hV_bd (norm_nonneg _) (mul_nonneg hCS_pos.le (Real.rpow_nonneg hq_pos.le _))
  have herr_term : 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k ≤
      18 * (P : ℝ) ^ (1 / 4 : ℝ) := by
    have hq_β : (q : ℝ) * |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := by
      rw [← le_div_iff₀' hq_pos]
      refine happrox.trans (le_of_eq ?_)
      rw [one_div, Real.rpow_neg hP_pos.le, div_eq_mul_inv, mul_inv]
      ring
    have h_prod : (q : ℝ) * |β| * (P : ℝ) ^ k ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
      calc (q : ℝ) * |β| * (P : ℝ) ^ k
          ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hq_β (by positivity)
        _ = (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ (k : ℝ) := by rw [Real.rpow_natCast]
        _ = (P : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hP_pos]; congr 1; ring
    have hpi4 : 4 * Real.pi ≤ 16 := by linarith [Real.pi_lt_four]
    have hnn : 0 ≤ (q : ℝ) * |β| * (P : ℝ) ^ k := by positivity
    calc 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k
        = 2 * (q : ℝ) + (4 * Real.pi) * ((q : ℝ) * |β| * (P : ℝ) ^ k) := by ring
      _ ≤ 2 * (P : ℝ) ^ (1 / 4 : ℝ) + 16 * ((q : ℝ) * |β| * (P : ℝ) ^ k) := by gcongr
      _ ≤ 2 * (P : ℝ) ^ (1 / 4 : ℝ) + 16 * (P : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = 18 * (P : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hnorm_xi : ‖expSum (k : ℝ) P ξ‖ ≤
      C_S * (q : ℝ) ^ (-ν) * majorV k P β + 18 * (P : ℝ) ^ (1 / 4 : ℝ) := by
    have htri : ‖expSum (k : ℝ) P ξ‖ ≤
        ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ +
        ‖expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ := by
      calc ‖expSum (k : ℝ) P ξ‖
          = ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β +
              (expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith [htri, hmain_term, hmaj, herr_term]
  have hpow2h := (pow_le_pow_left₀ (norm_nonneg _) hnorm_xi (2 * h)).trans
    (add_pow_le_two_pow
      (mul_nonneg (mul_nonneg hCS_pos.le (Real.rpow_nonneg hq_pos.le _)) (majorV_nonneg k P β))
      (by positivity) (2 * h))
  rw [mul_add] at hpow2h
  have h_eq1 : 2 ^ (2 * h) * (C_S * (q : ℝ) ^ (-ν) * majorV k P β) ^ (2 * h) =
      (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * (majorV k P β) ^ (2 * h) := by
    rw [mul_pow, mul_pow, mul_pow]
    have hq_pow : ((q : ℝ) ^ (-ν)) ^ (2 * h) = (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ _), ← Real.rpow_mul hq_pos.le]
      congr 1; push_cast; ring
    rw [hq_pow]; ring
  have h_eq2 : 2 ^ (2 * h) * (18 * (P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) =
      (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
    have h1 : 2 ^ (2 * h) * (18 * (P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) =
        (36 : ℝ) ^ (2 * h) * ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have h2 : ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) = (P : ℝ) ^ ((h : ℝ) / 2) := by
      rw [← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le]
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [h_eq1, h_eq2] at hpow2h
  exact hpow2h

lemma major_arc_ind_integral_le {k P h q : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hh : k < 2 * h)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ)) (a : ℤ)
    {A_coeff B_coeff : ℝ} (hA : 0 ≤ A_coeff) (hB : 0 ≤ B_coeff) :
    ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      Set.indicator (Set.Icc ((a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4)))
        ((a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))))
        (fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) + B_coeff) ξ ≤
      A_coeff * (2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) +
      2 * (1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))) * B_coeff := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let δ : ℝ := 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let I : Set ℝ := Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
  let g : ℝ → ℝ := fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) + B_coeff
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (((majorV_continuous hP).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _ |>.add continuous_const
  have hind_int : MeasureTheory.Integrable (Set.indicator I g) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg_cont.continuousOn.integrableOn_Icc
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ => by
    dsimp [g]
    exact add_nonneg (mul_nonneg hA (pow_nonneg (majorV_nonneg k P _) _)) hB
  have h_univ : ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator I g ξ ≤
      ∫ ξ, Set.indicator I g ξ :=
    MeasureTheory.setIntegral_le_integral hind_int (Filter.Eventually.of_forall (fun ξ =>
      Set.indicator_nonneg (fun _ _ => hg_nn ξ) _))
  have h_ind_eq : ∫ ξ, Set.indicator I g ξ =
      ∫ ξ in ((a : ℝ) / (q : ℝ) - δ)..((a : ℝ) / (q : ℝ) + δ), g ξ := by
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hg_int1 : IntervalIntegrable
      (fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h))
      MeasureTheory.volume ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) :=
    ((((majorV_continuous hP).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _).intervalIntegrable _ _
  have hg_int2 : IntervalIntegrable (fun _ => B_coeff)
      MeasureTheory.volume ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) :=
    continuous_const.intervalIntegrable _ _
  have h_split_g : ∫ ξ in ((a : ℝ) / (q : ℝ) - δ)..((a : ℝ) / (q : ℝ) + δ), g ξ =
      A_coeff * (∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h)) + 2 * δ * B_coeff := by
    dsimp only [g]
    rw [intervalIntegral.integral_add hg_int1 hg_int2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have htrans := intervalIntegral.integral_comp_sub_right
      (fun β => (majorV k P β) ^ (2 * h)) ((a : ℝ) / (q : ℝ))
      (a := (a : ℝ) / (q : ℝ) - δ) (b := (a : ℝ) / (q : ℝ) + δ)
    rw [show (a : ℝ) / (q : ℝ) - δ - (a : ℝ) / (q : ℝ) = -δ by ring,
        show (a : ℝ) / (q : ℝ) + δ - (a : ℝ) / (q : ℝ) = δ by ring] at htrans
    rw [htrans]
    ring
  have hδ_ge_t1 : (P : ℝ) ^ (-(k : ℝ)) ≤ δ := by
    dsimp [δ]
    rw [le_div_iff₀ (by positivity), Real.rpow_neg hP_pos.le, inv_mul_eq_div, div_le_one (by positivity)]
    calc (q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4)
        ≤ (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4) := by gcongr
      _ = (P : ℝ) ^ (k : ℝ) := by rw [← Real.rpow_add hP_pos]; congr 1; ring
  have hV_int := integral_majorV_pow hk hP hh hδ_ge_t1
  have h_part1 : A_coeff * (∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h)) ≤
      A_coeff * (2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    exact (mul_le_mul_of_nonneg_left hV_int hA).trans_eq (by ring)
  rw [h_ind_eq, h_split_g] at h_univ
  linarith [h_univ, h_part1]

lemma integer_meanValue {k : ℕ} (hk : 2 ≤ k) :
    ∃ (h : ℕ) (C : ℝ) (P0 : ℕ), 1 ≤ h ∧ 0 < C ∧
      ∀ P : ℕ, P0 ≤ P →
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤
          C * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := complete_weyl_sum_bound hk
  obtain ⟨C_m, hCm_pos, hCm⟩ := minor_arc_bound hk
  let K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : 1 ≤ K2 := Nat.one_le_pow (k - 1) 2 (by norm_num)
  let ν : ℝ := 1 / (8 * (K2 : ℝ))
  let m_h : ℕ := max k 3
  have hm_h_ge3 : 3 ≤ m_h := le_max_right _ _
  have hm_h_ge_k : k ≤ m_h := le_max_left _ _
  let h : ℕ := m_h * 4 * K2
  have hh1 : 1 ≤ h := by
    have : 1 ≤ m_h := by omega
    dsimp [h]; nlinarith
  have h2hν_eq : 2 * (h : ℝ) * ν = (m_h : ℝ) := by
    have hK2_ne : (K2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : K2 ≠ 0)
    dsimp [h, ν]; push_cast; field_simp [hK2_ne]; ring
  have h2hν_ge3 : (3 : ℝ) ≤ 2 * (h : ℝ) * ν := by
    rw [h2hν_eq]; exact_mod_cast hm_h_ge3
  have h2hν_ge_k : (k : ℝ) ≤ 2 * (h : ℝ) * ν := by
    rw [h2hν_eq]; exact_mod_cast hm_h_ge_k
  have hk_lt_2h : k < 2 * h := by
    have hK2_ge2 : 2 ≤ K2 := by
      have hk1 : 1 ≤ k - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hk1
    dsimp [h]; nlinarith
  let P0 : ℕ := max 2 ((4 * k) ^ 4)
  let K1 : ℝ := 2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2h_k_gt1 : 1 < 2 * (h : ℝ) / (k : ℝ) := by
    rw [one_lt_div hk_pos]; exact_mod_cast hk_lt_2h
  have hK1_pos : 0 < K1 := by positivity
  let C : ℝ := C_m ^ (2 * h) + 6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)
  have hC_pos : 0 < C := by positivity
  refine ⟨h, C, P0, hh1, hC_pos, fun P hP => ?_⟩
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hP1_nat : 1 ≤ P := by omega
  have hP_pow4 : (4 * k) ^ 4 ≤ P := (le_max_right _ _).trans hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1_nat
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1_nat
  have h4k_le_P14 : 4 * (k : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
    have hnat : ((4 * k : ℕ) : ℝ) ^ 4 ≤ (P : ℝ) := by exact_mod_cast hP_pow4
    have hr := Real.rpow_le_rpow (by positivity) hnat (by positivity : 0 ≤ (1 / 4 : ℝ))
    have hlhs : (((4 * k : ℕ) : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 4 * (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rwa [hlhs] at hr
  let R : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 4)
  have hR2 : 2 ≤ R := by
    have hP2_r : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
    have hexp1 : (1 : ℝ) ≤ (k : ℝ) - 1 / 4 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc (2 : ℝ) ≤ (P : ℝ) := hP2_r
      _ = (P : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ R := Real.rpow_le_rpow_of_exponent_le hP1 hexp1
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  let Q_max : ℕ := Nat.floor ((P : ℝ) ^ (1 / 4 : ℝ))
  let δ : ℕ → ℝ := fun q => 1 / ((q : ℝ) * R)
  let I : ℕ → ℤ → Set ℝ := fun q a => Set.Icc ((a : ℝ) / (q : ℝ) - δ q) ((a : ℝ) / (q : ℝ) + δ q)
  let M_minor : ℝ := C_m ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - ν))
  let g : ℕ → ℤ → ℝ → ℝ := fun q a ξ =>
    (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) *
      (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) +
    (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)
  let F : ℝ → ℝ := fun ξ =>
    M_minor + ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
      Set.indicator (I q a) (g q a) ξ
  have hg_nn : ∀ q a ξ, 0 ≤ g q a ξ := fun q a ξ => by
    dsimp [g]
    exact add_nonneg (mul_nonneg (by positivity) (pow_nonneg (majorV_nonneg k P _) _)) (by positivity)
  have hpt : ∀ ξ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤ F ξ := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
    obtain ⟨a, q, hq1, hqR, hcop, happrox⟩ := dirichlet_approx ξ hR1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_sq_le_qR : (q : ℝ) ^ 2 ≤ (q : ℝ) * R := by nlinarith
    have happrox_sq : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 :=
      happrox.trans (one_div_le_one_div_of_le (by positivity) hq_sq_le_qR)
    have hsum_nn : 0 ≤ ∑ q' ∈ Finset.Icc 1 Q_max, ∑ a' ∈ Finset.Icc (-(q' : ℤ)) (q' : ℤ),
        Set.indicator (I q' a') (g q' a') ξ :=
      Finset.sum_nonneg (fun q' _ => Finset.sum_nonneg (fun a' _ =>
        Set.indicator_nonneg (fun _ _ => hg_nn q' a' ξ) _))
    by_cases hq_big : Q_max < q
    · have hq_lo : (P : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) := by
        have hlt : (P : ℝ) ^ (1 / 4 : ℝ) < (Q_max : ℝ) + 1 := Nat.lt_floor_add_one _
        have hq_ge : (Q_max : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_big
        linarith
      have hm := hCm P hP2 ξ a q hq1 hcop happrox_sq hq_lo hqR
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hm (2 * h)
      have hrhs : (C_m * (P : ℝ) ^ (1 - ν)) ^ (2 * h) = M_minor := by
        rw [mul_pow, ← Real.rpow_natCast ((P : ℝ) ^ _), ← Real.rpow_mul hP_pos.le]
        dsimp [M_minor, ν, K2]; congr 2; push_cast; ring
      rw [hrhs] at hpow
      dsimp only [F]
      linarith
    · push Not at hq_big
      have hq_le_P14 : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast hq_big : (q : ℝ) ≤ (Q_max : ℝ)).trans (Nat.floor_le (by positivity))
      have ha_abs : |a| ≤ (q : ℤ) := by
        have haq_abs : |(a : ℝ) / (q : ℝ)| ≤ 1 := by
          have h1 : |(a : ℝ) / (q : ℝ)| ≤ |ξ| + |ξ - (a : ℝ) / (q : ℝ)| := by
            calc |(a : ℝ) / (q : ℝ)| = |((a : ℝ) / (q : ℝ) - ξ) + ξ| := by ring_nf
              _ ≤ |(a : ℝ) / (q : ℝ) - ξ| + |ξ| := abs_add_le _ _
              _ = |ξ| + |ξ - (a : ℝ) / (q : ℝ)| := by rw [abs_sub_comm, add_comm]
          have h2 : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
            refine happrox.trans ?_
            have : 2 ≤ (q : ℝ) * R := by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1, hR2]
            rw [one_div_le (by positivity) (by norm_num)]
            linarith
          linarith
        rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos] at haq_abs
        exact_mod_cast haq_abs
      have ha_mem : a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ) := by
        rw [Finset.mem_Icc]; rw [abs_le] at ha_abs; exact ha_abs
      have hq_mem : q ∈ Finset.Icc 1 Q_max := Finset.mem_Icc.mpr ⟨hq1, hq_big⟩
      have hξ_mem_I : ξ ∈ I q a := by
        rw [Set.mem_Icc]
        have := abs_le.mp happrox
        constructor <;> linarith
      have hg_bd : ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤ g q a ξ :=
        major_arc_pt_bound hk hP1_nat h4k_le_P14 hq1 hq_le_P14 hCS_pos (hCS q a hq1 hcop) happrox
      have hinner : Set.indicator (I q a) (g q a) ξ ≤
          ∑ a' ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), Set.indicator (I q a') (g q a') ξ :=
        Finset.single_le_sum (fun a' _ => Set.indicator_nonneg (fun _ _ => hg_nn q a' ξ) _) ha_mem
      have houter : (∑ a' ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), Set.indicator (I q a') (g q a') ξ) ≤
          ∑ q' ∈ Finset.Icc 1 Q_max, ∑ a' ∈ Finset.Icc (-(q' : ℤ)) (q' : ℤ),
            Set.indicator (I q' a') (g q' a') ξ :=
        Finset.single_le_sum (f := fun q' : ℕ => ∑ a' ∈ Finset.Icc (-(q' : ℤ)) (q' : ℤ),
          Set.indicator (I q' a') (g q' a') ξ)
          (fun q' _ => Finset.sum_nonneg (fun a' _ => Set.indicator_nonneg (fun _ _ => hg_nn q' a' ξ) _))
          hq_mem
      have hterm_le_sum := hinner.trans houter
      rw [Set.indicator_of_mem hξ_mem_I] at hterm_le_sum
      have hM_nn : 0 ≤ M_minor := by positivity
      dsimp only [F]
      linarith
  have hcont_lhs : Continuous (fun ξ : ℝ => ‖expSum (k : ℝ) P ξ‖ ^ (2 * h)) :=
    (expSum_continuous (k : ℝ) P).norm.pow (2 * h)
  have hint_lhs : MeasureTheory.IntegrableOn (fun ξ : ℝ => ‖expSum (k : ℝ) P ξ‖ ^ (2 * h))
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    (hcont_lhs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hind_int : ∀ q a, MeasureTheory.Integrable (Set.indicator (I q a) (g q a)) := by
    intro q a
    have hg_cont : Continuous (g q a) := by
      dsimp [g]
      exact (((majorV_continuous hP1_nat).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _ |>.add continuous_const
    exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr hg_cont.continuousOn.integrableOn_Icc
  have hM_int : MeasureTheory.IntegrableOn (fun _ : ℝ => M_minor) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hsum_int : MeasureTheory.IntegrableOn
      (fun ξ => ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        Set.indicator (I q a) (g q a) ξ) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    refine MeasureTheory.integrable_finsetSum _ (fun q _ => ?_)
    exact MeasureTheory.integrable_finsetSum _ (fun a _ => (hind_int q a).integrableOn)
  have hint_F : MeasureTheory.IntegrableOn F (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := hM_int.add hsum_int
  have hmono := MeasureTheory.setIntegral_mono_on hint_lhs hint_F measurableSet_Ioc hpt
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hF_split : ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), F ξ =
      M_minor + ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator (I q a) (g q a) ξ := by
    dsimp only [F]
    rw [MeasureTheory.integral_add hM_int hsum_int]
    have hconst_int : ∫ _ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), M_minor = M_minor := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num)]
      norm_num
    rw [hconst_int]
    congr 1
    rw [MeasureTheory.integral_finsetSum _ (fun q _ =>
      MeasureTheory.integrable_finsetSum _ (fun a _ => (hind_int q a).integrableOn))]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    exact MeasureTheory.integral_finsetSum _ (fun a _ => (hind_int q a).integrableOn)
  have h_each_qa : ∀ q ∈ Finset.Icc 1 Q_max, ∀ a : ℤ,
      ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator (I q a) (g q a) ξ ≤
        (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
          2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
    intro q hq a
    rw [Finset.mem_Icc] at hq
    have hq_le_P14 : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
      (by exact_mod_cast hq.2 : (q : ℝ) ≤ (Q_max : ℝ)).trans (Nat.floor_le (by positivity))
    have h_ind := major_arc_ind_integral_le hk hP1_nat hk_lt_2h hq.1 hq_le_P14 a
      (A_coeff := (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)))
      (B_coeff := (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2))
      (by positivity) (by positivity)
    refine h_ind.trans_eq ?_
    dsimp [K1, δ, R]
    ring
  have h_card_a : ∀ q : ℕ, 1 ≤ q → ((Finset.Icc (-(q : ℤ)) (q : ℤ)).card : ℝ) ≤ 3 * (q : ℝ) := by
    intro q hq1
    rw [Int.card_Icc]
    have h2 : (((q : ℤ) + 1 - -(q : ℤ)).toNat : ℝ) = 2 * (q : ℝ) + 1 := by
      have hpos : (0 : ℤ) ≤ (q : ℤ) + 1 - -(q : ℤ) := by omega
      have hcast : (((q : ℤ) + 1 - -(q : ℤ)).toNat : ℤ) = (q : ℤ) + 1 - -(q : ℤ) :=
        Int.toNat_of_nonneg hpos
      have hr : ((((q : ℤ) + 1 - -(q : ℤ)).toNat : ℤ) : ℝ) = 2 * (q : ℝ) + 1 := by
        rw [hcast]; push_cast; ring
      exact_mod_cast hr
    rw [h2]
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hsum_part1 : 3 * ∑ q ∈ Finset.Icc 1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) ≤ 6 := by
    have hq_inv : ∑ q ∈ Finset.Icc 1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) ≤
        ∑ q ∈ Finset.Icc 1 Q_max, 1 / (q : ℝ) ^ 2 := by
      refine Finset.sum_le_sum (fun q hq => ?_)
      rw [Finset.mem_Icc] at hq
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      calc (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν))
          = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) := by rw [Real.rpow_one]
        _ = (q : ℝ) ^ (1 - 2 * (h : ℝ) * ν) := by
            rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
        _ ≤ (q : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1_r (by linarith)
        _ = 1 / (q : ℝ) ^ 2 := by rw [Real.rpow_neg hq_pos.le, Real.rpow_two, one_div]
    linarith [hq_inv, sum_inv_sq_le_two Q_max]
  have hsum_part2 : ∑ q ∈ Finset.Icc 1 Q_max,
      6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) ≤
      6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have hqδ : ∀ q ∈ Finset.Icc 1 Q_max, (q : ℝ) * δ q = 1 / R := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hq_ne : (q : ℝ) ≠ 0 := (by exact_mod_cast hq.1 : (0 : ℝ) < q).ne'
      dsimp [δ]; field_simp [hq_ne, hR_pos.ne']
    calc ∑ q ∈ Finset.Icc 1 Q_max, 6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)
        = ∑ _q ∈ Finset.Icc 1 Q_max, 6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) :=
          Finset.sum_congr rfl (fun q hq => by rw [hqδ q hq])
      _ = (Q_max : ℝ) * (6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show Q_max + 1 - 1 = Q_max by omega]
      _ ≤ (P : ℝ) ^ (1 / 4 : ℝ) * (6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          gcongr; exact Nat.floor_le (by positivity)
      _ = 6 * (36 : ℝ) ^ (2 * h) *
            ((P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          rw [show (1 / R) = (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) by
            dsimp [R]; rw [one_div, Real.rpow_neg hP_pos.le]]
          ring
      _ = 6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2 + 1 / 2 - (k : ℝ)) := by
          rw [← Real.rpow_add hP_pos, ← Real.rpow_add hP_pos]; congr 2; ring
      _ ≤ 6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 ?_) (by positivity)
          have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          push_cast; linarith
  have hsum_qa : ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator (I q a) (g q a) ξ ≤
      (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    calc ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator (I q a) (g q a) ξ
        ≤ ∑ q ∈ Finset.Icc 1 Q_max, ∑ _a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
            ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
              2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) :=
          Finset.sum_le_sum (fun q hq => Finset.sum_le_sum (fun a _ => h_each_qa q hq a))
      _ = ∑ q ∈ Finset.Icc 1 Q_max,
            ((Finset.Icc (-(q : ℤ)) (q : ℤ)).card : ℝ) *
              ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
                2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          refine Finset.sum_congr rfl (fun q _ => by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ∑ q ∈ Finset.Icc 1 Q_max,
            (3 * (q : ℝ)) *
              ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
                2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          refine Finset.sum_le_sum (fun q hq =>
            mul_le_mul_of_nonneg_right (h_card_a q (Finset.mem_Icc.mp hq).1) (by positivity))
      _ = ((2 * C_S) ^ (2 * h) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ))) *
            (3 * ∑ q ∈ Finset.Icc 1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν))) +
          ∑ q ∈ Finset.Icc 1 Q_max, 6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun q _ => by ring)
          · refine Finset.sum_congr rfl (fun q _ => by ring)
      _ ≤ ((2 * C_S) ^ (2 * h) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ))) * 6 +
            6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_part1 (by positivity)) hsum_part2
      _ = (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by ring
  have hM_minor_le : M_minor ≤ C_m ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    dsimp [M_minor]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 ?_) (by positivity)
    rw [mul_sub, mul_one]; push_cast; linarith
  calc ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ‖expSum (k : ℝ) P ξ‖ ^ (2 * h)
      ≤ ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), F ξ := hmono
    _ = M_minor + ∑ q ∈ Finset.Icc 1 Q_max, ∑ a ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), Set.indicator (I q a) (g q a) ξ := hF_split
    _ ≤ C_m ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) +
          (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) :=
        add_le_add hM_minor_le hsum_qa
    _ = C * (P : ℝ) ^ (2 * h - (k : ℝ)) := by dsimp [C]; ring

end MO405241Proof

theorem OMA.solution : type_of% @OMA.S_mo_405241.main := by
  intro l hl
  by_cases hint : ∃ k : ℕ, l = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hint
    have hk : 2 ≤ k := by
      have : (1 : ℕ) < k := by exact_mod_cast hl
      omega
    obtain ⟨h, C, P0, hh, hC, hmean⟩ := MO405241Proof.integer_meanValue hk
    exact MO405241Proof.boundedGaps_of_meanValue hl hh hC hmean
  · push Not at hint
    obtain ⟨h, C, P0, hh, hC, hmean⟩ := MO405241Proof.nonint_meanValue hl hint
    exact MO405241Proof.boundedGaps_of_meanValue hl hh hC hmean
