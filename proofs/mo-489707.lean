import OMAStatements.S_mo_489707

-- Problem: A further problem about weakly compact sets forced to contain $0$
-- Upstream: formal-conjectures statements/mo-489707.lean:0 (declaration OMA.S_mo_489707.main)
-- Credit: @nnkostov (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_489707

open scoped Classical BigOperators

/-! ### Part 1: Finite parity lemma for fixed-point-free involutions -/

private lemma even_card_of_invol {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x) (hne : ∀ x ∈ S, f x ≠ x) :
    Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · rw [← hcard]; simp
    · let S' := (S.erase x).erase (f x)
      have hfxS : f x ∈ S := hmem x hx
      have hfxNe : f x ≠ x := hne x hx
      have hfxMem : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfxNe, hfxS⟩
      have hcardEq : S.card = S'.card + 2 := by
        have h1 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        have h2 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfxMem
        omega
      have hlt : S'.card < n := by omega
      have hsub : S' ⊆ S :=
        Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      have hmem' : ∀ y ∈ S', f y ∈ S' := by
        intro y hy
        have hyS : y ∈ S := hsub hy
        have hynefx : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hynex : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmem y hyS⟩⟩
        · intro heq
          apply hynex
          calc y = f (f y) := (hinv y hyS).symm
            _ = f (f x) := congrArg f heq
            _ = x := hinv x hx
        · intro heq
          apply hynefx
          calc y = f (f y) := (hinv y hyS).symm
            _ = f x := congrArg f heq
      have heven' : Even S'.card :=
        ih S'.card hlt S' hmem' (fun y hy => hinv y (hsub hy)) (fun y hy => hne y (hsub hy)) rfl
      rw [← hcard, hcardEq]
      rcases heven' with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩

/-! ### Part 2: Kuhn triangulation and Sperner lemma on the standard simplex -/

/-- Extended cumulative coordinates on `0, 1, ..., m + 1`, padded with `0` at `0` and `N` at `m + 1`. -/
private def extCoord (m N : ℕ) (a : Fin m → ℕ) (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0
  else if hm : k ≤ m then a ⟨k - 1, by omega⟩
  else N

/-- Integer barycentric coordinates summing to `N`. -/
private def bary (m N : ℕ) (a : Fin m → ℕ) (i : Fin (m + 1)) : ℕ :=
  extCoord m N a (i.1 + 1) - extCoord m N a i.1

/-- Valid grid vertex in the cumulative simplex `0 ≤ a 0 ≤ ... ≤ a (m - 1) ≤ N`. -/
private def ValidVertex (m N : ℕ) (a : Fin m → ℕ) : Prop :=
  (∀ i j : Fin m, i ≤ j → a i ≤ a j) ∧ (∀ i : Fin m, a i ≤ N)

private lemma extCoord_zero (m N : ℕ) (a : Fin m → ℕ) : extCoord m N a 0 = 0 := by
  simp [extCoord]

private lemma extCoord_top (m N : ℕ) (a : Fin m → ℕ) : extCoord m N a (m + 1) = N := by
  simp [extCoord]

private lemma extCoord_succ_of_lt {m N : ℕ} (a : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    extCoord m N a (i + 1) = a ⟨i, hi⟩ := by
  have h2 : i + 1 ≤ m := by omega
  simp [extCoord, h2]

private lemma extCoord_mono {m N : ℕ} {a : Fin m → ℕ} (ha : ValidVertex m N a)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : extCoord m N a k₁ ≤ extCoord m N a k₂ := by
  unfold extCoord
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · omega
  · exact ha.1 ⟨k₁ - 1, by omega⟩ ⟨k₂ - 1, by omega⟩ (by show k₁ - 1 ≤ k₂ - 1; omega)
  · exact ha.2 ⟨k₁ - 1, by omega⟩
  · omega
  · omega
  · exact le_rfl

private lemma sum_bary_eq {m N : ℕ} {a : Fin m → ℕ} (ha : ValidVertex m N a) :
    (∑ i : Fin (m + 1), (bary m N a i : ℝ)) = (N : ℝ) := by
  have hsub : ∀ i : Fin (m + 1),
      (bary m N a i : ℝ) = (extCoord m N a (i.1 + 1) : ℝ) - (extCoord m N a i.1 : ℝ) := by
    intro i
    unfold bary
    rw [Nat.cast_sub (extCoord_mono ha (Nat.le_succ i.1))]
  simp_rw [hsub]
  rw [Fin.sum_univ_eq_sum_range (fun k => (extCoord m N a (k + 1) : ℝ) - (extCoord m N a k : ℝ))]
  rw [Finset.sum_range_sub (fun k => (extCoord m N a k : ℝ)) (m + 1)]
  rw [extCoord_top, extCoord_zero, Nat.cast_zero, sub_zero]

private lemma bary_zero_of_eq {m N : ℕ} (a : Fin m → ℕ) {j : ℕ} (hj : j + 1 < m)
    (heq : a ⟨j, by omega⟩ = a ⟨j + 1, hj⟩) :
    bary m N a ⟨j + 1, by omega⟩ = 0 := by
  unfold bary
  rw [extCoord_succ_of_lt a hj, extCoord_succ_of_lt a (by omega : j < m)]
  omega

private lemma bary_zero_of_fst_zero {m N : ℕ} (a : Fin m → ℕ) (hm : 0 < m)
    (h0 : a ⟨0, hm⟩ = 0) : bary m N a ⟨0, by omega⟩ = 0 := by
  unfold bary
  rw [extCoord_zero, extCoord_succ_of_lt a hm]
  omega

private lemma bary_zero_of_last_eq {m N : ℕ} (a : Fin m → ℕ) (hm : 0 < m)
    (hN : a ⟨m - 1, by omega⟩ = N) : bary m N a ⟨m, by omega⟩ = 0 := by
  unfold bary
  have h1 : extCoord m N a (m + 1) = N := extCoord_top m N a
  have h2 : extCoord m N a m = a ⟨m - 1, by omega⟩ := by
    have := extCoord_succ_of_lt (N := N) a (i := m - 1) (by omega)
    simpa [Nat.sub_add_cancel hm] using this
  rw [h1, h2, hN]
  omega

/-- Raw Kuhn `m`-simplex: base vertex in `{0, ..., N}^m` and permutation of `Fin m`. -/
private abbrev RawSimplex (m N : ℕ) := (Fin m → Fin (N + 1)) × Equiv.Perm (Fin m)

/-- The `k`-th vertex (`k : Fin (m + 1)`) of raw Kuhn simplex `σ = (a, π)`. -/
private def vert {m N : ℕ} (σ : RawSimplex m N) (k : Fin (m + 1)) : Fin m → ℕ :=
  fun j => (σ.1 j).1 + if (σ.2.symm j).1 < k.1 then 1 else 0

/-- A Kuhn simplex is valid if all `m + 1` of its vertices lie in the cumulative grid `G_N`. -/
private def ValidSimplex (m N : ℕ) (σ : RawSimplex m N) : Prop :=
  ∀ k : Fin (m + 1), ValidVertex m N (vert σ k)

private lemma vert_injective {m N : ℕ} (σ : RawSimplex m N) : Function.Injective (vert σ) := by
  intro k₁ k₂ h
  have hsum : ∀ k : Fin (m + 1),
      (∑ j : Fin m, vert σ k j) = (∑ j : Fin m, (σ.1 j).1) + k.1 := by
    intro k
    unfold vert
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Equiv.sum_comp σ.2 (fun i : Fin m => if (σ.2.symm i).1 < k.1 then 1 else 0)]
    simp only [Equiv.symm_apply_apply]
    have hcard : (∑ i : Fin m, if i.1 < k.1 then 1 else 0) =
        (Finset.univ.filter (fun i : Fin m => i.1 < k.1)).card := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hcard]
    have hbij : (Finset.univ.filter (fun i : Fin m => i.1 < k.1)).card = (Finset.range k.1).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ heq
        exact Fin.ext heq
      · intro t ht
        have htk : t < k.1 := Finset.mem_range.mp ht
        refine ⟨⟨t, lt_of_lt_of_le htk (Nat.le_of_lt_succ k.2)⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htk⟩
    rw [hbij, Finset.card_range]
  have heq := congrArg (fun f => ∑ j : Fin m, f j) h
  rw [hsum k₁, hsum k₂] at heq
  exact Fin.ext (Nat.add_left_cancel heq)

private lemma validSimplex_base_lt {m N : ℕ} {σ : RawSimplex m N} (hσ : ValidSimplex m N σ)
    (j : Fin m) : (σ.1 j).1 + 1 ≤ N := by
  have htop := (hσ (Fin.last m)).2 j
  unfold vert at htop
  have hlt : (σ.2.symm j).1 < (Fin.last m).1 := (σ.2.symm j).2
  simpa [hlt] using htop

private lemma validSimplex_base_mono {m N : ℕ} {σ : RawSimplex m N} (hσ : ValidSimplex m N σ)
    {j₁ j₂ : Fin m} (h : j₁ ≤ j₂) : (σ.1 j₁).1 ≤ (σ.1 j₂).1 := by
  have h0 := (hσ 0).1 j₁ j₂ h
  simpa [vert] using h0

private lemma validSimplex_order_of_eq {m N : ℕ} {σ : RawSimplex m N} (hσ : ValidSimplex m N σ)
    {j₁ j₂ : Fin m} (h : j₁ < j₂) (heq : (σ.1 j₁).1 = (σ.1 j₂).1) :
    (σ.2.symm j₂).1 < (σ.2.symm j₁).1 := by
  by_contra hge
  push Not at hge
  have hne : σ.2.symm j₁ ≠ σ.2.symm j₂ := fun h' => ne_of_lt h (σ.2.symm.injective h')
  have hlt : (σ.2.symm j₁).1 < (σ.2.symm j₂).1 :=
    lt_of_le_of_ne hge (fun he => hne (Fin.ext he))
  let k : Fin (m + 1) := ⟨(σ.2.symm j₁).1 + 1, Nat.succ_lt_succ (σ.2.symm j₁).2⟩
  have hk := (hσ k).1 j₁ j₂ (le_of_lt h)
  unfold vert at hk
  have h1 : (σ.2.symm j₁).1 < k.1 := Nat.lt_succ_self _
  have h2 : ¬ ((σ.2.symm j₂).1 < k.1) := by show ¬ ((σ.2.symm j₂).1 < (σ.2.symm j₁).1 + 1); omega
  simp only [h1, h2, ↓reduceIte, add_zero] at hk
  omega

/-- Cyclic left shift permutation on `Fin (d + 1)`: `0 ↦ 1, ..., d - 1 ↦ d, d ↦ 0`. -/
private def cycleLeft (d : ℕ) : Equiv.Perm (Fin (d + 1)) where
  toFun i := if h : i.1 + 1 < d + 1 then ⟨i.1 + 1, h⟩ else ⟨0, Nat.succ_pos d⟩
  invFun i := if h : 0 < i.1 then ⟨i.1 - 1, by omega⟩ else ⟨d, Nat.lt_succ_self d⟩
  left_inv i := by
    ext
    by_cases h : i.1 + 1 < d + 1
    · simp [h]
    · have hi : i.1 = d := by omega
      simp [hi]
  right_inv i := by
    ext
    by_cases h : 0 < i.1
    · have h1 : i.1 - 1 + 1 < d + 1 := by omega
      simp [h, h1]
      omega
    · have hi : i.1 = 0 := by omega
      simp [hi]

private lemma cycleLeft_symm_val {d : ℕ} (i : Fin (d + 1)) :
    ((cycleLeft d).symm i).1 = if 0 < i.1 then i.1 - 1 else d := by
  change (if h : 0 < i.1 then (⟨i.1 - 1, by omega⟩ : Fin (d + 1)) else ⟨d, _⟩).1 = _
  split_ifs <;> rfl

private lemma cycleLeft_val {d : ℕ} (i : Fin (d + 1)) :
    (cycleLeft d i).1 = if i.1 + 1 < d + 1 then i.1 + 1 else 0 := by
  change (if h : i.1 + 1 < d + 1 then (⟨i.1 + 1, h⟩ : Fin (d + 1)) else ⟨0, _⟩).1 = _
  split_ifs <;> rfl

/-- A coloring `χ` is a Sperner coloring if `bary a i = 0 → χ a ≠ i`. -/
private def IsSperner (m N : ℕ) (χ : (Fin m → ℕ) → Fin (m + 1)) : Prop :=
  ∀ a : Fin m → ℕ, ValidVertex m N a → ∀ i : Fin (m + 1), bary m N a i = 0 → χ a ≠ i

/-- A valid simplex `σ` is panchromatic if all `m + 1` colors appear on its vertices. -/
private def IsPanchromatic {m N : ℕ} (χ : (Fin m → ℕ) → Fin (m + 1)) (σ : RawSimplex m N) : Prop :=
  ∀ c : Fin (m + 1), ∃ k : Fin (m + 1), χ (vert σ k) = c

/-- A facet `(σ, r)` in dimension `d + 1` is a door if its `d + 1` vertices cover `{0, ..., d}`. -/
private def IsDoor {d N : ℕ} (χ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (σ : RawSimplex (d + 1) N) (r : Fin (d + 2)) : Prop :=
  ∀ c : Fin (d + 1), ∃ k : Fin (d + 2), k ≠ r ∧ χ (vert σ k) = c.castSucc

/-- Parity of the number of door facets of a single simplex `σ`. -/
private lemma door_count_parity {d N : ℕ} (χ : (Fin (d + 1) → ℕ) → Fin (d + 2))
    (σ : RawSimplex (d + 1) N) :
    ((Finset.univ.filter (fun r : Fin (d + 2) => IsDoor χ σ r)).card) % 2 =
      if IsPanchromatic χ σ then 1 else 0 := by
  let D := Finset.univ.filter (fun r : Fin (d + 2) => IsDoor χ σ r)
  by_cases hpan : IsPanchromatic χ σ
  · rw [if_pos hpan]
    -- χ ∘ vert σ : Fin (d + 2) → Fin (d + 2) is surjective, hence bijective.
    have hsurj : Function.Surjective (fun k : Fin (d + 2) => χ (vert σ k)) := hpan
    have hinj : Function.Injective (fun k : Fin (d + 2) => χ (vert σ k)) :=
      Finite.injective_iff_surjective.mpr hsurj
    rcases hpan (Fin.last (d + 1)) with ⟨r₀, hr₀⟩
    have hDeq : D = {r₀} := by
      ext r
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hdoor
        by_contra hne
        -- Every color c < d + 1 appears at some k ≠ r, and r₀ ≠ r has color d + 1,
        -- so all d + 2 colors appear among the d + 1 elements of univ.erase r, contradiction.
        have hsurj' : ∀ c : Fin (d + 2), ∃ k ∈ Finset.univ.erase r, χ (vert σ k) = c := by
          intro c
          refine Fin.lastCases ?_ (fun c' => ?_) c
          · exact ⟨r₀, Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩, hr₀⟩
          · rcases hdoor c' with ⟨k, hkr, hk⟩
            exact ⟨k, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩, hk⟩
        have hcardLe : (Finset.univ : Finset (Fin (d + 2))).card ≤
            ((Finset.univ.erase r).image (fun k => χ (vert σ k))).card := by
          apply Finset.card_le_card
          intro c _
          rcases hsurj' c with ⟨k, hk, hkc⟩
          exact Finset.mem_image.mpr ⟨k, hk, hkc⟩
        have h1 : ((Finset.univ.erase r).image (fun k => χ (vert σ k))).card ≤
            (Finset.univ.erase r).card := Finset.card_image_le
        have h2 : (Finset.univ.erase r).card = d + 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
          rfl
        rw [Finset.card_fin] at hcardLe
        omega
      · rintro rfl c
        rcases hpan c.castSucc with ⟨k, hk⟩
        refine ⟨k, ?_, hk⟩
        intro hkr
        subst hkr
        have hEq : c.castSucc = Fin.last (d + 1) := hk.symm.trans hr₀
        have : c.1 = d + 1 := congrArg Fin.val hEq
        omega
    change D.card % 2 = 1
    rw [hDeq, Finset.card_singleton]
  · rw [if_neg hpan]
    rcases D.eq_empty_or_nonempty with hEmpty | ⟨r₁, hr₁⟩
    · change D.card % 2 = 0
      simp [hEmpty]
    · have hdoor₁ : IsDoor χ σ r₁ := (Finset.mem_filter.mp hr₁).2
      -- Color Fin.last (d + 1) cannot appear on σ (else σ would be panchromatic).
      have hnoLast : ∀ k : Fin (d + 2), χ (vert σ k) ≠ Fin.last (d + 1) := by
        intro k hk
        apply hpan
        intro c
        refine Fin.lastCases ⟨k, hk⟩ (fun c' => ?_) c
        rcases hdoor₁ c' with ⟨j, _, hj⟩
        exact ⟨j, hj⟩
      -- Thus χ (vert σ r₁) = c₀.castSucc for some c₀ : Fin (d + 1).
      have hlt : (χ (vert σ r₁)).1 < d + 1 :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (χ (vert σ r₁)).2)
          (fun he => hnoLast r₁ (Fin.ext he))
      let c₀ : Fin (d + 1) := ⟨(χ (vert σ r₁)).1, hlt⟩
      have hr₁col : χ (vert σ r₁) = c₀.castSucc := Fin.ext rfl
      -- By hdoor₁, there is r₂ ≠ r₁ with χ (vert σ r₂) = c₀.castSucc.
      rcases hdoor₁ c₀ with ⟨r₂, hr₂ne, hr₂col⟩
      -- Show that r₁ and r₂ are the ONLY two indices with the same color, and D = {r₁, r₂}.
      have huniq : ∀ k₁ k₂ : Fin (d + 2), k₁ ≠ r₁ → k₂ ≠ r₁ →
          χ (vert σ k₁) = χ (vert σ k₂) → k₁ = k₂ := by
        -- The map k ↦ χ (vert σ k) maps Finset.univ.erase r₁ (size d + 1) onto
        -- Finset.univ.image Fin.castSucc (size d + 1), hence is injective on univ.erase r₁.
        let S := Finset.univ.erase r₁
        let T := (Finset.univ : Finset (Fin (d + 1))).image Fin.castSucc
        have hmaps : S.image (fun k => χ (vert σ k)) = T := by
          apply Finset.Subset.antisymm
          · intro c hc
            rcases Finset.mem_image.mp hc with ⟨k, _, rfl⟩
            have hkl : (χ (vert σ k)).1 < d + 1 :=
              lt_of_le_of_ne (Nat.le_of_lt_succ (χ (vert σ k)).2)
                (fun he => hnoLast k (Fin.ext he))
            exact Finset.mem_image.mpr ⟨⟨(χ (vert σ k)).1, hkl⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro c hc
            rcases Finset.mem_image.mp hc with ⟨c', _, rfl⟩
            rcases hdoor₁ c' with ⟨k, hkr, hk⟩
            exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩, hk⟩
        have hcardEq : (S.image (fun k => χ (vert σ k))).card = S.card := by
          rw [hmaps, Finset.card_image_of_injective _ (Fin.castSucc_injective (d + 1)), Finset.card_fin]
          rw [Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_fin]
          rfl
        have hinjOn := Finset.injOn_of_card_image_eq hcardEq
        intro k₁ k₂ hk₁ hk₂ heq
        exact hinjOn (Finset.mem_erase.mpr ⟨hk₁, Finset.mem_univ _⟩)
          (Finset.mem_erase.mpr ⟨hk₂, Finset.mem_univ _⟩) heq
      have hDeq : D = {r₁, r₂} := by
        ext r
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hdoor
          by_cases hr1 : r = r₁
          · exact Or.inl hr1
          · right
            have hrlt : (χ (vert σ r)).1 < d + 1 :=
              lt_of_le_of_ne (Nat.le_of_lt_succ (χ (vert σ r)).2)
                (fun he => hnoLast r (Fin.ext he))
            let cr : Fin (d + 1) := ⟨(χ (vert σ r)).1, hrlt⟩
            rcases hdoor cr with ⟨k, hkr, hk⟩
            have hcolEq : χ (vert σ k) = χ (vert σ r) := hk.trans (Fin.ext rfl)
            by_cases hk1 : k = r₁
            · subst hk1
              exact huniq r r₂ hr1 hr₂ne (hcolEq.symm.trans (hr₁col.trans hr₂col.symm))
            · exact absurd (huniq k r hk1 hr1 hcolEq) hkr
        · rintro (rfl | rfl)
          · exact hdoor₁
          · intro c
            by_cases hc : c = c₀
            · subst hc
              exact ⟨r₁, hr₂ne.symm, hr₁col⟩
            · rcases hdoor₁ c with ⟨k, hkr₁, hk⟩
              refine ⟨k, ?_, hk⟩
              intro hkr₂
              subst hkr₂
              have hEq : c.castSucc = c₀.castSucc := hk.symm.trans hr₂col
              exact hc (Fin.castSucc_injective _ hEq)
      change D.card % 2 = 0
      rw [hDeq, Finset.card_pair hr₂ne.symm]

/-- Interior facet pairing involution in dimension `d + 1`. -/
private def isTopBoundary {d N : ℕ} (σ : RawSimplex (d + 1) N) (r : Fin (d + 2)) : Prop :=
  r = 0 ∧ σ.2 0 = Fin.last d ∧ (σ.1 (Fin.last d)).1 + 1 = N

/-- The partner `(σ', r')` of a non-top-boundary valid door facet `(σ, r)`. -/
private def facetPartner {d N : ℕ} (σ : RawSimplex (d + 1) N) (r : Fin (d + 2)) :
    RawSimplex (d + 1) N × Fin (d + 2) :=
  if h0 : r.1 = 0 then
    let j₀ := σ.2 0
    if hN : (σ.1 j₀).1 + 1 < N + 1 then
      ((Function.update σ.1 j₀ ⟨(σ.1 j₀).1 + 1, hN⟩, σ.2 * cycleLeft d), Fin.last (d + 1))
    else (σ, r)
  else if hlast : r.1 = d + 1 then
    let jL := σ.2 (Fin.last d)
    if hpos : 0 < (σ.1 jL).1 then
      ((Function.update σ.1 jL ⟨(σ.1 jL).1 - 1, by omega⟩, σ.2 * (cycleLeft d).symm), 0)
    else (σ, r)
  else
    let i : Fin (d + 1) := ⟨r.1 - 1, by omega⟩
    let i' : Fin (d + 1) := ⟨r.1, by omega⟩
    ((σ.1, σ.2 * Equiv.swap i i'), r)

/-- For a valid door facet `(σ, r)` not on the top boundary `F_{d+1}`, `facetPartner` gives
a distinct valid door facet whose partner is `(σ, r)` again. -/
private lemma facetPartner_spec {d N : ℕ} (hN : 0 < N)
    {χ : (Fin (d + 1) → ℕ) → Fin (d + 2)} (hSp : IsSperner (d + 1) N χ)
    {σ : RawSimplex (d + 1) N} {r : Fin (d + 2)}
    (hval : ValidSimplex (d + 1) N σ) (hdoor : IsDoor χ σ r) (hnotTop : ¬ isTopBoundary σ r) :
    let p := facetPartner σ r
    ValidSimplex (d + 1) N p.1 ∧ IsDoor χ p.1 p.2 ∧ ¬ isTopBoundary p.1 p.2 ∧
      facetPartner p.1 p.2 = (σ, r) ∧ p ≠ (σ, r) := by
  by_cases h0 : r.1 = 0
  · -- Case r = 0: shift base vertex forward at j₀ = σ.2 0 and rotate permutation left.
    have hr0 : r = 0 := Fin.ext h0
    subst hr0
    let j₀ := σ.2 0
    have hltN : (σ.1 j₀).1 + 2 ≤ N := by
      have hle : (σ.1 j₀).1 + 1 ≤ N := validSimplex_base_lt hval j₀
      by_contra hge
      push Not at hge
      have heqN : (σ.1 j₀).1 + 1 = N := by omega
      have hjlast : j₀ = Fin.last d := by
        by_contra hne
        have hlt : j₀ < Fin.last d := lt_of_le_of_ne (Fin.le_last j₀) hne
        have hmono : (σ.1 j₀).1 ≤ (σ.1 (Fin.last d)).1 :=
          validSimplex_base_mono hval (le_of_lt hlt)
        have hstrict : (σ.1 j₀).1 < (σ.1 (Fin.last d)).1 := by
          rcases lt_or_eq_of_le hmono with h | heq
          · exact h
          · have hord := validSimplex_order_of_eq hval hlt heq
            have h0v : (σ.2.symm j₀).1 = 0 := by simp [j₀]
            omega
        have htop := validSimplex_base_lt hval (Fin.last d)
        omega
      exact hnotTop ⟨rfl, hjlast, hjlast ▸ heqN⟩
    have hltN1 : (σ.1 j₀).1 + 1 < N + 1 := by omega
    let a' : Fin (d + 1) → Fin (N + 1) := Function.update σ.1 j₀ ⟨(σ.1 j₀).1 + 1, hltN1⟩
    let π' : Equiv.Perm (Fin (d + 1)) := σ.2 * cycleLeft d
    let σ' : RawSimplex (d + 1) N := (a', π')
    have hpEq : facetPartner σ 0 = (σ', Fin.last (d + 1)) := by
      simp [facetPartner, j₀, hltN1, σ', a', π']
    -- Vertex correspondence: vert σ' k = vert σ k.succ for all k : Fin (d + 1).
    have hvert : ∀ k : Fin (d + 1), vert σ' k.castSucc = vert σ k.succ := by
      intro k
      funext j
      unfold vert
      have hsymm : π'.symm j = (cycleLeft d).symm (σ.2.symm j) := by
        simp [π', Equiv.Perm.mul_def]
      rw [hsymm, cycleLeft_symm_val]
      by_cases hj : j = j₀
      · subst hj
        have h0v : (σ.2.symm j₀).1 = 0 := by simp [j₀]
        have hk : ¬ (d < k.1) := by omega
        simp [σ', a', h0v, hk]
      · have ha' : (a' j).1 = (σ.1 j).1 := by simp [a', hj]
        have hpos : 0 < (σ.2.symm j).1 := by
          have hne : σ.2.symm j ≠ 0 := by
            intro h
            apply hj
            have := congrArg σ.2 h
            simpa [j₀] using this
          exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        change (a' j).1 + (if (if 0 < (σ.2.symm j).1 then (σ.2.symm j).1 - 1 else d) < k.1 then 1 else 0) =
          (σ.1 j).1 + (if (σ.2.symm j).1 < k.1 + 1 then 1 else 0)
        rw [ha', if_pos hpos]
        congr 1
        have hiff : (σ.2.symm j).1 - 1 < k.1 ↔ (σ.2.symm j).1 < k.1 + 1 := by omega
        simp [hiff]
    have hval' : ValidSimplex (d + 1) N σ' := by
      intro k
      refine Fin.lastCases ?_ (fun k' => ?_) k
      · -- Top vertex of σ' is vert σ (last) + e_{j₀}
        have htopEq : ∀ j : Fin (d + 1),
            vert σ' (Fin.last (d + 1)) j = (σ.1 j).1 + 1 + if j = j₀ then 1 else 0 := by
          intro j
          unfold vert
          have hlt : (π'.symm j).1 < (Fin.last (d + 1)).1 := (π'.symm j).2
          rw [if_pos hlt]
          by_cases hj : j = j₀
          · subst hj; simp [σ', a']
          · simp [σ', a', hj]
        refine ⟨fun j₁ j₂ hj => ?_, fun j => ?_⟩
        · rw [htopEq j₁, htopEq j₂]
          by_cases h1 : j₁ = j₀ <;> by_cases h2 : j₂ = j₀
          · subst h1; subst h2; exact le_rfl
          · subst h1
            have hlt : j₀ < j₂ := lt_of_le_of_ne hj (Ne.symm h2)
            have hmono := validSimplex_base_mono hval hj
            have hstrict : (σ.1 j₀).1 < (σ.1 j₂).1 := by
              rcases lt_or_eq_of_le hmono with h | heq
              · exact h
              · have hord := validSimplex_order_of_eq hval hlt heq
                have h0v : (σ.2.symm j₀).1 = 0 := by simp [j₀]
                omega
            simp only [↓reduceIte, h2, add_zero]
            omega
          · have hmono := validSimplex_base_mono hval hj
            rw [if_neg h1, if_pos h2]
            omega
          · have hmono := validSimplex_base_mono hval hj
            rw [if_neg h1, if_neg h2]
            omega
        · rw [htopEq j]
          by_cases hj : j = j₀
          · subst hj; simp only [↓reduceIte]; omega
          · simp only [hj, ↓reduceIte, add_zero]; exact validSimplex_base_lt hval j
      · rw [hvert k']
        exact hval k'.succ
    have hdoor' : IsDoor χ σ' (Fin.last (d + 1)) := by
      intro c
      rcases hdoor c with ⟨k, hkne, hk⟩
      have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
      let k' : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
      have hkEq : k'.succ = k := by ext; simp [k']; omega
      refine ⟨k'.castSucc, Fin.castSucc_ne_last k', ?_⟩
      rw [hvert k', hkEq, hk]
    have hnotTop' : ¬ isTopBoundary σ' (Fin.last (d + 1)) := by
      rintro ⟨hEq, _, _⟩
      exact Fin.castSucc_ne_last (0 : Fin (d + 1)) hEq.symm
    have hinv : facetPartner σ' (Fin.last (d + 1)) = (σ, 0) := by
      have hne0 : (Fin.last (d + 1)).1 ≠ 0 := Nat.succ_ne_zero d
      have hlastVal : (Fin.last (d + 1)).1 = d + 1 := rfl
      have hπL : π' (Fin.last d) = j₀ := by
        simp only [π', Equiv.Perm.mul_apply, j₀]
        congr 1
        ext
        rw [cycleLeft_val]
        simp
      have hpos : 0 < (a' (π' (Fin.last d))).1 := by
        rw [hπL]
        simp [a']
      unfold facetPartner
      dsimp only [σ']
      rw [dif_neg hne0, dif_pos hlastVal, dif_pos hpos]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · funext j
        ext
        dsimp only [Function.update]
        split_ifs with hj
        · subst hj
          simp [hπL, a']
        · have hjne : j ≠ j₀ := fun h => hj (h.trans hπL.symm)
          simp [a', hjne]
      · exact Equiv.ext fun i => by simp [π']
    have hneSelf : (σ', Fin.last (d + 1)) ≠ (σ, 0) := by
      intro h
      have h2 := congrArg Prod.snd h
      exact Fin.castSucc_ne_last (0 : Fin (d + 1)) h2.symm
    rw [hpEq]
    exact ⟨hval', hdoor', hnotTop', hinv, hneSelf⟩
  · by_cases hlast : r.1 = d + 1
    · -- Case r = last: symmetric inverse of r = 0.
      have hrL : r = Fin.last (d + 1) := Fin.ext hlast
      subst hrL
      let jL := σ.2 (Fin.last d)
      have hpos : 0 < (σ.1 jL).1 := by
        by_contra hle0
        have hzero : (σ.1 jL).1 = 0 := by omega
        -- Show jL = 0, else a 0 < a jL = 0.
        have hj0 : jL = 0 := by
          by_contra hne
          have hlt : (0 : Fin (d + 1)) < jL :=
            lt_of_le_of_ne (Fin.zero_le jL) (Ne.symm hne)
          have hmono := validSimplex_base_mono hval (le_of_lt hlt)
          have heq0 : (σ.1 0).1 = (σ.1 jL).1 := by omega
          have hord := validSimplex_order_of_eq hval hlt heq0
          have hLv : (σ.2.symm jL).1 = d := by simp [jL]
          have h0lt : (σ.2.symm 0).1 < d + 1 := (σ.2.symm 0).2
          omega
        -- Then every vertex k ≠ last has vert σ k 0 = 0, so bary _ 0 = 0, contradicting hdoor 0.
        rcases hdoor 0 with ⟨k, hkne, hkcol⟩
        have hvalk : ValidVertex (d + 1) N (vert σ k) := hval k
        have hvk0 : vert σ k 0 = 0 := by
          unfold vert
          have hsym0 : (σ.2.symm 0).1 = d := by rw [← hj0]; simp [jL]
          have hklt : k.1 < d + 1 := lt_of_le_of_ne (Nat.le_of_lt_succ k.2)
            (fun h => hkne (Fin.ext h))
          have hnot : ¬ (d < k.1) := by omega
          have ha0 : (σ.1 0).1 = 0 := hj0 ▸ hzero
          simp [hsym0, hnot, ha0]
        have hb0 : bary (d + 1) N (vert σ k) 0 = 0 :=
          bary_zero_of_fst_zero (vert σ k) (Nat.succ_pos d) hvk0
        exact hSp (vert σ k) hvalk 0 hb0 hkcol
      let a' : Fin (d + 1) → Fin (N + 1) :=
        Function.update σ.1 jL ⟨(σ.1 jL).1 - 1, by omega⟩
      let π' : Equiv.Perm (Fin (d + 1)) := σ.2 * (cycleLeft d).symm
      let σ' : RawSimplex (d + 1) N := (a', π')
      have hpEq : facetPartner σ (Fin.last (d + 1)) = (σ', 0) := by
        simp [facetPartner, jL, hpos, σ', a', π']
      have hvert : ∀ k : Fin (d + 1), vert σ' k.succ = vert σ k.castSucc := by
        intro k
        funext j
        unfold vert
        have hsymm : π'.symm j = cycleLeft d (σ.2.symm j) := by
          simp [π', Equiv.Perm.mul_def]
        rw [hsymm, cycleLeft_val]
        by_cases hj : j = jL
        · subst hj
          have hLv : (σ.2.symm jL).1 = d := by simp [jL]
          have hnot2 : ¬ (d < k.1) := by omega
          simp [σ', a', hLv, hnot2]
          omega
        · have ha' : (a' j).1 = (σ.1 j).1 := by simp [a', hj]
          have hlt : (σ.2.symm j).1 + 1 < d + 1 := by
            have hne : σ.2.symm j ≠ Fin.last d := by
              intro h
              apply hj
              have := congrArg σ.2 h
              simpa [jL] using this
            have hlt' : (σ.2.symm j).1 < d :=
              lt_of_le_of_ne (Nat.le_of_lt_succ (σ.2.symm j).2) (fun h => hne (Fin.ext h))
            omega
          change (a' j).1 + (if (if (σ.2.symm j).1 + 1 < d + 1 then (σ.2.symm j).1 + 1 else 0) < k.1 + 1 then 1 else 0) =
            (σ.1 j).1 + (if (σ.2.symm j).1 < k.1 then 1 else 0)
          rw [ha', if_pos hlt]
          congr 1
          have hiff : (σ.2.symm j).1 + 1 < k.1 + 1 ↔ (σ.2.symm j).1 < k.1 := by omega
          simp [hiff]
      have hval' : ValidSimplex (d + 1) N σ' := by
        intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · -- Bottom vertex of σ' is a' = a - e_{jL}
          have hbotEq : ∀ j : Fin (d + 1), vert σ' 0 j = (a' j).1 := by
            intro j; simp [vert, σ']
          refine ⟨fun j₁ j₂ hj => ?_, fun j => ?_⟩
          · rw [hbotEq j₁, hbotEq j₂]
            by_cases h1 : j₁ = jL <;> by_cases h2 : j₂ = jL
            · subst h1; subst h2; exact le_rfl
            · subst h1
              have hmono := validSimplex_base_mono hval hj
              simp only [a', Function.update_self, Function.update_of_ne h2]
              omega
            · subst h2
              have hlt : j₁ < jL := lt_of_le_of_ne hj h1
              have hmono := validSimplex_base_mono hval hj
              have hstrict : (σ.1 j₁).1 < (σ.1 jL).1 := by
                rcases lt_or_eq_of_le hmono with h | heq
                · exact h
                · have hord := validSimplex_order_of_eq hval hlt heq
                  have hLv : (σ.2.symm jL).1 = d := by simp [jL]
                  have h1lt : (σ.2.symm j₁).1 < d + 1 := (σ.2.symm j₁).2
                  omega
              simp only [a', Function.update_self, Function.update_of_ne h1]
              omega
            · simp only [a', Function.update_of_ne h1, Function.update_of_ne h2]
              exact validSimplex_base_mono hval hj
          · rw [hbotEq j]
            by_cases hj : j = jL
            · subst hj
              have hle := validSimplex_base_lt hval jL
              simp only [a', Function.update_self]; omega
            · have hle := validSimplex_base_lt hval j
              simp only [a', Function.update_of_ne hj]; omega
        · rw [hvert k']
          exact hval k'.castSucc
      have hdoor' : IsDoor χ σ' 0 := by
        intro c
        rcases hdoor c with ⟨k, hkne, hk⟩
        have hklt : k.1 < d + 1 :=
          lt_of_le_of_ne (Nat.le_of_lt_succ k.2) (fun h => hkne (Fin.ext h))
        let k' : Fin (d + 1) := ⟨k.1, hklt⟩
        have hkEq : k'.castSucc = k := Fin.ext rfl
        refine ⟨k'.succ, Fin.succ_ne_zero k', ?_⟩
        rw [hvert k', hkEq, hk]
      have hnotTop' : ¬ isTopBoundary σ' 0 := by
        rintro ⟨_, hπ0, haL⟩
        have hπ0' : π' 0 = jL := by
          simp only [π', Equiv.Perm.mul_apply, jL]
          congr 1
        have hjEq : jL = Fin.last d := hπ0'.symm.trans hπ0
        have haEq : (a' (Fin.last d)).1 = (σ.1 (Fin.last d)).1 - 1 := by
          rw [← hjEq]; simp [a']
        have hlt := validSimplex_base_lt hval (Fin.last d)
        have hposL : 0 < (σ.1 (Fin.last d)).1 := hjEq ▸ hpos
        change (a' (Fin.last d)).1 + 1 = N at haL
        omega
      have hinv : facetPartner σ' 0 = (σ, Fin.last (d + 1)) := by
        have hπ0' : π' 0 = jL := by
          simp only [π', Equiv.Perm.mul_apply, jL]
          congr 1
        have hltN1 : (a' (π' 0)).1 + 1 < N + 1 := by
          rw [hπ0']
          have hle := validSimplex_base_lt hval jL
          simp only [a', Function.update_self]
          omega
        have h0val : (0 : Fin (d + 2)).1 = 0 := Fin.val_zero _
        unfold facetPartner
        dsimp only [σ']
        rw [dif_pos h0val, dif_pos hltN1]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · funext j
          ext
          dsimp only [Function.update]
          split_ifs with hj
          · subst hj
            simp only [hπ0', a', Function.update_self]
            omega
          · have hjne : j ≠ jL := fun h => hj (h.trans hπ0'.symm)
            simp [a', hjne]
        · exact Equiv.ext fun i => by simp [π']
      have hneSelf : (σ', 0) ≠ (σ, Fin.last (d + 1)) := by
        intro h
        have h2 := congrArg Prod.snd h
        exact Fin.castSucc_ne_last (0 : Fin (d + 1)) h2
      rw [hpEq]
      exact ⟨hval', hdoor', hnotTop', hinv, hneSelf⟩
    · -- Case 0 < r.1 < d + 1: swap π(r - 1) and π(r).
      let i : Fin (d + 1) := ⟨r.1 - 1, by omega⟩
      let i' : Fin (d + 1) := ⟨r.1, by omega⟩
      have hii' : i ≠ i' := by
        intro h
        have := congrArg Fin.val h
        simp only [i, i'] at this
        omega
      let π' : Equiv.Perm (Fin (d + 1)) := σ.2 * Equiv.swap i i'
      let σ' : RawSimplex (d + 1) N := (σ.1, π')
      have hpEq : facetPartner σ r = (σ', r) := by
        simp [facetPartner, h0, hlast, σ', π', i, i']
      have hvert : ∀ k : Fin (d + 2), k ≠ r → vert σ' k = vert σ k := by
        intro k hkr
        funext j
        unfold vert
        have hsymm : π'.symm j = Equiv.swap i i' (σ.2.symm j) := by
          simp [π', Equiv.Perm.mul_def]
        rw [hsymm]
        congr 1
        have hiff : (Equiv.swap i i' (σ.2.symm j)).1 < k.1 ↔ (σ.2.symm j).1 < k.1 := by
          by_cases h1 : σ.2.symm j = i
          · rw [h1, Equiv.swap_apply_left]
            have : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
            simp only [i, i']; omega
          · by_cases h2 : σ.2.symm j = i'
            · rw [h2, Equiv.swap_apply_right]
              have : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
              simp only [i, i']; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [hiff]
      -- Prove ValidSimplex (d + 1) N σ' by contradiction using the Sperner condition.
      have hval' : ValidSimplex (d + 1) N σ' := by
        intro k
        by_cases hkr : k = r
        · rw [hkr]
          refine ⟨?_, fun j => ?_⟩
          · -- Monotonicity of vert σ' r:
            intro j₁ j₂ hj
            by_contra hgt
            push Not at hgt
            have hltj : j₁ < j₂ := lt_of_le_of_ne hj (fun he => by subst he; omega)
            let rprev : Fin (d + 2) := ⟨r.1 - 1, by omega⟩
            let rnext : Fin (d + 2) := ⟨r.1 + 1, by omega⟩
            -- Compare vert σ' r with vert σ rprev and vert σ rnext.
            have hrpos : 0 < r.1 := Nat.pos_of_ne_zero h0
            have hstep : ∀ j : Fin (d + 1),
                vert σ' r j = vert σ rprev j + (if j = σ.2 i' then 1 else 0) := by
              intro j
              unfold vert
              have hsymm : π'.symm j = Equiv.swap i i' (σ.2.symm j) := by
                simp [π', Equiv.Perm.mul_def]
              dsimp only [σ']
              rw [hsymm]
              by_cases hj' : j = σ.2 i'
              · subst hj'
                simp only [Equiv.symm_apply_apply, Equiv.swap_apply_right, ↓reduceIte]
                have h1 : i.1 < r.1 := by show r.1 - 1 < r.1; omega
                have h2 : ¬ (i'.1 < rprev.1) := by show ¬ (r.1 < r.1 - 1); omega
                simp [h1, h2]
              · have hne2 : σ.2.symm j ≠ i' := fun h => hj' (by rw [← h, Equiv.apply_symm_apply])
                by_cases hj1 : σ.2.symm j = i
                · rw [hj1, Equiv.swap_apply_left]
                  have h1 : ¬ (i'.1 < r.1) := by show ¬ (r.1 < r.1); omega
                  have h2 : ¬ (i.1 < rprev.1) := by show ¬ (r.1 - 1 < r.1 - 1); omega
                  simp [hj', h1, h2]
                · rw [Equiv.swap_apply_of_ne_of_ne hj1 hne2]
                  have hiff : (σ.2.symm j).1 < r.1 ↔ (σ.2.symm j).1 < rprev.1 := by
                    have hne1 : (σ.2.symm j).1 ≠ r.1 - 1 := fun h => hj1 (Fin.ext h)
                    simp only [rprev]; omega
                  simp [hj', hiff]
            have hstepNext : ∀ j : Fin (d + 1),
                vert σ rnext j = vert σ rprev j + (if j = σ.2 i then 1 else 0) +
                  (if j = σ.2 i' then 1 else 0) := by
              intro j
              unfold vert
              by_cases hj1 : j = σ.2 i
              · subst hj1
                have hne : σ.2 i ≠ σ.2 i' := fun h => hii' (σ.2.injective h)
                simp only [Equiv.symm_apply_apply, ↓reduceIte, hne, add_zero]
                have h1 : i.1 < rnext.1 := by show r.1 - 1 < r.1 + 1; omega
                have h2 : ¬ (i.1 < rprev.1) := by show ¬ (r.1 - 1 < r.1 - 1); omega
                simp [h1, h2]
              · by_cases hj2 : j = σ.2 i'
                · subst hj2
                  simp only [Equiv.symm_apply_apply, hj1, ↓reduceIte, add_zero]
                  have h1 : i'.1 < rnext.1 := by show r.1 < r.1 + 1; omega
                  have h2 : ¬ (i'.1 < rprev.1) := by show ¬ (r.1 < r.1 - 1); omega
                  simp [h1, h2]
                · have hne1 : σ.2.symm j ≠ i := fun h => hj1 (by rw [← h, Equiv.apply_symm_apply])
                  have hne2 : σ.2.symm j ≠ i' := fun h => hj2 (by rw [← h, Equiv.apply_symm_apply])
                  have hiff : (σ.2.symm j).1 < rnext.1 ↔ (σ.2.symm j).1 < rprev.1 := by
                    have h1 : (σ.2.symm j).1 ≠ r.1 - 1 := fun h => hne1 (Fin.ext h)
                    have h2 : (σ.2.symm j).1 ≠ r.1 := fun h => hne2 (Fin.ext h)
                    simp only [rnext, rprev]; omega
                  simp [hj1, hj2, hiff]
            have hprevMono := (hval rprev).1 j₁ j₂ hj
            have hnextMono := (hval rnext).1 j₁ j₂ hj
            rw [hstep j₁, hstep j₂] at hgt
            rw [hstepNext j₁, hstepNext j₂] at hnextMono
            have hj1Eq : j₁ = σ.2 i' := by
              by_contra h
              rw [if_neg h] at hgt
              split_ifs at hgt <;> omega
            have hprevEq : vert σ rprev j₁ = vert σ rprev j₂ := by
              have hne2 : j₂ ≠ σ.2 i' := fun h => ne_of_lt hltj (hj1Eq.trans h.symm)
              rw [if_pos hj1Eq, if_neg hne2] at hgt
              omega
            -- Consider j₁ and j₁ + 1 ≤ j₂.
            have hj1succ : j₁.1 + 1 < d + 1 := by omega
            let j₁' : Fin (d + 1) := ⟨j₁.1 + 1, hj1succ⟩
            have hj1'le : j₁' ≤ j₂ := by show j₁.1 + 1 ≤ j₂.1; omega
            have hprevEq' : vert σ rprev j₁ = vert σ rprev j₁' := by
              have h1 := (hval rprev).1 j₁ j₁' (by show j₁.1 ≤ j₁.1 + 1; omega)
              have h2 := (hval rprev).1 j₁' j₂ hj1'le
              omega
            have hj1'Eq : j₁' = σ.2 i := by
              have hnext1 := (hval rnext).1 j₁ j₁' (by show j₁.1 ≤ j₁.1 + 1; omega)
              rw [hstepNext j₁, hstepNext j₁'] at hnext1
              have hne1 : j₁ ≠ σ.2 i := fun h => hii' (σ.2.injective (h.symm.trans hj1Eq))
              have hne2 : j₁' ≠ σ.2 i' := fun h => by
                have := congrArg Fin.val (h.trans hj1Eq.symm)
                simp [j₁'] at this
              rw [if_neg hne1, if_pos hj1Eq, if_neg hne2] at hnext1
              by_contra h
              rw [if_neg h] at hnext1
              omega
            -- Now for EVERY k ≠ r, vert σ k j₁ = vert σ k j₁'!
            have hEqAll : ∀ k : Fin (d + 2), k ≠ r → vert σ k j₁ = vert σ k j₁' := by
              intro k hkr
              have hbaseEq : (σ.1 j₁).1 = (σ.1 j₁').1 := by
                unfold vert at hprevEq'
                have h1 : ¬ ((σ.2.symm j₁).1 < rprev.1) := by
                  rw [hj1Eq, Equiv.symm_apply_apply]; show ¬ (r.1 < r.1 - 1); omega
                have h2 : ¬ ((σ.2.symm j₁').1 < rprev.1) := by
                  rw [hj1'Eq, Equiv.symm_apply_apply]; show ¬ (r.1 - 1 < r.1 - 1); omega
                simpa [h1, h2] using hprevEq'
              unfold vert
              rw [hbaseEq, hj1Eq, hj1'Eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              have hiff : i'.1 < k.1 ↔ i.1 < k.1 := by
                have hne : k.1 ≠ r.1 := fun h => hkr (Fin.ext h)
                simp only [i, i']; omega
              simp [hiff]
            -- So bary (vert σ k) ⟨j₁.1 + 1, _⟩ = 0 for every k ≠ r, contradicting hdoor!
            let c : Fin (d + 1) := ⟨j₁.1 + 1, hj1succ⟩
            rcases hdoor c with ⟨k, hkr, hkcol⟩
            have hb0 : bary (d + 1) N (vert σ k) c.castSucc = 0 :=
              bary_zero_of_eq (vert σ k) hj1succ (hEqAll k hkr)
            exact hSp (vert σ k) (hval k) c.castSucc hb0 hkcol
          · -- Upper bound ≤ N for vert σ' r j
            have hle := validSimplex_base_lt hval j
            unfold vert
            split_ifs <;> omega
        · rw [hvert k hkr]
          exact hval k
      have hdoor' : IsDoor χ σ' r := by
        intro c
        rcases hdoor c with ⟨k, hkr, hk⟩
        exact ⟨k, hkr, by rw [hvert k hkr, hk]⟩
      have hnotTop' : ¬ isTopBoundary σ' r := by
        rintro ⟨hr0, _, _⟩
        exact h0 (congrArg Fin.val hr0)
      have hinv : facetPartner σ' r = (σ, r) := by
        simp only [facetPartner, h0, hlast, ↓reduceDIte, σ', π', i, i']
        refine Prod.ext (Prod.ext rfl ?_) rfl
        rw [mul_assoc, Equiv.swap_mul_self, mul_one]
      have hneSelf : (σ', r) ≠ (σ, r) := by
        intro h
        have hπ : π' = σ.2 := congrArg (fun p => p.1.2) h
        have hsw : Equiv.swap i i' = 1 := mul_left_cancel (a := σ.2) (by simpa [π'] using hπ)
        have h1 : Equiv.swap i i' i = i := by rw [hsw]; rfl
        rw [Equiv.swap_apply_left] at h1
        exact hii' h1.symm
      rw [hpEq]
      exact ⟨hval', hdoor', hnotTop', hinv, hneSelf⟩

/-- Lift a permutation on `Fin d` to `Fin (d + 1)` by sending `0 ↦ last d` and `i + 1 ↦ (ρ i).castSucc`. -/
private def liftPerm {d : ℕ} (ρ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun := Fin.cases (Fin.last d) (fun i => (ρ i).castSucc)
  invFun := Fin.lastCases 0 (fun j => (ρ.symm j).succ)
  left_inv i := by
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp
    · simp
  right_inv j := by
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp
    · simp

private lemma liftPerm_symm_last {d : ℕ} (ρ : Equiv.Perm (Fin d)) :
    (liftPerm ρ).symm (Fin.last d) = 0 := by
  simp [liftPerm]

private lemma liftPerm_symm_castSucc {d : ℕ} (ρ : Equiv.Perm (Fin d)) (j : Fin d) :
    (liftPerm ρ).symm j.castSucc = (ρ.symm j).succ := by
  simp [liftPerm]

/-- **Sperner's Lemma** for Kuhn's triangulation of the `m`-simplex:
every Sperner coloring has an odd number of panchromatic valid Kuhn simplices. -/
private lemma sperner_odd (m N : ℕ) (hN : 0 < N)
    (χ : (Fin m → ℕ) → Fin (m + 1)) (hSp : IsSperner m N χ) :
    Odd (Finset.univ.filter (fun σ : RawSimplex m N =>
      ValidSimplex m N σ ∧ IsPanchromatic χ σ)).card := by
  induction m with
  | zero =>
    let σ₀ : RawSimplex 0 N := (Fin.elim0, 1)
    have hEq : Finset.univ.filter (fun σ : RawSimplex 0 N =>
        ValidSimplex 0 N σ ∧ IsPanchromatic χ σ) = {σ₀} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _
        refine Prod.ext (funext fun i => Fin.elim0 i) (Equiv.ext fun i => Fin.elim0 i)
      · rintro rfl
        refine ⟨fun _ => ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun c => ⟨0, ?_⟩⟩
        exact Fin.ext (by omega)
    rw [hEq, Finset.card_singleton]
    exact odd_one
  | succ d ih =>
    -- Sum door counts over all valid (d + 1)-simplices.
    let V := Finset.univ.filter (fun σ : RawSimplex (d + 1) N => ValidSimplex (d + 1) N σ)
    let Pan := Finset.univ.filter (fun σ : RawSimplex (d + 1) N =>
      ValidSimplex (d + 1) N σ ∧ IsPanchromatic χ σ)
    let Doors := (V ×ˢ (Finset.univ : Finset (Fin (d + 2)))).filter
      (fun p => IsDoor χ p.1 p.2)
    have hDoorsCard : Doors.card =
        ∑ σ ∈ V, (Finset.univ.filter (fun r : Fin (d + 2) => IsDoor χ σ r)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1
      ext σ
      rw [Finset.card_filter]
    have hMod1 : Doors.card % 2 = Pan.card % 2 := by
      rw [hDoorsCard, Finset.sum_nat_mod]
      have hcongr : ∑ σ ∈ V, (Finset.univ.filter (fun r : Fin (d + 2) => IsDoor χ σ r)).card % 2 =
          Pan.card := by
        simp_rw [door_count_parity χ]
        rw [← Finset.card_filter]
        congr 1
        ext σ
        simp [V, Pan]
      rw [hcongr]
    -- Split Doors into TopDoors (on F_{d+1}) and IntDoors (paired by facetPartner).
    let TopDoors := Doors.filter (fun p => isTopBoundary p.1 p.2)
    let IntDoors := Doors.filter (fun p => ¬ isTopBoundary p.1 p.2)
    have hSplit : Doors.card = TopDoors.card + IntDoors.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext p
        simp only [TopDoors, IntDoors, Finset.mem_union, Finset.mem_filter]
        tauto
      · rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hp1).2
    -- IntDoors has even cardinality via facetPartner!
    have hIntEven : Even IntDoors.card := by
      refine even_card_of_invol IntDoors (fun p => facetPartner p.1 p.2) ?_ ?_ ?_
      · intro p hp
        have hpD := (Finset.mem_filter.mp hp).1
        have hpNot := (Finset.mem_filter.mp hp).2
        have hval := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpD).1).1).2
        have hdoor := (Finset.mem_filter.mp hpD).2
        have hspec := facetPartner_spec hN hSp hval hdoor hpNot
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩,
            Finset.mem_univ _⟩, hspec.2.1⟩, hspec.2.2.1⟩
      · intro p hp
        have hpD := (Finset.mem_filter.mp hp).1
        have hpNot := (Finset.mem_filter.mp hp).2
        have hval := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpD).1).1).2
        have hdoor := (Finset.mem_filter.mp hpD).2
        exact (facetPartner_spec hN hSp hval hdoor hpNot).2.2.2.1
      · intro p hp
        have hpD := (Finset.mem_filter.mp hp).1
        have hpNot := (Finset.mem_filter.mp hp).2
        have hval := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpD).1).1).2
        have hdoor := (Finset.mem_filter.mp hpD).2
        exact (facetPartner_spec hN hSp hval hdoor hpNot).2.2.2.2
    -- Biject TopDoors with panchromatic d-simplices under the restricted Sperner coloring χ₀.
    let liftVert (a : Fin d → ℕ) : Fin (d + 1) → ℕ :=
      Fin.snoc a N
    have hliftValid : ∀ a : Fin d → ℕ, ValidVertex d N a → ValidVertex (d + 1) N (liftVert a) := by
      intro a ha
      refine ⟨fun i j hij => ?_, fun i => ?_⟩
      · revert hij
        refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
        · dsimp only [liftVert]
          rw [Fin.snoc_last]
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · rw [Fin.snoc_last]
          · rw [Fin.snoc_castSucc]; exact ha.2 i'
        · have hilt : i.1 < d := lt_of_le_of_lt hij j'.2
          let i' : Fin d := ⟨i.1, hilt⟩
          have hiEq : i = i'.castSucc := Fin.ext rfl
          dsimp only [liftVert]
          rw [hiEq, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact ha.1 i' j' (by show i'.1 ≤ j'.1; exact hij)
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · dsimp only [liftVert]; rw [Fin.snoc_last]
        · dsimp only [liftVert]; rw [Fin.snoc_castSucc]; exact ha.2 i'
    have hliftBary : ∀ (a : Fin d → ℕ) (i : Fin (d + 1)),
        bary (d + 1) N (liftVert a) i.castSucc = bary d N a i := by
      intro a i
      unfold bary
      have h1 : extCoord (d + 1) N (liftVert a) (i.1 + 1) = extCoord d N a (i.1 + 1) := by
        by_cases hi : i.1 < d
        · rw [extCoord_succ_of_lt (liftVert a) (by omega : i.1 < d + 1),
            extCoord_succ_of_lt a hi]
          have hcast : (⟨i.1, by omega⟩ : Fin (d + 1)) = (⟨i.1, hi⟩ : Fin d).castSucc := rfl
          dsimp only [liftVert]
          rw [hcast, Fin.snoc_castSucc]
        · have hid : i.1 = d := by omega
          rw [hid, extCoord_top d N a, extCoord_succ_of_lt (liftVert a) (Nat.lt_succ_self d)]
          have hlast : (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d := rfl
          dsimp only [liftVert]
          rw [hlast, Fin.snoc_last]
      have h2 : extCoord (d + 1) N (liftVert a) i.1 = extCoord d N a i.1 := by
        by_cases h0 : i.1 = 0
        · rw [h0, extCoord_zero, extCoord_zero]
        · have hi1 : i.1 - 1 < d := by omega
          have heq : i.1 = (i.1 - 1) + 1 := by omega
          rw [heq, extCoord_succ_of_lt (liftVert a) (by omega : i.1 - 1 < d + 1),
            extCoord_succ_of_lt a hi1]
          have hcast : (⟨i.1 - 1, by omega⟩ : Fin (d + 1)) = (⟨i.1 - 1, hi1⟩ : Fin d).castSucc := rfl
          dsimp only [liftVert]
          rw [hcast, Fin.snoc_castSucc]
      rw [Fin.val_castSucc, h1, h2]
    have hliftNotLast : ∀ a : Fin d → ℕ, ValidVertex d N a →
        χ (liftVert a) ≠ Fin.last (d + 1) := by
      intro a ha
      apply hSp (liftVert a) (hliftValid a ha) (Fin.last (d + 1))
      apply bary_zero_of_last_eq (liftVert a) (Nat.succ_pos d)
      have hlast : (⟨d + 1 - 1, by omega⟩ : Fin (d + 1)) = Fin.last d := rfl
      dsimp only [liftVert]
      rw [hlast, Fin.snoc_last]
    let χ₀ : (Fin d → ℕ) → Fin (d + 1) := fun a =>
      if h : (χ (liftVert a)).1 < d + 1 then ⟨(χ (liftVert a)).1, h⟩ else ⟨0, Nat.succ_pos d⟩
    have hχ₀_cast : ∀ a : Fin d → ℕ, ValidVertex d N a →
        (χ₀ a).castSucc = χ (liftVert a) := by
      intro a ha
      have hne := hliftNotLast a ha
      have hlt : (χ (liftVert a)).1 < d + 1 :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (χ (liftVert a)).2) (fun h => hne (Fin.ext h))
      dsimp only [χ₀]
      rw [dif_pos hlt]
      exact Fin.ext rfl
    have hSp₀ : IsSperner d N χ₀ := by
      intro a ha i hb0 hcol
      have h1 : χ (liftVert a) = i.castSucc := (hχ₀_cast a ha).symm.trans (congrArg Fin.castSucc hcol)
      exact hSp (liftVert a) (hliftValid a ha) i.castSucc (by rw [hliftBary a i]; exact hb0) h1
    let Pan₀ := Finset.univ.filter (fun τ : RawSimplex d N =>
      ValidSimplex d N τ ∧ IsPanchromatic χ₀ τ)
    let liftSimp (τ : RawSimplex d N) : RawSimplex (d + 1) N :=
      (Fin.snoc τ.1 ⟨N - 1, by omega⟩, liftPerm τ.2)
    have hliftVertSimp : ∀ (τ : RawSimplex d N) (k : Fin (d + 1)),
        vert (liftSimp τ) k.succ = liftVert (vert τ k) := by
      intro τ k
      funext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · dsimp only [liftSimp, liftVert, vert]
        rw [Fin.snoc_last, liftPerm_symm_last]
        simp
        omega
      · dsimp only [liftSimp, liftVert, vert]
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, liftPerm_symm_castSucc]
        simp [vert]
    have hcardEq : Pan₀.card = TopDoors.card := by
      refine Finset.card_bij (fun τ _ => (liftSimp τ, (0 : Fin (d + 2)))) ?_ ?_ ?_
      · intro τ hτ
        have hvalτ := (Finset.mem_filter.mp hτ).2.1
        have hpanτ := (Finset.mem_filter.mp hτ).2.2
        have hvalσ : ValidSimplex (d + 1) N (liftSimp τ) := by
          intro k
          refine Fin.cases ?_ (fun k' => ?_) k
          · have h0 : ∀ j : Fin (d + 1),
                vert (liftSimp τ) 0 j = (Fin.snoc (α := fun _ => Fin (N + 1)) τ.1 ⟨N - 1, by omega⟩ j).1 := by
              intro j; simp [vert, liftSimp]
            refine ⟨fun i j hij => ?_, fun i => ?_⟩
            · rw [h0 i, h0 j]
              revert hij
              refine Fin.lastCases (fun _ => ?_) (fun j' hij => ?_) j
              · rw [Fin.snoc_last]
                refine Fin.lastCases ?_ (fun i' => ?_) i
                · rw [Fin.snoc_last]
                · rw [Fin.snoc_castSucc]
                  have hlt := validSimplex_base_lt hvalτ i'
                  change (τ.1 i').1 ≤ N - 1
                  omega
              · have hilt : i.1 < d := lt_of_le_of_lt hij j'.2
                let i' : Fin d := ⟨i.1, hilt⟩
                have hiEq : i = i'.castSucc := Fin.ext rfl
                rw [hiEq, Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact validSimplex_base_mono hvalτ (by show i'.1 ≤ j'.1; exact hij)
            · rw [h0 i]
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · rw [Fin.snoc_last]; change N - 1 ≤ N; omega
              · rw [Fin.snoc_castSucc]
                have hlt := validSimplex_base_lt hvalτ i'
                omega
          · rw [hliftVertSimp τ k']
            exact hliftValid (vert τ k') (hvalτ k')
        have hdoorσ : IsDoor χ (liftSimp τ) 0 := by
          intro c
          rcases hpanτ c with ⟨k, hk⟩
          refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
          rw [hliftVertSimp τ k, ← hχ₀_cast (vert τ k) (hvalτ k), hk]
        have htopσ : isTopBoundary (liftSimp τ) 0 := by
          refine ⟨rfl, ?_, ?_⟩
          · simp [liftSimp, liftPerm]
          · simp [liftSimp]; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalσ⟩,
            Finset.mem_univ _⟩, hdoorσ⟩, htopσ⟩
      · intro τ₁ _ τ₂ _ heq
        have hs := congrArg Prod.fst heq
        refine Prod.ext (funext fun i => ?_) (Equiv.ext fun i => ?_)
        · have ha := congrFun (congrArg Prod.fst hs) i.castSucc
          simpa [liftSimp] using ha
        · have hπ := congrFun (congrArg (fun x => (x.2 : Fin (d + 1) → Fin (d + 1))) hs) i.succ
          exact Fin.castSucc_injective d (by simpa [liftSimp, liftPerm] using hπ)
      · intro p hp
        rcases p with ⟨σ, r⟩
        have hpD := (Finset.mem_filter.mp hp).1
        have hpTop := (Finset.mem_filter.mp hp).2
        have hvalσ := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hpD).1).1).2
        have hdoorσ := (Finset.mem_filter.mp hpD).2
        rcases hpTop with ⟨rfl, hπ0, haL⟩
        -- Extract τ = (b, ρ) from σ = (a, π).
        let b : Fin d → Fin (N + 1) := fun i => σ.1 i.castSucc
        have hπSuccLt : ∀ i : Fin d, (σ.2 i.succ).1 < d := by
          intro i
          have hne : σ.2 i.succ ≠ Fin.last d := by
            rw [← hπ0]
            exact fun h => Fin.succ_ne_zero i (σ.2.injective h)
          exact lt_of_le_of_ne (Nat.le_of_lt_succ (σ.2 i.succ).2) (fun h => hne (Fin.ext h))
        have hπSymmPos : ∀ j : Fin d, 0 < (σ.2.symm j.castSucc).1 := by
          intro j
          have hne : σ.2.symm j.castSucc ≠ 0 := by
            intro h
            have h1 := congrArg σ.2 h
            rw [Equiv.apply_symm_apply, hπ0] at h1
            exact Fin.castSucc_ne_last j h1
          exact Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        let ρ : Equiv.Perm (Fin d) :=
          { toFun := fun i => ⟨(σ.2 i.succ).1, hπSuccLt i⟩
            invFun := fun j => ⟨(σ.2.symm j.castSucc).1 - 1, by
              have := hπSymmPos j; have := (σ.2.symm j.castSucc).2; omega⟩
            left_inv := fun i => by
              ext
              have hcast : (⟨(σ.2 i.succ).1, hπSuccLt i⟩ : Fin d).castSucc = σ.2 i.succ :=
                Fin.ext rfl
              simp [hcast]
            right_inv := fun j => by
              ext
              have hpos := hπSymmPos j
              have hsucc : (⟨(σ.2.symm j.castSucc).1 - 1, by
                  have := (σ.2.symm j.castSucc).2; omega⟩ : Fin d).succ = σ.2.symm j.castSucc := by
                ext; simp; omega
              simp [hsucc] }
        let τ : RawSimplex d N := (b, ρ)
        have hliftEq : liftSimp τ = σ := by
          refine Prod.ext (funext fun j => ?_) (Equiv.ext fun i => ?_)
          · refine Fin.lastCases ?_ (fun j' => ?_) j
            · dsimp only [liftSimp]
              rw [Fin.snoc_last]
              apply Fin.ext
              change N - 1 = (σ.1 (Fin.last d)).1
              have haL' : (σ.1 (Fin.last d)).1 + 1 = N := haL
              omega
            · simp [liftSimp, τ, b]
          · refine Fin.cases ?_ (fun i' => ?_) i
            · simp [liftSimp, liftPerm, hπ0]
            · ext; simp [liftSimp, liftPerm, τ, ρ]
        have hvalτ : ValidSimplex d N τ := by
          intro k
          have hk := hvalσ k.succ
          rw [← hliftEq, hliftVertSimp τ k] at hk
          refine ⟨fun i j hij => ?_, fun i => ?_⟩
          · have := hk.1 i.castSucc j.castSucc hij
            simpa [liftVert] using this
          · have := hk.2 i.castSucc
            simpa [liftVert] using this
        have hpanτ : IsPanchromatic χ₀ τ := by
          intro c
          rcases hdoorσ c with ⟨k, hkne, hkcol⟩
          have hkpos : 0 < k.1 := Nat.pos_of_ne_zero (fun h => hkne (Fin.ext h))
          let k' : Fin (d + 1) := ⟨k.1 - 1, by omega⟩
          have hkEq : k'.succ = k := by ext; simp [k']; omega
          refine ⟨k', ?_⟩
          have h1 : χ (liftVert (vert τ k')) = c.castSucc := by
            rw [← hliftVertSimp τ k', hliftEq, hkEq, hkcol]
          exact Fin.castSucc_injective (d + 1) ((hχ₀_cast (vert τ k') (hvalτ k')).trans h1)
        exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalτ, hpanτ⟩,
          Prod.ext hliftEq rfl⟩
    have hTopOdd : Odd TopDoors.card := hcardEq ▸ ih χ₀ hSp₀
    rcases hTopOdd with ⟨a, ha⟩
    rcases hIntEven with ⟨b, hb⟩
    have hPanMod : Pan.card % 2 = 1 := by
      rw [← hMod1, hSplit, ha, hb]
      omega
    exact Nat.odd_iff.mpr hPanMod

/-! ### Part 3: Brouwer fixed point theorem on the standard `m`-simplex -/

/-- The standard `m`-simplex `{u : Fin (m + 1) → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1}`. -/
private def StdSimplex (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ (∑ i : Fin (m + 1), u i) = 1}

private lemma isCompact_stdSimplex (m : ℕ) : IsCompact (StdSimplex m) := by
  have hsub : StdSimplex m ⊆ Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) 1) := by
    intro u hu i _
    refine ⟨hu.1 i, ?_⟩
    have hle : u i ≤ ∑ j : Fin (m + 1), u j :=
      Finset.single_le_sum (fun j _ => hu.1 j) (Finset.mem_univ i)
    linarith [hu.2]
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hclosed : IsClosed (StdSimplex m) := by
    have h1 : IsClosed {u : Fin (m + 1) → ℝ | ∀ i, 0 ≤ u i} := by
      have : {u : Fin (m + 1) → ℝ | ∀ i, 0 ≤ u i} =
          ⋂ i : Fin (m + 1), (fun u : Fin (m + 1) → ℝ => u i) ⁻¹' Set.Ici 0 := by
        ext u; simp
      rw [this]
      exact isClosed_iInter (fun i => isClosed_Ici.preimage (continuous_apply i))
    have h2 : IsClosed {u : Fin (m + 1) → ℝ | (∑ i : Fin (m + 1), u i) = 1} :=
      isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const
    exact h1.inter h2
  exact hbox.of_isClosed_subset hclosed hsub

/-- **Brouwer's Fixed Point Theorem** on the standard `m`-simplex. -/
private lemma brouwer_simplex {m : ℕ} (Φ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hcont : ContinuousOn Φ (StdSimplex m))
    (hmaps : ∀ u ∈ StdSimplex m, Φ u ∈ StdSimplex m) :
    ∃ u ∈ StdSimplex m, Φ u = u := by
  by_contra hnofix
  push Not at hnofix
  -- For every u ∈ StdSimplex m, there is some coordinate i with Φ u i < u i.
  have hexLt : ∀ u ∈ StdSimplex m, ∃ i : Fin (m + 1), Φ u i < u i := by
    intro u hu
    by_contra hall
    push Not at hall
    have hEq : ∀ i : Fin (m + 1), Φ u i = u i := by
      have hsum : (∑ i : Fin (m + 1), (Φ u i - u i)) = 0 := by
        rw [Finset.sum_sub_distrib, (hmaps u hu).2, hu.2, sub_self]
      have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ Φ u i - u i :=
        fun i _ => sub_nonneg.mpr (hall i)
      intro i
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
      linarith
    exact hnofix u hu (funext hEq)
  -- For each N ≥ 1, Sperner's lemma yields a panchromatic Kuhn simplex of mesh ≤ 2 / N.
  let toPt (N : ℕ) (a : Fin m → ℕ) : Fin (m + 1) → ℝ :=
    fun i => (bary m N a i : ℝ) / (N : ℝ)
  have htoPtMem : ∀ (N : ℕ), 0 < N → ∀ a : Fin m → ℕ, ValidVertex m N a →
      toPt N a ∈ StdSimplex m := by
    intro N hN a ha
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos), ?_⟩
    simp only [toPt, ← Finset.sum_div, sum_bary_eq ha, div_self (ne_of_gt hNpos)]
  have hexPan : ∀ n : ℕ, ∃ w : Fin (m + 1) → (Fin (m + 1) → ℝ),
      (∀ i, w i ∈ StdSimplex m) ∧
      (∀ i, Φ (w i) i < w i i) ∧
      (∀ i j, |w i j - w 0 j| ≤ 2 / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    let N := n + 1
    have hN : 0 < N := Nat.succ_pos n
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let χ : (Fin m → ℕ) → Fin (m + 1) := fun a =>
      if ha : ValidVertex m N a then Classical.choose (hexLt (toPt N a) (htoPtMem N hN a ha))
      else 0
    have hSp : IsSperner m N χ := by
      intro a ha i hb0 hcol
      have hspec : Φ (toPt N a) (χ a) < toPt N a (χ a) := by
        have := Classical.choose_spec (hexLt (toPt N a) (htoPtMem N hN a ha))
        simpa [χ, ha] using this
      rw [hcol] at hspec
      have h0 : toPt N a i = 0 := by simp [toPt, hb0]
      have hnn : 0 ≤ Φ (toPt N a) i := (hmaps (toPt N a) (htoPtMem N hN a ha)).1 i
      linarith
    have hodd := sperner_odd m N hN χ hSp
    have hpos : 0 < (Finset.univ.filter (fun σ : RawSimplex m N =>
        ValidSimplex m N σ ∧ IsPanchromatic χ σ)).card := by
      rcases hodd with ⟨k, hk⟩; omega
    rcases Finset.card_pos.mp hpos with ⟨σ, hσ⟩
    have hvalσ := (Finset.mem_filter.mp hσ).2.1
    have hpanσ := (Finset.mem_filter.mp hσ).2.2
    let idx (i : Fin (m + 1)) : Fin (m + 1) := Classical.choose (hpanσ i)
    have hidx (i : Fin (m + 1)) : χ (vert σ (idx i)) = i := Classical.choose_spec (hpanσ i)
    let w : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun i => toPt N (vert σ (idx i))
    refine ⟨w, fun i => htoPtMem N hN _ (hvalσ (idx i)), fun i => ?_, fun i j => ?_⟩
    · have hspec : Φ (w i) (χ (vert σ (idx i))) < w i (χ (vert σ (idx i))) := by
        have := Classical.choose_spec (hexLt (w i) (htoPtMem N hN _ (hvalσ (idx i))))
        simpa [χ, hvalσ (idx i), w] using this
      rwa [hidx i] at hspec
    · -- Each coordinate of vert σ k differs from (σ.1 ·).1 by 0 or 1, so extCoord differs by ≤ 1,
      -- and bary differs by ≤ 2!
      have hextDiff : ∀ (k₁ k₂ : Fin (m + 1)) (t : ℕ),
          |(extCoord m N (vert σ k₁) t : ℝ) - (extCoord m N (vert σ k₂) t : ℝ)| ≤ 1 := by
        intro k₁ k₂ t
        unfold extCoord
        split_ifs with h0 hm
        · simp
        · unfold vert
          push_cast
          split_ifs <;> norm_num
        · simp
      have hsub : ∀ k : Fin (m + 1),
          (bary m N (vert σ k) j : ℝ) =
            (extCoord m N (vert σ k) (j.1 + 1) : ℝ) - (extCoord m N (vert σ k) j.1 : ℝ) := by
        intro k
        unfold bary
        rw [Nat.cast_sub (extCoord_mono (hvalσ k) (Nat.le_succ j.1))]
      simp only [w, toPt]
      rw [← sub_div, abs_div, abs_of_pos hNpos]
      gcongr
      rw [hsub (idx i), hsub (idx 0)]
      have htri : |((extCoord m N (vert σ (idx i)) (j.1 + 1) : ℝ) -
          (extCoord m N (vert σ (idx i)) j.1 : ℝ)) -
          ((extCoord m N (vert σ (idx 0)) (j.1 + 1) : ℝ) -
          (extCoord m N (vert σ (idx 0)) j.1 : ℝ))| ≤
          |(extCoord m N (vert σ (idx i)) (j.1 + 1) : ℝ) -
            (extCoord m N (vert σ (idx 0)) (j.1 + 1) : ℝ)| +
          |(extCoord m N (vert σ (idx i)) j.1 : ℝ) -
            (extCoord m N (vert σ (idx 0)) j.1 : ℝ)| := by
        have hrew : ((extCoord m N (vert σ (idx i)) (j.1 + 1) : ℝ) -
            (extCoord m N (vert σ (idx i)) j.1 : ℝ)) -
            ((extCoord m N (vert σ (idx 0)) (j.1 + 1) : ℝ) -
            (extCoord m N (vert σ (idx 0)) j.1 : ℝ)) =
            ((extCoord m N (vert σ (idx i)) (j.1 + 1) : ℝ) -
              (extCoord m N (vert σ (idx 0)) (j.1 + 1) : ℝ)) -
            ((extCoord m N (vert σ (idx i)) j.1 : ℝ) -
              (extCoord m N (vert σ (idx 0)) j.1 : ℝ)) := by ring
        rw [hrew]
        exact abs_sub _ _
      linarith [htri, hextDiff (idx i) (idx 0) (j.1 + 1), hextDiff (idx i) (idx 0) j.1]
  let wSeq (n : ℕ) := Classical.choose (hexPan n)
  have hwSpec (n : ℕ) := Classical.choose_spec (hexPan n)
  -- Extract a convergent subsequence of n ↦ wSeq n 0 in the compact StdSimplex m.
  rcases (isCompact_stdSimplex m).tendsto_subseq (fun n => (hwSpec n).1 0) with
    ⟨u, huMem, φ, hφMono, hφLim⟩
  -- Every coordinate i satisfies wSeq (φ k) i → u as k → ∞.
  have hlimAll : ∀ i : Fin (m + 1),
      Filter.Tendsto (fun k => wSeq (φ k) i) Filter.atTop (nhds u) := by
    intro i
    rw [tendsto_pi_nhds]
    intro j
    have h0j : Filter.Tendsto (fun k => wSeq (φ k) 0 j) Filter.atTop (nhds (u j)) :=
      (tendsto_pi_nhds.mp hφLim) j
    have hdiff0 : Filter.Tendsto (fun k => wSeq (φ k) i j - wSeq (φ k) 0 j)
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun k : ℕ => (2 : ℝ) / ((φ k + 1 : ℕ) : ℝ))
          Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun k : ℕ => ((φ k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.comp
            (Filter.tendsto_add_atTop_nat 1 |>.comp hφMono.tendsto_atTop)
        simpa using tendsto_const_nhds.div_atTop hnat
      exact squeeze_zero_norm (fun k => by
        rw [Real.norm_eq_abs]
        exact (hwSpec (φ k)).2.2 i j) hinv
    have hsum := hdiff0.add h0j
    simpa [sub_add_cancel] using hsum
  -- Passing to the limit gives Φ u i ≤ u i for all i, forcing Φ u = u.
  have hleAll : ∀ i : Fin (m + 1), Φ u i ≤ u i := by
    intro i
    have hΦlim : Filter.Tendsto (fun k => Φ (wSeq (φ k) i) i) Filter.atTop (nhds (Φ u i)) := by
      have h1 : Filter.Tendsto (fun k => Φ (wSeq (φ k) i)) Filter.atTop (nhds (Φ u)) :=
        (hcont u huMem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlimAll i)
            (Filter.Eventually.of_forall (fun k => (hwSpec (φ k)).1 i)))
      exact (tendsto_pi_nhds.mp h1) i
    have hwlim : Filter.Tendsto (fun k => wSeq (φ k) i i) Filter.atTop (nhds (u i)) :=
      (tendsto_pi_nhds.mp (hlimAll i)) i
    exact le_of_tendsto_of_tendsto hΦlim hwlim
      (Filter.Eventually.of_forall (fun k => le_of_lt ((hwSpec (φ k)).2.1 i)))
  have hEq : ∀ i : Fin (m + 1), Φ u i = u i := by
    have hsum : (∑ i : Fin (m + 1), (u i - Φ u i)) = 0 := by
      rw [Finset.sum_sub_distrib, huMem.2, (hmaps u huMem).2, sub_self]
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ u i - Φ u i :=
      fun i _ => sub_nonneg.mpr (hleAll i)
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
    linarith
  exact hnofix u huMem (funext hEq)

/-! ### Part 4: Functional analysis proof of MO 489707 -/

/-- Evaluation of any continuous linear functional is continuous on `WeakSpace ℝ E`. -/
private lemma weakEval_continuous {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) :
    Continuous (fun y : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm y)) :=
  WeakBilin.eval_continuous (topDualPairing ℝ E).flip φ

/-- Every weakly compact subset of a real Banach space is norm-bounded. -/
private lemma norm_bounded_of_weakly_compact {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    (hK : IsCompact (toWeakSpace ℝ E '' K)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖x‖ ≤ M := by
  let g : K → StrongDual ℝ (StrongDual ℝ E) := fun x => NormedSpace.inclusionInDoubleDualLi ℝ x.1
  have hpt : ∀ φ : StrongDual ℝ E, ∃ C : ℝ, ∀ x : K, ‖g x φ‖ ≤ C := by
    intro φ
    have hcont : Continuous (fun y : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm y)) :=
      weakEval_continuous φ
    have hcomp : IsCompact ((fun y : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm y)) ''
        (toWeakSpace ℝ E '' K)) := hK.image hcont
    rcases hcomp.isBounded.subset_closedBall 0 with ⟨C, hC⟩
    refine ⟨C, fun x => ?_⟩
    have hmem : φ x.1 ∈ (fun y : WeakSpace ℝ E => φ ((toWeakSpace ℝ E).symm y)) ''
        (toWeakSpace ℝ E '' K) :=
      ⟨toWeakSpace ℝ E x.1, ⟨x.1, x.2, rfl⟩, by simp⟩
    have hdist : dist (φ x.1) 0 ≤ C := Metric.mem_closedBall.mp (hC hmem)
    change ‖φ x.1‖ ≤ C
    simpa [dist_zero_right] using hdist
  rcases banach_steinhaus hpt with ⟨M, hM⟩
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have h1 : ‖g ⟨x, hx⟩‖ ≤ M := hM ⟨x, hx⟩
  have h2 : ‖g ⟨x, hx⟩‖ = ‖x‖ := (NormedSpace.inclusionInDoubleDualLi ℝ).norm_map x
  exact le_trans (h2 ▸ h1) (le_max_left _ _)

/-- A weakly compact subset not containing `0` is separated from `0` by finitely many functionals. -/
private lemma exists_fin_dual_sep {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsCompact (toWeakSpace ℝ E '' K)) (h0 : (0 : E) ∉ K) :
    ∃ (m : ℕ) (ψ : Fin m → (E →L[ℝ] ℝ)) (ε : ℝ),
      0 < ε ∧ ∀ x ∈ K, ∃ j : Fin m, ε ≤ |ψ j x| := by
  have hcov : ∀ x ∈ K, ∃ φ : E →L[ℝ] ℝ, 0 < |φ x| := by
    intro x hx
    have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
    rcases exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hxne) with ⟨φ, _, hφx⟩
    refine ⟨φ, ?_⟩
    have hφx' : φ x = ‖x‖ := by simpa using hφx
    rw [hφx', abs_of_pos (norm_pos_iff.mpr hxne)]
    exact norm_pos_iff.mpr hxne
  let φOf (x : K) : E →L[ℝ] ℝ := Classical.choose (hcov x.1 x.2)
  have hφOf (x : K) : 0 < |φOf x x.1| := Classical.choose_spec (hcov x.1 x.2)
  let U (x : K) : Set (WeakSpace ℝ E) :=
    {y : WeakSpace ℝ E | |φOf x x.1| / 2 < |φOf x ((toWeakSpace ℝ E).symm y)|}
  have hUopen : ∀ x : K, IsOpen (U x) := by
    intro x
    have hc : Continuous (fun y : WeakSpace ℝ E => |φOf x ((toWeakSpace ℝ E).symm y)|) :=
      continuous_abs.comp (weakEval_continuous (φOf x))
    exact isOpen_Ioi.preimage hc
  have hUcov : toWeakSpace ℝ E '' K ⊆ ⋃ x : K, U x := by
    rintro _ ⟨x, hx, rfl⟩
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    change |φOf ⟨x, hx⟩ x| / 2 < |φOf ⟨x, hx⟩ ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E x))|
    simp only [LinearEquiv.symm_apply_apply]
    linarith [hφOf ⟨x, hx⟩]
  rcases hK.elim_finite_subcover U hUopen hUcov with ⟨s, hs⟩
  let m := s.card
  let e : Fin m ≃ s := s.equivFin.symm
  let ψ : Fin m → (E →L[ℝ] ℝ) := fun j => φOf (e j).1
  by_cases hm : m = 0
  · -- Then s = ∅, so K = ∅, and any ε = 1 works vacuously.
    refine ⟨m, ψ, 1, zero_lt_one, fun x hx => ?_⟩
    have hmem : toWeakSpace ℝ E x ∈ ⋃ i ∈ s, U i := hs ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, his, _⟩
    have hcardPos : 0 < s.card := Finset.card_pos.mpr ⟨i, his⟩
    omega
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hmpos⟩, Finset.mem_univ _⟩
    let ε : ℝ := Finset.univ.inf' hne (fun j : Fin m => |φOf (e j).1 (e j).1.1| / 2)
    have hεpos : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro j _
      linarith [hφOf (e j).1]
    refine ⟨m, ψ, ε, hεpos, fun x hx => ?_⟩
    have hmem : toWeakSpace ℝ E x ∈ ⋃ i ∈ s, U i := hs ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion₂.mp hmem with ⟨i, his, hiU⟩
    let j : Fin m := e.symm ⟨i, his⟩
    have hej : (e j).1 = i := by simp [j]
    refine ⟨j, ?_⟩
    have hεle : ε ≤ |φOf (e j).1 (e j).1.1| / 2 := Finset.inf'_le _ (Finset.mem_univ j)
    have hlt : |φOf i i.1| / 2 < |φOf i x| := by
      simpa [U] using hiU
    have hψj : ψ j x = φOf i x := by simp [ψ, hej]
    rw [hψj]
    rw [hej] at hεle
    linarith

/-- Continuity of the unique minimizer map `φ ↦ x̃(φ)` from `(E*, norm)` to `(E, weak)`. -/
private lemma continuous_minimizer {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set E}
    {T : (E →L[ℝ] ℝ) → (E →L[ℝ] ℝ)}
    (hK : IsCompact (toWeakSpace ℝ E '' K))
    (hT : Continuous T)
    (hUnique : ∀ φ : E →L[ℝ] ℝ, ∃! x : E, x ∈ K ∧ (∀ y ∈ K, T φ x ≤ T φ y) ∧ T φ x ≤ 0) :
    Continuous (fun φ : E →L[ℝ] ℝ => toWeakSpace ℝ E (Classical.choose (hUnique φ).exists)) := by
  let xMap (φ : E →L[ℝ] ℝ) : E := Classical.choose (hUnique φ).exists
  have hxSpec (φ : E →L[ℝ] ℝ) :
      xMap φ ∈ K ∧ (∀ y ∈ K, T φ (xMap φ) ≤ T φ y) ∧ T φ (xMap φ) ≤ 0 :=
    Classical.choose_spec (hUnique φ).exists
  rcases norm_bounded_of_weakly_compact hK with ⟨M, hMnn, hM⟩
  rw [continuous_iff_continuousAt]
  intro φ₀
  change Filter.Tendsto (fun φ => toWeakSpace ℝ E (xMap φ)) (nhds φ₀)
    (nhds (toWeakSpace ℝ E (xMap φ₀)))
  rw [tendsto_nhds]
  intro U hUopen hUmem
  by_contra hnot
  -- The pushed-forward filter restricted to Uᶜ is NeBot and lives inside the compact set K \ U.
  let F : Filter (WeakSpace ℝ E) :=
    Filter.map (fun φ => toWeakSpace ℝ E (xMap φ)) (nhds φ₀) ⊓ Filter.principal Uᶜ
  have hFne : F.NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    rw [Filter.mem_map] at hS
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    have hsub : S ⊆ U := by
      intro y hy
      by_contra hyU
      have : y ∈ S ∩ Uᶜ := ⟨hy, hyU⟩
      rw [hEmpty] at this
      exact this
    exact hnot (Filter.mem_of_superset hS (fun φ hφ => hsub hφ))
  have hKUcomp : IsCompact ((toWeakSpace ℝ E '' K) \ U) :=
    hK.diff hUopen
  have hFle : F ≤ Filter.principal ((toWeakSpace ℝ E '' K) \ U) := by
    rw [Filter.le_principal_iff]
    have h1 : (toWeakSpace ℝ E '' K) ∈
        Filter.map (fun φ => toWeakSpace ℝ E (xMap φ)) (nhds φ₀) := by
      rw [Filter.mem_map]
      exact Filter.Eventually.of_forall (fun φ => ⟨xMap φ, (hxSpec φ).1, rfl⟩)
    have h2 : Uᶜ ∈ Filter.principal Uᶜ := Filter.mem_principal_self Uᶜ
    exact Filter.inter_mem (Filter.mem_inf_of_left h1) (Filter.mem_inf_of_right h2)
  rcases hKUcomp.exists_clusterPt hFle with ⟨zW, ⟨⟨z, hzK, rfl⟩, hzNotU⟩, hclust⟩
  -- zW is a cluster point of map (toWeakSpace ∘ xMap) (nhds φ₀).
  have hclustMap : ClusterPt (toWeakSpace ℝ E z)
      (Filter.map (fun φ => toWeakSpace ℝ E (xMap φ)) (nhds φ₀)) :=
    hclust.mono inf_le_left
  -- Show z minimizes T φ₀ on K and T φ₀ z ≤ 0.
  have hzMin : ∀ w ∈ K, T φ₀ z ≤ T φ₀ w := by
    intro w hwK
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hcontT : ContinuousAt T φ₀ := hT.continuousAt
    have hBall : ∀ᶠ φ in nhds φ₀, ‖T φ - T φ₀‖ < δ / (2 * (M + 1)) := by
      have hpos : 0 < δ / (2 * (M + 1)) := div_pos hδ (by linarith)
      have hmem := Metric.ball_mem_nhds (T φ₀) hpos
      have hpre := hcontT.preimage_mem_nhds hmem
      refine Filter.mem_of_superset hpre (fun φ hφ => ?_)
      simpa [Metric.mem_ball, dist_eq_norm] using hφ
    -- For φ in that neighborhood, T φ₀ (xMap φ) ≤ T φ₀ w + δ.
    have hbound : ∀ᶠ φ in nhds φ₀, T φ₀ (xMap φ) ≤ T φ₀ w + δ := by
      refine Filter.mem_of_superset hBall (fun φ hφ => ?_)
      have h1 : T φ (xMap φ) ≤ T φ w := (hxSpec φ).2.1 w hwK
      have h2 : |T φ₀ (xMap φ) - T φ (xMap φ)| ≤ ‖T φ - T φ₀‖ * M := by
        have heq : T φ₀ (xMap φ) - T φ (xMap φ) = -((T φ - T φ₀) (xMap φ)) := by simp
        rw [heq, abs_neg]
        calc |(T φ - T φ₀) (xMap φ)|
            ≤ ‖T φ - T φ₀‖ * ‖xMap φ‖ := (T φ - T φ₀).le_opNorm (xMap φ)
          _ ≤ ‖T φ - T φ₀‖ * M :=
              mul_le_mul_of_nonneg_left (hM (xMap φ) (hxSpec φ).1) (norm_nonneg _)
      have h3 : |T φ w - T φ₀ w| ≤ ‖T φ - T φ₀‖ * M := by
        have heq : T φ w - T φ₀ w = (T φ - T φ₀) w := by simp
        rw [heq]
        calc |(T φ - T φ₀) w|
            ≤ ‖T φ - T φ₀‖ * ‖w‖ := (T φ - T φ₀).le_opNorm w
          _ ≤ ‖T φ - T φ₀‖ * M := mul_le_mul_of_nonneg_left (hM w hwK) (norm_nonneg _)
      have hMlt : ‖T φ - T φ₀‖ * M ≤ δ / 2 := by
        have hlt1 : ‖T φ - T φ₀‖ * (M + 1) ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hφ) (by linarith : 0 ≤ M + 1)
          have hdiv : δ / (2 * (M + 1)) * (M + 1) = δ / 2 := by field_simp
          linarith
        have hlt2 : ‖T φ - T φ₀‖ * M ≤ ‖T φ - T φ₀‖ * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        linarith
      change T φ₀ (xMap φ) ≤ T φ₀ w + δ
      linarith [(abs_le.mp h2).2, (abs_le.mp h3).2]
    let Cset : Set (WeakSpace ℝ E) :=
      {y : WeakSpace ℝ E | T φ₀ ((toWeakSpace ℝ E).symm y) ≤ T φ₀ w + δ}
    have hCclosed : IsClosed Cset :=
      isClosed_Iic.preimage (weakEval_continuous (T φ₀))
    have hCmem : Cset ∈ Filter.map (fun φ => toWeakSpace ℝ E (xMap φ)) (nhds φ₀) := by
      rw [Filter.mem_map]
      exact Filter.mem_of_superset hbound (fun φ hφ => by simpa [Cset] using hφ)
    have hzClos : toWeakSpace ℝ E z ∈ closure Cset :=
      mem_closure_iff_clusterPt.mpr (hclustMap.mono (Filter.le_principal_iff.mpr hCmem))
    have hzC : toWeakSpace ℝ E z ∈ Cset := hCclosed.closure_eq ▸ hzClos
    simpa [Cset] using hzC
  have hzLe0 : T φ₀ z ≤ 0 :=
    le_trans (hzMin (xMap φ₀) (hxSpec φ₀).1) (hxSpec φ₀).2.2
  have hzEq : z = xMap φ₀ := (hUnique φ₀).unique ⟨hzK, hzMin, hzLe0⟩ (hxSpec φ₀)
  exact hzNotU (hzEq ▸ hUmem)

end OMA.P_mo_489707

theorem OMA.solution : type_of% @OMA.S_mo_489707.main := by
  open OMA.P_mo_489707 in
  intro E _ _ _ K T _ hK hT hUnique hBound
  by_contra h0
  rcases norm_bounded_of_weakly_compact hK with ⟨M, hMnn, hM⟩
  rcases hBound with ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC'nn : 0 ≤ C' := le_max_right _ _
  have hC' : ∀ φ : E →L[ℝ] ℝ, ‖T φ - φ‖ ≤ C' := fun φ => le_trans (hC φ) (le_max_left _ _)
  rcases exists_fin_dual_sep hK h0 with ⟨m, ψ, ε, hεpos, hsep⟩
  -- K is nonempty (from hUnique 0), so m ≥ 1.
  rcases (hUnique 0).exists with ⟨x₀, hx₀K, _, _⟩
  rcases hsep x₀ hx₀K with ⟨j₀, _⟩
  have hmpos : 0 < m := Fin.pos j₀
  have hneM : (Finset.univ : Finset (Fin m)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let xMap (φ : E →L[ℝ] ℝ) : E := Classical.choose (hUnique φ).exists
  have hxSpec (φ : E →L[ℝ] ℝ) :
      xMap φ ∈ K ∧ (∀ y ∈ K, T φ (xMap φ) ≤ T φ y) ∧ T φ (xMap φ) ≤ 0 :=
    Classical.choose_spec (hUnique φ).exists
  have hxCont : Continuous (fun φ : E →L[ℝ] ℝ => toWeakSpace ℝ E (xMap φ)) :=
    continuous_minimizer hK hT hUnique
  -- Embed ℝ^m into E* via ι(t) = ∑ j, t j • ψ j, and project K via P(x) = (ψ j x)_j.
  let ι : (Fin m → ℝ) → (E →L[ℝ] ℝ) := fun t => ∑ j : Fin m, t j • ψ j
  have hιCont : Continuous ι :=
    continuous_finsetSum _ (fun j _ => (continuous_apply j).smul continuous_const)
  let F : (Fin m → ℝ) → (Fin m → ℝ) := fun t j => ψ j (xMap (ι t))
  have hFCont : Continuous F := by
    rw [continuous_pi_iff]
    intro j
    have hev : Continuous (fun y : WeakSpace ℝ E => ψ j ((toWeakSpace ℝ E).symm y)) :=
      weakEval_continuous (ψ j)
    have hcomp := hev.comp (hxCont.comp hιCont)
    simpa [Function.comp_def, F] using hcomp
  -- Inner product upper bound: ∑ j, t j * F t j ≤ C' * M for all t.
  have hinnerLe : ∀ t : Fin m → ℝ, (∑ j : Fin m, t j * F t j) ≤ C' * M := by
    intro t
    have heval : (∑ j : Fin m, t j * F t j) = ι t (xMap (ι t)) := by
      simp [ι, F, smul_eq_mul]
    rw [heval]
    have hle0 : T (ι t) (xMap (ι t)) ≤ 0 := (hxSpec (ι t)).2.2
    have hdiff : |(T (ι t) - ι t) (xMap (ι t))| ≤ C' * M := by
      calc |(T (ι t) - ι t) (xMap (ι t))|
          ≤ ‖T (ι t) - ι t‖ * ‖xMap (ι t)‖ := (T (ι t) - ι t).le_opNorm _
        _ ≤ C' * M :=
            mul_le_mul (hC' (ι t)) (hM _ (hxSpec (ι t)).1) (norm_nonneg _) hC'nn
    have hsub : ι t (xMap (ι t)) = T (ι t) (xMap (ι t)) - (T (ι t) - ι t) (xMap (ι t)) := by
      simp
    linarith [hsub, (abs_le.mp hdiff).1]
  -- Sup-norm of F(t) is bounded below by ε > 0 everywhere.
  let infNorm (v : Fin m → ℝ) : ℝ := Finset.univ.sup' hneM (fun j : Fin m => |v j|)
  have hinfCont : Continuous infNorm := by
    have haux : ∀ (s : Finset (Fin m)) (hs : s.Nonempty),
        Continuous (fun v : Fin m → ℝ => s.sup' hs (fun j => |v j|)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a t ha ih =>
        intro _
        rcases t.eq_empty_or_nonempty with rfl | htne
        · simpa [Function.comp_def] using continuous_abs.comp (continuous_apply a)
        · have hEq : (fun v : Fin m → ℝ =>
              (insert a t).sup' (Finset.insert_nonempty a t) (fun j => |v j|)) =
              (fun v => max |v a| (t.sup' htne (fun j => |v j|))) := by
            funext v
            exact Finset.sup'_insert htne (fun j => |v j|)
          rw [hEq]
          exact (continuous_abs.comp (continuous_apply a)).max (ih htne)
    exact haux Finset.univ hneM
  have hinfGe : ∀ t : Fin m → ℝ, ε ≤ infNorm (F t) := by
    intro t
    rcases hsep (xMap (ι t)) (hxSpec (ι t)).1 with ⟨j, hj⟩
    exact le_trans hj (Finset.le_sup' (fun k : Fin m => |F t k|) (Finset.mem_univ j))
  -- Choose radius R = (C' * M + 1) / ε and define the Brouwer self-map Φ on StdSimplex m.
  let R : ℝ := (C' * M + 1) / ε
  have hRpos : 0 < R := div_pos (by nlinarith) hεpos
  have hmRpos : 0 < 2 * (m : ℝ) * R := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
    positivity
  -- Affine bijection from StdSimplex m onto S = {t | ∀ j, -R ≤ t j ∧ ∑ t j ≤ m R}.
  let toT (u : Fin (m + 1) → ℝ) : Fin m → ℝ := fun j => (2 * (m : ℝ) * R) * u j.castSucc - R
  let fromT (t : Fin m → ℝ) : Fin (m + 1) → ℝ :=
    Fin.lastCases (((m : ℝ) * R - ∑ j : Fin m, t j) / (2 * (m : ℝ) * R))
      (fun j => (t j + R) / (2 * (m : ℝ) * R))
  let G (t : Fin m → ℝ) : Fin m → ℝ := fun j => R * (F t j / infNorm (F t))
  let Φ (u : Fin (m + 1) → ℝ) : Fin (m + 1) → ℝ := fromT (G (toT u))
  have hGbound : ∀ t : Fin m → ℝ, ∀ j : Fin m, |G t j| ≤ R := by
    intro t j
    have hpos : 0 < infNorm (F t) := lt_of_lt_of_le hεpos (hinfGe t)
    have hle : |F t j| ≤ infNorm (F t) :=
      Finset.le_sup' (fun k : Fin m => |F t k|) (Finset.mem_univ j)
    simp only [G, abs_mul, abs_of_pos hRpos, abs_div, abs_of_pos hpos]
    have hdiv : |F t j| / infNorm (F t) ≤ 1 := (div_le_one hpos).mpr hle
    nlinarith
  have hfromTMaps : ∀ t : Fin m → ℝ, (∀ j, |t j| ≤ R) → fromT t ∈ StdSimplex m := by
    intro t ht
    refine ⟨fun i => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [fromT, Fin.lastCases_last]
        apply div_nonneg _ (le_of_lt hmRpos)
        have hsum : (∑ j : Fin m, t j) ≤ ∑ _j : Fin m, R :=
          Finset.sum_le_sum (fun j _ => (abs_le.mp (ht j)).2)
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
        linarith
      · simp only [fromT, Fin.lastCases_castSucc]
        apply div_nonneg _ (le_of_lt hmRpos)
        linarith [(abs_le.mp (ht j)).1]
    · rw [Fin.sum_univ_castSucc]
      simp only [fromT, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [← Finset.sum_div, ← add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have hnum : (∑ j : Fin m, t j) + (m : ℝ) * R + ((m : ℝ) * R - ∑ j : Fin m, t j) =
          2 * (m : ℝ) * R := by ring
      rw [hnum, div_self (ne_of_gt hmRpos)]
  have hΦCont : Continuous Φ := by
    have htoTCont : Continuous toT :=
      continuous_pi (fun j => (continuous_const.mul (continuous_apply j.castSucc)).sub continuous_const)
    have hGCont : Continuous G := by
      rw [continuous_pi_iff]
      intro j
      refine continuous_const.mul (Continuous.div ?_ (hinfCont.comp hFCont) ?_)
      · exact (continuous_apply j).comp hFCont
      · intro t; exact ne_of_gt (lt_of_lt_of_le hεpos (hinfGe t))
    have hfromTCont : Continuous fromT := by
      rw [continuous_pi_iff]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [fromT, Fin.lastCases_last]
        exact (continuous_const.sub (continuous_finsetSum _ (fun j _ => continuous_apply j))).div_const _
      · simp only [fromT, Fin.lastCases_castSucc]
        exact ((continuous_apply j).add continuous_const).div_const _
    exact hfromTCont.comp (hGCont.comp htoTCont)
  rcases brouwer_simplex Φ hΦCont.continuousOn (fun u _ => hfromTMaps _ (hGbound _)) with
    ⟨u, _, hfix⟩
  -- Extract the fixed point t* = toT u satisfying G t* = t*.
  let tStar : Fin m → ℝ := toT u
  have htStarFix : G tStar = tStar := by
    funext j
    have h1 := congrFun hfix j.castSucc
    simp only [Φ, fromT, Fin.lastCases_castSucc] at h1
    have h2 : G (toT u) j + R = (2 * (m : ℝ) * R) * u j.castSucc := by
      have := (div_eq_iff (ne_of_gt hmRpos)).mp h1
      linarith
    simp only [tStar, toT] at h2 ⊢
    linarith
  -- Compute ∑ j, tStar j * F tStar j ≥ R * ε = C' * M + 1 > C' * M!
  have hposNorm : 0 < infNorm (F tStar) := lt_of_lt_of_le hεpos (hinfGe tStar)
  have hsumGe : R * ε ≤ ∑ j : Fin m, tStar j * F tStar j := by
    rcases Finset.exists_mem_eq_sup' hneM (fun j : Fin m => |F tStar j|) with ⟨jMax, _, hjMax⟩
    have hrew : ∀ j : Fin m, tStar j * F tStar j = (R / infNorm (F tStar)) * (F tStar j) ^ 2 := by
      intro j
      have hj : tStar j = G tStar j := (congrFun htStarFix j).symm
      rw [hj]
      simp only [G]
      ring
    simp_rw [hrew]
    rw [← Finset.mul_sum]
    have hsqGe : (infNorm (F tStar)) ^ 2 ≤ ∑ j : Fin m, (F tStar j) ^ 2 := by
      have hsingle : (F tStar jMax) ^ 2 ≤ ∑ j : Fin m, (F tStar j) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ jMax)
      have hsqAbs : (infNorm (F tStar)) ^ 2 = (F tStar jMax) ^ 2 := by
        dsimp only [infNorm]
        rw [hjMax, sq_abs]
      linarith
    have h1 : (R / infNorm (F tStar)) * (infNorm (F tStar)) ^ 2 ≤
        (R / infNorm (F tStar)) * ∑ j : Fin m, (F tStar j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsqGe (div_nonneg (le_of_lt hRpos) (le_of_lt hposNorm))
    have h2 : (R / infNorm (F tStar)) * (infNorm (F tStar)) ^ 2 = R * infNorm (F tStar) := by
      field_simp
    have h3 : R * ε ≤ R * infNorm (F tStar) :=
      mul_le_mul_of_nonneg_left (hinfGe tStar) (le_of_lt hRpos)
    linarith
  have hRε : R * ε = C' * M + 1 := by
    simp only [R]
    field_simp
  linarith [hinnerLe tStar, hsumGe, hRε]
