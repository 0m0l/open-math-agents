import OMAStatements.S_sierksma_tverberg_partitions_conjecture

namespace OMA.R_sierksma_tverberg_partitions_conjecture_R2

open scoped BigOperators
open OMA.S_sierksma_tverberg_partitions_conjecture

/-- Planar Sierksma conjecture (`d = 2`, `3 ≤ r`): any `3r - 2` points in `ℝ^2` admit at least
`r! * ((r - 1)!)^2` coded Tverberg `r`-partitions. -/
def H1 : Prop :=
  ∀ (r : ℕ), 3 ≤ r →
    ∀ x : Fin ((r - 1) * (2 + 1) + 1) → EuclideanSpace ℝ (Fin 2),
      r.factorial * (r - 1).factorial ^ 2 ≤
        Set.ncard (tverbergPartitionSet (d := 2) (r := r) x)

/-- Higher-dimensional Sierksma conjecture (`3 ≤ d`, `3 ≤ r`): any `(r - 1)(d + 1) + 1` points
in `ℝ^d` admit at least `r! * ((r - 1)!)^d` coded Tverberg `r`-partitions. -/
def H2 : Prop :=
  ∀ (d r : ℕ), 3 ≤ d → 3 ≤ r →
    ∀ x : Fin ((r - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d),
      r.factorial * (r - 1).factorial ^ d ≤
        Set.ncard (tverbergPartitionSet (d := d) (r := r) x)

section

/-- Helper: an injection from a finite type `α` into a subset `S` of a finite type `β` yields
`Fintype.card α ≤ S.ncard`. -/
private lemma card_le_ncard_of_inj {α β : Type} [Fintype α] [Finite β]
    {S : Set β} (f : α → β) (hf_mem : ∀ a, f a ∈ S) (hf_inj : Function.Injective f) :
    Fintype.card α ≤ S.ncard := by
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨a, rfl⟩
    exact hf_mem a
  have h1 : (Set.range f).ncard ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)
  have h2 : (Set.range f).ncard = Fintype.card α := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hf_inj, Set.ncard_univ, Nat.card_eq_fintype_card]
  omega

/-- Unconditional case `r = 1` for all dimensions `d`. -/
private lemma sierksma_r_one (d : ℕ)
    (x : Fin ((1 - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    (1 : ℕ).factorial * (1 - 1).factorial ^ d ≤
      Set.ncard (tverbergPartitionSet (d := d) (r := 1) x) := by
  have hmem : (fun _ : Fin 1 => (Finset.univ : Finset (Fin ((1 - 1) * (d + 1) + 1)))) ∈
      tverbergPartitionSet (d := d) (r := 1) x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨0, Finset.mem_univ _⟩
    · intro i j hij
      exact False.elim (hij (Fin.ext (by omega)))
    · intro k; exact ⟨0, Finset.mem_univ k⟩
    · refine ⟨x 0, fun _ => subset_convexHull ℝ _ ?_⟩
      exact ⟨0, Finset.mem_univ _, rfl⟩
  have h1 : 1 ≤ Set.ncard (tverbergPartitionSet (d := d) (r := 1) x) := by
    have hne : (tverbergPartitionSet (d := d) (r := 1) x).Nonempty := ⟨_, hmem⟩
    exact Nat.succ_le_of_lt (Set.ncard_pos (Set.toFinite _) |>.mpr hne)
  simpa using h1

/-- Unconditional case `d = 0` for all `r ≥ 1`: every permutation of `Fin r` gives a coded
Tverberg partition. -/
private lemma sierksma_d_zero {r : ℕ} (hr : 1 ≤ r)
    (x : Fin ((r - 1) * (0 + 1) + 1) → EuclideanSpace ℝ (Fin 0)) :
    r.factorial * (r - 1).factorial ^ 0 ≤
      Set.ncard (tverbergPartitionSet (d := 0) (r := r) x) := by
  have hn : (r - 1) * (0 + 1) + 1 = r := by omega
  let e : Fin r ≃ Fin ((r - 1) * (0 + 1) + 1) := finCongr hn.symm
  let f : Equiv.Perm (Fin r) → (Fin r → Finset (Fin ((r - 1) * (0 + 1) + 1))) :=
    fun σ i => {e (σ i)}
  have hf_mem : ∀ σ, f σ ∈ tverbergPartitionSet (d := 0) (r := r) x := by
    intro σ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; exact Finset.singleton_nonempty _
    · intro i j hij
      rw [Finset.disjoint_singleton]
      exact fun h => hij (σ.injective (e.injective h))
    · intro k
      refine ⟨σ.symm (e.symm k), ?_⟩
      simp [f]
    · refine ⟨0, fun i => ?_⟩
      have h0 : (0 : EuclideanSpace ℝ (Fin 0)) = x (e (σ i)) := by
        ext t; exact Fin.elim0 t
      rw [h0]
      exact subset_convexHull ℝ _ ⟨e (σ i), by simp [f], rfl⟩
  have hf_inj : Function.Injective f := by
    intro σ₁ σ₂ h
    ext i
    have hi : ({e (σ₁ i)} : Finset _) = {e (σ₂ i)} := congrFun h i
    exact congrArg Fin.val (e.injective (Finset.singleton_injective hi))
  have hle := card_le_ncard_of_inj f hf_mem hf_inj
  simpa [Fintype.card_perm] using hle

/-- Unconditional 1D Sierksma theorem (`d = 1`, all `r ≥ 1`): sorting the `2r - 1` points around
their median `m` and pairing the `r - 1` left points with the `r - 1` right points via arbitrary
permutations `(τ, σ) ∈ S_r × S_{r-1}` produces `r! * (r - 1)!` distinct coded Tverberg partitions. -/
private lemma sierksma_d_one {r : ℕ} (hr : 1 ≤ r)
    (x : Fin ((r - 1) * (1 + 1) + 1) → EuclideanSpace ℝ (Fin 1)) :
    r.factorial * (r - 1).factorial ^ 1 ≤
      Set.ncard (tverbergPartitionSet (d := 1) (r := r) x) := by
  classical
  let n := (r - 1) * (1 + 1) + 1
  have hn_eq : n = 2 * r - 1 := by omega
  let coord : Fin n → ℝ := fun k => (x k) 0
  let π : Equiv.Perm (Fin n) := Tuple.sort coord
  have hmono : Monotone (coord ∘ π) := Tuple.monotone_sort coord
  let mIdx : Fin n := ⟨r - 1, by omega⟩
  let m : Fin n := π mIdx
  let L : Fin (r - 1) → Fin n := fun j => π ⟨j.1, by omega⟩
  let R : Fin (r - 1) → Fin n := fun j => π ⟨r + j.1, by omega⟩
  have hm_ne_L : ∀ j : Fin (r - 1), m ≠ L j := by
    intro j h
    have := congrArg Fin.val (π.injective h)
    dsimp [mIdx] at this
    omega
  have hm_ne_R : ∀ j : Fin (r - 1), m ≠ R j := by
    intro j h
    have := congrArg Fin.val (π.injective h)
    dsimp [mIdx] at this
    omega
  have hL_ne_R : ∀ j₁ j₂ : Fin (r - 1), L j₁ ≠ R j₂ := by
    intro j₁ j₂ h
    have := congrArg Fin.val (π.injective h)
    dsimp only at this
    omega
  have hL_inj : Function.Injective L := by
    intro j₁ j₂ h
    exact Fin.ext (by simpa using congrArg Fin.val (π.injective h))
  have hR_inj : Function.Injective R := by
    intro j₁ j₂ h
    have := congrArg Fin.val (π.injective h)
    dsimp only at this
    exact Fin.ext (by omega)
  -- For any `a, b` with `coord a ≤ coord m ≤ coord b`, `x m ∈ convexHull ℝ (x '' {a, b})`.
  have hseg : ∀ a b : Fin n, coord a ≤ coord m → coord m ≤ coord b →
      x m ∈ convexHull ℝ (x '' (({a, b} : Finset (Fin n)) : Set (Fin n))) := by
    intro a b ha hb
    have ha_mem : x a ∈ x '' (({a, b} : Finset (Fin n)) : Set (Fin n)) :=
      ⟨a, by simp, rfl⟩
    have hb_mem : x b ∈ x '' (({a, b} : Finset (Fin n)) : Set (Fin n)) :=
      ⟨b, by simp, rfl⟩
    by_cases heq : coord a = coord b
    · have hxm : x m = x a := by
        ext k
        fin_cases k
        change coord m = coord a
        linarith
      rw [hxm]
      exact subset_convexHull ℝ _ ha_mem
    · have hlt : coord a < coord b := lt_of_le_of_ne (le_trans ha hb) heq
      have hpos : 0 < coord b - coord a := sub_pos.mpr hlt
      let t : ℝ := (coord m - coord a) / (coord b - coord a)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) (le_of_lt hpos)
      have ht1 : 0 ≤ 1 - t := by
        have : t ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right hb _)
        linarith
      have hcomb : (1 - t) • x a + t • x b = x m := by
        ext k
        fin_cases k
        change (1 - t) * coord a + t * coord b = coord m
        dsimp [t]
        have hne : coord b - coord a ≠ 0 := ne_of_gt hpos
        field_simp [hne]
        ring
      rw [← hcomb]
      exact (convex_convexHull ℝ _ ) (subset_convexHull ℝ _ ha_mem) (subset_convexHull ℝ _ hb_mem)
        ht1 ht0 (by ring)
  let mkPart : Equiv.Perm (Fin r) × Equiv.Perm (Fin (r - 1)) → (Fin r → Finset (Fin n)) :=
    fun ⟨τ, σ⟩ i =>
      if h : (τ.symm i).1 = 0 then {m}
      else
        let j : Fin (r - 1) := ⟨(τ.symm i).1 - 1, by omega⟩
        {L j, R (σ j)}
  have hmk_mem : ∀ p, mkPart p ∈ tverbergPartitionSet (d := 1) (r := r) x := by
    rintro ⟨τ, σ⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      dsimp only [mkPart]
      split_ifs
      · exact Finset.singleton_nonempty _
      · exact ⟨_, Finset.mem_insert_self _ _⟩
    · intro i₁ i₂ hne
      dsimp only [mkPart]
      have hsym_ne : (τ.symm i₁).1 ≠ (τ.symm i₂).1 := fun h =>
        hne (τ.symm.injective (Fin.ext h))
      split_ifs with h1 h2
      · exact False.elim (hsym_ne (h1.trans h2.symm))
      · rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hm_ne_L _, hm_ne_R _⟩
      · rw [Finset.disjoint_singleton_right]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hm_ne_L _, hm_ne_R _⟩
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        have hj_ne : (⟨(τ.symm i₁).1 - 1, by omega⟩ : Fin (r - 1)) ≠
            ⟨(τ.symm i₂).1 - 1, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2
        rcases hk1 with rfl | rfl <;> rcases hk2 with h | h
        · exact hj_ne (hL_inj h)
        · exact hL_ne_R _ _ h
        · exact hL_ne_R _ _ h.symm
        · exact hj_ne (σ.injective (hR_inj h))
    · intro k
      let t : Fin n := π.symm k
      have hkt : k = π t := (π.apply_symm_apply k).symm
      by_cases ht_eq : t.1 = r - 1
      · refine ⟨τ ⟨0, by omega⟩, ?_⟩
        dsimp only [mkPart]
        have h0 : (τ.symm (τ ⟨0, by omega⟩)).1 = 0 := by simp
        rw [dif_pos h0, Finset.mem_singleton, hkt]
        exact congrArg π (Fin.ext (by simpa [mIdx] using ht_eq))
      · by_cases ht_lt : t.1 < r - 1
        · let j : Fin (r - 1) := ⟨t.1, ht_lt⟩
          refine ⟨τ ⟨j.1 + 1, by omega⟩, ?_⟩
          dsimp only [mkPart]
          have hne0 : (τ.symm (τ ⟨j.1 + 1, by omega⟩)).1 ≠ 0 := by simp
          rw [dif_neg hne0]
          have hj_eq : (⟨(τ.symm (τ ⟨j.1 + 1, by omega⟩)).1 - 1, by omega⟩ : Fin (r - 1)) = j := by
            apply Fin.ext; simp
          rw [hj_eq, hkt]
          exact Finset.mem_insert_self _ _
        · let j' : Fin (r - 1) := ⟨t.1 - r, by omega⟩
          let j : Fin (r - 1) := σ.symm j'
          refine ⟨τ ⟨j.1 + 1, by omega⟩, ?_⟩
          dsimp only [mkPart]
          have hne0 : (τ.symm (τ ⟨j.1 + 1, by omega⟩)).1 ≠ 0 := by simp
          rw [dif_neg hne0]
          have hj_eq : (⟨(τ.symm (τ ⟨j.1 + 1, by omega⟩)).1 - 1, by omega⟩ : Fin (r - 1)) = j := by
            apply Fin.ext; simp
          rw [hj_eq]
          apply Finset.mem_insert_of_mem
          rw [Finset.mem_singleton]
          refine hkt.trans ?_
          dsimp only [R, j]
          rw [σ.apply_symm_apply]
          apply congrArg π
          apply Fin.ext
          dsimp only [j']
          omega
    · refine ⟨x m, fun i => ?_⟩
      dsimp only [mkPart]
      split_ifs with h0
      · exact subset_convexHull ℝ _ ⟨m, by simp, rfl⟩
      · let j : Fin (r - 1) := ⟨(τ.symm i).1 - 1, by omega⟩
        have hL_le : coord (L j) ≤ coord m := hmono (show (⟨j.1, by omega⟩ : Fin n) ≤ mIdx by
          change j.1 ≤ r - 1; omega)
        have hR_ge : coord m ≤ coord (R (σ j)) := hmono (show mIdx ≤ (⟨r + (σ j).1, by omega⟩ : Fin n) by
          change r - 1 ≤ r + (σ j).1; omega)
        exact hseg (L j) (R (σ j)) hL_le hR_ge
  have hmk_inj : Function.Injective mkPart := by
    rintro ⟨τ₁, σ₁⟩ ⟨τ₂, σ₂⟩ h
    have hτ : τ₁ = τ₂ := by
      ext a
      by_cases ha0 : a.1 = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        rw [ha_eq]
        have hmem1 : m ∈ mkPart (τ₁, σ₁) (τ₁ ⟨0, by omega⟩) := by
          dsimp only [mkPart]
          have h0 : (τ₁.symm (τ₁ ⟨0, by omega⟩)).1 = 0 := by simp
          rw [dif_pos h0]; simp
        rw [h] at hmem1
        dsimp only [mkPart] at hmem1
        by_cases h2 : (τ₂.symm (τ₁ ⟨0, by omega⟩)).1 = 0
        · have heq : τ₂.symm (τ₁ ⟨0, by omega⟩) = ⟨0, by omega⟩ := Fin.ext h2
          exact congrArg Fin.val ((τ₂.symm_apply_eq).mp heq)
        · rw [dif_neg h2] at hmem1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
          rcases hmem1 with hmL | hmR
          · exact False.elim (hm_ne_L _ hmL)
          · exact False.elim (hm_ne_R _ hmR)
      · let j : Fin (r - 1) := ⟨a.1 - 1, by omega⟩
        have ha_eq : a = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have hmem1 : L j ∈ mkPart (τ₁, σ₁) (τ₁ a) := by
          dsimp only [mkPart]
          have hne0 : (τ₁.symm (τ₁ a)).1 ≠ 0 := by simpa using ha0
          rw [dif_neg hne0]
          have hj_eq : (⟨(τ₁.symm (τ₁ a)).1 - 1, by omega⟩ : Fin (r - 1)) = j := by
            apply Fin.ext; simp [j]
          rw [hj_eq]
          exact Finset.mem_insert_self _ _
        rw [h] at hmem1
        dsimp only [mkPart] at hmem1
        by_cases h2 : (τ₂.symm (τ₁ a)).1 = 0
        · rw [dif_pos h2, Finset.mem_singleton] at hmem1
          exact False.elim (hm_ne_L j hmem1.symm)
        · rw [dif_neg h2] at hmem1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1
          rcases hmem1 with hLL | hLR
          · have hj2 : j = ⟨(τ₂.symm (τ₁ a)).1 - 1, by omega⟩ := hL_inj hLL
            have hval : (τ₂.symm (τ₁ a)).1 = a.1 := by
              have := congrArg Fin.val hj2
              dsimp [j] at this
              omega
            have heq : τ₂.symm (τ₁ a) = a := Fin.ext hval
            exact congrArg Fin.val ((τ₂.symm_apply_eq).mp heq)
          · exact False.elim (hL_ne_R _ _ hLR)
    subst hτ
    congr 1
    ext j
    let a : Fin r := ⟨j.1 + 1, by omega⟩
    have hEq := congrFun h (τ₁ a)
    dsimp only [mkPart] at hEq
    have hne0 : (τ₁.symm (τ₁ a)).1 ≠ 0 := by simp [a]
    rw [dif_neg hne0, dif_neg hne0] at hEq
    have hj_eq : (⟨(τ₁.symm (τ₁ a)).1 - 1, by omega⟩ : Fin (r - 1)) = j := by
      apply Fin.ext; simp [a]
    rw [hj_eq] at hEq
    have hmemR : R (σ₁ j) ∈ ({L j, R (σ₂ j)} : Finset (Fin n)) := by
      rw [← hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmemR
    rcases hmemR with hRL | hRR
    · exact False.elim (hL_ne_R j (σ₁ j) hRL.symm)
    · exact congrArg Fin.val (hR_inj hRR)
  have hle := card_le_ncard_of_inj mkPart hmk_mem hmk_inj
  simpa [Fintype.card_prod, Fintype.card_perm] using hle

/-- Unconditional Radon's theorem (`r = 2`, all `d : ℕ`): any `d + 2` points in `ℝ^d` admit a
Radon partition `(A, B)`, yielding at least `2 = 2! * (1!)^d` coded Tverberg 2-partitions. -/
private lemma sierksma_r_two (d : ℕ)
    (x : Fin ((2 - 1) * (d + 1) + 1) → EuclideanSpace ℝ (Fin d)) :
    (2 : ℕ).factorial * (2 - 1).factorial ^ d ≤
      Set.ncard (tverbergPartitionSet (d := d) (r := 2) x) := by
  classical
  let n := (2 - 1) * (d + 1) + 1
  have hn_eq : n = d + 2 := by omega
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) × ℝ := {
    toFun := fun c => (fun k => ∑ i : Fin n, c i * (x i) k, ∑ i : Fin n, c i)
    map_add' := fun c₁ c₂ => by
      ext k
      · simp [add_mul, Finset.sum_add_distrib]
      · simp [Finset.sum_add_distrib]
    map_smul' := fun r c => by
      ext k
      · simp [mul_assoc, Finset.mul_sum]
      · simp [Finset.mul_sum]
  }
  have hfin_lt : Module.finrank ℝ ((Fin d → ℝ) × ℝ) < Module.finrank ℝ (Fin n → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Module.finrank_self,
      Fintype.card_fin, Fintype.card_fin]
    omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle : Module.finrank ℝ (Fin n → ℝ) ≤ Module.finrank ℝ ((Fin d → ℝ) × ℝ) :=
      LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hker_ne with ⟨c, hc_ker, hc_ne⟩
  have hc_sum0 : ∑ i : Fin n, c i = 0 := congrArg Prod.snd hc_ker
  have hc_vec0 : ∑ i : Fin n, c i • x i = 0 := by
    ext k
    have hk := congrFun (congrArg Prod.fst hc_ker) k
    simpa [L, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using hk
  let A : Finset (Fin n) := Finset.univ.filter (fun i => 0 < c i)
  let B : Finset (Fin n) := Finset.univ.filter (fun i => c i ≤ 0)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    linarith
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge 0 (c i)
  have hA_ne : A.Nonempty := by
    by_contra hAempty
    rw [Finset.not_nonempty_iff_eq_empty] at hAempty
    have hle0 : ∀ i : Fin n, c i ≤ 0 := by
      intro i
      by_contra hgt
      push Not at hgt
      have : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [hAempty] at this
      exact Finset.notMem_empty _ this
    have hall0 : ∀ i : Fin n, c i = 0 := by
      intro i
      have hneg_ge : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ -c j := fun j _ => by linarith [hle0 j]
      have hsum_neg : ∑ j : Fin n, (-c j) = 0 := by
        rw [Finset.sum_neg_distrib, hc_sum0, neg_zero]
      have hni := (Finset.sum_eq_zero_iff_of_nonneg hneg_ge).mp hsum_neg i (Finset.mem_univ i)
      linarith
    exact hc_ne (funext hall0)
  have hS_pos : 0 < ∑ i ∈ A, c i :=
    Finset.sum_pos (fun i hi => (Finset.mem_filter.mp hi).2) hA_ne
  have hsum_split : (∑ i ∈ A, c i) + (∑ i ∈ B, c i) = 0 := by
    rw [← Finset.sum_union hdisj, hunion, hc_sum0]
  have hB_sum : ∑ i ∈ B, (-c i) = ∑ i ∈ A, c i := by
    rw [Finset.sum_neg_distrib]
    linarith
  have hB_ne : B.Nonempty := by
    by_contra hBempty
    rw [Finset.not_nonempty_iff_eq_empty] at hBempty
    rw [hBempty, Finset.sum_empty] at hB_sum
    linarith
  set S := ∑ i ∈ A, c i with hS_def
  let z : EuclideanSpace ℝ (Fin d) := ∑ i ∈ A, (c i / S) • x i
  have hzA : z ∈ convexHull ℝ (x '' (A : Set (Fin n))) := by
    have hnn : ∀ i ∈ A, 0 ≤ c i / S := fun i hi =>
      div_nonneg (le_of_lt (Finset.mem_filter.mp hi).2) (le_of_lt hS_pos)
    have h1 : ∑ i ∈ A, c i / S = 1 := by
      rw [← Finset.sum_div, div_self (ne_of_gt hS_pos)]
    have hmem : ∀ i ∈ A, x i ∈ x '' (A : Set (Fin n)) := fun i hi => ⟨i, hi, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem hnn h1 (fun i hi => subset_convexHull ℝ _ (hmem i hi))
  have hz_eqB : z = ∑ i ∈ B, (-c i / S) • x i := by
    have hvec_split : (∑ i ∈ A, c i • x i) + (∑ i ∈ B, c i • x i) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hc_vec0]
    have hA_eq : ∑ i ∈ A, c i • x i = ∑ i ∈ B, (-c i) • x i := by
      have hneg : ∑ i ∈ B, (-c i) • x i = -(∑ i ∈ B, c i • x i) := by
        simp [Finset.sum_neg_distrib]
      rw [hneg]
      exact eq_neg_of_add_eq_zero_left hvec_split
    have hscale : ∀ (I : Finset (Fin n)) (w : Fin n → ℝ),
        ∑ i ∈ I, (w i / S) • x i = S⁻¹ • ∑ i ∈ I, w i • x i := by
      intro I w
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_inv_mul, mul_smul]
    dsimp only [z]
    rw [hscale A c, hscale B (fun i => -c i), hA_eq]
  have hzB : z ∈ convexHull ℝ (x '' (B : Set (Fin n))) := by
    rw [hz_eqB]
    have hnn : ∀ i ∈ B, 0 ≤ -c i / S := fun i hi =>
      div_nonneg (by linarith [(Finset.mem_filter.mp hi).2]) (le_of_lt hS_pos)
    have h1 : ∑ i ∈ B, -c i / S = 1 := by
      rw [← Finset.sum_div, hB_sum, div_self (ne_of_gt hS_pos)]
    have hmem : ∀ i ∈ B, x i ∈ x '' (B : Set (Fin n)) := fun i hi => ⟨i, hi, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem hnn h1 (fun i hi => subset_convexHull ℝ _ (hmem i hi))
  let P1 : Fin 2 → Finset (Fin n) := fun i => if i = 0 then A else B
  let P2 : Fin 2 → Finset (Fin n) := fun i => if i = 0 then B else A
  have hP1 : P1 ∈ tverbergPartitionSet (d := d) (r := 2) x := by
    refine ⟨?_, ?_, ?_, ⟨z, ?_⟩⟩
    · intro i; fin_cases i <;> simp [P1, hA_ne, hB_ne]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [P1] using hdisj
      · simpa [P1] using hdisj.symm
      · exact absurd rfl hij
    · intro k
      have hk : k ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ k
      rcases Finset.mem_union.mp hk with hA | hB
      · exact ⟨0, by simpa [P1] using hA⟩
      · exact ⟨1, by simpa [P1] using hB⟩
    · intro i; fin_cases i <;> simp [P1, hzA, hzB]
  have hP2 : P2 ∈ tverbergPartitionSet (d := d) (r := 2) x := by
    refine ⟨?_, ?_, ?_, ⟨z, ?_⟩⟩
    · intro i; fin_cases i <;> simp [P2, hA_ne, hB_ne]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simpa [P2] using hdisj.symm
      · simpa [P2] using hdisj
      · exact absurd rfl hij
    · intro k
      have hk : k ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ k
      rcases Finset.mem_union.mp hk with hA | hB
      · exact ⟨1, by simpa [P2] using hA⟩
      · exact ⟨0, by simpa [P2] using hB⟩
    · intro i; fin_cases i <;> simp [P2, hzA, hzB]
  have hP_ne : P1 ≠ P2 := by
    intro heq
    have hAB : A = B := congrFun heq 0
    rcases hA_ne with ⟨a, ha⟩
    have haB : a ∈ B := hAB ▸ ha
    exact Finset.disjoint_left.mp hdisj ha haB
  let f : Fin 2 → (Fin 2 → Finset (Fin n)) := fun i => if i = 0 then P1 else P2
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hP_ne
    · exact absurd hij.symm hP_ne
    · rfl
  have hf_mem : ∀ i, f i ∈ tverbergPartitionSet (d := d) (r := 2) x := by
    intro i; fin_cases i <;> simpa [f] using (by first | exact hP1 | exact hP2)
  have hle := card_le_ncard_of_inj f hf_mem hf_inj
  simpa using hle

end

theorem main : H1 → H2 → type_of% @OMA.S_sierksma_tverberg_partitions_conjecture.main := by
  intro h1 h2 d r hr x
  by_cases hr1 : r = 1
  · subst hr1; exact sierksma_r_one d x
  · by_cases hr2 : r = 2
    · subst hr2; exact sierksma_r_two d x
    · have hr3 : 3 ≤ r := by omega
      match d with
      | 0 => exact sierksma_d_zero hr x
      | 1 => exact sierksma_d_one hr x
      | 2 => exact h1 r hr3 x
      | d + 3 => exact h2 (d + 3) r (by omega) hr3 x

end OMA.R_sierksma_tverberg_partitions_conjecture_R2
