import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H2.R1 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R2.H2
-- Credit: @danwahl

/-!
# Rigidity and Stable-Sorting Reduction for Swap-Free Posets (1/3–2/3 Conjecture)

Proves two general balance criteria for finite posets and applies them to `R2.H2`:
1. **Pouzet's Rigidity Theorem** (`nonrigid_balanced`): if no pair is balanced in `[1/3, 2/3]`,
   the strict majority relation `Pr(x < y) > 2/3` is a strict linear order (triangle-free
   tournament), so every order automorphism of `P` is the identity. This upgrades `no_swap` to
   full rigidity `∀ (φ : P ≃o P) (x : P), φ x = x`.
2. **Stable-Sorting Inequality** (`stable_sort_prob`): for any incomparable pair `x, y : P`,
   letting `L = {z | z ≤ x ∧ ¬ z ≤ y}` and `R = {z | y ≤ z ∧ ¬ x ≤ z}`, stably sorting `L`
   before `R` inside the ranks occupied by `L ∪ R` preserves all poset relations and maps
   `E(P)` into `{τ ∈ E(P) | τ x < τ y}` with fibers indexed by `|L|`-subsets of `|L| + |R|`,
   giving `Pr(x < y) ≥ 1 / choose (|L| + |R|) |L|`.
3. **Small-LR Elimination** (`small_LR_balanced`): eliminates every poset admitting an
   incomparable pair `x, y` with `|L(x, y)| + |R(x, y)| ≤ 3` and `|L(y, x)| + |R(y, x)| ≤ 3`
   (which in particular subsumes all posets where deleting one vertex reveals an autonomous
   triple).

Splits the remaining rigid, no-small-LR posets into `H1` (width at most 2) and `H2` (width at
least 3).
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1

open Finset
open scoped Classical

private lemma ext_mem_Icc {α : Type*} [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) (a : α) :
    1 ≤ σ a ∧ σ a ≤ Nat.card α := by
  have h : σ a ∈ Set.Icc 1 (Nat.card α) := hσ ▸ ⟨a, rfl⟩
  exact h

private lemma ext_injective {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) : Function.Injective σ := by
  haveI : Fintype α := Fintype.ofFinite α
  have himg : (Finset.univ.image σ : Finset ℕ) = Finset.Icc 1 (Fintype.card α) := by
    ext k
    have := Set.ext_iff.mp hσ k
    simpa [Nat.card_eq_fintype_card] using this
  have hcard : (Finset.univ.image σ : Finset ℕ).card = (Finset.univ : Finset α).card := by
    rw [himg]; simp
  simpa using Finset.card_image_iff.mp hcard

private lemma ext_finite {α : Type*} [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Finite := by
  apply Set.Finite.of_finite_image (f := fun σ : α →o ℕ => (σ : α → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : α => Set.finite_Icc 1 (Nat.card α)))
    rintro _ ⟨σ, hσ, rfl⟩ x _
    exact ext_mem_Icc hσ x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private lemma ext_nonempty (α : Type*) [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Nonempty := by
  have : Finite (LinearExtension α) := inferInstanceAs (Finite α)
  haveI : Fintype (LinearExtension α) := Fintype.ofFinite (LinearExtension α)
  let e : LinearExtension α ≃o Fin (Fintype.card (LinearExtension α)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  have hc : Nat.card α = Fintype.card (LinearExtension α) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, ?_⟩, ?_⟩
  · intro a b hab
    exact Nat.add_le_add_right (Fin.val_fin_le.mpr (e.monotone (toLinearExtension.monotone hab))) 1
  · show Set.range _ = _
    ext k
    simp only [Set.mem_range, Set.mem_Icc, hc]
    constructor
    · rintro ⟨a, rfl⟩
      have := (e (toLinearExtension a)).isLt
      change 1 ≤ (e (toLinearExtension a) : ℕ) + 1 ∧
        (e (toLinearExtension a) : ℕ) + 1 ≤ Fintype.card (LinearExtension α)
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card (LinearExtension α) := by omega
      refine ⟨(e.symm ⟨k - 1, hlt⟩ : LinearExtension α), ?_⟩
      change (e (e.symm ⟨k - 1, hlt⟩) : ℕ) + 1 = k
      rw [OrderIso.apply_symm_apply]
      dsimp only
      omega

private lemma nonrigid_balanced {P : Type} [Finite P] [PartialOrder P]
    (φ : P ≃o P) (x₀ : P) (hmove : φ x₀ ≠ x₀)
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  haveI : Fintype P := Fintype.ofFinite P
  have hEeq : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hEeq
  have hfin : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := ext_finite
  let E := hfin.toFinset
  have hmemE : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P) := fun σ => by simp [E]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard = E.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hEpos : 0 < E.card := by
    rw [← hEcard]
    exact (Set.ncard_pos hfin).mpr (ext_nonempty P)
  by_contra hno
  push Not at hno
  let cnt : P → P → ℕ := fun a b => (E.filter fun σ => σ a < σ b).card
  let maj : P → P → Prop := fun a b => 2 * E.card < 3 * cnt a b
  have hcnt_sum : ∀ a b : P, a ≠ b → cnt a b + cnt b a = E.card := by
    intro a b hab
    have hdisj : Disjoint (E.filter fun σ => σ a < σ b) (E.filter fun σ => σ b < σ a) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext σ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : σ a ≠ σ b := fun heq => hab (ext_injective ((hmemE σ).mp h) heq)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hnot_bal : ∀ a b : P, 3 * cnt a b < E.card ∨ 2 * E.card < 3 * cnt a b := by
    intro a b
    by_contra h
    push Not at h
    have hAcard : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ a < σ b}).ncard = cnt a b := by
      have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ a < σ b} =
          ((E.filter fun σ => σ a < σ b) : Set (P →o ℕ)) := by ext σ; simp [E]
      rw [hsub, Set.ncard_coe_finset]
    apply hno a b
    rw [hAcard, hEcard]
    have hEq_pos : (0 : ℚ) < (E.card : ℚ) := by exact_mod_cast hEpos
    constructor
    · rw [le_div_iff₀ hEq_pos]
      have : (E.card : ℚ) ≤ 3 * (cnt a b : ℚ) := by exact_mod_cast h.1
      linarith
    · rw [div_le_iff₀ hEq_pos]
      have : 3 * (cnt a b : ℚ) ≤ 2 * (E.card : ℚ) := by exact_mod_cast h.2
      linarith
  have hmaj_total : ∀ a b : P, a ≠ b → maj a b ∨ maj b a := by
    intro a b hab
    have hsum := hcnt_sum a b hab
    rcases hnot_bal a b with h1 | h2
    · exact Or.inr (by dsimp only [maj]; omega)
    · exact Or.inl h2
  have hmaj_irrefl : ∀ a : P, ¬ maj a a := by
    intro a h
    have h0 : cnt a a = 0 := by simp [cnt]
    dsimp only [maj] at h; omega
  have hmaj_asymm : ∀ a b : P, maj a b → ¬ maj b a := by
    intro a b hab hba
    have hne : a ≠ b := fun h => hmaj_irrefl a (h ▸ hab)
    have hsum := hcnt_sum a b hne
    dsimp only [maj] at hab hba; omega
  have hmaj_trans : ∀ a b c : P, maj a b → maj b c → maj a c := by
    intro a b c hab hbc
    have hac_ne : a ≠ c := fun h => hmaj_asymm a b hab (h ▸ hbc)
    rcases hmaj_total a c hac_ne with hac | hca
    · exact hac
    · exfalso
      have hsum_le : cnt a b + cnt b c + cnt c a ≤ 2 * E.card := by
        have hpt : ∀ σ ∈ E,
            (if σ a < σ b then 1 else 0) + (if σ b < σ c then 1 else 0) +
            (if σ c < σ a then 1 else 0) ≤ 2 := by
          intro σ _
          split_ifs <;> omega
        have hsum := Finset.sum_le_sum hpt
        simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
          smul_eq_mul] at hsum
        dsimp only [cnt]
        omega
      dsimp only [maj] at hab hbc hca
      omega
  have hcnt_φ : ∀ a b : P, cnt (φ a) (φ b) = cnt a b := by
    intro a b
    dsimp only [cnt]
    refine Finset.card_bij (fun σ _ => σ.comp (φ : P →o P)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter] at hσ ⊢
      refine ⟨(hmemE _).mpr ?_, hσ.2⟩
      change Set.range (σ ∘ φ) = Set.Icc 1 (Nat.card P)
      rw [Set.range_comp, φ.surjective.range_eq, Set.image_univ]
      exact (hmemE σ).mp hσ.1
    · intro σ₁ _ σ₂ _ h
      ext u
      have := DFunLike.congr_fun h (φ.symm u)
      simpa using this
    · intro τ hτ
      simp only [Finset.mem_filter] at hτ
      refine ⟨τ.comp (φ.symm : P →o P), ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨(hmemE _).mpr ?_, ?_⟩
        · change Set.range (τ ∘ φ.symm) = Set.Icc 1 (Nat.card P)
          rw [Set.range_comp, φ.symm.surjective.range_eq, Set.image_univ]
          exact (hmemE τ).mp hτ.1
        · change τ (φ.symm (φ a)) < τ (φ.symm (φ b))
          simpa using hτ.2
      · ext u; change τ (φ.symm (φ u)) = τ u; simp
  have hmaj_φ : ∀ a b : P, maj a b → maj (φ a) (φ b) := by
    intro a b h; dsimp only [maj]; rw [hcnt_φ]; exact h
  -- Direct finite-pigeonhole cycle contradiction
  have hno_step : ∀ (f : P → P), (∀ a b, maj a b → maj (f a) (f b)) →
      ∀ x : P, ¬ maj x (f x) := by
    intro f hf x hx
    have hiter : ∀ k : ℕ, 1 ≤ k → maj x (f^[k] x) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simpa using hx
        · have h1 := ih (by omega)
          have h2 : maj (f x) (f^[k + 1] x) := by
            rw [Function.iterate_succ_apply']
            exact hf x (f^[k] x) h1
          exact hmaj_trans x (f x) (f^[k + 1] x) hx h2
    have hex_eq : ∃ i j : ℕ, i < j ∧ f^[i] x = f^[j] x := by
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f^[k] x)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, hgt, heq.symm⟩
    rcases hex_eq with ⟨i, j, hij, heq⟩
    have hcycle : maj (f^[i] x) (f^[j - i] (f^[i] x)) := by
      have h1 := hiter (j - i) (by omega)
      -- Apply hf i times
      have hpow : ∀ m : ℕ, ∀ a b : P, maj a b → maj (f^[m] a) (f^[m] b) := by
        intro m
        induction m with
        | zero => intro a b h; exact h
        | succ m ihm =>
          intro a b h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hf _ _ (ihm a b h)
      have h2 := hpow i x (f^[j - i] x) h1
      rw [← Function.iterate_add_apply, Nat.add_comm i (j - i), Function.iterate_add_apply] at h2
      exact h2
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hij), ← heq] at hcycle
    exact hmaj_irrefl _ hcycle
  rcases hmaj_total x₀ (φ x₀) hmove.symm with h1 | h2
  · exact hno_step φ hmaj_φ x₀ h1
  · have hmaj_φinv : ∀ a b : P, maj a b → maj (φ.symm a) (φ.symm b) := by
      intro a b hab
      have h := hmaj_φ (φ.symm a) (φ.symm b)
      -- Actually cnt (φ.symm a) (φ.symm b) = cnt a b via hcnt_φ
      have hc : cnt (φ.symm a) (φ.symm b) = cnt a b := by
        have := hcnt_φ (φ.symm a) (φ.symm b)
        simpa using this.symm
      dsimp only [maj] at hab ⊢; rw [hc]; exact hab
    have h3 : maj (φ x₀) (φ.symm (φ x₀)) := by simpa using h2
    exact hno_step φ.symm hmaj_φinv (φ x₀) h3

private lemma orderIsoOfFin_val_eq_card_lt (S : Finset ℕ) (N : ℕ) (hN : S.card = N) (a : Fin N) :
    a.val = (S.filter fun m => m < (S.orderIsoOfFin hN a : ℕ)).card := by
  let iso := S.orderIsoOfFin hN
  have h1 : (S.filter fun m => m < (iso a : ℕ)) =
      (Finset.univ.filter fun b : Fin N => b < a).image (fun b => (iso b : ℕ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmS, hmlt⟩
      refine ⟨iso.symm ⟨m, hmS⟩, ?_, congrArg Subtype.val (OrderIso.apply_symm_apply iso ⟨m, hmS⟩)⟩
      have hlt' : iso (iso.symm ⟨m, hmS⟩) < iso a := by
        rw [OrderIso.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hmlt
      exact iso.strictMono.lt_iff_lt.mp hlt'
    · rintro ⟨b, hba, rfl⟩
      exact ⟨(iso b).2, Subtype.mk_lt_mk.mp (iso.strictMono hba)⟩
  rw [h1, Finset.card_image_of_injective _ (fun b₁ b₂ h => iso.injective (Subtype.ext h))]
  have h2 : (Finset.univ.filter fun b : Fin N => b < a).image Fin.val = Finset.range a.val := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨b, hb, rfl⟩; exact hb
    · intro hk; exact ⟨⟨k, lt_trans hk a.isLt⟩, hk, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, h2, Finset.card_range]

private lemma stable_sort_prob {P : Type} [Finite P] [PartialOrder P]
    {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    total_ext.ncard ≤
      Nat.choose (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z})
        (Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y}) *
      {σ ∈ total_ext | σ x < σ y}.ncard := by
  haveI : Fintype P := Fintype.ofFinite P
  have hEeq : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hEeq
  have hfin : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := ext_finite
  let E := hfin.toFinset
  have hmemE : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P) := fun σ => by simp [E]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard = E.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let Exy := E.filter fun σ => σ x < σ y
  have hExy_card : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}).ncard = Exy.card := by
    have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y} = (Exy : Set (P →o ℕ)) := by
      ext σ; simp [Exy, E]
    rw [hsub, Set.ncard_coe_finset]
  let L : Finset P := Finset.univ.filter fun z : P => z ≤ x ∧ ¬ z ≤ y
  let R : Finset P := Finset.univ.filter fun z : P => y ≤ z ∧ ¬ x ≤ z
  have hLeq : {z : P | z ≤ x ∧ ¬ z ≤ y} = (L : Set P) := by ext z; simp [L]
  have hReq : {z : P | y ≤ z ∧ ¬ x ≤ z} = (R : Set P) := by ext z; simp [R]
  rw [hEcard, hExy_card, hLeq, hReq, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have hLR_disj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro z hzL hzR
    exact hyx (le_trans (Finset.mem_filter.mp hzR).2.1 (Finset.mem_filter.mp hzL).2.1)
  let U : Finset P := L ∪ R
  have hUcard : U.card = L.card + R.card := Finset.card_union_of_disjoint hLR_disj
  have hxL : x ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩
  have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hxy⟩
  let idxL : (P →o ℕ) → P → ℕ := fun σ u => (L.filter fun w => σ w < σ u).card
  let idxR : (P →o ℕ) → P → ℕ := fun σ u => (R.filter fun w => σ w < σ u).card
  let idxU : (P →o ℕ) → P → ℕ := fun σ u => (U.filter fun w => σ w < σ u).card
  have hidxL_lt : ∀ σ u, u ∈ L → idxL σ u < L.card := fun σ u hu =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ L, fun h => by
      have : u ∈ L.filter fun w => σ w < σ u := h.symm ▸ hu
      exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
  have hidxR_lt : ∀ σ u, u ∈ R → idxR σ u < R.card := fun σ u hu =>
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ R, fun h => by
      have : u ∈ R.filter fun w => σ w < σ u := h.symm ▸ hu
      exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
  have hidxU_lt : ∀ σ u, u ∈ U → idxU σ u < L.card + R.card := fun σ u hu => by
    rw [← hUcard]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ U, fun h => by
      have : u ∈ U.filter fun w => σ w < σ u := h.symm ▸ hu
      exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
  -- For each σ ∈ E, build the stably sorted extension τ ∈ Exy and pattern B ∈ powersetCard L.card
  let N : ℕ := L.card + R.card
  let Pat := (Finset.univ : Finset (Fin N)).powersetCard L.card
  have hPat_card : Pat.card = Nat.choose N L.card := by
    simp [Pat, Finset.card_powersetCard, Fintype.card_fin]
  have hex_sort : ∀ σ ∈ E,
      ∃ τ ∈ Exy, ∃ B ∈ Pat,
        (U.image τ = U.image σ) ∧
        (∀ u, u ∉ U → τ u = σ u) ∧
        (∀ u ∈ L, idxL τ u = idxL σ u) ∧
        (∀ u ∈ R, idxR τ u = idxR σ u) ∧
        (B = L.image fun l => if h : l ∈ U then ⟨idxU σ l, hidxU_lt σ l h⟩ else ⟨0, by
          have : 0 < L.card := Finset.card_pos.mpr ⟨x, hxL⟩; omega⟩) := by
    intro σ hσ
    have hσr := (hmemE σ).mp hσ
    have hinj := ext_injective hσr
    let SU : Finset ℕ := U.image σ
    have hSU_card : SU.card = N := by
      rw [Finset.card_image_of_injective U hinj, hUcard]
    let iso : Fin N ≃o SU := SU.orderIsoOfFin hSU_card
    have hiso_at_U : ∀ u (hu : u ∈ U), (iso ⟨idxU σ u, hidxU_lt σ u hu⟩ : ℕ) = σ u := by
      intro u hu
      have hmem : σ u ∈ SU := Finset.mem_image_of_mem σ hu
      let a : Fin N := iso.symm ⟨σ u, hmem⟩
      have ha_eq : (iso a : ℕ) = σ u := congrArg Subtype.val (OrderIso.apply_symm_apply iso ⟨σ u, hmem⟩)
      have ha_val : a.val = idxU σ u := by
        rw [orderIsoOfFin_val_eq_card_lt SU N hSU_card a, ha_eq]
        dsimp only [SU, idxU]
        have himg : (U.filter fun w => σ w < σ u).image σ = (U.image σ).filter fun m => m < σ u := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨w, ⟨hwU, hwu⟩, rfl⟩; exact ⟨⟨w, hwU, rfl⟩, hwu⟩
          · rintro ⟨⟨w, hwU, rfl⟩, hwu⟩; exact ⟨w, ⟨hwU, hwu⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
      have hfin : (⟨idxU σ u, hidxU_lt σ u hu⟩ : Fin N) = a := Fin.ext ha_val.symm
      rw [hfin, ha_eq]
    have hiso_lt_out : ∀ (j : Fin N) (a : P), a ∉ U →
        ((iso j : ℕ) < σ a ↔ j.val < (U.filter fun u => σ u < σ a).card) := by
      intro j a haU
      have ha_nSU : σ a ∉ SU := by
        intro hm
        rcases Finset.mem_image.mp hm with ⟨u, huU, hueq⟩
        exact haU (hinj hueq ▸ huU)
      have hSU_lt : (SU.filter fun m => m < σ a).card = (U.filter fun u => σ u < σ a).card := by
        have himg : (U.filter fun u => σ u < σ a).image σ = SU.filter fun m => m < σ a := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, SU]
          constructor
          · rintro ⟨u, ⟨huU, hua⟩, rfl⟩; exact ⟨⟨u, huU, rfl⟩, hua⟩
          · rintro ⟨⟨u, huU, rfl⟩, hua⟩; exact ⟨u, ⟨huU, hua⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ hinj]
      rw [← hSU_lt]
      constructor
      · intro hlt
        rw [orderIsoOfFin_val_eq_card_lt SU N hSU_card j]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_trans (Finset.mem_filter.mp hm).2 hlt⟩,
           fun h => by
             have : (iso j : ℕ) ∈ SU.filter fun m => m < σ a := Finset.mem_filter.mpr ⟨(iso j).2, hlt⟩
             rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
      · intro hlt
        by_contra hge
        have hgt : σ a < (iso j : ℕ) := lt_of_le_of_ne (not_lt.mp hge) (fun h => ha_nSU (h ▸ (iso j).2))
        have hsub : (SU.filter fun m => m < σ a) ⊆ (SU.filter fun m => m < (iso j : ℕ)) :=
          fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_trans (Finset.mem_filter.mp hm).2 hgt⟩
        have hle := Finset.card_le_card hsub
        rw [← orderIsoOfFin_val_eq_card_lt SU N hSU_card j] at hle
        omega
    let f : P → ℕ := fun u =>
      if hL : u ∈ L then (iso ⟨idxL σ u, lt_of_lt_of_le (hidxL_lt σ u hL) (Nat.le_add_right _ _)⟩ : ℕ)
      else if hR : u ∈ R then (iso ⟨L.card + idxR σ u, Nat.add_lt_add_left (hidxR_lt σ u hR) L.card⟩ : ℕ)
      else σ u
    have hf_L_le : ∀ a ∈ L, f a ≤ σ a := by
      intro a haL
      have haU : a ∈ U := Finset.mem_union_left R haL
      simp only [f, haL, ↓reduceDIte]
      rw [← hiso_at_U a haU]
      have hle : idxL σ a ≤ idxU σ a := Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
      exact Subtype.mk_le_mk.mp (iso.monotone (Fin.mk_le_mk.mpr hle))
    have hf_R_ge : ∀ b ∈ R, σ b ≤ f b := by
      intro b hbR
      have hbU : b ∈ U := Finset.mem_union_right L hbR
      have hbL : b ∉ L := Finset.disjoint_right.mp hLR_disj hbR
      simp only [f, hbL, hbR, ↓reduceDIte]
      rw [← hiso_at_U b hbU]
      have hle : idxU σ b ≤ L.card + idxR σ b := by
        dsimp only [idxU, idxR, U]
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLR_disj)]
        exact Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ L)) _
      exact Subtype.mk_le_mk.mp (iso.monotone (Fin.mk_le_mk.mpr hle))
    have hf_mono : Monotone f := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hab_lt : σ a < σ b := lt_of_le_of_ne (σ.monotone hab) (fun h => hlt.ne (hinj h))
        by_cases haL : a ∈ L <;> by_cases hbL : b ∈ L
        · simp only [f, haL, hbL, ↓reduceDIte]
          have hsub : (L.filter fun w => σ w < σ a) ⊂ (L.filter fun w => σ w < σ b) :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hab_lt⟩,
               fun h => by
                 have : a ∈ L.filter fun w => σ w < σ b := Finset.mem_filter.mpr ⟨haL, hab_lt⟩
                 rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
          exact le_of_lt (Subtype.mk_lt_mk.mp (iso.strictMono (Fin.mk_lt_mk.mpr (Finset.card_lt_card hsub))))
        · by_cases hbR : b ∈ R
          · simp only [f, haL, hbL, hbR, ↓reduceDIte]
            have hlt_idx : idxL σ a < L.card + idxR σ b := lt_of_lt_of_le (hidxL_lt σ a haL) (Nat.le_add_right _ _)
            exact le_of_lt (Subtype.mk_lt_mk.mp (iso.strictMono (Fin.mk_lt_mk.mpr hlt_idx)))
          · have hbU : b ∉ U := fun h => (Finset.mem_union.mp h).elim hbL hbR
            have hfb : f b = σ b := by simp [f, hbL, hbR]
            rw [hfb]
            exact le_trans (hf_L_le a haL) hab_lt.le
        · by_cases haR : a ∈ R
          · exact absurd (le_trans (Finset.mem_filter.mp haR).2.1 (le_trans hab (Finset.mem_filter.mp hbL).2.1)) hyx
          · have haU : a ∉ U := fun h => (Finset.mem_union.mp h).elim haL haR
            have hfa : f a = σ a := by simp [f, haL, haR]
            rw [hfa]
            simp only [f, hbL, ↓reduceDIte]
            -- Since a < b ≤ x and a ∉ L, we must have a ≤ y, so a < r for every r ∈ R!
            have hay : a ≤ y := by
              by_contra hnay
              exact haL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans hab (Finset.mem_filter.mp hbL).2.1, hnay⟩)
            have hU_sub_L : (U.filter fun u => σ u < σ a) ⊆ (L.filter fun l => σ l < σ b) := by
              intro u hu
              have huU : u ∈ U := (Finset.mem_filter.mp hu).1
              have hua : σ u < σ a := (Finset.mem_filter.mp hu).2
              rcases Finset.mem_union.mp huU with huL | huR
              · exact Finset.mem_filter.mpr ⟨huL, lt_trans hua hab_lt⟩
              · have hau : a ≤ u := le_trans hay (Finset.mem_filter.mp huR).2.1
                have := σ.monotone hau; omega
            have hle := Finset.card_le_card hU_sub_L
            have hnotlt : ¬ (iso ⟨idxL σ b, lt_of_lt_of_le (hidxL_lt σ b hbL) (Nat.le_add_right _ _)⟩ : ℕ) < σ a := by
              rw [hiso_lt_out _ a haU]; dsimp only [idxL] at *; omega
            exact not_lt.mp hnotlt
        · by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
          · simp only [f, haL, hbL, haR, hbR, ↓reduceDIte]
            have hsub : (R.filter fun w => σ w < σ a) ⊂ (R.filter fun w => σ w < σ b) :=
              Finset.ssubset_iff_subset_ne.mpr
                ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hab_lt⟩,
                 fun h => by
                   have : a ∈ R.filter fun w => σ w < σ b := Finset.mem_filter.mpr ⟨haR, hab_lt⟩
                   rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩
            exact le_of_lt (Subtype.mk_lt_mk.mp (iso.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Finset.card_lt_card hsub) L.card))))
          · have hbU : b ∉ U := fun h => (Finset.mem_union.mp h).elim hbL hbR
            have hfb : f b = σ b := by simp [f, hbL, hbR]
            rw [hfb]
            simp only [f, haL, haR, ↓reduceDIte]
            -- Since y ≤ a < b and b ∉ R, we must have x ≤ b, so l < b for every l ∈ L!
            have hxb : x ≤ b := by
              by_contra hnxb
              exact hbR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp haR).2.1 hab, hnxb⟩)
            have hL_lt_b : ∀ l ∈ L, σ l < σ b := by
              intro l hlL
              have hlb : l ≤ b := le_trans (Finset.mem_filter.mp hlL).2.1 hxb
              have hne : l ≠ b := fun h => hbU (h ▸ Finset.mem_union_left R hlL)
              exact lt_of_le_of_ne (σ.monotone hlb) (fun h => hne (hinj h))
            have hcnt_b : (U.filter fun u => σ u < σ b).card = L.card + (R.filter fun r => σ r < σ b).card := by
              dsimp only [U]
              rw [Finset.filter_union, Finset.card_union_of_disjoint
                (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLR_disj)]
              congr 1
              have : (L.filter fun l => σ l < σ b) = L := Finset.filter_true_of_mem hL_lt_b
              rw [this]
            have hR_lt : idxR σ a < (R.filter fun r => σ r < σ b).card :=
              Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                ⟨fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, lt_trans (Finset.mem_filter.mp hr).2 hab_lt⟩,
                 fun h => by
                   have : a ∈ R.filter fun r => σ r < σ b := Finset.mem_filter.mpr ⟨haR, hab_lt⟩
                   rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
            exact le_of_lt ((hiso_lt_out _ b hbU).mpr (by dsimp only; omega))
          · have hfa : f a = σ a := by simp [f, haL, haR]
            rw [hfa]
            exact le_trans hab_lt.le (hf_R_ge b hbR)
          · simp only [f, haL, hbL, haR, hbR, ↓reduceDIte]
            exact hab_lt.le
    -- Image of U under f equals SU = U.image σ, so range f = range σ = Icc 1 |P|
    have hf_U_img : U.image f = SU := by
      have hidxL_img : L.image (idxL σ) = Finset.range L.card := by
        refine Finset.eq_of_subset_of_card_le
          (fun a ha => by rcases Finset.mem_image.mp ha with ⟨l, hl, rfl⟩; exact Finset.mem_range.mpr (hidxL_lt σ l hl)) ?_
        rw [Finset.card_range, Finset.card_image_of_injOn]
        intro l₁ hl₁ l₂ hl₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
        · have : idxL σ l₁ < idxL σ l₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
             fun h => by have : l₁ ∈ L.filter fun w => σ w < σ l₂ := Finset.mem_filter.mpr ⟨hl₁, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
        · have : idxL σ l₂ < idxL σ l₁ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩,
             fun h => by have : l₂ ∈ L.filter fun w => σ w < σ l₁ := Finset.mem_filter.mpr ⟨hl₂, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      have hidxR_img : R.image (idxR σ) = Finset.range R.card := by
        refine Finset.eq_of_subset_of_card_le
          (fun a ha => by rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩; exact Finset.mem_range.mpr (hidxR_lt σ r hr)) ?_
        rw [Finset.card_range, Finset.card_image_of_injOn]
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (hinj h)) with hlt | hgt
        · have : idxR σ r₁ < idxR σ r₂ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
             fun h => by have : r₁ ∈ R.filter fun w => σ w < σ r₂ := Finset.mem_filter.mpr ⟨hr₁, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
        · have : idxR σ r₂ < idxR σ r₁ := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩,
             fun h => by have : r₂ ∈ R.filter fun w => σ w < σ r₁ := Finset.mem_filter.mpr ⟨hr₂, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      ext m
      constructor
      · intro hm
        rcases Finset.mem_image.mp hm with ⟨u, huU, rfl⟩
        rcases Finset.mem_union.mp huU with huL | huR
        · simp only [f, huL, ↓reduceDIte]; exact (iso _).2
        · have huL : u ∉ L := Finset.disjoint_right.mp hLR_disj huR
          simp only [f, huL, huR, ↓reduceDIte]; exact (iso _).2
      · intro hmSU
        let a : Fin N := iso.symm ⟨m, hmSU⟩
        have ha_eq : (iso a : ℕ) = m := congrArg Subtype.val (OrderIso.apply_symm_apply iso ⟨m, hmSU⟩)
        by_cases haL : a.val < L.card
        · have hmem : a.val ∈ L.image (idxL σ) := hidxL_img.symm ▸ Finset.mem_range.mpr haL
          rcases Finset.mem_image.mp hmem with ⟨l, hlL, hleq⟩
          refine Finset.mem_image.mpr ⟨l, Finset.mem_union_left R hlL, ?_⟩
          simp only [f, hlL, ↓reduceDIte]
          have hfin : (⟨idxL σ l, lt_of_lt_of_le (hidxL_lt σ l hlL) (Nat.le_add_right _ _)⟩ : Fin N) = a := Fin.ext hleq
          rw [hfin, ha_eq]
        · have hmem : a.val - L.card ∈ R.image (idxR σ) := hidxR_img.symm ▸ Finset.mem_range.mpr (by have := a.isLt; dsimp only [N] at this; omega)
          rcases Finset.mem_image.mp hmem with ⟨r, hrR, hreq⟩
          have hrL : r ∉ L := Finset.disjoint_right.mp hLR_disj hrR
          refine Finset.mem_image.mpr ⟨r, Finset.mem_union_right L hrR, ?_⟩
          simp only [f, hrL, hrR, ↓reduceDIte]
          have hfin : (⟨L.card + idxR σ r, Nat.add_lt_add_left (hidxR_lt σ r hrR) L.card⟩ : Fin N) = a :=
            Fin.ext (by change L.card + idxR σ r = a.val; omega)
          rw [hfin, ha_eq]
    have hf_range : Set.range f = Set.Icc 1 (Nat.card P) := by
      rw [← hσr]
      ext m
      simp only [Set.mem_range]
      constructor
      · rintro ⟨u, rfl⟩
        by_cases huU : u ∈ U
        · have : f u ∈ SU := hf_U_img ▸ Finset.mem_image_of_mem f huU
          rcases Finset.mem_image.mp this with ⟨w, _, hw⟩
          exact ⟨w, hw⟩
        · have huL : u ∉ L := fun h => huU (Finset.mem_union_left R h)
          have huR : u ∉ R := fun h => huU (Finset.mem_union_right L h)
          exact ⟨u, by simp [f, huL, huR]⟩
      · rintro ⟨u, rfl⟩
        by_cases huU : u ∈ U
        · have : σ u ∈ U.image f := hf_U_img.symm ▸ Finset.mem_image_of_mem σ huU
          rcases Finset.mem_image.mp this with ⟨w, _, hw⟩
          exact ⟨w, hw⟩
        · have huL : u ∉ L := fun h => huU (Finset.mem_union_left R h)
          have huR : u ∉ R := fun h => huU (Finset.mem_union_right L h)
          exact ⟨u, by simp [f, huL, huR]⟩
    let τ : P →o ℕ := ⟨f, hf_mono⟩
    have hτExy : τ ∈ Exy := by
      refine Finset.mem_filter.mpr ⟨(hmemE τ).mpr hf_range, ?_⟩
      have hyL : y ∉ L := Finset.disjoint_right.mp hLR_disj hyR
      change f x < f y
      simp only [f, hxL, hyL, hyR, ↓reduceDIte]
      have hlt_idx : idxL σ x < L.card + idxR σ y := lt_of_lt_of_le (hidxL_lt σ x hxL) (Nat.le_add_right _ _)
      exact Subtype.mk_lt_mk.mp (iso.strictMono (Fin.mk_lt_mk.mpr hlt_idx))
    let B : Finset (Fin N) := L.image fun l => if h : l ∈ U then ⟨idxU σ l, hidxU_lt σ l h⟩ else
      ⟨0, by have : 0 < L.card := Finset.card_pos.mpr ⟨x, hxL⟩; omega⟩
    have hB_Pat : B ∈ Pat := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      dsimp only [B]
      rw [Finset.card_image_of_injOn]
      intro l₁ hl₁ l₂ hl₂ heq
      have h1 : l₁ ∈ U := Finset.mem_union_left R hl₁
      have h2 : l₂ ∈ U := Finset.mem_union_left R hl₂
      simp only [h1, h2, ↓reduceDIte] at heq
      have hval : idxU σ l₁ = idxU σ l₂ := congrArg Fin.val heq
      have heq_σ : σ l₁ = σ l₂ := by
        rw [← hiso_at_U l₁ h1, ← hiso_at_U l₂ h2]
        have hfin : (⟨idxU σ l₁, hidxU_lt σ l₁ h1⟩ : Fin N) = ⟨idxU σ l₂, hidxU_lt σ l₂ h2⟩ := Fin.ext hval
        rw [hfin]
      exact hinj heq_σ
    refine ⟨τ, hτExy, B, hB_Pat, hf_U_img, ?_, ?_, ?_, rfl⟩
    · intro u huU
      have huL : u ∉ L := fun h => huU (Finset.mem_union_left R h)
      have huR : u ∉ R := fun h => huU (Finset.mem_union_right L h)
      change f u = σ u; simp [f, huL, huR]
    · intro u huL
      dsimp only [idxL]
      congr 1; ext w
      simp only [Finset.mem_filter]
      refine and_congr_right fun hwL => ?_
      change f w < f u ↔ σ w < σ u
      simp only [f, hwL, huL, ↓reduceDIte]
      rw [Subtype.coe_lt_coe, iso.strictMono.lt_iff_lt, Fin.mk_lt_mk]
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [hinj heq] at hlt; exact lt_irrefl _ hlt
        · have : idxL σ u < idxL σ w := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hgt⟩,
             fun h => by have : u ∈ L.filter fun z => σ z < σ w := Finset.mem_filter.mpr ⟨huL, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      · intro hlt
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩,
           fun h => by have : w ∈ L.filter fun z => σ z < σ u := Finset.mem_filter.mpr ⟨hwL, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
    · intro u huR
      dsimp only [idxR]
      congr 1; ext w
      simp only [Finset.mem_filter]
      refine and_congr_right fun hwR => ?_
      have huL : u ∉ L := Finset.disjoint_right.mp hLR_disj huR
      have hwL : w ∉ L := Finset.disjoint_right.mp hLR_disj hwR
      change f w < f u ↔ σ w < σ u
      simp only [f, hwL, huL, hwR, huR, ↓reduceDIte]
      rw [Subtype.coe_lt_coe, iso.strictMono.lt_iff_lt, Fin.mk_lt_mk, Nat.add_lt_add_iff_left]
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [hinj heq] at hlt; exact lt_irrefl _ hlt
        · have : idxR σ u < idxR σ w := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hgt⟩,
             fun h => by have : u ∈ R.filter fun z => σ z < σ w := Finset.mem_filter.mpr ⟨huR, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      · intro hlt
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩,
           fun h => by have : w ∈ R.filter fun z => σ z < σ u := Finset.mem_filter.mpr ⟨hwR, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
  choose ΦT hΦT_mem ΦB hΦB_mem hΦ_img hΦ_out hΦ_idxL hΦ_idxR hΦ_Bdef using hex_sort
  rw [← hPat_card, mul_comm, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn
    (fun σ => if h : σ ∈ E then (ΦT σ h, ΦB σ h) else (σ, ∅))
    (fun σ hσ => by
      have hσ' : σ ∈ E := Finset.mem_coe.mp hσ
      simp only [hσ', ↓reduceDIte]
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hΦT_mem σ hσ', hΦB_mem σ hσ'⟩)) ?_
  intro σ₁ h₁' σ₂ h₂' heq
  have h₁ : σ₁ ∈ E := Finset.mem_coe.mp h₁'
  have h₂ : σ₂ ∈ E := Finset.mem_coe.mp h₂'
  dsimp only at heq
  simp only [h₁, h₂, ↓reduceDIte, Prod.mk.injEq] at heq
  rcases heq with ⟨hTeq, hBeq⟩
  have hSU_eq : U.image σ₁ = U.image σ₂ := by
    rw [← hΦ_img σ₁ h₁, ← hΦ_img σ₂ h₂, hTeq]
  have hidxL_eq : ∀ u ∈ L, idxL σ₁ u = idxL σ₂ u := fun u hu => by
    rw [← hΦ_idxL σ₁ h₁ u hu, ← hΦ_idxL σ₂ h₂ u hu, hTeq]
  have hidxR_eq : ∀ u ∈ R, idxR σ₁ u = idxR σ₂ u := fun u hu => by
    rw [← hΦ_idxR σ₁ h₁ u hu, ← hΦ_idxR σ₂ h₂ u hu, hTeq]
  have h1_inj := ext_injective ((hmemE σ₁).mp h₁)
  have h2_inj := ext_injective ((hmemE σ₂).mp h₂)
  -- Helper: given same U.image σ₁ = U.image σ₂, idxU σ₁ u = idxU σ₂ u implies σ₁ u = σ₂ u
  have hσ_of_idxU : ∀ u ∈ U, idxU σ₁ u = idxU σ₂ u → σ₁ u = σ₂ u := by
    intro u hu hidx
    let SU := U.image σ₁
    have hSU_card : SU.card = N := by rw [Finset.card_image_of_injective U h1_inj, hUcard]
    let iso := SU.orderIsoOfFin hSU_card
    have hval_eq : ∀ (σ : P →o ℕ) (hσ : σ ∈ E) (himg : U.image σ = SU),
        (iso ⟨idxU σ u, hidxU_lt σ u hu⟩ : ℕ) = σ u := by
      intro σ hσ himg
      have hmem : σ u ∈ SU := himg ▸ Finset.mem_image_of_mem σ hu
      let a : Fin N := iso.symm ⟨σ u, hmem⟩
      have ha_eq : (iso a : ℕ) = σ u := congrArg Subtype.val (OrderIso.apply_symm_apply iso ⟨σ u, hmem⟩)
      have ha_val : a.val = idxU σ u := by
        rw [orderIsoOfFin_val_eq_card_lt SU N hSU_card a, ha_eq]
        dsimp only [idxU]
        have h1 : (U.filter fun w => σ w < σ u).image σ = SU.filter fun m => m < σ u := by
          ext m; simp only [Finset.mem_image, Finset.mem_filter, ← himg]
          constructor
          · rintro ⟨w, ⟨hwU, hwu⟩, rfl⟩; exact ⟨⟨w, hwU, rfl⟩, hwu⟩
          · rintro ⟨⟨w, hwU, rfl⟩, hwu⟩; exact ⟨w, ⟨hwU, hwu⟩, rfl⟩
        rw [← h1, Finset.card_image_of_injective _ (ext_injective ((hmemE σ).mp hσ))]
      have hfin : (⟨idxU σ u, hidxU_lt σ u hu⟩ : Fin N) = a := Fin.ext ha_val.symm
      rw [hfin, ha_eq]
    rw [← hval_eq σ₁ h₁ rfl, ← hval_eq σ₂ h₂ hSU_eq.symm]
    have hfin : (⟨idxU σ₁ u, hidxU_lt σ₁ u hu⟩ : Fin N) = ⟨idxU σ₂ u, hidxU_lt σ₂ u hu⟩ := Fin.ext hidx
    rw [hfin]
  -- Helper: on any subset S (L or R) with same idxU-image and same relative order, idxU σ₁ = idxU σ₂
  have hidxU_eq_of_set : ∀ (S : Finset P) (hSU : S ⊆ U)
      (himg_eq : S.image (fun u => idxU σ₁ u) = S.image (fun u => idxU σ₂ u))
      (hord : ∀ u ∈ S, (S.filter fun w => σ₁ w < σ₁ u).card = (S.filter fun w => σ₂ w < σ₂ u).card),
      ∀ u ∈ S, idxU σ₁ u = idxU σ₂ u := by
    intro S hSU himg_eq hord u huS
    have hlt_iff : ∀ (σ : P →o ℕ) (hσ : σ ∈ E) (a b : P), a ∈ S → b ∈ S →
        (idxU σ a < idxU σ b ↔ σ a < σ b) := by
      intro σ hσ a b ha hb
      have hinj := ext_injective ((hmemE σ).mp hσ)
      constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [hinj heq] at hlt; exact lt_irrefl _ hlt
        · have : idxU σ b < idxU σ a := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩,
             fun h => by have : b ∈ U.filter fun w => σ w < σ a := Finset.mem_filter.mpr ⟨hSU hb, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      · intro hlt
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
           fun h => by have : a ∈ U.filter fun w => σ w < σ b := Finset.mem_filter.mpr ⟨hSU ha, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
    let M := S.image (fun w => idxU σ₁ w)
    have hcnt_M : ∀ (σ : P →o ℕ) (hσ : σ ∈ E) (himg : S.image (fun w => idxU σ w) = M),
        (M.filter fun m => m < idxU σ u).card = (S.filter fun w => σ w < σ u).card := by
      intro σ hσ himg
      have h1 : (S.filter fun w => σ w < σ u).image (fun w => idxU σ w) = M.filter fun m => m < idxU σ u := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, ← himg]
        constructor
        · rintro ⟨w, ⟨hwS, hwu⟩, rfl⟩; exact ⟨⟨w, hwS, rfl⟩, (hlt_iff σ hσ w u hwS huS).mpr hwu⟩
        · rintro ⟨⟨w, hwS, rfl⟩, hwu⟩; exact ⟨w, ⟨hwS, (hlt_iff σ hσ w u hwS huS).mp hwu⟩, rfl⟩
      rw [← h1, Finset.card_image_of_injOn]
      intro a ha b hb heq
      have haS : a ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1
      have hbS : b ∈ S := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (ext_injective ((hmemE σ).mp hσ) h)) with hlt | hgt
      · exact ((hlt_iff σ hσ a b haS hbS).mpr hlt).ne heq
      · exact ((hlt_iff σ hσ b a hbS haS).mpr hgt).ne heq.symm
    have hc1 := hcnt_M σ₁ h₁ rfl
    have hc2 := hcnt_M σ₂ h₂ himg_eq.symm
    have hce : (M.filter fun m => m < idxU σ₁ u).card = (M.filter fun m => m < idxU σ₂ u).card := by
      rw [hc1, hc2, hord u huS]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_card : (M.filter fun m => m < idxU σ₁ u).card < (M.filter fun m => m < idxU σ₂ u).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_trans (Finset.mem_filter.mp hm).2 hlt⟩,
           fun h => by
             have : idxU σ₁ u ∈ M.filter fun m => m < idxU σ₂ u :=
               Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ huS, hlt⟩
             rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
      omega
    · have hlt_card : (M.filter fun m => m < idxU σ₂ u).card < (M.filter fun m => m < idxU σ₁ u).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun m hm => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, lt_trans (Finset.mem_filter.mp hm).2 hgt⟩,
           fun h => by
             have hm2 : idxU σ₂ u ∈ M := by dsimp only [M]; rw [himg_eq]; exact Finset.mem_image_of_mem _ huS
             have : idxU σ₂ u ∈ M.filter fun m => m < idxU σ₁ u :=
               Finset.mem_filter.mpr ⟨hm2, hgt⟩
             rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
      omega
  have hL_img_eq : L.image (fun l => idxU σ₁ l) = L.image (fun l => idxU σ₂ l) := by
    have hB1 := hΦ_Bdef σ₁ h₁
    have hB2 := hΦ_Bdef σ₂ h₂
    have hval_img : ∀ (σ : P →o ℕ) (hσ : σ ∈ E),
        (ΦB σ hσ).image Fin.val = L.image (fun l => idxU σ l) := by
      intro σ hσ
      rw [hΦ_Bdef σ hσ]
      ext m
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨l, hlL, rfl⟩, rfl⟩
        have hlU : l ∈ U := Finset.mem_union_left R hlL
        simp only [hlU, ↓reduceDIte]
        exact ⟨l, hlL, rfl⟩
      · rintro ⟨l, hlL, rfl⟩
        have hlU : l ∈ U := Finset.mem_union_left R hlL
        exact ⟨⟨idxU σ l, hidxU_lt σ l hlU⟩, ⟨l, hlL, by simp [hlU]⟩, rfl⟩
    rw [← hval_img σ₁ h₁, ← hval_img σ₂ h₂, hBeq]
  have hR_img_eq : R.image (fun r => idxU σ₁ r) = R.image (fun r => idxU σ₂ r) := by
    have hU_range : ∀ (σ : P →o ℕ) (hσ : σ ∈ E), U.image (fun u => idxU σ u) = Finset.range N := by
      intro σ hσ
      refine Finset.eq_of_subset_of_card_le
        (fun m hm => by rcases Finset.mem_image.mp hm with ⟨u, huU, rfl⟩; exact Finset.mem_range.mpr (hidxU_lt σ u huU)) ?_
      rw [Finset.card_range, Finset.card_image_of_injOn, hUcard]
      intro a ha b hb heq
      dsimp only at heq
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (ext_injective ((hmemE σ).mp hσ) h)) with hlt | hgt
      · have : idxU σ a < idxU σ b := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
           fun h => by have : a ∈ U.filter fun w => σ w < σ b := Finset.mem_filter.mpr ⟨ha, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
        omega
      · have : idxU σ b < idxU σ a := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩,
           fun h => by have : b ∈ U.filter fun w => σ w < σ a := Finset.mem_filter.mpr ⟨hb, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
        omega
    have hR_sdiff : ∀ (σ : P →o ℕ) (hσ : σ ∈ E),
        R.image (fun r => idxU σ r) = Finset.range N \ L.image (fun l => idxU σ l) := by
      intro σ hσ
      have hdisj : Disjoint (L.image fun l => idxU σ l) (R.image fun r => idxU σ r) := by
        rw [Finset.disjoint_left]
        intro m hL hR
        rcases Finset.mem_image.mp hL with ⟨l, hlL, rfl⟩
        rcases Finset.mem_image.mp hR with ⟨r, hrR, heq⟩
        have hne : l ≠ r := fun h => Finset.disjoint_left.mp hLR_disj hlL (h ▸ hrR)
        rcases lt_or_gt_of_ne (fun h => hne (ext_injective ((hmemE σ).mp hσ) h)) with hlt | hgt
        · have : idxU σ l < idxU σ r := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
             fun h => by have : l ∈ U.filter fun w => σ w < σ r := Finset.mem_filter.mpr ⟨Finset.mem_union_left R hlL, hlt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
        · have : idxU σ r < idxU σ l := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, lt_trans (Finset.mem_filter.mp hw).2 hgt⟩,
             fun h => by have : r ∈ U.filter fun w => σ w < σ l := Finset.mem_filter.mpr ⟨Finset.mem_union_right L hrR, hgt⟩; rw [← h] at this; exact lt_irrefl _ (Finset.mem_filter.mp this).2⟩)
          omega
      have hunion : (L.image fun l => idxU σ l) ∪ (R.image fun r => idxU σ r) = Finset.range N := by
        rw [← Finset.image_union]; exact hU_range σ hσ
      ext m
      simp only [Finset.mem_sdiff]
      constructor
      · intro hmR
        exact ⟨hunion ▸ Finset.mem_union_right _ hmR, Finset.disjoint_right.mp hdisj hmR⟩
      · rintro ⟨hmN, hmL⟩
        rw [← hunion] at hmN
        exact (Finset.mem_union.mp hmN).resolve_left hmL
    rw [hR_sdiff σ₁ h₁, hR_sdiff σ₂ h₂, hL_img_eq]
  ext u
  by_cases huU : u ∈ U
  · rcases Finset.mem_union.mp huU with huL | huR
    · exact hσ_of_idxU u huU (hidxU_eq_of_set L Finset.subset_union_left hL_img_eq hidxL_eq u huL)
    · exact hσ_of_idxU u huU (hidxU_eq_of_set R Finset.subset_union_right hR_img_eq hidxR_eq u huR)
  · rw [← hΦ_out σ₁ h₁ u huU, ← hΦ_out σ₂ h₂ u huU, hTeq]

private lemma small_LR_balanced {P : Type} [Finite P] [PartialOrder P]
    {x y : P} (hxy : ¬ x ≤ y) (hyx : ¬ y ≤ x)
    (h1 : Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z} ≤ 3)
    (h2 : Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} + Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z} ≤ 3)
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ a b : P, ({σ ∈ total_ext | σ a < σ b}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have hEeq : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hEeq
  have hfin : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := ext_finite
  have hEpos : 0 < ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard :=
    (Set.ncard_pos hfin).mpr (ext_nonempty P)
  have hch_le : ∀ a b : ℕ, a + b ≤ 3 → Nat.choose (a + b) a ≤ 3 := by
    intro a b hab
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 := by omega
    interval_cases a <;> interval_cases b <;> simp_all
  have hp1 := stable_sort_prob hxy hyx _ (fun _ => Iff.rfl)
  have hp2 := stable_sort_prob hyx hxy _ (fun _ => Iff.rfl)
  have hc1 := hch_le _ _ h1
  have hc2 := hch_le _ _ h2
  have hlo1 : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard ≤
      3 * {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard :=
    le_trans hp1 (Nat.mul_le_mul_right _ hc1)
  have hlo2 : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard ≤
      3 * {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ y < σ x}.ncard :=
    le_trans hp2 (Nat.mul_le_mul_right _ hc2)
  have hsum : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard +
      {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ y < σ x}.ncard =
      ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard := by
    let E := hfin.toFinset
    have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard = E.card :=
      Set.ncard_eq_toFinset_card _ hfin
    have hA : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard =
        (E.filter fun σ => σ x < σ y).card := by
      have : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y} =
          ((E.filter fun σ => σ x < σ y) : Set (P →o ℕ)) := by ext σ; simp [E]
      rw [this, Set.ncard_coe_finset]
    have hB : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ y < σ x}.ncard =
        (E.filter fun σ => σ y < σ x).card := by
      have : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ y < σ x} =
          ((E.filter fun σ => σ y < σ x) : Set (P →o ℕ)) := by ext σ; simp [E]
      rw [this, Set.ncard_coe_finset]
    rw [hA, hB, hEcard]
    have hdisj : Disjoint (E.filter fun σ => σ x < σ y) (E.filter fun σ => σ y < σ x) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext σ
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : σ x ≠ σ y := fun heq => hxy (le_of_eq (ext_injective (by simpa [E] using h) heq))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  refine ⟨x, y, ?_⟩
  have hEq_pos : (0 : ℚ) < (({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) := by
    exact_mod_cast hEpos
  constructor
  · rw [le_div_iff₀ hEq_pos]
    have : (({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) ≤
        3 * ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard : ℚ) := by
      exact_mod_cast hlo1
    linarith
  · rw [div_le_iff₀ hEq_pos]
    have hhi : 3 * {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard ≤
        2 * ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard := by omega
    have : 3 * ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard : ℚ) ≤
        2 * (({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard : ℚ) := by
      exact_mod_cast hhi
    linarith

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (rigid : ∀ (φ : P ≃o P) (x : P), φ x = x)
    (no_small_LR : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
      3 < Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z} ∨
      3 < Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} + Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z})
    (width_le_two : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (rigid : ∀ (φ : P ≃o P) (x : P), φ x = x)
    (no_small_LR : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
      3 < Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z} ∨
      3 < Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} + Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z})
    (three : ∃ a b c : P, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2.H2 := by
  intro h1 h2 P _ _ not_total _no_swap total_ext total_ext_def
  by_cases hnr : ∃ (φ : P ≃o P) (x : P), φ x ≠ x
  · rcases hnr with ⟨φ, x, hmove⟩
    exact nonrigid_balanced φ x hmove total_ext total_ext_def
  · have hrigid : ∀ (φ : P ≃o P) (x : P), φ x = x := fun φ x => by
      by_contra hne
      exact hnr ⟨φ, x, hne⟩
    by_cases hLR : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x ∧
        Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z} ≤ 3 ∧
        Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} + Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z} ≤ 3
    · rcases hLR with ⟨x, y, hxy, hyx, hs1, hs2⟩
      exact small_LR_balanced hxy hyx hs1 hs2 total_ext total_ext_def
    · have hno_LR : ∀ x y : P, ¬ x ≤ y → ¬ y ≤ x →
          3 < Set.ncard {z : P | z ≤ x ∧ ¬ z ≤ y} + Set.ncard {z : P | y ≤ z ∧ ¬ x ≤ z} ∨
          3 < Set.ncard {z : P | z ≤ y ∧ ¬ z ≤ x} + Set.ncard {z : P | x ≤ z ∧ ¬ y ≤ z} := by
        intro x y hxy hyx
        by_contra h
        push Not at h
        exact hLR ⟨x, y, hxy, hyx, h.1, h.2⟩
      by_cases hw : ∀ a b c : P, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b
      · exact h1 P not_total hrigid hno_LR hw total_ext total_ext_def
      · push Not at hw
        exact h2 P not_total hrigid hno_LR hw total_ext total_ext_def

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1
