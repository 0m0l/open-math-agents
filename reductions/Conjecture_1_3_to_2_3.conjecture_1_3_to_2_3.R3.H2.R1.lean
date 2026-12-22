import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

-- Reduction Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2.R1 of step Conjecture_1_3_to_2_3.conjecture_1_3_to_2_3.R3.H2
-- Credit: @danwahl

/-!
# Structural Reduction of Prime Fat Posets for the 1/3–2/3 Conjecture

Eliminates three structural families directly from `R3.H2` (prime non-total posets with an element
incomparable to at least 7 others):
1. Posets admitting a nontrivial order-automorphism involution swapping two elements `x ≠ y`
   (gives `Pr(x < y) = 1/2`).
2. Posets whose minimal layer `M` has every non-minimal element strictly above more than `|M| / 2`
   members of `M` (proved by prefix exchangeability via a two-element swap involution on `S(σ) ⊆ M`
   and an exact pointwise averaging inequality).
3. Dually, posets whose maximal layer `U` has every non-maximal element strictly below more than
   `|U| / 2` members of `U` (by linear-extension reversal `σ ↦ n + 1 - σ`).

Also establishes `2 ≤ |M|` from primality and non-totality, and splits the remaining swap-free,
sparse-ends, prime fat posets into `H1` (`|M| = 2`) and `H2` (`3 ≤ |M|`).
-/

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1

open Finset OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
open scoped Classical

private lemma swap_balanced {P : Type} [Finite P] [PartialOrder P]
    (φ : P ≃o P) {x y : P} (hxy : x ≠ y) (hφx : φ x = y) (hφy : φ y = x)
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ a b : P, ({σ ∈ total_ext | σ a < σ b}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have hE : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hE
  have hfin : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := linExt_finite
  let E := hfin.toFinset
  have hmemE : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P) := fun σ => by
    simp [E]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard = E.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hEpos : 0 < E.card := by
    rw [← hEcard]
    exact (Set.ncard_pos hfin).mpr (linExt_nonempty P)
  let A := E.filter fun σ => σ x < σ y
  let B := E.filter fun σ => σ y < σ x
  have hAcard : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}).ncard = A.card := by
    have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y} = (A : Set (P →o ℕ)) := by
      ext σ; simp [A, E]
    rw [hsub, Set.ncard_coe_finset]
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hunion : A ∪ B = E := by
    ext σ
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hinj := linExt_injective ((hmemE σ).mp h)
      have hne : σ x ≠ σ y := fun heq => hxy (hinj heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun σ _ => σ.comp (φ : P →o P)) ?_ ?_ ?_
    · intro σ hσ
      simp only [A, B, Finset.mem_filter] at hσ ⊢
      refine ⟨(hmemE _).mpr ?_, ?_⟩
      · change Set.range (σ ∘ φ) = Set.Icc 1 (Nat.card P)
        rw [Set.range_comp, φ.surjective.range_eq, Set.image_univ]
        exact (hmemE σ).mp hσ.1
      · simpa [hφx, hφy] using hσ.2
    · intro σ₁ _ σ₂ _ h
      ext u
      have := DFunLike.congr_fun h (φ.symm u)
      simpa using this
    · intro τ hτ
      simp only [A, B, Finset.mem_filter] at hτ
      refine ⟨τ.comp (φ.symm : P →o P), ?_, ?_⟩
      · simp only [A, Finset.mem_filter]
        refine ⟨(hmemE _).mpr ?_, ?_⟩
        · change Set.range (τ ∘ φ.symm) = Set.Icc 1 (Nat.card P)
          rw [Set.range_comp, φ.symm.surjective.range_eq, Set.image_univ]
          exact (hmemE τ).mp hτ.1
        · have h1 : φ.symm x = y := by rw [← hφy, OrderIso.symm_apply_apply]
          have h2 : φ.symm y = x := by rw [← hφx, OrderIso.symm_apply_apply]
          simpa [h1, h2] using hτ.2
      · ext u; show τ (φ.symm (φ u)) = τ u; simp
  have hsum : A.card + B.card = E.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨x, y, ?_⟩
  rw [hAcard, hEcard]
  have hEq : (E.card : ℚ) ≠ 0 := by exact_mod_cast hEpos.ne'
  have h2A : (2 : ℚ) * (A.card : ℚ) = (E.card : ℚ) := by exact_mod_cast (show 2 * A.card = E.card by omega)
  have hhalf : (A.card : ℚ) / (E.card : ℚ) = 1 / 2 := by
    rw [div_eq_div_iff hEq (by norm_num)]; linarith
  rw [hhalf]
  constructor <;> norm_num

private lemma two_le_minima_of_prime {P : Type} [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a) :
    2 ≤ Set.ncard {m : P | ∀ z : P, ¬ z < m} := by
  haveI : Fintype P := Fintype.ofFinite P
  let M : Finset P := Finset.univ.filter fun m : P => ∀ z : P, ¬ z < m
  have hMeq : {m : P | ∀ z : P, ¬ z < m} = (M : Set P) := by ext m; simp [M]
  rw [hMeq, Set.ncard_coe_finset]
  have hPne : Nonempty P := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact not_total ⟨fun a => IsEmpty.elim h a⟩
  have hMne : M.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_minimal (s := (Finset.univ : Finset P)) Finset.univ_nonempty
    exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => not_le_of_gt hz (hm (Finset.mem_univ z) hz.le)⟩⟩
  by_contra hlt
  have hM1 : M.card = 1 := by have := Finset.card_pos.mpr hMne; omega
  obtain ⟨m₀, hm₀⟩ := Finset.card_eq_one.mp hM1
  have hm₀_le : ∀ x : P, m₀ ≤ x := by
    intro x
    let D := Finset.univ.filter fun y : P => y ≤ x
    have hDne : D.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    obtain ⟨y, hyD, hymin⟩ := Finset.exists_minimal hDne
    have hyx : y ≤ x := (Finset.mem_filter.mp hyD).2
    have hyM : y ∈ M := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hzy => ?_⟩
      exact not_le_of_gt hzy (hymin (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (le_of_lt hzy) hyx⟩) hzy.le)
    rw [hm₀, Finset.mem_singleton] at hyM
    exact hyM ▸ hyx
  have hmod : ∀ z, z ∉ ({m₀}ᶜ : Set P) → ∀ a ∈ ({m₀}ᶜ : Set P), ∀ b ∈ ({m₀}ᶜ : Set P),
      (z < a ↔ z < b) ∧ (a < z ↔ b < z) := by
    intro z hz a ha b hb
    have hzeq : z = m₀ := by simpa using hz
    rw [hzeq]
    have ha' : m₀ < a := lt_of_le_of_ne (hm₀_le a) (Ne.symm ha)
    have hb' : m₀ < b := lt_of_le_of_ne (hm₀_le b) (Ne.symm hb)
    exact ⟨⟨fun _ => hb', fun _ => ha'⟩, ⟨fun h => (lt_asymm ha' h).elim, fun h => (lt_asymm hb' h).elim⟩⟩
  have hne_univ : ({m₀}ᶜ : Set P) ≠ Set.univ := by
    intro h
    have : m₀ ∈ ({m₀}ᶜ : Set P) := h ▸ Set.mem_univ m₀
    exact this rfl
  have hchain := prime ({m₀}ᶜ : Set P) hmod hne_univ
  apply not_total
  refine ⟨fun a b => ?_⟩
  by_cases ha : a = m₀
  · exact Or.inl (ha ▸ hm₀_le b)
  · by_cases hb : b = m₀
    · exact Or.inr (hb ▸ hm₀_le a)
    · exact hchain a ha b hb

private lemma dense_minima_balanced {P : Type} [Finite P] [PartialOrder P]
    (d : ℕ)
    (hM2 : 2 ≤ Set.ncard {m : P | ∀ z : P, ¬ z < m})
    (hd_le_k : d ≤ Set.ncard {m : P | ∀ z : P, ¬ z < m})
    (hd_half : Set.ncard {m : P | ∀ z : P, ¬ z < m} < 2 * d)
    (hd_all : ∀ z : P, (∃ y : P, y < z) → d ≤ Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z})
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  haveI : Fintype P := Fintype.ofFinite P
  have hE : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hE
  have hfin : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := linExt_finite
  let E := hfin.toFinset
  have hmemE : ∀ σ, σ ∈ E ↔ Set.range σ = Set.Icc 1 (Nat.card P) := fun σ => by simp [E]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard = E.card :=
    Set.ncard_eq_toFinset_card _ hfin
  have hEpos : 0 < E.card := by
    rw [← hEcard]
    exact (Set.ncard_pos hfin).mpr (linExt_nonempty P)
  let M : Finset P := Finset.univ.filter fun m : P => ∀ y : P, ¬ y < m
  have hMeq : {m : P | ∀ y : P, ¬ y < m} = (M : Set P) := by ext m; simp [M]
  have hM2' : 2 ≤ M.card := by rw [← Set.ncard_coe_finset, ← hMeq]; exact hM2
  have hd_le_M : d ≤ M.card := by rw [← Set.ncard_coe_finset, ← hMeq]; exact hd_le_k
  have hM_lt : M.card < 2 * d := by rw [← Set.ncard_coe_finset, ← hMeq]; exact hd_half
  have hd2 : 2 ≤ d := by omega
  let S : (P →o ℕ) → Finset P := fun σ => Finset.univ.filter fun x : P => σ x ≤ d
  have hS_sub : ∀ σ ∈ E, S σ ⊆ M := by
    intro σ hσ x hx
    have hx_le : σ x ≤ d := (Finset.mem_filter.mp hx).2
    by_contra hxM
    have hx_nonmin : ∃ y : P, y < x := by
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hxM
      exact hxM
    have hd_z := hd_all x hx_nonmin
    let B : Finset P := M.filter fun m : P => m < x
    have hBeq : {m : P | (∀ y : P, ¬ y < m) ∧ m < x} = (B : Set P) := by
      ext m; simp [B, M]
    have hd_B : d ≤ B.card := by rw [← Set.ncard_coe_finset, ← hBeq]; exact hd_z
    have hinj := linExt_injective ((hmemE σ).mp hσ)
    have himg_sub : B.image σ ⊆ Finset.Icc 1 (σ x - 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hmB, rfl⟩
      have hmx : m < x := (Finset.mem_filter.mp hmB).2
      have h1 : 1 ≤ σ m := (linExt_mem_Icc ((hmemE σ).mp hσ) m).1
      have hle : σ m ≤ σ x := σ.monotone hmx.le
      have hne : σ m ≠ σ x := fun heq => hmx.ne (hinj heq)
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    have hcard_le : B.card ≤ (Finset.Icc 1 (σ x - 1)).card := by
      rw [← Finset.card_image_of_injective B hinj]
      exact Finset.card_le_card himg_sub
    rw [Nat.card_Icc] at hcard_le
    omega
  have hS_card : ∀ σ ∈ E, (S σ).card = d := by
    intro σ hσ
    have hinj := linExt_injective ((hmemE σ).mp hσ)
    have hd_le_P : d ≤ Nat.card P := by
      rw [Nat.card_eq_fintype_card]
      exact le_trans hd_le_M (Finset.card_le_univ M)
    have himg : (S σ).image σ = Finset.Icc 1 d := by
      ext k
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(linExt_mem_Icc ((hmemE σ).mp hσ) x).1, hx⟩
      · rintro ⟨hk1, hkd⟩
        have hmem : k ∈ Set.range σ := by
          rw [(hmemE σ).mp hσ]
          exact ⟨hk1, le_trans hkd hd_le_P⟩
        rcases hmem with ⟨x, rfl⟩
        exact ⟨x, hkd, rfl⟩
    rw [← Finset.card_image_of_injective (S σ) hinj, himg, Nat.card_Icc]
    omega
  let L : Finset P → P → P → ℕ := fun s i j => if j ∈ s then (if i ∈ s then 1 else 2) else 0
  have hL_le_two_lt : ∀ i ∈ M, ∀ j ∈ M, i ≠ j →
      ∑ σ ∈ E, L (S σ) i j ≤ 2 * (E.filter fun σ => σ j < σ i).card := by
    intro i hi j hj hij
    let E1 := E.filter fun σ => j ∈ S σ ∧ i ∉ S σ
    let E2 := E.filter fun σ => j ∈ S σ ∧ i ∈ S σ
    have hsum_eq : ∑ σ ∈ E, L (S σ) i j = 2 * E1.card + E2.card := by
      have hsplit : ∀ σ ∈ E, L (S σ) i j =
          (if j ∈ S σ ∧ i ∉ S σ then 2 else 0) + (if j ∈ S σ ∧ i ∈ S σ then 1 else 0) := by
        intro σ _
        by_cases hjS : j ∈ S σ <;> by_cases hiS : i ∈ S σ <;> simp [L, hjS, hiS]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero,
        mul_one, E1, E2]
      ring
    let E2_lt := E2.filter fun σ => σ j < σ i
    let E2_gt := E2.filter fun σ => σ i < σ j
    have hE2_disj : Disjoint E2_lt E2_gt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hE2_union : E2_lt ∪ E2_gt = E2 := by
      ext σ
      simp only [Finset.mem_union, E2_lt, E2_gt, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hσE : σ ∈ E := (Finset.mem_filter.mp h).1
        have hne : σ j ≠ σ i := fun heq => hij (linExt_injective ((hmemE σ).mp hσE) heq).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hswap_mono : ∀ σ ∈ E2, Monotone (fun u : P => σ (Equiv.swap i j u)) := by
      intro σ hσ u v huv
      rcases eq_or_lt_of_le huv with rfl | hlt
      · exact le_rfl
      · have hσE : σ ∈ E := (Finset.mem_filter.mp hσ).1
        have hjS : j ∈ S σ := (Finset.mem_filter.mp hσ).2.1
        have hiS : i ∈ S σ := (Finset.mem_filter.mp hσ).2.2
        have hvM : v ∉ M := by
          simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not]
          exact ⟨u, hlt⟩
        have hvi : v ≠ i := fun h => hvM (h ▸ hi)
        have hvj : v ≠ j := fun h => hvM (h ▸ hj)
        have hvS : v ∉ S σ := fun hv => hvM (hS_sub σ hσE hv)
        have hv_gt : d < σ v := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvS
          exact hvS
        have hv_eq : Equiv.swap i j v = v := Equiv.swap_apply_of_ne_of_ne hvi hvj
        dsimp only
        rw [hv_eq]
        by_cases hui : u = i
        · subst hui
          rw [Equiv.swap_apply_left]
          have hj_le : σ j ≤ d := (Finset.mem_filter.mp hjS).2
          exact le_of_lt (lt_of_le_of_lt hj_le hv_gt)
        · by_cases huj : u = j
          · subst huj
            rw [Equiv.swap_apply_right]
            have hi_le : σ i ≤ d := (Finset.mem_filter.mp hiS).2
            exact le_of_lt (lt_of_le_of_lt hi_le hv_gt)
          · rw [Equiv.swap_apply_of_ne_of_ne hui huj]
            exact σ.monotone huv
    have hE2_eq : E2_lt.card = E2_gt.card := by
      refine Finset.card_bij
        (fun σ hσ => ⟨fun u => σ (Equiv.swap i j u), hswap_mono σ (Finset.mem_filter.mp hσ).1⟩)
        ?_ ?_ ?_
      · intro σ hσ
        have hσ2 : σ ∈ E2 := (Finset.mem_filter.mp hσ).1
        have hσE : σ ∈ E := (Finset.mem_filter.mp hσ2).1
        have hjS : j ∈ S σ := (Finset.mem_filter.mp hσ2).2.1
        have hiS : i ∈ S σ := (Finset.mem_filter.mp hσ2).2.2
        have hlt : σ j < σ i := (Finset.mem_filter.mp hσ).2
        simp only [E2_gt, E2, S, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨(hmemE _).mpr ?_, ?_, ?_⟩, ?_⟩
        · change Set.range (σ ∘ Equiv.swap i j) = Set.Icc 1 (Nat.card P)
          rw [Set.range_comp, (Equiv.swap i j).surjective.range_eq, Set.image_univ]
          exact (hmemE σ).mp hσE
        · show σ (Equiv.swap i j j) ≤ d
          rw [Equiv.swap_apply_right]
          exact (Finset.mem_filter.mp hiS).2
        · show σ (Equiv.swap i j i) ≤ d
          rw [Equiv.swap_apply_left]
          exact (Finset.mem_filter.mp hjS).2
        · show σ (Equiv.swap i j i) < σ (Equiv.swap i j j)
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact hlt
      · intro σ₁ _ σ₂ _ h
        ext u
        have hu := DFunLike.congr_fun h (Equiv.swap i j u)
        simpa using hu
      · intro τ hτ
        have hτ2 : τ ∈ E2 := (Finset.mem_filter.mp hτ).1
        have hτE : τ ∈ E := (Finset.mem_filter.mp hτ2).1
        have hjS : j ∈ S τ := (Finset.mem_filter.mp hτ2).2.1
        have hiS : i ∈ S τ := (Finset.mem_filter.mp hτ2).2.2
        have hgt : τ i < τ j := (Finset.mem_filter.mp hτ).2
        refine ⟨⟨fun u => τ (Equiv.swap i j u), hswap_mono τ hτ2⟩, ?_, ?_⟩
        · simp only [E2_lt, E2, S, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨(hmemE _).mpr ?_, ?_, ?_⟩, ?_⟩
          · change Set.range (τ ∘ Equiv.swap i j) = Set.Icc 1 (Nat.card P)
            rw [Set.range_comp, (Equiv.swap i j).surjective.range_eq, Set.image_univ]
            exact (hmemE τ).mp hτE
          · show τ (Equiv.swap i j j) ≤ d
            rw [Equiv.swap_apply_right]
            exact (Finset.mem_filter.mp hiS).2
          · show τ (Equiv.swap i j i) ≤ d
            rw [Equiv.swap_apply_left]
            exact (Finset.mem_filter.mp hjS).2
          · show τ (Equiv.swap i j j) < τ (Equiv.swap i j i)
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact hgt
        · ext u; simp
    have hE2_double : E2.card = 2 * E2_lt.card := by
      have h := Finset.card_union_of_disjoint hE2_disj
      rw [hE2_union, hE2_eq] at h
      omega
    have h12_disj : Disjoint E1 E2_lt := by
      rw [Finset.disjoint_left]
      intro σ h1 h2
      have hi1 : i ∉ S σ := (Finset.mem_filter.mp h1).2.2
      have hi2 : i ∈ S σ := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2
      exact hi1 hi2
    have h12_sub : E1 ∪ E2_lt ⊆ E.filter fun σ => σ j < σ i := by
      intro σ hσ
      rcases Finset.mem_union.mp hσ with h1 | h2
      · have hσE : σ ∈ E := (Finset.mem_filter.mp h1).1
        have hjS : j ∈ S σ := (Finset.mem_filter.mp h1).2.1
        have hiS : i ∉ S σ := (Finset.mem_filter.mp h1).2.2
        have hj_le : σ j ≤ d := (Finset.mem_filter.mp hjS).2
        have hi_gt : d < σ i := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hiS
          exact hiS
        exact Finset.mem_filter.mpr ⟨hσE, lt_of_le_of_lt hj_le hi_gt⟩
      · have hσ2 : σ ∈ E2 := (Finset.mem_filter.mp h2).1
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ2).1, (Finset.mem_filter.mp h2).2⟩
    have hcard_le : E1.card + E2_lt.card ≤ (E.filter fun σ => σ j < σ i).card := by
      rw [← Finset.card_union_of_disjoint h12_disj]
      exact Finset.card_le_card h12_sub
    rw [hsum_eq, hE2_double]
    omega
  let w : P → ℕ := fun u => (E.filter fun σ => u ∈ S σ).card
  have hL_symm : ∀ i j : P, w j ≤ w i →
      ∑ σ ∈ E, L (S σ) i j ≤ ∑ σ ∈ E, L (S σ) j i := by
    intro i j hwij
    have hpt : ∀ σ ∈ E, L (S σ) i j + (if i ∈ S σ then 2 else 0) =
        L (S σ) j i + (if j ∈ S σ then 2 else 0) := by
      intro σ _
      by_cases hi : i ∈ S σ <;> by_cases hj : j ∈ S σ <;> simp [L, hi, hj]
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero] at hsum
    change (∑ σ ∈ E, L (S σ) i j) + w i * 2 = (∑ σ ∈ E, L (S σ) j i) + w j * 2 at hsum
    omega
  by_contra hno
  push Not at hno
  have hbound : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → w j ≤ w i →
      3 * (∑ σ ∈ E, L (S σ) i j) < 2 * E.card := by
    intro i hi j hj hij hwij
    by_contra hge
    push Not at hge
    let A := E.filter fun σ => σ j < σ i
    let B := E.filter fun σ => σ i < σ j
    have h1 : ∑ σ ∈ E, L (S σ) i j ≤ 2 * A.card := hL_le_two_lt i hi j hj hij
    have h2 : ∑ σ ∈ E, L (S σ) i j ≤ 2 * B.card :=
      le_trans (hL_symm i j hwij) (hL_le_two_lt j hj i hi hij.symm)
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hAB_union : A ∪ B = E := by
      ext σ
      simp only [Finset.mem_union, A, B, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : σ j ≠ σ i := fun heq => hij (linExt_injective ((hmemE σ).mp h) heq).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
    have hAB_sum : A.card + B.card = E.card := by
      rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
    have hA_lo : E.card ≤ 3 * A.card := by omega
    have hA_hi : 3 * A.card ≤ 2 * E.card := by omega
    have hAcard : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ j < σ i}).ncard = A.card := by
      have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ j < σ i} = (A : Set (P →o ℕ)) := by
        ext σ; simp [A, E]
      rw [hsub, Set.ncard_coe_finset]
    apply hno j i
    rw [hAcard, hEcard]
    have hEq_pos : (0 : ℚ) < (E.card : ℚ) := by exact_mod_cast hEpos
    constructor
    · rw [le_div_iff₀ hEq_pos]
      have : (E.card : ℚ) ≤ 3 * (A.card : ℚ) := by exact_mod_cast hA_lo
      linarith
    · rw [div_le_iff₀ hEq_pos]
      have : 3 * (A.card : ℚ) ≤ 2 * (E.card : ℚ) := by exact_mod_cast hA_hi
      linarith
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hxM, hx_max⟩ := Finset.exists_max_image M w hMne
  have hMx_ne : (M.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hxM]
    omega
  obtain ⟨y, hyMx, hy_max⟩ := Finset.exists_max_image (M.erase x) w hMx_ne
  have hxy : x ≠ y := (Finset.ne_of_mem_erase hyMx).symm
  have hyM : y ∈ M := Finset.mem_of_mem_erase hyMx
  let R := (M.erase x).erase y
  have hR_card : R.card = M.card - 2 := by
    rw [Finset.card_erase_of_mem hyMx, Finset.card_erase_of_mem hxM]
    omega
  have hpt_lower : ∀ σ ∈ E, 2 * d - 2 ≤ d * L (S σ) x y + ∑ j ∈ R, L (S σ) y j := by
    intro σ hσ
    have hSsub := hS_sub σ hσ
    have hScard := hS_card σ hσ
    have hSR_card : (S σ ∩ R).card = d - (if x ∈ S σ then 1 else 0) - (if y ∈ S σ then 1 else 0) := by
      have h1 : S σ ∩ R = ((S σ).erase x).erase y := by
        ext u
        simp only [Finset.mem_inter, R, Finset.mem_erase]
        constructor
        · rintro ⟨huS, huy, hux, _⟩; exact ⟨huy, hux, huS⟩
        · rintro ⟨huy, hux, huS⟩; exact ⟨huS, huy, hux, hSsub huS⟩
      rw [h1]
      by_cases hxS : x ∈ S σ <;> by_cases hyS : y ∈ S σ
      · have hyS' : y ∈ (S σ).erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
        rw [Finset.card_erase_of_mem hyS', Finset.card_erase_of_mem hxS, hScard]
        simp [hxS, hyS]
      · have hyS' : y ∉ (S σ).erase x := fun h => hyS (Finset.mem_of_mem_erase h)
        rw [Finset.erase_eq_of_notMem hyS', Finset.card_erase_of_mem hxS, hScard]
        simp [hxS, hyS]
      · rw [Finset.erase_eq_of_notMem hxS, Finset.card_erase_of_mem hyS, hScard]
        simp [hxS, hyS]
      · rw [Finset.erase_eq_of_notMem hxS, Finset.erase_eq_of_notMem hyS, hScard]
        simp [hxS, hyS]
    by_cases hyS : y ∈ S σ
    · have hsumR : ∑ j ∈ R, L (S σ) y j = (S σ ∩ R).card := by
        have hfun : ∀ j ∈ R, L (S σ) y j = if j ∈ S σ then 1 else 0 := by
          intro j _; by_cases hjS : j ∈ S σ <;> simp [L, hyS, hjS]
        rw [Finset.sum_congr rfl hfun]
        simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const_zero, add_zero]
        have hfilt : (R.filter fun j => j ∈ S σ) = S σ ∩ R := by ext u; simp [and_comm]
        exact congrArg Finset.card hfilt
      rw [hsumR, hSR_card]
      by_cases hxS : x ∈ S σ
      · simp only [L, hyS, hxS, ↓reduceIte]; omega
      · simp only [L, hyS, hxS, ↓reduceIte]; omega
    · have hsumR : ∑ j ∈ R, L (S σ) y j = 2 * (S σ ∩ R).card := by
        have hfun : ∀ j ∈ R, L (S σ) y j = if j ∈ S σ then 2 else 0 := by
          intro j _; by_cases hjS : j ∈ S σ <;> simp [L, hyS, hjS]
        rw [Finset.sum_congr rfl hfun]
        simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul, Finset.sum_const_zero, add_zero]
        have hfilt : (R.filter fun j => j ∈ S σ) = S σ ∩ R := by ext u; simp [and_comm]
        rw [hfilt]; ring
      rw [hsumR, hSR_card]
      by_cases hxS : x ∈ S σ
      · simp only [L, hyS, hxS, ↓reduceIte]; omega
      · simp only [L, hyS, hxS, ↓reduceIte]; omega
  have hsum_lower : (2 * d - 2) * E.card ≤
      d * (∑ σ ∈ E, L (S σ) x y) + ∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j := by
    calc (2 * d - 2) * E.card
        = ∑ _σ ∈ E, (2 * d - 2) := by simp [mul_comm]
      _ ≤ ∑ σ ∈ E, (d * L (S σ) x y + ∑ j ∈ R, L (S σ) y j) := Finset.sum_le_sum hpt_lower
      _ = d * (∑ σ ∈ E, L (S σ) x y) + ∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hxy_bound : 3 * (∑ σ ∈ E, L (S σ) x y) < 2 * E.card :=
    hbound x hxM y hyM hxy (hx_max y hyM)
  have hR_bound : 3 * (∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j) ≤ 2 * R.card * E.card := by
    rw [Finset.mul_sum]
    calc ∑ j ∈ R, 3 * ∑ σ ∈ E, L (S σ) y j
        ≤ ∑ _j ∈ R, (2 * E.card) := by
          refine Finset.sum_le_sum fun j hjR => ?_
          have hjMx : j ∈ M.erase x := Finset.mem_of_mem_erase hjR
          have hjM : j ∈ M := Finset.mem_of_mem_erase hjMx
          have hjy : y ≠ j := (Finset.ne_of_mem_erase hjR).symm
          exact le_of_lt (hbound y hyM j hjM hjy (hy_max j hjMx))
      _ = 2 * R.card * E.card := by simp; ring
  have hstrict : 3 * (2 * d - 2) * E.card < 2 * (d + R.card) * E.card := by
    have h1 : 3 * (2 * d - 2) * E.card ≤
        d * (3 * ∑ σ ∈ E, L (S σ) x y) + 3 * (∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j) := by
      calc 3 * (2 * d - 2) * E.card
          = 3 * ((2 * d - 2) * E.card) := by ring
        _ ≤ 3 * (d * (∑ σ ∈ E, L (S σ) x y) + ∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j) :=
            Nat.mul_le_mul_left 3 hsum_lower
        _ = d * (3 * ∑ σ ∈ E, L (S σ) x y) + 3 * (∑ j ∈ R, ∑ σ ∈ E, L (S σ) y j) := by ring
    have h2 : d * (3 * ∑ σ ∈ E, L (S σ) x y) < d * (2 * E.card) :=
      Nat.mul_lt_mul_of_pos_left hxy_bound (by omega)
    have h3 : d * (2 * E.card) + 2 * R.card * E.card = 2 * (d + R.card) * E.card := by ring
    omega
  have hcancel : 3 * (2 * d - 2) < 2 * (d + R.card) := by
    by_contra h
    push Not at h
    exact absurd hstrict (not_lt.mpr (Nat.mul_le_mul_right E.card h))
  omega

private lemma dense_maxima_balanced {P : Type} [Finite P] [PartialOrder P]
    (d : ℕ)
    (hU2 : 2 ≤ Set.ncard {m : P | ∀ z : P, ¬ m < z})
    (hd_le_k : d ≤ Set.ncard {m : P | ∀ z : P, ¬ m < z})
    (hd_half : Set.ncard {m : P | ∀ z : P, ¬ m < z} < 2 * d)
    (hd_all : ∀ z : P, (∃ y : P, z < y) → d ≤ Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m})
    (total_ext : Set (P →o ℕ))
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)) :
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have hE : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := Set.ext total_ext_def
  subst hE
  have hncard_min : Set.ncard {m : OrderDual P | ∀ z : OrderDual P, ¬ z < m} =
      Set.ncard {m : P | ∀ z : P, ¬ m < z} := by
    rw [← Set.ncard_image_of_injective {m : P | ∀ z : P, ¬ m < z} OrderDual.toDual.injective]
    congr 1
    ext m
    constructor
    · intro hm
      refine ⟨OrderDual.ofDual m, ?_, rfl⟩
      intro z hz
      exact hm (OrderDual.toDual z) hz
    · rintro ⟨a, ha, rfl⟩ z hz
      exact ha (OrderDual.ofDual z) hz
  have hU2' : 2 ≤ Set.ncard {m : OrderDual P | ∀ z : OrderDual P, ¬ z < m} := by
    rw [hncard_min]; exact hU2
  have hd_le_k' : d ≤ Set.ncard {m : OrderDual P | ∀ z : OrderDual P, ¬ z < m} := by
    rw [hncard_min]; exact hd_le_k
  have hd_half' : Set.ncard {m : OrderDual P | ∀ z : OrderDual P, ¬ z < m} < 2 * d := by
    rw [hncard_min]; exact hd_half
  have hd_all' : ∀ z : OrderDual P, (∃ y : OrderDual P, y < z) →
      d ≤ Set.ncard {m : OrderDual P | (∀ y : OrderDual P, ¬ y < m) ∧ m < z} := by
    intro z ⟨y, hy⟩
    have h1 := hd_all (OrderDual.ofDual z) ⟨OrderDual.ofDual y, hy⟩
    have h2 : Set.ncard {m : OrderDual P | (∀ y : OrderDual P, ¬ y < m) ∧ m < z} =
        Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ OrderDual.ofDual z < m} := by
      rw [← Set.ncard_image_of_injective {m : P | (∀ y : P, ¬ m < y) ∧ OrderDual.ofDual z < m} OrderDual.toDual.injective]
      congr 1
      ext m
      constructor
      · rintro ⟨hm, hmz⟩
        refine ⟨OrderDual.ofDual m, ⟨fun a ha => hm (OrderDual.toDual a) ha, hmz⟩, rfl⟩
      · rintro ⟨a, ⟨ha, haz⟩, rfl⟩
        exact ⟨fun b hb => ha (OrderDual.ofDual b) hb, haz⟩
    rw [h2]; exact h1
  let Ed := {ξ : OrderDual P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card (OrderDual P))}
  obtain ⟨x', y', hbal⟩ := dense_minima_balanced (P := OrderDual P) d hU2' hd_le_k' hd_half' hd_all'
    Ed (fun _ => Iff.rfl)
  let rev : (P →o ℕ) → (OrderDual P →o ℕ) := fun σ =>
    ⟨fun u => Nat.card P + 1 - σ (OrderDual.ofDual u),
     fun _ _ huv => Nat.sub_le_sub_left (σ.monotone huv) _⟩
  let revInv : (OrderDual P →o ℕ) → (P →o ℕ) := fun τ =>
    ⟨fun u => Nat.card P + 1 - τ (OrderDual.toDual u),
     fun _ _ huv => Nat.sub_le_sub_left (τ.monotone huv) _⟩
  have hcard_dual : Nat.card (OrderDual P) = Nat.card P := rfl
  have hrev_mem : ∀ σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}, rev σ ∈ Ed := by
    intro σ hσ
    show Set.range (rev σ) = Set.Icc 1 (Nat.card (OrderDual P))
    rw [hcard_dual]
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨u, rfl⟩
      rcases linExt_mem_Icc hσ (OrderDual.ofDual u) with ⟨hu1, hu2⟩
      change 1 ≤ Nat.card P + 1 - σ (OrderDual.ofDual u) ∧ Nat.card P + 1 - σ (OrderDual.ofDual u) ≤ Nat.card P
      omega
    · rintro ⟨hk1, hk2⟩
      have hmem : Nat.card P + 1 - k ∈ Set.range σ := by
        rw [show Set.range σ = Set.Icc 1 (Nat.card P) from hσ]
        exact ⟨by omega, by omega⟩
      rcases hmem with ⟨u, hu⟩
      refine ⟨OrderDual.toDual u, ?_⟩
      change Nat.card P + 1 - σ u = k
      omega
  have hrevInv_mem : ∀ τ ∈ Ed, revInv τ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} := by
    intro τ hτ
    show Set.range (revInv τ) = Set.Icc 1 (Nat.card P)
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨u, rfl⟩
      rcases linExt_mem_Icc hτ (OrderDual.toDual u) with ⟨hu1, hu2⟩
      rw [hcard_dual] at hu2
      change 1 ≤ Nat.card P + 1 - τ (OrderDual.toDual u) ∧ Nat.card P + 1 - τ (OrderDual.toDual u) ≤ Nat.card P
      omega
    · rintro ⟨hk1, hk2⟩
      have hmem : Nat.card P + 1 - k ∈ Set.range τ := by
        rw [show Set.range τ = Set.Icc 1 (Nat.card (OrderDual P)) from hτ, hcard_dual]
        exact ⟨by omega, by omega⟩
      rcases hmem with ⟨u, hu⟩
      refine ⟨OrderDual.ofDual u, ?_⟩
      change Nat.card P + 1 - τ u = k
      omega
  have hrev_inv : ∀ σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}, revInv (rev σ) = σ := by
    intro σ hσ
    ext u
    rcases linExt_mem_Icc hσ u with ⟨hu1, hu2⟩
    change Nat.card P + 1 - (Nat.card P + 1 - σ u) = σ u
    omega
  have hrevInv_inv : ∀ τ ∈ Ed, rev (revInv τ) = τ := by
    intro τ hτ
    ext u
    rcases linExt_mem_Icc hτ u with ⟨hu1, hu2⟩
    rw [hcard_dual] at hu2
    change Nat.card P + 1 - (Nat.card P + 1 - τ u) = τ u
    omega
  have hfinP : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).Finite := linExt_finite
  have hfinD : Ed.Finite := linExt_finite
  have hEd_card : Ed.ncard = ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfinD, Set.ncard_eq_toFinset_card _ hfinP]
    refine Finset.card_bij (fun τ _ => revInv τ) ?_ ?_ ?_
    · intro τ hτ; exact (hfinP.mem_toFinset).mpr (hrevInv_mem τ ((hfinD.mem_toFinset).mp hτ))
    · intro τ₁ h₁ τ₂ h₂ heq
      have := congrArg rev heq
      rw [hrevInv_inv τ₁ ((hfinD.mem_toFinset).mp h₁), hrevInv_inv τ₂ ((hfinD.mem_toFinset).mp h₂)] at this
      exact this
    · intro σ hσ
      refine ⟨rev σ, (hfinD.mem_toFinset).mpr (hrev_mem σ ((hfinP.mem_toFinset).mp hσ)),
        hrev_inv σ ((hfinP.mem_toFinset).mp hσ)⟩
  let x : P := OrderDual.ofDual y'
  let y : P := OrderDual.ofDual x'
  have hsub_card : {τ ∈ Ed | τ x' < τ y'}.ncard =
      {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.ncard := by
    have hfin1 : {τ ∈ Ed | τ x' < τ y'}.Finite := hfinD.subset (fun _ h => h.1)
    have hfin2 : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}.Finite :=
      hfinP.subset (fun _ h => h.1)
    rw [Set.ncard_eq_toFinset_card _ hfin1, Set.ncard_eq_toFinset_card _ hfin2]
    refine Finset.card_bij (fun τ _ => revInv τ) ?_ ?_ ?_
    · intro τ hτ
      have hτ' := (hfin1.mem_toFinset).mp hτ
      refine (hfin2.mem_toFinset).mpr ⟨hrevInv_mem τ hτ'.1, ?_⟩
      rcases linExt_mem_Icc hτ'.1 x' with ⟨hx1, hx2⟩
      rcases linExt_mem_Icc hτ'.1 y' with ⟨hy1, hy2⟩
      rw [hcard_dual] at hx2 hy2
      change Nat.card P + 1 - τ y' < Nat.card P + 1 - τ x'
      have hlt : τ x' < τ y' := hτ'.2
      omega
    · intro τ₁ h₁ τ₂ h₂ heq
      have := congrArg rev heq
      rw [hrevInv_inv τ₁ ((hfin1.mem_toFinset).mp h₁).1, hrevInv_inv τ₂ ((hfin1.mem_toFinset).mp h₂).1] at this
      exact this
    · intro σ hσ
      have hσ' := (hfin2.mem_toFinset).mp hσ
      refine ⟨rev σ, (hfin1.mem_toFinset).mpr ⟨hrev_mem σ hσ'.1, ?_⟩, hrev_inv σ hσ'.1⟩
      rcases linExt_mem_Icc hσ'.1 x with ⟨hx1, hx2⟩
      rcases linExt_mem_Icc hσ'.1 y with ⟨hy1, hy2⟩
      change Nat.card P + 1 - σ y < Nat.card P + 1 - σ x
      have hlt : σ x < σ y := hσ'.2
      omega
  refine ⟨x, y, ?_⟩
  rw [← hsub_card, ← hEd_card]
  exact hbal

def H1 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (no_swap : ¬ ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x)
    (sparse_min : ∃ z : P, (∃ y : P, y < z) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z} ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (sparse_max : ∃ z : P, (∃ y : P, z < y) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m} ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y})
    (two_min : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2)
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

def H2 : Prop := ∀ (P : Type) [Finite P] [PartialOrder P]
    (not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (no_swap : ¬ ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x)
    (sparse_min : ∃ z : P, (∃ y : P, y < z) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z} ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (sparse_max : ∃ z : P, (∃ y : P, z < y) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m} ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y})
    (three_min : 3 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (total_ext : Set <| OrderHom P ℕ)
    (total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3.H2 := by
  intro h1 h2 P _ _ not_total prime fat total_ext total_ext_def
  by_cases hswap : ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x
  · rcases hswap with ⟨φ, x, y, hxy, hφx, hφy⟩
    exact swap_balanced φ hxy hφx hφy total_ext total_ext_def
  · have hM2 : 2 ≤ Set.ncard {m : P | ∀ z : P, ¬ z < m} :=
      two_le_minima_of_prime not_total prime
    have hhas_rel : ∃ y z : P, y < z := by
      by_contra hanti
      push Not at hanti
      have hne : ∃ x y : P, x ≠ y := by
        by_contra h
        push Not at h
        exact not_total ⟨fun a b => Or.inl (by rw [h a b])⟩
      rcases hne with ⟨x, y, hxy⟩
      have hle_eq : ∀ u v : P, u ≤ v ↔ u = v := fun u v =>
        ⟨fun huv => (eq_or_lt_of_le huv).resolve_right (hanti u v), fun h => h ▸ le_rfl⟩
      let φ : P ≃o P :=
        { toEquiv := Equiv.swap x y
          map_rel_iff' := by
            intro u v
            rw [hle_eq, hle_eq]
            exact (Equiv.swap x y).injective.eq_iff }
      exact hswap ⟨φ, x, y, hxy, Equiv.swap_apply_left x y, Equiv.swap_apply_right x y⟩
    by_cases hsp_min : ∃ z : P, (∃ y : P, y < z) ∧
        2 * Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z} ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m}
    · by_cases hsp_max : ∃ z : P, (∃ y : P, z < y) ∧
          2 * Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m} ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y}
      · by_cases h2m : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2
        · exact h1 P not_total prime fat hswap hsp_min hsp_max h2m total_ext total_ext_def
        · exact h2 P not_total prime fat hswap hsp_min hsp_max (by omega) total_ext total_ext_def
      · push Not at hsp_max
        let d := Set.ncard {m : P | ∀ y : P, ¬ m < y} / 2 + 1
        have hU2 : 2 ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y} := by
          have hnt_d : ¬ Std.Total (α := OrderDual P) (· ≤ ·) := fun ht =>
            not_total ⟨fun a b => (ht.total (OrderDual.toDual a) (OrderDual.toDual b)).symm⟩
          have hpr_d : ∀ M : Set (OrderDual P),
              (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
              M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a := by
            intro M hM hne a ha b hb
            let M' : Set P := OrderDual.ofDual '' M
            have hM' : ∀ z, z ∉ M' → ∀ a ∈ M', ∀ b ∈ M', (z < a ↔ z < b) ∧ (a < z ↔ b < z) := by
              intro z hz a' ha' b' hb'
              rcases ha' with ⟨a₀, ha₀, rfl⟩
              rcases hb' with ⟨b₀, hb₀, rfl⟩
              have hzM : OrderDual.toDual z ∉ M := fun hm => hz ⟨OrderDual.toDual z, hm, rfl⟩
              have h := hM (OrderDual.toDual z) hzM a₀ ha₀ b₀ hb₀
              exact ⟨h.2, h.1⟩
            have hne' : M' ≠ Set.univ := by
              intro huniv
              apply hne
              ext u
              simp only [Set.mem_univ, iff_true]
              have : OrderDual.ofDual u ∈ M' := huniv ▸ Set.mem_univ _
              rcases this with ⟨v, hv, hvu⟩
              have : v = u := OrderDual.ofDual.injective hvu
              exact this ▸ hv
            exact (prime M' hM' hne' (OrderDual.ofDual a) ⟨a, ha, rfl⟩ (OrderDual.ofDual b) ⟨b, hb, rfl⟩).symm
          have h2d := two_le_minima_of_prime (P := OrderDual P) hnt_d hpr_d
          have hncard_max : Set.ncard {m : OrderDual P | ∀ z : OrderDual P, ¬ z < m} =
              Set.ncard {m : P | ∀ z : P, ¬ m < z} := by
            rw [← Set.ncard_image_of_injective {m : P | ∀ z : P, ¬ m < z} OrderDual.toDual.injective]
            congr 1
            ext m
            constructor
            · intro hm
              exact ⟨OrderDual.ofDual m, fun z hz => hm (OrderDual.toDual z) hz, rfl⟩
            · rintro ⟨a, ha, rfl⟩ z hz
              exact ha (OrderDual.ofDual z) hz
          rw [← hncard_max]; exact h2d
        have hd_all : ∀ z : P, (∃ y : P, z < y) →
            d ≤ Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m} := fun z hz => by
          have := hsp_max z hz; omega
        have hd_le_U : d ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y} := by
          rcases hhas_rel with ⟨y, z, hyz⟩
          exact le_trans (hd_all y ⟨z, hyz⟩) (Set.ncard_le_ncard (fun m hm => hm.1))
        exact dense_maxima_balanced d hU2 hd_le_U (by omega) hd_all total_ext total_ext_def
    · push Not at hsp_min
      let d := Set.ncard {m : P | ∀ y : P, ¬ y < m} / 2 + 1
      have hd_all : ∀ z : P, (∃ y : P, y < z) →
          d ≤ Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z} := fun z hz => by
        have := hsp_min z hz; omega
      have hd_le_M : d ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m} := by
        rcases hhas_rel with ⟨y, z, hyz⟩
        exact le_trans (hd_all z ⟨y, hyz⟩) (Set.ncard_le_ncard (fun m hm => hm.1))
      exact dense_minima_balanced d hM2 hd_le_M (by omega) hd_all total_ext total_ext_def

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1
