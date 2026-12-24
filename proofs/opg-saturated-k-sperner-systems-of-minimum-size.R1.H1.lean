import OMAReductions.R_opg_saturated_k_sperner_systems_of_minimum_size_R1

-- Step opg-saturated-k-sperner-systems-of-minimum-size.R1.H1: hypothesis H1 of reduction opg-saturated-k-sperner-systems-of-minimum-size.R1
-- Credit: @LordMike
-- Proof: pigeonhole pair not separated by F; middle layer of members with (k-1)/2 members of F below and
-- k-1-(k-1)/2 above (an antichain); covering via S = (T minus y) plus x and saturation (Morrison-Noel-Scott idea).

namespace SpernerRoute

open OMA.S_opg_saturated_k_sperner_systems_of_minimum_size

variable {n : ℕ}

/-- `F` has a chain (under inclusion) of at least `p` members, all strict subsets of `A`. -/
def Below (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) (p : ℕ) : Prop :=
  ∃ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧ p ≤ C.card ∧ ∀ X ∈ C, X ⊂ A

/-- `F` has a chain (under inclusion) of at least `m` members, all strict supersets of `A`. -/
def Above (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) (m : ℕ) : Prop :=
  ∃ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧ m ≤ C.card ∧ ∀ X ∈ C, A ⊂ X

open Classical in
/-- The middle layer: members with `(k-1)/2` members below and `k-1-(k-1)/2` above. -/
noncomputable def layer (k : ℕ) (F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter (fun A => Below F A ((k - 1) / 2) ∧ Above F A (k - 1 - (k - 1) / 2))

/-! ## Leaf lemmas (to be proved) -/

/-- L1. Pigeonhole: two distinct points not separated by any member of `F`.
Sketch: map `x ↦ F.filter (x ∈ ·)` into `F.powerset` (card `2 ^ F.card < n = card univ`),
`Finset.exists_ne_map_eq_of_card_lt_of_maps_to`; then `x ∈ A ↔ y ∈ A` from equality of filters. -/
theorem pair_exists (F : Finset (Finset (Fin n))) (h : 2 ^ F.card < n) :
    ∃ x y : Fin n, x ≠ y ∧ ∀ A ∈ F, (x ∈ A ↔ y ∈ A) := by
  classical
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      F.filter (fun A => x ∈ A) ∈ F.powerset := by
    intro x _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hlt : F.powerset.card < (Finset.univ : Finset (Fin n)).card := by
    simpa using h
  obtain ⟨x, _, y, _, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  refine ⟨x, y, hne, fun A hA => ?_⟩
  constructor
  · intro hx
    have h1 : A ∈ F.filter (fun A => x ∈ A) := Finset.mem_filter.mpr ⟨hA, hx⟩
    rw [heq] at h1
    exact (Finset.mem_filter.mp h1).2
  · intro hy
    have h1 : A ∈ F.filter (fun A => y ∈ A) := Finset.mem_filter.mpr ⟨hA, hy⟩
    rw [← heq] at h1
    exact (Finset.mem_filter.mp h1).2

theorem chain_to_fin_aux1 (C : Finset (Finset (Fin n)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) {X M : Finset (Fin n)} (hX : X ∈ C)
    (hM : M ∈ C) (hne : X ≠ M) (hc : X.card ≤ M.card) : X ⊂ M := by
  rcases hC hX hM hne with h | h
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩
  · exact absurd (Finset.eq_of_subset_of_card_le h hc).symm hne

theorem chain_to_fin_aux2 {m : ℕ} (C : Finset (Finset (Fin n)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) (hcard : C.card = m + 1) :
    ∃ a : Fin (m + 1) → Finset (Fin n), StrictMono a ∧ ∀ t, a t ∈ C := by
  induction m generalizing C with
  | zero =>
    obtain ⟨X, hX⟩ := Finset.card_eq_one.mp hcard
    refine ⟨fun _ => X, fun i j h => ?_, fun t => by simp [hX]⟩
    exfalso
    have := i.isLt
    have := j.isLt
    have : i < j := h
    rw [Fin.lt_def] at this
    omega
  | succ m ih =>
    have hne : C.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image C Finset.card hne
    have hc' : (C.erase M).card = m + 1 := by
      rw [Finset.card_erase_of_mem hM]; omega
    obtain ⟨a', ha', hmem'⟩ := ih (C.erase M)
      (hC.mono (by exact_mod_cast Finset.erase_subset M C)) hc'
    have hlt : ∀ s, a' s ⊂ M := fun s => by
      have h1 := hmem' s
      exact chain_to_fin_aux1 C hC (Finset.mem_of_mem_erase h1) hM (Finset.ne_of_mem_erase h1)
        (hmax _ (Finset.mem_of_mem_erase h1))
    refine ⟨fun t => if h : t.val < m + 1 then a' ⟨t.val, h⟩ else M, ?_, ?_⟩
    · intro s t hst
      have hst' : s.val < t.val := hst
      have hs := s.isLt
      have ht := t.isLt
      have hs' : s.val < m + 1 := by omega
      by_cases ht' : t.val < m + 1
      · simp only [hs', ht', dif_pos]
        exact ha' (by rw [Fin.lt_def]; exact hst')
      · simp only [hs', ht', dif_pos, dif_neg, not_false_eq_true]
        exact hlt _
    · intro t
      by_cases h : t.val < m + 1
      · simp only [h, dif_pos]
        exact Finset.mem_of_mem_erase (hmem' _)
      · simp only [h, dif_neg, not_false_eq_true]
        exact hM

/-- L2. A finite chain of `m+1` sets can be listed strictly increasingly.
Sketch: induction on `m`; take a member `M` of maximal card (`Finset.exists_max_image`), apply the
induction hypothesis to `C.erase M`, append `M` with `Fin.lastCases`/`Fin.snoc`; check
`Fin.strictMono_iff_lt_succ`; the last step: comparable, distinct, card ≤ card M gives `⊂ M`. -/
theorem chain_to_fin {m : ℕ} (C : Finset (Finset (Fin n)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) (hcard : C.card = m + 1) :
    ∃ a : Fin (m + 1) → Finset (Fin n), StrictMono a ∧ ∀ t, a t ∈ C := by
  exact chain_to_fin_aux2 C hC hcard

/-- L3. A chain whose cards lie in `[a, b)` has at most `b - a` members.
Sketch: `Finset.card` is injective on a chain (comparable + same card gives equality,
`Finset.eq_of_subset_of_card_le`), image inside `Finset.Ico a b`; `Finset.card_le_card_of_injOn`. -/
theorem chain_card_le_sub (C : Finset (Finset (Fin n)))
    (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) (a b : ℕ)
    (h : ∀ X ∈ C, a ≤ X.card ∧ X.card < b) : C.card ≤ b - a := by
  have hinj : Set.InjOn Finset.card (C : Set (Finset (Fin n))) := by
    intro X hX Y hY hXY
    rcases hC.total hX hY with hs | hs
    · exact Finset.eq_of_subset_of_card_le hs (le_of_eq hXY.symm)
    · exact (Finset.eq_of_subset_of_card_le hs (le_of_eq hXY)).symm
  have h1 : C.card = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
  have h2 : C.image Finset.card ⊆ Finset.Ico a b := by
    intro m hm
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_Ico.mpr (h X hX)
  have h3 := Finset.card_le_card h2
  rw [Nat.card_Ico] at h3
  omega

/-- L4. Glue a chain below `A`, `A` itself and a chain above `A`.
Sketch: `C₁ ∪ {A} ∪ C₂`; pairwise disjoint (strict inclusions), so cards add
(`Finset.card_union_of_disjoint`); chain: `X ⊂ A ⊂ Y` gives `X ⊆ Y`. -/
theorem glue (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) (p m : ℕ) (hA : A ∈ F)
    (hb : Below F A p) (ha : Above F A m) :
    ∃ C ⊆ F, IsChain (· ⊆ ·) (C : Set (Finset (Fin n))) ∧ p + m + 1 ≤ C.card := by
  classical
  obtain ⟨C₁, h1F, h1C, h1card, h1sub⟩ := hb
  obtain ⟨C₂, h2F, h2C, h2card, h2sub⟩ := ha
  have hAC₂ : A ∉ C₂ := fun h => (h2sub A h).ne rfl
  refine ⟨C₁ ∪ insert A C₂, Finset.union_subset h1F (Finset.insert_subset hA h2F), ?_, ?_⟩
  · intro x hx y hy hne
    simp only [Finset.coe_union, Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
      Finset.mem_coe] at hx hy
    rcases hx with hx | rfl | hx <;> rcases hy with hy | rfl | hy
    · exact h1C hx hy hne
    · exact Or.inl (h1sub x hx).subset
    · exact Or.inl ((h1sub x hx).trans (h2sub y hy)).subset
    · exact Or.inr (h1sub y hy).subset
    · exact absurd rfl hne
    · exact Or.inl (h2sub y hy).subset
    · exact Or.inr ((h1sub y hy).trans (h2sub x hx)).subset
    · exact Or.inr (h2sub x hx).subset
    · exact h2C hx hy hne
  · have hd : Disjoint C₁ (insert A C₂) := by
      rw [Finset.disjoint_left]
      intro X hX1 hX2
      rcases Finset.mem_insert.mp hX2 with rfl | h
      · exact (h1sub X hX1).ne rfl
      · exact ((h1sub X hX1).trans (h2sub X h)).ne rfl
    rw [Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem hAC₂]
    omega

/-- L5. Push a lower chain up through a member `A ⊂ B`: use `insert A C`. -/
theorem below_succ (F : Finset (Finset (Fin n))) (A B : Finset (Fin n)) (p : ℕ) (hA : A ∈ F)
    (hAB : A ⊂ B) (hb : Below F A p) : Below F B (p + 1) := by
  obtain ⟨C, hCF, hC, hcard, hsub⟩ := hb
  have hAC : A ∉ C := fun h => (hsub A h).ne rfl
  refine ⟨insert A C, Finset.insert_subset hA hCF, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hC.insert fun X hX _ => Or.inr (hsub X hX).subset
  · rw [Finset.card_insert_of_notMem hAC]
    omega
  · intro X hX
    rcases Finset.mem_insert.mp hX with rfl | hX
    · exact hAB
    · exact (hsub X hX).trans hAB

/-- L6. In a strictly increasing `k`-chain of members, the entry at position `t` has `t` entries
below and `k - 1 - t` above.
Sketch: `C := (Finset.univ.filter (· < t)).image b`, card by `Finset.card_image_of_injective`
(`hb.injective`) and `Fin.card_filter_lt` (or similar); chain since `b` is monotone into a
linear order image.  Same with `(t < ·)`. -/
theorem pos_in_chain {k : ℕ} (F : Finset (Finset (Fin n))) (b : Fin k → Finset (Fin n))
    (hb : StrictMono b) (hF : ∀ s, b s ∈ F) (t : Fin k) :
    Below F (b t) t ∧ Above F (b t) (k - 1 - t) := by
  have hch : ∀ S : Finset (Fin k), IsChain (· ⊆ ·) ((S.image b : Finset (Finset (Fin n))) :
      Set (Finset (Fin n))) := by
    intro S x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨i, -, rfl⟩ := hx
    obtain ⟨j, -, rfl⟩ := hy
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (hb h).subset
    · exact absurd (congrArg b h) hxy
    · exact Or.inr (hb h).subset
  refine ⟨⟨(Finset.Iio t).image b, ?_, hch _, ?_, ?_⟩, ⟨(Finset.Ioi t).image b, ?_, hch _, ?_, ?_⟩⟩
  · intro X hX
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
    exact hF i
  · rw [Finset.card_image_of_injective _ hb.injective, Fin.card_Iio]
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hX
    exact hb (Finset.mem_Iio.mp hi)
  · intro X hX
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hX
    exact hF i
  · rw [Finset.card_image_of_injective _ hb.injective, Fin.card_Ioi]
  · intro X hX
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hX
    exact hb (Finset.mem_Ioi.mp hi)

/-- L7. A `(k+1)`-chain in `insert S F` with no `(k+1)`-chain in `F` passes through `S`.
Sketch: `by_contra`, then every `a t ∈ F` (`Finset.mem_insert`), contradicting `hno`. -/
theorem chain_through {k : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (hno : ¬ HasChain k F) (a : Fin (k + 1) → Finset (Fin n)) (ha : StrictMono a)
    (hmem : ∀ t, a t ∈ insert S F) : ∃ j, a j = S := by
  by_contra h
  refine hno ⟨a, ha, fun t => ?_⟩
  rcases Finset.mem_insert.mp (hmem t) with h' | h'
  · exact absurd ⟨t, h'⟩ h
  · exact h'

/-! ## ASSEMBLY (proved from the leaves) -/

theorem mem_layer {k : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} :
    A ∈ layer k F ↔ A ∈ F ∧ Below F A ((k - 1) / 2) ∧ Above F A (k - 1 - (k - 1) / 2) := by
  classical
  unfold layer
  rw [Finset.mem_filter]

theorem no_long_chain {k : ℕ} {F : Finset (Finset (Fin n))} (hno : ¬ HasChain k F)
    (C : Finset (Finset (Fin n))) (hCF : C ⊆ F) (hC : IsChain (· ⊆ ·) (C : Set (Finset (Fin n)))) :
    C.card ≤ k := by
  by_contra h
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ C.card by omega)
  obtain ⟨a, ha, haD⟩ := chain_to_fin D (hC.mono (Finset.coe_subset.mpr hDC)) hD
  exact hno ⟨a, ha, fun t => hCF (hDC (haD t))⟩

theorem layer_antichain {k : ℕ} {F : Finset (Finset (Fin n))} (hno : ¬ HasChain k F)
    {A B : Finset (Fin n)} (hA : A ∈ layer k F) (hB : B ∈ layer k F) (hAB : A ⊂ B) : False := by
  obtain ⟨hAF, hAb, -⟩ := mem_layer.mp hA
  obtain ⟨hBF, -, hBa⟩ := mem_layer.mp hB
  have h1 := below_succ F A B _ hAF hAB hAb
  obtain ⟨C, hCF, hC, hcard⟩ := glue F B _ _ hBF h1 hBa
  have h2 := no_long_chain hno C hCF hC
  omega

theorem width_small {k : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ layer k F) : (k - 1) / 2 ≤ A.card := by
  obtain ⟨-, ⟨C, -, hC, hcard, hsub⟩, -⟩ := mem_layer.mp hA
  have := chain_card_le_sub C hC 0 A.card
    (fun X hX => ⟨Nat.zero_le _, Finset.card_lt_card (hsub X hX)⟩)
  omega

theorem width_compl {k : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)}
    (hA : A ∈ layer k F) : (k - 1) / 2 ≤ (Finset.univ \ A).card := by
  obtain ⟨-, -, ⟨C, -, hC, hcard, hsup⟩⟩ := mem_layer.mp hA
  have := chain_card_le_sub C hC (A.card + 1) (n + 1)
    (fun X hX => ⟨Finset.card_lt_card (hsup X hX),
      Nat.lt_succ_of_le (by simpa using Finset.card_le_univ X)⟩)
  have hc : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  omega

theorem covering {k : ℕ} (hk : 1 ≤ k) {F : Finset (Finset (Fin n))}
    (hF : IsSaturatedSperner k F) (x y : Fin n) (hxy : x ≠ y)
    (hpair : ∀ A ∈ F, (x ∈ A ↔ y ∈ A)) (T : Finset (Fin n)) :
    (∃ P ∈ layer k F, x ∉ P ∧ P ⊆ T) ∨ (∃ B ∈ layer k F, x ∈ B ∧ T ⊆ B) := by
  set S : Finset (Fin n) := insert x (T.erase y) with hSdef
  have hyS : y ∉ S := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hxy h.symm
    · exact (Finset.notMem_erase y T) h
  have hxS : x ∈ S := Finset.mem_insert_self _ _
  have hS : S ∉ F := fun h => hyS ((hpair S h).mp hxS)
  obtain ⟨a, ha, hmem⟩ := hF.2 S hS
  obtain ⟨j, hj⟩ := chain_through F S hF.1 a ha hmem
  have hik : (k - 1) / 2 < k := by omega
  let t : Fin k := ⟨(k - 1) / 2, hik⟩
  let b : Fin k → Finset (Fin n) := fun s => a (j.succAbove s)
  have hbmono : StrictMono b := ha.comp (Fin.strictMono_succAbove j)
  have hbF : ∀ s, b s ∈ F := fun s => by
    rcases Finset.mem_insert.mp (hmem (j.succAbove s)) with h | h
    · exact absurd (ha.injective (h.trans hj.symm)) (Fin.succAbove_ne j s)
    · exact h
  obtain ⟨hBel, hAbo⟩ := pos_in_chain F b hbmono hbF t
  have hlay : b t ∈ layer k F := mem_layer.mpr ⟨hbF t, hBel, hAbo⟩
  rcases lt_or_gt_of_ne (Fin.succAbove_ne j t) with h | h
  · left
    have hsub : b t ⊂ S := hj ▸ ha h
    have hx : x ∉ b t := fun hx => hyS (hsub.subset ((hpair _ (hbF t)).mp hx))
    refine ⟨b t, hlay, hx, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp (hsub.subset hz) with h' | h'
    · exact absurd (h' ▸ hz) hx
    · exact Finset.mem_of_mem_erase h'
  · right
    have hsub : S ⊂ b t := hj ▸ ha h
    have hx : x ∈ b t := hsub.subset hxS
    refine ⟨b t, hlay, hx, fun z hz => ?_⟩
    by_cases hzy : z = y
    · exact hzy ▸ (hpair _ (hbF t)).mp hx
    · exact hsub.subset (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzy, hz⟩))

theorem H1_holds : ∀ (k n : ℕ), 1 ≤ k → ∀ 𝓕 : Finset (Finset (Fin n)),
    OMA.S_opg_saturated_k_sperner_systems_of_minimum_size.IsSaturatedSperner k 𝓕 →
    2 ^ 𝓕.card < n →
    ∃ 𝓟 𝓠 : Finset (Finset (Fin n)), 𝓟.card + 𝓠.card ≤ 𝓕.card ∧
      (∀ P ∈ 𝓟, ∀ Q ∈ 𝓠, (P ∩ Q).Nonempty) ∧
      (∀ T : Finset (Fin n), (∃ P ∈ 𝓟, P ⊆ T) ∨ (∃ Q ∈ 𝓠, Disjoint Q T)) ∧
      (∀ P ∈ 𝓟, (k - 1) / 2 ≤ P.card) ∧ (∀ Q ∈ 𝓠, (k - 1) / 2 ≤ Q.card) := by
  intro k n hk F hF hn
  classical
  obtain ⟨x, y, hxy, hpair⟩ := pair_exists F hn
  refine ⟨(layer k F).filter (fun A => ¬ x ∈ A),
    ((layer k F).filter (fun A => x ∈ A)).image (fun B => Finset.univ \ B), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := Finset.card_filter_add_card_filter_not (s := layer k F) (fun A => x ∈ A)
    have h2 := Finset.card_image_le (s := (layer k F).filter (fun A => x ∈ A))
      (f := fun B => Finset.univ \ B)
    have h3 : (layer k F).card ≤ F.card := by
      unfold layer
      exact Finset.card_le_card (Finset.filter_subset _ _)
    omega
  · intro P hP Q hQ
    obtain ⟨hPL, hxP⟩ := Finset.mem_filter.mp hP
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hBL, hxB⟩ := Finset.mem_filter.mp hB
    by_contra hne
    have hsub : P ⊆ B := by
      intro z hz
      by_contra hzB
      exact hne ⟨z, Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzB⟩⟩⟩
    exact layer_antichain hF.1 hPL hBL
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hxP (h ▸ hxB)⟩)
  · intro T
    rcases covering hk hF x y hxy hpair T with ⟨P, hPL, hxP, hPT⟩ | ⟨B, hBL, hxB, hTB⟩
    · exact Or.inl ⟨P, Finset.mem_filter.mpr ⟨hPL, hxP⟩, hPT⟩
    · refine Or.inr ⟨Finset.univ \ B, Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBL, hxB⟩, rfl⟩, ?_⟩
      rw [Finset.disjoint_left]
      intro z hz hzT
      exact (Finset.mem_sdiff.mp hz).2 (hTB hzT)
  · intro P hP
    exact width_small (Finset.mem_filter.mp hP).1
  · intro Q hQ
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hQ
    exact width_compl (Finset.mem_filter.mp hB).1

end SpernerRoute

theorem OMA.solution : OMA.R_opg_saturated_k_sperner_systems_of_minimum_size_R1.H1 :=
  SpernerRoute.H1_holds
