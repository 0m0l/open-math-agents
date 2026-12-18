import OMAReductions.R_oeis_a249964_R1

-- Step oeis-a249964.R1.H2: hypothesis H2 of reduction oeis-a249964.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a249964_R1_H2

open OMA.S_oeis_a249964

private def GoodFn (w : Fin 9 → ℕ) : Prop :=
  ∀ s : Fin 4, ¬ MaxPairEqMinRest (fun k : Fin 6 =>
    w ⟨s.val + k.val, by have := s.isLt; have := k.isLt; omega⟩)

private instance (w : Fin 9 → ℕ) : Decidable (GoodFn w) := by
  unfold GoodFn; infer_instance

private lemma inf_eq_coe_iff {α : Type*} (S : Finset α) (hS : S.Nonempty) (v : α → ℕ) (m : ℕ) :
    ((m : ℕ) : WithTop ℕ) = S.inf (fun k => (v k : WithTop ℕ)) ↔
      (∀ k ∈ S, m ≤ v k) ∧ (∃ k ∈ S, v k = m) := by
  constructor
  · intro heq
    have hle : ∀ k ∈ S, m ≤ v k := by
      intro k hk
      have h1 : ((m : ℕ) : WithTop ℕ) ≤ (v k : WithTop ℕ) := by
        rw [heq]; exact Finset.inf_le hk
      exact WithTop.coe_le_coe.mp h1
    refine ⟨hle, ?_⟩
    obtain ⟨k₀, hk₀, hmin⟩ := S.exists_min_image v hS
    refine ⟨k₀, hk₀, ?_⟩
    have h1 : m ≤ v k₀ := hle k₀ hk₀
    have h2 : (v k₀ : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ) := by
      rw [heq]
      exact Finset.le_inf fun k hk => WithTop.coe_le_coe.mpr (hmin k hk)
    have h2' : v k₀ ≤ m := WithTop.coe_le_coe.mp h2
    omega
  · rintro ⟨hle, k₀, hk₀, hvk₀⟩
    apply le_antisymm
    · exact Finset.le_inf fun k hk => WithTop.coe_le_coe.mpr (hle k hk)
    · calc
        S.inf (fun k => (v k : WithTop ℕ)) ≤ (v k₀ : WithTop ℕ) := Finset.inf_le hk₀
        _ = ((m : ℕ) : WithTop ℕ) := by rw [hvk₀]

private lemma compl_pair_nonempty (i j : Fin 6) : ({i, j}ᶜ : Finset (Fin 6)).Nonempty := by
  have h1 : ({i, j} : Finset (Fin 6)).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < ({i, j}ᶜ : Finset (Fin 6)).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  exact Finset.card_pos.mp hpos

private lemma maxPairEqMinRest_comp {g : ℕ → ℕ} (hg : StrictMono g) (w : Fin 6 → ℕ) :
    MaxPairEqMinRest (g ∘ w) ↔ MaxPairEqMinRest w := by
  unfold MaxPairEqMinRest
  constructor <;> rintro ⟨i, j, hij, heq⟩ <;> refine ⟨i, j, hij, ?_⟩
  · have hne := compl_pair_nonempty i j
    rw [Function.comp_apply, Function.comp_apply, ← hg.monotone.map_max] at heq
    rw [inf_eq_coe_iff _ hne] at heq ⊢
    obtain ⟨hle, k₀, hk₀, hvk₀⟩ := heq
    refine ⟨fun k hk => hg.le_iff_le.mp (hle k hk), k₀, hk₀, hg.injective hvk₀⟩
  · have hne := compl_pair_nonempty i j
    rw [Function.comp_apply, Function.comp_apply, ← hg.monotone.map_max]
    rw [inf_eq_coe_iff _ hne] at heq ⊢
    obtain ⟨hle, k₀, hk₀, hvk₀⟩ := heq
    refine ⟨fun k hk => hg.monotone (hle k hk), k₀, hk₀, congrArg g hvk₀⟩

private lemma goodFn_comp {g : ℕ → ℕ} (hg : StrictMono g) (w : Fin 9 → ℕ) :
    GoodFn (g ∘ w) ↔ GoodFn w := by
  unfold GoodFn
  constructor <;> intro h s hbad
  · exact h s ((maxPairEqMinRest_comp hg _).mpr hbad)
  · exact h s ((maxPairEqMinRest_comp hg _).mp hbad)

private noncomputable def surjGoodCount (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun y : Fin 9 → Fin k =>
    Function.Surjective y ∧ GoodFn (fun i => (y i).val)).card

private lemma card_fiber_eq (n : ℕ) (S : Finset (Fin (n + 1))) :
    (Finset.univ.filter fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val) ∧ Finset.univ.image x = S).card = surjGoodCount S.card := by
  classical
  let e : Fin S.card ↪o Fin (n + 1) := S.orderEmbOfFin rfl
  have he_strict : StrictMono (fun t : ℕ => if h : t < S.card then (e ⟨t, h⟩).val else n + 1 + t) := by
    intro a b hab
    by_cases ha : a < S.card <;> by_cases hb : b < S.card
    · simp only [ha, hb, ↓reduceDIte]
      exact e.strictMono (show (⟨a, ha⟩ : Fin S.card) < ⟨b, hb⟩ from hab)
    · simp only [ha, hb, ↓reduceDIte]
      have := (e ⟨a, ha⟩).isLt; omega
    · omega
    · simp only [ha, hb, ↓reduceDIte]; omega
  let φ : (Fin 9 → Fin S.card) → (Fin 9 → Fin (n + 1)) := fun y i => e (y i)
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ h
    funext i
    exact e.injective (congrFun h i)
  have hgood_iff : ∀ y : Fin 9 → Fin S.card,
      GoodFn (fun i => (φ y i).val) ↔ GoodFn (fun i => (y i).val) := by
    intro y
    have hcomp : (fun i => (φ y i).val) =
        (fun t : ℕ => if h : t < S.card then (e ⟨t, h⟩).val else n + 1 + t) ∘ (fun i => (y i).val) := by
      funext i
      simp only [Function.comp_apply, φ, (y i).isLt, ↓reduceDIte, Fin.eta]
    rw [hcomp]
    exact goodFn_comp he_strict _
  have himg_eq : Finset.univ.filter (fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val) ∧ Finset.univ.image x = S) =
      (Finset.univ.filter fun y : Fin 9 → Fin S.card =>
        Function.Surjective y ∧ GoodFn (fun i => (y i).val)).image φ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hgood, himg⟩
      have hmem : ∀ i : Fin 9, x i ∈ S := fun i => by rw [← himg]; exact Finset.mem_image_of_mem x (Finset.mem_univ i)
      have hrange : ∀ a ∈ S, ∃ j : Fin S.card, e j = a := by
        intro a ha
        have := Finset.range_orderEmbOfFin S rfl
        have : a ∈ Set.range e := by rw [this]; exact ha
        exact this
      choose y hy using fun i => hrange (x i) (hmem i)
      have hφy : φ y = x := funext hy
      refine ⟨y, ⟨?_, ?_⟩, hφy⟩
      · intro j
        have hej : e j ∈ Finset.univ.image x := himg.symm ▸ Finset.orderEmbOfFin_mem S rfl j
        rw [Finset.mem_image] at hej
        obtain ⟨i, _, hi⟩ := hej
        exact ⟨i, e.injective ((hy i).trans hi)⟩
      · exact (hgood_iff y).mp (hφy.symm ▸ hgood)
    · rintro ⟨y, ⟨hsurj, hgood⟩, rfl⟩
      refine ⟨(hgood_iff y).mpr hgood, ?_⟩
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem S rfl (y i)
      · intro ha
        have hrange := Finset.range_orderEmbOfFin S rfl
        have : a ∈ Set.range e := by rw [hrange]; exact ha
        obtain ⟨j, rfl⟩ := this
        obtain ⟨i, rfl⟩ := hsurj j
        exact ⟨i, rfl⟩
  unfold surjGoodCount
  rw [himg_eq, Finset.card_image_of_injective _ hφ_inj]

private lemma a_eq_sum (n : ℕ) :
    a n = ∑ k ∈ Finset.range 10, surjGoodCount k * (n + 1).choose k := by
  classical
  have ha_eq : a n = (Finset.univ.filter fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val)).card := by
    unfold a GoodFn window
    congr 1
  rw [ha_eq]
  have hpart : (Finset.univ.filter fun x : Fin 9 → Fin (n + 1) =>
      GoodFn (fun i => (x i).val)).card =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n + 1)))),
        (Finset.univ.filter fun x : Fin 9 → Fin (n + 1) =>
          GoodFn (fun i => (x i).val) ∧ Finset.univ.image x = S).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨Finset.univ.image x, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro S₁ _ S₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        exact hne (hx1.2.symm.trans hx2.2)
  rw [hpart]
  simp_rw [card_fiber_eq]
  have hzero : ∀ k, 10 ≤ k → surjGoodCount k = 0 := by
    intro k hk
    unfold surjGoodCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hsurj, _⟩
    have hcard := Fintype.card_le_of_surjective y hsurj
    simp only [Fintype.card_fin] at hcard
    omega
  have hsplit : ∑ S : Finset (Fin (n + 1)), surjGoodCount S.card =
      ∑ k ∈ Finset.range 10,
        ∑ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k, surjGoodCount S.card := by
    rw [← Finset.sum_biUnion]
    · symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro S _ hnot
      by_contra hnz
      have hlt : S.card < 10 := by
        by_contra hge
        exact hnz (hzero S.card (by omega))
      apply hnot
      rw [Finset.mem_biUnion]
      exact ⟨S.card, Finset.mem_range.mpr hlt, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun S h1 h2 => by
        rw [Finset.mem_powersetCard] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro k _
  have hconst : ∀ S ∈ (Finset.univ : Finset (Fin (n + 1))).powersetCard k,
      surjGoodCount S.card = surjGoodCount k := by
    intro S hS
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private def bdiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, m => f m
  | d + 1, f, m => bdiff d f (m + 1) - bdiff d f m

private lemma bdiff_choose_succ (d k m : ℕ) :
    bdiff (d + 1) (fun x => (x.choose (k + 1) : ℤ)) m =
      bdiff d (fun x => (x.choose k : ℤ)) m := by
  induction d generalizing m with
  | zero =>
    simp only [bdiff, Nat.choose_succ_succ, Nat.cast_add]
    ring
  | succ d ih =>
    change bdiff (d + 1) (fun x => (x.choose (k + 1) : ℤ)) (m + 1) -
        bdiff (d + 1) (fun x => (x.choose (k + 1) : ℤ)) m =
      bdiff d (fun x => (x.choose k : ℤ)) (m + 1) -
        bdiff d (fun x => (x.choose k : ℤ)) m
    rw [ih (m + 1), ih m]

private lemma bdiff_choose_zero (d k m : ℕ) (h : k < d) :
    bdiff d (fun x => (x.choose k : ℤ)) m = 0 := by
  induction k generalizing d m with
  | zero =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    clear h
    induction d' generalizing m with
    | zero => simp [bdiff]
    | succ d' ih =>
      change bdiff (d' + 1) (fun x => (x.choose 0 : ℤ)) (m + 1) -
          bdiff (d' + 1) (fun x => (x.choose 0 : ℤ)) m = 0
      rw [ih (m + 1), ih m]; ring
  | succ k ih =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [bdiff_choose_succ]
    exact ih d' m (by omega)

private lemma choose_rec10 (k n : ℕ) (hk : k < 10) (hn : 10 < n) :
    (((n + 1).choose k : ℕ) : ℤ) =
      10 * (((n - 1 + 1).choose k : ℕ) : ℤ) - 45 * (((n - 2 + 1).choose k : ℕ) : ℤ) +
      120 * (((n - 3 + 1).choose k : ℕ) : ℤ) - 210 * (((n - 4 + 1).choose k : ℕ) : ℤ) +
      252 * (((n - 5 + 1).choose k : ℕ) : ℤ) - 210 * (((n - 6 + 1).choose k : ℕ) : ℤ) +
      120 * (((n - 7 + 1).choose k : ℕ) : ℤ) - 45 * (((n - 8 + 1).choose k : ℕ) : ℤ) +
      10 * (((n - 9 + 1).choose k : ℕ) : ℤ) - (((n - 10 + 1).choose k : ℕ) : ℤ) := by
  have hz := bdiff_choose_zero 10 k (n - 9) hk
  set m := n - 9
  have e0 : m = n - 10 + 1 := by omega
  have e1 : m + 1 = n - 9 + 1 := by omega
  have e2 : m + 2 = n - 8 + 1 := by omega
  have e3 : m + 3 = n - 7 + 1 := by omega
  have e4 : m + 4 = n - 6 + 1 := by omega
  have e5 : m + 5 = n - 5 + 1 := by omega
  have e6 : m + 6 = n - 4 + 1 := by omega
  have e7 : m + 7 = n - 3 + 1 := by omega
  have e8 : m + 8 = n - 2 + 1 := by omega
  have e9 : m + 9 = n - 1 + 1 := by omega
  have e10 : m + 10 = n + 1 := by omega
  simp only [bdiff, Nat.add_assoc, Nat.reduceAdd] at hz
  rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1, e0] at hz
  linarith

end OMA.Proof_oeis_a249964_R1_H2

theorem OMA.solution : OMA.R_oeis_a249964_R1.H2 := by
  open OMA.S_oeis_a249964 OMA.Proof_oeis_a249964_R1_H2 in
  intro n hn
  have ha : ∀ m : ℕ, (a m : ℤ) = ∑ k ∈ Finset.range 10, (surjGoodCount k : ℤ) * ((m + 1).choose k : ℤ) := by
    intro m
    rw [a_eq_sum m]
    push_cast
    rfl
  rw [ha n, ha (n - 1), ha (n - 2), ha (n - 3), ha (n - 4), ha (n - 5),
      ha (n - 6), ha (n - 7), ha (n - 8), ha (n - 9), ha (n - 10)]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hrec := choose_rec10 k n (Finset.mem_range.mp hk) hn
  linear_combination (surjGoodCount k : ℤ) * hrec
