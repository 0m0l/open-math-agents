import OMAReductions.R_mo_60011_R1_H2_R1

/-!
Maximal quotient preserving exponential growth and an infinite-order element.

Given a finitely generated amenable group `G` with no rank-2 free subsemigroup,
exponential growth `c > 1` on `S`, and infinite-order `t`, Zorn's lemma produces a maximal
normal subgroup `N` keeping `t ^ n ∉ N` (`n > 0`) and `c ^ n ≤ |B(S/N, n)|`. Proper
quotients fail one of these, no free subsemigroup exists by lifting generators, and
amenability passes to `G ⧸ N` via layer-cake counting on fiber threshold sets.
-/

namespace OMA.R_mo_60011_R1_H2_R1.MaximalQuot

open OMA.S_mo_60011 Finset Subgroup QuotientGroup
open scoped Pointwise

private def finBall {G : Type} [Group G] [DecidableEq G] (S : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => finBall S n ∪ (S ∪ S.image (·⁻¹)) * finBall S n

private lemma one_mem_finBall {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ n : ℕ, (1 : G) ∈ finBall S n
  | 0 => mem_singleton.mpr rfl
  | n + 1 => mem_union_left _ (one_mem_finBall S n)

private lemma list_prod_mem_finBall {G : Type} [Group G] [DecidableEq G] (S : Finset G) :
    ∀ (l : List G) (n : ℕ), l.length ≤ n → (∀ x ∈ l, x ∈ (S : Set G) ∨ x⁻¹ ∈ (S : Set G)) →
      l.prod ∈ finBall S n
  | [], n, _, _ => one_mem_finBall S n
  | _ :: _, 0, hlen, _ => by simp at hlen
  | x :: xs, n + 1, hlen, hmem => by
    have hxs : xs.prod ∈ finBall S n :=
      list_prod_mem_finBall S xs n (Nat.succ_le_succ_iff.mp hlen) fun y hy =>
        hmem y (List.mem_cons_of_mem x hy)
    have hx : x ∈ S ∪ S.image (·⁻¹) := by
      rcases hmem x (by simp) with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.mpr ⟨x⁻¹, h, inv_inv x⟩)
    exact mem_union_right _ (mul_mem_mul hx hxs)

private lemma finBall_coe {G : Type} [Group G] [DecidableEq G] (S : Finset G) (n : ℕ) :
    (finBall S n : Set G) = ball (S : Set G) n := by
  ext g
  simp only [mem_coe]
  constructor
  · intro hg
    induction n generalizing g with
    | zero => exact ⟨[], by simp, by simp, (mem_singleton.mp hg).symm⟩
    | succ n ih =>
      rcases mem_union.mp hg with hg | hg
      · obtain ⟨l, hlen, hmem, rfl⟩ := ih g hg
        exact ⟨l, hlen.trans (Nat.le_succ n), hmem, rfl⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ := mem_mul.mp hg
        obtain ⟨l, hlen, hmem, rfl⟩ := ih y hy
        refine ⟨x :: l, Nat.succ_le_succ hlen, fun z hz => ?_, rfl⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · rcases mem_union.mp hx with hxS | hxI
          · exact Or.inl hxS
          · obtain ⟨a, ha, rfl⟩ := mem_image.mp hxI
            exact Or.inr (by simpa using ha)
        · exact hmem z hz
  · rintro ⟨l, hlen, hmem, rfl⟩
    exact list_prod_mem_finBall S l n hlen hmem

private lemma ball_image_set {G Q : Type} [Group G] [Group Q]
    (φ : G →* Q) (S : Set G) (n : ℕ) :
    ball (φ '' S) n = φ '' ball S n := by
  ext q
  constructor
  · rintro ⟨lq, hlen, hmem, rfl⟩
    have hlift : ∀ l : List Q, (∀ y ∈ l, y ∈ φ '' S ∨ y⁻¹ ∈ φ '' S) →
        ∃ lg : List G, lg.length = l.length ∧
          (∀ x ∈ lg, x ∈ S ∨ x⁻¹ ∈ S) ∧ lg.map φ = l := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl, by simp, rfl⟩
      | cons y ys ih =>
        obtain ⟨ls, hslen, hsmem, hsmap⟩ := ih fun z hz => hl z (List.mem_cons_of_mem y hz)
        rcases hl y (by simp) with ⟨x, hx, rfl⟩ | ⟨z, hz, hzy⟩
        · refine ⟨x :: ls, by simp [hslen], fun w hw => ?_, by simp [hsmap]⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inl hx
          · exact hsmem w hw
        · refine ⟨z⁻¹ :: ls, by simp [hslen], fun w hw => ?_, by simp [hsmap, hzy]⟩
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Or.inr (by simpa using hz)
          · exact hsmem w hw
    obtain ⟨lg, hglen, hgmem, hgmap⟩ := hlift lq hmem
    refine ⟨lg.prod, ⟨lg, hglen.symm ▸ hlen, hgmem, rfl⟩, ?_⟩
    rw [map_list_prod, hgmap]
  · rintro ⟨g, ⟨lg, hlen, hmem, rfl⟩, rfl⟩
    refine ⟨lg.map φ, by simpa using hlen, fun y hy => ?_, (map_list_prod φ lg).symm⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rcases hmem x hx with hxS | hxS
    · exact Or.inl ⟨x, hxS, rfl⟩
    · exact Or.inr ⟨x⁻¹, hxS, map_inv φ x⟩

private lemma ball_hom_ncard {G Q : Type} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]
    (φ : G →* Q) (S : Finset G) (n : ℕ) :
    (ball (φ '' (S : Set G)) n).ncard = ((finBall S n).image φ).card := by
  rw [ball_image_set, ← finBall_coe, ← coe_image, Set.ncard_coe_finset]

private lemma card_image_le_of_eq_imp {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (B : Finset α) (f : α → β) (g : α → γ)
    (hfg : ∀ x ∈ B, ∀ y ∈ B, f x = f y → g x = g y) :
    (B.image g).card ≤ (B.image f).card := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert a B _ ih =>
    have ih' := ih fun x hx y hy => hfg x (mem_insert_of_mem hx) y (mem_insert_of_mem hy)
    rw [image_insert, image_insert]
    by_cases hfa : f a ∈ B.image f
    · obtain ⟨b, hb, hfab⟩ := mem_image.mp hfa
      have hga : g a ∈ B.image g :=
        mem_image.mpr ⟨b, hb, hfg b (mem_insert_of_mem hb) a (mem_insert_self a B) hfab⟩
      rw [insert_eq_of_mem hfa, insert_eq_of_mem hga]
      exact ih'
    · rw [card_insert_of_notMem hfa]
      exact (card_insert_le _ _).trans (Nat.add_le_add_right ih' 1)

private lemma chain_exists_mem {G : Type} [Group G] [DecidableEq G] (C : Set (Subgroup G))
    (hne : C.Nonempty) (hC : IsChain (· ≤ ·) C) :
    ∀ (F : Finset G), (∀ x ∈ F, ∃ N ∈ C, x ∈ N) → ∃ N ∈ C, ∀ x ∈ F, x ∈ N := by
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨N, hN⟩ := hne
    exact ⟨N, hN, by simp⟩
  | insert a F _ ih =>
    intro hmem
    obtain ⟨N1, hN1, ha1⟩ := hmem a (mem_insert_self a F)
    obtain ⟨N2, hN2, hF2⟩ := ih fun x hx => hmem x (mem_insert_of_mem hx)
    rcases hC.total hN1 hN2 with h12 | h21
    · refine ⟨N2, hN2, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact h12 ha1
      · exact hF2 x hx
    · refine ⟨N1, hN1, fun x hx => ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact ha1
      · exact h21 (hF2 x hx)

private lemma layer_sum {G Q : Type} [DecidableEq Q] (q : G → Q) (A : Finset G) (M : ℕ)
    (hle : A.card ≤ M) :
    (∑ m ∈ Icc 1 M,
      ((A.image q).filter (fun y => m ≤ (A.filter (fun g => q g = y)).card)).card) =
      A.card := by
  calc (∑ m ∈ Icc 1 M,
        ((A.image q).filter (fun y => m ≤ (A.filter (fun g => q g = y)).card)).card)
      = ∑ m ∈ Icc 1 M, ∑ y ∈ A.image q,
          (if m ≤ (A.filter (fun g => q g = y)).card then 1 else 0) :=
        sum_congr rfl fun _ _ => by simp only [card_filter]
    _ = ∑ y ∈ A.image q, ∑ m ∈ Icc 1 M,
          (if m ≤ (A.filter (fun g => q g = y)).card then 1 else 0) := sum_comm
    _ = ∑ y ∈ A.image q, (A.filter (fun g => q g = y)).card := by
        refine sum_congr rfl fun y _ => ?_
        rw [← card_filter]
        have hfy : (A.filter (fun g => q g = y)).card ≤ M := (card_filter_le _ _).trans hle
        have hI : (Icc 1 M).filter (fun m => m ≤ (A.filter (fun g => q g = y)).card) =
            Icc 1 (A.filter (fun g => q g = y)).card := by
          ext m; simp only [mem_filter, mem_Icc]; omega
        rw [hI, Nat.card_Icc]; omega
    _ = A.card := (card_eq_sum_card_image q A).symm

private lemma not_nonAmen_quotient {G Q : Type} [Group G] [Group Q] [DecidableEq G] [DecidableEq Q]
    (q : G →* Q) (hq : Function.Surjective q)
    (hAmen : ¬ ∃ K : Finset G, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset G,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ)) :
    ¬ ∃ K : Finset Q, ∃ d : ℝ, 1 < d ∧ ∀ F : Finset Q,
      d * (F.card : ℝ) ≤ ((F * K).card : ℝ) := by
  rintro ⟨K, d, hd, hK⟩
  apply hAmen
  choose s hs using hq
  let K₀ : Finset G := K.image s
  refine ⟨K₀, d, hd, fun F₀ => ?_⟩
  let P₀ := F₀ * K₀
  let a : Q → ℕ := fun y => (F₀.filter (fun g => q g = y)).card
  let b : Q → ℕ := fun z => (P₀.filter (fun h => q h = z)).card
  let M : ℕ := F₀.card + P₀.card
  let U : ℕ → Finset Q := fun m => (F₀.image q).filter (fun y => m ≤ a y)
  let V : ℕ → Finset Q := fun m => (P₀.image q).filter (fun z => m ≤ b z)
  have hUV : ∀ m ∈ Icc 1 M, U m * K ⊆ V m := by
    intro m hm z hz
    obtain ⟨y, hyU, k, hkK, rfl⟩ := mem_mul.mp hz
    have hy : y ∈ F₀.image q ∧ m ≤ a y := mem_filter.mp hyU
    obtain ⟨g0, hg0⟩ := card_pos.mp (Nat.le_trans (mem_Icc.mp hm).1 hy.2)
    have hg0' := mem_filter.mp hg0
    have hsk : s k ∈ K₀ := mem_image_of_mem s hkK
    have hzmem : y * k ∈ P₀.image q :=
      mem_image.mpr ⟨g0 * s k, mul_mem_mul hg0'.1 hsk, by rw [map_mul, hg0'.2, hs k]⟩
    have hab : a y ≤ b (y * k) := by
      have himg : (F₀.filter (fun g => q g = y)).image (· * s k) ⊆
          P₀.filter (fun h => q h = y * k) := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := mem_image.mp hx
        have hg' := mem_filter.mp hg
        exact mem_filter.mpr ⟨mul_mem_mul hg'.1 hsk, by rw [map_mul, hg'.2, hs k]⟩
      calc a y = ((F₀.filter (fun g => q g = y)).image (· * s k)).card :=
            (card_image_of_injective _ (mul_left_injective (s k))).symm
        _ ≤ b (y * k) := card_le_card himg
    exact mem_filter.mpr ⟨hzmem, hy.2.trans hab⟩
  have hlayer : ∀ m ∈ Icc 1 M, d * ((U m).card : ℝ) ≤ ((V m).card : ℝ) := fun m hm =>
    (hK (U m)).trans (Nat.cast_le.mpr (card_le_card (hUV m hm)))
  have hsum := sum_le_sum hlayer
  have hsumU : (∑ m ∈ Icc 1 M, ((U m).card : ℝ)) = (F₀.card : ℝ) := by
    exact_mod_cast layer_sum q F₀ M (Nat.le_add_right _ _)
  have hsumV : (∑ m ∈ Icc 1 M, ((V m).card : ℝ)) = (P₀.card : ℝ) := by
    exact_mod_cast layer_sum q P₀ M (Nat.le_add_left _ _)
  rwa [← mul_sum, hsumU, hsumV] at hsum

private def IsGood {G : Type} [Group G] (S : Finset G) (c : ℝ) (t : G)
    (N : Subgroup G) : Prop :=
  ∃ hN : N.Normal,
    letI := hN
    (∀ n : ℕ, 0 < n → t ^ n ∉ N) ∧
    ∀ n : ℕ, c ^ n ≤ ((ball ((mk' N) '' (S : Set G)) n).ncard : ℝ)

private lemma mk'_eq_iff_inv_mul_mem {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (x y : G) : mk' N x = mk' N y ↔ x⁻¹ * y ∈ N := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, mk'_apply, eq_one_iff]

theorem h1Proof : OMA.R_mo_60011_R1_H2_R1.H1 := by
  intro G _ _ S c t hS hc hball ht hAmen hFree
  have hbot : IsGood S c t (⊥ : Subgroup G) := by
    refine ⟨inferInstance, fun n hn hmem => ht n hn (mem_bot.mp hmem), fun n => ?_⟩
    have hinj : Function.Injective (mk' (⊥ : Subgroup G)) :=
      (MonoidHom.ker_eq_bot_iff _).mp (ker_mk' ⊥)
    rw [ball_image_set, Set.ncard_image_of_injective _ hinj]
    exact hball n
  have hzorn : ∀ C ⊆ { N : Subgroup G | IsGood S c t N }, IsChain (· ≤ ·) C →
      ∃ ub ∈ { N : Subgroup G | IsGood S c t N }, ∀ z ∈ C, z ≤ ub := by
    intro C hCS hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨⊥, hbot, fun _ h => False.elim h⟩
    · let U : Subgroup G := sSup C
      have hUnorm : U.Normal := by
        refine ⟨fun x hx g => ?_⟩
        obtain ⟨N, hNC, hxN⟩ := (mem_sSup_of_directedOn hne hC.directedOn).mp hx
        exact le_sSup hNC ((hCS hNC).1.conj_mem x hxN g)
      have : U.Normal := hUnorm
      have hUord : ∀ n : ℕ, 0 < n → t ^ n ∉ U := by
        intro n hn hmem
        obtain ⟨N, hNC, htN⟩ := (mem_sSup_of_directedOn hne hC.directedOn).mp hmem
        exact (hCS hNC).2.1 n hn htN
      have hUgr : ∀ n : ℕ, c ^ n ≤ ((ball ((mk' U) '' (S : Set G)) n).ncard : ℝ) := by
        intro n
        let : DecidableEq (G ⧸ U) := Classical.decEq (G ⧸ U)
        let B := finBall S n
        let D := ((B ×ˢ B).filter fun p => mk' U p.1 = mk' U p.2).image fun p => p.1⁻¹ * p.2
        have hD : ∀ d ∈ D, ∃ N ∈ C, d ∈ N := by
          intro d hd
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
          exact (mem_sSup_of_directedOn hne hC.directedOn).mp
            ((mk'_eq_iff_inv_mul_mem U p.1 p.2).mp (mem_filter.mp hp).2)
        obtain ⟨N, hNC, hDN⟩ := chain_exists_mem C hne hC D hD
        obtain ⟨hNnorm, _, hNgr⟩ := hCS hNC
        have : N.Normal := hNnorm
        let : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)
        have hcardle : (B.image (mk' N)).card ≤ (B.image (mk' U)).card := by
          refine card_image_le_of_eq_imp B (mk' U) (mk' N) fun x hx y hy heq => ?_
          exact (mk'_eq_iff_inv_mul_mem N x y).mpr
            (hDN _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mk_mem_product hx hy, heq⟩, rfl⟩))
        calc c ^ n ≤ ((ball ((mk' N) '' (S : Set G)) n).ncard : ℝ) := hNgr n
          _ = ((B.image (mk' N)).card : ℝ) := by rw [ball_hom_ncard]
          _ ≤ ((B.image (mk' U)).card : ℝ) := Nat.cast_le.mpr hcardle
          _ = ((ball ((mk' U) '' (S : Set G)) n).ncard : ℝ) := by rw [ball_hom_ncard]
      exact ⟨U, ⟨hUnorm, hUord, hUgr⟩, fun z hz => le_sSup hz⟩
  obtain ⟨N, ⟨hNnorm, hNord, hNgr⟩, hMax⟩ := zorn_le₀ { N : Subgroup G | IsGood S c t N } hzorn
  have : N.Normal := hNnorm
  let q := mk' N
  have hq : Function.Surjective q := mk'_surjective N
  let dQ : DecidableEq (G ⧸ N) := Classical.decEq (G ⧸ N)
  refine ⟨G ⧸ N, inferInstance, dQ, q, hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [coe_image, ← MonoidHom.map_closure, hS, eq_top_iff]
    intro x _
    obtain ⟨g, rfl⟩ := hq x
    exact ⟨g, mem_top g, rfl⟩
  · simpa only [coe_image] using hNgr
  · intro n hn heq
    apply hNord n hn
    have hqt : q (t ^ n) = 1 := by rw [map_pow]; exact heq
    exact (eq_one_iff (t ^ n)).mp hqt
  · exact not_nonAmen_quotient q hq hAmen
  · rintro ⟨a, b, hinj⟩
    obtain ⟨a₀, ha₀⟩ := hq a
    obtain ⟨b₀, hb₀⟩ := hq b
    apply hFree
    refine ⟨a₀, b₀, fun l1 l2 heq => hinj ?_⟩
    have hqprod : ∀ l : List Bool,
        (l.map (fun bit => if bit then a else b)).prod =
          q (l.map (fun bit => if bit then a₀ else b₀)).prod := by
      intro l
      induction l with
      | nil => simp
      | cons bit l ih => cases bit <;> simp [ih, ha₀, hb₀]
    dsimp only at heq ⊢
    rw [hqprod l1, hqprod l2, heq]
  · intro M hM hMt hMgr
    let N' := M.comap q
    have hN'norm : N'.Normal := Normal.comap hM q
    have : N'.Normal := hN'norm
    have hN'ord : ∀ n : ℕ, 0 < n → t ^ n ∉ N' := by
      intro n hn hmem
      apply hMt n hn
      rw [← map_pow, ← map_pow]
      exact (eq_one_iff (q (t ^ n))).mpr hmem
    have hN'gr : ∀ n : ℕ, c ^ n ≤ ((ball ((mk' N') '' (S : Set G)) n).ncard : ℝ) := by
      intro n
      let : DecidableEq (G ⧸ N') := Classical.decEq (G ⧸ N')
      let : DecidableEq ((G ⧸ N) ⧸ M) := Classical.decEq ((G ⧸ N) ⧸ M)
      let φ : G →* (G ⧸ N) ⧸ M := (mk' M).comp q
      let B := finBall S n
      have hcardle : (B.image φ).card ≤ (B.image (mk' N')).card := by
        refine card_image_le_of_eq_imp B (mk' N') φ fun x _ y _ heq => ?_
        have hxy : x⁻¹ * y ∈ N' := (mk'_eq_iff_inv_mul_mem N' x y).mp heq
        exact (mk'_eq_iff_inv_mul_mem M (q x) (q y)).mpr (by
          change (q x)⁻¹ * q y ∈ M
          rw [← map_inv, ← map_mul]
          exact hxy)
      calc c ^ n ≤ ((ball ((mk' M) '' (S.image q : Set (G ⧸ N))) n).ncard : ℝ) := hMgr n
        _ = ((ball (φ '' (S : Set G)) n).ncard : ℝ) := by rw [coe_image, ← Set.image_comp]; rfl
        _ = ((B.image φ).card : ℝ) := by rw [ball_hom_ncard]
        _ ≤ ((B.image (mk' N')).card : ℝ) := Nat.cast_le.mpr hcardle
        _ = ((ball ((mk' N') '' (S : Set G)) n).ncard : ℝ) := by rw [ball_hom_ncard]
    have hNle : N ≤ N' := fun x hx => by
      change q x ∈ M
      have hx1 : q x = 1 := (eq_one_iff x).mpr hx
      rw [hx1]
      exact M.one_mem
    have hN'le : N' ≤ N := hMax ⟨hN'norm, hN'ord, hN'gr⟩ hNle
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨g, rfl⟩ := hq x
    exact (eq_one_iff g).mpr (hN'le hx)

end OMA.R_mo_60011_R1_H2_R1.MaximalQuot

theorem OMA.solution : OMA.R_mo_60011_R1_H2_R1.H1 :=
  OMA.R_mo_60011_R1_H2_R1.MaximalQuot.h1Proof
