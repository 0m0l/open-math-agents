import OMAReductions.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Split maximal subgroups by elementary abelian rank. In the larger-rank case,
use the normal sigma Hall subgroup. In the smaller-rank case, construct a
normal nilpotent Hall subgroup by induction on the group order.
-/

-- Credit: @bigdegenenergy

open Subgroup

namespace OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- The normal sigma Hall subgroup in the large-rank case of Theorem 10.2(b)
of Bender and Glauberman. -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M →
      (∃ (p : ℕ) (A : Subgroup M), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A) →
      ∃ N : Subgroup M, N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)

/-- In the rank-at-most-two case, a normal complement for the least prime divisor
follows from Theorem 4.18(b), as used in Theorem 4.20(c) of Bender and Glauberman.
The centralizing-normalizer case follows from transfer and is proved below. -/
def H2 : Prop :=
  ∀ (F : Type) [Group F] [Finite F] [Nontrivial F], Odd (Nat.card F) →
    Group.IsSolvable F → ¬ (∃ (p : ℕ) (A : Subgroup F), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A) →
    let p := (Nat.card F).minFac
    (∀ P : Sylow p F, ¬ normalizer P ≤ centralizer (P : Set F)) →
    ∃ K : Subgroup F, K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∃ k : ℕ, K.index = p ^ k

/-- If the sigma Hall subgroup is not nilpotent, Theorem 15.2(c) supplies a normal Sylow
subgroup of M inside it. A nontrivial normal nilpotent Hall subgroup suffices here. -/
def H3 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S], (Odd (Nat.card S) ∧
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) ∧
    (∀ p, p.Prime → p ∣ Nat.card S → (∀ P : Sylow p S, ¬ normalizer P ≤ centralizer (P : Set S)) ∧
      (p ^ 3 ∣ Nat.card S ∨ ∃ q, q.Prime ∧ q ∣ Nat.card S ∧ q ∣ p ^ 2 - 1)) ∧
    (∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) ∧
    (∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)) →
    ∀ M : Subgroup S, IsCoatom M → ∀ N : Subgroup M,
      (N.Normal ∧ (Nat.card N).Coprime N.index ∧
        ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
          normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) →
      N ≠ ⊥ → ¬ Group.IsNilpotent N →
        ∃ K : Subgroup M, K ≠ ⊥ ∧ K.Normal ∧ Group.IsNilpotent K ∧ (Nat.card K).Coprime K.index

/-- A nontrivial normal nilpotent Hall subgroup of M yields an ambient Sylow normalizer. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S],
    ∀ M : Subgroup S, IsCoatom M →
      (∃ K : Subgroup M, K ≠ ⊥ ∧ K.Normal ∧ Group.IsNilpotent K ∧ (Nat.card K).Coprime K.index) →
      ∃ p, p.Prime ∧ p ∣ Nat.card S ∧ ∃ P : Sylow p S, M = normalizer (P : Set S)

theorem maximal_ne_bot {S : Type} [Group S] {M : Subgroup S} (hM : IsCoatom M)
    (hx : ∃ x : S, (orderOf x).Prime ∧ ¬ Group.IsNilpotent (centralizer {x})) : M ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hp, hx⟩ := hx
  have hx1 : x ≠ 1 := fun h => hp.ne_one (by rw [h, orderOf_one])
  have hz : zpowers x ≠ ⊥ := by
    intro h
    exact hx1 (mem_bot.mp (h ▸ mem_zpowers x))
  have htop : zpowers x = ⊤ := hM.lt_iff.mp (hbot ▸ bot_lt_iff_ne_bot.mpr hz)
  have : IsCyclic S := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩
  let : CommGroup S := IsCyclic.commGroup
  exact hx inferInstance

theorem large_implies_sigma_ne_bot {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (huniq : ∀ (p q : ℕ) (A B : Subgroup S), p.Prime → q.Prime →
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → (∀ a ∈ A, a ^ p = 1) → p ^ 3 ≤ Nat.card A →
      (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ b ∈ B, b ^ q = 1) → q ^ 2 ≤ Nat.card B →
      A ≤ centralizer (B : Set S) → ∃! M : Subgroup S, IsCoatom M ∧ B ≤ M)
    {M : Subgroup S} (hM : IsCoatom M) (hM0 : M ≠ ⊥)
    (hr : ∃ (p : ℕ) (A : Subgroup M), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A)
    {N : Subgroup M}
    (hN : ∀ p : ℕ, p.Prime → (p ∣ Nat.card N ↔ p ∣ Nat.card M ∧ ∃ P : Sylow p M,
      normalizer (((P : Subgroup M).map M.subtype : Subgroup S) : Set S) ≤ M)) :
    N ≠ ⊥ := by
  obtain ⟨p, A, hp, hcomm, hpow, hcard⟩ := hr
  have : Fact p.Prime := ⟨hp⟩
  have hAp : IsPGroup p A := by
    intro a
    exact ⟨1, Subtype.ext (by simpa using hpow a a.2)⟩
  have hp3 : 1 < p ^ 3 := one_lt_pow₀ hp.one_lt (by decide)
  have hpA : p ∣ Nat.card A := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hAp
    cases k with
    | zero =>
      rw [hk, pow_zero] at hcard
      omega
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨P, hAP⟩ := hAp.exists_le_sylow
  let B : Subgroup S := A.map M.subtype
  let R : Subgroup S := (P : Subgroup M).map M.subtype
  have hBR : B ≤ R := map_mono hAP
  have hRM : R ≤ M := map_subtype_le _
  have hBcard : Nat.card B = Nat.card A := card_map_of_injective M.subtype_injective
  have hBcomm : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a := by
    rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hcomm a ha b hb)
  have hBpow : ∀ a ∈ B, a ^ p = 1 := by
    rintro a ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (hpow a ha)
  have hB3 : p ^ 3 ≤ Nat.card B := hBcard ▸ hcard
  have hB2 : p ^ 2 ≤ Nat.card B :=
    (Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)).trans hB3
  have hBcentral : B ≤ centralizer (B : Set S) :=
    fun a ha => mem_centralizer_iff.mpr fun b hb => hBcomm b hb a ha
  obtain ⟨L, _, hL⟩ := huniq p p B B hp hp
    hBcomm hBpow hB3 hBcomm hBpow hB2 hBcentral
  have hLM := hL M ⟨hM, hBR.trans hRM⟩
  have hSelf : normalizer (M : Set S) = M := by
    refine (hM.le_iff_eq ?_).mp le_normalizer
    intro htop
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal M (normalizer_eq_top_iff.mp htop)).elim
      hM0 hM.ne_top
  have hNR : normalizer (R : Set S) ≤ M := by
    intro g hg
    have hconj := mem_normalizer_iff_map_conj_eq.mp hg
    have hRconj : R ≤ M.map (MulAut.conj g) := by
      rw [← hconj]
      exact map_mono hRM
    have hMconj : IsCoatom (M.map (MulAut.conj g).toMonoidHom) :=
      ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr hM
    have heq := (hL _ ⟨hMconj, hBR.trans hRconj⟩).trans hLM.symm
    exact hSelf ▸ mem_normalizer_iff_map_conj_eq.mpr heq
  have hpN := (hN p hp).2 ⟨hpA.trans (card_subgroup_dvd_card A), P, hNR⟩
  intro hb
  exact hp.ne_one (Nat.dvd_one.mp (by simpa [hb] using hpN))

theorem characteristic_of_normal_hall {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hc : (Nat.card K).Coprime K.index) : K.Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro e
  let q := QuotientGroup.mk' K
  let A := K.map e.toMonoidHom
  have hcard : Nat.card (A.map q) = 1 :=
    Nat.eq_one_of_dvd_coprimes hc ((A.card_map_dvd q).trans (K.card_map_dvd e.toMonoidHom))
      (card_subgroup_dvd_card (A.map q))
  have hle : A ≤ q.ker := by
    rw [← Subgroup.map_eq_bot_iff A]
    exact card_eq_one.mp hcard
  simpa only [q, QuotientGroup.ker_mk'] using hle

theorem smallest_prime_complement (h2 : H2) (G : Type) [Group G] [Finite G] [Nontrivial G]
    (ho : Odd (Nat.card G)) (hs : Group.IsSolvable G) (hr : ¬ (∃ (p : ℕ) (A : Subgroup G), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A)) :
    let p := (Nat.card G).minFac
    ∃ K : Subgroup G, K.Normal ∧ ¬ p ∣ Nat.card K ∧ ∃ k : ℕ, K.index = p ^ k := by
  dsimp only
  by_cases h : ∃ P : Sylow (Nat.card G).minFac G, normalizer P ≤ centralizer (P : Set G)
  · obtain ⟨P, hP⟩ := h
    have hpc := Nat.minFac_prime (Finite.one_lt_card (α := G)).ne'
    have : Fact (Nat.card G).minFac.Prime := ⟨hpc⟩
    let T := MonoidHom.transferSylow P hP
    have hC : T.ker.IsComplement' (P : Subgroup G) := MonoidHom.ker_transferSylow_isComplement' P hP
    have hn : ¬ (Nat.card G).minFac ∣ Nat.card T.ker := hC.index_eq_card ▸ P.not_dvd_index
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hi : T.ker.index = (Nat.card G).minFac ^ k := hC.symm.index_eq_card.trans hk
    exact ⟨T.ker, inferInstance, hn, k, hi⟩
  · exact h2 G ho hs hr (fun P hc => h ⟨P, hc⟩)

theorem large_of_subgroup {F : Type} [Group F] (K : Subgroup F)
    (h : (∃ (p : ℕ) (A : Subgroup K), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A)) : (∃ (p : ℕ) (A : Subgroup F), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A) := by
  obtain ⟨p, A, hp, hcomm, hpow, hcard⟩ := h
  refine ⟨p, A.map K.subtype, hp, ?_, ?_, ?_⟩
  · rintro a ⟨a, ha, rfl⟩ b ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hcomm a ha b hb)
  · rintro a ⟨a, ha, rfl⟩
    exact congrArg Subtype.val (hpow a ha)
  · rwa [card_map_of_injective K.subtype_injective]

theorem low_rank_hall (h2 : H2) (F : Type) [Group F] [Finite F] [Nontrivial F]
    (ho : Odd (Nat.card F)) (hs : Group.IsSolvable F) (hr : ¬ (∃ (p : ℕ) (A : Subgroup F), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A)) :
    (∃ K : Subgroup F, K ≠ ⊥ ∧ K.Normal ∧ Group.IsNilpotent K ∧ (Nat.card K).Coprime K.index) := by
  suffices key : ∀ n, ∀ (G : Type) [Group G] [Finite G] [Nontrivial G],
      Nat.card G = n → Odd (Nat.card G) → Group.IsSolvable G → ¬ (∃ (p : ℕ) (A : Subgroup G), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A) →
      ∃ L : Subgroup G, L ≠ ⊥ ∧ L.Characteristic ∧ Group.IsNilpotent L ∧
        (Nat.card L).Coprime L.index by
    obtain ⟨L, hL, hchar, hnil, hc⟩ := key _ F rfl ho hs hr
    exact ⟨L, hL, inferInstance, hnil, hc⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ _ hn ho hs hr
    let p := (Nat.card G).minFac
    have hp : p.Prime := Nat.minFac_prime Finite.one_lt_card.ne'
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨K, hnorm, hnd, k, hk⟩ := smallest_prime_complement h2 G ho hs hr
    change ¬ p ∣ Nat.card K at hnd
    change K.index = p ^ k at hk
    by_cases hbot : K = ⊥
    · rw [hbot, index_bot] at hk
      have hpg : IsPGroup p G := IsPGroup.of_card hk
      exact ⟨⊤, top_ne_bot, inferInstance, Group.isNilpotent_top.mpr hpg.isNilpotent, by simp⟩
    · have hcop : (Nat.card K).Coprime K.index := by
        rw [hk]
        exact hp.coprime_pow_of_not_dvd hnd
      have := characteristic_of_normal_hall K hcop
      have h1 : 1 < K.index := by
        have hk1 : K.index ≠ 1 := by
          intro h
          exact hnd (by rw [index_eq_one.mp h, card_top]; exact Nat.minFac_dvd _)
        exact lt_of_le_of_ne (Nat.pos_of_ne_zero K.index_ne_zero_of_finite) (Ne.symm hk1)
      have hsmall : Nat.card K < n := by
        rw [← hn, ← K.index_mul_card]
        exact lt_mul_of_one_lt_left Nat.card_pos h1
      have := (nontrivial_iff_ne_bot K).mpr hbot
      obtain ⟨L, hL, hcharL, hnil, hc⟩ := ih _ hsmall K rfl
        (ho.of_dvd_nat K.card_subgroup_dvd_card) inferInstance (fun h => hr (large_of_subgroup K h))
      let J : Subgroup G := L.map K.subtype
      have hJcard : Nat.card J = Nat.card L := card_map_of_injective K.subtype_injective
      have hJ : J ≠ ⊥ := by
        intro h
        exact hL (card_eq_one.mp (hJcard ▸ (h ▸ card_bot)))
      have hJnil : Group.IsNilpotent J :=
        (Group.isNilpotent_congr (L.equivMapOfInjective K.subtype K.subtype_injective)).mp hnil
      refine ⟨J, hJ, inferInstance, hJnil, ?_⟩
      change (Nat.card J).Coprime (L.map K.subtype).index
      rw [hJcard, index_map_subtype, hk]
      exact hc.mul_right (hp.coprime_pow_of_not_dvd (fun h => hnd (h.trans L.card_subgroup_dvd_card)))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 S _ _ _ hodd hsol hloc hx huniq M hM
  have hM0 := maximal_ne_bot hM hx
  apply h4 S M hM
  by_cases hr : (∃ (p : ℕ) (A : Subgroup M), p.Prime ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ (∀ a ∈ A, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card A)
  · obtain ⟨N, hN⟩ := h1 S ⟨hodd, hsol, hloc, hx, huniq⟩ M hM hr
    have hne := large_implies_sigma_ne_bot huniq hM hM0 hr hN.2.2
    by_cases hn : Group.IsNilpotent N
    · exact ⟨N, hne, hN.1, hn, hN.2.1⟩
    · exact h3 S ⟨hodd, hsol, hloc, hx, huniq⟩ M hM N hN hne hn
  · have := (nontrivial_iff_ne_bot M).mpr hM0
    exact low_rank_hall h2 M (hodd.of_dvd_nat (card_subgroup_dvd_card M)) (hsol M hM.ne_top) hr

end OMA.R_Green5_green_5_variants_kedlaya_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
