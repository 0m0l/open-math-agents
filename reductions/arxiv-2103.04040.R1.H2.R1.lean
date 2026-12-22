import OMAReductions.R_arxiv_2103_04040_R1

/-!
# Reduction of arxiv-2103.04040.R1.H2: Sambale Lemma 7, self-centralizing p-groups, and solvable/prime split

Reduces hypothesis `OMA.R_arxiv_2103_04040_R1.H2` (Sambale 2021, 2-element `p`-base conjecture
with `O_{p'}(G) = 1`, `Z(G) = 1`, and `d(P) ≥ 3`) by proving unconditionally:
1. `sambale_lemma7_isPBase` (Sambale 2021, Lemma 7): for any Sylow `p`-subgroup `P` of `G`
   and any `Q ≤ P` normalized by `P` with `P ⊓ C_G(Q) ≤ Q`, every finite generating set `Δ`
   of `Q` is a `p`-base of `G` (since `P ⊓ C_G(Q)` is a Sylow `p`-subgroup of `C_G(Q)` lying
   in `Z(C_G(Q))`, so Burnside's normal `p`-complement theorem makes `C_G(Q)` `p`-nilpotent).
2. `self_centralizing_pgroup_isPBase`: if `Q` is a `p`-subgroup with `C_G(Q) ≤ Q`, then every
   finite generating set `Δ` of `Q` is a `p`-base of `G`.
3. `prime_two_or_three_or_ge_five`: splits primes into `p ∈ {2, 3}` and `p ≥ 5`.

Splits the remaining groups into:
- `H1`: solvable groups with `5 ≤ p` (Halasi-Maroti / Sambale Theorem 2 regime).
- `H2`: solvable groups with `p = 2 ∨ p = 3` (small-prime solvable regime).
- `H3`: non-solvable groups (CFSG regime).
-/

namespace OMA.R_arxiv_2103_04040_R1_H2_R1

private lemma sambale_lemma7_isPBase {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) (Q : Subgroup G)
    (hQP : Q ≤ (P : Subgroup G))
    (hPnorm : (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G))
    (hself : (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q)
    (Δ : Finset G) (hΔcl : Subgroup.closure (Δ : Set G) = Q) :
    OMA.S_arxiv_2103_04040.IsPBase p Δ := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · rw [hΔcl]
    exact P.isPGroup'.to_le hQP
  · let H : Subgroup G := Subgroup.centralizer (Δ : Set G)
    have hH_eq : H = Subgroup.centralizer (Q : Set G) := by
      have h1 : Subgroup.centralizer ((Subgroup.closure (Δ : Set G) : Subgroup G) : Set G) =
          Subgroup.centralizer (Δ : Set G) := Subgroup.centralizer_closure (Δ : Set G)
      rw [hΔcl] at h1
      exact h1.symm
    let N : Subgroup G := Subgroup.normalizer (Q : Set G)
    have hHN : H ≤ N := by
      rw [hH_eq]
      exact Subgroup.centralizer_le_normalizer (Q : Set G)
    let HN : Subgroup N := H.subgroupOf N
    have hHN_norm : HN.Normal := by
      refine ⟨fun h hh n => ?_⟩
      change (n : G) * (h : G) * (n : G)⁻¹ ∈ H
      rw [hH_eq, Subgroup.mem_centralizer_iff]
      intro q hq
      have hn : (n : G) ∈ N := n.2
      have hq' : (n : G)⁻¹ * q * (n : G) ∈ Q := by
        have hmem := (Subgroup.mem_normalizer_iff.mp hn ((n : G)⁻¹ * q * (n : G))).mpr
        apply hmem
        have : (n : G) * ((n : G)⁻¹ * q * (n : G)) * (n : G)⁻¹ = q := by group
        rw [this]
        exact hq
      have hh' : (h : G) ∈ Subgroup.centralizer (Q : Set G) := hH_eq ▸ hh
      have hcomm := Subgroup.mem_centralizer_iff.mp hh' ((n : G)⁻¹ * q * (n : G)) hq'
      calc
        q * ((n : G) * (h : G) * (n : G)⁻¹)
            = (n : G) * (((n : G)⁻¹ * q * (n : G)) * (h : G)) * (n : G)⁻¹ := by group
        _ = (n : G) * ((h : G) * ((n : G)⁻¹ * q * (n : G))) * (n : G)⁻¹ := by rw [hcomm]
        _ = (n : G) * (h : G) * (n : G)⁻¹ * q := by group
    let PN : Subgroup N := P.toSubgroup.subgroupOf N
    have hPN_p : IsPGroup p PN := P.isPGroup'.comap_subtype
    have hPN_max : ∀ {R : Subgroup N}, IsPGroup p R → PN ≤ R → R = PN := by
      intro R hRp hle
      let R' : Subgroup G := R.map N.subtype
      have hR'_p : IsPGroup p R' := hRp.map N.subtype
      have hP_le_R' : (P : Subgroup G) ≤ R' := by
        intro x hx
        exact ⟨⟨x, hPnorm hx⟩, hle hx, rfl⟩
      have hR'_eq : R' = (P : Subgroup G) := P.is_maximal' hR'_p hP_le_R'
      refine le_antisymm ?_ hle
      intro x hx
      have : (x : G) ∈ (P : Subgroup G) := hR'_eq ▸ ⟨x, hx, rfl⟩
      exact this
    let PNSylow : Sylow p N :=
      { toSubgroup := PN
        isPGroup' := hPN_p
        is_maximal' := hPN_max }
    let Z : Subgroup H := P.toSubgroup.subgroupOf H
    have hZ_p : IsPGroup p Z := P.isPGroup'.comap_subtype
    have hZ_max : ∀ {R : Subgroup H}, IsPGroup p R → Z ≤ R → R = Z := by
      intro R hRp hZR
      let iHN : H →* N := Subgroup.inclusion hHN
      let RN : Subgroup N := R.map iHN
      have hRN_p : IsPGroup p RN := hRp.map iHN
      have hRN_le_HN : RN ≤ HN := by
        rintro _ ⟨h, _, rfl⟩
        exact h.2
      obtain ⟨S, hRN_le_S⟩ := hRN_p.exists_le_sylow
      haveI : Finite (Sylow p N) := inferInstance
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N PNSylow S
      let φ : R → Z := fun r =>
        let x : N := g⁻¹ * iHN r.1 * g
        have hxPN : x ∈ PN := by
          have hrS : iHN r.1 ∈ (S : Subgroup N) := hRN_le_S ⟨r.1, r.2, rfl⟩
          rw [← hg] at hrS
          rcases hrS with ⟨y, hy, hy_eq⟩
          have : x = y := by
            have := congr_arg (fun t : N => g⁻¹ * t * g) hy_eq
            simpa [x, mul_assoc] using this.symm
          rw [this]
          exact hy
        have hxHN : x ∈ HN := hHN_norm.conj_mem' (iHN r.1) (hRN_le_HN ⟨r.1, r.2, rfl⟩) g
        ⟨⟨x.1, hxHN⟩, hxPN⟩
      have hφ_inj : Function.Injective φ := by
        intro r₁ r₂ heq
        have hval : (g⁻¹ * iHN r₁.1 * g).1 = (g⁻¹ * iHN r₂.1 * g).1 :=
          congr_arg (fun z : Z => z.1.1) heq
        have hn_eq : g⁻¹ * iHN r₁.1 * g = g⁻¹ * iHN r₂.1 * g := Subtype.ext hval
        have hi_eq : iHN r₁.1 = iHN r₂.1 := by
          have := congr_arg (fun t : N => g * t * g⁻¹) hn_eq
          simpa [mul_assoc] using this
        have hh_eq : r₁.1 = r₂.1 := Subgroup.inclusion_injective hHN hi_eq
        exact Subtype.ext hh_eq
      have hcard_le : Nat.card R ≤ Nat.card Z := Nat.card_le_card_of_injective φ hφ_inj
      exact (Subgroup.eq_of_le_of_card_ge hZR hcard_le).symm
    let ZSylow : Sylow p H :=
      { toSubgroup := Z
        isPGroup' := hZ_p
        is_maximal' := hZ_max }
    haveI : ZSylow.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    haveI : Finite (Sylow p H) := ZSylow.finite_of_finiteIndex
    have hnc : Subgroup.normalizer (ZSylow : Subgroup H) ≤
        Subgroup.centralizer (ZSylow : Set H) := by
      intro h _
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      have hzP : z.1 ∈ (P : Subgroup G) := hz
      have hzC : z.1 ∈ Subgroup.centralizer (Q : Set G) := hH_eq ▸ z.2
      have hzQ : z.1 ∈ Q := hself ⟨hzP, hzC⟩
      have hhC : h.1 ∈ Subgroup.centralizer (Q : Set G) := hH_eq ▸ h.2
      ext
      exact Subgroup.mem_centralizer_iff.mp hhC z.1 hzQ
    let K : Subgroup H := (MonoidHom.transferSylow ZSylow hnc).ker
    have hKn : K.Normal := MonoidHom.normal_ker _
    have hKcard : ¬ p ∣ Nat.card K := MonoidHom.not_dvd_card_ker_transferSylow ZSylow hnc
    have hKcompl : K.IsComplement' (ZSylow : Subgroup H) :=
      MonoidHom.ker_transferSylow_isComplement' ZSylow hnc
    obtain ⟨k, hk⟩ := ZSylow.isPGroup'.exists_card_eq
    have hKidx : K.index = p ^ k := by
      rw [← hKcompl.card_right]
      exact hk
    exact ⟨K, hKn, hKcard, k, hKidx⟩

private lemma self_centralizing_pgroup_isPBase {G : Type} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (Q : Subgroup G) (hQp : IsPGroup p Q)
    (hself : Subgroup.centralizer (Q : Set G) ≤ Q)
    (Δ : Finset G) (hΔcl : Subgroup.closure (Δ : Set G) = Q) :
    OMA.S_arxiv_2103_04040.IsPBase p Δ := by
  haveI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_⟩
  · rw [hΔcl]
    exact hQp
  · let H : Subgroup G := Subgroup.centralizer (Δ : Set G)
    have hH_eq : H = Subgroup.centralizer (Q : Set G) := by
      have h1 : Subgroup.centralizer ((Subgroup.closure (Δ : Set G) : Subgroup G) : Set G) =
          Subgroup.centralizer (Δ : Set G) := Subgroup.centralizer_closure (Δ : Set G)
      rw [hΔcl] at h1
      exact h1.symm
    have hHQ : H ≤ Q := hH_eq ▸ hself
    have hHp : IsPGroup p H := hQp.to_le hHQ
    obtain ⟨k, hk⟩ := hHp.exists_card_eq
    refine ⟨(⊥ : Subgroup H), inferInstance, ?_, k, ?_⟩
    · simp [hp.ne_one]
    · rw [Subgroup.index_bot, hk]

private lemma prime_two_or_three_or_ge_five {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  by_cases hp2 : p = 2
  · exact Or.inl hp2
  · by_cases hp3 : p = 3
    · exact Or.inr (Or.inl hp3)
    · have hp4 : p ≠ 4 := by
        intro h4
        rw [h4] at hp
        norm_num at hp
      exact Or.inr (Or.inr (by omega))

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    IsSolvable G → 5 ≤ p →
    ¬ OMA.S_arxiv_2103_04040.IsPNilpotent p G →
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    Subgroup.center G = ⊥ →
    (∀ (P : Sylow p G) (Δ : Finset G), Δ.card ≤ 2 →
      Subgroup.closure (Δ : Set G) ≠ (P : Subgroup G)) →
    (∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    (∀ (Q : Subgroup G), IsPGroup p Q → Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    IsSolvable G → (p = 2 ∨ p = 3) →
    ¬ OMA.S_arxiv_2103_04040.IsPNilpotent p G →
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    Subgroup.center G = ⊥ →
    (∀ (P : Sylow p G) (Δ : Finset G), Δ.card ≤ 2 →
      Subgroup.closure (Δ : Set G) ≠ (P : Subgroup G)) →
    (∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    (∀ (Q : Subgroup G), IsPGroup p Q → Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime →
    ¬ IsSolvable G →
    ¬ OMA.S_arxiv_2103_04040.IsPNilpotent p G →
    (∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) →
    Subgroup.center G = ⊥ →
    (∀ (P : Sylow p G) (Δ : Finset G), Δ.card ≤ 2 →
      Subgroup.closure (Δ : Set G) ≠ (P : Subgroup G)) →
    (∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    (∀ (Q : Subgroup G), IsPGroup p Q → Subgroup.centralizer (Q : Set G) ≤ Q →
      ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q) →
    ∃ Δ : Finset G, Δ.card ≤ 2 ∧ OMA.S_arxiv_2103_04040.IsPBase p Δ

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2103_04040_R1.H2 := by
  intro h1 h2 h3 G _ _ p hp hnp hOp hZ hNoP
  by_cases hlem7 : ∃ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) ∧
      (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) ∧
      (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q ∧
      ∃ Δ : Finset G, Δ.card ≤ 2 ∧ Subgroup.closure (Δ : Set G) = Q
  · obtain ⟨P, Q, hQP, hPnorm, hself, Δ, hcard, hcl⟩ := hlem7
    exact ⟨Δ, hcard, sambale_lemma7_isPBase hp P Q hQP hPnorm hself Δ hcl⟩
  · have hNoLem7 : ∀ (P : Sylow p G) (Q : Subgroup G), Q ≤ (P : Subgroup G) →
        (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) →
        (P : Subgroup G) ⊓ Subgroup.centralizer (Q : Set G) ≤ Q →
        ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q := by
      intro P Q hQP hPnorm hself Δ hcard hcl
      exact hlem7 ⟨P, Q, hQP, hPnorm, hself, Δ, hcard, hcl⟩
    by_cases hsc : ∃ (Q : Subgroup G), IsPGroup p Q ∧
        Subgroup.centralizer (Q : Set G) ≤ Q ∧
        ∃ Δ : Finset G, Δ.card ≤ 2 ∧ Subgroup.closure (Δ : Set G) = Q
    · obtain ⟨Q, hQp, hself, Δ, hcard, hcl⟩ := hsc
      exact ⟨Δ, hcard, self_centralizing_pgroup_isPBase hp Q hQp hself Δ hcl⟩
    · have hNoSelf : ∀ (Q : Subgroup G), IsPGroup p Q →
          Subgroup.centralizer (Q : Set G) ≤ Q →
          ∀ Δ : Finset G, Δ.card ≤ 2 → Subgroup.closure (Δ : Set G) ≠ Q := by
        intro Q hQp hself Δ hcard hcl
        exact hsc ⟨Q, hQp, hself, Δ, hcard, hcl⟩
      by_cases hsolv : IsSolvable G
      · rcases prime_two_or_three_or_ge_five hp with hp2 | hp3 | hp5
        · exact h2 G p hp hsolv (Or.inl hp2) hnp hOp hZ hNoP hNoLem7 hNoSelf
        · exact h2 G p hp hsolv (Or.inr hp3) hnp hOp hZ hNoP hNoLem7 hNoSelf
        · exact h1 G p hp hsolv hp5 hnp hOp hZ hNoP hNoLem7 hNoSelf
      · exact h3 G p hp hsolv hnp hOp hZ hNoP hNoLem7 hNoSelf

end OMA.R_arxiv_2103_04040_R1_H2_R1
