import OMAStatements.S_mo_278218

/-! Credit: @bigdegenenergy.

The same-prime case is a Sylow argument, including when a complementary
prime equals the distinguished prime. The remaining question is whether a
configuration at one prime forces an additional proper overgroup for every
candidate at a different prime. Both hypotheses are stated in the smallest
type universe; the combination transports a finite group there by isomorphism.
-/

namespace OMA.R_mo_278218_R1

open OMA.S_mo_278218 (Config)
open scoped Pointwise

/-- At a fixed distinguished prime, the maximal overgroups are conjugate. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    ∀ (p q s : ℕ) (L M L' M' : Subgroup G),
      Config G p q L M → Config G p s L' M' →
        ∃ g : G, (MulAut.conj g).mapSubgroup M = M'

/-- At a different prime, the proposed maximal overgroup is not unique. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    ∀ (p q r s : ℕ) (L M L' M' : Subgroup G),
      Config G p q L M → p ≠ r → r.Prime → s.Prime → Nat.card L' = r →
      IsCoatom M' →
      (∃ φ : Multiplicative (ZMod s) →* MulAut (Multiplicative (ZMod r)),
        Nonempty (M' ≃* SemidirectProduct (Multiplicative (ZMod r))
          (Multiplicative (ZMod s)) φ)) →
      L' < M' → ∃ K : Subgroup G, L' < K ∧ K ≠ ⊤ ∧ K ≠ M'

lemma card_overgroup {G : Type*} [Group G] {p q : ℕ} {L M : Subgroup G}
    (h : Config G p q L M) : Nat.card M = p * q := by
  obtain ⟨φ, ⟨e⟩⟩ := h.2.2.2.2.1
  calc
    Nat.card M = Nat.card (SemidirectProduct (Multiplicative (ZMod p))
        (Multiplicative (ZMod q)) φ) := Nat.card_congr e.toEquiv
    _ = p * q := by
      rw [SemidirectProduct.card]
      exact congrArg₂ (· * ·) (Nat.card_zmod p) (Nat.card_zmod q)

private lemma not_pgroup_of_config {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p q : ℕ} {L M : Subgroup G} (h : Config G p q L M) : ¬ IsPGroup p G := by
  intro hG
  letI : Fact p.Prime := ⟨h.1⟩
  have hc : Subgroup.center G = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance).resolve_left
      (ne_of_gt hG.bot_lt_center)
  letI : IsMulCommutative G := Subgroup.center_eq_top_iff.mp hc
  have hpG : (Nat.card G).Prime := Group.is_simple_iff_prime_card.mp inferInstance
  have hd : p * q ∣ Nat.card G := (card_overgroup h) ▸ M.card_subgroup_dvd_card
  rcases (Nat.dvd_prime hpG).mp hd with hOne | hEq
  · have hp := h.1.one_lt
    have hq := h.2.1.one_lt
    nlinarith
  · have hpDvd : p ∣ Nat.card G := dvd_trans ⟨q, rfl⟩ hd
    rcases (Nat.dvd_prime hpG).mp hpDvd with hOne | hP
    · exact h.1.ne_one hOne
    · have hCancel : p * q = p * 1 := by simpa using hEq.trans hP.symm
      exact h.2.1.ne_one (mul_left_cancel₀ h.1.ne_zero hCancel)

private lemma sylow_for_config {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p q : ℕ} {L M : Subgroup G} (h : Config G p q L M) :
    ∃ P : Sylow p G, (P : Subgroup G) = if p = q then M else L := by
  have hh := h
  obtain ⟨hp, hq, hL, _, _, hLM, huniq⟩ := hh
  letI : Fact p.Prime := ⟨hp⟩
  have hproper (P : Sylow p G) : (P : Subgroup G) ≠ ⊤ := by
    intro heq
    have hP : IsPGroup p (P : Subgroup G) := P.isPGroup'
    rw [heq] at hP
    exact not_pgroup_of_config h (hP.of_equiv Subgroup.topEquiv)
  by_cases hpq : p = q
  · rw [if_pos hpq]
    have hMp : IsPGroup p M := IsPGroup.iff_card.mpr
      ⟨2, by rw [card_overgroup h, ← hpq, pow_two]⟩
    obtain ⟨P, hMP⟩ := hMp.exists_le_sylow
    exact ⟨P, huniq _ (hLM.trans_le hMP) (hproper P)⟩
  · rw [if_neg hpq]
    have hLp : IsPGroup p L := IsPGroup.iff_card.mpr ⟨1, by simpa using hL⟩
    obtain ⟨P, hLP⟩ := hLp.exists_le_sylow
    refine ⟨P, ?_⟩
    by_contra hne
    have heq := huniq (P : Subgroup G) (lt_of_le_of_ne hLP (Ne.symm hne)) (hproper P)
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup'
    have hpn : p * q = p ^ n := by
      change Nat.card (P : Subgroup G) = p ^ n at hn
      rwa [heq, card_overgroup h] at hn
    have hdiv : q ∣ p ^ n := by rw [← hpn]; exact ⟨p, Nat.mul_comm p q⟩
    exact hpq (Nat.prime_eq_prime_of_dvd_pow hq hp hdiv).symm

/-- Sylow conjugacy, followed by the uniqueness of the proper overgroup. -/
theorem same_prime : H1 := by
  intro G _ _ hSimple p q s L M L' M' h h'
  letI : IsSimpleGroup G := hSimple
  letI : Fact p.Prime := ⟨h.1⟩
  obtain ⟨P, hP⟩ := sylow_for_config h
  obtain ⟨Q, hQ⟩ := sylow_for_config h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (M := G) P Q
  have hconj : (MulAut.conj g).mapSubgroup (P : Subgroup G) = (Q : Subgroup G) := by
    change MulAut.conj g • (P : Subgroup G) = (Q : Subgroup G)
    rw [← Sylow.coe_subgroup_smul, hg]
  have hc : Nat.card (P : Subgroup G) = Nat.card (Q : Subgroup G) :=
    P.card_eq_multiplicity.trans Q.card_eq_multiplicity.symm
  by_cases hpq : p = q <;> by_cases hps : p = s <;>
    (first | rw [if_pos hpq] at hP | rw [if_neg hpq] at hP) <;>
    (first | rw [if_pos hps] at hQ | rw [if_neg hps] at hQ)
  · exact ⟨g, by simpa only [hP, hQ] using hconj⟩
  · rw [hP, hQ, card_overgroup h, h'.2.2.1, ← hpq] at hc
    exact (h.1.ne_one (mul_left_cancel₀ h.1.ne_zero (hc.trans (mul_one p).symm))).elim
  · rw [hP, hQ, h.2.2.1, card_overgroup h', ← hps] at hc
    exact (h.1.ne_one (mul_left_cancel₀ h.1.ne_zero (hc.symm.trans (mul_one p).symm))).elim
  · let e := (MulAut.conj g).mapSubgroup
    have heL : e L = L' := by simpa only [hP, hQ] using hconj
    have hlt : L' < e M := heL ▸ e.strictMono h.2.2.2.2.2.1
    have hpr : e M ≠ ⊤ := by
      intro he
      apply h.2.2.2.1.1
      exact e.injective (he.trans e.map_top.symm)
    exact ⟨g, h'.2.2.2.2.2.2 (e M) hlt hpr⟩

private lemma config_map {G D : Type*} [Group G] [Group D] (e : G ≃* D)
    {p q : ℕ} {L M : Subgroup G} (h : Config G p q L M) :
    Config D p q (e.mapSubgroup L) (e.mapSubgroup M) := by
  obtain ⟨hp, hq, hL, hM, ⟨φ, ⟨f⟩⟩, hlt, huniq⟩ := h
  refine ⟨hp, hq, (Nat.card_congr (e.subgroupMap L).symm.toEquiv).trans hL,
    (e.mapSubgroup.isCoatom_iff M).mpr hM, ⟨φ, ⟨(e.subgroupMap M).symm.trans f⟩⟩,
    e.mapSubgroup.strictMono hlt, ?_⟩
  intro K hltK hproper
  obtain ⟨K, rfl⟩ := e.mapSubgroup.surjective K
  have hK : K ≠ ⊤ := by
    rintro rfl
    exact hproper e.mapSubgroup.map_top
  exact congrArg e.mapSubgroup (huniq K (e.mapSubgroup.lt_iff_lt.mp hltK) hK)

private lemma combine_small (hSame : H1) (hCross : H2) (G : Type) [Group G] [Finite G]
    (hSimple : IsSimpleGroup G) {p q r s : ℕ} {L M L' M' : Subgroup G}
    (h : Config G p q L M) (h' : Config G r s L' M') : p = r ∧ q = s := by
  have hpr : p = r := by
    by_contra hne
    obtain ⟨hr, hs, hL', hM', hsd', hlt', huniq'⟩ := h'
    obtain ⟨K, hlt, hproper, hdiff⟩ := hCross G hSimple p q r s L M L' M'
      h hne hr hs hL' hM' hsd' hlt'
    exact hdiff (huniq' K hlt hproper)
  subst r
  refine ⟨rfl, ?_⟩
  obtain ⟨g, hg⟩ := hSame G hSimple p q s L M L' M' h h'
  let e := (MulAut.conj g).subgroupMap M
  have hc : Nat.card M = Nat.card M' := (Nat.card_congr e.toEquiv).trans
    (congrArg (fun K : Subgroup G => Nat.card K) hg)
  rw [card_overgroup h, card_overgroup h'] at hc
  exact mul_left_cancel₀ h.1.ne_zero hc

theorem main : H1 → H2 → type_of% @OMA.S_mo_278218.main := by
  intro hSame hCross G _ _ hSimple p q r s L M L' M' h h'
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  haveI : Finite (Shrink.{0} G) := Finite.of_equiv G e.toEquiv
  exact combine_small hSame hCross (Shrink.{0} G) (e.isSimpleGroup_congr.mp hSimple)
    (config_map e h) (config_map e h')

end OMA.R_mo_278218_R1
