-- Credit: @longvvy
import OMAReductions.R_arxiv_2302_05784_R1
import Mathlib

namespace Arxiv230205784H1

open Subgroup OMA.S_arxiv_2302_05784

section CyclicSubgroups

variable {H : Type} [Group H] [Finite H]

open Classical in
noncomputable def cyclicFinset (H : Type) [Group H] [Finite H] : Finset (Subgroup H) :=
  letI : Finite (Subgroup H) :=
    Finite.of_injective (fun K : Subgroup H => (K : Set H)) SetLike.coe_injective
  (Set.toFinite {C : Subgroup H | IsCyclic C}).toFinset

lemma mem_cyclicFinset {C : Subgroup H} : C ∈ cyclicFinset H ↔ IsCyclic C := by
  classical
  simp [cyclicFinset]

lemma bot_mem_cyclicFinset : (⊥ : Subgroup H) ∈ cyclicFinset H :=
  mem_cyclicFinset.mpr inferInstance

lemma one_le_card_cyclicFinset : 1 ≤ (cyclicFinset H).card :=
  Finset.card_pos.mpr ⟨⊥, bot_mem_cyclicFinset⟩

lemma cyclic_sub_le_of_card_dvd {C K₁ K₂ : Subgroup H} (hC : IsCyclic C)
    (h1 : K₁ ≤ C) (h2 : K₂ ≤ C) (hdvd : Nat.card K₁ ∣ Nat.card K₂) : K₁ ≤ K₂ := by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top C).mp hC
  have hK2zp : K₂ ≤ Subgroup.zpowers g := hg.symm ▸ h2
  obtain ⟨m, hm⟩ := (Subgroup.le_zpowers_iff g K₂).mp hK2zp
  have hord_g : orderOf g = Nat.card C := by rw [← Nat.card_zpowers, hg]
  have hd_pos : 0 < Nat.card K₂ := Nat.card_pos
  have hm_card : Nat.card K₂ = orderOf g / (orderOf g).gcd m := by
    rw [hm, Nat.card_zpowers, orderOf_pow]
  set d := Nat.card K₂
  set r := (orderOf g).gcd m
  have hr_dvd_ord : r ∣ orderOf g := Nat.gcd_dvd_left _ _
  have hmul : r * d = orderOf g := by
    rw [hm_card]
    exact Nat.mul_div_cancel' hr_dvd_ord
  intro x hx
  have hxC : x ∈ Subgroup.zpowers g := hg.symm ▸ h1 hx
  obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr hxC
  dsimp only at hk
  have hx_pow : x ^ Nat.card K₁ = 1 := by
    have : Fintype K₁ := Fintype.ofFinite K₁
    have h1x : (⟨x, hx⟩ : K₁) ^ Nat.card K₁ = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    exact congr_arg Subtype.val h1x
  have hx_pow_d : x ^ d = 1 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, pow_mul, hx_pow, one_pow]
  have hgk_d : g ^ (k * d) = 1 := by
    rw [pow_mul, hk, hx_pow_d]
  have hord_dvd : orderOf g ∣ k * d := orderOf_dvd_of_pow_eq_one hgk_d
  have hr_dvd_k : r ∣ k := by
    rw [← hmul] at hord_dvd
    exact Nat.dvd_of_mul_dvd_mul_right hd_pos hord_dvd
  have hgr_mem : g ^ r ∈ K₂ := by
    rw [hm]
    have hbez : (r : ℤ) =
        (orderOf g : ℤ) * Nat.gcdA (orderOf g) m + (m : ℤ) * Nat.gcdB (orderOf g) m :=
      Nat.gcd_eq_gcd_ab (orderOf g) m
    have hpow : g ^ r =
        (g ^ orderOf g) ^ Nat.gcdA (orderOf g) m * (g ^ m) ^ Nat.gcdB (orderOf g) m := by
      rw [← zpow_natCast, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    rw [pow_orderOf_eq_one, one_zpow, one_mul] at hpow
    rw [hpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers (g ^ m)) _
  obtain ⟨s, hs⟩ := hr_dvd_k
  have hx_eq : x = (g ^ r) ^ s := by rw [← hk, hs, pow_mul]
  rw [hx_eq]
  exact Subgroup.pow_mem K₂ hgr_mem s

lemma cyclic_sub_eq_of_card_eq {C K₁ K₂ : Subgroup H} (hC : IsCyclic C)
    (h1 : K₁ ≤ C) (h2 : K₂ ≤ C) (heq : Nat.card K₁ = Nat.card K₂) : K₁ = K₂ :=
  le_antisymm
    (cyclic_sub_le_of_card_dvd hC h1 h2 (heq ▸ dvd_rfl))
    (cyclic_sub_le_of_card_dvd hC h2 h1 (heq ▸ dvd_rfl))

lemma cyclic_exists_sub_of_dvd {C : Subgroup H} (hC : IsCyclic C) {d : ℕ} (hd : d ∣ Nat.card C) :
    ∃ K ≤ C, IsCyclic K ∧ Nat.card K = d := by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top C).mp hC
  have hord_g : orderOf g = Nat.card C := by rw [← Nat.card_zpowers, hg]
  have hd_ord : d ∣ orderOf g := hord_g ▸ hd
  set q := orderOf g / d
  have hq_dvd : q ∣ orderOf g := Nat.div_dvd_of_dvd hd_ord
  refine ⟨Subgroup.zpowers (g ^ q), ?_, Subgroup.isCyclic_zpowers _, ?_⟩
  · rw [← hg]
    exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g q)
  · rw [Nat.card_zpowers, orderOf_pow, Nat.gcd_eq_right hq_dvd]
    exact Nat.div_div_self hd_ord (by rw [hord_g]; exact Nat.card_pos.ne')

lemma card_lt_card_of_lt {K₁ K₂ : Subgroup H} (hlt : K₁ < K₂) : Nat.card K₁ < Nat.card K₂ := by
  refine lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun h => hlt.ne ?_
  have hsub : (K₁ : Set H) ⊆ (K₂ : Set H) := hlt.le
  have hle : (K₂ : Set H) ⊆ (K₁ : Set H) := by
    intro x hx
    by_contra hnx
    have hcard : Nat.card K₁ < Nat.card K₂ := by
      have hnc : (K₁ : Set H).ncard < (K₂ : Set H).ncard :=
        Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnx (heq ▸ hx)⟩)
          (Set.toFinite _)
      rwa [Set.ncard_def, Set.ncard_def] at hnc
    exact hcard.ne h
  exact SetLike.coe_injective (Set.Subset.antisymm hsub hle)

lemma edge_iff_prime_index {p₁ p₂ : Subgroup H} :
    (IsCyclic p₁ ∧ IsCyclic p₂ ∧ p₁ < p₂ ∧ ¬ ∃ K : Subgroup H, IsCyclic K ∧ p₁ < K ∧ K < p₂) ↔
      (IsCyclic p₂ ∧ p₁ ≤ p₂ ∧ ∃ q : ℕ, q.Prime ∧ Nat.card p₂ = Nat.card p₁ * q) := by
  constructor
  · rintro ⟨_, hp2, hlt, hno⟩
    refine ⟨hp2, hlt.le, ?_⟩
    have hdvd : Nat.card p₁ ∣ Nat.card p₂ := Subgroup.card_dvd_of_le hlt.le
    obtain ⟨m, hm⟩ := hdvd
    have hcard_lt : Nat.card p₁ < Nat.card p₂ := card_lt_card_of_lt hlt
    have hm1 : 1 < m := by nlinarith [Nat.card_pos (α := p₁)]
    by_cases hm_prime : m.Prime
    · exact ⟨m, hm_prime, hm⟩
    · exfalso
      set q := m.minFac
      have hq_prime : q.Prime := Nat.minFac_prime hm1.ne'
      have hq_dvd : q ∣ m := Nat.minFac_dvd m
      have hq_lt : q < m :=
        lt_of_le_of_ne (Nat.le_of_dvd (by omega) hq_dvd) fun h => hm_prime (h ▸ hq_prime)
      have hkdvd : Nat.card p₁ * q ∣ Nat.card p₂ := by
        rw [hm]
        exact mul_dvd_mul_left _ hq_dvd
      obtain ⟨K, hKp2, hKcyc, hKcard⟩ := cyclic_exists_sub_of_dvd hp2 hkdvd
      have hp1K : p₁ ≤ K :=
        cyclic_sub_le_of_card_dvd hp2 hlt.le hKp2 (hKcard ▸ dvd_mul_right _ _)
      have hp1_lt_K : p₁ < K := lt_of_le_of_ne hp1K fun heq => by
        have : Nat.card p₁ = Nat.card K := by rw [heq]
        rw [hKcard] at this
        have := hq_prime.one_lt
        nlinarith [Nat.card_pos (α := p₁)]
      have hK_lt_p2 : K < p₂ := lt_of_le_of_ne hKp2 fun heq => by
        have : Nat.card K = Nat.card p₂ := by rw [heq]
        rw [hKcard, hm] at this
        have : q = m := Nat.eq_of_mul_eq_mul_left Nat.card_pos this
        exact hq_lt.ne this
      exact hno ⟨K, hKcyc, hp1_lt_K, hK_lt_p2⟩
  · rintro ⟨hp2, hle, q, hq_prime, hcard⟩
    refine ⟨Subgroup.isCyclic_of_le hle, hp2, ?_, ?_⟩
    · refine lt_of_le_of_ne hle fun heq => ?_
      have : Nat.card p₁ = Nat.card p₂ := by rw [heq]
      rw [hcard] at this
      have := hq_prime.one_lt
      nlinarith [Nat.card_pos (α := p₁)]
    · rintro ⟨K, _, hp1K, hKp2⟩
      have h1 : Nat.card p₁ < Nat.card K := card_lt_card_of_lt hp1K
      have h2 : Nat.card K < Nat.card p₂ := card_lt_card_of_lt hKp2
      obtain ⟨a, ha⟩ := Subgroup.card_dvd_of_le hp1K.le
      obtain ⟨b, hb⟩ := Subgroup.card_dvd_of_le hKp2.le
      have hab : a * b = q := by
        have heq : Nat.card p₁ * (a * b) = Nat.card p₁ * q := by
          calc Nat.card p₁ * (a * b) = (Nat.card p₁ * a) * b := by ring
            _ = Nat.card K * b := by rw [← ha]
            _ = Nat.card p₂ := hb.symm
            _ = Nat.card p₁ * q := hcard
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos heq
      have ha1 : 1 < a := by nlinarith [Nat.card_pos (α := p₁)]
      have hb1 : 1 < b := by nlinarith [Nat.card_pos (α := K)]
      rcases (Nat.dvd_prime hq_prime).mp ⟨b, hab.symm⟩ with ha_eq | ha_eq
      · omega
      · rw [ha_eq] at hab
        have : b = 1 := by nlinarith [hq_prime.pos]
        omega

lemma edgeCount_eq_sum_primeFactors (H : Type) [Group H] [Finite H] :
    edgeCount H = ∑ C ∈ cyclicFinset H, (Nat.card C).primeFactors.card := by
  classical
  have : Finite (Subgroup H) :=
    Finite.of_injective (fun K : Subgroup H => (K : Set H)) SetLike.coe_injective
  letI : Fintype (Subgroup H) := Fintype.ofFinite (Subgroup H)
  let Eset : Set (Subgroup H × Subgroup H) :=
    {p | IsCyclic p.1 ∧ IsCyclic p.2 ∧ p.1 < p.2 ∧
      ¬ ∃ K : Subgroup H, IsCyclic K ∧ p.1 < K ∧ K < p.2}
  have hE : edgeCount H = (Set.toFinite Eset).toFinset.card :=
    Set.ncard_eq_toFinset_card Eset (Set.toFinite Eset)
  rw [hE]
  have hpart : (Set.toFinite Eset).toFinset =
      ((cyclicFinset H).sigma (fun C => Finset.univ.filter (fun p₁ : Subgroup H =>
        p₁ ≤ C ∧ ∃ q : ℕ, q.Prime ∧ Nat.card C = Nat.card p₁ * q))).map
      ⟨fun x => (x.2, x.1), fun x y h => by cases x; cases y; simp_all⟩ := by
    ext ⟨p₁, p₂⟩
    simp only [Set.Finite.mem_toFinset, Eset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_sigma,
      mem_cyclicFinset, Finset.mem_filter, Finset.mem_univ, true_and, Sigma.exists]
    rw [edge_iff_prime_index]
    constructor
    · rintro ⟨hp2, hle, q, hq, hcard⟩
      exact ⟨p₂, p₁, ⟨hp2, hle, q, hq, hcard⟩, rfl⟩
    · rintro ⟨C, K, ⟨hC, hle, q, hq, hcard⟩, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hC, hle, q, hq, hcard⟩
  rw [hpart, Finset.card_map, Finset.card_sigma]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hCcyc : IsCyclic C := mem_cyclicFinset.mp hC
  refine Finset.card_bij (fun p₁ _ => Nat.card C / Nat.card p₁) ?_ ?_ ?_
  · intro p₁ hp₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
    rcases hp₁ with ⟨_, q, hq_prime, hcard⟩
    have hdiv : Nat.card C / Nat.card p₁ = q := by
      rw [hcard, Nat.mul_div_cancel_left _ Nat.card_pos]
    rw [hdiv]
    refine Nat.mem_primeFactors.mpr ⟨hq_prime, ?_, (Nat.card_pos (α := C)).ne'⟩
    exact ⟨Nat.card p₁, by rw [hcard, mul_comm]⟩
  · intro p₁ hp₁ p₁' hp₁' heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₁'
    rcases hp₁ with ⟨hle, q, hqp, hcard⟩
    rcases hp₁' with ⟨hle', q', _, hcard'⟩
    have hdiv1 : Nat.card C / Nat.card p₁ = q := by rw [hcard, Nat.mul_div_cancel_left _ Nat.card_pos]
    have hdiv2 : Nat.card C / Nat.card p₁' = q' := by rw [hcard', Nat.mul_div_cancel_left _ Nat.card_pos]
    have hqq : q = q' := hdiv1.symm.trans (heq.trans hdiv2)
    have hcard_eq : Nat.card p₁ = Nat.card p₁' := by
      have : Nat.card p₁ * q = Nat.card p₁' * q := by rw [← hcard, hcard', hqq]
      exact Nat.eq_of_mul_eq_mul_right hqp.pos this
    exact cyclic_sub_eq_of_card_eq hCcyc hle hle' hcard_eq
  · intro q hq
    obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
    set d := Nat.card C / q
    have hd_dvd : d ∣ Nat.card C := Nat.div_dvd_of_dvd hq_dvd
    obtain ⟨p₁, hp₁C, _, hp₁_card⟩ := cyclic_exists_sub_of_dvd hCcyc hd_dvd
    refine ⟨p₁, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hp₁C, q, hq_prime, ?_⟩
      rw [hp₁_card, Nat.div_mul_cancel hq_dvd]
    · rw [hp₁_card, Nat.div_div_self hq_dvd (Nat.card_pos (α := C)).ne']

end CyclicSubgroups

section PGroupBounds

lemma card_cyclicFinset_ge_of_isPGroup {p : ℕ} (hp : p.Prime) :
    ∀ (k : ℕ) (R : Type) [Group R] [Finite R],
      IsPGroup p R → Nat.card R = p ^ k → k + 1 ≤ (cyclicFinset R).card
  | 0, R, _, _, _, _ => one_le_card_cyclicFinset
  | k + 1, R, _, _, hR, hcard => by
    classical
    have hle_card : p ^ k ≤ Nat.card R := by
      rw [hcard]
      exact Nat.pow_le_pow_right hp.pos (Nat.le_succ k)
    obtain ⟨M, hMcard⟩ := Sylow.exists_subgroup_card_pow_prime_of_le_card hp hR hle_card
    have hM_pg : IsPGroup p M := hR.to_subgroup M
    have ih := card_cyclicFinset_ge_of_isPGroup hp k M hM_pg hMcard
    let img : Finset (Subgroup R) := (cyclicFinset M).image (Subgroup.map M.subtype)
    have himg_card : img.card = (cyclicFinset M).card :=
      Finset.card_image_of_injective _ (Subgroup.map_injective M.subtype_injective)
    have himg_sub : img ⊆ cyclicFinset R := by
      intro K hK
      rcases Finset.mem_image.mp hK with ⟨L, hL, rfl⟩
      rw [mem_cyclicFinset] at hL ⊢
      let e : L ≃* L.map M.subtype := L.equivMapOfInjective M.subtype M.subtype_injective
      exact (e.isCyclic).mp hL
    have hM_ne_top : M ≠ ⊤ := by
      intro htop
      have h1 : Nat.card M = Nat.card R := by rw [htop, Subgroup.card_top]
      rw [hMcard, hcard] at h1
      have hlt : p ^ k < p ^ (k + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)
      exact hlt.ne h1
    obtain ⟨x, hx⟩ : ∃ x : R, x ∉ M := by
      by_contra h
      push Not at h
      exact hM_ne_top ((Subgroup.eq_top_iff' M).mpr h)
    have hzx_mem : Subgroup.zpowers x ∈ cyclicFinset R :=
      mem_cyclicFinset.mpr (Subgroup.isCyclic_zpowers x)
    have hzx_not_img : Subgroup.zpowers x ∉ img := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨L, _, hL⟩
      have hle : Subgroup.zpowers x ≤ M := by rw [← hL]; exact Subgroup.map_subtype_le L
      exact hx (hle (Subgroup.mem_zpowers x))
    have hss : img ⊂ cyclicFinset R :=
      Finset.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq => hzx_not_img (heq ▸ hzx_mem)⟩
    have hlt_card : img.card < (cyclicFinset R).card := Finset.card_lt_card hss
    omega

lemma card_cyclicFinset_le_of_isCyclic_of_isPGroup {p k : ℕ} (hp : p.Prime)
    (R : Type) [Group R] [Finite R] [hcyc : IsCyclic R] (hcard : Nat.card R = p ^ k) :
    (cyclicFinset R).card ≤ k + 1 := by
  classical
  have htop_cyc : IsCyclic (⊤ : Subgroup R) :=
    (Subgroup.topEquiv (G := R)).symm.isCyclic.mp hcyc
  have hinj : Set.InjOn (fun K : Subgroup R => (Nat.card K).factorization p) (cyclicFinset R) := by
    intro K₁ _ K₂ _ heq
    have hK1_dvd : Nat.card K₁ ∣ p ^ k := hcard ▸ Subgroup.card_subgroup_dvd_card K₁
    have hK2_dvd : Nat.card K₂ ∣ p ^ k := hcard ▸ Subgroup.card_subgroup_dvd_card K₂
    obtain ⟨i₁, _, hi1⟩ := (Nat.dvd_prime_pow hp).mp hK1_dvd
    obtain ⟨i₂, _, hi2⟩ := (Nat.dvd_prime_pow hp).mp hK2_dvd
    have heq' : i₁ = i₂ := by
      simpa [hi1, hi2, hp.factorization_pow] using heq
    have hcard_eq : Nat.card K₁ = Nat.card K₂ := by rw [hi1, hi2, heq']
    exact cyclic_sub_eq_of_card_eq htop_cyc le_top le_top hcard_eq
  have hsub : (cyclicFinset R).image (fun K : Subgroup R => (Nat.card K).factorization p) ⊆
      Finset.range (k + 1) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨K, _, rfl⟩
    have hK_dvd : Nat.card K ∣ p ^ k := hcard ▸ Subgroup.card_subgroup_dvd_card K
    obtain ⟨i, hi, hKi⟩ := (Nat.dvd_prime_pow hp).mp hK_dvd
    simp only [Finset.mem_range, hKi, hp.factorization_pow, Finsupp.single_eq_same]
    omega
  calc (cyclicFinset R).card
      = ((cyclicFinset R).image (fun K : Subgroup R => (Nat.card K).factorization p)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (k + 1)).card := Finset.card_le_card hsub
    _ = k + 1 := Finset.card_range (k + 1)

end PGroupBounds

section ProductDecomposition

lemma edgeCount_congr {G₁ G₂ : Type} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    edgeCount G₁ = edgeCount G₂ := by
  unfold edgeCount
  let f : Subgroup G₁ × Subgroup G₁ ≃ Subgroup G₂ × Subgroup G₂ :=
    Equiv.prodCongr e.mapSubgroup.toEquiv e.mapSubgroup.toEquiv
  refine Set.ncard_congr (fun p _ => f p) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ ⟨h1, h2, hlt, hno⟩
    have he1 : (p₁ ≃* e.mapSubgroup p₁) := p₁.equivMapOfInjective e.toMonoidHom e.injective
    have he2 : (p₂ ≃* e.mapSubgroup p₂) := p₂.equivMapOfInjective e.toMonoidHom e.injective
    refine ⟨(he1.isCyclic).mp h1, (he2.isCyclic).mp h2, e.mapSubgroup.lt_iff_lt.mpr hlt, ?_⟩
    rintro ⟨K, hK, h1K, hKp2⟩
    let K₁ := e.symm.mapSubgroup K
    have hK1_cyc : IsCyclic K₁ :=
      ((K.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).isCyclic).mp hK
    have hK1_eq : e.mapSubgroup K₁ = K := by
      ext x
      simp [K₁, MulEquiv.mapSubgroup]
    rw [← hK1_eq] at h1K hKp2
    exact hno ⟨K₁, hK1_cyc, e.mapSubgroup.lt_iff_lt.mp h1K, e.mapSubgroup.lt_iff_lt.mp hKp2⟩
  · intro a b _ _ hab
    exact f.injective hab
  · rintro ⟨q₁, q₂⟩ ⟨h1, h2, hlt, hno⟩
    refine ⟨(e.symm.mapSubgroup q₁, e.symm.mapSubgroup q₂), ?_, ?_⟩
    · have he1 := (q₁.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).isCyclic
      have he2 := (q₂.equivMapOfInjective e.symm.toMonoidHom e.symm.injective).isCyclic
      refine ⟨he1.mp h1, he2.mp h2, e.symm.mapSubgroup.lt_iff_lt.mpr hlt, ?_⟩
      rintro ⟨K, hK, h1K, hKq2⟩
      let K₂ := e.mapSubgroup K
      have hK2_cyc : IsCyclic K₂ :=
        ((K.equivMapOfInjective e.toMonoidHom e.injective).isCyclic).mp hK
      have hK2_eq : e.symm.mapSubgroup K₂ = K := by
        ext x
        simp [K₂, MulEquiv.mapSubgroup]
      rw [← hK2_eq] at h1K hKq2
      exact hno ⟨K₂, hK2_cyc, e.symm.mapSubgroup.lt_iff_lt.mp h1K, e.symm.mapSubgroup.lt_iff_lt.mp hKq2⟩
    · ext x <;> simp [f, MulEquiv.mapSubgroup]

lemma zpowers_eq_pi_zpowers {ι : Type} [Fintype ι] [DecidableEq ι]
    {P : ι → Type} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hcop : Pairwise fun i j => (Nat.card (P i)).Coprime (Nat.card (P j)))
    (g : ∀ i, P i) :
    Subgroup.zpowers g = Subgroup.pi Set.univ (fun i => Subgroup.zpowers (g i)) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.zpowers_le]
    intro i _
    exact Subgroup.mem_zpowers (g i)
  · rw [Subgroup.pi_le_iff]
    intro i
    rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
    change Pi.mulSingle i (g i) ∈ Subgroup.zpowers g
    set n := orderOf (g i)
    set M := ∏ j ∈ Finset.univ.erase i, orderOf (g j)
    have hcop_M : M.Coprime n := by
      refine Nat.Coprime.prod_left fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      exact ((hcop hne).coprime_dvd_left (orderOf_dvd_natCard (g j))).coprime_dvd_right
        (orderOf_dvd_natCard (g i))
    by_cases hn1 : n = 1
    · have hgi1 : g i = 1 := orderOf_eq_one_iff.mp hn1
      rw [hgi1, Pi.mulSingle_one]
      exact Subgroup.one_mem _
    · have hn_gt1 : 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt (orderOf_pos (g i))) (Ne.symm hn1)
      have : NeZero n := ⟨by omega⟩
      have hu : IsUnit (M : ZMod n) := (ZMod.isUnit_iff_coprime M n).mpr hcop_M
      let a : ℕ := ((M : ZMod n)⁻¹).val
      set k := M * a
      have hk_mod : k % n = 1 := by
        have h1 : ((k : ℕ) : ZMod n) = (1 : ZMod n) := by
          push_cast [k]
          rw [ZMod.natCast_val, ZMod.cast_id']
          exact ZMod.mul_inv_of_unit (M : ZMod n) hu
        have h2 : (k : ZMod n) = ((1 : ℕ) : ZMod n) := by simpa using h1
        rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq] at h2
        simpa [Nat.mod_eq_of_lt hn_gt1] using h2
      have hgk : g ^ k = Pi.mulSingle i (g i) := by
        ext j
        by_cases hij : j = i
        · subst hij
          simp only [Pi.pow_apply, Pi.mulSingle_eq_same]
          rw [← pow_mod_orderOf, show k % orderOf (g j) = 1 from hk_mod, pow_one]
        · simp only [Pi.pow_apply, Pi.mulSingle_eq_of_ne hij]
          have hdvd : orderOf (g j) ∣ k := by
            refine dvd_trans ?_ (dvd_mul_right M a)
            exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
          exact orderOf_dvd_iff_pow_eq_one.mp hdvd
      rw [← hgk]
      exact Subgroup.npow_mem_zpowers g k

lemma card_pi_subgroup {ι : Type} [Fintype ι]
    {P : ι → Type} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (H : ∀ i, Subgroup (P i)) :
    Nat.card (Subgroup.pi Set.univ H) = ∏ i : ι, Nat.card (H i) := by
  let e : Subgroup.pi Set.univ H ≃* ∀ i : ι, H i :=
    { toFun := fun x i => ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
      invFun := fun x => ⟨fun i => (x i).1, fun i _ => (x i).2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl
      map_mul' := fun x y => by ext; rfl }
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]

lemma card_piFinset_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι]
    {α : ι → Type} (t : ∀ i, Finset (α i)) :
    (Fintype.piFinset t).card = ∏ i : ι, (t i).card := by
  classical
  let e : Fintype.piFinset t ≃ ∀ i : ι, t i :=
    { toFun := fun f i => ⟨f.1 i, (Fintype.mem_piFinset.mp f.2) i⟩
      invFun := fun f => ⟨fun i => (f i).1, Fintype.mem_piFinset.mpr fun i => (f i).2⟩
      left_inv := fun f => by ext; rfl
      right_inv := fun f => by ext; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp only [Fintype.card_coe]

lemma edgeCount_pi_of_primePowers {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : ι → ℕ} (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    {P : ι → Type} [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (hP : ∀ i, IsPGroup (p i) (P i)) :
    edgeCount (∀ i, P i) =
      ∑ i : ι, ((cyclicFinset (P i)).card - 1) * ∏ j ∈ Finset.univ.erase i, (cyclicFinset (P j)).card := by
  classical
  have hcop : Pairwise fun i j => (Nat.card (P i)).Coprime (Nat.card (P j)) := by
    intro i j hij
    have : Fact (p i).Prime := ⟨hp i⟩
    have : Fact (p j).Prime := ⟨hp j⟩
    obtain ⟨ai, hai⟩ := (IsPGroup.iff_card).mp (hP i)
    obtain ⟨aj, haj⟩ := (IsPGroup.iff_card).mp (hP j)
    rw [hai, haj]
    have hpne : p i ≠ p j := fun h => hij (hp_inj h)
    exact ((hp i).coprime_iff_not_dvd.mpr fun hd =>
      hpne ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd)).pow ai aj
  rw [edgeCount_eq_sum_primeFactors]
  have : ∀ i, Finite (Subgroup (P i)) := fun i =>
    Finite.of_injective (fun K : Subgroup (P i) => (K : Set (P i))) SetLike.coe_injective
  letI : ∀ i, Fintype (Subgroup (P i)) := fun i => Fintype.ofFinite (Subgroup (P i))
  let piFin : Finset (∀ i, Subgroup (P i)) := Fintype.piFinset (fun i => cyclicFinset (P i))
  have hbij : ∑ C ∈ cyclicFinset (∀ i, P i), (Nat.card C).primeFactors.card =
      ∑ H ∈ piFin, (Nat.card (Subgroup.pi Set.univ H)).primeFactors.card := by
    refine (Finset.sum_bij (fun H _ => Subgroup.pi Set.univ H) ?_ ?_ ?_ ?_).symm
    · intro H hH
      rw [Fintype.mem_piFinset] at hH
      rw [mem_cyclicFinset]
      have hg : ∀ i, ∃ g : P i, Subgroup.zpowers g = H i :=
        fun i => (Subgroup.isCyclic_iff_exists_zpowers_eq_top (H i)).mp (mem_cyclicFinset.mp (hH i))
      choose g hg using hg
      have hzp : Subgroup.pi Set.univ H = Subgroup.zpowers g := by
        rw [zpowers_eq_pi_zpowers hcop g]
        congr 1; funext i; exact (hg i).symm
      rw [hzp]
      exact Subgroup.isCyclic_zpowers g
    · intro H₁ _ H₂ _ heq
      funext i
      ext x
      have hx1 : x ∈ H₁ i ↔ Pi.mulSingle i x ∈ Subgroup.pi Set.univ H₁ := by
        simp only [Subgroup.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hx j
          by_cases hji : j = i
          · subst hji; simpa using hx
          · simp [Pi.mulSingle_eq_of_ne hji, (H₁ j).one_mem]
        · intro hx; simpa using hx i
      have hx2 : x ∈ H₂ i ↔ Pi.mulSingle i x ∈ Subgroup.pi Set.univ H₂ := by
        simp only [Subgroup.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · intro hx j
          by_cases hji : j = i
          · subst hji; simpa using hx
          · simp [Pi.mulSingle_eq_of_ne hji, (H₂ j).one_mem]
        · intro hx; simpa using hx i
      rw [hx1, heq, ← hx2]
    · intro C hC
      rw [mem_cyclicFinset] at hC
      obtain ⟨g, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top C).mp hC
      refine ⟨fun i => Subgroup.zpowers (g i), ?_, (zpowers_eq_pi_zpowers hcop g).symm⟩
      rw [Fintype.mem_piFinset]
      intro i
      exact mem_cyclicFinset.mpr (Subgroup.isCyclic_zpowers (g i))
    · intro _ _; rfl
  rw [hbij]
  have hprime_card : ∀ H ∈ piFin, (Nat.card (Subgroup.pi Set.univ H)).primeFactors.card =
      ∑ i : ι, if H i = ⊥ then 0 else 1 := by
    intro H _
    rw [card_pi_subgroup]
    have hprod_ne : (∏ i : ι, Nat.card (H i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.card_pos.ne'
    have hpf_eq : (∏ i : ι, Nat.card (H i)).primeFactors =
        (Finset.univ.filter (fun i : ι => H i ≠ ⊥)).image p := by
      ext q
      simp only [Nat.mem_primeFactors, hprod_ne, ne_eq, not_false_eq_true, and_true,
        Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hq_prime, hq_dvd⟩
        rw [Prime.dvd_finsetProd_iff hq_prime.prime] at hq_dvd
        obtain ⟨i, _, hqi⟩ := hq_dvd
        have : Fact (p i).Prime := ⟨hp i⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp ((hP i).to_subgroup (H i))
        rw [hk] at hqi
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hqi
          exact hq_prime.not_dvd_one hqi
        have hq_eq : q = p i := (Nat.prime_dvd_prime_iff_eq hq_prime (hp i)).mp (hq_prime.dvd_of_dvd_pow hqi)
        refine ⟨i, fun hbot => ?_, hq_eq.symm⟩
        rw [hbot, Subgroup.card_bot] at hk
        have h1lt : 1 < p i ^ k := one_lt_pow₀ (hp i).one_lt hk0
        omega
      · rintro ⟨i, hne, rfl⟩
        refine ⟨hp i, dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))⟩
        have : Fact (p i).Prime := ⟨hp i⟩
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp ((hP i).to_subgroup (H i))
        have hk0 : k ≠ 0 := by
          intro h0
          rw [h0, pow_zero] at hk
          exact hne (Subgroup.card_eq_one.mp hk)
        rw [hk]
        exact dvd_pow_self (p i) hk0
    rw [hpf_eq, Finset.card_image_of_injective _ hp_inj]
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hbot : H i = ⊥ <;> simp [hbot]
  calc ∑ H ∈ piFin, (Nat.card (Subgroup.pi Set.univ H)).primeFactors.card
      = ∑ H ∈ piFin, ∑ i : ι, (if H i = ⊥ then 0 else 1) := Finset.sum_congr rfl hprime_card
    _ = ∑ i : ι, ∑ H ∈ piFin, (if H i = ⊥ then 0 else 1) := Finset.sum_comm
    _ = ∑ i : ι, ((cyclicFinset (P i)).card - 1) * ∏ j ∈ Finset.univ.erase i, (cyclicFinset (P j)).card := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsum : (∑ H ∈ piFin, (if H i = ⊥ then 0 else 1)) =
          (piFin.filter (fun H => H i ≠ ⊥)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun H _ => ?_
        by_cases hbot : H i = ⊥ <;> simp [hbot]
      rw [hsum]
      let t : ∀ j : ι, Finset (Subgroup (P j)) :=
        fun j => if j = i then (cyclicFinset (P j)).erase ⊥ else cyclicFinset (P j)
      have hflt : piFin.filter (fun H => H i ≠ ⊥) = Fintype.piFinset t := by
        ext H
        simp only [Finset.mem_filter, piFin, Fintype.mem_piFinset, t]
        constructor
        · rintro ⟨hH, hne⟩ j
          split_ifs with hji
          · subst hji; exact Finset.mem_erase.mpr ⟨hne, hH j⟩
          · exact hH j
        · intro hH
          refine ⟨fun j => ?_, ?_⟩
          · have hj := hH j
            split_ifs at hj
            · exact (Finset.mem_erase.mp hj).2
            · exact hj
          · have hi := hH i
            simp only [↓reduceIte] at hi
            exact (Finset.mem_erase.mp hi).1
      rw [hflt, card_piFinset_eq_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => (t j).card) (Finset.mem_univ i)]
      congr 1
      · simp only [t, ↓reduceIte, Finset.card_erase_of_mem bot_mem_cyclicFinset]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [t, hne, ↓reduceIte]

noncomputable def sylowMulEquiv (H : Type) [Group H] [Finite H] [Group.IsNilpotent H] :
    (∀ p : (Nat.card H).primeFactors, (default : Sylow p.1 H)) ≃* H := by
  let e1 : (∀ p : (Nat.card H).primeFactors, ∀ P : Sylow p.1 H, P) ≃* H :=
    Sylow.directProductOfNormal (G := H) fun {p _ P} => inferInstance
  let e2 : (∀ p : (Nat.card H).primeFactors, ∀ P : Sylow p.1 H, P) ≃*
      (∀ p : (Nat.card H).primeFactors, (default : Sylow p.1 H)) := by
    refine @MulEquiv.piCongrRight (Nat.card H).primeFactors
      (fun p => ∀ P : Sylow p.1 H, P) (fun p => (default : Sylow p.1 H)) _ _ fun p => ?_
    haveI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    letI := Sylow.unique_of_normal (default : Sylow p.1 H) inferInstance
    exact MulEquiv.piUnique _
  exact e2.symm.trans e1

noncomputable def sylowBound (m : ℕ) : ℕ :=
  ∑ i : m.primeFactors, (m.factorization i.1) * ∏ j ∈ Finset.univ.erase i, (m.factorization j.1 + 1)

end ProductDecomposition

end Arxiv230205784H1

theorem OMA.solution : OMA.R_arxiv_2302_05784_R1.H1 := by
  intro G _ _ hn _heven
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have : NeZero (Nat.card G) := ⟨hn_pos.ne'⟩
  let Z := Multiplicative (ZMod (Nat.card G))
  have : Finite Z := inferInstance
  have hZ_card : Nat.card Z = Nat.card G := by
    simp [Z, Nat.card_eq_fintype_card, ZMod.card]
  have hZ_edge : Arxiv230205784H1.sylowBound (Nat.card Z) ≥ OMA.S_arxiv_2302_05784.edgeCount Z := by
    have heZ := Arxiv230205784H1.edgeCount_congr (Arxiv230205784H1.sylowMulEquiv Z).symm
    rw [heZ]
    have hpiZ := Arxiv230205784H1.edgeCount_pi_of_primePowers
      (ι := (Nat.card Z).primeFactors) (p := Subtype.val) Subtype.coe_injective
      (fun i => Nat.prime_of_mem_primeFactors i.2)
      (P := fun i => ↥(default : Sylow i.1 Z))
      (fun i => (default : Sylow i.1 Z).isPGroup')
    rw [hpiZ]
    unfold Arxiv230205784H1.sylowBound
    refine Finset.sum_le_sum fun i _ => ?_
    have hc_le : ∀ q : (Nat.card Z).primeFactors,
        (Arxiv230205784H1.cyclicFinset ↥(default : Sylow q.1 Z)).card ≤ (Nat.card Z).factorization q.1 + 1 := by
      intro q
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      have : IsCyclic ↥(default : Sylow q.1 Z) :=
        Subgroup.isCyclic ((default : Sylow q.1 Z) : Subgroup Z)
      exact Arxiv230205784H1.card_cyclicFinset_le_of_isCyclic_of_isPGroup
        (Nat.prime_of_mem_primeFactors q.2) ↥(default : Sylow q.1 Z)
        (Sylow.card_eq_multiplicity (default : Sylow q.1 Z))
    refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun j _ => hc_le j)
    exact Nat.sub_le_iff_le_add.mpr (hc_le i)
  have hG_edge : Arxiv230205784H1.sylowBound (Nat.card G) ≤ OMA.S_arxiv_2302_05784.edgeCount G := by
    have heG := Arxiv230205784H1.edgeCount_congr (Arxiv230205784H1.sylowMulEquiv G).symm
    rw [heG]
    have hpiG := Arxiv230205784H1.edgeCount_pi_of_primePowers
      (ι := (Nat.card G).primeFactors) (p := Subtype.val) Subtype.coe_injective
      (fun i => Nat.prime_of_mem_primeFactors i.2)
      (P := fun i => ↥(default : Sylow i.1 G))
      (fun i => (default : Sylow i.1 G).isPGroup')
    rw [hpiG]
    unfold Arxiv230205784H1.sylowBound
    refine Finset.sum_le_sum fun i _ => ?_
    have hc_ge : ∀ q : (Nat.card G).primeFactors,
        (Nat.card G).factorization q.1 + 1 ≤ (Arxiv230205784H1.cyclicFinset ↥(default : Sylow q.1 G)).card := by
      intro q
      have : Fact q.1.Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
      exact Arxiv230205784H1.card_cyclicFinset_ge_of_isPGroup
        (Nat.prime_of_mem_primeFactors q.2) ((Nat.card G).factorization q.1)
        ↥(default : Sylow q.1 G) (default : Sylow q.1 G).isPGroup'
        (Sylow.card_eq_multiplicity (default : Sylow q.1 G))
    refine Nat.mul_le_mul ?_ (Finset.prod_le_prod' fun j _ => hc_ge j)
    have hci := hc_ge i
    exact Nat.le_sub_one_of_lt hci
  rw [hZ_card] at hZ_edge
  exact hZ_edge.trans hG_edge
