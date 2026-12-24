import OMAReductions.R_mo_46444_R2
import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient

namespace OMA.P_mo_46444_R2_H2

open Subgroup OMA.S_mo_46444 OMA.R_mo_46444_R2
open scoped Pointwise

/-! ### 1. Finite abelian groups of squarefree order are cyclic -/

private lemma isCyclic_of_comm_squarefree {G : Type*} [CommGroup G] [Finite G]
    (hsf : Squarefree (Nat.card G)) : IsCyclic G := by
  have : Fintype G := Fintype.ofFinite G
  have hex : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ∣ Nat.card G) →
      ∃ g : G, orderOf g = ∏ p ∈ S, p := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨1, by simp⟩
    | @insert p s hp ih =>
      intro hS
      have hp_pr : p.Prime := (hS p (Finset.mem_insert_self p s)).1
      have hp_dvd : p ∣ Nat.card G := (hS p (Finset.mem_insert_self p s)).2
      obtain ⟨g, hg⟩ := ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))
      have : Fact p.Prime := ⟨hp_pr⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := G) p (by rwa [← Nat.card_eq_fintype_card])
      have hcop : Nat.Coprime (orderOf x) (orderOf g) := by
        rw [hx, hg]
        refine Nat.Coprime.prod_right fun q hq => ?_
        have hq_pr : q.Prime := (hS q (Finset.mem_insert_of_mem hq)).1
        exact (Nat.coprime_primes hp_pr hq_pr).mpr (fun h => hp (h ▸ hq))
      refine ⟨x * g, ?_⟩
      rw [Commute.orderOf_mul_eq_mul_orderOf_of_coprime (Commute.all x g) hcop, hx, hg,
        Finset.prod_insert hp]
  obtain ⟨g, hg⟩ := hex (Nat.card G).primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩)
  rw [Nat.prod_primeFactors_of_squarefree hsf] at hg
  exact isCyclic_of_orderOf_eq_card g hg

/-! ### 2. `Z ≤ center H` with `H ⧸ Z` cyclic implies `H` is abelian -/

private lemma comm_of_quotient_central_cyclic {H : Type*} [Group H]
    (Z : Subgroup H) [Z.Normal] (hZ : Z ≤ Subgroup.center H) (hcyc : IsCyclic (H ⧸ Z)) :
    ∀ x y : H, x * y = y * x := by
  obtain ⟨q, hq⟩ := hcyc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hrep : ∀ x : H, ∃ (k : ℤ) (z : H), z ∈ Z ∧ x = g ^ k * z := by
    intro x
    obtain ⟨k, hk⟩ := hq (QuotientGroup.mk x)
    have hmk : (QuotientGroup.mk (g ^ k) : H ⧸ Z) = QuotientGroup.mk x := by
      simpa [QuotientGroup.mk_zpow] using hk
    have hmem : (g ^ k)⁻¹ * x ∈ Z := (QuotientGroup.eq).mp hmk
    exact ⟨k, (g ^ k)⁻¹ * x, hmem, by group⟩
  intro x y
  obtain ⟨k₁, z₁, hz₁, rfl⟩ := hrep x
  obtain ⟨k₂, z₂, hz₂, rfl⟩ := hrep y
  have c1 : Commute z₁ (g ^ k₂) := (Subgroup.mem_center_iff.mp (hZ hz₁) (g ^ k₂)).symm
  have c2 : Commute z₁ z₂ := (Subgroup.mem_center_iff.mp (hZ hz₁) z₂).symm
  have c3 : Commute z₂ (g ^ k₁) := (Subgroup.mem_center_iff.mp (hZ hz₂) (g ^ k₁)).symm
  have cg : Commute (g ^ k₁) (g ^ k₂) := Commute.zpow_zpow_self g k₁ k₂
  calc (g ^ k₁ * z₁) * (g ^ k₂ * z₂)
      = g ^ k₁ * (z₁ * g ^ k₂) * z₂ := by group
    _ = g ^ k₁ * (g ^ k₂ * z₁) * z₂ := by rw [c1.eq]
    _ = (g ^ k₁ * g ^ k₂) * (z₁ * z₂) := by group
    _ = (g ^ k₂ * g ^ k₁) * (z₂ * z₁) := by rw [cg.eq, c2.eq]
    _ = g ^ k₂ * (g ^ k₁ * z₂) * z₁ := by group
    _ = g ^ k₂ * (z₂ * g ^ k₁) * z₁ := by rw [c3.eq]
    _ = (g ^ k₂ * z₂) * (g ^ k₁ * z₁) := by group

/-! ### 3. Automorphism group of a cyclic group is abelian, and `|Aut(C_p)| ∣ p - 1` -/

private lemma mulAut_cyclic_comm {A : Type*} [Group A] [IsCyclic A] (φ ψ : MulAut A) :
    φ * ψ = ψ * φ := by
  obtain ⟨g, hg⟩ := ‹IsCyclic A›
  ext x
  obtain ⟨k, rfl⟩ := hg x
  obtain ⟨a, ha⟩ := hg (φ g)
  obtain ⟨b, hb⟩ := hg (ψ g)
  simp only [MulAut.mul_apply, map_zpow, ← ha, ← hb]
  rw [← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul]
  congr 1
  ring

private lemma card_mulAut_prime_order {P : Type*} [Group P] [Finite P]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card P = p) :
    Nat.card (MulAut P) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic P := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := hcyc
  have hord : orderOf g = p := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hval : ∀ φ : MulAut P, ∃! k : ZMod p, φ g = g ^ k.val := by
    intro φ
    obtain ⟨m, hm⟩ := hg (φ g)
    dsimp only at hm
    have hnn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (by exact_mod_cast hp.ne_zero)
    have hpow : g ^ m = g ^ (m % (p : ℤ)).toNat := by
      have h1 : g ^ m = g ^ (m % (p : ℤ)) := by
        rw [← hord, zpow_mod_orderOf]
      rw [h1, ← zpow_natCast, Int.toNat_of_nonneg hnn]
    let k : ZMod p := ((m % (p : ℤ)).toNat : ZMod p)
    have hk_val : k.val = (m % (p : ℤ)).toNat := by
      dsimp only [k]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have hlt : m % (p : ℤ) < p := Int.emod_lt_of_pos m (by exact_mod_cast hp.pos)
      omega
    refine ⟨k, by dsimp only; rw [← hm, hpow, hk_val], fun k' hk' => ?_⟩
    dsimp only at hk'
    have hpow_eq : g ^ k'.val = g ^ k.val := by rw [← hk', ← hm, hpow, hk_val]
    have hmod : k'.val ≡ k.val [MOD p] := by
      have := (pow_eq_pow_iff_modEq).mp hpow_eq
      rwa [hord] at this
    have hlt1 : k'.val < p := ZMod.val_lt k'
    have hlt2 : k.val < p := ZMod.val_lt k
    have heq : k'.val = k.val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod
      exact hmod
    exact ZMod.val_injective p heq
  let f : MulAut P → ZMod p := fun φ => (hval φ).choose
  have hf_spec : ∀ φ : MulAut P, φ g = g ^ (f φ).val := fun φ => (hval φ).choose_spec.1
  have hf_mul : ∀ φ ψ : MulAut P, f (φ * ψ) = f φ * f ψ := by
    intro φ ψ
    symm
    apply (hval (φ * ψ)).choose_spec.2
    rw [MulAut.mul_apply, hf_spec ψ, map_pow, hf_spec φ, ← pow_mul]
    have hmod : (f φ).val * (f ψ).val ≡ (f φ * f ψ).val [MOD p] := by
      rw [ZMod.val_mul]
      exact (Nat.mod_modEq _ _).symm
    exact (pow_eq_pow_iff_modEq).mpr (by rw [hord]; exact hmod)
  have hf_one : f 1 = 1 := by
    symm
    apply (hval 1).choose_spec.2
    have hp1 : (1 : ZMod p).val = 1 := ZMod.val_one p
    simp [hp1]
  have hf_inj : Function.Injective f := by
    intro φ ψ h
    ext x
    obtain ⟨m, rfl⟩ := hg x
    rw [map_zpow, map_zpow, hf_spec φ, hf_spec ψ, h]
  let F : MulAut P →* (ZMod p)ˣ :=
    { toFun := fun φ =>
        { val := f φ
          inv := f φ⁻¹
          val_inv := by rw [← hf_mul, mul_inv_cancel, hf_one]
          inv_val := by rw [← hf_mul, inv_mul_cancel, hf_one] }
      map_one' := Units.ext hf_one
      map_mul' := fun φ ψ => Units.ext (hf_mul φ ψ) }
  have hF_inj : Function.Injective F := fun φ ψ h => hf_inj (congrArg Units.val h)
  have hdvd : Nat.card (MulAut P) ∣ Nat.card (ZMod p)ˣ := by
    have h1 := Subgroup.card_subgroup_dvd_card F.range
    have h2 : Nat.card (MulAut P) = Nat.card F.range :=
      Nat.card_congr (Equiv.ofBijective (fun x => (⟨F x, x, rfl⟩ : F.range))
        ⟨fun a b h => hF_inj (Subtype.ext_iff.mp h),
          fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩)
    rwa [h2]
  have hcard_u : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  rwa [hcard_u] at hdvd

/-! ### 4. Burnside's normal `p`-complement for `p = n.minFac` on squarefree order `n` -/

private lemma exists_normal_minFac_complement {G : Type*} [Group G] [Finite G]
    (h1 : 1 < Nat.card G) (hsf : Squarefree (Nat.card G)) :
    ∃ K : Subgroup G, K.Normal ∧ Nat.card K = Nat.card G / (Nat.card G).minFac := by
  let n := Nat.card G
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  have hP_card : Nat.card P = p := by
    rw [P.card_eq_multiplicity]
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hndvd : ¬ p ^ 2 ∣ n := by
      intro h2
      have hunit : IsUnit p := hsf p (by simpa [sq] using h2)
      exact hp.not_isUnit hunit
    have hfac : n.factorization p = 1 := by
      have hge : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization (by omega)).mp hdvd
      have hlt : n.factorization p < 2 := by
        by_contra h
        push Not at h
        exact hndvd (Nat.pow_dvd_of_le_of_pow_dvd h (Nat.ordProj_dvd n p))
      omega
    change p ^ n.factorization p = p
    rw [hfac, pow_one]
  -- Show `P.toSubgroup.focalSubgroup = ⊥`
  have hfocal : P.toSubgroup.focalSubgroup = ⊥ := by
    rw [Subgroup.focalSubgroup, Subgroup.closure_eq_bot_iff]
    rintro g ⟨hgP, x, hxP, u, rfl⟩
    rw [Set.mem_singleton_iff]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · have hgen : ∀ y : P, y ∈ Subgroup.zpowers (⟨x, hxP⟩ : P) := by
        have hsub : Subgroup.zpowers (⟨x, hxP⟩ : P) = ⊤ := by
          have hdvd : Nat.card (Subgroup.zpowers (⟨x, hxP⟩ : P)) ∣ p :=
            (Subgroup.card_subgroup_dvd_card (Subgroup.zpowers (⟨x, hxP⟩ : P))).trans (dvd_of_eq hP_card)
          rcases hp.eq_one_or_self_of_dvd _ hdvd with h1' | hp'
          · exfalso
            rw [Nat.card_zpowers, orderOf_eq_one_iff] at h1'
            exact hx1 (congrArg Subtype.val h1')
          · exact Subgroup.eq_top_of_card_eq _ (by rw [hp']; exact hP_card.symm)
        intro y; rw [hsub]; trivial
      have hux_mem : u * x * u⁻¹ ∈ P.toSubgroup := by
        have hinv : u * x⁻¹ * u⁻¹ ∈ P.toSubgroup := by
          have : u * x⁻¹ * u⁻¹ = x⁻¹ * (x * u * x⁻¹ * u⁻¹) := by group
          rw [this]
          exact P.toSubgroup.mul_mem (P.toSubgroup.inv_mem hxP) hgP
        have : u * x * u⁻¹ = (u * x⁻¹ * u⁻¹)⁻¹ := by group
        rw [this]
        exact P.toSubgroup.inv_mem hinv
      have hnorm : ∀ y ∈ P.toSubgroup, u * y * u⁻¹ ∈ P.toSubgroup := by
        intro y hy
        obtain ⟨k, hk⟩ := hgen ⟨y, hy⟩
        have hy_eq : y = x ^ k := by
          have := congrArg Subtype.val hk
          simpa using this.symm
        rw [hy_eq]
        have : u * x ^ k * u⁻¹ = (u * x * u⁻¹) ^ k := conj_zpow.symm
        rw [this]
        exact P.toSubgroup.zpow_mem hux_mem k
      let φ : MulAut P :=
        { toFun := fun y => ⟨u * y.1 * u⁻¹, hnorm y.1 y.2⟩
          invFun := fun y =>
            ⟨u⁻¹ * y.1 * u, by
              have hm : 0 < orderOf u := orderOf_pos u
              have hu_pow : ∀ k : ℕ, ∀ z ∈ P.toSubgroup, u ^ k * z * (u ^ k)⁻¹ ∈ P.toSubgroup := by
                intro k
                induction k with
                | zero => intro z hz; simpa using hz
                | succ k ih =>
                  intro z hz
                  have : u ^ (k + 1) * z * (u ^ (k + 1))⁻¹ = u * (u ^ k * z * (u ^ k)⁻¹) * u⁻¹ := by
                    rw [pow_succ', mul_inv_rev]; group
                  rw [this]
                  exact hnorm _ (ih z hz)
              have hu_inv : u⁻¹ = u ^ (orderOf u - 1) := by
                have h1' : u ^ orderOf u = 1 := pow_orderOf_eq_one u
                have h2' : u * u ^ (orderOf u - 1) = 1 := by
                  rw [← pow_succ', Nat.sub_add_cancel hm, h1']
                exact inv_eq_of_mul_eq_one_right h2'
              have : u⁻¹ * y.1 * u = u ^ (orderOf u - 1) * y.1 * (u ^ (orderOf u - 1))⁻¹ := by
                rw [← hu_inv, inv_inv]
              rw [this]
              exact hu_pow (orderOf u - 1) y.1 y.2⟩
          left_inv := fun y => Subtype.ext (by group)
          right_inv := fun y => Subtype.ext (by group)
          map_mul' := fun y₁ y₂ => Subtype.ext (by simp [mul_assoc]) }
      have hφ_pow : ∀ k : ℕ, ∀ y : P, ((φ ^ k) y).1 = u ^ k * y.1 * (u ^ k)⁻¹ := by
        intro k
        induction k with
        | zero => intro y; simp
        | succ k ih =>
          intro y
          rw [pow_succ', MulAut.mul_apply]
          change u * ((φ ^ k) y).1 * u⁻¹ = _
          rw [ih y, pow_succ', mul_inv_rev]; group
      have hφ_ord_dvd_u : orderOf φ ∣ orderOf u := by
        rw [orderOf_dvd_iff_pow_eq_one]
        ext y
        simpa [pow_orderOf_eq_one] using hφ_pow (orderOf u) y
      have hφ_ord_dvd_n : orderOf φ ∣ n := dvd_trans hφ_ord_dvd_u (orderOf_dvd_natCard u)
      have hφ_ord_dvd_pm1 : orderOf φ ∣ p - 1 :=
        dvd_trans (orderOf_dvd_natCard φ) (card_mulAut_prime_order hp hP_card)
      have hcop : Nat.Coprime n (p - 1) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let q := (Nat.gcd n (p - 1)).minFac
        have hq_pr : q.Prime := Nat.minFac_prime hne
        have hq_dvd_n : q ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hq_dvd_pm1
        have hp_le : p ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd_n
        have hp_ge : 2 ≤ p := hp.two_le
        omega
      have hφ_one : φ = 1 := by
        have h1' : orderOf φ ∣ Nat.gcd n (p - 1) := Nat.dvd_gcd hφ_ord_dvd_n hφ_ord_dvd_pm1
        rw [hcop.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h1'
        exact h1'
      have hux : u * x * u⁻¹ = x := by
        have := congrArg (fun f : MulAut P => (f ⟨x, hxP⟩).1) hφ_one
        simpa [φ] using this
      simp only [commutatorElement_def]
      calc x * u * x⁻¹ * u⁻¹ = x * (u * x * u⁻¹)⁻¹ := by group
        _ = x * x⁻¹ := by rw [hux]
        _ = 1 := mul_inv_cancel x
  let K := P.toSubgroup.transferFocal.ker
  have hK_norm : K.Normal := inferInstance
  have hsurj := Subgroup.transferFocal_surjective P
  have hcard_quot : Nat.card (G ⧸ K) = p := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [heq]
    have hbot : P.toSubgroup.focalSubgroupOf = ⊥ := by
      ext ⟨x, hx⟩
      simp [Subgroup.focalSubgroupOf, hfocal]
    rw [hbot]
    exact (Nat.card_congr QuotientGroup.quotientBot.toEquiv).trans hP_card
  have hK_card : Nat.card K = n / p := by
    have hlag := Subgroup.card_mul_index K
    have hidx : K.index = p := by
      rw [Subgroup.index_eq_card, hcard_quot]
    rw [hidx] at hlag
    exact Nat.eq_div_of_mul_eq_left hp.ne_zero hlag
  exact ⟨K, hK_norm, hK_card⟩

/-! ### 5. Derived subgroup `G'` is cyclic for every group `G` of squarefree order -/

private lemma commutator_isCyclic_of_squarefree {G : Type*} [Group G] [Finite G]
    (hsf : Squarefree (Nat.card G)) : IsCyclic (commutator G) := by
  induction hn : Nat.card G using Nat.strongRecOn generalizing G with
  | ind n ih =>
    have hn_pos : 0 < n := hn ▸ Nat.card_pos
    by_cases h1 : n ≤ 1
    · have hcard : Nat.card (commutator G) = 1 := by
        have hdvd : Nat.card (commutator G) ∣ n := hn ▸ Subgroup.card_subgroup_dvd_card _
        have hpos : 0 < Nat.card (commutator G) := Nat.card_pos
        have hle : Nat.card (commutator G) ≤ n := Nat.le_of_dvd hn_pos hdvd
        omega
      have : Subsingleton (commutator G) := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact isCyclic_of_subsingleton
    · obtain ⟨K, hK_norm, hK_card⟩ := exists_normal_minFac_complement (G := G) (by omega) hsf
      have : K.Normal := hK_norm
      have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hK_lt : Nat.card K < n := by
        rw [hK_card, hn]
        exact Nat.div_lt_self hn_pos hp.one_lt
      have hK_dvd : Nat.card K ∣ n := by
        rw [hK_card, hn]
        exact Nat.div_dvd_of_dvd (Nat.minFac_dvd n)
      have hK_sf : Squarefree (Nat.card K) := hsf.squarefree_of_dvd (hn ▸ hK_dvd)
      have hK'_cyc : IsCyclic (commutator K) := ih (Nat.card K) hK_lt hK_sf rfl
      let M : Subgroup G := (commutator K).map K.subtype
      have hM_cyc : IsCyclic M := by
        have e : commutator K ≃* M := Subgroup.equivMapOfInjective (commutator K) K.subtype Subtype.val_injective
        exact isCyclic_of_surjective e e.surjective
      have hM_norm : M.Normal := by
        constructor
        rintro x ⟨y, hy, rfl⟩ g
        let c : MulAut K :=
          { toFun := fun z => ⟨g * z.1 * g⁻¹, hK_norm.conj_mem z.1 z.2 g⟩
            invFun := fun z => ⟨g⁻¹ * z.1 * g, by simpa using hK_norm.conj_mem z.1 z.2 g⁻¹⟩
            left_inv := fun z => Subtype.ext (by group)
            right_inv := fun z => Subtype.ext (by group)
            map_mul' := fun z₁ z₂ => Subtype.ext (by simp [mul_assoc]) }
        have hchar : (commutator K).Characteristic := inferInstance
        have hmem : c y ∈ commutator K := by
          have hcomap : Subgroup.comap c.symm.toMonoidHom (commutator K) = commutator K :=
            hchar.fixed c.symm
          have : c y ∈ Subgroup.comap c.symm.toMonoidHom (commutator K) := by
            change c.symm (c y) ∈ commutator K
            simpa using hy
          rwa [hcomap] at this
        exact ⟨c y, hmem, rfl⟩
      have hG'_le_K : commutator G ≤ K := by
        have hQ_card : Nat.card (G ⧸ K) = n.minFac := by
          have hlag := Subgroup.card_mul_index K
          rw [hK_card, hn, Subgroup.index_eq_card] at hlag
          have h1' : (n / n.minFac) * n.minFac = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
          have hpos : 0 < n / n.minFac := Nat.div_pos (Nat.minFac_le hn_pos) hp.pos
          exact Nat.eq_of_mul_eq_mul_left hpos (hlag.trans h1'.symm)
        have : Fact n.minFac.Prime := ⟨hp⟩
        have hQ_cyc : IsCyclic (G ⧸ K) := isCyclic_of_prime_card hQ_card
        let : CommGroup (G ⧸ K) := IsCyclic.commGroup
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        show a * b * a⁻¹ * b⁻¹ ∈ K
        rw [← QuotientGroup.eq_one_iff]
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [mul_comm (QuotientGroup.mk a) (QuotientGroup.mk b)]
        group
      let act : G →* MulAut M :=
        { toFun := fun g =>
            { toFun := fun z => ⟨g * z.1 * g⁻¹, hM_norm.conj_mem z.1 z.2 g⟩
              invFun := fun z => ⟨g⁻¹ * z.1 * g, by simpa using hM_norm.conj_mem z.1 z.2 g⁻¹⟩
              left_inv := fun z => Subtype.ext (by group)
              right_inv := fun z => Subtype.ext (by group)
              map_mul' := fun z₁ z₂ => Subtype.ext (by simp [mul_assoc]) }
          map_one' := by ext z; simp
          map_mul' := fun g₁ g₂ => by ext z; simp [mul_assoc] }
      have hG'_ker : commutator G ≤ act.ker := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨a, b, rfl⟩
        show a * b * a⁻¹ * b⁻¹ ∈ act.ker
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
        rw [mulAut_cyclic_comm (act a) (act b)]
        group
      let Z : Subgroup (commutator G) := M.subgroupOf (commutator G)
      have : Z.Normal := Subgroup.normal_subgroupOf
      have hZ_cent : Z ≤ Subgroup.center (commutator G) := by
        intro z hz
        rw [Subgroup.mem_center_iff]
        intro g
        have hker : act g.1 = 1 := hG'_ker g.2
        have hconj : g.1 * z.1 * g.1⁻¹ = z.1 := by
          have := congrArg (fun f : MulAut M => (f ⟨z.1, hz⟩).1) hker
          simpa [act] using this
        apply Subtype.ext
        change g.1 * z.1 = z.1 * g.1
        calc g.1 * z.1 = (g.1 * z.1 * g.1⁻¹) * g.1 := by group
          _ = z.1 * g.1 := by rw [hconj]
      let inc : commutator G →* K ⧸ commutator K :=
        (QuotientGroup.mk' (commutator K)).comp (Subgroup.inclusion hG'_le_K)
      have hinc_ker : inc.ker = Z := by
        ext ⟨g, hg⟩
        simp only [MonoidHom.mem_ker, inc, MonoidHom.comp_apply,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Z, Subgroup.mem_subgroupOf, M]
        constructor
        · intro h; exact ⟨⟨g, hG'_le_K hg⟩, h, rfl⟩
        · rintro ⟨⟨y, hyK⟩, hy, heq⟩
          have : (Subgroup.inclusion hG'_le_K ⟨g, hg⟩) = ⟨y, hyK⟩ := Subtype.ext heq.symm
          rwa [this]
      have hQ_ab : ∀ x y : commutator G ⧸ Z, x * y = y * x := by
        let : CommGroup (K ⧸ commutator K) := @Abelianization.commGroup K _
        let emb : commutator G ⧸ Z →* K ⧸ commutator K :=
          QuotientGroup.lift Z inc (fun x hx => by rw [← hinc_ker] at hx; exact hx)
        have hemb_inj : Function.Injective emb := by
          rw [← MonoidHom.ker_eq_bot_iff]
          ext q
          obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
          simp only [MonoidHom.mem_ker, emb, QuotientGroup.lift_mk, Subgroup.mem_bot,
            QuotientGroup.eq_one_iff, ← hinc_ker, MonoidHom.mem_ker]
        intro x y
        apply hemb_inj
        rw [map_mul, map_mul, mul_comm]
      let : CommGroup (commutator G ⧸ Z) := { mul_comm := hQ_ab }
      have hQ_sf : Squarefree (Nat.card (commutator G ⧸ Z)) := by
        have hd1 : Nat.card (commutator G ⧸ Z) ∣ Nat.card (commutator G) := by
          rw [← Subgroup.index_eq_card]
          exact Subgroup.index_dvd_card Z
        have hd2 : Nat.card (commutator G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
        exact hsf.squarefree_of_dvd (dvd_trans hd1 hd2)
      have hQ_cyc : IsCyclic (commutator G ⧸ Z) := isCyclic_of_comm_squarefree hQ_sf
      have hG'_ab : ∀ x y : commutator G, x * y = y * x :=
        comm_of_quotient_central_cyclic Z hZ_cent hQ_cyc
      let : CommGroup (commutator G) := { mul_comm := hG'_ab }
      have hG'_sf : Squarefree (Nat.card (commutator G)) :=
        hsf.squarefree_of_dvd (Subgroup.card_subgroup_dvd_card _)
      exact isCyclic_of_comm_squarefree hG'_sf

/-! ### 6. Metacyclic presentation and isomorphism criterion -/

private lemma conj_pow_iter {G : Type*} [Group G] (a b : G) (r : ℕ) (hrel : b * a * b⁻¹ = a ^ r) :
    ∀ (j i : ℕ), b ^ j * a ^ i = a ^ (i * r ^ j) * b ^ j := by
  intro j
  induction j with
  | zero => intro i; simp
  | succ j ih =>
    intro i
    have hstep : ∀ t : ℕ, b * a ^ t = a ^ (t * r) * b := by
      intro t
      have h1 : b * a ^ t * b⁻¹ = (b * a * b⁻¹) ^ t := conj_pow.symm
      rw [hrel, ← pow_mul, mul_comm r t] at h1
      calc b * a ^ t = (b * a ^ t * b⁻¹) * b := by group
        _ = a ^ (t * r) * b := by rw [h1]
    calc b ^ (j + 1) * a ^ i = b * (b ^ j * a ^ i) := by rw [pow_succ', mul_assoc]
      _ = b * (a ^ (i * r ^ j) * b ^ j) := by rw [ih i]
      _ = (b * a ^ (i * r ^ j)) * b ^ j := by group
      _ = (a ^ (i * r ^ j * r) * b) * b ^ j := by rw [hstep]
      _ = a ^ (i * r ^ (j + 1)) * b ^ (j + 1) := by
        rw [mul_assoc, ← pow_succ', mul_assoc, ← pow_succ]

private lemma semidirect_bijective {G : Type*} [Group G] [Finite G]
    {m d : ℕ} (a b : G) (ha : orderOf a = m) (hb : orderOf b = d)
    (hcard : Nat.card G = m * d)
    (hdisj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥) :
    Function.Bijective (fun p : Fin m × Fin d => a ^ p.1.1 * b ^ p.2.1) := by
  have : Fintype G := Fintype.ofFinite G
  have hinj : Function.Injective (fun p : Fin m × Fin d => a ^ p.1.1 * b ^ p.2.1) := by
    rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ heq
    dsimp only at heq
    have hmem : (a ^ (i₂ : ℤ))⁻¹ * a ^ (i₁ : ℤ) ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers b := by
      constructor
      · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨i₂, rfl⟩))
          (Subgroup.mem_zpowers_iff.mpr ⟨i₁, rfl⟩)
      · have : (a ^ (i₂ : ℤ))⁻¹ * a ^ (i₁ : ℤ) = b ^ (j₂ : ℤ) * (b ^ (j₁ : ℤ))⁻¹ := by
          simp only [zpow_natCast]
          calc (a ^ i₂)⁻¹ * a ^ i₁ = (a ^ i₂)⁻¹ * (a ^ i₁ * b ^ j₁) * (b ^ j₁)⁻¹ := by group
            _ = (a ^ i₂)⁻¹ * (a ^ i₂ * b ^ j₂) * (b ^ j₁)⁻¹ := by rw [heq]
            _ = b ^ j₂ * (b ^ j₁)⁻¹ := by group
        rw [this]
        exact Subgroup.mul_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨j₂, rfl⟩)
          (Subgroup.inv_mem _ (Subgroup.mem_zpowers_iff.mpr ⟨j₁, rfl⟩))
    rw [hdisj, Subgroup.mem_bot] at hmem
    have ha_eq : a ^ i₁ = a ^ i₂ := by
      have : (a ^ i₂)⁻¹ * a ^ i₁ = 1 := by simpa [zpow_natCast] using hmem
      calc a ^ i₁ = a ^ i₂ * ((a ^ i₂)⁻¹ * a ^ i₁) := by group
        _ = a ^ i₂ := by rw [this, mul_one]
    have hb_eq : b ^ j₁ = b ^ j₂ := by
      rw [ha_eq] at heq
      exact mul_left_cancel heq
    have hi_eq : i₁ = i₂ := by
      have hmod := (pow_eq_pow_iff_modEq).mp ha_eq
      rw [ha, Nat.ModEq, Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hmod
      exact hmod
    have hj_eq : j₁ = j₂ := by
      have hmod := (pow_eq_pow_iff_modEq).mp hb_eq
      rw [hb, Nat.ModEq, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
      exact hmod
    exact Prod.ext (Fin.ext hi_eq) (Fin.ext hj_eq)
  have hcard_eq : Fintype.card (Fin m × Fin d) = Fintype.card G := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard_eq⟩

private lemma semidirect_iso_of_same_param
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (hcard1 : Nat.card G₁ = m * d) (hcard2 : Nat.card G₂ = m * d)
    (a₁ b₁ : G₁) (ha₁ : orderOf a₁ = m) (hb₁ : orderOf b₁ = d)
    (a₂ b₂ : G₂) (ha₂ : orderOf a₂ = m) (hb₂ : orderOf b₂ = d)
    (r : ℕ) (hrel₁ : b₁ * a₁ * b₁⁻¹ = a₁ ^ r) (hrel₂ : b₂ * a₂ * b₂⁻¹ = a₂ ^ r)
    (hdisj₁ : Subgroup.zpowers a₁ ⊓ Subgroup.zpowers b₁ = ⊥)
    (hdisj₂ : Subgroup.zpowers a₂ ⊓ Subgroup.zpowers b₂ = ⊥) :
    Nonempty (G₁ ≃* G₂) := by
  let e₁ : Fin m × Fin d ≃ G₁ := Equiv.ofBijective _ (semidirect_bijective a₁ b₁ ha₁ hb₁ hcard1 hdisj₁)
  let e₂ : Fin m × Fin d ≃ G₂ := Equiv.ofBijective _ (semidirect_bijective a₂ b₂ ha₂ hb₂ hcard2 hdisj₂)
  refine ⟨{
    toEquiv := e₁.symm.trans e₂
    map_mul' := fun x y => by
      rcases h₁ : e₁.symm x with ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩
      rcases h₂ : e₁.symm y with ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩
      have hx : x = a₁ ^ i₁ * b₁ ^ j₁ := by
        simpa [e₁, h₁] using (e₁.apply_symm_apply x).symm
      have hy : y = a₁ ^ i₂ * b₁ ^ j₂ := by
        simpa [e₁, h₂] using (e₁.apply_symm_apply y).symm
      have hxy1 : x * y = a₁ ^ ((i₁ + i₂ * r ^ j₁) % m) * b₁ ^ ((j₁ + j₂) % d) := by
        rw [hx, hy]
        calc (a₁ ^ i₁ * b₁ ^ j₁) * (a₁ ^ i₂ * b₁ ^ j₂)
            = a₁ ^ i₁ * (b₁ ^ j₁ * a₁ ^ i₂) * b₁ ^ j₂ := by group
          _ = a₁ ^ i₁ * (a₁ ^ (i₂ * r ^ j₁) * b₁ ^ j₁) * b₁ ^ j₂ := by rw [conj_pow_iter a₁ b₁ r hrel₁]
          _ = a₁ ^ (i₁ + i₂ * r ^ j₁) * b₁ ^ (j₁ + j₂) := by rw [pow_add, pow_add]; group
          _ = a₁ ^ ((i₁ + i₂ * r ^ j₁) % m) * b₁ ^ ((j₁ + j₂) % d) := by
              rw [← ha₁, pow_mod_orderOf, ← hb₁, pow_mod_orderOf]
      have hxy_symm : e₁.symm (x * y) =
          (⟨(i₁ + i₂ * r ^ j₁) % m, Nat.mod_lt _ hm⟩, ⟨(j₁ + j₂) % d, Nat.mod_lt _ hd⟩) := by
        apply e₁.injective
        rw [e₁.apply_symm_apply]
        exact hxy1
      have hmul2 : a₂ ^ ((i₁ + i₂ * r ^ j₁) % m) * b₂ ^ ((j₁ + j₂) % d) =
          (a₂ ^ i₁ * b₂ ^ j₁) * (a₂ ^ i₂ * b₂ ^ j₂) := by
        calc a₂ ^ ((i₁ + i₂ * r ^ j₁) % m) * b₂ ^ ((j₁ + j₂) % d)
            = a₂ ^ (i₁ + i₂ * r ^ j₁) * b₂ ^ (j₁ + j₂) := by
              rw [← ha₂, pow_mod_orderOf, ← hb₂, pow_mod_orderOf]
          _ = a₂ ^ i₁ * (a₂ ^ (i₂ * r ^ j₁) * b₂ ^ j₁) * b₂ ^ j₂ := by rw [pow_add, pow_add]; group
          _ = a₂ ^ i₁ * (b₂ ^ j₁ * a₂ ^ i₂) * b₂ ^ j₂ := by rw [conj_pow_iter a₂ b₂ r hrel₂]
          _ = (a₂ ^ i₁ * b₂ ^ j₁) * (a₂ ^ i₂ * b₂ ^ j₂) := by group
      change e₂ (e₁.symm (x * y)) = e₂ (e₁.symm x) * e₂ (e₁.symm y)
      rw [hxy_symm, h₁, h₂]
      exact hmul2
  }⟩

/-! ### 7. Extracting the squarefree invariant `(m, r)` with `r mod p ≠ 1` for all `p ∣ m` -/

private lemma exists_metacyclic_param {G : Type*} [Group G] [Finite G]
    (n : ℕ) (_hn : 0 < n) (hsf : Squarefree n) (hcard : Nat.card G = n) :
    ∃ (m : ℕ) (_ : m ∣ n) (r : (ZMod m)ˣ),
      (∀ p (hp : p ∈ m.primeFactors),
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1) ∧
      ∃ (a b : G),
        orderOf a = m ∧ orderOf b = n / m ∧
        b * a * b⁻¹ = a ^ r.val.val ∧
        Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  let M := commutator G
  let m := Nat.card M
  have hm_dvd : m ∣ n := hcard ▸ Subgroup.card_subgroup_dvd_card M
  have hm_pos : 0 < m := Nat.card_pos
  have hd_eq : M.index = n / m := by
    have hlag := Subgroup.card_mul_index M
    rw [hcard] at hlag
    exact Nat.eq_div_of_mul_eq_right hm_pos.ne' hlag
  have hcop : Nat.Coprime m M.index := by
    rw [hd_eq]
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
    rw [← hmul] at hsf
    exact (Nat.squarefree_mul_iff.mp hsf).1
  obtain ⟨D, hD⟩ := Subgroup.exists_right_complement'_of_coprime (N := M) hcop
  have hM_cyc : IsCyclic M := commutator_isCyclic_of_squarefree (hcard.symm ▸ hsf)
  -- Direct isomorphism `D ≃* G ⧸ M` from `hD : IsComplement' M D`
  let φD : D →* G ⧸ M := (QuotientGroup.mk' M).comp D.subtype
  have hφD_inj : Function.Injective φD := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext ⟨x, hxD⟩
    simp only [MonoidHom.mem_ker, φD, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_bot]
    constructor
    · intro hxM
      have : x ∈ M ⊓ D := ⟨hxM, hxD⟩
      rw [hD.disjoint.eq_bot, Subgroup.mem_bot] at this
      exact Subtype.ext this
    · intro hx1
      have hx1' : x = 1 := congrArg Subtype.val hx1
      rw [hx1']; exact M.one_mem
  have hφD_surj : Function.Surjective φD := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg : g ∈ (M : Set G) * (D : Set G) := by rw [hD.mul_eq]; trivial
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_mul.mp hg
    refine ⟨⟨x₂, hx₂⟩, ?_⟩
    simp only [φD, MonoidHom.comp_apply, Subgroup.coe_subtype, QuotientGroup.mk'_apply]
    symm
    rw [QuotientGroup.eq]
    have : (x₁ * x₂)⁻¹ * x₂ = x₂⁻¹ * x₁⁻¹ * x₂ := by group
    rw [this]
    simpa using (inferInstance : M.Normal).conj_mem x₁⁻¹ (M.inv_mem hx₁) x₂⁻¹
  let eD : D ≃* G ⧸ M := MulEquiv.ofBijective φD ⟨hφD_inj, hφD_surj⟩
  have hD_card : Nat.card D = n / m := by
    have he := Nat.card_congr eD.toEquiv
    rw [← Subgroup.index_eq_card, hd_eq] at he
    exact he
  have hD_ab : ∀ x y : D, x * y = y * x := by
    let : CommGroup (G ⧸ M) := @Abelianization.commGroup G _
    intro x y
    apply eD.injective
    rw [map_mul, map_mul, mul_comm]
  let : CommGroup D := { mul_comm := hD_ab }
  have hD_sf : Squarefree (Nat.card D) := hsf.squarefree_of_dvd (hD_card ▸ Nat.div_dvd_of_dvd hm_dvd)
  have hD_cyc : IsCyclic D := isCyclic_of_comm_squarefree hD_sf
  obtain ⟨⟨a, haM⟩, ha_gen⟩ := hM_cyc
  obtain ⟨⟨b, hbD⟩, hb_gen⟩ := hD_cyc
  have ha_ord : orderOf a = m := by
    have h1 : orderOf (⟨a, haM⟩ : M) = m :=
      orderOf_eq_card_of_forall_mem_zpowers ha_gen
    simpa [Subgroup.orderOf_coe] using h1
  have hb_ord : orderOf b = n / m := by
    have h1 : orderOf (⟨b, hbD⟩ : D) = n / m := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hb_gen, hD_card]
    simpa [Subgroup.orderOf_coe] using h1
  have hzM : Subgroup.zpowers a = M := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact M.zpow_mem haM k
    · intro hx
      obtain ⟨k, hk⟩ := ha_gen ⟨x, hx⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hzD : Subgroup.zpowers b = D := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact D.zpow_mem hbD k
    · intro hx
      obtain ⟨k, hk⟩ := hb_gen ⟨x, hx⟩
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩
  have hdisj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
    rw [hzM, hzD]
    exact hD.disjoint.eq_bot
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hconj_mem : b * a * b⁻¹ ∈ M := (inferInstance : M.Normal).conj_mem a haM b
  obtain ⟨k, hk⟩ := ha_gen ⟨b * a * b⁻¹, hconj_mem⟩
  have hconj_inv_mem : b⁻¹ * a * b ∈ M := by
    simpa using (inferInstance : M.Normal).conj_mem a haM b⁻¹
  obtain ⟨k', hk'⟩ := ha_gen ⟨b⁻¹ * a * b, hconj_inv_mem⟩
  have hrel_int : b * a * b⁻¹ = a ^ k := (congrArg Subtype.val hk).symm
  have hrel_inv : b⁻¹ * a * b = a ^ k' := (congrArg Subtype.val hk').symm
  let r_val : ZMod m := (k : ZMod m)
  let r_inv : ZMod m := (k' : ZMod m)
  have hr_mul : r_val * r_inv = 1 := by
    have hpow : a ^ (k * k') = a ^ (1 : ℤ) := by
      rw [zpow_one, zpow_mul, ← hrel_int, conj_zpow, ← hrel_inv]
      group
    have hmod : (k * k') ≡ 1 [ZMOD (m : ℤ)] := by
      rw [← ha_ord]
      exact (zpow_eq_zpow_iff_modEq).mp hpow
    dsimp only [r_val, r_inv]
    rw [← Int.cast_mul, ← Int.cast_one]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  let r : (ZMod m)ˣ :=
    { val := r_val
      inv := r_inv
      val_inv := hr_mul
      inv_val := by rw [mul_comm]; exact hr_mul }
  have hrel : b * a * b⁻¹ = a ^ r.val.val := by
    rw [hrel_int]
    have hmod : k ≡ (r.val.val : ℤ) [ZMOD (m : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [r, r_val]
    rw [← zpow_natCast]
    exact (zpow_eq_zpow_iff_modEq).mpr (by rw [ha_ord]; exact hmod)
  have hne1 : ∀ p (hp : p ∈ m.primeFactors),
      ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 := by
    intro p hp hcast
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_pr⟩
    have hr_cast_p : (r.val.val : ZMod p) = 1 := by
      simpa [ZMod.castHom_apply] using hcast
    have hr_pos : 1 ≤ r.val.val := by
      by_contra h0
      have h0' : r.val.val = 0 := by omega
      have h01 : (0 : ZMod p) = 1 := by
        rw [h0', Nat.cast_zero] at hr_cast_p
        exact hr_cast_p
      exact zero_ne_one h01
    have hr_dvd : p ∣ r.val.val - 1 := by
      have h2 : (r.val.val : ℤ) ≡ 1 [ZMOD (p : ℤ)] :=
        (ZMod.intCast_eq_intCast_iff _ _ _).mp (by rw [Int.cast_natCast, Int.cast_one]; exact hr_cast_p)
      have h3 : (p : ℤ) ∣ (r.val.val : ℤ) - 1 := Int.modEq_iff_dvd.mp h2.symm
      exact Int.natCast_dvd_natCast.mp (by rw [Int.natCast_sub hr_pos]; exact h3)
    let H : Subgroup G := Subgroup.zpowers (a ^ p)
    have hH_norm : H.Normal := by
      constructor
      rintro x ⟨t, rfl⟩ g
      obtain ⟨s, hs⟩ := ha_gen ⟨g * a * g⁻¹, (inferInstance : M.Normal).conj_mem a haM g⟩
      have hga : g * a * g⁻¹ = a ^ s := (congrArg Subtype.val hs).symm
      refine ⟨s * t, ?_⟩
      dsimp only
      calc (a ^ p) ^ (s * t) = (a ^ s) ^ ((p : ℤ) * t) := by
            rw [← zpow_natCast, ← zpow_mul, ← zpow_mul]; congr 1; ring
        _ = (g * a * g⁻¹) ^ ((p : ℤ) * t) := by rw [hga]
        _ = g * a ^ ((p : ℤ) * t) * g⁻¹ := conj_zpow
        _ = g * (a ^ p) ^ t * g⁻¹ := by rw [← zpow_natCast, ← zpow_mul]
    have hcomm_ab : (QuotientGroup.mk b : G ⧸ H) * QuotientGroup.mk a =
        QuotientGroup.mk a * QuotientGroup.mk b := by
      have hmem : a⁻¹ * (b * a * b⁻¹) ∈ H := by
        rw [hrel]
        obtain ⟨c, hc⟩ := hr_dvd
        have hsub : a⁻¹ * a ^ r.val.val = a ^ (r.val.val - 1) := by
          conv_lhs => rw [show r.val.val = (r.val.val - 1) + 1 by omega, pow_succ']
          group
        rw [hsub, hc, pow_mul]
        exact ⟨c, by simp [zpow_natCast]⟩
      have hq : (QuotientGroup.mk (b * a * b⁻¹) : G ⧸ H) = QuotientGroup.mk a :=
        ((QuotientGroup.eq).mpr hmem).symm
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hq
      calc QuotientGroup.mk b * QuotientGroup.mk a
          = (QuotientGroup.mk b * QuotientGroup.mk a * (QuotientGroup.mk b)⁻¹) * QuotientGroup.mk b := by group
        _ = QuotientGroup.mk a * QuotientGroup.mk b := by rw [hq]
    have hQ_ab : ∀ x y : G ⧸ H, x * y = y * x := by
      have hgen_Q : ∀ x : G ⧸ H, ∃ i j : ℤ, x = (QuotientGroup.mk a) ^ i * (QuotientGroup.mk b) ^ j := by
        intro x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        have hmul : g ∈ (M : Set G) * (D : Set G) := by
          rw [hD.mul_eq]; trivial
        obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_mul.mp hmul
        obtain ⟨i, hi⟩ := ha_gen ⟨x₁, hx₁⟩
        obtain ⟨j, hj⟩ := hb_gen ⟨x₂, hx₂⟩
        have hx₁_eq : x₁ = a ^ i := (congrArg Subtype.val hi).symm
        have hx₂_eq : x₂ = b ^ j := (congrArg Subtype.val hj).symm
        exact ⟨i, j, by rw [hx₁_eq, hx₂_eq, QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow]⟩
      intro x y
      obtain ⟨i₁, j₁, rfl⟩ := hgen_Q x
      obtain ⟨i₂, j₂, rfl⟩ := hgen_Q y
      have c : Commute (QuotientGroup.mk b : G ⧸ H) (QuotientGroup.mk a) := hcomm_ab
      have c1 : Commute ((QuotientGroup.mk b : G ⧸ H) ^ j₁) ((QuotientGroup.mk a : G ⧸ H) ^ i₂) :=
        c.zpow_zpow j₁ i₂
      have ca : Commute ((QuotientGroup.mk a : G ⧸ H) ^ i₁) ((QuotientGroup.mk a : G ⧸ H) ^ i₂) :=
        Commute.zpow_zpow_self _ _ _
      have cb : Commute ((QuotientGroup.mk b : G ⧸ H) ^ j₁) ((QuotientGroup.mk b : G ⧸ H) ^ j₂) :=
        Commute.zpow_zpow_self _ _ _
      have c2 : Commute ((QuotientGroup.mk a : G ⧸ H) ^ i₁) ((QuotientGroup.mk b : G ⧸ H) ^ j₂) :=
        c.symm.zpow_zpow i₁ j₂
      calc (QuotientGroup.mk a ^ i₁ * QuotientGroup.mk b ^ j₁) *
            (QuotientGroup.mk a ^ i₂ * QuotientGroup.mk b ^ j₂)
          = QuotientGroup.mk a ^ i₁ * (QuotientGroup.mk b ^ j₁ * QuotientGroup.mk a ^ i₂) *
            QuotientGroup.mk b ^ j₂ := by group
        _ = QuotientGroup.mk a ^ i₁ * (QuotientGroup.mk a ^ i₂ * QuotientGroup.mk b ^ j₁) *
            QuotientGroup.mk b ^ j₂ := by rw [c1.eq]
        _ = (QuotientGroup.mk a ^ i₁ * QuotientGroup.mk a ^ i₂) *
            (QuotientGroup.mk b ^ j₁ * QuotientGroup.mk b ^ j₂) := by group
        _ = (QuotientGroup.mk a ^ i₂ * QuotientGroup.mk a ^ i₁) *
            (QuotientGroup.mk b ^ j₂ * QuotientGroup.mk b ^ j₁) := by rw [ca.eq, cb.eq]
        _ = QuotientGroup.mk a ^ i₂ * (QuotientGroup.mk a ^ i₁ * QuotientGroup.mk b ^ j₂) *
            QuotientGroup.mk b ^ j₁ := by group
        _ = QuotientGroup.mk a ^ i₂ * (QuotientGroup.mk b ^ j₂ * QuotientGroup.mk a ^ i₁) *
            QuotientGroup.mk b ^ j₁ := by rw [c2.eq]
        _ = (QuotientGroup.mk a ^ i₂ * QuotientGroup.mk b ^ j₂) *
            (QuotientGroup.mk a ^ i₁ * QuotientGroup.mk b ^ j₁) := by group
    have hM_le_H : M ≤ H := by
      show commutator G ≤ H
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨x, y, rfl⟩
      show x * y * x⁻¹ * y⁻¹ ∈ H
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hQ_ab (QuotientGroup.mk x) (QuotientGroup.mk y)]
      group
    have hH_card : Nat.card H = m / p := by
      rw [Nat.card_zpowers, orderOf_pow (n := p), ha_ord, Nat.gcd_eq_right hp_dvd]
    have hle : m ≤ m / p := by
      have := Subgroup.card_le_of_le hM_le_H
      rwa [hH_card] at this
    have hlt : m / p < m := Nat.div_lt_self hm_pos hp_pr.one_lt
    omega
  exact ⟨m, hm_dvd, r, hne1, a, b, ha_ord, hb_ord, hrel, hdisj⟩

/-! ### 8. Cardinality of the parameter space is `≤ φ(n) < n` -/

private lemma card_valid_units_le (m : ℕ) (hm : 0 < m) (hsf : Squarefree m) :
    Nat.card { r : (ZMod m)ˣ //
      ∀ p (hp : p ∈ m.primeFactors),
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 } ≤
      ∏ p ∈ m.primeFactors, (p - 2) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hfin_pi : ∀ p : m.primeFactors, Fintype { u : (ZMod p.1)ˣ // u ≠ 1 } := by
    intro p
    have : NeZero p.1 := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
    infer_instance
  let toPi :
      { r : (ZMod m)ˣ //
        ∀ p (hp : p ∈ m.primeFactors),
          ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 } →
      (p : m.primeFactors) → { u : (ZMod p.1)ˣ // u ≠ 1 } :=
    fun ⟨r, hr⟩ p =>
      ⟨Units.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)).toMonoidHom r,
        fun h => hr p.1 p.2 (by simpa [Units.ext_iff] using h)⟩
  have hinj : Function.Injective toPi := by
    rintro ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩ heq
    apply Subtype.ext
    apply Units.ext
    have hmod_all : ∀ p ∈ m.primeFactors, (r₁.val.val : ℤ) ≡ (r₂.val.val : ℤ) [ZMOD (p : ℤ)] := by
      intro p hp
      have h1 := congrFun heq ⟨p, hp⟩
      have h2 : ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r₁.val =
          ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r₂.val :=
        congrArg (fun x => x.1.val) h1
      rw [← ZMod.intCast_eq_intCast_iff]
      simpa [ZMod.castHom_apply] using h2
    have hdvd_all : ∀ p ∈ m.primeFactors, (p : ℤ) ∣ (r₁.val.val : ℤ) - (r₂.val.val : ℤ) :=
      fun p hp => Int.modEq_iff_dvd.mp (hmod_all p hp).symm
    have hdvd_prod : (∏ p ∈ m.primeFactors, (p : ℤ)) ∣ (r₁.val.val : ℤ) - (r₂.val.val : ℤ) := by
      refine Finset.prod_dvd_of_coprime ?_ hdvd_all
      intro p hp q hq hne
      exact Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hne)
    have hprod_m : (∏ p ∈ m.primeFactors, (p : ℤ)) = (m : ℤ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
    rw [hprod_m] at hdvd_prod
    have hmod_m : (r₁.val.val : ℤ) ≡ (r₂.val.val : ℤ) [ZMOD (m : ℤ)] :=
      (Int.modEq_iff_dvd.mpr hdvd_prod).symm
    have hcast : ((r₁.val.val : ℤ) : ZMod m) = ((r₂.val.val : ℤ) : ZMod m) :=
      (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod_m
    simpa using hcast
  calc Nat.card { r : (ZMod m)ˣ //
          ∀ p (hp : p ∈ m.primeFactors),
            ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 }
      ≤ Nat.card ((p : m.primeFactors) → { u : (ZMod p.1)ˣ // u ≠ 1 }) :=
        Nat.card_le_card_of_injective toPi hinj
    _ = ∏ p : m.primeFactors, Fintype.card { u : (ZMod p.1)ˣ // u ≠ 1 } := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
    _ = ∏ p ∈ m.primeFactors, (p - 2) := by
        have hcard_each : ∀ p : m.primeFactors,
            Fintype.card { u : (ZMod p.1)ˣ // u ≠ 1 } = p.1 - 2 := by
          intro p
          have hp_pr : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
          have : Fact p.1.Prime := ⟨hp_pr⟩
          rw [Fintype.card_subtype_compl, ZMod.card_units_eq_totient, Nat.totient_prime hp_pr,
            Fintype.card_unique]
          omega
        simp_rw [hcard_each]
        exact Finset.prod_coe_sort m.primeFactors (fun p => p - 2)

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_pr (hS q (Finset.mem_insert_of_mem hq))).mpr
        (fun h => hp (h ▸ hq))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_pr, ih (fun q hq => hS q (Finset.mem_insert_of_mem hq))]

private lemma sum_divisors_prod_sub_two (n : ℕ) (hn : 0 < n) (hsf : Squarefree n) :
    ∑ m ∈ n.divisors, ∏ p ∈ m.primeFactors, (p - 2) = n.totient := by
  have hbij : ∑ m ∈ n.divisors, ∏ p ∈ m.primeFactors, (p - 2) =
      ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (p - 2) := by
    symm
    refine Finset.sum_bij (fun S _ => ∏ p ∈ S, p) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Nat.mem_divisors]
      refine ⟨?_, hn.ne'⟩
      calc ∏ p ∈ S, p ∣ ∏ p ∈ n.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hS
        _ = n := Nat.prod_primeFactors_of_squarefree hsf
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_powerset] at hS₁ hS₂
      have hp₁ := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS₁ hp))
      have hp₂ := Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS₂ hp))
      rw [← hp₁, ← hp₂, heq]
    · intro m hm
      rw [Nat.mem_divisors] at hm
      have hmsf : Squarefree m := hsf.squarefree_of_dvd hm.1
      refine ⟨m.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hm.1 hn.ne'), ?_⟩
      exact Nat.prod_primeFactors_of_squarefree hmsf
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))]
  rw [hbij]
  have hexpand : ∑ S ∈ n.primeFactors.powerset, ∏ p ∈ S, (p - 2) =
      ∏ p ∈ n.primeFactors, ((p - 2) + 1) := by
    rw [Finset.prod_add]
    simp
  rw [hexpand]
  have h1 : ∏ p ∈ n.primeFactors, ((p - 2) + 1) = ∏ p ∈ n.primeFactors, (p - 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  rw [h1, ← totient_prod_primes n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp),
    Nat.prod_primeFactors_of_squarefree hsf]

end OMA.P_mo_46444_R2_H2

theorem OMA.solution : OMA.R_mo_46444_R2.H2 := by
  intro n hn hsf _ hgnu
  obtain ⟨G, instG, hcard, hnoniso, _⟩ := hgnu
  have hn_pos : 0 < n := by omega
  let Param := Σ (m : n.divisors),
    { r : (ZMod m.1)ˣ //
      ∀ p (hp : p ∈ m.1.primeFactors),
        ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 }
  have hparam : ∀ i : Fin n,
      ∃ (m : n.divisors)
        (r : { r : (ZMod m.1)ˣ //
          ∀ p (hp : p ∈ m.1.primeFactors),
            ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 })
        (a b : G i),
        let := instG i
        orderOf a = m.1 ∧ orderOf b = n / m.1 ∧
        b * a * b⁻¹ = a ^ r.1.val.val ∧
        Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
    intro i
    let := instG i
    have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hcard i]; omega)
    obtain ⟨m, hm_dvd, r, hr, a, b, ha, hb, hrel, hdisj⟩ :=
      OMA.P_mo_46444_R2_H2.exists_metacyclic_param (G := G i) n hn_pos hsf (hcard i)
    exact ⟨⟨m, Nat.mem_divisors.mpr ⟨hm_dvd, hn_pos.ne'⟩⟩, ⟨r, hr⟩, a, b, ha, hb, hrel, hdisj⟩
  let f : Fin n → Param := fun i => ⟨(hparam i).choose, (hparam i).choose_spec.choose⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply hnoniso i j
    let := instG i
    let := instG j
    have : Finite (G i) := Nat.finite_of_card_ne_zero (by rw [hcard i]; omega)
    have : Finite (G j) := Nat.finite_of_card_ne_zero (by rw [hcard j]; omega)
    have hm_eq : (hparam i).choose = (hparam j).choose := congrArg Sigma.fst hij
    let m := (hparam i).choose.1
    have hm_dvd : m ∣ n := (Nat.mem_divisors.mp (hparam i).choose.2).1
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd hn_pos
    have hd_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn_pos hm_dvd) hm_pos
    have hmul : m * (n / m) = n := Nat.mul_div_cancel' hm_dvd
    obtain ⟨a₁, b₁, ha₁, hb₁, hrel₁, hdisj₁⟩ := (hparam i).choose_spec.choose_spec
    obtain ⟨a₂, b₂, ha₂, hb₂, hrel₂, hdisj₂⟩ := (hparam j).choose_spec.choose_spec
    have hr_val_eq : ((hparam i).choose_spec.choose).1.val.val =
        ((hparam j).choose_spec.choose).1.val.val :=
      congrArg (fun p : Param => p.2.1.val.val) hij
    have hm_val : (hparam j).choose.1 = m := congrArg Subtype.val hm_eq.symm
    rw [hm_val] at ha₂ hb₂
    rw [← hr_val_eq] at hrel₂
    exact OMA.P_mo_46444_R2_H2.semidirect_iso_of_same_param hm_pos hd_pos
      ((hcard i).trans hmul.symm) ((hcard j).trans hmul.symm)
      a₁ b₁ ha₁ hb₁ a₂ b₂ ha₂ hb₂
      ((hparam i).choose_spec.choose).1.val.val hrel₁ hrel₂ hdisj₁ hdisj₂
  have hle_param : n ≤ Nat.card Param := by
    have := Nat.card_le_card_of_injective f hf_inj
    simpa [Nat.card_fin] using this
  have hcard_param : Nat.card Param ≤ n.totient := by
    have : ∀ m : n.divisors, Finite
        { r : (ZMod m.1)ˣ //
          ∀ p (hp : p ∈ m.1.primeFactors),
            ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 } := by
      intro m
      have hm_pos : 0 < m.1 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp m.2).1 hn_pos
      have : NeZero m.1 := ⟨hm_pos.ne'⟩
      infer_instance
    rw [Nat.card_sigma]
    calc ∑ m : n.divisors, Nat.card
            { r : (ZMod m.1)ˣ //
              ∀ p (hp : p ∈ m.1.primeFactors),
                ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p) r.val ≠ 1 }
        ≤ ∑ m : n.divisors, ∏ p ∈ m.1.primeFactors, (p - 2) := by
          apply Finset.sum_le_sum
          intro m _
          have hm_dvd : m.1 ∣ n := (Nat.mem_divisors.mp m.2).1
          exact OMA.P_mo_46444_R2_H2.card_valid_units_le m.1
            (Nat.pos_of_dvd_of_pos hm_dvd hn_pos) (hsf.squarefree_of_dvd hm_dvd)
      _ = ∑ m ∈ n.divisors, ∏ p ∈ m.primeFactors, (p - 2) :=
          Finset.sum_coe_sort n.divisors (fun m => ∏ p ∈ m.primeFactors, (p - 2))
      _ = n.totient := OMA.P_mo_46444_R2_H2.sum_divisors_prod_sub_two n hn_pos hsf
  have hlt : n.totient < n := Nat.totient_lt n hn
  omega
