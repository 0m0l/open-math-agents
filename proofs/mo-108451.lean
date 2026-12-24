import OMAStatements.S_mo_108451

open OMA.S_mo_108451

namespace OMA.P_mo_108451

lemma normalizer_square {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (hc : Nat.card G = 1092) (hH : Nat.card H = 7)
    (x y : G) (hx : orderOf x = 2) (hy : y ^ 3 = 1) (hxy : x * y ∈ H)
    (h : G) (hh : h ∈ Subgroup.normalizer (H : Set G)) : h ^ 2 ∈ H := by
  let N := Subgroup.normalizer (H : Set G)
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hm := Sylow.card_normalizer_modEq_card (n := 1) (H := H) (by simpa using hH)
  have hd := N.card_subgroup_dvd_card
  rw [hc] at hm hd
  have hsize : Nat.card N = 14 ∨ Nat.card N = 1092 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 1092) hd
    have ht : ∀ z : Fin 1093, z.val ∣ 1092 → z.val % 49 = 1092 % 49 →
        z.val = 14 ∨ z.val = 1092 := by decide +kernel
    exact ht ⟨Nat.card N, by omega⟩ hd hm
  rcases hsize with hs | hs
  · have he := Subgroup.subgroupOfEquivOfLe (H := H) (K := N) Subgroup.le_normalizer
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf N)
    rw [Nat.card_congr he.toEquiv, hH, hs] at hcard
    have hq : Nat.card (N ⧸ H.subgroupOf N) = 2 := by omega
    let a : N := ⟨h, hh⟩
    have hp : (a : N ⧸ H.subgroupOf N) ^ 2 = 1 := hq ▸ pow_card_eq_one'
    have ha : a ^ 2 ∈ H.subgroupOf N :=
      (QuotientGroup.eq_one_iff _).mp (by simpa using hp)
    exact ha
  · have hi := N.card_mul_index
    rw [hs, hc] at hi
    letI : H.Normal := Subgroup.normalizer_eq_top_iff.mp
      (Subgroup.index_eq_one.mp (show N.index = 1 by omega))
    let q := QuotientGroup.mk' H
    have hprod : q x * q y = 1 := by
      rw [← map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr hxy
    have hx2 : q x ^ 2 = 1 := by
      rw [← map_pow, ← hx, pow_orderOf_eq_one, map_one]
    have hy3 : q y ^ 3 = 1 := by rw [← map_pow, hy, map_one]
    have he : q y = (q x)⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hx3 : q x ^ 3 = 1 := by
      rw [he, inv_pow, inv_eq_one] at hy3
      exact hy3
    have hqx : q x = 1 := by rw [pow_succ, hx2, one_mul] at hx3; exact hx3
    have hdiv := H.orderOf_dvd_natCard ((QuotientGroup.eq_one_iff x).mp hqx)
    rw [hx, hH] at hdiv
    norm_num at hdiv

lemma eigenvector {G k K : Type} [Group G] [Field k] [Field K] [Algebra k K]
    (ρ : G →* (K ≃ₐ[k] K)) (hi : Function.Injective ρ) {g : G}
    (hg : orderOf g = 7) (r : k) (hr : r ^ 7 = 1) :
    ∃ a : K, a ≠ 0 ∧ ρ g a = algebraMap k K r * a := by
  let R := algebraMap k K r
  let f : Fin 7 → K →* K := fun i => ((ρ (g ^ i.val)).toRingEquiv : K →+* K).toMonoidHom
  have hf : Function.Injective f := by
    intro i j hij
    have hp : g ^ i.val = g ^ j.val := hi (AlgEquiv.ext fun a =>
      congrArg (fun m : K →* K => m a) hij)
    apply Fin.ext
    rw [pow_eq_pow_iff_modEq, hg, Nat.ModEq,
        Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hp
    exact hp
  have hind := (linearIndependent_monoidHom K K).comp f hf
  let a (b : K) := ∑ i : Fin 7, R ^ (6 - i.val) * f i b
  have hn : ∃ b, a b ≠ 0 := by
    by_contra! hz
    have hh : ∑ i : Fin 7, R ^ (6 - i.val) • (f i : K → K) = 0 := by
      funext b
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hz b
    have h := Fintype.linearIndependent_iff.mp hind _ hh (6 : Fin 7)
    simpa using h
  obtain ⟨b, hb⟩ := hn
  have hR : R ^ 7 = 1 := by dsimp [R]; rw [← map_pow, hr, map_one]
  have hstep (i : ℕ) : ρ g (ρ (g ^ i) b) = ρ (g ^ (i + 1)) b := by
    rw [pow_succ', map_mul, AlgEquiv.mul_apply]
  have hg7 : g ^ 7 = 1 := hg ▸ pow_orderOf_eq_one g
  refine ⟨a b, hb, ?_⟩
  have hfapply (i : Fin 7) : f i b = ρ (g ^ i.val) b := rfl
  simp only [a, map_sum, map_mul, map_pow, R, AlgEquiv.commutes]
  simp only [hfapply, hstep]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ]
  have hlast : ρ (g ^ 7) b = b := by rw [hg7, map_one, AlgEquiv.one_apply]
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_zero, pow_one, map_one,
    AlgEquiv.one_apply, one_mul, hlast]
  linear_combination -b * hR

end OMA.P_mo_108451

open OMA.P_mo_108451

theorem OMA.solution : type_of% @OMA.S_mo_108451.main := by
  intro G k K Γ _ _ _ _ _ _ _ _ ρ hi hc x y hx hy hg v hv hH hgH horbit ζ hζ
  let H := stab ρ v
  let A := algebraMap k K
  let r := ζ ^ 13
  have hr : IsPrimitiveRoot r 7 := hζ.pow_of_dvd (by decide) (by decide)
  have hprim := hζ.pow_of_coprime 79 (by decide)
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := 91) (by decide)
  have hconj : IsConjRoot ℚ (ζ ^ 79) ζ := by
    rw [isConjRoot_def, ← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hprim.minpoly_eq_cyclotomic_of_irreducible hirr]
  obtain ⟨τ, hτ⟩ := hconj.exists_algEquiv
  have hp (i j : ℕ) (he : i ≡ j [MOD 91]) : ζ ^ i = ζ ^ j :=
    (hζ.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mpr (hζ.eq_orderOf ▸ he)
  have hτr : τ r = r ^ 2 := by
    dsimp [r]
    rw [map_pow, hτ, ← pow_mul, ← pow_mul]
    exact hp _ _ (by decide)
  refine ⟨τ, ?_, ?_⟩
  · rw [map_pow, hτ, ← pow_mul, ← pow_one (ζ ^ 7), ← pow_mul]
    exact hp _ _ (by decide)
  rintro ⟨σ, hσ, hcomm⟩
  let w := v.comap σ.toRingHom
  have hw : point k w := by
    refine ⟨hv.1.comp σ.surjective, ?_, ?_⟩
    · intro c hc'
      change v (σ (A c)) = 1
      rw [hσ]
      exact hv.2.1 _ (by simpa using hc')
    · intro a ha
      obtain ⟨c, hcr⟩ := hv.2.2 (σ a) ha
      refine ⟨τ.symm c, ?_⟩
      change v (σ (a - A (τ.symm c))) < 1
      rwa [map_sub, hσ, τ.apply_symm_apply]
  have hstab : stab ρ w = H := by
    ext t
    change (∀ a, v (σ (ρ t a)) = v (σ a)) ↔ ∀ a, v (ρ t a) = v a
    simp only [hcomm]
    exact (σ.surjective.forall (p := fun a => v (ρ t a) = v a)).symm
  obtain ⟨h, hh⟩ := horbit w hw (by rwa [hstab])
  change ∀ a, v (σ a) = v (ρ h a) at hh
  have hnorm : h ∈ Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro t
    have ht : h * t * h⁻¹ * h = h * t := by group
    have he (a : K) : v (ρ (h * t * h⁻¹) (ρ h a)) = v (ρ h (ρ t a)) := by
      rw [← AlgEquiv.mul_apply, ← map_mul, ht, map_mul, AlgEquiv.mul_apply]
    change (∀ a, v (ρ t a) = v a) ↔ ∀ a, v (ρ (h * t * h⁻¹) a) = v a
    rw [(ρ h).surjective.forall (p := fun a => v (ρ (h * t * h⁻¹) a) = v a)]
    simp only [he, ← hh, hcomm]
    exact σ.surjective.forall (p := fun a => v (ρ t a) = v a)
  have h2 := normalizer_square H hc hH x y hx hy hgH h hnorm
  have hv2 (a : K) : v (σ (σ a)) = v a := by
    rw [hh, ← hcomm, hh, ← AlgEquiv.mul_apply, ← map_mul, ← pow_two]
    exact h2 a
  obtain ⟨a, ha, hea⟩ := eigenvector ρ hi hg r hr.pow_eq_one
  let b := σ (σ a) / a
  have hb : v b = 1 := by
    dsimp [b]
    rw [v.map_div, hv2, div_self (v.ne_zero_iff.mpr ha)]
  let d := r ^ 4 / r
  have heb : ρ (x * y) b = A d * b := by
    have hττ : τ (τ r) = r ^ 4 := by rw [hτr, map_pow, hτr, ← pow_mul]
    have hs (z : K) (c : k) (e : ρ (x * y) z = A c * z) :
        ρ (x * y) (σ z) = A (τ c) * σ z := by
      rw [← hcomm, e, map_mul, hσ]
    dsimp [b, d]
    rw [map_div₀, hs _ _ (hs a r hea), hττ, hea, map_div₀, mul_div_mul_comm]
  obtain ⟨c, hcr⟩ := hv.2.2 b hb
  have hsmall : v (ρ (x * y) b - b) < 1 := by
    have h := hgH (b - A c)
    rw [map_sub, AlgEquiv.commutes] at h
    have he : ρ (x * y) b - b = (ρ (x * y) b - A c) - (b - A c) := by ring
    rw [he]
    exact v.map_sub_lt (h.trans_lt hcr) hcr
  have hd1 : d = 1 := by
    by_contra hd
    have he : ρ (x * y) b - b = A (d - 1) * b := by
      rw [heb, map_sub, map_one]
      ring
    rw [he, v.map_mul,
      hv.2.1 _ (sub_ne_zero.mpr hd), hb, one_mul] at hsmall
    exact (lt_irrefl _ hsmall)
  have he : r ^ 4 = r ^ 1 := by
    rw [pow_one]
    exact (div_eq_one_iff_eq (hr.ne_zero (by decide))).mp hd1
  have hm := (hr.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mp he
  rw [← hr.eq_orderOf] at hm
  norm_num [Nat.ModEq] at hm
