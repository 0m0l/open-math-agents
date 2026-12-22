import OMAReductions.R_wp_birch_tate_conjecture_R1

namespace OMA.Proof_wp_birch_tate_conjecture_R1_H1

open OMA.S_wp_birch_tate_conjecture
open IsCyclotomicExtension

private lemma aut_sq_one_of_algEquiv {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (e : K ≃ₐ[F] L)
    (h : ∀ σ : K ≃ₐ[F] K, σ ^ 2 = 1) :
    ∀ τ : L ≃ₐ[F] L, τ ^ 2 = 1 := by
  intro τ
  have hσ := h (e.trans (τ.trans e.symm))
  apply AlgEquiv.ext
  intro y
  change τ (τ y) = y
  have hy := DFunLike.congr_fun hσ (e.symm y)
  simp only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply, AlgEquiv.trans_apply,
    AlgEquiv.apply_symm_apply] at hy
  exact e.symm.injective hy

private lemma one_mem_cyclotomicLevels (F : Type*) [Field F] :
    (1 : ℕ+) ∈ cyclotomicLevels F := by
  intro σ
  haveI : NeZero ((1 : ℕ) : F) := ⟨by simp⟩
  have htop : (⊥ : Subalgebra F (CyclotomicField 1 F)) = ⊤ :=
    IsCyclotomicExtension.singleton_one F (CyclotomicField 1 F)
  have hsurj : Function.Surjective (algebraMap F (CyclotomicField 1 F)) :=
    Algebra.surjective_algebraMap_iff.mpr htop.symm
  have hσ : σ = 1 := by
    apply AlgEquiv.ext
    intro x
    obtain ⟨r, rfl⟩ := hsurj x
    exact σ.commutes r
  rw [hσ, pow_two]
  rfl

private lemma levels_of_dvd {F : Type*} [Field F] [NumberField F] {m n : ℕ+}
    (hmn : (m : ℕ) ∣ (n : ℕ)) (hn : n ∈ cyclotomicLevels F) :
    m ∈ cyclotomicLevels F := by
  intro τ
  let L := CyclotomicField (n : ℕ) F
  let K := CyclotomicField (m : ℕ) F
  let ζ : L := IsCyclotomicExtension.zeta (n : ℕ) F L
  have hζ : IsPrimitiveRoot ζ (n : ℕ) := IsCyclotomicExtension.zeta_spec (n : ℕ) F L
  let p : ℕ := (n : ℕ) / (m : ℕ)
  have hle : (m : ℕ) ≤ (n : ℕ) := Nat.le_of_dvd n.pos hmn
  have hp_pos : 0 < p := Nat.div_pos hle m.pos
  have hmul : (m : ℕ) * p = (n : ℕ) := Nat.mul_div_cancel' hmn
  have hp_dvd : p ∣ (n : ℕ) := ⟨(m : ℕ), by rw [← hmul, mul_comm]⟩
  have hndiv : (n : ℕ) / p = (m : ℕ) := by
    rw [← hmul]
    exact Nat.mul_div_cancel (m : ℕ) hp_pos
  let η : L := ζ ^ p
  have hη : IsPrimitiveRoot η (m : ℕ) := by
    have h := hζ.pow_of_dvd hp_pos.ne' hp_dvd
    rwa [hndiv] at h
  let E : IntermediateField F L := IntermediateField.adjoin F {η}
  haveI hE : IsCyclotomicExtension {(m : ℕ)} F E := by
    have h := hη.intermediateField_adjoin_isCyclotomicExtension F
    simpa [E] using h
  let e : K ≃ₐ[F] E := IsCyclotomicExtension.algEquiv {(m : ℕ)} F K E
  let τE : E ≃ₐ[F] E := e.symm.trans (τ.trans e)
  have hτE : ∀ w : K, τE (e w) = e (τ w) := by
    intro w
    simp [τE]
  haveI : IsGalois F L := IsCyclotomicExtension.isGalois {(n : ℕ)} F L
  let σ : L ≃ₐ[F] L := τE.liftNormal L
  have hcomm : ∀ z : E, σ (algebraMap E L z) = algebraMap E L (τE z) := by
    intro z
    exact τE.liftNormal_commutes L z
  have hσsq : σ ^ 2 = 1 := hn σ
  apply AlgEquiv.ext
  intro x
  change τ (τ x) = x
  have hx := DFunLike.congr_fun hσsq (algebraMap E L (e x))
  simp only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] at hx
  rw [hcomm, hcomm] at hx
  have hx' : τE (τE (e x)) = e x := (algebraMap E L).injective hx
  rw [hτE, hτE] at hx'
  exact e.injective hx'

private lemma levels_of_lcm {F : Type*} [Field F] [NumberField F] {m n : ℕ+}
    (hm : m ∈ cyclotomicLevels F) (hn : n ∈ cyclotomicLevels F) :
    PNat.lcm m n ∈ cyclotomicLevels F := by
  let l : ℕ := ((PNat.lcm m n : ℕ+) : ℕ)
  let L := CyclotomicField l F
  change ∀ σ : L ≃ₐ[F] L, σ ^ 2 = 1
  intro σ
  have hl_eq : l = Nat.lcm (m : ℕ) (n : ℕ) := rfl
  have hl_ne : l ≠ 0 := by
    rw [hl_eq]
    exact Nat.lcm_ne_zero m.ne_zero n.ne_zero
  have hl_pos : 0 < l := Nat.pos_of_ne_zero hl_ne
  haveI : NeZero l := ⟨hl_ne⟩
  let ζ : L := IsCyclotomicExtension.zeta l F L
  have hζ : IsPrimitiveRoot ζ l :=
    IsCyclotomicExtension.zeta_spec l F L
  have hdivm : (m : ℕ) ∣ l := Nat.dvd_lcm_left (m : ℕ) (n : ℕ)
  have hdivn : (n : ℕ) ∣ l := Nat.dvd_lcm_right (m : ℕ) (n : ℕ)
  let pm : ℕ := l / (m : ℕ)
  let pn : ℕ := l / (n : ℕ)
  have hmum : (m : ℕ) * pm = l := Nat.mul_div_cancel' hdivm
  have hmun : (n : ℕ) * pn = l := Nat.mul_div_cancel' hdivn
  have hpm_pos : 0 < pm := Nat.div_pos (Nat.le_of_dvd hl_pos hdivm) m.pos
  have hpn_pos : 0 < pn := Nat.div_pos (Nat.le_of_dvd hl_pos hdivn) n.pos
  have hpm_dvd : pm ∣ l := ⟨(m : ℕ), by rw [← hmum, mul_comm]⟩
  have hpn_dvd : pn ∣ l := ⟨(n : ℕ), by rw [← hmun, mul_comm]⟩
  have hl_div_pm : l / pm = (m : ℕ) := by
    rw [← hmum]
    exact Nat.mul_div_cancel (m : ℕ) hpm_pos
  have hl_div_pn : l / pn = (n : ℕ) := by
    rw [← hmun]
    exact Nat.mul_div_cancel (n : ℕ) hpn_pos
  let ηm : L := ζ ^ pm
  let ηn : L := ζ ^ pn
  have hηm : IsPrimitiveRoot ηm (m : ℕ) := by
    have h := hζ.pow_of_dvd hpm_pos.ne' hpm_dvd
    rwa [hl_div_pm] at h
  have hηn : IsPrimitiveRoot ηn (n : ℕ) := by
    have h := hζ.pow_of_dvd hpn_pos.ne' hpn_dvd
    rwa [hl_div_pn] at h
  let Em : IntermediateField F L := IntermediateField.adjoin F {ηm}
  let En : IntermediateField F L := IntermediateField.adjoin F {ηn}
  haveI hEmCyc : IsCyclotomicExtension {(m : ℕ)} F Em := by
    have h := hηm.intermediateField_adjoin_isCyclotomicExtension F
    simpa [Em] using h
  haveI hEnCyc : IsCyclotomicExtension {(n : ℕ)} F En := by
    have h := hηn.intermediateField_adjoin_isCyclotomicExtension F
    simpa [En] using h
  let Km := CyclotomicField (m : ℕ) F
  let Kn := CyclotomicField (n : ℕ) F
  let em : Km ≃ₐ[F] Em := IsCyclotomicExtension.algEquiv {(m : ℕ)} F Km Em
  let en : Kn ≃ₐ[F] En := IsCyclotomicExtension.algEquiv {(n : ℕ)} F Kn En
  have hEm : ∀ τ : Em ≃ₐ[F] Em, τ ^ 2 = 1 :=
    aut_sq_one_of_algEquiv em hm
  have hEn : ∀ τ : En ≃ₐ[F] En, τ ^ 2 = 1 :=
    aut_sq_one_of_algEquiv en hn
  haveI hGm : IsGalois F Em := IsCyclotomicExtension.isGalois {(m : ℕ)} F Em
  haveI hGn : IsGalois F En := IsCyclotomicExtension.isGalois {(n : ℕ)} F En
  let σm : Em ≃ₐ[F] Em := σ.restrictNormal Em
  let σn : En ≃ₐ[F] En := σ.restrictNormal En
  have hσmq : σm ^ 2 = 1 := hEm σm
  have hσnq : σn ^ 2 = 1 := hEn σn
  have hcomm_m : ∀ z : Em, σ (algebraMap Em L z) = algebraMap Em L (σm z) := by
    intro z
    exact (AlgEquiv.restrictNormal_commutes (χ := σ) Em z).symm
  have hcomm_n : ∀ z : En, σ (algebraMap En L z) = algebraMap En L (σn z) := by
    intro z
    exact (AlgEquiv.restrictNormal_commutes (χ := σ) En z).symm
  have hmem_m : ηm ∈ Em := IntermediateField.subset_adjoin F {ηm} (Set.mem_singleton ηm)
  have hmem_n : ηn ∈ En := IntermediateField.subset_adjoin F {ηn} (Set.mem_singleton ηn)
  let zm : Em := ⟨ηm, hmem_m⟩
  let zn : En := ⟨ηn, hmem_n⟩
  have hfixm : σ (σ ηm) = ηm := by
    have h1 : σ ηm = algebraMap Em L (σm zm) := by
      simpa [zm] using hcomm_m zm
    calc
      σ (σ ηm) = σ (algebraMap Em L (σm zm)) := by rw [h1]
      _ = algebraMap Em L (σm (σm zm)) := hcomm_m (σm zm)
      _ = algebraMap Em L zm := by
        have hsq := DFunLike.congr_fun hσmq zm
        simp only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] at hsq
        rw [hsq]
      _ = ηm := rfl
  have hfixn : σ (σ ηn) = ηn := by
    have h1 : σ ηn = algebraMap En L (σn zn) := by
      simpa [zn] using hcomm_n zn
    calc
      σ (σ ηn) = σ (algebraMap En L (σn zn)) := by rw [h1]
      _ = algebraMap En L (σn (σn zn)) := hcomm_n (σn zn)
      _ = algebraMap En L zn := by
        have hsq := DFunLike.congr_fun hσnq zn
        simp only [pow_two, AlgEquiv.mul_apply, AlgEquiv.one_apply] at hsq
        rw [hsq]
      _ = ηn := rfl
  have hpair : Algebra.adjoin F ({ηm, ηn} : Set L) = Algebra.adjoin F ({ζ} : Set L) := by
    exact IsPrimitiveRoot.adjoin_pair_eq F hηm hηn m.ne_zero n.ne_zero hζ
  have htop : Algebra.adjoin F ({ηm, ηn} : Set L) = ⊤ := by
    rw [hpair]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  let ρ : L →ₐ[F] L := σ.toAlgHom.comp σ.toAlgHom
  have hρ : ∀ x : L, ρ x = x := by
    intro x
    have hx : x ∈ Algebra.adjoin F ({ηm, ηn} : Set L) := by
      rw [htop]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
        have hy' : y = ηm ∨ y = ηn := by simpa using hy
        rcases hy' with rfl | rfl
        · simpa [ρ] using hfixm
        · simpa [ρ] using hfixn
    | algebraMap r => exact ρ.commutes r
    | add y z hy hz ihy ihz =>
        rw [map_add, ihy, ihz]
    | mul y z hy hz ihy ihz =>
        rw [map_mul, ihy, ihz]
  apply AlgEquiv.ext
  intro x
  simpa [ρ] using hρ x

private lemma two_pow_pred_dvd_of_sq_sub_one {n e : ℕ} (hn : Odd n) (he : 0 < e)
    (h : 2 ^ e ∣ n ^ 2 - 1) :
    2 ^ (e - 1) ∣ n - 1 ∨ 2 ^ (e - 1) ∣ n + 1 := by
  by_cases he1 : e = 1
  · subst e
    left
    simp
  have he2 : 2 ≤ e := by omega
  obtain ⟨m, rfl⟩ := hn
  have hsq : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
  have hfac : (2 * m + 1) ^ 2 - 1 = 4 * (m * (m + 1)) := by
    rw [hsq]
    omega
  rw [hfac] at h
  have hpow : 2 ^ e = 4 * 2 ^ (e - 2) := by
    rw [show e = (e - 2) + 2 by omega, pow_add]
    norm_num
    ring
  rw [hpow] at h
  have h2 : 2 ^ (e - 2) ∣ m * (m + 1) :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 4) h
  have hpow_pred : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
    ring
  by_cases hm2 : 2 ∣ m
  · have hnot : ¬ 2 ∣ m + 1 := by
      intro hm1
      have hsub : 2 ∣ (m + 1) - m := Nat.dvd_sub hm1 hm2
      have hone : (m + 1) - m = 1 := by omega
      rw [hone] at hsub
      norm_num at hsub
    have hcop2 : Nat.Coprime (2 ^ (e - 2)) (m + 1) :=
      Nat.coprime_comm.mpr (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hnot)
    have hdm : 2 ^ (e - 2) ∣ m := (hcop2.dvd_mul_right).mp h2
    left
    have hsub : (2 * m + 1) - 1 = 2 * m := by omega
    rw [hsub, hpow_pred]
    exact mul_dvd_mul_left 2 hdm
  · have hm_odd : Odd m := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    have hcop2 : Nat.Coprime (2 ^ (e - 2)) m :=
      Nat.coprime_comm.mpr (Nat.Prime.coprime_pow_of_not_dvd Nat.prime_two hm2)
    have hdm1 : 2 ^ (e - 2) ∣ m + 1 := (hcop2.dvd_mul_left).mp h2
    right
    have hadd : (2 * m + 1) + 1 = 2 * (m + 1) := by omega
    rw [hadd, hpow_pred]
    exact mul_dvd_mul_left 2 hdm1

private lemma card_sq_eq_one_odd_prime_pow_le_two (p e : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (he : 0 < e) :
    Nat.card {a : (ZMod (p ^ e))ˣ // a ^ 2 = 1} ≤ 2 := by
  classical
  haveI : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  haveI : Fintype (ZMod (p ^ e))ˣ := inferInstance
  haveI : IsCyclic (ZMod (p ^ e))ˣ :=
    ZMod.isCyclic_units_of_prime_pow p hp hp2 e
  have h := IsCyclic.card_pow_eq_one_le (α := (ZMod (p ^ e))ˣ) (n := 2) (by norm_num)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

private lemma two_pow_coprime_one_add (e : ℕ) (he : 2 ≤ e) :
    Nat.Coprime (1 + 2 ^ (e - 1)) (2 ^ e) := by
  have hpow : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    rw [show e - 1 = (e - 2) + 1 by omega, pow_succ]
    ring
  have hodd : Odd (1 + 2 ^ (e - 1)) := by
    refine ⟨2 ^ (e - 2), ?_⟩
    rw [hpow]
    ring
  rw [Nat.coprime_pow_right_iff (by omega : 0 < e)]
  exact Nat.coprime_two_right.mpr hodd

private lemma two_pow_unit_sq_one_eq {e : ℕ} (he : 2 ≤ e) (a : (ZMod (2 ^ e))ˣ)
    (ha : a ^ 2 = 1) :
    a = 1 ∨ a = -1 ∨
      a = ZMod.unitOfCoprime (1 + 2 ^ (e - 1)) (two_pow_coprime_one_add e he) ∨
      a = -ZMod.unitOfCoprime (1 + 2 ^ (e - 1)) (two_pow_coprime_one_add e he) := by
  let c : ℕ := 1 + 2 ^ (e - 1)
  have hcop : Nat.Coprime c (2 ^ e) := two_pow_coprime_one_add e he
  let u : (ZMod (2 ^ e))ˣ := ZMod.unitOfCoprime c hcop
  let n : ℕ := (a : ZMod (2 ^ e)).val
  have hcast_n : (n : ZMod (2 ^ e)) = (a : ZMod (2 ^ e)) :=
    ZMod.natCast_zmod_val (a : ZMod (2 ^ e))
  have ha_val : ((a : ZMod (2 ^ e)) ^ 2) = 1 := by
    have h := congrArg (fun x : (ZMod (2 ^ e))ˣ => (x : ZMod (2 ^ e))) ha
    simpa using h
  have hcast_sq : ((n ^ 2 : ℕ) : ZMod (2 ^ e)) = 1 := by
    rw [Nat.cast_pow, hcast_n]
    exact ha_val
  have hmod : n ^ 2 ≡ 1 [MOD 2 ^ e] := by
    exact (ZMod.natCast_eq_natCast_iff (n ^ 2) 1 (2 ^ e)).mp (by simpa using hcast_sq)
  have hcopa : Nat.Coprime n (2 ^ e) := by
    simpa [n] using ZMod.val_coe_unit_coprime a
  have hodd : Odd n := by
    have h2 : Nat.Coprime n 2 :=
      (Nat.coprime_pow_right_iff (by omega : 0 < e) n 2).mp hcopa
    exact Nat.coprime_two_right.mp h2
  have hn_pos : 0 < n := by
    obtain ⟨r, hr⟩ := hodd
    omega
  have hdvd : 2 ^ e ∣ n ^ 2 - 1 := by
    have hmod' : 1 ≡ n ^ 2 [MOD 2 ^ e] := hmod.symm
    have hn_ge1 : 1 ≤ n := by omega
    have hn2_ge : 1 ≤ n ^ 2 := by
      calc
        1 = 1 ^ 2 := by norm_num
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hn_ge1 2
    exact (Nat.modEq_iff_dvd' hn2_ge).mp hmod'
  have hn_lt : n < 2 ^ e := by
    simpa [n] using (a : ZMod (2 ^ e)).val_lt
  have hqpow : 2 ^ e = 2 ^ (e - 1) * 2 := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [pow_succ]
  have hpowpos : 0 < 2 ^ (e - 1) := pow_pos (by norm_num) _
  have hcases := two_pow_pred_dvd_of_sq_sub_one hodd (by omega : 0 < e) hdvd
  rcases hcases with h1 | h2
  · obtain ⟨k, hk⟩ := h1
    have hn_ge1 : 1 ≤ n := by omega
    have hn_eq : n = 2 ^ (e - 1) * k + 1 := by
      rw [← hk]
      exact (Nat.sub_add_cancel hn_ge1).symm
    have hk_lt : k < 2 := by
      have hineq : 2 ^ (e - 1) * k < 2 ^ (e - 1) * 2 := by
        have htmp : 2 ^ (e - 1) * k + 1 < 2 ^ (e - 1) * 2 := by
          rw [← hn_eq, ← hqpow]
          exact hn_lt
        omega
      have hineq' : k * 2 ^ (e - 1) < 2 * 2 ^ (e - 1) := by
        simpa [mul_comm] using hineq
      exact (mul_lt_mul_iff_left₀ hpowpos).mp hineq' 
    interval_cases k
    · left
      have hn1 : n = 1 := by omega
      apply Units.ext
      change (a : ZMod (2 ^ e)) = 1
      rw [← hcast_n, hn1]
      simp
    · right
      right
      left
      have hnc : n = c := by
        dsimp [c]
        omega
      apply Units.ext
      change (a : ZMod (2 ^ e)) = (u : ZMod (2 ^ e))
      rw [← hcast_n, hnc]
      simp [u]
  · obtain ⟨k, hk⟩ := h2
    have hk_pos : 0 < k := by
      have hpos : 0 < 2 ^ (e - 1) * k := by
        rw [← hk]
        omega
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz, mul_zero] at hpos
      omega
    have hk_le : k ≤ 2 := by
      have hineq : 2 ^ (e - 1) * k ≤ 2 ^ (e - 1) * 2 := by
        have htmp : 2 ^ (e - 1) * k ≤ 2 ^ (e - 1) * 2 := by
          rw [← hk, ← hqpow]
          omega
        exact htmp
      have hineq' : k * 2 ^ (e - 1) ≤ 2 * 2 ^ (e - 1) := by
        simpa [mul_comm] using hineq
      exact (mul_le_mul_iff_left₀ hpowpos).mp hineq' 
    interval_cases k
    · right
      right
      right
      have hk1 : n + 1 = 2 ^ (e - 1) := by simpa using hk
      have hnc : n + c = 2 ^ e := by
        dsimp [c]
        omega
      apply Units.ext
      change (a : ZMod (2 ^ e)) = -(u : ZMod (2 ^ e))
      have hsum : (n : ZMod (2 ^ e)) + (c : ZMod (2 ^ e)) = 0 := by
        rw [← Nat.cast_add, hnc]
        simp
      have hneg : (n : ZMod (2 ^ e)) = -(c : ZMod (2 ^ e)) :=
        eq_neg_of_add_eq_zero_left hsum
      rw [← hcast_n, hneg]
      simp [u]
    · right
      left
      have hk2 : n + 1 = 2 ^ e := by
        rw [hk, hqpow]
      apply Units.ext
      change (a : ZMod (2 ^ e)) = -1
      have hsum : (n : ZMod (2 ^ e)) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, hk2]
        simp
      have hneg : (n : ZMod (2 ^ e)) = -1 := eq_neg_of_add_eq_zero_left hsum
      rw [← hcast_n, hneg]

private lemma card_sq_eq_one_two_pow_le_four (e : ℕ) (he : 0 < e) :
    Nat.card {a : (ZMod (2 ^ e))ˣ // a ^ 2 = 1} ≤ 4 := by
  by_cases he1 : e = 1
  · subst e
    classical
    haveI : Fintype (ZMod 2)ˣ := inferInstance
    have hcard : Nat.card (ZMod 2)ˣ = 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime Nat.prime_two]
    have hle : Nat.card {a : (ZMod 2)ˣ // a ^ 2 = 1} ≤ Nat.card (ZMod 2)ˣ :=
      Nat.card_le_card_of_injective
        (fun x : {a : (ZMod 2)ˣ // a ^ 2 = 1} => x.1) Subtype.coe_injective
    rw [hcard] at hle
    exact le_trans hle (by norm_num : 1 ≤ 4)
  · have he2 : 2 ≤ e := by omega
    classical
    let u : (ZMod (2 ^ e))ˣ :=
      ZMod.unitOfCoprime (1 + 2 ^ (e - 1)) (two_pow_coprime_one_add e he2)
    let s : Finset (ZMod (2 ^ e))ˣ := {1, -1, u, -u}
    have hsub : (Finset.univ.filter (fun a : (ZMod (2 ^ e))ˣ => a ^ 2 = 1)) ⊆ s := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      have h := two_pow_unit_sq_one_eq he2 a ha
      rcases h with rfl | rfl | rfl | rfl <;> simp [s, u]
    have hcardle := Finset.card_le_card hsub
    have hscard : s.card ≤ 4 := by
      dsimp [s]
      simpa using Finset.card_le_four (a := (1 : (ZMod (2 ^ e))ˣ))
        (b := (-1 : (ZMod (2 ^ e))ˣ)) (c := u) (d := -u)
    have hEq : Nat.card {a : (ZMod (2 ^ e))ˣ // a ^ 2 = 1} =
        (Finset.univ.filter (fun a : (ZMod (2 ^ e))ˣ => a ^ 2 = 1)).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hEq]
    exact hcardle.trans hscard

private lemma totient_le_finrank_cyclotomicField_rat {F : Type*} [Field F] [NumberField F]
    (q : ℕ) [NeZero q] :
    q.totient ≤ Module.finrank ℚ (CyclotomicField q F) := by
  let L := CyclotomicField q F
  let ζ : L := IsCyclotomicExtension.zeta q F L
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q F L
  have hq : 0 < q := NeZero.pos q
  have hirr : Irreducible (Polynomial.cyclotomic (Nat.lcm q q) ℚ) := by
    simpa using (Polynomial.cyclotomic.irreducible_rat hq)
  have h := hζ.lcm_totient_le_finrank (K := ℚ) hζ hirr
  simpa using h

private lemma totient_le_finrank_mul_card {F : Type*} [Field F] [NumberField F]
    (m : ℕ+) (hm : m ∈ cyclotomicLevels F) :
    (m : ℕ).totient ≤
      Module.finrank ℚ F * Nat.card {a : (ZMod (m : ℕ))ˣ // a ^ 2 = 1} := by
  let L := CyclotomicField (m : ℕ) F
  haveI : NeZero (m : ℕ) := ⟨m.pos.ne'⟩
  let ζ : L := IsCyclotomicExtension.zeta (m : ℕ) F L
  have hζ : IsPrimitiveRoot ζ (m : ℕ) :=
    IsCyclotomicExtension.zeta_spec (m : ℕ) F L
  let f : (L ≃ₐ[F] L) → {a : (ZMod (m : ℕ))ˣ // a ^ 2 = 1} :=
    fun σ => ⟨hζ.autToPow F σ, by
      have hpow : (hζ.autToPow F σ) ^ 2 = 1 := by
        rw [← map_pow, hm σ]
        exact map_one _
      exact hpow⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact hζ.autToPow_injective F (Subtype.ext_iff.mp hab)
  haveI : IsGalois F L := IsCyclotomicExtension.isGalois {(m : ℕ)} F L
  have hcardGal : Nat.card (L ≃ₐ[F] L) = Module.finrank F L :=
    IsGalois.card_aut_eq_finrank F L
  have hle : Nat.card (L ≃ₐ[F] L) ≤
      Nat.card {a : (ZMod (m : ℕ))ˣ // a ^ 2 = 1} :=
    Nat.card_le_card_of_injective f hinj
  have hlefin : Module.finrank F L ≤
      Nat.card {a : (ZMod (m : ℕ))ˣ // a ^ 2 = 1} := by
    rw [← hcardGal]
    exact hle
  have htot := totient_le_finrank_cyclotomicField_rat (F := F) (m : ℕ)
  have htower : Module.finrank ℚ F * Module.finrank F L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ F L
  calc
    (m : ℕ).totient ≤ Module.finrank ℚ L := htot
    _ = Module.finrank ℚ F * Module.finrank F L := by rw [← htower]
    _ ≤ Module.finrank ℚ F * Nat.card {a : (ZMod (m : ℕ))ˣ // a ^ 2 = 1} :=
      Nat.mul_le_mul_left _ hlefin

private lemma prime_pow_bound {F : Type*} [Field F] [NumberField F] {m : ℕ+}
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hm : (m : ℕ) = p ^ e)
    (hmem : m ∈ cyclotomicLevels F) :
    p ^ e ≤ 8 * Module.finrank ℚ F ∧ p ≤ 2 * Module.finrank ℚ F + 1 := by
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have htot := totient_le_finrank_mul_card m hmem
  rw [hm] at htot
  by_cases hp2 : p = 2
  · subst p
    have hC : Nat.card {a : (ZMod (2 ^ e))ˣ // a ^ 2 = 1} ≤ 4 :=
      card_sq_eq_one_two_pow_le_four e he
    have htot' : 2 ^ (e - 1) * (2 - 1) ≤ d * 4 := by
      have htot2 := htot
      rw [Nat.totient_prime_pow Nat.prime_two he] at htot2
      exact le_trans htot2 (Nat.mul_le_mul_left d hC)
    have hle : 2 ^ (e - 1) ≤ 4 * d := by
      have h1 : 2 ^ (e - 1) ≤ d * 4 := by simpa using htot'
      simpa [mul_comm] using h1
    have hpow_e : 2 ^ e = 2 * 2 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hpe : 2 ^ e ≤ 8 * d := by
      calc
        2 ^ e = 2 * 2 ^ (e - 1) := hpow_e
        _ ≤ 2 * (4 * d) := Nat.mul_le_mul_left 2 hle
        _ = 8 * d := by ring
    constructor
    · exact hpe
    · omega
  · have hC : Nat.card {a : (ZMod (p ^ e))ˣ // a ^ 2 = 1} ≤ 2 :=
      card_sq_eq_one_odd_prime_pow_le_two p e hp hp2 he
    have htot' : p ^ (e - 1) * (p - 1) ≤ 2 * d := by
      have htot2 := htot
      rw [Nat.totient_prime_pow hp he] at htot2
      have h1 := le_trans htot2 (Nat.mul_le_mul_left d hC)
      simpa [mul_comm] using h1
    let t := p ^ (e - 1)
    have htpos : 0 < t := pow_pos hp.pos _
    have hp_le : p ≤ 2 * (p - 1) := by
      have := hp.two_le
      omega
    have hpe : p ^ e ≤ 8 * d := by
      have hpow_e : p ^ e = t * p := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega]
        rw [pow_succ]
      calc
        p ^ e = t * p := hpow_e
        _ ≤ t * (2 * (p - 1)) := Nat.mul_le_mul_left t hp_le
        _ = 2 * (t * (p - 1)) := by ring
        _ ≤ 2 * (2 * d) := Nat.mul_le_mul_left 2 htot'
        _ = 4 * d := by ring
        _ ≤ 8 * d := Nat.mul_le_mul_right d (by norm_num)
    constructor
    · exact hpe
    · have ht1 : 1 ≤ t := by omega
      have hp_sub_le : p - 1 ≤ t * (p - 1) := by
        calc p - 1 = 1 * (p - 1) := by rw [one_mul]
          _ ≤ t * (p - 1) := Nat.mul_le_mul_right (p - 1) ht1
      have : p - 1 ≤ 2 * d := le_trans hp_sub_le htot'
      dsimp [d] at this ⊢
      omega

private lemma cyclotomicLevels_bound (F : Type*) [Field F] [NumberField F] :
    ∀ m ∈ cyclotomicLevels F,
      (m : ℕ) ≤ (8 * Module.finrank ℚ F) ^ (2 * Module.finrank ℚ F + 2) := by
  intro m hm
  let d := Module.finrank ℚ F
  have hd : 0 < d := Module.finrank_pos
  have hne : (m : ℕ) ≠ 0 := m.ne_zero
  have hbase : 0 < 8 * d := Nat.mul_pos (by norm_num) hd
  have hbound_pow : ∀ p ∈ (m : ℕ).primeFactors,
      p ^ (m : ℕ).factorization p ≤ 8 * d ∧ p ≤ 2 * d + 1 := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hdiv : p ∣ (m : ℕ) := Nat.dvd_of_mem_primeFactors hp_mem
    let e : ℕ := (m : ℕ).factorization p
    have he : 0 < e := hp.factorization_pos_of_dvd hne hdiv
    have hq_dvd : p ^ e ∣ (m : ℕ) :=
      (hp.pow_dvd_iff_le_factorization hne).mpr le_rfl
    let q : ℕ+ := ⟨p ^ e, pow_pos hp.pos e⟩
    have hq_mem : q ∈ cyclotomicLevels F := levels_of_dvd hq_dvd hm
    have hb := prime_pow_bound (F := F) (m := q) hp he rfl hq_mem
    simpa [d] using hb
  have hcard : (m : ℕ).primeFactors.card ≤ 2 * d + 2 := by
    have hsub : (m : ℕ).primeFactors ⊆ Finset.range (2 * d + 2) := by
      intro p hp_mem
      rw [Finset.mem_range]
      have := (hbound_pow p hp_mem).2
      omega
    calc
      (m : ℕ).primeFactors.card ≤ (Finset.range (2 * d + 2)).card :=
        Finset.card_le_card hsub
      _ = 2 * d + 2 := by simp
  have hprod_le :
      (∏ p ∈ (m : ℕ).primeFactors, p ^ (m : ℕ).factorization p) ≤
        ∏ p ∈ (m : ℕ).primeFactors, (8 * d) := by
    exact Finset.prod_le_prod' (fun p hp_mem => (hbound_pow p hp_mem).1)
  have hm_le :
      (m : ℕ) ≤ (8 * d) ^ (m : ℕ).primeFactors.card := by
    calc
      (m : ℕ) = ∏ p ∈ (m : ℕ).primeFactors, p ^ (m : ℕ).factorization p :=
        Nat.prod_primeFactors_pow_factorization hne
      _ ≤ ∏ p ∈ (m : ℕ).primeFactors, (8 * d) := hprod_le
      _ = (8 * d) ^ (m : ℕ).primeFactors.card := by
        rw [Finset.prod_const]
  have hbase1 : 1 ≤ 8 * d := by omega
  have hpow_le : (8 * d) ^ (m : ℕ).primeFactors.card ≤
      (8 * d) ^ (2 * d + 2) := by
    exact Nat.pow_le_pow_right hbase hcard
  exact le_trans hm_le hpow_le

theorem main : OMA.R_wp_birch_tate_conjecture_R1.H1 := by
  intro F _ _ _
  classical
  let d := Module.finrank ℚ F
  let B : ℕ := (8 * d) ^ (2 * d + 2)
  let P : ℕ → Prop := fun n => ∃ h : 0 < n, (⟨n, h⟩ : ℕ+) ∈ cyclotomicLevels F
  have hd : 0 < d := Module.finrank_pos
  have hBpos : 0 < B := by
    dsimp [B]
    exact pow_pos (Nat.mul_pos (by norm_num) hd) _
  have hB1 : 1 ≤ B := by omega
  have hP1 : P 1 := by
    refine ⟨by norm_num, ?_⟩
    have h1 : (1 : ℕ+) ∈ cyclotomicLevels F := one_mem_cyclotomicLevels F
    exact h1
  let n : ℕ := Nat.findGreatest P B
  have hnP : P n := by
    dsimp [n]
    exact Nat.findGreatest_spec (P := P) (m := 1) (n := B) hB1 hP1
  rcases hnP with ⟨hn_pos, hn_mem⟩
  let N : ℕ+ := ⟨n, hn_pos⟩
  refine ⟨N, ?_⟩
  refine ⟨?_, ?_⟩
  · exact hn_mem
  · intro m hm
    have hmB : (m : ℕ) ≤ B := by
      have h := cyclotomicLevels_bound F m hm
      simpa [B, d] using h
    have hmP : P (m : ℕ) := by
      refine ⟨m.pos, ?_⟩
      have hc : (⟨(m : ℕ), m.pos⟩ : ℕ+) = m := rfl
      rw [hc]
      exact hm
    have hle : (m : ℕ) ≤ n := by
      dsimp [n]
      exact Nat.le_findGreatest (P := P) hmB hmP
    exact (PNat.coe_le_coe m N).mp (by simpa [N] using hle)

end OMA.Proof_wp_birch_tate_conjecture_R1_H1

theorem OMA.solution : OMA.R_wp_birch_tate_conjecture_R1.H1 :=
  OMA.Proof_wp_birch_tate_conjecture_R1_H1.main
