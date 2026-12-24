import OMAStatements.S_arxiv_1804_02424
import Mathlib

open OMA.S_arxiv_1804_02424
open scoped nonZeroDivisors

section Helpers

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private lemma divDual_ne_zero {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) : divDual I ≠ 0 := by
  obtain ⟨a, ha_mem, ha_int⟩ := I.isFractional
  have ha_ne : algebraMap A K a ≠ 0 := by
    intro h0
    have : a = 0 := IsFractionRing.injective A K (by simpa using h0)
    exact mem_nonZeroDivisors_iff_ne_zero.mp ha_mem this
  have hmem : algebraMap A K a ∈ divDual I := by
    rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero hI]
    intro y hy
    obtain ⟨r, hr⟩ := ha_int y hy
    exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨r, by simpa [Algebra.smul_def] using hr⟩
  intro h0
  rw [h0] at hmem
  exact ha_ne (by simpa using hmem)

private lemma divDual_anti {I J : FractionalIdeal A⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) (hle : I ≤ J) :
    divDual J ≤ divDual I := by
  intro x hx
  rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero hI]
  rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero hJ] at hx
  exact fun y hy => hx y (hle hy)

private lemma le_divClose {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) :
    I ≤ divClose I := by
  have hd_ne : divDual I ≠ 0 := divDual_ne_zero hI
  intro x hx
  rw [divClose, divDual, FractionalIdeal.mem_div_iff_of_ne_zero hd_ne]
  intro y hy
  rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero hI] at hy
  rw [mul_comm]
  exact hy x hx

private lemma divDual_divClose {I : FractionalIdeal A⁰ K} (hI : I ≠ 0) :
    divDual (divClose I) = divDual I := by
  have hd_ne : divDual I ≠ 0 := divDual_ne_zero hI
  have hc_ne : divClose I ≠ 0 := fun h0 =>
    hI (le_bot_iff.mp (by rw [show (⊥ : FractionalIdeal A⁰ K) = 0 from rfl, ← h0]; exact le_divClose hI))
  exact le_antisymm (divDual_anti hI hc_ne (le_divClose hI)) (le_divClose hd_ne)

private lemma divDual_one : divDual (1 : FractionalIdeal A⁰ K) = 1 := by
  have h1ne : (1 : FractionalIdeal A⁰ K) ≠ 0 := by
    intro h0
    have hmem : (1 : K) ∈ (1 : FractionalIdeal A⁰ K) := (FractionalIdeal.mem_one_iff A⁰).mpr ⟨1, map_one _⟩
    rw [h0] at hmem
    simp at hmem
  ext x
  rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero h1ne]
  constructor
  · intro hx; simpa using hx 1 ((FractionalIdeal.mem_one_iff A⁰).mpr ⟨1, map_one _⟩)
  · intro hx y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff A⁰).mp hx
    obtain ⟨s, rfl⟩ := (FractionalIdeal.mem_one_iff A⁰).mp hy
    exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨r * s, map_mul _ _ _⟩

private lemma divClose_one : divClose (1 : FractionalIdeal A⁰ K) = 1 := by
  rw [divClose, divDual_one, divDual_one]

omit [IsDomain A] [IsFractionRing A K] in
private lemma fi_mul_le_left {I J L : FractionalIdeal A⁰ K} (h : I ≤ J) :
    L * I ≤ L * J := by
  intro x hx
  rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb; exact FractionalIdeal.mul_mem_mul ha (h hb)
  · intro u v hu hv; exact (L * J).1.add_mem hu hv

omit [IsDomain A] [IsFractionRing A K] in
private lemma fi_mul_le_right {I J L : FractionalIdeal A⁰ K} (h : I ≤ J) :
    I * L ≤ J * L := by
  rw [mul_comm I L, mul_comm J L]
  exact fi_mul_le_left h

omit [IsDomain A] [IsFractionRing A K] in
private lemma mul_ne_zero_fi {I J : FractionalIdeal A⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) :
    I * J ≠ 0 := by
  have hex : ∀ M : FractionalIdeal A⁰ K, M ≠ 0 → ∃ x ∈ M, x ≠ 0 := by
    intro M hM
    by_contra h
    push Not at h
    apply hM
    ext x
    constructor
    · intro hx; exact (by simpa using h x hx : x ∈ (0 : FractionalIdeal A⁰ K))
    · intro hx; simp at hx; rw [hx]; exact M.1.zero_mem
  obtain ⟨a, haI, ha0⟩ := hex I hI
  obtain ⟨b, hbJ, hb0⟩ := hex J hJ
  intro h0
  have hmem : a * b ∈ I * J := FractionalIdeal.mul_mem_mul haI hbJ
  rw [h0] at hmem
  exact mul_ne_zero ha0 hb0 (by simpa using hmem)

private lemma divClose_mul_divClose_left {I J L : FractionalIdeal A⁰ K}
    (hI : I ≠ 0) (hJ : J ≠ 0) (hL : L ≠ 0) :
    divClose (divClose (I * J) * L) = divClose (I * J * L) := by
  have hIJ : I * J ≠ 0 := mul_ne_zero_fi hI hJ
  have hcIJ : divClose (I * J) ≠ 0 := fun h0 =>
    hIJ (le_bot_iff.mp (by rw [show (⊥ : FractionalIdeal A⁰ K) = 0 from rfl, ← h0]; exact le_divClose hIJ))
  have h1 : I * J * L ≠ 0 := mul_ne_zero_fi hIJ hL
  have h2 : divClose (I * J) * L ≠ 0 := mul_ne_zero_fi hcIJ hL
  suffices h : divDual (divClose (I * J) * L) = divDual (I * J * L) by
    change divDual (divDual (divClose (I * J) * L)) = divDual (divDual (I * J * L))
    rw [h]
  apply le_antisymm
  · exact divDual_anti h1 h2 (fi_mul_le_right (le_divClose hIJ))
  · intro x hx
    rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero h2]
    rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero h1] at hx
    have hmul_sub : ∀ y ∈ divClose (I * J), ∀ z ∈ L, x * (y * z) ∈ (1 : FractionalIdeal A⁰ K) := by
      intro y hy z hz
      have hxz : x * z ∈ divDual (I * J) := by
        rw [divDual, FractionalIdeal.mem_div_iff_of_ne_zero hIJ]
        intro w hw
        have : w * z ∈ I * J * L := FractionalIdeal.mul_mem_mul hw hz
        simpa [mul_left_comm, mul_assoc, mul_comm] using hx (w * z) this
      rw [← divDual_divClose hIJ, divDual, FractionalIdeal.mem_div_iff_of_ne_zero hcIJ] at hxz
      simpa [mul_left_comm, mul_assoc, mul_comm] using hxz y hy
    intro u hu
    rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_mul] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · exact hmul_sub
    · intro u₁ u₂ hu₁ hu₂
      rw [mul_add]
      exact (1 : FractionalIdeal A⁰ K).1.add_mem hu₁ hu₂

private lemma divDual_unit (I : (FractionalIdeal A⁰ K)ˣ) :
    divDual (I : FractionalIdeal A⁰ K) = ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) := by
  have hI_ne : (I : FractionalIdeal A⁰ K) ≠ 0 := I.ne_zero
  apply le_antisymm
  · have hle : (I : FractionalIdeal A⁰ K) * divDual (I : FractionalIdeal A⁰ K) ≤ 1 :=
      FractionalIdeal.mul_one_div_le_one
    calc divDual (I : FractionalIdeal A⁰ K)
        = (1 : FractionalIdeal A⁰ K) * divDual (I : FractionalIdeal A⁰ K) := (one_mul _).symm
      _ = ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) *
            ((I : FractionalIdeal A⁰ K) * divDual (I : FractionalIdeal A⁰ K)) := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ ≤ ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) * 1 :=
            fi_mul_le_left hle
      _ = ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) := mul_one _
  · rw [divDual, FractionalIdeal.le_div_iff_mul_le hI_ne]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

private lemma isDivisorial_unit (I : (FractionalIdeal A⁰ K)ˣ) :
    IsDivisorial (I : FractionalIdeal A⁰ K) := by
  refine ⟨I.ne_zero, ?_⟩
  rw [divClose, divDual_unit I, divDual_unit I⁻¹, inv_inv]

private lemma local_unit_mem_principal [IsLocalRing A] (I : (FractionalIdeal A⁰ K)ˣ) :
    I ∈ (toPrincipalIdeal A K).range := by
  have hone : (1 : K) ∈ ((I : FractionalIdeal A⁰ K) *
      ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) : Submodule A K) := by
    rw [← FractionalIdeal.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact (FractionalIdeal.mem_one_iff A⁰).mpr ⟨1, map_one _⟩
  have hlist : ∀ z ∈ ((I : FractionalIdeal A⁰ K) *
      ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) : Submodule A K),
      ∃ l : List A,
        (∀ r ∈ l, ∃ a ∈ (I : FractionalIdeal A⁰ K),
          ∃ b ∈ ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K),
            a * b = algebraMap A K r) ∧
        algebraMap A K l.sum = z := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have hmem : a * b ∈ (1 : FractionalIdeal A⁰ K) := by
        have := FractionalIdeal.mul_mem_mul ha hb
        rwa [← Units.val_mul, mul_inv_cancel, Units.val_one] at this
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff A⁰).mp hmem
      exact ⟨[r], by simp; exact ⟨a, ha, b, hb, hr.symm⟩, by simpa using hr⟩
    · intro z₁ z₂ ⟨l₁, hl₁, hs₁⟩ ⟨l₂, hl₂, hs₂⟩
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hl₁ r h
        · exact hl₂ r h
      · rw [List.sum_append, map_add, hs₁, hs₂]
  obtain ⟨l, hl, hlsum⟩ := hlist 1 hone
  have hl_one : l.sum = 1 := IsFractionRing.injective A K (by simpa using hlsum)
  have hex_unit : ∃ r ∈ l, IsUnit r := by
    by_contra hall
    push Not at hall
    have hsum_mem : ∀ m : List A, (∀ r ∈ m, r ∈ IsLocalRing.maximalIdeal A) →
        m.sum ∈ IsLocalRing.maximalIdeal A := by
      intro m hm
      induction m with
      | nil => simp
      | cons r rs ih =>
        rw [List.sum_cons]
        exact (IsLocalRing.maximalIdeal A).add_mem (hm r (by simp))
          (ih (fun x hx => hm x (by simp [hx])))
    have h1_mem : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← hl_one]
      exact hsum_mem l (fun r hr => (IsLocalRing.mem_maximalIdeal r).mpr (hall r hr))
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  obtain ⟨r, hr_mem, u, rfl⟩ := hex_unit
  obtain ⟨a, haI, b, hbI, hab⟩ := hl (u : A) hr_mem
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hab
    have h0' : (u : A) = 0 := IsFractionRing.injective A K (by simpa using hab.symm)
    exact u.ne_zero h0'
  refine (mem_principal_ideals_iff).mpr ⟨a, ?_⟩
  apply le_antisymm
  · exact FractionalIdeal.spanSingleton_le_iff_mem.mpr haI
  · intro x hx
    have hxb : x * b ∈ (1 : FractionalIdeal A⁰ K) := by
      have := FractionalIdeal.mul_mem_mul hx hbI
      rwa [← Units.val_mul, mul_inv_cancel, Units.val_one] at this
    obtain ⟨s, hs⟩ := (FractionalIdeal.mem_one_iff A⁰).mp hxb
    refine (FractionalIdeal.mem_spanSingleton A⁰).mpr ⟨s * (↑u⁻¹ : A), ?_⟩
    have hb_ne : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      have h0' : (u : A) = 0 := IsFractionRing.injective A K (by simpa using hab.symm)
      exact u.ne_zero h0'
    apply mul_right_cancel₀ hb_ne
    rw [Algebra.smul_def, mul_assoc, hab, map_mul, mul_assoc, ← map_mul]
    have hinv : (↑u⁻¹ : A) * (u : A) = 1 := by simp
    rw [hinv, map_one, mul_one, hs]

end Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_02424.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A K _ _ _ _ _
    refine ⟨fun I => ⟨divDual_unit I, isDivisorial_unit I⟩, ?_⟩
    intro _
    have hprinc : ∀ I : (FractionalIdeal A⁰ K)ˣ, I ∈ (toPrincipalIdeal A K).range :=
      local_unit_mem_principal
    refine ⟨hprinc, ?_⟩
    have hfr : ∀ I : (FractionalIdeal A⁰ (FractionRing A))ˣ,
        I ∈ (toPrincipalIdeal A (FractionRing A)).range :=
      local_unit_mem_principal
    refine ⟨fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with
    | H I =>
      induction y using QuotientGroup.induction_on with
      | H J =>
        change (QuotientGroup.mk' (toPrincipalIdeal A (FractionRing A)).range) I =
          (QuotientGroup.mk' (toPrincipalIdeal A (FractionRing A)).range) J
        rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        exact hfr (I⁻¹ * J)
  · intro A K _ _ _ _ _ _ W hWdiv h1 hmul hinv hunit
    let inst : CommGroup ↥W :=
      { mul := fun I J => ⟨divClose (I.1 * J.1), hmul I.1 I.2 J.1 J.2⟩
        one := ⟨1, h1⟩
        inv := fun I => ⟨divDual I.1, (hinv I.1 I.2).1⟩
        mul_assoc := fun I J L => Subtype.ext <| by
          have hI : I.1 ≠ 0 := (hWdiv I.1 I.2).1
          have hJ : J.1 ≠ 0 := (hWdiv J.1 J.2).1
          have hL : L.1 ≠ 0 := (hWdiv L.1 L.2).1
          change divClose (divClose (I.1 * J.1) * L.1) = divClose (I.1 * divClose (J.1 * L.1))
          rw [divClose_mul_divClose_left hI hJ hL, mul_comm I.1 (divClose (J.1 * L.1)),
            divClose_mul_divClose_left hJ hL hI]
          congr 1; ring
        one_mul := fun I => Subtype.ext <| by
          change divClose (1 * I.1) = I.1
          rw [one_mul]; exact (hWdiv I.1 I.2).2
        mul_one := fun I => Subtype.ext <| by
          change divClose (I.1 * 1) = I.1
          rw [mul_one]; exact (hWdiv I.1 I.2).2
        inv_mul_cancel := fun I => Subtype.ext <| by
          change divClose (divDual I.1 * I.1) = 1
          rw [mul_comm]; exact (hinv I.1 I.2).2
        mul_comm := fun I J => Subtype.ext <| by
          change divClose (I.1 * J.1) = divClose (J.1 * I.1)
          rw [mul_comm] }
    refine ⟨inst, fun _ _ => rfl, rfl, ?_⟩
    let _ : CommGroup ↥W := inst
    let prinSub : Subgroup ↥W :=
      { carrier := {I | ∃ x : Kˣ, I.1 = FractionalIdeal.spanSingleton A⁰ (x : K)}
        mul_mem' := by
          rintro I J ⟨x, hx⟩ ⟨y, hy⟩
          refine ⟨x * y, ?_⟩
          change divClose (I.1 * J.1) = FractionalIdeal.spanSingleton A⁰ ((x * y : Kˣ) : K)
          rw [hx, hy, FractionalIdeal.spanSingleton_mul_spanSingleton, ← Units.val_mul]
          have hu : IsUnit (FractionalIdeal.spanSingleton A⁰ ((x * y : Kˣ) : K)) :=
            ⟨toPrincipalIdeal A K (x * y), coe_toPrincipalIdeal (x * y)⟩
          exact (isDivisorial_unit hu.unit).2.trans rfl
        one_mem' := ⟨1, by simp [FractionalIdeal.spanSingleton_one]; rfl⟩
        inv_mem' := by
          rintro I ⟨x, hx⟩
          refine ⟨x⁻¹, ?_⟩
          change divDual I.1 = FractionalIdeal.spanSingleton A⁰ ((x⁻¹ : Kˣ) : K)
          rw [hx]
          have hu : (toPrincipalIdeal A K x : FractionalIdeal A⁰ K) =
              FractionalIdeal.spanSingleton A⁰ (x : K) := coe_toPrincipalIdeal x
          rw [← hu, divDual_unit, ← map_inv, coe_toPrincipalIdeal] }
    let cartierSub : Subgroup ↥W :=
      { carrier := {I | IsUnit I.1}
        mul_mem' := by
          rintro I J ⟨uI, huI⟩ ⟨uJ, huJ⟩
          have hu : ((uI * uJ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) = I.1 * J.1 := by
            rw [Units.val_mul, huI, huJ]
          change IsUnit (divClose (I.1 * J.1))
          rw [← hu, (isDivisorial_unit (uI * uJ)).2]
          exact (uI * uJ).isUnit
        one_mem' := isUnit_one
        inv_mem' := by
          rintro I ⟨uI, huI⟩
          change IsUnit (divDual I.1)
          rw [← huI, divDual_unit]
          exact uI⁻¹.isUnit }
    have hle : prinSub ≤ cartierSub := by
      rintro I ⟨x, hx⟩
      change IsUnit I.1
      rw [hx]
      exact ⟨toPrincipalIdeal A K x, coe_toPrincipalIdeal x⟩
    have heq : cartierSub = prinSub := by
      apply le_antisymm _ hle
      rintro I ⟨uI, huI⟩
      obtain ⟨x, hx⟩ := local_unit_mem_principal uI
      refine ⟨x, ?_⟩
      rw [← huI, ← hx, coe_toPrincipalIdeal]
    have hequiv : ↥W ⧸ prinSub ≃* ↥W ⧸ cartierSub :=
      QuotientGroup.congr prinSub cartierSub (MulEquiv.refl ↥W) (by simp [heq])
    have htors_eq : (∀ x : ↥W ⧸ prinSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
        (∀ x : ↥W ⧸ cartierSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) := by
      constructor
      · intro h y
        obtain ⟨n, hn, hpow⟩ := h (hequiv.symm y)
        exact ⟨n, hn, by
          have := congrArg hequiv hpow
          simpa [map_pow] using this⟩
      · intro h x
        obtain ⟨n, hn, hpow⟩ := h (hequiv x)
        exact ⟨n, hn, by
          have := congrArg hequiv.symm hpow
          simpa [map_pow] using this⟩
    have htors_qc : (∀ x : ↥W ⧸ prinSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
        (∀ I : ↥W, ∃ n : ℕ, 0 < n ∧ IsUnit (I ^ n).1) := by
      rw [htors_eq]
      constructor
      · intro h I
        obtain ⟨n, hn, hpow⟩ := h (QuotientGroup.mk I)
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
        exact ⟨n, hn, hpow⟩
      · intro h x
        induction x using QuotientGroup.induction_on with
        | H I =>
          obtain ⟨n, hn, hpow⟩ := h I
          exact ⟨n, hn, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hpow⟩
    have hsub_eq : Subsingleton (↥W ⧸ prinSub) ↔ Subsingleton (↥W ⧸ cartierSub) :=
      hequiv.toEquiv.subsingleton_congr
    have hsub_c : Subsingleton (↥W ⧸ prinSub) ↔ ∀ I : ↥W, IsUnit I.1 := by
      rw [hsub_eq]
      constructor
      · intro h I
        have : (QuotientGroup.mk I : ↥W ⧸ cartierSub) = 1 := Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff I).mp this
      · intro h
        refine ⟨fun x y => ?_⟩
        induction x using QuotientGroup.induction_on with
        | H I =>
          induction y using QuotientGroup.induction_on with
          | H J =>
            rw [QuotientGroup.eq]
            exact h (I⁻¹ * J)
    exact ⟨prinSub, cartierSub, fun _ => Iff.rfl, fun _ => Iff.rfl,
      hle, heq, ⟨hequiv⟩, htors_eq, htors_qc, hsub_eq, hsub_c⟩
  · intro M _
    constructor
    · intro htors
      refine ⟨fun x y => ?_⟩
      suffices hzero : ∀ z : TensorProduct ℤ ℚ M, z = 0 by rw [hzero x, hzero y]
      intro z
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul q m =>
        obtain ⟨n, hn, hnm⟩ := htors m
        have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        calc q ⊗ₜ[ℤ] m
            = ((n : ℤ) • (q / (n : ℚ))) ⊗ₜ[ℤ] m := by
                congr 1; simp [zsmul_eq_mul, mul_div_cancel₀ _ hn0]
          _ = (q / (n : ℚ)) ⊗ₜ[ℤ] ((n : ℤ) • m) := TensorProduct.smul_tmul _ _ _
          _ = (q / (n : ℚ)) ⊗ₜ[ℤ] 0 := by
                congr 1; simpa [natCast_zsmul] using hnm
          _ = 0 := TensorProduct.tmul_zero _ _
      | add a b ha hb => rw [ha, hb, add_zero]
    · intro hsub x
      have h0 : (TensorProduct.mk ℤ ℚ M 1) x = 0 := Subsingleton.elim _ _
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
        (TensorProduct.mk ℤ ℚ M 1)).mp h0
      have hs_ne : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
      refine ⟨(s : ℤ).natAbs, Int.natAbs_pos.mpr hs_ne, ?_⟩
      rcases Int.natAbs_eq (s : ℤ) with h | h
      · have hs' : (s : ℤ) • x = 0 := hs
        rw [h, natCast_zsmul] at hs'
        exact hs'
      · have hs' : (s : ℤ) • x = 0 := hs
        rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hs'
        exact hs'
