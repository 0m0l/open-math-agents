import OMAStatements.S_mo_329976

/-!
# Double commutators fix rational radicals and obstruct conjugacy determination

We show that no automorphism `σ : Qbar ≃ₐ[ℚ] Qbar` satisfies `Determined σ`.
Every commutator fixes all roots of unity, hence every double commutator fixes
all rational radicals. Using `X⁵ - 4X + 2` over `ℚ` whose Galois group is `S₅`,
restriction to its splitting field inside `Qbar` surjects onto `S₅`, and the image
of double commutators covers `A₅`, allowing us to alter the cycle order of `σ` by
an element fixing every radical.
-/

namespace OMA.P_mo_329976

open OMA.S_mo_329976

def comm {M : Type*} [Group M] (a b : M) : M := a * b * a⁻¹ * b⁻¹

lemma comm_conj {M : Type*} [Group M] (g a b : M) :
    g * comm a b * g⁻¹ = comm (g * a * g⁻¹) (g * b * g⁻¹) := by
  simp only [comm]; group

lemma map_comm {M N : Type*} [Group M] [Group N] (f : M →* N) (a b : M) :
    f (comm a b) = comm (f a) (f b) := by
  simp only [comm, map_mul, map_inv]

lemma isConj_map {M N : Type*} [Group M] [Group N] (f : M →* N) {a b : M}
    (h : IsConj a b) : IsConj (f a) (f b) := by
  rw [isConj_iff] at h ⊢
  rcases h with ⟨c, hc⟩
  exact ⟨f c, by simpa [map_mul, map_inv] using congrArg f hc⟩

lemma isConj_pow_eq_one_iff {M : Type*} [Group M] {a b : M} (h : IsConj a b) (k : ℕ) :
    a ^ k = 1 ↔ b ^ k = 1 := by
  rw [isConj_iff] at h
  rcases h with ⟨c, rfl⟩
  have hpow : (c * a * c⁻¹) ^ k = c * a ^ k * c⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, ih]; group
  rw [hpow]
  constructor <;> intro hk
  · simp [hk]
  · have h1 : a ^ k = c⁻¹ * (c * a ^ k * c⁻¹) * c := by group
    rw [h1, hk]
    group

def permMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { Equiv.permCongr e with
    map_mul' := fun σ τ => by ext b; simp [Equiv.permCongr_apply] }

lemma commutator_fixes_root_of_unity {n : ℕ} (hn : 0 < n) (a b : G) (z : Qbar)
    (hz : z ^ n = 1) : comm a b z = z := by
  let μ : Subgroup Qbarˣ :=
    { carrier := { u : Qbarˣ | (u : Qbar) ^ n = 1 }
      mul_mem' := fun {u v} hu hv => by
        change ((u * v : Qbarˣ) : Qbar) ^ n = 1
        rw [Units.val_mul, mul_pow, hu, hv, one_mul]
      one_mem' := by simp
      inv_mem' := fun {u} hu => by
        change ((u⁻¹ : Qbarˣ) : Qbar) ^ n = 1
        rw [Units.val_inv_eq_inv_val, inv_pow, hu, inv_one] }
  let S : Set Qbar := { u : Qbar | u ^ n = 1 }
  have hS_fin : S.Finite := by
    let p : Polynomial Qbar := Polynomial.X ^ n - 1
    have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn 1
    refine (p.roots.toFinset.finite_toSet).subset fun u hu => ?_
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, p]
    change u ^ n = 1 at hu
    rw [hu, sub_self]
  have hfinS : Finite S := hS_fin.to_subtype
  have hfinμ : Finite μ :=
    Finite.of_injective (fun u : μ => (⟨(u.1 : Qbar), u.2⟩ : S))
      fun _ _ h => Subtype.ext (Units.ext (congrArg Subtype.val h))
  let fμ : μ →* Qbar := (Units.coeHom Qbar).comp μ.subtype
  have hfμ : Function.Injective fμ := fun _ _ h => Subtype.ext (Units.ext h)
  have hcyc : IsCyclic μ := isCyclic_of_injective_ringHom fμ hfμ
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := μ)
  have hmem : ∀ (σ : G) (u : μ), (σ (u.1 : Qbar)) ^ n = 1 := fun σ u => by
    rw [← map_pow, u.2, map_one]
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0, zero_pow hn.ne'] at hz
    exact zero_ne_one hz
  have hcomm_on : ∀ (u : μ), a (b (u.1 : Qbar)) = b (a (u.1 : Qbar)) := by
    have ha_mem : (⟨Units.mk0 (a (g₀.1 : Qbar)) (fun h0 => by
        have := (map_eq_zero_iff a a.injective).mp h0
        exact g₀.1.ne_zero this), hmem a g₀⟩ : μ) ∈ Subgroup.zpowers g₀ := hg₀ _
    have hb_mem : (⟨Units.mk0 (b (g₀.1 : Qbar)) (fun h0 => by
        have := (map_eq_zero_iff b b.injective).mp h0
        exact g₀.1.ne_zero this), hmem b g₀⟩ : μ) ∈ Subgroup.zpowers g₀ := hg₀ _
    obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp ha_mem
    obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp hb_mem
    have hga : a (g₀.1 : Qbar) = (g₀.1 : Qbar) ^ ka := by
      have := congrArg (fun x : μ => (x.1 : Qbar)) hka
      simpa [Units.val_zpow_eq_zpow_val] using this.symm
    have hgb : b (g₀.1 : Qbar) = (g₀.1 : Qbar) ^ kb := by
      have := congrArg (fun x : μ => (x.1 : Qbar)) hkb
      simpa [Units.val_zpow_eq_zpow_val] using this.symm
    have hcomm_g0 : a (b (g₀.1 : Qbar)) = b (a (g₀.1 : Qbar)) := by
      rw [hgb, hga, map_zpow₀, map_zpow₀, hga, hgb, ← zpow_mul, ← zpow_mul, mul_comm ka kb]
    intro u
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg₀ u)
    have hu : (u.1 : Qbar) = (g₀.1 : Qbar) ^ k := by
      have := congrArg (fun x : μ => (x.1 : Qbar)) hk
      simpa [Units.val_zpow_eq_zpow_val] using this.symm
    rw [hu, map_zpow₀, map_zpow₀, map_zpow₀, map_zpow₀, hcomm_g0]
  let w : Qbar := (a⁻¹ * b⁻¹) z
  have hw_nz : w ≠ 0 :=
    (map_ne_zero_iff (a⁻¹ * b⁻¹) (a⁻¹ * b⁻¹).injective).mpr hz0
  have hw_pow : w ^ n = 1 := by
    change ((a⁻¹ * b⁻¹) z) ^ n = 1
    rw [← map_pow, hz, map_one]
  let uw : μ := ⟨Units.mk0 w hw_nz, hw_pow⟩
  have hstep := hcomm_on uw
  change a (b ((a⁻¹ * b⁻¹) z)) = b (a ((a⁻¹ * b⁻¹) z)) at hstep
  calc comm a b z
      = a (b ((a⁻¹ * b⁻¹) z)) := rfl
    _ = b (a ((a⁻¹ * b⁻¹) z)) := hstep
    _ = (b * (a * (a⁻¹ * b⁻¹))) z := rfl
    _ = z := by
      have hid : b * (a * (a⁻¹ * b⁻¹)) = 1 := by group
      rw [hid, AlgEquiv.one_apply]

lemma double_commutator_fixes_radical (a b c d : G) (x : Qbar)
    (hx : OMA.S_mo_329976.IsRadical x) :
    comm (comm a b) (comm c d) x = x := by
  rcases hx with ⟨n, q, hn, hxn⟩
  by_cases hq0 : q = 0
  · subst hq0
    rw [map_zero] at hxn
    have hx0 : x = 0 := by
      by_contra hne
      exact pow_ne_zero n hne hxn
    subst hx0
    simp [comm]
  · have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, zero_pow hn.ne'] at hxn
      exact hq0 ((algebraMap ℚ Qbar).injective (by simpa using hxn.symm))
    let u := comm a b
    let v := comm c d
    have hpow_eq : ∀ (σ : G) (y : Qbar), y ^ n = algebraMap ℚ Qbar q →
        (σ y) ^ n = algebraMap ℚ Qbar q := fun σ y hy => by
      rw [← map_pow, hy, AlgEquiv.commutes]
    have hq_bar_nz : algebraMap ℚ Qbar q ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ Qbar) (algebraMap ℚ Qbar).injective).mpr hq0
    have hcomm_uv : ∀ y : Qbar, y ≠ 0 → y ^ n = algebraMap ℚ Qbar q → u (v y) = v (u y) := by
      intro y hy0 hyn
      let ζu : Qbar := u y * y⁻¹
      let ζv : Qbar := v y * y⁻¹
      have hζu_pow : ζu ^ n = 1 := by
        dsimp [ζu]
        rw [mul_pow, inv_pow, hpow_eq u y hyn, hyn, mul_inv_cancel₀ hq_bar_nz]
      have hζv_pow : ζv ^ n = 1 := by
        dsimp [ζv]
        rw [mul_pow, inv_pow, hpow_eq v y hyn, hyn, mul_inv_cancel₀ hq_bar_nz]
      have hu_ζv : u ζv = ζv := commutator_fixes_root_of_unity hn a b ζv hζv_pow
      have hv_ζu : v ζu = ζu := commutator_fixes_root_of_unity hn c d ζu hζu_pow
      have huy : u y = ζu * y := by dsimp [ζu]; rw [inv_mul_cancel_right₀ hy0]
      have hvy : v y = ζv * y := by dsimp [ζv]; rw [inv_mul_cancel_right₀ hy0]
      calc u (v y)
          = u (ζv * y) := by rw [hvy]
        _ = u ζv * u y := map_mul u ζv y
        _ = ζv * (ζu * y) := by rw [hu_ζv, huy]
        _ = ζu * (ζv * y) := by ring
        _ = v ζu * v y := by rw [hv_ζu, hvy]
        _ = v (ζu * y) := (map_mul v ζu y).symm
        _ = v (u y) := by rw [huy]
    let w : Qbar := (u⁻¹ * v⁻¹) x
    have hw_nz : w ≠ 0 :=
      (map_ne_zero_iff (u⁻¹ * v⁻¹) (u⁻¹ * v⁻¹).injective).mpr hx0
    have hw_pow : w ^ n = algebraMap ℚ Qbar q := by
      change ((u⁻¹ * v⁻¹) x) ^ n = algebraMap ℚ Qbar q
      exact hpow_eq (u⁻¹ * v⁻¹) x hxn
    have hstep := hcomm_uv w hw_nz hw_pow
    calc comm u v x
        = u (v ((u⁻¹ * v⁻¹) x)) := rfl
      _ = v (u ((u⁻¹ * v⁻¹) x)) := hstep
      _ = (v * (u * (u⁻¹ * v⁻¹))) x := rfl
      _ = x := by
        have hid : v * (u * (u⁻¹ * v⁻¹)) = 1 := by group
        rw [hid, AlgEquiv.one_apply]

def radFixSubgroup : Subgroup G where
  carrier := { h : G | ∀ x : Qbar, OMA.S_mo_329976.IsRadical x → h x = x }
  mul_mem' := fun {a b} ha hb x hx => by
    rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  one_mem' := fun _ _ => rfl
  inv_mem' := fun {a} ha x hx => by
    have h1 := congrArg (a⁻¹ : G) (ha x hx)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h1
    exact h1.symm

lemma radFixSubgroup_normal : radFixSubgroup.Normal := by
  constructor
  intro h hh g x hx
  have hx_inv : OMA.S_mo_329976.IsRadical (g⁻¹ x) := by
    rcases hx with ⟨n, q, hn, hxn⟩
    refine ⟨n, q, hn, ?_⟩
    rw [← map_pow, hxn, AlgEquiv.commutes]
  have hstep := hh (g⁻¹ x) hx_inv
  calc (g * h * g⁻¹) x
      = g (h (g⁻¹ x)) := rfl
    _ = g (g⁻¹ x) := by rw [hstep]
    _ = (g * g⁻¹) x := rfl
    _ = x := by rw [mul_inv_cancel, AlgEquiv.one_apply]

lemma double_commutator_mem_radFix (a b c d : G) :
    comm (comm a b) (comm c d) ∈ radFixSubgroup :=
  fun x hx => double_commutator_fixes_radical a b c d x hx

/-! ### Quintic `X⁵ - 4X + 2` over `ℚ` with Galois group `S₅` -/

noncomputable def qInt : Polynomial ℤ :=
  Polynomial.X ^ 5 - Polynomial.C 4 * Polynomial.X + Polynomial.C 2

noncomputable def qRat : Polynomial ℚ :=
  Polynomial.X ^ 5 - Polynomial.C 4 * Polynomial.X + Polynomial.C 2

lemma qInt_map_rat : qInt.map (Int.castRingHom ℚ) = qRat := by
  have h4 : (Int.castRingHom ℚ) 4 = 4 := by norm_num
  have h2 : (Int.castRingHom ℚ) 2 = 2 := by norm_num
  simp only [qInt, qRat, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, h4, h2]

lemma qInt_tail_deg : (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2 : Polynomial ℤ).degree ≤ 1 := by
  refine le_trans (Polynomial.degree_add_le _ _)
    (max_le ?_ (le_trans Polynomial.degree_C_le (by decide)))
  rw [Polynomial.degree_neg]
  exact le_trans (Polynomial.degree_mul_le _ _)
    (le_trans (add_le_add Polynomial.degree_C_le Polynomial.degree_X_le) (by decide))

lemma qInt_monic : qInt.Monic := by
  have h1 : qInt = Polynomial.X ^ 5 + (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2) := by
    dsimp [qInt]; ring
  rw [h1]
  have hlt : (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2 : Polynomial ℤ).degree <
      (Polynomial.X ^ 5 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt qInt_tail_deg (by decide)
  exact (Polynomial.monic_X_pow 5).add_of_left hlt

lemma qInt_natDegree : qInt.natDegree = 5 := by
  have h1 : qInt = Polynomial.X ^ 5 + (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2) := by
    dsimp [qInt]; ring
  rw [h1]
  have hlt : (-(Polynomial.C 4 * Polynomial.X) + Polynomial.C 2 : Polynomial ℤ).degree <
      (Polynomial.X ^ 5 : Polynomial ℤ).degree := by
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt qInt_tail_deg (by decide)
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]

lemma qInt_degree : qInt.degree = 5 := by
  rw [Polynomial.degree_eq_natDegree qInt_monic.ne_zero, qInt_natDegree]
  rfl

lemma qRat_natDegree : qRat.natDegree = 5 := by
  rw [← qInt_map_rat, qInt_monic.natDegree_map]
  exact qInt_natDegree

lemma qRat_ne_zero : qRat ≠ 0 := by
  intro h0
  have := qRat_natDegree
  rw [h0, Polynomial.natDegree_zero] at this
  omega

lemma qInt_irr : Irreducible qInt := by
  let P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hP_prime : P.IsPrime :=
    (Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
  refine Polynomial.irreducible_of_eisenstein_criterion hP_prime ?_ ?_ ?_ ?_ qInt_monic.isPrimitive
  · rw [qInt_monic.leadingCoeff]
    rw [Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [qInt_degree] at hn
    have hn5 : n < 5 := WithBot.coe_lt_coe.mp hn
    rw [Ideal.mem_span_singleton]
    rcases n with _ | _ | _ | _ | _ | n
    · simp [qInt]
    · simp [qInt, Polynomial.coeff_X]
    · simp [qInt, Polynomial.coeff_X]
    · simp [qInt, Polynomial.coeff_X]
    · simp [qInt, Polynomial.coeff_X]
    · omega
  · rw [qInt_degree]
    decide
  · have hc0 : qInt.coeff 0 = 2 := by simp [qInt]
    rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    decide

lemma qRat_irr : Irreducible qRat := by
  rw [← qInt_map_rat]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast qInt_monic.isPrimitive).mp
    qInt_irr

lemma qRat_aeval_real (x : ℝ) : Polynomial.aeval x qRat = x ^ 5 - 4 * x + 2 := by
  simp [qRat]

lemma qRat_card_real : Fintype.card (qRat.rootSet ℝ) = 3 := by
  let f : ℝ → ℝ := fun x => x ^ 5 - 4 * x + 2
  have hf_cont : Continuous f := by fun_prop
  have hmem_root : ∀ x : ℝ, f x = 0 → x ∈ qRat.rootSet ℝ := fun x hx => by
    rw [Polynomial.mem_rootSet_of_ne qRat_ne_zero]
    rw [qRat_aeval_real]
    exact hx
  have hr1 : ∃ r₁ ∈ Set.Icc (-2 : ℝ) (-1 : ℝ), f r₁ = 0 := by
    have hiv := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hf_cont.continuousOn
    refine hiv ⟨?_, ?_⟩ <;> dsimp [f] <;> norm_num
  have hr2 : ∃ r₂ ∈ Set.Icc (0 : ℝ) 1, f r₂ = 0 := by
    have hiv := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
    refine hiv ⟨?_, ?_⟩ <;> dsimp [f] <;> norm_num
  have hr3 : ∃ r₃ ∈ Set.Icc (1 : ℝ) 2, f r₃ = 0 := by
    have hiv := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hf_cont.continuousOn
    refine hiv ⟨?_, ?_⟩ <;> dsimp [f] <;> norm_num
  obtain ⟨r₁, hr1_mem, hr1_eq⟩ := hr1
  obtain ⟨r₂, hr2_mem, hr2_eq⟩ := hr2
  obtain ⟨r₃, hr3_mem, hr3_eq⟩ := hr3
  have hr12 : r₁ < r₂ := by linarith [hr1_mem.2, hr2_mem.1]
  have hr2_ne1 : r₂ ≠ 1 := fun h => by
    rw [h] at hr2_eq
    dsimp [f] at hr2_eq
    norm_num at hr2_eq
  have hr3_ne1 : r₃ ≠ 1 := fun h => by
    rw [h] at hr3_eq
    dsimp [f] at hr3_eq
    norm_num at hr3_eq
  have hr23 : r₂ < r₃ := by
    have hle1 : r₂ < 1 := lt_of_le_of_ne hr2_mem.2 hr2_ne1
    have hle2 : 1 < r₃ := lt_of_le_of_ne hr3_mem.1 hr3_ne1.symm
    linarith
  have h_ge3 : 3 ≤ Fintype.card (qRat.rootSet ℝ) := by
    let p₁ : qRat.rootSet ℝ := ⟨r₁, hmem_root r₁ hr1_eq⟩
    let p₂ : qRat.rootSet ℝ := ⟨r₂, hmem_root r₂ hr2_eq⟩
    let p₃ : qRat.rootSet ℝ := ⟨r₃, hmem_root r₃ hr3_eq⟩
    have h12 : p₁ ≠ p₂ := fun h => hr12.ne (congrArg Subtype.val h)
    have h13 : p₁ ≠ p₃ := fun h => (hr12.trans hr23).ne (congrArg Subtype.val h)
    have h23 : p₂ ≠ p₃ := fun h => hr23.ne (congrArg Subtype.val h)
    have hcard : ({p₁, p₂, p₃} : Finset (qRat.rootSet ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
      simp [h12, h13]
    rw [← hcard]
    exact Finset.card_le_univ _
  have h_le3 : Fintype.card (qRat.rootSet ℝ) ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ Fintype.card (qRat.rootSet ℝ) := by omega
    let s : Finset ℝ := Finset.univ.image (fun x : qRat.rootSet ℝ => (x : ℝ))
    have hs_card : s.card = Fintype.card (qRat.rootSet ℝ) :=
      Finset.card_image_of_injective _ Subtype.val_injective
    let emb : Fin s.card ↪o ℝ := s.orderEmbOfFin rfl
    have h01 : emb ⟨0, by omega⟩ < emb ⟨1, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
    have h12 : emb ⟨1, by omega⟩ < emb ⟨2, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
    have h23 : emb ⟨2, by omega⟩ < emb ⟨3, by omega⟩ := emb.strictMono (by simp [Fin.lt_def])
    have hroot_emb : ∀ (k : Fin s.card), f (emb k) = 0 := fun k => by
      have hk_mem : emb k ∈ s := Finset.orderEmbOfFin_mem s rfl k
      rcases Finset.mem_image.mp hk_mem with ⟨⟨r, hr⟩, _, rfl⟩
      rw [Polynomial.mem_rootSet_of_ne qRat_ne_zero, qRat_aeval_real] at hr
      exact hr
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (5 * x ^ 4 - 4) x := fun x => by
      have hd := ((hasDerivAt_pow 5 x).sub ((hasDerivAt_id x).const_mul 4)).add_const 2
      simpa [f] using hd
    have hf'_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => 5 * t ^ 4 - 4) (20 * x ^ 3) x := fun x =>
      (((hasDerivAt_pow 4 x).const_mul 5).sub_const 4).congr_deriv (by simp; ring)
    have hrolle1 : ∀ a b : ℝ, a < b → f a = 0 → f b = 0 →
        ∃ y ∈ Set.Ioo a b, (5 * y ^ 4 - 4) = 0 := fun a b hab ha hb =>
      exists_hasDerivAt_eq_zero hab hf_cont.continuousOn (ha.trans hb.symm)
        (fun x _ => hf_deriv x)
    obtain ⟨y₀, hy₀, hfy₀⟩ := hrolle1 _ _ h01 (hroot_emb ⟨0, by omega⟩) (hroot_emb ⟨1, by omega⟩)
    obtain ⟨y₁, hy₁, hfy₁⟩ := hrolle1 _ _ h12 (hroot_emb ⟨1, by omega⟩) (hroot_emb ⟨2, by omega⟩)
    obtain ⟨y₂, hy₂, hfy₂⟩ := hrolle1 _ _ h23 (hroot_emb ⟨2, by omega⟩) (hroot_emb ⟨3, by omega⟩)
    have hy01 : y₀ < y₁ := hy₀.2.trans hy₁.1
    have hy12 : y₁ < y₂ := hy₁.2.trans hy₂.1
    have hf'_cont : Continuous (fun t : ℝ => 5 * t ^ 4 - 4) := by fun_prop
    have hrolle2 : ∀ a b : ℝ, a < b → 5 * a ^ 4 - 4 = 0 → 5 * b ^ 4 - 4 = 0 →
        ∃ z ∈ Set.Ioo a b, (20 * z ^ 3) = 0 := fun a b hab ha hb =>
      exists_hasDerivAt_eq_zero hab hf'_cont.continuousOn (ha.trans hb.symm)
        (fun x _ => hf'_deriv x)
    obtain ⟨z₀, hz₀, hfz₀⟩ := hrolle2 y₀ y₁ hy01 hfy₀ hfy₁
    obtain ⟨z₁, hz₁, hfz₁⟩ := hrolle2 y₁ y₂ hy12 hfy₁ hfy₂
    have hz01 : z₀ < z₁ := hz₀.2.trans hz₁.1
    have hz0_zero : z₀ = 0 := by by_contra h; exact pow_ne_zero 3 h (by linarith)
    have hz1_zero : z₁ = 0 := by by_contra h; exact pow_ne_zero 3 h (by linarith)
    linarith
  omega

lemma qRat_card_complex : Fintype.card (qRat.rootSet ℂ) = 5 := by
  have hsep : qRat.Separable := Irreducible.separable qRat_irr
  have hsp : (Polynomial.map (algebraMap ℚ ℂ) qRat).Splits := IsAlgClosed.splits _
  rw [Polynomial.card_rootSet_eq_natDegree hsep hsp, qRat_natDegree]

lemma qRat_gal_surj : ∃ π : G →* Equiv.Perm (Fin 5), Function.Surjective π := by
  have : IsAlgClosure ℚ Qbar := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Qbar := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have : Algebra.IsAlgebraic ℚ Qbar := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgebraic
  have hsplits_Qbar : (Polynomial.map (algebraMap ℚ Qbar) qRat).Splits := IsAlgClosed.splits _
  let ι : qRat.SplittingField →ₐ[ℚ] Qbar := Polynomial.SplittingField.lift qRat hsplits_Qbar
  let E : IntermediateField ℚ Qbar := ι.fieldRange
  let eE : qRat.SplittingField ≃ₐ[ℚ] E :=
    AlgEquiv.ofBijective
      { toFun := fun x => ⟨ι x, x, rfl⟩
        map_one' := Subtype.ext ι.map_one
        map_mul' := fun x y => Subtype.ext (ι.map_mul x y)
        map_zero' := Subtype.ext ι.map_zero
        map_add' := fun x y => Subtype.ext (ι.map_add x y)
        commutes' := fun q => Subtype.ext (ι.commutes q) }
      ⟨fun x y h => ι.injective (congrArg Subtype.val h), fun ⟨y, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have : Normal ℚ qRat.SplittingField := Polynomial.SplittingField.instNormal qRat
  have : Normal ℚ E := Normal.of_algEquiv eE
  have : Fact (Polynomial.map (algebraMap ℚ ℂ) qRat).Splits := ⟨IsAlgClosed.splits _⟩
  have hp5 : Nat.Prime qRat.natDegree := by rw [qRat_natDegree]; decide
  have hbij : Function.Bijective (Polynomial.Gal.galActionHom qRat ℂ) :=
    Polynomial.Gal.galActionHom_bijective_of_prime_degree qRat_irr hp5
      (by rw [qRat_card_complex, qRat_card_real])
  let e_gal : qRat.Gal ≃* Equiv.Perm (Fin 5) :=
    (MulEquiv.ofBijective _ hbij).trans (permMulEquiv (Fintype.equivFinOfCardEq qRat_card_complex))
  let res : G →* (E ≃ₐ[ℚ] E) := AlgEquiv.restrictNormalHom E
  let π : G →* Equiv.Perm (Fin 5) :=
    (e_gal.toMonoidHom.comp (AlgEquiv.autCongr eE.symm).toMonoidHom).comp res
  refine ⟨π, fun p => ?_⟩
  let ψ : E ≃ₐ[ℚ] E := AlgEquiv.autCongr eE (e_gal.symm p)
  let ψ_lift : G := ψ.liftNormal Qbar
  refine ⟨ψ_lift, ?_⟩
  have hres : res ψ_lift = ψ := by
    apply AlgEquiv.ext; intro y
    apply Subtype.ext
    change algebraMap E Qbar (AlgEquiv.restrictNormal ψ_lift E y) = algebraMap E Qbar (ψ y)
    have h1 := AlgEquiv.restrictNormal_commutes ψ_lift E y
    have h2 := AlgEquiv.liftNormal_commutes ψ Qbar y
    exact h1.trans h2
  dsimp [π]
  rw [hres]
  have hc : (AlgEquiv.autCongr eE.symm) ψ = e_gal.symm p := by
    apply AlgEquiv.ext; intro z
    change eE.symm (eE ((e_gal.symm p) (eE.symm (eE z)))) = (e_gal.symm p) z
    simp only [AlgEquiv.symm_apply_apply]
  change e_gal ((AlgEquiv.autCongr eE.symm) ψ) = p
  rw [hc, MulEquiv.apply_symm_apply]

/-! ### Double-commutator image covers `A₅` in `Equiv.Perm (Fin 5)` -/

lemma s012_eq_double_comm :
    comm (comm (Equiv.swap (0 : Fin 5) 1) (Equiv.swap 0 3))
        (comm (Equiv.swap 0 2) (Equiv.swap 0 4)) =
      Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 := by
  ext i
  fin_cases i <;> decide

lemma exists_perm_triple {u v w : Fin 5} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ g : Equiv.Perm (Fin 5), g 0 = u ∧ g 1 = v ∧ g 2 = w := by
  let g₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 u
  have hg₁0 : g₁ 0 = u := Equiv.swap_apply_left 0 u
  have hg₁_1u : g₁ 1 ≠ u := hg₁0 ▸ g₁.injective.ne (by decide)
  let g₂ : Equiv.Perm (Fin 5) := Equiv.swap (g₁ 1) v * g₁
  have hg₂0 : g₂ 0 = u := by
    change Equiv.swap (g₁ 1) v (g₁ 0) = u
    rw [hg₁0, Equiv.swap_apply_of_ne_of_ne hg₁_1u.symm huv]
  have hg₂1 : g₂ 1 = v := by
    change Equiv.swap (g₁ 1) v (g₁ 1) = v
    exact Equiv.swap_apply_left _ _
  have hg₂_2u : g₂ 2 ≠ u := hg₂0 ▸ g₂.injective.ne (by decide)
  have hg₂_2v : g₂ 2 ≠ v := hg₂1 ▸ g₂.injective.ne (by decide)
  let g₃ : Equiv.Perm (Fin 5) := Equiv.swap (g₂ 2) w * g₂
  refine ⟨g₃, ?_, ?_, ?_⟩
  · change Equiv.swap (g₂ 2) w (g₂ 0) = u
    rw [hg₂0, Equiv.swap_apply_of_ne_of_ne hg₂_2u.symm huw]
  · change Equiv.swap (g₂ 2) w (g₂ 1) = v
    rw [hg₂1, Equiv.swap_apply_of_ne_of_ne hg₂_2v.symm hvw]
  · change Equiv.swap (g₂ 2) w (g₂ 2) = w
    exact Equiv.swap_apply_left _ _

lemma swap_conj_eq {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (x y : α) :
    g * Equiv.swap x y * g⁻¹ = Equiv.swap (g x) (g y) := by
  ext z
  obtain ⟨u, rfl⟩ := g.surjective z
  change g (Equiv.swap x y (g⁻¹ (g u))) = Equiv.swap (g x) (g y) (g u)
  have hinv : g⁻¹ (g u) = u := by simp
  rw [hinv]
  by_cases hux : u = x
  · subst hux; simp
  · by_cases huy : u = y
    · subst huy; simp
    · rw [Equiv.swap_apply_of_ne_of_ne hux huy,
        Equiv.swap_apply_of_ne_of_ne (g.injective.ne hux) (g.injective.ne huy)]

lemma three_cycle_mem_image (π : G →* Equiv.Perm (Fin 5)) (hsurj : Function.Surjective π)
    {u v w : Fin 5} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Equiv.swap u v * Equiv.swap v w ∈ Subgroup.map π radFixSubgroup := by
  obtain ⟨g, hg0, hg1, hg2⟩ := exists_perm_triple huv huw hvw
  have heq : Equiv.swap u v * Equiv.swap v w =
      comm (comm (g * Equiv.swap 0 1 * g⁻¹) (g * Equiv.swap 0 3 * g⁻¹))
        (comm (g * Equiv.swap 0 2 * g⁻¹) (g * Equiv.swap 0 4 * g⁻¹)) := by
    rw [← comm_conj, ← comm_conj, ← comm_conj, s012_eq_double_comm]
    calc Equiv.swap u v * Equiv.swap v w
        = Equiv.swap (g 0) (g 1) * Equiv.swap (g 1) (g 2) := by rw [hg0, hg1, hg2]
      _ = (g * Equiv.swap 0 1 * g⁻¹) * (g * Equiv.swap 1 2 * g⁻¹) := by
          rw [swap_conj_eq, swap_conj_eq]
      _ = g * (Equiv.swap 0 1 * Equiv.swap 1 2) * g⁻¹ := by group
  rw [heq]
  obtain ⟨a, ha⟩ := hsurj (g * Equiv.swap 0 1 * g⁻¹)
  obtain ⟨b, hb⟩ := hsurj (g * Equiv.swap 0 3 * g⁻¹)
  obtain ⟨c, hc⟩ := hsurj (g * Equiv.swap 0 2 * g⁻¹)
  obtain ⟨d, hd⟩ := hsurj (g * Equiv.swap 0 4 * g⁻¹)
  refine ⟨comm (comm a b) (comm c d), double_commutator_mem_radFix a b c d, ?_⟩
  rw [map_comm, map_comm, map_comm, ha, hb, hc, hd]

lemma swap_mul_swap_mem_image (π : G →* Equiv.Perm (Fin 5)) (hsurj : Function.Surjective π)
    {a b c d : Fin 5} (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.swap a b * Equiv.swap c d ∈ Subgroup.map π radFixSubgroup := by
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; simp
    · rw [Equiv.swap_comm a b]
      exact three_cycle_mem_image π hsurj hab.symm hbd hcd
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc; rw [Equiv.swap_comm]; simp
      · rw [Equiv.swap_comm a b, Equiv.swap_comm c a]
        exact three_cycle_mem_image π hsurj hab.symm hbc hcd.symm
    · by_cases hbc : b = c
      · subst hbc
        exact three_cycle_mem_image π hsurj hab had hcd
      · by_cases hbd : b = d
        · subst hbd
          rw [Equiv.swap_comm c b]
          exact three_cycle_mem_image π hsurj hab hac hcd.symm
        · have h1 := three_cycle_mem_image π hsurj hab hac hbc
          have h2 := three_cycle_mem_image π hsurj hbc hbd hcd
          have hm := (Subgroup.map π radFixSubgroup).mul_mem h1 h2
          have heq : (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d) =
              Equiv.swap a b * Equiv.swap c d := by
            calc (Equiv.swap a b * Equiv.swap b c) * (Equiv.swap b c * Equiv.swap c d)
                = Equiv.swap a b * (Equiv.swap b c * Equiv.swap b c) * Equiv.swap c d := by group
              _ = Equiv.swap a b * 1 * Equiv.swap c d := by rw [Equiv.swap_mul_self]
              _ = Equiv.swap a b * Equiv.swap c d := by rw [mul_one]
          rwa [heq] at hm

lemma even_perm_mem_image (π : G →* Equiv.Perm (Fin 5)) (hsurj : Function.Surjective π)
    (p : Equiv.Perm (Fin 5)) (hp : Equiv.Perm.sign p = 1) :
    p ∈ Subgroup.map π radFixSubgroup := by
  let H := Subgroup.map π radFixSubgroup
  have hH_norm : ∀ g : Equiv.Perm (Fin 5), ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro g h hh
    rcases hh with ⟨h', hh', rfl⟩
    obtain ⟨g', rfl⟩ := hsurj g
    refine ⟨g' * h' * g'⁻¹, radFixSubgroup_normal.conj_mem h' hh' g', ?_⟩
    simp [map_mul, map_inv]
  let s₀ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have hs₀_sq : s₀ * s₀ = 1 := Equiv.swap_mul_self 0 1
  have h_prop : ∀ q : Equiv.Perm (Fin 5),
      (Equiv.Perm.sign q = 1 → q ∈ H) ∧ (Equiv.Perm.sign q = -1 → s₀ * q ∈ H) := by
    intro q
    have hcl : q ∈ Subgroup.closure { s : Equiv.Perm (Fin 5) | s.IsSwap } := by
      rw [Equiv.Perm.closure_isSwap]
      trivial
    induction hcl using Subgroup.closure_induction with
    | mem s hs =>
      rcases hs with ⟨a, b, hab, rfl⟩
      have hsign : Equiv.Perm.sign (Equiv.swap a b) = -1 := Equiv.Perm.sign_swap hab
      refine ⟨fun h1 => by rw [hsign] at h1; exact absurd h1 (by decide), fun _ => ?_⟩
      exact swap_mul_swap_mem_image π hsurj (by decide : (0 : Fin 5) ≠ 1) hab
    | one =>
      refine ⟨fun _ => H.one_mem, fun h => by simp at h⟩
    | mul x y _ _ hx hy =>
      rcases hx with ⟨hx1, hx2⟩
      rcases hy with ⟨hy1, hy2⟩
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hsx | hsx <;>
        rcases Int.units_eq_one_or (Equiv.Perm.sign y) with hsy | hsy
      · refine ⟨fun _ => H.mul_mem (hx1 hsx) (hy1 hsy), fun h => by
          rw [map_mul, hsx, hsy] at h; exact absurd h (by decide)⟩
      · refine ⟨fun h => by rw [map_mul, hsx, hsy] at h; exact absurd h (by decide), fun _ => ?_⟩
        have h1 : s₀ * x * s₀⁻¹ ∈ H := hH_norm s₀ x (hx1 hsx)
        have h1' : s₀ * x * s₀ ∈ H := by simpa [s₀, Equiv.swap_inv] using h1
        have hm := H.mul_mem h1' (hy2 hsy)
        have heq : (s₀ * x * s₀) * (s₀ * y) = s₀ * (x * y) := by
          calc (s₀ * x * s₀) * (s₀ * y)
              = s₀ * x * (s₀ * s₀) * y := by group
            _ = s₀ * (x * y) := by rw [hs₀_sq]; group
        rwa [heq] at hm
      · refine ⟨fun h => by rw [map_mul, hsx, hsy] at h; exact absurd h (by decide), fun _ => ?_⟩
        simpa [mul_assoc] using H.mul_mem (hx2 hsx) (hy1 hsy)
      · refine ⟨fun _ => ?_, fun h => by rw [map_mul, hsx, hsy] at h; exact absurd h (by decide)⟩
        have h1 := hH_norm s₀ (s₀ * x) (hx2 hsx)
        have h1' : x * s₀ ∈ H := by
          have : s₀ * (s₀ * x) * s₀⁻¹ = x * s₀ := by
            calc s₀ * (s₀ * x) * s₀⁻¹
                = (s₀ * s₀) * x * s₀ := by simp [s₀, Equiv.swap_inv]
              _ = x * s₀ := by rw [hs₀_sq, one_mul]
          rwa [this] at h1
        have hm := H.mul_mem h1' (hy2 hsy)
        have heq : (x * s₀) * (s₀ * y) = x * y := by
          calc (x * s₀) * (s₀ * y)
              = x * (s₀ * s₀) * y := by group
            _ = x * y := by rw [hs₀_sq, mul_one]
        rwa [heq] at hm
    | inv x _ hx =>
      rcases hx with ⟨hx1, hx2⟩
      rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hsx | hsx
      · refine ⟨fun _ => H.inv_mem (hx1 hsx), fun h => by
          rw [map_inv, hsx] at h; exact absurd h (by decide)⟩
      · refine ⟨fun h => by rw [map_inv, hsx] at h; exact absurd h (by decide), fun _ => ?_⟩
        have h1 : (s₀ * x)⁻¹ ∈ H := H.inv_mem (hx2 hsx)
        have h2 := hH_norm x (s₀ * x)⁻¹ h1
        have heq : x * (s₀ * x)⁻¹ * x⁻¹ = s₀ * x⁻¹ := by
          calc x * (s₀ * x)⁻¹ * x⁻¹
              = x * (x⁻¹ * s₀⁻¹) * x⁻¹ := by rw [mul_inv_rev]
            _ = (x * x⁻¹) * s₀ * x⁻¹ := by simp [s₀, Equiv.swap_inv]
            _ = s₀ * x⁻¹ := by rw [mul_inv_cancel, one_mul]
        rwa [heq] at h2
  exact (h_prop p).1 hp

lemma no_determined_automorphism (σ : G) (hdet : Determined σ) : False := by
  obtain ⟨π, hsurj⟩ := qRat_gal_surj
  let x : Equiv.Perm (Fin 5) := π σ
  have hconj_rad : ∀ k ∈ Subgroup.map π radFixSubgroup, IsConj (x * k) x := by
    intro k hk
    rcases hk with ⟨h, hh, hkh⟩
    have hagree : ∀ r : Qbar, OMA.S_mo_329976.IsRadical r → (σ * h) r = σ r := fun r hr => by
      rw [AlgEquiv.mul_apply, hh r hr]
    have hcs := isConj_map π (hdet (σ * h) hagree)
    simpa [x, map_mul, hkh] using hcs
  rcases Int.units_eq_one_or (Equiv.Perm.sign x) with hsx | hsx
  · by_cases hx1 : x = 1
    · let k : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hk_mem : k ∈ Subgroup.map π radFixSubgroup :=
        three_cycle_mem_image π hsurj (by decide) (by decide) (by decide)
      have hc := hconj_rad k hk_mem
      rw [hx1, one_mul, isConj_iff] at hc
      rcases hc with ⟨c, hc⟩
      have hk1 : k = 1 := by simpa using hc
      have hk0 : k 0 = 1 := by decide
      rw [hk1] at hk0
      simp at hk0
    · have hk_mem : x⁻¹ ∈ Subgroup.map π radFixSubgroup :=
        even_perm_mem_image π hsurj x⁻¹ (by simp [hsx])
      have hc := hconj_rad x⁻¹ hk_mem
      rw [mul_inv_cancel] at hc
      exact hx1 (isConj_one_right.mp hc)
  · let p₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    let p₄ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
    have hp₂_sign : Equiv.Perm.sign p₂ = -1 := Equiv.Perm.sign_swap (by decide)
    have hp₄_sign : Equiv.Perm.sign p₄ = -1 := by
      simp [p₄, Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
    have hk₂_mem : x⁻¹ * p₂ ∈ Subgroup.map π radFixSubgroup :=
      even_perm_mem_image π hsurj (x⁻¹ * p₂) (by simp [hsx, hp₂_sign])
    have hk₄_mem : x⁻¹ * p₄ ∈ Subgroup.map π radFixSubgroup :=
      even_perm_mem_image π hsurj (x⁻¹ * p₄) (by simp [hsx, hp₄_sign])
    have hc₂ : IsConj p₂ x := by
      simpa [mul_assoc] using hconj_rad (x⁻¹ * p₂) hk₂_mem
    have hc₄ : IsConj p₄ x := by
      simpa [mul_assoc] using hconj_rad (x⁻¹ * p₄) hk₄_mem
    have hp₂_sq : p₂ ^ 2 = 1 := by ext i; fin_cases i <;> decide
    have hp₄_sq : p₄ ^ 2 ≠ 1 := by
      intro h0
      have h00 : (p₄ ^ 2) 0 = 0 := by rw [h0]; rfl
      revert h00; decide
    have hx_sq1 : x ^ 2 = 1 := (isConj_pow_eq_one_iff hc₂ 2).mp hp₂_sq
    have hx_sq2 : x ^ 2 ≠ 1 := by
      intro h; exact hp₄_sq ((isConj_pow_eq_one_iff hc₄ 2).mpr h)
    exact hx_sq2 hx_sq1

end OMA.P_mo_329976

open OMA.P_mo_329976 OMA.S_mo_329976

theorem OMA.solution : type_of% @OMA.S_mo_329976.main := by
  intro σ hdet
  exact False.elim (no_determined_automorphism σ hdet)