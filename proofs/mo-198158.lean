import OMAStatements.S_mo_198158

namespace OMA.P_mo_198158

open OMA.S_mo_198158

/-! ## Section 1: General Čech Complex, Functoriality, and Generator Independence -/

section CechGeneral

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

/-! ### 1.1 Sign / position combinatorics on `Finset (Fin m)` -/

lemma posIn_erase_of_lt {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ s) (hab : a < b) :
    posIn (s.erase a) b + 1 = posIn s b := by
  unfold posIn
  have hfilt : (s.erase a).filter (· < b) = (s.filter (· < b)).erase a := by
    ext x; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
  rw [hfilt]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)

lemma posIn_erase_of_gt {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (hba : b < a) :
    posIn (s.erase a) b = posIn s b := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxb⟩; exact ⟨hx, hxb⟩
  · rintro ⟨hx, hxb⟩; exact ⟨⟨ne_of_lt (lt_trans hxb hba), hx⟩, hxb⟩

lemma posIn_insert_self {m : ℕ} {s : Finset (Fin m)} {a : Fin m} :
    posIn (insert a s) a = posIn s a := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hx, hxa⟩
    · exact (lt_irrefl x hxa).elim
    · exact ⟨hx, hxa⟩
  · rintro ⟨hx, hxa⟩; exact ⟨Or.inr hx, hxa⟩

lemma posIn_insert_of_lt {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (ha : a ∉ s) (hab : a < b) :
    posIn (insert a s) b = posIn s b + 1 := by
  have h := posIn_erase_of_lt (s := insert a s) (a := a) (b := b) (Finset.mem_insert_self a s) hab
  rw [Finset.erase_insert ha] at h
  exact h.symm

lemma posIn_insert_of_gt {m : ℕ} {s : Finset (Fin m)} {a b : Fin m}
    (ha : a ∉ s) (hba : b < a) :
    posIn (insert a s) b = posIn s b := by
  have h := posIn_erase_of_gt (s := insert a s) (a := a) (b := b) hba
  rw [Finset.erase_insert ha] at h
  exact h.symm

lemma neg_one_pow_add_cancel {R : Type} [CommRing R] (n : ℕ) :
    (-1 : R) ^ n * (-1 : R) ^ n = 1 := by
  rw [← mul_pow]; norm_num

lemma sum_antisym_eq_zero {m : ℕ} {A : Type} [AddCommGroup A] (F : Fin m → Fin m → A)
    (hdiag : ∀ a, F a a = 0) (hanti : ∀ a b, a < b → F a b + F b a = 0) :
    ∑ a : Fin m, ∑ b : Fin m, F a b = 0 := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let P := (Finset.univ : Finset (Fin m × Fin m))
  have hsplit : ∑ p ∈ P, F p.1 p.2 =
      ∑ p ∈ P.filter (fun p => p.1 < p.2), F p.1 p.2 +
      ∑ p ∈ P.filter (fun p => p.2 < p.1), F p.1 p.2 +
      ∑ p ∈ P.filter (fun p => p.1 = p.2), F p.1 p.2 := by
    have h1 := (Finset.sum_filter_add_sum_filter_not P (fun p => p.1 < p.2)
      (fun p => F p.1 p.2)).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p.1 < p.2))
      (fun p => p.2 < p.1) (fun p => F p.1 p.2)).symm
    rw [h1, h2, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨a, b⟩; simp [P]; omega
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨a, b⟩; simp [P]; omega
  rw [hsplit]
  have h3 : ∑ p ∈ P.filter (fun p => p.1 = p.2), F p.1 p.2 = 0 :=
    Finset.sum_eq_zero fun ⟨a, b⟩ hp => by
      have hab : a = b := (Finset.mem_filter.mp hp).2
      subst hab; exact hdiag a
  have hswap : ∑ p ∈ P.filter (fun p => p.2 < p.1), F p.1 p.2 =
      ∑ p ∈ P.filter (fun p => p.1 < p.2), F p.2 p.1 := by
    refine Finset.sum_nbij (fun p => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp ⊢; exact hp
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro ⟨a, b⟩ hp
      exact ⟨(b, a), by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, P] at hp ⊢
        exact hp, rfl⟩
    · intro ⟨a, b⟩ _; rfl
  rw [h3, add_zero, hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun ⟨a, b⟩ hp => hanti a b (Finset.mem_filter.mp hp).2

/-! ### 1.2 Power submonoid helpers, localization transport, and `d² = 0` -/

/-- The element `a ^ n` as a member of `Submonoid.powers a`. -/
def powMem (a : R) (n : ℕ) : Submonoid.powers a := ⟨a ^ n, n, rfl⟩

lemma powMem_zero (a : R) : powMem a 0 = (1 : Submonoid.powers a) :=
  Subtype.ext (pow_zero a)

lemma eq_powMem_of_mem {a : R} (u : Submonoid.powers a) : ∃ n : ℕ, u = powMem a n := by
  rcases u with ⟨x, n, hx⟩
  exact ⟨n, Subtype.ext hx.symm⟩

lemma loc_induction_pow {a : R} {P : LocalizedModule (Submonoid.powers a) M → Prop}
    (z : LocalizedModule (Submonoid.powers a) M)
    (h : ∀ (x : M) (n : ℕ), P (LocalizedModule.mk x (powMem a n))) : P z := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    exact h x n

/-- Fast transport of `LocalizedModule (Submonoid.powers a) M` along `a = b`. -/
def locEquivOfEq {a b : R} (h : a = b) :
    LocalizedModule (Submonoid.powers a) M ≃ₗ[R]
    LocalizedModule (Submonoid.powers b) M :=
  h ▸ LinearEquiv.refl R _

lemma locEquivOfEq_self {a : R} (h : a = a) (z : LocalizedModule (Submonoid.powers a) M) :
    locEquivOfEq (M := M) h z = z := rfl

lemma locEquivOfEq_trans {a b c : R} (h₁ : a = b) (h₂ : b = c)
    (z : LocalizedModule (Submonoid.powers a) M) :
    locEquivOfEq (M := M) h₂ (locEquivOfEq h₁ z) = locEquivOfEq (h₁.trans h₂) z := by
  subst h₁; subst h₂; rfl

lemma locEquivOfEq_symm_apply {a b : R} (h : a = b)
    (z : LocalizedModule (Submonoid.powers b) M) :
    (locEquivOfEq (M := M) h).symm z = locEquivOfEq h.symm z := by
  subst h; rfl

lemma locEquivOfEq_mk {a b : R} (h : a = b) (x : M) (n : ℕ) :
    locEquivOfEq (M := M) h (LocalizedModule.mk x (powMem a n)) =
      LocalizedModule.mk x (powMem b n) := by
  subst h; rfl

lemma locEquivOfEq_cechIdx_eval {m i : ℕ} (f : Fin m → R) (η : CechCochain R f M i)
    {s₁ s₂ : CechIdx m i} (h : s₁.1 = s₂.1) (hp : prodSub f s₁.1 = prodSub f s₂.1) :
    locEquivOfEq hp (η s₁) = η s₂ := by
  have hs : s₁ = s₂ := Subtype.ext h
  subst hs; rfl

lemma prodSub_empty_eq {m₁ m₂ : ℕ} (f₁ : Fin m₁ → R) (f₂ : Fin m₂ → R)
    (s₁ : CechIdx m₁ 0) (s₂ : CechIdx m₂ 0) :
    prodSub f₁ s₁.1 = prodSub f₂ s₂.1 := by
  rw [Finset.card_eq_zero.mp s₁.2, Finset.card_eq_zero.mp s₂.2]
  rfl

lemma cechIdx_eval_eq {m i : ℕ} (f : Fin m → R) (η : CechCochain R f M i)
    (s₁ s₂ : CechIdx m i) (h : s₁.1 = s₂.1) :
    η s₁ = locEquivOfEq (by rw [h]) (η s₂) := by
  have hs : s₁ = s₂ := Subtype.ext h
  subst hs; rfl

lemma isUnit_end_inv_left {N : Type} [AddCommGroup N] [Module R N] {r : R}
    (h : IsUnit (algebraMap R (Module.End R N) r)) (x : N) :
    (h.unit⁻¹ : (Module.End R N)ˣ).val (r • x) = x := by
  have h1 : (h.unit⁻¹ * h.unit).val x = x := by simp
  rw [Units.val_mul, Module.End.mul_apply, h.unit_spec] at h1
  exact h1

lemma isUnit_end_inv_right {N : Type} [AddCommGroup N] [Module R N] {r : R}
    (h : IsUnit (algebraMap R (Module.End R N) r)) (x : N) :
    r • (h.unit⁻¹ : (Module.End R N)ˣ).val x = x := by
  have h1 : (h.unit * h.unit⁻¹).val x = x := by simp
  rw [Units.val_mul, Module.End.mul_apply, h.unit_spec] at h1
  exact h1

lemma sum_localizedModule_mk {a : R} {ι : Type*} (S : Finset ι) (g : ι → M)
    (u : Submonoid.powers a) :
    ∑ j ∈ S, LocalizedModule.mk (g j) u = LocalizedModule.mk (∑ j ∈ S, g j) u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, LocalizedModule.mk_add_mk,
      LocalizedModule.mk_eq]
    exact ⟨1, by simp [Submonoid.smul_def, smul_add, mul_smul]⟩

/-- General localization transition map `M_{f_t} → M_{f_s}` whenever `t ⊆ s`. -/
noncomputable def cechLocMapSub {m : ℕ} (f : Fin m → R) {t s : Finset (Fin m)} (hts : t ⊆ s) :
    LocalizedModule (Submonoid.powers (prodSub f t)) M →ₗ[R]
    LocalizedModule (Submonoid.powers (prodSub f s)) M :=
  LocalizedModule.lift (Submonoid.powers (prodSub f t))
    (LocalizedModule.mkLinearMap (Submonoid.powers (prodSub f s)) M)
    (fun ⟨x, n, hx⟩ => by
      subst hx
      have hunit_s : IsUnit (algebraMap R (Module.End R
          (LocalizedModule (Submonoid.powers (prodSub f s)) M)) (prodSub f s)) :=
        IsLocalizedModule.Away.isUnit_algebraMap (LocalizedModule.mkLinearMap _ M) (prodSub f s)
      have hprod : prodSub f s = prodSub f (s \ t) * prodSub f t := by
        unfold prodSub; exact (Finset.prod_sdiff hts).symm
      have hunit_mul : IsUnit
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f (s \ t)) *
           algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f t)) := by
        rw [← map_mul, ← hprod]; exact hunit_s
      have hcomm : Commute
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f (s \ t)))
          (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (prodSub f s)) M))
            (prodSub f t)) :=
        (Commute.all _ _).map (algebraMap R _)
      simpa only [map_pow] using (hcomm.isUnit_mul_iff.mp hunit_mul).2.pow n)

lemma cechLocMap_eq_sub {m : ℕ} (f : Fin m → R) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s) :
    cechLocMap (M := M) f hj = cechLocMapSub f (Finset.erase_subset j s) := by
  unfold cechLocMap cechLocMapSub; rfl

lemma cechLocMapSub_comp {m : ℕ} (f : Fin m → R) {r t s : Finset (Fin m)}
    (hrt : r ⊆ t) (hts : t ⊆ s) :
    (cechLocMapSub (M := M) f hts).comp (cechLocMapSub f hrt) =
      cechLocMapSub f (hrt.trans hts) := by
  symm
  unfold cechLocMapSub
  apply LocalizedModule.lift_unique
  rw [LinearMap.comp_assoc, LocalizedModule.lift_comp, LocalizedModule.lift_comp]

lemma cechLocMapSub_mk {m : ℕ} (f : Fin m → R) {t s : Finset (Fin m)} (hts : t ⊆ s)
    (x : M) (n : ℕ) :
    cechLocMapSub (M := M) f hts (LocalizedModule.mk x (powMem (prodSub f t) n)) =
      LocalizedModule.mk (prodSub f (s \ t) ^ n • x) (powMem (prodSub f s) n) := by
  unfold cechLocMapSub
  rw [LocalizedModule.lift_mk, Module.End.algebraMap_isUnit_inv_apply_eq_iff]
  symm
  change prodSub f t ^ n •
      LocalizedModule.mk (prodSub f (s \ t) ^ n • x) (powMem (prodSub f s) n) =
    LocalizedModule.mk x 1
  rw [LocalizedModule.smul'_mk, smul_smul, ← mul_pow, mul_comm (prodSub f t)]
  have hprod : prodSub f (s \ t) * prodSub f t = prodSub f s := Finset.prod_sdiff hts
  rw [hprod, LocalizedModule.mk_eq]
  exact ⟨1, by simp [powMem, Submonoid.smul_def]⟩

lemma cechLocMap_mk {m : ℕ} (f : Fin m → R) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s)
    (x : M) (n : ℕ) :
    cechLocMap (M := M) f hj (LocalizedModule.mk x (powMem (prodSub f (s.erase j)) n)) =
      LocalizedModule.mk (f j ^ n • x) (powMem (prodSub f s) n) := by
  rw [cechLocMap_eq_sub, cechLocMapSub_mk]
  have hsdiff : s \ s.erase j = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hne⟩; by_contra h; exact hne ⟨h, hx⟩
    · rintro rfl; exact ⟨hj, fun h => h.1 rfl⟩
  rw [hsdiff]; simp [prodSub]

lemma cechLocMap_mk_one {m : ℕ} (f : Fin m → R) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s)
    (x : M) :
    cechLocMap (M := M) f hj (LocalizedModule.mk x 1) = LocalizedModule.mk x 1 := by
  rw [← powMem_zero, cechLocMap_mk, pow_zero, one_smul, powMem_zero]

lemma cechLocMap_comm {m : ℕ} (f : Fin m → R) {s : Finset (Fin m)} {a b : Fin m}
    (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (z : LocalizedModule (Submonoid.powers (prodSub f ((s.erase a).erase b))) M) :
    cechLocMap f ha (cechLocMap f (Finset.mem_erase.mpr ⟨hab.symm, hb⟩) z) =
      cechLocMap f hb (cechLocMap f (Finset.mem_erase.mpr ⟨hab, ha⟩)
        (locEquivOfEq (by rw [Finset.erase_right_comm]) z)) := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locEquivOfEq_mk, cechLocMap_mk, cechLocMap_mk, cechLocMap_mk, cechLocMap_mk,
      smul_smul, smul_smul, mul_comm]

lemma cechDiff_comp_cechDiff {m : ℕ} (f : Fin m → R) (i : ℕ)
    (η : CechCochain R f M i) :
    cechDiff R f M (i + 1) (cechDiff R f M i η) = 0 := by
  funext s
  let F : Fin m → Fin m → LocalizedModule (Submonoid.powers (prodSub f s.1)) M := fun a b =>
    if ha : a ∈ s.1 then
      if hb : b ∈ s.1.erase a then
        ((-1 : R) ^ (posIn s.1 a + posIn (s.1.erase a) b)) •
          cechLocMap f ha (cechLocMap f hb (η ⟨(s.1.erase a).erase b, by
            rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, s.2]; omega⟩))
      else 0
    else 0
  have hexpand : (cechDiff R f M (i + 1) (cechDiff R f M i η)) s =
      ∑ a : Fin m, ∑ b : Fin m, F a b := by
    change (∑ a : Fin m, if ha : a ∈ s.1 then
        ((-1 : R) ^ posIn s.1 a) • cechLocMap f ha
          (∑ b : Fin m, if hb : b ∈ s.1.erase a then
            ((-1 : R) ^ posIn (s.1.erase a) b) • cechLocMap f hb (η ⟨(s.1.erase a).erase b, _⟩)
          else 0)
      else 0) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ s.1
    · simp only [ha, ↓reduceDIte, map_sum, Finset.smul_sum, F]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ s.1.erase a
      · simp only [hb, ↓reduceDIte, map_smul, smul_smul, pow_add]
      · simp [hb]
    · simp [F, ha]
  rw [hexpand]
  refine sum_antisym_eq_zero F (fun a => by simp [F]) (fun a b hab => ?_)
  by_cases ha : a ∈ s.1
  · by_cases hb : b ∈ s.1
    · have hba : b ∈ s.1.erase a := Finset.mem_erase.mpr ⟨ne_of_gt hab, hb⟩
      have hab' : a ∈ s.1.erase b := Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩
      simp only [F, ha, hb, hba, hab', ↓reduceDIte]
      have hpos1 : posIn (s.1.erase a) b + 1 = posIn s.1 b := posIn_erase_of_lt ha hab
      have hpos2 : posIn (s.1.erase b) a = posIn s.1 a := posIn_erase_of_gt hab
      have hη_eq : η ⟨(s.1.erase b).erase a, by
            rw [Finset.card_erase_of_mem hab', Finset.card_erase_of_mem hb, s.2]; omega⟩ =
          locEquivOfEq (congrArg (prodSub f) Finset.erase_right_comm)
            (η ⟨(s.1.erase a).erase b, by
              rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha, s.2]; omega⟩) :=
        cechIdx_eval_eq f η ⟨(s.1.erase b).erase a, by
            rw [Finset.card_erase_of_mem hab', Finset.card_erase_of_mem hb, s.2]; omega⟩
          ⟨(s.1.erase a).erase b, by
            rw [Finset.card_erase_of_mem hba, Finset.card_erase_of_mem ha, s.2]; omega⟩
          Finset.erase_right_comm
      rw [hη_eq, ← cechLocMap_comm f ha hb (ne_of_lt hab)]
      rw [hpos2, ← hpos1, ← add_smul]
      have hpow : (-1 : R) ^ (posIn s.1 a + posIn (s.1.erase a) b) +
          (-1 : R) ^ (posIn (s.1.erase a) b + 1 + posIn s.1 a) = 0 := by
        have : posIn (s.1.erase a) b + 1 + posIn s.1 a =
            (posIn s.1 a + posIn (s.1.erase a) b) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [hpow, zero_smul]
    · have hba : b ∉ s.1.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      simp [F, ha, hb, hba]
  · have hab' : a ∉ s.1.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    simp [F, ha, hab']

/-! ### 1.3 Generic cohomology transport along cochain equivalences -/

noncomputable def cohom0EquivOfCochainEquiv
    {C₁ C₂ C₁' C₂' : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
    [AddCommGroup C₁'] [Module R C₁'] [AddCommGroup C₂'] [Module R C₂']
    {d₁ : C₁ →ₗ[R] C₁'} {d₂ : C₂ →ₗ[R] C₂'}
    (e₀ : C₁ ≃ₗ[R] C₂) (e₁ : C₁' ≃ₗ[R] C₂')
    (hcomm : ∀ x, d₂ (e₀ x) = e₁ (d₁ x)) :
    LinearMap.ker d₁ ≃ₗ[R] LinearMap.ker d₂ where
  toFun := fun ⟨x, hx⟩ => ⟨e₀ x, by rw [LinearMap.mem_ker] at hx ⊢; rw [hcomm, hx, map_zero]⟩
  invFun := fun ⟨y, hy⟩ => ⟨e₀.symm y, by
    rw [LinearMap.mem_ker] at hy ⊢
    apply e₁.injective
    rw [← hcomm, LinearEquiv.apply_symm_apply, hy, map_zero]⟩
  left_inv := fun ⟨x, _⟩ => Subtype.ext (e₀.symm_apply_apply x)
  right_inv := fun ⟨y, _⟩ => Subtype.ext (e₀.apply_symm_apply y)
  map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
  map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)

noncomputable def cohomSuccEquivOfCochainEquiv
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C₂] [Module R C₂]
    {d₀₁ : A₁ →ₗ[R] B₁} {d₁₁ : B₁ →ₗ[R] C₁}
    {d₀₂ : A₂ →ₗ[R] B₂} {d₁₂ : B₂ →ₗ[R] C₂}
    (eA : A₁ ≃ₗ[R] A₂) (eB : B₁ ≃ₗ[R] B₂) (eC : C₁ ≃ₗ[R] C₂)
    (hcomm0 : ∀ x, d₀₂ (eA x) = eB (d₀₁ x))
    (hcomm1 : ∀ x, d₁₂ (eB x) = eC (d₁₁ x)) :
    (LinearMap.ker d₁₁ ⧸ (LinearMap.range d₀₁).comap (LinearMap.ker d₁₁).subtype) ≃ₗ[R]
    (LinearMap.ker d₁₂ ⧸ (LinearMap.range d₀₂).comap (LinearMap.ker d₁₂).subtype) :=
  let eKer : LinearMap.ker d₁₁ ≃ₗ[R] LinearMap.ker d₁₂ :=
    cohom0EquivOfCochainEquiv eB eC hcomm1
  Submodule.Quotient.equiv
    ((LinearMap.range d₀₁).comap (LinearMap.ker d₁₁).subtype)
    ((LinearMap.range d₀₂).comap (LinearMap.ker d₁₂).subtype)
    eKer
    (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      constructor
      · rintro ⟨⟨x, hx⟩, ⟨z, hz⟩, hxy⟩
        have hy' : eB x = y := congrArg Subtype.val hxy
        exact ⟨eA z, by rw [hcomm0, hz, hy']⟩
      · rintro ⟨w, hw⟩
        refine ⟨eKer.symm ⟨y, hy⟩, ⟨eA.symm w, ?_⟩, eKer.apply_symm_apply _⟩
        apply eB.injective
        rw [← hcomm0, LinearEquiv.apply_symm_apply, hw]
        exact (eB.apply_symm_apply y).symm)

noncomputable def cechCohomologyEquivOfCochainEquiv {m₁ m₂ : ℕ}
    {f₁ : Fin m₁ → R} {f₂ : Fin m₂ → R} {M₁ M₂ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (e : ∀ i, CechCochain R f₁ M₁ i ≃ₗ[R] CechCochain R f₂ M₂ i)
    (hcomm : ∀ i x, cechDiff R f₂ M₂ i (e i x) = e (i + 1) (cechDiff R f₁ M₁ i x)) :
    ∀ i : ℕ, CechCohomology R f₁ M₁ i ≃ₗ[R] CechCohomology R f₂ M₂ i
  | 0 => cohom0EquivOfCochainEquiv (e 0) (e 1) (hcomm 0)
  | n + 1 => cohomSuccEquivOfCochainEquiv (e n) (e (n + 1)) (e (n + 2)) (hcomm n) (hcomm (n + 1))

/-! ### 1.4 Module-isomorphism functoriality of Čech cohomology -/

noncomputable def cechCochainCongrModule {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {m : ℕ} (f : Fin m → R) (e : M₁ ≃ₗ[R] M₂) (i : ℕ) :
    CechCochain R f M₁ i ≃ₗ[R] CechCochain R f M₂ i where
  toFun η s :=
    (LocalizedModule.map (Submonoid.powers (prodSub f s.1)) e.toLinearMap).restrictScalars R (η s)
  invFun η s :=
    (LocalizedModule.map (Submonoid.powers (prodSub f s.1)) e.symm.toLinearMap).restrictScalars R (η s)
  left_inv η := by
    funext s
    dsimp only
    generalize η s = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      change LocalizedModule.map _ e.symm.toLinearMap (LocalizedModule.map _ e.toLinearMap _) = _
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
      simp
  right_inv η := by
    funext s
    dsimp only
    generalize η s = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      change LocalizedModule.map _ e.toLinearMap (LocalizedModule.map _ e.symm.toLinearMap _) = _
      rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
      simp
  map_add' η₁ η₂ := by funext s; simp
  map_smul' r η := by funext s; simp

lemma cechCochainCongrModule_comm {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {m : ℕ} (f : Fin m → R) (e : M₁ ≃ₗ[R] M₂) (i : ℕ)
    (η : CechCochain R f M₁ i) :
    cechDiff R f M₂ i (cechCochainCongrModule f e i η) =
      cechCochainCongrModule f e (i + 1) (cechDiff R f M₁ i η) := by
  funext s
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj
        ((LocalizedModule.map (Submonoid.powers (prodSub f (s.1.erase j))) e.toLinearMap).restrictScalars R
          (η ⟨s.1.erase j, _⟩))
    else 0) =
    (LocalizedModule.map (Submonoid.powers (prodSub f s.1)) e.toLinearMap).restrictScalars R
      (∑ j : Fin m, if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj (η ⟨s.1.erase j, _⟩)
      else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s.1
  · simp only [hj, ↓reduceDIte, map_smul]
    congr 1
    generalize η ⟨s.1.erase j, _⟩ = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      change cechLocMap f hj (LocalizedModule.map _ e.toLinearMap _) =
        LocalizedModule.map _ e.toLinearMap (cechLocMap f hj _)
      rw [LocalizedModule.map_mk, cechLocMap_mk, cechLocMap_mk, LocalizedModule.map_mk, map_smul]
  · simp [hj]

noncomputable def cechCohomologyCongrModule {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] {m : ℕ} (f : Fin m → R) (e : M₁ ≃ₗ[R] M₂) (i : ℕ) :
    CechCohomology R f M₁ i ≃ₗ[R] CechCohomology R f M₂ i :=
  cechCohomologyEquivOfCochainEquiv (cechCochainCongrModule f e) (cechCochainCongrModule_comm f e) i

/-! ### 1.5 Permutation and equality invariance of Čech cohomology -/

noncomputable def cechCohomologyCongrFun {m : ℕ} {f₁ f₂ : Fin m → R} (h : f₁ = f₂) (i : ℕ) :
    CechCohomology R f₁ M i ≃ₗ[R] CechCohomology R f₂ M i := by
  subst h; exact LinearEquiv.refl R _

noncomputable def cechCohomologyCast {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₂ → R) (i : ℕ) :
    CechCohomology R (f ∘ Fin.cast h) M i ≃ₗ[R] CechCohomology R f M i := by
  subst h; exact LinearEquiv.refl R _

/-- Number of inversions of `e : Fin m ≃ Fin m` restricted to `s : Finset (Fin m)`. -/
def invCount {m : ℕ} (e : Fin m ≃ Fin m) (s : Finset (Fin m)) : ℕ :=
  ∑ a ∈ s, (s.filter (fun b => a < b ∧ e b < e a)).card

lemma invCount_erase_parity {m : ℕ} (e : Fin m ≃ Fin m) {s : Finset (Fin m)}
    {j : Fin m} (hj : j ∈ s) :
    invCount e s + posIn s j + posIn (s.image e) (e j) =
      invCount e (s.erase j) +
        2 * ((s.filter (fun a => a < j ∧ e j < e a)).card +
             (s.filter (fun b => j < b ∧ e b < e j)).card +
             (s.filter (fun a => a < j ∧ e a < e j)).card) := by
  let A := (s.filter (fun a => a < j ∧ e j < e a)).card
  let B := (s.filter (fun b => j < b ∧ e b < e j)).card
  let C := (s.filter (fun a => a < j ∧ e a < e j)).card
  have hpos1 : posIn s j = A + C := by
    unfold posIn A C
    have hdisj : Disjoint (s.filter (fun a => a < j ∧ e j < e a))
        (s.filter (fun a => a < j ∧ e a < e j)) := by
      rw [Finset.disjoint_filter]
      intro a _ h1 h2; exact lt_asymm h1.2 h2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨ha, haj⟩
      rcases lt_or_gt_of_ne (fun heq => ne_of_lt haj (e.injective heq)) with hlt | hgt
      · exact Or.inr ⟨ha, haj, hlt⟩
      · exact Or.inl ⟨ha, haj, hgt⟩
    · rintro (⟨ha, haj, _⟩ | ⟨ha, haj, _⟩) <;> exact ⟨ha, haj⟩
  have hpos2 : posIn (s.image e) (e j) = B + C := by
    unfold posIn B C
    have h1 : ((s.image e).filter (· < e j)).card = (s.filter (fun x => e x < e j)).card := by
      refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyi, hylt⟩
        rcases Finset.mem_image.mp hyi with ⟨x, hx, rfl⟩
        simp only [Equiv.symm_apply_apply, Finset.mem_filter]
        exact ⟨hx, hylt⟩
      · intro y₁ _ y₂ _ h; exact e.symm.injective h
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxs, hxlt⟩
        exact ⟨e x, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem e hxs, hxlt⟩,
          e.symm_apply_apply x⟩
    rw [h1]
    have hdisj : Disjoint (s.filter (fun b => j < b ∧ e b < e j))
        (s.filter (fun a => a < j ∧ e a < e j)) := by
      rw [Finset.disjoint_filter]
      intro x _ h1 h2; exact lt_asymm h1.1 h2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxs, hxe⟩
      have hne : x ≠ j := fun heq => by subst heq; exact lt_irrefl _ hxe
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hxs, hlt, hxe⟩
      · exact Or.inl ⟨hxs, hgt, hxe⟩
    · rintro (⟨hxs, _, hxe⟩ | ⟨hxs, _, hxe⟩) <;> exact ⟨hxs, hxe⟩
  have hinv : invCount e s = invCount e (s.erase j) + A + B := by
    unfold invCount A B
    rw [← Finset.add_sum_erase s _ hj]
    have hsum : ∑ a ∈ s.erase j, (s.filter (fun b => a < b ∧ e b < e a)).card =
        ∑ a ∈ s.erase j, ((s.erase j).filter (fun b => a < b ∧ e b < e a)).card +
        (s.filter (fun a => a < j ∧ e j < e a)).card := by
      have hpoint : ∀ a ∈ s.erase j,
          (s.filter (fun b => a < b ∧ e b < e a)).card =
          ((s.erase j).filter (fun b => a < b ∧ e b < e a)).card +
          (if a < j ∧ e j < e a then 1 else 0) := by
        intro a _
        split_ifs with h
        · have hmem : j ∈ s.filter (fun b => a < b ∧ e b < e a) :=
            Finset.mem_filter.mpr ⟨hj, h⟩
          have hfilt : (s.erase j).filter (fun b => a < b ∧ e b < e a) =
              (s.filter (fun b => a < b ∧ e b < e a)).erase j := by
            ext b; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfilt, Finset.card_erase_add_one hmem]
        · congr 1; ext b
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hb, hab⟩
            refine ⟨⟨?_, hb⟩, hab⟩
            rintro rfl; exact h hab
          · rintro ⟨⟨_, hb⟩, hab⟩; exact ⟨hb, hab⟩
      rw [Finset.sum_congr rfl hpoint, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
      congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, ha⟩, haj⟩; exact ⟨ha, haj⟩
      · rintro ⟨ha, haj⟩; exact ⟨⟨ne_of_lt haj.1, ha⟩, haj⟩
    rw [hsum]; omega
  omega

lemma neg_one_pow_invCount_erase {m : ℕ} (e : Fin m ≃ Fin m) {s : Finset (Fin m)}
    {j : Fin m} (hj : j ∈ s) :
    (-1 : R) ^ (invCount e s + posIn s j) =
      (-1 : R) ^ (invCount e (s.erase j) + posIn (s.image e) (e j)) := by
  have h := invCount_erase_parity e hj
  have h1 : (-1 : R) ^ (invCount e s + posIn s j + posIn (s.image e) (e j)) =
      (-1 : R) ^ (invCount e (s.erase j)) := by
    rw [h, pow_add, pow_mul]; norm_num
  calc (-1 : R) ^ (invCount e s + posIn s j)
      = (-1 : R) ^ (invCount e s + posIn s j) *
          ((-1 : R) ^ posIn (s.image e) (e j) * (-1 : R) ^ posIn (s.image e) (e j)) := by
        rw [neg_one_pow_add_cancel, mul_one]
    _ = (-1 : R) ^ (invCount e s + posIn s j + posIn (s.image e) (e j)) *
          (-1 : R) ^ posIn (s.image e) (e j) := by
        rw [← mul_assoc, ← pow_add]
    _ = (-1 : R) ^ (invCount e (s.erase j) + posIn (s.image e) (e j)) := by
        rw [h1, pow_add]

lemma prodSub_comp_equiv {m : ℕ} (f : Fin m → R) (e : Fin m ≃ Fin m) (s : Finset (Fin m)) :
    prodSub f (s.image e) = prodSub (f ∘ e) s := by
  unfold prodSub
  rw [Finset.prod_image (fun _ _ _ _ h => e.injective h)]
  rfl

noncomputable def cechCochainPerm {m : ℕ} (f : Fin m → R) (e : Fin m ≃ Fin m) (i : ℕ) :
    CechCochain R f M i ≃ₗ[R] CechCochain R (f ∘ e) M i where
  toFun η s :=
    ((-1 : R) ^ invCount e s.1) •
      locEquivOfEq (prodSub_comp_equiv f e s.1)
        (η ⟨s.1.image e, by rw [Finset.card_image_of_injective _ e.injective, s.2]⟩)
  invFun η t :=
    ((-1 : R) ^ invCount e (t.1.image e.symm)) •
      locEquivOfEq (by
        have him : (t.1.image e.symm).image e = t.1 := by ext x; simp
        rw [← prodSub_comp_equiv f e (t.1.image e.symm), him])
        (η ⟨t.1.image e.symm, by rw [Finset.card_image_of_injective _ e.symm.injective, t.2]⟩)
  left_inv η := by
    funext t
    dsimp only
    have him : (t.1.image e.symm).image e = t.1 := by ext x; simp
    rw [map_smul, smul_smul, neg_one_pow_add_cancel, one_smul, locEquivOfEq_trans]
    rw [cechIdx_eval_eq f η ⟨(t.1.image e.symm).image e, _⟩ t him, locEquivOfEq_trans,
      locEquivOfEq_self]
  right_inv η := by
    funext s
    dsimp only
    have him : (s.1.image e).image e.symm = s.1 := by ext x; simp
    rw [map_smul, smul_smul]
    have hinv : invCount e ((s.1.image e).image e.symm) = invCount e s.1 := by rw [him]
    rw [hinv, neg_one_pow_add_cancel, one_smul, locEquivOfEq_trans]
    rw [cechIdx_eval_eq (f ∘ e) η ⟨(s.1.image e).image e.symm, _⟩ s him, locEquivOfEq_trans,
      locEquivOfEq_self]
  map_add' η₁ η₂ := by funext s; simp only [Pi.add_apply, map_add, smul_add]
  map_smul' r η := by funext s; simp only [Pi.smul_apply, RingHom.id_apply, map_smul]; rw [smul_comm]

lemma cechCochainPerm_comm {m : ℕ} (f : Fin m → R) (e : Fin m ≃ Fin m) (i : ℕ)
    (η : CechCochain R f M i) :
    cechDiff R (f ∘ e) M i (cechCochainPerm f e i η) =
      cechCochainPerm f e (i + 1) (cechDiff R f M i η) := by
  funext s
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : R) ^ posIn s.1 j) • cechLocMap (f ∘ e) hj
        (((-1 : R) ^ invCount e (s.1.erase j)) •
          locEquivOfEq (prodSub_comp_equiv f e (s.1.erase j))
            (η ⟨(s.1.erase j).image e, _⟩))
    else 0) =
    ((-1 : R) ^ invCount e s.1) •
      locEquivOfEq (prodSub_comp_equiv f e s.1)
        (∑ k : Fin m, if hk : k ∈ s.1.image e then
          ((-1 : R) ^ posIn (s.1.image e) k) •
            cechLocMap f hk (η ⟨(s.1.image e).erase k, _⟩)
        else 0)
  rw [map_sum, Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : e j ∈ s.1.image e ↔ j ∈ s.1 := by simp [Finset.mem_image, e.injective.eq_iff]
  by_cases hj : j ∈ s.1
  · have hej : e j ∈ s.1.image e := hmem.mpr hj
    rw [dif_pos hj, dif_pos hej, map_smul, map_smul, smul_smul, smul_smul]
    have hsign : (-1 : R) ^ posIn s.1 j * (-1 : R) ^ invCount e (s.1.erase j) =
        (-1 : R) ^ invCount e s.1 * (-1 : R) ^ posIn (s.1.image e) (e j) := by
      have h1 := neg_one_pow_invCount_erase (R := R) e hj
      rw [pow_add, pow_add] at h1
      calc (-1 : R) ^ posIn s.1 j * (-1 : R) ^ invCount e (s.1.erase j)
          = (-1 : R) ^ invCount e s.1 * (-1 : R) ^ invCount e s.1 *
              ((-1 : R) ^ posIn s.1 j * (-1 : R) ^ invCount e (s.1.erase j)) := by
            rw [neg_one_pow_add_cancel, one_mul]
        _ = (-1 : R) ^ invCount e s.1 *
              (((-1 : R) ^ invCount e s.1 * (-1 : R) ^ posIn s.1 j) *
                (-1 : R) ^ invCount e (s.1.erase j)) := by ring
        _ = (-1 : R) ^ invCount e s.1 *
              (((-1 : R) ^ invCount e (s.1.erase j) * (-1 : R) ^ posIn (s.1.image e) (e j)) *
                (-1 : R) ^ invCount e (s.1.erase j)) := by rw [h1]
        _ = (-1 : R) ^ invCount e s.1 * (-1 : R) ^ posIn (s.1.image e) (e j) *
              ((-1 : R) ^ invCount e (s.1.erase j) * (-1 : R) ^ invCount e (s.1.erase j)) := by ring
        _ = (-1 : R) ^ invCount e s.1 * (-1 : R) ^ posIn (s.1.image e) (e j) := by
            rw [neg_one_pow_add_cancel, mul_one]
    have him_erase : (s.1.erase j).image e = (s.1.image e).erase (e j) :=
      Finset.image_erase e.injective _ _
    have hval : cechLocMap (f ∘ e) hj (locEquivOfEq (prodSub_comp_equiv f e (s.1.erase j))
          (η ⟨(s.1.erase j).image e, by
            rw [Finset.card_image_of_injective _ e.injective, Finset.card_erase_of_mem hj, s.2]; omega⟩)) =
        locEquivOfEq (prodSub_comp_equiv f e s.1)
          (cechLocMap f hej (η ⟨(s.1.image e).erase (e j), by
            rw [Finset.card_erase_of_mem hej, Finset.card_image_of_injective _ e.injective, s.2]; omega⟩)) := by
      rw [cechIdx_eval_eq f η ⟨(s.1.erase j).image e, by
            rw [Finset.card_image_of_injective _ e.injective, Finset.card_erase_of_mem hj, s.2]; omega⟩
          ⟨(s.1.image e).erase (e j), by
            rw [Finset.card_erase_of_mem hej, Finset.card_image_of_injective _ e.injective, s.2]; omega⟩
          him_erase,
        locEquivOfEq_trans]
      generalize η ⟨(s.1.image e).erase (e j), _⟩ = z
      induction z using LocalizedModule.induction_on with
      | h x u =>
        rcases eq_powMem_of_mem u with ⟨n, rfl⟩
        rw [locEquivOfEq_mk, cechLocMap_mk, cechLocMap_mk, locEquivOfEq_mk]
        rfl
    rw [hsign, hval]
  · have hej : e j ∉ s.1.image e := fun h => hj (hmem.mp h)
    rw [dif_neg hj, dif_neg hej, map_zero, smul_zero]

noncomputable def cechCohomologyPerm {m : ℕ} (f : Fin m → R) (e : Fin m ≃ Fin m) (i : ℕ) :
    CechCohomology R f M i ≃ₗ[R] CechCohomology R (f ∘ e) M i :=
  cechCohomologyEquivOfCochainEquiv (cechCochainPerm f e) (cechCochainPerm_comm f e) i

/-! ### 1.6 Exactness of `C•(f; N)` when a unit of `N` lies in `Ideal.span (Set.range f)` -/

lemma koszul_homotopy {N : Type} [AddCommGroup N] [Module R N] {m n : ℕ}
    (a c : Fin m → R) (x : CechIdx m (n + 1) → N)
    (hcocycle : ∀ t : CechIdx m (n + 2),
      ∑ j : Fin m, (if hj : j ∈ t.1 then
        ((-1 : R) ^ posIn t.1 j) • a j •
          x ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
      else 0) = 0) :
    let y : CechIdx m n → N := fun r =>
      ∑ k : Fin m, if hk : k ∉ r.1 then
        ((-1 : R) ^ posIn (insert k r.1) k) • c k •
          x ⟨insert k r.1, by rw [Finset.card_insert_of_notMem hk, r.2]⟩
      else 0
    ∀ s : CechIdx m (n + 1),
      ∑ j : Fin m, (if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • a j •
          y ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
      else 0) = (∑ j : Fin m, c j * a j) • x s := by
  intro y s
  have h1 : ∀ j : Fin m, (if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • a j •
          y ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
      else 0) =
      (if hj : j ∈ s.1 then (c j * a j) • x s else 0) +
      ∑ k : Fin m, if hk : k ∉ s.1 then
        if hj : j ∈ s.1 then
          ((-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k)) •
            (a j * c k) •
              x ⟨insert k (s.1.erase j), by
                have hk' : k ∉ s.1.erase j := fun h => hk (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hj, s.2]; omega⟩
        else 0
      else 0 := by
    intro j
    by_cases hj : j ∈ s.1
    · rw [dif_pos hj, dif_pos hj]
      change ((-1 : R) ^ posIn s.1 j) • a j •
          (∑ k : Fin m, if hk : k ∉ s.1.erase j then
            ((-1 : R) ^ posIn (insert k (s.1.erase j)) k) • c k •
              x ⟨insert k (s.1.erase j), _⟩
          else 0) = _
      rw [Finset.smul_sum, Finset.smul_sum]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hj' : j ∉ s.1.erase j := Finset.notMem_erase j s.1
        rw [dif_pos hj']
        have hins : insert j (s.1.erase j) = s.1 := Finset.insert_erase hj
        have hpos : posIn (insert j (s.1.erase j)) j = posIn s.1 j := by rw [hins]
        have hx : x ⟨insert j (s.1.erase j), by
            rw [Finset.card_insert_of_notMem hj', Finset.card_erase_of_mem hj, s.2]; omega⟩ = x s := by
          congr 1; exact Subtype.ext hins
        rw [hpos, hx, smul_smul, smul_smul, smul_smul]
        congr 1
        calc (-1 : R) ^ posIn s.1 j * a j * (-1 : R) ^ posIn s.1 j * c j
            = ((-1 : R) ^ posIn s.1 j * (-1 : R) ^ posIn s.1 j) * (c j * a j) := by ring
          _ = c j * a j := by rw [neg_one_pow_add_cancel, one_mul]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), dif_neg (not_not.mpr hj),
          zero_add]
        refine Finset.sum_congr rfl fun k hk_ne => ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk_ne).1
        have hmem_iff : k ∉ s.1.erase j ↔ k ∉ s.1 := by simp [Finset.mem_erase, hkj]
        by_cases hk : k ∉ s.1
        · have hk' : k ∉ s.1.erase j := hmem_iff.mpr hk
          rw [dif_pos hk', dif_pos hk, dif_pos hj, smul_smul, smul_smul, smul_smul, smul_smul]
          congr 1; rw [pow_add]; ring
        · have hk' : ¬ (k ∉ s.1.erase j) := fun h => hk (hmem_iff.mp h)
          rw [dif_neg hk', dif_neg hk, smul_zero, smul_zero]
    · simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∀ k : Fin m,
      (∑ j : Fin m, if hk : k ∉ s.1 then
        if hj : j ∈ s.1 then
          ((-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k)) •
            (a j * c k) •
              x ⟨insert k (s.1.erase j), by
                have hk' : k ∉ s.1.erase j := fun h => hk (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hj, s.2]; omega⟩
        else 0
      else 0) =
      (if hk : k ∉ s.1 then (c k * a k) • x s else 0) := by
    intro k
    by_cases hk : k ∉ s.1
    · rw [dif_pos hk]
      have hsimp_lhs : (∑ j : Fin m, if hk' : k ∉ s.1 then
            if hj : j ∈ s.1 then
              ((-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k)) •
                (a j * c k) •
                  x ⟨insert k (s.1.erase j), by
                    have hk'' : k ∉ s.1.erase j := fun h => hk' (Finset.mem_of_mem_erase h)
                    rw [Finset.card_insert_of_notMem hk'', Finset.card_erase_of_mem hj, s.2]; omega⟩
            else 0
          else 0) =
          ∑ j : Fin m, if hj : j ∈ s.1 then
            ((-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k)) • (a j * c k) •
              x ⟨insert k (s.1.erase j), by
                have hk'' : k ∉ s.1.erase j := fun h => hk (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hk'', Finset.card_erase_of_mem hj, s.2]; omega⟩
          else 0 :=
        Finset.sum_congr rfl fun j _ => dif_pos hk
      rw [hsimp_lhs]
      have ht := hcocycle ⟨insert k s.1, by rw [Finset.card_insert_of_notMem hk, s.2]⟩
      have htk := congrArg (fun z : N => ((-1 : R) ^ posIn (insert k s.1) k) • c k • z) ht
      simp only [smul_zero, Finset.smul_sum] at htk
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)] at htk
      have hk_in : k ∈ insert k s.1 := Finset.mem_insert_self k s.1
      have hterm_k : (if hj : k ∈ insert k s.1 then
            ((-1 : R) ^ posIn (insert k s.1) k) • a k •
              x ⟨(insert k s.1).erase k, by
                rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hk, s.2]; omega⟩
          else 0) = ((-1 : R) ^ posIn (insert k s.1) k) • a k • x s := by
        rw [dif_pos hk_in]
        have hs_eq : (⟨(insert k s.1).erase k, by
            rw [Finset.card_erase_of_mem hk_in, Finset.card_insert_of_notMem hk, s.2]; omega⟩ :
            CechIdx m (n + 1)) = s := Subtype.ext (Finset.erase_insert hk)
        rw [hs_eq]
      rw [hterm_k] at htk
      have hleft_k : ((-1 : R) ^ posIn (insert k s.1) k) • c k •
          (((-1 : R) ^ posIn (insert k s.1) k) • a k • x s) = (c k * a k) • x s := by
        rw [smul_smul, smul_smul, smul_smul]
        congr 1
        calc (-1 : R) ^ posIn (insert k s.1) k * c k * (-1 : R) ^ posIn (insert k s.1) k * a k
            = ((-1 : R) ^ posIn (insert k s.1) k * (-1 : R) ^ posIn (insert k s.1) k) *
                (c k * a k) := by ring
          _ = c k * a k := by rw [neg_one_pow_add_cancel, one_mul]
      rw [hleft_k] at htk
      have hsum_neg : (∑ j : Fin m, if hj : j ∈ s.1 then
            ((-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k)) • (a j * c k) •
              x ⟨insert k (s.1.erase j), by
                have hk' : k ∉ s.1.erase j := fun h => hk (Finset.mem_of_mem_erase h)
                rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hj, s.2]; omega⟩
          else 0) =
          -(∑ j ∈ Finset.univ.erase k, ((-1 : R) ^ posIn (insert k s.1) k) • c k •
            if hj : j ∈ insert k s.1 then
              ((-1 : R) ^ posIn (insert k s.1) j) • a j •
                x ⟨(insert k s.1).erase j, by
                  rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem hk, s.2]; omega⟩
            else 0) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), dif_neg hk, zero_add,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj_ne => ?_
        have hjk : j ≠ k := (Finset.mem_erase.mp hj_ne).1
        have hmem_iff : j ∈ insert k s.1 ↔ j ∈ s.1 := by simp [Finset.mem_insert, hjk]
        by_cases hj : j ∈ s.1
        · have hj' : j ∈ insert k s.1 := hmem_iff.mpr hj
          rw [dif_pos hj, dif_pos hj']
          have heq_set : (⟨insert k (s.1.erase j), by
              have hk' : k ∉ s.1.erase j := fun h => hk (Finset.mem_of_mem_erase h)
              rw [Finset.card_insert_of_notMem hk', Finset.card_erase_of_mem hj, s.2]; omega⟩ :
              CechIdx m (n + 1)) =
              ⟨(insert k s.1).erase j, by
                rw [Finset.card_erase_of_mem hj', Finset.card_insert_of_notMem hk, s.2]; omega⟩ := by
            apply Subtype.ext; ext u; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨Ne.symm hjk, Or.inl rfl⟩
              · exact ⟨h1, Or.inr h2⟩
            · rintro ⟨h1, rfl | h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2⟩
          rw [heq_set, smul_smul, smul_smul, smul_smul, smul_smul, ← neg_smul]
          congr 1
          have hsign : (-1 : R) ^ (posIn s.1 j + posIn (insert k (s.1.erase j)) k) =
              -((-1 : R) ^ posIn (insert k s.1) k * (-1 : R) ^ posIn (insert k s.1) j) := by
            rw [← pow_add]
            rcases lt_or_gt_of_ne hjk with hlt | hgt
            · have hp1 : posIn (insert k s.1) j = posIn s.1 j := posIn_insert_of_gt hk hlt
              have hp2 : posIn (insert k (s.1.erase j)) k + 1 = posIn (insert k s.1) k := by
                rw [posIn_insert_self, posIn_insert_self]; exact posIn_erase_of_lt hj hlt
              rw [hp1, ← hp2]
              have : posIn (insert k (s.1.erase j)) k + 1 + posIn s.1 j =
                  (posIn s.1 j + posIn (insert k (s.1.erase j)) k) + 1 := by omega
              rw [this, pow_succ]; ring
            · have hp1 : posIn (insert k s.1) j = posIn s.1 j + 1 := posIn_insert_of_lt hk hgt
              have hp2 : posIn (insert k (s.1.erase j)) k = posIn (insert k s.1) k := by
                rw [posIn_insert_self, posIn_insert_self]; exact posIn_erase_of_gt hgt
              rw [hp1, ← hp2]
              have : posIn (insert k (s.1.erase j)) k + (posIn s.1 j + 1) =
                  (posIn s.1 j + posIn (insert k (s.1.erase j)) k) + 1 := by omega
              rw [this, pow_succ]; ring
          rw [hsign]; ring
        · have hj' : j ∉ insert k s.1 := fun h => hj (hmem_iff.mp h)
          rw [dif_neg hj, dif_neg hj', smul_zero, smul_zero, neg_zero]
      rw [hsum_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact htk
    · simp [hk]
  rw [Finset.sum_congr rfl (fun k _ => h2 k), ← Finset.sum_add_distrib, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s.1 <;> simp [hj]

lemma cechDiff_zero_eq_zero_of_unit {N : Type} [AddCommGroup N] [Module R N] {m : ℕ}
    (f : Fin m → R) (g : R) (hg : g ∈ Ideal.span (Set.range f))
    (hunit : IsUnit (algebraMap R (Module.End R N) g))
    (η : CechCochain R f N 0) (hη : cechDiff R f N 0 η = 0) :
    η = 0 := by
  let s0 : CechIdx m 0 := ⟨∅, rfl⟩
  have huniq : ∀ s : CechIdx m 0, s = s0 := fun s => Subtype.ext (Finset.card_eq_zero.mp s.2)
  have hrep : ∃ x : N, η s0 = LocalizedModule.mk x (1 : Submonoid.powers (prodSub f s0.1)) := by
    generalize η s0 = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      refine ⟨x, ?_⟩
      congr 1; apply Subtype.ext
      rcases eq_powMem_of_mem u with ⟨k, rfl⟩
      simp [powMem, s0, prodSub]
  rcases hrep with ⟨x, hx⟩
  have hkill : ∀ j : Fin m, ∃ k : ℕ, f j ^ k • x = 0 := by
    intro j
    have hj := congrFun hη ⟨{j}, Finset.card_singleton j⟩
    change (∑ l : Fin m, if hl : l ∈ ({j} : Finset (Fin m)) then
        ((-1 : R) ^ posIn {j} l) • cechLocMap f hl (η ⟨({j} : Finset (Fin m)).erase l, _⟩)
      else 0) = 0 at hj
    rw [Finset.sum_eq_single j] at hj
    · have hmem : j ∈ ({j} : Finset (Fin m)) := Finset.mem_singleton_self j
      rw [dif_pos hmem] at hj
      have hp0 : posIn ({j} : Finset (Fin m)) j = 0 := by simp [posIn]
      have her : (({j} : Finset (Fin m)).erase j) = s0.1 := by simp [s0]
      rw [hp0, pow_zero, one_smul, cechIdx_eval_eq f η ⟨({j} : Finset (Fin m)).erase j, _⟩ s0 her,
        hx, ← powMem_zero, locEquivOfEq_mk, powMem_zero, cechLocMap_mk_one,
        ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hj
      rcases hj with ⟨u, hu⟩
      rcases eq_powMem_of_mem u with ⟨k, rfl⟩
      change (prodSub f {j} ^ k) • (1 : R) • x = (prodSub f {j} ^ k) • (1 : R) • 0 at hu
      simp only [prodSub, Finset.prod_singleton, one_smul, smul_zero] at hu
      exact ⟨k, hu⟩
    · intro l _ hlj; simp [hlj]
    · intro h'; exact (h' (Finset.mem_univ j)).elim
  choose ks hks using hkill
  let K := Finset.univ.sup ks
  have hK : ∀ j : Fin m, f j ^ K • x = 0 := by
    intro j
    have hle : ks j ≤ K := Finset.le_sup (Finset.mem_univ j)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hks j, smul_zero]
  have hrad : g ∈ Ideal.radical (Ideal.span (Set.range (fun j : Fin m => f j ^ K))) := by
    have hle : Ideal.span (Set.range f) ≤
        Ideal.radical (Ideal.span (Set.range (fun j : Fin m => f j ^ K))) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨K, Ideal.subset_span ⟨j, rfl⟩⟩
    exact hle hg
  rcases hrad with ⟨E, hE⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hE
  rcases hE with ⟨c, hc⟩
  have hgx : g ^ E • x = 0 := by
    rw [← hc, Finset.sum_smul]
    exact Finset.sum_eq_zero fun j _ => by rw [mul_smul, hK j, smul_zero]
  have hx0 : x = 0 := by
    have huE : IsUnit (algebraMap R (Module.End R N) (g ^ E)) := by
      rw [map_pow]; exact hunit.pow E
    have h1 := isUnit_end_inv_left huE x
    rw [hgx, map_zero] at h1
    exact h1.symm
  funext s
  rw [huniq s, hx, hx0, LocalizedModule.zero_mk]
  rfl

lemma cechDiff_exact_of_unit {N : Type} [AddCommGroup N] [Module R N] {m n : ℕ}
    (f : Fin m → R) (g : R) (hg : g ∈ Ideal.span (Set.range f))
    (hunit : IsUnit (algebraMap R (Module.End R N) g))
    (η : CechCochain R f N (n + 1)) (hη : cechDiff R f N (n + 1) η = 0) :
    η ∈ LinearMap.range (cechDiff R f N n) := by
  classical
  have hrep : ∀ s : CechIdx m (n + 1), ∃ (x : N) (k : ℕ),
      η s = LocalizedModule.mk x (powMem (prodSub f s.1) k) := by
    intro s
    generalize η s = z
    induction z using LocalizedModule.induction_on with
    | h x u => rcases eq_powMem_of_mem u with ⟨k, rfl⟩; exact ⟨x, k, rfl⟩
  choose x0 k0 hx0 using hrep
  let K : ℕ := Finset.univ.sup k0
  let x1 : CechIdx m (n + 1) → N := fun s => prodSub f s.1 ^ (K - k0 s) • x0 s
  have hx1 : ∀ s : CechIdx m (n + 1),
      η s = LocalizedModule.mk (x1 s) (powMem (prodSub f s.1) K) := by
    intro s
    rw [hx0 s, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, powMem, Submonoid.smul_def, x1, smul_smul, ← pow_add]
    have hle : k0 s ≤ K := Finset.le_sup (Finset.mem_univ s)
    rw [Nat.add_sub_cancel' hle]
  have hkill : ∀ t : CechIdx m (n + 2), ∃ l : ℕ,
      prodSub f t.1 ^ l •
        (∑ j : Fin m, if hj : j ∈ t.1 then
          ((-1 : R) ^ posIn t.1 j) • f j ^ K •
            x1 ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
        else 0) = 0 := by
    intro t
    have ht := congrFun hη t
    change (∑ j : Fin m, if hj : j ∈ t.1 then
        ((-1 : R) ^ posIn t.1 j) • cechLocMap f hj
          (η ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩)
      else 0) = 0 at ht
    have hterm : ∀ j : Fin m,
        (if hj : j ∈ t.1 then
          ((-1 : R) ^ posIn t.1 j) • cechLocMap f hj
            (η ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩)
        else 0) =
        LocalizedModule.mk
          (if hj : j ∈ t.1 then
            ((-1 : R) ^ posIn t.1 j) • f j ^ K •
              x1 ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
          else 0)
          (powMem (prodSub f t.1) K) := by
      intro j
      by_cases hj : j ∈ t.1
      · rw [dif_pos hj, dif_pos hj, hx1, cechLocMap_mk, LocalizedModule.smul'_mk]
      · rw [dif_neg hj, dif_neg hj, LocalizedModule.zero_mk]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), sum_localizedModule_mk,
      ← LocalizedModule.zero_mk (powMem (prodSub f t.1) K), LocalizedModule.mk_eq] at ht
    rcases ht with ⟨u, hu⟩
    rcases eq_powMem_of_mem u with ⟨l, rfl⟩
    simp only [powMem, Submonoid.smul_def, smul_zero] at hu
    exact ⟨l + K, by rw [pow_add, mul_smul]; exact hu⟩
  choose l0 hl0 using hkill
  let L : ℕ := Finset.univ.sup l0
  let K' : ℕ := K + L
  let x' : CechIdx m (n + 1) → N := fun s => prodSub f s.1 ^ L • x1 s
  have hx' : ∀ s : CechIdx m (n + 1),
      η s = LocalizedModule.mk (x' s) (powMem (prodSub f s.1) K') := by
    intro s
    rw [hx1 s, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, powMem, Submonoid.smul_def, x', K', pow_add, smul_smul]
  have hcocycle : ∀ t : CechIdx m (n + 2),
      ∑ j : Fin m, (if hj : j ∈ t.1 then
        ((-1 : R) ^ posIn t.1 j) • f j ^ K' •
          x' ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
      else 0) = 0 := by
    intro t
    have hterm : ∀ j : Fin m,
        (if hj : j ∈ t.1 then
          ((-1 : R) ^ posIn t.1 j) • f j ^ K' •
            x' ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
        else 0) =
        prodSub f t.1 ^ L •
          (if hj : j ∈ t.1 then
            ((-1 : R) ^ posIn t.1 j) • f j ^ K •
              x1 ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
          else 0) := by
      intro j
      by_cases hj : j ∈ t.1
      · rw [dif_pos hj, dif_pos hj]
        simp only [x', K', smul_smul]
        congr 1
        have hprod : prodSub f t.1 = f j * prodSub f (t.1.erase j) :=
          (Finset.mul_prod_erase t.1 f hj).symm
        rw [hprod, pow_add, mul_pow]; ring
      · rw [dif_neg hj, dif_neg hj, smul_zero]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.smul_sum]
    have hle : l0 t ≤ L := Finset.le_sup (Finset.mem_univ t)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hl0 t, smul_zero]
  have hrad : g ∈ Ideal.radical (Ideal.span (Set.range (fun j : Fin m => f j ^ K'))) := by
    have hle : Ideal.span (Set.range f) ≤
        Ideal.radical (Ideal.span (Set.range (fun j : Fin m => f j ^ K'))) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨K', Ideal.subset_span ⟨j, rfl⟩⟩
    exact hle hg
  rcases hrad with ⟨E, hE⟩
  rw [Ideal.mem_span_range_iff_exists_fun] at hE
  rcases hE with ⟨c, hc⟩
  have hkh := koszul_homotopy (fun j => f j ^ K') c x' hcocycle
  dsimp only at hkh
  have huE : IsUnit (algebraMap R (Module.End R N) (g ^ E)) := by
    rw [map_pow]; exact hunit.pow E
  let uinv : Module.End R N := (huE.unit⁻¹ : (Module.End R N)ˣ).val
  let y : CechIdx m n → N := fun r =>
    uinv (∑ k : Fin m, if hk : k ∉ r.1 then
      ((-1 : R) ^ posIn (insert k r.1) k) • c k •
        x' ⟨insert k r.1, by rw [Finset.card_insert_of_notMem hk, r.2]⟩
    else 0)
  let θ : CechCochain R f N n := fun r =>
    LocalizedModule.mk (y r) (powMem (prodSub f r.1) K')
  refine ⟨θ, ?_⟩
  funext s
  rw [hx' s]
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj
        (LocalizedModule.mk (y ⟨s.1.erase j, _⟩) (powMem (prodSub f (s.1.erase j)) K'))
    else 0) = LocalizedModule.mk (x' s) (powMem (prodSub f s.1) K')
  have hterm : ∀ j : Fin m,
      (if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj
          (LocalizedModule.mk (y ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩)
            (powMem (prodSub f (s.1.erase j)) K'))
      else 0) =
      LocalizedModule.mk
        (if hj : j ∈ s.1 then
          ((-1 : R) ^ posIn s.1 j) • f j ^ K' •
            y ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
        else 0)
        (powMem (prodSub f s.1) K') := by
    intro j
    by_cases hj : j ∈ s.1
    · rw [dif_pos hj, dif_pos hj, cechLocMap_mk, LocalizedModule.smul'_mk]
    · rw [dif_neg hj, dif_neg hj, LocalizedModule.zero_mk]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), sum_localizedModule_mk]
  congr 1
  have hmove : (∑ j : Fin m, if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • f j ^ K' •
          y ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
      else 0) =
      uinv (∑ j : Fin m, if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • f j ^ K' •
          (∑ k : Fin m, if hk : k ∉ s.1.erase j then
            ((-1 : R) ^ posIn (insert k (s.1.erase j)) k) • c k •
              x' ⟨insert k (s.1.erase j), by
                rw [Finset.card_insert_of_notMem hk, Finset.card_erase_of_mem hj, s.2]; omega⟩
          else 0)
      else 0) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ s.1
    · rw [dif_pos hj, dif_pos hj]; simp only [y, map_smul]
    · rw [dif_neg hj, dif_neg hj, map_zero]
  rw [hmove, hkh s, hc]
  exact isUnit_end_inv_left huE (x' s)

/-! ### 1.7 Appending a redundant generator (`Fin.snoc f g`) via mapping cone -/

/-- Forward map `(M_g)_a →ₗ[R] M_{g * a}` built directly via `LocalizedModule.lift`. -/
noncomputable def locAwayCompTo (g a : R) :
    LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M) →ₗ[R]
    LocalizedModule (Submonoid.powers (g * a)) M :=
  have hga := IsLocalizedModule.Away.isUnit_algebraMap
    (LocalizedModule.mkLinearMap (Submonoid.powers (g * a)) M) (g * a)
  have hcomm : Commute
      (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) g)
      (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) a) :=
    (Commute.all g a).map (algebraMap R _)
  have hpair := hcomm.isUnit_mul_iff.mp (by rw [← map_mul]; exact hga)
  let fg : LocalizedModule (Submonoid.powers g) M →ₗ[R]
      LocalizedModule (Submonoid.powers (g * a)) M :=
    LocalizedModule.lift (Submonoid.powers g)
      (LocalizedModule.mkLinearMap (Submonoid.powers (g * a)) M)
      (fun ⟨_, n, hx⟩ => by subst hx; simpa only [map_pow] using hpair.1.pow n)
  LocalizedModule.lift (Submonoid.powers a) fg
    (fun ⟨_, n, hx⟩ => by subst hx; simpa only [map_pow] using hpair.2.pow n)

/-- Inverse map `M_{g * a} →ₗ[R] (M_g)_a` built directly via `LocalizedModule.lift`. -/
noncomputable def locAwayCompInv (g a : R) :
    LocalizedModule (Submonoid.powers (g * a)) M →ₗ[R]
    LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M) :=
  let N := LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M)
  have hu_a : IsUnit (algebraMap R (Module.End R N) a) :=
    IsLocalizedModule.Away.isUnit_algebraMap (LocalizedModule.mkLinearMap _ _) a
  have hu_g : IsUnit (algebraMap R (Module.End R N) g) := by
    have hg0 := IsLocalizedModule.Away.isUnit_algebraMap
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M) g
    let inv0 : Module.End R (LocalizedModule (Submonoid.powers g) M) :=
      (hg0.unit⁻¹ : (Module.End R _)ˣ).val
    let invG : N →ₗ[R] N :=
      (LocalizedModule.map (Submonoid.powers a) inv0).restrictScalars R
    refine ⟨⟨algebraMap R (Module.End R N) g, invG, ?_, ?_⟩, rfl⟩
    · ext z
      induction z using LocalizedModule.induction_on with
      | h y u =>
        rw [Module.End.mul_apply]
        change g • ((LocalizedModule.map (Submonoid.powers a) inv0) (LocalizedModule.mk y u)) =
          LocalizedModule.mk y u
        rw [LocalizedModule.map_mk, LocalizedModule.smul'_mk, isUnit_end_inv_right hg0 y]
    · ext z
      induction z using LocalizedModule.induction_on with
      | h y u =>
        rw [Module.End.mul_apply]
        change (LocalizedModule.map (Submonoid.powers a) inv0) (g • LocalizedModule.mk y u) =
          LocalizedModule.mk y u
        rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk, isUnit_end_inv_left hg0 y]
  LocalizedModule.lift (Submonoid.powers (g * a))
    ((LocalizedModule.mkLinearMap (Submonoid.powers a) _).comp
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M))
    (fun ⟨_, n, hx⟩ => by
      subst hx
      simpa only [map_pow, map_mul] using (hu_g.mul hu_a).pow n)

/-- Iterative localization isomorphism `(M_g)_a ≃ₗ[R] M_{g * a}`. -/
noncomputable def locAwayCompEquiv (g a : R) :
    LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M) ≃ₗ[R]
    LocalizedModule (Submonoid.powers (g * a)) M :=
  LinearEquiv.ofLinearMap (locAwayCompTo g a) (locAwayCompInv g a)
    (by
      ext z
      induction z using LocalizedModule.induction_on with
      | h x u =>
        rcases eq_powMem_of_mem u with ⟨n, rfl⟩
        change locAwayCompTo g a (locAwayCompInv g a
            (LocalizedModule.mk x (powMem (g * a) n))) =
          LocalizedModule.mk x (powMem (g * a) n)
        have hga := IsLocalizedModule.Away.isUnit_algebraMap
          (LocalizedModule.mkLinearMap (Submonoid.powers (g * a)) M) (g * a)
        have hu : IsUnit (algebraMap R (Module.End R
            (LocalizedModule (Submonoid.powers (g * a)) M)) ((g * a) ^ n)) := by
          rw [map_pow]; exact hga.pow n
        have hmul : (g * a) ^ n • locAwayCompTo g a (locAwayCompInv g a
              (LocalizedModule.mk x (powMem (g * a) n))) =
            (g * a) ^ n • LocalizedModule.mk x (powMem (g * a) n) := by
          rw [← map_smul, ← map_smul, LocalizedModule.smul'_mk]
          have hsimp : LocalizedModule.mk ((g * a) ^ n • x) (powMem (g * a) n) =
              LocalizedModule.mk x 1 := by
            rw [LocalizedModule.mk_eq]; exact ⟨1, by simp [powMem, Submonoid.smul_def]⟩
          rw [hsimp]
          have h1 : locAwayCompInv g a (LocalizedModule.mk x 1) =
              LocalizedModule.mk (LocalizedModule.mk x 1) 1 := by
            unfold locAwayCompInv; rw [LocalizedModule.lift_mk_one]; rfl
          have h2 : locAwayCompTo g a (LocalizedModule.mk (LocalizedModule.mk x 1) 1) =
              LocalizedModule.mk x 1 := by
            unfold locAwayCompTo; rw [LocalizedModule.lift_mk_one, LocalizedModule.lift_mk_one]; rfl
          rw [h1, h2]
        have hdone := congrArg (fun w => (hu.unit⁻¹ : (Module.End R _)ˣ).val w) hmul
        rw [isUnit_end_inv_left hu, isUnit_end_inv_left hu] at hdone
        exact hdone)
    (by
      ext z
      induction z using LocalizedModule.induction_on with
      | h y u =>
        rcases eq_powMem_of_mem u with ⟨na, rfl⟩
        induction y using LocalizedModule.induction_on with
        | h x v =>
          rcases eq_powMem_of_mem v with ⟨ng, rfl⟩
          change locAwayCompInv g a (locAwayCompTo g a
              (LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na))) =
            LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na)
          have hga := IsLocalizedModule.Away.isUnit_algebraMap
            (LocalizedModule.mkLinearMap (Submonoid.powers (g * a)) M) (g * a)
          have hcomm : Commute
              (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) g)
              (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) a) :=
            (Commute.all g a).map (algebraMap R _)
          have hpair := hcomm.isUnit_mul_iff.mp (by rw [← map_mul]; exact hga)
          have hN_a : IsUnit (algebraMap R (Module.End R
              (LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M))) a) :=
            IsLocalizedModule.Away.isUnit_algebraMap (LocalizedModule.mkLinearMap _ _) a
          have hN_g : IsUnit (algebraMap R (Module.End R
              (LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M))) g) := by
            have hg0 := IsLocalizedModule.Away.isUnit_algebraMap
              (LocalizedModule.mkLinearMap (Submonoid.powers g) M) g
            let inv0 : Module.End R (LocalizedModule (Submonoid.powers g) M) :=
              (hg0.unit⁻¹ : (Module.End R _)ˣ).val
            refine ⟨⟨algebraMap R _ g, (LocalizedModule.map (Submonoid.powers a) inv0).restrictScalars R,
              ?_, ?_⟩, rfl⟩
            · ext w; induction w using LocalizedModule.induction_on with
              | h y' u' =>
                rw [Module.End.mul_apply]
                change g • ((LocalizedModule.map (Submonoid.powers a) inv0) (LocalizedModule.mk y' u')) =
                  LocalizedModule.mk y' u'
                rw [LocalizedModule.map_mk, LocalizedModule.smul'_mk, isUnit_end_inv_right hg0 y']
            · ext w; induction w using LocalizedModule.induction_on with
              | h y' u' =>
                rw [Module.End.mul_apply]
                change (LocalizedModule.map (Submonoid.powers a) inv0) (g • LocalizedModule.mk y' u') =
                  LocalizedModule.mk y' u'
                rw [LocalizedModule.smul'_mk, LocalizedModule.map_mk, isUnit_end_inv_left hg0 y']
          have hN : IsUnit (algebraMap R (Module.End R
              (LocalizedModule (Submonoid.powers a) (LocalizedModule (Submonoid.powers g) M)))
              (g ^ ng * a ^ na)) := by
            rw [map_mul, map_pow, map_pow]
            exact (hN_g.pow ng).mul (hN_a.pow na)
          have hmul : (g ^ ng * a ^ na) • locAwayCompInv g a (locAwayCompTo g a
                (LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na))) =
              (g ^ ng * a ^ na) •
                LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na) := by
            rw [← map_smul, ← map_smul]
            have hsimp : (g ^ ng * a ^ na) •
                LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na) =
                LocalizedModule.mk (LocalizedModule.mk x 1) 1 := by
              rw [mul_smul, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
                LocalizedModule.smul'_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
              refine ⟨1, ?_⟩
              simp only [one_smul, powMem, Submonoid.smul_def, LocalizedModule.smul'_mk,
                LocalizedModule.mk_eq]
              exact ⟨1, by simp⟩
            rw [hsimp]
            have h1 : locAwayCompTo g a (LocalizedModule.mk (LocalizedModule.mk x 1) 1) =
                LocalizedModule.mk x 1 := by
              unfold locAwayCompTo; rw [LocalizedModule.lift_mk_one, LocalizedModule.lift_mk_one]; rfl
            have h2 : locAwayCompInv g a (LocalizedModule.mk x 1) =
                LocalizedModule.mk (LocalizedModule.mk x 1) 1 := by
              unfold locAwayCompInv; rw [LocalizedModule.lift_mk_one]; rfl
            rw [h1, h2]
          have hdone := congrArg (fun w => (hN.unit⁻¹ : (Module.End R _)ˣ).val w) hmul
          rw [isUnit_end_inv_left hN, isUnit_end_inv_left hN] at hdone
          exact hdone)

lemma locAwayCompEquiv_mk (g a : R) (x : M) (ng na : ℕ) :
    locAwayCompEquiv (M := M) g a
      (LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na)) =
      LocalizedModule.mk (a ^ ng • g ^ na • x) (powMem (g * a) (ng + na)) := by
  have hga := IsLocalizedModule.Away.isUnit_algebraMap
    (LocalizedModule.mkLinearMap (Submonoid.powers (g * a)) M) (g * a)
  have hcomm : Commute
      (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) g)
      (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M)) a) :=
    (Commute.all g a).map (algebraMap R _)
  have hpair := hcomm.isUnit_mul_iff.mp (by rw [← map_mul]; exact hga)
  have hu : IsUnit (algebraMap R (Module.End R (LocalizedModule (Submonoid.powers (g * a)) M))
      (g ^ ng * a ^ na)) := by
    rw [map_mul, map_pow, map_pow]
    exact (hpair.1.pow ng).mul (hpair.2.pow na)
  have hmul : (g ^ ng * a ^ na) • locAwayCompEquiv (M := M) g a
        (LocalizedModule.mk (LocalizedModule.mk x (powMem g ng)) (powMem a na)) =
      (g ^ ng * a ^ na) • LocalizedModule.mk (a ^ ng • g ^ na • x) (powMem (g * a) (ng + na)) := by
    rw [← map_smul, mul_smul, LocalizedModule.smul'_mk, LocalizedModule.smul'_mk,
      LocalizedModule.smul'_mk, LocalizedModule.smul'_mk]
    have hleft : LocalizedModule.mk (LocalizedModule.mk (g ^ ng • a ^ na • x) (powMem g ng))
        (powMem a na) = LocalizedModule.mk (LocalizedModule.mk x 1) 1 := by
      rw [LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, powMem, Submonoid.smul_def, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      exact ⟨1, by simp⟩
    have hcomp : locAwayCompEquiv (M := M) g a (LocalizedModule.mk (LocalizedModule.mk x 1) 1) =
        LocalizedModule.mk x 1 := by
      change locAwayCompTo g a (LocalizedModule.mk (LocalizedModule.mk x 1) 1) = _
      unfold locAwayCompTo
      rw [LocalizedModule.lift_mk_one, LocalizedModule.lift_mk_one]
      rfl
    rw [hleft, hcomp, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, powMem, Submonoid.smul_def, smul_smul]
    congr 1; rw [mul_pow, pow_add, pow_add]; ring
  have h1 := congrArg (fun z => (hu.unit⁻¹ : (Module.End R _)ˣ).val z) hmul
  rw [isUnit_end_inv_left hu, isUnit_end_inv_left hu] at h1
  exact h1

lemma prodSub_snoc_map {m : ℕ} (f : Fin m → R) (g : R) (s : Finset (Fin m)) :
    prodSub (Fin.snoc f g) (s.map Fin.castSuccEmb) = prodSub f s := by
  unfold prodSub
  rw [Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ => by simp [Fin.snoc_castSucc]

lemma prodSub_snoc_insert_last {m : ℕ} (f : Fin m → R) (g : R) (t : Finset (Fin m)) :
    prodSub (Fin.snoc f g) (insert (Fin.last m) (t.map Fin.castSuccEmb)) = g * prodSub f t := by
  have hnot : Fin.last m ∉ t.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact Fin.castSucc_ne_last x
  unfold prodSub
  rw [Finset.prod_insert hnot, Fin.snoc_last, Finset.prod_map]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by simp [Fin.snoc_castSucc]

/-- Forget subsets containing `Fin.last m`: `C^i(Fin.snoc f g; M) → C^i(f; M)`. -/
noncomputable def snocRestrictCochain {m : ℕ} (f : Fin m → R) (g : R) (i : ℕ) :
    CechCochain R (Fin.snoc f g) M i →ₗ[R] CechCochain R f M i where
  toFun η s :=
    locEquivOfEq (prodSub_snoc_map f g s.1)
      (η ⟨s.1.map Fin.castSuccEmb, by rw [Finset.card_map, s.2]⟩)
  map_add' _ _ := by funext s; simp
  map_smul' _ _ := by funext s; simp

lemma snocRestrictCochain_comm {m : ℕ} (f : Fin m → R) (g : R) (i : ℕ)
    (η : CechCochain R (Fin.snoc f g) M i) :
    cechDiff R f M i (snocRestrictCochain f g i η) =
      snocRestrictCochain f g (i + 1) (cechDiff R (Fin.snoc f g) M i η) := by
  funext s
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj
        (locEquivOfEq (prodSub_snoc_map f g (s.1.erase j))
          (η ⟨(s.1.erase j).map Fin.castSuccEmb, _⟩))
    else 0) =
    locEquivOfEq (prodSub_snoc_map f g s.1)
      (∑ k : Fin (m + 1), if hk : k ∈ s.1.map Fin.castSuccEmb then
        ((-1 : R) ^ posIn (s.1.map Fin.castSuccEmb) k) •
          cechLocMap (Fin.snoc f g) hk (η ⟨(s.1.map Fin.castSuccEmb).erase k, _⟩)
      else 0)
  rw [map_sum, Fin.sum_univ_castSucc]
  have hlast : Fin.last m ∉ s.1.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact Fin.castSucc_ne_last x
  rw [dif_neg hlast, map_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmem : j.castSucc ∈ s.1.map Fin.castSuccEmb ↔ j ∈ s.1 := by simp [Finset.mem_map]
  by_cases hj : j ∈ s.1
  · have hcj : j.castSucc ∈ s.1.map Fin.castSuccEmb := hmem.mpr hj
    rw [dif_pos hj, dif_pos hcj, map_smul]
    have hpos : posIn (s.1.map Fin.castSuccEmb) j.castSucc = posIn s.1 j := by
      unfold posIn
      refine Finset.card_bij (fun x hx => ⟨x.1, by
          rcases Finset.mem_map.mp (Finset.mem_filter.mp hx).1 with ⟨a, _, rfl⟩; exact a.2⟩)
        ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨hxm, hxl⟩
        rcases Finset.mem_map.mp hxm with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨ha, hxl⟩
      · intro x₁ _ x₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro a ha
        rcases Finset.mem_filter.mp ha with ⟨has, hal⟩
        exact ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ has, hal⟩, Fin.ext rfl⟩
    rw [hpos]
    congr 1
    have her : (s.1.erase j).map Fin.castSuccEmb = (s.1.map Fin.castSuccEmb).erase j.castSucc := by
      ext x
      simp only [Finset.mem_map, Finset.mem_erase, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨a, ⟨haj, has⟩, rfl⟩
        exact ⟨fun h => haj (Fin.castSucc_injective m h), ⟨a, has, rfl⟩⟩
      · rintro ⟨hxne, ⟨a, has, rfl⟩⟩
        exact ⟨a, ⟨fun h => hxne (congrArg Fin.castSucc h), has⟩, rfl⟩
    rw [cechIdx_eval_eq (Fin.snoc f g) η ⟨(s.1.erase j).map Fin.castSuccEmb, by
          rw [Finset.card_map, Finset.card_erase_of_mem hj, s.2]; omega⟩
        ⟨(s.1.map Fin.castSuccEmb).erase j.castSucc, by
          rw [Finset.card_erase_of_mem hcj, Finset.card_map, s.2]; omega⟩ her,
      locEquivOfEq_trans]
    generalize η ⟨(s.1.map Fin.castSuccEmb).erase j.castSucc, _⟩ = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      rw [locEquivOfEq_mk, cechLocMap_mk, cechLocMap_mk, locEquivOfEq_mk, Fin.snoc_castSucc]
  · have hcj : j.castSucc ∉ s.1.map Fin.castSuccEmb := fun h => hj (hmem.mp h)
    rw [dif_neg hj, dif_neg hcj, map_zero]

/-- Extract the `Fin.last m`-component `C^{n+1}(Fin.snoc f g; M) → C^n(f; M_g)`. -/
noncomputable def snocLastCochain {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ) :
    CechCochain R (Fin.snoc f g) M (n + 1) →ₗ[R]
    CechCochain R f (LocalizedModule (Submonoid.powers g) M) n where
  toFun η t :=
    (locAwayCompEquiv g (prodSub f t.1)).symm
      (locEquivOfEq (prodSub_snoc_insert_last f g t.1)
        (η ⟨insert (Fin.last m) (t.1.map Fin.castSuccEmb), by
          have hnot : Fin.last m ∉ t.1.map Fin.castSuccEmb := by
            simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
            intro x _; exact Fin.castSucc_ne_last x
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map, t.2]⟩))
  map_add' _ _ := by funext t; simp
  map_smul' _ _ := by funext t; simp

/-- Canonical localization map `C^i(f; M) → C^i(f; M_g)` induced by `M → M_g`. -/
noncomputable def cechBaseChangeG {m : ℕ} (f : Fin m → R) (g : R) (i : ℕ) :
    CechCochain R f M i →ₗ[R] CechCochain R f (LocalizedModule (Submonoid.powers g) M) i where
  toFun η t :=
    (LocalizedModule.map (Submonoid.powers (prodSub f t.1))
      (LocalizedModule.mkLinearMap (Submonoid.powers g) M)).restrictScalars R (η t)
  map_add' _ _ := by funext t; simp
  map_smul' _ _ := by funext t; simp

lemma cechBaseChangeG_comm {m : ℕ} (f : Fin m → R) (g : R) (i : ℕ) (η : CechCochain R f M i) :
    cechDiff R f (LocalizedModule (Submonoid.powers g) M) i (cechBaseChangeG f g i η) =
      cechBaseChangeG f g (i + 1) (cechDiff R f M i η) := by
  funext s
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj
        ((LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M)).restrictScalars R
          (η ⟨s.1.erase j, _⟩))
    else 0) =
    (LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M)).restrictScalars R
      (∑ j : Fin m, if hj : j ∈ s.1 then
        ((-1 : R) ^ posIn s.1 j) • cechLocMap f hj (η ⟨s.1.erase j, _⟩)
      else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s.1
  · rw [dif_pos hj, dif_pos hj, map_smul]
    congr 1
    generalize η ⟨s.1.erase j, _⟩ = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      change cechLocMap f hj (LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M) _) =
        LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M) (cechLocMap f hj _)
      rw [LocalizedModule.map_mk, cechLocMap_mk, cechLocMap_mk, LocalizedModule.map_mk, map_smul]
  · rw [dif_neg hj, dif_neg hj, map_zero]

/-- Preimage of a subset of `Fin (m + 1)` along `Fin.castSucc`. -/
noncomputable def preimageCastSucc {m : ℕ} (s : Finset (Fin (m + 1))) : Finset (Fin m) :=
  s.preimage Fin.castSucc (Set.injOn_of_injective (Fin.castSucc_injective m))

/-- Extract the `Fin m` index obtained by removing `Fin.last m` from `s`. -/
noncomputable def snocEraseIdx {m n : ℕ} (s : CechIdx (m + 1) (n + 1))
    (hlast : Fin.last m ∈ s.1) : CechIdx m n :=
  ⟨preimageCastSucc (s.1.erase (Fin.last m)), by
    have ht_map : (preimageCastSucc (s.1.erase (Fin.last m))).map Fin.castSuccEmb =
        s.1.erase (Fin.last m) := by
      ext x
      simp only [Finset.mem_map, preimageCastSucc, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hne : x ≠ Fin.last m := (Finset.mem_erase.mp hx).1
        refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
        simpa [Fin.castSucc_castPred] using hx
    have h1 : (preimageCastSucc (s.1.erase (Fin.last m))).card = (s.1.erase (Fin.last m)).card :=
      (Finset.card_map Fin.castSuccEmb).symm.trans (congrArg Finset.card ht_map)
    rw [h1, Finset.card_erase_of_mem hlast, s.2]; omega⟩

lemma snocEraseIdx_map {m n : ℕ} (s : CechIdx (m + 1) (n + 1)) (hlast : Fin.last m ∈ s.1) :
    insert (Fin.last m) ((snocEraseIdx s hlast).1.map Fin.castSuccEmb) = s.1 := by
  have ht_map : (snocEraseIdx s hlast).1.map Fin.castSuccEmb = s.1.erase (Fin.last m) := by
    ext x
    simp only [snocEraseIdx, Finset.mem_map, preimageCastSucc, Finset.mem_preimage,
      Fin.castSuccEmb_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx
      have hne : x ≠ Fin.last m := (Finset.mem_erase.mp hx).1
      refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
      simpa [Fin.castSucc_castPred] using hx
  rw [ht_map, Finset.insert_erase hlast]

lemma prodSub_snocEraseIdx {m n : ℕ} (f : Fin m → R) (g : R)
    (s : CechIdx (m + 1) (n + 1)) (hlast : Fin.last m ∈ s.1) :
    g * prodSub f (snocEraseIdx s hlast).1 = prodSub (Fin.snoc f g) s.1 := by
  rw [← prodSub_snoc_insert_last f g (snocEraseIdx s hlast).1, snocEraseIdx_map s hlast]

/-- Extract the `Fin m` index when `Fin.last m ∉ s`. -/
noncomputable def snocPreimageIdx {m n : ℕ} (s : CechIdx (m + 1) (n + 1))
    (hlast : Fin.last m ∉ s.1) : CechIdx m (n + 1) :=
  ⟨preimageCastSucc s.1, by
    have ht_map : (preimageCastSucc s.1).map Fin.castSuccEmb = s.1 := by
      ext x
      simp only [Finset.mem_map, preimageCastSucc, Finset.mem_preimage, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        have hne : x ≠ Fin.last m := fun h => hlast (h ▸ hx)
        refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
        simpa [Fin.castSucc_castPred] using hx
    have h1 : (preimageCastSucc s.1).card = s.1.card :=
      (Finset.card_map Fin.castSuccEmb).symm.trans (congrArg Finset.card ht_map)
    rw [h1, s.2]⟩

lemma snocPreimageIdx_map {m n : ℕ} (s : CechIdx (m + 1) (n + 1)) (hlast : Fin.last m ∉ s.1) :
    (snocPreimageIdx s hlast).1.map Fin.castSuccEmb = s.1 := by
  ext x
  simp only [snocPreimageIdx, Finset.mem_map, preimageCastSucc, Finset.mem_preimage,
    Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx
    have hne : x ≠ Fin.last m := fun h => hlast (h ▸ hx)
    refine ⟨x.castPred hne, ?_, Fin.castSucc_castPred x hne⟩
    simpa [Fin.castSucc_castPred] using hx

lemma prodSub_snocPreimageIdx {m n : ℕ} (f : Fin m → R) (g : R)
    (s : CechIdx (m + 1) (n + 1)) (hlast : Fin.last m ∉ s.1) :
    prodSub f (snocPreimageIdx s hlast).1 = prodSub (Fin.snoc f g) s.1 := by
  rw [← prodSub_snoc_map f g (snocPreimageIdx s hlast).1, snocPreimageIdx_map s hlast]

/-- Reconstruct a cochain in `C^{n+1}(Fin.snoc f g; M)` from `(α, β)`. -/
noncomputable def snocBuildCochain {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (α : CechCochain R f M (n + 1))
    (β : CechCochain R f (LocalizedModule (Submonoid.powers g) M) n) :
    CechCochain R (Fin.snoc f g) M (n + 1) := fun s =>
  if hlast : Fin.last m ∈ s.1 then
    locEquivOfEq (prodSub_snocEraseIdx f g s hlast)
      (locAwayCompEquiv g (prodSub f (snocEraseIdx s hlast).1) (β (snocEraseIdx s hlast)))
  else
    locEquivOfEq (prodSub_snocPreimageIdx f g s hlast) (α (snocPreimageIdx s hlast))

lemma locEquivOfEq_cechIdx_target {m i : ℕ} (f : Fin m → R) (α : CechCochain R f M i)
    {t₁ t₂ : CechIdx m i} (h : t₁.1 = t₂.1) {c : R}
    (h₁ : prodSub f t₁.1 = c) (h₂ : prodSub f t₂.1 = c) :
    locEquivOfEq h₁ (α t₁) = locEquivOfEq h₂ (α t₂) := by
  have ht : t₁ = t₂ := Subtype.ext h
  subst ht; rfl

lemma snocBuildCochain_of_not_mem {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (α : CechCochain R f M (n + 1))
    (β : CechCochain R f (LocalizedModule (Submonoid.powers g) M) n)
    (s : CechIdx (m + 1) (n + 1)) (t : CechIdx m (n + 1))
    (hts : t.1.map Fin.castSuccEmb = s.1) :
    snocBuildCochain f g n α β s =
      locEquivOfEq (by rw [← prodSub_snoc_map f g t.1, hts]) (α t) := by
  have hlast : Fin.last m ∉ s.1 := by
    rw [← hts]
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact Fin.castSucc_ne_last x
  dsimp only [snocBuildCochain]
  rw [dif_neg hlast]
  have hpre : (snocPreimageIdx s hlast).1 = t.1 := by
    change preimageCastSucc s.1 = t.1
    rw [← hts]; ext x; simp [preimageCastSucc, Finset.mem_preimage, Finset.mem_map]
  exact locEquivOfEq_cechIdx_target f α hpre _ _

lemma snocBuildCochain_of_mem {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (α : CechCochain R f M (n + 1))
    (β : CechCochain R f (LocalizedModule (Submonoid.powers g) M) n)
    (s : CechIdx (m + 1) (n + 1)) (t : CechIdx m n)
    (hts : insert (Fin.last m) (t.1.map Fin.castSuccEmb) = s.1) :
    snocBuildCochain f g n α β s =
      locEquivOfEq (by rw [← prodSub_snoc_insert_last f g t.1, hts])
        (locAwayCompEquiv g (prodSub f t.1) (β t)) := by
  have hlast : Fin.last m ∈ s.1 := by rw [← hts]; exact Finset.mem_insert_self _ _
  have hnot : Fin.last m ∉ t.1.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact Fin.castSucc_ne_last x
  dsimp only [snocBuildCochain]
  rw [dif_pos hlast]
  have hidx : snocEraseIdx s hlast = t := by
    apply Subtype.ext
    change preimageCastSucc (s.1.erase (Fin.last m)) = t.1
    rw [← hts, Finset.erase_insert hnot]
    ext x; simp [preimageCastSucc, Finset.mem_preimage, Finset.mem_map]
  have hstep : ∀ (t₁ : CechIdx m n) (h₁ : g * prodSub f t₁.1 = prodSub (Fin.snoc f g) s.1),
      t₁ = t →
      locEquivOfEq h₁ (locAwayCompEquiv g (prodSub f t₁.1) (β t₁)) =
        locEquivOfEq (by rw [← prodSub_snoc_insert_last f g t.1, hts])
          (locAwayCompEquiv g (prodSub f t.1) (β t)) := by
    rintro _ h₁ rfl; rfl
  exact hstep (snocEraseIdx s hlast) (prodSub_snocEraseIdx f g s hlast) hidx

lemma snocRestrict_snocBuild {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (α : CechCochain R f M (n + 1))
    (β : CechCochain R f (LocalizedModule (Submonoid.powers g) M) n) :
    snocRestrictCochain f g (n + 1) (snocBuildCochain f g n α β) = α := by
  funext s
  dsimp only [snocRestrictCochain, LinearMap.coe_mk, AddHom.coe_mk]
  rw [snocBuildCochain_of_not_mem f g n α β _ s rfl, locEquivOfEq_trans, locEquivOfEq_self]

lemma snocLast_snocBuild {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (α : CechCochain R f M (n + 1))
    (β : CechCochain R f (LocalizedModule (Submonoid.powers g) M) n) :
    snocLastCochain f g n (snocBuildCochain f g n α β) = β := by
  funext t
  dsimp only [snocLastCochain, LinearMap.coe_mk, AddHom.coe_mk]
  rw [snocBuildCochain_of_mem f g n α β _ t rfl, locEquivOfEq_trans, locEquivOfEq_self,
    LinearEquiv.symm_apply_apply]

lemma snocBuild_eq_of_parts {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (η : CechCochain R (Fin.snoc f g) M (n + 1)) :
    snocBuildCochain f g n (snocRestrictCochain f g (n + 1) η) (snocLastCochain f g n η) = η := by
  funext s
  dsimp only [snocBuildCochain, snocRestrictCochain, snocLastCochain, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hlast : Fin.last m ∈ s.1
  · rw [dif_pos hlast, LinearEquiv.apply_symm_apply, locEquivOfEq_trans]
    have hs_eq : insert (Fin.last m) ((snocEraseIdx s hlast).1.map Fin.castSuccEmb) = s.1 :=
      snocEraseIdx_map s hlast
    have hcard : (insert (Fin.last m) ((snocEraseIdx s hlast).1.map Fin.castSuccEmb)).card = n + 1 := by
      rw [hs_eq, s.2]
    rw [cechIdx_eval_eq (Fin.snoc f g) η
        ⟨insert (Fin.last m) ((snocEraseIdx s hlast).1.map Fin.castSuccEmb), hcard⟩ s hs_eq,
      locEquivOfEq_trans, locEquivOfEq_self]
  · rw [dif_neg hlast, locEquivOfEq_trans]
    have hs_eq : (snocPreimageIdx s hlast).1.map Fin.castSuccEmb = s.1 :=
      snocPreimageIdx_map s hlast
    have hcard : ((snocPreimageIdx s hlast).1.map Fin.castSuccEmb).card = n + 1 := by
      rw [hs_eq, s.2]
    rw [cechIdx_eval_eq (Fin.snoc f g) η
        ⟨(snocPreimageIdx s hlast).1.map Fin.castSuccEmb, hcard⟩ s hs_eq,
      locEquivOfEq_trans, locEquivOfEq_self]

lemma snocLast_cechDiff_zero {m : ℕ} (f : Fin m → R) (g : R)
    (η : CechCochain R (Fin.snoc f g) M 0) :
    snocLastCochain f g 0 (cechDiff R (Fin.snoc f g) M 0 η) =
      cechBaseChangeG f g 0 (snocRestrictCochain f g 0 η) := by
  funext t
  have ht0 : t.1 = ∅ := Finset.card_eq_zero.mp t.2
  have ht_eq : t = ⟨∅, rfl⟩ := Subtype.ext ht0
  subst ht_eq
  dsimp only [snocLastCochain, cechBaseChangeG, snocRestrictCochain, LinearMap.coe_mk,
    AddHom.coe_mk]
  apply (locAwayCompEquiv g (prodSub f ∅)).injective
  rw [LinearEquiv.apply_symm_apply]
  let s : Finset (Fin (m + 1)) := insert (Fin.last m) ((∅ : Finset (Fin m)).map Fin.castSuccEmb)
  have hs_sing : s = {Fin.last m} := by simp [s]
  change locEquivOfEq (prodSub_snoc_insert_last f g ∅)
      (∑ j : Fin (m + 1), if hj : j ∈ s then
        ((-1 : R) ^ posIn s j) • cechLocMap (Fin.snoc f g) hj (η ⟨s.erase j, _⟩)
      else 0) = _
  rw [Finset.sum_eq_single (Fin.last m)]
  · have hmem : Fin.last m ∈ s := Finset.mem_insert_self _ _
    rw [dif_pos hmem]
    have hp0 : posIn s (Fin.last m) = 0 := by simp [posIn, hs_sing]
    rw [hp0, pow_zero, one_smul]
    have her : s.erase (Fin.last m) = (∅ : Finset (Fin m)).map Fin.castSuccEmb := by
      simp [s]
    rw [cechIdx_eval_eq (Fin.snoc f g) η ⟨s.erase (Fin.last m), _⟩
        ⟨(∅ : Finset (Fin m)).map Fin.castSuccEmb, by simp⟩ her]
    generalize η ⟨(∅ : Finset (Fin m)).map Fin.castSuccEmb, by simp⟩ = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      rcases eq_powMem_of_mem u with ⟨k, rfl⟩
      rw [locEquivOfEq_mk, cechLocMap_mk, locEquivOfEq_mk, locEquivOfEq_mk]
      change LocalizedModule.mk _ (powMem (g * prodSub f ∅) k) =
        locAwayCompEquiv g (prodSub f ∅)
          (LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M)
            (LocalizedModule.mk x (powMem (prodSub f ∅) k)))
      rw [LocalizedModule.map_mk]
      change LocalizedModule.mk _ _ =
        locAwayCompEquiv g (prodSub f ∅)
          (LocalizedModule.mk (LocalizedModule.mk x 1) (powMem (prodSub f ∅) k))
      rw [← powMem_zero g, locAwayCompEquiv_mk]
      simp [Fin.snoc_last]
  · intro j _ hj
    have hnot : j ∉ s := by rw [hs_sing]; simpa using hj
    rw [dif_neg hnot]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma snocLast_cechDiff_succ {m : ℕ} (f : Fin m → R) (g : R) (n : ℕ)
    (η : CechCochain R (Fin.snoc f g) M (n + 1)) :
    snocLastCochain f g (n + 1) (cechDiff R (Fin.snoc f g) M (n + 1) η) =
      ((-1 : R) ^ (n + 1)) • cechBaseChangeG f g (n + 1) (snocRestrictCochain f g (n + 1) η) +
      cechDiff R f (LocalizedModule (Submonoid.powers g) M) n (snocLastCochain f g n η) := by
  funext t
  dsimp only [snocLastCochain, cechBaseChangeG, snocRestrictCochain, Pi.add_apply, Pi.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  apply (locAwayCompEquiv g (prodSub f t.1)).injective
  rw [LinearEquiv.apply_symm_apply, map_add, map_smul]
  let s : Finset (Fin (m + 1)) := insert (Fin.last m) (t.1.map Fin.castSuccEmb)
  have hnot : Fin.last m ∉ t.1.map Fin.castSuccEmb := by
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro x _; exact Fin.castSucc_ne_last x
  have hlast_in : Fin.last m ∈ s := Finset.mem_insert_self _ _
  change locEquivOfEq (prodSub_snoc_insert_last f g t.1)
      (∑ k : Fin (m + 1), if hk : k ∈ s then
        ((-1 : R) ^ posIn s k) • cechLocMap (Fin.snoc f g) hk (η ⟨s.erase k, _⟩)
      else 0) = _
  conv_lhs => rw [map_sum, Fin.sum_univ_castSucc, add_comm]
  congr 1
  · rw [dif_pos hlast_in, map_smul]
    have hpos_last : posIn s (Fin.last m) = n + 1 := by
      unfold posIn s
      have hfilt : (insert (Fin.last m) (t.1.map Fin.castSuccEmb)).filter (· < Fin.last m) =
          t.1.map Fin.castSuccEmb := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨rfl | ⟨a, ha, rfl⟩, hlt⟩
          · exact (lt_irrefl _ hlt).elim
          · exact ⟨a, ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨Or.inr ⟨a, ha, rfl⟩, Fin.castSucc_lt_last a⟩
      rw [hfilt, Finset.card_map, t.2]
    conv_lhs => rw [hpos_last]
    congr 1
    have her : s.erase (Fin.last m) = t.1.map Fin.castSuccEmb := Finset.erase_insert hnot
    rw [cechIdx_eval_eq (Fin.snoc f g) η ⟨s.erase (Fin.last m), _⟩
        ⟨t.1.map Fin.castSuccEmb, by rw [Finset.card_map, t.2]⟩ her]
    generalize η ⟨t.1.map Fin.castSuccEmb, by rw [Finset.card_map, t.2]⟩ = z
    induction z using LocalizedModule.induction_on with
    | h x u =>
      rcases eq_powMem_of_mem u with ⟨k, rfl⟩
      rw [locEquivOfEq_mk, cechLocMap_mk, locEquivOfEq_mk, locEquivOfEq_mk]
      change LocalizedModule.mk _ _ =
        locAwayCompEquiv g (prodSub f t.1)
          (LocalizedModule.map _ (LocalizedModule.mkLinearMap _ M)
            (LocalizedModule.mk x (powMem (prodSub f t.1) k)))
      rw [LocalizedModule.map_mk]
      change LocalizedModule.mk _ _ =
        locAwayCompEquiv g (prodSub f t.1)
          (LocalizedModule.mk (LocalizedModule.mk x 1) (powMem (prodSub f t.1) k))
      rw [← powMem_zero g, locAwayCompEquiv_mk]
      simp [Fin.snoc_last]
  · change (∑ j : Fin m, locEquivOfEq (prodSub_snoc_insert_last f g t.1)
        (if hk : j.castSucc ∈ s then
          ((-1 : R) ^ posIn s j.castSucc) • cechLocMap (Fin.snoc f g) hk (η ⟨s.erase j.castSucc, _⟩)
        else 0)) =
      locAwayCompEquiv g (prodSub f t.1)
        (∑ j : Fin m, if hj : j ∈ t.1 then
          ((-1 : R) ^ posIn t.1 j) • cechLocMap f hj
            ((locAwayCompEquiv g (prodSub f (t.1.erase j))).symm
              (locEquivOfEq (prodSub_snoc_insert_last f g (t.1.erase j))
                (η ⟨insert (Fin.last m) ((t.1.erase j).map Fin.castSuccEmb), _⟩)))
        else 0)
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hmem : j.castSucc ∈ s ↔ j ∈ t.1 := by
      simp [s, Finset.mem_insert, Finset.mem_map, Fin.castSucc_ne_last]
    by_cases hj : j ∈ t.1
    · have hcj : j.castSucc ∈ s := hmem.mpr hj
      rw [dif_pos hcj, dif_pos hj, map_smul, map_smul]
      have hpos : posIn s j.castSucc = posIn t.1 j := by
        rw [posIn_insert_of_gt hnot (Fin.castSucc_lt_last j)]
        unfold posIn
        refine Finset.card_bij (fun x hx => ⟨x.1, by
            rcases Finset.mem_map.mp (Finset.mem_filter.mp hx).1 with ⟨a, _, rfl⟩; exact a.2⟩)
          ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_filter.mp hx with ⟨hxm, hxl⟩
          rcases Finset.mem_map.mp hxm with ⟨a, ha, rfl⟩
          exact Finset.mem_filter.mpr ⟨ha, hxl⟩
        · intro x₁ _ x₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro a ha
          rcases Finset.mem_filter.mp ha with ⟨has, hal⟩
          exact ⟨a.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ has, hal⟩, Fin.ext rfl⟩
      rw [hpos]
      congr 1
      have her : s.erase j.castSucc = insert (Fin.last m) ((t.1.erase j).map Fin.castSuccEmb) := by
        ext x
        simp only [s, Finset.mem_erase, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨hxne, rfl | ⟨a, ha, rfl⟩⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨a, ⟨fun h => hxne (congrArg Fin.castSucc h), ha⟩, rfl⟩
        · rintro (rfl | ⟨a, ⟨haj, ha⟩, rfl⟩)
          · exact ⟨(Fin.castSucc_ne_last j).symm, Or.inl rfl⟩
          · exact ⟨fun h => haj (Fin.castSucc_injective m h), Or.inr ⟨a, ha, rfl⟩⟩
      have hnot_er : Fin.last m ∉ (t.1.erase j).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        intro x _; exact Fin.castSucc_ne_last x
      have hcard_er : (insert (Fin.last m) ((t.1.erase j).map Fin.castSuccEmb)).card = n + 1 := by
        rw [Finset.card_insert_of_notMem hnot_er, Finset.card_map, Finset.card_erase_of_mem hj, t.2]
        omega
      rw [cechIdx_eval_eq (Fin.snoc f g) η ⟨s.erase j.castSucc, by
            rw [Finset.card_erase_of_mem hcj, Finset.card_insert_of_notMem hnot,
              Finset.card_map, t.2]; omega⟩
          ⟨insert (Fin.last m) ((t.1.erase j).map Fin.castSuccEmb), hcard_er⟩ her]
      generalize η ⟨insert (Fin.last m) ((t.1.erase j).map Fin.castSuccEmb), hcard_er⟩ = z
      induction z using LocalizedModule.induction_on with
      | h x u =>
        rcases eq_powMem_of_mem u with ⟨k, rfl⟩
        rw [locEquivOfEq_mk, cechLocMap_mk, locEquivOfEq_mk, locEquivOfEq_mk]
        have hsym : (locAwayCompEquiv g (prodSub f (t.1.erase j))).symm
            (LocalizedModule.mk x (powMem (g * prodSub f (t.1.erase j)) k)) =
            LocalizedModule.mk (LocalizedModule.mk x (powMem g k))
              (powMem (prodSub f (t.1.erase j)) k) := by
          apply (locAwayCompEquiv g (prodSub f (t.1.erase j))).injective
          rw [LinearEquiv.apply_symm_apply, locAwayCompEquiv_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, powMem, Submonoid.smul_def, smul_smul]
          congr 1; rw [pow_add, mul_pow]; ring
        rw [hsym, cechLocMap_mk, LocalizedModule.smul'_mk, locAwayCompEquiv_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [one_smul, powMem, Submonoid.smul_def, Fin.snoc_castSucc, smul_smul]
        congr 1
        have hprod : prodSub f t.1 = f j * prodSub f (t.1.erase j) :=
          (Finset.mul_prod_erase t.1 f hj).symm
        rw [hprod, pow_add, mul_pow, mul_pow]; ring
    · have hcj : j.castSucc ∉ s := fun h => hj (hmem.mp h)
      rw [dif_neg hcj, dif_neg hj, map_zero, map_zero]

/-- Appending a redundant generator `g ∈ Ideal.span (Set.range f)` preserves Čech cohomology. -/
noncomputable def cechCohomologySnocEquiv {m : ℕ} (f : Fin m → R) (g : R)
    (hg : g ∈ Ideal.span (Set.range f)) (i : ℕ) :
    CechCohomology R (Fin.snoc f g) M i ≃ₗ[R] CechCohomology R f M i := by
  let Mg := LocalizedModule (Submonoid.powers g) M
  have hunit : IsUnit (algebraMap R (Module.End R Mg) g) :=
    IsLocalizedModule.Away.isUnit_algebraMap (LocalizedModule.mkLinearMap _ M) g
  cases i with
  | zero =>
    dsimp only [CechCohomology]
    let map0 : LinearMap.ker (cechDiff R (Fin.snoc f g) M 0) →ₗ[R]
        LinearMap.ker (cechDiff R f M 0) :=
      { toFun := fun ⟨η, hη⟩ => ⟨snocRestrictCochain f g 0 η, by
          rw [LinearMap.mem_ker] at hη ⊢
          rw [snocRestrictCochain_comm, hη, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    refine LinearEquiv.ofBijective map0 ⟨?_, ?_⟩
    · intro ⟨η₁, _⟩ ⟨η₂, _⟩ heq
      apply Subtype.ext
      funext s
      have hs0 : s.1 = ∅ := Finset.card_eq_zero.mp s.2
      have hres := congrFun (congrArg Subtype.val heq) ⟨∅, Finset.card_empty⟩
      dsimp only [map0, LinearMap.coe_mk, AddHom.coe_mk, snocRestrictCochain] at hres
      have h12 := (locEquivOfEq (prodSub_snoc_map f g ∅)).injective hres
      have hseq : s = ⟨(∅ : Finset (Fin m)).map Fin.castSuccEmb, by simp⟩ :=
        Subtype.ext (by simp [hs0])
      rw [hseq]; exact h12
    · intro ⟨α, hα⟩
      rw [LinearMap.mem_ker] at hα
      let s0 : CechIdx m 0 := ⟨∅, Finset.card_empty⟩
      let η : CechCochain R (Fin.snoc f g) M 0 := fun s =>
        locEquivOfEq (prodSub_empty_eq f (Fin.snoc f g) s0 s) (α s0)
      have hres : snocRestrictCochain f g 0 η = α := by
        funext t
        have ht_eq : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2)
        subst ht_eq
        dsimp only [snocRestrictCochain, LinearMap.coe_mk, AddHom.coe_mk, η]
        rw [locEquivOfEq_trans, locEquivOfEq_self]
      have hη0 : cechDiff R (Fin.snoc f g) M 0 η = 0 := by
        rw [← snocBuild_eq_of_parts f g 0 (cechDiff R (Fin.snoc f g) M 0 η)]
        have hp1 : snocRestrictCochain f g 1 (cechDiff R (Fin.snoc f g) M 0 η) = 0 := by
          rw [← snocRestrictCochain_comm, hres, hα]
        have hp2 : snocLastCochain f g 0 (cechDiff R (Fin.snoc f g) M 0 η) = 0 := by
          rw [snocLast_cechDiff_zero, hres]
          apply cechDiff_zero_eq_zero_of_unit f g hg hunit
          rw [cechBaseChangeG_comm, hα, map_zero]
        rw [hp1, hp2]
        funext s; dsimp only [snocBuildCochain]; split_ifs <;> simp
      exact ⟨⟨η, hη0⟩, Subtype.ext hres⟩
  | succ n =>
    dsimp only [CechCohomology]
    let B₁ := (LinearMap.range (cechDiff R (Fin.snoc f g) M n)).comap
      (LinearMap.ker (cechDiff R (Fin.snoc f g) M (n + 1))).subtype
    let B₂ := (LinearMap.range (cechDiff R f M n)).comap
      (LinearMap.ker (cechDiff R f M (n + 1))).subtype
    let resKer : LinearMap.ker (cechDiff R (Fin.snoc f g) M (n + 1)) →ₗ[R]
        LinearMap.ker (cechDiff R f M (n + 1)) :=
      { toFun := fun ⟨η, hη⟩ => ⟨snocRestrictCochain f g (n + 1) η, by
          rw [LinearMap.mem_ker] at hη ⊢
          rw [snocRestrictCochain_comm, hη, map_zero]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    let mapN : (LinearMap.ker (cechDiff R (Fin.snoc f g) M (n + 1)) ⧸ B₁) →ₗ[R]
        (LinearMap.ker (cechDiff R f M (n + 1)) ⧸ B₂) :=
      Submodule.liftQ B₁ ((Submodule.mkQ B₂).comp resKer)
        (by
          rintro ⟨η, hη⟩ ⟨θ, hθ⟩
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          change snocRestrictCochain f g (n + 1) η ∈ LinearMap.range (cechDiff R f M n)
          refine ⟨snocRestrictCochain f g n θ, ?_⟩
          have hθ' : cechDiff R (Fin.snoc f g) M n θ = η := hθ
          rw [snocRestrictCochain_comm, hθ'])
    refine LinearEquiv.ofBijective mapN ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_zero]
      intro z hz
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        rcases x with ⟨η, hη⟩
        rw [LinearMap.mem_ker] at hη
        have hker : snocRestrictCochain f g (n + 1) η ∈ LinearMap.range (cechDiff R f M n) :=
          (Submodule.Quotient.mk_eq_zero B₂).mp hz
        rcases hker with ⟨γ, hγ⟩
        refine (Submodule.Quotient.mk_eq_zero B₁).mpr ?_
        change η ∈ LinearMap.range (cechDiff R (Fin.snoc f g) M n)
        cases n with
        | zero =>
          let s0 : CechIdx m 0 := ⟨∅, Finset.card_empty⟩
          let γ' : CechCochain R (Fin.snoc f g) M 0 := fun s =>
            locEquivOfEq (prodSub_empty_eq f (Fin.snoc f g) s0 s) (γ s0)
          have hγ'_res : snocRestrictCochain f g 0 γ' = γ := by
            funext t
            have ht_eq : t = s0 := Subtype.ext (Finset.card_eq_zero.mp t.2)
            subst ht_eq
            dsimp only [snocRestrictCochain, LinearMap.coe_mk, AddHom.coe_mk, γ']
            rw [locEquivOfEq_trans, locEquivOfEq_self]
          refine ⟨γ', ?_⟩
          rw [← snocBuild_eq_of_parts f g 0 (cechDiff R (Fin.snoc f g) M 0 γ'),
            ← snocBuild_eq_of_parts f g 0 η]
          congr 1
          · rw [← snocRestrictCochain_comm, hγ'_res, hγ]
          · rw [snocLast_cechDiff_zero, hγ'_res]
            symm
            rw [← sub_eq_zero]
            apply cechDiff_zero_eq_zero_of_unit f g hg hunit
            have hlast := snocLast_cechDiff_succ f g 0 η
            rw [hη, map_zero, ← hγ] at hlast
            rw [map_sub, cechBaseChangeG_comm]
            have h1 : (-1 : R) ^ 1 = -1 := pow_one _
            rw [h1, neg_smul, one_smul, neg_add_eq_sub] at hlast
            exact hlast.symm
        | succ k =>
          let β' : CechCochain R f Mg (k + 1) :=
            snocLastCochain f g (k + 1) η - ((-1 : R) ^ (k + 1)) • cechBaseChangeG f g (k + 1) γ
          have hβ'0 : cechDiff R f Mg (k + 1) β' = 0 := by
            have hlast := snocLast_cechDiff_succ f g (k + 1) η
            rw [hη, map_zero, ← hγ] at hlast
            rw [map_sub, map_smul, cechBaseChangeG_comm]
            have hpow : (-1 : R) ^ (k + 2) = -((-1 : R) ^ (k + 1)) := by rw [pow_succ]; ring
            rw [hpow, neg_smul, neg_add_eq_sub] at hlast
            exact hlast.symm
          obtain ⟨δ, hδ⟩ := cechDiff_exact_of_unit f g hg hunit β' hβ'0
          refine ⟨snocBuildCochain f g k γ δ, ?_⟩
          rw [← snocBuild_eq_of_parts f g (k + 1) (cechDiff R (Fin.snoc f g) M (k + 1) _),
            ← snocBuild_eq_of_parts f g (k + 1) η]
          congr 1
          · rw [← snocRestrictCochain_comm, snocRestrict_snocBuild, hγ]
          · rw [snocLast_cechDiff_succ, snocRestrict_snocBuild, snocLast_snocBuild, hδ]
            simp only [β', add_sub_cancel]
    · intro z
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        rcases x with ⟨α, hα⟩
        rw [LinearMap.mem_ker] at hα
        have hαg : cechDiff R f Mg (n + 1) (cechBaseChangeG f g (n + 1) α) = 0 := by
          rw [cechBaseChangeG_comm, hα, map_zero]
        obtain ⟨β, hβ⟩ := cechDiff_exact_of_unit f g hg hunit
          ((-((-1 : R) ^ (n + 1))) • cechBaseChangeG f g (n + 1) α)
          (by rw [map_smul, hαg, smul_zero])
        let η := snocBuildCochain f g n α β
        have hη : cechDiff R (Fin.snoc f g) M (n + 1) η = 0 := by
          rw [← snocBuild_eq_of_parts f g (n + 1) (cechDiff R (Fin.snoc f g) M (n + 1) η)]
          have hp1 : snocRestrictCochain f g (n + 2) (cechDiff R (Fin.snoc f g) M (n + 1) η) = 0 := by
            rw [← snocRestrictCochain_comm, snocRestrict_snocBuild, hα]
          have hp2 : snocLastCochain f g (n + 1) (cechDiff R (Fin.snoc f g) M (n + 1) η) = 0 := by
            rw [snocLast_cechDiff_succ, snocRestrict_snocBuild, snocLast_snocBuild, hβ,
              neg_smul, add_neg_cancel]
          rw [hp1, hp2]
          funext s; dsimp only [snocBuildCochain]; split_ifs <;> simp
        refine ⟨Submodule.Quotient.mk (p := B₁) ⟨η, hη⟩, ?_⟩
        change Submodule.Quotient.mk (p := B₂) ⟨snocRestrictCochain f g (n + 1) η, _⟩ =
          Submodule.Quotient.mk (p := B₂) ⟨α, hα⟩
        congr 1; exact Subtype.ext (snocRestrict_snocBuild f g n α β)

/-- Appending an entire tuple `f₂` of elements in `Ideal.span (Set.range f₁)` preserves Čech cohomology. -/
noncomputable def cechCohomologyAppendEquiv {m₁ m₂ : ℕ} (f₁ : Fin m₁ → R) (f₂ : Fin m₂ → R)
    (h₂ : ∀ j : Fin m₂, f₂ j ∈ Ideal.span (Set.range f₁)) (i : ℕ) :
    CechCohomology R (Fin.append f₁ f₂) M i ≃ₗ[R] CechCohomology R f₁ M i := by
  induction m₂ with
  | zero =>
    have hf : Fin.append f₁ f₂ = f₁ ∘ Fin.cast (Nat.add_zero m₁) := by
      funext x
      have hx : x = Fin.castAdd 0 (Fin.cast (Nat.add_zero m₁) x) := Fin.ext rfl
      rw [hx, Fin.append_left]
      rfl
    exact cechCohomologyCongrFun hf i ≪≫ₗ cechCohomologyCast (Nat.add_zero m₁) f₁ i
  | succ k ih =>
    let f₂' : Fin k → R := fun j => f₂ j.castSucc
    let g : R := f₂ (Fin.last k)
    have hsnoc : Fin.append f₁ f₂ = Fin.snoc (Fin.append f₁ f₂') g := by
      funext x
      refine Fin.lastCases ?_ (fun y => ?_) x
      · rw [Fin.snoc_last]
        have hx : Fin.last (m₁ + k) = Fin.natAdd m₁ (Fin.last k) := Fin.ext (by simp)
        change Fin.append f₁ f₂ (Fin.last (m₁ + k)) = g
        rw [hx, Fin.append_right]
      · rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) y
        · have hx : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := Fin.ext rfl
          rw [hx, Fin.append_left, Fin.append_left]
        · have hx : (Fin.natAdd m₁ b).castSucc = Fin.natAdd m₁ b.castSucc := Fin.ext (by simp)
          rw [hx, Fin.append_right, Fin.append_right]
    have hg : g ∈ Ideal.span (Set.range (Fin.append f₁ f₂')) := by
      have hsub : Ideal.span (Set.range f₁) ≤ Ideal.span (Set.range (Fin.append f₁ f₂')) := by
        rw [Ideal.span_le]
        rintro _ ⟨a, rfl⟩
        exact Ideal.subset_span ⟨Fin.castAdd k a, by simp [Fin.append_left]⟩
      exact hsub (h₂ (Fin.last k))
    exact cechCohomologyCongrFun hsnoc i ≪≫ₗ
      cechCohomologySnocEquiv (Fin.append f₁ f₂') g hg i ≪≫ₗ
      ih f₂' (fun j => h₂ j.castSucc)

/-- Generator independence: any two finite generating tuples of the same ideal have
`R`-linearly isomorphic Čech cohomology in every degree `i`. -/
noncomputable def cechCohomologyEquivOfSpanEq {m₁ m₂ : ℕ} (f₁ : Fin m₁ → R) (f₂ : Fin m₂ → R)
    (hspan : Ideal.span (Set.range f₁) = Ideal.span (Set.range f₂)) (i : ℕ) :
    CechCohomology R f₁ M i ≃ₗ[R] CechCohomology R f₂ M i := by
  have h12 : ∀ j : Fin m₂, f₂ j ∈ Ideal.span (Set.range f₁) := fun j =>
    hspan.symm ▸ Ideal.subset_span ⟨j, rfl⟩
  have h21 : ∀ j : Fin m₁, f₁ j ∈ Ideal.span (Set.range f₂) := fun j =>
    hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  let swap : Fin (m₂ + m₁) ≃ Fin (m₁ + m₂) :=
    (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  let castE : Fin (m₁ + m₂) ≃ Fin (m₂ + m₁) := finCongr (Nat.add_comm m₁ m₂)
  let perm : Fin (m₁ + m₂) ≃ Fin (m₁ + m₂) := castE.trans swap
  have hcomp : Fin.append f₁ f₂ ∘ perm = (Fin.append f₂ f₁) ∘ Fin.cast (Nat.add_comm m₁ m₂) := by
    funext x
    have hcx : castE x = Fin.cast (Nat.add_comm m₁ m₂) x := rfl
    simp only [Function.comp_apply, perm, Equiv.trans_apply, hcx]
    generalize Fin.cast (Nat.add_comm m₁ m₂) x = y
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · simp only [Fin.append_left, swap, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right, Fin.append_right]
    · simp only [Fin.append_right, swap, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left, Fin.append_left]
  exact (cechCohomologyAppendEquiv (M := M) f₁ f₂ h12 i).symm ≪≫ₗ
    cechCohomologyPerm (Fin.append f₁ f₂) perm i ≪≫ₗ
    cechCohomologyCongrFun hcomp i ≪≫ₗ
    cechCohomologyCast (Nat.add_comm m₁ m₂) (Fin.append f₂ f₁) i ≪≫ₗ
    cechCohomologyAppendEquiv (M := M) f₂ f₁ h21 i

/-- For any Noetherian ring `R`, ideal `J`, and generating tuple `f` of `J`,
`LocalCohomology R J M i ≃ₗ[R] CechCohomology R f M i`. -/
noncomputable def localCohomologyEquivCech [IsNoetherianRing R] (J : Ideal R)
    {m : ℕ} (f : Fin m → R) (hf : Ideal.span (Set.range f) = J) (i : ℕ) :
    LocalCohomology R J M i ≃ₗ[R] CechCohomology R f M i := by
  unfold LocalCohomology
  apply cechCohomologyEquivOfSpanEq
  rw [hf]
  unfold idealGenTuple
  dsimp only
  let s : Finset R := Classical.choose (IsNoetherian.noetherian J)
  have hs : Ideal.span (s : Set R) = J := Classical.choose_spec (IsNoetherian.noetherian J)
  have hrange : Set.range (fun j : Fin s.card => (s.equivFin.symm j).1) = (s : Set R) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨j, rfl⟩; exact (s.equivFin.symm j).2
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  rw [hrange, hs]

end CechGeneral

/-! ## Section 2: Čech Cohomology of Polynomial Rings and Their Localizations -/

section PolyCech

variable {k : Type} [Field k]

abbrev PolyM (k : Type) [Field k] (m : ℕ) := MvPolynomial (Fin m) k
abbrev LocPoly (k : Type) [Field k] (m : ℕ) := Localization.AtPrime (homMaxIdeal k m)

noncomputable def polyVars (k : Type) [Field k] (m : ℕ) : Fin m → PolyM k m :=
  fun j => MvPolynomial.X j

noncomputable def locVars (k : Type) [Field k] (m : ℕ) : Fin m → LocPoly k m :=
  fun j => algebraMap (PolyM k m) (LocPoly k m) (MvPolynomial.X j)

/-! ### 2.1 Embedding `k[X₀, ..., X_{m-1}]` into Laurent polynomials `AddMonoidAlgebra k (Fin m → ℤ)` -/

lemma addMonoidAlgebra_single_pow {G : Type} [AddCommMonoid G] (α : G) (a : k) (n : ℕ) :
    (AddMonoidAlgebra.single α a : AddMonoidAlgebra k G) ^ n =
      AddMonoidAlgebra.single (n • α) (a ^ n) := by
  induction n with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ n ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, succ_nsmul, pow_succ]

lemma addMonoidAlgebra_prod_single {G ι : Type} [AddCommMonoid G] (S : Finset ι)
    (α : ι → G) (a : ι → k) :
    (∏ j ∈ S, (AddMonoidAlgebra.single (α j) (a j) : AddMonoidAlgebra k G)) =
      AddMonoidAlgebra.single (∑ j ∈ S, α j) (∏ j ∈ S, a j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert x S hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx, Finset.prod_insert hx, ih,
      AddMonoidAlgebra.single_mul_single]

lemma addMonoidAlgebra_sum_single {G : Type} [AddCommMonoid G] (z : AddMonoidAlgebra k G) :
    ∑ α ∈ z.coeff.support, (AddMonoidAlgebra.single α (z.coeff α) : AddMonoidAlgebra k G) = z := by
  ext β
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  have h1 : ∀ α, (AddMonoidAlgebra.single α (z.coeff α) : AddMonoidAlgebra k G).coeff β =
      (Finsupp.single α (z.coeff α)) β := fun _ => rfl
  simp_rw [h1]
  rw [← Finsupp.finsetSum_apply]
  change (z.coeff.sum Finsupp.single) β = z.coeff β
  rw [Finsupp.sum_single]

noncomputable def toLaurent (k : Type) [Field k] (m : ℕ) :
    PolyM k m →ₐ[k] AddMonoidAlgebra k (Fin m → ℤ) :=
  MvPolynomial.aeval (fun j : Fin m =>
    (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : k) : AddMonoidAlgebra k (Fin m → ℤ)))

lemma toLaurent_X (m : ℕ) (j : Fin m) :
    toLaurent k m (MvPolynomial.X j) =
      AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : k) := by
  simp [toLaurent]

lemma toLaurent_C (m : ℕ) (c : k) :
    toLaurent k m (MvPolynomial.C c) = AddMonoidAlgebra.single 0 c := by
  unfold toLaurent
  rw [MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

lemma toLaurent_monomial (m : ℕ) (d : Fin m →₀ ℕ) (c : k) :
    toLaurent k m (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (fun j => (d j : ℤ)) c := by
  rw [MvPolynomial.monomial_eq, map_mul, toLaurent_C]
  change AddMonoidAlgebra.single 0 c *
      toLaurent k m (∏ j ∈ d.support, MvPolynomial.X j ^ d j) = _
  rw [map_prod]
  have hterm : ∀ j ∈ d.support,
      toLaurent k m (MvPolynomial.X j ^ d j) =
        AddMonoidAlgebra.single (Pi.single j (d j : ℤ)) (1 : k) := by
    intro j _
    rw [map_pow, toLaurent_X, addMonoidAlgebra_single_pow, one_pow]
    congr 1; ext l
    by_cases hlj : l = j
    · subst hlj; simp
    · simp [hlj]
  rw [Finset.prod_congr rfl hterm, addMonoidAlgebra_prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1; ext l
  rw [Finset.sum_apply]
  by_cases hl : l ∈ d.support
  · rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [Pi.single_eq_of_ne (Ne.symm hjl)]
    · intro h; exact (h hl).elim
  · have hd0 : d l = 0 := Finsupp.notMem_support_iff.mp hl
    rw [hd0, Nat.cast_zero]
    exact Finset.sum_eq_zero fun j hj => by
      have hlj : l ≠ j := fun h => hl (h ▸ hj)
      simp [Pi.single_eq_of_ne hlj]

lemma toLaurent_coeff (m : ℕ) (p : PolyM k m) (α : Fin m → ℤ) :
    (toLaurent k m p).coeff α =
      if ∀ j : Fin m, 0 ≤ α j then
        p.coeff (Finsupp.equivFunOnFinite.symm fun j => (α j).toNat)
      else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hnonneg : ∀ j : Fin m, 0 ≤ α j
  · rw [if_pos hnonneg]
    let d₀ : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j).toNat
    have hd₀_eq : (fun j : Fin m => (d₀ j : ℤ)) = α := by
      ext j; simp [d₀, Int.toNat_of_nonneg (hnonneg j)]
    by_cases hmem : d₀ ∈ p.support
    · rw [Finset.sum_eq_single d₀]
      · rw [toLaurent_monomial, hd₀_eq, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro d _ hne
        rw [toLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
        intro heq
        apply hne
        ext j
        have hj := congrFun heq j
        have hj0 := congrFun hd₀_eq j
        omega
      · intro h; exact (h hmem).elim
    · have h0 : p.coeff d₀ = 0 := by
        simpa [MvPolynomial.mem_support_iff] using hmem
      rw [h0]
      exact Finset.sum_eq_zero fun d hd => by
        rw [toLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
        intro heq
        apply hmem
        have hdd : d = d₀ := by
          ext j
          have hj := congrFun heq j
          have hj0 := congrFun hd₀_eq j
          omega
        exact hdd ▸ hd
  · rw [if_neg hnonneg]
    exact Finset.sum_eq_zero fun d _ => by
      rw [toLaurent_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro heq
      apply hnonneg
      intro j
      rw [← congrFun heq j]
      exact Int.natCast_nonneg _

lemma toLaurent_injective (m : ℕ) : Function.Injective (toLaurent k m) := by
  intro p q hpq
  ext d
  have h := congrArg (fun z : AddMonoidAlgebra k (Fin m → ℤ) => z.coeff (fun j => (d j : ℤ))) hpq
  rw [toLaurent_coeff, toLaurent_coeff, if_pos (fun j => Int.natCast_nonneg _),
    if_pos (fun j => Int.natCast_nonneg _)] at h
  have hd : Finsupp.equivFunOnFinite.symm (fun j : Fin m => ((d j : ℤ)).toNat) = d := by
    ext j; simp
  rwa [hd] at h

lemma toLaurent_prodSub (m : ℕ) (s : Finset (Fin m)) :
    toLaurent k m (prodSub (polyVars k m) s) =
      AddMonoidAlgebra.single (fun j => if j ∈ s then (1 : ℤ) else 0) (1 : k) := by
  unfold prodSub polyVars
  rw [map_prod]
  have hterm : ∀ j ∈ s, toLaurent k m (MvPolynomial.X j) =
      AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : k) := fun j _ => toLaurent_X m j
  rw [Finset.prod_congr rfl hterm, addMonoidAlgebra_prod_single, Finset.prod_const_one]
  congr 1; ext l
  rw [Finset.sum_apply]
  by_cases hl : l ∈ s
  · rw [if_pos hl, Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [Pi.single_eq_of_ne (Ne.symm hjl)]
    · intro h; exact (h hl).elim
  · rw [if_neg hl]
    exact Finset.sum_eq_zero fun j hj => by
      have hlj : l ≠ j := fun h => hl (h ▸ hj)
      simp [Pi.single_eq_of_ne hlj]

/-- Explicit map `LocalizedModule (Submonoid.powers (prodSub polyVars s)) (PolyM k m) →ₗ[k]
AddMonoidAlgebra k (Fin m → ℤ)` via `LocalizedModule.liftOn`, avoiding module diamonds. -/
noncomputable def toLaurentLocFun (m : ℕ) (s : Finset (Fin m)) :
    LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m) →
    AddMonoidAlgebra k (Fin m → ℤ) :=
  fun z => LocalizedModule.liftOn z
    (fun pu =>
      let n : ℕ := Classical.choose (eq_powMem_of_mem pu.2)
      toLaurent k m pu.1 *
        AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k))
    (by
      rintro ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ h
      dsimp only
      set n₁ := Classical.choose (eq_powMem_of_mem u₁)
      have hn₁ : u₁ = powMem (prodSub (polyVars k m) s) n₁ :=
        Classical.choose_spec (eq_powMem_of_mem u₁)
      set n₂ := Classical.choose (eq_powMem_of_mem u₂)
      have hn₂ : u₂ = powMem (prodSub (polyVars k m) s) n₂ :=
        Classical.choose_spec (eq_powMem_of_mem u₂)
      rcases h with ⟨v, hv⟩
      rcases eq_powMem_of_mem v with ⟨l, rfl⟩
      rw [hn₁, hn₂] at hv
      change prodSub (polyVars k m) s ^ l * (prodSub (polyVars k m) s ^ n₂ * p₁) =
        prodSub (polyVars k m) s ^ l * (prodSub (polyVars k m) s ^ n₁ * p₂) at hv
      have hmap := congrArg (toLaurent k m) hv
      simp only [map_mul, map_pow, toLaurent_prodSub, addMonoidAlgebra_single_pow, one_pow] at hmap
      let invAll : AddMonoidAlgebra k (Fin m → ℤ) :=
        AddMonoidAlgebra.single (fun j => if j ∈ s then -((l + n₁ + n₂ : ℕ) : ℤ) else 0) (1 : k)
      have hmul := congrArg (fun w => invAll * w) hmap
      have hsimp1 : invAll * (AddMonoidAlgebra.single (l • fun j => if j ∈ s then (1 : ℤ) else 0) 1 *
          (AddMonoidAlgebra.single (n₂ • fun j => if j ∈ s then (1 : ℤ) else 0) 1 * toLaurent k m p₁)) =
          toLaurent k m p₁ *
            AddMonoidAlgebra.single (fun j => if j ∈ s then -(n₁ : ℤ) else 0) (1 : k) := by
        rw [← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, mul_one, mul_one, mul_comm]
        congr 2; ext j
        by_cases hj : j ∈ s <;> simp [invAll, hj] <;> omega
      have hsimp2 : invAll * (AddMonoidAlgebra.single (l • fun j => if j ∈ s then (1 : ℤ) else 0) 1 *
          (AddMonoidAlgebra.single (n₁ • fun j => if j ∈ s then (1 : ℤ) else 0) 1 * toLaurent k m p₂)) =
          toLaurent k m p₂ *
            AddMonoidAlgebra.single (fun j => if j ∈ s then -(n₂ : ℤ) else 0) (1 : k) := by
        rw [← mul_assoc, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
          AddMonoidAlgebra.single_mul_single, mul_one, mul_one, mul_comm]
        congr 2; ext j
        by_cases hj : j ∈ s <;> simp [invAll, hj] <;> omega
      rw [hsimp1, hsimp2] at hmul
      exact hmul)

lemma toLaurentLocFun_mk (m : ℕ) (s : Finset (Fin m)) (p : PolyM k m) (n : ℕ) :
    toLaurentLocFun (k := k) m s
      (LocalizedModule.mk p (powMem (prodSub (polyVars k m) s) n)) =
      toLaurent k m p *
        AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k) := by
  unfold toLaurentLocFun
  rw [LocalizedModule.liftOn_mk]
  dsimp only
  set n' := Classical.choose (eq_powMem_of_mem (powMem (prodSub (polyVars k m) s) n))
  have hn' : powMem (prodSub (polyVars k m) s) n = powMem (prodSub (polyVars k m) s) n' :=
    Classical.choose_spec (eq_powMem_of_mem (powMem (prodSub (polyVars k m) s) n))
  have hval : prodSub (polyVars k m) s ^ n = prodSub (polyVars k m) s ^ n' :=
    congrArg Subtype.val hn'
  have h1 := congrArg (toLaurent k m) hval
  simp only [map_pow, toLaurent_prodSub, addMonoidAlgebra_single_pow, one_pow] at h1
  let invAll : AddMonoidAlgebra k (Fin m → ℤ) :=
    AddMonoidAlgebra.single (fun j => if j ∈ s then -((n + n' : ℕ) : ℤ) else 0) (1 : k)
  have h2 := congrArg (fun w => toLaurent k m p * (invAll * w)) h1
  have hl : invAll * AddMonoidAlgebra.single (n • fun j => if j ∈ s then (1 : ℤ) else 0) (1 : k) =
      AddMonoidAlgebra.single (fun j => if j ∈ s then -(n' : ℤ) else 0) (1 : k) := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext j
    by_cases hj : j ∈ s <;> simp [hj]
  have hr : invAll * AddMonoidAlgebra.single (n' • fun j => if j ∈ s then (1 : ℤ) else 0) (1 : k) =
      AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k) := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext j
    by_cases hj : j ∈ s <;> simp [hj]
  rw [hl, hr] at h2
  exact h2

noncomputable def toLaurentLoc (m : ℕ) (s : Finset (Fin m)) :
    LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m) →ₗ[k]
    AddMonoidAlgebra k (Fin m → ℤ) where
  toFun := toLaurentLocFun (k := k) m s
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h p₁ u₁ =>
      rcases eq_powMem_of_mem u₁ with ⟨n₁, rfl⟩
      induction z₂ using LocalizedModule.induction_on with
      | h p₂ u₂ =>
        rcases eq_powMem_of_mem u₂ with ⟨n₂, rfl⟩
        rw [LocalizedModule.mk_add_mk]
        have hmul_pow : powMem (prodSub (polyVars k m) s) n₁ *
            powMem (prodSub (polyVars k m) s) n₂ =
            powMem (prodSub (polyVars k m) s) (n₁ + n₂) :=
          Subtype.ext (pow_add _ _ _).symm
        rw [hmul_pow, toLaurentLocFun_mk, toLaurentLocFun_mk, toLaurentLocFun_mk]
        change toLaurent k m (prodSub (polyVars k m) s ^ n₂ * p₁ +
            prodSub (polyVars k m) s ^ n₁ * p₂) * _ = _
        rw [map_add, map_mul, map_mul, map_pow, map_pow, toLaurent_prodSub,
          addMonoidAlgebra_single_pow, addMonoidAlgebra_single_pow, one_pow, one_pow, add_mul]
        congr 1
        · rw [mul_right_comm, AddMonoidAlgebra.single_mul_single, one_mul, mul_comm]
          congr 2; ext j; by_cases hj : j ∈ s <;> simp [hj] <;> omega
        · rw [mul_right_comm, AddMonoidAlgebra.single_mul_single, one_mul, mul_comm]
          congr 2; ext j; by_cases hj : j ∈ s <;> simp [hj] <;> omega
  map_smul' c z := by
    induction z using LocalizedModule.induction_on with
    | h p u =>
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      change toLaurentLocFun (k := k) m s (c • LocalizedModule.mk p (powMem _ n)) =
        c • toLaurentLocFun (k := k) m s (LocalizedModule.mk p (powMem _ n))
      have hsc : c • LocalizedModule.mk p (powMem (prodSub (polyVars k m) s) n) =
          LocalizedModule.mk (MvPolynomial.C c * p) (powMem (prodSub (polyVars k m) s) n) := by
        rw [← algebraMap_smul (PolyM k m) c, LocalizedModule.smul'_mk, smul_eq_mul,
          MvPolynomial.algebraMap_eq]
      rw [hsc, toLaurentLocFun_mk, toLaurentLocFun_mk, map_mul, toLaurent_C, mul_assoc]
      have hsm : AddMonoidAlgebra.single 0 c * (toLaurent k m p *
            AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k)) =
          c • (toLaurent k m p *
            AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k)) := by
        rw [Algebra.smul_def, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact hsm

lemma toLaurentLoc_mk (m : ℕ) (s : Finset (Fin m)) (p : PolyM k m) (n : ℕ) :
    toLaurentLoc (k := k) m s (LocalizedModule.mk p (powMem (prodSub (polyVars k m) s) n)) =
      toLaurent k m p *
        AddMonoidAlgebra.single (fun j => if j ∈ s then -(n : ℤ) else 0) (1 : k) :=
  toLaurentLocFun_mk m s p n

lemma toLaurentLoc_injective (m : ℕ) (s : Finset (Fin m)) :
    Function.Injective (toLaurentLoc (k := k) m s) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with
  | h p u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [toLaurentLoc_mk] at hz
    have hmul := congrArg (fun w => w * toLaurent k m (prodSub (polyVars k m) s ^ n)) hz
    simp only [zero_mul] at hmul
    have hcancel : AddMonoidAlgebra.single (fun j : Fin m => if j ∈ s then -(n : ℤ) else 0) (1 : k) *
        toLaurent k m (prodSub (polyVars k m) s ^ n) = 1 := by
      rw [map_pow, toLaurent_prodSub, addMonoidAlgebra_single_pow, one_pow,
        AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
      congr 1; ext j
      by_cases hj : j ∈ s <;> simp [hj]
    rw [mul_assoc, hcancel, mul_one] at hmul
    have hp0 : p = 0 := toLaurent_injective m (hmul.trans (map_zero _).symm)
    rw [hp0, LocalizedModule.zero_mk]

lemma toLaurentLoc_cechLocMap (m : ℕ) {s : Finset (Fin m)} {j : Fin m} (hj : j ∈ s)
    (z : LocalizedModule (Submonoid.powers (prodSub (polyVars k m) (s.erase j))) (PolyM k m)) :
    toLaurentLoc (k := k) m s (cechLocMap (polyVars k m) hj z) =
      toLaurentLoc (k := k) m (s.erase j) z := by
  induction z using LocalizedModule.induction_on with
  | h p u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [cechLocMap_mk, toLaurentLoc_mk, toLaurentLoc_mk]
    change toLaurent k m (MvPolynomial.X j ^ n * p) * _ = _
    rw [map_mul, map_pow, toLaurent_X, addMonoidAlgebra_single_pow, one_pow, mul_comm (AddMonoidAlgebra.single _ _),
      mul_assoc, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 2; ext l
    by_cases hlj : l = j
    · subst hlj; simp [hj]
    · simp [Pi.single_eq_of_ne hlj, Finset.mem_erase, hlj]

lemma toLaurentLoc_support_nonneg (m : ℕ) (s : Finset (Fin m))
    (z : LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m))
    (α : Fin m → ℤ) (hα : (toLaurentLoc (k := k) m s z).coeff α ≠ 0) (j : Fin m) (hj : j ∉ s) :
    0 ≤ α j := by
  induction z using LocalizedModule.induction_on with
  | h p u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [toLaurentLoc_mk] at hα
    let β : Fin m → ℤ := fun l => if l ∈ s then -(n : ℤ) else 0
    have hcoeff : (toLaurent k m p * AddMonoidAlgebra.single β (1 : k)).coeff α =
        (toLaurent k m p).coeff (α - β) := by
      conv_lhs => rw [← addMonoidAlgebra_sum_single (toLaurent k m p)]
      rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      by_cases hmem : α - β ∈ (toLaurent k m p).coeff.support
      · rw [Finset.sum_eq_single (α - β)]
        · rw [AddMonoidAlgebra.single_mul_single, mul_one, sub_add_cancel,
            AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · intro γ _ hne
          rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, if_neg]
          intro h; apply hne; exact eq_sub_of_add_eq h
        · intro h; exact (h hmem).elim
      · have h0 : (toLaurent k m p).coeff (α - β) = 0 := Finsupp.notMem_support_iff.mp hmem
        rw [h0]
        exact Finset.sum_eq_zero fun γ hγ => by
          rw [AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, if_neg]
          intro h; apply hmem; exact (eq_sub_of_add_eq h) ▸ hγ
    rw [hcoeff, toLaurent_coeff] at hα
    split_ifs at hα with hnn
    · have := hnn j
      simp only [Pi.sub_apply, β, hj, ↓reduceIte, sub_zero] at this
      exact this
    · exact (hα rfl).elim

lemma exists_toLaurentLoc_of_nonneg (m : ℕ) (s : Finset (Fin m))
    (z : AddMonoidAlgebra k (Fin m → ℤ))
    (hz : ∀ α ∈ z.coeff.support, ∀ j ∉ s, 0 ≤ α j) :
    ∃ w : LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m),
      toLaurentLoc (k := k) m s w = z := by
  classical
  let N : ℕ := z.coeff.support.sup fun α => Finset.univ.sup fun j : Fin m => (-α j).toNat
  let shift : Fin m → ℤ := fun j => if j ∈ s then (N : ℤ) else 0
  let p : PolyM k m := ∑ α ∈ z.coeff.support,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (α j + shift j).toNat)
      (z.coeff α)
  refine ⟨LocalizedModule.mk p (powMem (prodSub (polyVars k m) s) N), ?_⟩
  rw [toLaurentLoc_mk]
  have hp : toLaurent k m p =
      ∑ α ∈ z.coeff.support, AddMonoidAlgebra.single (α + shift) (z.coeff α) := by
    simp only [p, map_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [toLaurent_monomial]
    congr 1; ext j
    have hnn : 0 ≤ α j + shift j := by
      by_cases hj : j ∈ s
      · simp only [shift, hj, ↓reduceIte]
        have hle1 : (-α j).toNat ≤ Finset.univ.sup (fun l : Fin m => (-α l).toNat) :=
          Finset.le_sup (f := fun l : Fin m => (-α l).toNat) (Finset.mem_univ j)
        have hle2 : Finset.univ.sup (fun l : Fin m => (-α l).toNat) ≤ N :=
          Finset.le_sup (f := fun β : Fin m → ℤ => Finset.univ.sup fun l : Fin m => (-β l).toNat) hα
        have hle : (-α j).toNat ≤ N := le_trans hle1 hle2
        omega
      · simp only [shift, hj, ↓reduceIte, add_zero]
        exact hz α hα j hj
    simp [Int.toNat_of_nonneg hnn]
  rw [hp, Finset.sum_mul]
  have hterm : ∀ α ∈ z.coeff.support,
      AddMonoidAlgebra.single (α + shift) (z.coeff α) *
        AddMonoidAlgebra.single (fun j => if j ∈ s then -(N : ℤ) else 0) (1 : k) =
      AddMonoidAlgebra.single α (z.coeff α) := by
    intro α _
    rw [AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1; ext j
    by_cases hj : j ∈ s <;> simp [shift, hj]
  rw [Finset.sum_congr rfl hterm]
  exact addMonoidAlgebra_sum_single z

/-! ### 2.2 Polynomial Čech acyclicity (`H^i(X; k[X]) = 0` for `i < m`) -/

lemma poly_cech_zero_eq_zero {m : ℕ} (hm : 0 < m)
    (η : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) 0)
    (hη : cechDiff (PolyM k m) (polyVars k m) (PolyM k m) 0 η = 0) :
    η = 0 := by
  let j0 : Fin m := ⟨0, hm⟩
  have h1 := congrFun hη ⟨{j0}, Finset.card_singleton j0⟩
  change (∑ l : Fin m, if hl : l ∈ ({j0} : Finset (Fin m)) then
      ((-1 : PolyM k m) ^ posIn {j0} l) • cechLocMap (polyVars k m) hl
        (η ⟨({j0} : Finset (Fin m)).erase l, _⟩)
    else 0) = 0 at h1
  rw [Finset.sum_eq_single j0] at h1
  · have hmem : j0 ∈ ({j0} : Finset (Fin m)) := Finset.mem_singleton_self j0
    rw [dif_pos hmem] at h1
    have hp0 : posIn ({j0} : Finset (Fin m)) j0 = 0 := by simp [posIn]
    rw [hp0, pow_zero, one_smul] at h1
    have hL := congrArg (toLaurentLoc (k := k) m {j0}) h1
    rw [toLaurentLoc_cechLocMap, map_zero] at hL
    have hz : η ⟨({j0} : Finset (Fin m)).erase j0, by
        rw [Finset.card_erase_of_mem hmem, Finset.card_singleton]⟩ = 0 :=
      toLaurentLoc_injective (k := k) m (({j0} : Finset (Fin m)).erase j0)
        (hL.trans (map_zero (toLaurentLoc (k := k) m (({j0} : Finset (Fin m)).erase j0))).symm)
    funext s
    have hcard_er : (({j0} : Finset (Fin m)).erase j0).card = 0 := by simp
    have hs : s.1 = ({j0} : Finset (Fin m)).erase j0 := by
      rw [Finset.card_eq_zero.mp s.2, Finset.erase_singleton]
    rw [cechIdx_eval_eq (polyVars k m) η s ⟨({j0} : Finset (Fin m)).erase j0, hcard_er⟩ hs,
      hz, map_zero]
    rfl
  · intro l _ hlj; simp [hlj]
  · intro h; exact (h (Finset.mem_univ j0)).elim

lemma smul_neg_one_pow_poly_eq {m : ℕ} {s : Finset (Fin m)} (r : ℕ)
    (z : LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m)) :
    ((-1 : PolyM k m) ^ r) • z = ((-1 : k) ^ r) • z := by
  have hC : (-1 : PolyM k m) ^ r = algebraMap k (PolyM k m) ((-1 : k) ^ r) := by simp
  rw [hC, algebraMap_smul]

lemma poly_cech_exact_succ {m n : ℕ} (hnm : n + 1 < m)
    (η : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) (n + 1))
    (hη : cechDiff (PolyM k m) (polyVars k m) (PolyM k m) (n + 1) η = 0) :
    η ∈ LinearMap.range (cechDiff (PolyM k m) (polyVars k m) (PolyM k m) n) := by
  classical
  let L : CechIdx m (n + 1) → AddMonoidAlgebra k (Fin m → ℤ) :=
    fun s => toLaurentLoc (k := k) m s.1 (η s)
  have hcocycle : ∀ t : CechIdx m (n + 2),
      ∑ j : Fin m, (if hj : j ∈ t.1 then
        ((-1 : k) ^ posIn t.1 j) •
          L ⟨t.1.erase j, by rw [Finset.card_erase_of_mem hj, t.2]; omega⟩
      else 0) = 0 := by
    intro t
    have ht := congrArg (toLaurentLoc (k := k) m t.1) (congrFun hη t)
    change toLaurentLoc (k := k) m t.1 (∑ j : Fin m, if hj : j ∈ t.1 then
        ((-1 : PolyM k m) ^ posIn t.1 j) •
          cechLocMap (polyVars k m) hj (η ⟨t.1.erase j, _⟩)
      else 0) = toLaurentLoc (k := k) m t.1 0 at ht
    rw [map_zero, map_sum] at ht
    refine Eq.trans ?_ ht
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ t.1
    · rw [dif_pos hj, dif_pos hj, smul_neg_one_pow_poly_eq, map_smul, toLaurentLoc_cechLocMap]
    · rw [dif_neg hj, dif_neg hj, map_zero]
  let S : Finset (Fin m → ℤ) :=
    Finset.univ.biUnion fun s : CechIdx m (n + 1) => (L s).coeff.support
  have hS_pos : ∀ α ∈ S, ∃ j : Fin m, 0 ≤ α j := by
    intro α hα
    rcases Finset.mem_biUnion.mp hα with ⟨s, _, hαs⟩
    have hlt : s.1.card < (Finset.univ : Finset (Fin m)).card := by
      rw [s.2, Finset.card_fin]; exact hnm
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨j, toLaurentLoc_support_nonneg m s.1 (η s) α (Finsupp.mem_support_iff.mp hαs) j hj⟩
  let t0 : (Fin m → ℤ) → Fin m := fun α =>
    if h : ∃ j : Fin m, 0 ≤ α j then Classical.choose h else ⟨0, by omega⟩
  have ht0_nonneg : ∀ α ∈ S, 0 ≤ α (t0 α) := by
    intro α hα
    have hex := hS_pos α hα
    simp only [t0, dif_pos hex]
    exact Classical.choose_spec hex
  let H : CechIdx m n → AddMonoidAlgebra k (Fin m → ℤ) := fun r =>
    ∑ α ∈ S, if h : t0 α ∉ r.1 then
      AddMonoidAlgebra.single α
        (((-1 : k) ^ posIn (insert (t0 α) r.1) (t0 α)) *
          (L ⟨insert (t0 α) r.1, by rw [Finset.card_insert_of_notMem h, r.2]⟩).coeff α)
    else 0
  have hH_coeff : ∀ (r : CechIdx m n) (α : Fin m → ℤ),
      (H r).coeff α = if hα : α ∈ S then
        if h : t0 α ∉ r.1 then
          ((-1 : k) ^ posIn (insert (t0 α) r.1) (t0 α)) *
            (L ⟨insert (t0 α) r.1, by rw [Finset.card_insert_of_notMem h, r.2]⟩).coeff α
        else 0
      else 0 := by
    intro r α
    simp only [H, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hα : α ∈ S
    · rw [dif_pos hα, Finset.sum_eq_single α]
      · by_cases h : t0 α ∉ r.1
        · rw [dif_pos h, dif_pos h, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        · rw [dif_neg h, dif_neg h, AddMonoidAlgebra.coeff_zero]; rfl
      · intro β _ hβα
        by_cases h : t0 β ∉ r.1
        · rw [dif_pos h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hβα]
        · rw [dif_neg h, AddMonoidAlgebra.coeff_zero]; rfl
      · intro h; exact (h hα).elim
    · rw [dif_neg hα]
      exact Finset.sum_eq_zero fun β hβ => by
        have hβα : β ≠ α := fun h => hα (h ▸ hβ)
        by_cases h : t0 β ∉ r.1
        · rw [dif_pos h, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg hβα]
        · rw [dif_neg h, AddMonoidAlgebra.coeff_zero]; rfl
  have hH_lift : ∀ r : CechIdx m n,
      ∃ w : LocalizedModule (Submonoid.powers (prodSub (polyVars k m) r.1)) (PolyM k m),
        toLaurentLoc (k := k) m r.1 w = H r := by
    intro r
    refine exists_toLaurentLoc_of_nonneg m r.1 (H r) fun α hα j hj => ?_
    have hne : (H r).coeff α ≠ 0 := Finsupp.mem_support_iff.mp hα
    rw [hH_coeff] at hne
    by_cases hαS : α ∈ S
    · rw [dif_pos hαS] at hne
      by_cases ht0 : t0 α ∉ r.1
      · rw [dif_pos ht0] at hne
        by_cases hjt0 : j = t0 α
        · subst hjt0; exact ht0_nonneg α hαS
        · have hj_ins : j ∉ insert (t0 α) r.1 := by simp [Finset.mem_insert, hjt0, hj]
          have hLne : (L ⟨insert (t0 α) r.1,
              by rw [Finset.card_insert_of_notMem ht0, r.2]⟩).coeff α ≠ 0 :=
            right_ne_zero_of_mul hne
          exact toLaurentLoc_support_nonneg m (insert (t0 α) r.1)
            (η ⟨insert (t0 α) r.1, _⟩) α hLne j hj_ins
      · rw [dif_neg ht0] at hne; exact (hne rfl).elim
    · rw [dif_neg hαS] at hne; exact (hne rfl).elim
  choose θ hθ using hH_lift
  refine ⟨θ, ?_⟩
  funext s
  apply toLaurentLoc_injective (k := k) m s.1
  change toLaurentLoc (k := k) m s.1 (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : PolyM k m) ^ posIn s.1 j) • cechLocMap (polyVars k m) hj
        (θ ⟨s.1.erase j, _⟩)
    else 0) = L s
  rw [map_sum]
  have hterm : ∀ j : Fin m,
      toLaurentLoc (k := k) m s.1 (if hj : j ∈ s.1 then
        ((-1 : PolyM k m) ^ posIn s.1 j) • cechLocMap (polyVars k m) hj
          (θ ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩)
      else 0) =
      if hj : j ∈ s.1 then
        ((-1 : k) ^ posIn s.1 j) •
          H ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
      else 0 := by
    intro j
    by_cases hj : j ∈ s.1
    · rw [dif_pos hj, dif_pos hj, smul_neg_one_pow_poly_eq, map_smul, toLaurentLoc_cechLocMap]
      have hθj := hθ ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
      exact congrArg (((-1 : k) ^ posIn s.1 j) • ·) hθj
    · rw [dif_neg hj, dif_neg hj, map_zero]
  rw [Finset.sum_congr rfl (fun j _ => hterm j)]
  ext α
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hαS : α ∈ S
  · by_cases ht0 : t0 α ∈ s.1
    · rw [Finset.sum_eq_single (t0 α)]
      · rw [dif_pos ht0, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hH_coeff, dif_pos hαS]
        have hnot : t0 α ∉ s.1.erase (t0 α) := Finset.notMem_erase _ _
        rw [dif_pos hnot]
        have hins : insert (t0 α) (s.1.erase (t0 α)) = s.1 := Finset.insert_erase ht0
        have hpos : posIn (insert (t0 α) (s.1.erase (t0 α))) (t0 α) = posIn s.1 (t0 α) := by
          rw [hins]
        have hidx : (⟨insert (t0 α) (s.1.erase (t0 α)), by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem ht0, s.2]; omega⟩ :
            CechIdx m (n + 1)) = s := Subtype.ext hins
        rw [hpos, hidx, ← mul_assoc, neg_one_pow_add_cancel, one_mul]
      · intro j _ hjt0
        by_cases hj : j ∈ s.1
        · rw [dif_pos hj, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hH_coeff, dif_pos hαS]
          have hin : t0 α ∈ s.1.erase j := Finset.mem_erase.mpr ⟨hjt0.symm, ht0⟩
          rw [dif_neg (not_not.mpr hin), mul_zero]
        · rw [dif_neg hj]; rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hcoc := congrArg (fun z : AddMonoidAlgebra k (Fin m → ℤ) => z.coeff α)
        (hcocycle ⟨insert (t0 α) s.1, by rw [Finset.card_insert_of_notMem ht0, s.2]⟩)
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hcoc
      change (∑ j : Fin m, (if hj : j ∈ insert (t0 α) s.1 then
          ((-1 : k) ^ posIn (insert (t0 α) s.1) j) •
            L ⟨(insert (t0 α) s.1).erase j, _⟩
        else 0).coeff α) = 0 at hcoc
      have hcoc_mul := congrArg (fun c : k => ((-1 : k) ^ posIn (insert (t0 α) s.1) (t0 α)) * c) hcoc
      rw [mul_zero, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (t0 α))]
        at hcoc_mul
      have hmem0 : t0 α ∈ insert (t0 α) s.1 := Finset.mem_insert_self _ _
      have hterm0 : ((-1 : k) ^ posIn (insert (t0 α) s.1) (t0 α)) *
          (if hj : t0 α ∈ insert (t0 α) s.1 then
            ((-1 : k) ^ posIn (insert (t0 α) s.1) (t0 α)) •
              L ⟨(insert (t0 α) s.1).erase (t0 α), by
                rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem ht0, s.2]; omega⟩
          else 0).coeff α = (L s).coeff α := by
        rw [dif_pos hmem0, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← mul_assoc,
          neg_one_pow_add_cancel, one_mul]
        have hs_eq : (⟨(insert (t0 α) s.1).erase (t0 α), by
            rw [Finset.card_erase_of_mem hmem0, Finset.card_insert_of_notMem ht0, s.2]; omega⟩ :
            CechIdx m (n + 1)) = s := Subtype.ext (Finset.erase_insert ht0)
        rw [hs_eq]
      rw [hterm0] at hcoc_mul
      have hsum_neg : (∑ j : Fin m, (if hj : j ∈ s.1 then
            ((-1 : k) ^ posIn s.1 j) •
              H ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩
          else 0).coeff α) =
          -(∑ j ∈ Finset.univ.erase (t0 α), ((-1 : k) ^ posIn (insert (t0 α) s.1) (t0 α)) *
            (if hj : j ∈ insert (t0 α) s.1 then
              ((-1 : k) ^ posIn (insert (t0 α) s.1) j) •
                L ⟨(insert (t0 α) s.1).erase j, by
                  rw [Finset.card_erase_of_mem hj, Finset.card_insert_of_notMem ht0, s.2]; omega⟩
            else 0).coeff α) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (t0 α)), dif_neg ht0]
        change 0 + _ = _
        rw [zero_add, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj_ne => ?_
        have hjt0 : j ≠ t0 α := (Finset.mem_erase.mp hj_ne).1
        have hmem_iff : j ∈ insert (t0 α) s.1 ↔ j ∈ s.1 := by simp [Finset.mem_insert, hjt0]
        by_cases hj : j ∈ s.1
        · have hj' : j ∈ insert (t0 α) s.1 := hmem_iff.mpr hj
          have hnot' : t0 α ∉ s.1.erase j := fun h => ht0 (Finset.mem_of_mem_erase h)
          rw [dif_pos hj, dif_pos hj', AddMonoidAlgebra.coeff_smul_apply,
            AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, smul_eq_mul, hH_coeff, dif_pos hαS,
            dif_pos hnot']
          have hset : (⟨insert (t0 α) (s.1.erase j), by
              rw [Finset.card_insert_of_notMem hnot', Finset.card_erase_of_mem hj, s.2]; omega⟩ :
              CechIdx m (n + 1)) =
              ⟨(insert (t0 α) s.1).erase j, by
                rw [Finset.card_erase_of_mem hj', Finset.card_insert_of_notMem ht0, s.2]; omega⟩ := by
            apply Subtype.ext; ext u; simp only [Finset.mem_insert, Finset.mem_erase]
            constructor
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨Ne.symm hjt0, Or.inl rfl⟩
              · exact ⟨h1, Or.inr h2⟩
            · rintro ⟨h1, rfl | h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2⟩
          rw [hset, ← mul_assoc, ← mul_assoc, ← neg_mul]
          congr 1
          rw [← pow_add, ← pow_add]
          rcases lt_or_gt_of_ne hjt0 with hlt | hgt
          · have hp1 : posIn (insert (t0 α) s.1) j = posIn s.1 j := posIn_insert_of_gt ht0 hlt
            have hp2 : posIn (insert (t0 α) (s.1.erase j)) (t0 α) + 1 =
                posIn (insert (t0 α) s.1) (t0 α) := by
              rw [posIn_insert_self, posIn_insert_self]; exact posIn_erase_of_lt hj hlt
            rw [hp1, ← hp2]
            have : posIn (insert (t0 α) (s.1.erase j)) (t0 α) + 1 + posIn s.1 j =
                (posIn s.1 j + posIn (insert (t0 α) (s.1.erase j)) (t0 α)) + 1 := by omega
            rw [this, pow_succ]; ring
          · have hp1 : posIn (insert (t0 α) s.1) j = posIn s.1 j + 1 := posIn_insert_of_lt ht0 hgt
            have hp2 : posIn (insert (t0 α) (s.1.erase j)) (t0 α) =
                posIn (insert (t0 α) s.1) (t0 α) := by
              rw [posIn_insert_self, posIn_insert_self]; exact posIn_erase_of_gt hgt
            rw [hp1, ← hp2]
            have : posIn (insert (t0 α) (s.1.erase j)) (t0 α) + (posIn s.1 j + 1) =
                (posIn s.1 j + posIn (insert (t0 α) (s.1.erase j)) (t0 α)) + 1 := by omega
            rw [this, pow_succ]; ring
        · have hj' : j ∉ insert (t0 α) s.1 := fun h => hj (hmem_iff.mp h)
          rw [dif_neg hj, dif_neg hj']
          change (0 : k) = -(_ * (0 : k))
          simp
      rw [hsum_neg, neg_eq_iff_add_eq_zero, add_comm]
      exact hcoc_mul
  · have hL0 : (L s).coeff α = 0 := by
      by_contra hne
      apply hαS
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, Finsupp.mem_support_iff.mpr hne⟩
    rw [hL0]
    exact Finset.sum_eq_zero fun j _ => by
      by_cases hj : j ∈ s.1
      · rw [dif_pos hj, AddMonoidAlgebra.coeff_smul_apply, hH_coeff, dif_neg hαS, smul_zero]
      · rw [dif_neg hj]; rfl

/-! ### 2.3 Localized Polynomial Čech acyclicity (`H^i(X; k[X]_m) = 0` for `i < m`) -/

lemma algebraMap_poly_loc_injective (m : ℕ) :
    Function.Injective (algebraMap (PolyM k m) (LocPoly k m)) := by
  apply IsLocalization.injective (M := (homMaxIdeal k m).primeCompl) (LocPoly k m)
  intro u hu
  exact mem_nonZeroDivisors_of_ne_zero (fun h0 => hu (h0 ▸ (homMaxIdeal k m).zero_mem))

/-- Map a power of `prodSub (polyVars k m) s` into `Submonoid.powers (prodSub (locVars k m) s)`. -/
noncomputable def mapPolyPow (m : ℕ) (s : Finset (Fin m))
    (u : Submonoid.powers (prodSub (polyVars k m) s)) :
    Submonoid.powers (prodSub (locVars k m) s) :=
  ⟨algebraMap (PolyM k m) (LocPoly k m) u.1, by
    rcases u with ⟨_, n, rfl⟩
    refine ⟨n, ?_⟩
    have hprod : algebraMap (PolyM k m) (LocPoly k m) (prodSub (polyVars k m) s) =
        prodSub (locVars k m) s := by
      unfold prodSub polyVars locVars; rw [map_prod]
    rw [map_pow, hprod]⟩

/-- Map polynomial Čech cochains into localized polynomial Čech cochains directly via
`LocalizedModule.liftOn`, avoiding `LocalizedModule.lift` module-instance blowups. -/
noncomputable def polyToLocComponent (m : ℕ) (s : Finset (Fin m)) :
    LocalizedModule (Submonoid.powers (prodSub (polyVars k m) s)) (PolyM k m) →ₗ[PolyM k m]
    LocalizedModule (Submonoid.powers (prodSub (locVars k m) s)) (LocPoly k m) where
  toFun z := LocalizedModule.liftOn z
    (fun pu => LocalizedModule.mk (algebraMap (PolyM k m) (LocPoly k m) pu.1)
      (mapPolyPow (k := k) m s pu.2))
    (by
      rintro ⟨p₁, u₁⟩ ⟨p₂, u₂⟩ ⟨v, hv⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨mapPolyPow (k := k) m s v, ?_⟩
      change algebraMap (PolyM k m) (LocPoly k m) v.1 *
          (algebraMap (PolyM k m) (LocPoly k m) u₂.1 * algebraMap (PolyM k m) (LocPoly k m) p₁) =
        algebraMap (PolyM k m) (LocPoly k m) v.1 *
          (algebraMap (PolyM k m) (LocPoly k m) u₁.1 * algebraMap (PolyM k m) (LocPoly k m) p₂)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg (algebraMap (PolyM k m) (LocPoly k m)) hv)
  map_add' z₁ z₂ := by
    induction z₁ using LocalizedModule.induction_on with
    | h p₁ u₁ =>
      induction z₂ using LocalizedModule.induction_on with
      | h p₂ u₂ =>
        rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
          LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
        have hmul : mapPolyPow (k := k) m s (u₁ * u₂) =
            mapPolyPow (k := k) m s u₁ * mapPolyPow (k := k) m s u₂ :=
          Subtype.ext (map_mul _ _ _)
        rw [hmul]
        congr 1
        change algebraMap _ _ (u₂.1 * p₁ + u₁.1 * p₂) =
          algebraMap _ _ u₂.1 * algebraMap _ _ p₁ + algebraMap _ _ u₁.1 * algebraMap _ _ p₂
        rw [map_add, map_mul, map_mul]
  map_smul' r z := by
    induction z using LocalizedModule.induction_on with
    | h p u =>
      change LocalizedModule.liftOn (r • LocalizedModule.mk p u) _ _ =
        r • LocalizedModule.liftOn (LocalizedModule.mk p u) _ _
      rw [LocalizedModule.smul'_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
      symm
      rw [← algebraMap_smul (LocPoly k m), LocalizedModule.smul'_mk]
      congr 1
      exact (map_mul (algebraMap (PolyM k m) (LocPoly k m)) r p).symm

lemma polyToLocComponent_mk (m : ℕ) (s : Finset (Fin m)) (p : PolyM k m) (n : ℕ) :
    polyToLocComponent (k := k) m s
      (LocalizedModule.mk p (powMem (prodSub (polyVars k m) s) n)) =
      LocalizedModule.mk (algebraMap (PolyM k m) (LocPoly k m) p)
        (powMem (prodSub (locVars k m) s) n) := by
  dsimp only [polyToLocComponent, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LocalizedModule.liftOn_mk]
  have hprod : algebraMap (PolyM k m) (LocPoly k m) (prodSub (polyVars k m) s) =
      prodSub (locVars k m) s := by
    unfold prodSub polyVars locVars; rw [map_prod]
  have hpow : mapPolyPow (k := k) m s (powMem (prodSub (polyVars k m) s) n) =
      powMem (prodSub (locVars k m) s) n :=
    Subtype.ext (by
      change algebraMap _ _ (prodSub (polyVars k m) s ^ n) = prodSub (locVars k m) s ^ n
      rw [map_pow, hprod])
  rw [hpow]

lemma polyToLocComponent_injective (m : ℕ) (s : Finset (Fin m)) :
    Function.Injective (polyToLocComponent (k := k) m s) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using LocalizedModule.induction_on with
  | h p u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [polyToLocComponent_mk, ← LocalizedModule.zero_mk (powMem (prodSub (locVars k m) s) n),
      LocalizedModule.mk_eq] at hz
    rcases hz with ⟨v, hv⟩
    rcases eq_powMem_of_mem v with ⟨l, rfl⟩
    have hprod : algebraMap (PolyM k m) (LocPoly k m) (prodSub (polyVars k m) s) =
        prodSub (locVars k m) s := by
      unfold prodSub polyVars locVars; rw [map_prod]
    change (prodSub (locVars k m) s ^ l) * (prodSub (locVars k m) s ^ n *
        algebraMap (PolyM k m) (LocPoly k m) p) =
      (prodSub (locVars k m) s ^ l) * (prodSub (locVars k m) s ^ n * 0) at hv
    rw [mul_zero, mul_zero, ← hprod, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at hv
    have hp0 : prodSub (polyVars k m) s ^ l * (prodSub (polyVars k m) s ^ n * p) = 0 :=
      algebraMap_poly_loc_injective m (hv.trans (map_zero _).symm)
    have hne : prodSub (polyVars k m) s ≠ 0 := by
      unfold prodSub polyVars
      exact Finset.prod_ne_zero_iff.mpr fun j _ => MvPolynomial.X_ne_zero j
    have hp : p = 0 := by
      rcases mul_eq_zero.mp hp0 with h1 | h2
      · exact (pow_ne_zero l hne h1).elim
      · rcases mul_eq_zero.mp h2 with h3 | h4
        · exact (pow_ne_zero n hne h3).elim
        · exact h4
    rw [hp, LocalizedModule.zero_mk]

noncomputable def polyToLocCochain (m i : ℕ)
    (η : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) i) :
    CechCochain (LocPoly k m) (locVars k m) (LocPoly k m) i :=
  fun s => polyToLocComponent (k := k) m s.1 (η s)

lemma polyToLocCochain_comm (m i : ℕ)
    (η : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) i) :
    cechDiff (LocPoly k m) (locVars k m) (LocPoly k m) i (polyToLocCochain m i η) =
      polyToLocCochain m (i + 1) (cechDiff (PolyM k m) (polyVars k m) (PolyM k m) i η) := by
  funext s
  change (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : LocPoly k m) ^ posIn s.1 j) • cechLocMap (locVars k m) hj
        (polyToLocComponent m (s.1.erase j) (η ⟨s.1.erase j, _⟩))
    else 0) =
    polyToLocComponent m s.1 (∑ j : Fin m, if hj : j ∈ s.1 then
      ((-1 : PolyM k m) ^ posIn s.1 j) • cechLocMap (polyVars k m) hj (η ⟨s.1.erase j, _⟩)
    else 0)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ s.1
  · rw [dif_pos hj, dif_pos hj]
    have hsm : polyToLocComponent (k := k) m s.1
          (((-1 : PolyM k m) ^ posIn s.1 j) • cechLocMap (polyVars k m) hj
            (η ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩)) =
        ((-1 : LocPoly k m) ^ posIn s.1 j) • polyToLocComponent (k := k) m s.1
          (cechLocMap (polyVars k m) hj
            (η ⟨s.1.erase j, by rw [Finset.card_erase_of_mem hj, s.2]; omega⟩)) := by
      rw [map_smul, ← algebraMap_smul (LocPoly k m), map_pow, map_neg, map_one]
    rw [hsm]
    congr 1
    generalize η ⟨s.1.erase j, _⟩ = z
    induction z using LocalizedModule.induction_on with
    | h p u =>
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      rw [polyToLocComponent_mk, cechLocMap_mk, cechLocMap_mk, polyToLocComponent_mk]
      change LocalizedModule.mk (locVars k m j ^ n * algebraMap _ _ p) _ =
        LocalizedModule.mk (algebraMap _ _ (polyVars k m j ^ n * p)) _
      rw [map_mul, map_pow]; rfl
  · rw [dif_neg hj, dif_neg hj, map_zero]

lemma locPoly_cech_zero_eq_zero {m : ℕ} (hm : 0 < m)
    (η : CechCochain (LocPoly k m) (locVars k m) (LocPoly k m) 0)
    (hη : cechDiff (LocPoly k m) (locVars k m) (LocPoly k m) 0 η = 0) :
    η = 0 := by
  let s0 : CechIdx m 0 := ⟨∅, Finset.card_empty⟩
  have hrep : ∃ (p : PolyM k m) (u : (homMaxIdeal k m).primeCompl),
      η s0 = LocalizedModule.mk (Localization.mk p u) 1 := by
    generalize η s0 = z
    induction z using LocalizedModule.induction_on with
    | h a v =>
      induction a using Localization.induction_on with
      | H pu =>
        rcases pu with ⟨p, u⟩
        refine ⟨p, u, ?_⟩
        congr 1; apply Subtype.ext
        rcases eq_powMem_of_mem v with ⟨n, rfl⟩
        simp [powMem, s0, prodSub]
  rcases hrep with ⟨p, u, hp⟩
  let η₀ : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) 0 := fun _ =>
    LocalizedModule.mk p 1
  have hU : algebraMap (PolyM k m) (LocPoly k m) u.1 • η = polyToLocCochain m 0 η₀ := by
    funext s
    have hs : s = s0 := Subtype.ext (Finset.card_eq_zero.mp s.2)
    subst hs
    change algebraMap (PolyM k m) (LocPoly k m) u.1 • η s0 =
      polyToLocComponent m s0.1 (LocalizedModule.mk p 1)
    rw [hp, LocalizedModule.smul'_mk, ← powMem_zero (prodSub (polyVars k m) s0.1),
      polyToLocComponent_mk, powMem_zero]
    congr 1
    change Localization.mk u.1 1 * Localization.mk p u = Localization.mk p 1
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by simp)
  have hη₀ : cechDiff (PolyM k m) (polyVars k m) (PolyM k m) 0 η₀ = 0 := by
    funext t
    apply polyToLocComponent_injective m t.1
    change (polyToLocCochain m 1 (cechDiff (PolyM k m) (polyVars k m) (PolyM k m) 0 η₀)) t =
      polyToLocComponent m t.1 0
    rw [map_zero, ← polyToLocCochain_comm, ← hU, map_smul, hη, smul_zero]; rfl
  have h0 := poly_cech_zero_eq_zero hm η₀ hη₀
  have hU0 : algebraMap (PolyM k m) (LocPoly k m) u.1 • η = 0 := by
    rw [hU, h0]; funext s; exact map_zero _
  have hu_unit : IsUnit (algebraMap (PolyM k m) (LocPoly k m) u.1) :=
    IsLocalization.map_units (LocPoly k m) u
  have hinv_mul : (hu_unit.unit⁻¹ : (LocPoly k m)ˣ).val *
      algebraMap (PolyM k m) (LocPoly k m) u.1 = 1 := by
    have : ((hu_unit.unit⁻¹ * hu_unit.unit : (LocPoly k m)ˣ) : LocPoly k m) = 1 := by simp
    simpa [Units.val_mul, hu_unit.unit_spec] using this
  calc η = (1 : LocPoly k m) • η := (one_smul _ _).symm
    _ = ((hu_unit.unit⁻¹ : (LocPoly k m)ˣ).val * algebraMap (PolyM k m) (LocPoly k m) u.1) • η := by
        rw [hinv_mul]
    _ = (hu_unit.unit⁻¹ : (LocPoly k m)ˣ).val • (algebraMap (PolyM k m) (LocPoly k m) u.1 • η) :=
        mul_smul _ _ _
    _ = 0 := by rw [hU0, smul_zero]

lemma locPoly_cech_exact_succ {m n : ℕ} (hnm : n + 1 < m)
    (η : CechCochain (LocPoly k m) (locVars k m) (LocPoly k m) (n + 1))
    (hη : cechDiff (LocPoly k m) (locVars k m) (LocPoly k m) (n + 1) η = 0) :
    η ∈ LinearMap.range (cechDiff (LocPoly k m) (locVars k m) (LocPoly k m) n) := by
  classical
  have hrep : ∀ s : CechIdx m (n + 1), ∃ (p : PolyM k m) (u : (homMaxIdeal k m).primeCompl) (e : ℕ),
      η s = LocalizedModule.mk (Localization.mk p u) (powMem (prodSub (locVars k m) s.1) e) := by
    intro s
    generalize η s = z
    induction z using LocalizedModule.induction_on with
    | h a v =>
      rcases eq_powMem_of_mem v with ⟨e, rfl⟩
      induction a using Localization.induction_on with
      | H pu => rcases pu with ⟨p, u⟩; exact ⟨p, u, e, rfl⟩
  choose ps us es hps using hrep
  let U : (homMaxIdeal k m).primeCompl := ∏ s : CechIdx m (n + 1), us s
  let η₀ : CechCochain (PolyM k m) (polyVars k m) (PolyM k m) (n + 1) := fun s =>
    LocalizedModule.mk ((∏ t ∈ Finset.univ.erase s, (us t).1) * ps s)
      (powMem (prodSub (polyVars k m) s.1) (es s))
  have hU : algebraMap (PolyM k m) (LocPoly k m) U.1 • η = polyToLocCochain m (n + 1) η₀ := by
    funext s
    change algebraMap (PolyM k m) (LocPoly k m) U.1 • η s = polyToLocComponent m s.1 (η₀ s)
    rw [hps s, LocalizedModule.smul'_mk, polyToLocComponent_mk]
    refine congrArg (fun a => LocalizedModule.mk a (powMem (prodSub (locVars k m) s.1) (es s))) ?_
    have hUval : U.1 = (us s).1 * ∏ t ∈ Finset.univ.erase s, (us t).1 := by
      simp only [U, Submonoid.coe_finsetProd]
      exact (Finset.mul_prod_erase Finset.univ (fun t => (us t).1) (Finset.mem_univ s)).symm
    change Localization.mk U.1 1 * Localization.mk (ps s) (us s) =
      Localization.mk ((∏ t ∈ Finset.univ.erase s, (us t).1) * ps s) 1
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by simp [hUval]; ring)
  have hη₀ : cechDiff (PolyM k m) (polyVars k m) (PolyM k m) (n + 1) η₀ = 0 := by
    funext t
    apply polyToLocComponent_injective m t.1
    change (polyToLocCochain m (n + 2)
      (cechDiff (PolyM k m) (polyVars k m) (PolyM k m) (n + 1) η₀)) t = polyToLocComponent m t.1 0
    rw [map_zero, ← polyToLocCochain_comm, ← hU, map_smul, hη, smul_zero]; rfl
  obtain ⟨θ₀, hθ₀⟩ := poly_cech_exact_succ hnm η₀ hη₀
  have hu_unit : IsUnit (algebraMap (PolyM k m) (LocPoly k m) U.1) :=
    IsLocalization.map_units (LocPoly k m) U
  have hinv_mul : (hu_unit.unit⁻¹ : (LocPoly k m)ˣ).val *
      algebraMap (PolyM k m) (LocPoly k m) U.1 = 1 := by
    have : ((hu_unit.unit⁻¹ * hu_unit.unit : (LocPoly k m)ˣ) : LocPoly k m) = 1 := by simp
    simpa [Units.val_mul, hu_unit.unit_spec] using this
  refine ⟨(hu_unit.unit⁻¹ : (LocPoly k m)ˣ).val • polyToLocCochain m n θ₀, ?_⟩
  rw [map_smul, polyToLocCochain_comm, hθ₀, ← hU, smul_smul, hinv_mul, one_smul]

/-! ### 2.4 Top cohomology `H^m(X; k[X]_m)` is NOT finitely generated (`m ≥ 1`) -/

lemma pow_smul_eq_zero_of_fg {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (x : R) (hfin : Module.Finite R M) (hkill : ∀ m : M, ∃ N : ℕ, x ^ N • m = 0) :
    ∃ N : ℕ, ∀ m : M, x ^ N • m = 0 := by
  classical
  obtain ⟨G, hG⟩ := hfin.fg_top
  choose Ns hNs using fun g : {g : M // g ∈ G} => hkill g.1
  let N : ℕ := G.attach.sup Ns
  refine ⟨N, fun z => ?_⟩
  have hz : z ∈ Submodule.span R (G : Set M) := by rw [hG]; trivial
  refine Submodule.span_induction (p := fun w _ => x ^ N • w = 0) ?_ ?_ ?_ ?_ hz
  · intro g hg
    have hle : Ns ⟨g, hg⟩ ≤ N := Finset.le_sup (Finset.mem_attach G ⟨g, hg⟩)
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hNs ⟨g, hg⟩, smul_zero]
  · exact smul_zero _
  · intro w₁ w₂ _ _ h₁ h₂; rw [smul_add, h₁, h₂, add_zero]
  · intro r w _ hw; rw [smul_comm, hw, smul_zero]

lemma locPoly_top_cech_not_finite {m : ℕ} (hm : 0 < m) :
    ¬ Module.Finite (LocPoly k m)
        (CechCohomology (LocPoly k m) (locVars k m) (LocPoly k m) m) := by
  classical
  cases m with
  | zero => exact (lt_irrefl 0 hm).elim
  | succ d =>
    intro hfin
    dsimp only [CechCohomology, instAddCommGroupCechCohomology, instModuleCechCohomology] at hfin
    let Btop := (LinearMap.range (cechDiff (LocPoly k (d + 1)) (locVars k (d + 1))
        (LocPoly k (d + 1)) d)).comap
        (LinearMap.ker (cechDiff (LocPoly k (d + 1)) (locVars k (d + 1))
          (LocPoly k (d + 1)) (d + 1))).subtype
    let Htop := LinearMap.ker (cechDiff (LocPoly k (d + 1)) (locVars k (d + 1))
        (LocPoly k (d + 1)) (d + 1)) ⧸ Btop
    have hfin' : Module.Finite (LocPoly k (d + 1)) Htop := hfin
    let uTop : CechIdx (d + 1) (d + 1) := ⟨Finset.univ, Finset.card_fin (d + 1)⟩
    have huniq : ∀ s : CechIdx (d + 1) (d + 1), s = uTop := fun s =>
      Subtype.ext (Finset.eq_univ_of_card s.1 (by rw [s.2, Fintype.card_fin]))
    have hker_top : ∀ η : CechCochain (LocPoly k (d + 1)) (locVars k (d + 1))
        (LocPoly k (d + 1)) (d + 1),
        cechDiff (LocPoly k (d + 1)) (locVars k (d + 1)) (LocPoly k (d + 1)) (d + 1) η = 0 := by
      intro η
      funext t
      exfalso
      have hle : t.1.card ≤ d + 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ t.1
      omega
    let j0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    let x0 : LocPoly k (d + 1) := locVars k (d + 1) j0
    have hkill_gen : ∀ g : Htop, ∃ N : ℕ, x0 ^ N • g = 0 := by
      intro g
      induction g using Submodule.Quotient.induction_on with
      | H z =>
        rcases z with ⟨η, hη⟩
        have hrep : ∃ (a : LocPoly k (d + 1)) (N : ℕ),
            η uTop = LocalizedModule.mk a (powMem (prodSub (locVars k (d + 1)) uTop.1) N) := by
          generalize η uTop = w
          induction w using LocalizedModule.induction_on with
          | h a u => rcases eq_powMem_of_mem u with ⟨N, rfl⟩; exact ⟨a, N, rfl⟩
        rcases hrep with ⟨a, N, ha⟩
        refine ⟨N, ?_⟩
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        change x0 ^ N • η ∈
          LinearMap.range (cechDiff (LocPoly k (d + 1)) (locVars k (d + 1)) (LocPoly k (d + 1)) d)
        let r0 : CechIdx (d + 1) d := ⟨Finset.univ.erase j0, by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_fin]; omega⟩
        let θ : CechCochain (LocPoly k (d + 1)) (locVars k (d + 1)) (LocPoly k (d + 1)) d :=
          fun r => if hr : r = r0 then
            locEquivOfEq (by rw [hr])
              (LocalizedModule.mk a (powMem (prodSub (locVars k (d + 1)) r0.1) N))
          else 0
        refine ⟨θ, ?_⟩
        funext s
        rw [huniq s]
        change (∑ j : Fin (d + 1), if hj : j ∈ uTop.1 then
            ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) •
              cechLocMap (locVars k (d + 1)) hj (θ ⟨uTop.1.erase j, _⟩)
          else 0) = x0 ^ N • η uTop
        rw [Finset.sum_eq_single j0]
        · have hj0 : j0 ∈ uTop.1 := Finset.mem_univ j0
          rw [dif_pos hj0]
          have hp0 : posIn uTop.1 j0 = 0 := by
            unfold posIn
            have : uTop.1.filter (· < j0) = ∅ := by
              ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _; exact not_lt.mpr (Fin.zero_le x)
            rw [this]; rfl
          rw [hp0, pow_zero, one_smul]
          change cechLocMap (locVars k (d + 1)) hj0 (θ r0) = x0 ^ N • η uTop
          dsimp only [θ]
          rw [dif_pos rfl, locEquivOfEq_self, cechLocMap_mk, ha, LocalizedModule.smul'_mk]
        · intro j _ hjj0
          have hj : j ∈ uTop.1 := Finset.mem_univ j
          rw [dif_pos hj]
          have hne_r : (⟨uTop.1.erase j, by
              rw [Finset.card_erase_of_mem hj, uTop.2]; omega⟩ : CechIdx (d + 1) d) ≠ r0 := by
            intro heq
            have hset := congrArg Subtype.val heq
            have hj_in : j ∈ r0.1 := Finset.mem_erase.mpr ⟨hjj0, Finset.mem_univ j⟩
            rw [← hset] at hj_in
            exact Finset.notMem_erase j uTop.1 hj_in
          dsimp only [θ]
          rw [dif_neg hne_r, map_zero, smul_zero]
        · intro h; exact (h (Finset.mem_univ j0)).elim
    obtain ⟨N, hkill_all⟩ := pow_smul_eq_zero_of_fg (M := Htop) x0 hfin' hkill_gen
    let num0 : LocPoly k (d + 1) := prodSub (locVars k (d + 1)) (Finset.univ.erase j0) ^ N
    let ηTest : CechCochain (LocPoly k (d + 1)) (locVars k (d + 1)) (LocPoly k (d + 1)) (d + 1) :=
      fun s => locEquivOfEq (by rw [huniq s])
        (LocalizedModule.mk num0 (powMem (prodSub (locVars k (d + 1)) uTop.1) (N + 1)))
    have htest0 : x0 ^ N • Submodule.Quotient.mk (p := Btop) ⟨ηTest, hker_top ηTest⟩ = 0 :=
      hkill_all (Submodule.Quotient.mk (p := Btop) ⟨ηTest, hker_top ηTest⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at htest0
    rcases htest0 with ⟨θ, hθ⟩
    have hθu := congrFun hθ uTop
    change (∑ j : Fin (d + 1), if hj : j ∈ uTop.1 then
        ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) •
          cechLocMap (locVars k (d + 1)) hj (θ ⟨uTop.1.erase j, _⟩)
      else 0) = x0 ^ N • ηTest uTop at hθu
    have hrhs : x0 ^ N • ηTest uTop =
        LocalizedModule.mk (1 : LocPoly k (d + 1))
          (powMem (prodSub (locVars k (d + 1)) uTop.1) 1) := by
      dsimp only [ηTest]
      rw [locEquivOfEq_self, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, powMem, Submonoid.smul_def, smul_eq_mul, num0, x0]
      have hprod : locVars k (d + 1) j0 * prodSub (locVars k (d + 1)) (Finset.univ.erase j0) =
          prodSub (locVars k (d + 1)) uTop.1 :=
        Finset.mul_prod_erase Finset.univ (locVars k (d + 1)) (Finset.mem_univ j0)
      rw [pow_one, pow_succ, ← mul_pow, hprod]; ring
    rw [hrhs] at hθu
    have hθ_rep : ∀ j : Fin (d + 1),
        ∃ (p : PolyM k (d + 1)) (u : (homMaxIdeal k (d + 1)).primeCompl) (e : ℕ),
          θ ⟨uTop.1.erase j, by rw [Finset.card_erase_of_mem (Finset.mem_univ j), uTop.2]; omega⟩ =
            LocalizedModule.mk (Localization.mk p u)
              (powMem (prodSub (locVars k (d + 1)) (uTop.1.erase j)) e) := by
      intro j
      generalize θ ⟨uTop.1.erase j, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), uTop.2]; omega⟩ = w
      induction w using LocalizedModule.induction_on with
      | h a v =>
        rcases eq_powMem_of_mem v with ⟨e, rfl⟩
        induction a using Localization.induction_on with
        | H pu => rcases pu with ⟨p, u⟩; exact ⟨p, u, e, rfl⟩
    choose ps us es hps using hθ_rep
    let E : ℕ := (Finset.univ.sup es) + 1
    let U : (homMaxIdeal k (d + 1)).primeCompl := ∏ j : Fin (d + 1), us j
    have hterm_mk : ∀ j : Fin (d + 1),
        (if hj : j ∈ uTop.1 then
          ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) •
            cechLocMap (locVars k (d + 1)) hj
              (θ ⟨uTop.1.erase j, by rw [Finset.card_erase_of_mem hj, uTop.2]; omega⟩)
        else 0) =
        LocalizedModule.mk
          (((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) *
            (prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j)) *
            (locVars k (d + 1) j ^ es j) * Localization.mk (ps j) (us j))
          (powMem (prodSub (locVars k (d + 1)) uTop.1) E) := by
      intro j
      have hj : j ∈ uTop.1 := Finset.mem_univ j
      rw [dif_pos hj, hps j, cechLocMap_mk, LocalizedModule.smul'_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, powMem, Submonoid.smul_def, smul_eq_mul]
      have hle : es j ≤ E := le_trans (Finset.le_sup (Finset.mem_univ j)) (Nat.le_succ _)
      have hpow : prodSub (locVars k (d + 1)) uTop.1 ^ es j *
          prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j) =
          prodSub (locVars k (d + 1)) uTop.1 ^ E := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      calc prodSub (locVars k (d + 1)) uTop.1 ^ E *
            ((-1) ^ posIn uTop.1 j * (locVars k (d + 1) j ^ es j * Localization.mk (ps j) (us j)))
          = (prodSub (locVars k (d + 1)) uTop.1 ^ es j *
              prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j)) *
            ((-1) ^ posIn uTop.1 j * (locVars k (d + 1) j ^ es j * Localization.mk (ps j) (us j))) := by
              rw [hpow]
        _ = prodSub (locVars k (d + 1)) uTop.1 ^ es j *
            ((-1) ^ posIn uTop.1 j * prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j) *
              locVars k (d + 1) j ^ es j * Localization.mk (ps j) (us j)) := by ring
    rw [Finset.sum_congr rfl (fun j _ => hterm_mk j), sum_localizedModule_mk,
      LocalizedModule.mk_eq] at hθu
    rcases hθu with ⟨v, hv⟩
    rcases eq_powMem_of_mem v with ⟨L, rfl⟩
    let M : ℕ := L + E
    have hpoly_eq :
        ∑ j : Fin (d + 1),
          (((-1 : PolyM k (d + 1)) ^ posIn uTop.1 j) *
            (∏ l ∈ Finset.univ.erase j, (us l).1) * ps j *
            prodSub (polyVars k (d + 1)) (Finset.univ.erase j) ^ (M + 1 - es j)) *
            (MvPolynomial.X j : PolyM k (d + 1)) ^ (M + 1) =
        U.1 * prodSub (polyVars k (d + 1)) Finset.univ ^ M := by
      apply algebraMap_poly_loc_injective (d + 1)
      have hv' := congrArg (fun a => algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1)) U.1 * a) hv
      change algebraMap _ _ U.1 *
          (prodSub (locVars k (d + 1)) uTop.1 ^ L *
            (prodSub (locVars k (d + 1)) uTop.1 ^ 1 *
              ∑ j : Fin (d + 1),
                ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) *
                (prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j)) *
                (locVars k (d + 1) j ^ es j) * Localization.mk (ps j) (us j))) =
        algebraMap _ _ U.1 *
          (prodSub (locVars k (d + 1)) uTop.1 ^ L *
            (prodSub (locVars k (d + 1)) uTop.1 ^ E * 1)) at hv'
      have hprod_map : ∀ s : Finset (Fin (d + 1)),
          algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1)) (prodSub (polyVars k (d + 1)) s) =
            prodSub (locVars k (d + 1)) s := fun s => by
        unfold prodSub polyVars locVars; rw [map_prod]
      rw [map_sum, map_mul, map_pow, hprod_map]
      have hrhs_eq :
          algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1)) U.1 *
            (prodSub (locVars k (d + 1)) uTop.1 ^ L *
              (prodSub (locVars k (d + 1)) uTop.1 ^ E * 1)) =
          algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1)) U.1 *
            prodSub (locVars k (d + 1)) Finset.univ ^ M := by
        rw [mul_one, ← pow_add]
      rw [← hrhs_eq, ← hv', Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hU_mul : algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1)) U.1 *
          Localization.mk (ps j) (us j) =
          algebraMap (PolyM k (d + 1)) (LocPoly k (d + 1))
            ((∏ l ∈ Finset.univ.erase j, (us l).1) * ps j) := by
        have hUval : U.1 = (us j).1 * ∏ l ∈ Finset.univ.erase j, (us l).1 := by
          simp only [U, Submonoid.coe_finsetProd]
          exact (Finset.mul_prod_erase Finset.univ (fun l => (us l).1) (Finset.mem_univ j)).symm
        change Localization.mk U.1 1 * Localization.mk (ps j) (us j) =
          Localization.mk ((∏ l ∈ Finset.univ.erase j, (us l).1) * ps j) 1
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
        exact Localization.r_of_eq (by simp [hUval]; ring)
      have hle : es j ≤ E := le_trans (Finset.le_sup (Finset.mem_univ j)) (Nat.le_succ _)
      have hexp : L + 1 + (E - es j) = M + 1 - es j := by omega
      have hexp2 : M + 1 - es j + es j = M + 1 := by omega
      have hprod_split : prodSub (locVars k (d + 1)) uTop.1 =
          locVars k (d + 1) j * prodSub (locVars k (d + 1)) (Finset.univ.erase j) :=
        (Finset.mul_prod_erase Finset.univ (locVars k (d + 1)) (Finset.mem_univ j)).symm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_neg, map_one,
        hprod_map]
      change (((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j) *
          algebraMap _ _ (∏ l ∈ Finset.univ.erase j, (us l).1) *
          algebraMap _ _ (ps j) *
          prodSub (locVars k (d + 1)) (Finset.univ.erase j) ^ (M + 1 - es j)) *
          locVars k (d + 1) j ^ (M + 1) = _
      rw [mul_assoc ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j), ← map_mul, ← hU_mul]
      calc ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j *
              (algebraMap _ _ U.1 * Localization.mk (ps j) (us j)) *
              prodSub (locVars k (d + 1)) (Finset.univ.erase j) ^ (M + 1 - es j)) *
            locVars k (d + 1) j ^ (M + 1)
          = (-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j *
              (algebraMap _ _ U.1 * Localization.mk (ps j) (us j)) *
              (locVars k (d + 1) j *
                prodSub (locVars k (d + 1)) (Finset.univ.erase j)) ^ (M + 1 - es j) *
              locVars k (d + 1) j ^ es j := by
                have hpowX : locVars k (d + 1) j ^ (M + 1) =
                    locVars k (d + 1) j ^ (M + 1 - es j) * locVars k (d + 1) j ^ es j := by
                  rw [← pow_add, hexp2]
                rw [hpowX, mul_pow]; ring
        _ = (-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j *
              (algebraMap _ _ U.1 * Localization.mk (ps j) (us j)) *
              prodSub (locVars k (d + 1)) uTop.1 ^ (L + 1 + (E - es j)) *
              locVars k (d + 1) j ^ es j := by
                rw [← hprod_split, hexp]
        _ = algebraMap _ _ U.1 * (prodSub (locVars k (d + 1)) uTop.1 ^ L *
              (prodSub (locVars k (d + 1)) uTop.1 ^ 1 *
                ((-1 : LocPoly k (d + 1)) ^ posIn uTop.1 j *
                  prodSub (locVars k (d + 1)) uTop.1 ^ (E - es j) *
                  locVars k (d + 1) j ^ es j * Localization.mk (ps j) (us j)))) := by
                rw [pow_add, pow_add]; ring
    let αM : Fin (d + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => M)
    have hcoeff := congrArg (MvPolynomial.coeff αM) hpoly_eq
    have hlhs0 : MvPolynomial.coeff αM
        (∑ j : Fin (d + 1),
          (((-1 : PolyM k (d + 1)) ^ posIn uTop.1 j) *
            (∏ l ∈ Finset.univ.erase j, (us l).1) * ps j *
            prodSub (polyVars k (d + 1)) (Finset.univ.erase j) ^ (M + 1 - es j)) *
            (MvPolynomial.X j : PolyM k (d + 1)) ^ (M + 1)) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hXpow : (MvPolynomial.X j : PolyM k (d + 1)) ^ (M + 1) =
          MvPolynomial.monomial (Finsupp.single j (M + 1)) (1 : k) := by
        rw [MvPolynomial.X_pow_eq_monomial]
      rw [hXpow, MvPolynomial.coeff_mul_monomial']
      split_ifs with hle
      · exfalso
        have hj := hle j
        have hαj : αM j = M := by simp [αM]
        rw [Finsupp.single_eq_same, hαj] at hj
        omega
      · rfl
    have hrhs_ne : MvPolynomial.coeff αM
        (U.1 * prodSub (polyVars k (d + 1)) Finset.univ ^ M) =
        MvPolynomial.constantCoeff U.1 := by
      have hprodM : prodSub (polyVars k (d + 1)) Finset.univ ^ M =
          MvPolynomial.monomial αM (1 : k) := by
        apply toLaurent_injective (d + 1)
        rw [map_pow, toLaurent_prodSub, addMonoidAlgebra_single_pow, one_pow, toLaurent_monomial]
        congr 1; ext j
        simp [αM]
      rw [hprodM, MvPolynomial.coeff_mul_monomial', if_pos le_rfl, tsub_self, mul_one]
      conv_lhs => rw [U.1.as_sum]
      conv_rhs => rw [U.1.as_sum]
      rw [MvPolynomial.coeff_sum, map_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [MvPolynomial.coeff_monomial, MvPolynomial.constantCoeff_monomial]
    rw [hlhs0, hrhs_ne] at hcoeff
    have hU_mem : U.1 ∉ homMaxIdeal k (d + 1) := U.2
    exact hU_mem (by change MvPolynomial.constantCoeff U.1 = 0; exact hcoeff.symm)

end PolyCech

/-! ## Section 3: The Concrete Local Ring `R_{a,b} = (k[x₁,...,x_a, y₁,...,y_b, z] / I)_m` -/

section ConcreteRing

variable (k : Type) [Field k]

def idxX (a b : ℕ) (i : Fin a) : Fin (a + b + 1) := ⟨i.1, by omega⟩
def idxY (a b : ℕ) (j : Fin b) : Fin (a + b + 1) := ⟨a + j.1, by omega⟩
def idxZ (a b : ℕ) : Fin (a + b + 1) := ⟨a + b, by omega⟩

lemma idxX_injective (a b : ℕ) : Function.Injective (idxX a b) := by
  intro i₁ i₂ h; exact Fin.ext (by simpa [idxX] using congrArg Fin.val h)

lemma idxY_injective (a b : ℕ) : Function.Injective (idxY a b) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [idxY] at hv
  exact Fin.ext (by omega)

lemma idxX_ne_idxY (a b : ℕ) (i : Fin a) (j : Fin b) : idxX a b i ≠ idxY a b j := by
  intro h; have hv := congrArg Fin.val h; simp only [idxX, idxY] at hv; omega

lemma idxX_ne_idxZ (a b : ℕ) (i : Fin a) : idxX a b i ≠ idxZ a b := by
  intro h; have hv := congrArg Fin.val h; simp only [idxX, idxZ] at hv; omega

lemma idxY_ne_idxZ (a b : ℕ) (j : Fin b) : idxY a b j ≠ idxZ a b := by
  intro h; have hv := congrArg Fin.val h; simp only [idxY, idxZ] at hv; omega

lemma idxY_lt_iff (a b : ℕ) (j₁ j₂ : Fin b) : idxY a b j₁ < idxY a b j₂ ↔ j₁ < j₂ := by
  change a + j₁.1 < a + j₂.1 ↔ j₁.1 < j₂.1; omega

def idxXEmb (a b : ℕ) : Fin a ↪ Fin (a + b + 1) := ⟨idxX a b, idxX_injective a b⟩
def idxYEmb (a b : ℕ) : Fin b ↪ Fin (a + b + 1) := ⟨idxY a b, idxY_injective a b⟩

/-- Ideal `I_{a,b} = (x_i y_j, z x_i, z y_j, z²)` in `k[x_1,...,x_a, y_1,...,y_b, z]`. -/
noncomputable def idealAB (a b : ℕ) : Ideal (PolyM k (a + b + 1)) :=
  Ideal.span
    (((Set.range fun p : Fin a × Fin b =>
        (MvPolynomial.X (idxX a b p.1) : PolyM k (a + b + 1)) * MvPolynomial.X (idxY a b p.2)) ∪
      (Set.range fun i : Fin a =>
        (MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) * MvPolynomial.X (idxX a b i))) ∪
     ((Set.range fun j : Fin b =>
        (MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) * MvPolynomial.X (idxY a b j)) ∪
      {(MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) ^ 2}))

lemma X_idxX_mul_X_idxY_mem (a b : ℕ) (i : Fin a) (j : Fin b) :
    (MvPolynomial.X (idxX a b i) : PolyM k (a + b + 1)) * MvPolynomial.X (idxY a b j) ∈
      idealAB k a b :=
  Ideal.subset_span (Or.inl (Or.inl ⟨(i, j), rfl⟩))

lemma X_idxZ_mul_X_idxX_mem (a b : ℕ) (i : Fin a) :
    (MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) * MvPolynomial.X (idxX a b i) ∈
      idealAB k a b :=
  Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

lemma X_idxZ_mul_X_idxY_mem (a b : ℕ) (j : Fin b) :
    (MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) * MvPolynomial.X (idxY a b j) ∈
      idealAB k a b :=
  Ideal.subset_span (Or.inr (Or.inl ⟨j, rfl⟩))

lemma X_idxZ_sq_mem (a b : ℕ) :
    (MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) ^ 2 ∈ idealAB k a b :=
  Ideal.subset_span (Or.inr (Or.inr rfl))

lemma idealAB_le_homMaxIdeal (a b : ℕ) :
    idealAB k a b ≤ homMaxIdeal k (a + b + 1) := by
  rw [idealAB, Ideal.span_le]
  rintro p (((⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩) | (⟨j, rfl⟩ | hsq)))
  · change MvPolynomial.constantCoeff _ = 0; simp
  · change MvPolynomial.constantCoeff _ = 0; simp
  · change MvPolynomial.constantCoeff _ = 0; simp
  · rw [Set.mem_singleton_iff] at hsq; subst hsq
    change MvPolynomial.constantCoeff _ = 0; simp

abbrev RingQ (a b : ℕ) := PolyM k (a + b + 1) ⧸ idealAB k a b
abbrev RingR (a b : ℕ) :=
  LocalizedQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)

noncomputable def mkQ (a b : ℕ) : PolyM k (a + b + 1) →+* RingQ k a b :=
  Ideal.Quotient.mk (idealAB k a b)

noncomputable def mkR (a b : ℕ) : PolyM k (a + b + 1) →+* RingR k a b :=
  (algebraMap (RingQ k a b) (RingR k a b)).comp (mkQ k a b)

noncomputable def algK (a b : ℕ) : k →+* RingR k a b :=
  (mkR k a b).comp MvPolynomial.C

noncomputable def varR (a b : ℕ) (t : Fin (a + b + 1)) : RingR k a b :=
  mkR k a b (MvPolynomial.X t)

noncomputable def xR (a b : ℕ) (i : Fin a) : RingR k a b := varR k a b (idxX a b i)
noncomputable def yR (a b : ℕ) (j : Fin b) : RingR k a b := varR k a b (idxY a b j)
noncomputable def zR (a b : ℕ) : RingR k a b := varR k a b (idxZ a b)

lemma xR_mul_yR (a b : ℕ) (i : Fin a) (j : Fin b) :
    xR k a b i * yR k a b j = 0 := by
  unfold xR yR varR mkR mkQ
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul]
  have h0 : Ideal.Quotient.mk (idealAB k a b)
      (MvPolynomial.X (idxX a b i) * MvPolynomial.X (idxY a b j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (X_idxX_mul_X_idxY_mem k a b i j)
  rw [h0, map_zero]

lemma zR_mul_xR (a b : ℕ) (i : Fin a) : zR k a b * xR k a b i = 0 := by
  unfold zR xR varR mkR mkQ
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul]
  have h0 : Ideal.Quotient.mk (idealAB k a b)
      (MvPolynomial.X (idxZ a b) * MvPolynomial.X (idxX a b i)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (X_idxZ_mul_X_idxX_mem k a b i)
  rw [h0, map_zero]

lemma zR_mul_yR (a b : ℕ) (j : Fin b) : zR k a b * yR k a b j = 0 := by
  unfold zR yR varR mkR mkQ
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul]
  have h0 : Ideal.Quotient.mk (idealAB k a b)
      (MvPolynomial.X (idxZ a b) * MvPolynomial.X (idxY a b j)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (X_idxZ_mul_X_idxY_mem k a b j)
  rw [h0, map_zero]

lemma zR_sq (a b : ℕ) : zR k a b ^ 2 = 0 := by
  unfold zR varR mkR mkQ
  rw [RingHom.comp_apply, ← map_pow, ← map_pow]
  have h0 : Ideal.Quotient.mk (idealAB k a b) ((MvPolynomial.X (idxZ a b) : PolyM k (a + b + 1)) ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (X_idxZ_sq_mem k a b)
  rw [h0, map_zero]

lemma varR_mul_zR (a b : ℕ) (t : Fin (a + b + 1)) : varR k a b t * zR k a b = 0 := by
  by_cases h1 : t.1 < a
  · have ht : t = idxX a b ⟨t.1, h1⟩ := Fin.ext rfl
    rw [ht, mul_comm]; exact zR_mul_xR k a b ⟨t.1, h1⟩
  · by_cases h2 : t.1 < a + b
    · have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
      rw [ht, mul_comm]; exact zR_mul_yR k a b ⟨t.1 - a, by omega⟩
    · have ht : t = idxZ a b := Fin.ext (by simp [idxZ]; omega)
      rw [ht]; change zR k a b * zR k a b = 0
      rw [← pow_two]; exact zR_sq k a b

/-! ### 3.1 Projections to `k[x]_m`, `k[y]_m`, and dual numbers `k[ε]/(ε²)` -/

noncomputable def projXP (a b : ℕ) : PolyM k (a + b + 1) →+* PolyM k a :=
  (MvPolynomial.aeval (R := k) (fun t : Fin (a + b + 1) =>
    if h : t.1 < a then (MvPolynomial.X ⟨t.1, h⟩ : PolyM k a) else 0)).toRingHom

noncomputable def inclXP (a b : ℕ) : PolyM k a →+* PolyM k (a + b + 1) :=
  (MvPolynomial.rename (idxX a b)).toRingHom

noncomputable def projYP (a b : ℕ) : PolyM k (a + b + 1) →+* PolyM k b :=
  (MvPolynomial.aeval (R := k) (fun t : Fin (a + b + 1) =>
    if h : a ≤ t.1 ∧ t.1 < a + b then (MvPolynomial.X ⟨t.1 - a, by omega⟩ : PolyM k b) else 0)).toRingHom

noncomputable def inclYP (a b : ℕ) : PolyM k b →+* PolyM k (a + b + 1) :=
  (MvPolynomial.rename (idxY a b)).toRingHom

noncomputable def toDualP (a b : ℕ) : PolyM k (a + b + 1) →+* TrivSqZeroExt k k :=
  (MvPolynomial.aeval (R := k) (fun t : Fin (a + b + 1) =>
    if t = idxZ a b then TrivSqZeroExt.inr (1 : k) else 0)).toRingHom

lemma inclXP_C (a b : ℕ) (c : k) : inclXP k a b (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [inclXP]

lemma inclXP_X (a b : ℕ) (i : Fin a) :
    inclXP k a b (MvPolynomial.X i) = MvPolynomial.X (idxX a b i) := by
  simp [inclXP]

lemma inclYP_C (a b : ℕ) (c : k) : inclYP k a b (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [inclYP]

lemma inclYP_X (a b : ℕ) (j : Fin b) :
    inclYP k a b (MvPolynomial.X j) = MvPolynomial.X (idxY a b j) := by
  simp [inclYP]

lemma projXP_C (a b : ℕ) (c : k) : projXP k a b (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [projXP]

lemma projXP_X_idxX (a b : ℕ) (i : Fin a) :
    projXP k a b (MvPolynomial.X (idxX a b i)) = MvPolynomial.X i := by
  simp [projXP, idxX]

lemma projXP_X_idxY (a b : ℕ) (j : Fin b) :
    projXP k a b (MvPolynomial.X (idxY a b j)) = 0 := by
  have h : ¬ (a + j.1 < a) := by omega
  simp [projXP, idxY, h]

lemma projXP_X_idxZ (a b : ℕ) :
    projXP k a b (MvPolynomial.X (idxZ a b)) = 0 := by
  have h : ¬ (a + b < a) := by omega
  simp [projXP, idxZ, h]

lemma projXP_inclXP (a b : ℕ) (p : PolyM k a) :
    projXP k a b (inclXP k a b p) = p := by
  have h : (projXP k a b).comp (inclXP k a b) = RingHom.id (PolyM k a) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [inclXP_C, projXP_C]
    · intro i; simp [inclXP_X, projXP_X_idxX]
  exact RingHom.congr_fun h p

lemma projYP_C (a b : ℕ) (c : k) : projYP k a b (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [projYP]

lemma projYP_X_idxX (a b : ℕ) (i : Fin a) :
    projYP k a b (MvPolynomial.X (idxX a b i)) = 0 := by
  have h : ¬ (a ≤ i.1 ∧ i.1 < a + b) := by omega
  simp [projYP, idxX, h]

lemma projYP_X_idxY (a b : ℕ) (j : Fin b) :
    projYP k a b (MvPolynomial.X (idxY a b j)) = MvPolynomial.X j := by
  have h : a ≤ a + j.1 ∧ a + j.1 < a + b := by omega
  simp [projYP, idxY, h]

lemma projYP_X_idxZ (a b : ℕ) :
    projYP k a b (MvPolynomial.X (idxZ a b)) = 0 := by
  have h : ¬ (a ≤ a + b ∧ a + b < a + b) := by omega
  simp [projYP, idxZ, h]

lemma projYP_inclYP (a b : ℕ) (p : PolyM k b) :
    projYP k a b (inclYP k a b p) = p := by
  have h : (projYP k a b).comp (inclYP k a b) = RingHom.id (PolyM k b) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [inclYP_C, projYP_C]
    · intro j; simp [inclYP_X, projYP_X_idxY]
  exact RingHom.congr_fun h p

lemma constantCoeff_projXP (a b : ℕ) (p : PolyM k (a + b + 1)) :
    MvPolynomial.constantCoeff (projXP k a b p) = MvPolynomial.constantCoeff p := by
  have h : (MvPolynomial.constantCoeff (R := k) (σ := Fin a)).comp (projXP k a b) =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [projXP_C]
    · intro t
      simp only [RingHom.comp_apply, projXP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X]
      split_ifs <;> simp
  exact RingHom.congr_fun h p

lemma constantCoeff_projYP (a b : ℕ) (p : PolyM k (a + b + 1)) :
    MvPolynomial.constantCoeff (projYP k a b p) = MvPolynomial.constantCoeff p := by
  have h : (MvPolynomial.constantCoeff (R := k) (σ := Fin b)).comp (projYP k a b) =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [projYP_C]
    · intro t
      simp only [RingHom.comp_apply, projYP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X]
      split_ifs <;> simp
  exact RingHom.congr_fun h p

lemma constantCoeff_inclXP (a b : ℕ) (p : PolyM k a) :
    MvPolynomial.constantCoeff (inclXP k a b p) = MvPolynomial.constantCoeff p := by
  rw [← constantCoeff_projXP k a b, projXP_inclXP]

lemma constantCoeff_inclYP (a b : ℕ) (p : PolyM k b) :
    MvPolynomial.constantCoeff (inclYP k a b p) = MvPolynomial.constantCoeff p := by
  rw [← constantCoeff_projYP k a b, projYP_inclYP]

lemma projXP_inclYP (a b : ℕ) (p : PolyM k b) :
    projXP k a b (inclYP k a b p) = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  have h : (projXP k a b).comp (inclYP k a b) =
      MvPolynomial.C.comp (MvPolynomial.constantCoeff (R := k) (σ := Fin b)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [inclYP_C, projXP_C]
    · intro j; simp [inclYP_X, projXP_X_idxY]
  exact RingHom.congr_fun h p

lemma projYP_inclXP (a b : ℕ) (p : PolyM k a) :
    projYP k a b (inclXP k a b p) = MvPolynomial.C (MvPolynomial.constantCoeff p) := by
  have h : (projYP k a b).comp (inclXP k a b) =
      MvPolynomial.C.comp (MvPolynomial.constantCoeff (R := k) (σ := Fin a)) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [inclXP_C, projYP_C]
    · intro i; simp [inclXP_X, projYP_X_idxX]
  exact RingHom.congr_fun h p

lemma fst_toDualP (a b : ℕ) (p : PolyM k (a + b + 1)) :
    (toDualP k a b p).fst = MvPolynomial.constantCoeff p := by
  have h : (TrivSqZeroExt.fstHom k k k).toRingHom.comp (toDualP k a b) =
      MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [toDualP]
    · intro t
      simp only [RingHom.comp_apply, toDualP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X]
      split_ifs <;> simp
  exact RingHom.congr_fun h p

lemma projXP_kill_idealAB (a b : ℕ) {p : PolyM k (a + b + 1)} (hp : p ∈ idealAB k a b) :
    projXP k a b p = 0 := by
  have hle : idealAB k a b ≤ RingHom.ker (projXP k a b) := by
    rw [idealAB, Ideal.span_le]
    rintro q (((⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩) | (⟨j, rfl⟩ | hsq)))
    · simp [RingHom.mem_ker, projXP_X_idxY]
    · simp [RingHom.mem_ker, projXP_X_idxZ]
    · simp [RingHom.mem_ker, projXP_X_idxZ]
    · rw [Set.mem_singleton_iff] at hsq; subst hsq
      simp [RingHom.mem_ker, projXP_X_idxZ]
  exact hle hp

lemma projYP_kill_idealAB (a b : ℕ) {p : PolyM k (a + b + 1)} (hp : p ∈ idealAB k a b) :
    projYP k a b p = 0 := by
  have hle : idealAB k a b ≤ RingHom.ker (projYP k a b) := by
    rw [idealAB, Ideal.span_le]
    rintro q (((⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩) | (⟨j, rfl⟩ | hsq)))
    · simp [RingHom.mem_ker, projYP_X_idxX]
    · simp [RingHom.mem_ker, projYP_X_idxZ]
    · simp [RingHom.mem_ker, projYP_X_idxZ]
    · rw [Set.mem_singleton_iff] at hsq; subst hsq
      simp [RingHom.mem_ker, projYP_X_idxZ]
  exact hle hp

lemma toDualP_kill_idealAB (a b : ℕ) {p : PolyM k (a + b + 1)} (hp : p ∈ idealAB k a b) :
    toDualP k a b p = 0 := by
  have hle : idealAB k a b ≤ RingHom.ker (toDualP k a b) := by
    rw [idealAB, Ideal.span_le]
    rintro q (((⟨⟨i, j⟩, rfl⟩ | ⟨i, rfl⟩) | (⟨j, rfl⟩ | hsq)))
    · simp [RingHom.mem_ker, toDualP, idxX_ne_idxZ]
    · simp [RingHom.mem_ker, toDualP, idxX_ne_idxZ]
    · simp [RingHom.mem_ker, toDualP, idxY_ne_idxZ]
    · rw [Set.mem_singleton_iff] at hsq; subst hsq
      change toDualP k a b (MvPolynomial.X (idxZ a b) ^ 2) = 0
      rw [map_pow, pow_two]
      simp [toDualP]
  exact hle hp

noncomputable def projXQ (a b : ℕ) : RingQ k a b →+* PolyM k a :=
  Ideal.Quotient.lift (idealAB k a b) (projXP k a b) (fun _ hp => projXP_kill_idealAB k a b hp)

noncomputable def projYQ (a b : ℕ) : RingQ k a b →+* PolyM k b :=
  Ideal.Quotient.lift (idealAB k a b) (projYP k a b) (fun _ hp => projYP_kill_idealAB k a b hp)

noncomputable def toDualQ (a b : ℕ) : RingQ k a b →+* TrivSqZeroExt k k :=
  Ideal.Quotient.lift (idealAB k a b) (toDualP k a b) (fun _ hp => toDualP_kill_idealAB k a b hp)

lemma mem_homMaxIdealQuot_iff (a b : ℕ) (p : PolyM k (a + b + 1)) :
    mkQ k a b p ∈ homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b) ↔
      MvPolynomial.constantCoeff p = 0 :=
  Iff.rfl

/-- Residue map `LocPoly k m →+* k` induced by `MvPolynomial.constantCoeff`. -/
noncomputable def resLoc (m : ℕ) : LocPoly k m →+* k :=
  IsLocalization.lift (M := (homMaxIdeal k m).primeCompl)
    (g := MvPolynomial.constantCoeff (R := k) (σ := Fin m))
    (fun u => IsUnit.mk0 (MvPolynomial.constantCoeff u.1) u.2)

lemma resLoc_algebraMap (m : ℕ) (p : PolyM k m) :
    resLoc k m (algebraMap (PolyM k m) (LocPoly k m) p) = MvPolynomial.constantCoeff p :=
  IsLocalization.lift_eq _ p

lemma resLoc_mk (m : ℕ) (p : PolyM k m) (u : (homMaxIdeal k m).primeCompl) :
    resLoc k m (Localization.mk p u) =
      MvPolynomial.constantCoeff p * (MvPolynomial.constantCoeff u.1)⁻¹ := by
  have h1 : algebraMap (PolyM k m) (LocPoly k m) u.1 * Localization.mk p u =
      algebraMap (PolyM k m) (LocPoly k m) p := by
    change Localization.mk u.1 1 * Localization.mk p u = Localization.mk p 1
    rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
    exact Localization.r_of_eq (by simp)
  have h2 := congrArg (resLoc k m) h1
  rw [map_mul, resLoc_algebraMap, resLoc_algebraMap] at h2
  have hu : MvPolynomial.constantCoeff u.1 ≠ 0 := u.2
  calc resLoc k m (Localization.mk p u)
      = (MvPolynomial.constantCoeff u.1 * resLoc k m (Localization.mk p u)) *
          (MvPolynomial.constantCoeff u.1)⁻¹ := by field_simp [hu]
    _ = MvPolynomial.constantCoeff p * (MvPolynomial.constantCoeff u.1)⁻¹ := by rw [h2]

noncomputable def projXR (a b : ℕ) : RingR k a b →+* LocPoly k a :=
  IsLocalization.lift
    (M := (homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)).primeCompl)
    (g := (algebraMap (PolyM k a) (LocPoly k a)).comp (projXQ k a b))
    (fun ⟨q, hq⟩ => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hp0 : MvPolynomial.constantCoeff p ≠ 0 :=
        fun h => hq ((mem_homMaxIdealQuot_iff k a b p).mpr h)
      have hpx : projXP k a b p ∉ homMaxIdeal k a := by
        change MvPolynomial.constantCoeff (projXP k a b p) ≠ 0
        rw [constantCoeff_projXP]; exact hp0
      exact IsLocalization.map_units (LocPoly k a) (⟨projXP k a b p, hpx⟩ : (homMaxIdeal k a).primeCompl))

noncomputable def inclXR (a b : ℕ) : LocPoly k a →+* RingR k a b :=
  IsLocalization.lift (M := (homMaxIdeal k a).primeCompl)
    (g := (mkR k a b).comp (inclXP k a b))
    (fun ⟨p, hp⟩ => by
      have hp0 : MvPolynomial.constantCoeff (inclXP k a b p) ≠ 0 := by
        rw [constantCoeff_inclXP]; exact hp
      have hq : mkQ k a b (inclXP k a b p) ∉
          homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b) :=
        fun h => hp0 ((mem_homMaxIdealQuot_iff k a b _).mp h)
      exact IsLocalization.map_units (RingR k a b)
        (⟨mkQ k a b (inclXP k a b p), hq⟩ :
          (homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)).primeCompl))

noncomputable def projYR (a b : ℕ) : RingR k a b →+* LocPoly k b :=
  IsLocalization.lift
    (M := (homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)).primeCompl)
    (g := (algebraMap (PolyM k b) (LocPoly k b)).comp (projYQ k a b))
    (fun ⟨q, hq⟩ => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hp0 : MvPolynomial.constantCoeff p ≠ 0 :=
        fun h => hq ((mem_homMaxIdealQuot_iff k a b p).mpr h)
      have hpy : projYP k a b p ∉ homMaxIdeal k b := by
        change MvPolynomial.constantCoeff (projYP k a b p) ≠ 0
        rw [constantCoeff_projYP]; exact hp0
      exact IsLocalization.map_units (LocPoly k b) (⟨projYP k a b p, hpy⟩ : (homMaxIdeal k b).primeCompl))

noncomputable def inclYR (a b : ℕ) : LocPoly k b →+* RingR k a b :=
  IsLocalization.lift (M := (homMaxIdeal k b).primeCompl)
    (g := (mkR k a b).comp (inclYP k a b))
    (fun ⟨p, hp⟩ => by
      have hp0 : MvPolynomial.constantCoeff (inclYP k a b p) ≠ 0 := by
        rw [constantCoeff_inclYP]; exact hp
      have hq : mkQ k a b (inclYP k a b p) ∉
          homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b) :=
        fun h => hp0 ((mem_homMaxIdealQuot_iff k a b _).mp h)
      exact IsLocalization.map_units (RingR k a b)
        (⟨mkQ k a b (inclYP k a b p), hq⟩ :
          (homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)).primeCompl))

lemma isUnit_trivSqZeroExt_of_fst_ne_zero {x : TrivSqZeroExt k k} (hx : x.fst ≠ 0) :
    IsUnit x := by
  let y : TrivSqZeroExt k k :=
    TrivSqZeroExt.inl x.fst⁻¹ + TrivSqZeroExt.inr (-(x.fst⁻¹ * x.fst⁻¹ * x.snd))
  refine ⟨⟨x, y, ?_, ?_⟩, rfl⟩
  · apply TrivSqZeroExt.ext
    · simp [y, hx]
    · simp only [y, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, op_smul_eq_smul, smul_eq_mul]
      field_simp [hx]; ring
  · apply TrivSqZeroExt.ext
    · simp [y, hx]
    · simp only [y, TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_one, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, op_smul_eq_smul, smul_eq_mul]
      field_simp [hx]; ring

noncomputable def toDualR (a b : ℕ) : RingR k a b →+* TrivSqZeroExt k k :=
  IsLocalization.lift
    (M := (homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b)).primeCompl)
    (g := toDualQ k a b)
    (fun ⟨q, hq⟩ => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hp0 : MvPolynomial.constantCoeff p ≠ 0 :=
        fun h => hq ((mem_homMaxIdealQuot_iff k a b p).mpr h)
      apply isUnit_trivSqZeroExt_of_fst_ne_zero
      change (toDualP k a b p).fst ≠ 0
      rw [fst_toDualP]; exact hp0)

lemma projXR_mkR (a b : ℕ) (p : PolyM k (a + b + 1)) :
    projXR k a b (mkR k a b p) = algebraMap (PolyM k a) (LocPoly k a) (projXP k a b p) :=
  IsLocalization.lift_eq _ (mkQ k a b p)

lemma projYR_mkR (a b : ℕ) (p : PolyM k (a + b + 1)) :
    projYR k a b (mkR k a b p) = algebraMap (PolyM k b) (LocPoly k b) (projYP k a b p) :=
  IsLocalization.lift_eq _ (mkQ k a b p)

lemma inclXR_algebraMap (a b : ℕ) (p : PolyM k a) :
    inclXR k a b (algebraMap (PolyM k a) (LocPoly k a) p) = mkR k a b (inclXP k a b p) :=
  IsLocalization.lift_eq _ p

lemma inclYR_algebraMap (a b : ℕ) (p : PolyM k b) :
    inclYR k a b (algebraMap (PolyM k b) (LocPoly k b) p) = mkR k a b (inclYP k a b p) :=
  IsLocalization.lift_eq _ p

lemma projXR_inclXR (a b : ℕ) (u : LocPoly k a) :
    projXR k a b (inclXR k a b u) = u := by
  have h : (projXR k a b).comp (inclXR k a b) = RingHom.id (LocPoly k a) := by
    apply IsLocalization.ringHom_ext (homMaxIdeal k a).primeCompl
    apply RingHom.ext; intro p
    simp [inclXR_algebraMap, projXR_mkR, projXP_inclXP]
  exact RingHom.congr_fun h u

lemma projYR_inclYR (a b : ℕ) (v : LocPoly k b) :
    projYR k a b (inclYR k a b v) = v := by
  have h : (projYR k a b).comp (inclYR k a b) = RingHom.id (LocPoly k b) := by
    apply IsLocalization.ringHom_ext (homMaxIdeal k b).primeCompl
    apply RingHom.ext; intro p
    simp [inclYR_algebraMap, projYR_mkR, projYP_inclYP]
  exact RingHom.congr_fun h v

lemma projXR_surjective (a b : ℕ) : Function.Surjective (projXR k a b) :=
  fun u => ⟨inclXR k a b u, projXR_inclXR k a b u⟩

lemma projYR_surjective (a b : ℕ) : Function.Surjective (projYR k a b) :=
  fun v => ⟨inclYR k a b v, projYR_inclYR k a b v⟩

lemma projXR_xR (a b : ℕ) (i : Fin a) : projXR k a b (xR k a b i) = locVars k a i := by
  unfold xR varR locVars; rw [projXR_mkR, projXP_X_idxX]

lemma projYR_yR (a b : ℕ) (j : Fin b) : projYR k a b (yR k a b j) = locVars k b j := by
  unfold yR varR locVars; rw [projYR_mkR, projYP_X_idxY]

lemma inclXR_locVars (a b : ℕ) (i : Fin a) : inclXR k a b (locVars k a i) = xR k a b i := by
  unfold locVars xR varR; rw [inclXR_algebraMap, inclXP_X]

lemma inclYR_locVars (a b : ℕ) (j : Fin b) : inclYR k a b (locVars k b j) = yR k a b j := by
  unfold locVars yR varR; rw [inclYR_algebraMap, inclYP_X]

lemma projXR_algK (a b : ℕ) (c : k) :
    projXR k a b (algK k a b c) = algebraMap (PolyM k a) (LocPoly k a) (MvPolynomial.C c) := by
  unfold algK; rw [RingHom.comp_apply, projXR_mkR, projXP_C]

lemma toDualR_zR (a b : ℕ) : toDualR k a b (zR k a b) = TrivSqZeroExt.inr (1 : k) := by
  unfold zR varR mkR mkQ toDualR
  rw [RingHom.comp_apply, IsLocalization.lift_eq]
  simp [toDualQ, toDualP]

lemma zR_ne_zero (a b : ℕ) : zR k a b ≠ 0 := by
  intro h
  have h1 := congrArg (fun r => (toDualR k a b r).snd) h
  rw [toDualR_zR, map_zero, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h1
  exact one_ne_zero h1

noncomputable def resR (a b : ℕ) : RingR k a b →+* k :=
  (resLoc k a).comp (projXR k a b)

lemma resR_mkR (a b : ℕ) (p : PolyM k (a + b + 1)) :
    resR k a b (mkR k a b p) = MvPolynomial.constantCoeff p := by
  simp [resR, projXR_mkR, resLoc_algebraMap, constantCoeff_projXP]

/-! ### 3.2 Monomial splitting modulo `idealAB`, maximal ideal, kernels, and fiber lifting -/

lemma monomial_mul_factor_of_ne {n : ℕ} (d : Fin n →₀ ℕ) (c : k) {t₁ t₂ : Fin n}
    (hne : t₁ ≠ t₂) (h1 : 1 ≤ d t₁) (h2 : 1 ≤ d t₂) :
    ∃ q : PolyM k n, MvPolynomial.monomial d c = q * (MvPolynomial.X t₁ * MvPolynomial.X t₂) := by
  let d' : Fin n →₀ ℕ := d - Finsupp.single t₁ 1 - Finsupp.single t₂ 1
  refine ⟨MvPolynomial.monomial d' c, ?_⟩
  have hX : (MvPolynomial.X t₁ : PolyM k n) * MvPolynomial.X t₂ =
      MvPolynomial.monomial (Finsupp.single t₁ 1 + Finsupp.single t₂ 1) (1 : k) := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [hX, MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun e => MvPolynomial.monomial e c) ?_
  ext t
  simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
  by_cases ht1 : t = t₁
  · subst ht1; simp [hne]; omega
  · by_cases ht2 : t = t₂
    · subst ht2; simp [Ne.symm hne]; omega
    · simp [ht1, ht2]

lemma monomial_mul_sq_of_two_le {n : ℕ} (d : Fin n →₀ ℕ) (c : k) {t : Fin n} (h : 2 ≤ d t) :
    ∃ q : PolyM k n, MvPolynomial.monomial d c = q * (MvPolynomial.X t : PolyM k n) ^ 2 := by
  let d' : Fin n →₀ ℕ := d - Finsupp.single t 2
  refine ⟨MvPolynomial.monomial d' c, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun e => MvPolynomial.monomial e c) ?_
  ext s
  simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
  by_cases hs : s = t
  · subst hs; simp; omega
  · simp [hs]

lemma poly_split_monomial_mem_idealAB (a b : ℕ) (d : Fin (a + b + 1) →₀ ℕ) (c : k) :
    let m : PolyM k (a + b + 1) := MvPolynomial.monomial d c
    m - (inclXP k a b (projXP k a b m) + inclYP k a b (projYP k a b m) -
        MvPolynomial.C (MvPolynomial.constantCoeff m) +
        MvPolynomial.C (m.coeff (Finsupp.single (idxZ a b) 1)) * MvPolynomial.X (idxZ a b)) ∈
      idealAB k a b := by
  intro m
  have hproj_mon : ∀ (f : PolyM k (a + b + 1) →+* PolyM k a),
      (∃ t ∈ d.support, f (MvPolynomial.X t) = 0) → f m = 0 := by
    rintro f ⟨t, ht, hft⟩
    rw [show m = MvPolynomial.C c * ∏ s ∈ d.support, MvPolynomial.X s ^ d s from
      MvPolynomial.monomial_eq, map_mul, map_prod]
    have hpos : d t ≠ 0 := Finsupp.mem_support_iff.mp ht
    have hprod0 : (∏ s ∈ d.support, f (MvPolynomial.X s ^ d s)) = 0 :=
      Finset.prod_eq_zero ht (by rw [map_pow, hft, zero_pow hpos])
    rw [hprod0, mul_zero]
  have hprojY_mon : ∀ (f : PolyM k (a + b + 1) →+* PolyM k b),
      (∃ t ∈ d.support, f (MvPolynomial.X t) = 0) → f m = 0 := by
    rintro f ⟨t, ht, hft⟩
    rw [show m = MvPolynomial.C c * ∏ s ∈ d.support, MvPolynomial.X s ^ d s from
      MvPolynomial.monomial_eq, map_mul, map_prod]
    have hpos : d t ≠ 0 := Finsupp.mem_support_iff.mp ht
    have hprod0 : (∏ s ∈ d.support, f (MvPolynomial.X s ^ d s)) = 0 :=
      Finset.prod_eq_zero ht (by rw [map_pow, hft, zero_pow hpos])
    rw [hprod0, mul_zero]
  by_cases hz2 : 2 ≤ d (idxZ a b)
  · obtain ⟨q, hq⟩ := monomial_mul_sq_of_two_le k d c hz2
    have hm_mem : m ∈ idealAB k a b := by
      rw [show m = q * MvPolynomial.X (idxZ a b) ^ 2 from hq]
      exact (idealAB k a b).mul_mem_left q (X_idxZ_sq_mem k a b)
    have hpx : projXP k a b m = 0 := projXP_kill_idealAB k a b hm_mem
    have hpy : projYP k a b m = 0 := projYP_kill_idealAB k a b hm_mem
    have hc0 : MvPolynomial.constantCoeff m = 0 := idealAB_le_homMaxIdeal k a b hm_mem
    have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f (idxZ a b)) heq
      simp at this; omega
    simpa [hpx, hpy, hc0, hcz] using hm_mem
  · by_cases hz1 : d (idxZ a b) = 1
    · by_cases hother : ∃ t : Fin (a + b + 1), t ≠ idxZ a b ∧ 1 ≤ d t
      · rcases hother with ⟨t, htz, hdt⟩
        have hm_mem : m ∈ idealAB k a b := by
          obtain ⟨q, hq⟩ := monomial_mul_factor_of_ne k d c (Ne.symm htz) (by omega) hdt
          rw [show m = q * (MvPolynomial.X (idxZ a b) * MvPolynomial.X t) from hq]
          by_cases hta : t.1 < a
          · have ht : t = idxX a b ⟨t.1, hta⟩ := Fin.ext rfl
            rw [ht]; exact (idealAB k a b).mul_mem_left q (X_idxZ_mul_X_idxX_mem k a b ⟨t.1, hta⟩)
          · have htb : t.1 < a + b := by
              have hlt := t.2; have hne : t.1 ≠ a + b := fun h => htz (Fin.ext h); omega
            have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
            rw [ht]; exact (idealAB k a b).mul_mem_left q (X_idxZ_mul_X_idxY_mem k a b ⟨t.1 - a, by omega⟩)
        have hpx : projXP k a b m = 0 := projXP_kill_idealAB k a b hm_mem
        have hpy : projYP k a b m = 0 := projYP_kill_idealAB k a b hm_mem
        have hc0 : MvPolynomial.constantCoeff m = 0 := idealAB_le_homMaxIdeal k a b hm_mem
        have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f t) heq
          simp [htz] at this; omega
        simpa [hpx, hpy, hc0, hcz] using hm_mem
      · push Not at hother
        have hd_eq : d = Finsupp.single (idxZ a b) 1 := by
          ext t
          by_cases ht : t = idxZ a b
          · subst ht; simp [hz1]
          · have := hother t ht; simp [ht]; omega
        have hm_eq : m = MvPolynomial.C c * MvPolynomial.X (idxZ a b) := by
          change MvPolynomial.monomial d c = _
          rw [hd_eq, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
        have hpx : projXP k a b m = 0 := by rw [hm_eq, map_mul, projXP_X_idxZ, mul_zero]
        have hpy : projYP k a b m = 0 := by rw [hm_eq, map_mul, projYP_X_idxZ, mul_zero]
        have hc0 : MvPolynomial.constantCoeff m = 0 := by rw [hm_eq]; simp
        have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = c := by
          change (MvPolynomial.monomial d c).coeff _ = c
          rw [hd_eq, MvPolynomial.coeff_monomial, if_pos rfl]
        rw [hpx, hpy, hc0, hcz, map_zero, map_zero, map_zero, zero_add, sub_zero, zero_add,
          ← hm_eq, sub_self]
        exact (idealAB k a b).zero_mem
    · have hz0 : d (idxZ a b) = 0 := by omega
      by_cases hx : ∃ i : Fin a, 1 ≤ d (idxX a b i)
      · by_cases hy : ∃ j : Fin b, 1 ≤ d (idxY a b j)
        · rcases hx with ⟨i, hi⟩; rcases hy with ⟨j, hj⟩
          obtain ⟨q, hq⟩ := monomial_mul_factor_of_ne k d c (idxX_ne_idxY a b i j) hi hj
          have hm_mem : m ∈ idealAB k a b := by
            rw [show m = q * (MvPolynomial.X (idxX a b i) * MvPolynomial.X (idxY a b j)) from hq]
            exact (idealAB k a b).mul_mem_left q (X_idxX_mul_X_idxY_mem k a b i j)
          have hpx : projXP k a b m = 0 := projXP_kill_idealAB k a b hm_mem
          have hpy : projYP k a b m = 0 := projYP_kill_idealAB k a b hm_mem
          have hc0 : MvPolynomial.constantCoeff m = 0 := idealAB_le_homMaxIdeal k a b hm_mem
          have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f (idxZ a b)) heq
            simp [hz0] at this
          simpa [hpx, hpy, hc0, hcz] using hm_mem
        · push Not at hy
          rcases hx with ⟨i₀, hi₀⟩
          let dx : Fin a →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => d (idxX a b i))
          have hm_incl : inclXP k a b (MvPolynomial.monomial dx c) = m := by
            change MvPolynomial.rename (idxX a b) (MvPolynomial.monomial dx c) = m
            rw [MvPolynomial.rename_monomial]
            refine congrArg (fun e => MvPolynomial.monomial e c) ?_
            ext t
            by_cases hta : t.1 < a
            · have ht : t = idxX a b ⟨t.1, hta⟩ := Fin.ext rfl
              rw [ht, Finsupp.mapDomain_apply (idxX_injective a b)]
              simp [dx]
            · have hnot : t ∉ Set.range (idxX a b) := by
                rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [idxX] at this; omega
              rw [Finsupp.mapDomain_notin_range _ _ hnot]
              by_cases htb : t.1 < a + b
              · have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
                rw [ht]; have := hy ⟨t.1 - a, by omega⟩; omega
              · have ht : t = idxZ a b := Fin.ext (by simp [idxZ]; omega)
                rw [ht, hz0]
          have hpx : inclXP k a b (projXP k a b m) = m := by
            rw [← hm_incl, projXP_inclXP]
          have hpy : projYP k a b m = 0 :=
            hprojY_mon (projYP k a b) ⟨idxX a b i₀, Finsupp.mem_support_iff.mpr (by omega),
              projYP_X_idxX k a b i₀⟩
          have hc0 : MvPolynomial.constantCoeff m = 0 := by
            rw [← constantCoeff_projYP k a b, hpy, map_zero]
          have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f (idxZ a b)) heq
            simp [hz0] at this
          simp [hpx, hpy, hc0, hcz]
      · push Not at hx
        by_cases hy : ∃ j : Fin b, 1 ≤ d (idxY a b j)
        · rcases hy with ⟨j₀, hj₀⟩
          let dy : Fin b →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => d (idxY a b j))
          have hm_incl : inclYP k a b (MvPolynomial.monomial dy c) = m := by
            change MvPolynomial.rename (idxY a b) (MvPolynomial.monomial dy c) = m
            rw [MvPolynomial.rename_monomial]
            refine congrArg (fun e => MvPolynomial.monomial e c) ?_
            ext t
            by_cases htb : a ≤ t.1 ∧ t.1 < a + b
            · have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
              rw [ht, Finsupp.mapDomain_apply (idxY_injective a b)]
              simp [dy]
            · have hnot : t ∉ Set.range (idxY a b) := by
                rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp [idxY] at this; omega
              rw [Finsupp.mapDomain_notin_range _ _ hnot]
              by_cases hta : t.1 < a
              · have ht : t = idxX a b ⟨t.1, hta⟩ := Fin.ext rfl
                rw [ht]; have := hx ⟨t.1, hta⟩; omega
              · have ht : t = idxZ a b := Fin.ext (by simp [idxZ]; omega)
                rw [ht, hz0]
          have hpy : inclYP k a b (projYP k a b m) = m := by
            rw [← hm_incl, projYP_inclYP]
          have hpx : projXP k a b m = 0 :=
            hproj_mon (projXP k a b) ⟨idxY a b j₀, Finsupp.mem_support_iff.mpr (by omega),
              projXP_X_idxY k a b j₀⟩
          have hc0 : MvPolynomial.constantCoeff m = 0 := by
            rw [← constantCoeff_projXP k a b, hpx, map_zero]
          have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f (idxZ a b)) heq
            simp [hz0] at this
          simp [hpx, hpy, hc0, hcz]
        · push Not at hy
          have hd0 : d = 0 := by
            ext t
            simp only [Finsupp.coe_zero, Pi.zero_apply]
            by_cases hta : t.1 < a
            · have ht : t = idxX a b ⟨t.1, hta⟩ := Fin.ext rfl
              rw [ht]; have := hx ⟨t.1, hta⟩; omega
            · by_cases htb : t.1 < a + b
              · have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
                rw [ht]; have := hy ⟨t.1 - a, by omega⟩; omega
              · have ht : t = idxZ a b := Fin.ext (by simp [idxZ]; omega)
                rw [ht, hz0]
          have hm_C : m = MvPolynomial.C c := by
            change MvPolynomial.monomial d c = MvPolynomial.C c
            rw [hd0, MvPolynomial.monomial_zero']
          have hcz : m.coeff (Finsupp.single (idxZ a b) 1) = 0 := by
            change (MvPolynomial.monomial d c).coeff _ = 0
            rw [hd0, MvPolynomial.coeff_monomial, if_neg]
            intro heq
            have := congrArg (fun f : Fin (a + b + 1) →₀ ℕ => f (idxZ a b)) heq
            simp at this
          rw [hcz, hm_C, projXP_C, projYP_C, MvPolynomial.constantCoeff_C, inclXP_C, inclYP_C]
          simp

lemma poly_split_mem_idealAB (a b : ℕ) (p : PolyM k (a + b + 1)) :
    p - (inclXP k a b (projXP k a b p) + inclYP k a b (projYP k a b p) -
        MvPolynomial.C (MvPolynomial.constantCoeff p) +
        MvPolynomial.C (p.coeff (Finsupp.single (idxZ a b) 1)) * MvPolynomial.X (idxZ a b)) ∈
      idealAB k a b := by
  have heq :
      p - (inclXP k a b (projXP k a b p) + inclYP k a b (projYP k a b p) -
          MvPolynomial.C (MvPolynomial.constantCoeff p) +
          MvPolynomial.C (p.coeff (Finsupp.single (idxZ a b) 1)) * MvPolynomial.X (idxZ a b)) =
      ∑ d ∈ p.support,
        (MvPolynomial.monomial d (p.coeff d) -
          (inclXP k a b (projXP k a b (MvPolynomial.monomial d (p.coeff d))) +
            inclYP k a b (projYP k a b (MvPolynomial.monomial d (p.coeff d))) -
            MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.monomial d (p.coeff d))) +
            MvPolynomial.C ((MvPolynomial.monomial d (p.coeff d)).coeff (Finsupp.single (idxZ a b) 1)) *
              MvPolynomial.X (idxZ a b))) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
  rw [heq]
  exact Submodule.sum_mem _ fun d _ => poly_split_monomial_mem_idealAB k a b d (p.coeff d)

lemma mkR_split (a b : ℕ) (p : PolyM k (a + b + 1)) :
    mkR k a b p =
      mkR k a b (inclXP k a b (projXP k a b p)) + mkR k a b (inclYP k a b (projYP k a b p)) -
        algK k a b (MvPolynomial.constantCoeff p) +
        algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)) * zR k a b := by
  have hmem := poly_split_mem_idealAB k a b p
  have h0 : mkR k a b (p - (inclXP k a b (projXP k a b p) + inclYP k a b (projYP k a b p) -
      MvPolynomial.C (MvPolynomial.constantCoeff p) +
      MvPolynomial.C (p.coeff (Finsupp.single (idxZ a b) 1)) * MvPolynomial.X (idxZ a b))) = 0 := by
    unfold mkR mkQ
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, sub_eq_zero] at h0
  simpa only [map_add, map_sub, map_mul, algK, zR, varR, RingHom.comp_apply] using h0

lemma mkR_split_of_constantCoeff_eq_zero (a b : ℕ) {p : PolyM k (a + b + 1)}
    (hc0 : MvPolynomial.constantCoeff p = 0) :
    mkR k a b p =
      mkR k a b (inclXP k a b (projXP k a b p)) + mkR k a b (inclYP k a b (projYP k a b p)) +
        algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)) * zR k a b := by
  have hmem := poly_split_mem_idealAB k a b p
  rw [hc0, map_zero, sub_zero] at hmem
  have h0 : mkR k a b (p - (inclXP k a b (projXP k a b p) + inclYP k a b (projYP k a b p) +
      MvPolynomial.C (p.coeff (Finsupp.single (idxZ a b) 1)) * MvPolynomial.X (idxZ a b))) = 0 := by
    unfold mkR mkQ
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero]
  rw [map_sub, sub_eq_zero] at h0
  simpa only [map_add, map_mul, algK, zR, varR, RingHom.comp_apply] using h0

lemma span_X_eq_homMaxIdeal (m : ℕ) :
    Ideal.span (Set.range (MvPolynomial.X : Fin m → PolyM k m)) = homMaxIdeal k m := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    change MvPolynomial.constantCoeff (MvPolynomial.X j : PolyM k m) = 0
    simp
  · intro p hp
    change MvPolynomial.constantCoeff p = 0 at hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun d _ => ?_
    by_cases hd : d = 0
    · subst hd
      have hc0 : p.coeff 0 = 0 := by
        have h : MvPolynomial.constantCoeff p = p.coeff 0 := by
          conv_lhs => rw [p.as_sum]
          rw [map_sum]
          by_cases h0 : (0 : Fin m →₀ ℕ) ∈ p.support
          · rw [Finset.sum_eq_single 0]
            · rw [MvPolynomial.constantCoeff_monomial, if_pos rfl]
            · intro e _ he; rw [MvPolynomial.constantCoeff_monomial, if_neg he]
            · intro h; exact (h h0).elim
          · have hzero : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
            rw [hzero]
            exact Finset.sum_eq_zero fun e he => by
              have hne : e ≠ 0 := fun h => h0 (h ▸ he)
              rw [MvPolynomial.constantCoeff_monomial, if_neg hne]
        rw [← h, hp]
      rw [hc0, map_zero]; exact Ideal.zero_mem _
    · have hex : ∃ j : Fin m, 1 ≤ d j := by
        by_contra hall; push Not at hall
        apply hd; ext j
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        have := hall j; omega
      rcases hex with ⟨j, hj⟩
      let d' : Fin m →₀ ℕ := d - Finsupp.single j 1
      have hmon : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.monomial d' (p.coeff d) * MvPolynomial.X j := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        refine congrArg (fun e => MvPolynomial.monomial e (p.coeff d)) ?_
        ext l
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
        by_cases hlj : l = j
        · subst hlj; simp; omega
        · simp [hlj]
      rw [hmon]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

lemma mem_maximalIdeal_ringR_iff (a b : ℕ) (r : RingR k a b) :
    r ∈ IsLocalRing.maximalIdeal (RingR k a b) ↔ resR k a b r = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hnu
    by_contra hne
    apply hnu
    induction r using Localization.induction_on with
    | H qu =>
      rcases qu with ⟨q, u⟩
      dsimp only at hne ⊢
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hq_not : mkQ k a b p ∉
          homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b) := by
        intro hmem
        apply hne
        have hp0 : MvPolynomial.constantCoeff p = 0 := (mem_homMaxIdealQuot_iff k a b p).mp hmem
        have hmul : algebraMap (RingQ k a b) (RingR k a b) u.1 *
            Localization.mk (mkQ k a b p) u = mkR k a b p := by
          change Localization.mk u.1 1 * Localization.mk (mkQ k a b p) u =
            Localization.mk (mkQ k a b p) 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by simp)
        have hres := congrArg (resR k a b) hmul
        rw [map_mul, resR_mkR, hp0] at hres
        have hu_ne : resR k a b (algebraMap (RingQ k a b) (RingR k a b) u.1) ≠ 0 := by
          obtain ⟨pu, hpu⟩ := Ideal.Quotient.mk_surjective u.1
          rw [← hpu]
          change resR k a b (mkR k a b pu) ≠ 0
          rw [resR_mkR]
          intro h0; exact u.2 (hpu ▸ (mem_homMaxIdealQuot_iff k a b pu).mpr h0)
        exact (mul_eq_zero.mp hres).resolve_left hu_ne
      let inv : RingR k a b := Localization.mk u.1 ⟨mkQ k a b p, hq_not⟩
      refine ⟨⟨Localization.mk (mkQ k a b p) u, inv, ?_, ?_⟩, rfl⟩
      · dsimp only [inv]
        rw [← Localization.mk_one, Localization.mk_mul, Localization.mk_eq_mk_iff]
        exact Localization.r_of_eq (by simp [mul_comm])
      · dsimp only [inv]
        rw [← Localization.mk_one, Localization.mk_mul, Localization.mk_eq_mk_iff]
        exact Localization.r_of_eq (by simp [mul_comm])
  · intro h0 hu
    have h1 := hu.map (resR k a b)
    rw [h0] at h1
    exact not_isUnit_zero h1

lemma span_varR_eq_maximalIdeal (a b : ℕ) :
    Ideal.span (Set.range (varR k a b)) = IsLocalRing.maximalIdeal (RingR k a b) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    change varR k a b t ∈ IsLocalRing.maximalIdeal (RingR k a b)
    rw [mem_maximalIdeal_ringR_iff]
    change resR k a b (mkR k a b (MvPolynomial.X t)) = 0
    rw [resR_mkR]; simp
  · intro r hr
    rw [mem_maximalIdeal_ringR_iff] at hr
    induction r using Localization.induction_on with
    | H qu =>
      rcases qu with ⟨q, u⟩
      dsimp only at hr ⊢
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      change resR k a b (Localization.mk (mkQ k a b p) u) = 0 at hr
      have hmul : algebraMap (RingQ k a b) (RingR k a b) u.1 *
          Localization.mk (mkQ k a b p) u = mkR k a b p := by
        change Localization.mk u.1 1 * Localization.mk (mkQ k a b p) u =
          Localization.mk (mkQ k a b p) 1
        rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
        exact Localization.r_of_eq (by simp)
      have hp0 : MvPolynomial.constantCoeff p = 0 := by
        have := congrArg (resR k a b) hmul
        rw [map_mul, hr, mul_zero, resR_mkR] at this
        exact this.symm
      have hp_mem : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin (a + b + 1) → PolyM k (a + b + 1))) := by
        rw [span_X_eq_homMaxIdeal]; exact hp0
      have hmk_mem : mkR k a b p ∈ Ideal.span (Set.range (varR k a b)) := by
        refine Submodule.span_induction
          (p := fun x _ => mkR k a b x ∈ Ideal.span (Set.range (varR k a b))) ?_
          (by rw [map_zero]; exact Ideal.zero_mem _)
          (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Ideal.add_mem _ h1 h2)
          (fun c x _ hx => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx) hp_mem
        rintro _ ⟨t, rfl⟩
        exact Ideal.subset_span ⟨t, rfl⟩
      have hu_unit : IsUnit (algebraMap (RingQ k a b) (RingR k a b) u.1) :=
        IsLocalization.map_units (RingR k a b) u
      have hinv : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val * mkR k a b p =
          Localization.mk (mkQ k a b p) u := by
        rw [← hmul, ← mul_assoc]
        have : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val *
            algebraMap (RingQ k a b) (RingR k a b) u.1 = 1 := by
          have h1 : ((hu_unit.unit⁻¹ * hu_unit.unit : (RingR k a b)ˣ) : RingR k a b) = 1 := by simp
          simpa [Units.val_mul, hu_unit.unit_spec] using h1
        rw [this, one_mul]
      change Localization.mk (mkQ k a b p) u ∈ Ideal.span (Set.range (varR k a b))
      rw [← hinv]
      exact Ideal.mul_mem_left _ _ hmk_mem

lemma mul_zR_eq_zero_of_mem_maximalIdeal (a b : ℕ) {r : RingR k a b}
    (hr : r ∈ IsLocalRing.maximalIdeal (RingR k a b)) :
    r * zR k a b = 0 := by
  rw [← span_varR_eq_maximalIdeal] at hr
  refine Submodule.span_induction (p := fun x _ => x * zR k a b = 0) ?_ (zero_mul _)
    (fun _ _ _ _ h1 h2 => by rw [add_mul, h1, h2, add_zero])
    (fun c x _ hx => by rw [smul_eq_mul, mul_assoc, hx, mul_zero]) hr
  rintro _ ⟨t, rfl⟩
  exact varR_mul_zR k a b t

lemma inclYP_mul_X_idxX_mem_idealAB (a b : ℕ) (i : Fin a) {q : PolyM k b}
    (hq : MvPolynomial.constantCoeff q = 0) :
    MvPolynomial.X (idxX a b i) * inclYP k a b q ∈ idealAB k a b := by
  have hq_span : q ∈ Ideal.span (Set.range (MvPolynomial.X : Fin b → PolyM k b)) := by
    rw [span_X_eq_homMaxIdeal]; exact hq
  refine Submodule.span_induction
    (p := fun f _ => MvPolynomial.X (idxX a b i) * inclYP k a b f ∈ idealAB k a b) ?_
    (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, mul_add]; exact Ideal.add_mem _ h1 h2)
    (fun c f _ hf => by
      rw [smul_eq_mul, map_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hf) hq_span
  rintro _ ⟨j, rfl⟩
  rw [inclYP_X]
  exact X_idxX_mul_X_idxY_mem k a b i j

lemma inclXP_mul_X_idxY_mem_idealAB (a b : ℕ) (j : Fin b) {p : PolyM k a}
    (hp : MvPolynomial.constantCoeff p = 0) :
    MvPolynomial.X (idxY a b j) * inclXP k a b p ∈ idealAB k a b := by
  have hp_span : p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin a → PolyM k a)) := by
    rw [span_X_eq_homMaxIdeal]; exact hp
  refine Submodule.span_induction
    (p := fun f _ => MvPolynomial.X (idxY a b j) * inclXP k a b f ∈ idealAB k a b) ?_
    (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add, mul_add]; exact Ideal.add_mem _ h1 h2)
    (fun c f _ hf => by
      rw [smul_eq_mul, map_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hf) hp_span
  rintro _ ⟨i, rfl⟩
  rw [inclXP_X, mul_comm]
  exact X_idxX_mul_X_idxY_mem k a b i j

lemma ker_projXR_mul_xR (a b : ℕ) {r : RingR k a b} (hr : projXR k a b r = 0) (i : Fin a) :
    xR k a b i * r = 0 := by
  induction r using Localization.induction_on with
  | H qu =>
    rcases qu with ⟨q, u⟩
    dsimp only at hr ⊢
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change projXR k a b (Localization.mk (mkQ k a b p) u) = 0 at hr
    have hmul : algebraMap (RingQ k a b) (RingR k a b) u.1 *
        Localization.mk (mkQ k a b p) u = mkR k a b p := by
      change Localization.mk u.1 1 * Localization.mk (mkQ k a b p) u =
        Localization.mk (mkQ k a b p) 1
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
      exact Localization.r_of_eq (by simp)
    have hpx_loc : algebraMap (PolyM k a) (LocPoly k a) (projXP k a b p) = 0 := by
      rw [← projXR_mkR, ← hmul, map_mul, hr, mul_zero]
    have hpx : projXP k a b p = 0 :=
      algebraMap_poly_loc_injective a (hpx_loc.trans (map_zero _).symm)
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      rw [← constantCoeff_projXP k a b, hpx, map_zero]
    have hpy0 : MvPolynomial.constantCoeff (projYP k a b p) = 0 := by
      rw [constantCoeff_projYP]; exact hc0
    have hx_mk : xR k a b i * mkR k a b p = 0 := by
      rw [mkR_split_of_constantCoeff_eq_zero k a b hc0, hpx]
      simp only [map_zero, zero_add]
      rw [mul_add]
      have h1 : xR k a b i * mkR k a b (inclYP k a b (projYP k a b p)) = 0 := by
        unfold xR varR mkR mkQ
        rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (inclYP_mul_X_idxX_mem_idealAB k a b i hpy0),
          map_zero]
      have h2 : xR k a b i * (algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)) * zR k a b) = 0 := by
        rw [mul_left_comm, mul_comm (xR k a b i), zR_mul_xR, mul_zero]
      rw [h1, h2, add_zero]
    have hu_unit : IsUnit (algebraMap (RingQ k a b) (RingR k a b) u.1) :=
      IsLocalization.map_units (RingR k a b) u
    have hinv : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val * mkR k a b p =
        Localization.mk (mkQ k a b p) u := by
      rw [← hmul, ← mul_assoc]
      have : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val *
          algebraMap (RingQ k a b) (RingR k a b) u.1 = 1 := by
        have h1 : ((hu_unit.unit⁻¹ * hu_unit.unit : (RingR k a b)ˣ) : RingR k a b) = 1 := by simp
        simpa [Units.val_mul, hu_unit.unit_spec] using h1
      rw [this, one_mul]
    change xR k a b i * Localization.mk (mkQ k a b p) u = 0
    rw [← hinv, mul_left_comm, hx_mk, mul_zero]

lemma ker_projYR_mul_yR (a b : ℕ) {r : RingR k a b} (hr : projYR k a b r = 0) (j : Fin b) :
    yR k a b j * r = 0 := by
  induction r using Localization.induction_on with
  | H qu =>
    rcases qu with ⟨q, u⟩
    dsimp only at hr ⊢
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change projYR k a b (Localization.mk (mkQ k a b p) u) = 0 at hr
    have hmul : algebraMap (RingQ k a b) (RingR k a b) u.1 *
        Localization.mk (mkQ k a b p) u = mkR k a b p := by
      change Localization.mk u.1 1 * Localization.mk (mkQ k a b p) u =
        Localization.mk (mkQ k a b p) 1
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
      exact Localization.r_of_eq (by simp)
    have hpy_loc : algebraMap (PolyM k b) (LocPoly k b) (projYP k a b p) = 0 := by
      rw [← projYR_mkR, ← hmul, map_mul, hr, mul_zero]
    have hpy : projYP k a b p = 0 :=
      algebraMap_poly_loc_injective b (hpy_loc.trans (map_zero _).symm)
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      rw [← constantCoeff_projYP k a b, hpy, map_zero]
    have hpx0 : MvPolynomial.constantCoeff (projXP k a b p) = 0 := by
      rw [constantCoeff_projXP]; exact hc0
    have hy_mk : yR k a b j * mkR k a b p = 0 := by
      rw [mkR_split_of_constantCoeff_eq_zero k a b hc0, hpy]
      simp only [map_zero, add_zero]
      rw [mul_add]
      have h1 : yR k a b j * mkR k a b (inclXP k a b (projXP k a b p)) = 0 := by
        unfold yR varR mkR mkQ
        rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem.mpr (inclXP_mul_X_idxY_mem_idealAB k a b j hpx0),
          map_zero]
      have h2 : yR k a b j * (algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)) * zR k a b) = 0 := by
        rw [mul_left_comm, mul_comm (yR k a b j), zR_mul_yR, mul_zero]
      rw [h1, h2, add_zero]
    have hu_unit : IsUnit (algebraMap (RingQ k a b) (RingR k a b) u.1) :=
      IsLocalization.map_units (RingR k a b) u
    have hinv : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val * mkR k a b p =
        Localization.mk (mkQ k a b p) u := by
      rw [← hmul, ← mul_assoc]
      have : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val *
          algebraMap (RingQ k a b) (RingR k a b) u.1 = 1 := by
        have h1 : ((hu_unit.unit⁻¹ * hu_unit.unit : (RingR k a b)ˣ) : RingR k a b) = 1 := by simp
        simpa [Units.val_mul, hu_unit.unit_spec] using h1
      rw [this, one_mul]
    change yR k a b j * Localization.mk (mkQ k a b p) u = 0
    rw [← hinv, mul_left_comm, hy_mk, mul_zero]

lemma ker_projXR_inter_projYR (a b : ℕ) {r : RingR k a b}
    (hx : projXR k a b r = 0) (hy : projYR k a b r = 0) :
    ∃ s : RingR k a b, r = s * zR k a b := by
  induction r using Localization.induction_on with
  | H qu =>
    rcases qu with ⟨q, u⟩
    dsimp only at hx hy ⊢
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    change projXR k a b (Localization.mk (mkQ k a b p) u) = 0 at hx
    change projYR k a b (Localization.mk (mkQ k a b p) u) = 0 at hy
    have hmul : algebraMap (RingQ k a b) (RingR k a b) u.1 *
        Localization.mk (mkQ k a b p) u = mkR k a b p := by
      change Localization.mk u.1 1 * Localization.mk (mkQ k a b p) u =
        Localization.mk (mkQ k a b p) 1
      rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
      exact Localization.r_of_eq (by simp)
    have hpx : projXP k a b p = 0 :=
      algebraMap_poly_loc_injective a
        ((by rw [← projXR_mkR, ← hmul, map_mul, hx, mul_zero] :
          algebraMap (PolyM k a) (LocPoly k a) (projXP k a b p) = 0).trans (map_zero _).symm)
    have hpy : projYP k a b p = 0 :=
      algebraMap_poly_loc_injective b
        ((by rw [← projYR_mkR, ← hmul, map_mul, hy, mul_zero] :
          algebraMap (PolyM k b) (LocPoly k b) (projYP k a b p) = 0).trans (map_zero _).symm)
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      rw [← constantCoeff_projXP k a b, hpx, map_zero]
    have hmk_eq : mkR k a b p = algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)) * zR k a b := by
      rw [mkR_split k a b p, hpx, hpy, hc0]
      simp
    have hu_unit : IsUnit (algebraMap (RingQ k a b) (RingR k a b) u.1) :=
      IsLocalization.map_units (RingR k a b) u
    refine ⟨(hu_unit.unit⁻¹ : (RingR k a b)ˣ).val *
        algK k a b (p.coeff (Finsupp.single (idxZ a b) 1)), ?_⟩
    change Localization.mk (mkQ k a b p) u = _
    rw [mul_assoc, ← hmk_eq, ← hmul, ← mul_assoc]
    have : (hu_unit.unit⁻¹ : (RingR k a b)ˣ).val *
        algebraMap (RingQ k a b) (RingR k a b) u.1 = 1 := by
      have h1 : ((hu_unit.unit⁻¹ * hu_unit.unit : (RingR k a b)ˣ) : RingR k a b) = 1 := by simp
      simpa [Units.val_mul, hu_unit.unit_spec] using h1
    rw [this, one_mul]

lemma exists_projXR_projYR (a b : ℕ) {u : LocPoly k a} {v : LocPoly k b}
    (hres : resLoc k a u = resLoc k b v) :
    ∃ r : RingR k a b, projXR k a b r = u ∧ projYR k a b r = v := by
  induction u using Localization.induction_on with
  | H pu =>
    rcases pu with ⟨p₁, s₁⟩
    dsimp only at hres ⊢
    induction v using Localization.induction_on with
    | H qv =>
      rcases qv with ⟨p₂, s₂⟩
      dsimp only at hres ⊢
      have hs1_ne : MvPolynomial.constantCoeff s₁.1 ≠ 0 := s₁.2
      have hs2_ne : MvPolynomial.constantCoeff s₂.1 ≠ 0 := s₂.2
      let p₁' : PolyM k a := MvPolynomial.C (MvPolynomial.constantCoeff s₁.1)⁻¹ * p₁
      let s₁' : PolyM k a := MvPolynomial.C (MvPolynomial.constantCoeff s₁.1)⁻¹ * s₁.1
      let p₂' : PolyM k b := MvPolynomial.C (MvPolynomial.constantCoeff s₂.1)⁻¹ * p₂
      let s₂' : PolyM k b := MvPolynomial.C (MvPolynomial.constantCoeff s₂.1)⁻¹ * s₂.1
      have hcs1 : MvPolynomial.constantCoeff s₁' = 1 := by
        simp [s₁', inv_mul_cancel₀ hs1_ne]
      have hcs2 : MvPolynomial.constantCoeff s₂' = 1 := by
        simp [s₂', inv_mul_cancel₀ hs2_ne]
      have hcp_eq : MvPolynomial.constantCoeff p₁' = MvPolynomial.constantCoeff p₂' := by
        rw [resLoc_mk, resLoc_mk] at hres
        simp only [p₁', p₂', map_mul, MvPolynomial.constantCoeff_C]
        rw [mul_comm, hres, mul_comm]
      let c : k := MvPolynomial.constantCoeff p₁'
      let p : PolyM k (a + b + 1) := inclXP k a b p₁' + inclYP k a b p₂' - MvPolynomial.C c
      let s : PolyM k (a + b + 1) := inclXP k a b s₁' + inclYP k a b s₂' - 1
      have hcs : MvPolynomial.constantCoeff s = 1 := by
        simp [s, constantCoeff_inclXP, constantCoeff_inclYP, hcs1, hcs2]
      have hs_mem : mkQ k a b s ∉
          homMaxIdealQuot k (a + b + 1) (idealAB k a b) (idealAB_le_homMaxIdeal k a b) := by
        rw [mem_homMaxIdealQuot_iff, hcs]; exact one_ne_zero
      let r : RingR k a b := Localization.mk (mkQ k a b p) ⟨mkQ k a b s, hs_mem⟩
      refine ⟨r, ?_, ?_⟩
      · have hmul : mkR k a b s * r = mkR k a b p := by
          change Localization.mk (mkQ k a b s) 1 * Localization.mk (mkQ k a b p) ⟨mkQ k a b s, hs_mem⟩ =
            Localization.mk (mkQ k a b p) 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by simp)
        have hpx : projXP k a b p = p₁' := by
          simp [p, projXP_inclXP, projXP_inclYP, projXP_C, ← hcp_eq, c]
        have hsx : projXP k a b s = s₁' := by
          simp [s, projXP_inclXP, projXP_inclYP, hcs2]
        have h1 := congrArg (projXR k a b) hmul
        rw [map_mul, projXR_mkR, projXR_mkR, hpx, hsx] at h1
        have h2 : algebraMap (PolyM k a) (LocPoly k a) s₁' * Localization.mk p₁ s₁ =
            algebraMap (PolyM k a) (LocPoly k a) p₁' := by
          change Localization.mk s₁' 1 * Localization.mk p₁ s₁ = Localization.mk p₁' 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by simp [s₁', p₁']; ring)
        have hs1'_not : s₁' ∉ homMaxIdeal k a := by
          change MvPolynomial.constantCoeff s₁' ≠ 0; rw [hcs1]; exact one_ne_zero
        have hu := IsLocalization.map_units (LocPoly k a)
          (⟨s₁', hs1'_not⟩ : (homMaxIdeal k a).primeCompl)
        exact hu.mul_left_cancel (h1.trans h2.symm)
      · have hmul : mkR k a b s * r = mkR k a b p := by
          change Localization.mk (mkQ k a b s) 1 * Localization.mk (mkQ k a b p) ⟨mkQ k a b s, hs_mem⟩ =
            Localization.mk (mkQ k a b p) 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by simp)
        have hpy : projYP k a b p = p₂' := by
          simp [p, projYP_inclYP, projYP_inclXP, projYP_C, c]
        have hsy : projYP k a b s = s₂' := by
          simp [s, projYP_inclYP, projYP_inclXP, hcs1]
        have h1 := congrArg (projYR k a b) hmul
        rw [map_mul, projYR_mkR, projYR_mkR, hpy, hsy] at h1
        have h2 : algebraMap (PolyM k b) (LocPoly k b) s₂' * Localization.mk p₂ s₂ =
            algebraMap (PolyM k b) (LocPoly k b) p₂' := by
          change Localization.mk s₂' 1 * Localization.mk p₂ s₂ = Localization.mk p₂' 1
          rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff]
          exact Localization.r_of_eq (by simp [s₂', p₂']; ring)
        have hs2'_not : s₂' ∉ homMaxIdeal k b := by
          change MvPolynomial.constantCoeff s₂' ≠ 0; rw [hcs2]; exact one_ne_zero
        have hu := IsLocalization.map_units (LocPoly k b)
          (⟨s₂', hs2'_not⟩ : (homMaxIdeal k b).primeCompl)
        exact hu.mul_left_cancel (h1.trans h2.symm)

end ConcreteRing

/-! ## Section 4: Depth, Krull Dimension, and Finiteness Dimension of `R_{a,b}` -/

section Invariants

variable (k : Type) [Field k]

/-! ### 4.1 `moduleDepth R_{a,b} m R_{a,b} = 0` -/

lemma moduleDepth_eq_zero_of_nonunit_ann {R : Type} [CommRing R] [IsLocalRing R] {z : R}
    (hz : z ≠ 0) (hann : ∀ r : R, ¬ IsUnit r → r * z = 0) :
    moduleDepth R (IsLocalRing.maximalIdeal R) R = 0 := by
  unfold moduleDepth
  have hnil : RingTheory.Sequence.IsRegular R ([] : List R) := by
    refine ⟨?_, ?_⟩
    · rw [RingTheory.Sequence.isWeaklyRegular_iff_Fin]
      intro i; exact Fin.elim0 i
    · intro heq
      rw [Ideal.ofList_nil, Submodule.bot_smul] at heq
      have h1 : (1 : R) ∈ (⊥ : Submodule R R) := by rw [← heq]; trivial
      have h10 : (1 : R) = 0 := (Submodule.mem_bot R).mp h1
      exact hz (by rw [← one_mul z, h10, zero_mul])
  apply le_antisymm
  · refine sSup_le ?_
    rintro l ⟨rs, rfl, hrs, hreg⟩
    cases rs with
    | nil => simp
    | cons r rest =>
      exfalso
      have hw := (RingTheory.Sequence.isWeaklyRegular_iff_Fin R (r :: rest)).mp
        hreg.toIsWeaklyRegular ⟨0, Nat.zero_lt_succ _⟩
      have hbot : (Ideal.ofList ((r :: rest).take (0 : ℕ)) • (⊤ : Submodule R R)) = ⊥ := by
        rw [List.take_zero, Ideal.ofList_nil, Submodule.bot_smul]
      change IsSMulRegular (R ⧸ (Ideal.ofList ((r :: rest).take (0 : ℕ)) • (⊤ : Submodule R R))) r at hw
      rw [hbot] at hw
      have hnu : ¬ IsUnit r := by
        have hmem := hrs r List.mem_cons_self
        rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      have hrz : r * z = 0 := hann r hnu
      have hmk : r • (Submodule.Quotient.mk (p := (⊥ : Submodule R R)) z) =
          r • (Submodule.Quotient.mk (p := (⊥ : Submodule R R)) (0 : R)) := by
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, smul_eq_mul,
          hrz, mul_zero]
      have heq := hw hmk
      rw [Submodule.Quotient.eq, sub_zero, Submodule.mem_bot] at heq
      exact hz heq
  · exact le_sSup ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, hnil⟩

lemma moduleDepth_ringR (a b : ℕ) :
    moduleDepth (RingR k a b) (IsLocalRing.maximalIdeal (RingR k a b)) (RingR k a b) = 0 :=
  moduleDepth_eq_zero_of_nonunit_ann (R := RingR k a b) (zR_ne_zero k a b) (fun r hnu =>
    mul_zR_eq_zero_of_mem_maximalIdeal k a b
      ((IsLocalRing.mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hnu)))

/-! ### 4.2 `ringKrullDim (LocPoly k m) = m` and `ringKrullDim R_{a,b} = a` (`b ≤ a`) -/

lemma ringKrullDim_locPoly (m : ℕ) :
    ringKrullDim (LocPoly k m) = (m : WithBot ℕ∞) := by
  apply le_antisymm
  · have hpoly : ringKrullDim (PolyM k m) = (m : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
        Nat.card_fin]
    rw [← hpoly]
    refine Order.krullDim_le_of_strictMono
      (fun P : PrimeSpectrum (LocPoly k m) =>
        ⟨Ideal.comap (algebraMap (PolyM k m) (LocPoly k m)) P.asIdeal, inferInstance⟩) ?_
    refine Monotone.strictMono_of_injective (fun P Q hPQ => Ideal.comap_mono hPQ) ?_
    intro P Q hPQ
    apply PrimeSpectrum.ext
    have h1 := congrArg PrimeSpectrum.asIdeal hPQ
    have h2 := congrArg (Ideal.map (algebraMap (PolyM k m) (LocPoly k m))) h1
    rwa [IsLocalization.map_comap (homMaxIdeal k m).primeCompl,
      IsLocalization.map_comap (homMaxIdeal k m).primeCompl] at h2
  · let evR : Fin (m + 1) → PolyM k m →+* PolyM k m := fun r =>
      (MvPolynomial.aeval (R := k) (fun j : Fin m =>
        if j.1 < r.1 then 0 else (MvPolynomial.X j : PolyM k m))).toRingHom
    have hconst_ev : ∀ (r : Fin (m + 1)) (p : PolyM k m),
        MvPolynomial.constantCoeff (evR r p) = MvPolynomial.constantCoeff p := by
      intro r p
      have h : (MvPolynomial.constantCoeff (R := k) (σ := Fin m)).comp (evR r) =
          MvPolynomial.constantCoeff := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [evR]
        · intro j; simp only [RingHom.comp_apply, evR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.aeval_X, MvPolynomial.constantCoeff_X]; split_ifs <;> simp
      exact RingHom.congr_fun h p
    have hev_comp : ∀ {r₁ r₂ : Fin (m + 1)}, r₁ ≤ r₂ →
        (evR r₂).comp (evR r₁) = evR r₂ := by
      intro r₁ r₂ hle
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evR]
      · intro j
        simp only [RingHom.comp_apply, evR, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.aeval_X]
        by_cases h1 : j.1 < r₁.1
        · have h2 : j.1 < r₂.1 := lt_of_lt_of_le h1 hle
          simp [h1, h2]
        · simp [h1]
    let P : Fin (m + 1) → Ideal (PolyM k m) := fun r => RingHom.ker (evR r)
    have hP_prime : ∀ r : Fin (m + 1), (P r).IsPrime := fun r => RingHom.ker_isPrime (evR r)
    have hP_disj : ∀ r : Fin (m + 1), Disjoint ((homMaxIdeal k m).primeCompl : Set (PolyM k m)) (P r) := by
      intro r
      rw [Set.disjoint_left]
      intro p hp1 hp2
      apply hp1
      change MvPolynomial.constantCoeff p = 0
      rw [← hconst_ev r p, hp2, map_zero]
    let Q : Fin (m + 1) → PrimeSpectrum (LocPoly k m) := fun r =>
      ⟨Ideal.map (algebraMap (PolyM k m) (LocPoly k m)) (P r),
        IsLocalization.isPrime_of_isPrime_disjoint (homMaxIdeal k m).primeCompl (LocPoly k m)
          (P r) (hP_prime r) (hP_disj r)⟩
    have hQ_strict : StrictMono Q := by
      intro r₁ r₂ hlt
      change Ideal.map (algebraMap (PolyM k m) (LocPoly k m)) (P r₁) <
        Ideal.map (algebraMap (PolyM k m) (LocPoly k m)) (P r₂)
      have hleP : P r₁ ≤ P r₂ := by
        intro p hp
        change evR r₂ p = 0
        rw [← RingHom.congr_fun (hev_comp (le_of_lt hlt)) p, RingHom.comp_apply, hp, map_zero]
      refine lt_of_le_of_ne (Ideal.map_mono hleP) ?_
      intro heq
      have hcomap : Ideal.under (PolyM k m) (Ideal.map (algebraMap (PolyM k m) (LocPoly k m)) (P r₁)) =
          Ideal.under (PolyM k m) (Ideal.map (algebraMap (PolyM k m) (LocPoly k m)) (P r₂)) :=
        congrArg (Ideal.under (PolyM k m)) heq
      rw [IsLocalization.comap_map_of_isPrime_disjoint (homMaxIdeal k m).primeCompl (LocPoly k m)
          (hP_prime r₁) (hP_disj r₁),
        IsLocalization.comap_map_of_isPrime_disjoint (homMaxIdeal k m).primeCompl (LocPoly k m)
          (hP_prime r₂) (hP_disj r₂)] at hcomap
      let j₀ : Fin m := ⟨r₁.1, by omega⟩
      have hj_in2 : (MvPolynomial.X j₀ : PolyM k m) ∈ P r₂ := by
        change evR r₂ (MvPolynomial.X j₀) = 0
        have : j₀.1 < r₂.1 := hlt
        simp [evR, this]
      have hj_in1 : (MvPolynomial.X j₀ : PolyM k m) ∈ P r₁ := hcomap ▸ hj_in2
      change evR r₁ (MvPolynomial.X j₀) = 0 at hj_in1
      have hnot : ¬ (j₀.1 < r₁.1) := by simp [j₀]
      simp [evR, hnot] at hj_in1
    let ser : LTSeries (PrimeSpectrum (LocPoly k m)) :=
      { length := m
        toFun := Q
        step := fun _ => hQ_strict Fin.castSucc_lt_succ }
    exact le_iSup (fun s : LTSeries (PrimeSpectrum (LocPoly k m)) => (s.length : WithBot ℕ∞)) ser

lemma ringKrullDim_ringR {a b : ℕ} (hba : b ≤ a) :
    ringKrullDim (RingR k a b) = (a : WithBot ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun ser => ?_
    let P0 : Ideal (RingR k a b) := (ser 0).asIdeal
    have hP0_prime : P0.IsPrime := (ser 0).isPrime
    have hz_in : zR k a b ∈ P0 := by
      have h2 : zR k a b ^ 2 ∈ P0 := by rw [zR_sq]; exact P0.zero_mem
      exact hP0_prime.mem_of_pow_mem 2 h2
    by_cases hx : ∃ i : Fin a, xR k a b i ∉ P0
    · rcases hx with ⟨i, hi⟩
      have hker : RingHom.ker (projXR k a b) ≤ P0 := by
        intro r hr
        have hmul : xR k a b i * r ∈ P0 := by
          rw [ker_projXR_mul_xR k a b hr i]; exact P0.zero_mem
        exact (hP0_prime.mem_or_mem hmul).resolve_left hi
      have hker_all : ∀ l : Fin (ser.length + 1), RingHom.ker (projXR k a b) ≤ (ser l).asIdeal :=
        fun l => le_trans hker (ser.monotone (Fin.zero_le l))
      let serX : LTSeries (PrimeSpectrum (LocPoly k a)) :=
        { length := ser.length
          toFun := fun l =>
            ⟨Ideal.map (projXR k a b) (ser l).asIdeal,
              Ideal.map_isPrime_of_surjective (projXR_surjective k a b) (hker_all l)⟩
          step := fun l => by
            have hlt : (ser l.castSucc).asIdeal < (ser l.succ).asIdeal := ser.step l
            refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) ?_
            intro heq
            have hc := congrArg (Ideal.comap (projXR k a b)) heq
            rw [Ideal.comap_map_of_surjective _ (projXR_surjective k a b),
              Ideal.comap_map_of_surjective _ (projXR_surjective k a b)] at hc
            change (ser l.castSucc).asIdeal ⊔ RingHom.ker (projXR k a b) =
              (ser l.succ).asIdeal ⊔ RingHom.ker (projXR k a b) at hc
            rw [sup_eq_left.mpr (hker_all l.castSucc), sup_eq_left.mpr (hker_all l.succ)] at hc
            exact ne_of_lt hlt hc }
      calc (ser.length : WithBot ℕ∞) = (serX.length : WithBot ℕ∞) := rfl
        _ ≤ ringKrullDim (LocPoly k a) :=
            le_iSup (fun s : LTSeries (PrimeSpectrum (LocPoly k a)) => (s.length : WithBot ℕ∞)) serX
        _ = (a : WithBot ℕ∞) := ringKrullDim_locPoly k a
    · push Not at hx
      by_cases hy : ∃ j : Fin b, yR k a b j ∉ P0
      · rcases hy with ⟨j, hj⟩
        have hker : RingHom.ker (projYR k a b) ≤ P0 := by
          intro r hr
          have hmul : yR k a b j * r ∈ P0 := by
            rw [ker_projYR_mul_yR k a b hr j]; exact P0.zero_mem
          exact (hP0_prime.mem_or_mem hmul).resolve_left hj
        have hker_all : ∀ l : Fin (ser.length + 1), RingHom.ker (projYR k a b) ≤ (ser l).asIdeal :=
          fun l => le_trans hker (ser.monotone (Fin.zero_le l))
        let serY : LTSeries (PrimeSpectrum (LocPoly k b)) :=
          { length := ser.length
            toFun := fun l =>
              ⟨Ideal.map (projYR k a b) (ser l).asIdeal,
                Ideal.map_isPrime_of_surjective (projYR_surjective k a b) (hker_all l)⟩
            step := fun l => by
              have hlt : (ser l.castSucc).asIdeal < (ser l.succ).asIdeal := ser.step l
              refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) ?_
              intro heq
              have hc := congrArg (Ideal.comap (projYR k a b)) heq
              rw [Ideal.comap_map_of_surjective _ (projYR_surjective k a b),
                Ideal.comap_map_of_surjective _ (projYR_surjective k a b)] at hc
              change (ser l.castSucc).asIdeal ⊔ RingHom.ker (projYR k a b) =
                (ser l.succ).asIdeal ⊔ RingHom.ker (projYR k a b) at hc
              rw [sup_eq_left.mpr (hker_all l.castSucc), sup_eq_left.mpr (hker_all l.succ)] at hc
              exact ne_of_lt hlt hc }
        calc (ser.length : WithBot ℕ∞) = (serY.length : WithBot ℕ∞) := rfl
          _ ≤ ringKrullDim (LocPoly k b) :=
              le_iSup (fun s : LTSeries (PrimeSpectrum (LocPoly k b)) => (s.length : WithBot ℕ∞)) serY
          _ = (b : WithBot ℕ∞) := ringKrullDim_locPoly k b
          _ ≤ (a : WithBot ℕ∞) := by exact_mod_cast hba
      · push Not at hy
        have hmax : IsLocalRing.maximalIdeal (RingR k a b) ≤ P0 := by
          rw [← span_varR_eq_maximalIdeal, Ideal.span_le]
          rintro _ ⟨t, rfl⟩
          by_cases h1 : t.1 < a
          · have ht : t = idxX a b ⟨t.1, h1⟩ := Fin.ext rfl
            rw [ht]; exact hx ⟨t.1, h1⟩
          · by_cases h2 : t.1 < a + b
            · have ht : t = idxY a b ⟨t.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
              rw [ht]; exact hy ⟨t.1 - a, by omega⟩
            · have ht : t = idxZ a b := Fin.ext (by simp [idxZ]; omega)
              rw [ht]; exact hz_in
        have hlen0 : ser.length = 0 := by
          by_contra hne
          have hpos : 0 < ser.length := Nat.pos_of_ne_zero hne
          have hlt : P0 < (ser ⟨1, by omega⟩).asIdeal :=
            ser.strictMono (show (0 : Fin (ser.length + 1)) < ⟨1, by omega⟩ from
              Fin.lt_def.mpr (by simp))
          have hle1 : (ser ⟨1, by omega⟩).asIdeal ≤ IsLocalRing.maximalIdeal (RingR k a b) :=
            IsLocalRing.le_maximalIdeal (ser ⟨1, by omega⟩).isPrime.ne_top
          exact not_lt_of_ge (le_trans hle1 hmax) hlt
        rw [hlen0]
        exact_mod_cast Nat.zero_le a
  · rw [← ringKrullDim_locPoly k a]
    exact ringKrullDim_le_of_surjective (projXR k a b) (projXR_surjective k a b)

/-! ### 4.3 Abstract Čech splitting (fast: free ring variable `R`) and `finitenessDim = b` -/

/-- Abstract interface capturing the algebraic properties of `R_{a,b}` needed for Čech cohomology.
Working over an abstract `[CommRing R]` avoids unfolding `Localization.AtPrime` inside `LocalizedModule`. -/
structure SplitRingData (k : Type) [Field k] (a b : ℕ) (R : Type) [CommRing R] where
  var : Fin (a + b + 1) → R
  projX : R →+* LocPoly k a
  inclX : LocPoly k a →+* R
  projY : R →+* LocPoly k b
  inclY : LocPoly k b →+* R
  algK : k →+* R
  projX_inclX : ∀ u, projX (inclX u) = u
  projY_inclY : ∀ v, projY (inclY v) = v
  projX_x : ∀ i : Fin a, projX (var (idxX a b i)) = locVars k a i
  projY_y : ∀ j : Fin b, projY (var (idxY a b j)) = locVars k b j
  inclX_locVars : ∀ i : Fin a, inclX (locVars k a i) = var (idxX a b i)
  inclY_locVars : ∀ j : Fin b, inclY (locVars k b j) = var (idxY a b j)
  projX_algK : ∀ c : k, projX (algK c) = algebraMap (PolyM k a) (LocPoly k a) (MvPolynomial.C c)
  x_mul_y : ∀ (i : Fin a) (j : Fin b), var (idxX a b i) * var (idxY a b j) = 0
  var_mul_z : ∀ t : Fin (a + b + 1), var t * var (idxZ a b) = 0
  z_sq : var (idxZ a b) ^ 2 = 0
  ker_projX_mul_x : ∀ {r : R}, projX r = 0 → ∀ i : Fin a, var (idxX a b i) * r = 0
  ker_projY_mul_y : ∀ {r : R}, projY r = 0 → ∀ j : Fin b, var (idxY a b j) * r = 0
  ker_inter : ∀ {r : R}, projX r = 0 → projY r = 0 → ∃ s : R, r = s * var (idxZ a b)
  exists_lift : ∀ {u : LocPoly k a} {v : LocPoly k b},
    resLoc k a u = resLoc k b v → ∃ r : R, projX r = u ∧ projY r = v

section AbstractSplit

variable {k : Type} [Field k] {a b : ℕ} {R : Type} [CommRing R] (D : SplitRingData k a b R)

lemma posIn_map_idxX (sx : Finset (Fin a)) (i : Fin a) :
    posIn (sx.map (idxXEmb a b)) (idxX a b i) = posIn sx i := by
  unfold posIn
  refine Finset.card_bij (fun x hx => ⟨x.1, by
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hx).1 with ⟨u, _, rfl⟩; exact u.2⟩)
    ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxm, hxl⟩
    rcases Finset.mem_map.mp hxm with ⟨u, hu, rfl⟩
    exact Finset.mem_filter.mpr ⟨hu, hxl⟩
  · intro x₁ _ x₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hus, hul⟩
    exact ⟨idxX a b u, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hus, hul⟩, Fin.ext rfl⟩

lemma posIn_map_idxY (sy : Finset (Fin b)) (j : Fin b) :
    posIn (sy.map (idxYEmb a b)) (idxY a b j) = posIn sy j := by
  unfold posIn
  refine Finset.card_bij (fun x hx => ⟨x.1 - a, by
      rcases Finset.mem_map.mp (Finset.mem_filter.mp hx).1 with ⟨u, _, rfl⟩
      simp [idxYEmb, idxY]⟩)
    ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxm, hxl⟩
    rcases Finset.mem_map.mp hxm with ⟨u, hu, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · simpa [idxYEmb, idxY] using hu
    · change a + u.1 - a < j.1
      have : a + u.1 < a + j.1 := hxl
      omega
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hx₁).1 with ⟨u₁, _, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_filter.mp hx₂).1 with ⟨u₂, _, rfl⟩
    have hv := congrArg Fin.val heq
    simp only [idxYEmb, idxY, Function.Embedding.coeFn_mk] at hv
    exact Fin.ext (by simp [idxYEmb, idxY]; omega)
  · intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hus, hul⟩
    refine ⟨idxY a b u, Finset.mem_filter.mpr ⟨Finset.mem_map_of_mem _ hus, ?_⟩, ?_⟩
    · exact (idxY_lt_iff a b u j).mpr hul
    · exact Fin.ext (by simp [idxY])

lemma split_projX_prodSub (sx : Finset (Fin a)) :
    D.projX (prodSub D.var (sx.map (idxXEmb a b))) = prodSub (locVars k a) sx := by
  unfold prodSub; rw [map_prod, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => D.projX_x i

lemma split_inclX_prodSub (sx : Finset (Fin a)) :
    D.inclX (prodSub (locVars k a) sx) = prodSub D.var (sx.map (idxXEmb a b)) := by
  unfold prodSub; rw [map_prod, Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ => D.inclX_locVars i

lemma split_projY_prodSub (sy : Finset (Fin b)) :
    D.projY (prodSub D.var (sy.map (idxYEmb a b))) = prodSub (locVars k b) sy := by
  unfold prodSub; rw [map_prod, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ => D.projY_y j

lemma split_inclY_prodSub (sy : Finset (Fin b)) :
    D.inclY (prodSub (locVars k b) sy) = prodSub D.var (sy.map (idxYEmb a b)) := by
  unfold prodSub; rw [map_prod, Finset.prod_map]
  exact Finset.prod_congr rfl fun j _ => D.inclY_locVars j

noncomputable def mapPowToX (sx : Finset (Fin a))
    (u : Submonoid.powers (prodSub D.var (sx.map (idxXEmb a b)))) :
    Submonoid.powers (prodSub (locVars k a) sx) :=
  ⟨D.projX u.1, by rcases u with ⟨_, n, rfl⟩; exact ⟨n, by rw [map_pow, split_projX_prodSub]⟩⟩

noncomputable def mapPowFromX (sx : Finset (Fin a))
    (u : Submonoid.powers (prodSub (locVars k a) sx)) :
    Submonoid.powers (prodSub D.var (sx.map (idxXEmb a b))) :=
  ⟨D.inclX u.1, by rcases u with ⟨_, n, rfl⟩; exact ⟨n, by rw [map_pow, split_inclX_prodSub]⟩⟩

noncomputable def mapPowToY (sy : Finset (Fin b))
    (u : Submonoid.powers (prodSub D.var (sy.map (idxYEmb a b)))) :
    Submonoid.powers (prodSub (locVars k b) sy) :=
  ⟨D.projY u.1, by rcases u with ⟨_, n, rfl⟩; exact ⟨n, by rw [map_pow, split_projY_prodSub]⟩⟩

noncomputable def mapPowFromY (sy : Finset (Fin b))
    (u : Submonoid.powers (prodSub (locVars k b) sy)) :
    Submonoid.powers (prodSub D.var (sy.map (idxYEmb a b))) :=
  ⟨D.inclY u.1, by rcases u with ⟨_, n, rfl⟩; exact ⟨n, by rw [map_pow, split_inclY_prodSub]⟩⟩

noncomputable def locCompToX (sx : Finset (Fin a))
    (z : LocalizedModule (Submonoid.powers (prodSub D.var (sx.map (idxXEmb a b)))) R) :
    LocalizedModule (Submonoid.powers (prodSub (locVars k a) sx)) (LocPoly k a) :=
  LocalizedModule.liftOn z
    (fun ru => LocalizedModule.mk (D.projX ru.1) (mapPowToX D sx ru.2))
    (by
      rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ ⟨v, hv⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨mapPowToX D sx v, ?_⟩
      change D.projX v.1 * (D.projX u₂.1 * D.projX r₁) = D.projX v.1 * (D.projX u₁.1 * D.projX r₂)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg D.projX hv)

noncomputable def locCompFromX (sx : Finset (Fin a))
    (z : LocalizedModule (Submonoid.powers (prodSub (locVars k a) sx)) (LocPoly k a)) :
    LocalizedModule (Submonoid.powers (prodSub D.var (sx.map (idxXEmb a b)))) R :=
  LocalizedModule.liftOn z
    (fun wu => LocalizedModule.mk (D.inclX wu.1) (mapPowFromX D sx wu.2))
    (by
      rintro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ ⟨v, hv⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨mapPowFromX D sx v, ?_⟩
      change D.inclX v.1 * (D.inclX u₂.1 * D.inclX w₁) = D.inclX v.1 * (D.inclX u₁.1 * D.inclX w₂)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg D.inclX hv)

noncomputable def locCompToY (sy : Finset (Fin b))
    (z : LocalizedModule (Submonoid.powers (prodSub D.var (sy.map (idxYEmb a b)))) R) :
    LocalizedModule (Submonoid.powers (prodSub (locVars k b) sy)) (LocPoly k b) :=
  LocalizedModule.liftOn z
    (fun ru => LocalizedModule.mk (D.projY ru.1) (mapPowToY D sy ru.2))
    (by
      rintro ⟨r₁, u₁⟩ ⟨r₂, u₂⟩ ⟨v, hv⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨mapPowToY D sy v, ?_⟩
      change D.projY v.1 * (D.projY u₂.1 * D.projY r₁) = D.projY v.1 * (D.projY u₁.1 * D.projY r₂)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg D.projY hv)

noncomputable def locCompFromY (sy : Finset (Fin b))
    (z : LocalizedModule (Submonoid.powers (prodSub (locVars k b) sy)) (LocPoly k b)) :
    LocalizedModule (Submonoid.powers (prodSub D.var (sy.map (idxYEmb a b)))) R :=
  LocalizedModule.liftOn z
    (fun wu => LocalizedModule.mk (D.inclY wu.1) (mapPowFromY D sy wu.2))
    (by
      rintro ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ ⟨v, hv⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨mapPowFromY D sy v, ?_⟩
      change D.inclY v.1 * (D.inclY u₂.1 * D.inclY w₁) = D.inclY v.1 * (D.inclY u₁.1 * D.inclY w₂)
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
      exact congrArg D.inclY hv)

lemma locCompToX_mk (sx : Finset (Fin a)) (r : R) (n : ℕ) :
    locCompToX D sx (LocalizedModule.mk r (powMem (prodSub D.var (sx.map (idxXEmb a b))) n)) =
      LocalizedModule.mk (D.projX r) (powMem (prodSub (locVars k a) sx) n) := by
  unfold locCompToX; rw [LocalizedModule.liftOn_mk]
  congr 1; apply Subtype.ext
  change D.projX (prodSub D.var (sx.map (idxXEmb a b)) ^ n) = prodSub (locVars k a) sx ^ n
  rw [map_pow, split_projX_prodSub]

lemma locCompFromX_mk (sx : Finset (Fin a)) (w : LocPoly k a) (n : ℕ) :
    locCompFromX D sx (LocalizedModule.mk w (powMem (prodSub (locVars k a) sx) n)) =
      LocalizedModule.mk (D.inclX w) (powMem (prodSub D.var (sx.map (idxXEmb a b))) n) := by
  unfold locCompFromX; rw [LocalizedModule.liftOn_mk]
  congr 1; apply Subtype.ext
  change D.inclX (prodSub (locVars k a) sx ^ n) = prodSub D.var (sx.map (idxXEmb a b)) ^ n
  rw [map_pow, split_inclX_prodSub]

lemma locCompToY_mk (sy : Finset (Fin b)) (r : R) (n : ℕ) :
    locCompToY D sy (LocalizedModule.mk r (powMem (prodSub D.var (sy.map (idxYEmb a b))) n)) =
      LocalizedModule.mk (D.projY r) (powMem (prodSub (locVars k b) sy) n) := by
  unfold locCompToY; rw [LocalizedModule.liftOn_mk]
  congr 1; apply Subtype.ext
  change D.projY (prodSub D.var (sy.map (idxYEmb a b)) ^ n) = prodSub (locVars k b) sy ^ n
  rw [map_pow, split_projY_prodSub]

lemma locCompFromY_mk (sy : Finset (Fin b)) (w : LocPoly k b) (n : ℕ) :
    locCompFromY D sy (LocalizedModule.mk w (powMem (prodSub (locVars k b) sy) n)) =
      LocalizedModule.mk (D.inclY w) (powMem (prodSub D.var (sy.map (idxYEmb a b))) n) := by
  unfold locCompFromY; rw [LocalizedModule.liftOn_mk]
  congr 1; apply Subtype.ext
  change D.inclY (prodSub (locVars k b) sy ^ n) = prodSub D.var (sy.map (idxYEmb a b)) ^ n
  rw [map_pow, split_inclY_prodSub]

lemma locCompToX_zero (sx : Finset (Fin a)) : locCompToX D sx 0 = 0 := by
  rw [← LocalizedModule.zero_mk (powMem (prodSub D.var (sx.map (idxXEmb a b))) 0),
    locCompToX_mk, map_zero, LocalizedModule.zero_mk]

lemma locCompToX_add (sx : Finset (Fin a)) (z₁ z₂) :
    locCompToX D sx (z₁ + z₂) = locCompToX D sx z₁ + locCompToX D sx z₂ := by
  induction z₁ using LocalizedModule.induction_on with
  | h r₁ u₁ =>
    rcases eq_powMem_of_mem u₁ with ⟨n₁, rfl⟩
    induction z₂ using LocalizedModule.induction_on with
    | h r₂ u₂ =>
      rcases eq_powMem_of_mem u₂ with ⟨n₂, rfl⟩
      rw [LocalizedModule.mk_add_mk]
      have hm1 : powMem (prodSub D.var (sx.map (idxXEmb a b))) n₁ *
          powMem (prodSub D.var (sx.map (idxXEmb a b))) n₂ =
          powMem (prodSub D.var (sx.map (idxXEmb a b))) (n₁ + n₂) :=
        Subtype.ext (pow_add _ _ _).symm
      have hm2 : powMem (prodSub (locVars k a) sx) n₁ * powMem (prodSub (locVars k a) sx) n₂ =
          powMem (prodSub (locVars k a) sx) (n₁ + n₂) :=
        Subtype.ext (pow_add _ _ _).symm
      rw [hm1, locCompToX_mk, locCompToX_mk, locCompToX_mk, LocalizedModule.mk_add_mk, hm2]
      refine congrArg (fun x => LocalizedModule.mk x (powMem (prodSub (locVars k a) sx) (n₁ + n₂))) ?_
      change D.projX (_ ^ n₂ * r₁ + _ ^ n₁ * r₂) = _ ^ n₂ * D.projX r₁ + _ ^ n₁ * D.projX r₂
      rw [map_add, map_mul, map_mul, map_pow, map_pow, split_projX_prodSub]

lemma locCompToX_smul (sx : Finset (Fin a)) (r : R) (z) :
    locCompToX D sx (r • z) = D.projX r • locCompToX D sx z := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [LocalizedModule.smul'_mk, locCompToX_mk, locCompToX_mk, LocalizedModule.smul'_mk]
    exact congrArg (fun y => LocalizedModule.mk y _) (map_mul D.projX r x)

lemma locCompToY_zero (sy : Finset (Fin b)) : locCompToY D sy 0 = 0 := by
  rw [← LocalizedModule.zero_mk (powMem (prodSub D.var (sy.map (idxYEmb a b))) 0),
    locCompToY_mk, map_zero, LocalizedModule.zero_mk]

lemma locCompToY_add (sy : Finset (Fin b)) (z₁ z₂) :
    locCompToY D sy (z₁ + z₂) = locCompToY D sy z₁ + locCompToY D sy z₂ := by
  induction z₁ using LocalizedModule.induction_on with
  | h r₁ u₁ =>
    rcases eq_powMem_of_mem u₁ with ⟨n₁, rfl⟩
    induction z₂ using LocalizedModule.induction_on with
    | h r₂ u₂ =>
      rcases eq_powMem_of_mem u₂ with ⟨n₂, rfl⟩
      rw [LocalizedModule.mk_add_mk]
      have hm1 : powMem (prodSub D.var (sy.map (idxYEmb a b))) n₁ *
          powMem (prodSub D.var (sy.map (idxYEmb a b))) n₂ =
          powMem (prodSub D.var (sy.map (idxYEmb a b))) (n₁ + n₂) :=
        Subtype.ext (pow_add _ _ _).symm
      have hm2 : powMem (prodSub (locVars k b) sy) n₁ * powMem (prodSub (locVars k b) sy) n₂ =
          powMem (prodSub (locVars k b) sy) (n₁ + n₂) :=
        Subtype.ext (pow_add _ _ _).symm
      rw [hm1, locCompToY_mk, locCompToY_mk, locCompToY_mk, LocalizedModule.mk_add_mk, hm2]
      refine congrArg (fun x => LocalizedModule.mk x (powMem (prodSub (locVars k b) sy) (n₁ + n₂))) ?_
      change D.projY (_ ^ n₂ * r₁ + _ ^ n₁ * r₂) = _ ^ n₂ * D.projY r₁ + _ ^ n₁ * D.projY r₂
      rw [map_add, map_mul, map_mul, map_pow, map_pow, split_projY_prodSub]

lemma locCompToY_smul (sy : Finset (Fin b)) (r : R) (z) :
    locCompToY D sy (r • z) = D.projY r • locCompToY D sy z := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [LocalizedModule.smul'_mk, locCompToY_mk, locCompToY_mk, LocalizedModule.smul'_mk]
    exact congrArg (fun y => LocalizedModule.mk y _) (map_mul D.projY r x)

lemma locCompToX_fromX (sx : Finset (Fin a)) (z) :
    locCompToX D sx (locCompFromX D sx z) = z := by
  induction z using LocalizedModule.induction_on with
  | h w u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locCompFromX_mk, locCompToX_mk, D.projX_inclX]

lemma locCompToY_fromY (sy : Finset (Fin b)) (z) :
    locCompToY D sy (locCompFromY D sy z) = z := by
  induction z using LocalizedModule.induction_on with
  | h w u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locCompFromY_mk, locCompToY_mk, D.projY_inclY]

lemma locCompFromX_toX {sx : Finset (Fin a)} (hne : sx.Nonempty) (z) :
    locCompFromX D sx (locCompToX D sx z) = z := by
  rcases hne with ⟨i₀, hi₀⟩
  induction z using LocalizedModule.induction_on with
  | h r u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locCompToX_mk, locCompFromX_mk, LocalizedModule.mk_eq]
    refine ⟨powMem (prodSub D.var (sx.map (idxXEmb a b))) 1, ?_⟩
    have hdiff : D.projX (D.inclX (D.projX r) - r) = 0 := by
      rw [map_sub, D.projX_inclX, sub_self]
    have hkill_i : D.var (idxX a b i₀) * (D.inclX (D.projX r) - r) = 0 :=
      D.ker_projX_mul_x hdiff i₀
    have hsplit : prodSub D.var (sx.map (idxXEmb a b)) =
        D.var (idxX a b i₀) * prodSub D.var ((sx.map (idxXEmb a b)).erase (idxX a b i₀)) :=
      (Finset.mul_prod_erase (sx.map (idxXEmb a b)) D.var (Finset.mem_map_of_mem _ hi₀)).symm
    change prodSub D.var (sx.map (idxXEmb a b)) ^ 1 *
        (prodSub D.var (sx.map (idxXEmb a b)) ^ n * D.inclX (D.projX r)) =
      prodSub D.var (sx.map (idxXEmb a b)) ^ 1 *
        (prodSub D.var (sx.map (idxXEmb a b)) ^ n * r)
    rw [← sub_eq_zero, ← mul_sub, ← mul_sub, pow_one]
    calc prodSub D.var (sx.map (idxXEmb a b)) *
          (prodSub D.var (sx.map (idxXEmb a b)) ^ n * (D.inclX (D.projX r) - r))
        = (D.var (idxX a b i₀) * prodSub D.var ((sx.map (idxXEmb a b)).erase (idxX a b i₀))) *
          (prodSub D.var (sx.map (idxXEmb a b)) ^ n * (D.inclX (D.projX r) - r)) := by
            rw [← hsplit]
      _ = (prodSub D.var ((sx.map (idxXEmb a b)).erase (idxX a b i₀)) *
            prodSub D.var (sx.map (idxXEmb a b)) ^ n) *
          (D.var (idxX a b i₀) * (D.inclX (D.projX r) - r)) := by ring
      _ = 0 := by rw [hkill_i, mul_zero]

lemma locCompFromY_toY {sy : Finset (Fin b)} (hne : sy.Nonempty) (z) :
    locCompFromY D sy (locCompToY D sy z) = z := by
  rcases hne with ⟨j₀, hj₀⟩
  induction z using LocalizedModule.induction_on with
  | h r u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locCompToY_mk, locCompFromY_mk, LocalizedModule.mk_eq]
    refine ⟨powMem (prodSub D.var (sy.map (idxYEmb a b))) 1, ?_⟩
    have hdiff : D.projY (D.inclY (D.projY r) - r) = 0 := by
      rw [map_sub, D.projY_inclY, sub_self]
    have hkill_j : D.var (idxY a b j₀) * (D.inclY (D.projY r) - r) = 0 :=
      D.ker_projY_mul_y hdiff j₀
    have hsplit : prodSub D.var (sy.map (idxYEmb a b)) =
        D.var (idxY a b j₀) * prodSub D.var ((sy.map (idxYEmb a b)).erase (idxY a b j₀)) :=
      (Finset.mul_prod_erase (sy.map (idxYEmb a b)) D.var (Finset.mem_map_of_mem _ hj₀)).symm
    change prodSub D.var (sy.map (idxYEmb a b)) ^ 1 *
        (prodSub D.var (sy.map (idxYEmb a b)) ^ n * D.inclY (D.projY r)) =
      prodSub D.var (sy.map (idxYEmb a b)) ^ 1 *
        (prodSub D.var (sy.map (idxYEmb a b)) ^ n * r)
    rw [← sub_eq_zero, ← mul_sub, ← mul_sub, pow_one]
    calc prodSub D.var (sy.map (idxYEmb a b)) *
          (prodSub D.var (sy.map (idxYEmb a b)) ^ n * (D.inclY (D.projY r) - r))
        = (D.var (idxY a b j₀) * prodSub D.var ((sy.map (idxYEmb a b)).erase (idxY a b j₀))) *
          (prodSub D.var (sy.map (idxYEmb a b)) ^ n * (D.inclY (D.projY r) - r)) := by
            rw [← hsplit]
      _ = (prodSub D.var ((sy.map (idxYEmb a b)).erase (idxY a b j₀)) *
            prodSub D.var (sy.map (idxYEmb a b)) ^ n) *
          (D.var (idxY a b j₀) * (D.inclY (D.projY r) - r)) := by ring
      _ = 0 := by rw [hkill_j, mul_zero]

lemma loc_eq_zero_of_sq_eq_zero {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    {a : R'} (ha : a ^ 2 = 0) (z : LocalizedModule (Submonoid.powers a) M) : z = 0 := by
  induction z using LocalizedModule.induction_on with
  | h x u =>
    rw [← LocalizedModule.zero_mk u, LocalizedModule.mk_eq]
    refine ⟨powMem a 2, ?_⟩
    simp [powMem, Submonoid.smul_def, ha]

lemma prodSub_var_sq_eq_zero_of_killed (s : Finset (Fin (a + b + 1)))
    (hk : idxZ a b ∈ s ∨ (∃ t₁ ∈ s, t₁.1 < a) ∧ (∃ t₂ ∈ s, a ≤ t₂.1 ∧ t₂.1 < a + b)) :
    prodSub D.var s ^ 2 = 0 := by
  rcases hk with hz | ⟨⟨t₁, ht1, h1⟩, ⟨t₂, ht2, h2⟩⟩
  · have hsp : prodSub D.var s = D.var (idxZ a b) * prodSub D.var (s.erase (idxZ a b)) :=
      (Finset.mul_prod_erase s D.var hz).symm
    rw [hsp, mul_pow, D.z_sq, zero_mul]
  · have hne : t₁ ≠ t₂ := fun h => by subst h; omega
    have ht2' : t₂ ∈ s.erase t₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, ht2⟩
    have hsp1 : prodSub D.var s = D.var t₁ * prodSub D.var (s.erase t₁) :=
      (Finset.mul_prod_erase s D.var ht1).symm
    have hsp2 : prodSub D.var (s.erase t₁) = D.var t₂ * prodSub D.var ((s.erase t₁).erase t₂) :=
      (Finset.mul_prod_erase (s.erase t₁) D.var ht2').symm
    have ht1_eq : t₁ = idxX a b ⟨t₁.1, h1⟩ := Fin.ext rfl
    have ht2_eq : t₂ = idxY a b ⟨t₂.1 - a, by omega⟩ := Fin.ext (by simp [idxY]; omega)
    have h0 : D.var t₁ * D.var t₂ = 0 := by
      rw [ht1_eq, ht2_eq]; exact D.x_mul_y ⟨t₁.1, h1⟩ ⟨t₂.1 - a, by omega⟩
    rw [hsp1, hsp2, ← mul_assoc, h0, zero_mul, zero_pow (by norm_num)]

noncomputable def cochainToX (i : ℕ) (η : CechCochain R D.var R i) :
    CechCochain (LocPoly k a) (locVars k a) (LocPoly k a) i := fun sx =>
  locCompToX D sx.1 (η ⟨sx.1.map (idxXEmb a b), by rw [Finset.card_map, sx.2]⟩)

noncomputable def cochainToY (i : ℕ) (η : CechCochain R D.var R i) :
    CechCochain (LocPoly k b) (locVars k b) (LocPoly k b) i := fun sy =>
  locCompToY D sy.1 (η ⟨sy.1.map (idxYEmb a b), by rw [Finset.card_map, sy.2]⟩)

lemma cochainToX_zero (i : ℕ) : cochainToX D i 0 = 0 := by
  funext sx; exact locCompToX_zero D sx.1

lemma cochainToX_add (i : ℕ) (η₁ η₂) :
    cochainToX D i (η₁ + η₂) = cochainToX D i η₁ + cochainToX D i η₂ := by
  funext sx; exact locCompToX_add D sx.1 _ _

lemma cochainToX_smul (i : ℕ) (r : R) (η) :
    cochainToX D i (r • η) = D.projX r • cochainToX D i η := by
  funext sx; exact locCompToX_smul D sx.1 r _

lemma cochainToY_zero (i : ℕ) : cochainToY D i 0 = 0 := by
  funext sy; exact locCompToY_zero D sy.1

lemma cochainToY_add (i : ℕ) (η₁ η₂) :
    cochainToY D i (η₁ + η₂) = cochainToY D i η₁ + cochainToY D i η₂ := by
  funext sy; exact locCompToY_add D sy.1 _ _

lemma cochainToY_smul (i : ℕ) (r : R) (η) :
    cochainToY D i (r • η) = D.projY r • cochainToY D i η := by
  funext sy; exact locCompToY_smul D sy.1 r _

lemma locCompToX_sum {ι : Type*} (sx : Finset (Fin a)) (S : Finset ι)
    (g : ι → LocalizedModule (Submonoid.powers (prodSub D.var (sx.map (idxXEmb a b)))) R) :
    locCompToX D sx (∑ u ∈ S, g u) = ∑ u ∈ S, locCompToX D sx (g u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [locCompToX_zero]
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, locCompToX_add, ih]

lemma locCompToY_sum {ι : Type*} (sy : Finset (Fin b)) (S : Finset ι)
    (g : ι → LocalizedModule (Submonoid.powers (prodSub D.var (sy.map (idxYEmb a b)))) R) :
    locCompToY D sy (∑ u ∈ S, g u) = ∑ u ∈ S, locCompToY D sy (g u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [locCompToY_zero]
  | insert x S hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, locCompToY_add, ih]

lemma cochainToX_comm (i : ℕ) (η : CechCochain R D.var R i) :
    cechDiff (LocPoly k a) (locVars k a) (LocPoly k a) i (cochainToX D i η) =
      cochainToX D (i + 1) (cechDiff R D.var R i η) := by
  funext sx
  change (∑ j : Fin a, if hj : j ∈ sx.1 then
      ((-1 : LocPoly k a) ^ posIn sx.1 j) • cechLocMap (locVars k a) hj
        (locCompToX D (sx.1.erase j) (η ⟨(sx.1.erase j).map (idxXEmb a b), _⟩))
    else 0) =
    locCompToX D sx.1 (∑ t : Fin (a + b + 1), if ht : t ∈ sx.1.map (idxXEmb a b) then
      ((-1 : R) ^ posIn (sx.1.map (idxXEmb a b)) t) •
        cechLocMap D.var ht (η ⟨(sx.1.map (idxXEmb a b)).erase t, _⟩)
    else 0)
  rw [locCompToX_sum]
  have hsplit_t : ∀ t : Fin (a + b + 1),
      locCompToX D sx.1
        (if ht : t ∈ sx.1.map (idxXEmb a b) then
          ((-1 : R) ^ posIn (sx.1.map (idxXEmb a b)) t) •
            cechLocMap D.var ht (η ⟨(sx.1.map (idxXEmb a b)).erase t, by
              rw [Finset.card_erase_of_mem ht, Finset.card_map, sx.2]; omega⟩)
        else 0) =
      if ht : t ∈ sx.1.map (idxXEmb a b) then
        locCompToX D sx.1
          (((-1 : R) ^ posIn (sx.1.map (idxXEmb a b)) t) •
            cechLocMap D.var ht (η ⟨(sx.1.map (idxXEmb a b)).erase t, by
              rw [Finset.card_erase_of_mem ht, Finset.card_map, sx.2]; omega⟩))
      else 0 := fun t => by
    by_cases ht : t ∈ sx.1.map (idxXEmb a b)
    · rw [dif_pos ht, dif_pos ht]
    · rw [dif_neg ht, dif_neg ht, locCompToX_zero]
  simp_rw [hsplit_t]
  rw [← Finset.sum_subset (Finset.subset_univ sx.1) (fun j _ hj => dif_neg hj),
    ← Finset.sum_subset (Finset.subset_univ (sx.1.map (idxXEmb a b))) (fun t _ ht => dif_neg ht)]
  refine Finset.sum_bij (fun j _ => idxX a b j)
    (fun j hj => Finset.mem_map_of_mem (idxXEmb a b) hj)
    (fun _ _ _ _ h => idxX_injective a b h)
    (fun t ht => by rcases Finset.mem_map.mp ht with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
    (fun j hj => ?_)
  have ht : idxX a b j ∈ sx.1.map (idxXEmb a b) := Finset.mem_map_of_mem (idxXEmb a b) hj
  rw [dif_pos hj, dif_pos ht, locCompToX_smul, map_pow, map_neg, map_one, posIn_map_idxX]
  congr 1
  have her : (sx.1.erase j).map (idxXEmb a b) = (sx.1.map (idxXEmb a b)).erase (idxX a b j) := by
    ext t; simp only [Finset.mem_map, Finset.mem_erase, idxXEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, ⟨huj, hus⟩, rfl⟩
      exact ⟨fun h => huj (idxX_injective a b h), ⟨u, hus, rfl⟩⟩
    · rintro ⟨htne, ⟨u, hus, rfl⟩⟩
      exact ⟨u, ⟨fun h => htne (congrArg (idxX a b) h), hus⟩, rfl⟩
  have heval := cechIdx_eval_eq D.var η
    ⟨(sx.1.erase j).map (idxXEmb a b), by rw [Finset.card_map, Finset.card_erase_of_mem hj, sx.2]; omega⟩
    ⟨(sx.1.map (idxXEmb a b)).erase (idxX a b j), by
      rw [Finset.card_erase_of_mem ht, Finset.card_map, sx.2]; omega⟩ her
  rw [heval]
  generalize η ⟨(sx.1.map (idxXEmb a b)).erase (idxX a b j), _⟩ = z
  induction z using LocalizedModule.induction_on with
  | h r u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locEquivOfEq_mk, locCompToX_mk, cechLocMap_mk, cechLocMap_mk, locCompToX_mk]
    congr 1; rw [smul_eq_mul, smul_eq_mul, map_mul, map_pow, D.projX_x]

lemma cochainToY_comm (i : ℕ) (η : CechCochain R D.var R i) :
    cechDiff (LocPoly k b) (locVars k b) (LocPoly k b) i (cochainToY D i η) =
      cochainToY D (i + 1) (cechDiff R D.var R i η) := by
  funext sy
  change (∑ j : Fin b, if hj : j ∈ sy.1 then
      ((-1 : LocPoly k b) ^ posIn sy.1 j) • cechLocMap (locVars k b) hj
        (locCompToY D (sy.1.erase j) (η ⟨(sy.1.erase j).map (idxYEmb a b), _⟩))
    else 0) =
    locCompToY D sy.1 (∑ t : Fin (a + b + 1), if ht : t ∈ sy.1.map (idxYEmb a b) then
      ((-1 : R) ^ posIn (sy.1.map (idxYEmb a b)) t) •
        cechLocMap D.var ht (η ⟨(sy.1.map (idxYEmb a b)).erase t, _⟩)
    else 0)
  rw [locCompToY_sum]
  have hsplit_t : ∀ t : Fin (a + b + 1),
      locCompToY D sy.1
        (if ht : t ∈ sy.1.map (idxYEmb a b) then
          ((-1 : R) ^ posIn (sy.1.map (idxYEmb a b)) t) •
            cechLocMap D.var ht (η ⟨(sy.1.map (idxYEmb a b)).erase t, by
              rw [Finset.card_erase_of_mem ht, Finset.card_map, sy.2]; omega⟩)
        else 0) =
      if ht : t ∈ sy.1.map (idxYEmb a b) then
        locCompToY D sy.1
          (((-1 : R) ^ posIn (sy.1.map (idxYEmb a b)) t) •
            cechLocMap D.var ht (η ⟨(sy.1.map (idxYEmb a b)).erase t, by
              rw [Finset.card_erase_of_mem ht, Finset.card_map, sy.2]; omega⟩))
      else 0 := fun t => by
    by_cases ht : t ∈ sy.1.map (idxYEmb a b)
    · rw [dif_pos ht, dif_pos ht]
    · rw [dif_neg ht, dif_neg ht, locCompToY_zero]
  simp_rw [hsplit_t]
  rw [← Finset.sum_subset (Finset.subset_univ sy.1) (fun j _ hj => dif_neg hj),
    ← Finset.sum_subset (Finset.subset_univ (sy.1.map (idxYEmb a b))) (fun t _ ht => dif_neg ht)]
  refine Finset.sum_bij (fun j _ => idxY a b j)
    (fun j hj => Finset.mem_map_of_mem (idxYEmb a b) hj)
    (fun _ _ _ _ h => idxY_injective a b h)
    (fun t ht => by rcases Finset.mem_map.mp ht with ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩)
    (fun j hj => ?_)
  have ht : idxY a b j ∈ sy.1.map (idxYEmb a b) := Finset.mem_map_of_mem (idxYEmb a b) hj
  rw [dif_pos hj, dif_pos ht, locCompToY_smul, map_pow, map_neg, map_one, posIn_map_idxY]
  congr 1
  have her : (sy.1.erase j).map (idxYEmb a b) = (sy.1.map (idxYEmb a b)).erase (idxY a b j) := by
    ext t; simp only [Finset.mem_map, Finset.mem_erase, idxYEmb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, ⟨huj, hus⟩, rfl⟩
      exact ⟨fun h => huj (idxY_injective a b h), ⟨u, hus, rfl⟩⟩
    · rintro ⟨htne, ⟨u, hus, rfl⟩⟩
      exact ⟨u, ⟨fun h => htne (congrArg (idxY a b) h), hus⟩, rfl⟩
  have heval := cechIdx_eval_eq D.var η
    ⟨(sy.1.erase j).map (idxYEmb a b), by rw [Finset.card_map, Finset.card_erase_of_mem hj, sy.2]; omega⟩
    ⟨(sy.1.map (idxYEmb a b)).erase (idxY a b j), by
      rw [Finset.card_erase_of_mem ht, Finset.card_map, sy.2]; omega⟩ her
  rw [heval]
  generalize η ⟨(sy.1.map (idxYEmb a b)).erase (idxY a b j), _⟩ = z
  induction z using LocalizedModule.induction_on with
  | h r u =>
    rcases eq_powMem_of_mem u with ⟨n, rfl⟩
    rw [locEquivOfEq_mk, locCompToY_mk, cechLocMap_mk, cechLocMap_mk, locCompToY_mk]
    congr 1; rw [smul_eq_mul, smul_eq_mul, map_mul, map_pow, D.projY_y]

noncomputable def preimageIdxX (a b : ℕ) (s : Finset (Fin (a + b + 1))) : Finset (Fin a) :=
  s.preimage (idxX a b) (Set.injOn_of_injective (idxX_injective a b))

noncomputable def preimageIdxY (a b : ℕ) (s : Finset (Fin (a + b + 1))) : Finset (Fin b) :=
  s.preimage (idxY a b) (Set.injOn_of_injective (idxY_injective a b))

lemma preimageIdxX_map_of_onlyX {s : Finset (Fin (a + b + 1))} (hx : ∀ t ∈ s, t.1 < a) :
    (preimageIdxX a b s).map (idxXEmb a b) = s := by
  ext t
  simp only [Finset.mem_map, preimageIdxX, Finset.mem_preimage, idxXEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro ht; exact ⟨⟨t.1, hx t ht⟩, ht, Fin.ext rfl⟩

lemma preimageIdxY_map_of_onlyY {s : Finset (Fin (a + b + 1))}
    (hy : ∀ t ∈ s, a ≤ t.1 ∧ t.1 < a + b) :
    (preimageIdxY a b s).map (idxYEmb a b) = s := by
  ext t
  simp only [Finset.mem_map, preimageIdxY, Finset.mem_preimage, idxYEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro ht
    have h := hy t ht
    refine ⟨⟨t.1 - a, by omega⟩, ?_, Fin.ext (by simp [idxY]; omega)⟩
    have hteq : idxY a b ⟨t.1 - a, by omega⟩ = t := Fin.ext (by simp [idxY]; omega)
    rwa [hteq]

noncomputable def onlyXIdx {n : ℕ} (s : CechIdx (a + b + 1) (n + 1)) (hx : ∀ t ∈ s.1, t.1 < a) :
    CechIdx a (n + 1) :=
  ⟨preimageIdxX a b s.1,
    ((Finset.card_map (idxXEmb a b)).symm.trans
      (congrArg Finset.card (preimageIdxX_map_of_onlyX hx))).trans s.2⟩

noncomputable def onlyYIdx {n : ℕ} (s : CechIdx (a + b + 1) (n + 1))
    (hy : ∀ t ∈ s.1, a ≤ t.1 ∧ t.1 < a + b) : CechIdx b (n + 1) :=
  ⟨preimageIdxY a b s.1,
    ((Finset.card_map (idxYEmb a b)).symm.trans
      (congrArg Finset.card (preimageIdxY_map_of_onlyY hy))).trans s.2⟩

lemma prodSub_onlyXIdx {n : ℕ} (s : CechIdx (a + b + 1) (n + 1)) (hx : ∀ t ∈ s.1, t.1 < a) :
    prodSub D.var ((onlyXIdx s hx).1.map (idxXEmb a b)) = prodSub D.var s.1 := by
  change prodSub D.var ((preimageIdxX a b s.1).map (idxXEmb a b)) = prodSub D.var s.1
  rw [preimageIdxX_map_of_onlyX hx]

lemma prodSub_onlyYIdx {n : ℕ} (s : CechIdx (a + b + 1) (n + 1))
    (hy : ∀ t ∈ s.1, a ≤ t.1 ∧ t.1 < a + b) :
    prodSub D.var ((onlyYIdx s hy).1.map (idxYEmb a b)) = prodSub D.var s.1 := by
  change prodSub D.var ((preimageIdxY a b s.1).map (idxYEmb a b)) = prodSub D.var s.1
  rw [preimageIdxY_map_of_onlyY hy]

noncomputable def cochainFromXY (n : ℕ)
    (α : CechCochain (LocPoly k a) (locVars k a) (LocPoly k a) (n + 1))
    (β : CechCochain (LocPoly k b) (locVars k b) (LocPoly k b) (n + 1)) :
    CechCochain R D.var R (n + 1) := fun s =>
  if hx : ∀ t ∈ s.1, t.1 < a then
    locEquivOfEq (prodSub_onlyXIdx D s hx) (locCompFromX D (onlyXIdx s hx).1 (α (onlyXIdx s hx)))
  else if hy : ∀ t ∈ s.1, a ≤ t.1 ∧ t.1 < a + b then
    locEquivOfEq (prodSub_onlyYIdx D s hy) (locCompFromY D (onlyYIdx s hy).1 (β (onlyYIdx s hy)))
  else 0

lemma cochain_eq_of_toX_toY (n : ℕ) {η₁ η₂ : CechCochain R D.var R (n + 1)}
    (hX : cochainToX D (n + 1) η₁ = cochainToX D (n + 1) η₂)
    (hY : cochainToY D (n + 1) η₁ = cochainToY D (n + 1) η₂) :
    η₁ = η₂ := by
  funext s
  by_cases hx : ∀ t ∈ s.1, t.1 < a
  · let sx : CechIdx a (n + 1) := onlyXIdx s hx
    have hmap : sx.1.map (idxXEmb a b) = s.1 := preimageIdxX_map_of_onlyX hx
    have hne : sx.1.Nonempty := Finset.card_pos.mp (by rw [sx.2]; omega)
    have h1 := congrArg (locCompFromX D sx.1) (congrFun hX sx)
    dsimp only [cochainToX] at h1
    rw [locCompFromX_toX D hne, locCompFromX_toX D hne] at h1
    rw [cechIdx_eval_eq D.var η₁ s ⟨sx.1.map (idxXEmb a b), by rw [Finset.card_map, sx.2]⟩ hmap.symm,
      cechIdx_eval_eq D.var η₂ s ⟨sx.1.map (idxXEmb a b), by rw [Finset.card_map, sx.2]⟩ hmap.symm,
      h1]
  · by_cases hy : ∀ t ∈ s.1, a ≤ t.1 ∧ t.1 < a + b
    · let sy : CechIdx b (n + 1) := onlyYIdx s hy
      have hmap : sy.1.map (idxYEmb a b) = s.1 := preimageIdxY_map_of_onlyY hy
      have hne : sy.1.Nonempty := Finset.card_pos.mp (by rw [sy.2]; omega)
      have h1 := congrArg (locCompFromY D sy.1) (congrFun hY sy)
      dsimp only [cochainToY] at h1
      rw [locCompFromY_toY D hne, locCompFromY_toY D hne] at h1
      rw [cechIdx_eval_eq D.var η₁ s ⟨sy.1.map (idxYEmb a b), by rw [Finset.card_map, sy.2]⟩ hmap.symm,
        cechIdx_eval_eq D.var η₂ s ⟨sy.1.map (idxYEmb a b), by rw [Finset.card_map, sy.2]⟩ hmap.symm,
        h1]
    · have hkilled : idxZ a b ∈ s.1 ∨
          (∃ t₁ ∈ s.1, t₁.1 < a) ∧ (∃ t₂ ∈ s.1, a ≤ t₂.1 ∧ t₂.1 < a + b) := by
        by_cases hz : idxZ a b ∈ s.1
        · exact Or.inl hz
        · right
          push Not at hx hy
          rcases hx with ⟨t₂, ht2, h2a⟩
          rcases hy with ⟨t₁, ht1, h1⟩
          have ht2_lt : t₂.1 < a + b := by
            have hlt := t₂.2
            have hne : t₂.1 ≠ a + b := fun h => hz ((show t₂ = idxZ a b from Fin.ext h) ▸ ht2)
            omega
          have ht1_lt : t₁.1 < a := by
            by_contra hge; push Not at hge
            have hlt := t₁.2
            have hne : t₁.1 ≠ a + b := fun h => hz ((show t₁ = idxZ a b from Fin.ext h) ▸ ht1)
            have := h1 hge; omega
          exact ⟨⟨t₁, ht1, ht1_lt⟩, ⟨t₂, ht2, h2a, ht2_lt⟩⟩
      have hsq := prodSub_var_sq_eq_zero_of_killed D s.1 hkilled
      rw [loc_eq_zero_of_sq_eq_zero hsq (η₁ s), loc_eq_zero_of_sq_eq_zero hsq (η₂ s)]

lemma cochainToX_fromXY (n : ℕ) (α β) :
    cochainToX D (n + 1) (cochainFromXY D n α β) = α := by
  funext sx
  dsimp only [cochainToX, cochainFromXY]
  have hx : ∀ t ∈ sx.1.map (idxXEmb a b), t.1 < a := by
    intro t ht; rcases Finset.mem_map.mp ht with ⟨i, _, rfl⟩; exact i.2
  rw [dif_pos hx]
  have hidx : onlyXIdx ⟨sx.1.map (idxXEmb a b), by rw [Finset.card_map, sx.2]⟩ hx = sx := by
    apply Subtype.ext
    change preimageIdxX a b (sx.1.map (idxXEmb a b)) = sx.1
    ext i; simp [preimageIdxX, Finset.mem_preimage, idxXEmb]
  have hstep : ∀ (sx₁ : CechIdx a (n + 1))
      (h₁ : prodSub D.var (sx₁.1.map (idxXEmb a b)) = prodSub D.var (sx.1.map (idxXEmb a b))),
      sx₁ = sx →
      locCompToX D sx.1 (locEquivOfEq h₁ (locCompFromX D sx₁.1 (α sx₁))) = α sx := by
    rintro _ h₁ rfl
    rw [locEquivOfEq_self, locCompToX_fromX]
  exact hstep _ _ hidx

lemma cochainToY_fromXY (n : ℕ) (α β) :
    cochainToY D (n + 1) (cochainFromXY D n α β) = β := by
  funext sy
  dsimp only [cochainToY, cochainFromXY]
  have hnotx : ¬ (∀ t ∈ sy.1.map (idxYEmb a b), t.1 < a) := by
    intro h
    have hne : sy.1.Nonempty := Finset.card_pos.mp (by rw [sy.2]; omega)
    rcases hne with ⟨j, hj⟩
    have := h (idxY a b j) (Finset.mem_map_of_mem (idxYEmb a b) hj)
    simp [idxY] at this
  have hy : ∀ t ∈ sy.1.map (idxYEmb a b), a ≤ t.1 ∧ t.1 < a + b := by
    intro t ht; rcases Finset.mem_map.mp ht with ⟨j, _, rfl⟩
    simp only [idxYEmb, Function.Embedding.coeFn_mk, idxY]; omega
  rw [dif_neg hnotx, dif_pos hy]
  have hidx : onlyYIdx ⟨sy.1.map (idxYEmb a b), by rw [Finset.card_map, sy.2]⟩ hy = sy := by
    apply Subtype.ext
    change preimageIdxY a b (sy.1.map (idxYEmb a b)) = sy.1
    ext j; simp [preimageIdxY, Finset.mem_preimage, idxYEmb]
  have hstep : ∀ (sy₁ : CechIdx b (n + 1))
      (h₁ : prodSub D.var (sy₁.1.map (idxYEmb a b)) = prodSub D.var (sy.1.map (idxYEmb a b))),
      sy₁ = sy →
      locCompToY D sy.1 (locEquivOfEq h₁ (locCompFromY D sy₁.1 (β sy₁))) = β sy := by
    rintro _ h₁ rfl
    rw [locEquivOfEq_self, locCompToY_fromY]
  exact hstep _ _ hidx

lemma cechDiff_cochainFromXY (n : ℕ) (α β) :
    cechDiff R D.var R (n + 1) (cochainFromXY D n α β) =
      cochainFromXY D (n + 1)
        (cechDiff (LocPoly k a) (locVars k a) (LocPoly k a) (n + 1) α)
        (cechDiff (LocPoly k b) (locVars k b) (LocPoly k b) (n + 1) β) := by
  apply cochain_eq_of_toX_toY D (n + 1)
  · rw [← cochainToX_comm, cochainToX_fromXY, cochainToX_fromXY]
  · rw [← cochainToY_comm, cochainToY_fromXY, cochainToY_fromXY]

lemma module_finite_of_cyclic {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    (g : M) (hg : ∀ x : M, ∃ r : R', r • g = x) : Module.Finite R' M := by
  refine Module.finite_def.mpr ⟨{g}, ?_⟩
  rw [eq_top_iff]
  intro x _
  rcases hg x with ⟨r, rfl⟩
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  exact ⟨r, rfl⟩

lemma module_finite_of_semilinear_surj {R₁ R₂ M₁ M₂ : Type}
    [CommRing R₁] [CommRing R₂] [AddCommGroup M₁] [AddCommGroup M₂] [Module R₁ M₁] [Module R₂ M₂]
    (σ : R₁ →+* R₂) (f : M₁ →+ M₂) (hsmul : ∀ r x, f (r • x) = σ r • f x)
    (hsurj : Function.Surjective f) (hfin : Module.Finite R₁ M₁) : Module.Finite R₂ M₂ := by
  classical
  obtain ⟨G, hG⟩ := hfin.fg_top
  refine Module.finite_def.mpr ⟨G.image f, ?_⟩
  rw [eq_top_iff]
  intro w _
  obtain ⟨z, rfl⟩ := hsurj w
  have hz : z ∈ Submodule.span R₁ (G : Set M₁) := by rw [hG]; trivial
  refine Submodule.span_induction
    (p := fun u _ => f u ∈ Submodule.span R₂ ((G.image f : Finset M₂) : Set M₂)) ?_ ?_ ?_ ?_ hz
  · intro g hg
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hg))
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro u₁ u₂ _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
  · intro r u _ hu; rw [hsmul]; exact Submodule.smul_mem _ _ hu

lemma cechCohomology_zero_finite_of_ker {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    {m : ℕ} (f : Fin m → R') (h : Module.Finite R' (LinearMap.ker (cechDiff R' f M 0))) :
    Module.Finite R' (CechCohomology R' f M 0) := h

lemma cechCohomology_succ_finite_of_quot {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    {m n : ℕ} (f : Fin m → R')
    (h : Module.Finite R' (LinearMap.ker (cechDiff R' f M (n + 1)) ⧸
      (LinearMap.range (cechDiff R' f M n)).comap
        (LinearMap.ker (cechDiff R' f M (n + 1))).subtype)) :
    Module.Finite R' (CechCohomology R' f M (n + 1)) := h

lemma cechCohomology_succ_quot_finite {R' M : Type} [CommRing R'] [AddCommGroup M] [Module R' M]
    {m n : ℕ} (f : Fin m → R') (h : Module.Finite R' (CechCohomology R' f M (n + 1))) :
    Module.Finite R' (LinearMap.ker (cechDiff R' f M (n + 1)) ⧸
      (LinearMap.range (cechDiff R' f M n)).comap
        (LinearMap.ker (cechDiff R' f M (n + 1))).subtype) := h

lemma cechCohomology_split_zero_finite (ha : 0 < a) (hb : 0 < b) :
    Module.Finite R (CechCohomology R D.var R 0) := by
  apply cechCohomology_zero_finite_of_ker
  let ηz : CechCochain R D.var R 0 := fun _ => LocalizedModule.mk (D.var (idxZ a b)) 1
  have hηz : cechDiff R D.var R 0 ηz = 0 := by
    funext s
    change (∑ t : Fin (a + b + 1), if ht : t ∈ s.1 then
        ((-1 : R) ^ posIn s.1 t) • cechLocMap D.var ht (LocalizedModule.mk (D.var (idxZ a b)) 1)
      else 0) = 0
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : t ∈ s.1
    · rw [dif_pos ht, ← powMem_zero, cechLocMap_mk, pow_zero, one_smul]
      have h0 : LocalizedModule.mk (D.var (idxZ a b)) (powMem (prodSub D.var s.1) 0) = 0 := by
        rw [← LocalizedModule.zero_mk (powMem (prodSub D.var s.1) 0), LocalizedModule.mk_eq]
        refine ⟨powMem (prodSub D.var s.1) 1, ?_⟩
        have hsp : prodSub D.var s.1 = D.var t * prodSub D.var (s.1.erase t) :=
          (Finset.mul_prod_erase s.1 D.var ht).symm
        simp only [powMem, Submonoid.smul_def, smul_eq_mul, pow_one, pow_zero, one_mul, mul_zero]
        rw [hsp, mul_comm (D.var t), mul_assoc, D.var_mul_z, mul_zero]
      rw [h0, smul_zero]
    · rw [dif_neg ht]
  refine module_finite_of_cyclic ⟨ηz, hηz⟩ fun ⟨η, hη⟩ => ?_
  rw [LinearMap.mem_ker] at hη
  have hX0 : cochainToX D 0 η = 0 := by
    apply locPoly_cech_zero_eq_zero ha
    rw [cochainToX_comm, hη, cochainToX_zero]
  have hY0 : cochainToY D 0 η = 0 := by
    apply locPoly_cech_zero_eq_zero hb
    rw [cochainToY_comm, hη, cochainToY_zero]
  let s0 : CechIdx (a + b + 1) 0 := ⟨∅, Finset.card_empty⟩
  have hrep : ∃ r : R, η s0 = LocalizedModule.mk r 1 := by
    generalize η s0 = w
    induction w using LocalizedModule.induction_on with
    | h r u =>
      refine ⟨r, ?_⟩
      congr 1; apply Subtype.ext
      rcases eq_powMem_of_mem u with ⟨n, rfl⟩
      simp [powMem, s0, prodSub]
  rcases hrep with ⟨r, hr⟩
  have hrx : D.projX r = 0 := by
    have h1 := congrFun hX0 ⟨∅, Finset.card_empty⟩
    have h2 : η ⟨(∅ : Finset (Fin a)).map (idxXEmb a b), by simp⟩ = LocalizedModule.mk r 1 := by
      have hs : (⟨(∅ : Finset (Fin a)).map (idxXEmb a b), by simp⟩ : CechIdx (a + b + 1) 0) = s0 :=
        Subtype.ext (by simp [s0])
      rw [hs, hr]
    change locCompToX D ∅ (η ⟨(∅ : Finset (Fin a)).map (idxXEmb a b), _⟩) = 0 at h1
    rw [h2, ← powMem_zero, locCompToX_mk, ← LocalizedModule.zero_mk (powMem _ 0),
      LocalizedModule.mk_eq] at h1
    rcases h1 with ⟨v, hv⟩
    rcases eq_powMem_of_mem v with ⟨l, rfl⟩
    have hv' : prodSub (locVars k a) ∅ ^ l * (prodSub (locVars k a) ∅ ^ 0 * D.projX r) =
        prodSub (locVars k a) ∅ ^ l * (prodSub (locVars k a) ∅ ^ 0 * 0) := hv
    simpa [prodSub] using hv'
  have hry : D.projY r = 0 := by
    have h1 := congrFun hY0 ⟨∅, Finset.card_empty⟩
    have h2 : η ⟨(∅ : Finset (Fin b)).map (idxYEmb a b), by simp⟩ = LocalizedModule.mk r 1 := by
      have hs : (⟨(∅ : Finset (Fin b)).map (idxYEmb a b), by simp⟩ : CechIdx (a + b + 1) 0) = s0 :=
        Subtype.ext (by simp [s0])
      rw [hs, hr]
    change locCompToY D ∅ (η ⟨(∅ : Finset (Fin b)).map (idxYEmb a b), _⟩) = 0 at h1
    rw [h2, ← powMem_zero, locCompToY_mk, ← LocalizedModule.zero_mk (powMem _ 0),
      LocalizedModule.mk_eq] at h1
    rcases h1 with ⟨v, hv⟩
    rcases eq_powMem_of_mem v with ⟨l, rfl⟩
    have hv' : prodSub (locVars k b) ∅ ^ l * (prodSub (locVars k b) ∅ ^ 0 * D.projY r) =
        prodSub (locVars k b) ∅ ^ l * (prodSub (locVars k b) ∅ ^ 0 * 0) := hv
    simpa [prodSub] using hv'
  obtain ⟨c, rfl⟩ := D.ker_inter hrx hry
  refine ⟨c, Subtype.ext ?_⟩
  funext s
  have hs : s = s0 := Subtype.ext (Finset.card_eq_zero.mp s.2)
  subst hs
  change c • LocalizedModule.mk (D.var (idxZ a b)) 1 = η s0
  rw [hr, LocalizedModule.smul'_mk, smul_eq_mul]

lemma cechCohomology_split_one_finite (hb : 2 ≤ b) (hba : b < a) :
    Module.Finite R (CechCohomology R D.var R 1) := by
  apply cechCohomology_succ_finite_of_quot (n := 0)
  let oneX0 : CechCochain (LocPoly k a) (locVars k a) (LocPoly k a) 0 :=
    fun _ => LocalizedModule.mk (1 : LocPoly k a) 1
  let dOneX : CechCochain (LocPoly k a) (locVars k a) (LocPoly k a) 1 :=
    cechDiff (LocPoly k a) (locVars k a) (LocPoly k a) 0 oneX0
  let η1 : CechCochain R D.var R 1 := cochainFromXY D 0 dOneX 0
  have hη1 : cechDiff R D.var R 1 η1 = 0 := by
    rw [cechDiff_cochainFromXY]
    have hd2 : cechDiff (LocPoly k a) (locVars k a) (LocPoly k a) 1 dOneX = 0 :=
      cechDiff_comp_cechDiff (locVars k a) 0 oneX0
    apply cochain_eq_of_toX_toY D 1
    · rw [cochainToX_fromXY, hd2, cochainToX_zero]
    · rw [cochainToY_fromXY, map_zero, cochainToY_zero]
  let B1 := (LinearMap.range (cechDiff R D.var R 0)).comap (LinearMap.ker (cechDiff R D.var R 1)).subtype
  refine module_finite_of_cyclic (Submodule.Quotient.mk (p := B1) ⟨η1, hη1⟩) fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    rcases x with ⟨η, hη⟩
    rw [LinearMap.mem_ker] at hη
    obtain ⟨θX, hθX⟩ := locPoly_cech_exact_succ (k := k) (m := a) (n := 0) (by omega)
      (cochainToX D 1 η) (by rw [cochainToX_comm, hη, cochainToX_zero])
    obtain ⟨θY, hθY⟩ := locPoly_cech_exact_succ (k := k) (m := b) (n := 0) (by omega)
      (cochainToY D 1 η) (by rw [cochainToY_comm, hη, cochainToY_zero])
    have hrepX : ∃ u : LocPoly k a, θX ⟨∅, Finset.card_empty⟩ = LocalizedModule.mk u 1 := by
      generalize θX ⟨∅, Finset.card_empty⟩ = w
      induction w using LocalizedModule.induction_on with
      | h u v =>
        refine ⟨u, ?_⟩
        congr 1; apply Subtype.ext
        rcases eq_powMem_of_mem v with ⟨n, rfl⟩
        simp [powMem, prodSub]
    have hrepY : ∃ v : LocPoly k b, θY ⟨∅, Finset.card_empty⟩ = LocalizedModule.mk v 1 := by
      generalize θY ⟨∅, Finset.card_empty⟩ = w
      induction w using LocalizedModule.induction_on with
      | h v u =>
        refine ⟨v, ?_⟩
        congr 1; apply Subtype.ext
        rcases eq_powMem_of_mem u with ⟨n, rfl⟩
        simp [powMem, prodSub]
    rcases hrepX with ⟨u, hu⟩
    rcases hrepY with ⟨v, hv⟩
    let c : k := resLoc k a u - resLoc k b v
    let u' : LocPoly k a := u - algebraMap (PolyM k a) (LocPoly k a) (MvPolynomial.C c)
    have hres_eq : resLoc k a u' = resLoc k b v := by
      simp [u', c, resLoc_algebraMap]
    obtain ⟨r, hrX, hrY⟩ := D.exists_lift hres_eq
    refine ⟨D.algK c, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    change D.algK c • η1 - η ∈ LinearMap.range (cechDiff R D.var R 0)
    let θR : CechCochain R D.var R 0 := fun _ => LocalizedModule.mk (-r) 1
    refine ⟨θR, ?_⟩
    apply cochain_eq_of_toX_toY D 0
    · have hθR_X : cochainToX D 0 θR =
          (algebraMap (PolyM k a) (LocPoly k a) (MvPolynomial.C c) • oneX0) - θX := by
        funext s
        have hs : s = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
        subst hs
        change locCompToX D ∅ (LocalizedModule.mk (-r) 1) =
          algebraMap (PolyM k a) (LocPoly k a) (MvPolynomial.C c) • LocalizedModule.mk 1 1 -
            θX ⟨∅, Finset.card_empty⟩
        have hneg_u : -LocalizedModule.mk u (1 : Submonoid.powers (prodSub (locVars k a) ∅)) =
            LocalizedModule.mk (-u) 1 := by
          rw [← neg_one_smul (LocPoly k a) (LocalizedModule.mk u _), LocalizedModule.smul'_mk,
            neg_one_smul]
        rw [← powMem_zero, locCompToX_mk, powMem_zero, map_neg, hrX, hu, LocalizedModule.smul'_mk,
          smul_eq_mul, mul_one, sub_eq_add_neg, hneg_u, LocalizedModule.mk_add_mk, mul_one]
        refine congrArg (fun x => LocalizedModule.mk x (1 : Submonoid.powers (prodSub (locVars k a) ∅))) ?_
        simp only [one_smul, u']; ring
      have hnegX : cochainToX D 1 (-η) = -cochainToX D 1 η := by
        rw [← neg_one_smul R, cochainToX_smul, map_neg, map_one, neg_one_smul]
      change cochainToX D 1 (cechDiff R D.var R 0 θR) = cochainToX D 1 (D.algK c • η1 - η)
      rw [← cochainToX_comm, hθR_X, map_sub, map_smul, hθX, sub_eq_add_neg (D.algK c • η1),
        cochainToX_add, cochainToX_smul, hnegX, cochainToX_fromXY, ← sub_eq_add_neg, D.projX_algK]
    · have hθR_Y : cochainToY D 0 θR = -θY := by
        funext s
        have hs : s = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp s.2)
        subst hs
        change locCompToY D ∅ (LocalizedModule.mk (-r) 1) = -θY ⟨∅, Finset.card_empty⟩
        rw [← powMem_zero, locCompToY_mk, powMem_zero, map_neg, hrY, hv]
        symm
        rw [← neg_one_smul (LocPoly k b), LocalizedModule.smul'_mk, neg_one_smul]
      have hnegY : cochainToY D 1 (-η) = -cochainToY D 1 η := by
        rw [← neg_one_smul R, cochainToY_smul, map_neg, map_one, neg_one_smul]
      change cochainToY D 1 (cechDiff R D.var R 0 θR) = cochainToY D 1 (D.algK c • η1 - η)
      rw [← cochainToY_comm, hθR_Y, map_neg, hθY, sub_eq_add_neg (D.algK c • η1),
        cochainToY_add, cochainToY_smul, cochainToY_fromXY, smul_zero,
        zero_add (cochainToY D 1 (-η)), hnegY]

lemma cechCohomology_split_mid_finite {i : ℕ} (hi2 : 2 ≤ i) (hib : i < b) (hba : b < a) :
    Module.Finite R (CechCohomology R D.var R i) := by
  cases i with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ d =>
      apply cechCohomology_succ_finite_of_quot (n := d + 1)
      refine module_finite_of_cyclic (0 : _) fun z => ⟨0, ?_⟩
      rw [zero_smul]
      symm
      induction z using Submodule.Quotient.induction_on with
      | H x =>
        rcases x with ⟨η, hη⟩
        rw [LinearMap.mem_ker] at hη
        rw [Submodule.Quotient.mk_eq_zero]
        change η ∈ LinearMap.range (cechDiff R D.var R (d + 1))
        obtain ⟨θX, hθX⟩ := locPoly_cech_exact_succ (k := k) (m := a) (n := d + 1) (by omega)
          (cochainToX D (d + 2) η) (by rw [cochainToX_comm, hη, cochainToX_zero])
        obtain ⟨θY, hθY⟩ := locPoly_cech_exact_succ (k := k) (m := b) (n := d + 1) (by omega)
          (cochainToY D (d + 2) η) (by rw [cochainToY_comm, hη, cochainToY_zero])
        refine ⟨cochainFromXY D d θX θY, ?_⟩
        rw [cechDiff_cochainFromXY]
        apply cochain_eq_of_toX_toY D (d + 1)
        · rw [cochainToX_fromXY, hθX]
        · rw [cochainToY_fromXY, hθY]

lemma cechCohomology_split_b_not_finite (hb : 2 ≤ b) :
    ¬ Module.Finite R (CechCohomology R D.var R b) := by
  classical
  cases b with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ d =>
      intro hfin
      have hfinR := cechCohomology_succ_quot_finite D.var hfin
      let BR := (LinearMap.range (cechDiff R D.var R (d + 1))).comap
        (LinearMap.ker (cechDiff R D.var R (d + 2))).subtype
      let HR := LinearMap.ker (cechDiff R D.var R (d + 2)) ⧸ BR
      let BY := (LinearMap.range (cechDiff (LocPoly k (d + 2)) (locVars k (d + 2))
          (LocPoly k (d + 2)) (d + 1))).comap
        (LinearMap.ker (cechDiff (LocPoly k (d + 2)) (locVars k (d + 2))
          (LocPoly k (d + 2)) (d + 2))).subtype
      let HY := LinearMap.ker (cechDiff (LocPoly k (d + 2)) (locVars k (d + 2))
          (LocPoly k (d + 2)) (d + 2)) ⧸ BY
      let toYKer : LinearMap.ker (cechDiff R D.var R (d + 2)) →+
          LinearMap.ker (cechDiff (LocPoly k (d + 2)) (locVars k (d + 2))
            (LocPoly k (d + 2)) (d + 2)) :=
        { toFun := fun ⟨η, hη⟩ => ⟨cochainToY D (d + 2) η, by
            rw [LinearMap.mem_ker] at hη ⊢
            rw [cochainToY_comm, hη, cochainToY_zero]⟩
          map_zero' := Subtype.ext (cochainToY_zero D (d + 2))
          map_add' := fun x₁ x₂ => Subtype.ext (cochainToY_add D (d + 2) x₁.1 x₂.1) }
      let toYH : HR →+ HY :=
        QuotientAddGroup.lift BR.toAddSubgroup (((Submodule.mkQ BY).toAddMonoidHom).comp toYKer)
          (by
            rintro ⟨η, hη⟩ ⟨θ, hθ⟩
            change Submodule.mkQ BY (toYKer ⟨η, hη⟩) = 0
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact ⟨cochainToY D (d + 1) θ, by rw [cochainToY_comm, hθ]; rfl⟩)
      have htoYH_smul : ∀ (r : R) (z : HR), toYH (r • z) = D.projY r • toYH z := by
        intro r z
        induction z using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (p := BY) (toYKer (r • x)) =
            D.projY r • Submodule.Quotient.mk (p := BY) (toYKer x)
          rw [← Submodule.Quotient.mk_smul]
          congr 1; exact Subtype.ext (cochainToY_smul D (d + 2) r x.1)
      have htoYH_surj : Function.Surjective toYH := by
        intro w
        induction w using Submodule.Quotient.induction_on with
        | H y =>
          rcases y with ⟨β, hβ⟩
          rw [LinearMap.mem_ker] at hβ
          let η := cochainFromXY D (d + 1) 0 β
          have hη : cechDiff R D.var R (d + 2) η = 0 := by
            rw [cechDiff_cochainFromXY]
            apply cochain_eq_of_toX_toY D (d + 2)
            · rw [cochainToX_fromXY, map_zero, cochainToX_zero]
            · rw [cochainToY_fromXY, hβ, cochainToY_zero]
          refine ⟨Submodule.Quotient.mk (p := BR) ⟨η, hη⟩, ?_⟩
          change Submodule.Quotient.mk (p := BY) (toYKer ⟨η, hη⟩) =
            Submodule.Quotient.mk (p := BY) ⟨β, hβ⟩
          congr 1; exact Subtype.ext (cochainToY_fromXY D (d + 1) 0 β)
      have hfinY : Module.Finite (LocPoly k (d + 2)) HY :=
        module_finite_of_semilinear_surj D.projY toYH htoYH_smul htoYH_surj hfinR
      exact locPoly_top_cech_not_finite (k := k) (m := d + 2) (by omega)
        (cechCohomology_succ_finite_of_quot (locVars k (d + 2)) hfinY)

end AbstractSplit

noncomputable def ringRSplitData (a b : ℕ) : SplitRingData k a b (RingR k a b) where
  var := varR k a b
  projX := projXR k a b
  inclX := inclXR k a b
  projY := projYR k a b
  inclY := inclYR k a b
  algK := algK k a b
  projX_inclX := projXR_inclXR k a b
  projY_inclY := projYR_inclYR k a b
  projX_x := projXR_xR k a b
  projY_y := projYR_yR k a b
  inclX_locVars := inclXR_locVars k a b
  inclY_locVars := inclYR_locVars k a b
  projX_algK := projXR_algK k a b
  x_mul_y := xR_mul_yR k a b
  var_mul_z := varR_mul_zR k a b
  z_sq := zR_sq k a b
  ker_projX_mul_x := fun hr i => ker_projXR_mul_xR k a b hr i
  ker_projY_mul_y := fun hr j => ker_projYR_mul_yR k a b hr j
  ker_inter := fun hx hy => ker_projXR_inter_projYR k a b hx hy
  exists_lift := fun h => exists_projXR_projYR k a b h

lemma finitenessDim_ringR {a b : ℕ} (hb : 2 ≤ b) (hba : b < a) :
    finitenessDim (RingR k a b) (IsLocalRing.maximalIdeal (RingR k a b)) (RingR k a b) = b := by
  let D := ringRSplitData k a b
  have hfin_iff : ∀ i : ℕ,
      Module.Finite (RingR k a b)
        (LocalCohomology (RingR k a b) (IsLocalRing.maximalIdeal (RingR k a b)) (RingR k a b) i) ↔
      Module.Finite (RingR k a b) (CechCohomology (RingR k a b) (varR k a b) (RingR k a b) i) := fun i => by
    let e := localCohomologyEquivCech (M := RingR k a b)
      (IsLocalRing.maximalIdeal (RingR k a b)) (varR k a b)
      (by convert span_varR_eq_maximalIdeal k a b) i
    exact ⟨fun _ => Module.Finite.equiv e, fun _ => Module.Finite.equiv e.symm⟩
  unfold finitenessDim
  apply le_antisymm
  · refine sInf_le ⟨b, rfl, ?_⟩
    rw [hfin_iff b]
    exact cechCohomology_split_b_not_finite D hb
  · refine le_sInf ?_
    rintro x ⟨i, rfl, hnot⟩
    by_contra hlt
    push Not at hlt
    have hib : i < b := by exact_mod_cast hlt
    apply hnot
    rw [hfin_iff i]
    by_cases hi0 : i = 0
    · subst hi0; exact cechCohomology_split_zero_finite D (by omega) (by omega)
    · by_cases hi1 : i = 1
      · subst hi1; exact cechCohomology_split_one_finite D hb hba
      · exact cechCohomology_split_mid_finite D (by omega) hib hba

end Invariants

end OMA.P_mo_198158

theorem OMA.solution : type_of% @OMA.S_mo_198158.main := by
  intro k _ g₁ g₂
  let b : ℕ := max 2 g₁
  let a : ℕ := b + max 1 g₂
  have hb2 : 2 ≤ b := le_max_left 2 g₁
  have hba : b < a := by omega
  refine ⟨a + b + 1,
    OMA.P_mo_198158.idealAB k a b,
    OMA.P_mo_198158.idealAB_le_homMaxIdeal k a b,
    0, b, a, by omega,
    OMA.P_mo_198158.moduleDepth_ringR k a b,
    OMA.P_mo_198158.finitenessDim_ringR k hb2 hba,
    OMA.P_mo_198158.ringKrullDim_ringR k (le_of_lt hba),
    by omega, by omega⟩
