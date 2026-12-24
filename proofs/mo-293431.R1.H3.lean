import OMAReductions.R_mo_293431_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/604132617e032befc1b9a7001303dba270606fce/proofs/mo-293431.lean (via LTS Wiki)
-- Credit: @pankajarm

open MvPowerSeries

namespace OMA.X293431

open OMA.S_mo_293431

noncomputable section

/-! ## Generic substitution helpers -/

instance instDomPS (V : Type) : IsDomain (MvPowerSeries V ℚ) := NoZeroDivisors.to_isDomain _

lemma subst_zero' {V W : Type} {a : V → MvPowerSeries W ℚ} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries V ℚ) = 0 := by
  rw [← coe_substAlgHom ha, map_zero]

lemma Xne {V : Type} (v : V) : (X v : MvPowerSeries V ℚ) ≠ 0 := by
  intro h
  classical
  have := congrArg (coeff (Finsupp.single v 1)) h
  simp [coeff_X] at this

/-- Family killing the variable `v`. -/
def kil {V : Type} [DecidableEq V] (v : V) : V → MvPowerSeries V ℚ :=
  fun w => if w = v then 0 else X w

lemma hasSubst_kil {V : Type} [Finite V] [DecidableEq V] (v : V) : HasSubst (kil v) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold kil; split_ifs <;> simp)

lemma prod_kil {V : Type} [DecidableEq V] (v : V) (d : V →₀ ℕ) :
    (d.prod fun s e => (kil v s) ^ e) = if d v = 0 then monomial d (1 : ℚ) else 0 := by
  split_ifs with h
  · have hm : (monomial d (1 : ℚ) : MvPowerSeries V ℚ) = d.prod fun s e => X s ^ e := by
      simpa using (monomial_mapDomain_apply_one (R := ℚ) d id)
    rw [hm, Finsupp.prod, Finsupp.prod]
    apply Finset.prod_congr rfl
    intro s hs
    have hsv : s ≠ v := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hs) h
    simp [kil, hsv]
  · rw [Finsupp.prod]
    apply Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.mpr h)
    simp [kil, zero_pow h]

lemma coeff_kil {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (m : V →₀ ℕ) :
    coeff m (subst (kil v) φ) = if m v = 0 then coeff m φ else 0 := by
  rw [coeff_subst (hasSubst_kil v)]
  simp_rw [prod_kil]
  rw [finsum_eq_single _ m]
  · split_ifs with h <;> simp [coeff_monomial_same]
  · intro d hd
    split_ifs <;> simp [coeff_monomial, Ne.symm hd]

lemma dvd_of_kil {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (h : subst (kil v) φ = 0) : X v ∣ φ := by
  rw [X_dvd_iff]
  intro m hm
  have := congrArg (coeff m) h
  rw [coeff_kil, if_pos hm] at this
  simpa using this

lemma kil_of_dvd {V : Type} [Finite V] [DecidableEq V] (v : V) (φ : MvPowerSeries V ℚ)
    (h : X v ∣ φ) : subst (kil v) φ = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [subst_mul (hasSubst_kil v), subst_X (hasSubst_kil v)]
  simp [kil]

lemma eq_zero_of_pow_dvd {V : Type} (v : V) (u : MvPowerSeries V ℚ)
    (h : ∀ m : ℕ, (X v : MvPowerSeries V ℚ) ^ m ∣ u) : u = 0 := by
  ext μ
  have := X_pow_dvd_iff.mp (h (μ v + 1)) μ (Nat.lt_succ_self _)
  simpa using this

/-- Square substitution `x0 ↦ T²`, other variables to themselves. -/
def sqF {C : Type} [DecidableEq C] (x0 : C) : C → MvPowerSeries (Option C) ℚ :=
  fun c => if c = x0 then X none ^ 2 else X (some c)

lemma hasSubst_sqF {C : Type} [Finite C] [DecidableEq C] (x0 : C) : HasSubst (sqF x0) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold sqF; split_ifs <;> simp)

lemma hasSubst_someX (C : Type) [Finite C] :
    HasSubst (X ∘ (someEmb C) : C → MvPowerSeries (Option C) ℚ) :=
  hasSubst_of_constantCoeff_zero (fun w => by simp)

lemma sq_pow_dvd {C : Type} [Finite C] [DecidableEq C] (x0 : C) :
    ∀ m : ℕ, ∀ u : MvPowerSeries C ℚ, subst (sqF x0) u = 0 →
      (X x0 : MvPowerSeries C ℚ) ^ m ∣ u := by
  intro m
  induction m with
  | zero => intro u _; exact one_dvd _
  | succ m ih =>
    intro u hu
    have h1 : subst (kil none) (subst (sqF x0) u) =
        subst (X ∘ (someEmb C)) (subst (kil x0) u) := by
      rw [subst_comp_subst_apply (hasSubst_sqF x0) (hasSubst_kil none),
        subst_comp_subst_apply (hasSubst_kil x0) (hasSubst_someX C)]
      congr 1
      funext c
      by_cases hc : c = x0
      · simp [sqF, kil, hc, subst_pow (hasSubst_kil none), subst_X (hasSubst_kil none),
          subst_zero' (hasSubst_someX C)]
      · simp only [sqF, kil, hc, if_false]
        rw [subst_X (hasSubst_kil none), subst_X (hasSubst_someX C)]
        simp [kil]
        rfl
    rw [hu, subst_zero' (hasSubst_kil none), ← rename_eq_subst] at h1
    have h2 : subst (kil x0) u = 0 :=
      rename_injective (someEmb C) (by rw [← h1, map_zero])
    obtain ⟨u', rfl⟩ := dvd_of_kil x0 u h2
    have h3 : subst (sqF x0) u' = 0 := by
      rw [subst_mul (hasSubst_sqF x0), subst_X (hasSubst_sqF x0)] at hu
      simp only [sqF] at hu
      exact (mul_eq_zero.mp hu).resolve_left (pow_ne_zero _ (Xne _))
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u' h3)

lemma sq_inj {C : Type} [Finite C] [DecidableEq C] (x0 : C) (u : MvPowerSeries C ℚ)
    (h : subst (sqF x0) u = 0) : u = 0 :=
  eq_zero_of_pow_dvd x0 u (fun m => sq_pow_dvd x0 m u h)

lemma someEmb_apply (V : Type) (v : V) : someEmb V v = some v := rfl

/-! ## The substitution `x ↦ t² - y t` on the ambient ring -/

/-- Family of `ψ`. -/
def psiF (k : ℕ) : Ambient k → PS (Ambient k) :=
  fun v => if v = some none then X none ^ 2 - X (some (some none)) * X none else X v

lemma hasSubst_psiF (k : ℕ) : HasSubst (psiF k) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold psiF; split_ifs <;> simp)

lemma incl_eq (k : ℕ) (h : PS (Coeff k)) :
    includeCoeff k h = subst (X ∘ (someEmb (Coeff k))) h := by
  rw [includeCoeff, rename_eq_subst]

lemma incl_X (k : ℕ) (c : Coeff k) : includeCoeff k (X c) = X (some c) := by
  rw [includeCoeff, rename_X, someEmb_apply]

lemma psi_incl_X (k : ℕ) (c : Coeff k) :
    subst (psiF k) (includeCoeff k (X c)) = psiF k (some c) := by
  rw [incl_X, subst_X (hasSubst_psiF k)]

lemma incl_inj (k : ℕ) : Function.Injective (includeCoeff k) :=
  rename_injective (someEmb (Coeff k))

lemma hasSubst_psiS (k : ℕ) : HasSubst (fun c : Coeff k => psiF k (some c)) :=
  hasSubst_of_constantCoeff_zero (fun w => by unfold psiF; split_ifs <;> simp)

lemma psi_incl (k : ℕ) (h : PS (Coeff k)) :
    subst (psiF k) (includeCoeff k h) = subst (fun c : Coeff k => psiF k (some c)) h := by
  rw [incl_eq, subst_comp_subst_apply (hasSubst_someX _) (hasSubst_psiF k)]
  congr 1
  funext c
  simp [someEmb_apply, subst_X (hasSubst_psiF k)]

lemma relY (k : ℕ) (h : PS (Coeff k)) :
    subst (kil (some (some none))) (subst (psiF k) (includeCoeff k h)) =
      subst (sqF none) (subst (kil (some none)) h) := by
  rw [psi_incl, subst_comp_subst_apply (hasSubst_psiS k) (hasSubst_kil _),
    subst_comp_subst_apply (hasSubst_kil _) (hasSubst_sqF _)]
  congr 1
  funext c
  rcases c with _ | _ | j
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_sub (hasSubst_kil (some (some none))),
      subst_mul (hasSubst_kil (some (some none))), subst_pow (hasSubst_kil (some (some none))),
      subst_X (hasSubst_sqF (none : Coeff k))]
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_zero' (hasSubst_sqF (none : Coeff k))]
  · simp [someEmb_apply, psiF, kil, sqF, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (some (some none))), subst_X (hasSubst_sqF (none : Coeff k))]

lemma relT (k : ℕ) (h : PS (Coeff k)) :
    subst (kil none) (subst (psiF k) (includeCoeff k h)) =
      includeCoeff k (subst (kil none) h) := by
  rw [psi_incl, incl_eq, subst_comp_subst_apply (hasSubst_psiS k) (hasSubst_kil _),
    subst_comp_subst_apply (hasSubst_kil _) (hasSubst_someX _)]
  congr 1
  funext c
  rcases c with _ | _ | j
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_sub (hasSubst_kil (none : Ambient k)),
      subst_mul (hasSubst_kil (none : Ambient k)), subst_pow (hasSubst_kil (none : Ambient k)),
      subst_zero' (hasSubst_someX (Coeff k))]
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_X (hasSubst_someX (Coeff k))]
  · simp [someEmb_apply, psiF, kil, subst_X (hasSubst_psiF k),
      subst_X (hasSubst_kil (none : Ambient k)), subst_X (hasSubst_someX (Coeff k))]

lemma cop (k : ℕ) : ∀ n : ℕ, ∀ w : PS (Ambient k),
    (X none : PS (Ambient k)) ^ n ∣ (X none - X (some (some none))) * w →
      (X none : PS (Ambient k)) ^ n ∣ w := by
  intro n
  induction n with
  | zero => intro w _; exact one_dvd _
  | succ n ih =>
    intro w hw
    have h1 : (X none : PS (Ambient k)) ∣ (X none - X (some (some none))) * w :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hw
    have h2 := kil_of_dvd none _ h1
    rw [subst_mul (hasSubst_kil _), subst_sub (hasSubst_kil _), subst_X (hasSubst_kil _),
      subst_X (hasSubst_kil _)] at h2
    have h3 : subst (kil (none : Ambient k)) w = 0 := by
      simpa [kil, Xne] using h2
    obtain ⟨w', rfl⟩ := dvd_of_kil none w h3
    have e : (X none - X (some (some none))) * (X none * w') =
        (X none : PS (Ambient k)) * ((X none - X (some (some none))) * w') := by ring
    rw [e, pow_succ', mul_dvd_mul_iff_left (Xne _)] at hw
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih w' hw)

lemma tpow (k : ℕ) : ∀ n : ℕ, ∀ u : PS (Coeff k),
    (X none : PS (Ambient k)) ^ n ∣ subst (psiF k) (includeCoeff k u) →
      (X none : PS (Coeff k)) ^ n ∣ u := by
  intro n
  induction n with
  | zero => intro u _; exact one_dvd _
  | succ n ih =>
    intro u hu
    have h1 : (X none : PS (Ambient k)) ∣ subst (psiF k) (includeCoeff k u) :=
      dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) hu
    have h2 := kil_of_dvd none _ h1
    rw [relT] at h2
    have h3 : subst (kil (none : Coeff k)) u = 0 := incl_inj k (by rw [h2, map_zero])
    obtain ⟨u', rfl⟩ := dvd_of_kil none u h3
    rw [map_mul, subst_mul (hasSubst_psiF k), psi_incl_X] at hu
    have e : psiF k (some none) * subst (psiF k) (includeCoeff k u') =
        (X none : PS (Ambient k)) *
          ((X none - X (some (some none))) * subst (psiF k) (includeCoeff k u')) := by
      simp only [psiF, ↓reduceIte]
      ring
    rw [e, pow_succ', mul_dvd_mul_iff_left (Xne _)] at hu
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih u' (cop k n _ hu))

lemma contr (k n : ℕ) (h : PS (Coeff k))
    (hd : (X (some (some none)) * X none ^ n : PS (Ambient k)) ∣
      subst (psiF k) (includeCoeff k h)) :
    (X (some none) * X none ^ n : PS (Coeff k)) ∣ h := by
  have h1 : (X (some (some none)) : PS (Ambient k)) ∣ subst (psiF k) (includeCoeff k h) :=
    dvd_trans (dvd_mul_right _ _) hd
  have h2 := kil_of_dvd _ _ h1
  rw [relY] at h2
  have h3 := sq_inj (none : Coeff k) _ h2
  obtain ⟨h', rfl⟩ := dvd_of_kil _ h h3
  rw [map_mul, subst_mul (hasSubst_psiF k), psi_incl_X] at hd
  have e : psiF k (some (some none)) = X (some (some none)) := by simp [psiF]
  rw [e, mul_dvd_mul_iff_left (Xne _)] at hd
  exact mul_dvd_mul_left _ (tpow k n h' hd)

lemma fSeries_eq (k : ℕ) :
    fSeries k = X none ^ 2 - X (some (some none)) * X none - X (some none) := by
  simp only [fSeries, f, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [incl_X, incl_X]

-- Take the other root y-t of the quadratic after eliminating x.
def reflectF (k : ℕ) : Ambient k → PS (Ambient k)
  | none => X (some (some none)) - X none
  | some c => psiF k (some c)

lemma good (k : ℕ) : HasSubst (reflectF k) :=
  hasSubst_of_constantCoeff_zero (by
    intro w
    cases w with
    | none => simp [reflectF]
    | some c => simp only [reflectF, psiF]; split_ifs <;> simp)

def reflectMap (k : ℕ) : PS (Ambient k) →ₐ[ℚ] PS (Ambient k) := substAlgHom (good k)

lemma fixed (k : ℕ) (h : PS (Coeff k)) :
    reflectMap k (includeCoeff k h) = subst (psiF k) (includeCoeff k h) := by
  rw [reflectMap, coe_substAlgHom, psi_incl, incl_eq,
    subst_comp_subst_apply (hasSubst_someX _) (good k)]
  congr 1
  funext c
  simp [someEmb_apply, subst_X (good k), reflectF]

lemma reflect_X (k : ℕ) (v : Ambient k) : reflectMap k (X v) = reflectF k v := by
  rw [reflectMap, coe_substAlgHom, subst_X (good k)]

end
end OMA.X293431

open OMA.X293431 OMA.S_mo_293431

theorem OMA.solution : OMA.R_mo_293431_R1.H3 := by
  intro k n Y I
  have hY : Y = X (some (some none)) := incl_X k _
  ext h
  rw [Ideal.mem_comap, Ideal.mem_span_singleton]
  constructor
  · intro hi
    let D : Ideal (PS (Ambient k)) := Ideal.span {Y * t ^ n}
    have le : I ≤ D.comap (reflectMap k) := by
      apply sup_le
      · rw [Ideal.span_le, Set.singleton_subset_iff]
        show reflectMap k (fSeries k) ∈ D
        rw [fSeries_eq, map_sub, map_sub, map_pow, map_mul, reflect_X, reflect_X, reflect_X]
        simp only [reflectF, psiF, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        ring_nf
        exact D.zero_mem
      · refine le_trans (Ideal.mul_le_left : _ ≤ Ideal.span {Y * (t - Y)^n}) ?_
        rw [Ideal.span_le, Set.singleton_subset_iff]
        show reflectMap k (Y * (t - Y)^n) ∈ D
        rw [map_mul, map_pow, map_sub, hY, reflect_X, reflect_X]
        simp only [reflectF, psiF, Option.some.injEq, reduceCtorEq, ↓reduceIte]
        rw [sub_right_comm, sub_self, zero_sub, neg_pow, mul_left_comm]
        apply Ideal.mul_mem_left
        rw [← hY]
        exact Ideal.mem_span_singleton_self _
    have hd : reflectMap k (includeCoeff k h) ∈ D := le hi
    rw [fixed, show D = Ideal.span {Y * t ^ n} from rfl, Ideal.mem_span_singleton, hY] at hd
    exact contr k n h hd
  · rintro ⟨q, rfl⟩
    rw [map_mul]
    apply Ideal.mul_mem_right
    have e : (includeCoeff k).toRingHom (y * x ^ n) =
        X (some (some none)) * X (some none) ^ n := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow]
      rw [incl_X, incl_X]
    rw [e]
    have e2 : (X (some (some none)) * X (some none) ^ n : PS (Ambient k)) =
        X (some (some none)) * (X none ^ 2 - X (some (some none)) * X none) ^ n -
        X (some (some none)) * ((X none ^ 2 - X (some (some none)) * X none) ^ n -
          X (some none) ^ n) := by ring
    rw [e2]
    apply Ideal.sub_mem
    · apply Ideal.mem_sup_right
      rw [← hY, show (X none : PS (Ambient k)) ^ 2 - Y * X none = (t - Y) * t by unfold t; ring, mul_pow, ← mul_assoc]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) n)
    · apply Ideal.mem_sup_left
      apply Ideal.mul_mem_left
      rw [Ideal.mem_span_singleton, fSeries_eq]
      exact sub_dvd_pow_sub_pow _ _ n
