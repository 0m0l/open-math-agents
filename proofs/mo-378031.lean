import OMAStatements.S_mo_378031
import Mathlib

-- Problem: mo-378031
-- Upstream: https://mathoverflow.net/questions/378031
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_378031
open OMA.S_mo_378031 MvPolynomial IsLocalization

variable {k : Type} [Field k]

def wt (d : Fin 2 →₀ ℕ) := d 0 + d 1

lemma high {d : Fin 2 →₀ ℕ} (h : 2 ≤ wt d) (a : k) :
    monomial d a ∈ pinchedSubring k := by
  have hx : d ≠ expX := by rintro rfl; simp [wt, expX] at h
  have hy : d ≠ expY := by rintro rfl; simp [wt, expY] at h
  constructor <;> simp [coeff_monomial, hx, hy]

lemma timesSq (i : Fin 2) (p : MvPolynomial (Fin 2) k) :
    p * X i ^ 2 ∈ pinchedSubring k := by
  rw [p.as_sum, Finset.sum_mul]
  apply Subring.sum_mem
  intro d _
  rw [← monomial_add_single]
  apply high
  fin_cases i <;> simp [wt] <;> omega

lemma abnormal : ¬ IsIntegrallyClosed (pinchedSubring k) := by
  intro h
  let b : pinchedSubring k := ⟨_, timesSq 0 (X 0)⟩
  have hd : xSq k ^ 2 ∣ b ^ 2 := by
    refine ⟨xSq k, Subtype.ext ?_⟩
    change (X 0 * X 0 ^ 2 : MvPolynomial (Fin 2) k) ^ 2 = (X 0 ^ 2) ^ 2 * X 0 ^ 2
    ring
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hd
  have he := congrArg Subtype.val ha
  change X 0 * X 0 ^ 2 = X 0 ^ 2 * a.val at he
  rw [mul_comm] at he
  have hx := mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero 0)) he
  have hz : coeff expX a.val = 0 := a.property.1
  simp [← hx, coeff_X, expX] at hz

lemma large (r : pinchedSubring k) (hr : evalOrigin k r = 0)
    (d : Fin 2 →₀ ℕ) (hd : coeff d r.val ≠ 0) : 2 ≤ wt d := by
  change constantCoeff r.val = 0 at hr
  rw [constantCoeff_eq] at hr
  by_contra! h
  unfold wt at h
  rcases (by omega : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨
      (d 0 = 0 ∧ d 1 = 1)) with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩
  · have e : d = 0 := by ext i; fin_cases i <;> simp [h0,h1]
    exact hd (e.symm ▸ hr)
  · have e : d = expX := by ext i; fin_cases i <;> simp [expX,h0,h1]
    rw [e] at hd
    exact hd r.property.1
  · have e : d = expY := by ext i; fin_cases i <;> simp [expY,h0,h1]
    rw [e] at hd
    exact hd r.property.2

lemma factor (d : Fin 2 →₀ ℕ) (hd : 4 ≤ wt d) (a : k) (i : Fin 2) (hi : 2 ≤ d i) :
    ∃ b : pinchedSubring k, b.val * X i ^ 2 = monomial d a := by
  let e := d - Finsupp.single i 2
  have he : e + Finsupp.single i 2 = d := by
    apply tsub_add_cancel_of_le
    intro j
    by_cases h : i = j
    · subst j; simpa using hi
    simp [h]
  rw [← he] at hd
  have hw : 2 ≤ wt e := by
    fin_cases i <;> simp [wt] at hd ⊢ <;> omega
  exact ⟨⟨_, high hw a⟩, by change monomial e a * X i ^ 2 = _; rw [← monomial_add_single, he]⟩

lemma cover (r : pinchedSubring k) (hr : evalOrigin k r = 0) :
    r ^ 2 ∈ Ideal.span ({xSq k, ySq k} : Set (pinchedSubring k)) := by
  let I := Ideal.span ({xSq k, ySq k} : Set (pinchedSubring k))
  let J := I.toAddSubmonoid.map (pinchedSubring k).subtype.toAddMonoidHom
  suffices hh : r.val * r.val ∈ J by
    obtain ⟨s, hs, he⟩ := hh
    have e : s = r ^ 2 := Subtype.ext (by rw [sq]; exact he)
    exact e ▸ (show s ∈ I from hs)
  rw [MvPolynomial.as_sum (r.val * r.val)]
  apply AddSubmonoid.sum_mem
  intro d hd
  have hw : 4 ≤ wt d := by
    by_contra! h
    apply mem_support_iff.mp hd
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : coeff p.1 r.val = 0
    · rw [h1, zero_mul]
    by_cases h2 : coeff p.2 r.val = 0
    · rw [h2, mul_zero]
    have ha := large r hr _ h1
    have hb := large r hr _ h2
    rw [← hp] at h
    simp only [wt, Finsupp.add_apply] at ha hb h
    omega
  by_cases h0 : 2 ≤ d 0
  · obtain ⟨b,hb⟩ := factor d hw (coeff d (r.val * r.val)) 0 h0
    exact ⟨b * xSq k, I.mul_mem_left b (Ideal.subset_span (by simp)), hb⟩
  · obtain ⟨b,hb⟩ := factor d hw (coeff d (r.val * r.val)) 1 (by unfold wt at hw; omega)
    exact ⟨b * ySq k, I.mul_mem_left b (Ideal.subset_span (by simp)), hb⟩

abbrev P (k : Type) [Field k] := MvPolynomial (Fin 2) k

variable (i : Fin 2) (f : P k →ₐ[k] P k)
  (hf : ∀ j, f (X j) = if j = i then X i else X i * X j)

include hf in
lemma contract (p : P k) :
    X i ∣ f p - C (constantCoeff p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [constantCoeff_C, show f (C a) = C a from f.commutes a, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p j _ =>
    rw [map_mul, map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero, hf]
    apply dvd_mul_of_dvd_right
    split
    · exact dvd_refl _
    · exact dvd_mul_right _ _

include hf in
lemma chartInj : Function.Injective f := by
  let L := Localization.Away (X i : P k)
  let A := algebraMap (P k) L
  let u : L := Away.invSelf (X i : P k)
  have hu : A (X i) * u = 1 := Away.mul_invSelf _
  let g : P k →+* L := eval₂Hom (A.comp C) (fun j => if j = i then A (X i) else u * A (X j))
  have hg (p : P k) : g (f p) = A p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show f (C a) = C a from f.commutes a]
      exact eval₂Hom_C _ _ _
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | mul_X p j hp =>
      rw [map_mul, map_mul, hp, map_mul, hf]
      by_cases h : j = i
      · subst j; simp [g, eval₂Hom_X']
      · rw [if_neg h, map_mul]
        apply congrArg (A p * ·)
        simp [g, eval₂Hom_X', h, ← mul_assoc, hu]
  have hinj : Function.Injective A := IsLocalization.injective L
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
  intro p q he
  apply hinj
  rw [← hg, ← hg q, he]

include hf in
lemma chart (s : pinchedSubring k) (hs : s.val = X i ^ 2) :
    ∃ e : Localization.Away s ≃+* Localization.Away (X i : P k),
      ∀ r : pinchedSubring k, e (algebraMap _ _ r) =
        algebraMap (P k) (Localization.Away (X i : P k)) (f r.val) := by
  let L := Localization.Away (X i : P k)
  let B := Localization.Away s
  let A := algebraMap (P k) L
  let D := algebraMap (pinchedSubring k) B
  let g := A.comp (f.toRingHom.comp (pinchedSubring k).subtype)
  have hx : f (X i) = X i := by simp [hf]
  have hgs : g s = A (X i) ^ 2 := by
    change A (f s.val) = _
    rw [hs, map_pow, hx, map_pow]
  have hu : IsUnit (A (X i)) := Away.algebraMap_isUnit _
  have hus : IsUnit (g s) := hgs.symm ▸ hu.pow 2
  let F : B →+* L := Away.lift s hus
  have hF (a : pinchedSubring k) : F (D a) = A (f a.val) := Away.lift_eq s hus a
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n,a,ha⟩ := Away.surj s z
    change z * D s ^ n = D a at ha
    have he := hF a
    rw [← ha, map_mul, hz, zero_mul] at he
    have hinj : Function.Injective A := IsLocalization.injective L
      (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero i))
    have ea : a = 0 := by
      apply Subtype.ext
      apply chartInj i f hf
      apply hinj
      rw [← he]
      simp
    apply ((show IsUnit (D s) from Away.algebraMap_isUnit _).pow n).mul_right_cancel
    rw [ha, ea, map_zero, zero_mul]
  have hr (p : P k) : A (f p) ∈ F.range := by
    let a : pinchedSubring k := ⟨_, timesSq i p⟩
    refine ⟨D a * (Away.invSelf s : B), ?_⟩
    apply hus.mul_right_cancel
    have hFs : F (D s) = g s := hF s
    rw [← hFs, ← map_mul, mul_assoc, mul_comm (Away.invSelf s) (D s),
      show D s * Away.invSelf s = 1 from Away.mul_invSelf _, mul_one, hF, hF]
    change A (f (p * X i ^ 2)) = _
    rw [hs, map_mul, map_mul]
  let u : L := Away.invSelf (X i : P k)
  have eu : A (X i) * u = 1 := Away.mul_invSelf _
  have ur : u ∈ F.range := by
    have h := hr (X i)
    rw [hx] at h
    obtain ⟨a,ha⟩ := h
    refine ⟨a * (Away.invSelf s : B), ?_⟩
    apply hus.mul_right_cancel
    have hFs : F (D s) = g s := hF s
    rw [← hFs, ← map_mul, mul_assoc, mul_comm (Away.invSelf s) (D s),
      show D s * Away.invSelf s = 1 from Away.mul_invSelf _, mul_one, ha, hFs, hgs,
      sq, ← mul_assoc, mul_comm u, eu, one_mul]
  have ar (p : P k) : A p ∈ F.range := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      have h := hr (C a)
      rwa [show f (C a) = C a from f.commutes a] at h
    | add p q hp hq => rw [map_add]; exact F.range.add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul]
      apply F.range.mul_mem hp
      have h := hr (X j)
      rw [hf] at h
      by_cases e : j = i
      · subst j; simpa using h
      rw [if_neg e, map_mul] at h
      have hh := F.range.mul_mem ur h
      rwa [← mul_assoc, mul_comm u, eu, one_mul] at hh
  have hsur : Function.Surjective F := by
    intro z
    obtain ⟨n,p,hp⟩ := Away.surj (X i : P k) z
    change z * A (X i) ^ n = A p at hp
    have h := F.range.mul_mem (ar p) (F.range.pow_mem ur n)
    rwa [← hp, mul_assoc, ← mul_pow, eu, one_pow, mul_one] at h
  exact ⟨RingEquiv.ofBijective F ⟨hi, hsur⟩, hF⟩

end OMA.Aux_mo_378031

open OMA.S_mo_378031 OMA.Aux_mo_378031 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_378031.main := by
  intro k _
  let f : P k →ₐ[k] P k := aeval (![X 0, X 0 * X 1] : Fin 2 → P k)
  let g : P k →ₐ[k] P k := aeval (![X 0 * X 1, X 1] : Fin 2 → P k)
  have hf : ∀ j, f (X j) = if j = 0 then X 0 else X 0 * X j := by
    intro j
    fin_cases j <;> simp [f]
  have hg : ∀ j, g (X j) = if j = 1 then X 1 else X 1 * X j := by
    intro j
    fin_cases j <;> simp [g, mul_comm]
  refine ⟨inferInstance, inferInstance, abnormal, ?_,
    (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime,
    (Ideal.span_singleton_prime (X_ne_zero 1)).mpr X_prime, ?_,
    chart 0 f hf (xSq k) rfl, chart 1 g hg (ySq k) rfl⟩
  · apply RingHom.ker_isMaximal_of_surjective
    intro a
    have hc : (C a : P k) ∈ pinchedSubring k := by
      constructor <;> simp [coeff_C, expX, expY, eq_comm (a := (0 : Fin 2 →₀ ℕ))]
    exact ⟨⟨_, hc⟩, constantCoeff_C _ a⟩
  · intro r hr
    refine ⟨Ideal.mem_span_singleton.mpr ?_, Ideal.mem_span_singleton.mpr ?_, cover r hr⟩
    · change constantCoeff r.val = 0 at hr
      have h := contract 0 f hf r.val
      rw [hr, map_zero, sub_zero] at h
      exact h
    · change constantCoeff r.val = 0 at hr
      have h := contract 1 g hg r.val
      rw [hr, map_zero, sub_zero] at h
      exact h
