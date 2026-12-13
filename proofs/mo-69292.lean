import OMAStatements.S_mo_69292
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69292.main := by
  intro ι M N _ _ _ P h g hg i j k hi hj hk
  have g0 : g 0 = 1 := by
    have h0 := hg 0 0
    rw [add_zero] at h0
    have h1 : g 0 * g 0 = g 0 * 1 := by rw [mul_one]; exact h0.symm
    exact mul_left_cancel h1
  have gneg : ∀ x, g x = 1 → g (-x) = 1 := by
    intro x hx
    have h0 := hg x (-x)
    rw [add_neg_cancel, g0, hx, one_mul] at h0
    exact h0.symm
  by_cases hki : P.root k = P.root i
  · rw [hki]; exact hi
  by_cases hki' : P.root k = -P.root i
  · rw [hki']; exact gneg _ hi
  by_cases hkj : P.root k = P.root j
  · rw [hkj]; exact hj
  by_cases hkj' : P.root k = -P.root j
  · rw [hkj']; exact gneg _ hj
  have pik : P.pairing i k = 2 + P.pairing i j := by
    have e : P.pairing i k = P.root' i (P.coroot k) := rfl
    rw [e, hk, map_add, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, P.pairing_same]
  have pjk : P.pairing j k = P.pairing j i + 2 := by
    have e : P.pairing j k = P.root' j (P.coroot k) := rfl
    rw [e, hk, map_add, P.root'_coroot_eq_pairing, P.root'_coroot_eq_pairing, P.pairing_same]
  have h1 := h i k hki hki'
  have h2 := h j k hkj hkj'
  rw [pik] at h1
  rw [pjk] at h2
  rw [abs_le] at h1 h2
  by_cases hji : P.root j = P.root i
  · have e : j = i := P.root.injective hji
    subst e
    rw [P.pairing_same] at h1
    omega
  by_cases hji' : P.root j = -P.root i
  · exfalso
    have e : j = P.reflectionPerm i i := P.root_eq_neg_iff.mp hji'
    have hc : P.coroot j = -P.coroot i := P.coroot_eq_neg_iff.mpr e
    rw [hc, add_neg_cancel] at hk
    exact P.ne_zero' k hk
  have h3 := h i j hji hji'
  have h4 := h j i (fun e => hji e.symm) (fun e => hji' (by rw [e, neg_neg]))
  rw [abs_le] at h3 h4
  have e1 : P.pairing i j = -1 := by omega
  have e2 : P.pairing j i = -1 := by omega
  have hck : P.coroot (P.reflectionPerm j i) = P.coroot k := by
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot, e2, hk, neg_one_smul, sub_neg_eq_add]
  have ek : P.reflectionPerm j i = k := P.coroot.injective hck
  have hrk : P.root k = P.root i + P.root j := by
    rw [← ek, P.root_reflectionPerm, P.reflection_apply_root, e1, neg_one_smul, sub_neg_eq_add]
  rw [hrk, hg, hi, hj, one_mul]
