import OMAStatements.S_mo_368202
import Mathlib

open OMA.S_mo_368202
open scoped Pointwise

private def oracleHom {N : ℕ} (e : ℕ) (c : (ZMod N)ˣ) : Ambient N →* (ZMod N)ˣ where
  toFun := oracle e c
  map_one' := by simp [oracle]
  map_mul' a b := by
    change c ^ (a.1.toAdd + b.1.toAdd) * (a.2 * b.2) ^ e = _
    unfold oracle
    rw [zpow_add, mul_pow]
    ac_rfl

private lemma combine_coord {N : ℕ} (a b : Ambient N) :
    (combine a b).1.toAdd = (a.1.toAdd.gcd b.1.toAdd : ℤ) := by
  rw [Int.gcd_eq_gcd_ab]; simp [combine, mul_comm]

private lemma fold_mem {N : ℕ} (H : Subgroup (Ambient N)) (L : List (Ambient N))
    (h : ∀ a ∈ L, a ∈ H) : L.foldr combine 1 ∈ H := by
  induction L <;> simp_all [combine, H.one_mem, H.mul_mem, H.zpow_mem]

private lemma fold_dvd {N : ℕ} (L : List (Ambient N)) :
    ∀ a ∈ L, (L.foldr combine 1).1.toAdd ∣ a.1.toAdd := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr_cons, combine_coord, List.mem_cons, forall_eq_or_imp]
    exact ⟨Int.gcd_dvd_left _ _, fun b hb => (Int.gcd_dvd_right _ _).trans (ih _ hb)⟩

theorem OMA.solution : type_of% @OMA.S_mo_368202.main := by
  intro p q e hp hq _ hcop _ c
  have : NeZero (p * q) := ⟨Nat.mul_ne_zero hp.ne_zero hq.ne_zero⟩
  have hc : (Nat.card (ZMod (p * q))ˣ).Coprime e := by
    rwa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  let E := powCoprime hc
  let m := E.symm c
  have hm : m ^ e = c := E.apply_symm_apply c
  let t : Ambient (p * q) := (Multiplicative.ofAdd 1, m⁻¹)
  let F := oracleHom e c
  have ht : t ∈ F.ker := by
    change c ^ (1 : ℤ) * (m⁻¹) ^ e = 1
    simp [inv_pow, hm]
  refine ⟨F.ker, ?_, ?_, ?_⟩
  · intro a b
    rw [leftCoset_eq_iff]
    change F a = F b ↔ F (a⁻¹ * b) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  · refine ⟨[t], le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_⟩
    · intro a ha
      change a ∈ [t] at ha
      have hat : a = t := by simpa using ha
      rwa [hat]
    · intro a ha
      have hta : t ∈ Subgroup.closure {a | a ∈ [t]} := Subgroup.subset_closure (by simp)
      have heq : t ^ a.1.toAdd = a := by
        apply Prod.ext
        · apply Multiplicative.toAdd.injective
          simp [t]
        · change (m⁻¹) ^ a.1.toAdd = a.2
          apply E.injective
          simp only [E, powCoprime_apply]
          have h : c ^ a.1.toAdd * a.2 ^ e = 1 := ha
          rw [eq_inv_of_mul_eq_one_right h, ← zpow_natCast, ← zpow_mul]
          generalize a.1.toAdd = k
          rw [zpow_mul', zpow_natCast, inv_pow, hm, inv_zpow]
      rw [← heq]
      exact Subgroup.zpow_mem _ hta _
  · intro L hL
    let v := L.foldr combine 1
    let d := v.1.toAdd
    let D : Subgroup (Ambient (p * q)) :=
      { carrier := {a | d ∣ a.1.toAdd}
        one_mem' := dvd_zero d
        mul_mem' := fun ha hb => dvd_add ha hb
        inv_mem' := fun ha => dvd_neg.mpr ha }
    have hD : F.ker ≤ D := by
      rw [← hL]
      exact (Subgroup.closure_le _).mpr (fold_dvd L)
    have hd : d ∣ 1 := hD ht
    have hd1 : d = 1 := Int.eq_one_of_dvd_one (by cases L <;> simp [v, d, combine_coord]) hd
    have hv : v ∈ F.ker := fold_mem _ L (fun a ha => hL ▸ Subgroup.subset_closure ha)
    have h : c ^ d * v.2 ^ e = 1 := hv
    change (v.2⁻¹) ^ e = c
    rw [hd1, zpow_one] at h
    rw [inv_pow, eq_inv_of_mul_eq_one_right h, inv_inv]
