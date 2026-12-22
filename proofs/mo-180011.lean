import OMAStatements.S_mo_180011
import Mathlib

namespace P180011
open Matrix

abbrev M3 := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev SL3 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def Q8 : List M3 :=
  [!![0,1;2,0], !![0,2;1,0], !![1,0;0,1], !![1,1;1,2], !![1,2;2,2], !![2,0;0,2], !![2,1;1,1],
    !![2,2;2,1]]

theorem Q8_mul : ∀ x ∈ Q8, ∀ y ∈ Q8, x * y ∈ Q8 := by decide +kernel
theorem Q8_pow3 : ∀ x ∈ Q8, x ^ 3 ∈ Q8 := by decide +kernel
theorem Q8_pow4 : ∀ x ∈ Q8, x ^ 4 = 1 := by decide +kernel
theorem Q8_one : (1 : M3) ∈ Q8 := by decide +kernel
theorem scal : ∀ r : ZMod 3, r ^ 2 = 1 → scalar (Fin 2) r ∈ ([!![1,0;0,1], !![2,0;0,2]] : List M3) := by
  decide +kernel

def K : Subgroup SL3 where
  carrier := {g | (g : M3) ∈ Q8}
  mul_mem' := fun {g h} hg hh => by
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_mul] at hg hh ⊢
    exact Q8_mul _ hg _ hh
  one_mem' := by
    simp only [Set.mem_setOf_eq, Matrix.SpecialLinearGroup.coe_one]
    exact Q8_one
  inv_mem' := fun {g} hg => by
    simp only [Set.mem_setOf_eq] at hg ⊢
    have h4 : g ^ 4 = 1 := Subtype.ext (by
      rw [Matrix.SpecialLinearGroup.coe_pow, Q8_pow4 _ hg, Matrix.SpecialLinearGroup.coe_one])
    have h3 : g ^ 3 = g⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h4)
    rw [← h3, Matrix.SpecialLinearGroup.coe_pow]
    exact Q8_pow3 _ hg

theorem center_mem {g : SL3} (hg : g ∈ Subgroup.center SL3) :
    (g : M3) ∈ ([!![1,0;0,1], !![2,0;0,2]] : List M3) := by
  obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
  rw [← hs]
  exact scal r (by simpa using hr)

theorem center_le : Subgroup.center SL3 ≤ K := by
  intro g hg
  have := center_mem hg
  show (g : M3) ∈ Q8
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
  rcases this with h | h <;> rw [h] <;> decide +kernel

def a : SL3 := ⟨!![0,1;2,0], by rw [Matrix.det_fin_two_of]; decide⟩
def b : SL3 := ⟨!![1,1;0,1], by rw [Matrix.det_fin_two_of]; decide⟩
def bi : SL3 := ⟨!![1,2;0,1], by rw [Matrix.det_fin_two_of]; decide⟩

theorem b_inv : b⁻¹ = bi :=
  (inv_eq_of_mul_eq_one_right (Subtype.ext (by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; decide +kernel)))

theorem a_K : a ∈ K := by show (a : M3) ∈ Q8; decide +kernel
theorem bab_K : b * a * b⁻¹ ∈ K := by
  rw [b_inv]; show ((b * a * bi : SL3) : M3) ∈ Q8
  decide +kernel
theorem bab'_K : b⁻¹ * a * b ∈ K := by
  rw [b_inv]; show ((bi * a * b : SL3) : M3) ∈ Q8
  decide +kernel
theorem b_notK : b ∉ K := by
  show ¬ ((b : M3) ∈ Q8); decide +kernel

theorem a_notC : a ∉ Subgroup.center SL3 := by
  intro h; have := center_mem h; revert this; decide +kernel
theorem b_notC : b ∉ Subgroup.center SL3 := by
  intro h; have := center_mem h; revert this; decide +kernel
theorem a2_C : a ^ 2 ∈ Subgroup.center SL3 := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨2, by decide, ?_⟩
  decide +kernel
theorem b3 : b ^ 3 = 1 := Subtype.ext (by decide +kernel)

def words : List (List Bool) :=
  [[], [true], [false], [true, true], [true, false], [false, true], [false, false],
    [true, true, true], [true, true, false], [true, false, true], [true, false, false],
    [false, true, false], [false, false, true], [true, true, true, false], [true, true, false, true],
    [true, true, false, false], [true, false, true, false], [false, true, false, true],
    [false, true, false, false], [false, false, true, false], [true, true, true, false, true],
    [true, true, false, true, false], [true, false, true, false, false],
    [false, false, true, false, true]]

def prodM (w : List Bool) : M3 := (w.map (fun t => if t then !![0,1;2,0] else !![1,1;0,1])).prod
def prodS (w : List Bool) : SL3 := (w.map (fun t => if t then a else b)).prod

theorem all_words : ∀ x y z u : ZMod 3, x * u - y * z = 1 → !![x, y; z, u] ∈ words.map prodM := by
  decide +kernel

theorem prodS_coe (w : List Bool) : ((prodS w : SL3) : M3) = prodM w := by
  induction w with
  | nil => simp [prodS, prodM]
  | cons t w ih =>
    have e : prodS (t :: w) = (if t then a else b) * prodS w := by simp [prodS]
    have e2 : prodM (t :: w) = (if t then !![0,1;2,0] else !![1,1;0,1]) * prodM w := by
      simp [prodM]
    rw [e, e2]
    change ((if t then a else b : SL3) : M3) * ((prodS w : SL3) : M3) = _
    rw [ih]
    cases t <;> rfl

theorem prodS_mem (w : List Bool) : prodS w ∈ Subgroup.closure ({a, b} : Set SL3) := by
  induction w with
  | nil => simp [prodS]
  | cons t w ih =>
    have e : prodS (t :: w) = (if t then a else b) * prodS w := by simp [prodS]
    rw [e]
    refine Subgroup.mul_mem _ ?_ ih
    cases t
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)

theorem gen_SL : Subgroup.closure ({a, b} : Set SL3) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hdet : (g : M3) 0 0 * (g : M3) 1 1 - (g : M3) 0 1 * (g : M3) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  obtain ⟨w, -, hw⟩ := List.mem_map.mp (all_words _ _ _ _ hdet)
  have : g = prodS w := Subtype.ext (by rw [prodS_coe, hw, ← Matrix.eta_fin_two])
  rw [this]
  exact prodS_mem w

end P180011

open P180011 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180011.main) := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let q := QuotientGroup.mk' (Subgroup.center SL3)
  have hA : orderOf (q a) = 2 := by
    apply orderOf_eq_prime
    · rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact a2_C
    · rw [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact a_notC
  have hB : orderOf (q b) = 3 := by
    apply orderOf_eq_prime
    · rw [← map_pow, b3, map_one]
    · rw [Ne, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact b_notC
  have hiff := h (ZMod 3) (q a) (q b) hA hB
  have hgen : Subgroup.closure ({q a, q b} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3))) = ⊤ := by
    rw [← Set.image_pair, ← MonoidHom.map_closure, gen_SL, Subgroup.map_top_of_surjective]
    exact QuotientGroup.mk'_surjective _
  have hN := hiff.mpr hgen
  have hle : Subgroup.closure ({q a, q b * q a * (q b)⁻¹, (q b)⁻¹ * q a * q b} :
      Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 3))) ≤ K.map q := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Subgroup.mem_map_of_mem _ a_K
    · rw [← map_inv, ← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem _ bab_K
    · rw [← map_inv, ← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem _ bab'_K
  rw [hN] at hle
  obtain ⟨k, hk, hkb⟩ := Subgroup.mem_map.mp (hle (Subgroup.mem_top (q b)))
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hkb
  have hkK : k⁻¹ * b ∈ K := center_le hkb
  apply b_notK
  have : b = k * (k⁻¹ * b) := by group
  rw [this]
  exact K.mul_mem hk hkK
