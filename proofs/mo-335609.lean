import OMAStatements.S_mo_335609
import Mathlib

namespace OMA.Aux335609

open CategoryTheory
open Fin.NatCast

universe u

def Z (i j : Fin 6) : Prop := (i.val < 3 ↔ 3 ≤ j.val) ∨ i.val < j.val

instance : DecidableRel Z := fun i j => by unfold Z; infer_instance

lemma Z_split : ∀ i k j : Fin 6, Z i j → Z i k ∨ Z k j := by decide
lemma Z_irrefl : ∀ i : Fin 6, ¬ Z i i := by decide

def vtx : Fin 6 → Fin 4 := ![1, 2, 3, 3, 0, 1]

def aM (K : Type u) [Field K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => if i.val = j.val + 1 ∧ j.val ≠ 2 then 1 else 0

def a2M (K : Type u) [Field K] : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of fun i j => if (i.val = 2 ∧ j.val = 0) ∨ (i.val = 5 ∧ j.val = 3) then 1 else 0

def eM (K : Type u) [Field K] (k : Fin 4) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.diagonal fun p => if vtx p = k then 1 else 0

variable {K : Type u} [Field K]

def Ac (K : Type u) [Field K] : Subalgebra K (Matrix (Fin 6) (Fin 6) K) where
  carrier := {M | M 0 0 = M 5 5 ∧ M 2 2 = M 3 3 ∧ ∀ i j, Z i j → M i j = 0}
  mul_mem' := by
    rintro M N ⟨hM1, hM2, hM⟩ ⟨hN1, hN2, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · simp (disch := decide) only [Matrix.mul_apply, Fin.sum_univ_six, hM, hN, zero_mul, mul_zero,
        add_zero, zero_add]
      rw [hM1, hN1]
    · simp (disch := decide) only [Matrix.mul_apply, Fin.sum_univ_six, hM, hN, zero_mul, mul_zero,
        add_zero, zero_add]
      rw [hM2, hN2]
    · intro i j hij
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases Z_split i k j hij with h | h
      · rw [hM i k h, zero_mul]
      · rw [hN k j h, mul_zero]
  add_mem' := by
    rintro M N ⟨hM1, hM2, hM⟩ ⟨hN1, hN2, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [hM1, hN1]
    · simp [hM2, hN2]
    · intro i j h; simp [hM i j h, hN i j h]
  algebraMap_mem' := by
    intro c
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.algebraMap_matrix_apply]
    · simp [Matrix.algebraMap_matrix_apply]
    · intro i j h
      have : i ≠ j := fun hij => Z_irrefl i (hij ▸ h)
      simp [Matrix.algebraMap_matrix_apply, this]

lemma aM_mem : aM K ∈ Ac K := by
  refine ⟨?_, ?_, ?_⟩
  · simp [aM]
  · simp [aM]
  · intro i j h
    have : ¬ (i.val = j.val + 1 ∧ j.val ≠ 2) := by revert i j; decide
    simp [aM, this]

lemma eM_mem (k : Fin 4) : eM K k ∈ Ac K := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [eM, Matrix.diagonal_apply_eq]; rfl
  · simp only [eM, Matrix.diagonal_apply_eq]; rfl
  · intro i j h
    have : i ≠ j := fun hij => Z_irrefl i (hij ▸ h)
    simp [eM, Matrix.diagonal_apply_ne _ this]

def e (k : Fin 4) : Ac K := ⟨eM K k, eM_mem k⟩
def a : Ac K := ⟨aM K, aM_mem⟩

def c : Fin 4 → ℕ := ![2, 3, 2, 3]

lemma e_mul (i j : Fin 4) : (e i : Ac K) * e j = if i = j then e i else 0 := by
  apply Subtype.ext
  split_ifs with h
  · subst h
    change eM K i * eM K i = eM K i
    simp only [eM, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; split_ifs <;> simp
  · change eM K i * eM K j = 0
    simp only [eM, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_zero]
    congr 1; funext p; split_ifs with h1 h2 <;> simp_all

lemma e_idem (i : Fin 4) : (e i : Ac K) * e i = e i := by rw [e_mul, if_pos rfl]

lemma e_orth {i j : Fin 4} (h : i ≠ j) : (e i : Ac K) * e j = 0 := by rw [e_mul, if_neg h]

lemma sum_e : ∑ k, (e k : Ac K) = 1 := by
  apply Subtype.ext
  have h1 := map_sum (Ac K).val (fun k => e k) Finset.univ
  change (Ac K).val (∑ k, e k) = (Ac K).val 1
  rw [h1, map_one]
  change ∑ k, eM K k = 1
  ext p q
  rw [Matrix.sum_apply]
  by_cases hpq : p = q
  · subst hpq
    simp [eM, Matrix.diagonal_apply_eq]
  · simp [eM, Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]

lemma aM_vtx : ∀ p q : Fin 6, (p.val = q.val + 1 ∧ q.val ≠ 2) → vtx p = vtx q + 1 := by decide

lemma a_e (k : Fin 4) : (a : Ac K) * e k = e (k + 1) * a := by
  apply Subtype.ext
  change aM K * eM K k = eM K (k+1) * aM K
  ext p q
  simp only [eM, Matrix.mul_diagonal, Matrix.diagonal_mul, aM, Matrix.of_apply]
  by_cases h : p.val = q.val + 1 ∧ q.val ≠ 2
  · rw [if_pos h, aM_vtx p q h]
    by_cases hk : vtx q = k
    · simp [hk]
    · have : vtx q + 1 ≠ k + 1 := fun h' => hk (add_right_cancel h')
      simp [hk, this]
  · simp [h]

lemma aM_sq : aM K * aM K = a2M K := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aM, a2M, Matrix.mul_apply, Fin.sum_univ_six]

lemma aM_cube : aM K * a2M K = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aM, a2M, Matrix.mul_apply, Fin.sum_univ_six]

lemma a_sq_val : ((a : Ac K) ^ 2).1 = a2M K := by
  rw [pow_two]; exact aM_sq

lemma a_cube : (a : Ac K) ^ 3 = 0 := by
  apply Subtype.ext
  rw [pow_succ', Subalgebra.coe_mul, a_sq_val]
  exact aM_cube

lemma apow_ge (t : ℕ) (ht : 3 ≤ t) : (a : Ac K) ^ t = 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [pow_add, a_cube, zero_mul]

lemma apow_e (k : Fin 4) (t : ℕ) : (a : Ac K) ^ t * e k = e (k + (t : Fin 4)) * a ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, a_e, mul_assoc, ← pow_succ']
    congr 2
    rw [Nat.cast_succ, add_assoc]

lemma apow_c (k : Fin 4) : (a : Ac K) ^ (c k) * e k = 0 := by
  fin_cases k
  · apply Subtype.ext
    change ((a : Ac K) ^ 2).1 * eM K 0 = 0
    rw [a_sq_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a2M, eM, vtx, Matrix.mul_diagonal]
  · simp [c, a_cube]
  · apply Subtype.ext
    change ((a : Ac K) ^ 2).1 * eM K 2 = 0
    rw [a_sq_val]
    ext i j; fin_cases i <;> fin_cases j <;> simp [a2M, eM, vtx, Matrix.mul_diagonal]
  · simp [c, a_cube]

def colI : Fin 4 → Fin 6 := ![4, 0, 1, 3]

def kap (k : Fin 4) (t : ℕ) : Ac K →ₗ[K] K where
  toFun r := r.1 (colI k + (t : Fin 6)) (colI k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma kap_apply (k : Fin 4) (t : ℕ) (r : Ac K) : kap k t r = r.1 (colI k + (t : Fin 6)) (colI k) := rfl

lemma vtx_colI : ∀ k : Fin 4, vtx (colI k) = k := by decide

lemma kap_mul_e (k : Fin 4) (t : ℕ) (r : Ac K) : kap k t (r * e k) = kap k t r := by
  rw [kap_apply, kap_apply]
  change (r.1 * eM K k) _ _ = _
  simp [eM, Matrix.mul_diagonal, vtx_colI]

lemma colI_cases : ∀ (i : Fin 4) (t : Fin 3) (k : Fin 4),
    (vtx (colI i + ((t : ℕ) : Fin 6)) = k ↔ k = i + ((t : ℕ) : Fin 4)) ∨
      Z (colI i + ((t : ℕ) : Fin 6)) (colI i) := by decide

lemma kap_e_mul (i k : Fin 4) (t : ℕ) (ht : t < 3) (r : Ac K) :
    kap i t (e k * r) = if k = i + (t : Fin 4) then kap i t r else 0 := by
  rw [kap_apply, kap_apply]
  change (eM K k * r.1) _ _ = _
  simp only [eM, Matrix.diagonal_mul]
  rcases colI_cases i ⟨t, ht⟩ k with h | h
  · simp only at h
    by_cases hk : k = i + (t : Fin 4)
    · rw [if_pos hk, if_pos (h.mpr hk), one_mul]
    · rw [if_neg hk, if_neg (fun h' => hk (h.mp h')), zero_mul]
  · simp only at h
    rw [r.2.2.2 _ _ h]; simp

lemma apow_val (t : ℕ) : ((a : Ac K) ^ t).1 = (aM K) ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, Subalgebra.coe_mul, ih, pow_succ]; rfl

lemma kap_apow (k : Fin 4) (t u : ℕ) (ht : t < 3) :
    kap k t ((a : Ac K) ^ u * e k) = if t = u ∧ u < c k then 1 else 0 := by
  rw [kap_mul_e]
  by_cases hu : 3 ≤ u
  · rw [apow_ge u hu, map_zero, if_neg]; omega
  · push_neg at hu
    rw [kap_apply, apow_val]
    fin_cases k <;> interval_cases u <;> interval_cases t <;>
      simp [colI, c, aM, Matrix.mul_apply, Fin.sum_univ_six, pow_two]

lemma kap_one (k : Fin 4) (t : ℕ) (ht : t < 3) : kap k t (1 : Ac K) = if t = 0 then 1 else 0 := by
  have := kap_apow (K := K) k t 0 ht
  rw [pow_zero] at this
  rw [← kap_mul_e, this]
  fin_cases k <;> simp [c]

lemma span_e (k : Fin 4) (r : Ac K) :
    r * e k = ∑ t ∈ Finset.range 3, kap k t r • ((a : Ac K) ^ t * e k) := by
  obtain ⟨M, hM1, hM2, hM⟩ := r
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [Subalgebra.coe_smul, Subalgebra.coe_mul, apow_val, kap_apply]
  change M * eM K k = _ • (aM K ^ 0 * eM K k) + _ • (aM K ^ 1 * eM K k) + _ • (aM K ^ 2 * eM K k)
  rw [pow_two, aM_sq, pow_one, pow_zero, one_mul]
  ext p q
  simp only [eM, Matrix.mul_diagonal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  by_cases hq : vtx q = k
  · simp only [if_pos hq, mul_one]
    subst hq
    fin_cases q <;> fin_cases p <;>
      simp (disch := decide) [colI, vtx, aM, a2M, hM, hM1, hM2]
  · simp [if_neg hq]
    intro h1 h2; subst h1; exact absurd h2 hq

lemma kap_shift (j j' : Fin 4) (m t : ℕ) (hj : j' = j + (m : Fin 4)) (h : t + m < c j)
    (r : Ac K) : kap j (t + m) (r * a ^ m) = kap j' t r := by
  obtain ⟨M, hM1, hM2, hM⟩ := r
  rw [kap_apply, kap_apply]
  simp only [Subalgebra.coe_mul, apow_val]
  have hm : m < 3 := by fin_cases j <;> simp [c] at h <;> omega
  have ht : t < 3 := by fin_cases j <;> simp [c] at h <;> omega
  fin_cases j <;> simp [c] at h <;> interval_cases m <;> interval_cases t <;> (try omega) <;>
    (obtain rfl : j' = _ := hj) <;>
    simp (disch := decide) [colI, aM, Matrix.mul_apply, Fin.sum_univ_six, pow_two, hM, hM1, hM2]


lemma ne_add_self (i : Fin 4) (t : ℕ) (h0 : 0 < t) (h3 : t < 4) : i ≠ i + (t : Fin 4) := by
  intro h
  have : ((t : ℕ) : Fin 4) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  interval_cases t <;> simp at this

variable (K) in
def J (i : Fin 4) (L : ℕ) : Submodule (Ac K) (Ac K) :=
  Submodule.span (Ac K) {1 - e i, a ^ L * e i}

variable (K) in
def U (i : Fin 4) (L : ℕ) : ModuleCat.{u} (Ac K) := ModuleCat.of (Ac K) (Ac K ⧸ J K i L)

variable (K) in
def g (i : Fin 4) (L : ℕ) : U K i L := (Submodule.Quotient.mk 1 : Ac K ⧸ J K i L)

variable (K) in
def mkU (i : Fin 4) (L : ℕ) (r : Ac K) : U K i L := (Submodule.Quotient.mk r : Ac K ⧸ J K i L)

variable {i : Fin 4} {L : ℕ}

lemma one_sub_mem : (1 - e i : Ac K) ∈ J K i L := Submodule.subset_span (Set.mem_insert _ _)

lemma aL_mem : ((a : Ac K) ^ L * e i) ∈ J K i L :=
  Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

lemma mul_one_sub_mem (r : Ac K) : r * (1 - e i) ∈ J K i L := (J K i L).smul_mem r one_sub_mem

lemma mk_eq (r : Ac K) : mkU K i L r = r • g K i L := by
  change (Submodule.Quotient.mk r : Ac K ⧸ J K i L) = r • (Submodule.Quotient.mk 1 : Ac K ⧸ J K i L)
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

lemma U_gen (x : U K i L) : ∃ r : Ac K, x = r • g K i L := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (J K i L) (show Ac K ⧸ J K i L from x)
  exact ⟨r, mk_eq r⟩

lemma smul_g_eq_zero (r : Ac K) : r • g K i L = 0 ↔ r ∈ J K i L := by
  rw [← mk_eq]
  exact Submodule.Quotient.mk_eq_zero _

lemma mkU_eq_iff (r s : Ac K) : mkU K i L r = mkU K i L s ↔ r - s ∈ J K i L :=
  Submodule.Quotient.eq _

lemma memJ_of (r : Ac K) (h : ∀ t < L, kap i t r = 0) : r ∈ J K i L := by
  have hr : r = r * (1 - e i) + r * e i := by rw [mul_sub, mul_one, sub_add_cancel]
  rw [hr]
  refine add_mem (mul_one_sub_mem r) ?_
  rw [span_e]
  refine Submodule.sum_mem _ fun t _ => ?_
  by_cases ht : t < L
  · rw [h t ht, zero_smul]; exact zero_mem _
  · push Not at ht
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
    have : (a : Ac K) ^ (L + s) * e i = a ^ s * (a ^ L * e i) := by
      rw [← mul_assoc, ← pow_add, add_comm]
    rw [this]
    exact Submodule.smul_of_tower_mem _ _ ((J K i L).smul_mem _ aL_mem)

lemma kap_of_mem (r : Ac K) (hr : r ∈ J K i L) (t : ℕ) (ht : t < L) (ht3 : t < 3) :
    kap i t r = 0 := by
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp hr
  rw [← kap_mul_e]
  simp only [smul_eq_mul, add_mul]
  have h0 : x * (1 - e i) * e i = 0 := by rw [mul_assoc, sub_mul, one_mul, e_idem, sub_self, mul_zero]
  have h1 : y * (a ^ L * e i) * e i =
      ∑ s ∈ Finset.range 3, kap (i + (L : Fin 4)) s y • ((a : Ac K) ^ (s + L) * e i) := by
    rw [mul_assoc, mul_assoc, e_idem, apow_e, ← mul_assoc, span_e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_mul_assoc, mul_assoc, ← apow_e, ← mul_assoc, ← pow_add]
  rw [h0, h1, zero_add, map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [map_smul, kap_apow i t (s + L) ht3, if_neg (by omega), smul_zero]

lemma e_g : (e i : Ac K) • g K i L = g K i L := by
  rw [← mk_eq, g, ← mkU, mkU_eq_iff]
  rw [show (e i : Ac K) - 1 = -(1 - e i) by abel]
  exact neg_mem one_sub_mem

lemma aL_g : ((a : Ac K) ^ L) • g K i L = 0 := by
  rw [smul_g_eq_zero]
  have : (a : Ac K) ^ L = a ^ L * (1 - e i) + a ^ L * e i := by rw [mul_sub, mul_one, sub_add_cancel]
  rw [this]
  exact add_mem (mul_one_sub_mem _) aL_mem

variable (K) in
def lift (i : Fin 4) (L : ℕ) (X : ModuleCat.{u} (Ac K)) (x : X) (h1 : (e i : Ac K) • x = x)
    (h2 : ((a : Ac K) ^ L) • x = 0) : U K i L ⟶ X :=
  ModuleCat.ofHom ((J K i L).liftQ (LinearMap.toSpanSingleton (Ac K) X x) (by
    rw [J, Submodule.span_le]
    rintro _ (rfl | rfl)
    · simp [LinearMap.toSpanSingleton_apply, sub_smul, h1]
    · simp [LinearMap.toSpanSingleton_apply, mul_smul, h1, h2]))

lemma lift_g (X : ModuleCat.{u} (Ac K)) (x : X) (h1 : (e i : Ac K) • x = x)
    (h2 : ((a : Ac K) ^ L) • x = 0) : lift K i L X x h1 h2 (g K i L) = x := by
  first
  | (change (1 : Ac K) • x = x; exact one_smul _ x)
  | simp [lift, g, LinearMap.toSpanSingleton_apply]

lemma hom_ext' {X : ModuleCat.{u} (Ac K)} (f f' : U K i L ⟶ X)
    (h : f (g K i L) = f' (g K i L)) : f = f' := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨r, rfl⟩ := U_gen y
  change f.hom (r • g K i L) = f'.hom (r • g K i L)
  rw [map_smul, map_smul]
  exact congrArg (r • ·) h

lemma e_smul_U (k : Fin 4) (hL : L ≤ 3) (h : ∀ t < L, k ≠ i + (t : Fin 4)) (x : U K i L) :
    (e k : Ac K) • x = 0 := by
  obtain ⟨r, rfl⟩ := U_gen x
  rw [smul_smul, smul_g_eq_zero]
  apply memJ_of
  intro t ht
  rw [kap_e_mul i k t (by omega), if_neg (h t ht)]

lemma eq_scalar (x : U K i L) (hx : (e i : Ac K) • x = x) (hL : L ≤ 3) :
    ∃ κ : K, x = algebraMap K (Ac K) κ • g K i L := by
  obtain ⟨r, rfl⟩ := U_gen x
  refine ⟨kap i 0 r, ?_⟩
  rw [← hx, smul_smul, ← sub_eq_zero, ← sub_smul, smul_g_eq_zero]
  apply memJ_of
  intro t ht
  rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, kap_one i t (by omega),
    kap_e_mul i i t (by omega)]
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0; simp
  · rw [if_neg (ne_add_self i t h0 (by omega)), if_neg (by omega)]; simp

lemma g_ne_zero (hL : 1 ≤ L) : g K i L ≠ 0 := by
  intro h
  have h1 : (1 : Ac K) • g K i L = 0 := by rw [one_smul, h]
  rw [smul_g_eq_zero] at h1
  have := kap_of_mem (1 : Ac K) h1 0 hL (by norm_num)
  rw [kap_one i 0 (by norm_num)] at this
  simp at this

lemma apow_g_ne_zero (s : ℕ) (hs : s < L) (hc : s < c i) : ((a : Ac K) ^ s) • g K i L ≠ 0 := by
  intro h
  rw [smul_g_eq_zero] at h
  have hs3 : s < 3 := by fin_cases i <;> simp [c] at hc <;> omega
  have := kap_of_mem _ h s hs hs3
  rw [← kap_mul_e, kap_apow i s s hs3, if_pos ⟨rfl, hc⟩] at this
  exact one_ne_zero this

lemma endo_scalar (f : U K i L ⟶ U K i L) (hL : L ≤ 3) :
    ∃ κ : K, ∀ v, f v = algebraMap K (Ac K) κ • v := by
  obtain ⟨κ, hκ⟩ := eq_scalar (f (g K i L)) (by
    change (e i : Ac K) • f.hom (g K i L) = f.hom (g K i L)
    rw [← map_smul, e_g]) hL
  refine ⟨κ, fun v => ?_⟩
  obtain ⟨r, rfl⟩ := U_gen v
  change f.hom (r • g K i L) = _
  rw [map_smul]
  change r • f (g K i L) = _
  rw [hκ, smul_smul, smul_smul, Algebra.commutes]

lemma projU (j : Fin 4) : Projective (U K j (c j)) := by
  rw [U, ← IsProjective.iff_projective]
  let ι : (Ac K ⧸ J K j (c j)) →ₗ[Ac K] Ac K :=
    (J K j (c j)).liftQ (LinearMap.toSpanSingleton (Ac K) (Ac K) (e j)) (by
      rw [J, Submodule.span_le]
      rintro _ (rfl | rfl)
      · simp [LinearMap.toSpanSingleton_apply, sub_mul, e_idem]
      · simp [LinearMap.toSpanSingleton_apply, mul_assoc, e_idem, apow_c])
  refine Module.Projective.of_split ι (J K j (c j)).mkQ ?_
  apply LinearMap.ext
  intro x
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  simp only [LinearMap.comp_apply, ι, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
    smul_eq_mul, Submodule.mkQ_apply, LinearMap.id_apply]
  rw [Submodule.Quotient.eq]
  rw [show r * e j - r = -(r * (1 - e j)) by rw [mul_sub, mul_one, neg_sub]]
  exact neg_mem (mul_one_sub_mem r)

lemma c_le : ∀ j : Fin 4, c j ≤ 3 := by decide

variable (K) in
def ιS (j : Fin 4) (m : ℕ) (hm : m ≤ c j) : U K (j + (m : Fin 4)) (c j - m) ⟶ U K j (c j) :=
  lift K _ _ _ (((a : Ac K) ^ m) • g K j (c j))
    (by rw [smul_smul, ← apow_e, mul_smul, e_g])
    (by rw [smul_smul, ← pow_add, Nat.sub_add_cancel hm, aL_g])

variable (K) in
def πS (j : Fin 4) (m : ℕ) (hm : m ≤ c j) : U K j (c j) ⟶ U K j m :=
  lift K j (c j) (U K j m) (g K j m) e_g
    (by rw [show c j = (c j - m) + m by omega, pow_add, mul_smul, aL_g, smul_zero])

lemma ιS_g (j : Fin 4) (m : ℕ) (hm : m ≤ c j) :
    ιS K j m hm (g K _ _) = ((a : Ac K) ^ m) • g K j (c j) := lift_g _ _ _ _

lemma πS_g (j : Fin 4) (m : ℕ) (hm : m ≤ c j) : πS K j m hm (g K _ _) = g K j m := lift_g _ _ _ _

variable (K) in
def SES (j : Fin 4) (m : ℕ) (hm : m ≤ c j) : ShortComplex (ModuleCat.{u} (Ac K)) :=
  ShortComplex.mk (ιS K j m hm) (πS K j m hm) (by
    apply hom_ext'
    rw [ConcreteCategory.comp_apply, ιS_g, map_smul, πS_g, aL_g]
    simp)

lemma SES_exact (j : Fin 4) (m : ℕ) (hm : m ≤ c j) : (SES K j m hm).ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro x2 hx2
    obtain ⟨r, rfl⟩ := U_gen x2
    have hr : r ∈ J K j m := by
      rw [← smul_g_eq_zero]
      change πS K j m hm (r • g K j (c j)) = 0 at hx2
      rwa [map_smul, πS_g] at hx2
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.mp hr
    refine ⟨y • g K _ _, ?_⟩
    change ιS K j m hm (y • g K _ _) = _
    rw [map_smul, ιS_g, add_smul, smul_eq_mul, smul_eq_mul, mul_smul, mul_smul, sub_smul, one_smul,
      e_g, sub_self, smul_zero, zero_add, mul_smul, e_g]
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := U_gen x
    change ιS K j m hm (r • g K _ _) = 0 at hx
    rw [map_smul, ιS_g, smul_smul, smul_g_eq_zero] at hx
    show r • g K (j + (m : Fin 4)) (c j - m) = 0
    rw [smul_g_eq_zero]
    apply memJ_of
    intro t ht
    have h3 := c_le j
    rw [← kap_shift j (j + (m : Fin 4)) m t rfl (by omega) r]
    exact kap_of_mem _ hx (t + m) (by omega) (by omega)
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    intro y
    obtain ⟨r, rfl⟩ := U_gen y
    exact ⟨r • g K j (c j), by
      change πS K j m hm (r • g K j (c j)) = _
      rw [map_smul, πS_g]⟩

lemma ext_shift {S : ShortComplex (ModuleCat.{u} (Ac K))} (hS : S.ShortExact) [Projective S.X₂]
    (X : ModuleCat.{u} (Ac K)) (n : ℕ) (h : Subsingleton (Abelian.Ext S.X₁ X (n + 1))) :
    Subsingleton (Abelian.Ext S.X₃ X (n + 2)) := by
  have hs := precomp_extClass_surjective_of_projective_X₂ X hS (n + 1)
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', rfl⟩ := hs x
  obtain ⟨y', rfl⟩ := hs y
  rw [Subsingleton.elim x' y']

lemma ext_one {S : ShortComplex (ModuleCat.{u} (Ac K))} (hS : S.ShortExact) [Projective S.X₂]
    (X : ModuleCat.{u} (Ac K)) (h : ∀ φ : S.X₁ ⟶ X, φ = 0) :
    Subsingleton (Abelian.Ext S.X₃ X 1) := by
  suffices H : ∀ x : Abelian.Ext S.X₃ X 1, x = 0 from ⟨fun x y => by rw [H x, H y]⟩
  intro x
  obtain ⟨x₁, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₃ hS X x
    (Abelian.Ext.eq_zero_of_projective _) (n₀ := 0) rfl
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply x₁, h (Abelian.Ext.homEquiv₀ x₁), Abelian.Ext.mk₀_zero,
    Abelian.Ext.comp_zero]

lemma ext_proj (P X : ModuleCat.{u} (Ac K)) [Projective P] (n : ℕ) :
    Subsingleton (Abelian.Ext P X (n + 1)) :=
  ⟨fun x y => by rw [Abelian.Ext.eq_zero_of_projective x, Abelian.Ext.eq_zero_of_projective y]⟩

lemma hom_zero_of (j : Fin 4) (m : ℕ) (X : ModuleCat.{u} (Ac K))
    (hX : ∀ x : X, (e j : Ac K) • x = 0) (φ : U K j m ⟶ X) : φ = 0 := by
  apply hom_ext'
  conv_lhs => rw [← e_g]
  rw [map_smul, hX]
  simp

lemma ExtU (j : Fin 4) (m : ℕ) (j' : Fin 4) (m' : ℕ) (hm : m ≤ c j) (hj : j' = j + (m : Fin 4))
    (hm' : m' = c j - m) (X : ModuleCat.{u} (Ac K)) (hX : ∀ x : X, (e j' : Ac K) • x = 0)
    (hrest : ∀ n, Subsingleton (Abelian.Ext (U K j' m') X (n + 1))) :
    ∀ n, Subsingleton (Abelian.Ext (U K j m) X (n + 1)) := by
  subst hj hm'
  have hS := SES_exact (K := K) j m hm
  have : Projective (SES K j m hm).X₂ := projU j
  intro n
  cases n with
  | zero => exact ext_one hS X (fun φ => hom_zero_of _ _ X hX φ)
  | succ n => exact ext_shift hS X n (hrest n)

lemma ExtP (j : Fin 4) (X : ModuleCat.{u} (Ac K)) :
    ∀ n, Subsingleton (Abelian.Ext (U K j (c j)) X (n + 1)) := fun n => by
  have := projU (K := K) j
  exact ext_proj _ X n

lemma ext_all (k : Fin 4) (L : ℕ) (h1 : 1 ≤ L) (h2 : L ≤ c k) (X : ModuleCat.{u} (Ac K))
    (hX : ∀ j : Fin 4, (∀ x : U K k L, (e j : Ac K) • x = 0) → ∀ x : X, (e j : Ac K) • x = 0) :
    ∀ n, Subsingleton (Abelian.Ext (U K k L) X (n + 1)) := by
  have sup : ∀ j : Fin 4, (∀ t < L, j ≠ k + (t : Fin 4)) → ∀ x : X, (e j : Ac K) • x = 0 :=
    fun j hj => hX j (e_smul_U j (by have := c_le k; omega) hj)
  fin_cases k <;> simp [c] at h2 <;> interval_cases L
  · exact ExtU 0 1 1 1 (by decide) (by decide) (by decide) X (sup 1 (by decide))
      (ExtU 1 1 2 2 (by decide) (by decide) (by decide) X (sup 2 (by decide)) (ExtP 2 X))
  · exact ExtP 0 X
  · exact ExtU 1 1 2 2 (by decide) (by decide) (by decide) X (sup 2 (by decide)) (ExtP 2 X)
  · exact ExtU 1 2 3 1 (by decide) (by decide) (by decide) X (sup 3 (by decide))
      (ExtU 3 1 0 2 (by decide) (by decide) (by decide) X (sup 0 (by decide)) (ExtP 0 X))
  · exact ExtP 1 X
  · exact ExtU 2 1 3 1 (by decide) (by decide) (by decide) X (sup 3 (by decide))
      (ExtU 3 1 0 2 (by decide) (by decide) (by decide) X (sup 0 (by decide)) (ExtP 0 X))
  · exact ExtP 2 X
  · exact ExtU 3 1 0 2 (by decide) (by decide) (by decide) X (sup 0 (by decide)) (ExtP 0 X)
  · exact ExtU 3 2 1 1 (by decide) (by decide) (by decide) X (sup 1 (by decide))
      (ExtU 1 1 2 2 (by decide) (by decide) (by decide) X (sup 2 (by decide)) (ExtP 2 X))
  · exact ExtP 3 X

open CategoryTheory.Limits

lemma comm_alg {M : ModuleCat.{u} (Ac K)} (x : Ac K) (κ : K) (y : M) :
    x • (algebraMap K (Ac K) κ • y) = algebraMap K (Ac K) κ • (x • y) := by
  rw [smul_smul, smul_smul, Algebra.commutes]

lemma lin_of_gens {M N : ModuleCat.{u} (Ac K)} (f : M →+ N)
    (he : ∀ (j : Fin 4) (y : M), f ((e j : Ac K) • y) = (e j : Ac K) • f y)
    (ha : ∀ y : M, f ((a : Ac K) • y) = (a : Ac K) • f y)
    (hk : ∀ (κ : K) (y : M), f (algebraMap K (Ac K) κ • y) = algebraMap K (Ac K) κ • f y)
    (b : Ac K) (y : M) : f (b • y) = b • f y := by
  have hat : ∀ (t : ℕ) (w : M), f (((a : Ac K) ^ t) • w) = ((a : Ac K) ^ t) • f w := by
    intro t
    induction t with
    | zero => intro w; simp
    | succ t ih => intro w; rw [pow_succ', mul_smul, ha, ih, ← mul_smul]
  have hb : b = ∑ j, ∑ t ∈ Finset.range 3, kap j t b • ((a : Ac K) ^ t * e j) := by
    conv_lhs => rw [← mul_one b, ← sum_e, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => span_e j b
  rw [hb, Finset.sum_smul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Algebra.smul_def, mul_smul, hk, hat, he]

lemma exists_top (M : ModuleCat.{u} (Ac K)) (hM : ∃ y : M, y ≠ 0) :
    ∃ T : ℕ, T ≤ 2 ∧ (∃ y : M, ((a : Ac K) ^ T) • y ≠ 0) ∧
      ∀ y : M, ((a : Ac K) ^ (T + 1)) • y = 0 := by
  by_cases h2 : ∃ y : M, ((a : Ac K) ^ 2) • y ≠ 0
  · exact ⟨2, le_rfl, h2, fun y => by rw [a_cube, zero_smul]⟩
  · push Not at h2
    by_cases h1 : ∃ y : M, ((a : Ac K) ^ 1) • y ≠ 0
    · exact ⟨1, by norm_num, h1, h2⟩
    · push Not at h1
      obtain ⟨y, hy⟩ := hM
      exact ⟨0, by norm_num, ⟨y, by rwa [pow_zero, one_smul]⟩, h1⟩

lemma exists_vertex (M : ModuleCat.{u} (Ac K)) (T : ℕ) (y : M) (hy : ((a : Ac K) ^ T) • y ≠ 0) :
    ∃ k : Fin 4, ((a : Ac K) ^ T) • ((e k : Ac K) • y) ≠ 0 := by
  by_contra h
  push Not at h
  apply hy
  have : y = ∑ k, (e k : Ac K) • y := by rw [← Finset.sum_smul, sum_e, one_smul]
  rw [this, Finset.smul_sum]
  exact Finset.sum_eq_zero fun k _ => h k

lemma ej_apow_g (j k : Fin 4) (t L : ℕ) :
    (e j : Ac K) • (((a : Ac K) ^ t) • g K k L) =
      if j = k + (t : Fin 4) then ((a : Ac K) ^ t) • g K k L else 0 := by
  conv_lhs => rw [← e_g]
  rw [smul_smul, smul_smul, mul_assoc, apow_e, ← mul_assoc, e_mul]
  split_ifs with h
  · subst h
    rw [← apow_e, mul_smul, e_g]
  · rw [zero_mul, zero_smul]

lemma retraction (M : ModuleCat.{u} (Ac K)) (k : Fin 4) (T : ℕ) (hT : T ≤ 2) (x : M)
    (hx : (e k : Ac K) • x = x) (hxT : ((a : Ac K) ^ T) • x ≠ 0)
    (hkill : ∀ y : M, ((a : Ac K) ^ (T + 1)) • y = 0) :
    ∃ (s : U K k (T + 1) ⟶ M) (r : M ⟶ U K k (T + 1)), s ≫ r = 𝟙 _ := by
  let MK := (ModuleCat.restrictScalars (algebraMap K (Ac K))).obj M
  let v : M := ((a : Ac K) ^ T) • x
  obtain ⟨φ0, hφ0⟩ : ∃ φ0 : Module.Dual K MK, φ0 (v : MK) ≠ 0 := by
    by_contra h
    push Not at h
    exact hxT ((Module.forall_dual_apply_eq_zero_iff (V := MK) K v).mp h)
  let ψ : M → K := fun y => (φ0 (v : MK))⁻¹ * φ0 (y : MK)
  have ψ_add : ∀ y z : M, ψ (y + z) = ψ y + ψ z := by
    intro y z
    simp only [ψ]
    rw [← mul_add]
    congr 1
    exact φ0.map_add (y : MK) (z : MK)
  have ψ_zero : ψ 0 = 0 := by
    simp only [ψ]
    rw [mul_eq_zero]
    right
    exact φ0.map_zero
  have ψ_smul : ∀ (κ : K) (y : M), ψ (algebraMap K (Ac K) κ • y) = κ * ψ y := by
    intro κ y
    simp only [ψ]
    rw [mul_left_comm]
    congr 1
    exact φ0.map_smul κ (y : MK)
  have ψ_v : ψ (((a : Ac K) ^ T) • x) = 1 := inv_mul_cancel₀ hφ0
  let rf : M → U K k (T + 1) := fun y =>
    ∑ t ∈ Finset.range (T + 1), algebraMap K (Ac K)
      (ψ (((a : Ac K) ^ (T - t)) • (e (k + (t : Fin 4)) : Ac K) • y)) •
        (((a : Ac K) ^ t) • g K k (T + 1))
  have rf_add : ∀ y z : M, rf (y + z) = rf y + rf z := by
    intro y z
    simp only [rf, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_add, smul_add, ψ_add, map_add, add_smul]
  let rA : M →+ U K k (T + 1) := AddMonoidHom.mk' rf rf_add
  have he : ∀ (j : Fin 4) (y : M), rA ((e j : Ac K) • y) = (e j : Ac K) • rA y := by
    intro j y
    simp only [rA, AddMonoidHom.mk'_apply, rf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [comm_alg, ej_apow_g, ← mul_smul (e (k + (t : Fin 4)) : Ac K) (e j : Ac K), e_mul]
    by_cases hj : k + (t : Fin 4) = j
    · rw [if_pos hj, if_pos hj.symm]
    · rw [if_neg hj, if_neg (Ne.symm hj), zero_smul, smul_zero, ψ_zero, map_zero, zero_smul,
        smul_zero]
  have ha : ∀ y : M, rA ((a : Ac K) • y) = (a : Ac K) • rA y := by
    intro y
    simp only [rA, AddMonoidHom.mk'_apply, rf, Finset.smul_sum]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : ψ (((a : Ac K) ^ (T - 0)) • (e (k + ((0 : ℕ) : Fin 4)) : Ac K) • (a : Ac K) • y) = 0 := by
      rw [smul_smul (e _ : Ac K), ← sub_add_cancel (k + ((0 : ℕ) : Fin 4)) 1, ← a_e, mul_smul,
        smul_smul, ← pow_succ, Nat.sub_zero, hkill, ψ_zero]
    rw [h0, map_zero, zero_smul, add_zero, comm_alg, smul_smul (a : Ac K), ← pow_succ', aL_g,
      smul_zero, add_zero]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    rw [comm_alg, smul_smul (a : Ac K), ← pow_succ']
    congr 3
    rw [smul_smul (e _ : Ac K), Nat.cast_succ, ← add_assoc, ← a_e, mul_smul, smul_smul,
      ← pow_succ]
    congr 2
    omega
  have hk : ∀ (κ : K) (y : M), rA (algebraMap K (Ac K) κ • y) = algebraMap K (Ac K) κ • rA y := by
    intro κ y
    simp only [rA, AddMonoidHom.mk'_apply, rf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [comm_alg, comm_alg, ψ_smul, map_mul, mul_smul]
  let r : M ⟶ U K k (T + 1) := ModuleCat.ofHom
    { toFun := rA, map_add' := rA.map_add, map_smul' := lin_of_gens rA he ha hk }
  let s : U K k (T + 1) ⟶ M := lift K k (T + 1) M x hx (hkill x)
  refine ⟨s, r, hom_ext' _ _ ?_⟩
  rw [ConcreteCategory.comp_apply, lift_g]
  change rf x = g K k (T + 1)
  simp only [rf]
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.cast_zero, add_zero, Nat.sub_zero, hx, ψ_v, map_one, pow_zero, one_smul]
  · intro t ht h0
    rw [Finset.mem_range] at ht
    rw [← hx, smul_smul (e _ : Ac K), e_orth (Ne.symm (ne_add_self k t (Nat.pos_of_ne_zero h0)
      (by omega))), zero_smul, smul_zero, ψ_zero, map_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos T)) h

lemma split_iso {R : Type u} [Ring R] {M N : ModuleCat.{u} R} (hN : ¬ IsZero N) (s : N ⟶ M)
    (r : M ⟶ N) (hsr : s ≫ r = 𝟙 N) (hM : Indecomposable M) : Nonempty (M ≅ N) := by
  have hsr' : ∀ u, r.hom (s.hom u) = u := fun u => congrArg (fun f => f.hom u) hsr
  let Z := ModuleCat.of R (LinearMap.ker r.hom)
  let incl : Z ⟶ M := ModuleCat.ofHom (LinearMap.ker r.hom).subtype
  let p : M ⟶ Z := ModuleCat.ofHom (LinearMap.codRestrict (LinearMap.ker r.hom)
      (LinearMap.id - s.hom ∘ₗ r.hom) (fun y => by simp [LinearMap.mem_ker, hsr']))
  have h1 : s ≫ p = 0 := by
    ext u
    change s.hom u - s.hom (r.hom (s.hom u)) = 0
    rw [hsr', sub_self]
  have h2 : incl ≫ r = 0 := by
    ext z
    change r.hom z.1 = 0
    exact z.2
  have h3 : incl ≫ p = 𝟙 Z := by
    ext z
    have hz : r.hom z.1 = 0 := z.2
    change z.1 - s.hom (r.hom z.1) = z.1
    rw [hz, map_zero, sub_zero]
  have h4 : r ≫ s + p ≫ incl = 𝟙 M := by
    ext y
    change s.hom (r.hom y) + (y - s.hom (r.hom y)) = y
    abel
  let iso : M ≅ N ⊞ Z :=
    { hom := biprod.lift r p
      inv := biprod.desc s incl
      hom_inv_id := by rw [biprod.lift_desc, h4]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hsr, h1, h2, h3] }
  rcases hM.2 N Z iso with h | h
  · exact absurd h hN
  · have hp : p = 0 := h.eq_of_tgt p 0
    refine ⟨{ hom := r, inv := s, hom_inv_id := ?_, inv_hom_id := hsr }⟩
    rw [← h4, hp]
    simp

lemma U_not_zero (hL : 1 ≤ L) : ¬ IsZero (U K i L) := by
  intro h
  apply g_ne_zero (K := K) (i := i) hL
  have := congrArg (fun f => f (g K i L)) (h.eq_of_src (𝟙 _) 0)
  simpa using this

lemma decomp (M : ModuleCat.{u} (Ac K)) (hM : Indecomposable M) :
    ∃ k L, 1 ≤ L ∧ L ≤ c k ∧ Nonempty (M ≅ U K k L) := by
  have hne : ∃ y : M, y ≠ 0 := by
    by_contra h
    push Not at h
    exact hM.1 (@ModuleCat.isZero_of_subsingleton _ _ M ⟨fun a b => by rw [h a, h b]⟩)
  obtain ⟨T, hT, ⟨y, hy⟩, hkill⟩ := exists_top M hne
  obtain ⟨k, hk⟩ := exists_vertex M T y hy
  have hx : (e k : Ac K) • ((e k : Ac K) • y) = (e k : Ac K) • y := by rw [smul_smul, e_idem]
  have hLc : T + 1 ≤ c k := by
    by_contra hc
    push Not at hc
    apply hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show c k ≤ T by omega)
    rw [smul_smul, hd, add_comm, pow_add, mul_assoc, apow_c, mul_zero, zero_smul]
  obtain ⟨s, r, hsr⟩ := retraction M k T hT _ hx hk hkill
  exact ⟨k, T + 1, by omega, hLc, split_iso (U_not_zero (by omega)) s r hsr hM⟩

lemma U_indec (hL : 1 ≤ L) (h3 : L ≤ 3) : Indecomposable (U K i L) := by
  refine ⟨U_not_zero hL, fun Y Z φ => ?_⟩
  let E : U K i L ⟶ U K i L := φ.hom ≫ biprod.fst ≫ biprod.inl ≫ φ.inv
  obtain ⟨κ, hκ⟩ := endo_scalar E h3
  have hEE : E ≫ E = E := by simp [E]
  have hκκ : κ * κ = κ := by
    have h' := congrArg (fun f => f (g K i L)) hEE
    simp only [ConcreteCategory.comp_apply, hκ, smul_smul, ← map_mul] at h'
    by_contra hne
    apply g_ne_zero (K := K) (i := i) hL
    have h'' : algebraMap K (Ac K) (κ * κ - κ) • g K i L = 0 := by
      rw [map_sub, sub_smul, h', sub_self]
    have hne' : κ * κ - κ ≠ 0 := sub_ne_zero.mpr hne
    calc g K i L = algebraMap K (Ac K) (κ * κ - κ)⁻¹ •
          algebraMap K (Ac K) (κ * κ - κ) • g K i L := by
            rw [smul_smul, ← map_mul, inv_mul_cancel₀ hne', map_one, one_smul]
      _ = 0 := by rw [h'', smul_zero]
  have hκ01 : κ = 0 ∨ κ = 1 := by
    have : κ * (κ - 1) = 0 := by linear_combination hκκ
    rcases mul_eq_zero.mp this with h | h
    · left; exact h
    · right; linear_combination h
  rcases hκ01 with h0 | h0
  · left
    have hE : E = 0 := by
      ext v
      rw [hκ, h0, map_zero, zero_smul]
      simp
    rw [IsZero.iff_id_eq_zero]
    calc 𝟙 Y = biprod.inl ≫ φ.inv ≫ E ≫ φ.hom ≫ biprod.fst := by simp [E]
      _ = 0 := by rw [hE]; simp
  · right
    have hE : E = 𝟙 _ := by
      ext v
      rw [hκ, h0, map_one, one_smul]
      simp
    rw [IsZero.iff_id_eq_zero]
    have hfi : (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) = 𝟙 (Y ⊞ Z) := by
      calc (biprod.fst ≫ biprod.inl : Y ⊞ Z ⟶ Y ⊞ Z) = φ.inv ≫ E ≫ φ.hom := by simp [E]
        _ = 𝟙 _ := by rw [hE]; simp
    calc 𝟙 Z = biprod.inr ≫ (biprod.fst ≫ biprod.inl) ≫ biprod.snd := by rw [hfi]; simp
      _ = 0 := by simp

lemma U_finite (i : Fin 4) (L : ℕ) :
    Module.Finite K ((ModuleCat.restrictScalars (algebraMap K (Ac K))).obj (U K i L)) := by
  let f : Ac K →ₗ[K] (ModuleCat.restrictScalars (algebraMap K (Ac K))).obj (U K i L) :=
    { toFun := fun r => r • g K i L
      map_add' := fun r s => add_smul r s _
      map_smul' := fun κ r => by
        change (κ • r) • g K i L = algebraMap K (Ac K) κ • (r • g K i L)
        rw [Algebra.smul_def, mul_smul] }
  refine Module.Finite.of_surjective f (fun y => ?_)
  obtain ⟨r, hr⟩ := U_gen (K := K) (i := i) (L := L) y
  exact ⟨r, hr.symm⟩

lemma ext_iso_left {M N X : ModuleCat.{u} (Ac K)} (iso : M ≅ N) (n : ℕ)
    (h : Subsingleton (Abelian.Ext N X n)) : Subsingleton (Abelian.Ext M X n) := by
  refine ⟨fun x y => ?_⟩
  have hx : x = (Abelian.Ext.mk₀ iso.hom).comp ((Abelian.Ext.mk₀ iso.inv).comp x (zero_add n))
      (zero_add n) := by
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  have hy : y = (Abelian.Ext.mk₀ iso.hom).comp ((Abelian.Ext.mk₀ iso.inv).comp y (zero_add n))
      (zero_add n) := by
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, iso.hom_inv_id, Abelian.Ext.mk₀_id_comp]
  calc x = _ := hx
    _ = _ := by rw [Subsingleton.elim ((Abelian.Ext.mk₀ iso.inv).comp x (zero_add n))
                  ((Abelian.Ext.mk₀ iso.inv).comp y (zero_add n))]
    _ = y := hy.symm

lemma hyp_holds (M : ModuleCat.{u} (Ac K)) (hM : OMA.S_mo_335609.FiniteIndecomposable K M) :
    (∀ f : M ⟶ M, ∃ κ : K, ∀ v : M, f v = (algebraMap K (Ac K) κ) • v) ∧
      ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext M M n) := by
  obtain ⟨k, L, h1, h2, ⟨iso⟩⟩ := decomp M hM.2
  have h3 : L ≤ 3 := le_trans h2 (c_le k)
  refine ⟨fun f => ?_, fun n hn => ?_⟩
  · obtain ⟨κ, hκ⟩ := endo_scalar (iso.inv ≫ f ≫ iso.hom) h3
    refine ⟨κ, fun v => ?_⟩
    have hv : f v = iso.inv ((iso.inv ≫ f ≫ iso.hom) (iso.hom v)) := by
      simp
    rw [hv, hκ, map_smul]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ext_iso_left iso (m + 1) (ext_all k L h1 h2 M ?_ m)
    intro j hj x
    have := hj (iso.hom x)
    have hx : x = iso.inv (iso.hom x) := by simp
    rw [hx, ← map_smul, this, map_zero]

lemma lift_ne_zero {X : ModuleCat.{u} (Ac K)} (x : X) (h1 : (e i : Ac K) • x = x)
    (h2 : ((a : Ac K) ^ L) • x = 0) (hx : x ≠ 0) : lift K i L X x h1 h2 ≠ 0 := by
  intro h
  apply hx
  rw [← lift_g X x h1 h2, h]
  simp

lemma lift_ok (i j : Fin 4) (s L : ℕ) (hij : i = j + (s : Fin 4)) :
    (e i : Ac K) • (((a : Ac K) ^ s) • g K j L) = ((a : Ac K) ^ s) • g K j L := by
  rw [smul_smul, hij, ← apow_e, mul_smul, e_g]

lemma kill3 (j : Fin 4) (L : ℕ) (s t : ℕ) (h : 3 ≤ s + t) :
    ((a : Ac K) ^ s) • (((a : Ac K) ^ t) • g K j L) = 0 := by
  rw [smul_smul, ← pow_add, apow_ge _ h, zero_smul]

lemma hom_top_zero (i : Fin 4) (L : ℕ) (hL : 1 < L) (h3 : L ≤ 3) (hc : 1 < c i)
    (φ : U K i 1 ⟶ U K i L) : φ = 0 := by
  have hx : (e i : Ac K) • φ (g K i 1) = φ (g K i 1) := by rw [← map_smul, e_g]
  have ha : (a : Ac K) • φ (g K i 1) = 0 := by
    rw [← map_smul, ← pow_one (a : Ac K), aL_g, map_zero]
  obtain ⟨κ, hκ⟩ := eq_scalar _ hx h3
  apply hom_ext'
  by_cases h0 : κ = 0
  · rw [hκ, h0, map_zero, zero_smul]; simp
  · exfalso
    rw [hκ, comm_alg] at ha
    apply apow_g_ne_zero (K := K) (i := i) (L := L) 1 hL hc
    calc ((a : Ac K) ^ 1) • g K i L = algebraMap K (Ac K) κ⁻¹ •
          algebraMap K (Ac K) κ • ((a : Ac K) • g K i L) := by
            rw [smul_smul, ← map_mul, inv_mul_cancel₀ h0, map_one, one_smul, pow_one]
      _ = 0 := by rw [ha, smul_zero]

lemma not_iso_of {X Y : ModuleCat.{u} (Ac K)} (f : X ⟶ Y) (hX : ¬ IsZero X)
    (h : ∀ f' : Y ⟶ X, f' = 0) : ¬ IsIso f := by
  intro hf
  apply hX
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id f, h (inv f), Limits.comp_zero]

lemma cycle : OMA.S_mo_335609.HasIndecomposableCycle K (Ac K) := by
  refine ⟨4, by norm_num, ![U K 1 3, U K 1 1, U K 3 3, U K 3 1, U K 1 3], ?_, ⟨Iso.refl _⟩, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨U_finite 1 3, U_indec (by norm_num) (by norm_num)⟩
    · exact ⟨U_finite 1 1, U_indec (by norm_num) (by norm_num)⟩
    · exact ⟨U_finite 3 3, U_indec (by norm_num) (by norm_num)⟩
    · exact ⟨U_finite 3 1, U_indec (by norm_num) (by norm_num)⟩
    · exact ⟨U_finite 1 3, U_indec (by norm_num) (by norm_num)⟩
  · intro i
    fin_cases i
    · refine ⟨lift K 1 3 (U K 1 1) (g K 1 1) e_g (by rw [a_cube, zero_smul]), ?_, ?_⟩
      · exact lift_ne_zero _ _ _ (g_ne_zero (by norm_num))
      · exact not_iso_of _ (U_not_zero (by norm_num)) (fun f' => hom_top_zero 1 3 (by norm_num)
          (by norm_num) (by decide) f')
    · refine ⟨lift K 1 1 (U K 3 3) (((a : Ac K) ^ 2) • g K 3 3) (lift_ok 1 3 2 3 (by decide))
        (kill3 3 3 1 2 (by norm_num)), ?_, ?_⟩
      · exact lift_ne_zero _ _ _ (apow_g_ne_zero 2 (by norm_num) (by decide))
      · exact not_iso_of _ (U_not_zero (by norm_num)) (fun f' => hom_zero_of 3 3 (U K 1 1)
          (e_smul_U 3 (by norm_num) (by decide)) f')
    · refine ⟨lift K 3 3 (U K 3 1) (g K 3 1) e_g (by rw [a_cube, zero_smul]), ?_, ?_⟩
      · exact lift_ne_zero _ _ _ (g_ne_zero (by norm_num))
      · exact not_iso_of _ (U_not_zero (by norm_num)) (fun f' => hom_top_zero 3 3 (by norm_num)
          (by norm_num) (by decide) f')
    · refine ⟨lift K 3 1 (U K 1 3) (((a : Ac K) ^ 2) • g K 1 3) (lift_ok 3 1 2 3 (by decide))
        (kill3 1 3 1 2 (by norm_num)), ?_, ?_⟩
      · exact lift_ne_zero _ _ _ (apow_g_ne_zero 2 (by norm_num) (by decide))
      · exact not_iso_of _ (U_not_zero (by norm_num)) (fun f' => hom_zero_of 1 3 (U K 3 1)
          (e_smul_U 1 (by norm_num) (by decide)) f')

end OMA.Aux335609

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335609.main) := by
  intro H
  exact H (ULift ℚ) (OMA.Aux335609.Ac (ULift ℚ)) OMA.Aux335609.hyp_holds OMA.Aux335609.cycle
