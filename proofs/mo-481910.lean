import OMAStatements.S_mo_481910
import Mathlib

/- A matrix proof for the accepted SL(n) formulation. Work in the full matrix
space and maximize the sum with a conjugated diagonal. Two elementary shears
suffice to deal with diagonal entries that happen to coincide. -/
namespace OMA.CartanShear
open Matrix Module OMA.S_mo_481910
open Matrix.SpecialLinearGroup (transvection_coe transvection_inv)
noncomputable section
variable {n : ℕ}

def act (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) : (Matrix (Fin n) (Fin n) ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ) where
  toFun A := g.1 * A * (g⁻¹).1
  map_add' _ _ := by simp [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma act_mul (g h : (Matrix.SpecialLinearGroup (Fin n) ℂ)) (A : (Matrix (Fin n) (Fin n) ℂ)) : act (g * h) A = act g (act h A) := by
  simp [act, mul_assoc]

def tor (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) : ((Fin n) → ℂ) →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ) :=
  (act g).comp (diagonalLinearMap (Fin n) ℂ ℂ)

def unitAt (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) (i j : (Fin n)) := act g (Matrix.single i j 1)

def space (U : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) := U ⊔ LinearMap.range (tor g)

def shear {i j : (Fin n)} (h : i ≠ j) (t : ℂ) : (Matrix.SpecialLinearGroup (Fin n) ℂ) :=
  Matrix.SpecialLinearGroup.transvection h t

lemma tilt (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) {i j : (Fin n)} (h : i ≠ j) (t : ℂ) (d : (Fin n) → ℂ) :
    tor (g * shear h t) d = tor g d + (t * (d j - d i)) • unitAt g i j := by
  change act (g * shear h t) (diagonal d) =
    act g (diagonal d) + (t * (d j - d i)) • act g (Matrix.single i j 1)
  rw [act_mul, ← map_smul, ← map_add]
  apply congrArg (act g)
  have l : Matrix.single i j t * diagonal d = Matrix.single i j (t * d j) := by
    ext a b
    by_cases ha : i = a <;> by_cases hb : j = b <;>
      simp [Matrix.mul_diagonal, ha, hb]
  have r : diagonal d * Matrix.single i j (-t) = Matrix.single i j (d i * -t) := by
    ext a b
    by_cases ha : i = a <;> by_cases hb : j = b <;>
      simp [ha, hb, eq_comm]
  change (shear h t).1 * diagonal d * ((shear h t)⁻¹).1 = _
  rw [shear, transvection_inv, transvection_coe, transvection_coe, add_mul, one_mul, l,
    mul_add, mul_one, add_mul, r, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
    add_zero, add_assoc, Matrix.smul_single]
  simp only [← Matrix.single_add, smul_eq_mul]
  congr 2
  ring

lemma slide (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) {i k j : (Fin n)} (h : i ≠ k) (hij : i ≠ j) (t : ℂ) :
    unitAt (g * shear h t) k j = unitAt g k j + t • unitAt g i j := by
  unfold unitAt
  rw [act_mul, ← map_smul, ← map_add]
  apply congrArg (act g)
  change (shear h t).1 * Matrix.single k j 1 * ((shear h t)⁻¹).1 = _
  rw [shear, transvection_inv, transvection_coe, transvection_coe, add_mul, one_mul,
    Matrix.single_mul_single_same, mul_add, mul_one, add_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.smul_single]
  simp

variable {U : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)} {g : (Matrix.SpecialLinearGroup (Fin n) ℂ)}

lemma left (U : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) : U ≤ space U g := le_sup_left

lemma right (U : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) (d : (Fin n) → ℂ) : tor g d ∈ space U g :=
  (show LinearMap.range (tor g) ≤ space U g from le_sup_right) ⟨d, rfl⟩

def best (U : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (g : (Matrix.SpecialLinearGroup (Fin n) ℂ)) :=
  ∀ b : (Matrix.SpecialLinearGroup (Fin n) ℂ), finrank ℂ (space U b) ≤ finrank ℂ (space U g)

/-- A diagonal that separates i and j lets us recover the missing direction
from the sheared space. Maximality then makes the two spaces equal. -/
lemma cross (hg : best U g) {d : (Fin n) → ℂ} (hd : tor g d ∈ U)
    {i j : (Fin n)} (hne : d i ≠ d j) {t : ℂ} (ht : t ≠ 0) :
    let b : Matrix.SpecialLinearGroup (Fin n) ℂ := g * shear (show i ≠ j from fun h => hne (congrArg d h)) t
    space U g = space U b ∧ unitAt g i j ∈ space U g := by
  let b : Matrix.SpecialLinearGroup (Fin n) ℂ := g * shear (show i ≠ j from fun h => hne (congrArg d h)) t
  have he : unitAt g i j ∈ space U b := by
    apply ((space U b).smul_mem_iff (mul_ne_zero ht (sub_ne_zero.mpr hne.symm))).mp
    have h := (space U b).sub_mem (right U b d) (left U b hd)
    rwa [show tor b d = _ from tilt g (show i ≠ j from fun e => hne (congrArg d e)) t d, add_sub_cancel_left] at h
  have eq : space U g = space U b := by
    refine Submodule.eq_of_le_of_finrank_le (sup_le (left U b) ?_) (hg b)
    rintro _ ⟨w, rfl⟩
    have h := (space U b).sub_mem (right U b w) ((space U b).smul_mem (t * (w j - w i)) he)
    rwa [show tor b w = _ from tilt g (show i ≠ j from fun e => hne (congrArg d e)) t w, add_sub_cancel_right] at h
  exact ⟨eq, eq.symm ▸ he⟩

lemma includes (hg : best U g) {d : (Fin n) → ℂ} (hd : tor g d ∈ U)
    {i j : (Fin n)} (hne : d i ≠ d j) : unitAt g i j ∈ space U g :=
  (cross hg hd hne one_ne_zero).2

/-- For coincident entries use an intermediate k. Varying the shear by ±1
ensures that at least one transformed witness still separates k from j. -/
lemma bridge (hg : best U g) {d : (Fin n) → ℂ} (hd : tor g d ∈ U)
    {i j k : (Fin n)} (hij : i ≠ j) (hik : d i ≠ d k) (hkj : d k ≠ d j) :
    unitAt g i j ∈ space U g := by
  have he := includes hg hd hik
  have he' := includes hg hd hkj
  obtain ⟨A, ha, _, ⟨w, rfl⟩, hw⟩ := Submodule.mem_sup.mp he
  have h : i ≠ k := fun e => hik (congrArg d e)
  by_contra bad
  have vanish (t : ℂ) (ht : t ≠ 0) :
      (1 + t * (w k - w i)) * (d k - d j) - t * (d k - d i) * (w k - w j) = 0 := by
    let b : Matrix.SpecialLinearGroup (Fin n) ℂ := g * shear h t
    have eq : space U g = space U b := (cross hg hd hik ht).1
    have hb : best U b := by intro c; rw [← eq]; exact hg c
    let a := 1 + t * (w k - w i)
    let c := t * (d k - d i)
    let v := a • d - c • w
    have hv : tor b v ∈ U := by
      have e : t * (v k - v i) = c := by
        simp only [v, a, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [show tor b v = _ from tilt g h t v, e, ← hw]
      unfold v
      rw [map_sub, map_smul, map_smul, smul_add, add_comm (c • A), ← add_assoc,
        sub_add_cancel]
      exact U.add_mem (U.smul_mem _ hd) (U.smul_mem _ ha)
    have ev : v k = v j := by
      by_contra sep
      have hx := includes hb hv sep
      rw [← eq, show unitAt b k j = _ from slide g h hij t] at hx
      apply bad
      apply ((space U g).smul_mem_iff ht).mp
      simpa using (space U g).sub_mem hx he'
    change a * (d k - d j) - c * (w k - w j) = 0
    simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ev
    linear_combination ev
  apply sub_ne_zero.mpr hkj
  linear_combination (vanish 1 one_ne_zero + vanish (-1) (by norm_num)) / 2

lemma optimal (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) : ∃ b, best W b := by
  let r := fun b => finrank ℂ (space W b)
  have fin : (Set.range r).Finite :=
    (Set.finite_Iic (finrank ℂ (Matrix (Fin n) (Fin n) ℂ))).subset
      (by rintro _ ⟨b, rfl⟩; exact Submodule.finrank_le _)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Set.exists_max_image (Set.range r) id fin (Set.range_nonempty _)
  exact ⟨b, fun c => hb _ ⟨c, rfl⟩⟩

lemma full (hg : best U g) {d : Fin n → ℂ} (hd : tor g d ∈ U)
    (distinct : ∃ i j, d i ≠ d j) : space U g = ⊤ := by
  have units (i j : Fin n) : unitAt g i j ∈ space U g := by
    by_cases eq : i = j
    · subst j
      have e : Matrix.single i i (1 : ℂ) = diagonal (Pi.single i 1) := by
        ext x y
        simp only [Matrix.single_apply, diagonal_apply, Pi.single_apply]
        split_ifs <;> grind
      rw [unitAt, e]
      exact right _ _ _
    by_cases sep : d i ≠ d j
    · exact includes hg hd sep
    push Not at sep
    obtain ⟨x, y, hxy⟩ := distinct
    obtain ⟨k, hk⟩ : ∃ k, d i ≠ d k := by
      by_cases hx : d i = d x
      · exact ⟨y, hx ▸ hxy⟩
      · exact ⟨x, hx⟩
    exact bridge hg hd eq hk (by rw [← sep]; exact hk.symm)
  have allA (A : Matrix (Fin n) (Fin n) ℂ) : act g A ∈ space U g := by
    induction A using Matrix.induction_on' with
    | h_zero => rw [map_zero]; exact Submodule.zero_mem _
    | h_add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | h_std_basis i j x =>
      have he := (space U g).smul_mem x (units i j)
      simpa only [unitAt, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one] using he
  refine top_unique fun A _ => ?_
  have h := allA (act g⁻¹ A)
  rw [← act_mul, mul_inv_cancel] at h
  simpa [act] using h

lemma dim (n : ℕ) : finrank ℂ (Matrix (Fin n) (Fin n) ℂ) = n^2 := by
  simp [Module.finrank_matrix, sq]

lemma avoid (hn : 2 ≤ n) (hg : best U g) (hU : finrank ℂ U ≤ n^2 - n)
    {d : Fin n → ℂ} (hd : tor g d ∈ U) (hnz : tor g d ≠ 0) (hne : ∃ i j, d i ≠ d j) :
    False := by
  have hpos : 0 < finrank ℂ (U ⊓ LinearMap.range (tor g) : Submodule ℂ _) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨tor g d, hd, ⟨d, rfl⟩⟩, fun h => hnz (congrArg Subtype.val h)⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.range (tor g))
  have ht := full hg hd hne
  unfold space at ht
  rw [ht, finrank_top, dim] at hsum
  have hr := LinearMap.finrank_range_le (tor g)
  rw [finrank_pi, Fintype.card_fin] at hr
  have : n ≤ n^2 := by nlinarith
  omega

lemma traceDim (hn : 2 ≤ n) : finrank ℂ (sl n) + 1 = n^2 := by
  have nz : Matrix.traceLinearMap (Fin n) ℂ ℂ ≠ 0 := by
    intro h
    have z := LinearMap.congr_fun h (1 : Matrix (Fin n) (Fin n) ℂ)
    have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact this (by simpa using z)
  rw [sl, Module.Dual.finrank_ker_add_one_of_ne_zero nz, dim]

end
end OMA.CartanShear

open Matrix Module OMA.S_mo_481910 OMA.CartanShear

theorem OMA.solution : type_of% @OMA.S_mo_481910.main := by
  intro n hn
  constructor
  · intro U hU
    let W := U.map (sl n).subtype
    obtain ⟨g, hg⟩ := optimal W
    refine ⟨g, eq_bot_iff.mpr ?_⟩
    intro A h
    change A = 0
    obtain ⟨hu, D, hoff, he⟩ := h
    let d : Fin n → ℂ := fun i => D.1 i i
    have e : D.1 = diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j; simp [d]
      · rw [hoff i j hij, diagonal_apply_ne _ hij]
    have ha : A.1 = tor g d := by rw [he, e]; rfl
    by_contra hne
    have hm : tor g d ∈ W := ⟨A, hu, ha⟩
    have hz : tor g d ≠ 0 := fun h => hne (Subtype.ext (ha.trans h))
    have hw : finrank ℂ W ≤ n^2 - n := by
      unfold W
      rw [Submodule.finrank_map_subtype_eq]
      exact hU
    apply avoid hn hg hw hm hz
    by_contra! hc
    let i : Fin n := ⟨0, by omega⟩
    have ct : d = fun _ => d i := funext fun j => hc j i
    have tr : Matrix.trace D.1 = 0 := D.2
    rw [e, Matrix.trace_diagonal, ct, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at tr
    have hi := (mul_eq_zero.mp tr).resolve_left (Nat.cast_ne_zero.mpr (by omega))
    exact hz (by rw [ct, hi]; exact map_zero (tor g))
  · intro U hU t ht h
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq U t
    rw [h, finrank_bot, add_zero, ht] at hsum
    have hle := Submodule.finrank_le (U ⊔ t)
    have hdim := traceDim hn
    have : n ≤ n^2 := by nlinarith
    omega
