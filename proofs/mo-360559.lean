import OMAStatements.S_mo_360559
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.SpecificGroups.Cyclic

open OMA.S_mo_360559

namespace OMA.P_mo_360559

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def u : F5ˣ := Units.mk0 2 (by decide)

noncomputable def v : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

lemma u_generates (a : F5ˣ) : a ∈ Subgroup.zpowers u := by
  have cases : ∀ c : F5, c ≠ 0 →
      c = ((u ^ 0 : F5ˣ) : F5) ∨ c = ((u ^ 1 : F5ˣ) : F5) ∨
      c = ((u ^ 2 : F5ˣ) : F5) ∨ c = ((u ^ 3 : F5ˣ) : F5) := by
    decide +kernel
  rcases cases a a.ne_zero with h | h | h | h
  · rw [Units.ext h]
    exact Subgroup.npow_mem_zpowers u 0
  · rw [Units.ext h]
    exact Subgroup.npow_mem_zpowers u 1
  · rw [Units.ext h]
    exact Subgroup.npow_mem_zpowers u 2
  · rw [Units.ext h]
    exact Subgroup.npow_mem_zpowers u 3

lemma v_sq_ne_one : v ^ 2 ≠ 1 := by
  intro h
  have e := congrArg (fun z : ℂˣ => (z : ℂ)) h
  have hn : (-1 : ℂ) = 1 := by simpa [v, Complex.I_sq] using e
  have hr := congrArg Complex.re hn
  norm_num at hr

lemma orders : orderOf v ∣ orderOf u := by
  have hu : orderOf u = 4 := by
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide +kernel) (by decide +kernel)
  rw [hu, orderOf_dvd_iff_pow_eq_one]
  apply Units.ext
  simp [v, Complex.I_pow_four]

noncomputable def lam : F5ˣ →* ℂˣ := monoidHomOfForallMemZpowers u_generates orders

lemma lam_u : lam u = v := monoidHomOfForallMemZpowers_apply_gen u_generates orders

def entry (g : SL2F5) : F5 := (g : Matrix (Fin 2) (Fin 2) F5) 1 0

noncomputable def value (c : F5) : ℂ :=
  if h : c = 0 then 0 else (lam (Units.mk0 c h)⁻¹ : ℂ)

lemma value_mul (t : F5ˣ) (c : F5) :
    value ((t : F5) * c) = (lam t⁻¹ : ℂ) * value c := by
  by_cases h : c = 0
  · simp [h, value]
  · have htc : (t : F5) * c ≠ 0 := mul_ne_zero t.ne_zero h
    have e : Units.mk0 ((t : F5) * c) htc = t * Units.mk0 c h := Units.ext rfl
    simp only [value, dif_neg htc, dif_neg h, e, mul_inv_rev, map_mul, Units.val_mul]
    exact mul_comm _ _

lemma entry_left (g : SL2F5) (t : F5ˣ) (x : F5) :
    entry (borelElem t x * g) = ((t⁻¹ : F5ˣ) : F5) * entry g := by
  change (!![(t : F5), x; 0, ((t⁻¹ : F5ˣ) : F5)] *
    (g : Matrix (Fin 2) (Fin 2) F5)) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  change 0 * (g : Matrix (Fin 2) (Fin 2) F5) 0 0 +
    ((t⁻¹ : F5ˣ) : F5) * entry g = _
  rw [zero_mul, zero_add]

lemma entry_unip (g : SL2F5) (x : F5) : entry (g * unipElem x) = entry g := by
  change ((g : Matrix (Fin 2) (Fin 2) F5) * !![1, x; 0, 1]) 1 0 = _
  simp [Matrix.mul_apply, Fin.sum_univ_two, entry]

lemma entry_torus (g : SL2F5) (t : F5ˣ) :
    entry (g * torusElem t) = (t : F5) * entry g := by
  change ((g : Matrix (Fin 2) (Fin 2) F5) *
    !![(t : F5), 0; 0, ((t⁻¹ : F5ˣ) : F5)]) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  change entry g * (t : F5) + (g : Matrix (Fin 2) (Fin 2) F5) 1 1 * 0 = _
  rw [mul_zero, add_zero, mul_comm]

def w : SL2F5 := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

end OMA.P_mo_360559

open OMA.P_mo_360559

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360559.main) := by
  intro preserve
  have eq := preserve lam (lam.comp invMonoidHom) (value ∘ entry)
    ⟨by
      intro t x g
      simp only [Function.comp_apply, entry_left, value_mul, inv_inv], by
      intro x g
      simp only [Function.comp_apply, entry_unip]⟩
    ⟨w, by
      change value 1 ≠ 0
      simp [value]⟩
    (by
      intro t g
      change value (entry (g * torusElem t)) = (lam t⁻¹ : ℂ) * value (entry g)
      rw [entry_torus, value_mul])
  have he := DFunLike.congr_fun eq u
  change lam u⁻¹ = lam u at he
  rw [map_inv, lam_u] at he
  apply v_sq_ne_one
  calc
    v ^ 2 = v * v := pow_two _
    _ = v⁻¹ * v := congrArg (· * v) he.symm
    _ = 1 := inv_mul_cancel v
