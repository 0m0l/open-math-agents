import OMAReductions.R_PartitionParity_ono_polynomial_R1
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring

-- Reduction PartitionParity.ono.polynomial.R1.H1.R1 of step PartitionParity.ono.polynomial.R1.H1
-- Credit: @samuelmichelich

namespace OMA.R_PartitionParity_ono_polynomial_R1_H1_R1

open Polynomial Filter Nat
open scoped Topology

/-- Eventual positivity on the natural arguments forces a positive leading coefficient. -/
private theorem leading_positive (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hpos : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) : 0 < g.leadingCoeff := by
  by_contra! h
  have hb := (tendsto_atBot_iff_leadingCoeff_nonpos g).2 ⟨natDegree_pos_iff_degree_pos.mp hg, h⟩
  have hb' := (hb.comp (tendsto_natCast_atTop_atTop (R := ℚ))).eventually_lt_atBot 0
  obtain ⟨n, hn, hn'⟩ := (hpos.and hb').exists
  exact (not_lt_of_ge hn.le) hn'

/-- After a sufficiently large natural translation, each Taylor coefficient is nonnegative. -/
private theorem positive_taylor (g : ℚ[X]) (hl : 0 < g.leadingCoeff) :
    ∃ m : ℕ, ∀ i, 0 ≤ (taylor (m : ℚ) g).coeff i := by
  have h_i (i : ℕ) (hi : i ≤ g.natDegree) :
      ∀ᶠ n : ℕ in atTop, 0 < (hasseDeriv i g).eval (n : ℚ) := by
    by_cases hEq : i = g.natDegree
    · subst i
      exact Eventually.of_forall (by simp [hasseDeriv_natDegree_eq_C, hl])
    · have hdeg : 0 < (hasseDeriv i g).natDegree := by rw [natDegree_hasseDeriv]; omega
      have hlead : 0 < (hasseDeriv i g).leadingCoeff := by
        rw [leadingCoeff, natDegree_hasseDeriv, hasseDeriv_coeff, Nat.sub_add_cancel hi]
        exact mul_pos (by exact_mod_cast Nat.choose_pos hi) hl
      exact (((hasseDeriv i g).tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp hdeg) hlead.le).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))).eventually_gt_atTop 0
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (g.natDegree+1),
      0 < (hasseDeriv i g).eval (n : ℚ) := by
    rw [eventually_all_finset]
    exact fun i hi => h_i i (by have := Finset.mem_range.mp hi; omega)
  obtain ⟨n, hn⟩ := hall.exists
  refine ⟨n, fun i => ?_⟩
  by_cases hi : i ≤ g.natDegree
  · rw [taylor_coeff]
    exact (hn i (Finset.mem_range.mpr (by omega))).le
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]

/-- Dilation by the product of the denominators makes the coefficients natural. -/
private theorem natural_dilation (f : ℚ[X]) (hf : ∀ i, 0 ≤ f.coeff i)
    (hzero : ∃ z : ℤ, f.coeff 0 = z) :
    ∃ d : ℕ, 0 < d ∧ ∃ P : ℕ[X],
      P.map (Nat.castRingHom ℚ) = f.comp (C (d : ℚ) * X) := by
  classical
  let I := Finset.range (f.natDegree+1)
  let d := ∏ i ∈ I, (f.coeff i).den
  refine ⟨d, Finset.prod_pos (fun i _ => (f.coeff i).den_pos), ?_⟩
  apply (mem_map_rangeS (Nat.castRingHom ℚ)).2
  intro i
  change ∃ x : ℕ, (x : ℚ) = (f.comp (C (d : ℚ) * X)).coeff i
  rw [comp_C_mul_X_coeff]
  by_cases hi : i ≤ f.natDegree
  · by_cases hi0 : i = 0
    · subst i
      obtain ⟨z,hz⟩ := hzero
      have hz0 : 0 ≤ z := by exact_mod_cast (hz ▸ hf 0)
      refine ⟨z.toNat, ?_⟩
      rw [pow_zero, mul_one, hz]
      exact_mod_cast Int.toNat_of_nonneg hz0
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (f.coeff j).den)
        (show i ∈ I from Finset.mem_range.mpr (by omega))
      let c := (f.coeff i).num.toNat
      have hc : (c : ℤ) = (f.coeff i).num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hf i))
      refine ⟨c*m*d^(i-1), ?_⟩
      have hn : (f.coeff i).den ≠ 0 := (f.coeff i).den_ne_zero
      have hc' : (c : ℚ) = ((f.coeff i).num : ℚ) := by exact_mod_cast hc
      have hd' : (d : ℚ) = ((f.coeff i).den : ℚ) * (m : ℚ) := by exact_mod_cast hm
      have hscaled : f.coeff i * (d : ℚ) = (c : ℚ) * (m : ℚ) := by
        calc
          _ = (↑(f.coeff i).num / ↑(f.coeff i).den) * (d : ℚ) :=
            congrArg (fun a : ℚ => a * (d : ℚ)) (Rat.num_div_den _).symm
          _ = _ := by rw [hd', hc']; field_simp
      have hpow : (d : ℚ)^i = (d : ℚ)^(i-1) * d := by
        conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ]
      calc
        _ = ((c : ℚ) * m) * (d : ℚ)^(i-1) := by push_cast; rfl
        _ = (f.coeff i * d) * (d : ℚ)^(i-1) := by rw [hscaled]
        _ = _ := by rw [hpow]; ring
  · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i)]⟩

private theorem normalize (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hi : ∀ n : ℕ, ∃ z : ℤ, g.eval (n : ℚ) = z)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) :
    ∃ m d : ℕ, 0 < d ∧ ∃ P : ℕ[X], P.natDegree = g.natDegree ∧
      ∀ n : ℕ, ((P.eval n : ℕ) : ℚ) = g.eval (↑(d*n+m) : ℚ) := by
  obtain ⟨m,hm⟩ := positive_taylor g (leading_positive g hg hp)
  obtain ⟨d,hd,P,hP⟩ := natural_dilation _ hm (by rw [taylor_coeff_zero]; exact hi m)
  have hdm : (C (d : ℚ) * X : ℚ[X]).natDegree = 1 := by
    rw [natDegree_mul (C_ne_zero.mpr (by exact_mod_cast hd.ne')) X_ne_zero,
      natDegree_C, natDegree_X, zero_add]
  refine ⟨m,d,hd,P,?_,?_⟩
  · have h := congrArg natDegree hP
    have hNat : Function.Injective (Nat.castRingHom ℚ) := Nat.cast_injective
    rw [natDegree_map_eq_of_injective hNat, natDegree_comp, hdm, natDegree_taylor, mul_one] at h
    exact h
  · intro n
    have h := congrArg (eval (n : ℚ)) hP
    simpa [eval_map_apply, eval_comp, taylor_eval, Nat.cast_mul, Nat.cast_add] using h

/-- An injective affine progression of indices preserves infinitude. -/
private theorem transfer {test : ℕ → Prop} {g : ℚ[X]} {P : ℕ[X]} {m d : ℕ} (hd : 0 < d)
    (he : ∀ n : ℕ, ((P.eval n : ℕ) : ℚ) = g.eval (↑(d*n+m) : ℚ))
    (h : Set.Infinite {n : ℕ | test (P.eval n)}) :
    Set.Infinite {n : ℕ | test ⌊g.eval (n : ℚ)⌋₊} := by
  let f (n : ℕ) := d*n+m
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel hxy)
  apply Set.Infinite.mono (s := f '' {n : ℕ | test (P.eval n)}) _ (h.image hinj.injOn)
  rintro _ ⟨n, hn, rfl⟩
  change test ⌊g.eval (↑(d*n+m) : ℚ)⌋₊
  rw [← he n, Nat.floor_natCast]
  exact hn

private theorem reduce {test : ℕ → Prop}
    (affine : ∀ a b : ℕ, 0 < a → Set.Infinite {n : ℕ | test (a*n+b)})
    (higher : ∀ P : ℕ[X], 2 ≤ P.natDegree → Set.Infinite {n : ℕ | test (P.eval n)})
    (g : ℚ[X]) (hg : 0 < g.natDegree)
    (hi : ∀ n : ℕ, ∃ z : ℤ, g.eval (n : ℚ) = z)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < g.eval (n : ℚ)) :
    Set.Infinite {n : ℕ | test ⌊g.eval (n : ℚ)⌋₊} := by
  obtain ⟨m,d,hd,P,hdeg,he⟩ := normalize g hg hi hp
  apply transfer hd he
  by_cases hP : P.natDegree = 1
  · obtain ⟨a,ha,b,rfl⟩ := natDegree_eq_one.mp hP
    simpa using affine a b (Nat.pos_of_ne_zero ha)
  · exact higher P (by omega)

/-- Ono's arithmetic-progression theorem for even partition values, expressed with an affine index. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → {n : ℕ | Even (partitionNumber (a * n + b))}.Infinite

/-- The nonlinear case with natural coefficients and direct evaluation. -/
def H2 : Prop :=
  ∀ P : ℕ[X], 2 ≤ P.natDegree → {n : ℕ | Even (partitionNumber (P.eval n))}.Infinite

theorem main : H1 → H2 → OMA.R_PartitionParity_ono_polynomial_R1.H1 := by
  intro h1 h2 g hg hint hpos
  exact reduce (test := fun n => Even (partitionNumber n)) h1 h2 g hg hint hpos

end OMA.R_PartitionParity_ono_polynomial_R1_H1_R1
