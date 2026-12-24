import OMAStatements.S_mo_488582
import Mathlib
open scoped BigOperators
private lemma fiber (p n : ℕ) [Fact p.Prime] (b : OMA.S_mo_488582.Gn p n) : (Finset.univ.filter (fun x => OMA.S_mo_488582.redG p n x = b)).card = p := by
  classical
  let f := (OMA.S_mo_488582.redG p n).toAddMonoidHom
  have h (y : OMA.S_mo_488582.Gn p n) : Fintype.card {x // f x = y} = Fintype.card f.ker := by
    obtain ⟨a, rfl⟩ := ZMod.castHom_surjective (pow_dvd_pow p (Nat.le_succ n)) y
    exact Fintype.card_congr (f.fiberEquivKer a)
  have e := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at e
  simp only [h, Finset.sum_const, Finset.card_univ, OMA.S_mo_488582.Gn, ZMod.card, smul_eq_mul, pow_succ] at e
  rw [← Fintype.card_subtype]
  exact (h b).trans (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos n) e)

theorem OMA.solution : type_of% @OMA.S_mo_488582.main := by
  classical
  intro p hp n x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | single a r =>
      rcases a with ⟨a,b⟩
      simp [OMA.S_mo_488582.proj, OMA.S_mo_488582.cor, OMA.S_mo_488582.redA, OMA.S_mo_488582.res]
      have hs : (Finset.univ.filter (fun x : OMA.S_mo_488582.An p (n+1) =>
          OMA.S_mo_488582.redA p n x = (a,b))) =
          (Finset.univ.filter (fun x => OMA.S_mo_488582.redG p n x = a)) ×ˢ
          (Finset.univ.filter (fun x => OMA.S_mo_488582.redG p n x = b)) := by
        ext z
        rcases z with ⟨u,v⟩
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Prod.mk.injEq .. |>.to_iff
      erw [hs, Finset.sum_product]
      simp only [Finset.sum_const, fiber, ← Finset.smul_sum, Nat.cast_smul_eq_nsmul]
      exact smul_comm _ _ _
