import OMAStatements.S_mo_329857
import Mathlib

/-!
At length one the only ideal is the maximal ideal at the node.
Taking the two partial derivatives at the origin kills the node relation.
A single generator would make both coordinate vectors proportional.
-/

open OMA.S_mo_329857 MvPowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_329857.main) := by
  intro h
  let n : Fin 1 → ℕ := fun _ => 1
  let cc : NodeSeries ℂ →ₐ[ℂ] ℂ :=
    { constantCoeff with commutes' := fun a => constantCoeff_C a }
  have sur : Function.Surjective cc := fun a => ⟨C a, constantCoeff_C a⟩
  have rel : nodeRelation ℂ ≤ origin ℂ := by
    rw [nodeRelation, Ideal.span_singleton_le_iff_mem]
    simp [origin, RingHom.mem_ker]
  let z : FibreFrames ℂ n := fun _ =>
    ⟨origin ℂ, rel, by simp [n], le_rfl,
      (Ideal.quotientKerAlgEquivOfSurjective sur).toLinearEquiv.trans
        (LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm⟩
  let _ : Nonempty (FibreFrames ℂ n) := ⟨z⟩
  let _ := frameTopology ℂ n
  obtain ⟨w, hw⟩ := (h ℂ 1 n (fun _ => Nat.zero_lt_one)).nonempty
  have hp := hw 0
  have eq : (w 0).ideal = origin ℂ :=
    le_antisymm (w 0).le_origin (by simpa [n] using (w 0).power_le)
  rw [eq] at hp
  let q := Ideal.Quotient.mk (nodeRelation ℂ)
  obtain ⟨⟨g, hg⟩⟩ := hp
  have mg : g ∈ (origin ℂ).map q := by
    rw [hg]
    exact Submodule.subset_span (Set.mem_singleton g)
  obtain ⟨u, hu, rfl⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp mg
  change constantCoeff u = 0 at hu
  have fac (i : Fin 2) : ∃ a : NodeSeries ℂ, ∀ j : Fin 2,
      constantCoeff (pderiv ℂ j (X i)) = constantCoeff u * constantCoeff (pderiv ℂ j a) +
        constantCoeff a * constantCoeff (pderiv ℂ j u) := by
    have mem : q (X i) ∈ (origin ℂ).map q :=
      Ideal.mem_map_of_mem q (constantCoeff_X i)
    rw [hg] at mem
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp mem
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    change q a * q u = q (X i) at hb
    rw [← map_mul] at hb
    have hd := Ideal.Quotient.eq.mp hb
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hd
    refine ⟨a, fun j => ?_⟩
    have e := congrArg (fun f : NodeSeries ℂ => constantCoeff (pderiv ℂ j f)) hc
    simp [Derivation.leibniz, smul_eq_mul] at e
    linear_combination -e
  obtain ⟨a, ha⟩ := fac 0
  obtain ⟨b, hb⟩ := fac 1
  have e := ha 0
  have f := ha 1
  have l := hb 1
  simp only [hu, zero_mul, zero_add, pderiv_X_self, map_one,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), map_zero] at e f l
  exact (mul_ne_zero (left_ne_zero_of_mul (e.symm.trans_ne one_ne_zero))
    (right_ne_zero_of_mul (l.symm.trans_ne one_ne_zero))) f.symm
