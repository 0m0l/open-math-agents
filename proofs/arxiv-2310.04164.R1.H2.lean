import OMAReductions.R_arxiv_2310_04164_R1
import Mathlib

-- A prime p dividing f(u) and f(v) divides f(u) - f(v), a product of linear forms a u + b v + c;
-- so p divides one form. Its degree is at most n plus the form degrees, below deg p, so the form
-- is zero, the product vanishes and f(u) = f(v).

namespace OMA.P_A2310R1H2

open Polynomial

theorem h2 : OMA.R_arxiv_2310_04164_R1.H2 := by
  intro F _ f hs
  obtain ⟨forms, hforms⟩ := hs
  refine ⟨f.leadingCoeff.natDegree +
      (forms.map (fun a : Polynomial F × Polynomial F × Polynomial F =>
        a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree)).sum, Nat.le_add_right _ _, ?_⟩
  intro n u v p hu hv hp hdeg hpu hpv
  have hdiff : p ∣ f.eval u - f.eval v := dvd_sub hpu hpv
  rw [hforms u v] at hdiff
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp).mp hdiff
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  have hBa : a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree ≤
      (forms.map (fun a : Polynomial F × Polynomial F × Polynomial F =>
        a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  by_cases hz : a.1 * u + a.2.1 * v + a.2.2 = 0
  · have h0 : (forms.map (fun a ↦ a.1 * u + a.2.1 * v + a.2.2)).prod = 0 :=
      List.prod_eq_zero (hz ▸ hq)
    rw [← hforms u v] at h0
    exact sub_eq_zero.mp h0
  · exfalso
    have h1 := Polynomial.natDegree_le_of_dvd hpq hz
    have h2 : (a.1 * u + a.2.1 * v + a.2.2).natDegree ≤
        max (max (a.1.natDegree + u.natDegree) (a.2.1.natDegree + v.natDegree)) a.2.2.natDegree :=
      (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
        (max_le_max (natDegree_mul_le) (natDegree_mul_le))) le_rfl)
    have h3 : max (max (a.1.natDegree + u.natDegree) (a.2.1.natDegree + v.natDegree))
        a.2.2.natDegree ≤ n + (a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree) := by
      refine max_le (max_le ?_ ?_) ?_ <;> omega
    omega

end OMA.P_A2310R1H2

theorem OMA.solution : OMA.R_arxiv_2310_04164_R1.H2 := OMA.P_A2310R1H2.h2
