import OMAStatements.S_mo_404800
import Mathlib

namespace Mo404800
open OMA.S_mo_404800

abbrev Vx (k : ℕ) := Fin 3 × ZMod (k + 1)
def G (k : ℕ) : SimpleGraph (Vx k) := SimpleGraph.comap Prod.fst ⊤
instance (k : ℕ) : DecidableRel (G k).Adj := fun x y => inferInstanceAs (Decidable (x.1 ≠ y.1))
def tri (k : ℕ) (p : ZMod (k + 1) × ZMod (k + 1)) : Finset (Vx k) :=
  {(0, p.1), (1, p.2), (2, p.1 + p.2)}

end Mo404800

open OMA.S_mo_404800 Mo404800 in
theorem OMA.solution : type_of% @OMA.S_mo_404800.main := by
  rintro ⟨C, hC⟩
  let k := 9 * C
  have hT : IsTriangleDecomposition (G k) (Set.range (tri k)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨⟨i, j⟩, rfl⟩
      refine ⟨by simp [tri], fun x hx y hy hne => ?_⟩
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all [G]
    · rintro ⟨a, x⟩ ⟨b, y⟩ (hab : a ≠ b)
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact ⟨_, ⟨(x, y), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(x, y - x), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(y, x), rfl⟩, by simp [tri]⟩
      · exact absurd rfl hab
      · exact ⟨_, ⟨(y - x, x), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(y, x - y), rfl⟩, by simp [tri]⟩
      · exact ⟨_, ⟨(x - y, y), rfl⟩, by simp [tri]⟩
      · exact absurd rfl hab
    · rintro _ ⟨⟨i, j⟩, rfl⟩ _ ⟨⟨i', j'⟩, rfl⟩ u v hne hu1 hv1 hu2 hv2
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hu1 hv1 hu2 hv2
      rcases hu1 with rfl | rfl | rfl <;> rcases hv1 with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | simp_all [tri]
  have hb := hC (Vx k) (G k) ⟨Prod.fst, fun _ _ h => by simpa [G] using h⟩ ⟨_, hT⟩
  have hge : (k + 1) ^ 3 ≤ cherries (G k) :=
    le_of_eq_of_le (by simp [ZMod.card, pow_succ, mul_assoc]) <| Finset.card_le_card_of_injOn
      (s := Finset.univ) (fun p : ZMod (k + 1) × ZMod (k + 1) × ZMod (k + 1) =>
        ((1, p.1), (0, p.2.1), (2, p.2.2))) (fun _ _ => by simp [G]) fun _ _ _ _ h => by
          simp_all [Prod.ext_iff]
  have hle := hge.trans hb
  simp only [Vx, Fintype.card_prod, ZMod.card, Fintype.card_fin, k] at hle
  nlinarith [sq_nonneg (9 * C + 1)]
