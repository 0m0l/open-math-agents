import OMAStatements.S_mo_297417
import Mathlib

open OMA.S_mo_297417

theorem OMA.solution : type_of% @OMA.S_mo_297417.main := by
  intro R V W _ _ _ _ _ _ _ f g
  have T (f : Form R V) (x y z : V × W) : directSumForm f g ![x, y, z] = f ![x.1, y.1, z.1] + g ![x.2, y.2, z.2] := by
    show f (Prod.fst ∘ _) + g (Prod.snd ∘ _) = _
    congr 2 <;> ext i <;> fin_cases i <;> rfl
  have P (f : Form R V) : Nat.card (radical (directSumForm f g)) = Nat.card (radical f) * Nat.card (radical g) := by
    rw [← Nat.card_prod]
    exact Nat.card_congr ⟨fun x => ⟨⟨x.1.1, fun y z => by simpa [T, g.map_coord_zero (m := ![x.1.2, 0, 0]) 1 rfl] using x.2 (y, 0) (z, 0)⟩,
      ⟨x.1.2, fun y z => by simpa [T, f.map_coord_zero (m := ![x.1.1, 0, 0]) 1 rfl] using x.2 (0, y) (0, z)⟩⟩,
      fun x => ⟨(x.1.1, x.2.1), fun y z => by simp [T, x.1.2 y.1 z.1, x.2.2 y.2 z.2]⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨P f, fun e he => ?_⟩
  have M (a b c : V × W) : e ∘ ![a, b, c] = ![e a, e b, e c] := by ext i : 1; fin_cases i <;> rfl
  have h : Nat.card (radical (directSumForm f g)) = Nat.card (radical (directSumForm 0 g)) :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ⟨fun hx y z => by
      have := he ![x, e.symm y, e.symm z]; rw [hx, M] at this; simpa using this.symm, fun hx y z => by
      rw [he, M]; exact hx _ _⟩)
  rw [P, P] at h
  have : Nonempty (radical g) := ⟨⟨0, fun _ _ => g.map_coord_zero 0 rfl⟩⟩
  have hc := Nat.eq_of_mul_eq_mul_right Nat.card_pos h
  rw [show radical (0 : Form R V) = Set.univ by ext; simp [radical], Nat.card_congr (Equiv.Set.univ V)] at hc
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fintype (radical f) := Fintype.ofFinite _
  ext u
  by_contra hu
  have hx : u 0 ∉ radical f := fun hn => hu (by simpa [show ![u 0, u 1, u 2] = u by ext i; fin_cases i <;> rfl] using hn (u 1) (u 2))
  simp only [Nat.card_eq_fintype_card] at hc
  exact (Fintype.card_subtype_lt hx).ne hc
