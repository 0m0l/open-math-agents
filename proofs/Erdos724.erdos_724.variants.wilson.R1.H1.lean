import OMAReductions.R_Erdos724_erdos_724_variants_wilson_R1
open Finset in
theorem OMA.solution : OMA.R_Erdos724_erdos_724_variants_wilson_R1.H1 := by
  intro p k hp hk
  classical
  have := Fact.mk hp
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite _
  have c : Fintype.card (GaloisField p k) = p ^ k := by rw [Fintype.card_eq_nat_card]; exact GaloisField.card p k (by omega)
  let e := (Fintype.equivFinOfCardEq c).symm
  let f (u : (GaloisField p k)ˣ) : LatinSquare (p ^ k) := ⟨fun i j => e.symm (u * e i + e j), fun i a b h => e.injective (add_left_cancel (e.symm.injective h)), fun j a b h => e.injective (mul_left_cancel₀ u.ne_zero (add_right_cancel (e.symm.injective h)))⟩
  have fi : Function.Injective f := fun u v h => Units.ext (by simpa [f] using congrArg (fun L => e (L.mat (e.symm 1) (e.symm 0))) h)
  refine le_csSup ⟨_, fun _ ⟨S, h, _⟩ => h ▸ card_le_univ S⟩ ⟨univ.image f, by rw [card_image_of_injective _ fi, card_univ, Fintype.card_units, c], ?_⟩
  simp only [coe_image, coe_univ, Set.image_univ]
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ huv ⟨i, j⟩ ⟨a, b⟩ h
  simp only [f, Prod.mk.injEq] at h
  have h1 := e.symm.injective h.1
  have h2 := e.symm.injective h.2
  have : ((u : GaloisField p k) - v) * (e i - e a) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.1 this with g | g
  · exact (huv (congrArg f (Units.ext (sub_eq_zero.1 g)))).elim
  obtain rfl := e.injective (sub_eq_zero.1 g)
  rw [e.injective (add_left_cancel h1)]
