import OMAStatements.S_mo_257866

open OMA.S_mo_257866

private lemma ofOff {G : Type} [AddCommGroup G] {k : ℕ} (e : G ≃ Fin k)
    (d : Fin 6 → Fin 6 → G)
    (hd : ∀ r s, r ≠ s → ∀ a b, d r a - d s a = d r b - d s b → a = b) : Perfect k :=
  ⟨fun r =>
    { toFun := fun p => (p.1, e (e.symm p.2 + d r p.1))
      invFun := fun p => (p.1, e (e.symm p.2 - d r p.1))
      left_inv := fun _ => by simp
      right_inv := fun _ => by simp },
   fun r s ⟨a, x⟩ ⟨b, y⟩ hrs hr hs => by
    have h1 := e.injective hr
    have h2 := e.injective hs
    dsimp at h1 h2
    obtain rfl : a = b := hd r s hrs a b
      (by simpa [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) h1 h2)
    exact Prod.ext rfl (e.symm.injective (add_right_cancel h1))⟩

private lemma ofPP (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (hk : 6 ≤ p ^ m) : Perfect (p ^ m) :=
  letI : Fact p.Prime := ⟨hp⟩
  letI := Fintype.ofFinite (GaloisField p m)
  let e := Fintype.equivFinOfCardEq (α := GaloisField p m)
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm])
  let u : Fin 6 ↪ GaloisField p m := (Fin.castLEEmb hk).trans e.symm.toEmbedding
  ofOff e (fun r a => u r * u a) fun r s hrs a b h =>
    u.injective (mul_left_cancel₀ (sub_ne_zero.mpr (u.injective.ne hrs)) (by simpa [sub_mul] using h))

theorem OMA.solution : type_of% @OMA.S_mo_257866.main := fun k h1 h2 => by
  interval_cases k
  · simpa using ofPP 7 1 (by decide) (by decide) (by decide)
  · exact ofPP 2 3 (by decide) (by decide) (by decide)
  · exact ofPP 3 2 (by decide) (by decide) (by decide)
  · exact ofOff (G := ZMod 10) (ZMod.finEquiv 10).symm
      ![![0, 0, 0, 0, 0, 0], ![0, 1, 2, 3, 4, 5], ![0, 2, 1, 5, 7, 3],
        ![0, 3, 8, 1, 5, 2], ![0, 8, 5, 2, 9, 1], ![0, 4, 7, 9, 2, 6]] (by decide +kernel)
  · simpa using ofPP 11 1 (by decide) (by decide) (by decide)
