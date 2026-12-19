import OMAStatements.S_mo_259525

/-!
The example: `A` is the one-object category of the monoid `(ℕ, *)`, whose
idempotent `0` does not split, `B` is the discrete category on `Bool`, and `P`
is the constant singleton profunctor. Each `P(-, b)` is the terminal presheaf,
a retract of the representable presheaf (split by the idempotent `0`), but
not representable; `𝔏(P)(b, a)` is the singleton `{0}`.
-/

open CategoryTheory OMA.S_mo_259525

theorem OMA.solution : type_of% @OMA.S_mo_259525.main :=
  ⟨SingleObj ℕ, _, Discrete Bool, _, ⟨fun _ _ => Unit, fun _ x => x, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    fun ⟨_, ⟨I⟩⟩ => Nat.zero_ne_one ((I.hom_inv () ⟨true⟩ (0:ℕ)).symm.trans (I.hom_inv () ⟨true⟩ (1:ℕ))),
    fun ⟨G, ⟨I⟩⟩ => (Bool.eq_not_self _).1 (I.hom.app () ⟨!(G.obj ()).as⟩ ()).1.1,
    ⟨fun _ _ _ => Quot.mk _ ⟨(), ⟨fun _ _ => (0:ℕ), fun f _ => (Nat.zero_mul f).symm⟩, ()⟩, fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ => (0:ℕ), fun f _ => (Nat.zero_mul f).symm, fun _ _ => rfl⟩,
    fun _ _ x => Subtype.ext <| funext₂ fun _ y => (x.2 (0:ℕ) y).symm, fun _ _ _ => rfl⟩
