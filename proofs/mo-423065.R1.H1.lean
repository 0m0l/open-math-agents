import OMAReductions.R_mo_423065_R1
import Mathlib
-- Credit: @LordMike

/-! For coprime orders, `A × 1` and `1 × B` are the only subgroups of `A × B` isomorphic to `A`
and to `B`: an element of a copy of `A` has order dividing `|A|`, so its `B`-coordinate is `1`. -/

lemma mo423065_eq_range {A B G : Type} [Group A] [Group B] [Group G] [Finite G] [Finite A]
    (f : A →* G) (hf : Function.Injective f) (p : G →* B)
    (hp : ∀ x : G, p x = 1 → x ∈ f.range) (hc : Nat.Coprime (Nat.card A) (Nat.card B))
    (K : Subgroup G) (hK : Nonempty (K ≃* A)) : K = f.range := by
  obtain ⟨e⟩ := hK
  have hKc : Nat.card K = Nat.card A := Nat.card_congr e.toEquiv
  have hle : K ≤ f.range := by
    intro x hx
    apply hp
    have h1 : orderOf (p x) ∣ Nat.card A := by
      have := orderOf_map_dvd p x
      have h2 : orderOf x ∣ Nat.card K := by
        rw [← Subgroup.orderOf_mk x hx]
        exact orderOf_dvd_natCard _
      rw [hKc] at h2
      exact this.trans h2
    have h3 : orderOf (p x) ∣ Nat.card B := orderOf_dvd_natCard _
    have h4 : orderOf (p x) = 1 := Nat.eq_one_of_dvd_coprimes hc h1 h3
    exact orderOf_eq_one_iff.mp h4
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  rw [hKc]
  exact le_of_eq (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm

lemma mo423065_conj_one {G : Type} [Group G] (H : Subgroup G) :
    H = H.map (MulAut.conj (1 : G)).toMonoidHom := by
  ext x
  simp

lemma mo423065_inl (A B : Type) [Group A] [Group B] :
    Function.Injective (MonoidHom.inl A B) :=
  fun a b h => by simpa using congrArg Prod.fst h

lemma mo423065_inr (A B : Type) [Group A] [Group B] :
    Function.Injective (MonoidHom.inr A B) :=
  fun a b h => by simpa using congrArg Prod.snd h

theorem OMA.solution : OMA.R_mo_423065_R1.H1 := by
  intro A B _ _ _ _ _ hc
  refine ⟨A × B, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨(MonoidHom.inl A B).range,
      ⟨(MonoidHom.ofInjective (mo423065_inl A B)).symm⟩,
      fun K hK => ⟨1, ?_⟩⟩
    rw [← mo423065_conj_one]
    refine mo423065_eq_range (MonoidHom.inl A B) (mo423065_inl A B) (MonoidHom.snd A B)
      ?_ hc K hK
    intro x hx
    exact ⟨x.1, Prod.ext rfl (by simpa using hx.symm)⟩
  · refine ⟨(MonoidHom.inr A B).range,
      ⟨(MonoidHom.ofInjective (mo423065_inr A B)).symm⟩,
      fun K hK => ⟨1, ?_⟩⟩
    rw [← mo423065_conj_one]
    refine mo423065_eq_range (MonoidHom.inr A B) (mo423065_inr A B) (MonoidHom.fst A B)
      ?_ hc.symm K hK
    intro x hx
    exact ⟨x.2, Prod.ext (by simpa using hx.symm) rfl⟩
