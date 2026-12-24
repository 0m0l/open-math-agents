import OMAStatements.S_mo_352276
import Mathlib

-- Problem: mo-352276
-- Upstream: https://mathoverflow.net/questions/352276
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_352276

namespace OMA.Aux_mo_352276

variable {R B A : Type*} [CommRing R] [CommRing B] [CommRing A] [Algebra R B] [Algebra R A]
  (ε : B →ₐ[R] R)

theorem primes (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
      RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom := by
  change _ ↔ _ ≤ Ideal.comap _ (⊥ : Ideal A).radical
  rw [Ideal.radical_eq_sInf]
  constructor
  · intro h x hx
    exact Ideal.mem_sInf.mpr fun p hp => h p hp.2 hx
  · intro h p hp x hx
    exact Ideal.mem_sInf.mp (h hx) (I := p) ⟨bot_le, hp⟩

theorem build (P : (B →ₐ[R] A) → Prop)
    (hp : ∀ φ, P φ ↔ RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom)
    (cond : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    ∃ e : FormalCompPt R B ε A ≃ Subtype P,
      ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
        (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
          ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  let I := RingHom.ker ε.toRingHom
  let g : InfinitesimalPt R B ε A → Subtype P := fun ⟨n, ψ⟩ =>
    ⟨ψ.comp (Ideal.Quotient.mkₐ R (I ^ (n + 1))), by
      apply (hp _).mpr
      intro x hx
      change ψ (Ideal.Quotient.mk (I ^ (n + 1)) x) ∈ (⊥ : Ideal A).radical
      refine ⟨n + 1, ?_⟩
      rw [← map_pow, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.pow_mem_pow hx (n + 1)), map_zero]
      exact Ideal.zero_mem _⟩
  let f : FormalCompPt R B ε A → Subtype P :=
    Quotient.lift g (fun _ _ h => Subtype.ext h)
  have inj : Function.Injective f := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b hab
    exact Quotient.sound (congrArg Subtype.val hab)
  have sur : Function.Surjective f := by
    rintro ⟨φ, hφ⟩
    have hl : I.map φ.toRingHom ≤ nilradical A :=
      Ideal.map_le_iff_le_comap.mpr ((hp φ).mp hφ)
    have hex : ∃ n : ℕ, I.map φ.toRingHom ^ n ≤ ⊥ := by
      rcases cond with h | ⟨n, hn⟩
      · exact Ideal.exists_pow_le_of_le_radical_of_fg hl (h.map _)
      · exact ⟨n, (pow_le_pow_left' hl n).trans_eq hn⟩
    obtain ⟨n, hn⟩ := hex
    have hz : I ^ (n + 1) ≤ Ideal.comap φ.toRingHom ⊥ := by
      rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
      exact (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn
    exact ⟨Quotient.mk _ ⟨n, Ideal.Quotient.liftₐ _ φ (fun _ hx => hz hx)⟩, Subtype.ext rfl⟩
  exact ⟨Equiv.ofBijective f ⟨inj, sur⟩, fun _ _ => rfl⟩

end OMA.Aux_mo_352276

open OMA.Aux_mo_352276

theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨fun φ => primes ε φ, ?_, ?_, ?_, ?_⟩
  · intro A _ _ h
    exact build ε _ (primes ε) h
  · intro A A' _ _ _ _ f φ p hp
    exact φ.property (p.comap f.toRingHom) (Ideal.IsPrime.comap _)
  · intro A _ _ J φ
    constructor
    · intro h x hx
      have he := DFunLike.congr_fun h x
      change Ideal.Quotient.mk J (φ x) = Ideal.Quotient.mk J (algebraMap R A (ε x)) at he
      change ε x = 0 at hx
      rw [hx, map_zero, map_zero] at he
      change φ x ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp he
    · intro h
      ext x
      change Ideal.Quotient.mk J (φ x) = Ideal.Quotient.mk J (algebraMap R A (ε x))
      apply Ideal.Quotient.eq.mpr
      have hx : ε (x - algebraMap R B (ε x)) = 0 := by
        rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
      have hy : φ (x - algebraMap R B (ε x)) ∈ J := h hx
      rwa [map_sub, φ.commutes] at hy
  · intro A _ _ J hJ hl
    have he : J = nilradical A := by
      obtain ⟨n, hn⟩ := hJ
      refine le_antisymm (fun x hx => ⟨n, ?_⟩) hl
      have hm := Ideal.pow_mem_pow hx n
      rw [hn] at hm
      exact hm
    subst J
    exact build ε _ (fun _ => Iff.rfl) (.inr hJ)
