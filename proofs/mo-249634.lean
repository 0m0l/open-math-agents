import OMAStatements.S_mo_249634
import Mathlib

open OMA.S_mo_249634

lemma h249_gen {k L M : Type} [Field k] [Finite k] [Field L] [Field M] [Algebra k L] [Algebra k M]
    (p : ℕ) [hp : Fact p.Prime] [CharP k p] (g : L →ₐ[k] M) (hg : BoundedPI p g) :
    ∃ f : M →ₐ[k] L, BoundedPI p f := by
  classical
  have : Fintype k := Fintype.ofFinite k
  obtain ⟨e, he⟩ := hg
  obtain ⟨d, -, hd⟩ := FiniteField.card k p
  have hcharM : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hexp : ExpChar M p := ExpChar.prime hp.out
  have hd1 : 1 ≤ (d : ℕ) := d.pos
  set E := (d : ℕ) * e with hE
  -- the Frobenius power x ↦ x ^ p ^ E as a k-algebra map
  have hcomm : ∀ c : k, (algebraMap k M c) ^ p ^ E = algebraMap k M c := by
    intro c
    rw [← map_pow, hE, pow_mul, ← hd, FiniteField.pow_card_pow]
  let ψ : M →ₐ[k] M :=
    { iterateFrobenius M p E with
      commutes' := fun c => hcomm c }
  have hψ : ∀ y, ψ y = y ^ p ^ E := fun y => rfl
  have hrange : ∀ y, ψ y ∈ g.range := by
    intro y
    obtain ⟨x, hx⟩ := he y
    rw [hψ]
    have : p ^ E = p ^ e * p ^ (E - e) := by
      rw [← pow_add]
      congr 1
      have : e ≤ E := by rw [hE]; exact Nat.le_mul_of_pos_left e d.pos
      omega
    rw [this, pow_mul, ← hx, ← map_pow]
    exact ⟨_, rfl⟩
  have hinj : Function.Injective g := g.toRingHom.injective
  let f : M →ₐ[k] L := (AlgEquiv.ofInjective g hinj).symm.toAlgHom.comp (ψ.codRestrict g.range hrange)
  refine ⟨f, E, fun x => ⟨g x, ?_⟩⟩
  show (AlgEquiv.ofInjective g hinj).symm (ψ.codRestrict g.range hrange (g x)) = x ^ p ^ E
  rw [AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [AlgEquiv.ofInjective_apply]
  show ψ (g x) = g (x ^ p ^ E)
  rw [hψ, map_pow]

theorem OMA.solution : type_of% @OMA.S_mo_249634.main := by
  intro k F _ _ _ _ p _ _
  constructor
  · rintro ⟨f, hf⟩
    exact h249_gen p f hf
  · rintro ⟨g, hg⟩
    exact h249_gen p g hg
