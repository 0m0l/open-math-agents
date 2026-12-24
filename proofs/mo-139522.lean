import OMAStatements.S_mo_139522
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_139522_pf
open OMA.S_mo_139522

def act {V : Type} (A B : SimpleGraph V) : MulAction (AutPair A B) (Equiv.Perm V) where
  smul g p := move g p
  one_smul p := by ext x; rfl
  mul_smul g h p := by ext x; rfl

theorem key {V : Type} (A B : SimpleGraph V)
    (i : Quotient (@MulAction.orbitRel (AutPair A B) (Equiv.Perm V) _ (act A B)))
    (p : Equiv.Perm V) :
    (∃ g : AutPair A B, move g i.out = p) ↔
      Quotient.mk (@MulAction.orbitRel (AutPair A B) (Equiv.Perm V) _ (act A B)) p = i := by
  letI := act A B
  constructor
  · intro hp
    conv_rhs => rw [← Quotient.out_eq i]
    exact Quotient.sound hp
  · intro hp
    rw [← Quotient.out_eq i] at hp
    exact Quotient.exact hp

theorem result : type_of% @OMA.S_mo_139522.main := by
  intro V _ _ A B
  classical
  letI := act A B
  let R := MulAction.orbitRel (AutPair A B) (Equiv.Perm V)
  have hsum : ∀ (M : Type) [AddCommMonoid M] (f : Equiv.Perm V → M),
      (∀ g : AutPair A B, ∀ p, f (move g p) = f p) →
      (∑ p, f p) = ∑ i : Quotient R,
        Nat.card {p // ∃ g : AutPair A B, move g i.out = p} • f i.out := by
    intro M _ f hf
    rw [← Finset.sum_fiberwise Finset.univ (fun p => Quotient.mk R p) f]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∀ p ∈ Finset.univ.filter (fun p => Quotient.mk R p = i), f p = f i.out := by
      intro p hp
      obtain ⟨g, rfl⟩ := (key A B i p).mpr (Finset.mem_filter.mp hp).2
      exact hf g _
    rw [Finset.sum_congr rfl this, Finset.sum_const]
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (key A B i p).symm
  refine ⟨Quotient R, inferInstance, fun i => i.out,
    fun i => Nat.card {p // ∃ g : AutPair A B, move g i.out = p}, ?_, fun _ => rfl, ?_, ?_, hsum⟩
  · intro p
    refine ⟨Quotient.mk R p, (key A B _ p).mpr rfl, fun j hj => ((key A B j p).mp hj).symm⟩
  · intro i
    have h1 := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (AutPair A B) i.out)
    rw [Nat.card_prod] at h1
    have h2 : Nat.card (AutPair A B) = Nat.card (B ≃g B) * Nat.card (A ≃g A) := Nat.card_prod _ _
    have : Finite (A ≃g A) := Finite.of_injective (fun g : A ≃g A => g.toEquiv)
      (fun _ _ h => RelIso.toEquiv_injective h)
    have : Finite (B ≃g B) := Finite.of_injective (fun g : B ≃g B => g.toEquiv)
      (fun _ _ h => RelIso.toEquiv_injective h)
    have hpos : 0 < Nat.card (MulAction.stabilizer (AutPair A B) i.out) := Nat.card_pos
    rw [← h2]
    exact (Nat.div_eq_of_eq_mul_left hpos h1.symm).symm
  · have := hsum ℕ (fun _ => 1) (fun _ _ => rfl)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at this
    rw [← this, Fintype.card_perm]

end OMA.S_mo_139522_pf

theorem OMA.solution : type_of% @OMA.S_mo_139522.main := OMA.S_mo_139522_pf.result
