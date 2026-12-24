import OMAReductions.R_mo_315679_R1
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Nat.Find

/-!
# Local partners and shared-neighbor obstructions for Sun's prime permutations

Source: Zhi-Wei Sun, https://mathoverflow.net/questions/315679
The independent-set criterion for perfect 2-matchings is classical (Tutte, 1953).
We use Hall’s theorem from mathlib to handle symmetric relations with loops,
then specialize the minimal obstruction and the earliest permitted prefix to Sun’s question.
Credit: @KishanBagaria
-/
namespace OMA.R_mo_315679_R1_H2_R2
open Finset

private theorem perm_of_obstructions {V : Type} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R] (symm : ∀ i j, R i j → R j i)
    (single : ∀ i, ∃ j, R i j)
    (obstruction : ∀ S : Finset V, 2≤S.card → (∀ i∈S,∀ j∈S,¬R i j) →
      let T := S.biUnion (fun i => univ.filter (R i))
      T.card+1=S.card →
      (∀ j∈T, ∃ a∈S, ∃ b∈S, a≠b ∧ R a j ∧ R b j) → False) :
    ∃ f : Equiv.Perm V, ∀ i, R i (f i) := by
  classical
  let nr := fun i => univ.filter (R i)
  let N := fun s : Finset V => s.biUnion nr
  have mem {i : V} {S : Finset V} : i∈N S ↔ ∃ j∈S,R j i := by simp [N,nr]
  have mono {A B : Finset V} (h : A⊆B) : N A⊆N B := by
    intro j hj
    obtain ⟨i,hi,e⟩ := mem.mp hj
    exact mem.mpr ⟨i,h hi,e⟩
  have hall : ∀ S, S.card≤(N S).card := by
    by_contra! bad
    obtain ⟨S,badS⟩ := bad
    let P := fun k : ℕ => ∃ T : Finset V, T.card=k ∧ (N T).card<T.card
    have witness : ∃ k, P k := ⟨S.card,S,rfl,badS⟩
    obtain ⟨A,ac,defect⟩ := Nat.find_spec witness
    have minimal {T : Finset V} (less : T.card<A.card) : T.card≤(N T).card := by
      by_contra! fail
      exact (Nat.find_min witness (by omega : T.card<Nat.find witness)) ⟨T,rfl,fail⟩
    let I := A \ N A
    have subset : N I ⊆ N A \ A := by
      intro j hj
      obtain ⟨i,hi,ij⟩ := mem.mp hj
      have hi' := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem.mpr ⟨i,hi'.1,ij⟩,fun ja => hi'.2 (mem.mpr ⟨j,ja,symm _ _ ij⟩)⟩
    have d1 := card_sdiff_add_card_inter A (N A)
    have d2 := card_sdiff_add_card_inter (N A) A
    rw [inter_comm (N A) A] at d2
    have smallI := card_le_card subset
    have badI : (N I).card<I.card := by change (N I).card < (A \ N A).card;omega
    have eqIA : I=A := eq_of_subset_of_card_le sdiff_subset (by
      by_contra! less; exact (Nat.not_le_of_lt badI) (minimal less))
    have indep : ∀ i∈A,∀ j∈A,¬ R i j := by
      intro i hi j hj edge
      have hiI : i∈I := eqIA.symm ▸ hi
      exact (mem_sdiff.mp hiI).2 (mem.mpr ⟨j,hj,symm _ _ edge⟩)
    have apos : 0<A.card := by omega
    obtain ⟨i,hi⟩ := card_pos.mp apos
    have del_bound (a : V) (ha : a∈A) : A.card-1≤(N (A.erase a)).card := by
      have ce := card_erase_of_mem ha
      have m := minimal (T:=A.erase a) (by omega)
      omega
    have db := del_bound i hi
    have da := card_le_card (mono (erase_subset i A))
    have exactCard : (N A).card+1=A.card := by omega
    have big : 2≤A.card := by
      obtain ⟨j,hj⟩ := single i
      have pos := card_pos.mpr (show (N A).Nonempty from ⟨j,mem.mpr ⟨i,hi,hj⟩⟩)
      omega
    apply obstruction A big indep exactCard
    intro j hj
    obtain ⟨a,ha,aj⟩ := mem.mp hj
    have same : N (A.erase a)=N A := eq_of_subset_of_card_le (mono (erase_subset _ _))
      (by have := del_bound a ha; omega)
    obtain ⟨b,hb,bj⟩ := mem.mp (same.symm ▸ hj : j∈N (A.erase a))
    have prop := mem_erase.mp hb
    exact ⟨a,ha,b,prop.2,Ne.symm prop.1,aj,bj⟩
  obtain ⟨f,hinj,ok⟩ := (all_card_le_biUnion_card_iff_existsInjective' nr).mp hall
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,
     fun i => (mem_filter.mp (ok i)).2⟩


/-- Every prime of the chosen class has a partner by the first prefix for
which the parent demands a matching of that prime. -/
def H1 : Prop :=
  ∀ i : ℕ, 3<Nat.nth Nat.Prime i → Nat.nth Nat.Prime i % 3=2 →
    ∃ j < max 9 (i+1), 3<Nat.nth Nat.Prime j ∧ Nat.nth Nat.Prime j % 3=2 ∧
      Nat.Prime (Nat.nth Nat.Prime i * Nat.nth Nat.Prime j - 2)

/-- A set of pairwise incompatible primes cannot have exactly one fewer
partners when every partner is shared between at least two members. -/
def H2 : Prop :=
  ∀ n : ℕ, 9≤n →
    let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
    let R := fun i j : V => Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)
    ∀ S : Finset V, 2≤S.card → (∀ i∈S, ∀ j∈S, ¬R i j) →
      let T := S.biUnion fun i => Finset.univ.filter (R i)
      T.card+1=S.card →
        (∀ j∈T, ∃ a∈S, ∃ b∈S, a≠b ∧ R a j ∧ R b j) → False

theorem main : H1 → H2 → OMA.R_mo_315679_R1.H2 := by
  intro base collective n hn
  let V := {i : Fin n // 3 < Nat.nth Nat.Prime i.val ∧ Nat.nth Nat.Prime i.val % 3 = 2}
  let R := fun i j : V => Nat.Prime (Nat.nth Nat.Prime i.val.val * Nat.nth Nat.Prime j.val.val - 2)
  apply perm_of_obstructions R (fun i j h => by simpa only [R,Nat.mul_comm] using h) _ (collective n hn)
  intro i
  obtain ⟨j,hj,jp,jm,ok⟩ := base i.val.val i.property.1 i.property.2
  have bound : max 9 (i.val.val+1)≤n := max_le hn i.val.isLt
  exact ⟨⟨⟨j,hj.trans_le bound⟩,jp,jm⟩,ok⟩

end OMA.R_mo_315679_R1_H2_R2
