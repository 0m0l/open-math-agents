import OMAReductions.R_opg_adams_conjecture_R1_H2_R1

/-!
Reversing the unique outgoing arc of a cut destroys every directed cycle
using that arc and creates none. After the reversal, an arc whose tail lies
inside the cut also has its head inside. The cycle successor permutation maps
the set of indices inside the cut into itself, hence onto itself. Thus even
the new arc entering the cut cannot occur in a cycle.

See Jirásek's result for a component of small strong connectivity,
https://doi.org/10.1016/0012-365X(92)90685-9, and the tournament problem
at https://www.openproblemgarden.org/op/adams_conjecture.
-/

namespace OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2

open OMA.S_opg_adams_conjecture

private theorem mem_cycle_zip_iff_index {α : Type} (l : List α) (p : α × α) :
    p ∈ l.zip (l.rotate 1) ↔ ∃ i : Fin l.length,
      (l.get i, l.get (finRotate l.length i)) = p := by
  have hget (i : Fin l.length) : (l.zip (l.rotate 1))[i.val]? =
      some (l.get i, l.get (finRotate l.length i)) := by
    apply List.getElem?_zip_eq_some.mpr
    constructor
    · exact List.getElem?_eq_getElem i.isLt
    · letI := i.neZero
      have hnext : (finRotate l.length i).val = (i.val + 1) % l.length := by
        rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
      have hrot : i.val < (l.rotate 1).length := by simpa using i.isLt
      change (l.rotate 1)[i.val]? = some (l.get (finRotate l.length i))
      rw [List.getElem?_eq_getElem hrot, List.getElem_rotate]
      let j : Fin l.length := ⟨(i.val + 1) % l.length, Nat.mod_lt _ ((Nat.zero_le i.val).trans_lt i.isLt)⟩
      have hj : j = finRotate l.length i := Fin.ext hnext.symm
      exact congrArg (fun k : Fin l.length => some (l.get k)) hj
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨hit, _⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_zip_eq_some.mp hi).1
    let j : Fin l.length := ⟨i, hit⟩
    exact ⟨j, Option.some.inj ((hget j).symm.trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact List.mem_iff_getElem?.mpr ⟨i.val, hget i⟩

private theorem no_entry_without_exit {α : Type} [DecidableEq α] (l : List α) (S : Finset α)
    (hclosed : ∀ p ∈ l.zip (l.rotate 1), p.1 ∈ S → p.2 ∈ S)
    {u v : α} (hu : u ∉ S) (hv : v ∈ S) (hedge : (u, v) ∈ l.zip (l.rotate 1)) : False := by
  let σ := finRotate l.length
  let I := Finset.univ.filter (fun i : Fin l.length => l.get i ∈ S)
  have hsub : I.map σ.toEmbedding ⊆ I := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    have hmem := (mem_cycle_zip_iff_index l (l.get i, l.get (σ i))).mpr ⟨i, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hclosed _ hmem (Finset.mem_filter.mp hi).2⟩
  have hmap : I.map σ.toEmbedding = I := Finset.eq_of_subset_of_card_le hsub (by simp)
  obtain ⟨i, hi⟩ := (mem_cycle_zip_iff_index l (u, v)).mp hedge
  have hleft : l.get i = u := congrArg Prod.fst hi
  have hright : l.get (σ i) = v := congrArg Prod.snd hi
  have hnext : σ i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright.symm ▸ hv⟩
  have hnext' : σ i ∈ I.map σ.toEmbedding := hmap.symm ▸ hnext
  obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp hnext'
  have hji : j = i := σ.injective heq
  have hins : l.get i ∈ S := hji ▸ (Finset.mem_filter.mp hj).2
  exact hu (hleft ▸ hins)

private theorem reverse_unique_exit {n : ℕ} (adj : Fin n → Fin n → Prop)
    (S : Finset (Fin n)) (a b : Fin n) (ha : a ∈ S) (hb : b ∉ S)
    (hcut : ∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b)
    (C : Finset (Fin n × Fin n)) (hC : C ∈ cycles adj) (haC : (a, b) ∈ C) :
    (cycles (reverse adj a b)).ncard < (cycles adj).ncard := by
  classical
  have hclosed (x y : Fin n) (hxy : reverse adj a b x y) (hx : x ∈ S) : y ∈ S := by
    by_contra hy
    rcases hxy with ⟨hOld, hne⟩ | ⟨hxa, _⟩
    · exact hne (hcut x hx y hy hOld)
    · exact hb (hxa ▸ hx)
  have hsub : cycles (reverse adj a b) ⊆ cycles adj := by
    rintro E ⟨l, hnodup, hlen, harcs, heq⟩
    refine ⟨l, hnodup, hlen, ?_, heq⟩
    intro p hp
    rcases harcs p hp with h | h
    · exact h.1
    · have hp' : (b, a) ∈ l.zip (l.rotate 1) := by
        have he : p = (b, a) := Prod.ext h.1 h.2
        rwa [he] at hp
      exact (no_entry_without_exit l S (fun q hq => hclosed q.1 q.2 (harcs q hq)) hb ha hp').elim
  have hne : a ≠ b := fun he => hb (he ▸ ha)
  have hnot : C ∉ cycles (reverse adj a b) := by
    rintro ⟨l, _, _, harcs, rfl⟩
    have h := harcs (a, b) (List.mem_toFinset.mp haC)
    exact (by simp [reverse, hne] : ¬ reverse adj a b a b) h
  exact Set.ncard_lt_ncard (hsub.ssubset_of_ne (fun he => hnot (he.symm ▸ hC))) (Set.toFinite _)

-- Remaining tournaments with a source or a sink.
def H1 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    (¬ ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C) →
    (∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

-- Remaining tournaments without a source or a sink.
def H2 : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Prop), 5 ≤ n →
    (∀ i, ¬ adj i i) → (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ Sᶜ.Nonempty ∧ ∀ x ∈ S, ∀ y ∉ S, adj x y) →
    ¬ (∃ b, (∃ C ∈ cycles adj, ∃ p ∈ C, p.1 = b) ∧
      ((∃ a, ∀ x, adj x b ↔ x = a) ∨ (∃ c, ∀ y, adj b y ↔ y = c))) →
    (¬ ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C) →
    (¬ ∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R1_H2_R1.H2 := by
  classical
  intro h₁ h₂ n adj hn hloop ht hnt hcut hdeg
  by_cases hex : ∃ (S : Finset (Fin n)) (a b : Fin n), a ∈ S ∧ b ∉ S ∧ adj a b ∧
      (∀ x ∈ S, ∀ y ∉ S, adj x y → x = a ∧ y = b) ∧ ∃ C ∈ cycles adj, (a, b) ∈ C
  · obtain ⟨S, a, b, ha, hb, hab, hs, C, hC, hArc⟩ := hex
    exact ⟨a, b, hab, reverse_unique_exit adj S a b ha hb hs C hC hArc⟩
  · by_cases he : ∃ v, (∀ w ≠ v, adj v w) ∨ (∀ w ≠ v, adj w v)
    · exact h₁ n adj hn hloop ht hnt hcut hdeg hex he
    · exact h₂ n adj hn hloop ht hnt hcut hdeg hex he

end OMA.R_opg_adams_conjecture_R1_H2_R1_H2_R2
