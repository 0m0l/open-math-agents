import OMAStatements.S_mo_79443
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Ring.Commute

open Finset
open scoped BigOperators

namespace OMA.S_mo_79443
namespace Proof

variable {k : Type} [CommRing k] {n : ℕ}

private def d (a : Fin n) (x : Finset (Fin n) → k) (U : Finset (Fin n)) : k :=
  if a ∈ U then 0 else (-1 : k) ^ pos U a * x (insert a U)

private theorem boundary_sum (x : Finset (Fin n) → k) (U : Finset (Fin n)) :
    boundary x U = ∑ a : Fin n, d a x U := by
  classical
  unfold boundary
  calc
    _ = ∑ a ∈ Uᶜ, d a x U := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [d, Finset.mem_compl.1 ha]
    _ = _ := Finset.sum_subset (Finset.subset_univ _) (by
      intro a _ ha
      have h : a ∈ U := by simpa using ha
      simp [d, h])

private theorem pos_insert (U : Finset (Fin n)) (a b : Fin n) (ha : a ∉ U) :
    pos (insert a U) b = pos U b + if a < b then 1 else 0 := by
  unfold pos
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]
  · simp

private theorem d_pair (a b : Fin n) (x : Finset (Fin n) → k) (U : Finset (Fin n)) :
    d a (d b x) U = - d b (d a x) U := by
  by_cases ha : a ∈ U
  · simp [d, ha]
  by_cases hb : b ∈ U
  · simp [d, hb]
  by_cases h : a = b
  · subst b
    simp [d]
  have h' : b ≠ a := Ne.symm h
  rcases lt_or_gt_of_ne h with hab | hba
  · simp [d, ha, hb, h, h', pos_insert _ _ _ ha, pos_insert _ _ _ hb,
      hab, hab.asymm, pow_succ, insert_comm a b, mul_comm, mul_left_comm, mul_assoc]
  · simp [d, ha, hb, h, h', pos_insert _ _ _ ha, pos_insert _ _ _ hb,
      hba, hba.asymm, pow_succ, insert_comm a b, mul_comm, mul_left_comm, mul_assoc]

private theorem square (x : Finset (Fin n) → k) : boundary (boundary x) = 0 := by
  funext U
  rw [boundary_sum]
  have h (a : Fin n) : d a (boundary x) U = ∑ b : Fin n, d a (d b x) U := by
    by_cases ha : a ∈ U
    · simp [d, ha]
    · simp [d, ha, boundary_sum, Finset.mul_sum]
  simp_rw [h]
  change (∑ a : Fin n, ∑ b : Fin n, d a (d b x) U) = 0
  rw [← Finset.sum_product Finset.univ Finset.univ
    (fun p : Fin n × Fin n => d p.1 (d p.2 x) U)]
  apply Finset.sum_involution (fun p _ => (p.2, p.1))
  · intro p hp
    rw [d_pair p.1 p.2 x U, neg_add_cancel]
  · intro p hp h he
    have hh := congrArg Prod.fst he
    simp [show p.2 = p.1 from hh, d] at h
  · simp
  · simp

private theorem insert_eq_iff (a : Fin n) (U S : Finset (Fin n)) (ha : a ∉ U) :
    insert a U = S ↔ a ∈ S ∧ U = S.erase a := by
  constructor
  · rintro rfl
    simp [Finset.erase_insert ha]
  · rintro ⟨hs, rfl⟩
    exact Finset.insert_erase hs

private theorem d_basis (a : Fin n) (S U : Finset (Fin n)) :
    d a (basis k S) U =
      if a ∈ S then (-1 : k) ^ pos S a * basis k (S.erase a) U else 0 := by
  by_cases hu : a ∈ U
  · have hne : U ≠ S.erase a := by
      rintro rfl
      exact Finset.notMem_erase _ _ hu
    simp [d, hu, basis, hne]
  · by_cases hs : a ∈ S
    · by_cases he : U = S.erase a
      · have hi := (insert_eq_iff a U S hu).2 ⟨hs, he⟩
        have hp : pos S a = pos U a := by
          rw [← hi, pos_insert _ _ _ hu, if_neg (lt_irrefl _), Nat.add_zero]
        simp [d, basis, hs, he, hp]
      · simp [d, basis, hu, hs, he, insert_eq_iff _ _ _ hu]
    · simp [d, basis, hu, hs, insert_eq_iff _ _ _ hu]

private theorem boundary_basis (S U : Finset (Fin n)) :
    boundary (basis k S) U =
      ∑ a ∈ S, if U = S.erase a then (-1 : k) ^ pos S a else 0 := by
  rw [boundary_sum]
  simp_rw [d_basis]
  rw [← Finset.sum_filter]
  simp [basis, mul_ite]

private def w (S T U : Finset (Fin n)) : k :=
  if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T else 0

private theorem wedge_right (x : Finset (Fin n) → k) (T U : Finset (Fin n)) :
    wedge x (basis k T) U = ∑ S : Finset (Fin n), w S T U * x S := by
  unfold wedge
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_eq_single T]
  · simp [basis, w]
  · intro R _ h
    simp [basis, h]
  · simp

private theorem wedge_left (S : Finset (Fin n)) (y : Finset (Fin n) → k) (U : Finset (Fin n)) :
    wedge (basis k S) y U = ∑ T : Finset (Fin n), w S T U * y T := by
  unfold wedge
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.sum_eq_single S]
  · simp [basis, w]
  · intro R _ h
    simp [basis, h]
  · simp

private theorem wedge_basis (S T U : Finset (Fin n)) :
    wedge (basis k S) (basis k T) U = w S T U := by
  simp [wedge_right, basis, mul_ite]

private theorem wedge_d_right (a : Fin n) (S T U : Finset (Fin n)) :
    wedge (d a (basis k S)) (basis k T) U =
      if a ∈ S then (-1 : k) ^ pos S a * w (S.erase a) T U else 0 := by
  by_cases ha : a ∈ S
  · simp [wedge_right, d_basis, ha, basis, mul_comm]
  · simp [wedge_right, d_basis, ha]

private theorem wedge_d_left (a : Fin n) (S T U : Finset (Fin n)) :
    wedge (basis k S) (d a (basis k T)) U =
      if a ∈ T then (-1 : k) ^ pos T a * w S (T.erase a) U else 0 := by
  by_cases ha : a ∈ T
  · simp [wedge_left, d_basis, ha, basis, mul_comm]
  · simp [wedge_left, d_basis, ha]

private def above (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  (S.filter (a < ·)).card

private theorem inv_insert_left (S T : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    invCount (insert a S) T = pos T a + invCount S T := by
  simp [invCount, pos, Finset.sum_insert ha]

private theorem inv_insert_right (S T : Finset (Fin n)) (a : Fin n) (ha : a ∉ T) :
    invCount S (insert a T) = invCount S T + above S a := by
  change (∑ b ∈ S, pos (insert a T) b) = (∑ b ∈ S, pos T b) + above S a
  simp [pos_insert _ _ _ ha, Finset.sum_add_distrib, above]

private theorem card_split (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S) :
    pos S a + above S a = S.card := by
  unfold pos above
  have e : S.filter (fun b => ¬b < a) = S.filter (a < ·) := by
    ext b
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hb, h⟩
      exact ⟨hb, lt_of_le_of_ne (le_of_not_gt h) (by rintro rfl; exact ha hb)⟩
    · rintro ⟨hb, h⟩
      exact ⟨hb, h.not_gt⟩
  rw [← e, Finset.card_filter_add_card_filter_not]

private theorem pos_union (S T : Finset (Fin n)) (a : Fin n) (h : Disjoint S T) :
    pos (S ∪ T) a = pos S a + pos T a := by
  unfold pos
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private theorem sign_eq {p q : ℕ} (h : p % 2 = q % 2) :
    (-1 : k) ^ p = (-1 : k) ^ q := by
  rw [neg_one_pow_eq_pow_mod_two p, neg_one_pow_eq_pow_mod_two q, h]

private theorem insert_union_eq (a : Fin n) (S T U : Finset (Fin n))
    (hs : a ∉ S) (ht : a ∉ T) (hu : a ∉ U) :
    insert a (S ∪ T) = insert a U ↔ S ∪ T = U := by
  have hh : a ∉ S ∪ T := by simp [hs, ht]
  constructor
  · intro e
    simpa [Finset.erase_insert hh, Finset.erase_insert hu] using
      congrArg (fun V : Finset (Fin n) => V.erase a) e
  · exact congrArg (insert a)

private theorem union_ne (a : Fin n) {S T U : Finset (Fin n)}
    (hs : a ∉ S) (ht : a ∉ T) (hu : a ∈ U) : S ∪ T ≠ U := by
  intro e
  have : a ∈ S ∪ T := e.symm ▸ hu
  simp [hs, ht] at this

private theorem local_rule (a : Fin n) (S T U : Finset (Fin n)) :
    d a (wedge (basis k S) (basis k T)) U =
      wedge (d a (basis k S)) (basis k T) U +
        (-1 : k) ^ S.card * wedge (basis k S) (d a (basis k T)) U := by
  rw [wedge_d_right, wedge_d_left]
  simp only [d, wedge_basis]
  by_cases hs : a ∈ S <;> by_cases ht : a ∈ T
  · obtain ⟨A, hA, rfl⟩ : ∃ A : Finset (Fin n), a ∉ A ∧ S = insert a A :=
      ⟨S.erase a, Finset.notMem_erase _ _, (Finset.insert_erase hs).symm⟩
    obtain ⟨B, hB, rfl⟩ : ∃ B : Finset (Fin n), a ∉ B ∧ T = insert a B :=
      ⟨T.erase a, Finset.notMem_erase _ _, (Finset.insert_erase ht).symm⟩
    simp [w, Finset.disjoint_insert_left, Finset.disjoint_insert_right, hA, hB,
      Finset.insert_union, Finset.union_insert,
      pos_insert, inv_insert_left, inv_insert_right, Finset.card_insert_of_notMem]
    split_ifs with h
    · have hc := card_split A a hA
      simp only [← pow_add]
      rw [show A.card + 1 + (pos B a + (pos B a + invCount A B)) =
          pos A a + (invCount A B + above A a) + 1 + 2 * pos B a by omega]
      simp [pow_add, pow_mul]
    · simp
  · obtain ⟨A, hA, rfl⟩ : ∃ A : Finset (Fin n), a ∉ A ∧ S = insert a A :=
      ⟨S.erase a, Finset.notMem_erase _ _, (Finset.insert_erase hs).symm⟩
    by_cases hu : a ∈ U
    · simp [w, hu, ht, hA, union_ne a hA ht hu]
    · simp [w, hu, ht, hA, Finset.disjoint_insert_left,
        Finset.insert_union, insert_union_eq a A T U hA ht hu,
        pos_insert, inv_insert_left]
      split_ifs with h
      · rw [← h.2, pos_union _ _ _ h.1, ← pow_add, ← pow_add]
        apply sign_eq
        omega
      · simp
  · obtain ⟨B, hB, rfl⟩ : ∃ B : Finset (Fin n), a ∉ B ∧ T = insert a B :=
      ⟨T.erase a, Finset.notMem_erase _ _, (Finset.insert_erase ht).symm⟩
    by_cases hu : a ∈ U
    · simp [w, hu, hs, hB, union_ne a hs hB hu]
    · simp [w, hu, hs, hB, Finset.disjoint_insert_right,
        Finset.union_insert, insert_union_eq a S B U hs hB hu,
        pos_insert, inv_insert_right]
      split_ifs with h
      · rw [← h.2, pos_union _ _ _ h.1]
        simp only [← pow_add]
        have hc := card_split S a hs
        congr 1
        omega
      · simp
  · have hn := union_ne a hs ht (Finset.mem_insert_self a U)
    simp [w, hs, ht, hn]

private theorem derivation (S T : Finset (Fin n)) :
    boundary (wedge (basis k S) (basis k T)) =
      wedge (boundary (basis k S)) (basis k T) +
        (-1 : k) ^ S.card • wedge (basis k S) (boundary (basis k T)) := by
  funext U
  change _ = wedge (boundary (basis k S)) (basis k T) U +
    (-1 : k) ^ S.card * wedge (basis k S) (boundary (basis k T)) U
  have hr : wedge (boundary (basis k S)) (basis k T) U =
      ∑ a : Fin n, wedge (d a (basis k S)) (basis k T) U := by
    simp_rw [wedge_right, boundary_sum, Finset.mul_sum]
    exact Finset.sum_comm
  have hl : wedge (basis k S) (boundary (basis k T)) U =
      ∑ a : Fin n, wedge (basis k S) (d a (basis k T)) U := by
    simp_rw [wedge_left, boundary_sum, Finset.mul_sum]
    exact Finset.sum_comm
  simp_rw [boundary_sum, local_rule, hr, hl, Finset.sum_add_distrib, Finset.mul_sum]

end Proof
end OMA.S_mo_79443

theorem OMA.solution : type_of% @OMA.S_mo_79443.main := by
  intro k _ n x S T
  exact ⟨OMA.S_mo_79443.Proof.square x, OMA.S_mo_79443.Proof.boundary_basis S,
    OMA.S_mo_79443.Proof.derivation S T⟩
