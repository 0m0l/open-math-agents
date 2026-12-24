import OMAStatements.S_mo_79443
import Mathlib.Tactic

open OMA.S_mo_79443 Finset

namespace OMA.P_mo_79443

variable {k : Type} [CommRing k] {n : ℕ}
variable {S T U : Finset (Fin n)} {a b : Fin n}

lemma pos_insert (ha : a ∉ S) :
    pos (insert a S) b = pos S b + if a < b then 1 else 0 := by
  by_cases h : a < b <;> simp [pos, filter_insert, h, ha]

lemma pos_erase (ha : a ∈ S) : pos S a = pos (S.erase a) a := by
  simpa only [insert_erase ha, lt_irrefl, if_false, Nat.add_zero] using
    (pos_insert (S := S.erase a) (b := a) (notMem_erase a S))

lemma pos_union (h : Disjoint S T) : pos (S ∪ T) a = pos S a + pos T a := by
  rw [pos, filter_union, card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))]
  rfl

def above (S : Finset (Fin n)) (a : Fin n) := (S.filter (a < ·)).card

lemma pos_above (ha : a ∉ S) : pos S a + above S a = S.card := by
  unfold pos above
  rw [← card_union_of_disjoint]
  · congr 1
    ext b
    simp only [mem_union, mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hb
      have hba : b ≠ a := fun e => ha (e ▸ hb)
      exact (lt_or_gt_of_ne hba).imp (And.intro hb) (And.intro hb)
  · exact disjoint_left.mpr fun _ h₁ h₂ =>
      (lt_asymm (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)

lemma inv_left (ha : a ∉ S) :
    invCount (insert a S) T = invCount S T + pos T a := by
  simp [invCount, pos, sum_insert ha, add_comm]

lemma inv_right (ha : a ∉ T) :
    invCount S (insert a T) = invCount S T + above S a := by
  change (∑ b ∈ S, pos (insert a T) b) = (∑ b ∈ S, pos T b) + above S a
  simp only [pos_insert ha, sum_add_distrib, above, card_eq_sum_ones, sum_filter]

lemma sign_even (p q : ℕ) : (-1 : k) ^ (p + 2 * q) = (-1 : k) ^ p := by
  simp [pow_add, pow_mul]

lemma square_zero (x : Finset (Fin n) → k) : boundary (boundary x) = 0 := by
  ext U
  simp only [boundary, Pi.zero_apply, mul_sum]
  let f := fun a b : Fin n => if a = b then 0 else
    (-1 : k) ^ pos U a * ((-1 : k) ^ pos (insert a U) b * x (insert b (insert a U)))
  have hs (a : Fin n) (ha : a ∈ Uᶜ) :
      ∑ b ∈ (insert a U)ᶜ, (-1 : k) ^ pos U a *
        ((-1 : k) ^ pos (insert a U) b * x (insert b (insert a U))) =
      ∑ b ∈ Uᶜ, f a b := by
    have h : (insert a U)ᶜ = Uᶜ.filter (a ≠ ·) := by
      ext b
      simp [ne_comm, and_comm]
    rw [h, sum_filter]
    apply sum_congr rfl
    intro b _
    by_cases e : a = b <;> simp [f, e]
  rw [sum_congr rfl hs]
  have hf (a b : Fin n) (ha : a ∈ Uᶜ) (hb : b ∈ Uᶜ) (hab : a < b) :
      f a b + f b a = 0 := by
    simp only [f, if_neg hab.ne, if_neg hab.ne.symm, pos_insert (mem_compl.mp ha),
      pos_insert (mem_compl.mp hb), if_pos hab, if_neg (not_lt_of_ge hab.le),
      Nat.add_zero, pow_succ, insert_comm b a U]
    ring
  let g := fun a b => if a < b then f a b else 0
  have hg (a b) (ha : a ∈ Uᶜ) (hb : b ∈ Uᶜ) : f a b = g a b - g b a := by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [g, h, not_lt_of_ge h.le]
    · simp [g, f]
    · simp only [g, if_neg (not_lt_of_ge h.le), if_pos h, zero_sub]
      exact eq_neg_of_add_eq_zero_right (hf b a hb ha h)
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => hg a b ha hb))]
  simp_rw [sum_sub_distrib]
  rw [sum_comm (s := Uᶜ) (t := Uᶜ) (f := fun a b => g b a), sub_self]

lemma basis_boundary (S U : Finset (Fin n)) :
    boundary (basis k S) U = ∑ a ∈ S, if U = S.erase a then (-1 : k) ^ pos S a else 0 := by
  unfold boundary basis
  rw [show Uᶜ = univ.filter (· ∉ U) by ext; simp]
  conv_rhs =>
    enter [1]
    rw [show S = univ.filter (· ∈ S) by ext; simp]
  simp only [sum_filter]
  apply sum_congr rfl
  intro a _
  have h : a ∉ U ∧ insert a U = S ↔ a ∈ S ∧ U = S.erase a := by
    constructor
    · rintro ⟨ha, rfl⟩
      simp [erase_insert ha]
    · rintro ⟨ha, rfl⟩
      simp [insert_erase ha]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, h]
  split
  · rename_i ha
    rw [ha.2, ← pos_erase ha.1]
  · rfl

def coeff (k : Type) [CommRing k] (S T U : Finset (Fin n)) : k :=
  if Disjoint S T ∧ S ∪ T = U then (-1 : k) ^ invCount S T else 0

lemma wedge_coeff (x y : Finset (Fin n) → k) (U : Finset (Fin n)) :
    wedge x y U = ∑ S, ∑ T, coeff k S T U * x S * y T := by
  simp [wedge, coeff, ite_mul, apply_ite (· * _) _ _ _, zero_mul]

lemma wedge_basis (S T U : Finset (Fin n)) :
    wedge (basis k S) (basis k T) U = coeff k S T U := by
  simp [wedge_coeff, basis, mul_ite, ite_mul]

lemma left_boundary (S T U : Finset (Fin n)) :
    wedge (boundary (basis k S)) (basis k T) U =
      ∑ a ∈ S, (-1 : k) ^ pos S a * coeff k (S.erase a) T U := by
  simp only [wedge_coeff, basis, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ,
    if_true, basis_boundary, mul_sum]
  rw [sum_comm]
  simp [mul_ite, mul_comm]

lemma right_boundary (S T U : Finset (Fin n)) :
    wedge (basis k S) (boundary (basis k T)) U =
      ∑ a ∈ T, (-1 : k) ^ pos T a * coeff k S (T.erase a) U := by
  rw [wedge_coeff, sum_comm]
  simp only [basis, mul_ite, ite_mul, mul_one, zero_mul, mul_zero,
    sum_ite_eq', mem_univ, if_true]
  simp only [basis_boundary, mul_sum]
  rw [sum_comm]
  simp [mul_ite, mul_comm]

lemma deriv (S T : Finset (Fin n)) :
    boundary (wedge (basis k S) (basis k T)) =
      wedge (boundary (basis k S)) (basis k T) +
        (-1 : k) ^ S.card • wedge (basis k S) (boundary (basis k T)) := by
  ext U
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, left_boundary, right_boundary, mul_sum]
  by_cases h : Disjoint S T
  · have hw : wedge (basis k S) (basis k T) = fun V =>
        (-1 : k) ^ invCount S T * basis k (S ∪ T) V := by
      ext V
      simp [wedge_basis, coeff, h, basis, eq_comm, mul_ite]
    have hb : boundary (wedge (basis k S) (basis k T)) U =
        (-1 : k) ^ invCount S T * boundary (basis k (S ∪ T)) U := by
      rw [hw]
      simp only [boundary, mul_sum]
      apply sum_congr rfl
      intro a _
      ring
    rw [hb, basis_boundary, mul_sum, sum_union h]
    congr 1
    · apply sum_congr rfl
      intro a ha
      have hat := disjoint_left.mp h ha
      have hd := h.mono_left (erase_subset a S)
      have hi : invCount S T = invCount (S.erase a) T + pos T a := by
        simpa only [insert_erase ha] using inv_left (T := T) (notMem_erase a S)
      simp only [coeff, hd, true_and, erase_union_distrib, erase_eq_of_notMem hat,
        pos_union h, mul_ite, mul_zero, ← pow_add, eq_comm (a := U)]
      congr 1
      rw [hi, show invCount (S.erase a) T + pos T a + (pos S a + pos T a) =
          pos S a + invCount (S.erase a) T + 2 * pos T a by omega, sign_even]
    · apply sum_congr rfl
      intro a ha
      have has := disjoint_left.mp h.symm ha
      have hd := h.mono_right (erase_subset a T)
      have hi : invCount S T = invCount S (T.erase a) + above S a := by
        simpa only [insert_erase ha] using inv_right (S := S) (notMem_erase a T)
      simp only [coeff, hd, true_and, erase_union_distrib, erase_eq_of_notMem has,
        pos_union h, mul_ite, mul_zero, ← pow_add, eq_comm (a := U)]
      congr 1
      have hp := pos_above has
      rw [hi, show invCount S (T.erase a) + above S a + (pos S a + pos T a) =
          S.card + (pos T a + invCount S (T.erase a)) by omega]
  · obtain ⟨a, ha, hat⟩ : ∃ a, a ∈ S ∧ a ∈ T := by
      simpa only [disjoint_left, not_forall, exists_prop, not_not] using h
    have hw : wedge (basis k S) (basis k T) = 0 := by
      ext V
      simp [wedge_basis, coeff, h]
    rw [hw]
    simp only [boundary, Pi.zero_apply, mul_zero, sum_const_zero]
    rw [sum_eq_single_of_mem a ha, sum_eq_single_of_mem a hat]
    · have he : Disjoint (S.erase a) T ↔ Disjoint S (T.erase a) := disjoint_erase_comm
      by_cases hd : Disjoint (S.erase a) T
      · have hd' := he.mp hd
        have hi := inv_right (S := S.erase a) (notMem_erase a T)
        have hj := inv_left (T := T.erase a) (notMem_erase a S)
        rw [insert_erase hat] at hi
        rw [insert_erase ha] at hj
        have hp := pos_above (notMem_erase a S)
        have hc := card_insert_of_notMem (notMem_erase a S)
        rw [insert_erase ha] at hc
        simp only [coeff, hd, hd', true_and, erase_union_of_mem hat, union_erase_of_mem ha,
          mul_ite, mul_zero, ← pow_add]
        split
        · rw [hi, hj, pos_erase ha, pos_erase hat, hc,
            show (S.erase a).card + 1 + (pos (T.erase a) a + (invCount (S.erase a) (T.erase a) +
                pos (T.erase a) a)) =
              pos (S.erase a) a + (invCount (S.erase a) (T.erase a) + above (S.erase a) a) +
                2 * pos (T.erase a) a + 1 by omega, pow_succ, sign_even]
          ring
        · ring
      · simp [coeff, hd, ← he]
    · intro b _ hba
      have hn : ¬ Disjoint S (T.erase b) :=
        fun hd => disjoint_left.mp hd ha (mem_erase.mpr ⟨Ne.symm hba, hat⟩)
      simp [coeff, hn]
    · intro b _ hba
      have hn : ¬ Disjoint (S.erase b) T :=
        fun hd => disjoint_left.mp hd (mem_erase.mpr ⟨Ne.symm hba, ha⟩) hat
      simp [coeff, hn]

end OMA.P_mo_79443

theorem OMA.solution : type_of% @OMA.S_mo_79443.main := by
  intro k _ n x S T
  exact ⟨OMA.P_mo_79443.square_zero x, OMA.P_mo_79443.basis_boundary S,
    OMA.P_mo_79443.deriv S T⟩
