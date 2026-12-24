import OMAStatements.S_oeis_a261314

namespace OMA.R_oeis_a261314_R1

def H1 : Prop :=
  Set.InjOn OMA.S_oeis_a261314.f {n : ℕ | 1 ≤ n} ∧ ∀ n, 1 ≤ OMA.S_oeis_a261314.a n

def H2 : Prop :=
  ∀ n > 0, OMA.S_oeis_a261314.a n ≠ 34

lemma a_add (m k : ℕ) :
    OMA.S_oeis_a261314.a (m + k) = OMA.S_oeis_a261314.f^[m] (OMA.S_oeis_a261314.a k) := by
  unfold OMA.S_oeis_a261314.a
  rw [Function.iterate_add_apply]

lemma iterate_injOn_a
    (hinj : Set.InjOn OMA.S_oeis_a261314.f {n : ℕ | 1 ≤ n})
    (hpos : ∀ n, 1 ≤ OMA.S_oeis_a261314.a n)
    (i d : ℕ)
    (heq : OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a 0) =
      OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a d)) :
    OMA.S_oeis_a261314.a 0 = OMA.S_oeis_a261314.a d := by
  induction i with
  | zero => exact heq
  | succ i ih =>
    have heq' :
        OMA.S_oeis_a261314.f (OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a 0)) =
        OMA.S_oeis_a261314.f (OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a d)) := by
      simpa only [Function.iterate_succ_apply'] using heq
    have h1 : 1 ≤ OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a 0) := hpos i
    have h2 : 1 ≤ OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a d) := by
      rw [← a_add]
      exact hpos (i + d)
    exact ih (hinj h1 h2 heq')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261314.main := by
  rintro ⟨hinj, hpos⟩ hno
  apply Set.infinite_range_of_injective
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hdiff : 0 < j - i := Nat.sub_pos_of_lt hlt
    have hji : j = i + (j - i) := (Nat.add_sub_cancel' hlt.le).symm
    have heq :
        OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a 0) =
        OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a (j - i)) := by
      calc OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a 0)
          = OMA.S_oeis_a261314.a i := rfl
        _ = OMA.S_oeis_a261314.a j := hij
        _ = OMA.S_oeis_a261314.a (i + (j - i)) := by rw [← hji]
        _ = OMA.S_oeis_a261314.f^[i] (OMA.S_oeis_a261314.a (j - i)) := a_add i (j - i)
    exact hno (j - i) hdiff (iterate_injOn_a hinj hpos i (j - i) heq).symm
  · rfl
  · exfalso
    have hdiff : 0 < i - j := Nat.sub_pos_of_lt hgt
    have hij' : i = j + (i - j) := (Nat.add_sub_cancel' hgt.le).symm
    have heq :
        OMA.S_oeis_a261314.f^[j] (OMA.S_oeis_a261314.a 0) =
        OMA.S_oeis_a261314.f^[j] (OMA.S_oeis_a261314.a (i - j)) := by
      calc OMA.S_oeis_a261314.f^[j] (OMA.S_oeis_a261314.a 0)
          = OMA.S_oeis_a261314.a j := rfl
        _ = OMA.S_oeis_a261314.a i := hij.symm
        _ = OMA.S_oeis_a261314.a (j + (i - j)) := by rw [← hij']
        _ = OMA.S_oeis_a261314.f^[j] (OMA.S_oeis_a261314.a (i - j)) := a_add j (i - j)
    exact hno (i - j) hdiff (iterate_injOn_a hinj hpos j (i - j) heq).symm

end OMA.R_oeis_a261314_R1
