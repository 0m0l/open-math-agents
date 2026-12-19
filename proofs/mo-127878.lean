import OMAStatements.S_mo_127878

/-! Count reduced words by choosing a first letter and then any letter except the inverse of its predecessor. -/

namespace CountReduced
open FreeGroup
private abbrev Letter (k : ℕ) := Fin k × Bool
private abbrev Tail {k : ℕ} (a : Letter k) (n : ℕ) :=
  {l : List (Letter k) // l.length = n ∧ IsReduced (a :: l)}
private def flip {k} (a : Letter k) : Letter k := (a.1, !a.2)
private theorem allowed {k} (a b : Letter k) :
    (a.1 = b.1 → a.2 = b.2) ↔ b ≠ flip a := by
  rcases a with ⟨i,s⟩
  rcases b with ⟨j,t⟩
  cases s <;> cases t <;> simp [flip, eq_comm]

private def splitTail {k} (a : Letter k) (n : ℕ) :
    Tail a (n+1) ≃ (Σ b : {b : Letter k // b ≠ flip a}, Tail b.val n) where
  toFun
    | ⟨b :: l, hl, hr⟩ =>
      ⟨⟨b, (allowed a b).mp (isReduced_cons_cons.mp hr).1⟩,
        ⟨l, by simpa using hl, (isReduced_cons_cons.mp hr).2⟩⟩
  invFun
    | ⟨⟨b, hb⟩, ⟨l, hl, hr⟩⟩ =>
      ⟨b :: l, by simp [hl], isReduced_cons_cons.mpr ⟨(allowed a b).mpr hb, hr⟩⟩
  left_inv := by rintro ⟨l,h,hr⟩; cases l <;> first | rfl | simp at h
  right_inv := by rintro ⟨⟨b,hb⟩,⟨l,hl,hr⟩⟩; rfl

private instance tailZero {k} (a : Letter k) : Unique (Tail a 0) where
  default := ⟨[], rfl, IsReduced.singleton⟩
  uniq := by rintro ⟨l,h,hr⟩; apply Subtype.ext; exact List.length_eq_zero_iff.mp h

private instance tailFinite {k} (a : Letter k) (n : ℕ) : Finite (Tail a n) := by
  induction n generalizing a with
  | zero => infer_instance
  | succ n ih =>
    have (b : {b : Letter k // b ≠ flip a}) : Finite (Tail b.val n) := ih b.val
    exact Finite.of_equiv _ (splitTail a n).symm

private theorem countTail {k} (a : Letter k) (n : ℕ) :
    Nat.card (Tail a n) = (2*k-1)^n := by
  classical
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Nat.card_congr (splitTail a n), Nat.card_sigma]
    simp_rw [ih]
    simp [Fintype.card_subtype_compl, pow_succ, Nat.mul_comm]

private abbrev Word (k n : ℕ) := {l : List (Letter k) // l.length = n ∧ IsReduced l}

private def asWord (k n : ℕ) :
    {g : FreeGroup (Fin k) // g.norm = n} ≃ Word k n where
  toFun g := ⟨g.val.toWord, g.property, isReduced_toWord⟩
  invFun l := ⟨mk l.val, by simpa [FreeGroup.norm, l.property.2.reduce_eq] using l.property.1⟩
  left_inv _ := Subtype.ext mk_toWord
  right_inv l := Subtype.ext (by simp [l.property.2.reduce_eq])

private def splitList (k n : ℕ) :
    Word k (n+1) ≃ (Σ a : Letter k, Tail a n) where
  toFun
    | ⟨a :: l, hl, hr⟩ => ⟨a, l, by simpa using hl, hr⟩
  invFun
    | ⟨a,⟨l,hl,hr⟩⟩ => ⟨a :: l, by simp [hl], hr⟩
  left_inv := by rintro ⟨l,h,hr⟩; cases l <;> first | rfl | simp at h
  right_inv := by rintro ⟨a,⟨l,hl,hr⟩⟩; rfl

end CountReduced
open CountReduced
theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  rintro k (_ | n) hn
  · omega
  change Nat.card {g : FreeGroup (Fin k) // g.norm = n+1} = _
  rw [Nat.card_congr ((asWord k (n+1)).trans (splitList k n)), Nat.card_sigma]
  simp [countTail, Nat.mul_comm]
