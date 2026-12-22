import OMAReductions.R_oeis_a022558_R1_H2_R1

/-!
Reduction of oeis-a022558.R1.H2.R1.H1.

Partition the avoiders by their last value. In each proper fiber, count the
low permutation and the trimmed permutation by the length of the low run.
-/

namespace OMA.R_oeis_a022558_R1_H2_R1_H1_R1

private lemma cast_card_equiv {α β : Type*} (e : α ≃ β) :
    (Nat.card α : ℤ) = (Nat.card β : ℤ) :=
  congrArg (fun m : ℕ => (m : ℤ)) (Nat.card_congr e)

private lemma cast_card_difference {α : Type*} [Finite α] {P Q R : α → Prop}
    (h : ∀ a, P a ∧ R a ↔ Q a) :
    (Nat.card {p : Subtype P // ¬ R p.val} : ℤ) =
      (Nat.card (Subtype P) : ℤ) - (Nat.card (Subtype Q) : ℤ) := by
  classical
  let e := (Equiv.subtypeSubtypeEquivSubtypeInter P R).trans (Equiv.subtypeEquivRight h)
  have hs := cast_card_equiv (Equiv.sumCompl (fun p : Subtype P => R p.val))
  rw [Nat.card_sum, Nat.cast_add, cast_card_equiv e] at hs
  rw [← hs, add_sub_cancel_left]

private lemma cast_card_last_fibers {α : Type*} [Finite α] {n : ℕ} (f : α → Fin (n + 1)) :
    (Nat.card α : ℤ) = (Nat.card {p // f p = Fin.last n} : ℤ) +
      ∑ k : Fin n, (Nat.card {p // f p = k.castSucc} : ℤ) := by
  rw [← cast_card_equiv (Equiv.sigmaFiberEquiv f), Nat.card_sigma, Nat.cast_sum,
    Fin.sum_univ_castSucc, add_comm]

/-- Deleting the final maximum preserves the required initial increase for `w ≤ n`.
At full length only the identity permutation contributes. -/
def H1 : Prop :=
  let widthClass (n w : ℕ) := {p : Equiv.Perm (Fin n) //
    OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
    OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧
    w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j}
  ∀ n w : ℕ, (Nat.card {p : widthClass (n + 1) w // p.val (Fin.last n) = Fin.last n} : ℤ) =
    if w = n + 1 then 1 else (Nat.card (widthClass n w) : ℤ)

/-- Read the low permutation on values below the last value `k` and let `l` be
its initial increasing run length. From the original permutation, remove the
first `j` entries that precede the first high value and the terminal `k - l`
low entries. Standardize what remains, including the final `k`. The inverse
uses the low permutation and `j` to restore the deleted entries and labels. -/
def H2 : Prop :=
  let inc {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) :=
    w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j
  let avoidsWith {n : ℕ} (p : Equiv.Perm (Fin n)) (P : Prop) :=
    OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
    OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧ P
  let widthClass (n w : ℕ) := {p : Equiv.Perm (Fin n) // avoidsWith p (inc p w)}
  let trimmed (l m w : ℕ) := {p : Equiv.Perm (Fin (l + 1 + m)) // avoidsWith p
    ((∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
    (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
    (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧ inc p w)}
  ∀ (n w : ℕ) (k : Fin n), Nonempty
    ({p : widthClass (n + 1) w // p.val (Fin.last n) = k.castSucc} ≃
      (Σ l : Fin (k.val + 1), {p : widthClass k.val l.val // ¬ inc p.val (l.val + 1)} ×
        (Σ j : Fin (l.val + 1), trimmed (l.val - j.val) (n - k.val) (w - j.val))))

theorem main : H1 → H2 → OMA.R_oeis_a022558_R1_H2_R1.H1 := by
  intro endpoint proper h u hh hu n w
  let inc {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ) :=
    w ≤ n ∧ ∀ i j : Fin n, i < j → j.val < w → p i < p j
  let avoidsWith {n : ℕ} (p : Equiv.Perm (Fin n)) (P : Prop) :=
    OMA.S_oeis_a022558.AvoidsPattern p ![2, 1, 4, 3] ∧
    OMA.S_oeis_a022558.AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧ P
  let widthClass (n w : ℕ) := {p : Equiv.Perm (Fin n) // avoidsWith p (inc p w)}
  let trimmed (l m w : ℕ) := {p : Equiv.Perm (Fin (l + 1 + m)) // avoidsWith p
    ((∀ i : Fin (l + 1 + m), i.val = l + m → (p i).val = l) ∧
    (∀ i j : Fin (l + 1 + m), i < j → (p i).val < l → (p j).val < l → p i < p j) ∧
    (0 < l → ∀ i : Fin (l + 1 + m), i.val = 0 → (p i).val ≠ 0) ∧ inc p w)}
  let exactRun (k l : ℕ) := {p : widthClass k l // ¬ inc p.val (l + 1)}
  let lastValue (p : widthClass (n + 1) w) := p.val (Fin.last n)
  let fiber (k : Fin (n + 1)) := {p // lastValue p = k}
  change ∀ n w, h n w = (Nat.card (widthClass n w) : ℤ) at hh
  change ∀ l m w, u l m w = (Nat.card (trimmed l m w) : ℤ) at hu
  have hexact (k l : ℕ) : (Nat.card (exactRun k l) : ℤ) =
      (Nat.card (widthClass k l) : ℤ) - (Nat.card (widthClass k (l + 1)) : ℤ) := by
    apply cast_card_difference (R := fun p => inc p (l + 1))
    intro p
    constructor
    · rintro ⟨⟨h2143, h415263, _⟩, hp⟩
      exact ⟨h2143, h415263, hp⟩
    · rintro ⟨h2143, h415263, hp⟩
      have hw := Nat.le_succ l
      exact ⟨⟨h2143, h415263, hw.trans hp.1,
        fun i j hij hj => hp.2 i j hij (lt_of_lt_of_le hj hw)⟩, hp⟩
  have hlast : (Nat.card (fiber (Fin.last n)) : ℤ) =
      if w = n + 1 then 1 else (Nat.card (widthClass n w) : ℤ) := endpoint n w
  have hproper (k : Fin n) : (Nat.card (fiber k.castSucc) : ℤ) = ∑ l : Fin (k.val + 1),
      (h k.val l.val - h k.val (l.val + 1)) *
        ∑ j : Fin (l.val + 1), u (l.val - j.val) (n - k.val) (w - j.val) := by
    have he : Nonempty (fiber k.castSucc ≃ (Σ l : Fin (k.val + 1), exactRun k.val l.val ×
        (Σ j : Fin (l.val + 1), trimmed (l.val - j.val) (n - k.val) (w - j.val)))) := proper n w k
    obtain ⟨e⟩ := he
    rw [cast_card_equiv e]
    simp only [Nat.card_sigma, Nat.card_prod, Nat.cast_sum, Nat.cast_mul, hexact, ← hh, ← hu]
  calc
    h (n + 1) w = (Nat.card (widthClass (n + 1) w) : ℤ) := hh _ _
    _ = (Nat.card (fiber (Fin.last n)) : ℤ) + ∑ k : Fin n, (Nat.card (fiber k.castSucc) : ℤ) :=
      cast_card_last_fibers lastValue
    _ = _ := by
      rw [hlast]
      simp only [← hh, Finset.sum_range, hproper]

end OMA.R_oeis_a022558_R1_H2_R1_H1_R1
