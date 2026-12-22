import OMAStatements.S_mo_458525

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_458525
open scoped BigOperators

namespace OMA.R_mo_458525_R2

/-- Lower bounds from a rim dissection with an apex. The auxiliary count F
requires every region to have a rim side other than the rooted side. -/
def H1 : Prop :=
  let F := fun n r : ℕ =>
    (∑ b ∈ Finset.Icc 1 (min r (n+1-r)), r.choose b * (n-r).choose (b-1) *
      (∑ i ∈ Finset.range (r-b+1), (r-b).choose i * (n-1+2*b+i).choose (b-1))) / r
  ∀ n m : ℕ, 1 ≤ m → m ≤ n →
    HasGraphInjection
      (Fin (max 1 (max
        (( (n-1).choose (m-1) * (n+m).choose (m-1) / m +
          ∑ r ∈ (Finset.Icc (m+1) n).filter (fun r => 2*r < n+m),
            F n r * r.choose m) / (2*(n+2)))
        ((∑ r ∈ Finset.Icc (m+1) n, F n r * r.choose m) / (2*(n+2)*(n+3))))))
      (n+3) (fun e => e = 2*n+3+m)

/-- Ballot and Catalan codes together with the two numerical comparisons. -/
def H2 : Prop :=
  let B := fun n m : ℕ => m * (2*n-m).choose n / (2*n-m)
  let C := fun k : ℕ => (2*k).choose k / (k+1)
  let F := fun n r : ℕ =>
    (∑ b ∈ Finset.Icc 1 (min r (n+1-r)), r.choose b * (n-r).choose (b-1) *
      (∑ i ∈ Finset.range (r-b+1), (r-b).choose i * (n-1+2*b+i).choose (b-1))) / r
  (∀ n m : ℕ, 1 ≤ n →
    Nonempty ({p : DyckWord // p.semilength = n ∧ returnCount p = m} ↪ Fin (B n m))) ∧
  (∀ k : ℕ, Nonempty ({p : DyckWord // p.semilength = k} ↪ Fin (C k))) ∧
  (∀ n m : ℕ, 10 ≤ n → 1 ≤ m → m ≤ n → B n m ≤ max 1 (max
    (((n-1).choose (m-1) * (n+m).choose (m-1) / m +
      ∑ r ∈ (Finset.Icc (m+1) n).filter (fun r => 2*r < n+m),
        F n r * r.choose m) / (2*(n+2)))
    ((∑ r ∈ Finset.Icc (m+1) n, F n r * r.choose m) / (2*(n+2)*(n+3))))) ∧
  (∀ n : ℕ, 12 ≤ n → C (n-4) ≤
    (3*(n-3)).choose (n-3) / (2*(n-3)+1) / (12*(n-2)))

/-- Finite graph witnesses at the sizes where the uniform bounds are not used. -/
def H3 : Prop :=
  (∀ n m : ℕ, n < 10 → 1 ≤ m → m ≤ n →
    HasGraphInjection (Fin (m * (2*n-m).choose n / (2*n-m)))
      (n+3) (fun e => e = 2*n+3+m)) ∧
  (∀ n : ℕ, 4 ≤ n → n < 12 →
    HasGraphInjection (Fin ((2*(n-4)).choose (n-4) / (n-4+1)))
      n (fun e => e = 3*n-6))

/-- The bound from stacked triangulations: ternary trees, with the choice of
ordered outer face forgotten. -/
def H4 : Prop :=
  ∀ n : ℕ, 12 ≤ n →
    HasGraphInjection
      (Fin ((3*(n-3)).choose (n-3) / (2*(n-3)+1) / (12*(n-2))))
      n (fun e => e = 3*n-6)

private theorem pullback {A B : Type} {n : ℕ} {P : ℕ → Prop}
    (g : A ↪ B) (h : HasGraphInjection B n P) : HasGraphInjection A n P := by
  obtain ⟨f, hf, hi⟩ := h
  exact ⟨fun p => f (g p), fun p => hf (g p), fun p q hpq => g.injective (hi _ _ hpq)⟩

private theorem forget_returns
    (h : ∀ n m : ℕ, 1 ≤ n →
      HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
        (n + 3) (fun e => e = 2*n + 3 + m)) :
    ∀ n : ℕ, 4 ≤ n →
      HasGraphInjection {p : DyckWord // p.semilength = n - 3} n (fun _ => True) := by
  classical
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n-3, by omega⟩
  have hk : 1 ≤ k := by omega
  rw [Nat.add_sub_cancel]
  choose f hf hi using fun m => h k m hk
  refine ⟨fun p => f (returnCount p.val) ⟨p.val, p.property, rfl⟩, ?_, ?_⟩
  · intro p
    exact ⟨(hf _ _).1, (hf _ _).2.1, trivial⟩
  · intro p q hpq
    have he : (f (returnCount p.val) ⟨p.val, p.property, rfl⟩).edgeSet.ncard =
        (f (returnCount q.val) ⟨q.val, q.property, rfl⟩).edgeSet.ncard := by
      obtain ⟨e⟩ := hpq
      exact Set.ncard_congr' e.mapEdgeSet
    rw [(hf _ _).2.2, (hf _ _).2.2] at he
    have hr : returnCount p.val = returnCount q.val := by omega
    have aux (m l : ℕ) (hm : returnCount p.val = m) (hl : returnCount q.val = l)
        (hml : m = l)
        (hh : Nonempty ((f m ⟨p.val, p.property, hm⟩) ≃g
            (f l ⟨q.val, q.property, hl⟩))) : p = q := by
      cases hml
      apply Subtype.ext
      exact congrArg (fun z : {r : DyckWord // r.semilength = k ∧ returnCount r = m} => z.val)
        (hi m _ _ hh)
    exact aux _ _ rfl rfl hr hpq

 theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_458525.main := by
  intro h1 h2 h3 h4
  unfold H1 at h1
  unfold H2 at h2
  dsimp only at h1 h2
  obtain ⟨ballot, catalan, hnum, htri⟩ := h2
  have refined (n m : ℕ) (hn : 1 ≤ n) :
      HasGraphInjection {p : DyckWord // p.semilength = n ∧ returnCount p = m}
        (n + 3) (fun e => e = 2*n + 3 + m) := by
    obtain ⟨g⟩ := ballot n m hn
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · apply pullback g
      by_cases hs : n < 10
      · exact h3.1 n m hs hm.1 hm.2
      · have hle := hnum n m (by omega) hm.1 hm.2
        exact pullback (Fin.castLEEmb hle) (h1 n m hm.1 hm.2)
    · have hzero : m * (2*n-m).choose n / (2*n-m) = 0 := by
        by_cases hz : m = 0
        · simp [hz]
        · rw [Nat.choose_eq_zero_of_lt (show 2*n-m < n by omega)]
          simp
      have empty (p : {p : DyckWord // p.semilength = n ∧ returnCount p = m}) : False :=
        Fin.elim0 (Fin.cast hzero (g p))
      exact ⟨fun _ => ⊤, fun p => (empty p).elim, fun p => (empty p).elim⟩
  refine ⟨forget_returns refined, refined, ?_⟩
  intro n hn
  obtain ⟨g⟩ := catalan (n-4)
  apply pullback g
  by_cases hs : n < 12
  · exact h3.2 n hn hs
  · exact pullback (Fin.castLEEmb (htri n (by omega))) (h4 n (by omega))

end OMA.R_mo_458525_R2
