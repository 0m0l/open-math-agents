import OMAStatements.S_mo_390539

-- Credit: @bigdegenenergy
namespace OMA.R_mo_390539_R2

open OMA.S_mo_390539 (IsColoring)
open scoped BigOperators

private lemma sum_split (n : ℕ) (u : Fin (n + 3) → ℕ) :
    (∑ i, u i) = (∑ i : Fin (n + 1), u i.castSucc.castSucc) +
      u (Fin.last (n + 1)).castSucc + u (Fin.last (n + 2)) := by
  conv_lhs => rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]

/-- Factorization through the sum on increasing tuples already fails at `N = 2*k`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℕ) → ℤ), 2 < k →
    (∃ g : ℕ → ℤ, ∀ a : Fin k → ℕ, StrictMono a → f a = g (∑ i, a i)) →
    ¬ IsColoring k (2 * k) f

/-- The remaining case: the function on increasing tuples does not factor through the sum. -/
def H2 : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℕ) → ℤ), 2 < k →
    (¬ ∃ g : ℕ → ℤ, ∀ a : Fin k → ℕ, StrictMono a → f a = g (∑ i, a i)) →
    ¬ (∀ N : ℕ, 0 < N → k ∣ N → IsColoring k N f)

lemma sum_case : H1 := by
  intro k f hk hfactor
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨g, hg⟩ := hfactor
  intro hc
  let a (i : Fin (n+3)) : ℕ := if i.val = n+2 then i.val+2 else i.val
  let b (i : Fin (n+3)) : ℕ := if n+1 ≤ i.val then i.val+1 else i.val
  have ha : StrictMono a := by
    intro i j hij
    have h : i.val < j.val := hij
    have hi := i.isLt
    have hj := j.isLt
    dsimp [a]
    split_ifs <;> omega
  have hb : StrictMono b := by
    intro i j hij
    have h : i.val < j.val := hij
    dsimp [b]
    split_ifs <;> omega
  have haN (i : Fin (n+3)) : a i < 2 * (n+3) := by
    have hi := i.isLt
    dsimp [a]
    split_ifs <;> omega
  have hbN (i : Fin (n+3)) : b i < 2 * (n+3) := by
    have hi := i.isLt
    dsimp [b]
    split_ifs <;> omega
  let p : Fin (n+3) := (Fin.last (n+1)).castSucc
  let q : Fin (n+3) := Fin.last (n+2)
  have hap : a p = n+1 := by
    change (if n+1 = n+2 then (n+1)+2 else n+1) = n+1
    rw [if_neg (by omega)]
  have hbp : b p = n+2 := by
    change (if n+1 ≤ n+1 then (n+1)+1 else n+1) = n+2
    rw [if_pos (Nat.le_refl _)]
  have haq : a q = n+4 := by
    change (if n+2 = n+2 then (n+2)+2 else n+2) = n+4
    rw [if_pos rfl]
  have hbq : b q = n+3 := by
    change (if n+1 ≤ n+2 then (n+2)+1 else n+2) = n+3
    rw [if_pos (by omega)]
  have hprefix : (∑ i : Fin (n+1), a i.castSucc.castSucc) =
      (∑ i : Fin (n+1), b i.castSucc.castSucc) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    change (if i.val = n+2 then i.val+2 else i.val) =
      (if n+1 ≤ i.val then i.val+1 else i.val)
    split_ifs <;> omega
  have hsum : (∑ i, a i) = ∑ i, b i := by
    rw [sum_split, sum_split, hprefix]
    change _ + a p + a q = _ + b p + b q
    rw [hap, haq, hbp, hbq]
    omega
  have hval : f a = f b := by rw [hg a ha, hg b hb, hsum]
  rcases hc a b ha hb haN hbN (by rw [hval]) with hab | hd
  · have he := congrFun hab p
    rw [hap, hbp] at he
    omega
  · let z : Fin (n+3) := ⟨0, by omega⟩
    have haz : a z = 0 := by
      change (if 0 = n+2 then 2 else 0) = 0
      rw [if_neg (by omega)]
    have hbz : b z = 0 := by
      change (if n+1 ≤ 0 then 1 else 0) = 0
      rw [if_neg (by omega)]
    exact Set.disjoint_left.mp hd (⟨z, haz⟩ : 0 ∈ Set.range a) (⟨z, hbz⟩ : 0 ∈ Set.range b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_390539.main := by
  intro h1 h2 k hk
  rintro ⟨f, hf⟩
  by_cases hs : ∃ g : ℕ → ℤ, ∀ a : Fin k → ℕ, StrictMono a → f a = g (∑ i, a i)
  · exact h1 k f hk hs (hf (2*k) (by omega) ⟨2, Nat.mul_comm 2 k⟩)
  · exact h2 k f hk hs hf

end OMA.R_mo_390539_R2
