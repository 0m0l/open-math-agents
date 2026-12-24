import OMAReductions.R_oeis_a354727_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a354727_R1.H1 := by
  have hsum : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.sum := by
    intro l
    induction l with
    | nil => intro x hx; simp at hx
    | cons y t ih =>
      intro x hx
      rw [List.sum_cons]
      rcases List.mem_cons.mp hx with h | h
      · omega
      · have := ih x h
        omega
  have hbound : ∀ L : List ℤ, ∃ B : ℕ, ∀ d ∈ L, d < (B : ℤ) := by
    intro L
    induction L with
    | nil => exact ⟨0, by simp⟩
    | cons d t ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B + d.toNat + 1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · have := Int.self_le_toNat d
        rw [h]
        omega
      · have := hB x h
        omega
  have hne : ∀ l : List ℕ, 2 ≤ l.headD 0 →
      ({m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.headD 0) ∧
        (m : ℤ) - (l.headD 0 : ℤ) ∉ OMA.S_oeis_a354727.diffs l} : Set ℕ).Nonempty := by
    intro l hh
    obtain ⟨B, hB⟩ := hbound (OMA.S_oeis_a354727.diffs l)
    revert hh
    generalize l.headD 0 = h
    intro hh
    refine ⟨h * (l.sum + B + 2), ?_⟩
    show 0 < h * (l.sum + B + 2) ∧ h * (l.sum + B + 2) ∉ l ∧
      1 < Nat.gcd (h * (l.sum + B + 2)) h ∧
      ((h * (l.sum + B + 2) : ℕ) : ℤ) - (h : ℤ) ∉ OMA.S_oeis_a354727.diffs l
    have hd : h ∣ h * (l.sum + B + 2) := dvd_mul_right _ _
    have hX : 2 * (l.sum + B + 2) ≤ h * (l.sum + B + 2) := by
      first
        | exact Nat.mul_le_mul_right _ hh
        | exact Nat.mul_le_mul_right hh
        | nlinarith
    have hY : 2 * (l.sum + B + 1) ≤ h * (l.sum + B + 1) := by
      first
        | exact Nat.mul_le_mul_right _ hh
        | exact Nat.mul_le_mul_right hh
        | nlinarith
    have hXY : h * (l.sum + B + 1) + h = h * (l.sum + B + 2) := by ring
    revert hd hX hY hXY
    generalize h * (l.sum + B + 2) = X
    generalize h * (l.sum + B + 1) = Y
    intro hd hX hY hXY
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro hm
      have := hsum l _ hm
      omega
    · rw [Nat.gcd_eq_right hd]
      omega
    · intro hmem
      have := hB _ hmem
      omega
  have hs : ∀ k : ℕ, OMA.S_oeis_a354727.terms (k + 1) = OMA.S_oeis_a354727.next (OMA.S_oeis_a354727.terms k) :: OMA.S_oeis_a354727.terms k :=
    fun k => rfl
  have hinv : ∀ k : ℕ, (∀ x ∈ OMA.S_oeis_a354727.terms k, 0 < x) ∧ 2 ≤ (OMA.S_oeis_a354727.terms k).headD 0 ∧
      1 ∈ OMA.S_oeis_a354727.terms k := by
    intro k
    induction k with
    | zero =>
      have h0 : OMA.S_oeis_a354727.terms 0 = [2, 1] := rfl
      rw [h0]
      exact ⟨by decide, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨hm1, hm2, -, -⟩ := Nat.sInf_mem (hne _ h2)
      rw [hs]
      unfold OMA.S_oeis_a354727.next
      refine ⟨?_, ?_, List.mem_cons_of_mem _ h3⟩
      · intro x hx
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]
          exact hm1
        · exact h1 x hx
      · show 2 ≤ sInf _
        by_contra hc
        have h1eq : sInf {m : ℕ | 0 < m ∧ m ∉ OMA.S_oeis_a354727.terms k ∧
            1 < Nat.gcd m ((OMA.S_oeis_a354727.terms k).headD 0) ∧
            (m : ℤ) - ((OMA.S_oeis_a354727.terms k).headD 0 : ℤ) ∉ OMA.S_oeis_a354727.diffs (OMA.S_oeis_a354727.terms k)} = 1 := by
          omega
        rw [h1eq] at hm2
        exact hm2 h3
  have hlen : ∀ k : ℕ, (OMA.S_oeis_a354727.terms k).length = k + 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hs, List.length_cons, ih]
  have hgetD : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ i, i < l.length → 0 < l.getD i 0 := by
    intro l
    induction l with
    | nil => intro _ i hi; simp at hi
    | cons y t ih =>
      intro hpos i hi
      cases i with
      | zero =>
        rw [List.getD_cons_zero]
        exact hpos y (by simp)
      | succ i =>
        rw [List.getD_cons_succ]
        exact ih (fun x hx => hpos x (by simp [hx])) i (by simp at hi; omega)
  intro n hn
  have hn' : 1 ≤ n := hn
  show 1 ≤ (if n = 0 then 0 else (OMA.S_oeis_a354727.terms n).reverse.getD (n - 1) 0)
  rw [if_neg (show n ≠ 0 by omega)]
  exact hgetD _ (fun x hx => (hinv n).1 x (List.mem_reverse.mp hx)) _
    (by rw [List.length_reverse, hlen]; omega)
