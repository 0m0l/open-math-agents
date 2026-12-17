import OMAStatements.S_arxiv_2306_17816

namespace OMA.S_arxiv_2306_17816

lemma qs_step (n : ℤ) : quarterSquare (n + 2) = quarterSquare n + n + 1 := by
  unfold quarterSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 by ring]
  omega

lemma hs_step (n : ℤ) : halfSquare (n + 2) = halfSquare n + 2 * n + 2 := by
  unfold halfSquare
  rw [show (n + 2) ^ 2 = n ^ 2 + 4 * n + 4 by ring]
  omega

lemma hs_qs (n : ℤ) : 2 * quarterSquare n ≤ halfSquare n := by
  unfold quarterSquare halfSquare
  omega

lemma step (T S : Support) (H : SkeinSupports T S) (m : ℕ) (hm : 0 < m)
    (ih : ∀ i < m, ∀ h q : ℤ, (T m i h q → tRegion m i h q) ∧ (S m i h q → sRegion m i h q)) :
    ∀ i < m + 2, ∀ h q : ℤ,
      (T (m + 2) i h q → tRegion (m + 2) i h q) ∧ (S (m + 2) i h q → sRegion (m + 2) i h q) := by
  have hq2 := hs_qs ((m : ℤ) + 2)
  have hT : ∀ i, i < m + 2 → ∀ h q : ℤ, T (m + 2) i h q → tRegion (m + 2) i h q := by
    intro i
    induction i with
    | zero =>
      intro _ h q hT
      have := (ih (m - 1) (by omega) h q).2 (H.tZero m h q hm hT)
      simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, qs_step, hs_step] at *
      omega
    | succ i ihi =>
      intro hi h q hT
      rcases H.tStep m i h q hm (by omega) hT with h1 | ⟨hlt, h2⟩ | ⟨heq, e, he, h3⟩
      · have := ihi (by omega) h (q - 1) h1
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
        omega
      · have := (ih i hlt _ _).1 h2
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
        omega
      · have := (ih (m - 1) (by omega) _ _).1 h3
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
        omega
  have hS : ∀ i, i < m + 2 → ∀ h q : ℤ, S (m + 2) i h q → sRegion (m + 2) i h q := by
    intro i
    induction i with
    | zero =>
      intro _ h q hS
      have := hT (m + 1) (by omega) h q (H.sZero (m + 1) h q hS)
      simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
      omega
    | succ i ihi =>
      intro hi h q hS
      rcases H.sStep m i h q hm (by omega) hS with h1 | ⟨hlt, h2⟩ | ⟨heq, e, he, h3⟩
      · have := ihi (by omega) h (q - 1) h1
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
        omega
      · have := (ih (i - 1) (by omega) _ _).2 h2
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, qs_step, hs_step] at *
        omega
      · have := (ih 0 (by omega) _ _).2 h3
        simp only [tRegion, sRegion, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero,
          qs_step, hs_step] at *
        omega
  intro i hi h q
  exact ⟨hT i hi h q, hS i hi h q⟩

end OMA.S_arxiv_2306_17816

open OMA.S_arxiv_2306_17816 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_17816.main := by
  intro T S H n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => intro i hi; omega
  | 1 =>
    intro i hi h q
    obtain rfl : i = 0 := by omega
    constructor
    · intro hT
      obtain ⟨rfl, hq⟩ := H.tOne h q hT
      simp only [tRegion, quarterSquare, halfSquare]; norm_num; omega
    · intro hS
      obtain ⟨rfl, hq⟩ := H.sOne h q hS
      simp only [sRegion, quarterSquare, halfSquare]; norm_num; omega
  | 2 =>
    have hT1 : ∀ h q, T 2 1 h q → tRegion 2 1 h q := by
      intro h q hT
      have := H.tTwoOne h q hT
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      simp only [tRegion, quarterSquare, halfSquare]; norm_num
      omega
    intro i hi h q
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · constructor
      · intro hT
        obtain ⟨rfl, hq⟩ := H.tTwoZero h q hT
        simp only [tRegion, quarterSquare, halfSquare]; norm_num; omega
      · intro hS
        have := hT1 h q (H.sZero 1 h q hS)
        simp only [tRegion, sRegion, quarterSquare, halfSquare] at *; norm_num at *; omega
    · refine ⟨hT1 h q, ?_⟩
      intro hS
      have := H.sTwoOne h q hS
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
      simp only [sRegion, quarterSquare, halfSquare]; norm_num
      omega
  | k + 3 =>
    exact step T S H (k + 1) (by omega) (ih (k + 1) (by omega))
