import OMAStatements.S_mo_345913
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Order.Filter.Finite

open Filter OMA.S_mo_345913

variable {I : Type 1} [LinearOrder I] [WellFoundedLT I]

private noncomputable def build (L : I → ℕ → I) (g : ℕ → ℕ) (b : I) : ℕ → ℕ :=
  wellFounded_lt.fix (C := fun _ : I => ℕ → ℕ) (fun x recFn n =>
    (Finset.range (n+1)).sup (fun i =>
      if h : L x i < x then min (recFn (L x i) h n + 1) (g n - i) else 0)) b

private theorem formula (L : I → ℕ → I) (g : ℕ → ℕ) (b : I) (n : ℕ) :
    build L g b n = (Finset.range (n+1)).sup (fun i =>
      if L b i < b then min (build L g (L b i) n + 1) (g n - i) else 0) := by
  rw [build, WellFounded.fix_eq]
  apply Finset.sup_congr rfl
  intro i _
  by_cases h : L b i < b
  · rw [dif_pos h, if_pos h]
    rfl
  · rw [dif_neg h, if_neg h]

theorem OMA.solution : type_of% @OMA.S_mo_345913.main := by
  intro I _ _ e he L hL g
  constructor
  · rintro ⟨F,hF,hg⟩ k
    have lower (j : ℕ) : ∀ᶠ n in atTop, j ≤ F (e j) n := by
      induction j with
      | zero => exact Eventually.of_forall (fun _ => Nat.zero_le _)
      | succ j ih =>
        filter_upwards [ih, hF _ _ (he (Nat.lt_succ_self j))] with n h1 h2
        exact Nat.succ_le_of_lt (h1.trans_lt h2)
    exact (lower k).mono fun n h => h.trans (hg _ n)
  · intro grows
    let F := build L g
    have spec (b : I) :
        (∀ k : ℕ, ∀ᶠ n in atTop, F b n + k ≤ g n) ∧
        (∀ a, a < b → ∀ᶠ n in atTop, F a n < F b n) := by
      induction b using WellFoundedLT.induction with
      | ind b ih =>
        constructor
        · intro k
          -- Large indices are already capped; only finitely many need induction.
          have early : ∀ᶠ n in atTop, ∀ i ∈ Finset.range k, L b i < b →
              F (L b i) n + (k+1) ≤ g n := by
            rw [eventually_all_finset]
            intro i _
            by_cases h : L b i < b
            · exact ((ih _ h).1 (k+1)).mono fun _ hn _ => hn
            · exact Eventually.of_forall fun _ hh => (h hh).elim
          filter_upwards [grows k, early] with n hk hn
          suffices F b n ≤ g n - k by omega
          rw [show F b n = _ from formula L g b n]
          apply Finset.sup_le
          intro i _
          split
          next h =>
            by_cases hi : i < k
            · have hsmall := hn i (Finset.mem_range.mpr hi) h
              apply min_le_of_left_le
              change F (L b i) n + 1 ≤ g n - k
              omega
            · exact min_le_of_right_le (Nat.sub_le_sub_left (by omega) _)
          next => exact Nat.zero_le _
        · intro a ha
          obtain ⟨i,hai,hi⟩ := hL b a ha
          have prev : ∀ᶠ n in atTop, F a n ≤ F (L b i) n := by
            rcases hai.eq_or_lt with rfl | h
            · exact Eventually.of_forall fun _ => le_rfl
            · exact ((ih _ hi).2 _ h).mono fun _ hn => hn.le
          filter_upwards [prev, (ih _ hi).1 (i+1), eventually_ge_atTop i] with n hp hr hn
          rw [show F b n = _ from formula L g b n]
          refine lt_of_lt_of_le ?_ (Finset.le_sup (b := i)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
          rw [if_pos hi]
          change F a n < min (F (L b i) n + 1) (g n - i)
          omega
    refine ⟨F, fun a b h => (spec b).2 a h, ?_⟩
    intro b n
    rw [show F b n = _ from formula L g b n]
    apply Finset.sup_le
    intro i _
    split
    · exact min_le_of_right_le (Nat.sub_le _ _)
    · exact Nat.zero_le _
