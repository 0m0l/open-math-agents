import OMAReductions.R_Erdos873_erdos_873_R3
import Mathlib

-- Step Erdos873.erdos_873.R3.H1: hypothesis H1 of reduction Erdos873.erdos_873.R3
-- Credit: @zepedroc
-- Every term satisfies i + 1 <= a i, and every term of a window is at most the window lcm L.
-- So L >= k, which settles X <= k. Otherwise a window with a i < X ^ delta starts below
-- ceil (X ^ delta) - 1, and any other counted window is a core window: the shorter lcm divides L,
-- and a i * a (i + 1) = gcd * lcm with gcd at most the gap and lcm at most L < X.
-- The bounds for the terms and for shorter windows follow the merged proof of
-- Erdos873.erdos_873.R1.H1 (credit @Oceanswave).

open scoped Classical

theorem OMA.solution : OMA.R_Erdos873_erdos_873_R3.H1 := by
  intro a k₀ k X δ ha0 hmono hk₀ hk2 hX
  have ha_ge : ∀ t : ℕ, t + 1 ≤ a t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
      have : a t < a (t + 1) := hmono (Nat.lt_succ_self t)
      omega
  have ha_pos : ∀ t : ℕ, 0 < a t := fun t => by have := ha_ge t; omega
  have hpos : ∀ r i : ℕ, 0 < (Finset.range r).lcm (fun m => a (i + m)) := by
    intro r i
    apply Nat.pos_of_ne_zero
    rw [Finset.lcm_ne_zero_iff]
    intro j _
    exact (ha_pos (i + j)).ne'
  have hterm : ∀ i m : ℕ, m < k → a (i + m) ∣ (Finset.range k).lcm (fun m => a (i + m)) :=
    fun i m hm => Finset.dvd_lcm (f := fun m => a (i + m)) (Finset.mem_range.mpr hm)
  constructor
  · intro hXk
    have hemp : {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro i hi
      have hi' : (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X := hi
      have h1 := Nat.le_of_dvd (hpos k i) (hterm i (k - 1) (by omega))
      have h2 := ha_ge (i + (k - 1))
      have h3 : k ≤ (Finset.range k).lcm (fun m => a (i + m)) := by omega
      have h4 : (k : ℝ) ≤ (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) := by
        exact_mod_cast h3
      linarith
    unfold Erdos873.F
    rw [hemp, Set.encard_empty]
  · set core : Finset ℕ := (Finset.range ⌈X⌉₊).filter (fun i =>
        (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
        ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ)) with hcore
    have hsub : {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X} ⊆
        ((Finset.range (⌈X ^ δ⌉₊ - 1) ∪ core : Finset ℕ) : Set ℕ) := by
      intro i hi
      have hL : (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X := hi
      rw [Finset.mem_coe, Finset.mem_union]
      by_cases hsmall : (a i : ℝ) < X ^ δ
      · left
        have h1 : a i < ⌈X ^ δ⌉₊ := Nat.lt_ceil.mpr hsmall
        have h2 := ha_ge i
        exact Finset.mem_range.mpr (by omega)
      · right
        have hd0 : a i ∣ (Finset.range k).lcm (fun m => a (i + m)) := by
          simpa using hterm i 0 (by omega)
        have hd1 : a (i + 1) ∣ (Finset.range k).lcm (fun m => a (i + m)) :=
          hterm i 1 (by omega)
        have hlt : a i < a (i + 1) := hmono (Nat.lt_succ_self i)
        have hiX : i < ⌈X⌉₊ := by
          have h1 : a i < ⌈X⌉₊ := Nat.lt_ceil.mpr
            (lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (hpos k i) hd0) hL)
          have h2 := ha_ge i
          omega
        have hshort : (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X := by
          have hd : (Finset.range k₀).lcm (fun m => a (i + m)) ∣
              (Finset.range k).lcm (fun m => a (i + m)) :=
            Finset.lcm_dvd fun j hj =>
              hterm i j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk₀)
          exact lt_of_le_of_lt (by exact_mod_cast Nat.le_of_dvd (hpos k i) hd) hL
        have hgap : 0 < a (i + 1) - a i := by omega
        have hg : Nat.gcd (a i) (a (i + 1)) ≤ a (i + 1) - a i :=
          Nat.le_of_dvd hgap (Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        have hl : ((Nat.lcm (a i) (a (i + 1)) : ℕ) : ℝ) < X :=
          lt_of_le_of_lt
            (by exact_mod_cast Nat.le_of_dvd (hpos k i) (Nat.lcm_dvd hd0 hd1)) hL
        have hprod : ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ) := by
          have hgR : ((Nat.gcd (a i) (a (i + 1)) : ℕ) : ℝ) ≤ ((a (i + 1) - a i : ℕ) : ℝ) := by
            exact_mod_cast hg
          have hgapR : (0 : ℝ) < ((a (i + 1) - a i : ℕ) : ℝ) := by exact_mod_cast hgap
          rw [← Nat.gcd_mul_lcm (a i) (a (i + 1)), Nat.cast_mul]
          calc ((Nat.gcd (a i) (a (i + 1)) : ℕ) : ℝ) * ((Nat.lcm (a i) (a (i + 1)) : ℕ) : ℝ)
              ≤ ((a (i + 1) - a i : ℕ) : ℝ) * ((Nat.lcm (a i) (a (i + 1)) : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right hgR (Nat.cast_nonneg _)
            _ < ((a (i + 1) - a i : ℕ) : ℝ) * X := mul_lt_mul_of_pos_left hl hgapR
            _ = X * ((a (i + 1) - a i : ℕ) : ℝ) := mul_comm _ _
        rw [hcore, Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr hiX, hshort, not_lt.mp hsmall, hprod⟩
    unfold Erdos873.F
    calc {i : ℕ | (((Finset.range k).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X}.encard
        ≤ ((Finset.range (⌈X ^ δ⌉₊ - 1) ∪ core : Finset ℕ) : Set ℕ).encard :=
          Set.encard_le_encard hsub
      _ = ((Finset.range (⌈X ^ δ⌉₊ - 1) ∪ core).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((⌈X ^ δ⌉₊ - 1 + core.card : ℕ) : ℕ∞) := by
          have h := Finset.card_union_le (Finset.range (⌈X ^ δ⌉₊ - 1)) core
          rw [Finset.card_range] at h
          exact_mod_cast h
