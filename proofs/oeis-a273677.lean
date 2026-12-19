import OMAStatements.S_oeis_a273677
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace CA273677
open OMA.S_oeis_a273677

def L (i j : ℤ) : ℕ := i.natAbs + j.natAbs

def pat (t : ℕ) (i j : ℤ) : Bool :=
  if t = 0 then decide (i = 0 ∧ j = 0)
  else if t = 1 then decide (1 < L i j)
  else if t = 2 then decide (¬ (L i j ≤ 2 ∧ 1 < L i j))
  else decide (¬ (L i j ≤ t ∧ (i + j + (t : ℤ)) % 2 = 0))

lemma L_nbr (i j : ℤ) : L (i + 1) j ≤ L i j + 1 ∧ L (i - 1) j ≤ L i j + 1 ∧
    L i (j + 1) ≤ L i j + 1 ∧ L i (j - 1) ≤ L i j + 1 ∧
    L i j ≤ L (i + 1) j + 1 ∧ L i j ≤ L (i - 1) j + 1 ∧
    L i j ≤ L i (j + 1) + 1 ∧ L i j ≤ L i (j - 1) + 1 := by
  unfold L; omega

lemma pat_far (t : ℕ) (i j : ℤ) (h : t < L i j) : pat t i j = if t = 0 then false else true := by
  unfold pat L at *; rcases t with _ | _ | _ | t <;> simp [decide_eq_false_iff_not, decide_eq_true_eq] <;> omega

lemma cell_far (t : ℕ) : ∀ i j : ℤ, t < L i j → cell 833 t i j = if t = 0 then false else true := by
  induction t with
  | zero => intro i j h; unfold cell L at *; simp; omega
  | succ t ih =>
    intro i j h
    have hb := L_nbr i j
    rw [cell]; dsimp only
    rw [ih i j (by omega), ih (i + 1) j (by omega), ih (i - 1) j (by omega),
      ih i (j + 1) (by omega), ih i (j - 1) (by omega)]
    rcases t with _ | t <;> (simp; try decide)

lemma step_small (t : ℕ) (ht : t < 3) (ih : ∀ i j, cell 833 t i j = pat t i j) :
    ∀ i j, cell 833 (t + 1) i j = pat (t + 1) i j := by
  intro i j
  by_cases hw : t + 1 < L i j
  · rw [cell_far (t + 1) i j hw, pat_far (t + 1) i j hw]
  · have hL : i.natAbs ≤ 3 ∧ j.natAbs ≤ 3 := by unfold L at hw; omega
    have hr : ∀ a b : Fin 7,
        (833 : ℕ).testBit ((pat t ((a.1 : ℤ) - 3) ((b.1 : ℤ) - 3)).toNat + 2 * (
          (pat t ((a.1 : ℤ) - 3 + 1) ((b.1 : ℤ) - 3)).toNat +
          (pat t ((a.1 : ℤ) - 3 - 1) ((b.1 : ℤ) - 3)).toNat +
          (pat t ((a.1 : ℤ) - 3) ((b.1 : ℤ) - 3 + 1)).toNat +
          (pat t ((a.1 : ℤ) - 3) ((b.1 : ℤ) - 3 - 1)).toNat)) =
        pat (t + 1) ((a.1 : ℤ) - 3) ((b.1 : ℤ) - 3) := by
      interval_cases t <;> decide +kernel
    have hcell := hr ⟨(i + 3).toNat, by omega⟩ ⟨(j + 3).toNat, by omega⟩
    have ei : ((⟨(i + 3).toNat, by omega⟩ : Fin 7).1 : ℤ) - 3 = i := by simp; omega
    have ej : ((⟨(j + 3).toNat, by omega⟩ : Fin 7).1 : ℤ) - 3 = j := by simp; omega
    rw [ei, ej] at hcell
    rw [cell]; dsimp only
    rw [ih, ih, ih, ih, ih, hcell]

lemma L_pred {i j : ℤ} (h : 1 ≤ L i j) :
    L (i + 1) j ≤ L i j - 1 ∨ L (i - 1) j ≤ L i j - 1 ∨
    L i (j + 1) ≤ L i j - 1 ∨ L i (j - 1) ≤ L i j - 1 := by
  unfold L at *; omega

lemma bits_false : ∀ s < 4, (833 : ℕ).testBit (1 + 2 * s) = false := by decide
lemma bits_full (c : Bool) : (833 : ℕ).testBit (c.toNat + 2 * 4) = true := by cases c <;> decide
lemma lt4_of_false {a b c d : Bool} (h : a = false ∨ b = false ∨ c = false ∨ d = false) :
    a.toNat + b.toNat + c.toNat + d.toNat < 4 := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

lemma step_ge3 {t : ℕ} (ht : 3 ≤ t) (ih : ∀ i j, cell 833 t i j = pat t i j) :
    ∀ i j, cell 833 (t + 1) i j = pat (t + 1) i j := by
  intro i j
  rw [cell]; dsimp only
  rw [ih, ih, ih, ih, ih]
  have hts : ((t + 1 : ℕ) : ℤ) = (t : ℤ) + 1 := Int.natCast_succ t
  have hp : ∀ u v, pat t u v = decide (¬ (L u v ≤ t ∧ (u + v + (t : ℤ)) % 2 = 0)) := fun u v => by
    unfold pat; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hp1 : pat (t + 1) i j = decide (¬ (L i j ≤ t + 1 ∧ (i + j + (t : ℤ) + 1) % 2 = 0)) := by
    unfold pat; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), hts, ← Int.add_assoc]
  rw [hp, hp, hp, hp, hp, hp1]
  by_cases hpar : (i + j + (t : ℤ) + 1) % 2 = 0
  · have hc : decide (¬ (L i j ≤ t ∧ (i + j + (t : ℤ)) % 2 = 0)) = true := by
      simp [show (i + j + (t : ℤ)) % 2 ≠ 0 by omega]
    rw [hc, Bool.toNat_true]
    by_cases hL : L i j ≤ t + 1
    · have hf : ∀ u v, L u v ≤ t → (u + v + (t : ℤ)) % 2 = 0 →
          decide (¬ (L u v ≤ t ∧ (u + v + (t : ℤ)) % 2 = 0)) = false := fun u v hl hp => by simp [hl, hp]
      have hsub := lt4_of_false (a := decide (¬ (L (i + 1) j ≤ t ∧ (i + 1 + j + (t : ℤ)) % 2 = 0)))
          (b := decide (¬ (L (i - 1) j ≤ t ∧ (i - 1 + j + (t : ℤ)) % 2 = 0)))
          (c := decide (¬ (L i (j + 1) ≤ t ∧ (i + (j + 1) + (t : ℤ)) % 2 = 0)))
          (d := decide (¬ (L i (j - 1) ≤ t ∧ (i + (j - 1) + (t : ℤ)) % 2 = 0))) <| by
        rcases Nat.eq_zero_or_pos (L i j) with h0 | hpos
        · have hb := (L_nbr i j).1; exact Or.inl (hf (i + 1) j (by omega) (by omega))
        · rcases L_pred hpos with hn | hn | hn | hn
          · exact Or.inl (hf (i + 1) j (by omega) (by omega))
          · exact Or.inr (Or.inl (hf (i - 1) j (by omega) (by omega)))
          · exact Or.inr (Or.inr (Or.inl (hf i (j + 1) (by omega) (by omega))))
          · exact Or.inr (Or.inr (Or.inr (hf i (j - 1) (by omega) (by omega))))
      rw [bits_false _ hsub]; simp [hL, hpar]
    · have hnbr : ∀ u v, t < L u v → decide (¬ (L u v ≤ t ∧ (u + v + (t : ℤ)) % 2 = 0)) = true :=
        fun u v huv => by simp [show ¬ L u v ≤ t by omega]
      have bL := L_nbr i j
      rw [hnbr (i + 1) j (by omega), hnbr (i - 1) j (by omega), hnbr i (j + 1) (by omega), hnbr i (j - 1) (by omega)]
      simp [hL, show (833 : ℕ).testBit (1 + 2 * (1 + 1 + 1 + 1)) = true by decide]
  · have hnbr : ∀ u v, (u + v + (t : ℤ)) % 2 ≠ 0 →
        decide (¬ (L u v ≤ t ∧ (u + v + (t : ℤ)) % 2 = 0)) = true :=
      fun u v huv => by simp [huv]
    rw [hnbr (i + 1) j (by omega), hnbr (i - 1) j (by omega), hnbr i (j + 1) (by omega), hnbr i (j - 1) (by omega)]
    rw [Bool.toNat_true, show 1 + 1 + 1 + 1 = 4 by rfl, bits_full]; simp [hpar]

lemma cell_eq (t : ℕ) : ∀ i j, cell 833 t i j = pat t i j := by
  induction t with
  | zero => intro i j; rfl
  | succ t ih =>
    by_cases ht : t < 3
    · exact step_small t ht ih
    · exact step_ge3 (by omega) ih

lemma diamond_card (t : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p : ℕ × ℕ, p ∈ S ↔ p.1 < 2 * t + 1 ∧ p.2 < 2 * t + 1 ∧
      L ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) ≤ t ∧ (((p.1 : ℤ) - t) + ((p.2 : ℤ) - t) + t) % 2 = 0) :
    S.card = (t + 1) ^ 2 := by
  have hc : ((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).card = (t + 1) ^ 2 := by simp [sq]
  rw [← hc]
  refine Finset.card_bij' (fun p _ => ((p.1 + p.2 - t) / 2, (p.1 + t - p.2) / 2))
    (fun q _ => (q.1 + q.2, q.1 + t - q.2)) ?_ ?_ ?_ ?_
  · intro p hp; have h := (hS p).1 hp; unfold L at h; simp only [Finset.mem_product, Finset.mem_range]; omega
  · intro q hq; simp only [Finset.mem_product, Finset.mem_range] at hq
    apply (hS _).2; unfold L; omega
  · intro p hp; have h := (hS p).1 hp; unfold L at h; ext <;> simp <;> omega
  · intro q hq; simp only [Finset.mem_product, Finset.mem_range] at hq; ext <;> simp <;> omega

lemma oc_big (t : ℕ) (ht : 3 ≤ t) :
    (onCount 833 t : ℤ) = (2 * (t : ℤ) + 1) ^ 2 - ((t : ℤ) + 1) ^ 2 := by
  have h1 : onCount 833 t + (((Finset.range (2 * t + 1)) ×ˢ (Finset.range (2 * t + 1))).filter
      fun p => cell 833 t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) = false).card = (2 * t + 1) ^ 2 := by
    unfold onCount
    rw [Finset.card_filter, Finset.sum_product, ← Finset.sum_add_distrib]
    trans ∑ i ∈ Finset.range (2 * t + 1), ∑ j ∈ Finset.range (2 * t + 1), 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases cell 833 t ((i : ℤ) - t) ((j : ℤ) - t) <;> simp
    · simp [sq]
  have h2 : (((Finset.range (2 * t + 1)) ×ˢ (Finset.range (2 * t + 1))).filter
      fun p => cell 833 t ((p.1 : ℤ) - t) ((p.2 : ℤ) - t) = false).card = (t + 1) ^ 2 :=
    diamond_card t _ fun p => by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, cell_eq, pat,
        show t ≠ 0 by omega, show t ≠ 1 by omega, show t ≠ 2 by omega, ↓reduceIte, decide_not,
        Bool.not_eq_false', decide_eq_true_eq]
      tauto
  have h3 : (onCount 833 t : ℤ) + ((t : ℤ) + 1) ^ 2 = (2 * (t : ℤ) + 1) ^ 2 := by
    exact_mod_cast (h2 ▸ h1)
  linarith

lemma oc_lt3 : onCount 833 0 = 1 ∧ onCount 833 1 = 4 ∧ onCount 833 2 = 17 := by
  unfold onCount; simp only [cell_eq]; decide

lemma a_small : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 22 ∧ a 3 = 55 ∧ a 4 = 111 ∧ a 5 = 196 := by
  have h012 := oc_lt3
  have h3 : (onCount 833 3 : ℤ) = 33 := by rw [oc_big 3 (by decide)]; norm_num
  have h4 : (onCount 833 4 : ℤ) = 56 := by rw [oc_big 4 (by decide)]; norm_num
  have h5 : (onCount 833 5 : ℤ) = 85 := by rw [oc_big 5 (by decide)]; norm_num
  have ha0 : a 0 = (onCount 833 0 : ℤ) := by unfold a; simp
  have ha_succ : ∀ n, a (n + 1) = a n + (onCount 833 (n + 1) : ℤ) := fun n => by
    unfold a; rw [Finset.sum_range_succ]
  have ha1 : a 1 = a 0 + (onCount 833 1 : ℤ) := ha_succ 0
  have ha2 : a 2 = a 1 + (onCount 833 2 : ℤ) := ha_succ 1
  have ha3 : a 3 = a 2 + (onCount 833 3 : ℤ) := ha_succ 2
  have ha4 : a 4 = a 3 + (onCount 833 4 : ℤ) := ha_succ 3
  have ha5 : a 5 = a 4 + (onCount 833 5 : ℤ) := ha_succ 4
  omega

lemma a_closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (2 * (n : ℚ) ^ 3 + 5 * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 2) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [a_small.2.2.1]
  | succ k hk ih =>
    have e : (a (k + 1) : ℚ) = (a k : ℚ) + (onCount 833 (k + 1) : ℚ) := by
      unfold a; rw [Finset.sum_range_succ]; push_cast; ring
    have hoc : (onCount 833 (k + 1) : ℚ) = (2 * ((k : ℚ) + 1) + 1) ^ 2 - (((k : ℚ) + 1) + 1) ^ 2 := by
      have := oc_big (k + 1) (by omega); exact_mod_cast this
    rw [e, ih, hoc]; push_cast; ring

end CA273677

open OMA.S_oeis_a273677 CA273677 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273677.main := by
  refine ⟨a_closed, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by rfl, show m + 6 - 2 = m + 4 by rfl,
      show m + 6 - 3 = m + 3 by rfl, show m + 6 - 4 = m + 2 by rfl,
      a_closed (m + 6) (by omega), a_closed (m + 5) (by omega),
      a_closed (m + 4) (by omega), a_closed (m + 3) (by omega),
      a_closed (m + 2) (by omega)]
    push_cast; ring
  · have hD : ((1 - X : PowerSeries ℚ) ^ 4) =
        C 1 * X ^ 0 + C (-4) * X ^ 1 + C 6 * X ^ 2 + C (-4) * X ^ 3 + C 1 * X ^ 4 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    have hN : (1 + X + 8 * X ^ 2 - 7 * X ^ 3 + 4 * X ^ 4 - X ^ 5 : PowerSeries ℚ) =
        C 1 * X ^ 0 + C 1 * X ^ 1 + C 8 * X ^ 2 + C (-7) * X ^ 3 + C 4 * X ^ 4 + C (-1) * X ^ 5 := by
      simp only [map_one, map_ofNat, map_neg]; ring
    rw [hD, hN]; ext n
    have hshift : ∀ (c : ℚ) (k : ℕ), coeff n (mk (fun n => (a n : ℚ)) * (C c * X ^ k)) =
        if k ≤ n then c * (a (n - k) : ℚ) else 0 := fun c k => by
      rw [← mul_assoc, mul_comm (mk _), mul_assoc, coeff_C_mul, coeff_mul_X_pow']; split_ifs <;> simp [coeff_mk]
    simp only [mul_add, map_add, hshift, coeff_C_mul_X_pow]
    have hsmall := a_small
    rcases Nat.lt_or_ge n 6 with h | h
    · interval_cases n <;> norm_num [hsmall]
    · simp only [show 0 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
        show 4 ≤ n by omega, show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega,
        show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, ↓reduceIte, Nat.sub_zero]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      rw [show m + 6 - 1 = m + 5 by rfl, show m + 6 - 2 = m + 4 by rfl,
        show m + 6 - 3 = m + 3 by rfl, show m + 6 - 4 = m + 2 by rfl,
        a_closed (m + 6) (by omega), a_closed (m + 5) (by omega),
        a_closed (m + 4) (by omega), a_closed (m + 3) (by omega),
        a_closed (m + 2) (by omega)]
      push_cast; ring
