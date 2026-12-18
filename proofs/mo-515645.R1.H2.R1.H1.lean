-- Credit: @longvvy
import OMAReductions.R_mo_515645_R1_H2_R1
import Mathlib

open Finset

namespace Mo515645H1Proof

/-!
## Part 1: Finite classification of pairs `(n, k)` satisfying the H1 hypotheses
-/

private def stirlingRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := stirlingRow n
    let len := prev.length
    List.ofFn fun i : Fin (len + 1) =>
      if i.val = 0 then 0
      else
        let left := prev[i.val - 1]?.getD 0
        let cur := prev[i.val]?.getD 0
        left + i.val * cur

private lemma stirlingRow_length (n : ℕ) : (stirlingRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stirlingRow, ih]

private lemma stirlingRow_getElem? (n k : ℕ) :
    (stirlingRow n)[k]?.getD 0 = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [stirlingRow]
  | succ n ih =>
    simp only [stirlingRow]
    by_cases hk : k < (stirlingRow n).length + 1
    · rw [List.getElem?_eq_getElem (by simpa [List.length_ofFn] using hk)]
      simp only [Option.getD_some, List.getElem_ofFn]
      by_cases h0 : k = 0
      · subst h0; simp [Nat.stirlingSecond_succ_zero]
      · simp only [h0, ↓reduceIte, ih]
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        simp [Nat.stirlingSecond_succ_succ, add_comm]
    · rw [List.getElem?_eq_none (by simpa [List.length_ofFn] using Nat.le_of_not_lt hk)]
      simp only [Option.getD_none]
      have hgt : n + 1 < k := by
        rw [stirlingRow_length] at hk; omega
      exact (Nat.stirlingSecond_eq_zero_of_lt hgt).symm

private def pairCheck (n k : ℕ) : Bool :=
  let row := stirlingRow n
  decide (k < n) &&
  decide ((k + 1).factorial * row[k + 1]?.getD 0 ≤ k.factorial * row[k]?.getD 0) &&
  decide (11 * k + 2 < 8 * n)

private lemma pairCheck_iff (n k : ℕ) :
    pairCheck n k = true ↔
      k < n ∧ (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k ∧
      11 * k + 2 < 8 * n := by
  simp only [pairCheck, Bool.and_eq_true, decide_eq_true_eq, stirlingRow_getElem?, and_assoc]

private lemma classify_pairs_fin :
    ∀ n : Fin 35, ∀ k : Fin 35,
      pairCheck n.val k.val = true →
      (n.val = 21 ∧ k.val = 15) ∨ (n.val = 32 ∧ k.val = 23) := by
  decide

lemma classify_pairs (n k : ℕ) (hkn : k < n)
    (hst : (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k)
    (h11 : 11 * k + 2 < 8 * n) (hn : n ≤ 34) :
    (n = 21 ∧ k = 15) ∨ (n = 32 ∧ k = 23) := by
  have hchk : pairCheck n k = true := (pairCheck_iff n k).mpr ⟨hkn, hst, h11⟩
  exact classify_pairs_fin ⟨n, by omega⟩ ⟨k, by omega⟩ hchk

/-!
## Part 2: Elementary inverse-binomial and slack inequalities
-/

def invB (a b : ℕ) : ℚ := 1 / (Nat.choose (a + b) a : ℚ)

def slack (a b : ℕ) : ℚ := invB a b - ((1 : ℚ) / 2 - ((a : ℚ) + b - 2) / 6)

def psiInt (b : ℕ) : ℚ := 2 * slack 1 b

def psiEnd (b : ℕ) : ℚ := ((b : ℚ) - 1) / 6 + slack 1 b

lemma invB_comm (a b : ℕ) : invB a b = invB b a := by
  simp only [invB, add_comm a b, Nat.choose_symm_add]

lemma invB_pos (a b : ℕ) : 0 < invB a b := by
  unfold invB
  exact one_div_pos.mpr (by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b))

lemma invB_le_half {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : invB a b ≤ 1 / 2 := by
  unfold invB
  have hc : 2 ≤ Nat.choose (a + b) a := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb)
    have hsum : a'.succ + b'.succ = (a' + b' + 1).succ := by omega
    rw [hsum, Nat.choose_succ_succ]
    have p1 : 1 ≤ Nat.choose (a' + b' + 1) a' := Nat.choose_pos (by omega)
    have p2 : 1 ≤ Nat.choose (a' + b' + 1) a'.succ := Nat.choose_pos (by omega)
    omega
  have hc' : (2 : ℚ) ≤ (Nat.choose (a + b) a : ℚ) := by exact_mod_cast hc
  exact one_div_le_one_div_of_le (by norm_num) hc'

lemma invB_anti_right {a b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) : invB a b₂ ≤ invB a b₁ := by
  unfold invB
  have hc : Nat.choose (a + b₁) a ≤ Nat.choose (a + b₂) a :=
    Nat.choose_le_choose a (Nat.add_le_add_left hb a)
  exact one_div_le_one_div_of_le
    (by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b₁))
    (by exact_mod_cast hc)

lemma invB_anti_left {a₁ a₂ b : ℕ} (ha : a₁ ≤ a₂) : invB a₂ b ≤ invB a₁ b := by
  rw [invB_comm a₂ b, invB_comm a₁ b]
  exact invB_anti_right ha

lemma slack_nonneg {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ slack a b := by
  unfold slack invB
  have h := OMA.R_mo_515645_R1_H2_R1.inverse_binomial_drop a b ha hb
  linarith

-- Integer-cleared decidable helpers (instant in kernel!)
private lemma slack_superadd_int :
    ∀ a : Fin 11, ∀ b : Fin 11, 1 ≤ a.val → 1 ≤ b.val →
      let cab : ℤ := (Nat.choose (a.val + b.val) a.val : ℤ)
      let ca : ℤ := (a.val + 1 : ℤ)
      let cb : ℤ := (b.val + 1 : ℤ)
      6 * cab * cb + 6 * cab * ca + cab * ca * cb * (a.val + b.val - 6 : ℤ) ≤
        6 * ca * cb + cab * ca * cb * (a.val + b.val - 3 : ℤ) := by
  decide

lemma slack_superadd {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha10 : a ≤ 10) (hb10 : b ≤ 10) :
    slack 1 a + slack 1 b ≤ slack a b := by
  have hint := slack_superadd_int ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb
  have hq : (6 * (Nat.choose (a + b) a : ℚ) * (b + 1 : ℚ) +
      6 * (Nat.choose (a + b) a : ℚ) * (a + 1 : ℚ) +
      (Nat.choose (a + b) a : ℚ) * (a + 1 : ℚ) * (b + 1 : ℚ) * ((a : ℚ) + b - 6)) ≤
      6 * (a + 1 : ℚ) * (b + 1 : ℚ) +
      (Nat.choose (a + b) a : ℚ) * (a + 1 : ℚ) * (b + 1 : ℚ) * ((a : ℚ) + b - 3) := by
    exact_mod_cast hint
  have hcab : (0 : ℚ) < (Nat.choose (a + b) a : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have hca : (0 : ℚ) < (a : ℚ) + 1 := by positivity
  have hcb : (0 : ℚ) < (b : ℚ) + 1 := by positivity
  have h1a : (Nat.choose (1 + a) 1 : ℚ) = (a : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1b : (Nat.choose (1 + b) 1 : ℚ) = (b : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold slack invB
  rw [h1a, h1b]
  simp only [Nat.cast_one]
  have hden : (0 : ℚ) < 6 * (Nat.choose (a + b) a : ℚ) * ((a : ℚ) + 1) * ((b : ℚ) + 1) := by
    positivity
  rw [← sub_nonneg]
  have hrew : (1 / (Nat.choose (a + b) a : ℚ) - (1 / 2 - ((a : ℚ) + b - 2) / 6)) -
      ((1 / ((a : ℚ) + 1) - (1 / 2 - (1 + (a : ℚ) - 2) / 6)) +
       (1 / ((b : ℚ) + 1) - (1 / 2 - (1 + (b : ℚ) - 2) / 6))) =
      (6 * ((a : ℚ) + 1) * ((b : ℚ) + 1) +
        (Nat.choose (a + b) a : ℚ) * ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + b - 3) -
       (6 * (Nat.choose (a + b) a : ℚ) * ((b : ℚ) + 1) +
        6 * (Nat.choose (a + b) a : ℚ) * ((a : ℚ) + 1) +
        (Nat.choose (a + b) a : ℚ) * ((a : ℚ) + 1) * ((b : ℚ) + 1) * ((a : ℚ) + b - 6))) /
      (6 * (Nat.choose (a + b) a : ℚ) * ((a : ℚ) + 1) * ((b : ℚ) + 1)) := by
    field_simp [hcab.ne', hca.ne', hcb.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) hden.le

lemma slack_ge_one_left {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha10 : a ≤ 10) (hb10 : b ≤ 10) :
    slack 1 b ≤ slack a b := by
  have h1 := slack_superadd ha hb ha10 hb10
  have h2 := slack_nonneg (by omega : 0 < 1) (by omega : 0 < a)
  linarith

lemma slack_ge_one_right {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ha10 : a ≤ 10) (hb10 : b ≤ 10) :
    slack 1 a ≤ slack a b := by
  have h1 := slack_superadd ha hb ha10 hb10
  have h2 := slack_nonneg (by omega : 0 < 1) (by omega : 0 < b)
  linarith

lemma end_ge_slack {b : ℕ} (hb : 1 ≤ b) :
    slack 1 b ≤ ((b : ℚ) - 1) / 6 := by
  have h1b : (Nat.choose (1 + b) 1 : ℚ) = (b : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold slack invB
  rw [h1b]
  simp only [Nat.cast_one]
  have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
  have hpos : (0 : ℚ) < (b : ℚ) + 1 := by linarith
  rw [← sub_nonneg]
  have h3 : ((b : ℚ) - 1) / 6 - (1 / ((b : ℚ) + 1) - (1 / 2 - (1 + (b : ℚ) - 2) / 6)) =
      ((b : ℚ) - 1) / (2 * ((b : ℚ) + 1)) := by
    field_simp [hpos.ne']
    ring
  rw [h3]
  exact div_nonneg (by linarith) (by linarith)

private lemma side_diff_le_one_int :
    ∀ l : Fin 11, ∀ u : Fin 11, ∀ v : Fin 11,
      1 ≤ l.val → 1 ≤ u.val → 1 ≤ v.val → u.val + v.val ≤ 10 →
      (Nat.choose (l.val + u.val + v.val) l.val - Nat.choose (l.val + u.val) l.val) *
        (u.val + 1) * (u.val + v.val + 1) ≤
      v.val * Nat.choose (l.val + u.val) l.val * Nat.choose (l.val + u.val + v.val) l.val := by
  decide

lemma side_diff_le_one {l u v : ℕ} (hl : 1 ≤ l) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hl10 : l ≤ 10) (huv10 : u + v ≤ 10) :
    invB l u - invB l (u + v) ≤ invB 1 u - invB 1 (u + v) := by
  have hint := side_diff_le_one_int ⟨l, by omega⟩ ⟨u, by omega⟩ ⟨v, by omega⟩ hl hu hv huv10
  have hmono : Nat.choose (l + u) l ≤ Nat.choose (l + u + v) l :=
    Nat.choose_le_choose l (by omega)
  have hq : ((Nat.choose (l + u + v) l : ℚ) - (Nat.choose (l + u) l : ℚ)) *
      ((u : ℚ) + 1) * ((u : ℚ) + v + 1) ≤
      (v : ℚ) * (Nat.choose (l + u) l : ℚ) * (Nat.choose (l + u + v) l : ℚ) := by
    have hsub : ((Nat.choose (l + u + v) l - Nat.choose (l + u) l : ℕ) : ℚ) =
        (Nat.choose (l + u + v) l : ℚ) - (Nat.choose (l + u) l : ℚ) := Nat.cast_sub hmono
    rw [← hsub]
    exact_mod_cast hint
  have hc1 : (0 : ℚ) < (Nat.choose (l + u) l : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hc2 : (0 : ℚ) < (Nat.choose (l + u + v) l : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hu1 : (0 : ℚ) < (u : ℚ) + 1 := by positivity
  have huv1 : (0 : ℚ) < (u : ℚ) + v + 1 := by positivity
  have h1u : (Nat.choose (1 + u) 1 : ℚ) = (u : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1uv : (Nat.choose (1 + (u + v)) 1 : ℚ) = (u : ℚ) + v + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold invB
  rw [h1u, h1uv, show l + (u + v) = l + u + v by omega]
  rw [← sub_nonneg]
  have hrew : (1 / ((u : ℚ) + 1) - 1 / ((u : ℚ) + v + 1)) -
      (1 / (Nat.choose (l + u) l : ℚ) - 1 / (Nat.choose (l + u + v) l : ℚ)) =
      ((v : ℚ) * (Nat.choose (l + u) l : ℚ) * (Nat.choose (l + u + v) l : ℚ) -
       ((Nat.choose (l + u + v) l : ℚ) - (Nat.choose (l + u) l : ℚ)) *
         ((u : ℚ) + 1) * ((u : ℚ) + v + 1)) /
      (((u : ℚ) + 1) * ((u : ℚ) + v + 1) * (Nat.choose (l + u) l : ℚ) * (Nat.choose (l + u + v) l : ℚ)) := by
    field_simp [hu1.ne', huv1.ne', hc1.ne', hc2.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) (by positivity)

private lemma single_cut_inc_int :
    ∀ u : Fin 11, ∀ v : Fin 11,
      1 ≤ u.val → 1 ≤ v.val → u.val + v.val ≤ 10 →
      let cuv := Nat.choose (u.val + v.val) u.val
      6 * (u.val + 1) * (v.val + 1) * (u.val + v.val + 1) +
        6 * cuv * (v.val * (v.val + 1) + u.val * (u.val + 1)) ≤
      5 * cuv * (u.val + 1) * (v.val + 1) * (u.val + v.val + 1) := by
  decide

lemma single_cut_inc_le_five_sixths {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u + v ≤ 10) :
    invB u v + (invB 1 u - invB 1 (u + v)) + (invB 1 v - invB 1 (u + v)) ≤ 5 / 6 := by
  have hint := single_cut_inc_int ⟨u, by omega⟩ ⟨v, by omega⟩ hu hv huv
  have hq : 6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1) +
      6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1)) ≤
      5 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1) := by
    exact_mod_cast hint
  have hcuv : (0 : ℚ) < (Nat.choose (u + v) u : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right u v)
  have hu1 : (0 : ℚ) < (u : ℚ) + 1 := by positivity
  have hv1 : (0 : ℚ) < (v : ℚ) + 1 := by positivity
  have huv1 : (0 : ℚ) < (u : ℚ) + v + 1 := by positivity
  have h1u : (Nat.choose (1 + u) 1 : ℚ) = (u : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1v : (Nat.choose (1 + v) 1 : ℚ) = (v : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1uv : (Nat.choose (1 + (u + v)) 1 : ℚ) = (u : ℚ) + v + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold invB
  rw [h1u, h1v, h1uv, ← sub_nonneg]
  have hrew : (5 : ℚ) / 6 - (1 / (Nat.choose (u + v) u : ℚ) +
      (1 / ((u : ℚ) + 1) - 1 / ((u : ℚ) + v + 1)) +
      (1 / ((v : ℚ) + 1) - 1 / ((u : ℚ) + v + 1))) =
      (5 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1) -
       (6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1) +
        6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1)))) /
      (6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1)) := by
    field_simp [hcuv.ne', hu1.ne', hv1.ne', huv1.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) (by positivity)

-- Side / (D_min + extra_D) <= delta2 for (21, 15) and (32, 23):
private lemma side_ratio_21_int :
    ∀ u : Fin 8, ∀ v : Fin 8,
      1 ≤ u.val → 1 ≤ v.val → u.val + v.val ≤ 7 →
      let cuv : ℤ := (Nat.choose (u.val + v.val) u.val : ℤ)
      let u1 : ℤ := (u.val + 1 : ℤ)
      let v1 : ℤ := (v.val + 1 : ℤ)
      let uv1 : ℤ := (u.val + v.val + 1 : ℤ)
      17 * 6 * cuv * (v.val * v1 + u.val * u1) ≤
      uv1 * (cuv * u1 * v1 * (35 + 2 * (u.val + v.val : ℤ) - 13) +
             6 * u1 * v1 + 6 * cuv * v1 + 6 * cuv * u1) := by
  decide

lemma side_ratio_21 {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u + v ≤ 7) :
    (invB 1 u - invB 1 (u + v)) + (invB 1 v - invB 1 (u + v)) ≤
      (1 / 17 : ℚ) * ((35 / 6 : ℚ) + slack u v + slack 1 u + slack 1 v) := by
  have hint := side_ratio_21_int ⟨u, by omega⟩ ⟨v, by omega⟩ hu hv huv
  have hq : 17 * 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1)) ≤
      ((u : ℚ) + v + 1) * ((Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) *
        (35 + 2 * ((u : ℚ) + v) - 13) +
        6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) + 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) + 1) +
        6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1)) := by
    exact_mod_cast hint
  have hcuv : (0 : ℚ) < (Nat.choose (u + v) u : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right u v)
  have hu1 : (0 : ℚ) < (u : ℚ) + 1 := by positivity
  have hv1 : (0 : ℚ) < (v : ℚ) + 1 := by positivity
  have huv1 : (0 : ℚ) < (u : ℚ) + v + 1 := by positivity
  have h1u : (Nat.choose (1 + u) 1 : ℚ) = (u : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1v : (Nat.choose (1 + v) 1 : ℚ) = (v : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1uv : (Nat.choose (1 + (u + v)) 1 : ℚ) = (u : ℚ) + v + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold slack invB
  rw [h1u, h1v, h1uv, ← sub_nonneg]
  simp only [Nat.cast_one]
  have hrew : (1 / 17 : ℚ) * (35 / 6 + (1 / (Nat.choose (u + v) u : ℚ) - (1 / 2 - ((u : ℚ) + v - 2) / 6)) +
      (1 / ((u : ℚ) + 1) - (1 / 2 - (1 + (u : ℚ) - 2) / 6)) +
      (1 / ((v : ℚ) + 1) - (1 / 2 - (1 + (v : ℚ) - 2) / 6))) -
      ((1 / ((u : ℚ) + 1) - 1 / ((u : ℚ) + v + 1)) + (1 / ((v : ℚ) + 1) - 1 / ((u : ℚ) + v + 1))) =
      (((u : ℚ) + v + 1) * ((Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) *
        (35 + 2 * ((u : ℚ) + v) - 13) +
        6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) + 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) + 1) +
        6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1)) -
       17 * 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1))) /
      (17 * 6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1)) := by
    field_simp [hcuv.ne', hu1.ne', hv1.ne', huv1.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) (by positivity)

private lemma side_ratio_32_int :
    ∀ u : Fin 11, ∀ v : Fin 11,
      1 ≤ u.val → 1 ≤ v.val → u.val + v.val ≤ 10 →
      let cuv : ℤ := (Nat.choose (u.val + v.val) u.val : ℤ)
      let u1 : ℤ := (u.val + 1 : ℤ)
      let v1 : ℤ := (v.val + 1 : ℤ)
      let uv1 : ℤ := (u.val + v.val + 1 : ℤ)
      274 * 6 * cuv * (v.val * v1 + u.val * u1) ≤
      11 * uv1 * (cuv * u1 * v1 * (53 + 2 * (u.val + v.val : ℤ) - 13) +
             6 * u1 * v1 + 6 * cuv * v1 + 6 * cuv * u1) := by
  decide

lemma side_ratio_32 {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (huv : u + v ≤ 10) :
    (invB 1 u - invB 1 (u + v)) + (invB 1 v - invB 1 (u + v)) ≤
      (11 / 274 : ℚ) * ((53 / 6 : ℚ) + slack u v + slack 1 u + slack 1 v) := by
  have hint := side_ratio_32_int ⟨u, by omega⟩ ⟨v, by omega⟩ hu hv huv
  have hq : 274 * 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1)) ≤
      11 * ((u : ℚ) + v + 1) * ((Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) *
        (53 + 2 * ((u : ℚ) + v) - 13) +
        6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) + 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) + 1) +
        6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1)) := by
    exact_mod_cast hint
  have hcuv : (0 : ℚ) < (Nat.choose (u + v) u : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right u v)
  have hu1 : (0 : ℚ) < (u : ℚ) + 1 := by positivity
  have hv1 : (0 : ℚ) < (v : ℚ) + 1 := by positivity
  have huv1 : (0 : ℚ) < (u : ℚ) + v + 1 := by positivity
  have h1u : (Nat.choose (1 + u) 1 : ℚ) = (u : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1v : (Nat.choose (1 + v) 1 : ℚ) = (v : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  have h1uv : (Nat.choose (1 + (u + v)) 1 : ℚ) = (u : ℚ) + v + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold slack invB
  rw [h1u, h1v, h1uv, ← sub_nonneg]
  simp only [Nat.cast_one]
  have hrew : (11 / 274 : ℚ) * (53 / 6 + (1 / (Nat.choose (u + v) u : ℚ) - (1 / 2 - ((u : ℚ) + v - 2) / 6)) +
      (1 / ((u : ℚ) + 1) - (1 / 2 - (1 + (u : ℚ) - 2) / 6)) +
      (1 / ((v : ℚ) + 1) - (1 / 2 - (1 + (v : ℚ) - 2) / 6))) -
      ((1 / ((u : ℚ) + 1) - 1 / ((u : ℚ) + v + 1)) + (1 / ((v : ℚ) + 1) - 1 / ((u : ℚ) + v + 1))) =
      (11 * ((u : ℚ) + v + 1) * ((Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) *
        (53 + 2 * ((u : ℚ) + v) - 13) +
        6 * ((u : ℚ) + 1) * ((v : ℚ) + 1) + 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) + 1) +
        6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1)) -
       274 * 6 * (Nat.choose (u + v) u : ℚ) * ((v : ℚ) * ((v : ℚ) + 1) + (u : ℚ) * ((u : ℚ) + 1))) /
      (274 * 6 * (Nat.choose (u + v) u : ℚ) * ((u : ℚ) + 1) * ((v : ℚ) + 1) * ((u : ℚ) + v + 1)) := by
    field_simp [hcuv.ne', hu1.ne', hv1.ne', huv1.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) (by positivity)

/-!
## Part 3: Index-free cut-sets and bijection with valid compositions
-/

def leftBd (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) : ℕ :=
  if h : (A.filter (· < y)).Nonempty then ((A.filter (· < y)).max' h).val + 1 else 0

def rightBd (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) : ℕ :=
  if h : (A.filter (y < ·)).Nonempty then ((A.filter (y < ·)).min' h).val + 1 else n

def leftPart (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) : ℕ :=
  y.val + 1 - leftBd n A y

def rightPart (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) : ℕ :=
  rightBd n A y - (y.val + 1)

def beta (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) : ℚ :=
  invB (leftPart n A y) (rightPart n A y)

def Dcut (n : ℕ) (A : Finset (Fin (n - 1))) : ℚ :=
  ∑ y ∈ A, beta n A y

lemma leftBd_le (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) :
    leftBd n A y ≤ y.val := by
  unfold leftBd
  split_ifs with h
  · have hm := Finset.max'_mem (A.filter (· < y)) h
    have hlt : (A.filter (· < y)).max' h < y := (mem_filter.mp hm).2
    exact Nat.succ_le_of_lt hlt
  · exact Nat.zero_le _

lemma rightBd_gt (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) :
    y.val + 1 < rightBd n A y := by
  unfold rightBd
  split_ifs with h
  · have hm := Finset.min'_mem (A.filter (y < ·)) h
    have hlt : y < (A.filter (y < ·)).min' h := (mem_filter.mp hm).2
    exact Nat.add_lt_add_right hlt 1
  · have hy := y.isLt; omega

lemma rightBd_le (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) :
    rightBd n A y ≤ n := by
  unfold rightBd
  split_ifs with h
  · have hm := ((A.filter (y < ·)).min' h).isLt; omega
  · exact le_rfl

lemma leftPart_pos (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) :
    0 < leftPart n A y := by
  unfold leftPart; have h := leftBd_le n A y; omega

lemma rightPart_pos (n : ℕ) (A : Finset (Fin (n - 1))) (y : Fin (n - 1)) :
    0 < rightPart n A y := by
  unfold rightPart; have h := rightBd_gt n A y; omega

lemma leftBd_mono {n : ℕ} {A B : Finset (Fin (n - 1))} (hAB : A ⊆ B) (y : Fin (n - 1)) :
    leftBd n A y ≤ leftBd n B y := by
  unfold leftBd
  split_ifs with hA hB
  · have hm : (A.filter (· < y)).max' hA ∈ B.filter (· < y) := by
      have h1 := mem_filter.mp (Finset.max'_mem (A.filter (· < y)) hA)
      exact mem_filter.mpr ⟨hAB h1.1, h1.2⟩
    exact Nat.add_le_add_right (Finset.le_max' (B.filter (· < y)) _ hm) 1
  · exfalso
    obtain ⟨z, hz⟩ := hA; have h1 := mem_filter.mp hz
    exact hB ⟨z, mem_filter.mpr ⟨hAB h1.1, h1.2⟩⟩
  · exact Nat.zero_le _
  · exact le_rfl

lemma rightBd_anti {n : ℕ} {A B : Finset (Fin (n - 1))} (hAB : A ⊆ B) (y : Fin (n - 1)) :
    rightBd n B y ≤ rightBd n A y := by
  unfold rightBd
  split_ifs with hB hA hA'
  · have hm : (A.filter (y < ·)).min' hA ∈ B.filter (y < ·) := by
      have h1 := mem_filter.mp (Finset.min'_mem (A.filter (y < ·)) hA)
      exact mem_filter.mpr ⟨hAB h1.1, h1.2⟩
    exact Nat.add_le_add_right (Finset.min'_le (B.filter (y < ·)) _ hm) 1
  · have hm := ((B.filter (y < ·)).min' hB).isLt; omega
  · exfalso
    obtain ⟨z, hz⟩ := hA'; have h1 := mem_filter.mp hz
    exact hB ⟨z, mem_filter.mpr ⟨hAB h1.1, h1.2⟩⟩
  · exact le_rfl

lemma leftPart_anti {n : ℕ} {A B : Finset (Fin (n - 1))} (hAB : A ⊆ B) (y : Fin (n - 1)) :
    leftPart n B y ≤ leftPart n A y :=
  Nat.sub_le_sub_left (leftBd_mono hAB y) _

lemma rightPart_anti {n : ℕ} {A B : Finset (Fin (n - 1))} (hAB : A ⊆ B) (y : Fin (n - 1)) :
    rightPart n B y ≤ rightPart n A y :=
  Nat.sub_le_sub_right (rightBd_anti hAB y) _

lemma leftBd_insert_eq_of_le {n : ℕ} (A : Finset (Fin (n - 1))) (x y : Fin (n - 1)) (hyx : y ≤ x) :
    leftBd n (insert x A) y = leftBd n A y := by
  have hf : (insert x A).filter (· < y) = A.filter (· < y) := by
    ext z; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hz, hzy⟩
      · exact absurd (lt_of_lt_of_le hzy hyx) (lt_irrefl _)
      · exact ⟨hz, hzy⟩
    · rintro ⟨hz, hzy⟩; exact ⟨Or.inr hz, hzy⟩
  simp only [leftBd, hf]

lemma rightBd_insert_eq_of_ge {n : ℕ} (A : Finset (Fin (n - 1))) (x y : Fin (n - 1)) (hxy : x ≤ y) :
    rightBd n (insert x A) y = rightBd n A y := by
  have hf : (insert x A).filter (y < ·) = A.filter (y < ·) := by
    ext z; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hz, hyz⟩
      · exact absurd (lt_of_le_of_lt hxy hyz) (lt_irrefl _)
      · exact ⟨hz, hyz⟩
    · rintro ⟨hz, hyz⟩; exact ⟨Or.inr hz, hyz⟩
  simp only [rightBd, hf]

lemma leftBd_insert_eq_of_between {n : ℕ} (A : Finset (Fin (n - 1))) (x y z : Fin (n - 1))
    (hzA : z ∈ A) (hxz : x < z) (hzy : z < y) :
    leftBd n (insert x A) y = leftBd n A y := by
  have hneA : (A.filter (· < y)).Nonempty := ⟨z, mem_filter.mpr ⟨hzA, hzy⟩⟩
  have hneI : ((insert x A).filter (· < y)).Nonempty :=
    ⟨z, mem_filter.mpr ⟨mem_insert_of_mem hzA, hzy⟩⟩
  simp only [leftBd, hneA, hneI, ↓reduceDIte]
  congr 1; apply congrArg Fin.val
  apply le_antisymm
  · apply Finset.max'_le; intro w hw
    rcases mem_insert.mp (mem_filter.mp hw).1 with rfl | hwA
    · exact le_trans hxz.le (Finset.le_max' (A.filter (· < y)) z (mem_filter.mpr ⟨hzA, hzy⟩))
    · exact Finset.le_max' (A.filter (· < y)) w (mem_filter.mpr ⟨hwA, (mem_filter.mp hw).2⟩)
  · apply Finset.max'_le; intro w hw
    exact Finset.le_max' ((insert x A).filter (· < y)) w
      (mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)

lemma rightBd_insert_eq_of_between {n : ℕ} (A : Finset (Fin (n - 1))) (x y z : Fin (n - 1))
    (hzA : z ∈ A) (hyz : y < z) (hzx : z < x) :
    rightBd n (insert x A) y = rightBd n A y := by
  have hneA : (A.filter (y < ·)).Nonempty := ⟨z, mem_filter.mpr ⟨hzA, hyz⟩⟩
  have hneI : ((insert x A).filter (y < ·)).Nonempty :=
    ⟨z, mem_filter.mpr ⟨mem_insert_of_mem hzA, hyz⟩⟩
  simp only [rightBd, hneA, hneI, ↓reduceDIte]
  congr 1; apply congrArg Fin.val
  apply le_antisymm
  · apply Finset.le_min'; intro w hw
    exact Finset.min'_le ((insert x A).filter (y < ·)) w
      (mem_filter.mpr ⟨mem_insert_of_mem (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)
  · apply Finset.le_min'; intro w hw
    rcases mem_insert.mp (mem_filter.mp hw).1 with rfl | hwA
    · exact le_trans (Finset.min'_le (A.filter (y < ·)) z (mem_filter.mpr ⟨hzA, hyz⟩)) hzx.le
    · exact Finset.min'_le (A.filter (y < ·)) w (mem_filter.mpr ⟨hwA, (mem_filter.mp hw).2⟩)

lemma rightPart_insert_at_left_nbr {n : ℕ} (A : Finset (Fin (n - 1))) (x : Fin (n - 1))
    (hxA : x ∉ A) (hL : (A.filter (· < x)).Nonempty) :
    let yL := (A.filter (· < x)).max' hL
    leftPart n (insert x A) yL = leftPart n A yL ∧
    rightPart n (insert x A) yL = leftPart n (insert x A) x ∧
    rightPart n A yL = leftPart n (insert x A) x + rightPart n (insert x A) x := by
  intro yL
  have hyL_mem := mem_filter.mp (Finset.max'_mem (A.filter (· < x)) hL)
  have hyLx : yL < x := hyL_mem.2
  have hno : ∀ z ∈ A, ¬ (yL < z ∧ z < x) := by
    intro z hzA ⟨h1, h2⟩
    exact not_lt_of_ge (Finset.le_max' (A.filter (· < x)) z (mem_filter.mpr ⟨hzA, h2⟩)) h1
  have hlx : leftBd n (insert x A) x = yL.val + 1 := by
    rw [leftBd_insert_eq_of_le A x x le_rfl]
    simp only [leftBd, hL, ↓reduceDIte]; rfl
  have hryL_ins : rightBd n (insert x A) yL = x.val + 1 := by
    have hne : ((insert x A).filter (yL < ·)).Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_insert_self _ _, hyLx⟩⟩
    simp only [rightBd, hne, ↓reduceDIte]
    congr 1; apply congrArg Fin.val
    apply le_antisymm
    · exact Finset.min'_le _ x (mem_filter.mpr ⟨mem_insert_self _ _, hyLx⟩)
    · apply Finset.le_min'; intro w hw
      rcases mem_insert.mp (mem_filter.mp hw).1 with rfl | hwA
      · exact le_rfl
      · by_contra hlt; push Not at hlt
        exact hno w hwA ⟨(mem_filter.mp hw).2, hlt⟩
  have hryL_A : rightBd n A yL = rightBd n (insert x A) x := by
    rw [rightBd_insert_eq_of_ge A x x le_rfl]
    have hfilt : A.filter (yL < ·) = A.filter (x < ·) := by
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hzA, hyz⟩
        refine ⟨hzA, ?_⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hzx
        · exact hxA hzA
        · exact hno z hzA ⟨hyz, hzx⟩
      · rintro ⟨hzA, hxz⟩; exact ⟨hzA, hyLx.trans hxz⟩
    simp only [rightBd, hfilt]
  have hlt1 : yL.val + 1 ≤ x.val + 1 := Nat.add_le_add_right hyLx.le 1
  have hlt2 : x.val + 1 < rightBd n (insert x A) x := rightBd_gt n (insert x A) x
  refine ⟨?_, ?_, ?_⟩
  · unfold leftPart; rw [leftBd_insert_eq_of_le A x yL hyLx.le]
  · unfold rightPart leftPart; rw [hryL_ins, hlx]
  · unfold rightPart leftPart; rw [hryL_A, hlx]; omega

lemma leftPart_insert_at_right_nbr {n : ℕ} (A : Finset (Fin (n - 1))) (x : Fin (n - 1))
    (hxA : x ∉ A) (hR : (A.filter (x < ·)).Nonempty) :
    let yR := (A.filter (x < ·)).min' hR
    rightPart n (insert x A) yR = rightPart n A yR ∧
    leftPart n (insert x A) yR = rightPart n (insert x A) x ∧
    leftPart n A yR = leftPart n (insert x A) x + rightPart n (insert x A) x := by
  intro yR
  have hyR_mem := mem_filter.mp (Finset.min'_mem (A.filter (x < ·)) hR)
  have hxyR : x < yR := hyR_mem.2
  have hno : ∀ z ∈ A, ¬ (x < z ∧ z < yR) := by
    intro z hzA ⟨h1, h2⟩
    exact not_lt_of_ge (Finset.min'_le (A.filter (x < ·)) z (mem_filter.mpr ⟨hzA, h1⟩)) h2
  have hrx : rightBd n (insert x A) x = yR.val + 1 := by
    rw [rightBd_insert_eq_of_ge A x x le_rfl]
    simp only [rightBd, hR, ↓reduceDIte]; rfl
  have hlyR_ins : leftBd n (insert x A) yR = x.val + 1 := by
    have hne : ((insert x A).filter (· < yR)).Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_insert_self _ _, hxyR⟩⟩
    simp only [leftBd, hne, ↓reduceDIte]
    congr 1; apply congrArg Fin.val
    apply le_antisymm
    · apply Finset.max'_le; intro w hw
      rcases mem_insert.mp (mem_filter.mp hw).1 with rfl | hwA
      · exact le_rfl
      · by_contra hlt; push Not at hlt
        exact hno w hwA ⟨hlt, (mem_filter.mp hw).2⟩
    · exact Finset.le_max' _ x (mem_filter.mpr ⟨mem_insert_self _ _, hxyR⟩)
  have hlyR_A : leftBd n A yR = leftBd n (insert x A) x := by
    rw [leftBd_insert_eq_of_le A x x le_rfl]
    have hfilt : A.filter (· < yR) = A.filter (· < x) := by
      ext z; simp only [mem_filter]
      constructor
      · rintro ⟨hzA, hzy⟩
        refine ⟨hzA, ?_⟩
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hxz
        · exact hxA hzA
        · exact hno z hzA ⟨hxz, hzy⟩
      · rintro ⟨hzA, hzx⟩; exact ⟨hzA, hzx.trans hxyR⟩
    simp only [leftBd, hfilt]
  have hlt1 : leftBd n (insert x A) x ≤ x.val := leftBd_le n (insert x A) x
  have hlt2 : x.val + 1 ≤ yR.val + 1 := Nat.add_le_add_right hxyR.le 1
  refine ⟨?_, ?_, ?_⟩
  · unfold rightPart; rw [rightBd_insert_eq_of_ge A x yR hxyR.le]
  · unfold leftPart rightPart; rw [hlyR_ins, hrx]
  · unfold leftPart rightPart; rw [hlyR_A, hrx]; omega

/-!
## Bijection between cut-sets `A` of size `m` and valid `(m + 1)`-compositions of `n`
-/

def Valid (n m : ℕ) (s : Fin m → Fin (n + 1)) : Prop :=
  (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n

def bdVec (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) (j : Fin (m + 2)) : ℕ :=
  if h0 : j.val = 0 then 0
  else if hm : j.val ≤ m then (A.orderEmbOfFin hA ⟨j.val - 1, by omega⟩).val + 1
  else n

lemma bdVec_strictMono (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    StrictMono (bdVec n m A hA) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  unfold bdVec
  split_ifs with h1 h2 h3 h4 h5 h6
  · omega
  · omega
  · exact hn
  · omega
  · have hlt : (A.orderEmbOfFin hA ⟨i.val - 1, by omega⟩).val <
        (A.orderEmbOfFin hA ⟨j.val - 1, by omega⟩).val :=
      (A.orderEmbOfFin hA).strictMono (by change i.val - 1 < j.val - 1; omega)
    exact Nat.add_lt_add_right hlt 1
  · have hz := (A.orderEmbOfFin hA ⟨i.val - 1, by omega⟩).isLt; omega
  · omega
  · omega
  · have hjlt := j.isLt; omega

lemma bdVec_le_n (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) (j : Fin (m + 2)) :
    bdVec n m A hA j ≤ n := by
  unfold bdVec
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · have hz := (A.orderEmbOfFin hA ⟨j.val - 1, by omega⟩).isLt; omega
  · exact le_rfl

def ofCuts (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) : Fin (m + 1) → Fin (n + 1) :=
  fun i => ⟨bdVec n m A hA i.succ - bdVec n m A hA i.castSucc, by
    have hle := bdVec_le_n n m A hA i.succ; omega⟩

lemma ofCuts_valid (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    Valid n (m + 1) (ofCuts n m A hA) := by
  constructor
  · intro i
    have hlt : bdVec n m A hA i.castSucc < bdVec n m A hA i.succ :=
      bdVec_strictMono n m hn A hA (by change i.val < i.val + 1; omega)
    change 0 < bdVec n m A hA i.succ - bdVec n m A hA i.castSucc
    omega
  · -- Telescoping sum!
    have htele : ∀ r (hr : r ≤ m + 1),
        (∑ i : Fin r, (bdVec n m A hA ⟨i.val + 1, by omega⟩ - bdVec n m A hA ⟨i.val, by omega⟩)) =
          bdVec n m A hA ⟨r, by omega⟩ - bdVec n m A hA ⟨0, by omega⟩ := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h1 : bdVec n m A hA ⟨0, by omega⟩ ≤ bdVec n m A hA ⟨r, by omega⟩ :=
          (bdVec_strictMono n m hn A hA).monotone (by change 0 ≤ r; omega)
        have h2 : bdVec n m A hA ⟨r, by omega⟩ ≤ bdVec n m A hA ⟨r + 1, by omega⟩ :=
          (bdVec_strictMono n m hn A hA).monotone (by change r ≤ r + 1; omega)
        change (bdVec n m A hA ⟨r, by omega⟩ - bdVec n m A hA ⟨0, by omega⟩) +
            (bdVec n m A hA ⟨r + 1, by omega⟩ - bdVec n m A hA ⟨r, by omega⟩) =
            bdVec n m A hA ⟨r + 1, by omega⟩ - bdVec n m A hA ⟨0, by omega⟩
        omega
    have h := htele (m + 1) le_rfl
    have h0 : bdVec n m A hA ⟨0, by omega⟩ = 0 := by simp [bdVec]
    have hend : bdVec n m A hA ⟨m + 1, by omega⟩ = n := by simp [bdVec]
    rw [h0, hend, Nat.sub_zero] at h
    exact h

-- Key bridge: at the i-th cut y = A.orderEmbOfFin hA i, leftPart = ofCuts i.castSucc and rightPart = ofCuts i.succ!
lemma orderEmb_leftPart_rightPart (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) (i : Fin m) :
    let y := A.orderEmbOfFin hA i
    leftPart n A y = (ofCuts n m A hA i.castSucc).val ∧
    rightPart n A y = (ofCuts n m A hA i.succ).val := by
  intro y
  have hyA : y ∈ A := Finset.orderEmbOfFin_mem A hA i
  have hlb : leftBd n A y = bdVec n m A hA i.castSucc.castSucc := by
    by_cases hi0 : i.val = 0
    · have hempty : A.filter (· < y) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hzA := (mem_filter.mp hz).1
        have hzy := (mem_filter.mp hz).2
        have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by
          rw [Finset.range_orderEmbOfFin]; exact hzA
        obtain ⟨j, rfl⟩ := hmem
        have hji : j < i := (A.orderEmbOfFin hA).lt_iff_lt.mp hzy
        have : j.val < i.val := hji
        omega
      simp only [leftBd, hempty, Finset.not_nonempty_empty, ↓reduceDIte]
      simp [bdVec, hi0]
    · let prev : Fin m := ⟨i.val - 1, by omega⟩
      have hprev_lt : A.orderEmbOfFin hA prev < y :=
        (A.orderEmbOfFin hA).strictMono (by change i.val - 1 < i.val; omega)
      have hne : (A.filter (· < y)).Nonempty :=
        ⟨A.orderEmbOfFin hA prev, mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A hA prev, hprev_lt⟩⟩
      simp only [leftBd, hne, ↓reduceDIte]
      have hmax : (A.filter (· < y)).max' hne = A.orderEmbOfFin hA prev := by
        apply le_antisymm
        · apply Finset.max'_le; intro z hz
          have hzA := (mem_filter.mp hz).1
          have hzy := (mem_filter.mp hz).2
          have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact hzA
          obtain ⟨j, rfl⟩ := hmem
          have hji : j < i := (A.orderEmbOfFin hA).lt_iff_lt.mp hzy
          have hjp : j ≤ prev := by change j.val ≤ i.val - 1; have : j.val < i.val := hji; omega
          exact (A.orderEmbOfFin hA).monotone hjp
        · exact Finset.le_max' _ _ (mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A hA prev, hprev_lt⟩)
      rw [hmax]
      simp only [bdVec, Fin.val_castSucc, hi0, ↓reduceDIte]
      have hle : i.val ≤ m := le_of_lt i.isLt
      simp only [hle, ↓reduceDIte]
      rfl
  have hrb : rightBd n A y = bdVec n m A hA i.succ.succ := by
    by_cases him : i.val + 1 = m
    · have hempty : A.filter (y < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        have hzA := (mem_filter.mp hz).1
        have hyz := (mem_filter.mp hz).2
        have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by
          rw [Finset.range_orderEmbOfFin]; exact hzA
        obtain ⟨j, rfl⟩ := hmem
        have hij : i < j := (A.orderEmbOfFin hA).lt_iff_lt.mp hyz
        have : i.val < j.val := hij
        have hj := j.isLt
        omega
      simp only [rightBd, hempty, Finset.not_nonempty_empty, ↓reduceDIte]
      simp only [bdVec, Fin.val_succ]
      have hgt : ¬ (i.val + 1 + 1 ≤ m) := by omega
      simp [hgt]
    · let nxt : Fin m := ⟨i.val + 1, by omega⟩
      have hynxt : y < A.orderEmbOfFin hA nxt :=
        (A.orderEmbOfFin hA).strictMono (by change i.val < i.val + 1; omega)
      have hne : (A.filter (y < ·)).Nonempty :=
        ⟨A.orderEmbOfFin hA nxt, mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A hA nxt, hynxt⟩⟩
      simp only [rightBd, hne, ↓reduceDIte]
      have hmin : (A.filter (y < ·)).min' hne = A.orderEmbOfFin hA nxt := by
        apply le_antisymm
        · exact Finset.min'_le _ _ (mem_filter.mpr ⟨Finset.orderEmbOfFin_mem A hA nxt, hynxt⟩)
        · apply Finset.le_min'; intro z hz
          have hzA := (mem_filter.mp hz).1
          have hyz := (mem_filter.mp hz).2
          have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by
            rw [Finset.range_orderEmbOfFin]; exact hzA
          obtain ⟨j, rfl⟩ := hmem
          have hij : i < j := (A.orderEmbOfFin hA).lt_iff_lt.mp hyz
          have hnj : nxt ≤ j := by change i.val + 1 ≤ j.val; have : i.val < j.val := hij; omega
          exact (A.orderEmbOfFin hA).monotone hnj
      rw [hmin]
      simp only [bdVec, Fin.val_succ]
      have hne0 : i.val + 1 + 1 ≠ 0 := by omega
      have hle : i.val + 1 + 1 ≤ m := by omega
      simp only [hne0, hle, ↓reduceDIte]
      rfl
  have hmid : bdVec n m A hA i.castSucc.succ = y.val + 1 := by
    simp only [bdVec, Fin.val_succ, Fin.val_castSucc]
    have hne0 : i.val + 1 ≠ 0 := by omega
    have hle : i.val + 1 ≤ m := by omega
    simp only [hne0, hle, ↓reduceDIte]
    rfl
  have hcast : i.castSucc.succ = i.succ.castSucc := by ext; simp
  constructor
  · unfold leftPart ofCuts
    rw [hlb, ← hmid]
  · unfold rightPart ofCuts
    rw [hrb, ← hmid, hcast]

lemma Dcut_eq_sum_ofCuts (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    Dcut n A = ∑ i : Fin m, invB (ofCuts n m A hA i.castSucc).val (ofCuts n m A hA i.succ).val := by
  unfold Dcut beta
  have hbij : A = (univ : Finset (Fin m)).image (A.orderEmbOfFin hA) := by
    ext z; simp only [mem_image, mem_univ, true_and]
    constructor
    · intro hz
      have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]; exact hz
      exact hmem
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem A hA i
  have hsum : ∑ y ∈ A, invB (leftPart n A y) (rightPart n A y) =
      ∑ y ∈ (univ : Finset (Fin m)).image (A.orderEmbOfFin hA), invB (leftPart n A y) (rightPart n A y) := by
    rw [← hbij]
  rw [hsum, sum_image (fun i _ j _ h => (A.orderEmbOfFin hA).injective h)]
  apply sum_congr rfl; intro i _
  obtain ⟨hl, hr⟩ := orderEmb_leftPart_rightPart n m A hA i
  rw [hl, hr]

/-!
## Part 4: Abstract Pivot Coupling, Piecewise-Linear Root, and Poisson Solver
-/

/-!
## 1. The 5-line Pivot Difference Lemma (replaces all coupling matrices!)
-/

lemma pivot_diff_le_left {ι : Type*} (X : Finset ι) (p q f g : ι → ℚ) (c K : ℚ)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (hfg : ∀ x ∈ X, f x - g x ≤ K)
    (hfc : ∀ x ∈ X, f x - c ≤ K)
    (hcg : ∀ x ∈ X, c - g x ≤ K) :
    (∑ x ∈ X, p x * (f x - c)) - (∑ x ∈ X, q x * (g x - c)) ≤
      ((∑ x ∈ X, p x) + ∑ x ∈ X, max (q x - p x) 0) * K := by
  rw [← sum_sub_distrib, ← sum_add_distrib, sum_mul]
  apply sum_le_sum
  intro x hx
  have hpx := hp x hx
  have hqx := hq x hx
  have h1 := hfg x hx
  have h2 := hfc x hx
  have h3 := hcg x hx
  by_cases hle : p x ≤ q x
  · rw [max_eq_left (sub_nonneg.mpr hle)]
    have hid : p x * (f x - c) - q x * (g x - c) =
        p x * (f x - g x) + (q x - p x) * (c - g x) := by ring
    rw [hid]
    have ha : p x * (f x - g x) ≤ p x * K := mul_le_mul_of_nonneg_left h1 hpx
    have hb : (q x - p x) * (c - g x) ≤ (q x - p x) * K :=
      mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hle)
    linarith
  · push Not at hle
    rw [max_eq_right (sub_nonpos.mpr hle.le)]
    have hid : p x * (f x - c) - q x * (g x - c) =
        q x * (f x - g x) + (p x - q x) * (f x - c) := by ring
    rw [hid]
    have ha : q x * (f x - g x) ≤ q x * K := mul_le_mul_of_nonneg_left h1 hqx
    have hb : (p x - q x) * (f x - c) ≤ (p x - q x) * K :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hle.le)
    linarith

lemma pivot_diff_le_right {ι : Type*} (X : Finset ι) (p q f g : ι → ℚ) (c K : ℚ)
    (hp : ∀ x ∈ X, 0 ≤ p x) (hq : ∀ x ∈ X, 0 ≤ q x)
    (hfg : ∀ x ∈ X, f x - g x ≤ K)
    (hfc : ∀ x ∈ X, f x - c ≤ K)
    (hcg : ∀ x ∈ X, c - g x ≤ K) :
    (∑ x ∈ X, p x * (f x - c)) - (∑ x ∈ X, q x * (g x - c)) ≤
      ((∑ x ∈ X, q x) + ∑ x ∈ X, max (p x - q x) 0) * K := by
  have h := pivot_diff_le_left X q p (fun x => -g x) (fun x => -f x) (-c) K hq hp
    (fun x hx => by linarith [hfg x hx])
    (fun x hx => by linarith [hcg x hx])
    (fun x hx => by linarith [hfc x hx])
  have heq : (∑ x ∈ X, q x * (-g x - -c)) - (∑ x ∈ X, p x * (-f x - -c)) =
      (∑ x ∈ X, p x * (f x - c)) - (∑ x ∈ X, q x * (g x - c)) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    ring
  linarith

/-!
## 2. The Joint 3-Line Step-1 Ratio Bound
-/

lemma joint_step1_bound {ι : Type*} [DecidableEq ι] (X : Finset ι)
    (p q : ι → ℚ) (p0 q0 r : ℚ) (hr : 1 ≤ r)
    (hp0 : 0 < p0) (hq0 : 0 < q0)
    (hp : ∀ x ∈ X, 0 < p x) (hq : ∀ x ∈ X, 0 < q x)
    (hsumP : p0 + ∑ x ∈ X, p x = 1) (hsumQ : q0 + ∑ x ∈ X, q x = 1)
    (hPr : (∀ x ∈ X, p x ≤ r * p0) ∧ (∀ x ∈ X, p0 ≤ r * p x) ∧ (∀ x ∈ X, ∀ y ∈ X, p x ≤ r * p y))
    (hQr : (∀ x ∈ X, q x ≤ r * q0) ∧ (∀ x ∈ X, q0 ≤ r * q x) ∧ (∀ x ∈ X, ∀ y ∈ X, q x ≤ r * q y))
    (B : ℚ)
    (hB : ∀ s : ℕ, s ≤ X.card →
      let t := X.card - s
      (s = 0 → -1 / (1 + (X.card : ℚ) * r) ≤ B) ∧
      (0 < s → min (((s : ℚ) * r - 1) / ((s : ℚ) * r + (t : ℚ) + 1) -
                    (s : ℚ) / ((s : ℚ) + r * ((t : ℚ) + 1)))
                   ((r * (t : ℚ)) / (r * (t : ℚ) + (s : ℚ) + 1) -
                    ((t : ℚ) + 1) / ((s : ℚ) * r + (t : ℚ) + 1)) ≤ B)) :
    (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤ 1 + B := by
  -- Auxiliary: WLOG p0 ≤ q0 (the LHS equals (∑_X q) + ∑_X max(p-q, 0)!)
  have hsym : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) =
      (∑ x ∈ X, q x) + (∑ x ∈ X, max (p x - q x) 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases h : p x ≤ q x
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
    · push Not at h
      rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]; ring
  -- Core asymmetric claim assuming p0 ≤ q0:
  have hcore : ∀ (p q : ι → ℚ) (p0 q0 : ℚ),
      0 < p0 → 0 < q0 → p0 ≤ q0 →
      (∀ x ∈ X, 0 < p x) → (∀ x ∈ X, 0 < q x) →
      p0 + ∑ x ∈ X, p x = 1 → q0 + ∑ x ∈ X, q x = 1 →
      ((∀ x ∈ X, p x ≤ r * p0) ∧ (∀ x ∈ X, p0 ≤ r * p x) ∧ (∀ x ∈ X, ∀ y ∈ X, p x ≤ r * p y)) →
      ((∀ x ∈ X, q x ≤ r * q0) ∧ (∀ x ∈ X, q0 ≤ r * q x) ∧ (∀ x ∈ X, ∀ y ∈ X, q x ≤ r * q y)) →
      (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤ 1 + B := by
    intro p q p0 q0 hp0 hq0 hpq0 hp hq hsumP hsumQ hPr hQr
    let Ipos := X.filter (fun x => q x ≤ p x)
    let Ineg := X.filter (fun x => p x < q x)
    have hdisj : Disjoint Ipos Ineg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Ipos, Ineg, mem_filter] at hx1 hx2
      linarith
    have hunion : Ipos ∪ Ineg = X := by
      ext x
      simp only [Ipos, Ineg, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hx; rcases le_or_gt (q x) (p x) with h | h <;> simp [hx, h]
    set s := Ipos.card
    set t := Ineg.card
    have hst : s + t = X.card := by
      rw [← card_union_of_disjoint hdisj, hunion]
    have hsle : s ≤ X.card := by omega
    have ht_eq : t = X.card - s := by omega
    set A := ∑ x ∈ Ipos, p x
    set Bm := ∑ x ∈ Ipos, q x
    set C := ∑ x ∈ Ineg, p x
    set D := ∑ x ∈ Ineg, q x
    have hAC : A + C = ∑ x ∈ X, p x := by
      rw [← sum_union hdisj, hunion]
    have hBD : Bm + D = ∑ x ∈ X, q x := by
      rw [← sum_union hdisj, hunion]
    have hmax1 : ∑ x ∈ X, max (q x - p x) 0 = D - C := by
      rw [← hunion, sum_union hdisj]
      have h1 : ∑ x ∈ Ipos, max (q x - p x) 0 = 0 := by
        apply sum_eq_zero; intro x hx
        have hle := (mem_filter.mp hx).2
        exact max_eq_right (sub_nonpos.mpr hle)
      have h2 : ∑ x ∈ Ineg, max (q x - p x) 0 = D - C := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro x hx
        have hlt := (mem_filter.mp hx).2
        exact max_eq_left (sub_nonneg.mpr hlt.le)
      rw [h1, h2, zero_add]
    have hmax2 : ∑ x ∈ X, max (p x - q x) 0 = A - Bm := by
      rw [← hunion, sum_union hdisj]
      have h1 : ∑ x ∈ Ipos, max (p x - q x) 0 = A - Bm := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl; intro x hx
        have hle := (mem_filter.mp hx).2
        exact max_eq_left (sub_nonneg.mpr hle)
      have h2 : ∑ x ∈ Ineg, max (p x - q x) 0 = 0 := by
        apply sum_eq_zero; intro x hx
        have hlt := (mem_filter.mp hx).2
        exact max_eq_right (sub_nonpos.mpr hlt.le)
      rw [h1, h2, add_zero]
    -- Target LHS equals 1 + (D - C - p0) AND ALSO equals 1 + (A - Bm - q0) <= 1 + (A - Bm - p0)!
    have hlhs1 : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) = 1 + (D - C - p0) := by
      rw [hmax1]; linarith
    have hlhs2 : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤ 1 + (A - Bm - p0) := by
      have hsym' : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) =
          (∑ x ∈ X, q x) + (∑ x ∈ X, max (p x - q x) 0) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl; intro x _
        by_cases h : p x ≤ q x
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
        · push Not at h
          rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]; ring
      rw [hsym', hmax2]; linarith
    -- Case s = 0:
    by_cases hs0 : s = 0
    · have hIpos : Ipos = ∅ := card_eq_zero.mp hs0
      have hA0 : A = 0 := by simp [A, hIpos]
      have hB0 : Bm = 0 := by simp [Bm, hIpos]
      have hp0_lb : 1 / (1 + (X.card : ℚ) * r) ≤ p0 := by
        have hsum_ub : ∑ x ∈ X, p x ≤ (X.card : ℚ) * (r * p0) := by
          calc ∑ x ∈ X, p x ≤ ∑ _x ∈ X, (r * p0) := sum_le_sum fun x hx => hPr.1 x hx
            _ = (X.card : ℚ) * (r * p0) := by simp
        have hden : 0 < 1 + (X.card : ℚ) * r := by positivity
        rw [div_le_iff₀ hden]
        have h1 : 1 = p0 + ∑ x ∈ X, p x := hsumP.symm
        linarith
      have hB0' : -1 / (1 + (X.card : ℚ) * r) ≤ B := (hB s hsle).1 hs0
      have hneg : -p0 ≤ -1 / (1 + (X.card : ℚ) * r) := by
        rw [neg_div]; linarith
      linarith
    · have hspos : 0 < s := Nat.pos_of_ne_zero hs0
      have hBpos := (hB s hsle).2 hspos
      rw [← ht_eq] at hBpos
      -- Bound 1: A - p0 <= (s*r - 1) / (s*r + t + 1) AND Bm >= s / (s + r*(t + 1))
      -- Helper: min of p on {p0} U Ineg
      have hA_minus_p0 : A - p0 ≤ ((s : ℚ) * r - 1) / ((s : ℚ) * r + (t : ℚ) + 1) := by
        -- Let u be the minimum of p0 and {p x | x ∈ Ineg}
        have hexu : ∃ u : ℚ, 0 < u ∧ u ≤ p0 ∧ (∀ x ∈ Ineg, u ≤ p x) ∧ (∀ x ∈ Ipos, p x ≤ r * u) := by
          by_cases hne : Ineg.Nonempty
          · obtain ⟨x0, hx0, hmin⟩ := Ineg.exists_min_image p hne
            by_cases hpmin : p0 ≤ p x0
            · refine ⟨p0, hp0, le_rfl, fun x hx => hpmin.trans (hmin x hx),
                fun x hx => hPr.1 x (mem_filter.mp hx).1⟩
            · push Not at hpmin
              refine ⟨p x0, hp x0 (mem_filter.mp hx0).1, hpmin.le, hmin,
                fun x hx => hPr.2.2 x (mem_filter.mp hx).1 x0 (mem_filter.mp hx0).1⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            refine ⟨p0, hp0, le_rfl, fun x hx => by simp [hne] at hx,
              fun x hx => hPr.1 x (mem_filter.mp hx).1⟩
        obtain ⟨u, hu, hup0, huIneg, hIposu⟩ := hexu
        have hAu : A ≤ (s : ℚ) * r * u := by
          calc A ≤ ∑ _x ∈ Ipos, (r * u) := sum_le_sum fun x hx => hIposu x hx
            _ = (s : ℚ) * r * u := by simp [s, mul_assoc]
        have hCu : (t : ℚ) * u ≤ C := by
          calc (t : ℚ) * u = ∑ _x ∈ Ineg, u := by simp [t]
            _ ≤ C := sum_le_sum fun x hx => huIneg x hx
        have hden : 0 < (s : ℚ) * r + (t : ℚ) + 1 := by positivity
        rw [le_div_iff₀ hden]
        have hs1 : (1 : ℚ) ≤ s := by exact_mod_cast hspos
        have hsr1 : 0 ≤ (s : ℚ) * r - 1 := by
          have : (1 : ℚ) * 1 ≤ (s : ℚ) * r := mul_le_mul hs1 hr (by norm_num) (by positivity)
          linarith
        have hsum1 : A + C + p0 = 1 := by linarith
        have h1 : (A - p0) * ((s : ℚ) * r + (t : ℚ) + 1) ≤ (A - u) * ((s : ℚ) * r + (t : ℚ) + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hden.le
        have h2 : (A - u) * ((s : ℚ) * r + (t : ℚ) + 1) ≤ ((s : ℚ) * r - 1) * (A + (t : ℚ) * u + u) := by
          have hdiff : ((s : ℚ) * r - 1) * (A + (t : ℚ) * u + u) -
              (A - u) * ((s : ℚ) * r + (t : ℚ) + 1) = ((t : ℚ) + 2) * ((s : ℚ) * r * u - A) := by ring
          have hpos : 0 ≤ ((t : ℚ) + 2) * ((s : ℚ) * r * u - A) :=
            mul_nonneg (by positivity) (by linarith)
          linarith
        have h3 : ((s : ℚ) * r - 1) * (A + (t : ℚ) * u + u) ≤ ((s : ℚ) * r - 1) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hsr1
        linarith
      have hBm_lb : (s : ℚ) / ((s : ℚ) + r * ((t : ℚ) + 1)) ≤ Bm := by
        -- For every x ∈ Ipos: q0 ≤ r * q x and ∀ y ∈ Ineg, q y ≤ r * q x
        -- Hence (1 - Bm) = q0 + D ≤ r * (t + 1) * (Bm / s), i.e., s * (1 - Bm) ≤ r * (t + 1) * Bm!
        have hcross : (s : ℚ) * (q0 + D) ≤ r * ((t : ℚ) + 1) * Bm := by
          have h1 : (s : ℚ) * q0 ≤ r * Bm := by
            calc (s : ℚ) * q0 = ∑ _x ∈ Ipos, q0 := by simp [s]
              _ ≤ ∑ x ∈ Ipos, (r * q x) := sum_le_sum fun x hx => hQr.2.1 x (mem_filter.mp hx).1
              _ = r * Bm := by rw [← mul_sum]
          have h2 : (s : ℚ) * D ≤ r * (t : ℚ) * Bm := by
            calc (s : ℚ) * D = ∑ _x ∈ Ipos, ∑ y ∈ Ineg, q y := by simp [s, D]
              _ ≤ ∑ x ∈ Ipos, ∑ _y ∈ Ineg, (r * q x) :=
                sum_le_sum fun x hx => sum_le_sum fun y hy =>
                  hQr.2.2 y (mem_filter.mp hy).1 x (mem_filter.mp hx).1
              _ = r * (t : ℚ) * Bm := by
                simp only [sum_const, nsmul_eq_mul, t]
                rw [← mul_sum, ← mul_sum]; ring
          linarith
        have hden : 0 < (s : ℚ) + r * ((t : ℚ) + 1) := by positivity
        rw [div_le_iff₀ hden]
        have hq1 : q0 + D = 1 - Bm := by linarith
        rw [hq1] at hcross
        linarith
      -- Bound 2: D <= r*t / (r*t + s + 1) AND C + p0 >= (t + 1) / (s*r + t + 1)
      have hD_ub : D ≤ (r * (t : ℚ)) / (r * (t : ℚ) + (s : ℚ) + 1) := by
        have hcross : ((s : ℚ) + 1) * D ≤ r * (t : ℚ) * (q0 + Bm) := by
          have h1 : D ≤ r * (t : ℚ) * q0 := by
            calc D ≤ ∑ _y ∈ Ineg, (r * q0) := sum_le_sum fun y hy => hQr.1 y (mem_filter.mp hy).1
              _ = r * (t : ℚ) * q0 := by simp [t]; ring
          have h2 : (s : ℚ) * D ≤ r * (t : ℚ) * Bm := by
            calc (s : ℚ) * D = ∑ _x ∈ Ipos, ∑ y ∈ Ineg, q y := by simp [s, D]
              _ ≤ ∑ x ∈ Ipos, ∑ _y ∈ Ineg, (r * q x) :=
                sum_le_sum fun x hx => sum_le_sum fun y hy =>
                  hQr.2.2 y (mem_filter.mp hy).1 x (mem_filter.mp hx).1
              _ = r * (t : ℚ) * Bm := by
                simp only [sum_const, nsmul_eq_mul, t]
                rw [← mul_sum, ← mul_sum]; ring
          linarith
        have hden : 0 < r * (t : ℚ) + (s : ℚ) + 1 := by positivity
        rw [le_div_iff₀ hden]
        have hq2 : q0 + Bm = 1 - D := by linarith
        rw [hq2] at hcross
        linarith
      have hCp0_lb : ((t : ℚ) + 1) / ((s : ℚ) * r + (t : ℚ) + 1) ≤ C + p0 := by
        have hcross : ((t : ℚ) + 1) * A ≤ (s : ℚ) * r * (C + p0) := by
          have h1 : A ≤ (s : ℚ) * r * p0 := by
            calc A ≤ ∑ _x ∈ Ipos, (r * p0) := sum_le_sum fun x hx => hPr.1 x (mem_filter.mp hx).1
              _ = (s : ℚ) * r * p0 := by simp [s, mul_assoc]
          have h2 : (t : ℚ) * A ≤ (s : ℚ) * r * C := by
            calc (t : ℚ) * A = ∑ _y ∈ Ineg, ∑ x ∈ Ipos, p x := by simp [t, A]
              _ ≤ ∑ y ∈ Ineg, ∑ _x ∈ Ipos, (r * p y) :=
                sum_le_sum fun y hy => sum_le_sum fun x hx =>
                  hPr.2.2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
              _ = (s : ℚ) * r * C := by
                simp only [sum_const, nsmul_eq_mul, s]
                rw [← mul_sum, ← mul_sum]; ring
          linarith
        have hden : 0 < (s : ℚ) * r + (t : ℚ) + 1 := by positivity
        rw [div_le_iff₀ hden]
        have hp1 : A = 1 - (C + p0) := by linarith
        rw [hp1] at hcross
        linarith
      -- Combine!
      have hm1 : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤
          1 + (((s : ℚ) * r - 1) / ((s : ℚ) * r + (t : ℚ) + 1) -
               (s : ℚ) / ((s : ℚ) + r * ((t : ℚ) + 1))) := by linarith
      have hm2 : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤
          1 + ((r * (t : ℚ)) / (r * (t : ℚ) + (s : ℚ) + 1) -
               ((t : ℚ) + 1) / ((s : ℚ) * r + (t : ℚ) + 1)) := by linarith
      have hmin : (∑ x ∈ X, p x) + (∑ x ∈ X, max (q x - p x) 0) ≤
          1 + min (((s : ℚ) * r - 1) / ((s : ℚ) * r + (t : ℚ) + 1) -
                   (s : ℚ) / ((s : ℚ) + r * ((t : ℚ) + 1)))
                  ((r * (t : ℚ)) / (r * (t : ℚ) + (s : ℚ) + 1) -
                   ((t : ℚ) + 1) / ((s : ℚ) * r + (t : ℚ) + 1)) := by
        rw [add_min]; exact le_min hm1 hm2
      linarith
  rcases le_total p0 q0 with h | h
  · exact hcore p q p0 q0 hp0 hq0 h hp hq hsumP hsumQ hPr hQr
  · rw [hsym]
    exact hcore q p q0 p0 hq0 hp0 h hq hp hsumQ hsumP hQr hPr

/-!
## 3. Exact Rational Root of Piecewise-Linear `μ ↦ ∑ t, min (v t) (μ * L t)`
-/

lemma exists_mu_piecewise_linear {T : Type*} [Fintype T] [DecidableEq T]
    (v L : T → ℚ) (μ₀ : ℚ) (hμ₀ : 1 ≤ μ₀)
    (hLpos : ∀ t, 0 < L t)
    (hhi : ∑ t, L t ≤ ∑ t, min (v t) (μ₀ * L t)) :
    ∃ μ : ℚ, 1 ≤ μ ∧ μ ≤ μ₀ ∧ ∑ t, min (v t) (μ * L t) = ∑ t, L t := by
  let B : ℚ := ∑ t, L t
  let F : ℚ → ℚ := fun μ => ∑ t, min (v t) (μ * L t)
  have hF1 : F 1 ≤ B := by
    apply sum_le_sum; intro t _
    simp
  have hFhi : B ≤ F μ₀ := hhi
  let allBps : Finset ℚ := insert 1 (insert μ₀ (univ.image fun t => v t / L t))
  let S : Finset ℚ := allBps.filter (fun x => 1 ≤ x ∧ x ≤ μ₀ ∧ F x ≤ B)
  have h1S : (1 : ℚ) ∈ S := by
    simp [S, allBps, hμ₀, hF1]
  have hSne : S.Nonempty := ⟨1, h1S⟩
  let x₁ := S.max' hSne
  have hx₁S : x₁ ∈ S := Finset.max'_mem S hSne
  have hx₁_props := (mem_filter.mp hx₁S).2
  have hx₁_ge1 : 1 ≤ x₁ := hx₁_props.1
  have hx₁_le : x₁ ≤ μ₀ := hx₁_props.2.1
  have hFx₁ : F x₁ ≤ B := hx₁_props.2.2
  by_cases heq : F x₁ = B
  · exact ⟨x₁, hx₁_ge1, hx₁_le, heq⟩
  · have hFx₁_lt : F x₁ < B := lt_of_le_of_ne hFx₁ heq
    have hx₁_lt : x₁ < μ₀ := by
      rcases lt_or_eq_of_le hx₁_le with h | h
      · exact h
      · exfalso; rw [h] at hFx₁_lt; linarith
    let U : Finset ℚ := allBps.filter (fun x => x₁ < x ∧ x ≤ μ₀)
    have hμ₀U : μ₀ ∈ U := by
      simp [U, allBps, hx₁_lt]
    have hUne : U.Nonempty := ⟨μ₀, hμ₀U⟩
    let x₂ := U.min' hUne
    have hx₂U : x₂ ∈ U := Finset.min'_mem U hUne
    have hx₂_mem : x₂ ∈ allBps := (mem_filter.mp hx₂U).1
    have hx₂_gt : x₁ < x₂ := (mem_filter.mp hx₂U).2.1
    have hx₂_le : x₂ ≤ μ₀ := (mem_filter.mp hx₂U).2.2
    have hFx₂_gt : B < F x₂ := by
      by_contra hle
      push Not at hle
      have hx₂S : x₂ ∈ S := mem_filter.mpr ⟨hx₂_mem, hx₁_ge1.trans hx₂_gt.le, hx₂_le, hle⟩
      have hmax := Finset.le_max' S x₂ hx₂S
      linarith
    -- No breakpoint v t / L t lies strictly between x₁ and x₂!
    have hno_bp : ∀ t : T, v t / L t ≤ x₁ ∨ x₂ ≤ v t / L t := by
      intro t
      by_contra h
      push Not at h
      have hmem : v t / L t ∈ U := by
        refine mem_filter.mpr ⟨?_, h.1, h.2.le.trans hx₂_le⟩
        simp only [allBps, mem_insert, mem_image, mem_univ, true_and]
        exact Or.inr (Or.inr ⟨t, rfl⟩)
      have hmin := Finset.min'_le U (v t / L t) hmem
      linarith
    -- Linear interpolation on [x₁, x₂]
    let μ : ℚ := x₁ + (B - F x₁) / (F x₂ - F x₁) * (x₂ - x₁)
    have hden : 0 < F x₂ - F x₁ := by linarith
    have hlam0 : 0 ≤ (B - F x₁) / (F x₂ - F x₁) := div_nonneg (by linarith) hden.le
    have hlam1 : (B - F x₁) / (F x₂ - F x₁) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hμ_ge : x₁ ≤ μ := by
      dsimp [μ]; nlinarith
    have hμ_le : μ ≤ x₂ := by
      dsimp [μ]; nlinarith
    refine ⟨μ, hx₁_ge1.trans hμ_ge, hμ_le.trans hx₂_le, ?_⟩
    -- Show F is affine on [x₁, x₂]:
    let Tlow := univ.filter (fun t : T => v t / L t ≤ x₁)
    let Thi := univ.filter (fun t : T => x₁ < v t / L t)
    have hF_aff : ∀ z : ℚ, x₁ ≤ z → z ≤ x₂ →
        F z = (∑ t ∈ Tlow, v t) + z * (∑ t ∈ Thi, L t) := by
      intro z hz1 hz2
      have hdisj : Disjoint Tlow Thi := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Tlow, Thi, mem_filter] at h1 h2; linarith
      have hunion : Tlow ∪ Thi = univ := by
        ext t; simp only [Tlow, Thi, mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact le_or_gt (v t / L t) x₁
      dsimp [F]
      rw [← hunion, sum_union hdisj, mul_sum]
      congr 1
      · apply sum_congr rfl; intro t ht
        have hle : v t / L t ≤ x₁ := (mem_filter.mp ht).2
        have hv : v t ≤ z * L t := (div_le_iff₀ (hLpos t)).mp (hle.trans hz1)
        exact min_eq_left hv
      · apply sum_congr rfl; intro t ht
        have hgt : x₁ < v t / L t := (mem_filter.mp ht).2
        have hge : x₂ ≤ v t / L t := (hno_bp t).resolve_left (not_le.mpr hgt)
        have hv : z * L t ≤ v t := (le_div_iff₀ (hLpos t)).mp (hz2.trans hge)
        exact min_eq_right hv
    have h1 := hF_aff x₁ le_rfl hx₂_gt.le
    have h2 := hF_aff x₂ hx₂_gt.le le_rfl
    have hm := hF_aff μ hμ_ge hμ_le
    change F μ = B
    rw [hm]
    -- Algebra: since F x₁ = C0 + x₁ * C1, F x₂ = C0 + x₂ * C1, and μ = x₁ + (B - F x₁)/(F x₂ - F x₁)*(x₂ - x₁),
    -- we get C0 + μ * C1 = B!
    have hslope : (∑ t ∈ Thi, L t) * (x₂ - x₁) = F x₂ - F x₁ := by linarith
    have hx12 : x₂ - x₁ ≠ 0 := by linarith
    have hC1 : ∑ t ∈ Thi, L t = (F x₂ - F x₁) / (x₂ - x₁) := by
      rw [eq_div_iff hx12]; exact hslope
    have hC0 : ∑ t ∈ Tlow, v t = F x₁ - x₁ * (∑ t ∈ Thi, L t) := by linarith
    rw [hC0, hC1]
    dsimp [μ]
    field_simp [hden.ne', hx12]
    ring

/-!
## 4. Rational Poisson Equation Solver via Finite-Dimensional Rank-Nullity
-/

lemma exists_poisson_potential {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T] [Nonempty T]
    (w : S → ℚ) (c : S → T → ℚ)
    (hw : ∀ s, 0 < w s)
    (hc : ∀ s t, 0 ≤ c s t)
    (hrow : ∀ s, ∑ t, c s t = w s)
    (hconn : ∀ q : T → ℚ,
      (∀ s t, 0 < c s t → q t = (∑ u, c s u * q u) / w s) →
      ∃ a : ℚ, q = fun _ => a)
    (r : T → ℚ) (hr : ∑ t, r t = 0) :
    ∃ q : T → ℚ, ∀ t, ∑ s, c s t * (q t - (∑ u, c s u * q u) / w s) = r t := by
  let m : (T → ℚ) → S → ℚ := fun q s => (∑ u, c s u * q u) / w s
  let Lap : (T → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun q t => ∑ s, c s t * (q t - m q s)
      map_add' := fun q₁ q₂ => by
        funext t
        simp only [Pi.add_apply, m]
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro s _
        have hm : (∑ u, c s u * (q₁ u + q₂ u)) / w s =
            (∑ u, c s u * q₁ u) / w s + (∑ u, c s u * q₂ u) / w s := by
          simp_rw [mul_add, sum_add_distrib, add_div]
        rw [hm]; ring
      map_smul' := fun a q => by
        funext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, m]
        rw [mul_sum]
        apply sum_congr rfl; intro s _
        have hm : (∑ u, c s u * (a * q u)) / w s = a * ((∑ u, c s u * q u) / w s) := by
          have : (∑ u, c s u * (a * q u)) = a * ∑ u, c s u * q u := by
            rw [mul_sum]; apply sum_congr rfl; intro u _; ring
          rw [this, mul_div_assoc]
        rw [hm]; ring }
  -- Quadratic form identity: ∑ t, q t * Lap q t = ∑ s, ∑ t, c s t * (q t - m q s)^2
  have hquad : ∀ q : T → ℚ,
      ∑ t, q t * Lap q t = ∑ s, ∑ t, c s t * (q t - m q s) ^ 2 := by
    intro q
    simp only [Lap, LinearMap.coe_mk, AddHom.coe_mk]
    calc ∑ t, q t * ∑ s, c s t * (q t - m q s)
        = ∑ t, ∑ s, q t * (c s t * (q t - m q s)) := by
            apply sum_congr rfl; intro t _; rw [mul_sum]
      _ = ∑ s, ∑ t, q t * (c s t * (q t - m q s)) := sum_comm
      _ = ∑ s, ∑ t, c s t * (q t - m q s) ^ 2 := by
            apply sum_congr rfl; intro s _
            have horth : ∑ t, m q s * (c s t * (q t - m q s)) = 0 := by
              have hinner : ∑ t, c s t * (q t - m q s) = 0 := by
                simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow s]
                dsimp [m]
                rw [mul_div_cancel₀ _ (hw s).ne', sub_self]
              rw [← mul_sum, hinner, mul_zero]
            have hdiff : ∑ t, q t * (c s t * (q t - m q s)) -
                ∑ t, c s t * (q t - m q s) ^ 2 = ∑ t, m q s * (c s t * (q t - m q s)) := by
              rw [← sum_sub_distrib]
              apply sum_congr rfl; intro t _; ring
            linarith
  -- Kernel of Lap is contained in constant functions (dim ≤ 1)
  have hker_le : LinearMap.ker Lap ≤ Submodule.span ℚ {(fun _ : T => (1 : ℚ))} := by
    intro q hq
    rw [LinearMap.mem_ker] at hq
    have hq0 : ∑ s, ∑ t, c s t * (q t - m q s) ^ 2 = 0 := by
      rw [← hquad q, hq]; simp
    have hterm0 : ∀ s t, c s t * (q t - m q s) ^ 2 = 0 := by
      have hs0 : ∀ s ∈ (univ : Finset S), ∑ t, c s t * (q t - m q s) ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun s _ =>
          sum_nonneg fun t _ => mul_nonneg (hc s t) (sq_nonneg _)).mp hq0
      intro s t
      exact (sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (hc s t) (sq_nonneg _)).mp (hs0 s (mem_univ s)) t (mem_univ t)
    have hconst : ∃ a : ℚ, q = fun _ => a := by
      apply hconn q
      intro s t hpos
      have h0 := hterm0 s t
      have hsq : (q t - m q s) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
      have hsub : q t - m q s = 0 := sq_eq_zero_iff.mp hsq
      linarith
    obtain ⟨a, rfl⟩ := hconst
    rw [Submodule.mem_span_singleton]
    refine ⟨a, ?_⟩
    funext _; simp
  -- Range of Lap is contained in ker(sumLin)
  let sumLin : (T → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun f => ∑ t, f t
      map_add' := fun f g => by simp [sum_add_distrib]
      map_smul' := fun a f => by simp [mul_sum] }
  have hrange_le : LinearMap.range Lap ≤ LinearMap.ker sumLin := by
    rintro _ ⟨q, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ t, ∑ s, c s t * (q t - m q s) = 0
    rw [sum_comm]
    apply sum_eq_zero; intro s _
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hrow s]
    dsimp [m]
    rw [mul_div_cancel₀ _ (hw s).ne', sub_self]
  -- Rank-nullity: finrank (range Lap) = finrank (ker sumLin), hence range Lap = ker sumLin!
  have hker_dim : Module.finrank ℚ (LinearMap.ker Lap) ≤ 1 := by
    calc Module.finrank ℚ (LinearMap.ker Lap)
        ≤ Module.finrank ℚ (Submodule.span ℚ {(fun _ : T => (1 : ℚ))}) :=
          Submodule.finrank_mono hker_le
      _ ≤ 1 := by
          have h := finrank_span_le_card (R := ℚ) ({(fun _ : T => (1 : ℚ))} : Set (T → ℚ))
          simpa using h
  have hsum_surj : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    intro a _
    obtain ⟨t₀⟩ := ‹Nonempty T›
    refine ⟨fun t => if t = t₀ then a else 0, ?_⟩
    change ∑ t, (if t = t₀ then a else 0) = a
    simp
  have hker_sum_dim : Module.finrank ℚ (LinearMap.ker sumLin) + 1 = Module.finrank ℚ (T → ℚ) := by
    have h := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hsum_surj, finrank_top, Module.finrank_self] at h
    omega
  have hlap_rn := LinearMap.finrank_range_add_finrank_ker Lap
  have hrange_dim : Module.finrank ℚ (LinearMap.range Lap) = Module.finrank ℚ (LinearMap.ker sumLin) := by
    have hle := Submodule.finrank_mono hrange_le
    omega
  have hrange_eq : LinearMap.range Lap = LinearMap.ker sumLin :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hrange_dim
  have hr_mem : r ∈ LinearMap.range Lap := by
    rw [hrange_eq, LinearMap.mem_ker]
    exact hr
  obtain ⟨q, hq⟩ := hr_mem
  exact ⟨q, fun t => congrFun hq t⟩

/-!
## Part 5A: Exact `Dcut` decomposition, local/superadditive lower bounds, and `side_sum_le`
-/

lemma ofCuts_part_le (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m)
    (i : Fin (m + 1)) : (ofCuts n m A hA i).val ≤ n - m := by
  have hv := ofCuts_valid n m hn A hA
  have hsum := hv.2
  have hpos := hv.1
  have hsplit := Finset.add_sum_erase (univ : Finset (Fin (m + 1)))
    (fun j => (ofCuts n m A hA j).val) (mem_univ i)
  have hge : m ≤ ∑ j ∈ (univ : Finset (Fin (m + 1))).erase i, (ofCuts n m A hA j).val := by
    calc m = ((univ : Finset (Fin (m + 1))).erase i).card := by
            rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]; omega
      _ = ∑ _j ∈ (univ : Finset (Fin (m + 1))).erase i, 1 := by simp
      _ ≤ ∑ j ∈ (univ : Finset (Fin (m + 1))).erase i, (ofCuts n m A hA j).val :=
            sum_le_sum fun j _ => hpos j
  omega

lemma leftPart_le_excess (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m)
    (y : Fin (n - 1)) (hy : y ∈ A) : leftPart n A y ≤ n - m := by
  have hmem : y ∈ Set.range (A.orderEmbOfFin hA) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨i, rfl⟩ := hmem
  rw [(orderEmb_leftPart_rightPart n m A hA i).1]
  exact ofCuts_part_le n m hn A hA i.castSucc

lemma rightPart_le_excess (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m)
    (y : Fin (n - 1)) (hy : y ∈ A) : rightPart n A y ≤ n - m := by
  have hmem : y ∈ Set.range (A.orderEmbOfFin hA) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨i, rfl⟩ := hmem
  rw [(orderEmb_leftPart_rightPart n m A hA i).2]
  exact ofCuts_part_le n m hn A hA i.succ

lemma insert_uv_sum_le (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m)
    (x : Fin (n - 1)) (hxA : x ∉ A) :
    leftPart n (insert x A) x + rightPart n (insert x A) x ≤ n - m := by
  by_cases hL : (A.filter (· < x)).Nonempty
  · have hyL := (rightPart_insert_at_left_nbr A x hxA hL).2.2
    rw [← hyL]
    have hmem : (A.filter (· < x)).max' hL ∈ A :=
      (mem_filter.mp (Finset.max'_mem (A.filter (· < x)) hL)).1
    exact rightPart_le_excess n m hn A hA _ hmem
  · by_cases hR : (A.filter (x < ·)).Nonempty
    · have hyR := (leftPart_insert_at_right_nbr A x hxA hR).2.2
      rw [← hyR]
      have hmem : (A.filter (x < ·)).min' hR ∈ A :=
        (mem_filter.mp (Finset.min'_mem (A.filter (x < ·)) hR)).1
      exact leftPart_le_excess n m hn A hA _ hmem
    · -- A is empty!
      have hAe : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rcases lt_trichotomy z x with hlt | rfl | hgt
        · exact hL ⟨z, mem_filter.mpr ⟨hz, hlt⟩⟩
        · exact hxA hz
        · exact hR ⟨z, mem_filter.mpr ⟨hz, hgt⟩⟩
      have hm0 : m = 0 := by rw [← hA, hAe, card_empty]
      have hlb : leftBd n (insert x A) x ≤ x.val := leftBd_le n (insert x A) x
      have hrb1 : x.val + 1 < rightBd n (insert x A) x := rightBd_gt n (insert x A) x
      have hrb2 : rightBd n (insert x A) x ≤ n := rightBd_le n (insert x A) x
      unfold leftPart rightPart
      omega

lemma Dcut_exact_decomp (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    let s := ofCuts n m A hA
    Dcut n A = (5 * (m : ℚ) - 2 * (n : ℚ) + 2) / 6 +
      ((((s ⟨0, by omega⟩).val : ℚ) - 1) + (((s ⟨m, by omega⟩).val : ℚ) - 1)) / 6 +
      ∑ i : Fin m, slack (s i.castSucc).val (s i.succ).val := by
  intro s
  rw [Dcut_eq_sum_ofCuts n m A hA]
  have hv := ofCuts_valid n m hn A hA
  let e : Fin (m + 1) → ℚ := fun j => ((s j).val : ℚ) - 1
  have hsum_s : (∑ j : Fin (m + 1), ((s j).val : ℚ)) = (n : ℚ) := by
    exact_mod_cast hv.2
  have hsum_e : (∑ j : Fin (m + 1), e j) = (n : ℚ) - ((m : ℚ) + 1) := by
    simp only [e, sum_sub_distrib, hsum_s, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_one]
  have hcast : (∑ i : Fin m, e i.castSucc) + e ⟨m, by omega⟩ = ∑ j : Fin (m + 1), e j := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hsucc : e ⟨0, by omega⟩ + (∑ i : Fin m, e i.succ) = ∑ j : Fin (m + 1), e j := by
    rw [Fin.sum_univ_succ]; rfl
  have hpair : ∑ i : Fin m, (e i.castSucc + e i.succ) =
      2 * ((n : ℚ) - ((m : ℚ) + 1)) - (e ⟨0, by omega⟩ + e ⟨m, by omega⟩) := by
    rw [sum_add_distrib]; linarith
  have hsum_slack : ∑ i : Fin m, slack (s i.castSucc).val (s i.succ).val =
      (∑ i : Fin m, invB (s i.castSucc).val (s i.succ).val) -
      ((m : ℚ) / 2 - (∑ i : Fin m, (e i.castSucc + e i.succ)) / 6) := by
    unfold slack
    rw [sum_sub_distrib]
    have hlin : ∑ i : Fin m, ((1 : ℚ) / 2 - (((s i.castSucc).val : ℚ) + ((s i.succ).val : ℚ) - 2) / 6) =
        (m : ℚ) / 2 - (∑ i : Fin m, (e i.castSucc + e i.succ)) / 6 := by
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div]
      congr 1
      · ring
      · congr 1; apply sum_congr rfl; intro i _; dsimp [e]; ring
    rw [hlin]
  rw [hsum_slack, hpair]
  dsimp [e]
  ring

lemma Dcut_ge_Dmin (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    (5 * (m : ℚ) - 2 * (n : ℚ) + 2) / 6 ≤ Dcut n A := by
  have hd := Dcut_exact_decomp n m hn A hA
  dsimp only at hd
  rw [hd]
  have hv := ofCuts_valid n m hn A hA
  have h0 : (0 : ℚ) ≤ ((ofCuts n m A hA ⟨0, by omega⟩).val : ℚ) - 1 := by
    have := hv.1 ⟨0, by omega⟩; exact sub_nonneg.mpr (by exact_mod_cast this)
  have hm : (0 : ℚ) ≤ ((ofCuts n m A hA ⟨m, by omega⟩).val : ℚ) - 1 := by
    have := hv.1 ⟨m, by omega⟩; exact sub_nonneg.mpr (by exact_mod_cast this)
  have hsl : (0 : ℚ) ≤ ∑ i : Fin m, slack (ofCuts n m A hA i.castSucc).val (ofCuts n m A hA i.succ).val :=
    sum_nonneg fun i _ => slack_nonneg (hv.1 i.castSucc) (hv.1 i.succ)
  linarith

lemma Dcut_le_Dmax (n m : ℕ) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    Dcut n A ≤ (m : ℚ) / 2 := by
  unfold Dcut beta
  calc ∑ y ∈ A, invB (leftPart n A y) (rightPart n A y)
      ≤ ∑ _y ∈ A, (1 / 2 : ℚ) :=
        sum_le_sum fun y _ => invB_le_half (leftPart_pos n A y) (rightPart_pos n A y)
    _ = (m : ℚ) / 2 := by rw [sum_const, hA, nsmul_eq_mul]; ring

lemma Dcut_ge_local_slack (n m : ℕ) (hn : 0 < n) (hnm : n - m ≤ 10)
    (A : Finset (Fin (n - 1))) (hA : A.card = m) (i : Fin m) :
    let s := ofCuts n m A hA
    (5 * (m : ℚ) - 2 * (n : ℚ) + 2) / 6 +
      slack (s i.castSucc).val (s i.succ).val +
      slack 1 (s i.castSucc).val + slack 1 (s i.succ).val ≤ Dcut n A := by
  intro s
  have hd := Dcut_exact_decomp n m hn A hA
  dsimp only at hd
  change Dcut n A = _ at hd
  rw [hd]
  have hv := ofCuts_valid n m hn A hA
  have hle : ∀ j, (s j).val ≤ 10 := fun j => (ofCuts_part_le n m hn A hA j).trans hnm
  let f : Fin m → ℚ := fun j => slack (s j.castSucc).val (s j.succ).val
  have hf_nn : ∀ j, 0 ≤ f j := fun j => slack_nonneg (hv.1 j.castSucc) (hv.1 j.succ)
  have h0_nn : (0 : ℚ) ≤ ((s ⟨0, by omega⟩).val : ℚ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hv.1 ⟨0, by omega⟩)
  have hm_nn : (0 : ℚ) ≤ ((s ⟨m, by omega⟩).val : ℚ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast hv.1 ⟨m, by omega⟩)
  -- Left contribution: either i.val = 0 (use end_ge_slack) or i.val > 0 (use index i - 1)
  -- Right contribution: either i.val + 1 = m (use end_ge_slack) or i.val + 1 < m (use index i + 1)
  -- Notice indices (i - 1), i, (i + 1) are pairwise distinct when they exist!
  by_cases hi0 : i.val = 0 <;> by_cases him : i.val + 1 = m
  · -- Both endpoints!
    have heq0 : i.castSucc = ⟨0, by omega⟩ := Fin.ext hi0
    have heqm : i.succ = ⟨m, by omega⟩ := Fin.ext him
    have h1 : slack 1 (s i.castSucc).val ≤ (((s ⟨0, by omega⟩).val : ℚ) - 1) / 6 := by
      rw [← heq0]; exact end_ge_slack (hv.1 i.castSucc)
    have h2 : slack 1 (s i.succ).val ≤ (((s ⟨m, by omega⟩).val : ℚ) - 1) / 6 := by
      rw [← heqm]; exact end_ge_slack (hv.1 i.succ)
    have h3 : f i ≤ ∑ j : Fin m, f j := single_le_sum (fun j _ => hf_nn j) (mem_univ i)
    linarith
  · -- Left is endpoint, right has i + 1 < m
    have heq0 : i.castSucc = ⟨0, by omega⟩ := Fin.ext hi0
    have h1 : slack 1 (s i.castSucc).val ≤ (((s ⟨0, by omega⟩).val : ℚ) - 1) / 6 := by
      rw [← heq0]; exact end_ge_slack (hv.1 i.castSucc)
    let ir : Fin m := ⟨i.val + 1, by omega⟩
    have hir_ne : i ≠ ir := fun h => by have := congrArg Fin.val h; dsimp [ir] at this; omega
    have hsub : ({i, ir} : Finset (Fin m)) ⊆ univ := subset_univ _
    have hsum2 : f i + f ir ≤ ∑ j : Fin m, f j := by
      calc f i + f ir = ∑ j ∈ ({i, ir} : Finset (Fin m)), f j := by
            rw [sum_pair hir_ne]
        _ ≤ ∑ j : Fin m, f j := sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hf_nn j
    have hir_eq : ir.castSucc = i.succ := Fin.ext rfl
    have h2 : slack 1 (s i.succ).val ≤ f ir := by
      dsimp [f]; rw [hir_eq]
      exact slack_ge_one_right (hv.1 i.succ) (hv.1 ir.succ) (hle i.succ) (hle ir.succ)
    linarith
  · -- Right is endpoint, left has i > 0
    have heqm : i.succ = ⟨m, by omega⟩ := Fin.ext him
    have h2 : slack 1 (s i.succ).val ≤ (((s ⟨m, by omega⟩).val : ℚ) - 1) / 6 := by
      rw [← heqm]; exact end_ge_slack (hv.1 i.succ)
    let il : Fin m := ⟨i.val - 1, by omega⟩
    have hil_ne : il ≠ i := fun h => by have := congrArg Fin.val h; dsimp [il] at this; omega
    have hsum2 : f il + f i ≤ ∑ j : Fin m, f j := by
      calc f il + f i = ∑ j ∈ ({il, i} : Finset (Fin m)), f j := by
            rw [sum_pair hil_ne]
        _ ≤ ∑ j : Fin m, f j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf_nn j
    have hil_eq : il.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    have h1 : slack 1 (s i.castSucc).val ≤ f il := by
      dsimp [f]; rw [hil_eq]
      exact slack_ge_one_left (hv.1 il.castSucc) (hv.1 i.castSucc) (hle il.castSucc) (hle i.castSucc)
    linarith
  · -- Interior: both i - 1 and i + 1 exist!
    let il : Fin m := ⟨i.val - 1, by omega⟩
    let ir : Fin m := ⟨i.val + 1, by omega⟩
    have hne1 : il ≠ i := fun h => by have := congrArg Fin.val h; dsimp [il] at this; omega
    have hne2 : il ≠ ir := fun h => by have := congrArg Fin.val h; dsimp [il, ir] at this; omega
    have hne3 : i ≠ ir := fun h => by have := congrArg Fin.val h; dsimp [ir] at this; omega
    have hsum3 : f il + f i + f ir ≤ ∑ j : Fin m, f j := by
      calc f il + f i + f ir = ∑ j ∈ ({il, i, ir} : Finset (Fin m)), f j := by
            rw [sum_insert (by simp [hne1, hne2]), sum_pair hne3]; ring
        _ ≤ ∑ j : Fin m, f j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hf_nn j
    have hil_eq : il.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
    have hir_eq : ir.castSucc = i.succ := Fin.ext rfl
    have h1 : slack 1 (s i.castSucc).val ≤ f il := by
      dsimp [f]; rw [hil_eq]
      exact slack_ge_one_left (hv.1 il.castSucc) (hv.1 i.castSucc) (hle il.castSucc) (hle i.castSucc)
    have h2 : slack 1 (s i.succ).val ≤ f ir := by
      dsimp [f]; rw [hir_eq]
      exact slack_ge_one_right (hv.1 i.succ) (hv.1 ir.succ) (hle i.succ) (hle ir.succ)
    linarith

lemma Dcut_ge_superadd (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hnm : n - m ≤ 10)
    (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    let s := ofCuts n m A hA
    (5 * (m : ℚ) - 2 * (n : ℚ) + 2) / 6 +
      psiEnd (s ⟨0, by omega⟩).val + psiEnd (s ⟨m, by omega⟩).val +
      ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m),
        psiInt (s j).val ≤ Dcut n A := by
  intro s
  have hd := Dcut_exact_decomp n m hn A hA
  dsimp only at hd
  change Dcut n A = _ at hd
  rw [hd]
  have hv := ofCuts_valid n m hn A hA
  have hle : ∀ j, (s j).val ≤ 10 := fun j => (ofCuts_part_le n m hn A hA j).trans hnm
  have hsl : ∑ i : Fin m, (slack 1 (s i.castSucc).val + slack 1 (s i.succ).val) ≤
      ∑ i : Fin m, slack (s i.castSucc).val (s i.succ).val :=
    sum_le_sum fun i _ => slack_superadd (hv.1 i.castSucc) (hv.1 i.succ) (hle i.castSucc) (hle i.succ)
  -- Re-index ∑ i : Fin m, (g i.castSucc + g i.succ) = g 0 + g m + ∑_{0 < j < m} 2 * g j!
  let g : Fin (m + 1) → ℚ := fun j => slack 1 (s j).val
  have hreindex : ∑ i : Fin m, (g i.castSucc + g i.succ) =
      g ⟨0, by omega⟩ + g ⟨m, by omega⟩ +
      ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m), 2 * g j := by
    have h1 : (∑ i : Fin m, g i.castSucc) + g ⟨m, by omega⟩ = ∑ j : Fin (m + 1), g j := by
      rw [Fin.sum_univ_castSucc]; rfl
    have h2 : g ⟨0, by omega⟩ + (∑ i : Fin m, g i.succ) = ∑ j : Fin (m + 1), g j := by
      rw [Fin.sum_univ_succ]; rfl
    have h0m : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hpart : (∑ j : Fin (m + 1), g j) =
        g ⟨0, by omega⟩ + g ⟨m, by omega⟩ +
        ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m), g j := by
      have hset : (univ : Finset (Fin (m + 1))) =
          insert ⟨0, by omega⟩ (insert ⟨m, by omega⟩
            ((univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m))) := by
        ext j; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
        have hj := j.isLt
        by_cases h0 : j.val = 0
        · exact Or.inl (Fin.ext h0)
        · by_cases hjm : j.val = m
          · exact Or.inr (Or.inl (Fin.ext hjm))
          · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      have hn0 : (⟨0, by omega⟩ : Fin (m + 1)) ∉ insert ⟨m, by omega⟩
          ((univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m)) := by
        simp [Fin.ext_iff, hm.ne]
      have hnm' : (⟨m, by omega⟩ : Fin (m + 1)) ∉
          (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m) := by
        simp
      conv_lhs => rw [hset]
      rw [sum_insert hn0, sum_insert hnm']; ring
    rw [sum_add_distrib, ← mul_sum]
    linarith
  unfold psiEnd psiInt
  change _ ≤ _
  have hrew : ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m),
      2 * slack 1 (s j).val =
      ∑ j ∈ (univ : Finset (Fin (m + 1))).filter (fun j => 0 < j.val ∧ j.val < m), 2 * g j := rfl
  linarith

lemma side_sum_le_uv (n m : ℕ) (hn : 0 < n) (hnm : n - m ≤ 10)
    (A : Finset (Fin (n - 1))) (hA : A.card = m) (x : Fin (n - 1)) (hxA : x ∉ A) :
    let S := insert x A
    let u := leftPart n S x
    let v := rightPart n S x
    ∑ y ∈ A, (beta n S y - beta n A y) ≤ (invB 1 u - invB 1 (u + v)) + (invB 1 v - invB 1 (u + v)) := by
  intro S u v
  have huv10 : u + v ≤ 10 := (insert_uv_sum_le n m hn A hA x hxA).trans hnm
  have hu1 : 1 ≤ u := leftPart_pos n S x
  have hv1 : 1 ≤ v := rightPart_pos n S x
  have hnonneg : ∀ y ∈ A, 0 ≤ beta n S y - beta n A y := by
    intro y _
    apply sub_nonneg.mpr
    unfold beta
    have hsub : A ⊆ S := subset_insert x A
    exact (invB_anti_right (rightPart_anti hsub y)).trans (invB_anti_left (leftPart_anti hsub y))
  -- Split A into {y ∈ A | y < x} and {y ∈ A | x < y}!
  let AL := A.filter (· < x)
  let AR := A.filter (x < ·)
  have hdisj : Disjoint AL AR := by
    rw [Finset.disjoint_left]; intro y h1 h2
    exact not_lt_of_gt (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hunion : AL ∪ AR = A := by
    ext y; simp only [AL, AR, mem_union, mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      rcases lt_trichotomy y x with h | rfl | h
      · exact Or.inl ⟨hy, h⟩
      · exact absurd hy hxA
      · exact Or.inr ⟨hy, h⟩
  have hsplit_sum : ∑ y ∈ A, (beta n S y - beta n A y) =
      (∑ y ∈ AL, (beta n S y - beta n A y)) + ∑ y ∈ AR, (beta n S y - beta n A y) := by
    rw [← sum_union hdisj, hunion]
  rw [hsplit_sum]
  have hLsum : ∑ y ∈ AL, (beta n S y - beta n A y) ≤ invB 1 u - invB 1 (u + v) := by
    by_cases hL : AL.Nonempty
    · let yL := AL.max' hL
      have hyL : yL ∈ AL := Finset.max'_mem AL hL
      have hrest : ∑ y ∈ AL.erase yL, (beta n S y - beta n A y) = 0 := by
        apply sum_eq_zero; intro y hy
        have hyne : y ≠ yL := (mem_erase.mp hy).1
        have hyAL : y ∈ AL := (mem_erase.mp hy).2
        have hyx : y < x := (mem_filter.mp hyAL).2
        have hylt : y < yL := lt_of_le_of_ne (Finset.le_max' AL y hyAL) hyne
        have hyLA : yL ∈ A := (mem_filter.mp hyL).1
        have hyLx : yL < x := (mem_filter.mp hyL).2
        have hlp : leftPart n S y = leftPart n A y := by
          unfold leftPart; rw [leftBd_insert_eq_of_le A x y hyx.le]
        have hrp : rightPart n S y = rightPart n A y := by
          unfold rightPart; rw [rightBd_insert_eq_of_between A x y yL hyLA hylt hyLx]
        unfold beta; rw [hlp, hrp, sub_self]
      rw [← Finset.add_sum_erase AL _ hyL, hrest, add_zero]
      obtain ⟨hl1, hr1, hr2⟩ := rightPart_insert_at_left_nbr A x hxA hL
      change beta n S yL - beta n A yL ≤ _
      unfold beta
      rw [hl1, hr1, hr2]
      have hyLA : yL ∈ A := (mem_filter.mp hyL).1
      have hlpos : 1 ≤ leftPart n A yL := leftPart_pos n A yL
      have hl10 : leftPart n A yL ≤ 10 := (leftPart_le_excess n m hn A hA yL hyLA).trans hnm
      exact side_diff_le_one hlpos hu1 hv1 hl10 huv10
    · rw [Finset.not_nonempty_iff_eq_empty.mp hL, sum_empty]
      exact sub_nonneg.mpr (invB_anti_right (Nat.le_add_right u v))
  have hRsum : ∑ y ∈ AR, (beta n S y - beta n A y) ≤ invB 1 v - invB 1 (u + v) := by
    by_cases hR : AR.Nonempty
    · let yR := AR.min' hR
      have hyR : yR ∈ AR := Finset.min'_mem AR hR
      have hrest : ∑ y ∈ AR.erase yR, (beta n S y - beta n A y) = 0 := by
        apply sum_eq_zero; intro y hy
        have hyne : y ≠ yR := (mem_erase.mp hy).1
        have hyAR : y ∈ AR := (mem_erase.mp hy).2
        have hxy : x < y := (mem_filter.mp hyAR).2
        have hygt : yR < y := lt_of_le_of_ne (Finset.min'_le AR y hyAR) (Ne.symm hyne)
        have hyRA : yR ∈ A := (mem_filter.mp hyR).1
        have hxyR : x < yR := (mem_filter.mp hyR).2
        have hlp : leftPart n S y = leftPart n A y := by
          unfold leftPart; rw [leftBd_insert_eq_of_between A x y yR hyRA hxyR hygt]
        have hrp : rightPart n S y = rightPart n A y := by
          unfold rightPart; rw [rightBd_insert_eq_of_ge A x y hxy.le]
        unfold beta; rw [hlp, hrp, sub_self]
      rw [← Finset.add_sum_erase AR _ hyR, hrest, add_zero]
      obtain ⟨hr1, hl1, hl2⟩ := leftPart_insert_at_right_nbr A x hxA hR
      change beta n S yR - beta n A yR ≤ _
      unfold beta
      rw [hr1, hl1, hl2, invB_comm v (rightPart n A yR), invB_comm (u + v) (rightPart n A yR),
        add_comm u v]
      have hyRA : yR ∈ A := (mem_filter.mp hyR).1
      have hrpos : 1 ≤ rightPart n A yR := rightPart_pos n A yR
      have hr10 : rightPart n A yR ≤ 10 := (rightPart_le_excess n m hn A hA yR hyRA).trans hnm
      exact side_diff_le_one hrpos hv1 hu1 hr10 (by omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR, sum_empty]
      exact sub_nonneg.mpr (invB_anti_right (Nat.le_add_left v u))
  linarith

lemma Dcut_insert_sub_le (n m : ℕ) (hn : 0 < n) (hnm : n - m ≤ 10)
    (A : Finset (Fin (n - 1))) (hA : A.card = m) (x : Fin (n - 1)) (hxA : x ∉ A) :
    Dcut n (insert x A) - Dcut n A ≤ 5 / 6 := by
  have hdiff : Dcut n (insert x A) - Dcut n A =
      beta n (insert x A) x + ∑ y ∈ A, (beta n (insert x A) y - beta n A y) := by
    unfold Dcut
    rw [sum_insert hxA, sum_sub_distrib]
    ring
  rw [hdiff]
  have hs := side_sum_le_uv n m hn hnm A hA x hxA
  dsimp only at hs
  have h56 := single_cut_inc_le_five_sixths (leftPart_pos n (insert x A) x)
    (rightPart_pos n (insert x A) x) ((insert_uv_sum_le n m hn A hA x hxA).trans hnm)
  have hbx : beta n (insert x A) x = invB (leftPart n (insert x A) x) (rightPart n (insert x A) x) := rfl
  linarith

lemma Dcut_lt_insert (n : ℕ) (A : Finset (Fin (n - 1))) (x : Fin (n - 1)) (hxA : x ∉ A) :
    Dcut n A < Dcut n (insert x A) := by
  unfold Dcut
  rw [sum_insert hxA]
  have hbx : 0 < beta n (insert x A) x := invB_pos _ _
  have hle : ∑ y ∈ A, beta n A y ≤ ∑ y ∈ A, beta n (insert x A) y := by
    apply sum_le_sum; intro y _
    unfold beta
    have hsub : A ⊆ insert x A := subset_insert x A
    exact (invB_anti_right (rightPart_anti hsub y)).trans (invB_anti_left (leftPart_anti hsub y))
  linarith

lemma side_sum_le_delta2 (n k : ℕ) (δ₂ : ℚ)
    (hcase : (n = 21 ∧ k = 15 ∧ δ₂ = 1 / 17) ∨ (n = 32 ∧ k = 23 ∧ δ₂ = 11 / 274))
    (A : Finset (Fin (n - 1))) (hA : A.card = k - 1) (x : Fin (n - 1)) (hxA : x ∉ A) :
    ∑ y ∈ A, (beta n (insert x A) y - beta n A y) ≤ δ₂ * Dcut n (insert x A) := by
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hnm : n - (k - 1) ≤ 10 := by rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hnmS : n - k ≤ 10 := by rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  let S := insert x A
  have hS : S.card = k := by
    rw [card_insert_of_notMem hxA, hA]
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hside := side_sum_le_uv n (k - 1) hn hnm A hA x hxA
  have hxS : x ∈ S := mem_insert_self x A
  have hxmem : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
  obtain ⟨i, hi⟩ := hxmem
  have hDloc := Dcut_ge_local_slack n k hn hnmS S hS i
  obtain ⟨hl, hr⟩ := orderEmb_leftPart_rightPart n k S hS i
  rw [hi] at hl hr
  have hDloc' : (5 * (k : ℚ) - 2 * (n : ℚ) + 2) / 6 +
      slack (leftPart n S x) (rightPart n S x) +
      slack 1 (leftPart n S x) + slack 1 (rightPart n S x) ≤ Dcut n S := by
    dsimp only at hDloc
    rwa [← hl, ← hr] at hDloc
  have hu1 : 1 ≤ leftPart n S x := leftPart_pos n S x
  have hv1 : 1 ≤ rightPart n S x := rightPart_pos n S x
  have huv := insert_uv_sum_le n (k - 1) hn A hA x hxA
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hrat := side_ratio_21 hu1 hv1 (by omega)
    dsimp only at hside
    norm_num at hDloc'
    linarith
  · have hrat := side_ratio_32 hu1 hv1 (by omega)
    dsimp only at hside
    norm_num at hDloc'
    linarith

/-!
## Part 5B: Bijection `toCuts` ↔ `ofCuts`, Edge Equivalence, and Exact Cut-Set Weights
-/

def prefCut (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s)
    (j : Fin m) : Fin (n - 1) :=
  ⟨(∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val), (s i).val) - 1, by
    have hlast_pos : 1 ≤ (s ⟨m, by omega⟩).val := hv.1 ⟨m, by omega⟩
    have hnotmem : (⟨m, by omega⟩ : Fin (m + 1)) ∉
        (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val) := by
      simp only [mem_filter, mem_univ, true_and]; have := j.isLt; omega
    have hsum_le : (∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val), (s i).val) +
        (s ⟨m, by omega⟩).val ≤ n := by
      have hsub : insert (⟨m, by omega⟩ : Fin (m + 1))
          ((univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val)) ⊆ univ := subset_univ _
      have h1 := sum_le_sum_of_subset_of_nonneg (f := fun i : Fin (m + 1) => (s i).val)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_insert hnotmem, hv.2] at h1
      omega
    have h0_mem : (⟨0, by omega⟩ : Fin (m + 1)) ∈
        (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val) := by
      simp only [mem_filter, mem_univ, true_and]; omega
    have hge1 : 1 ≤ ∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j.val), (s i).val :=
      le_trans (hv.1 ⟨0, by omega⟩)
        (single_le_sum (f := fun i : Fin (m + 1) => (s i).val) (fun _ _ => Nat.zero_le _) h0_mem)
    omega⟩

lemma prefCut_strictMono (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s) :
    StrictMono (prefCut n m s hv) := by
  intro j₁ j₂ hlt
  have hjlt : j₁.val < j₂.val := hlt
  change (∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₁.val), (s i).val) - 1 <
         (∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₂.val), (s i).val) - 1
  have hsub : insert (⟨j₂.val, by omega⟩ : Fin (m + 1))
      ((univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₁.val)) ⊆
      (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₂.val) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi1
    · simp only [mem_filter, mem_univ, true_and]; omega
    · simp only [mem_filter, mem_univ, true_and] at hi1 ⊢; omega
  have hnotmem : (⟨j₂.val, by omega⟩ : Fin (m + 1)) ∉
      (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₁.val) := by
    simp only [mem_filter, mem_univ, true_and]; omega
  have hle := sum_le_sum_of_subset_of_nonneg (f := fun i : Fin (m + 1) => (s i).val)
    hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hnotmem] at hle
  have hpos : 1 ≤ (s ⟨j₂.val, by omega⟩).val := hv.1 ⟨j₂.val, by omega⟩
  have h0_mem : (⟨0, by omega⟩ : Fin (m + 1)) ∈
      (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₁.val) := by
    simp only [mem_filter, mem_univ, true_and]; omega
  have hge1 : 1 ≤ ∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ j₁.val), (s i).val :=
    le_trans (hv.1 ⟨0, by omega⟩)
      (single_le_sum (f := fun i : Fin (m + 1) => (s i).val) (fun _ _ => Nat.zero_le _) h0_mem)
  omega

def toCuts (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s) :
    Finset (Fin (n - 1)) :=
  (univ : Finset (Fin m)).image (prefCut n m s hv)

lemma toCuts_card (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s) :
    (toCuts n m s hv).card = m := by
  unfold toCuts
  rw [card_image_of_injective _ (prefCut_strictMono n m s hv).injective, card_univ, Fintype.card_fin]

lemma orderEmb_toCuts (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s) :
    ⇑((toCuts n m s hv).orderEmbOfFin (toCuts_card n m s hv)) = prefCut n m s hv := by
  exact (Finset.orderEmbOfFin_unique (toCuts_card n m s hv)
    (fun i => mem_image.mpr ⟨i, mem_univ _, rfl⟩) (prefCut_strictMono n m s hv)).symm

lemma ofCuts_toCuts (n m : ℕ) (s : Fin (m + 1) → Fin (n + 1)) (hv : Valid n (m + 1) s) :
    ofCuts n m (toCuts n m s hv) (toCuts_card n m s hv) = s := by
  funext i
  apply Fin.ext
  have hpref : ∀ r (hr : r ≤ m + 1),
      bdVec n m (toCuts n m s hv) (toCuts_card n m s hv) ⟨r, by omega⟩ =
        ∑ a ∈ (univ : Finset (Fin (m + 1))).filter (fun a => a.val < r), (s a).val := by
    intro r hr
    unfold bdVec
    split_ifs with h0 hrm
    · dsimp at h0; subst h0; simp
    · dsimp at h0 hrm
      rw [orderEmb_toCuts]
      change (prefCut n m s hv ⟨r - 1, by omega⟩).val + 1 = _
      dsimp [prefCut]
      have h0_mem : (⟨0, by omega⟩ : Fin (m + 1)) ∈
          (univ : Finset (Fin (m + 1))).filter (fun a => a.val ≤ r - 1) := by
        simp only [mem_filter, mem_univ, true_and]; omega
      have hge1 : 1 ≤ ∑ a ∈ (univ : Finset (Fin (m + 1))).filter (fun a => a.val ≤ r - 1), (s a).val :=
        le_trans (hv.1 ⟨0, by omega⟩)
          (single_le_sum (f := fun a : Fin (m + 1) => (s a).val) (fun _ _ => Nat.zero_le _) h0_mem)
      have hfilt : (univ : Finset (Fin (m + 1))).filter (fun a => a.val ≤ r - 1) =
          (univ : Finset (Fin (m + 1))).filter (fun a => a.val < r) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; omega
      rw [← hfilt]; exact Nat.sub_add_cancel hge1
    · dsimp at h0 hrm
      have hrm' : r = m + 1 := by omega
      subst hrm'
      have hfilt : (univ : Finset (Fin (m + 1))).filter (fun a => a.val < m + 1) = univ := by
        ext a; simp only [mem_filter, mem_univ, true_and, iff_true]; exact a.isLt
      rw [hfilt, hv.2]
  change bdVec n m (toCuts n m s hv) (toCuts_card n m s hv) ⟨i.val + 1, by omega⟩ -
         bdVec n m (toCuts n m s hv) (toCuts_card n m s hv) ⟨i.val, by omega⟩ = (s i).val
  rw [hpref (i.val + 1) (by omega), hpref i.val (by omega)]
  have hstep : (univ : Finset (Fin (m + 1))).filter (fun a => a.val < i.val + 1) =
      insert i ((univ : Finset (Fin (m + 1))).filter (fun a => a.val < i.val)) := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro hlt
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with heq | hlt'
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr hlt'
    · rintro (rfl | hlt) <;> omega
  have hnotmem : i ∉ (univ : Finset (Fin (m + 1))).filter (fun a => a.val < i.val) := by
    simp
  rw [hstep, sum_insert hnotmem]
  omega

lemma toCuts_ofCuts (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) :
    toCuts n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA) = A := by
  have hpref : ∀ j : Fin m,
      prefCut n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA) j = A.orderEmbOfFin hA j := by
    intro j
    apply Fin.ext
    dsimp [prefCut]
    have htele : ∀ r (hr : r ≤ m),
        (∑ i ∈ (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ r),
          (ofCuts n m A hA i).val) = bdVec n m A hA ⟨r + 1, by omega⟩ := by
      intro r hr
      induction r with
      | zero =>
        have hf : (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ 0) = {⟨0, by omega⟩} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff]; omega
        rw [hf, sum_singleton]
        change bdVec n m A hA ⟨1, by omega⟩ - bdVec n m A hA ⟨0, by omega⟩ = bdVec n m A hA ⟨1, by omega⟩
        have h0 : bdVec n m A hA ⟨0, by omega⟩ = 0 := by simp [bdVec]
        omega
      | succ r ih =>
        have hf : (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ r + 1) =
            insert ⟨r + 1, by omega⟩ ((univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ r)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        have hnm : (⟨r + 1, by omega⟩ : Fin (m + 1)) ∉
            (univ : Finset (Fin (m + 1))).filter (fun i => i.val ≤ r) := by
          simp
        rw [hf, sum_insert hnm, ih (by omega)]
        change (bdVec n m A hA ⟨r + 2, by omega⟩ - bdVec n m A hA ⟨r + 1, by omega⟩) +
            bdVec n m A hA ⟨r + 1, by omega⟩ = bdVec n m A hA ⟨r + 2, by omega⟩
        have hle : bdVec n m A hA ⟨r + 1, by omega⟩ ≤ bdVec n m A hA ⟨r + 2, by omega⟩ :=
          (bdVec_strictMono n m hn A hA).monotone (by change r + 1 ≤ r + 2; omega)
        omega
    rw [htele j.val (le_of_lt j.isLt)]
    have hbd : bdVec n m A hA ⟨j.val + 1, by omega⟩ = (A.orderEmbOfFin hA j).val + 1 := by
      unfold bdVec
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 ≤ m := j.isLt
      simp only [h1, h2, ↓reduceDIte]
      rfl
    rw [hbd]; omega
  unfold toCuts
  ext z
  simp only [mem_image, mem_univ, true_and, hpref]
  constructor
  · rintro ⟨j, rfl⟩; exact Finset.orderEmbOfFin_mem A hA j
  · intro hz
    have hmem : z ∈ Set.range (A.orderEmbOfFin hA) := by rw [Finset.range_orderEmbOfFin]; exact hz
    exact hmem

lemma prefCut_ofCuts (n m : ℕ) (hn : 0 < n) (A : Finset (Fin (n - 1))) (hA : A.card = m) (j : Fin m) :
    prefCut n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA) j = A.orderEmbOfFin hA j := by
  have h1 := orderEmb_toCuts n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA)
  have h2 := toCuts_ofCuts n m hn A hA
  have hfun : ⇑(A.orderEmbOfFin hA) =
      ⇑((toCuts n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA)).orderEmbOfFin
        (toCuts_card n m (ofCuts n m A hA) (ofCuts_valid n m hn A hA))) :=
    Finset.orderEmbOfFin_unique (toCuts_card n m _ _)
      (fun i => by rw [h2]; exact Finset.orderEmbOfFin_mem A hA i) (A.orderEmbOfFin hA).strictMono
  have hj := congrFun (hfun.trans h1) j
  exact hj.symm

lemma ofCuts_injective (n m : ℕ) (hn : 0 < n) {A B : Finset (Fin (n - 1))}
    (hA : A.card = m) (hB : B.card = m) (heq : ofCuts n m A hA = ofCuts n m B hB) : A = B := by
  have h1 := toCuts_ofCuts n m hn A hA
  have h2 := toCuts_ofCuts n m hn B hB
  rw [← h1, ← h2]
  congr 1

-- Standard merge from (m + 2) parts down to (m + 1) parts (clean, zero Fin.cast!)
def stdMergeFn (m : ℕ) (r : Fin (m + 1)) (i : Fin (m + 2)) : Fin (m + 1) :=
  ⟨if i.val ≤ r.val then i.val else i.val - 1, by split <;> omega⟩

def mergeAt {n m : ℕ} (r : Fin (m + 1)) (s : Fin (m + 2) → Fin (n + 1)) (hv : Valid n (m + 2) s) :
    Fin (m + 1) → Fin (n + 1) :=
  fun j => ⟨∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j),
      (s i).val, by
    have hle : (∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j),
        (s i).val) ≤ ∑ i, (s i).val :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [hv.2] at hle; omega⟩

lemma mergeAt_valid {n m : ℕ} (r : Fin (m + 1)) (s : Fin (m + 2) → Fin (n + 1))
    (hv : Valid n (m + 2) s) : Valid n (m + 1) (mergeAt r s hv) := by
  constructor
  · intro j
    obtain ⟨i, hi⟩ := OMA.R_mo_515645_R1_H2_R1.standard_merge_surjective r j
    change 0 < ∑ x ∈ (univ : Finset (Fin (m + 2))).filter (fun x => stdMergeFn m r x = j), (s x).val
    exact lt_of_lt_of_le (hv.1 i)
      (single_le_sum (f := fun x : Fin (m + 2) => (s x).val) (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_univ i, hi⟩))
  · have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset (Fin (m + 2)))) (t := (univ : Finset (Fin (m + 1))))
      (g := stdMergeFn m r) (fun _ _ => mem_univ _) (fun i => (s i).val)
    change (∑ j : Fin (m + 1), ∑ i ∈ (univ : Finset (Fin (m + 2))).filter _, (s i).val) = n
    rw [hfib, hv.2]

lemma prefCut_mergeAt {n m : ℕ} (r : Fin (m + 1)) (s : Fin (m + 2) → Fin (n + 1))
    (hv : Valid n (m + 2) s) (j : Fin m) :
    prefCut n m (mergeAt r s hv) (mergeAt_valid r s hv) j =
      prefCut n (m + 1) s hv (if j.val < r.val then j.castSucc else j.succ) := by
  apply Fin.ext
  dsimp [prefCut, mergeAt]
  congr 1
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin (m + 2))).filter (fun i => (stdMergeFn m r i).val ≤ j.val))
    (t := (univ : Finset (Fin (m + 1))).filter (fun b => b.val ≤ j.val))
    (g := stdMergeFn m r)
    (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩)
    (fun i => (s i).val)
  have hcongr : (∑ b ∈ (univ : Finset (Fin (m + 1))).filter (fun b => b.val ≤ j.val),
      ∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = b), (s i).val) =
      ∑ b ∈ (univ : Finset (Fin (m + 1))).filter (fun b => b.val ≤ j.val),
      ∑ i ∈ ((univ : Finset (Fin (m + 2))).filter (fun i => (stdMergeFn m r i).val ≤ j.val)).filter
        (fun i => stdMergeFn m r i = b), (s i).val := by
    apply sum_congr rfl; intro b hb
    congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro heq; exact ⟨by rw [heq]; exact (mem_filter.mp hb).2, heq⟩
    · rintro ⟨_, heq⟩; exact heq
  rw [hcongr, hfib]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  change (if i.val ≤ r.val then i.val else i.val - 1) ≤ j.val ↔
    i.val ≤ (if j.val < r.val then j.castSucc else j.succ).val
  by_cases hjr : j.val < r.val
  · simp only [hjr, ↓reduceIte, Fin.val_castSucc]
    by_cases hir : i.val ≤ r.val
    · simp only [hir, ↓reduceIte]
    · simp only [hir, ↓reduceIte]; omega
  · simp only [hjr, ↓reduceIte, Fin.val_succ]
    by_cases hir : i.val ≤ r.val
    · simp only [hir, ↓reduceIte]; omega
    · simp only [hir, ↓reduceIte]; omega

lemma toCuts_mergeAt {n m : ℕ} (r : Fin (m + 1)) (s : Fin (m + 2) → Fin (n + 1))
    (hv : Valid n (m + 2) s) :
    toCuts n m (mergeAt r s hv) (mergeAt_valid r s hv) =
      (toCuts n (m + 1) s hv).erase (prefCut n (m + 1) s hv r) := by
  ext z
  simp only [toCuts, mem_image, mem_univ, true_and, mem_erase, prefCut_mergeAt]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨?_, ⟨if j.val < r.val then j.castSucc else j.succ, rfl⟩⟩
    intro heq
    have hidx := (prefCut_strictMono n (m + 1) s hv).injective heq
    have hval := congrArg Fin.val hidx
    split_ifs at hval <;> simp only [Fin.val_castSucc, Fin.val_succ] at hval <;> omega
  · rintro ⟨hne, ⟨a, rfl⟩⟩
    have har : a ≠ r := fun h => hne (congrArg _ h)
    have hval : a.val ≠ r.val := fun h => har (Fin.ext h)
    by_cases hlt : a.val < r.val
    · refine ⟨⟨a.val, by have := r.isLt; omega⟩, ?_⟩
      simp only [hlt, ↓reduceIte]; rfl
    · refine ⟨⟨a.val - 1, by have := a.isLt; omega⟩, ?_⟩
      have hge : ¬ (a.val - 1 < r.val) := by omega
      simp only [hge, ↓reduceIte]
      congr 1; apply Fin.ext; simp only [Fin.val_succ]; omega

lemma ofCuts_erase_eq_mergeAt {n m : ℕ} (hn : 0 < n) (S : Finset (Fin (n - 1))) (hS : S.card = m + 1)
    (r : Fin (m + 1)) :
    let y := S.orderEmbOfFin hS r
    ofCuts n m (S.erase y) (by rw [card_erase_of_mem (Finset.orderEmbOfFin_mem S hS r), hS]; omega) =
      mergeAt r (ofCuts n (m + 1) S hS) (ofCuts_valid n (m + 1) hn S hS) := by
  intro y
  have hvS := ofCuts_valid n (m + 1) hn S hS
  have h1 := toCuts_mergeAt r (ofCuts n (m + 1) S hS) hvS
  rw [toCuts_ofCuts n (m + 1) hn S hS, prefCut_ofCuts n (m + 1) hn S hS r] at h1
  have h2 := ofCuts_toCuts n m (mergeAt r (ofCuts n (m + 1) S hS) hvS) (mergeAt_valid r _ hvS)
  rw [← h2]
  have hcard : (S.erase y).card = m := by
    rw [card_erase_of_mem (Finset.orderEmbOfFin_mem S hS r), hS]; omega
  -- Both sides are ofCuts of the same set!
  congr 1
  exact h1.symm

-- Exact factorial weight formula for compositions (matches H1 literally!):
def shapeW (n k : ℕ) (s : Fin k → Fin (n + 1)) : ℚ :=
  ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
    n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)

lemma shapeW_pos_iff (n k : ℕ) (s : Fin k → Fin (n + 1)) :
    0 < shapeW n k s ↔ Valid n k s := by
  unfold shapeW Valid
  constructor
  · intro h
    by_contra hv
    rw [if_neg hv] at h
    norm_num at h
  · intro hv
    rw [if_pos hv, Nat.cast_pos]
    have hc := OMA.R_mo_515645_R1.card_surjective_shape_mul_factorial n k (fun i => (s i).val) hv.1 hv.2
    have hdvd : (∏ i, (s i).val.factorial) ∣ n.factorial := ⟨_, by rw [← hc, mul_comm]⟩
    have hpos_p : 0 < ∏ i, (s i).val.factorial := OMA.R_mo_515645_R1_H2_R1.factorial_product_positive s
    have hle : ∏ i, (s i).val.factorial ≤ n.factorial := Nat.le_of_dvd (Nat.factorial_pos n) hdvd
    exact Nat.div_pos hle hpos_p

lemma shapeW_mul_prod (n k : ℕ) (s : Fin k → Fin (n + 1)) (hv : Valid n k s) :
    shapeW n k s * (∏ i, ((s i).val.factorial : ℚ)) = (n.factorial : ℚ) := by
  have hc := OMA.R_mo_515645_R1.card_surjective_shape_mul_factorial n k (fun i => (s i).val) hv.1 hv.2
  have hdvd : (∏ i, (s i).val.factorial) ∣ n.factorial := ⟨_, by rw [← hc, mul_comm]⟩
  unfold shapeW
  unfold Valid at hv
  rw [if_pos hv]
  have hnat : (n.factorial / ∏ i, (s i).val.factorial) * (∏ i, (s i).val.factorial) = n.factorial :=
    Nat.div_mul_cancel hdvd
  have hcast : ((n.factorial / ∏ i, (s i).val.factorial : ℕ) : ℚ) *
      ((∏ i, (s i).val.factorial : ℕ) : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hnat
  simpa only [Nat.cast_prod] using hcast

lemma shapeW_ofCuts_erase {n m : ℕ} (hn : 0 < n) (S : Finset (Fin (n - 1))) (hS : S.card = m + 1)
    (y : Fin (n - 1)) (hy : y ∈ S) :
    shapeW n (m + 1) (ofCuts n m (S.erase y) (by rw [card_erase_of_mem hy, hS]; omega)) =
      shapeW n (m + 2) (ofCuts n (m + 1) S hS) * beta n S y := by
  have hmem : y ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hy
  obtain ⟨r, rfl⟩ := hmem
  set s := ofCuts n (m + 1) S hS
  set t := ofCuts n m (S.erase (S.orderEmbOfFin hS r))
    (by rw [card_erase_of_mem hy, hS]; omega)
  have hvs : Valid n (m + 2) s := ofCuts_valid n (m + 1) hn S hS
  have hvt : Valid n (m + 1) t := ofCuts_valid n m hn _ _
  have ht_eq : t = mergeAt r s hvs := ofCuts_erase_eq_mergeAt hn S hS r
  -- Compute ∏ (t j)! = choose(s r + s (r+1), s r) * ∏ (s i)!
  have hprod_rel : (∏ j : Fin (m + 1), (t j).val.factorial) =
      Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val *
        (∏ i : Fin (m + 2), (s i).val.factorial) := by
    let M (b : Fin (m + 1)) := ∏ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = b),
      (s i).val.factorial
    have hpf : (∏ i : Fin (m + 2), (s i).val.factorial) = ∏ b : Fin (m + 1), M b :=
      (Finset.prod_fiberwise_of_maps_to (fun _ _ => mem_univ _) (fun i => (s i).val.factorial)).symm
    have hsingle : ∀ b : Fin (m + 1), b ≠ r → (t b).val.factorial = M b := by
      intro b hbr
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (OMA.R_mo_515645_R1_H2_R1.standard_merge_single_fiber r b hbr)
      dsimp [M]
      rw [ht_eq]
      change (∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = b), (s i).val).factorial = _
      have hfib_eq : (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = b) = {x} := hx
      rw [hfib_eq, sum_singleton, prod_singleton]
    have hdouble : (t r).val.factorial =
        Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val * M r := by
      dsimp [M]
      rw [ht_eq]
      change (∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = r), (s i).val).factorial = _
      have hfib_eq : (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = r) =
          {r.castSucc, r.succ} := OMA.R_mo_515645_R1_H2_R1.standard_merge_double_fiber r
      have hne : r.castSucc ≠ r.succ := fun h => by
        have := congrArg Fin.val h; simp at this
      rw [hfib_eq, sum_pair hne, prod_pair hne, ← mul_assoc]
      have hc := Nat.choose_mul_factorial_mul_factorial (n := (s r.castSucc).val + (s r.succ).val)
        (k := (s r.castSucc).val) (Nat.le_add_right _ _)
      simpa only [Nat.add_sub_cancel_left] using hc.symm
    rw [hpf, ← Finset.prod_erase_mul univ (fun b => (t b).val.factorial) (mem_univ r),
      ← Finset.prod_erase_mul univ M (mem_univ r), hdouble]
    have hrest : (∏ b ∈ (univ : Finset (Fin (m + 1))).erase r, (t b).val.factorial) =
        ∏ b ∈ (univ : Finset (Fin (m + 1))).erase r, M b :=
      prod_congr rfl fun b hb => hsingle b (mem_erase.mp hb).1
    rw [hrest]; ring
  have hwt := shapeW_mul_prod n (m + 1) t hvt
  have hws := shapeW_mul_prod n (m + 2) s hvs
  have hprod_t_pos : (0 : ℚ) < ∏ j : Fin (m + 1), ((t j).val.factorial : ℚ) :=
    prod_pos fun j _ => by exact_mod_cast Nat.factorial_pos _
  have hprod_s_pos : (0 : ℚ) < ∏ i : Fin (m + 2), ((s i).val.factorial : ℚ) :=
    prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos _
  have hC_pos : (0 : ℚ) < (Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  obtain ⟨hl, hr⟩ := orderEmb_leftPart_rightPart n (m + 1) S hS r
  have hbeta : beta n S (S.orderEmbOfFin hS r) =
      1 / (Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val : ℚ) := by
    unfold beta invB; rw [hl, hr]
  rw [hbeta]
  have hprod_q : (∏ j : Fin (m + 1), ((t j).val.factorial : ℚ)) =
      (Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val : ℚ) *
      (∏ i : Fin (m + 2), ((s i).val.factorial : ℚ)) := by
    have hq : ((∏ j : Fin (m + 1), (t j).val.factorial : ℕ) : ℚ) =
        ((Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val *
          (∏ i : Fin (m + 2), (s i).val.factorial) : ℕ) : ℚ) := by
      exact_mod_cast hprod_rel
    simpa only [Nat.cast_prod, Nat.cast_mul] using hq
  apply mul_right_cancel₀ hprod_t_pos.ne'
  rw [hwt, mul_assoc, hprod_q]
  have hcancel : (1 / (Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val : ℚ)) *
      ((Nat.choose ((s r.castSucc).val + (s r.succ).val) (s r.castSucc).val : ℚ) *
       (∏ i : Fin (m + 2), ((s i).val.factorial : ℚ))) =
      ∏ i : Fin (m + 2), ((s i).val.factorial : ℚ) := by
    field_simp [hC_pos.ne']
  rw [hcancel, hws]

-- Joins predicate matching H1's exact definition:
def shapeJoins (n k : ℕ) (t : Fin k → Fin (n + 1)) (s : Fin (k + 1) → Fin (n + 1)) : Prop :=
  0 < shapeW n k t ∧ 0 < shapeW n (k + 1) s ∧
    ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (t i).val = ∑ j ∈ univ.filter (fun j => g j = i), (s j).val

lemma shapeJoins_ofCuts_iff_subset {n m : ℕ} (hn : 0 < n)
    (A S : Finset (Fin (n - 1))) (hA : A.card = m) (hS : S.card = m + 1) :
    shapeJoins n (m + 1) (ofCuts n m A hA) (ofCuts n (m + 1) S hS) ↔ A ⊆ S := by
  have hvA := ofCuts_valid n m hn A hA
  have hvS := ofCuts_valid n (m + 1) hn S hS
  have hwA : 0 < shapeW n (m + 1) (ofCuts n m A hA) := (shapeW_pos_iff _ _ _).mpr hvA
  have hwS : 0 < shapeW n (m + 2) (ofCuts n (m + 1) S hS) := (shapeW_pos_iff _ _ _).mpr hvS
  constructor
  · rintro ⟨_, _, g, hgM, hgS, hcomp⟩
    obtain ⟨r, hr2, hr1⟩ := OMA.R_mo_515645_R1_H2_R1.adjacent_rank_surjection_fibers g hgS
    have hgeq := OMA.R_mo_515645_R1_H2_R1.monotone_succ_rank_merge_unique hgM
      (OMA.R_mo_515645_R1_H2_R1.standard_merge_monotone r) r hr2
      (OMA.R_mo_515645_R1_H2_R1.standard_merge_double_card r) hr1
      (fun b hba => OMA.R_mo_515645_R1_H2_R1.standard_merge_single_fiber r b hba)
    have hmerge : ofCuts n m A hA = mergeAt r (ofCuts n (m + 1) S hS) hvS := by
      funext j; apply Fin.ext
      rw [hcomp j, hgeq]; rfl
    have her := ofCuts_erase_eq_mergeAt hn S hS r
    have hAeq : A = S.erase (S.orderEmbOfFin hS r) :=
      ofCuts_injective n m hn hA _ (hmerge.trans her.symm)
    rw [hAeq]; exact erase_subset _ _
  · intro hsub
    have hdiff : (S \ A).card = 1 := by
      rw [card_sdiff_of_subset hsub, hS, hA]; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff
    have hyS : y ∈ S := (mem_sdiff.mp (hy_eq ▸ mem_singleton_self y)).1
    have hAeq : A = S.erase y := by
      ext z; simp only [mem_erase]
      constructor
      · intro hzA
        refine ⟨?_, hsub hzA⟩
        rintro rfl
        exact (mem_sdiff.mp (hy_eq ▸ mem_singleton_self z)).2 hzA
      · rintro ⟨hzy, hzS⟩
        by_contra hzA
        have hz_mem : z ∈ S \ A := mem_sdiff.mpr ⟨hzS, hzA⟩
        rw [hy_eq, mem_singleton] at hz_mem
        exact hzy hz_mem
    have hmem : y ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hyS
    obtain ⟨r, rfl⟩ := hmem
    have her := ofCuts_erase_eq_mergeAt hn S hS r
    have hEq : ofCuts n m A hA = mergeAt r (ofCuts n (m + 1) S hS) hvS := by
      subst hAeq; exact her
    refine ⟨hwA, hwS, stdMergeFn m r, OMA.R_mo_515645_R1_H2_R1.standard_merge_monotone r,
      OMA.R_mo_515645_R1_H2_R1.standard_merge_surjective r, fun j => ?_⟩
    rw [hEq]; rfl

/-!
## Part 6A: Cut-set weights, `S_bad` deficit bound, `T_clean` gain bound, and `∃ μ ∈ [1, μ₀]`
-/

abbrev CutSet (n r : ℕ) := {A : Finset (Fin (n - 1)) // A.card = r}

def vC (n m : ℕ) (A : CutSet n m) : ℚ := shapeW n (m + 1) (ofCuts n m A.1 A.2)

def wC (n m : ℕ) (S : CutSet n (m + 1)) : ℚ := shapeW n (m + 2) (ofCuts n (m + 1) S.1 S.2)

def LC (n m : ℕ) (A : CutSet n m) : ℚ :=
  vC n m A * ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / Dcut n (insert x A.1))

lemma vC_pos (n m : ℕ) (hn : 0 < n) (A : CutSet n m) : 0 < vC n m A :=
  (shapeW_pos_iff _ _ _).mpr (ofCuts_valid n m hn A.1 A.2)

lemma wC_pos (n m : ℕ) (hn : 0 < n) (S : CutSet n (m + 1)) : 0 < wC n m S :=
  (shapeW_pos_iff _ _ _).mpr (ofCuts_valid n (m + 1) hn S.1 S.2)

lemma Dcut_pos (n : ℕ) {A : Finset (Fin (n - 1))} (hA : A.Nonempty) : 0 < Dcut n A :=
  sum_pos (fun _ _ => invB_pos _ _) hA

lemma sum_vC_eq (n m : ℕ) (hn : 0 < n) :
    ∑ A : CutSet n m, vC n m A = (((m + 1).factorial * Nat.stirlingSecond n (m + 1) : ℕ) : ℚ) := by
  -- Bijection between CutSet n m and Valid n (m + 1) shapes, plus block_shape_count_formula!
  let k := m + 1
  have hcard_surj : (univ : Finset {f : Fin n → Fin k // Function.Surjective f}).card =
      k.factorial * Nat.stirlingSecond n k := by
    rw [card_univ]
    exact OMA.R_mo_515645_R1.PartitionRank.cardinal_surjections n k
  let shapeOf (u : {f : Fin n → Fin k // Function.Surjective f}) : Fin k → Fin (n + 1) :=
    fun j => ⟨(univ.filter fun i => u.1 i = j).card,
      Nat.lt_succ_of_le (by simpa only [Fintype.card_fin] using Finset.card_le_univ (univ.filter fun i => u.1 i = j))⟩
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset {f : Fin n → Fin k // Function.Surjective f}))
    (t := (univ : Finset (Fin k → Fin (n + 1))))
    (f := shapeOf) (fun _ _ => mem_univ _)
  have hsum_all : (∑ s : Fin k → Fin (n + 1), shapeW n k s) =
      ((k.factorial * Nat.stirlingSecond n k : ℕ) : ℚ) := by
    rw [← hcard_surj, hfib, Nat.cast_sum]
    apply sum_congr rfl; intro s _
    have hb := OMA.R_mo_515645_R1_H2_R1.block_shape_count_formula (n := n) (k := k) s
    unfold shapeW
    exact congrArg (fun x : ℕ => (x : ℚ)) hb.symm
  rw [← hsum_all]
  -- Now restrict sum over Fin k → Fin (n + 1) to image of ofCuts : CutSet n m → (Fin k → Fin (n + 1))!
  let f : CutSet n m → (Fin k → Fin (n + 1)) := fun A => ofCuts n m A.1 A.2
  have hfinj : Function.Injective f := fun A B h =>
    Subtype.ext (ofCuts_injective n m hn A.2 B.2 h)
  have hsum_img : ∑ A : CutSet n m, vC n m A = ∑ s ∈ univ.image f, shapeW n k s := by
    rw [sum_image (fun A _ B _ h => hfinj h)]
    rfl
  rw [hsum_img]
  apply sum_subset (subset_univ _)
  intro s _ hs
  by_contra hne
  have hv : Valid n k s := by
    by_contra hnv
    unfold shapeW at hne
    unfold Valid at hnv
    rw [if_neg hnv] at hne
    norm_num at hne
  apply hs
  exact mem_image.mpr ⟨⟨toCuts n m s hv, toCuts_card n m s hv⟩, mem_univ _, ofCuts_toCuts n m s hv⟩

-- Double-sum swap between A : CutSet n m with x ∉ A and S : CutSet n (m + 1) with y ∈ S!
lemma sum_LC_eq_sum_wC (n m : ℕ) (hn : 0 < n) :
    ∑ A : CutSet n m, LC n m A = ∑ S : CutSet n (m + 1), wC n m S := by
  have hpair_eq : ∀ (A : CutSet n m) (S : CutSet n (m + 1)),
      (if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0) =
      (if h : A.1 ⊆ S.1 then wC n m S *
        (∑ y ∈ S.1 \ A.1, beta n S.1 y) / Dcut n S.1 else 0) := by
    intro A S
    split_ifs with h
    · have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset h, S.2, A.2]; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      have hyS : y ∈ S.1 := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
      have hAeq : A.1 = S.1.erase y := by
        ext z; simp only [mem_erase]
        constructor
        · intro hzA
          refine ⟨?_, h hzA⟩
          rintro rfl; exact (mem_sdiff.mp (hy ▸ mem_singleton_self z)).2 hzA
        · rintro ⟨hzy, hzS⟩
          by_contra hzA
          have hz_mem : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
          rw [hy, mem_singleton] at hz_mem; exact hzy hz_mem
      rw [hy, sum_singleton]
      have hw := shapeW_ofCuts_erase hn S.1 S.2 y hyS
      have hv_eq : vC n m A = shapeW n (m + 1) (ofCuts n m (S.1.erase y)
          (by rw [card_erase_of_mem hyS, S.2]; omega)) := by
        unfold vC; congr 1
        have hA' : A = ⟨S.1.erase y, by rw [card_erase_of_mem hyS, S.2]; omega⟩ := Subtype.ext hAeq
        rw [hA']
      rw [hv_eq, hw]; rfl
    · rfl
  -- LHS = ∑ A, ∑ S, if A ⊆ S then vC A / Dcut S else 0
  have hLHS : ∑ A : CutSet n m, LC n m A =
      ∑ A : CutSet n m, ∑ S : CutSet n (m + 1), if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0 := by
    apply sum_congr rfl; intro A _
    unfold LC
    rw [mul_sum]
    have hfilt : (univ : Finset (CutSet n (m + 1))).filter (fun S => A.1 ⊆ S.1) =
        ((univ : Finset (Fin (n - 1))) \ A.1).attach.image
          (fun x => ⟨insert x.1 A.1, by
            have hx : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
            rw [card_insert_of_notMem hx, A.2]⟩) := by
      ext S; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
      constructor
      · intro hsub
        have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
        have hx_mem : x ∈ (univ : Finset (Fin (n - 1))) \ A.1 :=
          mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2⟩
        refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
        ext z; simp only [mem_insert]
        constructor
        · rintro (rfl | hzA)
          · exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).1
          · exact hsub hzA
        · intro hzS
          by_cases hzA : z ∈ A.1
          · exact Or.inr hzA
          · have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
            rw [hx, mem_singleton] at hz_m; exact Or.inl hz_m
      · rintro ⟨⟨x, _⟩, rfl⟩; exact subset_insert x A.1
    rw [← sum_filter, hfilt, sum_image]
    · rw [← sum_attach ((univ : Finset (Fin (n - 1))) \ A.1)]
      apply sum_congr rfl; intro x _
      ring
    · intro x _ y _ hxy
      have hset : insert x.1 A.1 = insert y.1 A.1 := congrArg Subtype.val hxy
      have hxA : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
      have hx_in : x.1 ∈ insert y.1 A.1 := hset ▸ mem_insert_self x.1 A.1
      rcases mem_insert.mp hx_in with h | h
      · exact Subtype.ext h
      · exact absurd h hxA
  -- RHS = ∑ S, ∑ A, if A ⊆ S then vC A / Dcut S else 0
  have hRHS : ∑ S : CutSet n (m + 1), wC n m S =
      ∑ S : CutSet n (m + 1), ∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0 := by
    apply sum_congr rfl; intro S _
    have hfilt : (univ : Finset (CutSet n m)).filter (fun A => A.1 ⊆ S.1) =
        S.1.attach.image (fun y => ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) := by
      ext A; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
      constructor
      · intro hsub
        have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
        have hyS : y ∈ S.1 := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
        refine ⟨⟨y, hyS⟩, Subtype.ext ?_⟩
        ext z; simp only [mem_erase]
        constructor
        · rintro ⟨hzy, hzS⟩
          by_contra hzA
          have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
          rw [hy, mem_singleton] at hz_m; exact hzy hz_m
        · intro hzA
          refine ⟨?_, hsub hzA⟩
          rintro rfl; exact (mem_sdiff.mp (hy ▸ mem_singleton_self z)).2 hzA
      · rintro ⟨⟨y, _⟩, rfl⟩; exact erase_subset y S.1
    rw [← sum_filter, hfilt, sum_image]
    · have hsum_b : (∑ y ∈ S.1.attach, vC n m ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ /
          Dcut n S.1) = wC n m S * (∑ y ∈ S.1, beta n S.1 y) / Dcut n S.1 := by
        rw [← sum_div, mul_sum, ← sum_attach S.1]
        congr 1; apply sum_congr rfl; intro y _
        exact shapeW_ofCuts_erase hn S.1 S.2 y.1 y.2
      rw [hsum_b]
      have hDpos : 0 < Dcut n S.1 := Dcut_pos n (card_pos.mp (by omega))
      change wC n m S = wC n m S * Dcut n S.1 / Dcut n S.1
      rw [mul_div_cancel_right₀ _ hDpos.ne']
    · intro x _ y _ hxy
      have hset : S.1.erase x.1 = S.1.erase y.1 := congrArg Subtype.val hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      have hx_in : x.1 ∈ S.1.erase y.1 := mem_erase.mpr ⟨hne', x.2⟩
      rw [← hset] at hx_in
      exact (mem_erase.mp hx_in).1 rfl
  rw [hLHS, hRHS, sum_comm]

/-!
## Part 7: One-Step Coupling Contraction, Maximum Principle, and Reduction to `exists_mu_cut`
-/

def cC (n m : ℕ) (S : CutSet n (m + 1)) (A : CutSet n m) : ℚ :=
  if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0

def mC (n m : ℕ) (q : CutSet n m → ℚ) (S : CutSet n (m + 1)) : ℚ :=
  (∑ A : CutSet n m, cC n m S A * q A) / wC n m S

lemma cC_nonneg (n m : ℕ) (hn : 0 < n) (S : CutSet n (m + 1)) (A : CutSet n m) :
    0 ≤ cC n m S A := by
  unfold cC
  split_ifs
  · exact div_nonneg (vC_pos n m hn A).le (Dcut_pos n (card_pos.mp (by omega))).le
  · exact le_rfl

lemma sum_cC_row (n m : ℕ) (hn : 0 < n) (S : CutSet n (m + 1)) :
    ∑ A : CutSet n m, cC n m S A = wC n m S := by
  unfold cC
  have hfilt : (univ : Finset (CutSet n m)).filter (fun A => A.1 ⊆ S.1) =
      S.1.attach.image (fun y => ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) := by
    ext A; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro hsub
      have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      have hyS : y ∈ S.1 := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
      refine ⟨⟨y, hyS⟩, Subtype.ext ?_⟩
      ext z; simp only [mem_erase]
      constructor
      · rintro ⟨hzy, hzS⟩
        by_contra hzA
        have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
        rw [hy, mem_singleton] at hz_m; exact hzy hz_m
      · intro hzA
        refine ⟨?_, hsub hzA⟩
        rintro rfl; exact (mem_sdiff.mp (hy ▸ mem_singleton_self z)).2 hzA
    · rintro ⟨⟨y, _⟩, rfl⟩; exact erase_subset y S.1
  rw [← sum_filter, hfilt, sum_image]
  · have hsum_b : (∑ y ∈ S.1.attach, vC n m ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ /
        Dcut n S.1) = wC n m S * (∑ y ∈ S.1, beta n S.1 y) / Dcut n S.1 := by
      rw [← sum_div, mul_sum, ← sum_attach S.1]
      congr 1; apply sum_congr rfl; intro y _
      exact shapeW_ofCuts_erase hn S.1 S.2 y.1 y.2
    rw [hsum_b]
    have hDpos : 0 < Dcut n S.1 := Dcut_pos n (card_pos.mp (by omega))
    change wC n m S * Dcut n S.1 / Dcut n S.1 = wC n m S
    rw [mul_div_cancel_right₀ _ hDpos.ne']
  · intro x _ y _ hxy
    have hset : S.1.erase x.1 = S.1.erase y.1 := congrArg Subtype.val hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hx_in : x.1 ∈ S.1.erase y.1 := mem_erase.mpr ⟨hne', x.2⟩
    rw [← hset] at hx_in
    exact (mem_erase.mp hx_in).1 rfl

lemma sum_cC_col (n m : ℕ) (A : CutSet n m) :
    ∑ S : CutSet n (m + 1), cC n m S A = LC n m A := by
  unfold cC LC
  rw [mul_sum]
  have hfilt : (univ : Finset (CutSet n (m + 1))).filter (fun S => A.1 ⊆ S.1) =
      ((univ : Finset (Fin (n - 1))) \ A.1).attach.image
        (fun x => ⟨insert x.1 A.1, by
          have hx : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
          rw [card_insert_of_notMem hx, A.2]⟩) := by
    ext S; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro hsub
      have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hx_mem : x ∈ (univ : Finset (Fin (n - 1))) \ A.1 :=
        mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2⟩
      refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
      ext z; simp only [mem_insert]
      constructor
      · rintro (rfl | hzA)
        · exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).1
        · exact hsub hzA
      · intro hzS
        by_cases hzA : z ∈ A.1
        · exact Or.inr hzA
        · have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
          rw [hx, mem_singleton] at hz_m; exact Or.inl hz_m
    · rintro ⟨⟨x, _⟩, rfl⟩; exact subset_insert x A.1
  rw [← sum_filter, hfilt, sum_image]
  · rw [← sum_attach ((univ : Finset (Fin (n - 1))) \ A.1)]
    apply sum_congr rfl; intro x _; ring
  · intro x _ y _ hxy
    have hset : insert x.1 A.1 = insert y.1 A.1 := congrArg Subtype.val hxy
    have hxA : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
    have hx_in : x.1 ∈ insert y.1 A.1 := hset ▸ mem_insert_self x.1 A.1
    rcases mem_insert.mp hx_in with h | h
    · exact Subtype.ext h
    · exact absurd h hxA

lemma mC_eq_beta_avg (n m : ℕ) (hn : 0 < n) (q : CutSet n m → ℚ) (S : CutSet n (m + 1)) :
    mC n m q S = (∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) *
      q ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) := by
  unfold mC cC
  have hfilt : (univ : Finset (CutSet n m)).filter (fun A => A.1 ⊆ S.1) =
      S.1.attach.image (fun y => ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) := by
    ext A; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
    constructor
    · intro hsub
      have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard1
      have hyS : y ∈ S.1 := (mem_sdiff.mp (hy ▸ mem_singleton_self y)).1
      refine ⟨⟨y, hyS⟩, Subtype.ext ?_⟩
      ext z; simp only [mem_erase]
      constructor
      · rintro ⟨hzy, hzS⟩
        by_contra hzA
        have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
        rw [hy, mem_singleton] at hz_m; exact hzy hz_m
      · intro hzA
        refine ⟨?_, hsub hzA⟩
        rintro rfl; exact (mem_sdiff.mp (hy ▸ mem_singleton_self z)).2 hzA
    · rintro ⟨⟨y, _⟩, rfl⟩; exact erase_subset y S.1
  have hnum : (∑ A : CutSet n m, (if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0) * q A) =
      ∑ A ∈ (univ : Finset (CutSet n m)).filter (fun A => A.1 ⊆ S.1), (vC n m A / Dcut n S.1) * q A := by
    rw [sum_filter]
    apply sum_congr rfl; intro A _
    split_ifs <;> simp
  rw [hnum, hfilt, sum_image]
  · rw [sum_div]
    apply sum_congr rfl; intro y _
    have hw := shapeW_ofCuts_erase hn S.1 S.2 y.1 y.2
    have hwpos := (wC_pos n m hn S).ne'
    change (vC n m ⟨S.1.erase y.1, _⟩ / Dcut n S.1 * q _) / wC n m S = _
    have hv_eq : vC n m ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ =
        wC n m S * beta n S.1 y.1 := hw
    rw [hv_eq]
    field_simp [hwpos]
  · intro x _ y _ hxy
    have hset : S.1.erase x.1 = S.1.erase y.1 := congrArg Subtype.val hxy
    by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hx_in : x.1 ∈ S.1.erase y.1 := mem_erase.mpr ⟨hne', x.2⟩
    rw [← hset] at hx_in
    exact (mem_erase.mp hx_in).1 rfl

lemma cutSet_connected (n m : ℕ) (q : CutSet n m → ℚ)
    (hstep : ∀ A B : CutSet n m, (A.1 \ B.1).card = 1 → q A = q B) :
    ∀ A B : CutSet n m, q A = q B := by
  have hind : ∀ r : ℕ, ∀ A B : CutSet n m, (A.1 \ B.1).card = r → q A = q B := by
    intro r
    induction r with
    | zero =>
      intro A B h0
      have hsub : A.1 ⊆ B.1 := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
      have heq : A.1 = B.1 := Finset.eq_of_subset_of_card_le hsub (by rw [A.2, B.2])
      rw [Subtype.ext heq]
    | succ r ih =>
      intro A B hr
      have hne1 : (A.1 \ B.1).Nonempty := card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne1
      have haA : a ∈ A.1 := (mem_sdiff.mp ha).1
      have haB : a ∉ B.1 := (mem_sdiff.mp ha).2
      have hcard_BA : (B.1 \ A.1).card = r + 1 := by
        have h1 := card_sdiff_add_card_inter A.1 B.1
        have h2 := card_sdiff_add_card_inter B.1 A.1
        rw [inter_comm B.1 A.1] at h2
        rw [A.2] at h1; rw [B.2] at h2; omega
      have hne2 : (B.1 \ A.1).Nonempty := card_pos.mp (by omega)
      obtain ⟨b, hb⟩ := hne2
      have hbB : b ∈ B.1 := (mem_sdiff.mp hb).1
      have hbA : b ∉ A.1 := (mem_sdiff.mp hb).2
      have hab : a ≠ b := fun h => hbA (h ▸ haA)
      let M : CutSet n m := ⟨insert b (A.1.erase a), by
        rw [card_insert_of_notMem (by simp [hbA]), card_erase_of_mem haA, A.2]
        have : 1 ≤ m := by rw [← A.2]; exact card_pos.mpr ⟨a, haA⟩
        omega⟩
      have hAM : (A.1 \ M.1).card = 1 := by
        have hset : A.1 \ M.1 = {a} := by
          ext z; simp only [M, mem_sdiff, mem_insert, mem_erase, mem_singleton]
          constructor
          · rintro ⟨hzA, hnot⟩
            by_contra hza; exact hnot (Or.inr ⟨hza, hzA⟩)
          · rintro rfl; exact ⟨haA, by simp [hab]⟩
        rw [hset, card_singleton]
      have hMB : (M.1 \ B.1).card = r := by
        have hset : M.1 \ B.1 = (A.1 \ B.1).erase a := by
          ext z; simp only [M, mem_sdiff, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hza, hzA⟩, hzB⟩
            · exact absurd hbB hzB
            · exact ⟨hza, hzA, hzB⟩
          · rintro ⟨hza, hzA, hzB⟩
            exact ⟨Or.inr ⟨hza, hzA⟩, hzB⟩
        rw [hset, card_erase_of_mem ha, hr]; omega
      exact (hstep A M hAM).trans (ih M B hMB)
  intro A B
  exact hind (A.1 \ B.1).card A B rfl

-- Main theorem for our two specific cases, assuming `exists_mu`!
lemma solve_pair_of_exists_mu (n m : ℕ) (μ₀ δ₂ B₁ : ℚ)
    (hcase : (n = 21 ∧ m = 14 ∧ μ₀ = 1011 / 1000 ∧ δ₂ = 1 / 17 ∧ B₁ = -17 / 165) ∨
             (n = 32 ∧ m = 22 ∧ μ₀ = 1003 / 1000 ∧ δ₂ = 11 / 274 ∧ B₁ = -33 / 497))
    (hμ_ex : ∃ μ : ℚ, 1 ≤ μ ∧ μ ≤ μ₀ ∧
      ∑ A : CutSet n m, min (vC n m A) (μ * LC n m A) = ∑ A : CutSet n m, LC n m A) :
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ qC : CutSet n m → ℚ,
      (∀ (S : CutSet n (m + 1)) (A : CutSet n m), A.1 ⊆ S.1 → qC A ≤ 1 + mC n m qC S) ∧
      (∀ A : CutSet n m, ∑ S : CutSet n (m + 1), cC n m S A * (1 + mC n m qC S - qC A) =
        min (vC n m A) (μ * LC n m A)) := by
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> omega
  have hm_pos : 0 < m := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> omega
  have hm_lt : m < n - 1 := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> omega
  have hnm : n - m ≤ 10 := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> omega
  have hneT : Nonempty (CutSet n m) := by
    have hle : m ≤ (univ : Finset (Fin (n - 1))).card := by
      rw [card_univ, Fintype.card_fin]; omega
    obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq hle
    exact ⟨⟨A, hA⟩⟩
  obtain ⟨μ, hμ1, hμ_le, hμ_eq⟩ := hμ_ex
  -- Solve Poisson equation via exists_poisson_potential!
  let rC : CutSet n m → ℚ := fun A => LC n m A - min (vC n m A) (μ * LC n m A)
  have hrC_sum : ∑ A : CutSet n m, rC A = 0 := by
    dsimp [rC]; rw [sum_sub_distrib, hμ_eq, sub_self]
  have hconn : ∀ q : CutSet n m → ℚ,
      (∀ S A, 0 < cC n m S A → q A = (∑ B, cC n m S B * q B) / wC n m S) →
      ∃ a : ℚ, q = fun _ => a := by
    intro q hq
    have hstep : ∀ A B : CutSet n m, (A.1 \ B.1).card = 1 → q A = q B := by
      intro A B hdiff
      have hcard_BA : (B.1 \ A.1).card = 1 := by
        have h1 := card_sdiff_add_card_inter A.1 B.1
        have h2 := card_sdiff_add_card_inter B.1 A.1
        rw [inter_comm B.1 A.1] at h2; rw [A.2] at h1; rw [B.2] at h2; omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard_BA
      have hbB : b ∈ B.1 := (mem_sdiff.mp (hb ▸ mem_singleton_self b)).1
      have hbA : b ∉ A.1 := (mem_sdiff.mp (hb ▸ mem_singleton_self b)).2
      let S : CutSet n (m + 1) := ⟨insert b A.1, by rw [card_insert_of_notMem hbA, A.2]⟩
      have hAS : A.1 ⊆ S.1 := subset_insert b A.1
      have hBS : B.1 ⊆ S.1 := by
        intro z hzB
        by_cases hzA : z ∈ A.1
        · exact mem_insert_of_mem hzA
        · have hzm : z ∈ B.1 \ A.1 := mem_sdiff.mpr ⟨hzB, hzA⟩
          rw [hb, mem_singleton] at hzm; subst hzm; exact mem_insert_self _ _
      have hcA : 0 < cC n m S A := by
        unfold cC; rw [if_pos hAS]
        exact div_pos (vC_pos n m hn A) (Dcut_pos n (card_pos.mp (by omega)))
      have hcB : 0 < cC n m S B := by
        unfold cC; rw [if_pos hBS]
        exact div_pos (vC_pos n m hn B) (Dcut_pos n (card_pos.mp (by omega)))
      exact (hq S A hcA).trans (hq S B hcB).symm
    obtain ⟨A₀⟩ := hneT
    refine ⟨q A₀, funext fun B => (cutSet_connected n m q hstep A₀ B).symm⟩
  obtain ⟨qC, hqC⟩ := exists_poisson_potential (wC n m) (cC n m)
    (wC_pos n m hn) (cC_nonneg n m hn) (sum_cC_row n m hn) hconn rC hrC_sum
  have hbal : ∀ A : CutSet n m,
      ∑ S : CutSet n (m + 1), cC n m S A * (1 + mC n m qC S - qC A) =
        min (vC n m A) (μ * LC n m A) := by
    intro A
    have h1 := hqC A
    change ∑ S : CutSet n (m + 1), cC n m S A * (qC A - mC n m qC S) =
        LC n m A - min (vC n m A) (μ * LC n m A) at h1
    have hsum : ∑ S : CutSet n (m + 1), cC n m S A * (1 + mC n m qC S - qC A) =
        (∑ S : CutSet n (m + 1), cC n m S A) -
        ∑ S : CutSet n (m + 1), cC n m S A * (qC A - mC n m qC S) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro S _; ring
    rw [hsum, sum_cC_col n m A, h1]; ring
  -- Now prove L_lip := max_{d(A, B) = 1} (qC A - qC B) <= 1!
  let Adj : Finset (CutSet n m × CutSet n m) :=
    univ.filter (fun p => (p.1.1 \ p.2.1).card = 1)
  have hAdj_ne : Adj.Nonempty := by
    obtain ⟨A₀⟩ := hneT
    have hneA : A₀.1.Nonempty := card_pos.mp (by rw [A₀.2]; omega)
    obtain ⟨a, haA⟩ := hneA
    have hneC : ((univ : Finset (Fin (n - 1))) \ A₀.1).Nonempty := by
      rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A₀.2]; omega
    obtain ⟨b, hb⟩ := hneC
    have hbA : b ∉ A₀.1 := (mem_sdiff.mp hb).2
    have hab : a ≠ b := fun h => hbA (h ▸ haA)
    let B₀ : CutSet n m := ⟨insert b (A₀.1.erase a), by
      rw [card_insert_of_notMem (by simp [hbA]), card_erase_of_mem haA, A₀.2]; omega⟩
    refine ⟨(A₀, B₀), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hset : A₀.1 \ B₀.1 = {a} := by
      ext z; simp only [B₀, mem_sdiff, mem_insert, mem_erase, mem_singleton]
      constructor
      · rintro ⟨hzA, hnot⟩; by_contra hza; exact hnot (Or.inr ⟨hza, hzA⟩)
      · rintro rfl; exact ⟨haA, by simp [hab]⟩
    rw [hset, card_singleton]
  obtain ⟨⟨A₀, B₀⟩, hAB₀_mem, hAB₀_max⟩ := Adj.exists_max_image (fun p => qC p.1 - qC p.2) hAdj_ne
  set L : ℚ := qC A₀ - qC B₀
  have hLip : ∀ A B : CutSet n m, (A.1 \ B.1).card = 1 → qC A - qC B ≤ L :=
    fun A B h => hAB₀_max (A, B) (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hA₀B₀ : (A₀.1 \ B₀.1).card = 1 := (mem_filter.mp hAB₀_mem).2
  have hB₀A₀ : (B₀.1 \ A₀.1).card = 1 := by
    have h1 := card_sdiff_add_card_inter A₀.1 B₀.1
    have h2 := card_sdiff_add_card_inter B₀.1 A₀.1
    rw [inter_comm B₀.1 A₀.1] at h2; rw [A₀.2] at h1; rw [B₀.2] at h2; omega
  have hL_nonneg : 0 ≤ L := by
    have hrev := hLip B₀ A₀ hB₀A₀
    linarith
  -- Step 2 contraction: for S, S' at distance 1, mC qC S - mC qC S' <= (1 + δ₂) * L!
  have hStep2 : ∀ S S' : CutSet n (m + 1), (S.1 \ S'.1).card = 1 →
      mC n m qC S - mC n m qC S' ≤ (1 + δ₂) * L := by
    intro S S' hSS'
    have hS'S : (S'.1 \ S.1).card = 1 := by
      have h1 := card_sdiff_add_card_inter S.1 S'.1
      have h2 := card_sdiff_add_card_inter S'.1 S.1
      rw [inter_comm S'.1 S.1] at h2; rw [S.2] at h1; rw [S'.2] at h2; omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hSS'
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hS'S
    have haS : a ∈ S.1 := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).1
    have haS' : a ∉ S'.1 := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).2
    have hbS' : b ∈ S'.1 := (mem_sdiff.mp (hb_eq ▸ mem_singleton_self b)).1
    have hbS : b ∉ S.1 := (mem_sdiff.mp (hb_eq ▸ mem_singleton_self b)).2
    have hab : a ≠ b := fun h => haS' (h ▸ hbS')
    let S₀ : Finset (Fin (n - 1)) := S.1.erase a
    have hS₀_card : S₀.card = m := by rw [card_erase_of_mem haS, S.2]; omega
    have haS₀ : a ∉ S₀ := notMem_erase a S.1
    have hbS₀ : b ∉ S₀ := fun h => hbS (erase_subset a S.1 h)
    have hS_eq : S.1 = insert a S₀ := (insert_erase haS).symm
    have hS'_eq : S'.1 = insert b S₀ := by
      ext z; simp only [S₀, mem_insert, mem_erase]
      constructor
      · intro hzS'
        by_cases hzS : z ∈ S.1
        · exact Or.inr ⟨fun h => haS' (h ▸ hzS'), hzS⟩
        · have hzm : z ∈ S'.1 \ S.1 := mem_sdiff.mpr ⟨hzS', hzS⟩
          rw [hb_eq, mem_singleton] at hzm; exact Or.inl hzm
      · rintro (rfl | ⟨hza, hzS⟩)
        · exact hbS'
        · by_contra hzS'
          have hzm : z ∈ S.1 \ S'.1 := mem_sdiff.mpr ⟨hzS, hzS'⟩
          rw [ha_eq, mem_singleton] at hzm; exact hza hzm
    let C₀ : CutSet n m := ⟨S₀, hS₀_card⟩
    let c := qC C₀
    -- Rewrite mC qC S - mC qC S' as ∑ y ∈ S₀, pS(y)*(f y - c) - ∑ y ∈ S₀, pS'(y)*(g y - c)!
    let pS : Fin (n - 1) → ℚ := fun y => beta n S.1 y / Dcut n S.1
    let pS' : Fin (n - 1) → ℚ := fun y => beta n S'.1 y / Dcut n S'.1
    have hDS_pos : 0 < Dcut n S.1 := Dcut_pos n (card_pos.mp (by omega))
    have hDS'_pos : 0 < Dcut n S'.1 := Dcut_pos n (card_pos.mp (by omega))
    have hsum_pS : ∑ y ∈ S.1, pS y = 1 := by
      dsimp [pS]; rw [← sum_div]; exact div_self hDS_pos.ne'
    have hsum_pS' : ∑ y ∈ S'.1, pS' y = 1 := by
      dsimp [pS']; rw [← sum_div]; exact div_self hDS'_pos.ne'
    let fS : Fin (n - 1) → ℚ := fun y =>
      if hy : y ∈ S.1 then qC ⟨S.1.erase y, by rw [card_erase_of_mem hy, S.2]; omega⟩ else 0
    let gS : Fin (n - 1) → ℚ := fun y =>
      if hy : y ∈ S'.1 then qC ⟨S'.1.erase y, by rw [card_erase_of_mem hy, S'.2]; omega⟩ else 0
    have hmS : mC n m qC S - c = ∑ y ∈ S₀, pS y * (fS y - c) := by
      rw [mC_eq_beta_avg n m hn qC S]
      have hsub1 : (∑ y ∈ S.1.attach, pS y.1 * qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) - c =
          ∑ y ∈ S.1, pS y * (fS y - c) := by
        have h1 : (∑ y ∈ S.1.attach, pS y.1 * qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) =
            ∑ y ∈ S.1, pS y * fS y := by
          rw [← sum_attach S.1]
          apply sum_congr rfl; intro y _; simp [fS, y.2]
        rw [h1]
        have h2 : ∑ y ∈ S.1, pS y * (fS y - c) = (∑ y ∈ S.1, pS y * fS y) - (∑ y ∈ S.1, pS y) * c := by
          simp_rw [mul_sub, sum_sub_distrib, sum_mul]
        rw [h2, hsum_pS, one_mul]
      rw [hsub1, hS_eq, sum_insert haS₀]
      have hfa : fS a = c := by
        dsimp [fS, c, C₀]; rw [dif_pos haS]
      rw [hfa, sub_self, mul_zero, zero_add]
    have hmS' : mC n m qC S' - c = ∑ y ∈ S₀, pS' y * (gS y - c) := by
      rw [mC_eq_beta_avg n m hn qC S']
      have hsub1 : (∑ y ∈ S'.1.attach, pS' y.1 * qC ⟨S'.1.erase y.1, by rw [card_erase_of_mem y.2, S'.2]; omega⟩) - c =
          ∑ y ∈ S'.1, pS' y * (gS y - c) := by
        have h1 : (∑ y ∈ S'.1.attach, pS' y.1 * qC ⟨S'.1.erase y.1, by rw [card_erase_of_mem y.2, S'.2]; omega⟩) =
            ∑ y ∈ S'.1, pS' y * gS y := by
          rw [← sum_attach S'.1]
          apply sum_congr rfl; intro y _; simp [gS, y.2]
        rw [h1]
        have h2 : ∑ y ∈ S'.1, pS' y * (gS y - c) = (∑ y ∈ S'.1, pS' y * gS y) - (∑ y ∈ S'.1, pS' y) * c := by
          simp_rw [mul_sub, sum_sub_distrib, sum_mul]
        rw [h2, hsum_pS', one_mul]
      rw [hsub1, hS'_eq, sum_insert hbS₀]
      have hgb : gS b = c := by
        dsimp [gS, c, C₀]; rw [dif_pos hbS']
        congr 1; apply Subtype.ext; change S'.1.erase b = S₀; rw [hS'_eq, erase_insert hbS₀]
      rw [hgb, sub_self, mul_zero, zero_add]
    have hdiff_eq : mC n m qC S - mC n m qC S' =
        (∑ y ∈ S₀, pS y * (fS y - c)) - (∑ y ∈ S₀, pS' y * (gS y - c)) := by
      linarith
    rw [hdiff_eq]
    have hpS_nn : ∀ y ∈ S₀, 0 ≤ pS y := fun y _ => div_nonneg (invB_pos _ _).le hDS_pos.le
    have hpS'_nn : ∀ y ∈ S₀, 0 ≤ pS' y := fun y _ => div_nonneg (invB_pos _ _).le hDS'_pos.le
    have hfg : ∀ y ∈ S₀, fS y - gS y ≤ L := by
      intro y hy
      have hyS : y ∈ S.1 := hS_eq ▸ mem_insert_of_mem hy
      have hyS' : y ∈ S'.1 := hS'_eq ▸ mem_insert_of_mem hy
      dsimp [fS, gS]; rw [dif_pos hyS, dif_pos hyS']
      apply hLip
      have hset : S.1.erase y \ S'.1.erase y = {a} := by
        ext z; simp only [mem_sdiff, mem_erase, mem_singleton]
        constructor
        · rintro ⟨⟨hzy, hzS⟩, hnot⟩
          have hzS' : z ∉ S'.1 := fun h => hnot ⟨hzy, h⟩
          have hzm : z ∈ S.1 \ S'.1 := mem_sdiff.mpr ⟨hzS, hzS'⟩
          rw [ha_eq, mem_singleton] at hzm; exact hzm
        · rintro rfl
          exact ⟨⟨fun h => haS₀ (h ▸ hy), haS⟩, fun h => haS' h.2⟩
      rw [hset, card_singleton]
    have hfc : ∀ y ∈ S₀, fS y - c ≤ L := by
      intro y hy
      have hyS : y ∈ S.1 := hS_eq ▸ mem_insert_of_mem hy
      dsimp [fS, c, C₀]; rw [dif_pos hyS]
      apply hLip
      have hset : S.1.erase y \ S₀ = {a} := by
        ext z; simp only [mem_sdiff, mem_erase, mem_singleton, hS_eq, mem_insert]
        constructor
        · rintro ⟨⟨_, rfl | hz0⟩, hznot⟩
          · rfl
          · exact absurd hz0 hznot
        · rintro rfl; exact ⟨⟨fun h => haS₀ (h ▸ hy), Or.inl rfl⟩, haS₀⟩
      rw [hset, card_singleton]
    have hcg : ∀ y ∈ S₀, c - gS y ≤ L := by
      intro y hy
      have hyS' : y ∈ S'.1 := hS'_eq ▸ mem_insert_of_mem hy
      dsimp [gS, c, C₀]; rw [dif_pos hyS']
      apply hLip
      have hset : S₀ \ S'.1.erase y = {y} := by
        ext z; simp only [mem_sdiff, mem_erase, mem_singleton, hS'_eq, mem_insert]
        constructor
        · rintro ⟨hz0, hnot⟩
          by_contra hzy; exact hnot ⟨hzy, Or.inr hz0⟩
        · rintro rfl; exact ⟨hy, fun h => h.1 rfl⟩
      rw [hset, card_singleton]
    -- Use side_sum_le_delta2 on whichever of Dcut S, Dcut S' is larger!
    have hcase_δ : (n = 21 ∧ m + 1 = 15 ∧ δ₂ = 1 / 17) ∨ (n = 32 ∧ m + 1 = 23 ∧ δ₂ = 11 / 274) := by
      rcases hcase with ⟨rfl, rfl, _, rfl, _⟩ | ⟨rfl, rfl, _, rfl, _⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    rcases le_total (Dcut n S'.1) (Dcut n S.1) with hDle | hDle
    · -- Dcut S' <= Dcut S => use pivot_diff_le_right!
      have hpiv := pivot_diff_le_right S₀ pS pS' fS gS c L hpS_nn hpS'_nn hfg hfc hcg
      have hsum_le1 : ∑ y ∈ S₀, pS' y ≤ 1 := by
        rw [← hsum_pS', hS'_eq, sum_insert hbS₀]
        have hpb : 0 ≤ pS' b := div_nonneg (invB_pos _ _).le hDS'_pos.le
        linarith
      have hR_le : ∑ y ∈ S₀, max (pS y - pS' y) 0 ≤ δ₂ := by
        have hterm : ∀ y ∈ S₀, max (pS y - pS' y) 0 ≤ (beta n S.1 y - beta n S₀ y) / Dcut n S.1 := by
          intro y _
          have hsub' : S₀ ⊆ S'.1 := hS'_eq ▸ subset_insert b S₀
          have hsub : S₀ ⊆ S.1 := hS_eq ▸ subset_insert a S₀
          have hb_ge' : beta n S₀ y ≤ beta n S'.1 y := by
            unfold beta; exact (invB_anti_right (rightPart_anti hsub' y)).trans (invB_anti_left (leftPart_anti hsub' y))
          have hb_ge : beta n S₀ y ≤ beta n S.1 y := by
            unfold beta; exact (invB_anti_right (rightPart_anti hsub y)).trans (invB_anti_left (leftPart_anti hsub y))
          apply max_le
          · have h1 : beta n S₀ y / Dcut n S.1 ≤ beta n S'.1 y / Dcut n S'.1 := by
              calc beta n S₀ y / Dcut n S.1 ≤ beta n S₀ y / Dcut n S'.1 :=
                    div_le_div_of_nonneg_left (invB_pos _ _).le hDS'_pos hDle
                _ ≤ beta n S'.1 y / Dcut n S'.1 :=
                    div_le_div_of_nonneg_right hb_ge' hDS'_pos.le
            dsimp [pS, pS']; rw [sub_div]; linarith
          · exact div_nonneg (sub_nonneg.mpr hb_ge) hDS_pos.le
        calc ∑ y ∈ S₀, max (pS y - pS' y) 0
            ≤ ∑ y ∈ S₀, (beta n S.1 y - beta n S₀ y) / Dcut n S.1 := sum_le_sum hterm
          _ = (∑ y ∈ S₀, (beta n S.1 y - beta n S₀ y)) / Dcut n S.1 := (sum_div _ _ _).symm
          _ ≤ (δ₂ * Dcut n S.1) / Dcut n S.1 := by
                apply div_le_div_of_nonneg_right _ hDS_pos.le
                rw [hS_eq]
                exact side_sum_le_delta2 n (m + 1) δ₂ hcase_δ S₀ (by omega) a haS₀
          _ = δ₂ := mul_div_cancel_right₀ δ₂ hDS_pos.ne'
      have hcoef : (∑ y ∈ S₀, pS' y) + ∑ y ∈ S₀, max (pS y - pS' y) 0 ≤ 1 + δ₂ := by linarith
      exact hpiv.trans (mul_le_mul_of_nonneg_right hcoef hL_nonneg)
    · -- Dcut S <= Dcut S' => use pivot_diff_le_left!
      have hpiv := pivot_diff_le_left S₀ pS pS' fS gS c L hpS_nn hpS'_nn hfg hfc hcg
      have hsum_le1 : ∑ y ∈ S₀, pS y ≤ 1 := by
        rw [← hsum_pS, hS_eq, sum_insert haS₀]
        have hpa : 0 ≤ pS a := div_nonneg (invB_pos _ _).le hDS_pos.le
        linarith
      have hR_le : ∑ y ∈ S₀, max (pS' y - pS y) 0 ≤ δ₂ := by
        have hterm : ∀ y ∈ S₀, max (pS' y - pS y) 0 ≤ (beta n S'.1 y - beta n S₀ y) / Dcut n S'.1 := by
          intro y _
          have hsub' : S₀ ⊆ S'.1 := hS'_eq ▸ subset_insert b S₀
          have hsub : S₀ ⊆ S.1 := hS_eq ▸ subset_insert a S₀
          have hb_ge' : beta n S₀ y ≤ beta n S'.1 y := by
            unfold beta; exact (invB_anti_right (rightPart_anti hsub' y)).trans (invB_anti_left (leftPart_anti hsub' y))
          have hb_ge : beta n S₀ y ≤ beta n S.1 y := by
            unfold beta; exact (invB_anti_right (rightPart_anti hsub y)).trans (invB_anti_left (leftPart_anti hsub y))
          apply max_le
          · have h1 : beta n S₀ y / Dcut n S'.1 ≤ beta n S.1 y / Dcut n S.1 := by
              calc beta n S₀ y / Dcut n S'.1 ≤ beta n S₀ y / Dcut n S.1 :=
                    div_le_div_of_nonneg_left (invB_pos _ _).le hDS_pos hDle
                _ ≤ beta n S.1 y / Dcut n S.1 :=
                    div_le_div_of_nonneg_right hb_ge hDS_pos.le
            dsimp [pS, pS']; rw [sub_div]; linarith
          · exact div_nonneg (sub_nonneg.mpr hb_ge') hDS'_pos.le
        calc ∑ y ∈ S₀, max (pS' y - pS y) 0
            ≤ ∑ y ∈ S₀, (beta n S'.1 y - beta n S₀ y) / Dcut n S'.1 := sum_le_sum hterm
          _ = (∑ y ∈ S₀, (beta n S'.1 y - beta n S₀ y)) / Dcut n S'.1 := (sum_div _ _ _).symm
          _ ≤ (δ₂ * Dcut n S'.1) / Dcut n S'.1 := by
                apply div_le_div_of_nonneg_right _ hDS'_pos.le
                rw [hS'_eq]
                exact side_sum_le_delta2 n (m + 1) δ₂ hcase_δ S₀ (by omega) b hbS₀
          _ = δ₂ := mul_div_cancel_right₀ δ₂ hDS'_pos.ne'
      have hcoef : (∑ y ∈ S₀, pS y) + ∑ y ∈ S₀, max (pS' y - pS y) 0 ≤ 1 + δ₂ := by linarith
      exact hpiv.trans (mul_le_mul_of_nonneg_right hcoef hL_nonneg)
  -- Step 1 contraction at the maximal pair (A₀, B₀)!
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA₀B₀
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hB₀A₀
  have haA₀ : a ∈ A₀.1 := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).1
  have haB₀ : a ∉ B₀.1 := (mem_sdiff.mp (ha_eq ▸ mem_singleton_self a)).2
  have hbB₀ : b ∈ B₀.1 := (mem_sdiff.mp (hb_eq ▸ mem_singleton_self b)).1
  have hbA₀ : b ∉ A₀.1 := (mem_sdiff.mp (hb_eq ▸ mem_singleton_self b)).2
  have hab : a ≠ b := fun h => haB₀ (h ▸ hbB₀)
  let X : Finset (Fin (n - 1)) := ((univ : Finset (Fin (n - 1))) \ A₀.1).erase b
  have hX_eq_B : X = ((univ : Finset (Fin (n - 1))) \ B₀.1).erase a := by
    ext z; simp only [X, mem_erase, mem_sdiff, mem_univ, true_and]
    constructor
    · rintro ⟨hzb, hzA⟩
      refine ⟨fun h => hzA (h ▸ haA₀), ?_⟩
      intro hzB
      have hzm : z ∈ B₀.1 \ A₀.1 := mem_sdiff.mpr ⟨hzB, hzA⟩
      rw [hb_eq, mem_singleton] at hzm; exact hzb hzm
    · rintro ⟨hza, hzB⟩
      refine ⟨fun h => hzB (h ▸ hbB₀), ?_⟩
      intro hzA
      have hzm : z ∈ A₀.1 \ B₀.1 := mem_sdiff.mpr ⟨hzA, hzB⟩
      rw [ha_eq, mem_singleton] at hzm; exact hza hzm
  have hb_in_cA : b ∈ (univ : Finset (Fin (n - 1))) \ A₀.1 := mem_sdiff.mpr ⟨mem_univ _, hbA₀⟩
  have ha_in_cB : a ∈ (univ : Finset (Fin (n - 1))) \ B₀.1 := mem_sdiff.mpr ⟨mem_univ _, haB₀⟩
  have hX_card : X.card = n - m - 2 := by
    dsimp [X]
    rw [card_erase_of_mem hb_in_cA, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A₀.2]
    omega
  -- Poisson equation at A₀ and B₀: qC A = gC A + PC qC A!
  let ZA : ℚ := ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, (1 / Dcut n (insert x A₀.1))
  let ZB : ℚ := ∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, (1 / Dcut n (insert x B₀.1))
  have hZA_pos : 0 < ZA := sum_pos (fun x _ => one_div_pos.mpr (Dcut_pos n (insert_nonempty x A₀.1)))
    ⟨b, hb_in_cA⟩
  have hZB_pos : 0 < ZB := sum_pos (fun x _ => one_div_pos.mpr (Dcut_pos n (insert_nonempty x B₀.1)))
    ⟨a, ha_in_cB⟩
  have hLA_eq : LC n m A₀ = vC n m A₀ * ZA := rfl
  have hLB_eq : LC n m B₀ = vC n m B₀ * ZB := rfl
  have hLA_pos : 0 < LC n m A₀ := mul_pos (vC_pos n m hn A₀) hZA_pos
  have hLB_pos : 0 < LC n m B₀ := mul_pos (vC_pos n m hn B₀) hZB_pos
  -- Step-1 probability distributions pA on X U {b} and pB on X U {a}
  let pA : Fin (n - 1) → ℚ := fun x => (1 / Dcut n (insert x A₀.1)) / ZA
  let pB : Fin (n - 1) → ℚ := fun x => (1 / Dcut n (insert x B₀.1)) / ZB
  let fA : Fin (n - 1) → ℚ := fun x =>
    if hx : x ∉ A₀.1 then mC n m qC ⟨insert x A₀.1, by rw [card_insert_of_notMem hx, A₀.2]⟩ else 0
  let gB : Fin (n - 1) → ℚ := fun x =>
    if hx : x ∉ B₀.1 then mC n m qC ⟨insert x B₀.1, by rw [card_insert_of_notMem hx, B₀.2]⟩ else 0
  -- Rewrite qC A₀ = (1 - min(vA, μ*LA)/LA) + ∑_{x ∉ A₀} pA x * fA x!
  have hpois : ∀ (A : CutSet n m) (Z : ℚ) (hZ : Z = ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / Dcut n (insert x A.1)))
      (hZpos : 0 < Z),
      qC A = (1 - min (vC n m A) (μ * LC n m A) / LC n m A) +
        ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1,
          ((1 / Dcut n (insert x A.1)) / Z) *
          (if hx : x ∉ A.1 then mC n m qC ⟨insert x A.1, by rw [card_insert_of_notMem hx, A.2]⟩ else 0) := by
    intro A Z hZ hZpos
    have hLpos : 0 < LC n m A := by rw [show LC n m A = vC n m A * Z by unfold LC; rw [hZ]]; exact mul_pos (vC_pos n m hn A) hZpos
    have h1 := hqC A
    change ∑ S : CutSet n (m + 1), cC n m S A * (qC A - mC n m qC S) =
        LC n m A - min (vC n m A) (μ * LC n m A) at h1
    have hsplit : ∑ S : CutSet n (m + 1), cC n m S A * (qC A - mC n m qC S) =
        LC n m A * qC A - ∑ S : CutSet n (m + 1), cC n m S A * mC n m qC S := by
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, sum_cC_col n m A]
    have hPsum : ∑ S : CutSet n (m + 1), cC n m S A * mC n m qC S =
        vC n m A * ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1,
          (1 / Dcut n (insert x A.1)) *
          (if hx : x ∉ A.1 then mC n m qC ⟨insert x A.1, by rw [card_insert_of_notMem hx, A.2]⟩ else 0) := by
      unfold cC
      have hfilt : (univ : Finset (CutSet n (m + 1))).filter (fun S => A.1 ⊆ S.1) =
          ((univ : Finset (Fin (n - 1))) \ A.1).attach.image
            (fun x => ⟨insert x.1 A.1, by rw [card_insert_of_notMem (mem_sdiff.mp x.2).2, A.2]⟩) := by
        ext S; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
        constructor
        · intro hsub
          have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
          have hx_mem : x ∈ (univ : Finset (Fin (n - 1))) \ A.1 :=
            mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2⟩
          refine ⟨⟨x, hx_mem⟩, Subtype.ext ?_⟩
          ext z; simp only [mem_insert]
          constructor
          · rintro (rfl | hzA)
            · exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).1
            · exact hsub hzA
          · intro hzS
            by_cases hzA : z ∈ A.1
            · exact Or.inr hzA
            · have hz_m : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
              rw [hx, mem_singleton] at hz_m; exact Or.inl hz_m
        · rintro ⟨⟨x, _⟩, rfl⟩; exact subset_insert x A.1
      have h0 : ∑ S : CutSet n (m + 1), (if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0) * mC n m qC S =
          ∑ S ∈ (univ : Finset (CutSet n (m + 1))).filter (fun S => A.1 ⊆ S.1), (vC n m A / Dcut n S.1) * mC n m qC S := by
        rw [sum_filter]; apply sum_congr rfl; intro S _; split_ifs <;> simp
      rw [h0, hfilt, sum_image]
      · rw [mul_sum, ← sum_attach ((univ : Finset (Fin (n - 1))) \ A.1)]
        apply sum_congr rfl; intro x _
        have hxA : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
        rw [dif_pos hxA]; ring
      · intro x _ y _ hxy
        have hset : insert x.1 A.1 = insert y.1 A.1 := congrArg Subtype.val hxy
        have hxA : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
        have hx_in : x.1 ∈ insert y.1 A.1 := hset ▸ mem_insert_self x.1 A.1
        rcases mem_insert.mp hx_in with h | h
        · exact Subtype.ext h
        · exact absurd h hxA
    have hL_eq : LC n m A = vC n m A * Z := by unfold LC; rw [hZ]
    have hv_ne : vC n m A ≠ 0 := (vC_pos n m hn A).ne'
    apply mul_left_cancel₀ hLpos.ne'
    rw [mul_add, mul_sub, mul_one, mul_div_cancel₀ _ hLpos.ne']
    have hterm2 : LC n m A * ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1,
        ((1 / Dcut n (insert x A.1)) / Z) *
        (if hx : x ∉ A.1 then mC n m qC ⟨insert x A.1, by rw [card_insert_of_notMem hx, A.2]⟩ else 0) =
        ∑ S : CutSet n (m + 1), cC n m S A * mC n m qC S := by
      rw [hPsum, hL_eq, mul_sum, mul_sum]
      apply sum_congr rfl; intro x _
      field_simp [hZpos.ne']
    rw [hterm2]
    linarith
  have hqA₀ := hpois A₀ ZA rfl hZA_pos
  have hqB₀ := hpois B₀ ZB rfl hZB_pos
  -- Bound gC A₀ - gC B₀ <= 1/(6*d) + (μ₀ - 1)!
  let d : ℕ := n - (m + 1)
  have hDmin_val : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
  have hZA_ub : ZA ≤ (d : ℚ) / ((d : ℚ) - 1 / 6) := by
    have hcard_cA : ((univ : Finset (Fin (n - 1))) \ A₀.1).card = d := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A₀.2]; omega
    have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by
      rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
    calc ZA ≤ ∑ _x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, (1 / ((d : ℚ) - 1 / 6)) := by
          apply sum_le_sum; intro x hx
          have hxA : x ∉ A₀.1 := (mem_sdiff.mp hx).2
          have hD := Dcut_ge_Dmin n (m + 1) hn (insert x A₀.1) (by rw [card_insert_of_notMem hxA, A₀.2])
          rw [hDmin_val] at hD
          exact one_div_le_one_div_of_le hd_gt hD
      _ = (d : ℚ) / ((d : ℚ) - 1 / 6) := by rw [sum_const, hcard_cA, nsmul_eq_mul]; ring
  have hgA_ub : 1 - min (vC n m A₀) (μ * LC n m A₀) / LC n m A₀ ≤ 1 / (6 * (d : ℚ)) := by
    have hmin_ge : 1 - 1 / (6 * (d : ℚ)) ≤ min (vC n m A₀) (μ * LC n m A₀) / LC n m A₀ := by
      rw [le_div_iff₀ hLA_pos, le_min_iff]
      constructor
      · rw [hLA_eq]
        have hd_pos : (0 : ℚ) < (d : ℚ) := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
        have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
        have h1 : (1 - 1 / (6 * (d : ℚ))) * ZA ≤ 1 := by
          have hrew : 1 - 1 / (6 * (d : ℚ)) = ((d : ℚ) - 1 / 6) / (d : ℚ) := by field_simp [hd_pos.ne']
          rw [hrew]
          have hZA' := (le_div_iff₀ hd_gt).mp hZA_ub
          have : ((d : ℚ) - 1 / 6) / (d : ℚ) * ZA = (ZA * ((d : ℚ) - 1 / 6)) / (d : ℚ) := by ring
          rw [this, div_le_one hd_pos]; linarith
        have hv_nn : 0 ≤ vC n m A₀ := (vC_pos n m hn A₀).le
        calc (1 - 1 / (6 * (d : ℚ))) * (vC n m A₀ * ZA)
            = vC n m A₀ * ((1 - 1 / (6 * (d : ℚ))) * ZA) := by ring
          _ ≤ vC n m A₀ * 1 := mul_le_mul_of_nonneg_left h1 hv_nn
          _ = vC n m A₀ := mul_one _
      · have hd_pos : (0 : ℚ) < (d : ℚ) := by rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
        have h1 : 1 - 1 / (6 * (d : ℚ)) ≤ μ := by
          have : 0 ≤ 1 / (6 * (d : ℚ)) := by positivity
          linarith
        exact mul_le_mul_of_nonneg_right h1 hLA_pos.le
    linarith
  have hgB_lb : 1 - μ₀ ≤ 1 - min (vC n m B₀) (μ * LC n m B₀) / LC n m B₀ := by
    have h1 : min (vC n m B₀) (μ * LC n m B₀) / LC n m B₀ ≤ μ := by
      calc min (vC n m B₀) (μ * LC n m B₀) / LC n m B₀
          ≤ (μ * LC n m B₀) / LC n m B₀ := div_le_div_of_nonneg_right (min_le_right _ _) hLB_pos.le
        _ = μ := mul_div_cancel_right₀ μ hLB_pos.ne'
    linarith
  -- Pivot c = mC qC (insert b A₀) = mC qC (insert a B₀)!
  have hSmerge_eq : insert b A₀.1 = insert a B₀.1 := by
    ext z; simp only [mem_insert]
    constructor
    · rintro (rfl | hzA)
      · exact Or.inr hbB₀
      · by_cases hzB : z ∈ B₀.1
        · exact Or.inr hzB
        · have hzm : z ∈ A₀.1 \ B₀.1 := mem_sdiff.mpr ⟨hzA, hzB⟩
          rw [ha_eq, mem_singleton] at hzm; exact Or.inl hzm
    · rintro (rfl | hzB)
      · exact Or.inr haA₀
      · by_cases hzA : z ∈ A₀.1
        · exact Or.inr hzA
        · have hzm : z ∈ B₀.1 \ A₀.1 := mem_sdiff.mpr ⟨hzB, hzA⟩
          rw [hb_eq, mem_singleton] at hzm; exact Or.inl hzm
  let Smerge : CutSet n (m + 1) := ⟨insert b A₀.1, by rw [card_insert_of_notMem hbA₀, A₀.2]⟩
  let cP : ℚ := mC n m qC Smerge
  have hsum_pA : pA b + ∑ x ∈ X, pA x = 1 := by
    have h1 : pA b + ∑ x ∈ X, pA x = ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x :=
      Finset.add_sum_erase _ pA hb_in_cA
    rw [h1]; dsimp [pA]; rw [← sum_div]; exact div_self hZA_pos.ne'
  have hsum_pB : pB a + ∑ x ∈ X, pB x = 1 := by
    have h1 : pB a + ∑ x ∈ X, pB x = ∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x := by
      rw [hX_eq_B]; exact Finset.add_sum_erase _ pB ha_in_cB
    rw [h1]; dsimp [pB]; rw [← sum_div]; exact div_self hZB_pos.ne'
  have hPA_sub : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x * fA x) - cP =
      ∑ x ∈ X, pA x * (fA x - cP) := by
    have h1 : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x * fA x) - cP =
        ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x * (fA x - cP) := by
      have hs : ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x = 1 := by
        dsimp [pA]; rw [← sum_div]; exact div_self hZA_pos.ne'
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    rw [h1, ← Finset.add_sum_erase _ _ hb_in_cA]
    have hfb : fA b = cP := by dsimp [fA, cP, Smerge]; rw [dif_pos hbA₀]
    rw [hfb, sub_self, mul_zero, zero_add]
  have hPB_sub : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x * gB x) - cP =
      ∑ x ∈ X, pB x * (gB x - cP) := by
    have h1 : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x * gB x) - cP =
        ∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x * (gB x - cP) := by
      have hs : ∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x = 1 := by
        dsimp [pB]; rw [← sum_div]; exact div_self hZB_pos.ne'
      simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul]
    rw [h1, ← Finset.add_sum_erase _ _ ha_in_cB, ← hX_eq_B]
    have hga : gB a = cP := by
      dsimp [gB, cP, Smerge]; rw [dif_pos haB₀]
      congr 1; exact Subtype.ext hSmerge_eq.symm
    rw [hga, sub_self, mul_zero, zero_add]
  -- Apply pivot_diff_le_left on X with K = (1 + δ₂) * L!
  have hK_step1 : (∑ x ∈ X, pA x * (fA x - cP)) - (∑ x ∈ X, pB x * (gB x - cP)) ≤
      ((∑ x ∈ X, pA x) + ∑ x ∈ X, max (pB x - pA x) 0) * ((1 + δ₂) * L) := by
    apply pivot_diff_le_left X pA pB fA gB cP ((1 + δ₂) * L)
    · intro x _; exact div_nonneg (one_div_nonneg.mpr (Dcut_pos n (insert_nonempty x A₀.1)).le) hZA_pos.le
    · intro x _; exact div_nonneg (one_div_nonneg.mpr (Dcut_pos n (insert_nonempty x B₀.1)).le) hZB_pos.le
    · intro x hx
      have hxA : x ∉ A₀.1 := (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hxB : x ∉ B₀.1 := (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hx))).2
      have hxb : x ≠ b := (mem_erase.mp hx).1
      have hxa : x ≠ a := (mem_erase.mp (hX_eq_B ▸ hx)).1
      dsimp [fA, gB]; rw [dif_pos hxA, dif_pos hxB]
      apply hStep2
      have hset : insert x A₀.1 \ insert x B₀.1 = {a} := by
        ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hzA, hnot⟩
          · exact absurd (Or.inl rfl) hnot
          · have hzB : z ∉ B₀.1 := fun h => hnot (Or.inr h)
            have hzm : z ∈ A₀.1 \ B₀.1 := mem_sdiff.mpr ⟨hzA, hzB⟩
            rw [ha_eq, mem_singleton] at hzm; exact hzm
        · rintro rfl; exact ⟨Or.inr haA₀, by simp [hxa.symm, haB₀]⟩
      rw [hset, card_singleton]
    · intro x hx
      have hxA : x ∉ A₀.1 := (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hxb : x ≠ b := (mem_erase.mp hx).1
      dsimp [fA, cP, Smerge]; rw [dif_pos hxA]
      apply hStep2
      have hset : insert x A₀.1 \ insert b A₀.1 = {x} := by
        ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hzA, hnot⟩
          · rfl
          · exact absurd (Or.inr hzA) hnot
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hxb, hxA]⟩
      rw [hset, card_singleton]
    · intro x hx
      have hxB : x ∉ B₀.1 := (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hx))).2
      have hxa : x ≠ a := (mem_erase.mp (hX_eq_B ▸ hx)).1
      dsimp [gB, cP, Smerge]; rw [dif_pos hxB]
      apply hStep2
      have hset : insert b A₀.1 \ insert x B₀.1 = {a} := by
        rw [hSmerge_eq]
        ext z; simp only [mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hzB, hnot⟩
          · rfl
          · exact absurd (Or.inr hzB) hnot
        · rintro rfl; exact ⟨Or.inl rfl, by simp [hxa.symm, haB₀]⟩
      rw [hset, card_singleton]
  -- Ratio bound r = 1 + (5/6) / (d - 1/6) for pA and pB, then apply joint_step1_bound!
  let r : ℚ := 1 + (5 / 6 : ℚ) / ((d : ℚ) - 1 / 6)
  have hr1 : 1 ≤ r := by
    rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [r, d]
  have hratio_gen : ∀ (A : CutSet n m) (Z : ℚ) (hZpos : 0 < Z) (x y : Fin (n - 1)),
      x ∉ A.1 → y ∉ A.1 →
      ((1 / Dcut n (insert x A.1)) / Z) ≤ r * ((1 / Dcut n (insert y A.1)) / Z) := by
    intro A Z hZpos x y hx hy
    have hDx_pos : 0 < Dcut n (insert x A.1) := Dcut_pos n (insert_nonempty x A.1)
    have hDy_pos : 0 < Dcut n (insert y A.1) := Dcut_pos n (insert_nonempty y A.1)
    have hDx_min : (d : ℚ) - 1 / 6 ≤ Dcut n (insert x A.1) := by
      rw [← hDmin_val]
      exact Dcut_ge_Dmin n (m + 1) hn (insert x A.1) (by rw [card_insert_of_notMem hx, A.2])
    have hDdiff : Dcut n (insert y A.1) - Dcut n (insert x A.1) ≤ 5 / 6 := by
      have h1 := Dcut_insert_sub_le n m hn hnm A.1 A.2 y hy
      have h2 := Dcut_lt_insert n A.1 x hx
      linarith
    have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by
      rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;> norm_num [d]
    have hDy_le : Dcut n (insert y A.1) ≤ r * Dcut n (insert x A.1) := by
      have hfrac : (5 / 6 : ℚ) / Dcut n (insert x A.1) ≤ (5 / 6 : ℚ) / ((d : ℚ) - 1 / 6) :=
        div_le_div_of_nonneg_left (by norm_num) hd_gt hDx_min
      have h1 : Dcut n (insert y A.1) ≤ Dcut n (insert x A.1) + 5 / 6 := by linarith
      have h2 : (5 / 6 : ℚ) ≤ ((5 / 6 : ℚ) / ((d : ℚ) - 1 / 6)) * Dcut n (insert x A.1) := by
        rw [← div_le_iff₀ hDx_pos]; exact hfrac
      dsimp [r]; linarith
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hZpos.le
    rw [mul_one_div, div_le_div_iff₀ hDx_pos hDy_pos]
    linarith
  have hStep1_coef : (∑ x ∈ X, pA x) + ∑ x ∈ X, max (pB x - pA x) 0 ≤ 1 + B₁ := by
    apply joint_step1_bound X pA pB (pA b) (pB a) r hr1
      (div_pos (one_div_pos.mpr (Dcut_pos n (insert_nonempty b A₀.1))) hZA_pos)
      (div_pos (one_div_pos.mpr (Dcut_pos n (insert_nonempty a B₀.1))) hZB_pos)
      (fun x _ => div_pos (one_div_pos.mpr (Dcut_pos n (insert_nonempty x A₀.1))) hZA_pos)
      (fun x _ => div_pos (one_div_pos.mpr (Dcut_pos n (insert_nonempty x B₀.1))) hZB_pos)
      hsum_pA hsum_pB
      ⟨fun x hx => hratio_gen A₀ ZA hZA_pos x b (mem_sdiff.mp (mem_of_mem_erase hx)).2 hbA₀,
       fun x hx => hratio_gen A₀ ZA hZA_pos b x hbA₀ (mem_sdiff.mp (mem_of_mem_erase hx)).2,
       fun x hx y hy => hratio_gen A₀ ZA hZA_pos x y
         (mem_sdiff.mp (mem_of_mem_erase hx)).2 (mem_sdiff.mp (mem_of_mem_erase hy)).2⟩
      ⟨fun x hx => hratio_gen B₀ ZB hZB_pos x a (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hx))).2 haB₀,
       fun x hx => hratio_gen B₀ ZB hZB_pos a x haB₀ (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hx))).2,
       fun x hx y hy => hratio_gen B₀ ZB hZB_pos x y
         (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hx))).2 (mem_sdiff.mp (mem_of_mem_erase (hX_eq_B ▸ hy))).2⟩
      B₁
    intro s hs
    rw [hX_card] at hs ⊢
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
    · -- d = 6, X.card = 5, r = 8/7, B₁ = -17/165
      have hr_val : r = 8 / 7 := by norm_num [r, d]
      rw [hr_val]
      have hs5 : s ≤ 5 := by omega
      interval_cases s <;> constructor <;> intro _ <;> norm_num
    · -- d = 9, X.card = 8, r = 58/53, B₁ = -33/497
      have hr_val : r = 58 / 53 := by norm_num [r, d]
      rw [hr_val]
      have hs8 : s ≤ 8 := by omega
      interval_cases s <;> constructor <;> intro _ <;> norm_num
  -- Combine Maximum Principle: L <= osc_g + (1 + B₁)*(1 + δ₂)*L  ==>  L <= 1!
  have h1δ_nn : 0 ≤ (1 + δ₂) * L := by
    have hδ0 : 0 ≤ 1 + δ₂ := by
      rcases hcase with ⟨rfl, rfl, _, rfl, _⟩ | ⟨rfl, rfl, _, rfl, _⟩ <;> norm_num
    exact mul_nonneg hδ0 hL_nonneg
  have hP_diff : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x * fA x) -
      (∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x * gB x) ≤ (1 + B₁) * ((1 + δ₂) * L) := by
    have heq : (∑ x ∈ (univ : Finset (Fin (n - 1))) \ A₀.1, pA x * fA x) -
        (∑ x ∈ (univ : Finset (Fin (n - 1))) \ B₀.1, pB x * gB x) =
        (∑ x ∈ X, pA x * (fA x - cP)) - (∑ x ∈ X, pB x * (gB x - cP)) := by linarith
    rw [heq]
    exact hK_step1.trans (mul_le_mul_of_nonneg_right hStep1_coef h1δ_nn)
  have hL_ineq : L ≤ (1 / (6 * (d : ℚ)) + (μ₀ - 1)) + (1 + B₁) * ((1 + δ₂) * L) := by
    dsimp [L]; linarith
  have hL_le1 : L ≤ 1 := by
    rcases hcase with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
      · norm_num [d] at hL_ineq; linarith
  -- Finally, for every S, A with A ⊆ S, qC A - mC qC S <= L <= 1!
  refine ⟨μ, hμ1, qC, ?_, hbal⟩
  intro S A hsub
  rw [mC_eq_beta_avg n m hn qC S]
  have hDS_pos : 0 < Dcut n S.1 := Dcut_pos n (card_pos.mp (by omega))
  have hsum_b : ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) = 1 := by
    rw [← sum_div, sum_attach S.1]; exact div_self hDS_pos.ne'
  have hdiff : qC A - ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) *
      qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ =
      ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) *
        (qC A - qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩) := by
    simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hsum_b, one_mul]
  have hleL : qC A - ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) *
      qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ ≤ L := by
    rw [hdiff]
    calc ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) *
            (qC A - qC ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩)
        ≤ ∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1) * L := by
          apply sum_le_sum; intro y _
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (invB_pos _ _).le hDS_pos.le)
          by_cases heq : A.1 = S.1.erase y.1
          · have : A = ⟨S.1.erase y.1, by rw [card_erase_of_mem y.2, S.2]; omega⟩ := Subtype.ext heq
            rw [this, sub_self]; exact hL_nonneg
          · apply hLip
            have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
            have hzS : z ∈ S.1 := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).1
            have hzA : z ∉ A.1 := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
            have hyA : y.1 ∈ A.1 := by
              by_contra hynot
              have hym : y.1 ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨y.2, hynot⟩
              rw [hz, mem_singleton] at hym
              apply heq
              ext w; simp only [mem_erase]
              constructor
              · intro hwA; exact ⟨fun h => hynot (h ▸ hwA), hsub hwA⟩
              · rintro ⟨hwy, hwS⟩
                by_contra hwA
                have hwm : w ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hwS, hwA⟩
                rw [hz, mem_singleton] at hwm; exact hwy (hwm.trans hym.symm)
            have hset : A.1 \ S.1.erase y.1 = {y.1} := by
              ext w; simp only [mem_sdiff, mem_erase, mem_singleton]
              constructor
              · rintro ⟨hwA, hnot⟩; by_contra hwy; exact hnot ⟨hwy, hsub hwA⟩
              · rintro rfl; exact ⟨hyA, fun h => h.1 rfl⟩
            rw [hset, card_singleton]
      _ = (∑ y ∈ S.1.attach, (beta n S.1 y.1 / Dcut n S.1)) * L := (sum_mul _ _ _).symm
      _ = L := by rw [hsum_b, one_mul]
  linarith

/-!
## Part 8: `S_bad` Deficit, `T_clean` Gain, `exists_mu_cut`, and `OMA.solution`
-/

-- Elementary monotonicity bounds for psiInt and psiEnd on 1..10:
lemma psiInt_nonneg {b : ℕ} (hb : 1 ≤ b) : 0 ≤ psiInt b := by
  unfold psiInt; linarith [slack_nonneg (by omega : 0 < 1) hb]

lemma psiEnd_ge_psiInt {b : ℕ} (hb : 1 ≤ b) : psiInt b ≤ psiEnd b := by
  unfold psiInt psiEnd; linarith [end_ge_slack hb]

lemma psiEnd_nonneg {b : ℕ} (hb : 1 ≤ b) : 0 ≤ psiEnd b :=
  (psiInt_nonneg hb).trans (psiEnd_ge_psiInt hb)

private lemma psiInt_ge_sixth_int :
    ∀ b : Fin 11, 3 ≤ b.val → 12 + (b.val + 1 : ℤ) * (2 * b.val - 8) ≥ (b.val + 1 : ℤ) := by
  decide

lemma psiInt_ge_sixth {b : ℕ} (hb3 : 3 ≤ b) (hb10 : b ≤ 10) : (1 / 6 : ℚ) ≤ psiInt b := by
  have hint := psiInt_ge_sixth_int ⟨b, by omega⟩ hb3
  have hq : (b : ℚ) + 1 ≤ 12 + ((b : ℚ) + 1) * (2 * (b : ℚ) - 8) := by exact_mod_cast hint
  have h1b : (Nat.choose (1 + b) 1 : ℚ) = (b : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold psiInt slack invB; rw [h1b]; simp only [Nat.cast_one]
  have hpos : (0 : ℚ) < (b : ℚ) + 1 := by positivity
  rw [← sub_nonneg]
  have hrew : 2 * (1 / ((b : ℚ) + 1) - (1 / 2 - (1 + (b : ℚ) - 2) / 6)) - 1 / 6 =
      (12 + ((b : ℚ) + 1) * (2 * (b : ℚ) - 8) - ((b : ℚ) + 1)) / (6 * ((b : ℚ) + 1)) := by
    field_simp [hpos.ne']; ring
  rw [hrew]; exact div_nonneg (by linarith) (by positivity)

private lemma psiInt_ge_two_fifths_int :
    ∀ b : Fin 11, 4 ≤ b.val → 60 + 5 * (b.val + 1 : ℤ) * (2 * b.val - 8) ≥ 12 * (b.val + 1 : ℤ) := by
  decide

lemma psiInt_ge_two_fifths {b : ℕ} (hb4 : 4 ≤ b) (hb10 : b ≤ 10) : (2 / 5 : ℚ) ≤ psiInt b := by
  have hint := psiInt_ge_two_fifths_int ⟨b, by omega⟩ hb4
  have hq : 12 * ((b : ℚ) + 1) ≤ 60 + 5 * ((b : ℚ) + 1) * (2 * (b : ℚ) - 8) := by exact_mod_cast hint
  have h1b : (Nat.choose (1 + b) 1 : ℚ) = (b : ℚ) + 1 := by
    rw [Nat.choose_one_right]; push_cast; ring
  unfold psiInt slack invB; rw [h1b]; simp only [Nat.cast_one]
  have hpos : (0 : ℚ) < (b : ℚ) + 1 := by positivity
  rw [← sub_nonneg]
  have hrew : 2 * (1 / ((b : ℚ) + 1) - (1 / 2 - (1 + (b : ℚ) - 2) / 6)) - 2 / 5 =
      (60 + 5 * ((b : ℚ) + 1) * (2 * (b : ℚ) - 8) - 12 * ((b : ℚ) + 1)) / (30 * ((b : ℚ) + 1)) := by
    field_simp [hpos.ne']; ring
  rw [hrew]; exact div_nonneg (by linarith) (by positivity)

lemma psiEnd_ge_sixth {b : ℕ} (hb2 : 2 ≤ b) : (1 / 6 : ℚ) ≤ psiEnd b := by
  unfold psiEnd
  have hs : 0 ≤ slack 1 b := slack_nonneg (by omega) (by omega)
  have hb : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
  linarith

lemma psiEnd_ge_five_twelfths {b : ℕ} (hb3 : 3 ≤ b) (hb10 : b ≤ 10) : (5 / 12 : ℚ) ≤ psiEnd b := by
  unfold psiEnd
  have hs : (1 / 12 : ℚ) ≤ slack 1 b := by
    have := psiInt_ge_sixth hb3 hb10; unfold psiInt at this; linarith
  have hb : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb3
  linarith

-- Helper: general 3-tier sum upper bound over a finset U of size d!
lemma sum_three_tier_le {ι : Type*} [DecidableEq ι] (U U₁ U₂ : Finset ι) (f : ι → ℚ)
    (b₁ b₂ b₃ : ℚ) (c₁ c₂ : ℕ)
    (hU₁ : U₁ ⊆ U) (hU₂ : U₂ ⊆ U) (hdisj : Disjoint U₁ U₂)
    (hc₁ : U₁.card ≤ c₁) (hc₂ : U₂.card ≤ c₂) (hc : c₁ + c₂ ≤ U.card)
    (hb32 : b₃ ≤ b₂) (hb21 : b₂ ≤ b₁)
    (hf1 : ∀ x ∈ U₁, f x ≤ b₁) (hf2 : ∀ x ∈ U₂, f x ≤ b₂)
    (hf3 : ∀ x ∈ U \ (U₁ ∪ U₂), f x ≤ b₃) :
    ∑ x ∈ U, f x ≤ (c₁ : ℚ) * b₁ + (c₂ : ℚ) * b₂ + ((U.card - c₁ - c₂ : ℕ) : ℚ) * b₃ := by
  have hunion_sub : U₁ ∪ U₂ ⊆ U := union_subset hU₁ hU₂
  have hsplit : U = (U₁ ∪ U₂) ∪ (U \ (U₁ ∪ U₂)) := (union_sdiff_of_subset hunion_sub).symm
  have hdisj_rest : Disjoint (U₁ ∪ U₂) (U \ (U₁ ∪ U₂)) := disjoint_sdiff
  have hsum : ∑ x ∈ U, f x = (∑ x ∈ U₁, f x) + (∑ x ∈ U₂, f x) + ∑ x ∈ U \ (U₁ ∪ U₂), f x := by
    conv_lhs => rw [hsplit]
    rw [sum_union hdisj_rest, sum_union hdisj]
  rw [hsum]
  have h1 : ∑ x ∈ U₁, f x ≤ (U₁.card : ℚ) * b₁ := by
    calc ∑ x ∈ U₁, f x ≤ ∑ _x ∈ U₁, b₁ := sum_le_sum hf1
      _ = (U₁.card : ℚ) * b₁ := by simp
  have h2 : ∑ x ∈ U₂, f x ≤ (U₂.card : ℚ) * b₂ := by
    calc ∑ x ∈ U₂, f x ≤ ∑ _x ∈ U₂, b₂ := sum_le_sum hf2
      _ = (U₂.card : ℚ) * b₂ := by simp
  have hcard_rest : (U \ (U₁ ∪ U₂)).card = U.card - U₁.card - U₂.card := by
    rw [card_sdiff_of_subset hunion_sub, card_union_of_disjoint hdisj]; omega
  have h3 : ∑ x ∈ U \ (U₁ ∪ U₂), f x ≤ ((U.card - U₁.card - U₂.card : ℕ) : ℚ) * b₃ := by
    calc ∑ x ∈ U \ (U₁ ∪ U₂), f x ≤ ∑ _x ∈ U \ (U₁ ∪ U₂), b₃ := sum_le_sum hf3
      _ = ((U.card - U₁.card - U₂.card : ℕ) : ℚ) * b₃ := by simp [hcard_rest]
  have hcast1 : ((U.card - U₁.card - U₂.card : ℕ) : ℚ) = (U.card : ℚ) - (U₁.card : ℚ) - (U₂.card : ℚ) := by
    have : U₁.card + U₂.card ≤ U.card := by omega
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hcast2 : ((U.card - c₁ - c₂ : ℕ) : ℚ) = (U.card : ℚ) - (c₁ : ℚ) - (c₂ : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [hcast1] at h3; rw [hcast2]
  have hc1q : (U₁.card : ℚ) ≤ (c₁ : ℚ) := by exact_mod_cast hc₁
  have hc2q : (U₂.card : ℚ) ≤ (c₂ : ℚ) := by exact_mod_cast hc₂
  have hd1 : 0 ≤ ((c₁ : ℚ) - (U₁.card : ℚ)) * (b₁ - b₃) := mul_nonneg (by linarith) (by linarith)
  have hd2 : 0 ≤ ((c₂ : ℚ) - (U₂.card : ℚ)) * (b₂ - b₃) := mul_nonneg (by linarith) (by linarith)
  linarith

-- Helper: for any `x ∉ A`, let `r` be the rank of `x` in `insert x A`.
-- Then `ofCuts A = mergeAt r (ofCuts (insert x A))`, so:
--   - block `r` of `ofCuts A` splits into `(s r.castSucc, s r.succ)`,
--   - every block `j ≠ r` survives unchanged,
--   - `(r, s r.castSucc)` uniquely determines `x`!
lemma split_block_structure {n m : ℕ} (hn : 0 < n) (A : CutSet n m) (x : Fin (n - 1)) (hxA : x ∉ A.1) :
    let S := insert x A.1
    let hS : S.card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
    let t := ofCuts n m A.1 A.2
    let s := ofCuts n (m + 1) S hS
    ∃ r : Fin (m + 1),
      S.orderEmbOfFin hS r = x ∧
      (t r).val = (s r.castSucc).val + (s r.succ).val ∧
      (∀ j : Fin (m + 1), j.val < r.val → (s j.castSucc).val = (t j).val) ∧
      (∀ j : Fin (m + 1), r.val < j.val → (s j.succ).val = (t j).val) ∧
      x.val + 1 = bdVec n m A.1 A.2 r.castSucc + (s r.castSucc).val := by
  intro S hS t s
  have hxS : x ∈ S := mem_insert_self x A.1
  have hmem : x ∈ Set.range (S.orderEmbOfFin hS) := by rw [Finset.range_orderEmbOfFin]; exact hxS
  obtain ⟨r, hr⟩ := hmem
  have her := ofCuts_erase_eq_mergeAt hn S hS r
  have hAer : S.erase (S.orderEmbOfFin hS r) = A.1 := by rw [hr]; exact erase_insert hxA
  have ht_eq : t = mergeAt r s (ofCuts_valid n (m + 1) hn S hS) := by
    have h1 : ofCuts n m (S.erase (S.orderEmbOfFin hS r))
        (by rw [card_erase_of_mem (Finset.orderEmbOfFin_mem S hS r), hS]; omega) = t := by
      unfold t; congr 1
    exact h1.symm.trans her
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · rw [ht_eq]
    change (∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = r), (s i).val) = _
    have hfib : (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = r) =
        {r.castSucc, r.succ} := OMA.R_mo_515645_R1_H2_R1.standard_merge_double_fiber r
    have hne : r.castSucc ≠ r.succ := fun h => by have := congrArg Fin.val h; simp at this
    rw [hfib, sum_pair hne]
  · intro j hlt
    rw [ht_eq]
    change (s j.castSucc).val = ∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j), (s i).val
    have hne : j ≠ r := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have hmem_f : j.castSucc ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j) := by
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      change (if j.val ≤ r.val then j.val else j.val - 1) = j.val
      simp [le_of_lt hlt]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (OMA.R_mo_515645_R1_H2_R1.standard_merge_single_fiber r j hne)
    have hfib : (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j) = {w} := hw
    rw [hfib] at hmem_f ⊢
    rw [mem_singleton.mp hmem_f, sum_singleton]
  · intro j hgt
    rw [ht_eq]
    change (s j.succ).val = ∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j), (s i).val
    have hne : j ≠ r := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
    have hmem_f : j.succ ∈ (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j) := by
      refine mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩
      change (if j.val + 1 ≤ r.val then j.val + 1 else j.val + 1 - 1) = j.val
      have hnot : ¬ (j.val + 1 ≤ r.val) := by omega
      simp [hnot]
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (OMA.R_mo_515645_R1_H2_R1.standard_merge_single_fiber r j hne)
    have hfib : (univ : Finset (Fin (m + 2))).filter (fun i => stdMergeFn m r i = j) = {w} := hw
    rw [hfib] at hmem_f ⊢
    rw [mem_singleton.mp hmem_f, sum_singleton]
  · -- x.val + 1 = bdVec A r.castSucc + (s r.castSucc).val!
    -- Because bdVec A r.castSucc = ∑_{i < r} t i = ∑_{i < r} s i.castSucc = bdVec S r.castSucc!
    have hbd_eq : bdVec n m A.1 A.2 r.castSucc = bdVec n (m + 1) S hS r.castSucc.castSucc := by
      -- Prove via leftBd! Wait: leftBd n S x = bdVec n (m + 1) S hS r.castSucc.castSucc!
      -- Even simpler: compare bdVec values directly!
      unfold bdVec
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · have hr1 : r.val ≤ m := by
          -- Wait: could r.val = m? Yes, r : Fin (m + 1), so r.val ≤ m!
          exact Nat.le_of_lt_succ r.isLt
        have hr2 : r.val ≤ m + 1 := by omega
        simp only [Fin.val_castSucc, hr0, hr1, hr2, ↓reduceDIte]
        -- Need (A.orderEmbOfFin (r - 1)) = (S.orderEmbOfFin (r - 1))!
        -- Since prefCut A (r - 1) = prefCut (mergeAt r s) (r - 1) = prefCut S (r - 1)!!
        have hp1 := prefCut_ofCuts n m hn A.1 A.2 ⟨r.val - 1, by omega⟩
        have hp2 := prefCut_ofCuts n (m + 1) hn S hS ⟨r.val - 1, by omega⟩
        have hpm := prefCut_mergeAt r s (ofCuts_valid n (m + 1) hn S hS) ⟨r.val - 1, by omega⟩
        have hlt : r.val - 1 < r.val := by omega
        simp only [hlt, ↓reduceIte] at hpm
        have hpa : prefCut n m t (ofCuts_valid n m hn A.1 A.2) ⟨r.val - 1, by omega⟩ =
            prefCut n m (mergeAt r s (ofCuts_valid n (m + 1) hn S hS))
              (mergeAt_valid r s (ofCuts_valid n (m + 1) hn S hS)) ⟨r.val - 1, by omega⟩ := by
          congr 1
        have hfin : (⟨r.val - 1, by omega⟩ : Fin m).castSucc = ⟨r.val - 1, by omega⟩ := rfl
        rw [← hp1, hpa, hpm, hfin, hp2]
    rw [hbd_eq]
    have hmid : bdVec n (m + 1) S hS r.castSucc.succ = x.val + 1 := by
      rw [← hr]
      unfold bdVec
      have h1 : r.val + 1 ≠ 0 := by omega
      have h2 : r.val + 1 ≤ m + 1 := r.isLt
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
      rfl
    have hle : bdVec n (m + 1) S hS r.castSucc.castSucc ≤ bdVec n (m + 1) S hS r.castSucc.succ :=
      (bdVec_strictMono n (m + 1) hn S hS).monotone (by change r.val ≤ r.val + 1; omega)
    change x.val + 1 = bdVec n (m + 1) S hS r.castSucc.castSucc +
      (bdVec n (m + 1) S hS r.castSucc.succ - bdVec n (m + 1) S hS r.castSucc.castSucc)
    omega


/-!
## Part 8B: `S_bad` and `T_clean` Combinatorics, `exists_mu_cut`, and `OMA.solution`
-/

-- Helper: factorial product for {1, 2}-compositions and single-3 compositions
lemma prod_factorial_le_two {n r : ℕ} (s : Fin r → Fin (n + 1)) (hv : Valid n r s)
    (hle2 : ∀ i, (s i).val ≤ 2) :
    let U := (univ : Finset (Fin r)).filter (fun i => (s i).val = 2)
    U.card = n - r ∧ (∏ i : Fin r, (s i).val.factorial) = 2 ^ (n - r) := by
  intro U
  have hsum_card : U.card + r = n := by
    have h1 : ∀ i : Fin r, (s i).val = 1 + if (s i).val = 2 then 1 else 0 := by
      intro i; have hp := hv.1 i; have h2 := hle2 i; split_ifs <;> omega
    have hsum : ∑ i : Fin r, (s i).val = ∑ i : Fin r, (1 + if (s i).val = 2 then 1 else 0) :=
      sum_congr rfl fun i _ => h1 i
    rw [hv.2, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_boole] at hsum
    change n = r + U.card at hsum
    omega
  have hcard : U.card = n - r := by omega
  refine ⟨hcard, ?_⟩
  have hprod : ∏ i : Fin r, (s i).val.factorial =
      ∏ i : Fin r, (if (s i).val = 2 then 2 else 1) := by
    apply prod_congr rfl; intro i _
    have hp := hv.1 i; have h2 := hle2 i
    by_cases he : (s i).val = 2
    · simp [he]
    · have h1 : (s i).val = 1 := by omega
      simp [h1]
  rw [hprod, ← prod_filter, prod_const, hcard]

lemma prod_factorial_one_three {n r : ℕ} (s : Fin r → Fin (n + 1)) (hv : Valid n r s)
    (j : Fin r) (hj3 : (s j).val = 3) (hrest : ∀ i, i ≠ j → (s i).val ≤ 2) :
    let U := ((univ : Finset (Fin r)).erase j).filter (fun i => (s i).val = 2)
    U.card = n - r - 2 ∧ (∏ i : Fin r, (s i).val.factorial) = 6 * 2 ^ (n - r - 2) := by
  intro U
  have hsum_card : U.card + r + 2 = n := by
    have h1 : ∀ i ∈ (univ : Finset (Fin r)).erase j, (s i).val = 1 + if (s i).val = 2 then 1 else 0 := by
      intro i hi
      have hne : i ≠ j := (mem_erase.mp hi).1
      have hp := hv.1 i; have h2 := hrest i hne; split_ifs <;> omega
    have hsplit := Finset.add_sum_erase (univ : Finset (Fin r)) (fun i => (s i).val) (mem_univ j)
    rw [hv.2, hj3] at hsplit
    have h2 : ∑ i ∈ (univ : Finset (Fin r)).erase j, (s i).val =
        ∑ i ∈ (univ : Finset (Fin r)).erase j, (1 + if (s i).val = 2 then 1 else 0) :=
      sum_congr rfl h1
    rw [h2, sum_add_distrib, sum_const, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, sum_boole] at hsplit
    change 3 + ((r - 1) + U.card) = n at hsplit
    have hr1 : 1 ≤ r := by have := j.isLt; omega
    omega
  have hcard : U.card = n - r - 2 := by omega
  refine ⟨hcard, ?_⟩
  rw [← Finset.mul_prod_erase (univ : Finset (Fin r)) (fun i => (s i).val.factorial) (mem_univ j), hj3]
  have hrest_prod : ∏ i ∈ (univ : Finset (Fin r)).erase j, (s i).val.factorial =
      ∏ i ∈ (univ : Finset (Fin r)).erase j, (if (s i).val = 2 then 2 else 1) := by
    apply prod_congr rfl; intro i hi
    have hne : i ≠ j := (mem_erase.mp hi).1
    have hp := hv.1 i; have h2 := hrest i hne
    by_cases he : (s i).val = 2
    · simp [he]
    · have h1 : (s i).val = 1 := by omega
      simp [h1]
  rw [hrest_prod, ← prod_filter, prod_const, hcard]
  norm_num

-- Helper: Dcut superadditive lower bound for `S : CutSet n (m + 1)` with `D_min = d - 1/6`:
lemma Dcut_ge_d_add_extra {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hnm : n - (m + 1) ≤ 10)
    (S : CutSet n (m + 1)) (d : ℕ)
    (hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6) :
    let s := ofCuts n (m + 1) S.1 S.2
    (d : ℚ) - 1 / 6 + psiEnd (s ⟨0, by omega⟩).val + psiEnd (s ⟨m + 1, by omega⟩).val +
      ∑ j ∈ (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1),
        psiInt (s j).val ≤ Dcut n S.1 := by
  have h := Dcut_ge_superadd n (m + 1) hn (by omega) hnm S.1 S.2
  dsimp only at h ⊢
  rwa [hDmin] at h

-- Helper: single block psi contribution at any index j (endpoint or interior)
lemma Dcut_ge_one_block {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hnm : n - (m + 1) ≤ 10)
    (S : CutSet n (m + 1)) (d : ℕ)
    (hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6)
    (j : Fin (m + 2)) :
    let s := ofCuts n (m + 1) S.1 S.2
    (d : ℚ) - 1 / 6 + psiInt (s j).val ≤ Dcut n S.1 := by
  intro s
  have hsup := Dcut_ge_d_add_extra hn hm hnm S d hDmin
  dsimp only at hsup
  have hv := ofCuts_valid n (m + 1) hn S.1 S.2
  have h0nn := psiEnd_nonneg (hv.1 ⟨0, by omega⟩)
  have hmnn := psiEnd_nonneg (hv.1 ⟨m + 1, by omega⟩)
  have hsum_nn : 0 ≤ ∑ i ∈ (univ : Finset (Fin (m + 2))).filter (fun i => 0 < i.val ∧ i.val < m + 1),
      psiInt (s i).val := sum_nonneg fun i _ => psiInt_nonneg (hv.1 i)
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq]; linarith [psiEnd_ge_psiInt (hv.1 ⟨0, by omega⟩)]
  · by_cases hjm : j.val = m + 1
    · have hjeq : j = ⟨m + 1, by omega⟩ := Fin.ext hjm
      rw [hjeq]; linarith [psiEnd_ge_psiInt (hv.1 ⟨m + 1, by omega⟩)]
    · have hjmem : j ∈ (univ : Finset (Fin (m + 2))).filter (fun i => 0 < i.val ∧ i.val < m + 1) :=
        mem_filter.mpr ⟨mem_univ _, by have := j.isLt; omega, by have := j.isLt; omega⟩
      have hle := single_le_sum (f := fun i => psiInt (s i).val)
        (fun i _ => psiInt_nonneg (hv.1 i)) hjmem
      linarith

lemma Dcut_ge_two_blocks {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hnm : n - (m + 1) ≤ 10)
    (S : CutSet n (m + 1)) (d : ℕ)
    (hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6)
    (j₁ j₂ : Fin (m + 2)) (hne : j₁ ≠ j₂) :
    let s := ofCuts n (m + 1) S.1 S.2
    (d : ℚ) - 1 / 6 + (if j₁.val = 0 ∨ j₁.val = m + 1 then psiEnd (s j₁).val else psiInt (s j₁).val) +
      (if j₂.val = 0 ∨ j₂.val = m + 1 then psiEnd (s j₂).val else psiInt (s j₂).val) ≤ Dcut n S.1 := by
  intro s
  have hsup := Dcut_ge_d_add_extra hn hm hnm S d hDmin
  dsimp only at hsup
  have hv := ofCuts_valid n (m + 1) hn S.1 S.2
  -- Rewrite the RHS sum as ∑ over ALL j : Fin (m + 2) of (if endpoint then psiEnd else psiInt)!
  let term : Fin (m + 2) → ℚ := fun j =>
    if j.val = 0 ∨ j.val = m + 1 then psiEnd (s j).val else psiInt (s j).val
  have hterm_nn : ∀ j, 0 ≤ term j := by
    intro j; dsimp [term]; split_ifs
    · exact psiEnd_nonneg (hv.1 j)
    · exact psiInt_nonneg (hv.1 j)
  have hsum_all : psiEnd (s ⟨0, by omega⟩).val + psiEnd (s ⟨m + 1, by omega⟩).val +
      ∑ j ∈ (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1), psiInt (s j).val =
      ∑ j : Fin (m + 2), term j := by
    have hset : (univ : Finset (Fin (m + 2))) =
        insert ⟨0, by omega⟩ (insert ⟨m + 1, by omega⟩
          ((univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1))) := by
      ext j; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]
      have hj := j.isLt
      by_cases h0 : j.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases hjm : j.val = m + 1
        · exact Or.inr (Or.inl (Fin.ext hjm))
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    have hn0 : (⟨0, by omega⟩ : Fin (m + 2)) ∉ insert ⟨m + 1, by omega⟩
        ((univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1)) := by
      simp [Fin.ext_iff]
    have hnm' : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉
        (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1) := by
      simp
    conv_rhs => rw [hset]
    rw [sum_insert hn0, sum_insert hnm']
    have h0 : term ⟨0, by omega⟩ = psiEnd (s ⟨0, by omega⟩).val := by simp [term]
    have hm1 : term ⟨m + 1, by omega⟩ = psiEnd (s ⟨m + 1, by omega⟩).val := by simp [term]
    have hint : ∑ j ∈ (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1), term j =
        ∑ j ∈ (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1), psiInt (s j).val := by
      apply sum_congr rfl; intro j hj
      have h1 := (mem_filter.mp hj).2
      dsimp [term]; rw [if_neg (by omega)]
    rw [h0, hm1, hint]; ring
  have hpair : term j₁ + term j₂ ≤ ∑ j : Fin (m + 2), term j := by
    calc term j₁ + term j₂ = ∑ j ∈ ({j₁, j₂} : Finset (Fin (m + 2))), term j := (sum_pair hne).symm
      _ ≤ ∑ j : Fin (m + 2), term j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hterm_nn j
  dsimp [term] at hpair
  linarith

-- Shared predicate for `Tclean`:
abbrev isTclean (n m : ℕ) (A : CutSet n m) : Prop :=
  let t := ofCuts n m A.1 A.2
  (2 ≤ (t ⟨0, by omega⟩).val ∧ 2 ≤ (t ⟨m, by omega⟩).val) ∨
  (∃ i : Fin (m + 1), 4 ≤ (t i).val) ∨
  (∃ i j : Fin (m + 1), i ≠ j ∧ 3 ≤ (t i).val ∧ 3 ≤ (t j).val) ∨
  ((2 ≤ (t ⟨0, by omega⟩).val ∨ 2 ≤ (t ⟨m, by omega⟩).val) ∧ ∃ i : Fin (m + 1), 3 ≤ (t i).val)

lemma Sbad_deficit_bound (n m : ℕ)
    (hcase : (n = 21 ∧ m = 14) ∨ (n = 32 ∧ m = 22)) :
    let d := n - (m + 1)
    ∑ A : CutSet n m, max (LC n m A - vC n m A) 0 ≤
      ((Nat.choose m (d - 1) * (n.factorial / 2 ^ (d - 1)) : ℕ) : ℚ) / (6 * (d : ℚ)) := by
  intro d
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hm : 2 ≤ m := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hnm : n - (m + 1) ≤ 10 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hd_pos : 0 < d := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
  -- Step 1: Bound total deficit via Sbad!
  let Sbad : Finset (CutSet n (m + 1)) :=
    univ.filter (fun S =>
      let s := ofCuts n (m + 1) S.1 S.2
      (s ⟨0, by omega⟩).val = 1 ∧ (s ⟨m + 1, by omega⟩).val = 1 ∧ ∀ j, (s j).val ≤ 2)
  have hD_ge_d_of_not_Sbad : ∀ S : CutSet n (m + 1), S ∉ Sbad → (d : ℚ) ≤ Dcut n S.1 := by
    intro S hnot
    simp only [Sbad, mem_filter, mem_univ, true_and, not_and, not_forall, not_le] at hnot
    set s := ofCuts n (m + 1) S.1 S.2
    have hv := ofCuts_valid n (m + 1) hn S.1 S.2
    have hsup := Dcut_ge_d_add_extra hn (by omega) hnm S d hDmin
    dsimp only at hsup
    have h0nn := psiEnd_nonneg (hv.1 ⟨0, by omega⟩)
    have hmnn := psiEnd_nonneg (hv.1 ⟨m + 1, by omega⟩)
    have hsum_nn : 0 ≤ ∑ j ∈ (univ : Finset (Fin (m + 2))).filter (fun j => 0 < j.val ∧ j.val < m + 1),
        psiInt (s j).val := sum_nonneg fun j _ => psiInt_nonneg (hv.1 j)
    by_cases h0 : (s ⟨0, by omega⟩).val = 1
    · by_cases hm1 : (s ⟨m + 1, by omega⟩).val = 1
      · obtain ⟨j, hj⟩ := hnot h0 hm1
        have hj3 : 3 ≤ (s j).val := by omega
        have hj10 : (s j).val ≤ 10 := (ofCuts_part_le n (m + 1) hn S.1 S.2 j).trans hnm
        have h1 := Dcut_ge_one_block hn (by omega) hnm S d hDmin j
        have h2 := psiInt_ge_sixth hj3 hj10
        dsimp only at h1; linarith
      · have hm2 : 2 ≤ (s ⟨m + 1, by omega⟩).val := by have hp : 0 < (s ⟨m + 1, by omega⟩).val := hv.1 ⟨m + 1, by omega⟩; omega
        have h2 := psiEnd_ge_sixth hm2
        linarith
    · have h02 : 2 ≤ (s ⟨0, by omega⟩).val := by have hp : 0 < (s ⟨0, by omega⟩).val := hv.1 ⟨0, by omega⟩; omega
      have h2 := psiEnd_ge_sixth h02
      linarith
  -- Deficit bound: ∑ A, max (LC A - vC A) 0 ≤ (∑ S ∈ Sbad, wC S) / (6 * d)!
  have hdef_le : ∑ A : CutSet n m, max (LC n m A - vC n m A) 0 ≤
      (∑ S ∈ Sbad, wC n m S) / (6 * (d : ℚ)) := by
    have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
    have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
    have hA_bound : ∀ A : CutSet n m, max (LC n m A - vC n m A) 0 ≤
        ∑ S ∈ Sbad, if A.1 ⊆ S.1 then vC n m A * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) else 0 := by
      intro A
      apply max_le
      · -- LC A - vC A = ∑_{S ⊇ A} vC A * (1 / Dcut S - 1 / d) ≤ ∑_{S ∈ Sbad, S ⊇ A} vC A * (1/(d-1/6) - 1/d)
        have hcard_cA : ((univ : Finset (Fin (n - 1))) \ A.1).card = d := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.2]; omega
        have hsum_d : ∑ S : CutSet n (m + 1), (if A.1 ⊆ S.1 then vC n m A / (d : ℚ) else 0) = vC n m A := by
          have hfilt : (univ : Finset (CutSet n (m + 1))).filter (fun S => A.1 ⊆ S.1) =
              ((univ : Finset (Fin (n - 1))) \ A.1).attach.image
                (fun x => ⟨insert x.1 A.1, by rw [card_insert_of_notMem (mem_sdiff.mp x.2).2, A.2]⟩) := by
            ext S; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
            constructor
            · intro hsub
              have hcard1 : (S.1 \ A.1).card = 1 := by rw [card_sdiff_of_subset hsub, S.2, A.2]; omega
              obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
              refine ⟨⟨x, mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (hx ▸ mem_singleton_self x)).2⟩⟩, Subtype.ext ?_⟩
              ext z; simp only [mem_insert]
              constructor
              · rintro (rfl | hzA)
                · exact (mem_sdiff.mp (hx ▸ mem_singleton_self z)).1
                · exact hsub hzA
              · intro hzS
                by_cases hzA : z ∈ A.1
                · exact Or.inr hzA
                · have hzm : z ∈ S.1 \ A.1 := mem_sdiff.mpr ⟨hzS, hzA⟩
                  rw [hx, mem_singleton] at hzm; exact Or.inl hzm
            · rintro ⟨⟨x, _⟩, rfl⟩; exact subset_insert x A.1
          rw [← sum_filter, hfilt, sum_image]
          · rw [sum_const, card_attach, hcard_cA, nsmul_eq_mul, mul_div_cancel₀ _ hd_q.ne']
          · intro x _ y _ hxy
            have hset : insert x.1 A.1 = insert y.1 A.1 := congrArg Subtype.val hxy
            have hxA : x.1 ∉ A.1 := (mem_sdiff.mp x.2).2
            rcases mem_insert.mp (hset ▸ mem_insert_self x.1 A.1) with h | h
            · exact Subtype.ext h
            · exact absurd h hxA
        have hu : Sbad ∪ (univ \ Sbad) = (univ : Finset (CutSet n (m + 1))) :=
          union_sdiff_of_subset (subset_univ _)
        have hlhs : LC n m A - vC n m A =
            (∑ S ∈ Sbad, (cC n m S A - if A.1 ⊆ S.1 then vC n m A / (d : ℚ) else 0)) +
            ∑ S ∈ univ \ Sbad, (cC n m S A - if A.1 ⊆ S.1 then vC n m A / (d : ℚ) else 0) := by
          conv_lhs => rw [← sum_cC_col n m A, ← hsum_d, ← sum_sub_distrib, ← hu, sum_union disjoint_sdiff]
        rw [hlhs]
        have hpart1 : ∑ S ∈ Sbad, (cC n m S A - if A.1 ⊆ S.1 then vC n m A / (d : ℚ) else 0) ≤
            ∑ S ∈ Sbad, if A.1 ⊆ S.1 then vC n m A * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) else 0 := by
          apply sum_le_sum; intro S _
          unfold cC
          by_cases hsub : A.1 ⊆ S.1
          · simp only [hsub, ↓reduceIte]
            have hDminS := Dcut_ge_Dmin n (m + 1) hn S.1 S.2
            rw [hDmin] at hDminS
            have hinv : 1 / Dcut n S.1 ≤ 1 / ((d : ℚ) - 1 / 6) :=
              one_div_le_one_div_of_le hd_gt hDminS
            have h1 : vC n m A / Dcut n S.1 - vC n m A / (d : ℚ) =
                vC n m A * (1 / Dcut n S.1 - 1 / (d : ℚ)) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left (by linarith) (vC_pos n m hn A).le
          · simp [hsub]
        have hpart2 : ∑ S ∈ univ \ Sbad, (cC n m S A - if A.1 ⊆ S.1 then vC n m A / (d : ℚ) else 0) ≤ 0 := by
          apply sum_nonpos; intro S hS
          have hSb : S ∉ Sbad := (mem_sdiff.mp hS).2
          unfold cC
          by_cases hsub : A.1 ⊆ S.1
          · simp only [hsub, ↓reduceIte]
            have hDd := hD_ge_d_of_not_Sbad S hSb
            have hinv : 1 / Dcut n S.1 ≤ 1 / (d : ℚ) := one_div_le_one_div_of_le hd_q hDd
            have h1 : vC n m A / Dcut n S.1 - vC n m A / (d : ℚ) =
                vC n m A * (1 / Dcut n S.1 - 1 / (d : ℚ)) := by ring
            rw [h1]
            exact mul_nonpos_of_nonneg_of_nonpos (vC_pos n m hn A).le (by linarith)
          · simp [hsub]
        linarith
      · apply sum_nonneg; intro S _
        split_ifs
        · apply mul_nonneg (vC_pos n m hn A).le
          have h1 : 1 / (d : ℚ) ≤ 1 / ((d : ℚ) - 1 / 6) :=
            one_div_le_one_div_of_le hd_gt (by linarith)
          linarith
        · exact le_rfl
    calc ∑ A : CutSet n m, max (LC n m A - vC n m A) 0
        ≤ ∑ A : CutSet n m, ∑ S ∈ Sbad,
            if A.1 ⊆ S.1 then vC n m A * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) else 0 :=
          sum_le_sum fun A _ => hA_bound A
      _ = ∑ S ∈ Sbad, ∑ A : CutSet n m,
            if A.1 ⊆ S.1 then vC n m A * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) else 0 := sum_comm
      _ ≤ ∑ S ∈ Sbad, wC n m S / (6 * (d : ℚ)) := by
          apply sum_le_sum; intro S hS
          -- For S ∈ Sbad, ∑_{A ⊆ S} vC A = wC S * Dcut S = wC S * (d - 1/6)!
          have hS_sum : (∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A else 0) = wC n m S * Dcut n S.1 := by
            have hrow := sum_cC_row n m hn S
            unfold cC at hrow
            have hDpos := (Dcut_pos n (card_pos.mp (by omega : 0 < S.1.card))).ne'
            have h1 : ∑ A : CutSet n m, (if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0) =
                (∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A else 0) / Dcut n S.1 := by
              rw [sum_div]; apply sum_congr rfl; intro A _; split_ifs <;> simp
            rw [h1, div_eq_iff hDpos] at hrow
            exact hrow
          have hDS_eq : Dcut n S.1 = (d : ℚ) - 1 / 6 := by
            have hdec := Dcut_exact_decomp n (m + 1) hn S.1 S.2
            dsimp only at hdec; rw [hDmin] at hdec
            have hprops := (mem_filter.mp hS).2
            dsimp only at hprops
            have h0 : ((ofCuts n (m + 1) S.1 S.2 ⟨0, by omega⟩).val : ℚ) - 1 = 0 := by rw [hprops.1]; norm_num
            have hm1 : ((ofCuts n (m + 1) S.1 S.2 ⟨m + 1, by omega⟩).val : ℚ) - 1 = 0 := by rw [hprops.2.1]; norm_num
            have hsl0 : ∑ i : Fin (m + 1), slack (ofCuts n (m + 1) S.1 S.2 i.castSucc).val
                (ofCuts n (m + 1) S.1 S.2 i.succ).val = 0 := by
              apply sum_eq_zero; intro i _
              have hv := ofCuts_valid n (m + 1) hn S.1 S.2
              have h1 := hv.1 i.castSucc; have h2 := hprops.2.2 i.castSucc
              have h3 := hv.1 i.succ; have h4 := hprops.2.2 i.succ
              have ha : (ofCuts n (m + 1) S.1 S.2 i.castSucc).val = 1 ∨ (ofCuts n (m + 1) S.1 S.2 i.castSucc).val = 2 := by omega
              have hb : (ofCuts n (m + 1) S.1 S.2 i.succ).val = 1 ∨ (ofCuts n (m + 1) S.1 S.2 i.succ).val = 2 := by omega
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] <;> norm_num [slack, invB, Nat.choose]
            rw [hdec, h0, hm1, hsl0]; ring
          have hpull : (∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) else 0) =
              (∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A else 0) * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) := by
            rw [sum_mul]; apply sum_congr rfl; intro A _; split_ifs <;> simp
          rw [hpull, hS_sum, hDS_eq]
          have hident : wC n m S * ((d : ℚ) - 1 / 6) * (1 / ((d : ℚ) - 1 / 6) - 1 / (d : ℚ)) =
              wC n m S / (6 * (d : ℚ)) := by
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (dsimp only [d]; ring)
          rw [hident]
      _ = (∑ S ∈ Sbad, wC n m S) / (6 * (d : ℚ)) := (sum_div _ _ _).symm
  -- Step 2: Upper bound ∑ S ∈ Sbad, wC S ≤ choose m (d - 1) * (n! / 2^(d - 1))!
  have hSbad_sum_le : ∑ S ∈ Sbad, wC n m S ≤
      ((Nat.choose m (d - 1) * (n.factorial / 2 ^ (d - 1)) : ℕ) : ℚ) := by
    have hSbad_w : ∀ S ∈ Sbad, wC n m S = ((n.factorial / 2 ^ (d - 1) : ℕ) : ℚ) := by
      intro S hS
      have hp := (mem_filter.mp hS).2; dsimp only at hp
      have hv := ofCuts_valid n (m + 1) hn S.1 S.2
      have hpf := (prod_factorial_le_two (ofCuts n (m + 1) S.1 S.2) hv hp.2.2).2
      have hsub : n - (m + 2) = d - 1 := by omega
      rw [hsub] at hpf
      unfold wC shapeW
      rw [if_pos (And.intro hv.1 hv.2), hpf]
    have hSbad_card : Sbad.card ≤ Nat.choose m (d - 1) := by
      -- Inject S ∈ Sbad into powersetCard (d - 1) (univ : Finset (Fin m)) via interior blocks equal to 2!
      let code : CutSet n (m + 1) → Finset (Fin m) := fun S =>
        (univ : Finset (Fin m)).filter (fun j => (ofCuts n (m + 1) S.1 S.2 j.succ.castSucc).val = 2)
      have hmaps : ∀ S ∈ Sbad, code S ∈ powersetCard (d - 1) (univ : Finset (Fin m)) := by
        intro S hS
        have hp := (mem_filter.mp hS).2; dsimp only at hp
        have hv := ofCuts_valid n (m + 1) hn S.1 S.2
        have hpf := (prod_factorial_le_two (ofCuts n (m + 1) S.1 S.2) hv hp.2.2).1
        rw [mem_powersetCard]
        refine ⟨subset_univ _, ?_⟩
        -- Compare code S with all blocks equal to 2 (since endpoints are 1, they coincide!)
        let U := (univ : Finset (Fin (m + 2))).filter (fun i => (ofCuts n (m + 1) S.1 S.2 i).val = 2)
        have hbij : U = (code S).image (fun j : Fin m => j.succ.castSucc) := by
          ext i; simp only [U, code, mem_filter, mem_univ, true_and, mem_image]
          constructor
          · intro hi2
            have hi0 : i.val ≠ 0 := by intro h; have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this] at hi2; omega
            have him : i.val ≠ m + 1 := by intro h; have : i = ⟨m + 1, by omega⟩ := Fin.ext h; rw [this] at hi2; omega
            have hilt := i.isLt
            refine ⟨⟨i.val - 1, by omega⟩, ?_, Fin.ext (by simp; omega)⟩
            have heq : (⟨i.val - 1, by omega⟩ : Fin m).succ.castSucc = i := Fin.ext (by simp; omega)
            rwa [heq]
          · rintro ⟨j, hj, rfl⟩; exact hj
        have hinj_e : Function.Injective (fun j : Fin m => j.succ.castSucc) :=
          fun a b h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
        have hc : U.card = (code S).card := by rw [hbij, card_image_of_injective _ hinj_e]
        change U.card = n - (m + 2) at hpf
        omega
      have hinj : Set.InjOn code Sbad := by
        intro S₁ hS₁ S₂ hS₂ hcode
        have hp1 := (mem_filter.mp hS₁).2; dsimp only at hp1
        have hp2 := (mem_filter.mp hS₂).2; dsimp only at hp2
        have hv1 := ofCuts_valid n (m + 1) hn S₁.1 S₁.2
        have hv2 := ofCuts_valid n (m + 1) hn S₂.1 S₂.2
        apply Subtype.ext
        apply ofCuts_injective n (m + 1) hn S₁.2 S₂.2
        funext i; apply Fin.ext
        by_cases hi0 : i.val = 0
        · have heq : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [heq, hp1.1, hp2.1]
        · by_cases him : i.val = m + 1
          · have heq : i = ⟨m + 1, by omega⟩ := Fin.ext him; rw [heq, hp1.2.1, hp2.2.1]
          · have hilt := i.isLt
            let j : Fin m := ⟨i.val - 1, by omega⟩
            have hj_eq : j.succ.castSucc = i := Fin.ext (by simp [j]; omega)
            have hmem : j ∈ code S₁ ↔ j ∈ code S₂ := by rw [hcode]
            simp only [code, mem_filter, mem_univ, true_and, hj_eq] at hmem
            have h1a := hv1.1 i; have h1b := hp1.2.2 i
            have h2a := hv2.1 i; have h2b := hp2.2.2 i
            by_cases h2 : (ofCuts n (m + 1) S₁.1 S₁.2 i).val = 2
            · rw [h2, hmem.mp h2]
            · have h2' : (ofCuts n (m + 1) S₂.1 S₂.2 i).val ≠ 2 := fun h => h2 (hmem.mpr h)
              omega
      calc Sbad.card ≤ (powersetCard (d - 1) (univ : Finset (Fin m))).card :=
            Finset.card_le_card_of_injOn code hmaps hinj
        _ = Nat.choose m (d - 1) := by rw [card_powersetCard, card_univ, Fintype.card_fin]
    calc ∑ S ∈ Sbad, wC n m S
        = ∑ _S ∈ Sbad, ((n.factorial / 2 ^ (d - 1) : ℕ) : ℚ) := sum_congr rfl hSbad_w
      _ = (Sbad.card : ℚ) * ((n.factorial / 2 ^ (d - 1) : ℕ) : ℚ) := by simp
      _ ≤ (Nat.choose m (d - 1) : ℚ) * ((n.factorial / 2 ^ (d - 1) : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hSbad_card) (Nat.cast_nonneg _)
      _ = ((Nat.choose m (d - 1) * (n.factorial / 2 ^ (d - 1)) : ℕ) : ℚ) := by push_cast; rfl
  exact hdef_le.trans (div_le_div_of_nonneg_right hSbad_sum_le (by positivity))

lemma Tclean_Lv_case4 (n m : ℕ)
    (hcase : (n = 21 ∧ m = 14) ∨ (n = 32 ∧ m = 22))
    (A : CutSet n m)
    (hle3 : ∀ j : Fin (m + 1), (ofCuts n m A.1 A.2 j).val ≤ 3)
    (hend : 2 ≤ (ofCuts n m A.1 A.2 ⟨0, by omega⟩).val ∨ 2 ≤ (ofCuts n m A.1 A.2 ⟨m, by omega⟩).val)
    (j : Fin (m + 1)) (hj3 : 3 ≤ (ofCuts n m A.1 A.2 j).val) :
    let d := n - (m + 1)
    ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / Dcut n (insert x A.1)) ≤
      4 / (d : ℚ) + ((d - 4 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) := by
  intro d
  classical
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hm : 2 ≤ m := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hnm : n - (m + 1) ≤ 10 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hd_pos : 0 < d := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
  let lvMax : ℚ := 4 / (d : ℚ) + ((d - 4 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6)
  set U : Finset (Fin (n - 1)) := (univ : Finset (Fin (n - 1))) \ A.1
  have hU_card : U.card = d := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.2]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
  have hinv_base : ∀ x ∈ U, 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) - 1 / 6) := by
    intro x hx
    have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
    have hD := Dcut_ge_Dmin n (m + 1) hn (insert x A.1) (by rw [card_insert_of_notMem hxA, A.2])
    rw [hDmin] at hD
    exact one_div_le_one_div_of_le hd_gt hD
  set t := ofCuts n m A.1 A.2
  change ∀ j : Fin (m + 1), (t j).val ≤ 3 at hle3
  change 2 ≤ (t ⟨0, by omega⟩).val ∨ 2 ≤ (t ⟨m, by omega⟩).val at hend
  change 3 ≤ (t j).val at hj3
  -- For every x ∈ U, choose its split rank r(x) and left piece u(x) via split_block_structure!
  have hsp : ∀ x (hx : x ∈ U), ∃ r : Fin (m + 1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, A.2]
      let s := ofCuts n (m + 1) S hS
      S.orderEmbOfFin hS r = x ∧
      (t r).val = (s r.castSucc).val + (s r.succ).val ∧
      (∀ j : Fin (m + 1), j.val < r.val → (s j.castSucc).val = (t j).val) ∧
      (∀ j : Fin (m + 1), r.val < j.val → (s j.succ).val = (t j).val) ∧
      x.val + 1 = bdVec n m A.1 A.2 r.castSucc + (s r.castSucc).val :=
    fun x hx => split_block_structure hn A x (mem_sdiff.mp hx).2
  -- Helper: count of x ∈ U splitting a fixed block j with s(j.castSucc) in a given set W ⊆ ℕ is ≤ W.card!
  have hcount_ru : ∀ (j : Fin (m + 1)) (W : Finset ℕ),
      (U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ W)).card ≤ W.card := by
    intro j W
    let F := U.filter (fun x => ∃ (hx : x ∉ A.1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
      S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ W)
    let g : Fin (n - 1) → ℕ := fun x =>
      if hx : x ∉ A.1 then
        (ofCuts n (m + 1) (insert x A.1) (by rw [card_insert_of_notMem hx, A.2]) j.castSucc).val
      else 0
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hxA, _, hmem⟩ := (mem_filter.mp hx).2
      dsimp [g]; rw [dif_pos hxA]; exact hmem
    · intro x₁ hx₁ x₂ hx₂ hg
      have hx₁U : x₁ ∈ U := (mem_filter.mp hx₁).1
      have hx₂U : x₂ ∈ U := (mem_filter.mp hx₂).1
      obtain ⟨hx₁A, hr₁, _⟩ := (mem_filter.mp hx₁).2
      obtain ⟨hx₂A, hr₂, _⟩ := (mem_filter.mp hx₂).2
      dsimp [g] at hg; rw [dif_pos hx₁A, dif_pos hx₂A] at hg
      obtain ⟨r₁, h1e, _, _, _, h1x⟩ := hsp x₁ hx₁U
      obtain ⟨r₂, h2e, _, _, _, h2x⟩ := hsp x₂ hx₂U
      have hr1_eq : r₁ = j := ((insert x₁ A.1).orderEmbOfFin _).injective (h1e.trans hr₁.symm)
      have hr2_eq : r₂ = j := ((insert x₂ A.1).orderEmbOfFin _).injective (h2e.trans hr₂.symm)
      subst hr1_eq; subst hr2_eq
      apply Fin.ext; omega
  -- Also for any fixed block j, count of ALL x ∈ U splitting block j is ≤ (t j).val - 1!
  have hcount_r : ∀ (j : Fin (m + 1)),
      (U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x)).card ≤
        (t j).val - 1 := by
    intro j
    have hsub : U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x) ⊆
        U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧
          (ofCuts n (m + 1) S hS j.castSucc).val ∈ (Finset.Ico 1 (t j).val)) := by
      intro x hx
      have hxU : x ∈ U := (mem_filter.mp hx).1
      obtain ⟨hxA, hr⟩ := (mem_filter.mp hx).2
      obtain ⟨r, hre, hsum, _, _, _⟩ := hsp x hxU
      have hrj : r = j := ((insert x A.1).orderEmbOfFin _).injective (hre.trans hr.symm)
      subst hrj
      have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) (by rw [card_insert_of_notMem hxA, A.2])
      have hp1 := hvS.1 r.castSucc; have hp2 := hvS.1 r.succ
      exact mem_filter.mpr ⟨hxU, hxA, hr, Finset.mem_Ico.mpr ⟨hp1, by omega⟩⟩
    calc _ ≤ (U.filter (fun x => ∃ (hx : x ∉ A.1), _)).card := card_le_card hsub
      _ ≤ (Finset.Ico 1 (t j).val).card := hcount_ru j (Finset.Ico 1 (t j).val)
      _ = (t j).val - 1 := Nat.card_Ico 1 (t j).val
  -- Now handle the 4 cases of Tclean via sum_three_tier_le!
  have hlv1_le : 2 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv2_le : 1 / ((d : ℚ) - 1 / 6) + 2 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 7 / 30) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv4a_le : 1 / ((d : ℚ) - 1 / 6) + 1 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 4) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv4b_le : 3 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hj_eq : (t j).val = 3 := le_antisymm (hle3 j) hj3
  -- Subcase 4a: j = 0 or j = m (an endpoint is 3!)
  by_cases hj_end : j.val = 0 ∨ j.val = m
  · rcases hj_end with hj0 | hjm
    · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
      let U₁ := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val = 1)
      let U₂ := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val = 2)
      have hU1_card : U₁.card ≤ 1 := by
        have hsub : U₁ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({1} : Finset ℕ)) := by
          intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, h1⟩
          exact mem_filter.mpr ⟨hxU, hxA, hr, mem_singleton.mpr h1⟩
        exact (card_le_card hsub).trans ((hcount_ru j {1}).trans (by simp))
      have hU2_card : U₂.card ≤ 1 := by
        have hsub : U₂ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({2} : Finset ℕ)) := by
          intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, h2⟩
          exact mem_filter.mpr ⟨hxU, hxA, hr, mem_singleton.mpr h2⟩
        exact (card_le_card hsub).trans ((hcount_ru j {2}).trans (by simp))
      have hdisj : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨hx1, _, ha⟩ := (mem_filter.mp h1).2
        obtain ⟨hx2, _, hb⟩ := (mem_filter.mp h2).2; omega
      have hf2 : ∀ x ∈ U₂, 1 / Dcut n (insert x A.1) ≤ 1 / (d : ℚ) := by
        intro x hx
        have hxA : x ∉ A.1 := (mem_sdiff.mp (mem_filter.mp hx).1).2
        obtain ⟨_, _, h2⟩ := (mem_filter.mp hx).2
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have h0_eq : j.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [hjeq])
        have h2' : (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val = 2 := by simpa [h0_eq] using h2
        have hmnn := psiEnd_nonneg (hvS.1 ⟨m + 1, by omega⟩)
        have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        have hge2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by omega
        exact one_div_le_one_div_of_le hd_q (by linarith [psiEnd_ge_sixth hge2])
      have hf3 : ∀ x ∈ U \ (U₁ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 4) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot := (mem_sdiff.mp hx).2
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, hsum, hlt, _, _⟩ := hsp x hxU
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have hrne : r ≠ j := by
          rintro rfl
          have hp1 := hvS.1 r.castSucc; have hp2 := hvS.1 r.succ
          have hcases : (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val = 1 ∨
              (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val = 2 := by omega
          rcases hcases with h1 | h2
          · exact hnot (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, hre, h1⟩))
          · exact hnot (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, hre, h2⟩))
        have hjl : j.val < r.val := by have : r.val ≠ j.val := fun h => hrne (Fin.ext h); omega
        have heq := hlt j hjl
        have h0_eq : j.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [hjeq])
        rw [h0_eq] at heq
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have hmnn := psiEnd_nonneg (hvS.1 ⟨m + 1, by omega⟩)
        have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS ⟨0, by omega⟩).trans hnm
        have hge3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by omega
        exact one_div_le_one_div_of_le (by positivity)
          (by linarith [psiEnd_ge_five_twelfths hge3 hle10])
      have htier := sum_three_tier_le U U₁ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / ((d : ℚ) - 1 / 6)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 4)) 1 1
        (filter_subset _ _) (filter_subset _ _) hdisj hU1_card hU2_card
        (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith))
        (one_div_le_one_div_of_le hd_gt (by linarith))
        (fun x hx => hinv_base x (mem_filter.mp hx).1) hf2 hf3
      rw [hU_card] at htier
      have hcast : ((1 : ℕ) : ℚ) * (1 / ((d : ℚ) - 1 / 6)) + ((1 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 1 - 1 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 4)) =
          1 / ((d : ℚ) - 1 / 6) + 1 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 4) := by
        rw [show d - 1 - 1 = d - 2 by omega]; push_cast; ring
      linarith
    · -- Symmetric: j = m!
      have hjeq : j = ⟨m, by omega⟩ := Fin.ext hjm
      let U₁ := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val = 2)
      let U₂ := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val = 1)
      have hU1_card : U₁.card ≤ 1 := by
        have hsub : U₁ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({2} : Finset ℕ)) := by
          intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, h2⟩
          exact mem_filter.mpr ⟨hxU, hxA, hr, mem_singleton.mpr h2⟩
        exact (card_le_card hsub).trans ((hcount_ru j {2}).trans (by simp))
      have hU2_card : U₂.card ≤ 1 := by
        have hsub : U₂ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({1} : Finset ℕ)) := by
          intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, h1⟩
          exact mem_filter.mpr ⟨hxU, hxA, hr, mem_singleton.mpr h1⟩
        exact (card_le_card hsub).trans ((hcount_ru j {1}).trans (by simp))
      have hdisj : Disjoint U₁ U₂ := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨_, _, ha⟩ := (mem_filter.mp h1).2
        obtain ⟨_, _, hb⟩ := (mem_filter.mp h2).2; omega
      have hf2 : ∀ x ∈ U₂, 1 / Dcut n (insert x A.1) ≤ 1 / (d : ℚ) := by
        intro x hx
        have hxU : x ∈ U := (mem_filter.mp hx).1
        obtain ⟨hxA, hr, h1⟩ := (mem_filter.mp hx).2
        obtain ⟨r, hre, hsum, _, _, _⟩ := hsp x hxU
        have hrj : r = j := ((insert x A.1).orderEmbOfFin _).injective (hre.trans hr.symm)
        subst hrj
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have hm_eq : r.succ = ⟨m + 1, by omega⟩ := Fin.ext (by simp [hjeq])
        have h2 : (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val = 2 := by rw [← hm_eq]; omega
        have h0nn := psiEnd_nonneg (hvS.1 ⟨0, by omega⟩)
        have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        have hge2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by omega
        exact one_div_le_one_div_of_le hd_q (by linarith [psiEnd_ge_sixth hge2])
      have hf3 : ∀ x ∈ U \ (U₁ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 4) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot := (mem_sdiff.mp hx).2
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, hsum, _, hgt, _⟩ := hsp x hxU
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have hrne : r ≠ j := by
          rintro rfl
          have hp1 := hvS.1 r.castSucc; have hp2 := hvS.1 r.succ
          have hcases : (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val = 2 ∨
              (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val = 1 := by omega
          rcases hcases with h2 | h1
          · exact hnot (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, hre, h2⟩))
          · exact hnot (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, hre, h1⟩))
        have hrl : r.val < j.val := by have := r.isLt; have : r.val ≠ j.val := fun h => hrne (Fin.ext h); omega
        have heq := hgt j hrl
        have hm_eq : j.succ = ⟨m + 1, by omega⟩ := Fin.ext (by simp [hjeq])
        rw [hm_eq] at heq
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have h0nn := psiEnd_nonneg (hvS.1 ⟨0, by omega⟩)
        have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS ⟨m + 1, by omega⟩).trans hnm
        have hge3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by omega
        exact one_div_le_one_div_of_le (by positivity)
          (by linarith [psiEnd_ge_five_twelfths hge3 hle10])
      have htier := sum_three_tier_le U U₁ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / ((d : ℚ) - 1 / 6)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 4)) 1 1
        (filter_subset _ _) (filter_subset _ _) hdisj hU1_card hU2_card
        (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith))
        (one_div_le_one_div_of_le hd_gt (by linarith))
        (fun x hx => hinv_base x (mem_filter.mp hx).1) hf2 hf3
      rw [hU_card] at htier
      have hcast : ((1 : ℕ) : ℚ) * (1 / ((d : ℚ) - 1 / 6)) + ((1 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 1 - 1 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 4)) =
          1 / ((d : ℚ) - 1 / 6) + 1 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 4) := by
        rw [show d - 1 - 1 = d - 2 by omega]; push_cast; ring
      linarith
  · -- Subcase 4b: j is interior (0 < j < m), and some endpoint e ∈ {0, m} has t e ≥ 2 (so t e = 2, otherwise 4a!)
    -- Wait: if t e = 3, that's actually covered by Case 3 (two 3s: e and j)!
    -- Even better: just pick e ∈ {0, m} with t e ≥ 2; at most 1 split destroys s_e ≥ 2 (value u=1 for e=0, or u=t m - 1 for e=m),
    -- and at most 2 splits touch j (since t j = 3)! So |U₂| ≤ 3!
    have hj_int : 0 < j.val ∧ j.val < m := by have := j.isLt; push Not at hj_end; omega
    let U2j := U.filter (fun x => ∃ (hx : x ∉ A.1),
      (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x)
    rcases hend with he0 | hem
    · let U2e := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS ⟨0, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val ∈ ({1} : Finset ℕ))
      let U₂ := U2e ∪ U2j
      have hU2_card : U₂.card ≤ 3 := by
        calc U₂.card ≤ U2e.card + U2j.card := card_union_le _ _
          _ ≤ 1 + ((t j).val - 1) := add_le_add ((hcount_ru ⟨0, by omega⟩ {1}).trans (by simp)) (hcount_r j)
          _ = 3 := by omega
      have hD_any : ∀ x ∈ U, (d : ℚ) ≤ Dcut n (insert x A.1) := by
        intro x hx
        have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
        obtain ⟨r, _, _, hlt, hgt, _⟩ := hsp x hx
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        by_cases hrj : r = j
        · have h0lt : 0 < r.val := by rw [hrj]; exact hj_int.1
          have heq := hlt ⟨0, by omega⟩ h0lt
          have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
          have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
          have hmnn := psiEnd_nonneg (hvS.1 ⟨m + 1, by omega⟩)
          have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
              psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
          have h02 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val; omega
          linarith [psiEnd_ge_sixth h02]
        · rcases lt_or_gt_of_ne (fun h => hrj (Fin.ext h.symm)) with h1 | h1
          · have heq := hlt j h1
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.castSucc; dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.castSucc).trans hnm
            linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.castSucc).val) hle10]
          · have heq := hgt j h1
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.succ; dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.succ).trans hnm
            linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.succ).val) hle10]
      have hf3 : ∀ x ∈ U \ (∅ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 6) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot : x ∉ U₂ := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, _, hlt, hgt, _⟩ := hsp x hxU
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have h02 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by
          by_cases hr0 : r.val = 0
          · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
            have hne1 : (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val ≠ 1 := fun h1 =>
              hnot (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, hr_eq ▸ hre, mem_singleton.mpr h1⟩))
            have hp := hvS.1 ⟨0, by omega⟩; omega
          · have heq := hlt ⟨0, by omega⟩ (by dsimp; omega)
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val; omega
        have hrj : r ≠ j := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, h ▸ hre⟩))
        let kj : Fin (m + 2) := if j.val < r.val then j.castSucc else j.succ
        have hkj_ne0 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ kj := by
          intro h; have hv := congrArg Fin.val h; dsimp [kj] at hv
          split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
        have hkj3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          dsimp [kj]; split_ifs with h1
          · rw [hlt j h1]; exact hj3
          · rw [hgt j (by have : r.val ≠ j.val := fun h => hrj (Fin.ext h); omega)]; exact hj3
        have hb := Dcut_ge_two_blocks hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin ⟨0, by omega⟩ kj hkj_ne0; dsimp only at hb
        have hle2 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS kj).trans hnm
        have hp1 : (1 / 6 : ℚ) ≤ if (⟨0, by omega⟩ : Fin (m + 2)).val = 0 ∨ (⟨0, by omega⟩ : Fin (m + 2)).val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by
          simp only [Or.inl, ↓reduceIte]; exact psiEnd_ge_sixth h02
        have hp2 : (1 / 6 : ℚ) ≤ if kj.val = 0 ∨ kj.val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS kj).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          split_ifs
          · exact (psiInt_ge_sixth hkj3 hle2).trans (psiEnd_ge_psiInt (by omega))
          · exact psiInt_ge_sixth hkj3 hle2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have htier := sum_three_tier_le U ∅ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / (d : ℚ)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 6)) 0 3
        (empty_subset _) (union_subset (filter_subset _ _) (filter_subset _ _)) (disjoint_empty_left _)
        le_rfl hU2_card (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith)) le_rfl
        (by simp) (fun x hx => one_div_le_one_div_of_le hd_q (hD_any x (union_subset (filter_subset _ _) (filter_subset _ _) hx))) hf3
      rw [hU_card] at htier
      have hcast : ((0 : ℕ) : ℚ) * (1 / (d : ℚ)) + ((3 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 0 - 3 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 6)) =
          3 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) := by
        rw [show d - 0 - 3 = d - 3 by omega]; push_cast; ring
      linarith
    · -- Symmetric: t m ≥ 2 and interior j has t j = 3!
      let U2e := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS ⟨m, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS (⟨m, by omega⟩ : Fin (m + 1)).castSucc).val ∈ ({(t ⟨m, by omega⟩).val - 1} : Finset ℕ))
      let U₂ := U2e ∪ U2j
      have hU2_card : U₂.card ≤ 3 := by
        calc U₂.card ≤ U2e.card + U2j.card := card_union_le _ _
          _ ≤ 1 + ((t j).val - 1) := add_le_add ((hcount_ru ⟨m, by omega⟩ {(t ⟨m, by omega⟩).val - 1}).trans (by simp)) (hcount_r j)
          _ = 3 := by omega
      have hD_any : ∀ x ∈ U, (d : ℚ) ≤ Dcut n (insert x A.1) := by
        intro x hx
        have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
        obtain ⟨r, _, _, hlt, hgt, _⟩ := hsp x hx
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        by_cases hrj : r = j
        · have hrm : r.val < m := by rw [hrj]; exact hj_int.2
          have heq := hgt ⟨m, by omega⟩ hrm
          have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
          have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
          have h0nn := psiEnd_nonneg (hvS.1 ⟨0, by omega⟩)
          have hsnn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
              psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
          have hm2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val; omega
          linarith [psiEnd_ge_sixth hm2]
        · rcases lt_or_gt_of_ne (fun h => hrj (Fin.ext h.symm)) with h1 | h1
          · have heq := hlt j h1
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.castSucc; dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.castSucc).trans hnm
            linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.castSucc).val) hle10]
          · have heq := hgt j h1
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.succ; dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.succ).trans hnm
            linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.succ).val) hle10]
      have hf3 : ∀ x ∈ U \ (∅ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 6) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot : x ∉ U₂ := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, hsum, hlt, hgt, _⟩ := hsp x hxU
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have hm2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by
          by_cases hrm : r.val = m
          · have hr_eq : r = ⟨m, by omega⟩ := Fin.ext hrm
            have hne1 : (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).castSucc).val ≠ (t ⟨m, by omega⟩).val - 1 := fun h1 =>
              hnot (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, hr_eq ▸ hre, mem_singleton.mpr h1⟩))
            rw [hr_eq] at hsum
            have hp : 0 < (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val := hvS.1 ⟨m + 1, by omega⟩
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val; omega
          · have heq := hgt ⟨m, by omega⟩ (by dsimp; have := r.isLt; omega)
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val; omega
        have hrj : r ≠ j := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, h ▸ hre⟩))
        let kj : Fin (m + 2) := if j.val < r.val then j.castSucc else j.succ
        have hkj_nem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ≠ kj := by
          intro h; have hv := congrArg Fin.val h; dsimp [kj] at hv
          split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
        have hkj3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          dsimp [kj]; split_ifs with h1
          · rw [hlt j h1]; exact hj3
          · rw [hgt j (by have : r.val ≠ j.val := fun h => hrj (Fin.ext h); omega)]; exact hj3
        have hb := Dcut_ge_two_blocks hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin ⟨m + 1, by omega⟩ kj hkj_nem; dsimp only at hb
        have hle2 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS kj).trans hnm
        have hp1 : (1 / 6 : ℚ) ≤ if (⟨m + 1, by omega⟩ : Fin (m + 2)).val = 0 ∨ (⟨m + 1, by omega⟩ : Fin (m + 2)).val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by
          simp only [Or.inr, ↓reduceIte]; exact psiEnd_ge_sixth hm2
        have hp2 : (1 / 6 : ℚ) ≤ if kj.val = 0 ∨ kj.val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS kj).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          split_ifs
          · exact (psiInt_ge_sixth hkj3 hle2).trans (psiEnd_ge_psiInt (by omega))
          · exact psiInt_ge_sixth hkj3 hle2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have htier := sum_three_tier_le U ∅ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / (d : ℚ)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 6)) 0 3
        (empty_subset _) (union_subset (filter_subset _ _) (filter_subset _ _)) (disjoint_empty_left _)
        le_rfl hU2_card (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith)) le_rfl
        (by simp) (fun x hx => one_div_le_one_div_of_le hd_q (hD_any x (union_subset (filter_subset _ _) (filter_subset _ _) hx))) hf3
      rw [hU_card] at htier
      have hcast : ((0 : ℕ) : ℚ) * (1 / (d : ℚ)) + ((3 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 0 - 3 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 6)) =
          3 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) := by
        rw [show d - 0 - 3 = d - 3 by omega]; push_cast; ring
      linarith

lemma Tclean_Lv_bound (n m : ℕ)
    (hcase : (n = 21 ∧ m = 14) ∨ (n = 32 ∧ m = 22))
    (A : CutSet n m) (hA : isTclean n m A) :
    let d := n - (m + 1)
    LC n m A ≤ (4 / (d : ℚ) + ((d - 4 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6)) * vC n m A := by
  intro d
  classical
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hm : 2 ≤ m := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hnm : n - (m + 1) ≤ 10 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hd_pos : 0 < d := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hDmin : (5 * ((m + 1 : ℕ) : ℚ) - 2 * (n : ℚ) + 2) / 6 = (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
  let lvMax : ℚ := 4 / (d : ℚ) + ((d - 4 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6)
  change LC n m A ≤ lvMax * vC n m A
  unfold LC
  rw [mul_comm lvMax]
  apply mul_le_mul_of_nonneg_left _ (vC_pos n m hn A).le
  set U : Finset (Fin (n - 1)) := (univ : Finset (Fin (n - 1))) \ A.1
  have hU_card : U.card = d := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.2]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hd_gt : (0 : ℚ) < (d : ℚ) - 1 / 6 := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [d]
  have hinv_base : ∀ x ∈ U, 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) - 1 / 6) := by
    intro x hx
    have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
    have hD := Dcut_ge_Dmin n (m + 1) hn (insert x A.1) (by rw [card_insert_of_notMem hxA, A.2])
    rw [hDmin] at hD
    exact one_div_le_one_div_of_le hd_gt hD
  set t := ofCuts n m A.1 A.2
  have hcond : (2 ≤ (t ⟨0, by omega⟩).val ∧ 2 ≤ (t ⟨m, by omega⟩).val) ∨
      (∃ i : Fin (m + 1), 4 ≤ (t i).val) ∨
      (∃ i j : Fin (m + 1), i ≠ j ∧ 3 ≤ (t i).val ∧ 3 ≤ (t j).val) ∨
      ((2 ≤ (t ⟨0, by omega⟩).val ∨ 2 ≤ (t ⟨m, by omega⟩).val) ∧ ∃ i : Fin (m + 1), 3 ≤ (t i).val) := hA
  -- For every x ∈ U, choose its split rank r(x) and left piece u(x) via split_block_structure!
  have hsp : ∀ x (hx : x ∈ U), ∃ r : Fin (m + 1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem (mem_sdiff.mp hx).2, A.2]
      let s := ofCuts n (m + 1) S hS
      S.orderEmbOfFin hS r = x ∧
      (t r).val = (s r.castSucc).val + (s r.succ).val ∧
      (∀ j : Fin (m + 1), j.val < r.val → (s j.castSucc).val = (t j).val) ∧
      (∀ j : Fin (m + 1), r.val < j.val → (s j.succ).val = (t j).val) ∧
      x.val + 1 = bdVec n m A.1 A.2 r.castSucc + (s r.castSucc).val :=
    fun x hx => split_block_structure hn A x (mem_sdiff.mp hx).2
  -- Helper: count of x ∈ U splitting a fixed block j with s(j.castSucc) in a given set W ⊆ ℕ is ≤ W.card!
  have hcount_ru : ∀ (j : Fin (m + 1)) (W : Finset ℕ),
      (U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ W)).card ≤ W.card := by
    intro j W
    let F := U.filter (fun x => ∃ (hx : x ∉ A.1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
      S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ W)
    let g : Fin (n - 1) → ℕ := fun x =>
      if hx : x ∉ A.1 then
        (ofCuts n (m + 1) (insert x A.1) (by rw [card_insert_of_notMem hx, A.2]) j.castSucc).val
      else 0
    apply Finset.card_le_card_of_injOn g
    · intro x hx
      obtain ⟨hxA, _, hmem⟩ := (mem_filter.mp hx).2
      dsimp [g]; rw [dif_pos hxA]; exact hmem
    · intro x₁ hx₁ x₂ hx₂ hg
      have hx₁U : x₁ ∈ U := (mem_filter.mp hx₁).1
      have hx₂U : x₂ ∈ U := (mem_filter.mp hx₂).1
      obtain ⟨hx₁A, hr₁, _⟩ := (mem_filter.mp hx₁).2
      obtain ⟨hx₂A, hr₂, _⟩ := (mem_filter.mp hx₂).2
      dsimp [g] at hg; rw [dif_pos hx₁A, dif_pos hx₂A] at hg
      obtain ⟨r₁, h1e, _, _, _, h1x⟩ := hsp x₁ hx₁U
      obtain ⟨r₂, h2e, _, _, _, h2x⟩ := hsp x₂ hx₂U
      have hr1_eq : r₁ = j := ((insert x₁ A.1).orderEmbOfFin _).injective (h1e.trans hr₁.symm)
      have hr2_eq : r₂ = j := ((insert x₂ A.1).orderEmbOfFin _).injective (h2e.trans hr₂.symm)
      subst hr1_eq; subst hr2_eq
      apply Fin.ext; omega
  -- Also for any fixed block j, count of ALL x ∈ U splitting block j is ≤ (t j).val - 1!
  have hcount_r : ∀ (j : Fin (m + 1)),
      (U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x)).card ≤
        (t j).val - 1 := by
    intro j
    have hsub : U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x) ⊆
        U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧
          (ofCuts n (m + 1) S hS j.castSucc).val ∈ (Finset.Ico 1 (t j).val)) := by
      intro x hx
      have hxU : x ∈ U := (mem_filter.mp hx).1
      obtain ⟨hxA, hr⟩ := (mem_filter.mp hx).2
      obtain ⟨r, hre, hsum, _, _, _⟩ := hsp x hxU
      have hrj : r = j := ((insert x A.1).orderEmbOfFin _).injective (hre.trans hr.symm)
      subst hrj
      have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) (by rw [card_insert_of_notMem hxA, A.2])
      have hp1 := hvS.1 r.castSucc; have hp2 := hvS.1 r.succ
      exact mem_filter.mpr ⟨hxU, hxA, hr, Finset.mem_Ico.mpr ⟨hp1, by omega⟩⟩
    calc _ ≤ (U.filter (fun x => ∃ (hx : x ∉ A.1), _)).card := card_le_card hsub
      _ ≤ (Finset.Ico 1 (t j).val).card := hcount_ru j (Finset.Ico 1 (t j).val)
      _ = (t j).val - 1 := Nat.card_Ico 1 (t j).val
  -- Now handle the 4 cases of Tclean via sum_three_tier_le!
  have hlv1_le : 2 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv2_le : 1 / ((d : ℚ) - 1 / 6) + 2 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 7 / 30) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv4a_le : 1 / ((d : ℚ) - 1 / 6) + 1 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 4) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  have hlv4b_le : 3 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) ≤ lvMax := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvMax, d]
  -- Case split: first handle Case 2 (∃ i, 4 ≤ t i), then Case 1, Case 3, Case 4!
  by_cases hC2 : ∃ j : Fin (m + 1), 4 ≤ (t j).val
  · obtain ⟨j, hj4⟩ := hC2
    -- U₁ = {x splits j into (2, 2)} (card ≤ 1), U₂ = {x splits j with max(u, t j - u) = 3} (card ≤ 2)
    let U₁ := U.filter (fun x => ∃ (hx : x ∉ A.1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
      S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val = 2 ∧
      (ofCuts n (m + 1) S hS j.succ).val = 2)
    let U₂ := U.filter (fun x => ∃ (hx : x ∉ A.1),
      let S := insert x A.1
      let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
      S.orderEmbOfFin hS j = x ∧
      ((ofCuts n (m + 1) S hS j.castSucc).val = (t j).val - 3 ∨
       (ofCuts n (m + 1) S hS j.castSucc).val = 3) ∧
      ¬ ((ofCuts n (m + 1) S hS j.castSucc).val = 2 ∧ (ofCuts n (m + 1) S hS j.succ).val = 2))
    have hU1_card : U₁.card ≤ 1 := by
      have hsub : U₁ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({2} : Finset ℕ)) := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, h2, _⟩
        exact mem_filter.mpr ⟨hxU, hxA, hr, mem_singleton.mpr h2⟩
      exact (card_le_card hsub).trans ((hcount_ru j {2}).trans (by simp))
    have hU2_card : U₂.card ≤ 2 := by
      have hsub : U₂ ⊆ U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS j = x ∧ (ofCuts n (m + 1) S hS j.castSucc).val ∈ ({(t j).val - 3, 3} : Finset ℕ)) := by
        intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, hr, hor, _⟩
        exact mem_filter.mpr ⟨hxU, hxA, hr, by simp [hor]⟩
      exact (card_le_card hsub).trans ((hcount_ru j {(t j).val - 3, 3}).trans (Finset.card_le_two))
    have hdisj : Disjoint U₁ U₂ := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨hx1, hr1, ha, hb⟩ := (mem_filter.mp h1).2
      obtain ⟨hx2, hr2, _, hnot⟩ := (mem_filter.mp h2).2
      exact hnot ⟨ha, hb⟩
    have hf2 : ∀ x ∈ U₂, 1 / Dcut n (insert x A.1) ≤ 1 / (d : ℚ) := by
      intro x hx
      have hxU : x ∈ U := (mem_filter.mp hx).1
      obtain ⟨hxA, hr, hor, _⟩ := (mem_filter.mp hx).2
      obtain ⟨r, hre, hsum, _, _, _⟩ := hsp x hxU
      have hrj : r = j := ((insert x A.1).orderEmbOfFin _).injective (hre.trans hr.symm)
      subst hrj
      have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
      have hD : (d : ℚ) ≤ Dcut n (insert x A.1) := by
        rcases hor with h1 | h1
        · have h3 : (ofCuts n (m + 1) (insert x A.1) hS r.succ).val = 3 := by omega
          have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin r.succ
          dsimp only at hb
          have hle10 : (ofCuts n (m + 1) (insert x A.1) hS r.succ).val ≤ 10 :=
            (ofCuts_part_le n (m + 1) hn (insert x A.1) hS r.succ).trans hnm
          linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS r.succ).val) hle10]
        · have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin r.castSucc
          dsimp only at hb
          have hle10 : (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val ≤ 10 :=
            (ofCuts_part_le n (m + 1) hn (insert x A.1) hS r.castSucc).trans hnm
          linarith [psiInt_ge_sixth (by omega : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val) hle10]
      exact one_div_le_one_div_of_le hd_q hD
    have hf3 : ∀ x ∈ U \ (U₁ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 7 / 30) := by
      intro x hx
      have hxU : x ∈ U := (mem_sdiff.mp hx).1
      have hnot12 : x ∉ U₁ ∪ U₂ := (mem_sdiff.mp hx).2
      have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
      obtain ⟨r, hre, hsum, hlt, hgt, _⟩ := hsp x hxU
      have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
      have hD : (d : ℚ) + 7 / 30 ≤ Dcut n (insert x A.1) := by
        by_cases hrj : r = j
        · subst hrj
          have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
          have hp1 := hvS.1 r.castSucc; have hp2 := hvS.1 r.succ
          set u1 := (ofCuts n (m + 1) (insert x A.1) hS r.castSucc).val
          set u2 := (ofCuts n (m + 1) (insert x A.1) hS r.succ).val
          have hnot22 : ¬ (u1 = 2 ∧ u2 = 2) := fun h =>
            hnot12 (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, hre, h.1, h.2⟩))
          have hnot3 : ¬ (u1 = (t r).val - 3 ∨ u1 = 3) := fun h =>
            hnot12 (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, hre, h, hnot22⟩))
          -- Since u1 + u2 = t r >= 4, u1 != 3, u2 != 3 (since u1 != t r - 3), and not (2, 2):
          -- Either u1 >= 4 or u2 >= 4!
          have h4 : 4 ≤ u1 ∨ 4 ≤ u2 := by omega
          rcases h4 with h4 | h4
          · have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin r.castSucc
            dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS r.castSucc).trans hnm
            linarith [psiInt_ge_two_fifths h4 hle10]
          · have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin r.succ
            dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS r.succ).trans hnm
            linarith [psiInt_ge_two_fifths h4 hle10]
        · -- r ≠ j: block j survives untouched with size ≥ 4!
          rcases lt_or_gt_of_ne (fun h => hrj (Fin.ext h.symm)) with hjl | hjg
          · have heq := hlt j hjl
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.castSucc
            dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.castSucc).trans hnm
            linarith [psiInt_ge_two_fifths (by omega : 4 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.castSucc).val) hle10]
          · have heq := hgt j hjg
            have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin j.succ
            dsimp only at hb
            have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS j.succ).trans hnm
            linarith [psiInt_ge_two_fifths (by omega : 4 ≤ (ofCuts n (m + 1) (insert x A.1) hS j.succ).val) hle10]
      exact one_div_le_one_div_of_le (by positivity) hD
    have htier := sum_three_tier_le U U₁ U₂ (fun x => 1 / Dcut n (insert x A.1))
      (1 / ((d : ℚ) - 1 / 6)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 7 / 30)) 1 2
      (filter_subset _ _) (filter_subset _ _) hdisj hU1_card hU2_card (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
      (one_div_le_one_div_of_le hd_q (by linarith))
      (one_div_le_one_div_of_le hd_gt (by linarith))
      (fun x hx => hinv_base x (mem_filter.mp hx).1) hf2 hf3
    rw [hU_card] at htier
    have hcast : ((1 : ℕ) : ℚ) * (1 / ((d : ℚ) - 1 / 6)) + ((2 : ℕ) : ℚ) * (1 / (d : ℚ)) +
        ((d - 1 - 2 : ℕ) : ℚ) * (1 / ((d : ℚ) + 7 / 30)) =
        1 / ((d : ℚ) - 1 / 6) + 2 / (d : ℚ) + ((d - 3 : ℕ) : ℚ) / ((d : ℚ) + 7 / 30) := by
      rw [show d - 1 - 2 = d - 3 by omega]; push_cast; ring
    linarith
  · -- ¬ (∃ j, 4 ≤ t j), so ∀ j, t j ≤ 3!
    have hle3 : ∀ j : Fin (m + 1), (t j).val ≤ 3 := by
      intro j; by_contra h; exact hC2 ⟨j, by omega⟩
    rcases hcond with ⟨ht0, htm⟩ | hC2' | ⟨i, j, hij, hi3, hj3⟩ | ⟨hend, ⟨j, hj3⟩⟩
    · -- Case 1: t 0 ≥ 2 ∧ t m ≥ 2!
      let U₂ := U.filter (fun x => ∃ (hx : x ∉ A.1),
        let S := insert x A.1
        let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
        (S.orderEmbOfFin hS ⟨0, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS ⟨0, by omega⟩).val = 1) ∨
        (S.orderEmbOfFin hS ⟨m, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS ⟨m, by omega⟩).val = (t ⟨m, by omega⟩).val - 1))
      have hU2_card : U₂.card ≤ 2 := by
        let U2a := U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS ⟨0, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val ∈ ({1} : Finset ℕ))
        let U2b := U.filter (fun x => ∃ (hx : x ∉ A.1),
          let S := insert x A.1
          let hS : S.card = m + 1 := by rw [card_insert_of_notMem hx, A.2]
          S.orderEmbOfFin hS ⟨m, by omega⟩ = x ∧ (ofCuts n (m + 1) S hS (⟨m, by omega⟩ : Fin (m + 1)).castSucc).val ∈ ({(t ⟨m, by omega⟩).val - 1} : Finset ℕ))
        have hsub : U₂ ⊆ U2a ∪ U2b := by
          intro x hx; rcases mem_filter.mp hx with ⟨hxU, hxA, h1 | h2⟩
          · exact mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, h1.1, mem_singleton.mpr h1.2⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, h2.1, mem_singleton.mpr h2.2⟩)
        calc U₂.card ≤ (U2a ∪ U2b).card := card_le_card hsub
          _ ≤ U2a.card + U2b.card := card_union_le _ _
          _ ≤ 1 + 1 := add_le_add ((hcount_ru ⟨0, by omega⟩ {1}).trans (by simp))
              ((hcount_ru ⟨m, by omega⟩ {(t ⟨m, by omega⟩).val - 1}).trans (by simp))
          _ = 2 := rfl
      have hD_any : ∀ x ∈ U, (d : ℚ) ≤ Dcut n (insert x A.1) := by
        intro x hx
        have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
        obtain ⟨r, _, _, hlt, hgt, _⟩ := hsp x hx
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have h0nn := psiEnd_nonneg (hvS.1 ⟨0, by omega⟩)
        have hmnn := psiEnd_nonneg (hvS.1 ⟨m + 1, by omega⟩)
        have hsum_nn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        by_cases hr0 : r.val = 0
        · have hrm : r.val < m := by omega
          have heq := hgt ⟨m, by omega⟩ hrm
          have hm2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val; omega
          linarith [psiEnd_ge_sixth hm2]
        · have heq := hlt ⟨0, by omega⟩ (by dsimp; omega)
          have h02 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val; omega
          linarith [psiEnd_ge_sixth h02]
      have hf3 : ∀ x ∈ U \ (∅ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 6) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot : x ∉ U₂ := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, hsum, hlt, hgt, _⟩ := hsp x hxU
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        have hvS := ofCuts_valid n (m + 1) hn (insert x A.1) hS
        have h02 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val := by
          by_cases hr0 : r.val = 0
          · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
            have hne1 : (ofCuts n (m + 1) (insert x A.1) hS ⟨0, by omega⟩).val ≠ 1 := fun h1 =>
              hnot (mem_filter.mpr ⟨hxU, hxA, Or.inl ⟨hr_eq ▸ hre, h1⟩⟩)
            have hp := hvS.1 ⟨0, by omega⟩; omega
          · have heq := hlt ⟨0, by omega⟩ (by dsimp; omega)
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨0, by omega⟩ : Fin (m + 1)).castSucc).val; omega
        have hm2 : 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS ⟨m + 1, by omega⟩).val := by
          by_cases hrm : r.val = m
          · have hr_eq : r = ⟨m, by omega⟩ := Fin.ext hrm
            have hne : (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).castSucc).val ≠ (t ⟨m, by omega⟩).val - 1 := fun h1 =>
              hnot (mem_filter.mpr ⟨hxU, hxA, Or.inr ⟨hr_eq ▸ hre, h1⟩⟩)
            rw [hr_eq] at hsum
            have hp : 0 < (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val := hvS.1 ⟨m + 1, by omega⟩
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val
            omega
          · have heq := hgt ⟨m, by omega⟩ (by dsimp; have := r.isLt; omega)
            change 2 ≤ (ofCuts n (m + 1) (insert x A.1) hS (⟨m, by omega⟩ : Fin (m + 1)).succ).val; omega
        have hsup := Dcut_ge_d_add_extra hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin; dsimp only at hsup
        have hsum_nn : 0 ≤ ∑ q ∈ (univ : Finset (Fin (m + 2))).filter (fun q => 0 < q.val ∧ q.val < m + 1),
            psiInt (ofCuts n (m + 1) (insert x A.1) hS q).val := sum_nonneg fun q _ => psiInt_nonneg (hvS.1 q)
        have hD : (d : ℚ) + 1 / 6 ≤ Dcut n (insert x A.1) := by
          linarith [psiEnd_ge_sixth h02, psiEnd_ge_sixth hm2]
        exact one_div_le_one_div_of_le (by positivity) hD
      have htier := sum_three_tier_le U ∅ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / (d : ℚ)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 6)) 0 2
        (empty_subset _) (filter_subset _ _) (disjoint_empty_left _) le_rfl hU2_card
        (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith)) le_rfl
        (by simp) (fun x hx => one_div_le_one_div_of_le hd_q (hD_any x (mem_filter.mp hx).1)) hf3
      rw [hU_card] at htier
      have hcast : ((0 : ℕ) : ℚ) * (1 / (d : ℚ)) + ((2 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 0 - 2 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 6)) =
          2 / (d : ℚ) + ((d - 2 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6) := by
        rw [show d - 0 - 2 = d - 2 by omega]; push_cast; ring
      linarith
    · exact absurd hC2' hC2
    · -- Case 3: i ≠ j, t i = 3, t j = 3!
      have hi_eq : (t i).val = 3 := le_antisymm (hle3 i) hi3
      have hj_eq : (t j).val = 3 := le_antisymm (hle3 j) hj3
      let U2i := U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) i = x)
      let U2j := U.filter (fun x => ∃ (hx : x ∉ A.1),
        (insert x A.1).orderEmbOfFin (by rw [card_insert_of_notMem hx, A.2]) j = x)
      let U₂ := U2i ∪ U2j
      have hU2_card : U₂.card ≤ 4 := by
        calc U₂.card ≤ U2i.card + U2j.card := card_union_le _ _
          _ ≤ ((t i).val - 1) + ((t j).val - 1) := add_le_add (hcount_r i) (hcount_r j)
          _ = 4 := by omega
      have hD_any : ∀ x ∈ U, (d : ℚ) ≤ Dcut n (insert x A.1) := by
        intro x hx
        have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
        obtain ⟨r, _, _, hlt, hgt, _⟩ := hsp x hx
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        -- Either r ≠ i or r ≠ j; pick the surviving block k ∈ {i, j}!
        have hsurv : ∃ k : Fin (m + 2), 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS k).val := by
          by_cases hri : r = i
          · rcases lt_or_gt_of_ne (fun h => hij (hri.symm.trans (Fin.ext h.symm))) with h1 | h1
            · exact ⟨j.castSucc, by rw [hlt j h1]; exact hj3⟩
            · exact ⟨j.succ, by rw [hgt j h1]; exact hj3⟩
          · rcases lt_or_gt_of_ne (fun h => hri (Fin.ext h.symm)) with h1 | h1
            · exact ⟨i.castSucc, by rw [hlt i h1]; exact hi3⟩
            · exact ⟨i.succ, by rw [hgt i h1]; exact hi3⟩
        obtain ⟨k, hk3⟩ := hsurv
        have hb := Dcut_ge_one_block hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin k; dsimp only at hb
        have hle10 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS k).trans hnm
        linarith [psiInt_ge_sixth hk3 hle10]
      have hf3 : ∀ x ∈ U \ (∅ ∪ U₂), 1 / Dcut n (insert x A.1) ≤ 1 / ((d : ℚ) + 1 / 6) := by
        intro x hx
        have hxU : x ∈ U := (mem_sdiff.mp hx).1
        have hnot : x ∉ U₂ := fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)
        have hxA : x ∉ A.1 := (mem_sdiff.mp hxU).2
        obtain ⟨r, hre, _, hlt, hgt, _⟩ := hsp x hxU
        have hri : r ≠ i := fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hxU, hxA, h ▸ hre⟩))
        have hrj : r ≠ j := fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hxU, hxA, h ▸ hre⟩))
        have hS : (insert x A.1).card = m + 1 := by rw [card_insert_of_notMem hxA, A.2]
        let ki : Fin (m + 2) := if i.val < r.val then i.castSucc else i.succ
        let kj : Fin (m + 2) := if j.val < r.val then j.castSucc else j.succ
        have hki_ne : ki ≠ kj := by
          intro heq; have hv := congrArg Fin.val heq
          dsimp [ki, kj] at hv
          split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;>
            · apply hij; apply Fin.ext; omega
        have hki3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS ki).val := by
          dsimp [ki]; split_ifs with h1
          · rw [hlt i h1]; exact hi3
          · rw [hgt i (by have : r.val ≠ i.val := fun h => hri (Fin.ext h); omega)]; exact hi3
        have hkj3 : 3 ≤ (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          dsimp [kj]; split_ifs with h1
          · rw [hlt j h1]; exact hj3
          · rw [hgt j (by have : r.val ≠ j.val := fun h => hrj (Fin.ext h); omega)]; exact hj3
        have hb := Dcut_ge_two_blocks hn (by omega) hnm ⟨insert x A.1, hS⟩ d hDmin ki kj hki_ne; dsimp only at hb
        have hle1 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS ki).trans hnm
        have hle2 := (ofCuts_part_le n (m + 1) hn (insert x A.1) hS kj).trans hnm
        have hp1 : (1 / 6 : ℚ) ≤ if ki.val = 0 ∨ ki.val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS ki).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS ki).val := by
          split_ifs
          · exact (psiInt_ge_sixth hki3 hle1).trans (psiEnd_ge_psiInt (by omega))
          · exact psiInt_ge_sixth hki3 hle1
        have hp2 : (1 / 6 : ℚ) ≤ if kj.val = 0 ∨ kj.val = m + 1 then
            psiEnd (ofCuts n (m + 1) (insert x A.1) hS kj).val else psiInt (ofCuts n (m + 1) (insert x A.1) hS kj).val := by
          split_ifs
          · exact (psiInt_ge_sixth hkj3 hle2).trans (psiEnd_ge_psiInt (by omega))
          · exact psiInt_ge_sixth hkj3 hle2
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have htier := sum_three_tier_le U ∅ U₂ (fun x => 1 / Dcut n (insert x A.1))
        (1 / (d : ℚ)) (1 / (d : ℚ)) (1 / ((d : ℚ) + 1 / 6)) 0 4
        (empty_subset _) (union_subset (filter_subset _ _) (filter_subset _ _)) (disjoint_empty_left _)
        le_rfl hU2_card (by rw [hU_card]; rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
        (one_div_le_one_div_of_le hd_q (by linarith)) le_rfl
        (by simp) (fun x hx => one_div_le_one_div_of_le hd_q (hD_any x (union_subset (filter_subset _ _) (filter_subset _ _) hx))) hf3
      rw [hU_card] at htier
      have hcast : ((0 : ℕ) : ℚ) * (1 / (d : ℚ)) + ((4 : ℕ) : ℚ) * (1 / (d : ℚ)) +
          ((d - 0 - 4 : ℕ) : ℚ) * (1 / ((d : ℚ) + 1 / 6)) = lvMax := by
        rw [show d - 0 - 4 = d - 4 by omega]; unfold lvMax; push_cast; ring
      linarith
    · exact Tclean_Lv_case4 n m hcase A hle3 hend j hj3
lemma Tclean_v_lower (n m : ℕ)
    (hcase : (n = 21 ∧ m = 14) ∨ (n = 32 ∧ m = 22)) :
    let d := n - (m + 1)
    let Tclean := (univ : Finset (CutSet n m)).filter (isTclean n m)
    (((m + 1).factorial * Nat.stirlingSecond n (m + 1) : ℕ) : ℚ) -
      (((Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2)) * (n.factorial / 2 ^ d) : ℕ) : ℚ) -
      (((m - 1) * Nat.choose (m - 2) (d - 2) * (n.factorial / (6 * 2 ^ (d - 2))) : ℕ) : ℚ) ≤
      ∑ A ∈ Tclean, vC n m A := by
  intro d Tclean
  have hn : 0 < n := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hm : 2 ≤ m := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  -- Step 4: Lower bound ∑ A ∈ Tclean, vC A via the two tiny complement classes!
  let Tc1 : Finset (CutSet n m) :=
    univ.filter (fun A =>
      let t := ofCuts n m A.1 A.2
      (∀ i, (t i).val ≤ 2) ∧ ¬ (2 ≤ (t ⟨0, by omega⟩).val ∧ 2 ≤ (t ⟨m, by omega⟩).val))
  let Tc2 : Finset (CutSet n m) :=
    univ.filter (fun A =>
      let t := ofCuts n m A.1 A.2
      (t ⟨0, by omega⟩).val = 1 ∧ (t ⟨m, by omega⟩).val = 1 ∧
      ∃ j : Fin (m + 1), (t j).val = 3 ∧ ∀ i, i ≠ j → (t i).val ≤ 2)
  have hcomp_cover : (univ : Finset (CutSet n m)) \ Tclean ⊆ Tc1 ∪ Tc2 := by
    intro A hA
    have hnot : A ∉ Tclean := (mem_sdiff.mp hA).2
    simp only [Tclean, isTclean, mem_filter, mem_univ, true_and, not_or, not_exists, not_and, not_le] at hnot
    rcases hnot with ⟨hnot1, hnot2, hnot3, hnot4⟩
    by_cases hall2 : ∀ i : Fin (m + 1), (ofCuts n m A.1 A.2 i).val ≤ 2
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hall2, fun h => absurd h.2 (not_le.mpr (hnot1 h.1))⟩)
    · push Not at hall2
      obtain ⟨j, hj3⟩ := hall2
      have hv := ofCuts_valid n m hn A.1 A.2
      have hj_eq : (ofCuts n m A.1 A.2 j).val = 3 := by have := hnot2 j; omega
      have h0_1 : (ofCuts n m A.1 A.2 ⟨0, by omega⟩).val = 1 := by
        have hp := hv.1 ⟨0, by omega⟩
        by_contra h; exact absurd hj3 (not_le.mpr (hnot4 (Or.inl (by omega)) j))
      have hm_1 : (ofCuts n m A.1 A.2 ⟨m, by omega⟩).val = 1 := by
        have hp := hv.1 ⟨m, by omega⟩
        by_contra h; exact absurd hj3 (not_le.mpr (hnot4 (Or.inr (by omega)) j))
      have hrest : ∀ i, i ≠ j → (ofCuts n m A.1 A.2 i).val ≤ 2 := by
        intro i hij
        have hlt := hnot3 j i hij.symm hj3
        omega
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h0_1, hm_1, j, hj_eq, hrest⟩)
  have hTc1_sum : ∑ A ∈ Tc1, vC n m A ≤
      (((Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2)) * (n.factorial / 2 ^ d) : ℕ) : ℚ) := by
    have hTc1_w : ∀ A ∈ Tc1, vC n m A = ((n.factorial / 2 ^ d : ℕ) : ℚ) := by
      intro A hA
      have hp := (mem_filter.mp hA).2; dsimp only at hp
      have hv := ofCuts_valid n m hn A.1 A.2
      have hpf := (prod_factorial_le_two (ofCuts n m A.1 A.2) hv hp.1).2
      unfold vC shapeW; rw [if_pos (And.intro hv.1 hv.2), hpf]
    let target := (powersetCard d (univ : Finset (Fin (m + 1)))).filter
      (fun U => ¬ ((⟨0, by omega⟩ : Fin (m + 1)) ∈ U ∧ (⟨m, by omega⟩ : Fin (m + 1)) ∈ U))
    have hcard_t : target.card = Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2) := by
      let both := (powersetCard d (univ : Finset (Fin (m + 1)))).filter
        (fun U => (⟨0, by omega⟩ : Fin (m + 1)) ∈ U ∧ (⟨m, by omega⟩ : Fin (m + 1)) ∈ U)
      have hdisj_bt : Disjoint both target := by
        rw [Finset.disjoint_left]; intro U h1 h2
        exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hunion_bt : both ∪ target = powersetCard d (univ : Finset (Fin (m + 1))) := by
        ext U; simp only [both, target, mem_union, mem_filter]
        tauto
      have hadd : both.card + target.card = (powersetCard d (univ : Finset (Fin (m + 1)))).card := by
        rw [← card_union_of_disjoint hdisj_bt, hunion_bt]
      have hboth_card : both.card = Nat.choose (m - 1) (d - 2) := by
        let inner : Finset (Fin (m + 1)) :=
          ((univ : Finset (Fin (m + 1))).erase ⟨0, by omega⟩).erase ⟨m, by omega⟩
        have hinner_card : inner.card = m - 1 := by
          have hne : (⟨m, by omega⟩ : Fin (m + 1)) ∈ (univ : Finset (Fin (m + 1))).erase ⟨0, by omega⟩ :=
            mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩
          rw [card_erase_of_mem hne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
        have hbij : both = (powersetCard (d - 2) inner).image
            (fun V => insert ⟨0, by omega⟩ (insert ⟨m, by omega⟩ V)) := by
          ext U; simp only [both, mem_filter, mem_powersetCard, subset_univ, true_and, mem_image]
          constructor
          · rintro ⟨hUc, h0U, hmU⟩
            let V := (U.erase ⟨0, by omega⟩).erase ⟨m, by omega⟩
            refine ⟨V, ⟨?_, ?_⟩, ?_⟩
            · intro z hz
              rcases mem_erase.mp hz with ⟨hzm, hz1⟩
              rcases mem_erase.mp hz1 with ⟨hz0, _⟩
              exact mem_erase.mpr ⟨hzm, mem_erase.mpr ⟨hz0, mem_univ _⟩⟩
            · have hm_in : (⟨m, by omega⟩ : Fin (m + 1)) ∈ U.erase ⟨0, by omega⟩ :=
                mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, hmU⟩
              rw [card_erase_of_mem hm_in, card_erase_of_mem h0U, hUc]; omega
            · ext z; simp only [V, mem_insert, mem_erase]
              constructor
              · rintro (rfl | rfl | ⟨_, _, hzU⟩)
                · exact h0U
                · exact hmU
                · exact hzU
              · intro hzU
                by_cases h0 : z = ⟨0, by omega⟩
                · exact Or.inl h0
                · by_cases hm' : z = ⟨m, by omega⟩
                  · exact Or.inr (Or.inl hm')
                  · exact Or.inr (Or.inr ⟨hm', h0, hzU⟩)
          · rintro ⟨V, ⟨hVsub, hVc⟩, rfl⟩
            have h0nV : (⟨0, by omega⟩ : Fin (m + 1)) ∉ V := fun h => (mem_erase.mp (mem_erase.mp (hVsub h)).2).1 rfl
            have hmnV : (⟨m, by omega⟩ : Fin (m + 1)) ∉ V := fun h => (mem_erase.mp (hVsub h)).1 rfl
            have h0nem : (⟨0, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            refine ⟨?_, mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
            rw [card_insert_of_notMem (by rw [mem_insert]; push Not; exact ⟨h0nem, h0nV⟩), card_insert_of_notMem hmnV, hVc]
            rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        rw [hbij, card_image_of_injOn]
        · rw [card_powersetCard, hinner_card]
        · intro V₁ hV₁ V₂ hV₂ heq
          have hsub1 := (mem_powersetCard.mp hV₁).1
          have hsub2 := (mem_powersetCard.mp hV₂).1
          ext z
          dsimp only at heq
          have hmem : z ∈ insert (⟨0, by omega⟩ : Fin (m + 1)) (insert ⟨m, by omega⟩ V₁) ↔
              z ∈ insert (⟨0, by omega⟩ : Fin (m + 1)) (insert ⟨m, by omega⟩ V₂) := by rw [heq]
          simp only [mem_insert] at hmem
          constructor
          · intro hz1
            have h0 := (mem_erase.mp (mem_erase.mp (hsub1 hz1)).2).1
            have hm' := (mem_erase.mp (hsub1 hz1)).1
            rcases hmem.mp (Or.inr (Or.inr hz1)) with h | h | h
            · exact absurd h h0
            · exact absurd h hm'
            · exact h
          · intro hz2
            have h0 := (mem_erase.mp (mem_erase.mp (hsub2 hz2)).2).1
            have hm' := (mem_erase.mp (hsub2 hz2)).1
            rcases hmem.mpr (Or.inr (Or.inr hz2)) with h | h | h
            · exact absurd h h0
            · exact absurd h hm'
            · exact h
      have htot : (powersetCard d (univ : Finset (Fin (m + 1)))).card = Nat.choose (m + 1) d := by
        rw [card_powersetCard, card_univ, Fintype.card_fin]
      omega
    have hTc1_card : Tc1.card ≤ target.card := by
      let code : CutSet n m → Finset (Fin (m + 1)) := fun A =>
        (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 2)
      apply Finset.card_le_card_of_injOn code
      · intro A hA
        have hp := (mem_filter.mp hA).2; dsimp only at hp
        have hv := ofCuts_valid n m hn A.1 A.2
        have hpf := (prod_factorial_le_two (ofCuts n m A.1 A.2) hv hp.1).1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hpf⟩, ?_⟩
        rintro ⟨h0, hm'⟩
        simp only [code, mem_filter, mem_univ, true_and] at h0 hm'
        exact hp.2 ⟨by omega, by omega⟩
      · intro A₁ hA₁ A₂ hA₂ hcode
        have hp1 := (mem_filter.mp hA₁).2; dsimp only at hp1
        have hp2 := (mem_filter.mp hA₂).2; dsimp only at hp2
        have hv1 := ofCuts_valid n m hn A₁.1 A₁.2
        have hv2 := ofCuts_valid n m hn A₂.1 A₂.2
        apply Subtype.ext; apply ofCuts_injective n m hn A₁.2 A₂.2
        funext i; apply Fin.ext
        have hmem : i ∈ code A₁ ↔ i ∈ code A₂ := by rw [hcode]
        simp only [code, mem_filter, mem_univ, true_and] at hmem
        have h1a := hv1.1 i; have h1b := hp1.1 i; have h2a := hv2.1 i; have h2b := hp2.1 i
        by_cases h2 : (ofCuts n m A₁.1 A₁.2 i).val = 2
        · rw [h2, hmem.mp h2]
        · have h2' : (ofCuts n m A₂.1 A₂.2 i).val ≠ 2 := fun h => h2 (hmem.mpr h)
          omega
    calc ∑ A ∈ Tc1, vC n m A
        = (Tc1.card : ℚ) * ((n.factorial / 2 ^ d : ℕ) : ℚ) := by rw [sum_congr rfl hTc1_w]; simp
      _ ≤ (target.card : ℚ) * ((n.factorial / 2 ^ d : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hTc1_card) (Nat.cast_nonneg _)
      _ = (((Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2)) * (n.factorial / 2 ^ d) : ℕ) : ℚ) := by
          rw [hcard_t]; push_cast; rfl
  have hTc2_sum : ∑ A ∈ Tc2, vC n m A ≤
      (((m - 1) * Nat.choose (m - 2) (d - 2) * (n.factorial / (6 * 2 ^ (d - 2))) : ℕ) : ℚ) := by
    have hTc2_w : ∀ A ∈ Tc2, vC n m A = ((n.factorial / (6 * 2 ^ (d - 2)) : ℕ) : ℚ) := by
      intro A hA
      have hp := (mem_filter.mp hA).2; dsimp only at hp
      obtain ⟨_, _, j, hj3, hrest⟩ := hp
      have hv := ofCuts_valid n m hn A.1 A.2
      have hpf := (prod_factorial_one_three (ofCuts n m A.1 A.2) hv j hj3 hrest).2
      unfold vC shapeW; rw [if_pos (And.intro hv.1 hv.2), hpf]
    let inner : Finset (Fin (m + 1)) :=
      ((univ : Finset (Fin (m + 1))).erase ⟨0, by omega⟩).erase ⟨m, by omega⟩
    have hinner_card : inner.card = m - 1 := by
      have hne : (⟨m, by omega⟩ : Fin (m + 1)) ∈ (univ : Finset (Fin (m + 1))).erase ⟨0, by omega⟩ :=
        mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, mem_univ _⟩
      rw [card_erase_of_mem hne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
    let target := inner.biUnion (fun j => (powersetCard (d - 2) (inner.erase j)).image (fun U => (j, U)))
    have hcard_t : target.card ≤ (m - 1) * Nat.choose (m - 2) (d - 2) := by
      calc target.card ≤ ∑ j ∈ inner, ((powersetCard (d - 2) (inner.erase j)).image (fun U => (j, U))).card :=
            card_biUnion_le
        _ ≤ ∑ j ∈ inner, (powersetCard (d - 2) (inner.erase j)).card :=
            sum_le_sum fun j _ => card_image_le
        _ = ∑ _j ∈ inner, Nat.choose (m - 2) (d - 2) := by
            apply sum_congr rfl; intro j hj
            rw [card_powersetCard, card_erase_of_mem hj, hinner_card, show m - 1 - 1 = m - 2 by omega]
        _ = (m - 1) * Nat.choose (m - 2) (d - 2) := by rw [sum_const, hinner_card, smul_eq_mul]
    -- Inject Tc2 into target via (unique position of 3, set of positions of 2)!
    let pos3 (A : CutSet n m) : Fin (m + 1) :=
      if h : ((univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 3)).Nonempty
      then ((univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 3)).min' h
      else ⟨0, by omega⟩
    let code (A : CutSet n m) : Fin (m + 1) × Finset (Fin (m + 1)) :=
      (pos3 A, (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 2))
    have hTc2_card : Tc2.card ≤ target.card := by
      apply Finset.card_le_card_of_injOn code
      · intro A hA
        have hp := (mem_filter.mp hA).2; dsimp only at hp
        obtain ⟨h0, hm1, j, hj3, hrest⟩ := hp
        have hfilt3 : (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 3) = {j} := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro hi3; by_contra hij; have := hrest i hij; omega
          · rintro rfl; exact hj3
        have hp3 : pos3 A = j := by
          dsimp [pos3]; rw [hfilt3, dif_pos (singleton_nonempty j)]; exact min'_singleton j
        have hj_in : j ∈ inner := by
          refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
          · intro h; rw [h] at hj3; omega
          · intro h; rw [h] at hj3; omega
        have hv := ofCuts_valid n m hn A.1 A.2
        have hpf := (prod_factorial_one_three (ofCuts n m A.1 A.2) hv j hj3 hrest).1
        let U2 := (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A.1 A.2 i).val = 2)
        have hU2_eq : U2 = ((univ : Finset (Fin (m + 1))).erase j).filter (fun i => (ofCuts n m A.1 A.2 i).val = 2) := by
          ext i; simp only [U2, mem_filter, mem_univ, true_and, mem_erase]
          constructor
          · intro hi2; exact ⟨⟨by rintro rfl; omega, trivial⟩, hi2⟩
          · rintro ⟨_, hi2⟩; exact hi2
        have hU2_sub : U2 ⊆ inner.erase j := by
          intro i hi
          have hi2 : (ofCuts n m A.1 A.2 i).val = 2 := (mem_filter.mp hi).2
          refine mem_erase.mpr ⟨by rintro rfl; omega, mem_erase.mpr ⟨by rintro rfl; omega,
            mem_erase.mpr ⟨by rintro rfl; omega, mem_univ _⟩⟩⟩
        refine mem_biUnion.mpr ⟨j, hj_in, mem_image.mpr ⟨U2, mem_powersetCard.mpr ⟨hU2_sub, ?_⟩, ?_⟩⟩
        · rw [hU2_eq]; exact hpf
        · dsimp [code]; rw [hp3]
      · intro A₁ hA₁ A₂ hA₂ hcode
        have h1 := (mem_filter.mp hA₁).2; dsimp only at h1
        have h2 := (mem_filter.mp hA₂).2; dsimp only at h2
        obtain ⟨_, _, j₁, hj₁, hrest₁⟩ := h1
        obtain ⟨_, _, j₂, hj₂, hrest₂⟩ := h2
        have hp3_1 : pos3 A₁ = j₁ := by
          have hf : (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A₁.1 A₁.2 i).val = 3) = {j₁} := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => by by_contra hne; have := hrest₁ i hne; omega, fun h => h ▸ hj₁⟩
          dsimp [pos3]; rw [hf, dif_pos (singleton_nonempty j₁)]; exact min'_singleton j₁
        have hp3_2 : pos3 A₂ = j₂ := by
          have hf : (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A₂.1 A₂.2 i).val = 3) = {j₂} := by
            ext i; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => by by_contra hne; have := hrest₂ i hne; omega, fun h => h ▸ hj₂⟩
          dsimp [pos3]; rw [hf, dif_pos (singleton_nonempty j₂)]; exact min'_singleton j₂
        have hj_eq : j₁ = j₂ := by
          have hfst := congrArg Prod.fst hcode; dsimp [code] at hfst; rw [hp3_1, hp3_2] at hfst; exact hfst
        have hU_eq : (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A₁.1 A₁.2 i).val = 2) =
            (univ : Finset (Fin (m + 1))).filter (fun i => (ofCuts n m A₂.1 A₂.2 i).val = 2) :=
          congrArg Prod.snd hcode
        subst hj_eq
        have hv1 := ofCuts_valid n m hn A₁.1 A₁.2
        have hv2 := ofCuts_valid n m hn A₂.1 A₂.2
        apply Subtype.ext; apply ofCuts_injective n m hn A₁.2 A₂.2
        funext i; apply Fin.ext
        by_cases hij : i = j₁
        · subst hij; rw [hj₁, hj₂]
        · have hmem : (ofCuts n m A₁.1 A₁.2 i).val = 2 ↔ (ofCuts n m A₂.1 A₂.2 i).val = 2 := by
            have := Finset.ext_iff.mp hU_eq i
            simpa only [mem_filter, mem_univ, true_and] using this
          have h1a := hv1.1 i; have h1b := hrest₁ i hij
          have h2a := hv2.1 i; have h2b := hrest₂ i hij
          by_cases he : (ofCuts n m A₁.1 A₁.2 i).val = 2
          · rw [he, hmem.mp he]
          · have he' : (ofCuts n m A₂.1 A₂.2 i).val ≠ 2 := fun h => he (hmem.mpr h)
            omega
    calc ∑ A ∈ Tc2, vC n m A
        = (Tc2.card : ℚ) * ((n.factorial / (6 * 2 ^ (d - 2)) : ℕ) : ℚ) := by rw [sum_congr rfl hTc2_w]; simp
      _ ≤ (((m - 1) * Nat.choose (m - 2) (d - 2) : ℕ) : ℚ) * ((n.factorial / (6 * 2 ^ (d - 2)) : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hTc2_card.trans hcard_t) (Nat.cast_nonneg _)
      _ = (((m - 1) * Nat.choose (m - 2) (d - 2) * (n.factorial / (6 * 2 ^ (d - 2))) : ℕ) : ℚ) := by
          push_cast; rfl
  have hsum_all := sum_vC_eq n m hn
  have hsplit : ∑ A : CutSet n m, vC n m A = (∑ A ∈ Tclean, vC n m A) + ∑ A ∈ univ \ Tclean, vC n m A := by
    have hu : Tclean ∪ (univ \ Tclean) = univ := union_sdiff_of_subset (subset_univ _)
    rw [← sum_union disjoint_sdiff, hu]
  have hcomp_le : ∑ A ∈ univ \ Tclean, vC n m A ≤ (∑ A ∈ Tc1, vC n m A) + ∑ A ∈ Tc2, vC n m A := by
    calc ∑ A ∈ univ \ Tclean, vC n m A
        ≤ ∑ A ∈ Tc1 ∪ Tc2, vC n m A :=
          sum_le_sum_of_subset_of_nonneg hcomp_cover fun A _ _ => (vC_pos n m hn A).le
      _ ≤ (∑ A ∈ Tc1, vC n m A) + ∑ A ∈ Tc2, vC n m A := by
          have hui := sum_union_inter (s₁ := Tc1) (s₂ := Tc2) (f := vC n m)
          have hnn : 0 ≤ ∑ A ∈ Tc1 ∩ Tc2, vC n m A := sum_nonneg fun A _ => (vC_pos n m hn A).le
          linarith
  linarith

lemma exists_mu_cut (n m : ℕ) (μ₀ : ℚ)
    (hcase : (n = 21 ∧ m = 14 ∧ μ₀ = 1011 / 1000) ∨ (n = 32 ∧ m = 22 ∧ μ₀ = 1003 / 1000)) :
    ∃ μ : ℚ, 1 ≤ μ ∧ μ ≤ μ₀ ∧
      ∑ A : CutSet n m, min (vC n m A) (μ * LC n m A) = ∑ A : CutSet n m, LC n m A := by
  have hcase2 : (n = 21 ∧ m = 14) ∨ (n = 32 ∧ m = 22) := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  have hn : 0 < n := by rcases hcase2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hμ₀1 : 1 ≤ μ₀ := by rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  let d : ℕ := n - (m + 1)
  have hLC_pos : ∀ A : CutSet n m, 0 < LC n m A := by
    intro A
    unfold LC
    apply mul_pos (vC_pos n m hn A)
    apply sum_pos (fun x _ => one_div_pos.mpr (Dcut_pos n (insert_nonempty x A.1)))
    rw [← card_pos, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.2]
    rcases hcase2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  apply exists_mu_piecewise_linear (vC n m) (LC n m) μ₀ hμ₀1 hLC_pos
  let Tclean := (univ : Finset (CutSet n m)).filter (isTclean n m)
  let lvMax : ℚ := 4 / (d : ℚ) + ((d - 4 : ℕ) : ℚ) / ((d : ℚ) + 1 / 6)
  have hTclean_Lv : ∀ A ∈ Tclean, LC n m A ≤ lvMax * vC n m A :=
    fun A hA => Tclean_Lv_bound n m hcase2 A (mem_filter.mp hA).2
  have hdef_ub := Sbad_deficit_bound n m hcase2
  dsimp only at hdef_ub
  have hTclean_v_lb := Tclean_v_lower n m hcase2
  dsimp only at hTclean_v_lb
  -- Step 5: Combine deficit_ub <= gain_lb on Tclean!
  have hLC_lb : ∀ A : CutSet n m, ((2 * (d : ℚ)) / ((m + 1 : ℕ) : ℚ)) * vC n m A ≤ LC n m A := by
    intro A
    unfold LC
    have hcard_cA : ((univ : Finset (Fin (n - 1))) \ A.1).card = d := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, A.2]; omega
    have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
    have hsum_lb : (2 * (d : ℚ)) / ((m + 1 : ℕ) : ℚ) ≤
        ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / Dcut n (insert x A.1)) := by
      calc (2 * (d : ℚ)) / ((m + 1 : ℕ) : ℚ)
          = ∑ _x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / (((m + 1 : ℕ) : ℚ) / 2)) := by
              rw [sum_const, hcard_cA, nsmul_eq_mul]; field_simp [hm1_pos.ne']
        _ ≤ ∑ x ∈ (univ : Finset (Fin (n - 1))) \ A.1, (1 / Dcut n (insert x A.1)) := by
              apply sum_le_sum; intro x hx
              have hxA : x ∉ A.1 := (mem_sdiff.mp hx).2
              have hDmax := Dcut_le_Dmax n (m + 1) (insert x A.1) (by rw [card_insert_of_notMem hxA, A.2])
              exact one_div_le_one_div_of_le (Dcut_pos n (insert_nonempty x A.1)) hDmax
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hsum_lb (vC_pos n m hn A).le
  -- Gain per v(A) on Tclean:
  -- min(v A, μ₀ * L A) - L A = min(v A - L A, (μ₀ - 1) * L A) >= gcoef * v A!
  let gcoef : ℚ := min (1 - lvMax) ((μ₀ - 1) * (2 * (d : ℚ) / ((m + 1 : ℕ) : ℚ)))
  have hgcoef_nn : 0 ≤ gcoef := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num [gcoef, lvMax, d]
  have hgain_Tclean : gcoef * (∑ A ∈ Tclean, vC n m A) ≤
      ∑ A ∈ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A) := by
    rw [mul_sum]
    apply sum_le_sum; intro A hA
    have hLv := hTclean_Lv A hA
    have hLb := hLC_lb A
    have hmin_sub : min (vC n m A) (μ₀ * LC n m A) - LC n m A =
        min (vC n m A - LC n m A) ((μ₀ - 1) * LC n m A) := by
      rw [← min_sub_sub_right]; congr 1; ring
    rw [hmin_sub, le_min_iff]
    constructor
    · have h1 : gcoef ≤ 1 - lvMax := min_le_left _ _
      have h2 : gcoef * vC n m A ≤ (1 - lvMax) * vC n m A :=
        mul_le_mul_of_nonneg_right h1 (vC_pos n m hn A).le
      linarith
    · have h1 : gcoef ≤ (μ₀ - 1) * (2 * (d : ℚ) / ((m + 1 : ℕ) : ℚ)) := min_le_right _ _
      have h2 : gcoef * vC n m A ≤ (μ₀ - 1) * ((2 * (d : ℚ) / ((m + 1 : ℕ) : ℚ)) * vC n m A) := by
        calc gcoef * vC n m A ≤ ((μ₀ - 1) * (2 * (d : ℚ) / ((m + 1 : ℕ) : ℚ))) * vC n m A :=
              mul_le_mul_of_nonneg_right h1 (vC_pos n m hn A).le
          _ = _ := by ring
      have h3 : (μ₀ - 1) * ((2 * (d : ℚ) / ((m + 1 : ℕ) : ℚ)) * vC n m A) ≤ (μ₀ - 1) * LC n m A :=
        mul_le_mul_of_nonneg_left hLb (by linarith)
      linarith
  -- Total balance:
  have htotal_split : (∑ A : CutSet n m, min (vC n m A) (μ₀ * LC n m A)) - (∑ A : CutSet n m, LC n m A) ≥
      (∑ A ∈ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A)) -
      (∑ A : CutSet n m, max (LC n m A - vC n m A) 0) := by
    rw [← sum_sub_distrib]
    have hsplit : (∑ A : CutSet n m, (min (vC n m A) (μ₀ * LC n m A) - LC n m A)) =
        (∑ A ∈ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A)) +
        (∑ A ∈ univ \ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A)) := by
      have hu : Tclean ∪ (univ \ Tclean) = univ := union_sdiff_of_subset (subset_univ _)
      rw [← sum_union disjoint_sdiff, hu]
    rw [hsplit]
    have hneg_ge : -(∑ A : CutSet n m, max (LC n m A - vC n m A) 0) ≤
        ∑ A ∈ univ \ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A) := by
      have hsub : ∑ A ∈ univ \ Tclean, max (LC n m A - vC n m A) 0 ≤
          ∑ A : CutSet n m, max (LC n m A - vC n m A) 0 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun A _ _ => le_max_right _ _
      have hpt : ∀ A ∈ univ \ Tclean, -max (LC n m A - vC n m A) 0 ≤
          min (vC n m A) (μ₀ * LC n m A) - LC n m A := by
        intro A _
        have h1 : LC n m A ≤ μ₀ * LC n m A := by nlinarith [hLC_pos A]
        by_cases hLv : LC n m A ≤ vC n m A
        · rw [max_eq_right (sub_nonpos.mpr hLv), neg_zero]
          exact sub_nonneg.mpr (le_min hLv h1)
        · push Not at hLv
          rw [max_eq_left (sub_nonneg.mpr hLv.le), min_eq_left (by linarith)]
          linarith
      have hs := sum_le_sum hpt
      rw [sum_neg_distrib] at hs
      linarith
    linarith
  -- Final pure numerical verification for (21, 14) and (32, 22)!
  have hnum : ((Nat.choose m (d - 1) * (n.factorial / 2 ^ (d - 1)) : ℕ) : ℚ) / (6 * (d : ℚ)) ≤
      gcoef * ((((m + 1).factorial * Nat.stirlingSecond n (m + 1) : ℕ) : ℚ) -
        (((Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2)) * (n.factorial / 2 ^ d) : ℕ) : ℚ) -
        (((m - 1) * Nat.choose (m - 2) (d - 2) * (n.factorial / (6 * 2 ^ (d - 2))) : ℕ) : ℚ)) := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hst21 : Nat.stirlingSecond 21 15 = (stirlingRow 21)[15]?.getD 0 := (stirlingRow_getElem? 21 15).symm
      have hst21_val : Nat.stirlingSecond 21 15 = 13087462580 := by rw [hst21]; decide
      rw [hst21_val]
      norm_num [gcoef, lvMax, d, Nat.factorial, Nat.choose]
    · have hst32 : Nat.stirlingSecond 32 23 = (stirlingRow 32)[23]?.getD 0 := (stirlingRow_getElem? 32 23).symm
      have hst32_val : Nat.stirlingSecond 32 23 = 158213946062591640 := by rw [hst32]; decide
      rw [hst32_val]
      norm_num [gcoef, lvMax, d, Nat.factorial, Nat.choose]
  have hgain_lb : gcoef * ((((m + 1).factorial * Nat.stirlingSecond n (m + 1) : ℕ) : ℚ) -
        (((Nat.choose (m + 1) d - Nat.choose (m - 1) (d - 2)) * (n.factorial / 2 ^ d) : ℕ) : ℚ) -
        (((m - 1) * Nat.choose (m - 2) (d - 2) * (n.factorial / (6 * 2 ^ (d - 2))) : ℕ) : ℚ)) ≤
      ∑ A ∈ Tclean, (min (vC n m A) (μ₀ * LC n m A) - LC n m A) :=
    (mul_le_mul_of_nonneg_left hTclean_v_lb hgcoef_nn).trans hgain_Tclean
  linarith

-- Lift a cut-set solution back to the exact H1 statement on `Fin (m + 1) → Fin (n + 1)`!
open scoped Classical in
lemma lift_to_H1 (n m : ℕ) (hn : 0 < n)
    (hsol : ∃ μ : ℚ, 1 ≤ μ ∧ ∃ qC : CutSet n m → ℚ,
      (∀ (S : CutSet n (m + 1)) (A : CutSet n m), A.1 ⊆ S.1 → qC A ≤ 1 + mC n m qC S) ∧
      (∀ A : CutSet n m, ∑ S : CutSet n (m + 1), cC n m S A * (1 + mC n m qC S - qC A) =
        min (vC n m A) (μ * LC n m A))) :
    let k := m + 1
    let a (s : Fin k → Fin (n + 1)) : ℚ :=
      ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
        n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
    let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
      ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
        n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
    let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
      0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
        ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
    let w := b
    let v := a
    let E := fun t s => joins s t
    let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
      (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
    let L t := ∑ s, c s t
    let mfn (q : (Fin k → Fin (n + 1)) → ℚ) s := (∑ t, c s t * q t) / w s
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + mfn q s) ∧
      ∀ t, ∑ s, c s t * (1 + mfn q s - q t) = min (v t) (μ * L t) := by
  intro k a b joins w v E c L mfn
  obtain ⟨μ, hμ1, qC, hq_edge, hq_bal⟩ := hsol
  -- Notice a = shapeW n k, b = shapeW n (k + 1), joins = shapeJoins n k!
  have ha_eq : a = shapeW n (m + 1) := rfl
  have hb_eq : b = shapeW n (m + 2) := rfl
  have hE_eq : ∀ s t, E s t ↔ shapeJoins n (m + 1) t s := fun _ _ => Iff.rfl
  -- Define lifted potential q:
  let q (t : Fin (m + 1) → Fin (n + 1)) : ℚ :=
    if hv : Valid n (m + 1) t then qC ⟨toCuts n m t hv, toCuts_card n m t hv⟩ else 0
  -- Helper: sum over all t of F t (vanishing off Valid) equals sum over CutSet n m!
  have hsum_T : ∀ F : (Fin (m + 1) → Fin (n + 1)) → ℚ,
      (∀ t, ¬ Valid n (m + 1) t → F t = 0) →
      (∑ t : Fin (m + 1) → Fin (n + 1), F t) = ∑ A : CutSet n m, F (ofCuts n m A.1 A.2) := by
    intro F hF0
    let f : CutSet n m → (Fin (m + 1) → Fin (n + 1)) := fun A => ofCuts n m A.1 A.2
    have hfinj : Function.Injective f := fun A B h => Subtype.ext (ofCuts_injective n m hn A.2 B.2 h)
    rw [← sum_image (f := F) (g := f) (fun A _ B _ h => hfinj h)]
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    by_contra hne
    have hv : Valid n (m + 1) t := by by_contra hnv; exact hne (hF0 t hnv)
    exact ht (mem_image.mpr ⟨⟨toCuts n m t hv, toCuts_card n m t hv⟩, mem_univ _, ofCuts_toCuts n m t hv⟩)
  have hsum_S : ∀ F : (Fin (m + 2) → Fin (n + 1)) → ℚ,
      (∀ s, ¬ Valid n (m + 2) s → F s = 0) →
      (∑ s : Fin (m + 2) → Fin (n + 1), F s) = ∑ S : CutSet n (m + 1), F (ofCuts n (m + 1) S.1 S.2) := by
    intro F hF0
    let f : CutSet n (m + 1) → (Fin (m + 2) → Fin (n + 1)) := fun S => ofCuts n (m + 1) S.1 S.2
    have hfinj : Function.Injective f := fun A B h => Subtype.ext (ofCuts_injective n (m + 1) hn A.2 B.2 h)
    rw [← sum_image (f := F) (g := f) (fun A _ B _ h => hfinj h)]
    symm
    apply sum_subset (subset_univ _)
    intro s _ hs
    by_contra hne
    have hv : Valid n (m + 2) s := by by_contra hnv; exact hne (hF0 s hnv)
    exact hs (mem_image.mpr ⟨⟨toCuts n (m + 1) s hv, toCuts_card n (m + 1) s hv⟩, mem_univ _, ofCuts_toCuts n (m + 1) s hv⟩)
  -- Identify q (ofCuts A) = qC A, c (ofCuts S) (ofCuts A) = cC S A, L (ofCuts A) = LC A, mfn q (ofCuts S) = mC qC S!
  have hq_ofCuts : ∀ A : CutSet n m, q (ofCuts n m A.1 A.2) = qC A := by
    intro A
    dsimp [q]; rw [dif_pos (ofCuts_valid n m hn A.1 A.2)]
    congr 1; exact Subtype.ext (toCuts_ofCuts n m hn A.1 A.2)
  have hdenom : ∀ S : CutSet n (m + 1),
      (∑ u, @ite ℚ (E (ofCuts n (m + 1) S.1 S.2) u) (Classical.propDecidable _) (v u) 0) =
      wC n m S * Dcut n S.1 := by
    intro S
    rw [hsum_T _ (fun u hnu => by
      have hne : ¬ E (ofCuts n (m + 1) S.1 S.2) u := fun h => hnu ((shapeW_pos_iff _ _ _).mp h.1)
      rw [if_neg hne])]
    have h1 : (∑ A : CutSet n m, @ite ℚ (E (ofCuts n (m + 1) S.1 S.2) (ofCuts n m A.1 A.2))
        (Classical.propDecidable _) (v (ofCuts n m A.1 A.2)) 0) =
        ∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A else 0 := by
      apply sum_congr rfl; intro A _
      have hiff : E (ofCuts n (m + 1) S.1 S.2) (ofCuts n m A.1 A.2) ↔ A.1 ⊆ S.1 :=
        shapeJoins_ofCuts_iff_subset hn A.1 S.1 A.2 S.2
      by_cases hsub : A.1 ⊆ S.1
      · rw [if_pos (hiff.mpr hsub), if_pos hsub]; rfl
      · rw [if_neg (fun h => hsub (hiff.mp h)), if_neg hsub]
    rw [h1]
    have hrow := sum_cC_row n m hn S
    unfold cC at hrow
    have hDpos := (Dcut_pos n (card_pos.mp (by omega : 0 < S.1.card))).ne'
    have h2 : ∑ A : CutSet n m, (if A.1 ⊆ S.1 then vC n m A / Dcut n S.1 else 0) =
        (∑ A : CutSet n m, if A.1 ⊆ S.1 then vC n m A else 0) / Dcut n S.1 := by
      rw [sum_div]; apply sum_congr rfl; intro A _; split_ifs <;> simp
    rw [h2, div_eq_iff hDpos] at hrow
    exact hrow
  have hc_ofCuts : ∀ (S : CutSet n (m + 1)) (A : CutSet n m),
      c (ofCuts n (m + 1) S.1 S.2) (ofCuts n m A.1 A.2) = cC n m S A := by
    intro S A
    dsimp [c]; unfold cC
    have hiff : E (ofCuts n (m + 1) S.1 S.2) (ofCuts n m A.1 A.2) ↔ A.1 ⊆ S.1 :=
      shapeJoins_ofCuts_iff_subset hn A.1 S.1 A.2 S.2
    by_cases hsub : A.1 ⊆ S.1
    · rw [if_pos (hiff.mpr hsub), if_pos hsub, hdenom S]
      have hwpos := (wC_pos n m hn S).ne'
      change (wC n m S * vC n m A) / (wC n m S * Dcut n S.1) = vC n m A / Dcut n S.1
      rw [mul_div_mul_left _ _ hwpos]
    · rw [if_neg (fun h => hsub (hiff.mp h)), if_neg hsub]
  have hm_ofCuts : ∀ S : CutSet n (m + 1), mfn q (ofCuts n (m + 1) S.1 S.2) = mC n m qC S := by
    intro S
    dsimp [mfn]; unfold mC
    congr 1
    rw [hsum_T _ (fun t hnt => by
      have hne : ¬ E (ofCuts n (m + 1) S.1 S.2) t := fun h => hnt ((shapeW_pos_iff _ _ _).mp h.1)
      simp [c, hne])]
    apply sum_congr rfl; intro A _
    rw [hc_ofCuts S A, hq_ofCuts A]
  have hL_ofCuts : ∀ A : CutSet n m, L (ofCuts n m A.1 A.2) = LC n m A := by
    intro A
    dsimp [L]
    rw [hsum_S _ (fun s hns => by
      have hne : ¬ E s (ofCuts n m A.1 A.2) := fun h => hns ((shapeW_pos_iff _ _ _).mp h.2.1)
      simp [c, hne])]
    rw [← sum_cC_col n m A]
    apply sum_congr rfl; intro S _
    exact hc_ofCuts S A
  refine ⟨μ, hμ1, q, ?_, ?_⟩
  · intro s t hEst
    have hvt : Valid n (m + 1) t := (shapeW_pos_iff _ _ _).mp hEst.1
    have hvs : Valid n (m + 2) s := (shapeW_pos_iff _ _ _).mp hEst.2.1
    let A : CutSet n m := ⟨toCuts n m t hvt, toCuts_card n m t hvt⟩
    let S : CutSet n (m + 1) := ⟨toCuts n (m + 1) s hvs, toCuts_card n (m + 1) s hvs⟩
    have ht_eq : t = ofCuts n m A.1 A.2 := (ofCuts_toCuts n m t hvt).symm
    have hs_eq : s = ofCuts n (m + 1) S.1 S.2 := (ofCuts_toCuts n (m + 1) s hvs).symm
    rw [ht_eq, hs_eq] at hEst ⊢
    rw [hq_ofCuts A, hm_ofCuts S]
    exact hq_edge S A ((shapeJoins_ofCuts_iff_subset hn A.1 S.1 A.2 S.2).mp hEst)
  · intro t
    by_cases hvt : Valid n (m + 1) t
    · let A : CutSet n m := ⟨toCuts n m t hvt, toCuts_card n m t hvt⟩
      have ht_eq : t = ofCuts n m A.1 A.2 := (ofCuts_toCuts n m t hvt).symm
      rw [ht_eq, hL_ofCuts A, hq_ofCuts A]
      rw [hsum_S _ (fun s hns => by
        have hne : ¬ E s (ofCuts n m A.1 A.2) := fun h => hns ((shapeW_pos_iff _ _ _).mp h.2.1)
        simp [c, hne])]
      have h1 : (∑ S : CutSet n (m + 1), c (ofCuts n (m + 1) S.1 S.2) (ofCuts n m A.1 A.2) *
          (1 + mfn q (ofCuts n (m + 1) S.1 S.2) - qC A)) =
          ∑ S : CutSet n (m + 1), cC n m S A * (1 + mC n m qC S - qC A) := by
        apply sum_congr rfl; intro S _
        rw [hc_ofCuts S A, hm_ofCuts S]
      rw [h1]
      exact hq_bal A
    · have hv0 : v t = 0 := by
        dsimp [v, a]; unfold Valid at hvt; rw [if_neg hvt]; rfl
      have hc0 : ∀ s, c s t = 0 := fun s => by
        have hne : ¬ E s t := fun h => hvt ((shapeW_pos_iff _ _ _).mp h.1)
        simp [c, hne]
      have hL0 : L t = 0 := by dsimp [L]; simp [hc0]
      simp [hc0, hv0, hL0]

end Mo515645H1Proof

theorem OMA.solution : OMA.R_mo_515645_R1_H2_R1.H1 := by
  intro n k hkn hst h11 hn
  rcases Mo515645H1Proof.classify_pairs n k hkn hst h11 hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Mo515645H1Proof.lift_to_H1 21 14 (by omega)
      (Mo515645H1Proof.solve_pair_of_exists_mu 21 14 (1011 / 1000) (1 / 17) (-17 / 165)
        (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (Mo515645H1Proof.exists_mu_cut 21 14 (1011 / 1000) (Or.inl ⟨rfl, rfl, rfl⟩)))
  · exact Mo515645H1Proof.lift_to_H1 32 22 (by omega)
      (Mo515645H1Proof.solve_pair_of_exists_mu 32 22 (1003 / 1000) (11 / 274) (-33 / 497)
        (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
        (Mo515645H1Proof.exists_mu_cut 32 22 (1003 / 1000) (Or.inr ⟨rfl, rfl, rfl⟩)))
