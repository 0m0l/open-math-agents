import FormalConjectures.ErdosProblems.«388»

/-!
Fix the separation d between the starts and the lengths k,l of the lower and upper blocks.
The lower-to-upper product ratio increases strictly with the lower start m once l < k.
H1 bounds any exact hit by 2ld. Its proof is included. H2 asks whether, for every
sufficiently large separation, all length pairs miss equality at a single computable index.
The index is the greatest m up to 2ld at which the lower product is at most the upper one.
The disjointness and length argument also appears in @dogaozden's proof of R1.H2.R1.H1.
Credit: @SaveEnergy.
-/

namespace OMA.R_Erdos388_erdos_388_R2

open Finset

def H1 : Prop :=
  ∀ m d k l : ℕ, 3 < l → l < k → k ≤ d →
    (m + 1).ascFactorial k = (m + d + 1).ascFactorial l → m < 2 * l * d

def H2 : Prop :=
  ∃ D : ℕ, ∀ d k l : ℕ, D < d → 3 < l → l < k → k ≤ d →
    let b := Nat.findGreatest (fun x => (x + 1).ascFactorial k ≤ (x + d + 1).ascFactorial l) (2 * l * d)
    (b + 1).ascFactorial k ≠ (b + d + 1).ascFactorial l

lemma block_step (m k : ℕ) :
    (m + 1).ascFactorial (k + 1) = (m + 1).ascFactorial k * (m + (k + 1)) := by
  rw [Nat.ascFactorial_succ]
  ring

lemma interval_formula (m k : ℕ) :
    ∏ i ∈ Icc 1 k, (m + i) = (m + 1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, block_step]

lemma shorter {m d k l : ℕ} (hk : 0 < k) (hkd : k ≤ d)
    (he : (m + 1).ascFactorial k = (m + d + 1).ascFactorial l) : l < k := by
  by_contra! h
  have hlt : (m + 1).ascFactorial k < (m + d + 1).ascFactorial k := by
    simp only [← interval_formula]
    apply prod_lt_prod_of_nonempty
    · intro i hi
      have := (mem_Icc.mp hi).1
      omega
    · intro i hi
      omega
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hm : (m + d + 1).ascFactorial k ≤ (m + d + 1).ascFactorial l := by
    simp only [← interval_formula]
    apply prod_le_prod_of_subset_of_one_le' (Icc_subset_Icc le_rfl h)
    intro i hi _
    have := (mem_Icc.mp hi).1
    omega
  omega

lemma compare_prefixes {m d l : ℕ} (hm : 2 * l * d ≤ m) (t : ℕ) (ht : t ≤ l) :
    l * (m + d + 1).ascFactorial t ≤ (l + t) * (m + 1).ascFactorial t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htd : (l + t) * d ≤ m := le_trans (Nat.mul_le_mul_right d (by omega : l + t ≤ 2 * l)) hm
    have hc : (l + t) * (m + d + (t + 1)) ≤ (l + (t + 1)) * (m + (t + 1)) := by nlinarith
    rw [block_step, block_step, ← Nat.mul_assoc]
    calc
      _ ≤ ((l + t) * (m + 1).ascFactorial t) * (m + d + (t + 1)) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = (m + 1).ascFactorial t * ((l + t) * (m + d + (t + 1))) := by ring
      _ ≤ (m + 1).ascFactorial t * ((l + (t + 1)) * (m + (t + 1))) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

theorem size_bound : H1 := by
  intro m d k l hl hlk hkd he
  by_contra! hm
  have hu := compare_prefixes hm l le_rfl
  have hupper : (m + d + 1).ascFactorial l ≤ 2 * (m + 1).ascFactorial l := by
    rw [show (l + l) * (m + 1).ascFactorial l = l * (2 * (m + 1).ascFactorial l) by ring] at hu
    exact Nat.le_of_mul_le_mul_left hu (by omega)
  have hlo : (m + 1).ascFactorial (l + 1) ≤ (m + 1).ascFactorial k := by
    simp only [← interval_formula]
    apply prod_le_prod_of_subset_of_one_le' (Icc_subset_Icc le_rfl hlk)
    intro i hi _
    have := (mem_Icc.mp hi).1
    omega
  have hpos := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < m + 1)) (Nat.pow_succ_le_ascFactorial (m + 1) l)
  rw [block_step] at hlo
  nlinarith

lemma shift (m k : ℕ) : (m + 1 + 1).ascFactorial k * (m + 1) = (m + 1).ascFactorial k * (m + k + 1) := by
  simpa only [Nat.succ_eq_add_one, Nat.add_right_comm m 1 k, Nat.mul_comm] using
    Nat.succ_ascFactorial (m + 1) k

lemma ratio_step (m d k l : ℕ) (hlk : l < k) :
    (m + 1).ascFactorial k * (m + 1 + d + 1).ascFactorial l < (m + 1 + 1).ascFactorial k * (m + d + 1).ascFactorial l := by
  have hc : (m + 1) * (m + d + l + 1) < (m + k + 1) * (m + d + 1) := by nlinarith
  have hpos (x t : ℕ) : 0 < (x + 1).ascFactorial t :=
    lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < x + 1)) (Nat.pow_succ_le_ascFactorial _ _)
  have hp := Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos (hpos m k) (hpos (m + d) l))
  apply Nat.lt_of_mul_lt_mul_right (a := (m + 1) * (m + d + 1))
  rw [show m + 1 + d = (m + d) + 1 by omega]
  calc
    _ = (m + 1).ascFactorial k * ((m + d + 1 + 1).ascFactorial l * (m + d + 1)) * (m + 1) := by ring
    _ = ((m + 1).ascFactorial k * (m + d + 1).ascFactorial l) * ((m + 1) * (m + d + l + 1)) := by rw [shift]; ring
    _ < ((m + 1).ascFactorial k * (m + d + 1).ascFactorial l) * ((m + k + 1) * (m + d + 1)) := hp
    _ = ((m + 1).ascFactorial k * (m + k + 1)) * (m + d + 1).ascFactorial l * (m + d + 1) := by ring
    _ = _ := by rw [← shift]; ring

lemma grows {m d k l : ℕ} (hlk : l < k) (h : (m + d + 1).ascFactorial l ≤ (m + 1).ascFactorial k) :
    (m + 1 + d + 1).ascFactorial l < (m + 1 + 1).ascFactorial k := by
  have hh := ratio_step m d k l hlk
  have hh' := Nat.mul_le_mul_right ((m + 1 + d + 1).ascFactorial l) h
  exact Nat.lt_of_mul_lt_mul_left (by nlinarith only [hh, hh'] :
    (m + d + 1).ascFactorial l * (m + 1 + d + 1).ascFactorial l < (m + d + 1).ascFactorial l * (m + 1 + 1).ascFactorial k)

lemma grows_after {a b d k l : ℕ} (hlk : l < k) (hab : a < b)
    (h : (a + d + 1).ascFactorial l ≤ (a + 1).ascFactorial k) : (b + d + 1).ascFactorial l < (b + 1).ascFactorial k := by
  induction b, hab using Nat.le_induction with
  | base => exact grows hlk h
  | succ b _ ih => exact grows hlk ih.le

theorem main : H1 → H2 → type_of% @Erdos388.erdos_388 := by
  intro hsize hex
  obtain ⟨D,hD⟩ := hex
  let B := 2 * D * D + D
  apply ((Set.finite_Iic B).prod ((Set.finite_Iic D).prod
    ((Set.finite_Iic B).prod (Set.finite_Iic D)))).subset
  rintro ⟨m,k,n,l⟩ ⟨hk,hl,hd,he⟩
  let d := n-m
  have hn : n = m + d := by dsimp [d]; omega
  have hkd : k ≤ d := by dsimp [d]; omega
  rw [interval_formula, interval_formula, hn] at he
  have hlk := shorter (by omega) hkd he
  have hm := hsize m d k l hl hlk hkd he
  have hcross : Nat.findGreatest
      (fun x => (x + 1).ascFactorial k ≤ (x + d + 1).ascFactorial l) (2 * l * d) = m := by
    refine Nat.findGreatest_eq_iff.mpr ⟨hm.le, fun _ => he.le, ?_⟩
    intro x hmx _
    exact not_le.mpr (grows_after hlk hmx he.ge)
  have hoff : d ≤ D := by
    by_contra! h
    have hh := hD d k l h hl hlk hkd
    dsimp only at hh
    rw [hcross] at hh
    exact hh he
  have hDD : 2 * l * d ≤ 2 * D * D := by gcongr; omega
  change m ≤ B ∧ k ≤ D ∧ n ≤ B ∧ l ≤ D
  dsimp [B]
  omega

end OMA.R_Erdos388_erdos_388_R2
