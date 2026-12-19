import OMAStatements.S_mo_476259
import Mathlib

namespace OMA.MO476259

open Polynomial

def rankProd (V : Finset ℕ) : ℤ :=
  ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ)

def f (n j : ℕ) : ℤ := ∑ V ∈ (Finset.Icc 1 n).powersetCard j, rankProd V

theorem rank_insert (a : ℕ) (V : Finset ℕ) (hV : ∀ v ∈ V, v < a) :
    rankProd (insert a V) = rankProd V * (if Even V.card then (a : ℤ) else 1) := by
  have ha : a ∉ V := fun h => lt_irrefl a (hV a h)
  have h1 : ∀ v ∈ V, (insert a V).filter (fun u => u < v) = V.filter (fun u => u < v) := by
    intro v hv
    rw [Finset.filter_insert, if_neg (not_lt.mpr (hV v hv).le)]
  have h2 : (insert a V).filter (fun u => u < a) = V := by
    rw [Finset.filter_insert, if_neg (lt_irrefl a)]
    exact Finset.filter_true_of_mem hV
  have h3 : V.filter (fun v => Even ((insert a V).filter (fun u => u < v)).card) =
      V.filter (fun v => Even (V.filter (fun u => u < v)).card) := by
    apply Finset.filter_congr
    intro v hv
    rw [h1 v hv]
  unfold rankProd
  rw [Finset.filter_insert, h2, h3]
  split_ifs with he
  · rw [Finset.prod_insert (fun h => ha (Finset.mem_of_mem_filter a h)), mul_comm]
  · rw [mul_one]

theorem f_zero_right (n : ℕ) : f n 0 = 1 := by
  simp [f, rankProd]

theorem f_zero_left (j : ℕ) : f 0 (j + 1) = 0 := by
  have h : (Finset.Icc 1 0).powersetCard (j + 1) = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simp)
  rw [f, h, Finset.sum_empty]

theorem f_succ (n j : ℕ) :
    f (n + 1) (j + 1) = f n (j + 1) + f n j * (if Even j then ((n + 1 : ℕ) : ℤ) else 1) := by
  unfold f
  have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hn : n + 1 ∉ Finset.Icc 1 n := by
    simp
  have hdisj : Disjoint ((Finset.Icc 1 n).powersetCard (j + 1))
      (((Finset.Icc 1 n).powersetCard j).image (insert (n + 1))) := by
    rw [Finset.disjoint_left]
    intro V hV hV'
    rw [Finset.mem_powersetCard] at hV
    obtain ⟨W, -, rfl⟩ := Finset.mem_image.mp hV'
    exact hn (hV.1 (Finset.mem_insert_self _ _))
  have hinj : ∀ V ∈ (Finset.Icc 1 n).powersetCard j, ∀ W ∈ (Finset.Icc 1 n).powersetCard j,
      insert (n + 1) V = insert (n + 1) W → V = W := by
    intro V hV W hW hVW
    rw [Finset.mem_powersetCard] at hV hW
    have hV' : n + 1 ∉ V := fun h => hn (hV.1 h)
    have hW' : n + 1 ∉ W := fun h => hn (hW.1 h)
    calc V = (insert (n + 1) V).erase (n + 1) := (Finset.erase_insert hV').symm
      _ = (insert (n + 1) W).erase (n + 1) := by rw [hVW]
      _ = W := Finset.erase_insert hW'
  rw [hI, Finset.powersetCard_succ_insert hn, Finset.sum_union hdisj, Finset.sum_image hinj]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro V hV
  rw [Finset.mem_powersetCard] at hV
  rw [rank_insert (n + 1) V (fun v hv => by
    have := Finset.mem_Icc.mp (hV.1 hv)
    omega), hV.2]

theorem step (G : ℕ → ℤ[X]) (m : ℕ)
    (h : G (m + 1 + 1) - 2 * G (m + 1) + (1 - ((m + 1 : ℕ) : ℤ[X]) * X) * G m = 0) (k : ℕ) :
    (G (m + 1 + 1)).coeff k =
      (G (m + 1)).coeff k + (G (m + 1)).coeff k - (G m).coeff k +
        ((m + 1 : ℕ) : ℤ) * (X * G m).coeff k := by
  have h1 : G (m + 1 + 1) =
      G (m + 1) + G (m + 1) - G m + ((m + 1 : ℕ) : ℤ[X]) * (X * G m) := by
    linear_combination h
  rw [h1, coeff_add, coeff_sub, coeff_add, coeff_natCast_mul]

theorem main' : ∀ G : ℕ → ℤ[X], G 0 = 1 → G 1 = 1 →
      (∀ n : ℕ, 1 ≤ n → G (n + 1) - 2 * G n + (1 - (n : ℤ[X]) * X) * G (n - 1) = 0) →
      ∀ n k : ℕ, (G n).coeff k = f n (2 * k) := by
  intro G h0 h1 hrec
  have P0 : ∀ k, (G 0).coeff k = f 0 (2 * k) := by
    intro k
    rw [h0, coeff_one]
    cases k with
    | zero => simp [f_zero_right]
    | succ k =>
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [e, f_zero_left]
      simp
  have P1 : ∀ k, (G 1).coeff k = f 1 (2 * k) := by
    intro k
    rw [h1, coeff_one]
    cases k with
    | zero => simp [f_zero_right]
    | succ k =>
      have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      have r := f_succ 0 (2 * k + 1)
      rw [zero_add] at r
      rw [e, r, f_zero_left (2 * k + 1), f_zero_left (2 * k)]
      simp
  have key : ∀ n, (∀ k, (G n).coeff k = f n (2 * k)) ∧
      (∀ k, (G (n + 1)).coeff k = f (n + 1) (2 * k)) := by
    intro n
    induction n with
    | zero => exact ⟨P0, P1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      intro k
      have h := hrec (m + 1) (by omega)
      rw [Nat.add_sub_cancel] at h
      rw [step G m h k]
      cases k with
      | zero =>
        rw [coeff_X_mul_zero, ih.1 0, ih.2 0]
        simp [f_zero_right]
      | succ k =>
        rw [coeff_X_mul, ih.1 k, ih.1 (k + 1), ih.2 (k + 1)]
        have e : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [e]
        have hodd : ¬ Even (2 * k + 1) := by
          rw [Nat.even_iff]
          omega
        have heven : Even (2 * k) := by
          rw [Nat.even_iff]
          omega
        have r1 := f_succ (m + 1) (2 * k + 1)
        have r2 := f_succ m (2 * k)
        have r3 := f_succ m (2 * k + 1)
        rw [if_neg hodd] at r1 r3
        rw [if_pos heven] at r2
        linear_combination r3 - r1 - r2
  intro n k
  exact (key n).1 k

end OMA.MO476259

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  intro G h0 h1 hrec n k
  exact OMA.MO476259.main' G h0 h1 hrec n k
