import OMAStatements.S_mo_350085
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Fin.Basic

open OMA.S_mo_350085

namespace OMA.P_mo_350085

open Finset

lemma bl_lin_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x y w : Fin r → ℚ) (c : ℚ) :
    bilinear G (fun p => x p + c * y p) w = bilinear G x w + c * bilinear G y w := by
  simp only [bilinear, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_lin_right {r : ℕ} (G : Fin r → Fin r → ℚ) (x y w : Fin r → ℚ) (c : ℚ) :
    bilinear G w (fun p => x p + c * y p) = bilinear G w x + c * bilinear G w y := by
  simp only [bilinear, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_smul_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x w : Fin r → ℚ) (c : ℚ) :
    bilinear G (fun p => c * x p) w = c * bilinear G x w := by
  simp only [bilinear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_neg_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x w : Fin r → ℚ) :
    bilinear G (fun p => - x p) w = - bilinear G x w := by
  simp only [bilinear, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_neg_right {r : ℕ} (G : Fin r → Fin r → ℚ) (x w : Fin r → ℚ) :
    bilinear G w (fun p => - x p) = - bilinear G w x := by
  simp only [bilinear, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_sub_left {r : ℕ} (G : Fin r → Fin r → ℚ) (x y w : Fin r → ℚ) :
    bilinear G (x - y) w = bilinear G x w - bilinear G y w := by
  simp only [bilinear, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  ring

lemma bl_sum_left {r m : ℕ} (G : Fin r → Fin r → ℚ) (c : Fin m → ℚ) (v : Fin m → Fin r → ℚ)
    (w : Fin r → ℚ) :
    bilinear G (fun p => ∑ i, c i * v i p) w = ∑ i, c i * bilinear G (v i) w := by
  simp only [bilinear, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bl_sum_right {r m : ℕ} (G : Fin r → Fin r → ℚ) (c : Fin m → ℚ) (v : Fin m → Fin r → ℚ)
    (w : Fin r → ℚ) :
    bilinear G w (fun p => ∑ i, c i * v i p) = ∑ i, c i * bilinear G w (v i) := by
  simp only [bilinear, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma bl_symm {r : ℕ} {G : Fin r → Fin r → ℚ} (hG : ∀ p q, G p q = G q p) (x y : Fin r → ℚ) :
    bilinear G x y = bilinear G y x := by
  unfold bilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [hG]
  ring

lemma bl_self_nonneg (D : AffineRootDatum) (x : Fin D.rank → ℚ) : 0 ≤ bilinear D.gram x x := by
  by_cases hx : x = 0
  · subst hx
    simp [bilinear]
  · exact le_of_lt (D.gram_pos x hx)

section P1

variable (D : AffineRootDatum)

lemma extRoot_zero : extRoot D 0 = fun p => -highestRoot D p := rfl
lemma extRoot_succ (k : Fin D.rank) : extRoot D k.succ = D.simpleRoot k := rfl
lemma kacMark_zero : kacMark D 0 = 1 := rfl
lemma kacMark_succ (k : Fin D.rank) : kacMark D k.succ = D.marks k := rfl
lemma kacCoord_zero (x : Fin D.rank → ℚ) :
    kacCoord D x 0 = 1 - bilinear D.gram x (highestRoot D) := rfl
lemma kacCoord_succ (x : Fin D.rank → ℚ) (k : Fin D.rank) :
    kacCoord D x k.succ = bilinear D.gram x (D.simpleRoot k) := rfl

lemma kc (x : Fin D.rank → ℚ) (j : Fin (D.rank + 1)) :
    kacCoord D x j = (if j = 0 then 1 else 0) + bilinear D.gram x (extRoot D j) := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [kacCoord_zero, extRoot_zero, bl_neg_right, if_pos rfl]
    ring
  · rw [kacCoord_succ, extRoot_succ, if_neg (Fin.succ_ne_zero k)]
    ring

lemma refl_apply (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) (p : Fin D.rank) :
    affineRefl D j x p = x p + (-(2 * kacCoord D x j /
      bilinear D.gram (extRoot D j) (extRoot D j))) * extRoot D j p := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · simp only [affineRefl, Fin.cases_zero, extRoot_zero, bl_neg_left, bl_neg_right, neg_neg]
    ring
  · simp only [affineRefl, Fin.cases_succ, extRoot_succ]
    ring

lemma ext_ne_zero (j : Fin (D.rank + 1)) : extRoot D j ≠ 0 := by
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [extRoot_zero]
    intro h
    apply D.highestRoot_ne_zero
    funext p
    have := congrFun h p
    simp only [Pi.zero_apply, neg_eq_zero] at this
    exact this
  · rw [extRoot_succ]
    exact D.simpleRoot_ne_zero k

lemma Bpos (j : Fin (D.rank + 1)) : 0 < bilinear D.gram (extRoot D j) (extRoot D j) :=
  D.gram_pos _ (ext_ne_zero D j)

lemma hC (j i : Fin (D.rank + 1)) :
    (D.cartan j i : ℚ) * bilinear D.gram (extRoot D j) (extRoot D j) =
      2 * bilinear D.gram (extRoot D i) (extRoot D j) := D.cartan_spec j i

lemma cartan_val (j i : Fin (D.rank + 1)) :
    (D.cartan j i : ℚ) = 2 * bilinear D.gram (extRoot D i) (extRoot D j) /
      bilinear D.gram (extRoot D j) (extRoot D j) := by
  rw [eq_div_iff (Bpos D j).ne']
  exact hC D j i

lemma hθ_left (w : Fin D.rank → ℚ) : bilinear D.gram (highestRoot D) w =
    ∑ i, (D.marks i : ℚ) * bilinear D.gram (D.simpleRoot i) w :=
  bl_sum_left D.gram (fun i => (D.marks i : ℚ)) D.simpleRoot w

lemma hθ_right (w : Fin D.rank → ℚ) : bilinear D.gram w (highestRoot D) =
    ∑ i, (D.marks i : ℚ) * bilinear D.gram w (D.simpleRoot i) :=
  bl_sum_right D.gram (fun i => (D.marks i : ℚ)) D.simpleRoot w

lemma mark_sum_zero (j : Fin (D.rank + 1)) :
    ∑ i, (kacMark D i : ℚ) * bilinear D.gram (extRoot D i) (extRoot D j) = 0 := by
  rw [Fin.sum_univ_succ]
  simp only [kacMark_zero, kacMark_succ, extRoot_zero, extRoot_succ, bl_neg_left, hθ_left]
  push_cast
  ring

lemma bary (j : Fin (D.rank + 1)) : kacCoord D (alcoveBarycenter D) j =
    1 / ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by
  have hM : (0:ℚ) < ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by positivity
  have hp : alcoveBarycenter D = fun q => ∑ i, (1 / ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ))
      * D.fundCoweight i q := by
    funext q
    simp only [alcoveBarycenter, Finset.mul_sum]
  have hk : ∀ k, bilinear D.gram (alcoveBarycenter D) (D.simpleRoot k) =
      1 / ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by
    intro k
    rw [hp, bl_sum_left]
    simp only [D.dual_pairing, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · rw [kacCoord_zero, hθ_right]
    simp only [hk]
    rw [← Finset.sum_mul]
    have hMe : ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) = 1 + ∑ i, (D.marks i : ℚ) := by
      push_cast
      ring
    rw [hMe] at hM ⊢
    field_simp
    ring
  · rw [kacCoord_succ, hk]

lemma p1_diag (j : Fin (D.rank + 1)) : D.cartan j j = 2 := by
  have h := hC D j j
  have hB := (Bpos D j).ne'
  have : (D.cartan j j : ℚ) = 2 := mul_right_cancel₀ hB h
  exact_mod_cast this

lemma p1_marks (j : Fin (D.rank + 1)) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℤ) * D.cartan j i = 0 := by
  have hB := (Bpos D j).ne'
  have h : (∑ i, (kacMark D i : ℚ) * (D.cartan j i : ℚ)) *
      bilinear D.gram (extRoot D j) (extRoot D j) = 0 := by
    rw [Finset.sum_mul]
    have : ∀ i, (kacMark D i : ℚ) * (D.cartan j i : ℚ) *
        bilinear D.gram (extRoot D j) (extRoot D j) =
        2 * ((kacMark D i : ℚ) * bilinear D.gram (extRoot D i) (extRoot D j)) := by
      intro i
      rw [mul_assoc, hC]
      ring
    simp only [this, ← Finset.mul_sum, mark_sum_zero, mul_zero]
  have h2 : (∑ i, (kacMark D i : ℚ) * (D.cartan j i : ℚ)) = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hB
  exact_mod_cast h2

lemma p1_coord (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) (i : Fin (D.rank + 1)) :
    kacCoord D (affineRefl D j x) i = kacCoord D x i - (D.cartan j i : ℚ) * kacCoord D x j := by
  rw [kc D (affineRefl D j x) i, funext (refl_apply D j x), bl_lin_left, kc D x i, cartan_val,
    bl_symm D.gram_symm (extRoot D j) (extRoot D i)]
  ring

lemma p1_invol (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    affineRefl D j (affineRefl D j x) = x := by
  funext p
  rw [refl_apply D j (affineRefl D j x) p, p1_coord D j x j, p1_diag D j, refl_apply D j x p]
  push_cast
  ring

lemma p1_sum (x : Fin D.rank → ℚ) :
    ∑ i : Fin (D.rank + 1), (kacMark D i : ℚ) * kacCoord D x i = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [kacMark_zero, kacMark_succ, kacCoord_zero, kacCoord_succ, hθ_right]
  push_cast
  ring

lemma p1_energy (j : Fin (D.rank + 1)) (x : Fin D.rank → ℚ) :
    bilinear D.gram (affineRefl D j x - alcoveBarycenter D)
        (affineRefl D j x - alcoveBarycenter D) -
      bilinear D.gram (x - alcoveBarycenter D) (x - alcoveBarycenter D) =
      (4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
        bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D x j := by
  have hB := (Bpos D j).ne'
  have hM : ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) ≠ 0 := by positivity
  have e1 : affineRefl D j x - alcoveBarycenter D = fun q => (x - alcoveBarycenter D) q +
      (-(2 * kacCoord D x j / bilinear D.gram (extRoot D j) (extRoot D j))) * extRoot D j q := by
    funext q
    rw [Pi.sub_apply, refl_apply, Pi.sub_apply]
    ring
  rw [e1, bl_lin_left, bl_lin_right, bl_lin_right,
    bl_symm D.gram_symm (extRoot D j) (x - alcoveBarycenter D),
    bl_sub_left D.gram x (alcoveBarycenter D) (extRoot D j)]
  have hx : bilinear D.gram x (extRoot D j) = kacCoord D x j - (if j = 0 then 1 else 0) := by
    rw [kc D x j]
    ring
  have hp : bilinear D.gram (alcoveBarycenter D) (extRoot D j) =
      1 / ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) - (if j = 0 then 1 else 0) := by
    rw [← bary D j, kc D _ j]
    ring
  rw [hx, hp]
  field_simp
  ring

lemma ord_scale (d : ℕ) (x : Fin D.rank → ℚ) (hx : hasOrderDiv D d x) (k : ℤ) :
    hasOrderDiv D d (fun p => (k : ℚ) * x p) := by
  intro i
  obtain ⟨z, hz⟩ := hx i
  have h1 : kacCoord D (fun p => (k : ℚ) * x p) i = (if i = 0 then 1 else 0) +
      k * (kacCoord D x i - (if i = 0 then 1 else 0)) := by
    rw [kc D _ i, bl_smul_left, kc D x i]
    ring
  rw [h1]
  by_cases hi : i = 0
  · refine ⟨d - k * d + k * z, ?_⟩
    rw [if_pos hi]
    push_cast
    rw [← hz]
    ring
  · refine ⟨k * z, ?_⟩
    rw [if_neg hi]
    push_cast
    rw [← hz]
    ring

lemma ord_refl (d : ℕ) (y : Fin D.rank → ℚ) (hy : hasOrderDiv D d y) (j : Fin (D.rank + 1)) :
    hasOrderDiv D d (affineRefl D j y) := by
  intro i
  obtain ⟨zi, hzi⟩ := hy i
  obtain ⟨zj, hzj⟩ := hy j
  refine ⟨zi - D.cartan j i * zj, ?_⟩
  rw [p1_coord]
  push_cast
  rw [← hzi, ← hzj]
  ring

lemma p1_term (d : ℕ) (hd : 0 < d) (x : Fin D.rank → ℚ) (hx : hasOrderDiv D d x) (k : ℤ) :
    ∃ w : List (Fin (D.rank + 1)),
      inAlcove D (applyReflWord D w (fun p => (k : ℚ) * x p)) ∧
      hasOrderDiv D d (applyReflWord D w (fun p => (k : ℚ) * x p)) := by
  have hdq : (0:ℚ) < d := by exact_mod_cast hd
  have hM : (0:ℚ) < ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) := by positivity
  have hSpos : 0 < ∑ j, bilinear D.gram (extRoot D j) (extRoot D j) :=
    Finset.sum_pos (fun j _ => Bpos D j) Finset.univ_nonempty
  have hBS : ∀ j, bilinear D.gram (extRoot D j) (extRoot D j) ≤
      ∑ j, bilinear D.gram (extRoot D j) (extRoot D j) := fun j =>
    Finset.single_le_sum (f := fun j => bilinear D.gram (extRoot D j) (extRoot D j))
      (fun i _ => (Bpos D i).le) (Finset.mem_univ j)
  obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℚ, 0 < δ ∧ ∀ j, δ ≤ 4 / ((d : ℚ) *
      ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
        bilinear D.gram (extRoot D j) (extRoot D j)) := by
    refine ⟨4 / ((d : ℚ) * ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
      ∑ j, bilinear D.gram (extRoot D j) (extRoot D j)),
      div_pos (by norm_num) (mul_pos (mul_pos hdq hM) hSpos), fun j => ?_⟩
    apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos hdq hM) (Bpos D j))
    exact mul_le_mul_of_nonneg_left (hBS j) (mul_pos hdq hM).le
  have key : ∀ N : ℕ, ∀ y, hasOrderDiv D d y →
      bilinear D.gram (y - alcoveBarycenter D) (y - alcoveBarycenter D) < N * δ →
      ∃ w : List (Fin (D.rank + 1)), inAlcove D (applyReflWord D w y) ∧
        hasOrderDiv D d (applyReflWord D w y) := by
    intro N
    induction N with
    | zero =>
      intro y _ hE
      simp only [Nat.cast_zero, zero_mul] at hE
      linarith [bl_self_nonneg D (y - alcoveBarycenter D)]
    | succ N ih =>
      intro y hy hE
      by_cases hin : inAlcove D y
      · exact ⟨[], hin, hy⟩
      · simp only [inAlcove, not_forall, not_le] at hin
        obtain ⟨j, hj⟩ := hin
        have hy' := ord_refl D d y hy j
        obtain ⟨z, hz⟩ := hy j
        have hz1 : z ≤ -1 := by
          have h1 : (z:ℚ) < 0 := by rw [← hz]; exact mul_neg_of_pos_of_neg hdq hj
          have h2 : z < 0 := by exact_mod_cast h1
          omega
        have hda : (d:ℚ) * kacCoord D y j ≤ -1 := by
          rw [hz]
          exact_mod_cast hz1
        have hB := Bpos D j
        have hdrop : (4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
            bilinear D.gram (extRoot D j) (extRoot D j))) * kacCoord D y j ≤ -δ := by
          have ht : 4 / ((d : ℚ) * ((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
              bilinear D.gram (extRoot D j) (extRoot D j)) * (d : ℚ) =
              4 / (((1 + ∑ i : Fin D.rank, D.marks i : ℕ) : ℚ) *
                bilinear D.gram (extRoot D j) (extRoot D j)) := by
            field_simp
          rw [← ht, mul_assoc]
          have h1 := mul_le_mul_of_nonneg_left hda (div_pos (by norm_num : (0:ℚ) < 4)
            (mul_pos (mul_pos hdq hM) hB)).le
          linarith [hδle j]
        have hen := p1_energy D j y
        have hN : ((N + 1 : ℕ) : ℚ) * δ = N * δ + δ := by push_cast; ring
        rw [hN] at hE
        have hE' : bilinear D.gram (affineRefl D j y - alcoveBarycenter D)
            (affineRefl D j y - alcoveBarycenter D) < N * δ := by linarith
        obtain ⟨w, hw1, hw2⟩ := ih (affineRefl D j y) hy' hE'
        exact ⟨j :: w, hw1, hw2⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (bilinear D.gram ((fun p => (k : ℚ) * x p) - alcoveBarycenter D)
    ((fun p => (k : ℚ) * x p) - alcoveBarycenter D) / δ)
  apply key N _ (ord_scale D d x hx k)
  rwa [div_lt_iff₀ hδpos] at hN

end P1

section P2

lemma sum_ind (m r : ℕ) (hr : r ≤ m) :
    ∑ i : Fin m, (if i.val < r then (1:ℤ) else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < r then (1:ℤ) else 0) m]
  rw [← Finset.sum_range_add_sum_Ico _ hr]
  rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.1 hk)),
    Finset.sum_congr rfl (fun k hk => if_neg (by rw [Finset.mem_Ico] at hk; omega))]
  simp

def Rn (n : ℕ) (x : Fin (n + 2) → ℚ) : ℕ := (-(∑ i : Fin (n + 2), Int.floor (x i))).toNat

lemma reduceA_def (n : ℕ) (x : Fin (n + 2) → ℚ) : reduceA n x = fun i =>
    if i.val < Rn n x then
      (List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (x i)))).getD
        (n + 2 - Rn n x + i.val) 0 - 1
    else (List.insertionSort (· ≤ ·) (List.ofFn (fun i : Fin (n + 2) => Int.fract (x i)))).getD
        (i.val - Rn n x) 0 := rfl

lemma sort_eq {m : ℕ} (f : Fin m → ℚ) (σ : Equiv.Perm (Fin m)) (h : Monotone (f ∘ σ)) :
    List.insertionSort (· ≤ ·) (List.ofFn f) = List.ofFn (f ∘ σ) :=
  List.Perm.eq_of_sortedLE List.sortedLE_insertionSort (List.sortedLE_ofFn_iff.2 h)
    ((List.perm_insertionSort _ _).trans (σ.ofFn_comp_perm f).symm)

lemma getD_ofFn' {m : ℕ} (f : Fin m → ℚ) (k : Fin m) (j : ℕ) (hj : j = k.val) :
    (List.ofFn f).getD j 0 = f k := by
  subst hj
  simp [List.getD_eq_getElem?_getD]

lemma reduceA_lt (n : ℕ) (x : Fin (n + 2) → ℚ) (σ : Equiv.Perm (Fin (n + 2)))
    (h : Monotone ((fun i => Int.fract (x i)) ∘ σ)) (i : Fin (n + 2)) (hi : i.val < Rn n x)
    (k : Fin (n + 2)) (hk : k.val = n + 2 - Rn n x + i.val) :
    reduceA n x i = Int.fract (x (σ k)) - 1 := by
  rw [reduceA_def, sort_eq _ σ h]
  dsimp only
  rw [if_pos hi, getD_ofFn' _ k _ hk.symm]
  rfl

lemma reduceA_ge (n : ℕ) (x : Fin (n + 2) → ℚ) (σ : Equiv.Perm (Fin (n + 2)))
    (h : Monotone ((fun i => Int.fract (x i)) ∘ σ)) (i : Fin (n + 2)) (hi : Rn n x ≤ i.val)
    (k : Fin (n + 2)) (hk : k.val = i.val - Rn n x) :
    reduceA n x i = Int.fract (x (σ k)) := by
  rw [reduceA_def, sort_eq _ σ h]
  dsimp only
  rw [if_neg (by omega), getD_ofFn' _ k _ hk.symm]
  rfl

lemma R_props (n : ℕ) (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    ((Rn n x : ℤ) = -(∑ i, ⌊x i⌋)) ∧ Rn n x < n + 2 := by
  have h1 : ((-(∑ i, ⌊x i⌋) : ℤ) : ℚ) = ∑ i, Int.fract (x i) - ∑ i, x i := by
    push_cast
    simp only [← Int.self_sub_floor, Finset.sum_sub_distrib]
    ring
  unfold sumZero at hx
  rw [hx, sub_zero] at h1
  have hnn : 0 ≤ -(∑ i, ⌊x i⌋) := by
    have : (0:ℚ) ≤ ((-(∑ i, ⌊x i⌋) : ℤ) : ℚ) := by
      rw [h1]
      exact Finset.sum_nonneg (fun i _ => Int.fract_nonneg _)
    exact_mod_cast this
  have hR : (Rn n x : ℤ) = -(∑ i, ⌊x i⌋) := Int.toNat_of_nonneg hnn
  refine ⟨hR, ?_⟩
  have hRq : (Rn n x : ℚ) = ∑ i, Int.fract (x i) := by
    rw [← h1, ← hR, Int.cast_natCast]
  have : (Rn n x : ℚ) < n + 2 := by
    rw [hRq]
    calc ∑ i, Int.fract (x i) < ∑ _i : Fin (n + 2), (1:ℚ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => Int.fract_lt_one _)
      _ = n + 2 := by simp
  exact_mod_cast this

lemma reduceA_spec (n : ℕ) (x : Fin (n + 2) → ℚ) (hx : sumZero n x) :
    inAlcoveA n (reduceA n x) ∧ affWeylEquivA n x (reduceA n x) := by
  obtain ⟨hR, hRlt⟩ := R_props n x hx
  let σ := Tuple.sort (fun i => Int.fract (x i))
  have hmono : Monotone ((fun i => Int.fract (x i)) ∘ σ) := Tuple.monotone_sort _
  have g01 : ∀ k, 0 ≤ Int.fract (x (σ k)) ∧ Int.fract (x (σ k)) < 1 :=
    fun k => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have gmono : ∀ a b : Fin (n + 2), a.val ≤ b.val →
      Int.fract (x (σ a)) ≤ Int.fract (x (σ b)) := fun a b h => hmono (show a ≤ b from h)
  have OL : ∀ (i : Fin (n + 2)) (hi : i.val < Rn n x), reduceA n x i =
      Int.fract (x (σ ⟨n + 2 - Rn n x + i.val, by have := i.isLt; omega⟩)) - 1 :=
    fun i hi => reduceA_lt n x σ hmono i hi _ rfl
  have OG : ∀ (i : Fin (n + 2)) (hi : Rn n x ≤ i.val), reduceA n x i =
      Int.fract (x (σ ⟨i.val - Rn n x, by have := i.isLt; omega⟩)) :=
    fun i hi => reduceA_ge n x σ hmono i hi _ rfl
  have hequiv : affWeylEquivA n x (reduceA n x) := by
    let π : Equiv.Perm (Fin (n + 2)) := (Equiv.addRight (⟨Rn n x, hRlt⟩ : Fin (n + 2))).symm
    have hπ : ∀ i : Fin (n + 2), (π i).val =
        if i.val < Rn n x then n + 2 - Rn n x + i.val else i.val - Rn n x := by
      intro i
      have hi := i.isLt
      have hpi := (π i).isLt
      have e : π i + ⟨Rn n x, hRlt⟩ = i := by
        simp only [π]
        exact (Equiv.addRight (⟨Rn n x, hRlt⟩ : Fin (n + 2))).apply_symm_apply i
      rw [Fin.ext_iff, Fin.val_add_eq_ite] at e
      simp only at e
      split_ifs at e ⊢ <;> omega
    refine ⟨π.trans σ, fun i => -⌊x (σ (π i))⌋ - (if i.val < Rn n x then 1 else 0), ?_, ?_⟩
    · simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have h1 : ∑ i, ⌊x (σ (π i))⌋ = ∑ i, ⌊x i⌋ :=
        Equiv.sum_comp (π.trans σ) (fun i => ⌊x i⌋)
      rw [h1, sum_ind (n + 2) (Rn n x) hRlt.le, hR]
      ring
    · intro i
      simp only [Equiv.trans_apply]
      by_cases hi : i.val < Rn n x
      · rw [OL i hi, if_pos hi]
        have e : π i = ⟨n + 2 - Rn n x + i.val, by have := i.isLt; omega⟩ :=
          Fin.ext (by rw [hπ, if_pos hi])
        rw [e]
        push_cast
        rw [← Int.self_sub_floor]
        ring
      · rw [OG i (by omega), if_neg hi]
        have e : π i = ⟨i.val - Rn n x, by have := i.isLt; omega⟩ :=
          Fin.ext (by rw [hπ, if_neg hi])
        rw [e]
        push_cast
        rw [← Int.self_sub_floor]
        ring
  refine ⟨⟨?_, ?_, ?_⟩, hequiv⟩
  · obtain ⟨τ, z, hz, hy⟩ := hequiv
    unfold sumZero at hx ⊢
    rw [Finset.sum_congr rfl (fun i _ => hy i), Finset.sum_add_distrib,
      Equiv.sum_comp τ x, hx, ← Int.cast_sum, hz]
    simp
  · intro i j hij
    have hij' : i.val ≤ j.val := hij
    by_cases hi : i.val < Rn n x
    · by_cases hj : j.val < Rn n x
      · rw [OL i hi, OL j hj]
        have := gmono ⟨n + 2 - Rn n x + i.val, by have := i.isLt; omega⟩
          ⟨n + 2 - Rn n x + j.val, by have := j.isLt; omega⟩ (by simp only; omega)
        linarith
      · rw [OL i hi, OG j (by omega)]
        linarith [g01 ⟨n + 2 - Rn n x + i.val, by have := i.isLt; omega⟩,
          g01 ⟨j.val - Rn n x, by have := j.isLt; omega⟩]
    · have hj : ¬ j.val < Rn n x := by omega
      rw [OG i (by omega), OG j (by omega)]
      exact gmono _ _ (by simp only; omega)
  · by_cases h0 : Rn n x = 0
    · rw [OG ⟨n + 1, by omega⟩ (by simp only; omega), OG ⟨0, by omega⟩ (by simp only; omega)]
      linarith [g01 ⟨(⟨n + 1, by omega⟩ : Fin (n + 2)).val - Rn n x, by simp only; omega⟩,
        g01 ⟨(⟨0, by omega⟩ : Fin (n + 2)).val - Rn n x, by simp only; omega⟩]
    · rw [OG ⟨n + 1, by omega⟩ (by simp only; omega), OL ⟨0, by omega⟩ (by simp only; omega)]
      have := gmono ⟨(⟨n + 1, by omega⟩ : Fin (n + 2)).val - Rn n x, by simp only; omega⟩
        ⟨n + 2 - Rn n x + (⟨0, by omega⟩ : Fin (n + 2)).val, by simp only; omega⟩
        (by simp only; omega)
      linarith

lemma reduceA_inv (n : ℕ) (x y : Fin (n + 2) → ℚ) (h : affWeylEquivA n x y) :
    reduceA n y = reduceA n x := by
  obtain ⟨τ, z, hz, hy⟩ := h
  have hf : (fun i => Int.fract (y i)) = (fun i => Int.fract (x i)) ∘ τ := by
    funext i
    rw [hy i, Function.comp_apply, Int.fract_add_intCast]
  have hp : List.Perm (List.ofFn (fun i => Int.fract (y i))) (List.ofFn (fun i => Int.fract (x i))) := by
    rw [hf]
    exact τ.ofFn_comp_perm _
  have hs : List.insertionSort (· ≤ ·) (List.ofFn (fun i => Int.fract (y i))) =
      List.insertionSort (· ≤ ·) (List.ofFn (fun i => Int.fract (x i))) :=
    List.Perm.eq_of_sortedLE List.sortedLE_insertionSort List.sortedLE_insertionSort
      (((List.perm_insertionSort _ _).trans hp).trans (List.perm_insertionSort _ _).symm)
  have hfl : ∑ i, ⌊y i⌋ = ∑ i, ⌊x i⌋ := by
    simp only [hy, Int.floor_add_intCast, Finset.sum_add_distrib, hz, add_zero]
    exact Equiv.sum_comp τ (fun i => ⌊x i⌋)
  have hR : Rn n y = Rn n x := by
    unfold Rn
    rw [hfl]
  rw [reduceA_def n y, reduceA_def n x, hs, hR]

lemma reduceA_fix (n : ℕ) (x : Fin (n + 2) → ℚ) (hx : inAlcoveA n x) : reduceA n x = x := by
  classical
  obtain ⟨hs, hm, hd⟩ := hx
  unfold sumZero at hs
  have hall : ∀ i : Fin (n + 2), x ⟨0, by omega⟩ ≤ x i ∧ x i ≤ x ⟨n + 1, by omega⟩ :=
    fun i => ⟨hm _ _ (show 0 ≤ i.val from Nat.zero_le _),
      hm _ _ (show i.val ≤ n + 1 by have := i.isLt; omega)⟩
  have hl0 : 0 ≤ x ⟨n + 1, by omega⟩ := by
    by_contra h
    push_neg at h
    have : ∑ i, x i < ∑ _i : Fin (n + 2), (0:ℚ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => lt_of_le_of_lt (hall i).2 h)
    simp only [Finset.sum_const_zero] at this
    linarith
  have h0 : -1 < x ⟨0, by omega⟩ := by
    by_contra h
    push_neg at h
    have hlast : x ⟨n + 1, by omega⟩ ≤ 0 := by linarith
    have : ∑ i, x i < ∑ _i : Fin (n + 2), (0:ℚ) :=
      Finset.sum_lt_sum (fun i _ => le_trans (hall i).2 hlast)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, by linarith⟩
    simp only [Finset.sum_const_zero] at this
    linarith
  have hl1 : x ⟨n + 1, by omega⟩ < 1 := by
    by_contra h
    push_neg at h
    have h0' : 0 ≤ x ⟨0, by omega⟩ := by linarith
    have : ∑ _i : Fin (n + 2), (0:ℚ) < ∑ i, x i :=
      Finset.sum_lt_sum (fun i _ => le_trans h0' (hall i).1)
        ⟨⟨n + 1, by omega⟩, Finset.mem_univ _, by linarith⟩
    simp only [Finset.sum_const_zero] at this
    linarith
  have hex : ∃ c, ∃ h : c < n + 2, 0 ≤ x ⟨c, h⟩ := ⟨n + 1, by omega, hl0⟩
  obtain ⟨hc, hcx⟩ := Nat.find_spec hex
  have hneg : ∀ i : Fin (n + 2), i.val < Nat.find hex → x i < 0 := by
    intro i hi
    have := Nat.find_min hex hi
    push_neg at this
    exact this i.isLt
  have hpos : ∀ i : Fin (n + 2), Nat.find hex ≤ i.val → 0 ≤ x i :=
    fun i hi => le_trans hcx (hm _ _ hi)
  have hfl : ∀ i : Fin (n + 2), ⌊x i⌋ = if i.val < Nat.find hex then -1 else 0 := by
    intro i
    split_ifs with h
    · rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith [hneg i h, (hall i).1]
    · rw [Int.floor_eq_zero_iff]
      exact ⟨hpos i (by omega), by linarith [(hall i).2]⟩
  have hfr : ∀ i : Fin (n + 2), Int.fract (x i) = if i.val < Nat.find hex then x i + 1 else x i := by
    intro i
    rw [← Int.self_sub_floor, hfl i]
    split_ifs <;> push_cast <;> ring
  have hRc : Rn n x = Nat.find hex := by
    unfold Rn
    rw [Finset.sum_congr rfl (fun i _ => hfl i)]
    have : ∑ i : Fin (n + 2), (if i.val < Nat.find hex then (-1:ℤ) else 0) = -(Nat.find hex : ℤ) := by
      rw [← sum_ind (n + 2) (Nat.find hex) hc.le, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [this, neg_neg]
    simp
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.addRight ⟨Nat.find hex, hc⟩
  have hσ : ∀ j : Fin (n + 2), (σ j).val =
      if n + 2 ≤ j.val + Nat.find hex then j.val + Nat.find hex - (n + 2) else j.val + Nat.find hex := by
    intro j
    rw [show σ j = j + ⟨Nat.find hex, hc⟩ from rfl, Fin.val_add_eq_ite]
  have hg : ∀ j : Fin (n + 2), Int.fract (x (σ j)) =
      if n + 2 ≤ j.val + Nat.find hex then x (σ j) + 1 else x (σ j) := by
    intro j
    rw [hfr (σ j)]
    have h1 := hσ j
    have h2 := j.isLt
    split_ifs at h1 ⊢ <;> first | rfl | (exfalso; omega)
  have hmono : Monotone ((fun i => Int.fract (x i)) ∘ σ) := by
    intro a b hab
    have hab' : a.val ≤ b.val := hab
    simp only [Function.comp]
    rw [hg a, hg b]
    have ha := hσ a
    have hb := hσ b
    have ha2 := a.isLt
    have hb2 := b.isLt
    split_ifs at ha hb ⊢ with h1 h2 h2
    · have : (σ a).val ≤ (σ b).val := by omega
      linarith [hm _ _ (show σ a ≤ σ b from this)]
    · exfalso
      omega
    · linarith [(hall (σ a)).2, (hall (σ b)).1]
    · have : (σ a).val ≤ (σ b).val := by omega
      linarith [hm _ _ (show σ a ≤ σ b from this)]
  funext i
  have hi2 := i.isLt
  by_cases hi : i.val < Nat.find hex
  · have hk : σ ⟨n + 2 - Nat.find hex + i.val, by omega⟩ = i := by
      apply Fin.ext
      rw [hσ]
      simp only
      split_ifs <;> omega
    rw [reduceA_lt n x σ hmono i (by omega) ⟨n + 2 - Nat.find hex + i.val, by omega⟩
      (by simp only [hRc]), hk, hfr i, if_pos hi]
    ring
  · have hk : σ ⟨i.val - Nat.find hex, by omega⟩ = i := by
      apply Fin.ext
      rw [hσ]
      simp only
      split_ifs <;> omega
    rw [reduceA_ge n x σ hmono i (by omega) ⟨i.val - Nat.find hex, by omega⟩
      (by simp only [hRc]), hk, hfr i, if_neg hi]

lemma equiv_smul (n : ℕ) (x y : Fin (n + 2) → ℚ) (h : affWeylEquivA n x y) (m : ℤ) :
    affWeylEquivA n (fun i => (m : ℚ) * x i) (fun i => (m : ℚ) * y i) := by
  obtain ⟨τ, z, hz, hy⟩ := h
  refine ⟨τ, fun i => m * z i, ?_, fun i => ?_⟩
  · rw [← Finset.mul_sum, hz, mul_zero]
  · simp only [hy i]
    push_cast
    ring

lemma equiv_shift (n : ℕ) (x : Fin (n + 2) → ℚ) (v : Fin (n + 2) → ℤ) (hv : ∑ i, v i = 0)
    (y : Fin (n + 2) → ℚ) (hy : ∀ i, y i = x i + v i) : affWeylEquivA n x y :=
  ⟨Equiv.refl _, v, hv, fun i => by rw [hy i]; rfl⟩

lemma zero_alcove (n : ℕ) : inAlcoveA n 0 :=
  ⟨by simp [sumZero], fun _ _ _ => le_refl _, by simp⟩

end P2

end OMA.P_mo_350085

theorem OMA.solution : type_of% @OMA.S_mo_350085.main := by
  refine ⟨fun D => ⟨fun j => OMA.P_mo_350085.p1_diag D j, fun j => OMA.P_mo_350085.p1_marks D j,
    fun j x i => OMA.P_mo_350085.p1_coord D j x i, fun j x => OMA.P_mo_350085.p1_invol D j x,
    fun x => OMA.P_mo_350085.p1_sum D x, fun j x => OMA.P_mo_350085.p1_energy D j x,
    fun d hd x hx k => OMA.P_mo_350085.p1_term D d hd x hx k⟩, fun n => ?_⟩
  refine ⟨fun x hx => OMA.P_mo_350085.reduceA_spec n x hx, ?_, ?_⟩
  · intro x y hx hy hxy
    calc x = reduceA n x := (OMA.P_mo_350085.reduceA_fix n x hx).symm
      _ = reduceA n y := (OMA.P_mo_350085.reduceA_inv n x y hxy).symm
      _ = y := OMA.P_mo_350085.reduceA_fix n y hy
  · intro x hx
    have hxs : ∑ i, x i = 0 := hx.1
    have hk : ∀ k : ℤ, sumZero n (fun i => (k : ℚ) * x i) := by
      intro k
      unfold sumZero
      rw [← Finset.mul_sum, hxs, mul_zero]
    refine ⟨fun k => OMA.P_mo_350085.reduceA_spec n _ (hk k), ?_, ?_, ?_, ?_⟩
    · unfold powerA
      have : (fun i => ((1 : ℤ) : ℚ) * x i) = x := by funext i; simp
      rw [this]
      exact OMA.P_mo_350085.reduceA_fix n x hx
    · unfold powerA
      have : (fun i => ((0 : ℤ) : ℚ) * x i) = 0 := by funext i; simp
      rw [this]
      exact OMA.P_mo_350085.reduceA_fix n 0 (OMA.P_mo_350085.zero_alcove n)
    · intro m k
      unfold powerA
      have h1 := (OMA.P_mo_350085.reduceA_spec n _ (hk k)).2
      have h2 := OMA.P_mo_350085.equiv_smul n _ _ h1 m
      rw [OMA.P_mo_350085.reduceA_inv n _ _ h2]
      congr 1
      funext i
      push_cast
      ring
    · intro d hd hint
      choose zz hzz using hint
      have hsz : ∑ i, zz i = 0 := by
        have : ((∑ i, zz i : ℤ) : ℚ) = 0 := by
          push_cast
          simp_rw [← hzz]
          rw [← Finset.mul_sum, hxs, mul_zero]
        exact_mod_cast this
      constructor
      · intro k
        unfold powerA
        have he : affWeylEquivA n (fun i => (k : ℚ) * x i) (fun i => ((k + d : ℤ) : ℚ) * x i) :=
          OMA.P_mo_350085.equiv_shift n _ zz hsz _ (fun i => by push_cast; rw [← hzz]; ring)
        exact OMA.P_mo_350085.reduceA_inv n _ _ he
      · unfold powerA
        have he : affWeylEquivA n 0 (fun i => ((d : ℤ) : ℚ) * x i) :=
          OMA.P_mo_350085.equiv_shift n 0 zz hsz _
            (fun i => by simp only [Pi.zero_apply, zero_add, Int.cast_natCast]; exact hzz i)
        rw [OMA.P_mo_350085.reduceA_inv n _ _ he]
        exact OMA.P_mo_350085.reduceA_fix n 0 (OMA.P_mo_350085.zero_alcove n)
