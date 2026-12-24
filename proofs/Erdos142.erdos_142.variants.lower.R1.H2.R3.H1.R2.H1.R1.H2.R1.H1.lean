import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1
import Mathlib
open Finset

/-!
# Generalized von Neumann for `k`-term progressions in `ZMod p` (step `H1`)

A `k`-AP-free set `S ⊆ [1, N]`, embedded in `ZMod p` for a prime `p ∈ (2N, 4N]`, has a balanced function
`g = 1_S - δ 1_[1,N]` whose `U^(k-1)` cube sum is at least `(δ^k / (256 k^2))^(2^(k-1)) p^k`.

Proof. `gvn`: for functions bounded by one and pairwise different coefficients, the count along the forms
`x + c d`, `x + a_i d` is bounded by the `U^n` cube sum of the function at `x + c d` (Cauchy-Schwarz
induction on the number `n` of other forms, with Jensen for the power mean). `telescope` writes
`prod 1_S - prod δ 1_I` as `k` such counts, each with `g` in one position. The count for `1_S` has only
the trivial progressions (`no_ap_mod`), the count for `1_I` is at least `9 N^2 / (64 k)` (`count_lower`).
-/

namespace E142GVN

/-- `G × G^n ≃ G^(n+1)` by `Fin.cons`. -/
def consEquiv (n : ℕ) (β : Type*) : (β × (Fin n → β)) ≃ (Fin (n + 1) → β) where
  toFun q := Fin.cons q.1 q.2
  invFun f := (f 0, fun j => f j.succ)
  left_inv q := by
    refine Prod.ext ?_ ?_
    · simp
    · funext j
      simp
  right_inv f := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

section General

variable {p : ℕ} [Fact p.Prime]

/-- The (unnormalized) `U^n` cube sum. -/
noncomputable def cube (n : ℕ) (g : ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ h : Fin n → ZMod p, ∏ ω : Fin n → Bool,
    g (x + ∑ j : Fin n, if ω j = true then h j else 0)

lemma cube_zero (g : ZMod p → ℝ) : cube 0 g = ∑ x : ZMod p, g x := by
  simp [cube]

lemma cube_succ (n : ℕ) (g : ZMod p → ℝ) :
    cube (n + 1) g = ∑ t : ZMod p, cube n (fun y => g y * g (y + t)) := by
  unfold cube
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have key : ∀ (t : ZMod p) (h : Fin n → ZMod p),
      ∏ ω : Fin (n + 1) → Bool,
        g (x + ∑ j : Fin (n + 1),
          if ω j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
      ∏ ω : Fin n → Bool,
        (g (x + ∑ j : Fin n, if ω j = true then h j else 0) *
          g (x + (∑ j : Fin n, if ω j = true then h j else 0) + t)) := by
    intro t h
    rw [← Equiv.prod_comp (consEquiv n Bool), Fintype.prod_prod_type, Fintype.prod_bool,
      ← prod_mul_distrib]
    refine prod_congr rfl fun ω _ => ?_
    have e1 : ∀ b : Bool, ∑ j : Fin (n + 1),
        (if (consEquiv n Bool (b, ω)) j = true then (Fin.cons t h : Fin (n + 1) → ZMod p) j else 0) =
        (if b = true then t else 0) + ∑ j : Fin n, if ω j = true then h j else 0 := by
      intro b
      rw [Fin.sum_univ_succ]
      simp [consEquiv]
    rw [e1 true, e1 false]
    simp only [if_true, Bool.false_eq_true, if_false, zero_add]
    rw [mul_comm]
    congr 2
    abel
  rw [← Equiv.sum_comp (consEquiv n (ZMod p)), Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun h _ => ?_
  exact key t h

/-- The count along the forms `x + c d` (weight `g`) and `x + a i d` (weights `f i`, `i ∈ s`). -/
noncomputable def Lam {ι : Type*} (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) : ℝ :=
  ∑ x : ZMod p, ∑ d : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d)

/-- One Cauchy-Schwarz step: remove the form `i0` and differentiate all the others. -/
lemma lam_sq_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ZMod p) (c : ZMod p)
    (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (hf : ∀ y, |f i0 y| ≤ 1) :
    (Lam s a c g f) ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
  obtain ⟨G, hG⟩ : ∃ G : ZMod p → ZMod p → ℝ, ∀ x d, G x d =
      g (x + (c - a i0) * d) * ∏ i ∈ s.erase i0, f i (x + (a i - a i0) * d) :=
    ⟨_, fun _ _ => rfl⟩
  have h1 : Lam s a c g f = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
    calc Lam s a c g f
        = ∑ d : ZMod p, ∑ x : ZMod p, g (x + c * d) * ∏ i ∈ s, f i (x + a i * d) := by
          unfold Lam
          exact sum_comm
      _ = ∑ d : ZMod p, ∑ x : ZMod p, f i0 x * G x d := by
          refine sum_congr rfl fun d _ => ?_
          rw [← Equiv.sum_comp (Equiv.subRight (a i0 * d))]
          refine sum_congr rfl fun x _ => ?_
          simp only [Equiv.subRight_apply, hG]
          rw [← mul_prod_erase s _ hi0]
          have e1 : x - a i0 * d + c * d = x + (c - a i0) * d := by ring
          have e2 : x - a i0 * d + a i0 * d = x := by ring
          have e3 : ∀ i, x - a i0 * d + a i * d = x + (a i - a i0) * d := fun i => by ring
          simp only [e1, e2, e3]
          ring
      _ = ∑ x : ZMod p, f i0 x * ∑ d : ZMod p, G x d := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
  have h2 : (Lam s a c g f) ^ 2 ≤
      (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := by
    rw [h1]
    exact sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x : ZMod p, (f i0 x) ^ 2 ≤ (p : ℝ) := by
    calc ∑ x : ZMod p, (f i0 x) ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
          sum_le_sum fun x _ => by
            have h := abs_le.mp (hf x)
            nlinarith [h.1, h.2]
      _ = (p : ℝ) := by simp [ZMod.card]
  have h4 : ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 = ∑ h : ZMod p,
      Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) := by
    unfold Lam
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sq, sum_mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft d)]
    refine sum_congr rfl fun h _ => ?_
    simp only [Equiv.coe_addLeft, hG]
    rw [prod_mul_distrib]
    have e1 : x + (c - a i0) * (d + h) = x + (c - a i0) * d + (c - a i0) * h := by ring
    have e3 : ∀ i, x + (a i - a i0) * (d + h) = x + (a i - a i0) * d + (a i - a i0) * h :=
      fun i => by ring
    simp only [e1, e3]
    ring
  have h5 : (0 : ℝ) ≤ ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 :=
    sum_nonneg fun x _ => sq_nonneg _
  calc (Lam s a c g f) ^ 2
      ≤ (∑ x : ZMod p, (f i0 x) ^ 2) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ x : ZMod p, (∑ d : ZMod p, G x d) ^ 2 := mul_le_mul_of_nonneg_right h3 h5
    _ = _ := by rw [h4]

/-- Generalized von Neumann: `n + 1` bounded weights on forms different from the form of `g`. -/
theorem gvn {ι : Type*} [DecidableEq ι] : ∀ (n : ℕ) (s : Finset ι), s.card = n + 1 →
    ∀ (a : ι → ZMod p) (c : ZMod p) (g : ZMod p → ℝ) (f : ι → ZMod p → ℝ),
      (∀ i ∈ s, ∀ y, |f i y| ≤ 1) → (∀ i ∈ s, a i ≠ c) →
      (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) g / (p : ℝ) ^ (n + 1 + 1) := by
  have hp0 : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  intro n
  induction n with
  | zero =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    have hempty : s.erase i0 = ∅ :=
      card_eq_zero.mp (by rw [card_erase_of_mem hi0]; omega)
    have hL : ∀ h : ZMod p, Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
        (fun y => g y * g (y + (c - a i0) * h))
        (fun i y => f i y * f i (y + (a i - a i0) * h)) =
        (p : ℝ) * ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      intro h
      unfold Lam
      rw [hempty, sum_comm]
      simp only [prod_empty, mul_one]
      have hd : ∀ d : ZMod p,
          ∑ x : ZMod p, g (x + (c - a i0) * d) * g (x + (c - a i0) * d + (c - a i0) * h) =
            ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := fun d =>
        Equiv.sum_comp (Equiv.addRight ((c - a i0) * d)) (fun y => g y * g (y + (c - a i0) * h))
      simp only [hd, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hcube : cube 1 g = ∑ h : ZMod p, ∑ y : ZMod p, g y * g (y + (c - a i0) * h) := by
      rw [cube_succ]
      simp only [cube_zero]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => ∑ y : ZMod p, g y * g (y + t))).symm
    simp only [hL] at hcs
    rw [← mul_sum, ← hcube] at hcs
    have e2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    rw [e2, div_pow, sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Lam s a c g f ^ 2 * (p : ℝ) ^ (0 + 1 + 1)
        ≤ ((p : ℝ) * ((p : ℝ) * cube 1 g)) * (p : ℝ) ^ (0 + 1 + 1) :=
          mul_le_mul_of_nonneg_right hcs (by positivity)
      _ = cube (0 + 1) g * ((p : ℝ) ^ 2) ^ 2 := by ring
  | succ n ih =>
    intro s hs a c g f hf hne
    obtain ⟨i0, hi0⟩ : s.Nonempty := card_pos.mp (by omega)
    have hc' : c - a i0 ≠ 0 := sub_ne_zero.mpr (hne i0 hi0).symm
    have hcs := lam_sq_le s a c g f i0 hi0 (hf i0 hi0)
    obtain ⟨L, hLdef⟩ : ∃ L : ZMod p → ℝ, ∀ h, L h =
        Lam (s.erase i0) (fun i => a i - a i0) (c - a i0)
          (fun y => g y * g (y + (c - a i0) * h))
          (fun i y => f i y * f i (y + (a i - a i0) * h)) := ⟨_, fun _ => rfl⟩
    simp only [← hLdef] at hcs
    have hih : ∀ h : ZMod p, (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) ≤
        cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1) := by
      intro h
      rw [hLdef]
      refine ih (s.erase i0) (by rw [card_erase_of_mem hi0]; omega) _ _ _ _ ?_ ?_
      · intro i hi y
        have hi' := mem_of_mem_erase hi
        rw [abs_mul]
        exact mul_le_one₀ (hf i hi' y) (abs_nonneg _) (hf i hi' _)
      · intro i hi heq
        exact hne i (mem_of_mem_erase hi) (sub_left_injective heq)
    have hcube : cube (n + 1 + 1) g =
        ∑ h : ZMod p, cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) := by
      rw [cube_succ]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (c - a i0) hc')
        (fun t => cube (n + 1) (fun y => g y * g (y + t)))).symm
    have hw : ∑ _h : ZMod p, (1 / (p : ℝ)) = 1 := by
      rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
    have hJ := Real.pow_arith_mean_le_arith_mean_pow (univ : Finset (ZMod p))
      (fun _ => 1 / (p : ℝ)) (fun h => |L h| / (p : ℝ) ^ 2) (fun _ _ => by positivity) hw
      (fun _ _ => by positivity) (2 ^ (n + 1))
    have hbase : (|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2 ≤
        ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) := by
      rw [div_pow, sq_abs, ← mul_sum, ← sum_div]
      have h5 : ∑ h : ZMod p, L h ≤ ∑ h : ZMod p, |L h| :=
        sum_le_sum fun h _ => le_abs_self _
      rw [div_le_iff₀ (by positivity)]
      calc Lam s a c g f ^ 2 ≤ (p : ℝ) * ∑ h : ZMod p, L h := hcs
        _ ≤ (p : ℝ) * ∑ h : ZMod p, |L h| := mul_le_mul_of_nonneg_left h5 hp0.le
        _ = 1 / (p : ℝ) * ((∑ h : ZMod p, |L h|) / (p : ℝ) ^ 2) * ((p : ℝ) ^ 2) ^ 2 := by
          field_simp
    calc (|Lam s a c g f| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1 + 1))
        = ((|Lam s a c g f| / (p : ℝ) ^ 2) ^ 2) ^ (2 ^ (n + 1)) := by
          rw [← pow_mul]
          congr 1
          ring
      _ ≤ (∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2)) ^ (2 ^ (n + 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) * (|L h| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) := hJ
      _ ≤ ∑ h : ZMod p, 1 / (p : ℝ) *
            (cube (n + 1) (fun y => g y * g (y + (c - a i0) * h)) / (p : ℝ) ^ (n + 1 + 1)) :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hih h) (by positivity)
      _ = cube (n + 1 + 1) g / (p : ℝ) ^ (n + 1 + 1 + 1) := by
          rw [hcube, sum_div]
          refine sum_congr rfl fun h _ => ?_
          field_simp
          ring

end General

/-- Telescoping a difference of two products over `range k`. -/
lemma telescope (k : ℕ) (A B : ℕ → ℝ) :
    ∏ i ∈ range k, A i - ∏ i ∈ range k, B i =
      ∑ j ∈ range k, (A j - B j) *
        ∏ i ∈ (range k).erase j, (if i < j then A i else B i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, Finset.sum_range_succ]
    have h1 : ∀ j ∈ range k, (A j - B j) *
        ∏ i ∈ (range (k + 1)).erase j, (if i < j then A i else B i) =
        ((A j - B j) * ∏ i ∈ (range k).erase j, (if i < j then A i else B i)) * B k := by
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have hset : (range (k + 1)).erase j = insert k ((range k).erase j) := by
        ext i
        simp only [mem_erase, mem_range, mem_insert]
        omega
      have hnot : k ∉ (range k).erase j := by simp
      rw [hset, prod_insert hnot, if_neg (by omega)]
      ring
    have h2 : ∏ i ∈ (range (k + 1)).erase k, (if i < k then A i else B i) =
        ∏ i ∈ range k, A i := by
      have hset : (range (k + 1)).erase k = range k := by
        ext i
        simp only [mem_erase, mem_range]
        omega
      rw [hset]
      exact prod_congr rfl fun i hi => if_pos (mem_range.mp hi)
    rw [sum_congr rfl h1, ← sum_mul, ← ih, h2]
    ring

/-- A progression of residues inside `S ⊆ [1, N]` with `2N < p` and nonzero difference is a real
progression in `S`. -/
lemma no_ap_mod {k N p : ℕ} [NeZero p] (hk : 2 ≤ k) (h2N : 2 * N < p) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N)
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) (x d : ZMod p) (hd : d ≠ 0) :
    ∃ i < k, (x + (i : ZMod p) * d).val ∉ S := by
  by_contra hcon
  push Not at hcon
  have hrange : ∀ i < k, 1 ≤ (x + (i : ZMod p) * d).val ∧ (x + (i : ZMod p) * d).val ≤ N :=
    fun i hi => mem_Icc.mp (hS (hcon i hi))
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℤ, ∀ i, v i = ((x + (i : ZMod p) * d).val : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hvcast : ∀ i, ((v i : ℤ) : ZMod p) = x + (i : ZMod p) * d := by
    intro i
    rw [hv, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hvr : ∀ i < k, 1 ≤ v i ∧ v i ≤ (N : ℤ) := by
    intro i hi
    rw [hv]
    have h := hrange i hi
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = v 1 - v 0 := ⟨_, rfl⟩
  have hstep : ∀ i, i + 1 < k → v (i + 1) - v i = e := by
    intro i hi
    have hdvd : (p : ℤ) ∣ (v (i + 1) - v i - e) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, he]
      push_cast
      simp only [hvcast]
      push_cast
      ring
    have h1 := hvr (i + 1) hi
    have h2 := hvr i (by omega)
    have h3 := hvr 1 (by omega)
    have h4 := hvr 0 (by omega)
    have habs : |v (i + 1) - v i - e| < (p : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd habs
    omega
  have hlin : ∀ i, i < k → v i = v 0 + (i : ℤ) * e := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ j ih =>
      intro hj
      have h1 := hstep j hj
      have h2 := ih (by omega)
      push_cast
      linarith
  have he0 : e ≠ 0 := by
    intro h0
    have h10 : v 1 = v 0 := by omega
    rw [hv, hv] at h10
    have h11 : (x + ((1 : ℕ) : ZMod p) * d).val = (x + ((0 : ℕ) : ZMod p) * d).val :=
      mod_cast h10
    have h12 := ZMod.val_injective p h11
    apply hd
    simpa using h12
  rcases lt_or_gt_of_ne he0 with hneg | hpos
  · obtain ⟨dd, hdd⟩ : ∃ dd : ℕ, (dd : ℤ) = -e := ⟨(-e).toNat, Int.toNat_of_nonneg (by omega)⟩
    refine hfree ⟨(x + ((k - 1 : ℕ) : ZMod p) * d).val, dd, by omega, fun i hi => ?_⟩
    have h5 := hlin (k - 1) (by omega)
    have h6 := hlin (k - 1 - i) (by omega)
    have hcast : ((k - 1 - i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) - i := by omega
    have h7 : (x + ((k - 1 : ℕ) : ZMod p) * d).val + i * dd =
        (x + ((k - 1 - i : ℕ) : ZMod p) * d).val := by
      have h8 : ((x + ((k - 1 : ℕ) : ZMod p) * d).val : ℤ) + i * dd =
          ((x + ((k - 1 - i : ℕ) : ZMod p) * d).val : ℤ) := by
        rw [← hv, ← hv, hdd, h5, h6, hcast]
        ring
      exact_mod_cast h8
    rw [h7]
    exact hcon _ (by omega)
  · obtain ⟨dd, hdd⟩ : ∃ dd : ℕ, (dd : ℤ) = e := ⟨e.toNat, Int.toNat_of_nonneg (by omega)⟩
    refine hfree ⟨(x + ((0 : ℕ) : ZMod p) * d).val, dd, by omega, fun i hi => ?_⟩
    have h6 := hlin i hi
    have h7 : (x + ((0 : ℕ) : ZMod p) * d).val + i * dd = (x + (i : ZMod p) * d).val := by
      have h8 : ((x + ((0 : ℕ) : ZMod p) * d).val : ℤ) + i * dd =
          ((x + (i : ZMod p) * d).val : ℤ) := by
        rw [← hv, ← hv, hdd, h6]
      exact_mod_cast h8
    rw [h7]
    exact hcon i hi

/-- At least `9 N^2 / (64 k)` pairs `(x, d)` have all of `x, x + d, ..., x + (k-1) d` in `[1, N]`. -/
lemma count_lower {k N p : ℕ} [NeZero p] (hk : 5 ≤ k) (hN : 64 * k ≤ N) (hNp : N < p) :
    (9 : ℝ) * (N : ℝ) ^ 2 / (64 * k) ≤ ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range k,
      (if 1 ≤ (x + (i : ZMod p) * d).val ∧ (x + (i : ZMod p) * d).val ≤ N then (1 : ℝ) else 0) := by
  classical
  obtain ⟨M1, hM1⟩ : ∃ M1, M1 = N / 2 := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M2, M2 = N / (2 * k) := ⟨_, rfl⟩
  have h1 : 2 * M1 ≤ N := by
    rw [hM1]
    exact Nat.mul_div_le N 2
  have h1' : N < 2 * M1 + 2 := by
    rw [hM1]
    omega
  have h2 : 2 * k * M2 ≤ N := by
    rw [hM2]
    exact Nat.mul_div_le N (2 * k)
  have h2' : N < 2 * k * M2 + 2 * k := by
    rw [hM2]
    have e1 := Nat.div_add_mod N (2 * k)
    have e2 := Nat.mod_lt N (show 0 < 2 * k by omega)
    linarith
  have hM2N : M2 ≤ N := le_trans (Nat.le_mul_of_pos_left _ (by omega)) h2
  obtain ⟨F, hF⟩ : ∃ F : ZMod p × ZMod p → ℝ, ∀ q, F q = ∏ i ∈ range k,
      (if 1 ≤ (q.1 + (i : ZMod p) * q.2).val ∧ (q.1 + (i : ZMod p) * q.2).val ≤ N
        then (1 : ℝ) else 0) := ⟨_, fun _ => rfl⟩
  have hF0 : ∀ q, 0 ≤ F q := fun q => by
    rw [hF]
    exact prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hsum : ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range k,
      (if 1 ≤ (x + (i : ZMod p) * d).val ∧ (x + (i : ZMod p) * d).val ≤ N then (1 : ℝ) else 0) =
      ∑ q : ZMod p × ZMod p, F q := by
    rw [Fintype.sum_prod_type]
    simp only [hF]
  rw [hsum]
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = Finset.Icc 1 M1 ×ˢ Finset.Icc 1 M2 := ⟨_, rfl⟩
  have hinj : Set.InjOn (fun q : ℕ × ℕ => ((q.1 : ZMod p), (q.2 : ZMod p))) (P : Set (ℕ × ℕ)) := by
    rintro ⟨a, e⟩ ha ⟨a', e'⟩ ha' heq
    rw [hP] at ha ha'
    simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc] at ha ha'
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h3, h4⟩ := heq
    rw [ZMod.natCast_eq_natCast_iff'] at h3 h4
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3 h4
    simp [h3, h4]
  have hval : ∀ q ∈ P, F ((q.1 : ZMod p), (q.2 : ZMod p)) = 1 := by
    rintro ⟨a, e⟩ hq
    rw [hP] at hq
    simp only [mem_product, mem_Icc] at hq
    rw [hF]
    refine prod_eq_one fun i hi => ?_
    have hi' := mem_range.mp hi
    have hie : i * e ≤ k * M2 := Nat.mul_le_mul (by omega) hq.2.2
    have hle : a + i * e ≤ N := by linarith
    have hcast : ((a : ZMod p) + (i : ZMod p) * (e : ZMod p)) = ((a + i * e : ℕ) : ZMod p) := by
      push_cast
      ring
    have hvl : ((a : ZMod p) + (i : ZMod p) * (e : ZMod p)).val = a + i * e := by
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [hvl]
    rw [if_pos ⟨by omega, hle⟩]
  calc (9 : ℝ) * (N : ℝ) ^ 2 / (64 * k) ≤ (M1 : ℝ) * M2 := by
        rw [div_le_iff₀ (by positivity)]
        have a1 : (3 : ℝ) * N ≤ 8 * M1 := mod_cast (by omega : 3 * N ≤ 8 * M1)
        have a2 : (3 : ℝ) * N ≤ 8 * (k * M2) := by
          have a3 : 3 * N ≤ 8 * (k * M2) := by linarith
          exact_mod_cast a3
        nlinarith [mul_le_mul a1 a2 (by positivity) (by positivity)]
    _ = ∑ q ∈ P, F ((q.1 : ZMod p), (q.2 : ZMod p)) := by
        rw [sum_congr rfl hval, sum_const, hP, card_product, Nat.card_Icc,
          Nat.card_Icc]
        simp
    _ = ∑ q ∈ P.image (fun q : ℕ × ℕ => ((q.1 : ZMod p), (q.2 : ZMod p))), F q :=
        (sum_image hinj).symm
    _ ≤ ∑ q : ZMod p × ZMod p, F q :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => hF0 q

theorem h1_main : ∀ k : ℕ, 5 ≤ k → ∀ (N p : ℕ) [NeZero p], p.Prime →
    k ≤ N → 2 * N < p → p ≤ 4 * N →
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
      (64 * (k : ℝ)) ≤ (N : ℝ) * ((S.card : ℝ) / (N : ℝ)) ^ (k - 1) →
      let δ : ℝ := (S.card : ℝ) / (N : ℝ)
      let g : ZMod p → ℝ := fun x =>
        (if x.val ∈ S then (1 : ℝ) else 0) -
          δ * (if 1 ≤ x.val ∧ x.val ≤ N then 1 else 0)
      (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (k - 1)) ≤
        (1 / (p : ℝ) ^ k) *
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool,
              g (x + ∑ j : Fin (k - 1), if ω j = true then h j else 0) := by
  intro k hk N p _ hp hkN h2N hp4 S hS hfree hth δ g
  have : Fact p.Prime := ⟨hp⟩
  classical
  have hth' : 64 * (k : ℝ) ≤ (N : ℝ) * δ ^ (k - 1) := hth
  clear hth
  obtain ⟨m, hm⟩ : ∃ m, k - 1 = m := ⟨_, rfl⟩
  rw [hm] at hth' ⊢
  have hkm : k = m + 1 := by omega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  clear hm
  have hN0 : 0 < N := by omega
  have hNpos : (0 : ℝ) < N := mod_cast hN0
  have hkpos : (0 : ℝ) < k := mod_cast (by omega : 0 < k)
  have hppos : (0 : ℝ) < p := mod_cast hp.pos
  have hcard : S.card ≤ N := by simpa using Finset.card_le_card hS
  have hδ0 : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) hNpos.le
  have hδ1 : δ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hcard)
  have hpow1 : δ ^ (n + 1) ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hN64R : 64 * (k : ℝ) ≤ N := by nlinarith [pow_nonneg hδ0 (n + 1)]
  have hN64 : 64 * k ≤ N := mod_cast hN64R
  have hδk : δ ^ k = δ ^ (n + 1) * δ := by rw [hkm, pow_succ]
  have hSδ : (S.card : ℝ) = δ * N := by
    show (S.card : ℝ) = (S.card : ℝ) / (N : ℝ) * N
    field_simp
  obtain ⟨A, hA⟩ : ∃ A : ZMod p → ℝ, ∀ y, A y = if y.val ∈ S then (1 : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : ZMod p → ℝ, ∀ y, I y = if 1 ≤ y.val ∧ y.val ≤ N then (1 : ℝ) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hg : ∀ y, g y = A y - δ * I y := fun y => by rw [hA, hI]
  have hA1 : ∀ y, |A y| ≤ 1 := fun y => by
    rw [hA]
    split_ifs <;> simp
  have hI01 : ∀ y, 0 ≤ I y ∧ I y ≤ 1 := fun y => by
    rw [hI]
    split_ifs <;> simp
  have hB1 : ∀ y, |δ * I y| ≤ 1 := fun y => by
    rw [abs_of_nonneg (mul_nonneg hδ0 (hI01 y).1)]
    exact mul_le_one₀ hδ1 (hI01 y).1 (hI01 y).2
  obtain ⟨TA, hTA⟩ : ∃ TA : ℝ, TA =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range k, A (x + (i : ZMod p) * d) := ⟨_, rfl⟩
  obtain ⟨CI, hCI⟩ : ∃ CI : ℝ, CI =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range k, I (x + (i : ZMod p) * d) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℝ, ∀ j, T j =
      Lam ((range k).erase j) (fun i : ℕ => (i : ZMod p)) (j : ZMod p) g
        (fun i => if i < j then A else fun y => δ * I y) := ⟨_, fun _ => rfl⟩
  have htel : TA - δ ^ k * CI = ∑ j ∈ range k, T j := by
    have hB : δ ^ k * CI = ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i ∈ range k, (δ * I (x + (i : ZMod p) * d)) := by
      rw [hCI, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [prod_mul_distrib, prod_const, card_range]
    rw [hB, hTA, ← Finset.sum_sub_distrib]
    have hx : ∀ x : ZMod p,
        (∑ d : ZMod p, ∏ i ∈ range k, A (x + (i : ZMod p) * d)) -
          (∑ d : ZMod p, ∏ i ∈ range k, (δ * I (x + (i : ZMod p) * d))) =
        ∑ j ∈ range k, ∑ d : ZMod p, g (x + (j : ZMod p) * d) *
          ∏ i ∈ (range k).erase j,
            (if i < j then A else fun y => δ * I y) (x + (i : ZMod p) * d) := by
      intro x
      rw [← Finset.sum_sub_distrib, sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [telescope k (fun i => A (x + (i : ZMod p) * d)) (fun i => δ * I (x + (i : ZMod p) * d))]
      refine sum_congr rfl fun j _ => ?_
      rw [hg]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i < j
      · simp only [if_pos h]
      · simp only [if_neg h]
    rw [sum_congr rfl fun x _ => hx x, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hT]
    rfl
  have hTA_le : TA ≤ S.card := by
    rw [hTA]
    calc ∑ x : ZMod p, ∑ d : ZMod p, ∏ i ∈ range k, A (x + (i : ZMod p) * d)
        ≤ ∑ x : ZMod p, A x := by
          refine sum_le_sum fun x _ => ?_
          rw [sum_eq_single (0 : ZMod p)]
          · simp only [mul_zero, add_zero, prod_const, card_range]
            rw [hA]
            split_ifs
            · simp
            · simp [show k ≠ 0 by omega]
          · intro d _ hd
            obtain ⟨i, hi, hiS⟩ := no_ap_mod (by omega) h2N hS hfree x d hd
            exact prod_eq_zero (mem_range.mpr hi) (by rw [hA, if_neg hiS])
          · intro h
            exact absurd (mem_univ _) h
      _ = ((univ.filter (fun x : ZMod p => x.val ∈ S)).card : ℝ) := by
          simp only [hA]
          rw [sum_boole]
      _ ≤ S.card := by
          have hc : (univ.filter (fun x : ZMod p => x.val ∈ S)).card ≤ S.card :=
            card_le_card_of_injOn ZMod.val
              (fun x hx => mem_coe.mpr (Finset.mem_filter.mp (mem_coe.mp hx)).2)
              (ZMod.val_injective p).injOn
          exact_mod_cast hc
  have hCI_ge : 9 * (N : ℝ) ^ 2 / (64 * k) ≤ CI := by
    rw [hCI]
    simp only [hI]
    exact count_lower (by omega) hN64 (by omega)
  have hX : δ ^ k * (N : ℝ) ^ 2 / (8 * k) ≤ ∑ j ∈ range k, |T j| := by
    have h1 : -(∑ j ∈ range k, T j) ≤ ∑ j ∈ range k, |T j| := by
      rw [← Finset.sum_neg_distrib]
      exact sum_le_sum fun j _ => neg_le_abs _
    have h3 : δ * N * (64 * k) ≤ δ ^ k * (N : ℝ) ^ 2 := by
      rw [hδk]
      nlinarith [mul_le_mul_of_nonneg_left hth' (mul_nonneg hδ0 hNpos.le)]
    have h4 : δ * N ≤ δ ^ k * (N : ℝ) ^ 2 / (64 * k) := by
      rw [le_div_iff₀ (by positivity)]
      exact h3
    have h5 : δ ^ k * (9 * (N : ℝ) ^ 2 / (64 * k)) ≤ δ ^ k * CI :=
      mul_le_mul_of_nonneg_left hCI_ge (pow_nonneg hδ0 k)
    have h6 : δ ^ k * (N : ℝ) ^ 2 / (8 * k) =
        δ ^ k * (9 * (N : ℝ) ^ 2 / (64 * k)) - δ ^ k * (N : ℝ) ^ 2 / (64 * k) := by
      field_simp
      ring
    rw [hSδ] at hTA_le
    linarith
  obtain ⟨j, hj, hjle⟩ : ∃ j ∈ range k,
      δ ^ k * (N : ℝ) ^ 2 / (8 * k) / k ≤ |T j| := by
    apply Finset.exists_le_of_sum_le (nonempty_range_iff.mpr (by omega))
    rw [sum_const, card_range, nsmul_eq_mul]
    calc (k : ℝ) * (δ ^ k * (N : ℝ) ^ 2 / (8 * k) / k) = δ ^ k * (N : ℝ) ^ 2 / (8 * k) := by
          field_simp
      _ ≤ _ := hX
  have hbig : δ ^ k / (256 * (k : ℝ) ^ 2) ≤ |T j| / (p : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hp4R : (p : ℝ) ≤ 4 * N := mod_cast hp4
    have hp2 : (p : ℝ) ^ 2 ≤ 16 * (N : ℝ) ^ 2 := by nlinarith
    have h7 : δ ^ k * (N : ℝ) ^ 2 / (8 * k) / k * (256 * (k : ℝ) ^ 2) =
        32 * (δ ^ k * (N : ℝ) ^ 2) := by
      field_simp
      ring
    have h8 := mul_le_mul_of_nonneg_right hjle (by positivity : (0 : ℝ) ≤ 256 * (k : ℝ) ^ 2)
    rw [h7] at h8
    nlinarith [pow_nonneg hδ0 k, mul_le_mul_of_nonneg_left hp2 (pow_nonneg hδ0 k)]
  have hjk : j < k := mem_range.mp hj
  have hgv := gvn (p := p) (ι := ℕ) n ((range k).erase j)
    (by rw [card_erase_of_mem hj, card_range]; omega)
    (fun i : ℕ => (i : ZMod p)) (j : ZMod p) g
    (fun i => if i < j then A else fun y => δ * I y)
    (by
      intro i _ y
      by_cases h : i < j
      · rw [if_pos h]
        exact hA1 y
      · rw [if_neg h]
        exact hB1 y)
    (by
      intro i hi heq
      have hi' := mem_erase.mp hi
      have hik : i < k := mem_range.mp hi'.2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at heq
      exact hi'.1 heq)
  rw [← hT j, ← hkm] at hgv
  calc (δ ^ k / (256 * (k : ℝ) ^ 2)) ^ (2 ^ (n + 1))
      ≤ (|T j| / (p : ℝ) ^ 2) ^ (2 ^ (n + 1)) :=
        pow_le_pow_left₀ (div_nonneg (pow_nonneg hδ0 k) (mul_nonneg (by norm_num) (sq_nonneg _))) hbig _
    _ ≤ cube (n + 1) g / (p : ℝ) ^ k := hgv
    _ = _ := by
        unfold cube
        rw [div_eq_mul_one_div, mul_comm]

end E142GVN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R1.H1 :=
  E142GVN.h1_main
