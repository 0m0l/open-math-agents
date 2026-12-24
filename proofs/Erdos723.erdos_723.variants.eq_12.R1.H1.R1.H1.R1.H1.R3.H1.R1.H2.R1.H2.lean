import OMAReductions.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1
import Mathlib


/- Order 12. Uses the R3 classification adapted from PR 101570 via the parent reduction. -/

open OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1

-- Seed135Trace
namespace Seed135Frame
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma cut_proj (W : Submodule ℝ E) (x y : E) (hy : y ∈ W) :
    inner ℝ (W.starProjection x) y = inner ℝ x y := by
  have h := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal x) y hy
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

lemma cut_trace (W : Submodule ℝ E) (u : Fin 157 → E) (v : E)
    (ht : ∀ y ∈ W, ∑ x, inner ℝ y (u x) * inner ℝ y (u x) =
      12 * inner ℝ y y + inner ℝ y v * inner ℝ y v) :
    ∑ x, inner ℝ (W.starProjection (u x)) (W.starProjection (u x)) =
      12 * (Module.finrank ℝ W : ℝ) + inner ℝ (W.starProjection v) (W.starProjection v) := by
  let b := stdOrthonormalBasis ℝ W
  have parse (x : E) : inner ℝ (W.starProjection x) (W.starProjection x) =
      ∑ i, inner ℝ (b i : E) x * inner ℝ (b i : E) x := by
    let p : W := ⟨_, W.starProjection_apply_mem x⟩
    change inner ℝ p p = _
    rw [← b.sum_inner_mul_inner p p]
    apply sum_congr rfl
    intro i _
    simp only [Submodule.coe_inner, p, real_inner_comm _ (b i : E), cut_proj W x _ (b i).property]
  simp_rw [parse]
  rw [sum_comm]
  have one (i) : inner ℝ (b i : E) (b i : E) = 1 := by
    change inner ℝ (b i) (b i) = _
    simp
  simp_rw [fun i => ht _ (b i).property, one]
  rw [sum_add_distrib]
  simp [mul_comm]

end Seed135Frame

-- Seed135Dominant

/- Reflect a dual vector into the dominant chamber. A negative integral
   pairing lowers squared distance to the all-ones dual vector by at least 2. -/
namespace Seed135Frame

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def bounded_roots (α : Fin n → E) (w : E) : Prop :=
  ∀ c : Fin n → ℤ, let r := ∑ i, (c i : ℝ) • α i
                   inner ℝ r r = 2 → |inner ℝ w r| ≤ 1

private lemma height_vector (α : Fin n → E) (li : LinearIndependent ℝ α) :
    ∃ h : E, ∀ i, inner ℝ h (α i) = 1 := by
  let S := Submodule.span ℝ (Set.range α)
  let b := Module.Basis.span li
  let : FiniteDimensional ℝ S := Module.Finite.of_basis b
  let : CompleteSpace S := FiniteDimensional.complete ℝ S
  let f : S →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.constr ℝ (fun _ => (1:ℝ)))
  let y := (InnerProductSpace.toDual ℝ S).symm f
  refine ⟨y.val, fun i => ?_⟩
  rw [← Module.Basis.coe_span_apply li i]
  change inner ℝ ((InnerProductSpace.toDual ℝ S).symm f) (b i) = 1
  rw [InnerProductSpace.toDual_symm_apply]
  exact b.constr_basis ℝ (fun _ => (1:ℝ)) i

private def mirror (a w : E) := w - (inner ℝ w a) • a

private lemma mirror_norm (a w : E) (ha : inner ℝ a a = 2) :
    inner ℝ (mirror a w) (mirror a w) = inner ℝ w w := by
  simp only [mirror, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, ha, real_inner_comm w a]
  ring

private lemma mirror_bound (α : Fin n → E) (diag : ∀ i, inner ℝ (α i) (α i) = 2)
    (gram : ∀ i j, ∃ k : ℤ, inner ℝ (α i) (α j) = (k:ℝ))
    (w : E) (i : Fin n) (hw : bounded_roots α w) :
    bounded_roots α (mirror (α i) w) := by
  intro c r hr
  choose m hm using fun j => gram j i
  let t : ℤ := ∑ j, c j * m j
  have ht : inner ℝ r (α i) = (t:ℝ) := by
    simp [r, t, sum_inner, real_inner_smul_left, hm]
  let d := fun j => c j - if j = i then t else 0
  have hd : (∑ j, (d j : ℝ) • α j) = mirror (α i) r := by
    simp [mirror, ht, d, sub_smul, Finset.sum_sub_distrib, ite_smul, r]
  specialize hw d
  dsimp only at hw
  rw [hd] at hw
  have eq : inner ℝ (mirror (α i) w) r = inner ℝ w (mirror (α i) r) := by
    simp only [mirror, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm r (α i)]
    ring
  rw [eq]
  exact hw ((mirror_norm _ r (diag i)).trans hr)

theorem dominant (α : Fin n → E) (li : LinearIndependent ℝ α)
    (diag : ∀ i, inner ℝ (α i) (α i) = 2)
    (gram : ∀ i j, ∃ k : ℤ, inner ℝ (α i) (α j) = (k:ℝ))
    (w : E) (mem : w ∈ Submodule.span ℝ (Set.range α))
    (integral : ∀ i, ∃ k : ℤ, inner ℝ w (α i) = (k:ℝ)) :
    ∃ z ∈ Submodule.span ℝ (Set.range α), inner ℝ z z = inner ℝ w w ∧
      (∀ i, ∃ k : ℤ, 0 ≤ k ∧ inner ℝ z (α i) = (k:ℝ)) ∧
      (bounded_roots α w → bounded_roots α z) := by
  obtain ⟨h,hh⟩ := height_vector α li
  obtain ⟨N,hN⟩ := exists_nat_gt (inner ℝ w w + inner ℝ h h - 2*inner ℝ h w)
  induction N generalizing w with
  | zero =>
    have hp := real_inner_self_nonneg (x := w-h)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm h w] at hp
    rw [Nat.cast_zero] at hN
    linarith
  | succ N ih =>
    choose k hk using integral
    by_cases pos : ∀ i, 0 ≤ k i
    · exact ⟨w,mem,rfl,fun i => ⟨k i, pos i, hk i⟩, id⟩
    push Not at pos
    obtain ⟨i,hi⟩ := pos
    let v := mirror (α i) w
    have hv : inner ℝ v v = inner ℝ w w := mirror_norm _ _ (diag i)
    have vm : v ∈ Submodule.span ℝ (Set.range α) :=
      Submodule.sub_mem _ mem (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i)))
    have vi : ∀ j, ∃ m : ℤ, inner ℝ v (α j) = (m:ℝ) := by
      intro j
      obtain ⟨m,hm⟩ := gram i j
      refine ⟨k j - k i * m, ?_⟩
      simp only [v, mirror, inner_sub_left, real_inner_smul_left, hk, hm, Int.cast_sub,
        Int.cast_mul]
    have vn : inner ℝ v v + inner ℝ h h - 2*inner ℝ h v < N := by
      have hki : (k i : ℝ) ≤ -1 := by exact_mod_cast (show k i ≤ -1 by omega)
      rw [hv, show inner ℝ h v = inner ℝ h w - (k i : ℝ) * 1 by
        simp only [v,mirror,inner_sub_right,real_inner_smul_right,hk,hh]]
      rw [Nat.cast_succ] at hN
      linarith
    obtain ⟨z, mz, hz, pz, bz⟩ := ih v vm vi vn
    exact ⟨z,mz,hz.trans hv,pz,bz ∘ mirror_bound α diag gram w i⟩

end Seed135Frame

-- Seed135Height
namespace Seed135Frame
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cut_height (u : Fin 157 → E) (v r : E)
    (hv : inner ℝ v v = 22) (hr : inner ℝ r r = 2) (even : ∃ k : ℤ, inner ℝ v r = 2 * (k:ℝ))
    (hs : ∑ x, u x = (13:ℝ) • v)
    (ht : ∑ x, inner ℝ r (u x) * inner ℝ r (u x) =
      12 * inner ℝ r r + inner ℝ r v * inner ℝ r v)
    (hi : ∀ x, ∃ k : ℤ, inner ℝ r (u x) = k) : |inner ℝ r v| ≤ 2 := by
  have small := real_inner_self_nonneg (x := v - (inner ℝ r v / 2) • r)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm r v, hr, hv] at small
  have bound : |∑ x, inner ℝ r (u x)| ≤ ∑ x, inner ℝ r (u x) * inner ℝ r (u x) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    obtain ⟨k,hk⟩ := hi x
    rw [hk]
    have h : |k| ≤ k*k := by
      rcases le_total k 0 with h|h
      · rw [abs_of_nonpos h]; rcases eq_or_lt_of_le h with h|h
        · simp [h]
        · nlinarith [show k ≤ -1 by omega]
      · rw [abs_of_nonneg h]; nlinarith
    exact_mod_cast h
  rw [← inner_sum, hs, real_inner_smul_right, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<13), ht, hr] at bound
  have low : -7 ≤ inner ℝ r v := by nlinarith
  have high : inner ℝ r v ≤ 7 := by nlinarith
  obtain ⟨k,hk⟩ := even
  rw [real_inner_comm r v] at hk
  rcases le_total (inner ℝ r v) 0 with h|h
  · rw [abs_of_nonpos h] at bound ⊢
    by_contra! hn
    have hk1 : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by linarith)
    have hk2 : (k:ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    nlinarith [mul_nonneg (show 0 ≤ inner ℝ r v + 7 by linarith) (show 0 ≤ -inner ℝ r v - 4 by linarith)]
  · rw [abs_of_nonneg h] at bound ⊢
    by_contra! hn
    have hk1 : 1 < k := by exact_mod_cast (show 1 < (k:ℝ) by linarith)
    have hk2 : 2 ≤ (k:ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    nlinarith [mul_nonneg (show 0 ≤ 7 - inner ℝ r v by linarith) (show 0 ≤ inner ℝ r v - 4 by linarith)]

end Seed135Frame

-- Seed135Budget

namespace Seed135Frame
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The roots in R spend two units each. The remaining projections together pay
for the difference between the first and second moments in direction w. -/
lemma cut_budget (W : Submodule ℝ E) (u : Fin 157 → E) (v w : E)
    (R : Finset (Fin 157)) (hm : ∀ r ∈ R, u r ∈ W)
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hone : ∀ r ∈ R, inner ℝ w (u r) = 1)
    (hw : w ∈ W) (hp : W.starProjection v = (2 : ℝ) • w)
    (hs : ∑ x, u x = (13 : ℝ) • v)
    (ht : ∀ y ∈ W, ∑ x, inner ℝ y (u x) * inner ℝ y (u x) =
      12 * inner ℝ y y + inner ℝ y v * inner ℝ y v)
    (lo : ∀ x, W.starProjection (u x) ≠ 0 →
      inner ℝ w w ≤ inner ℝ (W.starProjection (u x)) (W.starProjection (u x))) :
    let a := inner ℝ w w
    4*a*(14*a - 4*a^2) + 2*(R.card : ℝ) ≤ 12*(Module.finrank ℝ W : ℝ) + 4*a := by
  let a := inner ℝ w w
  have ha : 0 ≤ a := real_inner_self_nonneg
  have project (y : E) : inner ℝ w y = inner ℝ (W.starProjection y) w := by
    rw [cut_proj W y w hw, real_inner_comm]
  have point (x : Fin 157) :
      4*a*(inner ℝ w (u x) - inner ℝ w (u x) * inner ℝ w (u x)) +
        (if x ∈ R then 2 else 0) ≤ inner ℝ (W.starProjection (u x)) (W.starProjection (u x)) := by
    by_cases h : x ∈ R
    · rw [if_pos h, hone x h, Submodule.starProjection_eq_self_iff.mpr (hm x h), hd x h]
      norm_num
    rw [if_neg h, add_zero]
    by_cases hz : W.starProjection (u x) = 0
    · rw [project (u x), hz, inner_zero_left, inner_zero_left]
      norm_num
    apply le_trans _ (lo x hz)
    change _ ≤ a
    nlinarith only [mul_nonneg ha (sq_nonneg (2 * inner ℝ w (u x) - 1))]
  have hv : inner ℝ w v = 2*a := by
    rw [project v, hp, real_inner_smul_left]
  have cost : (∑ x : Fin 157, if x ∈ R then (2 : ℝ) else 0) = 2*(R.card : ℝ) := by
    rw [sum_ite_mem univ R (fun _ => (2 : ℝ)), univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  have total := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib, cost, ← mul_sum, sum_sub_distrib, ← inner_sum, hs, real_inner_smul_right,
    ht w hw, hv, cut_trace W u v ht, hp, real_inner_smul_left, real_inner_smul_right] at total
  dsimp [a] at total ⊢
  linarith only [total]

end Seed135Frame

-- Seed135Cartan

namespace Seed135Frame

open Finset

/-- Central vertex 0, with arms 1, 2–3 and 4–…–(n−1). -/
def eCartan (i j : ℕ) : ℤ :=
  if i = j then 2 else
  if (i = 0 ∧ (j = 1 ∨ j = 2 ∨ j = 4)) ∨ (j = 0 ∧ (i = 1 ∨ i = 2 ∨ i = 4)) ∨
     (i = 2 ∧ j = 3) ∨ (j = 2 ∧ i = 3) ∨
     (4 ≤ i ∧ j = i+1) ∨ (4 ≤ j ∧ i = j+1) then -1 else 0

/-- Integral certificate, with M equal to q times the inverse. -/
private def integralData {n : ℕ} (θ : Fin n → ℤ) (M : Fin n → Fin n → ℤ) (p q : ℤ) : Prop :=
  0 < q ∧ (∀ i, 0 < θ i) ∧ (∑ i, ∑ j, θ i * eCartan i.val j.val * θ j) = 2 ∧
    (∀ i j, ∑ k, eCartan i.val k.val * M k j = if i = j then q else 0) ∧
    (∀ i j, M i j = M j i) ∧ (∀ i j, 0 < M i j) ∧
    (∀ i, p ≤ M i i) ∧ (∀ i, θ i = 1 → M i i = p) ∧
    ((n = 6 ∧ p = 4 ∧ q = 3) ∨ (n = 7 ∧ p = 3 ∧ q = 2) ∨ (n = 8 ∧ ∀ i, 1 < θ i))

set_option maxHeartbeats 2000000 in
private theorem e6_data : integralData (n := 6)
    ![3, 2, 2, 1, 2, 1]
    ![![18, 9, 12, 6, 12, 6],
      ![9, 6, 6, 3, 6, 3],
      ![12, 6, 10, 5, 8, 4],
      ![6, 3, 5, 4, 4, 2],
      ![12, 6, 8, 4, 10, 5],
      ![6, 3, 4, 2, 5, 4]] 4 3 := by
  unfold integralData
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem e7_data : integralData (n := 7)
    ![4, 2, 3, 2, 3, 2, 1]
    ![![24, 12, 16, 8, 18, 12, 6],
      ![12, 7, 8, 4, 9, 6, 3],
      ![16, 8, 12, 6, 12, 8, 4],
      ![8, 4, 6, 4, 6, 4, 2],
      ![18, 9, 12, 6, 15, 10, 5],
      ![12, 6, 8, 4, 10, 8, 4],
      ![6, 3, 4, 2, 5, 4, 3]] 3 2 := by
  unfold integralData
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem e8_data : integralData (n := 8)
    ![6, 3, 4, 2, 5, 4, 3, 2]
    ![![30, 15, 20, 10, 24, 18, 12, 6],
      ![15, 8, 10, 5, 12, 9, 6, 3],
      ![20, 10, 14, 7, 16, 12, 8, 4],
      ![10, 5, 7, 4, 8, 6, 4, 2],
      ![24, 12, 16, 8, 20, 15, 10, 5],
      ![18, 9, 12, 6, 15, 12, 8, 4],
      ![12, 6, 8, 4, 10, 8, 6, 3],
      ![6, 3, 4, 2, 5, 4, 3, 2]] 2 1 := by
  unfold integralData
  decide +kernel

/-- Highest-root coordinates and dual Gram bounds for the three exceptional diagrams. -/
theorem exceptional_data {n : ℕ} (rank : n = 6 ∨ n = 7 ∨ n = 8)
    (C : Fin n → Fin n → ℝ) (gram : ∀ i j, C i j = (eCartan i.val j.val : ℝ)) :
    ∃ (θ : Fin n → ℤ) (D : Fin n → Fin n → ℝ) (a : ℝ),
      (∀ i, 0 < θ i) ∧ (∑ i, ∑ j, (θ i : ℝ) * C i j * θ j) = 2 ∧
      (∀ i j, ∑ k, C i k * D k j = if i = j then 1 else 0) ∧
      (∀ i j, D i j = D j i) ∧ (∀ i j, 0 < D i j) ∧
      (∀ i, a ≤ D i i) ∧ (∀ i, θ i = 1 → D i i = a) ∧
      ((n = 6 ∧ a = 4/3) ∨ (n = 7 ∧ a = 3/2) ∨ (n = 8 ∧ ∀ i, 1 < θ i)) := by
  obtain ⟨θ, M, p, q, cert⟩ : ∃ (θ : Fin n → ℤ) (M : Fin n → Fin n → ℤ) (p q : ℤ),
      integralData θ M p q := by
    rcases rank with rfl | rfl | rfl
    · exact ⟨_, _, _, _, e6_data⟩
    · exact ⟨_, _, _, _, e7_data⟩
    · exact ⟨_, _, _, _, e8_data⟩
  obtain ⟨hq, pos, root, inv, symm, mpos, diag, mins, cases⟩ := cert
  have qr : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨θ, fun i j => (M i j : ℝ) / q, (p : ℝ) / q, pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [gram]
    exact_mod_cast root
  · intro i j
    simp_rw [gram, ← mul_div_assoc, ← Finset.sum_div]
    rw [div_eq_iff qr.ne']
    by_cases h : i = j
    · simpa [h] using congrArg (Int.cast : ℤ → ℝ) (inv i j)
    · simpa [h] using congrArg (Int.cast : ℤ → ℝ) (inv i j)
  · intro i j
    simp only [symm i j]
  · intro i j
    exact div_pos (by exact_mod_cast mpos i j) qr
  · intro i
    exact div_le_div_of_nonneg_right (by exact_mod_cast diag i) qr.le
  · intro i hi
    simp only [mins i hi]
  · rcases cases with ⟨hn, rfl, rfl⟩ | ⟨hn, rfl, rfl⟩ | h
    · exact Or.inl ⟨hn, by norm_num⟩
    · exact Or.inr (Or.inl ⟨hn, by norm_num⟩)
    · exact Or.inr (Or.inr h)


end Seed135Frame

-- Seed135Dual

/- Compute squared length from simple pairings using the inverse Gram matrix.
   A single test root forces a nonzero bounded dominant vector to have exactly
   one nonzero pairing, with both coefficient and pairing equal to one. -/
namespace Seed135Frame
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

private lemma dual_norm_formula (α : Fin n → E) (z : E)
    (mem : z ∈ Submodule.span ℝ (Set.range α)) (k : Fin n → ℤ)
    (hk : ∀ i, inner ℝ z (α i) = (k i:ℝ)) (D : Fin n → Fin n → ℝ)
    (inv : ∀ i j, ∑ l, inner ℝ (α i) (α l) * D l j = if i = j then 1 else 0) :
    inner ℝ z z = ∑ i, (k i:ℝ) * ∑ j, D i j * (k j:ℝ) := by
  have rep : ∀ x ∈ Submodule.span ℝ (Set.range α),
      inner ℝ z x = ∑ i, inner ℝ x (α i) * ∑ j, D i j * (k j:ℝ) := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨t,rfl⟩
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp_rw [← sum_mul, inv]
      simp [hk]
    · simp
    · intro x y _ _ h₁ h₂
      simp only [inner_add_right,inner_add_left,add_mul,sum_add_distrib,h₁,h₂]
    · intro c x _ h₁
      simp only [real_inner_smul_right,real_inner_smul_left,h₁,mul_assoc,mul_sum]
  simpa only [hk] using rep z mem

private lemma test_root (α : Fin n → E) (z : E) (k θ : Fin n → ℤ)
    (hk : ∀ i, inner ℝ z (α i) = (k i:ℝ)) (hθ : ∀ i, 0 < θ i)
    (hr : (∑ i, ∑ j, (θ i:ℝ) * inner ℝ (α i) (α j) * θ j) = 2)
    (nn : ∀ i, 0 ≤ k i) (i : Fin n) (hi : 1 ≤ k i) (bz : bounded_roots α z) :
    θ i = 1 ∧ k i = 1 ∧ ∀ j, j ≠ i → k j = 0 := by
  specialize bz θ
  dsimp only at bz
  have hb := bz (by
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
    convert hr using 1
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (α a) (α b)]
    ring)
  have hu := (abs_le.mp hb).2
  simp only [inner_sum,real_inner_smul_right,hk] at hu
  have b : ∑ j, θ j * k j ≤ 1 := by exact_mod_cast hu
  have pos (j) : 0 ≤ θ j * k j := mul_nonneg (hθ j).le (nn j)
  have lo : 1 ≤ θ i * k i := one_le_mul_of_one_le_of_one_le (hθ i) hi
  have s := sum_erase_add (univ : Finset (Fin n)) (fun j => θ j * k j) (mem_univ i)
  have sn : 0 ≤ ∑ j ∈ univ.erase i, θ j * k j := sum_nonneg fun j _ => pos j
  have t : θ i ≤ θ i * k i := le_mul_of_one_le_right (hθ i).le hi
  have u : k i ≤ θ i * k i := le_mul_of_one_le_left (nn i) (hθ i)
  have := hθ i
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have sj : θ j * k j ≤ ∑ l ∈ univ.erase i, θ l * k l :=
    single_le_sum (f := fun l => θ l * k l) (fun l _ => pos l) (by simp [hj])
  have v : k j ≤ θ j * k j := le_mul_of_one_le_left (nn j) (hθ j)
  have := nn j
  omega

theorem dual_bounds (α : Fin n → E) (li : LinearIndependent ℝ α)
    (diag : ∀ i, inner ℝ (α i) (α i) = 2)
    (gram : ∀ i j, ∃ k : ℤ, inner ℝ (α i) (α j) = (k:ℝ))
    (rank : n = 6 ∨ n = 7 ∨ n = 8)
    (hCartan : ∀ i j, inner ℝ (α i) (α j) = (eCartan i.val j.val : ℝ))
    (w : E) (mem : w ∈ Submodule.span ℝ (Set.range α))
    (integral : ∀ i, ∃ k : ℤ, inner ℝ w (α i) = (k:ℝ)) (hne : w ≠ 0) :
    (n=6 ∧ 4/3 ≤ inner ℝ w w ∧ (bounded_roots α w → inner ℝ w w = 4/3)) ∨
    (n=7 ∧ 3/2 ≤ inner ℝ w w ∧ (bounded_roots α w → inner ℝ w w = 3/2)) ∨
    (n=8 ∧ ¬ bounded_roots α w) := by
  obtain ⟨θ,D,a,hθ,hr,inv,_,dp,lo,eq,cases⟩ :=
    exceptional_data rank (fun i j => inner ℝ (α i) (α j)) hCartan
  obtain ⟨z,mz,nz,hz,bz⟩ := dominant α li diag gram w mem integral
  choose k nn hk using hz
  have norm := nz.symm.trans (dual_norm_formula α z mz k hk D inv)
  obtain ⟨i,hi⟩ : ∃ i, 1 ≤ k i := by
    by_contra! bad
    have zero (i) : k i = 0 := by have := nn i; have := bad i; omega
    apply hne
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    simpa only [zero, Int.cast_zero, zero_mul, sum_const_zero] using norm
  have kr (j) : (0 : ℝ) ≤ k j := by exact_mod_cast nn j
  have ki : (1 : ℝ) ≤ k i := by exact_mod_cast hi
  have lower : a ≤ inner ℝ w w := by
    rw [norm]
    calc
      a ≤ D i i := lo i
      _ ≤ D i i * (k i:ℝ) := le_mul_of_one_le_right (dp i i).le ki
      _ ≤ ∑ j, D i j * (k j:ℝ) := single_le_sum (f := fun j => D i j * (k j:ℝ))
        (fun j _ => mul_nonneg (dp i j).le (kr j)) (mem_univ i)
      _ ≤ (k i:ℝ) * ∑ j, D i j * (k j:ℝ) :=
        le_mul_of_one_le_left (sum_nonneg fun j _ => mul_nonneg (dp i j).le (kr j)) ki
      _ ≤ _ := single_le_sum (f := fun l => (k l:ℝ) * ∑ j, D l j * (k j:ℝ))
        (fun l _ => mul_nonneg (kr l) (sum_nonneg fun j _ =>
          mul_nonneg (dp l j).le (kr j))) (mem_univ i)
  have exact_norm (hw : bounded_roots α w) : θ i = 1 ∧ inner ℝ w w = a := by
    obtain ⟨ti,one,zero⟩ := test_root α z k θ hk hθ hr nn i hi (bz hw)
    have delta (j) : k j = if j = i then 1 else 0 := by
      by_cases h : j = i
      · simp [h, one]
      · simp [h, zero j h]
    exact ⟨ti,by simpa [delta, eq i ti] using norm⟩
  rcases cases with ⟨r,rfl⟩ | ⟨r,rfl⟩ | ⟨r,large⟩
  · exact Or.inl ⟨r,lower,fun hw => (exact_norm hw).2⟩
  · exact Or.inr (Or.inl ⟨r,lower,fun hw => (exact_norm hw).2⟩)
  · exact Or.inr (Or.inr ⟨r,fun hw => (large i).ne (exact_norm hw).1.symm⟩)

end Seed135Frame

-- Seed135Clique

namespace Seed135Frame

open Finset
open scoped Classical

/-- Nine roots would have to form a complete graph with Gram matrix I + J.
That forces nine independent vectors in a space of dimension at most eight. -/
lemma ten_roots {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (W : Submodule ℝ E) (hw : Module.finrank ℝ W ≤ 8)
    (u : Fin 157 → E) (R : Finset (Fin 157)) (hm : ∀ r ∈ R, u r ∈ W)
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hdeg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card)
    (hne : R.Nonempty) : 10 ≤ R.card := by
  by_contra! small
  have clique (r : ↥R) :
      insert r.val (R.filter fun s => inner ℝ (u r) (u s) = 1) = R ∧ 9 ≤ R.card := by
    let N := R.filter fun s => inner ℝ (u r) (u s) = 1
    have noLoop : r.val ∉ N := by
      intro h
      have bad := (mem_filter.mp h).2
      rw [hd r r.property] at bad
      norm_num at bad
    have sub : insert r.val N ⊆ R := insert_subset r.property (filter_subset _ _)
    have size : 9 ≤ (insert r.val N).card := by
      rw [card_insert_of_notMem noLoop]
      exact Nat.succ_le_succ (hdeg r r.property)
    exact ⟨eq_of_subset_of_card_le sub ((show R.card ≤ 9 by omega).trans size), size.trans (card_le_card sub)⟩
  let v : ↥R → W := fun r => ⟨u r, hm r r.property⟩
  have gram (r s : ↥R) : inner ℝ (v r) (v s) = 1 + if r = s then 1 else 0 := by
    change inner ℝ (u r) (u s) = _
    by_cases eq : r = s
    · subst s
      rw [hd r r.property, if_pos rfl]
      norm_num
    · have mem := ((congrArg (fun T : Finset (Fin 157) => s.val ∈ T) (clique r).1).mpr s.property)
      have adj := (mem_insert.mp mem).resolve_left (fun h => eq (Subtype.ext h.symm))
      simpa only [if_neg eq, add_zero] using (mem_filter.mp adj).2
  have independent : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g rel
    have coeff (r : ↥R) : (∑ s, g s) + g r = 0 := by
      have h := congrArg (fun x => inner ℝ (v r) x) rel
      simpa only [inner_sum, real_inner_smul_right, gram, mul_add, sum_add_distrib,
        mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true, inner_zero_right] using h
    have sumZero := Finset.sum_congr (s₁ := univ) (s₂ := univ) rfl (fun r _ => coeff r)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_const_zero, ← add_one_mul] at sumZero
    have hsum := (mul_eq_zero.mp sumZero).resolve_left (by positivity)
    intro i
    simpa only [hsum, zero_add] using coeff i
  have bound := independent.fintype_card_le_finrank.trans hw
  rw [Fintype.card_coe] at bound
  obtain ⟨r, hr⟩ := hne
  exact (show ¬ (9 ≤ 8) by decide) ((clique ⟨r, hr⟩).2.trans bound)


end Seed135Frame

-- Seed135Lattice
namespace Seed135Frame
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma cut_integral (u : Fin 157 → E) (v : E) (R : Finset (Fin 157))
    (hint : ∀ x, ∀ r ∈ R, ∃ k : ℤ, inner ℝ (u x) (u r) = k)
    (hv : ∀ r ∈ R, inner ℝ v (u r) = 2)
    (y : E) (hy : y ∈ AddSubgroup.closure (u '' (R : Set (Fin 157)))) :
    (∀ x, ∃ k : ℤ, inner ℝ (u x) y = k) ∧ ∃ k : ℤ, inner ℝ v y = 2 * (k : ℝ) := by
  have extend (z : E) (a : ℝ)
      (hz : ∀ r ∈ R, ∃ k : ℤ, inner ℝ z (u r) = a * (k : ℝ)) :
      ∃ k : ℤ, inner ℝ z y = a * (k : ℝ) := by
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨r, hr, rfl⟩
      exact hz r hr
    · exact ⟨0, by simp⟩
    · rintro x w _ _ ⟨i,hi⟩ ⟨j,hj⟩
      exact ⟨i+j, by rw [inner_add_right, hi, hj, Int.cast_add, mul_add]⟩
    · rintro x _ ⟨i,hi⟩
      exact ⟨-i, by rw [inner_neg_right, hi, Int.cast_neg, mul_neg]⟩
  constructor
  · intro x
    simpa only [one_mul] using extend (u x) 1 (by simpa only [one_mul] using hint x)
  · exact extend v 2 (fun r hr => ⟨1, by simp [hv r hr]⟩)

lemma cut_comb {n : ℕ} (α : Fin n → E) (G : AddSubgroup E)
    (h : ∀ i, α i ∈ G) (c : Fin n → ℤ) : ∑ i, (c i : ℝ) • α i ∈ G := by
  apply G.sum_mem
  intro i _
  rw [Int.cast_smul_eq_zsmul ℝ (c i) (α i)]
  exact G.zsmul_mem (h i) (c i)

end Seed135Frame

-- Seed135Exceptional
namespace Seed135Frame
open Finset
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
open scoped Classical

lemma no_exceptional {n : ℕ}
    (u : Fin 157 → E) (v : E) (R : Finset (Fin 157))
    (hne : R.Nonempty)
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hdeg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card)
    (hint : ∀ x, ∀ r ∈ R, ∃ k : ℤ, inner ℝ (u x) (u r) = k)
    (hv : ∀ r ∈ R, inner ℝ v (u r) = 2)
    (hvv : inner ℝ v v = 22)
    (hs : ∑ x, u x = (13:ℝ) • v)
    (ht : ∀ y ∈ Submodule.span ℝ (u '' (R : Set (Fin 157))),
      ∑ x, inner ℝ y (u x) * inner ℝ y (u x) =
      12 * inner ℝ y y + inner ℝ y v * inner ℝ y v)
    (α : Fin n → E) (li : LinearIndependent ℝ α)
    (lat : ∀ i, α i ∈ AddSubgroup.closure (u '' (R : Set (Fin 157))))
    (span : Submodule.span ℝ (Set.range α) = Submodule.span ℝ (u '' (R : Set (Fin 157))))
    (rank : n = 6 ∨ n = 7 ∨ n = 8)
    (hc : ∀ i j, inner ℝ (α i) (α j) = (eCartan i.val j.val : ℝ)) : False := by
  let W := Submodule.span ℝ (Set.range α)
  have dim : Module.finrank ℝ W = n := by
    simpa [W] using finrank_span_eq_card li
  have hm (r) (hr : r ∈ R) : u r ∈ W := by
    unfold W
    rw [span]
    exact Submodule.subset_span ⟨r,hr,rfl⟩
  have ma (i) : α i ∈ W := Submodule.subset_span (Set.mem_range_self i)
  rw [← span] at ht
  have ten := ten_roots W (by rw [dim]; omega) u R hm hd hdeg hne
  let w := (1/2:ℝ) • W.starProjection v
  have mw : w ∈ W := W.smul_mem _ (W.starProjection_apply_mem v)
  have pair (y : E) (hy : y ∈ W) : inner ℝ w y = 1/2 * inner ℝ v y := by
    unfold w
    rw [real_inner_smul_left, cut_proj W v y hy]
  have one (r) (hr : r ∈ R) : inner ℝ w (u r) = 1 := by
    rw [pair _ (hm r hr), hv r hr]; norm_num
  have nz : w ≠ 0 := by
    obtain ⟨r,hr⟩ := hne
    intro eq
    simpa [eq] using one r hr
  have iw (i) : ∃ k : ℤ, inner ℝ w (α i) = k := by
    obtain ⟨k,hk⟩ := (cut_integral u v R hint hv _ (lat i)).2
    exact ⟨k, by rw [pair _ (ma i), hk]; ring⟩
  have br : bounded_roots α w := by
    intro c r hr
    have mr : r ∈ W := W.sum_mem fun i _ => W.smul_mem _ (ma i)
    obtain ⟨ir,ev⟩ := cut_integral u v R hint hv r (cut_comb α _ lat c)
    have height := cut_height u v r hvv hr ev hs (ht r mr)
      (fun x => by rw [real_inner_comm (u x) r]; exact ir x)
    rw [pair _ mr, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2), real_inner_comm r v]
    linarith
  have dual := dual_bounds α li (fun i => by rw [hc]; simp [eCartan])
    (fun i j => ⟨_,hc i j⟩) rank hc
  have shape : (n = 6 ∧ inner ℝ w w = 4/3) ∨ (n = 7 ∧ inner ℝ w w = 3/2) := by
    rcases dual w mw iw nz with ⟨h,_,e⟩|⟨h,_,e⟩|⟨_,e⟩
    · exact .inl ⟨h,e br⟩
    · exact .inr ⟨h,e br⟩
    · exact (e br).elim
  have bp := cut_budget W u v w R hm hd one mw
    (by simp [w, smul_smul]) hs ht (by
      intro x hx
      have ix (i) : ∃ k : ℤ, inner ℝ (W.starProjection (u x)) (α i) = k := by
        rw [cut_proj _ _ _ (ma i)]
        exact (cut_integral u v R hint hv _ (lat i)).1 x
      rcases dual _ (W.starProjection_apply_mem _) ix hx with ⟨h,t,_⟩|⟨h,t,_⟩|⟨h,_⟩ <;>
        rcases shape with ⟨e,d⟩|⟨e,d⟩ <;> first | omega | exact d.le.trans t)
  dsimp only at bp
  have tr : (10:ℝ) ≤ R.card := by exact_mod_cast ten
  rcases shape with ⟨e,d⟩|⟨e,d⟩ <;> rw [dim,e,d] at bp <;> norm_num at bp <;> linarith

end Seed135Frame

-- Seed135Frame
/- Adapted from the Left to Solve R3 reduction (PR 101570).
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Standalone check with the original H2 definition and dimension-independent
   helpers. The new seed has deficiency 22 and the frame uses 147 = 135+12. -/
namespace Seed135Frame
open Finset
open scoped BigOperators
/-- Extend every 135-block seed avoiding degree twelve to 136 blocks while retaining every old block. -/
def H2 : Prop :=
  ∀ S : Finset (Finset (Fin 157)), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
      (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c

section Incidence

lemma card_inter_one_of_existsUnique {S : Finset (Finset (Fin 157))}
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c)
    {b c : Finset (Fin 157)} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c) :
    (b ∩ c).card = 1 := by
  apply Finset.card_eq_one_iff_existsUnique.mpr
  simpa using hmeet b hb c hc hbc

lemma joined_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ((S.filter (x ∈ ·)).biUnion fun L => L.erase x).card = 12 * (S.filter (x ∈ ·)).card := by
  classical
  have hdisj : ((S.filter (x ∈ ·)) : Set (Finset (Fin 157))).PairwiseDisjoint
      fun L => L.erase x := by
    intro L hL M hM hne
    have hL' := mem_filter.mp hL
    have hM' := mem_filter.mp hM
    apply disjoint_left.mpr
    intro z hzL hzM
    have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hL'.1 M hM'.1 hne)
    exact (mem_erase.mp hzL).1 (h1.unique
      (mem_inter.mpr ⟨(mem_erase.mp hzL).2, (mem_erase.mp hzM).2⟩)
      (mem_inter.mpr ⟨hL'.2, hM'.2⟩))
  rw [card_biUnion hdisj]
  have h12 : ∀ L ∈ S.filter (x ∈ ·), (L.erase x).card = 12 := fun L hL => by
    have hL' := mem_filter.mp hL
    rw [card_erase_of_mem hL'.2, hsize L hL'.1]
  rw [sum_congr rfl h12, sum_const, smul_eq_mul, mul_comm]

lemma deg_le_13 (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (S.filter (x ∈ ·)).card ≤ 13 := by
  have hsub : ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) ⊆ univ.erase x := by
    intro y hy
    rcases mem_biUnion.mp hy with ⟨L, _, hyL⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hyL).1, mem_univ _⟩
  have hle := card_le_card hsub
  rw [joined_card S hsize hmeet x, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hle
  omega

lemma holes_eq_sdiff (S : Finset (Finset (Fin 157))) (x : Fin 157) :
    univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) =
      univ \ insert x ((S.filter (x ∈ ·)).biUnion fun L => L.erase x) := by
  ext y
  simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_biUnion, mem_erase,
    not_or, not_exists, not_and]
  constructor
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL _ hyL => hno L hL.1 hL.2 hyL⟩
  · rintro ⟨hyx, hno⟩
    exact ⟨hyx, fun L hL hxL hyL => hno L ⟨hL, hxL⟩ hyx hyL⟩

lemma holes_card (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    (univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card =
      12 * (13 - (S.filter (x ∈ ·)).card) := by
  rw [holes_eq_sdiff, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hnot : x ∉ (S.filter (x ∈ ·)).biUnion fun L => L.erase x := by simp
  rw [card_insert_of_notMem hnot, joined_card S hsize hmeet x]
  have hle := deg_le_13 S hsize hmeet x
  omega

lemma sum_deg_eq (S : Finset (Finset (Fin 157))) (hsize : ∀ b ∈ S, b.card = 13) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card = 13 * S.card := by
  simp_rw [card_filter]
  rw [sum_comm]
  have hL : ∀ L ∈ S, (∑ x : Fin 157, if x ∈ L then 1 else 0) = 13 := fun L hL => by
    rw [← card_filter, filter_mem_eq_inter, univ_inter, hsize L hL]
  rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]

lemma sum_deg_mul_pred_eq (S : Finset (Finset (Fin 157)))
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
      S.card * (S.card - 1) := by
  classical
  have hmul_sub : ∀ n : ℕ, n * (n - 1) = n * n - n := fun n => by
    rw [Nat.mul_sub_left_distrib, mul_one]
  have h1 : ∀ x : Fin 157,
      (S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) =
        ∑ p ∈ S.offDiag, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0 := by
    intro x
    rw [hmul_sub, ← offDiag_card, ← card_filter]
    congr 1
    ext ⟨L, M⟩
    simp only [mem_offDiag, mem_filter]
    tauto
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ p ∈ S.offDiag, (∑ x : Fin 157, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0) = 1 := by
    rintro ⟨L, M⟩ hp
    obtain ⟨hL, hM, hne⟩ := mem_offDiag.mp hp
    have hcard : (∑ x : Fin 157, if x ∈ L ∧ x ∈ M then 1 else 0) = (L ∩ M).card := by
      rw [← card_filter]
      congr 1; ext x; simp
    rw [hcard, hmeet L hL M hM hne]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_one, offDiag_card, hmul_sub]

lemma sum_delta_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) = 286 := by
  have hsum := sum_deg_eq S hsize
  rw [hcard] at hsum
  have hle : ∀ x : Fin 157, (S.filter (x ∈ ·)).card ≤ 13 := deg_le_13 S hsize hmeet
  have hadd : (∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card)) +
      ∑ x : Fin 157, (S.filter (x ∈ ·)).card = ∑ _x : Fin 157, 13 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel (hle x)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hadd
  omega

lemma sum_delta_sq_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 = 748 := by
  have h1 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ)) = 13 * 135 := by
    exact_mod_cast (hcard ▸ sum_deg_eq S hsize)
  have h2 : (∑ x : Fin 157, ((S.filter (x ∈ ·)).card : ℤ) *
      (((S.filter (x ∈ ·)).card : ℤ) - 1)) = 135 * 134 := by
    have hn := sum_deg_mul_pred_eq S hmeet
    rw [hcard] at hn
    have hcast : ∀ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ) =
        ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      cases h : (S.filter (x ∈ ·)).card with
      | zero => simp
      | succ k => push_cast; ring
    have hz : (∑ x : Fin 157, (((S.filter (x ∈ ·)).card * ((S.filter (x ∈ ·)).card - 1) : ℕ) : ℤ)) =
        ((135 * 134 : ℕ) : ℤ) := by exact_mod_cast hn
    simp_rw [hcast] at hz
    simpa using hz
  have hsq : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 748 := by
    have hterm : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 =
        169 - 25 * ((S.filter (x ∈ ·)).card : ℤ) +
          ((S.filter (x ∈ ·)).card : ℤ) * (((S.filter (x ∈ ·)).card : ℤ) - 1) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      rw [Nat.cast_sub hle]
      push_cast
      ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  exact_mod_cast hsq

lemma sum_delta_excess_eq (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 176 := by
  have h1 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 286 := by
    exact_mod_cast sum_delta_eq S hcard hsize hmeet
  have h2 : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2) = 748 := by
    exact_mod_cast sum_delta_sq_eq S hcard hsize hmeet
  have hterm : ∀ x : Fin 157,
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) * (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) =
      ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) ^ 2 -
        2 * ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := fun _ => by ring
  simp_rw [hterm, sum_sub_distrib, ← mul_sum]
  linarith

lemma hole_delta_sum (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) (x : Fin 157) :
    ∑ y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L),
        (13 - (S.filter (y ∈ ·)).card) =
      (13 - (S.filter (x ∈ ·)).card) * (34 - (13 - (S.filter (x ∈ ·)).card)) := by
  classical
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  let D := S.filter (x ∈ ·)
  let Bbar := S.filter (x ∉ ·)
  have hBbar : Bbar.card = 135 - D.card := by
    have hdisj : Disjoint D Bbar := disjoint_left.mpr fun L h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : D ∪ Bbar = S := by ext L; simp only [D, Bbar, mem_union, mem_filter]; tauto
    have h := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hcard] at h
    omega
  have hsum_deg : ∑ y ∈ H, (S.filter (y ∈ ·)).card =
      (13 - D.card) * Bbar.card := by
    have h1 : ∀ y ∈ H, (S.filter (y ∈ ·)).card = ∑ L ∈ Bbar, if y ∈ L then 1 else 0 := by
      intro y hy
      rw [← card_filter]
      congr 1
      ext L
      simp only [mem_filter, Bbar]
      have hy' := (mem_filter.mp hy).2
      constructor
      · rintro ⟨hLS, hyL⟩
        exact ⟨⟨hLS, fun hxL => hy'.2 L hLS hxL hyL⟩, hyL⟩
      · rintro ⟨⟨hLS, _⟩, hyL⟩
        exact ⟨hLS, hyL⟩
    rw [sum_congr rfl h1, sum_comm]
    have hL : ∀ L ∈ Bbar, (∑ y ∈ H, if y ∈ L then 1 else 0) = 13 - D.card := by
      intro L hL
      obtain ⟨hLS, hxL⟩ := mem_filter.mp hL
      have hcard_eq : (∑ y ∈ H, if y ∈ L then 1 else 0) = (L ∩ H).card := by
        rw [← card_filter]; congr 1; ext y; simp [and_comm]
      rw [hcard_eq]
      let J := D.biUnion fun M => M.erase x
      have hdisj : (D : Set (Finset (Fin 157))).PairwiseDisjoint fun M => L ∩ M.erase x := by
        intro M hM K hK hne
        have hM' := mem_filter.mp hM
        have hK' := mem_filter.mp hK
        apply disjoint_left.mpr
        intro z hzM hzK
        have h1 := card_eq_one_iff_existsUnique.mp (hmeet M hM'.1 K hK'.1 hne)
        exact (mem_erase.mp (mem_inter.mp hzM).2).1 (h1.unique
          (mem_inter.mpr ⟨(mem_erase.mp (mem_inter.mp hzM).2).2,
            (mem_erase.mp (mem_inter.mp hzK).2).2⟩)
          (mem_inter.mpr ⟨hM'.2, hK'.2⟩))
      have hLJ : (L ∩ J).card = D.card := by
        rw [inter_biUnion, card_biUnion hdisj]
        have heach : ∀ M ∈ D, (L ∩ M.erase x).card = 1 := fun M hM => by
          have hM' := mem_filter.mp hM
          have e : L ∩ M.erase x = L ∩ M := by
            ext z; by_cases hz : z = x
            · subst hz; simp [hxL]
            · simp [hz]
          rw [e]
          exact hmeet L hLS M hM'.1 (fun h => hxL (h ▸ hM'.2))
        rw [sum_congr rfl heach, sum_const, smul_eq_mul, mul_one]
      have hLH : L ∩ H = L \ J := by
        ext z
        simp only [mem_inter, mem_sdiff, H, J, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_erase, not_exists, not_and]
        constructor
        · rintro ⟨hzL, hzx, hno⟩
          exact ⟨hzL, fun M hM _ hzM => hno M (mem_filter.mp hM).1 (mem_filter.mp hM).2 hzM⟩
        · rintro ⟨hzL, hno⟩
          have hzx : z ≠ x := fun h => hxL (h ▸ hzL)
          exact ⟨hzL, hzx, fun M hMS hxM hzM => hno M (mem_filter.mpr ⟨hMS, hxM⟩) hzx hzM⟩
      rw [hLH]
      have hsplit := card_sdiff_add_card_inter L J
      rw [hLJ, hsize L hLS] at hsplit
      omega
    rw [sum_congr rfl hL, sum_const, smul_eq_mul, mul_comm]
  have hle : ∀ y ∈ H, (S.filter (y ∈ ·)).card ≤ 13 := fun y _ => deg_le_13 S hsize hmeet y
  have hadd : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) +
      ∑ y ∈ H, (S.filter (y ∈ ·)).card = 13 * H.card := by
    rw [← sum_add_distrib, show (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card + (S.filter (y ∈ ·)).card)) =
      ∑ _y ∈ H, 13 from sum_congr rfl fun y hy => Nat.sub_add_cancel (hle y hy),
      sum_const, smul_eq_mul, mul_comm]
  have hHcard : H.card = 12 * (13 - D.card) := holes_card S hsize hmeet x
  have hDle : D.card ≤ 13 := deg_le_13 S hsize hmeet x
  rw [hsum_deg, hBbar, hHcard] at hadd
  -- Arithmetic: sum + (13 - D) * (135 - D) = 156 * (13 - D)
  have hgoal : (∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card)) + (13 - D.card) * (135 - D.card) =
      (13 - D.card) * (34 - (13 - D.card)) + (13 - D.card) * (135 - D.card) := by
    rw [hadd]
    zify [hDle, show D.card ≤ 135 by omega, show 13 - D.card ≤ 34 by omega]
    ring
  exact Nat.add_right_cancel hgoal

lemma hole_delta_ge_two (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {x y : Fin 157} (hy : y ∈ univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)) :
    2 ≤ 13 - (S.filter (y ∈ ·)).card := by
  have hle := deg_le_13 S hsize hmeet y
  have hne12 := hno12 y
  have hne13 : (S.filter (y ∈ ·)).card ≠ 13 := by
    intro h13
    have h0 := holes_card S hsize hmeet y
    rw [h13] at h0
    simp only [Nat.sub_self, mul_zero, card_eq_zero] at h0
    have hx_in : x ∈ univ.filter (fun z : Fin 157 => z ≠ y ∧ ∀ L ∈ S, y ∈ L → z ∉ L) := by
      have hy' := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_univ _, hy'.1.symm, fun L hLS hyL hxL => hy'.2 L hLS hxL hyL⟩
    rw [h0] at hx_in
    exact notMem_empty x hx_in
  omega

lemma delta_le_10 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    13 - (S.filter (x ∈ ·)).card ≤ 10 := by
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have hsum := hole_delta_sum S hcard hsize hmeet x
  have hlb : 2 * H.card ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) := by
    calc 2 * H.card = ∑ _y ∈ H, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) :=
        sum_le_sum fun y hy => hole_delta_ge_two S hsize hmeet hno12 hy
  rw [hsum, holes_card S hsize hmeet x] at hlb
  by_contra hgt
  push Not at hgt
  have h1 : 13 - (S.filter (x ∈ ·)).card ≤ 13 := Nat.sub_le _ _
  have h2 : 13 - (S.filter (x ∈ ·)).card ≤ 34 := by omega
  zify [h2] at hlb
  nlinarith

lemma card_roots_ge_57 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    57 ≤ (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let X := univ.filter (fun x : Fin 157 => 3 ≤ 13 - (S.filter (x ∈ ·)).card)
  have hsum1 : 2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) = 286 := by
    have htot : (∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ)) = 286 := by
      exact_mod_cast sum_delta_eq S hcard hsize hmeet
    rw [← htot]
    have hpart : ∀ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        (if x ∈ R then 2 else 0) + (if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) := by
      intro x
      have hle := deg_le_13 S hsize hmeet x
      have hne12 := hno12 x
      by_cases h11 : (S.filter (x ∈ ·)).card = 11
      · have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, h11⟩
        have hxX : x ∉ X := by simp [X, h11]
        simp [hxR, hxX, h11]
      · have hxR : x ∉ R := by simp [R, h11]
        by_cases h13 : (S.filter (x ∈ ·)).card = 13
        · have hxX : x ∉ X := by simp [X, h13]
          simp [hxR, hxX, h13]
        · have hxX : x ∈ X := by simp [X]; omega
          simp [hxR, hxX]
    have hsplit : ∑ x : Fin 157, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) =
        2 * (R.card : ℤ) + ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
      have hRsum : (∑ x : Fin 157, if x ∈ R then (2 : ℤ) else 0) = 2 * (R.card : ℤ) := by
        rw [← sum_subset (subset_univ R) (fun x _ hx => if_neg hx),
          sum_congr rfl (fun x hx => if_pos hx), sum_const, nsmul_eq_mul]; ring
      have hXsum : (∑ x : Fin 157, if x ∈ X then ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) else 0) =
          ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
        rw [← sum_subset (subset_univ X) (fun x _ hx => if_neg hx)]
        exact sum_congr rfl fun x hx => if_pos hx
      rw [sum_congr rfl fun x _ => hpart x, sum_add_distrib, hRsum, hXsum]
    linarith
  have hsumW : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 2) = 176 := by
    have htot := sum_delta_excess_eq S hcard hsize hmeet
    rw [← htot, ← sum_subset (subset_univ X)]
    intro x _ hxX
    have hle := deg_le_13 S hsize hmeet x
    have hne12 := hno12 x
    simp only [X, mem_filter, mem_univ, true_and, not_le] at hxX
    have h02 : 13 - (S.filter (x ∈ ·)).card = 0 ∨ 13 - (S.filter (x ∈ ·)).card = 2 := by omega
    rcases h02 with h | h <;> simp [h]
  have hdiff : 0 ≤ ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) := by
    apply sum_nonneg
    intro x hx
    have hge : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
    apply mul_nonneg <;> omega
  have hrel : ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) *
      (((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) - 3) =
      176 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hsumW, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have big : ∃ x ∈ X, 4 ≤ 13 - (S.filter (x ∈ ·)).card := by
    by_contra! h
    have hall : ∀ x ∈ X, 13 - (S.filter (x ∈ ·)).card = 3 := by
      intro x hx
      have hl : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      have := h x hx
      omega
    have he : (∑ _x ∈ X, (3 : ℤ)) = 176 := by
      rw [← hsumW]
      apply sum_congr rfl
      intro x hx
      rw [hall x hx]
      norm_num
    rw [sum_const, nsmul_eq_mul] at he
    omega
  obtain ⟨p,hp,hfour⟩ := big
  have gap : (4 : ℤ) ≤ 176 - ∑ x ∈ X, ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ) := by
    rw [← hrel]
    refine le_trans ?_ (single_le_sum ?_ hp)
    · have ha : (4 : ℤ) ≤ ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℤ) := by exact_mod_cast hfour
      nlinarith
    · intro x hx
      have hl : 3 ≤ 13 - (S.filter (x ∈ ·)).card := (mem_filter.mp hx).2
      apply mul_nonneg <;> omega
  change 57 ≤ R.card
  omega

lemma root_deg_ge_8 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    8 ≤ (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let HR := H.filter (fun y => (S.filter (y ∈ ·)).card = 11)
  let HX := H.filter (fun y => (S.filter (y ∈ ·)).card ≠ 11)
  have hsum := hole_delta_sum S hcard hsize hmeet r
  have hHcard := holes_card S hsize hmeet r
  rw [hr] at hsum hHcard
  change ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) = (13 - 11) * (34 - (13 - 11)) at hsum
  change H.card = 12 * (13 - 11) at hHcard
  have hXge : ∀ y ∈ HX, 3 ≤ 13 - (S.filter (y ∈ ·)).card := by
    intro y hy
    have h1 := hole_delta_ge_two S hsize hmeet hno12 (mem_filter.mp hy).1
    have h2 : (S.filter (y ∈ ·)).card ≠ 11 := (mem_filter.mp hy).2
    have h3 := deg_le_13 S hsize hmeet y
    omega
  have hsplit : ∑ y ∈ H, (13 - (S.filter (y ∈ ·)).card) =
      (∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card)) + ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) :=
    (sum_filter_add_sum_filter_not H (fun y => (S.filter (y ∈ ·)).card = 11) _).symm
  have hHRsum : ∑ y ∈ HR, (13 - (S.filter (y ∈ ·)).card) = 2 * HR.card := by
    have h2 : ∀ y ∈ HR, 13 - (S.filter (y ∈ ·)).card = 2 := fun y hy => by
      have := (mem_filter.mp hy).2; omega
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  have hHXsum : 3 * HX.card ≤ ∑ y ∈ HX, (13 - (S.filter (y ∈ ·)).card) := by
    calc 3 * HX.card = ∑ _y ∈ HX, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum hXge
  have hcards : HR.card + HX.card = H.card := by
    have hdisj : Disjoint HR HX := disjoint_left.mpr fun y h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
    have hunion : HR ∪ HX = H := by ext y; simp only [HR, HX, mem_union, mem_filter]; tauto
    rw [← card_union_of_disjoint hdisj, hunion]
  have heqHR : HR = univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s; simp only [HR, H, mem_filter, mem_univ, true_and]; tauto
  rw [← heqHR]
  omega

end Incidence

section EuclideanFrame

lemma exists_frame_135 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) :
    ∃ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      Module.finrank ℝ V = 22 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 22 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0) := by
  classical
  -- Linear map A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L // L ∈ S} → ℝ)
  let A : EuclideanSpace ℝ (Fin 157) →ₗ[ℝ] ({L : Finset (Fin 157) // L ∈ S} → ℝ) :=
    { toFun := fun w L => ∑ p ∈ L.1, w.ofLp p
      map_add' := fun x y => by ext L; simp [sum_add_distrib]
      map_smul' := fun c x => by ext L; simp [mul_sum] }
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := LinearMap.ker A
  -- Point degree vector r and deficiency vector delta in ℝ
  let r : Fin 157 → ℝ := fun p => ((S.filter (p ∈ ·)).card : ℝ)
  let delta : Fin 157 → ℝ := fun p => ((13 - (S.filter (p ∈ ·)).card : ℕ) : ℝ)
  have hdelta_eq : ∀ p, delta p = 13 - r p := fun p => by
    simp only [delta, r]
    rw [Nat.cast_sub (deg_le_13 S hsize hmeet p)]
    norm_num
  have hsum_r_block : ∀ L ∈ S, ∑ p ∈ L, r p = 147 := by
    intro L hL
    have hr_sum : ∑ p ∈ L, (S.filter (p ∈ ·)).card = 147 := by
      have h1 : ∀ p ∈ L, (S.filter (p ∈ ·)).card = ∑ M ∈ S, if p ∈ M then 1 else 0 := fun p _ => by
        rw [card_filter]
      rw [sum_congr rfl h1, sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then 1 else 0) = if M = L then 13 else 1 := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then 1 else 0) = (L ∩ M).card := by
          rw [← card_filter]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; simp [hsize M hM]
        · simp [hML, hmeet L hL M hM (Ne.symm hML)]
      rw [sum_congr rfl hM]
      have hsplit : ∑ M ∈ S, (if M = L then (13 : ℕ) else 1) = 12 + S.card := by
        have h1 : ∀ M ∈ S, (if M = L then (13 : ℕ) else 1) = (if M = L then 12 else 0) + 1 :=
          fun M _ => by split_ifs <;> rfl
        rw [sum_congr rfl h1, sum_add_distrib, sum_ite_eq', if_pos hL, sum_const, smul_eq_mul, mul_one]
      rw [hsplit, hcard]
    have hcast : ((∑ p ∈ L, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = 147 := by exact_mod_cast hr_sum
    simpa [r] using hcast
  have hsum_r_L : ∀ L ∈ S, ∑ p ∈ L, r p = 147 := hsum_r_block
  -- Surjectivity of A gives finrank ℝ V = 22
  have hA_surj : Function.Surjective A := by
    intro b
    let sB : ℝ := ∑ L : {L // L ∈ S}, b L
    let w : EuclideanSpace ℝ (Fin 157) :=
      WithLp.toLp 2 (fun p : Fin 157 =>
        (1 / 12 : ℝ) * (∑ L : {L // L ∈ S}, if p ∈ L.1 then b L else 0) -
          (1 / 1764 : ℝ) * sB * r p)
    refine ⟨w, ?_⟩
    ext ⟨L, hL⟩
    change ∑ p ∈ L, ((1 / 12 : ℝ) * (∑ M : {M // M ∈ S}, if p ∈ M.1 then b M else 0) -
      (1 / 1764 : ℝ) * sB * r p) = b ⟨L, hL⟩
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hswap : ∑ p ∈ L, ∑ M : {M // M ∈ S}, (if p ∈ M.1 then b M else 0) =
        ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro M _
      have hcard' : (∑ p ∈ L, if p ∈ M.1 then b M else 0) = ((L ∩ M.1).card : ℝ) * b M := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
      rw [hcard']
      by_cases hML : M.1 = L
      · simp [hML, hsize L hL]
      · simp [hML, hmeet L hL M.1 M.2 (Ne.symm hML)]
    rw [hswap]
    have hsplit : ∑ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
        12 * b ⟨L, hL⟩ + sB := by
      have h1 : ∀ M : {M // M ∈ S}, (if M.1 = L then 13 * b M else b M) =
          (if M = ⟨L, hL⟩ then 12 * b M else 0) + b M := by
        intro M
        by_cases h : M = ⟨L, hL⟩
        · subst h; simp; ring
        · have hne : M.1 ≠ L := fun h1 => h (Subtype.ext h1)
          simp [h, hne]
      simp_rw [h1, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rfl
    rw [hsplit]
    ring
  have hfinrank_V : Module.finrank ℝ V = 22 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A
    have hrange : LinearMap.range A = ⊤ := LinearMap.range_eq_top.mpr hA_surj
    have htop : Module.finrank ℝ (LinearMap.range A) = 135 := by
      rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe, hcard]
    have hdom : Module.finrank ℝ (EuclideanSpace ℝ (Fin 157)) = 157 := by
      rw [finrank_euclideanSpace_fin]
    have hker : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ V := rfl
    omega
  -- Construct y0 = 1 - (13/147) r in V
  let y0 : EuclideanSpace ℝ (Fin 157) := WithLp.toLp 2 (fun p => 1 - (13 / 147 : ℝ) * r p)
  have hy0_V : y0 ∈ V := by
    change A y0 = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (1 - (13 / 147 : ℝ) * r p) = 0
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL, ← mul_sum, hsum_r_L L hL]
    norm_num
  have hsum_r : ∑ p : Fin 157, r p = 13 * 135 := by
    have h := sum_deg_eq S hsize; rw [hcard] at h
    have hcast : ((∑ p : Fin 157, (S.filter (p ∈ ·)).card : ℕ) : ℝ) = ((13 * 135 : ℕ) : ℝ) := by
      exact_mod_cast h
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hcast
    exact hcast
  have hsum_r_sq : ∑ p : Fin 157, r p ^ 2 = 135 * 147 := by
    have h2 := sum_deg_mul_pred_eq S hmeet; rw [hcard] at h2
    have hz1 : (∑ p : Fin 157, r p) = 13 * 135 := hsum_r
    have hz2 : ∑ p : Fin 157, r p * (r p - 1) = 135 * 134 := by
      have hcast : ∀ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ) =
          r p * (r p - 1) := by
        intro p; simp only [r]
        cases h : (S.filter (p ∈ ·)).card with
        | zero => simp
        | succ k => push_cast; ring
      have hr2 : (∑ p : Fin 157, (((S.filter (p ∈ ·)).card * ((S.filter (p ∈ ·)).card - 1) : ℕ) : ℝ)) =
          ((135 * 134 : ℕ) : ℝ) := by exact_mod_cast h2
      simp_rw [hcast] at hr2
      push_cast at hr2
      linarith [hr2]
    have hsq : ∑ p : Fin 157, r p ^ 2 = ∑ p : Fin 157, (r p * (r p - 1) + r p) :=
      sum_congr rfl fun _ _ => by ring
    rw [hsq, sum_add_distrib, hz2, hz1]; norm_num
  have hinner_eq : ∀ v w : EuclideanSpace ℝ (Fin 157),
      inner ℝ v w = ∑ p : Fin 157, v.ofLp p * w.ofLp p := fun v w => by
    rw [PiLp.inner_apply]
    exact sum_congr rfl fun p _ => by simp [mul_comm]
  have hy0_sq : inner ℝ y0 y0 = 38808 / 21609 := by
    rw [hinner_eq]
    have hexp : ∀ p : Fin 157, y0.ofLp p * y0.ofLp p =
        1 - (26 / 147 : ℝ) * r p + (169 / 21609 : ℝ) * r p ^ 2 := fun p => by
      simp only [y0]; ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hsum_r, hsum_r_sq]
    norm_num
  -- Explicit orthogonal projection Pi onto V = ker A
  let Pi : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) := fun w =>
    WithLp.toLp 2 (fun p : Fin 157 =>
      w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p)
  have hPi_V : ∀ w, Pi w ∈ V := by
    intro w
    change A (Pi w) = 0
    ext ⟨L, hL⟩
    change ∑ p ∈ L, (w.ofLp p - (1 / 12 : ℝ) * (∑ M ∈ S, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) +
      (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p) = 0
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hsum_r_L L hL]
    have hsum_rw : ∑ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_congr rfl fun M _ => by rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    have hswap : ∑ p ∈ L, ∑ M ∈ S, (if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
        12 * (∑ q ∈ L, w.ofLp q) + ∑ M ∈ S, ∑ q ∈ M, w.ofLp q := by
      rw [sum_comm]
      have hM : ∀ M ∈ S, (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
          (if M = L then 12 * (∑ q ∈ M, w.ofLp q) else 0) + ∑ q ∈ M, w.ofLp q := by
        intro M hM
        have hcard' : (∑ p ∈ L, if p ∈ M then (∑ q ∈ M, w.ofLp q) else 0) =
            ((L ∩ M).card : ℝ) * (∑ q ∈ M, w.ofLp q) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]; rfl
        rw [hcard']
        by_cases hML : M = L
        · subst hML; rw [inter_self, hsize M hM]; simp; ring
        · rw [hmeet L hL M hM (Ne.symm hML)]; simp [hML]
      rw [sum_congr rfl hM, sum_add_distrib, sum_ite_eq', if_pos hL]
    rw [hswap, hsum_rw]
    ring
  have hPi_fix : ∀ w ∈ V, Pi w = w := by
    intro w hw
    have hAw : ∀ L ∈ S, ∑ q ∈ L, w.ofLp q = 0 := fun L hL => by
      have h0 := congrFun hw ⟨L, hL⟩
      simpa [A] using h0
    have hrw : ∑ q : Fin 157, r q * w.ofLp q = 0 := by
      have h1 : ∀ q : Fin 157, r q * w.ofLp q = ∑ M ∈ S, if q ∈ M then w.ofLp q else 0 := by
        intro q
        simp only [r, card_filter, Nat.cast_sum, sum_mul]
        exact sum_congr rfl fun M _ => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      exact sum_eq_zero fun M hM => by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw M hM
    ext p
    change w.ofLp p - (1 / 12 : ℝ) * (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) +
      (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * r p = w.ofLp p
    have h0 : ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) = 0 :=
      sum_eq_zero fun L hL => by rw [hAw L hL]; simp
    rw [h0, hrw]; ring
  have hPi_symm : ∀ v w, inner ℝ (Pi v) w = inner ℝ v (Pi w) := by
    intro v w
    rw [hinner_eq, hinner_eq]
    have hblock : ∀ a b : EuclideanSpace ℝ (Fin 157),
        ∑ p : Fin 157, (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
        ∑ L ∈ S, (∑ q ∈ L, a.ofLp q) * (∑ p ∈ L, b.ofLp p) := by
      intro a b
      have h0 : ∀ p : Fin 157,
          (∑ L ∈ S, if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          ∑ L ∈ S, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p := fun p => sum_mul _ _ _
      simp_rw [h0]
      rw [sum_comm]
      apply sum_congr rfl
      intro L _
      have h1 : ∀ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p =
          if p ∈ L then (∑ q ∈ L, a.ofLp q) * b.ofLp p else 0 := fun p => by split_ifs <;> ring
      calc ∑ p : Fin 157, (if p ∈ L then (∑ q ∈ L, a.ofLp q) else 0) * b.ofLp p
          = ∑ p ∈ L, (∑ q ∈ L, a.ofLp q) * b.ofLp p := by
            simp_rw [h1, ← sum_filter, filter_mem_eq_inter, univ_inter]
        _ = (∑ q ∈ L, a.ofLp q) * ∑ p ∈ L, b.ofLp p := (mul_sum _ _ _).symm
    have hlhs : ∑ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p)) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (∑ p : Fin 157, r p * w.ofLp p) := by
      have hexp : ∀ p : Fin 157, (Pi v).ofLp p * w.ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, v.ofLp q) else 0) * w.ofLp p) +
          (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * v.ofLp q) * (r p * w.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    have hrhs : ∑ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
        (∑ p : Fin 157, v.ofLp p * w.ofLp p) -
        (1 / 12 : ℝ) * (∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p)) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (∑ p : Fin 157, r p * v.ofLp p) := by
      have hexp : ∀ p : Fin 157, v.ofLp p * (Pi w).ofLp p =
          v.ofLp p * w.ofLp p -
          (1 / 12 : ℝ) * ((∑ L ∈ S, if p ∈ L then (∑ q ∈ L, w.ofLp q) else 0) * v.ofLp p) +
          (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * w.ofLp q) * (r p * v.ofLp p) := fun p => by
        simp only [Pi]; ring
      simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← mul_sum, hblock]
    rw [hlhs, hrhs]
    have hcomm : ∑ L ∈ S, (∑ q ∈ L, v.ofLp q) * (∑ p ∈ L, w.ofLp p) =
        ∑ L ∈ S, (∑ q ∈ L, w.ofLp q) * (∑ p ∈ L, v.ofLp p) :=
      sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm]
    ring
  -- Define yhat = (147 / sqrt 38808) • y0, v0 = sqrt 22 • yhat, Pi_perp, u x
  let c_y : ℝ := 147 / Real.sqrt 38808
  let yhat : EuclideanSpace ℝ (Fin 157) := c_y • y0
  have hyhat_V : yhat ∈ V := V.smul_mem c_y hy0_V
  have hyhat_sq : inner ℝ yhat yhat = 1 := by
    rw [inner_smul_left, inner_smul_right, hy0_sq]
    simp only [c_y, conj_trivial]
    have h38 : Real.sqrt 38808 ^ 2 = 38808 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 38808 ≠ 0 := by positivity
    field_simp
    nlinarith [h38]
  let v0 : EuclideanSpace ℝ (Fin 157) := Real.sqrt 22 • yhat
  have hv0_V : v0 ∈ V := V.smul_mem _ hyhat_V
  have hv0_sq : inner ℝ v0 v0 = 22 := by
    rw [inner_smul_left, inner_smul_right, hyhat_sq]
    simp only [conj_trivial, mul_one]
    exact Real.mul_self_sqrt (by norm_num)
  let Pi_perp : EuclideanSpace ℝ (Fin 157) → EuclideanSpace ℝ (Fin 157) :=
    fun w => Pi w - inner ℝ yhat w • yhat
  have hPip_V : ∀ w, Pi_perp w ∈ V := fun w => V.sub_mem (hPi_V w) (V.smul_mem _ hyhat_V)
  have hPip_orth : ∀ w, inner ℝ (Pi_perp w) yhat = 0 := fun w => by
    simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hyhat_sq, mul_one]
    rw [hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
    ring
  let eb : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    WithLp.toLp 2 (fun p => if p = x then (1 : ℝ) else 0)
  have hinner_eb : ∀ w x, inner ℝ w (eb x) = w.ofLp x := fun w x => by
    rw [hinner_eq]
    simp [eb]
  let u : Fin 157 → EuclideanSpace ℝ (Fin 157) := fun x =>
    Real.sqrt 12 • Pi_perp (eb x) + (delta x / Real.sqrt 22) • yhat
  have hu_V : ∀ x, u x ∈ V := fun x =>
    V.add_mem (V.smul_mem _ (hPip_V _)) (V.smul_mem _ hyhat_V)
  -- Gram matrix of u
  have hGram : ∀ x y : Fin 157,
      inner ℝ (u x) (u y) = (if x = y then (12 : ℝ) else 0) + 1 -
        ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
    intro x y
    have ho1 : inner ℝ (Pi_perp (eb x)) yhat = 0 := hPip_orth (eb x)
    have ho2 : inner ℝ yhat (Pi_perp (eb y)) = 0 := by
      rw [real_inner_comm]; exact hPip_orth (eb y)
    have hsplit : inner ℝ (u x) (u y) =
        12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 22 := by
      simp only [u, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, ho1, ho2, hyhat_sq, mul_zero, add_zero, zero_add, mul_one]
      have h12 : Real.sqrt 12 * Real.sqrt 12 = 12 := Real.mul_self_sqrt (by norm_num)
      have h19 : Real.sqrt 22 * Real.sqrt 22 = 22 := Real.mul_self_sqrt (by norm_num)
      have hne19 : Real.sqrt 22 ≠ 0 := by positivity
      calc Real.sqrt 12 * (Real.sqrt 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y))) +
            delta y / Real.sqrt 22 * (delta x / Real.sqrt 22)
          = (Real.sqrt 12 * Real.sqrt 12) * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) +
            (delta x * delta y) / (Real.sqrt 22 * Real.sqrt 22) := by ring
        _ = 12 * inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) + (delta x * delta y) / 22 := by
            rw [h12, h19]
    have hPip_dot : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
        inner ℝ (Pi (eb x)) (eb y) - inner ℝ yhat (eb x) * inner ℝ yhat (eb y) := by
      have h1 : inner ℝ (Pi_perp (eb x)) (Pi_perp (eb y)) =
          inner ℝ (Pi_perp (eb x)) (Pi (eb y)) := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, ho1, mul_zero, sub_zero]
      rw [h1]
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial]
      have ha : inner ℝ (Pi (eb x)) (Pi (eb y)) = inner ℝ (Pi (eb x)) (eb y) := by
        rw [hPi_symm (eb x) (Pi (eb y)), hPi_fix (Pi (eb y)) (hPi_V _), ← hPi_symm]
      have hb : inner ℝ yhat (Pi (eb y)) = inner ℝ yhat (eb y) := by
        rw [real_inner_comm, hPi_symm, hPi_fix yhat hyhat_V, real_inner_comm]
      rw [ha, hb]
    have hPi_eb : inner ℝ (Pi (eb x)) (eb y) =
        (if x = y then (1 : ℝ) else 0) -
        (1 / 12 : ℝ) * ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) +
        (1 / 1764 : ℝ) * r x * r y := by
      rw [hinner_eb]
      change (eb x).ofLp y - (1 / 12 : ℝ) * (∑ L ∈ S, if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) +
        (1 / 1764 : ℝ) * (∑ q : Fin 157, r q * (eb x).ofLp q) * r y = _
      have heb_y : (eb x).ofLp y = if x = y then 1 else 0 := by simp [eb, eq_comm]
      have hsum_rx : ∑ q : Fin 157, r q * (eb x).ofLp q = r x := by simp [eb]
      have hsum_L : ∑ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
          ((S.filter (fun L => x ∈ L ∧ y ∈ L)).card : ℝ) := by
        have hterm : ∀ L ∈ S, (if y ∈ L then (∑ q ∈ L, (eb x).ofLp q) else 0) =
            if x ∈ L ∧ y ∈ L then (1 : ℝ) else 0 := by
          intro L _
          by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L <;> simp [eb, hxL, hyL]
        rw [sum_congr rfl hterm, card_filter, Nat.cast_sum]
        exact sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [heb_y, hsum_rx, hsum_L]
    have hyhat_eb : ∀ z, inner ℝ yhat (eb z) = c_y * (1 - (13 / 147 : ℝ) * r z) := fun z => by
      rw [hinner_eb]; rfl
    have hcy_sq : c_y * c_y = 21609 / 38808 := by
      simp only [c_y]
      have h38 : Real.sqrt 38808 * Real.sqrt 38808 = 38808 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 38808 ≠ 0 := by positivity
      field_simp
      nlinarith [h38]
    rw [hsplit, hPip_dot, hPi_eb, hyhat_eb x, hyhat_eb y, hdelta_eq x, hdelta_eq y]
    have hprod : c_y * (1 - 13 / 147 * r x) * (c_y * (1 - 13 / 147 * r y)) =
        (c_y * c_y) * ((1 - 13 / 147 * r x) * (1 - 13 / 147 * r y)) := by ring
    rw [hprod, hcy_sq]
    split_ifs <;> ring
  have hGram_diag : ∀ x, inner ℝ (u x) (u x) = delta x := fun x => by
    rw [hGram x x, if_pos rfl, hdelta_eq x]
    have hfilt : S.filter (fun L => x ∈ L ∧ x ∈ L) = S.filter (x ∈ ·) := by
      ext L; simp
    rw [hfilt]; simp only [r]; ring
  have hGram_off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) =
      if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := by
    intro x y hxy
    rw [hGram x y, if_neg hxy]
    by_cases hno : ∀ L ∈ S, x ∈ L → y ∉ L
    · have hemp : S.filter (fun L => x ∈ L ∧ y ∈ L) = ∅ := by
        ext L; simp only [mem_filter, notMem_empty, iff_false, not_and]
        exact fun hLS hxL hyL => hno L hLS hxL hyL
      rw [hemp, if_pos hno]; norm_num
    · push Not at hno
      obtain ⟨L0, hL0S, hxL0, hyL0⟩ := hno
      have hsing : S.filter (fun L => x ∈ L ∧ y ∈ L) = {L0} := by
        ext L
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hLS, hxL, hyL⟩
          by_contra hne
          have h1 := card_eq_one_iff_existsUnique.mp (hmeet L hLS L0 hL0S hne)
          exact hxy (h1.unique (mem_inter.mpr ⟨hxL, hxL0⟩) (mem_inter.mpr ⟨hyL, hyL0⟩))
        · rintro rfl; exact ⟨hL0S, hxL0, hyL0⟩
      rw [hsing, card_singleton, if_neg (by push Not; exact ⟨L0, hL0S, hxL0, hyL0⟩)]
      norm_num
  have hv0_u : ∀ x, inner ℝ v0 (u x) = delta x := fun x => by
    simp only [v0, u, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm (Pi_perp (eb x)) yhat, hPip_orth, hyhat_sq]
    have hne : Real.sqrt 22 ≠ 0 := by positivity
    field_simp
    ring
  have hsum_L_u : ∀ L ∈ S, ∑ x ∈ L, u x = v0 := by
    intro L hL
    have hsub_zero : inner ℝ ((∑ x ∈ L, u x) - v0) ((∑ x ∈ L, u x) - v0) = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hv0_sq]
      have h1 : inner ℝ (∑ x ∈ L, u x) v0 = 22 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) v0 = 13 - r x := fun x _ => by
          rw [real_inner_comm, hv0_u, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      have h2 : inner ℝ v0 (∑ x ∈ L, u x) = 22 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x ∈ L, u x) (∑ x ∈ L, u x) = 22 := by
        rw [sum_inner]
        have hterm : ∀ x ∈ L, inner ℝ (u x) (∑ y ∈ L, u y) = 13 - r x := by
          intro x hx
          rw [inner_sum]
          have hxy : ∀ y ∈ L, inner ℝ (u x) (u y) = if y = x then delta x else 0 := by
            intro y hy
            by_cases h : y = x
            · subst h; rw [if_pos rfl, hGram_diag]
            · rw [if_neg h, hGram_off x y (Ne.symm h), if_neg]
              push Not; exact ⟨L, hL, hx, hy⟩
          rw [sum_congr rfl hxy, sum_ite_eq' L x, if_pos hx, hdelta_eq]
        rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, hsize L hL,
          hsum_r_L L hL]
        norm_num
      linarith
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  have hsum_all_u : ∑ x : Fin 157, u x = (13 : ℝ) • v0 := by
    have hsub_zero : inner ℝ ((∑ x : Fin 157, u x) - (13 : ℝ) • v0)
        ((∑ x : Fin 157, u x) - (13 : ℝ) • v0) = 0 := by
      have hsum_delta : ∑ x : Fin 157, delta x = 286 := by
        have h := sum_delta_eq S hcard hsize hmeet
        have hc : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) : ℕ) : ℝ) = ((286 : ℕ) : ℝ) := by
          exact_mod_cast h
        simp only [Nat.cast_sum, Nat.cast_ofNat] at hc
        exact hc
      have h1 : inner ℝ (∑ x : Fin 157, u x) v0 = 286 := by
        rw [sum_inner]
        have ht : ∀ x : Fin 157, inner ℝ (u x) v0 = delta x := fun x => by
          rw [real_inner_comm]; exact hv0_u x
        rw [sum_congr rfl fun x _ => ht x, hsum_delta]
      have h2 : inner ℝ v0 (∑ x : Fin 157, u x) = 286 := by rw [real_inner_comm]; exact h1
      have h3 : inner ℝ (∑ x : Fin 157, u x) (∑ y : Fin 157, u y) = 3718 := by
        rw [sum_inner]
        have hx : ∀ x : Fin 157, inner ℝ (u x) (∑ y : Fin 157, u y) = 13 * delta x := by
          intro x
          rw [inner_sum]
          have hsplit : ∑ y : Fin 157, inner ℝ (u x) (u y) =
              inner ℝ (u x) (u x) + ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) :=
            (add_sum_erase univ (fun y => inner ℝ (u x) (u y)) (mem_univ x)).symm
          rw [hsplit, hGram_diag]
          have hoff : ∑ y ∈ univ.erase x, inner ℝ (u x) (u y) =
              ((univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)).card : ℝ) := by
            have h1' : ∀ y ∈ univ.erase x, inner ℝ (u x) (u y) =
                if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0 := fun y hy =>
              hGram_off x y (Ne.symm (mem_erase.mp hy).1)
            have hfeq : (univ.erase x).filter (fun y => ∀ L ∈ S, x ∈ L → y ∉ L) =
                univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L) := by
              ext y; simp [mem_erase]
            rw [sum_congr rfl h1', sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
              mul_one, hfeq]
          rw [hoff, holes_card S hsize hmeet x]
          simp only [delta, Nat.cast_mul, Nat.cast_ofNat]
          ring
        rw [sum_congr rfl fun x _ => hx x, ← mul_sum, hsum_delta]
        norm_num
      have h13_1 : inner ℝ (∑ x : Fin 157, u x) ((13 : ℝ) • v0) = 13 * 286 := by
        rw [inner_smul_right, h1]
      have h13_2 : inner ℝ ((13 : ℝ) • v0) (∑ x : Fin 157, u x) = 13 * 286 := by
        rw [inner_smul_left, conj_trivial, h2]
      have h13_v : inner ℝ ((13 : ℝ) • v0) ((13 : ℝ) • v0) = 169 * 22 := by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hv0_sq]; norm_num
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h3, h13_1, h13_2, h13_v]
      norm_num
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hsub_zero)
  -- Tight Frame Identity on V
  have htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0 := by
    intro w hw w' hw'
    have hwu : ∀ z ∈ V, ∀ x : Fin 157,
        inner ℝ z (u x) = Real.sqrt 12 * (Pi_perp z).ofLp x +
          (inner ℝ z v0 / 22) * delta x := by
      intro z hz x
      have h1 : inner ℝ z (Pi_perp (eb x)) = (Pi_perp z).ofLp x := by
        rw [← hinner_eb (Pi_perp z) x]
        simp only [Pi_perp, inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          conj_trivial]
        rw [hPi_symm z (eb x), real_inner_comm yhat z]
        ring
      have h2 : inner ℝ z yhat = inner ℝ z v0 / Real.sqrt 22 := by
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 22 ≠ 0 := by positivity
        field_simp
      simp only [u, inner_add_right, inner_smul_right, h1, h2]
      have h19 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 22 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hPip_delta : ∀ z ∈ V, ∑ x : Fin 157, (Pi_perp z).ofLp x * delta x = 0 := by
      intro z hz
      have hzp : Pi_perp z ∈ V := hPip_V z
      have hAw : ∀ L ∈ S, ∑ q ∈ L, (Pi_perp z).ofLp q = 0 := fun L hL => by
        have h0 := congrFun hzp ⟨L, hL⟩; simpa [A] using h0
      have hr0 : ∑ x : Fin 157, (Pi_perp z).ofLp x * r x = 0 := by
        have h1 : ∀ x : Fin 157, (Pi_perp z).ofLp x * r x =
            ∑ L ∈ S, if x ∈ L then (Pi_perp z).ofLp x else 0 := by
          intro x
          simp only [r, card_filter, Nat.cast_sum, mul_sum]
          exact sum_congr rfl fun L _ => by split_ifs <;> simp
        simp_rw [h1]; rw [sum_comm]
        exact sum_eq_zero fun L hL => by
          rw [← sum_filter, filter_mem_eq_inter, univ_inter]; exact hAw L hL
      have hy0_0 : inner ℝ (Pi_perp z) y0 = 0 := by
        have h := hPip_orth z
        simp only [yhat, inner_smul_right] at h
        have hne : c_y ≠ 0 := by simp only [c_y]; positivity
        exact (mul_eq_zero.mp h).resolve_left hne
      have h1_0 : ∑ x : Fin 157, (Pi_perp z).ofLp x = 0 := by
        rw [hinner_eq] at hy0_0
        have hexp : ∀ x : Fin 157, (Pi_perp z).ofLp x * y0.ofLp x =
            (Pi_perp z).ofLp x - (13 / 147 : ℝ) * ((Pi_perp z).ofLp x * r x) := fun x => by
          simp only [y0]; ring
        simp_rw [hexp, sum_sub_distrib, ← mul_sum, hr0] at hy0_0
        linarith
      have hterm : ∀ x : Fin 157, (Pi_perp z).ofLp x * delta x =
          13 * (Pi_perp z).ofLp x - (Pi_perp z).ofLp x * r x := fun x => by
        rw [hdelta_eq x]; ring
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, h1_0, hr0]
      norm_num
    have hdelta_sq : ∑ x : Fin 157, delta x * delta x = 748 := by
      have h := sum_delta_sq_eq S hcard hsize hmeet
      have hz : ((∑ x : Fin 157, (13 - (S.filter (x ∈ ·)).card) ^ 2 : ℕ) : ℝ) = ((748 : ℕ) : ℝ) := by
        exact_mod_cast h
      simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hz
      have hsq : ∀ x : Fin 157, delta x * delta x = delta x ^ 2 := fun x => (sq (delta x)).symm
      simp_rw [hsq]
      exact hz
    have hPip_inner : inner ℝ (Pi_perp w) (Pi_perp w') =
        inner ℝ w w' - inner ℝ w v0 * inner ℝ w' v0 / 22 := by
      have h1 : inner ℝ (Pi_perp w) (Pi_perp w') = inner ℝ (Pi_perp w) (Pi w') := by
        simp only [Pi_perp, inner_sub_right, inner_smul_right, hPip_orth w, mul_zero, sub_zero]
      rw [h1, hPi_fix w' hw']
      simp only [Pi_perp, inner_sub_left, inner_smul_left, conj_trivial, hPi_fix w hw]
      have h2 : ∀ z, inner ℝ yhat z = inner ℝ z v0 / Real.sqrt 22 := fun z => by
        rw [real_inner_comm]
        simp only [v0, inner_smul_right]
        have hne : Real.sqrt 22 ≠ 0 := by positivity
        field_simp
      rw [h2 w, h2 w']
      have h19 : Real.sqrt 22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 22 ≠ 0 := by positivity
      field_simp
      rw [h19]; ring
    have hterm : ∀ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
        (Real.sqrt 12 * (inner ℝ w' v0 / 22)) * ((Pi_perp w).ofLp x * delta x) +
        (Real.sqrt 12 * (inner ℝ w v0 / 22)) * ((Pi_perp w').ofLp x * delta x) +
        ((inner ℝ w v0 * inner ℝ w' v0) / 484) * (delta x * delta x) := by
      intro x
      rw [hwu w hw x, hwu w' hw' x]
      have h12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 12 * (Pi_perp w).ofLp x + inner ℝ w v0 / 22 * delta x) *
            (Real.sqrt 12 * (Pi_perp w').ofLp x + inner ℝ w' v0 / 22 * delta x)
          = Real.sqrt 12 ^ 2 * ((Pi_perp w).ofLp x * (Pi_perp w').ofLp x) +
            (Real.sqrt 12 * (inner ℝ w' v0 / 22)) * ((Pi_perp w).ofLp x * delta x) +
            (Real.sqrt 12 * (inner ℝ w v0 / 22)) * ((Pi_perp w').ofLp x * delta x) +
            ((inner ℝ w v0 * inner ℝ w' v0) / 484) * (delta x * delta x) := by ring
        _ = _ := by rw [h12]
    simp_rw [hterm, sum_add_distrib, ← mul_sum, hPip_delta w hw, hPip_delta w' hw', hdelta_sq]
    rw [← hinner_eq (Pi_perp w) (Pi_perp w'), hPip_inner]
    ring
  exact ⟨V, u, v0, hfinrank_V, hu_V, hv0_V, hGram_diag, hGram_off, hsum_L_u, hsum_all_u,
    hv0_u, hv0_sq, htight⟩

lemma new_block_of_unit_int (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hsum_L : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hwV : w ∈ V)
    (hw_norm : inner ℝ w w = 1) (hw_v0 : inner ℝ w v0 = 1)
    (hw_int : ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)) :
    ∃ N : Finset (Fin 157), N.card = 13 ∧ ∀ L ∈ S, (N ∩ L).card = 1 := by
  classical
  have hsum1 : ∑ x : Fin 157, inner ℝ w (u x) = 13 := by
    rw [← inner_sum, hsum_all, inner_smul_right, hw_v0]; norm_num
  have hsum2 : ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w (u x) = 13 := by
    rw [htight w hwV w hwV, hw_norm, hw_v0]; norm_num
  have hzero : ∑ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) = 0 := by
    have h : ∀ x : Fin 157, inner ℝ w (u x) * (inner ℝ w (u x) - 1) =
        inner ℝ w (u x) * inner ℝ w (u x) - inner ℝ w (u x) := fun _ => by ring
    simp_rw [h, sum_sub_distrib, hsum2, hsum1]; norm_num
  have hnn : ∀ x ∈ (univ : Finset (Fin 157)), 0 ≤ inner ℝ w (u x) * (inner ℝ w (u x) - 1) := by
    intro x _
    obtain ⟨k, hk⟩ := hw_int x
    rw [hk]
    have hkz : (0 : ℤ) ≤ k * (k - 1) := by
      rcases le_or_gt k 0 with h | h
      · nlinarith
      · nlinarith
    exact_mod_cast hkz
  have h01 : ∀ x : Fin 157, inner ℝ w (u x) = 0 ∨ inner ℝ w (u x) = 1 := by
    intro x
    have hx := (sum_eq_zero_iff_of_nonneg hnn).mp hzero x (mem_univ x)
    rcases mul_eq_zero.mp hx with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  let N : Finset (Fin 157) := univ.filter (fun x => inner ℝ w (u x) = 1)
  have hind : ∀ x : Fin 157, inner ℝ w (u x) = if x ∈ N then 1 else 0 := by
    intro x
    rcases h01 x with h | h
    · have : x ∉ N := by simp [N, h]
      simp [this, h]
    · have : x ∈ N := by simp [N, h]
      simp [this, h]
  refine ⟨N, ?_, ?_⟩
  · have hN : (N.card : ℝ) = 13 := by
      rw [← hsum1]
      simp_rw [hind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hN
  · intro L hL
    have hNL : ((N ∩ L).card : ℝ) = 1 := by
      have h1 : ∑ x ∈ L, inner ℝ w (u x) = 1 := by
        rw [← inner_sum, hsum_L L hL, hw_v0]
      rw [← h1]
      simp_rw [hind, ← sum_filter]
      have heq : L.filter (· ∈ N) = N ∩ L := by ext x; simp [and_comm]
      rw [heq, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hNL


end EuclideanFrame

/-- Remaining geometric obligation. A single direction works for every point. -/
def IntegralDirection : Prop :=
  ∀ (S : Finset (Finset (Fin 157))), S.card = 135 →
    (∀ b ∈ S, b.card = 13) →
    (∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1) →
    (∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) →
    ∀ (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
      (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
      (v0 : EuclideanSpace ℝ (Fin 157)),
      (Module.finrank ℝ V = 22 ∧
      (∀ x, u x ∈ V) ∧
      v0 ∈ V ∧
      (∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      (∀ x y, x ≠ y → inner ℝ (u x) (u y) =
        if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) ∧
      (∀ L ∈ S, ∑ x ∈ L, u x = v0) ∧
      (∑ x : Fin 157, u x = (13 : ℝ) • v0) ∧
      (∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ)) ∧
      inner ℝ v0 v0 = 22 ∧
      (∀ w ∈ V, ∀ w' ∈ V,
        ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
          12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)) →
      ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v0 = 1 ∧
        ∀ x : Fin 157, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)

theorem extend_of_direction (direction : IntegralDirection) : H2 := by
  classical
  intro S hc hs hm hn
  have meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => card_inter_one_of_existsUnique hm hb hd h
  obtain ⟨V,u,v,F⟩ := exists_frame_135 S hc hs meet
  obtain ⟨w,hw,h1,h2,hi⟩ := direction S hc hs meet hn V u v F
  obtain ⟨_,_,_,_,_,lines,total,_,_,tight⟩ := F
  obtain ⟨N,size,cross⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 hi
  have fresh : N ∉ S := by
    intro mem
    have bad := cross N mem
    rw [inter_self, size] at bad
    omega
  refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, hc]
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact size
    · exact hs b hb
  · intro b hb c hd h
    rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
    · exact absurd rfl h
    · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
    · have eq := cross b hbS
      rw [inter_comm] at eq
      simpa using card_eq_one_iff_existsUnique.mp eq
    · exact hm b hbS c hdS h

end Seed135Frame

-- Seed135Graph

/- Adapted from the root graph, unsigned edge model and assembly in
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
   Seed136Tree is the rank-11 variant of the simple basis and tree classification section. -/
namespace Seed135Frame
open Seed136Frame
open Finset
open scoped BigOperators

section RootGraphAndRank

lemma card_common_holes_roots
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (r s : Fin 157)
    (hr : (S.filter (r ∈ ·)).card = 11) (hs : (S.filter (s ∈ ·)).card = 11)
    (hrs_orth : inner ℝ (u r) (u s) = 0) :
    ((univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
      (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 := by
  classical
  let T := (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).filter
    (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)
  have htot := htight (u r) (huV r) (u s) (huV s)
  have hrv0 : inner ℝ (u r) v0 = 2 := by rw [real_inner_comm, hv0_u, hr]; norm_num
  have hsv0 : inner ℝ (u s) v0 = 2 := by rw [real_inner_comm, hv0_u, hs]; norm_num
  rw [hrs_orth, hrv0, hsv0] at htot
  have hnn : ∀ x : Fin 157, 0 ≤ inner ℝ (u r) (u x) * inner ℝ (u s) (u x) := by
    intro x
    have h1 : 0 ≤ inner ℝ (u r) (u x) := by
      by_cases h : r = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff r x h]; split_ifs <;> norm_num
    have h2 : 0 ≤ inner ℝ (u s) (u x) := by
      by_cases h : s = x
      · subst h; rw [hdiag]; exact Nat.cast_nonneg _
      · rw [hoff s x h]; split_ifs <;> norm_num
    exact mul_nonneg h1 h2
  have hle : (T.card : ℝ) ≤ 4 := by
    calc (T.card : ℝ)
        = ∑ _t ∈ T, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ = ∑ t ∈ T, inner ℝ (u r) (u t) * inner ℝ (u s) (u t) :=
          sum_congr rfl fun t ht => by
            obtain ⟨_, h1, h2⟩ := mem_filter.mp ht
            rw [h1, h2, mul_one]
      _ ≤ ∑ x : Fin 157, inner ℝ (u r) (u x) * inner ℝ (u s) (u x) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ T) fun x _ _ => hnn x
      _ = 4 := by linarith
  exact_mod_cast hle

end RootGraphAndRank
section UnsignedEdgeModel

lemma root_system_unsigned_edge_model
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))
    (hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 22)
    (hdeg12 : ∀ r ∈ R, 8 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m0 : ℕ) (_ : m0 ≤ 23) (a b : {r // r ∈ R} → Fin m0),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s}) ∧
      (∀ i : Fin m0, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  classical
  obtain ⟨α, _, hα_diag, hα_off, hα_ind, hα_Z, hα_conn⟩ :=
    exists_simple_root_basis R u hdiag hoff hconn
  obtain ⟨m, hm_le, β, hβ_gram⟩ :=
    tree_classification_AD hrank_lo α hα_diag hα_off hα_ind hα_conn
  have hm21 : m ≤ 23 := by omega
  -- Transfer Gram matrix to z : {r // r ∈ R} → Fin m → ℤ
  choose c hc using fun r : {r // r ∈ R} => hα_Z r.1 r.2
  let z : {r // r ∈ R} → Fin m → ℤ := fun r t => ∑ i, c r i * β i t
  have hz_gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) := by
    intro r s
    rw [hc r, hc s, sum_inner]
    have h1 : ∀ i, inner ℝ ((c r i : ℝ) • α i) (∑ j, (c s j : ℝ) • α j) =
        ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
      intro i
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hβ_gram i j]; ring
    simp_rw [h1]
    have h2 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
      apply sum_congr rfl; intro t _
      simp only [z, Int.cast_sum, Int.cast_mul]
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring
    rw [h2]
    calc ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)
        = ∑ i, ∑ j, ∑ t : Fin m, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ = ∑ i, ∑ t : Fin m, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          rw [sum_comm]
  -- Each z r has squared norm 2, so exact support size 2 with entries ±1!
  have hz_sq2 : ∀ r : {r // r ∈ R}, ∑ t : Fin m, z r t ^ 2 = 2 := by
    intro r
    have h := hz_gram r r
    rw [hdiag r.1 r.2] at h
    have hcast : ((∑ t : Fin m, z r t ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [sq] using h.symm
    exact_mod_cast hcast
  have hz_pm1 : ∀ r : {r // r ∈ R}, ∀ t : Fin m, z r t = 0 ∨ z r t = 1 ∨ z r t = -1 := by
    intro r t
    have hle : z r t ^ 2 ≤ 2 := by
      rw [← hz_sq2 r]
      exact single_le_sum (fun x _ => sq_nonneg (z r x)) (mem_univ t)
    have hlt2 : z r t < 2 := by nlinarith
    have hgt2 : -2 < z r t := by nlinarith
    omega
  have hz_supp2 : ∀ r : {r // r ∈ R}, (univ.filter (fun t : Fin m => z r t ≠ 0)).card = 2 := by
    intro r
    have hsum : ∑ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 2 := by
      rw [← hz_sq2 r]
      exact sum_subset (subset_univ _) fun t _ ht => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht; simp [ht]
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 1 := by
      intro t ht
      have hne : z r t ≠ 0 := (mem_filter.mp ht).2
      rcases hz_pm1 r t with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  -- No two distinct roots share the same 2-element support!
  have hsupp_inj : ∀ r1 r2 : {r // r ∈ R}, r1 ≠ r2 →
      univ.filter (fun t : Fin m => z r1 t ≠ 0) ≠ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by
    intro r1 r2 hr12 heq
    obtain ⟨i, j, hij, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
    have hsupp2 : univ.filter (fun t : Fin m => z r2 t ≠ 0) = {i, j} := heq.symm.trans hsupp1
    have hzero1 : ∀ t : Fin m, t ≠ i → t ≠ j → z r1 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hzero2 : ∀ t : Fin m, t ≠ i → t ≠ j → z r2 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hne1i : z r1 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne1j : z r1 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne2i : z r2 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hne2j : z r2 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hdot12 : ∑ t : Fin m, z r1 t * z r2 t = z r1 i * z r2 i + z r1 j * z r2 j := by
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht; rw [hzero1 t ht.1 ht.2, zero_mul]),
        sum_insert (by simp [hij]), sum_singleton]
    have hdot12_real : inner ℝ (u r1.1) (u r2.1) = ((z r1 i * z r2 i + z r1 j * z r2 j : ℤ) : ℝ) := by
      rw [hz_gram r1 r2, ← hdot12]; push_cast; rfl
    have hdot12_0 : inner ℝ (u r1.1) (u r2.1) = 0 ∧ z r1 i * z r2 i + z r1 j * z r2 j = 0 := by
      rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h0 | h1
      · refine ⟨h0, ?_⟩
        rw [h0] at hdot12_real; exact_mod_cast hdot12_real.symm
      · exfalso
        rw [h1] at hdot12_real
        have hz1 : z r1 i * z r2 i + z r1 j * z r2 j = 1 := by exact_mod_cast hdot12_real.symm
        have hp1 : z r1 i * z r2 i = 1 ∨ z r1 i * z r2 i = -1 := by
          rcases hz_pm1 r1 i with h|h|h <;> rcases hz_pm1 r2 i with h'|h'|h'
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h' hne2i
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2i
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        have hp2 : z r1 j * z r2 j = 1 ∨ z r1 j * z r2 j = -1 := by
          rcases hz_pm1 r1 j with h|h|h <;> rcases hz_pm1 r2 j with h'|h'|h'
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h' hne2j
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2j
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        omega
    -- Every neighbor s of r1 in R has inner (u r2) (u s) = 1!
    have hsub_nb : R.filter (fun s => inner ℝ (u r1.1) (u s) = 1) ⊆
        R.filter (fun s => inner ℝ (u r1.1) (u s) = 1 ∧ inner ℝ (u r2.1) (u s) = 1) := by
      intro s hs
      obtain ⟨hsR, hs1⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hsR, hs1, ?_⟩
      let sr : {r // r ∈ R} := ⟨s, hsR⟩
      have hds1 : z r1 i * z sr i + z r1 j * z sr j = 1 := by
        have h := hz_gram r1 sr
        rw [hs1] at h
        have hsum : ∑ t : Fin m, (z r1 t : ℝ) * (z sr t : ℝ) =
            ((z r1 i * z sr i + z r1 j * z sr j : ℤ) : ℝ) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
            simp only [mem_insert, mem_singleton, not_or] at ht
            rw [hzero1 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton]
          push_cast; ring
        rw [hsum] at h
        exact_mod_cast h.symm
      have hds2_eq : inner ℝ (u r2.1) (u s) = ((z r2 i * z sr i + z r2 j * z sr j : ℤ) : ℝ) := by
        have h := hz_gram r2 sr
        rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
          simp only [mem_insert, mem_singleton, not_or] at ht
          rw [hzero2 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton] at h
        push_cast; exact h
      have hs_ne2 : s ≠ r2.1 := by
        intro h; subst h; rw [hdot12_0.1] at hs1; norm_num at hs1
      have hds2_ge0 : (0 : ℝ) ≤ inner ℝ (u r2.1) (u s) := by
        rcases hoff r2.1 r2.2 s hsR hs_ne2.symm with h | h <;> linarith
      rw [hds2_eq] at hds2_ge0 ⊢
      have hz_ge0 : 0 ≤ z r2 i * z sr i + z r2 j * z sr j := by exact_mod_cast hds2_ge0
      have hz_eq1 : z r2 i * z sr i + z r2 j * z sr j = 1 := by
        have h1_pm : z r1 i = 1 ∨ z r1 i = -1 := (hz_pm1 r1 i).resolve_left hne1i
        have h1j_pm : z r1 j = 1 ∨ z r1 j = -1 := (hz_pm1 r1 j).resolve_left hne1j
        have h2_pm : z r2 i = 1 ∨ z r2 i = -1 := (hz_pm1 r2 i).resolve_left hne2i
        have h2j_pm : z r2 j = 1 ∨ z r2 j = -1 := (hz_pm1 r2 j).resolve_left hne2j
        have hxor : (z sr i = 0 ∧ (z sr j = 1 ∨ z sr j = -1)) ∨
            ((z sr i = 1 ∨ z sr i = -1) ∧ z sr j = 0) := by
          rcases hz_pm1 sr i with si|si|si <;> rcases hz_pm1 sr j with sj|sj|sj
          · rw [si, sj] at hds1; norm_num at hds1
          · left; exact ⟨si, Or.inl sj⟩
          · left; exact ⟨si, Or.inr sj⟩
          · right; exact ⟨Or.inl si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · right; exact ⟨Or.inr si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
        rcases hxor with ⟨si0, sj_pm⟩ | ⟨si_pm, sj0⟩
        · rw [si0, mul_zero, zero_add] at hz_ge0 ⊢
          rcases h2j_pm with a|a <;> rcases sj_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
        · rw [sj0, mul_zero, add_zero] at hz_ge0 ⊢
          rcases h2_pm with a|a <;> rcases si_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
      rw [hz_eq1]; norm_num
    have h12 := hdeg12 r1.1 r1.2
    have h4 := hcommon4 r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) hdot12_0.1
    have hle := card_le_card hsub_nb
    omega
  -- Consistent sign at every active coordinate!
  have hsign_eq : ∀ t : Fin m, ∀ r1 r2 : {r // r ∈ R},
      z r1 t ≠ 0 → z r2 t ≠ 0 → z r1 t = z r2 t := by
    intro t r1 r2 h1 h2
    by_cases hr12 : r1 = r2
    · rw [hr12]
    · obtain ⟨i1, j1, hij1, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
      obtain ⟨i2, j2, hij2, hsupp2⟩ := Finset.card_eq_two.mp (hz_supp2 r2)
      -- Intersection of the two supports is strictly {t}
      have ht1 : t ∈ ({i1, j1} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
      have ht2 : t ∈ ({i2, j2} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, h2⟩
      have hinter_eq : (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
          (univ.filter (fun x : Fin m => z r2 x ≠ 0)) = {t} := by
        apply eq_of_subset_of_card_le
        · have hne_supp := hsupp_inj r1 r2 hr12
          have hcard_lt : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card < 2 := by
            have hle := card_le_card (inter_subset_left (s₁ := univ.filter (fun x => z r1 x ≠ 0))
              (s₂ := univ.filter (fun x => z r2 x ≠ 0)))
            rw [hz_supp2 r1] at hle
            by_contra hge
            have heq2 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
                (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 2 := by omega
            have hsub1 := eq_of_subset_of_card_le inter_subset_left (by rw [hz_supp2 r1, heq2])
            have hsub2 := eq_of_subset_of_card_le inter_subset_right (by rw [hz_supp2 r2, heq2])
            exact hne_supp (hsub1.symm.trans hsub2)
          have ht_in : t ∈ (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0)) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          have hcard1 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 1 := by
            have := card_pos.mpr ⟨t, ht_in⟩; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          rw [hw] at ht_in ⊢
          have htw : t = w := mem_singleton.mp ht_in
          rw [htw]
        · rw [card_singleton]
          exact card_pos.mpr ⟨t, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩
      have hdot : inner ℝ (u r1.1) (u r2.1) = ((z r1 t * z r2 t : ℤ) : ℝ) := by
        rw [hz_gram r1 r2]
        rw [← sum_subset (subset_univ ({t} : Finset (Fin m))) (fun x _ hx => by
          have hxt : x ≠ t := by simpa using hx
          by_contra hne
          have h1' : z r1 x ≠ 0 := fun h => hne (by simp [h])
          have h2' : z r2 x ≠ 0 := fun h => hne (by simp [h])
          have hm : x ∈ ({t} : Finset (Fin m)) := hinter_eq ▸
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'⟩, mem_filter.mpr ⟨mem_univ _, h2'⟩⟩
          exact hxt (mem_singleton.mp hm)), sum_singleton]
        push_cast; rfl
      have hge0 : (0 : ℝ) ≤ inner ℝ (u r1.1) (u r2.1) := by
        rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h | h <;> linarith
      rw [hdot] at hge0
      have hz_ge0 : 0 ≤ z r1 t * z r2 t := by exact_mod_cast hge0
      rcases (hz_pm1 r1 t).resolve_left h1 with ha|ha <;>
        rcases (hz_pm1 r2 t).resolve_left h2 with hb|hb
      · rw [ha, hb]
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb]
  -- Trim to active vertices V0 and flip signs!
  let V0 : Finset (Fin m) := univ.filter (fun t : Fin m => ∃ r : {r // r ∈ R}, z r t ≠ 0)
  let m0 : ℕ := V0.card
  have hm0_le : m0 ≤ 23 := by
    have : V0.card ≤ m := (card_le_card (subset_univ V0)).trans (by simp)
    omega
  let eV : Fin m0 ≃ {t : Fin m // t ∈ V0} := (Fintype.equivFinOfCardEq (by simp [m0])).symm
  let σ : Fin m → ℤ := fun t =>
    if h : ∃ r : {r // r ∈ R}, z r t ≠ 0 then z h.choose t else 1
  have hσ_sq : ∀ t : Fin m, σ t * σ t = 1 := by
    intro t
    by_cases h : ∃ r : {r // r ∈ R}, z r t ≠ 0
    · simp only [σ, dif_pos h]
      rcases hz_pm1 h.choose t with h0 | h1 | h1
      · exact absurd h0 h.choose_spec
      · simp [h1]
      · simp [h1]
    · simp only [σ, dif_neg h, mul_one]
  have hflip : ∀ (r : {r // r ∈ R}) (t : Fin m),
      σ t * z r t = if z r t ≠ 0 then 1 else 0 := by
    intro r t
    by_cases hne : z r t ≠ 0
    · have hex : ∃ s : {s // s ∈ R}, z s t ≠ 0 := ⟨r, hne⟩
      simp only [σ, dif_pos hex, if_pos hne]
      rw [hsign_eq t hex.choose r hex.choose_spec hne]
      rcases hz_pm1 r t with h0 | h1 | h1
      · exact absurd h0 hne
      · simp [h1]
      · simp [h1]
    · push Not at hne; simp [hne]
  -- Extract the 2 active endpoints (a r, b r) in Fin m0 for each root r
  have hsupp_V0 : ∀ r : {r // r ∈ R},
      (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card = 2 := by
    intro r
    have hcard_eq : (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card =
        (univ.filter (fun t : Fin m => z r t ≠ 0)).card := by
      apply Finset.card_bij (fun i _ => (eV i).1)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eV.injective (Subtype.ext h)
      · intro t ht
        have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp ht).2⟩
        refine ⟨eV.symm ⟨t, htV⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
        · simp [Equiv.apply_symm_apply]
    rw [hcard_eq, hz_supp2 r]
  choose a b hab hsupp_ab using fun r : {r // r ∈ R} => Finset.card_eq_two.mp (hsupp_V0 r)
  refine ⟨m0, hm0_le, a, b, hab, ?_, ?_, ?_⟩
  · -- Distinct edges
    intro r1 r2 hr12 heq
    apply hsupp_inj r1 r2 hr12
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h1
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r1, h1⟩
      let i := eV.symm ⟨t, htV⟩
      have hi1 : i ∈ ({a r1, b r1} : Finset (Fin m0)) := by
        rw [← hsupp_ab r1]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h1⟩
      rw [heq, ← hsupp_ab r2] at hi1
      simpa [i] using (mem_filter.mp hi1).2
    · intro h2
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r2, h2⟩
      let i := eV.symm ⟨t, htV⟩
      have hi2 : i ∈ ({a r2, b r2} : Finset (Fin m0)) := by
        rw [← hsupp_ab r2]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h2⟩
      rw [← heq, ← hsupp_ab r1] at hi2
      simpa [i] using (mem_filter.mp hi2).2
  · -- Every vertex in Fin m0 is active
    intro i
    obtain ⟨r, hr⟩ := (mem_filter.mp (eV i).2).2
    have hi : i ∈ ({a r, b r} : Finset (Fin m0)) := by
      rw [← hsupp_ab r]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
    exact ⟨r, by simpa using hi⟩
  · -- Exact Gram match
    intro r s
    rw [hz_gram r s]
    have hstep1 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t ∈ V0, ((σ t * z r t : ℤ) : ℝ) * ((σ t * z s t : ℤ) : ℝ) := by
      rw [← sum_subset (subset_univ V0) (fun t _ ht => by
        simp only [V0, mem_filter, mem_univ, true_and, not_exists, not_not] at ht
        rw [ht r]; simp)]
      apply sum_congr rfl; intro t _
      have hsq : ((σ t * σ t : ℤ) : ℝ) = 1 := by rw [hσ_sq t]; norm_num
      push_cast at hsq ⊢
      calc (z r t : ℝ) * (z s t : ℝ)
          = ((σ t : ℝ) * (σ t : ℝ)) * ((z r t : ℝ) * (z s t : ℝ)) := by rw [hsq, one_mul]
        _ = (σ t : ℝ) * (z r t : ℝ) * ((σ t : ℝ) * (z s t : ℝ)) := by ring
    rw [hstep1]
    apply Finset.sum_bij (fun t ht => eV.symm ⟨t, ht⟩)
    · intro _ _; exact mem_univ _
    · intro t1 h1 t2 h2 heq
      exact congrArg Subtype.val (eV.symm.injective heq)
    · intro i _; exact ⟨(eV i).1, (eV i).2, by simp⟩
    · intro t ht
      rw [hflip r t, hflip s t]
      have hm : ∀ (w : {r // r ∈ R}),
          (z w t ≠ 0) ↔ (eV.symm ⟨t, ht⟩ = a w ∨ eV.symm ⟨t, ht⟩ = b w) := by
        intro w
        have h1 : eV.symm ⟨t, ht⟩ ∈ ({a w, b w} : Finset (Fin m0)) ↔
            eV.symm ⟨t, ht⟩ ∈ univ.filter (fun i : Fin m0 => z w (eV i).1 ≠ 0) := by
          rw [hsupp_ab w]
        simpa [Equiv.apply_symm_apply] using h1.symm
      by_cases hr : z r t ≠ 0 <;> by_cases hs : z s t ≠ 0 <;>
        simp [hr, hs, (hm r).mp, (hm s).mp, mt (hm r).mpr, mt (hm s).mpr]

end UnsignedEdgeModel

section EdgeModelWalks

lemma edge_model_gram_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ) :
    inner ℝ (∑ r : {r // r ∈ R}, c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
      ∑ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) := by
  rw [sum_inner]
  have h1 : ∀ r : {r // r ∈ R},
      inner ℝ (c1 r • u r.1) (∑ s : {r // r ∈ R}, c2 s • u s.1) =
        ∑ s : {r // r ∈ R}, c1 r * c2 s *
          ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0) := by
    intro r
    rw [inner_sum]
    apply sum_congr rfl; intro s _
    rw [inner_smul_left, inner_smul_right, conj_trivial, hgram r s]; ring
  simp_rw [h1]
  have h2 : ∑ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
      (∑ s : {r // r ∈ R}, if i = a s ∨ i = b s then c2 s else 0) =
      ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
        c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
    apply sum_congr rfl; intro i _
    rw [sum_mul]
    apply sum_congr rfl; intro r _
    rw [mul_sum]
    apply sum_congr rfl; intro s _
    by_cases hr : i = a r ∨ i = b r <;> by_cases hs : i = a s ∨ i = b s <;>
      simp [hr, hs]
  rw [h2]
  calc ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, c1 r * c2 s *
        ∑ i : Fin m0, (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)
      = ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R}, ∑ i : Fin m0,
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; apply sum_congr rfl; intro s _; rw [mul_sum]
    _ = ∑ r : {r // r ∈ R}, ∑ i : Fin m0, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        apply sum_congr rfl; intro r _; rw [sum_comm]
    _ = ∑ i : Fin m0, ∑ r : {r // r ∈ R}, ∑ s : {r // r ∈ R},
          c1 r * c2 s * ((if i = a r ∨ i = b r then (1 : ℝ) else 0) *
            (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
        rw [sum_comm]

lemma edge_model_T_eq_of_S_eq {m0 : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m0)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (c1 c2 : {r // r ∈ R} → ℝ)
    (hS : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) =
      (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c2 r else 0)) :
    (∑ r : {r // r ∈ R}, c1 r • u r.1) = ∑ r : {r // r ∈ R}, c2 r • u r.1 := by
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have hsub : (∑ r : {r // r ∈ R}, c1 r • u r.1) - (∑ r : {r // r ∈ R}, c2 r • u r.1) =
      ∑ r : {r // r ∈ R}, (c1 r - c2 r) • u r.1 := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun r _ => (sub_smul _ _ _).symm
  rw [hsub, edge_model_gram_eq R u a b hgram]
  apply sum_eq_zero; intro i _
  have h0 : (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r - c2 r else 0) = 0 := by
    have hsp : ∀ r : {r // r ∈ R},
        (if i = a r ∨ i = b r then c1 r - c2 r else 0) =
        (if i = a r ∨ i = b r then c1 r else 0) - (if i = a r ∨ i = b r then c2 r else 0) :=
      fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_sub_distrib, hS i, sub_self]
  rw [h0, mul_zero]

lemma walk_alt_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (_hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = x then (1 : ℝ) else 0) - ((-1 : ℝ) ^ w.length) * (if t = y then (1 : ℝ) else 0) := by
  classical
  induction w with
  | nil =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨c', hc'⟩ := ih
    let c : {r // r ∈ R} → ℝ := fun r => (if r = r0 then 1 else 0) - c' r
    refine ⟨c, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then c r else 0) =
        (if r = r0 then (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) else 0) -
        (if t = a r ∨ t = b r then c' r else 0) := fun r => by
      simp only [c]
      by_cases hrr : r = r0
      · subst hrr; split_ifs <;> ring
      · split_ifs <;> simp
    simp_rw [hsp, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, hc' t]
    have huv : u ≠ v := hadj.ne
    have hedge : (if t = a r0 ∨ t = b r0 then (1 : ℝ) else 0) =
        (if t = u then (1 : ℝ) else 0) + (if t = v then (1 : ℝ) else 0) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
      · rw [h1, h2]
        by_cases htu : t = u <;> by_cases htv : t = v
        · exact absurd (htu.symm.trans htv) huv
        · simp [htu, huv]
        · simp [htv, huv.symm]
        · simp [htu, htv]
    rw [hedge, SimpleGraph.Walk.length_cons, pow_succ]
    ring

lemma walk_alt_int {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ k : ℤ, g x - ((-1 : ℝ) ^ w.length) * g y = (k : ℝ) := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨k1, hk1⟩ := hg r0
    obtain ⟨k2, hk2⟩ := ih
    have huv : g u + g v = (k1 : ℝ) := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← h1, ← h2]
      · rw [add_comm, ← h1, ← h2]; exact hk1
    refine ⟨k1 - k2, ?_⟩
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    push_cast
    linarith

lemma walk_alt_zero {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (g : Fin m0 → ℝ) (hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0)
    {x y : Fin m0} (w : G.Walk x y) :
    g x = ((-1 : ℝ) ^ w.length) * g y := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    have huv : g u + g v = 0 := by
      rcases hr0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact hg r0
      · rw [add_comm, ← h1, ← h2]; exact hg r0
    rw [SimpleGraph.Walk.length_cons, pow_succ]
    linarith

lemma edge_model_connected {m0 : ℕ}
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    (a b : {r // r ∈ R} → Fin m0)
    (hactive : ∀ i : Fin m0, ∃ r, i = a r ∨ i = b r)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) :
    G.Connected := by
  classical
  obtain ⟨r0, hr0⟩ := hRne
  let i0 : Fin m0 := a ⟨r0, hr0⟩
  have : Nonempty (Fin m0) := ⟨i0⟩
  have hreach : ∀ v : Fin m0, G.Reachable i0 v := by
    intro v
    by_contra hnr
    let U1 := univ.filter (fun x : Fin m0 => G.Reachable i0 x)
    let U2 := univ.filter (fun x : Fin m0 => ¬ G.Reachable i0 x)
    let A := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U1)
    let B := R.filter (fun r => ∃ hr : r ∈ R, a ⟨r, hr⟩ ∈ U2)
    have hab_same : ∀ r : {r // r ∈ R}, a r ∈ U1 ↔ b r ∈ U1 := by
      intro r
      have hadj : G.Adj (a r) (b r) := (hG _ _).mpr ⟨r, Or.inl ⟨rfl, rfl⟩⟩
      simp only [U1, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
    have hAB : A ∪ B = R := by
      ext r
      simp only [A, B, U1, U2, mem_union, mem_filter, mem_univ, true_and]
      constructor
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      · intro hr
        by_cases h : G.Reachable i0 (a ⟨r, hr⟩)
        · exact Or.inl ⟨hr, hr, h⟩
        · exact Or.inr ⟨hr, hr, h⟩
    have hABd : Disjoint A B := disjoint_left.mpr fun r h1 h2 => by
      obtain ⟨hr, _, ha1⟩ := mem_filter.mp h1
      obtain ⟨_, _, ha2⟩ := mem_filter.mp h2
      exact (mem_filter.mp ha2).2 (mem_filter.mp ha1).2
    have hABo : ∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0 := by
      intro x hx y hy
      obtain ⟨hxR, _, hax1⟩ := mem_filter.mp hx
      obtain ⟨hyR, _, hay2⟩ := mem_filter.mp hy
      have hbx1 : b ⟨x, hxR⟩ ∈ U1 := (hab_same ⟨x, hxR⟩).mp hax1
      have hby2 : b ⟨y, hyR⟩ ∈ U2 := by
        simp only [U2, mem_filter, mem_univ, true_and]
        intro hby1
        exact (mem_filter.mp hay2).2 (mem_filter.mp ((hab_same ⟨y, hyR⟩).mpr
          (mem_filter.mpr ⟨mem_univ _, hby1⟩))).2
      rw [hgram ⟨x, hxR⟩ ⟨y, hyR⟩]
      apply sum_eq_zero; intro i _
      by_cases hx' : i = a ⟨x, hxR⟩ ∨ i = b ⟨x, hxR⟩
      · have hi1 : i ∈ U1 := by rcases hx' with rfl | rfl <;> assumption
        have hy' : ¬ (i = a ⟨y, hyR⟩ ∨ i = b ⟨y, hyR⟩) := by
          rintro (rfl | rfl)
          · exact (mem_filter.mp hay2).2 (mem_filter.mp hi1).2
          · exact (mem_filter.mp hby2).2 (mem_filter.mp hi1).2
        simp [hx', hy']
      · simp [hx']
    have hAne : A.Nonempty := ⟨r0, mem_filter.mpr ⟨hr0, hr0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i0⟩⟩⟩
    have hBne : B.Nonempty := by
      obtain ⟨rv, hrv⟩ := hactive v
      refine ⟨rv.1, mem_filter.mpr ⟨rv.2, rv.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
      intro ha1
      rcases hrv with rfl | rfl
      · exact hnr ha1
      · exact hnr (mem_filter.mp ((hab_same rv).mp (mem_filter.mpr ⟨mem_univ _, ha1⟩))).2
    exact hconn A B hAB hABd hABo hAne hBne
  exact SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)

end EdgeModelWalks
theorem connected_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hR_conn : ∀ A B : Finset (Fin 157),
       A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11) → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False)
    : let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
      ∃ (m : ℕ) (_ : m ≤ 23) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
    classical
    let R : Finset (Fin 157) := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    have hR63 : 57 ≤ R.card := card_roots_ge_57 S hcard hsize hmeet hdeg12
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, (mem_filter.mp hr).2]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hrank_lo : 11 ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) :=
      two_distance_rank_ge_11 R (by omega) u hR_diag hR_off
    have hrank_hi : Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) ≤ 22 := by
      have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
        Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
      have := Submodule.finrank_mono hle; omega
    have hdeg12 : ∀ r ∈ R, 8 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card := by
      intro r hr
      have h12 := root_deg_ge_8 S hcard hsize hmeet hdeg12 (mem_filter.mp hr).2
      have heq : R.filter (fun s => inner ℝ (u r) (u s) = 1) =
          univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
            ∀ L ∈ S, r ∈ L → s ∉ L) := by
        ext s
        simp only [R, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hs11, h1⟩
          have hsr : s ≠ r := by
            intro h; subst h; rw [hdiag s, hs11] at h1; norm_num at h1
          rw [hoff r s hsr.symm] at h1
          have hno : ∀ L ∈ S, r ∈ L → s ∉ L := by
            by_contra h; rw [if_neg h] at h1; norm_num at h1
          exact ⟨hs11, hsr, hno⟩
        · rintro ⟨hs11, hsr, hno⟩
          exact ⟨hs11, by rw [hoff r s hsr.symm, if_pos hno]⟩
      rw [heq]; exact h12
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 :=
      fun r hr s hs _ h0 =>
        card_common_holes_roots S V u v0 huV hdiag hoff hv0_u htight r s
          (mem_filter.mp hr).2 (mem_filter.mp hs).2 h0
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      root_system_unsigned_edge_model R u hR_diag hR_off hR_conn hrank_lo hrank_hi hdeg12 hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    exact ⟨m0, hm0_le, a, b, G, hab, hdist, hactive, hgram, hG, hG_conn⟩

end Seed135Frame

-- Seed135EdgeTransfer

/- Componentwise form of Seed135Graph.root_system_unsigned_edge_model.
   Use the supplied integral Gram representation, retaining its coordinate
   bound after trimming. Adapted from the unsigned edge model in
   https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean
-/
namespace Seed135Frame
open Seed136Frame
open Finset
open scoped BigOperators

lemma component_transfer
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hdeg12 : ∀ r ∈ R, 8 ≤ (R.filter (fun s => inner ℝ (u r) (u s) = 1)).card)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4)
    {k m : ℕ} (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hα_Z : ∀ r ∈ R, ∃ c : Fin k → ℤ, u r = ∑ i, (c i : ℝ) • α i)
    (β : Fin k → Fin m → ℤ)
    (hβ_gram : ∀ i j, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)) :
    ∃ (m0 : ℕ) (_ : m0 ≤ m) (a b : {r // r ∈ R} → Fin m0),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m0)) ≠ {a s, b s}) ∧
      (∀ i : Fin m0, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  classical
  -- Transfer Gram matrix to z : {r // r ∈ R} → Fin m → ℤ
  choose c hc using fun r : {r // r ∈ R} => hα_Z r.1 r.2
  let z : {r // r ∈ R} → Fin m → ℤ := fun r t => ∑ i, c r i * β i t
  have hz_gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) := by
    intro r s
    rw [hc r, hc s, sum_inner]
    have h1 : ∀ i, inner ℝ ((c r i : ℝ) • α i) (∑ j, (c s j : ℝ) • α j) =
        ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
      intro i
      rw [inner_sum]
      exact sum_congr rfl fun j _ => by
        rw [inner_smul_left, inner_smul_right, conj_trivial, hβ_gram i j]; ring
    simp_rw [h1]
    have h2 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
      apply sum_congr rfl; intro t _
      simp only [z, Int.cast_sum, Int.cast_mul]
      rw [sum_mul]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
      apply sum_congr rfl; intro j _
      ring
    rw [h2]
    calc ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)
        = ∑ i, ∑ j, ∑ t : Fin m, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [mul_sum]
      _ = ∑ i, ∑ t : Fin m, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          apply sum_congr rfl; intro i _; rw [sum_comm]
      _ = ∑ t : Fin m, ∑ i, ∑ j, (c r i : ℝ) * (c s j : ℝ) * ((β i t : ℝ) * (β j t : ℝ)) := by
          rw [sum_comm]
  -- Each z r has squared norm 2, so exact support size 2 with entries ±1!
  have hz_sq2 : ∀ r : {r // r ∈ R}, ∑ t : Fin m, z r t ^ 2 = 2 := by
    intro r
    have h := hz_gram r r
    rw [hdiag r.1 r.2] at h
    have hcast : ((∑ t : Fin m, z r t ^ 2 : ℤ) : ℝ) = 2 := by
      push_cast; simpa [sq] using h.symm
    exact_mod_cast hcast
  have hz_pm1 : ∀ r : {r // r ∈ R}, ∀ t : Fin m, z r t = 0 ∨ z r t = 1 ∨ z r t = -1 := by
    intro r t
    have hle : z r t ^ 2 ≤ 2 := by
      rw [← hz_sq2 r]
      exact single_le_sum (fun x _ => sq_nonneg (z r x)) (mem_univ t)
    have hlt2 : z r t < 2 := by nlinarith
    have hgt2 : -2 < z r t := by nlinarith
    omega
  have hz_supp2 : ∀ r : {r // r ∈ R}, (univ.filter (fun t : Fin m => z r t ≠ 0)).card = 2 := by
    intro r
    have hsum : ∑ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 2 := by
      rw [← hz_sq2 r]
      exact sum_subset (subset_univ _) fun t _ ht => by
        simp only [mem_filter, mem_univ, true_and, not_not] at ht; simp [ht]
    have h1 : ∀ t ∈ univ.filter (fun t : Fin m => z r t ≠ 0), z r t ^ 2 = 1 := by
      intro t ht
      have hne : z r t ≠ 0 := (mem_filter.mp ht).2
      rcases hz_pm1 r t with h | h | h
      · exact absurd h hne
      · simp [h]
      · simp [h]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one] at hsum
    exact_mod_cast hsum
  -- No two distinct roots share the same 2-element support!
  have hsupp_inj : ∀ r1 r2 : {r // r ∈ R}, r1 ≠ r2 →
      univ.filter (fun t : Fin m => z r1 t ≠ 0) ≠ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by
    intro r1 r2 hr12 heq
    obtain ⟨i, j, hij, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
    have hsupp2 : univ.filter (fun t : Fin m => z r2 t ≠ 0) = {i, j} := heq.symm.trans hsupp1
    have hzero1 : ∀ t : Fin m, t ≠ i → t ≠ j → z r1 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hzero2 : ∀ t : Fin m, t ≠ i → t ≠ j → z r2 t = 0 := fun t hti htj => by
      by_contra hne
      have hm : t ∈ ({i, j} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, hne⟩
      simp [hti, htj] at hm
    have hne1i : z r1 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne1j : z r1 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r1 t ≠ 0) := by rw [hsupp1]; simp
      exact (mem_filter.mp hm).2
    have hne2i : z r2 i ≠ 0 := by
      have hm : i ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hne2j : z r2 j ≠ 0 := by
      have hm : j ∈ univ.filter (fun t : Fin m => z r2 t ≠ 0) := by rw [hsupp2]; simp
      exact (mem_filter.mp hm).2
    have hdot12 : ∑ t : Fin m, z r1 t * z r2 t = z r1 i * z r2 i + z r1 j * z r2 j := by
      rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht; rw [hzero1 t ht.1 ht.2, zero_mul]),
        sum_insert (by simp [hij]), sum_singleton]
    have hdot12_real : inner ℝ (u r1.1) (u r2.1) = ((z r1 i * z r2 i + z r1 j * z r2 j : ℤ) : ℝ) := by
      rw [hz_gram r1 r2, ← hdot12]; push_cast; rfl
    have hdot12_0 : inner ℝ (u r1.1) (u r2.1) = 0 ∧ z r1 i * z r2 i + z r1 j * z r2 j = 0 := by
      rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h0 | h1
      · refine ⟨h0, ?_⟩
        rw [h0] at hdot12_real; exact_mod_cast hdot12_real.symm
      · exfalso
        rw [h1] at hdot12_real
        have hz1 : z r1 i * z r2 i + z r1 j * z r2 j = 1 := by exact_mod_cast hdot12_real.symm
        have hp1 : z r1 i * z r2 i = 1 ∨ z r1 i * z r2 i = -1 := by
          rcases hz_pm1 r1 i with h|h|h <;> rcases hz_pm1 r2 i with h'|h'|h'
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h hne1i
          · exact absurd h' hne2i
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2i
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        have hp2 : z r1 j * z r2 j = 1 ∨ z r1 j * z r2 j = -1 := by
          rcases hz_pm1 r1 j with h|h|h <;> rcases hz_pm1 r2 j with h'|h'|h'
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h hne1j
          · exact absurd h' hne2j
          · left; rw [h, h']; norm_num
          · right; rw [h, h']; norm_num
          · exact absurd h' hne2j
          · right; rw [h, h']; norm_num
          · left; rw [h, h']; norm_num
        omega
    -- Every neighbor s of r1 in R has inner (u r2) (u s) = 1!
    have hsub_nb : R.filter (fun s => inner ℝ (u r1.1) (u s) = 1) ⊆
        R.filter (fun s => inner ℝ (u r1.1) (u s) = 1 ∧ inner ℝ (u r2.1) (u s) = 1) := by
      intro s hs
      obtain ⟨hsR, hs1⟩ := mem_filter.mp hs
      refine mem_filter.mpr ⟨hsR, hs1, ?_⟩
      let sr : {r // r ∈ R} := ⟨s, hsR⟩
      have hds1 : z r1 i * z sr i + z r1 j * z sr j = 1 := by
        have h := hz_gram r1 sr
        rw [hs1] at h
        have hsum : ∑ t : Fin m, (z r1 t : ℝ) * (z sr t : ℝ) =
            ((z r1 i * z sr i + z r1 j * z sr j : ℤ) : ℝ) := by
          rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
            simp only [mem_insert, mem_singleton, not_or] at ht
            rw [hzero1 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton]
          push_cast; ring
        rw [hsum] at h
        exact_mod_cast h.symm
      have hds2_eq : inner ℝ (u r2.1) (u s) = ((z r2 i * z sr i + z r2 j * z sr j : ℤ) : ℝ) := by
        have h := hz_gram r2 sr
        rw [← sum_subset (subset_univ ({i, j} : Finset (Fin m))) (fun t _ ht => by
          simp only [mem_insert, mem_singleton, not_or] at ht
          rw [hzero2 t ht.1 ht.2]; simp), sum_insert (by simp [hij]), sum_singleton] at h
        push_cast; exact h
      have hs_ne2 : s ≠ r2.1 := by
        intro h; subst h; rw [hdot12_0.1] at hs1; norm_num at hs1
      have hds2_ge0 : (0 : ℝ) ≤ inner ℝ (u r2.1) (u s) := by
        rcases hoff r2.1 r2.2 s hsR hs_ne2.symm with h | h <;> linarith
      rw [hds2_eq] at hds2_ge0 ⊢
      have hz_ge0 : 0 ≤ z r2 i * z sr i + z r2 j * z sr j := by exact_mod_cast hds2_ge0
      have hz_eq1 : z r2 i * z sr i + z r2 j * z sr j = 1 := by
        have h1_pm : z r1 i = 1 ∨ z r1 i = -1 := (hz_pm1 r1 i).resolve_left hne1i
        have h1j_pm : z r1 j = 1 ∨ z r1 j = -1 := (hz_pm1 r1 j).resolve_left hne1j
        have h2_pm : z r2 i = 1 ∨ z r2 i = -1 := (hz_pm1 r2 i).resolve_left hne2i
        have h2j_pm : z r2 j = 1 ∨ z r2 j = -1 := (hz_pm1 r2 j).resolve_left hne2j
        have hxor : (z sr i = 0 ∧ (z sr j = 1 ∨ z sr j = -1)) ∨
            ((z sr i = 1 ∨ z sr i = -1) ∧ z sr j = 0) := by
          rcases hz_pm1 sr i with si|si|si <;> rcases hz_pm1 sr j with sj|sj|sj
          · rw [si, sj] at hds1; norm_num at hds1
          · left; exact ⟨si, Or.inl sj⟩
          · left; exact ⟨si, Or.inr sj⟩
          · right; exact ⟨Or.inl si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · right; exact ⟨Or.inr si, sj⟩
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
          · rcases h1_pm with a|a <;> rcases h1j_pm with b|b <;>
              (rw [a, b, si, sj] at hds1; norm_num at hds1)
        rcases hxor with ⟨si0, sj_pm⟩ | ⟨si_pm, sj0⟩
        · rw [si0, mul_zero, zero_add] at hz_ge0 ⊢
          rcases h2j_pm with a|a <;> rcases sj_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
        · rw [sj0, mul_zero, add_zero] at hz_ge0 ⊢
          rcases h2_pm with a|a <;> rcases si_pm with b|b <;>
            (rw [a, b] at hz_ge0 ⊢; omega)
      rw [hz_eq1]; norm_num
    have h12 := hdeg12 r1.1 r1.2
    have h4 := hcommon4 r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) hdot12_0.1
    have hle := card_le_card hsub_nb
    omega
  -- Consistent sign at every active coordinate!
  have hsign_eq : ∀ t : Fin m, ∀ r1 r2 : {r // r ∈ R},
      z r1 t ≠ 0 → z r2 t ≠ 0 → z r1 t = z r2 t := by
    intro t r1 r2 h1 h2
    by_cases hr12 : r1 = r2
    · rw [hr12]
    · obtain ⟨i1, j1, hij1, hsupp1⟩ := Finset.card_eq_two.mp (hz_supp2 r1)
      obtain ⟨i2, j2, hij2, hsupp2⟩ := Finset.card_eq_two.mp (hz_supp2 r2)
      -- Intersection of the two supports is strictly {t}
      have ht1 : t ∈ ({i1, j1} : Finset (Fin m)) := hsupp1 ▸ mem_filter.mpr ⟨mem_univ _, h1⟩
      have ht2 : t ∈ ({i2, j2} : Finset (Fin m)) := hsupp2 ▸ mem_filter.mpr ⟨mem_univ _, h2⟩
      have hinter_eq : (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
          (univ.filter (fun x : Fin m => z r2 x ≠ 0)) = {t} := by
        apply eq_of_subset_of_card_le
        · have hne_supp := hsupp_inj r1 r2 hr12
          have hcard_lt : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card < 2 := by
            have hle := card_le_card (inter_subset_left (s₁ := univ.filter (fun x => z r1 x ≠ 0))
              (s₂ := univ.filter (fun x => z r2 x ≠ 0)))
            rw [hz_supp2 r1] at hle
            by_contra hge
            have heq2 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
                (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 2 := by omega
            have hsub1 := eq_of_subset_of_card_le inter_subset_left (by rw [hz_supp2 r1, heq2])
            have hsub2 := eq_of_subset_of_card_le inter_subset_right (by rw [hz_supp2 r2, heq2])
            exact hne_supp (hsub1.symm.trans hsub2)
          have ht_in : t ∈ (univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0)) :=
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩
          have hcard1 : ((univ.filter (fun x : Fin m => z r1 x ≠ 0)) ∩
              (univ.filter (fun x : Fin m => z r2 x ≠ 0))).card = 1 := by
            have := card_pos.mpr ⟨t, ht_in⟩; omega
          obtain ⟨w, hw⟩ := card_eq_one.mp hcard1
          rw [hw] at ht_in ⊢
          have htw : t = w := mem_singleton.mp ht_in
          rw [htw]
        · rw [card_singleton]
          exact card_pos.mpr ⟨t, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, mem_filter.mpr ⟨mem_univ _, h2⟩⟩⟩
      have hdot : inner ℝ (u r1.1) (u r2.1) = ((z r1 t * z r2 t : ℤ) : ℝ) := by
        rw [hz_gram r1 r2]
        rw [← sum_subset (subset_univ ({t} : Finset (Fin m))) (fun x _ hx => by
          have hxt : x ≠ t := by simpa using hx
          by_contra hne
          have h1' : z r1 x ≠ 0 := fun h => hne (by simp [h])
          have h2' : z r2 x ≠ 0 := fun h => hne (by simp [h])
          have hm : x ∈ ({t} : Finset (Fin m)) := hinter_eq ▸
            mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1'⟩, mem_filter.mpr ⟨mem_univ _, h2'⟩⟩
          exact hxt (mem_singleton.mp hm)), sum_singleton]
        push_cast; rfl
      have hge0 : (0 : ℝ) ≤ inner ℝ (u r1.1) (u r2.1) := by
        rcases hoff r1.1 r1.2 r2.1 r2.2 (fun h => hr12 (Subtype.ext h)) with h | h <;> linarith
      rw [hdot] at hge0
      have hz_ge0 : 0 ≤ z r1 t * z r2 t := by exact_mod_cast hge0
      rcases (hz_pm1 r1 t).resolve_left h1 with ha|ha <;>
        rcases (hz_pm1 r2 t).resolve_left h2 with hb|hb
      · rw [ha, hb]
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb] at hz_ge0; norm_num at hz_ge0
      · rw [ha, hb]
  -- Trim to active vertices V0 and flip signs!
  let V0 : Finset (Fin m) := univ.filter (fun t : Fin m => ∃ r : {r // r ∈ R}, z r t ≠ 0)
  let m0 : ℕ := V0.card
  have hm0_le : m0 ≤ m := (card_le_card (subset_univ V0)).trans (by simp)
  let eV : Fin m0 ≃ {t : Fin m // t ∈ V0} := (Fintype.equivFinOfCardEq (by simp [m0])).symm
  let σ : Fin m → ℤ := fun t =>
    if h : ∃ r : {r // r ∈ R}, z r t ≠ 0 then z h.choose t else 1
  have hσ_sq : ∀ t : Fin m, σ t * σ t = 1 := by
    intro t
    by_cases h : ∃ r : {r // r ∈ R}, z r t ≠ 0
    · simp only [σ, dif_pos h]
      rcases hz_pm1 h.choose t with h0 | h1 | h1
      · exact absurd h0 h.choose_spec
      · simp [h1]
      · simp [h1]
    · simp only [σ, dif_neg h, mul_one]
  have hflip : ∀ (r : {r // r ∈ R}) (t : Fin m),
      σ t * z r t = if z r t ≠ 0 then 1 else 0 := by
    intro r t
    by_cases hne : z r t ≠ 0
    · have hex : ∃ s : {s // s ∈ R}, z s t ≠ 0 := ⟨r, hne⟩
      simp only [σ, dif_pos hex, if_pos hne]
      rw [hsign_eq t hex.choose r hex.choose_spec hne]
      rcases hz_pm1 r t with h0 | h1 | h1
      · exact absurd h0 hne
      · simp [h1]
      · simp [h1]
    · push Not at hne; simp [hne]
  -- Extract the 2 active endpoints (a r, b r) in Fin m0 for each root r
  have hsupp_V0 : ∀ r : {r // r ∈ R},
      (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card = 2 := by
    intro r
    have hcard_eq : (univ.filter (fun i : Fin m0 => z r (eV i).1 ≠ 0)).card =
        (univ.filter (fun t : Fin m => z r t ≠ 0)).card := by
      apply Finset.card_bij (fun i _ => (eV i).1)
      · intro i hi; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ h; exact eV.injective (Subtype.ext h)
      · intro t ht
        have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r, (mem_filter.mp ht).2⟩
        refine ⟨eV.symm ⟨t, htV⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · simpa [Equiv.apply_symm_apply] using (mem_filter.mp ht).2
        · simp [Equiv.apply_symm_apply]
    rw [hcard_eq, hz_supp2 r]
  choose a b hab hsupp_ab using fun r : {r // r ∈ R} => Finset.card_eq_two.mp (hsupp_V0 r)
  refine ⟨m0, hm0_le, a, b, hab, ?_, ?_, ?_⟩
  · -- Distinct edges
    intro r1 r2 hr12 heq
    apply hsupp_inj r1 r2 hr12
    ext t
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h1
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r1, h1⟩
      let i := eV.symm ⟨t, htV⟩
      have hi1 : i ∈ ({a r1, b r1} : Finset (Fin m0)) := by
        rw [← hsupp_ab r1]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h1⟩
      rw [heq, ← hsupp_ab r2] at hi1
      simpa [i] using (mem_filter.mp hi1).2
    · intro h2
      have htV : t ∈ V0 := mem_filter.mpr ⟨mem_univ _, r2, h2⟩
      let i := eV.symm ⟨t, htV⟩
      have hi2 : i ∈ ({a r2, b r2} : Finset (Fin m0)) := by
        rw [← hsupp_ab r2]; exact mem_filter.mpr ⟨mem_univ _, by simpa [i] using h2⟩
      rw [← heq, ← hsupp_ab r1] at hi2
      simpa [i] using (mem_filter.mp hi2).2
  · -- Every vertex in Fin m0 is active
    intro i
    obtain ⟨r, hr⟩ := (mem_filter.mp (eV i).2).2
    have hi : i ∈ ({a r, b r} : Finset (Fin m0)) := by
      rw [← hsupp_ab r]; exact mem_filter.mpr ⟨mem_univ _, hr⟩
    exact ⟨r, by simpa using hi⟩
  · -- Exact Gram match
    intro r s
    rw [hz_gram r s]
    have hstep1 : ∑ t : Fin m, (z r t : ℝ) * (z s t : ℝ) =
        ∑ t ∈ V0, ((σ t * z r t : ℤ) : ℝ) * ((σ t * z s t : ℤ) : ℝ) := by
      rw [← sum_subset (subset_univ V0) (fun t _ ht => by
        simp only [V0, mem_filter, mem_univ, true_and, not_exists, not_not] at ht
        rw [ht r]; simp)]
      apply sum_congr rfl; intro t _
      have hsq : ((σ t * σ t : ℤ) : ℝ) = 1 := by rw [hσ_sq t]; norm_num
      push_cast at hsq ⊢
      calc (z r t : ℝ) * (z s t : ℝ)
          = ((σ t : ℝ) * (σ t : ℝ)) * ((z r t : ℝ) * (z s t : ℝ)) := by rw [hsq, one_mul]
        _ = (σ t : ℝ) * (z r t : ℝ) * ((σ t : ℝ) * (z s t : ℝ)) := by ring
    rw [hstep1]
    apply Finset.sum_bij (fun t ht => eV.symm ⟨t, ht⟩)
    · intro _ _; exact mem_univ _
    · intro t1 h1 t2 h2 heq
      exact congrArg Subtype.val (eV.symm.injective heq)
    · intro i _; exact ⟨(eV i).1, (eV i).2, by simp⟩
    · intro t ht
      rw [hflip r t, hflip s t]
      have hm : ∀ (w : {r // r ∈ R}),
          (z w t ≠ 0) ↔ (eV.symm ⟨t, ht⟩ = a w ∨ eV.symm ⟨t, ht⟩ = b w) := by
        intro w
        have h1 : eV.symm ⟨t, ht⟩ ∈ ({a w, b w} : Finset (Fin m0)) ↔
            eV.symm ⟨t, ht⟩ ∈ univ.filter (fun i : Fin m0 => z w (eV i).1 ≠ 0) := by
          rw [hsupp_ab w]
        simpa [Equiv.apply_symm_apply] using h1.symm
      by_cases hr : z r t ≠ 0 <;> by_cases hs : z s t ≠ 0 <;>
        simp [hr, hs, (hm r).mp, (hm s).mp, mt (hm r).mpr, mt (hm s).mpr]


end Seed135Frame

-- Seed135Tree

/- Low-rank extension of Seed136Tree (adapted there from Left to Solve PR 101570).
   Keep the original proof independent. The A case only needs rank two, the D
   case gets rank four from valence, and the affine exclusions now leave three
   finite exceptional diagrams, with a permutation witnessing the entire Gram. -/
namespace Seed135Frame
open Finset Seed136Frame
open scoped BigOperators
section TreeClassification

private def IsExceptional {k : ℕ} (α : Fin k → EuclideanSpace ℝ (Fin 157)) : Prop :=
  6 ≤ k ∧ k ≤ 8 ∧ ∃ e : Equiv.Perm (Fin k), ∀ i j : Fin k,
    inner ℝ (α (e i)) (α (e j)) = (eCartan i.val j.val : ℝ)

private def eDepth (i : ℕ) : ℕ :=
  if i ≤ 1 then i else if i ≤ 3 then i - 1 else i - 3

private def eSide (i : ℕ) : ℕ :=
  if i ≤ 1 then 1 else if i ≤ 3 then 2 else 3

private def eNext (i j : ℕ) : Prop :=
  eDepth j = eDepth i + 1 ∧ (i = 0 ∨ eSide i = eSide j)

private instance (i j : ℕ) : Decidable (eNext i j) := by unfold eNext; infer_instance

private lemma eCartan_next : ∀ i j : Fin 8,
    eCartan i.val j.val = if i.val = j.val then 2 else
      if eNext i.val j.val ∨ eNext j.val i.val then -1 else 0 := by decide

private lemma exceptional_of_arms {k : ℕ}
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (c0 w1 w2 w3 : Fin k) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (hn1 : w1 ∈ G.neighborFinset c0) (hn2 : w2 ∈ G.neighborFinset c0)
    (hn3 : w3 ∈ G.neighborFinset c0) (h6 : 6 ≤ k) (h8 : k ≤ 8) :
    let P : (u : Fin k) → {p : G.Walk c0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path c0 u).choose, (hG_tree.existsUnique_path c0 u).choose_spec.1⟩
    let arm : Fin k → Finset (Fin k) := fun u =>
      (univ.erase c0).filter (fun v => (P v).1.getVert 1 = u)
    (P c0).1.length = 0 →
    (arm w1).card = 1 → (arm w2).card = 2 → (arm w3).card = k - 4 →
    (∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, 1 ≤ d → d ≤ (arm u).card →
        ∃ v ∈ arm u, (P v).1.length = d) →
    (∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
      (P v1).1.length = d → (P v2).1.length = d → v1 = v2) →
    (∀ u ∈ G.neighborFinset c0, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
      (P v2).1.length = (P v1).1.length + 1 → G.Adj v1 v2) →
    (∀ u ∈ G.neighborFinset c0, u ∈ arm u ∧ (P u).1.length = 1) →
    (∀ x y : Fin k, x ≠ y → Disjoint (arm x) (arm y)) →
    (∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u,
      ∀ w : Fin k, G.Adj v w → (P w).1.length = (P v).1.length + 1 → w ∈ arm u) →
    IsExceptional α := by
  classical
  intro P arm hc h1 h2 h3 vert uniq step first disj nextArm
  let side : Fin k → Fin k := fun i =>
    if i.val ≤ 1 then w1 else if i.val ≤ 3 then w2 else w3
  have hs : ∀ i, side i ∈ G.neighborFinset c0 := by
    intro i
    unfold side
    split_ifs <;> assumption
  have same : ∀ i j, side i = side j ↔ eSide i.val = eSide j.val := by
    intro i j
    unfold side eSide
    split_ifs <;> simp [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  have hex : ∀ i : Fin k, ∃ v, (P v).1.length = eDepth i.val ∧
      (i.val = 0 → v = c0) ∧ (i.val ≠ 0 → v ∈ arm (side i)) := by
    intro i
    by_cases hi : i.val = 0
    · exact ⟨c0, by rw [hc, hi]; rfl, fun _ => rfl, fun h => (h hi).elim⟩
    obtain ⟨v,hv,hd⟩ := vert (side i) (hs i) (eDepth i.val)
      (by unfold eDepth; split_ifs <;> omega)
      (by unfold side eDepth; split_ifs <;> omega)
    exact ⟨v, hd, fun h => (hi h).elim, fun _ => hv⟩
  choose f hf using hex
  have hd (i) := (hf i).1
  have hm (i) := (hf i).2.2
  have hn (i j : Fin k) (h : f i = f j) : eDepth i.val = eDepth j.val := by
    rw [← hd, ← hd, h]
  have inj : Function.Injective f := by
    intro i j hij
    have h := hn i j hij
    apply Fin.ext
    by_cases hi : i.val = 0
    · unfold eDepth at h; split_ifs at h <;> omega
    by_cases hj : j.val = 0
    · unfold eDepth at h; split_ifs at h <;> omega
    have he : side i = side j := by
      by_contra ne
      exact disjoint_left.mp (disj _ _ ne) (hm i hi) (hij.symm ▸ hm j hj)
    have ht := (same i j).mp he
    unfold eDepth at h
    unfold eSide at ht
    split_ifs at h ht <;> omega
  have forward (i j : Fin k) (ha : G.Adj (f i) (f j))
      (hl : (P (f j)).1.length = (P (f i)).1.length + 1) : eNext i.val j.val := by
    refine ⟨by rw [← hd, ← hd]; exact hl, ?_⟩
    by_cases hi : i.val = 0
    · exact Or.inl hi
    have hj : j.val ≠ 0 := by
      intro hz
      rw [(hf j).2.1 hz, hc] at hl
      omega
    right
    apply (same i j).mp
    by_contra h
    exact disjoint_left.mp (disj _ _ h) (nextArm _ (hs i) _ (hm i hi) _ ha hl) (hm j hj)
  have backward (i j : Fin k) (h : eNext i.val j.val) : G.Adj (f i) (f j) := by
    have hl : (P (f j)).1.length = (P (f i)).1.length + 1 := by rw [hd, hd]; exact h.1
    have hj : j.val ≠ 0 := by
      intro hz
      rw [(hf j).2.1 hz, hc] at hl
      omega
    by_cases hi : i.val = 0
    · rw [(hf i).2.1 hi, hc, zero_add] at hl
      have ht := first _ (hs j)
      have he := uniq _ (hs j) 1 _ (hm j hj) _ ht.1 hl ht.2
      rw [(hf i).2.1 hi, he]
      exact (SimpleGraph.mem_neighborFinset G _ _).mp (hs j)
    have he := (same i j).mpr (h.2.resolve_left hi)
    exact step _ (hs i) _ (hm i hi) _ (by rw [he]; exact hm j hj) hl
  refine ⟨h6,h8,Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), ?_⟩
  intro i j
  change inner ℝ (α (f i)) (α (f j)) = (eCartan i.val j.val : ℝ)
  have hcij := eCartan_next ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  dsimp only at hcij
  rw [hcij]
  by_cases hij : i.val = j.val
  · rw [if_pos hij, Fin.ext hij, hdiag]
    norm_num
  rw [if_neg hij]
  split_ifs with h
  · have ha := h.elim (backward i j) (fun hji => (backward j i hji).symm)
    rw [(hG_adj _ _).mp ha]
    norm_num
  · have hna : ¬ G.Adj (f i) (f j) := by
      intro ha
      rcases tree_edge_dichotomy G hG_tree c0 _ _ ha with p|p
      · exact h (Or.inl (forward i j ha p.2))
      · exact h (Or.inr (forward j i ha.symm p.2))
    rw [(hoff _ _ (fun he => hij (congrArg Fin.val (inj he)))).resolve_right
      (fun he => hna ((hG_adj _ _).mpr he))]
    norm_num

private lemma simple_root_tree_props_low {k : ℕ} (hk : 1 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (hconn : ∀ A B : Finset (Fin k), A ∪ B = univ → Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) → A.Nonempty → B.Nonempty → False)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1) :
    G.IsTree ∧ (∀ v : Fin k, (G.neighborFinset v).card ≤ 3) ∧
      (∀ a b : Fin k, (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b) := by
  classical
  have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
    SimpleGraph.mem_neighborFinset G u w
  -- Positive definiteness of Cartan quadratic form Q(c)
  have hQ_pos : ∀ c : Fin k → ℝ, (∃ i, c i ≠ 0) →
      0 < 2 * (∑ i : Fin k, c i ^ 2) - ∑ i : Fin k, ∑ j : Fin k,
        if G.Adj i j then c i * c j else 0 := by
    intro c ⟨i0, hi0⟩
    let v : EuclideanSpace ℝ (Fin 157) := ∑ i : Fin k, c i • α i
    have hv_ne : v ≠ 0 := by
      intro h0
      exact hi0 ((Fintype.linearIndependent_iff.mp hind) c h0 i0)
    have hpos : 0 < inner ℝ v v :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hv_ne))
    have hexp : inner ℝ v v = 2 * (∑ i : Fin k, c i ^ 2) -
        ∑ i : Fin k, ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
      simp only [v, sum_inner]
      have h1 : ∀ i : Fin k, inner ℝ (c i • α i) (∑ j : Fin k, c j • α j) =
          2 * c i ^ 2 - ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
        intro i
        rw [inner_sum]
        have hterm : ∀ j : Fin k, inner ℝ (c i • α i) (c j • α j) =
            (if j = i then 2 * c i ^ 2 else 0) - if G.Adj i j then c i * c j else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, conj_trivial]
          by_cases hij : j = i
          · subst hij
            have hna : ¬ G.Adj j j := G.loopless.irrefl j
            rw [if_pos rfl, if_neg hna, hdiag j]; ring
          · rw [if_neg hij]
            rcases hoff i j (Ne.symm hij) with h0 | h1
            · have hna : ¬ G.Adj i j := by simp only [hG_adj, h0]; norm_num
              rw [if_neg hna, h0]; ring
            · have ha : G.Adj i j := (hG_adj i j).mpr h1
              rw [if_pos ha, h1]; ring
        simp_rw [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
      simp_rw [h1, sum_sub_distrib, ← mul_sum]
    linarith
  -- Subgraph comparison for nonnegative weights: if E ⊆ G.Adj (symmetric), then 0 < 2 ∑ c^2 - ∑_{E} c_i c_j
  have hQ_sub : ∀ (c : Fin k → ℝ), (∀ i, 0 ≤ c i) → (∃ i, c i ≠ 0) →
      ∀ (E : Finset (Fin k × Fin k)),
        (∀ p ∈ E, G.Adj p.1 p.2) →
        ∑ p ∈ E, c p.1 * c p.2 < 2 * ∑ i : Fin k, c i ^ 2 := by
    intro c hnn hne E hE
    have hlt := hQ_pos c hne
    have hle : ∑ p ∈ E, c p.1 * c p.2 ≤
        ∑ i : Fin k, ∑ j : Fin k, if G.Adj i j then c i * c j else 0 := by
      have hprod : ∑ i : Fin k, ∑ j : Fin k, (if G.Adj i j then c i * c j else 0) =
          ∑ p : Fin k × Fin k, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
        (Fintype.sum_prod_type' _).symm
      rw [hprod]
      calc ∑ p ∈ E, c p.1 * c p.2
          = ∑ p ∈ E, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
              sum_congr rfl fun p hp => by rw [if_pos (hE p hp)]
        _ ≤ ∑ p : Fin k × Fin k, if G.Adj p.1 p.2 then c p.1 * c p.2 else 0 :=
              sum_le_sum_of_subset_of_nonneg (subset_univ E) fun p _ _ => by
                split_ifs
                · exact mul_nonneg (hnn p.1) (hnn p.2)
                · exact le_rfl
    linarith
  -- Step 1: G is connected
  have hG_conn : G.Connected := by
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    let i0 : Fin k := ⟨0, by omega⟩
    have hreach : ∀ v : Fin k, G.Reachable i0 v := by
      intro v
      by_contra hnr
      let A := univ.filter (fun x : Fin k => G.Reachable i0 x)
      let B := univ.filter (fun x : Fin k => ¬ G.Reachable i0 x)
      have hAB : A ∪ B = univ := by ext x; simp only [A, B, mem_union, mem_filter, mem_univ, true_and]; tauto
      have hABd : Disjoint A B := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
      have hABo : ∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0 := by
        intro i hi j hj
        have hne : i ≠ j := fun h => (mem_filter.mp hj).2 (h ▸ (mem_filter.mp hi).2)
        rcases hoff i j hne with h0 | h1
        · exact h0
        · exfalso
          exact (mem_filter.mp hj).2 ((mem_filter.mp hi).2.trans (SimpleGraph.Adj.reachable ((hG_adj i j).mpr h1)))
      exact hconn A B hAB hABd hABo
        ⟨i0, mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl i0⟩⟩
        ⟨v, mem_filter.mpr ⟨mem_univ _, hnr⟩⟩
    exact SimpleGraph.Connected.mk fun u v => (hreach u).symm.trans (hreach v)
  -- Step 2: G is acyclic (no simple cycle)
  have hG_acyclic : G.IsAcyclic := by
    intro v w hw
    have hlen : 3 ≤ w.length := hw.three_le_length
    have hnodup : w.support.tail.Nodup := hw.support_nodup
    have htail_len : w.support.tail.length = w.length := by
      rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
    -- Index vertices by t : Fin w.length via getVert t
    have hgv_inj : Function.Injective (fun t : Fin w.length => w.getVert t.val) := by
      intro t1 t2 heq
      -- w.support.tail has length w.length and elements [getVert 1, ..., getVert w.length]
      -- with getVert w.length = v = getVert 0!
      have hidx : ∀ t : Fin w.length,
          w.getVert t.val = w.support.tail[(t.val + w.length - 1) % w.length]'(by
            rw [htail_len]; exact Nat.mod_lt _ (by omega)) := by
        intro t
        have htail_get : ∀ j (hj : j < w.length),
            w.support.tail[j]'(by rw [htail_len]; exact hj) = w.getVert (j + 1) := by
          intro j hj
          rw [List.getElem_tail, SimpleGraph.Walk.getVert_eq_support_getElem w (by omega)]
        by_cases ht0 : t.val = 0
        · have hmod : (t.val + w.length - 1) % w.length = w.length - 1 := by
            rw [ht0, zero_add, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [htail_get (w.length - 1) (by omega), show w.length - 1 + 1 = w.length by omega,
            SimpleGraph.Walk.getVert_length, ht0, SimpleGraph.Walk.getVert_zero]
        · have hmod : (t.val + w.length - 1) % w.length = t.val - 1 := by
            have h1 : t.val + w.length - 1 = (t.val - 1) + w.length := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod]
          rw [htail_get (t.val - 1) (by omega), show t.val - 1 + 1 = t.val by omega]
      dsimp only at heq
      rw [hidx t1, hidx t2] at heq
      have hmeq := (List.Nodup.getElem_inj_iff hnodup).mp heq
      ext
      by_cases h1 : t1.val = 0 <;> by_cases h2 : t2.val = 0
      · omega
      · have m1 : (t1.val + w.length - 1) % w.length = w.length - 1 := by
          rw [h1, zero_add, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = t2.val - 1 := by
          rw [show t2.val + w.length - 1 = (t2.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (t1.val + w.length - 1) % w.length = t1.val - 1 := by
          rw [show t1.val + w.length - 1 = (t1.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = w.length - 1 := by
          rw [h2, zero_add, Nat.mod_eq_of_lt (by omega)]
        omega
      · have m1 : (t1.val + w.length - 1) % w.length = t1.val - 1 := by
          rw [show t1.val + w.length - 1 = (t1.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have m2 : (t2.val + w.length - 1) % w.length = t2.val - 1 := by
          rw [show t2.val + w.length - 1 = (t2.val - 1) + w.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    let S : Finset (Fin k) := univ.image (fun t : Fin w.length => w.getVert t.val)
    have hScard : S.card = w.length := by
      rw [card_image_of_injective _ hgv_inj, card_univ, Fintype.card_fin]
    let c : Fin k → ℝ := fun i => if i ∈ S then 1 else 0
    have hadj_step : ∀ t : Fin w.length,
        G.Adj (w.getVert t.val) (w.getVert ((t.val + 1) % w.length)) := by
      intro t
      by_cases hlast : t.val + 1 = w.length
      · rw [hlast, Nat.mod_self, SimpleGraph.Walk.getVert_zero]
        have h := w.adj_getVert_succ (show t.val < w.length from t.2)
        rwa [hlast, SimpleGraph.Walk.getVert_length] at h
      · rw [Nat.mod_eq_of_lt (by omega)]
        exact w.adj_getVert_succ t.2
    -- Build 2 * w.length directed edges inside S
    let f1 : Fin w.length → Fin k × Fin k := fun t =>
      (w.getVert t.val, w.getVert ((t.val + 1) % w.length))
    let f2 : Fin w.length → Fin k × Fin k := fun t =>
      (w.getVert ((t.val + 1) % w.length), w.getVert t.val)
    let E1 : Finset (Fin k × Fin k) := univ.image f1
    let E2 : Finset (Fin k × Fin k) := univ.image f2
    have hE1_card : E1.card = w.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => hgv_inj (congrArg Prod.fst h)),
        card_univ, Fintype.card_fin]
    have hE2_card : E2.card = w.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => hgv_inj (congrArg Prod.snd h)),
        card_univ, Fintype.card_fin]
    have hE_disj : Disjoint E1 E2 := by
      apply disjoint_left.mpr
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨t1, _, rfl⟩
      rcases mem_image.mp hp2 with ⟨t2, _, heq⟩
      have hfst : w.getVert ((t2.val + 1) % w.length) = w.getVert t1.val := congrArg Prod.fst heq
      have hsnd : w.getVert t2.val = w.getVert ((t1.val + 1) % w.length) := congrArg Prod.snd heq
      have eq1 : (⟨(t2.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩ : Fin w.length) = t1 :=
        hgv_inj hfst
      have eq2 : t2 = ⟨(t1.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩ := hgv_inj hsnd
      have v1 : (t2.val + 1) % w.length = t1.val := congrArg Fin.val eq1
      have v2 : t2.val = (t1.val + 1) % w.length := congrArg Fin.val eq2
      -- Then (t1 + 2) ≡ t1 (mod w.length), contradicting w.length ≥ 3!
      have hmod2 : (t1.val + 2) % w.length = t1.val := by
        calc (t1.val + 2) % w.length
            = ((t1.val + 1) + 1) % w.length := by rw [show t1.val + 2 = (t1.val + 1) + 1 by omega]
          _ = ((t1.val + 1) % w.length + 1) % w.length := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < w.length)]
          _ = (t2.val + 1) % w.length := by rw [← v2]
          _ = t1.val := v1
      have hlt1 : t1.val < w.length := t1.2
      by_cases hc2 : t1.val + 2 < w.length
      · rw [Nat.mod_eq_of_lt hc2] at hmod2; omega
      · have hsub : t1.val + 2 = (t1.val + 2 - w.length) + w.length := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num)
      ⟨w.getVert 0, by
        have hmem : w.getVert 0 ∈ S := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
        simp only [c, if_pos hmem]; norm_num⟩ (E1 ∪ E2) (fun p hp => by
          rcases mem_union.mp hp with hp1 | hp2
          · rcases mem_image.mp hp1 with ⟨t, _, rfl⟩; exact hadj_step t
          · rcases mem_image.mp hp2 with ⟨t, _, rfl⟩; exact (hadj_step t).symm)
    have hlhs : ∑ p ∈ E1 ∪ E2, c p.1 * c p.2 = 2 * (w.length : ℝ) := by
      have h1 : ∀ p ∈ E1 ∪ E2, c p.1 * c p.2 = 1 := by
        intro p hp
        rcases mem_union.mp hp with hp1 | hp2
        · rcases mem_image.mp hp1 with ⟨t, _, rfl⟩
          have hm1 : w.getVert t.val ∈ S := mem_image.mpr ⟨t, mem_univ _, rfl⟩
          have hm2 : w.getVert ((t.val + 1) % w.length) ∈ S :=
            mem_image.mpr ⟨⟨(t.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩, mem_univ _, rfl⟩
          dsimp only [f1]
          simp only [c, if_pos hm1, if_pos hm2, mul_one]
        · rcases mem_image.mp hp2 with ⟨t, _, rfl⟩
          have hm1 : w.getVert t.val ∈ S := mem_image.mpr ⟨t, mem_univ _, rfl⟩
          have hm2 : w.getVert ((t.val + 1) % w.length) ∈ S :=
            mem_image.mpr ⟨⟨(t.val + 1) % w.length, Nat.mod_lt _ (by omega)⟩, mem_univ _, rfl⟩
          dsimp only [f2]
          simp only [c, if_pos hm1, if_pos hm2, mul_one]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint hE_disj,
        hE1_card, hE2_card]
      push_cast; ring
    have hrhs : ∑ i : Fin k, c i ^ 2 = (w.length : ℝ) := by
      have h1 : ∀ i : Fin k, c i ^ 2 = if i ∈ S then 1 else 0 := fun i => by
        simp only [c]; split_ifs <;> norm_num
      simp_rw [h1, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one, hScard]
    rw [hlhs, hrhs] at hlt
    linarith
  have hG_tree : G.IsTree := ⟨hG_conn, hG_acyclic⟩
  have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
    fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
  -- Helper: degree ≤ 3 (ruling out tilde D_4)
  have hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3 := by
    intro v
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (G.neighborFinset v).card by omega)
    have hv_not_T : v ∉ T := fun hvT => G.loopless.irrefl v (hmem_nb.mp (hTsub hvT))
    let c : Fin k → ℝ := fun i => if i = v then 2 else if i ∈ T then 1 else 0
    let E : Finset (Fin k × Fin k) := (T.image (fun x => (v, x))) ∪ (T.image (fun x => (x, v)))
    have hE_disj : Disjoint (T.image (fun x => (v, x))) (T.image (fun x => (x, v))) := by
      apply disjoint_left.mpr
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hyv : y = v := (Prod.mk.inj heq).1
      exact hv_not_T (hyv ▸ hy)
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num) ⟨v, by simp [c]⟩ E (by
      intro p hp
      rcases mem_union.mp hp with h1 | h2
      · rcases mem_image.mp h1 with ⟨x, hx, rfl⟩; exact hmem_nb.mp (hTsub hx)
      · rcases mem_image.mp h2 with ⟨x, hx, rfl⟩; exact (hmem_nb.mp (hTsub hx)).symm)
    have hlhs : ∑ p ∈ E, c p.1 * c p.2 = 16 := by
      rw [sum_union hE_disj, sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
        sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      have h1 : ∀ x ∈ T, c v * c x = 2 := fun x hx => by
        have hxv : x ≠ v := fun h => hv_not_T (h ▸ hx)
        simp [c, hxv, hx]
      have h2 : ∀ x ∈ T, c x * c v = 2 := fun x hx => by rw [mul_comm]; exact h1 x hx
      rw [sum_congr rfl h1, sum_congr rfl h2, sum_const, nsmul_eq_mul, hTcard]
      norm_num
    have hrhs : ∑ i : Fin k, c i ^ 2 = 8 := by
      have hsplit : ∑ i : Fin k, c i ^ 2 = c v ^ 2 + ∑ i ∈ T, c i ^ 2 := by
        rw [← sum_subset (subset_univ (insert v T))]
        · rw [sum_insert hv_not_T]
        · intro i _ hi
          simp only [mem_insert, not_or] at hi
          simp [c, hi.1, hi.2]
      rw [hsplit]
      have hcv : c v ^ 2 = 4 := by simp [c]; norm_num
      have hT1 : ∀ i ∈ T, c i ^ 2 = 1 := fun i hi => by
        have hiv : i ≠ v := fun h => hv_not_T (h ▸ hi)
        simp [c, hiv, hi]
      rw [hcv, sum_congr rfl hT1, sum_const, nsmul_eq_mul, mul_one, hTcard]
      norm_num
    rw [hlhs, hrhs] at hlt
    linarith
  -- Helper: at most one vertex of degree 3 (ruling out double fork tilde D_m)
  have hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b := by
    intro a b ha3 hb3
    by_contra hab
    obtain ⟨p, hp⟩ := hG_conn.exists_isPath a b
    have hplen : 1 ≤ p.length := by
      cases p with
      | nil => exact absurd rfl hab
      | cons _ _ => simp
    let S : Finset (Fin k) := p.support.toFinset
    have hS_nodup : p.support.Nodup := hp.support_nodup
    have hScard : S.card = p.length + 1 := by
      rw [List.toFinset_card_of_nodup hS_nodup, SimpleGraph.Walk.length_support]
    -- Every neighbor of a other than p.getVert 1 is NOT in S
    have hna_sub : (G.neighborFinset a \ {p.getVert 1}).card ≥ 2 := by
      have h1 := card_sdiff_add_card_inter (G.neighborFinset a) {p.getVert 1}
      have h2 : (G.neighborFinset a ∩ {p.getVert 1}).card ≤ 1 := by
        exact (card_le_card inter_subset_right).trans (by simp)
      omega
    have hnb_sub : (G.neighborFinset b \ {p.getVert (p.length - 1)}).card ≥ 2 := by
      have h1 := card_sdiff_add_card_inter (G.neighborFinset b) {p.getVert (p.length - 1)}
      have h2 : (G.neighborFinset b ∩ {p.getVert (p.length - 1)}).card ≤ 1 := by
        exact (card_le_card inter_subset_right).trans (by simp)
      omega
    obtain ⟨Xa, hXa_sub, hXa_card⟩ := Finset.exists_subset_card_eq hna_sub
    obtain ⟨Xb, hXb_sub, hXb_card⟩ := Finset.exists_subset_card_eq hnb_sub
    have hXa_notS : ∀ x ∈ Xa, x ∉ S := by
      intro x hx hxS
      have hmem := mem_sdiff.mp (hXa_sub hx)
      have hax : G.Adj a x := hmem_nb.mp hmem.1
      have hx_ne1 : x ≠ p.getVert 1 := by simpa using hmem.2
      have hx_supp : x ∈ p.support := List.mem_toFinset.mp hxS
      have htake := huniq (p.takeUntil x hx_supp) (SimpleGraph.Walk.cons hax SimpleGraph.Walk.nil)
        (hp.takeUntil hx_supp) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hax.ne]))
      have hlen1 : (p.takeUntil x hx_supp).length = 1 := by rw [htake]; rfl
      have hgv1 : p.getVert 1 = x := by
        have hspec := SimpleGraph.Walk.take_spec p hx_supp
        conv_lhs => rw [← hspec]
        rw [SimpleGraph.Walk.getVert_append]
        simp [hlen1]
      exact hx_ne1 hgv1.symm
    have hXb_notS : ∀ y ∈ Xb, y ∉ S := by
      intro y hy hyS
      have hmem := mem_sdiff.mp (hXb_sub hy)
      have hby : G.Adj b y := hmem_nb.mp hmem.1
      have hy_ne : y ≠ p.getVert (p.length - 1) := by simpa using hmem.2
      have hy_supp : y ∈ p.support := List.mem_toFinset.mp hyS
      have hdrop := huniq (p.dropUntil y hy_supp) (SimpleGraph.Walk.cons hby.symm SimpleGraph.Walk.nil)
        (hp.dropUntil hy_supp) (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hby.ne']))
      have hlen_drop : (p.dropUntil y hy_supp).length = 1 := by rw [hdrop]; rfl
      have hlen_take : (p.takeUntil y hy_supp).length = p.length - 1 := by
        have h := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec p hy_supp)
        rw [SimpleGraph.Walk.length_append, hlen_drop] at h; omega
      have hgv : p.getVert (p.length - 1) = y := by
        have hspec := SimpleGraph.Walk.take_spec p hy_supp
        conv_lhs => rw [← hspec]
        rw [SimpleGraph.Walk.getVert_append]
        simp [hlen_take]
      exact hy_ne hgv.symm
    have hX_disj : Disjoint Xa Xb := by
      apply disjoint_left.mpr
      intro z hza hzb
      have haz : G.Adj a z := hmem_nb.mp (mem_sdiff.mp (hXa_sub hza)).1
      have hbz : G.Adj b z := hmem_nb.mp (mem_sdiff.mp (hXb_sub hzb)).1
      have hpath2 : (SimpleGraph.Walk.cons haz (SimpleGraph.Walk.cons hbz.symm SimpleGraph.Walk.nil)).IsPath := by
        refine SimpleGraph.Walk.IsPath.cons
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hbz.ne'])) ?_
        simp [haz.ne, hab]
      have hpeq := huniq p _ hp hpath2
      have hzS : z ∈ S := by
        rw [List.mem_toFinset, hpeq]; simp
      exact hXa_notS z hza hzS
    let c : Fin k → ℝ := fun i => if i ∈ S then 2 else if i ∈ Xa ∪ Xb then 1 else 0
    -- Build directed edges: along p (2 * p.length edges) + from a to Xa (4) + from b to Xb (4)
    let Ep1 : Finset (Fin k × Fin k) :=
      univ.image (fun t : Fin p.length => (p.getVert t.val, p.getVert (t.val + 1)))
    let Ep2 : Finset (Fin k × Fin k) :=
      univ.image (fun t : Fin p.length => (p.getVert (t.val + 1), p.getVert t.val))
    let Ea1 : Finset (Fin k × Fin k) := Xa.image (fun x => (a, x))
    let Ea2 : Finset (Fin k × Fin k) := Xa.image (fun x => (x, a))
    let Eb1 : Finset (Fin k × Fin k) := Xb.image (fun y => (b, y))
    let Eb2 : Finset (Fin k × Fin k) := Xb.image (fun y => (y, b))
    have hgv_inj : Function.Injective (fun t : Fin (p.length + 1) => p.getVert t.val) := by
      intro t1 t2 heq
      dsimp only at heq
      rw [SimpleGraph.Walk.getVert_eq_support_getElem p (by omega),
        SimpleGraph.Walk.getVert_eq_support_getElem p (by omega)] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hS_nodup).mp heq)
    have hEp1_card : Ep1.card = p.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => by
        have h1 : p.getVert t1.val = p.getVert t2.val := congrArg Prod.fst h
        have h2 := hgv_inj (a₁ := ⟨t1.val, by omega⟩) (a₂ := ⟨t2.val, by omega⟩) h1
        exact Fin.ext (Fin.mk.inj h2)), card_univ, Fintype.card_fin]
    have hEp2_card : Ep2.card = p.length := by
      rw [card_image_of_injective _ (fun t1 t2 h => by
        have h1 : p.getVert t1.val = p.getVert t2.val := congrArg Prod.snd h
        have h2 := hgv_inj (a₁ := ⟨t1.val, by omega⟩) (a₂ := ⟨t2.val, by omega⟩) h1
        exact Fin.ext (Fin.mk.inj h2)), card_univ, Fintype.card_fin]
    have hEp_disj : Disjoint Ep1 Ep2 := by
      apply disjoint_left.mpr
      intro q h1 h2
      rcases mem_image.mp h1 with ⟨t1, _, rfl⟩
      rcases mem_image.mp h2 with ⟨t2, _, heq⟩
      have h1' := Fin.mk.inj (hgv_inj (a₁ := ⟨t2.val + 1, by omega⟩) (a₂ := ⟨t1.val, by omega⟩) (congrArg Prod.fst heq))
      have h2' := Fin.mk.inj (hgv_inj (a₁ := ⟨t2.val, by omega⟩) (a₂ := ⟨t1.val + 1, by omega⟩) (congrArg Prod.snd heq))
      omega
    have haS : a ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support p)
    have hbS : b ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support p)
    have hE_all_disj1 : Disjoint (Ep1 ∪ Ep2) (Ea1 ∪ Ea2 ∪ (Eb1 ∪ Eb2)) := by
      apply disjoint_left.mpr
      intro q h1 h2
      have hqS : q.1 ∈ S ∧ q.2 ∈ S := by
        rcases mem_union.mp h1 with h | h <;> rcases mem_image.mp h with ⟨t, _, rfl⟩
        · exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),
            List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
        · exact ⟨List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _),
            List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)⟩
      rcases mem_union.mp h2 with ha | hb
      · rcases mem_union.mp ha with h | h <;> rcases mem_image.mp h with ⟨x, hx, rfl⟩
        · exact hXa_notS x hx hqS.2
        · exact hXa_notS x hx hqS.1
      · rcases mem_union.mp hb with h | h <;> rcases mem_image.mp h with ⟨y, hy, rfl⟩
        · exact hXb_notS y hy hqS.2
        · exact hXb_notS y hy hqS.1
    have hEa_disj : Disjoint Ea1 Ea2 := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hya : y = a := (Prod.mk.inj heq).1
      exact hXa_notS y hy (hya ▸ haS)
    have hEb_disj : Disjoint Eb1 Eb2 := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
      rcases mem_image.mp h2 with ⟨y, hy, heq⟩
      have hyb : y = b := (Prod.mk.inj heq).1
      exact hXb_notS y hy (hyb ▸ hbS)
    have hEab_disj : Disjoint (Ea1 ∪ Ea2) (Eb1 ∪ Eb2) := disjoint_left.mpr fun q h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1' <;> rcases mem_image.mp h1' with ⟨x, hx, rfl⟩ <;>
        rcases mem_union.mp h2 with h2' | h2' <;> rcases mem_image.mp h2' with ⟨y, hy, heq⟩
      · exact hab (Prod.mk.inj heq).1.symm
      · have hya : y = a := (Prod.mk.inj heq).1
        exact hXb_notS y hy (hya ▸ haS)
      · have hxb : x = b := (Prod.mk.inj heq).1.symm
        exact hXa_notS x hx (hxb ▸ hbS)
      · exact hab (Prod.mk.inj heq).2.symm
    let E := (Ep1 ∪ Ep2) ∪ ((Ea1 ∪ Ea2) ∪ (Eb1 ∪ Eb2))
    have hlt := hQ_sub c (fun i => by simp only [c]; split_ifs <;> norm_num) ⟨a, by simp [c, haS]⟩ E (by
      intro q hq
      rcases mem_union.mp hq with hp' | hab'
      · rcases mem_union.mp hp' with h1 | h2
        · rcases mem_image.mp h1 with ⟨t, _, rfl⟩; exact p.adj_getVert_succ t.2
        · rcases mem_image.mp h2 with ⟨t, _, rfl⟩; exact (p.adj_getVert_succ t.2).symm
      · rcases mem_union.mp hab' with ha' | hb'
        · rcases mem_union.mp ha' with h1 | h1 <;> rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
          · exact hmem_nb.mp (mem_sdiff.mp (hXa_sub hx)).1
          · exact (hmem_nb.mp (mem_sdiff.mp (hXa_sub hx)).1).symm
        · rcases mem_union.mp hb' with h1 | h1 <;> rcases mem_image.mp h1 with ⟨y, hy, rfl⟩
          · exact hmem_nb.mp (mem_sdiff.mp (hXb_sub hy)).1
          · exact (hmem_nb.mp (mem_sdiff.mp (hXb_sub hy)).1).symm)
    have hlhs : ∑ q ∈ E, c q.1 * c q.2 = 8 * (p.length : ℝ) + 16 := by
      simp only [E]
      rw [sum_union hE_all_disj1, sum_union hEp_disj, sum_union hEab_disj,
        sum_union hEa_disj, sum_union hEb_disj]
      have s1 : ∑ q ∈ Ep1, c q.1 * c q.2 = 4 * (p.length : ℝ) := by
        have h : ∀ q ∈ Ep1, c q.1 * c q.2 = 4 := fun q hq => by
          rcases mem_image.mp hq with ⟨t, _, rfl⟩
          have m1 : p.getVert t.val ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          have m2 : p.getVert (t.val + 1) ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          simp [c, m1, m2]; norm_num
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hEp1_card]; ring
      have s2 : ∑ q ∈ Ep2, c q.1 * c q.2 = 4 * (p.length : ℝ) := by
        have h : ∀ q ∈ Ep2, c q.1 * c q.2 = 4 := fun q hq => by
          rcases mem_image.mp hq with ⟨t, _, rfl⟩
          have m1 : p.getVert t.val ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          have m2 : p.getVert (t.val + 1) ∈ S := List.mem_toFinset.mpr (SimpleGraph.Walk.getVert_mem_support p _)
          simp [c, m1, m2]; norm_num
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hEp2_card]; ring
      have sa1 : ∑ q ∈ Ea1, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have h : ∀ x ∈ Xa, c a * c x = 2 := fun x hx => by
          simp [c, haS, hXa_notS x hx, hx]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXa_card]; norm_num
      have sa2 : ∑ q ∈ Ea2, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        have h : ∀ x ∈ Xa, c x * c a = 2 := fun x hx => by
          simp [c, haS, hXa_notS x hx, hx]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXa_card]; norm_num
      have sb1 : ∑ q ∈ Eb1, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
        have h : ∀ y ∈ Xb, c b * c y = 2 := fun y hy => by
          simp [c, hbS, hXb_notS y hy, hy]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXb_card]; norm_num
      have sb2 : ∑ q ∈ Eb2, c q.1 * c q.2 = 4 := by
        rw [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
        have h : ∀ y ∈ Xb, c y * c b = 2 := fun y hy => by
          simp [c, hbS, hXb_notS y hy, hy]
        rw [sum_congr rfl h, sum_const, nsmul_eq_mul, hXb_card]; norm_num
      rw [s1, s2, sa1, sa2, sb1, sb2]; ring
    have hrhs : ∑ i : Fin k, c i ^ 2 = 4 * (p.length : ℝ) + 8 := by
      have hSX : Disjoint S (Xa ∪ Xb) := disjoint_left.mpr fun z hzS hzX => by
        rcases mem_union.mp hzX with h | h
        · exact hXa_notS z h hzS
        · exact hXb_notS z h hzS
      rw [← sum_subset (subset_univ (S ∪ (Xa ∪ Xb)))]
      · rw [sum_union hSX]
        have hS4 : ∑ i ∈ S, c i ^ 2 = 4 * (S.card : ℝ) := by
          have h : ∀ i ∈ S, c i ^ 2 = 4 := fun i hi => by simp [c, hi]; norm_num
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul]; ring
        have hX1 : ∑ i ∈ Xa ∪ Xb, c i ^ 2 = 4 := by
          have h : ∀ i ∈ Xa ∪ Xb, c i ^ 2 = 1 := fun i hi => by
            have hiS : i ∉ S := fun h => disjoint_left.mp hSX h hi
            rcases mem_union.mp hi with h | h <;> simp [c, hiS, h]
          rw [sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one, card_union_of_disjoint hX_disj,
            hXa_card, hXb_card]; norm_num
        rw [hS4, hX1, hScard]; push_cast; ring
      · intro i _ hi
        simp only [mem_union, not_or] at hi
        simp [c, hi.1, hi.2.1, hi.2.2]
    rw [hlhs, hrhs] at hlt
    linarith
  exact ⟨hG_tree, hdeg_le_3, hat_most_one_deg3⟩

private lemma tree_case_D_short_arms_low {k : ℕ} (hk : 1 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3)
    (hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b)
    (hNoE : ¬ IsExceptional α)
    (c0 : Fin k) (hc0_deg : (G.neighborFinset c0).card = 3) :
    let P : (u : Fin k) → {p : G.Walk c0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path c0 u).choose, (hG_tree.existsUnique_path c0 u).choose_spec.1⟩
    let arm : Fin k → Finset (Fin k) := fun u =>
      (univ.erase c0).filter (fun v => (P v).1.getVert 1 = u)
    ∃ w1 w2 w3 : Fin k, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧
      G.neighborFinset c0 = {w1, w2, w3} ∧
      (arm w1).card = 1 ∧ (arm w2).card = 1 ∧ (arm w3).card = k - 3 ∧
      (∀ u ∈ G.neighborFinset c0, (arm u).image (fun v => (P v).1.length) = Finset.Icc 1 (arm u).card) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v1).1.length = d → (P v2).1.length = d → v1 = v2) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v2).1.length = (P v1).1.length + 1 → G.Adj v1 v2) ∧
      (∀ u ∈ G.neighborFinset c0, u ∈ arm u ∧ (P u).1.length = 1) ∧
      (∀ v : Fin k, v ≠ c0 → (P v).1.getVert 1 ∈ G.neighborFinset c0) ∧
      (∀ x y : Fin k, x ≠ y → Disjoint (arm x) (arm y)) ∧
      (∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u,
        ∀ w : Fin k, G.Adj v w → (P w).1.length = (P v).1.length + 1 → w ∈ arm u) := by
    classical
    intro P arm
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    have hother_deg : ∀ v : Fin k, v ≠ c0 → (G.neighborFinset v).card ≤ 2 := by
      intro v hvc
      have hle := hdeg_le_3 v
      have hne3 : (G.neighborFinset v).card ≠ 3 := fun h3 => hvc (hat_most_one_deg3 v c0 h3 hc0_deg)
      omega
    have hPc0 : (P c0).1.length = 0 := by
      have : (P c0).1 = SimpleGraph.Walk.nil := huniq _ _ (P c0).2 SimpleGraph.Walk.IsPath.nil
      rw [this]; rfl
    have hPlen_pos : ∀ v : Fin k, v ≠ c0 → 1 ≤ (P v).1.length := by
      intro v hv
      cases h : (P v).1 with
      | nil => exact absurd rfl hv
      | cons _ _ => simp
    -- Pick the 3 distinct neighbors of c0
    obtain ⟨u1, u2, u3, hu12, hu13, hu23, hnb_eq⟩ :
        ∃ u1 u2 u3 : Fin k, u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧ G.neighborFinset c0 = {u1, u2, u3} := by
      rw [Finset.card_eq_three] at hc0_deg
      exact hc0_deg
    have hfirst_nb : ∀ v : Fin k, v ≠ c0 → (P v).1.getVert 1 ∈ G.neighborFinset c0 := by
      intro v hv
      have h1 := hPlen_pos v hv
      have hadj : G.Adj c0 ((P v).1.getVert 1) := by
        have h := (P v).1.adj_getVert_succ (show 0 < (P v).1.length by omega)
        rwa [SimpleGraph.Walk.getVert_zero] at h
      exact hmem_nb.mpr hadj
    have hu_in_arm : ∀ u ∈ G.neighborFinset c0, u ∈ arm u ∧ (P u).1.length = 1 := by
      intro u hu
      have hadj : G.Adj c0 u := hmem_nb.mp hu
      have hpu : (P u).1 = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
        huniq _ _ (P u).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
      refine ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hadj.ne', mem_univ _⟩, ?_⟩, ?_⟩
      · rw [hpu]; rfl
      · rw [hpu]; rfl
    -- Parent of v ∈ arm u at length d+1 (d ≥ 1) is in arm u at length d; and at most 1 child per vertex in arm u!
    have harm_step : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u,
        ∀ w : Fin k, G.Adj v w → (P w).1.length = (P v).1.length + 1 → w ∈ arm u := by
      intro u _ v hv w hvw hlen
      have hwc : w ≠ c0 := by intro h; subst h; rw [hPc0] at hlen; omega
      have hcat : (P w).1 = (P v).1.concat hvw := by
        rcases htree_edge c0 v w hvw with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · change (P v).1.length = (P w).1.length + 1 at h2; omega
      have hgv1 : (P w).1.getVert 1 = (P v).1.getVert 1 := by
        rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
        have hvc : v ≠ c0 := (mem_erase.mp (mem_filter.mp hv).1).1
        have hp1 := hPlen_pos v hvc
        by_cases hgt1 : 1 < (P v).1.length
        · rw [if_pos hgt1]
        · rw [if_neg hgt1]
          have heq1 : (P v).1.length = 1 := by omega
          rw [heq1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
          conv_rhs => rw [← heq1, SimpleGraph.Walk.getVert_length]
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hwc, mem_univ _⟩, hgv1.trans (mem_filter.mp hv).2⟩
    have harm_par : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, 2 ≤ (P v).1.length →
        ∃ par ∈ arm u, G.Adj par v ∧ (P par).1.length + 1 = (P v).1.length := by
      intro u _ v hv h2
      let par := (P v).1.getVert ((P v).1.length - 1)
      have hpar_adj : G.Adj par v := by
        have h := (P v).1.adj_getVert_succ (show (P v).1.length - 1 < (P v).1.length by omega)
        rwa [show (P v).1.length - 1 + 1 = (P v).1.length by omega,
          SimpleGraph.Walk.getVert_length] at h
      have hpar_len : (P par).1.length + 1 = (P v).1.length := by
        have hsupp : par ∈ (P v).1.support := SimpleGraph.Walk.getVert_mem_support _ _
        have htake : (P v).1.takeUntil par hsupp = (P par).1 :=
          huniq _ _ ((P v).2.takeUntil hsupp) (P par).2
        have hdrop : (P v).1.dropUntil par hsupp = SimpleGraph.Walk.cons hpar_adj SimpleGraph.Walk.nil :=
          huniq _ _ ((P v).2.dropUntil hsupp)
            (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hpar_adj.ne]))
        have hsp := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 hsupp)
        rw [SimpleGraph.Walk.length_append, htake, hdrop] at hsp
        simpa using hsp
      have hpar_ne : par ≠ c0 := by intro h; rw [h, hPc0] at hpar_len; omega
      have hcat : (P v).1 = (P par).1.concat hpar_adj := by
        rcases htree_edge c0 par v hpar_adj with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact h1
        · change (P par).1.length = (P v).1.length + 1 at h2'; omega
      have hgv1 : (P par).1.getVert 1 = (P v).1.getVert 1 := by
        have h1 : (P v).1.getVert 1 = (P par).1.getVert 1 := by
          rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
          by_cases hgt1 : 1 < (P par).1.length
          · rw [if_pos hgt1]
          · rw [if_neg hgt1]
            have heq1 : (P par).1.length = 1 := by omega
            rw [heq1, Nat.sub_self, SimpleGraph.Walk.getVert_zero]
            conv_rhs => rw [← heq1, SimpleGraph.Walk.getVert_length]
        exact h1.symm
      exact ⟨par, mem_filter.mpr ⟨mem_erase.mpr ⟨hpar_ne, mem_univ _⟩, hgv1.trans (mem_filter.mp hv).2⟩,
        hpar_adj, hpar_len⟩
    -- At most one vertex in arm u at any distance d ≥ 1!
    have harm_uniq : ∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v1).1.length = d → (P v2).1.length = d → v1 = v2 := by
      intro u hu d
      induction d with
      | zero =>
        intro v1 hv1 _ _ h1 _
        have := hPlen_pos v1 (mem_erase.mp (mem_filter.mp hv1).1).1; omega
      | succ d ih =>
        cases d with
        | zero =>
          intro v1 hv1 v2 hv2 h1 h2
          have h1' : (P v1).1.length = 1 := h1
          have h2' : (P v2).1.length = 1 := h2
          have e1 : v1 = u := by
            have := (mem_filter.mp hv1).2
            rw [← h1', SimpleGraph.Walk.getVert_length] at this; exact this
          have e2 : v2 = u := by
            have := (mem_filter.mp hv2).2
            rw [← h2', SimpleGraph.Walk.getVert_length] at this; exact this
          rw [e1, e2]
        | succ d' =>
          intro v1 hv1 v2 hv2 h1 h2
          obtain ⟨p1, hp1, hadj1, hlen1⟩ := harm_par u hu v1 hv1 (by omega)
          obtain ⟨p2, hp2, hadj2, hlen2⟩ := harm_par u hu v2 hv2 (by omega)
          have hpeq : p1 = p2 := ih p1 hp1 p2 hp2 (by omega) (by omega)
          subst hpeq
          -- p1 ≠ c0 has degree ≤ 2, and has a neighbor of length d' (either c0 if d'=0 or par p1 if d'≥1)!
          have hp1_ne : p1 ≠ c0 := (mem_erase.mp (mem_filter.mp hp1).1).1
          have hpar0 : ∃ q0 : Fin k, G.Adj p1 q0 ∧ (P q0).1.length = d' := by
            by_cases hd0 : d' = 0
            · subst hd0
              have hp1u : p1 = u := by
                have := (mem_filter.mp hp1).2
                have hlen_p1 : (P p1).1.length = 1 := by omega
                rw [← hlen_p1, SimpleGraph.Walk.getVert_length] at this; exact this
              subst hp1u
              exact ⟨c0, (hmem_nb.mp hu).symm, hPc0⟩
            · obtain ⟨q0, _, hqadj, hqlen⟩ := harm_par u hu p1 hp1 (by omega)
              exact ⟨q0, hqadj.symm, by omega⟩
          obtain ⟨q0, hq0_adj, hq0_len⟩ := hpar0
          by_contra hv12
          have hq1 : q0 ≠ v1 := fun h => by subst h; omega
          have hq2 : q0 ≠ v2 := fun h => by subst h; omega
          have hsub3 : ({q0, v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset p1 := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_nb.mpr hq0_adj
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have hc3 : ({q0, v1, v2} : Finset (Fin k)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hq1, hq2]), card_insert_of_notMem (by simp [hv12]),
              card_singleton]
          have hle2 := hother_deg p1 hp1_ne
          have hle := card_le_card hsub3
          omega
    -- Hence v ↦ (P v).1.length maps arm u bijectively onto Icc 1 (arm u).card!
    have harm_bij : ∀ u ∈ G.neighborFinset c0,
        (arm u).image (fun v => (P v).1.length) = Finset.Icc 1 (arm u).card := by
      intro u hu
      have hinj : Set.InjOn (fun v => (P v).1.length) (arm u : Set (Fin k)) :=
        fun v1 hv1 v2 hv2 heq => harm_uniq u hu _ v1 hv1 v2 hv2 heq rfl
      have hcard_img : ((arm u).image (fun v => (P v).1.length)).card = (arm u).card :=
        card_image_of_injOn hinj
      have hdown : ∀ d, 1 ≤ d → d + 1 ∈ (arm u).image (fun v => (P v).1.length) →
          d ∈ (arm u).image (fun v => (P v).1.length) := by
        intro d hd hmem
        rcases mem_image.mp hmem with ⟨v, hv, hlen⟩
        obtain ⟨par, hpar, _, hplen⟩ := harm_par u hu v hv (by omega)
        exact mem_image.mpr ⟨par, hpar, by omega⟩
      have hge1 : ∀ x ∈ (arm u).image (fun v => (P v).1.length), 1 ≤ x := by
        intro x hx; rcases mem_image.mp hx with ⟨v, hv, rfl⟩
        exact hPlen_pos v (mem_erase.mp (mem_filter.mp hv).1).1
      -- Any downward-closed subset of ℕ≥1 of card m equals Icc 1 m!
      have hsub_icc : ∀ x ∈ (arm u).image (fun v => (P v).1.length), x ≤ (arm u).card := by
        intro x hx
        have hIcc_sub : Finset.Icc 1 x ⊆ (arm u).image (fun v => (P v).1.length) := by
          intro y hy
          obtain ⟨hy1, hyx⟩ := Finset.mem_Icc.mp hy
          have hstep : ∀ t, t ≤ x - 1 → x - t ∈ (arm u).image (fun v => (P v).1.length) := by
            intro t
            induction t with
            | zero => intro _; simpa using hx
            | succ t ih =>
              intro ht
              have hprev := ih (by omega)
              have h1 : x - (t + 1) + 1 = x - t := by omega
              exact hdown (x - (t + 1)) (by omega) (h1 ▸ hprev)
          have hxy : x - (x - y) = y := by omega
          exact hxy ▸ hstep (x - y) (by omega)
        have hc := card_le_card hIcc_sub
        rw [Nat.card_Icc, hcard_img] at hc
        omega
      apply eq_of_subset_of_card_le
      · intro x hx; exact Finset.mem_Icc.mpr ⟨hge1 x hx, hsub_icc x hx⟩
      · rw [Nat.card_Icc, hcard_img]; omega
    -- Helper: retrieve the unique vertex in arm u at distance d (1 ≤ d ≤ (arm u).card), with adjacency!
    have harm_vert : ∀ u ∈ G.neighborFinset c0, ∀ d : ℕ, 1 ≤ d → d ≤ (arm u).card →
        ∃ v ∈ arm u, (P v).1.length = d := by
      intro u hu d hd1 hd2
      have hmem : d ∈ (arm u).image (fun v => (P v).1.length) := by
        rw [harm_bij u hu]; exact Finset.mem_Icc.mpr ⟨hd1, hd2⟩
      exact mem_image.mp hmem
    have harm_adj_step : ∀ u ∈ G.neighborFinset c0, ∀ v1 ∈ arm u, ∀ v2 ∈ arm u,
        (P v2).1.length = (P v1).1.length + 1 → G.Adj v1 v2 := by
      intro u hu v1 hv1 v2 hv2 hlen
      have h1 := hPlen_pos v1 (mem_erase.mp (mem_filter.mp hv1).1).1
      obtain ⟨par, hpar, hadj, hplen⟩ := harm_par u hu v2 hv2 (by omega)
      have heq : par = v1 := harm_uniq u hu (P v1).1.length par hpar v1 hv1 (by omega) rfl
      exact heq ▸ hadj
    -- Sort the 3 neighbors (w1, w2, w3) so (arm w1).card ≤ (arm w2).card ≤ (arm w3).card
    obtain ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha12, ha23⟩ :
        ∃ w1 w2 w3 : Fin k, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧ G.neighborFinset c0 = {w1, w2, w3} ∧
          (arm w1).card ≤ (arm w2).card ∧ (arm w2).card ≤ (arm w3).card := by
      have hsort : ∀ (x y z : Fin k), x ≠ y → x ≠ z → y ≠ z → G.neighborFinset c0 = {x, y, z} →
          ∃ w1 w2 w3, w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3 ∧ G.neighborFinset c0 = {w1, w2, w3} ∧
            (arm w1).card ≤ (arm w2).card ∧ (arm w2).card ≤ (arm w3).card := by
        intro x y z hxy hxz hyz hset
        by_cases c1 : (arm x).card ≤ (arm y).card
        · by_cases c2 : (arm y).card ≤ (arm z).card
          · exact ⟨x, y, z, hxy, hxz, hyz, hset, c1, c2⟩
          · by_cases c3 : (arm x).card ≤ (arm z).card
            · exact ⟨x, z, y, hxz, hxy, hyz.symm, by rw [hset]; ext; simp; tauto, c3, by omega⟩
            · exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, by rw [hset]; ext; simp; tauto, by omega, c1⟩
        · by_cases c2 : (arm x).card ≤ (arm z).card
          · exact ⟨y, x, z, hxy.symm, hyz, hxz, by rw [hset]; ext; simp; tauto, by omega, c2⟩
          · by_cases c3 : (arm y).card ≤ (arm z).card
            · exact ⟨y, z, x, hyz, hxy.symm, hxz.symm, by rw [hset]; ext; simp; tauto, c3, by omega⟩
            · exact ⟨z, y, x, hyz.symm, hxz.symm, hxy.symm, by rw [hset]; ext; simp; tauto, by omega, by omega⟩
      exact hsort u1 u2 u3 hu12 hu13 hu23 hnb_eq
    have hw1_nb : w1 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw2_nb : w2 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw3_nb : w3 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have harm_disj : ∀ x y : Fin k, x ≠ y → Disjoint (arm x) (arm y) := fun x y hxy =>
      disjoint_left.mpr fun v hv1 hv2 => hxy ((mem_filter.mp hv1).2.symm.trans (mem_filter.mp hv2).2)
    have hsum_arms : 1 + (arm w1).card + (arm w2).card + (arm w3).card = k := by
      have hunion : arm w1 ∪ arm w2 ∪ arm w3 = univ.erase c0 := by
        ext v
        simp only [mem_union, arm, mem_filter, mem_erase, mem_univ, and_true]
        constructor
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        · intro hvc
          have hmem := hfirst_nb v hvc
          rw [hwnb] at hmem
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact Or.inl (Or.inl ⟨hvc, h⟩)
          · exact Or.inl (Or.inr ⟨hvc, h⟩)
          · exact Or.inr ⟨hvc, h⟩
      have hc := congrArg Finset.card hunion
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨harm_disj w1 w3 hw13, harm_disj w2 w3 hw23⟩),
        card_union_of_disjoint (harm_disj w1 w2 hw12), card_erase_of_mem (mem_univ c0),
        card_univ, Fintype.card_fin] at hc
      omega
    have ha1_pos : 1 ≤ (arm w1).card := card_pos.mpr ⟨w1, (hu_in_arm w1 hw1_nb).1⟩
    -- Helper: distinctness of vertices via (arm_tag, distance) coordinates!
    have hne_c_arm : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, c0 ≠ v := fun _ _ _ hv h =>
      (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
    have hne_arms : ∀ u1' u2', u1' ≠ u2' → ∀ v1 ∈ arm u1', ∀ v2 ∈ arm u2', v1 ≠ v2 :=
      fun u1' u2' hne v1 hv1 v2 hv2 h => disjoint_left.mp (harm_disj u1' u2' hne) hv1 (h ▸ hv2)
    let tag : Fin k → ℕ × ℕ := fun v =>
      (if v = c0 then 0 else if v ∈ arm w1 then 1 else if v ∈ arm w2 then 2 else 3, (P v).1.length)
    have htag_c0 : tag c0 = (0, 0) := by simp [tag, hPc0]
    have htag_1 : ∀ v ∈ arm w1, tag v = (1, (P v).1.length) := fun v hv => by
      simp [tag, (hne_c_arm w1 hw1_nb v hv).symm, hv]
    have htag_2 : ∀ v ∈ arm w2, tag v = (2, (P v).1.length) := fun v hv => by
      have hn1 : v ∉ arm w1 := fun h1 => disjoint_left.mp (harm_disj w1 w2 hw12) h1 hv
      simp [tag, (hne_c_arm w2 hw2_nb v hv).symm, hn1, hv]
    have htag_3 : ∀ v ∈ arm w3, tag v = (3, (P v).1.length) := fun v hv => by
      have hn1 : v ∉ arm w1 := fun h1 => disjoint_left.mp (harm_disj w1 w3 hw13) h1 hv
      have hn2 : v ∉ arm w2 := fun h2 => disjoint_left.mp (harm_disj w2 w3 hw23) h2 hv
      simp [tag, (hne_c_arm w3 hw3_nb v hv).symm, hn1, hn2]
    -- Rule out a1 ≥ 2 (Ẽ₆)
    have ha1_eq_1 : (arm w1).card = 1 := by
      by_contra hne1
      have ha1_2 : 2 ≤ (arm w1).card := by omega
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨x2, hx2, hx2d⟩ := harm_vert w1 hw1_nb 2 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_x12 : G.Adj x1 x2 := harm_adj_step w1 hw1_nb x1 hx1 x2 hx2 (by omega)
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      let f : Fin 7 → Fin k := ![c0, x1, x2, y1, y2, z1, z2]
      let w : Fin 7 → ℕ := ![3, 2, 1, 2, 1, 2, 1]
      let Es : List (Fin 7 × Fin 7) :=
        [(0,1),(1,0),(1,2),(2,1),(0,3),(3,0),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5)]
      let tvals : Fin 7 → ℕ × ℕ := ![(0,0),(1,1),(1,2),(2,1),(2,2),(3,1),(3,2)]
      have htf : ∀ i : Fin 7, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_1 x2 hx2, hx2d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_x12
        · exact (hG_adj _ _).mp e_x12.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm) (by decide)
    -- Rule out a2 ≥ 3 (Ẽ₇)
    have ha2_le_2 : (arm w2).card ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨y3, hy3, hy3d⟩ := harm_vert w2 hw2_nb 3 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      obtain ⟨z3, hz3, hz3d⟩ := harm_vert w3 hw3_nb 3 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_y23 : G.Adj y2 y3 := harm_adj_step w2 hw2_nb y2 hy2 y3 hy3 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      have e_z23 : G.Adj z2 z3 := harm_adj_step w3 hw3_nb z2 hz2 z3 hz3 (by omega)
      let f : Fin 8 → Fin k := ![c0, x1, y1, y2, y3, z1, z2, z3]
      let w : Fin 8 → ℕ := ![4, 2, 3, 2, 1, 3, 2, 1]
      let Es : List (Fin 8 × Fin 8) :=
        [(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(3,4),(4,3),(0,5),(5,0),(5,6),(6,5),(6,7),(7,6)]
      let tvals : Fin 8 → ℕ × ℕ := ![(0,0),(1,1),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]
      have htf : ∀ i : Fin 8, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_2 y3 hy3, hy3d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
        · simp [f, tvals, htag_3 z3 hz3, hz3d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_y23
        · exact (hG_adj _ _).mp e_y23.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm
        · exact (hG_adj _ _).mp e_z23
        · exact (hG_adj _ _).mp e_z23.symm) (by decide)
    -- A second arm of length two forces a finite E diagram or an affine E8.
    have ha2_eq_1 : (arm w2).card = 1 := by
      by_contra hne1
      have ha2_2 : (arm w2).card = 2 := by omega
      by_cases hsmall : k ≤ 8
      · apply hNoE
        exact exceptional_of_arms α hdiag hoff G hG_adj hG_tree c0
          w1 w2 w3 hw12 hw13 hw23 hw1_nb hw2_nb hw3_nb
          (by omega) hsmall hPc0 ha1_eq_1 ha2_2 (show (arm w3).card = k - 4 by omega)
          harm_vert harm_uniq harm_adj_step hu_in_arm harm_disj harm_step
      have ha3_5 : 5 ≤ (arm w3).card := by omega
      obtain ⟨x1, hx1, hx1d⟩ := harm_vert w1 hw1_nb 1 (by omega) (by omega)
      obtain ⟨y1, hy1, hy1d⟩ := harm_vert w2 hw2_nb 1 (by omega) (by omega)
      obtain ⟨y2, hy2, hy2d⟩ := harm_vert w2 hw2_nb 2 (by omega) (by omega)
      obtain ⟨z1, hz1, hz1d⟩ := harm_vert w3 hw3_nb 1 (by omega) (by omega)
      obtain ⟨z2, hz2, hz2d⟩ := harm_vert w3 hw3_nb 2 (by omega) (by omega)
      obtain ⟨z3, hz3, hz3d⟩ := harm_vert w3 hw3_nb 3 (by omega) (by omega)
      obtain ⟨z4, hz4, hz4d⟩ := harm_vert w3 hw3_nb 4 (by omega) (by omega)
      obtain ⟨z5, hz5, hz5d⟩ := harm_vert w3 hw3_nb 5 (by omega) (by omega)
      have hx1w : x1 = w1 := harm_uniq w1 hw1_nb 1 x1 hx1 w1 (hu_in_arm w1 hw1_nb).1 hx1d (hu_in_arm w1 hw1_nb).2
      have hy1w : y1 = w2 := harm_uniq w2 hw2_nb 1 y1 hy1 w2 (hu_in_arm w2 hw2_nb).1 hy1d (hu_in_arm w2 hw2_nb).2
      have hz1w : z1 = w3 := harm_uniq w3 hw3_nb 1 z1 hz1 w3 (hu_in_arm w3 hw3_nb).1 hz1d (hu_in_arm w3 hw3_nb).2
      have e_cx1 : G.Adj c0 x1 := hx1w ▸ hmem_nb.mp hw1_nb
      have e_cy1 : G.Adj c0 y1 := hy1w ▸ hmem_nb.mp hw2_nb
      have e_cz1 : G.Adj c0 z1 := hz1w ▸ hmem_nb.mp hw3_nb
      have e_y12 : G.Adj y1 y2 := harm_adj_step w2 hw2_nb y1 hy1 y2 hy2 (by omega)
      have e_z12 : G.Adj z1 z2 := harm_adj_step w3 hw3_nb z1 hz1 z2 hz2 (by omega)
      have e_z23 : G.Adj z2 z3 := harm_adj_step w3 hw3_nb z2 hz2 z3 hz3 (by omega)
      have e_z34 : G.Adj z3 z4 := harm_adj_step w3 hw3_nb z3 hz3 z4 hz4 (by omega)
      have e_z45 : G.Adj z4 z5 := harm_adj_step w3 hw3_nb z4 hz4 z5 hz5 (by omega)
      let f : Fin 9 → Fin k := ![c0, x1, y1, y2, z1, z2, z3, z4, z5]
      let w : Fin 9 → ℕ := ![6, 3, 4, 2, 5, 4, 3, 2, 1]
      let Es : List (Fin 9 × Fin 9) :=
        [(0,1),(1,0),(0,2),(2,0),(2,3),(3,2),(0,4),(4,0),(4,5),(5,4),(5,6),(6,5),(6,7),(7,6),(7,8),(8,7)]
      let tvals : Fin 9 → ℕ × ℕ := ![(0,0),(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(3,4),(3,5)]
      have htf : ∀ i : Fin 9, tag (f i) = tvals i := fun i => by
        fin_cases i
        · exact htag_c0
        · simp [f, tvals, htag_1 x1 hx1, hx1d]
        · simp [f, tvals, htag_2 y1 hy1, hy1d]
        · simp [f, tvals, htag_2 y2 hy2, hy2d]
        · simp [f, tvals, htag_3 z1 hz1, hz1d]
        · simp [f, tvals, htag_3 z2 hz2, hz2d]
        · simp [f, tvals, htag_3 z3 hz3, hz3d]
        · simp [f, tvals, htag_3 z4 hz4, hz4d]
        · simp [f, tvals, htag_3 z5 hz5, hz5d]
      have hfinj : Function.Injective f := fun a b hab => by
        have ht : tvals a = tvals b := by rw [← htf a, ← htf b, hab]
        exact (by decide : Function.Injective tvals) ht
      exact affine_subgraph_contra α hdiag hoff hind f w Es hfinj ⟨0, by decide⟩ (by decide) (by
        intro p hp
        simp only [Es, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact (hG_adj _ _).mp e_cx1
        · exact (hG_adj _ _).mp e_cx1.symm
        · exact (hG_adj _ _).mp e_cy1
        · exact (hG_adj _ _).mp e_cy1.symm
        · exact (hG_adj _ _).mp e_y12
        · exact (hG_adj _ _).mp e_y12.symm
        · exact (hG_adj _ _).mp e_cz1
        · exact (hG_adj _ _).mp e_cz1.symm
        · exact (hG_adj _ _).mp e_z12
        · exact (hG_adj _ _).mp e_z12.symm
        · exact (hG_adj _ _).mp e_z23
        · exact (hG_adj _ _).mp e_z23.symm
        · exact (hG_adj _ _).mp e_z34
        · exact (hG_adj _ _).mp e_z34.symm
        · exact (hG_adj _ _).mp e_z45
        · exact (hG_adj _ _).mp e_z45.symm) (by decide)
    -- Now a1 = 1, a2 = 1, a3 = k - 3!
    have ha3_eq : (arm w3).card = k - 3 := by omega
    exact ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha1_eq_1, ha2_eq_1, ha3_eq,
      harm_bij, harm_uniq, harm_adj_step, hu_in_arm, hfirst_nb, harm_disj, harm_step⟩

private lemma tree_case_D_embedding_low {k : ℕ} (hk : 1 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hdeg_le_3 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 3)
    (hat_most_one_deg3 : ∀ a b : Fin k,
      (G.neighborFinset a).card = 3 → (G.neighborFinset b).card = 3 → a = b)
    (hNoE : ¬ IsExceptional α)
    (c0 : Fin k) (hc0_deg : (G.neighborFinset c0).card = 3) :
    ∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
    classical
    let P : (u : Fin k) → {p : G.Walk c0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path c0 u).choose, (hG_tree.existsUnique_path c0 u).choose_spec.1⟩
    let arm : Fin k → Finset (Fin k) := fun u =>
      (univ.erase c0).filter (fun v => (P v).1.getVert 1 = u)
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    obtain ⟨w1, w2, w3, hw12, hw13, hw23, hwnb, ha1_eq_1, ha2_eq_1, ha3_eq,
      harm_bij, harm_uniq, harm_adj_step, hu_in_arm, hfirst_nb, harm_disj, harm_step⟩ :=
      tree_case_D_short_arms_low hk α hdiag hoff hind G hG_adj hG_tree hdeg_le_3 hat_most_one_deg3 hNoE c0 hc0_deg
    have hrank : 4 ≤ k := by
      have hc := card_le_card (show G.neighborFinset c0 ⊆ univ.erase c0 from fun v hv =>
        mem_erase.mpr ⟨(hmem_nb.mp hv).ne.symm, mem_univ _⟩)
      rw [hc0_deg, card_erase_of_mem (mem_univ c0), card_univ, Fintype.card_fin] at hc
      omega
    have hw1_nb : w1 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw2_nb : w2 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hw3_nb : w3 ∈ G.neighborFinset c0 := by rw [hwnb]; simp
    have hne_c_arm : ∀ u ∈ G.neighborFinset c0, ∀ v ∈ arm u, c0 ≠ v := fun _ _ _ hv h =>
      (mem_erase.mp (mem_filter.mp hv).1).1 h.symm
    have hne_arms : ∀ u1' u2', u1' ≠ u2' → ∀ v1 ∈ arm u1', ∀ v2 ∈ arm u2', v1 ≠ v2 :=
      fun u1' u2' hne v1 hv1 v2 hv2 h => disjoint_left.mp (harm_disj u1' u2' hne) hv1 (h ▸ hv2)
    have harm1_sing : arm w1 = {w1} := by
      apply eq_of_subset_of_card_le
      · intro v hv
        have hlen : (P v).1.length = 1 := by
          have hmem : (P v).1.length ∈ Finset.Icc 1 (arm w1).card := by
            rw [← harm_bij w1 hw1_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
          rw [ha1_eq_1] at hmem
          have := Finset.mem_Icc.mp hmem; omega
        exact mem_singleton.mpr (harm_uniq w1 hw1_nb 1 v hv w1 (hu_in_arm w1 hw1_nb).1 hlen (hu_in_arm w1 hw1_nb).2)
      · rw [card_singleton, ha1_eq_1]
    have harm2_sing : arm w2 = {w2} := by
      apply eq_of_subset_of_card_le
      · intro v hv
        have hlen : (P v).1.length = 1 := by
          have hmem : (P v).1.length ∈ Finset.Icc 1 (arm w2).card := by
            rw [← harm_bij w2 hw2_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
          rw [ha2_eq_1] at hmem
          have := Finset.mem_Icc.mp hmem; omega
        exact mem_singleton.mpr (harm_uniq w2 hw2_nb 1 v hv w2 (hu_in_arm w2 hw2_nb).1 hlen (hu_in_arm w2 hw2_nb).2)
      · rw [card_singleton, ha2_eq_1]
    have hv_cases : ∀ v : Fin k, c0 = v ∨ w1 = v ∨ w2 = v ∨ v ∈ arm w3 := by
      intro v
      by_cases hvc : v = c0
      · exact Or.inl hvc.symm
      · have hmem := hfirst_nb v hvc
        rw [hwnb] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h2 | h3
        · have hv1 : v ∈ arm w1 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h1⟩
          rw [harm1_sing, mem_singleton] at hv1; exact Or.inr (Or.inl hv1.symm)
        · have hv2 : v ∈ arm w2 := mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h2⟩
          rw [harm2_sing, mem_singleton] at hv2; exact Or.inr (Or.inr (Or.inl hv2.symm))
        · exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨hvc, mem_univ _⟩, h3⟩)))
    -- D_k coordinates in Fin k → ℤ:
    -- w1 ↦ e_0 + e_1, w2 ↦ e_0 - e_1, c0 ↦ -e_0 + e_2,
    -- v ∈ arm w3 (dist d ∈ 1..k-3) ↦ -e_{d+1} + e_{d+2}
    let β : Fin k → Fin k → ℤ := fun v t =>
      if v = w1 then (if t.val = 0 then 1 else if t.val = 1 then 1 else 0)
      else if v = w2 then (if t.val = 0 then 1 else if t.val = 1 then -1 else 0)
      else if v = c0 then (if t.val = 0 then -1 else if t.val = 2 then 1 else 0)
      else (if t.val = (P v).1.length + 1 then -1 else if t.val = (P v).1.length + 2 then 1 else 0)
    refine ⟨k, by omega, β, ?_⟩
    -- Helper: dot product of two standard 2-sparse vectors in Fin k → ℤ
    have hdot_two : ∀ (a1 a2 b1 b2 : ℕ) (s1 s2 r1 r2 : ℝ),
        a1 < k → a2 < k → a1 ≠ a2 → b1 < k → b2 < k → b1 ≠ b2 →
        ∑ t : Fin k, ((if t.val = a1 then s1 else if t.val = a2 then s2 else 0) *
          (if t.val = b1 then r1 else if t.val = b2 then r2 else 0)) =
        (if a1 = b1 then s1 * r1 else 0) + (if a1 = b2 then s1 * r2 else 0) +
        (if a2 = b1 then s2 * r1 else 0) + (if a2 = b2 then s2 * r2 else 0) := by
      intro a1 a2 b1 b2 s1 s2 r1 r2 ha1 ha2 ha12 hb1 hb2 hb12
      let fa1 : Fin k := ⟨a1, ha1⟩
      let fa2 : Fin k := ⟨a2, ha2⟩
      have hne : fa1 ≠ fa2 := fun h => ha12 (congrArg Fin.val h)
      rw [← sum_subset (subset_univ ({fa1, fa2} : Finset (Fin k))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht
        have h1 : t.val ≠ a1 := fun h => ht.1 (Fin.ext h)
        have h2 : t.val ≠ a2 := fun h => ht.2 (Fin.ext h)
        simp [h1, h2])]
      rw [sum_insert (by simp [hne]), sum_singleton]
      simp only [fa1, fa2, if_true, if_neg ha12.symm]
      by_cases h11 : a1 = b1 <;> by_cases h12 : a1 = b2 <;>
        by_cases h21 : a2 = b1 <;> by_cases h22 : a2 = b2 <;>
        simp [h11, h12, h21, h22, hb12, hb12.symm]
    have hβ_cast : ∀ v t, (β v t : ℝ) =
        if v = w1 then (if t.val = 0 then 1 else if t.val = 1 then 1 else 0)
        else if v = w2 then (if t.val = 0 then 1 else if t.val = 1 then -1 else 0)
        else if v = c0 then (if t.val = 0 then -1 else if t.val = 2 then 1 else 0)
        else (if t.val = (P v).1.length + 1 then -1 else if t.val = (P v).1.length + 2 then 1 else 0) := by
      intro v t; simp only [β]; split_ifs <;> norm_num
    have hArm3_bounds : ∀ v ∈ arm w3, 1 ≤ (P v).1.length ∧ (P v).1.length ≤ k - 3 ∧
        v ≠ c0 ∧ v ≠ w1 ∧ v ≠ w2 := by
      intro v hv
      have hmem : (P v).1.length ∈ Finset.Icc 1 (k - 3) := by
        rw [← ha3_eq, ← harm_bij w3 hw3_nb]; exact mem_image.mpr ⟨v, hv, rfl⟩
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
      exact ⟨h1, h2, (hne_c_arm w3 hw3_nb v hv).symm,
        (hne_arms w1 w3 hw13 w1 (hu_in_arm w1 hw1_nb).1 v hv).symm,
        (hne_arms w2 w3 hw23 w2 (hu_in_arm w2 hw2_nb).1 v hv).symm⟩
    have hc0_w1 : c0 ≠ w1 := hne_c_arm w1 hw1_nb w1 (hu_in_arm w1 hw1_nb).1
    have hc0_w2 : c0 ≠ w2 := hne_c_arm w2 hw2_nb w2 (hu_in_arm w2 hw2_nb).1
    have hinner_val : ∀ u v : Fin k, inner ℝ (α u) (α v) =
        if u = v then 2 else if G.Adj u v then -1 else 0 := by
      intro u v
      by_cases huv : u = v
      · subst huv; rw [if_pos rfl, hdiag]
      · rw [if_neg huv]
        rcases hoff u v huv with h0 | h1
        · have hna : ¬ G.Adj u v := by simp only [hG_adj, h0]; norm_num
          rw [if_neg hna, h0]
        · rw [if_pos ((hG_adj u v).mpr h1), h1]
    have harm3_adj_iff : ∀ v1 ∈ arm w3, ∀ v2 ∈ arm w3,
        G.Adj v1 v2 ↔ (P v1).1.length + 1 = (P v2).1.length ∨ (P v2).1.length + 1 = (P v1).1.length := by
      intro v1 hv1 v2 hv2
      constructor
      · intro hadj
        rcases htree_edge c0 v1 v2 hadj with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · exact harm_adj_step w3 hw3_nb v1 hv1 v2 hv2 h.symm
        · exact (harm_adj_step w3 hw3_nb v2 hv2 v1 hv1 h.symm).symm
    have hcw3_adj_iff : ∀ v ∈ arm w3, G.Adj c0 v ↔ (P v).1.length = 1 := by
      intro v hv
      constructor
      · intro hadj
        have hpv : (P v).1 = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
          huniq _ _ (P v).2 (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
        rw [hpv]; rfl
      · intro hlen
        have hv_eq : v = w3 := harm_uniq w3 hw3_nb 1 v hv w3 (hu_in_arm w3 hw3_nb).1 hlen (hu_in_arm w3 hw3_nb).2
        exact hv_eq ▸ hmem_nb.mp hw3_nb
    have hno_cross : ∀ x y : Fin k, x ∈ G.neighborFinset c0 → y ∈ G.neighborFinset c0 → x ≠ y →
        ∀ v1 ∈ arm x, ∀ v2 ∈ arm y, ¬ G.Adj v1 v2 := by
      intro x y hx hy hxy v1 hv1 v2 hv2 hadj
      rcases htree_edge c0 v1 v2 hadj with ⟨_, h⟩ | ⟨_, h⟩
      · exact disjoint_left.mp (harm_disj x y hxy) (harm_step x hx v1 hv1 v2 hadj h) hv2
      · exact disjoint_left.mp (harm_disj y x hxy.symm) (harm_step y hy v2 hv2 v1 hadj.symm h) hv1
    -- Now check all pairs (i, j) uniformly!
    intro i j
    simp_rw [hβ_cast]
    rw [hinner_val i j]
    rcases hv_cases i with rfl | rfl | rfl | hi3 <;> rcases hv_cases j with rfl | rfl | rfl | hj3
    · simp only [hc0_w1, hc0_w2, ite_false, ite_true]
      rw [hdot_two 0 2 0 2 (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hc0_w1, hc0_w2, hw12, ite_false, ite_true, hmem_nb.mp hw1_nb]
      rw [hdot_two 0 2 0 1 (-1) 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hc0_w1, hc0_w2, hw12.symm, ite_false, ite_true, hmem_nb.mp hw2_nb]
      rw [hdot_two 0 2 0 1 (-1) 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      simp only [hc0_w1, hc0_w2, hnc, hnc.symm, hnw1, hnw2, ite_false, ite_true, hcw3_adj_iff j hj3]
      rw [hdot_two 0 2 ((P j).1.length + 1) ((P j).1.length + 2) (-1) 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have h01 : 0 ≠ (P j).1.length + 1 := by omega
      have h02 : 0 ≠ (P j).1.length + 2 := by omega
      have h22 : 2 ≠ (P j).1.length + 2 := by omega
      by_cases hlen1 : (P j).1.length = 1
      · rw [if_pos hlen1, if_neg h01, if_neg h02, if_pos (by omega), if_neg h22]; norm_num
      · rw [if_neg hlen1, if_neg h01, if_neg h02, if_neg (by omega), if_neg h22]; norm_num
    · simp only [hc0_w1, hc0_w1.symm, hc0_w2, hw12, ite_false, ite_true,
        (hmem_nb.mp hw1_nb).symm]
      rw [hdot_two 0 1 0 2 1 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [ite_true]
      rw [hdot_two 0 1 0 1 1 1 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · have hna : ¬ G.Adj w1 w2 := hno_cross w1 w2 hw1_nb hw2_nb hw12 w1 (hu_in_arm w1 hw1_nb).1
        w2 (hu_in_arm w2 hw2_nb).1
      simp only [hw12, hw12.symm, hna, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 1 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      have hna : ¬ G.Adj w1 j := hno_cross w1 w3 hw1_nb hw3_nb hw13 w1 (hu_in_arm w1 hw1_nb).1 j hj3
      simp only [hnw1, hnw1.symm, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two 0 1 ((P j).1.length + 1) ((P j).1.length + 2) 1 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · simp only [hc0_w1, hc0_w2, hc0_w2.symm, hw12.symm, ite_false, ite_true,
        (hmem_nb.mp hw2_nb).symm]
      rw [hdot_two 0 1 0 2 1 (-1) (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · have hna : ¬ G.Adj w2 w1 := hno_cross w2 w1 hw2_nb hw1_nb hw12.symm w2 (hu_in_arm w2 hw2_nb).1
        w1 (hu_in_arm w1 hw1_nb).1
      simp only [hw12.symm, hna, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 (-1) 1 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · simp only [hw12.symm, ite_false, ite_true]
      rw [hdot_two 0 1 0 1 1 (-1) 1 (-1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds j hj3
      have hna : ¬ G.Adj w2 j := hno_cross w2 w3 hw2_nb hw3_nb hw23 w2 (hu_in_arm w2 hw2_nb).1 j hj3
      simp only [hw12.symm, hnw1, hnw2, hnw2.symm, hnc, hna, ite_false, ite_true]
      rw [hdot_two 0 1 ((P j).1.length + 1) ((P j).1.length + 2) 1 (-1) (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hadj : G.Adj i c0 ↔ (P i).1.length = 1 := by
        rw [G.adj_comm]; exact hcw3_adj_iff i hi3
      simp only [hc0_w1, hc0_w2, hnc, hnw1, hnw2, ite_false, ite_true, hadj]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 2 (-1) 1 (-1) 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      have h10 : (P i).1.length + 1 ≠ 0 := by omega
      have h20 : (P i).1.length + 2 ≠ 0 := by omega
      have h22 : (P i).1.length + 2 ≠ 2 := by omega
      by_cases hlen1 : (P i).1.length = 1
      · rw [if_pos hlen1, if_neg h10, if_pos (by omega), if_neg h20, if_neg h22]; norm_num
      · rw [if_neg hlen1, if_neg h10, if_neg (by omega), if_neg h20, if_neg h22]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hna : ¬ G.Adj i w1 := hno_cross w3 w1 hw3_nb hw1_nb hw13.symm i hi3 w1 (hu_in_arm w1 hw1_nb).1
      simp only [hnw1, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 1 (-1) 1 1 1
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨h1, h2, hnc, hnw1, hnw2⟩ := hArm3_bounds i hi3
      have hna : ¬ G.Adj i w2 := hno_cross w3 w2 hw3_nb hw2_nb hw23.symm i hi3 w2 (hu_in_arm w2 hw2_nb).1
      simp only [hw12.symm, hnw1, hnw2, hnc, hna, ite_false, ite_true]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) 0 1 (-1) 1 1 (-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; norm_num
    · obtain ⟨hi1, hi2, hinc, hinw1, hinw2⟩ := hArm3_bounds i hi3
      obtain ⟨hj1, hj2, hjnc, hjnw1, hjnw2⟩ := hArm3_bounds j hj3
      simp only [hinc, hinw1, hinw2, hjnc, hjnw1, hjnw2, ite_false, harm3_adj_iff i hi3 j hj3]
      rw [hdot_two ((P i).1.length + 1) ((P i).1.length + 2) ((P j).1.length + 1) ((P j).1.length + 2)
        (-1) 1 (-1) 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]; norm_num
      · have hne_len : (P i).1.length ≠ (P j).1.length := fun h =>
          hij (harm_uniq w3 hw3_nb _ i hi3 j hj3 h rfl)
        rw [if_neg hij]
        by_cases h1 : (P i).1.length + 1 = (P j).1.length
        · rw [if_pos (Or.inl h1), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), if_neg (by omega)]; norm_num
        · by_cases h2 : (P j).1.length + 1 = (P i).1.length
          · rw [if_pos (Or.inr h2), if_neg (by omega), if_pos (by omega),
              if_neg (by omega), if_neg (by omega)]; norm_num
          · rw [if_neg (by tauto), if_neg (by omega), if_neg (by omega),
              if_neg (by omega), if_neg (by omega)]; norm_num

private lemma tree_case_A_embedding_low {k : ℕ} (hk : 2 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1)
    (hG_tree : G.IsTree)
    (hall_le2 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 2) :
    ∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ) := by
    classical
    have hmem_nb : ∀ {u w : Fin k}, w ∈ G.neighborFinset u ↔ G.Adj u w := fun {u w} =>
      SimpleGraph.mem_neighborFinset G u w
    have huniq : ∀ {u v : Fin k} (p q : G.Walk u v), p.IsPath → q.IsPath → p = q :=
      fun p q hp hq => (hG_tree.existsUnique_path _ _).unique hp hq
    have htree_edge := tree_edge_dichotomy G hG_tree
    -- Pick a leaf r0 maximizing path length from 0
    let z0 : Fin k := ⟨0, by omega⟩
    let P0 : (u : Fin k) → {p : G.Walk z0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path z0 u).choose, (hG_tree.existsUnique_path z0 u).choose_spec.1⟩
    obtain ⟨r0, _, hr0_max⟩ := exists_max_image (univ : Finset (Fin k)) (fun u => (P0 u).1.length)
      ⟨z0, mem_univ _⟩
    have hr0_deg1 : (G.neighborFinset r0).card ≤ 1 := by
      -- Every neighbor w of r0 must have (P0 w).length < (P0 r0).length, hence must be the unique penultimate vertex of P0 r0!
      have hr0_ne : r0 ≠ z0 := by
        intro h
        subst h
        -- Some neighbor of z0 exists since k ≥ 2 and G is connected
        let z1 : Fin k := ⟨1, by omega⟩
        have hz01 : z0 ≠ z1 := fun heq => by have := congrArg Fin.val heq; simp [z0, z1] at this
        have hlen_pos_ne : ∀ {u v : Fin k} (w : G.Walk u v), u ≠ v → 1 ≤ w.length := by
          intro u v w huv
          cases w with
          | nil => exact absurd rfl huv
          | cons _ _ => simp
        have hlen1 : 1 ≤ (P0 z1).1.length := hlen_pos_ne (P0 z1).1 hz01
        have hz00 : (P0 z0).1.length = 0 := by
          have : (P0 z0).1 = SimpleGraph.Walk.nil := huniq _ _ (P0 z0).2 SimpleGraph.Walk.IsPath.nil
          rw [this]; rfl
        have := hr0_max z1 (mem_univ _)
        omega
      have hlen_pos : 1 ≤ (P0 r0).1.length := by
        cases h1 : (P0 r0).1 with
        | nil => exact absurd rfl hr0_ne
        | cons _ _ => simp
      let par := (P0 r0).1.getVert ((P0 r0).1.length - 1)
      have hsub : G.neighborFinset r0 ⊆ {par} := by
        intro w hw
        have hadj : G.Adj r0 w := hmem_nb.mp hw
        rcases htree_edge z0 r0 w hadj with ⟨_, hinc⟩ | ⟨hcat, _⟩
        · exfalso
          change (P0 w).1.length = (P0 r0).1.length + 1 at hinc
          have := hr0_max w (mem_univ _); omega
        · rw [mem_singleton]
          change (P0 r0).1 = (P0 w).1.concat hadj.symm at hcat
          have hlen_w : (P0 w).1.length = (P0 r0).1.length - 1 := by
            have := congrArg SimpleGraph.Walk.length hcat
            rw [SimpleGraph.Walk.length_concat] at this; omega
          simp only [par]
          conv_rhs => rw [hcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
          simp [hlen_w]
      exact (card_le_card hsub).trans (by simp)
    -- Now root the tree at leaf r0!
    let P : (u : Fin k) → {p : G.Walk r0 u // p.IsPath} := fun u =>
      ⟨(hG_tree.existsUnique_path r0 u).choose, (hG_tree.existsUnique_path r0 u).choose_spec.1⟩
    have hPr0 : (P r0).1.length = 0 := by
      have : (P r0).1 = SimpleGraph.Walk.nil := huniq _ _ (P r0).2 SimpleGraph.Walk.IsPath.nil
      rw [this]; rfl
    have hpar_ex : ∀ v : Fin k, 1 ≤ (P v).1.length →
        ∃ par : Fin k, G.Adj par v ∧ (P par).1.length + 1 = (P v).1.length := by
      intro v hv
      let par := (P v).1.getVert ((P v).1.length - 1)
      have hadj : G.Adj par v := by
        have h := (P v).1.adj_getVert_succ (show (P v).1.length - 1 < (P v).1.length by omega)
        rwa [show (P v).1.length - 1 + 1 = (P v).1.length by omega, SimpleGraph.Walk.getVert_length] at h
      have hsupp : par ∈ (P v).1.support := SimpleGraph.Walk.getVert_mem_support _ _
      have htake : (P v).1.takeUntil par hsupp = (P par).1 := huniq _ _ ((P v).2.takeUntil hsupp) (P par).2
      have hdrop : (P v).1.dropUntil par hsupp = SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil :=
        huniq _ _ ((P v).2.dropUntil hsupp)
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]))
      have hsp := congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.take_spec (P v).1 hsupp)
      rw [SimpleGraph.Walk.length_append, htake, hdrop] at hsp
      exact ⟨par, hadj, by simpa using hsp⟩
    have hdist_uniq : ∀ d : ℕ, ∀ v1 v2 : Fin k, (P v1).1.length = d → (P v2).1.length = d → v1 = v2 := by
      intro d
      induction d with
      | zero =>
        intro v1 v2 h1 h2
        have e1 : v1 = r0 := by
          cases h : (P v1).1 with
          | nil => rfl
          | cons _ _ => rw [h] at h1; simp at h1
        have e2 : v2 = r0 := by
          cases h : (P v2).1 with
          | nil => rfl
          | cons _ _ => rw [h] at h2; simp at h2
        rw [e1, e2]
      | succ d ih =>
        intro v1 v2 h1 h2
        obtain ⟨p1, hadj1, hlen1⟩ := hpar_ex v1 (by omega)
        obtain ⟨p2, hadj2, hlen2⟩ := hpar_ex v2 (by omega)
        have hpeq : p1 = p2 := ih p1 p2 (by omega) (by omega)
        subst hpeq
        by_contra hv12
        cases d with
        | zero =>
          have hp1r : p1 = r0 := ih p1 r0 (by omega) hPr0
          rw [hp1r] at hadj1 hadj2
          have hsub : ({v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset r0 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have h2c : ({v1, v2} : Finset (Fin k)).card = 2 := by
            rw [card_insert_of_notMem (by simp [hv12]), card_singleton]
          have := card_le_card hsub; omega
        | succ d' =>
          obtain ⟨q0, hq0_adj, hq0_len⟩ := hpar_ex p1 (by omega)
          have hq1 : q0 ≠ v1 := fun h => by subst h; omega
          have hq2 : q0 ≠ v2 := fun h => by subst h; omega
          have hsub3 : ({q0, v1, v2} : Finset (Fin k)) ⊆ G.neighborFinset p1 := by
            intro x hx; simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hmem_nb.mpr hq0_adj.symm
            · exact hmem_nb.mpr hadj1
            · exact hmem_nb.mpr hadj2
          have hc3 : ({q0, v1, v2} : Finset (Fin k)).card = 3 := by
            rw [card_insert_of_notMem (by simp [hq1, hq2]), card_insert_of_notMem (by simp [hv12]),
              card_singleton]
          have := hall_le2 p1
          have := card_le_card hsub3; omega
    have hdist_lt : ∀ v : Fin k, (P v).1.length < k := by
      intro v
      have hinj : Function.Injective (fun u : Fin k => (P u).1.length) :=
        fun u1 u2 h => hdist_uniq _ u1 u2 h rfl
      have hcard_img : (univ.image (fun u : Fin k => (P u).1.length)).card = k := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
      have hsub : Finset.range ((P v).1.length + 1) ⊆ univ.image (fun u : Fin k => (P u).1.length) := by
        intro d hd
        have hd_le : d ≤ (P v).1.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
        have hstep : ∀ t, t ≤ (P v).1.length → (P v).1.length - t ∈ univ.image (fun u : Fin k => (P u).1.length) := by
          intro t
          induction t with
          | zero => intro _; exact mem_image.mpr ⟨v, mem_univ _, by simp⟩
          | succ t ih =>
            intro ht
            rcases mem_image.mp (ih (by omega)) with ⟨w, _, hw⟩
            obtain ⟨par, _, hplen⟩ := hpar_ex w (by omega)
            exact mem_image.mpr ⟨par, mem_univ _, by omega⟩
        have hEq : (P v).1.length - ((P v).1.length - d) = d := by omega
        exact hEq ▸ hstep ((P v).1.length - d) (by omega)
      have hc := card_le_card hsub
      rw [Finset.card_range, hcard_img] at hc
      omega
    have hadj_iff : ∀ u v : Fin k,
        G.Adj u v ↔ (P u).1.length + 1 = (P v).1.length ∨ (P v).1.length + 1 = (P u).1.length := by
      intro u v
      constructor
      · intro hadj
        rcases htree_edge r0 u v hadj with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (h | h)
        · obtain ⟨par, hadj, hplen⟩ := hpar_ex v (by omega)
          have heq : par = u := hdist_uniq _ par u (by omega) rfl
          exact heq ▸ hadj
        · obtain ⟨par, hadj, hplen⟩ := hpar_ex u (by omega)
          have heq : par = v := hdist_uniq _ par v (by omega) rfl
          exact (heq ▸ hadj).symm
    -- A_k embedding into Fin (k + 1) → ℤ: v ↦ e_{d(v)} - e_{d(v)+1}
    let β : Fin k → Fin (k + 1) → ℤ := fun v t =>
      if t.val = (P v).1.length then 1 else if t.val = (P v).1.length + 1 then -1 else 0
    refine ⟨k + 1, le_rfl, β, ?_⟩
    intro i j
    have hi_lt := hdist_lt i
    have hj_lt := hdist_lt j
    have hdot : ∑ t : Fin (k + 1), (β i t : ℝ) * (β j t : ℝ) =
        (if (P i).1.length = (P j).1.length then (1 : ℝ) else 0) +
        (if (P i).1.length = (P j).1.length + 1 then -1 else 0) +
        (if (P i).1.length + 1 = (P j).1.length then -1 else 0) +
        (if (P i).1.length + 1 = (P j).1.length + 1 then 1 else 0) := by
      let fa1 : Fin (k + 1) := ⟨(P i).1.length, by omega⟩
      let fa2 : Fin (k + 1) := ⟨(P i).1.length + 1, by omega⟩
      have hne : fa1 ≠ fa2 := fun h => by have := congrArg Fin.val h; simp [fa1, fa2] at this
      rw [← sum_subset (subset_univ ({fa1, fa2} : Finset (Fin (k + 1)))) (fun t _ ht => by
        simp only [mem_insert, mem_singleton, not_or] at ht
        have h1 : t.val ≠ (P i).1.length := fun h => ht.1 (Fin.ext h)
        have h2 : t.val ≠ (P i).1.length + 1 := fun h => ht.2 (Fin.ext h)
        simp [β, h1, h2])]
      rw [sum_insert (by simp [hne]), sum_singleton]
      simp only [β, fa1, fa2, if_true, if_neg (show (P i).1.length + 1 ≠ (P i).1.length by omega)]
      by_cases h1 : (P i).1.length = (P j).1.length <;>
        by_cases h2 : (P i).1.length = (P j).1.length + 1 <;>
        by_cases h3 : (P i).1.length + 1 = (P j).1.length <;>
        simp [h1, h2, h3]
    rw [hdot]
    by_cases hij : i = j
    · subst hij
      have h2 : (P i).1.length ≠ (P i).1.length + 1 := by omega
      have h3 : (P i).1.length + 1 ≠ (P i).1.length := by omega
      rw [hdiag i, if_pos rfl, if_neg h2, if_neg h3, if_pos rfl]; norm_num
    · have hne_d : (P i).1.length ≠ (P j).1.length := fun h => hij (hdist_uniq _ i j h rfl)
      have hne_d1 : (P i).1.length + 1 ≠ (P j).1.length + 1 := by omega
      rcases hoff i j hij with h0 | h1
      · have hna : ¬ G.Adj i j := by simp only [hG_adj, h0]; norm_num
        rw [hadj_iff] at hna
        push Not at hna
        rw [h0, if_neg hne_d, if_neg hna.2.symm, if_neg hna.1, if_neg hne_d1]; norm_num
      · have ha : G.Adj i j := (hG_adj i j).mpr h1
        rw [hadj_iff] at ha
        rw [h1]
        rcases ha with ha | ha
        · have : (P i).1.length ≠ (P j).1.length + 1 := by omega
          rw [if_neg hne_d, if_neg this, if_pos ha, if_neg hne_d1]; norm_num
        · have : (P i).1.length + 1 ≠ (P j).1.length := by omega
          rw [if_neg hne_d, if_pos ha.symm, if_neg this, if_neg hne_d1]; norm_num

lemma tree_classification_ADE {k : ℕ} (hk : 1 ≤ k)
    (α : Fin k → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ i, inner ℝ (α i) (α i) = 2)
    (hoff : ∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1)
    (hind : LinearIndependent ℝ α)
    (hconn : ∀ A B : Finset (Fin k), A ∪ B = univ → Disjoint A B →
      (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) → A.Nonempty → B.Nonempty → False) :
    (∃ (m : ℕ) (_ : m ≤ k + 1) (β : Fin k → Fin m → ℤ),
      ∀ i j : Fin k, inner ℝ (α i) (α j) = ∑ t : Fin m, (β i t : ℝ) * (β j t : ℝ)) ∨
    (6 ≤ k ∧ k ≤ 8 ∧ ∃ e : Equiv.Perm (Fin k), ∀ i j : Fin k,
      inner ℝ (α (e i)) (α (e j)) = (eCartan i.val j.val : ℝ)) := by
  classical
  by_cases hNoE : IsExceptional α
  · exact Or.inr hNoE
  left
  by_cases hone : k = 1
  · subst k
    refine ⟨2, by decide, fun _ _ => 1, ?_⟩
    intro i j
    rw [Subsingleton.elim j i, hdiag]
    norm_num [Fin.sum_univ_two]
  let G : SimpleGraph (Fin k) :=
    { Adj := fun i j => inner ℝ (α i) (α j) = -1
      symm := ⟨fun i j h => by rw [real_inner_comm]; exact h⟩
      loopless := ⟨fun i h => by rw [hdiag i] at h; norm_num at h⟩ }
  have hG_adj : ∀ i j, G.Adj i j ↔ inner ℝ (α i) (α j) = -1 := fun _ _ => Iff.rfl
  obtain ⟨hG_tree, hdeg_le_3, hat_most_one_deg3⟩ :=
    simple_root_tree_props_low hk α hdiag hoff hind hconn G hG_adj
  by_cases hdeg3 : ∃ c0 : Fin k, (G.neighborFinset c0).card = 3
  · obtain ⟨c0, hc0_deg⟩ := hdeg3
    exact tree_case_D_embedding_low hk α hdiag hoff hind G hG_adj hG_tree hdeg_le_3 hat_most_one_deg3 hNoE c0 hc0_deg
  · push Not at hdeg3
    have hall_le2 : ∀ v : Fin k, (G.neighborFinset v).card ≤ 2 := fun v => by
      have := hdeg_le_3 v; have := hdeg3 v; omega
    exact tree_case_A_embedding_low (by omega) α hdiag hoff G hG_adj hG_tree hall_le2


end TreeClassification

end Seed135Frame

-- Seed135Basis

/- Strengthen Seed136Tree's simple-root basis (adapted there from Left to
   Solve PR 101570). Retain membership in the original additive lattice so
   that integral pairings against its generators transfer to the basis. -/
namespace Seed135Frame
open Finset Seed136Frame
open scoped BigOperators

lemma exists_integral_basis
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False) :
    ∃ (α : Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))) →
        EuclideanSpace ℝ (Fin 157)),
      (∀ i, α i ∈ Submodule.span ℝ (u '' (R : Set (Fin 157)))) ∧
      (∀ i, α i ∈ AddSubgroup.closure (u '' (R : Set (Fin 157)))) ∧
      (∀ i, inner ℝ (α i) (α i) = 2) ∧
      (∀ i j, i ≠ j → inner ℝ (α i) (α j) = 0 ∨ inner ℝ (α i) (α j) = -1) ∧
      LinearIndependent ℝ α ∧
      (∀ r ∈ R, ∃ c : Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))) → ℤ,
        u r = ∑ i, (c i : ℝ) • α i) ∧
      (∀ A B : Finset (Fin (Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))))),
        A ∪ B = univ → Disjoint A B →
        (∀ i ∈ A, ∀ j ∈ B, inner ℝ (α i) (α j) = 0) →
        A.Nonempty → B.Nonempty → False) := by
  classical
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) :=
    Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let k := Module.finrank ℝ W
  let Λ : AddSubgroup (EuclideanSpace ℝ (Fin 157)) :=
    AddSubgroup.closure (u '' (R : Set (Fin 157)))
  have hΛW : ∀ v ∈ Λ, v ∈ W := by
    intro v hv
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact Submodule.subset_span ⟨r, hr, rfl⟩
    · exact W.zero_mem
    · intro x y _ _ hx hy; exact W.add_mem hx hy
    · intro x _ hx; exact W.neg_mem hx
  have hgen_int : ∀ r ∈ R, ∀ s ∈ R, ∃ z : ℤ, inner ℝ (u r) (u s) = (z : ℝ) := by
    intro r hr s hs
    by_cases hrs : r = s
    · subst hrs; exact ⟨2, by rw [hdiag r hr]; norm_num⟩
    · rcases hoff r hr s hs hrs with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have hΛ_int_gen : ∀ v ∈ Λ, ∀ s ∈ R, ∃ z : ℤ, inner ℝ v (u s) = (z : ℝ) := by
    intro v hv s hs
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact hgen_int r hr s hs
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by rw [inner_add_left, hzx, hzy]; push_cast; ring⟩
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨-zx, by rw [inner_neg_left, hzx]; push_cast; ring⟩
  have hΛ_int : ∀ v ∈ Λ, ∀ w ∈ Λ, ∃ z : ℤ, inner ℝ v w = (z : ℝ) := by
    intro v hv w hw
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨s, hs, rfl⟩; exact hΛ_int_gen v hv s hs
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩
      exact ⟨zx + zy, by rw [inner_add_right, hzx, hzy]; push_cast; ring⟩
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨-zx, by rw [inner_neg_right, hzx]; push_cast; ring⟩
  have hΛ_even : ∀ v ∈ Λ, ∃ z : ℤ, inner ℝ v v = (2 * z : ℝ) := by
    intro v hv
    refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨r, hr, rfl⟩; exact ⟨1, by rw [hdiag r hr]; norm_num⟩
    · exact ⟨0, by simp⟩
    · rintro x y hx hy ⟨zx, hzx⟩ ⟨zy, hzy⟩
      obtain ⟨zxy, hzxy⟩ := hΛ_int x hx y hy
      refine ⟨zx + zy + zxy, ?_⟩
      have hcomm : inner ℝ y x = inner ℝ x y := real_inner_comm x y
      rw [inner_add_left, inner_add_right, inner_add_right, hzx, hzy, hcomm, hzxy]
      push_cast; ring
    · rintro x _ ⟨zx, hzx⟩
      exact ⟨zx, by rw [inner_neg_left, inner_neg_right, neg_neg, hzx]⟩
  -- Root set Φ = {v ∈ Λ | ⟪v, v⟫ = 2} is finite
  let Φset : Set (EuclideanSpace ℝ (Fin 157)) := {v | v ∈ Λ ∧ inner ℝ v v = 2}
  have hΦ_fin : Φset.Finite := by
    let Box := {r // r ∈ R} → {z : ℤ // z ∈ Finset.Icc (-2 : ℤ) 2}
    let f : Φset → Box := fun v r =>
      let z := (hΛ_int_gen v.1 v.2.1 r.1 r.2).choose
      ⟨z, by
        have hz : inner ℝ v.1 (u r.1) = (z : ℝ) := (hΛ_int_gen v.1 v.2.1 r.1 r.2).choose_spec
        have hcs := abs_real_inner_le_norm v.1 (u r.1)
        have hsq : inner ℝ v.1 (u r.1) ^ 2 ≤ inner ℝ v.1 v.1 * inner ℝ (u r.1) (u r.1) := by
          have h1 : ‖v.1‖ ^ 2 = inner ℝ v.1 v.1 := (real_inner_self_eq_norm_sq v.1).symm
          have h2 : ‖u r.1‖ ^ 2 = inner ℝ (u r.1) (u r.1) := (real_inner_self_eq_norm_sq (u r.1)).symm
          have h3 : (|inner ℝ v.1 (u r.1)|) ^ 2 ≤ (‖v.1‖ * ‖u r.1‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rw [sq_abs, mul_pow, h1, h2] at h3
          exact h3
        rw [v.2.2, hdiag r.1 r.2, hz] at hsq
        have hzi : z ^ 2 ≤ 4 := by exact_mod_cast (show (z : ℝ) ^ 2 ≤ 4 by linarith)
        rw [Finset.mem_Icc]
        constructor <;> nlinarith⟩
    have hfinj : Function.Injective f := by
      intro v1 v2 h
      apply Subtype.ext
      have hdiffW : v1.1 - v2.1 ∈ W := W.sub_mem (hΛW v1.1 v1.2.1) (hΛW v2.1 v2.2.1)
      have horth : ∀ r ∈ R, inner ℝ (v1.1 - v2.1) (u r) = 0 := by
        intro r hr
        have hfr := congrArg Subtype.val (congrFun h ⟨r, hr⟩)
        have h1 := (hΛ_int_gen v1.1 v1.2.1 r hr).choose_spec
        have h2 := (hΛ_int_gen v2.1 v2.2.1 r hr).choose_spec
        rw [inner_sub_left, h1, h2]
        exact sub_eq_zero.mpr (congrArg (Int.cast : ℤ → ℝ) hfr)
      have horthW : ∀ w ∈ W, inner ℝ (v1.1 - v2.1) w = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨r, hr, rfl⟩; exact horth r hr
        · simp
        · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
        · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horthW (v1.1 - v2.1) hdiffW))
    have : Finite Φset := Finite.of_injective f hfinj
    exact Set.toFinite Φset
  let Φ : Finset (EuclideanSpace ℝ (Fin 157)) := hΦ_fin.toFinset
  have hmemΦ : ∀ v, v ∈ Φ ↔ v ∈ Λ ∧ inner ℝ v v = 2 := fun v => by
    simp [Φ, Φset]
  have hΦW : ∀ v ∈ Φ, v ∈ W := fun v hv => hΛW v ((hmemΦ v).mp hv).1
  have hΦ0 : ∀ v ∈ Φ, v ≠ 0 := fun v hv h0 => by
    have h2 := ((hmemΦ v).mp hv).2
    rw [h0, inner_zero_left] at h2; norm_num at h2
  obtain ⟨h, _hhW, hh_ne⟩ := exists_generic_functional W Φ hΦW hΦ0
  let Φpos : Finset (EuclideanSpace ℝ (Fin 157)) := Φ.filter (fun v => 0 < inner ℝ h v)
  let Δ : Finset (EuclideanSpace ℝ (Fin 157)) :=
    Φpos.filter (fun v => ∀ a ∈ Φpos, ∀ b ∈ Φpos, a + b ≠ v)
  have hΔ_sub : Δ ⊆ Φpos := filter_subset _ _
  have hΦpos_sub : Φpos ⊆ Φ := filter_subset _ _
  have hspan_pos : ∀ n : ℕ, ∀ v ∈ Φpos,
      (Φpos.filter (fun w => inner ℝ h w < inner ℝ h v)).card ≤ n →
      v ∈ AddSubmonoid.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) := by
    intro n
    induction n with
    | zero =>
      intro v hv hcard0
      by_cases hvΔ : v ∈ Δ
      · exact AddSubmonoid.subset_closure hvΔ
      · simp only [Δ, mem_filter, hv, true_and, not_forall, not_not] at hvΔ
        obtain ⟨a, ha, b, hb, hab⟩ := hvΔ
        have hb_pos : 0 < inner ℝ h b := (mem_filter.mp hb).2
        have ha_lt : inner ℝ h a < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have ha_mem : a ∈ Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) :=
          mem_filter.mpr ⟨ha, ha_lt⟩
        have hpos : 0 < (Φpos.filter (fun w => inner ℝ h w < inner ℝ h v)).card :=
          card_pos.mpr ⟨a, ha_mem⟩
        omega
    | succ n ih =>
      intro v hv hcardn
      by_cases hvΔ : v ∈ Δ
      · exact AddSubmonoid.subset_closure hvΔ
      · simp only [Δ, mem_filter, hv, true_and, not_forall, not_not] at hvΔ
        obtain ⟨a, ha, b, hb, hab⟩ := hvΔ
        have ha_pos : 0 < inner ℝ h a := (mem_filter.mp ha).2
        have hb_pos : 0 < inner ℝ h b := (mem_filter.mp hb).2
        have ha_lt : inner ℝ h a < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have hb_lt : inner ℝ h b < inner ℝ h v := by rw [← hab, inner_add_right]; linarith
        have hsub_lt : ∀ x ∈ Φpos, inner ℝ h x < inner ℝ h v →
            (Φpos.filter (fun w => inner ℝ h w < inner ℝ h x)).card ≤ n := by
          intro x hx hxv
          have hss : Φpos.filter (fun w => inner ℝ h w < inner ℝ h x) ⊂
              Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun w hw => mem_filter.mpr ⟨(mem_filter.mp hw).1, lt_trans (mem_filter.mp hw).2 hxv⟩,
              fun heq => ?_⟩
            have hx_in : x ∈ Φpos.filter (fun w => inner ℝ h w < inner ℝ h v) :=
              mem_filter.mpr ⟨hx, hxv⟩
            rw [← heq] at hx_in
            exact lt_irrefl _ (mem_filter.mp hx_in).2
          have hlt := card_lt_card hss
          omega
        rw [← hab]
        exact AddSubmonoid.add_mem _ (ih a ha (hsub_lt a ha ha_lt)) (ih b hb (hsub_lt b hb hb_lt))
  have hΔ_gen_Λ : ∀ r ∈ R, u r ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) := by
    intro r hr
    have hrΦ : u r ∈ Φ := (hmemΦ _).mpr ⟨AddSubgroup.subset_closure ⟨r, hr, rfl⟩, hdiag r hr⟩
    have hne : inner ℝ h (u r) ≠ 0 := hh_ne (u r) hrΦ
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hnegΦ : -u r ∈ Φ := (hmemΦ _).mpr
        ⟨Λ.neg_mem ((hmemΦ _).mp hrΦ).1, by rw [inner_neg_left, inner_neg_right, neg_neg, hdiag r hr]⟩
      have hneg_pos : -u r ∈ Φpos := mem_filter.mpr ⟨hnegΦ, by rw [inner_neg_right]; linarith⟩
      have hcl := hspan_pos Φpos.card (-u r) hneg_pos (card_le_card (filter_subset _ _))
      have hgrp : -u r ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))) :=
        AddSubmonoid.closure_le.mpr (fun x hx => AddSubgroup.subset_closure hx) hcl
      simpa using (AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157)))).neg_mem hgrp
    · have hr_pos : u r ∈ Φpos := mem_filter.mpr ⟨hrΦ, hpos⟩
      have hcl := hspan_pos Φpos.card (u r) hr_pos (card_le_card (filter_subset _ _))
      exact AddSubmonoid.closure_le.mpr (fun x hx => AddSubgroup.subset_closure hx) hcl
  -- Obtuse angles on Δ
  have hΔ_obtuse : ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → inner ℝ x y = 0 ∨ inner ℝ x y = -1 := by
    intro x hx y hy hxy
    have hxΦ := hΦpos_sub (hΔ_sub hx)
    have hyΦ := hΦpos_sub (hΔ_sub hy)
    have hxΛ := ((hmemΦ x).mp hxΦ).1
    have hyΛ := ((hmemΦ y).mp hyΦ).1
    have hx2 := ((hmemΦ x).mp hxΦ).2
    have hy2 := ((hmemΦ y).mp hyΦ).2
    obtain ⟨z, hz⟩ := hΛ_int x hxΛ y hyΛ
    have hsub_pos : 0 < inner ℝ (x - y) (x - y) :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr (sub_ne_zero.mpr hxy)))
    have hadd_ne : x + y ≠ 0 := by
      intro h0
      have hx_pos : 0 < inner ℝ h x := (mem_filter.mp (hΔ_sub hx)).2
      have hy_pos : 0 < inner ℝ h y := (mem_filter.mp (hΔ_sub hy)).2
      have hsum0 : inner ℝ h (x + y) = 0 := by rw [h0, inner_zero_right]
      rw [inner_add_right] at hsum0
      linarith
    have hadd_pos : 0 < inner ℝ (x + y) (x + y) :=
      lt_of_le_of_ne real_inner_self_nonneg (Ne.symm (inner_self_ne_zero.mpr hadd_ne))
    have hcomm : inner ℝ y x = inner ℝ x y := real_inner_comm x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz] at hsub_pos
    rw [inner_add_left, inner_add_right, inner_add_right, hx2, hy2, hcomm, hz] at hadd_pos
    have hz_range : z = -1 ∨ z = 0 ∨ z = 1 := by
      have hlt : (z : ℝ) < 2 := by linarith
      have hgt : (-2 : ℝ) < (z : ℝ) := by linarith
      have hlti : z < 2 := by exact_mod_cast hlt
      have hgti : -2 < z := by exact_mod_cast hgt
      omega
    rcases hz_range with rfl | rfl | rfl
    · exact Or.inr (by simpa using hz)
    · exact Or.inl (by simpa using hz)
    · exfalso
      have hdiffΦ : x - y ∈ Φ := (hmemΦ _).mpr ⟨Λ.sub_mem hxΛ hyΛ, by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz]
        norm_num⟩
      have hne := hh_ne (x - y) hdiffΦ
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hyxΦ : y - x ∈ Φ := (hmemΦ _).mpr ⟨Λ.sub_mem hyΛ hxΛ, by
          rw [inner_sub_left, inner_sub_right, inner_sub_right, hx2, hy2, hcomm, hz]
          norm_num⟩
        have hyx_pos : y - x ∈ Φpos := mem_filter.mpr ⟨hyxΦ, by
          rw [inner_sub_right] at hneg ⊢; linarith⟩
        exact (mem_filter.mp hy).2 (y - x) hyx_pos x (hΔ_sub hx) (sub_add_cancel y x)
      · have hxy_pos : x - y ∈ Φpos := mem_filter.mpr ⟨hdiffΦ, hpos⟩
        exact (mem_filter.mp hx).2 (x - y) hxy_pos y (hΔ_sub hy) (sub_add_cancel x y)
  -- Linear independence of Δ
  have hΔ_ind : LinearIndependent ℝ (Subtype.val : {v // v ∈ Δ} → EuclideanSpace ℝ (Fin 157)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let p : EuclideanSpace ℝ (Fin 157) := ∑ x : {v // v ∈ Δ}, max (c x) 0 • x.1
    let q : EuclideanSpace ℝ (Fin 157) := ∑ x : {v // v ∈ Δ}, max (-c x) 0 • x.1
    have hpq : p = q := by
      apply sub_eq_zero.mp
      simp only [p, q, ← sum_sub_distrib, ← sub_smul]
      have hterm : ∀ x : {v // v ∈ Δ}, (max (c x) 0 - max (-c x) 0) • x.1 = c x • x.1 := by
        intro x
        rcases le_or_gt (c x) 0 with hle | hgt
        · rw [max_eq_right hle, max_eq_left (by linarith)]; congr 1; ring
        · rw [max_eq_left (le_of_lt hgt), max_eq_right (by linarith)]; congr 1; ring
      simp_rw [hterm]
      exact hc
    have hp_le0 : inner ℝ p p ≤ 0 := by
      rw [show inner ℝ p p = inner ℝ p q by rw [hpq]]
      simp only [p, q]
      rw [sum_inner]
      apply sum_nonpos; intro x _
      rw [inner_sum]
      apply sum_nonpos; intro y _
      rw [inner_smul_left, inner_smul_right, conj_trivial]
      by_cases hxy : x = y
      · subst hxy
        have hprod0 : max (c x) 0 * (max (-c x) 0 * inner ℝ x.1 x.1) = 0 := by
          rcases le_or_gt (c x) 0 with hle | hgt
          · rw [max_eq_right hle, zero_mul]
          · rw [max_eq_right (show -c x ≤ 0 by linarith), zero_mul, mul_zero]
        rw [hprod0]
      · have hne : x.1 ≠ y.1 := fun h1 => hxy (Subtype.ext h1)
        have hle : inner ℝ x.1 y.1 ≤ 0 := by
          rcases hΔ_obtuse x.1 x.2 y.1 y.2 hne with h0 | h1 <;> linarith
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _)
          (mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) hle)
    have hp0 : p = 0 := inner_self_eq_zero.mp (le_antisymm hp_le0 real_inner_self_nonneg)
    have hq0 : q = 0 := hpq ▸ hp0
    have hcp0 : ∀ x : {v // v ∈ Δ}, max (c x) 0 = 0 := by
      have hhp : ∑ x : {v // v ∈ Δ}, max (c x) 0 * inner ℝ h x.1 = 0 := by
        have h0 : inner ℝ h p = 0 := by rw [hp0, inner_zero_right]
        simp only [p, inner_sum, inner_smul_right] at h0
        exact h0
      have hnn : ∀ x ∈ (univ : Finset {v // v ∈ Δ}), 0 ≤ max (c x) 0 * inner ℝ h x.1 :=
        fun x _ => mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (hΔ_sub x.2)).2)
      intro x
      have hx0 := (sum_eq_zero_iff_of_nonneg hnn).mp hhp x (mem_univ x)
      exact (mul_eq_zero.mp hx0).resolve_right (ne_of_gt (mem_filter.mp (hΔ_sub x.2)).2)
    have hcn0 : ∀ x : {v // v ∈ Δ}, max (-c x) 0 = 0 := by
      have hhq : ∑ x : {v // v ∈ Δ}, max (-c x) 0 * inner ℝ h x.1 = 0 := by
        have h0 : inner ℝ h q = 0 := by rw [hq0, inner_zero_right]
        simp only [q, inner_sum, inner_smul_right] at h0
        exact h0
      have hnn : ∀ x ∈ (univ : Finset {v // v ∈ Δ}), 0 ≤ max (-c x) 0 * inner ℝ h x.1 :=
        fun x _ => mul_nonneg (le_max_right _ _) (le_of_lt (mem_filter.mp (hΔ_sub x.2)).2)
      intro x
      have hx0 := (sum_eq_zero_iff_of_nonneg hnn).mp hhq x (mem_univ x)
      exact (mul_eq_zero.mp hx0).resolve_right (ne_of_gt (mem_filter.mp (hΔ_sub x.2)).2)
    intro x
    have h1 : c x ≤ 0 := max_eq_right_iff.mp (hcp0 x)
    have h2 : -c x ≤ 0 := max_eq_right_iff.mp (hcn0 x)
    linarith
  have hΔ_span : Submodule.span ℝ (Δ : Set (EuclideanSpace ℝ (Fin 157))) = W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun v hv => hΦW v (hΦpos_sub (hΔ_sub hv))
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, hr, rfl⟩
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ (hΔ_gen_Λ r hr)
      · intro x hx; exact Submodule.subset_span hx
      · exact Submodule.zero_mem _
      · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
      · intro x _ hx; exact Submodule.neg_mem _ hx
  have hΔ_card : Δ.card = k := by
    have h1 := finrank_span_eq_card hΔ_ind
    have hrange : Set.range (Subtype.val : {v // v ∈ Δ} → EuclideanSpace ℝ (Fin 157)) =
        (Δ : Set (EuclideanSpace ℝ (Fin 157))) := Subtype.range_coe
    rw [hrange, hΔ_span, Fintype.card_coe] at h1
    exact h1.symm
  let e : Fin k ≃ {v // v ∈ Δ} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hΔ_card])).symm
  let α : Fin k → EuclideanSpace ℝ (Fin 157) := fun i => (e i).1
  have hα_ind : LinearIndependent ℝ α := hΔ_ind.comp e e.injective
  have hα_Z : ∀ r ∈ R, ∃ c : Fin k → ℤ, u r = ∑ i : Fin k, (c i : ℝ) • α i := by
    intro r hr
    have hrep : ∀ v ∈ AddSubgroup.closure (Δ : Set (EuclideanSpace ℝ (Fin 157))),
        ∃ c : Fin k → ℤ, v = ∑ i : Fin k, (c i : ℝ) • α i := by
      intro v hv
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        refine ⟨fun i => if i = e.symm ⟨x, hx⟩ then 1 else 0, ?_⟩
        simp only [α]
        have hterm : ∀ i : Fin k, ((if i = e.symm ⟨x, hx⟩ then (1 : ℤ) else 0 : ℤ) : ℝ) • (e i).1 =
            if i = e.symm ⟨x, hx⟩ then (e i).1 else 0 := fun i => by split_ifs <;> simp
        simp_rw [hterm, sum_ite_eq', mem_univ, if_true, Equiv.apply_symm_apply]
      · exact ⟨fun _ => 0, by simp⟩
      · rintro x y _ _ ⟨cx, rfl⟩ ⟨cy, rfl⟩
        refine ⟨fun i => cx i + cy i, ?_⟩
        simp only [Int.cast_add, add_smul, sum_add_distrib]
      · rintro x _ ⟨cx, rfl⟩
        refine ⟨fun i => -cx i, ?_⟩
        simp only [Int.cast_neg, neg_smul, sum_neg_distrib]
    exact hrep (u r) (hΔ_gen_Λ r hr)
  refine ⟨α, fun i => hΦW (e i).1 (hΦpos_sub (hΔ_sub (e i).2)),
    fun i => ((hmemΦ (e i).1).mp (hΦpos_sub (hΔ_sub (e i).2))).1,
    fun i => ((hmemΦ (e i).1).mp (hΦpos_sub (hΔ_sub (e i).2))).2,
    fun i j hij => hΔ_obtuse (e i).1 (e i).2 (e j).1 (e j).2 (fun h => hij (e.injective (Subtype.ext h))),
    hα_ind, hα_Z, ?_⟩
  -- Connectedness of Dynkin graph from connectedness of H_R
  intro A B hAB hABd hABo hAne hBne
  have hsplit_r : ∀ r ∈ R, (∀ j ∈ B, inner ℝ (u r) (α j) = 0) ∨ (∀ i ∈ A, inner ℝ (u r) (α i) = 0) := by
    intro r hr
    obtain ⟨c, hc⟩ := hα_Z r hr
    let vA : EuclideanSpace ℝ (Fin 157) := ∑ i ∈ A, (c i : ℝ) • α i
    let vB : EuclideanSpace ℝ (Fin 157) := ∑ j ∈ B, (c j : ℝ) • α j
    have hur : u r = vA + vB := by
      rw [hc, ← sum_union hABd, hAB]
    have hvAB : inner ℝ vA vB = 0 := by
      simp only [vA, vB]
      rw [sum_inner]
      apply sum_eq_zero; intro i hi
      rw [inner_sum]
      apply sum_eq_zero; intro j hj
      rw [inner_smul_left, inner_smul_right, hABo i hi j hj]; simp
    have hvA_Λ : vA ∈ Λ := Λ.sum_mem fun i _ => by
      have hiΛ : α i ∈ Λ := ((hmemΦ _).mp (hΦpos_sub (hΔ_sub (e i).2))).1
      rw [Int.cast_smul_eq_zsmul ℝ (c i) (α i)]
      exact Λ.zsmul_mem hiΛ (c i)
    have hvB_Λ : vB ∈ Λ := Λ.sum_mem fun j _ => by
      have hjΛ : α j ∈ Λ := ((hmemΦ _).mp (hΦpos_sub (hΔ_sub (e j).2))).1
      rw [Int.cast_smul_eq_zsmul ℝ (c j) (α j)]
      exact Λ.zsmul_mem hjΛ (c j)
    obtain ⟨zA, hzA⟩ := hΛ_even vA hvA_Λ
    obtain ⟨zB, hzB⟩ := hΛ_even vB hvB_Λ
    have hsum2 : inner ℝ vA vA + inner ℝ vB vB = 2 := by
      have h2 := hdiag r hr
      have hcomm : inner ℝ vB vA = inner ℝ vA vB := real_inner_comm vA vB
      rw [hur, inner_add_left, inner_add_right, inner_add_right, hcomm, hvAB] at h2
      linarith
    have hzA_nn : 0 ≤ zA := by
      have : (0 : ℝ) ≤ (2 * zA : ℝ) := hzA ▸ real_inner_self_nonneg
      have : (0 : ℝ) ≤ (zA : ℝ) := by linarith
      exact_mod_cast this
    have hzB_nn : 0 ≤ zB := by
      have : (0 : ℝ) ≤ (2 * zB : ℝ) := hzB ▸ real_inner_self_nonneg
      have : (0 : ℝ) ≤ (zB : ℝ) := by linarith
      exact_mod_cast this
    have hzsum : zA + zB = 1 := by
      have : (2 * (zA + zB) : ℝ) = 2 := by linarith
      have : ((zA + zB : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact_mod_cast this
    have h0 : zA = 0 ∨ zB = 0 := by omega
    rcases h0 with hA0 | hB0
    · right
      have hvA0 : vA = 0 := inner_self_eq_zero.mp (by rw [hzA, hA0]; norm_num)
      intro i hi
      rw [hur, hvA0, zero_add]
      simp only [vB, sum_inner, inner_smul_left, conj_trivial]
      exact sum_eq_zero fun j hj => by rw [real_inner_comm, hABo i hi j hj, mul_zero]
    · left
      have hvB0 : vB = 0 := inner_self_eq_zero.mp (by rw [hzB, hB0]; norm_num)
      intro j hj
      rw [hur, hvB0, add_zero]
      simp only [vA, sum_inner, inner_smul_left, conj_trivial]
      exact sum_eq_zero fun i hi => by rw [hABo i hi j hj, mul_zero]
  let RA := R.filter (fun r => ∀ j ∈ B, inner ℝ (u r) (α j) = 0)
  let RB := R.filter (fun r => ¬ ∀ j ∈ B, inner ℝ (u r) (α j) = 0)
  have hR_union : RA ∪ RB = R := by ext x; simp only [RA, RB, mem_union, mem_filter]; tauto
  have hR_disj : Disjoint RA RB := disjoint_left.mpr fun x h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hRB_orthA : ∀ b ∈ RB, ∀ i ∈ A, inner ℝ (u b) (α i) = 0 := fun b hb =>
    (hsplit_r b (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2
  have hR_orth : ∀ a ∈ RA, ∀ b ∈ RB, inner ℝ (u a) (u b) = 0 := by
    intro a ha b hb
    obtain ⟨cb, hcb⟩ := hα_Z b (mem_filter.mp hb).1
    rw [hcb, inner_sum]
    have hterm : ∀ i : Fin k, inner ℝ (u a) ((cb i : ℝ) • α i) = 0 := by
      intro i
      rw [inner_smul_right]
      have hiAB : i ∈ A ∪ B := hAB.symm ▸ mem_univ i
      rcases mem_union.mp hiAB with hiA | hiB
      · have hzero_b : ∀ x ∈ A, inner ℝ (u b) (α x) = 0 := hRB_orthA b hb
        have hvA0 : (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
          apply (inner_self_eq_zero (𝕜 := ℝ)).mp
          have h1 : inner ℝ (u b) (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
            rw [inner_sum]
            exact sum_eq_zero fun x hx => by rw [inner_smul_right, hzero_b x hx, mul_zero]
          have h2 : inner ℝ (∑ y ∈ B, (cb y : ℝ) • α y) (∑ x ∈ A, (cb x : ℝ) • α x) = 0 := by
            rw [sum_inner]; apply sum_eq_zero; intro y hy
            rw [inner_sum]; apply sum_eq_zero; intro x hx
            rw [inner_smul_left, inner_smul_right, real_inner_comm, hABo x hx y hy]; simp
          have hub : u b = (∑ x ∈ A, (cb x : ℝ) • α x) + ∑ y ∈ B, (cb y : ℝ) • α y := by
            rw [hcb, ← sum_union hABd, hAB]
          rw [hub, inner_add_left, h2, add_zero] at h1
          exact h1
        have hcb_i0 : (cb i : ℝ) = 0 := by
          have hlin := (Fintype.linearIndependent_iff.mp hα_ind)
            (fun x => if x ∈ A then (cb x : ℝ) else 0) (by
              have : ∑ x : Fin k, (if x ∈ A then (cb x : ℝ) else 0) • α x =
                  ∑ x ∈ A, (cb x : ℝ) • α x := by
                simp_rw [ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter]
                rfl
              rw [this, hvA0])
          simpa [hiA] using hlin i
        rw [hcb_i0, zero_mul]
      · rw [(mem_filter.mp ha).2 i hiB, mul_zero]
    exact sum_eq_zero fun i _ => hterm i
  have hRA_ne : RA.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨i0, hi0⟩ := hAne
    have horth_all : ∀ r ∈ R, inner ℝ (u r) (α i0) = 0 := fun r hr => by
      have hrRB : r ∈ RB := by
        have := hR_union ▸ hr
        rcases mem_union.mp this with h | h
        · rw [hemp] at h; exact absurd h (notMem_empty _)
        · exact h
      exact hRB_orthA r hrRB i0 hi0
    have horthW : ∀ w ∈ W, inner ℝ w (α i0) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨r, hr, rfl⟩; exact horth_all r hr
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h0 : inner ℝ (α i0) (α i0) = 0 :=
      horthW (α i0) (hΦW (e i0).1 (hΦpos_sub (hΔ_sub (e i0).2)))
    have h2 : inner ℝ (α i0) (α i0) = 2 := ((hmemΦ (e i0).1).mp (hΦpos_sub (hΔ_sub (e i0).2))).2
    linarith
  have hRB_ne : RB.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨j0, hj0⟩ := hBne
    have horth_all : ∀ r ∈ R, inner ℝ (u r) (α j0) = 0 := fun r hr => by
      have hrRA : r ∈ RA := by
        have := hR_union ▸ hr
        rcases mem_union.mp this with h | h
        · exact h
        · rw [hemp] at h; exact absurd h (notMem_empty _)
      exact (mem_filter.mp hrRA).2 j0 hj0
    have horthW : ∀ w ∈ W, inner ℝ w (α j0) = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨r, hr, rfl⟩; exact horth_all r hr
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    have h0 : inner ℝ (α j0) (α j0) = 0 :=
      horthW (α j0) (hΦW (e j0).1 (hΦpos_sub (hΔ_sub (e j0).2)))
    have h2 : inner ℝ (α j0) (α j0) = 2 := ((hmemΦ (e j0).1).mp (hΦpos_sub (hΔ_sub (e j0).2))).2
    linarith
  exact hconn RA RB hR_union hR_disj hR_orth hRA_ne hRB_ne


end Seed135Frame

-- Seed135Component

namespace Seed135Frame
open Finset
open scoped Classical

/-- Each nonempty connected component has a simple edge model on at most
one more vertex than its rank, even for components of rank below eleven. -/
lemma component_edges
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157)) (v : EuclideanSpace ℝ (Fin 157)) (R : Finset (Fin 157))
    (hne : R.Nonempty)
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (hdeg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card)
    (hint : ∀ x, ∀ r ∈ R, ∃ k : ℤ, inner ℝ (u x) (u r) = k)
    (hv : ∀ r ∈ R, inner ℝ v (u r) = 2)
    (hvv : inner ℝ v v = 22)
    (hs : ∑ x, u x = (13:ℝ) • v)
    (ht : ∀ y ∈ Submodule.span ℝ (u '' (R : Set (Fin 157))),
      ∑ x, inner ℝ y (u x) * inner ℝ y (u x) =
      12 * inner ℝ y y + inner ℝ y v * inner ℝ y v)
    (hoff : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1)
    (hconn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
      (∀ a ∈ A, ∀ b ∈ B, inner ℝ (u a) (u b) = 0) → A.Nonempty → B.Nonempty → False)
    (hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
      (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4) :
    ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) + 1)
      (a b : {r // r ∈ R} → Fin m),
      (∀ r, a r ≠ b r) ∧
      (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
      (∀ i : Fin m, ∃ r, i = a r ∨ i = b r) ∧
      (∀ r s : {r // r ∈ R},
        inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) := by
  obtain ⟨α,ma,lat,diag,off,li,gen,conn⟩ := exists_integral_basis R u hd hoff hconn
  let W := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let k := Module.finrank ℝ W
  have pos : 1 ≤ k := by
    by_contra! bad
    have : IsEmpty (Fin k) := ⟨fun i => (Nat.not_lt_zero i.val) (by simpa [show k = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)] using i.isLt)⟩
    obtain ⟨r,hr⟩ := hne
    obtain ⟨c,hc⟩ := gen r hr
    have z : u r = 0 := hc.trans (Finset.sum_of_isEmpty _)
    simpa [z] using hd r hr
  rcases tree_classification_ADE pos α diag off li conn with ⟨m,hm,β,hβ⟩|⟨lo,hi,e,hc⟩
  · obtain ⟨d,hdm,t⟩ := component_transfer R u hd hoff hdeg hcommon4 α gen β hβ
    exact ⟨d, hdm.trans hm, t⟩
  · have span : Submodule.span ℝ (Set.range (α ∘ e)) = W := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact ma i
      · apply Submodule.span_le.mpr
        rintro _ ⟨r,hr,rfl⟩
        obtain ⟨c,hc'⟩ := gen r hr
        rw [hc']
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
    exact (no_exceptional u v R hne hd hdeg hint hv hvv hs ht (α ∘ e)
      (li.comp e e.injective) (fun i => lat (e i)) span (by omega) hc).elim

end Seed135Frame

-- Seed135CutModel

/- Componentwise version of Seed135Graph.connected_model, adapted from
   Left to Solve PR 101570. The closure hypothesis keeps every neighbor
   of each degree-eleven point inside the component. -/
namespace Seed135Frame
open Finset
open scoped Classical

theorem cut_model
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    (closed : ∀ r ∈ R, ∀ s : Fin 157, (S.filter (s ∈ ·)).card = 11 →
      inner ℝ (u r) (u s) = 1 → s ∈ R)
    (hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False) :
      ∃ (m : ℕ) (_ : m ≤ Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) + 1) (a b : {r // r ∈ R} → Fin m) (G : SimpleGraph (Fin m)),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
        (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
        G.Connected := by
    classical
    have hR_diag : ∀ r ∈ R, inner ℝ (u r) (u r) = 2 := fun r hr => by
      rw [hdiag r, roots r hr]; norm_num
    have hR_off : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 ∨ inner ℝ (u r) (u s) = 1 := by
      intro r _ s _ hrs
      rw [hoff r s hrs]; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl

    have hle : Submodule.span ℝ (u '' (R : Set (Fin 157))) ≤ V :=
      Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
    have hint : ∀ x, ∀ r ∈ R, ∃ k : ℤ, inner ℝ (u x) (u r) = k := by
      intro x r hr
      by_cases e : x = r
      · subst x; exact ⟨2, by simpa using hR_diag r hr⟩
      rw [hoff _ _ e]
      split
      · exact ⟨1,by norm_num⟩
      · exact ⟨0,by norm_num⟩
    have hv : ∀ r ∈ R, inner ℝ v0 (u r) = 2 := fun r hr => by
      rw [hv0_u,roots r hr]; norm_num
    have deg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card := by
      intro r hr
      refine (root_deg_ge_8 S hcard hsize hmeet hdeg12 (roots r hr)).trans (card_le_card ?_)
      intro s hs
      obtain ⟨hs11,hsr,hno⟩ := (mem_filter.mp hs).2
      have h1 : inner ℝ (u r) (u s) = 1 := by rw [hoff r s hsr.symm, if_pos hno]
      exact mem_filter.mpr ⟨closed r hr s hs11 h1,h1⟩
    have hcommon4 : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → inner ℝ (u r) (u s) = 0 →
        (R.filter (fun t => inner ℝ (u r) (u t) = 1 ∧ inner ℝ (u s) (u t) = 1)).card ≤ 4 := by
      intro r hr s hs _ h0
      refine le_trans (card_le_card ?_) (card_common_holes_roots S V u v0 huV hdiag hoff hv0_u
        htight r s (roots r hr) (roots s hs) h0)
      intro t ht
      obtain ⟨mt,ht'⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,roots t mt⟩,ht'⟩
    obtain ⟨m0, hm0_le, a, b, hab, hdist, hactive, hgram⟩ :=
      component_edges u v0 R hRne hR_diag deg hint hv hvv hsum
        (fun y hy => htight y (hle hy) y (hle hy)) hR_off hR_conn hcommon4
    let G : SimpleGraph (Fin m0) :=
      { Adj := fun x y => ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)
        symm := ⟨fun x y ⟨r, h⟩ => ⟨r, h.symm⟩⟩
        loopless := ⟨fun x ⟨r, h⟩ => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab r (h1.trans h2.symm)⟩ }
    have hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x) :=
      fun _ _ => Iff.rfl
    have hG_conn : G.Connected := edge_model_connected R hRne u hR_conn a b hactive hgram G hG
    exact ⟨m0, hm0_le, a, b, G, hab, hdist, hactive, hgram, hG, hG_conn⟩

end Seed135Frame

-- Seed135RankGram

namespace Seed135Frame
open Finset

/-- Unsigned incidence of the graph on the model coordinates. -/
def edge_sum {m : ℕ} (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m) :
    ({r // r ∈ R} → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun c i := ∑ r, if i = a r ∨ i = b r then c r else 0
  map_add' := by
    intro c d
    ext i
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    split <;> simp
  map_smul' := by
    intro t c
    ext i
    simp [mul_sum, mul_ite]

lemma rank_gram {m : ℕ}
    (R : Finset (Fin 157)) (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (a b : {r // r ∈ R} → Fin m)
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) =
      Module.finrank ℝ (LinearMap.range (edge_sum R a b)) := by
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  have span : Submodule.span ℝ (u '' (R : Set (Fin 157))) = LinearMap.range T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      let r : {r // r ∈ R} := ⟨x, hx⟩
      refine ⟨fun i => if i = r then 1 else 0, ?_⟩
      simp [T, ite_smul, r]
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun r _ =>
        Submodule.smul_mem _ (c r) (Submodule.subset_span ⟨r.val, r.property, rfl⟩)
  have ker : LinearMap.ker T = LinearMap.ker (edge_sum R a b) := by
    ext c
    have h : inner ℝ (T c) (T c) = (edge_sum R a b c) ⬝ᵥ (edge_sum R a b c) :=
      edge_model_gram_eq R u a b hgram c c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← inner_self_eq_zero (𝕜 := ℝ), h,
      dotProduct_self_eq_zero]
  rw [span]
  have dim := T.finrank_range_add_finrank_ker
  rw [ker] at dim
  exact Nat.add_right_cancel (dim.trans (edge_sum R a b).finrank_range_add_finrank_ker.symm)

end Seed135Frame

-- Seed135WalkInt

/- Integer-coefficient adaptation of walk_alt_in_range_S in Seed135Graph,
   from https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/Erdos723.erdos_723.variants.eq_12.R1.H1.R1.H1.R1.H1.R3.lean -/

namespace Seed135Frame
open Finset

lemma walk_edge_int {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (_hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    {x y : Fin m0} (w : G.Walk x y) :
    ∃ c : {r // r ∈ R} → ℤ, ∀ t : Fin m0,
      edge_sum R a b (fun r => (c r : ℝ)) t =
        (if t = x then (1 : ℝ) else 0) - ((-1 : ℝ) ^ w.length) * (if t = y then (1 : ℝ) else 0) := by
  induction w with
  | nil =>
    refine ⟨fun _ => 0, fun t => ?_⟩
    simp [edge_sum]
  | @cons u v z hadj w' ih =>
    obtain ⟨r0, hr0⟩ := (hG u v).mp hadj
    obtain ⟨c, hc⟩ := ih
    let d : {r // r ∈ R} → ℤ := fun r => if r = r0 then 1 else 0
    refine ⟨d - c, fun t => ?_⟩
    have step : edge_sum R a b (fun r => (d r : ℝ)) t =
        (if t = u then (1 : ℝ) else 0) + (if t = v then (1 : ℝ) else 0) := by
      change (∑ r, if t = a r ∨ t = b r then (d r : ℝ) else 0) = _
      rw [sum_eq_single r0]
      · have adj : (t = a r0 ∨ t = b r0) ↔ (t = u ∨ t = v) := by
          rcases hr0 with ⟨h, k⟩ | ⟨h, k⟩ <;> simp [h, k, or_comm]
        simp only [adj, d, if_true, Int.cast_one]
        by_cases hu : t = u
        · simp [hu, hadj.ne]
        · simp [hu]
      · intro r _ h
        simp [d, h]
      · simp
    have cast : (fun r => ((d - c) r : ℝ)) = (fun r => (d r : ℝ)) - fun r => (c r : ℝ) := by
      ext r
      simp
    rw [cast, map_sub, Pi.sub_apply, step, hc, SimpleGraph.Walk.length_cons, pow_succ]
    ring

end Seed135Frame

-- Seed135BasisDet

namespace Seed135Frame
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Difference basis: the Gram is the identity plus a rank-one update. -/
lemma cut_A_det (M : Matrix ι ι ℝ)
    (h : ∀ i j, M i j = (if i = j then 1 else 0) + 1) :
    M.det = (Fintype.card ι : ℝ) + 1 := by
  have he : M = 1 + replicateCol Unit (fun _ : ι => (1 : ℝ)) *
      replicateRow Unit (fun _ : ι => (1 : ℝ)) := by
    ext i j
    simp [h, Matrix.one_apply, Matrix.mul_apply]
  rw [he, det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, add_comm]

/-- Adjoining the doubled last axis: the Schur complement of its squared
    norm is the identity, since the cross terms cancel the rank-one update. -/
lemma cut_D_det (M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ)
    (h : ∀ i j, M (.inl i) (.inl j) = (if i = j then 1 else 0) + 1)
    (hr : ∀ i, M (.inl i) (.inr ()) = -2)
    (hc : ∀ i, M (.inr ()) (.inl i) = -2)
    (hd : M (.inr ()) (.inr ()) = 4) : M.det = 4 := by
  let A : Matrix ι ι ℝ := M.submatrix Sum.inl Sum.inl
  let B : Matrix ι Unit ℝ := Matrix.of fun _ _ => -2
  let C : Matrix Unit ι ℝ := Matrix.of fun _ _ => -2
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 4
  let F : Matrix Unit Unit ℝ := Matrix.of fun _ _ => 1/4
  have he : M = fromBlocks A B C D := by
    ext (i|i) (j|j) <;> simp [A, B, C, D, hr, hc, hd]
  let : Invertible D := {
    invOf := F
    invOf_mul_self := by ext i j; norm_num [D, F, Matrix.mul_apply, Matrix.one_apply]
    mul_invOf_self := by ext i j; norm_num [D, F, Matrix.mul_apply, Matrix.one_apply] }
  have hs : A - B * ⅟D * C = 1 := by
    change A - B * F * C = 1
    ext i j
    norm_num [A, B, C, F, Matrix.mul_apply, Matrix.one_apply, h]
  rw [he, det_fromBlocks₂₂, hs, det_one, mul_one, det_unique]
  rfl

end Seed135Frame

-- Seed135Axes
/- Order 12 at deficiency 22. Adapted from Seed136Axes. The residual
   inequality is an explicit premise, to be discharged from the profile
   bounds. The remaining assumptions agree with the frame interface. -/
namespace Seed135Frame
open Finset

theorem axis_error
    (S : Finset (Finset (Fin 157))) (_hcard : S.card = 135)
    (_hsize : ∀ b ∈ S, b.card = 13)
    (_hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (_hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (_hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (_htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376) :
    ∃ y : Fin m0 → ℝ, 153 * (∑ i, (y i*y i - 2*y i + 1)) ≤ 153*(m0:ℝ)-2990 ∧
      ∀ s : Fin m0 → ℝ, (∀ r, s (a r) + s (b r) = 0) → ∑ i, s i * y i = 0 := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let T : ({r // r ∈ R} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 157) :=
    { toFun := fun c => ∑ r, c r • u r.val
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  let W := LinearMap.range T
  let p := W.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  obtain ⟨c,hc⟩ := (show ∃ c, T c = p from hp)
  change ∑ r, c r • u r.val = p at hc
  have hpV : p ∈ V := by
    rw [← hc]
    exact V.sum_mem fun r _ => V.smul_mem _ (huV _)
  have perp := (Submodule.mem_orthogonal' W _).mp (W.sub_starProjection_mem_orthogonal v0)
  have po : inner ℝ (v0-p) p = 0 := perp p hp
  have proj : inner ℝ (v0-p) v0 = inner ℝ (v0-p) (v0-p) := by
    rw [inner_sub_right, po, sub_zero]
  have ort (x : Fin 157) (hx : (S.filter (x ∈ ·)).card = 11) :
      inner ℝ (v0-p) (u x) = 0 := by
    apply perp
    let r : {r // r ∈ R} := ⟨x, mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    refine ⟨fun i => if i = r then 1 else 0, ?_⟩
    simp [T, ite_smul, r]
  have bound := res _ (V.sub_mem hv hpV) proj ort
  let y : Fin m0 → ℝ := fun i => ∑ r, if i = a r ∨ i = b r then c r else 0
  have norm : inner ℝ p p = ∑ i, y i * y i := by
    rw [← hc]
    exact edge_model_gram_eq R u a b hgram c c
  have mass : ∑ i, y i = inner ℝ v0 p := by
    unfold y
    rw [sum_comm, ← hc, inner_sum]
    apply sum_congr rfl
    intro r _
    have hr := (mem_filter.mp r.property).2
    rw [inner_smul_right, hv0_u, hr]
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    rw [← sum_filter, he, sum_pair (hab r)]
    norm_num
    ring
  refine ⟨y, ?_, ?_⟩
  · rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← norm, mass, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inner_sub_left] at po
    rw [← proj, inner_sub_left, hv2, real_inner_comm v0 p] at bound
    linarith
  · intro s hs
    unfold y
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have he : (univ.filter fun i => i = a r ∨ i = b r) = {a r,b r} := by ext; simp
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, he, sum_pair (hab r), ← add_mul, hs, zero_mul]

theorem axes_lower
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376) : 20 ≤ m0 := by
  obtain ⟨y,h,_⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2 res
  have err : 0 ≤ ∑ i, (y i*y i - 2*y i + 1) :=
    sum_nonneg fun i _ => by nlinarith [sq_nonneg (y i - 1)]
  by_contra! small
  have : (m0 : ℝ) ≤ 19 := by exact_mod_cast (show m0 ≤ 19 by omega)
  linarith

theorem split_sizes
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hsum_all : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    {m0 : ℕ}
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (res : ∀ w ∈ V, inner ℝ w v0 = inner ℝ w w →
      (∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0) →
      153 * inner ℝ w w ≤ 376)
    (hm : m0 = 20 ∨ m0 = 21 ∨ m0 = 22)
    (A0 B0 : Finset (Fin m0))
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0)) :
    (A0.card + B0.card = 20 ∧ 9 ≤ A0.card ∧ A0.card ≤ 11) ∨
    (A0.card + B0.card = 21 ∧ 8 ≤ A0.card ∧ A0.card ≤ 13) ∨
    (A0.card + B0.card = 22 ∧ 8 ≤ A0.card ∧ A0.card ≤ 14) := by
  classical
  obtain ⟨y,h,orth⟩ := axis_error S hcard hsize hmeet hno12 V u v0 huV hdiag hsum_all hv0_u htight a b hab hgram hv hv2 res
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  have hpq_sum : A0.card + B0.card = m0 := by
    have hc := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, card_univ, Fintype.card_fin] at hc; omega
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi; simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  have hz := orth sgn hsgn_edge
  have test (t : ℝ) : 0 ≤ (∑ i, (y i*y i - 2*y i + 1)) -
      2*t*((p-q : ℤ):ℝ) + (m0:ℝ)*t^2 := by
    have nn : 0 ≤ ∑ i, ((y i*y i - 2*y i + 1) + 2*t*(sgn i*y i) -
        2*t*sgn i + t^2) := by
      apply sum_nonneg
      intro i _
      nlinarith [sq_nonneg (y i - 1 + t*sgn i),
        congrArg (fun x : ℝ => t^2*x) (hsgn_sq i)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, hz,
        ← mul_sum, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at nn
    linarith
  rcases hm with hm|hm|hm
  · have both : (-4:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 4 := by
      have hmR : (m0:ℝ) = 20 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/5)
      have r := test (1/5)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -4 < p-q ∧ p-q < 4 := by exact_mod_cast both
    unfold p q at this
    omega
  · have both : (-7:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 7 := by
      have hmR : (m0:ℝ) = 21 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-1/3)
      have r := test (1/3)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -7 < p-q ∧ p-q < 7 := by exact_mod_cast both
    unfold p q at this
    omega

  · have both : (-8:ℝ) < ((p-q : ℤ):ℝ) ∧ ((p-q : ℤ):ℝ) < 8 := by
      have hmR : (m0:ℝ) = 22 := by exact_mod_cast hm
      rw [hmR] at h
      have l := test (-4/11)
      have r := test (4/11)
      rw [hmR] at l r
      norm_num at l r h ⊢
      constructor <;> linarith
    have : -8 < p-q ∧ p-q < 8 := by exact_mod_cast both
    unfold p q at this
    omega

end Seed135Frame

-- Seed135Upper
/- Upper bound adapted from R3 PR 101570, using dimension 22. -/
namespace Seed135Frame
open Finset
open scoped BigOperators
lemma bipartite_partition_of_no_odd_walk {m0 : ℕ}
    (G : SimpleGraph (Fin m0)) (hG_conn : G.Connected) (i0 : Fin m0)
    (hno_odd : ∀ (v : Fin m0) (w : G.Walk v v), ¬ Odd w.length) :
    ∃ A0 B0 : Finset (Fin m0),
      i0 ∈ A0 ∧ A0 ∪ B0 = univ ∧ Disjoint A0 B0 ∧
      (∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0)) ∧
      (∀ (x : Fin m0) (w : G.Walk x i0),
        (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) := by
  classical
  let A0 : Finset (Fin m0) := univ.filter (fun v => ∃ w : G.Walk i0 v, Even w.length)
  let B0 : Finset (Fin m0) := univ.filter (fun v => ¬ ∃ w : G.Walk i0 v, Even w.length)
  have hi0 : i0 ∈ A0 := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Walk.nil, by simp⟩
  have hunion : A0 ∪ B0 = univ := by
    ext v; simp only [A0, B0, mem_union, mem_filter, mem_univ, true_and]; tauto
  have hdisj : Disjoint A0 B0 :=
    disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hadj_bip : ∀ x y : Fin m0, G.Adj x y → (x ∈ A0 ∧ y ∈ B0) ∨ (x ∈ B0 ∧ y ∈ A0) := by
    intro x y hxy
    by_cases hx : x ∈ A0
    · left
      refine ⟨hx, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      rintro ⟨wy, hwy⟩
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      let wloop : G.Walk i0 i0 := (wx.concat hxy).append wy.reverse
      have hlen : wloop.length = wx.length + 1 + wy.length := by
        simp [wloop, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
          SimpleGraph.Walk.length_reverse]
      have hodd : Odd wloop.length := by
        rcases hwx with ⟨a, ha⟩; rcases hwy with ⟨b, hb⟩
        exact ⟨a + b, by omega⟩
      exact hno_odd i0 wloop hodd
    · right
      have hxB : x ∈ B0 := mem_filter.mpr ⟨mem_univ _, fun h => hx (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
      refine ⟨hxB, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      obtain ⟨wx⟩ := hG_conn i0 x
      have hwx_odd : Odd wx.length := by
        rcases Nat.even_or_odd wx.length with hev | hod
        · exact absurd ⟨wx, hev⟩ (mem_filter.mp hxB).2
        · exact hod
      refine ⟨wx.concat hxy, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      rcases hwx_odd with ⟨a, ha⟩
      exact ⟨a + 1, by omega⟩
  have hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1 := by
    intro x w
    by_cases hx : x ∈ A0
    · rw [if_pos hx]
      obtain ⟨wx, hwx⟩ := (mem_filter.mp hx).2
      have hloop := hno_odd i0 (wx.append w)
      rw [SimpleGraph.Walk.length_append] at hloop
      have hev : Even w.length := by
        rcases Nat.even_or_odd w.length with h | h
        · exact h
        · exfalso
          rcases hwx with ⟨a, ha⟩; rcases h with ⟨b, hb⟩
          exact hloop ⟨a + b, by omega⟩
      exact hev.neg_one_pow
    · rw [if_neg hx]
      have hnot : ¬ Even w.length := fun hev =>
        hx (mem_filter.mpr ⟨mem_univ _, w.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hev⟩)
      have hod : Odd w.length := (Nat.even_or_odd w.length).resolve_left hnot
      exact hod.neg_one_pow
  exact ⟨A0, B0, hi0, hunion, hdisj, hadj_bip, hwalk_sgn⟩

lemma bipartite_hyperplane_in_range_S {m0 : ℕ}
    (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0) (hab : ∀ r, a r ≠ b r)
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 : Finset (Fin m0)) (i0 : Fin m0) (_hi0 : i0 ∈ A0)
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1)
    (z : Fin m0 → ℝ)
    (hz : ∑ i : Fin m0, z i * (if i ∈ A0 then (1 : ℝ) else -1) = 0) :
    ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) = z t := by
  classical
  have hex : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = i then (1 : ℝ) else 0) -
          (if i ∈ A0 then (1 : ℝ) else -1) * (if t = i0 then (1 : ℝ) else 0) := by
    intro i
    obtain ⟨w⟩ := hG_conn i i0
    obtain ⟨c, hc⟩ := walk_alt_in_range_S R a b hab G hG w
    refine ⟨c, fun t => ?_⟩
    rw [hc t, hwalk_sgn i w]
  choose c_i hc_i using hex
  refine ⟨fun r => ∑ i : Fin m0, z i * c_i i r, fun t => ?_⟩
  have h1 : ∀ r : {r // r ∈ R},
      (if t = a r ∨ t = b r then ∑ i : Fin m0, z i * c_i i r else 0) =
      ∑ i : Fin m0, z i * (if t = a r ∨ t = b r then c_i i r else 0) := fun r => by
    split_ifs
    · rfl
    · simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ i : Fin m0,
      (∑ r : {r // r ∈ R}, z i * (if t = a r ∨ t = b r then c_i i r else 0)) =
      (if i = t then z t else 0) -
        (z i * (if i ∈ A0 then (1 : ℝ) else -1)) * (if t = i0 then (1 : ℝ) else 0) := fun i => by
    rw [← mul_sum, hc_i i t]
    by_cases hit : i = t
    · subst hit; rw [if_pos rfl, if_pos rfl]; ring
    · rw [if_neg hit, if_neg (Ne.symm hit)]; ring
  simp_rw [h2, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← sum_mul, hz, zero_mul, sub_zero]

lemma bipartite_contradiction_23
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 22)
    {m0 : ℕ} (hm0 : m0 = 23)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (A0 B0 : Finset (Fin m0)) (i0 : Fin m0) (hi0 : i0 ∈ A0)
    (hunion : A0 ∪ B0 = univ) (hdisj : Disjoint A0 B0)
    (hbip : ∀ r, (a r ∈ A0 ∧ b r ∈ B0) ∨ (a r ∈ B0 ∧ b r ∈ A0))
    (hwalk_sgn : ∀ (x : Fin m0) (w : G.Walk x i0),
      (-1 : ℝ) ^ w.length = if x ∈ A0 then (1 : ℝ) else -1) : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin 157)) := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  have hW_le_V : W ≤ V := Submodule.span_le.mpr (by rintro _ ⟨x, _, rfl⟩; exact huV x)
  let sgn : Fin m0 → ℝ := fun i => if i ∈ A0 then 1 else -1
  have hsgn_sq : ∀ i : Fin m0, sgn i * sgn i = 1 := fun i => by simp only [sgn]; split_ifs <;> norm_num
  have hsgn_edge : ∀ r : {r // r ∈ R}, sgn (a r) + sgn (b r) = 0 := fun r => by
    rcases hbip r with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hnb : b r ∉ A0 := fun h => disjoint_left.mp hdisj h hb
      simp [sgn, ha, hnb]
    · have hna : a r ∉ A0 := fun h => disjoint_left.mp hdisj h ha
      simp [sgn, hna, hb]
  -- Build 22 linearly independent vectors in W corresponding to e_j - sgn j • e_i0 (j ≠ i0)!
  have hex_j : ∀ j : {j : Fin m0 // j ≠ i0}, ∃ c : {r // r ∈ R} → ℝ, ∀ t : Fin m0,
      (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        (if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0) := by
    intro j
    apply bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn
    change ∑ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t = 0
    have h1 : ∀ t : Fin m0,
        ((if t = j.1 then (1 : ℝ) else 0) - sgn j.1 * (if t = i0 then (1 : ℝ) else 0)) * sgn t =
        (if t = j.1 then sgn j.1 else 0) - (if t = i0 then sgn j.1 * sgn i0 else 0) := fun t => by
      by_cases h1 : t = j.1 <;> by_cases h2 : t = i0
      · exact absurd (h1.symm.trans h2) j.2
      · subst h1; simp [h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    simp_rw [h1, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp [sgn, hi0]
  choose cj hcj using hex_j
  let wj : {j : Fin m0 // j ≠ i0} → EuclideanSpace ℝ (Fin 157) := fun j =>
    ∑ r : {r // r ∈ R}, cj j r • u r.1
  have hwj_W : ∀ j, wj j ∈ W := fun j =>
    W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hwj_ind : LinearIndependent ℝ (fun j : {j : Fin m0 // j ≠ i0} => (⟨wj j, hwj_W j⟩ : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j0
    have hval : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) = 0 := by
      have := congrArg Subtype.val hg; simpa using this
    have hcomb : (∑ j : {j : Fin m0 // j ≠ i0}, g j • wj j) =
        ∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1 := by
      simp only [wj, smul_sum, smul_smul]
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by rw [Finset.sum_smul]
    have h0 : inner ℝ (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1)
        (∑ r : {r // r ∈ R}, (∑ j : {j : Fin m0 // j ≠ i0}, g j * cj j r) • u r.1) = 0 := by
      rw [← hcomb, hval, inner_zero_left]
    rw [edge_model_gram_eq R u a b hgram] at h0
    have hsq_nn : ∀ t ∈ (univ : Finset (Fin m0)), (0 : ℝ) ≤
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then ∑ j, g j * cj j r else 0) *
        (∑ s : {s // s ∈ R}, if t = a s ∨ t = b s then ∑ j, g j * cj j s else 0) :=
      fun _ _ => mul_self_nonneg _
    have ht0 := (sum_eq_zero_iff_of_nonneg hsq_nn).mp h0 j0.1 (mem_univ _)
    have hzero : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) = 0 :=
      mul_self_eq_zero.mp ht0
    have heval : (∑ r : {r // r ∈ R}, if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
        g j0 := by
      have h1 : ∀ r : {r // r ∈ R},
          (if j0.1 = a r ∨ j0.1 = b r then ∑ j, g j * cj j r else 0) =
          ∑ j : {j : Fin m0 // j ≠ i0}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0) :=
        fun r => by split_ifs <;> simp
      simp_rw [h1]
      rw [sum_comm]
      have h2 : ∀ j : {j : Fin m0 // j ≠ i0},
          (∑ r : {r // r ∈ R}, g j * (if j0.1 = a r ∨ j0.1 = b r then cj j r else 0)) =
          if j = j0 then g j0 else 0 := fun j => by
        rw [← mul_sum, hcj j j0.1, if_neg j0.2, mul_zero, sub_zero]
        by_cases hjj : j = j0
        · subst hjj; simp
        · have hne : j0.1 ≠ j.1 := fun h => hjj (Subtype.ext h.symm)
          simp [hjj, hne]
      simp_rw [h2, sum_ite_eq', mem_univ, if_true]
    linarith
  have hW_eq_V : W = V := by
    have hcard_j : Fintype.card {j : Fin m0 // j ≠ i0} = 22 := by
      rw [Fintype.card_subtype]
      have heq : (univ.filter (fun j : Fin m0 => j ≠ i0)) = univ.erase i0 := by
        ext j; simp [mem_erase]
      rw [heq, card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
    have h22 : 22 ≤ Module.finrank ℝ W := by
      have := hwj_ind.fintype_card_le_finrank; omega
    have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := Submodule.finrank_mono hW_le_V
    exact Submodule.eq_of_le_of_finrank_eq hW_le_V (by omega)
  -- Project 1_23 onto H: z1 t = 1 - ((p - q) / 23) * sgn t
  let p : ℤ := (A0.card : ℤ)
  let q : ℤ := (B0.card : ℤ)
  have hsum_sgn : ∑ i : Fin m0, sgn i = ((p - q : ℤ) : ℝ) := by
    rw [← hunion, sum_union hdisj]
    have hA : ∑ i ∈ A0, sgn i = (A0.card : ℝ) := by
      have h1 : ∀ i ∈ A0, sgn i = 1 := fun i hi => by simp [sgn, hi]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ B0, sgn i = -(B0.card : ℝ) := by
      have h1 : ∀ i ∈ B0, sgn i = -1 := fun i hi => by
        have hna : i ∉ A0 := fun h => disjoint_left.mp hdisj h hi
        simp [sgn, hna]
      rw [sum_congr rfl h1, sum_const, nsmul_eq_mul]; ring
    rw [hA, hB]; simp only [p, q]; push_cast; ring
  let z1 : Fin m0 → ℝ := fun i => 1 - (((p - q : ℤ) : ℝ) / 23) * sgn i
  have hz1_orth : ∑ i : Fin m0, z1 i * sgn i = 0 := by
    have h1 : ∀ i : Fin m0, z1 i * sgn i = sgn i - ((p - q : ℤ) : ℝ) / 23 := fun i => by
      simp only [z1]
      calc (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i) * sgn i
          = sgn i - ((p - q : ℤ) : ℝ) / 23 * (sgn i * sgn i) := by ring
        _ = sgn i - ((p - q : ℤ) : ℝ) / 23 := by rw [hsgn_sq i, mul_one]
    simp_rw [h1, sum_sub_distrib, hsum_sgn, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  obtain ⟨c1, hc1⟩ := bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A0 i0 hi0 hwalk_sgn z1 hz1_orth
  let w1 : EuclideanSpace ℝ (Fin 157) := ∑ r : {r // r ∈ R}, c1 r • u r.1
  have hw1_W : w1 ∈ W := W.sum_mem fun r _ => W.smul_mem _ (Submodule.subset_span ⟨r.1, r.2, rfl⟩)
  have hw1_eq_v0 : w1 = v0 := by
    have hdiff_W : w1 - v0 ∈ W := W.sub_mem hw1_W (hW_eq_V.symm ▸ hv0V)
    have horth_r : ∀ r : {r // r ∈ R}, inner ℝ (w1 - v0) (u r.1) = 0 := by
      intro r
      rw [inner_sub_left]
      have hw1_r : inner ℝ w1 (u r.1) = 2 := by
        have hur : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by simp
        rw [hur]
        simp only [w1]
        rw [edge_model_gram_eq R u a b hgram]
        have hterm : ∀ i : Fin m0,
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) *
            (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if i = a r ∨ i = b r then z1 i else 0 := fun i => by
          rw [hc1 i]
          have h2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
              if i = a r ∨ i = b r then 1 else 0 := by
            have h3 : ∀ s : {s // s ∈ R},
                (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
                if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
              by_cases hsr : s = r
              · subst hsr; simp
              · simp [hsr]
            simp_rw [h3, sum_ite_eq', mem_univ, if_true]
          rw [h2]; split_ifs <;> ring
        simp_rw [hterm]
        rw [← sum_subset (subset_univ ({a r, b r} : Finset (Fin m0))) (fun i _ hi => by
          simp only [mem_insert, mem_singleton, not_or] at hi; simp [hi.1, hi.2]),
          sum_insert (by simp [hab r]), sum_singleton]
        simp only [or_true, true_or, ↓reduceIte, z1]
        have h0 := hsgn_edge r
        linear_combination -(((p - q : ℤ) : ℝ) / 23) * h0
      have hv0_r : inner ℝ v0 (u r.1) = 2 := by rw [hv0_u, (mem_filter.mp r.2).2]; norm_num
      linarith
    have horth_W : ∀ z ∈ W, inner ℝ (w1 - v0) z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨r, hr, rfl⟩; exact horth_r ⟨r, hr⟩
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (horth_W (w1 - v0) hdiff_W))
  -- Squared norms give 22 = 23 - (p - q)^2 / 23 => (p - q)^2 = 23, impossible in ℤ!
  have hnorm_w1 : inner ℝ w1 w1 = 23 - ((p - q : ℤ) : ℝ) ^ 2 / 23 := by
    simp only [w1]
    rw [edge_model_gram_eq R u a b hgram]
    have h1 : ∀ i : Fin m0,
        (∑ r : {r // r ∈ R}, if i = a r ∨ i = b r then c1 r else 0) *
        (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c1 s else 0) =
        1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 529 := fun i => by
      rw [hc1 i]
      simp only [z1]
      have hsq := hsgn_sq i
      calc (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i) * (1 - ((p - q : ℤ) : ℝ) / 23 * sgn i)
          = 1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i +
              ((p - q : ℤ) : ℝ) ^ 2 / 529 * (sgn i * sgn i) := by ring
        _ = 1 - (2 * ((p - q : ℤ) : ℝ) / 23) * sgn i + ((p - q : ℤ) : ℝ) ^ 2 / 529 := by
            rw [hsq, mul_one]
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum_sgn, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hm0]
    push_cast; ring
  rw [hw1_eq_v0, hv0_sq] at hnorm_w1
  have h23r : (((p - q) ^ 2 : ℤ) : ℝ) = ((23 : ℤ) : ℝ) := by
    push_cast at hnorm_w1 ⊢; linarith
  have h23z : (p - q) ^ 2 = 23 := by exact_mod_cast h23r
  rcases le_or_gt (p - q) 4 with hle4 | hgt4
  · rcases le_or_gt (p - q) (-5) with hle5 | hgt5
    · nlinarith
    · nlinarith
  · nlinarith

theorem axes_upper
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdimV : Module.finrank ℝ V = 22)
    (huV : ∀ x, u x ∈ V)
    (hv0V : v0 ∈ V)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_sq : inner ℝ v0 v0 = 22)
    {m0 : ℕ} (hm0 : m0 = 23)
    (a b : {r // r ∈ univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)} → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    : False := by
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  by_cases odd : ∃ (i : Fin m0) (w : G.Walk i i), Odd w.length
  · obtain ⟨w0, w_odd, hodd⟩ := odd
    -- Step 1: Every standard basis vector e_i is in range S_map, giving orthonormal f_i ∈ V!
    have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
        ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
          if t = i then (1 : ℝ) else 0 := by
      obtain ⟨c0, hc0⟩ := walk_alt_in_range_S R a b hab G hG w_odd
      have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ci, hci⟩ := walk_alt_in_range_S R a b hab G hG wi
      let s : ℝ := (-1 : ℝ) ^ wi.length
      refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
      have hsp : ∀ r : {r // r ∈ R},
          (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
          (if t = a r ∨ t = b r then ci r else 0) +
            (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
      simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
      simp only [s]
      ring
    choose c_e hc_e using hS_basis
    let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
      ∑ r : {r // r ∈ R}, c_e i r • u r.1
    have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
      V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
    have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      simp only [f]
      rw [edge_model_gram_eq R u a b hgram]
      have hterm : ∀ t : Fin m0,
          (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
          (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
          if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
        rw [hc_e i t, hc_e j t]
        by_cases hti : t = i
        · subst hti; split_ifs <;> norm_num
        · simp [hti]
      simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
    have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
      intro r
      have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
        simp
      have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
        simp only [f, ← sum_add_distrib]
        exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
      rw [hL, hR]
      apply edge_model_T_eq_of_S_eq R u a b hgram
      intro i
      have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if i = a r ∨ i = b r then 1 else 0 := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
            if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
          by_cases hsr : s = r
          · subst hsr; simp
          · simp [hsr]
        simp_rw [h1, sum_ite_eq', mem_univ, if_true]
      have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
        have h1 : ∀ s : {s // s ∈ R},
            (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
            (if i = a s ∨ i = b s then c_e (a r) s else 0) +
            (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
        simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
      rw [hsp1, hsp2]
      by_cases ha' : i = a r <;> by_cases hb' : i = b r
      · exact absurd (ha'.symm.trans hb') (hab r)
      · simp [ha', hab r]
      · simp [hb', (hab r).symm]
      · simp [ha', hb']
    -- Step 2: 13 ≤ m0 ≤ 22
    have hm0_le_22 : m0 ≤ 22 := by
      have hlin : LinearIndependent ℝ (fun i : Fin m0 => (⟨f i, hfV i⟩ : V)) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : inner ℝ (∑ i : Fin m0, g i • f i) (f j) = 0 := by
          have hval : (∑ i : Fin m0, g i • f i) = 0 := by
            have := congrArg Subtype.val hg
            simpa using this
          rw [hval, inner_zero_left]
        rw [sum_inner] at h0
        have hterm : ∀ i : Fin m0, inner ℝ (g i • f i) (f j) = if i = j then g j else 0 := fun i => by
          rw [inner_smul_left, conj_trivial, hf_orth i j]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij]
        simp_rw [hterm, sum_ite_eq', mem_univ, if_true] at h0
        exact h0
      have hle := hlin.fintype_card_le_finrank
      rw [Fintype.card_fin, hdimV] at hle
      exact hle
    omega
  · push Not at odd
    let i0 : Fin m0 := ⟨0, by omega⟩
    obtain ⟨A,B,hi,hu,hd,hcross,hs⟩ := bipartite_partition_of_no_odd_walk G hG_conn i0 odd
    apply bipartite_contradiction_23 S V u v0 hdimV huV hv0V hv0_u hv0_sq hm0 a b hab hgram
      G hG hG_conn A B i0 hi hu hd _ hs
    intro r
    exact hcross _ _ ((hG _ _).mpr ⟨r,Or.inl ⟨rfl,rfl⟩⟩)

end Seed135Frame

-- Seed135RankCut

/- Componentwise rank via the unsigned incidence map. The odd walk
   construction follows Seed135Odd, adapted from Left to Solve PR 101570. -/
namespace Seed135Frame
open Finset
variable {m0 : ℕ} (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m0)
    (hab : ∀ r, a r ≠ b r) (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
include hab hG hG_conn

lemma odd_full (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    LinearMap.range (edge_sum R a b) = ⊤ := by
  classical
  have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
      ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        if t = i then (1 : ℝ) else 0 := by
    obtain ⟨c0, hc0⟩ := walk_alt_in_range_S R a b hab G hG w_odd
    have hpow0 : (-1 : ℝ) ^ w_odd.length = -1 := hodd.neg_one_pow
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    obtain ⟨ci, hci⟩ := walk_alt_in_range_S R a b hab G hG wi
    let s : ℝ := (-1 : ℝ) ^ wi.length
    refine ⟨fun r => ci r + (s / 2) * c0 r, fun t => ?_⟩
    have hsp : ∀ r : {r // r ∈ R},
        (if t = a r ∨ t = b r then ci r + s / 2 * c0 r else 0) =
        (if t = a r ∨ t = b r then ci r else 0) +
          (s / 2) * (if t = a r ∨ t = b r then c0 r else 0) := fun r => by split_ifs <;> ring
    simp_rw [hsp, sum_add_distrib, ← mul_sum, hci t, hc0 t, hpow0]
    simp only [s]
    ring
  choose c_e hc_e using hS_basis
  apply LinearMap.range_eq_top.mpr
  intro y
  refine ⟨∑ i, y i • c_e i, ?_⟩
  rw [map_sum]
  ext t
  have h (i) : edge_sum R a b (c_e i) t = if t = i then 1 else 0 := hc_e i t
  simp [Finset.sum_apply, h, mul_ite]

lemma even_plane (A : Finset (Fin m0)) (p : Fin m0) (hp : p ∈ A)
    (walk : ∀ (x : Fin m0) (w : G.Walk x p),
      (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) :
    ∀ z, z ∈ LinearMap.range (edge_sum R a b) ↔
      ∑ i, z i * (if i ∈ A then (1 : ℝ) else -1) = 0 := by
  intro z
  constructor
  · rintro ⟨c,rfl⟩
    let s (i : Fin m0) : ℝ := if i ∈ A then 1 else -1
    change ∑ i, (∑ r, if i = a r ∨ i = b r then c r else 0) * s i = 0
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    have adj := (hG (a r) (b r)).mpr ⟨r, Or.inl ⟨rfl,rfl⟩⟩
    obtain ⟨w⟩ := hG_conn (b r) p
    have sign : s (a r) = -s (b r) := by
      unfold s
      rw [← walk _ (SimpleGraph.Walk.cons adj w), ← walk _ w, SimpleGraph.Walk.length_cons, pow_succ]
      ring
    have split (i : Fin m0) : (if i = a r ∨ i = b r then c r else 0) * s i =
        (if i = a r then c r * s i else 0) + (if i = b r then c r * s i else 0) := by
      by_cases h : i = a r
      · subst i; simp [hab r]
      · simp [h, ite_mul]
    simp_rw [split, sum_add_distrib]
    simp [sign]
  · intro h
    obtain ⟨c,hc⟩ := bipartite_hyperplane_in_range_S R a b hab G hG hG_conn A p hp walk z h
    exact ⟨c,funext hc⟩


theorem cut_rank (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hgram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
    (k = m0 ∧ ∃ p : Fin m0, ∃ w : G.Walk p p, Odd w.length) ∨
    (k + 1 = m0 ∧ ∃ p : Fin m0, ∃ A B : Finset (Fin m0),
      p ∈ A ∧ A ∪ B = univ ∧ Disjoint A B ∧
      (∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) ∧
      (∀ (x : Fin m0) (w : G.Walk x p),
        (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1)) := by
  dsimp only
  rw [rank_gram R u a b hgram]
  by_cases odd : ∃ p : Fin m0, ∃ w : G.Walk p p, Odd w.length
  · refine Or.inl ⟨?_,odd⟩
    obtain ⟨p,w,hw⟩ := odd
    rw [odd_full R a b hab G hG hG_conn p w hw]
    simp
  push Not at odd
  obtain ⟨p⟩ := hG_conn.nonempty
  obtain ⟨A,B,hp,hu,hd,he,hw⟩ := bipartite_partition_of_no_odd_walk G hG_conn p odd
  refine Or.inr ⟨?_,p,A,B,hp,hu,hd,he,hw⟩
  let f : (Fin m0 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun z => ∑ i, z i * (if i ∈ A then (1:ℝ) else -1)
      map_add' := by intros; simp only [Pi.add_apply,add_mul, sum_add_distrib]
      map_smul' := by intros; simp [mul_sum] }
  have surj : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨fun i => if i = p then y else 0, ?_⟩
    change ∑ i, (if i = p then y else 0) * (if i ∈ A then (1:ℝ) else -1) = y
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,hp,mul_one]
  have ker : LinearMap.range (edge_sum R a b) = LinearMap.ker f := by
    ext z
    exact even_plane R a b hab G hG hG_conn A p hp hw z
  rw [ker, add_comm]
  have eq := f.finrank_range_add_finrank_ker
  rw [surj] at eq
  simpa using eq

end Seed135Frame

-- Seed135CutRows

namespace Seed135Frame
open Finset
variable {m : ℕ} (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (hab : ∀ r, a r ≠ b r) (G : SimpleGraph (Fin m))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))

def cut_row (c : ↥R → ℤ) := ∑ r : ↥R, (c r : ℝ) • u r.val
def cut_coord (c : ↥R → ℤ) := edge_sum R a b (fun r => (c r : ℝ))

include gram in
lemma cut_dot (c d : ↥R → ℤ) :
    inner ℝ (cut_row R u c) (cut_row R u d) =
      ∑ i, cut_coord R a b c i * cut_coord R a b d i :=
  edge_model_gram_eq R u a b gram _ _

include hab hG conn gram in
lemma cut_differences (p : Fin m) :
    ∃ c : {i : Fin m // i ≠ p} → ↥R → ℤ,
      (∀ i j, inner ℝ (cut_row R u (c i)) (cut_row R u (c j)) =
        (if i = j then 1 else 0) + 1) ∧
      ∀ i, cut_coord R a b (c i) p = -1 := by
  classical
  let I := {i : Fin m // i ≠ p}
  let w (i : I) : G.Walk i.val p := (conn i.val p).some
  let s (i : I) := (-1 : ℝ) ^ (w i).length
  have sq (i : I) : s i * s i = 1 := by
    unfold s
    rw [← mul_pow]; norm_num
  choose d hd using fun i : I => walk_edge_int R a b hab G hG (w i)
  let c (i : I) (r : ↥R) := (-1:ℤ) ^ (w i).length * d i r
  have h (i : I) (t : Fin m) : cut_coord R a b (c i) t =
      (if t = i.val then s i else 0) - (if t = p then 1 else 0) := by
    have eq : (fun r => (c i r : ℝ)) = s i • (fun r => (d i r : ℝ)) := by
      ext r; simp [c,s]
    unfold cut_coord
    rw [eq, map_smul, Pi.smul_apply, smul_eq_mul, hd i t]
    change s i * (_ - s i * _) = _
    rw [mul_sub, ← mul_assoc, sq]
    simp [mul_ite]
  have endpt (i : I) : cut_coord R a b (c i) p = -1 := by
    simp [h, Ne.symm i.property]
  refine ⟨c,?_,endpt⟩
  intro i j
  rw [cut_dot R a b u gram]
  simp_rw [fun t => h i t, sub_mul, ite_mul, zero_mul]
  rw [sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, if_true, endpt, one_mul]
  rw [h j i.val, if_neg i.property]
  by_cases e : i = j
  · subst j; simp [sq]
  · simp [e, show i.val ≠ j.val from fun q => e (Subtype.ext q)]

end Seed135Frame

-- Seed135CutDet

namespace Seed135Frame
open Finset
variable {m : ℕ} (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (hab : ∀ r, a r ≠ b r) (G : SimpleGraph (Fin m))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))

noncomputable def row_gram {ι : Type} (c : ι → ↥R → ℤ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => inner ℝ (cut_row R u (c i)) (cut_row R u (c j))

lemma index_rows {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (card : Fintype.card ι = k) (c : ι → ↥R → ℤ) :
    ∃ d : Fin k → ↥R → ℤ, (row_gram R u d).det = (row_gram R u c).det := by
  let e := (Fintype.equivFinOfCardEq card).symm
  exact ⟨c ∘ e, Matrix.det_submatrix_equiv_self e (row_gram R u c)⟩

include hab hG conn gram in
theorem cut_determinant :
    let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
    ∃ d : Fin k → ↥R → ℤ,
      (k = m ∧ (row_gram R u d).det = 4) ∨
      (k + 1 = m ∧ (row_gram R u d).det = (m:ℝ)) := by
  classical
  let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
  have size (p : Fin m) : Fintype.card {i : Fin m // i ≠ p} + 1 = m := by
    have eq := Fintype.card_subtype_compl (fun i : Fin m => i = p)
    change Fintype.card {i : Fin m // i ≠ p} = _ at eq
    rw [eq]
    simp
    have := p.isLt
    omega
  rcases cut_rank R a b hab G hG conn u gram with ⟨hk,p,w,ho⟩ | ⟨hk,p,_⟩
  · let I := {i : Fin m // i ≠ p}
    obtain ⟨c,hc,ep⟩ := cut_differences R a b hab G hG conn u gram p
    obtain ⟨v,hv⟩ := walk_edge_int R a b hab G hG w
    have dbl (t) : cut_coord R a b v t = if t = p then 2 else 0 := by
      unfold cut_coord
      rw [hv, ho.neg_one_pow]
      split <;> norm_num
    let d : I ⊕ Unit → ↥R → ℤ := Sum.elim c (fun _ => v)
    have card : Fintype.card (I ⊕ Unit) = k := by
      rw [Fintype.card_sum,Fintype.card_unit,size p]
      exact hk.symm
    obtain ⟨d',hd⟩ := index_rows R u card d
    refine ⟨d',.inl ⟨hk,hd.trans (cut_D_det _ (fun i j => hc i j) ?_ ?_ ?_)⟩⟩
    · intro i
      change inner ℝ (cut_row R u (c i)) (cut_row R u v) = _
      rw [cut_dot R a b u gram]
      simp only [dbl,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,ep]
      norm_num
    · intro i
      change inner ℝ (cut_row R u v) (cut_row R u (c i)) = _
      rw [real_inner_comm,cut_dot R a b u gram]
      simp only [dbl,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,ep]
      norm_num
    · change inner ℝ (cut_row R u v) (cut_row R u v) = _
      rw [cut_dot R a b u gram]
      simp [dbl,ite_mul,mul_ite]
      norm_num
  · obtain ⟨c,hc,_⟩ := cut_differences R a b hab G hG conn u gram p
    have card : Fintype.card {i : Fin m // i ≠ p} = k := Nat.add_right_cancel ((size p).trans hk.symm)
    obtain ⟨d,hd⟩ := index_rows R u card c
    refine ⟨d,.inr ⟨hk,hd.trans ?_⟩⟩
    rw [cut_A_det (row_gram R u c) (fun i j => hc i j)]
    exact_mod_cast size p

end Seed135Frame

-- Seed135CutBudget

namespace Seed135Frame

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def cut_mass (W : Submodule ℝ E) (v : E) : ℝ :=
  inner ℝ (W.starProjection v) (W.starProjection v)

/-- Orthogonal components contribute additively to dimension and projected
squared length. The residual vanishes when the components span V. -/
lemma cut_pair_budget (V W T : Submodule ℝ E) (v : E)
    (dim : Module.finrank ℝ V = 22) (hv : v ∈ V) (vv : inner ℝ v v = 22)
    (hw : W ≤ V) (ht : T ≤ V) (orth : ∀ x ∈ W, ∀ y ∈ T, inner ℝ x y = 0) :
    Module.finrank ℝ W + Module.finrank ℝ T ≤ 22 ∧
    cut_mass W v + cut_mass T v ≤ 22 ∧
    (Module.finrank ℝ W + Module.finrank ℝ T = 22 → cut_mass W v + cut_mass T v = 22) := by
  have disj : Disjoint W T := Submodule.disjoint_def.mpr fun x hx hy =>
    inner_self_eq_zero.mp (orth x hx x hy)
  have sub : W ⊔ T ≤ V := sup_le hw ht
  have rank := Submodule.finrank_sup_add_finrank_inf_eq W T
  rw [show W ⊓ T = ⊥ from disj.eq_bot] at rank
  simp at rank
  let p := W.starProjection v
  let q := T.starProjection v
  have hp : p ∈ W := W.starProjection_apply_mem v
  have hq : q ∈ T := T.starProjection_apply_mem v
  let d := v - (p + q)
  have perp (x : E) (hx : x ∈ W ⊔ T) : inner ℝ d x = 0 := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    unfold d
    rw [inner_sub_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      orth p hp z hz, real_inner_comm y q, orth y hy q hq]
    rw [show inner ℝ p y = inner ℝ v y from cut_proj W v y hy,
      show inner ℝ q z = inner ℝ v z from cut_proj T v z hz]
    ring
  have residual : inner ℝ d d = 22 - (cut_mass W v + cut_mass T v) := by
    have pq : p + q ∈ W ⊔ T := Submodule.mem_sup.mpr ⟨p, hp, q, hq, rfl⟩
    change inner ℝ d (v - (p + q)) = _
    rw [inner_sub_right, perp _ pq, sub_zero]
    change inner ℝ (v - (p + q)) v = 22 - (inner ℝ p p + inner ℝ q q)
    rw [inner_sub_left, vv, inner_add_left, real_inner_comm v p, real_inner_comm v q]
    rw [show inner ℝ p p = inner ℝ v p from cut_proj W v p hp,
      show inner ℝ q q = inner ℝ v q from cut_proj T v q hq]
  refine ⟨rank ▸ (Submodule.finrank_mono sub).trans_eq dim, ?_, ?_⟩
  · exact sub_nonneg.mp (residual ▸ real_inner_self_nonneg (x := d))
  · intro full
    have eq := Submodule.eq_of_le_of_finrank_eq sub (rank.trans (full.trans dim.symm))
    have hd : d ∈ W ⊔ T := by
      rw [eq]
      exact V.sub_mem hv (V.add_mem (hw hp) (ht hq))
    exact (sub_eq_zero.mp (residual.symm.trans (perp d hd))).symm

end Seed135Frame

-- Seed135CutPlane

namespace Seed135Frame
open Finset

/-- Project the all-ones vector off the signed partition vector. -/
lemma plane_mass {m : ℕ} (A B : Finset (Fin m)) (hu : A ∪ B = Finset.univ)
    (hd : Disjoint A B) (hm : 0 < m) :
    ∃ z : Fin m → ℝ,
      (∑ i, z i * (if i ∈ A then (1 : ℝ) else -1)) = 0 ∧
      (∀ y : Fin m → ℝ, (∑ i, y i * (if i ∈ A then (1 : ℝ) else -1)) = 0 →
        (∑ i, z i * y i) = ∑ i, y i) ∧
      (∑ i, z i) = (m : ℝ) - ((A.card : ℝ) - B.card)^2 / m := by
  let s : Fin m → ℝ := fun i => if i ∈ A then 1 else -1
  have hs : ∑ i, s i = (A.card : ℝ) - B.card := by
    rw [← hu, sum_union hd]
    have sa : ∑ i ∈ A, s i = ∑ _i ∈ A, (1 : ℝ) :=
      sum_congr rfl fun i hi => if_pos hi
    have sb : ∑ i ∈ B, s i = ∑ _i ∈ B, (-1 : ℝ) :=
      sum_congr rfl fun i hi => if_neg (fun ha => disjoint_left.mp hd ha hi)
    rw [sa, sb]
    simp [sub_eq_add_neg]
  have hsq : ∑ i, s i * s i = (m : ℝ) := by
    have h (i) : s i * s i = 1 := by unfold s; split <;> norm_num
    simp [h]
  let c := ((A.card : ℝ) - B.card) / m
  refine ⟨fun i => 1 - c * s i, ?_, ?_, ?_⟩
  · change ∑ i, (1 - c * s i) * s i = 0
    simp_rw [sub_mul, one_mul, mul_assoc, sum_sub_distrib, ← mul_sum, hs, hsq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (by exact_mod_cast hm.ne')).symm
  · intro y hy
    change ∑ i, y i * s i = 0 at hy
    simp_rw [sub_mul, one_mul, mul_assoc, fun i => mul_comm (s i) (y i),
      sum_sub_distrib, ← mul_sum, hy, mul_zero, sub_zero]
  · rw [sum_sub_distrib, ← mul_sum, hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, c]
    ring

end Seed135Frame

-- Seed135CutMass

namespace Seed135Frame
open Finset
variable {m : ℕ} (R : Finset (Fin 157)) (a b : {r // r ∈ R} → Fin m)
    (hab : ∀ r, a r ≠ b r) (G : SimpleGraph (Fin m))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r : {r // r ∈ R}, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (conn : G.Connected)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (gram : ∀ r s : {r // r ∈ R},
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))

variable (v : EuclideanSpace ℝ (Fin 157)) (hv : ∀ r ∈ R, inner ℝ v (u r) = 2)

include hab gram hv in
lemma lift_mass (z : Fin m → ℝ) (hz : z ∈ LinearMap.range (edge_sum R a b))
    (hz' : ∀ y ∈ LinearMap.range (edge_sum R a b), ∑ i, z i * y i = ∑ i, y i) :
    cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v = ∑ i, z i := by
  classical
  let W := Submodule.span ℝ (u '' (R : Set (Fin 157)))
  let T := fun c : ↥R → ℝ => ∑ r, c r • u r.val
  have tv (c : ↥R → ℝ) : inner ℝ v (T c) = ∑ i, edge_sum R a b c i := by
    unfold T
    rw [inner_sum]
    change _ = ∑ i, ∑ r, if i = a r ∨ i = b r then c r else 0
    rw [sum_comm (s := univ) (t := univ) (f := fun i r => if i = a r ∨ i = b r then c r else 0)]
    apply sum_congr rfl
    intro r _
    have split (i : Fin m) : (if i = a r ∨ i = b r then c r else 0) =
        (if i = a r then c r else 0) + (if i = b r then c r else 0) := by
      by_cases e : i = a r
      · subst i; simp [hab r]
      · simp [e]
    simp_rw [split, sum_add_distrib]
    rw [real_inner_smul_right, hv _ r.property]
    simp [mul_two]
  obtain ⟨d,rfl⟩ := hz
  have md : T d ∈ W := W.sum_mem fun r _ =>
    W.smul_mem _ (Submodule.subset_span ⟨r.val,r.property,rfl⟩)
  have dot (x) (hx : x ∈ W) : inner ℝ (T d) x = inner ℝ v x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r,hr,rfl⟩ := hy
      let c : ↥R → ℝ := fun j => if j = (⟨r,hr⟩ : ↥R) then 1 else 0
      have tc : T c = u r := by simp [T,c,ite_smul]
      rw [← tc,tv]
      exact (edge_model_gram_eq R u a b gram d c).trans (hz' _ ⟨c,rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_right, inner_add_right,hx,hy]
    | smul t x _ hx => rw [real_inner_smul_right,real_inner_smul_right,hx]
  let p := W.starProjection v
  have mp : p ∈ W := W.starProjection_apply_mem v
  change inner ℝ p p = _
  rw [cut_proj W v p mp, ← dot p mp, real_inner_comm, cut_proj W v _ md, tv]


include hab hG conn gram hv in
lemma odd_mass (p : Fin m) (w : G.Walk p p) (hw : Odd w.length) :
    cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v = (m : ℝ) := by
  have full := odd_full R a b hab G hG conn p w hw
  rw [lift_mass R a b hab u gram v hv (fun _ => 1)
    (by rw [full]; trivial) (by intros; simp)]
  simp

include hab hG conn gram hv in
lemma even_mass (p : Fin m) (A B : Finset (Fin m)) (hp : p ∈ A)
    (hu : A ∪ B = univ) (hd : Disjoint A B)
    (walk : ∀ (x : Fin m) (w : G.Walk x p),
      (-1 : ℝ) ^ w.length = if x ∈ A then (1 : ℝ) else -1) :
    cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v =
      (m:ℝ) - ((A.card:ℝ) - B.card)^2 / m := by
  obtain ⟨z,hz,dot,total⟩ := plane_mass A B hu hd (Nat.zero_lt_of_lt p.isLt)
  have plane := even_plane R a b hab G hG conn A p hp walk
  exact (lift_mass R a b hab u gram v hv z ((plane z).mpr hz)
    (fun y hy => dot y ((plane y).mp hy))).trans total

end Seed135Frame

-- Seed135ComponentVolume

namespace Seed135Frame
open Finset
open scoped Classical

/-- The selected rows pair integrally with every frame column. The
    determinant test only needs these witnesses, not lattice primitivity. -/
theorem component_volume
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    (closed : ∀ r ∈ R, ∀ s : Fin 157, (S.filter (s ∈ ·)).card = 11 →
      inner ℝ (u r) (u s) = 1 → s ∈ R)
    (hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False) :
    let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
    let mass := cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v0
    ∃ (m : ℕ) (a b : ↥R → Fin m) (G : SimpleGraph (Fin m))
      (d : Fin k → ↥R → ℤ),
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
      G.Connected ∧
      (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
      (∀ i, cut_row R u (d i) ∈ Submodule.span ℝ (u '' (R : Set (Fin 157)))) ∧
      (∀ i x, ∃ z : ℤ, inner ℝ (cut_row R u (d i)) (u x) = z) ∧
      ((k = m ∧ (row_gram R u d).det = 4 ∧ mass = (m:ℝ) ∧ ∃ p, ∃ w : G.Walk p p, Odd w.length) ∨
       (k + 1 = m ∧ (row_gram R u d).det = (m:ℝ) ∧
        ∃ A B : Finset (Fin m), A ∪ B = univ ∧ Disjoint A B ∧
          mass = (m:ℝ) - ((A.card:ℝ) - B.card)^2 / m ∧
          ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))) := by
  obtain ⟨m,_,a,b,G,hab,dist,active,gram,hG,conn⟩ :=
    cut_model S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum htight
      R hRne roots closed hR_conn
  have hv (r) (hr : r ∈ R) : inner ℝ v0 (u r) = 2 := by
    rw [hv0_u, roots r hr]; norm_num
  obtain ⟨d,hdet⟩ := cut_determinant R a b hab G hG conn u gram
  refine ⟨m,a,b,G,d,hab,dist,active,gram,conn,hG,?_,?_,?_⟩
  · intro i
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨r.val,r.property,rfl⟩)
  · intro i x
    have hint (r : ↥R) : ∃ z : ℤ, inner ℝ (u r.val) (u x) = z := by
      by_cases e : r.val = x
      · rw [← e,hdiag,roots _ r.property]
        exact ⟨2,by norm_num⟩
      rw [hoff _ _ e]
      split
      · exact ⟨1,by norm_num⟩
      · exact ⟨0,by norm_num⟩
    choose z hz using hint
    refine ⟨∑ r, d i r * z r, ?_⟩
    simp only [cut_row,sum_inner,real_inner_smul_left,hz,Int.cast_sum,Int.cast_mul]
  · rcases cut_rank R a b hab G hG conn u gram with ⟨hk,p,w,hw⟩|⟨hk,p,A,B,hp,hu,hd,he,walk⟩
    · rcases hdet with ⟨_,t⟩|⟨h,_⟩
      · exact .inl ⟨hk,t,odd_mass R a b hab G hG conn u gram v0 hv p w hw,p,w,hw⟩
      · omega
    · rcases hdet with ⟨h,_⟩|⟨_,t⟩
      · omega
      · exact .inr ⟨hk,t,A,B,hu,hd,
          even_mass R a b hab G hG conn u gram v0 hv p A B hp hu hd walk,he⟩

end Seed135Frame

-- Seed135CutOrth

namespace Seed135Frame
open scoped InnerProductSpace

/-- Orthogonality of the generators suffices for the two component bounds. -/
theorem root_pair_budget (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157)) (v : EuclideanSpace ℝ (Fin 157))
    (dim : Module.finrank ℝ V = 22) (huV : ∀ x, u x ∈ V)
    (hv : v ∈ V) (vv : inner ℝ v v = 22) (R T : Finset (Fin 157))
    (orth : ∀ r ∈ R, ∀ t ∈ T, inner ℝ (u r) (u t) = 0) :
    let W := Submodule.span ℝ (u '' (R : Set (Fin 157)))
    let U := Submodule.span ℝ (u '' (T : Set (Fin 157)))
    (∀ x ∈ W, ∀ y ∈ U, inner ℝ x y = 0) ∧
    Module.finrank ℝ W + Module.finrank ℝ U ≤ 22 ∧
    cut_mass W v + cut_mass U v ≤ 22 ∧
    (Module.finrank ℝ W + Module.finrank ℝ U = 22 → cut_mass W v + cut_mass U v = 22) := by
  intro W U
  have sub (A : Finset (Fin 157)) : Submodule.span ℝ (u '' (A : Set (Fin 157))) ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact huV x
  have perp : U ≤ Wᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t, ht, rfl⟩
    apply (Submodule.mem_orthogonal W _).mpr
    have incl : W ≤ (ℝ ∙ u t)ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r, hr, rfl⟩
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      exact orth r hr t ht
    intro x hx
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hx)
  have zero : ∀ x ∈ W, ∀ y ∈ U, inner ℝ x y = 0 :=
    fun x hx y hy => (Submodule.mem_orthogonal W _).mp (perp hy) x hx
  exact ⟨zero, cut_pair_budget V W U v dim hv vv (sub R) (sub T) zero⟩

end Seed135Frame

-- Seed135CutSplit

namespace Seed135Frame
open Finset
variable (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (Q : Finset (Fin 157))

def cut_closed (R : Finset (Fin 157)) : Prop :=
  R ⊆ Q ∧ ∀ r ∈ R, ∀ s ∈ Q, inner ℝ (u r) (u s) = 1 → s ∈ R

def cut_connected (R : Finset (Fin 157)) : Prop :=
  ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
    (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False

noncomputable def cut_space (R : Finset (Fin 157)) :=
  Submodule.span ℝ (u '' (R : Set (Fin 157)))

lemma closed_side {R A B : Finset (Fin 157)} (cl : cut_closed u Q R)
    (eq : A ∪ B = R) (ort : ∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) :
    cut_closed u Q A := by
  subst R
  refine ⟨Subset.trans subset_union_left cl.1, ?_⟩
  intro r hr s hs one
  rcases mem_union.mp (cl.2 r (mem_union_left _ hr) s hs one) with ha|hb
  · exact ha
  · exact (zero_ne_one ((ort r hr s hb).symm.trans one)).elim

variable (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (v : EuclideanSpace ℝ (Fin 157)) (dim : Module.finrank ℝ V = 22)
    (hu : ∀ x, u x ∈ V) (hv : v ∈ V) (vv : inner ℝ v v = 22)
    (lower : ∀ R, cut_closed u Q R → R.Nonempty → cut_connected u R →
      9 ≤ Module.finrank ℝ (cut_space u R))

include dim hu hv vv lower

/-- A closed set can be disconnected only if it spends at least 18 dimensions. -/
lemma closed_rank (R : Finset (Fin 157)) (cl : cut_closed u Q R) (ne : R.Nonempty) :
    9 ≤ Module.finrank ℝ (cut_space u R) ∧
    (Module.finrank ℝ (cut_space u R) < 18 → cut_connected u R) := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    by_cases con : cut_connected u R
    · exact ⟨lower R cl ne con, fun _ => con⟩
    unfold cut_connected at con
    push Not at con
    obtain ⟨A,B,eq,dis,ort,na,nb,_⟩ := con
    subst R
    have subA : A ⊂ A ∪ B := by
      obtain ⟨b,hb⟩ := nb
      exact ⟨subset_union_left, fun h => disjoint_left.mp dis (h (mem_union_right _ hb)) hb⟩
    have subB : B ⊂ A ∪ B := by
      obtain ⟨a,ha⟩ := na
      exact ⟨subset_union_right, fun h => disjoint_left.mp dis ha (h (mem_union_left _ ha))⟩
    have ra := (ih A subA (closed_side u Q cl rfl ort) na).1
    have rb := (ih B subB (closed_side u Q cl (union_comm B A)
      (fun y hy x hx => by rw [real_inner_comm]; exact ort x hx y hy)) nb).1
    have perp := (root_pair_budget V u v dim hu hv vv A B ort).1
    have d : Disjoint (cut_space u A) (cut_space u B) :=
      Submodule.disjoint_def.mpr fun x hx hy => inner_self_eq_zero.mp (perp x hx x hy)
    have add := Submodule.finrank_sup_add_finrank_inf_eq (cut_space u A) (cut_space u B)
    rw [d.eq_bot] at add
    simp only [finrank_bot, add_zero] at add
    have spaces : cut_space u (A ∪ B) = cut_space u A ⊔ cut_space u B := by
      simp only [cut_space, coe_union, Set.image_union, Submodule.span_union]
    rw [spaces,add]
    exact ⟨by omega,fun h => by omega⟩


theorem two_components (disc : ¬ cut_connected u Q) :
    ∃ A B : Finset (Fin 157), A ∪ B = Q ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ cut_closed u Q A ∧ cut_closed u Q B ∧
      cut_connected u A ∧ cut_connected u B ∧
      let W := cut_space u A
      let T := cut_space u B
      (∀ x ∈ W, ∀ y ∈ T, inner ℝ x y = 0) ∧
      (9 ≤ Module.finrank ℝ W ∧ Module.finrank ℝ W ≤ 13) ∧
      (9 ≤ Module.finrank ℝ T ∧ Module.finrank ℝ T ≤ 13) ∧
      Module.finrank ℝ W + Module.finrank ℝ T ≤ 22 ∧
      cut_mass W v + cut_mass T v ≤ 22 ∧
      (Module.finrank ℝ W + Module.finrank ℝ T = 22 → cut_mass W v + cut_mass T v = 22) := by
  unfold cut_connected at disc
  push Not at disc
  obtain ⟨A,B,eq,dis,ort,na,nb,_⟩ := disc
  have cl : cut_closed u Q Q := ⟨Subset.rfl,fun _ _ _ h _ => h⟩
  have ca := closed_side u Q cl eq ort
  have cb := closed_side u Q cl ((union_comm B A).trans eq)
    (fun y hy x hx => by rw [real_inner_comm]; exact ort x hx y hy)
  obtain ⟨ra,conA⟩ := closed_rank u Q V v dim hu hv vv lower A ca na
  obtain ⟨rb,conB⟩ := closed_rank u Q V v dim hu hv vv lower B cb nb
  obtain ⟨perp,total,mass,full⟩ := root_pair_budget V u v dim hu hv vv A B ort
  change Module.finrank ℝ (cut_space u A) + Module.finrank ℝ (cut_space u B) ≤ 22 at total
  refine ⟨A,B,eq,dis,na,nb,ca,cb,conA (by omega),conB (by omega),perp,
    ⟨ra,?_⟩,⟨rb,?_⟩,total,mass,full⟩ <;> omega

end Seed135Frame

-- Seed135CutBip

namespace Seed135Frame
open Finset

/-- At the ends of an edge the two neighborhoods occupy disjoint sides,
so their combined size is bounded by the order of the graph. -/
lemma cut_bip_minimum {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (pos : 0 < m) (active : ∀ x, 0 < G.degree x)
    (edge : ∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y)
    (A B : Finset (Fin m)) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (cross : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) : 10 ≤ m := by
  let x : Fin m := ⟨0, pos⟩
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset x).card by
    simpa using active x)
  have hxy := (G.mem_neighborFinset _ _).mp hy
  have disj : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    have ax := cross x z ((G.mem_neighborFinset _ _).mp hxz)
    have ay := cross y z ((G.mem_neighborFinset _ _).mp hyz)
    have ab := cross x y hxy
    have sep := Finset.disjoint_left.mp hd
    grind
  have sub : G.neighborFinset x ∪ G.neighborFinset y ⊆ A ∪ B := by
    rw [hu]
    exact subset_univ _
  have bound := Finset.card_le_card sub
  rw [card_union_of_disjoint disj, hu, card_univ, Fintype.card_fin] at bound
  exact (edge x y hxy).trans bound

end Seed135Frame

-- Seed135CutMinimum

namespace Seed135Frame
open Finset

lemma cut_minimum {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (pos : 0 < m) (active : ∀ x, 0 < G.degree x)
    (edge : ∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y)
    (cap : 4 * (∑ x, G.degree x) ≤ m * (m+8)) : 9 ≤ m := by
  obtain ⟨v, _, hv⟩ := exists_min_image univ (fun i : Fin m => G.degree i) ⟨⟨0, pos⟩, mem_univ _⟩
  let d := G.degree v
  let N := G.neighborFinset v
  have hN : N.card = d := G.card_neighborFinset_eq_degree v
  have hd : 0 < d := active v
  obtain ⟨w,hw⟩ := card_pos.mp (hN.symm ▸ hd : 0 < N.card)
  have hlow : 11 ≤ m + d := by
    have h := edge v w ((G.mem_neighborFinset v w).mp hw)
    have hlt : G.degree w < m := by simpa using G.degree_lt_card_verts w
    unfold d
    omega
  have hsum : m * d ≤ ∑ i, G.degree i := by
    simpa using (sum_le_sum hv : ∑ _i : Fin m, d ≤ ∑ i, G.degree i)
  have hmd : 4 * d ≤ m + 8 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      m * (4 * d) = 4 * (m * d) := by ring
      _ ≤ 4 * (∑ i, G.degree i) := Nat.mul_le_mul_left _ hsum
      _ ≤ _ := cap
  have hn : d * (10 - d) ≤ ∑ i ∈ N, G.degree i := by
    have h : ∀ i ∈ N, 10 - d ≤ G.degree i := by
      intro i hi
      have he := edge v i ((G.mem_neighborFinset v i).mp hi)
      unfold d
      omega
    simpa [hN] using sum_le_sum h
  have hr : (m - d) * d ≤ ∑ i ∈ Nᶜ, G.degree i := by
    have h : ∀ i ∈ Nᶜ, d ≤ G.degree i := fun i _ => hv i (mem_univ i)
    simpa [card_compl, hN] using sum_le_sum h
  have bound : 4 * (d * (10 - d) + (m - d) * d) ≤ m * (m + 8) := by
    have h := Nat.add_le_add hn hr
    rw [sum_add_sum_compl] at h
    exact (Nat.mul_le_mul_left 4 h).trans cap
  by_contra h
  have hm : m = 8 := by omega
  have hcase : d = 3 ∨ d = 4 := by omega
  rcases hcase with he | he <;> norm_num [hm, he] at bound

end Seed135Frame

-- Seed135CutCount

namespace Seed135Frame
open Finset

/-- The edge model counts each root once, regardless of endpoint order. -/
lemma cut_count {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) :
    ∑ x, G.degree x = 2 * R.card := by
  let e : ↥R → Sym2 (Fin m) := fun r => s(a r, b r)
  have inj : Function.Injective e := by
    intro r t he
    by_contra h
    apply dist r t h
    simpa only [e, Sym2.toFinset_mk_eq] using congrArg Sym2.toFinset he
  have edges : G.edgeFinset = univ.image e := by
    ext z
    induction z using Sym2.inductionOn with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      by_cases h : x = y
      · subst y
        simp only [G.loopless.irrefl, mem_image, mem_univ, true_and, e, Sym2.eq_iff,
          or_self, false_iff, not_exists]
        exact fun r ⟨ha,hb⟩ => hab r (ha.trans hb.symm)
      · simp only [hG, mem_image, mem_univ, true_and, e, Sym2.eq_iff]
  rw [G.sum_degrees_eq_twice_card_edges, edges, card_image_of_injective _ inj,
    card_univ, Fintype.card_coe]

end Seed135Frame

-- Seed135CutEndpoints
namespace Seed135Frame
open Finset
open scoped Classical

lemma cut_endpoints {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (deg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card)
    (gram : ∀ r s : ↥R, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    ∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y := by
  let I (x : Fin m) := univ.filter fun r : ↥R => x = a r ∨ x = b r
  have bound (x) : (I x).card ≤ G.degree x := by
    let f (s : ↥R) := if x = a s then b s else a s
    have adj (r) (hr : r ∈ I x) : G.Adj x (f r) := by
      apply (hG _ _).mpr
      refine ⟨r,?_⟩
      unfold f
      split
      · next h => exact Or.inl ⟨h.symm,rfl⟩
      · exact Or.inr ⟨rfl, (Or.resolve_left (mem_filter.mp hr).2 (by assumption)).symm⟩
    have pair (r) (hr : r ∈ I x) : ({a r,b r} : Finset (Fin m)) = {x,f r} := by
      unfold f
      split
      · next h => rw [h]
      · rw [Or.resolve_left (mem_filter.mp hr).2 (by assumption),pair_comm]
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn f
    · exact fun r hr => (G.mem_neighborFinset _ _).mpr (adj r hr)
    · intro r hr s hs eq
      by_contra ne
      apply dist r s ne
      rw [pair r hr,pair s hs,eq]
  have main (r : ↥R) : 10 ≤ G.degree (a r) + G.degree (b r) := by
    let N := R.filter fun s => inner ℝ (u r.val) (u s) = 1
    have nr : r.val ∉ N := by
      intro h
      have eq := (mem_filter.mp h).2
      rw [hd _ r.property] at eq
      norm_num at eq
    have sub : insert r.val N ⊆ ((I (a r)) ∪ (I (b r))).image Subtype.val := by
      intro s hs
      rcases mem_insert.mp hs with e|h
      · exact mem_image.mpr ⟨r,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,.inl rfl⟩),e.symm⟩
      obtain ⟨ms,dot⟩ := mem_filter.mp h
      let t : ↥R := ⟨s,ms⟩
      refine mem_image.mpr ⟨t,?_,rfl⟩
      by_contra bad
      simp only [I,mem_union,mem_filter,mem_univ,true_and,not_or] at bad
      have zero : inner ℝ (u r.val) (u t.val) = 0 := by
        rw [gram r t]
        apply sum_eq_zero
        intro i _
        split
        · next h => rcases h with h|h <;> subst i <;> simp [bad.1.1,bad.1.2,bad.2.1,bad.2.2]
        · simp
      exact zero_ne_one (zero.symm.trans dot)
    have size := (card_le_card sub).trans card_image_le
    rw [card_insert_of_notMem nr] at size
    have overlap : 0 < (I (a r) ∩ I (b r)).card :=
      card_pos.mpr ⟨r,by simp [I]⟩
    have lo : 8 ≤ N.card := deg _ r.property
    have := card_union_add_card_inter (I (a r)) (I (b r))
    have ha := bound (a r)
    have hb := bound (b r)
    omega
  intro x y h
  obtain ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (hG x y).mp h
  · exact main r
  · rw [add_comm]; exact main r

end Seed135Frame

-- Seed135CutSmall

namespace Seed135Frame
open Finset
open scoped Classical

/-- A component below rank nine must exceed the odd-component capacity.
    Retain the walk and graph witnesses for the half-integral argument. -/
theorem small_obstruction
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    (closed : ∀ r ∈ R, ∀ s : Fin 157, (S.filter (s ∈ ·)).card = 11 →
      inner ℝ (u r) (u s) = 1 → s ∈ R)
    (hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False) :
    let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
    let mass := cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v0
    k < 9 → ∃ (m : ℕ) (a b : ↥R → Fin m) (G : SimpleGraph (Fin m)),
      k = m ∧ 6 ≤ m ∧ m ≤ 8 ∧ m * (m+8) < 8 * R.card ∧ mass = (m:ℝ) ∧
        (∀ r, a r ≠ b r) ∧
        (∀ r s, r ≠ s → ({a r, b r} : Finset (Fin m)) ≠ {a s, b s}) ∧
        (∀ i, ∃ r, i = a r ∨ i = b r) ∧
        (∀ r s : {r // r ∈ R}, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
          (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
          (if i = a s ∨ i = b s then (1 : ℝ) else 0)) ∧
      G.Connected ∧
      (∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x)) ∧
      ∃ p, ∃ w : G.Walk p p, Odd w.length := by
  intro k mass small
  obtain ⟨m,a,b,G,_,hab,dist,active,gram,conn,hG,_,_,cases⟩ :=
    component_volume S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum
      htight R hRne roots closed hR_conn
  have hd (r) (hr : r ∈ R) : inner ℝ (u r) (u r) = 2 := by
    rw [hdiag,roots r hr]; norm_num
  have deg : ∀ r ∈ R, 8 ≤ (R.filter fun s => inner ℝ (u r) (u s) = 1).card := by
    intro r hr
    refine (root_deg_ge_8 S hcard hsize hmeet hdeg12 (roots r hr)).trans (card_le_card ?_)
    intro s hs
    obtain ⟨hs11,hsr,hno⟩ := (mem_filter.mp hs).2
    have h1 : inner ℝ (u r) (u s) = 1 := by rw [hoff r s hsr.symm, if_pos hno]
    exact mem_filter.mpr ⟨closed r hr s hs11 h1,h1⟩
  have pos : 0 < m := Nat.zero_lt_of_lt (a ⟨hRne.choose,hRne.choose_spec⟩).isLt
  have act (x) : 0 < G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    apply card_pos.mpr
    obtain ⟨r,h|h⟩ := active x
    · exact ⟨b r,(G.mem_neighborFinset _ _).mpr ((hG _ _).mpr ⟨r,.inl ⟨h.symm,rfl⟩⟩)⟩
    · exact ⟨a r,(G.mem_neighborFinset _ _).mpr ((hG _ _).mpr ⟨r,.inr ⟨rfl,h.symm⟩⟩)⟩
  have edge := cut_endpoints R a b G dist hG u hd deg gram
  change Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157)))) < 9 at small
  rcases cases with ⟨hk,_,hm,w⟩|⟨hk,_,A,B,hu,dis,_,cross⟩
  · have six : 6 ≤ m := by
      obtain ⟨r,hr⟩ := hRne
      let i : ↥R := ⟨r,hr⟩
      have h := edge (a i) (b i) ((hG _ _).mpr ⟨i,.inl ⟨rfl,rfl⟩⟩)
      have ha : G.degree (a i) < m := by simpa using G.degree_lt_card_verts (a i)
      have hb : G.degree (b i) < m := by simpa using G.degree_lt_card_verts (b i)
      omega
    refine ⟨m,a,b,G,hk,six,by omega,?_,hm,hab,dist,active,gram,conn,hG,w⟩
    by_contra! cap
    have nine := cut_minimum G pos act edge (by
      rw [cut_count R a b G hab dist hG]
      omega)
    omega
  · have ten := cut_bip_minimum G pos act edge A B hu dis cross
    omega

end Seed135Frame

-- Seed135CutAxes

/- Component version of Seed135Odd, adapted from Left to Solve PR 101570.
   Use the surjectivity result directly. No lower bound on the rank. -/
namespace Seed135Frame
open Finset

theorem cut_odd_axes
    (S : Finset (Finset (Fin 157)))
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (R : Finset (Fin 157)) (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    {m0 : ℕ} (a b : ↥R → Fin m0)
    (hab : ∀ r, a r ≠ b r)
    (hgram : ∀ r s,
      inner ℝ (u r.1) (u s.1) = ∑ i : Fin m0,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0))
    (G : SimpleGraph (Fin m0))
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (hG_conn : G.Connected)
    (w0 : Fin m0) (w_odd : G.Walk w0 w0) (hodd : Odd w_odd.length) :
    ∃ f : Fin m0 → EuclideanSpace ℝ (Fin 157),
      (∀ i, f i ∈ V) ∧
      (∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ r : ↥R, u r.val = f (a r) + f (b r)) ∧
      (∀ i, inner ℝ (f i) v0 = 1) ∧
      ∀ x : Fin 157, (∀ i, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
        (∀ i, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
  classical
  have hS_basis : ∀ i : Fin m0, ∃ c : {r // r ∈ R} → ℝ,
      ∀ t : Fin m0, (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c r else 0) =
        if t = i then (1 : ℝ) else 0 := by
    intro i
    obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp
      (odd_full R a b hab G hG hG_conn w0 w_odd hodd) (fun t => if t = i then (1:ℝ) else 0)
    exact ⟨c,fun t => congrFun hc t⟩
  choose c_e hc_e using hS_basis
  let f : Fin m0 → EuclideanSpace ℝ (Fin 157) := fun i =>
    ∑ r : {r // r ∈ R}, c_e i r • u r.1
  have hfV : ∀ i : Fin m0, f i ∈ V := fun i =>
    V.sum_mem fun r _ => V.smul_mem _ (huV r.1)
  have hf_orth : ∀ i j : Fin m0, inner ℝ (f i) (f j) = if i = j then 1 else 0 := by
    intro i j
    simp only [f]
    rw [edge_model_gram_eq R u a b hgram]
    have hterm : ∀ t : Fin m0,
        (∑ r : {r // r ∈ R}, if t = a r ∨ t = b r then c_e i r else 0) *
        (∑ s : {r // r ∈ R}, if t = a s ∨ t = b s then c_e j s else 0) =
        if t = i then (if i = j then (1 : ℝ) else 0) else 0 := fun t => by
      rw [hc_e i t, hc_e j t]
      by_cases hti : t = i
      · subst hti; split_ifs <;> norm_num
      · simp [hti]
    simp_rw [hterm, sum_ite_eq', mem_univ, if_true]
  have hu_eq : ∀ r : {r // r ∈ R}, u r.1 = f (a r) + f (b r) := by
    intro r
    have hL : u r.1 = ∑ s : {s // s ∈ R}, (if s = r then (1 : ℝ) else 0) • u s.1 := by
      simp
    have hR : f (a r) + f (b r) = ∑ s : {s // s ∈ R}, (c_e (a r) s + c_e (b r) s) • u s.1 := by
      simp only [f, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => (add_smul _ _ _).symm
    rw [hL, hR]
    apply edge_model_T_eq_of_S_eq R u a b hgram
    intro i
    have hsp1 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
        if i = a r ∨ i = b r then 1 else 0 := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then (if s = r then (1 : ℝ) else 0) else 0) =
          if s = r then (if i = a r ∨ i = b r then 1 else 0) else 0 := fun s => by
        by_cases hsr : s = r
        · subst hsr; simp
        · simp [hsr]
      simp_rw [h1, sum_ite_eq', mem_univ, if_true]
    have hsp2 : (∑ s : {s // s ∈ R}, if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
        (if i = a r then (1 : ℝ) else 0) + (if i = b r then (1 : ℝ) else 0) := by
      have h1 : ∀ s : {s // s ∈ R},
          (if i = a s ∨ i = b s then c_e (a r) s + c_e (b r) s else 0) =
          (if i = a s ∨ i = b s then c_e (a r) s else 0) +
          (if i = a s ∨ i = b s then c_e (b r) s else 0) := fun s => by split_ifs <;> ring
      simp_rw [h1, sum_add_distrib, hc_e (a r) i, hc_e (b r) i]
    rw [hsp1, hsp2]
    by_cases ha' : i = a r <;> by_cases hb' : i = b r
    · exact absurd (ha'.symm.trans hb') (hab r)
    · simp [ha', hab r]
    · simp [hb', (hab r).symm]
    · simp [ha', hb']
  -- Step 3: ⟪f i, v0⟫ = 1 for all i : Fin m0
  have hf_v0 : ∀ i : Fin m0, inner ℝ (f i) v0 = 1 := by
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) v0 - 1
    have hg : ∀ r : {r // r ∈ R}, g (a r) + g (b r) = 0 := fun r => by
      simp only [g]
      have hsum : inner ℝ (f (a r)) v0 + inner ℝ (f (b r)) v0 = inner ℝ (u r.1) v0 := by
        rw [hu_eq r, inner_add_left]
      have hv2 : inner ℝ (u r.1) v0 = 2 := by
        rw [real_inner_comm, hv0_u, roots _ r.2]; norm_num
      linarith
    have hw0_eq := walk_alt_zero R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hw0_eq
    have hg0 : g w0 = 0 := by linarith
    intro i
    obtain ⟨wi⟩ := hG_conn i w0
    have hi_eq := walk_alt_zero R a b G hG g hg wi
    rw [hg0, mul_zero] at hi_eq
    linarith
  -- Step 5: All-integral vs all-half-integral dichotomy for every point x : Fin 157
  have hdich : ∀ x : Fin 157,
      (∀ i : Fin m0, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
      (∀ i : Fin m0, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
    intro x
    let g : Fin m0 → ℝ := fun i => inner ℝ (f i) (u x)
    have hg : ∀ r : {r // r ∈ R}, ∃ k : ℤ, g (a r) + g (b r) = (k : ℝ) := fun r => by
      have hsum : g (a r) + g (b r) = inner ℝ (u r.1) (u x) := by
        simp only [g]; rw [← inner_add_left, ← hu_eq r]
      rw [hsum]
      by_cases hrx : r.1 = x
      · subst hrx; exact ⟨2, by rw [hdiag, roots _ r.2]; norm_num⟩
      · rw [hoff r.1 x hrx]
        split_ifs
        · exact ⟨1, by norm_num⟩
        · exact ⟨0, by norm_num⟩
    obtain ⟨k0, hk0⟩ := walk_alt_int R a b G hG g hg w_odd
    rw [hodd.neg_one_pow] at hk0
    have h2g0 : 2 * g w0 = (k0 : ℝ) := by linarith
    rcases Int.even_or_odd k0 with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      have hg0_int : g w0 = (m : ℝ) := by
        rw [hm] at h2g0; push_cast at h2g0; linarith
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul, hg0_int] at hki
        exact ⟨ki + m, by push_cast; linarith⟩
      · rw [hod.neg_one_pow, hg0_int] at hki
        exact ⟨ki - m, by push_cast; linarith⟩
    · right
      have hg0_half : 2 * g w0 = ((2 * m + 1 : ℤ) : ℝ) := by
        rw [hm] at h2g0; exact h2g0
      intro i
      obtain ⟨wi⟩ := hG_conn i w0
      obtain ⟨ki, hki⟩ := walk_alt_int R a b G hG g hg wi
      rcases Nat.even_or_odd wi.length with hev | hod
      · rw [hev.neg_one_pow, one_mul] at hki
        refine ⟨m + ki, ?_⟩
        push_cast at hg0_half ⊢
        linarith
      · rw [hod.neg_one_pow] at hki
        refine ⟨ki - m - 1, ?_⟩
        push_cast at hg0_half ⊢
        linarith
  exact ⟨f,hfV,hf_orth,hu_eq,hf_v0,hdich⟩

end Seed135Frame

-- Seed135SmallAxes

namespace Seed135Frame
open Finset
open scoped Classical

theorem small_axes
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (R : Finset (Fin 157)) (hRne : R.Nonempty)
    (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    (closed : ∀ r ∈ R, ∀ s : Fin 157, (S.filter (s ∈ ·)).card = 11 →
      inner ℝ (u r) (u s) = 1 → s ∈ R)
    (hR_conn : ∀ A B : Finset (Fin 157), A ∪ B = R → Disjoint A B →
       (∀ x ∈ A, ∀ y ∈ B, inner ℝ (u x) (u y) = 0) → A.Nonempty → B.Nonempty → False) :
    let k := Module.finrank ℝ (Submodule.span ℝ (u '' (R : Set (Fin 157))))
    let mass := cut_mass (Submodule.span ℝ (u '' (R : Set (Fin 157)))) v0
    k < 9 → ∃ (m : ℕ) (a b : ↥R → Fin m),
      k = m ∧ 6 ≤ m ∧ m ≤ 8 ∧ m * (m+8) < 8 * R.card ∧ mass = (m:ℝ) ∧
      (∀ r, a r ≠ b r) ∧
    ∃ f : Fin m → EuclideanSpace ℝ (Fin 157),
      (∀ i, f i ∈ V) ∧
      (∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0) ∧
      (∀ r : ↥R, u r.val = f (a r) + f (b r)) ∧
      (∀ i, inner ℝ (f i) v0 = 1) ∧
      ∀ x : Fin 157, (∀ i, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
        (∀ i, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = (2 * k + 1 : ℤ)) := by
  intro k mass small
  obtain ⟨m,a,b,G,hk,lo,hi,excess,proj,hab,_,_,gram,conn,hG,p,w,odd⟩ :=
    small_obstruction S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum
      htight R hRne roots closed hR_conn small
  exact ⟨m,a,b,hk,lo,hi,excess,proj,hab,
    cut_odd_axes S V u v0 huV hdiag hoff hv0_u R roots a b hab gram G hG conn p w odd⟩

end Seed135Frame

-- Seed135Charge

/- Odd-cycle component capacity, after deleting its generating columns.
   For each remaining column y is the coordinate sum and p the squared
   projection length. The three input moments follow from the frame. -/
namespace Seed135
open Finset

theorem odd_capacity {α : Type*} (T F : Finset α)
    (m e : ℝ) (y p : α → ℝ) (hm : 6 ≤ m)
    (subset : F ⊆ T) (size : 12 ≤ F.card)
    (half : ∀ i ∈ F, m/4 ≤ p i)
    (integral : ∀ i ∈ T, i ∉ F →
      y i ≤ p i ∧ 0 ≤ y i * (y i - 1))
    (ys : ∑ i ∈ T, y i = 13*m - 2*e)
    (yy : ∑ i ∈ T, (y i)^2 = 12*m + m^2 - 4*e)
    (ps : ∑ i ∈ T, p i = 13*m - 2*e) :
    8*e ≤ m*(m+8) := by
  classical
  let cost := fun i => 2*(y i)^2 - m*y i + (m-2)*p i
  have hhalf (i) (hi : i ∈ F) : m*(m-4)/8 ≤ cost i := by
    unfold cost
    nlinarith [sq_nonneg (y i-m/4),
      mul_nonneg (show 0 ≤ m-2 by linarith) (sub_nonneg.mpr (half i hi))]
  have pos (i) (hi : i ∈ T) : 0 ≤ cost i := by
    by_cases h : i ∈ F
    · exact le_trans (by nlinarith) (hhalf i h)
    obtain ⟨a,b⟩ := integral i hi h
    unfold cost
    nlinarith [mul_nonneg (show 0 ≤ m-2 by linarith) (sub_nonneg.mpr a)]
  have bound : 12 * (m*(m-4)/8) ≤ ∑ i ∈ T, cost i := by
    calc
      _ ≤ (F.card : ℝ) * (m*(m-4)/8) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by nlinarith)
      _ = ∑ _i ∈ F, m*(m-4)/8 := by simp
      _ ≤ ∑ i ∈ F, cost i := sum_le_sum hhalf
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset (fun i hi _ => pos i hi)
  unfold cost at bound
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      yy, ys, ps] at bound
  nlinarith

end Seed135

-- Seed135CutCost
namespace Seed135Frame
open Finset

private lemma step_cost (k : ℤ) : (k:ℝ) ≤ (k:ℝ)^2 := by
  have h : k ≤ k^2 := by
    by_cases hk : k ≤ 0
    · exact hk.trans (sq_nonneg _)
    · nlinarith [show 1 ≤ k by omega]
  exact_mod_cast h

lemma cut_cost {m : ℕ} (R F : Finset (Fin 157)) (z : Fin 157 → Fin m → ℝ)
    (hm : 6 ≤ m) (size : 12 ≤ F.card)
    (half : ∀ x ∈ F, ∀ i, ∃ k : ℤ, 2*z x i = ((2*k+1:ℤ):ℝ))
    (whole : ∀ x, x ∉ F → ∀ i, ∃ k : ℤ, z x i = (k:ℝ))
    (gen : ∀ x ∈ R, ∃ a b : Fin m, a ≠ b ∧ ∀ i, z x i =
      (if i = a then 1 else 0) + (if i = b then 1 else 0))
    (ys : (∑ x, ∑ i, z x i) = 13*(m:ℝ))
    (yy : (∑ x, (∑ i, z x i)^2) = 12*(m:ℝ)+(m:ℝ)^2)
    (ps : (∑ x, ∑ i, (z x i)^2) = 13*(m:ℝ)) :
    8*R.card ≤ m*(m+8) := by
  let y x := ∑ i, z x i
  let p x := ∑ i, (z x i)^2
  have base (x) (hx : x ∈ R) : y x = 2 ∧ p x = 2 ∧ x ∉ F := by
    obtain ⟨a,b,ne,h⟩ := gen x hx
    have sq (i) : (z x i)^2 = z x i := by
      rw [h]
      by_cases e : i = a
      · subst i; simp [ne]
      · simp [e]
    have two : y x = 2 := by
      unfold y
      simp_rw [h,sum_add_distrib]
      norm_num
    refine ⟨two,?_,?_⟩
    · unfold p
      simp_rw [sq]
      exact two
    · intro hf
      obtain ⟨k,hk⟩ := half x hf a
      rw [h a, if_pos rfl, if_neg ne] at hk
      norm_num at hk
      have bad : (2:ℤ) = 2*k+1 := by exact_mod_cast hk
      omega
  have bound : 8*(R.card:ℝ) ≤ (m:ℝ)*(m+8) := by
    apply Seed135.odd_capacity Rᶜ F m R.card y p (by exact_mod_cast hm)
      (fun x hx => mem_compl.mpr fun hr => (base x hr).2.2 hx) size
    · intro x hx
      calc
        (m:ℝ)/4 = ∑ _ : Fin m, (1:ℝ)/4 := by simp; ring
        _ ≤ p x := by
          apply sum_le_sum
          intro i _
          obtain ⟨k,hk⟩ := half x hx i
          push_cast at hk
          have eq : z x i = (k:ℝ)+1/2 := by linarith
          rw [eq]
          have neg := step_cost (-k)
          push_cast at neg
          nlinarith
    · intro x _ hx
      choose k hk using whole x hx
      constructor
      · apply sum_le_sum
        intro i _
        rw [hk]; exact step_cost _
      · have eq : y x = ((∑ i, k i : ℤ):ℝ) := by simp [y,hk]
        rw [eq]
        nlinarith [step_cost (∑ i, k i)]
    · have eq := sum_add_sum_compl R y
      rw [sum_congr (s₂:=R) rfl (fun i hi => (base i hi).1),sum_const,nsmul_eq_mul] at eq
      change ∑ x, y x = _ at ys
      linarith
    · have eq := sum_add_sum_compl R (fun i => (y i)^2)
      rw [sum_congr (s₂:=R) rfl (fun i hi => congrArg (fun t : ℝ => t^2) (base i hi).1),
        sum_const,nsmul_eq_mul] at eq
      change ∑ x, (y x)^2 = _ at yy
      linarith
    · have eq := sum_add_sum_compl R p
      rw [sum_congr (s₂:=R) rfl (fun i hi => (base i hi).2.1),sum_const,nsmul_eq_mul] at eq
      change ∑ x, p x = _ at ps
      linarith
  exact_mod_cast bound

end Seed135Frame

-- Seed135CutMoments

namespace Seed135Frame
open Finset

/-- Full-frame moments of the coordinate sum and squared projection length,
before removing the columns that generate the component. -/
lemma cut_moments {m : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157)) (v : EuclideanSpace ℝ (Fin 157))
    (hsum : ∑ x, u x = (13:ℝ) • v)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v * inner ℝ w' v)
    (f : Fin m → EuclideanSpace ℝ (Fin 157))
    (mem : ∀ i, f i ∈ V)
    (orth : ∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0)
    (one : ∀ i, inner ℝ (f i) v = 1) :
    let y := fun x => ∑ i, inner ℝ (f i) (u x)
    let p := fun x => ∑ i, (inner ℝ (f i) (u x))^2
    (∑ x, y x) = 13*(m:ℝ) ∧
    (∑ x, (y x)^2) = 12*(m:ℝ) + (m:ℝ)^2 ∧
    (∑ x, p x) = 13*(m:ℝ) := by
  intro y p
  let g := ∑ i, f i
  have mg : g ∈ V := V.sum_mem fun i _ => mem i
  have gy (x) : y x = inner ℝ g (u x) := (sum_inner _ _ _).symm
  have gv : inner ℝ g v = (m:ℝ) := by simp [g, sum_inner, one]
  have gg : inner ℝ g g = (m:ℝ) := by
    unfold g
    rw [sum_inner]
    simp [inner_sum, orth]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [gy]
    rw [← inner_sum, hsum, real_inner_smul_right, gv]
  · simp_rw [gy, sq]
    rw [htight g mg g mg, gg, gv]
  · have diagonal (i) : ∑ x, (inner ℝ (f i) (u x))^2 = 13 := by
      simp_rw [sq]
      rw [htight _ (mem i) _ (mem i), orth, one]
      norm_num
    unfold p
    rw [sum_comm]
    simp [diagonal, mul_comm]

end Seed135Frame

-- Seed135Profiles

/- Deficits 3 through 10 occur a through i times (skipping h for the
   perpendicular squared length). The total excess budget is 176.
   Enumerate the counts by decreasing cost and solve for the last count.
   All checks reduce in the kernel, without native compilation. -/
namespace Seed135Profiles

def mass (a b c d e f g i : ℕ) := 3*a + 4*b + 5*c + 6*d + 7*e + 8*f + 9*g + 10*i
def count (a b c d e f g i : ℕ) := a + b + c + d + e + f + g + i
def det (n q : ℕ) := n*(176+2*q)-q*q
def den (n q : ℕ) := 169*(176+2*q)+1156*n-(884*q+det n q)

private def scan (test : ℕ → Bool) : ℕ → Bool
  | 0 => test 0
  | k+1 => test (k+1) && scan test k

private theorem scan_spec {test : ℕ → Bool} {k : ℕ} (h : scan test k = true)
    (j : ℕ) (hj : j ≤ k) : test j = true := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j
            exact h
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : j = k+1
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

private def test (a b c d e f g i : ℕ) : Bool :=
  let q := mass a b c d e f g i
  let n := count a b c d e f g i
  let R := (286-q)/2
  let D := det n q
  let T := den n q
  if 2*R+q != 286 || (i != 0 && R < 120) || (g != 0 && R < 99) ||
      (f != 0 && R < 80) || (e != 0 && R < 63) then true
  else decide (
    q*q ≤ n*(176+2*q) ∧ 0 < T ∧ 57 ≤ R ∧ 153*(12*D) ≤ 376*T ∧
    (R < 62 → R = 57 ∧ a = 56 ∧ b = 1 ∧ c+d+e+f+g+i = 0) ∧
    (22*T ≤ 21*(12*D) → 14 ≤ a) ∧
    (30*T ≤ 21*(12*D) → 23 ≤ a) ∧
    (46*T ≤ 21*(12*D) → 39 ≤ a) ∧
    (2*T ≤ 12*D → 32 ≤ a ∧ c+d+e+f+g+i ≤ 3) ∧
    (11*T ≤ 5*(12*D) → b+f+g+i = 0 ∧ e = 1 ∧
      ((a = 47 ∧ c = 0 ∧ d = 0) ∨ (a = 42 ∧ c = 1 ∧ d = 0) ∨
       (a = 39 ∧ c = 0 ∧ d = 1))))

private def check : Bool :=
  scan (fun i => let u := 176-80*i
    scan (fun g => let v := u-63*g
      scan (fun f => let w := v-48*f
        scan (fun e => let x := w-35*e
          scan (fun d => let y := x-24*d
            scan (fun c => let z := y-15*c
              scan (fun b => let t := z-8*b
                t % 3 != 0 || test (t/3) b c d e f g i) (z/8))
            (y/15))
          (x/24))
        (w/35))
      (v/48))
    (u/63))
  (176/80)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem verified : check = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem bounds {a b c d e f g i R : ℕ}
    (cost : 3*a + 8*b + 15*c + 24*d + 35*e + 48*f + 63*g + 80*i = 176)
    (total : 2*R + mass a b c d e f g i = 286)
    (ge7 : e ≠ 0 → 63 ≤ R) (ge8 : f ≠ 0 → 80 ≤ R)
    (ge9 : g ≠ 0 → 99 ≤ R) (ge10 : i ≠ 0 → 120 ≤ R) :
    let q := mass a b c d e f g i
    let n := count a b c d e f g i
    let D := det n q
    let T := den n q
    q*q ≤ n*(176+2*q) ∧ 0 < T ∧ 57 ≤ R ∧ 153*(12*D) ≤ 376*T ∧
    (R < 62 → R = 57 ∧ a = 56 ∧ b = 1 ∧ c+d+e+f+g+i = 0) ∧
    (22*T ≤ 21*(12*D) → 14 ≤ a) ∧
    (30*T ≤ 21*(12*D) → 23 ≤ a) ∧
    (46*T ≤ 21*(12*D) → 39 ≤ a) ∧
    (2*T ≤ 12*D → 32 ≤ a ∧ c+d+e+f+g+i ≤ 3) ∧
    (11*T ≤ 5*(12*D) → b+f+g+i = 0 ∧ e = 1 ∧
      ((a = 47 ∧ c = 0 ∧ d = 0) ∨ (a = 42 ∧ c = 1 ∧ d = 0) ∨
       (a = 39 ∧ c = 0 ∧ d = 1))) := by
  have hi := scan_spec verified i (by omega)
  have hg := scan_spec hi g (by omega)
  have hf := scan_spec hg f (by omega)
  have he := scan_spec hf e (by omega)
  have hd := scan_spec he d (by omega)
  have hc := scan_spec hd c (by omega)
  have hb := scan_spec hc b (by omega)
  have last : 176-80*i-63*g-48*f-35*e-24*d-15*c-8*b = 3*a := by omega
  dsimp only at hb
  rw [last] at hb
  have h3 : 3*a%3 = 0 := by omega
  have ha : 3*a/3 = a := by omega
  rw [h3, ha] at hb
  have ht : test a b c d e f g i = true := hb
  unfold test at ht
  dsimp only at ht
  have hr : (286-mass a b c d e f g i)/2 = R := by omega
  rw [hr] at ht
  split at ht
  · rename_i bad
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at bad
    omega
  exact of_decide_eq_true ht


end Seed135Profiles

-- Seed135Counts
namespace Seed135Frame
open Finset

lemma high_mass (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) (x : Fin 157) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) := by
  intro d
  let H := univ.filter (fun y : Fin 157 => y ≠ x ∧ ∀ L ∈ S, x ∈ L → y ∉ L)
  have he : ∀ y : Fin 157, (if d y ≤ 2 then 0 else d y) + (if y ∈ H then 6 else 0)
      ≤ d y + (if y ∈ H then 2*d y else 0) := by
    intro y
    by_cases hy : y ∈ H
    · have h : 2 ≤ d y := hole_delta_ge_two S hs hm hn hy
      rw [if_pos hy, if_pos hy]
      split <;> omega
    · rw [if_neg hy, if_neg hy]
      split <;> omega
  have h := sum_le_sum (s := univ) fun y _ => he y
  have hu : univ.filter (fun y => y ∈ H) = H := by ext; simp
  have size : H.card = 12*d x := holes_card S hs hm x
  have mass : ∑ y ∈ H, d y = d x*(34-d x) := hole_delta_sum S hc hs hm x
  have total : ∑ y, d y = 286 := sum_delta_eq S hc hs hm
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, hu, sum_const,
      smul_eq_mul, size, total, ← mul_sum, mass] at h
  omega

open Seed135Profiles

def freq (d : Fin 157 → ℕ) (j : ℕ) := (univ.filter (fun x => d x = j)).card

set_option maxHeartbeats 1000000 in
lemma by_value (d : Fin 157 → ℕ) (rangeD : ∀ x, d x ≤ 10 ∧ d x ≠ 1)
    (f : ℕ → ℕ) (hz : f 0 = 0) :
    ∑ x, f (d x) = f 2*freq d 2 + f 3*freq d 3 + f 4*freq d 4 +
      f 5*freq d 5 + f 6*freq d 6 + f 7*freq d 7 + f 8*freq d 8 +
      f 9*freq d 9 + f 10*freq d 10 := by
  have e (j : ℕ) : f j * freq d j = ∑ x, if d x = j then f j else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rfl
  simp_rw [e, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  obtain ⟨le,ne⟩ := rangeD x
  interval_cases d x <;> (first | contradiction | norm_num [hz])

set_option maxHeartbeats 2000000 in
theorem profile_of_incidence
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12) :
    let d := fun y : Fin 157 => 13 - (S.filter (y ∈ ·)).card
    let X := univ.filter (fun x => 3 ≤ d x)
    let q := ∑ x ∈ X, d x
    let n := X.card
    let D := det n q
    let T := den n q
    (∑ x ∈ X, d x ^ 2) = 176 + 2*q ∧ q*q ≤ n*(176+2*q) ∧
      0 < T ∧ 153*(12*D) ≤ 376*T ∧
      (2*T ≤ 12*D → 32 ≤ freq d 3 ∧
        freq d 5+freq d 6+freq d 7+freq d 8+freq d 9+freq d 10 ≤ 3) := by
  intro d X q n D T
  have rangeD (x) : d x ≤ 10 ∧ d x ≠ 1 := by
    refine ⟨delta_le_10 S hc hs hm hn x, ?_⟩
    have := hn x
    unfold d
    omega
  let a := freq d
  have total : 2*a 2 + mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) = 286 := by
    have h : ∑ x, d x = 286 := sum_delta_eq S hc hs hm
    have t := by_value d rangeD (fun i => i) rfl
    unfold mass a
    omega
  have eqn : n = count (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then 1 else 0) rfl
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at t
    norm_num [count,n,X,a] at t ⊢
    exact t
  have eqq : q = mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i else 0) rfl
    rw [← sum_filter] at t
    norm_num [mass,q,X,a] at t ⊢
    exact t
  have cost : 3*a 3 + 8*a 4 + 15*a 5 + 24*a 6 + 35*a 7 + 48*a 8 + 63*a 9 + 80*a 10 = 176 := by
    have h : ∑ x, d x ^ 2 = 748 := sum_delta_sq_eq S hc hs hm
    have t := by_value d rangeD (fun i => i^2) rfl
    change ∑ x, d x ^ 2 = _ at t
    norm_num at t
    unfold mass at total
    unfold a at total ⊢
    omega
  have ss : (∑ x ∈ X, d x ^ 2) = 176 + 2*q := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i^2 else 0) rfl
    rw [← sum_filter] at t
    rw [eqq]
    norm_num [X,mass,a] at cost t ⊢
    omega
  have ge (k : ℕ) (hk : a k ≠ 0) : q + 6*(12*k) ≤ 286+2*(k*(34-k)) := by
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hk : 0 < (univ.filter (fun x => d x = k)).card)
    have h := high_mass S hc hs hm hn x
    change (∑ y, if d y ≤ 2 then 0 else d y) + 6*(12*d x) ≤ 286+2*(d x*(34-d x)) at h
    have he (y) : (if d y ≤ 2 then 0 else d y) = if 3 ≤ d y then d y else 0 := by split <;> split <;> omega
    simp_rw [he] at h
    rw [← sum_filter, (mem_filter.mp hx).2] at h
    exact h
  have h := bounds cost total
  rw [← eqq] at total
  have r := h (fun p => by have := ge 7 p; norm_num at this; omega)
    (fun p => by have := ge 8 p; norm_num at this; omega)
    (fun p => by have := ge 9 p; norm_num at this; omega)
    (fun p => by have := ge 10 p; norm_num at this; omega)
  unfold T D
  rw [eqn,eqq]
  exact ⟨by rw [← eqq]; exact ss, r.1,r.2.1,r.2.2.2.1,r.2.2.2.2.2.2.2.2.1⟩

end Seed135Frame

-- Seed136Companions

/- The order-12 incidence argument for third-integral shifts in EXTEND136.md.
   P and M are the two shift classes. K consists of the positive shifts of
   deficit three. No geometry beyond the explicit hypotheses is used. -/
namespace Seed136Companions
open Finset

variable {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {P M K : Finset α}

def degree (S : Finset (Finset α)) (x : α) : ℕ := (S.filter (x ∈ ·)).card

/-- The blocks through x cannot reuse any companion outside x. -/
lemma incidence_le
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    {x : α} {A : Finset α} (hx : x ∉ A) :
    ∑ b ∈ S.filter (x ∈ ·), (b ∩ A).card ≤ A.card := by
  classical
  have hd : ((S.filter (x ∈ ·)) : Set (Finset α)).PairwiseDisjoint
      fun b => b ∩ A := by
    intro b hb c hc hbc
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    obtain ⟨hc', xc⟩ := mem_filter.mp hc
    apply disjoint_left.mpr
    intro y hy hy'
    have h := card_eq_one_iff_existsUnique.mp (meet b hb' c hc' hbc)
    have eq : y = x := h.unique
      (mem_inter.mpr ⟨(mem_inter.mp hy).1, (mem_inter.mp hy').1⟩)
      (mem_inter.mpr ⟨xb, xc⟩)
    exact hx (eq ▸ (mem_inter.mp hy).2)
  rw [← card_biUnion hd]
  exact card_le_card (by
    intro y hy
    obtain ⟨b, _, h⟩ := mem_biUnion.mp hy
    exact (mem_inter.mp h).2)

/-- A block through x either meets M or contains two other positive
    companions. The special set K can also be chosen to be just {x}. -/
lemma companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    {x : α} (hx : x ∈ K) :
    2 * degree S x + K.card ≤ 2 * M.card + P.card := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have hp := incidence_le (x := x) (A := P \ K) meet
    (fun h => (mem_sdiff.mp h).2 hx)
  have h : ∑ _b ∈ S.filter (x ∈ ·), 2 ≤
      ∑ b ∈ S.filter (x ∈ ·), (2 * (b ∩ M).card + (b ∩ (P \ K)).card) := by
    apply sum_le_sum
    intro b hb
    obtain ⟨hb', xb⟩ := mem_filter.mp hb
    have hs := shift b hb'
    have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
    have ha := apart b hb'
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
  rw [card_sdiff_of_subset sub] at hp
  have hsub := card_le_card sub
  unfold degree
  omega

/-- Ten old blocks through a special point and nine negatives give a
    block avoiding M. Both remaining positives must be on that block. -/
lemma pair_block
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (kp : (P \ K).card = 2) (mc : M.card = 9)
    {x : α} (hx : x ∈ K) (deg : degree S x = 10) :
    ∃ b ∈ S, x ∈ b ∧ P \ K ⊆ b := by
  have hm := incidence_le meet (disjoint_left.mp dis (sub hx))
  have he : ∃ b ∈ S.filter (x ∈ ·), (b ∩ M).card = 0 := by
    by_contra! h
    have hle : ∑ _b ∈ S.filter (x ∈ ·), 1 ≤ ∑ b ∈ S.filter (x ∈ ·), (b ∩ M).card :=
      sum_le_sum fun b hb => Nat.one_le_iff_ne_zero.mpr (h b hb)
    rw [sum_const, smul_eq_mul, mul_one] at hle
    unfold degree at deg
    omega
  obtain ⟨b, hb, he⟩ := he
  obtain ⟨hb', xb⟩ := mem_filter.mp hb
  refine ⟨b,hb',xb,?_⟩
  have hs := shift b hb'
  have hpos : 0 < (b ∩ P).card := card_pos.mpr ⟨x, mem_inter.mpr ⟨xb, sub hx⟩⟩
  have ha := apart b hb'
  have heq : b ∩ (P \ K) = P \ K := by
    apply eq_of_subset_of_card_le inter_subset_right
    have hdiff : b ∩ (P \ K) = (b ∩ P) \ (b ∩ K) := by ext; simp; tauto
    rw [hdiff, card_sdiff_of_subset (inter_subset_inter (Subset.refl b) sub)]
    omega
  exact fun y hy => (mem_inter.mp (heq.symm ▸ hy : y ∈ b ∩ (P \ K))).1

theorem no_four_special
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, degree S x = 10)
    (kc : K.card = 4) (pc : P.card = 6) (mc : M.card = 9) : False := by
  have kp : (P \ K).card = 2 := by rw [card_sdiff_of_subset sub, kc, pc]
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < K.card by omega)
  obtain ⟨b,hb,xb,hbp⟩ := pair_block meet shift dis sub apart kp mc hx (special x hx)
  obtain ⟨c,hc,yc,hcp⟩ := pair_block meet shift dis sub apart kp mc hy (special y hy)
  have eq : b = c := by
    by_contra hne
    have hle := card_le_card (subset_inter hbp hcp)
    rw [meet b hb c hc hne, kp] at hle
    omega
  subst c
  have hgt : 1 < (b ∩ K).card :=
    one_lt_card.mpr ⟨x, mem_inter.mpr ⟨xb,hx⟩, y, mem_inter.mpr ⟨yc,hy⟩, hxy⟩
  exact (not_lt.mpr (apart b hb)) hgt

/-- Each point needs distinct companions, including those of larger
    deficit. Every block contains at most one copy of the point. -/
lemma point_companions
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) {x : α} (hx : x ∈ P) :
    2 * degree S x + 1 ≤ 2 * M.card + P.card := by
  have hsub : ({x} : Finset α) ⊆ P := singleton_subset_iff.mpr hx
  have ha : ∀ b ∈ S, (b ∩ ({x} : Finset α)).card ≤ 1 := fun b _ => by
    simpa using card_le_card (inter_subset_right (s₁ := b) (s₂ := ({x} : Finset α)))
  simpa using companions meet shift dis hsub ha (mem_singleton_self x)

def cost (S : Finset (Finset α)) (x : α) : ℕ :=
  (13 - degree S x) * (11 - degree S x)

/-- Six points on at most five blocks each would exceed the entire
    deficit budget for 136 blocks. -/
lemma few_low_degree {A U : Finset α}
    (budget : ∑ x ∈ U, cost S x ≤ 147)
    (sub : A ⊆ U) (low : ∀ x ∈ A, degree S x ≤ 5) : A.card ≤ 3 := by
  have h : ∑ _x ∈ A, 48 ≤ ∑ x ∈ A, cost S x := by
    apply sum_le_sum
    intro x hx
    have hx' := low x hx
    exact Nat.mul_le_mul (show 8 ≤ 13 - degree S x by omega)
      (show 6 ≤ 11 - degree S x by omega)
  have hu := sum_le_sum_of_subset (f := cost S) sub
  rw [sum_const, smul_eq_mul] at h
  omega

/-- Under the two budget bounds, separation of deficit-three
    positives rules out every nonempty pair of fractional classes. -/
theorem no_shifts
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (shift : ∀ b ∈ S, (b ∩ P).card % 3 = (b ∩ M).card % 3)
    (dis : Disjoint P M) (sub : K ⊆ P)
    (apart : ∀ b ∈ S, (b ∩ K).card ≤ 1)
    (special : ∀ x ∈ K, degree S x = 10)
    (bound : K.card ≤ 4) (pc : P.card % 3 = 0) (mc : M.card % 3 = 0)
    (weight : 20 * (P.card + M.card) ≤ 180 + 36 * K.card)
    (lower : ∀ x ∈ P ∪ M, 4 ≤ degree S x)
    (budget : ∑ x ∈ P ∪ M, cost S x ≤ 147) : P.card + M.card = 0 := by
  by_cases hk : 0 < K.card
  · obtain ⟨x,hx⟩ := card_pos.mp hk
    have h := companions meet shift dis sub apart hx
    rw [special x hx] at h
    have hsub := card_le_card sub
    exact (no_four_special meet shift dis sub apart special (by omega) (by omega)
      (by omega)).elim
  have hp := fun x hx => point_companions meet shift dis (x := x) hx
  have hm := fun x hx =>
    point_companions meet (fun b hb => (shift b hb).symm) dis.symm (x := x) hx
  have ps : P.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_left
    intro x hx
    have h' := hp x hx
    omega
  have ms : M.card ≤ 3 := by
    by_contra! h
    apply not_le_of_gt h
    apply few_low_degree budget subset_union_right
    intro x hx
    have h' := hm x hx
    omega
  have total : (P ∪ M).card ≤ 3 := by
    apply few_low_degree budget (Subset.refl _)
    intro x hx
    rcases mem_union.mp hx with h|h
    · have h' := hp x h
      omega
    · have h' := hm x h
      omega
  rw [card_union_of_disjoint dis] at total
  by_contra hne
  obtain ⟨x,hx⟩ := card_pos.mp
    (show 0 < (P ∪ M).card by rw [card_union_of_disjoint dis]; omega)
  have hmin := lower x hx
  rcases mem_union.mp hx with h|h
  · have h' := hp x h
    omega
  · have h' := hm x h
    omega

end Seed136Companions

-- Seed135Support

/- At deficiency 22 any nonempty support meeting no old block once
   has a point of deficit at most five. -/
namespace Seed135
open Finset

theorem small_deficit {α : Type*} [DecidableEq α]
    (S : Finset (Finset α)) (F : Finset α) (d : α → ℕ)
    (hne : F.Nonempty)
    (meet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (deg : ∀ x ∈ F, d x + (S.filter (x ∈ ·)).card = 13)
    (upper : ∀ x ∈ F, d x ≤ 10)
    (budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176)
    (support : ∀ b ∈ S, (b ∩ F).card ≠ 1) :
    ∃ x ∈ F, d x ≤ 5 := by
  obtain ⟨x,hx,hmin⟩ := exists_min_image F d hne
  refine ⟨x,hx,?_⟩
  by_contra! h
  have needed : (S.filter (x ∈ ·)).card ≤ (F.erase x).card := by
    apply le_trans _ (Seed136Companions.incidence_le meet (notMem_erase x F))
    calc
      _ = ∑ _b ∈ S.filter (x ∈ ·), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb,hxb⟩ := mem_filter.mp hb
        have pos := card_pos.mpr (show (b ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨hxb,hx⟩⟩)
        have diff : b ∩ F.erase x = (b ∩ F).erase x := by ext; simp; tauto
        rw [diff,card_erase_of_mem (mem_inter.mpr ⟨hxb,hx⟩)]
        have := support b hb
        omega
  rw [card_erase_of_mem hx] at needed
  have hpos := card_pos.mpr hne
  have hd := deg x hx
  have hu := upper x hx
  have cost : (14 - d x) * (d x * (d x - 2)) ≤ 176 := by
    calc
      _ ≤ F.card * (d x * (d x - 2)) := Nat.mul_le_mul_right _ (by omega)
      _ = ∑ _y ∈ F, d x * (d x - 2) := by simp
      _ ≤ _ := le_trans (sum_le_sum (fun y hy =>
        Nat.mul_le_mul (hmin y hy) (Nat.sub_le_sub_right (hmin y hy) 2))) budget
  interval_cases d x <;> norm_num at cost

end Seed135

-- Seed135Fraction

/- Exclude a nonintegral coordinate when every fractional column costs at
   least a quarter of the number of used axes in squared norm. -/
namespace Seed135Frame
open Finset

lemma fraction_support (z : Fin 157 → ℝ) (b : Finset (Fin 157))
    (line : ∑ x ∈ b, z x = 1) (F : Finset (Fin 157))
    (hf : ∀ x, x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ)) :
    (b ∩ F).card ≠ 1 := by
  classical
  intro h
  obtain ⟨x,hx,uniq⟩ := card_eq_one_iff_existsUnique.mp h
  obtain ⟨hb,hFx⟩ := mem_inter.mp hx
  have others : ∀ y ∈ b.erase x, ∃ k : ℤ, z y = (k : ℝ) := by
    intro y hy
    obtain ⟨ne,mem⟩ := mem_erase.mp hy
    by_contra bad
    exact ne (uniq y (mem_inter.mpr ⟨mem,(hf y).mpr bad⟩))
  choose! k hk using others
  apply (hf x).mp hFx
  refine ⟨1 - ∑ y ∈ b.erase x, k y, ?_⟩
  rw [← add_sum_erase _ _ hb, sum_congr rfl hk] at line
  push_cast
  linarith

theorem fraction_small
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (z : Fin 157 → ℝ) (lines : ∀ b ∈ S, ∑ x ∈ b, z x = 1)
    (m : ℕ) (lo : 20 ≤ m)
    (half : ∀ x, (¬ ∃ k : ℤ, z x = (k:ℝ)) → m ≤ 4*(13 - (S.filter (x ∈ ·)).card))
    (few : m = 20 → 32 ≤ freq (fun x => 13 - (S.filter (x ∈ ·)).card) 3) :
    ∀ x, ∃ k : ℤ, z x = (k:ℝ) := by
  classical
  intro w
  by_contra hw
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let F := univ.filter (fun x => ¬ ∃ k : ℤ, z x = (k : ℝ))
  have hf (x) : x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ) := by simp only [F, mem_filter, mem_univ, true_and]
  have nonempty : F.Nonempty := ⟨w,(hf w).mpr hw⟩
  have support (b) (hb : b ∈ S) := fraction_support z b (lines b hb) F hf
  have deg (x) (_ : x ∈ F) : d x + (S.filter (x ∈ ·)).card = 13 :=
    Nat.sub_add_cancel (deg_le_13 S hs hm x)
  have high (x) (hx : x ∈ F) : m ≤ 4 * d x := half x ((hf x).mp hx)
  have total : ∑ x, d x * (d x - 2) = 176 := by
    have h : (∑ x, ((d x * (d x - 2) : ℕ) : ℤ)) = 176 := by
      rw [← sum_delta_excess_eq S hc hs hm]
      apply sum_congr rfl
      intro x _
      change ((d x * (d x - 2) : ℕ) : ℤ) = (d x : ℤ) * ((d x : ℤ)-2)
      by_cases h0 : d x = 0
      · simp [h0]
      have hx := hn x
      have h2 : 2 ≤ d x := by unfold d at *; omega
      rw [Nat.cast_mul,Nat.cast_sub h2]
      norm_num
    exact_mod_cast h
  have budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176 :=
    le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
  obtain ⟨x,hx,small⟩ := Seed135.small_deficit S F d nonempty hm deg
    (fun y _ => delta_le_10 S hc hs hm hn y) budget support
  have hmx := high x hx
  have triples : 32 ≤ freq d 3 := few (by omega)
  have needed : (S.filter (x ∈ ·)).card ≤ (F.erase x).card := by
    apply le_trans _ (Seed136Companions.incidence_le hm (notMem_erase x F))
    calc
      _ = ∑ _b ∈ S.filter (x ∈ ·), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb,hxb⟩ := mem_filter.mp hb
        have pos := card_pos.mpr (show (b ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨hxb,hx⟩⟩)
        have diff : b ∩ F.erase x = (b ∩ F).erase x := by ext; simp only [mem_inter, mem_erase, and_left_comm]
        rw [diff,card_erase_of_mem (mem_inter.mpr ⟨hxb,hx⟩)]
        have := support b hb
        omega
  rw [card_erase_of_mem hx] at needed
  have hxdeg := deg x hx
  have both : 15 * F.card + 3 * freq d 3 ≤ 176 := by
    calc
      _ = ∑ y, ((if y ∈ F then 15 else 0) + (if d y = 3 then 3 else 0)) := by
        have hu : univ.filter (fun y => y ∈ F) = F := by ext; simp
        rw [sum_add_distrib, ← sum_filter, ← sum_filter, hu, sum_const, sum_const,
          smul_eq_mul, smul_eq_mul]
        unfold freq
        ring
      _ ≤ _ := by
        rw [← total]
        apply sum_le_sum
        intro y _
        by_cases hy : y ∈ F
        · have hv := high y hy
          have h5 : 5 ≤ d y := by omega
          rw [if_pos hy, if_neg (show d y ≠ 3 by omega)]
          exact Nat.mul_le_mul h5 (show 3 ≤ d y - 2 by omega)
        · rw [if_neg hy]
          split
          · rename_i h3
            norm_num [h3]
          · simp
  omega

end Seed135Frame

-- Seed135CutSupport

namespace Seed135Frame
open Finset

/-- A nonempty fractional support contains a point of deficit at most five.
Each of its at least eight incident lines requires a distinct companion. -/
lemma cut_support
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hn : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (z : Fin 157 → ℝ) (lines : ∀ b ∈ S, ∑ x ∈ b, z x = 1)
    (F : Finset (Fin 157)) (hf : ∀ x, x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ))
    (hne : F.Nonempty) : 9 ≤ F.card := by
  classical
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have support (b) (hb : b ∈ S) := fraction_support z b (lines b hb) F hf
  have deg (x) (_ : x ∈ F) : d x + (S.filter (x ∈ ·)).card = 13 :=
    Nat.sub_add_cancel (deg_le_13 S hs hm x)
  have total : ∑ x, d x * (d x - 2) = 176 := by
    have h : (∑ x, ((d x * (d x - 2) : ℕ) : ℤ)) = 176 := by
      rw [← sum_delta_excess_eq S hc hs hm]
      apply sum_congr rfl
      intro x _
      change ((d x * (d x - 2) : ℕ) : ℤ) = (d x : ℤ) * ((d x : ℤ)-2)
      by_cases h0 : d x = 0
      · simp [h0]
      have hx := hn x
      have h2 : 2 ≤ d x := by unfold d at *; omega
      rw [Nat.cast_mul,Nat.cast_sub h2]
      norm_num
    exact_mod_cast h
  have budget : ∑ x ∈ F, d x * (d x - 2) ≤ 176 :=
    le_trans (sum_le_sum_of_subset (subset_univ F)) total.le
  obtain ⟨x,hx,small⟩ := Seed135.small_deficit S F d hne hm deg
    (fun y _ => delta_le_10 S hc hs hm hn y) budget support
  have needed : (S.filter (x ∈ ·)).card ≤ (F.erase x).card := by
    apply le_trans _ (Seed136Companions.incidence_le hm (notMem_erase x F))
    calc
      _ = ∑ _b ∈ S.filter (x ∈ ·), (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb,hxb⟩ := mem_filter.mp hb
        have pos := card_pos.mpr (show (b ∩ F).Nonempty from ⟨x,mem_inter.mpr ⟨hxb,hx⟩⟩)
        have diff : b ∩ F.erase x = (b ∩ F).erase x := by ext; simp only [mem_inter, mem_erase, and_left_comm]
        rw [diff,card_erase_of_mem (mem_inter.mpr ⟨hxb,hx⟩)]
        have := support b hb
        omega
  rw [card_erase_of_mem hx] at needed
  have hxdeg := deg x hx
  omega

end Seed135Frame

-- Seed135CutMod

namespace Seed135Frame
open Finset

/-- After clearing halves, each nonintegral entry contributes one modulo
four to the squared length. Every other entry contributes zero. -/
lemma cut_mod (z : Fin 157 → ℝ) (F : Finset (Fin 157))
    (hf : ∀ x, x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k : ℝ))
    (half : ∀ x ∈ F, ∃ k : ℤ, 2*z x = ((2*k+1 : ℤ) : ℝ))
    (sq : ∑ x, z x * z x = 13) (lo : 9 ≤ F.card) : 12 ≤ F.card := by
  have term (x) : ∃ n : ℤ, 4 * (z x * z x) =
      4 * (n : ℝ) + if x ∈ F then 1 else 0 := by
    by_cases h : x ∈ F
    · obtain ⟨k, hk⟩ := half x h
      refine ⟨k*k + k, ?_⟩
      rw [if_pos h]
      push_cast at hk ⊢
      linear_combination (2 * z x + (2 * (k : ℝ) + 1)) * hk
    · obtain ⟨k, hk⟩ := not_not.mp (mt (hf x).mpr h)
      refine ⟨k*k, ?_⟩
      rw [if_neg h, hk, Int.cast_mul, add_zero]
  choose n hn using term
  have tot := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => hn x)
  rw [← mul_sum, sq, sum_add_distrib, ← mul_sum, sum_boole] at tot
  have count : univ.filter (fun x => x ∈ F) = F := by ext; simp
  rw [count] at tot
  have eq : (4 : ℤ) * 13 = 4 * (∑ x, n x) + (F.card : ℤ) := by exact_mod_cast tot
  omega

end Seed135Frame

-- Seed135CutCapacity

namespace Seed135Frame
open Finset
open scoped Classical

def unit_witness (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157)) (v : EuclideanSpace ℝ (Fin 157)) : Prop :=
  ∃ w ∈ V, inner ℝ w w = 1 ∧ inner ℝ w v = 1 ∧
    ∀ x, ∃ k : ℤ, inner ℝ w (u x) = (k : ℝ)

/-- Either a single axis gives a certificate directly, or a nonempty
fractional support pays the full cost in the edge bound. -/
theorem frame_capacity {m : ℕ}
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (noUnit : ¬ unit_witness V u v0)
    (R : Finset (Fin 157)) (a b : ↥R → Fin m) (hm : 6 ≤ m) (hab : ∀ r, a r ≠ b r)
    (f : Fin m → EuclideanSpace ℝ (Fin 157))
    (mem : ∀ i, f i ∈ V)
    (orth : ∀ i j, inner ℝ (f i) (f j) = if i = j then 1 else 0)
    (gen : ∀ r : ↥R, u r.val = f (a r) + f (b r))
    (one : ∀ i, inner ℝ (f i) v0 = 1)
    (dich : ∀ x, (∀ i, ∃ k : ℤ, inner ℝ (f i) (u x) = (k : ℝ)) ∨
      (∀ i, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = ((2 * k + 1 : ℤ):ℝ))) :
    8*R.card ≤ m*(m+8) := by
  let j : Fin m := ⟨0,by omega⟩
  let z (x : Fin 157) := inner ℝ (f j) (u x)
  let F := univ.filter fun x => ¬ ∃ k : ℤ, z x = (k:ℝ)
  have hf (x) : x ∈ F ↔ ¬ ∃ k : ℤ, z x = (k:ℝ) := by
    simp only [F,mem_filter,mem_univ,true_and]
  have ne : F.Nonempty := by
    by_contra empty
    apply noUnit
    refine ⟨f j,mem j,by rw [orth, if_pos rfl],one j,?_⟩
    intro x
    by_contra bad
    exact empty ⟨x,(hf x).mpr bad⟩
  have line (L) (hL : L ∈ S) : ∑ x ∈ L, z x = 1 := by
    unfold z
    rw [← inner_sum,lines L hL,one]
  have lo := cut_support S hcard hsize hmeet hdeg12 z line F hf ne
  have half (x) (hx : x ∈ F) : ∀ i, ∃ k : ℤ, 2 * inner ℝ (f i) (u x) = ((2*k+1:ℤ):ℝ) :=
    (dich x).resolve_left fun h => (hf x).mp hx (h j)
  have sq : ∑ x, z x * z x = 13 := by
    unfold z
    rw [htight _ (mem j) _ (mem j),orth,if_pos rfl,one]
    norm_num
  have size := cut_mod z F hf (fun x hx => half x hx j) sq lo
  have whole (x) (hx : x ∉ F) : ∀ i, ∃ k : ℤ, inner ℝ (f i) (u x) = (k:ℝ) := by
    apply (dich x).resolve_right
    intro h
    apply hx
    apply (hf x).mpr
    rintro ⟨k,hk⟩
    obtain ⟨t,ht⟩ := h j
    unfold z at hk
    rw [hk] at ht
    have eq : 2*k = 2*t+1 := by exact_mod_cast ht
    omega
  obtain ⟨ys,yy,ps⟩ := cut_moments V u v0 hsum htight f mem orth one
  refine cut_cost R F (fun x i => inner ℝ (f i) (u x)) hm size half whole ?_ ys yy ps
  intro x hx
  let r : ↥R := ⟨x,hx⟩
  refine ⟨a r,b r,hab r,fun i => ?_⟩
  change inner ℝ (f i) (u r.val) = _
  rw [gen,inner_add_right,orth,orth]

end Seed135Frame

-- Seed135CutNine

namespace Seed135Frame
open Finset
open scoped Classical

theorem cut_nine
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (noUnit : ¬ unit_witness V u v0)
    (R : Finset (Fin 157))
    (cl : cut_closed u (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)) R)
    (ne : R.Nonempty) (conn : cut_connected u R) :
    9 ≤ Module.finrank ℝ (cut_space u R) := by
  by_contra! small
  have roots (r) (hr : r ∈ R) := (mem_filter.mp (cl.1 hr)).2
  obtain ⟨m,a,b,_,lo,_,excess,_,hab,f,mem,orth,gen,one,dich⟩ :=
    small_axes S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum htight
      R ne roots (fun r hr s hs => cl.2 r hr s (mem_filter.mpr ⟨mem_univ _,hs⟩)) conn small
  exact (not_le_of_gt excess) (frame_capacity S hcard hsize hmeet hdeg12 V u v0 hsum htight
    lines noUnit R a b lo hab f mem orth gen one dich)

/-- In a disconnected frame without an integral unit, both sides are
connected and their ranks lie between nine and thirteen. -/
theorem frame_split
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (noUnit : ¬ unit_witness V u v0)
    (dim : Module.finrank ℝ V = 22) (hv : v0 ∈ V)
    (disc : ¬ cut_connected u (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))) :
    let Q := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
    ∃ A B : Finset (Fin 157), A ∪ B = Q ∧ Disjoint A B ∧
      A.Nonempty ∧ B.Nonempty ∧ cut_closed u Q A ∧ cut_closed u Q B ∧
      cut_connected u A ∧ cut_connected u B ∧
      let W := cut_space u A
      let T := cut_space u B
      (∀ x ∈ W, ∀ y ∈ T, inner ℝ x y = 0) ∧
      (9 ≤ Module.finrank ℝ W ∧ Module.finrank ℝ W ≤ 13) ∧
      (9 ≤ Module.finrank ℝ T ∧ Module.finrank ℝ T ≤ 13) ∧
      Module.finrank ℝ W + Module.finrank ℝ T ≤ 22 ∧
      cut_mass W v0 + cut_mass T v0 ≤ 22 ∧
      (Module.finrank ℝ W + Module.finrank ℝ T = 22 → cut_mass W v0 + cut_mass T v0 = 22) := by
  exact two_components u _ V v0 dim huV hv hvv
    (cut_nine S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum htight
      lines noUnit) disc

end Seed135Frame

-- Seed135CutSides

namespace Seed135Frame
open Finset

/-- Counting across a bipartition counts one endpoint per root.
    All neighbors of a vertex lie on the other side. -/
lemma cut_sides {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (A B : Finset (Fin m)) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (cross : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = R.card ∧
    (∀ x ∈ A, (B.filter (G.Adj x)).card = G.degree x) ∧
    (∀ y ∈ B, (A.filter (fun x => G.Adj x y)).card = G.degree y) := by
  have left (x) (hx : x ∈ A) : (B.filter (G.Adj x)).card = G.degree x := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    rw [mem_filter, G.mem_neighborFinset]
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    exact ((cross x y h).resolve_right fun hb => disjoint_left.mp hd hx hb.1).2
  have right (y) (hy : y ∈ B) : (A.filter (fun x => G.Adj x y)).card = G.degree y := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_filter, G.mem_neighborFinset]
    refine ⟨fun h => h.2.symm, fun h => ⟨?_,h.symm⟩⟩
    exact ((cross x y h.symm).resolve_right fun ha => disjoint_left.mp hd ha.2 hy).1
  refine ⟨?_,left,right⟩
  have swap : (∑ x ∈ A, (B.filter (G.Adj x)).card) =
      ∑ y ∈ B, (A.filter (fun x => G.Adj x y)).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  have count := cut_count R a b G hab dist hG
  rw [← hu, sum_union hd, ← sum_congr (s₁ := A) rfl left,
    ← sum_congr (s₁ := B) rfl right, ← swap] at count
  omega

end Seed135Frame

-- Seed135Degree

/- Final degree bounds for the disconnected order-12 case at 135.
   The sides may be finite subsets of different ambient types.
   Count each edge once at its left endpoint. -/
namespace Seed135
open Finset

section
variable {α β : Type*} (L : Finset α) (R : Finset β)
    (E : α → β → Prop) [DecidableRel E]

theorem edges_le_product :
    (∑ x ∈ L, (R.filter (E x)).card) ≤ L.card * R.card := by
  calc
    _ ≤ ∑ _x ∈ L, R.card := sum_le_sum (fun x _ => card_filter_le _ _)
    _ = _ := by simp

/-- If there is a full row, every column has degree at most 11 minus
    the row length. Otherwise each row omits at least one entry. -/
theorem saturation_bound
    (upper : ∀ x ∈ L, ∀ y ∈ R, E x y →
      (R.filter (E x)).card + (L.filter (fun z => E z y)).card ≤ 11) :
    (∑ x ∈ L, (R.filter (E x)).card) ≤ L.card * (R.card - 1) ∨
    (∑ x ∈ L, (R.filter (E x)).card) ≤ R.card * (11 - R.card) := by
  by_cases h : ∃ x ∈ L, (R.filter (E x)).card = R.card
  · right
    obtain ⟨x,hx,full⟩ := h
    have row := eq_of_subset_of_card_le (filter_subset (E x) R) full.ge
    have swap : (∑ x ∈ L, (R.filter (E x)).card) =
        ∑ y ∈ R, (L.filter (fun z => E z y)).card := by
      calc
        _ = ∑ x ∈ L, ∑ y ∈ R, if E x y then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro x _
          rw [← sum_filter]
          simp
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro y _
          rw [← sum_filter]
          simp
    rw [swap]
    calc
      _ ≤ ∑ _y ∈ R, (11 - R.card) := by
        apply sum_le_sum
        intro y hy
        have hxy : E x y := (mem_filter.mp (row.symm ▸ hy : y ∈ R.filter (E x))).2
        have := upper x hx y hy hxy
        omega
      _ = _ := by simp
  · left
    push Not at h
    calc
      _ ≤ ∑ _x ∈ L, (R.card - 1) := by
        apply sum_le_sum
        intro x hx
        have := h x hx
        have := card_filter_le R (E x)
        omega
      _ = _ := by simp

/-- On 5+6 vertices a missing entry forces the other four rows to
    be full, since each meets its column and hence needs degree six. -/
theorem degree_eleven
    (hl : L.card = 5) (hr : R.card = 6)
    (left : ∀ x ∈ L, ∃ y ∈ R, E x y)
    (right : ∀ y ∈ R, ∃ x ∈ L, E x y)
    (lower : ∀ x ∈ L, ∀ y ∈ R, E x y →
      10 ≤ (R.filter (E x)).card + (L.filter (fun z => E z y)).card) :
    29 ≤ ∑ x ∈ L, (R.filter (E x)).card := by
  classical
  by_cases h : ∀ x ∈ L, ∀ y ∈ R, E x y
  · have full : ∀ x ∈ L, (R.filter (E x)).card = 6 := by
      intro x hx
      rw [filter_true_of_mem (h x hx),hr]
    rw [sum_congr rfl full]
    simp [hl]
  push Not at h
  obtain ⟨x,hx,y,hy,missing⟩ := h
  obtain ⟨a,ha,hay⟩ := right y hy
  obtain ⟨b,hb,hxb⟩ := left x hx
  have xdeg : 5 ≤ (R.filter (E x)).card := by
    have := lower x hx b hb hxb
    have := card_filter_le L (fun z => E z b)
    omega
  have ys : L.filter (fun z => E z y) = L.erase x := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨hz,hzy⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hz⟩
    · rw [card_erase_of_mem hx]
      have := lower a ha y hy hay
      have := card_filter_le R (E a)
      omega
  have others : ∀ z ∈ L.erase x, 6 ≤ (R.filter (E z)).card := by
    intro z hz
    obtain ⟨hzL,hzy⟩ := mem_filter.mp (ys.symm ▸ hz : z ∈ L.filter (fun t => E t y))
    have hd := lower z hzL y hy hzy
    rw [ys,card_erase_of_mem hx] at hd
    omega
  rw [← add_sum_erase _ _ hx]
  have hs := sum_le_sum others
  rw [sum_const, smul_eq_mul,card_erase_of_mem hx] at hs
  omega
/-- This single bound suffices for all three A(10)+A(12) cases
    and both D(10)+A(12) cases, since the smaller component has ≤25 edges. -/
theorem degree_twelve
    (shape : (L.card = 5 ∧ R.card = 7) ∨ (L.card = 6 ∧ R.card = 6))
    (upper : ∀ x ∈ L, ∀ y ∈ R, E x y →
      (R.filter (E x)).card + (L.filter (fun z => E z y)).card ≤ 11)
    {other : ℕ} (cap : other ≤ 25) :
    other + (∑ x ∈ L, (R.filter (E x)).card) < 57 := by
  have h := saturation_bound L R E upper
  rcases shape with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at h <;> omega

/-- The D(9) component has at most 19 edges. -/
theorem degree_thirteen
    (hl : L.card = 6) (hr : R.card = 7)
    (upper : ∀ x ∈ L, ∀ y ∈ R, E x y →
      (R.filter (E x)).card + (L.filter (fun z => E z y)).card ≤ 11)
    {other : ℕ} (cap : other ≤ 19) :
    other + (∑ x ∈ L, (R.filter (E x)).card) < 57 := by
  have h := saturation_bound L R E upper
  rw [hl,hr] at h
  omega
end

theorem paired_eleven {α β γ δ : Type*}
    (L : Finset α) (R : Finset β) (E : α → β → Prop) [DecidableRel E]
    (hl : L.card = 5) (hr : R.card = 6)
    (left : ∀ x ∈ L, ∃ y ∈ R, E x y)
    (right : ∀ y ∈ R, ∃ x ∈ L, E x y)
    (lower : ∀ x ∈ L, ∀ y ∈ R, E x y →
      10 ≤ (R.filter (E x)).card + (L.filter (fun z => E z y)).card)
    (P : Finset γ) (Q : Finset δ) (F : γ → δ → Prop) [DecidableRel F]
    (hp : P.card = 5) (hq : Q.card = 6)
    (p : ∀ x ∈ P, ∃ y ∈ Q, F x y)
    (q : ∀ y ∈ Q, ∃ x ∈ P, F x y)
    (other : ∀ x ∈ P, ∀ y ∈ Q, F x y →
      10 ≤ (Q.filter (F x)).card + (P.filter (fun z => F z y)).card) :
    57 < (∑ x ∈ L, (R.filter (E x)).card) + ∑ x ∈ P, (Q.filter (F x)).card := by
  have := degree_eleven L R E hl hr left right lower
  have := degree_eleven P Q F hp hq p q other
  omega

/-- For 57 roots, only four units of d(d−3) remain after removing
    the roots. Each unit above three costs at least four. This proves
    the endpoint bounds directly without classifying the full profile. -/
theorem root_neighborhood {α : Type*} [Fintype α]
    (d : α → ℕ) (H : Finset α)
    (none : ∀ x, d x ≠ 1)
    (mass : ∑ x, d x = 286)
    (cost : ∑ x, (d x : ℤ) * ((d x : ℤ) - 2) = 176)
    (roots : (univ.filter (fun x => d x = 2)).card = 57)
    (size : H.card = 24) (weight : ∑ x ∈ H, d x = 64)
    (le : ∀ x ∈ H, 2 ≤ d x) :
    8 ≤ (H.filter (fun x => d x = 2)).card ∧
      (H.filter (fun x => d x = 2)).card ≤ 9 := by
  let r : α → ℤ := fun x => if d x = 2 then 1 else 0
  have rs (U : Finset α) : ∑ x ∈ U, r x = ((U.filter (fun x => d x = 2)).card : ℤ) := by
    unfold r
    rw [← sum_filter]
    simp
  let c (x : α) := (d x : ℤ) * ((d x : ℤ) - 2) - d x + 2 * r x
  have total : ∑ x, c x = 4 := by
    have hmass : ∑ x, (d x : ℤ) = 286 := by exact_mod_cast mass
    unfold c
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, rs, hmass, cost, roots]
    norm_num
  have bound : ∑ x ∈ H, c x ≤ 4 := by
    rw [← total]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ H)
    intro x _ _
    unfold c r
    have hx := none x
    split
    · rename_i he
      norm_num [he]
    · have hz : d x = 0 ∨ 3 ≤ (d x : ℤ) := by omega
      rcases hz with he | he
      · simp [he]
      · nlinarith
  have low : 0 ≤ ∑ x ∈ H, ((d x : ℤ) - 3 + r x) := by
    apply sum_nonneg
    intro x hx
    have := le x hx
    unfold r
    split <;> omega
  have high : 4 * (∑ x ∈ H, ((d x : ℤ) - 3 + r x)) ≤ 4 := by
    apply le_trans _ bound
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have := le x hx
    unfold c r
    split
    · rename_i he
      norm_num [he]
    · have hz : d x = 3 ∨ 4 ≤ (d x : ℤ) := by omega
      rcases hz with he | he
      · norm_num [he]
      · nlinarith
  have hw : ∑ x ∈ H, (d x : ℤ) = 64 := by exact_mod_cast weight
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, size, rs, hw] at low high
  omega

end Seed135

-- Seed135CutSideBounds

namespace Seed135Frame
open Finset

/-- Convert endpoint degree estimates on the support graph into bounds
    on the original number of roots. The smaller side is listed first. -/
lemma cut_side_bounds {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (A B : Finset (Fin m)) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (cross : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (order : A.card ≤ B.card) (active : ∀ i, ∃ r, i = a r ∨ i = b r)
    (lo : ∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y) (pos : 0 < m) :
    0 < A.card ∧ R.card ≤ A.card * B.card ∧
    (A.card = 5 → B.card = 6 → 29 ≤ R.card) ∧
    ((∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11) →
      ((A.card = 5 ∧ B.card = 7 ∨ A.card = 6 ∧ B.card = 6) → R.card ≤ 30) ∧
      (A.card = 6 → B.card = 7 → R.card ≤ 36)) := by
  obtain ⟨count,da,db⟩ := cut_sides R a b G hab dist hG A B hu hd cross
  have neighbor (x) : ∃ y, G.Adj x y := by
    obtain ⟨r,h|h⟩ := active x
    · exact ⟨b r, (hG _ _).mpr ⟨r,.inl ⟨h.symm,rfl⟩⟩⟩
    · exact ⟨a r, (hG _ _).mpr ⟨r,.inr ⟨rfl,h.symm⟩⟩⟩
  have left (x) (hx : x ∈ A) : ∃ y ∈ B, G.Adj x y := by
    obtain ⟨y,h⟩ := neighbor x
    exact ⟨y,((cross x y h).resolve_right fun e => disjoint_left.mp hd hx e.1).2,h⟩
  have right (y) (hy : y ∈ B) : ∃ x ∈ A, G.Adj x y := by
    obtain ⟨x,h⟩ := neighbor y
    exact ⟨x,((cross x y h.symm).resolve_right fun e => disjoint_left.mp hd e.2 hy).1,h.symm⟩
  rw [← count]
  refine ⟨?_,Seed135.edges_le_product A B G.Adj,?_,?_⟩
  · have size := card_union_of_disjoint hd
    rw [hu, card_univ, Fintype.card_fin] at size
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
    obtain ⟨x,hx,_⟩ := right y hy
    exact card_pos.mpr ⟨x,hx⟩
  · intro ha hb
    apply Seed135.degree_eleven A B G.Adj ha hb left right
    intro x hx y hy h
    rw [da x hx,db y hy]
    exact lo x y h
  · intro upper
    have bound := Seed135.saturation_bound A B G.Adj (by
      intro x hx y hy h
      rw [da x hx,db y hy]
      exact upper x y h)
    constructor
    · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩) <;> rw [ha,hb] at bound <;> omega
    · intro ha hb
      rw [ha,hb] at bound
      omega

end Seed135Frame

-- Seed135CutScan

namespace Seed135Frame.Cut
/- r is the rank. Side size zero denotes an odd component. Otherwise
   s is the size of the smaller part of a bipartite graph on r+1 vertices.
   All comparisons are over naturals after clearing positive denominators. -/
def den (r s : ℕ) := if s = 0 then 1 else r+1
def num (r s : ℕ) := if s = 0 then r else 4*s*(r+1-s)
def cap (r s : ℕ) := if s = 0 then r*(r+8)/8 else s*(r+1-s)
def vol (r s : ℕ) := if s = 0 then 4 else r+1
def upper (r s : ℕ) :=
  if r = 11 ∧ (s = 5 ∨ s = 6) then 30
  else if r = 12 ∧ s = 6 then 36 else cap r s
def lower (r s : ℕ) := if r = 10 ∧ s = 5 then 29 else 0

def scale (r s t u : ℕ) := den r s * den t u
def used (r s t u : ℕ) := num r s * den t u + num t u * den r s
def gap (r s t u : ℕ) := 22 * scale r s t u - used r s t u

private def test (r s t u : ℕ) : Bool :=
  if 2*s > r+1 || 2*u > t+1 || r+t > 22 || cap r s + cap t u < 57 then true
  else if 22 * scale r s t u < used r s t u ||
      (r+t == 22 && gap r s t u != 0) then true
  else if cap r s + cap t u < 62 then
    decide (scale r s t u < 2 * gap r s t u ∨
      upper r s + upper t u < 57 ∨ 57 < lower r s + lower t u)
  else decide (r+t = 21 ∧ vol r s * vol t u = scale r s t u ∧
    (gap r s t u = 12 ∨ gap r s t u = 88 ∨ gap r s t u = 56 ∨ gap r s t u = 20))

private def scan (test : ℕ → Bool) : ℕ → Bool
  | 0 => test 0
  | k+1 => test (k+1) && scan test k

private theorem scan_spec {test : ℕ → Bool} {k : ℕ} (h : scan test k = true)
    (j : ℕ) (hj : j ≤ k) : test j = true := by
  induction k with
  | zero => have : j = 0 := by omega
            subst j
            exact h
  | succ k ih =>
    rw [scan, Bool.and_eq_true] at h
    by_cases he : j = k+1
    · exact he.symm ▸ h.1
    exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checked :
    scan (fun i => scan (fun j => scan (fun s => scan (fun u =>
      test (i+9) s (j+9) u) 7) 7) 4) 4 = true := by decide +kernel

theorem exhaust {r s t u : ℕ}
    (rl : 9 ≤ r) (rh : r ≤ 13) (tl : 9 ≤ t) (th : t ≤ 13)
    (sl : 2*s ≤ r+1) (ul : 2*u ≤ t+1) (rank : r+t ≤ 22)
    (roots : 57 ≤ cap r s + cap t u)
    (mass : used r s t u ≤ 22 * scale r s t u)
    (full : r+t = 22 → gap r s t u = 0)
    (few : cap r s + cap t u < 62 → 2*gap r s t u ≤ scale r s t u ∧
      57 ≤ upper r s + upper t u ∧ lower r s + lower t u ≤ 57) :
    r+t = 21 ∧ vol r s * vol t u = scale r s t u ∧
    (gap r s t u = 12 ∨ gap r s t u = 88 ∨ gap r s t u = 56 ∨ gap r s t u = 20) := by
  have hi := scan_spec checked (r-9) (by omega)
  have hj := scan_spec hi (t-9) (by omega)
  have hs := scan_spec hj s (by omega)
  have h := scan_spec hs u (by omega)
  rw [Nat.sub_add_cancel rl,Nat.sub_add_cancel tl] at h
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, gt_iff_lt] at h
  split_ifs at h
  · omega
  · omega
  · have f := few (by omega)
    simp only [decide_eq_true_eq] at h
    omega
  · exact of_decide_eq_true h

end Seed135Frame.Cut

-- Seed135CutBipData

namespace Seed135Frame.Cut
open Finset

/-- Encode the smaller side of the support graph as the scan parameter.
    Reversing the bipartition changes only the sign of the imbalance. -/
lemma bip_data {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (A B : Finset (Fin m)) (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (cross : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))
    (active : ∀ i, ∃ r, i = a r ∨ i = b r)
    (lo : ∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y)
    (pos : 0 < m) (k N : ℕ) (hk : k+1 = m)
    (high : N = 57 → ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11)
    (x : ℝ) (mass : x = (m:ℝ) - ((A.card:ℝ)-B.card)^2 / m) :
    ∃ s : ℕ, 2*s ≤ k+1 ∧ R.card ≤ cap k s ∧ x * (den k s:ℝ) = num k s ∧
      m = vol k s ∧ (N = 57 → lower k s ≤ R.card ∧ R.card ≤ upper k s) := by
  suffices ordered : ∀ L T : Finset (Fin m), L ∪ T = univ → Disjoint L T →
      (∀ i j, G.Adj i j → (i ∈ L ∧ j ∈ T) ∨ (i ∈ T ∧ j ∈ L)) →
      L.card ≤ T.card → x = (m:ℝ) - ((L.card:ℝ)-T.card)^2 / m →
      ∃ s : ℕ, 2*s ≤ k+1 ∧ R.card ≤ cap k s ∧ x * (den k s:ℝ) = num k s ∧
        m = vol k s ∧ (N = 57 → lower k s ≤ R.card ∧ R.card ≤ upper k s) by
    rcases le_total A.card B.card with h|h
    · exact ordered A B hu hd cross h mass
    · exact ordered B A ((union_comm _ _).trans hu) hd.symm
        (fun i j hij => (cross i j hij).symm) h (by rw [mass, sub_sq_comm])
  intro L T union sep across order hx
  obtain ⟨positive,edges,eleven,bounds⟩ :=
    cut_side_bounds R a b G hab dist hG L T union sep across order active lo pos
  have size := card_union_of_disjoint sep
  rw [union,card_univ,Fintype.card_fin] at size
  have rest : k+1-L.card = T.card := by omega
  have c : R.card ≤ cap k L.card := by
    rwa [cap,if_neg positive.ne',rest]
  refine ⟨L.card,by omega,c,?_,?_,?_⟩
  · rw [hx,den,num,if_neg positive.ne',if_neg positive.ne',rest,hk,sub_mul,
      div_mul_cancel₀ _ (by exact_mod_cast pos.ne' : (m:ℝ) ≠ 0), congrArg (fun n : ℕ => (n:ℝ)) size]
    push_cast
    ring
  · rw [vol,if_neg positive.ne',hk]
  · intro h
    obtain ⟨twelve,thirteen⟩ := bounds (high h)
    constructor
    · unfold lower
      split
      · exact eleven (by omega) (by omega)
      · exact Nat.zero_le _
    · unfold upper
      split
      · exact twelve (by omega)
      · split
        · exact thirteen (by omega) (by omega)
        · exact c

end Seed135Frame.Cut

-- Seed135CutDegree
namespace Seed135Frame
open Finset
open scoped Classical

lemma cut_endpoint_upper {m : ℕ} (R : Finset (Fin 157)) (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hd : ∀ r ∈ R, inner ℝ (u r) (u r) = 2)
    (deg : ∀ r ∈ R, (R.filter fun s => inner ℝ (u r) (u s) = 1).card ≤ 9)
    (gram : ∀ r s : ↥R, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11 := by
  let I (x : Fin m) := univ.filter fun r : ↥R => x = a r ∨ x = b r
  have bound (x) : G.degree x ≤ (I x).card := by
    let f (s : ↥R) := if x = a s then b s else a s
    rw [← G.card_neighborFinset_eq_degree]
    apply le_trans _ (card_image_le (s := I x) (f := f))
    apply card_le_card
    intro y hy
    obtain ⟨s,⟨hs,ht⟩|⟨hs,ht⟩⟩ := (hG x y).mp ((G.mem_neighborFinset _ _).mp hy)
    · exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,.inl hs.symm⟩,
        by rw [show f s = b s from if_pos hs.symm, ht]⟩
    · exact mem_image.mpr ⟨s,mem_filter.mpr ⟨mem_univ _,.inr ht.symm⟩,
        by rw [show f s = a s from if_neg (fun h => hab s (h.symm.trans ht.symm)), hs]⟩
  have main (r : ↥R) : G.degree (a r) + G.degree (b r) ≤ 11 := by
    let N := R.filter fun s => inner ℝ (u r.val) (u s) = 1
    have nr : r.val ∉ N := by
      intro h
      have eq := (mem_filter.mp h).2
      rw [hd _ r.property] at eq
      norm_num at eq
    have both (s) (ha : s ∈ I (a r)) (hb : s ∈ I (b r)) : s = r := by
      by_contra ne
      apply dist r s (Ne.symm ne)
      rcases (mem_filter.mp ha).2 with h1|h1 <;> rcases (mem_filter.mp hb).2 with h2|h2
      · exact (hab r (h1.trans h2.symm)).elim
      · rw [h1,h2]
      · rw [h1,h2,pair_comm]
      · exact (hab r (h1.trans h2.symm)).elim
    have overlap : (I (a r) ∩ I (b r)).card ≤ 1 := by
      apply card_le_one.mpr
      intro s hs t ht
      exact (both s (mem_inter.mp hs).1 (mem_inter.mp hs).2).trans
        (both t (mem_inter.mp ht).1 (mem_inter.mp ht).2).symm
    have sub : ((I (a r)) ∪ (I (b r))).image Subtype.val ⊆ insert r.val N := by
      intro x hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      by_cases he : s = r
      · exact mem_insert.mpr (.inl (congrArg Subtype.val he))
      refine mem_insert.mpr (.inr (mem_filter.mpr ⟨s.property, ?_⟩))
      rw [gram r s]
      let f (i : Fin m) := if i = a s ∨ i = b s then (1 : ℝ) else 0
      have split : ∀ i : Fin m, (if i = a r ∨ i = b r then (1 : ℝ) else 0) * f i =
          (if i = a r then f i else 0) + (if i = b r then f i else 0) := by
        intro i
        by_cases ha : i = a r
        · simp [ha,hab r]
        · simp [ha,ite_mul]
      change (∑ i, (if i = a r ∨ i = b r then (1 : ℝ) else 0) * f i) = 1
      simp_rw [split,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
      rcases mem_union.mp hs with ha|hb
      · have hn : ¬(b r = a s ∨ b r = b s) :=
          fun h => he (both s ha (mem_filter.mpr ⟨mem_univ _,h⟩))
        rw [show f (a r) = 1 from if_pos (mem_filter.mp ha).2,
            show f (b r) = 0 from if_neg hn, add_zero]
      · have hn : ¬(a r = a s ∨ a r = b s) :=
          fun h => he (both s (mem_filter.mpr ⟨mem_univ _,h⟩) hb)
        rw [show f (a r) = 0 from if_neg hn,
            show f (b r) = 1 from if_pos (mem_filter.mp hb).2, zero_add]
    have size := card_le_card sub
    rw [card_image_of_injective _ Subtype.val_injective, card_insert_of_notMem nr] at size
    have upper : N.card ≤ 9 := deg _ r.property
    have := card_union_add_card_inter (I (a r)) (I (b r))
    have ha := bound (a r)
    have hb := bound (b r)
    omega
  intro x y h
  obtain ⟨r,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := (hG x y).mp h
  · exact main r
  · rw [add_comm]; exact main r

end Seed135Frame

-- Seed135Neighbors

/- Convert the incidence moments directly to both root degree bounds
   for the remaining disconnected cases. -/
namespace Seed135Frame
open Finset

theorem root_degree_of_57 (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (hroots : (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card = 57)
    {r : Fin 157} (hr : (S.filter (r ∈ ·)).card = 11) :
    let b := (univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
      ∀ L ∈ S, r ∈ L → s ∉ L)).card
    8 ≤ b ∧ b ≤ 9 := by
  let H := univ.filter (fun y : Fin 157 => y ≠ r ∧ ∀ L ∈ S, r ∈ L → y ∉ L)
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  have noOne : ∀ x, d x ≠ 1 := by
    intro x
    unfold d
    have := hno12 x
    omega
  have eq : ∀ x, d x = 2 ↔ (S.filter (x ∈ ·)).card = 11 := by
    intro x
    unfold d
    omega
  have roots : (univ.filter (fun x => d x = 2)).card = 57 := by
    simp_rw [eq]
    exact hroots
  have weight := hole_delta_sum S hcard hsize hmeet r
  have count := holes_card S hsize hmeet r
  rw [hr] at weight count
  have bounds := Seed135.root_neighborhood d H noOne
    (sum_delta_eq S hcard hsize hmeet) (sum_delta_excess_eq S hcard hsize hmeet)
    roots count weight (fun _ hy => hole_delta_ge_two S hsize hmeet hno12 hy)
  have members : H.filter (fun y => d y = 2) =
      univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
        ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s
    simp only [H, mem_filter, mem_univ, true_and, eq]
    tauto
  rw [members] at bounds
  exact bounds

end Seed135Frame

-- Seed135CutDegrees

namespace Seed135Frame
open Finset
open scoped Classical

lemma cut_degrees
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (R : Finset (Fin 157))
    (roots : ∀ r ∈ R, (S.filter (r ∈ ·)).card = 11)
    (closed : ∀ r ∈ R, ∀ s : Fin 157, (S.filter (s ∈ ·)).card = 11 →
      inner ℝ (u r) (u s) = 1 → s ∈ R)
    {m : ℕ} (a b : ↥R → Fin m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (hab : ∀ r, a r ≠ b r)
    (dist : ∀ r s, r ≠ s → ({a r,b r} : Finset (Fin m)) ≠ {a s,b s})
    (hG : ∀ x y, G.Adj x y ↔ ∃ r, (a r = x ∧ b r = y) ∨ (a r = y ∧ b r = x))
    (gram : ∀ r s : ↥R, inner ℝ (u r.1) (u s.1) = ∑ i : Fin m,
        (if i = a r ∨ i = b r then (1 : ℝ) else 0) *
        (if i = a s ∨ i = b s then (1 : ℝ) else 0)) :
    (∀ x y, G.Adj x y → 10 ≤ G.degree x + G.degree y) ∧
    ((univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card = 57 →
      ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ 11) := by
  have hd (r) (hr : r ∈ R) : inner ℝ (u r) (u r) = 2 := by
    rw [hdiag, roots r hr]
    norm_num
  have eq (r) (hr : r ∈ R) : (R.filter fun s => inner ℝ (u r) (u s) = 1) =
      univ.filter (fun s : Fin 157 => (S.filter (s ∈ ·)).card = 11 ∧ s ≠ r ∧
        ∀ L ∈ S, r ∈ L → s ∉ L) := by
    ext s
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hs,dot⟩
      have ne : s ≠ r := by
        intro he
        rw [he, hd r hr] at dot
        norm_num at dot
      refine ⟨roots s hs, ne, ?_⟩
      by_contra bad
      rw [hoff r s ne.symm, if_neg bad] at dot
      exact zero_ne_one dot
    · rintro ⟨hs,ne,missing⟩
      have dot : inner ℝ (u r) (u s) = 1 := by rw [hoff r s ne.symm, if_pos missing]
      exact ⟨closed r hr s hs dot, dot⟩
  constructor
  · refine cut_endpoints R a b G dist hG u hd ?_ gram
    intro r hr
    rw [eq r hr]
    exact root_deg_ge_8 S hcard hsize hmeet hdeg12 (roots r hr)
  · intro count
    refine cut_endpoint_upper R a b G hab dist hG u hd ?_ gram
    intro r hr
    rw [eq r hr]
    exact (root_degree_of_57 S hcard hsize hmeet hdeg12 count (roots r hr)).2

end Seed135Frame

-- Seed135CutData

namespace Seed135Frame
open Finset Cut
open scoped Classical

theorem cut_data
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (noUnit : ¬ unit_witness V u v0)
    (R : Finset (Fin 157))
    (cl : cut_closed u (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)) R)
    (ne : R.Nonempty) (conn : cut_connected u R) :
    let k := Module.finrank ℝ (cut_space u R)
    let N := (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card
    ∃ (s : ℕ) (l : Fin k → EuclideanSpace ℝ (Fin 157)),
      (∀ i, l i ∈ cut_space u R) ∧
      (∀ i x, ∃ z : ℤ, inner ℝ (l i) (u x) = (z:ℝ)) ∧
      (Matrix.of fun i j => inner ℝ (l i) (l j)).det = (vol k s : ℝ) ∧
      2*s ≤ k+1 ∧ R.card ≤ cap k s ∧
      cut_mass (cut_space u R) v0 * (den k s:ℝ) = num k s ∧
      (N = 57 → lower k s ≤ R.card ∧ R.card ≤ upper k s) := by
  intro k N
  have roots (r) (hr : r ∈ R) := (mem_filter.mp (cl.1 hr)).2
  have closed (r) (hr : r ∈ R) (s : Fin 157) (hs : (S.filter (s ∈ ·)).card = 11) :=
    cl.2 r hr s (mem_filter.mpr ⟨mem_univ _,hs⟩)
  obtain ⟨m,a,b,G,d,hab,dist,active,gram,gc,hG,mem,integ,cases⟩ :=
    component_volume S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum
      htight R ne roots closed conn
  have nine : 9 ≤ k := cut_nine S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u
    hvv hsum htight lines noUnit R cl ne conn
  rcases cases with ⟨hk,det,mass,p,w,odd⟩|⟨hk,det,A,B,un,dis,mass,cross⟩
  · change k = m at hk
    obtain ⟨f,mf,orth,gen,one,dich⟩ := cut_odd_axes S V u v0 huV hdiag hoff hv0_u R roots
      a b hab gram G hG gc p w odd
    have cost := frame_capacity S hcard hsize hmeet hdeg12 V u v0 hsum htight lines noUnit
      R a b (by omega) hab f mf orth gen one dich
    have bound : R.card ≤ cap k 0 := by
      simp only [cap, if_true,hk]
      omega
    refine ⟨0,fun i => cut_row R u (d i),mem,integ,?_,by omega,bound,?_,?_⟩
    · exact det.trans (by norm_num [vol])
    · change cut_mass (cut_space u R) v0 = (m:ℝ) at mass
      simp [den,num,mass,hk]
    · intro _
      simpa [lower,upper] using bound
  · change k+1 = m at hk
    obtain ⟨lo,hi⟩ := cut_degrees S hcard hsize hmeet hdeg12 u hdiag hoff R roots closed
      a b G hab dist hG gram
    obtain ⟨s,side,cap',proj,vol',tight⟩ := bip_data R a b G hab dist hG A B un dis cross
      active lo (by omega) k N hk hi _ mass
    refine ⟨s,fun i => cut_row R u (d i),mem,integ,?_,side,cap',proj,tight⟩
    exact det.trans (congrArg Nat.cast vol')

end Seed135Frame

-- Seed135Projection

namespace Seed135Profiles
open Finset

/- Cauchy with the adjugate of the two-column Gram matrix.
   No division by its determinant is needed, so this covers singular
   profiles too. The combined vector is orthogonal to 34−13d. -/
theorem projection (X : Finset (Fin 157)) (d : Fin 157 → ℕ) (z : Fin 157 → ℝ)
    (h : ℝ) (hh : 0 ≤ h)
    (ss : ∑ x ∈ X, (d x)^2 = 176 + 2*(∑ x ∈ X, d x))
    (sz : ∑ x ∈ X, z x = 13*h)
    (sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h)
    (szz : ∑ x ∈ X, (z x)^2 = 12*h + h^2)
    (hp : 0 < den X.card (∑ x ∈ X, d x))
    (hd : (∑ x ∈ X, d x)*(∑ x ∈ X, d x) ≤ X.card*(176+2*(∑ x ∈ X, d x))) :
    h*(den X.card (∑ x ∈ X, d x) : ℝ) ≤ 12*(det X.card (∑ x ∈ X, d x) : ℝ) := by
  let q := ∑ x ∈ X, d x
  let n := X.card
  let D := (det n q : ℝ)
  let T := (den n q : ℝ)
  let t : ℝ := 176+2*q
  have ts : ∑ x ∈ X, (d x : ℝ)^2 = t := by
    unfold t q
    exact_mod_cast ss
  have qs : ∑ x ∈ X, (d x : ℝ) = (q : ℝ) := by simp [q]
  have dform : D = (n : ℝ)*t-q*q := by
    unfold D det t
    rw [Nat.cast_sub (show q*q ≤ n*(176+2*q) from hd)]
    push_cast
    ring
  have tform : T = 169*t+1156*n-(884*q+D) := by
    have pos : 0 < 169*(176+2*q)+1156*n-(884*q+det n q) := hp
    have le : 884*q+det n q ≤ 169*(176+2*q)+1156*n := by omega
    unfold T den t D
    rw [Nat.cast_sub le]
    push_cast
    ring
  let a : ℝ := 13*t-34*q
  let b : ℝ := 34*n-13*q
  let w (x : Fin 157) := a+b*d x
  have dot : ∑ x ∈ X, w x*z x = (T+D)*h := by
    have expand (x : Fin 157) : w x*z x = a*z x + b*((d x : ℝ)*z x) := by unfold w; ring
    simp_rw [expand]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sz, sdz, tform]
    unfold a b
    ring
  have norm : ∑ x ∈ X, w x^2 = (T+D)*D := by
    have expand (x : Fin 157) : w x^2 =
        a^2+(2*a*b)*d x+b^2*(d x : ℝ)^2 := by unfold w; ring
    simp_rw [expand]
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← mul_sum, qs, ts, tform, dform]
    unfold a b n
    ring
  have cs := sum_mul_sq_le_sq_mul_sq X w z
  rw [dot, norm, szz] at cs
  change h*T ≤ 12*D
  have pd : 0 ≤ D := Nat.cast_nonneg _
  rcases hh.eq_or_lt with eq|pos
  · rw [← eq, zero_mul]
    positivity
  have pt : 0 < T := Nat.cast_pos.mpr hp
  apply le_of_mul_le_mul_left _ (show 0 < (T+D)*h by positivity)
  nlinarith only [cs]

end Seed135Profiles

-- Seed135CutLow
namespace Seed135Frame
open Finset Seed135Profiles

set_option maxHeartbeats 1500000 in
theorem cut_low
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (w : EuclideanSpace ℝ (Fin 157)) (hw : w ∈ V)
    (proj : inner ℝ w v0 = inner ℝ w w)
    (orth : ∀ x, (S.filter (x ∈ ·)).card = 11 → inner ℝ w (u x) = 0)
    (low : (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card < 62) :
    (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card = 57 ∧
    2 * inner ℝ w w ≤ 1 := by
  let d := fun x : Fin 157 => 13 - (S.filter (x ∈ ·)).card
  let X := univ.filter (fun x => 3 ≤ d x)
  let z := fun x => inner ℝ w (u x)
  let h := inner ℝ w w
  have zero (x) (hx : x ∉ X) : z x = 0 := by
    have low : d x < 3 := by simpa [X] using hx
    by_cases he : d x = 0
    · have hu : inner ℝ (u x) (u x) = 0 := by
        rw [hdiag, show 13 - (S.filter (x ∈ ·)).card = 0 from he]
        norm_num
      unfold z
      rw [inner_self_eq_zero.mp hu, inner_zero_right]
    · apply orth
      have := hno12 x
      unfold d at *
      omega
  have sz : ∑ x ∈ X, z x = 13*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => zero x hx)]
    unfold z h
    rw [← inner_sum,total,inner_smul_right,proj]
  have sdz : ∑ x ∈ X, (d x : ℝ)*z x = 34*h := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by rw [zero x hx,mul_zero])]
    have ht := htight v0 hv w hw
    rw [hv2, real_inner_comm w v0, proj] at ht
    simp_rw [hv0_u] at ht
    unfold d z h
    linarith
  have szz : ∑ x ∈ X, z x ^ 2 = 12*h+h^2 := by
    rw [sum_subset (subset_univ X) (fun x _ hx => by simp [zero x hx])]
    unfold z h
    simp_rw [sq]
    rw [htight w hw w hw, proj]
  have rangeD (x) : d x ≤ 10 ∧ d x ≠ 1 := by
    refine ⟨delta_le_10 S hcard hsize hmeet hno12 x, ?_⟩
    have := hno12 x
    unfold d
    omega
  let a := freq d
  have total : 2*a 2 + mass (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) (a 9) (a 10) = 286 := by
    have h : ∑ x, d x = 286 := sum_delta_eq S hcard hsize hmeet
    have t := by_value d rangeD (fun i => i) rfl
    unfold mass a
    omega
  have cost : 3*a 3 + 8*a 4 + 15*a 5 + 24*a 6 + 35*a 7 + 48*a 8 + 63*a 9 + 80*a 10 = 176 := by
    have h : ∑ x, d x ^ 2 = 748 := sum_delta_sq_eq S hcard hsize hmeet
    have t := by_value d rangeD (fun i => i^2) rfl
    change ∑ x, d x ^ 2 = _ at t
    norm_num at t
    unfold mass at total
    unfold a at total ⊢
    omega
  have roots : a 2 = (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)).card := by
    unfold a freq d
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and]
    omega
  rw [← roots] at low ⊢
  -- In the low range the cost minus the mass is less than 14.
  -- Deficits seven and higher cannot occur.
  have scan := bounds cost total
  unfold mass at total
  have profile := scan (by omega) (by omega) (by omega) (by omega)
  obtain ⟨eq, na, nb, rem⟩ := profile.2.2.2.2.1 low
  refine ⟨eq, ?_⟩
  have countX : X.card = 57 := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then 1 else 0) rfl
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at t
    norm_num at t
    unfold a at na nb rem
    unfold X
    omega
  have massX : (∑ x ∈ X, d x) = 172 := by
    have t := by_value d rangeD (fun i => if 3 ≤ i then i else 0) rfl
    rw [← sum_filter] at t
    norm_num at t
    unfold a at na nb rem
    unfold X
    omega
  obtain ⟨ss,hd,hp,_,_⟩ := profile_of_incidence S hcard hsize hmeet hno12
  have bound := projection X d z h real_inner_self_nonneg ss sz sdz szz hp hd
  rw [countX, massX] at bound
  norm_num [den,det] at bound
  change 2*h ≤ 1
  linarith only [bound]

end Seed135Frame

-- Seed135CutGap

namespace Seed135Frame
open Finset

lemma cut_gap
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hno12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (hv : v0 ∈ V) (hv2 : inner ℝ v0 v0 = 22)
    (total : ∑ x : Fin 157, u x = (13 : ℝ) • v0)
    (huV : ∀ x, u x ∈ V)
    (A B : Finset (Fin 157))
    (split : A ∪ B = univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))
    (orth : ∀ x ∈ cut_space u A, ∀ y ∈ cut_space u B, inner ℝ x y = 0)
    (low : (A ∪ B).card < 62) :
    (A ∪ B).card = 57 ∧ 2 * (22 - (cut_mass (cut_space u A) v0 + cut_mass (cut_space u B) v0)) ≤ 1 := by
  let W := cut_space u A
  let T := cut_space u B
  have sub (R : Finset (Fin 157)) : cut_space u R ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    exact huV x
  let p := W.starProjection v0
  let q := T.starProjection v0
  have hp : p ∈ W := W.starProjection_apply_mem v0
  have hq : q ∈ T := T.starProjection_apply_mem v0
  let d := v0 - (p + q)
  have perp (x : EuclideanSpace ℝ (Fin 157)) (hx : x ∈ W ⊔ T) : inner ℝ d x = 0 := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    unfold d
    rw [inner_sub_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      orth p hp z hz, real_inner_comm y q, orth y hy q hq]
    rw [show inner ℝ p y = inner ℝ v0 y from cut_proj W v0 y hy,
      show inner ℝ q z = inner ℝ v0 z from cut_proj T v0 z hz]
    ring
  have residual : inner ℝ d d = 22 - (cut_mass W v0 + cut_mass T v0) := by
    have pq : p + q ∈ W ⊔ T := Submodule.mem_sup.mpr ⟨p, hp, q, hq, rfl⟩
    change inner ℝ d (v0 - (p + q)) = _
    rw [inner_sub_right, perp _ pq, sub_zero]
    change inner ℝ (v0 - (p + q)) v0 = 22 - (inner ℝ p p + inner ℝ q q)
    rw [inner_sub_left, hv2, inner_add_left, real_inner_comm v0 p, real_inner_comm v0 q]
    rw [show inner ℝ p p = inner ℝ v0 p from cut_proj W v0 p hp,
      show inner ℝ q q = inner ℝ v0 q from cut_proj T v0 q hq]
  have hd : d ∈ V := V.sub_mem hv (V.add_mem (sub A hp) (sub B hq))
  have proj : inner ℝ d v0 = inner ℝ d d := by
    have pq : p + q ∈ W ⊔ T := Submodule.mem_sup.mpr ⟨p, hp, q, hq, rfl⟩
    change _ = inner ℝ d (v0 - (p + q))
    rw [inner_sub_right, perp _ pq, sub_zero]
  have roots (x) (hx : (S.filter (x ∈ ·)).card = 11) : inner ℝ d (u x) = 0 := by
    apply perp
    have mem : x ∈ A ∪ B := by rw [split]; exact mem_filter.mpr ⟨mem_univ _, hx⟩
    rcases mem_union.mp mem with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, h, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨x, h, rfl⟩)
  rw [split] at low ⊢
  rw [← residual]
  exact cut_low S hcard hsize hmeet hno12 V u v0 hdiag hv0_u htight hv hv2 total d hd proj roots low

end Seed135Frame

-- Seed135Volume

/- The rational volume test in CUT135.md. Rows of A encode the old blocks,
   and U contains the columns of the real frame. The rows of M need not
   have rational coordinates. Only the pairings with U must be rational. -/
namespace Seed135
open Matrix

section
variable {P : Type*} [Fintype P] [DecidableEq P]

lemma order12_det (n : Fintype.card P = 157) (G : Matrix P P ℝ)
    (h : ∀ i j, G i j = 12 * (if i = j then 1 else 0) + 1) :
    G.det = (13 * 12^78 : ℝ)^2 := by
  have eq : G = (12 : ℝ) • (1 + replicateCol Unit (fun _ : P => (1:ℝ)) *
      replicateRow Unit (fun _ : P => (1/12:ℝ))) := by
    ext i j
    rw [h, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    simp [replicateCol, replicateRow]
    split <;> norm_num
  rw [eq,det_smul,det_one_add_replicateCol_mul_replicateRow,n]
  simp only [dotProduct,Finset.sum_const,Finset.card_univ,n,nsmul_eq_mul]
  norm_num

lemma rational_det (G : Matrix P P ℝ)
    (h : ∀ i j, ∃ r : ℚ, G i j = (r : ℝ)) :
    ∃ q : ℚ, G.det = (q : ℝ) := by
  choose r hr using h
  let R : Matrix P P ℚ := Matrix.of r
  have eq : G = (algebraMap ℚ ℝ).mapMatrix R := by
    ext i j
    exact hr i j
  refine ⟨R.det,?_⟩
  rw [eq,← RingHom.map_det]
  rfl

end

variable {I K P : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P]

theorem volume_square (A : Matrix I P ℝ) (U : Matrix K P ℝ) (M : Matrix K K ℝ)
    (n : Fintype.card P = 157) (size : Fintype.card I + Fintype.card K = 157)
    (hA : ∀ i j, ∃ r : ℚ, A i j = (r : ℝ))
    (hMU : ∀ i j, ∃ r : ℚ, (M * U) i j = (r : ℝ))
    (frame : ∀ i j, (Aᵀ * A + Uᵀ * U) i j = 12 * (if i = j then 1 else 0) + 1) :
    ∃ q : ℚ, (M * Mᵀ).det = (q : ℝ)^2 := by
  let e : I ⊕ K ≃ P := Fintype.equivOfCardEq (by rw [Fintype.card_sum,size,n])
  let W := fromRows A U
  let V := W.submatrix id e
  let D := fromBlocks (1 : Matrix I I ℝ) 0 0 M
  have vol : V.det^2 = (13 * 12^78 : ℝ)^2 := by
    have gram : Vᵀ * V = (Wᵀ * W).submatrix e e := by
      ext i j
      simp only [mul_apply,transpose_apply,V,submatrix_apply,id_eq]
    rw [sq]
    calc
      _ = (Vᵀ * V).det := by rw [det_mul, det_transpose]
      _ = _ := by
        rw [gram,det_submatrix_equiv_self]
        unfold W
        rw [transpose_fromRows,fromCols_mul_fromRows]
        exact order12_det n _ frame
  have dv : D * V = (fromRows A (M * U)).submatrix id e := by
    have prod : D * V = (D * W).submatrix id e := by
      ext i j
      simp only [mul_apply,V,submatrix_apply,id_eq]
    rw [prod]
    unfold D W
    rw [fromBlocks_mul_fromRows,Matrix.one_mul,Matrix.zero_mul,Matrix.zero_mul,add_zero,zero_add]
  obtain ⟨r,hr⟩ := rational_det (D*V) (by
    rw [dv]
    intro i j
    cases i with
    | inl i => exact hA i (e j)
    | inr i => exact hMU i (e j))
  have hd : D.det = M.det := by
    unfold D
    rw [det_fromBlocks_zero₂₁,det_one,one_mul]
  rw [det_mul,hd] at hr
  refine ⟨r/(13 * 12^78),?_⟩
  rw [det_mul,det_transpose,← sq]
  push_cast
  rw [div_pow, ← hr, mul_pow,vol]
  exact (mul_div_cancel_right₀ _ (by positivity)).symm

/-- The only rational numbers considered here are the four determinant
    values from the two-component enumeration. -/
theorem volume_excluded (x : ℝ) (h : ∃ q : ℚ, x = (q : ℝ)^2)
    (bad : x = 12 ∨ x = 88 ∨ x = 56 ∨ x = 20) : False := by
  obtain ⟨q,rfl⟩ := h
  have check (n : ℕ) (hn : (q : ℝ)^2 = n) : IsSquare (n : ℚ) := by
    have eq : q^2 = (n : ℚ) := by exact_mod_cast hn
    exact ⟨q,by rw [← eq, sq]⟩
  rcases bad with a|a|a|a
  · have := check 12 (by simpa using a)
    norm_num at this
  · have := check 88 (by simpa using a)
    norm_num at this
  · have := check 56 (by simpa using a)
    norm_num at this
  · have := check 20 (by simpa using a)
    norm_num at this

omit [DecidableEq P]
/-- Orthogonal groups of row vectors have multiplicative Gram determinants. -/
theorem gram_orthogonal (B : Matrix I P ℝ) (C : Matrix K P ℝ)
    (orth : B * Cᵀ = 0) :
    ((fromRows B C) * (fromRows B C)ᵀ).det = (B * Bᵀ).det * (C * Cᵀ).det := by
  rw [transpose_fromRows, fromRows_mul_fromCols, orth, det_fromBlocks_zero₁₂]

/-- Adjoining v to a lattice basis multiplies its Gram determinant by the
    squared length of the residual. No inverse or nonsingularity is needed. -/
theorem gram_adjoin (B : Matrix I P ℝ) (v : Matrix Unit P ℝ)
    (c : Matrix Unit I ℝ) (w : Matrix Unit P ℝ)
    (residual : w = v - c * B) (orth : B * wᵀ = 0) :
    ((fromRows B v) * (fromRows B v)ᵀ).det =
      (B * Bᵀ).det * (w * wᵀ) () () := by
  let D := fromBlocks (1 : Matrix I I ℝ) 0 (-c) (1 : Matrix Unit Unit ℝ)
  have d : D.det = 1 := by
    unfold D
    rw [det_fromBlocks_zero₁₂, det_one, det_one, one_mul]
  have change : D * fromRows B v = fromRows B w := by
    unfold D
    rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul,
      add_zero, Matrix.neg_mul, Matrix.one_mul, add_comm, ← sub_eq_add_neg, ← residual]
  have h := gram_orthogonal B w orth
  rw [det_unique (w * wᵀ), ← change, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (fromRows B v), det_mul, det_mul, det_transpose,
    d, one_mul, mul_one] at h
  exact h

end Seed135

-- Seed135CutReject

namespace Seed135Frame.Cut

/-- Transfer the two component constraints to the finite scan. In the
surviving cases the product of the component volumes clears the denominator
of the residual, yielding an impossible rational square. -/
lemma reject {r s t u a b : ℕ} {x y : ℝ}
    (rl : 9 ≤ r) (rh : r ≤ 13) (tl : 9 ≤ t) (th : t ≤ 13)
    (sl : 2*s ≤ r+1) (ul : 2*u ≤ t+1) (rank : r+t ≤ 22)
    (roots : 57 ≤ a+b) (ca : a ≤ cap r s) (cb : b ≤ cap t u)
    (mx : x * (den r s : ℝ) = num r s) (my : y * (den t u : ℝ) = num t u)
    (mass : x+y ≤ 22) (full : r+t = 22 → x+y = 22)
    (few : a+b < 62 → a+b = 57 ∧ 2*(22-(x+y)) ≤ 1)
    (da : a+b = 57 → lower r s ≤ a ∧ a ≤ upper r s)
    (db : a+b = 57 → lower t u ≤ b ∧ b ≤ upper t u)
    (square : r+t = 21 → ∃ q : ℚ,
      (vol r s : ℝ) * (vol t u : ℝ) * (22-(x+y)) = (q : ℝ)^2) : False := by
  have use_eq : (used r s t u : ℝ) = (x+y) * (scale r s t u : ℝ) := by
    unfold used scale
    push_cast
    rw [← mx, ← my]
    ring
  have nonneg : 0 ≤ (scale r s t u : ℝ) := Nat.cast_nonneg _
  have budget : used r s t u ≤ 22 * scale r s t u := by
    have h := mul_le_mul_of_nonneg_right mass nonneg
    rw [← use_eq] at h
    exact_mod_cast h
  have gap_eq : (gap r s t u : ℝ) = (scale r s t u : ℝ) * (22-(x+y)) := by
    unfold gap
    rw [Nat.cast_sub budget, Nat.cast_mul, use_eq]
    push_cast
    ring
  have complete (h : r+t = 22) : gap r s t u = 0 := by
    rw [full h, sub_self, mul_zero] at gap_eq
    exact_mod_cast gap_eq
  have small (h : cap r s + cap t u < 62) :
      2*gap r s t u ≤ scale r s t u ∧ 57 ≤ upper r s + upper t u ∧
      lower r s + lower t u ≤ 57 := by
    obtain ⟨eq, residual⟩ := few (by omega)
    have l := da eq
    have k := db eq
    refine ⟨?_, by omega, by omega⟩
    have bound := mul_le_mul_of_nonneg_left residual nonneg
    rw [mul_left_comm, ← gap_eq, mul_one] at bound
    exact_mod_cast bound
  obtain ⟨size, vol_eq, bad⟩ := exhaust rl rh tl th sl ul rank
    (by omega) budget complete small
  apply Seed135.volume_excluded _ (square size)
  rw [← Nat.cast_mul, vol_eq, ← gap_eq]
  exact_mod_cast bad

end Seed135Frame.Cut

-- Seed135CutIncidence

namespace Seed135Frame
open Finset Matrix

lemma cut_incidence (S : Finset (Finset (Fin 157)))
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0) :
    ∃ A : Matrix ↥S (Fin 157) ℝ, (∀ i j, ∃ r : ℚ, A i j = (r : ℝ)) ∧
      ∀ i j, (Aᵀ * A) i j + inner ℝ (u i) (u j) = 12 * (if i = j then 1 else 0) + 1 := by
  let A : Matrix ↥S (Fin 157) ℝ := Matrix.of fun L i => if i ∈ L.val then 1 else 0
  refine ⟨A, ?_, ?_⟩
  · intro L i
    exact ⟨if i ∈ L.val then 1 else 0, by by_cases h : i ∈ L.val <;> simp [A,h]⟩
  intro i j
  have count : (Aᵀ * A) i j = ((S.filter (fun L => i ∈ L ∧ j ∈ L)).card : ℝ) := by
    rw [Matrix.mul_apply, card_filter, Nat.cast_sum, ← S.sum_attach]
    apply sum_congr (by simp)
    intro L _
    simp only [A, transpose_apply, of_apply]
    by_cases hi : i ∈ L.val <;> by_cases hj : j ∈ L.val <;> simp [hi, hj]
  rw [count]
  by_cases hij : i = j
  · subst j
    rw [hdiag, Nat.cast_sub (deg_le_13 S hsize hmeet i)]
    simp only [and_self, if_true]
    push_cast
    ring
  rw [hoff i j hij, if_neg hij]
  by_cases h : ∀ L ∈ S, i ∈ L → j ∉ L
  · have empty : S.filter (fun L => i ∈ L ∧ j ∈ L) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun L hL hpair => h L hL hpair.1 hpair.2
    rw [if_pos h, empty]
    simp
  rw [if_neg h]
  push Not at h
  obtain ⟨L,hL,hi,hj⟩ := h
  have one : (S.filter (fun L => i ∈ L ∧ j ∈ L)).card = 1 := by
    refine card_eq_one_iff_existsUnique.mpr ⟨L, mem_filter.mpr ⟨hL,hi,hj⟩, ?_⟩
    intro K hK
    obtain ⟨hk,ki,kj⟩ := mem_filter.mp hK
    by_contra ne
    have uniq := card_eq_one_iff_existsUnique.mp (hmeet K hk L hL ne)
    exact hij (uniq.unique (mem_inter.mpr ⟨ki,hi⟩) (mem_inter.mpr ⟨kj,hj⟩))
  simp [one]

end Seed135Frame

-- Seed135CutSquare

namespace Seed135Frame
open Finset Matrix

/-- Only the pairings with the frame must be rational. Coordinates of the
chosen rows in an orthonormal basis can be arbitrary real numbers. -/
theorem frame_square {K : Type} [Fintype K] [DecidableEq K]
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (dim : Module.finrank ℝ V = 22) (hu : ∀ x, u x ∈ V)
    (diag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (size : Fintype.card K = 22)
    (w : K → EuclideanSpace ℝ (Fin 157)) (hw : ∀ i, w i ∈ V)
    (hi : ∀ i x, ∃ z : ℤ, inner ℝ (w i) (u x) = (z:ℝ)) :
    ∃ q : ℚ, (Matrix.of fun i j => inner ℝ (w i) (w j)).det = (q:ℝ)^2 := by
  classical
  obtain ⟨A,ha,hframe⟩ := cut_incidence S hs hm u diag off
  let e : Fin (Module.finrank ℝ V) ≃ K := Fintype.equivOfCardEq (by simp [dim,size])
  let b := (stdOrthonormalBasis ℝ V).reindex e
  let M : Matrix K K ℝ := Matrix.of fun i j => inner ℝ (w i) (b j : EuclideanSpace ℝ (Fin 157))
  let U : Matrix K (Fin 157) ℝ := Matrix.of fun i j => inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) (u j)
  have parse (x y : EuclideanSpace ℝ (Fin 157)) (hx : x ∈ V) (hy : y ∈ V) :
      (∑ i, inner ℝ x (b i : EuclideanSpace ℝ (Fin 157)) *
        inner ℝ (b i : EuclideanSpace ℝ (Fin 157)) y) = inner ℝ x y :=
    b.sum_inner_mul_inner ⟨x,hx⟩ ⟨y,hy⟩
  have prod (i j) : (M * U) i j = inner ℝ (w i) (u j) := by
    rw [Matrix.mul_apply]
    exact parse _ _ (hw i) (hu j)
  have mu (i j) : ∃ q : ℚ, (M * U) i j = (q:ℝ) := by
    obtain ⟨k,hk⟩ := hi i j
    exact ⟨k,by rw [prod,hk]; simp⟩
  have frame (i j) : (Aᵀ * A + Uᵀ * U) i j = 12 * (if i = j then 1 else 0) + 1 := by
    rw [← hframe i j, Matrix.add_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply,U,Matrix.of_apply,real_inner_comm (u i) _]
    exact parse _ _ (hu i) (hu j)
  have eq : (Matrix.of fun i j => inner ℝ (w i) (w j)) = M * Mᵀ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply,M,Matrix.of_apply,real_inner_comm _ (w j)]
    exact (parse _ _ (hw i) (hw j)).symm
  rw [eq]
  exact Seed135.volume_square A U M (by simp) (by simp [size,hc]) ha mu frame

end Seed135Frame

-- Seed135CutSpan

namespace Seed135Frame

open Finset

/-- The coefficient map has trivial kernel by the Gram determinant.
Its range therefore fills W, including the rank-zero case. -/
lemma cut_span {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Type} [Fintype I] [DecidableEq I]
    (W : Submodule ℝ E) (r : I → E) (mem : ∀ i, r i ∈ W)
    (dim : Module.finrank ℝ W = Fintype.card I)
    (det : (Matrix.of fun i j => inner ℝ (r i) (r j)).det ≠ 0)
    (x : E) (hx : x ∈ W) : ∃ c : I → ℝ, x = ∑ i, c i • r i := by
  let T : (I → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ i, c i • r i
      map_add' := by intros; simp [add_smul, sum_add_distrib]
      map_smul' := by intros; simp [smul_sum, mul_smul] }
  have ker : LinearMap.ker T = ⊥ := by
    apply eq_bot_iff.mpr
    intro c hc
    change c = 0
    apply Matrix.eq_zero_of_mulVec_eq_zero det
    change (∑ i, c i • r i) = 0 at hc
    ext i
    have h := congrArg (fun y => inner ℝ (r i) y) hc
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, inner_sum,
      real_inner_smul_right, inner_zero_right, mul_comm] using h
  have sub : LinearMap.range T ≤ W := by
    rintro _ ⟨c, rfl⟩
    exact W.sum_mem fun i _ => W.smul_mem (c i) (mem i)
  have rank := T.finrank_range_add_finrank_ker
  rw [ker, Module.finrank_pi, ← dim] at rank
  have full := Submodule.eq_of_le_of_finrank_eq sub (by simpa using rank)
  rw [← full] at hx
  obtain ⟨c, hc⟩ := hx
  exact ⟨c, hc.symm⟩

end Seed135Frame

-- Seed135CutAdjoin

namespace Seed135Frame
open Matrix

/-- A determinant-one column operation replaces the final column by
    pairings with the orthogonal residual. No independence is needed. -/
lemma cut_adjoin {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type} [Fintype I] [DecidableEq I] (r : I → E) (v d : E) (c : I → ℝ)
    (res : d = v - ∑ i, c i • r i) (orth : ∀ i, inner ℝ (r i) d = 0) :
    let w : I ⊕ Unit → E := Sum.elim r (fun _ => v)
    (Matrix.of fun i j => inner ℝ (w i) (w j)).det =
      (Matrix.of fun i j => inner ℝ (r i) (r j)).det * inner ℝ d d := by
  intro w
  let M := Matrix.of fun i j => inner ℝ (w i) (w j)
  let C : Matrix I Unit ℝ := Matrix.of fun i _ => -c i
  let T : Matrix (I ⊕ Unit) (I ⊕ Unit) ℝ := fromBlocks 1 C 0 1
  have ht : T.det = 1 := by simp [T]
  have last (x : E) : (∑ i, inner ℝ x (r i) * -c i) + inner ℝ x v = inner ℝ x d := by
    rw [res, inner_sub_right, inner_sum]
    simp_rw [inner_smul_right, mul_neg, fun i => mul_comm (inner ℝ x (r i)) (c i)]
    rw [Finset.sum_neg_distrib]
    ring
  have hv : inner ℝ v d = inner ℝ d d := by
    conv_rhs => lhs; rw [res]
    rw [inner_sub_left, sum_inner]
    simp [inner_smul_left, orth]
  let A := Matrix.of fun i j => inner ℝ (r i) (r j)
  let B : Matrix Unit I ℝ := Matrix.of fun _ j => inner ℝ v (r j)
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ => inner ℝ d d
  have prod : M * T = fromBlocks A 0 B D := by
    ext (i|i) (j|j) <;>
      simp [M, T, A, B, C, D, w, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simpa [orth] using last (r i)
    · simpa [hv] using last v
  change M.det = A.det * inner ℝ d d
  rw [← mul_one M.det, ← ht, ← det_mul, prod, det_fromBlocks_zero₁₂, det_unique D]
  rfl

end Seed135Frame

-- Seed135CutProduct

namespace Seed135Frame
open Finset Matrix

/-- Use the original v as the last row at rank 21. Only the determinant
calculation replaces it by the perpendicular residual. -/
theorem product_square {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (dim : Module.finrank ℝ V = 22) (hu : ∀ x, u x ∈ V)
    (diag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (v : EuclideanSpace ℝ (Fin 157)) (hv : v ∈ V) (vv : inner ℝ v v = 22)
    (vu : ∀ x, inner ℝ v (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (W T : Submodule ℝ (EuclideanSpace ℝ (Fin 157))) (hw : W ≤ V) (ht : T ≤ V)
    (orth : ∀ x ∈ W, ∀ y ∈ T, inner ℝ x y = 0)
    (l : I → EuclideanSpace ℝ (Fin 157)) (r : J → EuclideanSpace ℝ (Fin 157))
    (ml : ∀ i, l i ∈ W) (mr : ∀ i, r i ∈ T)
    (il : ∀ i x, ∃ z : ℤ, inner ℝ (l i) (u x) = (z:ℝ))
    (ir : ∀ i x, ∃ z : ℤ, inner ℝ (r i) (u x) = (z:ℝ))
    (dl : Module.finrank ℝ W = Fintype.card I) (dr : Module.finrank ℝ T = Fintype.card J)
    (size : Fintype.card I + Fintype.card J = 21 ∨ Fintype.card I + Fintype.card J = 22) :
    let H := 22 - (cut_mass W v + cut_mass T v)
    ∃ q : ℚ, (Matrix.of fun i j => inner ℝ (l i) (l j)).det *
      (Matrix.of fun i j => inner ℝ (r i) (r j)).det *
      (if Fintype.card I + Fintype.card J = 21 then H else 1) = (q:ℝ)^2 := by
  let L := Matrix.of fun i j => inner ℝ (l i) (l j)
  let R := Matrix.of fun i j => inner ℝ (r i) (r j)
  let f : I ⊕ J → EuclideanSpace ℝ (Fin 157) := Sum.elim l r
  let B := Matrix.of fun i j => inner ℝ (f i) (f j)
  have prod : B.det = L.det * R.det := by
    have eq : B = Matrix.fromBlocks L 0 0 R := by
      ext i j
      cases i <;> cases j
      · rfl
      · exact orth _ (ml _) _ (mr _)
      · unfold B
        simp only [f,Matrix.of_apply,Sum.elim_inr,Sum.elim_inl,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
        rw [real_inner_comm]; exact orth _ (ml _) _ (mr _)
      · rfl
    rw [eq,Matrix.det_fromBlocks_zero₁₂]
  have mf (i) : f i ∈ W ⊔ T := by
    cases i with
    | inl x => exact Submodule.mem_sup_left (ml x)
    | inr x => exact Submodule.mem_sup_right (mr x)
  have integral (i x) : ∃ z : ℤ, inner ℝ (f i) (u x) = (z:ℝ) := by
    cases i with
    | inl i => exact il i x
    | inr i => exact ir i x
  have sub : W ⊔ T ≤ V := sup_le hw ht
  dsimp only
  change ∃ q : ℚ, L.det * R.det * _ = _
  rw [← prod]
  rcases size with size|size
  swap
  · rw [if_neg (by omega),mul_one]
    exact frame_square S hc hs hm V u dim hu diag off (by rw [Fintype.card_sum,size])
      f (fun i => sub (mf i)) integral
  rw [if_pos size]
  by_cases zero : B.det = 0
  · exact ⟨0,by simp [zero]⟩
  have disj : Disjoint W T := Submodule.disjoint_def.mpr fun x hx hy =>
    inner_self_eq_zero.mp (orth x hx x hy)
  have rank := Submodule.finrank_sup_add_finrank_inf_eq W T
  rw [disj.eq_bot,finrank_bot,add_zero,dl,dr,← Fintype.card_sum] at rank
  let p := W.starProjection v
  let q := T.starProjection v
  have hp : p ∈ W := W.starProjection_apply_mem v
  have hq : q ∈ T := T.starProjection_apply_mem v
  let d := v - (p + q)
  have perp (x : EuclideanSpace ℝ (Fin 157)) (hx : x ∈ W ⊔ T) : inner ℝ d x = 0 := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    unfold d
    rw [inner_sub_left, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      orth p hp z hz, real_inner_comm y q, orth y hy q hq]
    rw [show inner ℝ p y = inner ℝ v y from cut_proj W v y hy,
      show inner ℝ q z = inner ℝ v z from cut_proj T v z hz]
    ring
  have residual : inner ℝ d d = 22 - (cut_mass W v + cut_mass T v) := by
    have pq : p + q ∈ W ⊔ T := Submodule.mem_sup.mpr ⟨p, hp, q, hq, rfl⟩
    change inner ℝ d (v - (p + q)) = _
    rw [inner_sub_right, perp _ pq, sub_zero]
    change inner ℝ (v - (p + q)) v = 22 - (inner ℝ p p + inner ℝ q q)
    rw [inner_sub_left, vv, inner_add_left, real_inner_comm v p, real_inner_comm v q]
    rw [show inner ℝ p p = inner ℝ v p from cut_proj W v p hp,
      show inner ℝ q q = inner ℝ v q from cut_proj T v q hq]
  obtain ⟨c,hc'⟩ := cut_span (W ⊔ T) f mf rank zero (p + q)
    (Submodule.mem_sup.mpr ⟨p,hp,q,hq,rfl⟩)
  have adj := cut_adjoin f v d c (by unfold d; rw [hc'])
    (fun i => by rw [real_inner_comm]; exact perp _ (mf i))
  rw [← residual]
  change ∃ t : ℚ, (Matrix.of fun i j => inner ℝ (f i) (f j)).det * inner ℝ d d = _
  dsimp only at adj
  rw [← adj]
  apply frame_square S hc hs hm V u dim hu diag off (by simp [size])
  · rintro (i|i)
    · exact sub (mf i)
    · exact hv
  · rintro (i|i) x
    · exact integral i x
    · exact ⟨((13 - (S.filter (x ∈ ·)).card : ℕ) : ℤ), by simpa using vu x⟩



theorem exclude_four {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (S : Finset (Finset (Fin 157))) (hc : S.card = 135)
    (hs : ∀ b ∈ S, b.card = 13)
    (hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (dim : Module.finrank ℝ V = 22) (hu : ∀ x, u x ∈ V)
    (diag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (off : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (v : EuclideanSpace ℝ (Fin 157)) (hv : v ∈ V) (vv : inner ℝ v v = 22)
    (vu : ∀ x, inner ℝ v (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (W T : Submodule ℝ (EuclideanSpace ℝ (Fin 157))) (hw : W ≤ V) (ht : T ≤ V)
    (orth : ∀ x ∈ W, ∀ y ∈ T, inner ℝ x y = 0)
    (l : I → EuclideanSpace ℝ (Fin 157)) (r : J → EuclideanSpace ℝ (Fin 157))
    (ml : ∀ i, l i ∈ W) (mr : ∀ i, r i ∈ T)
    (il : ∀ i x, ∃ z : ℤ, inner ℝ (l i) (u x) = (z:ℝ))
    (ir : ∀ i x, ∃ z : ℤ, inner ℝ (r i) (u x) = (z:ℝ))
    (dl : Module.finrank ℝ W = Fintype.card I) (dr : Module.finrank ℝ T = Fintype.card J)
    (size : Fintype.card I + Fintype.card J = 21)
    (m n : ℕ) (a b : ℝ)
    (detL : (Matrix.of fun i j => inner ℝ (l i) (l j)).det = (m:ℝ))
    (detR : (Matrix.of fun i j => inner ℝ (r i) (r j)).det = (n:ℝ))
    (massL : cut_mass W v = (m:ℝ) - a^2 / m)
    (massR : cut_mass T v = (n:ℝ) - b^2 / n)
    (pair : (m = 10 ∧ n = 13 ∧ |a| = 2 ∧ |b| = 3) ∨
            (m = 10 ∧ n = 13 ∧ |a| = 4 ∧ |b| = 1) ∨
            (m = 11 ∧ n = 12 ∧ |a| = 1 ∧ |b| = 4) ∨
            (m = 11 ∧ n = 12 ∧ |a| = 3 ∧ |b| = 2)) : False := by
  have sqr := product_square S hc hs hm V u dim hu diag off v hv vv vu W T hw ht orth
    l r ml mr il ir dl dr (.inl size)
  dsimp only at sqr
  rw [if_pos size,detL,detR,massL,massR,← sq_abs a,← sq_abs b] at sqr
  apply Seed135.volume_excluded _ sqr
  rcases pair with ⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩|⟨rfl,rfl,ha,hb⟩ <;>
    norm_num [ha,hb]

end Seed135Frame

-- Seed135Disconnected

namespace Seed135Frame
open Finset
open scoped Classical

theorem disconnected_direction
    (S : Finset (Finset (Fin 157))) (hcard : S.card = 135)
    (hsize : ∀ b ∈ S, b.card = 13)
    (hmeet : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1)
    (hdeg12 : ∀ p : Fin 157, (S.filter (p ∈ ·)).card ≠ 12)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin 157)))
    (u : Fin 157 → EuclideanSpace ℝ (Fin 157))
    (v0 : EuclideanSpace ℝ (Fin 157))
    (huV : ∀ x, u x ∈ V)
    (hdiag : ∀ x, inner ℝ (u x) (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hoff : ∀ x y, x ≠ y → inner ℝ (u x) (u y) = if (∀ L ∈ S, x ∈ L → y ∉ L) then 1 else 0)
    (hv0_u : ∀ x, inner ℝ v0 (u x) = ((13 - (S.filter (x ∈ ·)).card : ℕ) : ℝ))
    (hvv : inner ℝ v0 v0 = 22)
    (hsum : ∑ x, u x = (13:ℝ) • v0)
    (htight : ∀ w ∈ V, ∀ w' ∈ V,
      ∑ x : Fin 157, inner ℝ w (u x) * inner ℝ w' (u x) =
        12 * inner ℝ w w' + inner ℝ w v0 * inner ℝ w' v0)
    (lines : ∀ L ∈ S, ∑ x ∈ L, u x = v0)
    (dim : Module.finrank ℝ V = 22) (hv : v0 ∈ V)
    (disc : ¬ cut_connected u (univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11))) :
    unit_witness V u v0 := by
  by_contra noUnit
  obtain ⟨A,B,split,dis,na,nb,ca,cb,conA,conB,orth,⟨ra,ua⟩,⟨rb,ub⟩,rank,mass,full⟩ :=
    frame_split S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv hsum htight
      lines noUnit dim hv disc
  have data := cut_data S hcard hsize hmeet hdeg12 V u v0 huV hdiag hoff hv0_u hvv
    hsum htight lines noUnit
  obtain ⟨s,l,ml,il,detL,sl,capL,mx,da⟩ := data A ca na conA
  obtain ⟨t,r,mr,ir,detR,tl,capR,my,db⟩ := data B cb nb conB
  have count := congrArg Finset.card split
  rw [card_union_of_disjoint dis] at count
  have roots := card_roots_ge_57 S hcard hsize hmeet hdeg12
  rw [← count] at roots
  refine Cut.reject ra ua rb ub sl tl rank roots capL capR mx my mass full ?_
    (fun h => da (count.symm.trans h)) (fun h => db (count.symm.trans h)) ?_
  · intro low
    have gap := cut_gap S hcard hsize hmeet hdeg12 V u v0 hdiag hv0_u htight hv hvv
      hsum huV A B split orth
    rw [card_union_of_disjoint dis] at gap
    exact gap low
  · intro size
    have sub (X : Finset (Fin 157)) : cut_space u X ≤ V := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,_,rfl⟩
      exact huV x
    have sqr := product_square S hcard hsize hmeet V u dim huV hdiag hoff v0 hv hvv hv0_u
      _ _ (sub A) (sub B) orth l r ml mr il ir (Fintype.card_fin _).symm
      (Fintype.card_fin _).symm (.inl (by simp only [Fintype.card_fin]; exact size))
    dsimp only at sqr
    rw [detL,detR,Fintype.card_fin,Fintype.card_fin,if_pos size] at sqr
    exact sqr

end Seed135Frame

open Finset Seed135Frame
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_eq_12_R1_H1_R1_H1_R1_H1_R3_H1_R1_H2_R1.H2 := by
  intro S hc hs meet hn conn
  classical
  let R := univ.filter (fun x : Fin 157 => (S.filter (x ∈ ·)).card = 11)
  have hm : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → (b ∩ c).card = 1 :=
    fun _ hb _ hd h => card_inter_one_of_existsUnique meet hb hd h
  have extend (N : Finset (Fin 157)) (size : N.card = 13) (cross : ∀ L ∈ S, (N ∩ L).card = 1) :
      ∃ T : Finset (Finset (Fin 157)), S ⊆ T ∧ T.card = 136 ∧
        (∀ b ∈ T, b.card = 13) ∧ ∀ b ∈ T, ∀ c ∈ T, b ≠ c → ∃! x, x ∈ b ∧ x ∈ c := by
    have fresh : N ∉ S := by
      intro mem
      have bad := cross N mem
      rw [inter_self, size] at bad
      omega
    refine ⟨insert N S, subset_insert _ _, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem fresh, hc]
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact size
      · exact hs b hb
    · intro b hb c hd h
      rcases mem_insert.mp hb with rfl | hbS <;> rcases mem_insert.mp hd with rfl | hdS
      · exact absurd rfl h
      · simpa using card_eq_one_iff_existsUnique.mp (cross c hdS)
      · have eq := cross b hbS
        rw [inter_comm] at eq
        simpa using card_eq_one_iff_existsUnique.mp eq
      · exact meet b hbS c hdS h
  obtain ⟨V,u,v,dim,hu,hv,diag,off,lines,total,vu,vv,tight⟩ := exists_frame_135 S hc hs hm
  have disc : ¬ cut_connected u R := by
    intro connected
    apply conn
    intro A B eq dis common
    apply connected A B eq dis
    intro x hx y hy
    have ne : x ≠ y := fun e => disjoint_left.mp dis hx (e.symm ▸ hy)
    obtain ⟨L,hL,hxL,hyL⟩ := common x hx y hy
    rw [off x y ne,if_neg (fun h => h L hL hxL hyL)]
  obtain ⟨w,hw,h1,h2,h3⟩ := disconnected_direction S hc hs hm hn V u v hu diag off vu vv
    total tight lines dim hv disc
  obtain ⟨N,sz,cross⟩ := new_block_of_unit_int S V u v lines total tight w hw h1 h2 h3
  exact extend N sz cross


