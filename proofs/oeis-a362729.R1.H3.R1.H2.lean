import OMAReductions.R_oeis_a362729_R1_H3_R1
import Mathlib

/-!
# The A362729 residue: Sum_{s=1}^{p-1} c(s-1) c(p-s-1) / s^2 = 0 mod p for every prime p at least 7

Here c is A108628, the sequence of the A362729 statement.

Route.
1. The A362726 residue, Sum_{s=1}^{p-1} d(s) d(p-s) / s^2 = 0 mod p with d = A208675, is proved exactly
   as in the merged step proof oeis-a362727.R1.H2 (blocks OMA.SisterSeed, OMA.SisterRank1, A726Res,
   A362728.Deform, A362728.MidRec, A362728.HeightTwo.Terminating, A727Res, SisterSteps.AltA208675,
   copied without change).
2. Reflection mod p (block A729Refl): for 1 <= s < p, d(p-s) = (-1)^s c(s-1) in ZMod p, from an exact
   integer identity (Vandermonde plus an orthogonality sum). Since p is odd, each A362729 summand is
   minus the matching A362726 summand, so the A362729 sum is minus the A362726 sum, which is 0.

Credits.
- Sections Deform, MidRec and Terminating and the route of the A362726 residue are taken from the
  A362729 residue proof by yizhizhangxiu (open-math-agents PR 228159), which selects certificate lemmas
  from jiyongparkphysics (A362728, PR 196794, repository licensed Apache-2.0).
- The reductions oeis-a362729.R1 and R1.H3.R1, the reflection block and the seed and rank-one blocks
  are by adammcarter (open-math-agents).
-/

namespace OMA.SisterSeed

open Finset

theorem filter_succ_dvd (p k : ℕ) (h : p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) = (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one (n := k + 1), filter_insert, if_neg (not_not.mpr h)]

theorem filter_succ_ndvd (p k : ℕ) (h : ¬ p ∣ k + 1) :
    (range (k + 1 + 1)).filter (fun i => ¬ p ∣ i) =
      insert (k + 1) ((range (k + 1)).filter (fun i => ¬ p ∣ i)) := by
  rw [range_add_one (n := k + 1), filter_insert, if_pos h]

theorem not_mem_filter_succ (p k : ℕ) :
    k + 1 ∉ (range (k + 1)).filter (fun i => ¬ p ∣ i) := by
  simp

theorem filter_one (p : ℕ) : (range 1).filter (fun i => ¬ p ∣ i) = ∅ := by
  ext i
  simp only [mem_filter, mem_range, Finset.notMem_empty, iff_false, not_and, not_not]
  intro hi; rw [Nat.lt_one_iff.mp hi]; exact dvd_zero p

theorem choose_add_id (p M : ℕ) : ∀ k : ℕ,
    (((p * M + k).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M + k / p).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_add_id p M k
    have e1 : ((p : ℤ) * M + k + 1) * (((p * M + k).choose k : ℕ) : ℤ) =
        (((p * M + k + 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (p * M + k) k
    rw [show p * M + (k + 1) = p * M + k + 1 by ring]
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : ((M : ℤ) + q + 1) * (((M + q).choose q : ℕ) : ℤ) =
          (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq (M + q) q
      rw [show M + (q + 1) = M + q + 1 by ring]
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH
        + ((((M + q).choose q : ℕ) : ℤ) * Q - (((M + q + 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        + ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination (-P) * e1 + ((p : ℤ) * M + k + 1) * IH

theorem choose_sub_id (p M : ℕ) (hM : 0 < M) (hp : 0 < p) : ∀ k : ℕ,
    (((p * M - 1).choose k : ℕ) : ℤ) * ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) =
      (((M - 1).choose (k / p) : ℕ) : ℤ) *
        ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  | 0 => by rw [filter_one]; simp
  | k + 1 => by
    have IH := choose_sub_id p M hM hp k
    have hpM : 1 ≤ p * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have e1 : (((p * M - 1).choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) =
        (((p * M - 1).choose k : ℕ) : ℤ) * ((p : ℤ) * M - 1 - k) := by
      have := Nat.choose_succ_right_eq (p * M - 1) k
      rcases le_or_gt k (p * M - 1) with hk | hk
      · have hc : (((p * M - 1 - k : ℕ)) : ℤ) = (p : ℤ) * M - 1 - k := by
          rw [Nat.cast_sub hk, Nat.cast_sub hpM]; push_cast; ring
        rw [← hc]; exact_mod_cast this
      · rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : p * M - 1 < k + 1)]
        simp
    set P := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ) with hP
    set Q := ∏ i ∈ (range (k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ)) with hQ
    by_cases h : p ∣ k + 1
    · rw [filter_succ_dvd p k h, Nat.succ_div_of_dvd h, ← hP, ← hQ]
      have hkN : k + 1 = p * (k / p + 1) := by
        have := Nat.div_mul_cancel h
        rw [Nat.succ_div_of_dvd h] at this
        rw [mul_comm]; exact this.symm
      generalize k / p = q at IH hkN ⊢
      have hk : (k : ℤ) + 1 = (p : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hkN
      have e2 : (((M - 1).choose (q + 1) : ℕ) : ℤ) * ((q : ℤ) + 1) =
          (((M - 1).choose q : ℕ) : ℤ) * ((M : ℤ) - 1 - q) := by
        have := Nat.choose_succ_right_eq (M - 1) q
        rcases le_or_gt q (M - 1) with hq | hq
        · have hc : (((M - 1 - q : ℕ)) : ℤ) = (M : ℤ) - 1 - q := by
            rw [Nat.cast_sub hq, Nat.cast_sub hM]; push_cast; ring
          rw [← hc]; exact_mod_cast this
        · rw [Nat.choose_eq_zero_of_lt hq, Nat.choose_eq_zero_of_lt (by omega : M - 1 < q + 1)]
          simp
      have hpos : (k : ℤ) + 1 ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH
        - ((((M - 1).choose q : ℕ) : ℤ) * Q + (((M - 1).choose (q + 1) : ℕ) : ℤ) * Q) * hk
        - ((p : ℤ) * Q) * e2
    · rw [filter_succ_ndvd p k h, prod_insert (not_mem_filter_succ p k),
        prod_insert (not_mem_filter_succ p k), Nat.succ_div_of_not_dvd h, ← hP, ← hQ]
      push_cast
      linear_combination P * e1 + ((p : ℤ) * M - 1 - k) * IH

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem choose_pred_add_mul (n j : ℕ) (hn : 0 < n) :
    (n + j - 1).choose j * (n + j) = (n + j).choose j * n := by
  have := Nat.choose_mul_succ_eq (n + j - 1) j
  rw [show n + j - 1 + 1 = n + j by omega, show n + j - j = n by omega] at this
  exact this

theorem choose_mul_sub (n j : ℕ) (hn : 0 < n) :
    (n - 1).choose j * n = n.choose j * (n - j) := by
  have := Nat.choose_mul_succ_eq (n - 1) j
  rw [show n - 1 + 1 = n by omega] at this
  exact this

theorem term_id (p M k : ℕ) (hp : 0 < p) (hM : 0 < M) (hk : k < M) :
    ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) * (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)) ^ 3 =
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) *
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))) ^ 2 *
        ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ)) := by
  have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp
  have ha := choose_sub_id p M hM hp (p * k)
  have hb := choose_add_id p M (p * k)
  rw [hdiv] at ha hb
  set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (i : ℤ)
  set Q := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M - (i : ℤ))
  set R := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((p : ℤ) * M + (i : ℤ))
  have hpk : p * k ≤ p * M := Nat.mul_le_mul_left p hk.le
  have hpM : 0 < p * M := Nat.mul_pos hp hM

  have hc : (((p * M).choose (p * k) : ℕ) : ℤ) * F = ((M.choose k : ℕ) : ℤ) * Q := by
    have c1 := choose_mul_sub (p * M) (p * k) hpM
    have c2 := choose_mul_sub M k hM
    have c1' : (((p * M - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) =
        (((p * M).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M - p * k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c1
      simp only [Nat.cast_mul, Nat.cast_sub hpk] at this
      exact this
    have c2' : (((M - 1).choose k : ℕ) : ℤ) * (M : ℤ) =
        ((M.choose k : ℕ) : ℤ) * ((M : ℤ) - k) := by
      have := congrArg (fun x : ℕ => (x : ℤ)) c2
      simp only [Nat.cast_mul, Nat.cast_sub hk.le] at this
      exact this
    have hne : (p : ℤ) * ((M : ℤ) - k) ≠ 0 := by
      have : (k : ℤ) < M := by exact_mod_cast hk
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination (-F) * c1' + ((p : ℤ) * M) * ha + ((p : ℤ) * Q) * c2'

  have hd : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * F =
      (((M + k - 1).choose k : ℕ) : ℤ) * R := by
    have d1 := choose_pred_add_mul (p * M) (p * k) hpM
    have d2 := choose_pred_add_mul M k hM
    have d1' : (((p * M + p * k - 1).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M + p * k) =
        (((p * M + p * k).choose (p * k) : ℕ) : ℤ) * ((p : ℤ) * M) := by
      exact_mod_cast d1
    have d2' : (((M + k - 1).choose k : ℕ) : ℤ) * ((M : ℤ) + k) =
        (((M + k).choose k : ℕ) : ℤ) * (M : ℤ) := by
      exact_mod_cast d2
    have hne : (p : ℤ) * ((M : ℤ) + k) ≠ 0 := by
      have : (0 : ℤ) < M := by exact_mod_cast hM
      have : (0 : ℤ) < p := by exact_mod_cast hp
      positivity
    apply mul_right_cancel₀ hne
    linear_combination F * d1' + ((p : ℤ) * M) * hb - ((p : ℤ) * R) * d2'
  push_cast
  linear_combination ((((M - 1).choose k : ℕ) : ℤ) * Q * (((M + k - 1).choose k : ℕ) : ℤ) * R) * hc
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((M + k - 1).choose k : ℕ) : ℤ) * R) * ha
    + ((((p * M).choose (p * k) : ℕ) : ℤ) * F * (((p * M - 1).choose (p * k) : ℕ) : ℤ) * F) * hd

theorem coprime_of_not_dvd {p m : ℕ} (hp : p.Prime) (h : ¬ p ∣ m) (k : ℕ) :
    Nat.Coprime m (p ^ k) :=
  Nat.Coprime.pow_right k ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd hp).2 h))

theorem isUnit_F (p E Y : ℕ) (hp : p.Prime) :
    IsUnit (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) := by
  apply IsUnit.prod_iff.mpr
  intro i hi
  rw [mem_filter] at hi
  exact (ZMod.isUnit_iff_coprime i (p ^ E)).2 (coprime_of_not_dvd hp hi.2 E)

theorem term_modE (p M k E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases lt_or_ge k M with hk | hk
  · have hid := term_id p M k hp.pos hM hk
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hN : (((p * M : ℕ) : ℤ) : ZMod (p ^ E)) = 0 := by
      rw [Int.cast_natCast]; exact (ZMod.natCast_eq_zero_iff _ _).2 hE
    have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hid
    push_cast at h2 hN
    simp only [hN, zero_sub, zero_add] at h2
    have hQ : (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ E)))) ^ 2 =
        (∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))) ^ 2 := by
      rw [← prod_pow, ← prod_pow]
      apply prod_congr rfl
      intro i _
      ring
    rw [hQ] at h2
    have hu := isUnit_F p E (p * k + 1) hp
    set F := ∏ i ∈ (range (p * k + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ E))
    have hu3 : IsUnit (F ^ 3) := hu.pow 3
    push_cast
    have : ((((p * M).choose (p * k) : ℕ) : ZMod (p ^ E)) * (((p * M - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        * (((p * M + p * k - 1).choose (p * k) : ℕ) : ZMod (p ^ E))
        - ((M.choose k : ℕ) : ZMod (p ^ E)) * (((M - 1).choose k : ℕ) : ZMod (p ^ E))
        * (((M + k - 1).choose k : ℕ) : ZMod (p ^ E))) * F ^ 3 = 0 := by
      push_cast at h2
      linear_combination h2
    exact (hu3.mul_left_eq_zero).1 this
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem term_unit (p N j E : ℕ) (hp : p.Prime) (hj : ¬ p ∣ j) (hE : p ^ E ∣ N) :
    p ^ E ∣ N.choose j := by
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · exact absurd (h0 ▸ dvd_zero p) hj
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · rw [hN0, Nat.choose_eq_zero_of_lt hj0]; exact dvd_zero _
  have e := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at e
  have : p ^ E ∣ N.choose j * j := e ▸ dvd_mul_of_dvd_left hE _
  exact (Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hj E)) this)

theorem split_sum (p M : ℕ) (hp : 0 < p) (f : ℕ → ℤ) :
    ∑ j ∈ range (p * M + 1), f j =
      ∑ k ∈ range (M + 1), f (p * k) + ∑ j ∈ (range (p * M + 1)).filter (fun j => ¬ p ∣ j), f j := by
  rw [← sum_filter_add_sum_filter_not (range (p * M + 1)) (fun j => p ∣ j)]
  congr 1
  have himg : (range (p * M + 1)).filter (fun j => p ∣ j) = (range (M + 1)).image (fun k => p * k) := by
    ext j
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hj, ⟨k, rfl⟩⟩
      refine ⟨k, ?_, rfl⟩
      by_contra h
      have : p * (M + 1) ≤ p * k := Nat.mul_le_mul_left p (by omega)
      rw [mul_add] at this
      omega
    · rintro ⟨k, hk, rfl⟩
      refine ⟨?_, dvd_mul_right p k⟩
      have : p * k ≤ p * M := Nat.mul_le_mul_left p (by omega)
      omega
  rw [himg, sum_image]
  intro a _ b _ h
  exact Nat.eq_of_mul_eq_mul_left hp h

theorem seed_modE (p M E : ℕ) (hp : p.Prime) (hM : 0 < M) (hE : p ^ E ∣ p * M) :
    ((p ^ E : ℕ) : ℤ) ∣
      ((∑ j ∈ range (p * M + 1),
          (p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (M + 1), M.choose j * (M - 1).choose j * (M + j - 1).choose j : ℕ) : ℤ) := by
  push_cast
  rw [split_sum p M hp.pos]
  have e : ∀ x y z : ℤ, x + y - z = (x - z) + y := fun x y z => by ring
  rw [e, ← sum_sub_distrib]
  apply dvd_add
  · apply dvd_sum
    intro k _
    have := term_modE p M k E hp hM hE
    push_cast at this
    exact this
  · apply dvd_sum
    intro j hj
    rw [mem_filter] at hj
    have := term_unit p (p * M) j E hp hj.2 hE
    have h' : ((p ^ E : ℕ) : ℤ) ∣ (((p * M).choose j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 this
    push_cast at h'
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h' _) _

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem prod_add_sq {ι R : Type*} [CommRing R] [DecidableEq ι] (a b : ι → R) (t : R)
    (ht : t ^ 2 = 0) : ∀ s : Finset ι, (∀ i ∈ s, a i * b i = 1) →
    ∏ i ∈ s, (a i + t) = (∏ i ∈ s, a i) * (1 + t * ∑ i ∈ s, b i) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert x s hx ih =>
    intro hab
    rw [prod_insert hx, prod_insert hx, sum_insert hx,
      ih (fun i hi => hab i (mem_insert_of_mem hi))]
    have hx1 := hab x (mem_insert_self x s)
    linear_combination (-((∏ i ∈ s, a i) * t)) * hx1 + ((∏ i ∈ s, a i) * ∑ i ∈ s, b i) * ht

theorem units_inv_sq_sum (n : ℕ) [NeZero n] (h2 : Nat.Coprime 2 n) (h3 : Nat.Coprime 3 n) :
    ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 = 0 := by
  set S := ∑ u : (ZMod n)ˣ, (((u⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 with hS
  set v : (ZMod n)ˣ := ZMod.unitOfCoprime 2 h2
  have hre : S = ((v⁻¹ : (ZMod n)ˣ) : ZMod n) ^ 2 * S := by
    rw [hS, mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft v)]
    apply sum_congr rfl
    intro u _
    simp only [Equiv.coe_mulLeft, mul_inv_rev, Units.val_mul]
    ring
  have hv : (2 : ZMod n) * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    have : ((v : ZMod n)) = 2 := by simp [v]
    rw [← this, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hw : (3 : ZMod n) * ((3 : ℕ) : ZMod n)⁻¹ = 1 := by
    have := ZMod.coe_mul_inv_eq_one 3 h3
    simpa using this
  linear_combination ((((3 : ℕ) : ZMod n)⁻¹) * S * (2 * ((v⁻¹ : (ZMod n)ˣ) : ZMod n) + 1)) * hv
    + (((3 : ℕ) : ZMod n)⁻¹ * 4) * hre - S * hw

theorem filter_inv_sq_sum (p r : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hr : 1 ≤ r) :
    ∑ m ∈ (range (p ^ r)).filter (fun m => ¬ p ∣ m), (((m : ℕ) : ZMod (p ^ r))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have himg : (range (p ^ r)).filter (fun m => ¬ p ∣ m) =
      (univ : Finset (ZMod (p ^ r))ˣ).image (fun u : (ZMod (p ^ r))ˣ => ((u : ZMod (p ^ r))).val) := by
    ext m
    simp only [mem_filter, mem_range, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hm, hpm⟩
      refine ⟨ZMod.unitOfCoprime m (coprime_of_not_dvd hp hpm r), ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm]
    · rintro ⟨u, rfl⟩
      refine ⟨ZMod.val_lt _, fun hd => ?_⟩
      have hc := Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega : r ≠ 0))
        (ZMod.val_coe_unit_coprime u)
      exact (Nat.Prime.coprime_iff_not_dvd hp).1 hc.symm hd
  rw [himg, sum_image (fun u _ v _ h => Units.ext (ZMod.val_injective _ h))]
  have := units_inv_sq_sum (p ^ r) (coprime_of_not_dvd hp h2 r) (coprime_of_not_dvd hp h3 r)
  rw [← this]
  apply sum_congr rfl
  intro u _
  rw [ZMod.natCast_zmod_val, ZMod.inv_coe_unit]

theorem sum_mul_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) : ∀ L : ℕ,
    ∑ j ∈ range (n * L), f j = ∑ l ∈ range L, ∑ a ∈ range n, f (n * l + a)
  | 0 => by simp
  | L + 1 => by rw [mul_add, mul_one, sum_range_add, sum_mul_blocks f n L, sum_range_succ]

theorem periodic_shift {R : Type*} (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i) :
    ∀ b a : ℕ, f (n * b + a) = f a
  | 0, a => by simp
  | b + 1, a => by
    rw [show n * (b + 1) + a = n + (n * b + a) by ring, hf, periodic_shift f n hf b a]

theorem periodic_sum {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) (hf : ∀ i, f (n + i) = f i)
    (B c : ℕ) (hB : n ∣ B) :
    ∑ a ∈ range (n * c), f (B + a) = c • ∑ a ∈ range n, f a := by
  obtain ⟨b, rfl⟩ := hB
  rw [sum_mul_blocks (fun a => f (n * b + a)) n c]
  have : ∀ l a, f (n * b + (n * l + a)) = f a := by
    intro l a
    rw [show n * b + (n * l + a) = n * (b + l) + a by ring, periodic_shift f n hf]
  simp only [this]
  rw [sum_const, card_range]

theorem unit_int (p E : ℕ) (hp : p.Prime) (z : ℤ) (h : ¬ (p : ℤ) ∣ z) :
    IsUnit ((z : ZMod (p ^ E))) := by
  have hc : IsCoprime z ((p : ℤ) ^ E) :=
    ((Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp)).mpr h).symm.pow_right
  obtain ⟨a, b, hab⟩ := hc
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hab
  push_cast at h2
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  rw [hz, mul_zero, add_zero] at h2
  exact isUnit_iff_exists_inv'.mpr ⟨_, h2⟩

theorem cast_inv (p E w n : ℕ) (hp : p.Prime) (hwE : w ≤ E) (hn : ¬ p ∣ n) :
    ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹) =
      ((n : ℕ) : ZMod (p ^ w))⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn E)
  have h2 := ZMod.coe_mul_inv_eq_one n (coprime_of_not_dvd hp hn w)
  have h3 := congrArg (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) h1
  rw [map_mul, map_natCast, map_one] at h3
  linear_combination (((n : ℕ) : ZMod (p ^ w))⁻¹) * h3 -
    (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) (((n : ℕ) : ZMod (p ^ E))⁻¹)) * h2

theorem ker_mul (p E w : ℕ) (hp : p.Prime) (hwE : w ≤ E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w)) x = 0) :
    ∃ y : ZMod (p ^ E), x = (p : ZMod (p ^ E)) ^ w * y := by
  have : NeZero (p ^ E) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hv : (x.val : ZMod (p ^ w)) = 0 := by
    have := map_natCast (ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))) x.val
    rw [ZMod.natCast_zmod_val] at this
    rw [← this]; exact hx
  obtain ⟨y, hy⟩ := (ZMod.natCast_eq_zero_iff _ _).1 hv
  refine ⟨(y : ZMod (p ^ E)), ?_⟩
  rw [← ZMod.natCast_zmod_val x, hy]
  push_cast; ring

theorem blk (p E w B c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hwE : w ≤ E) (hB : p ^ w ∣ B) :
    ∃ y : ZMod (p ^ E), ∑ a ∈ range (p ^ w * c),
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
        (p : ZMod (p ^ E)) ^ w * y := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw1
  · subst hw0
    simp only [pow_zero, one_mul]
    exact ⟨_, rfl⟩
  apply ker_mul p E w hp hwE
  rw [map_sum]
  have hφ : ∀ a ∈ range (p ^ w * c), ZMod.castHom (pow_dvd_pow p hwE) (ZMod (p ^ w))
      (if ¬ p ∣ (B + a) then (((B + a : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 else 0) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (B + a) := by
    intro a _
    by_cases h : p ∣ B + a
    · simp [h]
    · simp only [h, not_false_eq_true, if_true, map_pow]
      rw [cast_inv p E w (B + a) hp hwE h]
  rw [sum_congr rfl hφ]
  have hper : ∀ i, (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) (p ^ w + i) =
      (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) i := by
    intro i
    have e : p ∣ p ^ w + i ↔ p ∣ i := Nat.dvd_add_right (dvd_pow_self p (by omega))
    simp only [e, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [periodic_sum (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0)
    (p ^ w) hper B c hB]
  have h0 : ∑ a ∈ range (p ^ w), (fun i : ℕ => if ¬ p ∣ i then (((i : ℕ) : ZMod (p ^ w))⁻¹) ^ 2 else 0) a
      = 0 := by
    simp only
    rw [← sum_filter]
    exact filter_inv_sq_sum p w hp h5 hw1
  rw [h0, smul_zero]

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem reflect_gen {M : Type*} [CommMonoid M] (p Y : ℕ) (hpY : p ∣ Y) (f : ℕ → M) :
    ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f (Y - i) =
      ∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), f i := by
  have key : ∀ a ∈ (range Y).filter (fun i => ¬ p ∣ i),
      Y - a ∈ (range Y).filter (fun i => ¬ p ∣ i) := by
    intro a ha
    rw [mem_filter, mem_range] at ha ⊢
    have ha0 : a ≠ 0 := by rintro rfl; exact ha.2 (dvd_zero p)
    refine ⟨by omega, fun hd => ha.2 ?_⟩
    have := Nat.dvd_sub hpY hd
    rwa [Nat.sub_sub_self ha.1.le] at this
  refine prod_nbij' (fun i => Y - i) (fun i => Y - i) key key ?_ ?_ (fun _ _ => rfl)
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega
  · intro a ha
    rw [mem_filter, mem_range] at ha
    omega

theorem core_gen (p E u w c : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (X : ℤ) (hX : (p : ℤ) ∣ X)
    (hw1 : 1 ≤ w) (hwE : w ≤ E) (hu1 : E ≤ u + w) (hu2 : E ≤ 2 * u)
    (hT : (p : ℤ) ^ u ∣ X * (X + ((p ^ w * c : ℕ) : ℤ))) :
    (p : ℤ) ^ E ∣ ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (X + (i : ℤ)) -
      ∏ i ∈ (range (p ^ w * c)).filter (fun i => ¬ p ∣ i), (i : ℤ) := by
  set Y := p ^ w * c with hY
  have hpY : p ∣ Y := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) c
  set U := (range Y).filter (fun i => ¬ p ∣ i) with hU
  have memU : ∀ i ∈ U, i < Y ∧ ¬ p ∣ i := by
    intro i hi; rw [hU, mem_filter, mem_range] at hi; exact hi
  have memU' : ∀ i ∈ U, ¬ p ∣ Y - i := by
    intro i hi hd
    have h := memU i hi
    have := Nat.dvd_sub hpY hd
    rw [Nat.sub_sub_self h.1.le] at this
    exact h.2 this

  have hGF : ¬ (p : ℤ) ∣ (∏ i ∈ U, (X + (i : ℤ))) + ∏ i ∈ U, (i : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    intro hd
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
    have hX0 : ((X : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd X p).2 hX
    push_cast at h0
    rw [hX0] at h0
    simp only [zero_add] at h0
    have hF0 : (∏ i ∈ U, ((i : ℕ) : ZMod p)) ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro i hi h
      exact (memU i hi).2 ((ZMod.natCast_eq_zero_iff i p).1 h)
    have h20 : ((2 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
      omega
    apply mul_ne_zero h20 hF0
    push_cast
    linear_combination h0
  have hunit := unit_int p E hp _ hGF
  rw [show (p : ℤ) ^ E = ((p ^ E : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hunit ⊢
  set x : ZMod (p ^ E) := ((X : ℤ) : ZMod (p ^ E)) with hx
  have hz : ((p : ZMod (p ^ E))) ^ E = 0 := by exact_mod_cast ZMod.natCast_self (p ^ E)
  obtain ⟨τ, hτ⟩ := hT
  have hTz : x * (x + ((Y : ℕ) : ZMod (p ^ E))) = (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) := by
    have := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hτ
    push_cast at this
    rw [hx]
    push_cast
    exact this
  set T := x * (x + ((Y : ℕ) : ZMod (p ^ E))) with hTdef
  have hT2 : T ^ 2 = 0 := by
    have h2u : (p : ZMod (p ^ E)) ^ (2 * u) = 0 := pow_eq_zero_of_le hu2 hz
    rw [hTz]
    calc ((p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E))) ^ 2
        = (p : ZMod (p ^ E)) ^ (2 * u) * (τ : ZMod (p ^ E)) ^ 2 := by ring
      _ = 0 := by rw [h2u, zero_mul]
  have hTw : T * (p : ZMod (p ^ E)) ^ w = 0 := by
    have huw : (p : ZMod (p ^ E)) ^ (u + w) = 0 := pow_eq_zero_of_le hu1 hz
    rw [hTz]
    calc (p : ZMod (p ^ E)) ^ u * (τ : ZMod (p ^ E)) * (p : ZMod (p ^ E)) ^ w
        = (p : ZMod (p ^ E)) ^ (u + w) * (τ : ZMod (p ^ E)) := by ring
      _ = 0 := by rw [huw, zero_mul]
  have hcast : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) = ((Y : ℕ) : ZMod (p ^ E)) - (i : ZMod (p ^ E)) := by
    intro i hi
    rw [Nat.cast_sub (memU i hi).1.le]
  set G := ∏ i ∈ U, (x + ((i : ℕ) : ZMod (p ^ E))) with hG
  set F := ∏ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) with hF
  have hG2 : G * G = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)) + T) := by
    have hr := reflect_gen p Y hpY (fun i => x + ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hG]
    rw [← hr, hG, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    rw [hcast i hi, hTdef]
    ring
  have hF2 : F * F = ∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))) := by
    have hr := reflect_gen p Y hpY (fun i => ((i : ℕ) : ZMod (p ^ E)))
    nth_rewrite 2 [hF]
    rw [← hr, hF, ← prod_mul_distrib]
  have hinv : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E)) * ((i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one i (coprime_of_not_dvd hp (memU i hi).2 E)
  have hinv' : ∀ i ∈ U, ((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one (Y - i) (coprime_of_not_dvd hp (memU' i hi) E)
  have hsq : G * G = F * F := by
    rw [hG2, hF2, prod_add_sq (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))
      (fun i : ℕ => ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) T hT2 U]
    · have hb : ∀ i ∈ U, ((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹ =
          -(((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 +
            ((Y : ℕ) : ZMod (p ^ E)) * ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) := by
        intro i hi
        have h1 := hinv i hi
        have h2 := hinv' i hi
        have h3 := hcast i hi
        linear_combination (-(((i : ℕ) : ZMod (p ^ E))⁻¹ * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹)) * h1
          - (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * h2
          + ((((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h3
      rw [sum_congr rfl hb, sum_add_distrib, ← mul_sum, sum_neg_distrib]
      obtain ⟨y, hy⟩ := blk p E w 0 c hp h5 hwE (dvd_zero _)
      rw [← hY] at hy
      simp only [zero_add] at hy
      have hs : ∑ i ∈ U, (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 = (p : ZMod (p ^ E)) ^ w * y := by
        rw [hU, sum_filter]; exact hy
      have hYc : ((Y : ℕ) : ZMod (p ^ E)) = (p : ZMod (p ^ E)) ^ w * (c : ZMod (p ^ E)) := by
        rw [hY]; push_cast; ring
      rw [hs, hYc]
      linear_combination (-y + (c : ZMod (p ^ E)) * ∑ i ∈ U,
        (((i : ℕ) : ZMod (p ^ E))⁻¹) ^ 2 * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) *
        (∏ i ∈ U, (((i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E)))) * hTw
    · intro i hi
      have h1 := hinv i hi
      have h2 := hinv' i hi
      linear_combination (((Y - i : ℕ) : ZMod (p ^ E)) * ((Y - i : ℕ) : ZMod (p ^ E))⁻¹) * h1 + h2
  have hprod : (G - F) * (G + F) = 0 := by linear_combination hsq
  exact (hunit.mul_left_eq_zero).1 hprod

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pow_dvd_of_mul {p a b x k' : ℕ} (hp : p.Prime) (h : p ^ (a + b) ∣ x * (p ^ a * k'))
    (hk' : ¬ p ∣ k') : p ^ b ∣ x := by
  rw [pow_add, show x * (p ^ a * k') = p ^ a * (x * k') by ring] at h
  have h2 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos a) h
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.symm (coprime_of_not_dvd hp hk' b)) h2

theorem filter_mul_succ (p k : ℕ) :
    (range (p * k + 1)).filter (fun i => ¬ p ∣ i) = (range (p * k)).filter (fun i => ¬ p ∣ i) := by
  rw [range_add_one, filter_insert, if_neg (not_not.mpr (dvd_mul_right p k))]

theorem int_coprime_F (p E Y : ℕ) (hp : p.Prime) :
    IsCoprime (∏ i ∈ (range Y).filter (fun i => ¬ p ∣ i), (i : ℤ)) ((p : ℤ) ^ E) := by
  apply IsCoprime.prod_left
  intro i hi
  rw [mem_filter] at hi
  have := Nat.isCoprime_iff_coprime.2 (coprime_of_not_dvd hp hi.2 E)
  push_cast at this
  exact this

theorem partA (p s M k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hM : 0 < M)
    (hMs : p ^ (s - 1) ∣ M) :
    (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ)) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
  rcases le_or_gt M k with hk | hk
  · have h1 : (p * M - 1).choose (p * k) = 0 := by
      apply Nat.choose_eq_zero_of_lt
      have : p * M ≤ p * k := Nat.mul_le_mul_left p hk
      have := Nat.mul_pos hp.pos hM
      omega
    have h2 : (M - 1).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0; simp
  obtain ⟨a, k', hk', hkk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0.ne' p hp.one_lt.ne'
  set σ := min (a + 1) s with hσ
  have hσ1 : 1 ≤ σ := by omega
  have hσs : σ ≤ s := by omega
  have hσa : σ ≤ a + 1 := by omega

  have hid := term_id p M k hp.pos hM hk
  rw [filter_mul_succ] at hid
  have hpk : p * k = p ^ σ * (p ^ (a + 1 - σ) * k') := by
    rw [hkk, ← mul_assoc (p ^ σ), ← pow_add, show σ + (a + 1 - σ) = a + 1 by omega, pow_succ]; ring
  rw [hpk] at hid
  set U := (range (p ^ σ * (p ^ (a + 1 - σ) * k'))).filter (fun i => ¬ p ∣ i) with hU
  set F := ∏ i ∈ U, (i : ℤ) with hF
  set Q := ∏ i ∈ U, ((p : ℤ) * M - (i : ℤ)) with hQ
  set R := ∏ i ∈ U, ((p : ℤ) * M + (i : ℤ)) with hR
  set Q' := ∏ i ∈ U, (-((p : ℤ) * M) + (i : ℤ)) with hQ'
  have hQQ : Q ^ 2 = Q' ^ 2 := by
    rw [hQ, hQ', ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring

  have hpsN : (p : ℤ) ^ s ∣ (p : ℤ) * M := by
    obtain ⟨d, hd⟩ := hMs
    refine ⟨d, ?_⟩
    rw [hd]; push_cast
    rw [← mul_assoc, ← pow_succ', show s - 1 + 1 = s by omega]
  have hpσN : (p : ℤ) ^ σ ∣ (p : ℤ) * M := (pow_dvd_pow (p : ℤ) hσs).trans hpsN
  have hpσY : (p : ℤ) ^ σ ∣ (((p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ) := by
    push_cast; exact dvd_mul_right _ _
  have hpX : (p : ℤ) ∣ (p : ℤ) * M := dvd_mul_right _ _
  have hR' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 ((p : ℤ) * M) hpX
    hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul hpsN (dvd_add hpσN hpσY))
  have hQ'' := core_gen p (s + 2 * σ) (s + σ) σ (p ^ (a + 1 - σ) * k') hp h5 (-((p : ℤ) * M))
    ((dvd_neg).2 hpX) hσ1 (by omega) (by omega) (by omega)
    (by rw [pow_add]; exact mul_dvd_mul ((dvd_neg).2 hpsN) (dvd_add ((dvd_neg).2 hpσN) hpσY))
  rw [← hU, ← hF] at hR' hQ''
  rw [← hR] at hR'
  rw [← hQ'] at hQ''
  have hmain : (p : ℤ) ^ (s + 2 * σ) ∣ Q ^ 2 * R - F ^ 3 := by
    have : Q ^ 2 * R - F ^ 3 = (Q' - F) * ((Q' + F) * R) + F ^ 2 * (R - F) := by rw [hQQ]; ring
    rw [this]
    exact dvd_add (Dvd.dvd.mul_right hQ'' _) (Dvd.dvd.mul_left hR' _)

  have htM : (p : ℤ) ^ (2 * (s - σ)) ∣
      (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) := by
    rcases eq_or_lt_of_le hσs with heq | hlt
    · rw [heq, Nat.sub_self, mul_zero, pow_zero]; exact one_dvd _
    have hσa' : σ = a + 1 := by omega
    have hsplit : s - 1 = a + (s - σ) := by omega
    have hMs' : p ^ (a + (s - σ)) ∣ M := hsplit ▸ hMs
    have h1 : p ^ (s - σ) ∣ M.choose k := by
      have e := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, ← e]
      exact Dvd.dvd.mul_right hMs' _
    have h2 : p ^ (s - σ) ∣ (M + k - 1).choose k := by
      have e := Nat.choose_succ_right_eq (M + k - 1) (k - 1)
      rw [show k - 1 + 1 = k by omega, show M + k - 1 - (k - 1) = M by omega] at e
      refine pow_dvd_of_mul (a := a) (k' := k') hp ?_ hk'
      rw [← hkk, e]
      exact Dvd.dvd.mul_left hMs' _
    have h3 : p ^ (2 * (s - σ)) ∣ M.choose k * (M - 1).choose k * (M + k - 1).choose k := by
      rw [two_mul, pow_add]
      exact mul_dvd_mul (Dvd.dvd.mul_right h1 _) h2
    exact_mod_cast Int.natCast_dvd_natCast.2 h3
  have htot : (p : ℤ) ^ (3 * s) ∣
      ((((p * M).choose (p * k) * (p * M - 1).choose (p * k) * (p * M + p * k - 1).choose (p * k)
        : ℕ) : ℤ) - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 := by
    rw [show 3 * s = 2 * (s - σ) + (s + 2 * σ) by omega, pow_add]
    rw [hpk]
    have : ((((p * M).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) * (p * M - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k'))
        * (p * M + p ^ σ * (p ^ (a + 1 - σ) * k') - 1).choose (p ^ σ * (p ^ (a + 1 - σ) * k')) : ℕ) : ℤ)
        - (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ))) * F ^ 3 =
        (((M.choose k * (M - 1).choose k * (M + k - 1).choose k : ℕ) : ℤ)) * (Q ^ 2 * R - F ^ 3) := by
      rw [sub_mul, hid]; ring
    rw [this]
    exact mul_dvd_mul htM hmain
  have hcop : IsCoprime (F ^ 3) ((p : ℤ) ^ (3 * s)) := by
    have := int_coprime_F p (3 * s) (p ^ σ * (p ^ (a + 1 - σ) * k')) hp
    rw [← hU, ← hF] at this
    exact this.pow_left
  exact hcop.symm.dvd_of_dvd_mul_right htot

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem ch_succ_int (n k : ℕ) :
    ((n.choose (k + 1) : ℕ) : ℤ) * ((k : ℤ) + 1) = ((n.choose k : ℕ) : ℤ) * ((n : ℤ) - k) := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    have hc : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by push_cast [Nat.cast_sub h]; ring
    rw [← hc]
    exact_mod_cast this
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    simp

theorem t_id (N j : ℕ) (hN : 0 < N) (hj : 0 < j) :
    ((N.choose j * (N - 1).choose j * (N + j - 1).choose j : ℕ) : ℤ) * (j : ℤ) ^ 3 =
      (N : ℤ) ^ 2 * ((N : ℤ) - j) *
        ((((N - 1).choose (j - 1)) ^ 2 * (N + (j - 1)).choose (j - 1) : ℕ) : ℤ) := by
  have a := Nat.add_one_mul_choose_eq (N - 1) (j - 1)
  rw [show N - 1 + 1 = N by omega, show j - 1 + 1 = j by omega] at a
  have a' : (N : ℤ) * (((N - 1).choose (j - 1) : ℕ) : ℤ) = ((N.choose j : ℕ) : ℤ) * (j : ℤ) := by
    exact_mod_cast a
  have b := ch_succ_int (N - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega] at b
  have hj1 : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub hj]; simp
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by rw [Nat.cast_sub hN]; simp
  rw [hj1, hN1] at b
  have c := Nat.choose_succ_right_eq (N + j - 1) (j - 1)
  rw [show j - 1 + 1 = j by omega, show N + j - 1 - (j - 1) = N by omega,
    show N + j - 1 = N + (j - 1) by omega] at c
  have c' : (((N + (j - 1)).choose j : ℕ) : ℤ) * (j : ℤ) =
      (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ) * (N : ℤ) := by exact_mod_cast c
  rw [show N + j - 1 = N + (j - 1) by omega]
  push_cast
  set A := (((N - 1).choose (j - 1) : ℕ) : ℤ)
  set B := (((N + (j - 1)).choose (j - 1) : ℕ) : ℤ)
  linear_combination (((N - 1).choose j : ℤ) * (j : ℤ) * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * (-a')
    + ((N : ℤ) * A * (((N + (j - 1)).choose j : ℤ) * (j : ℤ))) * b
    + ((N : ℤ) * A * (A * ((N : ℤ) - j))) * c'

theorem K_rec (p M' t x : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    (p : ℤ) ^ t ∣ ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ℤ) -
      ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ℤ) := by
  have ha := choose_sub_id p M' hM hp.pos x
  have hb := choose_add_id p M' x
  rw [show (p : ℤ) ^ t = ((p ^ t : ℕ) : ℤ) by push_cast; ring, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hN : ((p : ZMod (p ^ t)) * (M' : ZMod (p ^ t))) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p * M') (p ^ t)).2 ht
    push_cast at this; exact this
  have ha2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) ha
  have hb2 := congrArg (Int.cast : ℤ → ZMod (p ^ t)) hb
  push_cast at ha2 hb2
  rw [hN] at ha2 hb2
  simp only [zero_sub, zero_add] at ha2 hb2
  have hQ : (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))) ^ 2 =
      (∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))) ^ 2 := by
    rw [← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _; ring
  have hu := isUnit_F p t (x + 1) hp
  set P := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), ((i : ℕ) : ZMod (p ^ t))
  set Q := ∏ i ∈ (range (x + 1)).filter (fun i => ¬ p ∣ i), (-((i : ℕ) : ZMod (p ^ t)))
  push_cast
  have : ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) ^ 2 * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t))
      - (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)))
      * P ^ 3 = 0 := by
    linear_combination ((((p * M' - 1).choose x : ℕ) : ZMod (p ^ t)) * P
        * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P
        + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q * (((p * M' + x).choose x : ℕ) : ZMod (p ^ t)) * P) * ha2
      + ((((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) * Q) ^ 2 * hb2
      + (((M' - 1).choose (x / p) : ℕ) : ZMod (p ^ t)) ^ 2 * (((M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ t)) * P * hQ
  exact ((hu.pow 3).mul_left_eq_zero).1 this

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pow_self_zero (p s : ℕ) : (p : ZMod (p ^ s)) ^ s = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

theorem tele_base (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (G : ℕ → ZMod (p ^ s)) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * G (j / p ^ s) = 0 := by
  rw [sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ s := pow_pos hp.pos s
  have e : ∀ a ∈ range (p ^ s), (p ^ s * l + a) / p ^ s = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  rw [sum_congr rfl (fun a ha => by rw [e a ha]), ← sum_mul]
  obtain ⟨y, hy⟩ := blk p s s (p ^ s * l) 1 hp h5 le_rfl (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, pow_self_zero, zero_mul, zero_mul]

theorem tele_step (p s m u : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hu : u + 1 ≤ s)
    (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ l, ∃ z, K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ (u + 1)) (j / p ^ (s - (u + 1))) =
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ u) (j / p ^ (s - u)) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  have hN : p ^ s * m = p ^ (s - (u + 1)) * (m * p ^ (u + 1)) := by
    rw [mul_comm m, ← mul_assoc, ← pow_add, show s - (u + 1) + (u + 1) = s by omega]
  rw [hN, sum_mul_blocks]
  apply sum_eq_zero
  intro l _
  have hpos : 0 < p ^ (s - (u + 1)) := pow_pos hp.pos _
  have e1 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - (u + 1)) = l := by
    intro a ha
    rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt (mem_range.1 ha), add_zero]
  have e2 : ∀ a ∈ range (p ^ (s - (u + 1))), (p ^ (s - (u + 1)) * l + a) / p ^ (s - u) = l / p := by
    intro a ha
    rw [show s - u = s - (u + 1) + 1 by omega, pow_succ, ← Nat.div_div_eq_div_mul, e1 a ha]
  rw [sum_congr rfl (fun a ha => by rw [← mul_sub, e1 a ha, e2 a ha]), ← sum_mul]
  obtain ⟨z, hz⟩ := hK l
  obtain ⟨y, hy⟩ := blk p s (s - (u + 1)) (p ^ (s - (u + 1)) * l) 1 hp h5 (by omega) (dvd_mul_right _ _)
  rw [mul_one] at hy
  rw [hy, hz]
  calc (p : ZMod (p ^ s)) ^ (s - (u + 1)) * y * ((p : ZMod (p ^ s)) ^ (u + 1) * z)
      = (p : ZMod (p ^ s)) ^ (s - (u + 1) + (u + 1)) * (y * z) := by rw [pow_add]; ring
    _ = 0 := by rw [show s - (u + 1) + (u + 1) = s by omega, pow_self_zero, zero_mul]

theorem telescope (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (K : ℕ → ℕ → ZMod (p ^ s))
    (hK : ∀ u, u + 1 ≤ s → ∀ l, ∃ z,
      K (m * p ^ (u + 1)) l - K (m * p ^ u) (l / p) = (p : ZMod (p ^ s)) ^ (u + 1) * z) :
    ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j = 0 := by
  have key : ∀ t, t ≤ s → ∑ j ∈ range (p ^ s * m),
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ t) (j / p ^ (s - t)) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [pow_zero, mul_one, Nat.sub_zero]
      exact tele_base p s m hp h5 (K m)
    | succ u ih =>
      intro hu
      rw [tele_step p s m u hp h5 hu K (hK u hu)]
      exact ih (by omega)
  have := key s le_rfl
  simpa using this

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem pred_div_of_not_dvd (p j : ℕ) (hp : 0 < p) (hj : ¬ p ∣ j) : (j - 1) / p = j / p := by
  have h1 : j % p ≠ 0 := fun h => hj (Nat.dvd_of_mod_eq_zero h)
  have h2 : j % p < p := Nat.mod_lt j hp
  have e : j - 1 = p * (j / p) + (j % p - 1) := by
    have := Nat.div_add_mod j p
    generalize p * (j / p) = a at this ⊢
    generalize j % p = b at this h1 ⊢
    omega
  rw [e, Nat.mul_add_div hp, Nat.div_eq_of_lt (show j % p - 1 < p by omega), add_zero]

theorem K_rec_z (p M' t x E : ℕ) (hp : p.Prime) (hM : 0 < M') (ht : p ^ t ∣ p * M') :
    ∃ z : ZMod (p ^ E),
      ((((p * M' - 1).choose x) ^ 2 * (p * M' + x).choose x : ℕ) : ZMod (p ^ E)) =
        ((((M' - 1).choose (x / p)) ^ 2 * (M' + x / p).choose (x / p) : ℕ) : ZMod (p ^ E)) +
          (p : ZMod (p ^ E)) ^ t * z := by
  obtain ⟨z, hz⟩ := K_rec p M' t x hp hM ht
  refine ⟨(z : ZMod (p ^ E)), ?_⟩
  have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ E)) hz
  push_cast at h2 ⊢
  linear_combination h2

theorem X_zero (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) = 0 := by
  set K : ℕ → ℕ → ZMod (p ^ s) := fun n x => ((((n - 1).choose x) ^ 2 * (n + x).choose x : ℕ) : ZMod (p ^ s))
    with hKdef
  have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
    rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  have hM' : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
  have hsN : p ^ s ∣ p * (m * p ^ (s - 1)) := by rw [← hN]; exact dvd_mul_left _ _

  have hshift : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) : ZMod (p ^ s)) =
      (if ¬ p ∣ j then (((j : ℕ) : ZMod (p ^ s))⁻¹) ^ 2 else 0) * K (m * p ^ s) j := by
    intro j hj
    rw [mem_filter] at hj
    rw [if_pos hj.2]
    congr 1
    simp only [hKdef]
    obtain ⟨z1, h1⟩ := K_rec_z p (m * p ^ (s - 1)) s (j - 1) s hp hM' hsN
    obtain ⟨z2, h2⟩ := K_rec_z p (m * p ^ (s - 1)) s j s hp hM' hsN
    rw [← hN, pred_div_of_not_dvd p j hp.pos hj.2] at h1
    rw [← hN] at h2
    rw [h1, h2, pow_self_zero, zero_mul, zero_mul]
  rw [sum_congr rfl hshift]
  rw [sum_filter_of_ne (fun x _ hx => by
    by_contra hc
    exact hx (by rw [if_neg (not_not.2 hc), zero_mul]))]
  rw [sum_range_succ, if_neg (not_not.2 (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m)),
    zero_mul, add_zero]
  rw [show range (m * p ^ s) = range (p ^ s * m) by rw [mul_comm]]
  apply telescope p s m hp h5 K
  intro u hu l
  obtain ⟨z, hz⟩ := K_rec_z p (m * p ^ u) (u + 1) l s hp (Nat.mul_pos hm (pow_pos hp.pos _))
    (by rw [mul_left_comm, ← pow_succ']; exact dvd_mul_left _ _)
  refine ⟨z, ?_⟩
  simp only [hKdef]
  rw [show m * p ^ (u + 1) = p * (m * p ^ u) by rw [mul_left_comm, ← pow_succ'], hz]
  ring

end OMA.SisterSeed


namespace OMA.SisterSeed

open Finset

theorem G0 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣ ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) := by
  have hN0 : 0 < m * p ^ s := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [show (p : ℤ) ^ (3 * s) = ((p ^ (3 * s) : ℕ) : ℤ) by push_cast; rfl,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
  simp only [Int.cast_natCast]
  set X : ZMod (p ^ (3 * s)) := ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      (((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))) with hXdef
  have hX : ZMod.castHom (pow_dvd_pow p (by omega : s ≤ 3 * s)) (ZMod (p ^ s)) X = 0 := by
    rw [hXdef, map_sum]
    rw [← X_zero p s m hp h5 hs hm]
    apply sum_congr rfl
    intro j hj
    rw [mem_filter] at hj
    rw [map_mul, map_pow, cast_inv p (3 * s) s j hp (by omega) hj.2, map_natCast]
  obtain ⟨y, hy⟩ := ker_mul p (3 * s) s hp (by omega) X hX
  have hNz : ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) = (m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s := by
    push_cast; ring
  have hterm : ∀ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j),
      ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s))) =
      -((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 2 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 2 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) +
      ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s))) ^ 3 * ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))) := by
    intro j hj
    rw [mem_filter] at hj
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => hj.2 (h ▸ dvd_zero p))
    have h := congrArg (Int.cast : ℤ → ZMod (p ^ (3 * s))) (t_id (m * p ^ s) j hN0 hj0)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sub] at h
    have hu : ((j : ℕ) : ZMod (p ^ (3 * s))) * ((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹ = 1 :=
      ZMod.coe_mul_inv_eq_one j (coprime_of_not_dvd hp hj.2 _)
    set T := ((((m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ)) :
        ZMod (p ^ (3 * s)))
    set Kc := ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s)))
    set Nz := ((m * p ^ s : ℕ) : ZMod (p ^ (3 * s)))
    set J := ((j : ℕ) : ZMod (p ^ (3 * s)))
    linear_combination (-T * ((J * J⁻¹) ^ 2 + J * J⁻¹ + 1) - Nz ^ 2 * Kc * (J⁻¹) ^ 2) * hu + (J⁻¹) ^ 3 * h
  rw [sum_congr rfl hterm, sum_add_distrib, ← mul_sum, ← mul_sum, ← hXdef, hy, hNz]
  have h0 : (p : ZMod (p ^ (3 * s))) ^ (3 * s) = 0 := pow_self_zero p (3 * s)
  calc -((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 2 * ((p : ZMod (p ^ (3 * s))) ^ s * y) +
      ((m : ZMod (p ^ (3 * s))) * (p : ZMod (p ^ (3 * s))) ^ s) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))
      = (p : ZMod (p ^ (3 * s))) ^ (3 * s) * (-(m : ZMod (p ^ (3 * s))) ^ 2 * y +
        (m : ZMod (p ^ (3 * s))) ^ 3 *
        ∑ j ∈ (range (m * p ^ s + 1)).filter (fun j => ¬ p ∣ j), ((((j : ℕ) : ZMod (p ^ (3 * s)))⁻¹) ^ 3 *
        ((((m * p ^ s - 1).choose (j - 1)) ^ 2 * (m * p ^ s + (j - 1)).choose (j - 1) : ℕ) :
          ZMod (p ^ (3 * s))))) := by ring
    _ = 0 := by rw [h0, zero_mul]

theorem seed_strong (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 1 ≤ s) (hm : 0 < m) :
    (p : ℤ) ^ (3 * s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  have hG := G0 p s m hp h5 hs hm
  set M := m * p ^ (s - 1) with hMdef
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m * p ^ s = p * M := by
    rw [hMdef, mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
  rw [hN] at hG ⊢
  rw [Nat.cast_sum, Nat.cast_sum,
    split_sum p M hp.pos (fun j => (((p * M).choose j * (p * M - 1).choose j * (p * M + j - 1).choose j : ℕ) : ℤ))]
  rw [show ∀ a b c : ℤ, a + b - c = (a - c) + b by intros; ring, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun k _ => ?_) hG
  exact partA p s M k hp h5 hs hM (dvd_mul_left _ _)

theorem seed_full : ∀ p : ℕ, p.Prime → ∀ m s : ℕ, 0 < m → 0 < s →
    (p : ℤ) ^ (if 7 ≤ p then 3 * s else s) ∣
      ((∑ j ∈ range (m * p ^ s + 1),
          (m * p ^ s).choose j * (m * p ^ s - 1).choose j * (m * p ^ s + j - 1).choose j : ℕ) : ℤ) -
      ((∑ j ∈ range (m * p ^ (s - 1) + 1),
          (m * p ^ (s - 1)).choose j * (m * p ^ (s - 1) - 1).choose j * (m * p ^ (s - 1) + j - 1).choose j
          : ℕ) : ℤ) := by
  intro p hp m s hm hs
  split_ifs with h7
  · exact seed_strong p s m hp (by omega) hs hm
  · have hM : 0 < m * p ^ (s - 1) := Nat.mul_pos hm (pow_pos hp.pos _)
    have hN : m * p ^ s = p * (m * p ^ (s - 1)) := by
      rw [mul_left_comm, ← pow_succ', show s - 1 + 1 = s by omega]
    have := seed_modE p (m * p ^ (s - 1)) s hp hM (by rw [← hN]; exact dvd_mul_left _ _)
    rw [← hN] at this
    push_cast at this
    exact_mod_cast this

end OMA.SisterSeed


namespace OMA.SisterRank1

open Finset
open scoped Nat

theorem cq (N a b : ℕ) (h : N = a + b) :
    (N.choose a : ℚ) = (N ! : ℚ) / ((a ! : ℚ) * (b ! : ℚ)) := by
  subst h; exact Nat.cast_add_choose ℚ

theorem f1 (N x : ℕ) (h : N = x + 1) : (N ! : ℚ) = ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [Nat.factorial_succ]; push_cast; ring

theorem f2 (N x : ℕ) (h : N = x + 2) :
    (N ! : ℚ) = ((x : ℚ) + 2) * ((x : ℚ) + 1) * (x ! : ℚ) := by
  subst h; rw [show x + 2 = x + 1 + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring

theorem f0 (N x : ℕ) (h : N = x) : (N ! : ℚ) = (x ! : ℚ) := by subst h; rfl

theorem Gt_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Gt_zero (n : ℕ) : Classical.choose Gt_ex n 0 = 0 := (Classical.choose_spec Gt_ex n).1

theorem Gt_succ (n k : ℕ) : Classical.choose Gt_ex n (k + 1) = ((n + 1).choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) * (-11 * (n : ℚ) ^ 2 + (6 * (k : ℚ) - 31) * n + (k : ℚ) ^ 2 + 9 * k - 22) := (Classical.choose_spec Gt_ex n).2 k

theorem wz_term (n k : ℕ) :
    ((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
          ((n + 1 + k).choose k : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Gt_ex) n (k + 1) - (Classical.choose Gt_ex) n k := by
  rcases k with _ | j
  · simp [Gt_zero, Gt_succ]; ring
  · simp only [Gt_zero, Gt_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ j = n + 1 ∨ n + 2 ≤ j) with h | h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 2) (j + 1) (t + 2) (by omega), cq (n + 2 + (j + 1)) (j + 1) (n + 2) (by omega),
        cq (n + 1) (j + 1) (t + 1) (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq n (j + 1) t (by omega), cq (n + (j + 1)) (j + 1) n (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq (n + 1) j (t + 2) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f2 (n + 2) n rfl, f1 (n + 1) n rfl, f1 (j + 1) j rfl, f2 (t + 2) t rfl, f1 (t + 1) t rfl,
        f2 (n + 2 + (j + 1)) (n + j + 1) (by omega), f1 (n + 1 + (j + 1)) (n + j + 1) (by omega),
        f1 (n + (j + 1) + 1) (n + j + 1) (by omega), f0 (n + (j + 1)) (n + j + 1) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      rw [cq (j + 2) (j + 1) 1 (by omega), cq (j + 2 + (j + 1)) (j + 1) (j + 2) (by omega),
        cq (j + 1) (j + 1) 0 (by omega), cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega),
        cq (j + (j + 1) + 1) (j + 1) (j + 1) (by omega), cq (j + 1) j 1 (by omega),
        cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 2) j rfl, f1 (j + 1) j rfl,
        f2 (j + 2 + (j + 1)) (j + j + 1) (by omega), f1 (j + 1 + (j + 1)) (j + j + 1) (by omega),
        f1 (j + (j + 1) + 1) (j + j + 1) (by omega)]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j + 1) ! : ℚ) ≠ 0 := by positivity
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one]
      push_cast
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < n + 1 + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + 1)]
      simp only [Nat.choose_self]
      rw [cq (n + 2 + (n + 1 + 1)) (n + 1 + 1) (n + 2) (by omega),
        cq (n + (n + 1) + 1) (n + 1) (n + 1) (by omega)]
      rw [f2 (n + 2 + (n + 1 + 1)) (n + (n + 1) + 1) (by omega), f1 (n + 2) (n + 1) rfl]
      have h1 : ((n + 1) ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + (n + 1) + 1) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 2 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n + 1 < j)]
      simp

theorem Ht_ex : ∃ f : ℕ → ℕ → ℚ, ∀ n : ℕ, f n 0 = 0 ∧ ∀ k : ℕ, f n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) :=
  ⟨fun n k => match k with
    | 0 => 0
    | k + 1 => 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ), fun _ => ⟨rfl, fun _ => rfl⟩⟩

theorem Ht_zero (n : ℕ) : Classical.choose Ht_ex n 0 = 0 := (Classical.choose_spec Ht_ex n).1

theorem Ht_succ (n k : ℕ) : Classical.choose Ht_ex n (k + 1) = 2 * (n.choose k : ℚ) ^ 2 * ((n + k + 1).choose k : ℚ) := (Classical.choose_spec Ht_ex n).2 k

theorem h_term (n k : ℕ) :
    5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
      - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
      - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)
      = (Classical.choose Ht_ex) n (k + 1) - (Classical.choose Ht_ex) n k := by
  rcases k with _ | j
  · simp [Ht_zero, Ht_succ]; ring
  · simp only [Ht_zero, Ht_succ]
    rcases (by omega : j + 1 ≤ n ∨ j = n ∨ n + 1 ≤ j) with h | h | h
    · obtain ⟨t, ht⟩ : ∃ t, n = j + 1 + t := ⟨n - (j + 1), by omega⟩
      rw [cq (n + 1) (j + 1) (t + 1) (by omega), cq n (j + 1) t (by omega),
        cq (n + (j + 1)) (j + 1) n (by omega), cq (n + 1 + (j + 1)) (j + 1) (n + 1) (by omega),
        cq (n + (j + 1) + 1) (j + 1) (n + 1) (by omega), cq n j (t + 1) (by omega),
        cq (n + j + 1) j (n + 1) (by omega)]
      rw [f1 (n + 1) n rfl, f1 (j + 1) j rfl, f1 (t + 1) t rfl,
        f2 (n + 1 + (j + 1)) (n + j) (by omega), f2 (n + (j + 1) + 1) (n + j) (by omega),
        f1 (n + (j + 1)) (n + j) (by omega), f1 (n + j + 1) (n + j) (by omega)]
      have hq : (n : ℚ) = (j : ℚ) + 1 + (t : ℚ) := by rw [ht]; push_cast; ring
      have h1 : (n ! : ℚ) ≠ 0 := by positivity
      have h2 : (t ! : ℚ) ≠ 0 := by positivity
      have h3 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((n + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      rw [hq]
      field_simp
      ring
    · subst h
      rw [Nat.choose_eq_zero_of_lt (by omega : j < j + 1)]
      simp only [Nat.choose_self]
      rw [cq (j + 1 + (j + 1)) (j + 1) (j + 1) (by omega), cq (j + j + 1) j (j + 1) (by omega)]
      rw [f2 (j + 1 + (j + 1)) (j + j) (by omega), f1 (j + j + 1) (j + j) (by omega),
        f1 (j + 1) j rfl]
      have h1 : (j ! : ℚ) ≠ 0 := by positivity
      have h4 : ((j + j) ! : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : n + 1 < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j + 1),
        Nat.choose_eq_zero_of_lt (by omega : n < j)]
      simp

theorem bb_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ), fun _ => rfl⟩

theorem bb_def : ∀ (n : ℕ), Classical.choose bb_ex n = ∑ k ∈ range (n + 1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((n + k).choose k : ℕ) : ℤ) :=
  Classical.choose_spec bb_ex

theorem cc_ex : ∃ f : ∀ (n : ℕ), ℤ, ∀ (n : ℕ), f n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  ⟨fun (n : ℕ) => ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ), fun _ => rfl⟩

theorem cc_def : ∀ (n : ℕ), Classical.choose cc_ex n = ((∑ j ∈ range (n + 1), n.choose j * (n - 1).choose j * (n + j - 1).choose j : ℕ) : ℤ) :=
  Classical.choose_spec cc_ex

theorem sum_ext (n N : ℕ) (hN : n + 1 ≤ N) (f : ℕ → ℚ) (hf : ∀ k, n < k → f k = 0) :
    ∑ k ∈ range N, f k = ∑ k ∈ range (n + 1), f k := by
  symm
  apply Finset.sum_subset
  · intro x hx; simp only [mem_range] at hx ⊢; omega
  · intro k hk hk'
    simp only [mem_range, not_lt] at hk hk'
    exact hf k (by omega)

theorem bb_q (n N : ℕ) (hN : n + 1 ≤ N) :
    (((Classical.choose bb_ex) n : ℤ) : ℚ) = ∑ k ∈ range N, (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) := by
  rw [sum_ext n N hN]
  · simp only [bb_def]; push_cast; rfl
  · intro k hk; rw [Nat.choose_eq_zero_of_lt hk]; simp

theorem apery_rec (n : ℕ) :
    ((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) =
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) + ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n := by
  have hq : ((n : ℚ) + 2) ^ 2 * (((Classical.choose bb_ex) (n + 2) : ℤ) : ℚ)
      - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ)
      - ((n : ℚ) + 1) ^ 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 3),
        (((n : ℚ) + 2) ^ 2 * ((n + 2).choose k : ℚ) ^ 2 * ((n + 2 + k).choose k : ℚ)
        - (11 * ((n : ℚ) + 1) ^ 2 + 11 * ((n : ℚ) + 1) + 3) * ((n + 1).choose k : ℚ) ^ 2 *
            ((n + 1 + k).choose k : ℚ)
        - ((n : ℚ) + 1) ^ 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => wz_term n k), sum_range_sub]
      simp [Gt_zero, Gt_succ]
    rw [bb_q (n + 2) (n + 3) (by omega), bb_q (n + 1) (n + 3) (by omega), bb_q n (n + 3) (by omega),
      ← hs, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((((n : ℤ) + 2) ^ 2 * (Classical.choose bb_ex) (n + 2) -
      (11 * ((n : ℤ) + 1) ^ 2 + 11 * ((n : ℤ) + 1) + 3) * (Classical.choose bb_ex) (n + 1) - ((n : ℤ) + 1) ^ 2 * (Classical.choose bb_ex) n : ℤ)
      : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

theorem cc_succ (n : ℕ) :
    (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) = ∑ k ∈ range (n + 2),
      ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ) := by
  simp only [cc_def]; push_cast
  apply sum_congr rfl
  intro k _
  rw [show n + 1 + k - 1 = n + k by omega]

theorem five_c (n : ℕ) : 5 * (Classical.choose cc_ex) (n + 1) = (Classical.choose bb_ex) (n + 1) + 2 * (Classical.choose bb_ex) n := by
  have hq : 5 * (((Classical.choose cc_ex) (n + 1) : ℤ) : ℚ) - (((Classical.choose bb_ex) (n + 1) : ℤ) : ℚ) - 2 * (((Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by
    have hs : ∑ k ∈ range (n + 2),
        (5 * ((n + 1).choose k : ℚ) * (n.choose k : ℚ) * ((n + k).choose k : ℚ)
        - ((n + 1).choose k : ℚ) ^ 2 * ((n + 1 + k).choose k : ℚ)
        - 2 * (n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ)) = 0 := by
      rw [sum_congr rfl (fun k _ => h_term n k), sum_range_sub]
      simp [Ht_zero, Ht_succ]
    rw [cc_succ, bb_q (n + 1) (n + 2) (by omega), bb_q n (n + 2) (by omega), ← hs, mul_sum, mul_sum,
      ← sum_sub_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have : ((5 * (Classical.choose cc_ex) (n + 1) - (Classical.choose bb_ex) (n + 1) - 2 * (Classical.choose bb_ex) n : ℤ) : ℚ) = 0 := by push_cast; exact hq
  have := (Int.cast_eq_zero).1 this
  linear_combination this

end OMA.SisterRank1

open Finset

namespace A727Res

def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n.choose k)^2 * (n + k).choose k

theorem apery_match (n : ℕ) :
    (aperyZetaTwo n : ℤ) = Classical.choose OMA.SisterRank1.bb_ex n := by
  simp only [aperyZetaTwo, OMA.SisterRank1.bb_def, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

end A727Res

open A727Res

/- moment.Interior -/
section


open Finset
namespace A362728.Deform
namespace FilePrivate_moment_Interior
end FilePrivate_moment_Interior
open FilePrivate_moment_Interior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem FilePrivate_moment_Interior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem FilePrivate_moment_Interior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem FilePrivate_moment_Interior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def FilePrivate_moment_Interior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def FilePrivate_moment_Interior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem FilePrivate_moment_Interior.step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem FilePrivate_moment_Interior.step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← Nat.cast_one (R:=R),← Nat.cast_add,← Nat.cast_add,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

end A362728.Deform

end

/- finitefield.MidRec -/
section


open Finset

namespace A362728.MidRec
namespace FilePrivate_finitefield_MidRec
end FilePrivate_finitefield_MidRec
open FilePrivate_finitefield_MidRec

private def FilePrivate_finitefield_MidRec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem FilePrivate_finitefield_MidRec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem FilePrivate_finitefield_MidRec.up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem FilePrivate_finitefield_MidRec.diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def FilePrivate_finitefield_MidRec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem FilePrivate_finitefield_MidRec.step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

end A362728.MidRec

end


/- heighttwo.structural.Terminating -/
section


open Finset

namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def FilePrivate_heighttwo_structural_Terminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem FilePrivate_heighttwo_structural_Terminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem FilePrivate_heighttwo_structural_Terminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma FilePrivate_heighttwo_structural_Terminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma FilePrivate_heighttwo_structural_Terminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem FilePrivate_heighttwo_structural_Terminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

def primeWeight (e p i : ℕ) : ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i

theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1), primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) := by
  let R := ZMod (p^6)
  have pn : (p:R)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni : IsNilpotent ((p:R)^2) := ⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k : ℕ) : R := (k:R)*((k:R)^2+(p:R)^2)
  let u (k : ℕ) : R := ∏ j ∈ range k, (v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := ZMod.inv_mul_of_unit _ vunit
    have hv' : u (k+1)*v (k+1)=u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating
namespace FilePrivate_heighttwo_structural_Terminating
end FilePrivate_heighttwo_structural_Terminating
open FilePrivate_heighttwo_structural_Terminating

def reduceSix (p : ℕ) : ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) _

private theorem FilePrivate_heighttwo_structural_Terminating.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^4*z=0) : reduceSix p z=0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^6 ∣ p^4*z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb : p^4*p^2 ∣ p^4*z.val := by calc
    p^4*p^2 = p^6 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh

theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = reduceSix p z := by
  let f := reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have ku : IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv : (((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]

end A362728.HeightTwo.Terminating


namespace A362728.HeightTwo.Terminating

theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = (z:ZMod (p^2)) := by
  obtain ⟨w,hw⟩ := hz
  let S := ZMod (p^6)
  have hw' := congrArg (fun i : ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil : (p:S)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz' : (p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S) := by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'

end A362728.HeightTwo.Terminating

end

open Finset

namespace A727Res

/-- A208675(k) = Sum_{j=0..k} C(k,j) C(k-1,j) C(k+j-1,j) (the same formula as the A362726 statement). -/
def A208675 (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j

/-- The contiguous relation 5 c(n+1) = b(n+1) + 2 b(n), read in any ZMod q. -/
theorem five_coeff (q n : ℕ) :
    5 * (A208675 (n + 1) : ZMod q) =
      (aperyZetaTwo (n + 1) : ZMod q) + 2 * (aperyZetaTwo n : ZMod q) := by
  have h := congrArg (fun z : ℤ => (z : ZMod q)) (OMA.SisterRank1.five_c n)
  rw [← apery_match, ← apery_match, OMA.SisterRank1.cc_def] at h
  simp only [Int.cast_mul, Int.cast_add, Int.cast_ofNat, Int.cast_natCast] at h
  exact h

theorem choose_wrap (p n k : ℕ) (hp : p.Prime)
    (hn : n < p) (hk : k < p) (hwrap : p ≤ n + k) :
    ((n + k).choose k : ZMod p) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  have h := Nat.Prime.dvd_choose_add hp hk hn (by omega)
  rwa [add_comm k n] at h

theorem bend0 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 1) : ZMod p) = 1 := by
  unfold aperyZetaTwo
  rw [Nat.cast_sum, sum_range_succ']
  rw [sum_eq_zero, zero_add]
  · simp
  · intro k hk
    have hk' := mem_range.mp hk
    rw [Nat.cast_mul, choose_wrap p (p - 1) (k + 1) hp (by omega) (by omega) (by omega), mul_zero]

theorem bend1 (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (aperyZetaTwo (p - 2) : ZMod p) = -3 := by
  unfold aperyZetaTwo
  rw [Nat.cast_sum, show p - 2 + 1 = (p - 3) + 1 + 1 by omega, sum_range_succ', sum_range_succ']
  rw [sum_eq_zero, zero_add]
  · have h2 : ((p - 2 : ℕ) : ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p), ZMod.natCast_self]; ring
    have h1 : ((p - 2 + 1 : ℕ) : ZMod p) = -1 := by
      rw [show p - 2 + 1 = p - 1 by omega, Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self]; ring
    simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add, Nat.add_zero, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_one, one_pow, mul_one]
    rw [h1, h2]
    ring
  · intro k hk
    have hk' := mem_range.mp hk
    rw [Nat.cast_mul, choose_wrap p (p - 2) (k + 1 + 1) hp (by omega) (by omega) (by omega), mul_zero]

theorem b_rec (p n : ℕ) :
    ((n : ZMod p) + 2) ^ 2 * (aperyZetaTwo (n + 2) : ZMod p) =
      (11 * ((n : ZMod p) + 1) ^ 2 + 11 * ((n : ZMod p) + 1) + 3) * (aperyZetaTwo (n + 1) : ZMod p) +
        ((n : ZMod p) + 1) ^ 2 * (aperyZetaTwo n : ZMod p) := by
  have h := congrArg (fun t : ℕ => (t : ZMod p)) (A362728.MidRec.apery_recurrence n)
  push_cast at h
  linear_combination h

/-- Reversal of the Apery numbers modulo a prime: b(p-1-n) = (-1)^n b(n). -/
theorem apery_reflect (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) (n : ℕ) (hn : n < p) :
    (aperyZetaTwo (p - 1 - n) : ZMod p) = (-1 : ZMod p) ^ n * (aperyZetaTwo n : ZMod p) := by
  haveI : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | (_ | k)
    · rw [Nat.sub_zero, bend0 p hp hp7]; simp [aperyZetaTwo]
    · rw [show p - 1 - 1 = p - 2 by omega, bend1 p hp hp7]
      simp [aperyZetaTwo, sum_range_succ] <;> norm_num
    · have hk := ih k (by omega) (by omega)
      have hks := ih (k + 1) (by omega) (by omega)
      let m := p - 3 - k
      have hm : m + (k + 3) = p := by dsimp [m]; omega
      have hmcast : (m : ZMod p) = -((k : ZMod p) + 3) := by
        have h := congrArg (fun n : ℕ => (n : ZMod p)) hm
        push_cast at h
        rw [ZMod.natCast_self] at h
        linear_combination h
      have h0 := b_rec p m
      have h1 := b_rec p k
      rw [hmcast, show m + 2 = p - 1 - k by dsimp [m]; omega,
        show m + 1 = p - 1 - (k + 1) by dsimp [m]; omega, hk, hks] at h0
      have hsign : ((-1 : ZMod p) ^ k) * ((k : ZMod p) + 1) ^ 2 * (aperyZetaTwo k : ZMod p) -
          (-1 : ZMod p) ^ k *
            (11 * ((k : ZMod p) + 1) ^ 2 + 11 * ((k : ZMod p) + 1) + 3) *
            (-(aperyZetaTwo (k + 1) : ZMod p)) =
          ((k : ZMod p) + 2) ^ 2 * (aperyZetaTwo m : ZMod p) := by
        rw [pow_succ] at h0
        linear_combination h0
      have hne : ((k : ZMod p) + 2) ^ 2 ≠ 0 := by
        apply pow_ne_zero
        intro h
        have hd := (ZMod.natCast_eq_zero_iff (k + 2) p).mp (by push_cast; exact h)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
      apply mul_left_cancel₀ hne
      rw [show p - 1 - (k + 2) = m by dsimp [m]; omega, ← hsign, pow_add]
      norm_num
      linear_combination -((-1 : ZMod p) ^ k) * h1

/-- The 726 endpoint: b(p) + 2 b(p-1) - 5 = 5 (c(p) - c(1)) is divisible by p^3 (the seed). -/
theorem endpoint_dvd (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (p : ℤ) ^ 3 ∣ (aperyZetaTwo p : ℤ) + 2 * (aperyZetaTwo (p - 1) : ℤ) - 5 := by
  have hs := OMA.SisterSeed.seed_full p hp 1 1 (by decide) (by decide)
  simp only [if_pos h7, Nat.mul_one, pow_one, Nat.sub_self, pow_zero, one_mul] at hs
  have h5 := OMA.SisterRank1.five_c (p - 1)
  rw [show p - 1 + 1 = p by omega, ← apery_match, ← apery_match, OMA.SisterRank1.cc_def] at h5
  have hc1 : ((∑ j ∈ range (1 + 1), (1 : ℕ).choose j * (1 - 1).choose j * (1 + j - 1).choose j : ℕ) : ℤ) = 1 := by
    decide
  rw [hc1] at hs
  obtain ⟨w, hw⟩ := hs
  exact ⟨5 * w, by linear_combination -h5 + 5 * hw⟩

private def reduceToPrime (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

theorem weight_bridge (p s : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : 0 < s) (hsp : s < p) :
    25 * (((A208675 s * A208675 (p - s) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) =
      -reduceToPrime p (A362728.HeightTwo.Terminating.primeWeight 2 p s) := by
  let ψ := reduceToPrime p
  change _ = -ψ _
  haveI : Fact p.Prime := ⟨hp⟩
  have u : IsUnit (s : ZMod (p ^ 2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt hs hsp)
  have hinv : (s : ZMod p)⁻¹ = ψ ((s : ZMod (p ^ 2))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    simpa only [map_mul, map_natCast, map_one] using
      congrArg ψ (ZMod.mul_inv_of_unit _ u)
  have hr0 := apery_reflect p hp hp7 (s - 1) (by omega)
  have hr1 := apery_reflect p hp hp7 s hsp
  rw [show p - 1 - (s - 1) = p - s by omega] at hr0
  rw [show p - 1 - s = p - s - 1 by omega] at hr1
  have hpows : (-1 : ZMod p) ^ s = -((-1 : ZMod p) ^ (s - 1)) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    rw [pow_succ, mul_neg_one]
  rw [hpows] at hr1
  have e1 := five_coeff p (s - 1)
  have e2 := five_coeff p (p - s - 1)
  rw [show s - 1 + 1 = s by omega] at e1
  rw [show p - s - 1 + 1 = p - s by omega] at e2
  unfold A362728.HeightTwo.Terminating.primeWeight A362728.HeightTwo.Terminating.weighted
    A362728.HeightTwo.Terminating.B
  simp only [map_mul, map_sub, map_add, map_pow, map_neg, map_one, map_natCast, map_ofNat,
    ← hinv, inv_pow]
  rw [Nat.cast_mul]
  have key : (25 : ZMod p) * ((A208675 s : ZMod p) * (A208675 (p - s) : ZMod p)) =
      ((aperyZetaTwo s : ZMod p) + 2 * (aperyZetaTwo (s - 1) : ZMod p)) *
        ((aperyZetaTwo (p - s) : ZMod p) + 2 * (aperyZetaTwo (p - s - 1) : ZMod p)) := by
    rw [← e1, ← e2]; ring
  rw [show (25 : ZMod p) * ((A208675 s : ZMod p) * (A208675 (p - s) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) =
      (25 : ZMod p) * ((A208675 s : ZMod p) * (A208675 (p - s) : ZMod p)) * ((s : ZMod p) ^ 2)⁻¹ by ring,
    key, hr0, hr1]
  ring

/-- The residue S_p = 0 mod p for every prime p at least 7. -/
theorem residue (p : ℕ) (hp : p.Prime) (hp7 : 7 ≤ p) :
    (∑ s ∈ Finset.Ico 1 p, ((A208675 s * A208675 (p - s) : ℕ) : ZMod p) * ((s : ZMod p) ^ 2)⁻¹) = 0 := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, hw⟩ := endpoint_dvd p hp hp7
  have hd : (p : ℤ) ^ 4 ∣ (aperyZetaTwo p : ℤ) + 2 * (aperyZetaTwo (p - 1) : ℤ) - 5 -
      (p : ℤ) ^ 2 * ((p : ℤ) * w) := by
    rw [hw]
    have h : (p : ℤ) ^ 3 * w - (p : ℤ) ^ 2 * ((p : ℤ) * w) = 0 := by ring
    rw [h]
    exact dvd_zero _
  have hs := A362728.HeightTwo.Terminating.signed_residue_integer hp hp7 ((p : ℤ) * w) hd
  let φ := reduceToPrime p
  have hzero : (∑ j ∈ range (p - 1), φ (A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1))) = 0 := by
    have hh := congrArg φ hs
    simpa only [map_sum, map_intCast, map_mul, map_natCast, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul] using hh
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro hz
    have hd5 := (ZMod.natCast_eq_zero_iff 5 p).mp (show ((5 : ℕ) : ZMod p) = 0 from hz)
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p) hd5
  have h25 : (25 : ZMod p) ≠ 0 := by
    rw [show (25 : ZMod p) = 5 * 5 by norm_num]
    exact mul_ne_zero h5 h5
  have hc : ∀ j ∈ range (p - 1),
      25 * (((A208675 (1 + j) * A208675 (p - (1 + j)) : ℕ) : ZMod p) * (((1 + j : ℕ) : ZMod p) ^ 2)⁻¹) =
        -φ (A362728.HeightTwo.Terminating.primeWeight 2 p (j + 1)) := by
    intro j hj
    rw [add_comm 1 j]
    exact weight_bridge p (j + 1) hp hp7 (by omega) (by have := mem_range.mp hj; omega)
  apply (mul_eq_zero.mp _).resolve_left h25
  rw [mul_sum, sum_Ico_eq_sum_range, sum_congr rfl hc, sum_neg_distrib, hzero, neg_zero]

end A727Res



namespace SisterSteps.AltA208675

open Finset

/-- One Pascal step for an alternating binomial sum. -/
theorem alt_pascal (N : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)) := by
  have hA : ∑ i ∈ range (N + 2), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i := by
    rw [sum_range_succ (n := N + 1), Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul,
      add_zero]
  have hB := sum_range_succ' (fun i => (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i) (N + 1)
  have hC := sum_range_succ' (fun i => (-1 : ℤ) ^ i * ((N + 1).choose i : ℤ) * f i) (N + 1)
  simp only [Nat.choose_succ_succ', Nat.cast_add, Nat.choose_zero_right, pow_zero,
    Nat.cast_one, one_mul] at hB hC
  rw [hC]
  have hD : ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * (f i - f (i + 1)) =
      ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * f i +
        ∑ i ∈ range (N + 1), (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [hD, ← hA, hB]
  have hE : ∀ i ∈ range (N + 1),
      (-1 : ℤ) ^ (i + 1) * ((N.choose i : ℤ) + (N.choose (i + 1) : ℤ)) * f (i + 1) =
        (-1 : ℤ) ^ (i + 1) * (N.choose (i + 1) : ℤ) * f (i + 1) +
          (-1 : ℤ) ^ (i + 1) * (N.choose i : ℤ) * f (i + 1) := by
    intro i _
    ring
  rw [sum_congr rfl hE, sum_add_distrib]
  ring

/-- The finite-difference identity behind the alternating sum. -/
theorem fd (M n N : ℕ) :
    ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((M + (N - i)).choose (n + N) : ℤ) =
      (M.choose n : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [alt_pascal N (fun i => ((M + (N + 1 - i)).choose (n + (N + 1)) : ℤ)), ← ih]
    apply sum_congr rfl
    intro i hi
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : M + (N + 1 - i) = (M + (N - i)) + 1 := by omega
    have e2 : M + (N + 1 - (i + 1)) = M + (N - i) := by omega
    have e3 : n + (N + 1) = (n + N) + 1 := by omega
    rw [e1, e2, e3, Nat.choose_succ_succ', Nat.cast_add]
    ring

/-- Two ways to pick two disjoint subsets. -/
theorem choose_swap (n i a : ℕ) :
    n.choose i * (n - i).choose a = n.choose a * (n - a).choose i := by
  by_cases h : i + a ≤ n
  · have h1 := Nat.choose_mul (n := n) (k := i + a) (s := i) (by omega)
    have h2 := Nat.choose_mul (n := n) (k := i + a) (s := a) (by omega)
    rw [show i + a - i = a by omega] at h1
    rw [show i + a - a = i by omega] at h2
    rw [← h1, ← h2, Nat.choose_symm_add]
  · rw [not_le] at h
    have hl : n.choose i * (n - i).choose a = 0 := by
      rcases le_or_gt i n with hi | hi
      · rw [Nat.choose_eq_zero_of_lt (show n - i < a by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt hi, zero_mul]
    have hr : n.choose a * (n - a).choose i = 0 := by
      rcases le_or_gt a n with ha | ha
      · rw [Nat.choose_eq_zero_of_lt (show n - a < i by omega), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt ha, zero_mul]
    rw [hl, hr]

/-- Steps 1-3: Vandermonde on one factor, swap, and the finite difference. -/
theorem alt_eq_mid (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ) := by
  have hsq : ∀ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
      ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ∑ a ∈ range (n + 1), (n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((-1 : ℤ) ^ i * ((n - a).choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have e1 : (2 * (n + 1) - i - 1).choose (n + 1 - i) = (2 * n + 1 - i).choose n := by
      rw [show 2 * (n + 1) - i - 1 = 2 * n + 1 - i by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have e2 : ((2 * n + 1 - i).choose n : ℤ) =
        ∑ a ∈ range (n + 1), ((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ) := by
      rw [show 2 * n + 1 - i = (n - i) + (n + 1) by omega, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => (n - i).choose x * (n + 1).choose y)]
      push_cast
      rfl
    have hX : (-1 : ℤ) ^ i * ((n.choose i : ℕ) : ℤ) * (((2 * n + 1 - i).choose n : ℕ) : ℤ) ^ 2 =
        ∑ a ∈ range (n + 1), (-1 : ℤ) ^ i * (n.choose i : ℤ) * ((2 * n + 1 - i).choose n : ℤ) *
          (((n - i).choose a : ℤ) * ((n + 1).choose (n - a) : ℤ)) := by
      rw [← mul_sum, ← e2]; ring
    rw [Nat.add_sub_cancel, e1, hX]
    apply sum_congr rfl
    intro a ha
    have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hs : (n + 1).choose (n - a) = (n + 1).choose (a + 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hw : ((n.choose i : ℕ) : ℤ) * ((n - i).choose a : ℤ) =
        (n.choose a : ℤ) * ((n - a).choose i : ℤ) := by
      exact_mod_cast choose_swap n i a
    rw [hs]
    linear_combination ((-1 : ℤ) ^ i * ((2 * n + 1 - i).choose n : ℤ) *
      ((n + 1).choose (a + 1) : ℤ)) * hw
  rw [sum_congr rfl hsq, sum_comm]
  apply sum_congr rfl
  intro a ha
  have ha' : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [← mul_sum]
  congr 1
  have hsub : range (n - a + 1) ⊆ range (n + 1) := by
    intro x hx
    simp only [mem_range] at hx ⊢
    omega
  rw [← sum_subset hsub (fun i _ hi => by
    have : n - a < i := by simpa using hi
    rw [Nat.choose_eq_zero_of_lt this]; simp)]
  rw [← fd (n + a + 1) a (n - a)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n - a := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + a + 1 + (n - a - i) = 2 * n + 1 - i by omega, show a + (n - a) = n by omega]

/-- The key ratio identity used in the telescoping step. -/
theorem key (n b : ℕ) :
    (n.choose (b + 1) : ℤ) * ((n + b + 1).choose b : ℤ) =
      (n.choose b : ℤ) * (((n + b + 1).choose (b + 1) : ℤ) - ((n + b + 1).choose b : ℤ)) := by
  have hb : (b : ℤ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hb
  rcases le_or_gt b n with h | h
  · have h1 : (n.choose (b + 1) : ℤ) * ((b : ℤ) + 1) = (n.choose b : ℤ) * ((n : ℤ) - b) := by
      have := Nat.choose_succ_right_eq n b
      have hc : ((n - b : ℕ) : ℤ) = (n : ℤ) - b := by push_cast [Nat.cast_sub h]; ring
      rw [← hc]
      exact_mod_cast this
    have h2 : ((n + b + 1).choose (b + 1) : ℤ) * ((b : ℤ) + 1) =
        ((n + b + 1).choose b : ℤ) * ((n : ℤ) + 1) := by
      have := Nat.choose_succ_right_eq (n + b + 1) b
      rw [show n + b + 1 - b = n + 1 by omega] at this
      exact_mod_cast this
    linear_combination ((n + b + 1).choose b : ℤ) * h1 - (n.choose b : ℤ) * h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < b + 1 by omega)]
    simp

/-- Step 4: the telescoping partial sums. -/
theorem tele (n m : ℕ) :
    ∑ a ∈ range (m + 1), ((n.choose a : ℤ) * ((n + 1).choose (a + 1) : ℤ) *
        ((n + a + 1).choose a : ℤ) -
      ((n + 1).choose a : ℤ) * (n.choose a : ℤ) * ((n + a).choose a : ℤ)) =
      (n.choose (m + 1) : ℤ) * (n.choose m : ℤ) * ((n + m + 1).choose m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hk := key n m
    have p1 : ((n + 1).choose (m + 1 + 1) : ℤ) = (n.choose (m + 1) : ℤ) + (n.choose (m + 2) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p2 : ((n + 1).choose (m + 1) : ℤ) = (n.choose m : ℤ) + (n.choose (m + 1) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have p3 : ((n + m + 1 + 1).choose (m + 1) : ℤ) =
        ((n + m + 1).choose m : ℤ) + ((n + m + 1).choose (m + 1) : ℤ) := by
      rw [Nat.choose_succ_succ', Nat.cast_add]
    have e4 : n + (m + 1) + 1 = n + m + 1 + 1 := by ring
    have e5 : n + (m + 1) = n + m + 1 := by ring
    rw [e4, e5, p1, p2, p3]
    linear_combination (n.choose (m + 1) : ℤ) * hk

/-- The alternating form equals the triple-binomial form (index shifted by one). -/
theorem alt_eq_succ (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : ℤ) ^ i * ((n + 1 - 1).choose i : ℤ) *
        ((2 * (n + 1) - i - 1).choose (n + 1 - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (n + 1 + 1), (n + 1).choose j * (n + 1 - 1).choose j *
        (n + 1 + j - 1).choose j : ℕ) : ℤ) := by
  rw [alt_eq_mid]
  have ht := tele n n
  rw [Nat.choose_succ_self, Nat.cast_zero, zero_mul, zero_mul, sum_sub_distrib, sub_eq_zero] at ht
  rw [ht, Nat.add_sub_cancel]
  push_cast
  conv_rhs => rw [sum_range_succ]
  simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro j _
  rw [show n + 1 + j - 1 = n + j by omega]

/-- The alternating binomial sum of A362727 equals A208675 for every k at least 1. -/
theorem alt_eq_A208675 (k : ℕ) (hk : 0 < k) :
    ∑ i ∈ range k, (-1 : ℤ) ^ i * ((k - 1).choose i : ℤ) * ((2 * k - i - 1).choose (k - i) : ℤ) ^ 2 =
      ((∑ j ∈ range (k + 1), k.choose j * (k - 1).choose j * (k + j - 1).choose j : ℕ) : ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact alt_eq_succ n

end SisterSteps.AltA208675

namespace A729Refl

open Finset

/-- Forward finite difference of a binomial column. -/
theorem fd' (M n N : ℕ) :
    ∑ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) * ((M + i).choose (n + N) : ℤ) =
      (-1 : ℤ) ^ N * (M.choose n : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show N + 1 + 1 = N + 2 by ring,
      SisterSteps.AltA208675.alt_pascal N (fun i => ((M + i).choose (n + (N + 1)) : ℤ))]
    have h : ∀ i ∈ range (N + 1), (-1 : ℤ) ^ i * (N.choose i : ℤ) *
        (((M + i).choose (n + (N + 1)) : ℤ) - ((M + (i + 1)).choose (n + (N + 1)) : ℤ)) =
        -((-1 : ℤ) ^ i * (N.choose i : ℤ) * ((M + i).choose (n + N) : ℤ)) := by
      intro i _
      rw [show M + (i + 1) = (M + i) + 1 by omega, show n + (N + 1) = (n + N) + 1 by omega,
        Nat.choose_succ_succ', Nat.cast_add]
      ring
    rw [sum_congr rfl h, sum_neg_distrib, ih]
    ring

/-- Orthogonality: sum_j (-1)^j C(s,j) C(s+j,j) C(j,k) = (-1)^s C(s,k) C(s+k,k). -/
theorem orth (s k : ℕ) :
    ∑ j ∈ range (s + 1), (-1 : ℤ) ^ j * (s.choose j : ℤ) * ((s + j).choose j : ℤ) * (j.choose k : ℤ) =
      (-1 : ℤ) ^ s * (s.choose k : ℤ) * ((s + k).choose k : ℤ) := by
  rcases lt_or_ge s k with hks | hks
  · rw [Nat.choose_eq_zero_of_lt hks]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    apply sum_eq_zero
    intro j hj
    have : j < k := by have := mem_range.mp hj; omega
    rw [Nat.choose_eq_zero_of_lt this]; simp
  · rw [← sum_range_add_sum_Ico _ (show k ≤ s + 1 by omega)]
    have h0 : ∑ j ∈ range k, (-1 : ℤ) ^ j * (s.choose j : ℤ) * ((s + j).choose j : ℤ) *
        (j.choose k : ℤ) = 0 := by
      apply sum_eq_zero
      intro j hj
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]; simp
    rw [h0, zero_add, sum_Ico_eq_sum_range, show s + 1 - k = (s - k) + 1 by omega]
    have h1 : ∀ i ∈ range (s - k + 1), (-1 : ℤ) ^ (k + i) * (s.choose (k + i) : ℤ) *
        ((s + (k + i)).choose (k + i) : ℤ) * ((k + i).choose k : ℤ) =
        (-1 : ℤ) ^ k * (s.choose k : ℤ) * ((-1 : ℤ) ^ i * ((s - k).choose i : ℤ) *
          (((s + k) + i).choose (k + (s - k)) : ℤ)) := by
      intro i _
      have hcm : s.choose (k + i) * (k + i).choose k = s.choose k * (s - k).choose i := by
        rw [Nat.choose_mul (by omega : k ≤ k + i), show k + i - k = i by omega]
      have hcm' : (s.choose (k + i) : ℤ) * ((k + i).choose k : ℤ) =
          (s.choose k : ℤ) * ((s - k).choose i : ℤ) := by exact_mod_cast hcm
      have hc2 : (s + (k + i)).choose (k + i) = ((s + k) + i).choose (k + (s - k)) := by
        rw [show k + (s - k) = s by omega, show s + k + i = s + (k + i) by omega]
        exact Nat.choose_symm_add.symm
      rw [hc2, pow_add]
      linear_combination ((-1 : ℤ) ^ k * (-1 : ℤ) ^ i * ((((s + k) + i).choose (k + (s - k)) : ℕ) : ℤ)) * hcm'
    rw [sum_congr rfl h1, ← mul_sum, fd' (s + k) k (s - k)]
    rw [show (-1 : ℤ) ^ s = (-1) ^ k * (-1) ^ (s - k) by rw [← pow_add]; congr 1; omega]
    ring

/-- Vandermonde in the form C(n+j,j) = sum_k C(n,k) C(j,k). -/
theorem vand (n j : ℕ) :
    ((n + j).choose j : ℤ) = ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (j.choose k : ℤ) := by
  have h1 : ((n + j).choose j : ℤ) =
      ∑ k ∈ range (j + 1), (n.choose k : ℤ) * (j.choose (j - k) : ℤ) := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => n.choose a * j.choose b)]
    push_cast
    rfl
  have h2 : ∑ k ∈ range (j + 1), (n.choose k : ℤ) * (j.choose (j - k) : ℤ) =
      ∑ k ∈ range (j + 1), (n.choose k : ℤ) * (j.choose k : ℤ) := by
    apply sum_congr rfl
    intro k hk
    rw [Nat.choose_symm (by have := mem_range.mp hk; omega)]
  have hA : ∑ k ∈ range (j + 1), (n.choose k : ℤ) * (j.choose k : ℤ) =
      ∑ k ∈ range (n + j + 1), (n.choose k : ℤ) * (j.choose k : ℤ) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      have : j < x := by simp only [mem_range, not_lt] at hx; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
  have hB : ∑ k ∈ range (n + 1), (n.choose k : ℤ) * (j.choose k : ℤ) =
      ∑ k ∈ range (n + j + 1), (n.choose k : ℤ) * (j.choose k : ℤ) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      have : n < x := by simp only [mem_range, not_lt] at hx; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
  rw [h1, h2, hA, hB]

/-- Exact integer identity: sum_j (-1)^j C(s,j) C(s+j-1,j) C(s+j,j) = (-1)^s A108628(s-1), s = n+1. -/
theorem refl_int (n : ℕ) :
    ∑ j ∈ range (n + 1 + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((n + 1 + j - 1).choose j : ℤ) *
        ((n + 1 + j).choose j : ℤ) =
      (-1 : ℤ) ^ (n + 1) * (OMA.S_oeis_a362729.c n : ℤ) := by
  have h1 : ∀ j ∈ range (n + 1 + 1), (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
      ((n + 1 + j - 1).choose j : ℤ) * ((n + 1 + j).choose j : ℤ) =
      ∑ k ∈ range (n + 1), (n.choose k : ℤ) * ((-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
        ((n + 1 + j).choose j : ℤ) * (j.choose k : ℤ)) := by
    intro j _
    rw [show n + 1 + j - 1 = n + j by omega, vand n j, mul_sum, sum_mul]
    apply sum_congr rfl
    intro k _
    ring
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ k ∈ range (n + 1), ∑ j ∈ range (n + 1 + 1), (n.choose k : ℤ) *
      ((-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) * ((n + 1 + j).choose j : ℤ) * (j.choose k : ℤ)) =
      (-1 : ℤ) ^ (n + 1) * ((n.choose k : ℤ) * ((n + 1).choose k : ℤ) * ((n + k + 1).choose k : ℤ)) := by
    intro k _
    rw [← mul_sum, orth (n + 1) k, show n + 1 + k = n + k + 1 by omega]
    ring
  rw [sum_congr rfl h2, ← mul_sum]
  unfold OMA.S_oeis_a362729.c
  push_cast
  rfl

variable {p : ℕ} [hp : Fact p.Prime]

/-- Two sequences with the same first-order recurrence agree below p. -/
theorem seq_eq (L R f : ℕ → ZMod p) (h0 : L 0 = R 0)
    (hL : ∀ j : ℕ, ((j : ZMod p) + 1) * L (j + 1) = f j * L j)
    (hR : ∀ j : ℕ, ((j : ZMod p) + 1) * R (j + 1) = f j * R j) : ∀ j : ℕ, j < p → L j = R j := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    have hne : ((j : ZMod p) + 1) ≠ 0 := by
      have h : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hd
        exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact_mod_cast h
    apply mul_left_cancel₀ hne
    rw [hL, hR, ih (by omega)]

theorem choose_step (n j : ℕ) :
    ((j : ZMod p) + 1) * (n.choose (j + 1) : ZMod p) = ((n : ZMod p) - j) * (n.choose j : ZMod p) := by
  rcases le_or_gt j n with h | h
  · have := Nat.choose_succ_right_eq n j
    have hc : ((n.choose (j + 1) * (j + 1) : ℕ) : ZMod p) = ((n.choose j * (n - j) : ℕ) : ZMod p) := by
      rw [this]
    push_cast [Nat.cast_sub h] at hc
    linear_combination hc
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < j + 1)]
    simp

theorem neg_step (a j : ℕ) :
    ((j : ZMod p) + 1) * ((-1 : ZMod p) ^ (j + 1) * ((a + (j + 1)).choose (j + 1) : ZMod p)) =
      (-(a : ZMod p) - 1 - j) * ((-1 : ZMod p) ^ j * ((a + j).choose j : ZMod p)) := by
  have := Nat.add_one_mul_choose_eq (a + j) j
  have hc : (((a + j + 1) * (a + j).choose j : ℕ) : ZMod p) =
      (((a + j + 1).choose (j + 1) * (j + 1) : ℕ) : ZMod p) := by rw [this]
  push_cast at hc
  rw [show a + (j + 1) = a + j + 1 by omega, pow_succ]
  linear_combination ((-1 : ZMod p) ^ j) * hc

/-- C(p-1-a, j) = (-1)^j C(a+j, j) in ZMod p, for a, j < p. -/
theorem neg_choose (a j : ℕ) (ha : a < p) (hj : j < p) :
    ((p - 1 - a).choose j : ZMod p) = (-1 : ZMod p) ^ j * ((a + j).choose j : ZMod p) := by
  have hcast : ((p - 1 - a : ℕ) : ZMod p) = -(a : ZMod p) - 1 := by
    rw [Nat.cast_sub (show a ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self]
    push_cast
    ring
  refine seq_eq (fun j => ((p - 1 - a).choose j : ZMod p))
    (fun j => (-1 : ZMod p) ^ j * ((a + j).choose j : ZMod p))
    (fun j => (-(a : ZMod p) - 1 - j)) (by simp) ?_ ?_ j hj
  · intro i
    rw [choose_step, hcast]
  · intro i
    exact neg_step a i

/-- A208675(p-s) = (-1)^s A108628(s-1) in ZMod p, for 1 <= s < p. -/
theorem refl_mod (s : ℕ) (h1 : 1 ≤ s) (h2 : s < p) :
    ((A727Res.A208675 (p - s) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ s * ((OMA.S_oeis_a362729.c (s - 1) : ℕ) : ZMod p) := by
  obtain ⟨n, rfl⟩ : ∃ n, s = n + 1 := ⟨s - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hR : (-1 : ZMod p) ^ (n + 1) * ((OMA.S_oeis_a362729.c n : ℕ) : ZMod p) =
      ∑ j ∈ range (n + 1 + 1), (-1 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) *
        ((n + 1 + j - 1).choose j : ZMod p) * ((n + 1 + j).choose j : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) (refl_int n)
    push_cast at this
    exact this.symm
  rw [hR]
  unfold A727Res.A208675
  push_cast
  have sL : ∑ j ∈ range (p - (n + 1) + 1), ((p - (n + 1)).choose j : ZMod p) *
      ((p - (n + 1) - 1).choose j : ZMod p) * ((p - (n + 1) + j - 1).choose j : ZMod p) =
      ∑ j ∈ range p, ((p - (n + 1)).choose j : ZMod p) *
      ((p - (n + 1) - 1).choose j : ZMod p) * ((p - (n + 1) + j - 1).choose j : ZMod p) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      have : p - (n + 1) < x := by simp only [mem_range, not_lt] at hx; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
  have sR : ∑ j ∈ range (n + 1 + 1), (-1 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) *
        ((n + 1 + j - 1).choose j : ZMod p) * ((n + 1 + j).choose j : ZMod p) =
      ∑ j ∈ range p, (-1 : ZMod p) ^ j * ((n + 1).choose j : ZMod p) *
        ((n + 1 + j - 1).choose j : ZMod p) * ((n + 1 + j).choose j : ZMod p) := by
    apply sum_subset
    · intro x hx; simp only [mem_range] at hx ⊢; omega
    · intro x _ hx
      have : n + 1 < x := by simp only [mem_range, not_lt] at hx; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
  rw [sL, sR]
  apply sum_congr rfl
  intro j hj
  have hjp := mem_range.mp hj
  have hsq : ((-1 : ZMod p) ^ j) * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have e1 : ((p - (n + 1)).choose j : ZMod p) = (-1) ^ j * ((n + j).choose j : ZMod p) := by
    rw [show p - (n + 1) = p - 1 - n by omega]; exact neg_choose n j (by omega) hjp
  have e2 : ((p - (n + 1) - 1).choose j : ZMod p) = (-1) ^ j * ((n + 1 + j).choose j : ZMod p) := by
    rw [show p - (n + 1) - 1 = p - 1 - (n + 1) by omega]; exact neg_choose (n + 1) j (by omega) hjp
  have e3 : ((p - (n + 1) + j - 1).choose j : ZMod p) = (-1) ^ j * ((n + 1).choose j : ZMod p) := by
    have := neg_choose (p - 2 - n) j (by omega) hjp
    rw [show p - 1 - (p - 2 - n) = n + 1 by omega, show p - 2 - n + j = p - (n + 1) + j - 1 by omega]
      at this
    rw [this, ← mul_assoc, hsq, one_mul]
  rw [e1, e2, e3, show n + 1 + j - 1 = n + j by omega]
  linear_combination ((-1 : ZMod p) ^ j * ((n + j).choose j : ZMod p) *
    ((n + 1 + j).choose j : ZMod p) * ((n + 1).choose j : ZMod p)) * hsq

/-- Termwise: the 729 summand is minus the 726 summand. -/
theorem term_729 (s : ℕ) (h1 : 1 ≤ s) (h2 : s < p) (hodd : Odd p) :
    ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) : ZMod p) =
      -((A727Res.A208675 s * A727Res.A208675 (p - s) : ℕ) : ZMod p) := by
  have hA := refl_mod (p := p) s h1 h2
  have hB := refl_mod (p := p) (p - s) (by omega) (by omega)
  rw [show p - (p - s) = s by omega] at hB
  have hee : (-1 : ZMod p) ^ s * (-1) ^ (p - s) = -1 := by
    rw [← pow_add, show s + (p - s) = p by omega]
    exact hodd.neg_one_pow
  push_cast
  rw [hA, hB]
  linear_combination ((OMA.S_oeis_a362729.c (s - 1) : ZMod p) *
    (OMA.S_oeis_a362729.c (p - s - 1) : ZMod p)) * hee

end A729Refl

open Finset in
theorem OMA.solution : OMA.R_oeis_a362729_R1_H3_R1.H2 := by
  intro p hp hp7
  have := Fact.mk hp
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  have key : (∑ s ∈ Finset.Ico 1 p, ((OMA.S_oeis_a362729.c (s - 1) * OMA.S_oeis_a362729.c (p - s - 1) : ℕ) :
        ZMod p) * ((s : ZMod p) ^ 2)⁻¹) =
      -∑ s ∈ Finset.Ico 1 p, ((A727Res.A208675 s * A727Res.A208675 (p - s) : ℕ) :
        ZMod p) * ((s : ZMod p) ^ 2)⁻¹ := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro s hs
    rw [mem_Ico] at hs
    rw [A729Refl.term_729 s hs.1 hs.2 hodd, neg_mul]
  rw [key, A727Res.residue p hp hp7, neg_zero]
